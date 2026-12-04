/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.NisanZuckermanBlockSourcePRG

/-!
# Read-Once CNFs, Small-Bias Spaces, `k`-Wise Independence, & Milder Restrictions (`GMRTV12PseudorandomRestrictCore`)

This module builds the exact finite-probability (`ℚ`-valued) foundations for the pseudorandom
generator framework of Parikshit Gopalan, Raghu Meka, Omer Reingold, Luca Trevisan, and Salil
Vadhan (*Better Pseudorandom Generators from Milder Pseudorandom Restrictions*, *2012 IEEE 53rd
Annual Symposium on Foundations of Computer Science (FOCS 2012)*, pp. 120–129, 2012,
`doi:10.1109/focs.2012.77`):

1. **Read-Once CNFs (`ROCNF`), Read-Once DNFs (`RODNF`), & Arbitrary-Order `ROBP`s (`Section 1`):**
   - `Literal n`, `ROClause n` (duplicate-free variable list), `ROCNF n` (pairwise variable-disjoint
     clauses), `ROCNF.weight` (`μ(f) = ∑_j 2^{-|C_j|}`), and De Morgan dual `RODNF n`
     (`rocnf_deMorgan_rodnf`).
   - Arbitrary-order layered read-once branching programs (`PermROBP W n`) over `NisanZuckermanBlockSourcePRG.ROBP`,
     with a constructive embedding of any read-once clause into a width-`2` arbitrary-order `ROBP`
     (`roClauseToPermROBP`, `roClauseToPermROBP_eval`).
2. **Exact Rational Boolean Fourier Analysis & Disjoint-Coordinate Factorization (`Section 2`):**
   - Parity characters `chi S x = ∏ i ∈ S, boolSign (x i)`, orthogonality, exact Fourier inversion
     (`fourier_inversion`), and `L₁` norm (`fourierL1`, `fourierL1NonEmpty`).
   - Exact expectation and Fourier `L₁` multiplicativity across variable-disjoint functions
     (`expect_mul_disjoint_unif`, `fourierCoeff_mul_disjoint`, `fourierL1_mul_disjoint`).
   - Exact uniform acceptance probability `rocnf_expect_unif` (`∏_j (1 - 2^{-|C_j|})`), exact
     falsification-indicator `L₁` norm `roClause_falseInd_fourierL1` (`L₁(I_C) = 1` regardless of
     clause width), and exact clause/formula `L₁` norms (`roClause_evalQ_fourierL1`,
     `rocnf_fourierL1`).
3. **`k`-Wise Independence, `ε`-Biased Distributions, & Explicit Finite-Field Generators (`Section 3`):**
   - `IsKWiseIndep` (exact marginal uniformity on all subsets of size `≤ k`, with Fourier character
     equivalence `isKWiseIndep_expect_chi_zero`) and `IsEpsBiased` (`|𝔼[χ_S]| ≤ ε` for `S ≠ ∅`),
     together with the fundamental Fourier fooling bound (`epsBiased_expect_sub_le`) and XOR /
     restriction bias preservation (`isEpsBiased_xor_left`, `isEpsBiased_restrictApply`).
   - Explicit `k`-wise independent generator `kWiseGF2Gen` over `GF(2^d)` (`k * d` seed bits,
     proved `k`-wise independent in `kWiseGF2Gen_isKWiseIndep` via Lagrange interpolation, plus a
     bridge to `NisanZuckermanExtractorCore.kWisePolyHash_uniform_on_tuples`).
   - Explicit Alon–Goldreich–Håstad–Peralta powering `ε`-biased generator `aghpBitGen` over
     `GF(2^d)` (`2 * d` seed bits, proved `(n / 2^d)`-biased in `aghpBitGen_isEpsBiased`).
4. **Pseudorandom Restrictions (`PRRestriction`) & GMRTV Hybrid-Restriction Triangle Inequality (`Section 4`):**
   - `PRRestriction n`, `PRRestriction.apply`, syntactic clause/formula restriction `ROCNF.restrict`
     (`rocnf_restrict_eval`), the GMRTV hybrid-restriction triangle inequality
     (`gmrtv12_hybrid_triangle`), and the exact restriction-expectation product formula
     (`gmrtv12_restriction_expect_eq_prod`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GMRTV12PseudorandomRestrictCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.NisanZuckermanBlockSourcePRG

attribute [local instance 2000] Fintype.decidablePiFintype

/-! ## Section 1: Read-Once CNFs, Read-Once DNFs, and Arbitrary-Order ROBPs -/

section ROCNFDefs

/-- A propositional literal over `Fin n`: `neg = false` is positive `x_i`, `neg = true` is `¬x_i`. -/
structure Literal (n : Nat) where
  -- Variable index in `Fin n`.
  var : Fin n
  -- Negation polarity (`false` = positive, `true` = negated).
  neg : Bool
  deriving DecidableEq, Repr

/-- Evaluate a literal `l` on Boolean assignment `x : Fin n → Bool`. -/
def Literal.eval {n : Nat} (x : Fin n → Bool) (l : Literal n) : Bool :=
  if l.neg then !(x l.var) else x l.var

/-- `Literal.eval` agrees with equality against `!l.neg`. -/
theorem Literal.eval_eq_true_iff {n : Nat} (x : Fin n → Bool) (l : Literal n) :
    l.eval x = true ↔ x l.var = !l.neg := by
  unfold Literal.eval
  cases l.neg <;> cases hx : x l.var <;> simp

/-- `Literal.eval` is `false` iff `x l.var = l.neg`. -/
theorem Literal.eval_eq_false_iff {n : Nat} (x : Fin n → Bool) (l : Literal n) :
    l.eval x = false ↔ x l.var = l.neg := by
  unfold Literal.eval
  cases l.neg <;> cases hx : x l.var <;> simp

/-- A read-once disjunctive clause: a list of literals whose underlying variables are distinct. -/
structure ROClause (n : Nat) where
  -- Underlying list of literals.
  lits : List (Literal n)
  -- No variable appears more than once in the clause.
  vars_nodup : (lits.map Literal.var).Nodup

/-- Finite set of variables appearing in a read-once clause `c`. -/
def ROClause.vars {n : Nat} (c : ROClause n) : Finset (Fin n) :=
  (c.lits.map Literal.var).toFinset

/-- Width (number of literals) of a read-once clause `c`. -/
def ROClause.width {n : Nat} (c : ROClause n) : Nat :=
  c.lits.length

/-- Cardinality of `c.vars` equals `c.width`. -/
theorem ROClause.card_vars {n : Nat} (c : ROClause n) : c.vars.card = c.width := by
  unfold ROClause.vars ROClause.width
  rw [List.toFinset_card_of_nodup c.vars_nodup, List.length_map]

/-- Evaluate a read-once disjunctive clause `c` on `x : Fin n → Bool`. -/
def ROClause.eval {n : Nat} (c : ROClause n) (x : Fin n → Bool) : Bool :=
  c.lits.any (Literal.eval x)

/-- Rational `{0, 1}`-valued indicator of clause satisfaction. -/
def ROClause.evalQ {n : Nat} (c : ROClause n) (x : Fin n → Bool) : ℚ :=
  if c.eval x then 1 else 0

/-- Rational `{0, 1}`-valued indicator `1 - c.evalQ x` that clause `c` is falsified by `x`. -/
def ROClause.falseInd {n : Nat} (c : ROClause n) (x : Fin n → Bool) : ℚ :=
  if c.eval x then 0 else 1

/-- Exact identity `c.evalQ x + c.falseInd x = 1`. -/
theorem ROClause.evalQ_add_falseInd {n : Nat} (c : ROClause n) (x : Fin n → Bool) :
    c.evalQ x + c.falseInd x = 1 := by
  unfold ROClause.evalQ ROClause.falseInd
  cases c.eval x <;> norm_num

/-- Exact identity `c.evalQ x = 1 - c.falseInd x`. -/
theorem ROClause.evalQ_eq_one_sub_falseInd {n : Nat} (c : ROClause n) (x : Fin n → Bool) :
    c.evalQ x = 1 - c.falseInd x := by
  linarith [c.evalQ_add_falseInd x]

/-- `c.falseInd x` is `0` or `1` and equals `1` iff every literal in `c` is falsified by `x`. -/
theorem ROClause.falseInd_eq_one_iff {n : Nat} (c : ROClause n) (x : Fin n → Bool) :
    c.falseInd x = 1 ↔ ∀ l ∈ c.lits, x l.var = l.neg := by
  unfold ROClause.falseInd ROClause.eval
  cases h : c.lits.any (Literal.eval x) with
  | true =>
      simp only [↓reduceIte, zero_ne_one, false_iff, not_forall]
      obtain ⟨l, hl, hev⟩ := List.any_eq_true.mp h
      exact ⟨l, hl, fun hneg => by
        have hf := (Literal.eval_eq_false_iff x l).mpr hneg
        rw [hf] at hev; cases hev⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, true_iff]
      intro l hl
      have hne : l.eval x ≠ true := fun ht => by
        have ha : c.lits.any (Literal.eval x) = true := List.any_eq_true.mpr ⟨l, hl, ht⟩
        rw [ha] at h; cases h
      exact (Literal.eval_eq_false_iff x l).mp (Bool.eq_false_iff.mpr hne)

/-- A read-once CNF formula over `Fin n`: a conjunction of pairwise variable-disjoint clauses. -/
structure ROCNF (n : Nat) where
  -- Clauses of the CNF formula.
  clauses : List (ROClause n)
  -- Every two distinct clauses use disjoint variable sets.
  disjoint_clauses : clauses.Pairwise (fun c₁ c₂ => Disjoint c₁.vars c₂.vars)

/-- Evaluate a read-once CNF formula `f` on `x : Fin n → Bool`. -/
def ROCNF.eval {n : Nat} (f : ROCNF n) (x : Fin n → Bool) : Bool :=
  f.clauses.all (fun c => c.eval x)

/-- Rational `{0, 1}`-valued indicator of `ROCNF` satisfaction. -/
def ROCNF.evalQ {n : Nat} (f : ROCNF n) (x : Fin n → Bool) : ℚ :=
  if f.eval x then 1 else 0

/-- `ROCNF.evalQ` equals the product of its clause satisfaction indicators. -/
theorem ROCNF.evalQ_eq_prod {n : Nat} (f : ROCNF n) (x : Fin n → Bool) :
    f.evalQ x = (f.clauses.map (fun c => c.evalQ x)).prod := by
  unfold ROCNF.evalQ ROCNF.eval
  suffices h : ∀ cs : List (ROClause n),
      (if cs.all (fun c => c.eval x) then (1 : ℚ) else 0) =
        (cs.map (fun c => c.evalQ x)).prod from h f.clauses
  intro cs
  induction cs with
  | nil => simp
  | cons c cs ih =>
      simp only [List.all_cons, List.map_cons, List.prod_cons, ROClause.evalQ]
      by_cases hc : c.eval x = true
      · simp only [hc, Bool.true_and, ↓reduceIte, one_mul]
        exact ih
      · have hcf : c.eval x = false := Bool.eq_false_iff.mpr hc
        simp [hcf]

/-- GMRTV weight potential `μ(f) = ∑_{C ∈ f} 2^{-|C|}` of a read-once CNF formula `f`. -/
def ROCNF.weight {n : Nat} (f : ROCNF n) : ℚ :=
  (f.clauses.map (fun c => (1 : ℚ) / (2 : ℚ) ^ c.width)).sum

/-- `ROCNF.weight` is always nonnegative. -/
theorem ROCNF.weight_nonneg {n : Nat} (f : ROCNF n) : 0 ≤ f.weight := by
  unfold ROCNF.weight
  exact List.sum_nonneg (by
    intro q hq
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hq
    positivity)

/-- Union of all variables appearing in an `ROCNF`. -/
def ROCNF.vars {n : Nat} (f : ROCNF n) : Finset (Fin n) :=
  f.clauses.foldr (fun c acc => c.vars ∪ acc) ∅

/-- If every clause of `f : ROCNF n` is nonempty, then `f` has at most `n` clauses. -/
theorem ROCNF.clauses_length_le_of_nonempty {n : Nat} (f : ROCNF n)
    (hne : ∀ c ∈ f.clauses, 1 ≤ c.width) :
    f.clauses.length ≤ n := by
  have hsum : ∀ (cs : List (ROClause n)),
      cs.Pairwise (fun c₁ c₂ => Disjoint c₁.vars c₂.vars) →
      (∀ c ∈ cs, 1 ≤ c.width) →
      cs.length ≤ (cs.foldr (fun (c : ROClause n) acc => c.vars ∪ acc) ∅).card := by
    intro cs hpw hpos
    induction cs with
    | nil => simp
    | cons c cs ih =>
        obtain ⟨hdisj, hpw'⟩ := List.pairwise_cons.mp hpw
        have hdisj_fold : ∀ (ds : List (ROClause n)),
            (∀ d ∈ ds, Disjoint c.vars d.vars) →
            Disjoint c.vars (ds.foldr (fun (d : ROClause n) acc => d.vars ∪ acc) ∅) := by
          intro ds
          induction ds with
          | nil => intro _; simp
          | cons d ds ihd =>
              intro hd
              simp only [List.foldr_cons]
              exact Finset.disjoint_union_right.mpr
                ⟨hd d List.mem_cons_self,
                 ihd (fun e he => hd e (List.mem_cons_of_mem d he))⟩
        simp only [List.length_cons, List.foldr_cons,
          Finset.card_union_of_disjoint (hdisj_fold cs hdisj)]
        have hc1 : 1 ≤ c.vars.card := by rw [c.card_vars]; exact hpos c List.mem_cons_self
        have hrest := ih hpw' (fun d hd => hpos d (List.mem_cons_of_mem c hd))
        omega
  have h1 := hsum f.clauses f.disjoint_clauses hne
  have h2 : (f.clauses.foldr (fun (c : ROClause n) acc => c.vars ∪ acc) ∅).card ≤
      Fintype.card (Fin n) := Finset.card_le_univ _
  simpa using le_trans h1 h2

/-- A read-once DNF formula over `Fin n`: a disjunction of pairwise variable-disjoint conjunctive
terms (represented by `ROClause` structures interpreted conjunctively). -/
structure RODNF (n : Nat) where
  -- Disjunctive list of conjunctive terms.
  terms : List (ROClause n)
  -- Every two distinct terms use disjoint variable sets.
  disjoint_terms : terms.Pairwise (fun c₁ c₂ => Disjoint c₁.vars c₂.vars)

/-- Evaluate a read-once conjunctive term on `x : Fin n → Bool`. -/
def ROClause.evalTerm {n : Nat} (c : ROClause n) (x : Fin n → Bool) : Bool :=
  c.lits.all (Literal.eval x)

/-- Evaluate a read-once DNF formula `g` on `x : Fin n → Bool`. -/
def RODNF.eval {n : Nat} (g : RODNF n) (x : Fin n → Bool) : Bool :=
  g.terms.any (fun c => c.evalTerm x)

/-- Negate a single literal (`neg := !l.neg`). -/
def Literal.flip {n : Nat} (l : Literal n) : Literal n :=
  ⟨l.var, !l.neg⟩

/-- Negate every literal in a read-once clause, preserving variable disjointness. -/
def ROClause.flipLits {n : Nat} (c : ROClause n) : ROClause n where
  lits := c.lits.map Literal.flip
  vars_nodup := by
    have hmap : (c.lits.map Literal.flip).map Literal.var = c.lits.map Literal.var := by
      rw [List.map_map]
      exact List.map_congr_left fun l _ => rfl
    rw [hmap]
    exact c.vars_nodup

/-- `flipLits` leaves `ROClause.vars` unchanged. -/
theorem ROClause.vars_flipLits {n : Nat} (c : ROClause n) : c.flipLits.vars = c.vars := by
  unfold ROClause.vars ROClause.flipLits
  have hmap : (c.lits.map Literal.flip).map Literal.var = c.lits.map Literal.var := by
    rw [List.map_map]
    exact List.map_congr_left fun l _ => rfl
  rw [hmap]

/-- De Morgan dual of a read-once CNF as a read-once DNF (and vice versa). -/
def ROCNF.toRODNF {n : Nat} (f : ROCNF n) : RODNF n where
  terms := f.clauses.map ROClause.flipLits
  disjoint_terms := by
    rw [List.pairwise_map]
    refine f.disjoint_clauses.imp ?_
    intro c₁ c₂ h
    simpa only [ROClause.vars_flipLits] using h

/-- De Morgan dual of a read-once DNF as a read-once CNF. -/
def RODNF.toROCNF {n : Nat} (g : RODNF n) : ROCNF n where
  clauses := g.terms.map ROClause.flipLits
  disjoint_clauses := by
    rw [List.pairwise_map]
    refine g.disjoint_terms.imp ?_
    intro c₁ c₂ h
    simpa only [ROClause.vars_flipLits] using h

/-- Exact De Morgan duality: `(!f.eval x) = f.toRODNF.eval x`. -/
theorem rocnf_deMorgan_rodnf {n : Nat} (f : ROCNF n) (x : Fin n → Bool) :
    (!f.eval x) = f.toRODNF.eval x := by
  rcases f with ⟨cs, hpw⟩
  unfold ROCNF.eval RODNF.eval ROCNF.toRODNF
  dsimp only
  clear hpw
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.all_cons, List.map_cons, List.any_cons, Bool.not_and, ih]
      congr 1
      rcases c with ⟨ls, hnd⟩
      unfold ROClause.eval ROClause.evalTerm ROClause.flipLits
      dsimp only
      clear hnd
      induction ls with
      | nil => rfl
      | cons l ls ihl =>
          simp only [List.any_cons, List.map_cons, List.all_cons, Bool.not_or, ihl]
          congr 1
          unfold Literal.eval Literal.flip
          cases l.neg <;> cases x l.var <;> rfl

/-- Exact De Morgan duality in the reverse direction: `(!g.eval x) = g.toROCNF.eval x`. -/
theorem rodnf_deMorgan_rocnf {n : Nat} (g : RODNF n) (x : Fin n → Bool) :
    (!g.eval x) = g.toROCNF.eval x := by
  rcases g with ⟨ts, hpw⟩
  unfold RODNF.eval ROCNF.eval RODNF.toROCNF
  dsimp only
  clear hpw
  induction ts with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.any_cons, List.map_cons, List.all_cons, Bool.not_or, ih]
      congr 1
      rcases c with ⟨ls, hnd⟩
      unfold ROClause.evalTerm ROClause.eval ROClause.flipLits
      dsimp only
      clear hnd
      induction ls with
      | nil => rfl
      | cons l ls ihl =>
          simp only [List.all_cons, List.map_cons, List.any_cons, Bool.not_and, ihl]
          congr 1
          unfold Literal.eval Literal.flip
          cases l.neg <;> cases x l.var <;> rfl

/-- Arbitrary-order width-`W` read-once branching program on `n` bits: a variable permutation
`order : Equiv.Perm (Fin n)` composed with a layered `ROBP W n`. -/
structure PermROBP (W n : Nat) where
  -- Order in which input coordinates are queried.
  order : Equiv.Perm (Fin n)
  -- Underlying layered read-once branching program of width `W` and length `n`.
  prog : ROBP W n

/-- Evaluate an arbitrary-order width-`W` `PermROBP` on `x : Fin n → Bool`. -/
def PermROBP.eval {W n : Nat} (B : PermROBP W n) (x : Fin n → Bool) : Bool :=
  robpEval B.prog (fun i => x (B.order i))

/-- Constructive embedding of a single read-once clause into a width-`2` arbitrary-order `ROBP`
(state `0` = not yet satisfied, state `1` = satisfied). -/
def roClauseToPermROBP {n : Nat} (c : ROClause n) : PermROBP 2 n where
  order := Equiv.refl (Fin n)
  prog :=
    { start := ⟨0, by decide⟩
      step := fun i s b =>
        match c.lits.find? (fun l => decide (l.var = i)) with
        | none => s
        | some l =>
            if s.1 = 1 then ⟨1, by decide⟩
            else if (if l.neg then !b else b) then ⟨1, by decide⟩ else ⟨0, by decide⟩
      acc := fun s => decide (s.1 = 1) }

/-- Exact evaluation equivalence for `roClauseToPermROBP`: every `ROClause n` is computed by a
width-`2` layered `ROBP`. -/
theorem roClauseToPermROBP_eval {n : Nat} (c : ROClause n) (x : Fin n → Bool) :
    (roClauseToPermROBP c).eval x = c.eval x := by
  let M : ROBP 2 n := (roClauseToPermROBP c).prog
  have hstep_run : ∀ (k : Nat) (hk : 0 + k ≤ n) (s : Fin 2),
      (robpRunFrom M s 0 k hk (fun i => x ⟨i.1, by omega⟩)).1 = 1 ↔
        (s.1 = 1 ∨ ∃ l ∈ c.lits, l.var.1 < k ∧ l.eval x = true) := by
    intro k
    induction k with
    | zero =>
        intro hk s
        simp [robpRunFrom]
    | succ k ih =>
        intro hk s
        have hlt : k < n := by omega
        have hk' : 0 + k ≤ n := by omega
        unfold robpRunFrom
        set sk := robpRunFrom M s 0 k hk' (fun i => x ⟨i.1, by omega⟩)
        have hih : sk.1 = 1 ↔ (s.1 = 1 ∨ ∃ l ∈ c.lits, l.var.1 < k ∧ l.eval x = true) := ih hk' s
        change (M.step ⟨0 + k, hk⟩ sk (x ⟨k, hlt⟩)).1 = 1 ↔
          (s.1 = 1 ∨ ∃ l ∈ c.lits, l.var.1 < k + 1 ∧ l.eval x = true)
        have hidx : (⟨0 + k, hk⟩ : Fin n) = ⟨k, hlt⟩ := Fin.ext (Nat.zero_add k)
        rw [hidx]
        dsimp only [M, roClauseToPermROBP]
        cases hfind : c.lits.find? (fun l => decide (l.var = ⟨k, hlt⟩)) with
        | none =>
            rw [hih]
            constructor
            · rintro (hs | ⟨l, hl, hlt', hev⟩)
              · exact Or.inl hs
              · exact Or.inr ⟨l, hl, Nat.lt_succ_of_lt hlt', hev⟩
            · rintro (hs | ⟨l, hl, hlt', hev⟩)
              · exact Or.inl hs
              · by_cases hlk : l.var.1 = k
                · have hveq : l.var = ⟨k, hlt⟩ := Fin.ext hlk
                  have hno := List.find?_eq_none.mp hfind l hl
                  simp [hveq] at hno
                · exact Or.inr ⟨l, hl, by omega, hev⟩
        | some l₀ =>
            have hl₀_mem : l₀ ∈ c.lits := List.mem_of_find?_eq_some hfind
            have hl₀_var : l₀.var = ⟨k, hlt⟩ :=
              decide_eq_true_eq.mp (List.find?_some
                (p := fun (l : Literal n) => decide (l.var = (⟨k, hlt⟩ : Fin n))) hfind)
            have hl₀_eval : (if l₀.neg then !(x ⟨k, hlt⟩) else x ⟨k, hlt⟩) = l₀.eval x := by
              unfold Literal.eval; rw [hl₀_var]
            dsimp only
            rw [hl₀_eval]
            by_cases hsk : sk.1 = 1
            · simp only [hsk, ↓reduceIte, true_iff]
              rcases hih.mp hsk with hs | ⟨l, hl, hlt', hev⟩
              · exact Or.inl hs
              · exact Or.inr ⟨l, hl, Nat.lt_succ_of_lt hlt', hev⟩
            · simp only [hsk, ↓reduceIte]
              cases hev₀ : l₀.eval x with
              | true =>
                  simp only [↓reduceIte, true_iff]
                  exact Or.inr ⟨l₀, hl₀_mem, by rw [hl₀_var]; exact Nat.lt_succ_self k, hev₀⟩
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one, false_iff]
                  intro hcontra
                  rcases hcontra with hs | ⟨l, hl, hlt', hev⟩
                  · exact hsk (hih.mpr (Or.inl hs))
                  · by_cases hlk : l.var.1 = k
                    · have hveq : l.var = l₀.var := by rw [hl₀_var]; exact Fin.ext hlk
                      have hleq : l = l₀ := by
                        have haux : ∀ (ls : List (Literal n)), (ls.map Literal.var).Nodup →
                            l ∈ ls → l₀ ∈ ls → l.var = l₀.var → l = l₀ := by
                          intro ls
                          induction ls with
                          | nil => intro _ h; cases h
                          | cons a as iha =>
                              intro hnd h1 h2 hveq'
                              simp only [List.map_cons, List.nodup_cons] at hnd
                              rcases List.mem_cons.mp h1 with rfl | h1' <;>
                              rcases List.mem_cons.mp h2 with rfl | h2'
                              · rfl
                              · exfalso
                                exact hnd.1 (List.mem_map.mpr ⟨l₀, h2', hveq'.symm⟩)
                              · exfalso
                                exact hnd.1 (List.mem_map.mpr ⟨l, h1', hveq'⟩)
                              · exact iha hnd.2 h1' h2' hveq'
                        exact haux c.lits c.vars_nodup hl hl₀_mem hveq
                      subst hleq
                      rw [hev₀] at hev; cases hev
                    · exact hsk (hih.mpr (Or.inr ⟨l, hl, by omega, hev⟩))
  have hfull := hstep_run n (by omega) ⟨0, by decide⟩
  simp only [zero_ne_one, false_or] at hfull
  unfold PermROBP.eval robpEval
  change decide ((robpRunFrom M ⟨0, by decide⟩ 0 n (by omega) x).1 = 1) = c.eval x
  have hx_eq : (fun i : Fin n => x ⟨i.1, by omega⟩) = x := funext fun i => rfl
  rw [hx_eq] at hfull
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, hfull]
  unfold ROClause.eval
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l, hl, _, hev⟩; exact ⟨l, hl, hev⟩
  · rintro ⟨l, hl, hev⟩; exact ⟨l, hl, l.var.isLt, hev⟩

end ROCNFDefs

/-! ## Section 2: Exact Rational Boolean Fourier Analysis & Disjoint-Coordinate Factorization -/

section FourierAnalysis

/-- Sign encoding of a Boolean bit: `false ↦ 1`, `true ↦ -1`. -/
def boolSign (b : Bool) : ℚ :=
  if b then -1 else 1

/-- Squaring `boolSign b` always yields `1`. -/
@[simp] theorem boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> norm_num [boolSign]

/-- Absolute value of `boolSign b` is `1`. -/
@[simp] theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num [boolSign]

/-- `boolSign` is a homomorphism from `(Bool, xor)` to `(ℚ, *)`. -/
theorem boolSign_xor (a b : Bool) : boolSign (xor a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> norm_num [boolSign]

/-- Negating a bit negates `boolSign`. -/
@[simp] theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> norm_num [boolSign]

/-- Sum of `boolSign` over `Bool` vanishes. -/
theorem sum_boolSign : (∑ b : Bool, boolSign b) = 0 := by
  rw [Fintype.sum_bool]
  norm_num [boolSign]

/-- Parity character `χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}` on `{0, 1}^n`. -/
def chi {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) : ℚ :=
  ∏ i ∈ S, boolSign (x i)

/-- The empty character is identically `1`. -/
@[simp] theorem chi_empty {n : Nat} (x : Fin n → Bool) : chi (∅ : Finset (Fin n)) x = 1 := by
  simp [chi]

/-- Singleton character `χ_{i}(x) = boolSign (x i)`. -/
@[simp] theorem chi_singleton {n : Nat} (i : Fin n) (x : Fin n → Bool) :
    chi ({i} : Finset (Fin n)) x = boolSign (x i) := by
  simp [chi]

/-- Every parity character has absolute value `1`. -/
@[simp] theorem abs_chi {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) : |chi S x| = 1 := by
  unfold chi
  rw [Finset.abs_prod]
  simp [abs_boolSign]

/-- Squaring any parity character yields `1`. -/
@[simp] theorem chi_mul_self {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi S x = 1 := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  simp [boolSign_mul_self]

/-- Product of parity characters on disjoint subsets equals the character on their union. -/
theorem chi_union_disjoint {n : Nat} {S T : Finset (Fin n)} (h : Disjoint S T)
    (x : Fin n → Bool) :
    chi (S ∪ T) x = chi S x * chi T x := by
  unfold chi
  exact Finset.prod_union h

/-- Multiplicativity of parity characters under coordinatewise `xor`. -/
theorem chi_xor {n : Nat} (S : Finset (Fin n)) (x y : Fin n → Bool) :
    chi S (fun i => xor (x i) (y i)) = chi S x * chi S y := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => boolSign_xor (x i) (y i)

/-- Product of two parity characters equals the character of their symmetric difference. -/
theorem chi_mul_chi {n : Nat} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  have hS : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
  have hT : T = (T \ S) ∪ (S ∩ T) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T S).symm
  have hST : symmDiff S T = (S \ T) ∪ (T \ S) := Finset.symmDiff_def S T
  have hdisjST : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hdisjTSI : Disjoint (T \ S) (S ∩ T) :=
    Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hdisjSTI : Disjoint (S \ T) (S ∩ T) :=
    Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hchiS : chi S x = chi (S \ T) x * chi (S ∩ T) x := by
    conv_lhs => rw [hS]
    exact chi_union_disjoint hdisjSTI x
  have hchiT : chi T x = chi (T \ S) x * chi (S ∩ T) x := by
    conv_lhs => rw [hT]
    exact chi_union_disjoint hdisjTSI x
  rw [hST, chi_union_disjoint hdisjST, hchiS, hchiT]
  calc
    chi (S \ T) x * chi (S ∩ T) x * (chi (T \ S) x * chi (S ∩ T) x)
        = chi (S \ T) x * chi (T \ S) x * (chi (S ∩ T) x * chi (S ∩ T) x) := by ring
    _ = chi (S \ T) x * chi (T \ S) x := by rw [chi_mul_self, mul_one]

/-- Flipping coordinate `i ∈ S` negates `chi S`. -/
theorem chi_update_not {n : Nat} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (x : Fin n → Bool) :
    chi S (Function.update x i (!x i)) = -chi S x := by
  unfold chi
  rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi]
  simp only [Function.update_self, boolSign_not]
  have hrest : ∏ j ∈ S.erase i, boolSign (Function.update x i (!x i) j) =
      ∏ j ∈ S.erase i, boolSign (x j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest]
  ring

/-- Sum of `chi S` over all `x : Fin n → Bool` is `2^n` if `S = ∅` and `0` otherwise. -/
theorem sum_chi_univ {n : Nat} (S : Finset (Fin n)) :
    (∑ x : Fin n → Bool, chi S x) = if S = ∅ then (2 : ℚ) ^ n else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp only [↓reduceIte, chi_empty, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat]
  · simp only [hS, ↓reduceIte]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x => Function.update x i (!x i)
        invFun := fun x => Function.update x i (!x i)
        left_inv := fun x => by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        right_inv := fun x => by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj] }
    have hneg : ∑ x : Fin n → Bool, chi S x = -(∑ x : Fin n → Bool, chi S x) := by
      calc
        ∑ x : Fin n → Bool, chi S x
            = ∑ x : Fin n → Bool, chi S (flip x) :=
              (Equiv.sum_comp flip (chi S)).symm
        _ = ∑ x : Fin n → Bool, -chi S x :=
              Finset.sum_congr rfl fun x _ => chi_update_not hi x
        _ = -(∑ x : Fin n → Bool, chi S x) := by rw [Finset.sum_neg_distrib]
    linarith

/-- Expectation of `chi S` under the uniform distribution on `{0, 1}^n`. -/
theorem expect_unif_chi {n : Nat} (S : Finset (Fin n)) :
    expect (unifDist (Fin n → Bool)) (chi S) = if S = ∅ then 1 else 0 := by
  unfold expect unifDist
  simp only [← Finset.mul_sum, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_fin, Nat.cast_pow, Nat.cast_ofNat, sum_chi_univ]
  split_ifs
  · have hne : ((2 : ℚ) ^ n) ≠ 0 := by positivity
    field_simp [hne]
  · simp

/-- Exact orthonormality of parity characters under the uniform distribution. -/
theorem expect_unif_chi_mul {n : Nat} (S T : Finset (Fin n)) :
    expect (unifDist (Fin n → Bool)) (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  have hEq : (fun x : Fin n → Bool => chi S x * chi T x) = chi (symmDiff S T) :=
    funext (chi_mul_chi S T)
  rw [hEq, expect_unif_chi]
  simp [symmDiff_eq_bot]

/-- Rational Boolean Fourier coefficient `f̂(S) = 𝔼_U[f(x) χ_S(x)]`. -/
def fourierCoeff {n : Nat} (f : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) : ℚ :=
  expect (unifDist (Fin n → Bool)) (fun x => f x * chi S x)

/-- The empty Fourier coefficient `f̂(∅)` equals `𝔼_U[f]`. -/
theorem fourierCoeff_empty {n : Nat} (f : (Fin n → Bool) → ℚ) :
    fourierCoeff f ∅ = expect (unifDist (Fin n → Bool)) f := by
  unfold fourierCoeff
  simp [chi_empty]

/-- Linearity of Fourier coefficients under addition. -/
theorem fourierCoeff_add {n : Nat} (f g : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => f x + g x) S = fourierCoeff f S + fourierCoeff g S := by
  unfold fourierCoeff expect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Linearity of Fourier coefficients under scalar multiplication. -/
theorem fourierCoeff_smul {n : Nat} (c : ℚ) (f : (Fin n → Bool) → ℚ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => c * f x) S = c * fourierCoeff f S := by
  unfold fourierCoeff expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Fourier coefficient of a constant function. -/
theorem fourierCoeff_const {n : Nat} (c : ℚ) (S : Finset (Fin n)) :
    fourierCoeff (fun _ => c) S = if S = ∅ then c else 0 := by
  unfold fourierCoeff
  have h1 : (fun x : Fin n → Bool => c * chi S x) = fun x => c * chi S x := rfl
  have h2 : expect (unifDist (Fin n → Bool)) (fun x => c * chi S x) =
      c * expect (unifDist (Fin n → Bool)) (chi S) := by
    unfold expect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [h2, expect_unif_chi]
  split_ifs <;> ring

/-- Sum of `chi S x` over all `S : Finset (Fin n)` is `2^n` if `x = fun _ => false`, else `0`. -/
theorem sum_chi_over_subsets {n : Nat} (x : Fin n → Bool) :
    (∑ S : Finset (Fin n), chi S x) = if x = fun _ => false then (2 : ℚ) ^ n else 0 := by
  have hprod : (∑ S : Finset (Fin n), chi S x) = ∏ i : Fin n, (boolSign (x i) + 1) := by
    rw [Fintype.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold chi
    simp
  rw [hprod]
  by_cases hx : x = fun _ => false
  · subst hx
    simp [boolSign]
    norm_num
  · simp only [hx, ↓reduceIte]
    have hex : ∃ i : Fin n, x i = true := by
      by_contra h
      push Not at h
      exact hx (funext fun i => Bool.eq_false_iff.mpr (h i))
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi, boolSign]

/-- **Exact Boolean Fourier Inversion Formula:**
`f(x) = ∑_{S ⊆ Fin n} f̂(S) χ_S(x)` for every function `f : (Fin n → Bool) → ℚ`. -/
theorem fourier_inversion {n : Nat} (f : (Fin n → Bool) → ℚ) (x : Fin n → Bool) :
    f x = ∑ S : Finset (Fin n), fourierCoeff f S * chi S x := by
  unfold fourierCoeff expect unifDist
  have hcard : (Fintype.card (Fin n → Bool) : ℚ) = (2 : ℚ) ^ n := by
    simp [Fintype.card_pi]
  simp only [hcard, ← one_div]
  have hswap :
      (∑ S : Finset (Fin n), (∑ y : Fin n → Bool, (1 : ℚ) / (2 : ℚ) ^ n * (f y * chi S y)) * chi S x) =
      (1 : ℚ) / (2 : ℚ) ^ n * ∑ y : Fin n → Bool, f y * ∑ S : Finset (Fin n), chi S (fun i => xor (y i) (x i)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun S _ => ?_
    rw [chi_xor]
    ring
  rw [hswap]
  have hterm : ∀ y : Fin n → Bool,
      f y * ∑ S : Finset (Fin n), chi S (fun i => xor (y i) (x i)) =
        if y = x then f y * (2 : ℚ) ^ n else 0 := by
    intro y
    rw [sum_chi_over_subsets]
    have hiff : (fun i => xor (y i) (x i)) = (fun _ => false) ↔ y = x := by
      constructor
      · intro h
        funext i
        have hi := congrFun h i
        cases hy : y i <;> cases hx : x i <;> simp_all
      · rintro rfl
        funext i; cases y i <;> rfl
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · ring
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq' Finset.univ x, Finset.mem_univ, ↓reduceIte]
  have hne : ((2 : ℚ) ^ n) ≠ 0 := by positivity
  field_simp [hne]

/-- Total Fourier `L₁` norm `∑_S |f̂(S)|`. -/
def fourierL1 {n : Nat} (f : (Fin n → Bool) → ℚ) : ℚ :=
  ∑ S : Finset (Fin n), |fourierCoeff f S|

/-- Non-constant Fourier `L₁` norm `∑_{S ≠ ∅} |f̂(S)|`. -/
def fourierL1NonEmpty {n : Nat} (f : (Fin n → Bool) → ℚ) : ℚ :=
  ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), |fourierCoeff f S|

/-- `fourierL1` is always nonnegative. -/
theorem fourierL1_nonneg {n : Nat} (f : (Fin n → Bool) → ℚ) : 0 ≤ fourierL1 f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- `fourierL1NonEmpty f ≤ fourierL1 f`. -/
theorem fourierL1NonEmpty_le_fourierL1 {n : Nat} (f : (Fin n → Bool) → ℚ) :
    fourierL1NonEmpty f ≤ fourierL1 f := by
  unfold fourierL1NonEmpty fourierL1
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => abs_nonneg _

/-- Subadditivity of `fourierL1`. -/
theorem fourierL1_add_le {n : Nat} (f g : (Fin n → Bool) → ℚ) :
    fourierL1 (fun x => f x + g x) ≤ fourierL1 f + fourierL1 g := by
  unfold fourierL1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [fourierCoeff_add]
  exact abs_add_le _ _

/-- Homogeneity of `fourierL1` under scalar multiplication. -/
theorem fourierL1_smul {n : Nat} (c : ℚ) (f : (Fin n → Bool) → ℚ) :
    fourierL1 (fun x => c * f x) = |c| * fourierL1 f := by
  unfold fourierL1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_smul, abs_mul]

/-- `fourierL1` of a constant function is `|c|`. -/
theorem fourierL1_const {n : Nat} (c : ℚ) : fourierL1 (fun _ : Fin n → Bool => c) = |c| := by
  unfold fourierL1
  have h : ∀ S : Finset (Fin n), |fourierCoeff (fun _ => c) S| = if S = ∅ then |c| else 0 := by
    intro S
    rw [fourierCoeff_const]
    split_ifs <;> simp
  simp_rw [h]
  simp only [Finset.sum_ite_eq' Finset.univ (∅ : Finset (Fin n)), Finset.mem_univ, ↓reduceIte]

/-- A function `f : (Fin n → Bool) → ℚ` depends only on coordinates in `A : Finset (Fin n)`. -/
def DependsOnlyOn {n : Nat} (A : Finset (Fin n)) (f : (Fin n → Bool) → ℚ) : Prop :=
  ∀ x y : Fin n → Bool, (∀ i ∈ A, x i = y i) → f x = f y

/-- If `f` depends only on `A` and `¬ S ⊆ A`, then `f̂(S) = 0`. -/
theorem fourierCoeff_eq_zero_of_not_subset {n : Nat} {A S : Finset (Fin n)}
    {f : (Fin n → Bool) → ℚ} (hdep : DependsOnlyOn A f) (hnot : ¬ S ⊆ A) :
    fourierCoeff f S = 0 := by
  obtain ⟨i, hiS, hiA⟩ := Finset.not_subset.mp hnot
  unfold fourierCoeff expect unifDist
  have hsum : ∑ x : Fin n → Bool, f x * chi S x = 0 := by
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x => Function.update x i (!x i)
        invFun := fun x => Function.update x i (!x i)
        left_inv := fun x => by
          funext j; by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        right_inv := fun x => by
          funext j; by_cases hj : j = i
          · subst hj; simp
          · simp [hj] }
    have hneg : ∑ x : Fin n → Bool, f x * chi S x = -(∑ x : Fin n → Bool, f x * chi S x) := by
      calc
        ∑ x : Fin n → Bool, f x * chi S x
            = ∑ x : Fin n → Bool, f (flip x) * chi S (flip x) :=
              (Equiv.sum_comp flip (fun x => f x * chi S x)).symm
        _ = ∑ x : Fin n → Bool, -(f x * chi S x) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              have hfx : f (flip x) = f x := hdep (flip x) x fun j hj => by
                have hji : j ≠ i := fun h => hiA (h ▸ hj)
                simp [flip, hji]
              rw [hfx]
              change f x * chi S (Function.update x i (!x i)) = -(f x * chi S x)
              rw [chi_update_not hiS x]
              ring
        _ = -(∑ x : Fin n → Bool, f x * chi S x) := by rw [Finset.sum_neg_distrib]
    linarith
  simp [← Finset.mul_sum, hsum]

/-- Splitting equivalence `(Fin n → Bool) ≃ (A → Bool) × ((Finset.univ \ A) → Bool)`. -/
private def splitBitsEquiv {n : Nat} (A : Finset (Fin n)) :
    (Fin n → Bool) ≃ (A → Bool) × ((Finset.univ \ A : Finset (Fin n)) → Bool) where
  toFun x := (fun i => x i.1, fun j => x j.1)
  invFun pr i :=
    if h : i ∈ A then pr.1 ⟨i, h⟩
    else pr.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
  left_inv x := by
    funext i
    by_cases h : i ∈ A <;> simp [h]
  right_inv pr := by
    rcases pr with ⟨u, v⟩
    ext i
    · simp [i.2]
    · have hnot : i.1 ∉ A := (Finset.mem_sdiff.mp i.2).2
      simp [hnot]

/-- Exact uniform expectation factorization for two functions depending on disjoint coordinate sets. -/
theorem expect_mul_disjoint_unif {n : Nat} {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    {f g : (Fin n → Bool) → ℚ} (hf : DependsOnlyOn A f) (hg : DependsOnlyOn B g) :
    expect (unifDist (Fin n → Bool)) (fun x => f x * g x) =
      expect (unifDist (Fin n → Bool)) f * expect (unifDist (Fin n → Bool)) g := by
  let e := splitBitsEquiv A
  let f' : (A → Bool) → ℚ := fun u => f (e.symm (u, fun _ => false))
  let g' : ((Finset.univ \ A : Finset (Fin n)) → Bool) → ℚ := fun v => g (e.symm (fun _ => false, v))
  have hf_eq : ∀ x : Fin n → Bool, f x = f' (e x).1 := by
    intro x
    refine hf x (e.symm ((e x).1, fun _ => false)) fun i hi => ?_
    simp [e, splitBitsEquiv, hi]
  have hg_eq : ∀ x : Fin n → Bool, g x = g' (e x).2 := by
    intro x
    refine hg x (e.symm (fun _ => false, (e x).2)) fun i hi => ?_
    have hnot : i ∉ A := Finset.disjoint_right.mp hdisj hi
    simp [e, splitBitsEquiv, hnot]
  have hsum_fg : ∑ x : Fin n → Bool, f x * g x =
      (∑ u : A → Bool, f' u) * (∑ v : (Finset.univ \ A : Finset (Fin n)) → Bool, g' v) := by
    calc
      ∑ x : Fin n → Bool, f x * g x
          = ∑ x : Fin n → Bool, f' (e x).1 * g' (e x).2 :=
            Finset.sum_congr rfl fun x _ => by rw [hf_eq x, hg_eq x]
      _ = ∑ p : (A → Bool) × ((Finset.univ \ A : Finset (Fin n)) → Bool), f' p.1 * g' p.2 :=
            Equiv.sum_comp e (fun p => f' p.1 * g' p.2)
      _ = (∑ u : A → Bool, f' u) * (∑ v : (Finset.univ \ A : Finset (Fin n)) → Bool, g' v) := by
            rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
  have hsum_f : ∑ x : Fin n → Bool, f x =
      (∑ u : A → Bool, f' u) * (Fintype.card ((Finset.univ \ A : Finset (Fin n)) → Bool) : ℚ) := by
    calc
      ∑ x : Fin n → Bool, f x
          = ∑ p : (A → Bool) × ((Finset.univ \ A : Finset (Fin n)) → Bool), f' p.1 := by
            rw [← Equiv.sum_comp e (fun p => f' p.1)]
            exact Finset.sum_congr rfl fun x _ => hf_eq x
      _ = ∑ u : A → Bool, ∑ _v : (Finset.univ \ A : Finset (Fin n)) → Bool, f' u :=
            Fintype.sum_prod_type _
      _ = (∑ u : A → Bool, f' u) * (Fintype.card ((Finset.univ \ A : Finset (Fin n)) → Bool) : ℚ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => by
              simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_g : ∑ x : Fin n → Bool, g x =
      (Fintype.card (A → Bool) : ℚ) * (∑ v : (Finset.univ \ A : Finset (Fin n)) → Bool, g' v) := by
    calc
      ∑ x : Fin n → Bool, g x
          = ∑ p : (A → Bool) × ((Finset.univ \ A : Finset (Fin n)) → Bool), g' p.2 := by
            rw [← Equiv.sum_comp e (fun p => g' p.2)]
            exact Finset.sum_congr rfl fun x _ => hg_eq x
      _ = ∑ _u : A → Bool, ∑ v : (Finset.univ \ A : Finset (Fin n)) → Bool, g' v :=
            Fintype.sum_prod_type _
      _ = (Fintype.card (A → Bool) : ℚ) * (∑ v : (Finset.univ \ A : Finset (Fin n)) → Bool, g' v) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin n → Bool) : ℚ) =
      (Fintype.card (A → Bool) : ℚ) *
        (Fintype.card ((Finset.univ \ A : Finset (Fin n)) → Bool) : ℚ) := by
    have hnat : Fintype.card (Fin n → Bool) =
        Fintype.card (A → Bool) * Fintype.card ((Finset.univ \ A : Finset (Fin n)) → Bool) := by
      rw [← Fintype.card_prod]
      exact Fintype.card_congr e
    exact_mod_cast hnat
  unfold expect unifDist
  simp only [← Finset.mul_sum, hsum_fg, hsum_f, hsum_g, hcard]
  have hc1 : (Fintype.card (A → Bool) : ℚ) ≠ 0 := by
    have : 0 < Fintype.card (A → Bool) := Fintype.card_pos
    positivity
  have hc2 : (Fintype.card ((Finset.univ \ A : Finset (Fin n)) → Bool) : ℚ) ≠ 0 := by
    have : 0 < Fintype.card ((Finset.univ \ A : Finset (Fin n)) → Bool) := Fintype.card_pos
    positivity
  field_simp [hc1, hc2]

/-- Exact Fourier coefficient factorization for products of functions on disjoint coordinates. -/
theorem fourierCoeff_mul_disjoint {n : Nat} {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    {f g : (Fin n → Bool) → ℚ} (hf : DependsOnlyOn A f) (hg : DependsOnlyOn B g)
    (S : Finset (Fin n)) :
    fourierCoeff (fun x => f x * g x) S =
      if S ⊆ A ∪ B then fourierCoeff f (S ∩ A) * fourierCoeff g (S ∩ B) else 0 := by
  have hfg : DependsOnlyOn (A ∪ B) (fun x => f x * g x) := fun x y h => by
    dsimp only
    rw [hf x y (fun i hi => h i (Finset.mem_union_left B hi)),
        hg x y (fun i hi => h i (Finset.mem_union_right A hi))]
  by_cases hsub : S ⊆ A ∪ B
  · simp only [hsub, ↓reduceIte]
    have hSsplit : S = (S ∩ A) ∪ (S ∩ B) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hi
        rcases Finset.mem_union.mp (hsub hi) with hA | hB
        · exact Or.inl ⟨hi, hA⟩
        · exact Or.inr ⟨hi, hB⟩
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    have hdisjS : Disjoint (S ∩ A) (S ∩ B) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
    unfold fourierCoeff
    have hrew : (fun x : Fin n → Bool => f x * g x * chi S x) =
        fun x => (f x * chi (S ∩ A) x) * (g x * chi (S ∩ B) x) := by
      funext x
      conv_lhs => rw [hSsplit, chi_union_disjoint hdisjS]
      ring
    rw [hrew]
    refine expect_mul_disjoint_unif hdisj ?_ ?_
    · intro x y h
      dsimp only
      rw [hf x y h]
      congr 1
      unfold chi
      exact Finset.prod_congr rfl fun i hi => by rw [h i (Finset.mem_inter.mp hi).2]
    · intro x y h
      dsimp only
      rw [hg x y h]
      congr 1
      unfold chi
      exact Finset.prod_congr rfl fun i hi => by rw [h i (Finset.mem_inter.mp hi).2]
  · simp only [hsub, ↓reduceIte]
    exact fourierCoeff_eq_zero_of_not_subset hfg hsub

/-- **Exact Multiplicativity of Fourier `L₁` Norm on Disjoint Coordinates:**
`L₁(f · g) = L₁(f) · L₁(g)` whenever `f` and `g` depend on disjoint variable sets `A, B`. -/
theorem fourierL1_mul_disjoint {n : Nat} {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    {f g : (Fin n → Bool) → ℚ} (hf : DependsOnlyOn A f) (hg : DependsOnlyOn B g) :
    fourierL1 (fun x => f x * g x) = fourierL1 f * fourierL1 g := by
  unfold fourierL1
  have hsum_A : ∑ S : Finset (Fin n), |fourierCoeff f S| =
      ∑ S ∈ A.powerset, |fourierCoeff f S| := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro S _ hnot
    rw [Finset.mem_powerset] at hnot
    simp [fourierCoeff_eq_zero_of_not_subset hf hnot]
  have hsum_B : ∑ S : Finset (Fin n), |fourierCoeff g S| =
      ∑ S ∈ B.powerset, |fourierCoeff g S| := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro S _ hnot
    rw [Finset.mem_powerset] at hnot
    simp [fourierCoeff_eq_zero_of_not_subset hg hnot]
  have hsum_AB : ∑ S : Finset (Fin n), |fourierCoeff (fun x => f x * g x) S| =
      ∑ S ∈ (A ∪ B).powerset, |fourierCoeff f (S ∩ A)| * |fourierCoeff g (S ∩ B)| := by
    calc
      ∑ S : Finset (Fin n), |fourierCoeff (fun x => f x * g x) S|
          = ∑ S ∈ (A ∪ B).powerset, |fourierCoeff (fun x => f x * g x) S| := by
            refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
            intro S _ hnot
            rw [Finset.mem_powerset] at hnot
            rw [fourierCoeff_mul_disjoint hdisj hf hg S]
            simp [hnot]
      _ = ∑ S ∈ (A ∪ B).powerset, |fourierCoeff f (S ∩ A)| * |fourierCoeff g (S ∩ B)| := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [Finset.mem_powerset] at hS
            rw [fourierCoeff_mul_disjoint hdisj hf hg S]
            simp [hS, abs_mul]
  rw [hsum_A, hsum_B, hsum_AB, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun S _ => (S ∩ A, S ∩ B)) ?_ ?_ ?_ ?_
  · intro S _
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.mem_powerset] at hS₁ hS₂
    have h1 : S₁ ∩ A = S₂ ∩ A := congrArg Prod.fst heq
    have h2 : S₁ ∩ B = S₂ ∩ B := congrArg Prod.snd heq
    have hs1 : S₁ = (S₁ ∩ A) ∪ (S₁ ∩ B) := by
      rw [← Finset.inter_union_distrib_left]; exact (Finset.inter_eq_left.mpr hS₁).symm
    have hs2 : S₂ = (S₂ ∩ A) ∪ (S₂ ∩ B) := by
      rw [← Finset.inter_union_distrib_left]; exact (Finset.inter_eq_left.mpr hS₂).symm
    rw [hs1, hs2, h1, h2]
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rw [Finset.mem_powerset] at hp1 hp2
    refine ⟨p.1 ∪ p.2, Finset.mem_powerset.mpr (Finset.union_subset_union hp1 hp2), ?_⟩
    ext1
    · simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp1,
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hp2 hdisj.symm),
        Finset.union_empty]
    · simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp2,
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hp1 hdisj),
        Finset.empty_union]
  · intro _ _; rfl

/-- Exact expectation and Fourier `L₁` multiplicativity across a list of pairwise disjoint functions. -/
theorem expect_and_fourierL1_list_prod_disjoint {n : Nat}
    (fs : List (Finset (Fin n) × ((Fin n → Bool) → ℚ)))
    (hdep : ∀ p ∈ fs, DependsOnlyOn p.1 p.2)
    (hpw : fs.Pairwise (fun p q => Disjoint p.1 q.1)) :
    expect (unifDist (Fin n → Bool)) (fun x => (fs.map (fun p => p.2 x)).prod) =
      (fs.map (fun p => expect (unifDist (Fin n → Bool)) p.2)).prod ∧
    fourierL1 (fun x => (fs.map (fun p => p.2 x)).prod) =
      (fs.map (fun p => fourierL1 p.2)).prod := by
  induction fs with
  | nil =>
      simp only [List.map_nil, List.prod_nil, fourierL1_const, abs_one, and_true]
      unfold expect
      simp [(unifDist (Fin n → Bool)).sum_one]
  | cons p ps ih =>
      obtain ⟨hdisj, hpw'⟩ := List.pairwise_cons.mp hpw
      have hp_dep : DependsOnlyOn p.1 p.2 := hdep p List.mem_cons_self
      have hps_dep : ∀ q ∈ ps, DependsOnlyOn q.1 q.2 :=
        fun q hq => hdep q (List.mem_cons_of_mem p hq)
      obtain ⟨ihE, ihL1⟩ := ih hps_dep hpw'
      let U : Finset (Fin n) := ps.foldr (fun q acc => q.1 ∪ acc) ∅
      have hdisjU_aux : ∀ (qs : List (Finset (Fin n) × ((Fin n → Bool) → ℚ))),
          (∀ q ∈ qs, Disjoint p.1 q.1) →
          Disjoint p.1 (qs.foldr (fun q acc => q.1 ∪ acc) ∅) := by
        intro qs
        induction qs with
        | nil => intro _; simp
        | cons q qs ihq =>
            intro hq
            simp only [List.foldr_cons]
            exact Finset.disjoint_union_right.mpr
              ⟨hq q List.mem_cons_self, ihq (fun r hr => hq r (List.mem_cons_of_mem q hr))⟩
      have hdisjU : Disjoint p.1 U := hdisjU_aux ps hdisj
      have hprod_dep_aux : ∀ (qs : List (Finset (Fin n) × ((Fin n → Bool) → ℚ))),
          (∀ q ∈ qs, DependsOnlyOn q.1 q.2) →
          DependsOnlyOn (qs.foldr (fun q acc => q.1 ∪ acc) ∅)
            (fun x => (qs.map (fun q => q.2 x)).prod) := by
        intro qs
        induction qs with
        | nil => intro _ x y _; simp
        | cons q qs ihq =>
            intro hqs x y hxy
            dsimp only
            simp only [List.map_cons, List.prod_cons]
            have hq : q.2 x = q.2 y :=
              hqs q List.mem_cons_self x y (fun i hi => hxy i (Finset.mem_union_left _ hi))
            have hrest : (qs.map (fun r => r.2 x)).prod = (qs.map (fun r => r.2 y)).prod :=
              ihq (fun r hr => hqs r (List.mem_cons_of_mem q hr)) x y
                (fun i hi => hxy i (Finset.mem_union_right _ hi))
            rw [hq, hrest]
      have hprod_dep : DependsOnlyOn U (fun x => (ps.map (fun q => q.2 x)).prod) :=
        hprod_dep_aux ps hps_dep
      simp only [List.map_cons, List.prod_cons]
      constructor
      · rw [expect_mul_disjoint_unif hdisjU hp_dep hprod_dep, ihE]
      · rw [fourierL1_mul_disjoint hdisjU hp_dep hprod_dep, ihL1]

/-- A single literal indicator `1[x l.var = l.neg] = (1/2) * (1 + sign(l.neg) * χ_{l.var}(x))`. -/
def literalFalseInd {n : Nat} (l : Literal n) (x : Fin n → Bool) : ℚ :=
  (1 / 2 : ℚ) * (1 + boolSign l.neg * boolSign (x l.var))

/-- `literalFalseInd l x` is `1` when `x l.var = l.neg` and `0` otherwise. -/
theorem literalFalseInd_eq {n : Nat} (l : Literal n) (x : Fin n → Bool) :
    literalFalseInd l x = if x l.var = l.neg then 1 else 0 := by
  unfold literalFalseInd boolSign
  cases l.neg <;> cases x l.var <;> norm_num

/-- `literalFalseInd l` depends only on `{l.var}`. -/
theorem literalFalseInd_dependsOnlyOn {n : Nat} (l : Literal n) :
    DependsOnlyOn ({l.var} : Finset (Fin n)) (literalFalseInd l) := by
  intro x y hxy
  unfold literalFalseInd
  rw [hxy l.var (Finset.mem_singleton_self _)]

/-- Uniform expectation of `literalFalseInd l` is `1/2`. -/
theorem expect_unif_literalFalseInd {n : Nat} (l : Literal n) :
    expect (unifDist (Fin n → Bool)) (literalFalseInd l) = 1 / 2 := by
  have hfun : literalFalseInd l = fun x => (1 / 2 : ℚ) + ((1 / 2 : ℚ) * boolSign l.neg) * chi {l.var} x := by
    funext x; unfold literalFalseInd; simp [chi_singleton]; ring
  rw [hfun]
  have hlin : expect (unifDist (Fin n → Bool))
      (fun x => (1 / 2 : ℚ) + ((1 / 2 : ℚ) * boolSign l.neg) * chi {l.var} x) =
      (1 / 2 : ℚ) * expect (unifDist (Fin n → Bool)) (fun _ => 1) +
        ((1 / 2 : ℚ) * boolSign l.neg) * expect (unifDist (Fin n → Bool)) (chi {l.var}) := by
    unfold expect
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hlin, expect_unif_chi]
  have h1 : expect (unifDist (Fin n → Bool)) (fun _ => 1) = 1 := by
    unfold expect; simp [(unifDist (Fin n → Bool)).sum_one]
  rw [h1]
  simp [Finset.singleton_ne_empty]

/-- Exact Fourier `L₁` norm of `literalFalseInd l` is `1`. -/
theorem fourierL1_literalFalseInd {n : Nat} (l : Literal n) :
    fourierL1 (literalFalseInd l) = 1 := by
  have hcoeff : ∀ S : Finset (Fin n),
      fourierCoeff (literalFalseInd l) S =
        if S = ∅ then 1 / 2
        else if S = {l.var} then (1 / 2 : ℚ) * boolSign l.neg
        else 0 := by
    intro S
    have hfun : literalFalseInd l =
        fun x => (1 / 2 : ℚ) * chi ∅ x + ((1 / 2 : ℚ) * boolSign l.neg) * chi {l.var} x := by
      funext x; unfold literalFalseInd; simp [chi_singleton]; ring
    rw [hfun, fourierCoeff_add, fourierCoeff_smul, fourierCoeff_smul]
    have hc1 : fourierCoeff (chi (∅ : Finset (Fin n))) S = if ∅ = S then 1 else 0 :=
      expect_unif_chi_mul ∅ S
    have hc2 : fourierCoeff (chi ({l.var} : Finset (Fin n))) S = if {l.var} = S then 1 else 0 :=
      expect_unif_chi_mul {l.var} S
    rw [hc1, hc2]
    by_cases h0 : S = ∅
    · subst h0
      simp [Finset.singleton_ne_empty]
    · by_cases h1 : S = {l.var}
      · subst h1
        have hne : (∅ : Finset (Fin n)) ≠ {l.var} := (Finset.singleton_ne_empty l.var).symm
        simp [h0, hne]
      · have hne0 : (∅ : Finset (Fin n)) ≠ S := Ne.symm h0
        have hne1 : ({l.var} : Finset (Fin n)) ≠ S := Ne.symm h1
        simp [h0, h1, hne0, hne1]
  unfold fourierL1
  have hsum : ∑ S : Finset (Fin n), |fourierCoeff (literalFalseInd l) S| =
      |(1 / 2 : ℚ)| + |(1 / 2 : ℚ) * boolSign l.neg| := by
    have hsub : ∀ S : Finset (Fin n), S ∉ ({∅, {l.var}} : Finset (Finset (Fin n))) →
        |fourierCoeff (literalFalseInd l) S| = 0 := by
      intro S hS
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
      rw [hcoeff S]
      simp [hS.1, hS.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({∅, {l.var}} : Finset (Finset (Fin n))))
      (fun S _ hS => hsub S hS)]
    rw [Finset.sum_pair (Finset.singleton_ne_empty l.var).symm]
    rw [hcoeff ∅, hcoeff {l.var}]
    simp [Finset.singleton_ne_empty]
  rw [hsum, abs_mul, abs_boolSign]
  norm_num

/-- `ROClause.falseInd` equals the product of `literalFalseInd` over its literals. -/
theorem ROClause.falseInd_eq_prod {n : Nat} (c : ROClause n) (x : Fin n → Bool) :
    c.falseInd x = (c.lits.map (fun l => literalFalseInd l x)).prod := by
  by_cases h : ∀ l ∈ c.lits, x l.var = l.neg
  · rw [(c.falseInd_eq_one_iff x).mpr h]
    symm
    refine List.prod_eq_one fun q hq => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
    rw [literalFalseInd_eq]
    simp [h l hl]
  · have hf : c.falseInd x = 0 := by
      unfold ROClause.falseInd
      cases hev : c.eval x
      · exfalso
        have h1 : c.falseInd x = 1 := by simp [ROClause.falseInd, hev]
        exact h ((c.falseInd_eq_one_iff x).mp h1)
      · rfl
    rw [hf]
    symm
    push Not at h
    obtain ⟨l, hl, hne⟩ := h
    refine List.prod_eq_zero (List.mem_map.mpr ⟨l, hl, ?_⟩)
    rw [literalFalseInd_eq]
    simp [hne]

/-- `ROClause.falseInd` depends only on `c.vars`. -/
theorem ROClause.falseInd_dependsOnlyOn {n : Nat} (c : ROClause n) :
    DependsOnlyOn c.vars c.falseInd := by
  intro x y hxy
  rw [c.falseInd_eq_prod, c.falseInd_eq_prod]
  congr 1
  refine List.map_congr_left fun l hl => ?_
  unfold literalFalseInd
  have hmem : l.var ∈ c.vars := List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
  rw [hxy l.var hmem]

/-- `ROClause.evalQ` depends only on `c.vars`. -/
theorem ROClause.evalQ_dependsOnlyOn {n : Nat} (c : ROClause n) :
    DependsOnlyOn c.vars c.evalQ := by
  intro x y hxy
  rw [c.evalQ_eq_one_sub_falseInd, c.evalQ_eq_one_sub_falseInd, c.falseInd_dependsOnlyOn x y hxy]

/-- **Exact Uniform Falsification Probability & Exact Fourier `L₁` Norm of a Single Clause:**
For any read-once clause `c`, `𝔼_U[c.falseInd] = 2^{-|c|}` and **`fourierL1 c.falseInd = 1`**
(independent of the width `|c|`). -/
theorem roClause_falseInd_expect_and_fourierL1 {n : Nat} (c : ROClause n) :
    expect (unifDist (Fin n → Bool)) c.falseInd = (1 : ℚ) / (2 : ℚ) ^ c.width ∧
    fourierL1 c.falseInd = 1 := by
  let fs : List (Finset (Fin n) × ((Fin n → Bool) → ℚ)) :=
    c.lits.map (fun l => ({l.var}, literalFalseInd l))
  have hdep : ∀ p ∈ fs, DependsOnlyOn p.1 p.2 := by
    intro p hp
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hp
    exact literalFalseInd_dependsOnlyOn l
  have hpw : fs.Pairwise (fun p q => Disjoint p.1 q.1) := by
    rw [List.pairwise_map]
    have hpw_vars : (c.lits.map Literal.var).Pairwise (· ≠ ·) := c.vars_nodup
    rw [List.pairwise_map] at hpw_vars
    refine hpw_vars.imp ?_
    intro l₁ l₂ hne
    exact Finset.disjoint_singleton.mpr hne
  have hfun : c.falseInd = fun x => (fs.map (fun p => p.2 x)).prod := by
    funext x
    rw [c.falseInd_eq_prod]
    simp only [fs, List.map_map]
    rfl
  obtain ⟨hE, hL1⟩ := expect_and_fourierL1_list_prod_disjoint fs hdep hpw
  rw [← hfun] at hE hL1
  constructor
  · rw [hE]
    have hmap : fs.map (fun p => expect (unifDist (Fin n → Bool)) p.2) =
        List.replicate c.width (1 / 2 : ℚ) := by
      simp only [fs, List.map_map, Function.comp_def, expect_unif_literalFalseInd, ROClause.width]
      exact List.map_const'
    rw [hmap, List.prod_replicate, one_div, inv_pow, one_div]
  · rw [hL1]
    have hmap : fs.map (fun p => fourierL1 p.2) = List.replicate c.width (1 : ℚ) := by
      simp only [fs, List.map_map, Function.comp_def, fourierL1_literalFalseInd, ROClause.width]
      exact List.map_const'
    rw [hmap, List.prod_replicate, one_pow]

/-- Exact uniform falsification probability of a read-once clause: `𝔼_U[c.falseInd] = 2^{-|c|}`. -/
theorem roClause_falseInd_expect_unif {n : Nat} (c : ROClause n) :
    expect (unifDist (Fin n → Bool)) c.falseInd = (1 : ℚ) / (2 : ℚ) ^ c.width :=
  (roClause_falseInd_expect_and_fourierL1 c).1

/-- Exact Fourier `L₁` norm of `c.falseInd` equals `1` for every clause width `|c|`. -/
theorem roClause_falseInd_fourierL1 {n : Nat} (c : ROClause n) :
    fourierL1 c.falseInd = 1 :=
  (roClause_falseInd_expect_and_fourierL1 c).2

/-- Exact uniform satisfaction probability of a single read-once clause: `1 - 2^{-|c|}`. -/
theorem roClause_expect_unif {n : Nat} (c : ROClause n) :
    expect (unifDist (Fin n → Bool)) c.evalQ = 1 - (1 : ℚ) / (2 : ℚ) ^ c.width := by
  have h : expect (unifDist (Fin n → Bool)) c.evalQ +
      expect (unifDist (Fin n → Bool)) c.falseInd = 1 := by
    unfold expect
    rw [← Finset.sum_add_distrib]
    calc
      ∑ x : Fin n → Bool, ((unifDist (Fin n → Bool)).p x * c.evalQ x +
          (unifDist (Fin n → Bool)).p x * c.falseInd x)
          = ∑ x : Fin n → Bool, (unifDist (Fin n → Bool)).p x * (c.evalQ x + c.falseInd x) :=
            Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x : Fin n → Bool, (unifDist (Fin n → Bool)).p x := by
            simp [c.evalQ_add_falseInd]
      _ = 1 := (unifDist (Fin n → Bool)).sum_one
  linarith [roClause_falseInd_expect_unif c]

/-- Exact Fourier `L₁` norm of a single clause satisfaction indicator `c.evalQ`:
equals `2 - 2 / 2^{|c|}` for nonempty clauses, and `0` for the empty clause. -/
theorem roClause_evalQ_fourierL1 {n : Nat} (c : ROClause n) :
    fourierL1 c.evalQ = if c.width = 0 then 0 else 2 - 2 / (2 : ℚ) ^ c.width := by
  by_cases hw : c.width = 0
  · simp only [hw, ↓reduceIte]
    have hnil : c.lits = [] := List.eq_nil_of_length_eq_zero hw
    have hz : c.evalQ = fun _ => 0 := by
      funext x; simp [ROClause.evalQ, ROClause.eval, hnil]
    rw [hz, fourierL1_const, abs_zero]
  · simp only [hw, ↓reduceIte]
    have hcoeff : ∀ S : Finset (Fin n),
        fourierCoeff c.evalQ S = (if S = ∅ then 1 else 0) - fourierCoeff c.falseInd S := by
      intro S
      have hfun : c.evalQ = fun x => (1 : ℚ) + (-1 : ℚ) * c.falseInd x := by
        funext x; rw [c.evalQ_eq_one_sub_falseInd]; ring
      rw [hfun, fourierCoeff_add, fourierCoeff_const, fourierCoeff_smul]
      ring
    have h0 : fourierCoeff c.falseInd ∅ = (1 : ℚ) / (2 : ℚ) ^ c.width := by
      rw [fourierCoeff_empty, roClause_falseInd_expect_unif]
    have h0_le : (1 : ℚ) / (2 : ℚ) ^ c.width ≤ 1 := by
      have hp : (1 : ℚ) ≤ (2 : ℚ) ^ c.width := by
        have : 1 ≤ 2 ^ c.width := Nat.one_le_pow _ _ (by decide)
        exact_mod_cast this
      exact div_le_one_of_le₀ hp (by positivity)
    unfold fourierL1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    have hne_sum : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), |fourierCoeff c.evalQ S| =
        ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), |fourierCoeff c.falseInd S| := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
      rw [hcoeff S]
      simp [hne]
    rw [hne_sum, hcoeff ∅, h0]
    simp only [↓reduceIte]
    have hrest : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), |fourierCoeff c.falseInd S| =
        1 - (1 : ℚ) / (2 : ℚ) ^ c.width := by
      have htot := roClause_falseInd_fourierL1 c
      unfold fourierL1 at htot
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n))), h0,
        abs_of_nonneg (by positivity)] at htot
      linarith
    rw [hrest, abs_of_nonneg (by linarith)]
    ring

/-- Upper bound `fourierL1 c.evalQ ≤ 2` for every read-once clause `c`. -/
theorem roClause_evalQ_fourierL1_le_two {n : Nat} (c : ROClause n) :
    fourierL1 c.evalQ ≤ 2 := by
  rw [roClause_evalQ_fourierL1]
  split_ifs
  · norm_num
  · have hpos : (0 : ℚ) ≤ 2 / (2 : ℚ) ^ c.width := by positivity
    linarith

/-- `probEvent D E` equals `expect D (fun x => if E x then 1 else 0)`. -/
theorem probEvent_eq_expect_ite {α : Type} [Fintype α] (D : Dist α) (E : α → Bool) :
    probEvent D E = expect D (fun x => if E x then 1 else 0) := by
  unfold probEvent expect
  refine Finset.sum_congr rfl fun x _ => ?_
  cases h : E x <;> simp [h]

/-- **Exact Uniform Acceptance Probability and Fourier `L₁` Norm of a Read-Once CNF:**
`Pr_U[f(x) = 1] = ∏_{C ∈ f} (1 - 2^{-|C|})` and `L₁(f) = ∏_{C ∈ f} L₁(C) ≤ 2^{|f|}`. -/
theorem rocnf_expect_unif_and_fourierL1 {n : Nat} (f : ROCNF n) :
    probEvent (unifDist (Fin n → Bool)) f.eval =
      (f.clauses.map (fun c => 1 - (1 : ℚ) / (2 : ℚ) ^ c.width)).prod ∧
    fourierL1 f.evalQ = (f.clauses.map (fun c => fourierL1 c.evalQ)).prod := by
  let fs : List (Finset (Fin n) × ((Fin n → Bool) → ℚ)) :=
    f.clauses.map (fun c => (c.vars, c.evalQ))
  have hdep : ∀ p ∈ fs, DependsOnlyOn p.1 p.2 := by
    intro p hp
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
    exact c.evalQ_dependsOnlyOn
  have hpw : fs.Pairwise (fun p q => Disjoint p.1 q.1) := by
    rw [List.pairwise_map]
    exact f.disjoint_clauses
  have hfun : f.evalQ = fun x => (fs.map (fun p => p.2 x)).prod := by
    funext x
    rw [f.evalQ_eq_prod]
    simp only [fs, List.map_map]
    rfl
  obtain ⟨hE, hL1⟩ := expect_and_fourierL1_list_prod_disjoint fs hdep hpw
  rw [← hfun] at hE hL1
  constructor
  · rw [probEvent_eq_expect_ite]
    change expect (unifDist (Fin n → Bool)) f.evalQ = _
    rw [hE]
    simp [fs, List.map_map, Function.comp_def, roClause_expect_unif]
  · rw [hL1]
    simp [fs, List.map_map, Function.comp_def]

/-- Exact uniform acceptance probability of a read-once CNF: `∏_{C ∈ f} (1 - 2^{-|C|})`. -/
theorem rocnf_expect_unif {n : Nat} (f : ROCNF n) :
    probEvent (unifDist (Fin n → Bool)) f.eval =
      (f.clauses.map (fun c => 1 - (1 : ℚ) / (2 : ℚ) ^ c.width)).prod :=
  (rocnf_expect_unif_and_fourierL1 f).1

/-- Exact Fourier `L₁` norm of a read-once CNF: `∏_{C ∈ f} L₁(C)`. -/
theorem rocnf_fourierL1 {n : Nat} (f : ROCNF n) :
    fourierL1 f.evalQ = (f.clauses.map (fun c => fourierL1 c.evalQ)).prod :=
  (rocnf_expect_unif_and_fourierL1 f).2

/-- Upper bound `fourierL1 f.evalQ ≤ 2 ^ f.clauses.length` for every read-once CNF `f`. -/
theorem rocnf_fourierL1_le_two_pow {n : Nat} (f : ROCNF n) :
    fourierL1 f.evalQ ≤ (2 : ℚ) ^ f.clauses.length := by
  rw [rocnf_fourierL1]
  induction f.clauses with
  | nil => simp
  | cons c cs ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      have h1 : 0 ≤ fourierL1 c.evalQ := fourierL1_nonneg _
      have h2 : fourierL1 c.evalQ ≤ 2 := roClause_evalQ_fourierL1_le_two c
      have h3 : 0 ≤ (cs.map (fun d => fourierL1 d.evalQ)).prod :=
        List.prod_nonneg (by
          intro q hq; obtain ⟨d, _, rfl⟩ := List.mem_map.mp hq; exact fourierL1_nonneg _)
      exact mul_le_mul h2 ih h3 (by norm_num)

end FourierAnalysis

/-! ## Section 3: `k`-Wise Independence, `ε`-Biased Spaces, & Explicit `GF(2^d)` Generators -/

section PseudorandomSpaces

/-- A distribution `D` on `{0, 1}^n` is **`k`-wise independent** if its projection onto every
coordinate subset `S : Finset (Fin n)` of size `|S| ≤ k` is the exact uniform distribution on
`S → Bool`. -/
def IsKWiseIndep {n : Nat} (D : Dist (Fin n → Bool)) (k : Nat) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ k →
    mapDist (fun x : Fin n → Bool => fun i : S => x i.1) D = unifDist (S → Bool)

/-- A distribution `D` on `{0, 1}^n` is **`ε`-biased** if every nonempty parity character has
expectation of magnitude at most `ε`. -/
def IsEpsBiased {n : Nat} (D : Dist (Fin n → Bool)) (ε : ℚ) : Prop :=
  ∀ S : Finset (Fin n), S ≠ ∅ → |expect D (chi S)| ≤ ε

/-- The uniform distribution on `{0, 1}^n` is `0`-biased. -/
theorem unifDist_isEpsBiased_zero (n : Nat) :
    IsEpsBiased (unifDist (Fin n → Bool)) 0 := by
  intro S hS
  rw [expect_unif_chi]
  simp [hS]

/-- Monotonicity of `IsEpsBiased` in `ε`. -/
theorem IsEpsBiased.mono {n : Nat} {D : Dist (Fin n → Bool)} {ε₁ ε₂ : ℚ}
    (h : IsEpsBiased D ε₁) (hle : ε₁ ≤ ε₂) : IsEpsBiased D ε₂ :=
  fun S hS => le_trans (h S hS) hle

/-- If `D` is `k`-wise independent, then `𝔼_D[f] = 𝔼_U[f]` for every function `f` depending only
on a subset `S` of size `≤ k`. -/
theorem isKWiseIndep_expect_eq_unif {n : Nat} {D : Dist (Fin n → Bool)} {k : Nat}
    (hD : IsKWiseIndep D k) {S : Finset (Fin n)} (hS : S.card ≤ k)
    {f : (Fin n → Bool) → ℚ} (hf : DependsOnlyOn S f) :
    expect D f = expect (unifDist (Fin n → Bool)) f := by
  let proj : (Fin n → Bool) → (S → Bool) := fun x i => x i.1
  let fS : (S → Bool) → ℚ := fun u => f (fun i => if h : i ∈ S then u ⟨i, h⟩ else false)
  have hfac : ∀ x : Fin n → Bool, f x = fS (proj x) := fun x =>
    hf x _ fun i hi => by simp [proj, hi]
  have hunif_proj : mapDist proj (unifDist (Fin n → Bool)) = unifDist (S → Bool) := by
    let e := splitBitsEquiv S
    refine mapDist_unif_of_regular proj
      (Fintype.card ((Finset.univ \ S : Finset (Fin n)) → Bool)) fun u => ?_
    refine Finset.card_bij (fun x _ => (e x).2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      apply e.injective
      ext1
      · change proj x₁ = proj x₂; rw [hx₁, hx₂]
      · exact heq
    · intro v _
      refine ⟨e.symm (u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · funext i; simp [proj, e, splitBitsEquiv, i.2]
      · simp [e]
  have h1 : expect D f = expect (mapDist proj D) fS := by
    rw [expect_mapDist]
    exact Finset.sum_congr rfl fun x _ => by rw [hfac x]
  have h2 : expect (unifDist (Fin n → Bool)) f =
      expect (mapDist proj (unifDist (Fin n → Bool))) fS := by
    rw [expect_mapDist]
    exact Finset.sum_congr rfl fun x _ => by rw [hfac x]
  rw [h1, h2, hD S hS, hunif_proj]

/-- If `D` is `k`-wise independent, then every nonempty parity character of weight `≤ k` vanishes. -/
theorem isKWiseIndep_expect_chi_zero {n : Nat} {D : Dist (Fin n → Bool)} {k : Nat}
    (hD : IsKWiseIndep D k) {S : Finset (Fin n)} (hS : S.card ≤ k) (hne : S ≠ ∅) :
    expect D (chi S) = 0 := by
  have hdep : DependsOnlyOn S (chi S) := fun x y hxy =>
    Finset.prod_congr rfl fun i hi => by rw [hxy i hi]
  rw [isKWiseIndep_expect_eq_unif hD hS hdep, expect_unif_chi]
  simp [hne]

/-- **Fundamental Fourier Fooling Bound for `ε`-Biased Spaces:**
For any `ε`-biased distribution `D` and any function `f : (Fin n → Bool) → ℚ`,
`|𝔼_D[f] - 𝔼_U[f]| ≤ ε * fourierL1NonEmpty f ≤ ε * fourierL1 f`. -/
theorem epsBiased_expect_sub_le {n : Nat} {D : Dist (Fin n → Bool)} {ε : ℚ}
    (hD : IsEpsBiased D ε) (f : (Fin n → Bool) → ℚ) :
    |expect D f - expect (unifDist (Fin n → Bool)) f| ≤ ε * fourierL1NonEmpty f := by
  have hexp : expect D f = ∑ S : Finset (Fin n), fourierCoeff f S * expect D (chi S) := by
    unfold expect
    calc
      ∑ x : Fin n → Bool, D.p x * f x
          = ∑ x : Fin n → Bool, D.p x * ∑ S : Finset (Fin n), fourierCoeff f S * chi S x :=
            Finset.sum_congr rfl fun x _ => by rw [fourier_inversion f x]
      _ = ∑ S : Finset (Fin n), fourierCoeff f S * ∑ x : Fin n → Bool, D.p x * chi S x := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => by ring
  have hdiff : expect D f - expect (unifDist (Fin n → Bool)) f =
      ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourierCoeff f S * expect D (chi S) := by
    rw [hexp, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n))),
      fourierCoeff_empty]
    have h0 : expect D (chi (∅ : Finset (Fin n))) = 1 := by
      unfold expect; simp [chi_empty, D.sum_one]
    rw [h0, mul_one, add_sub_cancel_left]
  rw [hdiff]
  calc
    |∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourierCoeff f S * expect D (chi S)|
        ≤ ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), |fourierCoeff f S * expect D (chi S)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), |fourierCoeff f S| * |expect D (chi S)| := by
          refine Finset.sum_congr rfl fun S _ => abs_mul _ _
    _ ≤ ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), |fourierCoeff f S| * ε := by
          refine Finset.sum_le_sum fun S hS => ?_
          exact mul_le_mul_of_nonneg_left (hD S (Finset.mem_erase.mp hS).1) (abs_nonneg _)
    _ = ε * fourierL1NonEmpty f := by
          unfold fourierL1NonEmpty
          rw [← Finset.sum_mul, mul_comm]

/-- Corollary using the full `fourierL1 f` norm. -/
theorem epsBiased_expect_sub_le_l1 {n : Nat} {D : Dist (Fin n → Bool)} {ε : ℚ}
    (hD : IsEpsBiased D ε) (hε : 0 ≤ ε) (f : (Fin n → Bool) → ℚ) :
    |expect D f - expect (unifDist (Fin n → Bool)) f| ≤ ε * fourierL1 f :=
  le_trans (epsBiased_expect_sub_le hD f)
    (mul_le_mul_of_nonneg_left (fourierL1NonEmpty_le_fourierL1 f) hε)

/-- For any distribution `D`, `|𝔼_D[χ_S]| ≤ 1`. -/
theorem abs_expect_chi_le_one {n : Nat} (D : Dist (Fin n → Bool)) (S : Finset (Fin n)) :
    |expect D (chi S)| ≤ 1 := by
  unfold expect
  calc
    |∑ x : Fin n → Bool, D.p x * chi S x|
        ≤ ∑ x : Fin n → Bool, |D.p x * chi S x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : Fin n → Bool, D.p x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (D.nonneg x), abs_chi, mul_one]
    _ = 1 := D.sum_one

/-- Coordinatewise XOR of two independent distributions preserves `ε`-bias. -/
theorem isEpsBiased_xor_left {n : Nat} {D₁ D₂ : Dist (Fin n → Bool)} {ε : ℚ}
    (h₁ : IsEpsBiased D₁ ε) (hε : 0 ≤ ε) :
    IsEpsBiased (mapDist (fun p : (Fin n → Bool) × (Fin n → Bool) =>
      fun i => xor (p.1 i) (p.2 i)) (prodDist D₁ D₂)) ε := by
  intro S hS
  rw [expect_mapDist]
  have hfac : expect (prodDist D₁ D₂) (fun p => chi S (fun i => xor (p.1 i) (p.2 i))) =
      expect D₁ (chi S) * expect D₂ (chi S) := by
    unfold expect prodDist
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [prodDist]
    rw [chi_xor]; ring
  rw [hfac, abs_mul]
  calc
    |expect D₁ (chi S)| * |expect D₂ (chi S)|
        ≤ ε * 1 := mul_le_mul (h₁ S hS) (abs_expect_chi_le_one D₂ S) (abs_nonneg _) hε
    _ = ε := mul_one ε

/-! ### Explicit `GF(2^d)` Linear Coordinates, `k`-Wise Generator, & AGHP `ε`-Biased Generator -/

/-- Prime instance for `2`. -/
instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

-- `Fintype` instance for `GaloisField 2 d` derived from `Finite`.
noncomputable instance instFintypeGaloisFieldTwo (d : Nat) : Fintype (GaloisField 2 d) :=
  Fintype.ofFinite (GaloisField 2 d)

-- Classical `DecidableEq` instance for `GaloisField 2 d`.
noncomputable instance instDecidableEqGaloisFieldTwo (d : Nat) : DecidableEq (GaloisField 2 d) :=
  Classical.decEq (GaloisField 2 d)

/-- Cardinality of `GaloisField 2 d` equals `2 ^ d` for `d ≥ 1`. -/
theorem card_galoisField_two {d : Nat} (hd : 0 < d) :
    Fintype.card (GaloisField 2 d) = 2 ^ d := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 d (Nat.ne_of_gt hd)

/-- `Module.finrank (ZMod 2) (GaloisField 2 d) = d` for `d ≥ 1`. -/
theorem finrank_galoisField_two {d : Nat} (hd : 0 < d) :
    Module.finrank (ZMod 2) (GaloisField 2 d) = d := by
  have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 d)
  rw [ZMod.card 2, card_galoisField_two hd] at hcard
  exact Nat.pow_right_injective (by decide : 1 < 2) hcard.symm

/-- Noncomputable `ZMod 2`-linear equivalence `GaloisField 2 d ≃ₗ[ZMod 2] (Fin d → ZMod 2)`
for `d ≥ 1`. -/
noncomputable def gf2CoordEquiv (d : Nat) (hd : 0 < d) :
    GaloisField 2 d ≃ₗ[ZMod 2] (Fin d → ZMod 2) :=
  (Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 d) (finrank_galoisField_two hd)).equivFun

/-- Bit-vector equivalence `(Fin d → Bool) ≃ GaloisField 2 d` for `d ≥ 1`. -/
noncomputable def bitsToGF2Equiv (d : Nat) (hd : 0 < d) :
    (Fin d → Bool) ≃ GaloisField 2 d :=
  (Equiv.piCongrRight fun _ =>
    { toFun := fun b => if b then (1 : ZMod 2) else 0
      invFun := fun z => decide (z = 1)
      left_inv := fun b => by cases b <;> decide
      right_inv := fun z => by fin_cases z <;> rfl }).trans
    (gf2CoordEquiv d hd).toEquiv.symm

/-- Inner product over `GF(2^d)` as a `ZMod 2`-bilinear bit `⟨u, v⟩₂ : Bool`. -/
noncomputable def gf2DotBit {d : Nat} (hd : 0 < d) (u v : GaloisField 2 d) : Bool :=
  decide ((∑ j : Fin d, gf2CoordEquiv d hd u j * gf2CoordEquiv d hd v j) = 1)

/-- Additivity of `gf2DotBit` in the first argument (`gf2DotBit (u₁ + u₂) v = xor ...`). -/
theorem gf2DotBit_add_left {d : Nat} (hd : 0 < d) (u₁ u₂ v : GaloisField 2 d) :
    gf2DotBit hd (u₁ + u₂) v = xor (gf2DotBit hd u₁ v) (gf2DotBit hd u₂ v) := by
  unfold gf2DotBit
  have hsum : (∑ j : Fin d, gf2CoordEquiv d hd (u₁ + u₂) j * gf2CoordEquiv d hd v j) =
      (∑ j : Fin d, gf2CoordEquiv d hd u₁ j * gf2CoordEquiv d hd v j) +
      (∑ j : Fin d, gf2CoordEquiv d hd u₂ j * gf2CoordEquiv d hd v j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, Pi.add_apply, add_mul]
  rw [hsum]
  generalize (∑ j : Fin d, gf2CoordEquiv d hd u₁ j * gf2CoordEquiv d hd v j) = a
  generalize (∑ j : Fin d, gf2CoordEquiv d hd u₂ j * gf2CoordEquiv d hd v j) = b
  fin_cases a <;> fin_cases b <;> decide

/-- `gf2DotBit hd 0 v = false`. -/
@[simp] theorem gf2DotBit_zero_left {d : Nat} (hd : 0 < d) (v : GaloisField 2 d) :
    gf2DotBit hd 0 v = false := by
  unfold gf2DotBit
  simp

/-- Finite sum version of `gf2DotBit` additivity in the first argument under `boolSign`. -/
theorem prod_boolSign_gf2DotBit {ι : Type} {d : Nat} (hd : 0 < d) (S : Finset ι)
    (u : ι → GaloisField 2 d) (v : GaloisField 2 d) :
    (∏ i ∈ S, boolSign (gf2DotBit hd (u i) v)) = boolSign (gf2DotBit hd (∑ i ∈ S, u i) v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [boolSign]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, gf2DotBit_add_left, boolSign_xor, ih]

/-- Nondegeneracy of `gf2DotBit`: for every nonzero `u : GaloisField 2 d`, the sum of
`boolSign (gf2DotBit hd u v)` over all `v : GaloisField 2 d` vanishes. -/
theorem sum_boolSign_gf2DotBit_eq_zero {d : Nat} (hd : 0 < d) {u : GaloisField 2 d}
    (hu : u ≠ 0) :
    (∑ v : GaloisField 2 d, boolSign (gf2DotBit hd u v)) = 0 := by
  have hcu : gf2CoordEquiv d hd u ≠ 0 := fun h0 =>
    hu ((gf2CoordEquiv d hd).injective (h0.trans (map_zero _).symm))
  have hex : ∃ j₀ : Fin d, gf2CoordEquiv d hd u j₀ = 1 := by
    by_contra h
    push Not at h
    apply hcu
    funext j
    have hj := h j
    generalize gf2CoordEquiv d hd u j = z at hj ⊢
    fin_cases z
    · rfl
    · exact absurd rfl hj
  obtain ⟨j₀, hj₀⟩ := hex
  let e_j0 : Fin d → ZMod 2 := fun j => if j = j₀ then 1 else 0
  let δ : GaloisField 2 d := (gf2CoordEquiv d hd).symm e_j0
  have hshift : ∀ v : GaloisField 2 d, gf2DotBit hd u (v + δ) = !(gf2DotBit hd u v) := by
    intro v
    unfold gf2DotBit
    have hadd : (∑ j : Fin d, gf2CoordEquiv d hd u j * gf2CoordEquiv d hd (v + δ) j) =
        (∑ j : Fin d, gf2CoordEquiv d hd u j * gf2CoordEquiv d hd v j) + 1 := by
      have hcoord : ∀ j : Fin d, gf2CoordEquiv d hd (v + δ) j =
          gf2CoordEquiv d hd v j + e_j0 j := fun j => by
        rw [map_add, Pi.add_apply, LinearEquiv.apply_symm_apply]
      simp_rw [hcoord, mul_add, Finset.sum_add_distrib]
      congr 1
      have hsing : ∀ j : Fin d, gf2CoordEquiv d hd u j * e_j0 j =
          if j = j₀ then 1 else 0 := by
        intro j
        by_cases hjj : j = j₀
        · subst hjj; simp [e_j0, hj₀]
        · simp [e_j0, hjj]
      simp_rw [hsing]
      simp only [Finset.sum_ite_eq' Finset.univ j₀, Finset.mem_univ, ↓reduceIte]
    rw [hadd]
    generalize (∑ j : Fin d, gf2CoordEquiv d hd u j * gf2CoordEquiv d hd v j) = a
    fin_cases a <;> decide
  let transl : GaloisField 2 d ≃ GaloisField 2 d := Equiv.addRight δ
  have hneg : (∑ v : GaloisField 2 d, boolSign (gf2DotBit hd u v)) =
      -(∑ v : GaloisField 2 d, boolSign (gf2DotBit hd u v)) := by
    calc
      ∑ v : GaloisField 2 d, boolSign (gf2DotBit hd u v)
          = ∑ v : GaloisField 2 d, boolSign (gf2DotBit hd u (transl v)) :=
            (Equiv.sum_comp transl _).symm
      _ = ∑ v : GaloisField 2 d, -boolSign (gf2DotBit hd u v) :=
            Finset.sum_congr rfl fun v _ => by simp [transl, hshift v]
      _ = -(∑ v : GaloisField 2 d, boolSign (gf2DotBit hd u v)) := by rw [Finset.sum_neg_distrib]
  linarith

/-- **AGHP Powering `ε`-Biased Generator over `GF(2^d)` (`aghpGen`):**
maps `(x, y) ∈ GF(2^d) × GF(2^d)` to the `n`-bit string `i ↦ ⟨x^i, y⟩₂`. -/
noncomputable def aghpGen (d n : Nat) (hd : 0 < d) (p : GaloisField 2 d × GaloisField 2 d) :
    Fin n → Bool :=
  fun i => gf2DotBit hd (p.1 ^ i.1) p.2

/-- Bit-vector wrapper for `aghpGen` taking a `2 * d`-bit seed `Fin (2 * d) → Bool`. -/
noncomputable def aghpBitGen (d n : Nat) (hd : 0 < d) (seed : Fin (2 * d) → Bool) :
    Fin n → Bool :=
  let u : Fin d → Bool := fun j => seed ⟨j.1, by omega⟩
  let v : Fin d → Bool := fun j => seed ⟨d + j.1, by omega⟩
  aghpGen d n hd (bitsToGF2Equiv d hd u, bitsToGF2Equiv d hd v)

/-- Splitting equivalence `(Fin (2 * d) → Bool) ≃ (Fin d → Bool) × (Fin d → Bool)`. -/
private def splitDoubleBits (d : Nat) :
    (Fin (2 * d) → Bool) ≃ (Fin d → Bool) × (Fin d → Bool) where
  toFun s := (fun j => s ⟨j.1, by omega⟩, fun j => s ⟨d + j.1, by omega⟩)
  invFun p i := if h : i.1 < d then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - d, by omega⟩
  left_inv s := by
    funext i
    by_cases h : i.1 < d
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨u, v⟩
    ext j
    · simp [j.isLt]
    · have hnot : ¬ (d + j.1 < d) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; ext; dsimp; omega

/-- **AGHP Powering Bias Theorem (`aghpGen_isEpsBiased`):**
For `d ≥ 1`, `aghpGen d n hd` over uniform `GF(2^d) × GF(2^d)` is `(n / 2^d)`-biased. -/
theorem aghpGen_isEpsBiased (d n : Nat) (hd : 0 < d) :
    IsEpsBiased (mapDist (aghpGen d n hd) (unifDist (GaloisField 2 d × GaloisField 2 d)))
      ((n : ℚ) / (2 : ℚ) ^ d) := by
  intro S hS
  rw [expect_mapDist]
  have hcard : (Fintype.card (GaloisField 2 d × GaloisField 2 d) : ℚ) = ((2 : ℚ) ^ d) ^ 2 := by
    rw [Fintype.card_prod, card_galoisField_two hd]
    push_cast; ring
  unfold expect unifDist
  rw [← Finset.mul_sum, hcard]
  have hchi : ∀ p : GaloisField 2 d × GaloisField 2 d,
      chi S (aghpGen d n hd p) = boolSign (gf2DotBit hd (∑ i ∈ S, p.1 ^ i.1) p.2) := fun p =>
    prod_boolSign_gf2DotBit hd S (fun i => p.1 ^ i.1) p.2
  simp_rw [hchi, Fintype.sum_prod_type]
  let P : Polynomial (GaloisField 2 d) := ∑ i ∈ S, Polynomial.X ^ i.1
  have hP_eval : ∀ x : GaloisField 2 d, P.eval x = ∑ i ∈ S, x ^ i.1 := by
    intro x
    simp [P, Polynomial.eval_finsetSum]
  have hneS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
  let m : Fin n := S.max' hneS
  have hm_mem : m ∈ S := Finset.max'_mem S hneS
  have hP_coeff : P.coeff m.1 = 1 := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    have hite : ∀ i ∈ S, (if m.1 = i.1 then (1 : GaloisField 2 d) else 0) =
        if i = m then 1 else 0 := by
      intro i _
      by_cases h : i = m
      · subst h; simp
      · have hne : m.1 ≠ i.1 := fun heq => h (Fin.ext heq.symm)
        simp [h, hne]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' S m]
    simp [hm_mem]
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hP_coeff
    exact zero_ne_one hP_coeff
  have hP_deg : P.natDegree < n := by
    have hle : P.natDegree ≤ m.1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
      refine Finset.sum_eq_zero fun i hi => ?_
      have him : i.1 ≤ m.1 := Finset.le_max' S i hi
      have hne : k ≠ i.1 := by omega
      simp [hne]
    exact lt_of_le_of_lt hle m.isLt
  have hinner : ∀ x : GaloisField 2 d,
      (∑ y : GaloisField 2 d, boolSign (gf2DotBit hd (∑ i ∈ S, x ^ i.1) y)) =
        if P.eval x = 0 then (2 : ℚ) ^ d else 0 := by
    intro x
    rw [← hP_eval x]
    by_cases h0 : P.eval x = 0
    · simp only [h0, ↓reduceIte, gf2DotBit_zero_left, boolSign, Bool.false_eq_true, Finset.sum_const,
        Finset.card_univ, card_galoisField_two hd, nsmul_eq_mul, mul_one, Nat.cast_pow,
        Nat.cast_ofNat]
    · simp only [h0, ↓reduceIte]
      exact sum_boolSign_gf2DotBit_eq_zero hd h0
  simp_rw [hinner]
  have hroot_card : (Finset.univ.filter (fun x : GaloisField 2 d => P.eval x = 0)).card ≤ n := by
    have hsub : Finset.univ.filter (fun x : GaloisField 2 d => P.eval x = 0) ⊆ P.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      exact (Finset.mem_filter.mp hx).2
    calc
      (Finset.univ.filter (fun x : GaloisField 2 d => P.eval x = 0)).card
          ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ n := Nat.le_of_lt hP_deg
  have hsum_val : (∑ x : GaloisField 2 d, if P.eval x = 0 then (2 : ℚ) ^ d else 0) =
      ((Finset.univ.filter (fun x : GaloisField 2 d => P.eval x = 0)).card : ℚ) * (2 : ℚ) ^ d := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_val, abs_of_nonneg (by positivity), ← one_div]
  have hrcQ : ((Finset.univ.filter (fun x : GaloisField 2 d => P.eval x = 0)).card : ℚ) ≤ (n : ℚ) := by
    exact_mod_cast hroot_card
  have hpos2 : (0 : ℚ) < (2 : ℚ) ^ d := by positivity
  have hne2 : ((2 : ℚ) ^ d) ≠ 0 := ne_of_gt hpos2
  calc
    1 / ((2 : ℚ) ^ d) ^ 2 *
        (((Finset.univ.filter (fun x : GaloisField 2 d => P.eval x = 0)).card : ℚ) * (2 : ℚ) ^ d)
        = ((Finset.univ.filter (fun x : GaloisField 2 d => P.eval x = 0)).card : ℚ) / (2 : ℚ) ^ d := by
          field_simp [hne2]
    _ ≤ (n : ℚ) / (2 : ℚ) ^ d := div_le_div_of_nonneg_right hrcQ (le_of_lt hpos2)

/-- **Bit-Vector AGHP Bias Theorem (`aghpBitGen_isEpsBiased`):**
`aghpBitGen d n hd` uses `2 * d` seed bits and produces an `(n / 2^d)`-biased distribution on
`Fin n → Bool`. -/
theorem aghpBitGen_isEpsBiased (d n : Nat) (hd : 0 < d) :
    IsEpsBiased (mapDist (aghpBitGen d n hd) (unifDist (Fin (2 * d) → Bool)))
      ((n : ℚ) / (2 : ℚ) ^ d) := by
  let e : (Fin (2 * d) → Bool) ≃ (GaloisField 2 d × GaloisField 2 d) :=
    (splitDoubleBits d).trans (Equiv.prodCongr (bitsToGF2Equiv d hd) (bitsToGF2Equiv d hd))
  have hcomp : mapDist (aghpBitGen d n hd) (unifDist (Fin (2 * d) → Bool)) =
      mapDist (aghpGen d n hd) (mapDist e (unifDist (Fin (2 * d) → Bool))) := by
    rw [mapDist_comp]
    rfl
  rw [hcomp, mapDist_unif_of_bijective e e.bijective]
  exact aghpGen_isEpsBiased d n hd

/-- Degree-`< k` polynomial evaluation over `GF(2^d)`. -/
noncomputable def polyEvalGF2 {d k : Nat} (a : Fin k → GaloisField 2 d) (x : GaloisField 2 d) :
    GaloisField 2 d :=
  ∑ j : Fin k, a j * x ^ j.1

private noncomputable def evalPolyGF2List {d : Nat} (cs : List (GaloisField 2 d)) (x : GaloisField 2 d) :
    GaloisField 2 d :=
  match cs with
  | [] => 0
  | c :: cs' => c + x * evalPolyGF2List cs' x

private noncomputable def addPolyGF2List {d : Nat} :
    List (GaloisField 2 d) → List (GaloisField 2 d) → List (GaloisField 2 d)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addPolyGF2List xs ys

private theorem evalPolyGF2List_add {d : Nat} (xs ys : List (GaloisField 2 d)) (x : GaloisField 2 d) :
    evalPolyGF2List (addPolyGF2List xs ys) x = evalPolyGF2List xs x + evalPolyGF2List ys x := by
  induction xs generalizing ys with
  | nil => simp [addPolyGF2List, evalPolyGF2List]
  | cons a as ih =>
      cases ys with
      | nil => simp [addPolyGF2List, evalPolyGF2List]
      | cons b bs => simp only [addPolyGF2List, evalPolyGF2List, ih bs]; ring

private theorem length_addPolyGF2List {d : Nat} (xs ys : List (GaloisField 2 d)) :
    (addPolyGF2List xs ys).length ≤ max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [addPolyGF2List]
  | cons a as ih =>
      cases ys with
      | nil => simp [addPolyGF2List]
      | cons b bs => simp only [addPolyGF2List, List.length_cons]; have := ih bs; omega

private noncomputable def scalePolyGF2List {d : Nat} (s : GaloisField 2 d)
    (cs : List (GaloisField 2 d)) : List (GaloisField 2 d) :=
  cs.map (s * ·)

private theorem evalPolyGF2List_scale {d : Nat} (s : GaloisField 2 d) (cs : List (GaloisField 2 d))
    (x : GaloisField 2 d) :
    evalPolyGF2List (scalePolyGF2List s cs) x = s * evalPolyGF2List cs x := by
  induction cs with
  | nil => simp [scalePolyGF2List, evalPolyGF2List]
  | cons c cs' ih =>
      simp only [scalePolyGF2List, List.map_cons, evalPolyGF2List]
      rw [show scalePolyGF2List s cs' = cs'.map (s * ·) from rfl] at ih
      rw [ih]; ring

private noncomputable def mulXSubGF2List {d : Nat} (r : GaloisField 2 d)
    (cs : List (GaloisField 2 d)) : List (GaloisField 2 d) :=
  addPolyGF2List (0 :: cs) (scalePolyGF2List (-r) cs)

private theorem evalPolyGF2List_mulXSub {d : Nat} (r : GaloisField 2 d) (cs : List (GaloisField 2 d))
    (x : GaloisField 2 d) :
    evalPolyGF2List (mulXSubGF2List r cs) x = (x - r) * evalPolyGF2List cs x := by
  unfold mulXSubGF2List
  rw [evalPolyGF2List_add, evalPolyGF2List, evalPolyGF2List_scale]; ring

private theorem length_mulXSubGF2 {d : Nat} (r : GaloisField 2 d) (cs : List (GaloisField 2 d)) :
    (mulXSubGF2List r cs).length ≤ cs.length + 1 := by
  unfold mulXSubGF2List
  have h1 := length_addPolyGF2List (0 :: cs) (scalePolyGF2List (-r) cs)
  have h2 : (scalePolyGF2List (-r) cs).length = cs.length := by simp [scalePolyGF2List]
  rw [List.length_cons, h2] at h1; omega

private theorem evalPolyGF2List_eq_polyEvalGF2 {d k : Nat} (cs : List (GaloisField 2 d))
    (hlen : cs.length ≤ k) (x : GaloisField 2 d) :
    polyEvalGF2 (fun j : Fin k => cs.getD j.1 0) x = evalPolyGF2List cs x := by
  induction cs generalizing k with
  | nil => simp [polyEvalGF2, evalPolyGF2List]
  | cons c cs' ih =>
      cases k with
      | zero => simp at hlen
      | succ k' =>
          simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen
          unfold polyEvalGF2
          rw [Fin.sum_univ_succ]
          simp only [List.getD_cons_zero, Fin.val_zero, pow_zero, mul_one,
            Fin.val_succ, List.getD_cons_succ, pow_succ']
          have hfac : (∑ i : Fin k', cs'.getD i.1 0 * (x * x ^ i.1)) =
              x * polyEvalGF2 (fun i : Fin k' => cs'.getD i.1 0) x := by
            unfold polyEvalGF2
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hfac, ih hlen]; rfl

private noncomputable def polyProdGF2List {d : Nat} :
    List (GaloisField 2 d) → List (GaloisField 2 d)
  | [] => [1]
  | r :: rs => mulXSubGF2List r (polyProdGF2List rs)

private theorem length_polyProdGF2List {d : Nat} (rs : List (GaloisField 2 d)) :
    (polyProdGF2List rs).length ≤ rs.length + 1 := by
  induction rs with
  | nil => simp [polyProdGF2List]
  | cons r rs' ih =>
      dsimp only [polyProdGF2List]
      have h := length_mulXSubGF2 r (polyProdGF2List rs')
      simp only [List.length_cons]; omega

private theorem evalPolyGF2List_polyProd {d : Nat} (rs : List (GaloisField 2 d)) (x : GaloisField 2 d) :
    evalPolyGF2List (polyProdGF2List rs) x = (rs.map (fun r => x - r)).prod := by
  induction rs with
  | nil => simp [polyProdGF2List, evalPolyGF2List]
  | cons r rs' ih => simp only [polyProdGF2List, evalPolyGF2List_mulXSub, ih, List.map_cons, List.prod_cons]

/-- Lagrange interpolation surjectivity over `GF(2^d)` on any `s ≤ k` distinct evaluation points. -/
theorem polyEvalGF2_surjective_on_tuples {d k s : Nat} (hs : s ≤ k)
    (u : Fin s → GaloisField 2 d) (hu : Function.Injective u) (v : Fin s → GaloisField 2 d) :
    ∃ a : Fin k → GaloisField 2 d, ∀ i : Fin s, polyEvalGF2 a (u i) = v i := by
  let L : Fin s → List (GaloisField 2 d) := fun i =>
    let rs := ((List.finRange s).filter (fun j => decide (j ≠ i))).map u
    let prod := polyProdGF2List rs
    scalePolyGF2List (v i * (evalPolyGF2List prod (u i))⁻¹) prod
  have hL_len : ∀ i : Fin s, (L i).length ≤ s := by
    intro i
    dsimp only [L, scalePolyGF2List]
    rw [List.length_map]
    have hp := length_polyProdGF2List (((List.finRange s).filter (fun j => decide (j ≠ i))).map u)
    rw [List.length_map] at hp
    have hflt : ((List.finRange s).filter (fun j => decide (j ≠ i))).length < s := by
      have hsub := List.length_filter_le (fun j : Fin s => decide (j ≠ i)) (List.finRange s)
      have hne : (List.finRange s).filter (fun j => decide (j ≠ i)) ≠ List.finRange s := by
        intro heq
        have hi : i ∈ (List.finRange s).filter (fun j => decide (j ≠ i)) := by
          rw [heq]; exact List.mem_finRange i
        simp at hi
      have hlt : ((List.finRange s).filter (fun j => decide (j ≠ i))).length ≠
          (List.finRange s).length := fun hlen =>
        hne (List.Sublist.eq_of_length List.filter_sublist hlen)
      rw [List.length_finRange] at hsub hlt; omega
    omega
  have hL_eval : ∀ i j : Fin s, evalPolyGF2List (L i) (u j) = if j = i then v i else 0 := by
    intro i j
    dsimp only [L]
    rw [evalPolyGF2List_scale]
    set rs := ((List.finRange s).filter (fun j' => decide (j' ≠ i))).map u
    have hnin : u i ∉ rs := by
      intro hm
      obtain ⟨j', hj', heq⟩ := List.mem_map.mp hm
      have hji : j' ≠ i := by simpa using (List.mem_filter.mp hj').2
      exact hji (hu heq)
    have hne0 : evalPolyGF2List (polyProdGF2List rs) (u i) ≠ 0 := by
      rw [evalPolyGF2List_polyProd]
      intro h0
      obtain ⟨r, hr, hsub⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
      exact hnin (sub_eq_zero.mp hsub ▸ hr)
    by_cases hji : j = i
    · subst hji; simp [hne0]
    · have hjmem : u j ∈ rs :=
        List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hji]⟩, rfl⟩
      have h0 : evalPolyGF2List (polyProdGF2List rs) (u j) = 0 := by
        rw [evalPolyGF2List_polyProd]
        exact List.prod_eq_zero (List.mem_map.mpr ⟨u j, hjmem, sub_self _⟩)
      simp only [hji, ↓reduceIte, h0, mul_zero]
  let total : List (GaloisField 2 d) := (List.finRange s).foldr (fun i acc => addPolyGF2List (L i) acc) []
  have hsum_finRange : ∀ (m : Nat) (g : Fin m → GaloisField 2 d),
      ((List.finRange m).map g).sum = ∑ i : Fin m, g i := fun m => by
    induction m with
    | zero => intro g; simp
    | succ m ih =>
        intro g
        rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ, List.map_map]
        exact congrArg (_ + ·) (ih (fun i => g i.succ))
  have htotal_eval : ∀ x : GaloisField 2 d, evalPolyGF2List total x = ∑ i : Fin s, evalPolyGF2List (L i) x := by
    intro x
    have hgen : ∀ (xs : List (Fin s)),
        evalPolyGF2List (xs.foldr (fun i acc => addPolyGF2List (L i) acc) []) x =
          (xs.map (fun i => evalPolyGF2List (L i) x)).sum := fun xs => by
      induction xs with
      | nil => simp [evalPolyGF2List]
      | cons i xs ih => simp only [List.foldr_cons, evalPolyGF2List_add, ih, List.map_cons, List.sum_cons]
    exact (hgen (List.finRange s)).trans (hsum_finRange s _)
  have htotal_len : total.length ≤ s := by
    have hgen : ∀ (xs : List (Fin s)),
        (xs.foldr (fun i acc => addPolyGF2List (L i) acc) []).length ≤ s := fun xs => by
      induction xs with
      | nil => simp
      | cons i xs ih => exact le_trans (length_addPolyGF2List _ _) (max_le (hL_len i) ih)
    exact hgen (List.finRange s)
  refine ⟨fun j : Fin k => total.getD j.1 0, fun i => ?_⟩
  rw [evalPolyGF2List_eq_polyEvalGF2 total (le_trans htotal_len hs), htotal_eval]
  have hterm : ∀ j : Fin s, evalPolyGF2List (L j) (u i) = if i = j then v j else 0 := fun j => hL_eval j i
  simp_rw [hterm]
  rw [Finset.sum_ite_eq Finset.univ i v]
  simp

/-- Exact `k`-wise uniformity of `polyEvalGF2` on any `s ≤ k` distinct points in `GF(2^d)`. -/
theorem kWisePolyGF2_uniform_on_tuples {d k s : Nat} (hs : s ≤ k)
    (u : Fin s → GaloisField 2 d) (hu : Function.Injective u) :
    mapDist (fun a : Fin k → GaloisField 2 d => fun i : Fin s => polyEvalGF2 a (u i))
      (unifDist (Fin k → GaloisField 2 d)) = unifDist (Fin s → GaloisField 2 d) := by
  let φ : (Fin k → GaloisField 2 d) → (Fin s → GaloisField 2 d) := fun a i => polyEvalGF2 a (u i)
  have hadd : ∀ a b : Fin k → GaloisField 2 d, φ (a + b) = φ a + φ b := by
    intro a b; funext i; simp only [φ, polyEvalGF2, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  let kerCard : Nat := (Finset.univ.filter (fun a : Fin k → GaloisField 2 d => φ a = 0)).card
  refine mapDist_unif_of_regular φ kerCard fun v => ?_
  obtain ⟨a₀, ha₀⟩ := polyEvalGF2_surjective_on_tuples hs u hu v
  have ha₀' : φ a₀ = v := funext ha₀
  refine Finset.card_bij (fun a _ => a - a₀) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have hsub : φ (a - a₀) + φ a₀ = φ a := by rw [← hadd (a - a₀) a₀, sub_add_cancel]
    rw [ha, ha₀'] at hsub
    exact add_right_cancel (by rwa [zero_add])
  · intro a₁ _ a₂ _ heq; exact sub_left_inj.mp heq
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    refine ⟨a + a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right a a₀⟩
    rw [hadd, ha, ha₀', zero_add]

/-- **Explicit `k`-Wise Independent Generator over `GF(2^d)` (`kWiseGF2Gen`):**
For `d ≥ 1` with `n ≤ 2 ^ d`, maps a `k * d`-bit seed (decoded as `a : Fin k → GF(2^d)`) to
`n` bits by evaluating `polyEvalGF2 a` at `n` distinct field elements and taking coordinate `0`. -/
noncomputable def kWiseGF2Gen (d k n : Nat) (hd : 0 < d) (hn : n ≤ 2 ^ d)
    (a : Fin k → GaloisField 2 d) : Fin n → Bool :=
  let pts : Fin (2 ^ d) ≃ GaloisField 2 d :=
    (Fintype.equivFinOfCardEq (card_galoisField_two hd)).symm
  fun i => decide (gf2CoordEquiv d hd (polyEvalGF2 a (pts ⟨i.1, lt_of_lt_of_le i.isLt hn⟩)) ⟨0, hd⟩ = 1)

/-- Bit-vector wrapper for `kWiseGF2Gen` taking a `k * d`-bit seed `Fin (k * d) → Bool`. -/
noncomputable def kWiseGF2BitGen (d k n : Nat) (hd : 0 < d) (hn : n ≤ 2 ^ d)
    (seed : Fin (k * d) → Bool) : Fin n → Bool :=
  let a : Fin k → GaloisField 2 d := fun r =>
    bitsToGF2Equiv d hd (fun j => seed ⟨r.1 * d + j.1, by
      have h1 : r.1 * d + j.1 < r.1 * d + d := Nat.add_lt_add_left j.isLt _
      have h2 : r.1 * d + d = (r.1 + 1) * d := by ring
      have h3 : (r.1 + 1) * d ≤ k * d := Nat.mul_le_mul_right d r.isLt
      omega⟩)
  kWiseGF2Gen d k n hd hn a

private def splitMulBitsEquiv (k d : Nat) :
    (Fin (k * d) → Bool) ≃ (Fin k → Fin d → Bool) where
  toFun s r j := s ⟨r.1 * d + j.1, by
    have h1 : r.1 * d + j.1 < r.1 * d + d := Nat.add_lt_add_left j.isLt _
    have h2 : r.1 * d + d = (r.1 + 1) * d := by ring
    have h3 : (r.1 + 1) * d ≤ k * d := Nat.mul_le_mul_right d r.isLt
    omega⟩
  invFun f i :=
    if hd0 : d = 0 then
      have hi0 : i.1 < 0 := by
        have hlt : i.1 < k * d := i.isLt
        have hkd : k * d = 0 := by rw [hd0, Nat.mul_zero]
        omega
      Fin.elim0 ⟨i.1, hi0⟩
    else
      have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      have hlt_dk : i.1 < d * k := by
        have hlt : i.1 < k * d := i.isLt
        have hcomm : k * d = d * k := Nat.mul_comm k d
        omega
      f ⟨i.1 / d, Nat.div_lt_of_lt_mul hlt_dk⟩
        ⟨i.1 % d, Nat.mod_lt i.1 hdpos⟩
  left_inv s := by
    funext i
    by_cases hd0 : d = 0
    · exfalso
      have hlt : i.1 < k * d := i.isLt
      have hkd : k * d = 0 := by rw [hd0, Nat.mul_zero]
      omega
    · simp only [hd0, ↓reduceDIte]
      congr 1; ext; dsimp
      have hdm := Nat.div_add_mod i.1 d
      rw [Nat.mul_comm] at hdm; exact hdm
  right_inv f := by
    funext r j
    have hd0 : d ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) j.isLt)
    simp only [hd0, ↓reduceDIte]
    have hdiv : (r.1 * d + j.1) / d = r.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hd0), Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (r.1 * d + j.1) % d = j.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    congr 1 <;> ext <;> [exact hdiv; exact hmod]

/-- **Exact `k`-Wise Independence of `kWiseGF2Gen` (`kWiseGF2Gen_isKWiseIndep`):**
For `d ≥ 1` and `n ≤ 2 ^ d`, `kWiseGF2Gen d k n hd hn` produces an exact `k`-wise independent
distribution on `{0, 1}^n`. -/
theorem kWiseGF2Gen_isKWiseIndep (d k n : Nat) (hd : 0 < d) (hn : n ≤ 2 ^ d) :
    IsKWiseIndep (mapDist (kWiseGF2Gen d k n hd hn) (unifDist (Fin k → GaloisField 2 d))) k := by
  intro S hS
  rw [mapDist_comp]
  let pts : Fin (2 ^ d) ≃ GaloisField 2 d :=
    (Fintype.equivFinOfCardEq (card_galoisField_two hd)).symm
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let u : Fin S.card → GaloisField 2 d := fun r =>
    pts ⟨(eS r).1.1, lt_of_lt_of_le (eS r).1.isLt hn⟩
  have hu : Function.Injective u := fun r₁ r₂ heq => by
    have h1 := pts.injective heq
    have h2 : (eS r₁).1.1 = (eS r₂).1.1 := congrArg (Fin.val : Fin (2 ^ d) → Nat) h1
    exact eS.injective (Subtype.ext (Fin.ext h2))
  let bit0 : GaloisField 2 d → Bool := fun z => decide (gf2CoordEquiv d hd z ⟨0, hd⟩ = 1)
  let evalU : (Fin k → GaloisField 2 d) → (Fin S.card → GaloisField 2 d) :=
    fun a r => polyEvalGF2 a (u r)
  let post : (Fin S.card → GaloisField 2 d) → (S → Bool) :=
    fun w i => bit0 (w (eS.symm i))
  have hcomp : mapDist (fun a : Fin k → GaloisField 2 d => fun i : S => kWiseGF2Gen d k n hd hn a i.1)
      (unifDist (Fin k → GaloisField 2 d)) =
      mapDist post (mapDist evalU (unifDist (Fin k → GaloisField 2 d))) := by
    rw [mapDist_comp]
    congr 1
    funext a i
    simp [post, evalU, bit0, u, kWiseGF2Gen, pts]
  rw [hcomp, kWisePolyGF2_uniform_on_tuples hS u hu]
  -- Each bit0 fiber over GF(2^d) has exact size 2^(d-1), so `post` maps uniform to uniform.
  let fiberCard : Nat := 2 ^ (d - 1)
  have hbit0_card : ∀ b : Bool,
      (Finset.univ.filter (fun z : GaloisField 2 d => bit0 z = b)).card = fiberCard := by
    intro b
    let target : ZMod 2 := if b then 1 else 0
    have hfilt : Finset.univ.filter (fun z : GaloisField 2 d => bit0 z = b) =
        Finset.univ.filter (fun z : GaloisField 2 d => gf2CoordEquiv d hd z ⟨0, hd⟩ = target) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bit0, target]
      have h01 : (0 : ZMod 2) ≠ (1 : ZMod 2) := by decide
      generalize gf2CoordEquiv d hd z ⟨0, hd⟩ = c
      have hc01 : c = 0 ∨ c = 1 := by
        fin_cases c
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hc01 with rfl | rfl <;> cases b <;> simp [target, h01, h01.symm]
    rw [hfilt]
    let eC : (Fin d → ZMod 2) ≃ ZMod 2 × (Fin (d - 1) → ZMod 2) :=
      { toFun := fun v => (v ⟨0, hd⟩, fun j => v ⟨j.1 + 1, by omega⟩)
        invFun := fun pr j => if h0 : j.1 = 0 then pr.1 else pr.2 ⟨j.1 - 1, by omega⟩
        left_inv := fun v => by
          funext j; by_cases h0 : j.1 = 0
          · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext h0.symm
          · simp only [h0, ↓reduceDIte]; congr 1; ext; dsimp; omega
        right_inv := fun ⟨c, w⟩ => by
          ext
          · simp
          · rename_i j; simp }
    have hbij : (Finset.univ.filter (fun z : GaloisField 2 d =>
        gf2CoordEquiv d hd z ⟨0, hd⟩ = target)).card =
        Fintype.card (Fin (d - 1) → ZMod 2) := by
      refine Finset.card_bij (fun z _ => (eC (gf2CoordEquiv d hd z)).2) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro z₁ hz₁ z₂ hz₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
        apply (gf2CoordEquiv d hd).injective
        apply eC.injective
        ext1
        · change gf2CoordEquiv d hd z₁ ⟨0, hd⟩ = gf2CoordEquiv d hd z₂ ⟨0, hd⟩
          rw [hz₁, hz₂]
        · exact heq
      · intro w _
        refine ⟨(gf2CoordEquiv d hd).symm (eC.symm (target, w)), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearEquiv.apply_symm_apply]
          change (eC (eC.symm (target, w))).1 = target
          rw [eC.apply_symm_apply]
        · simp [LinearEquiv.apply_symm_apply]
    rw [hbij]
    simp [fiberCard, Fintype.card_pi, ZMod.card 2]
  refine mapDist_unif_of_regular post (fiberCard ^ S.card) fun bvec => ?_
  have hpi : (Finset.univ.filter (fun w : Fin S.card → GaloisField 2 d => post w = bvec)) =
      Fintype.piFinset (fun r : Fin S.card =>
        Finset.univ.filter (fun z : GaloisField 2 d => bit0 z = bvec (eS r))) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h r
      have hi := congrFun h (eS r)
      simpa [post] using hi
    · intro h
      funext i
      simpa [post] using h (eS.symm i)
  rw [hpi, Fintype.card_piFinset]
  simp [hbit0_card]

/-- **Bit-Vector `k`-Wise Independence Theorem (`kWiseGF2BitGen_isKWiseIndep`):**
`kWiseGF2BitGen d k n hd hn` uses `k * d` seed bits (`O(k log n)`) and produces an exact `k`-wise
independent distribution on `{0, 1}^n`. -/
theorem kWiseGF2BitGen_isKWiseIndep (d k n : Nat) (hd : 0 < d) (hn : n ≤ 2 ^ d) :
    IsKWiseIndep (mapDist (kWiseGF2BitGen d k n hd hn) (unifDist (Fin (k * d) → Bool))) k := by
  let e : (Fin (k * d) → Bool) ≃ (Fin k → GaloisField 2 d) :=
    (splitMulBitsEquiv k d).trans (Equiv.piCongrRight fun _ => bitsToGF2Equiv d hd)
  have hcomp : mapDist (kWiseGF2BitGen d k n hd hn) (unifDist (Fin (k * d) → Bool)) =
      mapDist (kWiseGF2Gen d k n hd hn) (mapDist e (unifDist (Fin (k * d) → Bool))) := by
    rw [mapDist_comp]
    rfl
  rw [hcomp, mapDist_unif_of_bijective e e.bijective]
  exact kWiseGF2Gen_isKWiseIndep d k n hd hn

/-- Bridge to `NisanZuckermanExtractorCore.kWisePolyHash_uniform_on_tuples`: for any prime `p`,
degree bound `k`, and `s ≤ k` distinct points in `ZMod p`, `polyEvalZMod` matches exact `s`-wise
uniformity over `ZMod p`. -/
theorem zmod_kWise_bridge {p k s : Nat} [Fact p.Prime] (hs : s ≤ k)
    (u : Fin s → ZMod p) (hu : Function.Injective u) :
    mapDist (fun a : Fin k → ZMod p => fun i : Fin s => polyEvalZMod a (u i))
      (unifDist (Fin k → ZMod p)) = unifDist (Fin s → ZMod p) :=
  kWisePolyHash_uniform_on_tuples hs u hu

end PseudorandomSpaces

/-! ## Section 4: Pseudorandom Restrictions & GMRTV Hybrid-Restriction Triangle Inequality -/

section PseudorandomRestrictions

/-- A restriction on `Fin n`: `alive i = true` keeps coordinate `i` live, while `alive i = false`
fixes coordinate `i` to `fill i`. -/
structure PRRestriction (n : Nat) where
  -- Alive mask (`true` = variable kept live, `false` = variable fixed).
  alive : Fin n → Bool
  -- Assignment used on fixed coordinates (`alive i = false`).
  fill : Fin n → Bool
  deriving DecidableEq

/-- Canonical `Fintype` equivalence between `PRRestriction n` and `(Fin n → Bool) × (Fin n → Bool)`. -/
def prRestrictionEquiv (n : Nat) :
    PRRestriction n ≃ (Fin n → Bool) × (Fin n → Bool) where
  toFun ρ := (ρ.alive, ρ.fill)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance for `PRRestriction n`. -/
instance instFintypePRRestriction (n : Nat) : Fintype (PRRestriction n) :=
  Fintype.ofEquiv _ (prRestrictionEquiv n).symm

/-- `Nonempty` instance for `PRRestriction n`. -/
instance instNonemptyPRRestriction (n : Nat) : Nonempty (PRRestriction n) :=
  ⟨⟨fun _ => false, fun _ => false⟩⟩

/-- Apply restriction `ρ` to a completion `x : Fin n → Bool` on the alive coordinates. -/
def PRRestriction.apply {n : Nat} (ρ : PRRestriction n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => if ρ.alive i then x i else ρ.fill i

/-- Composition of two restrictions `ρ₁` (outer) followed by `ρ₂` (inner on `ρ₁`'s alive variables):
`(ρ₁.comp ρ₂).apply x = ρ₁.apply (ρ₂.apply x)`. -/
def PRRestriction.comp {n : Nat} (ρ₁ ρ₂ : PRRestriction n) : PRRestriction n where
  alive i := ρ₁.alive i && ρ₂.alive i
  fill i := if ρ₁.alive i then ρ₂.fill i else ρ₁.fill i

/-- Semantic composition law `(ρ₁.comp ρ₂).apply x = ρ₁.apply (ρ₂.apply x)`. -/
theorem PRRestriction.apply_comp {n : Nat} (ρ₁ ρ₂ : PRRestriction n) (x : Fin n → Bool) :
    (ρ₁.comp ρ₂).apply x = ρ₁.apply (ρ₂.apply x) := by
  funext i
  unfold PRRestriction.apply PRRestriction.comp
  dsimp only
  by_cases h1 : ρ₁.alive i = true <;> by_cases h2 : ρ₂.alive i = true <;>
    simp [h1, h2]

/-- Pushforward distribution of applying a random restriction `R` to an independent completion `X`. -/
def applyRestrictDist {n : Nat} (R : Dist (PRRestriction n)) (X : Dist (Fin n → Bool)) :
    Dist (Fin n → Bool) :=
  mapDist (fun p : PRRestriction n × (Fin n → Bool) => p.1.apply p.2) (prodDist R X)

/-- Product distribution on `PRRestriction n` from independent alive mask `D_T` and fill `D_y`. -/
def mkRestrictDist {n : Nat} (D_T D_y : Dist (Fin n → Bool)) : Dist (PRRestriction n) :=
  mapDist (fun p : (Fin n → Bool) × (Fin n → Bool) => (⟨p.1, p.2⟩ : PRRestriction n))
    (prodDist D_T D_y)

/-- **Uniformity Invariance under Fixed Mask `T`:**
For ANY fixed alive mask `T : Fin n → Bool`, filling `T` with uniform `U` and `T^c` with
independent uniform `U'` yields the exact uniform distribution on `{0, 1}^n`. -/
theorem apply_fixed_mask_unif {n : Nat} (T : Fin n → Bool) :
    mapDist (fun p : (Fin n → Bool) × (Fin n → Bool) =>
      PRRestriction.apply ⟨T, p.1⟩ p.2)
      (prodDist (unifDist (Fin n → Bool)) (unifDist (Fin n → Bool))) =
      unifDist (Fin n → Bool) := by
  rw [prodDist_unif]
  refine mapDist_unif_of_regular _ (2 ^ n) fun z => ?_
  let e : (Fin n → Bool) ≃ { p : (Fin n → Bool) × (Fin n → Bool) //
      PRRestriction.apply ⟨T, p.1⟩ p.2 = z } :=
    { toFun := fun w =>
        ⟨(fun i => if T i then w i else z i, fun i => if T i then z i else w i), by
          funext i; unfold PRRestriction.apply; dsimp only; by_cases h : T i = true <;> simp [h]⟩
      invFun := fun p i => if T i then p.1.1 i else p.1.2 i
      left_inv := fun w => by funext i; dsimp only; by_cases h : T i = true <;> simp [h]
      right_inv := fun ⟨⟨y, x⟩, h⟩ => by
        ext i
        · cases hTi : T i
          · simp only [hTi, Bool.false_eq_true, ↓reduceIte]
            have hi := congrFun h i
            simpa [PRRestriction.apply, hTi] using hi.symm
          · simp [hTi]
        · cases hTi : T i
          · simp [hTi]
          · simp only [hTi, ↓reduceIte]
            have hi := congrFun h i
            simpa [PRRestriction.apply, hTi] using hi.symm }
  have hcard : (Finset.univ.filter (fun p : (Fin n → Bool) × (Fin n → Bool) =>
      PRRestriction.apply ⟨T, p.1⟩ p.2 = z)).card = Fintype.card (Fin n → Bool) := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr e).symm
  rw [hcard]
  simp [Fintype.card_pi]

/-- Exact expectation under a fixed alive mask `T` and uniform `y, U` equals `𝔼_U[f]`. -/
theorem expect_fixed_mask_unif {n : Nat} (T : Fin n → Bool) (f : (Fin n → Bool) → ℚ) :
    expect (unifDist (Fin n → Bool))
      (fun y => expect (unifDist (Fin n → Bool)) (fun x => f (PRRestriction.apply ⟨T, y⟩ x))) =
      expect (unifDist (Fin n → Bool)) f := by
  have h1 : expect (prodDist (unifDist (Fin n → Bool)) (unifDist (Fin n → Bool)))
      (fun p => f (PRRestriction.apply ⟨T, p.1⟩ p.2)) =
      expect (unifDist (Fin n → Bool))
        (fun y => expect (unifDist (Fin n → Bool)) (fun x => f (PRRestriction.apply ⟨T, y⟩ x))) := by
    unfold expect prodDist
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [← h1, ← expect_mapDist, apply_fixed_mask_unif T]

/-- **Bias Preservation under Pseudorandom Restrictions (`isEpsBiased_restrictApply`):**
If `D_y` is `ε`-biased and `X` is `ε`-biased (for ANY distribution `D_T` on masks!), then
`applyRestrictDist (mkRestrictDist D_T D_y) X` is `ε`-biased! -/
theorem isEpsBiased_restrictApply {n : Nat} (D_T : Dist (Fin n → Bool))
    {D_y X : Dist (Fin n → Bool)} {ε : ℚ}
    (hy : IsEpsBiased D_y ε) (hX : IsEpsBiased X ε) (hε : 0 ≤ ε) :
    IsEpsBiased (applyRestrictDist (mkRestrictDist D_T D_y) X) ε := by
  intro S hS
  unfold applyRestrictDist mkRestrictDist
  rw [expect_mapDist]
  have hsplit : expect (prodDist (mapDist (fun p : (Fin n → Bool) × (Fin n → Bool) =>
      (⟨p.1, p.2⟩ : PRRestriction n)) (prodDist D_T D_y)) X)
      (fun p => chi S (p.1.apply p.2)) =
      ∑ T : Fin n → Bool, D_T.p T *
        (expect X (chi (S.filter (fun i => T i))) *
         expect D_y (chi (S.filter (fun i => !(T i))))) := by
    have hprod_map :
        expect (prodDist (mapDist (fun p : (Fin n → Bool) × (Fin n → Bool) =>
          (⟨p.1, p.2⟩ : PRRestriction n)) (prodDist D_T D_y)) X)
          (fun p => chi S (p.1.apply p.2)) =
        expect (prodDist D_T D_y) (fun q =>
          expect X (fun x => chi S (PRRestriction.apply ⟨q.1, q.2⟩ x))) := by
      let R := mapDist (fun p : (Fin n → Bool) × (Fin n → Bool) => (⟨p.1, p.2⟩ : PRRestriction n))
        (prodDist D_T D_y)
      have hLHS : expect (prodDist R X) (fun p => chi S (p.1.apply p.2)) =
          expect R (fun ρ => expect X (fun x => chi S (ρ.apply x))) := by
        unfold expect prodDist
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by dsimp only; ring
      rw [hLHS]
      exact expect_mapDist
        (fun p : (Fin n → Bool) × (Fin n → Bool) => (⟨p.1, p.2⟩ : PRRestriction n))
        (prodDist D_T D_y)
        (fun ρ => expect X (fun x => chi S (ρ.apply x)))
    rw [hprod_map]
    unfold expect prodDist
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hchi_T : ∀ y x : Fin n → Bool,
        chi S (PRRestriction.apply ⟨T, y⟩ x) =
          chi (S.filter (fun i => T i)) x * chi (S.filter (fun i => !(T i))) y := by
      intro y x
      have hunion : S = S.filter (fun i => T i) ∪ S.filter (fun i => !(T i)) := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter]; cases T i <;> simp
      have hdisj : Disjoint (S.filter (fun i => T i)) (S.filter (fun i => !(T i))) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have hb1 := (Finset.mem_filter.mp h1).2
        have hb2 := (Finset.mem_filter.mp h2).2
        simp [hb1] at hb2
      conv_lhs => rw [hunion, chi_union_disjoint hdisj]
      congr 1
      · unfold chi; refine Finset.prod_congr rfl fun i hi => ?_
        simp [PRRestriction.apply, (Finset.mem_filter.mp hi).2]
      · unfold chi; refine Finset.prod_congr rfl fun i hi => ?_
        have hbf : T i = false := by simpa using (Finset.mem_filter.mp hi).2
        simp [PRRestriction.apply, hbf]
    dsimp only
    simp_rw [hchi_T]
    have hfact :
        (∑ y : Fin n → Bool, D_T.p T * D_y.p y *
          ∑ x : Fin n → Bool, X.p x * (chi (S.filter (fun i => T i)) x * chi (S.filter (fun i => !T i)) y)) =
        D_T.p T * ((∑ x : Fin n → Bool, X.p x * chi (S.filter (fun i => T i)) x) *
          (∑ y : Fin n → Bool, D_y.p y * chi (S.filter (fun i => !T i)) y)) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    exact hfact
  rw [hsplit]
  calc
    |∑ T : Fin n → Bool, D_T.p T *
        (expect X (chi (S.filter (fun i => T i))) * expect D_y (chi (S.filter (fun i => !T i))))|
        ≤ ∑ T : Fin n → Bool, |D_T.p T *
            (expect X (chi (S.filter (fun i => T i))) * expect D_y (chi (S.filter (fun i => !T i))))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ T : Fin n → Bool, D_T.p T * ε := by
          refine Finset.sum_le_sum fun T _ => ?_
          rw [abs_mul, abs_of_nonneg (D_T.nonneg T), abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (D_T.nonneg T)
          by_cases hA : S.filter (fun i => T i) = ∅
          · have hB : S.filter (fun i => !T i) ≠ ∅ := by
              intro hB0
              apply hS
              ext i
              simp only [Finset.notMem_empty, iff_false]
              intro hi
              cases hTi : T i
              · have : i ∈ S.filter (fun j => !T j) := Finset.mem_filter.mpr ⟨hi, by simp [hTi]⟩
                rw [hB0] at this; exact Finset.notMem_empty i this
              · have : i ∈ S.filter (fun j => T j) := Finset.mem_filter.mpr ⟨hi, hTi⟩
                rw [hA] at this; exact Finset.notMem_empty i this
            calc
              |expect X (chi (S.filter (fun i => T i)))| * |expect D_y (chi (S.filter (fun i => !T i)))|
                  ≤ 1 * ε := mul_le_mul (abs_expect_chi_le_one X _) (hy _ hB) (abs_nonneg _) zero_le_one
              _ = ε := one_mul ε
          · calc
              |expect X (chi (S.filter (fun i => T i)))| * |expect D_y (chi (S.filter (fun i => !T i)))|
                  ≤ ε * 1 := mul_le_mul (hX _ hA) (abs_expect_chi_le_one D_y _) (abs_nonneg _) hε
              _ = ε := mul_one ε
    _ = ε := by rw [← Finset.sum_mul, D_T.sum_one, one_mul]

/-- **GMRTV Hybrid-Restriction Triangle Inequality (`gmrtv12_hybrid_triangle`):**
For any function `f`, restriction distribution `R`, and completion distribution `X`,
`|𝔼[f(R.apply X)] - 𝔼[f(U)]|` is bounded by the expected inner fooling error
`𝔼_{ρ ~ R}[|𝔼_X[f(ρ.apply X)] - 𝔼_U[f(ρ.apply U)]|]` plus the outer restriction bias
`|𝔼_{ρ ~ R}[𝔼_U[f(ρ.apply U)]] - 𝔼[f(U)]|`. -/
theorem gmrtv12_hybrid_triangle {n : Nat} (R : Dist (PRRestriction n)) (X : Dist (Fin n → Bool))
    (f : (Fin n → Bool) → ℚ) :
    |expect (applyRestrictDist R X) f - expect (unifDist (Fin n → Bool)) f| ≤
      expect R (fun ρ => |expect X (fun x => f (ρ.apply x)) -
        expect (unifDist (Fin n → Bool)) (fun x => f (ρ.apply x))|) +
      |expect R (fun ρ => expect (unifDist (Fin n → Bool)) (fun x => f (ρ.apply x))) -
        expect (unifDist (Fin n → Bool)) f| := by
  have hRX : expect (applyRestrictDist R X) f =
      expect R (fun ρ => expect X (fun x => f (ρ.apply x))) := by
    unfold applyRestrictDist
    rw [expect_mapDist]
    unfold expect prodDist
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hRX]
  set A := expect R (fun ρ => expect X (fun x => f (ρ.apply x)))
  set B := expect R (fun ρ => expect (unifDist (Fin n → Bool)) (fun x => f (ρ.apply x)))
  set C := expect (unifDist (Fin n → Bool)) f
  have htri : |A - C| ≤ |A - B| + |B - C| := by
    have : A - C = (A - B) + (B - C) := by ring
    rw [this]; exact abs_add_le _ _
  refine le_trans htri (add_le_add ?_ le_rfl)
  have hAB : A - B = ∑ ρ : PRRestriction n,
      R.p ρ * (expect X (fun x => f (ρ.apply x)) -
        expect (unifDist (Fin n → Bool)) (fun x => f (ρ.apply x))) := by
    dsimp only [A, B]; unfold expect
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  rw [hAB]
  calc
    |∑ ρ : PRRestriction n, R.p ρ * (expect X (fun x => f (ρ.apply x)) -
        expect (unifDist (Fin n → Bool)) (fun x => f (ρ.apply x)))|
        ≤ ∑ ρ : PRRestriction n, |R.p ρ * (expect X (fun x => f (ρ.apply x)) -
            expect (unifDist (Fin n → Bool)) (fun x => f (ρ.apply x)))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = expect R (fun ρ => |expect X (fun x => f (ρ.apply x)) -
          expect (unifDist (Fin n → Bool)) (fun x => f (ρ.apply x))|) := by
          unfold expect
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [abs_mul, abs_of_nonneg (R.nonneg ρ)]

/-! ### Syntactic Restriction of `ROClause` and `ROCNF` -/

/-- Whether a read-once clause `c` is already satisfied by the fixed part of restriction `ρ`. -/
def ROClause.satByRestrict {n : Nat} (c : ROClause n) (ρ : PRRestriction n) : Bool :=
  c.lits.any (fun l => !(ρ.alive l.var) && l.eval ρ.fill)

/-- Surviving literals of a read-once clause `c` under alive mask `T : Fin n → Bool`. -/
def ROClause.aliveSubclause {n : Nat} (c : ROClause n) (T : Fin n → Bool) : ROClause n where
  lits := c.lits.filter (fun l => T l.var)
  vars_nodup := by
    have hsub : ((c.lits.filter (fun l => T l.var)).map Literal.var).Sublist (c.lits.map Literal.var) :=
      List.Sublist.map _ List.filter_sublist
    exact hsub.nodup c.vars_nodup

/-- Fixed literals of a read-once clause `c` under alive mask `T : Fin n → Bool`. -/
def ROClause.fixedSubclause {n : Nat} (c : ROClause n) (T : Fin n → Bool) : ROClause n where
  lits := c.lits.filter (fun l => !(T l.var))
  vars_nodup := by
    have hsub : ((c.lits.filter (fun l => !(T l.var))).map Literal.var).Sublist (c.lits.map Literal.var) :=
      List.Sublist.map _ List.filter_sublist
    exact hsub.nodup c.vars_nodup

/-- Exact width split `|c.aliveSubclause T| + |c.fixedSubclause T| = |c|`. -/
theorem ROClause.width_alive_add_fixed {n : Nat} (c : ROClause n) (T : Fin n → Bool) :
    (c.aliveSubclause T).width + (c.fixedSubclause T).width = c.width := by
  rcases c with ⟨ls, hnd⟩
  unfold ROClause.width ROClause.aliveSubclause ROClause.fixedSubclause
  dsimp only
  clear hnd
  induction ls with
  | nil => simp
  | cons l ls ih =>
      simp only [List.filter_cons, List.length_cons]
      cases T l.var <;> simp <;> omega

/-- `c.satByRestrict ρ = false` iff `(c.fixedSubclause ρ.alive).eval ρ.fill = false`. -/
theorem ROClause.satByRestrict_eq_false_iff {n : Nat} (c : ROClause n) (ρ : PRRestriction n) :
    c.satByRestrict ρ = false ↔ (c.fixedSubclause ρ.alive).eval ρ.fill = false := by
  rcases c with ⟨ls, hnd⟩
  unfold ROClause.satByRestrict ROClause.fixedSubclause ROClause.eval
  dsimp only
  clear hnd
  induction ls with
  | nil => simp
  | cons l ls ih =>
      simp only [List.any_cons, List.filter_cons]
      cases hT : ρ.alive l.var with
      | true => simp [ih]
      | false =>
          simp only [Bool.not_false, Bool.true_and, ↓reduceIte, List.any_cons, Bool.or_eq_false_iff]
          rw [ih]

/-- Exact evaluation of a single restricted clause `c.eval (ρ.apply x)`. -/
theorem ROClause.eval_apply {n : Nat} (c : ROClause n) (ρ : PRRestriction n) (x : Fin n → Bool) :
    c.eval (ρ.apply x) = (c.satByRestrict ρ || (c.aliveSubclause ρ.alive).eval x) := by
  rcases c with ⟨ls, hnd⟩
  unfold ROClause.eval ROClause.satByRestrict ROClause.aliveSubclause
  dsimp only
  clear hnd
  induction ls with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.any_cons, List.filter_cons]
      cases hT : ρ.alive l.var with
      | true =>
          have hev : l.eval (ρ.apply x) = l.eval x := by
            unfold Literal.eval PRRestriction.apply; simp [hT]
          simp [hev, ih, Bool.or_left_comm]
      | false =>
          have hev : l.eval (ρ.apply x) = l.eval ρ.fill := by
            unfold Literal.eval PRRestriction.apply; simp [hT]
          simp [hev, ih, Bool.or_assoc]

/-- Syntactic restriction of an `ROCNF` `f` under `ρ : PRRestriction n`: drops clauses satisfied
by `ρ` and retains only the alive literals of each surviving clause. -/
def ROCNF.restrict {n : Nat} (f : ROCNF n) (ρ : PRRestriction n) : ROCNF n where
  clauses := (f.clauses.filter (fun c => !(c.satByRestrict ρ))).map (fun c => c.aliveSubclause ρ.alive)
  disjoint_clauses := by
    rw [List.pairwise_map]
    refine (f.disjoint_clauses.sublist List.filter_sublist).imp ?_
    intro c₁ c₂ hdisj
    refine Disjoint.mono ?_ ?_ hdisj
    · intro v hv
      simp only [ROClause.vars, ROClause.aliveSubclause, List.mem_toFinset, List.mem_map,
        List.mem_filter] at hv ⊢
      obtain ⟨l, ⟨hl, _⟩, rfl⟩ := hv
      exact ⟨l, hl, rfl⟩
    · intro v hv
      simp only [ROClause.vars, ROClause.aliveSubclause, List.mem_toFinset, List.mem_map,
        List.mem_filter] at hv ⊢
      obtain ⟨l, ⟨hl, _⟩, rfl⟩ := hv
      exact ⟨l, hl, rfl⟩

/-- **Exact Semantic Soundness of Syntactic `ROCNF` Restriction (`rocnf_restrict_eval`):**
`(f.restrict ρ).eval x = f.eval (ρ.apply x)` for every `ρ` and `x`. -/
theorem rocnf_restrict_eval {n : Nat} (f : ROCNF n) (ρ : PRRestriction n) (x : Fin n → Bool) :
    (f.restrict ρ).eval x = f.eval (ρ.apply x) := by
  rcases f with ⟨cs, hpw⟩
  unfold ROCNF.eval ROCNF.restrict
  dsimp only
  clear hpw
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.filter_cons, List.all_cons, c.eval_apply ρ x]
      cases hsat : c.satByRestrict ρ with
      | true => simp [ih]
      | false => simp [ih]

/-- Exact rational indicator correspondence for `ROCNF.restrict`. -/
theorem rocnf_restrict_evalQ {n : Nat} (f : ROCNF n) (ρ : PRRestriction n) (x : Fin n → Bool) :
    (f.restrict ρ).evalQ x = f.evalQ (ρ.apply x) := by
  unfold ROCNF.evalQ
  rw [rocnf_restrict_eval]

/-- Single-clause restriction expectation formula:
`𝔼_{x ~ U}[c.evalQ (ρ.apply x)] = 1 - 2^{-|c ∩ T|} * (c.fixedSubclause T).falseInd y`. -/
theorem roClause_restriction_expect {n : Nat} (c : ROClause n) (ρ : PRRestriction n) :
    expect (unifDist (Fin n → Bool)) (fun x => c.evalQ (ρ.apply x)) =
      1 - ((1 : ℚ) / (2 : ℚ) ^ (c.aliveSubclause ρ.alive).width) *
        (c.fixedSubclause ρ.alive).falseInd ρ.fill := by
  cases hsat : c.satByRestrict ρ with
  | true =>
      have h1 : ∀ x, c.evalQ (ρ.apply x) = 1 := fun x => by
        simp [ROClause.evalQ, c.eval_apply ρ x, hsat]
      have h0 : (c.fixedSubclause ρ.alive).falseInd ρ.fill = 0 := by
        unfold ROClause.falseInd
        cases hev : (c.fixedSubclause ρ.alive).eval ρ.fill
        · exfalso
          have := (c.satByRestrict_eq_false_iff ρ).mpr hev
          rw [hsat] at this; cases this
        · rfl
      simp_rw [h1]
      rw [h0, mul_zero, sub_zero]
      unfold expect; simp [(unifDist (Fin n → Bool)).sum_one]
  | false =>
      have hev : (c.fixedSubclause ρ.alive).eval ρ.fill = false :=
        (c.satByRestrict_eq_false_iff ρ).mp hsat
      have h1 : (c.fixedSubclause ρ.alive).falseInd ρ.fill = 1 := by
        simp [ROClause.falseInd, hev]
      have hfun : (fun x => c.evalQ (ρ.apply x)) = (c.aliveSubclause ρ.alive).evalQ := by
        funext x
        simp [ROClause.evalQ, c.eval_apply ρ x, hsat]
      rw [hfun, h1, mul_one, roClause_expect_unif]

/-- **GMRTV Exact Restriction-Expectation Product Formula (`gmrtv12_restriction_expect_eq_prod`):**
For every `f : ROCNF n` and every restriction `ρ = (T, y)`,
`𝔼_{x ~ U}[f(ρ.apply x)] = ∏_{C ∈ f} (1 - 2^{-|C ∩ T|} · I_{C \ T}(y))`. -/
theorem gmrtv12_restriction_expect_eq_prod {n : Nat} (f : ROCNF n) (ρ : PRRestriction n) :
    expect (unifDist (Fin n → Bool)) (fun x => f.evalQ (ρ.apply x)) =
      (f.clauses.map (fun c =>
        1 - ((1 : ℚ) / (2 : ℚ) ^ (c.aliveSubclause ρ.alive).width) *
          (c.fixedSubclause ρ.alive).falseInd ρ.fill)).prod := by
  have h1 : expect (unifDist (Fin n → Bool)) (fun x => f.evalQ (ρ.apply x)) =
      probEvent (unifDist (Fin n → Bool)) (f.restrict ρ).eval := by
    rw [probEvent_eq_expect_ite]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    exact (rocnf_restrict_evalQ f ρ x).symm
  rw [h1, rocnf_expect_unif]
  clear h1
  rcases f with ⟨cs, hpw⟩
  unfold ROCNF.restrict
  dsimp only
  clear hpw
  induction cs with
  | nil => simp
  | cons c cs ih =>
      simp only [List.filter_cons, List.map_cons, List.prod_cons]
      cases hsat : c.satByRestrict ρ with
      | true =>
          have h0 : (c.fixedSubclause ρ.alive).falseInd ρ.fill = 0 := by
            unfold ROClause.falseInd
            cases hev : (c.fixedSubclause ρ.alive).eval ρ.fill
            · exfalso
              have := (c.satByRestrict_eq_false_iff ρ).mpr hev
              rw [hsat] at this; cases this
            · rfl
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h0, mul_zero, sub_zero, one_mul]
          exact ih
      | false =>
          have hev : (c.fixedSubclause ρ.alive).eval ρ.fill = false :=
            (c.satByRestrict_eq_false_iff ρ).mp hsat
          have h1' : (c.fixedSubclause ρ.alive).falseInd ρ.fill = 1 := by
            simp [ROClause.falseInd, hev]
          simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.prod_cons, h1', mul_one]
          rw [ih]

end PseudorandomRestrictions

end PNP.GMRTV12PseudorandomRestrictCore
