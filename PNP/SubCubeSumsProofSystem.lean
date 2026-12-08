/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MaxResWeakeningAndCompleteness
import PNP.SheraliAdamsCore
import PNP.TreeCPCommunicationCore

/-!
# SubCubeSums Proof System, Sherali–Adams Embedding, and `DAG-Res ⊊_p SubCubeSums`

This module formalizes the static `SubCubeSums` proof system and its algebraic and
proof-complexity properties following Filmus, Mahajan, Sood, and Vinyals,
*"MaxSAT Resolution and Subcube Sums"* (*SAT 2020*, LNCS 12178, pp. 295–311,
https://doi.org/10.1007/978-3-030-51825-7_21 ; *ACM Trans. Comput. Log.* 24(1):8, 2023,
https://doi.org/10.1145/3565363 ; preprint https://arxiv.org/abs/2005.11589v3 ):

1. **Section 1 — Combinatorial `SubCubeSums` & Combinatorial Proposition 2.1:**
   A `SubCubeSumsProof F` is a multiset `G` of non-tautologous clauses (subcubes) satisfying
   `violCount F a = 1 + violCount G a` for every Boolean assignment `a`. We prove soundness and
   the combinatorial half of **Proposition 2.1** (`maxResW_to_subCubeSums`): any `MaxResW`
   refutation of a non-tautologous CNF of `m` clauses on `n` variables in `s` steps compiles to
   a `SubCubeSumsProof` of combinatorial size at most `m + max (n - 2) 1 * s - 1`.
2. **Section 2 — Twinned-Variable Algebraic `SubCubeSums`, Propositions 2.1–2.3, &
   `SheraliAdamsCore` Embedding:**
   Using twinned multilinear polynomials `MLPoly (2 * n)` from `PNP.SheraliAdamsCore`, we prove:
   - the algebraic half of **Proposition 2.1** (`maxResW_to_algSubCubeSums`, algebraic size
     `O(m + n * s)` via the explicit weakening polynomial `W(m, A)`),
   - **Proposition 2.2 / Claim 2.1** (`subCubeSums_posDeg_to_algSize` and
     `subCubeSums_negDeg_to_algSize`): a `SubCubeSums` proof of combinatorial size `s` and
     positive (or negative) degree `d` lifts to algebraic size
     `≤ (1 + 3 * (2 ^ d - 1)) * (F.length + s + 1)`,
   - **Proposition 2.3** (`subCubeSums_implicational_completeness`): every nonnegative integer
     function on `{0, 1}^n` decomposes as a sum of point subcubes,
   - direct embeddings into both `PNP.SheraliAdamsCore.SAPolyProof` (`g_i = -1`, `q_j = 0`,
     `α_{A,B} ∈ ℕ`) and standard CNF `PNP.SheraliAdamsCore.SAProof F`.
3. **Section 3 — Subset Cardinality Formulas `SCF_G` (`O(n)` Combinatorial & Algebraic Size):**
   Constructs `BipartiteSCFGraph n` (with an explicit witness for every `n ≥ 5`), formalizes
   `scfCNF G` and the Table-1 vertex subcube families `scfSubcubes G`, and proves **Lemma 4.2**
   (`scf_subCubeSums_linear`: `O(n)` combinatorial and algebraic `SubCubeSums` refutations).
4. **Section 4 — Pigeonhole Principle `PHP_m` (`O(m^4)`) & Unconditional `DAG-Res ⊊_p SubCubeSums`:**
   Formalizes the residual clause multiset `phpDeltaCNF m` directly on the live
   `PNP.PigeonholeTreeResolution.phpCNF m`, proves **Proposition 4.7**, **Theorem 4.5 /
   Corollary 4.6**, and **Corollary 4.8** (`O(m^4)` combinatorial and algebraic `SubCubeSums`
   size via `posDeg ≤ 3` + Proposition 2.2), and pairs them with
   `PNP.TreeCPCommunicationCore.dagRes_php_superpoly_lower_bound` and
   `dagRes_php_exp_lower_bound` to establish unconditional `DAG-Res ⊊_p SubCubeSums`.
-/

namespace PNP.SubCubeSumsProofSystem

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.MaxSATResolutionCore
open PNP.MaxResWeakeningAndCompleteness
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.SheraliAdamsCore
open PNP.TreeCPCommunicationCore
open PNP.BoundedDepthFregeAndInterpolation
open PNP.BussFregePHP
open PNP.AC0FregePHPLowerBound

/-! ## Section 1: Combinatorial `SubCubeSums` & Combinatorial Proposition 2.1 -/

/-- Static combinatorial `SubCubeSums` refutation of `F : CNF n`: a multiset `subcubes` of
non-tautologous clauses satisfying `violCount F a = 1 + violCount subcubes a` for every
assignment `a : Assignment n`. -/
structure SubCubeSumsProof {n : Nat} (F : CNF n) where
  subcubes : CNF n
  nontaut : ∀ c ∈ subcubes, IsTautClause c = false
  viol_eq : ∀ a : Assignment n, violCount F a = 1 + violCount subcubes a

/-- Combinatorial size of a `SubCubeSumsProof`: number of subcubes (with multiplicity). -/
def SubCubeSumsProof.combSize {n : Nat} {F : CNF n} (π : SubCubeSumsProof F) : Nat :=
  π.subcubes.length

/-- Width of a `SubCubeSumsProof`: maximum clause width in `π.subcubes`. -/
def SubCubeSumsProof.width {n : Nat} {F : CNF n} (π : SubCubeSumsProof F) : Nat :=
  cnfWidth π.subcubes

/-- **Unconditional Soundness of `SubCubeSums` (`subCubeSums_sound`):**
If `F` admits a `SubCubeSumsProof`, then `F` is unsatisfiable. -/
theorem subCubeSums_sound {n : Nat} {F : CNF n} (π : SubCubeSumsProof F) :
    F.Unsatisfiable := by
  rw [unsat_iff_one_le_violCount]
  intro a
  rw [π.viol_eq a]; omega

/-- Word-level soundness of `SubCubeSumsProof` against `OptimalProofSystems.unSatWord`. -/
theorem subCubeSums_sound_unSatWord {n : Nat} {F : CNF n} (π : SubCubeSumsProof F) :
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (CNF.toFormula F)) = true :=
  (CNF.unsat_iff_unSatWord F).mp (subCubeSums_sound π)

/-- **Combinatorial Half of Proposition 2.1 (`maxResW_to_subCubeSums`):**
`SubCubeSums` p-simulates `MaxResW` in combinatorial size: any `MaxResWRefutation F` of a
non-tautologous CNF `F` on `n` variables in `s` steps yields a `SubCubeSumsProof F` of
combinatorial size at most `F.length + max (n - 2) 1 * s - 1`. -/
def maxResW_to_subCubeSums {n : Nat} {F : CNF n}
    (hnt : ∀ c ∈ F, IsTautClause c = false) (π : MaxResWRefutation F) :
    SubCubeSumsProof F where
  subcubes := removeFirst [] π.final
  nontaut := fun c hc =>
    maxResWDeriv_preserves_nontaut π.deriv hnt c
      ((perm_cons_removeFirst π.has_empty).symm.subset (List.mem_cons_of_mem [] hc))
  viol_eq := fun a => by
    have hinv := maxResWDeriv_violCount_eq π.deriv a
    have hp := perm_cons_removeFirst π.has_empty
    have hv := violCount_perm hp a
    rw [violCount_cons, violClause_nil] at hv
    omega

/-- Combinatorial size bound for the `MaxResW`-to-`SubCubeSums` compilation (Proposition 2.1). -/
theorem maxResW_to_subCubeSums_combSize_le {n : Nat} {F : CNF n}
    (hnt : ∀ c ∈ F, IsTautClause c = false) (π : MaxResWRefutation F) :
    (maxResW_to_subCubeSums hnt π).combSize ≤ F.length + max (n - 2) 1 * π.size - 1 := by
  dsimp only [maxResW_to_subCubeSums, SubCubeSumsProof.combSize]
  have hp := (perm_cons_removeFirst π.has_empty).length_eq
  simp only [List.length_cons] at hp
  have hle : π.final.length ≤ F.length + max (n - 2) 1 * π.size :=
    maxResWDeriv_length_le π.deriv
  omega

/-- Pure `MaxRes` corollary of combinatorial Proposition 2.1 (`maxRes_to_subCubeSums`). -/
def maxRes_to_subCubeSums {n : Nat} {F : CNF n}
    (hnt : ∀ c ∈ F, IsTautClause c = false) (π : MaxResRefutation F) :
    SubCubeSumsProof F :=
  maxResW_to_subCubeSums hnt (maxResRefutationToMaxResW π)

/-- Combinatorial size bound for pure `MaxRes`-to-`SubCubeSums`. -/
theorem maxRes_to_subCubeSums_combSize_le {n : Nat} {F : CNF n}
    (hnt : ∀ c ∈ F, IsTautClause c = false) (π : MaxResRefutation F) :
    (maxRes_to_subCubeSums hnt π).combSize ≤ F.length + max (n - 2) 1 * π.size - 1 := by
  simpa [maxRes_to_subCubeSums] using
    maxResW_to_subCubeSums_combSize_le hnt (maxResRefutationToMaxResW π)

/-! ## Section 2: Twinned-Variable Algebraic `SubCubeSums`, Propositions 2.1–2.3, & Sherali–Adams -/

/-- Twinned positive variable `x_v` embedded as even index `2 * v` in `Fin (2 * n)`. -/
def twinPos {n : Nat} (v : Fin n) : Fin (2 * n) :=
  ⟨2 * v.val, by omega⟩

/-- Twinned negative variable `x̄_v` embedded as odd index `2 * v + 1` in `Fin (2 * n)`. -/
def twinNeg {n : Nat} (v : Fin n) : Fin (2 * n) :=
  ⟨2 * v.val + 1, by omega⟩

/-- Literal-to-twinned-variable encoding `e`: `e(x_v) = x̄_v` (`twinNeg v`),
`e(¬x_v) = x_v` (`twinPos v`), so `e(l) = 1` iff `l` is falsified. -/
def litTwinVar {n : Nat} (l : Lit n) : Fin (2 * n) :=
  if l.sign then twinNeg l.var else twinPos l.var

/-- Monomial encoding `e(C) = ∏_{l ∈ C} e(l)` in `Monomial (2 * n)`. -/
def clauseTwinMono {n : Nat} (c : Clause n) : Monomial (2 * n) :=
  Monomial.ofList (c.map litTwinVar)

/-- Lift a Boolean assignment `a : Assignment n` to the twinned hypercube `Assignment (2 * n)`
by setting `x_v = a v` and `x̄_v = !(a v)`. -/
def twinAssign {n : Nat} (a : Assignment n) : Assignment (2 * n) :=
  fun i => if i.val % 2 = 0 then a ⟨i.val / 2, by omega⟩ else !(a ⟨i.val / 2, by omega⟩)

/-- Evaluation of `twinAssign a` at `twinPos v` is `a v`. -/
@[simp] theorem twinAssign_pos {n : Nat} (a : Assignment n) (v : Fin n) :
    twinAssign a (twinPos v) = a v := by
  dsimp only [twinAssign, twinPos]
  have hev : (2 * v.val) % 2 = 0 := by omega
  simp only [hev, ↓reduceIte]
  congr 1; apply Fin.ext; dsimp only; omega

/-- Evaluation of `twinAssign a` at `twinNeg v` is `!(a v)`. -/
@[simp] theorem twinAssign_neg {n : Nat} (a : Assignment n) (v : Fin n) :
    twinAssign a (twinNeg v) = !(a v) := by
  dsimp only [twinAssign, twinNeg]
  have hodd : (2 * v.val + 1) % 2 ≠ 0 := by omega
  simp only [hodd, ↓reduceIte]
  congr 2; apply Fin.ext; dsimp only; omega

/-- Evaluation of `twinAssign a` at `litTwinVar l` equals `!(l.eval a)`. -/
theorem twinAssign_litTwinVar {n : Nat} (a : Assignment n) (l : Lit n) :
    twinAssign a (litTwinVar l) = !(l.eval a) := by
  rcases l with ⟨v, (_ | _)⟩ <;> simp [litTwinVar, Lit.eval]

/-- `Monomial.eval` of `clauseTwinMono c` at `twinAssign a` is `true` iff `c` is falsified. -/
theorem clauseTwinMono_eval {n : Nat} (c : Clause n) (a : Assignment n) :
    (clauseTwinMono c).eval (twinAssign a) = !(c.eval a) := by
  cases h : (clauseTwinMono c).eval (twinAssign a)
  · symm; rw [Bool.not_eq_false']
    have hall : ¬ ∀ x ∈ (clauseTwinMono c).vars, twinAssign a x = true := by
      intro ha
      have ht : (clauseTwinMono c).eval (twinAssign a) = true := by
        simp only [Monomial.eval, List.all_eq_true]
        exact ha
      rw [h] at ht; cases ht
    by_contra hcf
    have hcf' : c.eval a = false := by cases hc : c.eval a <;> simp_all
    apply hall
    intro x hx
    rw [clauseTwinMono, Monomial.mem_ofList] at hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    rw [twinAssign_litTwinVar]
    have hle : l.eval a = false := by
      have hany : c.any (fun l' => l'.eval a) = false := hcf'
      cases hlv : l.eval a
      · rfl
      · exfalso
        have ht : c.any (fun l' => l'.eval a) = true := List.any_eq_true.mpr ⟨l, hl, hlv⟩
        rw [hany] at ht; cases ht
    simp [hle]
  · symm; rw [Bool.not_eq_true']
    simp only [Monomial.eval, List.all_eq_true] at h
    cases hc : c.eval a
    · rfl
    · exfalso
      obtain ⟨l, hl, hlv⟩ := List.any_eq_true.mp hc
      have hx : litTwinVar l ∈ (clauseTwinMono c).vars := by
        rw [clauseTwinMono, Monomial.mem_ofList]
        exact List.mem_map.mpr ⟨l, hl, rfl⟩
      have ht := h (litTwinVar l) hx
      rw [twinAssign_litTwinVar, hlv] at ht
      cases ht

/-- Twinned multilinear polynomial encoding of a clause `c`: `e(c) = 1 · clauseTwinMono c`. -/
def clauseTwinPoly {n : Nat} (c : Clause n) : MLPoly (2 * n) :=
  MLPoly.ofMono (clauseTwinMono c) 1

/-- Evaluation of `clauseTwinPoly c` at `twinAssign a` equals `(violClause c a : Int)`. -/
theorem clauseTwinPoly_eval {n : Nat} (c : Clause n) (a : Assignment n) :
    (clauseTwinPoly c).eval (twinAssign a) = (violClause c a : Int) := by
  dsimp only [clauseTwinPoly, MLPoly.ofMono, MLPoly.eval, violClause]
  simp only [show (1 : Int) ≠ 0 by decide, ↓reduceIte, intSum_cons, intSum_nil, Int.add_zero,
    clauseTwinMono_eval]
  cases c.eval a <;> rfl

/-- Sum of `clauseTwinPoly c` over a CNF multiset `F`. -/
def cnfTwinPoly {n : Nat} : CNF n → MLPoly (2 * n)
  | [] => MLPoly.zero (2 * n)
  | c :: cs => (clauseTwinPoly c).add (cnfTwinPoly cs)

/-- Evaluation of `cnfTwinPoly F` at `twinAssign a` equals `(violCount F a : Int)`. -/
theorem cnfTwinPoly_eval {n : Nat} (F : CNF n) (a : Assignment n) :
    (cnfTwinPoly F).eval (twinAssign a) = (violCount F a : Int) := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      simp only [cnfTwinPoly, violCount_cons, MLPoly.eval_add, clauseTwinPoly_eval, ih]
      omega

/-- Twinning Boolean axiom polynomial `1 - x_v - x̄_v` in `MLPoly (2 * n)`. -/
def twinAxiomPoly {n : Nat} (v : Fin n) : MLPoly (2 * n) :=
  ⟨[(Monomial.one (2 * n), 1), (Monomial.var (twinPos v), -1), (Monomial.var (twinNeg v), -1)]⟩

/-- Every twinning axiom `1 - x_v - x̄_v` vanishes on every twinned Boolean assignment. -/
theorem twinAxiomPoly_eval {n : Nat} (v : Fin n) (a : Assignment n) :
    (twinAxiomPoly v).eval (twinAssign a) = 0 := by
  dsimp only [twinAxiomPoly, MLPoly.eval]
  rw [intSum_cons, intSum_cons, intSum_cons, intSum_nil]
  simp only [Monomial.eval, Monomial.one, Monomial.var, List.all_nil, List.all_cons,
    Bool.and_true, twinAssign_pos, twinAssign_neg]
  cases a v <;> decide

/-- A single twinning-axiom multiplier term `coeff · mono · (1 - x_var - x̄_var)`. -/
structure TwinMulTerm (n : Nat) where
  coeff : Int
  mono : Monomial (2 * n)
  var : Fin n
  deriving DecidableEq, Repr

/-- Expand a `TwinMulTerm` into its `3`-monomial polynomial in `MLPoly (2 * n)`. -/
def TwinMulTerm.toMLPoly {n : Nat} (t : TwinMulTerm n) : MLPoly (2 * n) :=
  ⟨[(t.mono, t.coeff),
    (t.mono.mul (Monomial.var (twinPos t.var)), -t.coeff),
    (t.mono.mul (Monomial.var (twinNeg t.var)), -t.coeff)]⟩

/-- Monomial count (with coefficient repetition) contributed by a `TwinMulTerm`: `3 * |coeff|`. -/
def TwinMulTerm.algWeight {n : Nat} (t : TwinMulTerm n) : Nat :=
  3 * t.coeff.natAbs

/-- Sum of `TwinMulTerm.toMLPoly` over a list of twinning-axiom terms. -/
def twinTermsPoly {n : Nat} : List (TwinMulTerm n) → MLPoly (2 * n)
  | [] => MLPoly.zero (2 * n)
  | t :: ts => t.toMLPoly.add (twinTermsPoly ts)

/-- Total algebraic weight of a list of `TwinMulTerm`s. -/
def twinTermsWeight {n : Nat} : List (TwinMulTerm n) → Nat
  | [] => 0
  | t :: ts => t.algWeight + twinTermsWeight ts

/-- Every `TwinMulTerm` evaluates to `0` on every twinned Boolean assignment `twinAssign a`. -/
theorem TwinMulTerm.eval_twinAssign {n : Nat} (t : TwinMulTerm n) (a : Assignment n) :
    t.toMLPoly.eval (twinAssign a) = 0 := by
  dsimp only [TwinMulTerm.toMLPoly, MLPoly.eval]
  rw [intSum_cons, intSum_cons, intSum_cons, intSum_nil]
  simp only [Monomial.eval_mul, Monomial.eval_var, twinAssign_pos, twinAssign_neg]
  cases t.mono.eval (twinAssign a) <;> cases a t.var <;> simp

/-- Every sum of `TwinMulTerm`s vanishes on every twinned Boolean assignment `twinAssign a`. -/
theorem twinTermsPoly_eval_twinAssign {n : Nat} (ts : List (TwinMulTerm n)) (a : Assignment n) :
    (twinTermsPoly ts).eval (twinAssign a) = 0 := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
      simp only [twinTermsPoly, MLPoly.eval_add, t.eval_twinAssign, ih, Int.add_zero]

/-- Algebraic `SubCubeSums` proof in twinned variables `MLPoly (2 * n)` (Filmus–Mahajan–Sood–Vinyals
§2.3): an explicit polynomial identity
`-(∑_{C ∈ F} e(C)) + (∑_{C ∈ subcubes} e(C)) + 1 + ∑_j r_j (1 - x_j - x̄_j) = 0` in `MLPoly (2 * n)`. -/
structure AlgSubCubeSumsProof {n : Nat} (F : CNF n) where
  subcubes : CNF n
  nontaut : ∀ c ∈ subcubes, IsTautClause c = false
  twinTerms : List (TwinMulTerm n)
  identity :
    (((cnfTwinPoly F).neg.add (cnfTwinPoly subcubes)).add
      ((MLPoly.one (2 * n)).add (twinTermsPoly twinTerms))).Equiv (MLPoly.zero (2 * n))

/-- Algebraic reduced size of an `AlgSubCubeSumsProof`: `|F| + |subcubes|`. -/
def AlgSubCubeSumsProof.algReducedSize {n : Nat} {F : CNF n}
    (π : AlgSubCubeSumsProof F) : Nat :=
  F.length + π.subcubes.length

/-- Full unary algebraic size of an `AlgSubCubeSumsProof` including twinning-axiom monomials. -/
def AlgSubCubeSumsProof.algSize {n : Nat} {F : CNF n} (π : AlgSubCubeSumsProof F) : Nat :=
  F.length + π.subcubes.length + 1 + twinTermsWeight π.twinTerms

/-- Every algebraic `SubCubeSums` proof induces a combinatorial `SubCubeSumsProof` of the same
combinatorial size `π.subcubes.length ≤ π.algReducedSize ≤ π.algSize`. -/
def AlgSubCubeSumsProof.toComb {n : Nat} {F : CNF n} (π : AlgSubCubeSumsProof F) :
    SubCubeSumsProof F where
  subcubes := π.subcubes
  nontaut := π.nontaut
  viol_eq := fun a => by
    have hev := MLPoly.eval_eq_of_equiv π.identity (twinAssign a)
    simp only [MLPoly.eval_add, MLPoly.neg, MLPoly.eval_scale, MLPoly.eval_one, MLPoly.eval_zero,
      cnfTwinPoly_eval, twinTermsPoly_eval_twinAssign] at hev
    omega

/-- Relation between combinatorial size, algebraic reduced size, and algebraic size. -/
theorem algSubCubeSums_size_chain {n : Nat} {F : CNF n} (π : AlgSubCubeSumsProof F) :
    π.toComb.combSize + F.length = π.algReducedSize ∧ π.algReducedSize ≤ π.algSize := by
  dsimp only [AlgSubCubeSumsProof.toComb, SubCubeSumsProof.combSize,
    AlgSubCubeSumsProof.algReducedSize, AlgSubCubeSumsProof.algSize]
  omega

/-- Unconditional soundness of algebraic `SubCubeSums`. -/
theorem algSubCubeSums_sound {n : Nat} {F : CNF n} (π : AlgSubCubeSumsProof F) :
    F.Unsatisfiable :=
  subCubeSums_sound π.toComb

private theorem mlPoly_coeff_zero {k : Nat} (m : Monomial k) : (MLPoly.zero k).coeff m = 0 := rfl

private theorem mlPoly_coeff_add {k : Nat} (p q : MLPoly k) (m : Monomial k) :
    (p.add q).coeff m = p.coeff m + q.coeff m :=
  intSum_append p.terms q.terms _

private theorem mlPoly_coeff_scale {k : Nat} (c : Int) (p : MLPoly k) (m : Monomial k) :
    (p.scale c).coeff m = c * p.coeff m := by
  dsimp only [MLPoly.scale, MLPoly.coeff]
  split_ifs with hc
  · subst hc; simp [intSum_nil]
  · rw [intSum_map]
    have hmul : ∀ (xs : List (Monomial k × Int)),
        intSum xs (fun mc => if mc.1 = m then c * mc.2 else 0) =
          c * intSum xs (fun mc => if mc.1 = m then mc.2 else 0) := by
      intro xs
      induction xs with
      | nil => simp [intSum_nil]
      | cons x rest ih =>
          rw [intSum_cons, intSum_cons, ih, Int.mul_add]
          split_ifs <;> simp
    exact hmul p.terms

private theorem mlPoly_coeff_ofMono {k : Nat} (m₀ : Monomial k) (c : Int) (m : Monomial k) :
    (MLPoly.ofMono m₀ c).coeff m = if m₀ = m then c else 0 := by
  by_cases hc : c = 0 <;> by_cases hEq : m₀ = m <;>
    simp [MLPoly.ofMono, MLPoly.coeff, hc, hEq, intSum_cons, intSum_nil]

private theorem mlPoly_coeff_one {k : Nat} (m : Monomial k) :
    (MLPoly.one k).coeff m = if Monomial.one k = m then 1 else 0 := by
  dsimp only [MLPoly.one, MLPoly.coeff]
  rw [intSum_cons, intSum_nil, Int.add_zero]

private theorem mlPoly_coeff_twinTerm {n : Nat} (t : TwinMulTerm n) (m : Monomial (2 * n)) :
    t.toMLPoly.coeff m =
      (if t.mono = m then t.coeff else 0) +
      (if t.mono.mul (Monomial.var (twinPos t.var)) = m then -t.coeff else 0) +
      (if t.mono.mul (Monomial.var (twinNeg t.var)) = m then -t.coeff else 0) := by
  dsimp only [TwinMulTerm.toMLPoly, MLPoly.coeff]
  rw [intSum_cons, intSum_cons, intSum_cons, intSum_nil, Int.add_zero, Int.add_assoc]

private theorem twinTermsPoly_append {n : Nat} (ts₁ ts₂ : List (TwinMulTerm n)) :
    (twinTermsPoly (ts₁ ++ ts₂)).Equiv ((twinTermsPoly ts₁).add (twinTermsPoly ts₂)) := by
  induction ts₁ with
  | nil =>
      intro m; simp [twinTermsPoly, MLPoly.add, MLPoly.zero]
  | cons t rest ih =>
      intro m
      simp only [List.cons_append, twinTermsPoly, mlPoly_coeff_add, ih m]
      omega

private theorem twinTermsWeight_append {n : Nat} (ts₁ ts₂ : List (TwinMulTerm n)) :
    twinTermsWeight (ts₁ ++ ts₂) = twinTermsWeight ts₁ + twinTermsWeight ts₂ := by
  induction ts₁ with
  | nil => simp [twinTermsWeight]
  | cons t rest ih => simp only [List.cons_append, twinTermsWeight, ih]; omega

private theorem cnfTwinPoly_append {n : Nat} (F₁ F₂ : CNF n) :
    (cnfTwinPoly (F₁ ++ F₂)).Equiv ((cnfTwinPoly F₁).add (cnfTwinPoly F₂)) := by
  induction F₁ with
  | nil => intro m; simp [cnfTwinPoly, MLPoly.add, MLPoly.zero]
  | cons c cs ih =>
      intro m; simp only [List.cons_append, cnfTwinPoly, mlPoly_coeff_add, ih m]; omega

private theorem cnfTwinPoly_perm {n : Nat} {F₁ F₂ : CNF n} (hp : F₁.Perm F₂) :
    (cnfTwinPoly F₁).Equiv (cnfTwinPoly F₂) := by
  induction hp with
  | nil => exact MLPoly.Equiv.refl _
  | cons c _ ih =>
      intro m; simp only [cnfTwinPoly, mlPoly_coeff_add, ih m]
  | swap c₁ c₂ cs =>
      intro m; simp only [cnfTwinPoly, mlPoly_coeff_add]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem clauseTwinMono_dedupLits {n : Nat} (c : Clause n) :
    clauseTwinMono (dedupLits c) = clauseTwinMono c := by
  apply Monomial.ext_mem
  intro x
  simp only [clauseTwinMono, Monomial.mem_ofList, List.mem_map, mem_dedupLits]

private theorem clauseTwinMono_cons {n : Nat} (l : Lit n) (c : Clause n) :
    clauseTwinMono (l :: c) = (clauseTwinMono c).mul (Monomial.var (litTwinVar l)) := by
  apply Monomial.ext_mem
  intro x
  simp only [clauseTwinMono, Monomial.mem_ofList, Monomial.mem_mul, Monomial.var,
    List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨l', rfl | hl', rfl⟩
    · exact Or.inr rfl
    · exact Or.inl ⟨l', hl', rfl⟩
  · rintro (⟨l', hl', rfl⟩ | rfl)
    · exact ⟨l', Or.inr hl', rfl⟩
    · exact ⟨l, Or.inl rfl, rfl⟩

private theorem clauseTwinMono_append {n : Nat} (c₁ c₂ : Clause n) :
    clauseTwinMono (c₁ ++ c₂) = (clauseTwinMono c₁).mul (clauseTwinMono c₂) := by
  apply Monomial.ext_mem
  intro x
  simp only [clauseTwinMono, Monomial.mem_ofList, Monomial.mem_mul, List.mem_map, List.mem_append]
  constructor
  · rintro ⟨l, hl | hl, rfl⟩
    · exact Or.inl ⟨l, hl, rfl⟩
    · exact Or.inr ⟨l, hl, rfl⟩
  · rintro (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩)
    · exact ⟨l, Or.inl hl, rfl⟩
    · exact ⟨l, Or.inr hl, rfl⟩

/-- Tautology elimination in `MLPoly (2 * n)`: if `IsTautClause c = true`, then `clauseTwinPoly c`
cancels via a single `TwinMulTerm` of coefficient `1` (`x_v (1 - x_v - x̄_v) = - x_v x̄_v`). -/
private theorem taut_clauseTwinPoly_cancel {n : Nat} {c : Clause n} (ht : IsTautClause c = true) :
    ∃ t : TwinMulTerm n, t.coeff = 1 ∧
      ((clauseTwinPoly c).add t.toMLPoly).Equiv (MLPoly.zero (2 * n)) := by
  obtain ⟨l, hl, hnl⟩ := (isTautClause_eq_true_iff c).mp ht
  let v := l.var
  have hpos_mem : twinPos v ∈ (clauseTwinMono c).vars := by
    rw [clauseTwinMono, Monomial.mem_ofList]
    cases hs : l.sign
    · exact List.mem_map.mpr ⟨l, hl, by simp [litTwinVar, hs, v]⟩
    · exact List.mem_map.mpr ⟨negLit l, hnl, by simp [litTwinVar, negLit, hs, v]⟩
  have hneg_mem : twinNeg v ∈ (clauseTwinMono c).vars := by
    rw [clauseTwinMono, Monomial.mem_ofList]
    cases hs : l.sign
    · exact List.mem_map.mpr ⟨negLit l, hnl, by simp [litTwinVar, negLit, hs, v]⟩
    · exact List.mem_map.mpr ⟨l, hl, by simp [litTwinVar, hs, v]⟩
  let m0 : Monomial (2 * n) := Monomial.ofList ((clauseTwinMono c).vars.filter (· ≠ twinNeg v))
  have hm0_pos : m0.mul (Monomial.var (twinPos v)) = m0 := by
    apply Monomial.ext_mem; intro x
    simp only [Monomial.mem_mul, Monomial.var, List.mem_singleton, m0, Monomial.mem_ofList,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (h | rfl)
      · exact h
      · exact ⟨hpos_mem, by intro h; have hv := congrArg Fin.val h; dsimp [twinPos, twinNeg] at hv; omega⟩
    · exact Or.inl
  have hm0_neg : m0.mul (Monomial.var (twinNeg v)) = clauseTwinMono c := by
    apply Monomial.ext_mem; intro x
    simp only [Monomial.mem_mul, Monomial.var, List.mem_singleton, m0, Monomial.mem_ofList,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (⟨hx, _⟩ | rfl)
      · exact hx
      · exact hneg_mem
    · intro hx
      by_cases hxn : x = twinNeg v
      · exact Or.inr hxn
      · exact Or.inl ⟨hx, hxn⟩
  refine ⟨⟨1, m0, v⟩, rfl, fun m => ?_⟩
  rw [mlPoly_coeff_add, mlPoly_coeff_zero, clauseTwinPoly, mlPoly_coeff_ofMono,
    mlPoly_coeff_twinTerm, hm0_pos, hm0_neg]
  dsimp only
  split_ifs <;> omega

private def negTwinTerms {n : Nat} : List (TwinMulTerm n) → List (TwinMulTerm n)
  | [] => []
  | t :: rest => ⟨-t.coeff, t.mono, t.var⟩ :: negTwinTerms rest

private theorem twinTermsWeight_negTwinTerms {n : Nat} (ts : List (TwinMulTerm n)) :
    twinTermsWeight (negTwinTerms ts) = twinTermsWeight ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
      simp only [negTwinTerms, twinTermsWeight, TwinMulTerm.algWeight, Int.natAbs_neg, ih]

private theorem twinTermsPoly_negTwinTerms {n : Nat} (ts : List (TwinMulTerm n))
    (m : Monomial (2 * n)) :
    (twinTermsPoly (negTwinTerms ts)).coeff m = -(twinTermsPoly ts).coeff m := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
      simp only [negTwinTerms, twinTermsPoly, mlPoly_coeff_add, mlPoly_coeff_twinTerm, ih]
      split_ifs <;> omega

private theorem dropTauts_twinPoly_cancel {n : Nat} (F : CNF n) :
    ∃ ts : List (TwinMulTerm n), twinTermsWeight ts ≤ 3 * F.length ∧
      ((cnfTwinPoly F).add (twinTermsPoly ts)).Equiv (cnfTwinPoly (dropTauts F)) := by
  induction F with
  | nil => exact ⟨[], Nat.le_refl 0, fun m => by simp [dropTauts, cnfTwinPoly, twinTermsPoly]⟩
  | cons c cs ih =>
      obtain ⟨ts, hwt, heq⟩ := ih
      have hdrop : dropTauts (c :: cs) = if IsTautClause c = true then dropTauts cs else c :: dropTauts cs := by
        dsimp only [dropTauts]; cases h : IsTautClause c <;> simp [h]
      rw [hdrop]
      cases ht : IsTautClause c with
      | true =>
          simp only [↓reduceIte]
          obtain ⟨t, hc1, hcan⟩ := taut_clauseTwinPoly_cancel ht
          refine ⟨t :: ts, ?_, fun m => ?_⟩
          · dsimp only [twinTermsWeight, TwinMulTerm.algWeight]; rw [hc1]; simp; omega
          · have h1 := hcan m; have h2 := heq m
            simp only [cnfTwinPoly, twinTermsPoly, mlPoly_coeff_add, mlPoly_coeff_zero] at h1 h2 ⊢
            omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨ts, by simp; omega, fun m => ?_⟩
          have h2 := heq m
          simp only [cnfTwinPoly, mlPoly_coeff_add] at h2 ⊢
          omega

/-- Algebraic weakening chain `W(m, ls)` from Proposition 2.1:
`e(base) = e(base ++ ls) + ∑_{C ∈ weakenChain base ls} e(C) + ∑ ts` with
`twinTermsWeight ts = 3 * ls.length`. -/
private theorem weakenChain_alg_sim {n : Nat} (base : Clause n) (ls : List (Lit n)) :
    ∃ ts : List (TwinMulTerm n), twinTermsWeight ts ≤ 3 * ls.length ∧
      ((clauseTwinPoly base).neg.add
        ((clauseTwinPoly (base ++ ls)).add
          ((cnfTwinPoly (weakenChain base ls)).add (twinTermsPoly ts)))).Equiv
        (MLPoly.zero (2 * n)) := by
  induction ls generalizing base with
  | nil =>
      refine ⟨[], Nat.le_refl 0, fun m => ?_⟩
      simp only [List.append_nil, weakenChain, cnfTwinPoly, twinTermsPoly, MLPoly.neg,
        mlPoly_coeff_add, mlPoly_coeff_scale, mlPoly_coeff_zero]
      omega
  | cons l rest ih =>
      obtain ⟨ts, hwt, heq⟩ := ih (base ++ [l])
      let t : TwinMulTerm n := ⟨1, clauseTwinMono base, l.var⟩
      have ht_eq : ∀ m, ((clauseTwinPoly base).neg.add
          ((clauseTwinPoly (base ++ [l])).add
            ((clauseTwinPoly (base ++ [negLit l])).add t.toMLPoly))).coeff m = 0 := by
        intro m
        have hm1 : clauseTwinMono (base ++ [l]) =
            (clauseTwinMono base).mul (Monomial.var (litTwinVar l)) := by
          rw [clauseTwinMono_append]; apply Monomial.ext_mem; intro x
          simp [clauseTwinMono, Monomial.var]
        have hm2 : clauseTwinMono (base ++ [negLit l]) =
            (clauseTwinMono base).mul (Monomial.var (litTwinVar (negLit l))) := by
          rw [clauseTwinMono_append]; apply Monomial.ext_mem; intro x
          simp [clauseTwinMono, Monomial.var]
        rw [mlPoly_coeff_add, mlPoly_coeff_add, mlPoly_coeff_add, MLPoly.neg, mlPoly_coeff_scale,
          clauseTwinPoly, clauseTwinPoly, clauseTwinPoly,
          mlPoly_coeff_ofMono, mlPoly_coeff_ofMono, mlPoly_coeff_ofMono,
          mlPoly_coeff_twinTerm, hm1, hm2]
        dsimp only [t]
        rcases l with ⟨lv, ls⟩
        cases ls <;>
          simp only [litTwinVar, negLit, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true] <;>
          split_ifs <;> omega
      refine ⟨t :: ts, ?_, fun m => ?_⟩
      · dsimp only [twinTermsWeight, TwinMulTerm.algWeight, t]; simp; omega
      · have h1 := ht_eq m
        have h2 := heq m
        have happ : base ++ l :: rest = (base ++ [l]) ++ rest := by simp [List.append_assoc]
        rw [happ]
        simp only [weakenChain, cnfTwinPoly, twinTermsPoly, MLPoly.neg, mlPoly_coeff_add,
          mlPoly_coeff_scale, mlPoly_coeff_zero] at h1 h2 ⊢
        omega

private theorem splitWeakenStep_alg_sim {n : Nat} {F F' : CNF n} (st : SplitWeakenStep F F') :
    ∃ ts : List (TwinMulTerm n), twinTermsWeight ts ≤ 9 ∧
      ((cnfTwinPoly F).neg.add ((cnfTwinPoly F').add (twinTermsPoly ts))).Equiv
        (MLPoly.zero (2 * n)) := by
  let raw : CNF n := [dedupLits (⟨st.pivot, true⟩ :: st.clause),
    dedupLits (⟨st.pivot, false⟩ :: st.clause)]
  obtain ⟨tsDrop, hwDrop, hDrop⟩ := dropTauts_twinPoly_cancel raw
  let t : TwinMulTerm n := ⟨1, clauseTwinMono st.clause, st.pivot⟩
  have h1 : ∀ m, ((clauseTwinPoly st.clause).neg.add
      ((cnfTwinPoly raw).add t.toMLPoly)).coeff m = 0 := by
    intro m
    dsimp only [raw, cnfTwinPoly, clauseTwinPoly]
    rw [mlPoly_coeff_add, mlPoly_coeff_add, mlPoly_coeff_add, mlPoly_coeff_add, MLPoly.neg,
      mlPoly_coeff_scale, mlPoly_coeff_ofMono, mlPoly_coeff_ofMono, mlPoly_coeff_ofMono,
      mlPoly_coeff_zero, mlPoly_coeff_twinTerm, clauseTwinMono_dedupLits, clauseTwinMono_dedupLits,
      clauseTwinMono_cons, clauseTwinMono_cons]
    dsimp only [t, litTwinVar]
    simp only [↓reduceIte, Bool.false_eq_true]
    split_ifs <;> omega
  refine ⟨t :: negTwinTerms tsDrop, ?_, fun m => ?_⟩
  · dsimp only [twinTermsWeight, TwinMulTerm.algWeight, t, raw] at hwDrop ⊢
    rw [twinTermsWeight_negTwinTerms]; simp at hwDrop ⊢; omega
  · have hpF := cnfTwinPoly_perm (perm_cons_removeFirst st.clause_mem) m
    have hpF' := cnfTwinPoly_perm st.next_perm m
    have happ := cnfTwinPoly_append (dropTauts raw) (removeFirst st.clause F) m
    have hstep := h1 m
    have hdr := hDrop m
    have hneg := twinTermsPoly_negTwinTerms tsDrop m
    have hsw : splitWeakenOutputs st.pivot st.clause = dropTauts raw := rfl
    rw [hsw] at hpF'
    simp only [cnfTwinPoly, twinTermsPoly, MLPoly.neg, mlPoly_coeff_add, mlPoly_coeff_scale,
      mlPoly_coeff_zero] at hpF hpF' happ hstep hdr hneg ⊢
    omega

private theorem clauseWithoutVar_length_le_nontaut {n : Nat} (v : Fin n) {c : Clause n}
    (hnt : IsTautClause c = false) : (clauseWithoutVar v c).length ≤ n := by
  have hnd_vars : ((clauseWithoutVar v c).map Lit.var).Nodup := by
    have hnd : (clauseWithoutVar v c).Nodup := (nodup_dedupLits c).filter _
    have hsub : ∀ l ∈ clauseWithoutVar v c, l ∈ c := fun l hl => by
      dsimp only [clauseWithoutVar] at hl
      exact mem_dedupLits.mp (List.mem_filter.mp hl).1
    have haux : ∀ (ls : List (Lit n)), ls.Nodup → (∀ l ∈ ls, l ∈ c) → (ls.map Lit.var).Nodup := by
      intro ls hnd_ls hsub_ls
      induction ls with
      | nil => exact List.nodup_nil
      | cons a as ih =>
          rw [List.nodup_cons] at hnd_ls
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hnd_ls.2 (fun l hl => hsub_ls l (List.mem_cons_of_mem a hl))⟩
          obtain ⟨b, hb, hvar⟩ := List.mem_map.mp hm
          by_cases hsign : b.sign = a.sign
          · have hab : a = b := by
              rcases a with ⟨av, as'⟩; rcases b with ⟨bv, bs'⟩
              simp at hvar hsign; subst hvar; subst hsign; rfl
            exact hnd_ls.1 (hab ▸ hb)
          · have hnb : b = negLit a := by
              rcases a with ⟨av, (_ | _)⟩ <;> rcases b with ⟨bv, (_ | _)⟩ <;> simp_all [negLit]
            have ht : IsTautClause c = true := (isTautClause_eq_true_iff c).mpr
              ⟨a, hsub_ls a List.mem_cons_self, hnb ▸ hsub_ls b (List.mem_cons_of_mem a hb)⟩
            rw [hnt] at ht; cases ht
    exact haux _ hnd hsub
  have hle := nodup_length_le_of_subset ((clauseWithoutVar v c).map Lit.var) (List.finRange n)
    hnd_vars (fun x _ => List.mem_finRange x)
  simpa only [List.length_map, List.length_finRange] using hle

private theorem maxResStep_alg_sim {n : Nat} {F F' : CNF n} (st : MaxResStep F F') :
    ∃ ts : List (TwinMulTerm n), twinTermsWeight ts ≤ 12 * n + 6 ∧
      ((cnfTwinPoly F).neg.add ((cnfTwinPoly F').add (twinTermsPoly ts))).Equiv
        (MLPoly.zero (2 * n)) := by
  let A := clauseWithoutVar st.pivot st.c₁
  let B := clauseWithoutVar st.pivot st.c₂
  have hA_len : A.length ≤ n := clauseWithoutVar_length_le_nontaut st.pivot st.nontaut₁
  have hB_len : B.length ≤ n := clauseWithoutVar_length_le_nontaut st.pivot st.nontaut₂
  have hc1_mono : clauseTwinMono st.c₁ = clauseTwinMono (⟨st.pivot, true⟩ :: A) := by
    apply Monomial.ext_mem; intro x
    simp only [clauseTwinMono, Monomial.mem_ofList, List.mem_map, List.mem_cons, A,
      clauseWithoutVar, List.mem_filter, mem_dedupLits, decide_eq_true_eq]
    constructor
    · rintro ⟨l, hl, rfl⟩
      by_cases hv : l.var = st.pivot
      · have hs : l.sign = true := by
          cases hls : l.sign
          · exfalso
            have hnt := st.nontaut₁
            have ht : IsTautClause st.c₁ = true := (isTautClause_eq_true_iff st.c₁).mpr
              ⟨⟨st.pivot, true⟩, st.pos_mem, by
                change ⟨st.pivot, false⟩ ∈ st.c₁
                have hleq : l = ⟨st.pivot, false⟩ := by rcases l with ⟨lv, ls⟩; simp at hv hls; subst hv; subst hls; rfl
                exact hleq ▸ hl⟩
            rw [hnt] at ht; cases ht
          · rfl
        have hleq : l = ⟨st.pivot, true⟩ := by rcases l with ⟨lv, ls⟩; simp at hv hs; subst hv; subst hs; rfl
        exact ⟨⟨st.pivot, true⟩, Or.inl rfl, by rw [hleq]⟩
      · exact ⟨l, Or.inr ⟨hl, hv⟩, rfl⟩
    · rintro ⟨l, rfl | ⟨hl, _⟩, rfl⟩
      · exact ⟨⟨st.pivot, true⟩, st.pos_mem, rfl⟩
      · exact ⟨l, hl, rfl⟩
  have hc2_mono : clauseTwinMono st.c₂ = clauseTwinMono (⟨st.pivot, false⟩ :: B) := by
    apply Monomial.ext_mem; intro x
    simp only [clauseTwinMono, Monomial.mem_ofList, List.mem_map, List.mem_cons, B,
      clauseWithoutVar, List.mem_filter, mem_dedupLits, decide_eq_true_eq]
    constructor
    · rintro ⟨l, hl, rfl⟩
      by_cases hv : l.var = st.pivot
      · have hs : l.sign = false := by
          cases hls : l.sign
          · rfl
          · exfalso
            have hnt := st.nontaut₂
            have ht : IsTautClause st.c₂ = true := (isTautClause_eq_true_iff st.c₂).mpr
              ⟨⟨st.pivot, true⟩, by
                have hleq : l = ⟨st.pivot, true⟩ := by rcases l with ⟨lv, ls⟩; simp at hv hls; subst hv; subst hls; rfl
                exact hleq ▸ hl, st.neg_mem⟩
            rw [hnt] at ht; cases ht
        have hleq : l = ⟨st.pivot, false⟩ := by rcases l with ⟨lv, ls⟩; simp at hv hs; subst hv; subst hs; rfl
        exact ⟨⟨st.pivot, false⟩, Or.inl rfl, by rw [hleq]⟩
      · exact ⟨l, Or.inr ⟨hl, hv⟩, rfl⟩
    · rintro ⟨l, rfl | ⟨hl, _⟩, rfl⟩
      · exact ⟨⟨st.pivot, false⟩, st.neg_mem, rfl⟩
      · exact ⟨l, hl, rfl⟩
  obtain ⟨ts1, hw1, heq1⟩ := weakenChain_alg_sim (⟨st.pivot, true⟩ :: A) B
  obtain ⟨ts2, hw2, heq2⟩ := weakenChain_alg_sim (⟨st.pivot, false⟩ :: B) A
  let rawOut : CNF n := (A ++ B) :: weakenChain (⟨st.pivot, true⟩ :: A) B ++
    weakenChain (⟨st.pivot, false⟩ :: B) A
  let dedOut : CNF n := rawOut.map dedupLits
  have hded_eq : (cnfTwinPoly dedOut).Equiv (cnfTwinPoly rawOut) := by
    have hmap : ∀ (G : CNF n), (cnfTwinPoly (G.map dedupLits)).Equiv (cnfTwinPoly G) := by
      intro G
      induction G with
      | nil => exact MLPoly.Equiv.refl _
      | cons c cs ih =>
          intro m
          simp only [List.map_cons, cnfTwinPoly, mlPoly_coeff_add, clauseTwinPoly,
            clauseTwinMono_dedupLits, ih m]
    exact hmap rawOut
  obtain ⟨tsDrop, hwDrop, hDrop⟩ := dropTauts_twinPoly_cancel dedOut
  let tJoin : TwinMulTerm n := ⟨-1, clauseTwinMono (A ++ B), st.pivot⟩
  have hjoin : ∀ m, ((clauseTwinPoly (A ++ B)).add
      ((clauseTwinPoly ((⟨st.pivot, true⟩ :: A) ++ B)).neg.add
        ((clauseTwinPoly ((⟨st.pivot, false⟩ :: B) ++ A)).neg.add tJoin.toMLPoly))).coeff m = 0 := by
    intro m
    have hm1 : clauseTwinMono ((⟨st.pivot, true⟩ :: A) ++ B) =
        (clauseTwinMono (A ++ B)).mul (Monomial.var (twinNeg st.pivot)) := by
      rw [List.cons_append, clauseTwinMono_cons]; rfl
    have hm2 : clauseTwinMono ((⟨st.pivot, false⟩ :: B) ++ A) =
        (clauseTwinMono (A ++ B)).mul (Monomial.var (twinPos st.pivot)) := by
      rw [List.cons_append, clauseTwinMono_cons]
      have hcomm : clauseTwinMono (B ++ A) = clauseTwinMono (A ++ B) := by
        rw [clauseTwinMono_append, clauseTwinMono_append, Monomial.mul_comm]
      rw [hcomm]; rfl
    rw [mlPoly_coeff_add, mlPoly_coeff_add, mlPoly_coeff_add, MLPoly.neg, MLPoly.neg,
      mlPoly_coeff_scale, mlPoly_coeff_scale, clauseTwinPoly, clauseTwinPoly, clauseTwinPoly,
      mlPoly_coeff_ofMono, mlPoly_coeff_ofMono, mlPoly_coeff_ofMono, mlPoly_coeff_twinTerm, hm1, hm2]
    dsimp only [tJoin]
    split_ifs <;> omega
  refine ⟨tJoin :: ((ts1 ++ ts2) ++ negTwinTerms tsDrop), ?_, fun m => ?_⟩
  · have hlen_raw : dedOut.length ≤ 2 * n + 1 := by
      dsimp only [dedOut, rawOut]
      simp only [List.length_map, List.length_append, List.length_cons, weakenChain_length]
      omega
    simp only [twinTermsWeight, twinTermsWeight_append, twinTermsWeight_negTwinTerms,
      TwinMulTerm.algWeight, tJoin]
    omega
  · have hpF1 := cnfTwinPoly_perm (perm_cons_removeFirst st.c₁_mem) m
    have hpF2 := cnfTwinPoly_perm (perm_cons_removeFirst st.c₂_mem) m
    have hpF' := cnfTwinPoly_perm st.next_perm m
    have happF' := cnfTwinPoly_append (maxResOutputs st.pivot A B)
      (removeFirst st.c₂ (removeFirst st.c₁ F)) m
    have hraw_app := cnfTwinPoly_append ((A ++ B) :: weakenChain (⟨st.pivot, true⟩ :: A) B)
      (weakenChain (⟨st.pivot, false⟩ :: B) A) m
    have h1 := heq1 m; have h2 := heq2 m; have hj := hjoin m
    have hd := hded_eq m; have hdr := hDrop m
    have hc1p : (clauseTwinPoly st.c₁).coeff m = (clauseTwinPoly (⟨st.pivot, true⟩ :: A)).coeff m := by
      simp only [clauseTwinPoly, hc1_mono]
    have hc2p : (clauseTwinPoly st.c₂).coeff m = (clauseTwinPoly (⟨st.pivot, false⟩ :: B)).coeff m := by
      simp only [clauseTwinPoly, hc2_mono]
    have hts := twinTermsPoly_append (ts1 ++ ts2) (negTwinTerms tsDrop) m
    have hts12 := twinTermsPoly_append ts1 ts2 m
    have hneg := twinTermsPoly_negTwinTerms tsDrop m
    have hmaxOut : maxResOutputs st.pivot A B = dropTauts dedOut := rfl
    rw [hmaxOut] at happF' hpF'
    simp only [cnfTwinPoly, twinTermsPoly, MLPoly.neg, mlPoly_coeff_add, mlPoly_coeff_scale,
      mlPoly_coeff_zero, rawOut] at hpF1 hpF2 hpF' happF' hraw_app h1 h2 hj hd hdr hts hts12 hneg ⊢
    omega

/-- **Algebraic Half of Proposition 2.1 (`maxResW_to_algSubCubeSums`):**
`SubCubeSums` p-simulates `MaxResW` in full twinned-variable algebraic size: any `s`-step
`MaxResWRefutation F` of a non-tautologous CNF `F` on `n` variables yields an
`AlgSubCubeSumsProof F` of algebraic size `O(|F| + n * s)`. -/
theorem maxResW_to_algSubCubeSums {n : Nat} {F : CNF n}
    (hnt : ∀ c ∈ F, IsTautClause c = false) (π : MaxResWRefutation F) :
    ∃ πa : AlgSubCubeSumsProof F,
      πa.toComb.combSize ≤ F.length + max (n - 2) 1 * π.size - 1 ∧
      πa.algSize ≤ 2 * F.length + (12 * n + max (n - 2) 1 + 6) * π.size := by
  have hderiv : ∀ {F₀ F₁ : CNF n} (d : MaxResWDeriv F₀ F₁),
      ∃ ts : List (TwinMulTerm n), twinTermsWeight ts ≤ (12 * n + 6) * d.size ∧
        ((cnfTwinPoly F₀).neg.add ((cnfTwinPoly F₁).add (twinTermsPoly ts))).Equiv
          (MLPoly.zero (2 * n)) := by
    intro F₀ F₁ d
    induction d with
    | refl F₀ =>
        refine ⟨[], Nat.zero_le _, fun m => ?_⟩
        simp only [twinTermsPoly, MLPoly.neg, mlPoly_coeff_add, mlPoly_coeff_scale, mlPoly_coeff_zero]
        omega
    | @step Fa Fb Fc st rest ih =>
        obtain ⟨tsRest, hwR, hEqR⟩ := ih
        have hstep : ∃ ts1 : List (TwinMulTerm n), twinTermsWeight ts1 ≤ 12 * n + 6 ∧
            ((cnfTwinPoly Fa).neg.add ((cnfTwinPoly Fb).add (twinTermsPoly ts1))).Equiv
              (MLPoly.zero (2 * n)) := by
          cases st with
          | res stR => exact maxResStep_alg_sim stR
          | weaken stW =>
              obtain ⟨tsW, hwW, hEqW⟩ := splitWeakenStep_alg_sim stW
              have hnpos : 1 ≤ n := by have := stW.pivot.isLt; omega
              exact ⟨tsW, by omega, hEqW⟩
        obtain ⟨ts1, hw1, hEq1⟩ := hstep
        refine ⟨ts1 ++ tsRest, ?_, fun m => ?_⟩
        · rw [twinTermsWeight_append]; simp only [MaxResWDeriv.size]
          rw [Nat.mul_add, Nat.mul_one]; omega
        · have h1 := hEq1 m; have h2 := hEqR m; have ha := twinTermsPoly_append ts1 tsRest m
          simp only [MLPoly.neg, mlPoly_coeff_add, mlPoly_coeff_scale, mlPoly_coeff_zero] at h1 h2 ha ⊢
          omega
  obtain ⟨ts, hwt, heq⟩ := hderiv π.deriv
  let G := removeFirst [] π.final
  have hG_nt : ∀ c ∈ G, IsTautClause c = false := fun c hc =>
    maxResWDeriv_preserves_nontaut π.deriv hnt c
      ((perm_cons_removeFirst π.has_empty).symm.subset (List.mem_cons_of_mem [] hc))
  have hnil_poly : (clauseTwinPoly ([] : Clause n)).Equiv (MLPoly.one (2 * n)) := by
    intro m
    dsimp only [clauseTwinPoly, clauseTwinMono, Monomial.ofList]
    rw [mlPoly_coeff_ofMono, mlPoly_coeff_one]; rfl
  let πa : AlgSubCubeSumsProof F := {
    subcubes := G
    nontaut := hG_nt
    twinTerms := ts
    identity := fun m => by
      have hp := cnfTwinPoly_perm (perm_cons_removeFirst π.has_empty) m
      have h1 := heq m
      have hnil := hnil_poly m
      dsimp only [G]
      simp only [cnfTwinPoly, MLPoly.neg, mlPoly_coeff_add, mlPoly_coeff_scale,
        mlPoly_coeff_zero] at hp h1 ⊢
      omega
  }
  refine ⟨πa, ?_, ?_⟩
  · dsimp only [πa, AlgSubCubeSumsProof.toComb, SubCubeSumsProof.combSize, G, MaxResWRefutation.size]
    have hp := (perm_cons_removeFirst π.has_empty).length_eq
    simp only [List.length_cons] at hp
    have hle := maxResWDeriv_length_le π.deriv
    omega
  · dsimp only [πa, AlgSubCubeSumsProof.algSize, G, MaxResWRefutation.size]
    have hp := (perm_cons_removeFirst π.has_empty).length_eq
    simp only [List.length_cons] at hp
    have hle := maxResWDeriv_length_le π.deriv
    have hpos : 1 ≤ π.final.length := List.length_pos_of_mem π.has_empty
    have hdist : (12 * n + max (n - 2) 1 + 6) * π.deriv.size =
        (12 * n + 6) * π.deriv.size + max (n - 2) 1 * π.deriv.size := by
      rw [Nat.add_right_comm, Nat.add_mul]
    omega

/-! ### Multilinear Uniqueness, Proposition 2.2 (Claim 2.1), Proposition 2.3, & Sherali–Adams Embedding -/

private theorem intSum_zero_of_all_zero {α : Type} {xs : List α} {f : α → Int}
    (h : ∀ x ∈ xs, f x = 0) : intSum xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      rw [intSum_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
      rfl

private theorem nodup_length_lt_of_ssubset {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) (hex : ∃ y ∈ ys, y ∉ xs) :
    xs.length < ys.length := by
  obtain ⟨y, hy, hyx⟩ := hex
  have hle := nodup_length_le_of_subset (y :: xs) ys (List.nodup_cons.mpr ⟨hyx, hnd⟩)
    (fun z hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hy) (hsub z))
  simp only [List.length_cons] at hle
  omega

private theorem exists_min_deg_nonzero {k : Nat} (p : MLPoly k)
    (hex : ∃ m : Monomial k, p.coeff m ≠ 0) :
    ∃ m₀ : Monomial k, p.coeff m₀ ≠ 0 ∧ ∀ m : Monomial k, m.deg < m₀.deg → p.coeff m = 0 := by
  have haux : ∀ d : Nat, (∃ m : Monomial k, m.deg ≤ d ∧ p.coeff m ≠ 0) →
      ∃ m₀ : Monomial k, p.coeff m₀ ≠ 0 ∧ ∀ m : Monomial k, m.deg < m₀.deg → p.coeff m = 0 := by
    intro d
    induction d with
    | zero =>
        rintro ⟨m, hdeg, hne⟩
        exact ⟨m, hne, fun _ hlt => by omega⟩
    | succ d ih =>
        rintro ⟨m, hdeg, hne⟩
        by_cases hlt : ∃ m' : Monomial k, m'.deg ≤ d ∧ p.coeff m' ≠ 0
        · exact ih hlt
        · refine ⟨m, hne, fun m' hm' => ?_⟩
          by_contra hnz
          exact hlt ⟨m', by omega, hnz⟩
  obtain ⟨m, hne⟩ := hex
  exact haux k ⟨m, Monomial.deg_le_n m, hne⟩

/-- **Uniqueness of Multilinear Interpolation (`mlPoly_zero_of_eval_zero`):**
If `p : MLPoly k` evaluates to `0` at every Boolean point `a : Assignment k`, then every
monomial coefficient of `p` is `0` (`p.Equiv (MLPoly.zero k)`). -/
theorem mlPoly_zero_of_eval_zero {k : Nat} (p : MLPoly k)
    (heval : ∀ a : Assignment k, p.eval a = 0) : p.Equiv (MLPoly.zero k) := by
  intro m
  rw [mlPoly_coeff_zero]
  by_contra hnz
  obtain ⟨m₀, hne₀, hmin⟩ := exists_min_deg_nonzero p ⟨m, hnz⟩
  let a₀ : Assignment k := fun v => decide (v ∈ m₀.vars)
  let S : List (Monomial k) := dedupLits (m₀ :: p.terms.map Prod.fst)
  have hndS : S.Nodup := nodup_dedupLits _
  have hcov : ∀ mc ∈ p.terms, mc.1 ∈ S := fun mc hmc =>
    mem_dedupLits.mpr (List.mem_cons_of_mem m₀ (List.mem_map.mpr ⟨mc, hmc, rfl⟩))
  have hm₀S : m₀ ∈ S := mem_dedupLits.mpr List.mem_cons_self
  have hev0 : p.eval a₀ = intSum S (fun m' => p.coeff m' * (if m'.eval a₀ then 1 else 0)) := by
    dsimp only [MLPoly.eval]
    rw [← MLPoly.intSum_terms_eq_on_support p S hndS hcov]
    refine intSum_congr fun mc _ => ?_
    cases mc.1.eval a₀ <;> simp
  have hzero_other : ∀ m' ∈ S, m' ≠ m₀ →
      p.coeff m' * (if m'.eval a₀ then 1 else 0) = 0 := by
    intro m' _ hne
    cases hev : m'.eval a₀
    · simp
    · have hsub : ∀ v ∈ m'.vars, v ∈ m₀.vars := fun v hv => by
        have hall := List.all_eq_true.mp hev v hv
        exact of_decide_eq_true hall
      have hex_diff : ∃ v ∈ m₀.vars, v ∉ m'.vars := by
        by_contra hno
        apply hne
        apply Monomial.ext_mem
        intro v
        refine ⟨hsub v, fun hv0 => ?_⟩
        by_contra hv'
        exact hno ⟨v, hv0, hv'⟩
      have hdeg_lt : m'.deg < m₀.deg :=
        nodup_length_lt_of_ssubset (nodup_of_isMonoSorted m'.sorted) hsub hex_diff
      rw [hmin m' hdeg_lt]; simp
  have hm₀_eval : m₀.eval a₀ = true := by
    simp only [Monomial.eval, List.all_eq_true]
    intro v hv; exact decide_eq_true hv
  have hsum_eq : intSum S (fun m' => p.coeff m' * (if m'.eval a₀ then 1 else 0)) = p.coeff m₀ := by
    have hperm : S.Perm (m₀ :: removeFirst m₀ S) := perm_cons_removeFirst hm₀S
    have hsum_perm : ∀ {α : Type} {xs ys : List α} (f : α → Int),
        xs.Perm ys → intSum xs f = intSum ys f := by
      intro α xs ys f hp
      induction hp with
      | nil => rfl
      | cons a _ ih => rw [intSum_cons, intSum_cons, ih]
      | swap a b _ => rw [intSum_cons, intSum_cons, intSum_cons, intSum_cons]; omega
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    rw [hsum_perm _ hperm, intSum_cons, hm₀_eval]
    have hrem_zero : intSum (removeFirst m₀ S)
        (fun m' => p.coeff m' * (if m'.eval a₀ then 1 else 0)) = 0 := by
      refine intSum_zero_of_all_zero fun m' hm' => ?_
      have hm'S : m' ∈ S := hperm.symm.subset (List.mem_cons_of_mem m₀ hm')
      have hne' : m' ≠ m₀ := by
        intro heq; subst heq
        have hnd2 := (List.Perm.nodup_iff hperm).mp hndS
        exact (List.nodup_cons.mp hnd2).1 hm'
      exact hzero_other m' hm'S hne'
    rw [hrem_zero]; simp
  have h0 := heval a₀
  rw [hev0, hsum_eq] at h0
  exact hne₀ h0

/-- Twinned variable selector: `twinVarOf true v = twinPos v`, `twinVarOf false v = twinNeg v`. -/
private def twinVarOf {n : Nat} (isPos : Bool) (v : Fin n) : Fin (2 * n) :=
  if isPos then twinPos v else twinNeg v

/-- Twinned parity degree: counts even (`isPos = true`) or odd (`isPos = false`) variables. -/
private def monoTwinDeg {n : Nat} (isPos : Bool) (m : Monomial (2 * n)) : Nat :=
  (m.vars.filter (fun x => decide (x.val % 2 = if isPos then 0 else 1))).length

/-- Positive degree of a twinned monomial `m : Monomial (2 * n)`: count of even variables `x_v`. -/
def monoPosDeg {n : Nat} (m : Monomial (2 * n)) : Nat :=
  monoTwinDeg true m

/-- Negative degree of a twinned monomial `m : Monomial (2 * n)`: count of odd variables `x̄_v`. -/
def monoNegDeg {n : Nat} (m : Monomial (2 * n)) : Nat :=
  monoTwinDeg false m

/-- Sum of absolute values of term coefficients in `p : MLPoly k` (monomial count with repetition). -/
def polyAlgWeight {k : Nat} (p : MLPoly k) : Nat :=
  (p.terms.map (fun mc => mc.2.natAbs)).sum

private theorem mlPoly_zero_of_eval_twinAssign_deg0 {n : Nat} (elimPos : Bool) (p : MLPoly (2 * n))
    (hdeg0 : ∀ mc ∈ p.terms, monoTwinDeg elimPos mc.1 = 0)
    (heval : ∀ a : Assignment n, p.eval (twinAssign a) = 0) :
    p.Equiv (MLPoly.zero (2 * n)) := by
  let elimRem : Nat := if elimPos then 0 else 1
  let keepRem : Nat := if elimPos then 1 else 0
  have hcoeff0 : ∀ m : Monomial (2 * n), 0 < monoTwinDeg elimPos m → p.coeff m = 0 := by
    intro m hpos
    refine intSum_zero_of_all_zero fun mc hmc => ?_
    have hne : mc.1 ≠ m := fun heq => by have := hdeg0 mc hmc; rw [heq] at this; omega
    simp only [hne, ↓reduceIte]
  intro m
  rw [mlPoly_coeff_zero]
  by_contra hnz
  obtain ⟨m₀, hne₀, hmin⟩ := exists_min_deg_nonzero p ⟨m, hnz⟩
  have hm₀_deg0 : monoTwinDeg elimPos m₀ = 0 := by
    by_contra hpos; exact hne₀ (hcoeff0 m₀ (by omega))
  have hkeep_of_deg0 : ∀ m' : Monomial (2 * n), monoTwinDeg elimPos m' = 0 →
      ∀ x ∈ m'.vars, x.val % 2 = keepRem := by
    intro m' hd0 x hx
    by_contra hnot
    have hev : x.val % 2 = elimRem := by
      cases elimPos <;> simp only [elimRem, keepRem, Bool.false_eq_true, ↓reduceIte] at hnot ⊢ <;> omega
    have hm : x ∈ m'.vars.filter (fun y => decide (y.val % 2 = elimRem)) :=
      List.mem_filter.mpr ⟨hx, decide_eq_true hev⟩
    have hlen := List.length_pos_of_mem hm
    dsimp only [monoTwinDeg] at hd0; dsimp only [elimRem] at hlen; omega
  let a₀ : Assignment n := fun v =>
    if elimPos then !(decide (twinNeg v ∈ m₀.vars)) else decide (twinPos v ∈ m₀.vars)
  let S : List (Monomial (2 * n)) := dedupLits (m₀ :: p.terms.map Prod.fst)
  have hndS : S.Nodup := nodup_dedupLits _
  have hcov : ∀ mc ∈ p.terms, mc.1 ∈ S := fun mc hmc =>
    mem_dedupLits.mpr (List.mem_cons_of_mem m₀ (List.mem_map.mpr ⟨mc, hmc, rfl⟩))
  have hm₀S : m₀ ∈ S := mem_dedupLits.mpr List.mem_cons_self
  have htw_keep : ∀ x : Fin (2 * n), x.val % 2 = keepRem →
      twinAssign a₀ x = decide (x ∈ m₀.vars) := by
    intro x hx
    let v : Fin n := ⟨x.val / 2, by omega⟩
    cases elimPos
    · simp only [keepRem, Bool.false_eq_true, ↓reduceIte] at hx
      have hxv : x = twinPos v := Fin.ext (by dsimp only [twinPos, v]; omega)
      rw [hxv, twinAssign_pos]; rfl
    · simp only [keepRem, ↓reduceIte] at hx
      have hxv : x = twinNeg v := Fin.ext (by dsimp only [twinNeg, v]; omega)
      rw [hxv, twinAssign_neg]; dsimp only [a₀]; simp
  have hm₀_eval : m₀.eval (twinAssign a₀) = true := by
    simp only [Monomial.eval, List.all_eq_true]
    intro x hx; rw [htw_keep x (hkeep_of_deg0 m₀ hm₀_deg0 x hx)]; exact decide_eq_true hx
  have hev0 : p.eval (twinAssign a₀) =
      intSum S (fun m' => p.coeff m' * (if m'.eval (twinAssign a₀) then 1 else 0)) := by
    dsimp only [MLPoly.eval]
    rw [← MLPoly.intSum_terms_eq_on_support p S hndS hcov]
    refine intSum_congr fun mc _ => ?_
    cases mc.1.eval (twinAssign a₀) <;> simp
  have hzero_other : ∀ m' ∈ S, m' ≠ m₀ →
      p.coeff m' * (if m'.eval (twinAssign a₀) then 1 else 0) = 0 := by
    intro m' _ hne
    by_cases hpd : 0 < monoTwinDeg elimPos m'
    · rw [hcoeff0 m' hpd]; simp
    · cases hev : m'.eval (twinAssign a₀)
      · simp
      · have hsub : ∀ x ∈ m'.vars, x ∈ m₀.vars := fun x hx => by
          have ht := List.all_eq_true.mp hev x hx
          rw [htw_keep x (hkeep_of_deg0 m' (by omega) x hx)] at ht
          exact of_decide_eq_true ht
        have hex_diff : ∃ x ∈ m₀.vars, x ∉ m'.vars := by
          by_contra hno
          apply hne; apply Monomial.ext_mem; intro x
          refine ⟨hsub x, fun hx0 => ?_⟩
          by_contra hx'; exact hno ⟨x, hx0, hx'⟩
        have hdeg_lt : m'.deg < m₀.deg :=
          nodup_length_lt_of_ssubset (nodup_of_isMonoSorted m'.sorted) hsub hex_diff
        rw [hmin m' hdeg_lt]; simp
  have hsum_eq : intSum S (fun m' => p.coeff m' * (if m'.eval (twinAssign a₀) then 1 else 0)) =
      p.coeff m₀ := by
    have hperm : S.Perm (m₀ :: removeFirst m₀ S) := perm_cons_removeFirst hm₀S
    have hsum_perm : ∀ {α : Type} {xs ys : List α} (f : α → Int),
        xs.Perm ys → intSum xs f = intSum ys f := by
      intro α xs ys f hp
      induction hp with
      | nil => rfl
      | cons a _ ih => rw [intSum_cons, intSum_cons, ih]
      | swap a b _ => rw [intSum_cons, intSum_cons, intSum_cons, intSum_cons]; omega
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    rw [hsum_perm _ hperm, intSum_cons, hm₀_eval]
    have hrem_zero : intSum (removeFirst m₀ S)
        (fun m' => p.coeff m' * (if m'.eval (twinAssign a₀) then 1 else 0)) = 0 := by
      refine intSum_zero_of_all_zero fun m' hm' => ?_
      have hm'S : m' ∈ S := hperm.symm.subset (List.mem_cons_of_mem m₀ hm')
      have hne' : m' ≠ m₀ := by
        intro heq; subst heq
        have hnd2 := (List.Perm.nodup_iff hperm).mp hndS
        exact (List.nodup_cons.mp hnd2).1 hm'
      exact hzero_other m' hm'S hne'
    rw [hrem_zero]; simp
  have h0 := heval a₀
  rw [hev0, hsum_eq] at h0
  exact hne₀ h0

private theorem mono_remove_twinVar {n : Nat} (elimPos : Bool) (m : Monomial (2 * n))
    (hpos : 0 < monoTwinDeg elimPos m) :
    ∃ (v : Fin n) (m' : Monomial (2 * n)),
      m'.mul (Monomial.var (twinVarOf elimPos v)) = m ∧
      monoTwinDeg elimPos m' + 1 = monoTwinDeg elimPos m ∧
      monoTwinDeg elimPos (m'.mul (Monomial.var (twinVarOf (!elimPos) v))) =
        monoTwinDeg elimPos m' := by
  let elimRem : Nat := if elimPos then 0 else 1
  have hex : ∃ x ∈ m.vars, x.val % 2 = elimRem := by
    cases hf : m.vars.filter (fun y => decide (y.val % 2 = elimRem)) with
    | nil => dsimp only [monoTwinDeg] at hpos; dsimp only [elimRem] at hf; rw [hf] at hpos; simp at hpos
    | cons x _ =>
        have hm : x ∈ m.vars.filter (fun y => decide (y.val % 2 = elimRem)) := by
          rw [hf]; exact List.mem_cons_self
        have hpair := List.mem_filter.mp hm
        exact ⟨x, hpair.1, of_decide_eq_true hpair.2⟩
  obtain ⟨x, hx, hev⟩ := hex
  let v : Fin n := ⟨x.val / 2, by omega⟩
  have hxv : x = twinVarOf elimPos v := by
    apply Fin.ext
    cases elimPos <;>
      simp only [twinVarOf, twinPos, twinNeg, elimRem, v, Bool.false_eq_true, ↓reduceIte] at hev ⊢ <;>
      omega
  have hv_mem : twinVarOf elimPos v ∈ m.vars := hxv ▸ hx
  let m' : Monomial (2 * n) := Monomial.ofList (m.vars.filter (· ≠ twinVarOf elimPos v))
  have hm'_mul : m'.mul (Monomial.var (twinVarOf elimPos v)) = m := by
    apply Monomial.ext_mem; intro y
    simp only [Monomial.mem_mul, Monomial.var, List.mem_cons, List.not_mem_nil, or_false, m',
      Monomial.mem_ofList, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (⟨hy, _⟩ | rfl)
      · exact hy
      · exact hv_mem
    · intro hy; by_cases h : y = twinVarOf elimPos v
      · exact Or.inr h
      · exact Or.inl ⟨hy, h⟩
  have hdeg_m' : monoTwinDeg elimPos m' + 1 = monoTwinDeg elimPos m := by
    let P1 := m'.vars.filter (fun y => decide (y.val % 2 = elimRem))
    let P2 := m.vars.filter (fun y => decide (y.val % 2 = elimRem))
    have hnd1 : P1.Nodup := (nodup_of_isMonoSorted m'.sorted).filter _
    have hnd2 : P2.Nodup := (nodup_of_isMonoSorted m.sorted).filter _
    have hvNotP1 : twinVarOf elimPos v ∉ P1 := by
      intro hm; have h1 := (List.mem_filter.mp hm).1
      dsimp only [m'] at h1; rw [Monomial.mem_ofList, List.mem_filter] at h1; simp at h1
    have hiff : ∀ y, y ∈ twinVarOf elimPos v :: P1 ↔ y ∈ P2 := by
      intro y
      simp only [List.mem_cons, P1, P2, List.mem_filter, m', Monomial.mem_ofList, decide_eq_true_eq]
      constructor
      · rintro (rfl | ⟨⟨hy, _⟩, hyv⟩)
        · refine ⟨hv_mem, ?_⟩
          cases elimPos <;>
            simp only [twinVarOf, twinPos, twinNeg, elimRem, Bool.false_eq_true, ↓reduceIte] <;> omega
        · exact ⟨hy, hyv⟩
      · rintro ⟨hy, hyv⟩
        by_cases h : y = twinVarOf elimPos v
        · exact Or.inl h
        · exact Or.inr ⟨⟨hy, h⟩, hyv⟩
    have hle1 := nodup_length_le_of_subset (twinVarOf elimPos v :: P1) P2
      (List.nodup_cons.mpr ⟨hvNotP1, hnd1⟩) (fun y hy => (hiff y).mp hy)
    have hle2 := nodup_length_le_of_subset P2 (twinVarOf elimPos v :: P1) hnd2 (fun y hy => (hiff y).mpr hy)
    simp only [List.length_cons] at hle1 hle2
    change P1.length + 1 = P2.length; omega
  have hdeg_opp : monoTwinDeg elimPos (m'.mul (Monomial.var (twinVarOf (!elimPos) v))) =
      monoTwinDeg elimPos m' := by
    let Q1 := (m'.mul (Monomial.var (twinVarOf (!elimPos) v))).vars.filter
      (fun y => decide (y.val % 2 = elimRem))
    let Q2 := m'.vars.filter (fun y => decide (y.val % 2 = elimRem))
    have hnd1 : Q1.Nodup :=
      (nodup_of_isMonoSorted (m'.mul (Monomial.var (twinVarOf (!elimPos) v))).sorted).filter _
    have hnd2 : Q2.Nodup := (nodup_of_isMonoSorted m'.sorted).filter _
    have hiff : ∀ y, y ∈ Q1 ↔ y ∈ Q2 := by
      intro y
      simp only [Q1, Q2, List.mem_filter, Monomial.mem_mul, Monomial.var, List.mem_cons,
        List.not_mem_nil, or_false, decide_eq_true_eq]
      constructor
      · rintro ⟨hy | rfl, hyv⟩
        · exact ⟨hy, hyv⟩
        · cases elimPos <;>
            simp only [twinVarOf, twinPos, twinNeg, elimRem, Bool.not_true, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte] at hyv <;> omega
      · rintro ⟨hy, hyv⟩; exact ⟨Or.inl hy, hyv⟩
    have h1 := nodup_length_le_of_subset Q1 Q2 hnd1 (fun y hy => (hiff y).mp hy)
    have h2 := nodup_length_le_of_subset Q2 Q1 hnd2 (fun y hy => (hiff y).mpr hy)
    change Q1.length = Q2.length; omega
  exact ⟨v, m', hm'_mul, hdeg_m', hdeg_opp⟩

private theorem twin_deg_elim {n : Nat} (elimPos : Bool) :
    ∀ (d : Nat) (p : MLPoly (2 * n)),
      (∀ mc ∈ p.terms, monoTwinDeg elimPos mc.1 ≤ d) →
      (∀ a : Assignment n, p.eval (twinAssign a) = 0) →
      ∃ ts : List (TwinMulTerm n),
        twinTermsWeight ts ≤ 3 * (2 ^ d - 1) * polyAlgWeight p ∧
        (p.add (twinTermsPoly ts)).Equiv (MLPoly.zero (2 * n))
  | 0, p, hdeg, heval =>
      ⟨[], Nat.zero_le _, fun m => by
        have hz := mlPoly_zero_of_eval_twinAssign_deg0 elimPos p
          (fun mc hmc => Nat.eq_zero_of_le_zero (hdeg mc hmc)) heval m
        simp only [twinTermsPoly, mlPoly_coeff_add, mlPoly_coeff_zero] at hz ⊢
        omega⟩
  | d + 1, p, hdeg, heval => by
      have hstep_list : ∀ (xs : List (Monomial (2 * n) × Int)),
          (∀ mc ∈ xs, monoTwinDeg elimPos mc.1 ≤ d + 1) →
          ∃ (p' : MLPoly (2 * n)) (ts'' : List (TwinMulTerm n)),
            (∀ mc ∈ p'.terms, monoTwinDeg elimPos mc.1 ≤ d) ∧
            polyAlgWeight p' ≤ 2 * (xs.map (fun mc => mc.2.natAbs)).sum ∧
            twinTermsWeight ts'' ≤ 3 * (xs.map (fun mc => mc.2.natAbs)).sum ∧
            ((MLPoly.mk xs).add (twinTermsPoly ts'')).Equiv p' := by
        intro xs
        induction xs with
        | nil =>
            intro _
            exact ⟨MLPoly.zero (2 * n), [], fun _ h => (by cases h),
              Nat.le_refl 0, Nat.le_refl 0,
              fun m => by simp [twinTermsPoly, MLPoly.zero, MLPoly.add, MLPoly.coeff, intSum_nil]⟩
        | cons mc rest ih =>
            intro hxs
            obtain ⟨pR, tsR, hdR, hwR, htR, heqR⟩ := ih (fun x hx => hxs x (List.mem_cons_of_mem mc hx))
            have hmc : monoTwinDeg elimPos mc.1 ≤ d + 1 := hxs mc List.mem_cons_self
            by_cases h0 : monoTwinDeg elimPos mc.1 = 0
            · refine ⟨⟨mc :: pR.terms⟩, tsR, ?_, ?_, ?_, fun m => ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · omega
                · exact hdR x hx'
              · dsimp only [polyAlgWeight] at hwR ⊢; simp; omega
              · simp; omega
              · have hr := heqR m
                dsimp only [MLPoly.coeff, MLPoly.add] at hr ⊢
                rw [List.cons_append, intSum_cons, intSum_cons]
                omega
            · obtain ⟨v, m', hm'mul, hm'deg, hm'opp⟩ := mono_remove_twinVar elimPos mc.1 (by omega)
              let t : TwinMulTerm n := ⟨mc.2, m', v⟩
              let headTerms : List (Monomial (2 * n) × Int) :=
                [(m', mc.2), (m'.mul (Monomial.var (twinVarOf (!elimPos) v)), -mc.2)]
              refine ⟨⟨headTerms ++ pR.terms⟩, t :: tsR, ?_, ?_, ?_, fun m => ?_⟩
              · intro x hx
                rcases List.mem_append.mp hx with hxH | hxR
                · dsimp only [headTerms] at hxH
                  rcases List.mem_cons.mp hxH with rfl | hxH'
                  · dsimp only; omega
                  · simp only [List.mem_singleton] at hxH'; subst hxH'; dsimp only; omega
                · exact hdR x hxR
              · dsimp only [polyAlgWeight, headTerms] at hwR ⊢
                simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
                  List.sum_cons, List.sum_nil, Int.natAbs_neg]; omega
              · dsimp only [twinTermsWeight, TwinMulTerm.algWeight, t] at htR ⊢
                simp only [List.map_cons, List.sum_cons]; omega
              · have hr := heqR m
                have ht := mlPoly_coeff_twinTerm t m
                have hadd : (MLPoly.mk (mc :: rest)).coeff m =
                    (if mc.1 = m then mc.2 else 0) + (MLPoly.mk rest).coeff m := by
                  dsimp only [MLPoly.coeff]; rw [intSum_cons]
                have hhead : (MLPoly.mk (headTerms ++ pR.terms)).coeff m =
                    (if m' = m then mc.2 else 0) +
                    (if m'.mul (Monomial.var (twinVarOf (!elimPos) v)) = m then -mc.2 else 0) +
                    pR.coeff m := by
                  dsimp only [MLPoly.coeff, headTerms]
                  rw [List.cons_append, List.cons_append, List.nil_append, intSum_cons, intSum_cons]
                  exact (Int.add_assoc _ _ _).symm
                rw [mlPoly_coeff_add, twinTermsPoly, mlPoly_coeff_add, hadd, ht, hhead]
                rw [mlPoly_coeff_add] at hr
                cases elimPos <;>
                  simp only [t, twinVarOf, Bool.not_true, Bool.not_false, Bool.false_eq_true,
                    ↓reduceIte] at hm'mul ⊢ <;>
                  rw [hm'mul] <;> split_ifs <;> omega
      obtain ⟨p', ts'', hd', hw', ht'', heq'⟩ := hstep_list p.terms hdeg
      have heval' : ∀ a : Assignment n, p'.eval (twinAssign a) = 0 := fun a => by
        rw [← MLPoly.eval_eq_of_equiv heq' (twinAssign a), MLPoly.eval_add, heval a,
          twinTermsPoly_eval_twinAssign]
        rfl
      obtain ⟨ts', ht', heq_ih⟩ := twin_deg_elim elimPos d p' hd' heval'
      refine ⟨ts'' ++ ts', ?_, fun m => ?_⟩
      · rw [twinTermsWeight_append]
        have hpow_ge : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
        have hpow_succ : 2 ^ (d + 1) - 1 = 1 + 2 * (2 ^ d - 1) := by
          rw [Nat.pow_succ]; omega
        have hmul1 : 3 * (2 ^ d - 1) * polyAlgWeight p' ≤
            3 * (2 ^ d - 1) * (2 * polyAlgWeight p) := Nat.mul_le_mul_left _ hw'
        have halg : 3 * polyAlgWeight p + 3 * (2 ^ d - 1) * (2 * polyAlgWeight p) =
            3 * (2 ^ (d + 1) - 1) * polyAlgWeight p := by
          rw [hpow_succ, Nat.mul_add, Nat.mul_one, Nat.add_mul]
          have : 3 * (2 ^ d - 1) * (2 * polyAlgWeight p) =
              3 * (2 * (2 ^ d - 1)) * polyAlgWeight p := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ d - 1) 2, ← Nat.mul_assoc, ← Nat.mul_assoc,
              Nat.mul_assoc 3 2]
          omega
        change twinTermsWeight ts'' + twinTermsWeight ts' ≤ _
        dsimp only [polyAlgWeight] at ht'' ht' hmul1 halg ⊢
        omega
      · have h1 : (p.add (twinTermsPoly ts'')).coeff m = p'.coeff m := heq' m
        have h2 := heq_ih m; have ha := twinTermsPoly_append ts'' ts' m
        simp only [mlPoly_coeff_add, mlPoly_coeff_zero] at h1 h2 ha ⊢
        omega

/-- **Claim 2.1 (`twin_posDeg_elim`):** Every twinned polynomial `p : MLPoly (2 * n)` of
positive degree at most `d` vanishing on all twinned Boolean assignments satisfies
`p + ∑_j r_j (1 - x_j - x̄_j) = 0` with twinning weight at most `3 * (2 ^ d - 1) * polyAlgWeight p`. -/
theorem twin_posDeg_elim {n : Nat} (d : Nat) (p : MLPoly (2 * n))
    (hdeg : ∀ mc ∈ p.terms, monoPosDeg mc.1 ≤ d)
    (heval : ∀ a : Assignment n, p.eval (twinAssign a) = 0) :
    ∃ ts : List (TwinMulTerm n),
      twinTermsWeight ts ≤ 3 * (2 ^ d - 1) * polyAlgWeight p ∧
      (p.add (twinTermsPoly ts)).Equiv (MLPoly.zero (2 * n)) :=
  twin_deg_elim true d p hdeg heval

/-- **Claim 2.1 (Negative-Degree Version, `twin_negDeg_elim`):** Symmetric statement for
negative degree `monoNegDeg ≤ d`. -/
theorem twin_negDeg_elim {n : Nat} (d : Nat) (p : MLPoly (2 * n))
    (hdeg : ∀ mc ∈ p.terms, monoNegDeg mc.1 ≤ d)
    (heval : ∀ a : Assignment n, p.eval (twinAssign a) = 0) :
    ∃ ts : List (TwinMulTerm n),
      twinTermsWeight ts ≤ 3 * (2 ^ d - 1) * polyAlgWeight p ∧
      (p.add (twinTermsPoly ts)).Equiv (MLPoly.zero (2 * n)) :=
  twin_deg_elim false d p hdeg heval

private theorem polyAlgWeight_cnfTwinPoly {n : Nat} (F : CNF n) :
    polyAlgWeight (cnfTwinPoly F) = F.length := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [cnfTwinPoly, polyAlgWeight, MLPoly.add, clauseTwinPoly, MLPoly.ofMono] at ih ⊢
      simp [ih]; omega

private theorem mem_cnfTwinPoly_terms {n : Nat} {F : CNF n} {mc : Monomial (2 * n) × Int}
    (hm : mc ∈ (cnfTwinPoly F).terms) : ∃ c ∈ F, mc.1 = clauseTwinMono c := by
  induction F with
  | nil => cases hm
  | cons c cs ih =>
      dsimp only [cnfTwinPoly, MLPoly.add, clauseTwinPoly, MLPoly.ofMono] at hm
      simp only [show (1 : Int) ≠ 0 by decide, ↓reduceIte, List.cons_append, List.nil_append,
        List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact ⟨c, List.mem_cons_self, rfl⟩
      · obtain ⟨c', hc', heq⟩ := ih hm'
        exact ⟨c', List.mem_cons_of_mem c hc', heq⟩

private theorem subCubeSums_twinDeg_to_algSize {n : Nat} {F : CNF n} (elimPos : Bool)
    (π : SubCubeSumsProof F) (d : Nat)
    (hF : ∀ c ∈ F, monoTwinDeg elimPos (clauseTwinMono c) ≤ d)
    (hG : ∀ c ∈ π.subcubes, monoTwinDeg elimPos (clauseTwinMono c) ≤ d) :
    ∃ πa : AlgSubCubeSumsProof F,
      πa.subcubes = π.subcubes ∧
      πa.algSize ≤ (1 + 3 * (2 ^ d - 1)) * (F.length + π.combSize + 1) := by
  let p : MLPoly (2 * n) :=
    ((cnfTwinPoly F).neg.add (cnfTwinPoly π.subcubes)).add (MLPoly.one (2 * n))
  have hp_deg : ∀ mc ∈ p.terms, monoTwinDeg elimPos mc.1 ≤ d := by
    intro mc hmc
    dsimp only [p, MLPoly.add] at hmc
    rcases List.mem_append.mp hmc with hL | hOne
    · rcases List.mem_append.mp hL with hNeg | hSub
      · dsimp only [MLPoly.neg, MLPoly.scale] at hNeg
        simp only [show (-1 : Int) ≠ 0 by decide, ↓reduceIte, List.mem_map] at hNeg
        obtain ⟨mc₀, hmc₀, rfl⟩ := hNeg
        obtain ⟨c, hcF, heq⟩ := mem_cnfTwinPoly_terms hmc₀
        rw [heq]; exact hF c hcF
      · obtain ⟨c, hcG, heq⟩ := mem_cnfTwinPoly_terms hSub
        rw [heq]; exact hG c hcG
    · dsimp only [MLPoly.one] at hOne
      simp only [List.mem_singleton] at hOne; subst hOne
      dsimp only [monoTwinDeg, Monomial.one]; simp
  have hp_eval : ∀ a : Assignment n, p.eval (twinAssign a) = 0 := fun a => by
    dsimp only [p]
    simp only [MLPoly.eval_add, MLPoly.neg, MLPoly.eval_scale, MLPoly.eval_one, cnfTwinPoly_eval]
    have hveq := π.viol_eq a
    omega
  have hp_wt : polyAlgWeight p = F.length + π.subcubes.length + 1 := by
    dsimp only [p, polyAlgWeight, MLPoly.add, MLPoly.neg, MLPoly.scale, MLPoly.one]
    simp only [show (-1 : Int) ≠ 0 by decide, ↓reduceIte, List.map_append, List.sum_append,
      List.map_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hneg_wt : (List.map ((fun mc : Monomial (2 * n) × Int => mc.2.natAbs) ∘
        fun mc => (mc.1, -1 * mc.2)) (cnfTwinPoly F).terms).sum = F.length := by
      have heq : (List.map ((fun mc : Monomial (2 * n) × Int => mc.2.natAbs) ∘
          fun mc => (mc.1, -1 * mc.2)) (cnfTwinPoly F).terms) =
          (cnfTwinPoly F).terms.map (fun mc => mc.2.natAbs) := by
        apply List.map_congr_left; intro mc _; simp
      rw [heq]; exact polyAlgWeight_cnfTwinPoly F
    have hsub_wt : ((cnfTwinPoly π.subcubes).terms.map (fun mc => mc.2.natAbs)).sum =
        π.subcubes.length := polyAlgWeight_cnfTwinPoly π.subcubes
    rw [hneg_wt, hsub_wt]; simp
  obtain ⟨ts, hwt, heq⟩ := twin_deg_elim elimPos d p hp_deg hp_eval
  let πa : AlgSubCubeSumsProof F := {
    subcubes := π.subcubes
    nontaut := π.nontaut
    twinTerms := ts
    identity := fun m => by
      have h1 := heq m
      dsimp only [p] at h1
      simp only [mlPoly_coeff_add, mlPoly_coeff_zero] at h1 ⊢
      omega
  }
  refine ⟨πa, rfl, ?_⟩
  dsimp only [πa, AlgSubCubeSumsProof.algSize, SubCubeSumsProof.combSize]
  rw [hp_wt] at hwt
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- **Proposition 2.2 (Positive-Degree Form, `subCubeSums_posDeg_to_algSize`):**
A `SubCubeSumsProof F` of combinatorial size `s` whose clauses (in both `F` and `π.subcubes`)
have positive twinned degree at most `d` lifts to an `AlgSubCubeSumsProof F` of algebraic size
at most `(1 + 3 * (2 ^ d - 1)) * (F.length + s + 1)`. -/
theorem subCubeSums_posDeg_to_algSize {n : Nat} {F : CNF n} (π : SubCubeSumsProof F) (d : Nat)
    (hF : ∀ c ∈ F, monoPosDeg (clauseTwinMono c) ≤ d)
    (hG : ∀ c ∈ π.subcubes, monoPosDeg (clauseTwinMono c) ≤ d) :
    ∃ πa : AlgSubCubeSumsProof F,
      πa.subcubes = π.subcubes ∧
      πa.algSize ≤ (1 + 3 * (2 ^ d - 1)) * (F.length + π.combSize + 1) :=
  subCubeSums_twinDeg_to_algSize true π d hF hG

/-- **Proposition 2.2 (Negative-Degree Form, `subCubeSums_negDeg_to_algSize`):**
Symmetric lifting from negative twinned degree `≤ d` to algebraic size
`≤ (1 + 3 * (2 ^ d - 1)) * (F.length + s + 1)`. -/
theorem subCubeSums_negDeg_to_algSize {n : Nat} {F : CNF n} (π : SubCubeSumsProof F) (d : Nat)
    (hF : ∀ c ∈ F, monoNegDeg (clauseTwinMono c) ≤ d)
    (hG : ∀ c ∈ π.subcubes, monoNegDeg (clauseTwinMono c) ≤ d) :
    ∃ πa : AlgSubCubeSumsProof F,
      πa.subcubes = π.subcubes ∧
      πa.algSize ≤ (1 + 3 * (2 ^ d - 1)) * (F.length + π.combSize + 1) :=
  subCubeSums_twinDeg_to_algSize false π d hF hG

/-- Point clause uniquely falsified by Boolean assignment `a : Assignment n`. -/
def pointClause {n : Nat} (a : Assignment n) : Clause n :=
  (List.finRange n).map (fun v => ⟨v, !(a v)⟩)

/-- `pointClause a` is non-tautologous. -/
theorem pointClause_nontaut {n : Nat} (a : Assignment n) :
    IsTautClause (pointClause a) = false := by
  by_contra h
  have ht : IsTautClause (pointClause a) = true := by cases hc : IsTautClause (pointClause a) <;> simp_all
  obtain ⟨l, hl, hnl⟩ := (isTautClause_eq_true_iff _).mp ht
  dsimp only [pointClause] at hl hnl
  obtain ⟨v₁, _, rfl⟩ := List.mem_map.mp hl
  obtain ⟨v₂, _, heq⟩ := List.mem_map.mp hnl
  have hv : v₂ = v₁ := congrArg Lit.var heq
  subst hv
  have hs := congrArg Lit.sign heq
  dsimp only [negLit] at hs
  cases a v₂ <;> simp at hs

/-- `violClause (pointClause a₀) a` equals `1` iff `a = a₀` and `0` otherwise. -/
theorem violClause_pointClause {n : Nat} (a₀ a : Assignment n) :
    violClause (pointClause a₀) a = if a = a₀ then 1 else 0 := by
  by_cases heq : a = a₀
  · subst heq
    have hf : (pointClause a).eval a = false := by
      dsimp only [Clause.eval, pointClause]
      cases h : ((List.finRange n).map (fun v => Lit.mk v (!(a v)))).any (fun l => l.eval a)
      · rfl
      · exfalso
        obtain ⟨l, hl, hle⟩ := List.any_eq_true.mp h
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
        dsimp only [Lit.eval] at hle
        cases a v <;> simp at hle
    simp [violClause, hf]
  · have hex : ∃ v : Fin n, a v ≠ a₀ v := by
      by_contra hno; apply heq; funext v; by_contra hne; exact hno ⟨v, hne⟩
    obtain ⟨v, hv⟩ := hex
    have ht : (pointClause a₀).eval a = true := by
      dsimp only [Clause.eval, pointClause]
      refine List.any_eq_true.mpr ⟨⟨v, !(a₀ v)⟩, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩, ?_⟩
      dsimp only [Lit.eval]
      cases ha : a v <;> cases ha0 : a₀ v <;> simp_all
    simp [violClause, heq, ht]

/-- Enumerate all `2 ^ n` Boolean assignments `Assignment n` as a duplicate-free list. -/
def allAssignments : (n : Nat) → List (Assignment n)
  | 0 => [fun v => nomatch v]
  | n + 1 =>
      (allAssignments n).map (fun a i => if h : i.val < n then a ⟨i.val, h⟩ else false) ++
      (allAssignments n).map (fun a i => if h : i.val < n then a ⟨i.val, h⟩ else true)

/-- Every Boolean assignment `a : Assignment n` belongs to `allAssignments n`. -/
theorem allAssignments_mem : ∀ (n : Nat) (a : Assignment n), a ∈ allAssignments n
  | 0, a => by
      simp only [allAssignments, List.mem_singleton]
      funext v; exact nomatch v
  | n + 1, a => by
      let a' : Assignment n := fun i => a ⟨i.val, by omega⟩
      have hmem := allAssignments_mem n a'
      dsimp only [allAssignments]
      cases hlast : a ⟨n, Nat.lt_succ_self n⟩
      · refine List.mem_append_left _ (List.mem_map.mpr ⟨a', hmem, ?_⟩)
        funext i; by_cases hi : i.val < n
        · simp [hi, a']
        · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
          subst heq; simp [hlast]
      · refine List.mem_append_right _ (List.mem_map.mpr ⟨a', hmem, ?_⟩)
        funext i; by_cases hi : i.val < n
        · simp [hi, a']
        · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
          subst heq; simp [hlast]

/-- `allAssignments n` is duplicate-free. -/
theorem allAssignments_nodup : ∀ (n : Nat), (allAssignments n).Nodup
  | 0 => List.nodup_singleton _
  | n + 1 => by
      have ih := allAssignments_nodup n
      dsimp only [allAssignments]
      have hinjF : Function.Injective
          (fun (a : Assignment n) (i : Fin (n + 1)) => if h : i.val < n then a ⟨i.val, h⟩ else false) := by
        intro a₁ a₂ heq; funext i
        have h := congrFun heq ⟨i.val, by omega⟩
        simpa [i.isLt] using h
      have hinjT : Function.Injective
          (fun (a : Assignment n) (i : Fin (n + 1)) => if h : i.val < n then a ⟨i.val, h⟩ else true) := by
        intro a₁ a₂ heq; funext i
        have h := congrFun heq ⟨i.val, by omega⟩
        simpa [i.isLt] using h
      refine List.nodup_append.mpr ⟨ih.map hinjF, ih.map hinjT, ?_⟩
      intro x hx y hy heq
      obtain ⟨a₁, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨a₂, _, rfl⟩ := List.mem_map.mp hy
      have h := congrFun heq ⟨n, Nat.lt_succ_self n⟩
      simp at h

/-- `allAssignments n` has exact cardinality `2 ^ n`. -/
theorem allAssignments_length : ∀ (n : Nat), (allAssignments n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      dsimp only [allAssignments]
      rw [List.length_append, List.length_map, List.length_map, allAssignments_length n,
        Nat.pow_succ, Nat.mul_two]

/-- **Proposition 2.3 (`subCubeSums_implicational_completeness` — Implicational Completeness):**
For any integer-valued functions `f, g : Assignment n → Int` with `g a ≤ f a` everywhere on
`{0, 1}^n`, there exists a multiset `H` of non-tautologous subcubes (point clauses) such that
`f a - g a = violCount H a` for every `a : Assignment n`. -/
theorem subCubeSums_implicational_completeness {n : Nat} (f g : Assignment n → Int)
    (hle : ∀ a : Assignment n, g a ≤ f a) :
    ∃ H : CNF n, (∀ c ∈ H, IsTautClause c = false) ∧
      ∀ a : Assignment n, f a - g a = (violCount H a : Int) := by
  let H : CNF n := (allAssignments n).flatMap (fun a₀ =>
    List.replicate (f a₀ - g a₀).toNat (pointClause a₀))
  refine ⟨H, ?_, fun a => ?_⟩
  · intro c hc
    obtain ⟨a₀, _, hrep⟩ := List.mem_flatMap.mp hc
    rw [List.eq_of_mem_replicate hrep]
    exact pointClause_nontaut a₀
  · have haux : ∀ (xs : List (Assignment n)), xs.Nodup →
        violCount (xs.flatMap (fun a₀ => List.replicate (f a₀ - g a₀).toNat (pointClause a₀))) a =
          if a ∈ xs then (f a - g a).toNat else 0 := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons x rest ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          rw [List.flatMap_cons, violCount_append, ih hnd.2]
          have hrep : ∀ k : Nat, violCount (List.replicate k (pointClause x)) a =
              k * violClause (pointClause x) a := by
            intro k; induction k with
            | zero => simp
            | succ k ihk => rw [List.replicate_succ, violCount_cons, ihk, Nat.succ_mul]; omega
          rw [hrep, violClause_pointClause]
          by_cases hax : a = x
          · subst hax; simp [hnd.1]
          · simp [hax]
    have hv := haux (allAssignments n) (allAssignments_nodup n)
    simp only [allAssignments_mem n a, ↓reduceIte] at hv
    have hnn : 0 ≤ f a - g a := by have := hle a; omega
    dsimp only [H]; rw [hv]; omega

/-- Conical junta `∏_{l ∈ c} (1 - l)` encoding falsification of clause `c` in `SheraliAdamsCore`. -/
def clauseFalsifyJunta {n : Nat} (c : Clause n) : JuntaTerm n :=
  ⟨c.map negLit⟩

/-- `(clauseFalsifyJunta c).toMLPoly.eval a` equals `(violClause c a : Int)`. -/
theorem clauseFalsifyJunta_eval {n : Nat} (c : Clause n) (a : Assignment n) :
    (clauseFalsifyJunta c).toMLPoly.eval a = (violClause c a : Int) := by
  rw [JuntaTerm.toMLPoly_eval]
  have hbool : (clauseFalsifyJunta c).evalBool a = !(c.eval a) := by
    dsimp only [clauseFalsifyJunta, JuntaTerm.evalBool, Clause.eval]
    induction c with
    | nil => rfl
    | cons l ls ih =>
        simp only [List.map_cons, List.all_cons, List.any_cons, Bool.not_or]
        have hnl : (negLit l).eval a = !(l.eval a) := by
          rcases l with ⟨v, (_ | _)⟩ <;> simp [negLit, Lit.eval]
        rw [hnl, ih]
  rw [hbool]
  dsimp only [violClause]
  cases c.eval a <;> rfl

/-- Exact polynomial identity in `MLPoly n`: `J_c · clausePoly c = - J_c`, connecting
`SubCubeSums` subcube axioms directly to standard CNF `SheraliAdamsCore.SAProof`. -/
theorem clauseFalsifyJunta_mul_clausePoly_equiv {n : Nat} (c : Clause n) :
    ((clauseFalsifyJunta c).toMLPoly.mul (clausePoly c)).Equiv
      (clauseFalsifyJunta c).toMLPoly.neg := by
  have hdiff : (((clauseFalsifyJunta c).toMLPoly.mul (clausePoly c)).add
      (clauseFalsifyJunta c).toMLPoly).Equiv (MLPoly.zero n) := by
    apply mlPoly_zero_of_eval_zero
    intro a
    rw [MLPoly.eval_add, MLPoly.eval_mul, clauseFalsifyJunta_eval, clausePoly_eval_eq]
    dsimp only [violClause]
    cases hc : c.eval a with
    | true => simp
    | false =>
        have hzero : intSum c (fun l => if l.eval a = true then 1 else 0) = 0 := by
          refine intSum_zero_of_all_zero fun l hl => ?_
          cases hle : l.eval a with
          | false => rfl
          | true =>
              exfalso
              have ht : c.eval a = true := List.any_eq_true.mpr ⟨l, hl, hle⟩
              rw [hc] at ht; cases ht
        simp [hzero]
  intro m
  have h1 := hdiff m
  rw [mlPoly_coeff_add, mlPoly_coeff_zero] at h1
  rw [MLPoly.neg, mlPoly_coeff_scale]
  omega

/-- **Exact Embedding of `SubCubeSums` into Restricted `SheraliAdamsCore.SAPolyProof`:**
Every `SubCubeSumsProof F` compiles directly into a static `SAPolyProof` of the negated
clause-falsification axioms `{-e(C) | C ∈ F}` with `denom = 1`, multiplier `g_i = -1`
(implemented as `coeff = 1, junta = 1` on `-e(C)`), `q_j = 0`, and integral `α_{A,B} ∈ ℕ`. -/
def subCubeSums_to_saPolyProof {n : Nat} {F : CNF n} (π : SubCubeSumsProof F) :
    SAPolyProof (F.map (fun c => (clauseFalsifyJunta c).toMLPoly.neg)) where
  denom := 1
  denom_pos := Nat.zero_lt_one
  axiomTerms := (List.range F.length).map (fun i => ⟨1, JuntaTerm.one n, i⟩)
  juntaTerms := π.subcubes.map (fun c => ⟨1, clauseFalsifyJunta c⟩)
  indices_valid := by
    rw [List.all_eq_true]
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    exact decide_eq_true (by simpa using List.mem_range.mp hi)
  refutes := by
    rw [MLPoly.equivBool_eq_true_iff]
    let lhs := ((List.range F.length).map (fun i => (⟨1, JuntaTerm.one n, i⟩ : SAPolyAxTerm n))).foldr
        (fun t acc => ((t.junta.toMLPoly.mul
          ((F.map (fun c => (clauseFalsifyJunta c).toMLPoly.neg)).getD t.axIdx (MLPoly.zero n))).scale
          t.coeff).add acc)
        (MLPoly.zero n)
    let rhs := (π.subcubes.map (fun c => (⟨1, clauseFalsifyJunta c⟩ : SAJuntaTerm n))).foldr
        (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
        (MLPoly.zero n)
    have hdiff : ((lhs.add rhs).add (MLPoly.one n)).Equiv (MLPoly.zero n) := by
      apply mlPoly_zero_of_eval_zero
      intro a
      have hlhs : lhs.eval a = -(violCount F a : Int) := by
        have hgen : ∀ (k : Nat) (hk : k ≤ F.length),
            (((List.range k).map (fun i => (⟨1, JuntaTerm.one n, i⟩ : SAPolyAxTerm n))).foldr
              (fun t acc => ((t.junta.toMLPoly.mul
                ((F.map (fun c => (clauseFalsifyJunta c).toMLPoly.neg)).getD t.axIdx (MLPoly.zero n))).scale
                t.coeff).add acc)
              (MLPoly.zero n)).eval a = -(violCount (F.take k) a : Int) := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
              intro hk
              rw [List.range_succ, List.map_append, List.map_singleton, List.foldr_append]
              have hfold_add : ∀ (ts : List (SAPolyAxTerm n)) (init : MLPoly n),
                  (ts.foldr (fun t acc => ((t.junta.toMLPoly.mul
                    ((F.map (fun c => (clauseFalsifyJunta c).toMLPoly.neg)).getD t.axIdx (MLPoly.zero n))).scale
                    t.coeff).add acc) init).eval a =
                  (ts.foldr (fun t acc => ((t.junta.toMLPoly.mul
                    ((F.map (fun c => (clauseFalsifyJunta c).toMLPoly.neg)).getD t.axIdx (MLPoly.zero n))).scale
                    t.coeff).add acc) (MLPoly.zero n)).eval a + init.eval a := by
                intro ts init
                induction ts with
                | nil => simp
                | cons t rest iht =>
                    simp only [List.foldr_cons, MLPoly.eval_add, iht]; omega
              rw [hfold_add, ih (by omega)]
              simp only [List.foldr_cons, List.foldr_nil, MLPoly.eval_add, MLPoly.eval_scale,
                MLPoly.eval_mul, MLPoly.eval_zero, Int.add_zero]
              have h1 : (JuntaTerm.one n).toMLPoly.eval a = 1 := by
                rw [JuntaTerm.toMLPoly_eval]; rfl
              have hget : (F.map (fun c => (clauseFalsifyJunta c).toMLPoly.neg)).getD k (MLPoly.zero n) =
                  (clauseFalsifyJunta F[k]).toMLPoly.neg := by
                have hklt : k < (F.map (fun c => (clauseFalsifyJunta c).toMLPoly.neg)).length := by
                  simp; omega
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt]
              have htake : F.take (k + 1) = F.take k ++ [F[k]] := List.take_succ_eq_append_getElem (by omega)
              rw [h1, hget, MLPoly.neg, MLPoly.eval_scale, clauseFalsifyJunta_eval, htake,
                violCount_append, violCount_cons, violCount_nil]
              omega
        simpa [lhs] using hgen F.length (Nat.le_refl _)
      have hrhs : rhs.eval a = (violCount π.subcubes a : Int) := by
        dsimp only [rhs]
        induction π.subcubes with
        | nil => rfl
        | cons c cs ih =>
            simp only [List.map_cons, List.foldr_cons, MLPoly.eval_add, MLPoly.eval_scale,
              clauseFalsifyJunta_eval, violCount_cons, ih]
            omega
      rw [MLPoly.eval_add, MLPoly.eval_add, hlhs, hrhs, MLPoly.eval_one]
      have hv := π.viol_eq a
      omega
    intro m
    have h1 := hdiff m
    dsimp only [lhs, rhs] at h1
    rw [mlPoly_coeff_add, mlPoly_coeff_one, mlPoly_coeff_zero] at h1
    have hconst : (MLPoly.const n (-(1 : Nat) : Int)).coeff m =
        if Monomial.one n = m then -1 else 0 := by
      dsimp only [MLPoly.const, MLPoly.coeff]
      simp only [show (-(1 : Nat) : Int) ≠ 0 by decide, ↓reduceIte, intSum_cons, intSum_nil,
        Int.add_zero]
      rfl
    rw [hconst]
    split_ifs at h1 ⊢ <;> omega

/-- **Exact Embedding of `SubCubeSums` into Live CNF `SheraliAdamsCore.SAProof F`:**
Every `SubCubeSumsProof F` compiles directly into a static CNF `SAProof F` (`denom = 1`)
using `clauseFalsifyJunta c` as the axiom multiplier for each `c ∈ F`. -/
def subCubeSums_to_saProof {n : Nat} {F : CNF n} (π : SubCubeSumsProof F) :
    SAProof F where
  denom := 1
  denom_pos := Nat.zero_lt_one
  axiomTerms := F.map (fun c => ⟨1, clauseFalsifyJunta c, c⟩)
  juntaTerms := π.subcubes.map (fun c => ⟨1, clauseFalsifyJunta c⟩)
  clauses_valid := by
    rw [List.all_eq_true]
    intro t ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    exact decide_eq_true hc
  refutes := by
    rw [MLPoly.equivBool_eq_true_iff]
    have hdiff : ((saCombPoly (F.map (fun c => ⟨1, clauseFalsifyJunta c, c⟩))
        (π.subcubes.map (fun c => ⟨1, clauseFalsifyJunta c⟩))).add (MLPoly.one n)).Equiv
        (MLPoly.zero n) := by
      apply mlPoly_zero_of_eval_zero
      intro a
      dsimp only [saCombPoly]
      have hlhs_gen : ∀ (G : CNF n),
          ((G.map (fun c => (⟨1, clauseFalsifyJunta c, c⟩ : SAAxiomTerm n))).foldr
            (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
            (MLPoly.zero n)).eval a = -(violCount G a : Int) := by
        intro G
        induction G with
        | nil => rfl
        | cons c cs ih =>
            simp only [List.map_cons, List.foldr_cons, MLPoly.eval_add, MLPoly.eval_scale,
              violCount_cons, ih]
            rw [MLPoly.eval_eq_of_equiv (clauseFalsifyJunta_mul_clausePoly_equiv c) a,
              MLPoly.neg, MLPoly.eval_scale, clauseFalsifyJunta_eval]
            omega
      have hrhs_gen : ∀ (G : CNF n),
          ((G.map (fun c => (⟨1, clauseFalsifyJunta c⟩ : SAJuntaTerm n))).foldr
            (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
            (MLPoly.zero n)).eval a = (violCount G a : Int) := by
        intro G
        induction G with
        | nil => rfl
        | cons c cs ih =>
            simp only [List.map_cons, List.foldr_cons, MLPoly.eval_add, MLPoly.eval_scale,
              clauseFalsifyJunta_eval, violCount_cons, ih]
            omega
      rw [MLPoly.eval_add, MLPoly.eval_add, hlhs_gen F, hrhs_gen π.subcubes, MLPoly.eval_one]
      have hv := π.viol_eq a
      omega
    intro m
    have h1 := hdiff m
    rw [mlPoly_coeff_add, mlPoly_coeff_one, mlPoly_coeff_zero] at h1
    have hconst : (MLPoly.const n (-(1 : Nat) : Int)).coeff m =
        if Monomial.one n = m then -1 else 0 := by
      dsimp only [MLPoly.const, MLPoly.coeff]
      simp only [show (-(1 : Nat) : Int) ≠ 0 by decide, ↓reduceIte, intSum_cons, intSum_nil,
        Int.add_zero]
      rfl
    rw [hconst]
    split_ifs at h1 ⊢ <;> omega


/-! ## Section 3: Subset Cardinality Formulas `SCF_G` (`O(n)` Combinatorial & Algebraic Size) -/

/-- The positive twinned degree `monoPosDeg (clauseTwinMono c)` is at most the number of
negated (`sign = false`) literals in `c`. -/
theorem monoPosDeg_clauseTwinMono_le_negLits {n : Nat} (c : Clause n) :
    monoPosDeg (clauseTwinMono c) ≤ (c.filter (fun l => !l.sign)).length := by
  simp only [monoPosDeg, monoTwinDeg, ↓reduceIte]
  have hnd : ((clauseTwinMono c).vars.filter (fun i => decide (i.val % 2 = 0))).Nodup :=
    (nodup_of_isMonoSorted (clauseTwinMono c).sorted).filter _
  have hsub : ∀ x ∈ (clauseTwinMono c).vars.filter (fun i => decide (i.val % 2 = 0)),
      x ∈ (c.filter (fun l => !l.sign)).map litTwinVar := by
    intro x hx
    obtain ⟨hx_mem, hx_ev⟩ := List.mem_filter.mp hx
    rw [clauseTwinMono, Monomial.mem_ofList] at hx_mem
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx_mem
    refine List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, ?_⟩, rfl⟩
    rcases l with ⟨v, (_ | _)⟩
    · rfl
    · simp only [litTwinVar, twinNeg, ↓reduceIte, decide_eq_true_eq] at hx_ev
      omega
  have hle := nodup_length_le_of_subset _ _ hnd hsub
  simpa only [List.length_map] using hle

/-- The positive twinned degree `monoPosDeg (clauseTwinMono c)` is at most `c.length`. -/
theorem monoPosDeg_clauseTwinMono_le_length {n : Nat} (c : Clause n) :
    monoPosDeg (clauseTwinMono c) ≤ c.length :=
  Nat.le_trans (monoPosDeg_clauseTwinMono_le_negLits c) (List.length_filter_le _ _)

/-- Any clause whose underlying variable list is duplicate-free is non-tautologous. -/
theorem isTautClause_false_of_vars_nodup {n : Nat} :
    ∀ c : Clause n, (c.map Lit.var).Nodup → IsTautClause c = false := by
  intro c hnd
  cases h : IsTautClause c
  · rfl
  · exfalso
    obtain ⟨l, hl, hnl⟩ := (isTautClause_eq_true_iff c).mp h
    clear h
    induction c with
    | nil => cases hl
    | cons a as ih =>
        rw [List.map_cons, List.nodup_cons] at hnd
        obtain ⟨ha_notin, has_nd⟩ := hnd
        have hneq : negLit l ≠ l := by
          rcases l with ⟨v, (_ | _)⟩ <;> intro heq <;> cases heq
        rcases List.mem_cons.mp hl with rfl | hl'
        · rcases List.mem_cons.mp hnl with hnl_eq | hnl'
          · exact hneq hnl_eq
          · have hvar : (negLit l).var ∈ as.map Lit.var :=
              List.mem_map.mpr ⟨negLit l, hnl', rfl⟩
            have hveq : (negLit l).var = l.var := by rcases l with ⟨v, (_ | _)⟩ <;> rfl
            rw [hveq] at hvar
            exact ha_notin hvar
        · rcases List.mem_cons.mp hnl with hnl_eq | hnl'
          · have hvar : l.var ∈ as.map Lit.var := List.mem_map.mpr ⟨l, hl', rfl⟩
            have hveq : l.var = a.var := by
              rw [← hnl_eq]; rcases l with ⟨v, (_ | _)⟩ <;> rfl
            rw [hveq] at hvar
            exact ha_notin hvar
          · exact ih has_nd hl' hnl'

/-- A simple bipartite graph `G = (U ∪ V, E)` on `|U| = |V| = n` with `4 * n + 1` edges
in which every vertex has degree `4` except one designated vertex `leftDeg5 ∈ U` and one
designated vertex `rightDeg5 ∈ V` of degree `5` (Filmus–Mahajan–Sood–Vinyals §4.2.1). -/
structure BipartiteSCFGraph (n : Nat) where
  leftDeg5 : Fin n
  rightDeg5 : Fin n
  src : Fin (4 * n + 1) → Fin n
  dst : Fin (4 * n + 1) → Fin n
  simple : ∀ e₁ e₂ : Fin (4 * n + 1), src e₁ = src e₂ → dst e₁ = dst e₂ → e₁ = e₂
  leftDeg_eq : ∀ u : Fin n,
    ((List.finRange (4 * n + 1)).filter (fun e => decide (src e = u))).length =
      if u = leftDeg5 then 5 else 4
  rightDeg_eq : ∀ v : Fin n,
    ((List.finRange (4 * n + 1)).filter (fun e => decide (dst e = v))).length =
      if v = rightDeg5 then 5 else 4

/-- Incident edges on a left vertex `u ∈ U` in a `BipartiteSCFGraph n`. -/
def BipartiteSCFGraph.leftEdges {n : Nat} (G : BipartiteSCFGraph n) (u : Fin n) :
    List (Fin (4 * n + 1)) :=
  (List.finRange (4 * n + 1)).filter (fun e => decide (G.src e = u))

/-- Incident edges on a right vertex `v ∈ V` in a `BipartiteSCFGraph n`. -/
def BipartiteSCFGraph.rightEdges {n : Nat} (G : BipartiteSCFGraph n) (v : Fin n) :
    List (Fin (4 * n + 1)) :=
  (List.finRange (4 * n + 1)).filter (fun e => decide (G.dst e = v))

private theorem leftEdges_nodup {n : Nat} (G : BipartiteSCFGraph n) (u : Fin n) :
    (G.leftEdges u).Nodup :=
  (List.nodup_finRange (4 * n + 1)).filter _

private theorem rightEdges_nodup {n : Nat} (G : BipartiteSCFGraph n) (v : Fin n) :
    (G.rightEdges v).Nodup :=
  (List.nodup_finRange (4 * n + 1)).filter _

/-- Partition-sum identity: grouping a list `l` by a map `g : α → Fin n` preserves sums of
any `f : α → Nat`. -/
private theorem sum_filter_partition {α : Type} {n : Nat} (g : α → Fin n) (f : α → Nat) :
    ∀ l : List α,
      ((List.finRange n).map (fun u => ((l.filter (fun x => decide (g x = u))).map f).sum)).sum =
        (l.map f).sum := by
  intro l
  induction l with
  | nil =>
      have hzero : ∀ ks : List (Fin n), (ks.map (fun _ => (0 : Nat))).sum = 0 := by
        intro ks; induction ks with
        | nil => rfl
        | cons _ rest _ => simp
      exact hzero (List.finRange n)
  | cons x xs ih =>
      have hstep : ∀ ks : List (Fin n), ks.Nodup →
          (ks.map (fun u =>
            (((x :: xs).filter (fun y => decide (g y = u))).map f).sum)).sum =
          (if g x ∈ ks then f x else 0) +
            (ks.map (fun u =>
              ((xs.filter (fun y => decide (g y = u))).map f).sum)).sum := by
        intro ks hnd
        induction ks with
        | nil => simp
        | cons k rest ihr =>
            rw [List.nodup_cons] at hnd
            obtain ⟨hk_notin, hrest_nd⟩ := hnd
            simp only [List.map_cons, List.sum_cons, List.mem_cons]
            rw [ihr hrest_nd, List.filter_cons]
            by_cases heq : g x = k
            · have hnot : k ∉ rest := hk_notin
              simp only [heq, ↓reduceIte, decide_true, List.map_cons, List.sum_cons, hnot,
                true_or]
              omega
            · simp [heq]; omega
      rw [hstep (List.finRange n) (List.nodup_finRange n), ih]
      simp [List.mem_finRange]

/-- Helper: count elements of `List.finRange (4 * n)` with `k / 4 = u`. -/
private theorem filter_div4_length (n : Nat) (u : Fin n) :
    ((List.finRange (4 * n)).filter (fun k => decide (k.val / 4 = u.val))).length = 4 := by
  let targets : List (Fin (4 * n)) :=
    [⟨4 * u.val, by omega⟩, ⟨4 * u.val + 1, by omega⟩,
     ⟨4 * u.val + 2, by omega⟩, ⟨4 * u.val + 3, by omega⟩]
  have hnd1 : ((List.finRange (4 * n)).filter (fun k => decide (k.val / 4 = u.val))).Nodup :=
    (List.nodup_finRange (4 * n)).filter _
  have hnd2 : targets.Nodup := by
    dsimp only [targets]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, and_true, not_or, not_false_eq_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h <;>
      have hv := congrArg Fin.val h <;> dsimp only at hv <;> omega
  have hsub1 : ∀ x ∈ (List.finRange (4 * n)).filter (fun k => decide (k.val / 4 = u.val)),
      x ∈ targets := by
    intro x hx
    obtain ⟨_, hdiv⟩ := List.mem_filter.mp hx
    simp only [decide_eq_true_eq] at hdiv
    dsimp only [targets]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
    omega
  have hsub2 : ∀ x ∈ targets,
      x ∈ (List.finRange (4 * n)).filter (fun k => decide (k.val / 4 = u.val)) := by
    intro x hx
    dsimp only [targets] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    refine List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true ?_⟩
    rcases hx with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  have hle1 := nodup_length_le_of_subset _ _ hnd1 hsub1
  have hle2 := nodup_length_le_of_subset _ _ hnd2 hsub2
  have htl : targets.length = 4 := rfl
  omega

/-- Helper: count elements of `List.finRange (4 * n)` with `(k / 4 + k % 4) % n = v`. -/
private theorem filter_circ4_length (n : Nat) (hn : 5 ≤ n) (v : Fin n) :
    ((List.finRange (4 * n)).filter
      (fun k => decide ((k.val / 4 + k.val % 4) % n = v.val))).length = 4 := by
  let uOf (j : Nat) : Nat := (v.val + n - j) % n
  have huLt : ∀ j, j < 4 → uOf j < n := fun j _ => Nat.mod_lt _ (by omega)
  let targets : List (Fin (4 * n)) :=
    [⟨4 * uOf 0 + 0, by have := huLt 0 (by omega); omega⟩,
     ⟨4 * uOf 1 + 1, by have := huLt 1 (by omega); omega⟩,
     ⟨4 * uOf 2 + 2, by have := huLt 2 (by omega); omega⟩,
     ⟨4 * uOf 3 + 3, by have := huLt 3 (by omega); omega⟩]
  have hnd1 : ((List.finRange (4 * n)).filter
      (fun k => decide ((k.val / 4 + k.val % 4) % n = v.val))).Nodup :=
    (List.nodup_finRange (4 * n)).filter _
  have hnd2 : targets.Nodup := by
    dsimp only [targets]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, and_true, not_or, not_false_eq_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h <;>
      have hv := congrArg Fin.val h <;> dsimp only at hv <;> omega
  have hmod_inv : ∀ (u j : Nat), u < n → j < 4 → (u + j) % n = v.val → u = uOf j := by
    intro u j hu hj hmod
    dsimp only [uOf]
    have hv := v.isLt
    by_cases h1 : u + j < n
    · rw [Nat.mod_eq_of_lt h1] at hmod
      have : v.val + n - j = u + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
    · have h2 : u + j - n < n := by omega
      have hmod' : (u + j) % n = u + j - n := by
        calc (u + j) % n = ((u + j - n) + n) % n := by congr 1; omega
          _ = (u + j - n) % n := Nat.add_mod_right _ _
          _ = u + j - n := Nat.mod_eq_of_lt h2
      rw [hmod'] at hmod
      have : v.val + n - j = u := by omega
      rw [this, Nat.mod_eq_of_lt hu]
  have hmod_fwd : ∀ j, j < 4 → (uOf j + j) % n = v.val := by
    intro j hj
    dsimp only [uOf]
    have hv := v.isLt
    by_cases h1 : j ≤ v.val
    · have hsub : v.val + n - j = (v.val - j) + n := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : v.val - j < n)]
      have : v.val - j + j = v.val := by omega
      rw [this, Nat.mod_eq_of_lt hv]
    · rw [Nat.mod_eq_of_lt (by omega : v.val + n - j < n)]
      have : v.val + n - j + j = v.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
  have hsub1 : ∀ x ∈ (List.finRange (4 * n)).filter
      (fun k => decide ((k.val / 4 + k.val % 4) % n = v.val)), x ∈ targets := by
    intro x hx
    obtain ⟨_, hmod⟩ := List.mem_filter.mp hx
    simp only [decide_eq_true_eq] at hmod
    have hu_lt : x.val / 4 < n := by omega
    have hj_lt : x.val % 4 < 4 := Nat.mod_lt _ (by decide)
    have hu_eq : x.val / 4 = uOf (x.val % 4) := hmod_inv (x.val / 4) (x.val % 4) hu_lt hj_lt hmod
    have hdiv : x.val = 4 * (x.val / 4) + x.val % 4 := by omega
    dsimp only [targets]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
    have hr : x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 := by omega
    rcases hr with h0 | h1 | h2 | h3
    · left; rw [hdiv, hu_eq, h0]
    · right; left; rw [hdiv, hu_eq, h1]
    · right; right; left; rw [hdiv, hu_eq, h2]
    · right; right; right; rw [hdiv, hu_eq, h3]
  have hsub2 : ∀ x ∈ targets,
      x ∈ (List.finRange (4 * n)).filter
        (fun k => decide ((k.val / 4 + k.val % 4) % n = v.val)) := by
    intro x hx
    dsimp only [targets] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    refine List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true ?_⟩
    rcases hx with rfl | rfl | rfl | rfl <;>
      dsimp only <;>
      (first
        | (rw [show (4 * uOf 0 + 0) / 4 = uOf 0 by omega, show (4 * uOf 0 + 0) % 4 = 0 by omega]
           exact hmod_fwd 0 (by omega))
        | (rw [show (4 * uOf 1 + 1) / 4 = uOf 1 by omega, show (4 * uOf 1 + 1) % 4 = 1 by omega]
           exact hmod_fwd 1 (by omega))
        | (rw [show (4 * uOf 2 + 2) / 4 = uOf 2 by omega, show (4 * uOf 2 + 2) % 4 = 2 by omega]
           exact hmod_fwd 2 (by omega))
        | (rw [show (4 * uOf 3 + 3) / 4 = uOf 3 by omega, show (4 * uOf 3 + 3) % 4 = 3 by omega]
           exact hmod_fwd 3 (by omega)))
  have hle1 := nodup_length_le_of_subset _ _ hnd1 hsub1
  have hle2 := nodup_length_le_of_subset _ _ hnd2 hsub2
  have htl : targets.length = 4 := rfl
  omega

/-- Helper: splitting `List.finRange (m + 1)` into `castSucc` of `List.finRange m` plus `last m`. -/
private theorem finRange_succ_filter_length (m : Nat) (p : Fin (m + 1) → Bool) :
    ((List.finRange (m + 1)).filter p).length =
      ((List.finRange m).filter (fun k => p ⟨k.val, by omega⟩)).length +
        if p ⟨m, Nat.lt_succ_self m⟩ then 1 else 0 := by
  have h1 : (List.finRange (m + 1)) =
      (List.finRange m).map (fun k => (⟨k.val, by omega⟩ : Fin (m + 1))) ++
        [⟨m, Nat.lt_succ_self m⟩] := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      by_cases hi : i < m
      · rw [List.getElem_finRange, List.getElem_append_left (by simp; exact hi),
          List.getElem_map, List.getElem_finRange]
        rfl
      · have hieq : i = m := by simp at h1; omega
        subst hieq
        rw [List.getElem_finRange, List.getElem_append_right (by simp)]
        simp
  rw [h1, List.filter_append, List.length_append, List.filter_map, List.length_map]
  simp only [Function.comp_def, List.filter_cons, List.filter_nil]
  cases p ⟨m, Nat.lt_succ_self m⟩ <;> simp

/-- Explicit constructive `BipartiteSCFGraph n` for every `n ≥ 5`:
edges `0 .. 4n - 1` connect `u = k / 4` to `(u + (k % 4)) % n`, and edge `4n` connects
`0` to `4` (disjoint from `{0, 1, 2, 3}` since `n ≥ 5`). -/
def mkBipartiteSCFGraph (n : Nat) (hn : 5 ≤ n) : BipartiteSCFGraph n where
  leftDeg5 := ⟨0, by omega⟩
  rightDeg5 := ⟨4, by omega⟩
  src := fun e => if h : e.val < 4 * n then ⟨e.val / 4, by omega⟩ else ⟨0, by omega⟩
  dst := fun e => if h : e.val < 4 * n then
      ⟨(e.val / 4 + e.val % 4) % n, Nat.mod_lt _ (by omega)⟩
    else ⟨4, by omega⟩
  simple := by
    intro e₁ e₂ hsrc hdst
    by_cases h1 : e₁.val < 4 * n <;> by_cases h2 : e₂.val < 4 * n
    · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at hsrc hdst
      have hj1 : e₁.val % 4 < 4 := Nat.mod_lt _ (by decide)
      have hj2 : e₂.val % 4 < 4 := Nat.mod_lt _ (by decide)
      rw [hsrc] at hdst
      have hjeq : e₁.val % 4 = e₂.val % 4 := by
        have hlt1 : e₂.val / 4 < n := by omega
        have hmod_ge : ∀ x, n ≤ x → x < 2 * n → x % n = x - n := by
          intro x hx1 hx2
          calc x % n = ((x - n) + n) % n := by congr 1; omega
            _ = (x - n) % n := Nat.add_mod_right _ _
            _ = x - n := Nat.mod_eq_of_lt (by omega)
        by_cases ha : e₂.val / 4 + e₁.val % 4 < n <;>
        by_cases hb : e₂.val / 4 + e₂.val % 4 < n
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hdst; omega
        · rw [Nat.mod_eq_of_lt ha, hmod_ge _ (by omega) (by omega)] at hdst; omega
        · rw [Nat.mod_eq_of_lt hb, hmod_ge _ (by omega) (by omega)] at hdst; omega
        · rw [hmod_ge _ (by omega) (by omega), hmod_ge _ (by omega) (by omega)] at hdst; omega
      apply Fin.ext; omega
    · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at hsrc hdst
      rw [hsrc, Nat.zero_add, Nat.mod_eq_of_lt (by have := Nat.mod_lt e₁.val (by decide : 0 < 4); omega)] at hdst
      have := Nat.mod_lt e₁.val (by decide : 0 < 4)
      omega
    · simp only [h1, h2, ↓reduceDIte, Fin.ext_iff] at hsrc hdst
      rw [← hsrc, Nat.zero_add, Nat.mod_eq_of_lt (by have := Nat.mod_lt e₂.val (by decide : 0 < 4); omega)] at hdst
      have := Nat.mod_lt e₂.val (by decide : 0 < 4)
      omega
    · apply Fin.ext; omega
  leftDeg_eq := by
    intro u
    rw [finRange_succ_filter_length]
    have hlt : ¬ (4 * n < 4 * n) := Nat.lt_irrefl _
    have hpref : (List.filter (fun k : Fin (4 * n) =>
        decide ((if h : k.val < 4 * n then (⟨k.val / 4, by omega⟩ : Fin n) else ⟨0, by omega⟩) = u))
        (List.finRange (4 * n))).length = 4 := by
      have heq : List.filter (fun k : Fin (4 * n) =>
          decide ((if h : k.val < 4 * n then (⟨k.val / 4, by omega⟩ : Fin n) else ⟨0, by omega⟩) = u))
          (List.finRange (4 * n)) =
          (List.finRange (4 * n)).filter (fun k => decide (k.val / 4 = u.val)) := by
        apply List.filter_congr
        intro k _
        simp only [k.isLt, ↓reduceDIte, Fin.ext_iff]
      rw [heq]; exact filter_div4_length n u
    rw [hpref]
    simp only [hlt, ↓reduceDIte]
    by_cases hu : u = ⟨0, by omega⟩
    · simp [hu]
    · have hne : (⟨0, by omega⟩ : Fin n) ≠ u := fun h => hu h.symm
      simp [hu, hne]
  rightDeg_eq := by
    intro v
    rw [finRange_succ_filter_length]
    have hlt : ¬ (4 * n < 4 * n) := Nat.lt_irrefl _
    have hpref : (List.filter (fun k : Fin (4 * n) =>
        decide ((if h : k.val < 4 * n then
          (⟨(k.val / 4 + k.val % 4) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)
          else ⟨4, by omega⟩) = v))
        (List.finRange (4 * n))).length = 4 := by
      have heq : List.filter (fun k : Fin (4 * n) =>
          decide ((if h : k.val < 4 * n then
            (⟨(k.val / 4 + k.val % 4) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)
            else ⟨4, by omega⟩) = v))
          (List.finRange (4 * n)) =
          (List.finRange (4 * n)).filter
            (fun k => decide ((k.val / 4 + k.val % 4) % n = v.val)) := by
        apply List.filter_congr
        intro k _
        simp only [k.isLt, ↓reduceDIte, Fin.ext_iff]
      rw [heq]; exact filter_circ4_length n hn v
    rw [hpref]
    simp only [hlt, ↓reduceDIte]
    by_cases hv : v = ⟨4, by omega⟩
    · simp [hv]
    · have hne : (⟨4, by omega⟩ : Fin n) ≠ v := fun h => hv h.symm
      simp [hv, hne]

/-- 3-subset clauses `f_w` for a degree-4 vertex (`sign = true` for `U`, `false` for `V`). -/
def scfClausesDeg4 {m : Nat} (s : Bool) (e0 e1 e2 e3 : Fin m) : CNF m :=
  [[⟨e0, s⟩, ⟨e1, s⟩, ⟨e2, s⟩],
   [⟨e0, s⟩, ⟨e1, s⟩, ⟨e3, s⟩],
   [⟨e0, s⟩, ⟨e2, s⟩, ⟨e3, s⟩],
   [⟨e1, s⟩, ⟨e2, s⟩, ⟨e3, s⟩]]

/-- 3-subset clauses `f_w` for a degree-5 vertex (`sign = true` for `U`, `false` for `V`). -/
def scfClausesDeg5 {m : Nat} (s : Bool) (e0 e1 e2 e3 e4 : Fin m) : CNF m :=
  [[⟨e0, s⟩, ⟨e1, s⟩, ⟨e2, s⟩], [⟨e0, s⟩, ⟨e1, s⟩, ⟨e3, s⟩],
   [⟨e0, s⟩, ⟨e1, s⟩, ⟨e4, s⟩], [⟨e0, s⟩, ⟨e2, s⟩, ⟨e3, s⟩],
   [⟨e0, s⟩, ⟨e2, s⟩, ⟨e4, s⟩], [⟨e0, s⟩, ⟨e3, s⟩, ⟨e4, s⟩],
   [⟨e1, s⟩, ⟨e2, s⟩, ⟨e3, s⟩], [⟨e1, s⟩, ⟨e2, s⟩, ⟨e4, s⟩],
   [⟨e1, s⟩, ⟨e3, s⟩, ⟨e4, s⟩], [⟨e2, s⟩, ⟨e3, s⟩, ⟨e4, s⟩]]

/-- Table-1 subcube multiset `h_w` (8 clauses) for a degree-4 vertex (`s = true` for `U`,
`s = false` for `V`). -/
def scfSubcubesDeg4 {m : Nat} (s : Bool) (e0 e1 e2 e3 : Fin m) : CNF m :=
  let allS : Clause m := [⟨e0, s⟩, ⟨e1, s⟩, ⟨e2, s⟩, ⟨e3, s⟩]
  let allN : Clause m := [⟨e0, !s⟩, ⟨e1, !s⟩, ⟨e2, !s⟩, ⟨e3, !s⟩]
  [allS, allS, allN, allN,
   [⟨e0, s⟩, ⟨e1, !s⟩, ⟨e2, !s⟩, ⟨e3, !s⟩],
   [⟨e0, !s⟩, ⟨e1, s⟩, ⟨e2, !s⟩, ⟨e3, !s⟩],
   [⟨e0, !s⟩, ⟨e1, !s⟩, ⟨e2, s⟩, ⟨e3, !s⟩],
   [⟨e0, !s⟩, ⟨e1, !s⟩, ⟨e2, !s⟩, ⟨e3, s⟩]]

/-- Table-1 subcube multiset `h_w` (24 clauses) for a degree-5 vertex (`s = true` for `U`,
`s = false` for `V`). -/
def scfSubcubesDeg5 {m : Nat} (s : Bool) (e0 e1 e2 e3 e4 : Fin m) : CNF m :=
  let allS : Clause m := [⟨e0, s⟩, ⟨e1, s⟩, ⟨e2, s⟩, ⟨e3, s⟩, ⟨e4, s⟩]
  let allN : Clause m := [⟨e0, !s⟩, ⟨e1, !s⟩, ⟨e2, !s⟩, ⟨e3, !s⟩, ⟨e4, !s⟩]
  let oneS : CNF m :=
    [[⟨e0, s⟩, ⟨e1, !s⟩, ⟨e2, !s⟩, ⟨e3, !s⟩, ⟨e4, !s⟩],
     [⟨e0, !s⟩, ⟨e1, s⟩, ⟨e2, !s⟩, ⟨e3, !s⟩, ⟨e4, !s⟩],
     [⟨e0, !s⟩, ⟨e1, !s⟩, ⟨e2, s⟩, ⟨e3, !s⟩, ⟨e4, !s⟩],
     [⟨e0, !s⟩, ⟨e1, !s⟩, ⟨e2, !s⟩, ⟨e3, s⟩, ⟨e4, !s⟩],
     [⟨e0, !s⟩, ⟨e1, !s⟩, ⟨e2, !s⟩, ⟨e3, !s⟩, ⟨e4, s⟩]]
  let oneN : CNF m :=
    [[⟨e0, !s⟩, ⟨e1, s⟩, ⟨e2, s⟩, ⟨e3, s⟩, ⟨e4, s⟩],
     [⟨e0, s⟩, ⟨e1, !s⟩, ⟨e2, s⟩, ⟨e3, s⟩, ⟨e4, s⟩],
     [⟨e0, s⟩, ⟨e1, s⟩, ⟨e2, !s⟩, ⟨e3, s⟩, ⟨e4, s⟩],
     [⟨e0, s⟩, ⟨e1, s⟩, ⟨e2, s⟩, ⟨e3, !s⟩, ⟨e4, s⟩],
     [⟨e0, s⟩, ⟨e1, s⟩, ⟨e2, s⟩, ⟨e3, s⟩, ⟨e4, !s⟩]]
  [allS, allS, allS, allS, allS, allS, allS, allN, allN] ++ oneS ++ oneN ++ oneN

/-- Clauses `f_w` for an incident-edge list of length `4` or `5`. -/
def scfVertexClauses {m : Nat} (s : Bool) : List (Fin m) → CNF m
  | [e0, e1, e2, e3] => scfClausesDeg4 s e0 e1 e2 e3
  | [e0, e1, e2, e3, e4] => scfClausesDeg5 s e0 e1 e2 e3 e4
  | _ => []

/-- Subcube multiset `h_w` for an incident-edge list of length `4` or `5`. -/
def scfVertexSubcubes {m : Nat} (s : Bool) : List (Fin m) → CNF m
  | [e0, e1, e2, e3] => scfSubcubesDeg4 s e0 e1 e2 e3
  | [e0, e1, e2, e3, e4] => scfSubcubesDeg5 s e0 e1 e2 e3 e4
  | _ => []

/-- The Subset Cardinality Formula `SCF_G` on `4 * n + 1` edge variables. -/
def scfCNF {n : Nat} (G : BipartiteSCFGraph n) : CNF (4 * n + 1) :=
  (List.finRange n).flatMap (fun u => scfVertexClauses true (G.leftEdges u)) ++
    (List.finRange n).flatMap (fun v => scfVertexClauses false (G.rightEdges v))

/-- The Table-1 `SubCubeSums` clause multiset `H` for `SCF_G`. -/
def scfSubcubes {n : Nat} (G : BipartiteSCFGraph n) : CNF (4 * n + 1) :=
  (List.finRange n).flatMap (fun u => scfVertexSubcubes true (G.leftEdges u)) ++
    (List.finRange n).flatMap (fun v => scfVertexSubcubes false (G.rightEdges v))

/-- Exact truth-table vertex identity for degree-4 vertices (Table 1 & Table 2,
Filmus–Mahajan–Sood–Vinyals §4.2.1). -/
private theorem scf_deg4_bool_identity (s b0 b1 b2 b3 : Bool) :
    let v3 (x y z : Bool) : Nat := if (x == s) || (y == s) || (z == s) then 0 else 1
    let v4 (x y z w sx sy sz sw : Bool) : Nat :=
      if (x == sx) || (y == sy) || (z == sz) || (w == sw) then 0 else 1
    let vf := v3 b0 b1 b2 + v3 b0 b1 b3 + v3 b0 b2 b3 + v3 b1 b2 b3
    let vfp := (if b0 == s then 1 else 0) + (if b1 == s then 1 else 0) +
      (if b2 == s then 1 else 0) + (if b3 == s then 1 else 0)
    let vh := 2 * v4 b0 b1 b2 b3 s s s s + 2 * v4 b0 b1 b2 b3 (!s) (!s) (!s) (!s) +
      v4 b0 b1 b2 b3 s (!s) (!s) (!s) + v4 b0 b1 b2 b3 (!s) s (!s) (!s) +
      v4 b0 b1 b2 b3 (!s) (!s) s (!s) + v4 b0 b1 b2 b3 (!s) (!s) (!s) s
    vf + vfp = vh + 2 := by
  cases s <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- Exact truth-table vertex identity for degree-5 vertices (Table 1 & Table 2,
Filmus–Mahajan–Sood–Vinyals §4.2.1). -/
private theorem scf_deg5_bool_identity (s b0 b1 b2 b3 b4 : Bool) :
    let v3 (x y z : Bool) : Nat := if (x == s) || (y == s) || (z == s) then 0 else 1
    let v5 (x y z w t sx sy sz sw st : Bool) : Nat :=
      if (x == sx) || (y == sy) || (z == sz) || (w == sw) || (t == st) then 0 else 1
    let vf := v3 b0 b1 b2 + v3 b0 b1 b3 + v3 b0 b1 b4 + v3 b0 b2 b3 + v3 b0 b2 b4 +
      v3 b0 b3 b4 + v3 b1 b2 b3 + v3 b1 b2 b4 + v3 b1 b3 b4 + v3 b2 b3 b4
    let vfp := (if b0 == s then 1 else 0) + (if b1 == s then 1 else 0) +
      (if b2 == s then 1 else 0) + (if b3 == s then 1 else 0) + (if b4 == s then 1 else 0)
    let vh := 7 * v5 b0 b1 b2 b3 b4 s s s s s +
      2 * v5 b0 b1 b2 b3 b4 (!s) (!s) (!s) (!s) (!s) +
      v5 b0 b1 b2 b3 b4 s (!s) (!s) (!s) (!s) + v5 b0 b1 b2 b3 b4 (!s) s (!s) (!s) (!s) +
      v5 b0 b1 b2 b3 b4 (!s) (!s) s (!s) (!s) + v5 b0 b1 b2 b3 b4 (!s) (!s) (!s) s (!s) +
      v5 b0 b1 b2 b3 b4 (!s) (!s) (!s) (!s) s +
      2 * (v5 b0 b1 b2 b3 b4 (!s) s s s s + v5 b0 b1 b2 b3 b4 s (!s) s s s +
        v5 b0 b1 b2 b3 b4 s s (!s) s s + v5 b0 b1 b2 b3 b4 s s s (!s) s +
        v5 b0 b1 b2 b3 b4 s s s s (!s))
    vf + vfp = vh + 3 := by
  cases s <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private theorem violCount_scfClausesDeg4 {m : Nat} (s : Bool) (e0 e1 e2 e3 : Fin m)
    (a : Assignment m) :
    violCount (scfClausesDeg4 s e0 e1 e2 e3) a +
      ([e0, e1, e2, e3].map (fun e => if a e == s then 1 else 0)).sum =
      violCount (scfSubcubesDeg4 s e0 e1 e2 e3) a + 2 := by
  have h := scf_deg4_bool_identity s (a e0) (a e1) (a e2) (a e3)
  simp only [scfClausesDeg4, scfSubcubesDeg4, violCount, violClause, Clause.eval, Lit.eval,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.any_cons, List.any_nil,
    Bool.or_false, Bool.or_assoc] at h ⊢
  omega

private theorem violCount_scfClausesDeg5 {m : Nat} (s : Bool) (e0 e1 e2 e3 e4 : Fin m)
    (a : Assignment m) :
    violCount (scfClausesDeg5 s e0 e1 e2 e3 e4) a +
      ([e0, e1, e2, e3, e4].map (fun e => if a e == s then 1 else 0)).sum =
      violCount (scfSubcubesDeg5 s e0 e1 e2 e3 e4) a + 3 := by
  have h := scf_deg5_bool_identity s (a e0) (a e1) (a e2) (a e3) (a e4)
  simp only [scfClausesDeg5, scfSubcubesDeg5, violCount, violClause, Clause.eval, Lit.eval,
    List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.any_cons, List.any_nil,
    Bool.or_false, Bool.or_assoc] at h ⊢
  omega

private theorem violCount_flatMap {α : Type} {m : Nat} (l : List α) (f : α → CNF m)
    (a : Assignment m) :
    violCount (l.flatMap f) a = (l.map (fun x => violCount (f x) a)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, violCount_append, ih]

private theorem scf_sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem scfVertex_identity {m : Nat} (s : Bool) (es : List (Fin m))
    (hlen : es.length = 4 ∨ es.length = 5) (a : Assignment m) :
    violCount (scfVertexClauses s es) a +
      (es.map (fun e => if a e == s then 1 else 0)).sum =
      violCount (scfVertexSubcubes s es) a + (if es.length = 5 then 3 else 2) := by
  rcases hlen with h4 | h5
  · rcases es with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | _⟩⟩⟩⟩ <;> simp at h4
    exact violCount_scfClausesDeg4 s e0 e1 e2 e3 a
  · rcases es with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | _⟩⟩⟩⟩⟩ <;> simp at h5
    exact violCount_scfClausesDeg5 s e0 e1 e2 e3 e4 a

private theorem scfVertexSubcubes_nontaut {m : Nat} (s : Bool) (es : List (Fin m))
    (hnd : es.Nodup) : ∀ c ∈ scfVertexSubcubes s es, IsTautClause c = false := by
  intro c hc
  apply isTautClause_false_of_vars_nodup c
  match es with
  | [e0, e1, e2, e3] =>
      simp only [scfVertexSubcubes, scfSubcubesDeg4, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hnd
  | [e0, e1, e2, e3, e4] =>
      simp only [scfVertexSubcubes, scfSubcubesDeg5, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hnd
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => cases hc

private theorem scfVertexClauses_len_le {m : Nat} (s : Bool) (es : List (Fin m)) :
    ∀ c ∈ scfVertexClauses s es, c.length ≤ 5 := by
  intro c hc
  match es with
  | [e0, e1, e2, e3] =>
      simp only [scfVertexClauses, scfClausesDeg4, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> simp
  | [e0, e1, e2, e3, e4] =>
      simp only [scfVertexClauses, scfClausesDeg5, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => cases hc

private theorem scfVertexSubcubes_len_le {m : Nat} (s : Bool) (es : List (Fin m)) :
    ∀ c ∈ scfVertexSubcubes s es, c.length ≤ 5 := by
  intro c hc
  match es with
  | [e0, e1, e2, e3] =>
      simp only [scfVertexSubcubes, scfSubcubesDeg4, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  | [e0, e1, e2, e3, e4] =>
      simp only [scfVertexSubcubes, scfSubcubesDeg5, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => cases hc

private theorem sum_ite_finRange_eq {n : Nat} (target : Fin n) (a b : Nat) :
    ((List.finRange n).map (fun u => if u = target then a else b)).sum =
      a + b * (n - 1) := by
  have hgen : ∀ (ks : List (Fin n)), ks.Nodup →
      (ks.map (fun u => if u = target then a else b)).sum =
        if target ∈ ks then a + b * (ks.length - 1) else b * ks.length := by
    intro ks hnd
    induction ks with
    | nil => simp
    | cons k rest ih =>
        rw [List.nodup_cons] at hnd
        obtain ⟨hk_notin, hrest_nd⟩ := hnd
        simp only [List.map_cons, List.sum_cons, List.mem_cons, List.length_cons]
        rw [ih hrest_nd]
        by_cases hkt : k = target
        · subst hkt
          simp [hk_notin]
        · have hne : target ≠ k := fun h => hkt h.symm
          simp only [hkt, ↓reduceIte, hne, false_or]
          by_cases hmem : target ∈ rest
          · have hpos : 0 < rest.length := List.length_pos_of_mem hmem
            simp only [hmem, ↓reduceIte, Nat.add_sub_cancel]
            have : b * rest.length = b + b * (rest.length - 1) := by
              cases hrl : rest.length with
              | zero => omega
              | succ r => rw [Nat.mul_succ]; simp; omega
            omega
          · simp only [hmem, ↓reduceIte, Nat.mul_succ]; omega
  rw [hgen (List.finRange n) (List.nodup_finRange n), List.length_finRange]
  simp only [List.mem_finRange, ↓reduceIte]

/-- Exact combinatorial `SubCubeSums` proof of `SCF_G` (Filmus–Mahajan–Sood–Vinyals §4.2.1,
Equation 4.3 / Table 1). -/
def scf_subCubeSums {n : Nat} (G : BipartiteSCFGraph n) :
    SubCubeSumsProof (scfCNF G) where
  subcubes := scfSubcubes G
  nontaut := by
    intro c hc
    rcases List.mem_append.mp hc with hL | hR
    · obtain ⟨u, _, hc'⟩ := List.mem_flatMap.mp hL
      exact scfVertexSubcubes_nontaut true (G.leftEdges u) (leftEdges_nodup G u) c hc'
    · obtain ⟨v, _, hc'⟩ := List.mem_flatMap.mp hR
      exact scfVertexSubcubes_nontaut false (G.rightEdges v) (rightEdges_nodup G v) c hc'
  viol_eq := by
    intro a
    dsimp only [scfCNF, scfSubcubes]
    rw [violCount_append, violCount_append, violCount_flatMap, violCount_flatMap,
      violCount_flatMap, violCount_flatMap]
    have hside : ∀ (s : Bool) (edges : Fin n → List (Fin (4 * n + 1))) (deg5 : Fin n),
        (∀ u, (edges u).length = if u = deg5 then 5 else 4) →
        ((List.finRange n).map (fun u => violCount (scfVertexClauses s (edges u)) a)).sum +
        ((List.finRange n).map (fun u =>
          ((edges u).map (fun e => if a e == s then 1 else 0)).sum)).sum =
        ((List.finRange n).map (fun u => violCount (scfVertexSubcubes s (edges u)) a)).sum +
        ((List.finRange n).map (fun u => if u = deg5 then 3 else 2)).sum := by
      intro s edges deg5 hdegAll
      rw [← scf_sum_map_add, ← scf_sum_map_add]
      congr 1; apply List.map_congr_left; intro u _
      have hdeg := hdegAll u
      have hlen : (edges u).length = 4 ∨ (edges u).length = 5 := by rw [hdeg]; split_ifs <;> omega
      have hid := scfVertex_identity s (edges u) hlen a
      have hite : (if (edges u).length = 5 then 3 else 2) = if u = deg5 then 3 else 2 := by
        by_cases hu : u = deg5 <;> simp [hu] at hdeg ⊢ <;> omega
      rwa [hite] at hid
    have hL_sum := hside true G.leftEdges G.leftDeg5 G.leftDeg_eq
    have hR_sum := hside false G.rightEdges G.rightDeg5 G.rightDeg_eq
    have hpartL :
        ((List.finRange n).map (fun u =>
          ((G.leftEdges u).map (fun e => if a e == true then 1 else 0)).sum)).sum =
        ((List.finRange (4 * n + 1)).map (fun e => if a e == true then 1 else 0)).sum :=
      sum_filter_partition G.src (fun e => if a e == true then 1 else 0) (List.finRange (4 * n + 1))
    have hpartR :
        ((List.finRange n).map (fun v =>
          ((G.rightEdges v).map (fun e => if a e == false then 1 else 0)).sum)).sum =
        ((List.finRange (4 * n + 1)).map (fun e => if a e == false then 1 else 0)).sum :=
      sum_filter_partition G.dst (fun e => if a e == false then 1 else 0) (List.finRange (4 * n + 1))
    have hedges :
        ((List.finRange (4 * n + 1)).map (fun e => if a e == true then 1 else 0)).sum +
        ((List.finRange (4 * n + 1)).map (fun e => if a e == false then 1 else 0)).sum =
        4 * n + 1 := by
      rw [← scf_sum_map_add]
      have h1 : (List.finRange (4 * n + 1)).map (fun e =>
          (if a e == true then 1 else 0) + (if a e == false then 1 else 0)) =
          (List.finRange (4 * n + 1)).map (fun _ => 1) := by
        apply List.map_congr_left
        intro e _
        cases a e <;> rfl
      rw [h1]
      have hones : ∀ ks : List (Fin (4 * n + 1)), (ks.map (fun _ => (1 : Nat))).sum = ks.length := by
        intro ks; induction ks with
        | nil => rfl
        | cons _ rest _ => simp; omega
      rw [hones, List.length_finRange]
    have hconstL := sum_ite_finRange_eq G.leftDeg5 3 2
    have hconstR := sum_ite_finRange_eq G.rightDeg5 3 2
    have hn_pos : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) G.leftDeg5.isLt
    rw [hpartL, hconstL] at hL_sum
    rw [hpartR, hconstR] at hR_sum
    omega

private theorem length_flatMap {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map (fun x => (f x).length)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

private theorem scfVertexClauses_len_eq {m : Nat} (s : Bool) (es : List (Fin m)) :
    (es.length = 4 → (scfVertexClauses s es).length = 4) ∧
    (es.length = 5 → (scfVertexClauses s es).length = 10) := by
  constructor
  · intro h4
    match es with
    | [_, _, _, _] => rfl
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h4
  · intro h5
    match es with
    | [_, _, _, _, _] => rfl
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h5

private theorem scfVertexSubcubes_len_eq {m : Nat} (s : Bool) (es : List (Fin m)) :
    (es.length = 4 → (scfVertexSubcubes s es).length = 8) ∧
    (es.length = 5 → (scfVertexSubcubes s es).length = 24) := by
  constructor
  · intro h4
    match es with
    | [_, _, _, _] => rfl
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h4
  · intro h5
    match es with
    | [_, _, _, _, _] => rfl
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h5

private theorem sum_scf_side_len {n m : Nat} (edges : Fin n → List (Fin m)) (deg5 : Fin n)
    (hdeg : ∀ u, (edges u).length = if u = deg5 then 5 else 4)
    (f : List (Fin m) → CNF m) (c4 c5 : Nat)
    (h4 : ∀ es, es.length = 4 → (f es).length = c4)
    (h5 : ∀ es, es.length = 5 → (f es).length = c5) :
    ((List.finRange n).flatMap (fun u => f (edges u))).length = c5 + c4 * (n - 1) := by
  rw [length_flatMap]
  have hmap : (List.finRange n).map (fun u => (f (edges u)).length) =
      (List.finRange n).map (fun u => if u = deg5 then c5 else c4) := by
    apply List.map_congr_left; intro u _
    have hd := hdeg u
    by_cases hu : u = deg5
    · subst hu; simp only [↓reduceIte] at hd ⊢; exact h5 _ hd
    · simp only [hu, ↓reduceIte] at hd ⊢; exact h4 _ hd
  rw [hmap, sum_ite_finRange_eq deg5 c5 c4]

/-- Exact clause count of `scfCNF G`: `8 * n + 12` (for any `BipartiteSCFGraph n`, `n ≥ 1`). -/
theorem scfCNF_length {n : Nat} (G : BipartiteSCFGraph n) :
    (scfCNF G).length = 8 * n + 12 := by
  dsimp only [scfCNF]; rw [List.length_append]
  have hL := sum_scf_side_len G.leftEdges G.leftDeg5 G.leftDeg_eq (scfVertexClauses true) 4 10
    (fun es h => (scfVertexClauses_len_eq true es).1 h)
    (fun es h => (scfVertexClauses_len_eq true es).2 h)
  have hR := sum_scf_side_len G.rightEdges G.rightDeg5 G.rightDeg_eq (scfVertexClauses false) 4 10
    (fun es h => (scfVertexClauses_len_eq false es).1 h)
    (fun es h => (scfVertexClauses_len_eq false es).2 h)
  have hn_pos : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) G.leftDeg5.isLt
  omega

/-- Exact combinatorial size of `scf_subCubeSums G`: `16 * n + 32`. -/
theorem scf_subCubeSums_combSize {n : Nat} (G : BipartiteSCFGraph n) :
    (scf_subCubeSums G).combSize = 16 * n + 32 := by
  dsimp only [scf_subCubeSums, SubCubeSumsProof.combSize, scfSubcubes]; rw [List.length_append]
  have hL := sum_scf_side_len G.leftEdges G.leftDeg5 G.leftDeg_eq (scfVertexSubcubes true) 8 24
    (fun es h => (scfVertexSubcubes_len_eq true es).1 h)
    (fun es h => (scfVertexSubcubes_len_eq true es).2 h)
  have hR := sum_scf_side_len G.rightEdges G.rightDeg5 G.rightDeg_eq (scfVertexSubcubes false) 8 24
    (fun es h => (scfVertexSubcubes_len_eq false es).1 h)
    (fun es h => (scfVertexSubcubes_len_eq false es).2 h)
  have hn_pos : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) G.leftDeg5.isLt
  omega

/-- **Lemma 4.2 (`scf_subCubeSums_linear`, Filmus–Mahajan–Sood–Vinyals §4.2.1):**
For every `BipartiteSCFGraph n` (in particular `mkBipartiteSCFGraph n hn` for every `n ≥ 5`),
the Subset Cardinality Formula `scfCNF G` admits:
1. a combinatorial `SubCubeSumsProof` of linear size `16 * n + 32`, and
2. an algebraic `AlgSubCubeSumsProof` of linear size at most `94 * (24 * n + 45)`
   (via Proposition 2.2 with positive degree `d = 5`). -/
theorem scf_subCubeSums_linear {n : Nat} (G : BipartiteSCFGraph n) :
    ∃ πa : AlgSubCubeSumsProof (scfCNF G),
      πa.toComb.combSize = 16 * n + 32 ∧
      πa.algSize ≤ 94 * (24 * n + 45) := by
  have hF : ∀ c ∈ scfCNF G, monoPosDeg (clauseTwinMono c) ≤ 5 := by
    intro c hc
    apply Nat.le_trans (monoPosDeg_clauseTwinMono_le_length c)
    rcases List.mem_append.mp hc with hL | hR
    · obtain ⟨u, _, hc'⟩ := List.mem_flatMap.mp hL
      exact scfVertexClauses_len_le true (G.leftEdges u) c hc'
    · obtain ⟨v, _, hc'⟩ := List.mem_flatMap.mp hR
      exact scfVertexClauses_len_le false (G.rightEdges v) c hc'
  have hG : ∀ c ∈ (scf_subCubeSums G).subcubes, monoPosDeg (clauseTwinMono c) ≤ 5 := by
    intro c hc
    apply Nat.le_trans (monoPosDeg_clauseTwinMono_le_length c)
    rcases List.mem_append.mp hc with hL | hR
    · obtain ⟨u, _, hc'⟩ := List.mem_flatMap.mp hL
      exact scfVertexSubcubes_len_le true (G.leftEdges u) c hc'
    · obtain ⟨v, _, hc'⟩ := List.mem_flatMap.mp hR
      exact scfVertexSubcubes_len_le false (G.rightEdges v) c hc'
  obtain ⟨πa, hsub, halg⟩ := subCubeSums_posDeg_to_algSize (scf_subCubeSums G) 5 hF hG
  refine ⟨πa, ?_, ?_⟩
  · dsimp only [AlgSubCubeSumsProof.toComb, SubCubeSumsProof.combSize]
    rw [hsub]
    exact scf_subCubeSums_combSize G
  · rw [scfCNF_length G, scf_subCubeSums_combSize G] at halg
    have hcoeff : 1 + 3 * (2 ^ 5 - 1) = 94 := by decide
    rw [hcoeff] at halg
    have hsum : 8 * n + 12 + (16 * n + 32) + 1 = 24 * n + 45 := by omega
    rw [hsum] at halg
    exact halg


/-! ## Section 4: Pigeonhole Principle `PHP_m` (`O(m^4)`) & Unconditional `DAG-Res ⊊_p SubCubeSums` -/

/-- Auxiliary builder for `P_i^δ` clauses starting at `v0` with intermediate positive literals `mid`. -/
def adjPairClausesFrom {N : Nat} (v0 : Fin N) (mid : List (Fin N)) : List (Fin N) → CNF N
  | [] => []
  | vk :: rest =>
      ([⟨v0, false⟩] ++ mid.map (fun u => ⟨u, true⟩) ++ [⟨vk, false⟩]) ::
        adjPairClausesFrom v0 (mid ++ [vk]) rest

/-- Residual at-most-one clauses `P_i^δ` over an ordered variable list `vs`:
`¬x_{v_j} ∨ (⋁_{j < l < k} x_{v_l}) ∨ ¬x_{v_k}` for all `j < k`. -/
def adjPairClauses {N : Nat} : List (Fin N) → CNF N
  | [] => []
  | v :: vs => adjPairClausesFrom v [] vs ++ adjPairClauses vs

/-- Auxiliary builder for `H2_j^δ` clauses starting at `v0` with intermediate positive literals `mid`. -/
def tripleClausesFrom {N : Nat} (v0 : Fin N) (mid : List (Fin N)) : List (Fin N) → CNF N
  | [] => []
  | vk :: rest =>
      rest.map (fun vi' =>
        [⟨v0, false⟩] ++ mid.map (fun u => ⟨u, true⟩) ++ [⟨vk, false⟩, ⟨vi', false⟩]) ++
        tripleClausesFrom v0 (mid ++ [vk]) rest

/-- Residual at-most-two clauses `H2_j^δ` over an ordered variable list `vs`:
`¬x_{v_i} ∨ (⋁_{i < l < k} x_{v_l}) ∨ ¬x_{v_k} ∨ ¬x_{v_{i'}}` for all `i < k < i'`. -/
def tripleClauses {N : Nat} : List (Fin N) → CNF N
  | [] => []
  | v :: vs => tripleClausesFrom v [] vs ++ tripleClauses vs

private theorem clause_eval_append {N : Nat} (c₁ c₂ : Clause N) (a : Assignment N) :
    (c₁ ++ c₂).eval a = (c₁.eval a || c₂.eval a) :=
  List.any_append

private theorem eval_map_pos_eq_false {N : Nat} (mid : List (Fin N)) (a : Assignment N)
    (hall : ∀ u ∈ mid, a u = false) :
    Clause.eval (mid.map (fun u => (⟨u, true⟩ : Lit N))) a = false := by
  induction mid with
  | nil => rfl
  | cons u us ih =>
      simp only [List.map_cons, Clause.eval_cons, Lit.eval, hall u List.mem_cons_self]
      exact ih (fun w hw => hall w (List.mem_cons_of_mem u hw))

private theorem eval_map_pos_eq_true_of_mem {N : Nat} (mid : List (Fin N)) (a : Assignment N)
    {u : Fin N} (hu : u ∈ mid) (hat : a u = true) :
    Clause.eval (mid.map (fun w => (⟨w, true⟩ : Lit N))) a = true := by
  rw [Clause.eval_eq_true_iff]
  refine ⟨⟨u, true⟩, List.mem_map.mpr ⟨u, hu, rfl⟩, ?_⟩
  simp [Lit.eval, hat]

private theorem adjPairClausesFrom_viol_zero_of_v0_false {N : Nat} (v0 : Fin N)
    (mid vs : List (Fin N)) (a : Assignment N) (hv0 : a v0 = false) :
    violCount (adjPairClausesFrom v0 mid vs) a = 0 := by
  induction vs generalizing mid with
  | nil => rfl
  | cons vk rest ih =>
      dsimp only [adjPairClausesFrom]
      rw [violCount_cons, ih (mid ++ [vk])]
      have hv : violClause ([⟨v0, false⟩] ++ mid.map (fun u => ⟨u, true⟩) ++ [⟨vk, false⟩]) a = 0 := by
        dsimp only [violClause, Clause.eval]
        simp [Lit.eval, hv0]
      omega

private theorem adjPairClausesFrom_viol_zero_of_mid_true {N : Nat} (v0 : Fin N)
    (mid vs : List (Fin N)) (a : Assignment N) {u : Fin N} (hu : u ∈ mid) (hat : a u = true) :
    violCount (adjPairClausesFrom v0 mid vs) a = 0 := by
  induction vs generalizing mid with
  | nil => rfl
  | cons vk rest ih =>
      dsimp only [adjPairClausesFrom]
      rw [violCount_cons, ih (mid ++ [vk]) (List.mem_append_left _ hu)]
      have hmid : Clause.eval (mid.map (fun w => (⟨w, true⟩ : Lit N))) a = true :=
        eval_map_pos_eq_true_of_mem mid a hu hat
      have hv : violClause ([⟨v0, false⟩] ++ mid.map (fun w => ⟨w, true⟩) ++ [⟨vk, false⟩]) a = 0 := by
        dsimp only [violClause]
        rw [clause_eval_append, clause_eval_append, hmid]
        simp
      omega

private theorem adjPairClausesFrom_viol_of_v0_true {N : Nat} (v0 : Fin N)
    (mid vs : List (Fin N)) (a : Assignment N) (hv0 : a v0 = true)
    (hmid : ∀ u ∈ mid, a u = false) :
    violCount (adjPairClausesFrom v0 mid vs) a =
      if 0 < (vs.filter (fun u => a u)).length then 1 else 0 := by
  induction vs generalizing mid with
  | nil => rfl
  | cons vk rest ih =>
      dsimp only [adjPairClausesFrom]
      rw [violCount_cons, List.filter_cons]
      cases hvk : a vk
      · have hv_head :
            violClause ([⟨v0, false⟩] ++ mid.map (fun u => ⟨u, true⟩) ++ [⟨vk, false⟩]) a = 0 := by
          dsimp only [violClause]
          rw [clause_eval_append]
          simp [Clause.eval, Lit.eval, hvk]
        have hmid' : ∀ u ∈ mid ++ [vk], a u = false := by
          intro u hu
          rcases List.mem_append.mp hu with h1 | h2
          · exact hmid u h1
          · rw [List.mem_singleton.mp h2]; exact hvk
        rw [hv_head, Nat.zero_add, ih (mid ++ [vk]) hmid']
        simp
      · have hmid_f : Clause.eval (mid.map (fun u => (⟨u, true⟩ : Lit N))) a = false :=
          eval_map_pos_eq_false mid a hmid
        have hv_head :
            violClause ([⟨v0, false⟩] ++ mid.map (fun u => ⟨u, true⟩) ++ [⟨vk, false⟩]) a = 1 := by
          dsimp only [violClause]
          rw [clause_eval_append, clause_eval_append, hmid_f]
          simp [Clause.eval, Lit.eval, hv0, hvk]
        have hv_tail : violCount (adjPairClausesFrom v0 (mid ++ [vk]) rest) a = 0 :=
          adjPairClausesFrom_viol_zero_of_mid_true v0 (mid ++ [vk]) rest a
            (List.mem_append_right _ List.mem_cons_self) hvk
        rw [hv_head, hv_tail, Nat.add_zero]
        simp

/-- Exact violation count of `adjPairClauses vs`: `(vs.filter a).length - 1`. -/
theorem adjPairClauses_violCount {N : Nat} (vs : List (Fin N)) (a : Assignment N) :
    violCount (adjPairClauses vs) a = (vs.filter (fun u => a u)).length - 1 := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
      dsimp only [adjPairClauses]
      rw [violCount_append, ih, List.filter_cons]
      cases hv : a v
      · rw [adjPairClausesFrom_viol_zero_of_v0_false v [] rest a hv]; simp
      · rw [adjPairClausesFrom_viol_of_v0_true v [] rest a hv (fun _ h => by cases h)]
        simp only [↓reduceIte, List.length_cons]
        split_ifs <;> omega

private theorem violCount_map_zero {α : Type} {N : Nat} (xs : List α) (f : α → Clause N)
    (a : Assignment N) (hz : ∀ x ∈ xs, violClause (f x) a = 0) :
    violCount (xs.map f) a = 0 := by
  induction xs with
  | nil => rfl
  | cons x r ih =>
      rw [List.map_cons, violCount_cons, hz x List.mem_cons_self,
        ih (fun y hy => hz y (List.mem_cons_of_mem x hy))]

private theorem tripleClausesFrom_viol_zero_of_v0_false {N : Nat} (v0 : Fin N)
    (mid vs : List (Fin N)) (a : Assignment N) (hv0 : a v0 = false) :
    violCount (tripleClausesFrom v0 mid vs) a = 0 := by
  induction vs generalizing mid with
  | nil => rfl
  | cons vk rest ih =>
      dsimp only [tripleClausesFrom]
      rw [violCount_append, ih (mid ++ [vk]), violCount_map_zero]
      intro vi' _
      dsimp only [violClause, Clause.eval]; simp [Lit.eval, hv0]

private theorem tripleClausesFrom_viol_zero_of_mid_true {N : Nat} (v0 : Fin N)
    (mid vs : List (Fin N)) (a : Assignment N) {u : Fin N} (hu : u ∈ mid) (hat : a u = true) :
    violCount (tripleClausesFrom v0 mid vs) a = 0 := by
  induction vs generalizing mid with
  | nil => rfl
  | cons vk rest ih =>
      dsimp only [tripleClausesFrom]
      rw [violCount_append, ih (mid ++ [vk]) (List.mem_append_left _ hu), violCount_map_zero]
      intro vi' _
      have hmid := eval_map_pos_eq_true_of_mem mid a hu hat
      dsimp only [violClause]; rw [clause_eval_append, clause_eval_append, hmid]; simp

private theorem tripleClausesFrom_viol_of_v0_true {N : Nat} (v0 : Fin N)
    (mid vs : List (Fin N)) (a : Assignment N) (hv0 : a v0 = true)
    (hmid : ∀ u ∈ mid, a u = false) :
    violCount (tripleClausesFrom v0 mid vs) a = (vs.filter (fun u => a u)).length - 1 := by
  induction vs generalizing mid with
  | nil => rfl
  | cons vk rest ih =>
      dsimp only [tripleClausesFrom]
      rw [violCount_append, List.filter_cons]
      cases hvk : a vk
      · rw [violCount_map_zero _ _ _ (fun vi' _ => by
            dsimp only [violClause]; rw [clause_eval_append]; simp [Clause.eval, Lit.eval, hvk])]
        have hmid' : ∀ u ∈ mid ++ [vk], a u = false := by
          intro u hu; rcases List.mem_append.mp hu with h1 | h2
          · exact hmid u h1
          · rw [List.mem_singleton.mp h2]; exact hvk
        rw [Nat.zero_add, ih (mid ++ [vk]) hmid']; simp
      · have hmid_f := eval_map_pos_eq_false mid a hmid
        have hhead : violCount (rest.map (fun vi' =>
            [⟨v0, false⟩] ++ mid.map (fun u => ⟨u, true⟩) ++ [⟨vk, false⟩, ⟨vi', false⟩])) a =
            (rest.filter (fun u => a u)).length := by
          clear ih
          induction rest with
          | nil => rfl
          | cons vi' r ih' =>
              simp only [List.map_cons, violCount_cons, ih', List.filter_cons]
              dsimp only [violClause]
              rw [clause_eval_append, clause_eval_append, hmid_f]
              cases hvi' : a vi' <;> simp [Clause.eval, Lit.eval, hv0, hvk, hvi']
              omega
        have hv_tail := tripleClausesFrom_viol_zero_of_mid_true v0 (mid ++ [vk]) rest a
          (List.mem_append_right _ List.mem_cons_self) hvk
        rw [hhead, hv_tail, Nat.add_zero]; simp

private theorem choose2_succ_sub (c : Nat) :
    (c - 1) + (c - 1) * (c - 2) / 2 = c * (c - 1) / 2 := by
  cases c with
  | zero => rfl
  | succ k =>
      cases k with
      | zero => rfl
      | succ t =>
          simp only [Nat.add_sub_cancel]
          have hsub : t + 1 + 1 - 2 = t := by omega
          have h2 : (t + 2) * (t + 1) = 2 * (t + 1) + (t + 1) * t := by
            rw [Nat.add_mul, Nat.mul_comm t (t + 1), Nat.add_comm]
          have hdiv : (2 * (t + 1) + (t + 1) * t) / 2 = (t + 1) + (t + 1) * t / 2 :=
            Nat.mul_add_div (by decide : 0 < 2) (t + 1) ((t + 1) * t)
          rw [hsub, h2, hdiv]

/-- Exact violation count of `tripleClauses vs`: `C(c - 1, 2) = (c - 1) * (c - 2) / 2`, where
`c = (vs.filter a).length`. -/
theorem tripleClauses_violCount {N : Nat} (vs : List (Fin N)) (a : Assignment N) :
    violCount (tripleClauses vs) a =
      ((vs.filter (fun u => a u)).length - 1) * ((vs.filter (fun u => a u)).length - 2) / 2 := by
  induction vs with
  | nil => simp [tripleClauses]
  | cons v rest ih =>
      dsimp only [tripleClauses]
      rw [violCount_append, ih, List.filter_cons]
      cases hv : a v
      · rw [tripleClausesFrom_viol_zero_of_v0_false v [] rest a hv]; simp
      · rw [tripleClausesFrom_viol_of_v0_true v [] rest a hv (fun _ h => by cases h)]
        simp only [↓reduceIte, List.length_cons, Nat.add_sub_cancel]
        have hsub : (rest.filter (fun u => a u)).length + 1 - 2 =
            (rest.filter (fun u => a u)).length - 1 := by omega
        rw [hsub]
        exact choose2_succ_sub (rest.filter (fun u => a u)).length

private theorem adjPairClausesFrom_props {N : Nat} (v0 : Fin N) (mid vs : List (Fin N))
    (hnd : (v0 :: (mid ++ vs)).Nodup) :
    (∀ c ∈ adjPairClausesFrom v0 mid vs,
      IsTautClause c = false ∧ (c.filter (fun l => !l.sign)).length ≤ 2) ∧
    (adjPairClausesFrom v0 mid vs).length = vs.length := by
  induction vs generalizing mid with
  | nil => exact ⟨(fun _ h => by cases h), rfl⟩
  | cons vk rest ih =>
      have hnd' : (v0 :: ((mid ++ [vk]) ++ rest)).Nodup := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hnd
      obtain ⟨ih_p, ih_len⟩ := ih (mid ++ [vk]) hnd'
      constructor
      · intro c hc
        dsimp only [adjPairClausesFrom] at hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · constructor
          · apply isTautClause_false_of_vars_nodup
            have hvars : (([(⟨v0, false⟩ : Lit N)] ++ mid.map (fun u => (⟨u, true⟩ : Lit N)) ++
                [(⟨vk, false⟩ : Lit N)]).map Lit.var) = v0 :: (mid ++ [vk]) := by
              simp [List.map_map, Function.comp_def]
            rw [hvars]
            rw [List.nodup_cons] at hnd ⊢
            obtain ⟨hv0_nin, hmv_nd⟩ := hnd
            refine ⟨fun hmem => hv0_nin ?_, ?_⟩
            · rcases List.mem_append.mp hmem with h1 | h2
              · exact List.mem_append_left _ h1
              · rw [List.mem_singleton.mp h2]
                exact List.mem_append_right _ List.mem_cons_self
            · rw [List.nodup_append] at hmv_nd ⊢
              obtain ⟨hmid_nd, _, hdisj⟩ := hmv_nd
              refine ⟨hmid_nd, List.nodup_singleton vk, fun a ha b hb => ?_⟩
              rw [List.mem_singleton.mp hb]; exact hdisj a ha vk List.mem_cons_self
          · have hflt : (mid.map (fun u => (⟨u, true⟩ : Lit N))).filter (fun l => !l.sign) = [] := by
              clear ih ih_p; induction mid with | nil => rfl | cons _ _ _ => simp
            simp [List.filter_append, hflt]
        · exact ih_p c hc'
      · dsimp only [adjPairClausesFrom]; simp only [List.length_cons, ih_len]

private theorem adjPairClauses_props {N : Nat} (vs : List (Fin N)) (hnd : vs.Nodup) :
    (∀ c ∈ adjPairClauses vs,
      IsTautClause c = false ∧ (c.filter (fun l => !l.sign)).length ≤ 2) ∧
    (adjPairClauses vs).length ≤ vs.length * vs.length := by
  induction vs with
  | nil => exact ⟨(fun _ h => by cases h), Nat.le_refl 0⟩
  | cons v rest ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨hv_nin, hrest_nd⟩ := hnd
      obtain ⟨hp1, hl1⟩ := adjPairClausesFrom_props v [] rest (List.nodup_cons.mpr ⟨hv_nin, hrest_nd⟩)
      obtain ⟨hp2, hl2⟩ := ih hrest_nd
      refine ⟨fun c hc => ?_, ?_⟩
      · rcases List.mem_append.mp hc with h1 | h2
        · exact hp1 c h1
        · exact hp2 c h2
      · dsimp only [adjPairClauses]
        rw [List.length_append, hl1, List.length_cons]
        have hsq : (rest.length + 1) * (rest.length + 1) =
            rest.length * rest.length + 2 * rest.length + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        omega

private theorem tripleClausesFrom_props {N : Nat} (v0 : Fin N) (mid vs : List (Fin N))
    (hnd : (v0 :: (mid ++ vs)).Nodup) :
    (∀ c ∈ tripleClausesFrom v0 mid vs,
      IsTautClause c = false ∧ (c.filter (fun l => !l.sign)).length ≤ 3) ∧
    (tripleClausesFrom v0 mid vs).length ≤ vs.length * vs.length := by
  induction vs generalizing mid with
  | nil => exact ⟨(fun _ h => by cases h), Nat.le_refl 0⟩
  | cons vk rest ih =>
      have hnd' : (v0 :: ((mid ++ [vk]) ++ rest)).Nodup := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hnd
      obtain ⟨ih_p, ih_len⟩ := ih (mid ++ [vk]) hnd'
      constructor
      · intro c hc
        dsimp only [tripleClausesFrom] at hc
        rcases List.mem_append.mp hc with hhead | htail
        · obtain ⟨vi', hvi', rfl⟩ := List.mem_map.mp hhead
          constructor
          · apply isTautClause_false_of_vars_nodup
            have hvars : (([(⟨v0, false⟩ : Lit N)] ++ mid.map (fun u => (⟨u, true⟩ : Lit N)) ++
                [(⟨vk, false⟩ : Lit N), (⟨vi', false⟩ : Lit N)]).map Lit.var) =
                v0 :: (mid ++ [vk, vi']) := by
              simp [List.map_map, Function.comp_def]
            rw [hvars]
            rw [List.nodup_cons] at hnd ⊢
            obtain ⟨hv0_nin, hmv_nd⟩ := hnd
            rw [List.nodup_append] at hmv_nd
            obtain ⟨hmid_nd, hkr_nd, hdisj⟩ := hmv_nd
            rw [List.nodup_cons] at hkr_nd
            obtain ⟨hvk_nin, _⟩ := hkr_nd
            refine ⟨fun hmem => hv0_nin ?_, ?_⟩
            · rcases List.mem_append.mp hmem with h1 | h2
              · exact List.mem_append_left _ h1
              · rcases List.mem_cons.mp h2 with rfl | h3
                · exact List.mem_append_right _ List.mem_cons_self
                · rw [List.mem_singleton.mp h3]
                  exact List.mem_append_right _ (List.mem_cons_of_mem vk hvi')
            · rw [List.nodup_append]
              refine ⟨hmid_nd, ?_, fun a ha b hb => ?_⟩
              · rw [List.nodup_cons]
                refine ⟨fun h => hvk_nin (by rwa [List.mem_singleton.mp h]), List.nodup_singleton _⟩
              · rcases List.mem_cons.mp hb with rfl | h3
                · exact hdisj a ha b List.mem_cons_self
                · rw [List.mem_singleton.mp h3]
                  exact hdisj a ha vi' (List.mem_cons_of_mem vk hvi')
          · have hflt : (mid.map (fun u => (⟨u, true⟩ : Lit N))).filter (fun l => !l.sign) = [] := by
              clear ih ih_p; induction mid with | nil => rfl | cons _ _ _ => simp
            simp [List.filter_append, hflt]
        · exact ih_p c htail
      · dsimp only [tripleClausesFrom]
        rw [List.length_append, List.length_map, List.length_cons]
        have hsq : (rest.length + 1) * (rest.length + 1) =
            rest.length * rest.length + 2 * rest.length + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        omega

private theorem tripleClauses_props {N : Nat} (vs : List (Fin N)) (hnd : vs.Nodup) :
    (∀ c ∈ tripleClauses vs,
      IsTautClause c = false ∧ (c.filter (fun l => !l.sign)).length ≤ 3) ∧
    (tripleClauses vs).length ≤ vs.length * vs.length * vs.length := by
  induction vs with
  | nil => exact ⟨(fun _ h => by cases h), Nat.le_refl 0⟩
  | cons v rest ih =>
      rw [List.nodup_cons] at hnd
      obtain ⟨hv_nin, hrest_nd⟩ := hnd
      obtain ⟨hp1, hl1⟩ := tripleClausesFrom_props v [] rest (List.nodup_cons.mpr ⟨hv_nin, hrest_nd⟩)
      obtain ⟨hp2, hl2⟩ := ih hrest_nd
      refine ⟨fun c hc => ?_, ?_⟩
      · rcases List.mem_append.mp hc with h1 | h2
        · exact hp1 c h1
        · exact hp2 c h2
      · dsimp only [tripleClauses]
        rw [List.length_append, List.length_cons]
        have h1 : rest.length * rest.length * (rest.length + 1) =
            rest.length * rest.length * rest.length + rest.length * rest.length := by
          rw [Nat.mul_add, Nat.mul_one]
        have h2 := Nat.mul_le_mul_right (rest.length + 1)
          (Nat.mul_le_mul (Nat.le_succ rest.length) (Nat.le_succ rest.length))
        have h3 : (tripleClausesFrom v [] rest).length + (tripleClauses rest).length ≤
            rest.length * rest.length * (rest.length + 1) := by omega
        exact Nat.le_trans h3 h2

/-- Row variable list for pigeon `i` in `PHP_m`. -/
def phpRowVars (m : Nat) (i : Fin (m + 1)) : List (Fin ((m + 1) * m)) :=
  (List.finRange m).map (fun j => phpVar m i j)

/-- Column variable list for hole `j` in `PHP_m`. -/
def phpColVars (m : Nat) (j : Fin m) : List (Fin ((m + 1) * m)) :=
  (List.finRange (m + 1)).map (fun i => phpVar m i j)

/-- Residual `PHP^δ_m` clause multiset (`P^δ ∪ H1^δ ∪ H2^δ`, Filmus–Mahajan–Sood–Vinyals §4.2.2)
directly on `PNP.PigeonholeTreeResolution.phpCNF m`. -/
def phpDeltaCNF (m : Nat) : CNF ((m + 1) * m) :=
  (List.finRange (m + 1)).flatMap (fun i => adjPairClauses (phpRowVars m i)) ++
    (List.finRange m).map (fun j => (phpColVars m j).map (fun v => ⟨v, true⟩)) ++
    (List.finRange m).flatMap (fun j => tripleClauses (phpColVars m j))

private theorem phpRowVars_nodup (m : Nat) (i : Fin (m + 1)) : (phpRowVars m i).Nodup := by
  dsimp only [phpRowVars]
  exact (List.nodup_finRange m).map (fun _ _ h => (phpVar_inj h).2)

private theorem phpColVars_nodup (m : Nat) (j : Fin m) : (phpColVars m j).Nodup := by
  dsimp only [phpColVars]
  exact (List.nodup_finRange (m + 1)).map (fun _ _ h => (phpVar_inj h).1)

/-- Row sum `r_i = ∑_j a(x_{i, j})` for pigeon `i`. -/
def phpRowSum (m : Nat) (a : Assignment ((m + 1) * m)) (i : Fin (m + 1)) : Nat :=
  ((List.finRange m).filter (fun j => a (phpVar m i j))).length

/-- Column sum `c_j = ∑_i a(x_{i, j})` for hole `j`. -/
def phpColSum (m : Nat) (a : Assignment ((m + 1) * m)) (j : Fin m) : Nat :=
  ((List.finRange (m + 1)).filter (fun i => a (phpVar m i j))).length

private theorem sum_map_sum_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil =>
      have hzero : ∀ ks : List β, (ks.map (fun _ => (0 : Nat))).sum = 0 := by
        intro ks; induction ks with
        | nil => rfl
        | cons _ _ _ => simp
      exact (hzero ys).symm
  | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [← scf_sum_map_add]

private theorem filter_length_eq_sum_ite {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
      cases p x <;> simp
      omega

/-- Double-counting row sums equals column sums: `∑_i r_i = ∑_j c_j`. -/
theorem php_row_col_double_count (m : Nat) (a : Assignment ((m + 1) * m)) :
    ((List.finRange (m + 1)).map (phpRowSum m a)).sum =
      ((List.finRange m).map (phpColSum m a)).sum := by
  have hL : (List.finRange (m + 1)).map (phpRowSum m a) =
      (List.finRange (m + 1)).map (fun i =>
        ((List.finRange m).map (fun j => if a (phpVar m i j) then 1 else 0)).sum) := by
    apply List.map_congr_left
    intro i _
    exact filter_length_eq_sum_ite (List.finRange m) (fun j => a (phpVar m i j))
  have hR : (List.finRange m).map (phpColSum m a) =
      (List.finRange m).map (fun j =>
        ((List.finRange (m + 1)).map (fun i => if a (phpVar m i j) then 1 else 0)).sum) := by
    apply List.map_congr_left
    intro j _
    exact filter_length_eq_sum_ite (List.finRange (m + 1)) (fun i => a (phpVar m i j))
  rw [hL, hR]
  exact sum_map_sum_comm (List.finRange (m + 1)) (List.finRange m)
    (fun i j => if a (phpVar m i j) then 1 else 0)

/-- **Proposition 4.7 (`php_row_col_identity`, Filmus–Mahajan–Sood–Vinyals §4.2.2):**
For any Boolean `(m + 1) × m` matrix `a` with row sums `r_i` and column sums `c_j`:
`#{i | r_i = 0} + ∑_j C(c_j, 2) = 1 + #{j | c_j = 0} + ∑_i (r_i - 1) + ∑_j C(c_j - 1, 2)`. -/
theorem php_row_col_identity (m : Nat) (a : Assignment ((m + 1) * m)) :
    ((List.finRange (m + 1)).map (fun i => if phpRowSum m a i = 0 then 1 else 0)).sum +
      ((List.finRange m).map (fun j => phpColSum m a j * (phpColSum m a j - 1) / 2)).sum =
    1 + ((List.finRange m).map (fun j => if phpColSum m a j = 0 then 1 else 0)).sum +
      ((List.finRange (m + 1)).map (fun i => phpRowSum m a i - 1)).sum +
      ((List.finRange m).map (fun j =>
        (phpColSum m a j - 1) * (phpColSum m a j - 2) / 2)).sum := by
  have hones : ∀ (k : Nat), ((List.finRange k).map (fun _ => (1 : Nat))).sum = k := by
    intro k
    have hg : ∀ ks : List (Fin k), (ks.map (fun _ => (1 : Nat))).sum = ks.length := by
      intro ks; induction ks with | nil => rfl | cons _ _ _ => simp; omega
    rw [hg, List.length_finRange]
  have hrow :
      ((List.finRange (m + 1)).map (fun i => phpRowSum m a i - 1)).sum + (m + 1) =
        ((List.finRange (m + 1)).map (phpRowSum m a)).sum +
          ((List.finRange (m + 1)).map (fun i => if phpRowSum m a i = 0 then 1 else 0)).sum := by
    have hsum :
        ((List.finRange (m + 1)).map (fun i => phpRowSum m a i - 1)).sum +
          ((List.finRange (m + 1)).map (fun _ => (1 : Nat))).sum =
        ((List.finRange (m + 1)).map (phpRowSum m a)).sum +
          ((List.finRange (m + 1)).map (fun i => if phpRowSum m a i = 0 then 1 else 0)).sum := by
      rw [← scf_sum_map_add, ← scf_sum_map_add]
      congr 1; apply List.map_congr_left; intro i _
      cases h : phpRowSum m a i <;> simp
    rwa [hones (m + 1)] at hsum
  have hcol :
      ((List.finRange m).map (fun j =>
          (phpColSum m a j - 1) * (phpColSum m a j - 2) / 2)).sum +
        ((List.finRange m).map (phpColSum m a)).sum +
        ((List.finRange m).map (fun j => if phpColSum m a j = 0 then 1 else 0)).sum =
      ((List.finRange m).map (fun j => phpColSum m a j * (phpColSum m a j - 1) / 2)).sum + m := by
    have hsum :
        ((List.finRange m).map (fun j =>
            (phpColSum m a j - 1) * (phpColSum m a j - 2) / 2)).sum +
          ((List.finRange m).map (phpColSum m a)).sum +
          ((List.finRange m).map (fun j => if phpColSum m a j = 0 then 1 else 0)).sum =
        ((List.finRange m).map (fun j => phpColSum m a j * (phpColSum m a j - 1) / 2)).sum +
          ((List.finRange m).map (fun _ => (1 : Nat))).sum := by
      rw [← scf_sum_map_add, ← scf_sum_map_add, ← scf_sum_map_add]
      congr 1; apply List.map_congr_left; intro j _
      have hstep := choose2_succ_sub (phpColSum m a j)
      cases hc : phpColSum m a j with
      | zero => simp
      | succ k =>
          rw [hc] at hstep
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hstep ⊢
          omega
    rwa [hones m] at hsum
  have hdc := php_row_col_double_count m a
  omega

private theorem pairs_lt_sum_eq_choose2 {k : Nat} (p : Fin k → Bool) :
    ∀ is : List (Fin k), is.Pairwise (fun x y => x.val < y.val) →
      (is.map (fun i₁ =>
        ((is.filter (fun i₂ => decide (i₁.val < i₂.val))).map
          (fun i₂ => if p i₁ && p i₂ then 1 else 0)).sum)).sum =
        (is.filter p).length * ((is.filter p).length - 1) / 2 := by
  intro is hpw
  induction is with
  | nil => simp
  | cons x xs ih =>
      rw [List.pairwise_cons] at hpw
      obtain ⟨hx_lt, hxs_pw⟩ := hpw
      rw [List.map_cons, List.sum_cons]
      have hflt_x : (x :: xs).filter (fun i₂ => decide (x.val < i₂.val)) = xs := by
        rw [List.filter_cons, decide_eq_false (Nat.lt_irrefl x.val)]
        have hall : ∀ y ∈ xs, decide (x.val < y.val) = true := fun y hy => decide_eq_true (hx_lt y hy)
        exact List.filter_eq_self.mpr hall
      have hrest :
          (xs.map (fun i₁ =>
            (((x :: xs).filter (fun i₂ => decide (i₁.val < i₂.val))).map
              (fun i₂ => if p i₁ && p i₂ then 1 else 0)).sum)) =
          (xs.map (fun i₁ =>
            ((xs.filter (fun i₂ => decide (i₁.val < i₂.val))).map
              (fun i₂ => if p i₁ && p i₂ then 1 else 0)).sum)) := by
        apply List.map_congr_left
        intro i₁ hi₁
        have hnot : ¬ (i₁.val < x.val) := Nat.not_lt_of_gt (hx_lt i₁ hi₁)
        simp only [List.filter_cons, decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte]
      rw [hflt_x, hrest, ih hxs_pw, List.filter_cons]
      cases hpx : p x
      · have hzero : (xs.map (fun i₂ => if false && p i₂ then 1 else 0)).sum = 0 := by
          clear ih; induction xs with | nil => rfl | cons _ _ _ => simp
        simp only [Bool.false_and] at hzero ⊢
        rw [hzero, Nat.zero_add]; simp
      · simp only [Bool.true_and, ↓reduceIte, List.length_cons, Nat.add_sub_cancel]
        rw [← filter_length_eq_sum_ite xs p]
        have hstep := choose2_succ_sub ((xs.filter p).length + 1)
        simp only [Nat.add_sub_cancel] at hstep
        have hsub : (xs.filter p).length + 1 - 2 = (xs.filter p).length - 1 := by omega
        rw [hsub] at hstep
        exact hstep

private theorem finRange_pairwise_lt (k : Nat) :
    (List.finRange k).Pairwise (fun x y => x.val < y.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hlt
  simp only [List.getElem_finRange]
  exact hlt

private theorem violClause_posList_eq_ite {N : Nat} {α : Type} (l : List α) (f : α → Fin N)
    (a : Assignment N) :
    violClause (l.map (fun x => ⟨f x, true⟩)) a =
      if (l.filter (fun x => a (f x))).length = 0 then 1 else 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, violClause, Clause.eval_cons, Lit.eval, List.filter_cons] at ih ⊢
      cases hx : a (f x) <;> simp at ih ⊢
      exact ih

private theorem violCount_map {α : Type} {N : Nat} (l : List α) (f : α → Clause N)
    (a : Assignment N) :
    violCount (l.map f) a = (l.map (fun x => violClause (f x) a)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, violCount_cons, List.sum_cons, ih]

/-- Exact violation count of `phpCNF m`: `#{i | r_i = 0} + ∑_j C(c_j, 2)`. -/
theorem violCount_phpCNF (m : Nat) (a : Assignment ((m + 1) * m)) :
    violCount (phpCNF m) a =
      ((List.finRange (m + 1)).map (fun i => if phpRowSum m a i = 0 then 1 else 0)).sum +
        ((List.finRange m).map (fun j => phpColSum m a j * (phpColSum m a j - 1) / 2)).sum := by
  dsimp only [phpCNF]
  rw [violCount_append]
  congr 1
  · rw [violCount_map]
    congr 1; apply List.map_congr_left; intro i _
    exact violClause_posList_eq_ite (List.finRange m) (fun j => phpVar m i j) a
  · rw [violCount_flatMap]
    have hinner :
        (List.finRange (m + 1)).map (fun i₁ =>
          violCount (((List.finRange (m + 1)).filter (fun i₂ => decide (i₁.val < i₂.val))).flatMap
            (fun i₂ => (List.finRange m).map (fun j => phpInjectivityClause m i₁ i₂ j))) a) =
        (List.finRange (m + 1)).map (fun i₁ =>
          ((List.finRange m).map (fun j =>
            (((List.finRange (m + 1)).filter (fun i₂ => decide (i₁.val < i₂.val))).map
              (fun i₂ => if a (phpVar m i₁ j) && a (phpVar m i₂ j) then 1 else 0)).sum)).sum) := by
      apply List.map_congr_left; intro i₁ _
      rw [violCount_flatMap, ← sum_map_sum_comm]
      congr 1; apply List.map_congr_left; intro i₂ _
      rw [violCount_map]
      congr 1; apply List.map_congr_left; intro j _
      dsimp only [violClause, phpInjectivityClause, Clause.eval, Lit.eval]
      cases h1 : a (phpVar m i₁ j) <;> cases h2 : a (phpVar m i₂ j) <;> simp [h1, h2]
    rw [hinner, sum_map_sum_comm]
    congr 1; apply List.map_congr_left; intro j _
    exact pairs_lt_sum_eq_choose2 (fun i => a (phpVar m i j))
      (List.finRange (m + 1)) (finRange_pairwise_lt (m + 1))

/-- **Theorem 4.5 / Corollary 4.6 (`php_subCubeSums`, Filmus–Mahajan–Sood–Vinyals §4.2.2):**
Combinatorial `SubCubeSumsProof (phpCNF m)` using `phpDeltaCNF m` directly on the live
`PNP.PigeonholeTreeResolution.phpCNF m`. -/
def php_subCubeSums (m : Nat) : SubCubeSumsProof (phpCNF m) where
  subcubes := phpDeltaCNF m
  nontaut := by
    intro c hc
    dsimp only [phpDeltaCNF] at hc
    rcases List.mem_append.mp hc with hL | hH2
    · rcases List.mem_append.mp hL with hP | hH1
      · obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hP
        exact ((adjPairClauses_props (phpRowVars m i) (phpRowVars_nodup m i)).1 c hci).1
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hH1
        apply isTautClause_false_of_vars_nodup
        have heq : ((phpColVars m j).map (fun v => (⟨v, true⟩ : Lit ((m + 1) * m)))).map Lit.var =
            phpColVars m j := by simp [List.map_map, Function.comp_def]
        rw [heq]; exact phpColVars_nodup m j
    · obtain ⟨j, _, hcj⟩ := List.mem_flatMap.mp hH2
      exact ((tripleClauses_props (phpColVars m j) (phpColVars_nodup m j)).1 c hcj).1
  viol_eq := by
    intro a
    rw [violCount_phpCNF m a]
    dsimp only [phpDeltaCNF]
    rw [violCount_append, violCount_append, violCount_flatMap, violCount_flatMap]
    have hP :
        ((List.finRange (m + 1)).map (fun i => violCount (adjPairClauses (phpRowVars m i)) a)).sum =
        ((List.finRange (m + 1)).map (fun i => phpRowSum m a i - 1)).sum := by
      congr 1; apply List.map_congr_left; intro i _
      rw [adjPairClauses_violCount]; dsimp only [phpRowVars, phpRowSum]
      rw [List.filter_map, List.length_map]; rfl
    have hH1 :
        violCount ((List.finRange m).map (fun j => (phpColVars m j).map (fun v => ⟨v, true⟩))) a =
        ((List.finRange m).map (fun j => if phpColSum m a j = 0 then 1 else 0)).sum := by
      rw [violCount_map]
      congr 1; apply List.map_congr_left; intro j _
      dsimp only [phpColVars, phpColSum]
      rw [List.map_map]
      exact violClause_posList_eq_ite (List.finRange (m + 1)) (fun i => phpVar m i j) a
    have hH2 :
        ((List.finRange m).map (fun j => violCount (tripleClauses (phpColVars m j)) a)).sum =
        ((List.finRange m).map (fun j =>
          (phpColSum m a j - 1) * (phpColSum m a j - 2) / 2)).sum := by
      congr 1; apply List.map_congr_left; intro j _
      rw [tripleClauses_violCount]; dsimp only [phpColVars, phpColSum]
      rw [List.filter_map, List.length_map]; rfl
    rw [hP, hH1, hH2]
    have hid := php_row_col_identity m a
    omega

/-- Exact `O(m^4)` combinatorial size bound for `php_subCubeSums m`. -/
theorem php_subCubeSums_combSize_le (m : Nat) :
    (php_subCubeSums m).combSize ≤ (m + 1) * (m * m) + m + m * ((m + 1) * (m + 1) * (m + 1)) := by
  have hsum_le : ∀ {α : Type} (l : List α) (f : α → Nat) (B : Nat),
      (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B := by
    intro α l f B hle
    induction l with
    | nil => simp
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hx := hle x List.mem_cons_self
        have hxs := ih (fun y hy => hle y (List.mem_cons_of_mem x hy))
        rw [Nat.add_mul, Nat.one_mul]; omega
  dsimp only [php_subCubeSums, SubCubeSumsProof.combSize, phpDeltaCNF]
  rw [List.length_append, List.length_append, length_flatMap, List.length_map, List.length_finRange,
    length_flatMap]
  have h1 : ((List.finRange (m + 1)).map (fun i => (adjPairClauses (phpRowVars m i)).length)).sum ≤
      (m + 1) * (m * m) := by
    have h := hsum_le (List.finRange (m + 1))
      (fun i => (adjPairClauses (phpRowVars m i)).length) (m * m) (fun i _ => by
        have hp := (adjPairClauses_props (phpRowVars m i) (phpRowVars_nodup m i)).2
        have hl : (phpRowVars m i).length = m := by simp [phpRowVars]
        rwa [hl] at hp)
    simpa only [List.length_finRange] using h
  have h2 : ((List.finRange m).map (fun j => (tripleClauses (phpColVars m j)).length)).sum ≤
      m * ((m + 1) * (m + 1) * (m + 1)) := by
    have h := hsum_le (List.finRange m)
      (fun j => (tripleClauses (phpColVars m j)).length) ((m + 1) * (m + 1) * (m + 1)) (fun j _ => by
        have hp := (tripleClauses_props (phpColVars m j) (phpColVars_nodup m j)).2
        have hl : (phpColVars m j).length = m + 1 := by simp [phpColVars]
        rwa [hl] at hp)
    simpa only [List.length_finRange] using h
  omega

/-- Clause count bound `(phpCNF m).length ≤ (m + 1) + (m + 1) * ((m + 1) * m)`. -/
theorem phpCNF_length_le (m : Nat) :
    (phpCNF m).length ≤ (m + 1) + (m + 1) * ((m + 1) * m) := by
  have hsum_le : ∀ {α : Type} (l : List α) (f : α → Nat) (B : Nat),
      (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B := by
    intro α l f B hle
    induction l with
    | nil => simp
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hx := hle x List.mem_cons_self
        have hxs := ih (fun y hy => hle y (List.mem_cons_of_mem x hy))
        rw [Nat.add_mul, Nat.one_mul]; omega
  dsimp only [phpCNF]
  rw [List.length_append, List.length_map, List.length_finRange, length_flatMap]
  have h2 : ((List.finRange (m + 1)).map (fun i₁ =>
      (((List.finRange (m + 1)).filter (fun i₂ => decide (i₁.val < i₂.val))).flatMap (fun i₂ =>
        (List.finRange m).map (fun j => phpInjectivityClause m i₁ i₂ j))).length)).sum ≤
      (m + 1) * ((m + 1) * m) := by
    have h := hsum_le (List.finRange (m + 1))
      (fun i₁ => (((List.finRange (m + 1)).filter (fun i₂ => decide (i₁.val < i₂.val))).flatMap
        (fun i₂ => (List.finRange m).map (fun j => phpInjectivityClause m i₁ i₂ j))).length)
      ((m + 1) * m) (fun i₁ _ => by
        rw [length_flatMap]
        have hi := hsum_le
          ((List.finRange (m + 1)).filter (fun i₂ => decide (i₁.val < i₂.val)))
          (fun i₂ => ((List.finRange m).map (fun j => phpInjectivityClause m i₁ i₂ j)).length)
          m (fun _ _ => by simp)
        have hfl : ((List.finRange (m + 1)).filter (fun i₂ => decide (i₁.val < i₂.val))).length ≤
            m + 1 := by
          have := List.length_filter_le (fun i₂ : Fin (m + 1) => decide (i₁.val < i₂.val))
            (List.finRange (m + 1))
          simpa only [List.length_finRange] using this
        exact Nat.le_trans hi (Nat.mul_le_mul_right m hfl))
    simpa only [List.length_finRange] using h
  omega

/-- **Corollary 4.8 (`php_algSubCubeSums`, Filmus–Mahajan–Sood–Vinyals §4.2.2):**
Every `phpCNF m` has an algebraic `AlgSubCubeSumsProof (phpCNF m)` of polynomial size
`≤ 66 * (m + 2) ^ 4` (via `monoPosDeg ≤ 3` and Proposition 2.2). -/
theorem php_algSubCubeSums (m : Nat) :
    ∃ πa : AlgSubCubeSumsProof (phpCNF m),
      πa.toComb.combSize ≤ 2 * (m + 2) ^ 4 ∧
      πa.algSize ≤ 66 * (m + 2) ^ 4 := by
  have hF : ∀ c ∈ phpCNF m, monoPosDeg (clauseTwinMono c) ≤ 3 := by
    intro c hc
    apply Nat.le_trans (monoPosDeg_clauseTwinMono_le_negLits c)
    dsimp only [phpCNF] at hc
    rcases List.mem_append.mp hc with htot | hinj
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
      have hflt : ((phpTotalityClause m i).filter (fun l => !l.sign)) = [] := by
        dsimp only [phpTotalityClause]
        induction List.finRange m with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      rw [hflt]; simp
    · obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hinj
      obtain ⟨i₂, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
      simp [phpInjectivityClause]
  have hG : ∀ c ∈ (php_subCubeSums m).subcubes, monoPosDeg (clauseTwinMono c) ≤ 3 := by
    intro c hc
    apply Nat.le_trans (monoPosDeg_clauseTwinMono_le_negLits c)
    dsimp only [php_subCubeSums, phpDeltaCNF] at hc
    rcases List.mem_append.mp hc with hL | hH2
    · rcases List.mem_append.mp hL with hP | hH1
      · obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hP
        have h2 := ((adjPairClauses_props (phpRowVars m i) (phpRowVars_nodup m i)).1 c hci).2
        omega
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hH1
        have hflt : (((phpColVars m j).map (fun v => (⟨v, true⟩ : Lit ((m + 1) * m)))).filter
            (fun l => !l.sign)) = [] := by
          induction phpColVars m j with
          | nil => rfl
          | cons _ _ ih => simp [ih]
        rw [hflt]; simp
    · obtain ⟨j, _, hcj⟩ := List.mem_flatMap.mp hH2
      exact ((tripleClauses_props (phpColVars m j) (phpColVars_nodup m j)).1 c hcj).2
  obtain ⟨πa, hsub, halg⟩ := subCubeSums_posDeg_to_algSize (php_subCubeSums m) 3 hF hG
  have hpow4 : (m + 2) ^ 4 = (m + 2) * (m + 2) * (m + 2) * (m + 2) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hcomb_le : (php_subCubeSums m).combSize ≤ 2 * (m + 2) ^ 4 := by
    have h1 := php_subCubeSums_combSize_le m
    have ha : (m + 1) * (m * m) + m ≤ (m + 2) ^ 4 := by
      rw [hpow4]
      have t1 : (m + 1) * (m * m) ≤ (m + 2) * (m + 2) * (m + 2) := by
        have := Nat.mul_le_mul (by omega : m + 1 ≤ m + 2)
          (Nat.mul_le_mul (by omega : m ≤ m + 2) (by omega : m ≤ m + 2))
        simpa [Nat.mul_assoc] using this
      have t2 : m ≤ (m + 2) * (m + 2) * (m + 2) := by
        have hge1 : 1 ≤ (m + 2) * (m + 2) := Nat.mul_pos (by omega) (by omega)
        have := Nat.mul_le_mul (by omega : m ≤ m + 2) hge1
        simpa [Nat.mul_assoc] using this
      have t3 : (m + 2) * (m + 2) * (m + 2) * 2 ≤ (m + 2) * (m + 2) * (m + 2) * (m + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hb : m * ((m + 1) * (m + 1) * (m + 1)) ≤ (m + 2) ^ 4 := by
      rw [hpow4]
      have := Nat.mul_le_mul (by omega : m ≤ m + 2)
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega : m + 1 ≤ m + 2) (by omega : m + 1 ≤ m + 2))
          (by omega : m + 1 ≤ m + 2))
      simpa [Nat.mul_assoc] using this
    omega
  have hcnf_le : (phpCNF m).length + 1 ≤ (m + 2) ^ 4 := by
    have h1 := phpCNF_length_le m
    rw [hpow4]
    have t1 : (m + 1) * ((m + 1) * m) ≤ (m + 2) * (m + 2) * (m + 2) := by
      have := Nat.mul_le_mul (by omega : m + 1 ≤ m + 2)
        (Nat.mul_le_mul (by omega : m + 1 ≤ m + 2) (by omega : m ≤ m + 2))
      simpa [Nat.mul_assoc] using this
    have t2 : m + 1 + 1 ≤ (m + 2) * (m + 2) * (m + 2) := by
      have hge1 : 1 ≤ (m + 2) * (m + 2) := Nat.mul_pos (by omega) (by omega)
      have := Nat.mul_le_mul (by omega : m + 2 ≤ m + 2) hge1
      simp only [Nat.mul_one] at this; rw [Nat.mul_assoc]; exact this
    have t3 : (m + 2) * (m + 2) * (m + 2) * 2 ≤ (m + 2) * (m + 2) * (m + 2) * (m + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  refine ⟨πa, ?_, ?_⟩
  · dsimp only [AlgSubCubeSumsProof.toComb, SubCubeSumsProof.combSize]
    rw [hsub]; exact hcomb_le
  · have hcoeff : 1 + 3 * (2 ^ 3 - 1) = 22 := by decide
    rw [hcoeff] at halg
    have hsum : (phpCNF m).length + (php_subCubeSums m).combSize + 1 ≤ 3 * (m + 2) ^ 4 := by omega
    have hmul := Nat.mul_le_mul_left 22 hsum
    omega

/-! ### `CNFProofSystem` Packaging & Unconditional `DAG-Res ⊊_p SubCubeSums` -/

/-- Weakening-free `MaxRes` packaged as a `CNFProofSystem`. -/
def maxResSystem : CNFProofSystem where
  Proof := MaxResRefutation
  size := MaxResRefutation.size
  sound := maxResRefutation_sound

/-- `MaxResW` packaged as a `CNFProofSystem`. -/
def maxResWSystem : CNFProofSystem where
  Proof := MaxResWRefutation
  size := MaxResWRefutation.size
  sound := maxResWRefutation_sound

/-- Combinatorial `SubCubeSums` packaged as a `CNFProofSystem`. -/
def subCubeSumsSystem : CNFProofSystem where
  Proof := SubCubeSumsProof
  size := SubCubeSumsProof.combSize
  sound := subCubeSums_sound

/-- Algebraic `AlgSubCubeSums` packaged as a `CNFProofSystem`. -/
def algSubCubeSumsSystem : CNFProofSystem where
  Proof := AlgSubCubeSumsProof
  size := AlgSubCubeSumsProof.algSize
  sound := algSubCubeSums_sound

/-- `MaxResW` polynomially simulates weakening-free `MaxRes` (exact identity embedding). -/
theorem maxResW_p_simulates_maxRes : PSimulates maxResWSystem maxResSystem := by
  refine ⟨1, 1, fun {n F} π => ⟨maxResRefutationToMaxResW π, ?_⟩⟩
  have hsz : maxResWSystem.size (maxResRefutationToMaxResW π) = maxResSystem.size π := by
    dsimp only [maxResWSystem, maxResSystem, MaxResWRefutation.size, maxResRefutationToMaxResW,
      MaxResRefutation.size]
    exact maxResDerivToMaxResW_size π.deriv
  rw [hsz, Nat.pow_one, Nat.one_mul]; omega

/-- `MaxResW` linearly simulates Tree-Like Resolution on every non-tautologous CNF
(`size ≤ 2 * tree.size`, Lemma 3.1). -/
theorem maxResW_p_simulates_treeRes_nontaut {n : Nat} {F : CNF n}
    (hnt : ∀ c ∈ F, IsTautClause c = false) (π : treeResSystem.Proof F) :
    ∃ πw : maxResWSystem.Proof F, maxResWSystem.size πw ≤ 2 * treeResSystem.size π := by
  obtain ⟨πw, _, hle⟩ := maxResW_simulates_treeRes hnt π
  exact ⟨πw, hle⟩

/-- Combinatorial `SubCubeSums` polynomially simulates `MaxResW` on arbitrary CNFs
(dropping any tautologies at the end preserves `violCount` and `[] ∈ dropTauts final`). -/
theorem subCubeSums_p_simulates_maxResW : PSimulates subCubeSumsSystem maxResWSystem := by
  refine ⟨1, 2, fun {n F} π => ?_⟩
  let cleaned := dropTauts π.final
  have hnil : [] ∈ cleaned :=
    List.mem_filter.mpr ⟨π.has_empty, rfl⟩
  let πs : SubCubeSumsProof F := {
    subcubes := removeFirst [] cleaned
    nontaut := fun c hc => by
      have hm : c ∈ cleaned := (perm_cons_removeFirst hnil).symm.subset (List.mem_cons_of_mem _ hc)
      dsimp only [cleaned, dropTauts] at hm
      have hnt := (List.mem_filter.mp hm).2
      cases ht : IsTautClause c
      · rfl
      · rw [ht] at hnt; cases hnt
    viol_eq := fun a => by
      have hv := maxResWDeriv_violCount_eq π.deriv a
      have hd := violCount_dropTauts π.final a
      have hr := violCount_eq_add_removeFirst hnil a
      have he : violClause ([] : Clause n) a = 1 := rfl
      dsimp only [cleaned] at hr ⊢
      omega
  }
  refine ⟨πs, ?_⟩
  show (removeFirst [] cleaned).length ≤ 1 * (π.size + cnfSize F + n + 2) ^ 2
  have h1 : (removeFirst [] cleaned).length ≤ cleaned.length := by
    have := length_removeFirst_of_mem hnil; omega
  have h2 : cleaned.length ≤ π.final.length := List.length_filter_le _ _
  have h3 : π.final.length ≤ F.length + max (n - 2) 1 * π.size := maxResWDeriv_length_le π.deriv
  have hF_le_gen : ∀ G : CNF n, G.length ≤ cnfSize G := by
    intro G; induction G with
    | nil => exact Nat.le_refl 0
    | cons c cs ih => simp only [cnfSize, List.length_cons]; omega
  have hF_le : F.length ≤ cnfSize F := hF_le_gen F
  have hmax_le : max (n - 2) 1 ≤ n + 2 := by omega
  have hprod : max (n - 2) 1 * π.size ≤ (n + 2) * π.size := Nat.mul_le_mul_right _ hmax_le
  rw [Nat.one_mul, Nat.pow_two]
  have hsq : F.length + (n + 2) * π.size ≤
      (π.size + cnfSize F + n + 2) * (π.size + cnfSize F + n + 2) := by
    have ha : F.length ≤ (π.size + cnfSize F + n + 2) * 1 := by rw [Nat.mul_one]; omega
    have hb : (n + 2) * π.size ≤ (π.size + cnfSize F + n + 2) * π.size :=
      Nat.mul_le_mul_right _ (by omega)
    have hadd : (π.size + cnfSize F + n + 2) * 1 + (π.size + cnfSize F + n + 2) * π.size =
        (π.size + cnfSize F + n + 2) * (1 + π.size) := (Nat.mul_add _ _ _).symm
    have hc : (π.size + cnfSize F + n + 2) * (1 + π.size) ≤
        (π.size + cnfSize F + n + 2) * (π.size + cnfSize F + n + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  omega

/-- Combinatorial `SubCubeSums` polynomially simulates algebraic `AlgSubCubeSums` (`combSize ≤ algSize`). -/
theorem subCubeSums_p_simulates_algSubCubeSums :
    PSimulates subCubeSumsSystem algSubCubeSumsSystem := by
  refine ⟨1, 1, fun {n F} πa => ⟨πa.toComb, ?_⟩⟩
  obtain ⟨h1, h2⟩ := algSubCubeSums_size_chain πa
  show πa.toComb.combSize ≤ 1 * (πa.algSize + cnfSize F + n + 2) ^ 1
  rw [Nat.pow_one, Nat.one_mul]; omega

/-- **Unconditional Non-Simulation `AlgSubCubeSums ≰_p DAG-Res` (`DAG-Res ⊊_p SubCubeSums`):**
General DAG Resolution cannot polynomially simulate algebraic `AlgSubCubeSums` (nor combinatorial
`SubCubeSums`), witnessed unconditionally by `phpCNF n` (`O(n^4)` `AlgSubCubeSums` vs.
superpolynomial `DAGResProof` from `PNP.TreeCPCommunicationCore.dagRes_php_superpoly_lower_bound`). -/
theorem dagRes_cannot_p_simulate_algSubCubeSums :
    ¬ PSimulates dagResSystem algSubCubeSumsSystem := by
  intro ⟨c, k, hsim⟩
  obtain ⟨n, hn2, hlb⟩ := dagRes_php_superpoly_lower_bound (4 * k) (c * 72 ^ k)
  obtain ⟨πa, _, halg⟩ := php_algSubCubeSums n
  obtain ⟨πR, hπR⟩ := hsim (cnf := phpCNF n) πa
  have hgt := hlb πR
  have hbase : πa.algSize + cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ 72 * (n + 2) ^ 4 := by
    have hcnf := cnfSize_phpCNF_le n
    have hge4 : 1 ≤ n + 2 := by omega
    have hcub_le : (n + 2) ^ 3 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right hge4 (by decide)
    have hsq_le : (n + 1) * n ≤ (n + 2) ^ 4 := by
      have hsq : (n + 1) * n ≤ (n + 2) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      exact Nat.le_trans hsq (Nat.pow_le_pow_right hge4 (by decide))
    have h2_le : 2 ≤ (n + 2) ^ 4 := by
      calc 2 ≤ 4 ^ 4 := by decide
        _ ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have hcnf4 : cnfSize (phpCNF n) ≤ 4 * (n + 2) ^ 4 := by
      have h4 := Nat.mul_le_mul_left 4 hcub_le; omega
    omega
  have hup : πR.size ≤ c * 72 ^ k * (n + 2) ^ (4 * k) := by
    calc πR.size
        ≤ c * (πa.algSize + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ k := hπR
      _ ≤ c * (72 * (n + 2) ^ 4) ^ k :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbase k)
      _ = c * (72 ^ k * ((n + 2) ^ 4) ^ k) := by rw [Nat.mul_pow]
      _ = c * 72 ^ k * (n + 2) ^ (4 * k) := by rw [← Nat.pow_mul, Nat.mul_assoc]
  omega

/-- **Unconditional Non-Simulation `SubCubeSums ≰_p DAG-Res`:**
General DAG Resolution cannot polynomially simulate combinatorial `SubCubeSums`. -/
theorem dagRes_cannot_p_simulate_subCubeSums :
    ¬ PSimulates dagResSystem subCubeSumsSystem := by
  intro ⟨c, k, hsim⟩
  apply dagRes_cannot_p_simulate_algSubCubeSums
  refine ⟨c, k, fun {n cnf} πa => ?_⟩
  obtain ⟨πR, hπR⟩ := hsim (cnf := cnf) πa.toComb
  obtain ⟨h1, h2⟩ := algSubCubeSums_size_chain πa
  have hsz : subCubeSumsSystem.size πa.toComb ≤ algSubCubeSumsSystem.size πa := by
    show πa.toComb.combSize ≤ πa.algSize; omega
  refine ⟨πR, Nat.le_trans hπR (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k))⟩

/-- **Explicit Quantitative `DAG-Res` vs. `SubCubeSums` Exponential Separation on `phpCNF n`:**
For every `n ≥ 4 ^ 125`, `phpCNF n` admits an algebraic `AlgSubCubeSumsProof` of size
`≤ 66 * (n + 2) ^ 4` while every general `DAGResProof (phpCNF n)` requires exponential size
`2 ^ (natRoot 125 n) ≤ (πR.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1`. -/
theorem dagRes_vs_subCubeSums_php_exp_separation (n : Nat) (hn : 4 ^ 125 ≤ n) :
    (∃ πa : AlgSubCubeSumsProof (phpCNF n),
      πa.toComb.combSize ≤ 2 * (n + 2) ^ 4 ∧ πa.algSize ≤ 66 * (n + 2) ^ 4) ∧
    (∀ πR : DAGResProof (phpCNF n),
      4 ≤ natRoot 125 n ∧
      2 ^ (natRoot 125 n) ≤
        (πR.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1) :=
  ⟨php_algSubCubeSums n, fun πR => dagRes_php_exp_lower_bound n hn πR⟩

end PNP.SubCubeSumsProofSystem
