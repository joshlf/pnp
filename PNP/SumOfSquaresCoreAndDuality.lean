/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SheraliAdamsCore
import PNP.SheraliAdamsPHPLowerBound

/-!
# Static Sum-of-Squares (`SoS`) Core, `SA ≤ SoS` Simulation, and Pseudo-Expectation Duality

This module mechanizes the static rational Sum-of-Squares (`SoS`) propositional proof system over
Boolean `{0, 1}^n` multilinear polynomials, together with its canonical polynomial simulation of
Sherali–Adams (`SA`) and its semidefinite pseudo-expectation duality, building directly on
`PNP.SheraliAdamsCore`:

1. **Rational Multilinear Polynomials (`QMLPoly n`):**
   - Defines `QMLPoly n` (`List (Monomial n × ℚ)`), sorted-monomial equivalence `QMLPoly.Equiv`,
     computable equivalence checker `QMLPoly.equivBool`, ring operations (`zero`, `one`, `const`,
     `ofMono`, `var`, `ofMLPoly`, `add`, `scale`, `neg`, `sub`, `mul`, `compress`), distinct
     non-zero monomial enumeration `distinctMonos`, maximum syntactic degree `maxDeg`, Boolean
     evaluation `evalQ`, and linear functional evaluation `evalLinearQ`.

2. **Static `SoS` Proof System (`SoSProof cnf`) & Soundness:**
   - Defines `SoSSquareTerm n`, `SoSAxiomTerm n`, degree functional `sosCombDegree`, refutation
     structure `SoSProof cnf` (encoding `-1 = ∑ c_i q_i^2 + ∑ d_j r_j^2 C_j` with `c_i, d_j ≥ 0`),
     term/monomial/bit size measures (`degree`, `termCount`, `monomialSize`, `size`),
     unconditional CNF soundness (`sos_cnf_sound`, `sos_sound_unSatWord`), and Cook–Reckhow system
     `sosSystem`.

3. **Simulation of Sherali–Adams (`saToSoS` & `sa_embeds_into_sos`):**
   - Uses junta idempotence `(J.toMLPoly)^2 ≡ J.toMLPoly` to embed any degree-`d` `SAProof cnf`
     into a `SoSProof cnf` of degree at most `2 * d` with matching square/axiom term counts and
     controlled monomial expansion (`(saToSoS π).monomialSize ≤ 2 ^ π.degree * π.termCount`),
     giving polynomial overhead whenever degree is bounded (`O(1)`).

4. **Semidefinite Pseudo-Expectation Duality (`SoSPseudoExpectation D cnf`):**
   - Defines `SoSPseudoExpectation D cnf` (`norm_one`, `sq_nonneg` up to degree `D`,
     `axiom_nonneg` up to degree `D`) and proves duality (`sos_sound_via_pseudoExpectation`).
   - Proves the `ℚ`-Cauchy–Schwarz inequality (`sosPseudo_cauchy_schwarz`), idempotent zero
     annihilation (`sosPseudo_zero_idem_annihilates`), zero-loss variable conditioning
     (`SoSPseudoExpectation.condition`), and the conversion `sosPseudo_to_saPseudo` to
     `SAPseudoExpectation`.

## References

- Pablo A. Parrilo (2000), *Structured Semidefinite Programs and Semialgebraic Geometry Methods in
  Robustness and Optimization*, PhD thesis, California Institute of Technology.
- Jean B. Lasserre (2001), *Global optimization with polynomials and the problem of moments*,
  SIAM J. Optim. 11(3), 796–817.
- Dima Grigoriev (2001), *Linear lower bound on degrees of Positivstellensatz calculus proofs for
  the parity*, Theor. Comput. Sci. 259(1–2), 613–622.
- Albert Atserias and Tuomas Hakoniemi (2021), *Size-degree trade-offs for sums-of-squares and
  Positivstellensatz proofs*, SIAM J. Comput. 50(2), 708–739.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SumOfSquaresCoreAndDuality

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)
open PNP.SheraliAdamsCore

/-! ## Section 1: Monomial Helpers & Rational Multilinear Polynomials (`QMLPoly`) -/

private theorem intSum_flatMap_local {α β : Type} (xs : List α) (g : α → List β) (f : β → Int) :
    intSum (xs.flatMap g) f = intSum xs (fun x => intSum (g x) f) := by
  induction xs with
  | nil => rw [List.flatMap_nil, intSum_nil, intSum_nil]
  | cons x xs ih => rw [List.flatMap_cons, intSum_append, intSum_cons, ih]

private theorem foldl_max_ge_local {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    init ≤ xs.foldl (fun d x => max d (f x)) init ∧
    (∀ x ∈ xs, f x ≤ xs.foldl (fun d y => max d (f y)) init) := by
  induction xs generalizing init with
  | nil => exact ⟨Nat.le_refl init, fun _ h => nomatch h⟩
  | cons x rest ih =>
      simp only [List.foldl_cons]
      have hrec := ih (max init (f x))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) hrec.1, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) hrec.1
      · exact hrec.2 y hmem

/-- Insert a monomial into a duplicate-free list if absent. -/
def insertUniqueMono {n : Nat} (m : Monomial n) (acc : List (Monomial n)) : List (Monomial n) :=
  if m ∈ acc then acc else m :: acc

/-- Deduplicate a list of monomials preserving membership. -/
def uniqueMonos {n : Nat} (ms : List (Monomial n)) : List (Monomial n) :=
  ms.foldr insertUniqueMono []

/-- Every element of `insertUniqueMono m acc` is either `m` or in `acc`. -/
theorem mem_insertUniqueMono {n : Nat} (m x : Monomial n) (acc : List (Monomial n)) :
    x ∈ insertUniqueMono m acc ↔ x = m ∨ x ∈ acc := by
  unfold insertUniqueMono
  split
  · rename_i hm
    constructor
    · intro hx; exact Or.inr hx
    · intro hx
      rcases hx with rfl | hx
      · exact hm
      · exact hx
  · simp [List.mem_cons]

/-- `insertUniqueMono` preserves `Nodup`. -/
theorem nodup_insertUniqueMono {n : Nat} (m : Monomial n) {acc : List (Monomial n)} (h : acc.Nodup) :
    (insertUniqueMono m acc).Nodup := by
  unfold insertUniqueMono
  split
  · exact h
  · rename_i hm
    exact List.nodup_cons.mpr ⟨hm, h⟩

/-- `insertUniqueMono` increases length by at most `1`. -/
theorem length_insertUniqueMono_le {n : Nat} (m : Monomial n) (acc : List (Monomial n)) :
    (insertUniqueMono m acc).length ≤ acc.length + 1 := by
  unfold insertUniqueMono
  split
  · exact Nat.le_succ _
  · simp

/-- Membership in `uniqueMonos ms` is equivalent to membership in `ms`. -/
theorem mem_uniqueMonos {n : Nat} (ms : List (Monomial n)) (x : Monomial n) :
    x ∈ uniqueMonos ms ↔ x ∈ ms := by
  induction ms with
  | nil => simp [uniqueMonos]
  | cons m rest ih =>
      simp only [uniqueMonos, List.foldr_cons] at ih ⊢
      rw [mem_insertUniqueMono, ih, List.mem_cons]

/-- `uniqueMonos ms` has no duplicates. -/
theorem nodup_uniqueMonos {n : Nat} (ms : List (Monomial n)) : (uniqueMonos ms).Nodup := by
  induction ms with
  | nil => simp [uniqueMonos]
  | cons m rest ih =>
      simp only [uniqueMonos, List.foldr_cons] at ih ⊢
      exact nodup_insertUniqueMono m ih

/-- `uniqueMonos ms` has length at most `ms.length`. -/
theorem length_uniqueMonos_le {n : Nat} (ms : List (Monomial n)) :
    (uniqueMonos ms).length ≤ ms.length := by
  induction ms with
  | nil => simp [uniqueMonos]
  | cons m rest ih =>
      simp only [uniqueMonos, List.foldr_cons, List.length_cons] at ih ⊢
      exact Nat.le_trans (length_insertUniqueMono_le m (uniqueMonos rest)) (Nat.succ_le_succ ih)

/-- A rational multilinear polynomial over `n` Boolean variables represented as a list of
`(Monomial n, ℚ)` terms. -/
structure QMLPoly (n : Nat) where
  -- List of `(monomial, rational coefficient)` terms.
  terms : List (Monomial n × ℚ)
  deriving DecidableEq, Repr

/-- Coefficient of monomial `m` in `p : QMLPoly n`. -/
def QMLPoly.coeff {n : Nat} (p : QMLPoly n) (m : Monomial n) : ℚ :=
  ratSum p.terms (fun mc => if mc.1 = m then mc.2 else 0)

/-- Semantic multilinear equivalence of rational polynomials via monomial coefficients. -/
def QMLPoly.Equiv {n : Nat} (p q : QMLPoly n) : Prop :=
  ∀ m : Monomial n, p.coeff m = q.coeff m

/-- Reflexivity of `QMLPoly.Equiv`. -/
theorem QMLPoly.Equiv.refl {n : Nat} (p : QMLPoly n) : p.Equiv p := fun _ => rfl

/-- Symmetry of `QMLPoly.Equiv`. -/
theorem QMLPoly.Equiv.symm {n : Nat} {p q : QMLPoly n} (h : p.Equiv q) : q.Equiv p :=
  fun m => (h m).symm

/-- Transitivity of `QMLPoly.Equiv`. -/
theorem QMLPoly.Equiv.trans {n : Nat} {p q r : QMLPoly n} (hpq : p.Equiv q) (hqr : q.Equiv r) :
    p.Equiv r :=
  fun m => (hpq m).trans (hqr m)

/-- Computable Boolean checker for `QMLPoly.Equiv`. -/
def QMLPoly.equivBool {n : Nat} (p q : QMLPoly n) : Bool :=
  p.terms.all (fun mc => decide (p.coeff mc.1 = q.coeff mc.1)) &&
    q.terms.all (fun mc => decide (p.coeff mc.1 = q.coeff mc.1))

/-- If `m` does not appear as a first component in `p.terms`, then `p.coeff m = 0`. -/
theorem QMLPoly.coeff_eq_zero_of_not_mem {n : Nat} (p : QMLPoly n) (m : Monomial n)
    (hm : ∀ mc ∈ p.terms, mc.1 ≠ m) : p.coeff m = 0 := by
  apply ratSum_zero_of_all
  intro mc hmem
  simp [hm mc hmem]

/-- Soundness and completeness of `QMLPoly.equivBool`. -/
theorem QMLPoly.equivBool_eq_true_iff {n : Nat} (p q : QMLPoly n) :
    p.equivBool q = true ↔ p.Equiv q := by
  unfold QMLPoly.equivBool QMLPoly.Equiv
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, hq⟩ m
    by_cases hmp : ∃ mc ∈ p.terms, mc.1 = m
    · rcases hmp with ⟨mc, hmem, rfl⟩
      exact hp mc hmem
    · by_cases hmq : ∃ mc ∈ q.terms, mc.1 = m
      · rcases hmq with ⟨mc, hmem, rfl⟩
        exact hq mc hmem
      · have hp0 : p.coeff m = 0 :=
          p.coeff_eq_zero_of_not_mem m (fun mc hmem h => hmp ⟨mc, hmem, h⟩)
        have hq0 : q.coeff m = 0 :=
          q.coeff_eq_zero_of_not_mem m (fun mc hmem h => hmq ⟨mc, hmem, h⟩)
        exact hp0.trans hq0.symm
  · intro heq
    exact ⟨fun mc _ => heq mc.1, fun mc _ => heq mc.1⟩

/-- Zero polynomial `0 : QMLPoly n`. -/
def QMLPoly.zero (n : Nat) : QMLPoly n := ⟨[]⟩

/-- Constant polynomial `1 : QMLPoly n`. -/
def QMLPoly.one (n : Nat) : QMLPoly n := ⟨[(Monomial.one n, 1)]⟩

/-- Constant polynomial `c : QMLPoly n`. -/
def QMLPoly.const (n : Nat) (c : ℚ) : QMLPoly n :=
  if c = 0 then ⟨[]⟩ else ⟨[(Monomial.one n, c)]⟩

/-- Single-monomial polynomial `c * m`. -/
def QMLPoly.ofMono {n : Nat} (m : Monomial n) (c : ℚ) : QMLPoly n :=
  if c = 0 then ⟨[]⟩ else ⟨[(m, c)]⟩

/-- Variable polynomial `x_v : QMLPoly n`. -/
def QMLPoly.var {n : Nat} (v : Fin n) : QMLPoly n := ⟨[(Monomial.var v, 1)]⟩

/-- Embed an integer `MLPoly n` into `QMLPoly n`. -/
def QMLPoly.ofMLPoly {n : Nat} (p : MLPoly n) : QMLPoly n :=
  ⟨p.terms.map (fun mc => (mc.1, (mc.2 : ℚ)))⟩

/-- Polynomial addition `p + q`. -/
def QMLPoly.add {n : Nat} (p q : QMLPoly n) : QMLPoly n := ⟨p.terms ++ q.terms⟩

/-- Scalar multiplication `c * p`. -/
def QMLPoly.scale {n : Nat} (c : ℚ) (p : QMLPoly n) : QMLPoly n :=
  if c = 0 then ⟨[]⟩ else ⟨p.terms.map (fun mc => (mc.1, c * mc.2))⟩

/-- Polynomial negation `-p`. -/
def QMLPoly.neg {n : Nat} (p : QMLPoly n) : QMLPoly n := p.scale (-1)

/-- Polynomial subtraction `p - q`. -/
def QMLPoly.sub {n : Nat} (p q : QMLPoly n) : QMLPoly n := p.add q.neg

/-- Multilinear polynomial multiplication `p * q` (reducing `x_v^2 = x_v` in `Monomial.mul`). -/
def QMLPoly.mul {n : Nat} (p q : QMLPoly n) : QMLPoly n :=
  ⟨p.terms.flatMap (fun mc₁ => q.terms.map (fun mc₂ => (mc₁.1.mul mc₂.1, mc₁.2 * mc₂.2)))⟩

/-- Embed a literal `l : Lit n` as `QMLPoly n`. -/
def QMLPoly.ofLit {n : Nat} (l : Lit n) : QMLPoly n :=
  QMLPoly.ofMLPoly (litPoly l)

/-- Embed a clause polynomial `clausePoly c` as `QMLPoly n`. -/
def QMLPoly.ofClause {n : Nat} (c : Clause n) : QMLPoly n :=
  QMLPoly.ofMLPoly (clausePoly c)

/-- Collect the duplicate-free list of monomials appearing with nonzero coefficient in `p`. -/
def QMLPoly.distinctMonos {n : Nat} (p : QMLPoly n) : List (Monomial n) :=
  (uniqueMonos (p.terms.map Prod.fst)).filter (fun m => decide (p.coeff m ≠ 0))

/-- Number of distinct nonzero-coefficient monomials in `p`. -/
def QMLPoly.distinctMonoCount {n : Nat} (p : QMLPoly n) : Nat :=
  p.distinctMonos.length

/-- Compress `p` by combining duplicate monomials and dropping zero-coefficient entries. -/
def QMLPoly.compress {n : Nat} (p : QMLPoly n) : QMLPoly n :=
  ⟨p.distinctMonos.map (fun m => (m, p.coeff m))⟩

/-- Coefficient of `m` in `QMLPoly.zero n`. -/
@[simp] theorem QMLPoly.coeff_zero {n : Nat} (m : Monomial n) : (QMLPoly.zero n).coeff m = 0 := rfl

/-- Coefficient of `m` in `QMLPoly.one n`. -/
@[simp] theorem QMLPoly.coeff_one {n : Nat} (m : Monomial n) :
    (QMLPoly.one n).coeff m = if m = Monomial.one n then 1 else 0 := by
  unfold QMLPoly.coeff QMLPoly.one
  simp [ratSum, eq_comm]

/-- Coefficient of `m` in `QMLPoly.const n c`. -/
@[simp] theorem QMLPoly.coeff_const {n : Nat} (c : ℚ) (m : Monomial n) :
    (QMLPoly.const n c).coeff m = if m = Monomial.one n then c else 0 := by
  unfold QMLPoly.coeff QMLPoly.const
  split
  · rename_i hc
    subst hc
    simp [ratSum]
  · simp [ratSum, eq_comm]

/-- Coefficient of `m` in `QMLPoly.ofMono m₀ c`. -/
@[simp] theorem QMLPoly.coeff_ofMono {n : Nat} (m₀ : Monomial n) (c : ℚ) (m : Monomial n) :
    (QMLPoly.ofMono m₀ c).coeff m = if m = m₀ then c else 0 := by
  unfold QMLPoly.coeff QMLPoly.ofMono
  split
  · rename_i hc
    subst hc
    simp [ratSum]
  · simp [ratSum, eq_comm]

/-- Coefficient of `m` in `QMLPoly.add p q`. -/
@[simp] theorem QMLPoly.coeff_add {n : Nat} (p q : QMLPoly n) (m : Monomial n) :
    (p.add q).coeff m = p.coeff m + q.coeff m := by
  unfold QMLPoly.coeff QMLPoly.add
  exact ratSum_append p.terms q.terms _

/-- Coefficient of `m` in `QMLPoly.scale c p`. -/
@[simp] theorem QMLPoly.coeff_scale {n : Nat} (c : ℚ) (p : QMLPoly n) (m : Monomial n) :
    (p.scale c).coeff m = c * p.coeff m := by
  unfold QMLPoly.coeff QMLPoly.scale
  split
  · rename_i hc
    subst hc
    simp [ratSum]
  · rw [ratSum_map]
    have hstep :
        ratSum p.terms (fun x => if x.1 = m then c * x.2 else 0) =
          ratSum p.terms (fun mc => c * (if mc.1 = m then mc.2 else 0)) :=
      ratSum_congr (fun mc _ => by split <;> ring)
    rw [hstep, ratSum_mul_left]

/-- Coefficient of `m` in `QMLPoly.neg p`. -/
@[simp] theorem QMLPoly.coeff_neg {n : Nat} (p : QMLPoly n) (m : Monomial n) :
    p.neg.coeff m = -p.coeff m := by
  simp [QMLPoly.neg]

/-- Coefficient of `m` in `QMLPoly.sub p q`. -/
@[simp] theorem QMLPoly.coeff_sub {n : Nat} (p q : QMLPoly n) (m : Monomial n) :
    (p.sub q).coeff m = p.coeff m - q.coeff m := by
  simp [QMLPoly.sub, sub_eq_add_neg]

/-- Coefficient of `m` in `QMLPoly.ofMLPoly p` equals `(p.coeff m : ℚ)`. -/
@[simp] theorem QMLPoly.coeff_ofMLPoly {n : Nat} (p : MLPoly n) (m : Monomial n) :
    (QMLPoly.ofMLPoly p).coeff m = (p.coeff m : ℚ) := by
  unfold QMLPoly.coeff QMLPoly.ofMLPoly MLPoly.coeff
  induction p.terms with
  | nil => simp [ratSum, intSum_nil]
  | cons mc rest ih =>
      simp only [List.map_cons, ratSum_cons, intSum_cons] at ih ⊢
      rw [ih]
      by_cases h : mc.1 = m
      · subst h; simp
      · simp [h]

/-- Equivalence of `MLPoly` lifts to `QMLPoly.ofMLPoly`. -/
theorem QMLPoly.ofMLPoly_equiv_of_equiv {n : Nat} {p q : MLPoly n} (h : p.Equiv q) :
    (QMLPoly.ofMLPoly p).Equiv (QMLPoly.ofMLPoly q) := by
  intro m
  simp [h m]

/-- `QMLPoly.distinctMonos` has no duplicates. -/
theorem QMLPoly.nodup_distinctMonos {n : Nat} (p : QMLPoly n) : p.distinctMonos.Nodup :=
  (nodup_uniqueMonos (p.terms.map Prod.fst)).filter _

/-- Membership in `p.distinctMonos` characterizes `p.coeff m ≠ 0`. -/
theorem QMLPoly.mem_distinctMonos_iff {n : Nat} (p : QMLPoly n) (m : Monomial n) :
    m ∈ p.distinctMonos ↔ p.coeff m ≠ 0 := by
  unfold QMLPoly.distinctMonos
  simp only [List.mem_filter, mem_uniqueMonos, List.mem_map, Prod.exists, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hnz⟩; exact hnz
  · intro hnz
    refine ⟨?_, hnz⟩
    by_contra hnone
    have h0 : p.coeff m = 0 :=
      p.coeff_eq_zero_of_not_mem m (fun mc hmem heq => hnone ⟨mc.1, mc.2, hmem, heq⟩)
    exact hnz h0

/-- Number of distinct nonzero monomials is bounded by `p.terms.length`. -/
theorem QMLPoly.distinctMonoCount_le_length {n : Nat} (p : QMLPoly n) :
    p.distinctMonoCount ≤ p.terms.length := by
  unfold QMLPoly.distinctMonoCount QMLPoly.distinctMonos
  have h1 :
      ((uniqueMonos (p.terms.map Prod.fst)).filter (fun m => decide (p.coeff m ≠ 0))).length ≤
        (uniqueMonos (p.terms.map Prod.fst)).length :=
    List.length_filter_le _ _
  have h2 : (uniqueMonos (p.terms.map Prod.fst)).length ≤ (p.terms.map Prod.fst).length :=
    length_uniqueMonos_le _
  simpa using Nat.le_trans h1 h2

/-- Compression preserves all coefficients (`p.compress.Equiv p`). -/
theorem QMLPoly.compress_equiv {n : Nat} (p : QMLPoly n) : p.compress.Equiv p := by
  intro m
  unfold QMLPoly.coeff QMLPoly.compress
  rw [ratSum_map]
  by_cases hmem : m ∈ p.distinctMonos
  · have hsin := ratSum_single_nodup p.nodup_distinctMonos hmem
      (f := fun x => if x = m then p.coeff x else 0)
      (fun x _ hx => by simp [hx])
    simpa [QMLPoly.coeff] using hsin
  · have h0 : p.coeff m = 0 := by
      by_contra hnz
      exact hmem ((p.mem_distinctMonos_iff m).mpr hnz)
    rw [ratSum_zero_of_all]
    · exact h0.symm
    · intro x hx
      split
      · rename_i hxm; subst hxm; exact (hmem hx).elim
      · rfl

/-- `ratSum` over `flatMap` unfolds as a nested `ratSum`. -/
theorem ratSum_flatMap {α β : Type} (xs : List α) (f : α → List β) (g : β → ℚ) :
    ratSum (xs.flatMap f) g = ratSum xs (fun x => ratSum (f x) g) := by
  induction xs with
  | nil => simp [ratSum]
  | cons x rest ih =>
      simp only [List.flatMap_cons, ratSum_append, ratSum_cons, ih]

/-- Coefficient formula for `p.mul q`. -/
theorem QMLPoly.coeff_mul {n : Nat} (p q : QMLPoly n) (m : Monomial n) :
    (p.mul q).coeff m =
      ratSum p.terms (fun mc₁ =>
        ratSum q.terms (fun mc₂ => if mc₁.1.mul mc₂.1 = m then mc₁.2 * mc₂.2 else 0)) := by
  unfold QMLPoly.coeff QMLPoly.mul
  rw [ratSum_flatMap]
  apply ratSum_congr
  intro mc₁ _
  rw [ratSum_map]

/-- Helper identity expressing `ratSum p.terms (fun mc => mc.2 * f mc.1)` via `p.coeff` over a
covering duplicate-free support `S`. -/
theorem QMLPoly.ratSum_terms_eq_on_support {n : Nat} (p : QMLPoly n) (S : List (Monomial n))
    (hnd : S.Nodup) (hsub : ∀ mc ∈ p.terms, mc.1 ∈ S) (f : Monomial n → ℚ) :
    ratSum p.terms (fun mc => mc.2 * f mc.1) = ratSum S (fun m => p.coeff m * f m) := by
  calc
    ratSum p.terms (fun mc => mc.2 * f mc.1)
        = ratSum p.terms (fun mc => ratSum S (fun m => if mc.1 = m then mc.2 * f m else 0)) := by
          apply ratSum_congr
          intro mc hmem
          have hmemS : mc.1 ∈ S := hsub mc hmem
          symm
          have hsin := ratSum_single_nodup hnd hmemS
            (f := fun m => if mc.1 = m then mc.2 * f m else 0)
            (fun x _ hx => by simp [Ne.symm hx])
          simpa using hsin
    _ = ratSum S (fun m => ratSum p.terms (fun mc => if mc.1 = m then mc.2 * f m else 0)) :=
          ratSum_comm p.terms S _
    _ = ratSum S (fun m => p.coeff m * f m) := by
          apply ratSum_congr
          intro m _
          unfold QMLPoly.coeff
          have hstep :
              ratSum p.terms (fun mc => if mc.1 = m then mc.2 * f m else 0) =
                ratSum p.terms (fun mc => (if mc.1 = m then mc.2 else 0) * f m) :=
            ratSum_congr (fun mc _ => by split <;> simp)
          rw [hstep, ratSum_mul_right]

/-- Double-sum coefficient formula for `p.mul q` over covering supports `Sp`, `Sq`. -/
theorem QMLPoly.coeff_mul_on_supports {n : Nat} (p q : QMLPoly n) (Sp Sq : List (Monomial n))
    (hpnd : Sp.Nodup) (hqnd : Sq.Nodup)
    (hpsub : ∀ mc ∈ p.terms, mc.1 ∈ Sp) (hqsub : ∀ mc ∈ q.terms, mc.1 ∈ Sq) (m : Monomial n) :
    (p.mul q).coeff m =
      ratSum Sp (fun m₁ =>
        ratSum Sq (fun m₂ => if m₁.mul m₂ = m then p.coeff m₁ * q.coeff m₂ else 0)) := by
  rw [QMLPoly.coeff_mul]
  have hinner :
      ratSum p.terms (fun mc₁ =>
        ratSum q.terms (fun mc₂ => if mc₁.1.mul mc₂.1 = m then mc₁.2 * mc₂.2 else 0)) =
      ratSum p.terms (fun mc₁ =>
        mc₁.2 * ratSum Sq (fun m₂ => if mc₁.1.mul m₂ = m then q.coeff m₂ else 0)) := by
    apply ratSum_congr
    intro mc₁ _
    have hq := QMLPoly.ratSum_terms_eq_on_support q Sq hqnd hqsub
      (fun m₂ => if mc₁.1.mul m₂ = m then 1 else 0)
    have hq1 :
        ratSum q.terms (fun mc₂ => if mc₁.1.mul mc₂.1 = m then mc₁.2 * mc₂.2 else 0) =
          mc₁.2 * ratSum q.terms (fun mc₂ => mc₂.2 * (if mc₁.1.mul mc₂.1 = m then 1 else 0)) := by
      have hstep :
          ratSum q.terms (fun mc₂ => if mc₁.1.mul mc₂.1 = m then mc₁.2 * mc₂.2 else 0) =
            ratSum q.terms (fun mc₂ => mc₁.2 * (mc₂.2 * (if mc₁.1.mul mc₂.1 = m then 1 else 0))) :=
        ratSum_congr (fun mc₂ _ => by split <;> ring)
      rw [hstep, ratSum_mul_left]
    rw [hq1, hq]
    congr 1
    apply ratSum_congr
    intro m₂ _
    split <;> simp
  rw [hinner]
  have houter := QMLPoly.ratSum_terms_eq_on_support p Sp hpnd hpsub
    (fun m₁ => ratSum Sq (fun m₂ => if m₁.mul m₂ = m then q.coeff m₂ else 0))
  rw [houter]
  apply ratSum_congr
  intro m₁ _
  have hstep :
      ratSum Sq (fun m₂ => if m₁.mul m₂ = m then p.coeff m₁ * q.coeff m₂ else 0) =
        ratSum Sq (fun m₂ => p.coeff m₁ * (if m₁.mul m₂ = m then q.coeff m₂ else 0)) :=
    ratSum_congr (fun m₂ _ => by split <;> simp)
  rw [hstep, ratSum_mul_left]

/-- Equivalence congruence for `QMLPoly.add`. -/
theorem QMLPoly.equiv_add {n : Nat} {p₁ p₂ q₁ q₂ : QMLPoly n}
    (hp : p₁.Equiv p₂) (hq : q₁.Equiv q₂) : (p₁.add q₁).Equiv (p₂.add q₂) := by
  intro m
  simp [hp m, hq m]

/-- Equivalence congruence for `QMLPoly.scale`. -/
theorem QMLPoly.equiv_scale {n : Nat} (c : ℚ) {p₁ p₂ : QMLPoly n}
    (hp : p₁.Equiv p₂) : (p₁.scale c).Equiv (p₂.scale c) := by
  intro m
  simp [hp m]

/-- Equivalence congruence for `QMLPoly.sub`. -/
theorem QMLPoly.equiv_sub {n : Nat} {p₁ p₂ q₁ q₂ : QMLPoly n}
    (hp : p₁.Equiv p₂) (hq : q₁.Equiv q₂) : (p₁.sub q₁).Equiv (p₂.sub q₂) := by
  intro m
  simp [hp m, hq m]

/-- Equivalence congruence for `QMLPoly.mul`. -/
theorem QMLPoly.equiv_mul {n : Nat} {p₁ p₂ q₁ q₂ : QMLPoly n}
    (hp : p₁.Equiv p₂) (hq : q₁.Equiv q₂) : (p₁.mul q₁).Equiv (p₂.mul q₂) := by
  intro m
  let Sp := uniqueMonos (p₁.terms.map Prod.fst ++ p₂.terms.map Prod.fst)
  let Sq := uniqueMonos (q₁.terms.map Prod.fst ++ q₂.terms.map Prod.fst)
  have hp1sub : ∀ mc ∈ p₁.terms, mc.1 ∈ Sp := fun mc h =>
    (mem_uniqueMonos _ _).mpr (List.mem_append_left _ (List.mem_map_of_mem h))
  have hp2sub : ∀ mc ∈ p₂.terms, mc.1 ∈ Sp := fun mc h =>
    (mem_uniqueMonos _ _).mpr (List.mem_append_right _ (List.mem_map_of_mem h))
  have hq1sub : ∀ mc ∈ q₁.terms, mc.1 ∈ Sq := fun mc h =>
    (mem_uniqueMonos _ _).mpr (List.mem_append_left _ (List.mem_map_of_mem h))
  have hq2sub : ∀ mc ∈ q₂.terms, mc.1 ∈ Sq := fun mc h =>
    (mem_uniqueMonos _ _).mpr (List.mem_append_right _ (List.mem_map_of_mem h))
  rw [QMLPoly.coeff_mul_on_supports p₁ q₁ Sp Sq (nodup_uniqueMonos _) (nodup_uniqueMonos _) hp1sub hq1sub m]
  rw [QMLPoly.coeff_mul_on_supports p₂ q₂ Sp Sq (nodup_uniqueMonos _) (nodup_uniqueMonos _) hp2sub hq2sub m]
  apply ratSum_congr
  intro m₁ _
  apply ratSum_congr
  intro m₂ _
  simp [hp m₁, hq m₂]

/-- Left multiplicative identity `(QMLPoly.one n).mul p ≡ p`. -/
theorem QMLPoly.one_mul_equiv {n : Nat} (p : QMLPoly n) : ((QMLPoly.one n).mul p).Equiv p := by
  intro m
  rw [QMLPoly.coeff_mul]
  simp only [QMLPoly.one, ratSum_cons, ratSum_nil, add_zero]
  unfold QMLPoly.coeff
  apply ratSum_congr
  intro mc₂ _
  simp [Monomial.one_mul]

/-- Right multiplicative identity `p.mul (QMLPoly.one n) ≡ p`. -/
theorem QMLPoly.mul_one_equiv {n : Nat} (p : QMLPoly n) : (p.mul (QMLPoly.one n)).Equiv p := by
  intro m
  rw [QMLPoly.coeff_mul]
  unfold QMLPoly.coeff
  apply ratSum_congr
  intro mc₁ _
  simp [QMLPoly.one, ratSum_cons, ratSum_nil, Monomial.mul_one]

/-- Addition commutativity `p.add q ≡ q.add p`. -/
theorem QMLPoly.add_comm_equiv {n : Nat} (p q : QMLPoly n) : (p.add q).Equiv (q.add p) := by
  intro m; simp [add_comm]

/-- Addition associativity `(p.add q).add r ≡ p.add (q.add r)`. -/
theorem QMLPoly.add_assoc_equiv {n : Nat} (p q r : QMLPoly n) :
    ((p.add q).add r).Equiv (p.add (q.add r)) := by
  intro m; simp [add_assoc]

/-- Multiplication commutativity `p.mul q ≡ q.mul p`. -/
theorem QMLPoly.mul_comm_equiv {n : Nat} (p q : QMLPoly n) : (p.mul q).Equiv (q.mul p) := by
  intro m
  rw [QMLPoly.coeff_mul, QMLPoly.coeff_mul, ratSum_comm]
  apply ratSum_congr; intro mc₂ _
  apply ratSum_congr; intro mc₁ _
  rw [Monomial.mul_comm mc₁.1 mc₂.1, mul_comm mc₁.2 mc₂.2]

/-- Multiplication associativity `(p.mul q).mul r ≡ p.mul (q.mul r)`. -/
theorem QMLPoly.mul_assoc_equiv {n : Nat} (p q r : QMLPoly n) :
    ((p.mul q).mul r).Equiv (p.mul (q.mul r)) := by
  intro m
  rw [QMLPoly.coeff_mul, QMLPoly.coeff_mul]
  unfold QMLPoly.mul
  rw [ratSum_flatMap]
  apply ratSum_congr
  intro mc₁ _
  rw [ratSum_map, ratSum_flatMap]
  apply ratSum_congr
  intro mc₂ _
  rw [ratSum_map]
  apply ratSum_congr
  intro mc₃ _
  dsimp only
  rw [Monomial.mul_assoc, mul_assoc]

/-- Left distributivity `p.mul (q.add r) ≡ (p.mul q).add (p.mul r)`. -/
theorem QMLPoly.mul_add_equiv {n : Nat} (p q r : QMLPoly n) :
    (p.mul (q.add r)).Equiv ((p.mul q).add (p.mul r)) := by
  intro m
  rw [QMLPoly.coeff_add, QMLPoly.coeff_mul, QMLPoly.coeff_mul, QMLPoly.coeff_mul]
  have h1 :
      ratSum p.terms (fun mc₁ =>
        ratSum (q.add r).terms (fun mc₂ => if mc₁.1.mul mc₂.1 = m then mc₁.2 * mc₂.2 else 0)) =
      ratSum p.terms (fun mc₁ =>
        ratSum q.terms (fun mc₂ => if mc₁.1.mul mc₂.1 = m then mc₁.2 * mc₂.2 else 0) +
        ratSum r.terms (fun mc₂ => if mc₁.1.mul mc₂.1 = m then mc₁.2 * mc₂.2 else 0)) := by
    apply ratSum_congr
    intro mc₁ _
    exact ratSum_append q.terms r.terms _
  rw [h1, ratSum_add]

/-- Right distributivity `(p.add q).mul r ≡ (p.mul r).add (q.mul r)`. -/
theorem QMLPoly.add_mul_equiv {n : Nat} (p q r : QMLPoly n) :
    ((p.add q).mul r).Equiv ((p.mul r).add (q.mul r)) := by
  intro m
  rw [QMLPoly.coeff_add, QMLPoly.coeff_mul, QMLPoly.coeff_mul, QMLPoly.coeff_mul]
  exact ratSum_append p.terms q.terms _

/-- Scalar-multiplication compatibility `(p.scale c).mul q ≡ (p.mul q).scale c`. -/
theorem QMLPoly.scale_mul_equiv {n : Nat} (c : ℚ) (p q : QMLPoly n) :
    ((p.scale c).mul q).Equiv ((p.mul q).scale c) := by
  intro m
  by_cases hc : c = 0
  · subst hc
    simp only [QMLPoly.scale, ↓reduceIte, QMLPoly.coeff_mul, ratSum_nil, QMLPoly.coeff, zero_mul]
    rfl
  · simp only [QMLPoly.coeff_scale, QMLPoly.coeff_mul]
    unfold QMLPoly.scale
    simp only [hc, ↓reduceIte]
    rw [ratSum_map]
    have hstep :
        ratSum p.terms (fun x =>
          ratSum q.terms (fun mc₂ => if x.1.mul mc₂.1 = m then (c * x.2) * mc₂.2 else 0)) =
          ratSum p.terms (fun mc₁ => c * ratSum q.terms (fun mc₂ =>
            if mc₁.1.mul mc₂.1 = m then mc₁.2 * mc₂.2 else 0)) := by
      apply ratSum_congr
      intro mc₁ _
      have hinner :
          ratSum q.terms (fun mc₂ => if mc₁.1.mul mc₂.1 = m then (c * mc₁.2) * mc₂.2 else 0) =
            ratSum q.terms (fun mc₂ => c * (if mc₁.1.mul mc₂.1 = m then mc₁.2 * mc₂.2 else 0)) :=
        ratSum_congr (fun mc₂ _ => by split <;> ring)
      rw [hinner, ratSum_mul_left]
    rw [hstep, ratSum_mul_left]

/-- Scalar multiplication by `c` commutes past right factor `q`. -/
theorem QMLPoly.mul_scale_equiv {n : Nat} (c : ℚ) (p q : QMLPoly n) :
    (p.mul (q.scale c)).Equiv ((p.mul q).scale c) :=
  (QMLPoly.mul_comm_equiv p (q.scale c)).trans
    ((QMLPoly.scale_mul_equiv c q p).trans (QMLPoly.equiv_scale c (QMLPoly.mul_comm_equiv q p)))

/-- Scalar distributivity `(p.add q).scale c ≡ (p.scale c).add (q.scale c)`. -/
theorem QMLPoly.scale_add_equiv {n : Nat} (c : ℚ) (p q : QMLPoly n) :
    ((p.add q).scale c).Equiv ((p.scale c).add (q.scale c)) := by
  intro m; simp [mul_add]

/-- Nested scalar multiplication `(p.scale b).scale a ≡ p.scale (a * b)`. -/
theorem QMLPoly.scale_scale_equiv {n : Nat} (a b : ℚ) (p : QMLPoly n) :
    ((p.scale b).scale a).Equiv (p.scale (a * b)) := by
  intro m; simp [mul_assoc]

/-- Lifting `MLPoly.add` into `QMLPoly` preserves equivalence. -/
theorem QMLPoly.ofMLPoly_add_equiv {n : Nat} (p q : MLPoly n) :
    (QMLPoly.ofMLPoly (p.add q)).Equiv ((QMLPoly.ofMLPoly p).add (QMLPoly.ofMLPoly q)) := by
  intro m; simp

/-- Lifting `MLPoly.scale` into `QMLPoly` preserves equivalence. -/
theorem QMLPoly.ofMLPoly_scale_equiv {n : Nat} (c : Int) (p : MLPoly n) :
    (QMLPoly.ofMLPoly (p.scale c)).Equiv ((QMLPoly.ofMLPoly p).scale (c : ℚ)) := by
  intro m; simp [MLPoly.coeff_scale]

/-- Lifting `MLPoly.mul` into `QMLPoly` preserves equivalence. -/
theorem QMLPoly.ofMLPoly_mul_equiv {n : Nat} (p q : MLPoly n) :
    (QMLPoly.ofMLPoly (p.mul q)).Equiv ((QMLPoly.ofMLPoly p).mul (QMLPoly.ofMLPoly q)) := by
  intro m
  rw [QMLPoly.coeff_ofMLPoly, QMLPoly.coeff_mul]
  change (intSum (p.terms.flatMap (fun mc₁ => q.terms.map (fun mc₂ =>
      (mc₁.1.mul mc₂.1, mc₁.2 * mc₂.2)))) (fun mc => if mc.1 = m then mc.2 else 0) : ℚ) = _
  rw [intSum_flatMap_local]
  unfold QMLPoly.ofMLPoly
  rw [← ratSum_intCast, ratSum_map]
  apply ratSum_congr
  intro mc₁ _
  rw [intSum_map, ← ratSum_intCast, ratSum_map]
  apply ratSum_congr
  intro mc₂ _
  split <;> simp [*]

/-- Lifting `MLPoly.one n` matches `QMLPoly.one n`. -/
theorem QMLPoly.ofMLPoly_one_equiv {n : Nat} :
    (QMLPoly.ofMLPoly (MLPoly.one n)).Equiv (QMLPoly.one n) := by
  intro m
  simp only [QMLPoly.coeff_ofMLPoly, MLPoly.coeff_one, QMLPoly.coeff_one]
  by_cases h : m = Monomial.one n
  · subst h; simp
  · have h' : Monomial.one n ≠ m := fun e => h e.symm
    simp [h, h']

/-- Lifting `MLPoly.const n c` matches `QMLPoly.const n c`. -/
theorem QMLPoly.ofMLPoly_const_equiv {n : Nat} (c : Int) :
    (QMLPoly.ofMLPoly (MLPoly.const n c)).Equiv (QMLPoly.const n (c : ℚ)) := by
  intro m
  simp only [QMLPoly.coeff_ofMLPoly, MLPoly.coeff_const, QMLPoly.coeff_const]
  by_cases h : m = Monomial.one n
  · subst h; simp
  · have h' : Monomial.one n ≠ m := fun e => h e.symm
    simp [h, h']

/-- `QMLPoly.ofLit l` is idempotent under multiplication. -/
theorem QMLPoly.ofLit_mul_self_equiv {n : Nat} (l : Lit n) :
    ((QMLPoly.ofLit l).mul (QMLPoly.ofLit l)).Equiv (QMLPoly.ofLit l) := by
  unfold QMLPoly.ofLit
  exact (QMLPoly.ofMLPoly_mul_equiv (litPoly l) (litPoly l)).symm.trans
    (QMLPoly.ofMLPoly_equiv_of_equiv (litPoly_mul_self_equiv l))

/-- Maximum syntactic degree among nonzero-coefficient terms in `p : QMLPoly n`. -/
def QMLPoly.maxDeg {n : Nat} (p : QMLPoly n) : Nat :=
  p.terms.foldl (fun d mc => if mc.2 = 0 then d else max d mc.1.deg) 0

private theorem qml_maxDeg_foldl_bound {n : Nat} (ts : List (Monomial n × ℚ)) (init : Nat) :
    init ≤ ts.foldl (fun d mc => if mc.2 = 0 then d else max d mc.1.deg) init ∧
    (∀ mc ∈ ts, mc.2 ≠ 0 →
      mc.1.deg ≤ ts.foldl (fun d mc => if mc.2 = 0 then d else max d mc.1.deg) init) := by
  induction ts generalizing init with
  | nil => exact ⟨Nat.le_refl init, fun _ h => nomatch h⟩
  | cons mc rest ih =>
      dsimp only [List.foldl_cons]
      split_ifs with hc
      · have hrec := ih init
        refine ⟨hrec.1, ?_⟩
        intro x hx hnz
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact absurd hc hnz
        · exact hrec.2 x hrest hnz
      · have hrec := ih (max init mc.1.deg)
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) hrec.1, ?_⟩
        intro x hx hnz
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact Nat.le_trans (Nat.le_max_right _ _) hrec.1
        · exact hrec.2 x hrest hnz

private theorem qml_maxDeg_foldl_le {n : Nat} (ts : List (Monomial n × ℚ)) (init B : Nat)
    (hinit : init ≤ B) (hall : ∀ mc ∈ ts, mc.2 ≠ 0 → mc.1.deg ≤ B) :
    ts.foldl (fun d mc => if mc.2 = 0 then d else max d mc.1.deg) init ≤ B := by
  induction ts generalizing init with
  | nil => exact hinit
  | cons mc rest ih =>
      dsimp only [List.foldl_cons]
      split_ifs with hc
      · exact ih init hinit (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      · exact ih (max init mc.1.deg)
          (Nat.max_le.mpr ⟨hinit, hall mc (List.mem_cons_self ..) hc⟩)
          (fun x hx => hall x (List.mem_cons_of_mem _ hx))

/-- Every nonzero term appearing in `p.terms` has degree at most `p.maxDeg`. -/
theorem QMLPoly.deg_le_maxDeg_of_mem {n : Nat} {p : QMLPoly n} {mc : Monomial n × ℚ}
    (hmem : mc ∈ p.terms) (hnz : mc.2 ≠ 0) : mc.1.deg ≤ p.maxDeg :=
  (qml_maxDeg_foldl_bound p.terms 0).2 mc hmem hnz

/-- `p.maxDeg ≤ B` iff every nonzero term in `p.terms` has degree at most `B`. -/
theorem QMLPoly.maxDeg_le_iff {n : Nat} (p : QMLPoly n) (B : Nat) :
    p.maxDeg ≤ B ↔ ∀ mc ∈ p.terms, mc.2 ≠ 0 → mc.1.deg ≤ B :=
  ⟨fun h _ hmem hnz => Nat.le_trans (QMLPoly.deg_le_maxDeg_of_mem hmem hnz) h,
   fun hall => qml_maxDeg_foldl_le p.terms 0 B (Nat.zero_le B) hall⟩

/-- Every monomial with nonzero coefficient in `p` has degree at most `p.maxDeg`. -/
theorem QMLPoly.deg_le_maxDeg_of_coeff_ne_zero {n : Nat} {p : QMLPoly n} {m : Monomial n}
    (h : p.coeff m ≠ 0) : m.deg ≤ p.maxDeg := by
  by_contra hgt
  apply h
  apply ratSum_zero_of_all
  intro mc hmem
  by_cases h1 : mc.1 = m
  · subst h1
    by_cases h2 : mc.2 = 0
    · simp [h2]
    · exact absurd (QMLPoly.deg_le_maxDeg_of_mem hmem h2) hgt
  · simp [h1]

/-- Syntactic degree of `QMLPoly.one n` is `0`. -/
@[simp] theorem QMLPoly.maxDeg_one {n : Nat} : (QMLPoly.one n).maxDeg = 0 := by
  simp [QMLPoly.maxDeg, QMLPoly.one, Monomial.deg, Monomial.one]

/-- Syntactic degree of `QMLPoly.const n c` is `0`. -/
@[simp] theorem QMLPoly.maxDeg_const {n : Nat} (c : ℚ) : (QMLPoly.const n c).maxDeg = 0 := by
  unfold QMLPoly.maxDeg QMLPoly.const
  split <;> simp [Monomial.deg, Monomial.one]

/-- Syntactic degree of `QMLPoly.ofMono m c` is at most `m.deg`. -/
theorem QMLPoly.maxDeg_ofMono_le {n : Nat} (m : Monomial n) (c : ℚ) :
    (QMLPoly.ofMono m c).maxDeg ≤ m.deg := by
  rw [QMLPoly.maxDeg_le_iff]
  unfold QMLPoly.ofMono
  split
  · intro _ h; simp at h
  · intro mc h _; simp at h; subst h; exact Nat.le_refl _

/-- Syntactic degree bound for `p.add q`. -/
theorem QMLPoly.maxDeg_add_le {n : Nat} (p q : QMLPoly n) :
    (p.add q).maxDeg ≤ max p.maxDeg q.maxDeg := by
  rw [QMLPoly.maxDeg_le_iff]
  intro mc hmem hnz
  rcases List.mem_append.mp hmem with hm | hm
  · exact Nat.le_trans (QMLPoly.deg_le_maxDeg_of_mem hm hnz) (Nat.le_max_left _ _)
  · exact Nat.le_trans (QMLPoly.deg_le_maxDeg_of_mem hm hnz) (Nat.le_max_right _ _)

/-- Syntactic degree bound for `p.scale c`. -/
theorem QMLPoly.maxDeg_scale_le {n : Nat} (c : ℚ) (p : QMLPoly n) :
    (p.scale c).maxDeg ≤ p.maxDeg := by
  rw [QMLPoly.maxDeg_le_iff]
  unfold QMLPoly.scale
  split
  · intro _ h; simp at h
  · intro mc hmem hnz
    rcases List.mem_map.mp hmem with ⟨⟨m₀, c₀⟩, hmem₀, hmc⟩
    cases hmc
    have hnz₀ : c₀ ≠ 0 := right_ne_zero_of_mul hnz
    simpa using QMLPoly.deg_le_maxDeg_of_mem hmem₀ hnz₀

/-- Syntactic degree bound for `p.mul q`. -/
theorem QMLPoly.maxDeg_mul_le {n : Nat} (p q : QMLPoly n) :
    (p.mul q).maxDeg ≤ p.maxDeg + q.maxDeg := by
  rw [QMLPoly.maxDeg_le_iff]
  intro mc hmem hnz
  rcases List.mem_flatMap.mp hmem with ⟨mc₁, h₁, hmem₂⟩
  rcases List.mem_map.mp hmem₂ with ⟨mc₂, h₂, rfl⟩
  have hnz₁ : mc₁.2 ≠ 0 := left_ne_zero_of_mul hnz
  have hnz₂ : mc₂.2 ≠ 0 := right_ne_zero_of_mul hnz
  exact Nat.le_trans (Monomial.deg_mul_le mc₁.1 mc₂.1)
    (Nat.add_le_add (QMLPoly.deg_le_maxDeg_of_mem h₁ hnz₁) (QMLPoly.deg_le_maxDeg_of_mem h₂ hnz₂))

/-- Syntactic degree bound for `QMLPoly.ofMLPoly p`. -/
theorem QMLPoly.maxDeg_ofMLPoly_le {n : Nat} (p : MLPoly n) :
    (QMLPoly.ofMLPoly p).maxDeg ≤ p.maxDeg := by
  rw [QMLPoly.maxDeg_le_iff]
  intro mc hmem hnz
  rcases List.mem_map.mp hmem with ⟨mc₀, h₀, rfl⟩
  have hnz₀ : mc₀.2 ≠ 0 := by
    intro hzero
    apply hnz
    simp [hzero]
  exact MLPoly.deg_le_maxDeg_of_mem h₀ hnz₀

/-- Syntactic degree bound for `QMLPoly.ofLit l`. -/
theorem QMLPoly.maxDeg_ofLit_le {n : Nat} (l : Lit n) :
    (QMLPoly.ofLit l).maxDeg ≤ 1 :=
  Nat.le_trans (QMLPoly.maxDeg_ofMLPoly_le _) (litPoly_maxDeg_le l)

/-- Syntactic degree bound for `QMLPoly.ofClause c`. -/
theorem QMLPoly.maxDeg_ofClause_le {n : Nat} (c : Clause n) :
    (QMLPoly.ofClause c).maxDeg ≤ clauseAxDeg c :=
  Nat.le_trans (QMLPoly.maxDeg_ofMLPoly_le _) (clausePoly_maxDeg_le c)

/-- Compression cannot increase `maxDeg`. -/
theorem QMLPoly.maxDeg_compress_le {n : Nat} (p : QMLPoly n) : p.compress.maxDeg ≤ p.maxDeg := by
  rw [QMLPoly.maxDeg_le_iff]
  intro mc hmem hnz
  rcases List.mem_map.mp hmem with ⟨m, hm, rfl⟩
  exact QMLPoly.deg_le_maxDeg_of_coeff_ne_zero hnz

/-- Evaluate a monomial `m : Monomial n` as a rational `0` or `1` on assignment `a`. -/
def monoEvalQ {n : Nat} (m : Monomial n) (a : Assignment n) : ℚ :=
  if m.eval a then 1 else 0

/-- `monoEvalQ` is multiplicative under `Monomial.mul`. -/
theorem monoEvalQ_mul {n : Nat} (m₁ m₂ : Monomial n) (a : Assignment n) :
    monoEvalQ (m₁.mul m₂) a = monoEvalQ m₁ a * monoEvalQ m₂ a := by
  unfold monoEvalQ
  rw [Monomial.eval_mul]
  cases m₁.eval a <;> cases m₂.eval a <;> simp

/-- `monoEvalQ` of `Monomial.one n` is `1`. -/
@[simp] theorem monoEvalQ_one {n : Nat} (a : Assignment n) :
    monoEvalQ (Monomial.one n) a = 1 := by
  simp [monoEvalQ, Monomial.eval, Monomial.one]

/-- Evaluate `p : QMLPoly n` on Boolean assignment `a : Assignment n`. -/
def QMLPoly.evalQ {n : Nat} (p : QMLPoly n) (a : Assignment n) : ℚ :=
  ratSum p.terms (fun mc => mc.2 * monoEvalQ mc.1 a)

/-- Evaluate linear functional `μ : Monomial n → ℚ` on `p : QMLPoly n`. -/
def evalLinearQ {n : Nat} (μ : Monomial n → ℚ) (p : QMLPoly n) : ℚ :=
  ratSum p.terms (fun mc => mc.2 * μ mc.1)

/-- `evalQ` is `evalLinearQ` at `monoEvalQ · a`. -/
theorem QMLPoly.evalQ_eq_evalLinearQ {n : Nat} (p : QMLPoly n) (a : Assignment n) :
    p.evalQ a = evalLinearQ (fun m => monoEvalQ m a) p := rfl

/-- Equivalent `QMLPoly`s have identical evaluations under any linear functional `μ`. -/
theorem evalLinearQ_eq_of_equiv {n : Nat} (μ : Monomial n → ℚ) {p q : QMLPoly n} (h : p.Equiv q) :
    evalLinearQ μ p = evalLinearQ μ q := by
  let S := uniqueMonos (p.terms.map Prod.fst ++ q.terms.map Prod.fst)
  have hpsub : ∀ mc ∈ p.terms, mc.1 ∈ S := fun mc hmem =>
    (mem_uniqueMonos _ _).mpr (List.mem_append_left _ (List.mem_map_of_mem hmem))
  have hqsub : ∀ mc ∈ q.terms, mc.1 ∈ S := fun mc hmem =>
    (mem_uniqueMonos _ _).mpr (List.mem_append_right _ (List.mem_map_of_mem hmem))
  unfold evalLinearQ
  rw [QMLPoly.ratSum_terms_eq_on_support p S (nodup_uniqueMonos _) hpsub]
  rw [QMLPoly.ratSum_terms_eq_on_support q S (nodup_uniqueMonos _) hqsub]
  apply ratSum_congr
  intro m _
  rw [h m]

/-- Equivalent `QMLPoly`s evaluate identically on every assignment `a`. -/
theorem QMLPoly.evalQ_eq_of_equiv {n : Nat} {p q : QMLPoly n} (h : p.Equiv q) (a : Assignment n) :
    p.evalQ a = q.evalQ a :=
  evalLinearQ_eq_of_equiv (fun m => monoEvalQ m a) h

/-- Linearity of `evalLinearQ` on `QMLPoly.zero`. -/
@[simp] theorem evalLinearQ_zero {n : Nat} (μ : Monomial n → ℚ) :
    evalLinearQ μ (QMLPoly.zero n) = 0 := rfl

/-- Evaluation of `evalLinearQ` on `QMLPoly.one`. -/
@[simp] theorem evalLinearQ_one {n : Nat} (μ : Monomial n → ℚ) :
    evalLinearQ μ (QMLPoly.one n) = μ (Monomial.one n) := by
  simp [evalLinearQ, QMLPoly.one, ratSum]

/-- Evaluation of `evalLinearQ` on `QMLPoly.const`. -/
@[simp] theorem evalLinearQ_const {n : Nat} (μ : Monomial n → ℚ) (c : ℚ) :
    evalLinearQ μ (QMLPoly.const n c) = c * μ (Monomial.one n) := by
  unfold evalLinearQ QMLPoly.const
  split
  · rename_i hc; subst hc; simp [ratSum]
  · simp [ratSum]

/-- Evaluation of `evalLinearQ` on `QMLPoly.ofMono`. -/
@[simp] theorem evalLinearQ_ofMono {n : Nat} (μ : Monomial n → ℚ) (m : Monomial n) (c : ℚ) :
    evalLinearQ μ (QMLPoly.ofMono m c) = c * μ m := by
  unfold evalLinearQ QMLPoly.ofMono
  split
  · rename_i hc; subst hc; simp [ratSum]
  · simp [ratSum]

/-- Additivity of `evalLinearQ`. -/
@[simp] theorem evalLinearQ_add {n : Nat} (μ : Monomial n → ℚ) (p q : QMLPoly n) :
    evalLinearQ μ (p.add q) = evalLinearQ μ p + evalLinearQ μ q := by
  unfold evalLinearQ QMLPoly.add
  exact ratSum_append p.terms q.terms _

/-- Homogeneity of `evalLinearQ`. -/
@[simp] theorem evalLinearQ_scale {n : Nat} (μ : Monomial n → ℚ) (c : ℚ) (p : QMLPoly n) :
    evalLinearQ μ (p.scale c) = c * evalLinearQ μ p := by
  unfold evalLinearQ QMLPoly.scale
  split
  · rename_i hc; subst hc; simp [ratSum]
  · rw [ratSum_map]
    have hstep :
        ratSum p.terms (fun x => (c * x.2) * μ x.1) =
          ratSum p.terms (fun mc => c * (mc.2 * μ mc.1)) :=
      ratSum_congr (fun mc _ => by ring)
    rw [hstep, ratSum_mul_left]

/-- Negation under `evalLinearQ`. -/
@[simp] theorem evalLinearQ_neg {n : Nat} (μ : Monomial n → ℚ) (p : QMLPoly n) :
    evalLinearQ μ p.neg = -evalLinearQ μ p := by
  simp [QMLPoly.neg]

/-- Subtraction under `evalLinearQ`. -/
@[simp] theorem evalLinearQ_sub {n : Nat} (μ : Monomial n → ℚ) (p q : QMLPoly n) :
    evalLinearQ μ (p.sub q) = evalLinearQ μ p - evalLinearQ μ q := by
  simp [QMLPoly.sub, sub_eq_add_neg]

/-- `evalLinearQ μ (QMLPoly.ofMLPoly p)` agrees with `evalLinear μ p`. -/
@[simp] theorem evalLinearQ_ofMLPoly {n : Nat} (μ : Monomial n → ℚ) (p : MLPoly n) :
    evalLinearQ μ (QMLPoly.ofMLPoly p) = evalLinear μ p := by
  unfold evalLinearQ evalLinear QMLPoly.ofMLPoly
  rw [ratSum_map]

/-- Evaluation of `QMLPoly.zero` on assignment `a` is `0`. -/
@[simp] theorem QMLPoly.evalQ_zero {n : Nat} (a : Assignment n) : (QMLPoly.zero n).evalQ a = 0 := rfl

/-- Evaluation of `QMLPoly.one` on assignment `a` is `1`. -/
@[simp] theorem QMLPoly.evalQ_one {n : Nat} (a : Assignment n) : (QMLPoly.one n).evalQ a = 1 := by
  simp [QMLPoly.evalQ_eq_evalLinearQ]

/-- Evaluation of `QMLPoly.const c` on assignment `a` is `c`. -/
@[simp] theorem QMLPoly.evalQ_const {n : Nat} (c : ℚ) (a : Assignment n) :
    (QMLPoly.const n c).evalQ a = c := by
  simp [QMLPoly.evalQ_eq_evalLinearQ]

/-- Evaluation of `p.add q` distributes over addition. -/
@[simp] theorem QMLPoly.evalQ_add {n : Nat} (p q : QMLPoly n) (a : Assignment n) :
    (p.add q).evalQ a = p.evalQ a + q.evalQ a := by
  rw [QMLPoly.evalQ_eq_evalLinearQ, evalLinearQ_add]; rfl

/-- Evaluation of `p.scale c` scales by `c`. -/
@[simp] theorem QMLPoly.evalQ_scale {n : Nat} (c : ℚ) (p : QMLPoly n) (a : Assignment n) :
    (p.scale c).evalQ a = c * p.evalQ a := by
  rw [QMLPoly.evalQ_eq_evalLinearQ, evalLinearQ_scale]; rfl

/-- Evaluation of `p.mul q` distributes over multiplication. -/
@[simp] theorem QMLPoly.evalQ_mul {n : Nat} (p q : QMLPoly n) (a : Assignment n) :
    (p.mul q).evalQ a = p.evalQ a * q.evalQ a := by
  unfold QMLPoly.evalQ QMLPoly.mul
  rw [ratSum_flatMap]
  have hinner :
      ratSum p.terms (fun mc₁ =>
        ratSum (q.terms.map (fun mc₂ => (mc₁.1.mul mc₂.1, mc₁.2 * mc₂.2)))
          (fun mc => mc.2 * monoEvalQ mc.1 a)) =
      ratSum p.terms (fun mc₁ =>
        (mc₁.2 * monoEvalQ mc₁.1 a) * ratSum q.terms (fun mc₂ => mc₂.2 * monoEvalQ mc₂.1 a)) := by
    apply ratSum_congr
    intro mc₁ _
    rw [ratSum_map]
    have hstep :
        ratSum q.terms (fun mc₂ => (mc₁.2 * mc₂.2) * monoEvalQ (mc₁.1.mul mc₂.1) a) =
          ratSum q.terms (fun mc₂ => (mc₁.2 * monoEvalQ mc₁.1 a) * (mc₂.2 * monoEvalQ mc₂.1 a)) := by
      apply ratSum_congr
      intro mc₂ _
      rw [monoEvalQ_mul]
      ring
    rw [hstep, ratSum_mul_left]
  rw [hinner, ratSum_mul_right]

/-- `QMLPoly.evalQ (QMLPoly.ofMLPoly p) a = (p.eval a : ℚ)`. -/
@[simp] theorem QMLPoly.evalQ_ofMLPoly {n : Nat} (p : MLPoly n) (a : Assignment n) :
    (QMLPoly.ofMLPoly p).evalQ a = (p.eval a : ℚ) := by
  unfold QMLPoly.evalQ QMLPoly.ofMLPoly MLPoly.eval
  rw [← ratSum_intCast, ratSum_map]
  apply ratSum_congr
  intro mc _
  unfold monoEvalQ
  cases mc.1.eval a <;> simp

/-- `QMLPoly.ofClause c` is nonnegative on `a` iff `c` is satisfied by `a`. -/
theorem QMLPoly.evalQ_ofClause_nonneg {n : Nat} (c : Clause n) (a : Assignment n) :
    0 ≤ (QMLPoly.ofClause c).evalQ a ↔ c.eval a = true := by
  unfold QMLPoly.ofClause
  rw [QMLPoly.evalQ_ofMLPoly]
  have hcast : (0 : ℚ) ≤ ((clausePoly c).eval a : ℚ) ↔ (0 : Int) ≤ (clausePoly c).eval a := by
    norm_cast
  rw [hcast]
  constructor
  · intro hnn
    cases hce : c.eval a with
    | true => rfl
    | false =>
        exfalso
        rw [clausePoly_eval_eq] at hnn
        have hall0 : ∀ xs : Clause n, xs.eval a = false →
            intSum xs (fun l => if l.eval a then (1 : Int) else 0) = 0 := by
          intro xs hxs
          induction xs with
          | nil => exact intSum_nil _
          | cons l rest ih =>
              have hboth : l.eval a = false ∧ Clause.eval rest a = false := by
                simpa [Clause.eval] using hxs
              rw [intSum_cons, hboth.1]
              simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]
              exact ih hboth.2
        have hz := hall0 c hce
        omega
  · exact clausePoly_eval_nonneg c a

/-! ## Section 2: Static Sum-of-Squares Proof System (`SoSProof`) & Soundness -/

/-- A weighted square term `coeff * poly^2` in a static Sum-of-Squares proof (`0 ≤ coeff`). -/
structure SoSSquareTerm (n : Nat) where
  -- Nonnegative rational weight.
  coeff : ℚ
  -- Proof that `coeff` is nonnegative.
  coeff_nonneg : 0 ≤ coeff
  -- Polynomial factor being squared.
  poly : QMLPoly n
  deriving DecidableEq, Repr

/-- A weighted square-multiplied clause axiom `coeff * mult^2 * clausePoly(clause)` (`0 ≤ coeff`). -/
structure SoSAxiomTerm (n : Nat) where
  -- Nonnegative rational weight.
  coeff : ℚ
  -- Proof that `coeff` is nonnegative.
  coeff_nonneg : 0 ≤ coeff
  -- Polynomial multiplier factor whose square multiplies the clause polynomial.
  mult : QMLPoly n
  -- CNF clause whose multilinear axiom `clausePoly clause ≥ 0` is invoked.
  clause : Clause n
  deriving DecidableEq, Repr

/-- Rational multilinear polynomial represented by `(sqTerms, axTerms)`:
`∑ c_i q_i^2 + ∑ d_j r_j^2 * clausePoly C_j`. -/
def sosCombPoly {n : Nat} (sqTerms : List (SoSSquareTerm n)) (axTerms : List (SoSAxiomTerm n)) :
    QMLPoly n :=
  (sqTerms.foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc) (QMLPoly.zero n)).add
    (axTerms.foldr
      (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
      (QMLPoly.zero n))

/-- Degree of an `SoS` combination `(sqTerms, axTerms)`, defined as the maximum of `2 * q.maxDeg`
over square terms and `2 * r.maxDeg + clauseAxDeg C` over axiom terms. -/
def sosCombDegree {n : Nat} (sqTerms : List (SoSSquareTerm n)) (axTerms : List (SoSAxiomTerm n)) :
    Nat :=
  max
    (sqTerms.foldl (fun d t => max d (2 * t.poly.maxDeg)) 0)
    (axTerms.foldl (fun d t => max d (2 * t.mult.maxDeg + clauseAxDeg t.clause)) 0)

/-- Static rational Sum-of-Squares (`SoS`) refutation of a CNF formula `cnf : CNF n`. -/
structure SoSProof {n : Nat} (cnf : CNF n) where
  -- Nonnegative-weighted square terms `c_i * q_i^2`.
  sqTerms : List (SoSSquareTerm n)
  -- Nonnegative-weighted square-axiom terms `d_j * r_j^2 * clausePoly(C_j)`.
  axTerms : List (SoSAxiomTerm n)
  -- Side condition ensuring every referenced clause belongs to `cnf`.
  clauses_valid : axTerms.all (fun t => decide (t.clause ∈ cnf)) = true
  -- Refutation identity `∑ c_i q_i^2 + ∑ d_j r_j^2 C_j ≡ -1`.
  refutes : (sosCombPoly sqTerms axTerms).equivBool (QMLPoly.const n (-1)) = true
  deriving DecidableEq, Repr

/-- Degree of a static `SoSProof cnf`. -/
def SoSProof.degree {n : Nat} {cnf : CNF n} (π : SoSProof cnf) : Nat :=
  sosCombDegree π.sqTerms π.axTerms

/-- Alias `sosDegree` for `SoSProof.degree`. -/
abbrev sosDegree {n : Nat} {cnf : CNF n} (π : SoSProof cnf) : Nat := π.degree

/-- Total syntactic monomial-term length across all square polynomials and axiom multipliers. -/
def SoSProof.termCount {n : Nat} {cnf : CNF n} (π : SoSProof cnf) : Nat :=
  (π.sqTerms.foldl (fun s t => s + t.poly.terms.length) 0) +
    (π.axTerms.foldl (fun s t => s + t.mult.terms.length) 0)

/-- Distinct-monomial size across all square polynomials and axiom multipliers (Atserias–Hakoniemi
monomial size measure). -/
def SoSProof.monomialSize {n : Nat} {cnf : CNF n} (π : SoSProof cnf) : Nat :=
  (π.sqTerms.foldl (fun s t => s + t.poly.distinctMonoCount) 0) +
    (π.axTerms.foldl (fun s t => s + t.mult.distinctMonoCount) 0)

/-- Total proof size of `π : SoSProof cnf` counting terms, monomials, and clause lengths. -/
def SoSProof.size {n : Nat} {cnf : CNF n} (π : SoSProof cnf) : Nat :=
  π.sqTerms.length + π.axTerms.length + π.termCount +
    π.axTerms.foldl (fun s t => s + t.clause.length) 0

/-- Helper showing `foldl (fun s x => s + f x) init xs = init + foldl (fun s x => s + f x) 0 xs`. -/
theorem foldl_add_shift {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    xs.foldl (fun s x => s + f x) init = init + xs.foldl (fun s x => s + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + f x), ih (f x), Nat.add_assoc]

/-- Helper monotonicity for `foldl (fun s x => s + f x) 0 xs`. -/
theorem foldl_add_le_of_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    xs.foldl (fun s x => s + f x) 0 ≤ xs.foldl (fun s x => s + g x) 0 := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift rest f (f x), foldl_add_shift rest g (g x)]
      exact Nat.add_le_add (h x (List.mem_cons_self ..))
        (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- Distinct monomial size is always at most raw term count. -/
theorem SoSProof.monomialSize_le_termCount {n : Nat} {cnf : CNF n} (π : SoSProof cnf) :
    π.monomialSize ≤ π.termCount := by
  unfold SoSProof.monomialSize SoSProof.termCount
  exact Nat.add_le_add
    (foldl_add_le_of_le π.sqTerms (fun t => t.poly.distinctMonoCount) (fun t => t.poly.terms.length)
      (fun t _ => t.poly.distinctMonoCount_le_length))
    (foldl_add_le_of_le π.axTerms (fun t => t.mult.distinctMonoCount) (fun t => t.mult.terms.length)
      (fun t _ => t.mult.distinctMonoCount_le_length))

/-- Raw term count is at most total `SoSProof.size`. -/
theorem SoSProof.termCount_le_size {n : Nat} {cnf : CNF n} (π : SoSProof cnf) :
    π.termCount ≤ π.size := by
  unfold SoSProof.size
  omega

/-- Distinct monomial size is at most total `SoSProof.size`. -/
theorem SoSProof.monomialSize_le_size {n : Nat} {cnf : CNF n} (π : SoSProof cnf) :
    π.monomialSize ≤ π.size :=
  Nat.le_trans π.monomialSize_le_termCount π.termCount_le_size

/-- Degree characterization for `sosCombDegree sqTerms axTerms ≤ B`. -/
theorem sosCombDegree_le_iff {n : Nat} (sqTerms : List (SoSSquareTerm n))
    (axTerms : List (SoSAxiomTerm n)) (B : Nat) :
    sosCombDegree sqTerms axTerms ≤ B ↔
      (∀ t ∈ sqTerms, 2 * t.poly.maxDeg ≤ B) ∧
      (∀ t ∈ axTerms, 2 * t.mult.maxDeg + clauseAxDeg t.clause ≤ B) := by
  unfold sosCombDegree
  rw [Nat.max_le]
  have hsq : sqTerms.foldl (fun d t => max d (2 * t.poly.maxDeg)) 0 ≤ B ↔
      ∀ t ∈ sqTerms, 2 * t.poly.maxDeg ≤ B := by
    constructor
    · intro h t ht
      have hge := (foldl_max_ge_local sqTerms (fun t => 2 * t.poly.maxDeg) 0).2 t ht
      exact Nat.le_trans hge h
    · intro h
      have hfold : ∀ ts : List (SoSSquareTerm n), ∀ init : Nat, init ≤ B →
          (∀ t ∈ ts, 2 * t.poly.maxDeg ≤ B) →
          ts.foldl (fun d t => max d (2 * t.poly.maxDeg)) init ≤ B := by
        intro ts
        induction ts with
        | nil => intro init hi _; exact hi
        | cons t rest ih =>
            intro init hi hts
            simp only [List.foldl_cons]
            exact ih (max init (2 * t.poly.maxDeg))
              (Nat.max_le.mpr ⟨hi, hts t (List.mem_cons_self ..)⟩)
              (fun y hy => hts y (List.mem_cons_of_mem _ hy))
      exact hfold sqTerms 0 (Nat.zero_le B) h
  have hax : axTerms.foldl (fun d t => max d (2 * t.mult.maxDeg + clauseAxDeg t.clause)) 0 ≤ B ↔
      ∀ t ∈ axTerms, 2 * t.mult.maxDeg + clauseAxDeg t.clause ≤ B := by
    constructor
    · intro h t ht
      have hge :=
        (foldl_max_ge_local axTerms (fun t => 2 * t.mult.maxDeg + clauseAxDeg t.clause) 0).2 t ht
      exact Nat.le_trans hge h
    · intro h
      have hfold : ∀ ts : List (SoSAxiomTerm n), ∀ init : Nat, init ≤ B →
          (∀ t ∈ ts, 2 * t.mult.maxDeg + clauseAxDeg t.clause ≤ B) →
          ts.foldl (fun d t => max d (2 * t.mult.maxDeg + clauseAxDeg t.clause)) init ≤ B := by
        intro ts
        induction ts with
        | nil => intro init hi _; exact hi
        | cons t rest ih =>
            intro init hi hts
            simp only [List.foldl_cons]
            exact ih (max init (2 * t.mult.maxDeg + clauseAxDeg t.clause))
              (Nat.max_le.mpr ⟨hi, hts t (List.mem_cons_self ..)⟩)
              (fun y hy => hts y (List.mem_cons_of_mem _ hy))
      exact hfold axTerms 0 (Nat.zero_le B) h
  exact and_congr hsq hax

/-- Every square term in `π : SoSProof cnf` has degree at most `π.degree`. -/
theorem SoSProof.sqTerm_deg_le {n : Nat} {cnf : CNF n} (π : SoSProof cnf)
    {t : SoSSquareTerm n} (ht : t ∈ π.sqTerms) : 2 * t.poly.maxDeg ≤ π.degree :=
  ((sosCombDegree_le_iff π.sqTerms π.axTerms π.degree).mp (Nat.le_refl _)).1 t ht

/-- Every axiom term in `π : SoSProof cnf` has degree at most `π.degree`. -/
theorem SoSProof.axTerm_deg_le {n : Nat} {cnf : CNF n} (π : SoSProof cnf)
    {t : SoSAxiomTerm n} (ht : t ∈ π.axTerms) :
    2 * t.mult.maxDeg + clauseAxDeg t.clause ≤ π.degree :=
  ((sosCombDegree_le_iff π.sqTerms π.axTerms π.degree).mp (Nat.le_refl _)).2 t ht

/-- Any satisfying assignment forces `sosCombPoly` to evaluate nonnegatively. -/
theorem sosCombPoly_evalQ_nonneg {n : Nat} {cnf : CNF n} (sqTerms : List (SoSSquareTerm n))
    (axTerms : List (SoSAxiomTerm n))
    (hvalid : axTerms.all (fun t => decide (t.clause ∈ cnf)) = true)
    (a : Assignment n) (ha : cnf.eval a = true) :
    0 ≤ (sosCombPoly sqTerms axTerms).evalQ a := by
  unfold sosCombPoly
  rw [QMLPoly.evalQ_add]
  apply add_nonneg
  · induction sqTerms with
    | nil => simp
    | cons t rest ih =>
        simp only [List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul]
        apply add_nonneg
        · exact mul_nonneg t.coeff_nonneg (mul_self_nonneg _)
        · exact ih
  · induction axTerms with
    | nil => simp
    | cons t rest ih =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hvalid
        rcases hvalid with ⟨htc, hrest⟩
        have hceval : t.clause.eval a = true := by
          unfold CNF.eval at ha
          rw [List.all_eq_true] at ha
          exact ha t.clause htc
        have hcp : 0 ≤ (QMLPoly.ofClause t.clause).evalQ a :=
          (QMLPoly.evalQ_ofClause_nonneg t.clause a).mpr hceval
        simp only [List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul]
        apply add_nonneg
        · exact mul_nonneg t.coeff_nonneg (mul_nonneg (mul_self_nonneg _) hcp)
        · exact ih hrest

/-- Unconditional soundness of static Sum-of-Squares: every refutation proves `cnf.Unsatisfiable`. -/
theorem sos_cnf_sound {n : Nat} {cnf : CNF n} (π : SoSProof cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have heq : (sosCombPoly π.sqTerms π.axTerms).Equiv (QMLPoly.const n (-1)) :=
        (QMLPoly.equivBool_eq_true_iff _ _).mp π.refutes
      have heval : (sosCombPoly π.sqTerms π.axTerms).evalQ a = -1 := by
        have h := QMLPoly.evalQ_eq_of_equiv heq a
        simpa using h
      have hnonneg : 0 ≤ (sosCombPoly π.sqTerms π.axTerms).evalQ a :=
        sosCombPoly_evalQ_nonneg π.sqTerms π.axTerms π.clauses_valid a ha
      linarith

/-- Soundness of `SoSProof` with respect to `unSatWord`. -/
theorem sos_sound_unSatWord {n : Nat} {cnf : CNF n} (π : SoSProof cnf) :
    unSatWord (encodeFormula cnf.toFormula) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (sos_cnf_sound π)

/-- Static Sum-of-Squares packaged as a `CNFProofSystem`. -/
def sosSystem : CNFProofSystem where
  Proof := SoSProof
  size := SoSProof.size
  sound := sos_cnf_sound

/-! ## Section 3: Canonical `SA ≤ SoS` Embedding (`saToSoS` & `sa_embeds_into_sos`) -/

/-- Convert a `SAJuntaTerm n` divided by `denom` to a `SoSSquareTerm n`. -/
def saJuntaToSoSSquare {n : Nat} (denom : Nat) (t : SAJuntaTerm n) : SoSSquareTerm n where
  coeff := (t.coeff : ℚ) / (denom : ℚ)
  coeff_nonneg := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  poly := QMLPoly.ofMLPoly t.junta.toMLPoly

/-- Convert a `SAAxiomTerm n` divided by `denom` to a `SoSAxiomTerm n`. -/
def saAxiomToSoSAxiom {n : Nat} (denom : Nat) (t : SAAxiomTerm n) : SoSAxiomTerm n where
  coeff := (t.coeff : ℚ) / (denom : ℚ)
  coeff_nonneg := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  mult := QMLPoly.ofMLPoly t.junta.toMLPoly
  clause := t.clause

/-- Every `JuntaTerm.toMLPoly` is idempotent up to `QMLPoly.Equiv`. -/
theorem qmlPoly_junta_sq_equiv {n : Nat} (J : JuntaTerm n) :
    ((QMLPoly.ofMLPoly J.toMLPoly).mul (QMLPoly.ofMLPoly J.toMLPoly)).Equiv
      (QMLPoly.ofMLPoly J.toMLPoly) := by
  have hidem : (J.toMLPoly.mul J.toMLPoly).Equiv J.toMLPoly := by
    have hmul := JuntaTerm.toMLPoly_mul_equiv J J
    have hself : (J.mul J).toMLPoly.Equiv J.toMLPoly := by
      apply JuntaTerm.toMLPoly_equiv_of_mem_iff
      intro l
      simp [JuntaTerm.mul]
    exact hmul.symm.trans hself
  exact (QMLPoly.ofMLPoly_mul_equiv _ _).symm.trans (QMLPoly.ofMLPoly_equiv_of_equiv hidem)

private theorem listLitPoly_terms_length_le_local {n : Nat} :
    ∀ ls : List (Lit n),
      (ls.foldr (fun l acc => ((litPoly l).mul acc).compress) (MLPoly.one n)).terms.length ≤
        2 ^ ls.length := by
  have hfilter : ∀ {α β : Type} (f : α → Option β) (xs : List α), (xs.filterMap f).length ≤ xs.length := by
    intro α β f xs
    induction xs with
    | nil => simp
    | cons x rest ih =>
        dsimp only [List.filterMap_cons]
        cases f x with
        | none => exact Nat.le_trans ih (Nat.le_succ _)
        | some b => exact Nat.succ_le_succ ih
  have hsub : ∀ xs : List (Monomial n), (dedupLits xs).length ≤ xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons y ys ihy =>
        dsimp only [dedupLits]
        split <;> simp only [List.length_cons]
        · exact Nat.le_trans ihy (Nat.le_succ _)
        · exact Nat.succ_le_succ ihy
  intro ls
  induction ls with
  | nil => simp [MLPoly.one]
  | cons l rest ih =>
      simp only [List.foldr_cons, List.length_cons, pow_succ']
      have hcomp :
          (((litPoly l).mul (rest.foldr (fun l acc => ((litPoly l).mul acc).compress)
            (MLPoly.one n))).compress).terms.length ≤
            ((litPoly l).mul (rest.foldr (fun l acc => ((litPoly l).mul acc).compress)
              (MLPoly.one n))).terms.length := by
        unfold MLPoly.compress
        have hf := hfilter (fun m =>
          let c := ((litPoly l).mul (rest.foldr (fun l acc => ((litPoly l).mul acc).compress)
            (MLPoly.one n))).coeff m
          if c = 0 then none else some (m, c))
          (dedupLits (((litPoly l).mul (rest.foldr (fun l acc => ((litPoly l).mul acc).compress)
            (MLPoly.one n))).terms.map Prod.fst))
        have hd := hsub (((litPoly l).mul (rest.foldr (fun l acc => ((litPoly l).mul acc).compress)
          (MLPoly.one n))).terms.map Prod.fst)
        rw [List.length_map] at hd
        exact Nat.le_trans hf hd
      have hlit : (litPoly l).terms.length ≤ 2 := by
        cases l with
        | mk v s =>
            cases s <;> simp [litPoly, MLPoly.var]
      have hmul :
          ((litPoly l).mul (rest.foldr (fun l acc => ((litPoly l).mul acc).compress)
            (MLPoly.one n))).terms.length =
          (litPoly l).terms.length *
            (rest.foldr (fun l acc => ((litPoly l).mul acc).compress) (MLPoly.one n)).terms.length := by
        simp [MLPoly.mul, List.length_flatMap, List.map_const', List.sum_replicate]
      exact Nat.le_trans hcomp (by rw [hmul]; exact Nat.mul_le_mul hlit ih)

/-- `JuntaTerm.toMLPoly` has syntactic term list length at most `2 ^ J.deg`. -/
theorem junta_toMLPoly_terms_length_le {n : Nat} (J : JuntaTerm n) :
    J.toMLPoly.terms.length ≤ 2 ^ J.deg := by
  have heq : J.toMLPoly =
      (dedupLits J.lits).foldr (fun l acc => ((litPoly l).mul acc).compress) (MLPoly.one n) := by
    unfold JuntaTerm.toMLPoly
    induction dedupLits J.lits with
    | nil => rfl
    | cons l rest ih =>
        change ((litPoly l).mul _).compress = ((litPoly l).mul _).compress
        rw [← ih]
  rw [heq]
  exact listLitPoly_terms_length_le_local (dedupLits J.lits)

/-- `sosCombPoly` of the `SA`-translated terms is equivalent to `(1 / denom) * ofMLPoly (saCombPoly ...)`. -/
theorem sosCombPoly_saToSoS_equiv {n : Nat} (denom : Nat)
    (axTerms : List (SAAxiomTerm n)) (juntaTerms : List (SAJuntaTerm n)) :
    (sosCombPoly (juntaTerms.map (saJuntaToSoSSquare denom))
        (axTerms.map (saAxiomToSoSAxiom denom))).Equiv
      ((QMLPoly.ofMLPoly (saCombPoly axTerms juntaTerms)).scale (1 / (denom : ℚ))) := by
  have h1 :
      ((juntaTerms.map (saJuntaToSoSSquare denom)).foldr
          (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc) (QMLPoly.zero n)).Equiv
        ((QMLPoly.ofMLPoly (juntaTerms.foldr
          (fun t acc => (t.junta.toMLPoly.scale (t.coeff : Int)).add acc) (MLPoly.zero n))).scale
            (1 / (denom : ℚ))) := by
    induction juntaTerms with
    | nil =>
        intro m
        simp only [List.map_nil, List.foldr_nil, QMLPoly.coeff_zero, QMLPoly.coeff_scale,
          QMLPoly.coeff_ofMLPoly, MLPoly.coeff_zero, Int.cast_zero, mul_zero]
    | cons t rest ih =>
        simp only [List.map_cons, List.foldr_cons]
        have hhead :
            (((saJuntaToSoSSquare denom t).poly.mul (saJuntaToSoSSquare denom t).poly).scale
                (saJuntaToSoSSquare denom t).coeff).Equiv
              ((QMLPoly.ofMLPoly (t.junta.toMLPoly.scale (t.coeff : Int))).scale
                (1 / (denom : ℚ))) := by
          have hsq := QMLPoly.equiv_scale ((t.coeff : ℚ) / (denom : ℚ))
            (qmlPoly_junta_sq_equiv t.junta)
          refine hsq.trans ?_
          intro m
          simp only [saJuntaToSoSSquare, QMLPoly.coeff_scale, QMLPoly.coeff_ofMLPoly,
            MLPoly.coeff_scale]
          push_cast
          ring
        refine (QMLPoly.equiv_add hhead ih).trans ?_
        intro m
        simp only [QMLPoly.coeff_add, QMLPoly.coeff_scale, QMLPoly.coeff_ofMLPoly, MLPoly.coeff_add]
        push_cast
        ring
  have h2 :
      ((axTerms.map (saAxiomToSoSAxiom denom)).foldr
          (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
          (QMLPoly.zero n)).Equiv
        ((QMLPoly.ofMLPoly (axTerms.foldr
          (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale (t.coeff : Int)).add acc)
          (MLPoly.zero n))).scale (1 / (denom : ℚ))) := by
    induction axTerms with
    | nil =>
        intro m
        simp only [List.map_nil, List.foldr_nil, QMLPoly.coeff_zero, QMLPoly.coeff_scale,
          QMLPoly.coeff_ofMLPoly, MLPoly.coeff_zero, Int.cast_zero, mul_zero]
    | cons t rest ih =>
        simp only [List.map_cons, List.foldr_cons]
        have hhead :
            ((((saAxiomToSoSAxiom denom t).mult.mul (saAxiomToSoSAxiom denom t).mult).mul
                (QMLPoly.ofClause (saAxiomToSoSAxiom denom t).clause)).scale
                (saAxiomToSoSAxiom denom t).coeff).Equiv
              ((QMLPoly.ofMLPoly ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale
                (t.coeff : Int))).scale (1 / (denom : ℚ))) := by
          have hsq := QMLPoly.equiv_scale ((t.coeff : ℚ) / (denom : ℚ))
            (QMLPoly.equiv_mul (qmlPoly_junta_sq_equiv t.junta)
              (QMLPoly.Equiv.refl (QMLPoly.ofClause t.clause)))
          refine hsq.trans ?_
          have hmul := QMLPoly.ofMLPoly_mul_equiv t.junta.toMLPoly (clausePoly t.clause)
          intro m
          simp only [saAxiomToSoSAxiom, QMLPoly.ofClause, QMLPoly.coeff_scale]
          rw [← hmul m, QMLPoly.coeff_ofMLPoly, QMLPoly.coeff_ofMLPoly, MLPoly.coeff_scale]
          push_cast
          ring
        refine (QMLPoly.equiv_add hhead ih).trans ?_
        intro m
        simp only [QMLPoly.coeff_add, QMLPoly.coeff_scale, QMLPoly.coeff_ofMLPoly, MLPoly.coeff_add]
        push_cast
        ring
  refine (QMLPoly.equiv_add h1 h2).trans ?_
  intro m
  simp only [saCombPoly, QMLPoly.coeff_add, QMLPoly.coeff_scale, QMLPoly.coeff_ofMLPoly,
    MLPoly.coeff_add]
  push_cast
  ring

/-- Canonical embedding of any Sherali–Adams refutation `π : SAProof cnf` into `SoSProof cnf`. -/
def saToSoS {n : Nat} {cnf : CNF n} (π : SAProof cnf) : SoSProof cnf where
  sqTerms := π.juntaTerms.map (saJuntaToSoSSquare π.denom)
  axTerms := π.axiomTerms.map (saAxiomToSoSAxiom π.denom)
  clauses_valid := by
    rw [List.all_map]
    exact π.clauses_valid
  refutes := by
    rw [QMLPoly.equivBool_eq_true_iff]
    refine (sosCombPoly_saToSoS_equiv π.denom π.axiomTerms π.juntaTerms).trans ?_
    have href : (saCombPoly π.axiomTerms π.juntaTerms).Equiv (MLPoly.const n (-(π.denom : Int))) :=
      (MLPoly.equivBool_eq_true_iff _ _).mp π.refutes
    have hqref := QMLPoly.equiv_scale (1 / (π.denom : ℚ)) (QMLPoly.ofMLPoly_equiv_of_equiv href)
    refine hqref.trans ?_
    intro m
    simp only [QMLPoly.coeff_scale, QMLPoly.coeff_ofMLPoly, MLPoly.coeff_const, QMLPoly.coeff_const]
    have hden : (π.denom : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt π.denom_pos
    by_cases hm : m = Monomial.one n
    · subst hm; simp [hden]
    · have hm' : Monomial.one n ≠ m := fun e => hm e.symm
      simp [hm, hm']

/-- Degree and size simulation theorem `SA ≤ SoS`: every degree-`d` `SAProof cnf` embeds into a
`SoSProof cnf` of degree at most `2 * d` with identical square/axiom term counts and polynomial
monomial expansion for bounded degree. -/
theorem sa_embeds_into_sos {n : Nat} {cnf : CNF n} (π : SAProof cnf) :
    (saToSoS π).degree ≤ 2 * π.degree ∧
    (saToSoS π).sqTerms.length = π.juntaTerms.length ∧
    (saToSoS π).axTerms.length = π.axiomTerms.length ∧
    (saToSoS π).monomialSize ≤ 2 ^ π.degree * π.termCount ∧
    (saToSoS π).termCount ≤ 2 ^ π.degree * π.termCount := by
  have hdeg : (saToSoS π).degree ≤ 2 * π.degree := by
    unfold SoSProof.degree
    rw [sosCombDegree_le_iff]
    constructor
    · intro t ht
      rcases List.mem_map.mp ht with ⟨j, hj, rfl⟩
      have hjdeg : j.junta.deg ≤ π.degree := π.juntaTerm_deg_le hj
      have hmax : (saJuntaToSoSSquare π.denom j).poly.maxDeg ≤ j.junta.deg :=
        Nat.le_trans (QMLPoly.maxDeg_ofMLPoly_le _) (JuntaTerm.toMLPoly_maxDeg_le _)
      omega
    · intro t ht
      rcases List.mem_map.mp ht with ⟨a, ha, rfl⟩
      have hadeg : a.junta.deg + clauseAxDeg a.clause ≤ π.degree := π.axiomTerm_deg_le ha
      have hmax : (saAxiomToSoSAxiom π.denom a).mult.maxDeg ≤ a.junta.deg :=
        Nat.le_trans (QMLPoly.maxDeg_ofMLPoly_le _) (JuntaTerm.toMLPoly_maxDeg_le _)
      change 2 * (saAxiomToSoSAxiom π.denom a).mult.maxDeg + clauseAxDeg a.clause ≤ 2 * π.degree
      omega
  have htc : (saToSoS π).termCount ≤ 2 ^ π.degree * π.termCount := by
    unfold SoSProof.termCount SAProof.termCount saToSoS
    simp only [List.foldl_map]
    have hsq :
        π.juntaTerms.foldl (fun s j => s + (saJuntaToSoSSquare π.denom j).poly.terms.length) 0 ≤
          2 ^ π.degree * π.juntaTerms.length := by
      have h1 : ∀ j ∈ π.juntaTerms, (saJuntaToSoSSquare π.denom j).poly.terms.length ≤ 2 ^ π.degree := by
        intro j hj
        have hlen : (QMLPoly.ofMLPoly j.junta.toMLPoly).terms.length = j.junta.toMLPoly.terms.length := by
          simp [QMLPoly.ofMLPoly]
        have hdegj : j.junta.deg ≤ π.degree := π.juntaTerm_deg_le hj
        exact Nat.le_trans
          (by simpa [saJuntaToSoSSquare, hlen] using junta_toMLPoly_terms_length_le j.junta)
          (Nat.pow_le_pow_right (by omega) hdegj)
      have hconst : ∀ ts : List (SAJuntaTerm n), ∀ k : Nat,
          (∀ t ∈ ts, (saJuntaToSoSSquare π.denom t).poly.terms.length ≤ k) →
          ts.foldl (fun s j => s + (saJuntaToSoSSquare π.denom j).poly.terms.length) 0 ≤
            k * ts.length := by
        intro ts k hts
        induction ts with
        | nil => simp
        | cons t rest ih =>
            simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
            rw [foldl_add_shift rest _ _]
            have ih' := ih (fun y hy => hts y (List.mem_cons_of_mem _ hy))
            have ht0 := hts t (List.mem_cons_self ..)
            nlinarith
      exact hconst _ _ h1
    have hax :
        π.axiomTerms.foldl (fun s a => s + (saAxiomToSoSAxiom π.denom a).mult.terms.length) 0 ≤
          2 ^ π.degree * π.axiomTerms.length := by
      have h1 :
          ∀ a ∈ π.axiomTerms, (saAxiomToSoSAxiom π.denom a).mult.terms.length ≤ 2 ^ π.degree := by
        intro a ha
        have hlen : (QMLPoly.ofMLPoly a.junta.toMLPoly).terms.length = a.junta.toMLPoly.terms.length := by
          simp [QMLPoly.ofMLPoly]
        have hdega : a.junta.deg ≤ π.degree := by
          have := π.axiomTerm_deg_le ha
          omega
        exact Nat.le_trans
          (by simpa [saAxiomToSoSAxiom, hlen] using junta_toMLPoly_terms_length_le a.junta)
          (Nat.pow_le_pow_right (by omega) hdega)
      have hconst : ∀ ts : List (SAAxiomTerm n), ∀ k : Nat,
          (∀ t ∈ ts, (saAxiomToSoSAxiom π.denom t).mult.terms.length ≤ k) →
          ts.foldl (fun s a => s + (saAxiomToSoSAxiom π.denom a).mult.terms.length) 0 ≤
            k * ts.length := by
        intro ts k hts
        induction ts with
        | nil => simp
        | cons t rest ih =>
            simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
            rw [foldl_add_shift rest _ _]
            have ih' := ih (fun y hy => hts y (List.mem_cons_of_mem _ hy))
            have ht0 := hts t (List.mem_cons_self ..)
            nlinarith
      exact hconst _ _ h1
    rw [Nat.add_comm π.axiomTerms.length π.juntaTerms.length, Nat.mul_add]
    exact Nat.add_le_add hsq hax
  refine ⟨hdeg, by simp [saToSoS], by simp [saToSoS],
    Nat.le_trans (saToSoS π).monomialSize_le_termCount htc, htc⟩

/-! ## Section 4: Sum-of-Squares Pseudo-Expectations & Semidefinite Duality -/

/-- Degree-`D` Sum-of-Squares pseudo-expectation `E` for `cnf : CNF n`. -/
structure SoSPseudoExpectation {n : Nat} (D : Nat) (cnf : CNF n) where
  -- Moment table on sorted multilinear monomials.
  mono : Monomial n → ℚ
  -- Normalization `E[1] = 1`.
  norm_one : evalLinearQ mono (QMLPoly.one n) = 1
  -- Positive semidefiniteness `E[q^2] ≥ 0` for all polynomials `q` with `2 * q.maxDeg ≤ D`.
  sq_nonneg : ∀ q : QMLPoly n, 2 * q.maxDeg ≤ D → 0 ≤ evalLinearQ mono (q.mul q)
  -- Clause positivity `E[r^2 * clausePoly c] ≥ 0` for all `c ∈ cnf` and `2 * r.maxDeg + clauseAxDeg c ≤ D`.
  axiom_nonneg : ∀ c ∈ cnf, ∀ r : QMLPoly n,
    2 * r.maxDeg + clauseAxDeg c ≤ D →
    0 ≤ evalLinearQ mono ((r.mul r).mul (QMLPoly.ofClause c))

/-- Evaluate a `SoSPseudoExpectation` on `p : QMLPoly n`. -/
def SoSPseudoExpectation.eval {n D : Nat} {cnf : CNF n} (E : SoSPseudoExpectation D cnf)
    (p : QMLPoly n) : ℚ :=
  evalLinearQ E.mono p

/-- `E.eval` respects `QMLPoly.Equiv`. -/
theorem SoSPseudoExpectation.eval_eq_of_equiv {n D : Nat} {cnf : CNF n}
    (E : SoSPseudoExpectation D cnf) {p q : QMLPoly n} (h : p.Equiv q) :
    E.eval p = E.eval q :=
  evalLinearQ_eq_of_equiv E.mono h

/-- `E.mono (Monomial.one n) = 1`. -/
theorem SoSPseudoExpectation.mono_one {n D : Nat} {cnf : CNF n}
    (E : SoSPseudoExpectation D cnf) : E.mono (Monomial.one n) = 1 := by
  simpa [evalLinearQ_one] using E.norm_one

/-- `SoS` soundness via duality: a degree-`D` `SoSPseudoExpectation` rules out any `SoSProof` of
degree at most `D`. -/
theorem sos_sound_via_pseudoExpectation {n D : Nat} {cnf : CNF n}
    (E : SoSPseudoExpectation D cnf) (π : SoSProof cnf) (hdeg : π.degree ≤ D) : False := by
  have heq : (sosCombPoly π.sqTerms π.axTerms).Equiv (QMLPoly.const n (-1)) :=
    (QMLPoly.equivBool_eq_true_iff _ _).mp π.refutes
  have hval : E.eval (sosCombPoly π.sqTerms π.axTerms) = -1 := by
    rw [E.eval_eq_of_equiv heq]
    simp [SoSPseudoExpectation.eval, E.mono_one]
  have hsq : ∀ ts : List (SoSSquareTerm n),
      (∀ t ∈ ts, 2 * t.poly.maxDeg ≤ D) →
      0 ≤ E.eval (ts.foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc) (QMLPoly.zero n)) := by
    intro ts hts
    induction ts with
    | nil => simp [SoSPseudoExpectation.eval]
    | cons t rest ih =>
        simp only [List.foldr_cons, SoSPseudoExpectation.eval, evalLinearQ_add, evalLinearQ_scale]
        apply add_nonneg
        · exact mul_nonneg t.coeff_nonneg (E.sq_nonneg t.poly (hts t (List.mem_cons_self ..)))
        · exact ih (fun y hy => hts y (List.mem_cons_of_mem _ hy))
  have hax : ∀ ts : List (SoSAxiomTerm n),
      ts.all (fun t => decide (t.clause ∈ cnf)) = true →
      (∀ t ∈ ts, 2 * t.mult.maxDeg + clauseAxDeg t.clause ≤ D) →
      0 ≤ E.eval (ts.foldr
        (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
        (QMLPoly.zero n)) := by
    intro ts hmem hts
    induction ts with
    | nil => simp [SoSPseudoExpectation.eval]
    | cons t rest ih =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hmem
        simp only [List.foldr_cons, SoSPseudoExpectation.eval, evalLinearQ_add, evalLinearQ_scale]
        apply add_nonneg
        · exact mul_nonneg t.coeff_nonneg
            (E.axiom_nonneg t.clause hmem.1 t.mult (hts t (List.mem_cons_self ..)))
        · exact ih hmem.2 (fun y hy => hts y (List.mem_cons_of_mem _ hy))
  have hnonneg : 0 ≤ E.eval (sosCombPoly π.sqTerms π.axTerms) := by
    unfold sosCombPoly
    simp only [SoSPseudoExpectation.eval, evalLinearQ_add]
    exact add_nonneg
      (hsq π.sqTerms (fun t ht => Nat.le_trans (π.sqTerm_deg_le ht) hdeg))
      (hax π.axTerms π.clauses_valid (fun t ht => Nat.le_trans (π.axTerm_deg_le ht) hdeg))
  linarith

/-- Rational Cauchy–Schwarz inequality for `SoSPseudoExpectation`:
`(E[p * q])^2 ≤ E[p^2] * E[q^2]` whenever `2 * p.maxDeg ≤ D` and `2 * q.maxDeg ≤ D`. -/
theorem sosPseudo_cauchy_schwarz {n D : Nat} {cnf : CNF n} (E : SoSPseudoExpectation D cnf)
    (p q : QMLPoly n) (hp : 2 * p.maxDeg ≤ D) (hq : 2 * q.maxDeg ≤ D) :
    (E.eval (p.mul q)) * (E.eval (p.mul q)) ≤ E.eval (p.mul p) * E.eval (q.mul q) := by
  let A := E.eval (p.mul p)
  let B := E.eval (p.mul q)
  let C := E.eval (q.mul q)
  have hA : 0 ≤ A := E.sq_nonneg p hp
  have hC : 0 ≤ C := E.sq_nonneg q hq
  have hquad : ∀ t : ℚ, 0 ≤ A * t * t + 2 * B * t + C := by
    intro t
    let r := (p.scale t).add q
    have hrdeg : 2 * r.maxDeg ≤ D := by
      have hm : r.maxDeg ≤ max (p.scale t).maxDeg q.maxDeg := QMLPoly.maxDeg_add_le _ _
      have hs : (p.scale t).maxDeg ≤ p.maxDeg := QMLPoly.maxDeg_scale_le t p
      omega
    have hnonneg := E.sq_nonneg r hrdeg
    have hr_equiv : (r.mul r).Equiv
        (((p.mul p).scale (t * t)).add (((p.mul q).scale (2 * t)).add (q.mul q))) := by
      intro m
      have hpq : (p.mul q).coeff m = (q.mul p).coeff m := QMLPoly.mul_comm_equiv p q m
      have hexp :
          (r.mul r).Equiv
            (((((p.scale t).mul (p.scale t)).add ((p.scale t).mul q)).add
              (q.mul (p.scale t))).add (q.mul q)) := by
        refine (QMLPoly.add_mul_equiv (p.scale t) q r).trans ?_
        refine (QMLPoly.equiv_add (QMLPoly.mul_add_equiv (p.scale t) (p.scale t) q)
          (QMLPoly.mul_add_equiv q (p.scale t) q)).trans ?_
        exact (QMLPoly.add_assoc_equiv _ _ _).symm
      have hm_val := hexp m
      rw [hm_val]
      have hs1 : ((p.scale t).mul (p.scale t)).coeff m = t * t * (p.mul p).coeff m := by
        have e1 := (QMLPoly.scale_mul_equiv t p (p.scale t)).trans
          (QMLPoly.equiv_scale t (QMLPoly.mul_scale_equiv t p p))
        have e2 := (e1.trans (QMLPoly.scale_scale_equiv t t (p.mul p))) m
        simpa [QMLPoly.coeff_scale] using e2
      have hs2 : ((p.scale t).mul q).coeff m = t * (p.mul q).coeff m := by
        simpa [QMLPoly.coeff_scale] using (QMLPoly.scale_mul_equiv t p q m)
      have hs3 : (q.mul (p.scale t)).coeff m = t * (p.mul q).coeff m := by
        rw [QMLPoly.mul_scale_equiv t q p m]
        simp [hpq]
      simp only [QMLPoly.coeff_add, QMLPoly.coeff_scale, hs1, hs2, hs3]
      ring
    have heval : E.eval (r.mul r) = A * t * t + 2 * B * t + C := by
      rw [E.eval_eq_of_equiv hr_equiv]
      simp [A, B, C, SoSPseudoExpectation.eval]
      ring
    change 0 ≤ E.eval (r.mul r) at hnonneg
    linarith [hnonneg, heval]
  by_cases hAz : A = 0
  · have hBz : B = 0 := by
      by_contra hBnz
      have hneg := hquad (-(C + 1) / (2 * B))
      have h2B : (2 * B) ≠ 0 := mul_ne_zero (by norm_num) hBnz
      rw [hAz] at hneg
      have hval : 0 * (-(C + 1) / (2 * B)) * (-(C + 1) / (2 * B)) +
          2 * B * (-(C + 1) / (2 * B)) + C = -1 := by
        field_simp [h2B]
        ring
      linarith
    show B * B ≤ A * C
    simp [hAz, hBz]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAz)
    have hmin := hquad (-B / A)
    have hval : A * (-B / A) * (-B / A) + 2 * B * (-B / A) + C = (A * C - B * B) / A := by
      field_simp [hAz]
      ring
    rw [hval] at hmin
    have hnum : 0 ≤ A * C - B * B := by
      have := mul_nonneg hmin (le_of_lt hApos)
      field_simp [hAz] at this
      linarith
    linarith

/-- If an idempotent linear polynomial `y` (`y.maxDeg ≤ 1`, `y * y ≡ y`) satisfies `E[y] = 0`,
then `E[y * p] = 0` for every polynomial `p` with `p.maxDeg + 1 ≤ 2 * (D / 2)`. -/
theorem sosPseudo_zero_idem_annihilates {n D : Nat} {cnf : CNF n} (E : SoSPseudoExpectation D cnf)
    (y : QMLPoly n) (hy_deg : y.maxDeg ≤ 1) (hy_idem : (y.mul y).Equiv y)
    (hy0 : E.eval y = 0) :
    ∀ p : QMLPoly n, p.maxDeg + 1 ≤ 2 * (D / 2) → E.eval (y.mul p) = 0 := by
  have hmono : ∀ k : Nat, ∀ m : Monomial n, m.deg = k → k + 1 ≤ 2 * (D / 2) →
      E.eval (y.mul (QMLPoly.ofMono m 1)) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro m hdeg hkbound
      by_cases hk0 : k = 0
      · subst hk0
        have hm1 : m = Monomial.one n := by
          apply Monomial.ext_mem
          intro v
          have hnil : m.vars = [] := List.eq_nil_of_length_eq_zero hdeg
          simp [Monomial.one, hnil]
        subst hm1
        have heq : (y.mul (QMLPoly.ofMono (Monomial.one n) 1)).Equiv y := by
          refine (QMLPoly.equiv_mul (QMLPoly.Equiv.refl y) ?_).trans (QMLPoly.mul_one_equiv y)
          intro m'; simp [QMLPoly.ofMono, QMLPoly.one]
        rw [E.eval_eq_of_equiv heq, hy0]
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        let j := k / 2
        have hjlt : j < k := Nat.div_lt_self hkpos (by decide)
        let vs₁ := m.vars.take j
        let vs₂ := m.vars.drop j
        have hs₁ : IsMonoSorted vs₁ = true := by
          have htake : ∀ {xs : List (Fin n)} (r : Nat), IsMonoSorted xs = true →
              IsMonoSorted (xs.take r) = true := by
            intro xs
            induction xs with
            | nil => intro r _; simp [IsMonoSorted]
            | cons a rest ihx =>
                intro r hs
                cases r with
                | zero => simp [IsMonoSorted]
                | succ r' =>
                    cases rest with
                    | nil => simp [IsMonoSorted]
                    | cons b rest' =>
                        cases r' with
                        | zero => simp [IsMonoSorted]
                        | succ r'' =>
                            simp only [List.take_succ_cons, IsMonoSorted, Bool.and_eq_true,
                              decide_eq_true_eq] at hs ⊢
                            exact ⟨hs.1, ihx (r'' + 1) hs.2⟩
          exact htake j m.sorted
        have hs₂ : IsMonoSorted vs₂ = true := by
          have hdrop : ∀ {xs : List (Fin n)} (r : Nat), IsMonoSorted xs = true →
              IsMonoSorted (xs.drop r) = true := by
            intro xs
            induction xs with
            | nil => intro r _; simp [IsMonoSorted]
            | cons a rest ihx =>
                intro r hs
                cases r with
                | zero => simpa using hs
                | succ r' =>
                    cases rest with
                    | nil => simp [IsMonoSorted]
                    | cons b rest' =>
                        simp only [List.drop_succ_cons]
                        simp only [IsMonoSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
                        exact ihx r' hs.2
          exact hdrop j m.sorted
        let m₁ : Monomial n := ⟨vs₁, hs₁⟩
        let m₂ : Monomial n := ⟨vs₂, hs₂⟩
        have hm₁_deg : m₁.deg = j := by
          simp only [m₁, Monomial.deg, vs₁, List.length_take]
          have hlen : m.vars.length = k := hdeg
          rw [hlen]
          exact Nat.min_eq_left (Nat.div_le_self k 2)
        have hm₂_deg : m₂.deg = k - j := by
          have hlen : m.vars.length = k := hdeg
          simp only [m₂, Monomial.deg, vs₂, List.length_drop, hlen]
        have hm_split : m₁.mul m₂ = m := by
          apply Monomial.ext_mem
          intro v
          rw [Monomial.mem_mul]
          have happ : vs₁ ++ vs₂ = m.vars := List.take_append_drop j m.vars
          constructor
          · rintro (hv | hv)
            · exact List.mem_of_mem_take hv
            · exact List.mem_of_mem_drop hv
          · intro hv
            rw [← happ, List.mem_append] at hv
            exact hv
        have hjbound : j + 1 ≤ 2 * (D / 2) := Nat.le_trans (Nat.succ_le_succ (Nat.le_of_lt hjlt)) hkbound
        have hih : E.eval (y.mul (QMLPoly.ofMono m₁ 1)) = 0 := ih j hjlt m₁ hm₁_deg hjbound
        have hpdeg : 2 * (y.mul (QMLPoly.ofMono m₁ 1)).maxDeg ≤ D := by
          have hmax : (y.mul (QMLPoly.ofMono m₁ 1)).maxDeg ≤ 1 + j := by
            have h1 := QMLPoly.maxDeg_mul_le y (QMLPoly.ofMono m₁ 1)
            have h2 := QMLPoly.maxDeg_ofMono_le m₁ 1
            omega
          have hhalf : j ≤ D / 2 - 1 := by omega
          have hDpos : 2 ≤ 2 * (D / 2) := by omega
          have hd2 : 2 * (D / 2) ≤ D := Nat.mul_div_le D 2
          omega
        have hqdeg : 2 * (QMLPoly.ofMono m₂ 1).maxDeg ≤ D := by
          have hmax : (QMLPoly.ofMono m₂ 1).maxDeg ≤ k - j := by
            simpa [hm₂_deg] using QMLPoly.maxDeg_ofMono_le m₂ 1
          have hd2 : 2 * (D / 2) ≤ D := Nat.mul_div_le D 2
          omega
        have hcs := sosPseudo_cauchy_schwarz E (y.mul (QMLPoly.ofMono m₁ 1)) (QMLPoly.ofMono m₂ 1)
          hpdeg hqdeg
        have hpq_equiv : ((y.mul (QMLPoly.ofMono m₁ 1)).mul (QMLPoly.ofMono m₂ 1)).Equiv
            (y.mul (QMLPoly.ofMono m 1)) := by
          refine (QMLPoly.mul_assoc_equiv y (QMLPoly.ofMono m₁ 1) (QMLPoly.ofMono m₂ 1)).trans ?_
          apply QMLPoly.equiv_mul (QMLPoly.Equiv.refl y)
          intro x
          rw [QMLPoly.coeff_mul, QMLPoly.coeff_ofMono]
          change ratSum [(m₁, (1 : ℚ))] (fun mc₁ =>
            ratSum [(m₂, (1 : ℚ))] (fun mc₂ => if mc₁.1.mul mc₂.1 = x then mc₁.2 * mc₂.2 else 0)) = _
          simp only [ratSum_cons, ratSum_nil, mul_one, add_zero, hm_split, eq_comm]
        have hpp_equiv : ((y.mul (QMLPoly.ofMono m₁ 1)).mul (y.mul (QMLPoly.ofMono m₁ 1))).Equiv
            (y.mul (QMLPoly.ofMono m₁ 1)) := by
          have hm₁_sq : ((QMLPoly.ofMono m₁ 1).mul (QMLPoly.ofMono m₁ 1)).Equiv (QMLPoly.ofMono m₁ 1) := by
            intro x
            have hidem : m₁.mul m₁ = m₁ := by
              apply Monomial.ext_mem; intro v; simp [Monomial.mem_mul]
            rw [QMLPoly.coeff_mul, QMLPoly.coeff_ofMono]
            change ratSum [(m₁, (1 : ℚ))] (fun mc₁ =>
              ratSum [(m₁, (1 : ℚ))] (fun mc₂ => if mc₁.1.mul mc₂.1 = x then mc₁.2 * mc₂.2 else 0)) = _
            simp only [ratSum_cons, ratSum_nil, mul_one, add_zero, hidem, eq_comm]
          have hsw : ((y.mul (QMLPoly.ofMono m₁ 1)).mul (y.mul (QMLPoly.ofMono m₁ 1))).Equiv
              ((y.mul y).mul ((QMLPoly.ofMono m₁ 1).mul (QMLPoly.ofMono m₁ 1))) := by
            refine (QMLPoly.mul_assoc_equiv y (QMLPoly.ofMono m₁ 1) _).trans ?_
            refine (QMLPoly.equiv_mul (QMLPoly.Equiv.refl y)
              ((QMLPoly.mul_assoc_equiv _ y _).symm.trans
                (QMLPoly.equiv_mul (QMLPoly.mul_comm_equiv _ y) (QMLPoly.Equiv.refl _)))).trans ?_
            refine (QMLPoly.equiv_mul (QMLPoly.Equiv.refl y)
              (QMLPoly.mul_assoc_equiv y _ _)).trans ?_
            exact (QMLPoly.mul_assoc_equiv y y _).symm
          exact hsw.trans (QMLPoly.equiv_mul hy_idem hm₁_sq)
        rw [E.eval_eq_of_equiv hpq_equiv, E.eval_eq_of_equiv hpp_equiv, hih, zero_mul] at hcs
        nlinarith [mul_self_nonneg (E.eval (y.mul (QMLPoly.ofMono m 1)))]
  have hmul_expand : ∀ (p₀ : QMLPoly n),
      (y.mul p₀).Equiv
        (p₀.terms.foldr (fun mc acc => ((y.mul (QMLPoly.ofMono mc.1 1)).scale mc.2).add acc)
          (QMLPoly.zero n)) := by
    have hcons : ∀ (mc : Monomial n × ℚ) (rest : List (Monomial n × ℚ)),
        (QMLPoly.mk (mc :: rest)).Equiv
          (((QMLPoly.ofMono mc.1 1).scale mc.2).add (QMLPoly.mk rest)) := by
      intro mc rest m
      simp only [QMLPoly.coeff_add, QMLPoly.coeff_scale, QMLPoly.coeff_ofMono]
      unfold QMLPoly.coeff
      rw [ratSum_cons]
      by_cases h : mc.1 = m
      · subst h; simp
      · have h' : m ≠ mc.1 := fun e => h e.symm
        simp [h, h']
    intro p₀
    rcases p₀ with ⟨ts⟩
    induction ts with
    | nil =>
        intro m
        rw [QMLPoly.coeff_mul]
        simp only [ratSum_nil, QMLPoly.zero, QMLPoly.coeff]
        exact ratSum_zero_of_all (fun _ _ => rfl)
    | cons mc rest ih =>
        simp only [List.foldr_cons]
        have h1 := QMLPoly.equiv_mul (QMLPoly.Equiv.refl y) (hcons mc rest)
        have h2 := QMLPoly.mul_add_equiv y ((QMLPoly.ofMono mc.1 1).scale mc.2) ⟨rest⟩
        have h3 := QMLPoly.equiv_add (QMLPoly.mul_scale_equiv mc.2 y (QMLPoly.ofMono mc.1 1)) ih
        exact h1.trans (h2.trans h3)
  intro p hp
  rw [E.eval_eq_of_equiv (hmul_expand p)]
  have hterms : ∀ ts : List (Monomial n × ℚ),
      (∀ mc ∈ ts, mc.2 ≠ 0 → mc.1.deg + 1 ≤ 2 * (D / 2)) →
      E.eval (ts.foldr (fun mc acc => ((y.mul (QMLPoly.ofMono mc.1 1)).scale mc.2).add acc)
        (QMLPoly.zero n)) = 0 := by
    intro ts hts
    induction ts with
    | nil => simp [SoSPseudoExpectation.eval]
    | cons mc rest ih =>
        simp only [List.foldr_cons, SoSPseudoExpectation.eval, evalLinearQ_add, evalLinearQ_scale]
        have h2 := ih (fun x hx hnz => hts x (List.mem_cons_of_mem _ hx) hnz)
        simp only [SoSPseudoExpectation.eval] at h2
        by_cases hmc0 : mc.2 = 0
        · rw [hmc0, zero_mul, h2, add_zero]
        · have h1 := hmono mc.1.deg mc.1 rfl (hts mc (List.mem_cons_self ..) hmc0)
          simp only [SoSPseudoExpectation.eval] at h1
          rw [h1, h2]
          ring
  apply hterms p.terms
  intro mc hmem hnz
  exact Nat.le_trans (Nat.succ_le_succ (QMLPoly.deg_le_maxDeg_of_mem hmem hnz)) hp

/-- Linear functional expansion for multiplying `y` on the left by `p`. -/
theorem evalLinearQ_mul_ofMono_expand {n : Nat} (μ : Monomial n → ℚ) (y p : QMLPoly n) :
    evalLinearQ μ (y.mul p) =
      ratSum p.terms (fun mc => mc.2 * evalLinearQ μ (y.mul (QMLPoly.ofMono mc.1 1))) := by
  have hp_expand : (y.mul p).Equiv
      (p.terms.foldr (fun mc acc => ((y.mul (QMLPoly.ofMono mc.1 1)).scale mc.2).add acc)
        (QMLPoly.zero n)) := by
    have hcons : ∀ (mc : Monomial n × ℚ) (rest : List (Monomial n × ℚ)),
        (QMLPoly.mk (mc :: rest)).Equiv
          (((QMLPoly.ofMono mc.1 1).scale mc.2).add (QMLPoly.mk rest)) := by
      intro mc rest m
      simp only [QMLPoly.coeff_add, QMLPoly.coeff_scale, QMLPoly.coeff_ofMono]
      unfold QMLPoly.coeff
      rw [ratSum_cons]
      by_cases h : mc.1 = m
      · subst h; simp
      · have h' : m ≠ mc.1 := fun e => h e.symm
        simp [h, h']
    rcases p with ⟨ts⟩
    induction ts with
    | nil =>
        intro m
        rw [QMLPoly.coeff_mul]
        simp only [ratSum_nil, QMLPoly.zero, QMLPoly.coeff]
        exact ratSum_zero_of_all (fun _ _ => rfl)
    | cons mc rest ih =>
        simp only [List.foldr_cons]
        have h1 := QMLPoly.equiv_mul (QMLPoly.Equiv.refl y) (hcons mc rest)
        have h2 := QMLPoly.mul_add_equiv y ((QMLPoly.ofMono mc.1 1).scale mc.2) ⟨rest⟩
        have h3 := QMLPoly.equiv_add (QMLPoly.mul_scale_equiv mc.2 y (QMLPoly.ofMono mc.1 1)) ih
        exact h1.trans (h2.trans h3)
  rw [evalLinearQ_eq_of_equiv μ hp_expand]
  induction p.terms with
  | nil => simp [ratSum_nil]
  | cons mc rest ih =>
      simp only [List.foldr_cons, evalLinearQ_add, evalLinearQ_scale, ratSum_cons, ih]

private theorem condition_eval_aux {n D : Nat} {cnf : CNF n} (E : SoSPseudoExpectation D cnf)
    (y p : QMLPoly n) :
    evalLinearQ (fun m => E.eval (y.mul (QMLPoly.ofMono m 1)) / E.eval y) p =
      E.eval (y.mul p) / E.eval y := by
  unfold evalLinearQ
  have hstep :
      ratSum p.terms (fun mc => mc.2 * (E.eval (y.mul (QMLPoly.ofMono mc.1 1)) / E.eval y)) =
        ratSum p.terms (fun mc => (mc.2 * E.eval (y.mul (QMLPoly.ofMono mc.1 1))) * (E.eval y)⁻¹) :=
    ratSum_congr (fun mc _ => by rw [div_eq_mul_inv]; ring)
  rw [hstep, ratSum_mul_right, div_eq_mul_inv]
  congr 1
  exact (evalLinearQ_mul_ofMono_expand E.mono y p).symm

/-- Condition a degree-`D` `SoSPseudoExpectation` (`2 ≤ D`) on an idempotent linear polynomial
`y` (`y.maxDeg ≤ 1`, `y * y ≡ y`, `0 < E[y]`), yielding a `SoSPseudoExpectation (D - 2) cnf`. -/
def SoSPseudoExpectation.condition {n D : Nat} {cnf : CNF n} (E : SoSPseudoExpectation D cnf)
    (hD : 2 ≤ D) (y : QMLPoly n) (hy_deg : y.maxDeg ≤ 1) (hy_idem : (y.mul y).Equiv y)
    (hy_pos : 0 < E.eval y) : SoSPseudoExpectation (D - 2) cnf where
  mono m := E.eval (y.mul (QMLPoly.ofMono m 1)) / E.eval y
  norm_one := by
    rw [evalLinearQ_one]
    have heq : (y.mul (QMLPoly.ofMono (Monomial.one n) 1)).Equiv y := by
      refine (QMLPoly.equiv_mul (QMLPoly.Equiv.refl y) ?_).trans (QMLPoly.mul_one_equiv y)
      intro m; simp [QMLPoly.ofMono, QMLPoly.one]
    rw [E.eval_eq_of_equiv heq]
    exact div_self (ne_of_gt hy_pos)
  sq_nonneg q hq := by
    rw [condition_eval_aux E y (q.mul q)]
    have hsw : (y.mul (q.mul q)).Equiv ((y.mul q).mul (y.mul q)) := by
      have h1 : (y.mul (q.mul q)).Equiv ((y.mul y).mul (q.mul q)) :=
        QMLPoly.equiv_mul hy_idem.symm (QMLPoly.Equiv.refl _)
      have h2 : ((y.mul y).mul (q.mul q)).Equiv (y.mul (y.mul (q.mul q))) :=
        QMLPoly.mul_assoc_equiv y y (q.mul q)
      have h3 : (y.mul (q.mul q)).Equiv ((y.mul q).mul q) :=
        (QMLPoly.mul_assoc_equiv y q q).symm
      have h4 : ((y.mul q).mul q).Equiv (q.mul (y.mul q)) :=
        QMLPoly.mul_comm_equiv (y.mul q) q
      have h5 : (y.mul (q.mul (y.mul q))).Equiv ((y.mul q).mul (y.mul q)) :=
        (QMLPoly.mul_assoc_equiv y q (y.mul q)).symm
      exact h1.trans (h2.trans ((QMLPoly.equiv_mul (QMLPoly.Equiv.refl y) (h3.trans h4)).trans h5))
    rw [E.eval_eq_of_equiv hsw]
    have hdeg : 2 * (y.mul q).maxDeg ≤ D := by
      have hm := QMLPoly.maxDeg_mul_le y q
      omega
    exact div_nonneg (E.sq_nonneg (y.mul q) hdeg) (le_of_lt hy_pos)
  axiom_nonneg c hc r hr := by
    rw [condition_eval_aux E y ((r.mul r).mul (QMLPoly.ofClause c))]
    have hsw : (y.mul ((r.mul r).mul (QMLPoly.ofClause c))).Equiv
        (((y.mul r).mul (y.mul r)).mul (QMLPoly.ofClause c)) := by
      have h0 : (y.mul ((r.mul r).mul (QMLPoly.ofClause c))).Equiv
          ((y.mul (r.mul r)).mul (QMLPoly.ofClause c)) :=
        (QMLPoly.mul_assoc_equiv y (r.mul r) (QMLPoly.ofClause c)).symm
      have h1 : (y.mul (r.mul r)).Equiv ((y.mul y).mul (r.mul r)) :=
        QMLPoly.equiv_mul hy_idem.symm (QMLPoly.Equiv.refl _)
      have h2 : ((y.mul y).mul (r.mul r)).Equiv (y.mul (y.mul (r.mul r))) :=
        QMLPoly.mul_assoc_equiv y y (r.mul r)
      have h3 : (y.mul (r.mul r)).Equiv ((y.mul r).mul r) :=
        (QMLPoly.mul_assoc_equiv y r r).symm
      have h4 : ((y.mul r).mul r).Equiv (r.mul (y.mul r)) :=
        QMLPoly.mul_comm_equiv (y.mul r) r
      have h5 : (y.mul (r.mul (y.mul r))).Equiv ((y.mul r).mul (y.mul r)) :=
        (QMLPoly.mul_assoc_equiv y r (y.mul r)).symm
      have hrr := h1.trans (h2.trans ((QMLPoly.equiv_mul (QMLPoly.Equiv.refl y) (h3.trans h4)).trans h5))
      exact h0.trans (QMLPoly.equiv_mul hrr (QMLPoly.Equiv.refl _))
    rw [E.eval_eq_of_equiv hsw]
    have hdeg : 2 * (y.mul r).maxDeg + clauseAxDeg c ≤ D := by
      have hm := QMLPoly.maxDeg_mul_le y r
      omega
    exact div_nonneg (E.axiom_nonneg c hc (y.mul r) hdeg) (le_of_lt hy_pos)

/-- Explicit characterization of `E.condition.eval p` on any `p : QMLPoly n`. -/
theorem SoSPseudoExpectation.condition_eval {n D : Nat} {cnf : CNF n} (E : SoSPseudoExpectation D cnf)
    (hD : 2 ≤ D) (y : QMLPoly n) (hy_deg : y.maxDeg ≤ 1) (hy_idem : (y.mul y).Equiv y)
    (hy_pos : 0 < E.eval y) (p : QMLPoly n) :
    (E.condition hD y hy_deg hy_idem hy_pos).eval p = E.eval (y.mul p) / E.eval y :=
  condition_eval_aux E y p

/-- Any `SoSPseudoExpectation D cnf` restricts to a `SAPseudoExpectation d cnf` whenever `2 * d ≤ D`. -/
def sosPseudo_to_saPseudo {n D d : Nat} {cnf : CNF n} (E : SoSPseudoExpectation D cnf)
    (hd : 2 * d ≤ D) : SAPseudoExpectation d cnf where
  mono := E.mono
  norm_one := by
    rw [← evalLinearQ_ofMLPoly, ← E.norm_one]
    exact evalLinearQ_eq_of_equiv E.mono QMLPoly.ofMLPoly_one_equiv
  junta_nonneg J hJ := by
    rw [← evalLinearQ_ofMLPoly]
    have heq := (qmlPoly_junta_sq_equiv J).symm
    rw [evalLinearQ_eq_of_equiv E.mono heq]
    have hdeg : 2 * (QMLPoly.ofMLPoly J.toMLPoly).maxDeg ≤ D := by
      have hm : (QMLPoly.ofMLPoly J.toMLPoly).maxDeg ≤ J.deg :=
        Nat.le_trans (QMLPoly.maxDeg_ofMLPoly_le _) (JuntaTerm.toMLPoly_maxDeg_le _)
      omega
    exact E.sq_nonneg (QMLPoly.ofMLPoly J.toMLPoly) hdeg
  axiom_nonneg c hc J hJ := by
    rw [← evalLinearQ_ofMLPoly]
    have heq : (QMLPoly.ofMLPoly (J.toMLPoly.mul (clausePoly c))).Equiv
        (((QMLPoly.ofMLPoly J.toMLPoly).mul (QMLPoly.ofMLPoly J.toMLPoly)).mul
          (QMLPoly.ofClause c)) := by
      refine (QMLPoly.ofMLPoly_mul_equiv _ _).trans ?_
      exact QMLPoly.equiv_mul (qmlPoly_junta_sq_equiv J).symm (QMLPoly.Equiv.refl _)
    rw [evalLinearQ_eq_of_equiv E.mono heq]
    have hdeg : 2 * (QMLPoly.ofMLPoly J.toMLPoly).maxDeg + clauseAxDeg c ≤ D := by
      have hm : (QMLPoly.ofMLPoly J.toMLPoly).maxDeg ≤ J.deg :=
        Nat.le_trans (QMLPoly.maxDeg_ofMLPoly_le _) (JuntaTerm.toMLPoly_maxDeg_le _)
      omega
    exact E.axiom_nonneg c hc (QMLPoly.ofMLPoly J.toMLPoly) hdeg

/-- Nonnegativity of `E[x_v]` and `E[1 - x_v]` for any literal `l : Lit n` when `2 ≤ D`. -/
theorem SoSPseudoExpectation.eval_ofLit_nonneg {n D : Nat} {cnf : CNF n}
    (E : SoSPseudoExpectation D cnf) (hD : 2 ≤ D) (l : Lit n) :
    0 ≤ E.eval (QMLPoly.ofLit l) := by
  rw [E.eval_eq_of_equiv (QMLPoly.ofLit_mul_self_equiv l).symm]
  exact E.sq_nonneg (QMLPoly.ofLit l) (by have := QMLPoly.maxDeg_ofLit_le l; omega)

/-- Sum of positive and negative literal evaluations equals `1`: `E[x_v] + E[1 - x_v] = 1`. -/
theorem SoSPseudoExpectation.eval_pos_add_neg {n D : Nat} {cnf : CNF n}
    (E : SoSPseudoExpectation D cnf) (v : Fin n) :
    E.eval (QMLPoly.ofLit ⟨v, true⟩) + E.eval (QMLPoly.ofLit ⟨v, false⟩) = 1 := by
  have heq : ((QMLPoly.ofLit ⟨v, true⟩).add (QMLPoly.ofLit ⟨v, false⟩)).Equiv (QMLPoly.one n) := by
    refine (QMLPoly.ofMLPoly_add_equiv _ _).symm.trans ?_
    refine (QMLPoly.ofMLPoly_equiv_of_equiv (litPoly_add_negLit_equiv ⟨v, true⟩)).trans ?_
    exact QMLPoly.ofMLPoly_one_equiv
  have h := E.eval_eq_of_equiv heq
  simpa [SoSPseudoExpectation.eval, E.mono_one] using h

/-- Conditioning `E` on setting variable `v` to `false` (`E[1 - x_v] > 0`). -/
def SoSPseudoExpectation.restrictFalse {n D : Nat} {cnf : CNF n} (E : SoSPseudoExpectation D cnf)
    (hD : 2 ≤ D) (v : Fin n) (hpos : 0 < E.eval (QMLPoly.ofLit ⟨v, false⟩)) :
    SoSPseudoExpectation (D - 2) cnf :=
  E.condition hD (QMLPoly.ofLit ⟨v, false⟩) (QMLPoly.maxDeg_ofLit_le _)
    (QMLPoly.ofLit_mul_self_equiv _) hpos

/-- Conditioning `E` on setting variable `v` to `true` (`E[x_v] > 0`). -/
def SoSPseudoExpectation.restrictTrue {n D : Nat} {cnf : CNF n} (E : SoSPseudoExpectation D cnf)
    (hD : 2 ≤ D) (v : Fin n) (hpos : 0 < E.eval (QMLPoly.ofLit ⟨v, true⟩)) :
    SoSPseudoExpectation (D - 2) cnf :=
  E.condition hD (QMLPoly.ofLit ⟨v, true⟩) (QMLPoly.maxDeg_ofLit_le _)
    (QMLPoly.ofLit_mul_self_equiv _) hpos

end PNP.SumOfSquaresCoreAndDuality
