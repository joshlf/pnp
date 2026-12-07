/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ColoredPLSAndT22Core
import PNP.BoundedArithHierarchyConservativity
import PNP.TFNPBoundedArithLattice

/-!
# Tag-Free Substitution-Invariant `Σ₂ᵇ`/`Π₁ᵇ`/`Σ₁ᵇ` Normal Form & Canonical Sequences

This module builds the constructive, pure Cobham `PV₁` normal-form machinery underlying the
Krajíček–Skelley–Thapen (*JSL* 72(2):649–672, 2007) `∀Σ₁ᵇ`-witnessing theorem for Buss's bounded
arithmetic theory `T²₂` (`Σ₂ᵇ-IND`) by Colored Polynomial Local Search (`CPLS`):

1. **Pure `PV₁` Combinators, Mixed-Radix Lexicographic Packing, & Canonical Sequences:**
   - Pure `PV₁` arithmetic/Boolean helpers (`constPV1`, `maxFn`, `eqBFn`, `leBFn`, `ltBFn`,
     `predFn`, `subFn`, `addFn`, `succFn`, `bitLenFn`, `pairPoly`, `canonSeqPoly`, `seqPoly`).
   - Mixed-radix lexicographic 3-tuple packing (`lexPackNat` / `lexPackFn`) with exact unpack,
     repack, and strict stage/inner monotonicity laws.
   - Prefix sequence indexing (`seqPrefixGet` / `seqPrefixGetFn`) and substitution-invariant
     canonical sequence normalization (`seqMaxEntryFunc`, `canonSeqFunc`, `canonSeqNat`,
     `isCanonSeqFn`) with idempotence and entry-wise bit-length envelopes.
2. **Three-Layer Tag-Free Substitution-Invariant Witness/Counterexample Calculus:**
   - **Layer 1 (`Σ₁ᵇ`):** Canonical witness checker `s1CanonBool` / `s1CanonFn`, exact
     term-substitution invariance (`s1CanonBool_subst`), automatic polynomial bit-length bound
     (`s1CanonBool_bitLen_le`), and witness canonicalizer `s1Canonize`.
   - **Layer 2 (`Π₁ᵇ`):** Canonical counterexample checker `pi1CexBool` / `pi1CexFn`, exact
     substitution invariance (`pi1CexBool_subst`), and polynomial bit-length bound
     (`pi1CexBool_bitLen_le`).
   - **Layer 3 (`Σ₂ᵇ`):** Tag-free counterexample predicate `s2CexBool` / `s2CexFn` (no positional
     tags on conjunctions or sharply bounded universals), exact substitution/renaming invariance,
     witness-independent counterexample bit-length bound `s2CexBool_bitLen_le`, `Π₁ᵇ → Σ₂ᵇ`
     counterexample projection `pi1ToS2Cex`, and polynomial witness trimming `trimS2Wit`
     preserving `Cex(trim w) ⊆ Cex(w)`.
3. **Tag-Free Antecedent Disjunction & Witness Tuple Repacking (`allΓCexBool` / `repackWitFn`):**
   - Pure `PV₁` disjunction `allΓCexFn` over sequent antecedents `Γ`, choice-free finite index
     extraction (`exists_index_of_mem`, `exists_indexList_of_subset`), and monotone witness tuple
     repacking `repackWitFn` for weakening and cut rules without color retagging.

## Credits & References

- `cslib-frontier` (`Computability/Complexity/Classes/TFNP/*`) for reference `TFNP` conventions.
- J. Krajíček, A. Skelley, and N. Thapen, *NP search problems in low fragments of bounded
  arithmetic*, Journal of Symbolic Logic 72(2), 649–672 (2007).
- P. Pudlák, *On reducibility and symmetry of disjoint NP pairs*, TCS 295 (2003) / ECCC 2004.
- A. Skelley and N. Thapen, *The provably total search problems of bounded arithmetic*,
  Proc. LMS 103(1), 106–138 (2011).
- S. R. Buss and A. S. Johnson, *Propositional Proofs and Reductions between NP Search Problems*,
  Annals of Pure and Applied Logic 163(9), 1163–1182 (2012).
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Sigma2bNormalForm

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing hiding evalTermPure
  notBoolFn andBoolFn orBoolFn
  evalPV1Pure_iteFn evalPV1Pure_notBoolFn evalPV1Pure_andBoolFn evalPV1Pure_orBoolFn
open PNP.BoundedArithmeticCollapseCore
open PNP.BoundedArithHierarchyCore
open PNP.BoundedArithHierarchyWitnessing
open PNP.BoundedArithHierarchyConservativity
open PNP.KPTStudentTeacherAndT12PLS hiding succTerm predTerm bitLenTerm
  evalTerm_succTerm evalTerm_predTerm evalTerm_bitLenTerm
  pairNat fstNat sndNat fstNat_pairNat sndNat_pairNat bitLen_le_self
open PNP.TFNPBoundedArithLattice hiding evalTermPure_succTerm evalTermPure_predTerm
open PNP.ColoredPLSAndT22Core
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Lexicographic Packing, Canonical Sequences, & Tag-Free `Σ₂ᵇ`/`Π₁ᵇ` Normal Form -/

/-- Pure `PV₁` helper: constant natural number function `constPV1 k c`. -/
def constPV1 (k : Nat) : Nat → PV1Func false k
  | 0 => .zero k
  | n + 1 => .comp succFunc (fun _ => constPV1 k n)

/-- `constPV1 k c` evaluates to `c` on every input vector. -/
@[simp] theorem evalPV1Pure_constPV1 (k : Nat) : ∀ (c : Nat) (xs : Fin k → Nat),
    evalPV1Pure (constPV1 k c) xs = c
  | 0, _ => rfl
  | n + 1, xs => by
      simp only [constPV1, evalPV1Pure_comp, evalPV1Pure_succFunc, evalPV1Pure_constPV1]

/-- Pure `PV₁` helper: `maxFn f g` computing `max (f xs) (g xs)`. -/
def maxFn {k : Nat} (f g : PV1Func false k) : PV1Func false k :=
  .comp max2Func (vec2 f g)

/-- `maxFn f g` computes `max (f xs) (g xs)`. -/
@[simp] theorem evalPV1Pure_maxFn {k : Nat} (f g : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (maxFn f g) xs = max (evalPV1Pure f xs) (evalPV1Pure g xs) := by
  change evalPV1 defaultOracleFamily (maxFn f g) xs = _
  simp only [maxFn, evalPV1, evalPV1_max2Func, vec2]
  rfl

/-- Pure `PV₁` helper: `eqBFn f g` returning `1` iff `f xs = g xs`. -/
def eqBFn {k : Nat} (f g : PV1Func false k) : PV1Func false k :=
  .comp .eqB (vec2 f g)

/-- `eqBFn f g` computes `if f xs = g xs then 1 else 0`. -/
@[simp] theorem evalPV1Pure_eqBFn {k : Nat} (f g : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (eqBFn f g) xs = if evalPV1Pure f xs = evalPV1Pure g xs then 1 else 0 := by
  rw [eqBFn, evalPV1Pure_comp, evalPV1Pure_eqB]; rfl

/-- Pure `PV₁` helper: `leBFn f g` returning `1` iff `f xs ≤ g xs`. -/
def leBFn {k : Nat} (f g : PV1Func false k) : PV1Func false k :=
  .comp .leB (vec2 f g)

/-- `leBFn f g` computes `if f xs ≤ g xs then 1 else 0`. -/
@[simp] theorem evalPV1Pure_leBFn {k : Nat} (f g : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (leBFn f g) xs = if evalPV1Pure f xs ≤ evalPV1Pure g xs then 1 else 0 := by
  rw [leBFn, evalPV1Pure_comp, evalPV1Pure_leB]; rfl

/-- `iteFn c t e` evaluates to `if c xs ≠ 0 then t xs else e xs`. -/
@[simp] theorem evalPV1Pure_iteFn {k : Nat} (c t e : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (iteFn c t e) xs =
      if evalPV1Pure c xs ≠ 0 then evalPV1Pure t xs else evalPV1Pure e xs := by
  rw [BussS12Witnessing.evalPV1Pure_iteFn]
  by_cases h : evalPV1Pure c xs = 0 <;> simp [h]

/-- Pure `PV₁` helper: Boolean negation `notBoolFn f` returning `1` iff `f xs = 0`. -/
def notBoolFn {k : Nat} (f : PV1Func false k) : PV1Func false k :=
  iteFn f (.zero k) (onePV1 k)

/-- `notBoolFn f` evaluates to `if f xs = 0 then 1 else 0`. -/
@[simp] theorem evalPV1Pure_notBoolFn {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (notBoolFn f) xs = if evalPV1Pure f xs = 0 then 1 else 0 := by
  simp only [notBoolFn, evalPV1Pure_iteFn, evalPV1Pure_zero, evalPV1Pure_onePV1]
  by_cases h : evalPV1Pure f xs = 0 <;> simp [h]

/-- Pure `PV₁` helper: Boolean conjunction `andBoolFn f g` returning `1` iff `f xs ≠ 0 ∧ g xs ≠ 0`. -/
def andBoolFn {k : Nat} (f g : PV1Func false k) : PV1Func false k :=
  iteFn f (iteFn g (onePV1 k) (.zero k)) (.zero k)

/-- `andBoolFn f g` evaluates to `if f xs ≠ 0 ∧ g xs ≠ 0 then 1 else 0`. -/
@[simp] theorem evalPV1Pure_andBoolFn {k : Nat} (f g : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (andBoolFn f g) xs =
      if evalPV1Pure f xs ≠ 0 ∧ evalPV1Pure g xs ≠ 0 then 1 else 0 := by
  simp only [andBoolFn, evalPV1Pure_iteFn, evalPV1Pure_zero, evalPV1Pure_onePV1]
  by_cases hf : evalPV1Pure f xs = 0 <;> by_cases hg : evalPV1Pure g xs = 0 <;> simp [hf, hg]

/-- Pure `PV₁` helper: Boolean disjunction `orBoolFn f g` returning `1` iff `f xs ≠ 0 ∨ g xs ≠ 0`. -/
def orBoolFn {k : Nat} (f g : PV1Func false k) : PV1Func false k :=
  iteFn f (onePV1 k) (iteFn g (onePV1 k) (.zero k))

/-- `orBoolFn f g` evaluates to `if f xs ≠ 0 ∨ g xs ≠ 0 then 1 else 0`. -/
@[simp] theorem evalPV1Pure_orBoolFn {k : Nat} (f g : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (orBoolFn f g) xs =
      if evalPV1Pure f xs ≠ 0 ∨ evalPV1Pure g xs ≠ 0 then 1 else 0 := by
  simp only [orBoolFn, evalPV1Pure_iteFn, evalPV1Pure_zero, evalPV1Pure_onePV1]
  by_cases hf : evalPV1Pure f xs = 0 <;> by_cases hg : evalPV1Pure g xs = 0 <;> simp [hf, hg]

/-- Pure `PV₁` helper: strict less-than Boolean `ltBFn f g` returning `1` iff `f < g`. -/
def ltBFn {k : Nat} (f g : PV1Func false k) : PV1Func false k :=
  andBoolFn (leBFn f g) (notBoolFn (eqBFn f g))

/-- `ltBFn f g` evaluates to `if f xs < g xs then 1 else 0`. -/
@[simp] theorem evalPV1Pure_ltBFn {k : Nat} (f g : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (ltBFn f g) xs = if evalPV1Pure f xs < evalPV1Pure g xs then 1 else 0 := by
  simp only [ltBFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_notBoolFn,
    evalPV1Pure_eqBFn]
  by_cases h : evalPV1Pure f xs < evalPV1Pure g xs
  · have hle : evalPV1Pure f xs ≤ evalPV1Pure g xs := Nat.le_of_lt h
    have hne : evalPV1Pure f xs ≠ evalPV1Pure g xs := Nat.ne_of_lt h
    simp [h, hle, hne]
  · simp only [h, ↓reduceIte]
    by_cases hle : evalPV1Pure f xs ≤ evalPV1Pure g xs
    · have heq : evalPV1Pure f xs = evalPV1Pure g xs := by omega
      simp [hle, heq]
    · simp [hle]

/-- Pure `PV₁` saturating predecessor `predFn f` computing `f xs - 1`. -/
def predFn {k : Nat} (f : PV1Func false k) : PV1Func false k :=
  .comp PNP.RelativizedBoundedArithmetic.predFunc (fun _ => f)

/-- `predFn f` computes `f xs - 1`. -/
@[simp] theorem evalPV1Pure_predFn {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (predFn f) xs = evalPV1Pure f xs - 1 := by
  simp only [predFn, evalPV1Pure_comp, PNP.RelativizedBoundedArithmetic.evalPV1Pure_predFunc]

/-- Pure `PV₁` evaluation helper: `evalPV1Pure` of `t.toFunc` matches `evalTermPure`. -/
@[simp] private theorem evalPV1Pure_termToFunc' {ctx : Nat} (t : PV1Term false ctx)
    (ρ : Fin ctx → Nat) :
    evalPV1Pure t.toFunc ρ = evalTermPure ρ t :=
  evalPV1_termToFunc defaultOracleFamily ρ t

/-- Pure `PV₁` saturating subtraction `subFn a b` computing `a - b`. -/
def subFn {k : Nat} (a b : PV1Func false k) : PV1Func false k :=
  (subTerm (.app a PV1Term.var) (.app b PV1Term.var)).toFunc

/-- `subFn a b` computes exact saturating subtraction `a xs - b xs`. -/
@[simp] theorem evalPV1Pure_subFn {k : Nat} (a b : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (subFn a b) xs = evalPV1Pure a xs - evalPV1Pure b xs := by
  rw [subFn, evalPV1Pure_termToFunc', evalTermPure_subTerm]; rfl

/-- Pure `PV₁` addition `addFn a b` computing `a xs + b xs`. -/
def addFn {k : Nat} (a b : PV1Func false k) : PV1Func false k :=
  (addTerm (.app a PV1Term.var) (.app b PV1Term.var)).toFunc

/-- `addFn a b` computes exact addition `a xs + b xs`. -/
@[simp] theorem evalPV1Pure_addFn {k : Nat} (a b : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (addFn a b) xs = evalPV1Pure a xs + evalPV1Pure b xs := by
  rw [addFn, evalPV1Pure_termToFunc']
  exact evalTermPure_addTerm xs (.app a PV1Term.var) (.app b PV1Term.var)

/-- Pure `PV₁` successor `succFn f` computing `f xs + 1`. -/
def succFn {k : Nat} (f : PV1Func false k) : PV1Func false k :=
  .comp succFunc (fun _ => f)

/-- `succFn f` computes `f xs + 1`. -/
@[simp] theorem evalPV1Pure_succFn {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (succFn f) xs = evalPV1Pure f xs + 1 := by
  simp only [succFn, evalPV1Pure_comp, evalPV1Pure_succFunc]

/-- Pure `PV₁` bit-length `bitLenFn f` computing `bitLen (f xs)`. -/
def bitLenFn {k : Nat} (f : PV1Func false k) : PV1Func false k :=
  .comp bitLenFunc (fun _ => f)

/-- `bitLenFn f` computes `bitLen (f xs)`. -/
@[simp] theorem evalPV1Pure_bitLenFn {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (bitLenFn f) xs = bitLen (evalPV1Pure f xs) := by
  simp only [bitLenFn, evalPV1Pure_comp, evalPV1Pure_bitLenFunc]

/-- Pure `PV₁` evaluation of `padAppendPV1Func`. -/
@[simp] theorem evalPV1Pure_padAppendFn {k : Nat} (wm arr val : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (.comp padAppendPV1Func (vec3 wm arr val)) xs =
      padAppendNat (evalPV1Pure wm xs) (evalPV1Pure arr xs) (evalPV1Pure val xs) := by
  rw [evalPV1Pure_comp, evalPV1Pure_padAppendPV1Func]; rfl

/-- Pure `PV₁` evaluation of `seqGetPV1Func`. -/
@[simp] theorem evalPV1Pure_seqGetFn {k : Nat} (s idx : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (.comp seqGetPV1Func (vec2 s idx)) xs =
      seqGetNat (evalPV1Pure s xs) (evalPV1Pure idx xs) := by
  rw [evalPV1Pure_comp, evalPV1Pure_seqGetPV1Func]; rfl

/-- Pure `PV₁` evaluation of `shrFunc`. -/
@[simp] theorem evalPV1Pure_shrFn {k : Nat} (x sh : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (.comp shrFunc (vec2 x sh)) xs =
      evalPV1Pure x xs / 2 ^ evalPV1Pure sh xs := by
  rw [evalPV1Pure_comp, evalPV1Pure_shrFunc]; rfl

/-- Pure `PV₁` evaluation of `modPow2Func`. -/
@[simp] theorem evalPV1Pure_modPow2Fn {k : Nat} (x sh : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (.comp modPow2Func (vec2 x sh)) xs =
      evalPV1Pure x xs % 2 ^ evalPV1Pure sh xs := by
  rw [evalPV1Pure_comp, evalPV1Pure_modPow2Func]; rfl

private theorem maxBitLen_cons_le_poly {ctx : Nat} (ρ : Fin ctx → Nat) (v : Nat)
    (p : PolyBound) (hv : bitLen v ≤ p.eval (maxBitLen ρ)) :
    maxBitLen (consEnv v ρ) ≤ (p.max PolyBound.id).eval (maxBitLen ρ) := by
  rw [maxBitLen_consEnv]
  exact Nat.max_le.mpr ⟨Nat.le_trans hv (PolyBound.le_eval_max_left _ _ _),
    Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _) (PolyBound.le_eval_max_right _ _ _)⟩

private theorem polyBound_le_bitLen_polyBoundFunc {ctx : Nat} (p : PolyBound) (ρ : Fin ctx → Nat) :
    p.eval (maxBitLen ρ) ≤ bitLen (evalPV1Pure (polyBoundFunc (b := false) ctx p) ρ) := by
  have hpow := two_pow_le_evalPV1_polyBoundFunc defaultOracleFamily (b := false) ctx p ρ
  have hlt := lt_two_pow_bitLen (evalPV1Pure (polyBoundFunc (b := false) ctx p) ρ)
  exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (Nat.lt_of_le_of_lt hpow hlt))

private theorem le_polyBoundFunc_of_bitLen {ctx : Nat} (p : PolyBound) (ρ : Fin ctx → Nat)
    {v : Nat} (hv : bitLen v ≤ p.eval (maxBitLen ρ)) :
    v ≤ evalPV1Pure (polyBoundFunc (b := false) ctx p) ρ :=
  le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily p hv

/-- Pure `PV₁` polynomial bound `pairPoly p q` bounding `bitLen (pairNat a b)`. -/
def pairPoly (p q : PolyBound) : PolyBound :=
  ((p.max q).add (p.max q)).add (PolyBound.const 1)

/-- `pairPoly p q` dominates `2 * max a b + 1` whenever `a ≤ p.eval M` and `b ≤ q.eval M`. -/
theorem two_mul_max_le_pairPoly {a b M : Nat} {p q : PolyBound}
    (ha : a ≤ p.eval M) (hb : b ≤ q.eval M) :
    2 * max a b + 1 ≤ (pairPoly p q).eval M := by
  unfold pairPoly
  have hm : max a b ≤ (p.max q).eval M :=
    Nat.max_le.mpr ⟨Nat.le_trans ha (PolyBound.le_eval_max_left _ _ _),
      Nat.le_trans hb (PolyBound.le_eval_max_right _ _ _)⟩
  have h1 := PolyBound.le_eval_add ((p.max q).add (p.max q)) (PolyBound.const 1) M
  have h2 := PolyBound.le_eval_add (p.max q) (p.max q) M
  rw [PolyBound.eval_const] at h1
  omega

/-- `pairPoly p q` dominates `bitLen (pairNat a b)`. -/
theorem bitLen_pairNat_le_pairPoly {a b M : Nat} {p q : PolyBound}
    (ha : bitLen a ≤ p.eval M) (hb : bitLen b ≤ q.eval M) :
    bitLen (pairNat a b) ≤ (pairPoly p q).eval M :=
  pair_bitLen_poly_bound ha hb

/-- Exact polynomial bit-length envelope for canonical sequences of length `|lenT| + 1` whose
entries each have bit-length `≤ witP`. -/
def canonSeqPoly (lenP witP : PolyBound) : PolyBound :=
  pairPoly (pairPoly witP lenP) ((lenP.add (PolyBound.const 1)).mul witP)

/-- Sequence polynomial bound for `buildSeqPV1Func` using `polyBoundFunc ctx witP` as mask. -/
def seqPoly (ctx : Nat) (lenP witP : PolyBound) : PolyBound :=
  let wmPoly := lenPoly (polyBoundFunc (b := false) ctx witP)
  pairPoly (pairPoly wmPoly lenP) ((lenP.add (PolyBound.const 1)).mul wmPoly)

/-! ### Lexicographic Packing (`lexPackNat`), Prefix Indexing (`seqPrefixGet`), & `canonSeq` -/

/-- Lexicographic 3-tuple packing `((stage * 2^|wM| + w % 2^|wM|) * 2^|mM| + inner % 2^|mM|)`. -/
def lexPackNat (wMask mMask stage w inner : Nat) : Nat :=
  padAppendNat mMask (padAppendNat wMask stage w) inner

/-- Pure `PV₁` implementation of `lexPackNat`. -/
def lexPackFn {k : Nat} (wMask mMask stage w inner : PV1Func false k) : PV1Func false k :=
  .comp padAppendPV1Func (vec3 mMask (.comp padAppendPV1Func (vec3 wMask stage w)) inner)

/-- `lexPackFn` computes `lexPackNat`. -/
@[simp] theorem evalPV1Pure_lexPackFn {k : Nat} (wMask mMask stage w inner : PV1Func false k)
    (xs : Fin k → Nat) :
    evalPV1Pure (lexPackFn wMask mMask stage w inner) xs =
      lexPackNat (evalPV1Pure wMask xs) (evalPV1Pure mMask xs)
        (evalPV1Pure stage xs) (evalPV1Pure w xs) (evalPV1Pure inner xs) := by
  simp only [lexPackFn, lexPackNat, evalPV1Pure_padAppendFn]

/-- Extract the `inner` component from a `lexPackNat` node in pure `PV₁`. -/
def lexInnerFn {k : Nat} (mMask node : PV1Func false k) : PV1Func false k :=
  .comp modPow2Func (vec2 node (bitLenFn mMask))

/-- Extract the `w` component from a `lexPackNat` node in pure `PV₁`. -/
def lexWitFn {k : Nat} (wMask mMask node : PV1Func false k) : PV1Func false k :=
  .comp modPow2Func (vec2 (.comp shrFunc (vec2 node (bitLenFn mMask))) (bitLenFn wMask))

/-- Extract the `stage` component from a `lexPackNat` node in pure `PV₁`. -/
def lexStageFn {k : Nat} (wMask mMask node : PV1Func false k) : PV1Func false k :=
  .comp shrFunc (vec2 (.comp shrFunc (vec2 node (bitLenFn mMask))) (bitLenFn wMask))

/-- Round-trip unpacking of `lexPackNat` whenever `bitLen w ≤ bitLen wMask` and
`bitLen inner ≤ bitLen mMask`. -/
theorem lexPackNat_unpack {wMask mMask stage w inner : Nat}
    (hw : bitLen w ≤ bitLen wMask) (hi : bitLen inner ≤ bitLen mMask) :
    lexPackNat wMask mMask stage w inner % 2 ^ bitLen mMask = inner ∧
    (lexPackNat wMask mMask stage w inner / 2 ^ bitLen mMask) % 2 ^ bitLen wMask = w ∧
    (lexPackNat wMask mMask stage w inner / 2 ^ bitLen mMask) / 2 ^ bitLen wMask = stage := by
  unfold lexPackNat
  obtain ⟨hi1, hi2⟩ := seqGetNat_padAppend_step mMask (padAppendNat wMask stage w) inner hi
  obtain ⟨hw1, hw2⟩ := seqGetNat_padAppend_step wMask stage w hw
  exact ⟨hi1, by rw [hi2]; exact hw1, by rw [hi2]; exact hw2⟩

/-- Any packed node `n` reconstructs identically as `lexPackNat` of its unpacked components. -/
theorem lexPackNat_repack (wMask mMask n : Nat) :
    let Bm := bitLen mMask
    let Bw := bitLen wMask
    let inner := n % 2 ^ Bm
    let mid := n / 2 ^ Bm
    let w := mid % 2 ^ Bw
    let stage := mid / 2 ^ Bw
    lexPackNat wMask mMask stage w inner = n := by
  dsimp only [lexPackNat, padAppendNat]
  have hm : n % 2 ^ bitLen mMask < 2 ^ bitLen mMask := Nat.mod_lt n (Nat.two_pow_pos _)
  have hw : (n / 2 ^ bitLen mMask) % 2 ^ bitLen wMask < 2 ^ bitLen wMask :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hw]
  have h1 : (n / 2 ^ bitLen mMask / 2 ^ bitLen wMask) * 2 ^ bitLen wMask +
      (n / 2 ^ bitLen mMask) % 2 ^ bitLen wMask = n / 2 ^ bitLen mMask := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  rw [h1, Nat.mul_comm]
  exact Nat.div_add_mod n (2 ^ bitLen mMask)

/-- Strict decrease of `lexPackNat` when `stage` and `w` are fixed and `inner' < inner`. -/
theorem lexPackNat_lt_inner {wMask mMask stage w inner' inner : Nat}
    (hi : bitLen inner ≤ bitLen mMask) (hlt : inner' < inner) :
    lexPackNat wMask mMask stage w inner' < lexPackNat wMask mMask stage w inner := by
  have hi_lt : inner < 2 ^ bitLen mMask := bitLen_le_iff_lt_two_pow.mp hi
  have hi'_lt : inner' < 2 ^ bitLen mMask := Nat.lt_trans hlt hi_lt
  unfold lexPackNat padAppendNat; dsimp only
  rw [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hi'_lt]
  omega

/-- Strict decrease of `lexPackNat` whenever `stage' < stage`, regardless of `w', inner'`. -/
theorem lexPackNat_lt_stage {wMask mMask stage' stage w' w inner' inner : Nat}
    (hlt : stage' < stage) :
    lexPackNat wMask mMask stage' w' inner' < lexPackNat wMask mMask stage w inner := by
  unfold lexPackNat padAppendNat; dsimp only
  set Bw := bitLen wMask
  set Bm := bitLen mMask
  have hw'_lt : w' % 2 ^ Bw < 2 ^ Bw := Nat.mod_lt _ (Nat.two_pow_pos Bw)
  have hi'_lt : inner' % 2 ^ Bm < 2 ^ Bm := Nat.mod_lt _ (Nat.two_pow_pos Bm)
  have hmid : stage' * 2 ^ Bw + w' % 2 ^ Bw < stage * 2 ^ Bw + w % 2 ^ Bw := by
    have h1 : (stage' + 1) * 2 ^ Bw ≤ stage * 2 ^ Bw := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have h2 : (stage' * 2 ^ Bw + w' % 2 ^ Bw + 1) * 2 ^ Bm ≤
      (stage * 2 ^ Bw + w % 2 ^ Bw) * 2 ^ Bm := Nat.mul_le_mul_right _ hmid
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

/-- Prefix sequence indexing `seqPrefixGet widthMask arr j j'`. -/
def seqPrefixGet (widthMask arr j j' : Nat) : Nat :=
  let B := bitLen widthMask
  (arr / 2 ^ ((j - 1 - j') * B)) % 2 ^ B

/-- Appending `val` (of bit-length `≤ bitLen widthMask`) to a `j`-entry prefix array places `val`
at slot `j` and preserves all earlier slots `j' < j`. -/
theorem seqPrefixGet_padAppend {widthMask arr val j j' : Nat}
    (hval : bitLen val ≤ bitLen widthMask) (hj' : j' ≤ j) :
    seqPrefixGet widthMask (padAppendNat widthMask arr val) (j + 1) j' =
      if j' = j then val else seqPrefixGet widthMask arr j j' := by
  obtain ⟨hmod, hdiv⟩ := seqGetNat_padAppend_step widthMask arr val hval
  by_cases heq : j' = j
  · subst heq
    simp only [↓reduceIte, seqPrefixGet, Nat.add_sub_cancel, Nat.sub_self, Nat.zero_mul,
      Nat.pow_zero, Nat.div_one]
    exact hmod
  · simp only [heq, ↓reduceIte, seqPrefixGet]
    have hlt : j' < j := Nat.lt_of_le_of_ne hj' heq
    have hidx : (j + 1 - 1 - j') * bitLen widthMask =
        bitLen widthMask + (j - 1 - j') * bitLen widthMask := by
      have hs : j + 1 - 1 - j' = (j - 1 - j') + 1 := by omega
      rw [hs, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hidx, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdiv]

/-- At final length `j = bitLen lenMask + 1`, `seqPrefixGet` equals `seqGetNat`. -/
theorem seqPrefixGet_eq_seqGetNat (widthMask lenMask arr j' : Nat) :
    seqPrefixGet widthMask arr (bitLen lenMask + 1) j' =
      seqGetNat (pairNat (pairNat widthMask lenMask) arr) j' := by
  simp only [seqPrefixGet, seqGetNat, fstNat_pairNat, sndNat_pairNat, Nat.add_sub_cancel]

/-- Exact bit-length identity for shifted `allOnesFunc`. -/
theorem bitLen_allOnes_shr (t j : Nat) (hj1 : 1 ≤ j) (hj2 : j ≤ bitLen t + 1) :
    bitLen (evalPV1Pure allOnesFunc (fun _ => t) / 2 ^ (bitLen t + 2 - j)) = j - 1 := by
  rw [evalPV1Pure_allOnesFunc]
  set L := bitLen t
  have hdiv : (2 ^ (L + 1) - 1) / 2 ^ (L + 2 - j) = 2 ^ (j - 1) - 1 := by
    have hexp : L + 1 = (j - 1) + (L + 2 - j) := by omega
    rw [hexp, Nat.pow_add]
    set P := 2 ^ (j - 1)
    set Q := 2 ^ (L + 2 - j)
    have hP : 1 ≤ P := Nat.one_le_two_pow
    have hQ : 1 ≤ Q := Nat.one_le_two_pow
    have hrew : P * Q - 1 = Q * (P - 1) + (Q - 1) := by
      have : Q * (P - 1) + Q = P * Q := by rw [Nat.mul_comm Q, ← Nat.add_one_mul]; congr 1; omega
      omega
    rw [hrew, Nat.mul_add_div (by omega : 0 < Q), Nat.div_eq_of_lt (by omega : Q - 1 < Q),
      Nat.add_zero]
  rw [hdiv]
  rcases Nat.eq_or_lt_of_le (Nat.zero_le (j - 1)) with h0 | hpos
  · rw [← h0]; simp [bitLen]
  · have hlt : 2 ^ (j - 1) - 1 < 2 ^ (j - 1) := by have := Nat.two_pow_pos (j - 1); omega
    have hge : 2 ^ (j - 1 - 1) ≤ 2 ^ (j - 1) - 1 := by
      have h2 : 2 ^ (j - 1) = 2 * 2 ^ (j - 1 - 1) := by
        conv_lhs => rw [show j - 1 = (j - 1 - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hp : 1 ≤ 2 ^ (j - 1 - 1) := Nat.one_le_two_pow
      omega
    have hle : bitLen (2 ^ (j - 1) - 1) ≤ j - 1 := bitLen_le_iff_lt_two_pow.mpr hlt
    have hge2 : j - 1 ≤ bitLen (2 ^ (j - 1) - 1) := by
      have hpow : 2 ^ (j - 1 - 1) < 2 ^ bitLen (2 ^ (j - 1) - 1) :=
        Nat.lt_of_le_of_lt hge (lt_two_pow_bitLen _)
      have hlt2 : j - 1 - 1 < bitLen (2 ^ (j - 1) - 1) :=
        (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow
      omega
    omega

/-- Pure `PV₁` implementation of `seqPrefixGet widthMask arr j j'` for `1 ≤ j ≤ bitLen lenT + 1`. -/
def seqPrefixGetFn {k : Nat} (widthMask lenT arr j j' : PV1Func false k) : PV1Func false k :=
  let sh : PV1Func false k := subFn (addFn (bitLenFn lenT) (constPV1 k 2)) j
  let lenMask : PV1Func false k := .comp shrFunc (vec2 (.comp allOnesFunc (fun _ => lenT)) sh)
  let seq : PV1Func false k := pairFn (pairFn widthMask lenMask) arr
  .comp seqGetPV1Func (vec2 seq j')

/-- Correctness of `seqPrefixGetFn` whenever `1 ≤ j ≤ bitLen lenT + 1`. -/
theorem evalPV1Pure_seqPrefixGetFn {k : Nat} (widthMask lenT arr j j' : PV1Func false k)
    (xs : Fin k → Nat) (hj1 : 1 ≤ evalPV1Pure j xs)
    (hj2 : evalPV1Pure j xs ≤ bitLen (evalPV1Pure lenT xs) + 1) :
    evalPV1Pure (seqPrefixGetFn widthMask lenT arr j j') xs =
      seqPrefixGet (evalPV1Pure widthMask xs) (evalPV1Pure arr xs)
        (evalPV1Pure j xs) (evalPV1Pure j' xs) := by
  simp only [seqPrefixGetFn, evalPV1Pure_seqGetFn, evalPV1Pure_pairFn, evalPV1Pure_shrFn,
    evalPV1Pure_subFn, evalPV1Pure_addFn, evalPV1Pure_bitLenFn, evalPV1Pure_constPV1,
    seqGetNat, seqPrefixGet, fstNat_pairNat, sndNat_pairNat]
  have hlen : bitLen (evalPV1Pure (.comp allOnesFunc (fun _ => lenT)) xs /
      2 ^ (bitLen (evalPV1Pure lenT xs) + 2 - evalPV1Pure j xs)) = evalPV1Pure j xs - 1 := by
    rw [evalPV1Pure_comp]
    exact bitLen_allOnes_shr (evalPV1Pure lenT xs) (evalPV1Pure j xs) hj1 hj2
  rw [hlen]

/-- Pure `PV₁` maximum-entry loop `seqMaxEntryFunc : PV1Func false 2` taking `(lenT, s)` and
returning `max_{j ≤ |lenT|} (seqGetNat s j)` (always `≤ s`). -/
def seqMaxEntryFunc : PV1Func false 2 :=
  let base : PV1Func false 1 := .comp seqGetPV1Func (vec2 (.proj 0) (.zero 1))
  let step : PV1Func false 3 :=
    maxFn (.proj 1) (.comp seqGetPV1Func (vec2 (.proj 2) (bitLenFn (.proj 0))))
  -- Bound: `seqGetNat s j ≤ s`, so `.proj 1` (`s`) is an exact valid `lrn` bound!
  .lrn base step step (.proj 1)

/-- Maximum entry across slots `0 .. n` of a sequence `s`. -/
def seqMaxEntryNat (s : Nat) : Nat → Nat
  | 0 => seqGetNat s 0
  | n + 1 => max (seqMaxEntryNat s n) (seqGetNat s (n + 1))

private theorem seqGetNat_le_self (s j : Nat) : seqGetNat s j ≤ s := by
  unfold seqGetNat
  have h1 : (sndNat s / 2 ^ ((bitLen (sndNat (fstNat s)) - j) * bitLen (fstNat (fstNat s)))) %
      2 ^ bitLen (fstNat (fstNat s)) ≤ sndNat s :=
    Nat.le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)
  have h2 : sndNat s ≤ s := by
    have hb := bitLen_pairNat_eq_max (fstNat s) (sndNat s)
    -- Direct: `sndNat s ≤ s` via `sndNat` definition:
    exact sndNat_le s
  exact Nat.le_trans h1 h2

/-- `seqMaxEntryNat s n ≤ s` for all `n`. -/
theorem seqMaxEntryNat_le_self (s : Nat) : ∀ n, seqMaxEntryNat s n ≤ s
  | 0 => seqGetNat_le_self s 0
  | n + 1 => Nat.max_le.mpr ⟨seqMaxEntryNat_le_self s n, seqGetNat_le_self s (n + 1)⟩

/-- Every slot `j ≤ n` is bounded by `seqMaxEntryNat s n`. -/
theorem seqGetNat_le_seqMaxEntryNat (s : Nat) : ∀ n j, j ≤ n → seqGetNat s j ≤ seqMaxEntryNat s n
  | 0, j, hj => by rw [Nat.le_zero.mp hj]; exact Nat.le_refl _
  | n + 1, j, hj => by
      dsimp only [seqMaxEntryNat]
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact Nat.le_max_right _ _
      · exact Nat.le_trans (seqGetNat_le_seqMaxEntryNat s n j (Nat.lt_succ_iff.mp hlt))
          (Nat.le_max_left _ _)

/-- If every slot `j ≤ n` has `bitLen (seqGetNat s j) ≤ M`, then `bitLen (seqMaxEntryNat s n) ≤ M`. -/
theorem bitLen_seqMaxEntryNat_le (s M : Nat) : ∀ n,
    (∀ j ≤ n, bitLen (seqGetNat s j) ≤ M) → bitLen (seqMaxEntryNat s n) ≤ M
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
      dsimp only [seqMaxEntryNat]
      rcases Nat.le_total (seqMaxEntryNat s n) (seqGetNat s (n + 1)) with hle | hle
      · rw [Nat.max_eq_right hle]; exact h (n + 1) (Nat.le_refl _)
      · rw [Nat.max_eq_left hle]
        exact bitLen_seqMaxEntryNat_le s M n (fun j hj => h j (Nat.le_succ_of_le hj))

/-- `seqMaxEntryFunc` computes `seqMaxEntryNat s (bitLen lenT)`. -/
theorem evalPV1Pure_seqMaxEntryFunc (lenT s : Nat) :
    evalPV1Pure seqMaxEntryFunc (vec2 lenT s) = seqMaxEntryNat s (bitLen lenT) := by
  rw [show vec2 lenT s = consEnv lenT (fun _ => s) from by funext i; fin_cases i <;> rfl]
  induction lenT using Nat.strongRecOn with
  | ind x ih =>
      cases x with
      | zero =>
          simp only [seqMaxEntryFunc, evalPV1Pure_lrn, tailEnv_consEnv, consEnv_zero, evalLRN,
            bitLen_zero, seqMaxEntryNat, evalPV1Pure_seqGetFn, evalPV1Pure_proj, evalPV1Pure_zero]
      | succ m =>
          have hbl : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
          have hih := ih ((m + 1) / 2) (by omega)
          simp only [seqMaxEntryFunc, evalPV1Pure_lrn, tailEnv_consEnv, consEnv_zero, evalLRN,
            ite_self] at hih ⊢
          rw [hih]
          simp only [evalPV1Pure_maxFn, evalPV1Pure_seqGetFn, evalPV1Pure_bitLenFn,
            evalPV1Pure_proj, consEnv_zero]
          change Nat.min (max (seqMaxEntryNat s (bitLen ((m + 1) / 2))) (seqGetNat s (bitLen (m + 1)))) s = _
          rw [hbl, seqMaxEntryNat]
          exact Nat.min_eq_left (Nat.max_le.mpr ⟨seqMaxEntryNat_le_self s _, seqGetNat_le_self s _⟩)

/-- Pure `PV₁` substitution-invariant canonical sequence normalizer `canonSeqFunc : PV1Func false 2`:
given `(lenT, s)`, rebuilds `s` via `buildSeqPV1Func` using `lenT` and width mask `seqMaxEntryFunc (lenT, s)`. -/
def canonSeqFunc : PV1Func false 2 :=
  let lenTerm : PV1Func false 2 := .proj 0
  let widthMask : PV1Func false 2 := seqMaxEntryFunc
  let entryFn : PV1Func false 3 := .comp seqGetPV1Func (vec2 (.proj 2) (.proj 0))
  buildSeqPV1Func lenTerm widthMask entryFn

/-- Natural-number canonical sequence normalization `canonSeqNat lenT s`. -/
def canonSeqNat (lenT s : Nat) : Nat :=
  evalPV1Pure canonSeqFunc (vec2 lenT s)

/-- `canonSeqFunc` preserves every entry `j ≤ bitLen lenT`. -/
theorem seqGetNat_canonSeqNat (lenT s j : Nat) (hj : j ≤ bitLen lenT) :
    seqGetNat (canonSeqNat lenT s) j = seqGetNat s j := by
  unfold canonSeqNat canonSeqFunc
  have hwm : evalPV1Pure seqMaxEntryFunc (vec2 lenT s) = seqMaxEntryNat s (bitLen lenT) :=
    evalPV1Pure_seqMaxEntryFunc lenT s
  have hent : evalPV1Pure (.comp seqGetPV1Func (vec2 (.proj 2) (.proj 0)))
      (consEnv j (vec2 lenT s)) = seqGetNat s j := by
    rw [evalPV1Pure_seqGetFn]; rfl
  have hfit : bitLen (evalPV1Pure (.comp seqGetPV1Func (vec2 (.proj 2) (.proj 0)))
      (consEnv j (vec2 lenT s))) ≤ bitLen (evalPV1Pure seqMaxEntryFunc (vec2 lenT s)) := by
    rw [hent, hwm]
    exact bitLen_mono (seqGetNat_le_seqMaxEntryNat s (bitLen lenT) j hj)
  have hj' : j ≤ bitLen (evalPV1Pure (.proj 0) (vec2 lenT s)) := hj
  rw [seqGetNat_buildSeqPV1Func (.proj 0) seqMaxEntryFunc _ (vec2 lenT s) j hj' hfit, hent]

private def rawSeqArr (wm : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => f 0 % 2 ^ bitLen wm
  | m + 1 => padAppendNat wm (rawSeqArr wm f ((m + 1) / 2)) (f (bitLen (m + 1)))
termination_by n => n

private theorem bitLen_rawSeqArr_le (wm : Nat) (f : Nat → Nat) :
    ∀ cur, bitLen (rawSeqArr wm f cur) ≤ (bitLen cur + 1) * bitLen wm := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
      cases cur with
      | zero =>
          rw [rawSeqArr, bitLen_zero, Nat.zero_add, Nat.one_mul]
          exact bitLen_le_iff_lt_two_pow.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
      | succ m =>
          have hbl : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
          have hih := ih ((m + 1) / 2) (by omega)
          rw [rawSeqArr, hbl]
          have hprev : rawSeqArr wm f ((m + 1) / 2) < 2 ^ ((bitLen ((m + 1) / 2) + 1) * bitLen wm) :=
            bitLen_le_iff_lt_two_pow.mp hih
          have hmod : f (bitLen ((m + 1) / 2) + 1) % 2 ^ bitLen wm < 2 ^ bitLen wm :=
            Nat.mod_lt _ (Nat.two_pow_pos _)
          apply bitLen_le_iff_lt_two_pow.mpr
          dsimp only [padAppendNat]
          have hexp : (bitLen ((m + 1) / 2) + 1 + 1) * bitLen wm =
              (bitLen ((m + 1) / 2) + 1) * bitLen wm + bitLen wm := by
            rw [Nat.add_mul, Nat.one_mul]
          rw [hexp, Nat.pow_add]
          have h1 : (rawSeqArr wm f ((m + 1) / 2) + 1) * 2 ^ bitLen wm ≤
              2 ^ ((bitLen ((m + 1) / 2) + 1) * bitLen wm) * 2 ^ bitLen wm :=
            Nat.mul_le_mul_right _ hprev
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega

private theorem rawSeqArr_congr (wm₁ wm₂ : Nat) (f₁ f₂ : Nat → Nat) (hw : wm₁ = wm₂) :
    ∀ cur, (∀ j ≤ bitLen cur, f₁ j = f₂ j) → rawSeqArr wm₁ f₁ cur = rawSeqArr wm₂ f₂ cur := by
  subst hw
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
      intro hf
      cases cur with
      | zero => rw [rawSeqArr, rawSeqArr, hf 0 (Nat.zero_le _)]
      | succ m =>
          have hbl : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
          rw [rawSeqArr, rawSeqArr, hf (bitLen (m + 1)) (Nat.le_refl _)]
          congr 1
          exact ih ((m + 1) / 2) (by omega) (fun j hj => hf j (by omega))

private theorem evalPV1Pure_buildSeqArrLoop_eq_rawSeqArr {k : Nat}
    (widthMask : PV1Func false k) (entryFn : PV1Func false (k + 1)) (xs : Fin k → Nat) :
    ∀ cur, evalPV1Pure (buildSeqArrLoop widthMask entryFn) (consEnv cur xs) =
      rawSeqArr (evalPV1Pure widthMask xs) (fun j => evalPV1Pure entryFn (consEnv j xs)) cur := by
  intro cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
      rw [buildSeqArrLoop, evalPV1Pure_lrn, tailEnv_consEnv, consEnv_zero]
      cases cur with
      | zero =>
          rw [evalLRN, rawSeqArr, evalPV1Pure_modPow2Fn, evalPV1Pure_comp, evalPV1Pure_comp]
          have h0 : (fun i => evalPV1Pure (Fin.cases (.zero k) (fun j => .proj j) i) xs) =
              consEnv 0 xs := by
            funext i; cases i using Fin.cases <;> rfl
          rw [h0, evalPV1Pure_bitLenFunc]
      | succ m =>
          have hih := ih ((m + 1) / 2) (by omega)
          rw [buildSeqArrLoop, evalPV1Pure_lrn, tailEnv_consEnv, consEnv_zero] at hih
          rw [evalLRN, ite_self, hih, rawSeqArr]
          have hstep : evalPV1Pure
              (.comp padAppendPV1Func
                (vec3 (.comp widthMask (fun i => .proj i.succ.succ)) (.proj 1)
                  (.comp entryFn (Fin.cases (.comp bitLenFunc (fun _ => .proj 0))
                    (fun i => .proj i.succ.succ)))))
              (consEnv (m + 1) (consEnv (rawSeqArr (evalPV1Pure widthMask xs)
                (fun j => evalPV1Pure entryFn (consEnv j xs)) ((m + 1) / 2)) xs)) =
              padAppendNat (evalPV1Pure widthMask xs)
                (rawSeqArr (evalPV1Pure widthMask xs)
                  (fun j => evalPV1Pure entryFn (consEnv j xs)) ((m + 1) / 2))
                (evalPV1Pure entryFn (consEnv (bitLen (m + 1)) xs)) := by
            rw [evalPV1Pure_padAppendFn]
            have hwm_eq : evalPV1Pure (.comp widthMask (fun i => .proj i.succ.succ))
                (consEnv (m + 1) (consEnv (rawSeqArr (evalPV1Pure widthMask xs)
                  (fun j => evalPV1Pure entryFn (consEnv j xs)) ((m + 1) / 2)) xs)) =
                evalPV1Pure widthMask xs := by rw [evalPV1Pure_comp]; rfl
            have hent_eq : evalPV1Pure
                (.comp entryFn (Fin.cases (.comp bitLenFunc (fun _ => .proj 0))
                  (fun i => .proj i.succ.succ)))
                (consEnv (m + 1) (consEnv (rawSeqArr (evalPV1Pure widthMask xs)
                  (fun j => evalPV1Pure entryFn (consEnv j xs)) ((m + 1) / 2)) xs)) =
                evalPV1Pure entryFn (consEnv (bitLen (m + 1)) xs) := by
              rw [evalPV1Pure_comp]
              congr 1; funext i; cases i using Fin.cases with
              | zero => simp only [Fin.cases_zero, evalPV1Pure_comp, evalPV1Pure_bitLenFunc,
                  evalPV1Pure_proj, consEnv_zero]
              | succ _ => rfl
            rw [hwm_eq, hent_eq]; rfl
          rw [hstep]
          apply Nat.min_eq_left
          apply le_polyBoundFunc_of_bitLen
          have hlen := bitLen_rawSeqArr_le (evalPV1Pure widthMask xs)
            (fun j => evalPV1Pure entryFn (consEnv j xs)) (m + 1)
          rw [rawSeqArr] at hlen
          have hcur_le : bitLen (m + 1) ≤ maxBitLen (consEnv (m + 1) xs) := by
            rw [maxBitLen_consEnv]; exact Nat.le_max_left _ _
          have hxs_le : maxBitLen xs ≤ maxBitLen (consEnv (m + 1) xs) := by
            rw [maxBitLen_consEnv]; exact Nat.le_max_right _ _
          have hL1 : bitLen (m + 1) + 1 ≤
              (PolyBound.id.add (PolyBound.const 1)).eval (maxBitLen (consEnv (m + 1) xs)) := by
            have ha := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1)
              (maxBitLen (consEnv (m + 1) xs))
            rw [PolyBound.eval_id, PolyBound.eval_const] at ha; omega
          have hwm_bl : bitLen (evalPV1Pure widthMask xs) ≤
              (lenPoly widthMask).eval (maxBitLen (consEnv (m + 1) xs)) :=
            Nat.le_trans (pv1_poly_bitLen widthMask xs) (PolyBound.eval_mono _ hxs_le)
          have hmul : (bitLen (m + 1) + 1) * bitLen (evalPV1Pure widthMask xs) ≤
              ((PolyBound.id.add (PolyBound.const 1)).mul (lenPoly widthMask)).eval
                (maxBitLen (consEnv (m + 1) xs)) := by
            rw [PolyBound.eval_mul]; exact Nat.mul_le_mul hL1 hwm_bl
          exact Nat.le_trans hlen hmul

/-- Extensionality of `canonSeqNat`: two sequences agreeing on all indices `j ≤ bitLen lenT`
normalize to the exact same canonical code. -/
theorem canonSeqNat_eq_of_eq (lenT s₁ s₂ : Nat)
    (hget : ∀ j ≤ bitLen lenT, seqGetNat s₁ j = seqGetNat s₂ j) :
    canonSeqNat lenT s₁ = canonSeqNat lenT s₂ := by
  have hmax : seqMaxEntryNat s₁ (bitLen lenT) = seqMaxEntryNat s₂ (bitLen lenT) := by
    have hgen : ∀ n ≤ bitLen lenT, seqMaxEntryNat s₁ n = seqMaxEntryNat s₂ n := by
      intro n
      induction n with
      | zero => intro _; exact hget 0 (Nat.zero_le _)
      | succ k ih =>
          intro hk
          simp only [seqMaxEntryNat, ih (by omega), hget (k + 1) hk]
    exact hgen (bitLen lenT) (Nat.le_refl _)
  have hwm1 : evalPV1Pure seqMaxEntryFunc (vec2 lenT s₁) = seqMaxEntryNat s₂ (bitLen lenT) := by
    rw [evalPV1Pure_seqMaxEntryFunc]; exact hmax
  have hwm2 : evalPV1Pure seqMaxEntryFunc (vec2 lenT s₂) = seqMaxEntryNat s₂ (bitLen lenT) :=
    evalPV1Pure_seqMaxEntryFunc lenT s₂
  have hwm_eq : evalPV1Pure seqMaxEntryFunc (vec2 lenT s₁) =
      evalPV1Pure seqMaxEntryFunc (vec2 lenT s₂) := by rw [hwm1, hwm2]
  rw [canonSeqNat, canonSeqNat, canonSeqFunc, buildSeqPV1Func, evalPV1Pure_pairFn,
    evalPV1Pure_pairFn, evalPV1Pure_pairFn, evalPV1Pure_pairFn, evalPV1Pure_proj,
    evalPV1Pure_proj, vec2_zero]
  apply congrArg₂ pairNat
  · rw [hwm_eq]; rfl
  · rw [evalPV1Pure_comp, evalPV1Pure_comp]
    have harg1 : (fun i => evalPV1Pure (Fin.cases (.proj 0) (fun j => .proj j) i) (vec2 lenT s₁)) =
        consEnv lenT (vec2 lenT s₁) := by
      funext i; cases i using Fin.cases <;> rfl
    have harg2 : (fun i => evalPV1Pure (Fin.cases (.proj 0) (fun j => .proj j) i) (vec2 lenT s₂)) =
        consEnv lenT (vec2 lenT s₂) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [harg1, harg2, evalPV1Pure_buildSeqArrLoop_eq_rawSeqArr,
      evalPV1Pure_buildSeqArrLoop_eq_rawSeqArr]
    apply rawSeqArr_congr _ _ _ _ hwm_eq
    intro j hj
    rw [evalPV1Pure_seqGetFn, evalPV1Pure_seqGetFn]
    exact hget j hj

/-- `canonSeqNat` is idempotent: normalizing an already-normalized sequence returns it unchanged! -/
theorem canonSeqNat_idem (lenT s : Nat) :
    canonSeqNat lenT (canonSeqNat lenT s) = canonSeqNat lenT s :=
  canonSeqNat_eq_of_eq lenT (canonSeqNat lenT s) s (fun j hj => seqGetNat_canonSeqNat lenT s j hj)

/-- Bit-length bound for `canonSeqNat lenT s` purely from the bit-length of `lenT` and the entry
bit-lengths `bitLen (seqGetNat s j) ≤ M`. -/
theorem bitLen_canonSeqNat_le (lenT s M : Nat) (hM : ∀ j ≤ bitLen lenT, bitLen (seqGetNat s j) ≤ M) :
    bitLen (canonSeqNat lenT s) ≤
      2 * max (2 * max M (bitLen lenT) + 1) ((bitLen lenT + 1) * M) + 1 := by
  have hbl := bitLen_buildSeqPV1Func_le (.proj 0) seqMaxEntryFunc
    (.comp seqGetPV1Func (vec2 (.proj 2) (.proj 0))) (vec2 lenT s)
  have hwm : evalPV1Pure seqMaxEntryFunc (vec2 lenT s) = seqMaxEntryNat s (bitLen lenT) :=
    evalPV1Pure_seqMaxEntryFunc lenT s
  rw [hwm] at hbl
  change bitLen (canonSeqNat lenT s) ≤
    2 * max (2 * max (bitLen (seqMaxEntryNat s (bitLen lenT))) (bitLen lenT) + 1)
      ((bitLen lenT + 1) * bitLen (seqMaxEntryNat s (bitLen lenT))) + 1 at hbl
  have hB : bitLen (seqMaxEntryNat s (bitLen lenT)) ≤ M := bitLen_seqMaxEntryNat_le s M _ hM
  have h1 : 2 * max (bitLen (seqMaxEntryNat s (bitLen lenT))) (bitLen lenT) + 1 ≤
      2 * max M (bitLen lenT) + 1 := by
    have : max (bitLen (seqMaxEntryNat s (bitLen lenT))) (bitLen lenT) ≤ max M (bitLen lenT) :=
      Nat.max_le.mpr ⟨Nat.le_trans hB (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
    omega
  have h2 : (bitLen lenT + 1) * bitLen (seqMaxEntryNat s (bitLen lenT)) ≤ (bitLen lenT + 1) * M :=
    Nat.mul_le_mul_left _ hB
  have h3 : max (2 * max (bitLen (seqMaxEntryNat s (bitLen lenT))) (bitLen lenT) + 1)
      ((bitLen lenT + 1) * bitLen (seqMaxEntryNat s (bitLen lenT))) ≤
      max (2 * max M (bitLen lenT) + 1) ((bitLen lenT + 1) * M) :=
    Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _), Nat.le_trans h2 (Nat.le_max_right _ _)⟩
  exact Nat.le_trans hbl (by omega)

/-- Pure `PV₁` canonical-sequence predicate `isCanonSeqFn lenFn seqFn`: returns `1` iff
`seqFn = canonSeqNat lenFn seqFn`. -/
def isCanonSeqFn {k : Nat} (lenFn seqFn : PV1Func false k) : PV1Func false k :=
  eqBFn seqFn (.comp canonSeqFunc (vec2 lenFn seqFn))

/-- `isCanonSeqFn` evaluates to `1` iff `seq = canonSeqNat lenT seq`. -/
@[simp] theorem evalPV1Pure_isCanonSeqFn {k : Nat} (lenFn seqFn : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (isCanonSeqFn lenFn seqFn) xs =
      if evalPV1Pure seqFn xs = canonSeqNat (evalPV1Pure lenFn xs) (evalPV1Pure seqFn xs)
      then 1 else 0 := by
  rw [isCanonSeqFn, evalPV1Pure_eqBFn, evalPV1Pure_comp, canonSeqNat]
  have hvec : (fun j => evalPV1Pure (vec2 lenFn seqFn j) xs) =
      vec2 (evalPV1Pure lenFn xs) (evalPV1Pure seqFn xs) := by
    funext j; fin_cases j <;> rfl
  rw [hvec]

private theorem list_range_all_succ' (n : Nat) (p : Nat → Bool) :
    (List.range (n + 1)).all p = ((List.range n).all p && p n) := by
  rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]

private theorem list_range_any_succ' (n : Nat) (p : Nat → Bool) :
    (List.range (n + 1)).any p = ((List.range n).any p || p n) := by
  rw [List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]

private theorem evalLRN_andBool_spec' (P : Nat → Bool) (base : Nat) (step : Nat → Nat → Nat)
    (hBase : base = if P 0 then 1 else 0)
    (hStep : ∀ m prev, step (m + 1) prev =
      if prev ≠ 0 ∧ (if P (bitLen (m + 1)) then 1 else 0) ≠ 0 then 1 else 0) :
    ∀ x : Nat,
      evalLRN base step step (fun _ => 1) x =
        if (List.range (bitLen x + 1)).all P then 1 else 0 := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
      cases x with
      | zero => rw [evalLRN, bitLen_zero]; simpa using hBase
      | succ m =>
          have hbl : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
          have hih := ih ((m + 1) / 2) (by omega)
          rw [evalLRN, ite_self, hStep, hih, hbl]
          conv_rhs => rw [list_range_all_succ']
          have haux : ∀ (a b : Bool),
              (if (if a = true then 1 else 0) ≠ 0 ∧ (if b = true then 1 else 0) ≠ 0 then 1 else 0).min 1 =
                if (a && b) = true then 1 else 0 := by intro a b; cases a <;> cases b <;> rfl
          exact haux _ _

private theorem evalLRN_orBool_spec' (P : Nat → Bool) (base : Nat) (step : Nat → Nat → Nat)
    (hBase : base = if P 0 then 1 else 0)
    (hStep : ∀ m prev, step (m + 1) prev =
      if prev ≠ 0 ∨ (if P (bitLen (m + 1)) then 1 else 0) ≠ 0 then 1 else 0) :
    ∀ x : Nat,
      evalLRN base step step (fun _ => 1) x =
        if (List.range (bitLen x + 1)).any P then 1 else 0 := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
      cases x with
      | zero => rw [evalLRN, bitLen_zero]; simpa using hBase
      | succ m =>
          have hbl : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
          have hih := ih ((m + 1) / 2) (by omega)
          rw [evalLRN, ite_self, hStep, hih, hbl]
          conv_rhs => rw [list_range_any_succ']
          have haux : ∀ (a b : Bool),
              (if (if a = true then 1 else 0) ≠ 0 ∨ (if b = true then 1 else 0) ≠ 0 then 1 else 0).min 1 =
                if (a || b) = true then 1 else 0 := by intro a b; cases a <;> cases b <;> rfl
          exact haux _ _

/-- Pure `PV₁` canonical pair-encoding predicate `isPairFn f`: returns `1` iff
`f xs = pairNat (fstNat (f xs)) (sndNat (f xs))`. -/
def isPairFn {k : Nat} (f : PV1Func false k) : PV1Func false k :=
  eqBFn f (pairFn (fstFn f) (sndFn f))

/-- `isPairFn f` evaluates to `1` iff `f xs = pairNat (fstNat (f xs)) (sndNat (f xs))`. -/
@[simp] theorem evalPV1Pure_isPairFn {k : Nat} (f : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (isPairFn f) xs =
      if evalPV1Pure f xs = pairNat (fstNat (evalPV1Pure f xs)) (sndNat (evalPV1Pure f xs))
      then 1 else 0 := by
  simp only [isPairFn, evalPV1Pure_eqBFn, evalPV1Pure_pairFn, evalPV1Pure_fstFn, evalPV1Pure_sndFn]

private theorem ite_and_bool (a b : Bool) :
    (if (if a = true then 1 else 0) ≠ 0 ∧ (if b = true then 1 else 0) ≠ 0 then 1 else 0) =
      if (a && b) = true then 1 else 0 := by
  cases a <;> cases b <;> rfl

private theorem ite_or_bool (a b : Bool) :
    (if (if a = true then 1 else 0) ≠ 0 ∨ (if b = true then 1 else 0) ≠ 0 then 1 else 0) =
      if (a || b) = true then 1 else 0 := by
  cases a <;> cases b <;> rfl

private theorem ite_and_prop_bool (P : Prop) [Decidable P] (b : Bool) :
    (if (if P then 1 else 0) ≠ 0 ∧ (if b = true then 1 else 0) ≠ 0 then 1 else 0) =
      if (decide P && b) = true then 1 else 0 := by
  by_cases h : P <;> cases b <;> simp [h]

private theorem ite_and_prop_prop (P Q : Prop) [Decidable P] [Decidable Q] :
    (if (if P then 1 else 0) ≠ 0 ∧ (if Q then 1 else 0) ≠ 0 then 1 else 0) =
      if (decide P && decide Q) = true then 1 else 0 := by
  by_cases h1 : P <;> by_cases h2 : Q <;> simp [h1, h2]

private theorem ite_and_prop_not_bool (P : Prop) [Decidable P] (b : Bool) :
    (if (if P then 1 else 0) ≠ 0 ∧ (if (if b = true then 1 else 0) = 0 then 1 else 0) ≠ 0
      then 1 else 0) = if (decide P && !b) = true then 1 else 0 := by
  by_cases h : P <;> cases b <;> simp [h]

private theorem ite_and_prop_not_prop (P Q : Prop) [Decidable P] [Decidable Q] :
    (if (if P then 1 else 0) ≠ 0 ∧ (if (if Q then 1 else 0) = 0 then 1 else 0) ≠ 0
      then 1 else 0) = if (decide P && decide (¬ Q)) = true then 1 else 0 := by
  by_cases h1 : P <;> by_cases h2 : Q <;> simp [h1, h2]

private theorem evalSigma0b_subst' {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (ρ : Fin c₂ → Nat) (φ : BussForm c₁) :
    evalSigma0b ρ (φ.subst σ) = evalSigma0b (fun i => evalTermPure ρ (σ i)) φ :=
  evalSigma0b_subst σ ρ φ

private theorem env_cons_fst {ctx : Nat} (w : Nat) (ρ : Fin ctx → Nat) :
    (fun i => evalPV1Pure (Fin.cases (fstFn (.proj 0)) (fun j => .proj j.succ) i) (consEnv w ρ)) =
      consEnv (fstNat w) ρ := by
  funext i; cases i using Fin.cases with
  | zero => exact evalPV1Pure_fstFn (.proj 0) (consEnv w ρ)
  | succ _ => rfl

private theorem env_cons_snd {ctx : Nat} (w : Nat) (ρ : Fin ctx → Nat) :
    (fun i => evalPV1Pure (Fin.cases (sndFn (.proj 0)) (fun j => .proj j.succ) i) (consEnv w ρ)) =
      consEnv (sndNat w) ρ := by
  funext i; cases i using Fin.cases with
  | zero => exact evalPV1Pure_sndFn (.proj 0) (consEnv w ρ)
  | succ _ => rfl

private theorem env_cons_snd_fst {ctx : Nat} (w : Nat) (ρ : Fin ctx → Nat) :
    (fun i => evalPV1Pure
      (Fin.cases (sndFn (.proj 0)) (Fin.cases (fstFn (.proj 0)) (fun j => .proj j.succ)) i)
      (consEnv w ρ)) = consEnv (sndNat w) (consEnv (fstNat w) ρ) := by
  funext i; cases i using Fin.cases with
  | zero => exact evalPV1Pure_sndFn (.proj 0) (consEnv w ρ)
  | succ q => cases q using Fin.cases with
    | zero => exact evalPV1Pure_fstFn (.proj 0) (consEnv w ρ)
    | succ _ => rfl

/-! ### Layer 1: Substitution-Invariant Canonical `Σ₁ᵇ` Witnesses (`s1CanonBool` / `s1CanonFn`) -/

/-- Exact polynomial bit-length envelope `s1CanonPoly φ` for canonical `Σ₁ᵇ` witnesses. -/
def s1CanonPoly : ∀ {ctx : Nat}, BussForm ctx → PolyBound
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ | _, .neg _ | _, .allB _ _ => PolyBound.const 0
  | _, .conj φ ψ => pairPoly (s1CanonPoly φ) (s1CanonPoly ψ)
  | _, .disj φ ψ => pairPoly (PolyBound.const 1) ((s1CanonPoly φ).max (s1CanonPoly ψ))
  | _, .impl _ ψ => pairPoly (PolyBound.const 1) (s1CanonPoly ψ)
  | _, .exB t φ | _, .exSharp t φ =>
      let envP := (lenPoly t.toFunc).max PolyBound.id
      pairPoly (lenPoly t.toFunc) ((s1CanonPoly φ).comp envP)
  | _, .allSharp t φ =>
      let envP := (lenPoly t.toFunc).max PolyBound.id
      canonSeqPoly (lenPoly t.toFunc) ((s1CanonPoly φ).comp envP)

/-- Substitution-invariant canonical `Σ₁ᵇ` witness predicate `s1CanonBool ρ w φ`: requires exact
`0` on atoms/negations, `fstNat w ∈ {0, 1}` on `disj`/`impl`, and `w = canonSeqNat (t ρ) w` on
`allSharp` so EVERY valid witness automatically satisfies `bitLen w ≤ (s1CanonPoly φ).eval (maxBitLen ρ)`
with ZERO `polyBoundFunc`! -/
def s1CanonBool : ∀ {ctx : Nat}, (Fin ctx → Nat) → Nat → BussForm ctx → Bool
  | _, _, _, .bot | _, _, _, .allB _ _ => false
  | _, _, w, .top => decide (w = 0)
  | _, ρ, w, .eq t₁ t₂ => decide (w = 0) && decide (evalTermPure ρ t₁ = evalTermPure ρ t₂)
  | _, ρ, w, .le t₁ t₂ => decide (w = 0) && decide (evalTermPure ρ t₁ ≤ evalTermPure ρ t₂)
  | _, ρ, w, .neg φ => decide (w = 0) && !(evalSigma0b ρ φ)
  | _, ρ, w, .conj φ ψ =>
      decide (w = pairNat (fstNat w) (sndNat w)) &&
        (s1CanonBool ρ (fstNat w) φ && s1CanonBool ρ (sndNat w) ψ)
  | _, ρ, w, .disj φ ψ =>
      decide (w = pairNat (fstNat w) (sndNat w)) &&
        (if fstNat w = 0 then s1CanonBool ρ (sndNat w) φ
         else decide (fstNat w = 1) && s1CanonBool ρ (sndNat w) ψ)
  | _, ρ, w, .impl φ ψ =>
      decide (w = pairNat (fstNat w) (sndNat w)) &&
        (if fstNat w = 0 then decide (sndNat w = 0) && !(evalSigma0b ρ φ)
         else decide (fstNat w = 1) && s1CanonBool ρ (sndNat w) ψ)
  | _, ρ, w, .exB t φ =>
      decide (w = pairNat (fstNat w) (sndNat w)) &&
        (decide (fstNat w ≤ evalTermPure ρ t) && s1CanonBool (consEnv (fstNat w) ρ) (sndNat w) φ)
  | _, ρ, w, .exSharp t φ =>
      decide (w = pairNat (fstNat w) (sndNat w)) &&
        (decide (fstNat w ≤ bitLen (evalTermPure ρ t)) &&
          s1CanonBool (consEnv (fstNat w) ρ) (sndNat w) φ)
  | _, ρ, w, .allSharp t φ =>
      decide (w = canonSeqNat (evalTermPure ρ t) w) &&
        (List.range (bitLen (evalTermPure ρ t) + 1)).all (fun j =>
          s1CanonBool (consEnv j ρ) (seqGetNat w j) φ)

/-- Pure `PV₁` compiler `s1CanonFn φ : PV1Func false (ctx + 1)` computing `if s1CanonBool ρ w φ
then 1 else 0`. -/
def s1CanonFn : ∀ {ctx : Nat}, BussForm ctx → PV1Func false (ctx + 1)
  | ctx, .bot | ctx, .allB _ _ => .zero (ctx + 1)
  | ctx, .top => eqBFn (.proj 0) (.zero (ctx + 1))
  | _, .eq t₁ t₂ =>
      andBoolFn (eqBFn (.proj 0) (.zero _))
        (eqBFn (.comp t₁.toFunc (fun i => .proj i.succ)) (.comp t₂.toFunc (fun i => .proj i.succ)))
  | _, .le t₁ t₂ =>
      andBoolFn (eqBFn (.proj 0) (.zero _))
        (leBFn (.comp t₁.toFunc (fun i => .proj i.succ)) (.comp t₂.toFunc (fun i => .proj i.succ)))
  | _, .neg φ =>
      andBoolFn (eqBFn (.proj 0) (.zero _)) (notBoolFn (.comp (sigma0bFunc φ) (fun i => .proj i.succ)))
  | _, .conj φ ψ =>
      andBoolFn (isPairFn (.proj 0))
        (andBoolFn
          (.comp (s1CanonFn φ) (Fin.cases (fstFn (.proj 0)) (fun i => .proj i.succ)))
          (.comp (s1CanonFn ψ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ))))
  | _, .disj φ ψ =>
      andBoolFn (isPairFn (.proj 0))
        (iteFn (eqBFn (fstFn (.proj 0)) (.zero _))
          (.comp (s1CanonFn φ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ)))
          (andBoolFn (eqBFn (fstFn (.proj 0)) (onePV1 _))
            (.comp (s1CanonFn ψ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ)))))
  | _, .impl φ ψ =>
      andBoolFn (isPairFn (.proj 0))
        (iteFn (eqBFn (fstFn (.proj 0)) (.zero _))
          (andBoolFn (eqBFn (sndFn (.proj 0)) (.zero _))
            (notBoolFn (.comp (sigma0bFunc φ) (fun i => .proj i.succ))))
          (andBoolFn (eqBFn (fstFn (.proj 0)) (onePV1 _))
            (.comp (s1CanonFn ψ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ)))))
  | _, .exB t φ =>
      let jFn := fstFn (.proj 0)
      let vFn := sndFn (.proj 0)
      let tFn := .comp t.toFunc (fun i => .proj i.succ)
      andBoolFn (isPairFn (.proj 0))
        (andBoolFn (leBFn jFn tFn)
          (.comp (s1CanonFn φ) (Fin.cases vFn (Fin.cases jFn (fun i => .proj i.succ)))))
  | _, .exSharp t φ =>
      let jFn := fstFn (.proj 0)
      let vFn := sndFn (.proj 0)
      let tLenFn := bitLenFn (.comp t.toFunc (fun i => .proj i.succ))
      andBoolFn (isPairFn (.proj 0))
        (andBoolFn (leBFn jFn tLenFn)
          (.comp (s1CanonFn φ) (Fin.cases vFn (Fin.cases jFn (fun i => .proj i.succ)))))
  | ctx, .allSharp t φ =>
      let chk := s1CanonFn φ
      let base := .comp chk
        (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 0) (.zero (ctx + 1))))
          (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ)))
      let jCur := bitLenFn (.proj 0)
      let step := andBoolFn (.proj 1)
        (.comp chk
          (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 2) jCur))
            (Fin.cases jCur (fun i => .proj i.succ.succ.succ))))
      let allLoop := .comp (.lrn base step step (onePV1 (ctx + 2)))
        (Fin.cases (.comp t.toFunc (fun i => .proj i.succ)) (fun i => .proj i))
      andBoolFn (isCanonSeqFn (.comp t.toFunc (fun i => .proj i.succ)) (.proj 0)) allLoop

/-- `s1CanonFn φ` computes `if s1CanonBool ρ w φ then 1 else 0` for every `Σ₁ᵇ` formula `φ`. -/
theorem evalPV1Pure_s1CanonFn : ∀ {ctx : Nat} (φ : BussForm ctx),
    IsSigma1b φ = true → ∀ (ρ : Fin ctx → Nat) (w : Nat),
      evalPV1Pure (s1CanonFn φ) (consEnv w ρ) = if s1CanonBool ρ w φ then 1 else 0
  | _, .bot, _, _, _ => rfl
  | _, .top, _, _, w => by
      simp only [s1CanonFn, s1CanonBool, evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero,
        evalPV1Pure_zero]
      by_cases h : w = 0 <;> simp [h]
  | _, .eq t₁ t₂, _, ρ, w => by
      simp only [s1CanonFn, s1CanonBool, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_proj,
        consEnv_zero, evalPV1Pure_zero, evalPV1Pure_comp]
      change (if (if w = 0 then 1 else 0) ≠ 0 ∧
          (if evalPV1Pure t₁.toFunc ρ = evalPV1Pure t₂.toFunc ρ then 1 else 0) ≠ 0 then 1 else 0) = _
      simp only [evalPV1Pure_termToFunc']
      exact ite_and_prop_prop _ _
  | _, .le t₁ t₂, _, ρ, w => by
      simp only [s1CanonFn, s1CanonBool, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_leBFn,
        evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero, evalPV1Pure_comp]
      change (if (if w = 0 then 1 else 0) ≠ 0 ∧
          (if evalPV1Pure t₁.toFunc ρ ≤ evalPV1Pure t₂.toFunc ρ then 1 else 0) ≠ 0 then 1 else 0) = _
      simp only [evalPV1Pure_termToFunc']
      exact ite_and_prop_prop _ _
  | _, .neg φ, h0, ρ, w => by
      dsimp only [s1CanonFn, s1CanonBool]
      simp only [evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_notBoolFn,
        evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero, evalPV1Pure_comp]
      have h0s : evalPV1Pure (sigma0bFunc φ) (fun i => consEnv w ρ i.succ) =
          if evalSigma0b ρ φ = true then 1 else 0 := evalPV1Pure_sigma0bFunc φ h0 ρ
      simp only [h0s]
      exact ite_and_prop_not_bool _ _
  | _, .conj φ ψ, h1, ρ, w => by
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      dsimp only [s1CanonFn, s1CanonBool]
      simp only [evalPV1Pure_andBoolFn, evalPV1Pure_isPairFn, evalPV1Pure_proj, consEnv_zero,
        evalPV1Pure_comp, env_cons_fst, env_cons_snd,
        evalPV1Pure_s1CanonFn φ h1.1, evalPV1Pure_s1CanonFn ψ h1.2]
      rw [ite_and_bool]; exact ite_and_prop_bool _ _
  | _, .disj φ ψ, h1, ρ, w => by
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      dsimp only [s1CanonFn, s1CanonBool]
      simp only [evalPV1Pure_andBoolFn, evalPV1Pure_isPairFn, evalPV1Pure_iteFn, evalPV1Pure_eqBFn,
        evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero, evalPV1Pure_onePV1,
        evalPV1Pure_comp, env_cons_snd, evalPV1Pure_s1CanonFn φ h1.1, evalPV1Pure_s1CanonFn ψ h1.2]
      by_cases hf : fstNat w = 0
      · simp only [hf, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true]
        exact ite_and_prop_bool _ _
      · simp only [hf, ↓reduceIte, ne_eq, not_true_eq_false]
        rw [ite_and_prop_bool]; exact ite_and_prop_bool _ _
  | _, .impl φ ψ, h1, ρ, w => by
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      dsimp only [s1CanonFn, s1CanonBool]
      simp only [evalPV1Pure_andBoolFn, evalPV1Pure_isPairFn, evalPV1Pure_iteFn, evalPV1Pure_eqBFn,
        evalPV1Pure_notBoolFn, evalPV1Pure_fstFn, evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero,
        evalPV1Pure_zero, evalPV1Pure_onePV1, evalPV1Pure_comp, env_cons_snd,
        evalPV1Pure_s1CanonFn ψ h1.2]
      have h0s : evalPV1Pure (sigma0bFunc φ) (fun i => consEnv w ρ i.succ) =
          if evalSigma0b ρ φ = true then 1 else 0 := evalPV1Pure_sigma0bFunc φ h1.1 ρ
      simp only [h0s]
      by_cases hf : fstNat w = 0
      · simp only [hf, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true]
        have hinner : (if (if sndNat w = 0 then 1 else 0) ≠ 0 ∧
            (if (if evalSigma0b ρ φ = true then 1 else 0) = 0 then 1 else 0) ≠ 0 then 1 else 0) =
            if (decide (sndNat w = 0) && !evalSigma0b ρ φ) = true then 1 else 0 :=
          ite_and_prop_not_bool _ _
        rw [hinner]; exact ite_and_prop_bool _ _
      · simp only [hf, ↓reduceIte, ne_eq, not_true_eq_false]
        rw [ite_and_prop_bool]; exact ite_and_prop_bool _ _
  | _, .exB t φ, h1, ρ, w => by
      dsimp only [s1CanonFn, s1CanonBool]
      simp only [evalPV1Pure_andBoolFn, evalPV1Pure_isPairFn, evalPV1Pure_leBFn, evalPV1Pure_fstFn,
        evalPV1Pure_proj, consEnv_zero, evalPV1Pure_comp, env_cons_snd_fst,
        evalPV1Pure_s1CanonFn φ h1]
      have ht : evalPV1Pure t.toFunc (fun i => consEnv w ρ i.succ) = evalTermPure ρ t :=
        evalPV1Pure_termToFunc' t ρ
      simp only [ht]
      rw [ite_and_prop_bool]; exact ite_and_prop_bool _ _
  | _, .exSharp t φ, h1, ρ, w => by
      dsimp only [s1CanonFn, s1CanonBool]
      simp only [evalPV1Pure_andBoolFn, evalPV1Pure_isPairFn, evalPV1Pure_leBFn, evalPV1Pure_fstFn,
        evalPV1Pure_bitLenFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_comp, env_cons_snd_fst,
        evalPV1Pure_s1CanonFn φ h1]
      have ht : evalPV1Pure t.toFunc (fun i => consEnv w ρ i.succ) = evalTermPure ρ t :=
        evalPV1Pure_termToFunc' t ρ
      simp only [ht]
      rw [ite_and_prop_bool]; exact ite_and_prop_bool _ _
  | ctx, .allSharp t φ, h1, ρ, w => by
      dsimp only [s1CanonFn, s1CanonBool]
      let chk := s1CanonFn φ
      let base : PV1Func false (ctx + 1) := .comp chk
        (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 0) (.zero (ctx + 1))))
          (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ)))
      let jCur : PV1Func false (ctx + 3) := bitLenFn (.proj 0)
      let step : PV1Func false (ctx + 3) := andBoolFn (.proj 1)
        (.comp chk
          (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 2) jCur))
            (Fin.cases jCur (fun i => .proj i.succ.succ.succ))))
      let allLoop : PV1Func false (ctx + 1) := .comp (.lrn base step step (onePV1 (ctx + 2)))
        (Fin.cases (.comp t.toFunc (fun i => .proj i.succ)) (fun i => .proj i))
      change evalPV1Pure (andBoolFn (isCanonSeqFn (.comp t.toFunc (fun i => .proj i.succ)) (.proj 0)) allLoop)
        (consEnv w ρ) = _
      rw [evalPV1Pure_andBoolFn, evalPV1Pure_isCanonSeqFn]
      have ht : evalPV1Pure (.comp t.toFunc (fun i => .proj i.succ)) (consEnv w ρ) =
          evalTermPure ρ t := evalPV1Pure_termToFunc' t ρ
      have harg : (fun i => evalPV1Pure
          (Fin.cases (.comp t.toFunc (fun j => .proj j.succ)) (fun j => .proj j) i)
          (consEnv w ρ)) = consEnv (evalTermPure ρ t) (consEnv w ρ) := by
        funext i; cases i using Fin.cases with
        | zero => exact evalPV1Pure_termToFunc' t ρ
        | succ _ => rfl
      have hloop : evalPV1Pure allLoop (consEnv w ρ) =
          if (List.range (bitLen (evalTermPure ρ t) + 1)).all
              (fun j => s1CanonBool (consEnv j ρ) (seqGetNat w j) φ) then 1 else 0 := by
        dsimp only [allLoop]
        rw [evalPV1Pure_comp, harg, evalPV1Pure_lrn, tailEnv_consEnv, consEnv_zero]
        apply evalLRN_andBool_spec' (fun j => s1CanonBool (consEnv j ρ) (seqGetNat w j) φ)
        · dsimp only [base, chk]; rw [evalPV1Pure_comp]
          have hb : (fun i => evalPV1Pure
              (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 0) (.zero _)))
                (Fin.cases (.zero _) (fun j => .proj j.succ)) i) (consEnv w ρ)) =
              consEnv (seqGetNat w 0) (consEnv 0 ρ) := by
            funext i; cases i using Fin.cases with
            | zero => simp only [Fin.cases_zero, evalPV1Pure_seqGetFn, evalPV1Pure_proj,
                evalPV1Pure_zero, consEnv_zero]
            | succ q => cases q using Fin.cases <;> rfl
          rw [hb, evalPV1Pure_s1CanonFn φ h1]
        · intro m prev
          dsimp only [step, chk, jCur]
          simp only [evalPV1Pure_andBoolFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_comp]
          have hs : (fun i => evalPV1Pure
              (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 2) (bitLenFn (.proj 0))))
                (Fin.cases (bitLenFn (.proj 0)) (fun j => .proj j.succ.succ.succ)) i)
              (consEnv (m + 1) (consEnv prev (consEnv w ρ)))) =
              consEnv (seqGetNat w (bitLen (m + 1))) (consEnv (bitLen (m + 1)) ρ) := by
            funext i; cases i using Fin.cases with
            | zero => simp only [Fin.cases_zero, evalPV1Pure_seqGetFn, evalPV1Pure_bitLenFn,
                evalPV1Pure_proj, consEnv_zero]; rfl
            | succ q => cases q using Fin.cases with
              | zero => simp only [Fin.cases_succ, Fin.cases_zero, evalPV1Pure_bitLenFn,
                  evalPV1Pure_proj, consEnv_zero]; rfl
              | succ _ => rfl
          simp only [hs, evalPV1Pure_s1CanonFn φ h1]; rfl
      simp only [evalPV1Pure_proj, consEnv_zero, ht, hloop]
      exact ite_and_prop_bool _ _
  | _, .allB _ _, h1, _, _ => by cases h1

/-- Exact term-substitution invariance of `s1CanonBool`. -/
theorem s1CanonBool_subst : ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (ρ : Fin c₂ → Nat) (w : Nat) (φ : BussForm c₁),
    s1CanonBool ρ w (φ.subst σ) = s1CanonBool (fun i => evalTermPure ρ (σ i)) w φ
  | _, _, _, _, _, .bot | _, _, _, _, _, .top | _, _, _, _, _, .allB _ _ => rfl
  | _, _, σ, ρ, _, .eq t₁ t₂ => by
      simp only [BussForm.subst, s1CanonBool, evalTermPure, evalTerm_subst]; rfl
  | _, _, σ, ρ, _, .le t₁ t₂ => by
      simp only [BussForm.subst, s1CanonBool, evalTermPure, evalTerm_subst]; rfl
  | _, _, σ, ρ, _, .neg φ => by simp only [BussForm.subst, s1CanonBool, evalSigma0b_subst']
  | _, _, σ, ρ, w, .conj φ ψ => by
      simp only [BussForm.subst, s1CanonBool, s1CanonBool_subst σ ρ _ φ, s1CanonBool_subst σ ρ _ ψ]
  | _, _, σ, ρ, w, .disj φ ψ => by
      simp only [BussForm.subst, s1CanonBool, s1CanonBool_subst σ ρ _ φ, s1CanonBool_subst σ ρ _ ψ]
  | _, _, σ, ρ, w, .impl φ ψ => by
      simp only [BussForm.subst, s1CanonBool, evalSigma0b_subst', s1CanonBool_subst σ ρ _ ψ]
  | _, _, σ, ρ, w, .exB t φ => by
      simp only [BussForm.subst, s1CanonBool, evalTermPure, evalTerm_subst,
        s1CanonBool_subst (liftSubst σ)]
      congr 1; congr 1; congr 1; funext j; cases j using Fin.cases with
      | zero => rfl
      | succ q =>
          change evalTerm defaultOracleFamily (consEnv (fstNat w) ρ) ((σ q).rename Fin.succ) = _
          simp only [evalTerm_rename]; rfl
  | _, _, σ, ρ, w, .exSharp t φ => by
      simp only [BussForm.subst, s1CanonBool, evalTermPure, evalTerm_subst,
        s1CanonBool_subst (liftSubst σ)]
      congr 1; congr 1; congr 1; funext j; cases j using Fin.cases with
      | zero => rfl
      | succ q =>
          change evalTerm defaultOracleFamily (consEnv (fstNat w) ρ) ((σ q).rename Fin.succ) = _
          simp only [evalTerm_rename]; rfl
  | _, _, σ, ρ, w, .allSharp t φ => by
      simp only [BussForm.subst, s1CanonBool, evalTermPure, evalTerm_subst]
      congr 1; apply congrArg (List.all _); funext j
      rw [s1CanonBool_subst (liftSubst σ)]
      congr 1; funext k; cases k using Fin.cases with
      | zero => rfl
      | succ q =>
          change evalTerm defaultOracleFamily (consEnv j ρ) ((σ q).rename Fin.succ) = _
          simp only [evalTerm_rename]; rfl

/-- Automatic polynomial bit-length bound for every accepted canonical `Σ₁ᵇ` witness! -/
theorem s1CanonBool_bitLen_le : ∀ {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat) (w : Nat),
    s1CanonBool ρ w φ = true → bitLen w ≤ (s1CanonPoly φ).eval (maxBitLen ρ)
  | _, .bot, _, _, h | _, .allB _ _, _, _, h => by cases h
  | _, .top, _, _, h => by simp only [s1CanonBool, decide_eq_true_eq] at h; simp [h, s1CanonPoly]
  | _, .eq _ _, _, _, h => by
      simp only [s1CanonBool, Bool.and_eq_true, decide_eq_true_eq] at h; simp [h.1, s1CanonPoly]
  | _, .le _ _, _, _, h => by
      simp only [s1CanonBool, Bool.and_eq_true, decide_eq_true_eq] at h; simp [h.1, s1CanonPoly]
  | _, .neg _, _, _, h => by
      simp only [s1CanonBool, Bool.and_eq_true, decide_eq_true_eq] at h; simp [h.1, s1CanonPoly]
  | _, .conj φ ψ, ρ, w, h => by
      simp only [s1CanonBool, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1]
      exact bitLen_pairNat_le_pairPoly (s1CanonBool_bitLen_le φ ρ _ h.2.1)
        (s1CanonBool_bitLen_le ψ ρ _ h.2.2)
  | _, .disj φ ψ, ρ, w, h => by
      simp only [s1CanonBool, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1]
      by_cases hf : fstNat w = 0
      · simp only [hf, ↓reduceIte] at h
        exact bitLen_pairNat_le_pairPoly (by simp [hf])
          (Nat.le_trans (s1CanonBool_bitLen_le φ ρ _ h.2) (PolyBound.le_eval_max_left _ _ _))
      · simp only [hf, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
        exact bitLen_pairNat_le_pairPoly (by simp [h.2.1, bitLen])
          (Nat.le_trans (s1CanonBool_bitLen_le ψ ρ _ h.2.2) (PolyBound.le_eval_max_right _ _ _))
  | _, .impl φ ψ, ρ, w, h => by
      simp only [s1CanonBool, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1]
      by_cases hf : fstNat w = 0
      · simp only [hf, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
        exact bitLen_pairNat_le_pairPoly (by simp [hf]) (by simp [h.2.1])
      · simp only [hf, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
        exact bitLen_pairNat_le_pairPoly (by simp [h.2.1, bitLen])
          (s1CanonBool_bitLen_le ψ ρ _ h.2.2)
  | _, .exB t φ, ρ, w, h => by
      simp only [s1CanonBool, Bool.and_eq_true, decide_eq_true_eq] at h
      have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc'] at ht
      have hj := Nat.le_trans (bitLen_mono h.2.1) ht
      have hmb := maxBitLen_cons_le_poly ρ (fstNat w) (lenPoly t.toFunc) hj
      have hb := Nat.le_trans (s1CanonBool_bitLen_le φ (consEnv (fstNat w) ρ) _ h.2.2)
        (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
      rw [h.1]
      exact bitLen_pairNat_le_pairPoly hj hb
  | _, .exSharp t φ, ρ, w, h => by
      simp only [s1CanonBool, Bool.and_eq_true, decide_eq_true_eq] at h
      have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc'] at ht
      have hj := Nat.le_trans (Nat.le_trans (bitLen_le_self _) h.2.1) ht
      have hmb := maxBitLen_cons_le_poly ρ (fstNat w) (lenPoly t.toFunc) hj
      have hb := Nat.le_trans (s1CanonBool_bitLen_le φ (consEnv (fstNat w) ρ) _ h.2.2)
        (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
      rw [h.1]
      exact bitLen_pairNat_le_pairPoly hj hb
  | _, .allSharp t φ, ρ, w, h => by
      simp only [s1CanonBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range] at h
      have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc'] at ht
      set M := ((s1CanonPoly φ).comp ((lenPoly t.toFunc).max PolyBound.id)).eval (maxBitLen ρ)
      have hM : ∀ j ≤ bitLen (evalTermPure ρ t), bitLen (seqGetNat w j) ≤ M := by
        intro j hj
        have hmb := maxBitLen_cons_le_poly ρ j (lenPoly t.toFunc)
          (Nat.le_trans (Nat.le_trans (bitLen_le_self j) hj) ht)
        exact Nat.le_trans (s1CanonBool_bitLen_le φ (consEnv j ρ) _ (h.2 j (Nat.lt_succ_of_le hj)))
          (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
      have hbl := bitLen_canonSeqNat_le (evalTermPure ρ t) w M hM
      rw [← h.1] at hbl
      have hhdr := two_mul_max_le_pairPoly (Nat.le_refl M) ht
      have hL1 : bitLen (evalTermPure ρ t) + 1 ≤
          ((lenPoly t.toFunc).add (PolyBound.const 1)).eval (maxBitLen ρ) := by
        have ha := PolyBound.le_eval_add (lenPoly t.toFunc) (PolyBound.const 1) (maxBitLen ρ)
        rw [PolyBound.eval_const] at ha; omega
      have harr : (bitLen (evalTermPure ρ t) + 1) * M ≤
          (((lenPoly t.toFunc).add (PolyBound.const 1)).mul
            ((s1CanonPoly φ).comp ((lenPoly t.toFunc).max PolyBound.id))).eval (maxBitLen ρ) := by
        rw [PolyBound.eval_mul]; exact Nat.mul_le_mul_right M hL1
      exact Nat.le_trans hbl (two_mul_max_le_pairPoly hhdr harr)

/-- Pure `PV₁` canonicalizer `s1Canonize φ : PV1Func false (ctx + 1)` turning any witness `w` for
`φ ∈ Σ₁ᵇ` into a canonical witness accepted by `s1CanonBool`. -/
def s1Canonize : ∀ {ctx : Nat}, BussForm ctx → PV1Func false (ctx + 1)
  | ctx, .bot | ctx, .top | ctx, .eq _ _ | ctx, .le _ _ | ctx, .neg _ | ctx, .allB _ _ =>
      .zero (ctx + 1)
  | _, .conj φ ψ =>
      pairFn
        (.comp (s1Canonize φ) (Fin.cases (fstFn (.proj 0)) (fun i => .proj i.succ)))
        (.comp (s1Canonize ψ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ)))
  | _, .disj φ ψ =>
      iteFn (eqBFn (fstFn (.proj 0)) (.zero _))
        (pairFn (.zero _) (.comp (s1Canonize φ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ))))
        (pairFn (onePV1 _) (.comp (s1Canonize ψ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ))))
  | _, .impl _ ψ =>
      iteFn (eqBFn (fstFn (.proj 0)) (.zero _))
        (pairFn (.zero _) (.zero _))
        (pairFn (onePV1 _) (.comp (s1Canonize ψ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ))))
  | _, .exB _ φ =>
      let jFn := fstFn (.proj 0)
      let vFn := sndFn (.proj 0)
      pairFn jFn (.comp (s1Canonize φ) (Fin.cases vFn (Fin.cases jFn (fun i => .proj i.succ))))
  | _, .exSharp _ φ =>
      let jFn := fstFn (.proj 0)
      let vFn := sndFn (.proj 0)
      pairFn jFn (.comp (s1Canonize φ) (Fin.cases vFn (Fin.cases jFn (fun i => .proj i.succ))))
  | ctx, .allSharp t φ =>
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let inner := (s1CanonPoly φ).comp envP
      let wm : PV1Func false (ctx + 1) := .comp (polyBoundFunc (b := false) ctx inner) (fun i => .proj i.succ)
      let lenT : PV1Func false (ctx + 1) := .comp t.toFunc (fun i => .proj i.succ)
      let entryFn : PV1Func false (ctx + 2) :=
        .comp (s1Canonize φ)
          (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 1) (.proj 0)))
            (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
      .comp canonSeqFunc (vec2 lenT (buildSeqPV1Func lenT wm entryFn))

/-! ### Layer 2: Substitution-Invariant Canonical `Π₁ᵇ` Counterexamples (`pi1CexBool` / `pi1CexFn`) -/

/-- Exact polynomial bit-length envelope `pi1CexPoly φ` for canonical `Π₁ᵇ` counterexamples. -/
def pi1CexPoly : ∀ {ctx : Nat}, BussForm ctx → PolyBound
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ | _, .exB _ _ => PolyBound.const 0
  | _, .neg φ => if IsSigma0b φ then PolyBound.const 0 else s1CanonPoly φ
  | _, .conj φ ψ => pairPoly (PolyBound.const 1) ((pi1CexPoly φ).max (pi1CexPoly ψ))
  | _, .disj φ ψ => pairPoly (pi1CexPoly φ) (pi1CexPoly ψ)
  | _, .impl φ ψ =>
      if IsSigma0b φ then pi1CexPoly ψ else pairPoly (s1CanonPoly φ) (pi1CexPoly ψ)
  | _, .allB t φ | _, .allSharp t φ =>
      let envP := (lenPoly t.toFunc).max PolyBound.id
      pairPoly (lenPoly t.toFunc) ((pi1CexPoly φ).comp envP)
  | _, .exSharp t φ =>
      let envP := (lenPoly t.toFunc).max PolyBound.id
      canonSeqPoly (lenPoly t.toFunc) ((pi1CexPoly φ).comp envP)

/-- Substitution-invariant canonical `Π₁ᵇ` counterexample predicate `pi1CexBool ρ y φ`. -/
def pi1CexBool : ∀ {ctx : Nat}, (Fin ctx → Nat) → Nat → BussForm ctx → Bool
  | _, _, y, .bot => decide (y = 0)
  | _, _, _, .top | _, _, _, .exB _ _ => false
  | _, ρ, y, .eq t₁ t₂ => decide (y = 0) && decide (evalTermPure ρ t₁ ≠ evalTermPure ρ t₂)
  | _, ρ, y, .le t₁ t₂ => decide (y = 0) && decide (¬ (evalTermPure ρ t₁ ≤ evalTermPure ρ t₂))
  | _, ρ, y, .neg φ =>
      if IsSigma0b φ then decide (y = 0) && evalSigma0b ρ φ else s1CanonBool ρ y φ
  | _, ρ, y, .conj φ ψ =>
      decide (y = pairNat (fstNat y) (sndNat y)) &&
        (if fstNat y = 0 then pi1CexBool ρ (sndNat y) φ
         else decide (fstNat y = 1) && pi1CexBool ρ (sndNat y) ψ)
  | _, ρ, y, .disj φ ψ =>
      decide (y = pairNat (fstNat y) (sndNat y)) &&
        (pi1CexBool ρ (fstNat y) φ && pi1CexBool ρ (sndNat y) ψ)
  | _, ρ, y, .impl φ ψ =>
      if IsSigma0b φ then evalSigma0b ρ φ && pi1CexBool ρ y ψ
      else
        decide (y = pairNat (fstNat y) (sndNat y)) &&
          (s1CanonBool ρ (fstNat y) φ && pi1CexBool ρ (sndNat y) ψ)
  | _, ρ, y, .allB t φ =>
      decide (y = pairNat (fstNat y) (sndNat y)) &&
        (decide (fstNat y ≤ evalTermPure ρ t) && pi1CexBool (consEnv (fstNat y) ρ) (sndNat y) φ)
  | _, ρ, y, .allSharp t φ =>
      decide (y = pairNat (fstNat y) (sndNat y)) &&
        (decide (fstNat y ≤ bitLen (evalTermPure ρ t)) &&
          pi1CexBool (consEnv (fstNat y) ρ) (sndNat y) φ)
  | _, ρ, y, .exSharp t φ =>
      decide (y = canonSeqNat (evalTermPure ρ t) y) &&
        (List.range (bitLen (evalTermPure ρ t) + 1)).all (fun j =>
          pi1CexBool (consEnv j ρ) (seqGetNat y j) φ)

/-- Pure `PV₁` compiler `pi1CexFn φ : PV1Func false (ctx + 1)` computing `if pi1CexBool ρ y φ then
1 else 0`. -/
def pi1CexFn : ∀ {ctx : Nat}, BussForm ctx → PV1Func false (ctx + 1)
  | ctx, .bot => eqBFn (.proj 0) (.zero (ctx + 1))
  | ctx, .top | ctx, .exB _ _ => .zero (ctx + 1)
  | _, .eq t₁ t₂ =>
      andBoolFn (eqBFn (.proj 0) (.zero _))
        (notBoolFn (eqBFn (.comp t₁.toFunc (fun i => .proj i.succ))
          (.comp t₂.toFunc (fun i => .proj i.succ))))
  | _, .le t₁ t₂ =>
      andBoolFn (eqBFn (.proj 0) (.zero _))
        (notBoolFn (leBFn (.comp t₁.toFunc (fun i => .proj i.succ))
          (.comp t₂.toFunc (fun i => .proj i.succ))))
  | _, .neg φ =>
      if IsSigma0b φ then
        andBoolFn (eqBFn (.proj 0) (.zero _)) (.comp (sigma0bFunc φ) (fun i => .proj i.succ))
      else s1CanonFn φ
  | _, .conj φ ψ =>
      andBoolFn (isPairFn (.proj 0))
        (iteFn (eqBFn (fstFn (.proj 0)) (.zero _))
          (.comp (pi1CexFn φ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ)))
          (andBoolFn (eqBFn (fstFn (.proj 0)) (onePV1 _))
            (.comp (pi1CexFn ψ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ)))))
  | _, .disj φ ψ =>
      andBoolFn (isPairFn (.proj 0))
        (andBoolFn
          (.comp (pi1CexFn φ) (Fin.cases (fstFn (.proj 0)) (fun i => .proj i.succ)))
          (.comp (pi1CexFn ψ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ))))
  | _, .impl φ ψ =>
      if IsSigma0b φ then
        andBoolFn (.comp (sigma0bFunc φ) (fun i => .proj i.succ)) (pi1CexFn ψ)
      else
        andBoolFn (isPairFn (.proj 0))
          (andBoolFn
            (.comp (s1CanonFn φ) (Fin.cases (fstFn (.proj 0)) (fun i => .proj i.succ)))
            (.comp (pi1CexFn ψ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ))))
  | _, .allB t φ =>
      let jFn := fstFn (.proj 0)
      let vFn := sndFn (.proj 0)
      let tFn := .comp t.toFunc (fun i => .proj i.succ)
      andBoolFn (isPairFn (.proj 0))
        (andBoolFn (leBFn jFn tFn)
          (.comp (pi1CexFn φ) (Fin.cases vFn (Fin.cases jFn (fun i => .proj i.succ)))))
  | _, .allSharp t φ =>
      let jFn := fstFn (.proj 0)
      let vFn := sndFn (.proj 0)
      let tLenFn := bitLenFn (.comp t.toFunc (fun i => .proj i.succ))
      andBoolFn (isPairFn (.proj 0))
        (andBoolFn (leBFn jFn tLenFn)
          (.comp (pi1CexFn φ) (Fin.cases vFn (Fin.cases jFn (fun i => .proj i.succ)))))
  | ctx, .exSharp t φ =>
      let chk := pi1CexFn φ
      let base := .comp chk
        (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 0) (.zero (ctx + 1))))
          (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ)))
      let jCur := bitLenFn (.proj 0)
      let step := andBoolFn (.proj 1)
        (.comp chk
          (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 2) jCur))
            (Fin.cases jCur (fun i => .proj i.succ.succ.succ))))
      let allLoop := .comp (.lrn base step step (onePV1 (ctx + 2)))
        (Fin.cases (.comp t.toFunc (fun i => .proj i.succ)) (fun i => .proj i))
      andBoolFn (isCanonSeqFn (.comp t.toFunc (fun i => .proj i.succ)) (.proj 0)) allLoop

/-- `pi1CexFn φ` computes `if pi1CexBool ρ y φ then 1 else 0` for every `Π₁ᵇ` formula `φ`. -/
theorem evalPV1Pure_pi1CexFn : ∀ {ctx : Nat} (φ : BussForm ctx),
    IsPi1b φ = true → ∀ (ρ : Fin ctx → Nat) (y : Nat),
      evalPV1Pure (pi1CexFn φ) (consEnv y ρ) = if pi1CexBool ρ y φ then 1 else 0
  | _, .bot, _, _, y => by
      simp only [pi1CexFn, pi1CexBool, evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero,
        evalPV1Pure_zero]
      by_cases h : y = 0 <;> simp [h]
  | _, .top, _, _, _ => rfl
  | _, .eq t₁ t₂, _, ρ, y => by
      simp only [pi1CexFn, pi1CexBool, evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn,
        evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero, evalPV1Pure_comp]
      change (if (if y = 0 then 1 else 0) ≠ 0 ∧
          (if (if evalPV1Pure t₁.toFunc ρ = evalPV1Pure t₂.toFunc ρ then 1 else 0) = 0 then 1 else 0) ≠ 0
        then 1 else 0) = _
      simp only [evalPV1Pure_termToFunc']
      by_cases hy : y = 0 <;> by_cases he : evalTermPure ρ t₁ = evalTermPure ρ t₂ <;> simp [hy, he]
  | _, .le t₁ t₂, _, ρ, y => by
      simp only [pi1CexFn, pi1CexBool, evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn,
        evalPV1Pure_eqBFn, evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero,
        evalPV1Pure_comp]
      change (if (if y = 0 then 1 else 0) ≠ 0 ∧
          (if (if evalPV1Pure t₁.toFunc ρ ≤ evalPV1Pure t₂.toFunc ρ then 1 else 0) = 0 then 1 else 0) ≠ 0
        then 1 else 0) = _
      simp only [evalPV1Pure_termToFunc']
      by_cases hy : y = 0 <;> by_cases hl : evalTermPure ρ t₁ ≤ evalTermPure ρ t₂ <;> simp [hy, hl]
  | _, .neg φ, h1, ρ, y => by
      cases h0 : IsSigma0b φ with
      | true =>
          simp only [pi1CexFn, pi1CexBool, h0, ↓reduceIte, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn,
            evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero, evalPV1Pure_comp]
          have h0s : evalPV1Pure (sigma0bFunc φ) (fun i => consEnv y ρ i.succ) =
              if evalSigma0b ρ φ = true then 1 else 0 := evalPV1Pure_sigma0bFunc φ h0 ρ
          simp only [h0s]; exact ite_and_prop_bool _ _
      | false =>
          simp only [pi1CexFn, pi1CexBool, h0, Bool.false_eq_true, ↓reduceIte]
          exact evalPV1Pure_s1CanonFn φ h1 ρ y
  | _, .conj φ ψ, h1, ρ, y => by
      simp only [IsPi1b, Bool.and_eq_true] at h1
      dsimp only [pi1CexFn, pi1CexBool]
      simp only [evalPV1Pure_andBoolFn, evalPV1Pure_isPairFn, evalPV1Pure_iteFn, evalPV1Pure_eqBFn,
        evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero, evalPV1Pure_onePV1,
        evalPV1Pure_comp, env_cons_snd, evalPV1Pure_pi1CexFn φ h1.1, evalPV1Pure_pi1CexFn ψ h1.2]
      by_cases hf : fstNat y = 0
      · simp only [hf, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true]
        exact ite_and_prop_bool _ _
      · simp only [hf, ↓reduceIte, ne_eq, not_true_eq_false]
        rw [ite_and_prop_bool]; exact ite_and_prop_bool _ _
  | _, .disj φ ψ, h1, ρ, y => by
      simp only [IsPi1b, Bool.and_eq_true] at h1
      dsimp only [pi1CexFn, pi1CexBool]
      simp only [evalPV1Pure_andBoolFn, evalPV1Pure_isPairFn, evalPV1Pure_proj, consEnv_zero,
        evalPV1Pure_comp, env_cons_fst, env_cons_snd,
        evalPV1Pure_pi1CexFn φ h1.1, evalPV1Pure_pi1CexFn ψ h1.2]
      rw [ite_and_bool]; exact ite_and_prop_bool _ _
  | _, .impl φ ψ, h1, ρ, y => by
      simp only [IsPi1b, Bool.and_eq_true] at h1
      cases h0 : IsSigma0b φ with
      | true =>
          simp only [pi1CexFn, pi1CexBool, h0, ↓reduceIte, evalPV1Pure_andBoolFn, evalPV1Pure_comp,
            evalPV1Pure_proj, evalPV1Pure_pi1CexFn ψ h1.2]
          have h0s : evalPV1Pure (sigma0bFunc φ) (fun i => consEnv y ρ i.succ) =
              if evalSigma0b ρ φ = true then 1 else 0 := evalPV1Pure_sigma0bFunc φ h0 ρ
          simp only [h0s]; exact ite_and_bool _ _
      | false =>
          simp only [pi1CexFn, pi1CexBool, h0, Bool.false_eq_true, ↓reduceIte,
            evalPV1Pure_andBoolFn, evalPV1Pure_isPairFn, evalPV1Pure_proj, consEnv_zero,
            evalPV1Pure_comp, env_cons_fst, env_cons_snd,
            evalPV1Pure_s1CanonFn φ h1.1, evalPV1Pure_pi1CexFn ψ h1.2]
          rw [ite_and_bool]; exact ite_and_prop_bool _ _
  | _, .allB t φ, h1, ρ, y => by
      dsimp only [pi1CexFn, pi1CexBool]
      simp only [evalPV1Pure_andBoolFn, evalPV1Pure_isPairFn, evalPV1Pure_leBFn, evalPV1Pure_fstFn,
        evalPV1Pure_proj, consEnv_zero, evalPV1Pure_comp, env_cons_snd_fst,
        evalPV1Pure_pi1CexFn φ h1]
      have ht : evalPV1Pure t.toFunc (fun i => consEnv y ρ i.succ) = evalTermPure ρ t :=
        evalPV1Pure_termToFunc' t ρ
      simp only [ht]
      rw [ite_and_prop_bool]; exact ite_and_prop_bool _ _
  | _, .allSharp t φ, h1, ρ, y => by
      dsimp only [pi1CexFn, pi1CexBool]
      simp only [evalPV1Pure_andBoolFn, evalPV1Pure_isPairFn, evalPV1Pure_leBFn, evalPV1Pure_fstFn,
        evalPV1Pure_bitLenFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_comp, env_cons_snd_fst,
        evalPV1Pure_pi1CexFn φ h1]
      have ht : evalPV1Pure t.toFunc (fun i => consEnv y ρ i.succ) = evalTermPure ρ t :=
        evalPV1Pure_termToFunc' t ρ
      simp only [ht]
      rw [ite_and_prop_bool]; exact ite_and_prop_bool _ _
  | ctx, .exSharp t φ, h1, ρ, y => by
      dsimp only [pi1CexFn, pi1CexBool]
      let chk := pi1CexFn φ
      let base : PV1Func false (ctx + 1) := .comp chk
        (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 0) (.zero (ctx + 1))))
          (Fin.cases (.zero (ctx + 1)) (fun i => .proj i.succ)))
      let jCur : PV1Func false (ctx + 3) := bitLenFn (.proj 0)
      let step : PV1Func false (ctx + 3) := andBoolFn (.proj 1)
        (.comp chk
          (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 2) jCur))
            (Fin.cases jCur (fun i => .proj i.succ.succ.succ))))
      let allLoop : PV1Func false (ctx + 1) := .comp (.lrn base step step (onePV1 (ctx + 2)))
        (Fin.cases (.comp t.toFunc (fun i => .proj i.succ)) (fun i => .proj i))
      change evalPV1Pure (andBoolFn (isCanonSeqFn (.comp t.toFunc (fun i => .proj i.succ)) (.proj 0)) allLoop)
        (consEnv y ρ) = _
      rw [evalPV1Pure_andBoolFn, evalPV1Pure_isCanonSeqFn]
      have ht : evalPV1Pure (.comp t.toFunc (fun i => .proj i.succ)) (consEnv y ρ) =
          evalTermPure ρ t := evalPV1Pure_termToFunc' t ρ
      have harg : (fun i => evalPV1Pure
          (Fin.cases (.comp t.toFunc (fun j => .proj j.succ)) (fun j => .proj j) i)
          (consEnv y ρ)) = consEnv (evalTermPure ρ t) (consEnv y ρ) := by
        funext i; cases i using Fin.cases with
        | zero => exact evalPV1Pure_termToFunc' t ρ
        | succ _ => rfl
      have hloop : evalPV1Pure allLoop (consEnv y ρ) =
          if (List.range (bitLen (evalTermPure ρ t) + 1)).all
              (fun j => pi1CexBool (consEnv j ρ) (seqGetNat y j) φ) then 1 else 0 := by
        dsimp only [allLoop]
        rw [evalPV1Pure_comp, harg, evalPV1Pure_lrn, tailEnv_consEnv, consEnv_zero]
        apply evalLRN_andBool_spec' (fun j => pi1CexBool (consEnv j ρ) (seqGetNat y j) φ)
        · dsimp only [base, chk]; rw [evalPV1Pure_comp]
          have hb : (fun i => evalPV1Pure
              (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 0) (.zero _)))
                (Fin.cases (.zero _) (fun j => .proj j.succ)) i) (consEnv y ρ)) =
              consEnv (seqGetNat y 0) (consEnv 0 ρ) := by
            funext i; cases i using Fin.cases with
            | zero => simp only [Fin.cases_zero, evalPV1Pure_seqGetFn, evalPV1Pure_proj,
                evalPV1Pure_zero, consEnv_zero]
            | succ q => cases q using Fin.cases <;> rfl
          rw [hb, evalPV1Pure_pi1CexFn φ h1]
        · intro m prev
          dsimp only [step, chk, jCur]
          simp only [evalPV1Pure_andBoolFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_comp]
          have hs : (fun i => evalPV1Pure
              (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 2) (bitLenFn (.proj 0))))
                (Fin.cases (bitLenFn (.proj 0)) (fun j => .proj j.succ.succ.succ)) i)
              (consEnv (m + 1) (consEnv prev (consEnv y ρ)))) =
              consEnv (seqGetNat y (bitLen (m + 1))) (consEnv (bitLen (m + 1)) ρ) := by
            funext i; cases i using Fin.cases with
            | zero => simp only [Fin.cases_zero, evalPV1Pure_seqGetFn, evalPV1Pure_bitLenFn,
                evalPV1Pure_proj, consEnv_zero]; rfl
            | succ q => cases q using Fin.cases with
              | zero => simp only [Fin.cases_succ, Fin.cases_zero, evalPV1Pure_bitLenFn,
                  evalPV1Pure_proj, consEnv_zero]; rfl
              | succ _ => rfl
          simp only [hs, evalPV1Pure_pi1CexFn φ h1]; rfl
      simp only [evalPV1Pure_proj, consEnv_zero, ht, hloop]
      exact ite_and_prop_bool _ _
  | _, .exB _ _, h1, _, _ => by cases h1

/-- Exact term-substitution invariance of `pi1CexBool`. -/
theorem pi1CexBool_subst : ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (ρ : Fin c₂ → Nat) (y : Nat) (φ : BussForm c₁),
    pi1CexBool ρ y (φ.subst σ) = pi1CexBool (fun i => evalTermPure ρ (σ i)) y φ
  | _, _, _, _, _, .bot | _, _, _, _, _, .top | _, _, _, _, _, .exB _ _ => rfl
  | _, _, σ, ρ, _, .eq t₁ t₂ => by
      simp only [BussForm.subst, pi1CexBool, evalTermPure, evalTerm_subst]; rfl
  | _, _, σ, ρ, _, .le t₁ t₂ => by
      simp only [BussForm.subst, pi1CexBool, evalTermPure, evalTerm_subst]; rfl
  | _, _, σ, ρ, y, .neg φ => by
      simp only [BussForm.subst, pi1CexBool, isSigma0b_subst, evalSigma0b_subst', s1CanonBool_subst]
  | _, _, σ, ρ, y, .conj φ ψ => by
      simp only [BussForm.subst, pi1CexBool, pi1CexBool_subst σ ρ _ φ, pi1CexBool_subst σ ρ _ ψ]
  | _, _, σ, ρ, y, .disj φ ψ => by
      simp only [BussForm.subst, pi1CexBool, pi1CexBool_subst σ ρ _ φ, pi1CexBool_subst σ ρ _ ψ]
  | _, _, σ, ρ, y, .impl φ ψ => by
      simp only [BussForm.subst, pi1CexBool, isSigma0b_subst, evalSigma0b_subst', s1CanonBool_subst,
        pi1CexBool_subst σ ρ _ ψ]
  | _, _, σ, ρ, y, .allB t φ => by
      simp only [BussForm.subst, pi1CexBool, evalTermPure, evalTerm_subst,
        pi1CexBool_subst (liftSubst σ)]
      congr 1; congr 1; congr 1; funext j; cases j using Fin.cases with
      | zero => rfl
      | succ q =>
          change evalTerm defaultOracleFamily (consEnv (fstNat y) ρ) ((σ q).rename Fin.succ) = _
          simp only [evalTerm_rename]; rfl
  | _, _, σ, ρ, y, .allSharp t φ => by
      simp only [BussForm.subst, pi1CexBool, evalTermPure, evalTerm_subst,
        pi1CexBool_subst (liftSubst σ)]
      congr 1; congr 1; congr 1; funext j; cases j using Fin.cases with
      | zero => rfl
      | succ q =>
          change evalTerm defaultOracleFamily (consEnv (fstNat y) ρ) ((σ q).rename Fin.succ) = _
          simp only [evalTerm_rename]; rfl
  | _, _, σ, ρ, y, .exSharp t φ => by
      simp only [BussForm.subst, pi1CexBool, evalTermPure, evalTerm_subst]
      congr 1; apply congrArg (List.all _); funext j
      rw [pi1CexBool_subst (liftSubst σ)]
      congr 1; funext k; cases k using Fin.cases with
      | zero => rfl
      | succ q =>
          change evalTerm defaultOracleFamily (consEnv j ρ) ((σ q).rename Fin.succ) = _
          simp only [evalTerm_rename]; rfl

/-- Automatic polynomial bit-length bound for every accepted canonical `Π₁ᵇ` counterexample! -/
theorem pi1CexBool_bitLen_le : ∀ {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat) (y : Nat),
    pi1CexBool ρ y φ = true → bitLen y ≤ (pi1CexPoly φ).eval (maxBitLen ρ)
  | _, .bot, _, _, h => by simp only [pi1CexBool, decide_eq_true_eq] at h; simp [h, pi1CexPoly]
  | _, .top, _, _, h | _, .exB _ _, _, _, h => by cases h
  | _, .eq _ _, _, _, h => by
      simp only [pi1CexBool, Bool.and_eq_true, decide_eq_true_eq] at h; simp [h.1, pi1CexPoly]
  | _, .le _ _, _, _, h => by
      simp only [pi1CexBool, Bool.and_eq_true, decide_eq_true_eq] at h; simp [h.1, pi1CexPoly]
  | _, .neg φ, ρ, y, h => by
      simp only [pi1CexBool, pi1CexPoly] at h ⊢
      cases h0 : IsSigma0b φ with
      | true =>
          simp only [h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; simp [h.1]
      | false =>
          simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact s1CanonBool_bitLen_le φ ρ y h
  | _, .conj φ ψ, ρ, y, h => by
      simp only [pi1CexBool, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1]
      by_cases hf : fstNat y = 0
      · simp only [hf, ↓reduceIte] at h
        exact bitLen_pairNat_le_pairPoly (by simp [hf])
          (Nat.le_trans (pi1CexBool_bitLen_le φ ρ _ h.2) (PolyBound.le_eval_max_left _ _ _))
      · simp only [hf, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
        exact bitLen_pairNat_le_pairPoly (by simp [h.2.1, bitLen])
          (Nat.le_trans (pi1CexBool_bitLen_le ψ ρ _ h.2.2) (PolyBound.le_eval_max_right _ _ _))
  | _, .disj φ ψ, ρ, y, h => by
      simp only [pi1CexBool, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1]
      exact bitLen_pairNat_le_pairPoly (pi1CexBool_bitLen_le φ ρ _ h.2.1)
        (pi1CexBool_bitLen_le ψ ρ _ h.2.2)
  | _, .impl φ ψ, ρ, y, h => by
      simp only [pi1CexBool, pi1CexPoly] at h ⊢
      cases h0 : IsSigma0b φ with
      | true =>
          simp only [h0, ↓reduceIte, Bool.and_eq_true] at h ⊢
          exact pi1CexBool_bitLen_le ψ ρ y h.2
      | false =>
          simp only [h0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
          rw [h.1]
          exact bitLen_pairNat_le_pairPoly (s1CanonBool_bitLen_le φ ρ _ h.2.1)
            (pi1CexBool_bitLen_le ψ ρ _ h.2.2)
  | _, .allB t φ, ρ, y, h => by
      simp only [pi1CexBool, Bool.and_eq_true, decide_eq_true_eq] at h
      have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc'] at ht
      have hj := Nat.le_trans (bitLen_mono h.2.1) ht
      have hmb := maxBitLen_cons_le_poly ρ (fstNat y) (lenPoly t.toFunc) hj
      have hb := Nat.le_trans (pi1CexBool_bitLen_le φ (consEnv (fstNat y) ρ) _ h.2.2)
        (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
      rw [h.1]
      exact bitLen_pairNat_le_pairPoly hj hb
  | _, .allSharp t φ, ρ, y, h => by
      simp only [pi1CexBool, Bool.and_eq_true, decide_eq_true_eq] at h
      have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc'] at ht
      have hj := Nat.le_trans (Nat.le_trans (bitLen_le_self _) h.2.1) ht
      have hmb := maxBitLen_cons_le_poly ρ (fstNat y) (lenPoly t.toFunc) hj
      have hb := Nat.le_trans (pi1CexBool_bitLen_le φ (consEnv (fstNat y) ρ) _ h.2.2)
        (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
      rw [h.1]
      exact bitLen_pairNat_le_pairPoly hj hb
  | _, .exSharp t φ, ρ, y, h => by
      simp only [pi1CexBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range] at h
      have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc'] at ht
      set M := ((pi1CexPoly φ).comp ((lenPoly t.toFunc).max PolyBound.id)).eval (maxBitLen ρ)
      have hM : ∀ j ≤ bitLen (evalTermPure ρ t), bitLen (seqGetNat y j) ≤ M := by
        intro j hj
        have hmb := maxBitLen_cons_le_poly ρ j (lenPoly t.toFunc)
          (Nat.le_trans (Nat.le_trans (bitLen_le_self j) hj) ht)
        exact Nat.le_trans (pi1CexBool_bitLen_le φ (consEnv j ρ) _ (h.2 j (Nat.lt_succ_of_le hj)))
          (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
      have hbl := bitLen_canonSeqNat_le (evalTermPure ρ t) y M hM
      rw [← h.1] at hbl
      have hhdr := two_mul_max_le_pairPoly (Nat.le_refl M) ht
      have hL1 : bitLen (evalTermPure ρ t) + 1 ≤
          ((lenPoly t.toFunc).add (PolyBound.const 1)).eval (maxBitLen ρ) := by
        have ha := PolyBound.le_eval_add (lenPoly t.toFunc) (PolyBound.const 1) (maxBitLen ρ)
        rw [PolyBound.eval_const] at ha; omega
      have harr : (bitLen (evalTermPure ρ t) + 1) * M ≤
          (((lenPoly t.toFunc).add (PolyBound.const 1)).mul
            ((pi1CexPoly φ).comp ((lenPoly t.toFunc).max PolyBound.id))).eval (maxBitLen ρ) := by
        rw [PolyBound.eval_mul]; exact Nat.mul_le_mul_right M hL1
      exact Nat.le_trans hbl (two_mul_max_le_pairPoly hhdr harr)

/-! ### Layer 3: Tag-Free Substitution-Invariant `Σ₂ᵇ` Normal Form (`s2CexBool`, `s2CexFn`, `trimS2Wit`) -/

/-- Canonical witness bit-length polynomial `s2WitPoly φ` for any `Σ₂ᵇ` formula `φ`. -/
def s2WitPoly : ∀ {ctx : Nat}, BussForm ctx → PolyBound
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ | _, .allB _ _ => PolyBound.const 0
  | _, .neg φ =>
      if IsSigma0b φ then PolyBound.const 0
      else if IsSigma1b φ then PolyBound.const 0
      else pi1CexPoly φ
  | _, .conj φ ψ => pairPoly (s2WitPoly φ) (s2WitPoly ψ)
  | _, .disj φ ψ => pairPoly (PolyBound.const 1) ((s2WitPoly φ).max (s2WitPoly ψ))
  | _, .impl φ ψ =>
      let leftW := if IsSigma0b φ then PolyBound.const 0
        else if IsSigma1b φ then PolyBound.const 0 else pi1CexPoly φ
      pairPoly (PolyBound.const 1) (leftW.max (s2WitPoly ψ))
  | _, .exB t φ | _, .exSharp t φ =>
      let envP := (lenPoly t.toFunc).max PolyBound.id
      pairPoly ((lenPoly t.toFunc).add (PolyBound.const 1)) ((s2WitPoly φ).comp envP)
  | ctx, .allSharp t φ =>
      let envP := (lenPoly t.toFunc).max PolyBound.id
      seqPoly ctx (lenPoly t.toFunc) ((s2WitPoly φ).comp envP)

/-- Canonical counterexample bit-length polynomial `s2CexPoly φ` for any `Σ₂ᵇ` formula `φ`
(completely independent of the candidate witness `w`!). -/
def s2CexPoly : ∀ {ctx : Nat}, BussForm ctx → PolyBound
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => PolyBound.const 0
  | _, .neg φ =>
      if IsSigma0b φ then PolyBound.const 0
      else if IsSigma1b φ then s1CanonPoly φ
      else PolyBound.const 0
  | _, .conj φ ψ | _, .disj φ ψ => (s2CexPoly φ).max (s2CexPoly ψ)
  | _, .impl φ ψ =>
      let leftC := if IsSigma0b φ then PolyBound.const 0
        else if IsSigma1b φ then s1CanonPoly φ else PolyBound.const 0
      leftC.max (s2CexPoly ψ)
  | _, .exB t φ | _, .exSharp t φ | _, .allSharp t φ =>
      let envP := (lenPoly t.toFunc).max PolyBound.id
      (s2CexPoly φ).comp envP
  | _, .allB t φ =>
      let envP := (lenPoly t.toFunc).max PolyBound.id
      pairPoly (lenPoly t.toFunc) ((pi1CexPoly φ).comp envP)

/-- Tag-free, substitution-invariant Boolean counterexample predicate `s2CexBool ρ w y φ` for `Σ₂ᵇ`
formulas `φ` (`true` means `y` refutes candidate witness `w` for `φ` at `ρ`). -/
def s2CexBool : ∀ {ctx : Nat}, (Fin ctx → Nat) → Nat → Nat → BussForm ctx → Bool
  | _, _, _, y, .bot => decide (y = 0)
  | _, _, _, _, .top => false
  | _, ρ, _, y, .eq t₁ t₂ => decide (y = 0) && decide (evalTermPure ρ t₁ ≠ evalTermPure ρ t₂)
  | _, ρ, _, y, .le t₁ t₂ => decide (y = 0) && decide (¬ (evalTermPure ρ t₁ ≤ evalTermPure ρ t₂))
  | _, ρ, w, y, .neg φ =>
      if IsSigma0b φ then decide (y = 0) && evalSigma0b ρ φ
      else if IsSigma1b φ then s1CanonBool ρ y φ
      else decide (y = 0) && !(pi1CexBool ρ w φ)
  | _, ρ, w, y, .conj φ ψ => s2CexBool ρ (fstNat w) y φ || s2CexBool ρ (sndNat w) y ψ
  | _, ρ, w, y, .disj φ ψ =>
      if fstNat w = 0 then s2CexBool ρ (sndNat w) y φ else s2CexBool ρ (sndNat w) y ψ
  | _, ρ, w, y, .impl φ ψ =>
      if fstNat w = 0 then
        if IsSigma0b φ then decide (y = 0) && evalSigma0b ρ φ
        else if IsSigma1b φ then s1CanonBool ρ y φ
        else decide (y = 0) && !(pi1CexBool ρ (sndNat w) φ)
      else s2CexBool ρ (sndNat w) y ψ
  | _, ρ, w, y, .exB t φ =>
      if fstNat w ≤ evalTermPure ρ t then s2CexBool (consEnv (fstNat w) ρ) (sndNat w) y φ
      else decide (y = 0)
  | _, ρ, w, y, .exSharp t φ =>
      if fstNat w ≤ bitLen (evalTermPure ρ t) then s2CexBool (consEnv (fstNat w) ρ) (sndNat w) y φ
      else decide (y = 0)
  | _, ρ, w, y, .allSharp t φ =>
      (List.range (bitLen (evalTermPure ρ t) + 1)).any (fun j =>
        s2CexBool (consEnv j ρ) (seqGetNat w j) y φ)
  | _, ρ, _, y, .allB t φ =>
      decide (y = pairNat (fstNat y) (sndNat y)) &&
        (decide (fstNat y ≤ evalTermPure ρ t) && pi1CexBool (consEnv (fstNat y) ρ) (sndNat y) φ)

/-- Pure `PV₁` compiler `s2CexFn φ : PV1Func false (ctx + 2)` taking `(y, w, ρ)` and returning `1`
iff `s2CexBool ρ w y φ = true`. -/
def s2CexFn : ∀ {ctx : Nat}, BussForm ctx → PV1Func false (ctx + 2)
  | ctx, .bot => eqBFn (.proj 0) (.zero (ctx + 2))
  | ctx, .top => .zero (ctx + 2)
  | _, .eq t₁ t₂ =>
      andBoolFn (eqBFn (.proj 0) (.zero _))
        (notBoolFn (eqBFn (.comp t₁.toFunc (fun i => .proj i.succ.succ))
          (.comp t₂.toFunc (fun i => .proj i.succ.succ))))
  | _, .le t₁ t₂ =>
      andBoolFn (eqBFn (.proj 0) (.zero _))
        (notBoolFn (leBFn (.comp t₁.toFunc (fun i => .proj i.succ.succ))
          (.comp t₂.toFunc (fun i => .proj i.succ.succ))))
  | _, .neg φ =>
      if IsSigma0b φ then
        andBoolFn (eqBFn (.proj 0) (.zero _)) (.comp (sigma0bFunc φ) (fun i => .proj i.succ.succ))
      else if IsSigma1b φ then
        .comp (s1CanonFn φ) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
      else
        andBoolFn (eqBFn (.proj 0) (.zero _))
          (notBoolFn (.comp (pi1CexFn φ) (Fin.cases (.proj 1) (fun i => .proj i.succ.succ))))
  | _, .conj φ ψ =>
      orBoolFn
        (.comp (s2CexFn φ) (Fin.cases (.proj 0) (Fin.cases (fstFn (.proj 1)) (fun i => .proj i.succ.succ))))
        (.comp (s2CexFn ψ) (Fin.cases (.proj 0) (Fin.cases (sndFn (.proj 1)) (fun i => .proj i.succ.succ))))
  | _, .disj φ ψ =>
      iteFn (eqBFn (fstFn (.proj 1)) (.zero _))
        (.comp (s2CexFn φ) (Fin.cases (.proj 0) (Fin.cases (sndFn (.proj 1)) (fun i => .proj i.succ.succ))))
        (.comp (s2CexFn ψ) (Fin.cases (.proj 0) (Fin.cases (sndFn (.proj 1)) (fun i => .proj i.succ.succ))))
  | _, .impl φ ψ =>
      let negBranch : PV1Func false (_ + 2) :=
        if IsSigma0b φ then
          andBoolFn (eqBFn (.proj 0) (.zero _)) (.comp (sigma0bFunc φ) (fun i => .proj i.succ.succ))
        else if IsSigma1b φ then
          .comp (s1CanonFn φ) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
        else
          andBoolFn (eqBFn (.proj 0) (.zero _))
            (notBoolFn (.comp (pi1CexFn φ) (Fin.cases (sndFn (.proj 1)) (fun i => .proj i.succ.succ))))
      iteFn (eqBFn (fstFn (.proj 1)) (.zero _))
        negBranch
        (.comp (s2CexFn ψ) (Fin.cases (.proj 0) (Fin.cases (sndFn (.proj 1)) (fun i => .proj i.succ.succ))))
  | _, .exB t φ =>
      let jFn := fstFn (.proj 1)
      let vFn := sndFn (.proj 1)
      let tFn := .comp t.toFunc (fun i => .proj i.succ.succ)
      iteFn (leBFn jFn tFn)
        (.comp (s2CexFn φ) (Fin.cases (.proj 0) (Fin.cases vFn (Fin.cases jFn (fun i => .proj i.succ.succ)))))
        (eqBFn (.proj 0) (.zero _))
  | _, .exSharp t φ =>
      let jFn := fstFn (.proj 1)
      let vFn := sndFn (.proj 1)
      let tLenFn := bitLenFn (.comp t.toFunc (fun i => .proj i.succ.succ))
      iteFn (leBFn jFn tLenFn)
        (.comp (s2CexFn φ) (Fin.cases (.proj 0) (Fin.cases vFn (Fin.cases jFn (fun i => .proj i.succ.succ)))))
        (eqBFn (.proj 0) (.zero _))
  | ctx, .allSharp t φ =>
      let chk := s2CexFn φ
      let base := .comp chk
        (Fin.cases (.proj 0)
          (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 1) (.zero (ctx + 2))))
            (Fin.cases (.zero (ctx + 2)) (fun i => .proj i.succ.succ))))
      let jCur := bitLenFn (.proj 0)
      let step := orBoolFn (.proj 1)
        (.comp chk
          (Fin.cases (.proj 2)
            (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 3) jCur))
              (Fin.cases jCur (fun i => .proj i.succ.succ.succ.succ)))))
      .comp (.lrn base step step (onePV1 (ctx + 3)))
        (Fin.cases (.comp t.toFunc (fun i => .proj i.succ.succ)) (fun i => .proj i))
  | _, .allB t φ =>
      let jFn := fstFn (.proj 0)
      let vFn := sndFn (.proj 0)
      let tFn := .comp t.toFunc (fun i => .proj i.succ.succ)
      andBoolFn (isPairFn (.proj 0))
        (andBoolFn (leBFn jFn tFn)
          (.comp (pi1CexFn φ) (Fin.cases vFn (Fin.cases jFn (fun i => .proj i.succ.succ)))))

/-- `s2CexFn φ` computes `if s2CexBool ρ w y φ then 1 else 0` for every `Σ₂ᵇ` formula `φ`. -/
theorem evalPV1Pure_s2CexFn : ∀ {ctx : Nat} (φ : BussForm ctx),
    IsSigma2b φ = true → ∀ (ρ : Fin ctx → Nat) (w y : Nat),
      evalPV1Pure (s2CexFn φ) (consEnv y (consEnv w ρ)) = if s2CexBool ρ w y φ then 1 else 0
  | _, .bot, _, _, _, y => by
      simp only [s2CexFn, s2CexBool, evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero,
        evalPV1Pure_zero]
      by_cases h : y = 0 <;> simp [h]
  | _, .top, _, _, _, _ => rfl
  | _, .eq t₁ t₂, _, ρ, w, y => by
      simp only [s2CexFn, s2CexBool, evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn,
        evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero, evalPV1Pure_comp]
      change (if (if y = 0 then 1 else 0) ≠ 0 ∧
          (if (if evalPV1Pure t₁.toFunc ρ = evalPV1Pure t₂.toFunc ρ then 1 else 0) = 0 then 1 else 0) ≠ 0
        then 1 else 0) = _
      simp only [evalPV1Pure_termToFunc']
      by_cases hy : y = 0 <;> by_cases he : evalTermPure ρ t₁ = evalTermPure ρ t₂ <;> simp [hy, he]
  | _, .le t₁ t₂, _, ρ, w, y => by
      simp only [s2CexFn, s2CexBool, evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn,
        evalPV1Pure_eqBFn, evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero,
        evalPV1Pure_comp]
      change (if (if y = 0 then 1 else 0) ≠ 0 ∧
          (if (if evalPV1Pure t₁.toFunc ρ ≤ evalPV1Pure t₂.toFunc ρ then 1 else 0) = 0 then 1 else 0) ≠ 0
        then 1 else 0) = _
      simp only [evalPV1Pure_termToFunc']
      by_cases hy : y = 0 <;> by_cases hl : evalTermPure ρ t₁ ≤ evalTermPure ρ t₂ <;> simp [hy, hl]
  | _, .neg φ, h2, ρ, w, y => by
      simp only [IsSigma2b, Bool.or_eq_true] at h2
      cases h0 : IsSigma0b φ with
      | true =>
          simp only [s2CexFn, s2CexBool, h0, ↓reduceIte, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn,
            evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero, evalPV1Pure_comp]
          have h0s : evalPV1Pure (sigma0bFunc φ) (fun i => consEnv y (consEnv w ρ) i.succ.succ) =
              if evalSigma0b ρ φ = true then 1 else 0 := evalPV1Pure_sigma0bFunc φ h0 ρ
          simp only [h0s]; exact ite_and_prop_bool _ _
      | false =>
          cases h1 : IsSigma1b φ with
          | true =>
              simp only [s2CexFn, s2CexBool, h0, h1, Bool.false_eq_true, ↓reduceIte, evalPV1Pure_comp]
              have harg : (fun i => evalPV1Pure (Fin.cases (.proj 0) (fun j => .proj j.succ.succ) i)
                  (consEnv y (consEnv w ρ))) = consEnv y ρ := by
                funext i; cases i using Fin.cases <;> rfl
              rw [harg, evalPV1Pure_s1CanonFn φ h1]
          | false =>
              have hp1 : IsPi1b φ = true := h2.elim (fun h => by rw [h] at h1; cases h1) id
              simp only [s2CexFn, s2CexBool, h0, h1, Bool.false_eq_true, ↓reduceIte,
                evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_notBoolFn, evalPV1Pure_proj,
                consEnv_zero, evalPV1Pure_zero, evalPV1Pure_comp]
              have harg : (fun i => evalPV1Pure (Fin.cases (.proj 1) (fun j => .proj j.succ.succ) i)
                  (consEnv y (consEnv w ρ))) = consEnv w ρ := by
                funext i; cases i using Fin.cases <;> rfl
              simp only [harg, evalPV1Pure_pi1CexFn φ hp1]
              exact ite_and_prop_not_bool _ _
  | _, .conj φ ψ, h2, ρ, w, y => by
      simp only [IsSigma2b, Bool.and_eq_true] at h2
      dsimp only [s2CexFn, s2CexBool]
      rw [evalPV1Pure_orBoolFn, evalPV1Pure_comp, evalPV1Pure_comp]
      have h1 : (fun i => evalPV1Pure
          (Fin.cases (.proj 0) (Fin.cases (fstFn (.proj 1)) (fun j => .proj j.succ.succ)) i)
          (consEnv y (consEnv w ρ))) = consEnv y (consEnv (fstNat w) ρ) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ q => cases q using Fin.cases with
          | zero => exact evalPV1Pure_fstFn (.proj 1) (consEnv y (consEnv w ρ))
          | succ _ => rfl
      have h2' : (fun i => evalPV1Pure
          (Fin.cases (.proj 0) (Fin.cases (sndFn (.proj 1)) (fun j => .proj j.succ.succ)) i)
          (consEnv y (consEnv w ρ))) = consEnv y (consEnv (sndNat w) ρ) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ q => cases q using Fin.cases with
          | zero => exact evalPV1Pure_sndFn (.proj 1) (consEnv y (consEnv w ρ))
          | succ _ => rfl
      rw [h1, h2', evalPV1Pure_s2CexFn φ h2.1, evalPV1Pure_s2CexFn ψ h2.2]
      exact ite_or_bool _ _
  | _, .disj φ ψ, h2, ρ, w, y => by
      simp only [IsSigma2b, Bool.and_eq_true] at h2
      dsimp only [s2CexFn, s2CexBool]
      simp only [evalPV1Pure_iteFn, evalPV1Pure_eqBFn, evalPV1Pure_fstFn,
        evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero, evalPV1Pure_comp]
      have h2' : (fun i => evalPV1Pure
          (Fin.cases (.proj 0) (Fin.cases (sndFn (.proj 1)) (fun j => .proj j.succ.succ)) i)
          (consEnv y (consEnv w ρ))) = consEnv y (consEnv (sndNat w) ρ) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ q => cases q using Fin.cases with
          | zero => exact evalPV1Pure_sndFn (.proj 1) (consEnv y (consEnv w ρ))
          | succ _ => rfl
      rw [h2', evalPV1Pure_s2CexFn φ h2.1, evalPV1Pure_s2CexFn ψ h2.2]
      change (if (if fstNat w = 0 then 1 else 0) ≠ 0 then _ else _) = _
      by_cases hf : fstNat w = 0 <;> simp [hf]
  | _, .impl φ ψ, h2, ρ, w, y => by
      simp only [IsSigma2b, Bool.and_eq_true, Bool.or_eq_true] at h2
      dsimp only [s2CexFn, s2CexBool]
      rw [evalPV1Pure_iteFn, evalPV1Pure_eqBFn, evalPV1Pure_fstFn, evalPV1Pure_proj,
        evalPV1Pure_zero, evalPV1Pure_comp]
      have h2' : (fun i => evalPV1Pure
          (Fin.cases (.proj 0) (Fin.cases (sndFn (.proj 1)) (fun j => .proj j.succ.succ)) i)
          (consEnv y (consEnv w ρ))) = consEnv y (consEnv (sndNat w) ρ) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ q => cases q using Fin.cases with
          | zero => exact evalPV1Pure_sndFn (.proj 1) (consEnv y (consEnv w ρ))
          | succ _ => rfl
      rw [h2', evalPV1Pure_s2CexFn ψ h2.2]
      change (if (if fstNat w = 0 then 1 else 0) ≠ 0 then _ else _) = _
      by_cases hf : fstNat w = 0
      · simp only [hf, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true]
        cases h0 : IsSigma0b φ with
        | true =>
            simp only [↓reduceIte, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_proj,
              consEnv_zero, evalPV1Pure_zero, evalPV1Pure_comp]
            have h0s : evalPV1Pure (sigma0bFunc φ) (fun i => consEnv y (consEnv w ρ) i.succ.succ) =
                if evalSigma0b ρ φ = true then 1 else 0 := evalPV1Pure_sigma0bFunc φ h0 ρ
            simp only [h0s]; exact ite_and_prop_bool _ _
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases h1 : IsSigma1b φ with
            | true =>
                simp only [↓reduceIte, evalPV1Pure_comp]
                have harg : (fun i => evalPV1Pure (Fin.cases (.proj 0) (fun j => .proj j.succ.succ) i)
                    (consEnv y (consEnv w ρ))) = consEnv y ρ := by
                  funext i; cases i using Fin.cases <;> rfl
                rw [harg, evalPV1Pure_s1CanonFn φ h1]
            | false =>
                have hp1 : IsPi1b φ = true := h2.1.elim (fun h => by rw [h] at h1; cases h1) id
                simp only [Bool.false_eq_true, ↓reduceIte, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn,
                  evalPV1Pure_notBoolFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero,
                  evalPV1Pure_comp]
                have harg : (fun i => evalPV1Pure (Fin.cases (sndFn (.proj 1)) (fun j => .proj j.succ.succ) i)
                    (consEnv y (consEnv w ρ))) = consEnv (sndNat w) ρ := by
                  funext i; cases i using Fin.cases with
                  | zero => exact evalPV1Pure_sndFn (.proj 1) (consEnv y (consEnv w ρ))
                  | succ _ => rfl
                simp only [harg, evalPV1Pure_pi1CexFn φ hp1]
                exact ite_and_prop_not_bool _ _
      · simp [hf]
  | _, .exB t φ, h2, ρ, w, y => by
      dsimp only [s2CexFn, s2CexBool]
      simp only [evalPV1Pure_iteFn, evalPV1Pure_leBFn, evalPV1Pure_eqBFn,
        evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero, evalPV1Pure_comp]
      have harg : (fun i => evalPV1Pure
          (Fin.cases (.proj 0) (Fin.cases (sndFn (.proj 1))
            (Fin.cases (fstFn (.proj 1)) (fun j => .proj j.succ.succ))) i)
          (consEnv y (consEnv w ρ))) = consEnv y (consEnv (sndNat w) (consEnv (fstNat w) ρ)) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ q => cases q using Fin.cases with
          | zero => exact evalPV1Pure_sndFn (.proj 1) (consEnv y (consEnv w ρ))
          | succ r => cases r using Fin.cases with
            | zero => exact evalPV1Pure_fstFn (.proj 1) (consEnv y (consEnv w ρ))
            | succ _ => rfl
      have ht : evalPV1Pure t.toFunc (fun i => consEnv y (consEnv w ρ) i.succ.succ) =
          evalTermPure ρ t := evalPV1Pure_termToFunc' t ρ
      simp only [harg, ht, evalPV1Pure_s2CexFn φ h2]
      by_cases hle : fstNat w ≤ evalTermPure ρ t <;> by_cases hy : y = 0 <;> simp [hle, hy]
  | _, .exSharp t φ, h2, ρ, w, y => by
      dsimp only [s2CexFn, s2CexBool]
      simp only [evalPV1Pure_iteFn, evalPV1Pure_leBFn, evalPV1Pure_eqBFn,
        evalPV1Pure_fstFn, evalPV1Pure_bitLenFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero,
        evalPV1Pure_comp]
      have harg : (fun i => evalPV1Pure
          (Fin.cases (.proj 0) (Fin.cases (sndFn (.proj 1))
            (Fin.cases (fstFn (.proj 1)) (fun j => .proj j.succ.succ))) i)
          (consEnv y (consEnv w ρ))) = consEnv y (consEnv (sndNat w) (consEnv (fstNat w) ρ)) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ q => cases q using Fin.cases with
          | zero => exact evalPV1Pure_sndFn (.proj 1) (consEnv y (consEnv w ρ))
          | succ r => cases r using Fin.cases with
            | zero => exact evalPV1Pure_fstFn (.proj 1) (consEnv y (consEnv w ρ))
            | succ _ => rfl
      have ht : evalPV1Pure t.toFunc (fun i => consEnv y (consEnv w ρ) i.succ.succ) =
          evalTermPure ρ t := evalPV1Pure_termToFunc' t ρ
      simp only [harg, ht, evalPV1Pure_s2CexFn φ h2]
      by_cases hle : fstNat w ≤ bitLen (evalTermPure ρ t) <;> by_cases hy : y = 0 <;> simp [hle, hy]
  | _, .allSharp t φ, h2, ρ, w, y => by
      simp only [s2CexFn, s2CexBool, evalPV1Pure_comp]
      have harg : (fun i => evalPV1Pure
          (Fin.cases (.comp t.toFunc (fun j => .proj j.succ.succ)) (fun j => .proj j) i)
          (consEnv y (consEnv w ρ))) = consEnv (evalTermPure ρ t) (consEnv y (consEnv w ρ)) := by
        funext i; cases i using Fin.cases with
        | zero => exact evalPV1Pure_termToFunc' t ρ
        | succ _ => rfl
      rw [harg, evalPV1Pure_lrn, tailEnv_consEnv, consEnv_zero]
      apply evalLRN_orBool_spec' (fun j => s2CexBool (consEnv j ρ) (seqGetNat w j) y φ)
      · rw [evalPV1Pure_comp]
        have hb : (fun i => evalPV1Pure
            (Fin.cases (.proj 0)
              (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 1) (.zero _)))
                (Fin.cases (.zero _) (fun j => .proj j.succ.succ))) i)
            (consEnv y (consEnv w ρ))) = consEnv y (consEnv (seqGetNat w 0) (consEnv 0 ρ)) := by
          funext i; cases i using Fin.cases with
          | zero => rfl
          | succ q => cases q using Fin.cases with
            | zero => simp only [Fin.cases_succ, Fin.cases_zero, evalPV1Pure_seqGetFn,
                evalPV1Pure_proj, evalPV1Pure_zero, consEnv_zero]; rfl
            | succ r => cases r using Fin.cases <;> rfl
        rw [hb, evalPV1Pure_s2CexFn φ h2]
      · intro m prev
        simp only [evalPV1Pure_orBoolFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_comp]
        have hs : (fun i => evalPV1Pure
            (Fin.cases (.proj 2)
              (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 3) (bitLenFn (.proj 0))))
                (Fin.cases (bitLenFn (.proj 0)) (fun j => .proj j.succ.succ.succ.succ))) i)
            (consEnv (m + 1) (consEnv prev (consEnv y (consEnv w ρ))))) =
            consEnv y (consEnv (seqGetNat w (bitLen (m + 1))) (consEnv (bitLen (m + 1)) ρ)) := by
          funext i; cases i using Fin.cases with
          | zero => rfl
          | succ q => cases q using Fin.cases with
            | zero => simp only [Fin.cases_succ, Fin.cases_zero, evalPV1Pure_seqGetFn,
                evalPV1Pure_bitLenFn, evalPV1Pure_proj, consEnv_zero]; rfl
            | succ r => cases r using Fin.cases with
              | zero => simp only [Fin.cases_succ, Fin.cases_zero, evalPV1Pure_bitLenFn,
                  evalPV1Pure_proj, consEnv_zero]; rfl
              | succ _ => rfl
        simp only [hs, evalPV1Pure_s2CexFn φ h2]; rfl
  | _, .allB t φ, h2, ρ, w, y => by
      dsimp only [s2CexFn, s2CexBool]
      simp only [evalPV1Pure_andBoolFn, evalPV1Pure_isPairFn, evalPV1Pure_leBFn, evalPV1Pure_fstFn,
        evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_comp]
      have harg : (fun i => evalPV1Pure
          (Fin.cases (sndFn (.proj 0)) (Fin.cases (fstFn (.proj 0)) (fun j => .proj j.succ.succ)) i)
          (consEnv y (consEnv w ρ))) = consEnv (sndNat y) (consEnv (fstNat y) ρ) := by
        funext i; cases i using Fin.cases with
        | zero => exact evalPV1Pure_sndFn (.proj 0) (consEnv y (consEnv w ρ))
        | succ q => cases q using Fin.cases with
          | zero => exact evalPV1Pure_fstFn (.proj 0) (consEnv y (consEnv w ρ))
          | succ _ => rfl
      have ht : evalPV1Pure t.toFunc (fun i => consEnv y (consEnv w ρ) i.succ.succ) =
          evalTermPure ρ t := evalPV1Pure_termToFunc' t ρ
      simp only [harg, ht, evalPV1Pure_pi1CexFn φ h2]
      rw [ite_and_prop_bool]; exact ite_and_prop_bool _ _

/-- Exact term-substitution invariance of `s2CexBool`! -/
theorem s2CexBool_subst : ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (ρ : Fin c₂ → Nat) (w y : Nat) (φ : BussForm c₁),
    s2CexBool ρ w y (φ.subst σ) = s2CexBool (fun i => evalTermPure ρ (σ i)) w y φ
  | _, _, _, _, _, _, .bot | _, _, _, _, _, _, .top => rfl
  | _, _, σ, ρ, _, _, .eq t₁ t₂ => by
      simp only [BussForm.subst, s2CexBool, evalTermPure, evalTerm_subst]; rfl
  | _, _, σ, ρ, _, _, .le t₁ t₂ => by
      simp only [BussForm.subst, s2CexBool, evalTermPure, evalTerm_subst]; rfl
  | _, _, σ, ρ, w, y, .neg φ => by
      simp only [BussForm.subst, s2CexBool, isSigma0b_subst, isSigma1b_subst, evalSigma0b_subst',
        s1CanonBool_subst, pi1CexBool_subst]
  | _, _, σ, ρ, w, y, .conj φ ψ => by
      simp only [BussForm.subst, s2CexBool, s2CexBool_subst σ ρ _ y φ, s2CexBool_subst σ ρ _ y ψ]
  | _, _, σ, ρ, w, y, .disj φ ψ => by
      simp only [BussForm.subst, s2CexBool, s2CexBool_subst σ ρ _ y φ, s2CexBool_subst σ ρ _ y ψ]
  | _, _, σ, ρ, w, y, .impl φ ψ => by
      simp only [BussForm.subst, s2CexBool, isSigma0b_subst, isSigma1b_subst, evalSigma0b_subst',
        s1CanonBool_subst, pi1CexBool_subst, s2CexBool_subst σ ρ _ y ψ]
  | _, _, σ, ρ, w, y, .exB t φ => by
      simp only [BussForm.subst, s2CexBool, evalTermPure, evalTerm_subst,
        s2CexBool_subst (liftSubst σ)]
      congr 1; congr 1; funext j; cases j using Fin.cases with
      | zero => rfl
      | succ q =>
          change evalTerm defaultOracleFamily (consEnv (fstNat w) ρ) ((σ q).rename Fin.succ) = _
          simp only [evalTerm_rename]; rfl
  | _, _, σ, ρ, w, y, .exSharp t φ => by
      simp only [BussForm.subst, s2CexBool, evalTermPure, evalTerm_subst,
        s2CexBool_subst (liftSubst σ)]
      congr 1; congr 1; funext j; cases j using Fin.cases with
      | zero => rfl
      | succ q =>
          change evalTerm defaultOracleFamily (consEnv (fstNat w) ρ) ((σ q).rename Fin.succ) = _
          simp only [evalTerm_rename]; rfl
  | _, _, σ, ρ, w, y, .allSharp t φ => by
      simp only [BussForm.subst, s2CexBool, evalTermPure, evalTerm_subst]
      apply congrArg (List.any _); funext j
      rw [s2CexBool_subst (liftSubst σ)]
      congr 1; funext k; cases k using Fin.cases with
      | zero => rfl
      | succ q =>
          change evalTerm defaultOracleFamily (consEnv j ρ) ((σ q).rename Fin.succ) = _
          simp only [evalTerm_rename]; rfl
  | _, _, σ, ρ, w, y, .allB t φ => by
      simp only [BussForm.subst, s2CexBool, evalTermPure, evalTerm_subst,
        pi1CexBool_subst (liftSubst σ)]
      congr 1; congr 1; congr 1; funext j; cases j using Fin.cases with
      | zero => rfl
      | succ q =>
          change evalTerm defaultOracleFamily (consEnv (fstNat y) ρ) ((σ q).rename Fin.succ) = _
          simp only [evalTerm_rename]; rfl

/-- Renaming invariance of `s2CexBool` (immediate corollary of `s2CexBool_subst`). -/
theorem s2CexBool_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (ρ : Fin c₂ → Nat)
    (w y : Nat) (φ : BussForm c₁) :
    s2CexBool ρ w y (φ.rename r) = s2CexBool (fun i => ρ (r i)) w y φ := by
  rw [← bussForm_subst_var_pub, s2CexBool_subst]; rfl

/-- Automatic polynomial bit-length bound for every `s2CexBool` counterexample (independent of `w`!). -/
theorem s2CexBool_bitLen_le : ∀ {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat) (w y : Nat),
    s2CexBool ρ w y φ = true → bitLen y ≤ (s2CexPoly φ).eval (maxBitLen ρ)
  | _, .bot, _, _, _, h => by simp only [s2CexBool, decide_eq_true_eq] at h; simp [h, s2CexPoly]
  | _, .top, _, _, _, h => by cases h
  | _, .eq _ _, _, _, _, h => by
      simp only [s2CexBool, Bool.and_eq_true, decide_eq_true_eq] at h; simp [h.1, s2CexPoly]
  | _, .le _ _, _, _, _, h => by
      simp only [s2CexBool, Bool.and_eq_true, decide_eq_true_eq] at h; simp [h.1, s2CexPoly]
  | _, .neg φ, ρ, w, y, h => by
      simp only [s2CexBool, s2CexPoly] at h ⊢
      cases h0 : IsSigma0b φ with
      | true =>
          simp only [h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; simp [h.1]
      | false =>
          simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases h1 : IsSigma1b φ with
          | true =>
              simp only [h1, ↓reduceIte] at h ⊢
              exact s1CanonBool_bitLen_le φ ρ y h
          | false =>
              simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                decide_eq_true_eq] at h ⊢
              simp [h.1]
  | _, .conj φ ψ, ρ, w, y, h => by
      simp only [s2CexBool, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (s2CexBool_bitLen_le φ ρ _ y h1) (PolyBound.le_eval_max_left _ _ _)
      · exact Nat.le_trans (s2CexBool_bitLen_le ψ ρ _ y h2) (PolyBound.le_eval_max_right _ _ _)
  | _, .disj φ ψ, ρ, w, y, h => by
      simp only [s2CexBool] at h
      by_cases hf : fstNat w = 0
      · simp only [hf, ↓reduceIte] at h
        exact Nat.le_trans (s2CexBool_bitLen_le φ ρ _ y h) (PolyBound.le_eval_max_left _ _ _)
      · simp only [hf, ↓reduceIte] at h
        exact Nat.le_trans (s2CexBool_bitLen_le ψ ρ _ y h) (PolyBound.le_eval_max_right _ _ _)
  | _, .impl φ ψ, ρ, w, y, h => by
      simp only [s2CexBool, s2CexPoly] at h ⊢
      by_cases hf : fstNat w = 0
      · simp only [hf, ↓reduceIte] at h
        cases h0 : IsSigma0b φ with
        | true =>
            simp only [h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; simp [h.1]
        | false =>
            simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases h1 : IsSigma1b φ with
            | true =>
                simp only [h1, ↓reduceIte] at h ⊢
                exact Nat.le_trans (s1CanonBool_bitLen_le φ ρ y h) (PolyBound.le_eval_max_left _ _ _)
            | false =>
                simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                  decide_eq_true_eq] at h ⊢
                simp [h.1]
      · simp only [hf, ↓reduceIte] at h
        exact Nat.le_trans (s2CexBool_bitLen_le ψ ρ _ y h) (PolyBound.le_eval_max_right _ _ _)
  | _, .exB t φ, ρ, w, y, h => by
      simp only [s2CexBool, s2CexPoly] at h ⊢
      by_cases hle : fstNat w ≤ evalTermPure ρ t
      · simp only [hle, ↓reduceIte] at h
        have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc'] at ht
        have hmb := maxBitLen_cons_le_poly ρ (fstNat w) (lenPoly t.toFunc)
          (Nat.le_trans (bitLen_mono hle) ht)
        exact Nat.le_trans (s2CexBool_bitLen_le φ (consEnv (fstNat w) ρ) _ y h)
          (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
      · simp only [hle, ↓reduceIte, decide_eq_true_eq] at h; simp [h]
  | _, .exSharp t φ, ρ, w, y, h => by
      simp only [s2CexBool, s2CexPoly] at h ⊢
      by_cases hle : fstNat w ≤ bitLen (evalTermPure ρ t)
      · simp only [hle, ↓reduceIte] at h
        have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc'] at ht
        have hmb := maxBitLen_cons_le_poly ρ (fstNat w) (lenPoly t.toFunc)
          (Nat.le_trans (Nat.le_trans (bitLen_le_self _) hle) ht)
        exact Nat.le_trans (s2CexBool_bitLen_le φ (consEnv (fstNat w) ρ) _ y h)
          (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
      · simp only [hle, ↓reduceIte, decide_eq_true_eq] at h; simp [h]
  | _, .allSharp t φ, ρ, w, y, h => by
      simp only [s2CexBool, s2CexPoly, List.any_eq_true, List.mem_range] at h ⊢
      rcases h with ⟨j, hj, hcj⟩
      have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc'] at ht
      have hmb := maxBitLen_cons_le_poly ρ j (lenPoly t.toFunc)
        (Nat.le_trans (Nat.le_trans (bitLen_le_self j) (Nat.lt_succ_iff.mp hj)) ht)
      exact Nat.le_trans (s2CexBool_bitLen_le φ (consEnv j ρ) _ y hcj)
        (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
  | _, .allB t φ, ρ, w, y, h => by
      simp only [s2CexBool, Bool.and_eq_true, decide_eq_true_eq] at h
      have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc'] at ht
      have hj := Nat.le_trans (bitLen_mono h.2.1) ht
      have hmb := maxBitLen_cons_le_poly ρ (fstNat y) (lenPoly t.toFunc) hj
      have hb := Nat.le_trans (pi1CexBool_bitLen_le φ (consEnv (fstNat y) ρ) _ h.2.2)
        (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
      rw [h.1]
      exact bitLen_pairNat_le_pairPoly hj hb

/-- Key `Σ₁ᵇ` collapse property: for any `IsSigma1b φ = true`, every counterexample accepted by
`s2CexBool ρ w y φ` satisfies `y = 0`, and `s2CexBool ρ w 0 φ = false` implies `s1CanonBool` holds
on `s1Canonize φ (w, ρ)` (and conversely `s1CanonBool ρ w φ = true` implies `∀ y, s2CexBool ρ w y φ = false`)! -/
theorem s2CexBool_sigma1b_zero : ∀ {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat) (w y : Nat),
    IsSigma1b φ = true → s2CexBool ρ w y φ = true → y = 0
  | _, .bot, _, _, _, _, h => by simpa [s2CexBool] using h
  | _, .top, _, _, _, _, h => by cases h
  | _, .eq _ _, _, _, _, _, h => by simp only [s2CexBool, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  | _, .le _ _, _, _, _, _, h => by simp only [s2CexBool, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  | _, .neg φ, _, _, _, h0, h => by
      simp only [IsSigma1b] at h0
      simp only [s2CexBool, h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  | _, .conj φ ψ, ρ, w, y, h1, h => by
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      simp only [s2CexBool, Bool.or_eq_true] at h
      exact h.elim (s2CexBool_sigma1b_zero φ ρ _ y h1.1) (s2CexBool_sigma1b_zero ψ ρ _ y h1.2)
  | _, .disj φ ψ, ρ, w, y, h1, h => by
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      simp only [s2CexBool] at h
      by_cases hf : fstNat w = 0
      · simp only [hf, ↓reduceIte] at h; exact s2CexBool_sigma1b_zero φ ρ _ y h1.1 h
      · simp only [hf, ↓reduceIte] at h; exact s2CexBool_sigma1b_zero ψ ρ _ y h1.2 h
  | _, .impl φ ψ, ρ, w, y, h1, h => by
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      simp only [s2CexBool] at h
      by_cases hf : fstNat w = 0
      · simp only [hf, h1.1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
      · simp only [hf, ↓reduceIte] at h; exact s2CexBool_sigma1b_zero ψ ρ _ y h1.2 h
  | _, .exB t φ, ρ, w, y, h1, h => by
      simp only [s2CexBool] at h
      by_cases hle : fstNat w ≤ evalTermPure ρ t
      · simp only [hle, ↓reduceIte] at h; exact s2CexBool_sigma1b_zero φ _ _ y h1 h
      · simp only [hle, ↓reduceIte, decide_eq_true_eq] at h; exact h
  | _, .exSharp t φ, ρ, w, y, h1, h => by
      simp only [s2CexBool] at h
      by_cases hle : fstNat w ≤ bitLen (evalTermPure ρ t)
      · simp only [hle, ↓reduceIte] at h; exact s2CexBool_sigma1b_zero φ _ _ y h1 h
      · simp only [hle, ↓reduceIte, decide_eq_true_eq] at h; exact h
  | _, .allSharp t φ, ρ, w, y, h1, h => by
      simp only [s2CexBool, List.any_eq_true, List.mem_range] at h
      rcases h with ⟨j, _, hj⟩
      exact s2CexBool_sigma1b_zero φ _ _ y h1 hj
  | _, .allB _ _, _, _, _, h1, _ => by cases h1

/-- If `s1CanonBool ρ w φ = true` (for `φ ∈ Σ₁ᵇ`), then `w` has NO `s2CexBool` counterexamples! -/
theorem s1CanonBool_implies_no_s2Cex : ∀ {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat)
    (w y : Nat), IsSigma1b φ = true → s1CanonBool ρ w φ = true → s2CexBool ρ w y φ = false
  | _, .bot, _, _, _, _, h => by cases h
  | _, .top, _, _, _, _, _ => rfl
  | _, .eq _ _, _, _, _, _, h => by
      simp only [s1CanonBool, Bool.and_eq_true, decide_eq_true_eq] at h
      simp [s2CexBool, h.2]
  | _, .le _ _, _, _, _, _, h => by
      simp only [s1CanonBool, Bool.and_eq_true, decide_eq_true_eq] at h
      simp [s2CexBool, h.2]
  | _, .neg φ, _, _, _, h0, h => by
      simp only [IsSigma1b] at h0
      simp only [s1CanonBool, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      simp [s2CexBool, h0, h.2]
  | _, .conj φ ψ, ρ, w, y, h1, h => by
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      simp only [s1CanonBool, Bool.and_eq_true] at h
      simp only [s2CexBool, s1CanonBool_implies_no_s2Cex φ ρ _ y h1.1 h.2.1,
        s1CanonBool_implies_no_s2Cex ψ ρ _ y h1.2 h.2.2, Bool.or_self]
  | _, .disj φ ψ, ρ, w, y, h1, h => by
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      simp only [s1CanonBool, Bool.and_eq_true] at h
      simp only [s2CexBool]
      by_cases hf : fstNat w = 0
      · simp only [hf, ↓reduceIte] at h ⊢; exact s1CanonBool_implies_no_s2Cex φ ρ _ y h1.1 h.2
      · simp only [hf, ↓reduceIte, Bool.and_eq_true] at h ⊢
        exact s1CanonBool_implies_no_s2Cex ψ ρ _ y h1.2 h.2.2
  | _, .impl φ ψ, ρ, w, y, h1, h => by
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      simp only [s1CanonBool, Bool.and_eq_true] at h
      simp only [s2CexBool]
      by_cases hf : fstNat w = 0
      · simp only [hf, h1.1, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
        simp [h.2.2]
      · simp only [hf, ↓reduceIte, Bool.and_eq_true] at h ⊢
        exact s1CanonBool_implies_no_s2Cex ψ ρ _ y h1.2 h.2.2
  | _, .exB t φ, ρ, w, y, h1, h => by
      simp only [s1CanonBool, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [s2CexBool, h.2.1, ↓reduceIte]
      exact s1CanonBool_implies_no_s2Cex φ _ _ y h1 h.2.2
  | _, .exSharp t φ, ρ, w, y, h1, h => by
      simp only [s1CanonBool, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [s2CexBool, h.2.1, ↓reduceIte]
      exact s1CanonBool_implies_no_s2Cex φ _ _ y h1 h.2.2
  | _, .allSharp t φ, ρ, w, y, h1, h => by
      simp only [s1CanonBool, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
      simp only [s2CexBool, Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_range, not_exists,
        not_and]
      intro j hj
      rw [s1CanonBool_implies_no_s2Cex φ _ _ y h1 (h.2 j hj)]; intro h'; cases h'
  | _, .allB _ _, _, _, _, h1, _ => by cases h1

/-- Conversely, for `φ ∈ Σ₁ᵇ`, if `s2CexBool ρ w 0 φ = false`, then `s1Canonize φ (w, ρ)` satisfies
`s1CanonBool`! -/
theorem s1Canonize_of_no_s2Cex : ∀ {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat) (w : Nat),
    IsSigma1b φ = true → s2CexBool ρ w 0 φ = false →
      s1CanonBool ρ (evalPV1Pure (s1Canonize φ) (consEnv w ρ)) φ = true
  | _, .bot, _, _, _, h => by cases h
  | _, .top, _, _, _, _ => rfl
  | _, .eq _ _, _, _, _, h => by
      simp only [s2CexBool, decide_true, Bool.true_and, decide_eq_false_iff_not, ne_eq,
        not_not] at h
      simp [s1Canonize, s1CanonBool, evalPV1Pure_zero, h]
  | _, .le _ _, _, _, _, h => by
      simp only [s2CexBool, decide_true, Bool.true_and, decide_eq_false_iff_not, not_not] at h
      simp [s1Canonize, s1CanonBool, evalPV1Pure_zero, h]
  | _, .neg φ, _, _, h0, h => by
      simp only [IsSigma1b] at h0
      simp only [s2CexBool, h0, ↓reduceIte, decide_true, Bool.true_and] at h
      simp [s1Canonize, s1CanonBool, evalPV1Pure_zero, h]
  | _, .conj φ ψ, ρ, w, h1, h => by
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      simp only [s2CexBool, Bool.or_eq_false_iff] at h
      simp only [s1Canonize, evalPV1Pure_pairFn, evalPV1Pure_comp, env_cons_fst, env_cons_snd,
        s1CanonBool, fstNat_pairNat, sndNat_pairNat, decide_true, Bool.true_and, Bool.and_eq_true]
      exact ⟨s1Canonize_of_no_s2Cex φ ρ _ h1.1 h.1, s1Canonize_of_no_s2Cex ψ ρ _ h1.2 h.2⟩
  | _, .disj φ ψ, ρ, w, h1, h => by
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      simp only [s2CexBool] at h
      simp only [s1Canonize, evalPV1Pure_iteFn, evalPV1Pure_eqBFn, evalPV1Pure_fstFn,
        evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero, evalPV1Pure_pairFn, evalPV1Pure_onePV1,
        evalPV1Pure_comp, env_cons_snd]
      by_cases hf : fstNat w = 0
      · simp only [hf, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true] at h ⊢
        simp only [s1CanonBool, fstNat_pairNat, sndNat_pairNat, decide_true, Bool.true_and,
          ↓reduceIte]
        exact s1Canonize_of_no_s2Cex φ ρ _ h1.1 h
      · simp only [hf, ↓reduceIte, ne_eq, not_true_eq_false] at h ⊢
        simp only [s1CanonBool, fstNat_pairNat, sndNat_pairNat, Nat.one_ne_zero, ↓reduceIte,
          decide_true, Bool.true_and]
        exact s1Canonize_of_no_s2Cex ψ ρ _ h1.2 h
  | _, .impl φ ψ, ρ, w, h1, h => by
      simp only [IsSigma1b, Bool.and_eq_true] at h1
      simp only [s2CexBool] at h
      simp only [s1Canonize, evalPV1Pure_iteFn, evalPV1Pure_eqBFn, evalPV1Pure_fstFn,
        evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero, evalPV1Pure_pairFn, evalPV1Pure_onePV1,
        evalPV1Pure_comp, env_cons_snd]
      by_cases hf : fstNat w = 0
      · simp only [hf, h1.1, ↓reduceIte, decide_true, Bool.true_and, ne_eq, Nat.one_ne_zero,
          not_false_eq_true] at h ⊢
        simp [s1CanonBool, fstNat_pairNat, sndNat_pairNat, h]
      · simp only [hf, ↓reduceIte, ne_eq, not_true_eq_false] at h ⊢
        simp only [s1CanonBool, fstNat_pairNat, sndNat_pairNat, Nat.one_ne_zero, ↓reduceIte,
          decide_true, Bool.true_and]
        exact s1Canonize_of_no_s2Cex ψ ρ _ h1.2 h
  | _, .exB t φ, ρ, w, h1, h => by
      simp only [s2CexBool] at h
      by_cases hle : fstNat w ≤ evalTermPure ρ t
      · simp only [hle, ↓reduceIte] at h
        simp only [s1Canonize, evalPV1Pure_pairFn, evalPV1Pure_fstFn, evalPV1Pure_proj,
          consEnv_zero, evalPV1Pure_comp, env_cons_snd_fst, s1CanonBool, fstNat_pairNat,
          sndNat_pairNat, hle, decide_true, Bool.true_and]
        exact s1Canonize_of_no_s2Cex φ _ _ h1 h
      · simp only [hle, ↓reduceIte, decide_true] at h; cases h
  | _, .exSharp t φ, ρ, w, h1, h => by
      simp only [s2CexBool] at h
      by_cases hle : fstNat w ≤ bitLen (evalTermPure ρ t)
      · simp only [hle, ↓reduceIte] at h
        simp only [s1Canonize, evalPV1Pure_pairFn, evalPV1Pure_fstFn, evalPV1Pure_proj,
          consEnv_zero, evalPV1Pure_comp, env_cons_snd_fst, s1CanonBool, fstNat_pairNat,
          sndNat_pairNat, hle, decide_true, Bool.true_and]
        exact s1Canonize_of_no_s2Cex φ _ _ h1 h
      · simp only [hle, ↓reduceIte, decide_true] at h; cases h
  | ctx, .allSharp t φ, ρ, w, h1, h => by
      simp only [s2CexBool, Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_range, not_exists,
        not_and] at h
      dsimp only [s1Canonize]
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let inner := (s1CanonPoly φ).comp envP
      let wm : PV1Func false (ctx + 1) := .comp (polyBoundFunc (b := false) ctx inner) (fun i => .proj i.succ)
      let lenT : PV1Func false (ctx + 1) := .comp t.toFunc (fun i => .proj i.succ)
      let entryFn : PV1Func false (ctx + 2) :=
        .comp (s1Canonize φ)
          (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 1) (.proj 0)))
            (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
      have hlen_ev : evalPV1Pure lenT (consEnv w ρ) = evalTermPure ρ t := evalPV1Pure_termToFunc' t ρ
      have hwm_ev : evalPV1Pure wm (consEnv w ρ) = evalPV1Pure (polyBoundFunc (b := false) ctx inner) ρ := rfl
      have hcomp : evalPV1Pure (.comp canonSeqFunc (vec2 lenT (buildSeqPV1Func lenT wm entryFn))) (consEnv w ρ) =
          canonSeqNat (evalTermPure ρ t) (evalPV1Pure (buildSeqPV1Func lenT wm entryFn) (consEnv w ρ)) := by
        rw [evalPV1Pure_comp]; simp only [canonSeqNat, vec2]
        congr 1; funext i; fin_cases i
        · exact hlen_ev
        · rfl
      rw [hcomp]
      simp only [s1CanonBool, canonSeqNat_idem, decide_true, Bool.true_and, List.all_eq_true,
        List.mem_range]
      intro j hj
      have hjLe : j ≤ bitLen (evalTermPure ρ t) := Nat.lt_succ_iff.mp hj
      rw [seqGetNat_canonSeqNat (evalTermPure ρ t) _ j hjLe]
      have hno : s2CexBool (consEnv j ρ) (seqGetNat w j) 0 φ = false := by
        cases hc : s2CexBool (consEnv j ρ) (seqGetNat w j) 0 φ with
        | false => rfl
        | true => exact False.elim (h j hj hc)
      have hent : evalPV1Pure entryFn (consEnv j (consEnv w ρ)) =
          evalPV1Pure (s1Canonize φ) (consEnv (seqGetNat w j) (consEnv j ρ)) := by
        simp only [entryFn, evalPV1Pure_comp]
        congr 1; funext k; cases k using Fin.cases with
        | zero =>
            change evalPV1Pure (.comp seqGetPV1Func (vec2 (.proj 1) (.proj 0)))
              (consEnv j (consEnv w ρ)) = seqGetNat w j
            rw [evalPV1Pure_seqGetFn]; rfl
        | succ q => cases q using Fin.cases <;> rfl
      have hok := s1Canonize_of_no_s2Cex φ (consEnv j ρ) (seqGetNat w j) h1 hno
      have hfit : bitLen (evalPV1Pure entryFn (consEnv j (consEnv w ρ))) ≤
          bitLen (evalPV1Pure wm (consEnv w ρ)) := by
        rw [hent, hwm_ev]
        have hb := s1CanonBool_bitLen_le φ (consEnv j ρ) _ hok
        have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc'] at ht
        have hmb := maxBitLen_cons_le_poly ρ j (lenPoly t.toFunc)
          (Nat.le_trans (Nat.le_trans (bitLen_le_self j) hjLe) ht)
        have hbi := Nat.le_trans hb (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
        exact Nat.le_trans hbi (polyBound_le_bitLen_polyBoundFunc inner ρ)
      rw [seqGetNat_buildSeqPV1Func lenT wm entryFn (consEnv w ρ) j (by rw [hlen_ev]; exact hjLe) hfit,
        hent]
      exact hok
  | _, .allB _ _, _, _, h1, _ => by cases h1

/-- Pure `PV₁` `Π₁ᵇ → Σ₂ᵇ` counterexample projection `pi1ToS2Cex φ : PV1Func false (ctx + 2)`
taking `(yPi, w, ρ)` and returning a `ySigma` such that `pi1CexBool ρ yPi φ = true →
s2CexBool ρ w ySigma φ = true` for ALL `w : Nat`! -/
def pi1ToS2Cex : ∀ {ctx : Nat}, BussForm ctx → PV1Func false (ctx + 2)
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ | _, .neg _ | _, .allB _ _ | _, .exB _ _ => .proj 0
  | _, .conj φ ψ =>
      iteFn (eqBFn (fstFn (.proj 0)) (.zero _))
        (.comp (pi1ToS2Cex φ) (Fin.cases (sndFn (.proj 0)) (Fin.cases (fstFn (.proj 1)) (fun i => .proj i.succ.succ))))
        (.comp (pi1ToS2Cex ψ) (Fin.cases (sndFn (.proj 0)) (Fin.cases (sndFn (.proj 1)) (fun i => .proj i.succ.succ))))
  | _, .disj φ ψ =>
      iteFn (eqBFn (fstFn (.proj 1)) (.zero _))
        (.comp (pi1ToS2Cex φ) (Fin.cases (fstFn (.proj 0)) (Fin.cases (sndFn (.proj 1)) (fun i => .proj i.succ.succ))))
        (.comp (pi1ToS2Cex ψ) (Fin.cases (sndFn (.proj 0)) (Fin.cases (sndFn (.proj 1)) (fun i => .proj i.succ.succ))))
  | _, .impl φ ψ =>
      if IsSigma0b φ then
        iteFn (eqBFn (fstFn (.proj 1)) (.zero _))
          (.zero _)
          (.comp (pi1ToS2Cex ψ) (Fin.cases (.proj 0) (Fin.cases (sndFn (.proj 1)) (fun i => .proj i.succ.succ))))
      else
        iteFn (eqBFn (fstFn (.proj 1)) (.zero _))
          (fstFn (.proj 0))
          (.comp (pi1ToS2Cex ψ)
            (Fin.cases (sndFn (.proj 0)) (Fin.cases (sndFn (.proj 1)) (fun i => .proj i.succ.succ))))
  | _, .allSharp _ φ =>
      let jFn := fstFn (.proj 0)
      let y'Fn := sndFn (.proj 0)
      let wjFn := .comp seqGetPV1Func (vec2 (.proj 1) jFn)
      .comp (pi1ToS2Cex φ) (Fin.cases y'Fn (Fin.cases wjFn (Fin.cases jFn (fun i => .proj i.succ.succ))))
  | _, .exSharp t φ =>
      let jFn := fstFn (.proj 1)
      let vFn := sndFn (.proj 1)
      let tLenFn := bitLenFn (.comp t.toFunc (fun i => .proj i.succ.succ))
      let yjFn := .comp seqGetPV1Func (vec2 (.proj 0) jFn)
      iteFn (leBFn jFn tLenFn)
        (.comp (pi1ToS2Cex φ) (Fin.cases yjFn (Fin.cases vFn (Fin.cases jFn (fun i => .proj i.succ.succ)))))
        (.zero _)

/-- Correctness of `pi1ToS2Cex`: any `Π₁ᵇ` counterexample `yPi` projects to a valid `Σ₂ᵇ`
counterexample for EVERY candidate witness `w`! -/
theorem pi1ToS2Cex_spec : ∀ {ctx : Nat} (φ : BussForm ctx),
    IsPi1b φ = true → ∀ (ρ : Fin ctx → Nat) (w yPi : Nat),
      pi1CexBool ρ yPi φ = true →
      s2CexBool ρ w (evalPV1Pure (pi1ToS2Cex φ) (consEnv yPi (consEnv w ρ))) φ = true
  | _, .bot, _, _, _, _, h => h
  | _, .top, _, _, _, _, h => by cases h
  | _, .eq _ _, _, _, _, _, h => h
  | _, .le _ _, _, _, _, _, h => h
  | _, .exB _ _, h1, _, _, _, _ => by cases h1
  | _, .neg φ, h1, ρ, w, yPi, h => by
      simp only [IsPi1b] at h1
      simp only [pi1ToS2Cex, evalPV1Pure_proj, consEnv_zero, s2CexBool]
      simp only [pi1CexBool] at h
      cases h0 : IsSigma0b φ with
      | true => simp only [h0, ↓reduceIte] at h ⊢; exact h
      | false => simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
  | _, .allB t φ, _, _, _, _, h => h
  | _, .conj φ ψ, h1, ρ, w, yPi, h => by
      simp only [IsPi1b, Bool.and_eq_true] at h1
      simp only [pi1ToS2Cex, evalPV1Pure_iteFn, evalPV1Pure_eqBFn, evalPV1Pure_fstFn,
        evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero, evalPV1Pure_comp, s2CexBool,
        Bool.or_eq_true]
      simp only [pi1CexBool, Bool.and_eq_true] at h
      by_cases hf : fstNat yPi = 0
      · simp only [hf, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true] at h ⊢
        left
        have harg : (fun i => evalPV1Pure
            (Fin.cases (sndFn (.proj 0)) (Fin.cases (fstFn (.proj 1)) (fun j => .proj j.succ.succ)) i)
            (consEnv yPi (consEnv w ρ))) = consEnv (sndNat yPi) (consEnv (fstNat w) ρ) := by
          funext i; cases i using Fin.cases with
          | zero => exact evalPV1Pure_sndFn (.proj 0) (consEnv yPi (consEnv w ρ))
          | succ q => cases q using Fin.cases with
            | zero => exact evalPV1Pure_fstFn (.proj 1) (consEnv yPi (consEnv w ρ))
            | succ _ => rfl
        rw [harg]; exact pi1ToS2Cex_spec φ h1.1 ρ (fstNat w) (sndNat yPi) h.2
      · simp only [hf, ↓reduceIte, ne_eq, not_true_eq_false, Bool.and_eq_true] at h ⊢
        right
        have harg : (fun i => evalPV1Pure
            (Fin.cases (sndFn (.proj 0)) (Fin.cases (sndFn (.proj 1)) (fun j => .proj j.succ.succ)) i)
            (consEnv yPi (consEnv w ρ))) = consEnv (sndNat yPi) (consEnv (sndNat w) ρ) := by
          funext i; cases i using Fin.cases with
          | zero => exact evalPV1Pure_sndFn (.proj 0) (consEnv yPi (consEnv w ρ))
          | succ q => cases q using Fin.cases with
            | zero => exact evalPV1Pure_sndFn (.proj 1) (consEnv yPi (consEnv w ρ))
            | succ _ => rfl
        rw [harg]; exact pi1ToS2Cex_spec ψ h1.2 ρ (sndNat w) (sndNat yPi) h.2.2
  | _, .disj φ ψ, h1, ρ, w, yPi, h => by
      simp only [IsPi1b, Bool.and_eq_true] at h1
      simp only [pi1CexBool, Bool.and_eq_true] at h
      dsimp only [pi1ToS2Cex, s2CexBool]
      simp only [evalPV1Pure_iteFn, evalPV1Pure_eqBFn, evalPV1Pure_fstFn,
        evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero, evalPV1Pure_comp]
      change (if fstNat w = 0 then s2CexBool ρ (sndNat w) (if (if fstNat w = 0 then 1 else 0) ≠ 0 then _ else _) φ
        else s2CexBool ρ (sndNat w) (if (if fstNat w = 0 then 1 else 0) ≠ 0 then _ else _) ψ) = true
      by_cases hf : fstNat w = 0
      · simp only [hf, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true]
        have harg : (fun i => evalPV1Pure
            (Fin.cases (fstFn (.proj 0)) (Fin.cases (sndFn (.proj 1)) (fun j => .proj j.succ.succ)) i)
            (consEnv yPi (consEnv w ρ))) = consEnv (fstNat yPi) (consEnv (sndNat w) ρ) := by
          funext i; cases i using Fin.cases with
          | zero => exact evalPV1Pure_fstFn (.proj 0) (consEnv yPi (consEnv w ρ))
          | succ q => cases q using Fin.cases with
            | zero => exact evalPV1Pure_sndFn (.proj 1) (consEnv yPi (consEnv w ρ))
            | succ _ => rfl
        rw [harg]; exact pi1ToS2Cex_spec φ h1.1 ρ (sndNat w) (fstNat yPi) h.2.1
      · simp only [hf, ↓reduceIte, ne_eq, not_true_eq_false]
        have harg : (fun i => evalPV1Pure
            (Fin.cases (sndFn (.proj 0)) (Fin.cases (sndFn (.proj 1)) (fun j => .proj j.succ.succ)) i)
            (consEnv yPi (consEnv w ρ))) = consEnv (sndNat yPi) (consEnv (sndNat w) ρ) := by
          funext i; cases i using Fin.cases with
          | zero => exact evalPV1Pure_sndFn (.proj 0) (consEnv yPi (consEnv w ρ))
          | succ q => cases q using Fin.cases with
            | zero => exact evalPV1Pure_sndFn (.proj 1) (consEnv yPi (consEnv w ρ))
            | succ _ => rfl
        rw [harg]; exact pi1ToS2Cex_spec ψ h1.2 ρ (sndNat w) (sndNat yPi) h.2.2
  | _, .impl φ ψ, h1, ρ, w, yPi, h => by
      simp only [IsPi1b, Bool.and_eq_true] at h1
      simp only [pi1CexBool] at h
      dsimp only [pi1ToS2Cex, s2CexBool]
      cases h0 : IsSigma0b φ with
      | true =>
          simp only [h0, ↓reduceIte, Bool.and_eq_true] at h ⊢
          simp only [evalPV1Pure_iteFn, evalPV1Pure_eqBFn, evalPV1Pure_fstFn, evalPV1Pure_proj,
            consEnv_zero, evalPV1Pure_zero, evalPV1Pure_comp]
          change (if fstNat w = 0 then _ else s2CexBool ρ (sndNat w)
            (if (if fstNat w = 0 then 1 else 0) ≠ 0 then _ else _) ψ) = true
          by_cases hf : fstNat w = 0
          · simp [hf, h0, h.1]
          · simp only [hf, ↓reduceIte, ne_eq, not_true_eq_false]
            have harg : (fun i => evalPV1Pure
                (Fin.cases (.proj 0) (Fin.cases (sndFn (.proj 1)) (fun j => .proj j.succ.succ)) i)
                (consEnv yPi (consEnv w ρ))) = consEnv yPi (consEnv (sndNat w) ρ) := by
              funext i; cases i using Fin.cases with
              | zero => rfl
              | succ q => cases q using Fin.cases with
                | zero => exact evalPV1Pure_sndFn (.proj 1) (consEnv yPi (consEnv w ρ))
                | succ _ => rfl
            rw [harg]; exact pi1ToS2Cex_spec ψ h1.2 ρ (sndNat w) yPi h.2
      | false =>
          simp only [h0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
          simp only [evalPV1Pure_iteFn, evalPV1Pure_eqBFn, evalPV1Pure_fstFn, evalPV1Pure_proj,
            consEnv_zero, evalPV1Pure_zero, evalPV1Pure_comp]
          change (if fstNat w = 0 then
              if IsSigma1b φ = true then s1CanonBool ρ
                (if (if fstNat w = 0 then 1 else 0) ≠ 0 then fstNat yPi else _) φ
              else _
            else s2CexBool ρ (sndNat w)
              (if (if fstNat w = 0 then 1 else 0) ≠ 0 then fstNat yPi else _) ψ) = true
          by_cases hf : fstNat w = 0
          · simp [hf, h1.1, h.2.1]
          · simp only [hf, ↓reduceIte, ne_eq, not_true_eq_false]
            have harg : (fun i => evalPV1Pure
                (Fin.cases (sndFn (.proj 0)) (Fin.cases (sndFn (.proj 1)) (fun j => .proj j.succ.succ)) i)
                (consEnv yPi (consEnv w ρ))) = consEnv (sndNat yPi) (consEnv (sndNat w) ρ) := by
              funext i; cases i using Fin.cases with
              | zero => exact evalPV1Pure_sndFn (.proj 0) (consEnv yPi (consEnv w ρ))
              | succ q => cases q using Fin.cases with
                | zero => exact evalPV1Pure_sndFn (.proj 1) (consEnv yPi (consEnv w ρ))
                | succ _ => rfl
            rw [harg]; exact pi1ToS2Cex_spec ψ h1.2 ρ (sndNat w) (sndNat yPi) h.2.2
  | _, .allSharp t φ, h1, ρ, w, yPi, h => by
      simp only [pi1CexBool, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [pi1ToS2Cex, evalPV1Pure_comp, s2CexBool, List.any_eq_true, List.mem_range]
      refine ⟨fstNat yPi, Nat.lt_succ_of_le h.2.1, ?_⟩
      have harg : (fun i => evalPV1Pure
          (Fin.cases (sndFn (.proj 0)) (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 1) (fstFn (.proj 0))))
            (Fin.cases (fstFn (.proj 0)) (fun j => .proj j.succ.succ))) i)
          (consEnv yPi (consEnv w ρ))) =
          consEnv (sndNat yPi) (consEnv (seqGetNat w (fstNat yPi)) (consEnv (fstNat yPi) ρ)) := by
        funext i; cases i using Fin.cases with
        | zero => exact evalPV1Pure_sndFn (.proj 0) (consEnv yPi (consEnv w ρ))
        | succ q => cases q using Fin.cases with
          | zero => simp only [Fin.cases_succ, Fin.cases_zero, evalPV1Pure_seqGetFn,
              evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero]; rfl
          | succ r => cases r using Fin.cases with
            | zero => exact evalPV1Pure_fstFn (.proj 0) (consEnv yPi (consEnv w ρ))
            | succ _ => rfl
      rw [harg]
      exact pi1ToS2Cex_spec φ h1 (consEnv (fstNat yPi) ρ) (seqGetNat w (fstNat yPi)) (sndNat yPi) h.2.2
  | _, .exSharp t φ, h1, ρ, w, yPi, h => by
      simp only [pi1CexBool, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
      dsimp only [pi1ToS2Cex, s2CexBool]
      simp only [evalPV1Pure_iteFn, evalPV1Pure_leBFn, evalPV1Pure_fstFn,
        evalPV1Pure_bitLenFn, evalPV1Pure_proj, consEnv_zero, consEnv_succ, evalPV1Pure_zero,
        evalPV1Pure_comp]
      have h1w : consEnv yPi (consEnv w ρ) 1 = w := rfl
      have ht : evalPV1Pure t.toFunc (fun j => ρ j) = evalTermPure ρ t :=
        evalPV1Pure_termToFunc' t ρ
      simp only [h1w, ht]
      by_cases hle : fstNat w ≤ bitLen (evalTermPure ρ t)
      · simp only [hle, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true]
        have harg : (fun i => evalPV1Pure
            (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 0) (fstFn (.proj 1))))
              (Fin.cases (sndFn (.proj 1)) (Fin.cases (fstFn (.proj 1)) (fun j => .proj j.succ.succ))) i)
            (consEnv yPi (consEnv w ρ))) =
            consEnv (seqGetNat yPi (fstNat w)) (consEnv (sndNat w) (consEnv (fstNat w) ρ)) := by
          funext i; cases i using Fin.cases with
          | zero => simp only [Fin.cases_zero, evalPV1Pure_seqGetFn, evalPV1Pure_fstFn,
              evalPV1Pure_proj, consEnv_zero, h1w]
          | succ q => cases q using Fin.cases with
            | zero => exact evalPV1Pure_sndFn (.proj 1) (consEnv yPi (consEnv w ρ))
            | succ r => cases r using Fin.cases with
              | zero => exact evalPV1Pure_fstFn (.proj 1) (consEnv yPi (consEnv w ρ))
              | succ _ => rfl
        rw [harg]
        exact pi1ToS2Cex_spec φ h1 (consEnv (fstNat w) ρ) (sndNat w) (seqGetNat yPi (fstNat w))
          (h.2 (fstNat w) (Nat.lt_succ_of_le hle))
      · simp [hle]

/-- Pure `PV₁` `Σ₂ᵇ` witness trimming `trimS2Wit φ : PV1Func false (ctx + 1)`: clamps `w` to
`bitLen ≤ (s2WitPoly φ).eval (maxBitLen ρ)` while NEVER introducing new counterexamples
(`s2CexBool ρ (trim w) y φ = true → s2CexBool ρ w y φ = true`)! -/
def trimS2Wit : ∀ {ctx : Nat}, BussForm ctx → PV1Func false (ctx + 1)
  | ctx, .bot | ctx, .top | ctx, .eq _ _ | ctx, .le _ _ | ctx, .allB _ _ => .zero (ctx + 1)
  | ctx, .neg φ =>
      if IsSigma0b φ then .zero (ctx + 1)
      else if IsSigma1b φ then .zero (ctx + 1)
      else iteFn (pi1CexFn φ) (.proj 0) (.zero (ctx + 1))
  | _, .conj φ ψ =>
      pairFn
        (.comp (trimS2Wit φ) (Fin.cases (fstFn (.proj 0)) (fun i => .proj i.succ)))
        (.comp (trimS2Wit ψ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ)))
  | _, .disj φ ψ =>
      iteFn (eqBFn (fstFn (.proj 0)) (.zero _))
        (pairFn (.zero _) (.comp (trimS2Wit φ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ))))
        (pairFn (onePV1 _) (.comp (trimS2Wit ψ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ))))
  | ctx, .impl φ ψ =>
      let leftTrim : PV1Func false (ctx + 1) :=
        if IsSigma0b φ then .zero (ctx + 1)
        else if IsSigma1b φ then .zero (ctx + 1)
        else iteFn (.comp (pi1CexFn φ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ)))
          (sndFn (.proj 0)) (.zero (ctx + 1))
      iteFn (eqBFn (fstFn (.proj 0)) (.zero _))
        (pairFn (.zero _) leftTrim)
        (pairFn (onePV1 _) (.comp (trimS2Wit ψ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ))))
  | _, .exB t φ =>
      let jFn := fstFn (.proj 0)
      let vFn := sndFn (.proj 0)
      let tFn := .comp t.toFunc (fun i => .proj i.succ)
      iteFn (leBFn jFn tFn)
        (pairFn jFn (.comp (trimS2Wit φ) (Fin.cases vFn (Fin.cases jFn (fun i => .proj i.succ)))))
        (pairFn (succFn tFn) (.zero _))
  | _, .exSharp t φ =>
      let jFn := fstFn (.proj 0)
      let vFn := sndFn (.proj 0)
      let tLenFn := bitLenFn (.comp t.toFunc (fun i => .proj i.succ))
      iteFn (leBFn jFn tLenFn)
        (pairFn jFn (.comp (trimS2Wit φ) (Fin.cases vFn (Fin.cases jFn (fun i => .proj i.succ)))))
        (pairFn (succFn tLenFn) (.zero _))
  | ctx, .allSharp t φ =>
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let inner := (s2WitPoly φ).comp envP
      let wm : PV1Func false (ctx + 1) :=
        .comp (polyBoundFunc (b := false) ctx inner) (fun i => .proj i.succ)
      let lenT : PV1Func false (ctx + 1) := .comp t.toFunc (fun i => .proj i.succ)
      let entryFn : PV1Func false (ctx + 2) :=
        .comp (trimS2Wit φ)
          (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 1) (.proj 0)))
            (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
      buildSeqPV1Func lenT wm entryFn

/-- `trimS2Wit φ` guarantees BOTH `bitLen ≤ (s2WitPoly φ).eval (maxBitLen ρ)` AND counterexample
inclusion `Cex(trim w) ⊆ Cex(w)` for EVERY `Σ₂ᵇ` formula `φ` and EVERY `w : Nat`! -/
theorem trimS2Wit_spec : ∀ {ctx : Nat} (φ : BussForm ctx) (ρ : Fin ctx → Nat) (w : Nat),
    IsSigma2b φ = true →
    bitLen (evalPV1Pure (trimS2Wit φ) (consEnv w ρ)) ≤ (s2WitPoly φ).eval (maxBitLen ρ) ∧
    ∀ y, s2CexBool ρ (evalPV1Pure (trimS2Wit φ) (consEnv w ρ)) y φ = true →
      s2CexBool ρ w y φ = true
  | _, .bot, _, _, _ | _, .top, _, _, _ | _, .eq _ _, _, _, _ | _, .le _ _, _, _, _
  | _, .allB _ _, _, _, _ => ⟨by simp [trimS2Wit, s2WitPoly, evalPV1Pure_zero], fun _ h => h⟩
  | _, .neg φ, ρ, w, h2 => by
      simp only [IsSigma2b, Bool.or_eq_true] at h2
      simp only [trimS2Wit, s2WitPoly]
      cases h0 : IsSigma0b φ with
      | true =>
          simp only [↓reduceIte, evalPV1Pure_zero, bitLen_zero, Nat.zero_le, true_and]
          intro y hy; simpa [s2CexBool, h0] using hy
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases h1 : IsSigma1b φ with
          | true =>
              simp only [↓reduceIte, evalPV1Pure_zero, bitLen_zero, Nat.zero_le, true_and]
              intro y hy; simpa [s2CexBool, h0, h1] using hy
          | false =>
              have hp1 : IsPi1b φ = true := h2.elim (fun h => by rw [h] at h1; cases h1) id
              simp only [Bool.false_eq_true, ↓reduceIte, evalPV1Pure_iteFn, evalPV1Pure_proj,
                consEnv_zero, evalPV1Pure_zero, evalPV1Pure_pi1CexFn φ hp1]
              cases hc : pi1CexBool ρ w φ with
              | true =>
                  simp only [↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true]
                  exact ⟨pi1CexBool_bitLen_le φ ρ w hc, fun y hy => hy⟩
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, bitLen_zero,
                    Nat.zero_le, true_and]
                  intro y hy
                  simp only [s2CexBool, h0, h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                    decide_eq_true_eq] at hy ⊢
                  exact ⟨hy.1, by simp [hc]⟩
  | _, .conj φ ψ, ρ, w, h2 => by
      simp only [IsSigma2b, Bool.and_eq_true] at h2
      obtain ⟨hb1, hc1⟩ := trimS2Wit_spec φ ρ (fstNat w) h2.1
      obtain ⟨hb2, hc2⟩ := trimS2Wit_spec ψ ρ (sndNat w) h2.2
      simp only [trimS2Wit, s2WitPoly, evalPV1Pure_pairFn, evalPV1Pure_comp, env_cons_fst,
        env_cons_snd]
      refine ⟨bitLen_pairNat_le_pairPoly hb1 hb2, fun y hy => ?_⟩
      simp only [s2CexBool, fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true] at hy ⊢
      exact hy.elim (fun h => Or.inl (hc1 y h)) (fun h => Or.inr (hc2 y h))
  | _, .disj φ ψ, ρ, w, h2 => by
      simp only [IsSigma2b, Bool.and_eq_true] at h2
      obtain ⟨hb1, hc1⟩ := trimS2Wit_spec φ ρ (sndNat w) h2.1
      obtain ⟨hb2, hc2⟩ := trimS2Wit_spec ψ ρ (sndNat w) h2.2
      simp only [trimS2Wit, s2WitPoly, evalPV1Pure_iteFn, evalPV1Pure_eqBFn, evalPV1Pure_fstFn,
        evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero, evalPV1Pure_pairFn, evalPV1Pure_onePV1,
        evalPV1Pure_comp, env_cons_snd]
      by_cases hf : fstNat w = 0
      · simp only [hf, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true]
        refine ⟨bitLen_pairNat_le_pairPoly (by simp)
          (Nat.le_trans hb1 (PolyBound.le_eval_max_left _ _ _)), fun y hy => ?_⟩
        simp only [s2CexBool, hf, fstNat_pairNat, sndNat_pairNat, ↓reduceIte] at hy ⊢
        exact hc1 y hy
      · simp only [hf, ↓reduceIte, ne_eq, not_true_eq_false]
        refine ⟨bitLen_pairNat_le_pairPoly (by simp [bitLen])
          (Nat.le_trans hb2 (PolyBound.le_eval_max_right _ _ _)), fun y hy => ?_⟩
        simp only [s2CexBool, hf, fstNat_pairNat, sndNat_pairNat, Nat.one_ne_zero, ↓reduceIte] at hy ⊢
        exact hc2 y hy
  | _, .impl φ ψ, ρ, w, h2 => by
      simp only [IsSigma2b, Bool.and_eq_true, Bool.or_eq_true] at h2
      obtain ⟨hb2, hc2⟩ := trimS2Wit_spec ψ ρ (sndNat w) h2.2
      simp only [trimS2Wit, s2WitPoly, evalPV1Pure_iteFn, evalPV1Pure_eqBFn, evalPV1Pure_fstFn,
        evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero, evalPV1Pure_pairFn, evalPV1Pure_onePV1,
        evalPV1Pure_comp, env_cons_snd]
      by_cases hf : fstNat w = 0
      · simp only [hf, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true]
        cases h0 : IsSigma0b φ with
        | true =>
            simp only [h0, ↓reduceIte, evalPV1Pure_zero]
            refine ⟨bitLen_pairNat_le_pairPoly (by simp) (by simp), fun y hy => ?_⟩
            simpa [s2CexBool, hf, h0, fstNat_pairNat] using hy
        | false =>
            simp only [h0, Bool.false_eq_true, ↓reduceIte]
            cases h1 : IsSigma1b φ with
            | true =>
                simp only [h1, ↓reduceIte, evalPV1Pure_zero]
                refine ⟨bitLen_pairNat_le_pairPoly (by simp) (by simp), fun y hy => ?_⟩
                simpa [s2CexBool, hf, h0, h1, fstNat_pairNat] using hy
            | false =>
                have hp1 : IsPi1b φ = true := h2.1.elim (fun h => by rw [h] at h1; cases h1) id
                simp only [h1, Bool.false_eq_true, ↓reduceIte, evalPV1Pure_iteFn, evalPV1Pure_comp,
                  env_cons_snd, evalPV1Pure_pi1CexFn φ hp1, evalPV1Pure_sndFn, evalPV1Pure_proj,
                  consEnv_zero, evalPV1Pure_zero]
                cases hc : pi1CexBool ρ (sndNat w) φ with
                | true =>
                    simp only [↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true]
                    refine ⟨bitLen_pairNat_le_pairPoly (by simp)
                      (Nat.le_trans (pi1CexBool_bitLen_le φ ρ _ hc)
                        (PolyBound.le_eval_max_left _ _ _)), fun y hy => ?_⟩
                    simpa [s2CexBool, hf, h0, h1, fstNat_pairNat, sndNat_pairNat] using hy
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
                    refine ⟨bitLen_pairNat_le_pairPoly (by simp) (by simp), fun y hy => ?_⟩
                    simp only [s2CexBool, hf, h0, h1, Bool.false_eq_true, ↓reduceIte,
                      fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true, decide_eq_true_eq] at hy ⊢
                    exact ⟨hy.1, by simp [hc]⟩
      · simp only [hf, ↓reduceIte, ne_eq, not_true_eq_false]
        refine ⟨bitLen_pairNat_le_pairPoly (by simp [bitLen])
          (Nat.le_trans hb2 (PolyBound.le_eval_max_right _ _ _)), fun y hy => ?_⟩
        simp only [s2CexBool, hf, fstNat_pairNat, sndNat_pairNat, Nat.one_ne_zero, ↓reduceIte] at hy ⊢
        exact hc2 y hy
  | _, .exB t φ, ρ, w, h2 => by
      dsimp only [trimS2Wit, s2WitPoly]
      simp only [evalPV1Pure_iteFn, evalPV1Pure_leBFn, evalPV1Pure_fstFn,
        evalPV1Pure_proj, consEnv_zero, evalPV1Pure_pairFn, evalPV1Pure_succFn, evalPV1Pure_zero,
        evalPV1Pure_comp, env_cons_snd_fst]
      have ht : evalPV1Pure t.toFunc (fun i => consEnv w ρ i.succ) = evalTermPure ρ t :=
        evalPV1Pure_termToFunc' t ρ
      have ht_bl : bitLen (evalTermPure ρ t) ≤ (lenPoly t.toFunc).eval (maxBitLen ρ) := by
        have := pv1_poly_bitLen t.toFunc ρ; rwa [evalPV1Pure_termToFunc'] at this
      simp only [ht]
      by_cases hle : fstNat w ≤ evalTermPure ρ t
      · simp only [hle, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true]
        obtain ⟨hb, hc⟩ := trimS2Wit_spec φ (consEnv (fstNat w) ρ) (sndNat w) h2
        have hj := Nat.le_trans (bitLen_mono hle) ht_bl
        have hmb := maxBitLen_cons_le_poly ρ (fstNat w) (lenPoly t.toFunc) hj
        have hb' := Nat.le_trans hb (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
        have hj' : bitLen (fstNat w) ≤ ((lenPoly t.toFunc).add (PolyBound.const 1)).eval (maxBitLen ρ) := by
          have ha := PolyBound.le_eval_add (lenPoly t.toFunc) (PolyBound.const 1) (maxBitLen ρ)
          rw [PolyBound.eval_const] at ha; omega
        refine ⟨bitLen_pairNat_le_pairPoly hj' hb', fun y hy => ?_⟩
        simp only [s2CexBool, fstNat_pairNat, sndNat_pairNat, hle, ↓reduceIte] at hy ⊢
        exact hc y hy
      · simp only [hle, ↓reduceIte, ne_eq, not_true_eq_false]
        have hs_bl : bitLen (evalTermPure ρ t + 1) ≤
            ((lenPoly t.toFunc).add (PolyBound.const 1)).eval (maxBitLen ρ) := by
          have h1 : bitLen (evalTermPure ρ t + 1) ≤ bitLen (evalTermPure ρ t) + 1 := by
            apply bitLen_le_iff_lt_two_pow.mpr; rw [Nat.pow_succ]
            have := lt_two_pow_bitLen (evalTermPure ρ t)
            have := Nat.two_pow_pos (bitLen (evalTermPure ρ t)); omega
          have ha := PolyBound.le_eval_add (lenPoly t.toFunc) (PolyBound.const 1) (maxBitLen ρ)
          rw [PolyBound.eval_const] at ha; omega
        refine ⟨bitLen_pairNat_le_pairPoly hs_bl (by simp), fun y hy => ?_⟩
        have hgt : ¬ (evalTermPure ρ t + 1 ≤ evalTermPure ρ t) := by omega
        simp only [s2CexBool, fstNat_pairNat, hgt, hle, ↓reduceIte] at hy ⊢
        exact hy
  | _, .exSharp t φ, ρ, w, h2 => by
      dsimp only [trimS2Wit, s2WitPoly]
      simp only [evalPV1Pure_iteFn, evalPV1Pure_leBFn, evalPV1Pure_fstFn,
        evalPV1Pure_bitLenFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_pairFn,
        evalPV1Pure_succFn, evalPV1Pure_zero, evalPV1Pure_comp, env_cons_snd_fst]
      have ht : evalPV1Pure t.toFunc (fun i => consEnv w ρ i.succ) = evalTermPure ρ t :=
        evalPV1Pure_termToFunc' t ρ
      have ht_bl : bitLen (evalTermPure ρ t) ≤ (lenPoly t.toFunc).eval (maxBitLen ρ) := by
        have := pv1_poly_bitLen t.toFunc ρ; rwa [evalPV1Pure_termToFunc'] at this
      simp only [ht]
      by_cases hle : fstNat w ≤ bitLen (evalTermPure ρ t)
      · simp only [hle, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true]
        obtain ⟨hb, hc⟩ := trimS2Wit_spec φ (consEnv (fstNat w) ρ) (sndNat w) h2
        have hj := Nat.le_trans (Nat.le_trans (bitLen_le_self _) hle) ht_bl
        have hmb := maxBitLen_cons_le_poly ρ (fstNat w) (lenPoly t.toFunc) hj
        have hb' := Nat.le_trans hb (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
        have hj' : bitLen (fstNat w) ≤ ((lenPoly t.toFunc).add (PolyBound.const 1)).eval (maxBitLen ρ) := by
          have ha := PolyBound.le_eval_add (lenPoly t.toFunc) (PolyBound.const 1) (maxBitLen ρ)
          rw [PolyBound.eval_const] at ha; omega
        refine ⟨bitLen_pairNat_le_pairPoly hj' hb', fun y hy => ?_⟩
        simp only [s2CexBool, fstNat_pairNat, sndNat_pairNat, hle, ↓reduceIte] at hy ⊢
        exact hc y hy
      · simp only [hle, ↓reduceIte, ne_eq, not_true_eq_false]
        have hs_bl : bitLen (bitLen (evalTermPure ρ t) + 1) ≤
            ((lenPoly t.toFunc).add (PolyBound.const 1)).eval (maxBitLen ρ) := by
          have ha := PolyBound.le_eval_add (lenPoly t.toFunc) (PolyBound.const 1) (maxBitLen ρ)
          rw [PolyBound.eval_const] at ha
          exact Nat.le_trans (bitLen_le_self _) (by omega)
        refine ⟨bitLen_pairNat_le_pairPoly hs_bl (by simp), fun y hy => ?_⟩
        have hgt : ¬ (bitLen (evalTermPure ρ t) + 1 ≤ bitLen (evalTermPure ρ t)) := by omega
        simp only [s2CexBool, fstNat_pairNat, hgt, hle, ↓reduceIte] at hy ⊢
        exact hy
  | ctx, .allSharp t φ, ρ, w, h2 => by
      dsimp only [trimS2Wit, s2WitPoly, seqPoly]
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let inner := (s2WitPoly φ).comp envP
      let wm : PV1Func false (ctx + 1) :=
        .comp (polyBoundFunc (b := false) ctx inner) (fun i => .proj i.succ)
      let lenT : PV1Func false (ctx + 1) := .comp t.toFunc (fun i => .proj i.succ)
      let entryFn : PV1Func false (ctx + 2) :=
        .comp (trimS2Wit φ)
          (Fin.cases (.comp seqGetPV1Func (vec2 (.proj 1) (.proj 0)))
            (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
      have hlen_ev : evalPV1Pure lenT (consEnv w ρ) = evalTermPure ρ t := evalPV1Pure_termToFunc' t ρ
      have hwm_ev : evalPV1Pure wm (consEnv w ρ) = evalPV1Pure (polyBoundFunc (b := false) ctx inner) ρ := rfl
      refine ⟨?_, fun y hy => ?_⟩
      · have hbl := bitLen_buildSeqPV1Func_le lenT wm entryFn (consEnv w ρ)
        dsimp only at hbl; rw [hlen_ev, hwm_ev] at hbl
        have hwm_poly := pv1_poly_bitLen (polyBoundFunc (b := false) ctx inner) ρ
        have ht_poly : bitLen (evalTermPure ρ t) ≤ (lenPoly t.toFunc).eval (maxBitLen ρ) := by
          have := pv1_poly_bitLen t.toFunc ρ; rwa [evalPV1Pure_termToFunc'] at this
        have hhdr := two_mul_max_le_pairPoly hwm_poly ht_poly
        have hL1 : bitLen (evalTermPure ρ t) + 1 ≤
            ((lenPoly t.toFunc).add (PolyBound.const 1)).eval (maxBitLen ρ) := by
          have ha := PolyBound.le_eval_add (lenPoly t.toFunc) (PolyBound.const 1) (maxBitLen ρ)
          rw [PolyBound.eval_const] at ha; omega
        have harr : (bitLen (evalTermPure ρ t) + 1) *
            bitLen (evalPV1Pure (polyBoundFunc (b := false) ctx inner) ρ) ≤
            (((lenPoly t.toFunc).add (PolyBound.const 1)).mul
              (lenPoly (polyBoundFunc (b := false) ctx inner))).eval (maxBitLen ρ) := by
          rw [PolyBound.eval_mul]
          exact Nat.mul_le_mul hL1 hwm_poly
        exact Nat.le_trans hbl (two_mul_max_le_pairPoly hhdr harr)
      · simp only [s2CexBool, List.any_eq_true, List.mem_range] at hy ⊢
        rcases hy with ⟨j, hj, hcj⟩
        have hjLe : j ≤ bitLen (evalTermPure ρ t) := Nat.lt_succ_iff.mp hj
        have hent : evalPV1Pure entryFn (consEnv j (consEnv w ρ)) =
            evalPV1Pure (trimS2Wit φ) (consEnv (seqGetNat w j) (consEnv j ρ)) := by
          simp only [entryFn, evalPV1Pure_comp]
          congr 1; funext k; cases k using Fin.cases with
          | zero =>
              change evalPV1Pure (.comp seqGetPV1Func (vec2 (.proj 1) (.proj 0)))
                (consEnv j (consEnv w ρ)) = seqGetNat w j
              rw [evalPV1Pure_seqGetFn]; rfl
          | succ q => cases q using Fin.cases <;> rfl
        have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc'] at ht
        have hmb := maxBitLen_cons_le_poly ρ j (lenPoly t.toFunc)
          (Nat.le_trans (Nat.le_trans (bitLen_le_self j) hjLe) ht)
        have hfit : bitLen (evalPV1Pure entryFn (consEnv j (consEnv w ρ))) ≤
            bitLen (evalPV1Pure wm (consEnv w ρ)) := by
          rw [hent, hwm_ev]
          have hb := (trimS2Wit_spec φ (consEnv j ρ) (seqGetNat w j) h2).1
          have hbi := Nat.le_trans hb (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
          exact Nat.le_trans hbi (polyBound_le_bitLen_polyBoundFunc inner ρ)
        rw [seqGetNat_buildSeqPV1Func lenT wm entryFn (consEnv w ρ) j
          (by rw [hlen_ev]; exact hjLe) hfit, hent] at hcj
        exact ⟨j, hj, (trimS2Wit_spec φ (consEnv j ρ) (seqGetNat w j) h2).2 y hcj⟩

/-! ### Tag-Free Antecedent Counterexample Disjunction (`allΓCexBool` / `allΓCexFn`) -/

/-- Tag-free Boolean disjunction over an antecedent list `Γ`: `allΓCexBool Γ ρ u y = true` iff `y`
refutes some `Γ[r]` at its corresponding witness slot in right-nested pair `u`. -/
def allΓCexBool {ctx : Nat} : List (BussForm ctx) → (Fin ctx → Nat) → Nat → Nat → Bool
  | [], _, _, _ => false
  | φ :: Γ, ρ, u, y => s2CexBool ρ (fstNat u) y φ || allΓCexBool Γ ρ (sndNat u) y

/-- Pure `PV₁` compiler `allΓCexFn Γ : PV1Func false (ctx + 2)` taking `(y, u, ρ)` and returning
`1` iff `allΓCexBool Γ ρ u y = true`. -/
def allΓCexFn {ctx : Nat} : List (BussForm ctx) → PV1Func false (ctx + 2)
  | [] => .zero (ctx + 2)
  | φ :: Γ =>
      orBoolFn
        (.comp (s2CexFn φ) (Fin.cases (.proj 0) (Fin.cases (fstFn (.proj 1)) (fun i => .proj i.succ.succ))))
        (.comp (allΓCexFn Γ) (Fin.cases (.proj 0) (Fin.cases (sndFn (.proj 1)) (fun i => .proj i.succ.succ))))

/-- Polynomial counterexample bit-length envelope `allΓCexPoly Γ` for an antecedent list `Γ`. -/
def allΓCexPoly {ctx : Nat} : List (BussForm ctx) → PolyBound
  | [] => PolyBound.const 0
  | φ :: Γ => (s2CexPoly φ).max (allΓCexPoly Γ)

/-- `allΓCexFn Γ` computes `if allΓCexBool Γ ρ u y then 1 else 0` when `AllSigmaKb 2 Γ`. -/
theorem evalPV1Pure_allΓCexFn {ctx : Nat} : ∀ (Γ : List (BussForm ctx)),
    AllSigmaKb 2 Γ → ∀ (ρ : Fin ctx → Nat) (u y : Nat),
      evalPV1Pure (allΓCexFn Γ) (consEnv y (consEnv u ρ)) = if allΓCexBool Γ ρ u y then 1 else 0
  | [], _, _, _, _ => rfl
  | φ :: Γ, hΓ, ρ, u, y => by
      have hφ : IsSigma2b φ = true := by
        have := hΓ φ List.mem_cons_self; rwa [isSigmaKb_two] at this
      have htail : AllSigmaKb 2 Γ := fun ψ hψ => hΓ ψ (List.mem_cons_of_mem _ hψ)
      dsimp only [allΓCexFn, allΓCexBool]
      rw [evalPV1Pure_orBoolFn, evalPV1Pure_comp, evalPV1Pure_comp]
      have h1 : (fun i => evalPV1Pure
          (Fin.cases (.proj 0) (Fin.cases (fstFn (.proj 1)) (fun j => .proj j.succ.succ)) i)
          (consEnv y (consEnv u ρ))) = consEnv y (consEnv (fstNat u) ρ) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ q => cases q using Fin.cases with
          | zero => exact evalPV1Pure_fstFn (.proj 1) (consEnv y (consEnv u ρ))
          | succ _ => rfl
      have h2 : (fun i => evalPV1Pure
          (Fin.cases (.proj 0) (Fin.cases (sndFn (.proj 1)) (fun j => .proj j.succ.succ)) i)
          (consEnv y (consEnv u ρ))) = consEnv y (consEnv (sndNat u) ρ) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ q => cases q using Fin.cases with
          | zero => exact evalPV1Pure_sndFn (.proj 1) (consEnv y (consEnv u ρ))
          | succ _ => rfl
      rw [h1, h2, evalPV1Pure_s2CexFn φ hφ, evalPV1Pure_allΓCexFn Γ htail]
      exact ite_or_bool _ _

/-- `allΓCexBool` bit-length bound (independent of `u`!). -/
theorem allΓCexBool_bitLen_le {ctx : Nat} : ∀ (Γ : List (BussForm ctx)) (ρ : Fin ctx → Nat)
    (u y : Nat), allΓCexBool Γ ρ u y = true → bitLen y ≤ (allΓCexPoly Γ).eval (maxBitLen ρ)
  | [], _, _, _, h => by cases h
  | φ :: Γ, ρ, u, y, h => by
      simp only [allΓCexBool, allΓCexPoly, Bool.or_eq_true] at h ⊢
      rcases h with h1 | h2
      · exact Nat.le_trans (s2CexBool_bitLen_le φ ρ _ y h1) (PolyBound.le_eval_max_left _ _ _)
      · exact Nat.le_trans (allΓCexBool_bitLen_le Γ ρ _ y h2) (PolyBound.le_eval_max_right _ _ _)

/-- `allΓCexBool` commutes with `List.map (BussForm.rename r)`. -/
theorem allΓCexBool_map_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    ∀ (Γ : List (BussForm c₁)) (ρ : Fin c₂ → Nat) (u y : Nat),
      allΓCexBool (Γ.map (BussForm.rename r)) ρ u y = allΓCexBool Γ (fun i => ρ (r i)) u y
  | [], _, _, _ => rfl
  | φ :: Γ, ρ, u, y => by
      simp only [List.map_cons, allΓCexBool, s2CexBool_rename, allΓCexBool_map_rename r Γ]

/-- Pure `PV₁` slot accessor `slotWitFn k r uFn`: extracts the `r`-th component from right-nested
pair `uFn`. -/
def slotWitFn {k : Nat} : Nat → PV1Func false k → PV1Func false k
  | 0, u => fstFn u
  | r + 1, u => slotWitFn r (sndFn u)

/-- Natural-number slot accessor `slotWitNat r u`. -/
def slotWitNat : Nat → Nat → Nat
  | 0, u => fstNat u
  | r + 1, u => slotWitNat r (sndNat u)

/-- `slotWitFn` evaluates to `slotWitNat`. -/
@[simp] theorem evalPV1Pure_slotWitFn {k : Nat} : ∀ (r : Nat) (u : PV1Func false k) (xs : Fin k → Nat),
    evalPV1Pure (slotWitFn r u) xs = slotWitNat r (evalPV1Pure u xs)
  | 0, u, xs => evalPV1Pure_fstFn u xs
  | r + 1, u, xs => by simp only [slotWitFn, slotWitNat, evalPV1Pure_slotWitFn, evalPV1Pure_sndFn]

/-- If `s2CexBool ρ (slotWitNat r u) y Γ[r] = true`, then `allΓCexBool Γ ρ u y = true`. -/
theorem allΓCexBool_of_slot {ctx : Nat} : ∀ (Γ : List (BussForm ctx)) (r : Nat)
    (hr : r < Γ.length) (ρ : Fin ctx → Nat) (u y : Nat),
    s2CexBool ρ (slotWitNat r u) y (Γ[r]'hr) = true → allΓCexBool Γ ρ u y = true
  | [], _, hr, _, _, _, _ => by cases hr
  | φ :: Γ, 0, _, ρ, u, y, h => by simp only [allΓCexBool, Bool.or_eq_true]; exact Or.inl h
  | φ :: Γ, r + 1, hr, ρ, u, y, h => by
      simp only [allΓCexBool, Bool.or_eq_true]
      exact Or.inr (allΓCexBool_of_slot Γ r (Nat.lt_of_succ_lt_succ hr) ρ (sndNat u) y h)

/-- Choice-free finite index extraction from `h : x ∈ l` in `Prop`. -/
theorem exists_index_of_mem {α : Type} {x : α} : ∀ {l : List α}, x ∈ l →
    ∃ (r : Nat) (hr : r < l.length), l[r]'hr = x
  | [], h => by cases h
  | a :: t, h => by
      rcases List.mem_cons.mp h with rfl | ht
      · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      · obtain ⟨r, hr, heq⟩ := exists_index_of_mem ht
        exact ⟨r + 1, Nat.succ_lt_succ hr, heq⟩

/-- Choice-free subset index-list extraction from `∀ x ∈ l₁, x ∈ l₂` in `Prop`. -/
theorem exists_indexList_of_subset {α : Type} : ∀ (l₁ l₂ : List α), (∀ x ∈ l₁, x ∈ l₂) →
    ∃ (idxs : List Nat) (hlen : idxs.length = l₁.length),
      ∀ (i : Nat) (hi : i < l₁.length),
        ∃ (hj : idxs[i]'(by omega) < l₂.length), l₂[idxs[i]'(by omega)]'hj = l₁[i]'hi
  | [], _, _ => ⟨[], rfl, fun _ hi => by cases hi⟩
  | a :: t, l₂, hsub => by
      obtain ⟨r0, hr0, heq0⟩ := exists_index_of_mem (hsub a List.mem_cons_self)
      obtain ⟨rs, hlen, hrest⟩ := exists_indexList_of_subset t l₂
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      refine ⟨r0 :: rs, by simp [hlen], fun i hi => ?_⟩
      cases i with
      | zero => exact ⟨hr0, heq0⟩
      | succ i' => exact hrest i' (Nat.lt_of_succ_lt_succ hi)

/-- Pure `PV₁` repacking function `repackWitFn idxs uFn`: constructs a right-nested witness tuple
for `Γ₁` from a witness tuple `uFn` for `Γ₂` using index list `idxs`. -/
def repackWitFn {k : Nat} : List Nat → PV1Func false k → PV1Func false k
  | [], _ => .zero k
  | r :: rs, u => pairFn (slotWitFn r u) (repackWitFn rs u)

/-- Monotonicity of `allΓCexBool` under `repackWitFn`: any counterexample to `Γ₁` at repacked `u`
is a counterexample to `Γ₂` at `u`! -/
theorem allΓCexBool_repack {ctx : Nat} : ∀ (Γ₁ Γ₂ : List (BussForm ctx)) (idxs : List Nat)
    (hlen : idxs.length = Γ₁.length),
    (∀ (i : Nat) (hi : i < Γ₁.length),
      ∃ (hj : idxs[i]'(by omega) < Γ₂.length), Γ₂[idxs[i]'(by omega)]'hj = Γ₁[i]'hi) →
    ∀ (ρ : Fin ctx → Nat) (u y : Nat),
    allΓCexBool Γ₁ ρ (evalPV1Pure (repackWitFn idxs (.proj 0)) (consEnv u ρ)) y = true →
    allΓCexBool Γ₂ ρ u y = true
  | [], _, [], _, _, _, _, _, h => by cases h
  | [], _, _ :: _, hlen, _, _, _, _, _ => by cases hlen
  | _ :: _, _, [], hlen, _, _, _, _, _ => by cases hlen
  | φ :: Γ₁, Γ₂, r :: rs, hlen, hmap, ρ, u, y, h => by
      simp only [repackWitFn, evalPV1Pure_pairFn, evalPV1Pure_slotWitFn, evalPV1Pure_proj,
        consEnv_zero, allΓCexBool, fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true] at h
      rcases h with hhead | htail
      · obtain ⟨hr, heq⟩ := hmap 0 (Nat.zero_lt_succ _)
        dsimp only [List.getElem_cons_zero] at hr heq
        exact allΓCexBool_of_slot Γ₂ r hr ρ u y (by rw [heq]; exact hhead)
      · exact allΓCexBool_repack Γ₁ Γ₂ rs (Nat.succ.inj hlen)
          (fun i hi => hmap (i + 1) (Nat.succ_lt_succ hi)) ρ u y htail

end PNP.Sigma2bNormalForm
