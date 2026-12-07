/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/
import PNP.AtseriasOchremiakCSPLowerBounds

/-!
# Siggers Polymorphisms, `WNU_k`, `k`-Edge Operations, & Absorbing Subalgebras

This module develops the universal-algebraic foundations needed to extend
`PNP.AtseriasOchremiakCSPLowerBounds` from concrete three-tier templates toward the full
finite-domain CSP dichotomy (Siggers 2010; Kearnes–Marković–McKenzie 2014; Barto–Kozik 2012;
Idziak–Marković–McKenzie–Valeriote–Willard 2010):

1. **Idempotent Polymorphisms & Core Constant-Elimination Compatibility (`Section 1`):**
   - Defines `IsIdempotent` and `IsIdempotentPolymorphism`, proving that `k`-ary polymorphisms of
     the constant-expanded structure `addConstants B` are **precisely** the idempotent
     polymorphisms of `B` (`isPolymorphism_addConstants_iff`).
   - Enforces mandatory core idempotence (`s(x, x, x, x) = x`) for `4`-ary Siggers polymorphisms
     (`HasSiggers4Poly`), weak near-unanimity operations (`HasWNUPoly`), and `k`-edge operations
     (`HasKEdgePoly`).

2. **4-ary Siggers (`s(a, r, e, a) = s(r, a, r, e)`), `WNU_k`, & `k`-Edge Bridges (`Section 2`):**
   - Formalizes `IsSiggers4`, `IsWNU`, and `IsKEdgeOp`, proving:
     - every semilattice polymorphism yields an idempotent `4`-ary Siggers polymorphism
       (`hasSemilatticePoly_implies_siggers4`);
     - every Maltsev polymorphism yields both an idempotent `4`-ary Siggers polymorphism
       (`hasMaltsevPoly_implies_siggers4`, via `s(x₀, x₁, x₂, x₃) = m(x₂, x₀, x₃)`) and a
       `2`-edge polymorphism (`hasMaltsevPoly_implies_kEdge2`);
     - every majority polymorphism on a `2`-element domain (including `twoSatStruct`) yields an
       idempotent `4`-ary Siggers polymorphism (`hasMajorityPoly_fin2_implies_siggers4`,
       `twoSatStruct_hasSiggers4`), and every majority polymorphism yields a `3`-edge
       polymorphism (`hasMajorityPoly_implies_kEdge3`).
   - Proves invariance of `IsIdempotentPolymorphism` and `HasSiggers4Poly` across
     primitive-positive definitions (`siggers4_preserves_ppDef`) and primitive-positive
     interpretations (`polymorphism_preserves_ppInterp`, `siggers4_preserves_ppInterp`,
     `siggers4_preserves_ppConstruct`).

3. **Kernel `decide` Counterexample Witnesses & Non-Tractability Obstructions (`Section 3`):**
   - **Non-Idempotent Constant Trap (`constZeroOp`):** proves by `decide` that the constant
     operation `s = 0` satisfies the `4`-ary Siggers identity vacuously
     (`constZeroOp_isSiggers4`) yet **breaks** `1-in-3-SAT` (`constZeroOp_breaks_oneInThree`),
     and that `oneInThreeStruct` admits **zero** `4`-ary Siggers operations at all
     (`oneInThreeStruct_no_siggers4`), while `0`-valid `horn3Struct` admits `constZeroOp` as a
     non-idempotent Siggers polymorphism (`constZeroOp_preserves_zeroValidHorn`), whereas on
     `horn3Struct` (a core containing `[x = 1]`) and `oneInThreeStruct`, `constZeroOp` fails to
     be a polymorphism (`constZeroOp_breaks_oneInThree`, `constZeroOp_breaks_horn3`).
   - **3-Coloring (`K_3`) `WNU_3` Obstruction (`threeColorStruct_no_idempotent_wnu3`):** proves
     that **zero** idempotent `WNU_3` operations preserve `threeColorStruct`, paired with an
     exhaustive `decide` check over the reduced `WNU_3` table (`wnu3_threeColor_decide_witness`).

4. **Barto–Kozik Absorbing Subalgebras (`IsAbsorbingSubalgebra`, `Section 4`):**
   - Defines subalgebras (`IsSubalgebra`) and `k`-ary absorbing subalgebras (`Absorbs`,
     `IsAbsorbingSubalgebra`), proving general closure laws: reflexivity (`absorbing_refl`),
     transitivity (`absorbing_trans`), and binary intersection closure (`absorbing_inter`) via
     star composition `opStar`.
   - Exhibits `decide`-verified witnesses separating bounded-width / absorbing behavior on `{0, 1}`
     inside `{0, 1, 2}` (`fin3_two_absorbs_in_three`) from the affine Maltsev algebra `ℤ/2ℤ`,
     which admits zero proper nonempty absorbing subalgebras (`z2_no_proper_absorbing`).

## Prior Art & Attribution

Constructively complements `https://github.com/google-deepmind/formal-papers` (`PromiseCSP/*`,
`SchaeferPolymorphismHolant/*`, `MaltsevCompleteness.lean`) and
`https://github.com/cslib-community/cslib-frontier` (`Problems/CSP/FiniteDomain/InvPol.lean`,
`Problems/CSP/Schaefer.lean`, `Logics/Polymorphism.lean`,
`Logics/Propositional/CSP/PrimitivePositive/Polymorphism.lean`), building directly on
`PNP.AtseriasOchremiakCSPReductionCore` and `PNP.AtseriasOchremiakCSPLowerBounds`.

## References

- Mark H. Siggers (2010), *A strong Mal'cev condition for locally finite varieties omitting the
  unary type*, Algebra Universalis 64:15–20, `doi:10.1007/s00012-010-0082-3`.
- Keith Kearnes, Petar Marković, and Ralph McKenzie (2014), *Optimal strong Mal'cev conditions for
  omitting type 1 in locally finite varieties*, Algebra Universalis 72(1):91–100,
  `doi:10.1007/s00012-014-0289-9`.
- Libor Barto and Marcin Kozik (2012), *Absorbing Subalgebras, Cyclic Terms, and the Constraint
  Satisfaction Problem*, Logical Methods in Computer Science 8(1:7),
  `doi:10.2168/lmcs-8(1:7)2012`.
- Paweł Idziak, Petar Marković, Ralph McKenzie, Matthew Valeriote, and Ross Willard (2010),
  *Tractability and Learnability Arising from Algebras with Few Subpowers*, SIAM J. Comput.
  39(7):3023–3037, `doi:10.1137/090775646`.
-/

set_option autoImplicit false

namespace PNP.SiggersAndAbsorbingSubalgebrasCore

open PNP.AtseriasOchremiakCSPReductionCore
open PNP.AtseriasOchremiakCSPLowerBounds

/-! ## Section 1: Idempotent Polymorphisms & Constant-Expansion Equivalence -/

/-- A `k`-ary operation `f : (Fin k → Fin d) → Fin d` is **idempotent** when `f(x, …, x) = x`
for every element `x : Fin d`. -/
def IsIdempotent (d k : Nat) (f : (Fin k → Fin d) → Fin d) : Prop :=
  ∀ x : Fin d, f (fun _ => x) = x

/-- An **idempotent polymorphism** of relational structure `B`: preserves every relation of `B`
and satisfies `f(x, …, x) = x`. -/
def IsIdempotentPolymorphism {σ : RelSig} (B : RelStruct σ) (k : Nat)
    (f : (Fin k → Fin B.dom) → Fin B.dom) : Prop :=
  IsPolymorphism B k f ∧ IsIdempotent B.dom k f

/-- A `k`-ary polymorphism of `addConstants B` is **precisely** an idempotent `k`-ary
polymorphism of `B`: the adjoined singleton constant relations `{a}` force idempotence. -/
theorem isPolymorphism_addConstants_iff {σ : RelSig} (B : RelStruct σ) (k : Nat)
    (_hk : 0 < k) (f : (Fin k → Fin B.dom) → Fin B.dom) :
    IsPolymorphism (addConstants B) k f ↔ IsIdempotentPolymorphism B k f := by
  constructor
  · intro hf
    constructor
    · intro r ts hts
      let r' : Fin (addConstantsSig σ B.dom).numRel := liftRelSym σ B.dom r
      have har : (addConstantsSig σ B.dom).arity r' = σ.arity r := by
        simp [addConstantsSig, r', liftRelSym, r.isLt]
      let ts' : Fin k → Fin ((addConstantsSig σ B.dom).arity r') → Fin (addConstants B).dom :=
        fun j i => ts j (Fin.cast har i)
      have hts' : ∀ j : Fin k, (addConstants B).rel r' (ts' j) = true := by
        intro j
        rw [addConstants_rel_lift B r (ts' j)]
        simpa [ts'] using hts j
      have hpres := hf r' ts' hts'
      rw [addConstants_rel_lift B r] at hpres
      simpa [ts'] using hpres
    · intro a
      let ca : Fin (addConstantsSig σ B.dom).numRel := constRelSym σ a
      let ts : Fin k → Fin ((addConstantsSig σ B.dom).arity ca) → Fin (addConstants B).dom :=
        fun _ _ => a
      have hts : ∀ j : Fin k, (addConstants B).rel ca (ts j) = true := by
        intro j
        change (addConstants B).rel (constRelSym σ a) (fun _ => a) = true
        rw [addConstants_rel_const B a a]
        simp
      have hpres := hf ca ts hts
      change (addConstants B).rel (constRelSym σ a) (fun _ => f (fun _ => a)) = true at hpres
      rw [addConstants_rel_const B a (f (fun _ => a))] at hpres
      exact of_decide_eq_true hpres
  · rintro ⟨hf, hidem⟩ r ts hts
    by_cases hr : r.val < σ.numRel
    · have har : (addConstantsSig σ B.dom).arity r = σ.arity ⟨r.val, hr⟩ := by
        simp [addConstantsSig, hr]
      have hts' : ∀ j : Fin k, B.rel ⟨r.val, hr⟩ (fun i => ts j (Fin.cast har.symm i)) = true := by
        intro j
        have hj := hts j
        dsimp only [addConstants] at hj
        simp only [hr, ↓reduceDIte] at hj
        convert hj using 2
      have hres := hf ⟨r.val, hr⟩ (fun j i => ts j (Fin.cast har.symm i)) hts'
      dsimp only [addConstants]
      simp only [hr, ↓reduceDIte]
      convert hres using 2
    · have ha_lt : r.val - σ.numRel < B.dom := by
        have := r.isLt
        dsimp only [addConstantsSig] at this
        omega
      let a : Fin B.dom := ⟨r.val - σ.numRel, ha_lt⟩
      have hts_eq : ∀ j : Fin k, ∀ i, ts j i = a := by
        intro j i
        have hj := hts j
        dsimp only [addConstants] at hj
        simp only [hr, ↓reduceDIte, decide_eq_true_eq] at hj
        have hidx : (Fin.cast (by simp [addConstantsSig, hr]) ⟨0, Nat.zero_lt_one⟩ :
            Fin ((addConstantsSig σ B.dom).arity r)) = i := by
          apply Fin.ext
          simp only [Fin.val_cast]
          have h0 := i.isLt
          dsimp only [addConstantsSig] at h0
          simp only [hr, ↓reduceDIte] at h0
          omega
        rw [← hidx]
        exact hj
      dsimp only [addConstants]
      simp only [hr, ↓reduceDIte, decide_eq_true_eq]
      have hconst_j : (fun j : Fin k => ts j (Fin.cast (by simp [addConstantsSig, hr])
          ⟨0, Nat.zero_lt_one⟩)) = fun _ => a := by
        funext j; exact hts_eq j _
      rw [hconst_j]
      exact hidem a

/-! ## Section 2: 4-ary Siggers, `WNU_k`, `k`-Edge Operations, & `pp`-Invariance -/

/-- Helper constructing a `4`-tuple `Fin 4 → α` from `(x₀, x₁, x₂, x₃)`. -/
def vec4 {α : Type} (x₀ x₁ x₂ x₃ : α) : Fin 4 → α :=
  fun i => if i.val = 0 then x₀ else if i.val = 1 then x₁ else if i.val = 2 then x₂ else x₃

/-- Helper constructing a `3`-tuple `Fin 3 → α` from `(x₀, x₁, x₂)`. -/
def vec3 {α : Type} (x₀ x₁ x₂ : α) : Fin 3 → α :=
  fun i => if i.val = 0 then x₀ else if i.val = 1 then x₁ else x₂

/-- Helper constructing a `2`-tuple `Fin 2 → α` from `(x₀, x₁)`. -/
def vec2 {α : Type} (x₀ x₁ : α) : Fin 2 → α :=
  fun i => if i.val = 0 then x₀ else x₁

/-- **4-ary Siggers identity** (`Siggers 2010`, `Kearnes–Marković–McKenzie 2014`):
`s(a, r, e, a) = s(r, a, r, e)` for all `a, r, e : Fin d`. -/
def IsSiggers4 {d : Nat} (s : (Fin 4 → Fin d) → Fin d) : Prop :=
  ∀ a r e : Fin d, s (vec4 a r e a) = s (vec4 r a r e)

/-- Decidability of `IsSiggers4 s` on finite `Fin d`. -/
instance instDecidableIsSiggers4 {d : Nat} (s : (Fin 4 → Fin d) → Fin d) :
    Decidable (IsSiggers4 s) :=
  inferInstanceAs (Decidable (∀ a r e : Fin d, s (vec4 a r e a) = s (vec4 r a r e)))

/-- A finite relational structure `B` admits a **(core-safe, idempotent) 4-ary Siggers
polymorphism** when there exists an idempotent polymorphism `s` of `B` satisfying
`s(a, r, e, a) = s(r, a, r, e)`. -/
def HasSiggers4Poly {σ : RelSig} (B : RelStruct σ) : Prop :=
  ∃ s : (Fin 4 → Fin B.dom) → Fin B.dom,
    IsIdempotentPolymorphism B 4 s ∧ IsSiggers4 s

/-- **Weak near-unanimity (`WNU_k`) operation** (`2 ≤ k`): idempotent `k`-ary operation `f`
satisfying `f(x, …, x, y_at_p, x, …, x) = f(x, …, x, y_at_q, x, …, x)` for all `x, y` and
coordinates `p, q : Fin k`. -/
def IsWNU {d : Nat} (k : Nat) (f : (Fin k → Fin d) → Fin d) : Prop :=
  2 ≤ k ∧ IsIdempotent d k f ∧
    ∀ (x y : Fin d) (p q : Fin k),
      f (fun i => if i = p then y else x) = f (fun i => if i = q then y else x)

/-- Structure `B` admits a `k`-ary weak near-unanimity (`WNU_k`) polymorphism. -/
def HasWNUPoly {σ : RelSig} (B : RelStruct σ) (k : Nat) : Prop :=
  ∃ f : (Fin k → Fin B.dom) → Fin B.dom, IsPolymorphism B k f ∧ IsWNU k f

/-- **`k`-edge operation** (`Idziak–Marković–McKenzie–Valeriote–Willard 2010`, `FewSubpowers`,
`2 ≤ k`): a `(k + 1)`-ary operation `e` satisfying `e(y, y, x, …, x) = x`,
`e(y, x, y, x, …, x) = x`, and `e(x, …, x, y_at_p, x, …, x) = x` for every `2 < p.val`. -/
def IsKEdgeOp {d : Nat} (k : Nat) (e : (Fin (k + 1) → Fin d) → Fin d) : Prop :=
  2 ≤ k ∧
    (∀ x y : Fin d,
      e (fun i => if i.val < 2 then y else x) = x ∧
      e (fun i => if i.val = 0 ∨ i.val = 2 then y else x) = x ∧
      ∀ p : Fin (k + 1), 2 < p.val → e (fun i => if i = p then y else x) = x)

/-- Any `k`-edge operation is automatically idempotent (setting `y = x` in the first law). -/
theorem isIdempotent_of_isKEdgeOp {d k : Nat} {e : (Fin (k + 1) → Fin d) → Fin d}
    (he : IsKEdgeOp k e) : IsIdempotent d (k + 1) e := by
  intro x
  have h1 := (he.2 x x).1
  have hfun : (fun i : Fin (k + 1) => if i.val < 2 then x else x) = fun _ => x := by
    funext i; split_ifs <;> rfl
  rwa [hfun] at h1

/-- Structure `B` admits a `k`-edge polymorphism (`FewSubpowers` witness). -/
def HasKEdgePoly {σ : RelSig} (B : RelStruct σ) (k : Nat) : Prop :=
  ∃ e : (Fin (k + 1) → Fin B.dom) → Fin B.dom,
    IsPolymorphism B (k + 1) e ∧ IsKEdgeOp k e

/-- Every semilattice polymorphism `op` yields an idempotent `4`-ary Siggers polymorphism
`s(x₀, x₁, x₂, x₃) = op (op x₀ x₁) (op x₂ x₃)`. -/
theorem hasSemilatticePoly_implies_siggers4 {σ : RelSig} {B : RelStruct σ}
    (hsl : HasSemilatticePoly B) : HasSiggers4Poly B := by
  obtain ⟨op, hop, hidem, hcomm, hassoc⟩ := hsl
  let s : (Fin 4 → Fin B.dom) → Fin B.dom := fun t =>
    op (op (t ⟨0, by decide⟩) (t ⟨1, by decide⟩))
       (op (t ⟨2, by decide⟩) (t ⟨3, by decide⟩))
  refine ⟨s, ⟨?_, ?_⟩, ?_⟩
  · intro r ts hts
    have hR01 : B.rel r (fun i => op (ts ⟨0, by decide⟩ i) (ts ⟨1, by decide⟩ i)) = true :=
      hop r (fun j i => if j.val = 0 then ts ⟨0, by decide⟩ i else ts ⟨1, by decide⟩ i)
        (fun j => by fin_cases j <;> exact hts _)
    have hR23 : B.rel r (fun i => op (ts ⟨2, by decide⟩ i) (ts ⟨3, by decide⟩ i)) = true :=
      hop r (fun j i => if j.val = 0 then ts ⟨2, by decide⟩ i else ts ⟨3, by decide⟩ i)
        (fun j => by fin_cases j <;> exact hts _)
    exact hop r (fun j i => if j.val = 0
        then op (ts ⟨0, by decide⟩ i) (ts ⟨1, by decide⟩ i)
        else op (ts ⟨2, by decide⟩ i) (ts ⟨3, by decide⟩ i))
      (fun j => by fin_cases j <;> [exact hR01; exact hR23])
  · intro x
    dsimp only [s]
    rw [hidem x, hidem x]
  · intro a r e
    change op (op a r) (op e a) = op (op r a) (op r e)
    have h1 : op (op a r) (op e a) = op a (op r e) := by
      rw [hcomm e a, ← hassoc (op a r) a e, hassoc a r a, hcomm r a, ← hassoc a a r, hidem a,
        hassoc a r e]
    have h2 : op (op r a) (op r e) = op a (op r e) := by
      rw [hcomm r a, hassoc a r (op r e), ← hassoc r r e, hidem r]
    rw [h1, h2]

/-- Every Maltsev polymorphism `m` yields an idempotent `4`-ary Siggers polymorphism
`s(x₀, x₁, x₂, x₃) = m(x₂, x₀, x₃)`. -/
theorem hasMaltsevPoly_implies_siggers4 {σ : RelSig} {B : RelStruct σ}
    (hm : HasMaltsevPoly B) : HasSiggers4Poly B := by
  obtain ⟨m, hm_poly, hm_law⟩ := hm
  let s : (Fin 4 → Fin B.dom) → Fin B.dom := fun t =>
    m (vec3 (t ⟨2, by decide⟩) (t ⟨0, by decide⟩) (t ⟨3, by decide⟩))
  refine ⟨s, ⟨?_, ?_⟩, ?_⟩
  · intro r ts hts
    let ts' : Fin 3 → Fin (σ.arity r) → Fin B.dom := fun j i =>
      if j.val = 0 then ts ⟨2, by decide⟩ i
      else if j.val = 1 then ts ⟨0, by decide⟩ i
      else ts ⟨3, by decide⟩ i
    have hts' : ∀ j : Fin 3, B.rel r (ts' j) = true := fun j => by
      fin_cases j
      · exact hts ⟨2, by decide⟩
      · exact hts ⟨0, by decide⟩
      · exact hts ⟨3, by decide⟩
    exact hm_poly r ts' hts'
  · intro x
    change m (vec3 x x x) = x
    have hxx : vec3 x x x = fun i : Fin 3 => if i.val = 0 then x else x := by
      funext i; fin_cases i <;> rfl
    rw [hxx]
    exact (hm_law x x).1
  · intro a r e
    change m (vec3 e a a) = m (vec3 r r e)
    have hL : vec3 e a a = fun i : Fin 3 => if i.val = 0 then e else a := by
      funext i; fin_cases i <;> rfl
    have hR : vec3 r r e = fun i : Fin 3 => if i.val = 2 then e else r := by
      funext i; fin_cases i <;> rfl
    rw [hL, hR, (hm_law e a).1, (hm_law r e).2]

/-- Every Maltsev polymorphism `m` yields a `2`-edge polymorphism
`e(x₀, x₁, x₂) = m(x₁, x₀, x₂)` (`FewSubpowers` witness). -/
theorem hasMaltsevPoly_implies_kEdge2 {σ : RelSig} {B : RelStruct σ}
    (hm : HasMaltsevPoly B) : HasKEdgePoly B 2 := by
  obtain ⟨m, hm_poly, hm_law⟩ := hm
  let e : (Fin 3 → Fin B.dom) → Fin B.dom := fun t =>
    m (vec3 (t ⟨1, by decide⟩) (t ⟨0, by decide⟩) (t ⟨2, by decide⟩))
  refine ⟨e, ?_, by decide, fun x y => ⟨?_, ?_, fun p hp => by omega⟩⟩
  · intro r ts hts
    let ts' : Fin 3 → Fin (σ.arity r) → Fin B.dom := fun j i =>
      if j.val = 0 then ts ⟨1, by decide⟩ i
      else if j.val = 1 then ts ⟨0, by decide⟩ i
      else ts ⟨2, by decide⟩ i
    have hts' : ∀ j : Fin 3, B.rel r (ts' j) = true := fun j => by
      fin_cases j
      · exact hts ⟨1, by decide⟩
      · exact hts ⟨0, by decide⟩
      · exact hts ⟨2, by decide⟩
    exact hm_poly r ts' hts'
  · change m (vec3 y y x) = x
    have hfun : vec3 y y x = fun i : Fin 3 => if i.val = 2 then x else y := by
      funext i; fin_cases i <;> rfl
    rw [hfun]
    exact (hm_law y x).2
  · change m (vec3 x y y) = x
    have hfun : vec3 x y y = fun i : Fin 3 => if i.val = 0 then x else y := by
      funext i; fin_cases i <;> rfl
    rw [hfun]
    exact (hm_law x y).1

/-- Every majority polymorphism yields a `3`-edge polymorphism `e(x₀, x₁, x₂, x₃) = maj(x₁, x₂, x₃)`. -/
theorem hasMajorityPoly_implies_kEdge3 {σ : RelSig} {B : RelStruct σ}
    (hmaj : HasMajorityPoly B) : HasKEdgePoly B 3 := by
  obtain ⟨m, hm_poly, hm_law⟩ := hmaj
  let e : (Fin 4 → Fin B.dom) → Fin B.dom := fun t =>
    m (vec3 (t ⟨1, by decide⟩) (t ⟨2, by decide⟩) (t ⟨3, by decide⟩))
  refine ⟨e, ?_, by decide, fun x y => ⟨?_, ?_, fun p hp => ?_⟩⟩
  · intro r ts hts
    let ts' : Fin 3 → Fin (σ.arity r) → Fin B.dom := fun j i =>
      if j.val = 0 then ts ⟨1, by decide⟩ i
      else if j.val = 1 then ts ⟨2, by decide⟩ i
      else ts ⟨3, by decide⟩ i
    have hts' : ∀ j : Fin 3, B.rel r (ts' j) = true := fun j => by
      fin_cases j
      · exact hts ⟨1, by decide⟩
      · exact hts ⟨2, by decide⟩
      · exact hts ⟨3, by decide⟩
    exact hm_poly r ts' hts'
  · change m (vec3 y x x) = x
    have hfun : vec3 y x x = fun i : Fin 3 => if i.val = 0 then y else x := by
      funext i; fin_cases i <;> rfl
    rw [hfun]
    exact (hm_law x y).2.2
  · change m (vec3 x y x) = x
    have hfun : vec3 x y x = fun i : Fin 3 => if i.val = 1 then y else x := by
      funext i; fin_cases i <;> rfl
    rw [hfun]
    exact (hm_law x y).2.1
  · have hp_lt : p.val < 3 + 1 := p.isLt
    have hp_val : p.val = 3 := by omega
    have hp3 : p = ⟨3, by decide⟩ := Fin.ext hp_val
    subst hp3
    change m (vec3 x x y) = x
    have hfun : vec3 x x y = fun i : Fin 3 => if i.val = 2 then y else x := by
      funext i; fin_cases i <;> rfl
    rw [hfun]
    exact (hm_law x y).1

/-- On any `2`-element domain (`B.dom = 2`), every majority polymorphism yields an idempotent
`4`-ary Siggers polymorphism `s(x₀, x₁, x₂, x₃) = m(x₁, x₂, x₃)` (since any three elements of
`Fin 2` contain a repeated value, collapsing `m(r, e, a) = m(a, r, e)`). -/
theorem hasMajorityPoly_fin2_implies_siggers4 {σ : RelSig} {B : RelStruct σ}
    (hdom : B.dom = 2) (hmaj : HasMajorityPoly B) : HasSiggers4Poly B := by
  obtain ⟨m, hm_poly, hm_law⟩ := hmaj
  let s : (Fin 4 → Fin B.dom) → Fin B.dom := fun t =>
    m (vec3 (t ⟨1, by decide⟩) (t ⟨2, by decide⟩) (t ⟨3, by decide⟩))
  refine ⟨s, ⟨?_, ?_⟩, ?_⟩
  · intro r ts hts
    let ts' : Fin 3 → Fin (σ.arity r) → Fin B.dom := fun j i =>
      if j.val = 0 then ts ⟨1, by decide⟩ i
      else if j.val = 1 then ts ⟨2, by decide⟩ i
      else ts ⟨3, by decide⟩ i
    have hts' : ∀ j : Fin 3, B.rel r (ts' j) = true := fun j => by
      fin_cases j
      · exact hts ⟨1, by decide⟩
      · exact hts ⟨2, by decide⟩
      · exact hts ⟨3, by decide⟩
    exact hm_poly r ts' hts'
  · intro x
    dsimp only [s]
    have hfun : vec3 x x x = fun i : Fin 3 => if i.val = 2 then x else x := by
      funext i; fin_cases i <;> rfl
    rw [hfun]
    exact (hm_law x x).1
  · intro a r e
    dsimp only [s]
    have hpair : a = r ∨ a = e ∨ r = e := by
      have ha := a.isLt; have hr := r.isLt; have he := e.isLt
      by_cases har : a = r
      · exact Or.inl har
      · by_cases hae : a = e
        · exact Or.inr (Or.inl hae)
        · have har_v : a.val ≠ r.val := fun h => har (Fin.ext h)
          have hae_v : a.val ≠ e.val := fun h => hae (Fin.ext h)
          exact Or.inr (Or.inr (Fin.ext (by omega)))
    have hvL : vec3 (vec4 a r e a ⟨1, by decide⟩) (vec4 a r e a ⟨2, by decide⟩)
        (vec4 a r e a ⟨3, by decide⟩) = vec3 r e a := rfl
    have hvR : vec3 (vec4 r a r e ⟨1, by decide⟩) (vec4 r a r e ⟨2, by decide⟩)
        (vec4 r a r e ⟨3, by decide⟩) = vec3 a r e := rfl
    rw [hvL, hvR]
    rcases hpair with rfl | rfl | rfl
    · have hL : vec3 a e a = fun i : Fin 3 => if i.val = 1 then e else a := by
        funext i; fin_cases i <;> rfl
      have hR : vec3 a a e = fun i : Fin 3 => if i.val = 2 then e else a := by
        funext i; fin_cases i <;> rfl
      rw [hL, hR, (hm_law a e).2.1, (hm_law a e).1]
    · have hL : vec3 r a a = fun i : Fin 3 => if i.val = 0 then r else a := by
        funext i; fin_cases i <;> rfl
      have hR : vec3 a r a = fun i : Fin 3 => if i.val = 1 then r else a := by
        funext i; fin_cases i <;> rfl
      rw [hL, hR, (hm_law a r).2.2, (hm_law a r).2.1]
    · have hL : vec3 r r a = fun i : Fin 3 => if i.val = 2 then a else r := by
        funext i; fin_cases i <;> rfl
      have hR : vec3 a r r = fun i : Fin 3 => if i.val = 0 then a else r := by
        funext i; fin_cases i <;> rfl
      rw [hL, hR, (hm_law r a).1, (hm_law r a).2.2]

/-- `twoSatStruct` admits an idempotent `4`-ary Siggers polymorphism. -/
theorem twoSatStruct_hasSiggers4 : HasSiggers4Poly twoSatStruct :=
  hasMajorityPoly_fin2_implies_siggers4 rfl twoSatStruct_hasMajority

/-- `horn3Struct` admits an idempotent `4`-ary Siggers polymorphism. -/
theorem horn3Struct_hasSiggers4 : HasSiggers4Poly horn3Struct :=
  hasSemilatticePoly_implies_siggers4 horn3Struct_hasSemilattice

/-- `lin2_8Struct` admits an idempotent `4`-ary Siggers polymorphism. -/
theorem lin2_8Struct_hasSiggers4 : HasSiggers4Poly lin2_8Struct :=
  hasMaltsevPoly_implies_siggers4 lin2_8Struct_poly_class.1

/-- `lin3_8Struct` admits an idempotent `4`-ary Siggers polymorphism. -/
theorem lin3_8Struct_hasSiggers4 : HasSiggers4Poly lin3_8Struct :=
  hasMaltsevPoly_implies_siggers4 lin3_8Struct_poly_class.1

/-- **Polymorphism Preservation under `pp`-Definitions (`siggers4_preserves_ppDef`):**
whenever `B'` is `pp`-definable in `B` and `B` has an idempotent `4`-ary Siggers polymorphism,
so does `B'`. -/
theorem siggers4_preserves_ppDef {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (D : PPDefWitness B B') (hs : HasSiggers4Poly B) : HasSiggers4Poly B' := by
  obtain ⟨s, ⟨hs_poly, hs_idem⟩, hs_sig⟩ := hs
  let s' : (Fin 4 → Fin B'.dom) → Fin B'.dom := fun t =>
    Fin.cast D.domEq.symm (s (fun j => Fin.cast D.domEq (t j)))
  refine ⟨s', ⟨polymorphism_preserves_ppDef D hs_poly, ?_⟩, ?_⟩
  · intro x
    dsimp only [s']
    rw [hs_idem (Fin.cast D.domEq x)]
    simp
  · intro a r e
    dsimp only [s']
    congr 1
    have h1 : (fun j : Fin 4 => Fin.cast D.domEq (vec4 a r e a j)) =
        vec4 (Fin.cast D.domEq a) (Fin.cast D.domEq r)
             (Fin.cast D.domEq e) (Fin.cast D.domEq a) := by
      funext j; fin_cases j <;> rfl
    have h2 : (fun j : Fin 4 => Fin.cast D.domEq (vec4 r a r e j)) =
        vec4 (Fin.cast D.domEq r) (Fin.cast D.domEq a)
             (Fin.cast D.domEq r) (Fin.cast D.domEq e) := by
      funext j; fin_cases j <;> rfl
    rw [h1, h2]
    exact hs_sig (Fin.cast D.domEq a) (Fin.cast D.domEq r) (Fin.cast D.domEq e)

/-- **Idempotent Polymorphism Invariance under `pp`-Interpretations
(`polymorphism_preserves_ppInterp`):** whenever `B'` is `pp`-interpretable in `B` via `I` and
`f` is an idempotent `k`-ary polymorphism of `B`, the induced coordinatewise operation on `B'`
via `I.proj ∘ f ∘ I.sec` is a well-defined idempotent `k`-ary polymorphism of `B'`. -/
theorem polymorphism_preserves_ppInterp {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') {k : Nat} {f : (Fin k → Fin B.dom) → Fin B.dom}
    (hf : IsPolymorphism B k f) (hidem : IsIdempotent B.dom k f) :
    ∃ f' : (Fin k → Fin B'.dom) → Fin B'.dom,
      IsIdempotentPolymorphism B' k f' ∧
      (∀ t : Fin k → Fin B'.dom,
        I.proj (fun i => f (fun j => I.sec (t j) i)) = some (f' t)) := by
  classical
  have hsome : ∀ t : Fin k → Fin B'.dom,
      (I.proj (fun i => f (fun j => I.sec (t j) i))).isSome = true := by
    intro t
    rw [← I.dom_spec]
    exact polymorphism_preserves_ppFormula hf I.domFormula
      (fun j => I.sec (t j)) (fun j => (I.dom_spec _).mpr (by rw [I.proj_sec]; rfl))
  let f' : (Fin k → Fin B'.dom) → Fin B'.dom := fun t =>
    (I.proj (fun i => f (fun j => I.sec (t j) i))).get (hsome t)
  have hf'_spec : ∀ t, I.proj (fun i => f (fun j => I.sec (t j) i)) = some (f' t) :=
    fun t => (Option.some_get (hsome t)).symm
  refine ⟨f', ⟨?_, ?_⟩, hf'_spec⟩
  · intro r' ts hts
    let mat : Fin k → Fin (σ'.arity r' * I.dim) → Fin B.dom :=
      fun j => flattenBlock (fun u => I.sec (ts j u))
    have hmat : ∀ j : Fin k, (I.relFormula r').eval B (mat j) := by
      intro j
      dsimp only [mat]
      rw [I.rel_spec]
      exact ⟨ts j, fun u => I.proj_sec (ts j u), hts j⟩
    have hpres := polymorphism_preserves_ppFormula hf (I.relFormula r') mat hmat
    have hflat : (fun idx : Fin (σ'.arity r' * I.dim) => f (fun j => mat j idx)) =
        flattenBlock (fun u i => f (fun j => I.sec (ts j u) i)) := by
      funext idx
      dsimp only [mat, flattenBlock]
      split_ifs with hdim
      · rfl
      · exact False.elim (hdim I.dim_pos)
    rw [hflat, I.rel_spec] at hpres
    obtain ⟨b', hb', hrel'⟩ := hpres
    have hbeq : b' = fun u => f' (fun j => ts j u) := by
      funext u
      have hu1 := hb' u
      have hu2 := hf'_spec (fun j => ts j u)
      rw [hu1] at hu2
      injection hu2
    rwa [← hbeq]
  · intro x
    have hx := hf'_spec (fun _ => x)
    have hid : (fun i => f (fun _ : Fin k => I.sec x i)) = I.sec x := by
      funext i; exact hidem (I.sec x i)
    rw [hid, I.proj_sec] at hx
    injection hx with hx_eq
    exact hx_eq.symm

/-- **Siggers Invariance under `pp`-Interpretations (`siggers4_preserves_ppInterp`):**
whenever `B'` is `pp`-interpretable in `B` and `B` admits an idempotent `4`-ary Siggers
polymorphism, so does `B'`. -/
theorem siggers4_preserves_ppInterp {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (I : PPInterpWitness B B') (hs : HasSiggers4Poly B) : HasSiggers4Poly B' := by
  obtain ⟨s, ⟨hs_poly, hs_idem⟩, hs_sig⟩ := hs
  obtain ⟨s', hs'_idem, hs'_spec⟩ := polymorphism_preserves_ppInterp I hs_poly hs_idem
  refine ⟨s', hs'_idem, fun a r e => ?_⟩
  have ha := hs'_spec (vec4 a r e a)
  have hr := hs'_spec (vec4 r a r e)
  have hcoord : (fun i => s (fun j => I.sec (vec4 a r e a j) i)) =
      fun i => s (fun j => I.sec (vec4 r a r e j) i) := by
    funext i
    have hL : (fun j : Fin 4 => I.sec (vec4 a r e a j) i) =
        vec4 (I.sec a i) (I.sec r i) (I.sec e i) (I.sec a i) := by
      funext j; fin_cases j <;> rfl
    have hR : (fun j : Fin 4 => I.sec (vec4 r a r e j) i) =
        vec4 (I.sec r i) (I.sec a i) (I.sec r i) (I.sec e i) := by
      funext j; fin_cases j <;> rfl
    rw [hL, hR]
    exact hs_sig (I.sec a i) (I.sec r i) (I.sec e i)
  rw [hcoord, hr] at ha
  injection ha with heq
  exact heq.symm

/-- **Siggers Invariance under `pp`-Constructibility (`siggers4_preserves_ppConstruct`):**
if `B'` is `pp`-constructible from `B` (`HasPPConstruct B B'`) and `B'` is a finite core
(`IsCore B'`), then `HasSiggers4Poly B → HasSiggers4Poly B'`. -/
theorem siggers4_preserves_ppConstruct {σ σ' : RelSig} {B : RelStruct σ} {B' : RelStruct σ'}
    (hc : HasPPConstruct B B') (hcore : IsCore B') (hs : HasSiggers4Poly B) :
    HasSiggers4Poly B' := by
  obtain ⟨C, ⟨I⟩, ⟨⟨f⟩, ⟨g⟩⟩⟩ := hc
  obtain ⟨sC, ⟨hsC_poly, hsC_idem⟩, hsC_sig⟩ := siggers4_preserves_ppInterp I hs
  let e : Hom B' B' := f.comp g
  obtain ⟨einv, _, he_right⟩ := core_endomorphism_inv hcore e
  let g' : Hom B' C := g.comp einv
  have hsec : ∀ b' : Fin B'.dom, f.toFun (g'.toFun b') = b' := by
    intro b'
    change (f.comp g).toFun (einv.toFun b') = b'
    exact he_right b'
  let s' : (Fin 4 → Fin B'.dom) → Fin B'.dom := fun t =>
    f.toFun (sC (fun j => g'.toFun (t j)))
  refine ⟨s', ⟨?_, ?_⟩, ?_⟩
  · intro r' ts hts
    have hC : C.rel r' (fun i => sC (fun j => g'.toFun (ts j i))) = true :=
      hsC_poly r' (fun j i => g'.toFun (ts j i)) (fun j => g'.map_rel r' (ts j) (hts j))
    exact f.map_rel r' _ hC
  · intro x
    dsimp only [s']
    rw [hsC_idem (g'.toFun x)]
    exact hsec x
  · intro a r e0
    dsimp only [s']
    congr 1
    have h1 : (fun j : Fin 4 => g'.toFun (vec4 a r e0 a j)) =
        vec4 (g'.toFun a) (g'.toFun r) (g'.toFun e0) (g'.toFun a) := by
      funext j; fin_cases j <;> rfl
    have h2 : (fun j : Fin 4 => g'.toFun (vec4 r a r e0 j)) =
        vec4 (g'.toFun r) (g'.toFun a) (g'.toFun r) (g'.toFun e0) := by
      funext j; fin_cases j <;> rfl
    rw [h1, h2]
    exact hsC_sig (g'.toFun a) (g'.toFun r) (g'.toFun e0)

/-! ## Section 3: Kernel `decide` Counterexample Witnesses & Non-Tractability Obstructions -/

/-- Constant-zero `4`-ary operation `s(x₀, x₁, x₂, x₃) = 0` on `Fin d` (`0 < d`). -/
def constZeroOp (d : Nat) (hd : 0 < d) : (Fin 4 → Fin d) → Fin d :=
  fun _ => ⟨0, hd⟩

/-- **Non-Idempotent Siggers Trap (`constZeroOp_isSiggers4`):**
the constant-zero operation `s = 0` satisfies the `4`-ary Siggers identity `s(a, r, e, a) =
s(r, a, r, e)` vacuously on `Fin 2` (verified by `decide`), even though it is non-idempotent
(`s(1, 1, 1, 1) = 0 ≠ 1`). -/
theorem constZeroOp_isSiggers4 :
    IsSiggers4 (constZeroOp 2 (by decide)) ∧
    ¬ IsIdempotent 2 4 (constZeroOp 2 (by decide)) := by
  constructor
  · decide
  · intro hid
    have h1 := hid ⟨1, by decide⟩
    exact absurd h1 (by decide)

/-- **`constZeroOp` Breaks `1-in-3-SAT` (`constZeroOp_breaks_oneInThree`):**
even though `constZeroOp` satisfies `IsSiggers4`, it does NOT preserve `oneInThreeStruct`
(verified by `decide`), demonstrating that `IsSiggers4` without `IsPolymorphism` is vacuous. -/
theorem constZeroOp_breaks_oneInThree :
    ¬ IsPolymorphism oneInThreeStruct 4 (constZeroOp 2 (by decide)) := by
  intro hpoly
  have h1 := hpoly ⟨0, by decide⟩
    (fun _ => vec3 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)
    (fun _ => by decide)
  exact absurd h1 (by decide)

/-- **`0`-Valid Horn Structure (`zeroValidHornStruct`):**
singleton signature with the ternary Horn implication `x₀ ∧ x₁ → x₂` (`¬x₀ ∨ ¬x₁ ∨ x₂`),
which is preserved by the constant-zero operation yet lacks positive unit clauses. -/
def zeroValidHornStruct : RelStruct ⟨1, fun _ => 3⟩ where
  dom := 2
  dom_pos := by decide
  rel _ t := decide ((t ⟨0, Nat.zero_lt_succ 2⟩).val = 0 ∨ (t ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩).val = 0 ∨
    (t ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩).val = 1)

/-- **`constZeroOp` Breaks `horn3Struct` (`constZeroOp_breaks_horn3`):**
since `horn3Struct` is a core (it includes the unit constraint `x = 1`), `constZeroOp` fails to
preserve `horn3Struct`. -/
theorem constZeroOp_breaks_horn3 :
    ¬ IsPolymorphism horn3Struct 4 (constZeroOp 2 (by decide)) := by
  intro hpoly
  have h1 := hpoly ⟨0, by decide⟩ (fun _ _ => ⟨1, by decide⟩) (fun _ => by decide)
  exact absurd h1 (by decide)

/-- **`constZeroOp` Preserves `0`-Valid Horn (`constZeroOp_preserves_zeroValidHorn`):**
on a `0`-valid template like `zeroValidHornStruct`, `constZeroOp` is a non-idempotent `IsSiggers4`
polymorphism (verified by `decide`), illustrating why `IsIdempotent` / `IsCore` is mandatory to
separate genuine tractability from collapsing constant operations. -/
theorem constZeroOp_preserves_zeroValidHorn :
    IsPolymorphism zeroValidHornStruct 4 (constZeroOp 2 (by decide)) ∧
    IsSiggers4 (constZeroOp 2 (by decide)) ∧
    ¬ IsIdempotent 2 4 (constZeroOp 2 (by decide)) := by
  have hzero : zeroValidHornStruct.rel ⟨0, by decide⟩ (fun _ => ⟨0, by decide⟩) = true := by
    decide
  refine ⟨fun r ts _ => ?_, constZeroOp_isSiggers4⟩
  have hr : r = ⟨0, by decide⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp r.isLt))
  subst hr
  exact hzero

/-- **Complete `1-in-3-SAT` Siggers Obstruction (`oneInThreeStruct_no_siggers4`):**
`oneInThreeStruct` admits **no** `4`-ary Siggers polymorphism at all (even without requiring
idempotence on `1`), and in particular `¬ HasSiggers4Poly oneInThreeStruct`. -/
theorem oneInThreeStruct_no_siggers4 :
    (∀ s : (Fin 4 → Fin 2) → Fin 2, IsPolymorphism oneInThreeStruct 4 s → ¬ IsSiggers4 s) ∧
    ¬ HasSiggers4Poly oneInThreeStruct := by
  have hmain : ∀ s : (Fin 4 → Fin 2) → Fin 2,
      IsPolymorphism oneInThreeStruct 4 s → ¬ IsSiggers4 s := by
    intro s hpoly hsig
    let z : Fin 2 := ⟨0, by decide⟩
    let o : Fin 2 := ⟨1, by decide⟩
    have hrel : ∀ t : Fin 3 → Fin 2,
        oneInThreeStruct.rel ⟨0, by decide⟩ t = true ↔
          (t = vec3 o z z ∨ t = vec3 z o z ∨ t = vec3 z z o) := by
      intro t
      constructor
      · intro ht
        have hsum : (t ⟨0, by decide⟩).val + (t ⟨1, by decide⟩).val +
            (t ⟨2, by decide⟩).val = 1 := by
          simpa [oneInThreeStruct, PNP.CSPProofComplexityCore.oneInThreeTemplate,
            PNP.CSPProofComplexityCore.oneInThreeRel] using of_decide_eq_true ht
        have hfin2 : ∀ x : Fin 2, x = z ∨ x = o := fun x => by
          rcases x with ⟨v, hv⟩
          have hv' : v = 0 ∨ v = 1 := by omega
          rcases hv' with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hfin2 (t ⟨0, by decide⟩) with h0 | h0 <;>
          rcases hfin2 (t ⟨1, by decide⟩) with h1 | h1 <;>
          rcases hfin2 (t ⟨2, by decide⟩) with h2 | h2
        · rw [h0, h1, h2] at hsum; exact absurd hsum (by decide)
        · right; right; funext i; fin_cases i <;> [exact h0; exact h1; exact h2]
        · right; left; funext i; fin_cases i <;> [exact h0; exact h1; exact h2]
        · rw [h0, h1, h2] at hsum; exact absurd hsum (by decide)
        · left; funext i; fin_cases i <;> [exact h0; exact h1; exact h2]
        · rw [h0, h1, h2] at hsum; exact absurd hsum (by decide)
        · rw [h0, h1, h2] at hsum; exact absurd hsum (by decide)
        · rw [h0, h1, h2] at hsum; exact absurd hsum (by decide)
      · rintro (rfl | rfl | rfl) <;> decide
    have hpoly' : ∀ ts : Fin 4 → (Fin 3 → Fin 2),
        (∀ j : Fin 4, oneInThreeStruct.rel ⟨0, by decide⟩ (ts j) = true) →
        oneInThreeStruct.rel ⟨0, by decide⟩ (fun i => s fun j => ts j i) = true :=
      hpoly ⟨0, by decide⟩
    have hcol0 : (fun i : Fin 3 => s (fun j => vec4 (vec3 o z z) (vec3 o z z) (vec3 o z z)
        (vec3 o z z) j i)) = vec3 (s (vec4 o o o o)) (s (vec4 z z z z)) (s (vec4 z z z z)) := by
      funext i; fin_cases i <;> (simp only [vec3, vec4]; congr 1; funext j; fin_cases j <;> rfl)
    have hstep0 :
        vec3 (s (vec4 o o o o)) (s (vec4 z z z z)) (s (vec4 z z z z)) = vec3 o z z ∨
        vec3 (s (vec4 o o o o)) (s (vec4 z z z z)) (s (vec4 z z z z)) = vec3 z o z ∨
        vec3 (s (vec4 o o o o)) (s (vec4 z z z z)) (s (vec4 z z z z)) = vec3 z z o := by
      rw [← hcol0]
      exact (hrel _).mp (hpoly'
        (vec4 (vec3 o z z) (vec3 o z z) (vec3 o z z) (vec3 o z z))
        (fun j => by fin_cases j <;> decide))
    have hs_zzzz : s (vec4 z z z z) = z := by
      rcases hstep0 with h | h | h
      · simpa [vec3] using congrFun h ⟨1, by decide⟩
      · have h1 : s (vec4 z z z z) = o := by simpa [vec3] using congrFun h ⟨1, by decide⟩
        have h2 : s (vec4 z z z z) = z := by simpa [vec3] using congrFun h ⟨2, by decide⟩
        exact h2
      · have h1 : s (vec4 z z z z) = z := by simpa [vec3] using congrFun h ⟨1, by decide⟩
        exact h1
    have hsig1 : s (vec4 o z z o) = s (vec4 z o z z) := hsig o z z
    have hcol10 : (fun i : Fin 3 => s (fun j => vec4 (vec3 o z z) (vec3 z o z) (vec3 z z o)
        (vec3 o z z) j i)) = vec3 (s (vec4 o z z o)) (s (vec4 z o z z)) (s (vec4 z z o z)) := by
      funext i; fin_cases i <;> (simp only [vec3, vec4]; congr 1; funext j; fin_cases j <;> rfl)
    have hstep1 :
        vec3 (s (vec4 o z z o)) (s (vec4 z o z z)) (s (vec4 z z o z)) = vec3 o z z ∨
        vec3 (s (vec4 o z z o)) (s (vec4 z o z z)) (s (vec4 z z o z)) = vec3 z o z ∨
        vec3 (s (vec4 o z z o)) (s (vec4 z o z z)) (s (vec4 z z o z)) = vec3 z z o := by
      rw [← hcol10]
      exact (hrel _).mp (hpoly'
        (vec4 (vec3 o z z) (vec3 z o z) (vec3 z z o) (vec3 o z z))
        (fun j => by fin_cases j <;> decide))
    have hs_oozz : s (vec4 o z z o) = z ∧ s (vec4 z o z z) = z ∧ s (vec4 z z o z) = o := by
      rcases hstep1 with h | h | h
      · have h0 : s (vec4 o z z o) = o := by simpa [vec3] using congrFun h ⟨0, by decide⟩
        have h1 : s (vec4 z o z z) = z := by simpa [vec3] using congrFun h ⟨1, by decide⟩
        have hcontra : o = z := h0.symm.trans (hsig1.trans h1)
        exact absurd hcontra (by decide)
      · have h0 : s (vec4 o z z o) = z := by simpa [vec3] using congrFun h ⟨0, by decide⟩
        have h1 : s (vec4 z o z z) = o := by simpa [vec3] using congrFun h ⟨1, by decide⟩
        have hcontra : z = o := h0.symm.trans (hsig1.trans h1)
        exact absurd hcontra (by decide)
      · exact ⟨by simpa [vec3] using congrFun h ⟨0, by decide⟩,
          by simpa [vec3] using congrFun h ⟨1, by decide⟩,
          by simpa [vec3] using congrFun h ⟨2, by decide⟩⟩
    have hcol2 : (fun i : Fin 3 => s (fun j => vec4 (vec3 o z z) (vec3 z o z) (vec3 z o z)
        (vec3 o z z) j i)) = vec3 (s (vec4 o z z o)) (s (vec4 z o o z)) (s (vec4 z z z z)) := by
      funext i; fin_cases i <;> (simp only [vec3, vec4]; congr 1; funext j; fin_cases j <;> rfl)
    have hstep2 :
        vec3 (s (vec4 o z z o)) (s (vec4 z o o z)) (s (vec4 z z z z)) = vec3 o z z ∨
        vec3 (s (vec4 o z z o)) (s (vec4 z o o z)) (s (vec4 z z z z)) = vec3 z o z ∨
        vec3 (s (vec4 o z z o)) (s (vec4 z o o z)) (s (vec4 z z z z)) = vec3 z z o := by
      rw [← hcol2]
      exact (hrel _).mp (hpoly'
        (vec4 (vec3 o z z) (vec3 z o z) (vec3 z o z) (vec3 o z z))
        (fun j => by fin_cases j <;> decide))
    have hs_zooz : s (vec4 z o o z) = o := by
      rcases hstep2 with h | h | h
      · have h0 : s (vec4 o z z o) = o := by simpa [vec3] using congrFun h ⟨0, by decide⟩
        exact absurd (hs_oozz.1.symm.trans h0) (by decide)
      · simpa [vec3] using congrFun h ⟨1, by decide⟩
      · have h2 : s (vec4 z z z z) = o := by simpa [vec3] using congrFun h ⟨2, by decide⟩
        exact absurd (hs_zzzz.symm.trans h2) (by decide)
    have hs_zozo : s (vec4 z o z o) = o := by
      have h3 := hsig o z o
      have h4 := hsig z o o
      exact h3.symm.trans (h4.symm.trans hs_zooz)
    have hcol3 : (fun i : Fin 3 => s (fun j => vec4 (vec3 z z o) (vec3 o z z) (vec3 z o z)
        (vec3 o z z) j i)) = vec3 (s (vec4 z o z o)) (s (vec4 z z o z)) (s (vec4 o z z z)) := by
      funext i; fin_cases i <;> (simp only [vec3, vec4]; congr 1; funext j; fin_cases j <;> rfl)
    have hstep3 :
        vec3 (s (vec4 z o z o)) (s (vec4 z z o z)) (s (vec4 o z z z)) = vec3 o z z ∨
        vec3 (s (vec4 z o z o)) (s (vec4 z z o z)) (s (vec4 o z z z)) = vec3 z o z ∨
        vec3 (s (vec4 z o z o)) (s (vec4 z z o z)) (s (vec4 o z z z)) = vec3 z z o := by
      rw [← hcol3]
      exact (hrel _).mp (hpoly'
        (vec4 (vec3 z z o) (vec3 o z z) (vec3 z o z) (vec3 o z z))
        (fun j => by fin_cases j <;> decide))
    rcases hstep3 with h | h | h
    · have h1 : s (vec4 z z o z) = z := by simpa [vec3] using congrFun h ⟨1, by decide⟩
      exact absurd (hs_oozz.2.2.symm.trans h1) (by decide)
    · have h0 : s (vec4 z o z o) = z := by simpa [vec3] using congrFun h ⟨0, by decide⟩
      exact absurd (hs_zozo.symm.trans h0) (by decide)
    · have h0 : s (vec4 z o z o) = z := by simpa [vec3] using congrFun h ⟨0, by decide⟩
      exact absurd (hs_zozo.symm.trans h0) (by decide)
  exact ⟨hmain, fun ⟨s, ⟨hp, _⟩, hsig⟩ => hmain s hp hsig⟩

/-- Reduced `WNU_3` configuration on `Fin 3`, encoding `(g(0,1), g(1,0), g(1,2), g(2,1), f(0,1,2))`
where `g(x, y) := f(x, x, y) = f(x, y, x) = f(y, x, x)`. -/
def wnu3TablePreservesK3 (g01 g10 g12 g21 t012 : Fin 3) : Bool :=
  decide (g01 ≠ 2) &&
  decide (g10 ≠ 2) &&
  decide (g12 ≠ 0) &&
  decide (g21 ≠ 0) &&
  decide (g01 ≠ g10) &&
  decide (g12 ≠ g21) &&
  decide (t012 ≠ g01) &&
  decide (t012 ≠ g10) &&
  decide (t012 ≠ g12) &&
  decide (t012 ≠ g21)

/-- **Kernel `decide` `K_3` `WNU_3` Obstruction Witness (`wnu3_threeColor_decide_witness`):**
exhaustively verifies by `decide` over all `3^5 = 243` reduced `WNU_3` tables on `Fin 3` that
zero configurations satisfy the `K_3` preservation constraints. -/
theorem wnu3_threeColor_decide_witness :
    ∀ g01 g10 g12 g21 t012 : Fin 3, wnu3TablePreservesK3 g01 g10 g12 g21 t012 = false := by
  decide

/-- **Complete `K_3` (3-Coloring) `WNU_3` Obstruction (`threeColorStruct_no_idempotent_wnu3`):**
zero idempotent `WNU_3` operations preserve `threeColorStruct` (`K_3`). -/
theorem threeColorStruct_no_idempotent_wnu3 :
    ¬ HasWNUPoly threeColorStruct 3 := by
  rintro ⟨f, hpoly, _, hidem, hwnu⟩
  let c0 : Fin 3 := ⟨0, by decide⟩
  let c1 : Fin 3 := ⟨1, by decide⟩
  let c2 : Fin 3 := ⟨2, by decide⟩
  have hk3 : ∀ a b : Fin 3, threeColorStruct.rel ⟨0, by decide⟩ (vec2 a b) = true ↔ a ≠ b := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  have hpoly' : ∀ ts : Fin 3 → (Fin 2 → Fin 3),
      (∀ j : Fin 3, threeColorStruct.rel ⟨0, by decide⟩ (ts j) = true) →
      threeColorStruct.rel ⟨0, by decide⟩ (fun i => f fun j => ts j i) = true :=
    hpoly ⟨0, by decide⟩
  have hpres : ∀ a b c a' b' c' : Fin 3,
      a ≠ a' → b ≠ b' → c ≠ c' → f (vec3 a b c) ≠ f (vec3 a' b' c') := by
    intro a b c a' b' c' ha hb hc
    have hr := hpoly' (vec3 (vec2 a a') (vec2 b b') (vec2 c c'))
      (fun j => by
        fin_cases j
        · exact (hk3 _ _).mpr ha
        · exact (hk3 _ _).mpr hb
        · exact (hk3 _ _).mpr hc)
    have hcol : (fun i : Fin 2 => f (fun j => vec3 (vec2 a a') (vec2 b b') (vec2 c c') j i)) =
        vec2 (f (vec3 a b c)) (f (vec3 a' b' c')) := by
      funext i; fin_cases i <;> (simp only [vec2, vec3]; congr 1; funext j; fin_cases j <;> rfl)
    rw [hcol] at hr
    exact (hk3 _ _).mp hr
  have hg_sym : ∀ x y : Fin 3,
      f (vec3 x x y) = f (vec3 x y x) ∧ f (vec3 x x y) = f (vec3 y x x) := by
    intro x y
    have h1 := hwnu x y ⟨2, by decide⟩ ⟨1, by decide⟩
    have h2 := hwnu x y ⟨2, by decide⟩ ⟨0, by decide⟩
    have hf2 : (fun i : Fin 3 => if i = ⟨2, by decide⟩ then y else x) = vec3 x x y := by
      funext i; fin_cases i <;> rfl
    have hf1 : (fun i : Fin 3 => if i = ⟨1, by decide⟩ then y else x) = vec3 x y x := by
      funext i; fin_cases i <;> rfl
    have hf0 : (fun i : Fin 3 => if i = ⟨0, by decide⟩ then y else x) = vec3 y x x := by
      funext i; fin_cases i <;> rfl
    rw [hf2, hf1] at h1
    rw [hf2, hf0] at h2
    exact ⟨h1, h2⟩
  have hc000 : f (vec3 c0 c0 c0) = c0 := by
    have h : vec3 c0 c0 c0 = fun _ => c0 := by funext i; fin_cases i <;> rfl
    rw [h]; exact hidem c0
  have hc111 : f (vec3 c1 c1 c1) = c1 := by
    have h : vec3 c1 c1 c1 = fun _ => c1 := by funext i; fin_cases i <;> rfl
    rw [h]; exact hidem c1
  have hc222 : f (vec3 c2 c2 c2) = c2 := by
    have h : vec3 c2 c2 c2 = fun _ => c2 := by funext i; fin_cases i <;> rfl
    rw [h]; exact hidem c2
  have hg01_ne2 : f (vec3 c0 c0 c1) ≠ c2 := by
    rw [← hc222]; exact hpres c0 c0 c1 c2 c2 c2 (by decide) (by decide) (by decide)
  have hg10_ne2 : f (vec3 c1 c1 c0) ≠ c2 := by
    rw [← hc222]; exact hpres c1 c1 c0 c2 c2 c2 (by decide) (by decide) (by decide)
  have hg12_ne0 : f (vec3 c1 c1 c2) ≠ c0 := by
    rw [← hc000]; exact hpres c1 c1 c2 c0 c0 c0 (by decide) (by decide) (by decide)
  have hg21_ne0 : f (vec3 c2 c2 c1) ≠ c0 := by
    rw [← hc000]; exact hpres c2 c2 c1 c0 c0 c0 (by decide) (by decide) (by decide)
  have hg01_10 : f (vec3 c0 c0 c1) ≠ f (vec3 c1 c1 c0) :=
    hpres c0 c0 c1 c1 c1 c0 (by decide) (by decide) (by decide)
  have hg12_21 : f (vec3 c1 c1 c2) ≠ f (vec3 c2 c2 c1) :=
    hpres c1 c1 c2 c2 c2 c1 (by decide) (by decide) (by decide)
  have ht_01 : f (vec3 c0 c1 c2) ≠ f (vec3 c0 c0 c1) := by
    rw [(hg_sym c0 c1).2]
    exact hpres c0 c1 c2 c1 c0 c0 (by decide) (by decide) (by decide)
  have ht_10 : f (vec3 c0 c1 c2) ≠ f (vec3 c1 c1 c0) := by
    rw [(hg_sym c1 c0).1]
    exact hpres c0 c1 c2 c1 c0 c1 (by decide) (by decide) (by decide)
  have ht_12 : f (vec3 c0 c1 c2) ≠ f (vec3 c1 c1 c2) := by
    rw [(hg_sym c1 c2).1]
    exact hpres c0 c1 c2 c1 c2 c1 (by decide) (by decide) (by decide)
  have ht_21 : f (vec3 c0 c1 c2) ≠ f (vec3 c2 c2 c1) :=
    hpres c0 c1 c2 c2 c2 c1 (by decide) (by decide) (by decide)
  have hw := wnu3_threeColor_decide_witness
    (f (vec3 c0 c0 c1)) (f (vec3 c1 c1 c0))
    (f (vec3 c1 c1 c2)) (f (vec3 c2 c2 c1)) (f (vec3 c0 c1 c2))
  simp only [wnu3TablePreservesK3, Bool.and_eq_false_iff, decide_eq_false_iff_not, ne_eq,
    Decidable.not_not] at hw
  rcases hw with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact hg01_ne2 h
  · exact hg10_ne2 h
  · exact hg12_ne0 h
  · exact hg21_ne0 h
  · exact hg01_10 h
  · exact hg12_21 h
  · exact ht_01 h
  · exact ht_10 h
  · exact ht_12 h
  · exact ht_21 h

/-! ## Section 4: Barto–Kozik Absorbing Subalgebras (`B ⊴ A`) -/

/-- A subset `B : Fin d → Bool` is a **subalgebra** with respect to a `k`-ary operation
`t : (Fin k → Fin d) → Fin d` when `B` is closed under `t`. -/
def IsSubalgebra {d k : Nat} (t : (Fin k → Fin d) → Fin d) (B : Fin d → Bool) : Prop :=
  ∀ x : Fin k → Fin d, (∀ i : Fin k, B (x i) = true) → B (t x) = true

/-- Operation `t` (`k`-ary) **absorbs** `B` inside `A` when whenever `x : Fin k → Fin d` takes
values in `A` and at least `k - 1` coordinates lie in `B`, `t x` lies in `B`. -/
def Absorbs {d k : Nat} (t : (Fin k → Fin d) → Fin d) (A B : Fin d → Bool) : Prop :=
  IsSubalgebra t A ∧
  IsSubalgebra t B ∧
  ∀ (x : Fin k → Fin d) (i₀ : Fin k),
    (∀ i : Fin k, A (x i) = true) →
    (∀ i : Fin k, i ≠ i₀ → B (x i) = true) →
    B (t x) = true

/-- `B` is an **absorbing subalgebra** of `A` (`B ⊴ A`) with respect to an algebra of
operations `ops` on `Fin d` if `B ⊆ A` and some `k`-ary (`2 ≤ k`) operation in `ops`
absorbs `B` inside `A`. -/
def IsAbsorbingSubalgebra {d : Nat} (ops : ∀ k : Nat, ((Fin k → Fin d) → Fin d) → Prop)
    (A B : Fin d → Bool) : Prop :=
  (∀ x, B x = true → A x = true) ∧
  ∃ (k : Nat) (t : (Fin k → Fin d) → Fin d), 2 ≤ k ∧ ops k t ∧ Absorbs t A B

/-- Star composition `(t₁ ⋆ t₂)` of a `k₁`-ary operation `t₁` and a `k₂`-ary operation `t₂`,
forming a `(k₁ * k₂)`-ary operation `t₁(t₂(x_{0,0}, …), …, t₂(x_{k₁-1,0}, …))`. -/
def opStar {d k₁ k₂ : Nat}
    (t₁ : (Fin k₁ → Fin d) → Fin d) (t₂ : (Fin k₂ → Fin d) → Fin d) :
    (Fin (k₁ * k₂) → Fin d) → Fin d :=
  fun x =>
    if hk₂ : 0 < k₂ then
      t₁ fun i : Fin k₁ =>
        t₂ fun j : Fin k₂ =>
          x ⟨i.val * k₂ + j.val, by
            have h1 : (i.val + 1) * k₂ ≤ k₁ * k₂ := Nat.mul_le_mul_right k₂ i.isLt
            have h2 : i.val * k₂ + j.val < (i.val + 1) * k₂ := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
            exact Nat.lt_of_lt_of_le h2 h1⟩
    else
      t₁ fun _ => t₂ fun j => Fin.elim0 (Fin.cast (Nat.eq_zero_of_not_pos hk₂) j)

/-- `opStar` preserves polymorphism closure: if `t₁` and `t₂` are polymorphisms of `S`,
then `opStar t₁ t₂` is also a polymorphism of `S`. -/
theorem opStar_isPolymorphism {σ : RelSig} {S : RelStruct σ} {k₁ k₂ : Nat}
    {t₁ : (Fin k₁ → Fin S.dom) → Fin S.dom} {t₂ : (Fin k₂ → Fin S.dom) → Fin S.dom}
    (h₁ : IsPolymorphism S k₁ t₁) (h₂ : IsPolymorphism S k₂ t₂) :
    IsPolymorphism S (k₁ * k₂) (opStar t₁ t₂) := by
  intro r ts hts
  by_cases hk₂ : 0 < k₂
  · have hrow : ∀ i : Fin k₁, S.rel r (fun u => t₂ (fun j => ts ⟨i.val * k₂ + j.val, by
        have h1 : (i.val + 1) * k₂ ≤ k₁ * k₂ := Nat.mul_le_mul_right k₂ i.isLt
        have h2 : i.val * k₂ + j.val < (i.val + 1) * k₂ := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
        exact Nat.lt_of_lt_of_le h2 h1⟩ u)) = true :=
      fun i => h₂ r _ fun j => hts _
    have houter := h₁ r _ hrow
    simpa [opStar, hk₂] using houter
  · have hk₂0 : k₂ = 0 := Nat.eq_zero_of_not_pos hk₂
    subst hk₂0
    have h0 : ∀ _ : Fin k₁, S.rel r (fun _ => t₂ Fin.elim0) = true := fun _ =>
      h₂ r (fun j _ => j.elim0) (fun j => j.elim0)
    have houter := h₁ r _ h0
    simpa [opStar, Fin.cast] using houter

/-- `opStar` preserves idempotence. -/
theorem opStar_isIdempotent {d k₁ k₂ : Nat}
    {t₁ : (Fin k₁ → Fin d) → Fin d} {t₂ : (Fin k₂ → Fin d) → Fin d}
    (h₁ : IsIdempotent d k₁ t₁) (h₂ : IsIdempotent d k₂ t₂) :
    IsIdempotent d (k₁ * k₂) (opStar t₁ t₂) := by
  intro x
  by_cases hk₂ : 0 < k₂
  · simp only [opStar, hk₂, ↓reduceDIte]
    have h2 : ∀ _ : Fin k₁, t₂ (fun _ : Fin k₂ => x) = x := fun _ => h₂ x
    have hsub : (fun i : Fin k₁ => t₂ (fun _ : Fin k₂ => x)) = fun _ : Fin k₁ => x :=
      funext h2
    change t₁ (fun i : Fin k₁ => t₂ (fun _ : Fin k₂ => x)) = x
    rw [hsub]
    exact h₁ x
  · have hk₂0 : k₂ = 0 := Nat.eq_zero_of_not_pos hk₂
    subst hk₂0
    simp only [opStar, Nat.lt_irrefl, ↓reduceDIte]
    have hfun : (fun j : Fin 0 => Fin.elim0 (Fin.cast (Nat.eq_zero_of_not_pos
        (Nat.lt_irrefl 0)) j) : Fin 0 → Fin d) = fun _ : Fin 0 => x :=
      funext fun j => Fin.elim0 j
    simp_rw [hfun, h₂ x]
    exact h₁ x

/-- Reflexivity of absorption: any subalgebra `A` absorbs itself under any operation preserving `A`. -/
theorem absorbing_refl {d k : Nat} {t : (Fin k → Fin d) → Fin d} {A : Fin d → Bool}
    (hA : IsSubalgebra t A) : Absorbs t A A :=
  ⟨hA, hA, fun x _ hx _ => hA x hx⟩

private theorem opStar_coord_inj {k₁ k₂ : Nat} (hk₂ : 0 < k₂)
    {i₁ i₂ : Fin k₁} {j₁ j₂ : Fin k₂}
    (heq : i₁.val * k₂ + j₁.val = i₂.val * k₂ + j₂.val) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hd : i₁.val = i₂.val := by
    have h1 := congrArg (· / k₂) heq
    rw [Nat.mul_comm i₁.val k₂, Nat.mul_comm i₂.val k₂,
      Nat.mul_add_div hk₂, Nat.mul_add_div hk₂,
      Nat.div_eq_of_lt j₁.isLt, Nat.div_eq_of_lt j₂.isLt, Nat.add_zero, Nat.add_zero] at h1
    exact h1
  have hm : j₁.val = j₂.val := by
    have h2 := congrArg (· % k₂) heq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at h2
    exact h2
  exact ⟨Fin.ext hd, Fin.ext hm⟩

/-- **Transitivity of Absorbing Subalgebras (`absorbing_trans`, Barto–Kozik 2012):**
if `B ⊴ A` via `t₂` (`0 < k₂`) and `C ⊴ B` via `t₁` (`C ⊆ B ⊆ A`, with `A` closed under `t₁` and
`C` closed under `t₂`), then `C ⊴ A` via `opStar t₁ t₂`. -/
theorem absorbing_trans {d k₁ k₂ : Nat} (hk₂ : 0 < k₂)
    {t₁ : (Fin k₁ → Fin d) → Fin d} {t₂ : (Fin k₂ → Fin d) → Fin d}
    {A B C : Fin d → Bool}
    (hCB : ∀ x, C x = true → B x = true)
    (h1A : IsSubalgebra t₁ A) (h2C : IsSubalgebra t₂ C)
    (h₁ : Absorbs t₁ B C) (h₂ : Absorbs t₂ A B) :
    Absorbs (opStar t₁ t₂) A C := by
  rcases h₁ with ⟨_, h1C, h1abs⟩
  rcases h₂ with ⟨h2A, _, h2abs⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    dsimp only [opStar]; simp only [hk₂, ↓reduceDIte]
    exact h1A _ fun i => h2A _ fun j => hx _
  · intro x hx
    dsimp only [opStar]; simp only [hk₂, ↓reduceDIte]
    exact h1C _ fun i => h2C _ fun j => hx _
  · intro x idx hxA hxC
    let i₀ : Fin k₁ := ⟨idx.val / k₂, Nat.div_lt_of_lt_mul (Nat.mul_comm k₁ k₂ ▸ idx.isLt)⟩
    let j₀ : Fin k₂ := ⟨idx.val % k₂, Nat.mod_lt idx.val hk₂⟩
    have hdiv_mod : i₀.val * k₂ + j₀.val = idx.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val k₂
    dsimp only [opStar]; simp only [hk₂, ↓reduceDIte]
    refine h1abs _ i₀ (fun i => h2abs _ j₀ (fun j => hxA _) (fun j hj => ?_)) (fun i hi => ?_)
    · apply hCB
      apply hxC
      intro hbad
      have heq := opStar_coord_inj hk₂ ((congrArg Fin.val hbad).trans hdiv_mod.symm)
      exact hj heq.2
    · apply h2C
      intro j
      apply hxC
      intro hbad
      have heq := opStar_coord_inj hk₂ ((congrArg Fin.val hbad).trans hdiv_mod.symm)
      exact hi heq.1

/-- **Intersection Closure of Absorbing Subalgebras (`absorbing_inter`, Barto–Kozik 2012):**
if `B₁ ⊴ A` via `t₁` and `B₂ ⊴ A` via `t₂` (`0 < k₂`, with `B₁` closed under `t₂` and `B₂`
closed under `t₁`), then `B₁ ∩ B₂ ⊴ A` via `opStar t₁ t₂`. -/
theorem absorbing_inter {d k₁ k₂ : Nat} (hk₂ : 0 < k₂)
    {t₁ : (Fin k₁ → Fin d) → Fin d} {t₂ : (Fin k₂ → Fin d) → Fin d}
    {A B₁ B₂ : Fin d → Bool}
    (h1B2 : IsSubalgebra t₁ B₂) (h2B1 : IsSubalgebra t₂ B₁)
    (h₁ : Absorbs t₁ A B₁) (h₂ : Absorbs t₂ A B₂) :
    Absorbs (opStar t₁ t₂) A (fun x => B₁ x && B₂ x) := by
  rcases h₁ with ⟨h1A, h1B1, h1abs⟩
  rcases h₂ with ⟨h2A, h2B2, h2abs⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    dsimp only [opStar]; simp only [hk₂, ↓reduceDIte]
    exact h1A _ fun i => h2A _ fun j => hx _
  · intro x hx
    dsimp only [opStar]; simp only [hk₂, ↓reduceDIte]
    rw [Bool.and_eq_true]
    exact ⟨h1B1 _ fun i => h2B1 _ fun j => ((Bool.and_eq_true _ _).mp (hx _)).1,
      h1B2 _ fun i => h2B2 _ fun j => ((Bool.and_eq_true _ _).mp (hx _)).2⟩
  · intro x idx hxA hx12
    let i₀ : Fin k₁ := ⟨idx.val / k₂, Nat.div_lt_of_lt_mul (Nat.mul_comm k₁ k₂ ▸ idx.isLt)⟩
    let j₀ : Fin k₂ := ⟨idx.val % k₂, Nat.mod_lt idx.val hk₂⟩
    dsimp only [opStar]; simp only [hk₂, ↓reduceDIte]
    rw [Bool.and_eq_true]
    have hdiv_mod : i₀.val * k₂ + j₀.val = idx.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val k₂
    constructor
    · refine h1abs _ i₀ (fun i => h2A _ fun j => hxA _) (fun i hi => ?_)
      apply h2B1
      intro j
      refine ((Bool.and_eq_true _ _).mp (hx12 _ ?_)).1
      intro hbad
      have heq := opStar_coord_inj hk₂ ((congrArg Fin.val hbad).trans hdiv_mod.symm)
      exact hi heq.1
    · refine h1B2 _ fun i => h2abs _ j₀ (fun j => hxA _) (fun j hj => ?_)
      by_cases hi : i = i₀
      · subst hi
        refine ((Bool.and_eq_true _ _).mp (hx12 _ ?_)).2
        intro hbad
        have heq := opStar_coord_inj hk₂ ((congrArg Fin.val hbad).trans hdiv_mod.symm)
        exact hj heq.2
      · refine ((Bool.and_eq_true _ _).mp (hx12 _ ?_)).2
        intro hbad
        have heq := opStar_coord_inj hk₂ ((congrArg Fin.val hbad).trans hdiv_mod.symm)
        exact hi heq.1

/-- Concrete ternary idempotent operation on `Fin 3` absorbing `{0, 1}` inside `{0, 1, 2}`:
returns `2` iff all three coordinates equal `2` or at most one lies in `{0, 1}`. -/
def ternaryAbsorb3 (x : Fin 3 → Fin 3) : Fin 3 :=
  let c0 := (x ⟨0, by decide⟩).val
  let c1 := (x ⟨1, by decide⟩).val
  let c2 := (x ⟨2, by decide⟩).val
  if c0 = 2 ∧ c1 = 2 ∧ c2 = 2 then ⟨2, by decide⟩
  else if c0 < 2 ∧ c1 < 2 then x ⟨0, by decide⟩
  else if c0 < 2 ∧ c2 < 2 then x ⟨0, by decide⟩
  else if c1 < 2 ∧ c2 < 2 then x ⟨1, by decide⟩
  else ⟨2, by decide⟩

/-- **Concrete Absorbing Subalgebra Witness (`fin3_two_absorbs_in_three`):**
on `Fin 3`, `{0, 1}` is a proper nonempty absorbing subalgebra (`{0, 1} ⊴ {0, 1, 2}`) under the
idempotent ternary operation `ternaryAbsorb3`, verified by `decide`. -/
theorem fin3_two_absorbs_in_three :
    IsIdempotent 3 3 ternaryAbsorb3 ∧
    Absorbs ternaryAbsorb3 (fun _ => true) (fun x : Fin 3 => decide (x.val < 2)) := by
  dsimp only [IsIdempotent, Absorbs, IsSubalgebra]
  refine ⟨by decide, fun _ _ => rfl, by decide, by decide⟩

/-- Affine ternary Maltsev operation `m(x, y, z) = (x + y + z) mod 2` on `Fin 2`. -/
def z2AffineOp (x : Fin 3 → Fin 2) : Fin 2 :=
  ⟨((x ⟨0, by decide⟩).val + (x ⟨1, by decide⟩).val + (x ⟨2, by decide⟩).val) % 2, by
    exact Nat.mod_lt _ (by decide)⟩

/-- **Affine Non-Absorption Witness (`z2_no_proper_absorbing`):**
under the `ℤ/2ℤ` affine Maltsev operation `z2AffineOp`, `0` proper nonempty subsets of `Fin 2`
are absorbed by `z2AffineOp`, verified exhaustively by `decide`. -/
theorem z2_no_proper_absorbing :
    IsIdempotent 2 3 z2AffineOp ∧
    ∀ b0 b1 : Bool,
      let B : Fin 2 → Bool := fun i => if i.val = 0 then b0 else b1
      (∃ x : Fin 2, B x = true) →
      (∃ y : Fin 2, B y = false) →
      ¬ (∀ (x : Fin 3 → Fin 2) (i₀ : Fin 3),
          (∀ i : Fin 3, i ≠ i₀ → B (x i) = true) → B (z2AffineOp x) = true) := by
  dsimp only [IsIdempotent]
  refine ⟨by decide, by decide⟩

end PNP.SiggersAndAbsorbingSubalgebrasCore
