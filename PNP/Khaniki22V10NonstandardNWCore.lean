/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AC0FregeTseitinCore
import PNP.AC0FregePHPLowerBound

/-!
# Unconditional `AC⁰`-Frege Lower Bounds for Nisan–Wigderson Generators via `V¹₀` `PHP` Bijection Folding

Formalizes Erfan Khaniki, *"Nisan–Wigderson Generators in Proof Complexity: New Lower Bounds"*,
*37th Computational Complexity Conference (CCC 2022)*, LIPIcs vol. 234, pp. 17:1–17:15,
`doi:10.4230/LIPIcs.CCC.2022.17`:

1. **Relational `Σ¹₁ ∩ Π¹₁` Encodings, Bijection Invariance (Lemma 3), & Paris–Wilkie `τ_b(NW_{f,A})`:**
   - First-order relational formulas with equality over arbitrary finite relational signatures,
     semantic satisfaction on finite and arbitrary (including nonstandard) universes, and
     permutation/bijection invariance (`relFormula_bijection_invariance`, Lemma 3).
   - Explicit `Σ¹₁ ∩ Π¹₁` relational definitions of `Parity` (via Khaniki's fixed-point-free
     involution formula `⊕̄(X, Y)`) and `Majority` (via injective pairing).
   - Paris–Wilkie translation `pwRelTranslate` into XOR-free `AC02Formula`s and the Nisan–Wigderson
     tautologies `tauNWFormula` with exact semantic characterization `b ∉ Rng(NW_{f,A})`.
2. **Depth-2 `AC⁰` Complexity & Central Hamming-Window Sensitivity Toggle (Lemma 7):**
   - Exact DNF/CNF size complexity `ac0Depth2Size`, the exact binomial-sum ceiling
     `dnfSize_le_of_central_window_false` (`≤ 2 * n * ∑_{i=0}^r C(n, i)`), and Lemma 7 proving that
     every symmetric function with `S_{AC⁰₂}(f_n) = Ω(2^{n^ε})` toggles at some
     `u ∈ [n^{ε/2}, n - n^{ε/2}]`.
   - Unconditional exponential depth-2 lower bounds for `Parity` and `Majority`.
3. **Multiplicative Chernoff Row-Weight Concentration (Lemma 8) & Row Permutations (Lemma 9):**
   - Elementary algebraic two-sided multiplicative Chernoff bound and probabilistic existence of a
     seed `α` with every row weight `γ(i) = #₁(α|_{J_i(A)})` concentrated inside
     `[v - ⌊v^{2/3}⌋, v + ⌊v^{2/3}⌋]`, plus explicit sorting permutations `ω(i, ·)`.
4. **Nonstandard `V¹₀` Model Theory & Piecewise `PHP` Bijection Folding (Theorems 4–5, Lemmas 11–12):**
   - Two-sorted bounded-arithmetic models `(M, χ) |= V¹₀`, the nonstandard cut `M_n`, the
     Krajíček `V¹₀` ↔ `F_d` correspondence (Theorems 4–5), `PHP` model extension carrying a
     bijection `σ : [l] ↔ [l - 1]` (Lemma 11), piecewise bijection folding `G₀, G₁, H₀, H₁, F`
     (Lemma 12), and the model-theoretic proof of Theorem 6.
5. **Unconditional Propositional `AC⁰_d`-Frege Pullback & Main Lower Bounds (Theorem 6, Parts 1 & 2):**
   - Compiles Lemma 12's piecewise bijection folding and an `AC⁰`-Frege-internalized Lemma 3 into a
     direct constant-depth polynomial-size reduction from any `F_d` proof of `tauNWFormula` to an
     `AC0FregeRefutation (fOntoPhpCNF (l - 1)) d'`, proving unconditionally both Part 1 (`2^{n^{ε'}}`
     for `n^c × n` `⌊n^ε⌋`-sparse matrices) and Part 2 (`2^{cn}` for `2^n × n^s` `n^t`-sparse
     matrices) of Theorem 6, instantiated unconditionally on `Parity` and `Majority`.
6. **Applications (Corollary 13 & `(NP ∩ coNP)/poly` Unprovability) & Cross-Module Synthesis:**
   - Proves high-probability tautologicality and exponential `AC⁰_d`-Frege hardness of random
     `τ_b(NW_{f,A})` formulas (Corollary 13, partial answer to Krajíček Problem 19.4.5), and
     exponential `AC⁰_d`-Frege hardness of formalizations of `f_n ∉ (NP ∩ coNP)/poly` (Krajíček
     Problem 19.6.1).
   - Bridges directly to `PNP.ProofComplexityGenerators`, `PNP.AC0FregePHPLowerBound`,
     `PNP.SecondOrderBoundedArithHierarchy`, and the four Peano-free classical complexity barriers,
     isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to a single standalone
     capstone.

## Scope & Prior Art Credit

- Unconditional `AC⁰_d`-Frege lower bounds for `PHP` (`PNP.AC0FregePHPLowerBound`,
  `PNP.BIKPPWBijectivePHPAC0FregeLB`, `PNP.AC0FregeTseitinCore`), abstract proof complexity
  generators (`PNP.ProofComplexityGenerators`), second-order bounded arithmetic
  (`PNP.SecondOrderBoundedArithHierarchy`), and external `cslib-frontier` `Frege/TreeKEval.lean`
  are credited and kept distinct from the new symmetric `Σ¹₁ ∩ Π¹₁` `NW_{f,A}` `AC⁰_d`-Frege lower
  bounds and `V¹₀` bijection folding formalized here.
- No superpolynomial lower bound for unrestricted Frege or Extended Frege, and no resolution of
  unrelativized `P` versus `NP` or `NP` versus `coNP`, is claimed.
-/

namespace PNP.Khaniki22V10NonstandardNWCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.AC0FregeTseitinCore
open PNP.AC0FregePHPLowerBound

/-! ## Section 1: First-Order Relational Logic, Lemma 3, `Σ¹₁ ∩ Π¹₁` Encodings, & `τ_b(NW_{f,A})` -/

/-- First-order formula with equality in a finite relational signature `sig : List Nat` plus a
distinguished unary input predicate `X`, with `fv` free variables indexed by `Fin fv`. -/
inductive RelFormula (sig : List Nat) : Nat → Type where
  | eq {fv : Nat} (x y : Fin fv) : RelFormula sig fv
  | input {fv : Nat} (x : Fin fv) : RelFormula sig fv
  | rel {fv : Nat} (r : Fin sig.length) (args : Fin sig[r] → Fin fv) : RelFormula sig fv
  | neg {fv : Nat} (φ : RelFormula sig fv) : RelFormula sig fv
  | conj {fv : Nat} (φ ψ : RelFormula sig fv) : RelFormula sig fv
  | disj {fv : Nat} (φ ψ : RelFormula sig fv) : RelFormula sig fv
  | all {fv : Nat} (φ : RelFormula sig (fv + 1)) : RelFormula sig fv
  | ex {fv : Nat} (φ : RelFormula sig (fv + 1)) : RelFormula sig fv

/-- Syntactic nesting depth of a `RelFormula`. -/
def RelFormula.depth {sig : List Nat} : {fv : Nat} → RelFormula sig fv → Nat
  | _, .eq _ _ => 0
  | _, .input _ => 0
  | _, .rel _ _ => 0
  | _, .neg φ => φ.depth + 1
  | _, .conj φ ψ => max φ.depth ψ.depth + 1
  | _, .disj φ ψ => max φ.depth ψ.depth + 1
  | _, .all φ => φ.depth + 1
  | _, .ex φ => φ.depth + 1

/-- Maximum relation arity appearing in a signature `sig`. -/
def sigMaxArity : List Nat → Nat
  | [] => 0
  | a :: rest => max a (sigMaxArity rest)

/-- Every relation arity in `sig` is bounded by `sigMaxArity sig`. -/
theorem getElem_le_sigMaxArity : ∀ (sig : List Nat) (r : Fin sig.length),
    sig[r] ≤ sigMaxArity sig
  | [], r => Fin.elim0 r
  | a :: rest, ⟨0, _⟩ => Nat.le_max_left a (sigMaxArity rest)
  | a :: rest, ⟨k + 1, hk⟩ =>
    Nat.le_trans (getElem_le_sigMaxArity rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
      (Nat.le_max_right a (sigMaxArity rest))

/-- Extend a variable assignment `env : Fin fv → U` by binding the new variable `Fin.last fv` to
`u : U`. -/
def extendEnv {U : Type} {fv : Nat} (env : Fin fv → U) (u : U) : Fin (fv + 1) → U :=
  fun i => if h : i.val < fv then env ⟨i.val, h⟩ else u

/-- On indices `< fv`, `extendEnv env u` recovers `env`. -/
@[simp] theorem extendEnv_castSucc {U : Type} {fv : Nat} (env : Fin fv → U) (u : U)
    (i : Fin fv) : extendEnv env u i.castSucc = env i := by
  dsimp only [extendEnv, Fin.castSucc]
  simp [i.isLt]

/-- On `Fin.last fv`, `extendEnv env u` returns `u`. -/
@[simp] theorem extendEnv_last {U : Type} {fv : Nat} (env : Fin fv → U) (u : U) :
    extendEnv env u (Fin.last fv) = u := by
  dsimp only [extendEnv, Fin.last]
  simp

/-- Relational structure over an arbitrary universe `U` interpreting the unary input predicate `X`
and every relation symbol `r : Fin sig.length` of arity `sig[r]`. -/
structure RelStructure (sig : List Nat) (U : Type) where
  input : U → Bool
  interp : (r : Fin sig.length) → (Fin sig[r] → U) → Bool

/-- First-order satisfaction `A |= φ(env)` over an arbitrary universe `U` (finite or nonstandard). -/
def RelStructure.sat {sig : List Nat} {U : Type} (A : RelStructure sig U) :
    {fv : Nat} → RelFormula sig fv → (Fin fv → U) → Prop
  | _, .eq x y, env => env x = env y
  | _, .input x, env => A.input (env x) = true
  | _, .rel r args, env => A.interp r (fun j => env (args j)) = true
  | _, .neg φ, env => ¬ A.sat φ env
  | _, .conj φ ψ, env => A.sat φ env ∧ A.sat ψ env
  | _, .disj φ ψ, env => A.sat φ env ∨ A.sat ψ env
  | _, .all φ, env => ∀ u : U, A.sat φ (extendEnv env u)
  | _, .ex φ, env => ∃ u : U, A.sat φ (extendEnv env u)

/-- Computable Boolean satisfaction `A |= φ(env)` over the finite universe `Fin L`. -/
def RelStructure.satBool {sig : List Nat} {L : Nat} (A : RelStructure sig (Fin L)) :
    {fv : Nat} → RelFormula sig fv → (Fin fv → Fin L) → Bool
  | _, .eq x y, env => decide (env x = env y)
  | _, .input x, env => A.input (env x)
  | _, .rel r args, env => A.interp r (fun j => env (args j))
  | _, .neg φ, env => !A.satBool φ env
  | _, .conj φ ψ, env => A.satBool φ env && A.satBool ψ env
  | _, .disj φ ψ, env => A.satBool φ env || A.satBool ψ env
  | _, .all φ, env => (List.finRange L).all fun u => A.satBool φ (extendEnv env u)
  | _, .ex φ, env => (List.finRange L).any fun u => A.satBool φ (extendEnv env u)

/-- Exact equivalence between computable Boolean satisfaction `satBool` and propositional
satisfaction `sat` on `Fin L`. -/
theorem RelStructure.satBool_eq_true_iff {sig : List Nat} {L : Nat}
    (A : RelStructure sig (Fin L)) :
    ∀ {fv : Nat} (φ : RelFormula sig fv) (env : Fin fv → Fin L),
      A.satBool φ env = true ↔ A.sat φ env
  | _, .eq x y, env => by simp [RelStructure.satBool, RelStructure.sat]
  | _, .input x, env => by simp [RelStructure.satBool, RelStructure.sat]
  | _, .rel r args, env => by simp [RelStructure.satBool, RelStructure.sat]
  | _, .neg φ, env => by
    simp only [RelStructure.satBool, RelStructure.sat, Bool.not_eq_true',
      ← RelStructure.satBool_eq_true_iff A φ env, Bool.eq_false_iff]
  | _, .conj φ ψ, env => by
    simp only [RelStructure.satBool, RelStructure.sat, Bool.and_eq_true,
      RelStructure.satBool_eq_true_iff A φ env, RelStructure.satBool_eq_true_iff A ψ env]
  | _, .disj φ ψ, env => by
    simp only [RelStructure.satBool, RelStructure.sat, Bool.or_eq_true,
      RelStructure.satBool_eq_true_iff A φ env, RelStructure.satBool_eq_true_iff A ψ env]
  | _, .all φ, env => by
    simp only [RelStructure.satBool, RelStructure.sat, List.all_eq_true]
    constructor
    · intro h u
      exact (RelStructure.satBool_eq_true_iff A φ _).mp (h u (List.mem_finRange u))
    · intro h u _
      exact (RelStructure.satBool_eq_true_iff A φ _).mpr (h u)
  | _, .ex φ, env => by
    simp only [RelStructure.satBool, RelStructure.sat, List.any_eq_true]
    constructor
    · rintro ⟨u, _, hu⟩
      exact ⟨u, (RelStructure.satBool_eq_true_iff A φ _).mp hu⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, List.mem_finRange u, (RelStructure.satBool_eq_true_iff A φ _).mpr hu⟩

/-- A bijection on universe `U` packaged constructively with its two-sided inverse. -/
structure UnivBijection (U : Type) where
  toFun : U → U
  invFun : U → U
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

/-- Injectivity of a `UnivBijection`. -/
theorem UnivBijection.injective {U : Type} (h : UnivBijection U) {x y : U}
    (heq : h.toFun x = h.toFun y) : x = y := by
  have := congrArg h.invFun heq
  rwa [h.left_inv, h.left_inv] at this

/-- Inverse of a `UnivBijection`. -/
def UnivBijection.symm {U : Type} (h : UnivBijection U) : UnivBijection U where
  toFun := h.invFun
  invFun := h.toFun
  left_inv := h.right_inv
  right_inv := h.left_inv

/-- Composition of two `UnivBijection`s: `(g.comp h).toFun x = g.toFun (h.toFun x)`. -/
def UnivBijection.comp {U : Type} (g h : UnivBijection U) : UnivBijection U where
  toFun x := g.toFun (h.toFun x)
  invFun y := h.invFun (g.invFun y)
  left_inv x := by simp [g.left_inv, h.left_inv]
  right_inv y := by simp [g.right_inv, h.right_inv]

/-- Pushforward of a relational structure `A` along a bijection `h : UnivBijection U`, defined by
`h(Q) = {(h(a₀), ..., h(a_{k-1})) : (a₀, ..., a_{k-1}) ∈ Q}`. -/
def RelStructure.push {sig : List Nat} {U : Type} (h : UnivBijection U)
    (A : RelStructure sig U) : RelStructure sig U where
  input y := A.input (h.invFun y)
  interp r ys := A.interp r (fun j => h.invFun (ys j))

/-- The pushforward interpretation `(A.push h).interp r ys` agrees with the direct image
`h(Q_r) = {h ∘ xs | xs ∈ Q_r}`. -/
theorem RelStructure.push_interp_iff_image {sig : List Nat} {U : Type}
    (h : UnivBijection U) (A : RelStructure sig U) (r : Fin sig.length)
    (ys : Fin sig[r] → U) :
    (A.push h).interp r ys = true ↔
      ∃ xs : Fin sig[r] → U, (∀ j, h.toFun (xs j) = ys j) ∧ A.interp r xs = true := by
  constructor
  · intro hy
    refine ⟨fun j => h.invFun (ys j), fun j => h.right_inv (ys j), hy⟩
  · rintro ⟨xs, hxs, hA⟩
    dsimp only [RelStructure.push]
    have hfun : (fun j => h.invFun (ys j)) = xs := by
      funext j
      rw [← hxs j, h.left_inv]
    rwa [hfun]

private theorem extendEnv_comp {U : Type} {fv : Nat} (f : U → U) (env : Fin fv → U) (u : U) :
    (fun i : Fin (fv + 1) => f (extendEnv env u i)) = extendEnv (fun i => f (env i)) (f u) := by
  funext i
  dsimp only [extendEnv]
  split_ifs <;> rfl

/-- **Khaniki (CCC '22, Lemma 3 — Relational Bijection Invariance):**
First-order formulas with equality in any finite relational language are invariant under
pushforward by any bijection `h : UnivBijection U` on any universe `U`. -/
theorem relFormula_bijection_invariance {sig : List Nat} {U : Type}
    (h : UnivBijection U) (A : RelStructure sig U) :
    ∀ {fv : Nat} (φ : RelFormula sig fv) (env : Fin fv → U),
      A.sat φ env ↔ (A.push h).sat φ (fun i => h.toFun (env i))
  | _, .eq x y, env => by
    dsimp only [RelStructure.sat]
    exact ⟨fun heq => congrArg h.toFun heq, fun heq => h.injective heq⟩
  | _, .input x, env => by
    simp only [RelStructure.sat, RelStructure.push, h.left_inv]
  | _, .rel r args, env => by
    simp only [RelStructure.sat, RelStructure.push, h.left_inv]
  | _, .neg φ, env =>
    not_congr (relFormula_bijection_invariance h A φ env)
  | _, .conj φ ψ, env =>
    and_congr (relFormula_bijection_invariance h A φ env)
      (relFormula_bijection_invariance h A ψ env)
  | _, .disj φ ψ, env =>
    or_congr (relFormula_bijection_invariance h A φ env)
      (relFormula_bijection_invariance h A ψ env)
  | _, .all φ, env => by
    dsimp only [RelStructure.sat]
    constructor
    · intro hall v
      have hv := (relFormula_bijection_invariance h A φ (extendEnv env (h.invFun v))).mp
        (hall (h.invFun v))
      rwa [extendEnv_comp, h.right_inv] at hv
    · intro hall u
      have hu := hall (h.toFun u)
      rw [← extendEnv_comp] at hu
      exact (relFormula_bijection_invariance h A φ (extendEnv env u)).mpr hu
  | _, .ex φ, env => by
    dsimp only [RelStructure.sat]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨h.toFun u, ?_⟩
      have hu' := (relFormula_bijection_invariance h A φ (extendEnv env u)).mp hu
      rwa [extendEnv_comp] at hu'
    · rintro ⟨v, hv⟩
      refine ⟨h.invFun v, ?_⟩
      have hv' : (A.push h).sat φ (fun i => h.toFun (extendEnv env (h.invFun v) i)) := by
        rwa [extendEnv_comp, h.right_inv]
      exact (relFormula_bijection_invariance h A φ (extendEnv env (h.invFun v))).mpr hv'

/-! ### Symmetric Boolean Functions & `Σ¹₁ ∩ Π¹₁` Relational Definitions -/

/-- Hamming weight `#₁(x)` of a Boolean input `x : Fin L → Bool`. -/
def hammingWeight {L : Nat} (x : Fin L → Bool) : Nat :=
  ((List.finRange L).filter fun i => x i).length

/-- The canonical prefix string `1^u 0^{L-u}` on `Fin L`. -/
def onesPrefix (L u : Nat) : Fin L → Bool :=
  fun i => decide (i.val < u)

/-- Hamming weight of `onesPrefix L u` equals `min u L`. -/
theorem hammingWeight_onesPrefix (L u : Nat) :
    hammingWeight (onesPrefix L u) = min u L := by
  dsimp only [hammingWeight, onesPrefix]
  have haux : ∀ (k : Nat) (hk : k ≤ L),
      ((List.finRange k).filter fun i : Fin k => decide (i.val < u)).length = min u k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.finRange_succ_last, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil]
      have hmap : ((List.finRange k).map Fin.castSucc).filter
          (fun i : Fin (k + 1) => decide (i.val < u)) =
          ((List.finRange k).filter fun i : Fin k => decide (i.val < u)).map Fin.castSucc := by
        rw [List.filter_map]; rfl
      rw [hmap, List.length_map, ih (Nat.le_of_succ_le hk)]
      by_cases hku : k < u
      · simp [Fin.last, hku]; omega
      · simp [Fin.last, hku]; omega
  exact haux L (Nat.le_refl L)

/-- A family of Boolean functions `f : ∀ L, (Fin L → Bool) → Bool` is symmetric if it is invariant
under every bijection (permutation) of its coordinates. -/
def SymmetricBoolFn (f : ∀ L : Nat, (Fin L → Bool) → Bool) : Prop :=
  ∀ (L : Nat) (h : UnivBijection (Fin L)) (x : Fin L → Bool),
    f L (fun i => x (h.toFun i)) = f L x

/-- Build an explicit sorting bijection `ω : UnivBijection (Fin L)` that maps `0 .. #₁(x) - 1` onto
the `1`-positions of `x` and `#₁(x) .. L - 1` onto the `0`-positions of `x`. -/
def sortBitsBijection {L : Nat} (x : Fin L → Bool) : UnivBijection (Fin L) := by
  let ones := (List.finRange L).filter fun i => x i
  let zeros := (List.finRange L).filter fun i => !x i
  let perm := ones ++ zeros
  have hnodup_all : (List.finRange L).Nodup := List.nodup_finRange L
  have hlen : perm.length = L := by
    have hsplit : ∀ l : List (Fin L),
        (l.filter fun i => x i).length + (l.filter fun i => !x i).length = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih =>
        cases hxa : x a <;> simp [hxa] <;> omega
    dsimp only [perm, ones, zeros]
    rw [List.length_append, hsplit, List.length_finRange]
  have hnodup : perm.Nodup := by
    dsimp only [perm, ones, zeros]
    rw [List.nodup_append]
    refine ⟨hnodup_all.filter _, hnodup_all.filter _, ?_⟩
    intro a ha b hb hab
    subst hab
    have h1 := (List.mem_filter.mp ha).2
    have h2 := (List.mem_filter.mp hb).2
    rw [h1] at h2; cases h2
  have hmem : ∀ a : Fin L, a ∈ perm := by
    intro a
    dsimp only [perm, ones, zeros]
    rw [List.mem_append]
    cases hxa : x a
    · exact Or.inr (List.mem_filter.mpr ⟨List.mem_finRange a, by simp [hxa]⟩)
    · exact Or.inl (List.mem_filter.mpr ⟨List.mem_finRange a, hxa⟩)
  let toF : Fin L → Fin L := fun i => perm[i.val]'(by omega)
  let invF : Fin L → Fin L := fun a =>
    ⟨perm.idxOf a, by
      have hlt : perm.idxOf a < perm.length := List.idxOf_lt_length_iff.mpr (hmem a)
      omega⟩
  refine ⟨toF, invF, ?_, ?_⟩
  · intro i
    apply Fin.ext
    dsimp only [invF, toF]
    exact List.Nodup.idxOf_getElem hnodup i.val (by omega)
  · intro a
    dsimp only [toF, invF]
    exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem a))

/-- `sortBitsBijection x` pulls `x` back to the canonical prefix string `1^{#₁(x)} 0^{L - #₁(x)}`. -/
theorem sortBitsBijection_pullback {L : Nat} (x : Fin L → Bool) (i : Fin L) :
    x ((sortBitsBijection x).toFun i) = onesPrefix L (hammingWeight x) i := by
  dsimp only [sortBitsBijection, onesPrefix, hammingWeight]
  have hsplit : ∀ l : List (Fin L),
      (l.filter fun j => x j).length + (l.filter fun j => !x j).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih => cases hxa : x a <;> simp [hxa] <;> omega
  have htot := hsplit (List.finRange L)
  rw [List.length_finRange] at htot
  let ones := (List.finRange L).filter fun j => x j
  let zeros := (List.finRange L).filter fun j => !x j
  let perm := ones ++ zeros
  have hperm_len : perm.length = L := by
    dsimp only [perm, ones, zeros]; rw [List.length_append]; omega
  change x (perm[i.val]'(by omega)) = decide (i.val < ones.length)
  by_cases hi : i.val < ones.length
  · have heq : perm[i.val]'(by omega) = ones[i.val] := by
      dsimp only [perm]; exact List.getElem_append_left hi
    rw [heq]
    have hmem : ones[i.val] ∈ ones := List.getElem_mem hi
    have hx : x (ones[i.val]) = true := (List.mem_filter.mp hmem).2
    rw [decide_eq_true hi, hx]
  · have hge : ones.length ≤ i.val := Nat.le_of_not_lt hi
    have hltz : i.val - ones.length < zeros.length := by
      have := i.isLt; dsimp only [ones, zeros] at *; omega
    have heq : perm[i.val]'(by omega) = zeros[i.val - ones.length]'hltz := by
      dsimp only [perm]; exact List.getElem_append_right hge
    rw [heq]
    have hmem : zeros[i.val - ones.length]'hltz ∈ zeros := List.getElem_mem hltz
    have hx : (!x (zeros[i.val - ones.length]'hltz)) = true := (List.mem_filter.mp hmem).2
    have hxf : x (zeros[i.val - ones.length]'hltz) = false := by
      cases h : x (zeros[i.val - ones.length]'hltz) <;> simp [h] at hx ⊢
    rw [decide_eq_false hi, hxf]

/-- A symmetric Boolean function depends only on the Hamming weight of its input. -/
theorem symmetric_eq_onesPrefix {f : ∀ L, (Fin L → Bool) → Bool} (hsym : SymmetricBoolFn f)
    {L : Nat} (x : Fin L → Bool) :
    f L x = f L (onesPrefix L (hammingWeight x)) := by
  have h := hsym L (sortBitsBijection x) x
  have hfun : (fun i => x ((sortBitsBijection x).toFun i)) = onesPrefix L (hammingWeight x) := by
    funext i; exact sortBitsBijection_pullback x i
  rw [hfun] at h
  exact h.symm

/-- A `Σ¹₁` relational formula `ψ(X) := ∃ Ȳ φ(X, Ȳ)` defining a Boolean function family `f`:
for every universe size `L` and input `x : Fin L → Bool`, `f L x = true` iff there exist witness
relations `Ȳ` on `Fin L` making `φ(x, Ȳ)` true. -/
structure Sigma11Def (f : ∀ L : Nat, (Fin L → Bool) → Bool) where
  sig : List Nat
  body : RelFormula sig 0
  spec : ∀ (L : Nat) (x : Fin L → Bool),
    f L x = true ↔ ∃ interp, (RelStructure.mk x interp).sat body Fin.elim0

/-- A `Σ¹₁ ∩ Π¹₁` definition `(φ₀, φ₁)` of a symmetric Boolean function `f` (Khaniki CCC '22 §2.1.1):
`∃ Z̄ φ₁(X, Z̄)` defines `f` and `∃ Ȳ φ₀(X, Ȳ)` defines `¬f`. -/
structure Sigma11Pi11Def (f : ∀ L : Nat, (Fin L → Bool) → Bool) where
  negDef : Sigma11Def (fun L x => !f L x)
  posDef : Sigma11Def f

/-- Any function with a `Σ¹₁` relational definition is automatically symmetric (by Lemma 3). -/
theorem sigma11Def_symmetric {f : ∀ L, (Fin L → Bool) → Bool} (D : Sigma11Def f) :
    SymmetricBoolFn f := by
  intro L h x
  cases hfx : f L x with
  | true =>
    obtain ⟨interp, hsat⟩ := (D.spec L x).mp hfx
    have hsat' := (relFormula_bijection_invariance h.symm (RelStructure.mk x interp) D.body
      Fin.elim0).mp hsat
    have hpush : (RelStructure.mk x interp).push h.symm =
        RelStructure.mk (fun i => x (h.toFun i))
          (fun r ys => interp r (fun j => h.toFun (ys j))) := rfl
    rw [hpush] at hsat'
    have hfn : (fun i => h.symm.toFun (Fin.elim0 i)) = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hfn] at hsat'
    exact (D.spec L (fun i => x (h.toFun i))).mpr ⟨_, hsat'⟩
  | false =>
    cases hfh : f L (fun i => x (h.toFun i)) with
    | false => rfl
    | true =>
      obtain ⟨interp, hsat⟩ := (D.spec L (fun i => x (h.toFun i))).mp hfh
      have hsat' := (relFormula_bijection_invariance h
        (RelStructure.mk (fun i => x (h.toFun i)) interp) D.body Fin.elim0).mp hsat
      have hpush_in : (fun y => x (h.toFun (h.invFun y))) = x := by
        funext y; rw [h.right_inv]
      have hfn : (fun i => h.toFun (Fin.elim0 i)) = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [hfn] at hsat'
      have hsat'' : (RelStructure.mk x (fun r ys => interp r (fun j => h.invFun (ys j)))).sat
          D.body Fin.elim0 := by
        simpa [RelStructure.push, h.right_inv] using hsat'
      have htrue := (D.spec L x).mpr ⟨_, hsat''⟩
      rw [hfx] at htrue; cases htrue

/-! ### Explicit `Σ¹₁ ∩ Π¹₁` Relational Definitions of `Parity` and `Majority` -/

/-- Parity function on `L` bits: `true` iff `#₁(x)` is odd. -/
def parityFn (L : Nat) (x : Fin L → Bool) : Bool :=
  decide (hammingWeight x % 2 = 1)

/-- Majority function on `L` bits: `true` iff `#₁(x) ≥ #₀(x)` (equivalently `L ≤ 2 * #₁(x)`). -/
def majorityFn (L : Nat) (x : Fin L → Bool) : Bool :=
  decide (L ≤ 2 * hammingWeight x)

/-- Binary relation atom `Y(a, b)` over the single-binary-relation signature `[2]`. -/
def relYAtom {fv : Nat} (a b : Fin fv) : RelFormula [2] fv :=
  .rel ⟨0, by decide⟩ (fun idx => if idx.val = 0 then a else b)

/-- Khaniki's exact `Σ¹₁` formula `⊕̄(X, Y)` defining `¬Parity` (CCC '22, §2.1.1):
`∀ i, ¬X(i) ∨ ∃ j, (j ≠ i ∧ X(j) ∧ Y(i, j) ∧ Y(j, i) ∧ ∀ k, (k = i ∨ ¬Y(i, k) ∨ j = k))`
over signature `[2]` (one binary relation `Y`). -/
def parityNegBody : RelFormula [2] 0 :=
  .all (.disj (.neg (.input ⟨0, by decide⟩))
    (.ex (.conj (.neg (.eq ⟨1, by decide⟩ ⟨0, by decide⟩))
      (.conj (.input ⟨1, by decide⟩)
        (.conj (relYAtom ⟨0, by decide⟩ ⟨1, by decide⟩)
          (.conj (relYAtom ⟨1, by decide⟩ ⟨0, by decide⟩)
            (.all (.disj (.eq ⟨2, by decide⟩ ⟨0, by decide⟩)
              (.disj (.neg (relYAtom ⟨0, by decide⟩ ⟨2, by decide⟩))
                (.eq ⟨1, by decide⟩ ⟨2, by decide⟩))))))))))

/-- `Σ¹₁` formula defining `Parity` over signature `[2]`: there exists `c` with `X(c)` such that
`Y` is a fixed-point-free involution on `{i | X(i) ∧ i ≠ c}`. -/
def parityPosBody : RelFormula [2] 0 :=
  .ex (.conj (.input ⟨0, by decide⟩)
    (.all (.disj (.eq ⟨1, by decide⟩ ⟨0, by decide⟩)
      (.disj (.neg (.input ⟨1, by decide⟩))
        (.ex (.conj (.neg (.eq ⟨2, by decide⟩ ⟨0, by decide⟩))
          (.conj (.neg (.eq ⟨2, by decide⟩ ⟨1, by decide⟩))
            (.conj (.input ⟨2, by decide⟩)
              (.conj (relYAtom ⟨1, by decide⟩ ⟨2, by decide⟩)
                (.conj (relYAtom ⟨2, by decide⟩ ⟨1, by decide⟩)
                  (.all (.disj (.eq ⟨3, by decide⟩ ⟨0, by decide⟩)
                    (.disj (.eq ⟨3, by decide⟩ ⟨1, by decide⟩)
                      (.disj (.neg (relYAtom ⟨1, by decide⟩ ⟨3, by decide⟩))
                        (.eq ⟨2, by decide⟩ ⟨3, by decide⟩)))))))))))))))

private theorem even_list_exists_fpf_involution {α : Type} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → l.length % 2 = 0 →
      ∃ R : α → α → Bool,
        ∀ i ∈ l, ∃ j ∈ l, j ≠ i ∧ R i j = true ∧ R j i = true ∧
          ∀ k ∈ l, k ≠ i → R i k = true → j = k
  | [], _, _ => ⟨fun _ _ => false, fun _ h => nomatch h⟩
  | [_], _, hmod => by simp at hmod
  | a :: b :: rest, hnd, hmod => by
    have hnd1 := List.nodup_cons.mp hnd
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hab : a ≠ b := fun h => hnd1.1 (h ▸ List.mem_cons_self)
    have ha_rest : a ∉ rest := fun h => hnd1.1 (List.mem_cons_of_mem _ h)
    have hb_rest : b ∉ rest := hnd2.1
    have hmod' : rest.length % 2 = 0 := by simp at hmod; omega
    obtain ⟨R', hR'⟩ := even_list_exists_fpf_involution rest hnd2.2 hmod'
    refine ⟨fun u v => (decide (u = a ∧ v = b) || decide (u = b ∧ v = a)) ||
      (decide (u ∈ rest ∧ v ∈ rest) && R' u v), ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi1
    · refine ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, hab.symm, by simp, by simp, ?_⟩
      intro k _ hki hkR
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hkR
      rcases hkR with (⟨_, rfl⟩ | ⟨h1, _⟩) | ⟨⟨ha, _⟩, _⟩
      · rfl
      · exact absurd h1 hab
      · exact absurd ha ha_rest
    · rcases List.mem_cons.mp hi1 with rfl | hirest
      · refine ⟨a, List.mem_cons_self, hab, by simp, by simp, ?_⟩
        intro k _ hki hkR
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hkR
        rcases hkR with (⟨h1, _⟩ | ⟨_, rfl⟩) | ⟨⟨hb, _⟩, _⟩
        · exact absurd h1 hab.symm
        · rfl
        · exact absurd hb hb_rest
      · obtain ⟨j, hjrest, hji, hij, hji', huniq⟩ := hR' i hirest
        have hia : i ≠ a := fun h => ha_rest (h ▸ hirest)
        have hib : i ≠ b := fun h => hb_rest (h ▸ hirest)
        refine ⟨j, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hjrest), hji,
          by simp [hirest, hjrest, hij], by simp [hirest, hjrest, hji'], ?_⟩
        intro k hk hki hkR
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hkR
        rcases hkR with (⟨h1, _⟩ | ⟨h1, _⟩) | ⟨⟨_, hkrest⟩, hRk⟩
        · exact absurd h1 hia
        · exact absurd h1 hib
        · exact huniq k hkrest hki hRk

private theorem fpf_involution_implies_even {α : Type} [DecidableEq α] :
    ∀ (n : Nat) (l : List α) (R : α → α → Bool), l.length ≤ n → l.Nodup →
      (∀ i ∈ l, ∃ j ∈ l, j ≠ i ∧ R i j = true ∧ R j i = true ∧
        ∀ k ∈ l, k ≠ i → R i k = true → j = k) →
      l.length % 2 = 0
  | 0, l, _, hle, _, _ => by
    have : l.length = 0 := by omega
    omega
  | n + 1, [], _, _, _, _ => rfl
  | n + 1, a :: as, R, hle, hnd, hinv => by
    have ha_mem : a ∈ a :: as := List.mem_cons_self
    obtain ⟨b, hb_mem, hba, hab, hbaR, huniq_a⟩ := hinv a ha_mem
    have hnd_a := List.nodup_cons.mp hnd
    have hb_as : b ∈ as := by
      rcases List.mem_cons.mp hb_mem with rfl | h
      · exact absurd rfl hba
      · exact h
    let l' := as.erase b
    have hl'_nd : l'.Nodup := hnd_a.2.erase b
    have hl'_len : l'.length + 1 = as.length := by
      have h := List.length_erase_of_mem hb_as
      have hpos : 0 < as.length := List.length_pos_of_mem hb_as
      dsimp only [l']
      omega
    have hl'_le : l'.length ≤ n := by
      simp only [List.length_cons] at hle; omega
    have hinv' : ∀ i ∈ l', ∃ j ∈ l', j ≠ i ∧ R i j = true ∧ R j i = true ∧
        ∀ k ∈ l', k ≠ i → R i k = true → j = k := by
      intro i hi
      have hi_as : i ∈ as := List.mem_of_mem_erase hi
      have hi_l : i ∈ a :: as := List.mem_cons_of_mem _ hi_as
      have hia : i ≠ a := fun h => hnd_a.1 (h ▸ hi_as)
      have hib : i ≠ b := fun h => (List.Nodup.not_mem_erase hnd_a.2) (h ▸ hi)
      obtain ⟨j, hj_l, hji, hij, hjiR, huniq_i⟩ := hinv i hi_l
      have hja : j ≠ a := by
        intro hja; subst hja
        have heq := huniq_a i hi_l hia hjiR
        exact hib heq.symm
      have hjb : j ≠ b := by
        intro hjb
        obtain ⟨c, _, _, _, _, huniq_b⟩ := hinv b hb_mem
        have hca : c = a := huniq_b a ha_mem hba.symm hbaR
        have hci : c = i := huniq_b i hi_l hib (hjb ▸ hjiR)
        exact hia (hci.symm.trans hca)
      have hj_as : j ∈ as := by
        rcases List.mem_cons.mp hj_l with rfl | h
        · exact absurd rfl hja
        · exact h
      have hj_l' : j ∈ l' := (List.mem_erase_of_ne hjb).mpr hj_as
      refine ⟨j, hj_l', hji, hij, hjiR, fun k hk hki hRik => ?_⟩
      exact huniq_i k (List.mem_cons_of_mem _ (List.mem_of_mem_erase hk)) hki hRik
    have heven := fpf_involution_implies_even n l' R hl'_le hl'_nd hinv'
    simp only [List.length_cons]
    omega

/-- Signature with a single binary witness relation `Y`. -/
abbrev sigBin : List Nat := [2]

/-- Helper building an interpretation for signature `[2]` from a binary predicate `R`. -/
def binInterp {L : Nat} (R : Fin L → Fin L → Bool) :
    (r : Fin sigBin.length) → (Fin sigBin[r] → Fin L) → Bool :=
  fun r args =>
    match r with
    | ⟨0, _⟩ => R (args ⟨0, by change 0 < 2; decide⟩) (args ⟨1, by change 1 < 2; decide⟩)
    | ⟨k + 1, hk⟩ => absurd hk (by change ¬ k + 1 < 1; omega)

/-- Semantic evaluation of `relYAtom` under an arbitrary `[2]` interpretation. -/
theorem sat_relYAtom {L fv : Nat} (x : Fin L → Bool)
    (interp : (r : Fin sigBin.length) → (Fin sigBin[r] → Fin L) → Bool)
    (a b : Fin fv) (env : Fin fv → Fin L) :
    (RelStructure.mk x interp).sat (relYAtom a b) env ↔
      interp ⟨0, by decide⟩ (fun idx => if idx.val = 0 then env a else env b) = true := by
  dsimp only [RelStructure.sat, relYAtom]
  have hfn : (fun j : Fin 2 => env (if j.val = 0 then a else b)) =
      (fun idx : Fin 2 => if idx.val = 0 then env a else env b) := by
    funext j; split_ifs <;> rfl
  exact Iff.of_eq (congrArg (fun f => interp ⟨0, by decide⟩ f = true) hfn)

/-- Semantic evaluation of `relYAtom` under `binInterp R`. -/
theorem sat_relYAtom_binInterp {L fv : Nat} (x : Fin L → Bool)
    (R : Fin L → Fin L → Bool) (a b : Fin fv) (env : Fin fv → Fin L) :
    (RelStructure.mk x (binInterp R)).sat (relYAtom a b) env ↔ R (env a) (env b) = true := by
  rw [sat_relYAtom]; rfl

/-- Complete `Σ¹₁` relational specification of `¬Parity` via `parityNegBody`. -/
def parityNegSigma11Def : Sigma11Def (fun L x => !parityFn L x) where
  sig := [2]
  body := parityNegBody
  spec := by
    intro L x
    let ones := (List.finRange L).filter fun i => x i
    have hnd : ones.Nodup := (List.nodup_finRange L).filter _
    have hmem_ones : ∀ i : Fin L, i ∈ ones ↔ x i = true := by
      intro i; simp [ones]
    dsimp only [parityFn, hammingWeight]
    constructor
    · intro hneg
      have hne1 : ones.length % 2 ≠ 1 := by
        have hfalse : decide (ones.length % 2 = 1) = false := by
          dsimp only [ones]; exact (Bool.not_eq_true' _).mp hneg
        exact decide_eq_false_iff_not.mp hfalse
      have heven : ones.length % 2 = 0 := by omega
      obtain ⟨R, hR⟩ := even_list_exists_fpf_involution ones hnd heven
      refine ⟨binInterp (fun u v => x u && x v && R u v), ?_⟩
      intro i
      dsimp only [parityNegBody, RelStructure.sat]
      by_cases hxi : x i = true
      · right
        obtain ⟨j, hj_ones, hji, hij, hjiR, huniq⟩ := hR i ((hmem_ones i).mpr hxi)
        have hxj : x j = true := (hmem_ones j).mp hj_ones
        refine ⟨j, hji, hxj, ?_, ?_, fun k => ?_⟩
        · rw [sat_relYAtom_binInterp]; simp [extendEnv, hxi, hxj, hij]
        · rw [sat_relYAtom_binInterp]; simp [extendEnv, hxi, hxj, hjiR]
        · by_cases hki : k = i
          · exact Or.inl hki
          · by_cases hxk : x k = true
            · by_cases hRik : R i k = true
              · exact Or.inr (Or.inr (huniq k ((hmem_ones k).mpr hxk) hki hRik))
              · exact Or.inr (Or.inl fun h => by
                  rw [sat_relYAtom_binInterp] at h
                  simp [extendEnv, hxi, hxk, hRik] at h)
            · exact Or.inr (Or.inl fun h => by
                rw [sat_relYAtom_binInterp] at h
                have hxf : x k = false := Bool.eq_false_iff.mpr hxk
                simp [extendEnv, hxf] at h)
      · exact Or.inl hxi
    · rintro ⟨interp, hsat⟩
      let R : Fin L → Fin L → Bool :=
        fun u v => interp ⟨0, by decide⟩ (fun idx => if idx.val = 0 then u else v)
      have hinv : ∀ i ∈ ones, ∃ j ∈ ones, j ≠ i ∧ R i j = true ∧ R j i = true ∧
          ∀ k ∈ ones, k ≠ i → R i k = true → j = k := by
        intro i hi
        have hxi : x i = true := (hmem_ones i).mp hi
        rcases hsat i with hnx | ⟨j, hji, hxj, hij, hjiR, huniq⟩
        · exact absurd hxi hnx
        · rw [sat_relYAtom] at hij hjiR
          refine ⟨j, (hmem_ones j).mpr hxj, hji, hij, hjiR, fun k _ hki hRik => ?_⟩
          rcases huniq k with h1 | h2 | h3
          · exact absurd h1 hki
          · dsimp only [RelStructure.sat] at h2; rw [sat_relYAtom] at h2; exact absurd hRik h2
          · exact h3
      have heven := fpf_involution_implies_even ones.length ones R (Nat.le_refl _) hnd hinv
      have hne1 : ones.length % 2 ≠ 1 := by omega
      have hfalse : decide (ones.length % 2 = 1) = false := decide_eq_false hne1
      change (!decide (ones.length % 2 = 1)) = true
      rw [hfalse]; rfl

/-- Complete `Σ¹₁` relational specification of `Parity` via `parityPosBody`. -/
def parityPosSigma11Def : Sigma11Def parityFn where
  sig := [2]
  body := parityPosBody
  spec := by
    intro L x
    let ones := (List.finRange L).filter fun i => x i
    have hnd : ones.Nodup := (List.nodup_finRange L).filter _
    have hmem_ones : ∀ i : Fin L, i ∈ ones ↔ x i = true := by
      intro i; simp [ones]
    dsimp only [parityFn, hammingWeight]
    constructor
    · intro hodd
      have hmod1 : ones.length % 2 = 1 := of_decide_eq_true hodd
      cases hones : ones with
      | nil => rw [hones] at hmod1; simp at hmod1
      | cons c rest =>
        have hc_ones : c ∈ ones := hones ▸ List.mem_cons_self
        have hxc : x c = true := (hmem_ones c).mp hc_ones
        have hnd_c : c ∉ rest ∧ rest.Nodup := List.nodup_cons.mp (hones ▸ hnd)
        have hrest_even : rest.length % 2 = 0 := by
          rw [hones, List.length_cons] at hmod1; omega
        obtain ⟨R, hR⟩ := even_list_exists_fpf_involution rest hnd_c.2 hrest_even
        refine ⟨binInterp (fun u v => decide (u ∈ rest) && decide (v ∈ rest) && R u v), ?_⟩
        refine ⟨c, hxc, fun i => ?_⟩
        by_cases hic : i = c
        · exact Or.inl hic
        · by_cases hxi : x i = true
          · right; right
            have hi_rest : i ∈ rest := by
              have hi_ones := (hmem_ones i).mpr hxi
              rw [hones] at hi_ones
              exact (List.mem_cons.mp hi_ones).resolve_left hic
            obtain ⟨j, hj_rest, hji, hij, hjiR, huniq⟩ := hR i hi_rest
            have hjc : j ≠ c := fun h => hnd_c.1 (h ▸ hj_rest)
            have hxj : x j = true := (hmem_ones j).mp (hones ▸ List.mem_cons_of_mem c hj_rest)
            refine ⟨j, hjc, hji, hxj, ?_, ?_, fun k => ?_⟩
            · rw [sat_relYAtom_binInterp]; simp [extendEnv, hi_rest, hj_rest, hij]
            · rw [sat_relYAtom_binInterp]; simp [extendEnv, hi_rest, hj_rest, hjiR]
            · by_cases hkc : k = c
              · exact Or.inl hkc
              · by_cases hki : k = i
                · exact Or.inr (Or.inl hki)
                · by_cases hk_rest : k ∈ rest
                  · by_cases hRik : R i k = true
                    · exact Or.inr (Or.inr (Or.inr (huniq k hk_rest hki hRik)))
                    · exact Or.inr (Or.inr (Or.inl fun h => by
                        rw [sat_relYAtom_binInterp] at h
                        simp [extendEnv, hi_rest, hk_rest, hRik] at h))
                  · exact Or.inr (Or.inr (Or.inl fun h => by
                      rw [sat_relYAtom_binInterp] at h
                      simp [extendEnv, hk_rest] at h))
          · exact Or.inr (Or.inl hxi)
    · rintro ⟨interp, c, hxc, hrest_sat⟩
      let R : Fin L → Fin L → Bool :=
        fun u v => interp ⟨0, by decide⟩ (fun idx => if idx.val = 0 then u else v)
      have hc_ones : c ∈ ones := (hmem_ones c).mpr hxc
      let rest := ones.erase c
      have hrest_nd : rest.Nodup := hnd.erase c
      have hrest_len : rest.length + 1 = ones.length := by
        have h := List.length_erase_of_mem hc_ones
        have hpos : 0 < ones.length := List.length_pos_of_mem hc_ones
        dsimp only [rest]
        omega
      have hinv : ∀ i ∈ rest, ∃ j ∈ rest, j ≠ i ∧ R i j = true ∧ R j i = true ∧
          ∀ k ∈ rest, k ≠ i → R i k = true → j = k := by
        intro i hi
        have hi_ones : i ∈ ones := List.mem_of_mem_erase hi
        have hic : i ≠ c := fun h => (List.Nodup.not_mem_erase hnd) (h ▸ hi)
        have hxi : x i = true := (hmem_ones i).mp hi_ones
        rcases hrest_sat i with h1 | h2 | ⟨j, hjc, hji, hxj, hij, hjiR, huniq⟩
        · exact absurd h1 hic
        · exact absurd hxi h2
        · rw [sat_relYAtom] at hij hjiR
          have hj_rest : j ∈ rest := (List.mem_erase_of_ne hjc).mpr ((hmem_ones j).mpr hxj)
          refine ⟨j, hj_rest, hji, hij, hjiR, fun k hk hki hRik => ?_⟩
          have hkc : k ≠ c := fun h => (List.Nodup.not_mem_erase hnd) (h ▸ hk)
          rcases huniq k with h1 | h2 | h3 | h4
          · exact absurd h1 hkc
          · exact absurd h2 hki
          · dsimp only [RelStructure.sat] at h3; rw [sat_relYAtom] at h3; exact absurd hRik h3
          · exact h4
      have heven := fpf_involution_implies_even rest.length rest R (Nat.le_refl _) hrest_nd hinv
      change decide (ones.length % 2 = 1) = true
      exact decide_eq_true (by omega)

/-- Complete `Σ¹₁ ∩ Π¹₁` relational definition of `Parity`. -/
def paritySigma11Pi11Def : Sigma11Pi11Def parityFn where
  negDef := parityNegSigma11Def
  posDef := parityPosSigma11Def

/-- `Σ¹₁` formula defining `Majority` (`#₁(x) ≥ #₀(x)`) over signature `[2]`:
`Y` encodes an injection from `{i | ¬X(i)}` into `{j | X(j)}`. -/
def majorityPosBody : RelFormula [2] 0 :=
  .conj
    (.all (.disj (.input ⟨0, by decide⟩)
      (.ex (.conj (.input ⟨1, by decide⟩)
        (.conj (relYAtom ⟨0, by decide⟩ ⟨1, by decide⟩)
          (.all (.disj (.neg (relYAtom ⟨0, by decide⟩ ⟨2, by decide⟩))
            (.eq ⟨2, by decide⟩ ⟨1, by decide⟩))))))))
    (.all (.all (.all (.disj (.neg (relYAtom ⟨0, by decide⟩ ⟨2, by decide⟩))
      (.disj (.neg (relYAtom ⟨1, by decide⟩ ⟨2, by decide⟩))
        (.eq ⟨0, by decide⟩ ⟨1, by decide⟩))))))

/-- `Σ¹₁` formula defining `¬Majority` (`#₀(x) ≥ #₁(x) + 1`) over signature `[2]`:
there exists `c` with `¬X(c)` such that `Y` encodes an injection from `{i | X(i)}` into
`{j | ¬X(j) ∧ j ≠ c}`. -/
def majorityNegBody : RelFormula [2] 0 :=
  .ex (.conj (.neg (.input ⟨0, by decide⟩))
    (.conj
      (.all (.disj (.neg (.input ⟨1, by decide⟩))
        (.ex (.conj (.neg (.input ⟨2, by decide⟩))
          (.conj (.neg (.eq ⟨2, by decide⟩ ⟨0, by decide⟩))
            (.conj (relYAtom ⟨1, by decide⟩ ⟨2, by decide⟩)
              (.all (.disj (.neg (relYAtom ⟨1, by decide⟩ ⟨3, by decide⟩))
                (.eq ⟨3, by decide⟩ ⟨2, by decide⟩)))))))))
      (.all (.all (.all (.disj (.neg (relYAtom ⟨1, by decide⟩ ⟨3, by decide⟩))
        (.disj (.neg (relYAtom ⟨2, by decide⟩ ⟨3, by decide⟩))
          (.eq ⟨1, by decide⟩ ⟨2, by decide⟩))))))))

private theorem nodup_le_length_of_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : List α) (B : List β) (hA : A.Nodup) (f : α → β)
    (hmem : ∀ a ∈ A, f a ∈ B) (hinj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, f a₁ = f a₂ → a₁ = a₂) :
    A.length ≤ B.length :=
  PNP.AC0ParityLowerBound.list_length_le_of_inj_mem f hA hmem hinj

private theorem list_inj_of_length_le {α : Type} [DecidableEq α] (A B : List α)
    (hB : B.Nodup) (hle : A.length ≤ B.length) :
    ∃ R : α → α → Bool,
      (∀ a ∈ A, ∃ b ∈ B, R a b = true ∧ ∀ b', R a b' = true → b' = b) ∧
      (∀ a₁ a₂ b, R a₁ b = true → R a₂ b = true → a₁ = a₂) := by
  let R : α → α → Bool := fun a b =>
    if ha : a ∈ A then
      decide (b = B[A.idxOf a]'(Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr ha) hle))
    else false
  refine ⟨R, ?_, ?_⟩
  · intro a ha
    have hlt : A.idxOf a < B.length := Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr ha) hle
    refine ⟨B[A.idxOf a]'hlt, List.getElem_mem hlt, ?_, ?_⟩
    · simp [R, ha]
    · intro b' hb'
      simp only [R, ha, ↓reduceDIte, decide_eq_true_eq] at hb'
      exact hb'
  · intro a₁ a₂ b h1 h2
    dsimp only [R] at h1 h2
    split_ifs at h1 with ha1
    split_ifs at h2 with ha2
    have hb1 : b = B[A.idxOf a₁]'_ := of_decide_eq_true h1
    have hb2 : b = B[A.idxOf a₂]'_ := of_decide_eq_true h2
    have heqB : B[A.idxOf a₁]'(Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr ha1) hle) =
        B[A.idxOf a₂]'(Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr ha2) hle) :=
      hb1.symm.trans hb2
    have hidx := (List.Nodup.getElem_inj_iff hB).mp heqB
    have hg1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha1)
    have hg2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha2)
    rw [← hg1, ← hg2]
    exact congrArg (fun k => A[k]?) hidx |> fun h => by
      have hlt1 := List.idxOf_lt_length_iff.mpr ha1
      have hlt2 := List.idxOf_lt_length_iff.mpr ha2
      simp only [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2,
        Option.some.injEq] at h
      exact h

/-- Complete `Σ¹₁` relational specification of `Majority` via `majorityPosBody`. -/
def majorityPosSigma11Def : Sigma11Def majorityFn where
  sig := [2]
  body := majorityPosBody
  spec := by
    intro L x
    let ones := (List.finRange L).filter fun i => x i
    let zeros := (List.finRange L).filter fun i => !x i
    have hsplit : ones.length + zeros.length = L := by
      have haux : ∀ l : List (Fin L),
          (l.filter fun i => x i).length + (l.filter fun i => !x i).length = l.length := by
        intro l; induction l with
        | nil => rfl
        | cons a as ih => cases hxa : x a <;> simp [hxa] <;> omega
      simpa [ones, zeros, List.length_finRange] using haux (List.finRange L)
    have hnd1 : ones.Nodup := (List.nodup_finRange L).filter _
    have hnd0 : zeros.Nodup := (List.nodup_finRange L).filter _
    dsimp only [majorityFn, hammingWeight]
    constructor
    · intro hmaj
      have hge : L ≤ 2 * ones.length := of_decide_eq_true hmaj
      have hle : zeros.length ≤ ones.length := by omega
      obtain ⟨R, htot, hinj⟩ := list_inj_of_length_le zeros ones hnd1 hle
      refine ⟨binInterp R, ?_, ?_⟩
      · intro i
        by_cases hxi : x i = true
        · exact Or.inl hxi
        · right
          have hi0 : i ∈ zeros := List.mem_filter.mpr
            ⟨List.mem_finRange i, by simp [Bool.eq_false_iff.mpr hxi]⟩
          obtain ⟨j, hj1, hRij, huniq⟩ := htot i hi0
          refine ⟨j, (List.mem_filter.mp hj1).2, ?_, fun j' => ?_⟩
          · rw [sat_relYAtom_binInterp]; exact hRij
          · by_cases hR : R i j' = true
            · exact Or.inr (huniq j' hR)
            · exact Or.inl (by dsimp only [RelStructure.sat]; rw [sat_relYAtom_binInterp]; exact hR)
      · intro i₁ i₂ j
        by_cases h1 : R i₁ j = true
        · by_cases h2 : R i₂ j = true
          · exact Or.inr (Or.inr (hinj i₁ i₂ j h1 h2))
          · exact Or.inr (Or.inl (by dsimp only [RelStructure.sat]; rw [sat_relYAtom_binInterp]; exact h2))
        · exact Or.inl (by dsimp only [RelStructure.sat]; rw [sat_relYAtom_binInterp]; exact h1)
    · rintro ⟨interp, htot, hinj⟩
      let R : Fin L → Fin L → Bool :=
        fun u v => interp ⟨0, by decide⟩ (fun idx => if idx.val = 0 then u else v)
      have hex : ∀ i ∈ zeros, ∃ j ∈ ones, R i j = true := by
        intro i hi0
        have hxf : x i = false := by
          have h := (List.mem_filter.mp hi0).2
          cases hx : x i <;> simp [hx] at h ⊢
        rcases htot i with hxt | ⟨j, hxj, hRij, _⟩
        · simp only [RelStructure.sat, extendEnv, Nat.not_lt_zero, ↓reduceDIte] at hxt
          rw [hxf] at hxt; cases hxt
        · rw [sat_relYAtom] at hRij
          exact ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, hxj⟩, hRij⟩
      let f : Fin L → Fin L := fun i =>
        match (List.finRange L).find? fun j => x j && R i j with
        | some j => j
        | none => i
      have hf_mem : ∀ i ∈ zeros, f i ∈ ones ∧ R i (f i) = true := by
        intro i hi0
        obtain ⟨j, hj1, hRij⟩ := hex i hi0
        have hxj : x j = true := (List.mem_filter.mp hj1).2
        have hfind : ∃ j', ((List.finRange L).find? fun k => x k && R i k) = some j' := by
          cases hf : (List.finRange L).find? fun k => x k && R i k with
          | some j' => exact ⟨j', rfl⟩
          | none =>
            have hnone := List.find?_eq_none.mp hf j (List.mem_finRange j)
            simp [hxj, hRij] at hnone
        obtain ⟨j', hj'⟩ := hfind
        have hp := List.find?_some hj'
        simp only [Bool.and_eq_true] at hp
        have hfeq : f i = j' := by simp [f, hj']
        rw [hfeq]
        exact ⟨List.mem_filter.mpr ⟨List.mem_finRange j', hp.1⟩, hp.2⟩
      have hle : zeros.length ≤ ones.length :=
        nodup_le_length_of_inj zeros ones hnd0 f (fun i hi => (hf_mem i hi).1)
          fun i₁ h1 i₂ h2 heq => by
            have hR1 := (hf_mem i₁ h1).2
            have hR2 := (hf_mem i₂ h2).2
            rw [← heq] at hR2
            rcases hinj i₁ i₂ (f i₁) with hn1 | hn2 | heqi
            · dsimp only [RelStructure.sat] at hn1; rw [sat_relYAtom] at hn1; exact absurd hR1 hn1
            · dsimp only [RelStructure.sat] at hn2; rw [sat_relYAtom] at hn2; exact absurd hR2 hn2
            · exact heqi
      change decide (L ≤ 2 * ones.length) = true
      exact decide_eq_true (by omega)

/-- Complete `Σ¹₁` relational specification of `¬Majority` via `majorityNegBody`. -/
def majorityNegSigma11Def : Sigma11Def (fun L x => !majorityFn L x) where
  sig := [2]
  body := majorityNegBody
  spec := by
    intro L x
    let ones := (List.finRange L).filter fun i => x i
    let zeros := (List.finRange L).filter fun i => !x i
    have hsplit : ones.length + zeros.length = L := by
      have haux : ∀ l : List (Fin L),
          (l.filter fun i => x i).length + (l.filter fun i => !x i).length = l.length := by
        intro l; induction l with
        | nil => rfl
        | cons a as ih => cases hxa : x a <;> simp [hxa] <;> omega
      simpa [ones, zeros, List.length_finRange] using haux (List.finRange L)
    have hnd1 : ones.Nodup := (List.nodup_finRange L).filter _
    have hnd0 : zeros.Nodup := (List.nodup_finRange L).filter _
    dsimp only [majorityFn, hammingWeight]
    constructor
    · intro hneg
      have hlt : 2 * ones.length < L := by
        have hfalse : decide (L ≤ 2 * ones.length) = false := by
          dsimp only [ones]; exact (Bool.not_eq_true' _).mp hneg
        have hnot := decide_eq_false_iff_not.mp hfalse
        omega
      have hzpos : 0 < zeros.length := by omega
      cases hz : zeros with
      | nil => rw [hz] at hzpos; simp at hzpos
      | cons c zrest =>
        have hc0 : c ∈ zeros := hz ▸ List.mem_cons_self
        have hxc : x c ≠ true := by
          have h := (List.mem_filter.mp hc0).2
          cases hx : x c <;> simp [hx] at h ⊢
        have hndz := List.nodup_cons.mp (hz ▸ hnd0)
        have hle : ones.length ≤ zrest.length := by
          rw [hz, List.length_cons] at hsplit; omega
        obtain ⟨R, htot, hinj⟩ := list_inj_of_length_le ones zrest hndz.2 hle
        refine ⟨binInterp R, c, hxc, ?_, ?_⟩
        · intro i
          by_cases hxi : x i = true
          · right
            have hi1 : i ∈ ones := List.mem_filter.mpr ⟨List.mem_finRange i, hxi⟩
            obtain ⟨j, hjz, hRij, huniq⟩ := htot i hi1
            have hj0 : j ∈ zeros := hz ▸ List.mem_cons_of_mem c hjz
            have hxj : x j ≠ true := by
              have h := (List.mem_filter.mp hj0).2
              cases hx : x j <;> simp [hx] at h ⊢
            have hjc : j ≠ c := fun h => hndz.1 (h ▸ hjz)
            refine ⟨j, hxj, hjc, ?_, fun j' => ?_⟩
            · rw [sat_relYAtom_binInterp]; exact hRij
            · by_cases hR : R i j' = true
              · exact Or.inr (huniq j' hR)
              · exact Or.inl (by dsimp only [RelStructure.sat]; rw [sat_relYAtom_binInterp]; exact hR)
          · exact Or.inl hxi
        · intro i₁ i₂ j
          by_cases h1 : R i₁ j = true
          · by_cases h2 : R i₂ j = true
            · exact Or.inr (Or.inr (hinj i₁ i₂ j h1 h2))
            · exact Or.inr (Or.inl (by dsimp only [RelStructure.sat]; rw [sat_relYAtom_binInterp]; exact h2))
          · exact Or.inl (by dsimp only [RelStructure.sat]; rw [sat_relYAtom_binInterp]; exact h1)
    · rintro ⟨interp, c, hxc, htot, hinj⟩
      simp only [RelStructure.sat, extendEnv, Nat.not_lt_zero, ↓reduceDIte] at hxc
      let R : Fin L → Fin L → Bool :=
        fun u v => interp ⟨0, by decide⟩ (fun idx => if idx.val = 0 then u else v)
      have hc0 : c ∈ zeros := List.mem_filter.mpr
        ⟨List.mem_finRange c, by simp [Bool.eq_false_iff.mpr hxc]⟩
      let zrest := zeros.erase c
      have hzrest_len : zrest.length + 1 = zeros.length := by
        have h := List.length_erase_of_mem hc0
        have hpos : 0 < zeros.length := List.length_pos_of_mem hc0
        dsimp only [zrest]
        omega
      let f : Fin L → Fin L := fun i =>
        match (List.finRange L).find? fun j => !x j && decide (j ≠ c) && R i j with
        | some j => j
        | none => i
      have hf_mem : ∀ i ∈ ones, f i ∈ zrest ∧ R i (f i) = true := by
        intro i hi1
        have hxi : x i = true := (List.mem_filter.mp hi1).2
        rcases htot i with hnx | ⟨j, hxj, hjc, hRij, _⟩
        · simp only [RelStructure.sat, extendEnv, ↓reduceDIte,
            Nat.not_lt.mpr (Nat.le_refl 1)] at hnx
          exact absurd hxi hnx
        · simp only [RelStructure.sat, extendEnv, Nat.not_lt_zero, ↓reduceDIte,
            show ¬ (2 : Nat) < 2 from Nat.lt_irrefl 2,
            show (0 : Nat) < 2 from by decide,
            show (0 : Nat) < 1 from by decide] at hxj hjc
          rw [sat_relYAtom] at hRij
          have hRij' : R i j = true := by
            simpa only [R, extendEnv, show ¬ (2 : Nat) < 2 from Nat.lt_irrefl 2,
              show (1 : Nat) < 2 from by decide,
              show ¬ (1 : Nat) < 1 from Nat.lt_irrefl 1, ↓reduceDIte] using hRij
          have hxjf : x j = false := Bool.eq_false_iff.mpr hxj
          have hfind : ∃ j',
              ((List.finRange L).find? fun k => !x k && decide (k ≠ c) && R i k) = some j' := by
            cases hf : (List.finRange L).find? fun k => !x k && decide (k ≠ c) && R i k with
            | some j' => exact ⟨j', rfl⟩
            | none =>
              have hnone := List.find?_eq_none.mp hf j (List.mem_finRange j)
              simp [hxjf, hjc, hRij'] at hnone
          obtain ⟨j', hj'⟩ := hfind
          have hp := List.find?_some hj'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
          have hfeq : f i = j' := by dsimp only [f]; rw [hj']
          rw [hfeq]
          have hj'0 : j' ∈ zeros := List.mem_filter.mpr ⟨List.mem_finRange j', hp.1.1⟩
          exact ⟨(List.mem_erase_of_ne hp.1.2).mpr hj'0, hp.2⟩
      have hle : ones.length ≤ zrest.length :=
        nodup_le_length_of_inj ones zrest hnd1 f (fun i hi => (hf_mem i hi).1)
          fun i₁ h1 i₂ h2 heq => by
            have hR1 := (hf_mem i₁ h1).2
            have hR2 := (hf_mem i₂ h2).2
            rw [← heq] at hR2
            rcases hinj i₁ i₂ (f i₁) with hn1 | hn2 | heqi
            · dsimp only [RelStructure.sat] at hn1; rw [sat_relYAtom] at hn1; exact absurd hR1 hn1
            · dsimp only [RelStructure.sat] at hn2; rw [sat_relYAtom] at hn2; exact absurd hR2 hn2
            · exact heqi
      have hfalse : decide (L ≤ 2 * ones.length) = false := decide_eq_false (by omega)
      change (!decide (L ≤ 2 * ones.length)) = true
      rw [hfalse]; rfl

/-- Complete `Σ¹₁ ∩ Π¹₁` relational definition of `Majority`. -/
def majoritySigma11Pi11Def : Sigma11Pi11Def majorityFn where
  negDef := majorityNegSigma11Def
  posDef := majorityPosSigma11Def

/-! ### `l`-Sparse Matrices, Nisan–Wigderson Generators, & Paris–Wilkie `τ_b(NW_{f,A})` -/

/-- An `M × N` `L`-sparse `0`–`1` matrix `A`, presented via its row-support maps
`row i : Fin L → Fin N` listing the `L` distinct column indices in `J_i(A)`. -/
structure SparseMatrix (M N L : Nat) where
  row : Fin M → Fin L → Fin N
  row_inj : ∀ i : Fin M, Function.Injective (row i)

/-- Restriction `a|_{J_i(A)}` of a seed `a : Fin N → Bool` to row `i` of `A`. -/
def SparseMatrix.restrict {M N L : Nat} (A : SparseMatrix M N L) (a : Fin N → Bool)
    (i : Fin M) : Fin L → Bool :=
  fun x => a (A.row i x)

/-- Nisan–Wigderson generator `NW_{f,A} : {0,1}^N → {0,1}^M` defined by
`(NW_{f,A}(a))_i = f_L(a|_{J_i(A)})`. -/
def nwGenRel {M N L : Nat} (f : ∀ k : Nat, (Fin k → Bool) → Bool)
    (A : SparseMatrix M N L) (a : Fin N → Bool) : Fin M → Bool :=
  fun i => f L (A.restrict a i)

/-- Membership `b ∈ Rng(NW_{f,A})`. -/
def InNWRange {M N L : Nat} (f : ∀ k : Nat, (Fin k → Bool) → Bool)
    (A : SparseMatrix M N L) (b : Fin M → Bool) : Prop :=
  ∃ a : Fin N → Bool, nwGenRel f A a = b

/-- Base-`L` encoding of a tuple `xs : Fin a → Fin L` as a flat index in `Fin (L ^ a)`. -/
def encodeTuple (L : Nat) : ∀ {a : Nat}, (Fin a → Fin L) → Fin (L ^ a)
  | 0, _ => ⟨0, by simp⟩
  | a + 1, xs =>
    let rest := encodeTuple L (fun j : Fin a => xs j.castSucc)
    let head := xs (Fin.last a)
    ⟨rest.val * L + head.val, by
      have hr : rest.val + 1 ≤ L ^ a := rest.isLt
      have hh : head.val < L := head.isLt
      have hmul : rest.val * L + L ≤ L ^ a * L := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right L hr
      rw [Nat.pow_succ]
      omega⟩

/-- Base-`L` decoding inverse to `encodeTuple`. -/
def decodeTuple (L : Nat) : ∀ {a : Nat}, Fin (L ^ a) → (Fin a → Fin L)
  | 0, _ => Fin.elim0
  | a + 1, idx =>
    have hL : 0 < L := by
      have hpos : 0 < L ^ (a + 1) := Nat.lt_of_le_of_lt (Nat.zero_le _) idx.isLt
      cases L with
      | zero => simp at hpos
      | succ _ => exact Nat.succ_pos _
    let q : Fin (L ^ a) := ⟨idx.val / L, by
      have hlt : idx.val < L * L ^ a := by
        rw [Nat.mul_comm, ← Nat.pow_succ]; exact idx.isLt
      exact Nat.div_lt_of_lt_mul hlt⟩
    let rem : Fin L := ⟨idx.val % L, Nat.mod_lt _ hL⟩
    extendEnv (decodeTuple L q) rem

/-- `decodeTuple` is a left inverse of `encodeTuple`. -/
theorem decodeTuple_encodeTuple (L : Nat) :
    ∀ {a : Nat} (xs : Fin a → Fin L), decodeTuple L (encodeTuple L xs) = xs
  | 0, xs => funext fun i => Fin.elim0 i
  | a + 1, xs => by
    funext i
    have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) (xs (Fin.last a)).isLt
    dsimp only [decodeTuple, encodeTuple, extendEnv]
    split_ifs with hi
    · have hdiv : ((encodeTuple L fun j : Fin a => xs j.castSucc).val * L +
          (xs (Fin.last a)).val) / L =
          (encodeTuple L fun j : Fin a => xs j.castSucc).val := by
        rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt (xs (Fin.last a)).isLt, Nat.add_zero]
      have hq : (⟨((encodeTuple L fun j : Fin a => xs j.castSucc).val * L +
          (xs (Fin.last a)).val) / L,
          Nat.div_lt_of_lt_mul (by
            have hlt : (encodeTuple L xs).val < L * L ^ a := by
              rw [Nat.mul_comm, ← Nat.pow_succ]; exact (encodeTuple L xs).isLt
            exact hlt)⟩ : Fin (L ^ a)) =
          encodeTuple L (fun j : Fin a => xs j.castSucc) := Fin.ext hdiv
      rw [hq, decodeTuple_encodeTuple L]
      rfl
    · have hlast : i = Fin.last a := Fin.ext (by have := i.isLt; dsimp only [Fin.last]; omega)
      subst hlast
      apply Fin.ext
      dsimp only
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (xs (Fin.last a)).isLt]

/-- Total witness variables needed for relational signature `sig` on universe `Fin L`. -/
def witVarCount (sig : List Nat) (L : Nat) : Nat :=
  (sig.map fun a => L ^ a).foldl (· + ·) 0

/-- Starting offset of witness relation `r` inside a witness block of size `witVarCount sig L`. -/
def witVarOffset (sig : List Nat) (L : Nat) (r : Fin sig.length) : Nat :=
  ((sig.take r.val).map fun a => L ^ a).foldl (· + ·) 0

private theorem foldl_add_init (l : List Nat) (init : Nat) :
    l.foldl (· + ·) init = init + l.foldl (· + ·) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + x), ih x, Nat.add_assoc]

/-- Every relation tuple index stays strictly below `witVarCount sig L`. -/
theorem witVarOffset_add_lt (sig : List Nat) (L : Nat) (r : Fin sig.length)
    (t : Fin (L ^ sig[r])) :
    witVarOffset sig L r + t.val < witVarCount sig L := by
  dsimp only [witVarOffset, witVarCount]
  have hsplit : sig = sig.take r.val ++ sig[r.val] :: sig.drop (r.val + 1) := by
    have h1 := (List.take_append_drop r.val sig).symm
    have h2 : sig.drop r.val = sig[r.val] :: sig.drop (r.val + 1) :=
      List.drop_eq_getElem_cons r.isLt
    rw [h2] at h1
    exact h1
  conv_rhs =>
    rw [hsplit, List.map_append, List.map_cons, List.foldl_append, List.foldl_cons,
      foldl_add_init]
  have ht : t.val < L ^ sig[r.val] := t.isLt
  omega

/-- Uniform per-row witness block width for a `Σ¹₁ ∩ Π¹₁` pair `(sig₀, sig₁)`. -/
def rowWitWidth (sig₀ sig₁ : List Nat) (L : Nat) : Nat :=
  max (witVarCount sig₀ L) (witVarCount sig₁ L)

/-- Total propositional variables in `τ_b(NW_{f,A})`: `N` seed variables plus `M` disjoint row
witness blocks of width `rowWitWidth sig₀ sig₁ L`. -/
def tauNWVars (sig₀ sig₁ : List Nat) (M N L : Nat) : Nat :=
  N + M * rowWitWidth sig₀ sig₁ L

/-- Seed variable index `p_j` (`j : Fin N`) inside `Fin (tauNWVars sig₀ sig₁ M N L)`. -/
def seedVar (sig₀ sig₁ : List Nat) (M N L : Nat) (j : Fin N) :
    Fin (tauNWVars sig₀ sig₁ M N L) :=
  ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right N _)⟩

/-- Witness variable index for row `i`, relation `r`, and tuple `xs` inside `tauNWVars`. -/
def rowWitVar (sig₀ sig₁ : List Nat) {M N L : Nat} (i : Fin M) (sig : List Nat)
    (hsig : witVarCount sig L ≤ rowWitWidth sig₀ sig₁ L) (r : Fin sig.length)
    (xs : Fin sig[r] → Fin L) : Fin (tauNWVars sig₀ sig₁ M N L) :=
  ⟨N + i.val * rowWitWidth sig₀ sig₁ L + (witVarOffset sig L r + (encodeTuple L xs).val), by
    have hlt := Nat.lt_of_lt_of_le (witVarOffset_add_lt sig L r (encodeTuple L xs)) hsig
    have hi : i.val + 1 ≤ M := i.isLt
    have hmul : i.val * rowWitWidth sig₀ sig₁ L + rowWitWidth sig₀ sig₁ L ≤
        M * rowWitWidth sig₀ sig₁ L := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hi
    dsimp only [tauNWVars]
    omega⟩

/-- Paris–Wilkie propositional translation `⟨φ⟩_L` of a relational first-order formula `φ` into an
XOR-free constant-depth `AC02Formula totalVars`, given input variable map `inVar` and witness
relation variable map `relVar`. -/
def pwRelTranslate {sig : List Nat} {L totalVars : Nat}
    (inVar : Fin L → Fin totalVars)
    (relVar : (r : Fin sig.length) → (Fin sig[r] → Fin L) → Fin totalVars) :
    {fv : Nat} → RelFormula sig fv → (Fin fv → Fin L) → AC02Formula totalVars
  | _, .eq x y, env => .const (decide (env x = env y))
  | _, .input x, env => .var (inVar (env x))
  | _, .rel r args, env => .var (relVar r (fun j => env (args j)))
  | _, .neg φ, env => .neg (pwRelTranslate inVar relVar φ env)
  | _, .conj φ ψ, env => .andList [pwRelTranslate inVar relVar φ env,
      pwRelTranslate inVar relVar ψ env]
  | _, .disj φ ψ, env => .orList [pwRelTranslate inVar relVar φ env,
      pwRelTranslate inVar relVar ψ env]
  | _, .all φ, env =>
    .andList ((List.finRange L).map fun u => pwRelTranslate inVar relVar φ (extendEnv env u))
  | _, .ex φ, env =>
    .orList ((List.finRange L).map fun u => pwRelTranslate inVar relVar φ (extendEnv env u))

/-- Every `pwRelTranslate` formula is XOR-free (`hasNoXor = true`). -/
theorem pwRelTranslate_hasNoXor {sig : List Nat} {L totalVars : Nat}
    (inVar : Fin L → Fin totalVars)
    (relVar : (r : Fin sig.length) → (Fin sig[r] → Fin L) → Fin totalVars) :
    ∀ {fv : Nat} (φ : RelFormula sig fv) (env : Fin fv → Fin L),
      (pwRelTranslate inVar relVar φ env).hasNoXor = true
  | _, .eq _ _, _ => rfl
  | _, .input _, _ => rfl
  | _, .rel _ _, _ => rfl
  | _, .neg φ, env => pwRelTranslate_hasNoXor inVar relVar φ env
  | _, .conj φ ψ, env => by
    simp only [pwRelTranslate, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor,
      pwRelTranslate_hasNoXor inVar relVar φ env, pwRelTranslate_hasNoXor inVar relVar ψ env,
      Bool.and_self]
  | _, .disj φ ψ, env => by
    simp only [pwRelTranslate, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor,
      pwRelTranslate_hasNoXor inVar relVar φ env, pwRelTranslate_hasNoXor inVar relVar ψ env,
      Bool.and_self]
  | _, .all φ, env => by
    dsimp only [pwRelTranslate, AC02Formula.hasNoXor]
    rw [allNoXor_eq_all, List.all_map, List.all_eq_true]
    intro u _
    exact pwRelTranslate_hasNoXor inVar relVar φ (extendEnv env u)
  | _, .ex φ, env => by
    dsimp only [pwRelTranslate, AC02Formula.hasNoXor]
    rw [allNoXor_eq_all, List.all_map, List.all_eq_true]
    intro u _
    exact pwRelTranslate_hasNoXor inVar relVar φ (extendEnv env u)

/-- Exact semantic agreement of `pwRelTranslate` with `RelStructure.satBool`: evaluating
`pwRelTranslate` under a Boolean assignment `a` agrees with relational satisfaction on the induced
structure. -/
theorem pwRelTranslate_eval {sig : List Nat} {L totalVars : Nat}
    (inVar : Fin L → Fin totalVars)
    (relVar : (r : Fin sig.length) → (Fin sig[r] → Fin L) → Fin totalVars)
    (a : Assignment totalVars) :
    ∀ {fv : Nat} (φ : RelFormula sig fv) (env : Fin fv → Fin L),
      (pwRelTranslate inVar relVar φ env).eval a =
        (RelStructure.mk (fun u => a (inVar u)) (fun r xs => a (relVar r xs))).satBool φ env
  | _, .eq _ _, _ => rfl
  | _, .input _, _ => rfl
  | _, .rel _ _, _ => rfl
  | _, .neg φ, env => by
    dsimp only [pwRelTranslate, AC02Formula.eval, RelStructure.satBool]
    rw [pwRelTranslate_eval inVar relVar a φ env]
  | _, .conj φ ψ, env => by
    dsimp only [pwRelTranslate, AC02Formula.eval, AC02Formula.eval.evalAnd, RelStructure.satBool]
    rw [pwRelTranslate_eval inVar relVar a φ env, pwRelTranslate_eval inVar relVar a ψ env,
      Bool.and_true]
  | _, .disj φ ψ, env => by
    dsimp only [pwRelTranslate, AC02Formula.eval, AC02Formula.eval.evalOr, RelStructure.satBool]
    rw [pwRelTranslate_eval inVar relVar a φ env, pwRelTranslate_eval inVar relVar a ψ env,
      Bool.or_false]
  | _, .all φ, env => by
    dsimp only [pwRelTranslate, AC02Formula.eval, RelStructure.satBool]
    have hall : ∀ (l : List (Fin L)),
        AC02Formula.eval.evalAnd a
          (l.map fun u => pwRelTranslate inVar relVar φ (extendEnv env u)) =
        l.all fun u => (RelStructure.mk (fun v => a (inVar v))
          (fun r xs => a (relVar r xs))).satBool φ (extendEnv env u) := by
      intro l
      induction l with
      | nil => rfl
      | cons u us ih =>
        simp only [List.map_cons, AC02Formula.eval.evalAnd, List.all_cons,
          pwRelTranslate_eval inVar relVar a φ (extendEnv env u), ih]
    exact hall (List.finRange L)
  | _, .ex φ, env => by
    dsimp only [pwRelTranslate, AC02Formula.eval, RelStructure.satBool]
    have hany : ∀ (l : List (Fin L)),
        AC02Formula.eval.evalOr a
          (l.map fun u => pwRelTranslate inVar relVar φ (extendEnv env u)) =
        l.any fun u => (RelStructure.mk (fun v => a (inVar v))
          (fun r xs => a (relVar r xs))).satBool φ (extendEnv env u) := by
      intro l
      induction l with
      | nil => rfl
      | cons u us ih =>
        simp only [List.map_cons, AC02Formula.eval.evalOr, List.any_cons,
          pwRelTranslate_eval inVar relVar a φ (extendEnv env u), ih]
    exact hany (List.finRange L)

/-- Row formula `⟨φ_{b_i}⟩_L(p|_{J_i(A)}, q_i)` for row `i` of `τ_b(NW_{f,A})`. -/
def pwNWRow {sig₀ sig₁ : List Nat} {M N L : Nat}
    (A : SparseMatrix M N L) (b : Fin M → Bool)
    (φ₀ : RelFormula sig₀ 0) (φ₁ : RelFormula sig₁ 0) (i : Fin M) :
    AC02Formula (tauNWVars sig₀ sig₁ M N L) :=
  let inV : Fin L → Fin (tauNWVars sig₀ sig₁ M N L) :=
    fun x => seedVar sig₀ sig₁ M N L (A.row i x)
  if b i then
    pwRelTranslate inV
      (rowWitVar sig₀ sig₁ i sig₁ (Nat.le_max_right _ _)) φ₁ Fin.elim0
  else
    pwRelTranslate inV
      (rowWitVar sig₀ sig₁ i sig₀ (Nat.le_max_left _ _)) φ₀ Fin.elim0

/-- Khaniki's Nisan–Wigderson propositional formula `τ_b(NW_{f,A})` based on the Paris–Wilkie
translation `(⟨φ₀⟩_L, ⟨φ₁⟩_L)` of a `Σ¹₁ ∩ Π¹₁` pair `(φ₀, φ₁)` (CCC '22, §2.1):
`⋁_{i : b_i = 1} ¬⟨φ₁⟩_L(p|_{J_i(A)}, q_i) ∨ ⋁_{i : b_i = 0} ¬⟨φ₀⟩_L(p|_{J_i(A)}, q_i)`. -/
def tauNWFormula {sig₀ sig₁ : List Nat} {M N L : Nat}
    (A : SparseMatrix M N L) (b : Fin M → Bool)
    (φ₀ : RelFormula sig₀ 0) (φ₁ : RelFormula sig₁ 0) :
    AC02Formula (tauNWVars sig₀ sig₁ M N L) :=
  .orList ((List.finRange M).map fun i => .neg (pwNWRow A b φ₀ φ₁ i))

/-- `tauNWFormula` is XOR-free. -/
theorem tauNWFormula_hasNoXor {sig₀ sig₁ : List Nat} {M N L : Nat}
    (A : SparseMatrix M N L) (b : Fin M → Bool)
    (φ₀ : RelFormula sig₀ 0) (φ₁ : RelFormula sig₁ 0) :
    (tauNWFormula A b φ₀ φ₁).hasNoXor = true := by
  dsimp only [tauNWFormula, AC02Formula.hasNoXor]
  rw [allNoXor_eq_all, List.all_map, List.all_eq_true]
  intro i _
  dsimp only [Function.comp_apply, AC02Formula.hasNoXor, pwNWRow]
  split_ifs <;> exact pwRelTranslate_hasNoXor _ _ _ _

/-- **Exact Semantic Characterization of `τ_b(NW_{f,A})`:**
for any `Σ¹₁ ∩ Π¹₁` definition `D` of `f`, `tauNWFormula A b D.negDef.body D.posDef.body` is a
propositional tautology if and only if `b ∉ Rng(NW_{f,A})`. -/
theorem tauNWFormula_tautology_iff_not_in_range {M N L : Nat}
    {f : ∀ k : Nat, (Fin k → Bool) → Bool} (D : Sigma11Pi11Def f)
    (A : SparseMatrix M N L) (b : Fin M → Bool) :
    (∀ a : Assignment (tauNWVars D.negDef.sig D.posDef.sig M N L),
      (tauNWFormula A b D.negDef.body D.posDef.body).eval a = true) ↔
    ¬ InNWRange f A b := by
  let W := rowWitWidth D.negDef.sig D.posDef.sig L
  have heval_or : ∀ (a : Assignment (tauNWVars D.negDef.sig D.posDef.sig M N L)),
      (tauNWFormula A b D.negDef.body D.posDef.body).eval a = true ↔
        ∃ i : Fin M, (pwNWRow A b D.negDef.body D.posDef.body i).eval a = false := by
    intro a
    dsimp only [tauNWFormula, AC02Formula.eval]
    have hany : ∀ l : List (Fin M),
        AC02Formula.eval.evalOr a (l.map fun i => .neg (pwNWRow A b D.negDef.body D.posDef.body i)) =
          l.any fun i => !(pwNWRow A b D.negDef.body D.posDef.body i).eval a := by
      intro l; induction l with
      | nil => rfl
      | cons i is ih => simp only [List.map_cons, AC02Formula.eval.evalOr, AC02Formula.eval,
          List.any_cons, ih]
    rw [hany, List.any_eq_true]
    constructor
    · rintro ⟨i, _, hi⟩
      exact ⟨i, by simpa [Bool.not_eq_true'] using hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, List.mem_finRange i, by simp [hi]⟩
  constructor
  · intro htaut ⟨seed, hseed⟩
    have hex_wit : ∀ i : Fin M,
        if b i then
          ∃ interp, (RelStructure.mk (A.restrict seed i) interp).sat D.posDef.body Fin.elim0
        else
          ∃ interp, (RelStructure.mk (A.restrict seed i) interp).sat D.negDef.body Fin.elim0 := by
      intro i
      have hbi : f L (A.restrict seed i) = b i := congrFun hseed i
      cases hbv : b i with
      | true =>
        simp only [↓reduceIte]
        rw [hbv] at hbi
        exact (D.posDef.spec L (A.restrict seed i)).mp hbi
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hbv] at hbi
        exact (D.negDef.spec L (A.restrict seed i)).mp (by simp [hbi])
    have hwit1 : ∀ (i : Fin M), b i = true →
        ∃ interp, (RelStructure.mk (A.restrict seed i) interp).sat D.posDef.body Fin.elim0 := by
      intro i hbi; have h := hex_wit i; simp [hbi] at h; exact h
    have hwit0 : ∀ (i : Fin M), b i = false →
        ∃ interp, (RelStructure.mk (A.restrict seed i) interp).sat D.negDef.body Fin.elim0 := by
      intro i hbi; have h := hex_wit i; simp [hbi] at h; exact h
    let rowVal : Fin M → Nat → Bool := fun i off =>
      if hbi : b i = true then
        let interp := Classical.choose (hwit1 i hbi)
        match (List.finRange D.posDef.sig.length).find? fun r =>
            decide (witVarOffset D.posDef.sig L r ≤ off ∧
              off < witVarOffset D.posDef.sig L r + L ^ D.posDef.sig[r]) with
        | some r =>
          if hlt : off - witVarOffset D.posDef.sig L r < L ^ D.posDef.sig[r] then
            interp r (decodeTuple L ⟨off - witVarOffset D.posDef.sig L r, hlt⟩)
          else false
        | none => false
      else
        let hbi0 : b i = false := Bool.eq_false_iff.mpr hbi
        let interp := Classical.choose (hwit0 i hbi0)
        match (List.finRange D.negDef.sig.length).find? fun r =>
            decide (witVarOffset D.negDef.sig L r ≤ off ∧
              off < witVarOffset D.negDef.sig L r + L ^ D.negDef.sig[r]) with
        | some r =>
          if hlt : off - witVarOffset D.negDef.sig L r < L ^ D.negDef.sig[r] then
            interp r (decodeTuple L ⟨off - witVarOffset D.negDef.sig L r, hlt⟩)
          else false
        | none => false
    let a : Assignment (tauNWVars D.negDef.sig D.posDef.sig M N L) := fun v =>
      if hv : v.val < N then seed ⟨v.val, hv⟩
      else
        let idx := v.val - N
        if hW : 0 < W then
          let iVal := idx / W
          let off := idx % W
          if hi : iVal < M then rowVal ⟨iVal, hi⟩ off else false
        else false
    have hdisj_off : ∀ (sig : List Nat) (r₁ r₂ : Fin sig.length) (t : Fin (L ^ sig[r₁])),
        witVarOffset sig L r₂ ≤ witVarOffset sig L r₁ + t.val →
        witVarOffset sig L r₁ + t.val < witVarOffset sig L r₂ + L ^ sig[r₂] →
        r₁ = r₂ := by
      intro sig r₁ r₂ t hle hlt
      have hmono : ∀ (r a : Fin sig.length), r.val < a.val →
          witVarOffset sig L r + L ^ sig[r] ≤ witVarOffset sig L a := by
        intro r a hra
        dsimp only [witVarOffset]
        have htake : sig.take a.val =
            sig.take r.val ++ sig[r.val] :: (sig.take a.val).drop (r.val + 1) := by
          have hdrop : (sig.take a.val).drop r.val =
              sig[r.val] :: ((sig.take a.val).drop (r.val + 1)) := by
            have hlt' : r.val < (sig.take a.val).length := by
              rw [List.length_take]; have := a.isLt; omega
            have h := List.drop_eq_getElem_cons hlt'
            simpa [List.getElem_take] using h
          have h3 : sig.take a.val =
              (sig.take a.val).take r.val ++ (sig.take a.val).drop r.val :=
            (List.take_append_drop r.val _).symm
          conv_lhs => rw [h3, List.take_take, Nat.min_eq_left (Nat.le_of_lt hra), hdrop]
        conv_rhs =>
          rw [htake, List.map_append, List.map_cons, List.foldl_append, List.foldl_cons,
            foldl_add_init]
        have hsig_eq : sig[r] = sig[r.val] := rfl
        rw [hsig_eq]
        omega
      rcases Nat.lt_trichotomy r₁.val r₂.val with hlt12 | heq12 | hgt12
      · have hm := hmono r₁ r₂ hlt12; have := t.isLt; omega
      · exact Fin.ext heq12
      · have hm := hmono r₂ r₁ hgt12; omega
    have hfind_eq : ∀ (sig : List Nat) (r : Fin sig.length) (t : Fin (L ^ sig[r])),
        ((List.finRange sig.length).find? fun r' =>
          decide (witVarOffset sig L r' ≤ witVarOffset sig L r + t.val ∧
            witVarOffset sig L r + t.val < witVarOffset sig L r' + L ^ sig[r'])) = some r := by
      intro sig r t
      cases hf : (List.finRange sig.length).find? fun r' =>
          decide (witVarOffset sig L r' ≤ witVarOffset sig L r + t.val ∧
            witVarOffset sig L r + t.val < witVarOffset sig L r' + L ^ sig[r']) with
      | none =>
        have hnone := List.find?_eq_none.mp hf r (List.mem_finRange r)
        have ht := t.isLt
        simp only [decide_eq_true_eq, not_and, not_lt] at hnone
        have := hnone (Nat.le_add_right _ _)
        omega
      | some r' =>
        have hp_dec := List.find?_some hf
        simp only [decide_eq_true_eq] at hp_dec
        have heq := hdisj_off sig r r' t hp_dec.1 hp_dec.2
        rw [heq]
    obtain ⟨i, hrow_false⟩ := (heval_or a).mp (htaut a)
    have ha_seed : ∀ j : Fin N, a (seedVar D.negDef.sig D.posDef.sig M N L j) = seed j := by
      intro j; simp [a, seedVar, j.isLt]
    have ha_wit_gen : ∀ (sig : List Nat)
        (hsig : witVarCount sig L ≤ rowWitWidth D.negDef.sig D.posDef.sig L)
        (r : Fin sig.length) (xs : Fin sig[r] → Fin L),
        a (@rowWitVar D.negDef.sig D.posDef.sig M N L i sig hsig r xs) =
          rowVal i (witVarOffset sig L r + (encodeTuple L xs).val) := by
      intro sig hsig r xs
      let off := witVarOffset sig L r + (encodeTuple L xs).val
      have hoff_lt : off < W := Nat.lt_of_lt_of_le (witVarOffset_add_lt sig L r (encodeTuple L xs)) hsig
      have hWpos : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le _) hoff_lt
      have hidx : (@rowWitVar D.negDef.sig D.posDef.sig M N L i sig hsig r xs).val - N =
          i.val * W + off := by dsimp only [rowWitVar, W, off]; omega
      have hgeN : ¬ (@rowWitVar D.negDef.sig D.posDef.sig M N L i sig hsig r xs).val < N := by
        dsimp only [rowWitVar]; omega
      have hdiv : (i.val * W + off) / W = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hWpos, Nat.div_eq_of_lt hoff_lt, Nat.add_zero]
      have hmod : (i.val * W + off) % W = off := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff_lt]
      dsimp only [a]; simp only [hgeN, hidx, hWpos, hdiv, hmod, i.isLt, ↓reduceDIte]
      rfl
    dsimp only [pwNWRow] at hrow_false
    cases hbi : b i with
    | true =>
      simp only [hbi, ↓reduceIte] at hrow_false
      rw [pwRelTranslate_eval] at hrow_false
      have ha_wit : ∀ (r : Fin D.posDef.sig.length) (xs : Fin D.posDef.sig[r] → Fin L),
          a (@rowWitVar D.negDef.sig D.posDef.sig M N L i D.posDef.sig (Nat.le_max_right _ _) r xs) =
            Classical.choose (hwit1 i hbi) r xs := by
        intro r xs
        rw [ha_wit_gen D.posDef.sig (Nat.le_max_right _ _) r xs]; dsimp only [rowVal]; simp only [hbi, ↓reduceDIte]
        rw [hfind_eq D.posDef.sig r (encodeTuple L xs)]; dsimp only
        have hsub : witVarOffset D.posDef.sig L r + (encodeTuple L xs).val -
            witVarOffset D.posDef.sig L r = (encodeTuple L xs).val := by omega
        have hlt_sub : witVarOffset D.posDef.sig L r + (encodeTuple L xs).val -
            witVarOffset D.posDef.sig L r < L ^ D.posDef.sig[r] := by rw [hsub]; exact (encodeTuple L xs).isLt
        simp only [hlt_sub, ↓reduceDIte]
        rw [show (⟨_, hlt_sub⟩ : Fin (L ^ D.posDef.sig[r])) = encodeTuple L xs from Fin.ext hsub,
          decodeTuple_encodeTuple]
      have hstr : RelStructure.mk (fun u => a (seedVar D.negDef.sig D.posDef.sig M N L (A.row i u)))
          (fun r xs => a (@rowWitVar D.negDef.sig D.posDef.sig M N L i D.posDef.sig
            (Nat.le_max_right _ _) r xs)) =
          RelStructure.mk (A.restrict seed i) (Classical.choose (hwit1 i hbi)) := by
        congr 1
        · funext u; exact ha_seed (A.row i u)
        · funext r xs; exact ha_wit r xs
      rw [hstr] at hrow_false
      have htrue := (RelStructure.satBool_eq_true_iff _ _ _).mpr (Classical.choose_spec (hwit1 i hbi))
      rw [htrue] at hrow_false; cases hrow_false
    | false =>
      simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hrow_false
      rw [pwRelTranslate_eval] at hrow_false
      have ha_wit : ∀ (r : Fin D.negDef.sig.length) (xs : Fin D.negDef.sig[r] → Fin L),
          a (@rowWitVar D.negDef.sig D.posDef.sig M N L i D.negDef.sig (Nat.le_max_left _ _) r xs) =
            Classical.choose (hwit0 i hbi) r xs := by
        intro r xs
        rw [ha_wit_gen D.negDef.sig (Nat.le_max_left _ _) r xs]; dsimp only [rowVal]; split_ifs with hbi'
        · exact absurd hbi' (by rw [hbi]; decide)
        · rw [hfind_eq D.negDef.sig r (encodeTuple L xs)]; dsimp only
          have hsub : witVarOffset D.negDef.sig L r + (encodeTuple L xs).val -
              witVarOffset D.negDef.sig L r = (encodeTuple L xs).val := by omega
          have hlt_sub : witVarOffset D.negDef.sig L r + (encodeTuple L xs).val -
              witVarOffset D.negDef.sig L r < L ^ D.negDef.sig[r] := by rw [hsub]; exact (encodeTuple L xs).isLt
          simp only [hlt_sub, ↓reduceDIte]
          rw [show (⟨_, hlt_sub⟩ : Fin (L ^ D.negDef.sig[r])) = encodeTuple L xs from Fin.ext hsub,
            decodeTuple_encodeTuple]
      have hstr : RelStructure.mk (fun u => a (seedVar D.negDef.sig D.posDef.sig M N L (A.row i u)))
          (fun r xs => a (@rowWitVar D.negDef.sig D.posDef.sig M N L i D.negDef.sig
            (Nat.le_max_left _ _) r xs)) =
          RelStructure.mk (A.restrict seed i) (Classical.choose (hwit0 i hbi)) := by
        congr 1
        · funext u; exact ha_seed (A.row i u)
        · funext r xs; exact ha_wit r xs
      rw [hstr] at hrow_false
      have htrue := (RelStructure.satBool_eq_true_iff _ _ _).mpr (Classical.choose_spec (hwit0 i hbi))
      rw [htrue] at hrow_false; cases hrow_false
  · intro hnot a
    rw [heval_or a]
    by_contra hnone
    have hall : ∀ i : Fin M, (pwNWRow A b D.negDef.body D.posDef.body i).eval a = true := by
      intro i
      cases h : (pwNWRow A b D.negDef.body D.posDef.body i).eval a
      · exact False.elim (hnone ⟨i, h⟩)
      · rfl
    apply hnot
    refine ⟨fun j => a (seedVar D.negDef.sig D.posDef.sig M N L j), funext fun i => ?_⟩
    have hi := hall i
    dsimp only [pwNWRow] at hi
    cases hbi : b i with
    | true =>
      simp only [hbi, ↓reduceIte] at hi
      rw [pwRelTranslate_eval] at hi
      have hsat := (RelStructure.satBool_eq_true_iff _ _ _).mp hi
      exact (D.posDef.spec L _).mpr ⟨_, hsat⟩
    | false =>
      simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hi
      rw [pwRelTranslate_eval] at hi
      have hsat := (RelStructure.satBool_eq_true_iff _ _ _).mp hi
      have hneg := (D.negDef.spec L _).mpr ⟨_, hsat⟩
      dsimp only [nwGenRel, SparseMatrix.restrict]
      exact (Bool.not_eq_true' _).mp hneg

/-! ## Section 2: Depth-2 `AC⁰` Complexity, Central Hamming-Window Sensitivity (Lemma 7), & Parity/Majority LBs -/

open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_nodup wordsOfLen_length mem_wordsOfLen_iff
  wordAssignment)
open PNP.AC0ParityLowerBound (Literal Term DNF sumChoose monomialsUpTo
  monomialsUpTo_length mem_monomialsUpTo_iff choose_symm choose_le_middle parityWord
  parity_dnf_requires_exp_terms parity_cnf_requires_exp_clauses)

/-- Disjunctive clause for depth-2 `AC⁰` CNF lower bounds (`PNP.AC0ParityLowerBound.Clause`). -/
abbrev AC0Clause (n : Nat) := PNP.AC0ParityLowerBound.Clause n

/-- Conjunctive normal form for depth-2 `AC⁰` lower bounds (`PNP.AC0ParityLowerBound.CNF`). -/
abbrev AC0CNF (n : Nat) := PNP.AC0ParityLowerBound.CNF n

/-- Total symbol size (sum of literal lengths) of a DNF formula `F : DNF n`. -/
def dnfSymbolSize {n : Nat} (F : DNF n) : Nat :=
  (F.map List.length).foldl (· + ·) 0

/-- Total symbol size (sum of literal lengths) of a CNF formula `F : AC0CNF n`. -/
def cnfSymbolSize {n : Nat} (F : AC0CNF n) : Nat :=
  (F.map List.length).foldl (· + ·) 0

/-- Depth-2 `AC⁰` complexity lower bound `S_{AC⁰₂}(f) ≥ B`: every DNF or CNF computing `f` has
at least `B` literal occurrences (and at least `B` terms/clauses when using unit-term size
`max F.length (dnfSymbolSize F)`). -/
def AC0Depth2LowerBound {n : Nat} (f : (Fin n → Bool) → Bool) (B : Nat) : Prop :=
  (∀ F : DNF n, (∀ x, F.eval x = f x) → B ≤ max F.length (dnfSymbolSize F)) ∧
  (∀ F : AC0CNF n, (∀ x, F.eval x = f x) → B ≤ max F.length (cnfSymbolSize F))

/-- Full minterm matching a Boolean word `w : List Bool` of length `n` on all `n` coordinates. -/
def fullTerm (n : Nat) (w : List Bool) : Term n :=
  (List.finRange n).map fun i => ⟨i, w.getD i.val false⟩

/-- Full clause falsified only by the Boolean word `w : List Bool` of length `n`. -/
def fullClause (n : Nat) (w : List Bool) : AC0Clause n :=
  (List.finRange n).map fun i => ⟨i, !(w.getD i.val false)⟩

/-- `fullTerm n w` has length `n`. -/
@[simp] theorem fullTerm_length (n : Nat) (w : List Bool) : (fullTerm n w).length = n := by
  simp [fullTerm]

/-- `fullClause n w` has length `n`. -/
@[simp] theorem fullClause_length (n : Nat) (w : List Bool) : (fullClause n w).length = n := by
  simp [fullClause]

/-- `fullTerm n w` evaluates to `true` on `x` iff `x` agrees with `w` on all coordinates. -/
theorem fullTerm_eval_eq_true_iff {n : Nat} (w : List Bool) (hw : w.length = n)
    (x : Fin n → Bool) :
    (fullTerm n w).eval x = true ↔ ∀ i : Fin n, x i = w[i.val]'(by omega) := by
  dsimp only [Term.eval, fullTerm]
  rw [List.all_map, List.all_eq_true]
  constructor
  · intro h i
    have hi := h i (List.mem_finRange i)
    dsimp only [Function.comp_apply, Literal.eval] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hi
    cases hwi : w[i.val]'(by omega) <;> simp [hwi] at hi ⊢ <;> exact hi
  · intro h i _
    dsimp only [Function.comp_apply, Literal.eval]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, h i]
    cases w[i.val]'(by omega) <;> rfl

/-- `fullClause n w` evaluates to `false` on `x` iff `x` agrees with `w` on all coordinates. -/
theorem fullClause_eval_eq_false_iff {n : Nat} (w : List Bool) (hw : w.length = n)
    (x : Fin n → Bool) :
    (fullClause n w).eval x = false ↔ ∀ i : Fin n, x i = w[i.val]'(by omega) := by
  dsimp only [PNP.AC0ParityLowerBound.Clause.eval, fullClause]
  rw [List.any_map]
  constructor
  · intro h i
    have hi : Literal.eval x ⟨i, !(w.getD i.val false)⟩ = false := by
      cases hval : Literal.eval x ⟨i, !(w.getD i.val false)⟩ with
      | false => rfl
      | true =>
        have hany : (List.finRange n).any
            (Literal.eval x ∘ fun j : Fin n => ⟨j, !(w.getD j.val false)⟩) = true :=
          List.any_eq_true.mpr ⟨i, List.mem_finRange i, hval⟩
        rw [hany] at h; cases h
    dsimp only [Literal.eval] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hi
    cases hwi : w[i.val]'(by omega) <;> simp [hwi] at hi ⊢ <;> exact hi
  · intro h
    cases hany : (List.finRange n).any
        (Literal.eval x ∘ fun j : Fin n => ⟨j, !(w.getD j.val false)⟩) with
    | false => rfl
    | true =>
      obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hany
      dsimp only [Function.comp_apply, Literal.eval] at hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        h i] at hi
      cases w[i.val]'(by omega) <;> simp at hi

/-- Convert a Boolean vector `x : Fin n → Bool` to its length-`n` `List Bool`. -/
def vecToWord {n : Nat} (x : Fin n → Bool) : List Bool :=
  List.ofFn x

/-- `vecToWord x` has length `n`. -/
@[simp] theorem vecToWord_length {n : Nat} (x : Fin n → Bool) : (vecToWord x).length = n := by
  simp [vecToWord]

/-- The `count true` of `vecToWord x` equals `hammingWeight x`. -/
theorem vecToWord_count_true {n : Nat} (x : Fin n → Bool) :
    (vecToWord x).count true = hammingWeight x := by
  dsimp only [vecToWord, hammingWeight]
  have haux : ∀ (l : List (Fin n)), (l.map x).count true = (l.filter fun i => x i).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, List.filter_cons]
      cases hxa : x a
      · simp only [Bool.false_eq_true, ↓reduceIte, List.count_cons_of_ne Bool.false_ne_true, ih]
      · simp only [↓reduceIte, List.count_cons_self, List.length_cons, ih]
  have hof : List.ofFn x = (List.finRange n).map x :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp
  rw [hof]
  exact haux (List.finRange n)

private theorem foldl_const_mul (k : Nat) :
    ∀ (l : List Nat) (init : Nat), (∀ a ∈ l, a = k) →
      l.foldl (· + ·) init = init + l.length * k
  | [], init, _ => by simp
  | a :: as, init, hall => by
    have ha : a = k := hall a List.mem_cons_self
    have ih := foldl_const_mul k as (init + a) (fun b hb => hall b (List.mem_cons_of_mem a hb))
    rw [List.foldl_cons, ih, List.length_cons, ha, Nat.succ_mul]
    omega

/-- **Khaniki (CCC '22, Lemma 7, Inequality (1) — DNF Ceiling):**
If `g : (Fin n → Bool) → Bool` vanishes on every input with Hamming weight in `(r, n - r)` (i.e.,
`r < #₁(x)` and `#₁(x) + r < n` implies `g x = false`), then there exists a DNF `F` computing `g`
with `F.length ≤ 2 * sumChoose n r` and `dnfSymbolSize F ≤ 2 * n * sumChoose n r`. -/
theorem exists_dnf_of_central_window_false {n r : Nat} (g : (Fin n → Bool) → Bool)
    (hzero : ∀ x : Fin n → Bool, r < hammingWeight x → hammingWeight x + r < n → g x = false) :
    ∃ F : DNF n, (∀ x, F.eval x = g x) ∧
      F.length ≤ 2 * sumChoose n r ∧ dnfSymbolSize F ≤ 2 * n * sumChoose n r := by
  let lowWs := monomialsUpTo n r
  let highWs := lowWs.map (List.map not)
  let pool := (lowWs ++ highWs).filter fun w => g (fun i => w.getD i.val false)
  let F : DNF n := pool.map (fullTerm n)
  have hpool_len : pool.length ≤ 2 * sumChoose n r := by
    have h1 : pool.length ≤ (lowWs ++ highWs).length := List.length_filter_le _ _
    have h2 : (lowWs ++ highWs).length = 2 * sumChoose n r := by
      rw [List.length_append, List.length_map]
      have hl : lowWs.length = sumChoose n r := monomialsUpTo_length n r
      omega
    omega
  have hF_len : F.length ≤ 2 * sumChoose n r := by
    dsimp only [F]; rw [List.length_map]; exact hpool_len
  have hF_sz : dnfSymbolSize F ≤ 2 * n * sumChoose n r := by
    dsimp only [dnfSymbolSize, F]
    rw [List.map_map]
    have hconst : ∀ a ∈ pool.map (List.length ∘ fullTerm n), a = n := by
      intro a ha
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
      exact fullTerm_length n w
    rw [foldl_const_mul n _ 0 hconst, Nat.zero_add, List.length_map]
    calc pool.length * n ≤ (2 * sumChoose n r) * n := Nat.mul_le_mul_right n hpool_len
      _ = 2 * n * sumChoose n r := by rw [Nat.mul_right_comm]
  have hlen_pool : ∀ w ∈ pool, w.length = n := by
    intro w hw
    have hmem := (List.mem_filter.mp hw).1
    rcases List.mem_append.mp hmem with h1 | h2
    · exact ((mem_monomialsUpTo_iff n r w).mp h1).1
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
      rw [List.length_map]; exact ((mem_monomialsUpTo_iff n r u).mp hu).1
  refine ⟨F, fun x => ?_, hF_len, hF_sz⟩
  cases hgx : g x with
  | true =>
    have hw_in : vecToWord x ∈ lowWs ++ highWs := by
      have hwt_bound : hammingWeight x ≤ r ∨ n ≤ hammingWeight x + r := by
        by_contra hnot
        have h1 : r < hammingWeight x := by omega
        have h2 : hammingWeight x + r < n := by omega
        have hfalse := hzero x h1 h2
        rw [hgx] at hfalse; cases hfalse
      rcases hwt_bound with hlow | hhigh
      · apply List.mem_append_left
        rw [mem_monomialsUpTo_iff]
        exact ⟨vecToWord_length x, by rw [vecToWord_count_true]; exact hlow⟩
      · apply List.mem_append_right
        refine List.mem_map.mpr ⟨(vecToWord x).map not, ?_, ?_⟩
        · rw [mem_monomialsUpTo_iff]
          have hcnt : ∀ l : List Bool, (l.map not).count true + l.count true = l.length := by
            intro l; induction l with
            | nil => rfl
            | cons b bs ih => cases b <;> simp <;> omega
          have h1 := hcnt (vecToWord x)
          rw [vecToWord_length, vecToWord_count_true] at h1
          exact ⟨by rw [List.length_map, vecToWord_length], by omega⟩
        · have hnn : ∀ l : List Bool, (l.map not).map not = l := by
            intro l; induction l with
            | nil => rfl
            | cons b bs ih => cases b <;> simp [ih]
          exact hnn (vecToWord x)
    have hgx_w : g (fun i => (vecToWord x).getD i.val false) = true := by
      have heq : (fun i : Fin n => (vecToWord x).getD i.val false) = x := by
        funext i
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [vecToWord_length]; exact i.isLt),
          Option.getD_some]
        simp [vecToWord]
      rwa [heq]
    have hmem_pool : vecToWord x ∈ pool := List.mem_filter.mpr ⟨hw_in, hgx_w⟩
    dsimp only [DNF.eval, F]
    rw [List.any_map, List.any_eq_true]
    refine ⟨vecToWord x, hmem_pool, ?_⟩
    exact (fullTerm_eval_eq_true_iff (vecToWord x) (vecToWord_length x) x).mpr fun i => by
      simp [vecToWord]
  | false =>
    dsimp only [DNF.eval, F]
    rw [List.any_map]
    cases hany : pool.any (Term.eval x ∘ fullTerm n) with
    | false => rfl
    | true =>
      obtain ⟨w, hw_pool, hw_eval⟩ := List.any_eq_true.mp hany
      dsimp only [Function.comp_apply] at hw_eval
      have hw_len := hlen_pool w hw_pool
      have hag := (fullTerm_eval_eq_true_iff w hw_len x).mp hw_eval
      have hgx' : g (fun i => w.getD i.val false) = true := (List.mem_filter.mp hw_pool).2
      have hfun : (fun i : Fin n => w.getD i.val false) = x := by
        funext i
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some, ← hag i]
      rw [hfun, hgx] at hgx'; cases hgx'

/-- **Dual CNF Ceiling for Khaniki Lemma 7:**
If `g : (Fin n → Bool) → Bool` equals `true` on every input with Hamming weight in `(r, n - r)`,
then there exists a CNF `F` computing `g` with `F.length ≤ 2 * sumChoose n r` and
`cnfSymbolSize F ≤ 2 * n * sumChoose n r`. -/
theorem exists_cnf_of_central_window_true {n r : Nat} (g : (Fin n → Bool) → Bool)
    (hone : ∀ x : Fin n → Bool, r < hammingWeight x → hammingWeight x + r < n → g x = true) :
    ∃ F : AC0CNF n, (∀ x, F.eval x = g x) ∧
      F.length ≤ 2 * sumChoose n r ∧ cnfSymbolSize F ≤ 2 * n * sumChoose n r := by
  obtain ⟨D, hDeval, hDlen, hDsz⟩ := exists_dnf_of_central_window_false (n := n) (r := r)
    (fun x => !g x) (fun x h1 h2 => by rw [hone x h1 h2]; rfl)
  let negLit : Literal n → Literal n := fun l => ⟨l.var, !l.pos⟩
  let F : AC0CNF n := D.map (List.map negLit)
  have hcl_eval : ∀ (t : Term n) (x : Fin n → Bool),
      PNP.AC0ParityLowerBound.Clause.eval x (t.map negLit) = !(t.eval x) := by
    intro t x; induction t with
    | nil => rfl
    | cons l ls ih =>
      dsimp only [PNP.AC0ParityLowerBound.Clause.eval, Term.eval] at ih ⊢
      simp only [List.map_cons, List.any_cons, List.all_cons, Bool.not_and, ih]
      have hnl : (negLit l).eval x = !(l.eval x) := by
        dsimp only [negLit, Literal.eval]; cases l.pos <;> cases x l.var <;> rfl
      rw [hnl]
  have hF_eval : ∀ (D' : DNF n) (x : Fin n → Bool),
      PNP.AC0ParityLowerBound.CNF.eval x (D'.map (List.map negLit)) = !(D'.eval x) := by
    intro D' x; induction D' with
    | nil => rfl
    | cons t ts ih =>
      dsimp only [PNP.AC0ParityLowerBound.CNF.eval, DNF.eval] at ih ⊢
      simp only [List.map_cons, List.all_cons, List.any_cons, Bool.not_or, hcl_eval, ih]
  have hF_sz : cnfSymbolSize F = dnfSymbolSize D := by
    dsimp only [cnfSymbolSize, dnfSymbolSize, F]
    rw [List.map_map]; congr 1
    exact List.map_congr_left fun t _ => by simp
  refine ⟨F, fun x => by dsimp only [F]; rw [hF_eval D x, hDeval, Bool.not_not], ?_, by rw [hF_sz]; exact hDsz⟩
  dsimp only [F]; rw [List.length_map]; exact hDlen

/-- Elementary binomial upper bound: `Nat.choose n k ≤ n ^ k`. -/
theorem choose_le_pow (n : Nat) : ∀ k : Nat, Nat.choose n k ≤ n ^ k
  | 0 => by simp
  | k + 1 => by
    have h1 := PNP.AC0ParityLowerBound.choose_mul_succ n k
    have ih := choose_le_pow n k
    have hmul : (k + 1) * Nat.choose n (k + 1) ≤ (k + 1) * n ^ (k + 1) := by
      rw [h1, Nat.pow_succ, Nat.mul_comm (n ^ k) n]
      calc (n - k) * Nat.choose n k ≤ n * n ^ k :=
            Nat.mul_le_mul (Nat.sub_le n k) ih
        _ ≤ (k + 1) * (n * n ^ k) := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)

/-- Elementary prefix-binomial upper bound: `sumChoose n r ≤ (r + 1) * (n + 1) ^ r`. -/
theorem sumChoose_le_mul_pow (n : Nat) : ∀ r : Nat, sumChoose n r ≤ (r + 1) * (n + 1) ^ r
  | 0 => by simp [sumChoose]
  | r + 1 => by
    have hsucc : sumChoose n (r + 1) = sumChoose n r + Nat.choose n (r + 1) := by
      dsimp only [sumChoose]
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hsucc]
    have ih := sumChoose_le_mul_pow n r
    have hc : Nat.choose n (r + 1) ≤ (n + 1) ^ (r + 1) :=
      Nat.le_trans (choose_le_pow n (r + 1)) (Nat.pow_le_pow_left (Nat.le_succ n) _)
    have hpow : (n + 1) ^ r ≤ (n + 1) ^ (r + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ r)
    have h1 : (r + 1) * (n + 1) ^ r ≤ (r + 1) * (n + 1) ^ (r + 1) :=
      Nat.mul_le_mul_left (r + 1) hpow
    rw [Nat.succ_mul]
    omega

/-- Discrete intermediate value theorem on `Nat`: if `p a ≠ p b` with `a ≤ b`, there is an
adjacent toggle `u` with `a ≤ u`, `u + 1 ≤ b`, and `p u ≠ p (u + 1)`. -/
theorem exists_adj_toggle (p : Nat → Bool) :
    ∀ (d a : Nat), p a ≠ p (a + d) → ∃ u, a ≤ u ∧ u + 1 ≤ a + d ∧ p u ≠ p (u + 1)
  | 0, _, hne => absurd rfl hne
  | d + 1, a, hne => by
    by_cases h1 : p a = p (a + 1)
    · have hne' : p (a + 1) ≠ p (a + 1 + d) := by
        rw [← h1]; simpa only [Nat.add_assoc, Nat.add_comm 1 d] using hne
      obtain ⟨u, hlo, hhi, htog⟩ := exists_adj_toggle p d (a + 1) hne'
      exact ⟨u, by omega, by omega, htog⟩
    · exact ⟨a, Nat.le_refl a, by omega, h1⟩

/-- Every positive `k` satisfies `k < 2 ^ (Nat.log2 k + 1)`. -/
theorem lt_two_pow_log2_succ (k : Nat) : k < 2 ^ (Nat.log2 k + 1) :=
  Nat.lt_log2_self

/-- Exponential dominates polynomial times log: for any `e ≥ 1` and constant `C`, there exists `m₀`
such that for all `m ≥ m₀`, letting `r := natRoot (2 * e) m`,
`C * (2 * (m + 1) * (r + 1) * (m + 1) ^ r) < 2 ^ (natRoot e m)`. -/
theorem exp_natRoot_dominates_central_dnf (e C : Nat) (he : 1 ≤ e) :
    ∃ m₀ : Nat, ∀ m : Nat, m₀ ≤ m →
      let r := natRoot (2 * e) m
      2 * r + 2 ≤ m ∧
      C * (2 * (m + 1) * (r + 1) * (m + 1) ^ r) < 2 ^ (natRoot e m) := by
  let B := max 8 (C + 8 * e + 16)
  let s₀ := 2 ^ B
  let m₀ := s₀ ^ (2 * e)
  refine ⟨m₀, fun m hm => ?_⟩
  let r := natRoot (2 * e) m
  have h2e : 1 ≤ 2 * e := by omega
  have hr_ge : s₀ ≤ r := natRoot_ge_of_pow_le h2e hm
  have hs0_ge : 2 ^ 8 ≤ s₀ := Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
  have hr_pos : 256 ≤ r := Nat.le_trans hs0_ge hr_ge
  have hr2_le : r ^ 2 ≤ natRoot e m := by
    apply natRoot_ge_of_pow_le he
    have hpow := natRoot_pow_le (2 * e) m h2e
    rwa [← Nat.pow_mul]
  have hm_lt : m < (r + 1) ^ (2 * e) := lt_succ_natRoot_pow (2 * e) m h2e
  have h2r_le : 2 * r + 2 ≤ m := by
    have hsq : (r) ^ 2 ≤ m := by
      calc r ^ 2 ≤ r ^ (2 * e) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ m := natRoot_pow_le (2 * e) m h2e
    have h4r : 4 * r ≤ r ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul_right r (by omega)
    omega
  refine ⟨h2r_le, ?_⟩
  -- Bound `C * (2 * (m + 1) * (r + 1) * (m + 1)^r)` by `2 ^ (r^2)`.
  have hlog : ∀ k : Nat, k < 2 ^ k := by
    intro k; induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have hC_lt : C + 1 ≤ 2 ^ B := by
    have : B < 2 ^ B := hlog B
    have : C + 1 ≤ B := by dsimp only [B]; omega
    omega
  have hm1_le : m + 1 ≤ (r + 1) ^ (2 * e) := hm_lt
  have hr_lt_pow : r + 1 ≤ 2 ^ (Nat.log2 (r + 1) + 1) :=
    Nat.le_of_lt (lt_two_pow_log2_succ (r + 1))
  let L := Nat.log2 (r + 1) + 1
  have h4L_le : 8 * e * L + B + 4 ≤ r := by
    -- Show `L ≤ Nat.log2 r + 2` and `8 * e * (Nat.log2 r + 2) + B + 4 ≤ r`.
    have hpow_log_le : ∀ a b : Nat, 1 ≤ a → 2 ^ b ≤ a → b ≤ Nat.log2 a := by
      intro a b ha hle
      by_contra hgt
      have h1 : Nat.log2 a + 1 ≤ b := by omega
      have h2 : a < 2 ^ (Nat.log2 a + 1) := Nat.lt_log2_self
      have h3 : 2 ^ (Nat.log2 a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h1
      omega
    have hB_le_log : B ≤ Nat.log2 r := hpow_log_le r B (by omega) hr_ge
    -- For all `k ≥ B ≥ 8`, `8 * e * (k + 2) + B + 4 ≤ 2 ^ k`!
    have hdom : ∀ k : Nat, B ≤ k → 8 * e * (k + 2) + B + 4 ≤ 2 ^ k := by
      intro k hk
      induction k with
      | zero =>
        have : 8 ≤ B := Nat.le_max_left _ _
        omega
      | succ k ih =>
        by_cases hkb : B ≤ k
        · have ih' := ih hkb
          have h2k_ge : 8 * e ≤ 2 ^ k := by
            have h1 : 8 * e ≤ B := by dsimp only [B]; omega
            have h2 : B < 2 ^ B := hlog B
            have h3 : 2 ^ B ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hkb
            omega
          have hlin : 8 * e * (k + 1 + 2) = 8 * e * (k + 2) + 8 * e := by
            have : k + 1 + 2 = (k + 2) + 1 := by omega
            rw [this, Nat.mul_add, Nat.mul_one]
          rw [Nat.pow_succ, hlin]; omega
        · have hkB : k + 1 = B := by omega
          rw [hkB]
          -- At `k + 1 = B`: `8 * e * (B + 2) + B + 4 ≤ B * (B + 2) + B + 4 ≤ 2 ^ B` for `B ≥ 8`!
          have h8e : 8 * e ≤ B := by dsimp only [B]; omega
          have hB8 : 8 ≤ B := Nat.le_max_left _ _
          have hquad : ∀ t : Nat, 8 ≤ t → t * (t + 2) + t + 4 ≤ 2 ^ t := by
            intro t ht
            induction t with
            | zero => omega
            | succ t iht =>
              by_cases ht8 : t < 8
              · have : t = 7 := by omega
                subst this; decide
              · have iht' := iht (by omega)
                have hlin : 2 * t + 4 ≤ t * (t + 2) := by
                  have : 4 * (t + 2) ≤ t * (t + 2) := Nat.mul_le_mul_right (t + 2) (by omega)
                  omega
                rw [Nat.pow_succ]
                have hexp : (t + 1) * (t + 1 + 2) = t * (t + 2) + 2 * t + 3 := by
                  have h1 : t + 1 + 2 = (t + 2) + 1 := by omega
                  rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
                omega
          have h1 : 8 * e * (B + 2) ≤ B * (B + 2) := Nat.mul_le_mul_right (B + 2) h8e
          have h2 := hquad B hB8
          omega
    have hLr : L ≤ Nat.log2 r + 2 := by
      have hlt : r + 1 < 2 ^ (Nat.log2 r + 2) := by
        have h1 := lt_two_pow_log2_succ r
        rw [Nat.pow_succ]
        omega
      have hlog_le : Nat.log2 (r + 1) ≤ Nat.log2 r + 1 := by
        by_contra hgt
        have h1 : Nat.log2 r + 2 ≤ Nat.log2 (r + 1) := by omega
        have h2 : 2 ^ (Nat.log2 r + 2) ≤ 2 ^ Nat.log2 (r + 1) :=
          Nat.pow_le_pow_right (by decide) h1
        have h3 : 2 ^ Nat.log2 (r + 1) ≤ r + 1 := Nat.log2_self_le (by omega)
        omega
      dsimp only [L]; omega
    have hd := hdom (Nat.log2 r) hB_le_log
    have h2r : 2 ^ Nat.log2 r ≤ r := Nat.log2_self_le (by omega)
    have hmul : 8 * e * L ≤ 8 * e * (Nat.log2 r + 2) := Nat.mul_le_mul_left (8 * e) hLr
    omega
  have hm1_pow2 : m + 1 ≤ 2 ^ (2 * e * L) := by
    calc m + 1 ≤ (r + 1) ^ (2 * e) := hm1_le
      _ ≤ (2 ^ L) ^ (2 * e) := Nat.pow_le_pow_left hr_lt_pow _
      _ = 2 ^ (2 * e * L) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hprod_le : C * (2 * (m + 1) * (r + 1) * (m + 1) ^ r) <
      2 ^ (B + 1 + 2 * e * L + L + r * (2 * e * L)) := by
    have h1 : 2 * (m + 1) * (r + 1) * (m + 1) ^ r ≤
        2 ^ 1 * 2 ^ (2 * e * L) * 2 ^ L * (2 ^ (2 * e * L)) ^ r := by
      have ha : 2 * (m + 1) ≤ 2 ^ 1 * 2 ^ (2 * e * L) := by
        simpa using Nat.mul_le_mul_left 2 hm1_pow2
      have hb : 2 * (m + 1) * (r + 1) ≤ 2 ^ 1 * 2 ^ (2 * e * L) * 2 ^ L :=
        Nat.mul_le_mul ha hr_lt_pow
      exact Nat.mul_le_mul hb (Nat.pow_le_pow_left hm1_pow2 r)
    have h2 : 2 ^ 1 * 2 ^ (2 * e * L) * 2 ^ L * (2 ^ (2 * e * L)) ^ r =
        2 ^ (1 + 2 * e * L + L + r * (2 * e * L)) := by
      rw [← Nat.pow_mul, Nat.mul_comm (2 * e * L) r, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    have hpos : 0 < 2 ^ (1 + 2 * e * L + L + r * (2 * e * L)) := Nat.pow_pos (by decide)
    have hCstrict : C < 2 ^ B := by omega
    have hlt := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left C (h2 ▸ h1))
      (Nat.mul_lt_mul_of_pos_right hCstrict hpos)
    have hexp_eq : B + (1 + 2 * e * L + L + r * (2 * e * L)) =
        B + 1 + 2 * e * L + L + r * (2 * e * L) := by omega
    rw [← Nat.pow_add, hexp_eq] at hlt
    exact hlt
  have hexp_le : B + 1 + 2 * e * L + L + r * (2 * e * L) ≤ r ^ 2 := by
    have hL1 : L ≤ 2 * e * L := Nat.le_mul_of_pos_left L (by omega)
    have h8e_eq : 8 * e * L = 4 * (2 * e * L) := by
      rw [← Nat.mul_assoc]; congr 1; omega
    have h4 : B + 1 + 2 * e * L + L ≤ r := by omega
    have h5 : r * (2 * e * L) + r = r * (2 * e * L + 1) := (Nat.mul_succ r (2 * e * L)).symm
    have h6 : 2 * e * L + 1 ≤ r := by omega
    have h7 : r * (2 * e * L + 1) ≤ r * r := Nat.mul_le_mul_left r h6
    rw [Nat.pow_two]
    omega
  exact Nat.lt_of_lt_of_le hprod_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_trans hexp_le hr2_le))

/-- **Khaniki (CCC '22, Lemma 7 — Central Hamming-Window Sensitivity Toggle):**
Let `f` be a symmetric Boolean function family with exponential depth-2 `AC⁰` lower bound
`2 ^ ⌊n ^ (1 / e)⌋ ≤ C * S_{AC⁰₂}(f_n)` for all `n ≥ m₀` (`e ≥ 1`). Then there exists `m₁` such
that for every `n ≥ m₁`, setting `r := natRoot (2 * e) n` (`⌊n ^ (1 / (2e))⌋`), there exists a
Hamming weight `u` with `r ≤ u`, `u + 1 + r ≤ n`, and
`f n (onesPrefix n u) ≠ f n (onesPrefix n (u + 1))`. -/
theorem khaniki_lemma7_central_window_toggle
    {f : ∀ n : Nat, (Fin n → Bool) → Bool} (hsym : SymmetricBoolFn f)
    (e C m₀ : Nat) (he : 1 ≤ e) (hC : 1 ≤ C)
    (hlb : ∀ n, m₀ ≤ n → AC0Depth2LowerBound (f n) ((2 ^ (natRoot e n) + C - 1) / C)) :
    ∃ m₁ : Nat, ∀ n : Nat, m₁ ≤ n →
      let r := natRoot (2 * e) n
      ∃ u : Nat, r ≤ u ∧ u + 1 + r ≤ n ∧
        f n (onesPrefix n u) ≠ f n (onesPrefix n (u + 1)) := by
  obtain ⟨m_dom, hdom⟩ := exp_natRoot_dominates_central_dnf e C he
  refine ⟨max m₀ m_dom, fun n hn => ?_⟩
  let r := natRoot (2 * e) n
  have hge0 : m₀ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hged : m_dom ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  obtain ⟨h2r, hlt_exp⟩ := hdom n hged
  have hAC := hlb n hge0
  have hceil_bound : 2 * (n + 1) * sumChoose n r < (2 ^ (natRoot e n) + C - 1) / C := by
    have hs := sumChoose_le_mul_pow n r
    have hmul : C * (2 * (n + 1) * sumChoose n r) < 2 ^ (natRoot e n) := by
      have h1 : 2 * (n + 1) * sumChoose n r ≤ 2 * (n + 1) * ((r + 1) * (n + 1) ^ r) :=
        Nat.mul_le_mul_left _ hs
      have h2 : 2 * (n + 1) * ((r + 1) * (n + 1) ^ r) = 2 * (n + 1) * (r + 1) * (n + 1) ^ r := by
        rw [← Nat.mul_assoc]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C (h2 ▸ h1)) hlt_exp
    have hdiv_ge : 2 ^ (natRoot e n) ≤ C * ((2 ^ (natRoot e n) + C - 1) / C) := by
      have hmod := Nat.div_add_mod (2 ^ (natRoot e n) + C - 1) C
      have hmlt := Nat.mod_lt (2 ^ (natRoot e n) + C - 1) (by omega : 0 < C)
      omega
    by_contra hge
    have h1 : (2 ^ (natRoot e n) + C - 1) / C ≤ 2 * (n + 1) * sumChoose n r := by omega
    have h2 := Nat.mul_le_mul_left C h1
    omega
  -- Prove `f n` takes value `true` on some weight in `[r + 1, n - r - 1]`.
  have hex_true : ∃ v₁ : Nat, r + 1 ≤ v₁ ∧ v₁ + r + 1 ≤ n ∧ f n (onesPrefix n v₁) = true := by
    by_contra hnone
    have hall_false : ∀ x : Fin n → Bool, r < hammingWeight x → hammingWeight x + r < n →
        f n x = false := by
      intro x h1 h2
      rw [symmetric_eq_onesPrefix hsym x]
      cases hv : f n (onesPrefix n (hammingWeight x)) with
      | false => rfl
      | true => exact False.elim (hnone ⟨hammingWeight x, by omega, by omega, hv⟩)
    obtain ⟨F, hFeval, hFlen, hFsz⟩ := exists_dnf_of_central_window_false (f n) hall_false
    have hF_lb := hAC.1 F hFeval
    have hmax_le : max F.length (dnfSymbolSize F) ≤ 2 * (n + 1) * sumChoose n r := by
      apply Nat.max_le.mpr
      constructor
      · exact Nat.le_trans hFlen (Nat.mul_le_mul_right _ (by omega))
      · exact Nat.le_trans hFsz (Nat.mul_le_mul_right _ (by omega))
    omega
  -- Prove `f n` takes value `false` on some weight in `[r + 1, n - r - 1]`.
  have hex_false : ∃ v₂ : Nat, r + 1 ≤ v₂ ∧ v₂ + r + 1 ≤ n ∧ f n (onesPrefix n v₂) = false := by
    by_contra hnone
    have hall_true : ∀ x : Fin n → Bool, r < hammingWeight x → hammingWeight x + r < n →
        f n x = true := by
      intro x h1 h2
      rw [symmetric_eq_onesPrefix hsym x]
      cases hv : f n (onesPrefix n (hammingWeight x)) with
      | true => rfl
      | false => exact False.elim (hnone ⟨hammingWeight x, by omega, by omega, hv⟩)
    obtain ⟨F, hFeval, hFlen, hFsz⟩ := exists_cnf_of_central_window_true (f n) hall_true
    have hF_lb := hAC.2 F hFeval
    have hmax_le : max F.length (cnfSymbolSize F) ≤ 2 * (n + 1) * sumChoose n r := by
      apply Nat.max_le.mpr
      constructor
      · exact Nat.le_trans hFlen (Nat.mul_le_mul_right _ (by omega))
      · exact Nat.le_trans hFsz (Nat.mul_le_mul_right _ (by omega))
    omega
  obtain ⟨v₁, hv1_lo, hv1_hi, hf1⟩ := hex_true
  obtain ⟨v₂, hv2_lo, hv2_hi, hf2⟩ := hex_false
  by_cases hle : v₁ ≤ v₂
  · obtain ⟨u, hu_lo, hu_hi, htog⟩ := exists_adj_toggle (fun k => f n (onesPrefix n k))
      (v₂ - v₁) v₁ (by rw [Nat.add_sub_cancel' hle, hf1, hf2]; decide)
    exact ⟨u, by omega, by omega, htog⟩
  · have hle' : v₂ ≤ v₁ := by omega
    obtain ⟨u, hu_lo, hu_hi, htog⟩ := exists_adj_toggle (fun k => f n (onesPrefix n k))
      (v₁ - v₂) v₂ (by rw [Nat.add_sub_cancel' hle', hf1, hf2]; decide)
    exact ⟨u, by omega, by omega, htog⟩

/-! ### Unconditional Exponential Depth-2 `AC⁰` Lower Bounds for `Parity` and `Majority` -/

private theorem parityFn_eq_parityWord_ofFn {n : Nat} (x : Fin n → Bool) :
    parityFn n x = parityWord (vecToWord x) := by
  dsimp only [parityFn, vecToWord, hammingWeight]
  have haux : ∀ (l : List (Fin n)),
      decide ((l.filter fun i => x i).length % 2 = 1) = parityWord (l.map x) := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filter_cons, List.map_cons, PNP.AC0ParityLowerBound.parityWord_cons]
      cases hxa : x a
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, ih]
      · simp only [↓reduceIte, List.length_cons, Bool.true_xor, ← ih]
        by_cases hm : (as.filter fun i => x i).length % 2 = 1
        · have hm2 : ((as.filter fun i => x i).length + 1) % 2 ≠ 1 := by omega
          rw [decide_eq_true hm, decide_eq_false hm2]; rfl
        · have hm2 : ((as.filter fun i => x i).length + 1) % 2 = 1 := by omega
          rw [decide_eq_false hm, decide_eq_true hm2]; rfl
  have hof : List.ofFn x = (List.finRange n).map x :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp
  rw [hof]
  exact haux (List.finRange n)

/-- **Unconditional Exponential Depth-2 `AC⁰` Lower Bound for `Parity`:**
for every `n ≥ 1`, every DNF or CNF computing `parityFn n` has size at least `2 ^ (n - 1)`. -/
theorem parityFn_depth2_exp_lb (n : Nat) (hn : 1 ≤ n) :
    AC0Depth2LowerBound (parityFn n) (2 ^ (n - 1)) := by
  have heq_word : ∀ (w : List Bool), w.length = n →
      parityFn n (wordAssignment (m := n) w) = parityWord w := by
    intro w hw
    rw [parityFn_eq_parityWord_ofFn]
    congr 1
    apply List.ext_getElem (by rw [vecToWord_length, hw])
    intro i hi1 hi2
    simp only [vecToWord, List.getElem_ofFn, wordAssignment, OracleCircuit.lookup,
      List.getElem?_eq_getElem hi2, Option.getD_some]
  constructor
  · intro F hF
    have h := parity_dnf_requires_exp_terms hn F fun w hw => by
      rw [hF, heq_word w hw]
    exact Nat.le_trans h (Nat.le_max_left _ _)
  · intro F hF
    have h := parity_cnf_requires_exp_clauses hn F fun w hw => by
      rw [hF, heq_word w hw]
    exact Nat.le_trans h (Nat.le_max_left _ _)

private theorem term_flip_missing {n : Nat} (x : Fin n → Bool) (i : Fin n) (t : Term n)
    (hmiss : ∀ l ∈ t, l.var ≠ i) :
    t.eval (fun j => if j = i then !x i else x j) = t.eval x := by
  dsimp only [Term.eval]
  induction t with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.all_cons]
    have hne := hmiss l List.mem_cons_self
    have hl : l.eval (fun j => if j = i then !x i else x j) = l.eval x := by
      simp only [Literal.eval, hne, ↓reduceIte]
    rw [hl, ih fun l' hl' => hmiss l' (List.mem_cons_of_mem l hl')]

private theorem clause_flip_missing {n : Nat} (x : Fin n → Bool) (i : Fin n) (c : AC0Clause n)
    (hmiss : ∀ l ∈ c, l.var ≠ i) :
    c.eval (fun j => if j = i then !x i else x j) = c.eval x := by
  dsimp only [PNP.AC0ParityLowerBound.Clause.eval]
  induction c with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.any_cons]
    have hne := hmiss l List.mem_cons_self
    have hl : l.eval (fun j => if j = i then !x i else x j) = l.eval x := by
      simp only [Literal.eval, hne, ↓reduceIte]
    rw [hl, ih fun l' hl' => hmiss l' (List.mem_cons_of_mem l hl')]

private theorem hammingWeight_flip_true_to_false {n : Nat} (x : Fin n → Bool) (i : Fin n)
    (hxi : x i = true) :
    hammingWeight (fun j => if j = i then false else x j) + 1 = hammingWeight x := by
  dsimp only [hammingWeight]
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      ((l.filter fun j => if j = i then false else x j).length +
        if i ∈ l then 1 else 0) = (l.filter fun j => x j).length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a as ih =>
      intro hnd
      obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
      have ih' := ih has_nd
      simp only [List.filter_cons, List.mem_cons]
      by_cases hai : a = i
      · subst hai
        simp only [↓reduceIte, Bool.false_eq_true, hxi, ha_not, or_false, List.length_cons] at ih' ⊢
        omega
      · have hne : i ≠ a := Ne.symm hai
        simp only [hai, hne, ↓reduceIte, false_or]
        cases hxa : x a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  have h := haux (List.finRange n) (List.nodup_finRange n)
  simpa [List.mem_finRange] using h

private theorem hammingWeight_flip_false_to_true {n : Nat} (x : Fin n → Bool) (i : Fin n)
    (hxi : x i = false) :
    hammingWeight (fun j => if j = i then true else x j) = hammingWeight x + 1 := by
  dsimp only [hammingWeight]
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      (l.filter fun j => if j = i then true else x j).length =
        (l.filter fun j => x j).length + (if i ∈ l then 1 else 0) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a as ih =>
      intro hnd
      obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
      have ih' := ih has_nd
      simp only [List.filter_cons, List.mem_cons]
      by_cases hai : a = i
      · subst hai
        simp only [↓reduceIte, Bool.false_eq_true, hxi, ha_not, or_false, List.length_cons] at ih' ⊢
        omega
      · have hne : i ≠ a := Ne.symm hai
        simp only [hai, hne, ↓reduceIte, false_or]
        cases hxa : x a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  have h := haux (List.finRange n) (List.nodup_finRange n)
  simpa [List.mem_finRange] using h

private theorem exactWeight_words_length (n k : Nat) :
    ((wordsOfLen n).filter fun w => decide (w.count true = k)).length = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    simp only [wordsOfLen, List.filter_append, List.length_append]
    have h0 : ((wordsOfLen n).map (false :: ·)).filter (fun w => decide (w.count true = k)) =
        ((wordsOfLen n).filter (fun w => decide (w.count true = k))).map (false :: ·) := by
      rw [List.filter_map]
      congr 1
    have h1 : ((wordsOfLen n).map (true :: ·)).filter (fun w => decide (w.count true = k)) =
        ((wordsOfLen n).filter (fun w => decide (w.count true + 1 = k))).map (true :: ·) := by
      rw [List.filter_map]
      congr 1
      exact List.filter_congr fun w _ => by simp
    rw [h0, h1, List.length_map, List.length_map, ih k]
    cases k with
    | zero =>
      have he : (wordsOfLen n).filter (fun w => decide (w.count true + 1 = 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro w _; simp
      rw [he, List.length_nil, Nat.add_zero, Nat.choose_zero_right, Nat.choose_zero_right]
    | succ k =>
      have he : (wordsOfLen n).filter (fun w => decide (w.count true + 1 = k + 1)) =
          (wordsOfLen n).filter (fun w => decide (w.count true = k)) :=
        List.filter_congr fun w _ => by simp
      rw [he, ih k, Nat.choose_succ_succ, Nat.add_comm]

/-- Central binomial lower bound: `2 ^ n ≤ (n + 1) * Nat.choose n (n / 2)`. -/
theorem two_pow_le_succ_mul_middle_choose (n : Nat) :
    2 ^ n ≤ (n + 1) * Nat.choose n (n / 2) := by
  have hsum : sumChoose n n = 2 ^ n := by
    rw [← monomialsUpTo_length]
    have hall : monomialsUpTo n n = wordsOfLen n := by
      dsimp only [monomialsUpTo]
      rw [List.filter_eq_self]
      intro w hw
      have hlen := (mem_wordsOfLen_iff n w).mp hw
      exact decide_eq_true (Nat.le_trans (List.count_le_length) (Nat.le_of_eq hlen))
    rw [hall, wordsOfLen_length]
  have hub : ∀ k : Nat, sumChoose n k ≤ (k + 1) * Nat.choose n (n / 2) := by
    intro k
    induction k with
    | zero =>
      simpa [sumChoose] using choose_le_middle n 0
    | succ k ih =>
      have hsucc : sumChoose n (k + 1) = sumChoose n k + Nat.choose n (k + 1) := by
        dsimp only [sumChoose]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hsucc, Nat.succ_mul]
      exact Nat.add_le_add ih (choose_le_middle n (k + 1))
  rw [← hsum]
  exact hub n

/-- **Unconditional Exponential Depth-2 `AC⁰` Lower Bound for `Majority`:**
for every `n ≥ 1`, every DNF computing `majorityFn n` has at least `Nat.choose n ((n + 1) / 2)`
terms, and every CNF has at least `Nat.choose n ((n - 1) / 2)` clauses; hence
`2 ^ n ≤ (n + 1) * (n + 1) * S_{AC⁰₂}(majorityFn n)` (and in particular
`2 ^ (natRoot 2 n) ≤ S_{AC⁰₂}(majorityFn n)` for all large `n`). -/
theorem majorityFn_depth2_choose_lb (n : Nat) (hn : 1 ≤ n) :
    AC0Depth2LowerBound (majorityFn n) (Nat.choose n ((n - 1) / 2)) := by
  have hle_choose : Nat.choose n ((n - 1) / 2) ≤ Nat.choose n ((n + 1) / 2) := by
    have hsym_eq : Nat.choose n ((n + 1) / 2) = Nat.choose n (n / 2) := by
      by_cases he : n % 2 = 0
      · have : (n + 1) / 2 = n / 2 := by omega
        rw [this]
      · rw [choose_symm (by omega)]
        congr 1; omega
    rw [hsym_eq]
    exact choose_le_middle n _
  have hwt_word : ∀ (w : List Bool), w.length = n →
      hammingWeight (wordAssignment (m := n) w) = w.count true := by
    intro w hw
    rw [← vecToWord_count_true]
    congr 1
    apply List.ext_getElem (by rw [vecToWord_length, hw])
    intro i hi1 hi2
    simp only [vecToWord, List.getElem_ofFn, wordAssignment, OracleCircuit.lookup,
      List.getElem?_eq_getElem hi2, Option.getD_some]
  constructor
  · intro F hF
    let k := (n + 1) / 2
    let Wk := (wordsOfLen n).filter fun w => decide (w.count true = k)
    have hnd : Wk.Nodup := (wordsOfLen_nodup n).filter _
    let pickTerm : List Bool → Term n := fun w =>
      (F.find? fun t => t.eval (wordAssignment (m := n) w)).getD []
    have hmem : ∀ w ∈ Wk, pickTerm w ∈ F ∧ (pickTerm w).eval (wordAssignment (m := n) w) = true := by
      intro w hw
      have hw1 := List.mem_filter.mp hw
      have hwl := (mem_wordsOfLen_iff n w).mp hw1.1
      have hwc : w.count true = k := of_decide_eq_true hw1.2
      have hmaj : majorityFn n (wordAssignment (m := n) w) = true := by
        dsimp only [majorityFn]
        rw [hwt_word w hwl, hwc]; exact decide_eq_true (by dsimp only [k]; omega)
      have hev : F.eval (wordAssignment (m := n) w) = true := by rw [hF, hmaj]
      obtain ⟨t, htF, htev⟩ := List.any_eq_true.mp hev
      cases hfind : F.find? fun t => t.eval (wordAssignment (m := n) w) with
      | none =>
        have hnone := List.find?_eq_none.mp hfind t htF
        rw [htev] at hnone; exact absurd rfl hnone
      | some t' =>
        simp only [pickTerm, hfind, Option.getD_some]
        exact ⟨List.mem_of_find?_eq_some hfind, List.find?_some hfind⟩
    have hinj : ∀ w₁ ∈ Wk, ∀ w₂ ∈ Wk, pickTerm w₁ = pickTerm w₂ → w₁ = w₂ := by
      intro w₁ hw1 w₂ hw2 heqt
      have hw1l := (mem_wordsOfLen_iff n w₁).mp (List.mem_filter.mp hw1).1
      have hw2l := (mem_wordsOfLen_iff n w₂).mp (List.mem_filter.mp hw2).1
      have hw1c : w₁.count true = k := of_decide_eq_true (List.mem_filter.mp hw1).2
      have hw2c : w₂.count true = k := of_decide_eq_true (List.mem_filter.mp hw2).2
      let x₁ := wordAssignment (m := n) w₁
      let x₂ := wordAssignment (m := n) w₂
      have ht_imp : ∀ x, (pickTerm w₁).eval x = true → majorityFn n x = true := by
        intro x hx
        rw [← hF]
        exact List.any_eq_true.mpr ⟨pickTerm w₁, (hmem w₁ hw1).1, hx⟩
      have hsub_ones : ∀ i : Fin n, x₁ i = true → x₂ i = true := by
        intro i hi1
        by_contra hi2
        have hmem_l : ∃ l ∈ pickTerm w₁, l.var = i := by
          by_contra hno
          have hmiss : ∀ l ∈ pickTerm w₁, l.var ≠ i := fun l hl heq => hno ⟨l, hl, heq⟩
          let x₁' : Fin n → Bool := fun j => if j = i then !x₁ i else x₁ j
          have hev' : (pickTerm w₁).eval x₁' = true := by
            rw [term_flip_missing x₁ i (pickTerm w₁) hmiss]; exact (hmem w₁ hw1).2
          have hmaj' := ht_imp x₁' hev'
          have hx1'_eq : x₁' = fun j => if j = i then false else x₁ j := by
            funext j; dsimp only [x₁']; split_ifs <;> simp [hi1]
          rw [hx1'_eq] at hmaj'
          have hwt := hammingWeight_flip_true_to_false x₁ i hi1
          have hwt1 : hammingWeight x₁ = k := by rw [hwt_word w₁ hw1l, hw1c]
          dsimp only [majorityFn] at hmaj'
          have hge := of_decide_eq_true hmaj'
          dsimp only [k] at hwt1
          omega
        obtain ⟨l, hl_mem, rfl⟩ := hmem_l
        have hl1 : l.eval x₁ = true := (List.all_eq_true.mp (hmem w₁ hw1).2) l hl_mem
        have hl2 : l.eval x₂ = true := (List.all_eq_true.mp (heqt ▸ (hmem w₂ hw2).2)) l hl_mem
        have hi2f : x₂ l.var = false := Bool.eq_false_iff.mpr hi2
        cases hp : l.pos
        · simp only [Literal.eval, hp, Bool.false_eq_true, ↓reduceIte, hi1] at hl1; cases hl1
        · simp only [Literal.eval, hp, ↓reduceIte, hi2f] at hl2; cases hl2
      have hx_eq : x₁ = x₂ := by
        funext i
        cases h1 : x₁ i with
        | true => exact (hsub_ones i h1).symm
        | false =>
          cases h2 : x₂ i with
          | false => rfl
          | true =>
            exfalso
            have hlt_wt : hammingWeight x₁ < hammingWeight x₂ := by
              dsimp only [hammingWeight]
              have hsub_l : ∀ j ∈ (List.finRange n).filter fun j => x₁ j,
                  j ∈ (List.finRange n).filter fun j => x₂ j := by
                intro j hj
                exact List.mem_filter.mpr ⟨List.mem_finRange j, hsub_ones j (List.mem_filter.mp hj).2⟩
              have hi_in : i ∈ (List.finRange n).filter fun j => x₂ j :=
                List.mem_filter.mpr ⟨List.mem_finRange i, h2⟩
              have hi_not : i ∉ (List.finRange n).filter fun j => x₁ j := by
                simp [h1]
              have hle_er := PNP.AC0ParityLowerBound.list_length_le_of_inj_mem id
                ((List.nodup_finRange n).filter (fun j => x₁ j))
                (fun j hj => (List.mem_erase_of_ne (fun (h : j = i) => hi_not (h ▸ hj))).mpr (hsub_l j hj))
                (fun _ _ _ _ h => h)
              have her := List.length_erase_of_mem hi_in
              have hpos := List.length_pos_of_mem hi_in
              omega
            rw [hwt_word w₁ hw1l, hwt_word w₂ hw2l, hw1c, hw2c] at hlt_wt
            omega
      apply List.ext_getElem (hw1l.trans hw2l.symm)
      intro j hj1 hj2
      have hj := congrFun hx_eq ⟨j, by omega⟩
      simp only [x₁, x₂, OracleCircuit.lookup,
        List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2, Option.getD_some] at hj
      exact hj
    have hcard : Wk.length ≤ F.length :=
      PNP.AC0ParityLowerBound.list_length_le_of_inj_mem pickTerm hnd
        (fun w hw => (hmem w hw).1) hinj
    rw [exactWeight_words_length] at hcard
    exact Nat.le_trans hle_choose (Nat.le_trans hcard (Nat.le_max_left _ _))
  · intro F hF
    let k := (n - 1) / 2
    let Wk := (wordsOfLen n).filter fun w => decide (w.count true = k)
    have hnd : Wk.Nodup := (wordsOfLen_nodup n).filter _
    let pickCl : List Bool → AC0Clause n := fun w =>
      (F.find? fun c => !(c.eval (wordAssignment (m := n) w))).getD []
    have hmem : ∀ w ∈ Wk, pickCl w ∈ F ∧ (pickCl w).eval (wordAssignment (m := n) w) = false := by
      intro w hw
      have hw1 := List.mem_filter.mp hw
      have hwl := (mem_wordsOfLen_iff n w).mp hw1.1
      have hwc : w.count true = k := of_decide_eq_true hw1.2
      have hmaj : majorityFn n (wordAssignment (m := n) w) = false := by
        dsimp only [majorityFn]
        rw [hwt_word w hwl, hwc]; exact decide_eq_false (by dsimp only [k]; omega)
      have hev : F.eval (wordAssignment (m := n) w) = false := by rw [hF, hmaj]
      have hex_c : ∃ c ∈ F, c.eval (wordAssignment (m := n) w) = false := by
        by_contra hno
        have hall : F.eval (wordAssignment (m := n) w) = true := by
          dsimp only [PNP.AC0ParityLowerBound.CNF.eval]
          rw [List.all_eq_true]
          intro c hc
          cases hce : c.eval (wordAssignment (m := n) w) with
          | true => rfl
          | false => exact False.elim (hno ⟨c, hc, hce⟩)
        rw [hall] at hev; cases hev
      obtain ⟨c, hcF, hcev⟩ := hex_c
      cases hfind : F.find? fun c => !(c.eval (wordAssignment (m := n) w)) with
      | none =>
        have := List.find?_eq_none.mp hfind c hcF
        simp [hcev] at this
      | some c' =>
        simp only [pickCl, hfind, Option.getD_some]
        have hf := List.find?_some hfind
        exact ⟨List.mem_of_find?_eq_some hfind, (Bool.not_eq_true' _).mp hf⟩
    have hinj : ∀ w₁ ∈ Wk, ∀ w₂ ∈ Wk, pickCl w₁ = pickCl w₂ → w₁ = w₂ := by
      intro w₁ hw1 w₂ hw2 heqc
      have hw1l := (mem_wordsOfLen_iff n w₁).mp (List.mem_filter.mp hw1).1
      have hw2l := (mem_wordsOfLen_iff n w₂).mp (List.mem_filter.mp hw2).1
      have hw1c : w₁.count true = k := of_decide_eq_true (List.mem_filter.mp hw1).2
      have hw2c : w₂.count true = k := of_decide_eq_true (List.mem_filter.mp hw2).2
      let x₁ := wordAssignment (m := n) w₁
      let x₂ := wordAssignment (m := n) w₂
      have hc_imp : ∀ x, majorityFn n x = true → (pickCl w₁).eval x = true := by
        intro x hx
        have hev : F.eval x = true := by rw [hF, hx]
        exact List.all_eq_true.mp hev (pickCl w₁) (hmem w₁ hw1).1
      have hsub_zeros : ∀ i : Fin n, x₁ i = false → x₂ i = false := by
        intro i hi1
        by_contra hi2
        have hmem_l : ∃ l ∈ pickCl w₁, l.var = i := by
          by_contra hno
          have hmiss : ∀ l ∈ pickCl w₁, l.var ≠ i := fun l hl heq => hno ⟨l, hl, heq⟩
          let x₁' : Fin n → Bool := fun j => if j = i then !x₁ i else x₁ j
          have hev' : (pickCl w₁).eval x₁' = false := by
            rw [clause_flip_missing x₁ i (pickCl w₁) hmiss]; exact (hmem w₁ hw1).2
          have hx1'_eq : x₁' = fun j => if j = i then true else x₁ j := by
            funext j; dsimp only [x₁']; split_ifs <;> simp [hi1]
          have hwt := hammingWeight_flip_false_to_true x₁ i hi1
          have hwt1 : hammingWeight x₁ = k := by rw [hwt_word w₁ hw1l, hw1c]
          have hmaj' : majorityFn n x₁' = true := by
            rw [hx1'_eq]; dsimp only [majorityFn]; rw [hwt, hwt1]
            exact decide_eq_true (by dsimp only [k]; omega)
          have ht := hc_imp x₁' hmaj'
          rw [hev'] at ht; cases ht
        obtain ⟨l, hl_mem, rfl⟩ := hmem_l
        have hl1 : l.eval x₁ = false := by
          cases h : l.eval x₁ with
          | false => rfl
          | true =>
            have hany : (pickCl w₁).eval x₁ = true := List.any_eq_true.mpr ⟨l, hl_mem, h⟩
            rw [(hmem w₁ hw1).2] at hany; cases hany
        have hl2 : l.eval x₂ = false := by
          cases h : l.eval x₂ with
          | false => rfl
          | true =>
            have hany : (pickCl w₁).eval x₂ = true := List.any_eq_true.mpr ⟨l, hl_mem, h⟩
            rw [heqc, (hmem w₂ hw2).2] at hany; cases hany
        have hi2t : x₂ l.var = true := by cases h : x₂ l.var <;> simp [h] at hi2 ⊢
        cases hp : l.pos
        · simp only [Literal.eval, hp, Bool.false_eq_true, ↓reduceIte, hi1] at hl1; cases hl1
        · simp only [Literal.eval, hp, ↓reduceIte, hi2t] at hl2; cases hl2
      have hx_eq : x₁ = x₂ := by
        funext i
        cases h1 : x₁ i with
        | false => exact (hsub_zeros i h1).symm
        | true =>
          cases h2 : x₂ i with
          | true => rfl
          | false =>
            exfalso
            have hlt_wt : hammingWeight x₂ < hammingWeight x₁ := by
              dsimp only [hammingWeight]
              have hsub_l : ∀ j ∈ (List.finRange n).filter fun j => x₂ j,
                  j ∈ (List.finRange n).filter fun j => x₁ j := by
                intro j hj
                have hj2 := (List.mem_filter.mp hj).2
                have hj1 : x₁ j = true := by
                  cases hx1j : x₁ j with
                  | true => rfl
                  | false => have := hsub_zeros j hx1j; rw [this] at hj2; cases hj2
                exact List.mem_filter.mpr ⟨List.mem_finRange j, hj1⟩
              have hi_in : i ∈ (List.finRange n).filter fun j => x₁ j :=
                List.mem_filter.mpr ⟨List.mem_finRange i, h1⟩
              have hi_not : i ∉ (List.finRange n).filter fun j => x₂ j := by
                simp [h2]
              have hle_er := PNP.AC0ParityLowerBound.list_length_le_of_inj_mem id
                ((List.nodup_finRange n).filter (fun j => x₂ j))
                (fun j hj => (List.mem_erase_of_ne (fun (h : j = i) => hi_not (h ▸ hj))).mpr (hsub_l j hj))
                (fun _ _ _ _ h => h)
              have her := List.length_erase_of_mem hi_in
              have hpos := List.length_pos_of_mem hi_in
              omega
            rw [hwt_word w₁ hw1l, hwt_word w₂ hw2l, hw1c, hw2c] at hlt_wt
            omega
      apply List.ext_getElem (hw1l.trans hw2l.symm)
      intro j hj1 hj2
      have hj := congrFun hx_eq ⟨j, by omega⟩
      simp only [x₁, x₂, OracleCircuit.lookup,
        List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2, Option.getD_some] at hj
      exact hj
    have hcard : Wk.length ≤ F.length :=
      PNP.AC0ParityLowerBound.list_length_le_of_inj_mem pickCl hnd
        (fun w hw => (hmem w hw).1) hinj
    rw [exactWeight_words_length] at hcard
    exact Nat.le_trans hcard (Nat.le_max_left _ _)

/-- **Unconditional Exponential Depth-2 `AC⁰` Lower Bound for `Majority` in `2 ^ ⌊n ^ (1/2)⌋` Form:**
for all `n ≥ 16`, `AC0Depth2LowerBound (majorityFn n) (2 ^ natRoot 2 n)`. -/
theorem majorityFn_depth2_exp_lb (n : Nat) (hn : 16 ≤ n) :
    AC0Depth2LowerBound (majorityFn n) (2 ^ natRoot 2 n) := by
  have hch := majorityFn_depth2_choose_lb n (by omega)
  have hrel : 2 ^ natRoot 2 n ≤ Nat.choose n ((n - 1) / 2) := by
    have hmid := two_pow_le_succ_mul_middle_choose n
    have hstep : (n / 2) * Nat.choose n (n / 2) ≤ n * Nat.choose n ((n - 1) / 2) := by
      by_cases he : n % 2 = 0
      · have h1 : (n - 1) / 2 + 1 = n / 2 := by omega
        have habs := PNP.AC0ParityLowerBound.choose_mul_succ n ((n - 1) / 2)
        rw [h1] at habs
        rw [habs]
        exact Nat.mul_le_mul_right _ (Nat.sub_le n _)
      · have h1 : (n - 1) / 2 = n / 2 := by omega
        rw [h1]
        exact Nat.mul_le_mul_right _ (by omega)
    have h2n_le : 2 ^ n ≤ (n + 1) * (n + 1) * Nat.choose n ((n - 1) / 2) := by
      have hm4 : (n / 2) * 2 ^ n ≤ (n + 1) * (n * Nat.choose n ((n - 1) / 2)) := by
        calc (n / 2) * 2 ^ n ≤ (n / 2) * ((n + 1) * Nat.choose n (n / 2)) := Nat.mul_le_mul_left _ hmid
          _ = (n + 1) * ((n / 2) * Nat.choose n (n / 2)) := Nat.mul_left_comm _ _ _
          _ ≤ (n + 1) * (n * Nat.choose n ((n - 1) / 2)) := Nat.mul_le_mul_left _ hstep
      have hm5 : (n + 1) * (n * Nat.choose n ((n - 1) / 2)) ≤
          (n / 2) * ((n + 1) * (n + 1) * Nat.choose n ((n - 1) / 2)) := by
        have hlin : (n + 1) * n ≤ (n / 2) * ((n + 1) * (n + 1)) := by
          have h3 : 3 * (n / 2) ≤ (n / 2) * (n + 1) := by
            rw [Nat.mul_comm 3]; exact Nat.mul_le_mul_left (n / 2) (by omega)
          calc (n + 1) * n ≤ (n + 1) * ((n / 2) * (n + 1)) := Nat.mul_le_mul_left _ (by omega)
            _ = (n / 2) * ((n + 1) * (n + 1)) := Nat.mul_left_comm _ _ _
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hlin
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans hm4 hm5) (by omega)
    -- Now show `(n + 1)^2 * 2 ^ (natRoot 2 n) ≤ 2 ^ n` for all `n ≥ 16`.
    let r := natRoot 2 n
    have hr4 : 4 ≤ r := natRoot_ge_of_pow_le (by decide) (by omega : 4 ^ 2 ≤ n)
    have hr2_le : r ^ 2 ≤ n := natRoot_pow_le 2 n (by decide)
    have hn_lt : n < (r + 1) ^ 2 := lt_succ_natRoot_pow 2 n (by decide)
    have hsq_le_pow : ∀ k : Nat, 4 ≤ k → (k + 1) ^ 4 ≤ 2 ^ (k ^ 2 - k) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk4 : k < 4
        · have : k = 3 := by omega
          subst this; decide
        · have ih' := ih (by omega)
          have hstep_pow : (k + 2) ^ 4 ≤ 16 * (k + 1) ^ 4 := by
            have h2 : k + 2 ≤ 2 * (k + 1) := by omega
            calc (k + 2) ^ 4 ≤ (2 * (k + 1)) ^ 4 := Nat.pow_le_pow_left h2 4
              _ = 16 * (k + 1) ^ 4 := by rw [Nat.mul_pow]
          have hexp_diff : (k ^ 2 - k) + 4 ≤ (k + 1) ^ 2 - (k + 1) := by
            have hk2 : k ^ 2 = k * k := Nat.pow_two k
            have hk12 : (k + 1) ^ 2 = k * k + 2 * k + 1 := by
              rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
            have hk_le : k ≤ k * k := Nat.le_mul_of_pos_left k (by omega)
            omega
          calc (k + 2) ^ 4 ≤ 2 ^ 4 * (k + 1) ^ 4 := hstep_pow
            _ ≤ 2 ^ 4 * 2 ^ (k ^ 2 - k) := Nat.mul_le_mul_left _ ih'
            _ = 2 ^ ((k ^ 2 - k) + 4) := by rw [← Nat.pow_add, Nat.add_comm]
            _ ≤ 2 ^ ((k + 1) ^ 2 - (k + 1)) := Nat.pow_le_pow_right (by decide) hexp_diff
    have hn1_sq : (n + 1) * (n + 1) ≤ (r + 1) ^ 4 := by
      have h1 : n + 1 ≤ (r + 1) ^ 2 := hn_lt
      calc (n + 1) * (n + 1) ≤ (r + 1) ^ 2 * (r + 1) ^ 2 := Nat.mul_le_mul h1 h1
        _ = (r + 1) ^ 4 := by rw [← Nat.pow_add]
    have hmul_pow : (n + 1) * (n + 1) * 2 ^ r ≤ 2 ^ n := by
      have hr_le_r2 : r ≤ r ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left r (by omega)
      calc (n + 1) * (n + 1) * 2 ^ r ≤ (r + 1) ^ 4 * 2 ^ r := Nat.mul_le_mul_right _ hn1_sq
        _ ≤ 2 ^ (r ^ 2 - r) * 2 ^ r := Nat.mul_le_mul_right _ (hsq_le_pow r hr4)
        _ = 2 ^ (r ^ 2) := by rw [← Nat.pow_add, Nat.sub_add_cancel hr_le_r2]
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hr2_le
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hmul_pow h2n_le)
      (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n))
  exact ⟨fun F hF => Nat.le_trans hrel (hch.1 F hF),
    fun F hF => Nat.le_trans hrel (hch.2 F hF)⟩

/-! ## Section 3: Pure-`Nat` Multiplicative Chernoff Row-Weight Concentration (Lemmas 8 & 9) & Translation Bounds -/

/-- Additive Bernoulli inequality on `Nat`: `A ^ n + n * B * A ^ (n - 1) ≤ (A + B) ^ n`
for all `n ≥ 1`. -/
theorem nat_bernoulli_add (A B : Nat) :
    ∀ n : Nat, 1 ≤ n → A ^ n + n * B * A ^ (n - 1) ≤ (A + B) ^ n
  | 0, hn => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := nat_bernoulli_add A B (k + 1) (by omega)
    rw [show k + 1 - 1 = k by omega] at ih
    rw [show k + 2 - 1 = k + 1 by omega, Nat.pow_succ (A + B)]
    have hmul := Nat.mul_le_mul_right (A + B) ih
    have h1 : (A ^ (k + 1) + (k + 1) * B * A ^ k) * (A + B) =
        A ^ (k + 1) * A + A ^ (k + 1) * B +
          (k + 1) * B * A ^ k * A + (k + 1) * B * A ^ k * B := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have h2 : (k + 1) * B * A ^ k * A = (k + 1) * B * A ^ (k + 1) := by
      rw [Nat.mul_assoc, Nat.pow_succ]
    have h3 : A ^ (k + 1) * A = A ^ (k + 2) := (Nat.pow_succ A (k + 1)).symm
    have h4 : A ^ (k + 1) * B = B * A ^ (k + 1) := Nat.mul_comm _ _
    have h5 : (k + 2) * B * A ^ (k + 1) = (k + 1) * B * A ^ (k + 1) + B * A ^ (k + 1) := by
      rw [Nat.succ_mul, Nat.add_mul]
    rw [h1, h2, h3, h4] at hmul; rw [h5]; omega

/-- Subtractive Bernoulli inequality on `Nat`: whenever `B ≤ A` and `1 ≤ n`,
`A ^ n ≤ (A - B) ^ n + n * B * A ^ (n - 1)`. -/
theorem nat_bernoulli_sub {A B : Nat} (hBA : B ≤ A) :
    ∀ n : Nat, 1 ≤ n → A ^ n ≤ (A - B) ^ n + n * B * A ^ (n - 1)
  | 0, hn => by omega
  | 1, _ => by simp; omega
  | k + 2, _ => by
    have ih := nat_bernoulli_sub hBA (k + 1) (by omega)
    rw [show k + 1 - 1 = k by omega] at ih
    rw [show k + 2 - 1 = k + 1 by omega, Nat.pow_succ A]
    have hmul := Nat.mul_le_mul_right A ih
    have hsplit : (A - B) ^ (k + 1) * A = (A - B) ^ (k + 2) + (A - B) ^ (k + 1) * B := by
      have hA : A = (A - B) + B := (Nat.sub_add_cancel hBA).symm
      conv_lhs => arg 2; rw [hA]
      rw [Nat.mul_add, ← Nat.pow_succ]
    have hleB : (A - B) ^ (k + 1) * B ≤ B * A ^ (k + 1) := by
      rw [Nat.mul_comm _ B]; exact Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.sub_le A B) _)
    have h2 : (k + 1) * B * A ^ k * A = (k + 1) * B * A ^ (k + 1) := by
      rw [Nat.mul_assoc, Nat.pow_succ]
    have h3 : (k + 2) * B * A ^ (k + 1) = (k + 1) * B * A ^ (k + 1) + B * A ^ (k + 1) := by
      rw [Nat.succ_mul, Nat.add_mul]
    rw [Nat.add_mul, hsplit, h2] at hmul; rw [h3]; omega

private theorem lift_factor_bound {L v s c b₁ bV : Nat} (hL : 1 ≤ L) (hv : 1 ≤ v) (hs : 1 ≤ s)
    (h1 : c * b₁ ^ L ≤ s * (L * s) ^ L) (hlin : bV * (L * s) ^ (v - 1) ≤ b₁ ^ v) :
    c ^ v * bV ^ L ≤ L ^ L * s ^ (L + v) := by
  have hstep1 : c ^ v * (bV * (L * s) ^ (v - 1)) ^ L ≤ c ^ v * (b₁ ^ v) ^ L :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlin L)
  have hstep2 : c ^ v * (b₁ ^ v) ^ L = (c * b₁ ^ L) ^ v := by
    rw [← Nat.pow_mul, Nat.mul_comm v L, Nat.pow_mul, ← Nat.mul_pow]
  have hstep3 : (c * b₁ ^ L) ^ v ≤ (s * (L * s) ^ L) ^ v := Nat.pow_le_pow_left h1 v
  have h4 : c ^ v * (bV * (L * s) ^ (v - 1)) ^ L =
      (c ^ v * bV ^ L) * (L * s) ^ (L * (v - 1)) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (v - 1) L, ← Nat.mul_assoc]
  have h5 : (s * (L * s) ^ L) ^ v = (L ^ L * s ^ (L + v)) * (L * s) ^ (L * (v - 1)) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_pow, Nat.pow_add, Nat.mul_pow]
    have hexp : L * v = L + L * (v - 1) := by
      conv_lhs => rw [show v = 1 + (v - 1) by omega, Nat.mul_add, Nat.mul_one]
    rw [hexp, Nat.pow_add L, Nat.pow_add s]; ac_rfl
  have hcomb := Nat.le_trans hstep1 (hstep2 ▸ hstep3)
  rw [h4, h5] at hcomb
  exact Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos (Nat.mul_pos (by omega) (by omega)))

/-- Upper-tail pure-`Nat` exponential factor bound:
`(s - 1) ^ v * (L * s + v) ^ L ≤ L ^ L * s ^ (L + v)` for all `1 ≤ L`, `1 ≤ v`, `2 ≤ s`. -/
theorem chernoff_upper_factor_le {L v s : Nat} (hL : 1 ≤ L) (hv : 1 ≤ v) (hs : 2 ≤ s) :
    (s - 1) ^ v * (L * s + v) ^ L ≤ L ^ L * s ^ (L + v) := by
  refine lift_factor_bound (b₁ := L * s + 1) hL hv (by omega) ?_ ?_
  · have hb := nat_bernoulli_sub (A := L * s + 1) (B := 1) (by omega) L hL
    rw [show L * s + 1 - 1 = L * s by omega, Nat.mul_one] at hb
    have hmul := Nat.mul_le_mul_left s hb; rw [Nat.mul_add] at hmul
    have hpowL : (L * s + 1) ^ L = (L * s + 1) * (L * s + 1) ^ (L - 1) := by
      conv_lhs => arg 2; rw [show L = (L - 1) + 1 by omega]
      rw [Nat.pow_succ, Nat.mul_comm]
    have herr : s * (L * (L * s + 1) ^ (L - 1)) ≤ (L * s + 1) ^ L := by
      rw [hpowL, ← Nat.mul_assoc, Nat.mul_comm s L]; exact Nat.mul_le_mul_right _ (by omega)
    have hss : s * (L * s + 1) ^ L = (s - 1) * (L * s + 1) ^ L + (L * s + 1) ^ L := by
      conv_lhs => arg 1; rw [show s = (s - 1) + 1 by omega]
      rw [Nat.add_mul, Nat.one_mul]
    omega
  · have hb := nat_bernoulli_add (L * s) 1 v hv; rw [Nat.mul_one] at hb
    have hpowV : (L * s) ^ v = (L * s) * (L * s) ^ (v - 1) := by
      conv_lhs => arg 2; rw [show v = (v - 1) + 1 by omega]
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpowV, ← Nat.add_mul] at hb; exact hb

/-- Lower-tail pure-`Nat` exponential factor bound:
`(s + 1) ^ v * (L * s - v) ^ L ≤ L ^ L * s ^ (L + v)` for all `1 ≤ L`, `1 ≤ v`, `v ≤ L`, `2 ≤ s`. -/
theorem chernoff_lower_factor_le {L v s : Nat} (hL : 1 ≤ L) (hv : 1 ≤ v) (hvL : v ≤ L)
    (hs : 2 ≤ s) :
    (s + 1) ^ v * (L * s - v) ^ L ≤ L ^ L * s ^ (L + v) := by
  have hLs_ge : 2 ≤ L * s := Nat.le_trans (by decide : 2 ≤ 1 * 2) (Nat.mul_le_mul hL hs)
  have hv_le_Ls : v ≤ L * s := Nat.le_trans hvL (by simpa using Nat.mul_le_mul_left L (by omega : 1 ≤ s))
  refine lift_factor_bound (b₁ := L * s - 1) hL hv (by omega) ?_ ?_
  · have hb := nat_bernoulli_add (L * s - 1) 1 L hL
    rw [show L * s - 1 + 1 = L * s by omega, Nat.mul_one] at hb
    have hmul := Nat.mul_le_mul_left s hb; rw [Nat.mul_add] at hmul
    have hpowL : (L * s - 1) ^ L = (L * s - 1) * (L * s - 1) ^ (L - 1) := by
      conv_lhs => arg 2; rw [show L = (L - 1) + 1 by omega]
      rw [Nat.pow_succ, Nat.mul_comm]
    have hge : (L * s - 1) ^ L ≤ s * (L * (L * s - 1) ^ (L - 1)) := by
      rw [hpowL, ← Nat.mul_assoc, Nat.mul_comm s L]; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul]; omega
  · have hb := nat_bernoulli_sub (A := L * s) (B := 1) (by omega) v hv; rw [Nat.mul_one] at hb
    have hpowV : (L * s) ^ v = (L * s - v) * (L * s) ^ (v - 1) + v * (L * s) ^ (v - 1) := by
      have h1 : (L * s) ^ v = (L * s) * (L * s) ^ (v - 1) := by
        conv_lhs => arg 2; rw [show v = (v - 1) + 1 by omega]
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [h1]; conv_lhs => arg 1; rw [(Nat.sub_add_cancel hv_le_Ls).symm]
      rw [Nat.add_mul]
    omega

/-- Quadratic-loss compensation lemma: for `1 ≤ q` and `2 * q ≤ s`,
`s ^ (2 * q + 1) ≤ (s + 1) * (s ^ 2 - 1) ^ q`. -/
theorem chernoff_sq_compensation_one {q s : Nat} (hq : 1 ≤ q) (hs : 2 * q ≤ s) :
    s ^ (2 * q + 1) ≤ (s + 1) * (s ^ 2 - 1) ^ q := by
  have hs2 : 4 ≤ s ^ 2 := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left (by omega) 2)
  have hb := nat_bernoulli_sub (A := s ^ 2) (B := 1) (by omega) q hq; rw [Nat.mul_one] at hb
  have hmul := Nat.mul_le_mul_left (s + 1) hb; rw [Nat.mul_add] at hmul
  have hlhs : (s + 1) * (s ^ 2) ^ q = s ^ (2 * q + 1) + s ^ 2 * (s ^ 2) ^ (q - 1) := by
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_mul]
    have h1 : s * s ^ (2 * q) = s ^ (2 * q + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2 : s ^ (2 * q) = s ^ 2 * (s ^ 2) ^ (q - 1) := by
      rw [Nat.pow_mul]; conv_lhs => rw [show q = (q - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [h1, h2]
  have hq_le : (s + 1) * q ≤ s ^ 2 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.one_mul]
    have h1 : s * q + s * q = s * (2 * q) := by rw [← Nat.mul_add]; congr 1; omega
    have h2 : s * (2 * q) ≤ s * s := Nat.mul_le_mul_left s hs
    have h3 : q ≤ s * q := Nat.le_mul_of_pos_left q (by omega)
    omega
  have herr : (s + 1) * (q * (s ^ 2) ^ (q - 1)) ≤ s ^ 2 * (s ^ 2) ^ (q - 1) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hq_le
  rw [hlhs] at hmul; omega

/-- Combined tail-amplification bound: for `1 ≤ q`, `2 * q ≤ s`, `u ≤ m * q`, `m ≤ Δ`, and
`K * s ≤ Δ - m`, we have `2 ^ K * s ^ (2 * u + Δ) ≤ (s + 1) ^ Δ * (s ^ 2 - 1) ^ u`. -/
theorem chernoff_tail_amplification {q s u m Δ K : Nat} (hq : 1 ≤ q) (hs : 2 * q ≤ s)
    (hum : u ≤ m * q) (hmΔ : m ≤ Δ) (hK : K * s ≤ Δ - m) :
    2 ^ K * s ^ (2 * u + Δ) ≤ (s + 1) ^ Δ * (s ^ 2 - 1) ^ u := by
  have hs_pos : 0 < s := by omega
  have hA : s ^ (2 * u + m) ≤ (s + 1) ^ m * (s ^ 2 - 1) ^ u := by
    have hstep := Nat.pow_le_pow_left (chernoff_sq_compensation_one hq hs) m
    rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul] at hstep
    have hdec : (s ^ 2 - 1) ^ (q * m) ≤ (s ^ 2 - 1) ^ u * (s ^ 2) ^ (m * q - u) := by
      rw [show q * m = u + (m * q - u) by rw [Nat.mul_comm]; omega, Nat.pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    have h1 : s ^ ((2 * q + 1) * m) ≤
        ((s + 1) ^ m * (s ^ 2 - 1) ^ u) * (s ^ 2) ^ (m * q - u) := by
      calc s ^ ((2 * q + 1) * m) ≤ (s + 1) ^ m * (s ^ 2 - 1) ^ (q * m) := hstep
        _ ≤ (s + 1) ^ m * ((s ^ 2 - 1) ^ u * (s ^ 2) ^ (m * q - u)) := Nat.mul_le_mul_left _ hdec
        _ = ((s + 1) ^ m * (s ^ 2 - 1) ^ u) * (s ^ 2) ^ (m * q - u) := (Nat.mul_assoc _ _ _).symm
    have hlhs : s ^ ((2 * q + 1) * m) = s ^ (2 * u + m) * (s ^ 2) ^ (m * q - u) := by
      rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1
      have hqm : 2 * (m * q) = 2 * q * m := by rw [Nat.mul_comm m q, Nat.mul_assoc]
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hlhs] at h1; exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (Nat.pow_pos hs_pos))
  have hB : 2 ^ K * s ^ (Δ - m) ≤ (s + 1) ^ (Δ - m) := by
    have h2s : 2 * s ^ s ≤ (s + 1) ^ s := by
      have hb := nat_bernoulli_add s 1 s (by omega); rw [Nat.mul_one] at hb
      have hpow : s * s ^ (s - 1) = s ^ s := by
        conv_rhs => arg 2; rw [show s = (s - 1) + 1 by omega]
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow] at hb; omega
    have hKs := Nat.pow_le_pow_left h2s K
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm s K] at hKs
    have hmul := Nat.mul_le_mul hKs (Nat.pow_le_pow_left (Nat.le_succ s) (Δ - m - K * s))
    rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, Nat.add_sub_cancel' hK] at hmul; exact hmul
  have hcomb := Nat.mul_le_mul hB hA
  have hL : 2 ^ K * s ^ (Δ - m) * s ^ (2 * u + m) = 2 ^ K * s ^ (2 * u + Δ) := by
    rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have hR : (s + 1) ^ (Δ - m) * ((s + 1) ^ m * (s ^ 2 - 1) ^ u) =
      (s + 1) ^ Δ * (s ^ 2 - 1) ^ u := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hmΔ]
  rwa [hL, hR] at hcomb

/-- Integer product weight `v ^ (#₁ w) * (L - v) ^ (#₀ w)` on a Boolean word `w`. -/
def bernWeight (L v : Nat) : List Bool → Nat
  | [] => 1
  | true :: ws => v * bernWeight L v ws
  | false :: ws => (L - v) * bernWeight L v ws

/-- Tilted integer weight assigning extra factor `a` to `true` and `b` to `false` at positions
where `inS k = true`. -/
def tiltedWeight (L v a b : Nat) (inS : Nat → Bool) : Nat → List Bool → Nat
  | _, [] => 1
  | k, true :: ws => (if inS k then v * a else v) * tiltedWeight L v a b inS (k + 1) ws
  | k, false :: ws => (if inS k then (L - v) * b else L - v) * tiltedWeight L v a b inS (k + 1) ws

/-- Count of `true` bits in `w` at positions `k + j` satisfying `inS (k + j) = true`. -/
def countOnesIn (inS : Nat → Bool) : Nat → List Bool → Nat
  | _, [] => 0
  | k, true :: ws => (if inS k then 1 else 0) + countOnesIn inS (k + 1) ws
  | k, false :: ws => countOnesIn inS (k + 1) ws

/-- Count of `false` bits in `w` at positions `k + j` satisfying `inS (k + j) = true`. -/
def countZerosIn (inS : Nat → Bool) : Nat → List Bool → Nat
  | _, [] => 0
  | k, true :: ws => countZerosIn inS (k + 1) ws
  | k, false :: ws => (if inS k then 1 else 0) + countZerosIn inS (k + 1) ws

/-- Number of positions `j < n` where `inS (k + j) = true`. -/
def countIndIn (inS : Nat → Bool) (k n : Nat) : Nat :=
  ((List.range n).filter fun j => inS (k + j)).length

private theorem countIndIn_succ (inS : Nat → Bool) (k n : Nat) :
    countIndIn inS k (n + 1) = (if inS k then 1 else 0) + countIndIn inS (k + 1) n := by
  dsimp only [countIndIn]
  have hrange : List.range (n + 1) = 0 :: (List.range n).map (· + 1) :=
    List.ext_getElem (by simp) fun i _ _ => by cases i <;> simp
  have hf : (List.range n).filter ((fun j => inS (k + j)) ∘ (· + 1)) =
      (List.range n).filter (fun j => inS (k + 1 + j)) :=
    List.filter_congr fun j _ => by dsimp only [Function.comp_apply]; congr 1; omega
  rw [hrange, List.filter_cons, List.filter_map, Nat.add_zero, hf]
  cases hk : inS k
  · simp [List.length_map]
  · simp [List.length_map]; omega

private theorem countIndIn_le (inS : Nat → Bool) (k n : Nat) : countIndIn inS k n ≤ n := by
  dsimp only [countIndIn]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

private theorem countOnesIn_add_countZerosIn (inS : Nat → Bool) :
    ∀ (w : List Bool) (k : Nat),
      countOnesIn inS k w + countZerosIn inS k w = countIndIn inS k w.length
  | [], _ => by simp [countOnesIn, countZerosIn, countIndIn]
  | b :: ws, k => by
    rw [List.length_cons, countIndIn_succ]
    have ih := countOnesIn_add_countZerosIn inS ws (k + 1)
    cases b <;> simp only [countOnesIn, countZerosIn] <;> omega

private theorem tiltedWeight_eq_mul_pow (L v a b : Nat) (inS : Nat → Bool) :
    ∀ (w : List Bool) (k : Nat),
      tiltedWeight L v a b inS k w =
        bernWeight L v w * a ^ (countOnesIn inS k w) * b ^ (countZerosIn inS k w)
  | [], _ => by simp [tiltedWeight, bernWeight, countOnesIn, countZerosIn]
  | true :: ws, k => by
    dsimp only [tiltedWeight, bernWeight, countOnesIn, countZerosIn]
    rw [tiltedWeight_eq_mul_pow L v a b inS ws (k + 1)]
    cases hk : inS k
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_assoc]
    · simp only [↓reduceIte, Nat.add_comm 1, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]
  | false :: ws, k => by
    dsimp only [tiltedWeight, bernWeight, countOnesIn, countZerosIn]
    rw [tiltedWeight_eq_mul_pow L v a b inS ws (k + 1)]
    cases hk : inS k
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_assoc]
    · simp only [↓reduceIte, Nat.add_comm 1, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private theorem list_sum_map_mul (c : Nat) (l : List Nat) : (l.map (c * ·)).sum = c * l.sum := by
  induction l with | nil => simp | cons _ _ ih => simp [Nat.mul_add, ih]

/-- Total un-tilted integer weight over all `2 ^ n` words equals `L ^ n`. -/
theorem sum_bernWeight (L v : Nat) (hv : v ≤ L) :
    ∀ n : Nat, ((wordsOfLen n).map (bernWeight L v)).sum = L ^ n
  | 0 => by simp [wordsOfLen, bernWeight]
  | n + 1 => by
    simp only [wordsOfLen, List.map_append, List.sum_append, List.map_map]
    have hf : (wordsOfLen n).map (bernWeight L v ∘ (false :: ·)) =
        ((wordsOfLen n).map (bernWeight L v)).map ((L - v) * ·) := by rw [List.map_map]; rfl
    have ht : (wordsOfLen n).map (bernWeight L v ∘ (true :: ·)) =
        ((wordsOfLen n).map (bernWeight L v)).map (v * ·) := by rw [List.map_map]; rfl
    rw [hf, ht, list_sum_map_mul, list_sum_map_mul, sum_bernWeight L v hv n,
      ← Nat.add_mul, Nat.sub_add_cancel hv, Nat.pow_succ, Nat.mul_comm]

/-- Exact integer MGF identity over `wordsOfLen n`:
`∑_w tiltedWeight L v a b inS k w = (v * a + (L - v) * b) ^ c * L ^ (n - c)`
where `c = countIndIn inS k n`. -/
theorem sum_tiltedWeight (L v a b : Nat) (hv : v ≤ L) (inS : Nat → Bool) :
    ∀ (n k : Nat),
      ((wordsOfLen n).map (tiltedWeight L v a b inS k)).sum =
        (v * a + (L - v) * b) ^ (countIndIn inS k n) * L ^ (n - countIndIn inS k n)
  | 0, _ => by simp [wordsOfLen, tiltedWeight, countIndIn]
  | n + 1, k => by
    simp only [wordsOfLen, List.map_append, List.sum_append, List.map_map]
    have hf : (wordsOfLen n).map (tiltedWeight L v a b inS k ∘ (false :: ·)) =
        ((wordsOfLen n).map (tiltedWeight L v a b inS (k + 1))).map
          ((if inS k then (L - v) * b else L - v) * ·) := by rw [List.map_map]; rfl
    have ht : (wordsOfLen n).map (tiltedWeight L v a b inS k ∘ (true :: ·)) =
        ((wordsOfLen n).map (tiltedWeight L v a b inS (k + 1))).map
          ((if inS k then v * a else v) * ·) := by rw [List.map_map]; rfl
    rw [hf, ht, list_sum_map_mul, list_sum_map_mul, sum_tiltedWeight L v a b hv inS n (k + 1),
      ← Nat.add_mul, countIndIn_succ]
    have hle := countIndIn_le inS (k + 1) n
    cases hk : inS k
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; rw [Nat.sub_add_cancel hv]
      rw [show n + 1 - countIndIn inS (k + 1) n = (n - countIndIn inS (k + 1) n) + 1 by omega,
        Nat.pow_succ]
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    · simp only [↓reduceIte]
      rw [show n + 1 - (1 + countIndIn inS (k + 1) n) = n - countIndIn inS (k + 1) n by omega,
        Nat.add_comm 1, Nat.pow_succ, Nat.add_comm ((L - v) * b) (v * a)]
      simp only [Nat.mul_assoc, Nat.mul_comm]

/-- Column membership indicator of row `i` of a sparse matrix `A`. -/
def rowIndicator {M N L : Nat} (A : SparseMatrix M N L) (i : Fin M) (k : Nat) : Bool :=
  (List.finRange L).any fun x => decide ((A.row i x).val = k)

private theorem countIndIn_rowIndicator {M N L : Nat} (A : SparseMatrix M N L) (i : Fin M) :
    countIndIn (rowIndicator A i) 0 N = L := by
  dsimp only [countIndIn]
  have hfc : ((List.range N).filter fun j => rowIndicator A i (0 + j)) =
      ((List.range N).filter fun j => rowIndicator A i j) :=
    List.filter_congr fun j _ => by simp
  rw [hfc]
  by_cases hL0 : L = 0
  · subst hL0
    have hnil : ((List.range N).filter fun j => rowIndicator A i j) = [] := by
      rw [List.filter_eq_nil_iff]; intro j _; simp [rowIndicator]
    simp [hnil]
  · let S := (List.range N).filter fun j => rowIndicator A i j
    have h1 : L ≤ S.length := by
      have h := PNP.AC0ParityLowerBound.list_length_le_of_inj_mem (B := S)
        (fun x : Fin L => (A.row i x).val) (List.nodup_finRange L)
        (fun x _ => List.mem_filter.mpr ⟨List.mem_range.mpr (A.row i x).isLt,
          List.any_eq_true.mpr ⟨x, List.mem_finRange x, decide_eq_true rfl⟩⟩)
        (fun _ _ _ _ heq => A.row_inj i (Fin.ext heq))
      rwa [List.length_finRange] at h
    let pickX : Nat → Fin L := fun k =>
      ((List.finRange L).find? fun x => decide ((A.row i x).val = k)).getD ⟨0, by omega⟩
    have hmem : ∀ k ∈ S, (A.row i (pickX k)).val = k := by
      intro k hk
      obtain ⟨x, hx, hxk⟩ := List.any_eq_true.mp (List.mem_filter.mp hk).2
      cases hf : (List.finRange L).find? fun x => decide ((A.row i x).val = k) with
      | none => exact absurd rfl (hxk ▸ List.find?_eq_none.mp hf x hx)
      | some x' =>
        simp only [pickX, hf, Option.getD_some]
        have hp := List.find?_some hf
        exact of_decide_eq_true hp
    have h2 : S.length ≤ L := by
      have h := PNP.AC0ParityLowerBound.list_length_le_of_inj_mem pickX (List.nodup_range.filter _)
        (fun _ _ => List.mem_finRange _)
        (fun k₁ hk1 k₂ hk2 heq => by rw [← hmem k₁ hk1, ← hmem k₂ hk2, heq])
      rwa [List.length_finRange] at h
    dsimp only [S] at h1 h2; omega

private theorem countOnesIn_eq_hammingWeight {M N L : Nat} (A : SparseMatrix M N L) (i : Fin M)
    (w : List Bool) (hw : w.length = N) :
    countOnesIn (rowIndicator A i) 0 w = hammingWeight (A.restrict (wordAssignment (m := N) w) i) := by
  have haux : ∀ (u : List Bool) (k : Nat),
      countOnesIn (rowIndicator A i) k u =
        ((List.range u.length).filter fun j => rowIndicator A i (k + j) && u.getD j false).length := by
    intro u; induction u with
    | nil => intro _; simp [countOnesIn]
    | cons b bs ih =>
      intro k
      have hrange : List.range (bs.length + 1) = 0 :: (List.range bs.length).map (· + 1) :=
        List.ext_getElem (by simp) fun idx _ _ => by cases idx <;> simp
      have hf : (List.range bs.length).filter
          ((fun j => rowIndicator A i (k + j) && (b :: bs).getD j false) ∘ (· + 1)) =
          (List.range bs.length).filter fun j => rowIndicator A i (k + 1 + j) && bs.getD j false :=
        List.filter_congr fun j _ => by
          dsimp only [Function.comp_apply]
          rw [show k + (j + 1) = k + 1 + j by omega,
            show (b :: bs).getD (j + 1) false = bs.getD j false by simp [List.getD]]
      rw [List.length_cons, hrange, List.filter_cons, List.filter_map, hf, Nat.add_zero]
      have hget0 : (b :: bs).getD 0 false = b := rfl
      rw [hget0]
      cases b <;> cases hk : rowIndicator A i k
      · simp [countOnesIn, List.length_map, ih (k + 1)]
      · simp [countOnesIn, List.length_map, ih (k + 1)]
      · simp [countOnesIn, hk, List.length_map, ih (k + 1)]
      · simp [countOnesIn, hk, List.length_map, ih (k + 1)]; omega
  rw [haux w 0, hw]
  have hfc : ((List.range N).filter fun j => rowIndicator A i (0 + j) && w.getD j false) =
      ((List.range N).filter fun j => rowIndicator A i j && w.getD j false) :=
    List.filter_congr fun j _ => by simp
  rw [hfc]
  let S := (List.range N).filter fun j => rowIndicator A i j && w.getD j false
  let T := (List.finRange L).filter fun x => A.restrict (wordAssignment (m := N) w) i x
  have hget_eq : ∀ x : Fin L,
      A.restrict (wordAssignment (m := N) w) i x = w.getD (A.row i x).val false := fun x => by
    simp [SparseMatrix.restrict, wordAssignment, OracleCircuit.lookup, List.getD_eq_getElem?_getD]
  have h1 : T.length ≤ S.length :=
    PNP.AC0ParityLowerBound.list_length_le_of_inj_mem (fun x : Fin L => (A.row i x).val)
      ((List.nodup_finRange L).filter _)
      (fun x hx => by
        dsimp only [S]
        refine List.mem_filter.mpr ⟨List.mem_range.mpr (A.row i x).isLt, ?_⟩
        have ht := (List.mem_filter.mp hx).2; rw [hget_eq] at ht
        rw [Bool.and_eq_true]
        exact ⟨List.any_eq_true.mpr ⟨x, List.mem_finRange x, decide_eq_true rfl⟩, ht⟩)
      (fun _ _ _ _ heq => A.row_inj i (Fin.ext heq))
  have h2 : S.length ≤ T.length := by
    by_cases hS0 : S = []
    · simp [hS0]
    · have hLpos : 0 < L := by
        obtain ⟨_, hk⟩ := List.exists_mem_of_ne_nil S hS0
        obtain ⟨x, _, _⟩ := List.any_eq_true.mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hk).2).1
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
      let pickX : Nat → Fin L := fun k =>
        ((List.finRange L).find? fun x => decide ((A.row i x).val = k)).getD ⟨0, hLpos⟩
      have hspec : ∀ k ∈ S, (A.row i (pickX k)).val = k := by
        intro k hk
        obtain ⟨x, hx, hxk⟩ := List.any_eq_true.mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hk).2).1
        cases hf : (List.finRange L).find? fun x => decide ((A.row i x).val = k) with
        | none => exact absurd rfl (hxk ▸ List.find?_eq_none.mp hf x hx)
        | some x' =>
          simp only [pickX, hf, Option.getD_some]
          have hp := List.find?_some hf
          exact of_decide_eq_true hp
      exact PNP.AC0ParityLowerBound.list_length_le_of_inj_mem pickX (List.nodup_range.filter _)
        (fun k hk => List.mem_filter.mpr ⟨List.mem_finRange _, by
          rw [hget_eq, hspec k hk]; exact ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hk).2).2⟩)
        (fun k₁ hk1 k₂ hk2 heq => by rw [← hspec k₁ hk1, ← hspec k₂ hk2, heq])
  dsimp only [hammingWeight, S, T] at h1 h2 ⊢; omega

private theorem sum_filter_le_sum {α : Type} (f : α → Nat) (p : α → Bool) (l : List α) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p x <;> simp <;> omega

private theorem sum_filter_disj_le {α : Type} (f : α → Nat) (p q : α → Bool) (l : List α) :
    ((l.filter fun x => p x || q x).map f).sum ≤
      ((l.filter p).map f).sum + ((l.filter q).map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x <;> cases q x <;> simp <;> omega

private theorem sum_filter_any_le {α β : Type} (f : α → Nat) (p : β → α → Bool)
    (bs : List β) (l : List α) :
    ((l.filter fun x => bs.any fun b => p b x).map f).sum ≤
      (bs.map fun b => ((l.filter (p b)).map f).sum).sum := by
  induction bs with
  | nil =>
    have hf : l.filter (fun _ => false) = [] := by rw [List.filter_eq_nil_iff]; intro _ _; simp
    simp [hf]
  | cons b bs ih =>
    have h1 := sum_filter_disj_le f (p b) (fun x => bs.any fun b' => p b' x) l
    simp only [List.any_cons, List.map_cons, List.sum_cons] at h1 ⊢; omega

private theorem sum_map_le_mul {α : Type} (f g : α → Nat) (c : Nat) (l : List α)
    (h : ∀ x ∈ l, c * f x ≤ g x) : c * (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem sum_map_const_bound {α : Type} (f : α → Nat) (B : Nat) (l : List α)
    (h : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := h x List.mem_cons_self; have hxs := ih fun y hy => h y (List.mem_cons_of_mem x hy); omega

private theorem chernoff_row_cancel {L N v s K C S_bad B_fac T_tilt : Nat}
    (hs : 1 ≤ s) (hLN : L ≤ N)
    (hmarkov : C * S_bad ≤ T_tilt ^ L * L ^ (N - L))
    (hfac : B_fac * T_tilt ^ L ≤ L ^ L * s ^ (L + v))
    (hcoef : 2 ^ K * s ^ (L + v) ≤ B_fac * C) :
    2 ^ K * S_bad ≤ L ^ N := by
  have h1 : B_fac * (C * S_bad) ≤ L ^ N * s ^ (L + v) := by
    calc B_fac * (C * S_bad) ≤ B_fac * (T_tilt ^ L * L ^ (N - L)) := Nat.mul_le_mul_left _ hmarkov
      _ = (B_fac * T_tilt ^ L) * L ^ (N - L) := (Nat.mul_assoc _ _ _).symm
      _ ≤ (L ^ L * s ^ (L + v)) * L ^ (N - L) := Nat.mul_le_mul_right _ hfac
      _ = L ^ N * s ^ (L + v) := by rw [Nat.mul_right_comm, ← Nat.pow_add, Nat.add_sub_cancel' hLN]
  have h2 : (2 ^ K * S_bad) * s ^ (L + v) ≤ L ^ N * s ^ (L + v) := by
    calc (2 ^ K * S_bad) * s ^ (L + v) = 2 ^ K * s ^ (L + v) * S_bad := by ac_rfl
      _ ≤ (B_fac * C) * S_bad := Nat.mul_le_mul_right _ hcoef
      _ = B_fac * (C * S_bad) := Nat.mul_assoc _ _ _
      _ ≤ L ^ N * s ^ (L + v) := h1
  exact Nat.le_of_mul_le_mul_right h2 (Nat.pow_pos (by omega))

/-- **Khaniki (CCC '22, Lemma 8 — Pure-`Nat` Multiplicative Chernoff Seed Existence):**
Given an `M × N` `L`-sparse matrix `A` and parameters `v, Δ` with `1 ≤ v`, `4 ≤ Δ`, `Δ ≤ v`, and
`v + Δ ≤ L`, whenever `2 * M < 2 ^ (Δ ^ 2 / (24 * v))`, there exists a seed `α : Fin N → Bool`
whose restriction to every row `i : Fin M` has Hamming weight in `[v - Δ, v + Δ]`. -/
theorem khaniki_lemma8_chernoff_seed {M N L : Nat} (A : SparseMatrix M N L)
    (v Δ : Nat) (hv : 1 ≤ v) (hΔ4 : 4 ≤ Δ) (hΔv : Δ ≤ v) (hvΔL : v + Δ ≤ L)
    (hM : 2 * M < 2 ^ (Δ ^ 2 / (24 * v))) :
    ∃ α : Fin N → Bool, ∀ i : Fin M,
      v ≤ hammingWeight (A.restrict α i) + Δ ∧ hammingWeight (A.restrict α i) ≤ v + Δ := by
  have hL : 1 ≤ L := by omega
  have hvL : v ≤ L := by omega
  let m := Δ / 2
  let q := v / m + 1
  let s := 2 * q
  have hq : 1 ≤ q := Nat.succ_pos _
  have hs2 : 2 ≤ s := by dsimp only [s]; omega
  have hum : v ≤ m * q := by
    have hdiv := Nat.div_add_mod v m
    have hmod := Nat.mod_lt v (by dsimp only [m]; omega : 0 < m)
    dsimp only [q]; rw [Nat.mul_add, Nat.mul_one]; omega
  let K := Δ ^ 2 / (24 * v)
  have hKs : K * s ≤ Δ - m := by
    have h3m : 2 * Δ ≤ 5 * m := by dsimp only [m]; omega
    have hsq_le : m * s ≤ 2 * v + 2 * m := by
      have hdm : m * (v / m) ≤ v := Nat.mul_div_le v m
      dsimp only [s, q]; rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_left_comm m 2]; omega
    have hΔs : Δ * s ≤ 12 * v := by
      have h1 : 2 * Δ * s ≤ 5 * m * s := Nat.mul_le_mul_right s h3m
      have h2Δ : 2 * Δ * s = 2 * (Δ * s) := Nat.mul_assoc 2 Δ s
      have h2 : 5 * m * s = 5 * (m * s) := Nat.mul_assoc 5 m s
      have h3 : 5 * (2 * v + 2 * m) ≤ 24 * v := by dsimp only [m]; omega
      omega
    have hK_mul : K * (24 * v) ≤ Δ * Δ := by
      dsimp only [K]; rw [Nat.pow_two, Nat.mul_comm]; exact Nat.mul_div_le (Δ * Δ) (24 * v)
    have h1 : K * s * (24 * v) ≤ Δ * (12 * v) := by
      calc K * s * (24 * v) = K * (24 * v) * s := by ac_rfl
        _ ≤ Δ * Δ * s := Nat.mul_le_mul_right s hK_mul
        _ = Δ * (Δ * s) := Nat.mul_assoc _ _ _
        _ ≤ Δ * (12 * v) := Nat.mul_le_mul_left Δ hΔs
    have h2 : K * s * 2 * (12 * v) ≤ Δ * (12 * v) := by
      have heq : K * s * (24 * v) = K * s * 2 * (12 * v) := by
        rw [show 24 * v = 2 * (12 * v) by omega, ← Nat.mul_assoc]
      rwa [← heq]
    have h3 := Nat.le_of_mul_le_mul_right h2 (by omega : 0 < 12 * v)
    dsimp only [m]; omega
  have hdiff_sq : (s - 1) * (s + 1) = s ^ 2 - 1 := by
    rw [Nat.pow_two, Nat.mul_add, Nat.mul_one]
    have h1 : (s - 1) * s + s = s * s := by
      conv_rhs => arg 1; rw [show s = (s - 1) + 1 by omega]
      rw [Nat.add_mul, Nat.one_mul]
    omega
  let upperBad (i : Fin M) (w : List Bool) : Bool :=
    decide (v + Δ < hammingWeight (A.restrict (wordAssignment (m := N) w) i))
  let lowerBad (i : Fin M) (w : List Bool) : Bool :=
    decide (hammingWeight (A.restrict (wordAssignment (m := N) w) i) + Δ < v)
  have hrow_upper : ∀ i : Fin M,
      2 ^ K * (((wordsOfLen N).filter (upperBad i)).map (bernWeight L v)).sum ≤ L ^ N := by
    intro i
    let inS := rowIndicator A i
    have hc : countIndIn inS 0 N = L := countIndIn_rowIndicator A i
    have hL_le_N : L ≤ N := by rw [← hc]; exact countIndIn_le inS 0 N
    have hmgf := sum_tiltedWeight L v (s + 1) s hvL inS N 0
    rw [hc, show v * (s + 1) + (L - v) * s = L * s + v by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm, ← Nat.add_mul, Nat.add_sub_cancel' hvL]] at hmgf
    refine chernoff_row_cancel (C := (s + 1) ^ (v + Δ) * s ^ (L - (v + Δ)))
      (by omega) hL_le_N ?_ (chernoff_upper_factor_le hL hv hs2) ?_
    · have h1 := sum_map_le_mul (bernWeight L v) (tiltedWeight L v (s + 1) s inS 0)
        ((s + 1) ^ (v + Δ) * s ^ (L - (v + Δ))) ((wordsOfLen N).filter (upperBad i)) fun w hw => by
        have hwf := List.mem_filter.mp hw
        have hwl := (mem_wordsOfLen_iff N w).mp hwf.1
        have hgt : v + Δ < hammingWeight (A.restrict (wordAssignment (m := N) w) i) := of_decide_eq_true hwf.2
        rw [tiltedWeight_eq_mul_pow]
        have h1s : countOnesIn inS 0 w = hammingWeight (A.restrict (wordAssignment (m := N) w) i) :=
          countOnesIn_eq_hammingWeight A i w hwl
        have h01 := countOnesIn_add_countZerosIn inS w 0; rw [hwl, hc] at h01
        have hd1 : countOnesIn inS 0 w = (v + Δ) + (countOnesIn inS 0 w - (v + Δ)) := by omega
        have hd2 : L - (v + Δ) = countZerosIn inS 0 w + (countOnesIn inS 0 w - (v + Δ)) := by omega
        have hmono : (s + 1) ^ (v + Δ) * s ^ (L - (v + Δ)) ≤
            (s + 1) ^ countOnesIn inS 0 w * s ^ countZerosIn inS 0 w := by
          conv_rhs => arg 1; rw [hd1, Nat.pow_add]
          conv_lhs => arg 2; rw [hd2, Nat.pow_add]
          calc (s + 1) ^ (v + Δ) * (s ^ countZerosIn inS 0 w * s ^ (countOnesIn inS 0 w - (v + Δ)))
              ≤ (s + 1) ^ (v + Δ) * (s ^ countZerosIn inS 0 w *
                  (s + 1) ^ (countOnesIn inS 0 w - (v + Δ))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ s) _))
            _ = (s + 1) ^ (v + Δ) * (s + 1) ^ (countOnesIn inS 0 w - (v + Δ)) *
                  s ^ countZerosIn inS 0 w := by ac_rfl
        calc (s + 1) ^ (v + Δ) * s ^ (L - (v + Δ)) * bernWeight L v w
            ≤ (s + 1) ^ countOnesIn inS 0 w * s ^ countZerosIn inS 0 w * bernWeight L v w :=
              Nat.mul_le_mul_right _ hmono
          _ = bernWeight L v w * (s + 1) ^ countOnesIn inS 0 w * s ^ countZerosIn inS 0 w := by ac_rfl
      exact Nat.le_trans h1 (hmgf ▸ sum_filter_le_sum (tiltedWeight L v (s + 1) s inS 0) (upperBad i) _)
    · have hamp := chernoff_tail_amplification hq (Nat.le_refl s) hum (by dsimp only [m]; omega) hKs
      have hsq : (s - 1) ^ v * (s + 1) ^ (v + Δ) = (s + 1) ^ Δ * (s ^ 2 - 1) ^ v := by
        rw [Nat.pow_add, Nat.mul_comm ((s + 1) ^ v), ← Nat.mul_assoc,
          Nat.mul_right_comm ((s - 1) ^ v), ← Nat.mul_pow, hdiff_sq, Nat.mul_comm]
      rw [show L + v = (2 * v + Δ) + (L - (v + Δ)) by omega, Nat.pow_add, ← Nat.mul_assoc,
        ← Nat.mul_assoc, hsq]
      exact Nat.mul_le_mul_right _ hamp
  have hrow_lower : ∀ i : Fin M,
      2 ^ K * (((wordsOfLen N).filter (lowerBad i)).map (bernWeight L v)).sum ≤ L ^ N := by
    intro i
    let inS := rowIndicator A i
    have hc : countIndIn inS 0 N = L := countIndIn_rowIndicator A i
    have hL_le_N : L ≤ N := by rw [← hc]; exact countIndIn_le inS 0 N
    have hmgf := sum_tiltedWeight L v (s - 1) s hvL inS N 0
    have hlin_sum : v * (s - 1) + (L - v) * s = L * s - v := by
      have h1 : v * (s - 1) + v = v * s := by
        conv_rhs => arg 2; rw [show s = (s - 1) + 1 by omega]
        rw [Nat.mul_add, Nat.mul_one]
      have h2 : v * s + (L - v) * s = L * s := by rw [← Nat.add_mul, Nat.add_sub_cancel' hvL]
      omega
    rw [hc, hlin_sum] at hmgf
    refine chernoff_row_cancel (C := (s - 1) ^ (v - Δ) * s ^ (L - (v - Δ)))
      (by omega) hL_le_N ?_ (chernoff_lower_factor_le hL hv hvL hs2) ?_
    · have h1 := sum_map_le_mul (bernWeight L v) (tiltedWeight L v (s - 1) s inS 0)
        ((s - 1) ^ (v - Δ) * s ^ (L - (v - Δ))) ((wordsOfLen N).filter (lowerBad i)) fun w hw => by
        have hwf := List.mem_filter.mp hw
        have hwl := (mem_wordsOfLen_iff N w).mp hwf.1
        have hlt : hammingWeight (A.restrict (wordAssignment (m := N) w) i) + Δ < v := of_decide_eq_true hwf.2
        rw [tiltedWeight_eq_mul_pow]
        have h1s : countOnesIn inS 0 w = hammingWeight (A.restrict (wordAssignment (m := N) w) i) :=
          countOnesIn_eq_hammingWeight A i w hwl
        have h01 := countOnesIn_add_countZerosIn inS w 0; rw [hwl, hc] at h01
        have hd1 : v - Δ = countOnesIn inS 0 w + ((v - Δ) - countOnesIn inS 0 w) := by omega
        have hd2 : countZerosIn inS 0 w = (L - (v - Δ)) + ((v - Δ) - countOnesIn inS 0 w) := by omega
        have hmono : (s - 1) ^ (v - Δ) * s ^ (L - (v - Δ)) ≤
            (s - 1) ^ countOnesIn inS 0 w * s ^ countZerosIn inS 0 w := by
          conv_lhs => arg 1; rw [hd1, Nat.pow_add]
          conv_rhs => arg 2; rw [hd2, Nat.pow_add]
          calc (s - 1) ^ countOnesIn inS 0 w * (s - 1) ^ ((v - Δ) - countOnesIn inS 0 w) *
                  s ^ (L - (v - Δ))
              ≤ (s - 1) ^ countOnesIn inS 0 w * s ^ ((v - Δ) - countOnesIn inS 0 w) *
                  s ^ (L - (v - Δ)) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le s 1) _))
            _ = (s - 1) ^ countOnesIn inS 0 w *
                  (s ^ (L - (v - Δ)) * s ^ ((v - Δ) - countOnesIn inS 0 w)) := by ac_rfl
        calc (s - 1) ^ (v - Δ) * s ^ (L - (v - Δ)) * bernWeight L v w
            ≤ (s - 1) ^ countOnesIn inS 0 w * s ^ countZerosIn inS 0 w * bernWeight L v w :=
              Nat.mul_le_mul_right _ hmono
          _ = bernWeight L v w * (s - 1) ^ countOnesIn inS 0 w * s ^ countZerosIn inS 0 w := by ac_rfl
      exact Nat.le_trans h1 (hmgf ▸ sum_filter_le_sum (tiltedWeight L v (s - 1) s inS 0) (lowerBad i) _)
    · have hamp := chernoff_tail_amplification hq (Nat.le_refl s) (u := v - Δ) (by omega)
        (by dsimp only [m]; omega) hKs
      have hsq : (s + 1) ^ v * (s - 1) ^ (v - Δ) = (s + 1) ^ Δ * (s ^ 2 - 1) ^ (v - Δ) := by
        conv_lhs => arg 1; rw [show v = Δ + (v - Δ) by omega, Nat.pow_add]
        rw [Nat.mul_assoc, ← Nat.mul_pow, Nat.mul_comm (s + 1) (s - 1), hdiff_sq]
      rw [show L + v = (2 * (v - Δ) + Δ) + (L - (v - Δ)) by omega, Nat.pow_add, ← Nat.mul_assoc,
        ← Nat.mul_assoc, hsq]
      exact Nat.mul_le_mul_right _ hamp
  let anyBad (w : List Bool) : Bool := (List.finRange M).any fun i => upperBad i w || lowerBad i w
  have hbad_sum : 2 ^ K * (((wordsOfLen N).filter anyBad).map (bernWeight L v)).sum ≤ (2 * M) * L ^ N := by
    have hu0 := Nat.mul_le_mul_left (2 ^ K)
      (sum_filter_any_le (bernWeight L v) (fun i w => upperBad i w || lowerBad i w) (List.finRange M) (wordsOfLen N))
    have hu : 2 ^ K * (((wordsOfLen N).filter anyBad).map (bernWeight L v)).sum ≤
        ((List.finRange M).map ((2 ^ K * ·) ∘ fun i =>
          (((wordsOfLen N).filter fun w => upperBad i w || lowerBad i w).map (bernWeight L v)).sum)).sum := by
      rw [← List.map_map, list_sum_map_mul]; exact hu0
    have hbound : ((List.finRange M).map ((2 ^ K * ·) ∘ fun i =>
        (((wordsOfLen N).filter fun w => upperBad i w || lowerBad i w).map (bernWeight L v)).sum)).sum ≤
        M * (2 * L ^ N) := by
      have h := sum_map_const_bound
        ((2 ^ K * ·) ∘ fun i =>
          (((wordsOfLen N).filter fun w => upperBad i w || lowerBad i w).map (bernWeight L v)).sum)
        (2 * L ^ N) (List.finRange M) fun i _ => by
          dsimp only [Function.comp_apply]
          have h3 := Nat.mul_le_mul_left (2 ^ K)
            (sum_filter_disj_le (bernWeight L v) (upperBad i) (lowerBad i) (wordsOfLen N))
          rw [Nat.mul_add] at h3; have h1 := hrow_upper i; have h2 := hrow_lower i; omega
      rwa [List.length_finRange] at h
    calc 2 ^ K * (((wordsOfLen N).filter anyBad).map (bernWeight L v)).sum
        ≤ M * (2 * L ^ N) := Nat.le_trans hu hbound
      _ = (2 * M) * L ^ N := by ac_rfl
  have hex_good : ∃ w ∈ wordsOfLen N, anyBad w = false := by
    by_contra hno
    have hall : (wordsOfLen N).filter anyBad = wordsOfLen N := by
      rw [List.filter_eq_self]; intro w hw
      cases hb : anyBad w with | true => rfl | false => exact False.elim (hno ⟨w, hw, hb⟩)
    rw [hall, sum_bernWeight L v hvL N] at hbad_sum
    have hlt := Nat.mul_lt_mul_of_pos_right hM (Nat.pow_pos (by omega) : 0 < L ^ N)
    dsimp only [K] at hbad_sum; omega
  obtain ⟨w, _, hgood⟩ := hex_good
  refine ⟨wordAssignment (m := N) w, fun i => ?_⟩
  have hni : (upperBad i w || lowerBad i w) = false := by
    cases h : upperBad i w || lowerBad i w with
    | false => rfl
    | true =>
      have hany : anyBad w = true := List.any_eq_true.mpr ⟨i, List.mem_finRange i, h⟩
      rw [hany] at hgood; cases hgood
  have h1 := of_decide_eq_false (by cases h : upperBad i w <;> simp [h] at hni ⊢ : upperBad i w = false)
  have h2 := of_decide_eq_false (by cases h : lowerBad i w <;> simp [h] at hni ⊢ : lowerBad i w = false)
  omega

/-- **Khaniki Lemma 8 Instantiated at `Δ = ⌊v ^ (2/3)⌋` (`natRoot 3 (v ^ 2)`):**
For `v ≥ 64`, `v + natRoot 3 (v ^ 2) ≤ L`, and `2 * M < 2 ^ (natRoot 3 v / 48)`, there exists
`α : Fin N → Bool` with `∀ i, |#₁(α|_{J_i(A)}) - v| ≤ natRoot 3 (v ^ 2)`. -/
theorem khaniki_lemma8_v_two_thirds {M N L : Nat} (A : SparseMatrix M N L)
    (v : Nat) (hv64 : 64 ≤ v) (hvΔL : v + natRoot 3 (v ^ 2) ≤ L)
    (hM : 2 * M < 2 ^ (natRoot 3 v / 48)) :
    ∃ α : Fin N → Bool, ∀ i : Fin M,
      v ≤ hammingWeight (A.restrict α i) + natRoot 3 (v ^ 2) ∧
      hammingWeight (A.restrict α i) ≤ v + natRoot 3 (v ^ 2) := by
  let r := natRoot 3 v
  let Δ := natRoot 3 (v ^ 2)
  have hr4 : 4 ≤ r := natRoot_ge_of_pow_le (by decide) (by omega : 4 ^ 3 ≤ v)
  have hr3_le : r ^ 3 ≤ v := natRoot_pow_le 3 v (by decide)
  have hv_lt : v < (r + 1) ^ 3 := lt_succ_natRoot_pow 3 v (by decide)
  have hr2_le_Δ : r ^ 2 ≤ Δ := by
    apply natRoot_ge_of_pow_le (by decide)
    calc (r ^ 2) ^ 3 = (r ^ 3) ^ 2 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
      _ ≤ v ^ 2 := Nat.pow_le_pow_left hr3_le 2
  have hΔ4 : 4 ≤ Δ := by
    have := Nat.le_trans (by decide : 16 ≤ 4 ^ 2) (Nat.pow_le_pow_left hr4 2); omega
  have hΔv : Δ ≤ v := by
    have hΔ3 : Δ ^ 3 ≤ v ^ 2 := natRoot_pow_le 3 (v ^ 2) (by decide)
    by_contra hgt
    have h1 := Nat.pow_lt_pow_left (by omega : v < Δ) (by decide : 3 ≠ 0)
    have h2 := Nat.pow_le_pow_right (by omega : 0 < v) (by decide : 2 ≤ 3); omega
  have hexp_le : r / 48 ≤ Δ ^ 2 / (24 * v) := by
    have hv_le_2r3 : v ≤ 2 * r ^ 3 := by
      have hcube : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by
        have h2 : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one, h2, Nat.mul_add, Nat.mul_one,
          Nat.add_mul, Nat.add_mul, Nat.one_mul]
        have hr2 : r ^ 2 = r * r := Nat.pow_two r
        have hr3 : r ^ 3 = r * r * r := by rw [Nat.pow_succ, Nat.pow_two]
        have h2rr : 2 * r * r = 2 * (r * r) := Nat.mul_assoc 2 r r
        omega
      have h4r2 : 4 * r ^ 2 ≤ r ^ 3 := by
        rw [Nat.pow_succ r 2, Nat.mul_comm (r ^ 2) r]; exact Nat.mul_le_mul_right (r ^ 2) hr4
      have h3r : 3 * r + 1 ≤ r ^ 2 := by
        have : 4 * r ≤ r ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right r hr4
        omega
      omega
    have hΔ2_ge : r ^ 4 ≤ Δ ^ 2 := by
      calc r ^ 4 = (r ^ 2) ^ 2 := by rw [← Nat.pow_mul]
        _ ≤ Δ ^ 2 := Nat.pow_le_pow_left hr2_le_Δ 2
    have hmul : (r / 48) * (24 * v) ≤ Δ ^ 2 := by
      have h1 : (r / 48) * 48 ≤ r := by rw [Nat.mul_comm]; exact Nat.mul_div_le r 48
      have h2 : (r / 48) * (24 * v) ≤ ((r / 48) * 48) * r ^ 3 := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
      have h4 : ((r / 48) * 48) * r ^ 3 ≤ r ^ 4 := by
        rw [Nat.pow_succ r 3, Nat.mul_comm (r ^ 3) r]; exact Nat.mul_le_mul_right _ h1
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  exact khaniki_lemma8_chernoff_seed A v Δ (by omega) hΔ4 hΔv hvΔL
    (Nat.lt_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) hexp_le))

/-- **Khaniki (CCC '22, Lemma 9 — Concentrated Row Weights `γ` & Sorting Permutations `ω`):**
From any concentrated seed `α` satisfying Lemma 8 (`∀ i, |#₁(α|_{J_i(A)}) - v| ≤ Δ`), construct
explicit row weights `γ : Fin M → Nat` and row sorting bijections `ω : Fin M → UnivBijection (Fin L)`
such that `∀ i j, A.restrict α i ((ω i).toFun j) = onesPrefix L (γ i) j`. -/
def khaniki_lemma9_row_weights_and_perms {M N L : Nat} (A : SparseMatrix M N L)
    (v Δ : Nat) (α : Fin N → Bool)
    (hα : ∀ i : Fin M, v ≤ hammingWeight (A.restrict α i) + Δ ∧
      hammingWeight (A.restrict α i) ≤ v + Δ) :
    { p : (Fin M → Nat) × (Fin M → UnivBijection (Fin L)) //
      (∀ i : Fin M, p.1 i = hammingWeight (A.restrict α i)) ∧
      (∀ i : Fin M, v ≤ p.1 i + Δ ∧ p.1 i ≤ v + Δ) ∧
      (∀ i : Fin M, ∀ j : Fin L,
        A.restrict α i ((p.2 i).toFun j) = onesPrefix L (p.1 i) j) } :=
  ⟨(fun i => hammingWeight (A.restrict α i), fun i => sortBitsBijection (A.restrict α i)),
    fun _ => rfl, hα, fun i j => sortBitsBijection_pullback (A.restrict α i) j⟩

/-! ### Depth and Size Bounds for `pwRelTranslate` -/

/-- Uniform size ceiling function for `pwRelTranslate` over universe size `L`:
`RelFormula.pwSizeBound L φ` upper-bounds `(pwRelTranslate inVar relVar φ env).size` independently
of `inVar`, `relVar`, and `env`. -/
def RelFormula.pwSizeBound (L : Nat) {sig : List Nat} : {fv : Nat} → RelFormula sig fv → Nat
  | _, .eq _ _ | _, .input _ | _, .rel _ _ => 1
  | _, .neg φ => 1 + φ.pwSizeBound L
  | _, .conj φ ψ | _, .disj φ ψ => 1 + φ.pwSizeBound L + ψ.pwSizeBound L
  | _, .all φ | _, .ex φ => 1 + L * φ.pwSizeBound L

/-- Every `pwRelTranslate inVar relVar φ env` has `AC02Formula.depth ≤ φ.depth`. -/
theorem pwRelTranslate_depth_le {sig : List Nat} {L totalVars : Nat}
    (inVar : Fin L → Fin totalVars)
    (relVar : (r : Fin sig.length) → (Fin sig[r] → Fin L) → Fin totalVars) :
    ∀ {fv : Nat} (φ : RelFormula sig fv) (env : Fin fv → Fin L),
      (pwRelTranslate inVar relVar φ env).depth ≤ φ.depth
  | _, .eq _ _, _ | _, .input _, _ | _, .rel _ _, _ => Nat.le_refl 0
  | _, .neg φ, env => Nat.le_trans (pwRelTranslate_depth_le inVar relVar φ env) (Nat.le_succ _)
  | _, .conj φ ψ, env | _, .disj φ ψ, env => by
    dsimp only [pwRelTranslate, AC02Formula.depth, AC02Formula.depth.maxDepth, RelFormula.depth]
    have h1 := pwRelTranslate_depth_le inVar relVar φ env
    have h2 := pwRelTranslate_depth_le inVar relVar ψ env
    omega
  | _, .all φ, env | _, .ex φ, env => by
    dsimp only [pwRelTranslate, AC02Formula.depth, RelFormula.depth]
    have hmax := maxDepth_le_of_all
      ((List.finRange L).map fun u => pwRelTranslate inVar relVar φ (extendEnv env u)) φ.depth
      fun f hf => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf; exact pwRelTranslate_depth_le inVar relVar φ _
    omega

private theorem sumSize_le_mul_of_all {m : Nat} (fs : List (AC02Formula m)) (B : Nat)
    (h : ∀ f ∈ fs, f.size ≤ B) : AC02Formula.size.sumSize fs ≤ fs.length * B := by
  induction fs with
  | nil => simp [AC02Formula.size.sumSize]
  | cons f fs ih =>
    dsimp only [AC02Formula.size.sumSize]; rw [List.length_cons, Nat.succ_mul]
    have hf := h f List.mem_cons_self; have hfs := ih fun g hg => h g (List.mem_cons_of_mem f hg); omega

/-- Every `pwRelTranslate inVar relVar φ env` has `AC02Formula.size ≤ φ.pwSizeBound L`. -/
theorem pwRelTranslate_size_le {sig : List Nat} {L totalVars : Nat}
    (inVar : Fin L → Fin totalVars)
    (relVar : (r : Fin sig.length) → (Fin sig[r] → Fin L) → Fin totalVars) :
    ∀ {fv : Nat} (φ : RelFormula sig fv) (env : Fin fv → Fin L),
      (pwRelTranslate inVar relVar φ env).size ≤ φ.pwSizeBound L
  | _, .eq _ _, _ | _, .input _, _ | _, .rel _ _, _ => Nat.le_refl 1
  | _, .neg φ, env => by
    dsimp only [pwRelTranslate, AC02Formula.size, RelFormula.pwSizeBound]
    have h := pwRelTranslate_size_le inVar relVar φ env; omega
  | _, .conj φ ψ, env | _, .disj φ ψ, env => by
    dsimp only [pwRelTranslate, AC02Formula.size, AC02Formula.size.sumSize, RelFormula.pwSizeBound]
    have h1 := pwRelTranslate_size_le inVar relVar φ env
    have h2 := pwRelTranslate_size_le inVar relVar ψ env; omega
  | _, .all φ, env | _, .ex φ, env => by
    dsimp only [pwRelTranslate, AC02Formula.size, RelFormula.pwSizeBound]
    have hsum := sumSize_le_mul_of_all
      ((List.finRange L).map fun u => pwRelTranslate inVar relVar φ (extendEnv env u))
      (φ.pwSizeBound L) fun f hf => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf; exact pwRelTranslate_size_le inVar relVar φ _
    rw [List.length_map, List.length_finRange] at hsum; omega

/-- Polynomial-in-`L` upper bound on `RelFormula.pwSizeBound L φ`: there exist constants `C, e`
(depending only on `φ`) such that `φ.pwSizeBound L ≤ C * (L + 1) ^ e` for all `L`. -/
theorem relFormula_pwSizeBound_poly {sig : List Nat} :
    ∀ {fv : Nat} (φ : RelFormula sig fv),
      ∃ C e : Nat, 1 ≤ C ∧ ∀ L : Nat, φ.pwSizeBound L ≤ C * (L + 1) ^ e
  | _, .eq _ _ | _, .input _ | _, .rel _ _ =>
      ⟨1, 0, Nat.le_refl 1, fun _ => by simp [RelFormula.pwSizeBound]⟩
  | _, .neg φ => by
    obtain ⟨C, e, _, h⟩ := relFormula_pwSizeBound_poly φ
    refine ⟨C + 1, e, by omega, fun L => ?_⟩
    dsimp only [RelFormula.pwSizeBound]; have h1 := h L
    have hpos : 1 ≤ (L + 1) ^ e := Nat.pow_pos (Nat.succ_pos L); rw [Nat.add_mul, Nat.one_mul]; omega
  | _, .conj φ ψ | _, .disj φ ψ => by
    obtain ⟨C₁, e₁, _, h1⟩ := relFormula_pwSizeBound_poly φ
    obtain ⟨C₂, e₂, _, h2⟩ := relFormula_pwSizeBound_poly ψ
    refine ⟨C₁ + C₂ + 1, max e₁ e₂, by omega, fun L => ?_⟩
    dsimp only [RelFormula.pwSizeBound]
    have ha := Nat.le_trans (h1 L)
      (Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_right (by omega : 0 < L + 1) (Nat.le_max_left e₁ e₂)))
    have hb := Nat.le_trans (h2 L)
      (Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_right (by omega : 0 < L + 1) (Nat.le_max_right e₁ e₂)))
    have hpos : 1 ≤ (L + 1) ^ max e₁ e₂ := Nat.pow_pos (by omega); rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | _, .all φ | _, .ex φ => by
    obtain ⟨C, e, _, h⟩ := relFormula_pwSizeBound_poly φ
    refine ⟨C + 1, e + 1, by omega, fun L => ?_⟩
    dsimp only [RelFormula.pwSizeBound]
    have h1 : L * φ.pwSizeBound L ≤ C * (L + 1) ^ (e + 1) := by
      calc L * φ.pwSizeBound L ≤ (L + 1) * (C * (L + 1) ^ e) := Nat.mul_le_mul (Nat.le_succ L) (h L)
        _ = C * (L + 1) ^ (e + 1) := by rw [Nat.pow_succ]; ac_rfl
    have hpos : 1 ≤ (L + 1) ^ (e + 1) := Nat.pow_pos (Nat.succ_pos L); rw [Nat.add_mul, Nat.one_mul]; omega

end PNP.Khaniki22V10NonstandardNWCore
