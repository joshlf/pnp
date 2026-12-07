/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Low-Degree Extensions, Line Self-Correction, and Worst-Case-to-Average-Case Reduction

This module formalizes the algebraic core of Babai, Fortnow, Nisan, and Wigderson,
*BPP has subexponential time simulations unless EXPTIME has publishable proofs*
(Computational Complexity 3(4), 1993): every Boolean function has a multilinear extension
over a prime field whose restriction to any line is a univariate polynomial of degree at most
`n`, so a table that is correct on most points can be corrected everywhere by interpolating
along random lines.

## Main results

1. **Multilinear extension (`lde`).** For `f : (Fin n → Bool) → Bool` and a prime `p`,
   `lde f : (Fin n → ZMod p) → ZMod p` is the sum over `b ∈ {0,1}^n` of `[f b]` times the
   multilinear cube basis polynomial `∏ i, (b i ? z i : 1 - z i)`.
   - `lde_cubePoint`: `lde f` agrees with `f` on the Boolean cube.
   - `lde_isMultiaffine`: `lde f` is affine in each coordinate separately.
   - `eq_lde_of_isMultiaffine`: any coordinatewise affine function agreeing with `f` on the
     cube equals `lde f` everywhere (uniqueness of the multilinear extension).
2. **Line restrictions (`linePoly`).** For points `x y`, `t ↦ lde f (x + t • y)` is the
   evaluation of an explicit polynomial of natural degree at most `n`
   (`eval_linePoly`, `natDegree_linePoly_le`).
3. **Random self-reducibility (`lineCorrect`).** With `n + 1 < p`, the explicit Lagrange
   combination of the `n + 1` oracle values `C (x + (s + 1) • y)` returns `lde f x` whenever
   the oracle is correct at those points (`lineCorrect_of_agree`). For each fixed nonzero
   `t`, the map `y ↦ x + t • y` is a bijection (`card_filter_affine`), so the number of
   directions `y` on which the corrector can fail is at most `(n + 1)` times the number of
   points where the oracle is wrong (`card_badDirs_le`).
4. **Amplification and coin fixing (`majCorrect`).** Exact counting over tuples of
   directions (`card_tuples_many_bad`) shows that `2 (n + 1)` independent lines with a
   majority vote fail on a given input with probability below `2^{-(n+1)}`; a union bound
   over the `2^n` cube points then fixes one tuple of directions that works everywhere
   (`lde_worst_case_of_close`). The contrapositive (`lde_far_of_worst_case_hard`) is the
   worst-case-to-average-case statement: if no fixed tuple of directions lets the corrector
   compute `f`, then every oracle disagrees with `lde f` on more than a `1 / (8 (n + 1))`
   fraction of `(ZMod p)^n`.
5. **Query locality (`majCorrect_congr`, `card_majCorrect_queries`).** The corrector reads
   the oracle only at the `2 (n + 1) * (n + 1)` points `z + (s + 1) • ys i`.

**Scope.** Oracles are arbitrary functions `(Fin n → ZMod p) → ZMod p`; the corrector is an
explicit oracle algorithm whose query set is stated exactly. The cost of field arithmetic and
the translation of the corrector into Boolean circuits over a bit encoding of `ZMod p` are
not mechanized here.
-/

namespace PNP.BFNWLowDegreeExtensionCore

open Polynomial Finset

/-! ## Section 1: The multilinear extension -/

section MultilinearExtension

variable {p n : ℕ}

/-- The field element `1` or `0` representing a Boolean value. -/
def boolToZMod (p : ℕ) (b : Bool) : ZMod p := if b then 1 else 0

/-- The embedding of a Boolean vector as a point of `(ZMod p)^n`. -/
def cubePoint (p : ℕ) {n : ℕ} (b : Fin n → Bool) : Fin n → ZMod p :=
  fun i => boolToZMod p (b i)

/-- One factor of the multilinear cube basis: `z` when the selector bit is `true`,
and `1 - z` when it is `false`. -/
def selFactor {p : ℕ} (bi : Bool) (z : ZMod p) : ZMod p := if bi then z else 1 - z

/-- The multilinear cube basis polynomial for `b`, evaluated at `z`. It is `1` at the
cube point of `b` and `0` at every other cube point. -/
def cubeBasis {p n : ℕ} (b : Fin n → Bool) (z : Fin n → ZMod p) : ZMod p :=
  ∏ i, selFactor (b i) (z i)

/-- The multilinear (low-degree) extension of `f : {0,1}^n → {0,1}` to `(ZMod p)^n`. -/
def lde {p n : ℕ} (f : (Fin n → Bool) → Bool) (z : Fin n → ZMod p) : ZMod p :=
  ∑ b, boolToZMod p (f b) * cubeBasis b z

/-- The cube basis polynomial of `b` is the indicator of `b` on the Boolean cube. -/
theorem cubeBasis_cubePoint (b c : Fin n → Bool) :
    cubeBasis b (cubePoint p c) = if b = c then 1 else 0 := by
  by_cases h : b = c
  · subst h
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [selFactor, cubePoint, boolToZMod]
    cases b i <;> simp
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [selFactor, cubePoint, boolToZMod]
    cases hb : b i <;> cases hc : c i <;> simp_all

/-- The multilinear extension agrees with `f` on the Boolean cube. -/
theorem lde_cubePoint (f : (Fin n → Bool) → Bool) (c : Fin n → Bool) :
    lde f (cubePoint p c) = boolToZMod p (f c) := by
  unfold lde
  rw [Finset.sum_eq_single c]
  · rw [cubeBasis_cubePoint]
    simp
  · intro b _ hb
    rw [cubeBasis_cubePoint]
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- A function on `(ZMod p)^n` is multiaffine if it is affine in each coordinate when the
other coordinates are held fixed. -/
def IsMultiaffine {p n : ℕ} (g : (Fin n → ZMod p) → ZMod p) : Prop :=
  ∀ (z : Fin n → ZMod p) (i : Fin n) (a : ZMod p),
    g (Function.update z i a) =
      (1 - a) * g (Function.update z i 0) + a * g (Function.update z i 1)

/-- Each selector factor is affine in its argument. -/
theorem selFactor_affine (bi : Bool) (a : ZMod p) :
    selFactor bi a = (1 - a) * selFactor bi 0 + a * selFactor bi 1 := by
  cases bi <;> simp only [selFactor, Bool.false_eq_true, ↓reduceIte] <;> ring

/-- Splitting the cube basis product at coordinate `i`. -/
theorem cubeBasis_update (b : Fin n → Bool) (z : Fin n → ZMod p) (i : Fin n) (a : ZMod p) :
    cubeBasis b (Function.update z i a) =
      selFactor (b i) a * ∏ j ∈ Finset.univ \ {i}, selFactor (b j) (z j) := by
  unfold cubeBasis
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := by
    intro h
    simp [h] at hj
  rw [Function.update_of_ne hji]

/-- The cube basis polynomial is multiaffine. -/
theorem cubeBasis_affine (b : Fin n → Bool) (z : Fin n → ZMod p) (i : Fin n) (a : ZMod p) :
    cubeBasis b (Function.update z i a) =
      (1 - a) * cubeBasis b (Function.update z i 0) +
        a * cubeBasis b (Function.update z i 1) := by
  rw [cubeBasis_update, cubeBasis_update, cubeBasis_update, selFactor_affine (b i) a]
  ring

/-- The multilinear extension is multiaffine. -/
theorem lde_isMultiaffine (f : (Fin n → Bool) → Bool) : IsMultiaffine (lde (p := p) f) := by
  intro z i a
  unfold lde
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [cubeBasis_affine]
  ring

/-- Differences of multiaffine functions are multiaffine. -/
theorem IsMultiaffine.sub {g h : (Fin n → ZMod p) → ZMod p} (hg : IsMultiaffine g)
    (hh : IsMultiaffine h) : IsMultiaffine (fun z => g z - h z) := by
  intro z i a
  simp only
  rw [hg z i a, hh z i a]
  ring

variable [Fact p.Prime]

/-- A point all of whose coordinates are `0` or `1` is a cube point. -/
theorem eq_cubePoint_of_boolean {z : Fin n → ZMod p} (hz : ∀ i, z i = 0 ∨ z i = 1) :
    z = cubePoint p (fun i => decide (z i = 1)) := by
  funext i
  simp only [cubePoint, boolToZMod]
  rcases hz i with h | h
  · simp [h]
  · simp [h]

/-- A multiaffine function that vanishes on the Boolean cube vanishes everywhere. The proof
inducts on the set of coordinates that are allowed to leave `{0,1}`. -/
theorem IsMultiaffine.eq_zero_of_cube {g : (Fin n → ZMod p) → ZMod p} (hg : IsMultiaffine g)
    (h0 : ∀ c : Fin n → Bool, g (cubePoint p c) = 0) (z : Fin n → ZMod p) : g z = 0 := by
  have key : ∀ s : Finset (Fin n), ∀ z : Fin n → ZMod p,
      (∀ i, i ∉ s → z i = 0 ∨ z i = 1) → g z = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro z hz
        rw [eq_cubePoint_of_boolean (fun i => hz i (Finset.notMem_empty i))]
        exact h0 _
    | insert j s hjs ih =>
        intro z hz
        have hupd : ∀ v : ZMod p, (v = 0 ∨ v = 1) → g (Function.update z j v) = 0 := by
          intro v hv
          refine ih _ fun i hi => ?_
          by_cases hij : i = j
          · subst hij
            rw [Function.update_self]
            exact hv
          · rw [Function.update_of_ne hij]
            exact hz i (by simp [hij, hi])
        have := hg z j (z j)
        rw [Function.update_eq_self, hupd 0 (Or.inl rfl), hupd 1 (Or.inr rfl)] at this
        rw [this]
        ring
  exact key Finset.univ z (fun i hi => absurd (Finset.mem_univ i) hi)

/-- **Uniqueness of the multilinear extension.** A multiaffine function agreeing with `f` on
the Boolean cube is equal to `lde f`. -/
theorem eq_lde_of_isMultiaffine (f : (Fin n → Bool) → Bool) {g : (Fin n → ZMod p) → ZMod p}
    (hg : IsMultiaffine g) (hcube : ∀ c, g (cubePoint p c) = boolToZMod p (f c)) :
    g = lde f := by
  funext z
  have hzero := (hg.sub (lde_isMultiaffine (p := p) f)).eq_zero_of_cube
    (fun c => by simp only [hcube c, lde_cubePoint, sub_self]) z
  exact sub_eq_zero.mp hzero

end MultilinearExtension

/-! ## Section 2: Restriction to lines -/

section Lines

variable {p n : ℕ}

/-- The polynomial in `t` obtained by substituting `x + t * y` into a selector factor. -/
noncomputable def selFactorPoly {p : ℕ} (bi : Bool) (x y : ZMod p) : (ZMod p)[X] :=
  if bi then C x + C y * X else 1 - (C x + C y * X)

/-- Evaluating the selector polynomial at `t` gives the selector factor at `x + t * y`. -/
theorem eval_selFactorPoly (bi : Bool) (x y t : ZMod p) :
    (selFactorPoly bi x y).eval t = selFactor bi (x + t * y) := by
  cases bi <;> simp [selFactorPoly, selFactor] <;> ring

/-- Selector polynomials have natural degree at most one. -/
theorem natDegree_selFactorPoly_le (bi : Bool) (x y : ZMod p) :
    (selFactorPoly bi x y).natDegree ≤ 1 := by
  have hlin : (C x + C y * X : (ZMod p)[X]).natDegree ≤ 1 := by
    rw [add_comm]
    exact natDegree_linear_le
  cases bi
  · simp only [selFactorPoly, Bool.false_eq_true, ↓reduceIte]
    refine (natDegree_sub_le _ _).trans ?_
    simp only [natDegree_one]
    omega
  · simpa [selFactorPoly] using hlin

/-- The restriction of `lde f` to the line `t ↦ x + t • y`, as a univariate polynomial. -/
noncomputable def linePoly (f : (Fin n → Bool) → Bool) (x y : Fin n → ZMod p) : (ZMod p)[X] :=
  ∑ b, C (boolToZMod p (f b)) * ∏ i, selFactorPoly (b i) (x i) (y i)

/-- Evaluating the line polynomial at `t` gives `lde f (x + t • y)`. -/
theorem eval_linePoly (f : (Fin n → Bool) → Bool) (x y : Fin n → ZMod p) (t : ZMod p) :
    (linePoly f x y).eval t = lde f (x + t • y) := by
  simp only [linePoly, lde, cubeBasis, eval_finsetSum, eval_mul, eval_C, eval_prod,
    eval_selFactorPoly, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- **Degree bound on lines.** The restriction of `lde f` to any line has degree at most `n`. -/
theorem natDegree_linePoly_le (f : (Fin n → Bool) → Bool) (x y : Fin n → ZMod p) :
    (linePoly f x y).natDegree ≤ n := by
  unfold linePoly
  refine natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (selFactorPoly (b i) (x i) (y i)).natDegree
      ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => natDegree_selFactorPoly_le _ _ _
    _ = n := by simp

end Lines

/-! ## Section 3: Line self-correction -/

section SelfCorrection

variable {p n : ℕ}

/-- The `s`-th interpolation node `s + 1 ∈ ZMod p`. -/
def node (p n : ℕ) (s : Fin (n + 1)) : ZMod p := ((s.val + 1 : ℕ) : ZMod p)

/-- When `n + 1 < p`, the interpolation nodes are pairwise distinct. -/
theorem node_injective (hp : n + 1 < p) : Function.Injective (node p n) := by
  intro a b h
  simp only [node] at h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  exact Fin.ext (by omega)

/-- When `n + 1 < p`, every interpolation node is nonzero. -/
theorem node_ne_zero (hp : n + 1 < p) (s : Fin (n + 1)) : node p n s ≠ 0 := by
  simp only [node]
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have := Nat.le_of_dvd (Nat.succ_pos _) hdvd
  omega

/-- The Lagrange weight of node `s` for evaluating at `0`. -/
def lagrangeWeight (p n : ℕ) [Fact p.Prime] (s : Fin (n + 1)) : ZMod p :=
  ∏ j ∈ Finset.univ.erase s, (node p n s - node p n j)⁻¹ * (0 - node p n j)

/-- **The line corrector.** Given oracle access to `C`, a point `x`, and a direction `y`,
query `C` at the `n + 1` points `x + (s + 1) • y` and return their Lagrange combination at
`t = 0`. -/
def lineCorrect [Fact p.Prime] (C : (Fin n → ZMod p) → ZMod p) (x y : Fin n → ZMod p) :
    ZMod p :=
  ∑ s, lagrangeWeight p n s * C (x + node p n s • y)

variable [Fact p.Prime]

/-- The explicit corrector equals evaluation at `0` of Mathlib's Lagrange interpolant. -/
theorem lineCorrect_eq_eval_interpolate (C : (Fin n → ZMod p) → ZMod p) (x y : Fin n → ZMod p) :
    lineCorrect C x y =
      (Lagrange.interpolate Finset.univ (node p n) (fun s => C (x + node p n s • y))).eval 0 := by
  simp only [lineCorrect, lagrangeWeight, Lagrange.interpolate_apply, eval_finsetSum, eval_mul,
    eval_C, Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_sub, eval_X]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **Random self-reducibility of `lde f`.** If the oracle `C` agrees with `lde f` at all
`n + 1` queried points of the line through `x` in direction `y`, the corrector returns
`lde f x`. -/
theorem lineCorrect_of_agree (hp : n + 1 < p) (f : (Fin n → Bool) → Bool)
    {C : (Fin n → ZMod p) → ZMod p} {x y : Fin n → ZMod p}
    (h : ∀ s, C (x + node p n s • y) = lde f (x + node p n s • y)) :
    lineCorrect C x y = lde f x := by
  have hinj : Set.InjOn (node p n) (Finset.univ : Finset (Fin (n + 1))) :=
    (node_injective hp).injOn
  have hdeg : (linePoly f x y).degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le (natDegree_linePoly_le f x y)
  have hP := Lagrange.eq_interpolate_of_eval_eq (fun s => C (x + node p n s • y)) hinj hdeg
    (fun s _ => by rw [eval_linePoly, h s])
  rw [lineCorrect_eq_eval_interpolate, ← hP, eval_linePoly, zero_smul, add_zero]

/-- For a nonzero scalar `t`, the affine map `y ↦ x + t • y` is a bijection of `(ZMod p)^n`,
so it preserves the size of every set. -/
theorem card_filter_affine (x : Fin n → ZMod p) {t : ZMod p} (ht : t ≠ 0)
    (P : (Fin n → ZMod p) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun y => P (x + t • y))).card = (Finset.univ.filter P).card := by
  refine Finset.card_nbij' (fun y => x + t • y) (fun z => t⁻¹ • (z - x)) ?_ ?_ ?_ ?_
  · intro y hy
    simpa using hy
  · intro z hz
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
    rwa [smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]
  · intro y _
    simp only
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht, one_smul]
  · intro z _
    simp only
    rw [smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]

/-- The set of points where the oracle `C` disagrees with `lde f`. -/
def disagree (f : (Fin n → Bool) → Bool) (C : (Fin n → ZMod p) → ZMod p) :
    Finset (Fin n → ZMod p) :=
  Finset.univ.filter (fun z => C z ≠ lde f z)

/-- The directions `y` for which the line through `x` hits a point where `C` is wrong. -/
def badDirs (f : (Fin n → Bool) → Bool) (C : (Fin n → ZMod p) → ZMod p) (x : Fin n → ZMod p) :
    Finset (Fin n → ZMod p) :=
  Finset.univ.filter (fun y => ∃ s, C (x + node p n s • y) ≠ lde f (x + node p n s • y))

/-- **Union bound over the line.** At most `(n + 1) · |disagree f C|` directions are bad. -/
theorem card_badDirs_le (hp : n + 1 < p) (f : (Fin n → Bool) → Bool)
    (C : (Fin n → ZMod p) → ZMod p) (x : Fin n → ZMod p) :
    (badDirs f C x).card ≤ (n + 1) * (disagree f C).card := by
  have hsub : badDirs f C x ⊆ Finset.univ.biUnion (fun s : Fin (n + 1) =>
      Finset.univ.filter (fun y => C (x + node p n s • y) ≠ lde f (x + node p n s • y))) := by
    intro y hy
    simp only [badDirs, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨s, hs⟩ := hy
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨s, hs⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  rw [Finset.sum_congr rfl fun s _ =>
    card_filter_affine x (node_ne_zero hp s) (fun z => C z ≠ lde f z)]
  simp [disagree]

/-- Outside the bad directions the corrector is correct. -/
theorem lineCorrect_of_not_bad (hp : n + 1 < p) (f : (Fin n → Bool) → Bool)
    {C : (Fin n → ZMod p) → ZMod p} {x y : Fin n → ZMod p} (hy : y ∉ badDirs f C x) :
    lineCorrect C x y = lde f x := by
  refine lineCorrect_of_agree hp f fun s => ?_
  by_contra hne
  exact hy (by simp only [badDirs, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨s, hne⟩)

/-- **Single-line success probability.** For every `x`, the corrector errs on at most
`(n + 1) · |disagree f C|` of the `p^n` directions. -/
theorem card_lineCorrect_fail_le (hp : n + 1 < p) (f : (Fin n → Bool) → Bool)
    (C : (Fin n → ZMod p) → ZMod p) (x : Fin n → ZMod p) :
    (Finset.univ.filter (fun y => lineCorrect C x y ≠ lde f x)).card ≤
      (n + 1) * (disagree f C).card := by
  refine (Finset.card_le_card fun y hy => ?_).trans (card_badDirs_le hp f C x)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
  by_contra hbad
  exact hy (lineCorrect_of_not_bad hp f hbad)

end SelfCorrection

/-! ## Section 4: Amplification by majority and coin fixing -/

section Amplification

/-- **Counting tuples with many bad coordinates.** Among all `k`-tuples over a finite type
`Y`, at most `(k choose j) · |B|^j · |Y|^(k - j)` have at least `j` coordinates in `B`. -/
theorem card_tuples_many_bad {Y : Type*} [Fintype Y] [DecidableEq Y] (B : Finset Y)
    (k j : ℕ) :
    (Finset.univ.filter
        (fun ys : Fin k → Y => j ≤ (Finset.univ.filter (fun i => ys i ∈ B)).card)).card ≤
      k.choose j * B.card ^ j * Fintype.card Y ^ (k - j) := by
  classical
  let T : Finset (Fin k) → Finset (Fin k → Y) :=
    fun S => Fintype.piFinset (fun i => if i ∈ S then B else Finset.univ)
  have hsub : Finset.univ.filter
        (fun ys : Fin k → Y => j ≤ (Finset.univ.filter (fun i => ys i ∈ B)).card) ⊆
      (Finset.univ.powersetCard j).biUnion T := by
    intro ys hys
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hys
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hys
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard]
    refine ⟨S, ⟨Finset.subset_univ S, hcard⟩, ?_⟩
    simp only [T, Fintype.mem_piFinset]
    intro i
    split_ifs with hi
    · have := hS hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    · exact Finset.mem_univ _
  have hT : ∀ S ∈ Finset.univ.powersetCard j,
      (T S).card = B.card ^ j * Fintype.card Y ^ (k - j) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    simp only [T, Fintype.card_piFinset]
    rw [Finset.prod_congr rfl (fun i _ => (apply_ite Finset.card (i ∈ S) B Finset.univ)),
      Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.card_univ]
    have h1 : (Finset.univ.filter (fun i : Fin k => i ∈ S)).card = j := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hS.2]
    have h2 : (Finset.univ.filter (fun i : Fin k => ¬ i ∈ S)).card = k - j := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
        (fun i => i ∈ S)
      rw [h1, Finset.card_univ, Fintype.card_fin] at hsum
      omega
    rw [h1, h2]
  calc _ ≤ ((Finset.univ.powersetCard j).biUnion T).card := Finset.card_le_card hsub
    _ ≤ ∑ S ∈ Finset.univ.powersetCard j, (T S).card := Finset.card_biUnion_le
    _ = ∑ _S ∈ Finset.univ.powersetCard j, B.card ^ j * Fintype.card Y ^ (k - j) :=
        Finset.sum_congr rfl hT
    _ = k.choose j * B.card ^ j * Fintype.card Y ^ (k - j) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, Nat.mul_assoc]

variable {p n : ℕ} [Fact p.Prime]

/-- **The amplified corrector.** Run the line corrector along each direction in `ys` and
output `true` exactly when strictly more than half of the runs return `1`. -/
def majCorrect {k : ℕ} (C : (Fin n → ZMod p) → ZMod p) (ys : Fin k → Fin n → ZMod p)
    (z : Fin n → ZMod p) : Bool :=
  decide (k < 2 * (Finset.univ.filter (fun i => lineCorrect C z (ys i) = 1)).card)

/-- The amplified corrector reads `C` only at the points `z + node s • ys i`. -/
theorem majCorrect_congr {k : ℕ} {C C' : (Fin n → ZMod p) → ZMod p}
    (ys : Fin k → Fin n → ZMod p) (z : Fin n → ZMod p)
    (h : ∀ (i : Fin k) (s : Fin (n + 1)), C (z + node p n s • ys i) = C' (z + node p n s • ys i)) :
    majCorrect C ys z = majCorrect C' ys z := by
  have hlc : ∀ i, lineCorrect C z (ys i) = lineCorrect C' z (ys i) := fun i =>
    Finset.sum_congr rfl fun s _ => by rw [h i s]
  simp only [majCorrect, hlc]

/-- The amplified corrector with `k` directions makes exactly `k * (n + 1)` oracle queries,
indexed by pairs of a direction and an interpolation node. -/
theorem card_majCorrect_queries (k : ℕ) :
    Fintype.card (Fin k × Fin (n + 1)) = k * (n + 1) := by
  simp

/-- If more than half of the runs are correct, the majority vote recovers `f` on the cube. -/
theorem majCorrect_of_many_good {k : ℕ} (f : (Fin n → Bool) → Bool)
    {C : (Fin n → ZMod p) → ZMod p} {ys : Fin k → Fin n → ZMod p} (b : Fin n → Bool)
    (hgood : k < 2 * (Finset.univ.filter
      (fun i => lineCorrect C (cubePoint p b) (ys i) = lde f (cubePoint p b))).card) :
    majCorrect C ys (cubePoint p b) = f b := by
  rw [lde_cubePoint] at hgood
  unfold majCorrect
  cases hfb : f b
  · rw [hfb] at hgood
    simp only [boolToZMod, Bool.false_eq_true, ↓reduceIte] at hgood
    have hsub : Finset.univ.filter (fun i => lineCorrect C (cubePoint p b) (ys i) = 1) ⊆
        Finset.univ.filter (fun i => ¬ lineCorrect C (cubePoint p b) (ys i) = 0) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [hi]
      exact one_ne_zero
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k)))
      (fun i => lineCorrect C (cubePoint p b) (ys i) = 0)
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    have := Finset.card_le_card hsub
    exact decide_eq_false (by omega)
  · rw [hfb] at hgood
    simp only [boolToZMod, ↓reduceIte] at hgood
    exact decide_eq_true hgood

/-- The space `(ZMod p)^n` has `p^n` points. -/
theorem card_points : Fintype.card (Fin n → ZMod p) = p ^ n := by
  simp [ZMod.card]

/-- Arithmetic core of the union bound: with `8 A ≤ N`, `r = n + 1`, and `1 ≤ N`,
`2^n · 4^r · A^r · N^r < N^(2r)`. -/
theorem union_bound_arith (n A N : ℕ) (hA : 8 * A ≤ N) (hN : 1 ≤ N) :
    2 ^ n * (4 ^ (n + 1) * A ^ (n + 1) * N ^ (n + 1)) < N ^ (2 * (n + 1)) := by
  have h8 : (8 * A) ^ (n + 1) ≤ N ^ (n + 1) := Nat.pow_le_pow_left hA _
  rw [mul_pow] at h8
  have h84 : (8 : ℕ) ^ (n + 1) = 4 ^ (n + 1) * 2 ^ (n + 1) := by
    rw [← mul_pow]
    norm_num
  rw [h84] at h8
  have hNpos : 0 < N ^ (n + 1) := pow_pos (by omega) _
  have hsq : N ^ (2 * (n + 1)) = N ^ (n + 1) * N ^ (n + 1) := by
    rw [two_mul, pow_add]
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have key : 2 * (2 ^ n * (4 ^ (n + 1) * A ^ (n + 1) * N ^ (n + 1))) ≤
      N ^ (n + 1) * N ^ (n + 1) := by
    calc 2 * (2 ^ n * (4 ^ (n + 1) * A ^ (n + 1) * N ^ (n + 1)))
        = (4 ^ (n + 1) * 2 ^ (n + 1) * A ^ (n + 1)) * N ^ (n + 1) := by rw [h2]; ring
      _ ≤ N ^ (n + 1) * N ^ (n + 1) := Nat.mul_le_mul_right _ h8
  have hpos : 0 < N ^ (n + 1) * N ^ (n + 1) := Nat.mul_pos hNpos hNpos
  rw [hsq]
  omega

/-- **BFNW worst-case recovery from a close oracle.** Let `n + 1 < p` and suppose the
oracle `C` disagrees with `lde f` on at most a `1 / (8 (n + 1))` fraction of `(ZMod p)^n`.
Then there is a fixed tuple of `2 (n + 1)` directions such that the amplified corrector
computes `f` correctly on every point of the Boolean cube. -/
theorem lde_worst_case_of_close (hp : n + 1 < p) (f : (Fin n → Bool) → Bool)
    (C : (Fin n → ZMod p) → ZMod p) (hD : 8 * ((n + 1) * (disagree f C).card) ≤ p ^ n) :
    ∃ ys : Fin (2 * (n + 1)) → Fin n → ZMod p,
      ∀ b : Fin n → Bool, majCorrect C ys (cubePoint p b) = f b := by
  classical
  set r := n + 1 with hr
  set A := (n + 1) * (disagree f C).card with hAdef
  set N := p ^ n with hNdef
  have hN : 1 ≤ N := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  let Bad : (Fin n → Bool) → Finset (Fin (2 * r) → Fin n → ZMod p) := fun b =>
    Finset.univ.filter (fun ys : Fin (2 * r) → Fin n → ZMod p =>
      r ≤ (Finset.univ.filter (fun i => ys i ∈ badDirs f C (cubePoint p b))).card)
  have hBad : ∀ b, (Bad b).card ≤ 4 ^ r * A ^ r * N ^ r := by
    intro b
    refine (card_tuples_many_bad (badDirs f C (cubePoint p b)) (2 * r) r).trans ?_
    rw [card_points, ← hNdef, show 2 * r - r = r by omega]
    have hc : (2 * r).choose r ≤ 4 ^ r := by
      have := Nat.choose_le_two_pow (2 * r) r
      rwa [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num] at this
    have hb : (badDirs f C (cubePoint p b)).card ^ r ≤ A ^ r :=
      Nat.pow_le_pow_left (card_badDirs_le hp f C _) r
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hb)
  have hUnion : (Finset.univ.biUnion Bad).card < Fintype.card (Fin (2 * r) → Fin n → ZMod p) := by
    rw [Fintype.card_fun, card_points, Fintype.card_fin, ← hNdef]
    calc (Finset.univ.biUnion Bad).card ≤ ∑ b, (Bad b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b : Fin n → Bool, 4 ^ r * A ^ r * N ^ r := Finset.sum_le_sum fun b _ => hBad b
      _ = 2 ^ n * (4 ^ r * A ^ r * N ^ r) := by simp
      _ < N ^ (2 * r) := union_bound_arith n A N hD hN
  obtain ⟨ys, hys⟩ : ∃ ys, ys ∉ Finset.univ.biUnion Bad := by
    by_contra hall
    have hall' : ∀ ys, ys ∈ Finset.univ.biUnion Bad := fun ys =>
      not_not.mp (not_exists.mp hall ys)
    have := Finset.card_le_card (fun ys (_ : ys ∈ Finset.univ) => hall' ys)
    rw [Finset.card_univ] at this
    omega
  refine ⟨ys, fun b => majCorrect_of_many_good f b ?_⟩
  have hnb : ¬ r ≤ (Finset.univ.filter (fun i => ys i ∈ badDirs f C (cubePoint p b))).card := by
    intro h
    exact hys (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, by simpa [Bad] using h⟩)
  have hsub : Finset.univ.filter (fun i => ys i ∉ badDirs f C (cubePoint p b)) ⊆
      Finset.univ.filter
        (fun i => lineCorrect C (cubePoint p b) (ys i) = lde f (cubePoint p b)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lineCorrect_of_not_bad hp f hi
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * r)))) (fun i => ys i ∈ badDirs f C (cubePoint p b))
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  have := Finset.card_le_card hsub
  omega

/-- **BFNW worst-case-to-average-case reduction (contrapositive form).** If for every fixed
tuple of `2 (n + 1)` directions the amplified corrector with oracle `C` fails to compute `f`
somewhere on the cube, then `C` disagrees with `lde f` on more than a `1 / (8 (n + 1))`
fraction of `(ZMod p)^n`. -/
theorem lde_far_of_worst_case_hard (hp : n + 1 < p) (f : (Fin n → Bool) → Bool)
    (C : (Fin n → ZMod p) → ZMod p)
    (hhard : ∀ ys : Fin (2 * (n + 1)) → Fin n → ZMod p,
      ∃ b : Fin n → Bool, majCorrect C ys (cubePoint p b) ≠ f b) :
    p ^ n < 8 * ((n + 1) * (disagree f C).card) := by
  by_contra hle
  obtain ⟨ys, hys⟩ := lde_worst_case_of_close hp f C (not_lt.mp hle)
  obtain ⟨b, hb⟩ := hhard ys
  exact hb (hys b)

/-- **Agreement form.** If `C` agrees with `lde f` on at least `p^n - D` points with
`8 (n + 1) D ≤ p^n`, the conclusion of `lde_worst_case_of_close` holds. -/
theorem lde_worst_case_of_agree (hp : n + 1 < p) (f : (Fin n → Bool) → Bool)
    (C : (Fin n → ZMod p) → ZMod p) {D : ℕ}
    (hagree : p ^ n ≤ (Finset.univ.filter (fun z => C z = lde f z)).card + D)
    (hD : 8 * ((n + 1) * D) ≤ p ^ n) :
    ∃ ys : Fin (2 * (n + 1)) → Fin n → ZMod p,
      ∀ b : Fin n → Bool, majCorrect C ys (cubePoint p b) = f b := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → ZMod p))) (fun z => C z = lde f z)
  rw [Finset.card_univ, card_points] at hsplit
  have hdis : (disagree f C).card ≤ D := by
    simp only [disagree, ne_eq]
    omega
  refine lde_worst_case_of_close hp f C (le_trans ?_ hD)
  exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left (n + 1) hdis)

end Amplification

/-! ## Section 5: Summary -/

/-- **Summary of the low-degree-extension core.** For a prime `p > n + 1` and any Boolean
function `f` on `n` bits: `lde f` extends `f`, is the unique multiaffine extension, has
degree at most `n` on every line, and any oracle that is wrong on at most a
`1 / (8 (n + 1))` fraction of points yields, after fixing `2 (n + 1)` random directions, an
oracle algorithm computing `f` on the whole cube. -/
theorem bfnw_lde_core_summary {p n : ℕ} [Fact p.Prime] (hp : n + 1 < p)
    (f : (Fin n → Bool) → Bool) :
    (∀ c, lde f (cubePoint p c) = boolToZMod p (f c)) ∧
    IsMultiaffine (lde (p := p) f) ∧
    (∀ g : (Fin n → ZMod p) → ZMod p, IsMultiaffine g →
      (∀ c, g (cubePoint p c) = boolToZMod p (f c)) → g = lde f) ∧
    (∀ x y : Fin n → ZMod p, (linePoly f x y).natDegree ≤ n) ∧
    (∀ C : (Fin n → ZMod p) → ZMod p, 8 * ((n + 1) * (disagree f C).card) ≤ p ^ n →
      ∃ ys : Fin (2 * (n + 1)) → Fin n → ZMod p,
        ∀ b, majCorrect C ys (cubePoint p b) = f b) :=
  ⟨lde_cubePoint f, lde_isMultiaffine f, fun _ hg hc => eq_lde_of_isMultiaffine f hg hc,
    natDegree_linePoly_le f, fun C hC => lde_worst_case_of_close hp f C hC⟩

end PNP.BFNWLowDegreeExtensionCore
