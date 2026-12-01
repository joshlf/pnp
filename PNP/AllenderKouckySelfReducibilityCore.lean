/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFVPNC1Completeness

/-!
# Symmetric Group `S_5` Word Problem, Barrington `NC¹`-Completeness, & Exact `k`-Level Block Self-Reducibility

This module develops the algebraic, circuit-complexity, and self-reducibility foundations for
Eric Allender & Michal Koucký's (*CCC 2008*, pp. 25–30; *J. ACM* 57(3):Article 14, 2010)
lower-bound amplification framework, anchored on David A. Mix Barrington's (*JCSS* 38(1):150–164,
1989) `NC¹`-completeness of the `S_5` word problem and Buss's `NC¹`-complete canonical Boolean
Formula Value Problem (`bfvpWord`):

1. **Symmetric Group `S_5` (`Perm5`), Explicit 5-Cycle Commutator, & 7-Bit Lehmer Codec (`Section 1`):**
   - Choice-free computable representation `Perm5` of permutations of `Fin 5` with explicit
     inverse, group axioms, decidable equality, and conjugation algebra.
   - Explicit 5-cycles `barA`, `barB`, `barSigma ∈ A_5` witnessing Barrington's commutator
     identity `barA * barB * barA⁻¹ * barB⁻¹ = barSigma` (`barrington_five_cycle_commutator`)
     together with explicit conjugators to `barA`, `barB`, `barA⁻¹`, `barB⁻¹`, and `barSigma⁻¹`.
   - Exact constructive bijection between `Perm5` and `Fin 120` via Lehmer factorial coding
     (`finOfPerm5`, `perm5OfFin`), yielding a fixed-width 7-bit binary codec (`encodePerm5`,
     `decodePerm5`) mapping `Perm5.id` to seven `false` bits so `p ≠ Perm5.id` is the 7-input
     disjunction of `encodePerm5 p`.
2. **`S_5` Word Problem (`wordProblemS5Word`) & Unconditional `NC¹`-Completeness (`Section 2`):**
   - Evaluates iterated `S_5` products via a balanced binary tree of `5 × 5` permutation-matrix
     `NC1Formula`s, proving `wordProblemS5_in_nc1` and `wordProblemS5_in_alogtime`.
   - Implements Barrington's `4^d`-length commutator compiler from arbitrary `NC1Formula`s to
     pure bit projections (`barringtonToProjs`), proving `nc1_reduces_to_wordProblemS5`,
     `wordProblemS5_is_nc1_complete`, and mutual `ProjReduces` / `NC1Reduces` equivalence with
     `bfvpWord` (`s5_equiv_bfvp_proj_nc1`).
3. **Exact `k`-Level Block Self-Reducibility of `wordProblemS5` & `bfvpWord` (`Section 3`):**
   - Proves exact `m`-block decomposition (`wordProblemS5_block_compose`) and exact `k`-level
     `m`-ary block-tree self-reducibility (`wordProblemS5_k_level_compose`) for `wordProblemS5`
     over length-`m^k` sequences using 7-bit group-element block summaries.
   - Proves exact 2-bit `UnaryBoolFn` formula-context `k`-level block self-reducibility
     (`bfvpCtx_k_level_compose`) using `PNP.AlogtimeAndBFVP.UnaryBoolFn` and `FormulaCtx`.
   - Proves exact horizontal height-slicing self-reducibility for canonical `bfvpWord`
     (`evalTreeBits_block_compose` and static wire-layout theorem `eval_topTreeLayout_eq`),
     preparing both `wordProblemS5Word` and `bfvpWord` for `TC⁰` and `ACC⁰[m]` amplification.

## Attribution & Prior Art

Builds on Barrington (*JCSS* 1989), Allender–Koucký (*CCC 2008* / *JACM* 2010), and
Buss–Cook–Gupta–Ramachandran (*SICOMP* 1992), and connects directly to `PNP.AlogtimeAndBFVPCore`
and `PNP.BFVPNC1Completeness`. Related Lean 4 prior art on monoid branching programs appears in
`cslib-community/cslib-frontier` (`Computability/BranchingProgram/MonoidProgram.lean`).

All definitions and proofs in this module rely solely on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.AllenderKouckySelfReducibility

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.SecondOrderBoundedArith (NC1Formula InNC1)
open PNP.AlogtimeAndBFVP (BitProj evalProjList evalProjList_length evalProjList_append
  lookup_evalProjList ProjReduces NC1Reduces projReduces_to_nc1Reduces inNC1_of_projReduces
  inNC1_of_nc1Reduces InAlogtime inAlogtime_iff_inNC1 BoolFormula bfvpEval bfvpEvalWord
  UnaryBoolFn FormulaCtx ctxEval ctxFn bfvpEval_plug treeBits treeBits_add_two treeBits_pos
  bfvpHeight bfvpHeight_treeBits applyTreeOp evalTreeBits evalTreeBits_congr evalTreeBits_node
  bfvpWord nc1Mux bfvpWord_in_nc1 nc1_reduces_to_bfvp two_pow_log_linear_le)

/-! ## Section 1: Symmetric Group `S_5` (`Perm5`), 5-Cycle Commutator, & 7-Bit Lehmer Codec -/

/-- Choice-free computable representation of an element of the symmetric group `S_5`,
storing both the forward bijection `toFun` and its explicit two-sided inverse `invFun`. -/
structure Perm5 : Type where
  -- Forward action on `Fin 5`.
  toFun : Fin 5 → Fin 5
  -- Inverse action on `Fin 5`.
  invFun : Fin 5 → Fin 5
  -- Left-inverse law `invFun (toFun i) = i`.
  left_inv : ∀ i : Fin 5, invFun (toFun i) = i
  -- Right-inverse law `toFun (invFun i) = i`.
  right_inv : ∀ i : Fin 5, toFun (invFun i) = i

/-- Extensionality for `Perm5`: two permutations with the same forward map are equal. -/
theorem Perm5.ext {p q : Perm5} (h : ∀ i : Fin 5, p.toFun i = q.toFun i) : p = q := by
  have htf : p.toFun = q.toFun := funext h
  have hif : p.invFun = q.invFun := funext fun j => by
    have h1 := p.left_inv (q.invFun j)
    rw [h, q.right_inv] at h1
    exact h1
  cases p; cases q
  simp only [mk.injEq]
  exact ⟨htf, hif⟩

/-- Computable decidable equality on `Perm5` via checking images on `0, 1, 2, 3, 4`. -/
instance : DecidableEq Perm5 := fun p q =>
  if h : p.toFun 0 = q.toFun 0 ∧ p.toFun 1 = q.toFun 1 ∧
         p.toFun 2 = q.toFun 2 ∧ p.toFun 3 = q.toFun 3 ∧ p.toFun 4 = q.toFun 4 then
    isTrue (Perm5.ext fun i => by
      match i with
      | ⟨0, _⟩ => exact h.1
      | ⟨1, _⟩ => exact h.2.1
      | ⟨2, _⟩ => exact h.2.2.1
      | ⟨3, _⟩ => exact h.2.2.2.1
      | ⟨4, _⟩ => exact h.2.2.2.2)
  else
    isFalse fun heq => h (heq ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- Identity permutation in `S_5`. -/
def Perm5.id : Perm5 where
  toFun := fun i => i
  invFun := fun i => i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Group multiplication `(p * q)(i) = p(q(i))` in `S_5`. -/
def Perm5.mul (p q : Perm5) : Perm5 where
  toFun := fun i => p.toFun (q.toFun i)
  invFun := fun i => q.invFun (p.invFun i)
  left_inv := fun i => by rw [p.left_inv, q.left_inv]
  right_inv := fun i => by rw [q.right_inv, p.right_inv]

/-- Group inverse `p⁻¹` in `S_5`. -/
def Perm5.inv (p : Perm5) : Perm5 where
  toFun := p.invFun
  invFun := p.toFun
  left_inv := p.right_inv
  right_inv := p.left_inv

/-- Construct a `Perm5` from explicit 5-element lookup tables for forward and inverse maps. -/
def Perm5.ofTables (f g : Fin 5 → Fin 5)
    (hl : ∀ i : Fin 5, g (f i) = i) (hr : ∀ i : Fin 5, f (g i) = i) : Perm5 :=
  ⟨f, g, hl, hr⟩

/-- `Mul` instance on `Perm5`. -/
instance : Mul Perm5 := ⟨Perm5.mul⟩

/-- `One` instance on `Perm5` (identity permutation). -/
instance : One Perm5 := ⟨Perm5.id⟩

/-- `Inv` instance on `Perm5`. -/
instance : Inv Perm5 := ⟨Perm5.inv⟩

/-- Associativity of multiplication in `S_5`. -/
theorem Perm5.mul_assoc (a b c : Perm5) : (a * b) * c = a * (b * c) :=
  Perm5.ext fun _ => rfl

/-- Left identity law in `S_5`. -/
@[simp] theorem Perm5.id_mul (a : Perm5) : Perm5.id * a = a :=
  Perm5.ext fun _ => rfl

/-- Right identity law in `S_5`. -/
@[simp] theorem Perm5.mul_id (a : Perm5) : a * Perm5.id = a :=
  Perm5.ext fun _ => rfl

/-- Right inverse law `a * a⁻¹ = id` in `S_5`. -/
@[simp] theorem Perm5.mul_inv (a : Perm5) : a * a⁻¹ = Perm5.id :=
  Perm5.ext fun i => a.right_inv i

/-- Left inverse law `a⁻¹ * a = id` in `S_5`. -/
@[simp] theorem Perm5.inv_mul (a : Perm5) : a⁻¹ * a = Perm5.id :=
  Perm5.ext fun i => a.left_inv i

/-- Involution law `(a⁻¹)⁻¹ = a` in `S_5`. -/
@[simp] theorem Perm5.inv_inv (a : Perm5) : (a⁻¹)⁻¹ = a :=
  Perm5.ext fun _ => rfl

/-- Anti-homomorphism law `(a * b)⁻¹ = b⁻¹ * a⁻¹` in `S_5`. -/
theorem Perm5.inv_mul_rev (a b : Perm5) : (a * b)⁻¹ = b⁻¹ * a⁻¹ :=
  Perm5.ext fun _ => rfl

/-- Conjugation distributes over multiplication in `S_5`. -/
theorem Perm5.conj_mul (g a b : Perm5) :
    (g * a * g⁻¹) * (g * b * g⁻¹) = g * (a * b) * g⁻¹ := by
  apply Perm5.ext; intro i
  change g.toFun (a.toFun (g.invFun (g.toFun (b.toFun (g.invFun i))))) =
    g.toFun (a.toFun (b.toFun (g.invFun i)))
  rw [g.left_inv]

/-- Conjugation fixes `Perm5.id`. -/
theorem Perm5.conj_id (g : Perm5) : g * Perm5.id * g⁻¹ = Perm5.id := by
  rw [Perm5.mul_id, Perm5.mul_inv]

/-- Conjugation commutes with inversion. -/
theorem Perm5.conj_inv (g a : Perm5) : (g * a * g⁻¹)⁻¹ = g * a⁻¹ * g⁻¹ := by
  rw [Perm5.inv_mul_rev, Perm5.inv_mul_rev, Perm5.inv_inv, Perm5.mul_assoc]

/-- Evaluates a 5-element lookup array `(v0, v1, v2, v3, v4)` at `i : Fin 5`. -/
def fin5Table (v0 v1 v2 v3 v4 : Fin 5) : Fin 5 → Fin 5
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2
  | ⟨3, _⟩ => v3
  | ⟨4, _⟩ => v4

/-- Predicate asserting that `p : Perm5` is a 5-cycle: `p^5 = id` and `p^k ≠ id` for `1 ≤ k ≤ 4`. -/
def Perm5.isFiveCycle (p : Perm5) : Prop :=
  let p2 := p * p
  let p3 := p2 * p
  let p4 := p3 * p
  let p5 := p4 * p
  p ≠ Perm5.id ∧ p2 ≠ Perm5.id ∧ p3 ≠ Perm5.id ∧ p4 ≠ Perm5.id ∧ p5 = Perm5.id

/-- Explicit 5-cycle `barA = (0 1 2 3 4)` in `A_5`. -/
def barA : Perm5 :=
  Perm5.ofTables (fin5Table 1 2 3 4 0) (fin5Table 4 0 1 2 3) (by decide) (by decide)

/-- Explicit 5-cycle `barB = (0 1 3 4 2)` in `A_5`. -/
def barB : Perm5 :=
  Perm5.ofTables (fin5Table 1 3 0 4 2) (fin5Table 2 0 4 1 3) (by decide) (by decide)

/-- Explicit commutator 5-cycle `barSigma = barA * barB * barA⁻¹ * barB⁻¹ = (0 4 1 3 2)` in `A_5`. -/
def barSigma : Perm5 :=
  Perm5.ofTables (fin5Table 4 3 0 2 1) (fin5Table 2 4 3 1 0) (by decide) (by decide)

/-- Explicit conjugator `barUa` satisfying `barUa * barSigma * barUa⁻¹ = barA`. -/
def barUa : Perm5 :=
  Perm5.ofTables (fin5Table 0 2 4 3 1) (fin5Table 0 4 1 3 2) (by decide) (by decide)

/-- Explicit conjugator `barUb` satisfying `barUb * barSigma * barUb⁻¹ = barB`. -/
def barUb : Perm5 :=
  Perm5.ofTables (fin5Table 0 3 2 4 1) (fin5Table 0 4 2 1 3) (by decide) (by decide)

/-- Explicit conjugator `barUai` satisfying `barUai * barSigma * barUai⁻¹ = barA⁻¹`. -/
def barUai : Perm5 :=
  Perm5.ofTables (fin5Table 0 3 1 2 4) (fin5Table 0 2 3 1 4) (by decide) (by decide)

/-- Explicit conjugator `barUbi` satisfying `barUbi * barSigma * barUbi⁻¹ = barB⁻¹`. -/
def barUbi : Perm5 :=
  Perm5.ofTables (fin5Table 0 4 1 3 2) (fin5Table 0 2 4 3 1) (by decide) (by decide)

/-- Explicit conjugator `barUsi` satisfying `barUsi * barSigma * barUsi⁻¹ = barSigma⁻¹`. -/
def barUsi : Perm5 :=
  Perm5.ofTables (fin5Table 0 3 4 1 2) (fin5Table 0 3 4 1 2) (by decide) (by decide)

/-- **Barrington's 5-Cycle Commutator Lemma (`barrington_five_cycle_commutator`):**
The explicit 5-cycles `barA, barB ∈ A_5` have 5-cycle commutator `barA * barB * barA⁻¹ * barB⁻¹ =
barSigma`, and each of `barA, barB, barA⁻¹, barB⁻¹, barSigma⁻¹` is explicitly conjugate to
`barSigma` in `S_5`. -/
theorem barrington_five_cycle_commutator :
    barA * barB * barA⁻¹ * barB⁻¹ = barSigma ∧
    barSigma ≠ Perm5.id ∧
    barA.isFiveCycle ∧ barB.isFiveCycle ∧ barSigma.isFiveCycle ∧
    barUa * barSigma * barUa⁻¹ = barA ∧
    barUb * barSigma * barUb⁻¹ = barB ∧
    barUai * barSigma * barUai⁻¹ = barA⁻¹ ∧
    barUbi * barSigma * barUbi⁻¹ = barB⁻¹ ∧
    barUsi * barSigma * barUsi⁻¹ = barSigma⁻¹ := by
  refine ⟨by decide, by decide,
    ⟨by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide⟩,
    by decide, by decide, by decide, by decide, by decide⟩

/-! ### 1.1: Exact Lehmer Coding (`Perm5 ≃ Fin 120`) and Fixed-Width 7-Bit Binary Codec -/

/-- Removes and returns the `k`-th element of a list of `Fin 5` values (defaulting to `0`). -/
def popAtFin5 : List (Fin 5) → Nat → Fin 5 × List (Fin 5)
  | [], _ => (0, [])
  | x :: xs, 0 => (x, xs)
  | x :: xs, k + 1 =>
      let res := popAtFin5 xs k
      (res.1, x :: res.2)

/-- Returns the 0-based index of `target` in a list of `Fin 5` values. -/
def indexInFin5 (target : Fin 5) : List (Fin 5) → Nat
  | [] => 0
  | x :: xs => if x = target then 0 else indexInFin5 target xs + 1

private theorem indexInFin5_lt_length (target : Fin 5) :
    ∀ xs : List (Fin 5), target ∈ xs → indexInFin5 target xs < xs.length
  | [], h => by cases h
  | x :: xs, h => by
      dsimp only [indexInFin5, List.length_cons]
      split_ifs with heq
      · omega
      · rcases List.mem_cons.mp h with rfl | hmem
        · exact absurd rfl heq
        · have ih := indexInFin5_lt_length target xs hmem; omega

private theorem popAtFin5_indexInFin5 (target : Fin 5) :
    ∀ xs : List (Fin 5), target ∈ xs →
      (popAtFin5 xs (indexInFin5 target xs)).1 = target ∧
      (popAtFin5 xs (indexInFin5 target xs)).2 = xs.erase target
  | [], h => by cases h
  | x :: xs, h => by
      dsimp only [indexInFin5]
      split_ifs with heq
      · subst heq
        simp [popAtFin5, List.erase_cons_head]
      · rcases List.mem_cons.mp h with rfl | hmem
        · exact absurd rfl heq
        · have ih := popAtFin5_indexInFin5 target xs hmem
          have hne : (x == target) = false := beq_false_of_ne heq
          simp only [popAtFin5, ih.1, ih.2, List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte,
            and_self]

private theorem mem_erase_of_ne {a b : Fin 5} {xs : List (Fin 5)}
    (ha : a ∈ xs) (hne : a ≠ b) : a ∈ xs.erase b := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
      rcases List.mem_cons.mp ha with rfl | hmem
      · have hxb : (a == b) = false := beq_false_of_ne hne
        simp [hxb]
      · simp only [List.erase_cons]
        split_ifs
        · exact hmem
        · exact List.mem_cons_of_mem _ (ih hmem)

private theorem length_erase_of_mem {a : Fin 5} {xs : List (Fin 5)} (ha : a ∈ xs) :
    (xs.erase a).length + 1 = xs.length := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
      simp only [List.erase_cons]
      split_ifs with hxb
      · simp
      · rcases List.mem_cons.mp ha with rfl | hmem
        · simp at hxb
        · have := ih hmem; simp only [List.length_cons]; omega

private theorem perm5_toFun_inj (p : Perm5) {i j : Fin 5} (h : p.toFun i = p.toFun j) : i = j := by
  have h1 := congrArg p.invFun h
  rwa [p.left_inv, p.left_inv] at h1

private theorem perm5_mem_init (i : Fin 5) : i ∈ ([0, 1, 2, 3, 4] : List (Fin 5)) := by
  fin_cases i <;> decide

/-- Encodes a permutation `p : Perm5` as its canonical Lehmer factorial rank in `Fin 120`. -/
def finOfPerm5 (p : Perm5) : Fin 120 :=
  let l0 : List (Fin 5) := [0, 1, 2, 3, 4]
  let d0 := indexInFin5 (p.toFun 0) l0
  let l1 := l0.erase (p.toFun 0)
  let d1 := indexInFin5 (p.toFun 1) l1
  let l2 := l1.erase (p.toFun 1)
  let d2 := indexInFin5 (p.toFun 2) l2
  let l3 := l2.erase (p.toFun 2)
  let d3 := indexInFin5 (p.toFun 3) l3
  ⟨d0 * 24 + d1 * 6 + d2 * 2 + d3, by
    have hm0 : p.toFun 0 ∈ l0 := perm5_mem_init (p.toFun 0)
    have h0 : d0 < 5 := indexInFin5_lt_length (p.toFun 0) l0 hm0
    have hl1 : l1.length = 4 := by
      have := length_erase_of_mem hm0
      change (l0.erase (p.toFun 0)).length = 4
      simp [l0] at this; omega
    have hm1 : p.toFun 1 ∈ l1 :=
      mem_erase_of_ne (perm5_mem_init _) fun heq => by
        have := perm5_toFun_inj p heq; cases this
    have h1 : d1 < 4 := by have := indexInFin5_lt_length (p.toFun 1) l1 hm1; omega
    have hl2 : l2.length = 3 := by
      have := length_erase_of_mem hm1
      change (l1.erase (p.toFun 1)).length = 3; omega
    have hm2 : p.toFun 2 ∈ l2 :=
      mem_erase_of_ne
        (mem_erase_of_ne (perm5_mem_init _) fun heq => by
          have := perm5_toFun_inj p heq; cases this)
        fun heq => by have := perm5_toFun_inj p heq; cases this
    have h2 : d2 < 3 := by have := indexInFin5_lt_length (p.toFun 2) l2 hm2; omega
    have hl3 : l3.length = 2 := by
      have := length_erase_of_mem hm2
      change (l2.erase (p.toFun 2)).length = 2; omega
    have hm3 : p.toFun 3 ∈ l3 :=
      mem_erase_of_ne
        (mem_erase_of_ne
          (mem_erase_of_ne (perm5_mem_init _) fun heq => by
            have := perm5_toFun_inj p heq; cases this)
          fun heq => by have := perm5_toFun_inj p heq; cases this)
        fun heq => by have := perm5_toFun_inj p heq; cases this
    have h3 : d3 < 2 := by have := indexInFin5_lt_length (p.toFun 3) l3 hm3; omega
    omega⟩

/-- Decodes a Lehmer factorial rank `k : Fin 120` into its 5-tuple `(v0, v1, v2, v3, v4)`. -/
def lehmerTuple (k : Nat) : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  let d0 := k / 24
  let r0 := k % 24
  let d1 := r0 / 6
  let r1 := r0 % 6
  let d2 := r1 / 2
  let d3 := r1 % 2
  let p0 := popAtFin5 [0, 1, 2, 3, 4] d0
  let p1 := popAtFin5 p0.2 d1
  let p2 := popAtFin5 p1.2 d2
  let p3 := popAtFin5 p2.2 d3
  let p4 := popAtFin5 p3.2 0
  (p0.1, p1.1, p2.1, p3.1, p4.1)

/-- Computes the inverse lookup function of a 5-element bijection table. -/
def invertFin5Table (f : Fin 5 → Fin 5) (y : Fin 5) : Fin 5 :=
  if f 0 = y then 0
  else if f 1 = y then 1
  else if f 2 = y then 2
  else if f 3 = y then 3
  else 4

private theorem lehmerTuple_bijective :
    ∀ k : Fin 120,
      let t := lehmerTuple k.val
      let f := fin5Table t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
      let g := invertFin5Table f
      (∀ i : Fin 5, g (f i) = i) ∧ (∀ i : Fin 5, f (g i) = i) := by
  decide

/-- Decodes a Lehmer factorial rank `k : Fin 120` back to a `Perm5`. -/
def perm5OfFin (k : Fin 120) : Perm5 :=
  let t := lehmerTuple k.val
  let f := fin5Table t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
  Perm5.ofTables f (invertFin5Table f) (lehmerTuple_bijective k).1 (lehmerTuple_bijective k).2

/-- Exact right-inverse law `finOfPerm5 (perm5OfFin k) = k` for all `120` ranks. -/
theorem finOfPerm5_perm5OfFin : ∀ k : Fin 120, finOfPerm5 (perm5OfFin k) = k := by
  decide

/-- Exact left-inverse law `perm5OfFin (finOfPerm5 p) = p` for every `p : Perm5`. -/
theorem perm5OfFin_finOfPerm5 (p : Perm5) : perm5OfFin (finOfPerm5 p) = p := by
  let l0 : List (Fin 5) := [0, 1, 2, 3, 4]
  let d0 := indexInFin5 (p.toFun 0) l0
  let l1 := l0.erase (p.toFun 0)
  let d1 := indexInFin5 (p.toFun 1) l1
  let l2 := l1.erase (p.toFun 1)
  let d2 := indexInFin5 (p.toFun 2) l2
  let l3 := l2.erase (p.toFun 2)
  let d3 := indexInFin5 (p.toFun 3) l3
  let l4 := l3.erase (p.toFun 3)
  have hm0 : p.toFun 0 ∈ l0 := perm5_mem_init _
  have h0 : d0 < 5 := indexInFin5_lt_length _ _ hm0
  have hl1 : l1.length = 4 := by
    have := length_erase_of_mem hm0
    change (l0.erase (p.toFun 0)).length = 4
    simp [l0] at this; omega
  have hm1 : p.toFun 1 ∈ l1 :=
    mem_erase_of_ne (perm5_mem_init _) fun h => by have := perm5_toFun_inj p h; cases this
  have h1 : d1 < 4 := by have := indexInFin5_lt_length _ _ hm1; omega
  have hl2 : l2.length = 3 := by
    have := length_erase_of_mem hm1
    change (l1.erase (p.toFun 1)).length = 3; omega
  have hm2 : p.toFun 2 ∈ l2 :=
    mem_erase_of_ne
      (mem_erase_of_ne (perm5_mem_init _) fun h => by have := perm5_toFun_inj p h; cases this)
      fun h => by have := perm5_toFun_inj p h; cases this
  have h2 : d2 < 3 := by have := indexInFin5_lt_length _ _ hm2; omega
  have hl3 : l3.length = 2 := by
    have := length_erase_of_mem hm2
    change (l2.erase (p.toFun 2)).length = 2; omega
  have hm3 : p.toFun 3 ∈ l3 :=
    mem_erase_of_ne
      (mem_erase_of_ne
        (mem_erase_of_ne (perm5_mem_init _) fun h => by have := perm5_toFun_inj p h; cases this)
        fun h => by have := perm5_toFun_inj p h; cases this)
      fun h => by have := perm5_toFun_inj p h; cases this
  have h3 : d3 < 2 := by have := indexInFin5_lt_length _ _ hm3; omega
  have hl4 : l4.length = 1 := by
    have := length_erase_of_mem hm3
    change (l3.erase (p.toFun 3)).length = 1; omega
  have hm4 : p.toFun 4 ∈ l4 :=
    mem_erase_of_ne
      (mem_erase_of_ne
        (mem_erase_of_ne
          (mem_erase_of_ne (perm5_mem_init _) fun h => by have := perm5_toFun_inj p h; cases this)
          fun h => by have := perm5_toFun_inj p h; cases this)
        fun h => by have := perm5_toFun_inj p h; cases this)
      fun h => by have := perm5_toFun_inj p h; cases this
  have hl4_eq : l4 = [p.toFun 4] := by
    cases h : l4 with
    | nil => rw [h] at hm4; cases hm4
    | cons a as =>
        cases as with
        | nil =>
            rw [h] at hm4
            have ha := List.mem_singleton.mp hm4
            subst ha; rfl
        | cons _ _ =>
            rw [h] at hl4; simp at hl4
  have hval : (finOfPerm5 p).val = d0 * 24 + d1 * 6 + d2 * 2 + d3 := rfl
  have hd0 : (finOfPerm5 p).val / 24 = d0 := by rw [hval]; omega
  have hr0 : (finOfPerm5 p).val % 24 = d1 * 6 + d2 * 2 + d3 := by rw [hval]; omega
  have hd1 : ((finOfPerm5 p).val % 24) / 6 = d1 := by rw [hr0]; omega
  have hr1 : ((finOfPerm5 p).val % 24) % 6 = d2 * 2 + d3 := by rw [hr0]; omega
  have hd2 : (((finOfPerm5 p).val % 24) % 6) / 2 = d2 := by rw [hr1]; omega
  have hd3 : (((finOfPerm5 p).val % 24) % 6) % 2 = d3 := by rw [hr1]; omega
  have hp0 := popAtFin5_indexInFin5 (p.toFun 0) l0 hm0
  have hp1 := popAtFin5_indexInFin5 (p.toFun 1) l1 hm1
  have hp2 := popAtFin5_indexInFin5 (p.toFun 2) l2 hm2
  have hp3 := popAtFin5_indexInFin5 (p.toFun 3) l3 hm3
  have htup : lehmerTuple (finOfPerm5 p).val =
      (p.toFun 0, p.toFun 1, p.toFun 2, p.toFun 3, p.toFun 4) := by
    dsimp only [lehmerTuple]
    rw [hd0, hd1, hd2, hd3]
    change (
      (popAtFin5 l0 d0).1,
      (popAtFin5 (popAtFin5 l0 d0).2 d1).1,
      (popAtFin5 (popAtFin5 (popAtFin5 l0 d0).2 d1).2 d2).1,
      (popAtFin5 (popAtFin5 (popAtFin5 (popAtFin5 l0 d0).2 d1).2 d2).2 d3).1,
      (popAtFin5 (popAtFin5 (popAtFin5 (popAtFin5 (popAtFin5 l0 d0).2 d1).2 d2).2 d3).2 0).1) = _
    rw [hp0.1, hp0.2, hp1.1, hp1.2, hp2.1, hp2.2, hp3.1, hp3.2]
    change (p.toFun 0, p.toFun 1, p.toFun 2, p.toFun 3, (popAtFin5 l4 0).1) = _
    rw [hl4_eq]; rfl
  apply Perm5.ext
  intro i
  change (fin5Table (lehmerTuple (finOfPerm5 p).val).1
    (lehmerTuple (finOfPerm5 p).val).2.1
    (lehmerTuple (finOfPerm5 p).val).2.2.1
    (lehmerTuple (finOfPerm5 p).val).2.2.2.1
    (lehmerTuple (finOfPerm5 p).val).2.2.2.2) i = p.toFun i
  rw [htup]
  fin_cases i <;> rfl

/-- Injectivity of `finOfPerm5`. -/
theorem finOfPerm5_inj {p q : Perm5} (h : finOfPerm5 p = finOfPerm5 q) : p = q := by
  have := congrArg perm5OfFin h
  rwa [perm5OfFin_finOfPerm5, perm5OfFin_finOfPerm5] at this

/-- `Perm5.id` has canonical Lehmer rank `0`. -/
@[simp] theorem finOfPerm5_id : finOfPerm5 Perm5.id = ⟨0, by decide⟩ := by
  decide

/-- Complete duplicate-free enumeration of all `120` elements of `S_5`. -/
def allPerm5 : List Perm5 :=
  (List.finRange 120).map perm5OfFin

/-- `allPerm5` has exact length `120`. -/
@[simp] theorem allPerm5_length : allPerm5.length = 120 := by
  simp [allPerm5]

/-- Every element of `S_5` belongs to `allPerm5`. -/
theorem mem_allPerm5 (p : Perm5) : p ∈ allPerm5 := by
  refine List.mem_map.mpr ⟨finOfPerm5 p, List.mem_finRange _, perm5OfFin_finOfPerm5 p⟩

/-- `allPerm5` contains no duplicate elements. -/
theorem allPerm5_nodup : allPerm5.Nodup := by
  dsimp only [allPerm5]
  refine List.Nodup.map (fun a b hab => ?_) (List.nodup_finRange 120)
  have := congrArg finOfPerm5 hab
  rwa [finOfPerm5_perm5OfFin, finOfPerm5_perm5OfFin] at this

/-- Little-endian 7-bit binary encoding of a natural number `< 128`. -/
def natTo7Bits (k : Nat) : Word :=
  [decide (k % 2 = 1),
   decide ((k / 2) % 2 = 1),
   decide ((k / 4) % 2 = 1),
   decide ((k / 8) % 2 = 1),
   decide ((k / 16) % 2 = 1),
   decide ((k / 32) % 2 = 1),
   decide ((k / 64) % 2 = 1)]

/-- Decodes the first 7 bits of a word `w` in little-endian binary into a natural number `< 128`. -/
def natOf7Bits (w : Word) : Nat :=
  (if lookup w 0 then 1 else 0) +
  (if lookup w 1 then 2 else 0) +
  (if lookup w 2 then 4 else 0) +
  (if lookup w 3 then 8 else 0) +
  (if lookup w 4 then 16 else 0) +
  (if lookup w 5 then 32 else 0) +
  (if lookup w 6 then 64 else 0)

/-- `natTo7Bits k` always has exact length `7`. -/
@[simp] theorem natTo7Bits_length (k : Nat) : (natTo7Bits k).length = 7 := rfl

private theorem natOf7Bits_natTo7Bits_fin : ∀ k : Fin 128, natOf7Bits (natTo7Bits k.val) = k.val := by
  decide

/-- Exact 7-bit round-trip identity `natOf7Bits (natTo7Bits k) = k` for `k < 128`. -/
theorem natOf7Bits_natTo7Bits (k : Nat) (hk : k < 128) : natOf7Bits (natTo7Bits k) = k :=
  natOf7Bits_natTo7Bits_fin ⟨k, hk⟩

/-- Fixed-width 7-bit binary encoding of a permutation `p : Perm5`. -/
def encodePerm5 (p : Perm5) : Word :=
  natTo7Bits (finOfPerm5 p).val

/-- Decodes a 7-bit word (or prefix) into `Perm5` (defaulting out-of-range codes `≥ 120` to `id`). -/
def decodePerm5 (w : Word) : Perm5 :=
  let k := natOf7Bits w
  if h : k < 120 then perm5OfFin ⟨k, h⟩ else Perm5.id

/-- Every `encodePerm5 p` has exact length `7`. -/
@[simp] theorem encodePerm5_length (p : Perm5) : (encodePerm5 p).length = 7 := rfl

/-- Exact round-trip decoding `decodePerm5 (encodePerm5 p) = p`. -/
@[simp] theorem decodePerm5_encodePerm5 (p : Perm5) : decodePerm5 (encodePerm5 p) = p := by
  dsimp only [decodePerm5, encodePerm5]
  have hlt : (finOfPerm5 p).val < 120 := (finOfPerm5 p).isLt
  have hrt : natOf7Bits (natTo7Bits (finOfPerm5 p).val) = (finOfPerm5 p).val :=
    natOf7Bits_natTo7Bits _ (by omega)
  simp only [hrt, hlt, ↓reduceDIte, Fin.eta, perm5OfFin_finOfPerm5]

/-- `encodePerm5 Perm5.id` is the all-`false` 7-bit word. -/
@[simp] theorem encodePerm5_id : encodePerm5 Perm5.id = List.replicate 7 false := by
  decide

/-- Non-identity characterization: `p ≠ Perm5.id` iff at least one of the 7 bits of
`encodePerm5 p` is `true`. -/
theorem encodePerm5_any_iff_ne_id (p : Perm5) :
    (encodePerm5 p).any id = decide (p ≠ Perm5.id) := by
  by_cases hp : p = Perm5.id
  · subst hp; decide
  · have hne : (finOfPerm5 p).val ≠ 0 := by
      intro h0
      apply hp
      apply finOfPerm5_inj
      exact Fin.ext (by simpa [finOfPerm5_id] using h0)
    have hlt : (finOfPerm5 p).val < 120 := (finOfPerm5 p).isLt
    have hbit : (natTo7Bits (finOfPerm5 p).val).any id = true := by
      dsimp only [natTo7Bits]
      simp only [List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.or_eq_true,
        decide_eq_true_eq]
      omega
    simp only [encodePerm5, hbit, ne_eq, hp, not_false_eq_true, decide_true]

/-- Decodes a 7-bit slice of `w` starting at bit offset `off` into `Perm5`. -/
def decodePerm5At (w : Word) (off : Nat) : Perm5 :=
  decodePerm5 (w.drop off)

/-- Slice congruence for `decodePerm5At`: depends only on bits `[off, off + 7)`. -/
theorem decodePerm5At_congr (w₁ w₂ : Word) (off₁ off₂ : Nat)
    (h : ∀ j < 7, lookup w₁ (off₁ + j) = lookup w₂ (off₂ + j)) :
    decodePerm5At w₁ off₁ = decodePerm5At w₂ off₂ := by
  dsimp only [decodePerm5At, decodePerm5]
  have hnat : natOf7Bits (w₁.drop off₁) = natOf7Bits (w₂.drop off₂) := by
    have hlu : ∀ j < 7, lookup (w₁.drop off₁) j = lookup (w₂.drop off₂) j := fun j hj => by
      dsimp only [lookup]
      rw [List.getElem?_drop, List.getElem?_drop]
      exact h j hj
    dsimp only [natOf7Bits]
    rw [hlu 0 (by decide), hlu 1 (by decide), hlu 2 (by decide), hlu 3 (by decide),
      hlu 4 (by decide), hlu 5 (by decide), hlu 6 (by decide)]
  simp only [hnat]

/-- Encodes a list of `S_5` elements into a flat bitstring of length `7 * ps.length`. -/
def encodePerm5List (ps : List Perm5) : Word :=
  ps.flatMap encodePerm5

/-- `encodePerm5List` has exact length `7 * ps.length`. -/
@[simp] theorem encodePerm5List_length : ∀ ps : List Perm5,
    (encodePerm5List ps).length = 7 * ps.length
  | [] => rfl
  | p :: ps => by
      simp only [encodePerm5List, List.flatMap_cons, List.length_append, encodePerm5_length,
        List.length_cons]
      have ih := encodePerm5List_length ps
      dsimp only [encodePerm5List] at ih
      omega

/-- `encodePerm5List` distributes over list append. -/
@[simp] theorem encodePerm5List_append (ps qs : List Perm5) :
    encodePerm5List (ps ++ qs) = encodePerm5List ps ++ encodePerm5List qs :=
  List.flatMap_append

/-- Decodes `m` consecutive 7-bit blocks from `w` starting at bit offset `off`. -/
def decodePerm5BlocksAux : Nat → Word → Nat → List Perm5
  | 0, _, _ => []
  | m + 1, w, off => decodePerm5At w off :: decodePerm5BlocksAux m w (off + 7)

/-- `decodePerm5BlocksAux m w off` always has exact length `m`. -/
@[simp] theorem decodePerm5BlocksAux_length : ∀ (m : Nat) (w : Word) (off : Nat),
    (decodePerm5BlocksAux m w off).length = m
  | 0, _, _ => rfl
  | m + 1, w, off => by
      simp only [decodePerm5BlocksAux, List.length_cons, decodePerm5BlocksAux_length m w (off + 7)]

/-- Slice congruence for `decodePerm5BlocksAux`. -/
theorem decodePerm5BlocksAux_congr :
    ∀ (m : Nat) (w₁ w₂ : Word) (off₁ off₂ : Nat),
      (∀ j < 7 * m, lookup w₁ (off₁ + j) = lookup w₂ (off₂ + j)) →
      decodePerm5BlocksAux m w₁ off₁ = decodePerm5BlocksAux m w₂ off₂
  | 0, _, _, _, _, _ => rfl
  | m + 1, w₁, w₂, off₁, off₂, h => by
      dsimp only [decodePerm5BlocksAux]
      congr 1
      · exact decodePerm5At_congr w₁ w₂ off₁ off₂ fun j hj => h j (by omega)
      · exact decodePerm5BlocksAux_congr m w₁ w₂ (off₁ + 7) (off₂ + 7) fun j hj => by
          simpa only [Nat.add_assoc] using h (7 + j) (by omega)

/-- Splitting law for `decodePerm5BlocksAux` over `a + b`. -/
theorem decodePerm5BlocksAux_add :
    ∀ (a b : Nat) (w : Word) (off : Nat),
      decodePerm5BlocksAux (a + b) w off =
        decodePerm5BlocksAux a w off ++ decodePerm5BlocksAux b w (off + 7 * a)
  | 0, b, w, off => by simp [decodePerm5BlocksAux]
  | a + 1, b, w, off => by
      rw [Nat.succ_add]
      dsimp only [decodePerm5BlocksAux]
      rw [decodePerm5BlocksAux_add a b w (off + 7), List.cons_append,
        show off + 7 + 7 * a = off + 7 * (a + 1) by omega]

/-- Decodes a binary word `w` into `w.length / 7` elements of `S_5`. -/
def decodePerm5Blocks (w : Word) : List Perm5 :=
  decodePerm5BlocksAux (w.length / 7) w 0

/-- Exact round-trip decoding `decodePerm5Blocks (encodePerm5List ps) = ps`. -/
theorem decodePerm5Blocks_encodePerm5List (ps : List Perm5) :
    decodePerm5Blocks (encodePerm5List ps) = ps := by
  dsimp only [decodePerm5Blocks]
  rw [encodePerm5List_length, Nat.mul_div_right _ (by decide : 0 < 7)]
  have haux : ∀ (qs : List Perm5) (pre suf : Word),
      decodePerm5BlocksAux qs.length (pre ++ encodePerm5List qs ++ suf) pre.length = qs := by
    intro qs
    induction qs with
    | nil => intro pre suf; rfl
    | cons p qs ih =>
        intro pre suf
        simp only [List.length_cons, decodePerm5BlocksAux]
        congr 1
        · have h7 : decodePerm5At (pre ++ encodePerm5List (p :: qs) ++ suf) pre.length =
              decodePerm5At (encodePerm5 p) 0 :=
            decodePerm5At_congr _ _ pre.length 0 fun j hj => by
              dsimp only [lookup, encodePerm5List]
              rw [List.flatMap_cons, List.append_assoc, List.append_assoc,
                List.getElem?_append_right (Nat.le_add_right pre.length j),
                Nat.add_sub_cancel_left,
                List.getElem?_append_left (by rw [encodePerm5_length]; exact hj),
                Nat.zero_add]
          rw [h7]
          exact decodePerm5_encodePerm5 p
        · have hre : pre ++ encodePerm5List (p :: qs) ++ suf =
              (pre ++ encodePerm5 p) ++ encodePerm5List qs ++ suf := by
            simp [encodePerm5List, List.flatMap_cons, List.append_assoc]
          have hlen : (pre ++ encodePerm5 p).length = pre.length + 7 := by
            rw [List.length_append, encodePerm5_length]
          rw [hre, ← hlen]
          exact ih (pre ++ encodePerm5 p) suf
  simpa using haux ps [] []

/-- `decodePerm5Blocks` distributes over concatenation when the left word has length divisible by 7. -/
theorem decodePerm5Blocks_append (w₁ w₂ : Word) (h₁ : w₁.length % 7 = 0) :
    decodePerm5Blocks (w₁ ++ w₂) = decodePerm5Blocks w₁ ++ decodePerm5Blocks w₂ := by
  dsimp only [decodePerm5Blocks]
  have hdiv : (w₁ ++ w₂).length / 7 = w₁.length / 7 + w₂.length / 7 := by
    rw [List.length_append]; omega
  rw [hdiv, decodePerm5BlocksAux_add, Nat.zero_add]
  have hmul : 7 * (w₁.length / 7) = w₁.length := by omega
  rw [hmul]
  congr 1
  · exact decodePerm5BlocksAux_congr (w₁.length / 7) (w₁ ++ w₂) w₁ 0 0 fun j hj => by
      dsimp only [lookup]; rw [Nat.zero_add, List.getElem?_append_left (by omega)]
  · exact decodePerm5BlocksAux_congr (w₂.length / 7) (w₁ ++ w₂) w₂ w₁.length 0 fun j _ => by
      dsimp only [lookup]; rw [Nat.zero_add, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left]

/-! ## Section 2: `S_5` Word Problem (`wordProblemS5Word`) & Unconditional `NC¹`-Completeness -/

/-- Iterated group product in `S_5`: `wordProblemS5 [g₁, ..., g_m] = g₁ * ... * g_m`. -/
def wordProblemS5 (ps : List Perm5) : Perm5 :=
  ps.foldl (· * ·) Perm5.id

private theorem wordProblemS5_shift (ps : List Perm5) (init : Perm5) :
    ps.foldl (· * ·) init = init * wordProblemS5 ps := by
  induction ps generalizing init with
  | nil => exact (Perm5.mul_id init).symm
  | cons p ps ih =>
      simp only [wordProblemS5, List.foldl_cons, Perm5.id_mul] at ih ⊢
      rw [ih (init * p), ih p, Perm5.mul_assoc]

/-- `wordProblemS5 [] = Perm5.id`. -/
@[simp] theorem wordProblemS5_nil : wordProblemS5 [] = Perm5.id := rfl

/-- `wordProblemS5 (p :: ps) = p * wordProblemS5 ps`. -/
@[simp] theorem wordProblemS5_cons (p : Perm5) (ps : List Perm5) :
    wordProblemS5 (p :: ps) = p * wordProblemS5 ps := by
  conv_lhs => dsimp only [wordProblemS5]
  rw [List.foldl_cons, Perm5.id_mul, wordProblemS5_shift]

/-- Homomorphism law `wordProblemS5 (ps ++ qs) = wordProblemS5 ps * wordProblemS5 qs`. -/
theorem wordProblemS5_append (ps qs : List Perm5) :
    wordProblemS5 (ps ++ qs) = wordProblemS5 ps * wordProblemS5 qs := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [ih, Perm5.mul_assoc]

/-- Padding a sequence with copies of `Perm5.id` leaves `wordProblemS5` invariant. -/
theorem wordProblemS5_replicate_id : ∀ k : Nat, wordProblemS5 (List.replicate k Perm5.id) = Perm5.id
  | 0 => rfl
  | k + 1 => by
      rw [List.replicate_succ, wordProblemS5_cons, Perm5.id_mul, wordProblemS5_replicate_id k]

/-- Canonical decision language for the `S_5` word problem: accepts a binary word `w` iff
`7 ∣ w.length` and the iterated `S_5` product of its 7-bit blocks is non-identity. -/
def wordProblemS5Word (w : Word) : Bool :=
  if w.length % 7 == 0 then
    decide (wordProblemS5 (decodePerm5Blocks w) ≠ Perm5.id)
  else
    false

/-- Exact specification of `wordProblemS5Word` on encoded `S_5` sequences. -/
theorem wordProblemS5Word_encodePerm5List (ps : List Perm5) :
    wordProblemS5Word (encodePerm5List ps) = decide (wordProblemS5 ps ≠ Perm5.id) := by
  dsimp only [wordProblemS5Word]
  have hmod : (encodePerm5List ps).length % 7 = 0 := by
    rw [encodePerm5List_length]; omega
  simp only [hmod, beq_self_eq_true, ↓reduceIte, decodePerm5Blocks_encodePerm5List]

/-! ### 2.1: Upper Bound `wordProblemS5Word ∈ NC¹` via Balanced `5 × 5` Permutation-Matrix Trees -/

/-- Builds a 7-level binary multiplexer decision tree `NC1Formula` over input bits
`[off, off + 7)` implementing any Boolean predicate `f : Nat → Bool` on 7-bit little-endian codes. -/
def decode7BitTreeNC1 (off : Nat) (f : Nat → Bool) : Nat → Nat → NC1Formula
  | 0, acc => .const (f acc)
  | k + 1, acc =>
      nc1Mux (.input (off + k))
        (decode7BitTreeNC1 off f k (acc + 2 ^ k))
        (decode7BitTreeNC1 off f k acc)

private theorem eval_decode7BitTreeNC1 (off : Nat) (f : Nat → Bool) (w : Word) :
    ∀ (k acc : Nat),
      (decode7BitTreeNC1 off f k acc).eval w =
        f (acc + (List.range k).foldl
          (fun s j => s + if lookup w (off + j) then 2 ^ j else 0) 0)
  | 0, acc => by simp [decode7BitTreeNC1, NC1Formula.eval]
  | k + 1, acc => by
      dsimp only [decode7BitTreeNC1, nc1Mux, NC1Formula.eval]
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases hbit : lookup w (off + k)
      · simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact eval_decode7BitTreeNC1 off f w k acc
      · simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false, ↓reduceIte]
        rw [eval_decode7BitTreeNC1 off f w k (acc + 2 ^ k)]
        congr 1; omega

private theorem valid_decode7BitTreeNC1 (n off : Nat) (f : Nat → Bool) :
    ∀ (k acc : Nat), off + k ≤ n → (decode7BitTreeNC1 off f k acc).valid n = true
  | 0, _, _ => rfl
  | k + 1, acc, hle => by
      have hk : decide (off + k < n) = true := decide_eq_true (by omega)
      have h1 := valid_decode7BitTreeNC1 n off f k (acc + 2 ^ k) (by omega)
      have h2 := valid_decode7BitTreeNC1 n off f k acc (by omega)
      simp only [decode7BitTreeNC1, nc1Mux, NC1Formula.valid, hk, h1, h2, Bool.and_self]

private theorem depth_decode7BitTreeNC1_le (off : Nat) (f : Nat → Bool) :
    ∀ (k acc : Nat), (decode7BitTreeNC1 off f k acc).depth ≤ 2 * k
  | 0, _ => Nat.le_refl 0
  | k + 1, acc => by
      have h1 := depth_decode7BitTreeNC1_le off f k (acc + 2 ^ k)
      have h2 := depth_decode7BitTreeNC1_le off f k acc
      dsimp only [decode7BitTreeNC1, nc1Mux, NC1Formula.depth]
      omega

private theorem size_decode7BitTreeNC1_le (off : Nat) (f : Nat → Bool) :
    ∀ (k acc : Nat), (decode7BitTreeNC1 off f k acc).size + 6 ≤ 7 * 2 ^ k
  | 0, _ => by dsimp only [decode7BitTreeNC1, NC1Formula.size]; decide
  | k + 1, acc => by
      have h1 := size_decode7BitTreeNC1_le off f k (acc + 2 ^ k)
      have h2 := size_decode7BitTreeNC1_le off f k acc
      dsimp only [decode7BitTreeNC1, nc1Mux, NC1Formula.size]
      rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- Predicate `(decodePerm5At w off).toFun i = k` as a function of the 7-bit integer code `code`. -/
def perm5CodeMatEntry (i k : Fin 5) (code : Nat) : Bool :=
  let p := if h : code < 120 then perm5OfFin ⟨code, h⟩ else Perm5.id
  decide (p.toFun i = k)

private theorem eval_decode7BitTreeNC1_mat (w : Word) (off : Nat) (i k : Fin 5) :
    (decode7BitTreeNC1 off (perm5CodeMatEntry i k) 7 0).eval w =
      decide ((decodePerm5At w off).toFun i = k) := by
  rw [eval_decode7BitTreeNC1]
  have hsum : 0 + (List.range 7).foldl
      (fun s j => s + if lookup w (off + j) then 2 ^ j else 0) 0 =
      natOf7Bits (w.drop off) := by
    have hlu : ∀ j : Nat, lookup (w.drop off) j = lookup w (off + j) := fun j => by
      dsimp only [lookup]; rw [List.getElem?_drop]
    dsimp only [natOf7Bits]
    simp only [hlu, List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons,
      List.foldl_nil, Nat.zero_add,
      show (2 ^ 0 : Nat) = 1 from rfl, show (2 ^ 1 : Nat) = 2 from rfl,
      show (2 ^ 2 : Nat) = 4 from rfl, show (2 ^ 3 : Nat) = 8 from rfl,
      show (2 ^ 4 : Nat) = 16 from rfl, show (2 ^ 5 : Nat) = 32 from rfl,
      show (2 ^ 6 : Nat) = 64 from rfl]
  rw [hsum]
  rfl

/-- Balanced 5-way disjunction of `NC1Formula`s (depth `+3`, size `∑ s_j + 4`). -/
def nc1Or5 (f0 f1 f2 f3 f4 : NC1Formula) : NC1Formula :=
  .or (.or (.or f0 f1) (.or f2 f3)) f4

private theorem eval_nc1Or5 (w : Word) (f0 f1 f2 f3 f4 : NC1Formula) :
    (nc1Or5 f0 f1 f2 f3 f4).eval w =
      (f0.eval w || f1.eval w || f2.eval w || f3.eval w || f4.eval w) := by
  dsimp only [nc1Or5, NC1Formula.eval]
  cases f0.eval w <;> cases f1.eval w <;> cases f2.eval w <;>
    cases f3.eval w <;> cases f4.eval w <;> rfl

private theorem valid_nc1Or5 (n : Nat) {f0 f1 f2 f3 f4 : NC1Formula}
    (h0 : f0.valid n = true) (h1 : f1.valid n = true) (h2 : f2.valid n = true)
    (h3 : f3.valid n = true) (h4 : f4.valid n = true) :
    (nc1Or5 f0 f1 f2 f3 f4).valid n = true := by
  simp only [nc1Or5, NC1Formula.valid, h0, h1, h2, h3, h4, Bool.and_self]

private theorem depth_nc1Or5_le (f0 f1 f2 f3 f4 : NC1Formula) (D : Nat)
    (h0 : f0.depth ≤ D) (h1 : f1.depth ≤ D) (h2 : f2.depth ≤ D)
    (h3 : f3.depth ≤ D) (h4 : f4.depth ≤ D) :
    (nc1Or5 f0 f1 f2 f3 f4).depth ≤ D + 3 := by
  dsimp only [nc1Or5, NC1Formula.depth]; omega

private theorem size_nc1Or5 (f0 f1 f2 f3 f4 : NC1Formula) :
    (nc1Or5 f0 f1 f2 f3 f4).size = f0.size + f1.size + f2.size + f3.size + f4.size + 4 := by
  dsimp only [nc1Or5, NC1Formula.size]; omega

/-- Balanced binary-tree `NC1Formula` computing entry `(i, k)` of the `5 × 5` permutation matrix
of the product of `2^h` elements starting at block index `start` (padding indices `≥ m` with `id`). -/
def evalS5MatNC1 (m : Nat) : Nat → Nat → Fin 5 → Fin 5 → NC1Formula
  | 0, start, i, k =>
      if start < m then
        decode7BitTreeNC1 (7 * start) (perm5CodeMatEntry i k) 7 0
      else
        .const (decide (i = k))
  | h + 1, start, i, k =>
      let L (a b : Fin 5) := evalS5MatNC1 m h start a b
      let R (a b : Fin 5) := evalS5MatNC1 m h (start + 2 ^ h) a b
      nc1Or5
        (.and (R i 0) (L 0 k))
        (.and (R i 1) (L 1 k))
        (.and (R i 2) (L 2 k))
        (.and (R i 3) (L 3 k))
        (.and (R i 4) (L 4 k))

/-- Product of `len` blocks of `w` starting at block index `start`, padding indices `≥ m` with `id`. -/
def paddedS5SliceProd (m : Nat) (w : Word) (start : Nat) : Nat → Perm5
  | 0 => Perm5.id
  | len + 1 =>
      let cur := if start < m then decodePerm5At w (7 * start) else Perm5.id
      cur * paddedS5SliceProd m w (start + 1) len

private theorem paddedS5SliceProd_add (m : Nat) (w : Word) :
    ∀ (a b start : Nat),
      paddedS5SliceProd m w start (a + b) =
        paddedS5SliceProd m w start a * paddedS5SliceProd m w (start + a) b
  | 0, b, start => by simp [paddedS5SliceProd]
  | a + 1, b, start => by
      rw [Nat.succ_add]
      dsimp only [paddedS5SliceProd]
      rw [paddedS5SliceProd_add m w a b (start + 1), Perm5.mul_assoc,
        show start + 1 + a = start + (a + 1) by omega]

private theorem paddedS5SliceProd_eq_wordProblemS5 (m : Nat) (w : Word) :
    ∀ (len start : Nat), start + len ≤ m →
      paddedS5SliceProd m w start len =
        wordProblemS5 (decodePerm5BlocksAux len w (7 * start))
  | 0, _, _ => rfl
  | len + 1, start, hle => by
      have hlt : start < m := by omega
      dsimp only [paddedS5SliceProd, decodePerm5BlocksAux]
      simp only [hlt, ↓reduceIte]
      rw [wordProblemS5_cons, paddedS5SliceProd_eq_wordProblemS5 m w len (start + 1) (by omega),
        show 7 * (start + 1) = 7 * start + 7 by omega]

private theorem paddedS5SliceProd_eq_id_of_ge (m : Nat) (w : Word) :
    ∀ (len start : Nat), m ≤ start → paddedS5SliceProd m w start len = Perm5.id
  | 0, _, _ => rfl
  | len + 1, start, hge => by
      have hnot : ¬ start < m := by omega
      dsimp only [paddedS5SliceProd]
      simp only [hnot, ↓reduceIte]
      rw [Perm5.id_mul, paddedS5SliceProd_eq_id_of_ge m w len (start + 1) (by omega)]

private theorem perm5_mul_toFun_eq_iff (p q : Perm5) (i k : Fin 5) :
    decide ((p * q).toFun i = k) =
      ((decide (q.toFun i = 0) && decide (p.toFun 0 = k)) ||
       (decide (q.toFun i = 1) && decide (p.toFun 1 = k)) ||
       (decide (q.toFun i = 2) && decide (p.toFun 2 = k)) ||
       (decide (q.toFun i = 3) && decide (p.toFun 3 = k)) ||
       (decide (q.toFun i = 4) && decide (p.toFun 4 = k))) := by
  change decide (p.toFun (q.toFun i) = k) = _
  generalize q.toFun i = j
  fin_cases j <;> simp

private theorem eval_evalS5MatNC1 (m : Nat) (w : Word) :
    ∀ (h start : Nat) (i k : Fin 5),
      (evalS5MatNC1 m h start i k).eval w =
        decide ((paddedS5SliceProd m w start (2 ^ h)).toFun i = k)
  | 0, start, i, k => by
      simp only [evalS5MatNC1, paddedS5SliceProd, Nat.pow_zero, Perm5.mul_id]
      split_ifs with hlt
      · exact eval_decode7BitTreeNC1_mat w (7 * start) i k
      · rfl
  | h + 1, start, i, k => by
      dsimp only [evalS5MatNC1]
      rw [eval_nc1Or5]
      simp only [NC1Formula.eval, eval_evalS5MatNC1 m w h]
      rw [Nat.pow_succ, Nat.mul_two, paddedS5SliceProd_add]
      exact (perm5_mul_toFun_eq_iff _ _ i k).symm

private theorem valid_evalS5MatNC1 (m : Nat) :
    ∀ (h start : Nat) (i k : Fin 5), (evalS5MatNC1 m h start i k).valid (7 * m) = true
  | 0, start, i, k => by
      dsimp only [evalS5MatNC1]
      split_ifs with hlt
      · exact valid_decode7BitTreeNC1 (7 * m) (7 * start) _ 7 0 (by omega)
      · rfl
  | h + 1, start, i, k => by
      dsimp only [evalS5MatNC1]
      apply valid_nc1Or5 <;>
        simp only [NC1Formula.valid, valid_evalS5MatNC1 m h, Bool.and_self]

private theorem depth_evalS5MatNC1_le (m : Nat) :
    ∀ (h start : Nat) (i k : Fin 5), (evalS5MatNC1 m h start i k).depth ≤ 4 * h + 14
  | 0, start, i, k => by
      dsimp only [evalS5MatNC1]
      split_ifs
      · exact depth_decode7BitTreeNC1_le _ _ 7 0
      · exact Nat.zero_le _
  | h + 1, start, i, k => by
      dsimp only [evalS5MatNC1]
      have hterm : ∀ j : Fin 5,
          (NC1Formula.and (evalS5MatNC1 m h (start + 2 ^ h) i j)
            (evalS5MatNC1 m h start j k)).depth ≤ 4 * h + 15 := fun j => by
        have h1 := depth_evalS5MatNC1_le m h (start + 2 ^ h) i j
        have h2 := depth_evalS5MatNC1_le m h start j k
        dsimp only [NC1Formula.depth]; omega
      have hle := depth_nc1Or5_le _ _ _ _ _ (4 * h + 15)
        (hterm 0) (hterm 1) (hterm 2) (hterm 3) (hterm 4)
      omega

private theorem size_evalS5MatNC1_le (m : Nat) :
    ∀ (h start : Nat) (i k : Fin 5), (evalS5MatNC1 m h start i k).size ≤ 896 * 16 ^ h
  | 0, start, i, k => by
      dsimp only [evalS5MatNC1]
      split_ifs
      · have h := size_decode7BitTreeNC1_le (7 * start) (perm5CodeMatEntry i k) 7 0
        omega
      · simp [NC1Formula.size]
  | h + 1, start, i, k => by
      dsimp only [evalS5MatNC1]
      rw [size_nc1Or5]
      have hterm : ∀ j : Fin 5,
          (NC1Formula.and (evalS5MatNC1 m h (start + 2 ^ h) i j)
            (evalS5MatNC1 m h start j k)).size ≤ 1792 * 16 ^ h + 1 := fun j => by
        have h1 := size_evalS5MatNC1_le m h (start + 2 ^ h) i j
        have h2 := size_evalS5MatNC1_le m h start j k
        dsimp only [NC1Formula.size]; omega
      have h0 := hterm 0; have h1 := hterm 1; have h2 := hterm 2
      have h3 := hterm 3; have h4 := hterm 4
      have hp : 1 ≤ 16 ^ h := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]
      omega

/-- Explicit `NC1Formula` deciding `wordProblemS5Word` on input length `n`. -/
def wordProblemS5NC1 (n : Nat) : NC1Formula :=
  if n % 7 == 0 then
    let m := n / 7
    let h := Nat.log2 (m + 1) + 1
    nc1Or5
      (.neg (evalS5MatNC1 m h 0 0 0))
      (.neg (evalS5MatNC1 m h 0 1 1))
      (.neg (evalS5MatNC1 m h 0 2 2))
      (.neg (evalS5MatNC1 m h 0 3 3))
      (.neg (evalS5MatNC1 m h 0 4 4))
  else
    .const false

private theorem perm5_ne_id_iff_diag (p : Perm5) :
    decide (p ≠ Perm5.id) =
      (!decide (p.toFun 0 = 0) || !decide (p.toFun 1 = 1) ||
       !decide (p.toFun 2 = 2) || !decide (p.toFun 3 = 3) ||
       !decide (p.toFun 4 = 4)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    apply Perm5.ext; intro i
    match i with
    | ⟨0, _⟩ => exact hall.1.1.1.1
    | ⟨1, _⟩ => exact hall.1.1.1.2
    | ⟨2, _⟩ => exact hall.1.1.2
    | ⟨3, _⟩ => exact hall.1.2
    | ⟨4, _⟩ => exact hall.2
  · intro hor heq
    subst heq
    rcases hor with (((h | h) | h) | h) | h <;> exact h rfl

private theorem nat_log2_mono {a b : Nat} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_contra hlt
  have hgt : Nat.log2 b < Nat.log2 a := Nat.lt_of_not_le hlt
  have ha : a ≠ 0 := by intro h0; subst h0; simp at hgt
  have h1 : 2 ^ Nat.log2 a ≤ a := (Nat.le_log2 ha).mp (Nat.le_refl _)
  have hb : b ≠ 0 := by omega
  have h2 : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
  have h3 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a := Nat.pow_le_pow_right (by decide) hgt
  omega

/-- **Upper Bound (`wordProblemS5_in_nc1`):** `wordProblemS5Word` lies in `InNC1`
(depth `≤ 4 * log₂(n + 2) + 21`, size `≤ 80000 * (n + 2)^4`). -/
theorem wordProblemS5_in_nc1 : InNC1 wordProblemS5Word := by
  refine ⟨4, 21, 80000, 4, wordProblemS5NC1, fun n => ?_, fun n => ?_, fun n => ?_, fun n x hx => ?_⟩
  · dsimp only [wordProblemS5NC1]
    split_ifs with hmod
    · have hm : 7 * (n / 7) = n := by have := eq_of_beq hmod; omega
      have hval : ∀ i : Fin 5,
          (NC1Formula.neg (evalS5MatNC1 (n / 7) (Nat.log2 (n / 7 + 1) + 1) 0 i i)).valid n = true :=
        fun i => by
          dsimp only [NC1Formula.valid]
          have hv := valid_evalS5MatNC1 (n / 7) (Nat.log2 (n / 7 + 1) + 1) 0 i i
          rwa [hm] at hv
      exact valid_nc1Or5 n (hval 0) (hval 1) (hval 2) (hval 3) (hval 4)
    · rfl
  · dsimp only [wordProblemS5NC1]
    split_ifs with hmod
    · have hlog : Nat.log2 (n / 7 + 1) ≤ Nat.log2 (n + 2) := nat_log2_mono (by omega)
      let m := n / 7
      let h := Nat.log2 (m + 1) + 1
      have hd : ∀ i : Fin 5, (NC1Formula.neg (evalS5MatNC1 m h 0 i i)).depth ≤ 4 * h + 14 :=
        fun i => depth_evalS5MatNC1_le m h 0 i i
      have hle := depth_nc1Or5_le
        (.neg (evalS5MatNC1 m h 0 0 0))
        (.neg (evalS5MatNC1 m h 0 1 1))
        (.neg (evalS5MatNC1 m h 0 2 2))
        (.neg (evalS5MatNC1 m h 0 3 3))
        (.neg (evalS5MatNC1 m h 0 4 4))
        (4 * h + 14) (hd 0) (hd 1) (hd 2) (hd 3) (hd 4)
      dsimp only [h, m] at hle
      omega
    · exact Nat.zero_le _
  · dsimp only [wordProblemS5NC1]
    split_ifs with hmod
    · rw [size_nc1Or5]
      have h0 := size_evalS5MatNC1_le (n / 7) (Nat.log2 (n / 7 + 1) + 1) 0 0 0
      have h1 := size_evalS5MatNC1_le (n / 7) (Nat.log2 (n / 7 + 1) + 1) 0 1 1
      have h2 := size_evalS5MatNC1_le (n / 7) (Nat.log2 (n / 7 + 1) + 1) 0 2 2
      have h3 := size_evalS5MatNC1_le (n / 7) (Nat.log2 (n / 7 + 1) + 1) 0 3 3
      have h4 := size_evalS5MatNC1_le (n / 7) (Nat.log2 (n / 7 + 1) + 1) 0 4 4
      have hlog : Nat.log2 (n / 7 + 1) ≤ Nat.log2 (n + 2) := nat_log2_mono (by omega)
      have h2le : 2 ^ Nat.log2 (n / 7 + 1) ≤ n + 2 :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide) hlog)
          ((Nat.le_log2 (by omega)).mp (Nat.le_refl _))
      have h16 : 16 ^ (Nat.log2 (n / 7 + 1) + 1) ≤ 16 * (n + 2) ^ 4 := by
        rw [Nat.pow_succ, Nat.mul_comm _ 16]
        have heq : 16 ^ Nat.log2 (n / 7 + 1) = (2 ^ Nat.log2 (n / 7 + 1)) ^ 4 := by
          rw [← Nat.pow_mul, Nat.mul_comm _ 4, Nat.pow_mul]
        rw [heq]
        exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left h2le 4)
      have hp : 1 ≤ (n + 2) ^ 4 := Nat.pow_pos (by omega)
      dsimp only [NC1Formula.size]
      omega
    · have hp : 1 ≤ (n + 2) ^ 4 := Nat.pow_pos (by omega)
      dsimp only [NC1Formula.size]; omega
  · have hlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
    dsimp only [wordProblemS5NC1, wordProblemS5Word]
    rw [hlen]
    split_ifs with hmod
    · rw [eval_nc1Or5]
      simp only [NC1Formula.eval, eval_evalS5MatNC1]
      rw [← perm5_ne_id_iff_diag]
      congr 2
      let m := n / 7
      let h := Nat.log2 (m + 1) + 1
      have hle : m ≤ 2 ^ h := by
        have hlt : m + 1 < 2 ^ h := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
        omega
      have hsplit : 2 ^ h = m + (2 ^ h - m) := by omega
      rw [hsplit, paddedS5SliceProd_add,
        paddedS5SliceProd_eq_wordProblemS5 m x m 0 (by omega),
        paddedS5SliceProd_eq_id_of_ge m x (2 ^ h - m) (0 + m) (by omega),
        Perm5.mul_id]
      dsimp only [decodePerm5Blocks]
      rw [hlen]
    · rfl

/-- `wordProblemS5Word` lies in `InAlogtime`. -/
theorem wordProblemS5_in_alogtime : InAlogtime wordProblemS5Word :=
  (inAlogtime_iff_inNC1 wordProblemS5Word).mpr wordProblemS5_in_nc1

/-! ### 2.2: Barrington (1989) `4^d` Commutator Compilation & `NC¹`-Completeness of `S_5` -/

/-- A single width-5 permutation branching-program instruction testing bit projection `cond`. -/
structure BarringtonInstr : Type where
  -- Input bit projection tested by the instruction.
  cond : BitProj
  -- Group element emitted when `cond` evaluates to `false`.
  onFalse : Perm5
  -- Group element emitted when `cond` evaluates to `true`.
  onTrue : Perm5
  deriving DecidableEq

/-- Evaluates a `BarringtonInstr` on input word `x`. -/
def BarringtonInstr.eval (x : Word) (ins : BarringtonInstr) : Perm5 :=
  if ins.cond.eval x then ins.onTrue else ins.onFalse

/-- Checks that the `cond` bit projection of a `BarringtonInstr` is valid on `n` input bits. -/
def BarringtonInstr.valid (n : Nat) (ins : BarringtonInstr) : Bool :=
  ins.cond.valid n

/-- Evaluates a list of `BarringtonInstr`s as an iterated `S_5` product. -/
def evalBarrington (x : Word) (prog : List BarringtonInstr) : Perm5 :=
  wordProblemS5 (prog.map (BarringtonInstr.eval x))

private theorem evalBarrington_append (x : Word) (p₁ p₂ : List BarringtonInstr) :
    evalBarrington x (p₁ ++ p₂) = evalBarrington x p₁ * evalBarrington x p₂ := by
  dsimp only [evalBarrington]; rw [List.map_append, wordProblemS5_append]

/-- Right-multiplies the final instruction of a nonempty `BarringtonInstr` program by `c`
without increasing program length. -/
def mulLastInstr (c : Perm5) : List BarringtonInstr → List BarringtonInstr
  | [] => []
  | [ins] => [{ ins with onFalse := ins.onFalse * c, onTrue := ins.onTrue * c }]
  | ins :: rest => ins :: mulLastInstr c rest

private theorem mulLastInstr_length (c : Perm5) :
    ∀ prog : List BarringtonInstr, (mulLastInstr c prog).length = prog.length
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
      dsimp only [mulLastInstr, List.length_cons]
      exact congrArg Nat.succ (mulLastInstr_length c (b :: rest))

private theorem mulLastInstr_valid (n : Nat) (c : Perm5) :
    ∀ prog : List BarringtonInstr,
      (∀ ins ∈ prog, ins.valid n = true) →
      ∀ ins ∈ mulLastInstr c prog, ins.valid n = true
  | [], _, _, h => by cases h
  | [ins], h, ins', h' => by
      have heq := List.mem_singleton.mp h'
      subst heq
      exact h ins List.mem_cons_self
  | ins :: b :: rest, h, ins', h' => by
      rcases List.mem_cons.mp h' with rfl | hmem
      · exact h ins' List.mem_cons_self
      · exact mulLastInstr_valid n c (b :: rest)
          (fun x hx => h x (List.mem_cons_of_mem _ hx)) ins' hmem

private theorem evalBarrington_mulLastInstr (x : Word) (c : Perm5) :
    ∀ prog : List BarringtonInstr, prog ≠ [] →
      evalBarrington x (mulLastInstr c prog) = evalBarrington x prog * c
  | [], h => absurd rfl h
  | [ins], _ => by
      simp only [mulLastInstr, evalBarrington, List.map_cons, List.map_nil, wordProblemS5_cons,
        wordProblemS5_nil, Perm5.mul_id, BarringtonInstr.eval]
      cases ins.cond.eval x <;> rfl
  | ins :: b :: rest, _ => by
      dsimp only [mulLastInstr, evalBarrington]
      rw [List.map_cons, List.map_cons, wordProblemS5_cons, wordProblemS5_cons]
      have ih := evalBarrington_mulLastInstr x c (b :: rest) (List.cons_ne_nil _ _)
      dsimp only [evalBarrington] at ih
      rw [ih, Perm5.mul_assoc]

/-- **Barrington's (1989) Commutator Compiler (`barringtonCompile`):**
Compiles any `NC1Formula` `F` and conjugator `g : Perm5` into a length-`≤ 4 ^ F.depth`
nonempty program of `BarringtonInstr`s evaluating to `g * barSigma * g⁻¹` when `F.eval x = true`
and `Perm5.id` when `F.eval x = false`. -/
def barringtonCompile : NC1Formula → Perm5 → List BarringtonInstr
  | .const false, _ => [⟨.const false, Perm5.id, Perm5.id⟩]
  | .const true, g => [⟨.const false, g * barSigma * g⁻¹, g * barSigma * g⁻¹⟩]
  | .input i, g => [⟨.bit i, Perm5.id, g * barSigma * g⁻¹⟩]
  | .neg f, g => mulLastInstr (g * barSigma * g⁻¹) (barringtonCompile f (g * barUsi))
  | .and f₁ f₂, g =>
      barringtonCompile f₁ (g * barUa) ++
      barringtonCompile f₂ (g * barUb) ++
      barringtonCompile f₁ (g * barUai) ++
      barringtonCompile f₂ (g * barUbi)
  | .or f₁ f₂, g =>
      let negAnd :=
        mulLastInstr ((g * barUsi) * barUa * barSigma * ((g * barUsi) * barUa)⁻¹)
          (barringtonCompile f₁ ((g * barUsi) * barUa * barUsi)) ++
        mulLastInstr ((g * barUsi) * barUb * barSigma * ((g * barUsi) * barUb)⁻¹)
          (barringtonCompile f₂ ((g * barUsi) * barUb * barUsi)) ++
        mulLastInstr ((g * barUsi) * barUai * barSigma * ((g * barUsi) * barUai)⁻¹)
          (barringtonCompile f₁ ((g * barUsi) * barUai * barUsi)) ++
        mulLastInstr ((g * barUsi) * barUbi * barSigma * ((g * barUsi) * barUbi)⁻¹)
          (barringtonCompile f₂ ((g * barUsi) * barUbi * barUsi))
      mulLastInstr (g * barSigma * g⁻¹) negAnd

private theorem barringtonCompile_ne_nil : ∀ (F : NC1Formula) (g : Perm5),
    barringtonCompile F g ≠ []
  | .const false, _ => List.cons_ne_nil _ _
  | .const true, _ => List.cons_ne_nil _ _
  | .input _, _ => List.cons_ne_nil _ _
  | .neg f, g => by
      intro h
      have hlen := congrArg List.length h
      rw [barringtonCompile, mulLastInstr_length, List.length_nil] at hlen
      exact barringtonCompile_ne_nil f (g * barUsi) (List.eq_nil_of_length_eq_zero hlen)
  | .and f₁ _, g => by
      intro h
      have hlen := congrArg List.length h
      simp only [barringtonCompile, List.length_append, List.length_nil] at hlen
      have h1 : (barringtonCompile f₁ (g * barUa)).length = 0 := by omega
      exact barringtonCompile_ne_nil f₁ (g * barUa) (List.eq_nil_of_length_eq_zero h1)
  | .or f₁ _, g => by
      intro h
      have hlen := congrArg List.length h
      simp only [barringtonCompile, mulLastInstr_length, List.length_append, List.length_nil] at hlen
      have h1 : (barringtonCompile f₁ ((g * barUsi) * barUa * barUsi)).length = 0 := by omega
      exact barringtonCompile_ne_nil f₁ _ (List.eq_nil_of_length_eq_zero h1)

/-- Exact length bound `(barringtonCompile F g).length ≤ 4 ^ F.depth`. -/
theorem barringtonCompile_length_le : ∀ (F : NC1Formula) (g : Perm5),
    (barringtonCompile F g).length ≤ 4 ^ F.depth
  | .const false, _ => Nat.le_refl 1
  | .const true, _ => Nat.le_refl 1
  | .input _, _ => Nat.le_refl 1
  | .neg f, g => by
      dsimp only [barringtonCompile, NC1Formula.depth]
      rw [mulLastInstr_length]
      exact barringtonCompile_length_le f (g * barUsi)
  | .and f₁ f₂, g => by
      dsimp only [barringtonCompile, NC1Formula.depth]
      simp only [List.length_append]
      have h1 := Nat.le_trans (barringtonCompile_length_le f₁ (g * barUa))
        (Nat.pow_le_pow_right (by decide) (Nat.le_max_left f₁.depth f₂.depth))
      have h2 := Nat.le_trans (barringtonCompile_length_le f₂ (g * barUb))
        (Nat.pow_le_pow_right (by decide) (Nat.le_max_right f₁.depth f₂.depth))
      have h3 := Nat.le_trans (barringtonCompile_length_le f₁ (g * barUai))
        (Nat.pow_le_pow_right (by decide) (Nat.le_max_left f₁.depth f₂.depth))
      have h4 := Nat.le_trans (barringtonCompile_length_le f₂ (g * barUbi))
        (Nat.pow_le_pow_right (by decide) (Nat.le_max_right f₁.depth f₂.depth))
      rw [Nat.add_comm 1, Nat.pow_succ]; omega
  | .or f₁ f₂, g => by
      dsimp only [barringtonCompile, NC1Formula.depth]
      simp only [mulLastInstr_length, List.length_append]
      have h1 := Nat.le_trans (barringtonCompile_length_le f₁ ((g * barUsi) * barUa * barUsi))
        (Nat.pow_le_pow_right (n := 4) (by decide) (Nat.le_max_left f₁.depth f₂.depth))
      have h2 := Nat.le_trans (barringtonCompile_length_le f₂ ((g * barUsi) * barUb * barUsi))
        (Nat.pow_le_pow_right (n := 4) (by decide) (Nat.le_max_right f₁.depth f₂.depth))
      have h3 := Nat.le_trans (barringtonCompile_length_le f₁ ((g * barUsi) * barUai * barUsi))
        (Nat.pow_le_pow_right (n := 4) (by decide) (Nat.le_max_left f₁.depth f₂.depth))
      have h4 := Nat.le_trans (barringtonCompile_length_le f₂ ((g * barUsi) * barUbi * barUsi))
        (Nat.pow_le_pow_right (n := 4) (by decide) (Nat.le_max_right f₁.depth f₂.depth))
      rw [Nat.add_comm 1, Nat.pow_succ]; omega

/-- Input-index validity preservation of `barringtonCompile`. -/
theorem barringtonCompile_valid (n : Nat) :
    ∀ (F : NC1Formula) (g : Perm5), F.valid n = true →
      ∀ ins ∈ barringtonCompile F g, ins.valid n = true
  | .const false, _, _, ins, h => by
      have heq := List.mem_singleton.mp h; subst heq; rfl
  | .const true, _, _, ins, h => by
      have heq := List.mem_singleton.mp h; subst heq; rfl
  | .input i, _, hv, ins, h => by
      have heq := List.mem_singleton.mp h; subst heq; exact hv
  | .neg f, g, hv, ins, h =>
      mulLastInstr_valid n _ _ (barringtonCompile_valid n f (g * barUsi) hv) ins h
  | .and f₁ f₂, g, hv, ins, h => by
      simp only [NC1Formula.valid, Bool.and_eq_true] at hv
      dsimp only [barringtonCompile] at h
      simp only [List.mem_append] at h
      rcases h with ((h | h) | h) | h
      · exact barringtonCompile_valid n f₁ _ hv.1 ins h
      · exact barringtonCompile_valid n f₂ _ hv.2 ins h
      · exact barringtonCompile_valid n f₁ _ hv.1 ins h
      · exact barringtonCompile_valid n f₂ _ hv.2 ins h
  | .or f₁ f₂, g, hv, ins, h => by
      simp only [NC1Formula.valid, Bool.and_eq_true] at hv
      refine mulLastInstr_valid n _ _ (fun x hx => ?_) ins h
      simp only [List.mem_append] at hx
      rcases hx with ((hx | hx) | hx) | hx
      · exact mulLastInstr_valid n _ _ (barringtonCompile_valid n f₁ _ hv.1) x hx
      · exact mulLastInstr_valid n _ _ (barringtonCompile_valid n f₂ _ hv.2) x hx
      · exact mulLastInstr_valid n _ _ (barringtonCompile_valid n f₁ _ hv.1) x hx
      · exact mulLastInstr_valid n _ _ (barringtonCompile_valid n f₂ _ hv.2) x hx

private theorem conj_barUsi (g : Perm5) :
    (g * barUsi) * barSigma * (g * barUsi)⁻¹ = g * barSigma⁻¹ * g⁻¹ := by
  have h := barrington_five_cycle_commutator.2.2.2.2.2.2.2.2.2
  rw [Perm5.inv_mul_rev]
  calc
    (g * barUsi) * barSigma * (barUsi⁻¹ * g⁻¹)
        = g * (barUsi * barSigma * barUsi⁻¹) * g⁻¹ := by simp only [Perm5.mul_assoc]
    _ = g * barSigma⁻¹ * g⁻¹ := by rw [h]

private theorem conj_barUa (g : Perm5) :
    (g * barUa) * barSigma * (g * barUa)⁻¹ = g * barA * g⁻¹ := by
  have h := barrington_five_cycle_commutator.2.2.2.2.2.1
  rw [Perm5.inv_mul_rev]
  calc
    (g * barUa) * barSigma * (barUa⁻¹ * g⁻¹)
        = g * (barUa * barSigma * barUa⁻¹) * g⁻¹ := by simp only [Perm5.mul_assoc]
    _ = g * barA * g⁻¹ := by rw [h]

private theorem conj_barUb (g : Perm5) :
    (g * barUb) * barSigma * (g * barUb)⁻¹ = g * barB * g⁻¹ := by
  have h := barrington_five_cycle_commutator.2.2.2.2.2.2.1
  rw [Perm5.inv_mul_rev]
  calc
    (g * barUb) * barSigma * (barUb⁻¹ * g⁻¹)
        = g * (barUb * barSigma * barUb⁻¹) * g⁻¹ := by simp only [Perm5.mul_assoc]
    _ = g * barB * g⁻¹ := by rw [h]

private theorem conj_barUai (g : Perm5) :
    (g * barUai) * barSigma * (g * barUai)⁻¹ = g * barA⁻¹ * g⁻¹ := by
  have h := barrington_five_cycle_commutator.2.2.2.2.2.2.2.1
  rw [Perm5.inv_mul_rev]
  calc
    (g * barUai) * barSigma * (barUai⁻¹ * g⁻¹)
        = g * (barUai * barSigma * barUai⁻¹) * g⁻¹ := by simp only [Perm5.mul_assoc]
    _ = g * barA⁻¹ * g⁻¹ := by rw [h]

private theorem conj_barUbi (g : Perm5) :
    (g * barUbi) * barSigma * (g * barUbi)⁻¹ = g * barB⁻¹ * g⁻¹ := by
  have h := barrington_five_cycle_commutator.2.2.2.2.2.2.2.2.1
  rw [Perm5.inv_mul_rev]
  calc
    (g * barUbi) * barSigma * (barUbi⁻¹ * g⁻¹)
        = g * (barUbi * barSigma * barUbi⁻¹) * g⁻¹ := by simp only [Perm5.mul_assoc]
    _ = g * barB⁻¹ * g⁻¹ := by rw [h]

private theorem barrington_commutator_quad (g : Perm5) (b₁ b₂ : Bool) :
    (if b₁ then g * barA * g⁻¹ else Perm5.id) *
    (if b₂ then g * barB * g⁻¹ else Perm5.id) *
    (if b₁ then g * barA⁻¹ * g⁻¹ else Perm5.id) *
    (if b₂ then g * barB⁻¹ * g⁻¹ else Perm5.id) =
      if (b₁ && b₂) then g * barSigma * g⁻¹ else Perm5.id := by
  cases b₁ <;> cases b₂
  · simp
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Perm5.id_mul, Perm5.mul_id]
    rw [Perm5.conj_mul, Perm5.mul_inv, Perm5.conj_id]
  · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Perm5.mul_id]
    rw [Perm5.conj_mul, Perm5.mul_inv, Perm5.conj_id]
  · simp only [Bool.and_self, ↓reduceIte]
    rw [Perm5.conj_mul, Perm5.conj_mul, Perm5.conj_mul, barrington_five_cycle_commutator.1]

private theorem neg_barrington_step (g : Perm5) (b : Bool) :
    (if b then g * barSigma⁻¹ * g⁻¹ else Perm5.id) * (g * barSigma * g⁻¹) =
      if !b then g * barSigma * g⁻¹ else Perm5.id := by
  cases b
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true,
      Perm5.conj_mul, Perm5.inv_mul, Perm5.conj_id]

private theorem or_barrington_step (g : Perm5) (b₁ b₂ : Bool) :
    (if (!b₁ && !b₂) then g * barSigma⁻¹ * g⁻¹ else Perm5.id) * (g * barSigma * g⁻¹) =
      if (b₁ || b₂) then g * barSigma * g⁻¹ else Perm5.id := by
  cases b₁ <;> cases b₂
  · simp only [Bool.not_false, Bool.and_self, ↓reduceIte, Bool.or_self, Bool.false_eq_true,
      Perm5.conj_mul, Perm5.inv_mul, Perm5.conj_id]
  · simp
  · simp
  · simp

/-- Exact semantic correctness of `barringtonCompile`: evaluates to `g * barSigma * g⁻¹` iff
`F.eval x = true`, and to `Perm5.id` otherwise. -/
theorem evalBarrington_compile (x : Word) :
    ∀ (F : NC1Formula) (g : Perm5),
      evalBarrington x (barringtonCompile F g) =
        if F.eval x then g * barSigma * g⁻¹ else Perm5.id
  | .const false, _ => by
      simp [barringtonCompile, evalBarrington, BarringtonInstr.eval, BitProj.eval, NC1Formula.eval]
  | .const true, g => by
      simp [barringtonCompile, evalBarrington, BarringtonInstr.eval, BitProj.eval, NC1Formula.eval]
  | .input i, g => by
      simp only [barringtonCompile, evalBarrington, List.map_cons, List.map_nil,
        wordProblemS5_cons, wordProblemS5_nil, Perm5.mul_id, BarringtonInstr.eval,
        BitProj.eval, NC1Formula.eval]
      rfl
  | .neg f, g => by
      dsimp only [barringtonCompile, NC1Formula.eval]
      rw [evalBarrington_mulLastInstr x _ _ (barringtonCompile_ne_nil f (g * barUsi)),
        evalBarrington_compile x f (g * barUsi), conj_barUsi]
      exact neg_barrington_step g (f.eval x)
  | .and f₁ f₂, g => by
      dsimp only [barringtonCompile, NC1Formula.eval]
      rw [evalBarrington_append, evalBarrington_append, evalBarrington_append,
        evalBarrington_compile x f₁ (g * barUa),
        evalBarrington_compile x f₂ (g * barUb),
        evalBarrington_compile x f₁ (g * barUai),
        evalBarrington_compile x f₂ (g * barUbi),
        conj_barUa, conj_barUb, conj_barUai, conj_barUbi]
      exact barrington_commutator_quad g (f₁.eval x) (f₂.eval x)
  | .or f₁ f₂, g => by
      dsimp only [barringtonCompile, NC1Formula.eval]
      have hne_neg : ∀ (F : NC1Formula) (h : Perm5),
          mulLastInstr (h * barSigma * h⁻¹) (barringtonCompile F (h * barUsi)) ≠ [] := by
        intro F h heq
        have hlen := congrArg List.length heq
        rw [mulLastInstr_length, List.length_nil] at hlen
        exact barringtonCompile_ne_nil F (h * barUsi) (List.eq_nil_of_length_eq_zero hlen)
      have hneg₁ : ∀ h : Perm5,
          evalBarrington x (mulLastInstr (h * barSigma * h⁻¹) (barringtonCompile f₁ (h * barUsi))) =
            if !(f₁.eval x) then h * barSigma * h⁻¹ else Perm5.id := fun h => by
        rw [evalBarrington_mulLastInstr x _ _ (barringtonCompile_ne_nil f₁ (h * barUsi)),
          evalBarrington_compile x f₁ (h * barUsi), conj_barUsi]
        exact neg_barrington_step h (f₁.eval x)
      have hneg₂ : ∀ h : Perm5,
          evalBarrington x (mulLastInstr (h * barSigma * h⁻¹) (barringtonCompile f₂ (h * barUsi))) =
            if !(f₂.eval x) then h * barSigma * h⁻¹ else Perm5.id := fun h => by
        rw [evalBarrington_mulLastInstr x _ _ (barringtonCompile_ne_nil f₂ (h * barUsi)),
          evalBarrington_compile x f₂ (h * barUsi), conj_barUsi]
        exact neg_barrington_step h (f₂.eval x)
      have hne_quad :
          (mulLastInstr ((g * barUsi) * barUa * barSigma * ((g * barUsi) * barUa)⁻¹)
            (barringtonCompile f₁ ((g * barUsi) * barUa * barUsi)) ++
           mulLastInstr ((g * barUsi) * barUb * barSigma * ((g * barUsi) * barUb)⁻¹)
            (barringtonCompile f₂ ((g * barUsi) * barUb * barUsi)) ++
           mulLastInstr ((g * barUsi) * barUai * barSigma * ((g * barUsi) * barUai)⁻¹)
            (barringtonCompile f₁ ((g * barUsi) * barUai * barUsi)) ++
           mulLastInstr ((g * barUsi) * barUbi * barSigma * ((g * barUsi) * barUbi)⁻¹)
            (barringtonCompile f₂ ((g * barUsi) * barUbi * barUsi))) ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_append, List.length_nil] at hlen
        have h1 : (mulLastInstr ((g * barUsi) * barUa * barSigma * ((g * barUsi) * barUa)⁻¹)
            (barringtonCompile f₁ ((g * barUsi) * barUa * barUsi))).length = 0 := by
          omega
        exact hne_neg f₁ ((g * barUsi) * barUa) (List.eq_nil_of_length_eq_zero h1)
      rw [evalBarrington_mulLastInstr x _ _ hne_quad,
        evalBarrington_append, evalBarrington_append, evalBarrington_append,
        hneg₁ ((g * barUsi) * barUa),
        hneg₂ ((g * barUsi) * barUb),
        hneg₁ ((g * barUsi) * barUai),
        hneg₂ ((g * barUsi) * barUbi),
        conj_barUa, conj_barUb, conj_barUai, conj_barUbi,
        barrington_commutator_quad (g * barUsi) (!(f₁.eval x)) (!(f₂.eval x)),
        conj_barUsi]
      exact or_barrington_step g (f₁.eval x) (f₂.eval x)

/-- Compiles a single `BarringtonInstr` into 7 pure `BitProj`s generating its 7-bit encoding. -/
def barringtonInstrToProjs (ins : BarringtonInstr) : List BitProj :=
  let w0 := encodePerm5 ins.onFalse
  let w1 := encodePerm5 ins.onTrue
  (List.range 7).map fun j =>
    let b0 := lookup w0 j
    let b1 := lookup w1 j
    if b0 == b1 then .const b0
    else if b1 then ins.cond
    else ins.cond.neg

/-- `barringtonInstrToProjs` always has exact length `7`. -/
@[simp] theorem barringtonInstrToProjs_length (ins : BarringtonInstr) :
    (barringtonInstrToProjs ins).length = 7 := by
  simp [barringtonInstrToProjs]

/-- Validity of `barringtonInstrToProjs`. -/
theorem barringtonInstrToProjs_valid (n : Nat) (ins : BarringtonInstr)
    (h : ins.valid n = true) :
    ∀ p ∈ barringtonInstrToProjs ins, p.valid n = true := by
  intro p hp
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
  dsimp only
  split_ifs
  · rfl
  · exact h
  · rw [BitProj.valid_neg]; exact h

private theorem eval_mux_bitProj (x : Word) (cond : BitProj) (b0 b1 : Bool) :
    (if b0 == b1 then BitProj.const b0 else if b1 then cond else cond.neg).eval x =
      if cond.eval x then b1 else b0 := by
  cases b0 <;> cases b1
  · cases cond.eval x <;> rfl
  · simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
    cases cond.eval x <;> rfl
  · simp only [beq_iff_eq, Bool.true_eq_false, ↓reduceIte, Bool.false_eq_true, BitProj.eval_neg]
    cases cond.eval x <;> rfl
  · cases cond.eval x <;> rfl

/-- Exact bit-level semantics: evaluating `barringtonInstrToProjs ins` on `x` yields
`encodePerm5 (ins.eval x)`. -/
theorem evalProjList_barringtonInstrToProjs (x : Word) (ins : BarringtonInstr) :
    evalProjList (barringtonInstrToProjs ins) x = encodePerm5 (ins.eval x) := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < 7
  · dsimp only [evalProjList, barringtonInstrToProjs]
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.map_some]
    have hsome : ∀ w : Word, w.length = 7 → w[j]? = some (lookup w j) := fun w hw => by
      dsimp only [lookup]
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hsome (encodePerm5 (ins.eval x)) (encodePerm5_length _)]
    congr 1
    dsimp only [BarringtonInstr.eval]
    have hsel : ∀ (c : Bool) (p₁ p₀ : Perm5),
        lookup (encodePerm5 (if c then p₁ else p₀)) j =
          if c then lookup (encodePerm5 p₁) j else lookup (encodePerm5 p₀) j := by
      intro c p₁ p₀; cases c <;> rfl
    rw [hsel]
    exact eval_mux_bitProj x ins.cond (lookup (encodePerm5 ins.onFalse) j)
      (lookup (encodePerm5 ins.onTrue) j)
  · rw [List.getElem?_eq_none (by rw [evalProjList_length, barringtonInstrToProjs_length]; omega),
      List.getElem?_eq_none (by rw [encodePerm5_length]; omega)]

/-- Flattens a `List BarringtonInstr` into a pure `List BitProj` of length `7 * prog.length`. -/
def barringtonProgToProjs (prog : List BarringtonInstr) : List BitProj :=
  prog.flatMap barringtonInstrToProjs

/-- `barringtonProgToProjs` has exact length `7 * prog.length`. -/
@[simp] theorem barringtonProgToProjs_length :
    ∀ prog : List BarringtonInstr, (barringtonProgToProjs prog).length = 7 * prog.length
  | [] => rfl
  | ins :: prog => by
      simp only [barringtonProgToProjs, List.flatMap_cons, List.length_append,
        barringtonInstrToProjs_length, List.length_cons]
      have ih := barringtonProgToProjs_length prog
      dsimp only [barringtonProgToProjs] at ih
      omega

/-- Validity of `barringtonProgToProjs`. -/
theorem barringtonProgToProjs_valid (n : Nat) (prog : List BarringtonInstr)
    (h : ∀ ins ∈ prog, ins.valid n = true) :
    ∀ p ∈ barringtonProgToProjs prog, p.valid n = true := by
  intro p hp
  obtain ⟨ins, hins, hp'⟩ := List.mem_flatMap.mp hp
  exact barringtonInstrToProjs_valid n ins (h ins hins) p hp'

/-- Exact evaluation: `evalProjList (barringtonProgToProjs prog) x =
encodePerm5List (prog.map (BarringtonInstr.eval x))`. -/
theorem evalProjList_barringtonProgToProjs (x : Word) :
    ∀ prog : List BarringtonInstr,
      evalProjList (barringtonProgToProjs prog) x =
        encodePerm5List (prog.map (BarringtonInstr.eval x))
  | [] => rfl
  | ins :: prog => by
      have ih := evalProjList_barringtonProgToProjs x prog
      dsimp only [barringtonProgToProjs, encodePerm5List] at ih ⊢
      rw [List.flatMap_cons, List.map_cons, List.flatMap_cons, evalProjList_append,
        evalProjList_barringtonInstrToProjs, ih]

/-- **Barrington's (1989) `NC¹`-Hardness of `wordProblemS5Word` (`nc1_reduces_to_wordProblemS5`):**
Every `L ∈ InNC1` reduces to `wordProblemS5Word` via a polynomial-length pure bit projection
(`ProjReduces L wordProblemS5Word`). -/
theorem nc1_reduces_to_wordProblemS5 {L : Word → Bool} (hL : InNC1 L) :
    ProjReduces L wordProblemS5Word := by
  rcases hL with ⟨c, d, _, _, F, hwf, hdep, _, hev⟩
  refine ⟨7 * 4 ^ d, 2 * c,
    fun n => barringtonProgToProjs (barringtonCompile (F n) Perm5.id),
    fun n => ?_,
    fun n p hp => barringtonProgToProjs_valid n _ (barringtonCompile_valid n (F n) Perm5.id (hwf n)) p hp,
    fun x => ?_⟩
  · rw [barringtonProgToProjs_length]
    have hlen := barringtonCompile_length_le (F n) Perm5.id
    have h4 : 4 ^ (F n).depth ≤ 4 ^ (c * Nat.log2 (n + 2) + d) :=
      Nat.pow_le_pow_right (by decide) (hdep n)
    have hpow2 : 2 ^ (c * Nat.log2 (n + 2) + d) ≤ 2 ^ d * (n + 2) ^ c :=
      two_pow_log_linear_le c d n
    have h4_eq : 4 ^ (c * Nat.log2 (n + 2) + d) = (2 ^ (c * Nat.log2 (n + 2) + d)) ^ 2 := by
      rw [← Nat.pow_mul, Nat.mul_comm _ 2, Nat.pow_mul]
    have hsq : (2 ^ (c * Nat.log2 (n + 2) + d)) ^ 2 ≤ 4 ^ d * (n + 2) ^ (2 * c) := by
      calc
        (2 ^ (c * Nat.log2 (n + 2) + d)) ^ 2
            ≤ (2 ^ d * (n + 2) ^ c) ^ 2 := Nat.pow_le_pow_left hpow2 2
        _ = (2 ^ d) ^ 2 * ((n + 2) ^ c) ^ 2 := Nat.mul_pow _ _ 2
        _ = 4 ^ d * (n + 2) ^ (2 * c) := by
            rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm d 2, Nat.pow_mul, Nat.mul_comm c 2]
    calc
      7 * (barringtonCompile (F n) Perm5.id).length
          ≤ 7 * 4 ^ (F n).depth := Nat.mul_le_mul_left 7 hlen
      _ ≤ 7 * 4 ^ (c * Nat.log2 (n + 2) + d) := Nat.mul_le_mul_left 7 h4
      _ = 7 * (2 ^ (c * Nat.log2 (n + 2) + d)) ^ 2 := by rw [h4_eq]
      _ ≤ 7 * (4 ^ d * (n + 2) ^ (2 * c)) := Nat.mul_le_mul_left 7 hsq
      _ = 7 * 4 ^ d * (n + 2) ^ (2 * c) := (Nat.mul_assoc _ _ _).symm
  · have hxmem : x ∈ wordsOfLen x.length := (mem_wordsOfLen_iff x.length x).mpr rfl
    rw [← hev x.length x hxmem, evalProjList_barringtonProgToProjs,
      wordProblemS5Word_encodePerm5List]
    have heval := evalBarrington_compile x (F x.length) Perm5.id
    dsimp only [evalBarrington] at heval
    rw [heval]
    have hsig : Perm5.id * barSigma * Perm5.id⁻¹ = barSigma := by
      rw [Perm5.id_mul]; exact Perm5.mul_id barSigma
    rw [hsig]
    have hne : barSigma ≠ Perm5.id := barrington_five_cycle_commutator.2.1
    cases (F x.length).eval x
    · simp
    · simp [hne]

/-- **Unconditional `NC¹`-Completeness of `wordProblemS5Word` (`wordProblemS5_is_nc1_complete`):**
`wordProblemS5Word` lies in `InNC1` and `InAlogtime`, and characterizes `InNC1` under both
pure bit-projection reductions (`ProjReduces`) and `NC¹` reductions (`NC1Reduces`). -/
theorem wordProblemS5_is_nc1_complete :
    InAlogtime wordProblemS5Word ∧
    InNC1 wordProblemS5Word ∧
    (∀ L : Word → Bool, InAlogtime L → ProjReduces L wordProblemS5Word) ∧
    (∀ L : Word → Bool, InNC1 L → ProjReduces L wordProblemS5Word) ∧
    (∀ L : Word → Bool, InNC1 L ↔ ProjReduces L wordProblemS5Word) ∧
    (∀ L : Word → Bool, InNC1 L ↔ NC1Reduces L wordProblemS5Word) :=
  ⟨wordProblemS5_in_alogtime, wordProblemS5_in_nc1,
   fun _ h => nc1_reduces_to_wordProblemS5 ((inAlogtime_iff_inNC1 _).mp h),
   fun _ h => nc1_reduces_to_wordProblemS5 h,
   fun _ => ⟨nc1_reduces_to_wordProblemS5, fun h => inNC1_of_projReduces h wordProblemS5_in_nc1⟩,
   fun _ => ⟨fun h => projReduces_to_nc1Reduces (nc1_reduces_to_wordProblemS5 h),
     fun h => inNC1_of_nc1Reduces h wordProblemS5_in_nc1⟩⟩

/-- Mutual pure-projection and `NC¹` equivalence between `wordProblemS5Word` and `bfvpWord`. -/
theorem s5_equiv_bfvp_proj_nc1 :
    ProjReduces wordProblemS5Word bfvpWord ∧
    ProjReduces bfvpWord wordProblemS5Word ∧
    NC1Reduces wordProblemS5Word bfvpWord ∧
    NC1Reduces bfvpWord wordProblemS5Word :=
  ⟨nc1_reduces_to_bfvp wordProblemS5_in_nc1,
   nc1_reduces_to_wordProblemS5 bfvpWord_in_nc1,
   projReduces_to_nc1Reduces (nc1_reduces_to_bfvp wordProblemS5_in_nc1),
   projReduces_to_nc1Reduces (nc1_reduces_to_wordProblemS5 bfvpWord_in_nc1)⟩

/-! ## Section 3: Exact `k`-Level Block Self-Reducibility of `wordProblemS5` & `bfvpWord` -/

/-- Partitions a list `xs` into `b` consecutive blocks of length `m`. -/
def splitBlocks {α : Type} (m : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | b + 1, xs => xs.take m :: splitBlocks m b (xs.drop m)

/-- `splitBlocks m b xs` always produces exactly `b` blocks. -/
@[simp] theorem splitBlocks_length {α : Type} (m : Nat) :
    ∀ (b : Nat) (xs : List α), (splitBlocks m b xs).length = b
  | 0, _ => rfl
  | b + 1, xs => by simp only [splitBlocks, List.length_cons, splitBlocks_length m b]

/-- Every block produced by `splitBlocks m b xs` has exact length `m` when `xs.length = b * m`. -/
theorem splitBlocks_mem_length {α : Type} (m : Nat) :
    ∀ (b : Nat) (xs : List α), xs.length = b * m →
      ∀ blk ∈ splitBlocks m b xs, blk.length = m
  | 0, _, _, _, h => by cases h
  | b + 1, xs, hlen, blk, hmem => by
      dsimp only [splitBlocks] at hmem
      rcases List.mem_cons.mp hmem with rfl | htl
      · rw [List.length_take]; rw [Nat.succ_mul] at hlen; omega
      · exact splitBlocks_mem_length m b (xs.drop m)
          (by rw [List.length_drop, hlen, Nat.succ_mul]; omega) blk htl

/-- Flattening `splitBlocks m b xs` recovers `xs` whenever `xs.length = b * m`. -/
theorem splitBlocks_flatten {α : Type} (m : Nat) :
    ∀ (b : Nat) (xs : List α), xs.length = b * m →
      (splitBlocks m b xs).flatten = xs
  | 0, xs, hlen => by
      have hz : xs.length = 0 := by simpa using hlen
      exact (List.eq_nil_of_length_eq_zero hz).symm
  | b + 1, xs, hlen => by
      dsimp only [splitBlocks]
      rw [List.flatten_cons, splitBlocks_flatten m b (xs.drop m)
        (by rw [List.length_drop, hlen, Nat.succ_mul]; omega), List.take_append_drop]

/-- **Exact Single-Level Block Self-Reducibility of `wordProblemS5` (`wordProblemS5_block_compose`):**
Partitioning a sequence `ps` of length `b * m` into `b` blocks of length `m`, evaluating each
block, and taking the product of the `b` summaries recovers `wordProblemS5 ps` exactly. -/
theorem wordProblemS5_block_compose (m b : Nat) (ps : List Perm5) (hlen : ps.length = b * m) :
    wordProblemS5 ps = wordProblemS5 ((splitBlocks m b ps).map wordProblemS5) := by
  have hflat : ∀ blks : List (List Perm5),
      wordProblemS5 blks.flatten = wordProblemS5 (blks.map wordProblemS5) := by
    intro blks
    induction blks with
    | nil => rfl
    | cons blk blks ih =>
        rw [List.flatten_cons, wordProblemS5_append, List.map_cons, wordProblemS5_cons, ih]
  rw [← hflat (splitBlocks m b ps), splitBlocks_flatten m b ps hlen]

/-- Exact `k`-level `m`-ary block-tree evaluator for `wordProblemS5` on sequences of length `m ^ k`,
invoking `evalBlock` exclusively on length-`m` blocks. -/
def evalS5BlockTree (m : Nat) (evalBlock : List Perm5 → Perm5) : Nat → List Perm5 → Perm5
  | 0, ps => ps.headD Perm5.id
  | k + 1, ps =>
      let blocks := splitBlocks (m ^ k) m ps
      evalBlock (blocks.map (evalS5BlockTree m evalBlock k))

/-- **Exact `k`-Level Block Self-Reducibility of `wordProblemS5` (`wordProblemS5_k_level_compose`):**
If `evalBlock` computes `wordProblemS5` on length-`m` lists, then `evalS5BlockTree m evalBlock k`
computes `wordProblemS5` exactly on every length-`m ^ k` list! -/
theorem wordProblemS5_k_level_compose (m : Nat) (evalBlock : List Perm5 → Perm5)
    (heval : ∀ qs : List Perm5, qs.length = m → evalBlock qs = wordProblemS5 qs) :
    ∀ (k : Nat) (ps : List Perm5), ps.length = m ^ k →
      evalS5BlockTree m evalBlock k ps = wordProblemS5 ps
  | 0, ps, hlen => by
      cases ps with
      | nil => simp at hlen
      | cons p rest =>
          have hz : rest = [] := by simpa [List.length_cons] using hlen
          rw [hz]
          simp [evalS5BlockTree]
  | k + 1, ps, hlen => by
      dsimp only [evalS5BlockTree]
      have hlen' : ps.length = m * m ^ k := by rw [hlen, Nat.pow_succ, Nat.mul_comm]
      have hmap_len : ((splitBlocks (m ^ k) m ps).map (evalS5BlockTree m evalBlock k)).length = m := by
        rw [List.length_map, splitBlocks_length]
      rw [heval _ hmap_len]
      have hmap_eq : (splitBlocks (m ^ k) m ps).map (evalS5BlockTree m evalBlock k) =
          (splitBlocks (m ^ k) m ps).map wordProblemS5 :=
        List.map_congr_left fun blk hblk =>
          wordProblemS5_k_level_compose m evalBlock heval k blk
            (splitBlocks_mem_length (m ^ k) m ps hlen' blk hblk)
      rw [hmap_eq, ← wordProblemS5_block_compose (m ^ k) m ps hlen']

/-- Exact 7-bit-encoded `k`-level block-tree evaluator for `wordProblemS5` on words of length
`7 * m ^ k`, passing 7-bit `encodePerm5` summaries between levels. -/
def evalS5BitsBlockTree (m : Nat) (evalBlockBits : Word → Word) : Nat → Word → Word
  | 0, w => encodePerm5 (decodePerm5 w)
  | k + 1, w =>
      let blocks := splitBlocks (7 * m ^ k) m w
      evalBlockBits ((blocks.map (evalS5BitsBlockTree m evalBlockBits k)).flatten)

private theorem splitBlocks_decodePerm5Blocks (b : Nat) :
    ∀ (m : Nat) (w : Word), w.length = m * (7 * b) →
      (splitBlocks (7 * b) m w).map decodePerm5Blocks = splitBlocks b m (decodePerm5Blocks w)
  | 0, _, _ => rfl
  | m + 1, w, hlen => by
      have hlen_add : w.length = 7 * b + m * (7 * b) := by
        rw [hlen, Nat.succ_mul, Nat.add_comm]
      have htake_len : (w.take (7 * b)).length = 7 * b := by
        rw [List.length_take]; omega
      have hdrop_len : (w.drop (7 * b)).length = m * (7 * b) := by
        rw [List.length_drop]; omega
      have hsplit : decodePerm5Blocks w =
          decodePerm5Blocks (w.take (7 * b)) ++ decodePerm5Blocks (w.drop (7 * b)) := by
        have hmod : (w.take (7 * b)).length % 7 = 0 := by rw [htake_len]; omega
        conv_lhs => rw [← List.take_append_drop (7 * b) w]
        exact decodePerm5Blocks_append (w.take (7 * b)) (w.drop (7 * b)) hmod
      have hdec_take_len : (decodePerm5Blocks (w.take (7 * b))).length = b := by
        dsimp only [decodePerm5Blocks]
        rw [decodePerm5BlocksAux_length, htake_len, Nat.mul_div_right _ (by decide : 0 < 7)]
      have htake_eq : (decodePerm5Blocks w).take b = decodePerm5Blocks (w.take (7 * b)) := by
        rw [hsplit, List.take_append_of_le_length (Nat.le_of_eq hdec_take_len.symm),
          List.take_of_length_le (Nat.le_of_eq hdec_take_len)]
      have hdrop_eq : (decodePerm5Blocks w).drop b = decodePerm5Blocks (w.drop (7 * b)) := by
        rw [hsplit, List.drop_append_of_le_length (Nat.le_of_eq hdec_take_len.symm),
          List.drop_eq_nil_of_le (Nat.le_of_eq hdec_take_len), List.nil_append]
      dsimp only [splitBlocks]
      rw [List.map_cons, htake_eq, hdrop_eq, splitBlocks_decodePerm5Blocks b m (w.drop (7 * b)) hdrop_len]

/-- **Bit-Level `k`-Level Block Self-Reducibility of `wordProblemS5` (`wordProblemS5_bits_k_level_compose`):**
If `evalBlockBits` computes `encodePerm5 (wordProblemS5 (decodePerm5Blocks u))` on every
`7 * m`-bit word `u`, then `evalS5BitsBlockTree m evalBlockBits k` computes
`encodePerm5 (wordProblemS5 (decodePerm5Blocks w))` on every `7 * m ^ k`-bit word `w`. -/
theorem wordProblemS5_bits_k_level_compose (m : Nat) (evalBlockBits : Word → Word)
    (heval : ∀ u : Word, u.length = 7 * m →
      evalBlockBits u = encodePerm5 (wordProblemS5 (decodePerm5Blocks u))) :
    ∀ (k : Nat) (w : Word), w.length = 7 * m ^ k →
      evalS5BitsBlockTree m evalBlockBits k w =
        encodePerm5 (wordProblemS5 (decodePerm5Blocks w))
  | 0, w, hlen => by
      have h7 : w.length = 7 := by simpa using hlen
      dsimp only [evalS5BitsBlockTree, decodePerm5Blocks]
      rw [h7]
      change encodePerm5 (decodePerm5 w) = encodePerm5 (wordProblemS5 [decodePerm5At w 0])
      rw [wordProblemS5_cons, wordProblemS5_nil, Perm5.mul_id]
      rfl
  | k + 1, w, hlen => by
      dsimp only [evalS5BitsBlockTree]
      have hlen' : w.length = m * (7 * m ^ k) := by
        rw [hlen, Nat.pow_succ]; ac_rfl
      have hmap_eq : (splitBlocks (7 * m ^ k) m w).map (evalS5BitsBlockTree m evalBlockBits k) =
          (splitBlocks (7 * m ^ k) m w).map
            (fun blk => encodePerm5 (wordProblemS5 (decodePerm5Blocks blk))) :=
        List.map_congr_left fun blk hblk =>
          wordProblemS5_bits_k_level_compose m evalBlockBits heval k blk
            (splitBlocks_mem_length (7 * m ^ k) m w hlen' blk hblk)
      rw [hmap_eq]
      have hflat : ∀ (blks : List Word),
          (blks.map fun blk => encodePerm5 (wordProblemS5 (decodePerm5Blocks blk))).flatten =
            encodePerm5List (blks.map fun blk => wordProblemS5 (decodePerm5Blocks blk)) := by
        intro blks
        induction blks with
        | nil => rfl
        | cons b bs ih =>
            simp only [List.map_cons, List.flatten_cons, encodePerm5List, List.flatMap_cons]
            exact congrArg (encodePerm5 (wordProblemS5 (decodePerm5Blocks b)) ++ ·) ih
      rw [hflat]
      have hulen : (encodePerm5List
          ((splitBlocks (7 * m ^ k) m w).map fun blk => wordProblemS5 (decodePerm5Blocks blk))).length =
          7 * m := by
        rw [encodePerm5List_length, List.length_map, splitBlocks_length]
      rw [heval _ hulen, decodePerm5Blocks_encodePerm5List]
      have hmap2 : ((splitBlocks (7 * m ^ k) m w).map
          fun blk => wordProblemS5 (decodePerm5Blocks blk)) =
          ((splitBlocks (7 * m ^ k) m w).map decodePerm5Blocks).map wordProblemS5 := by
        rw [List.map_map]; rfl
      rw [hmap2, splitBlocks_decodePerm5Blocks (m ^ k) m w hlen']
      have hdeclen : (decodePerm5Blocks w).length = m * m ^ k := by
        dsimp only [decodePerm5Blocks]
        rw [decodePerm5BlocksAux_length, hlen, Nat.mul_div_right _ (by decide : 0 < 7),
          Nat.pow_succ, Nat.mul_comm]
      rw [← wordProblemS5_block_compose (m ^ k) m (decodePerm5Blocks w) hdeclen]

/-! ### 3.1: Exact 2-Bit `UnaryBoolFn` Formula-Context Block Self-Reducibility -/

/-- Fixed-width 2-bit encoding `[f.onFalse, f.onTrue]` of a `UnaryBoolFn`. -/
def encodeUnaryBoolFn (f : UnaryBoolFn) : Word :=
  [f.onFalse, f.onTrue]

/-- Decodes the first 2 bits of a word into a `UnaryBoolFn`. -/
def decodeUnaryBoolFn (w : Word) : UnaryBoolFn :=
  ⟨lookup w 0, lookup w 1⟩

/-- Exact 2-bit round-trip identity for `UnaryBoolFn`. -/
@[simp] theorem decodeUnaryBoolFn_encodeUnaryBoolFn (f : UnaryBoolFn) :
    decodeUnaryBoolFn (encodeUnaryBoolFn f) = f := by
  rcases f with ⟨a, b⟩; rfl

/-- Iterated composition of a list of 1-hole formula contexts. -/
def composeCtxList : List FormulaCtx → FormulaCtx
  | [] => .hole
  | c :: cs => c.comp (composeCtxList cs)

/-- Iterated composition of a list of 2-bit `UnaryBoolFn` block summaries. -/
def composeUnaryFns : List UnaryBoolFn → UnaryBoolFn
  | [] => UnaryBoolFn.id
  | f :: fs => f.comp (composeUnaryFns fs)

/-- `composeCtxList` distributes over list append. -/
theorem composeCtxList_append (cs₁ cs₂ : List FormulaCtx) :
    composeCtxList (cs₁ ++ cs₂) = (composeCtxList cs₁).comp (composeCtxList cs₂) := by
  induction cs₁ with
  | nil => rfl
  | cons c cs ih => dsimp only [List.cons_append, composeCtxList]; rw [ih, FormulaCtx.comp_assoc]

/-- `composeUnaryFns` distributes over list append. -/
theorem composeUnaryFns_append (fs₁ fs₂ : List UnaryBoolFn) :
    composeUnaryFns (fs₁ ++ fs₂) = (composeUnaryFns fs₁).comp (composeUnaryFns fs₂) := by
  induction fs₁ with
  | nil => simp [composeUnaryFns, UnaryBoolFn.id_comp]
  | cons f fs ih => dsimp only [List.cons_append, composeUnaryFns]; rw [ih, UnaryBoolFn.comp_assoc]

/-- Exact 2-bit summary homomorphism: `ctxFn ρ (c₁.comp c₂) = (ctxFn ρ c₁).comp (ctxFn ρ c₂)`. -/
theorem ctxFn_comp (ρ : Nat → Bool) (c₁ c₂ : FormulaCtx) :
    ctxFn ρ (c₁.comp c₂) = (ctxFn ρ c₁).comp (ctxFn ρ c₂) := by
  apply UnaryBoolFn.ext; intro b
  rw [UnaryBoolFn.apply_comp]
  have hplug := bfvpEval_plug ρ (c₁.comp c₂) (.const b)
  rw [FormulaCtx.plug_comp, bfvpEval_plug, bfvpEval_plug] at hplug
  have h1 : ∀ (c : FormulaCtx) (v : Bool), (ctxFn ρ c).apply v = ctxEval ρ c v := fun c v => by
    cases v <;> rfl
  rw [h1, h1, h1]
  exact hplug.symm

/-- Exact 2-bit summary of a composed list of 1-hole contexts equals the iterated `UnaryBoolFn`
product of their individual 2-bit summaries. -/
theorem ctxFn_composeCtxList (ρ : Nat → Bool) :
    ∀ cs : List FormulaCtx, ctxFn ρ (composeCtxList cs) = composeUnaryFns (cs.map (ctxFn ρ))
  | [] => rfl
  | c :: cs => by
      dsimp only [composeCtxList]
      rw [List.map_cons, composeUnaryFns, ctxFn_comp, ctxFn_composeCtxList ρ cs]

/-- Exact `k`-level `m`-ary block-tree evaluator for 2-bit `UnaryBoolFn` summaries. -/
def evalUnaryBlockTree (m : Nat) (evalBlock : List UnaryBoolFn → UnaryBoolFn) :
    Nat → List UnaryBoolFn → UnaryBoolFn
  | 0, fs => fs.headD UnaryBoolFn.id
  | k + 1, fs =>
      let blocks := splitBlocks (m ^ k) m fs
      evalBlock (blocks.map (evalUnaryBlockTree m evalBlock k))

/-- **Exact `k`-Level 2-Bit `UnaryBoolFn` Block Self-Reducibility (`bfvpCtx_k_level_compose`):**
Any length-`m^k` chain of 1-hole `BoolFormula` contexts reduces through `k` levels of `m`-ary
2-bit `UnaryBoolFn` block summaries! -/
theorem bfvpCtx_k_level_compose (m : Nat) (evalBlock : List UnaryBoolFn → UnaryBoolFn)
    (heval : ∀ gs : List UnaryBoolFn, gs.length = m → evalBlock gs = composeUnaryFns gs) :
    ∀ (k : Nat) (fs : List UnaryBoolFn), fs.length = m ^ k →
      evalUnaryBlockTree m evalBlock k fs = composeUnaryFns fs
  | 0, fs, hlen => by
      cases fs with
      | nil => simp at hlen
      | cons f rest =>
          have hz : rest = [] := by simpa [List.length_cons] using hlen
          rw [hz]
          simp [evalUnaryBlockTree, composeUnaryFns, UnaryBoolFn.comp_id]
  | k + 1, fs, hlen => by
      dsimp only [evalUnaryBlockTree]
      have hlen' : fs.length = m * m ^ k := by rw [hlen, Nat.pow_succ, Nat.mul_comm]
      have hmap_len : ((splitBlocks (m ^ k) m fs).map (evalUnaryBlockTree m evalBlock k)).length = m := by
        rw [List.length_map, splitBlocks_length]
      rw [heval _ hmap_len]
      have hmap_eq : (splitBlocks (m ^ k) m fs).map (evalUnaryBlockTree m evalBlock k) =
          (splitBlocks (m ^ k) m fs).map composeUnaryFns :=
        List.map_congr_left fun blk hblk =>
          bfvpCtx_k_level_compose m evalBlock heval k blk
            (splitBlocks_mem_length (m ^ k) m fs hlen' blk hblk)
      rw [hmap_eq]
      have hflat : ∀ blks : List (List UnaryBoolFn),
          composeUnaryFns blks.flatten = composeUnaryFns (blks.map composeUnaryFns) := by
        intro blks
        induction blks with
        | nil => rfl
        | cons blk blks ih =>
            rw [List.flatten_cons, composeUnaryFns_append, List.map_cons, composeUnaryFns, ih]
      rw [← hflat (splitBlocks (m ^ k) m fs), splitBlocks_flatten (m ^ k) m fs hlen']

/-- Applying `bfvpCtx_k_level_compose` directly to a length-`m ^ k` list of 1-hole `FormulaCtx`s
plugged with a base `BoolFormula` `sub`. -/
theorem bfvpTree_unaryBlock_compose (ρ : Nat → Bool) (m k : Nat)
    (evalBlock : List UnaryBoolFn → UnaryBoolFn)
    (heval : ∀ gs : List UnaryBoolFn, gs.length = m → evalBlock gs = composeUnaryFns gs)
    (cs : List FormulaCtx) (hlen : cs.length = m ^ k) (sub : BoolFormula) :
    bfvpEval ρ ((composeCtxList cs).plug sub) =
      (evalUnaryBlockTree m evalBlock k (cs.map (ctxFn ρ))).apply (bfvpEval ρ sub) := by
  rw [bfvpCtx_k_level_compose m evalBlock heval k (cs.map (ctxFn ρ)) (by rw [List.length_map, hlen]),
    ← ctxFn_composeCtxList ρ cs, bfvpEval_plug]
  cases bfvpEval ρ sub <;> rfl

/-! ### 3.2: Exact Horizontal Tree-Slice Self-Reducibility of Canonical `bfvpWord` -/

/-- Starting bit offset in a height-`(a + b)` complete-binary-tree encoding of the `j`-th
(`j < 2^a`) height-`b` subtree at depth `a`, indexed left-to-right. -/
def treeSubtreeOffset : Nat → Nat → Nat → Nat → Nat
  | 0, _, off, _ => off
  | a + 1, b, off, j =>
      if j < 2 ^ a then
        treeSubtreeOffset a b (off + 2) j
      else
        treeSubtreeOffset a b (off + 2 + treeBits (a + b)) (j - 2 ^ a)

/-- Bounds check: `treeSubtreeOffset a b off j + treeBits b ≤ off + treeBits (a + b)` for `j < 2^a`. -/
theorem treeSubtreeOffset_bound :
    ∀ (a b off j : Nat), j < 2 ^ a →
      treeSubtreeOffset a b off j + treeBits b ≤ off + treeBits (a + b)
  | 0, b, off, _, _ => by simp [treeSubtreeOffset]
  | a + 1, b, off, j, hj => by
      dsimp only [treeSubtreeOffset]
      have htb : treeBits (a + 1 + b) = 2 + 2 * treeBits (a + b) := by
        rw [Nat.succ_add]; rfl
      rw [htb]
      split_ifs with hlt
      · have ih := treeSubtreeOffset_bound a b (off + 2) j hlt
        omega
      · have hj' : j - 2 ^ a < 2 ^ a := by rw [Nat.pow_succ, Nat.mul_two] at hj; omega
        have ih := treeSubtreeOffset_bound a b (off + 2 + treeBits (a + b)) (j - 2 ^ a) hj'
        omega

/-- Static wire layout of the top height-`a` skeleton when slicing a height-`(a + b)` complete
binary tree at depth `a`: `Sum.inl bitIdx` refers to an opcode bit of the original input word `w`,
and `Sum.inr leafIdx` refers to the `leafIdx`-th (`< 2^a`) height-`b` subtree output bit. -/
def topTreeLayout : Nat → Nat → Nat → Nat → List (Nat ⊕ Nat)
  | 0, _, _, leafBase => [.inr leafBase]
  | a + 1, b, off, leafBase =>
      [.inl off, .inl (off + 1)] ++
      topTreeLayout a b (off + 2) leafBase ++
      topTreeLayout a b (off + 2 + treeBits (a + b)) (leafBase + 2 ^ a)

/-- Exact length `treeBits a` of `topTreeLayout a b off leafBase`. -/
@[simp] theorem topTreeLayout_length :
    ∀ (a b off leafBase : Nat), (topTreeLayout a b off leafBase).length = treeBits a
  | 0, _, _, _ => rfl
  | a + 1, b, off, leafBase => by
      simp only [topTreeLayout, treeBits, List.length_append, List.length_cons, List.length_nil,
        topTreeLayout_length]
      omega

/-- Index validity of `topTreeLayout`: every `.inl idx` satisfies `idx < off + treeBits (a + b)`
and every `.inr j` satisfies `leafBase ≤ j < leafBase + 2 ^ a`. -/
theorem topTreeLayout_valid :
    ∀ (a b off leafBase : Nat) (e : Nat ⊕ Nat), e ∈ topTreeLayout a b off leafBase →
      match e with
      | .inl idx => off ≤ idx ∧ idx < off + treeBits (a + b)
      | .inr j => leafBase ≤ j ∧ j < leafBase + 2 ^ a
  | 0, _, _, leafBase, e, he => by
      have heq := List.mem_singleton.mp he; subst heq; exact ⟨Nat.le_refl _, by omega⟩
  | a + 1, b, off, leafBase, e, he => by
      dsimp only [topTreeLayout] at he
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      have htb : treeBits (a + 1 + b) = 2 + 2 * treeBits (a + b) := by
        rw [Nat.succ_add]; rfl
      rcases he with ((rfl | rfl) | hL) | hR
      · exact ⟨Nat.le_refl _, by rw [htb]; omega⟩
      · exact ⟨by omega, by rw [htb]; omega⟩
      · have ih := topTreeLayout_valid a b (off + 2) leafBase e hL
        cases e with
        | inl idx => rw [htb]; omega
        | inr j => rw [Nat.pow_succ, Nat.mul_two]; omega
      · have ih := topTreeLayout_valid a b (off + 2 + treeBits (a + b)) (leafBase + 2 ^ a) e hR
        cases e with
        | inl idx => rw [htb]; omega
        | inr j => rw [Nat.pow_succ, Nat.mul_two]; omega

/-- Materializes the height-`a` repacked tree word from original input `w` and bottom subtree
results `leafVals` according to `topTreeLayout`. -/
def evalTopTreeLayout (a b off leafBase : Nat) (w leafVals : Word) : Word :=
  (topTreeLayout a b off leafBase).map fun e =>
    match e with
    | .inl idx => lookup w idx
    | .inr j => lookup leafVals j

/-- Exact length `treeBits a` of `evalTopTreeLayout`. -/
@[simp] theorem evalTopTreeLayout_length (a b off leafBase : Nat) (w leafVals : Word) :
    (evalTopTreeLayout a b off leafBase w leafVals).length = treeBits a := by
  simp [evalTopTreeLayout]

/-- **Exact Horizontal Tree-Slice Self-Reducibility of `bfvpWord` (`evalTreeBits_block_compose`):**
Evaluating a height-`(a + b)` complete binary tree starting at `off` equals evaluating the
repacked height-`a` top tree whose `2^a` leaves are the exact outputs of the `2^a` height-`b`
subtrees at `treeSubtreeOffset a b off j`. -/
theorem evalTreeBits_block_compose :
    ∀ (a b off leafBase : Nat) (w leafVals : Word),
      (∀ j < 2 ^ a, lookup leafVals (leafBase + j) =
        evalTreeBits b w (treeSubtreeOffset a b off j)) →
      evalTreeBits a (evalTopTreeLayout a b off leafBase w leafVals) 0 =
        evalTreeBits (a + b) w off
  | 0, b, off, leafBase, w, leafVals, hleaf => by
      have h0 := hleaf 0 (by decide)
      simpa [evalTopTreeLayout, topTreeLayout, evalTreeBits, treeSubtreeOffset, lookup] using h0
  | a + 1, b, off, leafBase, w, leafVals, hleaf => by
      have hmap : evalTopTreeLayout (a + 1) b off leafBase w leafVals =
          [lookup w off, lookup w (off + 1)] ++
          evalTopTreeLayout a b (off + 2) leafBase w leafVals ++
          evalTopTreeLayout a b (off + 2 + treeBits (a + b)) (leafBase + 2 ^ a) w leafVals := by
        simp only [evalTopTreeLayout, topTreeLayout, List.map_append, List.map_cons, List.map_nil]
      rw [hmap, evalTreeBits_node a _ _ _ _ (evalTopTreeLayout_length a b (off + 2) leafBase w leafVals)]
      have hL := evalTreeBits_block_compose a b (off + 2) leafBase w leafVals fun j hj => by
        have h := hleaf j (by rw [Nat.pow_succ, Nat.mul_two]; omega)
        simpa [treeSubtreeOffset, hj] using h
      have hR := evalTreeBits_block_compose a b (off + 2 + treeBits (a + b)) (leafBase + 2 ^ a)
        w leafVals fun j hj => by
        have h := hleaf (2 ^ a + j) (by rw [Nat.pow_succ, Nat.mul_two]; omega)
        have hnot : ¬ (2 ^ a + j < 2 ^ a) := by omega
        have hsub : 2 ^ a + j - 2 ^ a = j := by omega
        have hassoc : leafBase + (2 ^ a + j) = leafBase + 2 ^ a + j := (Nat.add_assoc _ _ _).symm
        rw [← hassoc, h]
        dsimp only [treeSubtreeOffset]
        simp only [hnot, ↓reduceIte, hsub]
      rw [hL, hR, Nat.add_right_comm a 1 b]
      rfl

end PNP.AllenderKouckySelfReducibility
