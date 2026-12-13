/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import PNP.MonotoneAlgebraicCore
import PNP.TropicalSemiringNonSubtractionCore

/-!
# Monotone Counting Circuits (`{+, ×}`), Linearization, & Balanced Support Decomposition (Jukna '16)

This module formalizes the foundational `{+, ×}` counting-circuit framework, non-idempotent
polynomial semantics (`C`, `C_{0/1}`, `D`, `T`), and structural lower-bound lemmas from Stasys Jukna,
*Lower Bounds for Monotone Counting Circuits* (`https://eccc.weizmann.ac.il/report/2014/169/`,
`https://arxiv.org/abs/1502.01865`, *Discrete Appl. Math.* **211** (2016),
`https://doi.org/10.1016/j.dam.2016.04.024`):

1. **Variable Support, Linearization, & `{+, ×}` Semantics (`Section 1`):**
   - Defines monomial variable-support `varSupport m`, monomial length `monLen m = |varSupport m|`,
     polynomial support family `polySup P`, set join `setJoin A B = {a ∪ b | a ∈ A, b ∈ B}`,
     multilinear linearization `linPoly P`, and inclusion-minimal antichain `minSets A`.
   - Defines `ComputesPoly` (`C(f)`, non-idempotent `ℕ^N` agreement), `CountsPoly` (`C_{0/1}(f)`,
     `{0, 1}^N` agreement allowing `x^2 = x` while forbidding `x + x = x`), `DecidesPoly` (`D(f)`,
     `{0, 1}^N` zero-set agreement), and `TropPolyCirc` (`T(f)`, anchored to
     `PNP.TropicalSemiring.TropInt`), proving `D(f) ≤ C_{0/1}(f) ≤ C(f)`.

2. **`Claim 10` (Product-Grid Uniqueness) & `Lemma 5` (`sup(F) = sup(f)` & `min(F) = min(f)`) (`Section 2`):**
   - Proves `claim10_intPoly_eq_on_grid`: any formal `ℤ`-polynomial with individual variable
     degrees `≤ t_i` is uniquely determined by its values on any grid `S_1 × ⋯ × S_n` with
     `|S_i| ≥ t_i + 1`.
   - Deduces `computesPoly_iff_formalPoly_eq` (`F = f` formally), `lemma5_counts_iff_linPoly_eq`,
     `lemma5_counting_sup_eq` (`sup(F) = sup(f)`), `lemma5_deciding_iff_minSets_eq`
     (`min(F) = min(f)`), and the concrete non-idempotence witness separating `x^2` (counts `x`)
     from `2x` (decides `x` but does not count `x`).

3. **`Claims 11–12`, `Lemma 6(i)` & `Lemma 6(ii)`, & `Lemma 13` (`Section 3`):**
   - Proves `claim11_subadditive_tree_weighting` for subadditive DAG/tree weights.
   - Proves `claim12_gate_factorization` (`F = P_u · Q_u + R_u`) via fresh-variable substitution.
   - Proves `lemma6_balanced_decomposition`, `lemma6_counting_decomposition`, and
     `lemma6_part1_balanced_support_union`: every monomial of length `≥ m ≥ 2` appears `m`-balanced
     in at least one of at most `C_{0/1}(f)` sub-products `P · Q` with `sup(P · Q) ⊆ sup(f)`.
   - Defines the `r`-th degree `hashDeg r A` (`#_r(A)`) and proves `lemma13_setJoin_card_le`
     (`|B * C| ≤ #_r(A) · #_{m - r}(A)`).
-/

namespace PNP.Jukna16MonotoneCountingCore

open scoped BigOperators
open PNP.MonotoneAlgebraicCore
open PNP.TropicalSemiring (TropInt tropAdd tropMul tropZero tropOne tropLe)

/-! ## Section 1: Variable Support, Set Join, Linearization, & `{+, ×}` Complexity -/

/-- Variable support `{i | 0 < m.exp i}` of a monomial `m : Monomial N`. -/
def varSupport {N : Nat} (m : Monomial N) : Finset (Fin N) :=
  Finset.univ.filter (fun i => 0 < m.exp i)

/-- Membership in `varSupport m`. -/
@[simp]
theorem mem_varSupport {N : Nat} {m : Monomial N} {i : Fin N} :
    i ∈ varSupport m ↔ 0 < m.exp i := by
  simp [varSupport]

/-- Monomial length `|varSupport m|` (number of distinct variables with nonzero exponent). -/
def monLen {N : Nat} (m : Monomial N) : Nat :=
  (varSupport m).card

/-- `varSupport` of the constant monomial `0` is `∅`. -/
@[simp]
theorem varSupport_zero (N : Nat) : varSupport (0 : Monomial N) = ∅ := by
  ext i; simp

/-- `monLen 0 = 0`. -/
@[simp]
theorem monLen_zero (N : Nat) : monLen (0 : Monomial N) = 0 := by
  simp [monLen]

/-- `varSupport` of `Monomial.single i` is `{i}`. -/
@[simp]
theorem varSupport_single {N : Nat} (i : Fin N) :
    varSupport (Monomial.single i) = {i} := by
  ext j
  simp only [mem_varSupport, Monomial.single_exp, Finset.mem_singleton]
  split_ifs with h <;> simp [h]

/-- `monLen (Monomial.single i) = 1`. -/
@[simp]
theorem monLen_single {N : Nat} (i : Fin N) : monLen (Monomial.single i) = 1 := by
  simp [monLen]

/-- Variable support is additive-as-union under monomial multiplication:
`varSupport (a + b) = varSupport a ∪ varSupport b`. -/
@[simp]
theorem varSupport_add {N : Nat} (a b : Monomial N) :
    varSupport (a + b) = varSupport a ∪ varSupport b := by
  ext i
  simp only [mem_varSupport, Monomial.add_exp, Finset.mem_union]
  omega

/-- Monomial length is subadditive: `monLen (a + b) ≤ monLen a + monLen b`. -/
theorem monLen_add_le {N : Nat} (a b : Monomial N) :
    monLen (a + b) ≤ monLen a + monLen b := by
  unfold monLen
  rw [varSupport_add]
  exact Finset.card_union_le _ _

/-- Monomial length is at most the total degree. -/
theorem monLen_le_degree {N : Nat} (m : Monomial N) : monLen m ≤ m.degree := by
  unfold monLen Monomial.degree
  calc
    (varSupport m).card = ∑ _i ∈ varSupport m, 1 := by simp
    _ ≤ ∑ i ∈ varSupport m, m.exp i :=
      Finset.sum_le_sum fun i hi => mem_varSupport.mp hi
    _ ≤ ∑ i : Fin N, m.exp i :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Multilinear monomial `∏_{i ∈ u} x_i` corresponding to variable subset `u : Finset (Fin N)`. -/
def setToMonomial {N : Nat} (u : Finset (Fin N)) : Monomial N :=
  ⟨fun i => if i ∈ u then 1 else 0⟩

/-- Exponent of `setToMonomial u` at coordinate `i`. -/
@[simp]
theorem setToMonomial_exp {N : Nat} (u : Finset (Fin N)) (i : Fin N) :
    (setToMonomial u).exp i = if i ∈ u then 1 else 0 := rfl

/-- `varSupport (setToMonomial u) = u`. -/
@[simp]
theorem varSupport_setToMonomial {N : Nat} (u : Finset (Fin N)) :
    varSupport (setToMonomial u) = u := by
  ext i
  simp only [mem_varSupport, setToMonomial_exp]
  split_ifs with h <;> simp [h]

/-- `setToMonomial` is injective on `Finset (Fin N)`. -/
theorem setToMonomial_injective (N : Nat) :
    Function.Injective (@setToMonomial N) := by
  intro u v h
  have := congrArg varSupport h
  simpa using this

/-- Total degree of `setToMonomial u` equals `u.card`. -/
@[simp]
theorem degree_setToMonomial {N : Nat} (u : Finset (Fin N)) :
    (setToMonomial u).degree = u.card := by
  unfold Monomial.degree
  simp [setToMonomial]

/-- `monLen (setToMonomial u) = u.card`. -/
@[simp]
theorem monLen_setToMonomial {N : Nat} (u : Finset (Fin N)) :
    monLen (setToMonomial u) = u.card := by
  simp [monLen]

/-- Evaluation of a monomial `m` at a `0-1` vector `boolToNatVec a`. -/
def boolToNatVec {N : Nat} (a : Fin N → Bool) : Fin N → Nat :=
  fun i => if a i then 1 else 0

/-- A monomial evaluates to `1` on `boolToNatVec a` iff `a` is `true` on every variable in
`varSupport m`, and `0` otherwise. -/
theorem monomial_eval_boolToNatVec {N : Nat} (m : Monomial N) (a : Fin N → Bool) :
    m.eval (boolToNatVec a) = if ∀ i ∈ varSupport m, a i = true then 1 else 0 := by
  unfold Monomial.eval boolToNatVec
  split_ifs with h
  · refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : i ∈ varSupport m
    · rw [h i hi]; simp
    · have hexp : m.exp i = 0 := by
        have h' := mt (@mem_varSupport N m i).mpr hi
        omega
      simp [hexp]
  · push Not at h
    obtain ⟨i, hi, hfalse⟩ := h
    have ha : a i = false := Bool.eq_false_iff.mpr hfalse
    have hpow : (if a i then (1 : Nat) else 0) ^ m.exp i = 0 := by
      rw [ha]; simp [Nat.ne_of_gt (mem_varSupport.mp hi)]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hpow

/-- On `0-1` inputs, `setToMonomial (varSupport m)` evaluates identically to `m`. -/
theorem setToMonomial_varSupport_eval_bool {N : Nat} (m : Monomial N) (a : Fin N → Bool) :
    (setToMonomial (varSupport m)).eval (boolToNatVec a) = m.eval (boolToNatVec a) := by
  rw [monomial_eval_boolToNatVec, monomial_eval_boolToNatVec, varSupport_setToMonomial]

/-- Support family `sup(P) = {varSupport m | m ∈ P.supp}` of a formal polynomial `P`. -/
def polySup {N : Nat} (P : MonoFormalPoly N) : Finset (Finset (Fin N)) :=
  P.supp.image varSupport

/-- Membership characterization for `polySup P`. -/
@[simp]
theorem mem_polySup {N : Nat} {P : MonoFormalPoly N} {u : Finset (Fin N)} :
    u ∈ polySup P ↔ ∃ m ∈ P.supp, varSupport m = u :=
  Finset.mem_image

/-- Combinatorial set join `A * B = {a ∪ b | a ∈ A, b ∈ B}`. -/
def setJoin {N : Nat} (A B : Finset (Finset (Fin N))) : Finset (Finset (Fin N)) :=
  A.biUnion (fun a => B.image (fun b => a ∪ b))

/-- Membership characterization for `setJoin`. -/
@[simp]
theorem mem_setJoin {N : Nat} {A B : Finset (Finset (Fin N))} {u : Finset (Fin N)} :
    u ∈ setJoin A B ↔ ∃ a ∈ A, ∃ b ∈ B, a ∪ b = u := by
  simp [setJoin]

/-- `polySup` distributes over polynomial addition as set union: `sup(P + Q) = sup(P) ∪ sup(Q)`. -/
theorem polySup_addPoly {N : Nat} (P Q : MonoFormalPoly N) :
    polySup (MonoFormalPoly.addPoly P Q) = polySup P ∪ polySup Q := by
  simp only [polySup, MonoFormalPoly.addPoly, Finset.image_union]

/-- `polySup` distributes over polynomial multiplication as `setJoin`: `sup(P · Q) = sup(P) * sup(Q)`. -/
theorem polySup_mulPoly {N : Nat} (P Q : MonoFormalPoly N) :
    polySup (MonoFormalPoly.mulPoly P Q) = setJoin (polySup P) (polySup Q) := by
  ext u
  simp only [mem_polySup, MonoFormalPoly.mulPoly, mem_minkowskiSum, mem_setJoin]
  constructor
  · rintro ⟨m, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨varSupport a, ⟨a, ha, rfl⟩, varSupport b, ⟨b, hb, rfl⟩, (varSupport_add a b).symm⟩
  · rintro ⟨ua, ⟨a, ha, rfl⟩, ub, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, varSupport_add a b⟩

/-- Multilinear linearization `lin(P)` obtained by dropping all nonzero exponents in each monomial of `P`. -/
def linPoly {N : Nat} (P : MonoFormalPoly N) : MonoFormalPoly N where
  supp := (polySup P).image setToMonomial
  coeff m := ∑ m' ∈ P.supp, if setToMonomial (varSupport m') = m then P.coeff m' else 0

/-- Every monomial in `(linPoly P).supp` has exponent `≤ 1` in every coordinate (multilinear). -/
theorem linPoly_multilinear {N : Nat} (P : MonoFormalPoly N) :
    ∀ m ∈ (linPoly P).supp, ∀ i : Fin N, m.exp i ≤ 1 := by
  intro m hm i
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hm
  simp only [setToMonomial_exp]
  split_ifs <;> omega

/-- `linPoly P` satisfies `Valid` whenever `P.Valid`. -/
theorem linPoly_valid {N : Nat} {P : MonoFormalPoly N} (hP : P.Valid) :
    (linPoly P).Valid := by
  intro m
  unfold linPoly
  simp only [Finset.mem_image, mem_polySup]
  constructor
  · rintro ⟨u, ⟨m₀, hm₀, rfl⟩, rfl⟩
    have hpos : 0 < P.coeff m₀ := (hP m₀).mp hm₀
    have hle : P.coeff m₀ ≤
        ∑ m' ∈ P.supp, if setToMonomial (varSupport m') = setToMonomial (varSupport m₀)
          then P.coeff m' else 0 := by
      have hterm := Finset.single_le_sum
        (f := fun m' => if setToMonomial (varSupport m') = setToMonomial (varSupport m₀)
          then P.coeff m' else 0)
        (fun _ _ => Nat.zero_le _) hm₀
      simpa using hterm
    omega
  · intro hpos
    by_contra hnone
    have hzero : (∑ m' ∈ P.supp,
        if setToMonomial (varSupport m') = m then P.coeff m' else 0) = 0 := by
      refine Finset.sum_eq_zero fun m' hm' => ?_
      have hne : setToMonomial (varSupport m') ≠ m := fun heq =>
        hnone ⟨varSupport m', ⟨m', hm', rfl⟩, heq⟩
      simp [hne]
    omega

/-- `polySup (linPoly P) = polySup P`. -/
@[simp]
theorem polySup_linPoly {N : Nat} (P : MonoFormalPoly N) :
    polySup (linPoly P) = polySup P := by
  ext u
  simp only [mem_polySup, linPoly, Finset.mem_image]
  constructor
  · rintro ⟨m, ⟨v, hv, rfl⟩, rfl⟩
    simpa using hv
  · intro hu
    exact ⟨setToMonomial u, ⟨u, hu, rfl⟩, varSupport_setToMonomial u⟩

/-- On every `0-1` input vector `boolToNatVec a`, `(linPoly P).eval = P.eval`. -/
theorem linPoly_eval_bool {N : Nat} (P : MonoFormalPoly N) (a : Fin N → Bool) :
    (linPoly P).eval (boolToNatVec a) = P.eval (boolToNatVec a) := by
  unfold MonoFormalPoly.eval linPoly
  dsimp only
  simp only [Nat.cast_id]
  rw [Finset.sum_image (fun u₁ _ u₂ _ h => setToMonomial_injective N h)]
  have hterm :
      (∑ u ∈ polySup P,
        (∑ m' ∈ P.supp, if setToMonomial (varSupport m') = setToMonomial u then P.coeff m' else 0) *
          (setToMonomial u).eval (boolToNatVec a)) =
      ∑ u ∈ polySup P, ∑ m' ∈ P.supp,
        if varSupport m' = u then P.coeff m' * m'.eval (boolToNatVec a) else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m' _ => ?_
    by_cases hvu : varSupport m' = u
    · have hsm : setToMonomial (varSupport m') = setToMonomial u := congrArg setToMonomial hvu
      split_ifs
      rw [← hvu, setToMonomial_varSupport_eval_bool]
    · have hsm : setToMonomial (varSupport m') ≠ setToMonomial u :=
        fun h => hvu (setToMonomial_injective N h)
      split_ifs with h_eq
      · exact False.elim (hsm h_eq)
      · simp
  rw [hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m' hm' => ?_
  have hmem : varSupport m' ∈ polySup P := mem_polySup.mpr ⟨m', hm', rfl⟩
  rw [Finset.sum_eq_single (varSupport m')]
  · simp
  · intro u _ hne; simp [hne.symm]
  · intro hnot; exact False.elim (hnot hmem)

/-- Inclusion-minimal elements `min(A)` of a set family `A : Finset (Finset (Fin N))`. -/
def minSets {N : Nat} (A : Finset (Finset (Fin N))) : Finset (Finset (Fin N)) :=
  A.filter (fun u => ∀ v ∈ A, v ⊆ u → v = u)

/-- Membership characterization for `minSets A`. -/
@[simp]
theorem mem_minSets {N : Nat} {A : Finset (Finset (Fin N))} {u : Finset (Fin N)} :
    u ∈ minSets A ↔ u ∈ A ∧ ∀ v ∈ A, v ⊆ u → v = u :=
  Finset.mem_filter

/-- `minSets A` forms an antichain under set inclusion. -/
theorem minSets_antichain {N : Nat} (A : Finset (Finset (Fin N))) :
    ∀ u ∈ minSets A, ∀ v ∈ minSets A, u ⊆ v → u = v := by
  intro u hu v hv huv
  exact (mem_minSets.mp hv).2 u (mem_minSets.mp hu).1 huv

/-- Every set `u ∈ A` contains at least one minimal member `v ∈ minSets A`. -/
theorem exists_subset_minSets {N : Nat} {A : Finset (Finset (Fin N))} {u : Finset (Fin N)}
    (hu : u ∈ A) : ∃ v ∈ minSets A, v ⊆ u := by
  suffices h : ∀ k : Nat, ∀ s ∈ A, s.card ≤ k → ∃ v ∈ minSets A, v ⊆ s from
    h u.card u hu (le_refl _)
  intro k
  induction k with
  | zero =>
      intro s hs hcard
      refine ⟨s, mem_minSets.mpr ⟨hs, fun w _ hws => ?_⟩, Finset.Subset.refl _⟩
      have hsc : s.card = 0 := Nat.eq_zero_of_le_zero hcard
      have hwc : w.card = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (Finset.card_le_card hws) hcard)
      rw [Finset.card_eq_zero.mp hsc, Finset.card_eq_zero.mp hwc]
  | succ k ih =>
      intro s hs hcard
      by_cases hmin : ∀ w ∈ A, w ⊆ s → w = s
      · exact ⟨s, mem_minSets.mpr ⟨hs, hmin⟩, Finset.Subset.refl _⟩
      · push Not at hmin
        obtain ⟨w, hwA, hws, hwne⟩ := hmin
        have hlt : w.card < s.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hws, hwne⟩)
        obtain ⟨v, hvmin, hvw⟩ := ih w hwA (by omega)
        exact ⟨v, hvmin, Finset.Subset.trans hvw hws⟩

/-- `C : MonotoneAlgCirc N` **computes** `P` if `evalMonotone C a = P.eval a` on all `a : Fin N → Nat`. -/
def ComputesPoly {N : Nat} (C : MonotoneAlgCirc N) (P : MonoFormalPoly N) : Prop :=
  ∀ a : Fin N → Nat, evalMonotone C a = P.eval a

/-- `C : MonotoneAlgCirc N` **counts** `P` if `evalMonotone C = P.eval` on all `{0, 1}` vectors. -/
def CountsPoly {N : Nat} (C : MonotoneAlgCirc N) (P : MonoFormalPoly N) : Prop :=
  ∀ a : Fin N → Bool, evalMonotone C (boolToNatVec a) = P.eval (boolToNatVec a)

/-- `C : MonotoneAlgCirc N` **decides** `P` if it has the same `{0, 1}` roots as `P`. -/
def DecidesPoly {N : Nat} (C : MonotoneAlgCirc N) (P : MonoFormalPoly N) : Prop :=
  ∀ a : Fin N → Bool, evalMonotone C (boolToNatVec a) = 0 ↔ P.eval (boolToNatVec a) = 0

/-- `C : MonotoneAlgCirc N` **approximates** `P` (Jukna '16 Table 1) if `sup(F) = sup(f)`. -/
def ApproxSupPoly {N : Nat} (C : MonotoneAlgCirc N) (P : MonoFormalPoly N) : Prop :=
  polySup C.formalPoly = polySup P

/-- Every computing circuit is a counting circuit. -/
theorem ComputesPoly.toCountsPoly {N : Nat} {C : MonotoneAlgCirc N} {P : MonoFormalPoly N}
    (h : ComputesPoly C P) : CountsPoly C P :=
  fun a => h (boolToNatVec a)

/-- Every counting circuit is a deciding circuit. -/
theorem CountsPoly.toDecidesPoly {N : Nat} {C : MonotoneAlgCirc N} {P : MonoFormalPoly N}
    (h : CountsPoly C P) : DecidesPoly C P :=
  fun a => by rw [h a]

private def appendGateWire {N : Nat} (gs : List (MonoAlgGate N)) (g : MonoAlgGate N) :
    List (MonoAlgGate N) × MonoAlgWire N :=
  (gs ++ [g], .gate gs.length)

private def powerWire {N : Nat} (i : Fin N) :
    Nat → List (MonoAlgGate N) → List (MonoAlgGate N) × MonoAlgWire N
  | 0, gs => (gs, .const 1)
  | 1, gs => (gs, .var i)
  | k + 2, gs =>
      let (gs₁, w₁) := powerWire i (k + 1) gs
      appendGateWire gs₁ (.mul w₁ (.var i))

private def scalarMulWire {N : Nat} (c : Nat) (w : MonoAlgWire N)
    (gs : List (MonoAlgGate N)) : List (MonoAlgGate N) × MonoAlgWire N :=
  (gs ++ [.mul (.const c) w], .gate gs.length)

private def monomialProdWire {N : Nat} (m : Monomial N) :
    List (Fin N) → List (MonoAlgGate N) → List (MonoAlgGate N) × MonoAlgWire N
  | [], gs => (gs, .const 1)
  | i :: is, gs =>
      let (gs₁, w₁) := powerWire i (m.exp i) gs
      let (gs₂, w₂) := monomialProdWire m is gs₁
      appendGateWire gs₂ (.mul w₁ w₂)

private def sumTermsWire {N : Nat} (P : MonoFormalPoly N) :
    List (Monomial N) → List (MonoAlgGate N) → List (MonoAlgGate N) × MonoAlgWire N
  | [], gs => (gs, .const 0)
  | m :: ms, gs =>
      let (gs₁, wm) := monomialProdWire m (List.finRange N) gs
      let (gs₂, wcm) := scalarMulWire (P.coeff m) wm gs₁
      let (gs₃, wrest) := sumTermsWire P ms gs₂
      appendGateWire gs₃ (.add wcm wrest)

private theorem monoWire_valid_of_le {N b₁ b₂ : Nat} (hb : b₁ ≤ b₂) {w : MonoAlgWire N}
    (hw : w.valid b₁ = true) : w.valid b₂ = true := by
  cases w with
  | const _ | var _ => rfl
  | gate idx =>
      simp only [MonoAlgWire.valid, decide_eq_true_eq] at hw ⊢
      omega

private theorem evalMonoAlgGates_len {N : Nat} {S : Type*} [Semiring S] :
    ∀ (x : Fin N → S) (gs : List (MonoAlgGate N)) (acc : List S),
      (evalMonoAlgGates x gs acc).length = acc.length + gs.length
  | _, [], acc => by simp [evalMonoAlgGates]
  | x, g :: gs, acc => by
      change (evalMonoAlgGates x gs (acc ++ [g.eval x acc])).length = acc.length + (gs.length + 1)
      rw [evalMonoAlgGates_len x gs (acc ++ [g.eval x acc])]
      simp; omega

private theorem evalMonoAlgGates_pref_getD {N : Nat} {S : Type*} [Semiring S] :
    ∀ (x : Fin N → S) (gs : List (MonoAlgGate N)) (acc : List S) (idx : Nat),
      idx < acc.length → (evalMonoAlgGates x gs acc).getD idx 0 = acc.getD idx 0
  | _, [], _, _, _ => rfl
  | x, g :: gs, acc, idx, hidx => by
      have hidx' : idx < (acc ++ [g.eval x acc]).length := by simp; omega
      change (evalMonoAlgGates x gs (acc ++ [g.eval x acc])).getD idx 0 = acc.getD idx 0
      rw [evalMonoAlgGates_pref_getD x gs (acc ++ [g.eval x acc]) idx hidx',
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hidx]

private theorem monoWire_eval_ext {N : Nat} {S : Type*} [Semiring S]
    (x : Fin N → S) (gs ext : List (MonoAlgGate N))
    {w : MonoAlgWire N} (hw : w.valid gs.length = true) :
    w.eval x (evalMonoAlgGates x (gs ++ ext) []) =
      w.eval x (evalMonoAlgGates x gs []) := by
  cases w with
  | const _ | var _ => rfl
  | gate idx =>
      have hlt : idx < gs.length := of_decide_eq_true hw
      have hlen : (evalMonoAlgGates x gs []).length = gs.length := by
        rw [evalMonoAlgGates_len]; simp
      rw [evalMonoAlgGates]
      rw [List.foldl_append]
      exact evalMonoAlgGates_pref_getD x ext (evalMonoAlgGates x gs []) idx (by omega)

private theorem appendGateWire_spec {N : Nat}
    (gs : List (MonoAlgGate N)) (g : MonoAlgGate N)
    (hWF : ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true)
    (hg : g.valid gs.length = true) :
    (∀ (i : Nat) (hi : i < (appendGateWire gs g).1.length), (appendGateWire gs g).1[i].valid i = true) ∧
      (appendGateWire gs g).2.valid (appendGateWire gs g).1.length = true ∧
      gs.length ≤ (appendGateWire gs g).1.length ∧
      ∀ {S : Type*} [Semiring S] (x : Fin N → S),
        (appendGateWire gs g).2.eval x (evalMonoAlgGates x (appendGateWire gs g).1 []) =
          g.eval x (evalMonoAlgGates x gs []) := by
  dsimp only [appendGateWire]
  refine ⟨fun i hi => ?_, by simp [MonoAlgWire.valid], by simp, fun x => ?_⟩
  · simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < gs.length
    · rw [List.getElem_append_left hlt]; exact hWF i hlt
    · have : i = gs.length := by omega
      subst this; simpa using hg
  · have hfold : evalMonoAlgGates x (gs ++ [g]) [] =
        evalMonoAlgGates x gs [] ++ [g.eval x (evalMonoAlgGates x gs [])] := by
      unfold evalMonoAlgGates; rw [List.foldl_append]; rfl
    rw [hfold]
    have hlen : (evalMonoAlgGates x gs []).length = gs.length := by
      rw [evalMonoAlgGates_len]; simp
    simp only [MonoAlgWire.eval, List.getD_eq_getElem?_getD, ← hlen]
    rw [List.getElem?_append_right (le_refl _)]
    simp

private theorem powerWire_spec {N : Nat} (i : Fin N) :
    ∀ (k : Nat) (gs : List (MonoAlgGate N)),
      (∀ (j : Nat) (hj : j < gs.length), gs[j].valid j = true) →
      (∀ (j : Nat) (hj : j < (powerWire i k gs).1.length), (powerWire i k gs).1[j].valid j = true) ∧
      (powerWire i k gs).2.valid (powerWire i k gs).1.length = true ∧
      gs.length ≤ (powerWire i k gs).1.length ∧
      (∃ ext, (powerWire i k gs).1 = gs ++ ext) ∧
      ∀ {S : Type*} [Semiring S] (x : Fin N → S),
        (powerWire i k gs).2.eval x (evalMonoAlgGates x (powerWire i k gs).1 []) = x i ^ k
  | 0, gs, hWF => ⟨hWF, rfl, le_refl _, ⟨[], by simp [powerWire]⟩, fun x => by simp [powerWire, MonoAlgWire.eval]⟩
  | 1, gs, hWF => ⟨hWF, rfl, le_refl _, ⟨[], by simp [powerWire]⟩, fun x => by simp [powerWire, MonoAlgWire.eval]⟩
  | k + 2, gs, hWF => by
      obtain ⟨hWF₁, hv₁, hlen₁, ⟨ext₁, hext₁⟩, hev₁⟩ := powerWire_spec i (k + 1) gs hWF
      let s₁ := powerWire i (k + 1) gs
      have hg : (MonoAlgGate.mul s₁.2 (.var i)).valid s₁.1.length = true :=
        (Bool.and_eq_true _ _).mpr ⟨hv₁, rfl⟩
      obtain ⟨hWF₂, hv₂, hlen₂, hev₂⟩ := appendGateWire_spec s₁.1 (.mul s₁.2 (.var i)) hWF₁ hg
      refine ⟨hWF₂, hv₂, le_trans hlen₁ hlen₂, ⟨ext₁ ++ [.mul s₁.2 (.var i)], by
        simp only [powerWire, appendGateWire, hext₁, List.append_assoc]; rfl⟩, fun x => ?_⟩
      change (appendGateWire s₁.1 (.mul s₁.2 (.var i))).2.eval x
          (evalMonoAlgGates x (appendGateWire s₁.1 (.mul s₁.2 (.var i))).1 []) = x i ^ (k + 2)
      rw [hev₂ x]
      dsimp only [MonoAlgGate.eval]
      rw [hev₁ x]
      simp [MonoAlgWire.eval, pow_succ]

private theorem monomialProdWire_spec {N : Nat} (m : Monomial N) :
    ∀ (is : List (Fin N)) (gs : List (MonoAlgGate N)),
      (∀ (j : Nat) (hj : j < gs.length), gs[j].valid j = true) →
      (∀ (j : Nat) (hj : j < (monomialProdWire m is gs).1.length),
        (monomialProdWire m is gs).1[j].valid j = true) ∧
      (monomialProdWire m is gs).2.valid (monomialProdWire m is gs).1.length = true ∧
      gs.length ≤ (monomialProdWire m is gs).1.length ∧
      (∃ ext, (monomialProdWire m is gs).1 = gs ++ ext) ∧
      ∀ {S : Type*} [CommSemiring S] (x : Fin N → S),
        (monomialProdWire m is gs).2.eval x (evalMonoAlgGates x (monomialProdWire m is gs).1 []) =
          (is.map fun i => x i ^ m.exp i).prod
  | [], gs, hWF => ⟨hWF, rfl, le_refl _, ⟨[], by simp [monomialProdWire]⟩,
      fun x => by simp [monomialProdWire, MonoAlgWire.eval]⟩
  | i :: is, gs, hWF => by
      obtain ⟨hWF₁, hv₁, hlen₁, ⟨ext₁, hext₁⟩, hev₁⟩ := powerWire_spec i (m.exp i) gs hWF
      obtain ⟨hWF₂, hv₂, hlen₂, ⟨ext₂, hext₂⟩, hev₂⟩ :=
        monomialProdWire_spec m is (powerWire i (m.exp i) gs).1 hWF₁
      let s₁ := powerWire i (m.exp i) gs
      let s₂ := monomialProdWire m is s₁.1
      have hv₁' : s₁.2.valid s₂.1.length = true := monoWire_valid_of_le hlen₂ hv₁
      have hg : (MonoAlgGate.mul s₁.2 s₂.2).valid s₂.1.length = true :=
        (Bool.and_eq_true _ _).mpr ⟨hv₁', hv₂⟩
      obtain ⟨hWF₃, hv₃, hlen₃, hev₃⟩ := appendGateWire_spec s₂.1 (.mul s₁.2 s₂.2) hWF₂ hg
      refine ⟨hWF₃, hv₃, le_trans hlen₁ (le_trans hlen₂ hlen₃),
        ⟨ext₁ ++ ext₂ ++ [.mul s₁.2 s₂.2], by
          dsimp only [monomialProdWire, appendGateWire, s₂, s₁]
          rw [hext₂, hext₁]
          simp only [List.append_assoc]⟩,
        fun x => ?_⟩
      change (appendGateWire s₂.1 (.mul s₁.2 s₂.2)).2.eval x
          (evalMonoAlgGates x (appendGateWire s₂.1 (.mul s₁.2 s₂.2)).1 []) =
        ((i :: is).map fun i' => x i' ^ m.exp i').prod
      rw [hev₃ x]
      dsimp only [MonoAlgGate.eval]
      have hs₁_ext : s₁.2.eval x (evalMonoAlgGates x s₂.1 []) = x i ^ m.exp i := by
        rw [hext₂, monoWire_eval_ext x s₁.1 ext₂ hv₁]; exact hev₁ x
      rw [hs₁_ext, hev₂ x, List.map_cons, List.prod_cons]

private theorem sumTermsWire_spec {N : Nat} (P : MonoFormalPoly N) :
    ∀ (ms : List (Monomial N)) (gs : List (MonoAlgGate N)),
      (∀ (j : Nat) (hj : j < gs.length), gs[j].valid j = true) →
      (∀ (j : Nat) (hj : j < (sumTermsWire P ms gs).1.length), (sumTermsWire P ms gs).1[j].valid j = true) ∧
      (sumTermsWire P ms gs).2.valid (sumTermsWire P ms gs).1.length = true ∧
      gs.length ≤ (sumTermsWire P ms gs).1.length ∧
      (∃ ext, (sumTermsWire P ms gs).1 = gs ++ ext) ∧
      ∀ {S : Type*} [CommSemiring S] (x : Fin N → S),
        (sumTermsWire P ms gs).2.eval x (evalMonoAlgGates x (sumTermsWire P ms gs).1 []) =
          (ms.map fun m => (P.coeff m : S) * m.eval x).sum
  | [], gs, hWF => ⟨hWF, rfl, le_refl _, ⟨[], by simp [sumTermsWire]⟩,
      fun x => by simp [sumTermsWire, MonoAlgWire.eval]⟩
  | m :: ms, gs, hWF => by
      obtain ⟨hWF₁, hv₁, hlen₁, ⟨ext₁, hext₁⟩, hev₁⟩ :=
        monomialProdWire_spec m (List.finRange N) gs hWF
      let s₁ := monomialProdWire m (List.finRange N) gs
      have hg₁ : (MonoAlgGate.mul (.const (P.coeff m)) s₁.2).valid s₁.1.length = true :=
        (Bool.and_eq_true _ _).mpr ⟨rfl, hv₁⟩
      obtain ⟨hWFcm, hvcm, hlencm, hevcm⟩ :=
        appendGateWire_spec s₁.1 (.mul (.const (P.coeff m)) s₁.2) hWF₁ hg₁
      let s₂ := scalarMulWire (P.coeff m) s₁.2 s₁.1
      have hs₂_eq : s₂ = appendGateWire s₁.1 (.mul (.const (P.coeff m)) s₁.2) := rfl
      obtain ⟨hWF₃, hv₃, hlen₃, ⟨ext₃, hext₃⟩, hev₃⟩ := sumTermsWire_spec P ms s₂.1 hWFcm
      let s₃ := sumTermsWire P ms s₂.1
      have hvcm' : s₂.2.valid s₃.1.length = true := monoWire_valid_of_le hlen₃ hvcm
      have hg₃ : (MonoAlgGate.add s₂.2 s₃.2).valid s₃.1.length = true :=
        (Bool.and_eq_true _ _).mpr ⟨hvcm', hv₃⟩
      obtain ⟨hWF₄, hv₄, hlen₄, hev₄⟩ := appendGateWire_spec s₃.1 (.add s₂.2 s₃.2) hWF₃ hg₃
      refine ⟨hWF₄, hv₄, le_trans hlen₁ (le_trans hlencm (le_trans hlen₃ hlen₄)),
        ⟨ext₁ ++ [.mul (.const (P.coeff m)) s₁.2] ++ ext₃ ++ [.add s₂.2 s₃.2], by
          dsimp only [sumTermsWire]
          change (sumTermsWire P ms s₂.1).1 ++ [MonoAlgGate.add s₂.2 (sumTermsWire P ms s₂.1).2] = _
          rw [hext₃]
          dsimp only [s₃, s₂, scalarMulWire, s₁]
          rw [hext₁]
          simp only [List.append_assoc]⟩,
        fun {S} [CommSemiring S] x => ?_⟩
      change (appendGateWire s₃.1 (.add s₂.2 s₃.2)).2.eval x
          (evalMonoAlgGates x (appendGateWire s₃.1 (.add s₂.2 s₃.2)).1 []) =
        ((m :: ms).map fun m' => (P.coeff m' : S) * m'.eval x).sum
      rw [hev₄ x]
      dsimp only [MonoAlgGate.eval]
      have hs₂_ext : s₂.2.eval x (evalMonoAlgGates x s₃.1 []) =
          (P.coeff m : S) * m.eval x := by
        dsimp only [sumTermsWire, s₃] at *
        rw [hext₃, hs₂_eq, monoWire_eval_ext x (appendGateWire s₁.1 (.mul (.const (P.coeff m)) s₁.2)).1
          ext₃ hvcm, hevcm x]
        dsimp only [MonoAlgGate.eval]
        rw [hev₁ x]
        simp only [MonoAlgWire.eval, ← Fin.prod_univ_def]
        rfl
      rw [hs₂_ext, hev₃ x, List.map_cons, List.sum_cons]

private theorem list_map_sum_toList {α : Type*} {M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → M) :
    (s.toList.map f).sum = ∑ a ∈ s, f a := by
  have h1 : ∑ a ∈ s, f a = (s.val.map f).sum := rfl
  rw [h1, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]

/-- Every `P : MonoFormalPoly N` is computed by a well-formed `MonotoneAlgCirc N`. -/
theorem monoFormalPoly_exists_circ {N : Nat} (P : MonoFormalPoly N) :
    ∃ C : MonotoneAlgCirc N, C.WellFormed ∧ ComputesPoly C P := by
  classical
  let ms := P.supp.toList
  let res := sumTermsWire P ms []
  have hspec := sumTermsWire_spec P ms [] (fun _ h => absurd h (Nat.not_lt_zero _))
  refine ⟨⟨res.1, res.2⟩, ⟨hspec.2.1, hspec.1⟩, fun a => ?_⟩
  unfold evalMonotone
  rw [hspec.2.2.2.2 a]
  unfold MonoFormalPoly.eval
  exact list_map_sum_toList P.supp (fun m => (P.coeff m : Nat) * m.eval a)

/-- Every `P : MonoFormalPoly N` admits at least one counting circuit. -/
theorem monoFormalPoly_exists_counting_circ {N : Nat} (P : MonoFormalPoly N) :
    ∃ C : MonotoneAlgCirc N, C.WellFormed ∧ CountsPoly C P :=
  let ⟨C, hWF, hcomp⟩ := monoFormalPoly_exists_circ P
  ⟨C, hWF, hcomp.toCountsPoly⟩

/-- Every `P : MonoFormalPoly N` admits at least one deciding circuit. -/
theorem monoFormalPoly_exists_deciding_circ {N : Nat} (P : MonoFormalPoly N) :
    ∃ C : MonotoneAlgCirc N, C.WellFormed ∧ DecidesPoly C P :=
  let ⟨C, hWF, hcnt⟩ := monoFormalPoly_exists_counting_circ P
  ⟨C, hWF, hcnt.toDecidesPoly⟩

open Classical in
/-- Minimum `{+, ×}` circuit size `C(f)` computing `P` over `ℕ^N` (non-idempotent). -/
noncomputable def computingComplexity {N : Nat} (P : MonoFormalPoly N) : Nat :=
  Nat.find (p := fun s => ∃ C : MonotoneAlgCirc N, C.WellFormed ∧ ComputesPoly C P ∧ C.size = s)
    (let ⟨C, hWF, h⟩ := monoFormalPoly_exists_circ P; ⟨C.size, C, hWF, h, rfl⟩)

open Classical in
/-- Minimum `{+, ×}` counting-circuit size `C_{0/1}(f)` matching `P` on `{0, 1}^N`. -/
noncomputable def countingComplexity {N : Nat} (P : MonoFormalPoly N) : Nat :=
  Nat.find (p := fun s => ∃ C : MonotoneAlgCirc N, C.WellFormed ∧ CountsPoly C P ∧ C.size = s)
    (let ⟨C, hWF, h⟩ := monoFormalPoly_exists_counting_circ P; ⟨C.size, C, hWF, h, rfl⟩)

open Classical in
/-- Minimum `{+, ×}` deciding-circuit size `D(f)` matching the `{0, 1}` roots of `P`. -/
noncomputable def decidingComplexity {N : Nat} (P : MonoFormalPoly N) : Nat :=
  Nat.find (p := fun s => ∃ C : MonotoneAlgCirc N, C.WellFormed ∧ DecidesPoly C P ∧ C.size = s)
    (let ⟨C, hWF, h⟩ := monoFormalPoly_exists_deciding_circ P; ⟨C.size, C, hWF, h, rfl⟩)

/-- Upper-bound helper for `computingComplexity`: any computing circuit gives an upper bound on `C(P)`. -/
theorem computingComplexity_le_of_exists {N : Nat} {P : MonoFormalPoly N}
    {C : MonotoneAlgCirc N} (hWF : C.WellFormed) (hC : ComputesPoly C P) :
    computingComplexity P ≤ C.size := by
  classical
  exact Nat.find_le ⟨C, hWF, hC, rfl⟩

/-- Lower-bound helper for `computingComplexity`: proving `lb ≤ C.size` for all computing circuits gives `lb ≤ C(P)`. -/
theorem le_computingComplexity_of_forall {N : Nat} {P : MonoFormalPoly N} {lb : Nat}
    (hlb : ∀ C : MonotoneAlgCirc N, C.WellFormed → ComputesPoly C P → lb ≤ C.size) :
    lb ≤ computingComplexity P := by
  classical
  obtain ⟨C, hWF, hC, hsz⟩ := Nat.find_spec
    (let ⟨C, hWF, h⟩ := monoFormalPoly_exists_circ P; ⟨C.size, C, hWF, h, rfl⟩ :
      ∃ s, ∃ C : MonotoneAlgCirc N, C.WellFormed ∧ ComputesPoly C P ∧ C.size = s)
  unfold computingComplexity
  rw [← hsz]; exact hlb C hWF hC

/-- Existence of an optimal counting circuit achieving `countingComplexity P`. -/
theorem exists_optimal_counting_circ {N : Nat} (P : MonoFormalPoly N) :
    ∃ C : MonotoneAlgCirc N, C.WellFormed ∧ CountsPoly C P ∧ C.size = countingComplexity P := by
  classical
  exact Nat.find_spec
    (let ⟨C, hWF, h⟩ := monoFormalPoly_exists_counting_circ P; ⟨C.size, C, hWF, h, rfl⟩ :
      ∃ s, ∃ C : MonotoneAlgCirc N, C.WellFormed ∧ CountsPoly C P ∧ C.size = s)

/-- Upper-bound helper for `countingComplexity`: any counting circuit gives an upper bound on `C_{0/1}(P)`. -/
theorem countingComplexity_le_of_exists {N : Nat} {P : MonoFormalPoly N}
    {C : MonotoneAlgCirc N} (hWF : C.WellFormed) (hC : CountsPoly C P) :
    countingComplexity P ≤ C.size := by
  classical
  exact Nat.find_le ⟨C, hWF, hC, rfl⟩

/-- Lower-bound helper for `countingComplexity`: proving `lb ≤ C.size` for all counting circuits
gives `lb ≤ C_{0/1}(P)`. -/
theorem le_countingComplexity_of_forall {N : Nat} {P : MonoFormalPoly N} {lb : Nat}
    (hlb : ∀ C : MonotoneAlgCirc N, C.WellFormed → CountsPoly C P → lb ≤ C.size) :
    lb ≤ countingComplexity P := by
  obtain ⟨C, hWF, hC, hsz⟩ := exists_optimal_counting_circ P
  rw [← hsz]; exact hlb C hWF hC

/-- Upper-bound helper for `decidingComplexity`: any deciding circuit gives an upper bound on `D(P)`. -/
theorem decidingComplexity_le_of_exists {N : Nat} {P : MonoFormalPoly N}
    {C : MonotoneAlgCirc N} (hWF : C.WellFormed) (hC : DecidesPoly C P) :
    decidingComplexity P ≤ C.size := by
  classical
  exact Nat.find_le ⟨C, hWF, hC, rfl⟩

/-- Lower-bound helper for `decidingComplexity`: proving `lb ≤ C.size` for all deciding circuits gives `lb ≤ D(P)`. -/
theorem le_decidingComplexity_of_forall {N : Nat} {P : MonoFormalPoly N} {lb : Nat}
    (hlb : ∀ C : MonotoneAlgCirc N, C.WellFormed → DecidesPoly C P → lb ≤ C.size) :
    lb ≤ decidingComplexity P := by
  classical
  obtain ⟨C, hWF, hC, hsz⟩ := Nat.find_spec
    (let ⟨C, hWF, h⟩ := monoFormalPoly_exists_deciding_circ P; ⟨C.size, C, hWF, h, rfl⟩ :
      ∃ s, ∃ C : MonotoneAlgCirc N, C.WellFormed ∧ DecidesPoly C P ∧ C.size = s)
  unfold decidingComplexity
  rw [← hsz]; exact hlb C hWF hC

/-- Hierarchy `D(P) ≤ C_{0/1}(P)`. -/
theorem decidingComplexity_le_countingComplexity {N : Nat} (P : MonoFormalPoly N) :
    decidingComplexity P ≤ countingComplexity P := by
  obtain ⟨C, hWF, hC, hsz⟩ := exists_optimal_counting_circ P
  rw [← hsz]
  exact decidingComplexity_le_of_exists hWF hC.toDecidesPoly

/-- Hierarchy `C_{0/1}(P) ≤ C(P)`. -/
theorem countingComplexity_le_computingComplexity {N : Nat} (P : MonoFormalPoly N) :
    countingComplexity P ≤ computingComplexity P := by
  classical
  obtain ⟨C, hWF, hC, hsz⟩ := Nat.find_spec
    (let ⟨C, hWF, h⟩ := monoFormalPoly_exists_circ P; ⟨C.size, C, hWF, h, rfl⟩ :
      ∃ s, ∃ C : MonotoneAlgCirc N, C.WellFormed ∧ ComputesPoly C P ∧ C.size = s)
  unfold computingComplexity
  rw [← hsz]
  exact countingComplexity_le_of_exists hWF hC.toCountsPoly

/-- Wire in a tropical `{min, +}` polynomial circuit over `N` variables, anchored to `TropInt`. -/
inductive TropPolyWire (N : Nat) where
  | const (c : Nat)
  | top
  | var (i : Fin N)
  | gate (idx : Nat)
  deriving DecidableEq, Repr

/-- Gate in a tropical `{min, +}` polynomial circuit: `add` computes `min`, `mul` computes `+`. -/
inductive TropPolyGate (N : Nat) where
  | add (l r : TropPolyWire N)
  | mul (l r : TropPolyWire N)
  deriving DecidableEq, Repr

/-- Tropical `{min, +}` straight-line DAG circuit over `N` variables. -/
structure TropPolyCirc (N : Nat) where
  -- Topologically ordered list of `{min, +}` gates.
  gates : List (TropPolyGate N)
  -- Designated output wire.
  output : TropPolyWire N
  deriving DecidableEq, Repr

/-- Number of gates in a `TropPolyCirc N`. -/
def TropPolyCirc.size {N : Nat} (C : TropPolyCirc N) : Nat :=
  C.gates.length

/-- Wire index check `< bound` for `TropPolyWire N`. -/
def TropPolyWire.valid {N : Nat} (bound : Nat) : TropPolyWire N → Bool
  | .const _ => true
  | .top => true
  | .var _ => true
  | .gate idx => decide (idx < bound)

/-- Gate index check `< bound` for `TropPolyGate N`. -/
def TropPolyGate.valid {N : Nat} (bound : Nat) : TropPolyGate N → Bool
  | .add l r => l.valid bound && r.valid bound
  | .mul l r => l.valid bound && r.valid bound

/-- Topological acyclicity invariant for `TropPolyCirc N`. -/
def TropPolyCirc.WellFormed {N : Nat} (C : TropPolyCirc N) : Prop :=
  C.output.valid C.gates.length = true ∧
    ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i].valid i = true

/-- Evaluate a `TropPolyWire N` in `TropInt` (`PNP.TropicalSemiring.TropInt`). -/
def TropPolyWire.eval {N : Nat} (x : Fin N → TropInt) (vals : List TropInt) :
    TropPolyWire N → TropInt
  | .const c => .finite (c : ℤ)
  | .top => .top
  | .var i => x i
  | .gate idx => vals.getD idx .top

/-- Evaluate a `TropPolyGate N` in `TropInt` (`add` = `tropAdd` = `min`, `mul` = `tropMul` = `+`). -/
def TropPolyGate.eval {N : Nat} (x : Fin N → TropInt) (vals : List TropInt) :
    TropPolyGate N → TropInt
  | .add l r => tropAdd (l.eval x vals) (r.eval x vals)
  | .mul l r => tropMul (l.eval x vals) (r.eval x vals)

/-- Sequentially evaluate a list of `TropPolyGate N` gates in `TropInt`. -/
def evalTropPolyGates {N : Nat} (x : Fin N → TropInt) (gs : List (TropPolyGate N))
    (acc : List TropInt) : List TropInt :=
  gs.foldl (fun vals g => vals ++ [g.eval x vals]) acc

/-- Evaluate a `TropPolyCirc N` on `a : Fin N → Nat` embedded into `TropInt.finite`. -/
def TropPolyCirc.eval {N : Nat} (C : TropPolyCirc N) (a : Fin N → Nat) : TropInt :=
  let x : Fin N → TropInt := fun i => .finite (a i : ℤ)
  C.output.eval x (evalTropPolyGates x C.gates [])

/-- Tropicalization `f̂(a) = min_{m ∈ P.supp} ∑_i m.exp i · a_i` of a `MonoFormalPoly N` in `TropInt`. -/
noncomputable def tropEvalPoly {N : Nat} (P : MonoFormalPoly N) (a : Fin N → Nat) : TropInt :=
  P.supp.toList.foldl
    (fun acc m => tropAdd acc (.finite ((∑ i : Fin N, m.exp i * a i : Nat) : ℤ)))
    .top

/-- Specification that `C : TropPolyCirc N` computes the tropicalization `f̂(a)` for all `a ∈ ℕ^N`. -/
def TropPolyCirc.ComputesTrop {N : Nat} (C : TropPolyCirc N) (P : MonoFormalPoly N) : Prop :=
  ∀ a : Fin N → Nat, C.eval a = tropEvalPoly P a

private theorem foldl_tropAdd_mem {α : Type*} (f : α → TropInt) :
    ∀ (xs : List α) (init : TropInt),
      (∀ x ∈ xs, tropLe init (f x) → False) → True
  | _, _, _ => trivial

private theorem foldl_tropAdd_eq_fold {α : Type*} (f : α → TropInt) :
    ∀ (xs : List α) (init : TropInt),
      xs.foldl (fun acc x => tropAdd acc (f x)) init =
        tropAdd init (xs.foldl (fun acc x => tropAdd acc (f x)) .top)
  | [], init => by simp
  | x :: xs, init => by
      simp only [List.foldl_cons, PNP.TropicalSemiring.top_tropAdd]
      rw [foldl_tropAdd_eq_fold f xs (tropAdd init (f x)),
        foldl_tropAdd_eq_fold f xs (f x), PNP.TropicalSemiring.tropAdd_assoc]

/-- For every `m ∈ P.supp`, `tropEvalPoly P a ≤ finite (∑ i, m.exp i * a i)`. -/
theorem tropEvalPoly_le_mem {N : Nat} {P : MonoFormalPoly N} {m : Monomial N}
    (hm : m ∈ P.supp) (a : Fin N → Nat) :
    tropLe (tropEvalPoly P a) (.finite ((∑ i : Fin N, m.exp i * a i : Nat) : ℤ)) := by
  unfold tropEvalPoly
  have hfold : ∀ (xs : List (Monomial N)), m ∈ xs →
      tropLe (xs.foldl (fun acc k =>
        tropAdd acc (.finite ((∑ i : Fin N, k.exp i * a i : Nat) : ℤ))) .top)
        (.finite ((∑ i : Fin N, m.exp i * a i : Nat) : ℤ)) := by
    intro xs hmem
    induction xs with
    | nil => cases hmem
    | cons x xs ih =>
        simp only [List.foldl_cons, PNP.TropicalSemiring.top_tropAdd]
        rw [foldl_tropAdd_eq_fold]
        rcases List.mem_cons.mp hmem with rfl | hxs
        · exact PNP.TropicalSemiring.tropAdd_le_left _ _
        · exact PNP.TropicalSemiring.tropLe_trans
            (PNP.TropicalSemiring.tropAdd_le_right _ _) (ih hxs)
  exact hfold P.supp.toList (Finset.mem_toList.mpr hm)

/-- Lower-bound characterization for `tropEvalPoly`: `c ≤ tropEvalPoly P a ↔ ∀ m ∈ P.supp, c ≤ ⟨m, a⟩`. -/
theorem le_tropEvalPoly_iff {N : Nat} (P : MonoFormalPoly N) (a : Fin N → Nat) (c : TropInt) :
    tropLe c (tropEvalPoly P a) ↔
      ∀ m ∈ P.supp, tropLe c (.finite ((∑ i : Fin N, m.exp i * a i : Nat) : ℤ)) := by
  constructor
  · intro hc m hm
    exact PNP.TropicalSemiring.tropLe_trans hc (tropEvalPoly_le_mem hm a)
  · intro hall
    unfold tropEvalPoly
    have hsub : ∀ xs : List (Monomial N), (∀ m ∈ xs, m ∈ P.supp) →
        ∀ init : TropInt, tropLe c init →
          tropLe c (xs.foldl (fun acc m =>
            tropAdd acc (.finite ((∑ i : Fin N, m.exp i * a i : Nat) : ℤ))) init) := by
      intro xs
      induction xs with
      | nil => intro _ init hinit; exact hinit
      | cons x xs ih =>
          intro hmem init hinit
          simp only [List.foldl_cons]
          apply ih (fun y hy => hmem y (List.mem_cons_of_mem x hy))
          exact (PNP.TropicalSemiring.tropLe_tropAdd_iff _ _ _).mpr
            ⟨hinit, hall x (hmem x List.mem_cons_self)⟩
    exact hsub P.supp.toList (fun m hm => Finset.mem_toList.mp hm) .top
      (by simp)

/-- Witness attainability: if `P.supp.Nonempty`, `tropEvalPoly P a` is attained by some `m ∈ P.supp`. -/
theorem tropEvalPoly_exists_min {N : Nat} {P : MonoFormalPoly N} (hne : P.supp.Nonempty)
    (a : Fin N → Nat) :
    ∃ m ∈ P.supp, tropEvalPoly P a = .finite ((∑ i : Fin N, m.exp i * a i : Nat) : ℤ) := by
  unfold tropEvalPoly
  let f : Monomial N → TropInt := fun k => .finite ((∑ i : Fin N, k.exp i * a i : Nat) : ℤ)
  have hmem : ∀ xs : List (Monomial N),
      xs ≠ [] →
      ∃ m ∈ xs, xs.foldl (fun acc k => tropAdd acc (f k)) .top = f m := by
    intro xs hne_xs
    induction xs with
    | nil => exact absurd rfl hne_xs
    | cons x xs ih =>
        cases xs with
        | nil =>
            exact ⟨x, List.mem_cons_self, by simp⟩
        | cons y ys =>
            obtain ⟨m, hm, heq⟩ := ih (List.cons_ne_nil y ys)
            have hfold_l :
                (x :: y :: ys).foldl (fun acc k => tropAdd acc (f k)) .top =
                  tropAdd (f x) ((y :: ys).foldl (fun acc k => tropAdd acc (f k)) .top) := by
              rw [List.foldl_cons, PNP.TropicalSemiring.top_tropAdd, foldl_tropAdd_eq_fold f]
            rw [hfold_l, heq]
            have hle := PNP.TropicalSemiring.tropLe_total (f x) (f m)
            rcases hle with h | h
            · refine ⟨x, List.mem_cons_self, ?_⟩
              exact PNP.TropicalSemiring.tropLe_antisymm
                (PNP.TropicalSemiring.tropAdd_le_left _ _)
                ((PNP.TropicalSemiring.tropLe_tropAdd_iff _ _ _).mpr
                  ⟨PNP.TropicalSemiring.tropLe_refl _, h⟩)
            · refine ⟨m, List.mem_cons_of_mem x hm, ?_⟩
              exact PNP.TropicalSemiring.tropLe_antisymm
                (PNP.TropicalSemiring.tropAdd_le_right _ _)
                ((PNP.TropicalSemiring.tropLe_tropAdd_iff _ _ _).mpr
                  ⟨h, PNP.TropicalSemiring.tropLe_refl _⟩)
  have hne_list : P.supp.toList ≠ [] := by
    obtain ⟨m, hm⟩ := hne
    exact List.ne_nil_of_mem (Finset.mem_toList.mpr hm)
  exact let ⟨m, hm, heq⟩ := hmem P.supp.toList hne_list; ⟨m, Finset.mem_toList.mp hm, heq⟩

private def tropAppendGate {N : Nat} (gs : List (TropPolyGate N)) (g : TropPolyGate N) :
    List (TropPolyGate N) × TropPolyWire N :=
  (gs ++ [g], .gate gs.length)

private def tropPowerWire {N : Nat} (i : Fin N) :
    Nat → List (TropPolyGate N) → List (TropPolyGate N) × TropPolyWire N
  | 0, gs => (gs, .const 0)
  | 1, gs => (gs, .var i)
  | k + 2, gs =>
      let (gs₁, w₁) := tropPowerWire i (k + 1) gs
      tropAppendGate gs₁ (.mul w₁ (.var i))

private def tropMonomialWire {N : Nat} (m : Monomial N) :
    List (Fin N) → List (TropPolyGate N) → List (TropPolyGate N) × TropPolyWire N
  | [], gs => (gs, .const 0)
  | i :: is, gs =>
      let (gs₁, w₁) := tropPowerWire i (m.exp i) gs
      let (gs₂, w₂) := tropMonomialWire m is gs₁
      tropAppendGate gs₂ (.mul w₁ w₂)

private def tropSumTermsWire {N : Nat} :
    List (Monomial N) → List (TropPolyGate N) → List (TropPolyGate N) × TropPolyWire N
  | [], gs => (gs, .top)
  | m :: ms, gs =>
      let (gs₁, wm) := tropMonomialWire m (List.finRange N) gs
      let (gs₂, wrest) := tropSumTermsWire ms gs₁
      tropAppendGate gs₂ (.add wm wrest)

private theorem tropWire_valid_of_le {N b₁ b₂ : Nat} (hb : b₁ ≤ b₂) {w : TropPolyWire N}
    (hw : w.valid b₁ = true) : w.valid b₂ = true := by
  cases w with
  | const _ | top | var _ => rfl
  | gate idx =>
      simp only [TropPolyWire.valid, decide_eq_true_eq] at hw ⊢
      omega

private theorem evalTropPolyGates_len {N : Nat} :
    ∀ (x : Fin N → TropInt) (gs : List (TropPolyGate N)) (acc : List TropInt),
      (evalTropPolyGates x gs acc).length = acc.length + gs.length
  | _, [], acc => by simp [evalTropPolyGates]
  | x, g :: gs, acc => by
      change (evalTropPolyGates x gs (acc ++ [g.eval x acc])).length = acc.length + (gs.length + 1)
      rw [evalTropPolyGates_len x gs (acc ++ [g.eval x acc])]
      simp; omega

private theorem evalTropPolyGates_pref_getD {N : Nat} :
    ∀ (x : Fin N → TropInt) (gs : List (TropPolyGate N)) (acc : List TropInt) (idx : Nat),
      idx < acc.length → (evalTropPolyGates x gs acc).getD idx .top = acc.getD idx .top
  | _, [], _, _, _ => rfl
  | x, g :: gs, acc, idx, hidx => by
      have hidx' : idx < (acc ++ [g.eval x acc]).length := by simp; omega
      change (evalTropPolyGates x gs (acc ++ [g.eval x acc])).getD idx .top = acc.getD idx .top
      rw [evalTropPolyGates_pref_getD x gs (acc ++ [g.eval x acc]) idx hidx',
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hidx]

private theorem tropWire_eval_ext {N : Nat}
    (x : Fin N → TropInt) (gs ext : List (TropPolyGate N))
    {w : TropPolyWire N} (hw : w.valid gs.length = true) :
    w.eval x (evalTropPolyGates x (gs ++ ext) []) =
      w.eval x (evalTropPolyGates x gs []) := by
  cases w with
  | const _ | top | var _ => rfl
  | gate idx =>
      have hlt : idx < gs.length := of_decide_eq_true hw
      have hlen : (evalTropPolyGates x gs []).length = gs.length := by
        rw [evalTropPolyGates_len]; simp
      unfold evalTropPolyGates
      rw [List.foldl_append]
      exact evalTropPolyGates_pref_getD x ext (evalTropPolyGates x gs []) idx (by omega)

private theorem tropAppendGate_spec {N : Nat}
    (gs : List (TropPolyGate N)) (g : TropPolyGate N)
    (hWF : ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true)
    (hg : g.valid gs.length = true) :
    (∀ (i : Nat) (hi : i < (tropAppendGate gs g).1.length), (tropAppendGate gs g).1[i].valid i = true) ∧
      (tropAppendGate gs g).2.valid (tropAppendGate gs g).1.length = true ∧
      gs.length ≤ (tropAppendGate gs g).1.length ∧
      ∀ (x : Fin N → TropInt),
        (tropAppendGate gs g).2.eval x (evalTropPolyGates x (tropAppendGate gs g).1 []) =
          g.eval x (evalTropPolyGates x gs []) := by
  dsimp only [tropAppendGate]
  refine ⟨fun i hi => ?_, by simp [TropPolyWire.valid], by simp, fun x => ?_⟩
  · simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < gs.length
    · rw [List.getElem_append_left hlt]; exact hWF i hlt
    · have : i = gs.length := by omega
      subst this; simpa using hg
  · have hfold : evalTropPolyGates x (gs ++ [g]) [] =
        evalTropPolyGates x gs [] ++ [g.eval x (evalTropPolyGates x gs [])] := by
      unfold evalTropPolyGates; rw [List.foldl_append]; rfl
    rw [hfold]
    have hlen : (evalTropPolyGates x gs []).length = gs.length := by
      rw [evalTropPolyGates_len]; simp
    simp only [TropPolyWire.eval, List.getD_eq_getElem?_getD, ← hlen]
    rw [List.getElem?_append_right (le_refl _)]
    simp

private theorem tropPowerWire_spec {N : Nat} (i : Fin N) :
    ∀ (k : Nat) (gs : List (TropPolyGate N)),
      (∀ (j : Nat) (hj : j < gs.length), gs[j].valid j = true) →
      (∀ (j : Nat) (hj : j < (tropPowerWire i k gs).1.length), (tropPowerWire i k gs).1[j].valid j = true) ∧
      (tropPowerWire i k gs).2.valid (tropPowerWire i k gs).1.length = true ∧
      gs.length ≤ (tropPowerWire i k gs).1.length ∧
      (∃ ext, (tropPowerWire i k gs).1 = gs ++ ext) ∧
      ∀ (a : Fin N → Nat),
        (tropPowerWire i k gs).2.eval (fun j => .finite (a j : ℤ))
          (evalTropPolyGates (fun j => .finite (a j : ℤ)) (tropPowerWire i k gs).1 []) =
          .finite ((k * a i : Nat) : ℤ)
  | 0, gs, hWF => ⟨hWF, rfl, le_refl _, ⟨[], by simp [tropPowerWire]⟩,
      fun a => by simp [tropPowerWire, TropPolyWire.eval]⟩
  | 1, gs, hWF => ⟨hWF, rfl, le_refl _, ⟨[], by simp [tropPowerWire]⟩,
      fun a => by simp [tropPowerWire, TropPolyWire.eval]⟩
  | k + 2, gs, hWF => by
      obtain ⟨hWF₁, hv₁, hlen₁, ⟨ext₁, hext₁⟩, hev₁⟩ := tropPowerWire_spec i (k + 1) gs hWF
      let s₁ := tropPowerWire i (k + 1) gs
      have hg : (TropPolyGate.mul s₁.2 (.var i)).valid s₁.1.length = true :=
        (Bool.and_eq_true _ _).mpr ⟨hv₁, rfl⟩
      obtain ⟨hWF₂, hv₂, hlen₂, hev₂⟩ := tropAppendGate_spec s₁.1 (.mul s₁.2 (.var i)) hWF₁ hg
      refine ⟨hWF₂, hv₂, le_trans hlen₁ hlen₂, ⟨ext₁ ++ [.mul s₁.2 (.var i)], by
        dsimp only [tropPowerWire, tropAppendGate, s₁]
        rw [hext₁, List.append_assoc]⟩, fun a => ?_⟩
      change (tropAppendGate s₁.1 (.mul s₁.2 (.var i))).2.eval (fun j => .finite (a j : ℤ))
          (evalTropPolyGates (fun j => .finite (a j : ℤ))
            (tropAppendGate s₁.1 (.mul s₁.2 (.var i))).1 []) =
        .finite (((k + 2) * a i : Nat) : ℤ)
      rw [hev₂]
      dsimp only [TropPolyGate.eval]
      rw [hev₁ a]
      simp only [TropPolyWire.eval, tropMul]
      congr 1; push_cast; ring

private theorem tropMonomialWire_spec {N : Nat} (m : Monomial N) :
    ∀ (is : List (Fin N)) (gs : List (TropPolyGate N)),
      (∀ (j : Nat) (hj : j < gs.length), gs[j].valid j = true) →
      (∀ (j : Nat) (hj : j < (tropMonomialWire m is gs).1.length),
        (tropMonomialWire m is gs).1[j].valid j = true) ∧
      (tropMonomialWire m is gs).2.valid (tropMonomialWire m is gs).1.length = true ∧
      gs.length ≤ (tropMonomialWire m is gs).1.length ∧
      (∃ ext, (tropMonomialWire m is gs).1 = gs ++ ext) ∧
      ∀ (a : Fin N → Nat),
        (tropMonomialWire m is gs).2.eval (fun j => .finite (a j : ℤ))
          (evalTropPolyGates (fun j => .finite (a j : ℤ)) (tropMonomialWire m is gs).1 []) =
          .finite (((is.map fun i => m.exp i * a i).sum : Nat) : ℤ)
  | [], gs, hWF => ⟨hWF, rfl, le_refl _, ⟨[], by simp [tropMonomialWire]⟩,
      fun a => by simp [tropMonomialWire, TropPolyWire.eval]⟩
  | i :: is, gs, hWF => by
      obtain ⟨hWF₁, hv₁, hlen₁, ⟨ext₁, hext₁⟩, hev₁⟩ := tropPowerWire_spec i (m.exp i) gs hWF
      obtain ⟨hWF₂, hv₂, hlen₂, ⟨ext₂, hext₂⟩, hev₂⟩ :=
        tropMonomialWire_spec m is (tropPowerWire i (m.exp i) gs).1 hWF₁
      let s₁ := tropPowerWire i (m.exp i) gs
      let s₂ := tropMonomialWire m is s₁.1
      have hv₁' : s₁.2.valid s₂.1.length = true := tropWire_valid_of_le hlen₂ hv₁
      have hg : (TropPolyGate.mul s₁.2 s₂.2).valid s₂.1.length = true :=
        (Bool.and_eq_true _ _).mpr ⟨hv₁', hv₂⟩
      obtain ⟨hWF₃, hv₃, hlen₃, hev₃⟩ := tropAppendGate_spec s₂.1 (.mul s₁.2 s₂.2) hWF₂ hg
      refine ⟨hWF₃, hv₃, le_trans hlen₁ (le_trans hlen₂ hlen₃),
        ⟨ext₁ ++ ext₂ ++ [.mul s₁.2 s₂.2], by
          dsimp only [tropMonomialWire, tropAppendGate, s₂, s₁]
          rw [hext₂, hext₁]
          simp only [List.append_assoc]⟩,
        fun a => ?_⟩
      change (tropAppendGate s₂.1 (.mul s₁.2 s₂.2)).2.eval (fun j => .finite (a j : ℤ))
          (evalTropPolyGates (fun j => .finite (a j : ℤ))
            (tropAppendGate s₂.1 (.mul s₁.2 s₂.2)).1 []) =
        .finite ((((i :: is).map fun i' => m.exp i' * a i').sum : Nat) : ℤ)
      rw [hev₃]
      dsimp only [TropPolyGate.eval]
      have hs₁_ext : s₁.2.eval (fun j => .finite (a j : ℤ))
          (evalTropPolyGates (fun j => .finite (a j : ℤ)) s₂.1 []) =
          .finite ((m.exp i * a i : Nat) : ℤ) := by
        rw [hext₂, tropWire_eval_ext _ s₁.1 ext₂ hv₁]; exact hev₁ a
      rw [hs₁_ext, hev₂ a]
      simp [tropMul, Nat.cast_add]

private theorem tropSumTermsWire_spec {N : Nat} :
    ∀ (ms : List (Monomial N)) (gs : List (TropPolyGate N)),
      (∀ (j : Nat) (hj : j < gs.length), gs[j].valid j = true) →
      (∀ (j : Nat) (hj : j < (tropSumTermsWire ms gs).1.length),
        (tropSumTermsWire ms gs).1[j].valid j = true) ∧
      (tropSumTermsWire ms gs).2.valid (tropSumTermsWire ms gs).1.length = true ∧
      gs.length ≤ (tropSumTermsWire ms gs).1.length ∧
      (∃ ext, (tropSumTermsWire ms gs).1 = gs ++ ext) ∧
      ∀ (a : Fin N → Nat),
        (tropSumTermsWire ms gs).2.eval (fun j => .finite (a j : ℤ))
          (evalTropPolyGates (fun j => .finite (a j : ℤ)) (tropSumTermsWire ms gs).1 []) =
          ms.foldl (fun acc m =>
            tropAdd acc (.finite ((∑ i : Fin N, m.exp i * a i : Nat) : ℤ))) .top
  | [], gs, hWF => ⟨hWF, rfl, le_refl _, ⟨[], by simp [tropSumTermsWire]⟩,
      fun _ => rfl⟩
  | m :: ms, gs, hWF => by
      obtain ⟨hWF₁, hv₁, hlen₁, ⟨ext₁, hext₁⟩, hev₁⟩ :=
        tropMonomialWire_spec m (List.finRange N) gs hWF
      let s₁ := tropMonomialWire m (List.finRange N) gs
      obtain ⟨hWF₂, hv₂, hlen₂, ⟨ext₂, hext₂⟩, hev₂⟩ := tropSumTermsWire_spec ms s₁.1 hWF₁
      let s₂ := tropSumTermsWire ms s₁.1
      have hv₁' : s₁.2.valid s₂.1.length = true := tropWire_valid_of_le hlen₂ hv₁
      have hg : (TropPolyGate.add s₁.2 s₂.2).valid s₂.1.length = true :=
        (Bool.and_eq_true _ _).mpr ⟨hv₁', hv₂⟩
      obtain ⟨hWF₃, hv₃, hlen₃, hev₃⟩ := tropAppendGate_spec s₂.1 (.add s₁.2 s₂.2) hWF₂ hg
      refine ⟨hWF₃, hv₃, le_trans hlen₁ (le_trans hlen₂ hlen₃),
        ⟨ext₁ ++ ext₂ ++ [.add s₁.2 s₂.2], by
          dsimp only [tropSumTermsWire, tropAppendGate, s₂, s₁]
          rw [hext₂, hext₁]
          simp only [List.append_assoc]⟩,
        fun a => ?_⟩
      change (tropAppendGate s₂.1 (.add s₁.2 s₂.2)).2.eval (fun j => .finite (a j : ℤ))
          (evalTropPolyGates (fun j => .finite (a j : ℤ))
            (tropAppendGate s₂.1 (.add s₁.2 s₂.2)).1 []) = _
      rw [hev₃]
      dsimp only [TropPolyGate.eval]
      have hs₁_ext : s₁.2.eval (fun j => .finite (a j : ℤ))
          (evalTropPolyGates (fun j => .finite (a j : ℤ)) s₂.1 []) =
          .finite ((∑ i : Fin N, m.exp i * a i : Nat) : ℤ) := by
        rw [hext₂, tropWire_eval_ext _ s₁.1 ext₂ hv₁]
        simpa [Fin.sum_univ_def] using hev₁ a
      rw [hs₁_ext, hev₂ a]
      conv_rhs =>
        rw [List.foldl_cons, PNP.TropicalSemiring.top_tropAdd, foldl_tropAdd_eq_fold]

/-- Every `P : MonoFormalPoly N` is computed tropically by some well-formed `TropPolyCirc N`. -/
theorem monoFormalPoly_exists_tropCirc {N : Nat} (P : MonoFormalPoly N) :
    ∃ C : TropPolyCirc N, C.WellFormed ∧ C.ComputesTrop P := by
  classical
  let res := tropSumTermsWire P.supp.toList []
  have hspec := tropSumTermsWire_spec P.supp.toList [] (fun _ h => absurd h (Nat.not_lt_zero _))
  refine ⟨⟨res.1, res.2⟩, ⟨hspec.2.1, hspec.1⟩, fun a => ?_⟩
  exact hspec.2.2.2.2 a

open Classical in
/-- Minimum tropical `{min, +}` circuit complexity `T(f)` of a formal polynomial `P`. -/
noncomputable def tropicalComplexity {N : Nat} (P : MonoFormalPoly N) : Nat :=
  Nat.find (p := fun s => ∃ C : TropPolyCirc N, C.WellFormed ∧ C.ComputesTrop P ∧ C.size = s)
    (let ⟨C, hWF, h⟩ := monoFormalPoly_exists_tropCirc P; ⟨C.size, C, hWF, h, rfl⟩)

/-- Upper-bound helper for `tropicalComplexity`. -/
theorem tropicalComplexity_le_of_exists {N : Nat} {P : MonoFormalPoly N}
    {C : TropPolyCirc N} (hWF : C.WellFormed) (hC : C.ComputesTrop P) :
    tropicalComplexity P ≤ C.size := by
  classical
  exact Nat.find_le ⟨C, hWF, hC, rfl⟩

/-- Lower-bound helper for `tropicalComplexity`. -/
theorem le_tropicalComplexity_of_forall {N : Nat} {P : MonoFormalPoly N} {lb : Nat}
    (hlb : ∀ C : TropPolyCirc N, C.WellFormed → C.ComputesTrop P → lb ≤ C.size) :
    lb ≤ tropicalComplexity P := by
  classical
  obtain ⟨C, hWF, hC, hsz⟩ := Nat.find_spec
    (let ⟨C, hWF, h⟩ := monoFormalPoly_exists_tropCirc P; ⟨C.size, C, hWF, h, rfl⟩ :
      ∃ s, ∃ C : TropPolyCirc N, C.WellFormed ∧ C.ComputesTrop P ∧ C.size = s)
  unfold tropicalComplexity
  rw [← hsz]; exact hlb C hWF hC

/-! ## Section 2: `Claim 10` (Product-Grid Identity) & `Lemma 5` (`sup(F) = sup(f)`, `min(F) = min(f)`) -/

/-- Formal multivariate polynomial over `ℤ` with explicit support `supp`. -/
structure IntFormalPoly (N : Nat) where
  -- Finite set of monomials with nonzero coefficient.
  supp : Finset (Monomial N)
  -- Integer coefficient of each monomial.
  coeff : Monomial N → ℤ

/-- Zero-cancellation invariant for `IntFormalPoly`: `m ∈ supp ↔ coeff m ≠ 0`. -/
def IntFormalPoly.Valid {N : Nat} (P : IntFormalPoly N) : Prop :=
  ∀ m : Monomial N, m ∈ P.supp ↔ P.coeff m ≠ 0

/-- Evaluate an `IntFormalPoly` at `x : Fin N → ℤ`. -/
def IntFormalPoly.eval {N : Nat} (P : IntFormalPoly N) (x : Fin N → ℤ) : ℤ :=
  ∑ m ∈ P.supp, P.coeff m * m.eval x

/-- Embed a `MonoFormalPoly N` into `IntFormalPoly N`. -/
def toIntFormalPoly {N : Nat} (P : MonoFormalPoly N) : IntFormalPoly N where
  supp := P.supp
  coeff m := (P.coeff m : ℤ)

/-- `toIntFormalPoly P` is valid iff `P` is valid, and agrees with `P.eval` on `ℤ^N`. -/
theorem toIntFormalPoly_spec {N : Nat} {P : MonoFormalPoly N} (hP : P.Valid) :
    (toIntFormalPoly P).Valid ∧
      ∀ x : Fin N → ℤ, (toIntFormalPoly P).eval x = P.eval x := by
  refine ⟨fun m => ?_, fun x => rfl⟩
  simp only [toIntFormalPoly, hP m]
  exact ⟨fun hm => Int.natCast_ne_zero.mpr (Nat.ne_of_gt hm),
    fun hz => Nat.pos_of_ne_zero (fun h0 => hz (by simp [h0]))⟩

private theorem poly_eval_zero_of_roots_gt_deg {p : Polynomial ℤ} {d : Nat}
    (hdeg : p.natDegree ≤ d) (S : Finset ℤ) (hS : d + 1 ≤ S.card)
    (hzero : ∀ a ∈ S, p.eval a = 0) : p = 0 := by
  by_contra hne
  have hsub : S ⊆ p.roots.toFinset := by
    intro a ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hzero a ha
  have hle : S.card ≤ p.roots.card :=
    le_trans (Finset.card_le_card hsub) (Multiset.toFinset_card_le p.roots)
  have hroot := Polynomial.card_roots' p
  omega

private theorem sum_monomial_vanishes_on_grid :
    ∀ {N : Nat} (U : Finset (Monomial N)) (D : Monomial N → ℤ)
      (degBound : Fin N → Nat) (S : Fin N → Finset ℤ),
      (∀ m ∈ U, ∀ i : Fin N, m.exp i ≤ degBound i) →
      (∀ i : Fin N, degBound i + 1 ≤ (S i).card) →
      (∀ x : Fin N → ℤ, (∀ i : Fin N, x i ∈ S i) → (∑ m ∈ U, D m * m.eval x) = 0) →
      ∀ m ∈ U, D m = 0
  | 0, U, D, _, _, _, _, heval, m, hm => by
      have hm0 : m = 0 := by ext i; exact Fin.elim0 i
      have hU : U = {0} := by
        ext k; simp only [Finset.mem_singleton]
        exact ⟨fun _ => by ext i; exact Fin.elim0 i, fun h => h ▸ hm0 ▸ hm⟩
      have hv := heval (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      rw [hU, Finset.sum_singleton] at hv
      simpa [Monomial.eval_zero, hm0] using hv
  | N + 1, U, D, degBound, S, hdeg, hS, heval, m, hm => by
      let headExp (k : Monomial (N + 1)) : Nat := k.exp 0
      let tailMon (k : Monomial (N + 1)) : Monomial N := ⟨fun i => k.exp i.succ⟩
      let tailEval (x' : Fin N → ℤ) (a : ℤ) : Fin (N + 1) → ℤ := Fin.cases a x'
      have hsplit_eval : ∀ (k : Monomial (N + 1)) (a : ℤ) (x' : Fin N → ℤ),
          k.eval (tailEval x' a) = (tailMon k).eval x' * a ^ headExp k := by
        intro k a x'
        unfold Monomial.eval
        rw [Fin.prod_univ_succ]
        simp only [tailEval, Fin.cases_zero, Fin.cases_succ, headExp, tailMon]
        rw [mul_comm]
      let slice (e : Nat) : Finset (Monomial N) :=
        (U.filter (fun k => k.exp 0 = e)).image tailMon
      let D' (e : Nat) (t : Monomial N) : ℤ :=
        D ⟨Fin.cases e t.exp⟩
      have hU_mem : ∀ (e : Nat) (t : Monomial N),
          t ∈ slice e → (⟨Fin.cases e t.exp⟩ : Monomial (N + 1)) ∈ U := by
        intro e t ht
        obtain ⟨k, hk, hkt⟩ := Finset.mem_image.mp ht
        obtain ⟨hkU, hk0⟩ := Finset.mem_filter.mp hk
        have hkeq : (⟨Fin.cases e t.exp⟩ : Monomial (N + 1)) = k := by
          ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [hk0]
          · have hexp := congrArg (fun (q : Monomial N) => q.exp j) hkt
            exact hexp.symm
        rwa [hkeq]
      have htail_inj : ∀ e : Nat, Set.InjOn tailMon (U.filter (fun k => k.exp 0 = e)) := by
        intro e k₁ hk₁ k₂ hk₂ heq
        have h1 : k₁.exp 0 = e := (Finset.mem_filter.mp hk₁).2
        have h2 : k₂.exp 0 = e := (Finset.mem_filter.mp hk₂).2
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [h1, h2]
        · exact congrArg (fun (q : Monomial N) => q.exp j) heq
      have hcoeff_zero : ∀ x' : Fin N → ℤ, (∀ j : Fin N, x' j ∈ S j.succ) →
          ∀ e ≤ degBound 0, (∑ t ∈ slice e, D' e t * t.eval x') = 0 := by
        intro x' hx'
        let p : Polynomial ℤ :=
          ∑ e ∈ Finset.range (degBound 0 + 1),
            Polynomial.C (∑ t ∈ slice e, D' e t * t.eval x') * Polynomial.X ^ e
        have hp_deg : p.natDegree ≤ degBound 0 := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_
          have he' : e ≤ degBound 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
          exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) he'
        have hp_zero : ∀ a ∈ S 0, p.eval a = 0 := by
          intro a ha
          have hp_eq : p.eval a = ∑ k ∈ U, D k * k.eval (tailEval x' a) := by
            simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
            have hbi :
                (∑ e ∈ Finset.range (degBound 0 + 1),
                  (∑ t ∈ slice e, D' e t * t.eval x') * a ^ e) =
                ∑ e ∈ Finset.range (degBound 0 + 1),
                  ∑ k ∈ U.filter (fun k => k.exp 0 = e), D k * k.eval (tailEval x' a) := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.sum_mul]
              dsimp only [slice]
              rw [Finset.sum_image (fun k₁ hk₁ k₂ hk₂ h => htail_inj e hk₁ hk₂ h)]
              refine Finset.sum_congr rfl fun k hk => ?_
              have hk0 : k.exp 0 = e := (Finset.mem_filter.mp hk).2
              have hkeq : (⟨Fin.cases e (tailMon k).exp⟩ : Monomial (N + 1)) = k := by
                ext i
                refine Fin.cases ?_ (fun j => ?_) i
                · exact hk0.symm
                · rfl
              rw [hsplit_eval k a x']
              simp only [D', hkeq, headExp, hk0]
              ring
            rw [hbi]
            symm
            exact (Finset.sum_fiberwise_of_maps_to
              (s := U) (t := Finset.range (degBound 0 + 1))
              (g := fun k => k.exp 0)
              (f := fun k => D k * k.eval (tailEval x' a))
              (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (hdeg k hk 0)))).symm
          rw [hp_eq]
          refine heval (tailEval x' a) (Fin.cases ha hx')
        have hp_eq0 := poly_eval_zero_of_roots_gt_deg hp_deg (S 0) (hS 0) hp_zero
        intro e he
        have hc := congrArg (fun q : Polynomial ℤ => q.coeff e) hp_eq0
        simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hc
        rw [Finset.sum_eq_single e] at hc
        · simpa using hc
        · intro e' _ hne
          split_ifs with heq
          · exact absurd heq.symm hne
          · rfl
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le he)))
      have he0 : m.exp 0 ≤ degBound 0 := hdeg m hm 0
      have hm_tail : tailMon m ∈ slice (m.exp 0) :=
        Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩, rfl⟩
      have hih := sum_monomial_vanishes_on_grid (slice (m.exp 0)) (D' (m.exp 0))
        (fun j => degBound j.succ) (fun j => S j.succ)
        (fun t ht j => hdeg _ (hU_mem (m.exp 0) t ht) j.succ)
        (fun j => hS j.succ)
        (fun x' hx' => hcoeff_zero x' hx' (m.exp 0) he0)
        (tailMon m) hm_tail
      have hmeq : (⟨Fin.cases (m.exp 0) (tailMon m).exp⟩ : Monomial (N + 1)) = m := by
        ext i; refine Fin.cases rfl (fun _ => rfl) i
      simpa [D', hmeq] using hih

/-- **Claim 10 (`claim10_intPoly_eq_on_grid`, Folklore):**
Two valid `IntFormalPoly N` polynomials whose individual variable degrees are bounded by `degBound i`
and that agree on every point of `∏ i, S i` with `(S i).card ≥ degBound i + 1` must have identical
coefficients and monomial supports. -/
theorem claim10_intPoly_eq_on_grid {N : Nat} {P Q : IntFormalPoly N}
    (hP : P.Valid) (hQ : Q.Valid)
    (degBound : Fin N → Nat) (S : Fin N → Finset ℤ)
    (hdegP : ∀ m ∈ P.supp, ∀ i : Fin N, m.exp i ≤ degBound i)
    (hdegQ : ∀ m ∈ Q.supp, ∀ i : Fin N, m.exp i ≤ degBound i)
    (hS : ∀ i : Fin N, degBound i + 1 ≤ (S i).card)
    (heval : ∀ x : Fin N → ℤ, (∀ i : Fin N, x i ∈ S i) → P.eval x = Q.eval x) :
    (∀ m : Monomial N, P.coeff m = Q.coeff m) ∧ P.supp = Q.supp := by
  let U := P.supp ∪ Q.supp
  let D : Monomial N → ℤ := fun m => P.coeff m - Q.coeff m
  have hdegU : ∀ m ∈ U, ∀ i : Fin N, m.exp i ≤ degBound i := by
    intro m hm i
    rcases Finset.mem_union.mp hm with h | h
    · exact hdegP m h i
    · exact hdegQ m h i
  have hzero : ∀ x : Fin N → ℤ, (∀ i : Fin N, x i ∈ S i) → (∑ m ∈ U, D m * m.eval x) = 0 := by
    intro x hx
    have hP_sub : P.eval x = ∑ m ∈ U, P.coeff m * m.eval x := by
      refine Finset.sum_subset Finset.subset_union_left fun m _ hmP => ?_
      have h0 : P.coeff m = 0 := by
        by_contra hne; exact hmP ((hP m).mpr hne)
      simp [h0]
    have hQ_sub : Q.eval x = ∑ m ∈ U, Q.coeff m * m.eval x := by
      refine Finset.sum_subset Finset.subset_union_right fun m _ hmQ => ?_
      have h0 : Q.coeff m = 0 := by
        by_contra hne; exact hmQ ((hQ m).mpr hne)
      simp [h0]
    have hdiff := congrArg (· - Q.eval x) (heval x hx)
    rw [sub_self, hP_sub, hQ_sub, ← Finset.sum_sub_distrib] at hdiff
    convert hdiff using 1
    refine Finset.sum_congr rfl fun m _ => by simp only [D]; ring
  have hD : ∀ m ∈ U, D m = 0 :=
    sum_monomial_vanishes_on_grid U D degBound S hdegU hS hzero
  have hcoeff : ∀ m : Monomial N, P.coeff m = Q.coeff m := by
    intro m
    by_cases hmU : m ∈ U
    · have := hD m hmU; dsimp only [D] at this; omega
    · have hmP : m ∉ P.supp := fun h => hmU (Finset.mem_union_left _ h)
      have hmQ : m ∉ Q.supp := fun h => hmU (Finset.mem_union_right _ h)
      have h0P : P.coeff m = 0 := by by_contra hne; exact hmP ((hP m).mpr hne)
      have h0Q : Q.coeff m = 0 := by by_contra hne; exact hmQ ((hQ m).mpr hne)
      rw [h0P, h0Q]
  refine ⟨hcoeff, ?_⟩
  ext m
  rw [hP m, hQ m, hcoeff m]

/-- Specialization of `Claim 10` to `MonoFormalPoly N` over `Nat`. -/
theorem claim10_monoPoly_eq_on_grid {N : Nat} {P Q : MonoFormalPoly N}
    (hP : P.Valid) (hQ : Q.Valid)
    (degBound : Fin N → Nat) (S : Fin N → Finset Nat)
    (hdegP : ∀ m ∈ P.supp, ∀ i : Fin N, m.exp i ≤ degBound i)
    (hdegQ : ∀ m ∈ Q.supp, ∀ i : Fin N, m.exp i ≤ degBound i)
    (hS : ∀ i : Fin N, degBound i + 1 ≤ (S i).card)
    (heval : ∀ x : Fin N → Nat, (∀ i : Fin N, x i ∈ S i) → P.eval x = Q.eval x) :
    (∀ m : Monomial N, P.coeff m = Q.coeff m) ∧ P.supp = Q.supp := by
  let SI : Fin N → Finset ℤ := fun i => (S i).image Int.ofNat
  have hSI : ∀ i : Fin N, degBound i + 1 ≤ (SI i).card := by
    intro i
    rw [Finset.card_image_of_injective _ (fun _ _ h => Int.ofNat.inj h)]
    exact hS i
  have hP_int := toIntFormalPoly_spec hP
  have hQ_int := toIntFormalPoly_spec hQ
  have heval_int : ∀ x : Fin N → ℤ, (∀ i : Fin N, x i ∈ SI i) →
      (toIntFormalPoly P).eval x = (toIntFormalPoly Q).eval x := by
    intro x hx
    choose y hyS hyx using fun i => Finset.mem_image.mp (hx i)
    have hxy : x = fun i => (y i : ℤ) := funext fun i => (hyx i).symm
    rw [hxy, hP_int.2, hQ_int.2]
    have hcast : ∀ (R : MonoFormalPoly N),
        R.eval (fun i => (y i : ℤ)) = ((R.eval y : Nat) : ℤ) := by
      intro R
      unfold MonoFormalPoly.eval
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Nat.cast_mul]
      congr 1
      exact (Monomial.map_eval Int.ofNatHom m y).symm
    rw [hcast P, hcast Q, heval y hyS]
  obtain ⟨hc, hs⟩ := claim10_intPoly_eq_on_grid hP_int.1 hQ_int.1 degBound SI hdegP hdegQ hSI heval_int
  refine ⟨fun m => by have := hc m; simp only [toIntFormalPoly] at this; omega, hs⟩

/-- Non-idempotent computing circuit theorem: `ComputesPoly C P` iff `C.formalPoly` coincides formally with `P`. -/
theorem computesPoly_iff_formalPoly_eq {N : Nat} {C : MonotoneAlgCirc N} {P : MonoFormalPoly N}
    (hP : P.Valid) :
    ComputesPoly C P ↔
      (∀ m : Monomial N, monotoneCoeff C m = P.coeff m) ∧ monomialSupport C = P.supp := by
  constructor
  · intro h
    exact monomialSupport_eq_of_eval_nat C P hP h
  · rintro ⟨hc, hs⟩ a
    rw [evalMonotone_eq_sum_support]
    unfold MonoFormalPoly.eval
    change (∑ m ∈ monomialSupport C, (monotoneCoeff C m : Nat) * m.eval a) =
      ∑ m ∈ P.supp, (P.coeff m : Nat) * m.eval a
    rw [hs]
    refine Finset.sum_congr rfl fun m _ => by rw [hc m]

/-- **Lemma 5 (Part 1, Linearization Uniqueness):**
A circuit `C` counts `P` if and only if `linPoly C.formalPoly` and `linPoly P` have identical
formal coefficients and identical supports. -/
theorem lemma5_counts_iff_linPoly_eq {N : Nat} {C : MonotoneAlgCirc N} {P : MonoFormalPoly N}
    (hP : P.Valid) :
    CountsPoly C P ↔
      (∀ m : Monomial N, (linPoly C.formalPoly).coeff m = (linPoly P).coeff m) ∧
      (linPoly C.formalPoly).supp = (linPoly P).supp := by
  have hC_valid : C.formalPoly.Valid := fun m => mem_monomialSupport_iff_coeff_pos C m
  have hLC : (linPoly C.formalPoly).Valid := linPoly_valid hC_valid
  have hLP : (linPoly P).Valid := linPoly_valid hP
  constructor
  · intro hcnt
    refine claim10_monoPoly_eq_on_grid hLC hLP (fun _ => 1) (fun _ => {0, 1})
      (linPoly_multilinear C.formalPoly) (linPoly_multilinear P)
      (fun _ => by decide) fun x hx => ?_
    let a : Fin N → Bool := fun i => decide (x i = 1)
    have hxa : x = boolToNatVec a := by
      funext i
      rcases Finset.mem_insert.mp (hx i) with h0 | h1
      · simp [a, boolToNatVec, h0]
      · have h1' : x i = 1 := Finset.mem_singleton.mp h1
        simp [a, boolToNatVec, h1']
    rw [hxa, linPoly_eval_bool, linPoly_eval_bool]
    have hev := hcnt a
    rw [evalMonotone_eq_sum_support] at hev
    exact hev
  · rintro ⟨hc, hs⟩ a
    rw [evalMonotone_eq_sum_support]
    change C.formalPoly.eval (boolToNatVec a) = P.eval (boolToNatVec a)
    rw [← linPoly_eval_bool C.formalPoly a, ← linPoly_eval_bool P a]
    unfold MonoFormalPoly.eval
    rw [hs]
    refine Finset.sum_congr rfl fun m _ => by rw [hc m]

/-- **Lemma 5 (Part 1b, Support Equality `sup(F) = sup(f)`):**
Every `{+, ×}`-circuit counting `P` satisfies `polySup C.formalPoly = polySup P`. -/
theorem lemma5_counting_sup_eq {N : Nat} {C : MonotoneAlgCirc N} {P : MonoFormalPoly N}
    (hP : P.Valid) (hcnt : CountsPoly C P) :
    ApproxSupPoly C P := by
  have hs := ((lemma5_counts_iff_linPoly_eq hP).mp hcnt).2
  have h1 : polySup (linPoly C.formalPoly) = polySup (linPoly P) :=
    congrArg (fun s : Finset (Monomial N) => s.image varSupport) hs
  simpa [ApproxSupPoly, polySup_linPoly] using h1

/-- **Lemma 5 (Part 2, Decision Characterization `min(F) = min(f)`):**
A `{+, ×}`-circuit decides `P` if and only if `minSets (polySup C.formalPoly) = minSets (polySup P)`. -/
theorem lemma5_deciding_iff_minSets_eq {N : Nat} {C : MonotoneAlgCirc N} {P : MonoFormalPoly N}
    (hP : P.Valid) :
    DecidesPoly C P ↔ minSets (polySup C.formalPoly) = minSets (polySup P) := by
  have hC_valid : C.formalPoly.Valid := fun m => mem_monomialSupport_iff_coeff_pos C m
  have heval_pos_iff : ∀ (Q : MonoFormalPoly N), Q.Valid → ∀ a : Fin N → Bool,
      Q.eval (boolToNatVec a) ≠ 0 ↔
        ∃ u ∈ minSets (polySup Q), ∀ i ∈ u, a i = true := by
    intro Q hQ a
    unfold MonoFormalPoly.eval
    constructor
    · intro hne
      have hex : ∃ m ∈ Q.supp, Q.coeff m * m.eval (boolToNatVec a) ≠ 0 := by
        by_contra hno
        push Not at hno
        exact hne (Finset.sum_eq_zero hno)
      obtain ⟨m, hm, hmne⟩ := hex
      have hm1 : m.eval (boolToNatVec a) ≠ 0 := fun h0 => by simp [h0] at hmne
      rw [monomial_eval_boolToNatVec] at hm1
      have ha_sub : ∀ i ∈ varSupport m, a i = true := by
        split_ifs at hm1 with ha
        · exact ha
        · contradiction
      obtain ⟨v, hvmin, hvm⟩ := exists_subset_minSets (mem_polySup.mpr ⟨m, hm, rfl⟩)
      exact ⟨v, hvmin, fun i hi => ha_sub i (hvm hi)⟩
    · rintro ⟨u, hu, hua⟩
      obtain ⟨m, hm, rfl⟩ := mem_polySup.mp (mem_minSets.mp hu).1
      have hpos_c : 0 < Q.coeff m := (hQ m).mp hm
      have hm1 : m.eval (boolToNatVec a) = 1 := by
        rw [monomial_eval_boolToNatVec]
        split_ifs
        rfl
      have hle : Q.coeff m ≤ ∑ k ∈ Q.supp, Q.coeff k * k.eval (boolToNatVec a) := by
        have hterm := Finset.single_le_sum (f := fun k => Q.coeff k * k.eval (boolToNatVec a))
          (fun _ _ => Nat.zero_le _) hm
        rw [hm1, mul_one] at hterm
        exact hterm
      exact Nat.ne_of_gt (lt_of_lt_of_le hpos_c hle)
  constructor
  · intro hdec
    ext u
    have hdir : ∀ (Q R : MonoFormalPoly N), Q.Valid → R.Valid →
        (∀ a : Fin N → Bool, Q.eval (boolToNatVec a) = 0 ↔ R.eval (boolToNatVec a) = 0) →
        ∀ w ∈ minSets (polySup Q), w ∈ minSets (polySup R) := by
      intro Q R hQ hR heq w hw
      let a : Fin N → Bool := fun i => decide (i ∈ w)
      have hwQ : ∃ v ∈ minSets (polySup Q), ∀ i ∈ v, a i = true :=
        ⟨w, hw, fun i hi => decide_eq_true hi⟩
      have hQpos : Q.eval (boolToNatVec a) ≠ 0 := (heval_pos_iff Q hQ a).mpr hwQ
      have hRpos : R.eval (boolToNatVec a) ≠ 0 := fun h0 => hQpos ((heq a).mpr h0)
      obtain ⟨q, hqR, hqa⟩ := (heval_pos_iff R hR a).mp hRpos
      have hqw : q ⊆ w := fun i hi => of_decide_eq_true (hqa i hi)
      let b : Fin N → Bool := fun i => decide (i ∈ q)
      have hqb : ∃ v ∈ minSets (polySup R), ∀ i ∈ v, b i = true :=
        ⟨q, hqR, fun i hi => decide_eq_true hi⟩
      have hRpos2 : R.eval (boolToNatVec b) ≠ 0 := (heval_pos_iff R hR b).mpr hqb
      have hQpos2 : Q.eval (boolToNatVec b) ≠ 0 := fun h0 => hRpos2 ((heq b).mp h0)
      obtain ⟨w', hw'Q, hw'b⟩ := (heval_pos_iff Q hQ b).mp hQpos2
      have hw'q : w' ⊆ q := fun i hi => of_decide_eq_true (hw'b i hi)
      have hw'w : w' ⊆ w := Finset.Subset.trans hw'q hqw
      have heq_w : w' = w := minSets_antichain _ w' hw'Q w hw hw'w
      have heq_qw : q = w := Finset.Subset.antisymm hqw (heq_w ▸ hw'q)
      rwa [← heq_qw]
    have heq_eval : ∀ a : Fin N → Bool,
        C.formalPoly.eval (boolToNatVec a) = 0 ↔ P.eval (boolToNatVec a) = 0 := by
      intro a
      have hevC : C.formalPoly.eval (boolToNatVec a) = evalMonotone C (boolToNatVec a) :=
        (evalMonotone_eq_sum_support C _).symm
      rw [hevC]
      exact hdec a
    exact ⟨hdir C.formalPoly P hC_valid hP heq_eval u,
      hdir P C.formalPoly hP hC_valid (fun a => (heq_eval a).symm) u⟩
  · intro hmin a
    have hevC : evalMonotone C (boolToNatVec a) = C.formalPoly.eval (boolToNatVec a) :=
      evalMonotone_eq_sum_support C _
    rw [hevC]
    change C.formalPoly.eval (boolToNatVec a) = 0 ↔ P.eval (boolToNatVec a) = 0
    have h1 := heval_pos_iff C.formalPoly hC_valid a
    have h2 := heval_pos_iff P hP a
    rw [hmin] at h1
    constructor <;> intro h0 <;> by_contra hne
    · exact (h1.mpr (h2.mp hne)) h0
    · exact (h2.mpr (h1.mp hne)) h0

/-- Concrete non-idempotence separation (`x^2 = x` vs `x + x = x`):
the single-gate circuit `x_0 * x_0` counts `x_0`, whereas `x_0 + x_0` decides `x_0` without counting `x_0`. -/
theorem nonidemp_x_sq_counts_x_vs_2x_fails :
    let C_sq : MonotoneAlgCirc 1 := ⟨[.mul (.var 0) (.var 0)], .gate 0⟩
    let C_dbl : MonotoneAlgCirc 1 := ⟨[.add (.var 0) (.var 0)], .gate 0⟩
    let P_x : MonoFormalPoly 1 := MonoFormalPoly.varPoly 0
    C_sq.WellFormed ∧ C_dbl.WellFormed ∧
    CountsPoly C_sq P_x ∧ ¬ComputesPoly C_sq P_x ∧
    DecidesPoly C_dbl P_x ∧ ¬CountsPoly C_dbl P_x := by
  refine ⟨⟨rfl, fun i hi => by rcases Nat.lt_one_iff.mp hi with rfl; rfl⟩,
    ⟨rfl, fun i hi => by rcases Nat.lt_one_iff.mp hi with rfl; rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro a
    cases ha : a 0 <;> simp [boolToNatVec, evalMonotone, evalMonoAlgGates,
      MonoAlgGate.eval, MonoAlgWire.eval, MonoFormalPoly.eval, MonoFormalPoly.varPoly, ha]
  · intro hcomp
    have h2 := hcomp (fun _ => 2)
    simp [evalMonotone, evalMonoAlgGates, MonoAlgGate.eval, MonoAlgWire.eval,
      MonoFormalPoly.eval, MonoFormalPoly.varPoly] at h2
  · intro a
    cases ha : a 0 <;> simp [boolToNatVec, evalMonotone, evalMonoAlgGates,
      MonoAlgGate.eval, MonoAlgWire.eval, MonoFormalPoly.eval, MonoFormalPoly.varPoly, ha]
  · intro hcnt
    have h1 := hcnt (fun _ => true)
    simp [boolToNatVec, evalMonotone, evalMonoAlgGates, MonoAlgGate.eval, MonoAlgWire.eval,
      MonoFormalPoly.eval, MonoFormalPoly.varPoly] at h1

/-! ## Section 3: `Claims 11–12`, `Lemma 6`, & `Lemma 13` -/

/-- Parse-subcircuit witness of a `MonotoneAlgCirc N` rooted at wire `w`, producing one concrete monomial. -/
inductive ParseWitness {N : Nat} (C : MonotoneAlgCirc N) : MonoAlgWire N → Monomial N → Prop where
  | const {c : Nat} (hc : 0 < c) : ParseWitness C (.const c) 0
  | var (i : Fin N) : ParseWitness C (.var i) (Monomial.single i)
  | addLeft {idx : Nat} (hi : idx < C.gates.length) {l r : MonoAlgWire N}
      (hg : C.gates[idx] = .add l r) {m : Monomial N}
      (hl : ParseWitness C l m) : ParseWitness C (.gate idx) m
  | addRight {idx : Nat} (hi : idx < C.gates.length) {l r : MonoAlgWire N}
      (hg : C.gates[idx] = .add l r) {m : Monomial N}
      (hr : ParseWitness C r m) : ParseWitness C (.gate idx) m
  | mul {idx : Nat} (hi : idx < C.gates.length) {l r : MonoAlgWire N}
      (hg : C.gates[idx] = .mul l r) {m₁ m₂ : Monomial N}
      (hl : ParseWitness C l m₁) (hr : ParseWitness C r m₂) :
      ParseWitness C (.gate idx) (m₁ + m₂)

/-- Concrete parse-tree AST corresponding to a `ParseWitness`, carrying explicit subtrees for `Claim 11`. -/
inductive ParseTree {N : Nat} (C : MonotoneAlgCirc N) : MonoAlgWire N → Type where
  | const (c : Nat) (hc : 0 < c) : ParseTree C (.const c)
  | var (i : Fin N) : ParseTree C (.var i)
  | addLeft (idx : Nat) (hi : idx < C.gates.length) (l r : MonoAlgWire N)
      (hg : C.gates[idx] = .add l r) (hl : ParseTree C l) : ParseTree C (.gate idx)
  | addRight (idx : Nat) (hi : idx < C.gates.length) (l r : MonoAlgWire N)
      (hg : C.gates[idx] = .add l r) (hr : ParseTree C r) : ParseTree C (.gate idx)
  | mul (idx : Nat) (hi : idx < C.gates.length) (l r : MonoAlgWire N)
      (hg : C.gates[idx] = .mul l r) (hl : ParseTree C l) (hr : ParseTree C r) :
      ParseTree C (.gate idx)

/-- Monomial produced by a `ParseTree`. -/
def ParseTree.mon {N : Nat} {C : MonotoneAlgCirc N} :
    ∀ {w : MonoAlgWire N}, ParseTree C w → Monomial N
  | _, .const _ _ => 0
  | _, .var i => Monomial.single i
  | _, .addLeft _ _ _ _ _ hl => hl.mon
  | _, .addRight _ _ _ _ _ hr => hr.mon
  | _, .mul _ _ _ _ _ hl hr => hl.mon + hr.mon

private theorem formalPolyMonoGates_len {N : Nat} :
    ∀ (gs : List (MonoAlgGate N)) (acc : List (MonoFormalPoly N)),
      (formalPolyMonoGates gs acc).length = acc.length + gs.length
  | [], acc => by simp [formalPolyMonoGates]
  | g :: gs, acc => by
      change (formalPolyMonoGates gs (acc ++ [g.formalPoly acc])).length = acc.length + (gs.length + 1)
      rw [formalPolyMonoGates_len gs (acc ++ [g.formalPoly acc])]
      simp; omega

private theorem formalPolyMonoGates_pref_getD {N : Nat} :
    ∀ (gs : List (MonoAlgGate N)) (acc : List (MonoFormalPoly N)) (idx : Nat),
      idx < acc.length →
      (formalPolyMonoGates gs acc).getD idx (MonoFormalPoly.zeroPoly N) =
        acc.getD idx (MonoFormalPoly.zeroPoly N)
  | [], _, _, _ => rfl
  | g :: gs, acc, idx, hidx => by
      have hidx' : idx < (acc ++ [g.formalPoly acc]).length := by simp; omega
      change (formalPolyMonoGates gs (acc ++ [g.formalPoly acc])).getD idx (MonoFormalPoly.zeroPoly N) =
        acc.getD idx (MonoFormalPoly.zeroPoly N)
      rw [formalPolyMonoGates_pref_getD gs (acc ++ [g.formalPoly acc]) idx hidx',
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hidx]

private theorem formalPolyMonoGates_step_idx {N : Nat} :
    ∀ (gs : List (MonoAlgGate N)) (acc : List (MonoFormalPoly N)) (i : Nat)
      (hi : i < gs.length),
      (formalPolyMonoGates gs acc).getD (acc.length + i) (MonoFormalPoly.zeroPoly N) =
        gs[i].formalPoly (formalPolyMonoGates (gs.take i) acc)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | g :: gs, acc, 0, _ => by
      have hlt : acc.length < (acc ++ [g.formalPoly acc]).length := by simp
      change (formalPolyMonoGates gs (acc ++ [g.formalPoly acc])).getD acc.length
        (MonoFormalPoly.zeroPoly N) = g.formalPoly acc
      rw [formalPolyMonoGates_pref_getD gs (acc ++ [g.formalPoly acc]) acc.length hlt]
      simp [List.getD_eq_getElem?_getD]
  | g :: gs, acc, i + 1, hi => by
      have hlen : acc.length + (i + 1) = (acc ++ [g.formalPoly acc]).length + i := by simp; omega
      change (formalPolyMonoGates gs (acc ++ [g.formalPoly acc])).getD (acc.length + (i + 1))
        (MonoFormalPoly.zeroPoly N) =
        (gs[i]'(Nat.lt_of_succ_lt_succ hi)).formalPoly (formalPolyMonoGates ((g :: gs).take (i + 1)) acc)
      rw [List.take_succ_cons, show formalPolyMonoGates (g :: gs.take i) acc =
        formalPolyMonoGates (gs.take i) (acc ++ [g.formalPoly acc]) from rfl, hlen]
      exact formalPolyMonoGates_step_idx gs (acc ++ [g.formalPoly acc]) i (Nat.lt_of_succ_lt_succ hi)

private theorem wire_formalPoly_take_eq {N : Nat} (C : MonotoneAlgCirc N)
    {idx : Nat} (hidx : idx < C.gates.length)
    {w : MonoAlgWire N} (hw : w.valid idx = true) :
    w.formalPoly (formalPolyMonoGates (C.gates.take idx) []) =
      w.formalPoly (formalPolyMonoGates C.gates []) := by
  cases w with
  | const _ | var _ => rfl
  | gate j =>
      have hj : j < idx := of_decide_eq_true hw
      have hlen : (formalPolyMonoGates (C.gates.take idx) []).length = idx := by
        rw [formalPolyMonoGates_len, List.length_nil, Nat.zero_add,
          List.length_take_of_le (Nat.le_of_lt hidx)]
      have hsplit : C.gates = C.gates.take idx ++ C.gates.drop idx :=
        (List.take_append_drop idx C.gates).symm
      simp only [MonoAlgWire.formalPoly]
      conv_rhs => rw [hsplit]
      have hfold : formalPolyMonoGates (C.gates.take idx ++ C.gates.drop idx) [] =
          formalPolyMonoGates (C.gates.drop idx) (formalPolyMonoGates (C.gates.take idx) []) := by
        unfold formalPolyMonoGates; rw [List.foldl_append]
      rw [hfold]
      exact (formalPolyMonoGates_pref_getD (C.gates.drop idx)
        (formalPolyMonoGates (C.gates.take idx) []) j (by omega)).symm

private theorem gate_formalPoly_unfold {N : Nat} (C : MonotoneAlgCirc N)
    (hWF : C.WellFormed) {idx : Nat} (hidx : idx < C.gates.length) :
    (MonoAlgWire.gate idx).formalPoly (formalPolyMonoGates C.gates []) =
      C.gates[idx].formalPoly (formalPolyMonoGates C.gates []) := by
  have hstep := formalPolyMonoGates_step_idx C.gates [] idx hidx
  simp only [List.length_nil, Nat.zero_add] at hstep
  change (formalPolyMonoGates C.gates []).getD idx (MonoFormalPoly.zeroPoly N) = _
  rw [hstep]
  have hgv := hWF.2 idx hidx
  cases hg : C.gates[idx] with
  | add l r =>
      rw [hg] at hgv
      simp only [MonoAlgGate.valid, Bool.and_eq_true] at hgv
      simp only [MonoAlgGate.formalPoly]
      rw [wire_formalPoly_take_eq C hidx hgv.1, wire_formalPoly_take_eq C hidx hgv.2]
  | mul l r =>
      rw [hg] at hgv
      simp only [MonoAlgGate.valid, Bool.and_eq_true] at hgv
      simp only [MonoAlgGate.formalPoly]
      rw [wire_formalPoly_take_eq C hidx hgv.1, wire_formalPoly_take_eq C hidx hgv.2]

private theorem parseTree_mem_supp {N : Nat} (C : MonotoneAlgCirc N) (hWF : C.WellFormed) :
    ∀ {w : MonoAlgWire N} (T : ParseTree C w),
      T.mon ∈ (w.formalPoly (formalPolyMonoGates C.gates [])).supp
  | .const c, .const _ hc => by
      simp [ParseTree.mon, MonoAlgWire.formalPoly, MonoFormalPoly.constPoly, Nat.ne_of_gt hc]
  | .var i, .var _ => by
      simp [ParseTree.mon, MonoAlgWire.formalPoly, MonoFormalPoly.varPoly]
  | .gate idx, .addLeft _ hi l r hg hl => by
      rw [gate_formalPoly_unfold C hWF hi, hg]
      exact Finset.mem_union_left _ (parseTree_mem_supp C hWF hl)
  | .gate idx, .addRight _ hi l r hg hr => by
      rw [gate_formalPoly_unfold C hWF hi, hg]
      exact Finset.mem_union_right _ (parseTree_mem_supp C hWF hr)
  | .gate idx, .mul _ hi l r hg hl hr => by
      rw [gate_formalPoly_unfold C hWF hi, hg]
      exact mem_minkowskiSum.mpr ⟨hl.mon, parseTree_mem_supp C hWF hl,
        hr.mon, parseTree_mem_supp C hWF hr, rfl⟩

private theorem exists_parseTree_of_mem_supp {N : Nat} (C : MonotoneAlgCirc N) (hWF : C.WellFormed) :
    ∀ (bound : Nat), bound ≤ C.gates.length →
      ∀ (w : MonoAlgWire N), w.valid bound = true →
      ∀ m ∈ (w.formalPoly (formalPolyMonoGates C.gates [])).supp,
        ∃ T : ParseTree C w, T.mon = m := by
  intro bound
  induction bound using Nat.strongRecOn with
  | ind bound ih =>
      intro hbound w hw m hm
      cases w with
      | const c =>
          by_cases hc : c = 0
          · simp [hc, MonoAlgWire.formalPoly, MonoFormalPoly.constPoly] at hm
          · simp only [MonoAlgWire.formalPoly, MonoFormalPoly.constPoly, hc, ↓reduceIte,
              Finset.mem_singleton] at hm
            subst hm
            exact ⟨.const c (Nat.pos_of_ne_zero hc), rfl⟩
      | var i =>
          simp only [MonoAlgWire.formalPoly, MonoFormalPoly.varPoly, Finset.mem_singleton] at hm
          subst hm
          exact ⟨.var i, rfl⟩
      | gate idx =>
          have hidx : idx < bound := of_decide_eq_true hw
          have hidx_len : idx < C.gates.length := lt_of_lt_of_le hidx hbound
          rw [gate_formalPoly_unfold C hWF hidx_len] at hm
          have hgv := hWF.2 idx hidx_len
          cases hg : C.gates[idx] with
          | add l r =>
              rw [hg] at hm hgv
              simp only [MonoAlgGate.valid, Bool.and_eq_true] at hgv
              rcases Finset.mem_union.mp hm with hml | hmr
              · obtain ⟨Tl, hTl⟩ := ih idx hidx (Nat.le_of_lt hidx_len) l hgv.1 m hml
                exact ⟨.addLeft idx hidx_len l r hg Tl, hTl⟩
              · obtain ⟨Tr, hTr⟩ := ih idx hidx (Nat.le_of_lt hidx_len) r hgv.2 m hmr
                exact ⟨.addRight idx hidx_len l r hg Tr, hTr⟩
          | mul l r =>
              rw [hg] at hm hgv
              simp only [MonoAlgGate.valid, Bool.and_eq_true] at hgv
              obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := mem_minkowskiSum.mp hm
              obtain ⟨Tl, hTl⟩ := ih idx hidx (Nat.le_of_lt hidx_len) l hgv.1 m₁ hm₁
              obtain ⟨Tr, hTr⟩ := ih idx hidx (Nat.le_of_lt hidx_len) r hgv.2 m₂ hm₂
              exact ⟨.mul idx hidx_len l r hg Tl Tr, by simp [ParseTree.mon, hTl, hTr]⟩

/-- **Claim 11 (`claim11_subadditive_tree_weighting`, Folklore):**
In any `ParseTree C w` whose root monomial has length `≥ m ≥ 2`:
- if `m ≥ 3`, there exists a **gate** subtree `.gate u` inside the tree whose monomial `p'`
  satisfies `m / 3 < monLen p' ≤ 2 * m / 3`;
- if `m = 2`, there exists a `.mul` gate `idx` inside the tree with left child `l` (`C.gates[idx] = .mul l r`)
  whose monomial `p'` satisfies `monLen p' = 1` (`2 / 3 < 1 ≤ 4 / 3`). -/
theorem claim11_subadditive_tree_weighting {N : Nat} {C : MonotoneAlgCirc N} :
    ∀ {w : MonoAlgWire N} (T : ParseTree C w) {m : Nat},
      2 ≤ m → m ≤ monLen T.mon →
      ∃ (idx : Nat) (_ : idx < C.gates.length) (p_sub : Monomial N),
        (3 ≤ m → w = .gate idx ∨ True) ∧
        m / 3 < monLen p_sub ∧ monLen p_sub ≤ (2 * m) / 3 ∧
        ∃ w_sub : MonoAlgWire N, ∃ T_sub : ParseTree C w_sub, T_sub.mon = p_sub ∧
          ((w_sub = .gate idx) ∨ (∃ l r, C.gates[idx]? = some (.mul l r) ∧ w_sub = l)) := by
  intro w T m hm hroot
  have hleaf_le : ∀ {w₀ : MonoAlgWire N} (T₀ : ParseTree C w₀),
      (∀ u, w₀ ≠ .gate u) → monLen T₀.mon ≤ (2 * m) / 3 := by
    intro w₀ T₀ hnot
    cases T₀ with
    | const c hc => simp [ParseTree.mon]
    | var i => simp [ParseTree.mon]; omega
    | addLeft idx _ _ _ _ _ => exact False.elim (hnot idx rfl)
    | addRight idx _ _ _ _ _ => exact False.elim (hnot idx rfl)
    | mul idx _ _ _ _ _ _ => exact False.elim (hnot idx rfl)
  have hdescent : ∀ {w₀ : MonoAlgWire N} (T₀ : ParseTree C w₀),
      (2 * m) / 3 < monLen T₀.mon →
      ∃ (idx : Nat) (hi : idx < C.gates.length) (w_sub : MonoAlgWire N) (T_sub : ParseTree C w_sub),
        m / 3 < monLen T_sub.mon ∧ monLen T_sub.mon ≤ (2 * m) / 3 ∧
        ((∃ l r, C.gates[idx] = .mul l r ∧ (w_sub = l ∨ w_sub = r) ∧
          (3 ≤ m → ∃ u, w_sub = .gate u) ∧
          (m = 2 → w_sub = l))) := by
    intro w₀ T₀
    induction T₀ with
    | const _ _ => intro h; simp [ParseTree.mon] at h
    | var _ => intro h; simp [ParseTree.mon] at h; omega
    | addLeft idx hi l r hg hl ih => intro h; exact ih h
    | addRight idx hi l r hg hr ih => intro h; exact ih h
    | mul idx hi l r hg hl hr ihl ihr =>
        intro h
        by_cases hhl : (2 * m) / 3 < monLen hl.mon
        · exact ihl hhl
        · by_cases hhr : (2 * m) / 3 < monLen hr.mon
          · exact ihr hhr
          · have hle_l : monLen hl.mon ≤ (2 * m) / 3 := Nat.le_of_not_gt hhl
            have hle_r : monLen hr.mon ≤ (2 * m) / 3 := Nat.le_of_not_gt hhr
            have hsubadd : monLen (hl.mon + hr.mon) ≤ monLen hl.mon + monLen hr.mon :=
              monLen_add_le _ _
            change (2 * m) / 3 < monLen (hl.mon + hr.mon) at h
            by_cases hm2 : m = 2
            · subst hm2
              have hl1 : monLen hl.mon = 1 := by omega
              refine ⟨idx, hi, l, hl, by omega, by omega, l, r, hg, Or.inl rfl,
                fun h3 => absurd h3 (by omega), fun _ => rfl⟩
            · have hm3 : 3 ≤ m := by omega
              by_cases hl_gt : m / 3 < monLen hl.mon
              · obtain ⟨u, hu⟩ : ∃ u, l = .gate u := by
                  cases hl with
                  | const _ _ => simp [ParseTree.mon] at hl_gt
                  | var _ => simp [ParseTree.mon] at hl_gt; omega
                  | addLeft u _ _ _ _ _ => exact ⟨u, rfl⟩
                  | addRight u _ _ _ _ _ => exact ⟨u, rfl⟩
                  | mul u _ _ _ _ _ _ => exact ⟨u, rfl⟩
                exact ⟨idx, hi, l, hl, hl_gt, hle_l, l, r, hg, Or.inl rfl,
                  fun _ => ⟨u, hu⟩, fun h => absurd h hm2⟩
              · have hr_gt : m / 3 < monLen hr.mon := by omega
                obtain ⟨u, hu⟩ : ∃ u, r = .gate u := by
                  cases hr with
                  | const _ _ => simp [ParseTree.mon] at hr_gt
                  | var _ => simp [ParseTree.mon] at hr_gt; omega
                  | addLeft u _ _ _ _ _ => exact ⟨u, rfl⟩
                  | addRight u _ _ _ _ _ => exact ⟨u, rfl⟩
                  | mul u _ _ _ _ _ _ => exact ⟨u, rfl⟩
                exact ⟨idx, hi, r, hr, hr_gt, hle_r, l, r, hg, Or.inr rfl,
                  fun _ => ⟨u, hu⟩, fun h => absurd h hm2⟩
  obtain ⟨idx, hi, w_sub, T_sub, hlo, hhi, l, r, hg, _, h3, h2⟩ := hdescent T (by omega)
  by_cases hm2 : m = 2
  · refine ⟨idx, hi, T_sub.mon, fun h3' => absurd hm2 (by omega), hlo, hhi, w_sub, T_sub, rfl, ?_⟩
    exact Or.inr ⟨l, r, by rw [List.getElem?_eq_getElem hi, hg], h2 hm2⟩
  · obtain ⟨u, rfl⟩ := h3 (by omega)
    have hu_lt : u < C.gates.length := by
      cases T_sub with
      | addLeft _ hui _ _ _ _ => exact hui
      | addRight _ hui _ _ _ _ => exact hui
      | mul _ hui _ _ _ _ _ => exact hui
    exact ⟨u, hu_lt, T_sub.mon, fun _ => Or.inr trivial, hlo, hhi, .gate u, T_sub, rfl, Or.inl rfl⟩

/-! ### `Claim 12` (`F = P_u · Q_u + R_u`) & `Lemma 6` -/

/-- Replace occurrences of gate index `u` in a `MonoAlgWire N` with the fresh variable `Fin.last N`. -/
def substWireWithFresh {N : Nat} (u : Nat) : MonoAlgWire N → MonoAlgWire (N + 1)
  | .const c => .const c
  | .var i => .var i.castSucc
  | .gate idx => if idx = u then .var (Fin.last N) else .gate idx

/-- Replace occurrences of gate index `u` in a `MonoAlgGate N` with `Fin.last N`. -/
def substGateWithFresh {N : Nat} (u : Nat) : MonoAlgGate N → MonoAlgGate (N + 1)
  | .add l r => .add (substWireWithFresh u l) (substWireWithFresh u r)
  | .mul l r => .mul (substWireWithFresh u l) (substWireWithFresh u r)

/-- Circuit obtained from `C` by replacing every wire reference to gate `u` with fresh variable `x_N`. -/
def substCircWithFresh {N : Nat} (C : MonotoneAlgCirc N) (u : Nat) : MonotoneAlgCirc (N + 1) where
  gates := C.gates.map (substGateWithFresh u)
  output := substWireWithFresh u C.output

/-- Restrict a monomial in `N + 1` variables to its first `N` coordinates `Fin.castSucc`. -/
def restrictMonomial {N : Nat} (m : Monomial (N + 1)) : Monomial N :=
  ⟨fun i => m.exp i.castSucc⟩

/-- Lift a monomial in `N` variables to `N + 1` variables with `0` exponent on `Fin.last N`. -/
def liftMonomial {N : Nat} (m : Monomial N) : Monomial (N + 1) :=
  ⟨Fin.snoc m.exp 0⟩

@[simp]
private theorem liftMonomial_last {N : Nat} (m : Monomial N) :
    (liftMonomial m).exp (Fin.last N) = 0 := by
  simp [liftMonomial]

@[simp]
private theorem liftMonomial_castSucc {N : Nat} (m : Monomial N) (i : Fin N) :
    (liftMonomial m).exp i.castSucc = m.exp i := by
  simp [liftMonomial]

private theorem substCircWithFresh_eval {N : Nat} {S : Type*} [CommSemiring S]
    (C : MonotoneAlgCirc N) (hWF : C.WellFormed) (u : Nat) (x : Fin N → S) :
    let uVal := (MonoAlgWire.gate u).eval x (evalMonoAlgGates x C.gates [])
    evalMonotone (substCircWithFresh C u) (@Fin.snoc N (fun _ => S) x uVal) = evalMonotone C x := by
  intro uVal
  let x' : Fin (N + 1) → S := @Fin.snoc N (fun _ => S) x uVal
  have hprefix : ∀ (k : Nat), k ≤ C.gates.length →
      ∀ j < k,
        (evalMonoAlgGates x' ((C.gates.take k).map (substGateWithFresh u)) []).getD j 0 =
          (evalMonoAlgGates x (C.gates.take k) []).getD j 0 := by
    intro k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
        intro hk j hj
        have hk_lt : k < C.gates.length := hk
        have ihk := ih (Nat.le_of_lt hk)
        have htake : C.gates.take (k + 1) = C.gates.take k ++ [C.gates[k]] :=
          List.take_succ_eq_append_getElem hk_lt
        have htake_map : (C.gates.take (k + 1)).map (substGateWithFresh u) =
            (C.gates.take k).map (substGateWithFresh u) ++ [substGateWithFresh u C.gates[k]] := by
          rw [htake, List.map_append, List.map_singleton]
        have hlen₁ : (evalMonoAlgGates x (C.gates.take k) []).length = k := by
          rw [evalMonoAlgGates_len]; simp [Nat.le_of_lt hk_lt]
        have hlen₂ : (evalMonoAlgGates x' ((C.gates.take k).map (substGateWithFresh u)) []).length = k := by
          rw [evalMonoAlgGates_len]; simp [Nat.le_of_lt hk_lt]
        have hstep₁ : evalMonoAlgGates x (C.gates.take (k + 1)) [] =
            evalMonoAlgGates x (C.gates.take k) [] ++
              [C.gates[k].eval x (evalMonoAlgGates x (C.gates.take k) [])] := by
          rw [htake]; unfold evalMonoAlgGates; rw [List.foldl_append]; rfl
        have hstep₂ : evalMonoAlgGates x' ((C.gates.take (k + 1)).map (substGateWithFresh u)) [] =
            evalMonoAlgGates x' ((C.gates.take k).map (substGateWithFresh u)) [] ++
              [(substGateWithFresh u C.gates[k]).eval x'
                (evalMonoAlgGates x' ((C.gates.take k).map (substGateWithFresh u)) [])] := by
          rw [htake_map]; unfold evalMonoAlgGates; rw [List.foldl_append]; rfl
        by_cases hjk : j < k
        · rw [hstep₁, hstep₂, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
          rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
          exact ihk j hjk
        · have hjeq : j = k := by omega
          subst hjeq
          rw [hstep₁, hstep₂, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
            hlen₁, hlen₂, Nat.sub_self]
          simp only [List.getElem?_cons_zero, Option.getD_some]
          have hwire_eq : ∀ w : MonoAlgWire N, w.valid j = true →
              (substWireWithFresh u w).eval x'
                (evalMonoAlgGates x' ((C.gates.take j).map (substGateWithFresh u)) []) =
              w.eval x (evalMonoAlgGates x (C.gates.take j) []) := by
            intro w hw
            cases w with
            | const c => rfl
            | var i => simp [substWireWithFresh, MonoAlgWire.eval, x']
            | gate t =>
                have ht : t < j := of_decide_eq_true hw
                dsimp only [substWireWithFresh]
                by_cases htu : t = u
                · subst htu
                  simp only [↓reduceIte, MonoAlgWire.eval, x', Fin.snoc_last]
                  dsimp only [uVal, MonoAlgWire.eval]
                  have hsp : C.gates = C.gates.take j ++ C.gates.drop j :=
                    (List.take_append_drop j C.gates).symm
                  have hfl : evalMonoAlgGates x C.gates [] =
                      evalMonoAlgGates x (C.gates.drop j) (evalMonoAlgGates x (C.gates.take j) []) := by
                    have hcg : evalMonoAlgGates x C.gates [] =
                        evalMonoAlgGates x (C.gates.take j ++ C.gates.drop j) [] :=
                      congrArg (fun gs => evalMonoAlgGates x gs []) hsp
                    rw [hcg]; unfold evalMonoAlgGates; rw [List.foldl_append]
                  have hlen_take : (evalMonoAlgGates x (C.gates.take j) []).length = j := by
                    rw [evalMonoAlgGates_len, List.length_nil, Nat.zero_add,
                      List.length_take_of_le (Nat.le_of_lt hk_lt)]
                  rw [hfl, evalMonoAlgGates_pref_getD _ _ _ t (by omega)]
                · simp only [htu, ↓reduceIte, MonoAlgWire.eval]
                  exact ihk t ht
          have hgv := hWF.2 j hk_lt
          cases hg : C.gates[j] with
          | add l r =>
              rw [hg] at hgv
              simp only [MonoAlgGate.valid, Bool.and_eq_true] at hgv
              dsimp only [substGateWithFresh, MonoAlgGate.eval]
              rw [hwire_eq l hgv.1, hwire_eq r hgv.2]
          | mul l r =>
              rw [hg] at hgv
              simp only [MonoAlgGate.valid, Bool.and_eq_true] at hgv
              dsimp only [substGateWithFresh, MonoAlgGate.eval]
              rw [hwire_eq l hgv.1, hwire_eq r hgv.2]
  have hfull := hprefix C.gates.length (le_refl _)
  simp only [List.take_length] at hfull
  unfold evalMonotone substCircWithFresh
  dsimp only
  cases hout : C.output with
  | const c => rfl
  | var i => simp [substWireWithFresh, MonoAlgWire.eval]
  | gate idx =>
      have hidx : idx < C.gates.length := by
        have hv := hWF.1; rw [hout] at hv; exact of_decide_eq_true hv
      dsimp only [substWireWithFresh]
      by_cases hiu : idx = u
      · subst hiu
        simp [MonoAlgWire.eval, uVal]
      · simp only [hiu, ↓reduceIte, MonoAlgWire.eval]
        exact hfull idx hidx

private def divYPoly {N : Nat} (M : MonoFormalPoly (N + 1)) : MonoFormalPoly (N + 1) where
  supp := (M.supp.filter (fun m => 0 < m.exp (Fin.last N))).image
    (fun m => ⟨fun i => if i = Fin.last N then m.exp i - 1 else m.exp i⟩)
  coeff m := M.coeff (m + Monomial.single (Fin.last N))

private def noYPoly {N : Nat} (M : MonoFormalPoly (N + 1)) : MonoFormalPoly (N + 1) where
  supp := M.supp.filter (fun m => m.exp (Fin.last N) = 0)
  coeff m := if m.exp (Fin.last N) = 0 then M.coeff m else 0

private theorem divYPoly_valid {N : Nat} {M : MonoFormalPoly (N + 1)} (hM : M.Valid) :
    (divYPoly M).Valid := by
  intro m
  unfold divYPoly
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨m', ⟨hm'M, hm'pos⟩, rfl⟩
    have heq : (⟨fun i => if i = Fin.last N then m'.exp i - 1 else m'.exp i⟩ :
        Monomial (N + 1)) + Monomial.single (Fin.last N) = m' := by
      ext i
      by_cases hi : i = Fin.last N
      · subst hi; simp; omega
      · simp [hi]
    rw [heq]
    exact (hM m').mp hm'M
  · intro hpos
    refine ⟨m + Monomial.single (Fin.last N), ⟨(hM _).mpr hpos, by simp⟩, ?_⟩
    ext i
    by_cases hi : i = Fin.last N
    · subst hi; simp
    · simp [hi]

private theorem divY_noY_decomp {N : Nat} {M : MonoFormalPoly (N + 1)} (hM : M.Valid) :
    (divYPoly M).Valid ∧ (noYPoly M).Valid ∧
    ∀ {S : Type*} [CommSemiring S] (x : Fin (N + 1) → S),
      M.eval x = x (Fin.last N) * (divYPoly M).eval x + (noYPoly M).eval x := by
  have hdiv_valid : (divYPoly M).Valid := divYPoly_valid hM
  have hno_valid : (noYPoly M).Valid := by
    intro m
    unfold noYPoly
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hmM, hm0⟩; simp [hm0, (hM m).mp hmM]
    · intro hpos
      by_cases hm0 : m.exp (Fin.last N) = 0
      · exact ⟨(hM m).mpr (by simpa [hm0] using hpos), hm0⟩
      · simp [hm0] at hpos
  refine ⟨hdiv_valid, hno_valid, fun x => ?_⟩
  have hpart : M.supp =
      (M.supp.filter (fun m => 0 < m.exp (Fin.last N))) ∪
      (M.supp.filter (fun m => m.exp (Fin.last N) = 0)) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hm
      by_cases h0 : m.exp (Fin.last N) = 0
      · exact Or.inr ⟨hm, h0⟩
      · exact Or.inl ⟨hm, Nat.pos_of_ne_zero h0⟩
    · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
  have hdisj : Disjoint
      (M.supp.filter (fun m => 0 < m.exp (Fin.last N)))
      (M.supp.filter (fun m => m.exp (Fin.last N) = 0)) := by
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    have h1 := (Finset.mem_filter.mp hm₁).2
    have h2 := (Finset.mem_filter.mp hm₂).2
    omega
  unfold MonoFormalPoly.eval
  conv_lhs => rw [hpart, Finset.sum_union hdisj]
  congr 1
  · unfold divYPoly
    dsimp only
    rw [Finset.mul_sum]
    have hinj : Set.InjOn (fun m : Monomial (N + 1) =>
        (⟨fun i => if i = Fin.last N then m.exp i - 1 else m.exp i⟩ : Monomial (N + 1)))
        (M.supp.filter (fun m => 0 < m.exp (Fin.last N))) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have h1 := (Finset.mem_filter.mp hm₁).2
      have h2 := (Finset.mem_filter.mp hm₂).2
      ext i
      have hi := congrArg (fun (q : Monomial (N + 1)) => q.exp i) heq
      dsimp only at hi
      by_cases hif : i = Fin.last N
      · subst hif; simp only [↓reduceIte] at hi; omega
      · simp only [hif, ↓reduceIte] at hi; exact hi
    rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmpos : 0 < m.exp (Fin.last N) := (Finset.mem_filter.mp hm).2
    have hmeq : (⟨fun i => if i = Fin.last N then m.exp i - 1 else m.exp i⟩ :
        Monomial (N + 1)) + Monomial.single (Fin.last N) = m := by
      ext i
      by_cases hi : i = Fin.last N
      · subst hi; simp; omega
      · simp [hi]
    rw [hmeq]
    have heval_m : m.eval x =
        x (Fin.last N) * (⟨fun i => if i = Fin.last N then m.exp i - 1 else m.exp i⟩ :
          Monomial (N + 1)).eval x := by
      conv_lhs => rw [← hmeq]
      rw [Monomial.eval_add, Monomial.eval_single, mul_comm]
    rw [heval_m]
    ring
  · unfold noYPoly
    dsimp only
    refine Finset.sum_congr rfl fun m hm => ?_
    simp [(Finset.mem_filter.mp hm).2]

private def liftMonPolyAux {N : Nat} (P : MonoFormalPoly N) (m : Monomial (N + 1)) :
    Nat → MonoFormalPoly N
  | 0 => ⟨{restrictMonomial m}, fun t => if t = restrictMonomial m then 1 else 0⟩
  | k + 1 => MonoFormalPoly.mulPoly (liftMonPolyAux P m k) P

private def liftMonPoly {N : Nat} (P : MonoFormalPoly N) (m : Monomial (N + 1)) : MonoFormalPoly N :=
  liftMonPolyAux P m (m.exp (Fin.last N))

private theorem liftMonPolyAux_valid {N : Nat} {P : MonoFormalPoly N} (hP : P.Valid)
    (m : Monomial (N + 1)) : ∀ k : Nat, (liftMonPolyAux P m k).Valid
  | 0 => fun t => by
      simp only [liftMonPolyAux, Finset.mem_singleton]
      by_cases ht : t = restrictMonomial m <;> simp [ht]
  | k + 1 => MonoFormalPoly.valid_mul (liftMonPolyAux_valid hP m k) hP

private theorem liftMonPoly_valid {N : Nat} {P : MonoFormalPoly N} (hP : P.Valid)
    (m : Monomial (N + 1)) : (liftMonPoly P m).Valid :=
  liftMonPolyAux_valid hP m (m.exp (Fin.last N))

private theorem liftMonPoly_eval {N : Nat} {P : MonoFormalPoly N} (_hP : P.Valid)
    (m : Monomial (N + 1)) {S : Type*} [CommSemiring S] (x : Fin N → S) :
    (liftMonPoly P m).eval x = m.eval (Fin.snoc x (P.eval x)) := by
  unfold liftMonPoly
  have hrec : ∀ k : Nat,
      (liftMonPolyAux P m k).eval x = (restrictMonomial m).eval x * (P.eval x) ^ k := by
    intro k
    induction k with
    | zero =>
        simp [liftMonPolyAux, MonoFormalPoly.eval]
    | succ k ih =>
        dsimp only [liftMonPolyAux]
        rw [MonoFormalPoly.eval_mul, ih, pow_succ]
        ring
  rw [hrec (m.exp (Fin.last N))]
  unfold Monomial.eval restrictMonomial
  rw [Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private def foldAddPoly {N : Nat} (f : Monomial (N + 1) → MonoFormalPoly N) :
    List (Monomial (N + 1)) → MonoFormalPoly N
  | [] => MonoFormalPoly.zeroPoly N
  | m :: ms => MonoFormalPoly.addPoly (f m) (foldAddPoly f ms)

private theorem foldAddPoly_valid {N : Nat} (f : Monomial (N + 1) → MonoFormalPoly N)
    (hf : ∀ m, (f m).Valid) : ∀ ms, (foldAddPoly f ms).Valid
  | [] => MonoFormalPoly.valid_zero N
  | m :: ms => MonoFormalPoly.valid_add (hf m) (foldAddPoly_valid f hf ms)

private theorem foldAddPoly_eval {N : Nat} (f : Monomial (N + 1) → MonoFormalPoly N)
    (hf : ∀ m, (f m).Valid) {S : Type*} [CommSemiring S] (x : Fin N → S) :
    ∀ ms, (foldAddPoly f ms).eval x = (ms.map fun m => (f m).eval x).sum
  | [] => by simp [foldAddPoly, MonoFormalPoly.zeroPoly, MonoFormalPoly.eval]
  | m :: ms => by
      simp only [foldAddPoly, MonoFormalPoly.eval_add (hf m) (foldAddPoly_valid f hf ms),
        foldAddPoly_eval f hf x ms, List.map_cons, List.sum_cons]

/-- Polynomial substitution `M(x, P)` computed via `foldAddPoly` over `M.supp.toList`. -/
noncomputable def substPolyEval {N : Nat} (P : MonoFormalPoly N) (M : MonoFormalPoly (N + 1)) :
    MonoFormalPoly N :=
  foldAddPoly (fun m => ⟨(liftMonPoly P m).supp, fun t => M.coeff m * (liftMonPoly P m).coeff t⟩)
    M.supp.toList

/-- `substPolyEval P M` is `Valid` when `P.Valid` and `M.Valid`. -/
theorem substPolyEval_valid {N : Nat} {P : MonoFormalPoly N} {M : MonoFormalPoly (N + 1)}
    (hP : P.Valid) (hM : M.Valid) : (substPolyEval P M).Valid := by
  unfold substPolyEval
  suffices h : ∀ ms : List (Monomial (N + 1)), (∀ m ∈ ms, m ∈ M.supp) →
      (foldAddPoly (fun m => ⟨(liftMonPoly P m).supp, fun t => M.coeff m * (liftMonPoly P m).coeff t⟩)
        ms).Valid from h M.supp.toList (fun m hm => Finset.mem_toList.mp hm)
  intro ms hms
  induction ms with
  | nil => exact MonoFormalPoly.valid_zero N
  | cons m ms ih =>
      have hmM : m ∈ M.supp := hms m List.mem_cons_self
      have hm_pos : 0 < M.coeff m := (hM m).mp hmM
      have hterm : (⟨(liftMonPoly P m).supp,
          fun t => M.coeff m * (liftMonPoly P m).coeff t⟩ : MonoFormalPoly N).Valid := by
        intro t
        dsimp only
        rw [liftMonPoly_valid hP m t]
        exact ⟨fun ht => Nat.mul_pos hm_pos ht, fun hmul => Nat.pos_of_mul_pos_left hmul⟩
      exact MonoFormalPoly.valid_add hterm
        (ih (fun k hk => hms k (List.mem_cons_of_mem m hk)))

/-- Evaluation of `substPolyEval P M` equals `M.eval (Fin.snoc x (P.eval x))`. -/
theorem substPolyEval_eval {N : Nat} {P : MonoFormalPoly N} {M : MonoFormalPoly (N + 1)}
    (hP : P.Valid) (hM : M.Valid) {S : Type*} [CommSemiring S] (x : Fin N → S) :
    (substPolyEval P M).eval x = M.eval (Fin.snoc x (P.eval x)) := by
  unfold substPolyEval
  suffices h : ∀ ms : List (Monomial (N + 1)), (∀ m ∈ ms, m ∈ M.supp) →
      (foldAddPoly (fun m => ⟨(liftMonPoly P m).supp, fun t => M.coeff m * (liftMonPoly P m).coeff t⟩)
        ms).eval x = (ms.map fun m => (M.coeff m : S) * m.eval (Fin.snoc x (P.eval x))).sum by
    rw [h M.supp.toList (fun m hm => Finset.mem_toList.mp hm)]
    exact list_map_sum_toList M.supp (fun m => (M.coeff m : S) * m.eval (Fin.snoc x (P.eval x)))
  intro ms hms
  induction ms with
  | nil => simp [foldAddPoly, MonoFormalPoly.zeroPoly, MonoFormalPoly.eval]
  | cons m ms ih =>
      have hmM : m ∈ M.supp := hms m List.mem_cons_self
      have hm_pos : 0 < M.coeff m := (hM m).mp hmM
      have hterm : (⟨(liftMonPoly P m).supp,
          fun t => M.coeff m * (liftMonPoly P m).coeff t⟩ : MonoFormalPoly N).Valid := by
        intro t; dsimp only; rw [liftMonPoly_valid hP m t]
        exact ⟨fun ht => Nat.mul_pos hm_pos ht, fun hmul => Nat.pos_of_mul_pos_left hmul⟩
      have hms_valid : (foldAddPoly
          (fun m => ⟨(liftMonPoly P m).supp, fun t => M.coeff m * (liftMonPoly P m).coeff t⟩)
          ms).Valid := by
        clear * - hP hM hms
        induction ms with
        | nil => exact MonoFormalPoly.valid_zero N
        | cons a as iha =>
            have ha := (hM a).mp (hms a (List.mem_cons_of_mem m List.mem_cons_self))
            refine MonoFormalPoly.valid_add (fun t => ?_) (iha (fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz
              · exact hms z List.mem_cons_self
              · exact hms z (List.mem_cons_of_mem m (List.mem_cons_of_mem a hz))))
            dsimp only; rw [liftMonPoly_valid hP a t]
            exact ⟨fun ht => Nat.mul_pos ha ht, fun hmul => Nat.pos_of_mul_pos_left hmul⟩
      simp only [foldAddPoly, MonoFormalPoly.eval_add hterm hms_valid,
        ih (fun k hk => hms k (List.mem_cons_of_mem m hk)), List.map_cons, List.sum_cons]
      congr 1
      have hev_term : (⟨(liftMonPoly P m).supp,
          fun t => M.coeff m * (liftMonPoly P m).coeff t⟩ : MonoFormalPoly N).eval x =
          (M.coeff m : S) * (liftMonPoly P m).eval x := by
        unfold MonoFormalPoly.eval
        dsimp only
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by push_cast; ring
      rw [hev_term, liftMonPoly_eval hP m x]

/-- **Claim 12 (`claim12_gate_factorization`, Folklore):**
For every gate `u < C.gates.length` of a well-formed circuit `C : MonotoneAlgCirc N`, the circuit's
formal polynomial factors as `F = P_u · Q_u + R_u`, where `P_u` is the formal polynomial produced
at gate `u`. -/
theorem claim12_gate_factorization {N : Nat} (C : MonotoneAlgCirc N) (hWF : C.WellFormed)
    (u : Nat) :
    let P_u : MonoFormalPoly N :=
      (MonoAlgWire.gate u).formalPoly (formalPolyMonoGates C.gates [])
    let M : MonoFormalPoly (N + 1) := (substCircWithFresh C u).formalPoly
    let Q_u : MonoFormalPoly N := substPolyEval P_u (divYPoly M)
    let R_u : MonoFormalPoly N := substPolyEval P_u (noYPoly M)
    P_u.Valid ∧ Q_u.Valid ∧ R_u.Valid ∧
    (∀ m : Monomial N, C.formalPoly.coeff m = (MonoFormalPoly.addPoly (MonoFormalPoly.mulPoly P_u Q_u) R_u).coeff m) ∧
    C.formalPoly.supp = (MonoFormalPoly.addPoly (MonoFormalPoly.mulPoly P_u Q_u) R_u).supp := by
  intro P_u M Q_u R_u
  have hP_valid : P_u.Valid := by
    let C' : MonotoneAlgCirc N := ⟨C.gates, .gate u⟩
    exact fun m => mem_monomialSupport_iff_coeff_pos C' m
  have hM_valid : M.Valid := fun m => mem_monomialSupport_iff_coeff_pos (substCircWithFresh C u) m
  have hC_valid : C.formalPoly.Valid := fun m => mem_monomialSupport_iff_coeff_pos C m
  obtain ⟨hdiv_v, hno_v, hdecomp⟩ := divY_noY_decomp hM_valid
  have hQ_valid : Q_u.Valid := substPolyEval_valid hP_valid hdiv_v
  have hR_valid : R_u.Valid := substPolyEval_valid hP_valid hno_v
  have hsum_valid : (MonoFormalPoly.addPoly (MonoFormalPoly.mulPoly P_u Q_u) R_u).Valid :=
    MonoFormalPoly.valid_add (MonoFormalPoly.valid_mul hP_valid hQ_valid) hR_valid
  refine ⟨hP_valid, hQ_valid, hR_valid, ?_⟩
  refine formalPoly_ext_of_eval_nat hC_valid hsum_valid fun x => ?_
  rw [MonoFormalPoly.eval_add (MonoFormalPoly.valid_mul hP_valid hQ_valid) hR_valid,
    MonoFormalPoly.eval_mul, substPolyEval_eval hP_valid hdiv_v x,
    substPolyEval_eval hP_valid hno_v x]
  have hM_eq := hdecomp (Fin.snoc x (P_u.eval x))
  simp only [Fin.snoc_last] at hM_eq
  rw [← hM_eq]
  have hPu_eval : P_u.eval x = (MonoAlgWire.gate u).eval x (evalMonoAlgGates x C.gates []) := by
    let C' : MonotoneAlgCirc N := ⟨C.gates, .gate u⟩
    exact (evalMonotone_eq_sum_support C' x).symm
  have hM_eval : M.eval (Fin.snoc x (P_u.eval x)) =
      evalMonotone (substCircWithFresh C u) (Fin.snoc x (P_u.eval x)) :=
    (evalMonotone_eq_sum_support (substCircWithFresh C u) _).symm
  have hC_eval : C.formalPoly.eval x = evalMonotone C x :=
    (evalMonotone_eq_sum_support C x).symm
  rw [hC_eval, hM_eval, hPu_eval, substCircWithFresh_eval C hWF u x]

/-- Helper: `m` appears `m_thresh`-balanced in `(P, Q)` if `∃ p ∈ sup(P), q ∈ sup(Q)` with
`p ∪ q = s` and `m/3 < |p| ≤ 2m/3`. -/
def AppearsBalancedIn {N : Nat} (m_thresh : Nat)
    (P Q : MonoFormalPoly N) (s : Finset (Fin N)) : Prop :=
  ∃ a ∈ polySup P, ∃ b ∈ polySup Q,
    a ∪ b = s ∧ m_thresh / 3 < a.card ∧ a.card ≤ (2 * m_thresh) / 3

private theorem mem_liftMonPolyAux_supp {N : Nat} {P : MonoFormalPoly N} (hP : P.Valid)
    (m : Monomial (N + 1)) : ∀ (k : Nat) (t : Monomial N),
    t ∈ (liftMonPolyAux P m k).supp ↔
      ∃ ps : Fin k → Monomial N,
        (∀ j, ps j ∈ P.supp) ∧ t = restrictMonomial m + ∑ j, ps j
  | 0, t => by
      simp only [liftMonPolyAux, Finset.mem_singleton]
      constructor
      · intro rfl; exact ⟨Fin.elim0, fun j => Fin.elim0 j, by simp⟩
      · rintro ⟨_, _, rfl⟩; simp
  | k + 1, t => by
      simp only [liftMonPolyAux, MonoFormalPoly.mulPoly, mem_minkowskiSum]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        obtain ⟨ps, hps, rfl⟩ := (mem_liftMonPolyAux_supp hP m k a).mp ha
        refine ⟨Fin.snoc ps b, fun j => by
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simpa using hb
          · simpa using hps j', ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, add_assoc]
      · rintro ⟨ps, hps, rfl⟩
        refine ⟨restrictMonomial m + ∑ j : Fin k, ps j.castSucc,
          (mem_liftMonPolyAux_supp hP m k _).mpr ⟨fun j => ps j.castSucc, fun j => hps j.castSucc, rfl⟩,
          ps (Fin.last k), hps (Fin.last k), ?_⟩
        rw [Fin.sum_univ_castSucc, add_assoc]

private theorem mem_liftMonPoly_supp {N : Nat} {P : MonoFormalPoly N} (hP : P.Valid)
    (m : Monomial (N + 1)) (t : Monomial N) :
    t ∈ (liftMonPoly P m).supp ↔
      ∃ ps : Fin (m.exp (Fin.last N)) → Monomial N,
        (∀ j, ps j ∈ P.supp) ∧ t = restrictMonomial m + ∑ j, ps j :=
  mem_liftMonPolyAux_supp hP m (m.exp (Fin.last N)) t

private theorem mem_substPolyEval_supp {N : Nat} {P : MonoFormalPoly N} {M : MonoFormalPoly (N + 1)}
    (hP : P.Valid) (_hM : M.Valid) (t : Monomial N) :
    t ∈ (substPolyEval P M).supp ↔
      ∃ m ∈ M.supp, ∃ ps : Fin (m.exp (Fin.last N)) → Monomial N,
        (∀ j, ps j ∈ P.supp) ∧ t = restrictMonomial m + ∑ j, ps j := by
  unfold substPolyEval
  suffices h : ∀ ms : List (Monomial (N + 1)), (∀ m ∈ ms, m ∈ M.supp) →
      (t ∈ (foldAddPoly (fun m => ⟨(liftMonPoly P m).supp, fun s => M.coeff m * (liftMonPoly P m).coeff s⟩)
        ms).supp ↔
      ∃ m ∈ ms, ∃ ps : Fin (m.exp (Fin.last N)) → Monomial N,
        (∀ j, ps j ∈ P.supp) ∧ t = restrictMonomial m + ∑ j, ps j) by
    simpa [Finset.mem_toList] using h M.supp.toList (fun m hm => Finset.mem_toList.mp hm)
  intro ms hms
  induction ms with
  | nil => simp [foldAddPoly, MonoFormalPoly.zeroPoly]
  | cons m ms ih =>
      simp only [foldAddPoly, MonoFormalPoly.addPoly, Finset.mem_union, List.mem_cons]
      rw [ih (fun k hk => hms k (List.mem_cons_of_mem m hk)), mem_liftMonPoly_supp hP m t]
      constructor
      · rintro (h | ⟨k, hk, hrest⟩)
        · exact ⟨m, Or.inl rfl, h⟩
        · exact ⟨k, Or.inr hk, hrest⟩
      · rintro ⟨k, rfl | hk, hrest⟩
        · exact Or.inl hrest
        · exact Or.inr ⟨k, hk, hrest⟩

private def TreeHasGateMon {N : Nat} {C : MonotoneAlgCirc N} (u : Nat) (p : Monomial N) :
    ∀ {w : MonoAlgWire N}, ParseTree C w → Prop
  | _, .const _ _ => False
  | _, .var _ => False
  | _, .addLeft idx _ _ _ _ hl => (idx = u ∧ hl.mon = p) ∨ TreeHasGateMon u p hl
  | _, .addRight idx _ _ _ _ hr => (idx = u ∧ hr.mon = p) ∨ TreeHasGateMon u p hr
  | _, .mul idx _ _ _ _ hl hr =>
      (idx = u ∧ hl.mon + hr.mon = p) ∨ TreeHasGateMon u p hl ∨ TreeHasGateMon u p hr

private theorem not_treeHasGateMon_of_valid_le {N : Nat} (C : MonotoneAlgCirc N) (hWF : C.WellFormed)
    (u : Nat) :
    ∀ (bound : Nat), bound ≤ C.gates.length → bound ≤ u →
      ∀ (w : MonoAlgWire N) (T : ParseTree C w), w.valid bound = true →
        ∀ p : Monomial N, ¬ TreeHasGateMon u p T := by
  intro bound
  induction bound using Nat.strongRecOn with
  | ind bound ih =>
      intro hbound hle w T hw p hmem
      cases w with
      | const c => cases T; exact hmem
      | var i => cases T; exact hmem
      | gate idx =>
          have hidx : idx < bound := of_decide_eq_true hw
          have hidx_len : idx < C.gates.length := lt_of_lt_of_le hidx hbound
          have hne : idx ≠ u := by omega
          have hgv := hWF.2 idx hidx_len
          cases T with
          | addLeft _ _ l r hg hl =>
              rw [hg] at hgv; simp only [MonoAlgGate.valid, Bool.and_eq_true] at hgv
              rcases hmem with ⟨h, _⟩ | hsub
              · exact hne h
              · exact ih idx hidx (Nat.le_of_lt hidx_len) (Nat.le_of_lt (lt_of_lt_of_le hidx hle)) l hl hgv.1 p hsub
          | addRight _ _ l r hg hr =>
              rw [hg] at hgv; simp only [MonoAlgGate.valid, Bool.and_eq_true] at hgv
              rcases hmem with ⟨h, _⟩ | hsub
              · exact hne h
              · exact ih idx hidx (Nat.le_of_lt hidx_len) (Nat.le_of_lt (lt_of_lt_of_le hidx hle)) r hr hgv.2 p hsub
          | mul _ _ l r hg hl hr =>
              rw [hg] at hgv; simp only [MonoAlgGate.valid, Bool.and_eq_true] at hgv
              rcases hmem with ⟨h, _⟩ | hsub | hsub
              · exact hne h
              · exact ih idx hidx (Nat.le_of_lt hidx_len) (Nat.le_of_lt (lt_of_lt_of_le hidx hle)) l hl hgv.1 p hsub
              · exact ih idx hidx (Nat.le_of_lt hidx_len) (Nat.le_of_lt (lt_of_lt_of_le hidx hle)) r hr hgv.2 p hsub

private theorem parseTree_subst_factor {N : Nat} (C : MonotoneAlgCirc N) (hWF : C.WellFormed)
    (u : Nat) :
    ∀ (bound : Nat), bound ≤ C.gates.length →
      ∀ (w : MonoAlgWire N) (T : ParseTree C w), w.valid bound = true →
      ∃ (m' : Monomial (N + 1)) (ps : List (Monomial N)),
        (∀ p ∈ ps, p ∈ ((MonoAlgWire.gate u).formalPoly (formalPolyMonoGates C.gates [])).supp) ∧
        m' ∈ ((substWireWithFresh u w).formalPoly (formalPolyMonoGates (substCircWithFresh C u).gates [])).supp ∧
        m'.exp (Fin.last N) = ps.length ∧
        T.mon = restrictMonomial m' + ps.sum ∧
        (∀ p_hit : Monomial N, TreeHasGateMon u p_hit T → p_hit ∈ ps) := by
  intro bound
  induction bound using Nat.strongRecOn with
  | ind bound ih =>
      intro hbound w T hw
      let C' := substCircWithFresh C u
      cases w with
      | const c =>
          cases T with
          | const _ hc =>
              refine ⟨0, [], fun _ h => absurd h List.not_mem_nil, ?_, rfl, ?_, fun _ h => False.elim h⟩
              · simp [substWireWithFresh, MonoAlgWire.formalPoly, MonoFormalPoly.constPoly, Nat.ne_of_gt hc]
              · simp [ParseTree.mon, restrictMonomial]; rfl
      | var i =>
          cases T with
          | var _ =>
              refine ⟨Monomial.single i.castSucc, [], fun _ h => absurd h List.not_mem_nil, ?_,
                by simp [(Fin.castSucc_ne_last i).symm], ?_, fun _ h => False.elim h⟩
              · simp [substWireWithFresh, MonoAlgWire.formalPoly, MonoFormalPoly.varPoly]
              · ext j
                simp [ParseTree.mon, restrictMonomial, Monomial.single_exp]
      | gate idx =>
          have hidx : idx < bound := of_decide_eq_true hw
          have hidx_len : idx < C.gates.length := lt_of_lt_of_le hidx hbound
          by_cases hiu : idx = u
          · subst hiu
            refine ⟨Monomial.single (Fin.last N), [T.mon], fun p hp => ?_, ?_, by simp, ?_, ?_⟩
            · rw [List.mem_singleton.mp hp]
              exact parseTree_mem_supp C hWF T
            · simp [substWireWithFresh, MonoAlgWire.formalPoly, MonoFormalPoly.varPoly]
            · ext j
              simp [restrictMonomial, Monomial.single_exp, Fin.castSucc_ne_last]
            · intro p_hit hmem
              have hgv := hWF.2 idx hidx_len
              cases T with
              | addLeft _ _ l r hg hl =>
                  rw [hg] at hgv; simp only [MonoAlgGate.valid, Bool.and_eq_true] at hgv
                  rcases hmem with ⟨_, hmon⟩ | hsub
                  · simp [ParseTree.mon, hmon]
                  · exact False.elim (not_treeHasGateMon_of_valid_le C hWF idx idx
                      (Nat.le_of_lt hidx_len) (le_refl _) l hl hgv.1 p_hit hsub)
              | addRight _ _ l r hg hr =>
                  rw [hg] at hgv; simp only [MonoAlgGate.valid, Bool.and_eq_true] at hgv
                  rcases hmem with ⟨_, hmon⟩ | hsub
                  · simp [ParseTree.mon, hmon]
                  · exact False.elim (not_treeHasGateMon_of_valid_le C hWF idx idx
                      (Nat.le_of_lt hidx_len) (le_refl _) r hr hgv.2 p_hit hsub)
              | mul _ _ l r hg hl hr =>
                  rw [hg] at hgv; simp only [MonoAlgGate.valid, Bool.and_eq_true] at hgv
                  rcases hmem with ⟨_, hmon⟩ | hsub | hsub
                  · simp [ParseTree.mon, hmon]
                  · exact False.elim (not_treeHasGateMon_of_valid_le C hWF idx idx
                      (Nat.le_of_lt hidx_len) (le_refl _) l hl hgv.1 p_hit hsub)
                  · exact False.elim (not_treeHasGateMon_of_valid_le C hWF idx idx
                      (Nat.le_of_lt hidx_len) (le_refl _) r hr hgv.2 p_hit hsub)
          · have hC'_WF : C'.WellFormed := by
              refine ⟨?_, fun j hj => ?_⟩
              · have hv : C.output.valid C.gates.length = true := hWF.1
                change (substWireWithFresh u C.output).valid (C.gates.map (substGateWithFresh u)).length = true
                rw [List.length_map]
                cases hout : C.output with
                | const _ | var _ => rfl
                | gate t =>
                    rw [hout] at hv
                    simp only [substWireWithFresh]
                    split_ifs
                    · simp [MonoAlgWire.valid]
                    · simpa [MonoAlgWire.valid] using hv
              · dsimp only [C', substCircWithFresh] at hj ⊢
                rw [List.length_map] at hj
                rw [List.getElem_map]
                have hgv := hWF.2 j hj
                have hv_wire : ∀ wire : MonoAlgWire N, wire.valid j = true →
                    (substWireWithFresh u wire).valid j = true := by
                  intro wire hwire
                  cases wire with
                  | const _ | var _ => rfl
                  | gate t =>
                      simp only [substWireWithFresh]
                      split_ifs
                      · simp [MonoAlgWire.valid]
                      · simpa [MonoAlgWire.valid] using hwire
                cases hg : C.gates[j] with
                | add l r =>
                    rw [hg] at hgv
                    simp only [MonoAlgGate.valid, Bool.and_eq_true] at hgv
                    simp [substGateWithFresh, MonoAlgGate.valid, hv_wire l hgv.1, hv_wire r hgv.2]
                | mul l r =>
                    rw [hg] at hgv
                    simp only [MonoAlgGate.valid, Bool.and_eq_true] at hgv
                    simp [substGateWithFresh, MonoAlgGate.valid, hv_wire l hgv.1, hv_wire r hgv.2]
            have hidx_len' : idx < C'.gates.length := by simp [C', substCircWithFresh, hidx_len]
            have hgate_unfold := gate_formalPoly_unfold C' hC'_WF hidx_len'
            have hC'idx : C'.gates[idx] = substGateWithFresh u C.gates[idx] := by
              simp [C', substCircWithFresh]
            dsimp only [C'] at hgate_unfold hC'idx
            cases T with
            | addLeft _ _ l r hg Tl =>
                have hgv := hWF.2 idx hidx_len
                rw [hg] at hgv
                simp only [MonoAlgGate.valid, Bool.and_eq_true] at hgv
                obtain ⟨m', ps, hps, hm', hexp, hmon, hmem_ih⟩ :=
                  ih idx hidx (Nat.le_of_lt hidx_len) l Tl hgv.1
                refine ⟨m', ps, hps, ?_, hexp, hmon, fun p_hit hmem => ?_⟩
                · simp only [substWireWithFresh, hiu, ↓reduceIte]
                  rw [hgate_unfold, hC'idx, hg]
                  exact Finset.mem_union_left _ hm'
                · rcases hmem with ⟨h, _⟩ | hsub
                  · exact False.elim (hiu h)
                  · exact hmem_ih p_hit hsub
            | addRight _ _ l r hg Tr =>
                have hgv := hWF.2 idx hidx_len
                rw [hg] at hgv
                simp only [MonoAlgGate.valid, Bool.and_eq_true] at hgv
                obtain ⟨m', ps, hps, hm', hexp, hmon, hmem_ih⟩ :=
                  ih idx hidx (Nat.le_of_lt hidx_len) r Tr hgv.2
                refine ⟨m', ps, hps, ?_, hexp, hmon, fun p_hit hmem => ?_⟩
                · simp only [substWireWithFresh, hiu, ↓reduceIte]
                  rw [hgate_unfold, hC'idx, hg]
                  exact Finset.mem_union_right _ hm'
                · rcases hmem with ⟨h, _⟩ | hsub
                  · exact False.elim (hiu h)
                  · exact hmem_ih p_hit hsub
            | mul _ _ l r hg Tl Tr =>
                have hgv := hWF.2 idx hidx_len
                rw [hg] at hgv
                simp only [MonoAlgGate.valid, Bool.and_eq_true] at hgv
                obtain ⟨m₁, ps₁, hps₁, hm₁, hexp₁, hmon₁, hmem₁⟩ :=
                  ih idx hidx (Nat.le_of_lt hidx_len) l Tl hgv.1
                obtain ⟨m₂, ps₂, hps₂, hm₂, hexp₂, hmon₂, hmem₂⟩ :=
                  ih idx hidx (Nat.le_of_lt hidx_len) r Tr hgv.2
                refine ⟨m₁ + m₂, ps₁ ++ ps₂, ?_, ?_, ?_, ?_, fun p_hit hmem => ?_⟩
                · intro p hp
                  rcases List.mem_append.mp hp with h | h
                  · exact hps₁ p h
                  · exact hps₂ p h
                · simp only [substWireWithFresh, hiu, ↓reduceIte]
                  rw [hgate_unfold, hC'idx, hg]
                  exact mem_minkowskiSum.mpr ⟨m₁, hm₁, m₂, hm₂, rfl⟩
                · simp [hexp₁, hexp₂]
                · simp only [ParseTree.mon, hmon₁, hmon₂, List.sum_append]
                  ext j
                  simp only [Monomial.add_exp, restrictMonomial]
                  omega
                · rcases hmem with ⟨h, _⟩ | hsub | hsub
                  · exact False.elim (hiu h)
                  · exact List.mem_append_left _ (hmem₁ p_hit hsub)
                  · exact List.mem_append_right _ (hmem₂ p_hit hsub)

private theorem list_extract_mem {N : Nat} (p : Monomial N) :
    ∀ (ps : List (Monomial N)), p ∈ ps →
      ∃ ps_rest : List (Monomial N),
        (∀ x ∈ ps_rest, x ∈ ps) ∧
        ps.length = ps_rest.length + 1 ∧
        ps.sum = p + ps_rest.sum
  | [], h => by cases h
  | a :: as, h => by
      rcases List.mem_cons.mp h with rfl | has
      · exact ⟨as, fun x hx => List.mem_cons_of_mem _ hx, rfl, rfl⟩
      · obtain ⟨rest, hsub, hlen, hsum⟩ := list_extract_mem p as has
        refine ⟨a :: rest, fun x hx => ?_, by simp [hlen], ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hrx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub x hrx)
        · simp [List.sum_cons, hsum, add_left_comm]

private theorem sum_fin_getElem {N : Nat} :
    ∀ (l : List (Monomial N)), (∑ j : Fin l.length, l[j.1]) = l.sum
  | [] => by simp
  | a :: as => by
      dsimp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp [sum_fin_getElem as]

private theorem sum_fin_cast_getElem {N : Nat} (l : List (Monomial N)) :
    ∀ (k : Nat) (hk : k = l.length), (∑ j : Fin k, l[j.1]'(hk ▸ j.2)) = l.sum
  | _, rfl => sum_fin_getElem l

private theorem divYPoly_subst_mem {N : Nat}
    {P : MonoFormalPoly N} {M : MonoFormalPoly (N + 1)}
    (hP : P.Valid) (hM : M.Valid) {p_hit : Monomial N}
    {m' : Monomial (N + 1)} {ps : List (Monomial N)}
    (hm' : m' ∈ M.supp) (hps : ∀ p ∈ ps, p ∈ P.supp)
    (hexp : m'.exp (Fin.last N) = ps.length) (hp_mem : p_hit ∈ ps) :
    ∃ q_tail ∈ (substPolyEval P (divYPoly M)).supp,
      restrictMonomial m' + ps.sum = p_hit + q_tail := by
  obtain ⟨ps_rest, hrest_mem, hlen, hsum⟩ := list_extract_mem p_hit ps hp_mem
  have hm_pos : 0 < m'.exp (Fin.last N) := by omega
  let m'' : Monomial (N + 1) :=
    ⟨fun i => if i = Fin.last N then m'.exp i - 1 else m'.exp i⟩
  have hm''_supp : m'' ∈ (divYPoly M).supp :=
    Finset.mem_image.mpr ⟨m', Finset.mem_filter.mpr ⟨hm', hm_pos⟩, rfl⟩
  have hm''_exp : m''.exp (Fin.last N) = ps_rest.length := by
    simp only [m'', ↓reduceIte]; omega
  have hm''_rest : restrictMonomial m'' = restrictMonomial m' := by
    ext i
    simp [restrictMonomial, m'', Fin.castSucc_ne_last]
  have hdiv_valid : (divYPoly M).Valid := divYPoly_valid hM
  refine ⟨restrictMonomial m' + ps_rest.sum, ?_, ?_⟩
  · rw [mem_substPolyEval_supp hP hdiv_valid]
    refine ⟨m'', hm''_supp, fun j => ps_rest[j.1]'(hm''_exp ▸ j.2), ?_, ?_⟩
    · intro j
      exact hps _ (hrest_mem _ (List.getElem_mem _))
    · rw [hm''_rest]
      congr 1
      exact (sum_fin_cast_getElem ps_rest (m''.exp (Fin.last N)) hm''_exp).symm
  · rw [hsum, add_left_comm]

private theorem claim11_find_tree_node_wf {N : Nat} {C : MonotoneAlgCirc N} (hWF : C.WellFormed) :
    ∀ {w : MonoAlgWire N} (T : ParseTree C w) {m : Nat},
      2 ≤ m → (2 * m) / 3 < monLen T.mon →
      if m = 2 then
        ∃ (idx : Nat) (_ : idx < C.gates.length) (l r : MonoAlgWire N) (p q₀ : Monomial N),
          C.gates[idx] = .mul l r ∧
          p ∈ (l.formalPoly (formalPolyMonoGates C.gates [])).supp ∧
          q₀ ∈ (r.formalPoly (formalPolyMonoGates C.gates [])).supp ∧
          monLen p = 1 ∧ TreeHasGateMon idx (p + q₀) T
      else
        ∃ (u : Nat) (_ : u < C.gates.length) (p : Monomial N),
          m / 3 < monLen p ∧ monLen p ≤ (2 * m) / 3 ∧
          p ∈ ((MonoAlgWire.gate u).formalPoly (formalPolyMonoGates C.gates [])).supp ∧
          TreeHasGateMon u p T := by
  intro w T m hm hgt
  by_cases hm2 : m = 2
  · simp only [hm2, ↓reduceIte]
    rw [hm2] at hgt
    norm_num at hgt
    induction T with
    | const _ _ => simp [ParseTree.mon] at hgt
    | var _ => simp [ParseTree.mon] at hgt
    | addLeft idx hi l r hg hl ih =>
        obtain ⟨u, hu, l', r', p, q₀, hgu, hp, hq₀, hlen, htree⟩ := ih hgt
        exact ⟨u, hu, l', r', p, q₀, hgu, hp, hq₀, hlen, Or.inr htree⟩
    | addRight idx hi l r hg hr ih =>
        obtain ⟨u, hu, l', r', p, q₀, hgu, hp, hq₀, hlen, htree⟩ := ih hgt
        exact ⟨u, hu, l', r', p, q₀, hgu, hp, hq₀, hlen, Or.inr htree⟩
    | mul idx hi l r hg hl hr ihl ihr =>
        by_cases hhl : 1 < monLen hl.mon
        · obtain ⟨u, hu, l', r', p, q₀, hgu, hp, hq₀, hlen, htree⟩ := ihl hhl
          exact ⟨u, hu, l', r', p, q₀, hgu, hp, hq₀, hlen, Or.inr (Or.inl htree)⟩
        · by_cases hhr : 1 < monLen hr.mon
          · obtain ⟨u, hu, l', r', p, q₀, hgu, hp, hq₀, hlen, htree⟩ := ihr hhr
            exact ⟨u, hu, l', r', p, q₀, hgu, hp, hq₀, hlen, Or.inr (Or.inr htree)⟩
          · have hsub := monLen_add_le hl.mon hr.mon
            change 1 < monLen (hl.mon + hr.mon) at hgt
            have hl1 : monLen hl.mon = 1 := by omega
            exact ⟨idx, hi, l, r, hl.mon, hr.mon, hg,
              parseTree_mem_supp C hWF hl, parseTree_mem_supp C hWF hr,
              hl1, Or.inl ⟨rfl, rfl⟩⟩
  · simp only [hm2, ↓reduceIte]
    have hm3 : 3 ≤ m := by omega
    induction T with
    | const _ _ => simp [ParseTree.mon] at hgt
    | var _ => simp [ParseTree.mon] at hgt; omega
    | addLeft idx hi l r hg hl ih =>
        obtain ⟨u, hu, p, hlo, hhi, hp, htree⟩ := ih hgt
        exact ⟨u, hu, p, hlo, hhi, hp, Or.inr htree⟩
    | addRight idx hi l r hg hr ih =>
        obtain ⟨u, hu, p, hlo, hhi, hp, htree⟩ := ih hgt
        exact ⟨u, hu, p, hlo, hhi, hp, Or.inr htree⟩
    | mul idx hi l r hg hl hr ihl ihr =>
        by_cases hhl : (2 * m) / 3 < monLen hl.mon
        · obtain ⟨u, hu, p, hlo, hhi, hp, htree⟩ := ihl hhl
          exact ⟨u, hu, p, hlo, hhi, hp, Or.inr (Or.inl htree)⟩
        · by_cases hhr : (2 * m) / 3 < monLen hr.mon
          · obtain ⟨u, hu, p, hlo, hhi, hp, htree⟩ := ihr hhr
            exact ⟨u, hu, p, hlo, hhi, hp, Or.inr (Or.inr htree)⟩
          · have hsub := monLen_add_le hl.mon hr.mon
            change (2 * m) / 3 < monLen (hl.mon + hr.mon) at hgt
            have hle_l : monLen hl.mon ≤ (2 * m) / 3 := Nat.le_of_not_gt hhl
            have hle_r : monLen hr.mon ≤ (2 * m) / 3 := Nat.le_of_not_gt hhr
            by_cases hl_gt : m / 3 < monLen hl.mon
            · cases hl with
              | const _ _ => simp [ParseTree.mon] at hl_gt
              | var _ => simp [ParseTree.mon] at hl_gt; omega
              | addLeft u hu l' r' hg' hl' =>
                  exact ⟨u, hu, hl'.mon, hl_gt, hle_l,
                    parseTree_mem_supp C hWF (.addLeft u hu l' r' hg' hl'),
                    Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩
              | addRight u hu l' r' hg' hr' =>
                  exact ⟨u, hu, hr'.mon, hl_gt, hle_l,
                    parseTree_mem_supp C hWF (.addRight u hu l' r' hg' hr'),
                    Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩
              | mul u hu l' r' hg' hl' hr' =>
                  exact ⟨u, hu, hl'.mon + hr'.mon, hl_gt, hle_l,
                    parseTree_mem_supp C hWF (.mul u hu l' r' hg' hl' hr'),
                    Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩
            · have hr_gt : m / 3 < monLen hr.mon := by omega
              cases hr with
              | const _ _ => simp [ParseTree.mon] at hr_gt
              | var _ => simp [ParseTree.mon] at hr_gt; omega
              | addLeft u hu l' r' hg' hl' =>
                  exact ⟨u, hu, hl'.mon, hr_gt, hle_r,
                    parseTree_mem_supp C hWF (.addLeft u hu l' r' hg' hl'),
                    Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
              | addRight u hu l' r' hg' hr' =>
                  exact ⟨u, hu, hr'.mon, hr_gt, hle_r,
                    parseTree_mem_supp C hWF (.addRight u hu l' r' hg' hr'),
                    Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
              | mul u hu l' r' hg' hl' hr' =>
                  exact ⟨u, hu, hl'.mon + hr'.mon, hr_gt, hle_r,
                    parseTree_mem_supp C hWF (.mul u hu l' r' hg' hl' hr'),
                    Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

/-- Candidate `(P_idx, Q_idx)` factor pairs generated at each gate `idx < C.size` for `Lemma 6`. -/
noncomputable def balancedFactorPairs {N : Nat} (C : MonotoneAlgCirc N) (m : Nat) :
    List (MonoFormalPoly N × MonoFormalPoly N) :=
  (List.finRange C.size).map fun idx =>
    let P_gate : MonoFormalPoly N :=
      (MonoAlgWire.gate idx.1).formalPoly (formalPolyMonoGates C.gates [])
    let M_idx : MonoFormalPoly (N + 1) := (substCircWithFresh C idx.1).formalPoly
    let Q_tail : MonoFormalPoly N := substPolyEval P_gate (divYPoly M_idx)
    if m = 2 then
      match (C.gates[idx.1]? : Option (MonoAlgGate N)) with
      | some (MonoAlgGate.mul l r) =>
          (l.formalPoly (formalPolyMonoGates C.gates []),
            MonoFormalPoly.mulPoly (r.formalPoly (formalPolyMonoGates C.gates [])) Q_tail)
      | _ => (P_gate, Q_tail)
    else
      (P_gate, Q_tail)

/-- **Lemma 6 (`lemma6_balanced_decomposition`, Jukna16):**
For any well-formed circuit `C` and threshold `m ≥ 2`, `pairs := balancedFactorPairs C m` satisfies:
- `pairs.length ≤ C.size`,
- for every `(P, Q) ∈ pairs`, `setJoin (polySup P) (polySup Q) ⊆ polySup C.formalPoly`, and
- every `s ∈ polySup C.formalPoly` of size `|s| ≥ m` appears `m`-balanced in some `(P, Q) ∈ pairs`. -/
theorem lemma6_balanced_decomposition {N : Nat} (C : MonotoneAlgCirc N) (hWF : C.WellFormed)
    {m : Nat} (hm : 2 ≤ m) :
    let pairs := balancedFactorPairs C m
    pairs.length ≤ C.size ∧
    (∀ pq ∈ pairs, setJoin (polySup pq.1) (polySup pq.2) ⊆ polySup C.formalPoly) ∧
    (∀ s ∈ polySup C.formalPoly, m ≤ s.card →
      ∃ pq ∈ pairs, AppearsBalancedIn m pq.1 pq.2 s) := by
  intro pairs
  refine ⟨?_, ?_, ?_⟩
  · simp [pairs, balancedFactorPairs]
  · intro pq hpq u hu
    simp only [pairs, balancedFactorPairs, List.mem_map, List.mem_finRange, true_and] at hpq
    obtain ⟨idx, rfl⟩ := hpq
    let P_gate : MonoFormalPoly N :=
      (MonoAlgWire.gate idx.1).formalPoly (formalPolyMonoGates C.gates [])
    let M_idx : MonoFormalPoly (N + 1) := (substCircWithFresh C idx.1).formalPoly
    let Q_tail : MonoFormalPoly N := substPolyEval P_gate (divYPoly M_idx)
    have hcl := claim12_gate_factorization C hWF idx.1
    dsimp only at hcl
    obtain ⟨_, _, _, _, hsupp_eq⟩ := hcl
    have hsub_gate : setJoin (polySup P_gate) (polySup Q_tail) ⊆ polySup C.formalPoly := by
      rw [← polySup_mulPoly]
      unfold polySup
      rw [hsupp_eq]
      simp only [MonoFormalPoly.addPoly, Finset.image_union]
      exact Finset.subset_union_left
    by_cases hm2 : m = 2
    · simp only [hm2, ↓reduceIte] at hu
      cases hg : C.gates[idx.1]? with
      | none =>
          have hlt : idx.1 < C.gates.length := idx.2
          simp [List.getElem?_eq_getElem hlt] at hg
      | some g =>
          cases g with
          | add l r =>
              simp only [hg] at hu
              exact hsub_gate hu
          | mul l r =>
              simp only [hg] at hu
              obtain ⟨ua, hua, ub, hub, rfl⟩ := mem_setJoin.mp hu
              rw [polySup_mulPoly] at hub
              obtain ⟨ub₀, hub₀, ut, hut, rfl⟩ := mem_setJoin.mp hub
              obtain ⟨ma, hma, rfl⟩ := mem_polySup.mp hua
              obtain ⟨mr, hmr, rfl⟩ := mem_polySup.mp hub₀
              obtain ⟨mt, hmt, rfl⟩ := mem_polySup.mp hut
              have hm_gate : ma + mr ∈ P_gate.supp := by
                have hhi : idx.1 < C.gates.length := idx.2
                have hgt : C.gates[idx.1] = .mul l r := by
                  have := List.getElem?_eq_getElem hhi
                  rw [this] at hg
                  exact Option.some.inj hg
                change ma + mr ∈ ((MonoAlgWire.gate idx.1).formalPoly
                  (formalPolyMonoGates C.gates [])).supp
                rw [gate_formalPoly_unfold C hWF hhi, hgt]
                exact mem_minkowskiSum.mpr ⟨ma, hma, mr, hmr, rfl⟩
              have hjoin : varSupport (ma + mr) ∪ varSupport mt ∈
                  setJoin (polySup P_gate) (polySup Q_tail) :=
                mem_setJoin.mpr ⟨varSupport (ma + mr), mem_polySup.mpr ⟨_, hm_gate, rfl⟩,
                  varSupport mt, mem_polySup.mpr ⟨_, hmt, rfl⟩, rfl⟩
              have hmem := hsub_gate hjoin
              rw [varSupport_add, Finset.union_assoc] at hmem
              exact hmem
    · simp only [hm2, ↓reduceIte] at hu
      exact hsub_gate hu
  · intro s hs hcard
    obtain ⟨m₀, hm₀_supp, rfl⟩ := mem_polySup.mp hs
    change m₀ ∈ C.formalPoly.supp at hm₀_supp
    change m₀ ∈ (C.output.formalPoly (formalPolyMonoGates C.gates [])).supp at hm₀_supp
    obtain ⟨T, hT⟩ := exists_parseTree_of_mem_supp C hWF C.gates.length (le_refl _)
      C.output hWF.1 m₀ hm₀_supp
    have hm_len : m ≤ monLen T.mon := by
      unfold monLen
      rw [hT]
      exact hcard
    have hgt : (2 * m) / 3 < monLen T.mon := by omega
    have hfind := claim11_find_tree_node_wf hWF T hm hgt
    by_cases hm2 : m = 2
    · simp only [hm2, ↓reduceIte] at hfind
      obtain ⟨idx, hi, l, r, p, q₀, hg, hp, hq₀, hlen, htree⟩ := hfind
      let idxFin : Fin C.size := ⟨idx, hi⟩
      let P_gate : MonoFormalPoly N :=
        (MonoAlgWire.gate idx).formalPoly (formalPolyMonoGates C.gates [])
      let M_idx : MonoFormalPoly (N + 1) := (substCircWithFresh C idx).formalPoly
      let Q_tail : MonoFormalPoly N := substPolyEval P_gate (divYPoly M_idx)
      let P_idx : MonoFormalPoly N := l.formalPoly (formalPolyMonoGates C.gates [])
      let Q_idx : MonoFormalPoly N :=
        MonoFormalPoly.mulPoly (r.formalPoly (formalPolyMonoGates C.gates [])) Q_tail
      have hpair_mem : (P_idx, Q_idx) ∈ pairs := by
        simp only [pairs, balancedFactorPairs, List.mem_map, List.mem_finRange, true_and]
        refine ⟨idxFin, ?_⟩
        rw [List.getElem?_eq_getElem hi, hg]
        simp [idxFin, hm2, P_idx, Q_idx, P_gate, M_idx, Q_tail]
      refine ⟨(P_idx, Q_idx), hpair_mem, ?_⟩
      obtain ⟨m', ps, hps, hm', hexp, hmon, hmem_ps⟩ :=
        parseTree_subst_factor C hWF idx C.gates.length (le_refl _) C.output T hWF.1
      have hP_valid : P_gate.Valid := fun z =>
        mem_monomialSupport_iff_coeff_pos ⟨C.gates, .gate idx⟩ z
      have hM_valid : M_idx.Valid := fun z =>
        mem_monomialSupport_iff_coeff_pos (substCircWithFresh C idx) z
      have hp_hit : p + q₀ ∈ ps := hmem_ps (p + q₀) htree
      change m' ∈ M_idx.supp at hm'
      obtain ⟨q_tail, hq_tail, hsum_eq⟩ := divYPoly_subst_mem hP_valid hM_valid hm' hps hexp hp_hit
      have hq₀_tail : q₀ + q_tail ∈ Q_idx.supp :=
        mem_minkowskiSum.mpr ⟨q₀, hq₀, q_tail, hq_tail, rfl⟩
      refine ⟨varSupport p, mem_polySup.mpr ⟨p, hp, rfl⟩,
        varSupport (q₀ + q_tail), mem_polySup.mpr ⟨q₀ + q_tail, hq₀_tail, rfl⟩, ?_, ?_, ?_⟩
      · rw [← varSupport_add, ← hT, hmon, hsum_eq, add_assoc]
      · rw [hm2]; change 0 < monLen p; omega
      · rw [hm2]; change monLen p ≤ 1; omega
    · simp only [hm2, ↓reduceIte] at hfind
      obtain ⟨u, hu, p, hlo, hhi, hp, htree⟩ := hfind
      let idxFin : Fin C.size := ⟨u, hu⟩
      let P_idx : MonoFormalPoly N :=
        (MonoAlgWire.gate u).formalPoly (formalPolyMonoGates C.gates [])
      let M_idx : MonoFormalPoly (N + 1) := (substCircWithFresh C u).formalPoly
      let Q_idx : MonoFormalPoly N := substPolyEval P_idx (divYPoly M_idx)
      have hpair_mem : (P_idx, Q_idx) ∈ pairs := by
        simp only [pairs, balancedFactorPairs, List.mem_map, List.mem_finRange, true_and]
        exact ⟨idxFin, by simp [idxFin, hm2, P_idx, M_idx, Q_idx]⟩
      refine ⟨(P_idx, Q_idx), hpair_mem, ?_⟩
      obtain ⟨m', ps, hps, hm', hexp, hmon, hmem_ps⟩ :=
        parseTree_subst_factor C hWF u C.gates.length (le_refl _) C.output T hWF.1
      have hP_valid : P_idx.Valid := fun z =>
        mem_monomialSupport_iff_coeff_pos ⟨C.gates, .gate u⟩ z
      have hM_valid : M_idx.Valid := fun z =>
        mem_monomialSupport_iff_coeff_pos (substCircWithFresh C u) z
      have hp_hit : p ∈ ps := hmem_ps p htree
      change m' ∈ M_idx.supp at hm'
      obtain ⟨q_tail, hq_tail, hsum_eq⟩ := divYPoly_subst_mem hP_valid hM_valid hm' hps hexp hp_hit
      refine ⟨varSupport p, mem_polySup.mpr ⟨p, hp, rfl⟩,
        varSupport q_tail, mem_polySup.mpr ⟨q_tail, hq_tail, rfl⟩, ?_, hlo, hhi⟩
      rw [← varSupport_add, ← hT, hmon, hsum_eq]

/-- **Lemma 6 (Counting-Circuit Form, `lemma6_counting_decomposition`):**
For any optimal counting circuit `C` of size `s = countingComplexity P` matching `P` on `{0, 1}^N`,
the `balancedFactorPairs C m` decomposition yields `≤ s` pairs whose `setJoin`s lie inside `polySup P`
and cover every monomial of `P` of length `≥ m` in an `m`-balanced way. -/
theorem lemma6_counting_decomposition {N : Nat} {C : MonotoneAlgCirc N} {P : MonoFormalPoly N}
    (hWF : C.WellFormed) (hcnt : CountsPoly C P) (hP : P.Valid)
    {m : Nat} (hm : 2 ≤ m) :
    let pairs := balancedFactorPairs C m
    pairs.length ≤ C.size ∧
    (∀ pq ∈ pairs, setJoin (polySup pq.1) (polySup pq.2) ⊆ polySup P) ∧
    (∀ s ∈ polySup P, m ≤ s.card →
      ∃ pq ∈ pairs, AppearsBalancedIn m pq.1 pq.2 s) := by
  have hsup := lemma5_counting_sup_eq hP hcnt
  have hdec := lemma6_balanced_decomposition C hWF hm
  refine ⟨hdec.1, ?_, ?_⟩
  · intro pq hpq
    rw [← hsup]
    exact hdec.2.1 pq hpq
  · intro s hs hcard
    rw [← hsup] at hs
    exact hdec.2.2 s hs hcard

/-- **Lemma 6(i) (`lemma6_part1_balanced_support_union`, Jukna16):**
When every monomial in `P` has length `≥ m ≥ 2` and `CountsPoly C P`, `polySup P` is covered by the
`setJoin (polySup P_i) (polySup Q_i)` supports of at most `C.size` `m`-balanced factor pairs. -/
theorem lemma6_part1_balanced_support_union {N : Nat} {C : MonotoneAlgCirc N}
    {P : MonoFormalPoly N} (hWF : C.WellFormed) (hcnt : CountsPoly C P) (hP : P.Valid)
    {m : Nat} (hm : 2 ≤ m) (hmin : ∀ s ∈ polySup P, m ≤ s.card) :
    let pairs := balancedFactorPairs C m
    pairs.length ≤ C.size ∧
    (∀ pq ∈ pairs, setJoin (polySup pq.1) (polySup pq.2) ⊆ polySup P) ∧
    (∀ s ∈ polySup P, ∃ pq ∈ pairs,
      s ∈ setJoin (polySup pq.1) (polySup pq.2) ∧ AppearsBalancedIn m pq.1 pq.2 s) := by
  have hdec := lemma6_counting_decomposition hWF hcnt hP hm
  refine ⟨hdec.1, hdec.2.1, fun s hs => ?_⟩
  obtain ⟨pq, hpq, a, ha, b, hb, rfl, hlo, hhi⟩ := hdec.2.2 s hs (hmin s hs)
  exact ⟨pq, hpq, mem_setJoin.mpr ⟨a, ha, b, hb, rfl⟩, ⟨a, ha, b, hb, rfl, hlo, hhi⟩⟩

/-- Combinatorial `r`-th degree `#_r(A)` of a set family `A`: maximum number of sets in `A`
containing any `r`-element subset `b`. -/
def hashDeg {N : Nat} (r : Nat) (A : Finset (Finset (Fin N))) : Nat :=
  (Finset.univ.filter (fun b : Finset (Fin N) => b.card = r)).sup
    (fun b => (A.filter (fun a => b ⊆ a)).card)

/-- Bound by `#_r(A)` for any subset `s` of size `≥ r`. -/
theorem card_filter_superset_le_hashDeg {N : Nat} {r : Nat} {A : Finset (Finset (Fin N))}
    {s : Finset (Fin N)} (hs : r ≤ s.card) :
    (A.filter (fun a => s ⊆ a)).card ≤ hashDeg r A := by
  obtain ⟨b, hbs, hbcard⟩ := Finset.exists_subset_card_eq hs
  have hsub : A.filter (fun a => s ⊆ a) ⊆ A.filter (fun a => b ⊆ a) := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, Finset.Subset.trans hbs ha.2⟩
  have hbmem : b ∈ Finset.univ.filter (fun b' : Finset (Fin N) => b'.card = r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbcard⟩
  exact le_trans (Finset.card_le_card hsub)
    (Finset.le_sup (f := fun b' => (A.filter (fun a => b' ⊆ a)).card) hbmem)

/-- Monotonicity of `#_r(A)` under family inclusion. -/
theorem hashDeg_mono {N : Nat} (r : Nat) {A B : Finset (Finset (Fin N))} (hAB : A ⊆ B) :
    hashDeg r A ≤ hashDeg r B := by
  refine Finset.sup_le fun b hb => ?_
  have hsub : A.filter (fun a => b ⊆ a) ⊆ B.filter (fun a => b ⊆ a) := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨hAB ha.1, ha.2⟩
  exact le_trans (Finset.card_le_card hsub)
    (Finset.le_sup (f := fun b' => (B.filter (fun a => b' ⊆ a)).card) hb)

private theorem setJoin_comm {N : Nat} (B C : Finset (Finset (Fin N))) :
    setJoin B C = setJoin C B := by
  ext u
  simp only [mem_setJoin]
  exact ⟨fun ⟨b, hb, c, hc, h⟩ => ⟨c, hc, b, hb, by rw [Finset.union_comm, h]⟩,
    fun ⟨c, hc, b, hb, h⟩ => ⟨b, hb, c, hc, by rw [Finset.union_comm, h]⟩⟩

private theorem lemma13_left_witness {N : Nat} {m r : Nat}
    {A B C : Finset (Finset (Fin N))}
    (hsub : setJoin B C ⊆ A)
    (hmin : ∀ x ∈ setJoin B C, m ≤ x.card)
    (hb : ∃ b ∈ B, b.card = r) :
    (setJoin B C).card ≤ hashDeg r A * hashDeg (m - r) A := by
  obtain ⟨b, hbB, hb_card⟩ := hb
  let Ab : Finset (Finset (Fin N)) := C.image (fun c => b ∪ c)
  have hAb_sub : Ab ⊆ A.filter (fun a => b ⊆ a) := by
    intro a ha
    obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_filter.mpr
      ⟨hsub (mem_setJoin.mpr ⟨b, hbB, c, hcC, rfl⟩), Finset.subset_union_left⟩
  have hAb_card : Ab.card ≤ hashDeg r A := by
    refine le_trans (Finset.card_le_card hAb_sub) ?_
    have hbmem : b ∈ Finset.univ.filter (fun b' : Finset (Fin N) => b'.card = r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb_card⟩
    exact Finset.le_sup (f := fun b' => (A.filter (fun a => b' ⊆ a)).card) hbmem
  have hcover : setJoin B C ⊆ Ab.biUnion (fun a => A.filter (fun u => (a \ b) ⊆ u)) := by
    intro u hu
    obtain ⟨b', hb'B, c', hc'C, rfl⟩ := mem_setJoin.mp hu
    refine Finset.mem_biUnion.mpr ⟨b ∪ c', Finset.mem_image.mpr ⟨c', hc'C, rfl⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨hsub (mem_setJoin.mpr ⟨b', hb'B, c', hc'C, rfl⟩), ?_⟩
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_union] at hx
    rcases hx with ⟨hxb | hxc, hxnb⟩
    · exact False.elim (hxnb hxb)
    · exact Finset.mem_union_right _ hxc
  have hfib : ∀ a ∈ Ab, (A.filter (fun u => (a \ b) ⊆ u)).card ≤ hashDeg (m - r) A := by
    intro a ha
    obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.mp ha
    have hma : m ≤ (b ∪ c).card := hmin (b ∪ c) (mem_setJoin.mpr ⟨b, hbB, c, hcC, rfl⟩)
    have hcard_sdiff : ((b ∪ c) \ b).card + b.card = (b ∪ c).card := by
      have hunion : ((b ∪ c) \ b) ∪ b = b ∪ c :=
        Finset.sdiff_union_of_subset Finset.subset_union_left
      have hdisj : Disjoint ((b ∪ c) \ b) b := disjoint_sdiff_self_left
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hge : m - r ≤ ((b ∪ c) \ b).card := by omega
    exact card_filter_superset_le_hashDeg hge
  calc
    (setJoin B C).card
        ≤ (Ab.biUnion (fun a => A.filter (fun u => (a \ b) ⊆ u))).card :=
          Finset.card_le_card hcover
    _ ≤ ∑ a ∈ Ab, (A.filter (fun u => (a \ b) ⊆ u)).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ Ab, hashDeg (m - r) A := Finset.sum_le_sum fun a ha => hfib a ha
    _ = Ab.card * hashDeg (m - r) A := by simp
    _ ≤ hashDeg r A * hashDeg (m - r) A := Nat.mul_le_mul_right _ hAb_card

/-- **Lemma 13 (`lemma13_setJoin_card_le`, Jukna16):**
If `B * C ⊆ A`, every set in `B * C` has size at least `m`, and either `B` or `C` contains a set of
size `r`, then `|B * C| ≤ #_r(A) · #_{m-r}(A)`. -/
theorem lemma13_setJoin_card_le {N : Nat} {m r : Nat}
    {A B C : Finset (Finset (Fin N))}
    (hsub : setJoin B C ⊆ A)
    (hmin : ∀ x ∈ setJoin B C, m ≤ x.card)
    (hr : (∃ b ∈ B, b.card = r) ∨ (∃ c ∈ C, c.card = r)) :
    (setJoin B C).card ≤ hashDeg r A * hashDeg (m - r) A := by
  rcases hr with hb | hc
  · exact lemma13_left_witness hsub hmin hb
  · rw [setJoin_comm] at hsub hmin ⊢
    exact lemma13_left_witness hsub hmin hc

