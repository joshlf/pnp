/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ProjectedShiftedPartialDerivsCore
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Support-Killing Restrictions for Unrestricted Homogeneous Depth-4 Circuits

This module formalizes the random-restriction step that lets Mrinal Kumar and Shubhangi Saraf
(*SIAM J. Comput.* **46**(1):336–391, 2017, `doi:10.1137/140999335`) remove the bottom-degree
hypothesis from depth-4 lower bounds, in a deterministic counting form and in a variant built
for this formalization: every variable is first replaced by `b` copies, and a restriction keeps
exactly one copy of each variable.

1. **Circuits (Section 1).** `D4Circuit F ι` is a top sum of product gates `HGate` whose factors
   are arbitrary polynomials (the bottom `ΣΠ` layer). `size` counts product gates plus distinct
   bottom monomials (`bottomMonos`); every `ΣΠΣΠ` circuit has at least that many gates.
   `IsHomog d` asks only that every product gate computes a homogeneous polynomial of degree
   `d`: there is **no** bound on bottom degree, bottom support, or product fan-in.
2. **Normalization (Section 2).** Constant factors are absorbed into the gate coefficient and
   zero gates are deleted (`D4Circuit.normalize`). This preserves the polynomial and does not
   increase gates or bottom monomials. Afterwards every gate of a degree-`d` homogeneous
   circuit has at most `d` factors (`D4Circuit.normalize_length_le`), because total degree is
   additive over the nonzero factors.
3. **Bounded-support upper bound (Section 3).** Applying an algebra map to all bottom polynomials
   (`mapAlg`) commutes with evaluation. A circuit whose gates have at most `a` factors, each in
   `suppLe F τ`, satisfies `PSPD_{k,ℓ} ≤ #gates · nSmall a k · nShift #ι ℓ (k τ)`
   (`D4Circuit.pspdDim_le`).
4. **Copies (Section 4).** `copySum F b` substitutes `x_v ↦ ∑_{e < b} x_{(v, e)}`, and
   `collapse b ρ` keeps copy `(v, ρ v)` and zeroes the others; `optSubst (collapse b ρ)` undoes
   `copySum` exactly (`optSubst_collapse_copySum`).
5. **Averaging (Section 5).** A monomial with at least `τ` distinct variables survives at most
   `b^{#ι - τ}` of the `b^{#ι}` choices `ρ` (`card_survivors_mul_le`). By the union bound, if
   fewer than `b^τ` such monomials are given, some `ρ` kills all of them
   (`exists_killing_choice`).
6. **Main theorem (Section 6).** If a homogeneous degree-`d` circuit `Φ` computes `copySum F b f`
   and `size Φ < b^{τ+1}`, then a single collapse turns it into a circuit for `f` with at most
   `#gates Φ` gates, at most `d` factors per gate, and all factors in `suppLe F τ`. Hence
   `PSPD_{k,ℓ}(f) ≤ #gates Φ · nSmall d k · nShift #ι ℓ (k τ)` (`pspdDim_le_of_size_lt`), and
   in dichotomy form `size Φ ≥ b^{τ+1}` or
   `PSPD_{k,ℓ}(f) ≤ size Φ · nSmall d k · nShift #ι ℓ (k τ)` (`size_dichotomy`).

Scope: the paper uses independent random zeroing restrictions on the original variables; the
copy-collapsing restrictions here are a simpler deterministic substitute that keeps the
restricted target polynomial fixed.
-/

namespace PNP.KumarSarafSupportRestrictionCore

open scoped BigOperators
open MvPolynomial PNP.ProjectedShiftedPartialDerivsCore

/-! ## Section 1: Depth-4 circuits with explicit bottom monomials -/

/-- A product gate `coeff · ∏ factors` of a depth-4 `ΣΠΣΠ` circuit. Each factor is the polynomial
computed by a bottom `ΣΠ` gate; no bound is placed on its degree or on the number of factors. -/
structure HGate (F : Type) [Field F] (ι : Type) where
  -- Scalar weight of the product gate.
  coeff : F
  -- The bottom-layer polynomials multiplied by the gate.
  factors : List (MvPolynomial ι F)

/-- A depth-4 `ΣΠΣΠ` circuit: a top sum of product gates. -/
structure D4Circuit (F : Type) [Field F] (ι : Type) where
  -- The product gates summed at the output.
  gates : List (HGate F ι)

section Circuits

variable {F : Type} [Field F] {ι : Type}

/-- Polynomial computed by a product gate. -/
noncomputable def HGate.eval (G : HGate F ι) : MvPolynomial ι F :=
  C G.coeff * G.factors.prod

/-- Polynomial computed by a depth-4 circuit. -/
noncomputable def D4Circuit.eval (Φ : D4Circuit F ι) : MvPolynomial ι F :=
  (Φ.gates.map HGate.eval).sum

/-- Number of product gates (top fan-in). -/
def D4Circuit.numGates (Φ : D4Circuit F ι) : ℕ :=
  Φ.gates.length

/-- All bottom polynomials of the circuit, listed gate by gate. -/
def D4Circuit.allFactors (Φ : D4Circuit F ι) : List (MvPolynomial ι F) :=
  Φ.gates.flatMap HGate.factors

/-- The set of distinct monomials occurring in the bottom polynomials. Each of them must be
computed by its own bottom product gate in any `ΣΠΣΠ` circuit. -/
noncomputable def D4Circuit.bottomMonos [DecidableEq ι] (Φ : D4Circuit F ι) :
    Finset (ι →₀ ℕ) :=
  Φ.allFactors.foldr (fun Q s => Q.support ∪ s) ∅

/-- **Circuit size:** product gates plus distinct bottom monomials. Every `ΣΠΣΠ` circuit has at
least this many gates (a top product gate for each summand and a bottom product gate for each
distinct monomial of a bottom sum). -/
noncomputable def D4Circuit.size [DecidableEq ι] (Φ : D4Circuit F ι) : ℕ :=
  Φ.numGates + Φ.bottomMonos.card

/-- Semantic homogeneity at degree `d`: every product gate computes a homogeneous polynomial of
degree `d`. No bound is imposed on the degrees of the bottom polynomials. -/
def D4Circuit.IsHomog (Φ : D4Circuit F ι) (d : ℕ) : Prop :=
  ∀ G ∈ Φ.gates, G.eval.IsHomogeneous d

/-- Membership in a `foldr`-union of supports. -/
theorem mem_foldr_support [DecidableEq ι] (Qs : List (MvPolynomial ι F)) (μ : ι →₀ ℕ) :
    μ ∈ Qs.foldr (fun Q s => Q.support ∪ s) ∅ ↔ ∃ Q ∈ Qs, μ ∈ Q.support := by
  induction Qs with
  | nil => simp
  | cons Q Qs ih =>
      rw [List.foldr_cons, Finset.mem_union, ih]
      simp

/-- Membership in `bottomMonos`. -/
theorem D4Circuit.mem_bottomMonos [DecidableEq ι] (Φ : D4Circuit F ι) (μ : ι →₀ ℕ) :
    μ ∈ Φ.bottomMonos ↔ ∃ G ∈ Φ.gates, ∃ Q ∈ G.factors, μ ∈ Q.support := by
  rw [D4Circuit.bottomMonos, mem_foldr_support, D4Circuit.allFactors]
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨Q, ⟨G, hG, hQ⟩, hμ⟩
    exact ⟨G, hG, Q, hQ, hμ⟩
  · rintro ⟨G, hG, Q, hQ, hμ⟩
    exact ⟨Q, ⟨G, hG, hQ⟩, hμ⟩

/-- If the factor lists shrink gate by gate (as sub-lists), the bottom monomials shrink. -/
theorem D4Circuit.bottomMonos_subset_of [DecidableEq ι] {Φ Ψ : D4Circuit F ι}
    (h : ∀ G ∈ Φ.gates, ∃ G' ∈ Ψ.gates, ∀ Q ∈ G.factors, Q ∈ G'.factors) :
    Φ.bottomMonos ⊆ Ψ.bottomMonos := by
  intro μ hμ
  rw [D4Circuit.mem_bottomMonos] at hμ ⊢
  obtain ⟨G, hG, Q, hQ, hμ⟩ := hμ
  obtain ⟨G', hG', hsub⟩ := h G hG
  exact ⟨G', hG', Q, hsub Q hQ, hμ⟩

open PNP.ShiftedPartialDerivativesCore in
/-- Every depth-4 circuit `SigmaPiSigmaPi F N` of `PNP.ShiftedPartialDerivativesCore` is a
`D4Circuit` over `Fin N` with the same gates. -/
noncomputable def D4Circuit.ofSigmaPiSigmaPi {N : ℕ} (Φ : SigmaPiSigmaPi F N) :
    D4Circuit F (Fin N) where
  gates := Φ.gates.map fun G => ⟨G.coeff, G.factors⟩

open PNP.ShiftedPartialDerivativesCore in
/-- The conversion preserves the computed polynomial. -/
theorem D4Circuit.ofSigmaPiSigmaPi_eval {N : ℕ} (Φ : SigmaPiSigmaPi F N) :
    (D4Circuit.ofSigmaPiSigmaPi Φ).eval = Φ.eval := by
  simp only [D4Circuit.ofSigmaPiSigmaPi, D4Circuit.eval, SigmaPiSigmaPi.eval, List.map_map]
  rfl

open PNP.ShiftedPartialDerivativesCore in
/-- The conversion preserves the top fan-in. -/
theorem D4Circuit.ofSigmaPiSigmaPi_numGates {N : ℕ} (Φ : SigmaPiSigmaPi F N) :
    (D4Circuit.ofSigmaPiSigmaPi Φ).numGates = Φ.size := by
  simp [D4Circuit.ofSigmaPiSigmaPi, D4Circuit.numGates, SigmaPiSigmaPi.size]

open PNP.ShiftedPartialDerivativesCore in
/-- The conversion preserves semantic homogeneity. -/
theorem D4Circuit.ofSigmaPiSigmaPi_isHomog {N d : ℕ} (Φ : SigmaPiSigmaPi F N)
    (hΦ : Φ.IsHomogeneous d) : (D4Circuit.ofSigmaPiSigmaPi Φ).IsHomog d := by
  intro G hG
  obtain ⟨G₀, hG₀, rfl⟩ := List.mem_map.mp hG
  exact hΦ G₀ hG₀

end Circuits

/-! ## Section 2: Normalizing homogeneous product gates -/

section Normalize

variable {F : Type} [Field F] {ι : Type}

/-- Drop the constant factors of a gate, absorbing their values into the gate coefficient. -/
noncomputable def HGate.normalize (G : HGate F ι) : HGate F ι where
  coeff := G.coeff * ((G.factors.filter fun Q => Q.totalDegree = 0).map fun Q => Q.coeff 0).prod
  factors := G.factors.filter fun Q => Q.totalDegree ≠ 0

/-- A list of constant polynomials multiplies to the constant of the product of their values. -/
theorem prod_filter_const (Qs : List (MvPolynomial ι F)) :
    (Qs.filter fun Q => Q.totalDegree = 0).prod =
      C ((Qs.filter fun Q => Q.totalDegree = 0).map fun Q => Q.coeff 0).prod := by
  induction Qs with
  | nil => simp
  | cons Q Qs ih =>
      by_cases hQ : Q.totalDegree = 0
      · rw [List.filter_cons_of_pos (by simpa using hQ), List.prod_cons, List.map_cons,
          List.prod_cons, map_mul, ih]
        congr 1
        exact totalDegree_eq_zero_iff_eq_C.mp hQ
      · rw [List.filter_cons_of_neg (by simpa using hQ), ih]

/-- A list product splits into its constant and non-constant parts. -/
theorem prod_eq_filter_mul_filter (Qs : List (MvPolynomial ι F)) :
    Qs.prod = (Qs.filter fun Q => Q.totalDegree = 0).prod *
      (Qs.filter fun Q => Q.totalDegree ≠ 0).prod := by
  induction Qs with
  | nil => simp
  | cons Q Qs ih =>
      by_cases hQ : Q.totalDegree = 0
      · rw [List.filter_cons_of_pos (by simpa using hQ),
          List.filter_cons_of_neg (by simpa using hQ), List.prod_cons, List.prod_cons, ih]
        ring
      · rw [List.filter_cons_of_neg (by simpa using hQ),
          List.filter_cons_of_pos (by simpa using hQ), List.prod_cons, List.prod_cons, ih]
        ring

/-- Normalization preserves the computed polynomial. -/
theorem HGate.normalize_eval (G : HGate F ι) : G.normalize.eval = G.eval := by
  rw [HGate.eval, HGate.eval, HGate.normalize]
  dsimp only
  rw [map_mul, ← prod_filter_const, prod_eq_filter_mul_filter G.factors]
  ring

/-- Every factor of the normalized gate is a factor of the original gate. -/
theorem HGate.mem_normalize_factors {G : HGate F ι} {Q : MvPolynomial ι F}
    (h : Q ∈ G.normalize.factors) : Q ∈ G.factors :=
  List.mem_of_mem_filter h

/-- Total degree is additive over a list of nonzero polynomials. -/
theorem totalDegree_list_prod (Qs : List (MvPolynomial ι F)) (h : ∀ Q ∈ Qs, Q ≠ 0) :
    Qs.prod.totalDegree = (Qs.map totalDegree).sum := by
  induction Qs with
  | nil => simp
  | cons Q Qs ih =>
      have hQ := h Q List.mem_cons_self
      have hQs : ∀ Q' ∈ Qs, Q' ≠ 0 := fun Q' hQ' => h Q' (List.mem_cons_of_mem Q hQ')
      have hprod : Qs.prod ≠ 0 := List.prod_ne_zero fun h0 => hQs 0 h0 rfl
      rw [List.prod_cons, totalDegree_mul_of_isDomain hQ hprod, ih hQs, List.map_cons,
        List.sum_cons]

/-- A list of naturals that are all at least `1` has length at most its sum. -/
theorem length_le_sum_of_one_le (l : List ℕ) (h : ∀ x ∈ l, 1 ≤ x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
      rw [List.length_cons, List.sum_cons]
      have hx := h x List.mem_cons_self
      have := ih fun y hy => h y (List.mem_cons_of_mem x hy)
      omega

/-- **Homogeneous gates have at most `d` non-constant factors:** if a gate computes a nonzero
homogeneous polynomial of degree `d`, its normalization has at most `d` factors. -/
theorem HGate.normalize_length_le {G : HGate F ι} {d : ℕ} (hG : G.eval.IsHomogeneous d)
    (hne : G.eval ≠ 0) : G.normalize.factors.length ≤ d := by
  rw [← G.normalize_eval] at hG hne
  have hfac : ∀ Q ∈ G.normalize.factors, Q ≠ 0 := by
    intro Q hQ h0
    apply hne
    rw [HGate.eval, List.prod_eq_zero (h0 ▸ hQ), mul_zero]
  have hcoeff : G.normalize.coeff ≠ 0 := by
    intro h0
    apply hne
    rw [HGate.eval, h0, map_zero, zero_mul]
  have hprod : G.normalize.factors.prod ≠ 0 := List.prod_ne_zero fun h0 => hfac 0 h0 rfl
  have hdeg : G.normalize.eval.totalDegree = d := hG.totalDegree hne
  rw [HGate.eval, totalDegree_mul_of_isDomain (C_ne_zero.mpr hcoeff) hprod, totalDegree_C,
    zero_add, totalDegree_list_prod _ hfac] at hdeg
  rw [← hdeg, ← List.length_map (f := totalDegree)]
  refine length_le_sum_of_one_le _ ?_
  intro x hx
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hx
  have := (List.mem_filter.mp hQ).2
  simp only [ne_eq, decide_eq_true_eq] at this
  omega

open Classical in
/-- Normalize a circuit: delete the gates computing `0` and normalize the remaining gates. -/
noncomputable def D4Circuit.normalize (Φ : D4Circuit F ι) : D4Circuit F ι where
  gates := (Φ.gates.filter fun G => G.eval ≠ 0).map HGate.normalize

/-- Deleting zero summands does not change a list sum. -/
theorem sum_filter_ne_zero (gs : List (HGate F ι)) [DecidablePred fun G : HGate F ι => G.eval ≠ 0] :
    ((gs.filter fun G => G.eval ≠ 0).map HGate.eval).sum = (gs.map HGate.eval).sum := by
  induction gs with
  | nil => simp
  | cons G gs ih =>
      by_cases hG : G.eval = 0
      · rw [List.filter_cons_of_neg (by simpa using hG), ih, List.map_cons, List.sum_cons, hG,
          zero_add]
      · rw [List.filter_cons_of_pos (by simpa using hG), List.map_cons, List.sum_cons, ih,
          List.map_cons, List.sum_cons]

/-- Normalization preserves the computed polynomial. -/
theorem D4Circuit.normalize_eval (Φ : D4Circuit F ι) : Φ.normalize.eval = Φ.eval := by
  classical
  rw [D4Circuit.eval, D4Circuit.eval, D4Circuit.normalize, List.map_map]
  have h : (HGate.eval ∘ HGate.normalize : HGate F ι → MvPolynomial ι F) = HGate.eval :=
    funext fun G => G.normalize_eval
  rw [h]
  convert sum_filter_ne_zero Φ.gates

/-- Normalization does not increase the number of gates. -/
theorem D4Circuit.normalize_numGates_le (Φ : D4Circuit F ι) :
    Φ.normalize.numGates ≤ Φ.numGates := by
  rw [D4Circuit.numGates, D4Circuit.numGates, D4Circuit.normalize, List.length_map]
  exact List.length_filter_le _ _

/-- Normalization does not create new bottom monomials. -/
theorem D4Circuit.normalize_bottomMonos_subset [DecidableEq ι] (Φ : D4Circuit F ι) :
    Φ.normalize.bottomMonos ⊆ Φ.bottomMonos := by
  refine D4Circuit.bottomMonos_subset_of fun G hG => ?_
  rw [D4Circuit.normalize] at hG
  obtain ⟨G₀, hG₀, rfl⟩ := List.mem_map.mp hG
  exact ⟨G₀, List.mem_of_mem_filter hG₀, fun Q hQ => HGate.mem_normalize_factors hQ⟩

/-- In the normalization of a degree-`d` homogeneous circuit, every gate has at most `d`
factors. -/
theorem D4Circuit.normalize_length_le {Φ : D4Circuit F ι} {d : ℕ} (hΦ : Φ.IsHomog d) :
    ∀ G ∈ Φ.normalize.gates, G.factors.length ≤ d := by
  classical
  intro G hG
  rw [D4Circuit.normalize] at hG
  obtain ⟨G₀, hG₀, rfl⟩ := List.mem_map.mp hG
  have hmem := List.mem_filter.mp hG₀
  have hne : G₀.eval ≠ 0 := by simpa using hmem.2
  exact HGate.normalize_length_le (hΦ G₀ hmem.1) hne

end Normalize

/-! ## Section 3: Restricting circuits and the bounded-support upper bound -/

section Restrict

variable {F : Type} [Field F] {ι κ : Type}

/-- Apply an `F`-algebra map to every bottom polynomial of a circuit. -/
noncomputable def D4Circuit.mapAlg (φ : MvPolynomial κ F →ₐ[F] MvPolynomial ι F)
    (Φ : D4Circuit F κ) : D4Circuit F ι where
  gates := Φ.gates.map fun G => ⟨G.coeff, G.factors.map φ⟩

/-- An algebra map commutes with circuit evaluation. -/
theorem D4Circuit.mapAlg_eval (φ : MvPolynomial κ F →ₐ[F] MvPolynomial ι F)
    (Φ : D4Circuit F κ) : (Φ.mapAlg φ).eval = φ Φ.eval := by
  rw [D4Circuit.eval, D4Circuit.eval, D4Circuit.mapAlg, List.map_map, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun G _ => ?_
  simp only [Function.comp_apply, HGate.eval, map_mul, map_list_prod, algHom_C, algebraMap_eq]

/-- Restriction preserves the number of gates. -/
theorem D4Circuit.mapAlg_numGates (φ : MvPolynomial κ F →ₐ[F] MvPolynomial ι F)
    (Φ : D4Circuit F κ) : (Φ.mapAlg φ).numGates = Φ.numGates := by
  rw [D4Circuit.numGates, D4Circuit.numGates, D4Circuit.mapAlg, List.length_map]

/-- Gates of a restricted circuit are images of gates of the original circuit. -/
theorem D4Circuit.mem_mapAlg_gates {φ : MvPolynomial κ F →ₐ[F] MvPolynomial ι F}
    {Φ : D4Circuit F κ} {G : HGate F ι} (hG : G ∈ (Φ.mapAlg φ).gates) :
    ∃ G₀ ∈ Φ.gates, G = ⟨G₀.coeff, G₀.factors.map φ⟩ := by
  rw [D4Circuit.mapAlg] at hG
  obtain ⟨G₀, hG₀, rfl⟩ := List.mem_map.mp hG
  exact ⟨G₀, hG₀, rfl⟩

/-- **PSPD upper bound for bounded-support depth-4 circuits:** if every gate has at most `a`
factors and every factor lies in `suppLe F τ`, then
`PSPD_{k,ℓ}(Φ) ≤ #gates · nSmall a k · nShift #ι ℓ (k τ)`. No degree bound is assumed. -/
theorem D4Circuit.pspdDim_le [Fintype ι] [DecidableEq ι] (Φ : D4Circuit F ι) {a τ : ℕ}
    (hlen : ∀ G ∈ Φ.gates, G.factors.length ≤ a)
    (hsupp : ∀ G ∈ Φ.gates, ∀ Q ∈ G.factors, Q ∈ suppLe F τ) (k ℓ : ℕ) :
    pspdDim F k ℓ Φ.eval ≤
      Φ.numGates * (nSmall a k * nShift (Fintype.card ι) ℓ (k * τ)) := by
  rw [D4Circuit.eval, D4Circuit.numGates, ← List.length_map (f := HGate.eval)]
  refine pspdDim_list_sum_le_mul F k ℓ _ _ fun p hp => ?_
  obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hp
  exact pspdDim_list_prod_le F G.factors (hlen G hG) (hsupp G hG) G.coeff k ℓ

end Restrict

/-! ## Section 4: Copies and copy-collapsing restrictions -/

section Copies

variable (F : Type) [Field F] {ι : Type} [DecidableEq ι] (b : ℕ)

/-- The **copy substitution** `x_v ↦ ∑_{e < b} x_{(v, e)}`, replacing every variable by the sum of
`b` fresh copies. -/
noncomputable def copySum : MvPolynomial ι F →ₐ[F] MvPolynomial (ι × Fin b) F :=
  aeval fun v => ∑ e : Fin b, X (v, e)

/-- The **copy-collapsing restriction** attached to a choice `ρ : ι → Fin b`: keep copy
`(v, ρ v)` (renamed back to `v`) and zero out every other copy. -/
def collapse (ρ : ι → Fin b) : ι × Fin b → Option ι :=
  fun p => if ρ p.1 = p.2 then some p.1 else none

omit [DecidableEq ι] in
/-- Collapsing undoes the copy substitution: `optSubst (collapse ρ) ∘ copySum = id`. -/
theorem optSubst_collapse_copySum (ρ : ι → Fin b) (f : MvPolynomial ι F) :
    optSubst F (collapse b ρ) (copySum F b f) = f := by
  have h : (optSubst F (collapse b ρ)).comp (copySum F b) = AlgHom.id F (MvPolynomial ι F) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, copySum, aeval_X, map_sum, AlgHom.id_apply]
    simp only [optSubst, aeval_X, collapse]
    rw [Finset.sum_eq_single (ρ v)]
    · simp
    · intro e _ he
      simp [Ne.symm he]
    · intro h
      exact absurd (Finset.mem_univ _) h
  exact congrArg (fun φ : MvPolynomial ι F →ₐ[F] MvPolynomial ι F => φ f) h

end Copies

/-! ## Section 5: Averaging over copy choices -/

section Averaging

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ}

/-- The choices `ρ` under which the monomial `μ` survives the collapse. -/
def survivors (μ : ι × Fin b →₀ ℕ) : Finset (ι → Fin b) :=
  Finset.univ.filter fun ρ => ∀ v ∈ μ.support, ρ v.1 = v.2

/-- **Survival probability `≤ b^{-τ}`:** a monomial with at least `τ` variables survives at most
`b^{#ι - τ}` of the `b^{#ι}` copy choices, i.e. `#survivors · b^τ ≤ b^{#ι}`. -/
theorem card_survivors_mul_le {τ : ℕ} (hb : 1 ≤ b) (μ : ι × Fin b →₀ ℕ) (hμ : τ ≤ μ.support.card) :
    (survivors μ).card * b ^ τ ≤ b ^ Fintype.card ι := by
  by_cases hinj : Set.InjOn Prod.fst (μ.support : Set (ι × Fin b))
  · set T := μ.support.image Prod.fst
    have hT : T.card = μ.support.card := Finset.card_image_of_injOn hinj
    have hTle : T.card ≤ Fintype.card ι := Finset.card_le_univ T
    -- survivors are determined by their values off `T`
    have hcard : (survivors μ).card ≤ Fintype.card ({i // i ∉ T} → Fin b) := by
      refine Finset.card_le_card_of_injOn (fun ρ i => ρ i.1) (fun _ _ => Finset.mem_univ _) ?_
      intro ρ hρ ρ' hρ' heq
      funext i
      by_cases hi : i ∈ T
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
        rw [(Finset.mem_filter.mp hρ).2 v hv, (Finset.mem_filter.mp hρ').2 v hv]
      · exact congrFun heq ⟨i, hi⟩
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe] at hcard
    calc (survivors μ).card * b ^ τ ≤ b ^ (Fintype.card ι - T.card) * b ^ T.card :=
          Nat.mul_le_mul hcard (Nat.pow_le_pow_right hb (hT ▸ hμ))
      _ = b ^ Fintype.card ι := by rw [← pow_add, Nat.sub_add_cancel hTle]
  · have hempty : survivors μ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ρ hρ
      apply hinj
      intro v hv w hw hvw
      have h1 := (Finset.mem_filter.mp hρ).2 v hv
      have h2 := (Finset.mem_filter.mp hρ).2 w hw
      exact Prod.ext hvw (h1.symm.trans (hvw ▸ h2))
    rw [hempty, Finset.card_empty, zero_mul]
    exact Nat.zero_le _

/-- **Deterministic averaging (union bound):** if fewer than `b^τ` monomials each involve at least
`τ` variables, some copy choice `ρ` kills all of them. -/
theorem exists_killing_choice {τ : ℕ} (hb : 1 ≤ b) (bad : Finset (ι × Fin b →₀ ℕ))
    (hbad : ∀ μ ∈ bad, τ ≤ μ.support.card) (hcard : bad.card < b ^ τ) :
    ∃ ρ : ι → Fin b, ∀ μ ∈ bad, ∃ v ∈ μ.support, collapse b ρ v = none := by
  have hunion : (bad.biUnion survivors).card < Fintype.card (ι → Fin b) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    refine Nat.lt_of_mul_lt_mul_right (a := b ^ τ) ?_
    calc (bad.biUnion survivors).card * b ^ τ ≤ (∑ μ ∈ bad, (survivors μ).card) * b ^ τ :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ μ ∈ bad, (survivors μ).card * b ^ τ := Finset.sum_mul _ _ _
      _ ≤ ∑ _μ ∈ bad, b ^ Fintype.card ι :=
          Finset.sum_le_sum fun μ hμ => card_survivors_mul_le hb μ (hbad μ hμ)
      _ = bad.card * b ^ Fintype.card ι := by rw [Finset.sum_const, smul_eq_mul]
      _ < b ^ τ * b ^ Fintype.card ι := Nat.mul_lt_mul_of_pos_right hcard (Nat.pow_pos hb)
      _ = b ^ Fintype.card ι * b ^ τ := Nat.mul_comm _ _
  obtain ⟨ρ, -, hρ⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (t := Finset.univ) (s := bad.biUnion survivors) (by rw [Finset.card_univ]; exact hunion)
  refine ⟨ρ, fun μ hμ => ?_⟩
  have hns : ρ ∉ survivors μ := fun h => hρ (Finset.mem_biUnion.mpr ⟨μ, hμ, h⟩)
  rw [survivors, Finset.mem_filter] at hns
  simp only [Finset.mem_univ, true_and, not_forall] at hns
  obtain ⟨v, hv, hne⟩ := hns
  exact ⟨v, hv, by simp [collapse, hne]⟩

end Averaging

/-! ## Section 6: The unconditional upper bound for every homogeneous depth-4 circuit -/

section Main

variable {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Support-killing restriction theorem (Kumar–Saraf strategy, copy version):** let `Φ` be any
homogeneous depth-4 circuit of degree `d` over the copied variables `ι × Fin b` computing
`copySum F b f`, with **no** bound on bottom degree or bottom support. If `size Φ < b^{τ+1}`, then
some copy-collapsing restriction kills every bottom monomial with more than `τ` variables,
turns `Φ` into a circuit for `f` with at most `#gates(Φ)` gates whose factors have support
`≤ τ`, and hence
`PSPD_{k,ℓ}(f) ≤ #gates(Φ) · nSmall d k · nShift #ι ℓ (k τ)`. -/
theorem pspdDim_le_of_size_lt {b d τ : ℕ} (hb : 1 ≤ b) (Φ : D4Circuit F (ι × Fin b)) (hΦ : Φ.IsHomog d)
    (f : MvPolynomial ι F) (heval : Φ.eval = copySum F b f) (hsize : Φ.size < b ^ (τ + 1))
    (k ℓ : ℕ) :
    pspdDim F k ℓ f ≤ Φ.numGates * (nSmall d k * nShift (Fintype.card ι) ℓ (k * τ)) := by
  classical
  set Ψ := Φ.normalize
  set bad := Ψ.bottomMonos.filter fun μ => τ + 1 ≤ μ.support.card
  have hbad_card : bad.card < b ^ (τ + 1) := by
    calc bad.card ≤ Ψ.bottomMonos.card := Finset.card_filter_le _ _
      _ ≤ Φ.bottomMonos.card := Finset.card_le_card Φ.normalize_bottomMonos_subset
      _ ≤ Φ.size := Nat.le_add_left _ _
      _ < b ^ (τ + 1) := hsize
  obtain ⟨ρ, hρ⟩ := exists_killing_choice hb bad (fun μ hμ => (Finset.mem_filter.mp hμ).2)
    hbad_card
  set R := Ψ.mapAlg (optSubst F (collapse b ρ))
  have hReval : R.eval = f := by
    rw [D4Circuit.mapAlg_eval, Φ.normalize_eval, heval, optSubst_collapse_copySum]
  have hlen : ∀ G ∈ R.gates, G.factors.length ≤ d := by
    intro G hG
    obtain ⟨G₀, hG₀, rfl⟩ := D4Circuit.mem_mapAlg_gates hG
    rw [List.length_map]
    exact D4Circuit.normalize_length_le hΦ G₀ hG₀
  have hsupp : ∀ G ∈ R.gates, ∀ Q ∈ G.factors, Q ∈ suppLe F τ := by
    intro G hG Q hQ
    obtain ⟨G₀, hG₀, rfl⟩ := D4Circuit.mem_mapAlg_gates hG
    obtain ⟨Q₀, hQ₀, rfl⟩ := List.mem_map.mp hQ
    refine optSubst_mem_suppLe F _ Q₀ fun μ hμ => ?_
    by_cases hμτ : μ.support.card ≤ τ
    · exact Or.inl hμτ
    · refine Or.inr (hρ μ (Finset.mem_filter.mpr ⟨?_, by omega⟩))
      exact (Ψ.mem_bottomMonos μ).mpr ⟨G₀, hG₀, Q₀, hQ₀, hμ⟩
  calc pspdDim F k ℓ f = pspdDim F k ℓ R.eval := by rw [hReval]
    _ ≤ R.numGates * (nSmall d k * nShift (Fintype.card ι) ℓ (k * τ)) :=
        R.pspdDim_le hlen hsupp k ℓ
    _ ≤ Φ.numGates * (nSmall d k * nShift (Fintype.card ι) ℓ (k * τ)) := by
        rw [D4Circuit.mapAlg_numGates]
        exact Nat.mul_le_mul_right _ Φ.normalize_numGates_le

/-- **Dichotomy form:** every homogeneous depth-4 circuit `Φ` of degree `d` for `copySum F b f`
either has size at least `b^{τ+1}`, or satisfies
`PSPD_{k,ℓ}(f) ≤ size(Φ) · nSmall d k · nShift #ι ℓ (k τ)`. -/
theorem size_dichotomy {b d τ : ℕ} (hb : 1 ≤ b) (Φ : D4Circuit F (ι × Fin b)) (hΦ : Φ.IsHomog d)
    (f : MvPolynomial ι F) (heval : Φ.eval = copySum F b f) (k ℓ : ℕ) :
    b ^ (τ + 1) ≤ Φ.size ∨
      pspdDim F k ℓ f ≤ Φ.size * (nSmall d k * nShift (Fintype.card ι) ℓ (k * τ)) := by
  by_cases h : b ^ (τ + 1) ≤ Φ.size
  · exact Or.inl h
  · refine Or.inr ((pspdDim_le_of_size_lt (τ := τ) hb Φ hΦ f heval (by omega) k ℓ).trans ?_)
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

end Main

end PNP.KumarSarafSupportRestrictionCore
