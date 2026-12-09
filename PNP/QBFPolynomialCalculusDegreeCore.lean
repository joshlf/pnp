/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BHKS24QBFPolyCalculusPDL
import PNP.Smol93AC0pLinearAlgebraLBTheorem
import Mathlib.Basic.Complex.Basic

/-!
# Q-PC(F) Size–Degree Trade-Offs & Concrete Degree Lower Bounds (`PNP.QBFPolynomialCalculusDegreeCore`)

This module formalizes Section 4 (Theorems 6–7 and Propositions 8–18) of Olaf Beyersdorff,
Tim Hoffmann, Kaspar Kasche, and Luc Nicolas Spachmann (*Polynomial Calculus for Quantified
Boolean Logic: Lower Bounds Through Circuits and Degree*, *MFCS 2024*, LIPIcs 306, pp. 27:1–27:15,
`doi:10.4230/LIPIcs.MFCS.2024.27`), building on the `Q-PC(F) ↔ PDL(F)` equivalence in
`PNP.BHKS24QBFPolyCalculusPDL` and the degree bounds in `PNP.Smol93AC0pLinearAlgebraLBTheorem`:

1. **Size–Degree Trade-Offs for PDLs and `Q-PC(F)` (Section 1 — Theorems 6 & 7):**
   - `pdl_size_degree_reduction` and `pdl_size_degree_tradeoff` (**Theorem 6**): greedy literal
     restriction on multilinearized `PDL`s yields a degree-reduced `PDL` of degree
     `O(√(n log |L|))`, hence any `PDL` degree lower bound `k` forces `|L| = exp(Ω(k² / n))`.
   - `qpc_size_degree_tradeoff` (**Theorem 7**): composing `qpc_to_pdl`, Theorem 6, and
     `pdl_to_qpc` yields `|π| = exp(Ω(k² / (d³ n)))` for `d`-alternation QBFs requiring
     `Q-PC(F)` existential degree `k`.
2. **Concrete Degree & Exponential Size Lower Bounds (Section 2 — Propositions 8–18):**
   - Explicit circuit-consistency QBF `qCircuitBlockQBF` (`Q-f`, **Definition 9**) forcing the
     unique universal strategy `z = f(x)` and extracting `PDL`s via `qpc_qCircuit_extracts_pdl`.
   - Field-independent shifted-basis minimum-monomial lemma (**Lemma 13**), `maj_n` degree
     `≥ n / 2` over **every** field (**Proposition 14** & **Corollary 15**), and limits of the
     size–degree method separating `sqm_n` (`exp(Ω(n))` size) from `f_n` (`O(n)` size) at
     identical degree `n` (**Theorem 16**, **Lemmas 17–18**).
   - Unified block-sum linear functional over subfields of `ℂ` (`F →+* ℂ`) proving
     `par_n` (**Proposition 8**, degree `≥ n / 2`), `mod_n^k` (**Proposition 11**, degree
     `≥ ⌊n / (k - 1)⌋ / 2`), and exponential `Q-PC` size lower bounds (**Corollaries 10 & 12**).

Finite-field `PDL → AC⁰[p]` compilation, `balance_{2n}` lower bounds, field-characteristic
incomparability (**Lemmas 19–24**, **Theorem 25**), and tree-like `Q-C-Frege ↔ C-UDL`
(**Theorem 26**) continue in `PNP.QBFPolynomialCalculusDegreeLB`.

## References

- Olaf Beyersdorff, Tim Hoffmann, Kaspar Kasche, and Luc Nicolas Spachmann, *Polynomial Calculus
  for Quantified Boolean Logic: Lower Bounds Through Circuits and Degree*, MFCS 2024, LIPIcs 306,
  pp. 27:1–27:15, 2024, `doi:10.4230/LIPIcs.MFCS.2024.27`.
- Roman Smolensky, *On representations by low-degree polynomials*, FOCS 1993, pp. 130–138, 1993,
  `doi:10.1109/SFCS.1993.366874`.
- Russell Impagliazzo, Pavel Pudlák, and Jiří Sgall, *Lower bounds for the polynomial calculus
  and the Gröbner basis algorithm*, Comput. Complex. 8(2):127–144, 1999,
  `doi:10.1007/s000370050024`.
-/

set_option autoImplicit false

namespace PNP.QBFPolynomialCalculusDegreeCore

open PNP.BHKS24QBFPolyCalculusPDL
open PNP.Smol93AC0pLinearAlgebraLBTheorem
open PNP.Smol93HilbertDimensionCore (Cube)
open PNP.Smol93ExactModAndMajDegreeCore (hammingWeight hammingWeight_le majBool modQBool modQZeroBool)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)

/-! ## Section 1: Multilinearization & BHKS Theorems 6–7 (Size–Degree Trade-Offs) -/

/-- Clamp every exponent of a monomial `m : Fin (2 * n) →₀ Nat` to `{0, 1}` (`0 ↦ 0`, `e ≥ 1 ↦ 1`). -/
noncomputable def mlExp {n : Nat} (m : Fin (2 * n) →₀ Nat) : Fin (2 * n) →₀ Nat :=
  m.mapRange (fun e => if e = 0 then 0 else 1) (by simp)

/-- Every coordinate of `mlExp m` is at most `1`, and `mlExp m v = 1 ↔ v ∈ m.support`. -/
theorem mlExp_apply {n : Nat} (m : Fin (2 * n) →₀ Nat) (v : Fin (2 * n)) :
    mlExp m v = if m v = 0 then 0 else 1 := by
  simp [mlExp]

/-- Support of `mlExp m` equals `m.support`. -/
theorem mlExp_support {n : Nat} (m : Fin (2 * n) →₀ Nat) : (mlExp m).support = m.support := by
  ext v; simp [mlExp]

/-- Degree of `mlExp m` equals `m.support.card`, which is at most `m.sum (fun _ e => e)`. -/
theorem mlExp_deg_eq_card {n : Nat} (m : Fin (2 * n) →₀ Nat) :
    (mlExp m).sum (fun _ e => e) = m.support.card := by
  rw [Finsupp.sum, mlExp_support]
  have h1 : ∀ v ∈ m.support, mlExp m v = 1 := fun v hv => by
    have hne : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
    rw [mlExp_apply]; simp only [hne, ↓reduceIte]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

/-- Degree of `mlExp m` is at most the original degree of `m`. -/
theorem mlExp_deg_le {n : Nat} (m : Fin (2 * n) →₀ Nat) :
    (mlExp m).sum (fun _ e => e) ≤ m.sum (fun _ e => e) := by
  rw [Finsupp.sum, Finsupp.sum, mlExp_support]
  exact Finset.sum_le_sum fun v hv => by
    have hne : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
    rw [mlExp_apply]; simp only [hne, ↓reduceIte]; omega

/-- Multilinearization of a twin-variable polynomial `p : TwinPoly F n`, preserving evaluation on
every Boolean assignment `α : Fin n → Bool`. -/
noncomputable def mlTwinPoly {F : Type} [CommRing F] {n : Nat} (p : TwinPoly F n) : TwinPoly F n :=
  ∑ m ∈ p.support, MvPolynomial.monomial (mlExp m) (p.coeff m)

/-- Every monomial in `(mlTwinPoly p).support` is the `mlExp` image of some monomial in `p.support`. -/
theorem mlTwinPoly_support_subset {F : Type} [CommRing F] {n : Nat} (p : TwinPoly F n) :
    (mlTwinPoly p).support ⊆ p.support.image mlExp := by
  classical
  intro m hm
  dsimp only [mlTwinPoly] at hm
  have hmem := MvPolynomial.support_sum hm
  rcases Finset.mem_biUnion.mp hmem with ⟨m₀, hm₀, hmon⟩
  have hsub := MvPolynomial.support_monomial_subset hmon
  obtain rfl := Finset.mem_singleton.mp hsub
  exact Finset.mem_image_of_mem mlExp hm₀

/-- Every monomial in `(mlTwinPoly p).support` is multilinear (`∀ v, m v ≤ 1`). -/
theorem mlTwinPoly_isMultilinear {F : Type} [CommRing F] {n : Nat} (p : TwinPoly F n)
    {m : Fin (2 * n) →₀ Nat} (hm : m ∈ (mlTwinPoly p).support) (v : Fin (2 * n)) :
    m v ≤ 1 := by
  rcases Finset.mem_image.mp (mlTwinPoly_support_subset p hm) with ⟨m₀, _, rfl⟩
  rw [mlExp_apply]; split_ifs <;> omega

/-- Multilinearization preserves Boolean evaluation `evalTwin α`. -/
theorem evalTwin_mlTwinPoly {F : Type} [CommRing F] {n : Nat} (α : Fin n → Bool)
    (p : TwinPoly F n) : evalTwin α (mlTwinPoly p) = evalTwin α p := by
  classical
  dsimp only [mlTwinPoly, evalTwin]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [MvPolynomial.eval_monomial]
  congr 1
  dsimp only [Finsupp.prod]
  rw [mlExp_support]
  refine Finset.prod_congr rfl fun v hv => ?_
  have hne : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
  rw [mlExp_apply]; simp only [hne, ↓reduceIte, pow_one]
  dsimp only [twinAssign]
  split_ifs <;> simp [one_pow, zero_pow hne]

/-- Multilinearization does not increase monomial count `twinSize`. -/
theorem twinSize_mlTwinPoly_le {F : Type} [CommRing F] {n : Nat} (p : TwinPoly F n) :
    twinSize (mlTwinPoly p) ≤ twinSize p := by
  classical
  dsimp only [twinSize]
  exact le_trans (Finset.card_le_card (mlTwinPoly_support_subset p)) Finset.card_image_le

/-- Multilinearization does not increase total degree `twinDeg`. -/
theorem twinDeg_mlTwinPoly_le {F : Type} [CommRing F] {n : Nat} (p : TwinPoly F n) :
    twinDeg (mlTwinPoly p) ≤ twinDeg p := by
  classical
  dsimp only [twinDeg, MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  rcases Finset.mem_image.mp (mlTwinPoly_support_subset p hm) with ⟨m₀, hm₀, rfl⟩
  exact le_trans (mlExp_deg_le m₀) (Finset.le_sup (f := fun s => s.sum fun _ e => e) hm₀)

/-- Multilinearization preserves the set of occurring base variables (up to subset). -/
theorem twinPolyVars_mlTwinPoly_subset {F : Type} [CommRing F] {n : Nat} (p : TwinPoly F n) :
    twinPolyVars (mlTwinPoly p) ⊆ twinPolyVars p := by
  classical
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
  rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees] at hw
  rcases hw with ⟨m, hm_ne, hwm⟩
  have hm : m ∈ (mlTwinPoly p).support := MvPolynomial.mem_support_iff.mpr hm_ne
  rcases Finset.mem_image.mp (mlTwinPoly_support_subset p hm) with ⟨m₀, hm₀, rfl⟩
  rw [mlExp_support] at hwm
  refine Finset.mem_image_of_mem (baseVar n) ?_
  rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
  exact ⟨m₀, MvPolynomial.mem_support_iff.mp hm₀, hwm⟩

/-- Multilinearize every rule polynomial of a `PDL F n s`. -/
noncomputable def pdlMultilinear {F : Type} [CommRing F] {n s : Nat} (L : PDL F n s) :
    PDL F n s where
  rules := L.rules.map fun r => (mlTwinPoly r.1, r.2)
  defaultOut := L.defaultOut

/-- `pdlMultilinear L` evaluates identically to `L` on every Boolean assignment. -/
theorem pdlMultilinear_eval {F : Type} [Field F] {n s : Nat} (L : PDL F n s) (α : Fin n → Bool) :
    (pdlMultilinear L).eval α = L.eval α := by
  dsimp only [PDL.eval, pdlMultilinear]
  have hgen : ∀ rs : List (TwinPoly F n × (Fin s → Bool)),
      pdlEvalRules α L.defaultOut (rs.map fun r => (mlTwinPoly r.1, r.2)) =
        pdlEvalRules α L.defaultOut rs := by
    intro rs; induction rs with
    | nil => rfl
    | cons r rest ih =>
        rw [List.map_cons]; dsimp only [pdlEvalRules]
        rw [evalTwin_mlTwinPoly, ih]
  exact hgen L.rules

/-- Substitute a single variable `u ↦ b` across every rule of a `PDL F n s` and multilinearly
reduce each resulting guard polynomial. -/
noncomputable def pdlRestrictVar {F : Type} [CommRing F] {n s : Nat} (u : Fin n) (b : Bool)
    (L : PDL F n s) : PDL F n s where
  rules := L.rules.map fun r => (mlTwinPoly (substTwinVar u b r.1), r.2)
  defaultOut := L.defaultOut

/-- `pdlRestrictVar u b L` evaluates to `L.eval (updateFinAssign α u b)`. -/
theorem pdlRestrictVar_eval {F : Type} [Field F] {n s : Nat} (u : Fin n) (b : Bool)
    (L : PDL F n s) (α : Fin n → Bool) :
    (pdlRestrictVar u b L).eval α = L.eval (updateFinAssign α u b) := by
  dsimp only [PDL.eval, pdlRestrictVar]
  have hgen : ∀ rs : List (TwinPoly F n × (Fin s → Bool)),
      pdlEvalRules α L.defaultOut (rs.map fun r => (mlTwinPoly (substTwinVar u b r.1), r.2)) =
        pdlEvalRules (updateFinAssign α u b) L.defaultOut rs := by
    intro rs; induction rs with
    | nil => rfl
    | cons r rest ih =>
        rw [List.map_cons]; dsimp only [pdlEvalRules]
        rw [evalTwin_mlTwinPoly, evalTwin_substTwinVar, ih]
  exact hgen L.rules

/-- Set of "fat" monomials of degree `≥ d₀` in `p : TwinPoly F n`. -/
noncomputable def fatMonomials {F : Type} [CommRing F] {n : Nat} (d₀ : Nat) (p : TwinPoly F n) :
    Finset (Fin (2 * n) →₀ Nat) := by
  classical
  exact p.support.filter fun m => d₀ ≤ m.sum (fun _ e => e)

/-- Total number of fat monomials (degree `≥ d₀`) summed over all rule polynomials of `L`. -/
noncomputable def pdlFatCount {F : Type} [CommRing F] {n s : Nat} (d₀ : Nat) (L : PDL F n s) :
    Nat :=
  (L.rules.map fun r => (fatMonomials d₀ r.1).card).sum

/-- `pdlFatCount d₀ L` is always at most `L.size`. -/
theorem pdlFatCount_le_size {F : Type} [CommRing F] {n s : Nat} (d₀ : Nat) (L : PDL F n s) :
    pdlFatCount d₀ L ≤ L.size := by
  dsimp only [pdlFatCount, PDL.size]
  have hgen : ∀ rs : List (TwinPoly F n × (Fin s → Bool)),
      (rs.map fun r => (fatMonomials d₀ r.1).card).sum ≤
        (rs.map fun r => twinLineSize r.1).sum := by
    intro rs; induction rs with
    | nil => simp
    | cons r rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : (fatMonomials d₀ r.1).card ≤ twinLineSize r.1 :=
          le_trans (Finset.card_filter_le _ _) (le_max_right 1 _)
        exact Nat.add_le_add h1 ih
  exact le_trans (hgen L.rules) (Nat.le_succ _)

/-- Characterization of `PDL.deg ≤ D`: every rule polynomial has degree `≤ D`. -/
theorem pdlDeg_le_iff {F : Type} [CommRing F] {n s : Nat} (L : PDL F n s) (D : Nat) :
    L.deg ≤ D ↔ ∀ r ∈ L.rules, twinDeg r.1 ≤ D := by
  dsimp only [PDL.deg]
  have hgen : ∀ rs : List (TwinPoly F n × (Fin s → Bool)),
      (rs.map (fun r => twinDeg r.1)).foldr max 0 ≤ D ↔ ∀ r ∈ rs, twinDeg r.1 ≤ D := by
    intro rs; induction rs with
    | nil => simp
    | cons r rest ih =>
        simp only [List.map_cons, List.foldr_cons, max_le_iff, ih, List.mem_cons]
        constructor
        · rintro ⟨h1, h2⟩ x (rfl | hx)
          · exact h1
          · exact h2 x hx
        · intro h
          exact ⟨h r (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩
  exact hgen L.rules

/-- If `pdlFatCount d₀ L = 0`, then `L.deg ≤ d₀`. -/
theorem pdlDeg_le_of_fatCount_zero {F : Type} [CommRing F] {n s : Nat} {d₀ : Nat}
    {L : PDL F n s} (hz : pdlFatCount d₀ L = 0) : L.deg ≤ d₀ := by
  classical
  rw [pdlDeg_le_iff]
  have hzero : ∀ r ∈ L.rules, (fatMonomials d₀ r.1).card = 0 := by
    have hgen : ∀ rs : List (TwinPoly F n × (Fin s → Bool)),
        (rs.map fun r => (fatMonomials d₀ r.1).card).sum = 0 →
        ∀ r ∈ rs, (fatMonomials d₀ r.1).card = 0 := by
      intro rs; induction rs with
      | nil => intro _ _ h; cases h
      | cons r rest ih =>
          intro hsum x hx
          simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hsum
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact hsum.1
          · exact ih hsum.2 x hxt
    exact hgen L.rules hz
  intro r hr
  have hflt0 : fatMonomials d₀ r.1 = ∅ := Finset.card_eq_zero.mp (hzero r hr)
  dsimp only [twinDeg, MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  by_contra hgt
  have hmem : m ∈ fatMonomials d₀ r.1 := Finset.mem_filter.mpr ⟨hm, by omega⟩
  rw [hflt0] at hmem; cases hmem

/-- Killing bit for twin variable `v : Fin (2 * n)`: setting `baseVar n v` to `killBit n v` makes
`MvPolynomial.X v` evaluate to `0` (`false` for positive `v < n`, `true` for negative `v ≥ n`). -/
def killBit (n : Nat) (v : Fin (2 * n)) : Bool :=
  decide (¬ v.val < n)

/-- Substituting `baseVar n v ↦ killBit n v` annihilates `MvPolynomial.X v`. -/
theorem substTwinVar_killBit_self {F : Type} [CommRing F] {n : Nat} (v : Fin (2 * n)) :
    substTwinVar (F := F) (baseVar n v) (killBit n v) (MvPolynomial.X v) = 0 := by
  dsimp only [substTwinVar, killBit]
  rw [MvPolynomial.eval₂Hom_X']
  simp only [↓reduceIte]
  by_cases hlt : v.val < n <;> simp [hlt]

/-- Every monomial in `(mlTwinPoly (substTwinVar u b p)).support` of degree `≥ d₀` originates from
a monomial in `p.support` of degree `≥ d₀` that is NOT annihilated by `u ↦ b`. -/
private theorem fatMonomials_subst_card_le {F : Type} [CommRing F] {n : Nat}
    (d₀ : Nat) (u : Fin n) (b : Bool) (p : TwinPoly F n) :
    (fatMonomials d₀ (mlTwinPoly (substTwinVar u b p))).card ≤
      ((fatMonomials d₀ p).filter fun m =>
        (if b then negVar n u else posVar n u) ∉ m.support).card := by
  classical
  let vKill : Fin (2 * n) := if b then negVar n u else posVar n u
  have hvKill_base : baseVar n vKill = u := by
    dsimp only [vKill]; cases b <;> simp [baseVar_posVar, baseVar_negVar]
  have hvKill_zero : substTwinVar (F := F) u b (MvPolynomial.X vKill) = 0 := by
    dsimp only [vKill, substTwinVar]; rw [MvPolynomial.eval₂Hom_X']
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, baseVar_posVar]
      have hlt : (posVar n u).val < n := u.isLt; simp [hlt]
    · simp only [↓reduceIte, baseVar_negVar]
      have hnot : ¬ (negVar n u).val < n := by dsimp [negVar]; omega
      simp [hnot]
  -- Define monomial image under `substTwinVar u b`: erase `posVar n u` and `negVar n u`, then `mlExp`.
  let dropU (m : Fin (2 * n) →₀ Nat) : Fin (2 * n) →₀ Nat :=
    mlExp (m.filter fun w => baseVar n w ≠ u)
  have hsub_supp : fatMonomials d₀ (mlTwinPoly (substTwinVar u b p)) ⊆
      ((fatMonomials d₀ p).filter fun m => vKill ∉ m.support).image dropU := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hm_supp, hm_deg⟩
    rcases Finset.mem_image.mp (mlTwinPoly_support_subset _ hm_supp) with ⟨m₁, hm₁_supp, rfl⟩
    have hm₁_sub : substTwinVar u b p =
        ∑ m₀ ∈ p.support, substTwinVar u b (MvPolynomial.monomial m₀ (p.coeff m₀)) := by
      conv_lhs => rw [p.as_sum, map_sum]
    rw [hm₁_sub] at hm₁_supp
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm₁_supp) with ⟨m₀, hm₀, hm₁_mon⟩
    have hnot_kill : vKill ∉ m₀.support := by
      intro hmem
      have hzero : substTwinVar u b (MvPolynomial.monomial m₀ (p.coeff m₀)) = 0 := by
        rw [MvPolynomial.monomial_eq, map_mul]
        dsimp only [substTwinVar]
        rw [MvPolynomial.eval₂Hom_C, Finsupp.prod, map_prod]
        have h0 : ∏ x ∈ m₀.support, substTwinVar (F := F) u b (MvPolynomial.X x ^ m₀ x) = 0 := by
          refine Finset.prod_eq_zero hmem ?_
          rw [map_pow, hvKill_zero, zero_pow (Finsupp.mem_support_iff.mp hmem)]
        change MvPolynomial.C (p.coeff m₀) *
          (∏ x ∈ m₀.support, substTwinVar (F := F) u b (MvPolynomial.X x ^ m₀ x)) = 0
        rw [h0, mul_zero]
      rw [hzero, MvPolynomial.support_zero] at hm₁_mon
      exact Finset.notMem_empty m₁ hm₁_mon
    -- Compute `substTwinVar u b (monomial m₀ c)` explicitly as `monomial (m₀.filter (baseVar ≠ u)) c`.
    have hmon_eq : substTwinVar u b (MvPolynomial.monomial m₀ (p.coeff m₀)) =
        MvPolynomial.monomial (m₀.filter fun w => baseVar n w ≠ u) (p.coeff m₀) := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul]
      have hC : substTwinVar (F := F) u b (MvPolynomial.C (p.coeff m₀)) = MvPolynomial.C (p.coeff m₀) := by
        dsimp only [substTwinVar]; rw [MvPolynomial.eval₂Hom_C]
      rw [hC]
      congr 1
      rw [Finsupp.prod, Finsupp.prod, map_prod]
      have hfilt_supp : (m₀.filter fun w => baseVar n w ≠ u).support =
          m₀.support.filter (fun w => baseVar n w ≠ u) := by
        ext w; simp
      rw [hfilt_supp]
      have h1 : ∏ x ∈ m₀.support.filter (fun w => baseVar n w ≠ u),
            substTwinVar (F := F) u b (MvPolynomial.X x ^ m₀ x) =
          ∏ x ∈ m₀.support, substTwinVar (F := F) u b (MvPolynomial.X x ^ m₀ x) := by
        refine Finset.prod_subset (Finset.filter_subset (fun w => baseVar n w ≠ u) m₀.support) ?_
        intro w hw hwnot
        have hwu : baseVar n w = u := by
          by_contra hne; exact hwnot (Finset.mem_filter.mpr ⟨hw, hne⟩)
        have hne_kill : w ≠ vKill := fun h => hnot_kill (h ▸ hw)
        rw [map_pow]
        have hX1 : substTwinVar (F := F) u b (MvPolynomial.X w) = 1 := by
          dsimp only [substTwinVar]; rw [MvPolynomial.eval₂Hom_X']
          simp only [hwu, ↓reduceIte]
          cases hb : b
          · have hnotlt : ¬ w.val < n := by
              intro hlt
              have heq : w = posVar n u := by
                apply Fin.ext; dsimp only [posVar, baseVar] at hwu ⊢
                simp only [hlt, ↓reduceDIte] at hwu; exact congrArg Fin.val hwu
              exact hne_kill (by simp [vKill, hb, heq])
            simp [hnotlt]
          · have hlt : w.val < n := by
              by_contra hnotlt
              have heq : w = negVar n u := by
                apply Fin.ext; dsimp only [negVar, baseVar] at hwu ⊢
                simp only [hnotlt, ↓reduceDIte] at hwu
                have hv : w.val - n = u.val := congrArg Fin.val hwu; omega
              exact hne_kill (by simp [vKill, hb, heq])
            simp [hlt]
        rw [hX1, one_pow]
      rw [← h1]
      refine Finset.prod_congr rfl fun w hw => ?_
      have hne : baseVar n w ≠ u := (Finset.mem_filter.mp hw).2
      rw [Finsupp.filter_apply_pos (fun x => baseVar n x ≠ u) m₀ hne, map_pow]
      dsimp only [substTwinVar]; rw [MvPolynomial.eval₂Hom_X']
      simp [hne]
    rw [hmon_eq] at hm₁_mon
    have hm₁_eq : m₁ = m₀.filter (fun w => baseVar n w ≠ u) :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₁_mon)
    subst hm₁_eq
    have hdeg_le : (mlExp (m₀.filter fun w => baseVar n w ≠ u)).sum (fun _ e => e) ≤
        m₀.sum (fun _ e => e) := by
      calc (mlExp (m₀.filter fun w => baseVar n w ≠ u)).sum (fun _ e => e)
          ≤ (m₀.filter fun w => baseVar n w ≠ u).sum (fun _ e => e) := mlExp_deg_le _
        _ ≤ m₀.sum (fun _ e => e) := by
            rw [Finsupp.sum, Finsupp.sum]
            have hfs : (m₀.filter fun w => baseVar n w ≠ u).support =
                m₀.support.filter (fun w => baseVar n w ≠ u) := by ext w; simp
            rw [hfs]
            have hcongr : ∑ w ∈ m₀.support.filter (fun w => baseVar n w ≠ u),
                  (m₀.filter fun w => baseVar n w ≠ u) w =
                ∑ w ∈ m₀.support.filter (fun w => baseVar n w ≠ u), m₀ w :=
              Finset.sum_congr rfl fun w hw => Finsupp.filter_apply_pos _ _ (Finset.mem_filter.mp hw).2
            rw [hcongr]
            exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    exact Finset.mem_image.mpr ⟨m₀,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm₀, le_trans hm_deg hdeg_le⟩, hnot_kill⟩, rfl⟩
  exact le_trans (Finset.card_le_card hsub_supp) Finset.card_image_le

/-- Double-counting Pigeonhole lemma for fat multilinear monomials: if `L` is multilinear and
`pdlFatCount d₀ L > 0` with `d₀ ≤ 2 * n`, there exists a twin variable `v₀ : Fin (2 * n)` such
that restricting `baseVar n v₀ ↦ killBit n v₀` leaves at most `(2 * n - d₀) / (2 * n)` of the
fat monomials. -/
private theorem exists_var_kill_fat {F : Type} [CommRing F] {n s : Nat}
    {d₀ : Nat} (hd₀_pos : 1 ≤ d₀) (hd₀ : d₀ ≤ 2 * n) (L : PDL F n s)
    (hml : ∀ r ∈ L.rules, ∀ m ∈ r.1.support, ∀ v : Fin (2 * n), m v ≤ 1)
    (hpos : 0 < pdlFatCount d₀ L) :
    ∃ v₀ : Fin (2 * n),
      (∃ r ∈ L.rules, v₀ ∈ r.1.vars) ∧
      (2 * n) * pdlFatCount d₀ (pdlRestrictVar (baseVar n v₀) (killBit n v₀) L) ≤
        (2 * n - d₀) * pdlFatCount d₀ L := by
  classical
  -- Count, for each `v : Fin (2 * n)`, how many fat monomials across `L.rules` contain `v`.
  let hitCount (v : Fin (2 * n)) : Nat :=
    (L.rules.map fun r => ((fatMonomials d₀ r.1).filter fun m => v ∈ m.support).card).sum
  -- Sum of `hitCount v` over all `v : Fin (2 * n)` is `≥ d₀ * pdlFatCount d₀ L`.
  have hsum_ge : d₀ * pdlFatCount d₀ L ≤ ∑ v : Fin (2 * n), hitCount v := by
    have hpoly : ∀ r ∈ L.rules,
        d₀ * (fatMonomials d₀ r.1).card ≤
          ∑ v : Fin (2 * n), ((fatMonomials d₀ r.1).filter fun m => v ∈ m.support).card := by
      intro r hr
      have hswap : ∑ v : Fin (2 * n), ((fatMonomials d₀ r.1).filter fun m => v ∈ m.support).card =
          ∑ m ∈ fatMonomials d₀ r.1, m.support.card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext v; simp [Finsupp.mem_support_iff]
      rw [hswap]
      calc d₀ * (fatMonomials d₀ r.1).card
          = ∑ _ ∈ fatMonomials d₀ r.1, d₀ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ m ∈ fatMonomials d₀ r.1, m.support.card := by
            refine Finset.sum_le_sum fun m hm => ?_
            rcases Finset.mem_filter.mp hm with ⟨hm_s, hm_d⟩
            have hdeg_eq : m.sum (fun _ e => e) = m.support.card := by
              rw [Finsupp.sum]
              have h1 : ∀ v ∈ m.support, m v = 1 := fun v hv => by
                have hle := hml r hr m hm_s v
                have hne := Finsupp.mem_support_iff.mp hv; omega
              rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
            omega
    have hgen : ∀ rs : List (TwinPoly F n × (Fin s → Bool)), (∀ r ∈ rs, r ∈ L.rules) →
        d₀ * (rs.map fun r => (fatMonomials d₀ r.1).card).sum ≤
          ∑ v : Fin (2 * n),
            (rs.map fun r => ((fatMonomials d₀ r.1).filter fun m => v ∈ m.support).card).sum := by
      intro rs; induction rs with
      | nil => intro _; simp
      | cons r rest ih =>
          intro hsub
          simp only [List.map_cons, List.sum_cons, Nat.mul_add, Finset.sum_add_distrib]
          exact Nat.add_le_add (hpoly r (hsub r List.mem_cons_self))
            (ih fun x hx => hsub x (List.mem_cons_of_mem r hx))
    exact hgen L.rules (fun _ h => h)
  have h2n_pos : 0 < 2 * n := by omega
  have hne_univ : (Finset.univ : Finset (Fin (2 * n))).Nonempty :=
    ⟨⟨0, h2n_pos⟩, Finset.mem_univ _⟩
  obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image Finset.univ hitCount hne_univ
  have hmax_bd : d₀ * pdlFatCount d₀ L ≤ (2 * n) * hitCount v₀ := by
    calc d₀ * pdlFatCount d₀ L
        ≤ ∑ v : Fin (2 * n), hitCount v := hsum_ge
      _ ≤ ∑ _ : Fin (2 * n), hitCount v₀ := Finset.sum_le_sum fun v _ => hv₀_max v (Finset.mem_univ v)
      _ = (2 * n) * hitCount v₀ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- Check that `hitCount v₀ + pdlFatCount d₀ (pdlRestrictVar ...) ≤ pdlFatCount d₀ L`.
  have hv_kill_eq : (if killBit n v₀ then negVar n (baseVar n v₀) else posVar n (baseVar n v₀)) = v₀ := by
    dsimp only [killBit]
    by_cases hlt : v₀.val < n
    · simp only [hlt, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply Fin.ext; simp [posVar, baseVar, hlt]
    · simp only [hlt, not_false_eq_true, decide_true, ↓reduceIte]
      apply Fin.ext; simp [negVar, baseVar, hlt]; omega
  have hcompl : pdlFatCount d₀ (pdlRestrictVar (baseVar n v₀) (killBit n v₀) L) + hitCount v₀ ≤
      pdlFatCount d₀ L := by
    dsimp only [pdlFatCount, pdlRestrictVar, hitCount]
    rw [List.map_map]
    have hgen : ∀ rs : List (TwinPoly F n × (Fin s → Bool)),
        (rs.map fun r => (fatMonomials d₀ (mlTwinPoly (substTwinVar (baseVar n v₀) (killBit n v₀) r.1))).card).sum +
        (rs.map fun r => ((fatMonomials d₀ r.1).filter fun m => v₀ ∈ m.support).card).sum ≤
        (rs.map fun r => (fatMonomials d₀ r.1).card).sum := by
      intro rs; induction rs with
      | nil => simp
      | cons r rest ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 := fatMonomials_subst_card_le d₀ (baseVar n v₀) (killBit n v₀) r.1
          rw [hv_kill_eq] at h1
          have hsplit : ((fatMonomials d₀ r.1).filter fun m => v₀ ∈ m.support).card +
              ((fatMonomials d₀ r.1).filter fun m => v₀ ∉ m.support).card =
              (fatMonomials d₀ r.1).card := by
            simp only [Finset.card_filter, ← Finset.sum_add_distrib]
            have h1s : ∑ m ∈ fatMonomials d₀ r.1,
                ((if v₀ ∈ m.support then 1 else 0) + (if v₀ ∉ m.support then 1 else 0)) =
                ∑ _ ∈ fatMonomials d₀ r.1, 1 :=
              Finset.sum_congr rfl fun m _ => by by_cases h : v₀ ∈ m.support <;> simp [h]
            rw [h1s, Finset.sum_const, smul_eq_mul, mul_one]
          omega
    exact hgen L.rules
  -- Show `v₀` actually occurs in some rule `r ∈ L.rules` (using `0 < hitCount v₀` when `1 ≤ d₀`).
  refine ⟨v₀, ?_, ?_⟩
  · by_cases hhc : 0 < hitCount v₀
    · have hex : ∃ r ∈ L.rules, 0 < ((fatMonomials d₀ r.1).filter fun m => v₀ ∈ m.support).card := by
        by_contra hall
        push Not at hall
        have hz : hitCount v₀ = 0 := by
          dsimp only [hitCount]
          have hgen : ∀ rs : List (TwinPoly F n × (Fin s → Bool)),
              (∀ r ∈ rs, ((fatMonomials d₀ r.1).filter fun m => v₀ ∈ m.support).card = 0) →
              (rs.map fun r => ((fatMonomials d₀ r.1).filter fun m => v₀ ∈ m.support).card).sum = 0 := by
            intro rs; induction rs with
            | nil => intro _; simp
            | cons r rest ih =>
                intro h; simp only [List.map_cons, List.sum_cons]
                rw [h r List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem r hx)]
          exact hgen L.rules fun r hr => Nat.eq_zero_of_le_zero (hall r hr)
        omega
      obtain ⟨r, hr, hrpos⟩ := hex
      obtain ⟨m, hm⟩ := Finset.card_pos.mp hrpos
      rcases Finset.mem_filter.mp hm with ⟨hmf, hvm⟩
      refine ⟨r, hr, ?_⟩
      rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
      exact ⟨m, MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hmf).1, hvm⟩
    · exfalso
      have h0 : hitCount v₀ = 0 := by omega
      rw [h0, mul_zero] at hmax_bd
      have hpos_prod : 0 < d₀ * pdlFatCount d₀ L := Nat.mul_pos (by omega) hpos
      omega
  · have hmul : (2 * n) * pdlFatCount d₀ (pdlRestrictVar (baseVar n v₀) (killBit n v₀) L) +
        (2 * n) * hitCount v₀ ≤ (2 * n) * pdlFatCount d₀ L := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hcompl
    have hsub : (2 * n - d₀) * pdlFatCount d₀ L + d₀ * pdlFatCount d₀ L = (2 * n) * pdlFatCount d₀ L := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hd₀]
    omega

/-- Elementary `Nat` Bernoulli step: if `d₀ ≤ 2 * n`, `1 ≤ r`, and `2 * n ≤ r * d₀`, then
`2 * (2 * n - d₀) ^ r ≤ (2 * n) ^ r`. -/
theorem nat_bernoulli_halving {n d₀ r : Nat} (hd₀ : d₀ ≤ 2 * n) (hr_pos : 1 ≤ r)
    (hr : 2 * n ≤ r * d₀) : 2 * (2 * n - d₀) ^ r ≤ (2 * n) ^ r := by
  have hbern : ∀ (a b k : Nat), a ^ k + k * b * a ^ (k - 1) ≤ (a + b) ^ k := by
    intro a b k
    induction k with
    | zero => simp
    | succ k ih =>
        cases k with
        | zero => simp
        | succ k' =>
            have hpow : (a + b) ^ (k' + 2) = (a + b) ^ (k' + 1) * (a + b) := pow_succ _ _
            have hstep : (a ^ (k' + 1) + (k' + 1) * b * a ^ k') * (a + b) ≤ (a + b) ^ (k' + 2) := by
              rw [hpow]; exact Nat.mul_le_mul_right _ ih
            have hexp : a ^ (k' + 2) + (k' + 2) * b * a ^ (k' + 1) ≤
                (a ^ (k' + 1) + (k' + 1) * b * a ^ k') * (a + b) := by
              have h1 : a ^ (k' + 2) = a ^ (k' + 1) * a := pow_succ _ _
              have h2 : a ^ (k' + 1) = a ^ k' * a := pow_succ _ _
              calc a ^ (k' + 2) + (k' + 2) * b * a ^ (k' + 1)
                  = a ^ (k' + 1) * a + (k' + 1) * b * (a ^ k' * a) + b * a ^ (k' + 1) := by
                    rw [h1]; conv_lhs => rw [h2];
                    ring
                _ ≤ a ^ (k' + 1) * a + (k' + 1) * b * (a ^ k' * a) + b * a ^ (k' + 1) +
                      (k' + 1) * b * a ^ k' * b := Nat.le_add_right _ _
                _ = (a ^ (k' + 1) + (k' + 1) * b * a ^ k') * (a + b) := by ring
            exact le_trans hexp hstep
  cases r with
  | zero => omega
  | succ r' =>
      have h1 := hbern (2 * n - d₀) d₀ (r' + 1)
      rw [Nat.sub_add_cancel hd₀, Nat.add_sub_cancel] at h1
      have h2 : (2 * n - d₀) ^ (r' + 1) ≤ (r' + 1) * d₀ * (2 * n - d₀) ^ r' := by
        rw [pow_succ, Nat.mul_comm _ (2 * n - d₀)]
        exact Nat.mul_le_mul_right _ (by omega)
      omega

/-- **BHKS Theorem 6 (Degree-Reduction Form, `pdl_size_degree_reduction`):**
Over any field `F`, any `PDL F n s` `L` and threshold `1 ≤ d₀` admit an equivalent `PDL F n s`
`M` (`∀ α, M.eval α = L.eval α`) of degree
`M.deg ≤ d₀ + (2 * n / d₀ + 1) * (Nat.log 2 (L.size + 1) + 1)`. -/
theorem pdl_size_degree_reduction {F : Type} [Field F] {n s : Nat}
    (L : PDL F n s) {d₀ : Nat} (hd₀ : 1 ≤ d₀) :
    ∃ M : PDL F n s,
      (∀ α : Fin n → Bool, M.eval α = L.eval α) ∧
      M.deg ≤ d₀ + (2 * n / d₀ + 1) * (Nat.log 2 (L.size + 1) + 1) := by
  classical
  -- First handle `2 * n < d₀`: multilinearizing `L` already gives degree `≤ 2 * n < d₀`!
  by_cases hbig : 2 * n < d₀
  · refine ⟨pdlMultilinear L, pdlMultilinear_eval L, ?_⟩
    have hdeg_le : (pdlMultilinear L).deg ≤ 2 * n := by
      rw [pdlDeg_le_iff]
      intro r hr
      rcases List.mem_map.mp hr with ⟨r₀, _, rfl⟩
      dsimp only [twinDeg, MvPolynomial.totalDegree]
      refine Finset.sup_le fun m hm => ?_
      rcases Finset.mem_image.mp (mlTwinPoly_support_subset r₀.1 hm) with ⟨m₀, _, rfl⟩
      rw [mlExp_deg_eq_card]
      exact le_trans (Finset.card_le_univ _) (by simp)
    omega
  -- Now `1 ≤ d₀ ≤ 2 * n`.
  have hd₀_le : d₀ ≤ 2 * n := by omega
  let r := 2 * n / d₀ + 1
  let B := Nat.log 2 (L.size + 1) + 1
  let T := r * B
  -- Core lexicographic induction on `(t, V.card)` over active base variables `V : Finset (Fin n)`.
  have hrec : ∀ (t : Nat) (k : Nat) (V : Finset (Fin n)) (P : PDL F n s),
      V.card = k →
      (∀ rule ∈ P.rules, ∀ m ∈ rule.1.support, ∀ v : Fin (2 * n), m v ≤ 1) →
      (∀ rule ∈ P.rules, ∀ v ∈ twinPolyVars rule.1, v ∈ V) →
      (2 * n - d₀) ^ t * pdlFatCount d₀ P < (2 * n) ^ t →
      ∃ M : PDL F n s,
        (∀ α : Fin n → Bool, M.eval α = P.eval α) ∧
        M.deg ≤ d₀ + t := by
    intro t
    induction t with
    | zero =>
        intro k V P _ _ _ hfat
        simp only [pow_zero, one_mul] at hfat
        have hfz : pdlFatCount d₀ P = 0 := by omega
        exact ⟨P, fun _ => rfl, by simpa using pdlDeg_le_of_fatCount_zero hfz⟩
    | succ t ih_t =>
        intro k
        induction k with
        | zero =>
            intro V P hVcard hml hvars _
            have hV0 : V = ∅ := Finset.card_eq_zero.mp hVcard
            have hfz : pdlFatCount d₀ P = 0 := by
              by_contra hne
              have hpos : 0 < pdlFatCount d₀ P := Nat.pos_of_ne_zero hne
              obtain ⟨v₀, ⟨rule, hrm, hv₀_vars⟩, _⟩ := exists_var_kill_fat hd₀ hd₀_le P hml hpos
              have hmemV : baseVar n v₀ ∈ V :=
                hvars rule hrm (baseVar n v₀) (Finset.mem_image_of_mem _ hv₀_vars)
              rw [hV0] at hmemV; cases hmemV
            exact ⟨P, fun _ => rfl, le_trans (pdlDeg_le_of_fatCount_zero hfz) (by omega)⟩
        | succ k ih_k =>
            intro V P hVcard hml hvars hfat
            by_cases hfz : pdlFatCount d₀ P = 0
            · exact ⟨P, fun _ => rfl, le_trans (pdlDeg_le_of_fatCount_zero hfz) (by omega)⟩
            · have hpos : 0 < pdlFatCount d₀ P := Nat.pos_of_ne_zero hfz
              obtain ⟨v₀, ⟨rule, hrm, hv₀_vars⟩, hkill_bd⟩ := exists_var_kill_fat hd₀ hd₀_le P hml hpos
              let u := baseVar n v₀
              let bk := killBit n v₀
              have huV : u ∈ V := hvars rule hrm u (Finset.mem_image_of_mem _ hv₀_vars)
              have hV_er : (V.erase u).card = k := by
                rw [Finset.card_erase_of_mem huV, hVcard]; omega
              let P_kill := pdlRestrictVar u bk P
              let P_keep := pdlRestrictVar u (!bk) P
              have hml_sub : ∀ b : Bool, ∀ r' ∈ (pdlRestrictVar u b P).rules,
                  ∀ m ∈ r'.1.support, ∀ v : Fin (2 * n), m v ≤ 1 := by
                intro b r' hr' m hm v
                rcases List.mem_map.mp hr' with ⟨r₀, _, rfl⟩
                exact mlTwinPoly_isMultilinear _ hm v
              have hvars_sub : ∀ b : Bool, ∀ r' ∈ (pdlRestrictVar u b P).rules,
                  ∀ x ∈ twinPolyVars r'.1, x ∈ V.erase u := by
                intro b r' hr' x hx
                rcases List.mem_map.mp hr' with ⟨r₀, hr₀, rfl⟩
                have hx1 := twinPolyVars_substTwinVar_subset u b r₀.1
                  (twinPolyVars_mlTwinPoly_subset _ hx)
                rw [Finset.mem_erase] at hx1 ⊢
                exact ⟨hx1.1, hvars r₀ hr₀ x hx1.2⟩
              have hfat_kill : (2 * n - d₀) ^ t * pdlFatCount d₀ P_kill < (2 * n) ^ t := by
                have hmul : (2 * n) * ((2 * n - d₀) ^ t * pdlFatCount d₀ P_kill) <
                    (2 * n) * (2 * n) ^ t := by
                  calc (2 * n) * ((2 * n - d₀) ^ t * pdlFatCount d₀ P_kill)
                      = (2 * n - d₀) ^ t * ((2 * n) * pdlFatCount d₀ P_kill) := by ring
                    _ ≤ (2 * n - d₀) ^ t * ((2 * n - d₀) * pdlFatCount d₀ P) :=
                        Nat.mul_le_mul_left _ hkill_bd
                    _ = (2 * n - d₀) ^ (t + 1) * pdlFatCount d₀ P := by rw [pow_succ]; ring
                    _ < (2 * n) ^ (t + 1) := hfat
                    _ = (2 * n) * (2 * n) ^ t := by rw [pow_succ]; ring
                exact Nat.lt_of_mul_lt_mul_left hmul
              have hfat_keep_le : pdlFatCount d₀ P_keep ≤ pdlFatCount d₀ P := by
                dsimp only [pdlFatCount, P_keep, pdlRestrictVar]; rw [List.map_map]
                have hgen : ∀ rs : List (TwinPoly F n × (Fin s → Bool)),
                    (rs.map fun r => (fatMonomials d₀ (mlTwinPoly (substTwinVar u (!bk) r.1))).card).sum ≤
                    (rs.map fun r => (fatMonomials d₀ r.1).card).sum := by
                  intro rs; induction rs with
                  | nil => simp
                  | cons r0 rt ihg =>
                      simp only [List.map_cons, List.sum_cons]
                      exact Nat.add_le_add
                        (le_trans (fatMonomials_subst_card_le d₀ u (!bk) r0.1) (Finset.card_filter_le _ _))
                        ihg
                exact hgen P.rules
              have hfat_keep : (2 * n - d₀) ^ (t + 1) * pdlFatCount d₀ P_keep < (2 * n) ^ (t + 1) :=
                lt_of_le_of_lt (Nat.mul_le_mul_left _ hfat_keep_le) hfat
              obtain ⟨M_kill, hMk_ev, hMk_deg⟩ :=
                ih_t k (V.erase u) P_kill hV_er (hml_sub bk) (hvars_sub bk) hfat_kill
              obtain ⟨M_keep, hMp_ev, hMp_deg⟩ :=
                ih_k (V.erase u) P_keep hV_er (hml_sub (!bk)) (hvars_sub (!bk)) hfat_keep
              let g : TwinPoly F n :=
                if bk then MvPolynomial.X (posVar n u) else MvPolynomial.X (negVar n u)
              have hg_eval : ∀ α : Fin n → Bool, evalTwin α g = if α u = bk then 1 else 0 := by
                intro α; dsimp only [g, evalTwin]
                cases bk
                · simp only [Bool.false_eq_true, ↓reduceIte, MvPolynomial.eval_X, twinAssign,
                    negVar, show ¬ n + u.val < n by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
                  cases α u <;> simp
                · simp only [↓reduceIte, MvPolynomial.eval_X, twinAssign, posVar, u.isLt,
                    ↓reduceDIte]
              have hg_deg : twinDeg g ≤ 1 := by
                dsimp only [g, twinDeg, AlgebraicProofCore.polyDeg]
                split_ifs <;> simp [MvPolynomial.totalDegree_X]
              let M : PDL F n s := ⟨pdlGuardMul g M_kill ++ M_keep.rules, M_keep.defaultOut⟩
              refine ⟨M, fun α => ?_, ?_⟩
              · dsimp only [PDL.eval, M]
                rw [pdlEvalRules_append, pdlEvalRules_guardMul, hg_eval]
                by_cases hab : α u = bk
                · split_ifs with hne
                  · rw [hMk_ev α, pdlRestrictVar_eval]
                    have hupd : updateFinAssign α u bk = α := by
                      funext i; dsimp only [updateFinAssign]; split_ifs with hi
                      · subst hi; exact hab.symm
                      · rfl
                    rw [hupd]; rfl
                  · exfalso; exact hne (by simp)
                · split_ifs with hne
                  · exfalso; exact hne (by simp)
                  · rw [← PDL.eval, hMp_ev α, pdlRestrictVar_eval]
                    have hupd : updateFinAssign α u (!bk) = α := by
                      funext i; dsimp only [updateFinAssign]; split_ifs with hi
                      · subst hi
                        cases hα : α u <;> cases hbk : bk <;>
                          simp only [hα, hbk, Bool.not_false, Bool.not_true] at hab ⊢
                        · exact (hab trivial).elim
                        · exact (hab trivial).elim
                      · rfl
                    rw [hupd]; rfl
              · rw [pdlDeg_le_iff]
                intro x hx
                rcases List.mem_append.mp hx with hx1 | hx2
                · exact le_trans (pdlGuardMul_deg_le g M_kill x hx1) (by omega)
                · exact (pdlDeg_le_iff M_keep (d₀ + (t + 1))).mp hMp_deg x hx2
  -- Apply `hrec` to `P := pdlMultilinear L` with `t = T = r * B` and `V = Finset.univ`.
  let P₀ := pdlMultilinear L
  have hP₀_size : pdlFatCount d₀ P₀ ≤ L.size := by
    dsimp only [pdlFatCount, P₀, pdlMultilinear, PDL.size]; rw [List.map_map]
    have hgen : ∀ rs : List (TwinPoly F n × (Fin s → Bool)),
        (rs.map fun r => (fatMonomials d₀ (mlTwinPoly r.1)).card).sum ≤
        (rs.map fun r => twinLineSize r.1).sum := by
      intro rs; induction rs with
      | nil => simp
      | cons r0 rt ihg =>
          simp only [List.map_cons, List.sum_cons]
          have h1 : (fatMonomials d₀ (mlTwinPoly r0.1)).card ≤ twinLineSize r0.1 :=
            le_trans (Finset.card_filter_le _ _)
              (le_trans (twinSize_mlTwinPoly_le r0.1) (le_max_right 1 _))
          exact Nat.add_le_add h1 ihg
    exact le_trans (hgen L.rules) (Nat.le_succ _)
  have hr_mul : 2 * n ≤ r * d₀ := by
    dsimp only [r]
    have hdiv := Nat.div_add_mod (2 * n) d₀
    have hmod := Nat.mod_lt (2 * n) (by omega : 0 < d₀)
    nlinarith
  have hhalf : 2 * (2 * n - d₀) ^ r ≤ (2 * n) ^ r :=
    nat_bernoulli_halving hd₀_le (Nat.succ_le_succ (Nat.zero_le _)) hr_mul
  have hpowB : 2 ^ B * (2 * n - d₀) ^ T ≤ (2 * n) ^ T := by
    dsimp only [T]
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left hhalf B
  have hlog : L.size + 1 < 2 ^ B := Nat.lt_pow_succ_log_self (by decide) (L.size + 1)
  have hfat0 : (2 * n - d₀) ^ T * pdlFatCount d₀ P₀ < (2 * n) ^ T := by
    by_cases h2nd0 : 2 * n - d₀ = 0
    · have hTpos : 0 < T := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      rw [h2nd0, zero_pow (by omega), zero_mul]
      exact Nat.pow_pos (by omega : 0 < 2 * n)
    · have hpow_pos : 0 < (2 * n - d₀) ^ T := Nat.pow_pos (by omega)
      calc (2 * n - d₀) ^ T * pdlFatCount d₀ P₀
          ≤ (2 * n - d₀) ^ T * L.size := Nat.mul_le_mul_left _ hP₀_size
        _ < (2 * n - d₀) ^ T * 2 ^ B := Nat.mul_lt_mul_of_pos_left (by omega) hpow_pos
        _ = 2 ^ B * (2 * n - d₀) ^ T := mul_comm _ _
        _ ≤ (2 * n) ^ T := hpowB
  obtain ⟨M, hMev, hMdeg⟩ := hrec T n Finset.univ P₀ (by simp)
    (fun rule hr m hm v => by
      rcases List.mem_map.mp hr with ⟨r₀, _, rfl⟩
      exact mlTwinPoly_isMultilinear r₀.1 hm v)
    (fun _ _ x _ => Finset.mem_univ x) hfat0
  exact ⟨M, fun α => (hMev α).trans (pdlMultilinear_eval L α), hMdeg⟩

/-- **BHKS Theorem 6 (Exponential Size Lower Bound from Degree Lower Bound,
`pdl_size_degree_tradeoff`):**
Over any field `F`, if every `PDL F n s` computing `f` requires degree `≥ k` (with `1 ≤ n`),
then every `PDL F n s` `L` computing `f` satisfies `2 ^ (k ^ 2 / (72 * n)) ≤ 2 * (L.size + 1)`. -/
theorem pdl_size_degree_tradeoff {F : Type} [Field F] {n s k : Nat} (hn : 1 ≤ n)
    (f : (Fin n → Bool) → (Fin s → Bool))
    (hdegLB : ∀ M : PDL F n s, (∀ α, M.eval α = f α) → k ≤ M.deg)
    (L : PDL F n s) (hL : ∀ α, L.eval α = f α) :
    2 ^ (k ^ 2 / (72 * n)) ≤ 2 * (L.size + 1) := by
  let B := Nat.log 2 (L.size + 1) + 1
  have h2B : 2 ^ (B - 1) ≤ L.size + 1 := Nat.pow_log_le_self 2 (by omega : L.size + 1 ≠ 0)
  have h2B_le : 2 ^ B ≤ 2 * (L.size + 1) := by
    have hsucc : 2 ^ B = 2 * 2 ^ (B - 1) := by
      dsimp only [B]; rw [Nat.add_sub_cancel, pow_succ, mul_comm]
    omega
  -- `k ≤ 2 * n` because `pdlMultilinear L` computes `f` with degree `≤ 2 * n`.
  have hk_le_2n : k ≤ 2 * n := by
    have hml_deg : (pdlMultilinear L).deg ≤ 2 * n := by
      rw [pdlDeg_le_iff]
      intro r hr
      rcases List.mem_map.mp hr with ⟨r₀, _, rfl⟩
      dsimp only [twinDeg, MvPolynomial.totalDegree]
      refine Finset.sup_le fun m hm => ?_
      rcases Finset.mem_image.mp (mlTwinPoly_support_subset r₀.1 hm) with ⟨m₀, _, rfl⟩
      rw [mlExp_deg_eq_card]
      exact le_trans (Finset.card_le_univ _) (by simp)
    exact le_trans (hdegLB (pdlMultilinear L) (fun α => (pdlMultilinear_eval L α).trans (hL α))) hml_deg
  by_cases hBbig : 2 * n ≤ B
  · have hq_le : k ^ 2 / (72 * n) ≤ B := by
      have hk2 : k ^ 2 ≤ (2 * n) * (2 * n) := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul hk_le_2n hk_le_2n
      exact Nat.div_le_of_le_mul (by nlinarith)
    exact le_trans (Nat.pow_le_pow_right (by decide) hq_le) h2B_le
  let d₀ := Nat.sqrt (2 * n * B) + 1
  obtain ⟨M, hMev, hMdeg⟩ := pdl_size_degree_reduction L (d₀ := d₀) (by omega)
  have hkM : k ≤ M.deg := hdegLB M (fun α => (hMev α).trans (hL α))
  have hdivB : 2 * n / d₀ * B ≤ d₀ := by
    have hlt_sq : 2 * n * B < d₀ * d₀ := Nat.lt_succ_sqrt (2 * n * B)
    have hmul : (2 * n / d₀ * B) * d₀ ≤ 2 * n * B := by
      calc (2 * n / d₀ * B) * d₀ = (2 * n / d₀ * d₀) * B := by ring
        _ ≤ 2 * n * B := Nat.mul_le_mul_right B (Nat.div_mul_le_self (2 * n) d₀)
    have hlt : 2 * n / d₀ * B < d₀ := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hmul hlt_sq)
    omega
  have hB_le_d0 : B ≤ d₀ := by
    have hBB : B * B ≤ 2 * n * B := Nat.mul_le_mul_right B (by omega)
    have hsq : B ≤ Nat.sqrt (2 * n * B) := Nat.le_sqrt.mpr hBB
    omega
  have hk_le_3d0 : k ≤ 3 * d₀ := by
    have : M.deg ≤ d₀ + (2 * n / d₀ * B + B) := by
      simpa [Nat.add_mul, one_mul] using hMdeg
    omega
  have hsqrt_le : d₀ * d₀ ≤ 4 * (2 * n * B) := by
    have h1 : 1 ≤ Nat.sqrt (2 * n * B) := Nat.le_sqrt.mpr (by dsimp [B]; nlinarith)
    have h2 : Nat.sqrt (2 * n * B) * Nat.sqrt (2 * n * B) ≤ 2 * n * B := Nat.sqrt_le _
    dsimp only [d₀]; nlinarith
  have hk2_le : k ^ 2 ≤ 72 * n * B := by
    have h1 : k ^ 2 ≤ 9 * (d₀ * d₀) := by rw [Nat.pow_two]; nlinarith
    have h2 : 9 * (d₀ * d₀) ≤ 9 * (4 * (2 * n * B)) := Nat.mul_le_mul_left 9 hsqrt_le
    nlinarith
  have hq_le : k ^ 2 / (72 * n) ≤ B := Nat.div_le_of_le_mul (by nlinarith)
  exact le_trans (Nat.pow_le_pow_right (by decide) hq_le) h2B_le

/-- **BHKS Theorem 7 (Q-PC(F) Size–Degree Trade-Off, `qpc_size_degree_tradeoff`):**
Over any field `F`, for a `d`-block `BlockQBF n d` (`1 ≤ n`, `1 ≤ d`), if every normal-form
`Q-PC(F)` refutation of `Φ` requires existential degree `≥ k`, then every `Q-PC(F)` refutation
`π` of `Φ` satisfies
`2 ^ (k ^ 2 / (72 * d ^ 3 * n)) ≤ 4 * (((n + 3) * (π.size + 1) ^ 3) ^ 2 + 1) + 4`,
i.e., `|π| = exp(Ω(k² / (d³ n)))`. -/
theorem qpc_size_degree_tradeoff {F : Type} [Field F] {n d k : Nat} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (Φ : BlockQBF n d)
    (hdegLB : ∀ π' : NormalQPCProof F Φ, k ≤ π'.existDeg)
    (π : QPCProof F Φ) :
    2 ^ (k ^ 2 / (72 * d ^ 3 * n)) ≤ 4 * (((n + 3) * (π.size + 1) ^ 3) ^ 2 + 1) + 4 := by
  obtain ⟨L, hL_corr, hL_sz, _⟩ := qpc_to_pdl π
  let S := ((n + 3) * (π.size + 1) ^ 3) ^ 2 + 1
  -- Every PDL computing `L.eval` preserves causality and winning, and after projecting away
  -- non-existential or final-block variables gives a `CorrectFor Φ` PDL of no larger degree.
  have hL_degLB : ∀ M : PDL F n n, (∀ α, M.eval α = L.eval α) → k ≤ d * M.deg := by
    intro M hMev
    -- Substitute every variable NOT in existential blocks `< 2 * d` by `false` in `M`!
    let dropBad : Fin n → Option Bool :=
      fun v => if Φ.isExist v = true ∧ (Φ.blockOf v).val < 2 * d then none else some false
    let M' : PDL F n n := ⟨M.rules.map fun r => (substTwinPartial dropBad r.1, r.2), M.defaultOut⟩
    have hM'_eval : ∀ α : Fin n → Bool, M'.eval α = L.eval (overrideAssign α dropBad) := by
      intro α; dsimp only [PDL.eval, M']
      have hgen : ∀ rs : List (TwinPoly F n × (Fin n → Bool)),
          pdlEvalRules α M.defaultOut (rs.map fun r => (substTwinPartial dropBad r.1, r.2)) =
            pdlEvalRules (overrideAssign α dropBad) M.defaultOut rs := by
        intro rs; induction rs with
        | nil => rfl
        | cons r rest ih =>
            rw [List.map_cons]; dsimp only [pdlEvalRules]
            rw [evalTwin_substTwinPartial, ih]
      rw [hgen M.rules]; exact hMev (overrideAssign α dropBad)
    have hM'_eq : ∀ α : Fin n → Bool, ∀ u : Fin n, Φ.isUniv u = true → M'.eval α u = L.eval α u := by
      intro α u hu; rw [hM'_eval α]
      refine hL_corr.causal (overrideAssign α dropBad) α u hu fun x hx hlt => ?_
      have hlt2d : (Φ.blockOf x).val < 2 * d := by
        have := (Φ.blockOf u).isLt; omega
      dsimp only [overrideAssign, dropBad]; simp [hx, hlt2d]
    have hM'_corr : M'.CorrectFor Φ := by
      refine ⟨fun r hr v hv => ?_, fun α β u hu hagree => ?_, fun α => ?_⟩
      · rcases List.mem_map.mp hr with ⟨r₀, _, rfl⟩
        have hv' := (Finset.mem_filter.mp (twinPolyVars_substTwinPartial_subset dropBad r₀.1 hv)).2
        dsimp only [dropBad] at hv'
        by_contra hnot; simp [hnot] at hv'
      · rw [hM'_eq α u hu, hM'_eq β u hu]; exact hL_corr.causal α β u hu hagree
      · have hcomb : Φ.combineAssign α (M'.eval α) = Φ.combineAssign α (L.eval α) := by
          funext v; dsimp only [BlockQBF.combineAssign]
          split_ifs with hv
          · rfl
          · have huv : Φ.isUniv v = true := by
              have hne := BlockQBF.isExist_eq_not_isUniv Φ v
              cases hq : Φ.isUniv v <;> simp_all
            exact hM'_eq α v huv
        rw [hcomb]; exact hL_corr.wins α
    have hM'_deg : M'.deg ≤ M.deg := by
      rw [pdlDeg_le_iff]
      intro r hr
      rcases List.mem_map.mp hr with ⟨r₀, hr₀, rfl⟩
      exact le_trans (twinDeg_substTwinPartial_le dropBad r₀.1)
        ((pdlDeg_le_iff M M.deg).mp (le_refl _) r₀ hr₀)
    obtain ⟨π', _, hπ'_deg⟩ := pdl_to_qpc hM'_corr
    exact le_trans (hdegLB π') (le_trans hπ'_deg (Nat.mul_le_mul_left d hM'_deg))
  -- Apply Theorem 6 (`pdl_size_degree_tradeoff`) to `L` with degree lower bound `k' := (k + d - 1) / d`!
  let k' := (k + d - 1) / d
  have hk'_lb : ∀ M : PDL F n n, (∀ α, M.eval α = L.eval α) → k' ≤ M.deg := by
    intro M hMev
    have h1 := hL_degLB M hMev
    by_contra hlt
    have hge : M.deg + 1 ≤ (k + d - 1) / d := by dsimp only [k'] at hlt; omega
    have hmul := Nat.mul_le_mul_left d hge
    have hdm := Nat.mul_div_le (k + d - 1) d
    have hle : d * M.deg + d ≤ k + d - 1 := by
      rw [← Nat.mul_add_one]; exact le_trans hmul hdm
    omega
  have htr := pdl_size_degree_tradeoff hn L.eval hk'_lb L (fun _ => rfl)
  -- `2 ^ (k'^2 / (72 * n)) ≤ 2 * (L.size + 1) ≤ 2 * (S ^ d + 1) ≤ (4 * S + 4) ^ d`!
  have hpow_d : (2 ^ (k ^ 2 / (72 * d ^ 3 * n))) ^ d ≤ (4 * S + 4) ^ d := by
    have hexp_le : k ^ 2 / (72 * d ^ 3 * n) * d ≤ k' ^ 2 / (72 * n) := by
      have hk_le_dk' : k ≤ d * k' := by
        dsimp only [k']
        have hdiv := Nat.div_add_mod (k + d - 1) d
        have hmod := Nat.mod_lt (k + d - 1) (by omega : 0 < d)
        omega
      have h1 : k ^ 2 / (72 * d ^ 3 * n) * d * (72 * n) ≤ k' ^ 2 := by
        have hmul : k ^ 2 / (72 * d ^ 3 * n) * (72 * d ^ 3 * n) ≤ k ^ 2 :=
          Nat.div_mul_le_self _ _
        have hsq : k ^ 2 ≤ d ^ 2 * k' ^ 2 := by
          rw [← mul_pow]; exact Nat.pow_le_pow_left hk_le_dk' 2
        have h3 : d ^ 2 * (k ^ 2 / (72 * d ^ 3 * n) * d * (72 * n)) =
            k ^ 2 / (72 * d ^ 3 * n) * (72 * d ^ 3 * n) := by ring
        have hd2_pos : 0 < d ^ 2 := Nat.pow_pos (by omega)
        exact Nat.le_of_mul_le_mul_left (by rw [h3]; exact le_trans hmul hsq) hd2_pos
      exact Nat.le_div_iff_mul_le (by omega) |>.mpr h1
    have hS_ge2 : 2 ≤ S := by
      dsimp only [S]
      have hbase : 0 < (n + 3) * (π.size + 1) ^ 3 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have hsq : 1 ≤ ((n + 3) * (π.size + 1) ^ 3) ^ 2 := Nat.pow_pos hbase
      omega
    have h2S : 2 * (L.size + 1) ≤ (4 * S + 4) ^ d := by
      have h1 : L.size + 1 ≤ S ^ d + 1 := by
        change L.size ≤ S ^ d at hL_sz; omega
      have h2 : 2 * (S ^ d + 1) ≤ (4 * S + 4) ^ d := by
        have hSd_pos : 1 ≤ S ^ d := Nat.pow_pos (by omega)
        have h4d : 4 ^ d * S ^ d = (4 * S) ^ d := (mul_pow 4 S d).symm
        have h4ge : 4 ≤ 4 ^ d := by
          calc 4 = 4 ^ 1 := (pow_one 4).symm
            _ ≤ 4 ^ d := Nat.pow_le_pow_right (by decide) hd
        calc 2 * (S ^ d + 1) ≤ 4 * S ^ d := by omega
          _ ≤ 4 ^ d * S ^ d := Nat.mul_le_mul_right _ h4ge
          _ = (4 * S) ^ d := h4d
          _ ≤ (4 * S + 4) ^ d := Nat.pow_le_pow_left (by omega) d
      exact le_trans (Nat.mul_le_mul_left 2 h1) h2
    calc (2 ^ (k ^ 2 / (72 * d ^ 3 * n))) ^ d
        = 2 ^ (k ^ 2 / (72 * d ^ 3 * n) * d) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (k' ^ 2 / (72 * n)) := Nat.pow_le_pow_right (by decide) hexp_le
      _ ≤ 2 * (L.size + 1) := htr
      _ ≤ (4 * S + 4) ^ d := h2S
  -- Take `d`-th roots (`a ^ d ≤ b ^ d → a ≤ b` for `1 ≤ d`).
  by_contra hgt
  have hlt : 4 * S + 4 < 2 ^ (k ^ 2 / (72 * d ^ 3 * n)) := by omega
  have hpow_lt : (4 * S + 4) ^ d < (2 ^ (k ^ 2 / (72 * d ^ 3 * n))) ^ d :=
    Nat.pow_lt_pow_left hlt (by omega)
  omega

/-! ## Section 2: Concrete Degree & Exponential Size Lower Bounds (BHKS Propositions 8–18) -/

/-- Acyclic Boolean NAND circuit over `n` input wires `0..n-1` with `gates.length` internal NAND
wires `n..n + gates.length - 1` and designated output wire `outWire`. -/
structure NandCircuit (n : Nat) where
  gates : List (Nat × Nat)
  wf : ∀ k : Nat, (hk : k < gates.length) → (gates[k]'hk).1 < n + k ∧ (gates[k]'hk).2 < n + k
  outWire : Nat

/-- Sequentially evaluate NAND gates starting from an initial wire-value table `vals`. -/
def evalNandGates : List (Nat × Nat) → List Bool → List Bool
  | [], vals => vals
  | (a, b) :: gs, vals =>
      evalNandGates gs (vals ++ [!(vals.getD a false && vals.getD b false)])

/-- Full wire-value table of `C : NandCircuit n` on input `α : Fin n → Bool`. -/
def NandCircuit.allWires {n : Nat} (C : NandCircuit n) (α : Fin n → Bool) : List Bool :=
  evalNandGates C.gates ((List.finRange n).map α)

/-- Boolean output of `C : NandCircuit n` on input `α : Fin n → Bool`. -/
def NandCircuit.eval {n : Nat} (C : NandCircuit n) (α : Fin n → Bool) : Bool :=
  (C.allWires α).getD C.outWire false

/-- Length of `evalNandGates gs vals` equals `vals.length + gs.length`. -/
theorem evalNandGates_length (gs : List (Nat × Nat)) (vals : List Bool) :
    (evalNandGates gs vals).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalNandGates]
  | cons g rest ih =>
      rcases g with ⟨a, b⟩; dsimp only [evalNandGates]
      rw [ih]; simp; omega

private theorem evalNandGates_prefix (gs : List (Nat × Nat)) (vals : List Bool) {i : Nat}
    (hi : i < vals.length) :
    (evalNandGates gs vals).getD i false = vals.getD i false := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g rest ih =>
      rcases g with ⟨a, b⟩; dsimp only [evalNandGates]
      rw [ih _ (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Wire-table specification for `C.allWires α` across inputs and internal NAND gates. -/
theorem nandCircuit_allWires_spec {n : Nat} (C : NandCircuit n) (α : Fin n → Bool) :
    (C.allWires α).length = n + C.gates.length ∧
    (∀ i : Fin n, (C.allWires α).getD i.val false = α i) ∧
    (∀ k : Nat, (hk : k < C.gates.length) →
      (C.allWires α).getD (n + k) false =
        !((C.allWires α).getD (C.gates[k]'hk).1 false &&
          (C.allWires α).getD (C.gates[k]'hk).2 false)) := by
  have hlen0 : ((List.finRange n).map α).length = n := by simp
  refine ⟨by dsimp only [NandCircuit.allWires]; rw [evalNandGates_length, hlen0], fun i => ?_, fun k hk => ?_⟩
  · dsimp only [NandCircuit.allWires]
    rw [evalNandGates_prefix _ _ (by rw [hlen0]; exact i.isLt)]
    simp [List.getD_eq_getElem?_getD]
  · have hstep : ∀ (gs : List (Nat × Nat)) (vals : List Bool) (k : Nat) (hk : k < gs.length),
        (∀ j : Nat, (hj : j < gs.length) → (gs[j]'hj).1 < vals.length + j ∧ (gs[j]'hj).2 < vals.length + j) →
        (evalNandGates gs vals).getD (vals.length + k) false =
          !((evalNandGates gs vals).getD (gs[k]'hk).1 false &&
            (evalNandGates gs vals).getD (gs[k]'hk).2 false) := by
      intro gs; induction gs with
      | nil => intro _ _ hk; exact (Nat.not_lt_zero _ hk).elim
      | cons g rest ih =>
          rcases g with ⟨a, b⟩
          intro vals k hk hwf
          have hab := hwf 0 (Nat.zero_lt_succ _)
          dsimp only [List.getElem_cons_zero, Nat.add_zero] at hab
          let vals1 := vals ++ [!(vals.getD a false && vals.getD b false)]
          cases k with
          | zero =>
              dsimp only [evalNandGates, Nat.add_zero, List.getElem_cons_zero]
              rw [evalNandGates_prefix rest vals1 (by simp [vals1]),
                evalNandGates_prefix rest vals1 (by simp [vals1]; omega),
                evalNandGates_prefix rest vals1 (by simp [vals1]; omega)]
              have h1 : vals1.getD vals.length false = !(vals.getD a false && vals.getD b false) := by
                simp [vals1, List.getD_eq_getElem?_getD]
              have h2 : vals1.getD a false = vals.getD a false := by
                simp [vals1, List.getD_eq_getElem?_getD, List.getElem?_append_left hab.1]
              have h3 : vals1.getD b false = vals.getD b false := by
                simp [vals1, List.getD_eq_getElem?_getD, List.getElem?_append_left hab.2]
              rw [h1, h2, h3]
          | succ k' =>
              dsimp only [evalNandGates, List.getElem_cons_succ]
              have hidx : vals.length + (k' + 1) = vals1.length + k' := by simp [vals1]; omega
              rw [hidx]
              exact ih vals1 k' (Nat.lt_of_succ_lt_succ hk) fun j hj => by
                have hj1 := hwf (j + 1) (Nat.succ_lt_succ hj)
                simpa [vals1, Nat.add_assoc, Nat.add_comm 1 j] using hj1
    have h0 := hstep C.gates ((List.finRange n).map α) k hk (by simpa [hlen0] using C.wf)
    simpa only [NandCircuit.allWires, hlen0] using h0

/-- Map wire index `w < n + m` to variable index in `Fin (n + 1 + m)` (skipping universal `z = n`). -/
def nandWireVar (n m w : Nat) (hw : w < n + m) : Fin (n + 1 + m) :=
  if w < n then ⟨w, by omega⟩ else ⟨w + 1, by omega⟩

/-- **BHKS Definition 9 (`qCircuitBlockQBF` — `Q-f` Circuit-Consistency QBF):**
For any `C : NandCircuit n` with `C.outWire < n + C.gates.length`, constructs the false `1`-alternation
`BlockQBF (n + 1 + C.gates.length) 1` (`∃x_0..x_{n-1} ∀z ∃t_0..t_{m-1}`) asserting Tseitin gate
consistency together with `z ≠ t_out`, so the unique universal winning strategy is `z = C.eval x`. -/
def qCircuitBlockQBF {n : Nat} (C : NandCircuit n) (hout : C.outWire < n + C.gates.length) :
    BlockQBF (n + 1 + C.gates.length) 1 :=
  let m := C.gates.length
  let N := n + 1 + m
  let zVar : Fin N := ⟨n, by omega⟩
  let outVar : Fin N := nandWireVar n m C.outWire hout
  let gateClauses : List (Clause N) :=
    (List.finRange m).flatMap fun k =>
      let hk := k.isLt
      let hw := C.wf k.val hk
      let va := nandWireVar n m (C.gates[k.val]'hk).1 (by omega)
      let vb := nandWireVar n m (C.gates[k.val]'hk).2 (by omega)
      let vt : Fin N := ⟨n + 1 + k.val, by omega⟩
      [[⟨va, false⟩, ⟨vb, false⟩, ⟨vt, false⟩],
       [⟨va, true⟩, ⟨vt, true⟩],
       [⟨vb, true⟩, ⟨vt, true⟩]]
  { blockOf := fun v =>
      if v.val < n then ⟨0, by decide⟩
      else if v.val = n then ⟨1, by decide⟩
      else ⟨2, by decide⟩
    matrix := [[⟨zVar, true⟩, ⟨outVar, true⟩], [⟨zVar, false⟩, ⟨outVar, false⟩]] ++ gateClauses }

/-- Project a twin polynomial over `N = n + 1 + m` variables whose occurring base variables all
satisfy `v.val < n` down to `TwinPoly F n` without increasing size or degree. -/
noncomputable def projectTwinPoly {F : Type} [CommRing F] (n N : Nat) :
    TwinPoly F N →+* TwinPoly F n :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun w =>
    if w.val < N then
      if h : w.val < n then MvPolynomial.X (posVar n ⟨w.val, h⟩) else 0
    else
      if h : w.val - N < n then MvPolynomial.X (negVar n ⟨w.val - N, h⟩) else 0

private theorem projectTwinPoly_spec {F : Type} [CommRing F] {n N : Nat} (hnN : n ≤ N)
    (p : TwinPoly F N) (hvars : ∀ v ∈ twinPolyVars p, v.val < n) :
    twinSize (projectTwinPoly n N p) ≤ twinSize p ∧
    twinDeg (projectTwinPoly n N p) ≤ twinDeg p ∧
    ∀ (α : Fin n → Bool) (pad : Fin N → Bool),
      (∀ i : Fin n, pad ⟨i.val, lt_of_lt_of_le i.isLt hnN⟩ = α i) →
      evalTwin α (projectTwinPoly n N p) = evalTwin pad p := by
  classical
  -- Handle `n = 0` directly: `twinPolyVars p = ∅`, so `p` is constant (`twinDeg p = 0`, `twinSize ≤ 1`).
  cases n with
  | zero =>
      have hsupp : ∀ m ∈ p.support, m = 0 := by
        intro m hm; ext w
        by_contra hne
        have hmem : baseVar N w ∈ twinPolyVars p := by
          refine Finset.mem_image_of_mem (baseVar N) ?_
          rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
          exact ⟨m, MvPolynomial.mem_support_iff.mp hm, Finsupp.mem_support_iff.mpr hne⟩
        exact Nat.not_lt_zero _ (hvars _ hmem)
      have hp_eq : p = MvPolynomial.C (p.coeff 0) := by
        conv_lhs => rw [p.as_sum]
        by_cases h0 : (0 : Fin (2 * N) →₀ Nat) ∈ p.support
        · have hsub : p.support = {0} := Finset.ext fun m =>
            ⟨fun hm => Finset.mem_singleton.mpr (hsupp m hm), fun hm => (Finset.mem_singleton.mp hm) ▸ h0⟩
          rw [hsub, Finset.sum_singleton, MvPolynomial.monomial_zero']
        · have hem : p.support = ∅ := Finset.eq_empty_of_forall_notMem fun m hm => h0 (hsupp m hm ▸ hm)
          rw [hem, Finset.sum_empty]
          have hc0 : p.coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp h0
          rw [hc0, map_zero]
      rw [hp_eq]
      dsimp only [projectTwinPoly]
      rw [MvPolynomial.eval₂Hom_C]
      refine ⟨?_, ?_, fun α pad _ => ?_⟩
      · dsimp only [twinSize, AlgebraicProofCore.polySize]
        by_cases hc : p.coeff 0 = 0
        · simp [hc]
        · have hle1 : (MvPolynomial.C (p.coeff 0) : TwinPoly F 0).support.card ≤ 1 := by
            rw [← MvPolynomial.monomial_zero']
            exact le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)
          have hmem0 : (0 : Fin (2 * N) →₀ Nat) ∈ (MvPolynomial.C (p.coeff 0) : TwinPoly F N).support := by
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C]; simpa using hc
          have hge1 : 1 ≤ (MvPolynomial.C (p.coeff 0) : TwinPoly F N).support.card :=
            Finset.card_pos.mpr ⟨0, hmem0⟩
          omega
      · dsimp only [twinDeg, AlgebraicProofCore.polyDeg]
        simp [MvPolynomial.totalDegree_C]
      · simp [evalTwin]
  | succ n' =>
      let ren (w : Fin (2 * N)) : Fin (2 * (n' + 1)) :=
        if w.val < N then
          if h2 : w.val < n' + 1 then posVar (n' + 1) ⟨w.val, h2⟩ else ⟨0, by omega⟩
        else
          if h2 : w.val - N < n' + 1 then negVar (n' + 1) ⟨w.val - N, h2⟩ else ⟨0, by omega⟩
      have hw_lt : ∀ m₀ ∈ p.support, ∀ w ∈ m₀.support, (baseVar N w).val < n' + 1 := fun m₀ hm₀ w hw => by
        refine hvars (baseVar N w) (Finset.mem_image_of_mem (baseVar N) ?_)
        rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
        exact ⟨m₀, MvPolynomial.mem_support_iff.mp hm₀, hw⟩
      have hproj_eq : projectTwinPoly (n' + 1) N p = MvPolynomial.rename ren p := by
        conv_lhs => rw [p.as_sum, map_sum]
        conv_rhs => rw [p.as_sum, map_sum]
        refine Finset.sum_congr rfl fun m₀ hm₀ => ?_
        rw [MvPolynomial.monomial_eq, map_mul, map_mul]
        have hC1 : projectTwinPoly (n' + 1) N (MvPolynomial.C (p.coeff m₀)) = MvPolynomial.C (p.coeff m₀) := by
          dsimp only [projectTwinPoly]; rw [MvPolynomial.eval₂Hom_C]
        have hC2 : MvPolynomial.rename ren (MvPolynomial.C (p.coeff m₀)) = MvPolynomial.C (p.coeff m₀) :=
          MvPolynomial.rename_C ren _
        rw [hC1, hC2]; congr 1
        rw [Finsupp.prod, map_prod, map_prod]
        refine Finset.prod_congr rfl fun w hw => ?_
        rw [map_pow, map_pow, MvPolynomial.rename_X]
        congr 1
        have hblt := hw_lt m₀ hm₀ w hw
        dsimp only [projectTwinPoly, ren]; rw [MvPolynomial.eval₂Hom_X']
        by_cases h1 : w.val < N
        · have h2 : w.val < n' + 1 := by simpa [baseVar, h1] using hblt
          simp [h1, h2]
        · have h2 : w.val - N < n' + 1 := by simpa [baseVar, h1] using hblt
          simp [h1, h2]
      rw [hproj_eq]
      refine ⟨?_, MvPolynomial.totalDegree_rename_le ren p, fun α pad hpad => ?_⟩
      · dsimp only [twinSize]
        have hsub : (MvPolynomial.rename ren p).support ⊆ p.support.image (Finsupp.mapDomain ren) := by
          intro μ hμ
          have hsum : MvPolynomial.rename ren p =
              ∑ m₀ ∈ p.support, MvPolynomial.monomial (Finsupp.mapDomain ren m₀) (p.coeff m₀) := by
            conv_lhs => rw [p.as_sum, map_sum]
            exact Finset.sum_congr rfl fun m₀ _ => MvPolynomial.rename_monomial ren m₀ (p.coeff m₀)
          rw [hsum] at hμ
          rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hμ) with ⟨m₀, hm₀, hmon⟩
          obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmon)
          exact Finset.mem_image_of_mem _ hm₀
        exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
      · dsimp only [evalTwin]
        rw [MvPolynomial.eval_rename]
        rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
        refine Finset.sum_congr rfl fun m₀ hm₀ => ?_
        congr 1; refine Finset.prod_congr rfl fun w hw => ?_
        congr 1
        have hblt := hw_lt m₀ hm₀ w hw
        dsimp only [Function.comp, ren, twinAssign]
        by_cases h1 : w.val < N
        · have h2 : w.val < n' + 1 := by simpa [baseVar, h1] using hblt
          simp only [h1, h2, ↓reduceIte, ↓reduceDIte, posVar]
          rw [hpad ⟨w.val, h2⟩]
        · have h2 : w.val - N < n' + 1 := by simpa [baseVar, h1] using hblt
          have hnlt : ¬ (n' + 1) + (w.val - N) < n' + 1 := by omega
          simp only [h1, h2, ↓reduceIte, ↓reduceDIte, negVar, hnlt, Nat.add_sub_cancel_left]
          rw [hpad ⟨w.val - N, h2⟩]

/-- **BHKS Definition 9 (`qpc_qCircuit_extracts_pdl`):**
From any `Q-PC(F)` refutation `π` of `qCircuitBlockQBF C hout`, extracting a winning `PDL` via
Theorem 3 (`qpc_to_pdl`) and projecting to the `n` input variables produces an explicit
`PDL F n 1` computing `C.eval` of size `≤ ((n + 1 + C.gates.length + 3) * (π.size + 1) ^ 3) ^ 2 + 1`. -/
theorem qpc_qCircuit_extracts_pdl {F : Type} [Field F] {n : Nat} (C : NandCircuit n)
    (hout : C.outWire < n + C.gates.length) (π : QPCProof F (qCircuitBlockQBF C hout)) :
    ∃ Lf : PDL F n 1,
      (∀ α : Fin n → Bool, Lf.eval α 0 = C.eval α) ∧
      Lf.size ≤ ((n + 1 + C.gates.length + 3) * (π.size + 1) ^ 3) ^ 2 + 1 := by
  let m := C.gates.length
  let N := n + 1 + m
  let Φ := qCircuitBlockQBF C hout
  obtain ⟨L, hL_corr, hL_sz, _⟩ := qpc_to_pdl π
  let zVar : Fin N := ⟨n, by omega⟩
  let Lf : PDL F n 1 :=
    { rules := L.rules.map fun r => (projectTwinPoly n N r.1, fun _ => r.2 zVar)
      defaultOut := fun _ => L.defaultOut zVar }
  have hvars_lt : ∀ r ∈ L.rules, ∀ v ∈ twinPolyVars r.1, v.val < n := by
    intro r hr v hv
    have hnf := (hL_corr.exist_only r hr v hv).2
    dsimp only [Φ, qCircuitBlockQBF] at hnf
    by_cases hlt : v.val < n
    · exact hlt
    · by_cases heq : v.val = n
      · have h1 := (hL_corr.exist_only r hr v hv).1
        dsimp only [BlockQBF.isExist, Φ, qCircuitBlockQBF] at h1
        simp [heq] at h1
      · simp [hlt, heq] at hnf
  have hLf_sz : Lf.size ≤ L.size := by
    dsimp only [PDL.size, Lf]; rw [List.map_map]
    have hgen : ∀ rs : List (TwinPoly F N × (Fin N → Bool)), (∀ r ∈ rs, r ∈ L.rules) →
        (rs.map fun r => twinLineSize (projectTwinPoly n N r.1)).sum ≤
        (rs.map fun r => twinLineSize r.1).sum := by
      intro rs; induction rs with
      | nil => intro _; simp
      | cons r rest ih =>
          intro hsub; simp only [List.map_cons, List.sum_cons]
          have h1 := (projectTwinPoly_spec (by omega : n ≤ N) r.1 (hvars_lt r (hsub r List.mem_cons_self))).1
          exact Nat.add_le_add (max_le_max (le_refl 1) h1)
            (ih fun x hx => hsub x (List.mem_cons_of_mem r hx))
    exact Nat.add_le_add_right (hgen L.rules fun _ h => h) 1
  refine ⟨Lf, fun α => ?_, le_trans hLf_sz (by simpa [N] using hL_sz)⟩
  -- Set existential assignment `pad α` with `x_i = α i` (`i < n`) and `t_k = (C.allWires α)[n + k]`.
  let pad : Fin N → Bool := fun v =>
    if h : v.val < n then α ⟨v.val, h⟩
    else if v.val = n then false
    else (C.allWires α).getD (v.val - 1) false
  have hpad_in : ∀ i : Fin n, pad ⟨i.val, by omega⟩ = α i := fun i => by simp [pad, i.isLt]
  have hLf_eq : Lf.eval α 0 = L.eval pad zVar := by
    dsimp only [PDL.eval, Lf]
    have hgen : ∀ rs : List (TwinPoly F N × (Fin N → Bool)), (∀ r ∈ rs, r ∈ L.rules) →
        pdlEvalRules α (fun _ => L.defaultOut zVar)
          (rs.map fun r => (projectTwinPoly n N r.1, fun _ : Fin 1 => r.2 zVar)) 0 =
        pdlEvalRules pad L.defaultOut rs zVar := by
      intro rs; induction rs with
      | nil => intro _; rfl
      | cons r rest ih =>
          intro hsub; rw [List.map_cons]; dsimp only [pdlEvalRules]
          have hev := (projectTwinPoly_spec (by omega : n ≤ N) r.1
            (hvars_lt r (hsub r List.mem_cons_self))).2.2 α pad hpad_in
          rw [hev]
          split_ifs
          · rfl
          · exact ih fun x hx => hsub x (List.mem_cons_of_mem r hx)
    exact hgen L.rules fun _ h => h
  rw [hLf_eq]
  -- Show `comb := Φ.combineAssign pad (L.eval pad)` satisfies all Tseitin gate clauses, so the
  -- output mismatch clauses force `L.eval pad zVar = C.eval α`.
  let comb := Φ.combineAssign pad (L.eval pad)
  have hspec := nandCircuit_allWires_spec C α
  have hwire_val : ∀ (w : Nat) (hw : w < n + m),
      comb (nandWireVar n m w hw) = (C.allWires α).getD w false := by
    intro w hw; dsimp only [comb, BlockQBF.combineAssign, Φ, qCircuitBlockQBF, nandWireVar]
    by_cases hlt : w < n
    · simp only [hlt, ↓reduceIte, BlockQBF.isExist]
      have h0 : (0 : Nat) % 2 = 0 := rfl
      simp only [decide_true, ↓reduceIte, pad, hlt, ↓reduceDIte]
      exact (hspec.2.1 ⟨w, hlt⟩).symm
    · have hne1 : ¬ w + 1 < n := by omega
      have hne2 : ¬ w + 1 = n := by omega
      simp only [hlt, ↓reduceIte, BlockQBF.isExist, hne1, hne2, decide_true, pad, ↓reduceDIte,
        Nat.add_sub_cancel]
  have hwins := hL_corr.wins pad
  change Φ.matrix.eval comb = false at hwins
  dsimp only [Φ, qCircuitBlockQBF, PNP.PigeonholeTreeResolution.CNF.eval] at hwins
  rw [List.all_append] at hwins
  have hgates_true : ((List.finRange m).flatMap fun k =>
      let hk := k.isLt
      let hw := C.wf k.val hk
      let va := nandWireVar n m (C.gates[k.val]'hk).1 (by omega)
      let vb := nandWireVar n m (C.gates[k.val]'hk).2 (by omega)
      let vt : Fin N := ⟨n + 1 + k.val, by omega⟩
      ([[⟨va, false⟩, ⟨vb, false⟩, ⟨vt, false⟩],
        [⟨va, true⟩, ⟨vt, true⟩],
        [⟨vb, true⟩, ⟨vt, true⟩]] : List (Clause N))).all (fun c => c.eval comb) = true := by
    rw [List.all_flatMap]
    refine List.all_eq_true.mpr fun k _ => ?_
    have hk := k.isLt
    have hw := C.wf k.val hk
    have ha_eq := hwire_val (C.gates[k.val]'hk).1 (by omega)
    have hb_eq := hwire_val (C.gates[k.val]'hk).2 (by omega)
    have ht_eq : comb ⟨n + 1 + k.val, by omega⟩ = (C.allWires α).getD (n + k.val) false := by
      dsimp only [comb, BlockQBF.combineAssign, BlockQBF.isExist, Φ, qCircuitBlockQBF]
      have h1 : ¬ n + 1 + k.val < n := by omega
      have h2 : ¬ n + 1 + k.val = n := by omega
      simp only [h1, h2, ↓reduceIte, decide_true, pad, ↓reduceDIte]
      congr 1; omega
    have hgate := hspec.2.2 k.val hk
    simp only [List.all_cons, List.all_nil, Bool.and_true, Clause.eval, List.any_cons, List.any_nil,
      Bool.or_false, Lit.eval, ha_eq, hb_eq, ht_eq, hgate]
    cases (C.allWires α).getD (C.gates[k.val]'hk).1 false <;>
      cases (C.allWires α).getD (C.gates[k.val]'hk).2 false <;> rfl
  rw [hgates_true, Bool.and_true] at hwins
  have hz_eq : comb ⟨n, by omega⟩ = L.eval pad zVar := by
    dsimp only [comb, BlockQBF.combineAssign, BlockQBF.isExist, Φ, qCircuitBlockQBF, zVar]
    simp
  have hout_eq : comb (nandWireVar n C.gates.length C.outWire hout) = C.eval α :=
    hwire_val C.outWire hout
  simp only [List.all_cons, List.all_nil, Bool.and_true, Clause.eval, List.any_cons, List.any_nil,
    Bool.or_false, Lit.eval] at hwins
  rw [hz_eq, hout_eq] at hwins
  cases h1 : L.eval pad zVar <;> cases h2 : C.eval α <;> simp [h1, h2] at hwins ⊢

/-! ### BHKS Lemma 13, Proposition 14, & Corollary 15 (Majority Over Arbitrary Fields) -/

/-- Boolean Hamming distance `|{i : α i ≠ β i}|` between two assignments on `Fin n`. -/
def hammingDistBool {n : Nat} (α β : Fin n → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin n => α i ≠ β i).card

/-- **BHKS Lemma 13 (`exists_close_nonzero_evalTwin`):**
Over ANY commutative ring `F`, for any base assignment `α : Fin n → Bool` and any twin polynomial
`p : TwinPoly F n` that is not identically zero on `{0, 1}^n` (`∃ γ, evalTwin γ p ≠ 0`), there
exists an assignment `β : Fin n → Bool` differing from `α` in at most `twinDeg p` variables
(`hammingDistBool α β ≤ twinDeg p`) such that `evalTwin β p ≠ 0`. -/
theorem exists_close_nonzero_evalTwin {F : Type} [CommRing F] {n : Nat}
    (α : Fin n → Bool) (p : TwinPoly F n) (hnz : ∃ γ : Fin n → Bool, evalTwin γ p ≠ 0) :
    ∃ β : Fin n → Bool, hammingDistBool α β ≤ twinDeg p ∧ evalTwin β p ≠ 0 := by
  classical
  obtain ⟨γ, hγ⟩ := hnz
  have : Nontrivial F := ⟨⟨evalTwin γ p, 0, hγ⟩⟩
  -- Opposite-polarity twin variable `flipVar i`: evaluates to `1` on `β` iff `β i ≠ α i`.
  let flipVar (i : Fin n) : Fin (2 * n) := if α i then negVar n i else posVar n i
  have hflip_base : ∀ i : Fin n, baseVar n (flipVar i) = i := fun i => by
    dsimp only [flipVar]; cases α i <;> simp [baseVar_posVar, baseVar_negVar]
  have hflip_eval : ∀ (β : Fin n → Bool) (i : Fin n),
      twinAssign (F := F) β (flipVar i) = if β i ≠ α i then 1 else 0 := fun β i => by
    dsimp only [flipVar, twinAssign, posVar, negVar]
    cases hα : α i
    · simp only [Bool.false_eq_true, ↓reduceIte, i.isLt, ↓reduceDIte]
      cases β i <;> simp
    · have hnot : ¬ n + i.val < n := by omega
      simp only [↓reduceIte, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      cases β i <;> simp
  -- Shift `p` into the `flipVar` basis (`C 1 + C (-1) * Xf = 1 - Xf`), then multilinearize.
  let shiftTerm (w : Fin (2 * n)) : TwinPoly F n :=
    let i := baseVar n w
    let Xf : TwinPoly F n := MvPolynomial.X (flipVar i)
    if (w.val < n) == α i then MvPolynomial.C (1 : F) + MvPolynomial.C (-1 : F) * Xf else Xf
  let shiftHom : TwinPoly F n →+* TwinPoly F n :=
    MvPolynomial.eval₂Hom MvPolynomial.C shiftTerm
  let q := mlTwinPoly (shiftHom p)
  have hq_eval : ∀ β : Fin n → Bool, evalTwin β q = evalTwin β p := fun β => by
    dsimp only [q]; rw [evalTwin_mlTwinPoly]
    dsimp only [evalTwin, shiftHom]
    conv_rhs => rw [p.as_sum]
    conv_lhs => rw [p.as_sum]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, map_mul, map_mul,
      MvPolynomial.eval_C]
    congr 1
    rw [Finsupp.prod, map_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [map_pow, map_pow, map_pow, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
    congr 1
    dsimp only [shiftTerm]
    by_cases hlt : w.val < n
    · have hi : baseVar n w = ⟨w.val, hlt⟩ := by simp [baseVar, hlt]
      rw [hi]; simp only [hlt, decide_true]
      cases hα : α ⟨w.val, hlt⟩ <;> cases hβ : β ⟨w.val, hlt⟩
      · rw [show (true == false) = false from rfl]
        simp only [Bool.false_eq_true, ↓reduceIte, MvPolynomial.eval_X, hflip_eval]
        simp [twinAssign, hlt, hα, hβ]
      · rw [show (true == false) = false from rfl]
        simp only [Bool.false_eq_true, ↓reduceIte, MvPolynomial.eval_X, hflip_eval]
        simp [twinAssign, hlt, hα, hβ]
      · simp only [beq_self_eq_true, ↓reduceIte, map_add, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, hflip_eval]; simp [twinAssign, hlt, hα, hβ]
      · simp only [beq_self_eq_true, ↓reduceIte, map_add, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, hflip_eval]; simp [twinAssign, hlt, hα, hβ]
    · have hi : baseVar n w = ⟨w.val - n, by omega⟩ := by simp [baseVar, hlt]
      rw [hi]; simp only [hlt, decide_false]
      cases hα : α ⟨w.val - n, by omega⟩ <;> cases hβ : β ⟨w.val - n, by omega⟩
      · simp only [beq_self_eq_true, ↓reduceIte, map_add, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, hflip_eval]; simp [twinAssign, hlt, hα, hβ]
      · simp only [beq_self_eq_true, ↓reduceIte, map_add, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, hflip_eval]; simp [twinAssign, hlt, hα, hβ]
      · simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MvPolynomial.eval_X,
          hflip_eval]; simp [twinAssign, hlt, hα, hβ]
      · simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MvPolynomial.eval_X,
          hflip_eval]; simp [twinAssign, hlt, hα, hβ]
  have hq_deg : twinDeg q ≤ twinDeg p := by
    refine le_trans (twinDeg_mlTwinPoly_le _) ?_
    dsimp only [twinDeg, AlgebraicProofCore.polyDeg, shiftHom]
    conv_lhs => rw [p.as_sum, map_sum]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun m hm => ?_)
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod, map_prod]
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
    have hsum_le : ∑ w ∈ m.support,
          (MvPolynomial.eval₂Hom MvPolynomial.C shiftTerm (MvPolynomial.X w ^ m w)).totalDegree ≤
        ∑ w ∈ m.support, m w := by
      refine Finset.sum_le_sum fun w _ => ?_
      rw [map_pow, MvPolynomial.eval₂Hom_X']
      refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
      have hd1 : (shiftTerm w).totalDegree ≤ 1 := by
        dsimp only [shiftTerm]; split_ifs
        · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
          · simp
          · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
            rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]
        · simp [MvPolynomial.totalDegree_X]
      exact le_trans (Nat.mul_le_mul_left _ hd1) (by omega)
    exact le_trans hsum_le (MvPolynomial.le_totalDegree hm)
  have hq_vars : ∀ m ∈ q.support, ∀ w ∈ m.support, w = flipVar (baseVar n w) := by
    intro m hm w hw
    have hvar : w ∈ (shiftHom p).vars := by
      rcases Finset.mem_image.mp (mlTwinPoly_support_subset _ hm) with ⟨m₀, hm₀, rfl⟩
      rw [mlExp_support] at hw
      rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
      exact ⟨m₀, MvPolynomial.mem_support_iff.mp hm₀, hw⟩
    -- Every variable occurring in `shiftHom p` lies in `Finset.univ.image flipVar`.
    have hsub : (shiftHom p).vars ⊆ Finset.univ.image flipVar := by
      dsimp only [shiftHom]
      conv_lhs => rw [p.as_sum, map_sum]
      refine Finset.Subset.trans (MvPolynomial.vars_sum_subset _ _) (Finset.biUnion_subset.mpr fun m₀ _ => ?_)
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C]
      refine Finset.Subset.trans (MvPolynomial.vars_mul _ _) (Finset.union_subset ?_ ?_)
      · rw [MvPolynomial.vars_C]; exact Finset.empty_subset _
      · rw [Finsupp.prod, map_prod]
        refine Finset.Subset.trans (MvPolynomial.vars_prod _) (Finset.biUnion_subset.mpr fun u _ => ?_)
        rw [map_pow, MvPolynomial.eval₂Hom_X']
        refine Finset.Subset.trans (MvPolynomial.vars_pow _ _) ?_
        dsimp only [shiftTerm]; split_ifs
        · refine Finset.Subset.trans (MvPolynomial.vars_add_subset _ _) (Finset.union_subset ?_ ?_)
          · rw [MvPolynomial.vars_C]; exact Finset.empty_subset _
          · refine Finset.Subset.trans (MvPolynomial.vars_mul _ _) (Finset.union_subset ?_ ?_)
            · rw [MvPolynomial.vars_C]; exact Finset.empty_subset _
            · rw [MvPolynomial.vars_X]
              exact Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · rw [MvPolynomial.vars_X]
          exact Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rcases Finset.mem_image.mp (hsub hvar) with ⟨i, _, rfl⟩
    rw [hflip_base i]
  have hq_ne : q.support.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty, MvPolynomial.support_eq_empty] at hem
    have := hq_eval γ; rw [hem] at this; simp [evalTwin] at this
    exact hγ this.symm
  obtain ⟨m₀, hm₀_supp, hm₀_min⟩ := Finset.exists_min_image q.support (fun m => m.support.card) hq_ne
  let β : Fin n → Bool := fun i => if flipVar i ∈ m₀.support then !α i else α i
  refine ⟨β, ?_, ?_⟩
  · -- `hammingDistBool α β ≤ m₀.support.card ≤ twinDeg q ≤ twinDeg p`.
    have hdist_sub : (Finset.univ.filter fun i : Fin n => α i ≠ β i) ⊆ m₀.support.image (baseVar n) := by
      intro i hi
      have hne : α i ≠ β i := (Finset.mem_filter.mp hi).2
      have hmem : flipVar i ∈ m₀.support := by
        by_contra hnot
        have hβi : β i = α i := by dsimp only [β]; split_ifs; rfl
        exact hne hβi.symm
      exact Finset.mem_image.mpr ⟨flipVar i, hmem, hflip_base i⟩
    have hcard_le : m₀.support.card ≤ twinDeg q := by
      have h1 : m₀.support.card = m₀.sum (fun _ e => e) := by
        rw [Finsupp.sum]
        have heq1 : ∀ w ∈ m₀.support, m₀ w = 1 := fun w hw => by
          have hle := mlTwinPoly_isMultilinear (shiftHom p) hm₀_supp w
          have hne := Finsupp.mem_support_iff.mp hw; omega
        rw [Finset.sum_congr rfl heq1, Finset.sum_const, smul_eq_mul, mul_one]
      rw [h1]; exact MvPolynomial.le_totalDegree hm₀_supp
    exact le_trans (le_trans (Finset.card_le_card hdist_sub) Finset.card_image_le)
      (le_trans hcard_le hq_deg)
  · -- At `β`, only `m₀` survives in `q.support`, evaluating to `q.coeff m₀ ≠ 0`.
    rw [← hq_eval β]; dsimp only [evalTwin]
    rw [MvPolynomial.eval_eq]
    rw [Finset.sum_eq_single m₀]
    · have hprod1 : ∏ w ∈ m₀.support, twinAssign (F := F) β w ^ m₀ w = 1 := by
        refine Finset.prod_eq_one fun w hw => ?_
        have hw_eq := hq_vars m₀ hm₀_supp w hw
        rw [hw_eq, hflip_eval β (baseVar n w)]
        have hmem : flipVar (baseVar n w) ∈ m₀.support := hw_eq ▸ hw
        have hne : β (baseVar n w) ≠ α (baseVar n w) := by
          dsimp only [β]; split_ifs; cases α (baseVar n w) <;> decide
        simp [hne]
      rw [hprod1, mul_one]; exact MvPolynomial.mem_support_iff.mp hm₀_supp
    · intro m hm hne_m
      -- Since `m₀` has minimal support size and both `m, m₀` are multilinear, `∃ w ∈ m.support \ m₀.support`.
      have hnot_sub : ¬ m.support ⊆ m₀.support := by
        intro hsub
        have hcard_eq : m.support = m₀.support :=
          Finset.eq_of_subset_of_card_le hsub (hm₀_min m hm)
        refine hne_m (Finsupp.ext fun w => ?_)
        by_cases hw : w ∈ m.support
        · have hw0 : w ∈ m₀.support := hcard_eq ▸ hw
          have h1 : m w ≤ 1 := mlTwinPoly_isMultilinear (shiftHom p) hm w
          have h2 : m₀ w ≤ 1 := mlTwinPoly_isMultilinear (shiftHom p) hm₀_supp w
          have hn1 := Finsupp.mem_support_iff.mp hw
          have hn2 := Finsupp.mem_support_iff.mp hw0
          omega
        · have hw0 : w ∉ m₀.support := fun h => hw (hcard_eq.symm ▸ h)
          rw [Finsupp.notMem_support_iff.mp hw, Finsupp.notMem_support_iff.mp hw0]
      obtain ⟨w, hwm, hwnot⟩ := Finset.not_subset.mp hnot_sub
      have hw_eq := hq_vars m hm w hwm
      have hzero : ∏ x ∈ m.support, twinAssign (F := F) β x ^ m x = 0 := by
        refine Finset.prod_eq_zero hwm ?_
        have hnot_f : flipVar (baseVar n w) ∉ m₀.support := hw_eq ▸ hwnot
        have heq_b : β (baseVar n w) = α (baseVar n w) := by
          dsimp only [β]; split_ifs; rfl
        have htw0 : twinAssign (F := F) β w = 0 := by
          rw [hw_eq, hflip_eval β (baseVar n w)]; simp [heq_b]
        rw [htw0, zero_pow (Finsupp.mem_support_iff.mp hwm)]
      rw [hzero, mul_zero]
    · intro hnot; exact (hnot hm₀_supp).elim

/-- Remove rules from a `PDL` whose guard polynomials vanish identically on `{0, 1}^n`, preserving
`eval` without increasing `deg`. -/
private theorem pdl_first_active_rule {F : Type} [Field F] {n s : Nat} (L : PDL F n s)
    {α₀ α₁ : Fin n → Bool} (hdiff : L.eval α₀ ≠ L.eval α₁) :
    ∃ r ∈ L.rules, (∃ γ : Fin n → Bool, evalTwin γ r.1 ≠ 0) ∧
      ∀ β : Fin n → Bool, evalTwin β r.1 ≠ 0 → L.eval β = r.2 := by
  dsimp only [PDL.eval] at hdiff ⊢
  have hgen : ∀ rs : List (TwinPoly F n × (Fin s → Bool)),
      pdlEvalRules α₀ L.defaultOut rs ≠ pdlEvalRules α₁ L.defaultOut rs →
      ∃ r ∈ rs, (∃ γ : Fin n → Bool, evalTwin γ r.1 ≠ 0) ∧
        ∀ β : Fin n → Bool, evalTwin β r.1 ≠ 0 → pdlEvalRules β L.defaultOut rs = r.2 := by
    intro rs; induction rs with
    | nil => intro h; exact (h rfl).elim
    | cons r rest ih =>
        intro hne
        by_cases hact : ∃ γ : Fin n → Bool, evalTwin γ r.1 ≠ 0
        · refine ⟨r, List.mem_cons_self, hact, fun β hβ => ?_⟩
          dsimp only [pdlEvalRules]; simp [hβ]
        · push Not at hact
          have h0 : ∀ β, pdlEvalRules β L.defaultOut (r :: rest) = pdlEvalRules β L.defaultOut rest := by
            intro β; dsimp only [pdlEvalRules]; simp [hact β]
          rw [h0 α₀, h0 α₁] at hne
          obtain ⟨r', hr', h1, h2⟩ := ih hne
          exact ⟨r', List.mem_cons_of_mem r hr', h1, fun β hβ => (h0 β).trans (h2 β hβ)⟩
  exact hgen L.rules hdiff

private theorem hammingDist_false_eq_weight {n : Nat} (β : Fin n → Bool) :
    hammingDistBool (fun _ => false) β = hammingWeight β := by
  dsimp only [hammingDistBool, hammingWeight]
  congr 1; ext i; cases β i <;> simp

private theorem hammingDist_true_add_weight {n : Nat} (β : Fin n → Bool) :
    hammingDistBool (fun _ => true) β + hammingWeight β = n := by
  dsimp only [hammingDistBool, hammingWeight]
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, ((if true ≠ β i then 1 else 0) + (if β i = true then 1 else 0)) =
      ∑ _ : Fin n, 1 := Finset.sum_congr rfl fun i _ => by cases β i <;> simp
  rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- **BHKS Proposition 14 (`pdl_maj_deg_lb`):**
Over EVERY field `F` (independent of characteristic), any `PDL F n 1` computing `majBool n`
has degree at least `n / 2`. -/
theorem pdl_maj_deg_lb {F : Type} [Field F] {n : Nat} (L : PDL F n 1)
    (hL : ∀ α : Fin n → Bool, L.eval α 0 = majBool n α) :
    n / 2 ≤ L.deg := by
  by_cases hn0 : n ≤ 1
  · omega
  have h0 : majBool n (fun _ => false) = false := by
    simp [majBool, hammingWeight]; omega
  have h1 : majBool n (fun _ => true) = true := by
    have hw : hammingWeight (fun _ : Fin n => true) = n := by simp [hammingWeight]
    simp [majBool, hw]; omega
  have hdiff : L.eval (fun _ => false) ≠ L.eval (fun _ => true) := fun heq => by
    have := congrFun heq 0; rw [hL, hL, h0, h1] at this; cases this
  obtain ⟨r, hr_mem, hr_nz, hr_fire⟩ := pdl_first_active_rule L hdiff
  have hr_deg : twinDeg r.1 ≤ L.deg := (pdlDeg_le_iff L L.deg).mp (le_refl _) r hr_mem
  cases hout : r.2 0
  · obtain ⟨β, hdist, hβ_nz⟩ := exists_close_nonzero_evalTwin (fun _ => true) r.1 hr_nz
    have hmaj_f : majBool n β = false := by
      rw [← hL β, hr_fire β hβ_nz, hout]
    have hlt : 2 * hammingWeight β < n := by
      simpa [majBool] using of_decide_eq_false hmaj_f
    have hsum := hammingDist_true_add_weight β
    omega
  · obtain ⟨β, hdist, hβ_nz⟩ := exists_close_nonzero_evalTwin (fun _ => false) r.1 hr_nz
    have hmaj_t : majBool n β = true := by
      rw [← hL β, hr_fire β hβ_nz, hout]
    have hge : n ≤ 2 * hammingWeight β := of_decide_eq_true hmaj_t
    rw [hammingDist_false_eq_weight] at hdist
    omega

/-- **BHKS Corollary 15 (`pdl_and_qpc_maj_exp_size_lb`):**
Over EVERY field `F`, any `PDL F n 1` computing `majBool n` (`1 ≤ n`) satisfies
`2 ^ ((n / 2) ^ 2 / (72 * n)) ≤ 2 * (L.size + 1)`, and for any `C : NandCircuit n` computing
`majBool n`, every `Q-PC(F)` refutation `π` of `qCircuitBlockQBF C hout` satisfies
`2 ^ ((n / 2) ^ 2 / (72 * n)) ≤ 2 * (((n + 1 + C.gates.length + 3) * (π.size + 1) ^ 3) ^ 2 + 2)`. -/
theorem pdl_and_qpc_maj_exp_size_lb {F : Type} [Field F] {n : Nat} (hn : 1 ≤ n) :
    (∀ L : PDL F n 1, (∀ α, L.eval α 0 = majBool n α) →
      2 ^ ((n / 2) ^ 2 / (72 * n)) ≤ 2 * (L.size + 1)) ∧
    (∀ (C : NandCircuit n) (hout : C.outWire < n + C.gates.length),
      (∀ α, C.eval α = majBool n α) →
      ∀ π : QPCProof F (qCircuitBlockQBF C hout),
        2 ^ ((n / 2) ^ 2 / (72 * n)) ≤
          2 * (((n + 1 + C.gates.length + 3) * (π.size + 1) ^ 3) ^ 2 + 2)) := by
  have hpdl : ∀ L : PDL F n 1, (∀ α, L.eval α 0 = majBool n α) →
      2 ^ ((n / 2) ^ 2 / (72 * n)) ≤ 2 * (L.size + 1) := by
    intro L hL
    refine pdl_size_degree_tradeoff hn (fun α _ => majBool n α)
      (fun M hM => pdl_maj_deg_lb M (fun α => congrFun (hM α) 0))
      L (fun α => funext fun i => by rw [Fin.eq_zero i]; exact hL α)
  refine ⟨hpdl, fun C hout hC π => ?_⟩
  obtain ⟨Lf, hLf_ev, hLf_sz⟩ := qpc_qCircuit_extracts_pdl C hout π
  have h1 := hpdl Lf (fun α => (hLf_ev α).trans (hC α))
  omega

/-! ### BHKS Theorem 16 & Lemmas 17–18 (Limits of the Size–Degree Method: `sqm_n` vs `f_n`) -/

/-- Square-majority function `sqm_n` on `n²` variables (`1` iff `∑ x_i ≥ n`, BHKS Section 4.3). -/
def sqmBool (n : Nat) (α : Fin (n * n) → Bool) : Bool :=
  decide (n ≤ hammingWeight α)

/-- Row-disjunction of row-conjunctions `f_n(X) = ⋁_{r < n} ⋀_{c < n} x_{r, c}` on `n²` variables
(BHKS Lemma 18). -/
def disjConjBool (n : Nat) (α : Fin (n * n) → Bool) : Bool :=
  (List.finRange n).any fun r => (List.finRange n).all fun c =>
    α ⟨r.val * n + c.val, by nlinarith [r.isLt, c.isLt]⟩

/-- **BHKS Lemma 17 (`pdl_sqm_deg_and_exp_size_lb`):**
Over every field `F`, for `2 ≤ n`, `sqmBool n` (on `n²` variables) is computed by a degree-`n`
`PDL`, admits NO `PDL` of degree `< n`, and every `PDL` computing `sqmBool n` has exponential size
`2 ^ (n ^ 2 / (144 * n)) ≤ 2 * (L.size + 1)`. -/
theorem pdl_sqm_deg_and_exp_size_lb {F : Type} [Field F] {n : Nat} (hn : 2 ≤ n) :
    (∃ L₀ : PDL F (n * n) 1, (∀ α, L₀.eval α 0 = sqmBool n α) ∧ L₀.deg ≤ n) ∧
    (∀ L : PDL F (n * n) 1, (∀ α, L.eval α 0 = sqmBool n α) →
      n ≤ L.deg ∧ 2 ^ (n ^ 2 / (144 * n)) ≤ 2 * (L.size + 1)) := by
  classical
  refine ⟨?_, fun L hL => ⟨?_, ?_⟩⟩
  · -- Degree-`n` PDL: one monomial `∏_{i ∈ S} x_i` for each `n`-element subset `S ⊆ Fin (n * n)`.
    let subs := ((Finset.univ : Finset (Fin (n * n))).powersetCard n).toList
    let L₀ : PDL F (n * n) 1 :=
      { rules := subs.map fun S => (∏ i ∈ S, MvPolynomial.X (posVar (n * n) i), fun _ => true)
        defaultOut := fun _ => false }
    refine ⟨L₀, fun α => ?_, ?_⟩
    · dsimp only [PDL.eval, L₀]
      have hmon_ev : ∀ S : Finset (Fin (n * n)),
          evalTwin (F := F) α (∏ i ∈ S, MvPolynomial.X (posVar (n * n) i)) =
            if ∀ i ∈ S, α i = true then 1 else 0 := fun S => by
        dsimp only [evalTwin]; rw [map_prod]
        split_ifs with hall
        · refine Finset.prod_eq_one fun i hi => ?_
          simp [twinAssign, posVar, i.isLt, hall i hi]
        · push Not at hall; obtain ⟨i, hi, hne⟩ := hall
          refine Finset.prod_eq_zero hi ?_
          cases hα : α i
          · simp [twinAssign, posVar, i.isLt, hα]
          · exact (hne hα).elim
      by_cases hsqm : sqmBool n α = true
      · have hwt : n ≤ hammingWeight α := of_decide_eq_true hsqm
        obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hwt
        have hS_mem : S ∈ subs := Finset.mem_toList.mpr
          (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩)
        have hfire : ∀ rs : List (Finset (Fin (n * n))), S ∈ rs →
            pdlEvalRules α (fun _ : Fin 1 => false)
              (rs.map fun T =>
                ((∏ i ∈ T, MvPolynomial.X (posVar (n * n) i) : TwinPoly F (n * n)),
                 fun _ : Fin 1 => true)) 0 = true := by
          intro rs; induction rs with
          | nil => intro h; cases h
          | cons T rest ih =>
              intro hm; rw [List.map_cons]; dsimp only [pdlEvalRules]
              split_ifs with hnz
              · rfl
              · rcases List.mem_cons.mp hm with rfl | hmt
                · exfalso; rw [hmon_ev S] at hnz
                  have hall : ∀ i ∈ S, α i = true := fun i hi => (Finset.mem_filter.mp (hS_sub hi)).2
                  split_ifs at hnz; exact hnz one_ne_zero
                · exact ih hmt
        rw [hsqm]; exact hfire subs hS_mem
      · have hwt : ¬ n ≤ hammingWeight α := by simpa [sqmBool] using hsqm
        have hnone : ∀ rs : List (Finset (Fin (n * n))), (∀ T ∈ rs, T.card = n) →
            pdlEvalRules α (fun _ : Fin 1 => false)
              (rs.map fun T =>
                ((∏ i ∈ T, MvPolynomial.X (posVar (n * n) i) : TwinPoly F (n * n)),
                 fun _ : Fin 1 => true)) 0 = false := by
          intro rs; induction rs with
          | nil => intro _; rfl
          | cons T rest ih =>
              intro hcards; rw [List.map_cons]; dsimp only [pdlEvalRules]
              have hT0 : evalTwin (F := F) α
                  (∏ i ∈ T, MvPolynomial.X (posVar (n * n) i) : TwinPoly F (n * n)) = 0 := by
                rw [hmon_ev T]; split_ifs with hall
                · exfalso; refine hwt ?_
                  calc n = T.card := (hcards T List.mem_cons_self).symm
                    _ ≤ hammingWeight α := Finset.card_le_card fun i hi =>
                        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i hi⟩
                · rfl
              simp [hT0, ih fun U hU => hcards U (List.mem_cons_of_mem T hU)]
        have hs0 : sqmBool n α = false := Bool.eq_false_iff.mpr hsqm
        rw [hs0]; exact hnone subs fun T hT => (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hT)).2
    · rw [pdlDeg_le_iff]; intro r hr
      rcases List.mem_map.mp hr with ⟨S, hS, rfl⟩
      have hScard : S.card = n := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp hS)).2
      dsimp only [twinDeg, AlgebraicProofCore.polyDeg]
      refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
      have h1 : ∑ i ∈ S, (MvPolynomial.X (posVar (n * n) i) : TwinPoly F (n * n)).totalDegree ≤
          ∑ _ ∈ S, 1 := Finset.sum_le_sum fun _ _ => by simp [MvPolynomial.totalDegree_X]
      rw [Finset.sum_const, hScard, smul_eq_mul, mul_one] at h1
      exact h1
  · -- Minimum degree `≥ n` via Lemma 13.
    have h0 : sqmBool n (fun _ => false) = false := by simp [sqmBool, hammingWeight]; omega
    have h1 : sqmBool n (fun _ => true) = true := by
      have hw : hammingWeight (fun _ : Fin (n * n) => true) = n * n := by simp [hammingWeight]
      have : n ≤ n * n := by nlinarith
      simp [sqmBool, hw, this]
    have hdiff : L.eval (fun _ => false) ≠ L.eval (fun _ => true) := fun heq => by
      have := congrFun heq 0; rw [hL, hL, h0, h1] at this; cases this
    obtain ⟨r, hr_mem, hr_nz, hr_fire⟩ := pdl_first_active_rule L hdiff
    have hr_deg : twinDeg r.1 ≤ L.deg := (pdlDeg_le_iff L L.deg).mp (le_refl _) r hr_mem
    cases hout : r.2 0
    · obtain ⟨β, hdist, hβ_nz⟩ := exists_close_nonzero_evalTwin (fun _ => true) r.1 hr_nz
      have hsf : sqmBool n β = false := by rw [← hL β, hr_fire β hβ_nz, hout]
      have hlt : hammingWeight β < n := by simpa [sqmBool] using of_decide_eq_false hsf
      have hsum := hammingDist_true_add_weight β
      have h2n : 2 * n ≤ n * n := by nlinarith
      omega
    · obtain ⟨β, hdist, hβ_nz⟩ := exists_close_nonzero_evalTwin (fun _ => false) r.1 hr_nz
      have hst : sqmBool n β = true := by rw [← hL β, hr_fire β hβ_nz, hout]
      have hge : n ≤ hammingWeight β := of_decide_eq_true hst
      rw [hammingDist_false_eq_weight] at hdist
      omega
  · -- Restricting the last `n² - 2n` variables to `false` reduces `majBool (2 * n)` to `sqmBool n`!
    have h2n_le : 2 * n ≤ n * n := by nlinarith
    let mask : Fin (n * n) → Option Bool := fun i => if i.val < 2 * n then none else some false
    let L1 : PDL F (n * n) 1 := ⟨L.rules.map fun r => (substTwinPartial mask r.1, r.2), L.defaultOut⟩
    let L2 : PDL F (2 * n) 1 := ⟨L1.rules.map fun r => (projectTwinPoly (2 * n) (n * n) r.1, r.2), L.defaultOut⟩
    have hL2_vars : ∀ r ∈ L1.rules, ∀ v ∈ twinPolyVars r.1, v.val < 2 * n := by
      intro r hr v hv; rcases List.mem_map.mp hr with ⟨r₀, _, rfl⟩
      have hflt := (Finset.mem_filter.mp (twinPolyVars_substTwinPartial_subset mask r₀.1 hv)).2
      by_contra hge; simp [mask, hge] at hflt
    have hL2_sz : L2.size ≤ L.size := by
      dsimp only [PDL.size, L2, L1]; rw [List.map_map, List.map_map]
      have hgen : ∀ rs : List (TwinPoly F (n * n) × (Fin 1 → Bool)),
          (rs.map fun r => twinLineSize (projectTwinPoly (2 * n) (n * n) (substTwinPartial mask r.1))).sum ≤
          (rs.map fun r => twinLineSize r.1).sum := by
        intro rs; induction rs with
        | nil => simp
        | cons r rest ih =>
            simp only [List.map_cons, List.sum_cons]
            have hv : ∀ v ∈ twinPolyVars (substTwinPartial mask r.1), v.val < 2 * n := by
              intro v hv
              have hflt := (Finset.mem_filter.mp (twinPolyVars_substTwinPartial_subset mask r.1 hv)).2
              by_contra hge; simp [mask, hge] at hflt
            have h1 := (projectTwinPoly_spec h2n_le (substTwinPartial mask r.1) hv).1
            have h2 : twinLineSize (substTwinPartial mask r.1) ≤ twinLineSize r.1 :=
              max_le_max (le_refl 1) (twinSize_substTwinPartial_le mask r.1)
            exact Nat.add_le_add (le_trans (max_le_max (le_refl 1) h1) h2) ih
      exact Nat.add_le_add_right (hgen L.rules) 1
    have hL2_ev : ∀ α : Fin (2 * n) → Bool, L2.eval α 0 = majBool (2 * n) α := by
      intro α
      let pad : Fin (n * n) → Bool := fun i => if h : i.val < 2 * n then α ⟨i.val, h⟩ else false
      have hover : overrideAssign pad mask = pad := by
        funext i; dsimp only [overrideAssign, mask, pad]
        by_cases h : i.val < 2 * n <;> simp [h]
      have hev_eq : L2.eval α = L.eval pad := by
        dsimp only [PDL.eval, L2, L1]; rw [List.map_map]
        have hgen : ∀ rs : List (TwinPoly F (n * n) × (Fin 1 → Bool)),
            pdlEvalRules α L.defaultOut
              (rs.map fun r => (projectTwinPoly (2 * n) (n * n) (substTwinPartial mask r.1), r.2)) =
            pdlEvalRules pad L.defaultOut rs := by
          intro rs; induction rs with
          | nil => rfl
          | cons r rest ih =>
              rw [List.map_cons]; dsimp only [pdlEvalRules]
              have hv : ∀ v ∈ twinPolyVars (substTwinPartial mask r.1), v.val < 2 * n := by
                intro v hv
                have hflt := (Finset.mem_filter.mp (twinPolyVars_substTwinPartial_subset mask r.1 hv)).2
                by_contra hge; simp [mask, hge] at hflt
              have hp := (projectTwinPoly_spec h2n_le (substTwinPartial mask r.1) hv).2.2 α pad
                (fun i => by simp [pad, i.isLt])
              rw [hp, evalTwin_substTwinPartial, hover, ih]
        exact hgen L.rules
      rw [congrFun hev_eq 0, hL pad]
      have hwt_eq : hammingWeight pad = hammingWeight α := by
        dsimp only [hammingWeight]
        let emb : Fin (2 * n) ↪ Fin (n * n) :=
          ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt h2n_le⟩,
            fun a b h => Fin.ext (congrArg (fun x : Fin (n * n) => x.val) h)⟩
        have himg : (Finset.univ.filter fun i : Fin (n * n) => pad i = true) =
            (Finset.univ.filter fun j : Fin (2 * n) => α j = true).map emb := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hp; dsimp only [pad] at hp
            by_cases hlt : i.val < 2 * n
            · simp only [hlt, ↓reduceDIte] at hp; exact ⟨⟨i.val, hlt⟩, hp, Fin.ext rfl⟩
            · simp [hlt] at hp
          · rintro ⟨j, hj, rfl⟩
            change pad ⟨j.val, lt_of_lt_of_le j.isLt h2n_le⟩ = true
            dsimp only [pad]; simp [j.isLt, hj]
        rw [himg, Finset.card_map]
      dsimp only [sqmBool, majBool]; rw [hwt_eq]
      apply decide_eq_decide.mpr; omega
    have hmaj_lb := (pdl_and_qpc_maj_exp_size_lb (F := F) (n := 2 * n) (by omega)).1 L2 hL2_ev
    have hdiv_eq : (2 * n) / 2 = n := by omega
    have hmul_eq : 72 * (2 * n) = 144 * n := by ring
    rw [hdiv_eq, hmul_eq] at hmaj_lb
    omega

/-- **BHKS Lemma 18 (`pdl_disjConj_deg_and_linear_size`):**
Over every field `F`, for `1 ≤ n`, `disjConjBool n` (`f_n` on `n²` variables) is computed by an
explicit `PDL` of degree `≤ n` and linear size `n + 1`, while NO `PDL` of degree `< n` computes
`disjConjBool n`. -/
theorem pdl_disjConj_deg_and_linear_size {F : Type} [Field F] {n : Nat} (hn : 1 ≤ n) :
    (∃ L₀ : PDL F (n * n) 1,
      (∀ α, L₀.eval α 0 = disjConjBool n α) ∧ L₀.deg ≤ n ∧ L₀.size = n + 1) ∧
    (∀ L : PDL F (n * n) 1, (∀ α, L.eval α 0 = disjConjBool n α) → n ≤ L.deg) := by
  classical
  let idx (r c : Fin n) : Fin (n * n) := ⟨r.val * n + c.val, by nlinarith [r.isLt, c.isLt]⟩
  have hidx_inj : ∀ r₁ r₂ c₁ c₂ : Fin n, idx r₁ c₁ = idx r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂ := by
    intro r₁ r₂ c₁ c₂ h
    have hv : r₁.val * n + c₁.val = r₂.val * n + c₂.val := congrArg Fin.val h
    have hr : r₁.val = r₂.val := by nlinarith [c₁.isLt, c₂.isLt]
    exact ⟨Fin.ext hr, Fin.ext (by nlinarith)⟩
  let rowPoly (r : Fin n) : TwinPoly F (n * n) :=
    ∏ c : Fin n, MvPolynomial.X (posVar (n * n) (idx r c))
  have hrow_ev : ∀ (α : Fin (n * n) → Bool) (r : Fin n),
      evalTwin α (rowPoly r) = if ∀ c : Fin n, α (idx r c) = true then 1 else 0 := by
    intro α r; dsimp only [rowPoly, evalTwin]; rw [map_prod]
    split_ifs with hall
    · exact Finset.prod_eq_one fun c _ => by
        simp [twinAssign, posVar, (idx r c).isLt, hall c]
    · push Not at hall; obtain ⟨c, hc⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
      cases hα : α (idx r c)
      · simp [twinAssign, posVar, (idx r c).isLt, hα]
      · exact (hc hα).elim
  have hrow_mon : ∀ r : Fin n,
      rowPoly r = MvPolynomial.monomial
        (∑ c : Fin n, Finsupp.single (posVar (n * n) (idx r c)) 1) (1 : F) := by
    intro r; dsimp only [rowPoly]
    have hgen : ∀ S : Finset (Fin n),
        (∏ c ∈ S, (MvPolynomial.X (posVar (n * n) (idx r c)) : TwinPoly F (n * n))) =
        MvPolynomial.monomial (∑ c ∈ S, Finsupp.single (posVar (n * n) (idx r c)) 1) (1 : F) := by
      intro S; refine Finset.induction_on S ?_ ?_
      · simp [MvPolynomial.monomial_zero']
      · intro c T hcnot ih
        rw [Finset.prod_insert hcnot, Finset.sum_insert hcnot, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
    exact hgen Finset.univ
  refine ⟨?_, fun L hL => ?_⟩
  · let L₀ : PDL F (n * n) 1 :=
      { rules := (List.finRange n).map fun r => (rowPoly r, fun _ => true)
        defaultOut := fun _ => false }
    refine ⟨L₀, fun α => ?_, ?_, ?_⟩
    · dsimp only [PDL.eval, L₀, disjConjBool]
      have hgen : ∀ rs : List (Fin n),
          pdlEvalRules α (fun _ : Fin 1 => false)
            (rs.map fun r => (rowPoly r, fun _ : Fin 1 => true)) 0 =
          (rs.any fun r => (List.finRange n).all fun c => α (idx r c)) := by
        intro rs; induction rs with
        | nil => rfl
        | cons r rest ih =>
            rw [List.map_cons, List.any_cons]; dsimp only [pdlEvalRules]
            by_cases hall : ∀ c : Fin n, α (idx r c) = true
            · have hev1 : evalTwin α (rowPoly r) = 1 := by rw [hrow_ev]; split_ifs; rfl
              have htr : ((List.finRange n).all fun c => α (idx r c)) = true :=
                List.all_eq_true.mpr fun c _ => hall c
              rw [hev1, htr]; simp
            · have hev0 : evalTwin α (rowPoly r) = 0 := by rw [hrow_ev]; split_ifs; rfl
              have hfl : ((List.finRange n).all fun c => α (idx r c)) = false := by
                cases hb : ((List.finRange n).all fun c => α (idx r c))
                · rfl
                · exfalso; exact hall fun c => List.all_eq_true.mp hb c (List.mem_finRange c)
              rw [hev0, hfl]; simp [ih]
      exact hgen (List.finRange n)
    · rw [pdlDeg_le_iff]; intro rule hr
      rcases List.mem_map.mp hr with ⟨r, _, rfl⟩
      dsimp only [twinDeg, AlgebraicProofCore.polyDeg, rowPoly]
      refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
      have h1 : ∑ c : Fin n,
          (MvPolynomial.X (posVar (n * n) (idx r c)) : TwinPoly F (n * n)).totalDegree ≤
          ∑ _ : Fin n, 1 := Finset.sum_le_sum fun _ _ => by simp [MvPolynomial.totalDegree_X]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
      exact h1
    · dsimp only [PDL.size, L₀]; rw [List.map_map]
      have hline1 : ∀ r : Fin n, twinLineSize (rowPoly r) = 1 := fun r => by
        dsimp only [twinLineSize, twinSize, AlgebraicProofCore.polySize]; rw [hrow_mon r]
        have hle : (MvPolynomial.monomial
            (∑ c : Fin n, Finsupp.single (posVar (n * n) (idx r c)) 1) (1 : F)).support.card ≤ 1 :=
          le_trans (Finset.card_le_card MvPolynomial.support_monomial_subset) (by simp)
        exact max_eq_left hle
      have hmap : (List.finRange n).map (fun r => twinLineSize (rowPoly r)) = List.replicate n 1 := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2; simp [hline1]
      change ((List.finRange n).map (fun r => twinLineSize (rowPoly r))).sum + 1 = n + 1
      rw [hmap, List.sum_replicate, smul_eq_mul, mul_one]
  · -- Lower bound `n ≤ L.deg` via Lemma 13.
    have h0 : disjConjBool n (fun _ => false) = false := by
      dsimp only [disjConjBool]
      cases hb : ((List.finRange n).any fun _ => (List.finRange n).all fun _ => false)
      · rfl
      · rcases List.any_eq_true.mp hb with ⟨r, _, hall⟩
        have := List.all_eq_true.mp hall ⟨0, hn⟩ (List.mem_finRange _); cases this
    have h1 : disjConjBool n (fun _ => true) = true :=
      List.any_eq_true.mpr ⟨⟨0, hn⟩, List.mem_finRange _, List.all_eq_true.mpr fun _ _ => rfl⟩
    have hdiff : L.eval (fun _ => false) ≠ L.eval (fun _ => true) := fun heq => by
      have := congrFun heq 0; rw [hL, hL, h0, h1] at this; cases this
    obtain ⟨rule, hr_mem, hr_nz, hr_fire⟩ := pdl_first_active_rule L hdiff
    have hr_deg : twinDeg rule.1 ≤ L.deg := (pdlDeg_le_iff L L.deg).mp (le_refl _) rule hr_mem
    cases hout : rule.2 0
    · obtain ⟨β, hdist, hβ_nz⟩ := exists_close_nonzero_evalTwin (fun _ => true) rule.1 hr_nz
      have hdf : disjConjBool n β = false := by rw [← hL β, hr_fire β hβ_nz, hout]
      -- In every row `r : Fin n`, there is at least one column `c_r` with `β (idx r c_r) = false`.
      have hrow_zero : ∀ r : Fin n, ∃ c : Fin n, β (idx r c) = false := fun r => by
        by_contra hall; push Not at hall
        have ht : disjConjBool n β = true := List.any_eq_true.mpr ⟨r, List.mem_finRange r,
          List.all_eq_true.mpr fun c _ => Bool.eq_true_of_not_eq_false (hall c)⟩
        rw [hdf] at ht; cases ht
      choose col hcol using hrow_zero
      let zeroImg : Finset (Fin (n * n)) := Finset.univ.image fun r : Fin n => idx r (col r)
      have hcard_z : zeroImg.card = n := by
        rw [Finset.card_image_of_injective _ fun r₁ r₂ h => (hidx_inj r₁ r₂ _ _ h).1,
          Finset.card_univ, Fintype.card_fin]
      have hsub_z : zeroImg ⊆ Finset.univ.filter (fun i : Fin (n * n) => true ≠ β i) := by
        intro i hi; rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩
        simp [Finset.mem_filter, hcol r]
      have hn_le : n ≤ hammingDistBool (fun _ => true) β := by
        calc n = zeroImg.card := hcard_z.symm
          _ ≤ hammingDistBool (fun _ => true) β := Finset.card_le_card hsub_z
      omega
    · obtain ⟨β, hdist, hβ_nz⟩ := exists_close_nonzero_evalTwin (fun _ => false) rule.1 hr_nz
      have hdt : disjConjBool n β = true := by rw [← hL β, hr_fire β hβ_nz, hout]
      rcases List.any_eq_true.mp hdt with ⟨r, _, hall⟩
      let oneImg : Finset (Fin (n * n)) := Finset.univ.image fun c : Fin n => idx r c
      have hcard_o : oneImg.card = n := by
        rw [Finset.card_image_of_injective _ fun c₁ c₂ h => (hidx_inj r r c₁ c₂ h).2,
          Finset.card_univ, Fintype.card_fin]
      have hsub_o : oneImg ⊆ Finset.univ.filter (fun i : Fin (n * n) => false ≠ β i) := by
        intro i hi; rcases Finset.mem_image.mp hi with ⟨c, _, rfl⟩
        have htr : β (idx r c) = true := List.all_eq_true.mp hall c (List.mem_finRange c)
        simp [Finset.mem_filter, htr]
      have hn_le : n ≤ hammingDistBool (fun _ => false) β := by
        calc n = oneImg.card := hcard_o.symm
          _ ≤ hammingDistBool (fun _ => false) β := Finset.card_le_card hsub_o
      omega

/-- **BHKS Theorem 16 (`pdl_size_degree_method_limitation`):**
Minimum `PDL` size is NOT determined by input arity and minimum `PDL` degree alone: for every
`2 ≤ n`, `disjConjBool n` and `sqmBool n` both take `n²` variables and both have exact minimum
`PDL` degree `n` over every field `F`, yet `disjConjBool n` admits a `PDL` of size `n + 1` while
every `PDL` for `sqmBool n` has size satisfying `2 ^ (n ^ 2 / (144 * n)) ≤ 2 * (L.size + 1)`. -/
theorem pdl_size_degree_method_limitation {F : Type} [Field F] {n : Nat} (hn : 2 ≤ n) :
    ((∃ L₀ : PDL F (n * n) 1,
        (∀ α, L₀.eval α 0 = disjConjBool n α) ∧ L₀.deg ≤ n ∧ L₀.size = n + 1) ∧
      (∀ L : PDL F (n * n) 1, (∀ α, L.eval α 0 = disjConjBool n α) → n ≤ L.deg)) ∧
    ((∃ L₀ : PDL F (n * n) 1, (∀ α, L₀.eval α 0 = sqmBool n α) ∧ L₀.deg ≤ n) ∧
      (∀ L : PDL F (n * n) 1, (∀ α, L.eval α 0 = sqmBool n α) →
        n ≤ L.deg ∧ 2 ^ (n ^ 2 / (144 * n)) ≤ 2 * (L.size + 1))) :=
  ⟨pdl_disjConj_deg_and_linear_size (by omega), pdl_sqm_deg_and_exp_size_lb hn⟩

/-! ### BHKS Propositions 8 & 11 and Corollaries 10 & 12 (`par_n` & `mod_n^k` Over Subfields of `ℂ`) -/

/-- Boolean parity function `par_n(x) = 1 ↔ (∑ x_i) % 2 = 1` (BHKS Section 4.1). -/
def parBool (n : Nat) (α : Fin n → Bool) : Bool :=
  decide (hammingWeight α % 2 = 1)

/-- Explicit complex conjugation ring endomorphism `z ↦ ⟨z.re, -z.im⟩` on `ℂ`. -/
def cConjHom : ℂ →+* ℂ where
  toFun z := ⟨z.re, -z.im⟩
  map_one' := Complex.ext rfl (by dsimp only; exact neg_zero)
  map_mul' x y := Complex.ext
    (by dsimp only; simp only [Complex.mul_re]; ring)
    (by dsimp only; simp only [Complex.mul_im]; ring)
  map_zero' := Complex.ext rfl (by dsimp only; exact neg_zero)
  map_add' x y := Complex.ext
    (by dsimp only; simp only [Complex.add_re])
    (by dsimp only; simp only [Complex.add_im]; ring)

private theorem mul_cConj_re_nonneg (z : ℂ) : 0 ≤ (z * cConjHom z).re := by
  dsimp only [cConjHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  simp only [Complex.mul_re, mul_neg, sub_neg_eq_add]
  nlinarith

private theorem mul_cConj_re_pos {z : ℂ} (hz : z ≠ 0) : 0 < (z * cConjHom z).re := by
  dsimp only [cConjHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  simp only [Complex.mul_re, mul_neg, sub_neg_eq_add]
  by_cases hre : z.re = 0
  · have him : z.im ≠ 0 := fun him =>
      hz (Complex.ext (by simpa using hre) (by simpa using him))
    nlinarith [mul_self_pos.mpr him]
  · nlinarith [mul_self_pos.mpr hre]

private theorem complex_re_sum {α : Type} (s : Finset α) (f : α → ℂ) :
    (∑ x ∈ s, f x).re = ∑ x ∈ s, (f x).re := by
  classical
  refine Finset.induction_on s (by simp) fun a t ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]

private theorem evalTwin_map {F E : Type} [CommRing F] [CommRing E] {n : Nat}
    (φ : F →+* E) (α : Fin n → Bool) (p : TwinPoly F n) :
    evalTwin α (MvPolynomial.map φ p) = φ (evalTwin α p) := by
  classical
  dsimp only [evalTwin]
  conv_lhs => rw [p.as_sum, map_sum, map_sum]
  conv_rhs => rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, map_mul]
  congr 1
  dsimp only [Finsupp.prod]; rw [map_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [map_pow]; congr 1
  dsimp only [twinAssign]; split_ifs <;> simp

private theorem sum_mod_balance_zero {k : Nat} (hk : 2 ≤ k) (base rem : Nat) (hrem : rem < k) :
    (∑ u : Fin k, if (base + u.val) % k = rem then ((k - 1 : Nat) : ℂ) else (-1 : ℂ)) = 0 := by
  classical
  let rot : Fin k ≃ Fin k :=
    { toFun := fun u => ⟨(base + u.val) % k, Nat.mod_lt _ (by omega)⟩
      invFun := fun v => ⟨(v.val + k - base % k) % k, Nat.mod_lt _ (by omega)⟩
      left_inv := fun u => by
        apply Fin.ext; dsimp only
        have hbm : base % k < k := Nat.mod_lt _ (by omega)
        have hu : u.val < k := u.isLt
        have h1 : (base + u.val) % k = (base % k + u.val) % k := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt hu]
        rw [h1]
        by_cases hlt : base % k + u.val < k
        · rw [Nat.mod_eq_of_lt hlt]
          have heq : base % k + u.val + k - base % k = u.val + k := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
        · have hsub : (base % k + u.val) % k = base % k + u.val - k := by
            rw [Nat.mod_eq_sub_mod (by omega)]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hsub]
          have heq : base % k + u.val - k + k - base % k = u.val := by omega
          rw [heq, Nat.mod_eq_of_lt hu]
      right_inv := fun v => by
        apply Fin.ext; dsimp only
        have hbm : base % k < k := Nat.mod_lt _ (by omega)
        have hv : v.val < k := v.isLt
        have hmod_add : (base + (v.val + k - base % k) % k) % k =
            (base + (v.val + k - base % k)) % k := by
          calc (base + (v.val + k - base % k) % k) % k
              = (base % k + ((v.val + k - base % k) % k) % k) % k := Nat.add_mod _ _ _
            _ = (base % k + (v.val + k - base % k) % k) % k := by rw [Nat.mod_mod]
            _ = (base + (v.val + k - base % k)) % k := (Nat.add_mod _ _ _).symm
        rw [hmod_add]
        have hdivb := Nat.div_add_mod base k
        have heq : base + (v.val + k - base % k) = v.val + (k * (base / k) + k) := by omega
        have hmul : k * (base / k) + k = k * (base / k + 1) := (Nat.mul_succ k (base / k)).symm
        rw [heq, hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv] }
  have hrot : (∑ u : Fin k, if (base + u.val) % k = rem then ((k - 1 : Nat) : ℂ) else (-1 : ℂ)) =
      ∑ v : Fin k, if v.val = rem then ((k - 1 : Nat) : ℂ) else (-1 : ℂ) :=
    Equiv.sum_comp rot (fun v : Fin k => if v.val = rem then ((k - 1 : Nat) : ℂ) else (-1 : ℂ))
  rw [hrot]
  let rFin : Fin k := ⟨rem, hrem⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rFin)]
  have h1 : (if rFin.val = rem then ((k - 1 : Nat) : ℂ) else (-1 : ℂ)) = ((k - 1 : Nat) : ℂ) := by
    simp [rFin]
  have h2 : ∀ v ∈ (Finset.univ.erase rFin : Finset (Fin k)),
      (if v.val = rem then ((k - 1 : Nat) : ℂ) else (-1 : ℂ)) = (-1 : ℂ) := fun v hv => by
    have hne : v.val ≠ rem := fun h => (Finset.mem_erase.mp hv).1 (Fin.ext h)
    simp [hne]
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Unified Block-Sum Degree Lower Bound Over Subfields of `ℂ` (BHKS Propositions 8 & 11):**
Let `F` be any field admitting a ring homomorphism `φ : F →+* ℂ` (i.e. isomorphic to a subfield
of `ℂ`). For every modulus `2 ≤ k`, residue `rem < k`, and `PDL F n 1` `L` computing
`α ↦ decide (hammingWeight α % k = rem)`, we have `n / (k - 1) ≤ 2 * L.deg`. -/
theorem pdl_mod_residue_deg_lb_complex {F : Type} [Field F] (φ : F →+* ℂ)
    {n k rem : Nat} (hk : 2 ≤ k) (hrem : rem < k) (L : PDL F n 1)
    (hL : ∀ α : Fin n → Bool, L.eval α 0 = decide (hammingWeight α % k = rem)) :
    n / (k - 1) ≤ 2 * L.deg := by
  classical
  let b := k - 1
  have hb_pos : 1 ≤ b := by omega
  let m := n / b
  by_cases hm0 : m = 0
  · change m ≤ 2 * L.deg; omega
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hmb_le : m * b ≤ n := Nat.div_mul_le_self n b
  -- Construct two inputs of weight `rem ≤ b ≤ n` and weight `(if rem = 0 then 1 else 0) ≤ b ≤ n`
  -- witnessing that `decide (hammingWeight α % k = rem)` is non-constant!
  have hb_le_n : b ≤ n := by
    calc b = 1 * b := (one_mul b).symm
      _ ≤ m * b := Nat.mul_le_mul_right b hm_pos
      _ ≤ n := hmb_le
  let prefixOnes (t : Nat) : Fin n → Bool := fun i => decide (i.val < t)
  have hwt_prefix : ∀ t ≤ n, hammingWeight (prefixOnes t) = t := fun t ht => by
    dsimp only [hammingWeight, prefixOnes]
    let emb : Fin t ↪ Fin n := ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt ht⟩,
      fun x y h => Fin.ext (congrArg (fun z : Fin n => z.val) h)⟩
    have himg : (Finset.univ.filter fun i : Fin n => decide (i.val < t) = true) =
        (Finset.univ : Finset (Fin t)).map emb := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_map]
      exact ⟨fun h => ⟨⟨i.val, h⟩, Fin.ext rfl⟩,
        fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
    rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let αTrue := prefixOnes rem
  let tFalse := if rem = 0 then 1 else 0
  let αFalse := prefixOnes tFalse
  have hαT : decide (hammingWeight αTrue % k = rem) = true := by
    rw [hwt_prefix rem (by omega), Nat.mod_eq_of_lt hrem]; simp
  have hαF : decide (hammingWeight αFalse % k = rem) = false := by
    have h1_le_n : 1 ≤ n := le_trans hb_pos hb_le_n
    rw [hwt_prefix tFalse (by dsimp only [tFalse]; split_ifs <;> omega)]
    dsimp only [tFalse]; by_cases hr0 : rem = 0
    · subst hr0; simp [Nat.mod_eq_of_lt (by omega : 1 < k)]
    · simp [hr0, Ne.symm hr0]
  have hdiff : L.eval αTrue ≠ L.eval αFalse := fun heq => by
    have := congrFun heq 0; rw [hL, hL, hαT, hαF] at this; cases this
  obtain ⟨rule, hr_mem, ⟨w₀, hw₀_nz⟩, hr_fire⟩ := pdl_first_active_rule L hdiff
  let p := rule.1
  have hp_deg : twinDeg p ≤ L.deg := (pdlDeg_le_iff L L.deg).mp (le_refl _) rule hr_mem
  have hw₀_out : decide (hammingWeight w₀ % k = rem) = rule.2 0 := by
    rw [← hL w₀, hr_fire w₀ hw₀_nz]
  have hp_vanish : ∀ α : Fin n → Bool,
      decide (hammingWeight α % k = rem) ≠ rule.2 0 → evalTwin α p = 0 := fun α hne => by
    by_contra hnz
    exact hne (by rw [← hL α, hr_fire α hnz])
  -- Partition first `m * b` coordinates into `m` blocks of size `b = k - 1` around `w₀`.
  let wt₀ (j : Fin m) : Fin k :=
    ⟨(Finset.univ.filter fun t : Fin b =>
        w₀ ⟨j.val * b + t.val, by nlinarith [j.isLt, t.isLt]⟩ = true).card,
     by
       have hle := Finset.card_le_univ (Finset.univ.filter fun t : Fin b =>
         w₀ ⟨j.val * b + t.val, by nlinarith [j.isLt, t.isLt]⟩ = true)
       simp only [Fintype.card_fin] at hle; omega⟩
  let blkBit (j : Fin m) (u : Fin k) (t : Fin b) : Bool :=
    if u = wt₀ j then w₀ ⟨j.val * b + t.val, by nlinarith [j.isLt, t.isLt]⟩
    else decide (t.val < u.val)
  have hblk_wt : ∀ (j : Fin m) (u : Fin k),
      (Finset.univ.filter fun t : Fin b => blkBit j u t = true).card = u.val := fun j u => by
    dsimp only [blkBit]
    by_cases hu : u = wt₀ j
    · subst hu; simp [wt₀]
    · simp only [hu, ↓reduceIte, decide_eq_true_eq]
      let emb : Fin u.val ↪ Fin b := ⟨fun s => ⟨s.val, by omega⟩,
        fun x y h => Fin.ext (congrArg (fun z : Fin b => z.val) h)⟩
      have himg : (Finset.univ.filter fun t : Fin b => t.val < u.val) =
          (Finset.univ : Finset (Fin u.val)).map emb := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun h => ⟨⟨t.val, h⟩, Fin.ext rfl⟩,
          fun ⟨s, hs⟩ => by rw [← hs]; exact s.isLt⟩
      rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let choiceAssign (c : Fin m → Fin k) (i : Fin n) : Bool :=
    if hi : i.val < m * b then
      have hj : i.val / b < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      blkBit ⟨i.val / b, hj⟩ (c ⟨i.val / b, hj⟩) ⟨i.val % b, Nat.mod_lt _ (by omega)⟩
    else w₀ i
  have hchoice_wt₀ : choiceAssign wt₀ = w₀ := by
    funext i; dsimp only [choiceAssign]
    by_cases hi : i.val < m * b
    · simp only [hi, ↓reduceDIte, blkBit, ↓reduceIte]
      congr 1; apply Fin.ext; dsimp only
      rw [Nat.mul_comm _ b]; exact Nat.div_add_mod i.val b
    · simp [hi]
  let restWt : Nat := (Finset.univ.filter fun i : Fin n => ¬ i.val < m * b ∧ w₀ i = true).card
  have hchoice_weight : ∀ c : Fin m → Fin k,
      hammingWeight (choiceAssign c) = restWt + ∑ j : Fin m, (c j).val := fun c => by
    dsimp only [hammingWeight, restWt]
    simp only [Finset.card_filter]
    have hsplit : (∑ i : Fin n, if choiceAssign c i = true then 1 else 0) =
        (∑ i : Fin n, if ¬ i.val < m * b ∧ w₀ i = true then 1 else 0) +
        (∑ i : Fin n, if i.val < m * b ∧ choiceAssign c i = true then 1 else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val < m * b
      · simp [hi]
      · dsimp only [choiceAssign]; simp [hi]
    rw [hsplit]; congr 1
    -- Bijection `Fin m × Fin b ≃ {i : Fin n // i.val < m * b}`.
    have hprod_sum : (∑ i : Fin n, if i.val < m * b ∧ choiceAssign c i = true then 1 else 0) =
        ∑ p : Fin m × Fin b, if blkBit p.1 (c p.1) p.2 = true then 1 else 0 := by
      let f (p : Fin m × Fin b) : Fin n := ⟨p.1.val * b + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩
      have hf_inj : Function.Injective f := fun p₁ p₂ h => by
        have hv : p₁.1.val * b + p₁.2.val = p₂.1.val * b + p₂.2.val := congrArg Fin.val h
        have h1 : p₁.1.val = p₂.1.val := by nlinarith [p₁.2.isLt, p₂.2.isLt]
        exact Prod.ext (Fin.ext h1) (Fin.ext (by nlinarith))
      have hcb_all : ∀ p : Fin m × Fin b, choiceAssign c (f p) = blkBit p.1 (c p.1) p.2 := fun p => by
        have hlt : (f p).val < m * b := by dsimp only [f]; nlinarith [p.1.isLt, p.2.isLt]
        have hdiv : (f p).val / b = p.1.val := by
          dsimp only [f]
          rw [Nat.mul_comm p.1.val b, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
        have hmod : (f p).val % b = p.2.val := by
          dsimp only [f]
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
        dsimp only [choiceAssign]; simp only [hlt, ↓reduceDIte]
        generalize_proofs pf1 pf2
        rw [show (⟨(f p).val / b, pf1⟩ : Fin m) = p.1 from Fin.ext hdiv,
            show (⟨(f p).val % b, pf2⟩ : Fin b) = p.2 from Fin.ext hmod]
      have hflt_sum : (∑ i : Fin n, if i.val < m * b ∧ choiceAssign c i = true then 1 else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m * b),
            if i.val < m * b ∧ choiceAssign c i = true then 1 else 0 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        simp [hnot]
      rw [hflt_sum]
      symm
      refine Finset.sum_nbij f (fun p _ => ?_) (fun p₁ _ p₂ _ h => hf_inj h) (fun i hi => ?_) (fun p _ => ?_)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [f]; nlinarith [p.1.isLt, p.2.isLt]⟩
      · have hi_lt : i.val < m * b := (Finset.mem_filter.mp hi).2
        have hj : i.val / b < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        refine ⟨(⟨i.val / b, hj⟩, ⟨i.val % b, Nat.mod_lt _ hb_pos⟩), by simp, ?_⟩
        apply Fin.ext; dsimp only [f]; rw [Nat.mul_comm _ b]; exact Nat.div_add_mod i.val b
      · have hlt : (f p).val < m * b := by dsimp only [f]; nlinarith [p.1.isLt, p.2.isLt]
        rw [hcb_all p]; simp [hlt]
    rw [hprod_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.card_filter, hblk_wt j (c j)]
  -- Define the `ℂ` linear functional `Λ(r) = ∑ c : Fin m → Fin k, W(c) * evalTwin (choiceAssign c) r`.
  let W (c : Fin m → Fin k) : ℂ :=
    if hammingWeight (choiceAssign c) % k = rem then ((k - 1 : Nat) : ℂ) else (-1 : ℂ)
  let Λ (r : TwinPoly ℂ n) : ℂ := ∑ c : Fin m → Fin k, W c * evalTwin (choiceAssign c) r
  -- Show `Λ r = 0` whenever `twinDeg r < m`.
  have hΛ_zero : ∀ r : TwinPoly ℂ n, twinDeg r < m → Λ r = 0 := by
    intro r hr_lt
    dsimp only [Λ]
    have hlin : ∑ c : Fin m → Fin k, W c * evalTwin (choiceAssign c) r =
        ∑ μ ∈ r.support, ∑ c : Fin m → Fin k,
          W c * evalTwin (choiceAssign c) (MvPolynomial.monomial μ (r.coeff μ)) := by
      conv_lhs =>
        arg 2; ext c
        rw [show evalTwin (choiceAssign c) r =
          ∑ μ ∈ r.support, evalTwin (choiceAssign c) (MvPolynomial.monomial μ (r.coeff μ)) by
            dsimp only [evalTwin]; conv_lhs => rw [r.as_sum, map_sum]]
        rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hlin]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    have hμ_deg : μ.support.card < m := by
      have h1 : μ.support.card ≤ μ.sum (fun _ e => e) := by
        calc μ.support.card = ∑ _ ∈ μ.support, 1 := by simp
          _ ≤ ∑ w ∈ μ.support, μ w :=
              Finset.sum_le_sum fun w hw => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hw)
          _ = μ.sum (fun _ e => e) := rfl
      have h2 : μ.sum (fun _ e => e) ≤ twinDeg r := MvPolynomial.le_totalDegree hμ
      omega
    -- Fewer than `m` blocks are touched by `μ.support`, so some block `j₀ : Fin m` is untouched!
    let hitBlocks : Finset (Fin m) :=
      (μ.support.filter fun w => (baseVar n w).val < m * b).attach.image fun ⟨w, hw⟩ =>
        ⟨(baseVar n w).val / b,
         Nat.div_lt_of_lt_mul (by
           have hlt := (Finset.mem_filter.mp hw).2
           rwa [Nat.mul_comm])⟩
    have hhit_lt : hitBlocks.card < (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      refine lt_of_le_of_lt (le_trans Finset.card_image_le ?_) hμ_deg
      rw [Finset.card_attach]
      exact Finset.card_filter_le _ _
    have hex_j : ∃ j₀ : Fin m, j₀ ∉ hitBlocks := by
      by_contra hall; push Not at hall
      have : (Finset.univ : Finset (Fin m)) ⊆ hitBlocks := fun j _ => hall j
      exact Nat.lt_irrefl _ (lt_of_le_of_lt (Finset.card_le_card this) hhit_lt)
    obtain ⟨j₀, hj₀_not⟩ := hex_j
    -- Split `Fin m → Fin k` into `({j // j ≠ j₀} → Fin k) × Fin k`.
    let splitEqv : (({j : Fin m // j ≠ j₀} → Fin k) × Fin k) ≃ (Fin m → Fin k) :=
      { toFun := fun ⟨c', u⟩ j => if h : j = j₀ then u else c' ⟨j, h⟩
        invFun := fun c => (fun j => c j.1, c j₀)
        left_inv := fun ⟨c', u⟩ => by
          ext ⟨j, hj⟩
          · dsimp only; simp [hj]
          · dsimp only; simp
        right_inv := fun c => by
          funext j; dsimp only; by_cases h : j = j₀
          · subst h; simp
          · simp [h] }
    rw [← Equiv.sum_comp splitEqv, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun c' _ => ?_
    let cBase : Fin m → Fin k := splitEqv (c', ⟨0, by omega⟩)
    have heval_indep : ∀ u : Fin k,
        evalTwin (choiceAssign (splitEqv (c', u))) (MvPolynomial.monomial μ (r.coeff μ)) =
        evalTwin (choiceAssign cBase) (MvPolynomial.monomial μ (r.coeff μ)) := fun u => by
      dsimp only [evalTwin]
      rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
      congr 1; dsimp only [Finsupp.prod]
      refine Finset.prod_congr rfl fun w hw => ?_
      congr 1
      have hsame : choiceAssign (splitEqv (c', u)) (baseVar n w) = choiceAssign cBase (baseVar n w) := by
        dsimp only [choiceAssign]
        by_cases hlt : (baseVar n w).val < m * b
        · have hj : (baseVar n w).val / b < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hne_j₀ : (⟨(baseVar n w).val / b, hj⟩ : Fin m) ≠ j₀ := fun heq => by
            refine hj₀_not (Finset.mem_image.mpr
              ⟨⟨w, Finset.mem_filter.mpr ⟨hw, hlt⟩⟩, Finset.mem_attach _ _, ?_⟩)
            exact heq
          simp only [hlt, ↓reduceDIte]
          congr 1
          dsimp only [splitEqv, cBase, Equiv.coe_fn_mk]
          simp [hne_j₀]
        · simp [hlt]
      dsimp only [twinAssign]
      by_cases h1 : w.val < n
      · have hb_eq : baseVar n w = ⟨w.val, h1⟩ := by simp [baseVar, h1]
        rw [hb_eq] at hsame; simp [h1, hsame]
      · have hb_eq : baseVar n w = ⟨w.val - n, by omega⟩ := by simp [baseVar, h1]
        rw [hb_eq] at hsame; simp [h1, hsame]
    have hfactor : (∑ u : Fin k, W (splitEqv (c', u)) *
          evalTwin (choiceAssign (splitEqv (c', u))) (MvPolynomial.monomial μ (r.coeff μ))) =
        (∑ u : Fin k, W (splitEqv (c', u))) *
          evalTwin (choiceAssign cBase) (MvPolynomial.monomial μ (r.coeff μ)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => by rw [heval_indep u]
    rw [hfactor]
    let otherSum : Nat := restWt + ∑ j ∈ Finset.univ.erase j₀, (cBase j).val
    have hW_eq : ∀ u : Fin k,
        W (splitEqv (c', u)) = if (otherSum + u.val) % k = rem then ((k - 1 : Nat) : ℂ) else (-1 : ℂ) := by
      intro u; dsimp only [W]
      rw [hchoice_weight, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have h1 : (splitEqv (c', u) j₀).val = u.val := by simp [splitEqv]
      have h2 : ∑ j ∈ Finset.univ.erase j₀, (splitEqv (c', u) j).val =
          ∑ j ∈ Finset.univ.erase j₀, (cBase j).val :=
        Finset.sum_congr rfl fun j hj => by
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          simp [splitEqv, cBase, hne]
      rw [h1, h2]
      have hadd : restWt + (u.val + ∑ j ∈ Finset.univ.erase j₀, (cBase j).val) = otherSum + u.val := by
        dsimp only [otherSum]; omega
      rw [hadd]
    rw [Finset.sum_congr rfl fun u _ => hW_eq u, sum_mod_balance_zero hk otherSum rem hrem, zero_mul]
  -- Evaluate `Λ` on `q := p.map φ * p.map (cConjHom ∘ φ)` of degree `≤ 2 * twinDeg p ≤ 2 * L.deg`!
  let q : TwinPoly ℂ n := MvPolynomial.map φ p * MvPolynomial.map (cConjHom.comp φ) p
  have hq_deg : twinDeg q ≤ 2 * L.deg := by
    dsimp only [twinDeg, AlgebraicProofCore.polyDeg, q]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have h1 : (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree :=
      Finset.sup_le fun d hd =>
        Finset.le_sup (f := fun s : Fin (2 * n) →₀ Nat => s.sum fun _ e => e)
          (MvPolynomial.support_map_subset φ p hd)
    have h2 : (MvPolynomial.map (cConjHom.comp φ) p).totalDegree ≤ p.totalDegree :=
      Finset.sup_le fun d hd =>
        Finset.le_sup (f := fun s : Fin (2 * n) →₀ Nat => s.sum fun _ e => e)
          (MvPolynomial.support_map_subset (cConjHom.comp φ) p hd)
    change (MvPolynomial.map φ p).totalDegree + (MvPolynomial.map (cConjHom.comp φ) p).totalDegree ≤ 2 * L.deg
    change p.totalDegree ≤ L.deg at hp_deg
    omega
  have hq_eval : ∀ α : Fin n → Bool,
      evalTwin α q = φ (evalTwin α p) * cConjHom (φ (evalTwin α p)) := fun α => by
    dsimp only [q, evalTwin]
    rw [map_mul]
    change evalTwin α (MvPolynomial.map φ p) * evalTwin α (MvPolynomial.map (cConjHom.comp φ) p) = _
    rw [evalTwin_map, evalTwin_map]; rfl
  have hφw₀_nz : φ (evalTwin w₀ p) ≠ 0 :=
    fun h0 => hw₀_nz (φ.injective (by simpa using h0))
  have hΛ_ne : Λ q ≠ 0 := by
    dsimp only [Λ]
    cases hb_out : rule.2 0
    · -- `rule.2 0 = false`: every surviving term has `W c = -1` and negative real part at `wt₀`.
      intro hzero
      have hre0 : (∑ c : Fin m → Fin k, W c * evalTwin (choiceAssign c) q).re = 0 := by
        rw [hzero]; rfl
      rw [complex_re_sum] at hre0
      have hterm_np : ∀ c : Fin m → Fin k, (W c * evalTwin (choiceAssign c) q).re ≤ 0 := fun c => by
        rw [hq_eval]
        by_cases hmod : hammingWeight (choiceAssign c) % k = rem
        · have hp0 : evalTwin (choiceAssign c) p = 0 :=
            hp_vanish (choiceAssign c) (by simp [hmod, hb_out])
          simp [hp0]
        · dsimp only [W]; simp only [hmod, ↓reduceIte, neg_one_mul, Complex.neg_re]
          have := mul_cConj_re_nonneg (φ (evalTwin (choiceAssign c) p)); linarith
      have hterm_neg : (W wt₀ * evalTwin (choiceAssign wt₀) q).re < 0 := by
        rw [hq_eval, hchoice_wt₀]
        have hmod : hammingWeight w₀ % k ≠ rem := by
          rw [hb_out] at hw₀_out; exact of_decide_eq_false hw₀_out
        dsimp only [W]; rw [hchoice_wt₀]; simp only [hmod, ↓reduceIte, neg_one_mul, Complex.neg_re]
        have := mul_cConj_re_pos hφw₀_nz; linarith
      have hsum_le : (∑ c : Fin m → Fin k, (W c * evalTwin (choiceAssign c) q).re) ≤
          (W wt₀ * evalTwin (choiceAssign wt₀) q).re := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ wt₀)]
        have hrest : ∑ c ∈ Finset.univ.erase wt₀, (W c * evalTwin (choiceAssign c) q).re ≤ 0 :=
          Finset.sum_nonpos fun c _ => hterm_np c
        linarith
      linarith
    · -- `rule.2 0 = true`: every surviving term has `W c = k - 1 ≥ 1` and positive real part at `wt₀`.
      intro hzero
      have hre0 : (∑ c : Fin m → Fin k, W c * evalTwin (choiceAssign c) q).re = 0 := by
        rw [hzero]; rfl
      rw [complex_re_sum] at hre0
      have hterm_nn : ∀ c : Fin m → Fin k, 0 ≤ (W c * evalTwin (choiceAssign c) q).re := fun c => by
        rw [hq_eval]
        by_cases hmod : hammingWeight (choiceAssign c) % k = rem
        · dsimp only [W]; simp only [hmod, ↓reduceIte, Complex.mul_re, Complex.natCast_re,
            Complex.natCast_im, zero_mul, sub_zero]
          exact mul_nonneg (Nat.cast_nonneg _) (mul_cConj_re_nonneg _)
        · have hp0 : evalTwin (choiceAssign c) p = 0 :=
            hp_vanish (choiceAssign c) (by simp [hmod, hb_out])
          simp [hp0]
      have hterm_pos : 0 < (W wt₀ * evalTwin (choiceAssign wt₀) q).re := by
        rw [hq_eval, hchoice_wt₀]
        have hmod : hammingWeight w₀ % k = rem := by
          rw [hb_out] at hw₀_out; exact of_decide_eq_true hw₀_out
        dsimp only [W]; rw [hchoice_wt₀]
        simp only [hmod, ↓reduceIte, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
          zero_mul, sub_zero]
        have hk1 : (0 : ℝ) < ((k - 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
        exact mul_pos hk1 (mul_cConj_re_pos hφw₀_nz)
      have hsum_ge : (W wt₀ * evalTwin (choiceAssign wt₀) q).re ≤
          ∑ c : Fin m → Fin k, (W c * evalTwin (choiceAssign c) q).re := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ wt₀)]
        have hrest : 0 ≤ ∑ c ∈ Finset.univ.erase wt₀, (W c * evalTwin (choiceAssign c) q).re :=
          Finset.sum_nonneg fun c _ => hterm_nn c
        linarith
      linarith
  by_contra hlt
  exact hΛ_ne (hΛ_zero q (by dsimp only [m, b] at hlt ⊢; omega))

/-- **BHKS Proposition 8 (`pdl_par_deg_lb_complex`):**
Over any field `F` admitting `φ : F →+* ℂ` (any subfield of `ℂ`), every `PDL F n 1` computing
`parBool n` satisfies `n ≤ 2 * L.deg` (equivalently `(n + 1) / 2 ≤ L.deg`). -/
theorem pdl_par_deg_lb_complex {F : Type} [Field F] (φ : F →+* ℂ) {n : Nat}
    (L : PDL F n 1) (hL : ∀ α : Fin n → Bool, L.eval α 0 = parBool n α) :
    n ≤ 2 * L.deg ∧ (n + 1) / 2 ≤ L.deg := by
  have h1 := pdl_mod_residue_deg_lb_complex φ (k := 2) (rem := 1) (by decide) (by decide) L hL
  have h1' : n ≤ 2 * L.deg := by simpa using h1
  exact ⟨h1', by omega⟩

/-- **BHKS Proposition 11 (`pdl_modK_deg_lb_complex`):**
Over any field `F` admitting `φ : F →+* ℂ`, for every `2 ≤ k`, every `PDL F n 1` computing
`modQZeroBool k n` (or `modQBool k n`) satisfies `n / (k - 1) ≤ 2 * L.deg` (equivalently
`(n / (k - 1) + 1) / 2 ≤ L.deg`). -/
theorem pdl_modK_deg_lb_complex {F : Type} [Field F] (φ : F →+* ℂ) {n k : Nat} (hk : 2 ≤ k) :
    (∀ L : PDL F n 1, (∀ α, L.eval α 0 = modQZeroBool k n α) →
      n / (k - 1) ≤ 2 * L.deg ∧ (n / (k - 1) + 1) / 2 ≤ L.deg) ∧
    (∀ L : PDL F n 1, (∀ α, L.eval α 0 = modQBool k n α) →
      n / (k - 1) ≤ 2 * L.deg ∧ (n / (k - 1) + 1) / 2 ≤ L.deg) := by
  have hzero : ∀ L : PDL F n 1, (∀ α, L.eval α 0 = modQZeroBool k n α) →
      n / (k - 1) ≤ 2 * L.deg ∧ (n / (k - 1) + 1) / 2 ≤ L.deg := fun L hL => by
    have h1 := pdl_mod_residue_deg_lb_complex φ hk (by omega : 0 < k) L hL
    exact ⟨h1, by omega⟩
  refine ⟨hzero, fun L hL => ?_⟩
  -- Negating every output bit of `L` yields a `PDL` of identical degree computing `modQZeroBool k n`!
  let Lneg : PDL F n 1 :=
    ⟨L.rules.map fun r => (r.1, fun i => Bool.not (r.2 i)), fun i => Bool.not (L.defaultOut i)⟩
  have hneg_ev : ∀ α : Fin n → Bool, Lneg.eval α 0 = modQZeroBool k n α := fun α => by
    have hgen : ∀ rs : List (TwinPoly F n × (Fin 1 → Bool)),
        pdlEvalRules α (fun i => Bool.not (L.defaultOut i))
          (rs.map fun r => (r.1, fun i => Bool.not (r.2 i))) 0 =
        Bool.not (pdlEvalRules α L.defaultOut rs 0) := by
      intro rs; induction rs with
      | nil => rfl
      | cons r rest ih => rw [List.map_cons]; dsimp only [pdlEvalRules]; split_ifs; rfl; exact ih
    change pdlEvalRules α _ _ 0 = _
    rw [hgen L.rules]; change Bool.not (L.eval α 0) = _; rw [hL α]
    dsimp only [modQBool, modQZeroBool]
    by_cases h : hammingWeight α % k = 0 <;> simp [h]
  have hdeg_eq : Lneg.deg = L.deg := by
    dsimp only [PDL.deg, Lneg]; rw [List.map_map]; rfl
  rw [← hdeg_eq]; exact hzero Lneg hneg_ev

/-- **BHKS Corollaries 10 & 12 (`qpc_par_and_modK_exp_size_lb_complex`):**
Over any field `F` admitting `φ : F →+* ℂ`, for `1 ≤ n` and `2 ≤ k`:
1. Every `PDL F n 1` computing `parBool n` satisfies `2 ^ (((n + 1) / 2) ^ 2 / (72 * n)) ≤ 2 * (L.size + 1)`,
   and every `Q-PC(F)` refutation `π` of `qCircuitBlockQBF C hout` (`C` computing `parBool n`) satisfies
   `2 ^ (((n + 1) / 2) ^ 2 / (72 * n)) ≤ 2 * (((n + 1 + C.gates.length + 3) * (π.size + 1) ^ 3) ^ 2 + 2)`.
2. Every `PDL F n 1` computing `modQZeroBool k n` satisfies
   `2 ^ (((n / (k - 1) + 1) / 2) ^ 2 / (72 * n)) ≤ 2 * (L.size + 1)`, and every `Q-PC(F)` refutation
   `π` of `qCircuitBlockQBF C hout` (`C` computing `modQZeroBool k n`) satisfies
   `2 ^ (((n / (k - 1) + 1) / 2) ^ 2 / (72 * n)) ≤ 2 * (((n + 1 + C.gates.length + 3) * (π.size + 1) ^ 3) ^ 2 + 2)`. -/
theorem qpc_par_and_modK_exp_size_lb_complex {F : Type} [Field F] (φ : F →+* ℂ)
    {n k : Nat} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ((∀ L : PDL F n 1, (∀ α, L.eval α 0 = parBool n α) →
        2 ^ (((n + 1) / 2) ^ 2 / (72 * n)) ≤ 2 * (L.size + 1)) ∧
      (∀ (C : NandCircuit n) (hout : C.outWire < n + C.gates.length),
        (∀ α, C.eval α = parBool n α) →
        ∀ π : QPCProof F (qCircuitBlockQBF C hout),
          2 ^ (((n + 1) / 2) ^ 2 / (72 * n)) ≤
            2 * (((n + 1 + C.gates.length + 3) * (π.size + 1) ^ 3) ^ 2 + 2))) ∧
    ((∀ L : PDL F n 1, (∀ α, L.eval α 0 = modQZeroBool k n α) →
        2 ^ (((n / (k - 1) + 1) / 2) ^ 2 / (72 * n)) ≤ 2 * (L.size + 1)) ∧
      (∀ (C : NandCircuit n) (hout : C.outWire < n + C.gates.length),
        (∀ α, C.eval α = modQZeroBool k n α) →
        ∀ π : QPCProof F (qCircuitBlockQBF C hout),
          2 ^ (((n / (k - 1) + 1) / 2) ^ 2 / (72 * n)) ≤
            2 * (((n + 1 + C.gates.length + 3) * (π.size + 1) ^ 3) ^ 2 + 2))) := by
  have hp_pdl : ∀ L : PDL F n 1, (∀ α, L.eval α 0 = parBool n α) →
      2 ^ (((n + 1) / 2) ^ 2 / (72 * n)) ≤ 2 * (L.size + 1) := fun L hL =>
    pdl_size_degree_tradeoff hn (fun α _ => parBool n α)
      (fun M hM => (pdl_par_deg_lb_complex φ M (fun α => congrFun (hM α) 0)).2)
      L (fun α => funext fun i => by rw [Fin.eq_zero i]; exact hL α)
  have hm_pdl : ∀ L : PDL F n 1, (∀ α, L.eval α 0 = modQZeroBool k n α) →
      2 ^ (((n / (k - 1) + 1) / 2) ^ 2 / (72 * n)) ≤ 2 * (L.size + 1) := fun L hL =>
    pdl_size_degree_tradeoff hn (fun α _ => modQZeroBool k n α)
      (fun M hM => ((pdl_modK_deg_lb_complex φ hk).1 M (fun α => congrFun (hM α) 0)).2)
      L (fun α => funext fun i => by rw [Fin.eq_zero i]; exact hL α)
  refine ⟨⟨hp_pdl, fun C hout hC π => ?_⟩, ⟨hm_pdl, fun C hout hC π => ?_⟩⟩
  · obtain ⟨Lf, hLf_ev, hLf_sz⟩ := qpc_qCircuit_extracts_pdl C hout π
    have := hp_pdl Lf (fun α => (hLf_ev α).trans (hC α)); omega
  · obtain ⟨Lf, hLf_ev, hLf_sz⟩ := qpc_qCircuit_extracts_pdl C hout π
    have := hm_pdl Lf (fun α => (hLf_ev α).trans (hC α)); omega



/-! ## Section 3: Symmetric `NandCircuit` Compiler & Extension-Field Reduction (BHKS Lemma 19) -/

private theorem evalNandGates_append (gs₁ gs₂ : List (Nat × Nat)) (vals : List Bool) :
    evalNandGates (gs₁ ++ gs₂) vals = evalNandGates gs₂ (evalNandGates gs₁ vals) := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g rest ih => rcases g with ⟨a, b⟩; exact ih _

private structure NandBld (n : Nat) where
  gates : List (Nat × Nat)
  wf : ∀ k : Nat, (hk : k < gates.length) → (gates[k]'hk).1 < n + k ∧ (gates[k]'hk).2 < n + k

private def NandBld.val {n : Nat} (B : NandBld n) (α : Fin n → Bool) (w : Nat) : Bool :=
  (evalNandGates B.gates ((List.finRange n).map α)).getD w false

private theorem nandBld_val_input {n : Nat} (B : NandBld n) (α : Fin n → Bool) (i : Fin n) :
    B.val α i.val = α i :=
  (nandCircuit_allWires_spec ⟨B.gates, B.wf, 0⟩ α).2.1 i

private def NandBld.snoc {n : Nat} (B : NandBld n) (a b : Nat)
    (ha : a < n + B.gates.length) (hb : b < n + B.gates.length) : NandBld n where
  gates := B.gates ++ [(a, b)]
  wf k hk := by
    by_cases hlt : k < B.gates.length
    · rw [List.getElem_append_left hlt]; exact B.wf k hlt
    · have hk_eq : k = B.gates.length := by simp at hk; omega
      subst hk_eq
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      exact ⟨ha, hb⟩

private theorem nandBld_snoc_spec {n : Nat} (B : NandBld n) (a b : Nat)
    (ha : a < n + B.gates.length) (hb : b < n + B.gates.length) :
    (B.snoc a b ha hb).gates.length = B.gates.length + 1 ∧
    (∀ (α : Fin n → Bool) (w : Nat), w < n + B.gates.length →
      (B.snoc a b ha hb).val α w = B.val α w) ∧
    (∀ α : Fin n → Bool,
      (B.snoc a b ha hb).val α (n + B.gates.length) = !(B.val α a && B.val α b)) := by
  refine ⟨by simp [NandBld.snoc], fun α w hw => ?_, fun α => ?_⟩
  · dsimp only [NandBld.val, NandBld.snoc]
    rw [evalNandGates_append]; dsimp only [evalNandGates]
    let xs := evalNandGates B.gates ((List.finRange n).map α)
    have hwx : w < xs.length := by dsimp only [xs]; rw [evalNandGates_length]; simp; exact hw
    change (xs ++ [!(xs.getD a false && xs.getD b false)]).getD w false = xs.getD w false
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hwx, ← List.getD_eq_getElem?_getD]
  · dsimp only [NandBld.val, NandBld.snoc]
    rw [evalNandGates_append]; dsimp only [evalNandGates]
    let xs := evalNandGates B.gates ((List.finRange n).map α)
    have hlen : xs.length = n + B.gates.length := by dsimp only [xs]; rw [evalNandGates_length]; simp
    change (xs ++ [!(xs.getD a false && xs.getD b false)]).getD (n + B.gates.length) false =
      !(xs.getD a false && xs.getD b false)
    rw [← hlen]; simp [List.getD_eq_getElem?_getD]

private structure NandWireOut {n : Nat} (B₀ : NandBld n) (extra : Nat)
    (f : (Fin n → Bool) → Bool) where
  bld : NandBld n
  wire : Nat
  hlen : bld.gates.length = B₀.gates.length + extra
  hwire : wire < n + bld.gates.length
  hpres : ∀ α w, w < n + B₀.gates.length → bld.val α w = B₀.val α w
  heval : ∀ α, bld.val α wire = f α

private def bNot {n : Nat} (B : NandBld n) (a : Nat) (ha : a < n + B.gates.length) :
    NandWireOut B 1 (fun α => !(B.val α a)) :=
  have hs := nandBld_snoc_spec B a a ha ha
  ⟨B.snoc a a ha ha, n + B.gates.length, hs.1, by omega, hs.2.1,
    fun α => by rw [hs.2.2 α, Bool.and_self]⟩

private def bAnd {n : Nat} (B : NandBld n) (a b : Nat)
    (ha : a < n + B.gates.length) (hb : b < n + B.gates.length) :
    NandWireOut B 2 (fun α => B.val α a && B.val α b) :=
  let B1 := B.snoc a b ha hb
  have hs1 := nandBld_snoc_spec B a b ha hb
  have h1 : B1.gates.length = B.gates.length + 1 := hs1.1
  let ⟨B2, w2, hlen2, hw2, hpres2, hev2⟩ := bNot B1 (n + B.gates.length) (by omega)
  ⟨B2, w2, by omega, hw2,
   fun α w hw => (hpres2 α w (by omega)).trans (hs1.2.1 α w hw),
   fun α => by rw [hev2 α]; dsimp only [B1]; rw [hs1.2.2 α, Bool.not_not]⟩

private def bOr {n : Nat} (B : NandBld n) (a b : Nat)
    (ha : a < n + B.gates.length) (hb : b < n + B.gates.length) :
    NandWireOut B 3 (fun α => B.val α a || B.val α b) :=
  let ⟨B1, w1, hlen1, hw1, hpres1, hev1⟩ := bNot B a ha
  let ⟨B2, w2, hlen2, hw2, hpres2, hev2⟩ := bNot B1 b (by omega)
  have hw1' : w1 < n + B2.gates.length := by omega
  let B3 := B2.snoc w1 w2 hw1' hw2
  have hs3 := nandBld_snoc_spec B2 w1 w2 hw1' hw2
  have h3 : B3.gates.length = B2.gates.length + 1 := hs3.1
  ⟨B3, n + B2.gates.length, by omega, by omega,
   fun α w hw => (hs3.2.1 α w (by omega)).trans ((hpres2 α w (by omega)).trans (hpres1 α w hw)),
   fun α => by
     dsimp only [B3]
     rw [hs3.2.2 α, hpres2 α w1 hw1, hev1 α, hev2 α, hpres1 α b hb]
     cases B.val α a <;> cases B.val α b <;> rfl⟩

private def bMux {n : Nat} (B : NandBld n) (sel wt wf : Nat)
    (hs : sel < n + B.gates.length) (ht : wt < n + B.gates.length) (hf : wf < n + B.gates.length) :
    NandWireOut B 8 (fun α => if B.val α sel then B.val α wt else B.val α wf) :=
  let ⟨B1, wn, hlen1, hwn, hpres1, hev1⟩ := bNot B sel hs
  let ⟨B2, wa1, hlen2, hwa1, hpres2, hev2⟩ := bAnd B1 sel wt (by omega) (by omega)
  let ⟨B3, wa2, hlen3, hwa2, hpres3, hev3⟩ := bAnd B2 wn wf (by omega) (by omega)
  let ⟨B4, wo, hlen4, hwo, hpres4, hev4⟩ := bOr B3 wa1 wa2 (by omega) hwa2
  ⟨B4, wo, by omega, hwo,
   fun α w hw => (hpres4 α w (by omega)).trans ((hpres3 α w (by omega)).trans
     ((hpres2 α w (by omega)).trans (hpres1 α w hw))),
   fun α => by
     rw [hev4 α, hpres3 α wa1 hwa1, hev2 α, hpres1 α sel hs, hpres1 α wt ht,
       hev3 α, hpres2 α wn hwn, hev1 α, hpres2 α wf (by omega), hpres1 α wf hf]
     cases B.val α sel <;> cases B.val α wt <;> cases B.val α wf <;> rfl⟩

/-- Prefix Hamming weight `#{j < i | α j = true}` for `i ≤ n`. -/
private def prefixHamming {n : Nat} (i : Nat) (α : Fin n → Bool) : Nat :=
  (Finset.univ.filter fun j : Fin n => j.val < i ∧ α j = true).card

private theorem prefixHamming_zero {n : Nat} (α : Fin n → Bool) : prefixHamming 0 α = 0 := by
  simp [prefixHamming]

private theorem prefixHamming_succ {n : Nat} {i : Nat} (hi : i < n) (α : Fin n → Bool) :
    prefixHamming (i + 1) α = prefixHamming i α + if α ⟨i, hi⟩ then 1 else 0 := by
  classical
  dsimp only [prefixHamming]
  cases hα : α ⟨i, hi⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hlt, htr⟩ => ⟨?_, htr⟩, fun ⟨hlt, htr⟩ => ⟨by omega, htr⟩⟩
    have hne : j.val ≠ i := fun heq => by
      have hj : j = ⟨i, hi⟩ := Fin.ext heq; rw [hj, hα] at htr; cases htr
    omega
  · simp only [↓reduceIte]
    have hins : (Finset.univ.filter fun j : Fin n => j.val < i + 1 ∧ α j = true) =
        insert (⟨i, hi⟩ : Fin n) (Finset.univ.filter fun j : Fin n => j.val < i ∧ α j = true) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hlt, htr⟩
        by_cases heq : j.val = i
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr ⟨by omega, htr⟩
      · rintro (rfl | ⟨hlt, htr⟩)
        · exact ⟨Nat.lt_succ_self i, hα⟩
        · exact ⟨by omega, htr⟩
    have hnot : (⟨i, hi⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => j.val < i ∧ α j = true) := by
      simp
    rw [hins, Finset.card_insert_of_notMem hnot]

private theorem prefixHamming_all {n : Nat} (α : Fin n → Bool) :
    prefixHamming n α = hammingWeight α := by
  dsimp only [prefixHamming, hammingWeight]; congr 1; ext j; simp

private structure ColsOut {n : Nat} (B : NandBld n) (dp : Fin (n + 1) → Nat)
    (i : Fin n) (wFalse m : Nat) where
  bld : NandBld n
  row : Fin (n + 1) → Nat
  hlen : bld.gates.length = B.gates.length + 8 * m
  hlt : ∀ c : Fin (n + 1), c.val < m → row c < n + bld.gates.length
  hpres : ∀ α w, w < n + B.gates.length → bld.val α w = B.val α w
  heval : ∀ α (c : Fin (n + 1)), c.val < m → bld.val α (row c) =
    if B.val α i.val then
      (if _ : c.val = 0 then B.val α wFalse else B.val α (dp ⟨c.val - 1, by omega⟩))
    else B.val α (dp c)

private structure RunOut (n wFalse wTrue i : Nat) where
  bld : NandBld n
  row : Fin (n + 1) → Nat
  hlen : bld.gates.length = 3 + 8 * i * (n + 1)
  hwF : wFalse < n + bld.gates.length
  hdp : ∀ c, row c < n + bld.gates.length
  hTF : ∀ α, bld.val α wFalse = false ∧ bld.val α wTrue = true
  heval : ∀ α (c : Fin (n + 1)), bld.val α (row c) = decide (prefixHamming i α = c.val)

private def symmNandCircuitAux (n : Nat) (hn : 1 ≤ n) (pred : Nat → Bool) :
    { C : NandCircuit n //
      C.gates.length = 8 * n ^ 2 + 11 * n + 6 ∧
      C.outWire < n + C.gates.length ∧
      ∀ α : Fin n → Bool, C.eval α = pred (hammingWeight α) } :=
  let B0 : NandBld n := ⟨[], fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  have hB0_len : B0.gates.length = 0 := rfl
  let ⟨B1, wn0, hlen_1, hwn0, hpres_1, hev_1⟩ := bNot B0 0 (by omega)
  let BTrue := B1.snoc 0 wn0 (by omega) hwn0
  have hBT := nandBld_snoc_spec B1 0 wn0 (by omega) hwn0
  have hBT_len : BTrue.gates.length = B1.gates.length + 1 := hBT.1
  let wTrue := n + B1.gates.length
  have hwT_BT : wTrue < n + BTrue.gates.length := by dsimp only [wTrue]; omega
  let ⟨BInit, wFalse, hlen_I, hwF_I, hpres_I, hev_I⟩ := bNot BTrue wTrue hwT_BT
  have hBInit_len : BInit.gates.length = 3 := by omega
  have hwT_I : wTrue < n + BInit.gates.length := by omega
  have hInit_TF : ∀ α : Fin n → Bool, BInit.val α wFalse = false ∧ BInit.val α wTrue = true := by
    intro α
    have hv0 : B0.val α 0 = α ⟨0, hn⟩ := nandBld_val_input B0 α ⟨0, hn⟩
    have hvT : BTrue.val α wTrue = true := by
      dsimp only [BTrue, wTrue]
      rw [hBT.2.2 α, hpres_1 α 0 (by omega), hev_1 α, hv0]
      cases α ⟨0, hn⟩ <;> rfl
    have hvT' : BInit.val α wTrue = true := (hpres_I α wTrue hwT_BT).trans hvT
    have hvF' : BInit.val α wFalse = false := by rw [hev_I α, hvT]; rfl
    exact ⟨hvF', hvT'⟩
  let rec buildCols (B : NandBld n) (dp : Fin (n + 1) → Nat) (i : Fin n)
      (hwF : wFalse < n + B.gates.length) (hdp : ∀ c, dp c < n + B.gates.length)
      (m : Nat) (hm : m ≤ n + 1) : ColsOut B dp i wFalse m :=
    match m with
    | 0 => ⟨B, fun _ => 0, by simp, fun _ h => (Nat.not_lt_zero _ h).elim,
            fun _ _ _ => rfl, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | k + 1 =>
        let ⟨Bk, fk, hlen, hlt_prev, hpres, hev_prev⟩ :=
          buildCols B dp i hwF hdp k (by omega)
        let wt := if hk0 : k = 0 then wFalse else dp ⟨k - 1, by omega⟩
        let wf := dp ⟨k, hm⟩
        have hwt_B : wt < n + B.gates.length := by
          dsimp only [wt]; split_ifs
          · exact hwF
          · exact hdp _
        have hwf_B : wf < n + B.gates.length := hdp ⟨k, hm⟩
        let ⟨Bm, wm, hlen_m, hwm, hpres_m, hev_m⟩ :=
          bMux Bk i.val wt wf (by have := i.isLt; omega) (by omega) (by omega)
        ⟨Bm, fun c => if c.val = k then wm else fk c,
         by omega,
         fun c hc => by
           split_ifs with hck
           · exact hwm
           · exact lt_trans (hlt_prev c (by omega)) (by omega),
         fun α w hw => (hpres_m α w (by omega)).trans (hpres α w hw),
         fun α c hc => by
           by_cases hck : c.val = k
           · simp only [hck, ↓reduceIte]
             rw [hev_m α, hpres α i.val (by have := i.isLt; omega),
               hpres α wt hwt_B, hpres α wf hwf_B]
             have hc_eq : c = ⟨k, hm⟩ := Fin.ext hck
             subst hc_eq; dsimp only [wt, wf]
             by_cases hk0 : k = 0 <;> simp [hk0]
           · simp only [hck, ↓reduceIte]
             rw [hpres_m α (fk c) (hlt_prev c (by omega))]
             exact hev_prev α c (by omega)⟩
  let rec runInputs (i : Nat) (hi : i ≤ n) : RunOut n wFalse wTrue i :=
    match i with
    | 0 =>
        ⟨BInit, fun c => if c.val = 0 then wTrue else wFalse,
         by simp [hBInit_len],
         hwF_I,
         fun c => by split_ifs; exact hwT_I; exact hwF_I,
         hInit_TF,
         fun α c => by
           rw [prefixHamming_zero]
           by_cases hc0 : c.val = 0
           · simp [hc0, (hInit_TF α).2]
           · simp [hc0, Ne.symm hc0, (hInit_TF α).1]⟩
    | i' + 1 =>
        let ⟨Bi, dpi, hlen, hwF_i, hdp_i, hTF_i, hev_i⟩ := runInputs i' (by omega)
        let ⟨Bi1, dpi1, hlen1, hdp1, hpres1, hev1⟩ :=
          buildCols Bi dpi ⟨i', hi⟩ hwF_i hdp_i (n + 1) (le_refl _)
        have hwT_i : wTrue < n + Bi.gates.length := by dsimp only [wTrue]; omega
        ⟨Bi1, dpi1,
         by rw [hlen1, hlen]; ring,
         lt_trans hwF_i (by omega),
         fun c => hdp1 c c.isLt,
         fun α => ⟨(hpres1 α wFalse hwF_i).trans (hTF_i α).1,
                   (hpres1 α wTrue hwT_i).trans (hTF_i α).2⟩,
         fun α c => by
           rw [hev1 α c c.isLt, nandBld_val_input Bi α ⟨i', hi⟩, (hTF_i α).1,
             prefixHamming_succ hi α]
           cases hα : α ⟨i', hi⟩
           · simp [hev_i α c]
           · simp only [↓reduceIte]
             by_cases hc0 : c.val = 0
             · simp [hc0]
             · simp only [hc0, ↓reduceDIte, hev_i α ⟨c.val - 1, by omega⟩]
               apply decide_eq_decide.mpr; omega⟩
  let ⟨Bn, dpn, hlen_n, hwF_n, hdp_n, hTF_n, hev_n⟩ := runInputs n (le_refl n)
  let rec sumPred (BBase : NandBld n) (dpBase : Fin (n + 1) → Nat)
      (hwFB : wFalse < n + BBase.gates.length) (hdpB : ∀ c, dpBase c < n + BBase.gates.length)
      (hFB : ∀ α, BBase.val α wFalse = false)
      (hevB : ∀ α (c : Fin (n + 1)), BBase.val α (dpBase c) = decide (hammingWeight α = c.val))
      (m : Nat) (hm : m ≤ n + 1) :
      NandWireOut BBase (3 * m) (fun α => decide (∃ k < m, pred k = true ∧ hammingWeight α = k)) :=
    match m with
    | 0 => ⟨BBase, wFalse, by simp, hwFB, fun _ _ _ => rfl, fun α => by simp [hFB α]⟩
    | k + 1 =>
        let ⟨Bk, wk, hlen_k, hwk_lt, hpres_k, hev_k⟩ :=
          sumPred BBase dpBase hwFB hdpB hFB hevB k (by omega)
        let termWire := if pred k then dpBase ⟨k, hm⟩ else wFalse
        have hterm_Bn : termWire < n + BBase.gates.length := by
          dsimp only [termWire]; split_ifs
          · exact hdpB ⟨k, hm⟩
          · exact hwFB
        let ⟨Bo, wo, hlen_o, hwo_lt, hpres_o, hev_o⟩ :=
          bOr Bk wk termWire hwk_lt (lt_of_lt_of_le hterm_Bn (by omega))
        ⟨Bo, wo,
         by omega,
         hwo_lt,
         fun α w hw => (hpres_o α w (lt_of_lt_of_le hw (by omega))).trans (hpres_k α w hw),
         fun α => by
           rw [hev_o α, hev_k α, hpres_k α termWire hterm_Bn]
           dsimp only [termWire]
           by_cases hpk : pred k = true
           · simp only [hpk, ↓reduceIte, hevB α ⟨k, hm⟩]
             rw [← Bool.decide_or]
             apply decide_eq_decide.mpr
             constructor
             · rintro (⟨j, hj, hpj, hwj⟩ | hwk)
               · exact ⟨j, by omega, hpj, hwj⟩
               · exact ⟨k, Nat.lt_succ_self k, hpk, hwk⟩
             · rintro ⟨j, hj, hpj, hwj⟩
               by_cases hjk : j = k
               · subst hjk; exact Or.inr hwj
               · exact Or.inl ⟨j, by omega, hpj, hwj⟩
           · have hpf : pred k = false := Bool.eq_false_iff.mpr hpk
             simp only [hpf, Bool.false_eq_true, ↓reduceIte, hFB α, Bool.or_false]
             apply decide_eq_decide.mpr
             constructor
             · rintro ⟨j, hj, hpj, hwj⟩; exact ⟨j, by omega, hpj, hwj⟩
             · rintro ⟨j, hj, hpj, hwj⟩
               have hne : j ≠ k := fun h => by subst h; rw [hpf] at hpj; cases hpj
               exact ⟨j, by omega, hpj, hwj⟩⟩
  let ⟨Bf, outW, hlen_f, hout_f, _, hev_f⟩ :=
    sumPred Bn dpn hwF_n hdp_n (fun α => (hTF_n α).1)
      (fun α c => by rw [hev_n α c, prefixHamming_all]) (n + 1) (le_refl _)
  ⟨{ gates := Bf.gates, wf := Bf.wf, outWire := outW },
   by dsimp only; rw [hlen_f, hlen_n]; ring,
   hout_f,
   fun α => by
     dsimp only [NandCircuit.eval, NandCircuit.allWires]
     change Bf.val α outW = pred (hammingWeight α)
     rw [hev_f α]
     have hw_le : hammingWeight α < n + 1 := Nat.lt_succ_of_le (hammingWeight_le α)
     cases hp : pred (hammingWeight α)
     · exact decide_eq_false fun ⟨k, _, hpk, hwk⟩ => by rw [← hwk, hp] at hpk; cases hpk
     · exact decide_eq_true ⟨hammingWeight α, hw_le, hp, rfl⟩⟩

/-- **Polynomial-Size Symmetric NAND Circuit (`symmNandCircuit`):**
For every `1 ≤ n` and every symmetric predicate `pred : Nat → Bool`, constructs an explicit acyclic
`NandCircuit n` of exact gate count `8 * n ^ 2 + 11 * n + 6` computing `α ↦ pred (hammingWeight α)`. -/
def symmNandCircuit (n : Nat) (hn : 1 ≤ n) (pred : Nat → Bool) : NandCircuit n :=
  (symmNandCircuitAux n hn pred).1

/-- Exact specification of `symmNandCircuit n hn pred`:
1. `gates.length = 8 * n ^ 2 + 11 * n + 6`,
2. `outWire < n + gates.length`,
3. `eval α = pred (hammingWeight α)` for every `α : Fin n → Bool`. -/
theorem symmNandCircuit_spec (n : Nat) (hn : 1 ≤ n) (pred : Nat → Bool) :
    (symmNandCircuit n hn pred).gates.length = 8 * n ^ 2 + 11 * n + 6 ∧
    (symmNandCircuit n hn pred).outWire < n + (symmNandCircuit n hn pred).gates.length ∧
    ∀ α : Fin n → Bool, (symmNandCircuit n hn pred).eval α = pred (hammingWeight α) :=
  (symmNandCircuitAux n hn pred).2

/-- Injectively embed twin variables `Fin (2 * n)` into `Fin (2 * N)` (`n ≤ N`). -/
private def renTwinEmbed (n N : Nat) (hnN : n ≤ N) (w : Fin (2 * n)) : Fin (2 * N) :=
  if h : w.val < n then posVar N ⟨w.val, lt_of_lt_of_le h hnN⟩
  else negVar N ⟨w.val - n, by omega⟩

private theorem renTwinEmbed_injective (n N : Nat) (hnN : n ≤ N) :
    Function.Injective (renTwinEmbed n N hnN) := by
  intro a b hab
  dsimp only [renTwinEmbed, posVar, negVar] at hab
  by_cases ha : a.val < n <;> by_cases hb : b.val < n <;> simp [ha, hb] at hab
  · exact Fin.ext hab
  · omega
  · omega
  · exact Fin.ext (by omega)

/-- Embed `TwinPoly F n` into `TwinPoly F N` (`n ≤ N`), preserving size and degree. -/
noncomputable def embedTwinPoly (F : Type) [CommRing F] (n N : Nat) (hnN : n ≤ N) :
    TwinPoly F n →+* TwinPoly F N :=
  (MvPolynomial.rename (renTwinEmbed n N hnN) : TwinPoly F n →ₐ[F] TwinPoly F N).toRingHom

private theorem embedTwinPoly_spec {F : Type} [CommRing F] {n N : Nat} (hnN : n ≤ N)
    (p : TwinPoly F n) :
    twinSize (embedTwinPoly F n N hnN p) = twinSize p ∧
    twinDeg (embedTwinPoly F n N hnN p) ≤ twinDeg p ∧
    (∀ v ∈ twinPolyVars (embedTwinPoly F n N hnN p), v.val < n) ∧
    (∀ pad : Fin N → Bool,
      evalTwin pad (embedTwinPoly F n N hnN p) =
        evalTwin (fun i : Fin n => pad ⟨i.val, lt_of_lt_of_le i.isLt hnN⟩) p) := by
  classical
  have hinj := renTwinEmbed_injective n N hnN
  refine ⟨?_, ?_, fun v hv => ?_, fun pad => ?_⟩
  · dsimp only [twinSize, AlgebraicProofCore.polySize, embedTwinPoly, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [MvPolynomial.support_rename_of_injective hinj,
      Finset.card_image_of_injective _ (Finsupp.mapDomain_injective hinj)]
  · dsimp only [twinDeg, AlgebraicProofCore.polyDeg, embedTwinPoly, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact MvPolynomial.totalDegree_rename_le (R := F) (renTwinEmbed n N hnN) p
  · rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    dsimp only [embedTwinPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hu
    have hu' := MvPolynomial.vars_rename (renTwinEmbed n N hnN) p hu
    rcases Finset.mem_image.mp hu' with ⟨w, _, rfl⟩
    dsimp only [renTwinEmbed, baseVar, posVar, negVar]
    by_cases hw : w.val < n
    · have hlt : w.val < N := lt_of_lt_of_le hw hnN
      simp [hw, hlt]
    · have hnlt : ¬ N + (w.val - n) < N := by omega
      simp [hw, hnlt]; omega
  · dsimp only [evalTwin, embedTwinPoly, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [MvPolynomial.eval_rename]
    congr 1; congr 1; funext w
    dsimp only [Function.comp, renTwinEmbed, twinAssign, posVar, negVar]
    by_cases hw : w.val < n
    · have hlt : w.val < N := lt_of_lt_of_le hw hnN
      simp [hw, hlt]
    · have hnlt : ¬ N + (w.val - n) < N := by omega
      simp [hw, hnlt]

/-- **Reverse Bridge for `Q-f` (`pdl_to_qpc_qCircuit`, BHKS Definition 9 & Theorem 3):**
Any `PDL F n 1` `Lf` computing `C.eval` compiles into a normal-form `Q-PC(F)` refutation `π` of
`qCircuitBlockQBF C hout` with `π.size ≤ (n + C.gates.length + 3) * (Lf.size + 1)` and
`π.existDeg ≤ Lf.deg`. -/
theorem pdl_to_qpc_qCircuit {F : Type} [Field F] {n : Nat} (C : NandCircuit n)
    (hout : C.outWire < n + C.gates.length) (Lf : PDL F n 1)
    (hLf : ∀ α : Fin n → Bool, Lf.eval α 0 = C.eval α) :
    ∃ π : NormalQPCProof F (qCircuitBlockQBF C hout),
      π.size ≤ (n + C.gates.length + 3) * (Lf.size + 1) ∧
      π.existDeg ≤ Lf.deg := by
  let m := C.gates.length
  let N := n + 1 + m
  have hnN : n ≤ N := by omega
  let Φ := qCircuitBlockQBF C hout
  let L_big : PDL F N N :=
    { rules := Lf.rules.map fun r => (embedTwinPoly F n N hnN r.1, fun _ => r.2 0)
      defaultOut := fun _ => Lf.defaultOut 0 }
  have hbig_sz : L_big.size = Lf.size := by
    dsimp only [PDL.size, L_big]; rw [List.map_map]
    refine congrArg (· + 1) (congrArg List.sum (List.map_congr_left fun r _ => ?_))
    dsimp only [Function.comp, twinLineSize]
    rw [(embedTwinPoly_spec hnN r.1).1]
  have hbig_deg : L_big.deg ≤ Lf.deg := by
    rw [pdlDeg_le_iff]; intro r hr
    rcases List.mem_map.mp hr with ⟨r₀, hr₀, rfl⟩
    exact le_trans (embedTwinPoly_spec hnN r₀.1).2.1
      ((pdlDeg_le_iff Lf Lf.deg).mp (le_refl _) r₀ hr₀)
  have hbig_ev : ∀ (pad : Fin N → Bool) (u : Fin N),
      L_big.eval pad u = Lf.eval (fun i : Fin n => pad ⟨i.val, lt_of_lt_of_le i.isLt hnN⟩) 0 := by
    intro pad u
    dsimp only [PDL.eval, L_big]
    have hgen : ∀ rs : List (TwinPoly F n × (Fin 1 → Bool)),
        pdlEvalRules pad (fun _ => Lf.defaultOut 0)
          (rs.map fun r => (embedTwinPoly F n N hnN r.1, fun _ : Fin N => r.2 0)) u =
        pdlEvalRules (fun i : Fin n => pad ⟨i.val, lt_of_lt_of_le i.isLt hnN⟩) Lf.defaultOut rs 0 := by
      intro rs; induction rs with
      | nil => rfl
      | cons r rest ih =>
          rw [List.map_cons]; dsimp only [pdlEvalRules]
          rw [(embedTwinPoly_spec hnN r.1).2.2.2 pad]
          split_ifs
          · rfl
          · exact ih
    exact hgen Lf.rules
  have hcorr : L_big.CorrectFor Φ := by
    refine ⟨fun r hr v hv => ?_, fun α β u hu hagree => ?_, fun pad => ?_⟩
    · rcases List.mem_map.mp hr with ⟨r₀, _, rfl⟩
      have hlt : v.val < n := (embedTwinPoly_spec hnN r₀.1).2.2.1 v hv
      dsimp only [BlockQBF.isExist, Φ, qCircuitBlockQBF]
      simp [hlt]
    · have hu_eq : u.val = n := by
        dsimp only [BlockQBF.isUniv, Φ, qCircuitBlockQBF] at hu
        by_cases h1 : u.val < n
        · simp [h1] at hu
        · by_cases h2 : u.val = n
          · exact h2
          · simp [h1, h2] at hu
      rw [hbig_ev α u, hbig_ev β u]
      have hin_eq : (fun i : Fin n => α ⟨i.val, lt_of_lt_of_le i.isLt hnN⟩) =
          (fun i : Fin n => β ⟨i.val, lt_of_lt_of_le i.isLt hnN⟩) := by
        funext i
        refine hagree ⟨i.val, lt_of_lt_of_le i.isLt hnN⟩ ?_ ?_
        · dsimp only [BlockQBF.isExist, Φ, qCircuitBlockQBF]; simp [i.isLt]
        · dsimp only [Φ, qCircuitBlockQBF]
          simp [i.isLt, hu_eq]
      rw [hin_eq]
    · let comb := Φ.combineAssign pad (L_big.eval pad)
      let α : Fin n → Bool := fun i => pad ⟨i.val, lt_of_lt_of_le i.isLt hnN⟩
      by_contra hnot
      have hmat : Φ.matrix.eval comb = true := Bool.eq_true_of_not_eq_false hnot
      dsimp only [Φ, qCircuitBlockQBF, PNP.PigeonholeTreeResolution.CNF.eval] at hmat
      rw [List.all_append, Bool.and_eq_true] at hmat
      rcases hmat with ⟨hmis, hgates⟩
      rw [List.all_flatMap] at hgates
      have hspec := nandCircuit_allWires_spec C α
      -- Strong induction on wire `w < n + m` shows `comb` matches `C.allWires α` on every wire.
      have hwire : ∀ (w : Nat) (hw : w < n + m),
          comb (nandWireVar n m w hw) = (C.allWires α).getD w false := by
        intro w
        induction w using Nat.strong_induction_on with
        | _ w ih =>
            intro hw
            by_cases hlt : w < n
            · dsimp only [comb, BlockQBF.combineAssign, BlockQBF.isExist, Φ, qCircuitBlockQBF, nandWireVar]
              have h0 : (0 : Nat) % 2 = 0 := rfl
              simp only [hlt, ↓reduceIte, h0, decide_true]
              exact (hspec.2.1 ⟨w, hlt⟩).symm
            · let k : Nat := w - n
              have hk : k < m := by omega
              have hw_eq : w = n + k := by omega
              have hgk := List.all_eq_true.mp hgates ⟨k, hk⟩ (List.mem_finRange _)
              have hwf_k := C.wf k hk
              have ha_eq := ih (C.gates[k]'hk).1 (by omega) (by omega)
              have hb_eq := ih (C.gates[k]'hk).2 (by omega) (by omega)
              have hvar_eq : nandWireVar n m w hw = ⟨n + 1 + k, by omega⟩ := by
                dsimp only [nandWireVar]; simp only [hlt, ↓reduceIte]; apply Fin.ext; dsimp only; omega
              rw [hvar_eq]
              simp only [List.all_cons, List.all_nil, Bool.and_true, Clause.eval,
                List.any_cons, List.any_nil, Bool.or_false, Lit.eval] at hgk
              rw [ha_eq, hb_eq] at hgk
              have hcomb_eq : comb ⟨n + 1 + k, by omega⟩ =
                  !((C.allWires α).getD (C.gates[k]'hk).1 false &&
                    (C.allWires α).getD (C.gates[k]'hk).2 false) := by
                cases hba : (C.allWires α).getD (C.gates[k]'hk).1 false <;>
                  cases hbb : (C.allWires α).getD (C.gates[k]'hk).2 false <;>
                  cases hbt : comb ⟨n + 1 + k, by omega⟩ <;>
                  (rw [hba, hbb, hbt] at hgk; simp at hgk ⊢)
              calc comb ⟨n + 1 + k, by omega⟩
                  = !((C.allWires α).getD (C.gates[k]'hk).1 false &&
                      (C.allWires α).getD (C.gates[k]'hk).2 false) := hcomb_eq
                _ = (C.allWires α).getD (n + k) false := (hspec.2.2 k hk).symm
                _ = (C.allWires α).getD w false :=
                      congrArg (fun idx => (C.allWires α).getD idx false) hw_eq.symm
      have hout_eq : comb (nandWireVar n m C.outWire hout) = C.eval α := hwire C.outWire hout
      have hz_eq : comb ⟨n, by omega⟩ = C.eval α := by
        have h1 : comb ⟨n, by omega⟩ = L_big.eval pad ⟨n, by omega⟩ := by
          dsimp only [comb, BlockQBF.combineAssign, BlockQBF.isExist, Φ, qCircuitBlockQBF]
          simp
        rw [h1, hbig_ev pad ⟨n, by omega⟩, hLf α]
      simp only [List.all_cons, List.all_nil, Bool.and_true, Clause.eval,
        List.any_cons, List.any_nil, Bool.or_false, Lit.eval] at hmis
      rw [hout_eq, hz_eq] at hmis
      cases C.eval α <;> simp at hmis
  obtain ⟨π, hπ_sz, hπ_deg⟩ := pdl_to_qpc hcorr
  refine ⟨π, ?_, ?_⟩
  · simp only [pow_one] at hπ_sz
    rw [hbig_sz] at hπ_sz
    have hN : N + 2 = n + C.gates.length + 3 := by dsimp only [N, m]; omega
    rwa [hN] at hπ_sz
  · simp only [one_mul] at hπ_deg
    exact le_trans hπ_deg hbig_deg

/-! ### BHKS Lemma 19 (`pdl_extField_to_primeField`: `PDL(𝔽_{p^k}) → PDL(𝔽_p)`) -/

private def zmodToField {F : Type} [Field F] {p : Nat} [Fact p.Prime] [CharP F p] :
    ZMod p →+* F where
  toFun a := (a.val : F)
  map_zero' := by simp [ZMod.val_zero]
  map_one' := by
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    have h1 : (1 : ZMod p).val = 1 := by
      rw [show (1 : ZMod p) = ((1 : Nat) : ZMod p) from Nat.cast_one.symm, ZMod.val_natCast]
      exact Nat.mod_eq_of_lt (by omega)
    simp [h1]
  map_add' a b := by
    rw [ZMod.val_add]
    have hdiv := Nat.div_add_mod (a.val + b.val) p
    have hcast : ((p * ((a.val + b.val) / p) + (a.val + b.val) % p : Nat) : F) =
        ((a.val + b.val : Nat) : F) := congrArg Nat.cast hdiv
    push_cast at hcast
    rw [CharP.cast_eq_zero F p, zero_mul, zero_add] at hcast
    exact hcast
  map_mul' a b := by
    rw [ZMod.val_mul]
    have hdiv := Nat.div_add_mod (a.val * b.val) p
    have hcast : ((p * ((a.val * b.val) / p) + (a.val * b.val) % p : Nat) : F) =
        ((a.val * b.val : Nat) : F) := congrArg Nat.cast hdiv
    push_cast at hcast
    rw [CharP.cast_eq_zero F p, zero_mul, zero_add] at hcast
    exact hcast

/-- Every finite field `F` of prime characteristic `p` (`[Field F] [Fintype F] [CharP F p]`) is
additively isomorphic to `Fin k → ZMod p` for some positive dimension `1 ≤ k`. -/
theorem finiteField_addEquiv_fin_zmod (F : Type) [Field F] [Fintype F] (p : Nat)
    [Fact p.Prime] [CharP F p] :
    ∃ k : Nat, 1 ≤ k ∧ Nonempty (F ≃+ (Fin k → ZMod p)) := by
  classical
  let φ : ZMod p →+* F := zmodToField
  have hex : ∃ k : Nat, ∃ v : Fin k → F, ∀ x : F, ∃ c : Fin k → ZMod p,
      x = ∑ i : Fin k, φ (c i) * v i := by
    let eqv := Fintype.equivFin F
    refine ⟨Fintype.card F, eqv.symm, fun x => ⟨fun i => if i = eqv x then 1 else 0, ?_⟩⟩
    rw [Finset.sum_eq_single (eqv x)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let k := Nat.find hex
  obtain ⟨v, hv_span⟩ := Nat.find_spec hex
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have h0 : k = 0 := by omega
    obtain ⟨c, hc⟩ := hv_span 1
    have hsum0 : (∑ i : Fin k, φ (c i) * v i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have := i.isLt; omega
    exact one_ne_zero (hc.trans hsum0)
  let evalComb : (Fin k → ZMod p) →+ F :=
    { toFun := fun c => ∑ i : Fin k, φ (c i) * v i
      map_zero' := by simp
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] }
  have hinj : Function.Injective evalComb := by
    intro c₁ c₂ heq
    by_contra hne
    have hex_i : ∃ i₀ : Fin k, c₁ i₀ ≠ c₂ i₀ := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex_i
    let d : Fin k → ZMod p := fun i => c₁ i - c₂ i
    have hd_nz : d i₀ ≠ 0 := sub_ne_zero.mpr hi₀
    have hd_sum : (∑ i : Fin k, φ (d i) * v i) = 0 := by
      dsimp only [d]; simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr heq
    let k' := k - 1
    have hk_eq : k' + 1 = k := by omega
    let castEqv : Fin (k' + 1) ≃ Fin k := finCongr hk_eq
    let i₀' : Fin (k' + 1) := castEqv.symm i₀
    let sw : Fin (k' + 1) ≃ Fin (k' + 1) := Equiv.swap i₀' (Fin.last k')
    let e : Fin (k' + 1) ≃ Fin k := sw.trans castEqv
    have he_last : e (Fin.last k') = i₀ := by
      dsimp only [e, Equiv.trans_apply, sw]
      rw [Equiv.swap_apply_right]; exact castEqv.apply_symm_apply i₀
    have hsum_e : (∑ j : Fin (k' + 1), φ (d (e j)) * v (e j)) = 0 := by
      rw [Equiv.sum_comp e (fun i => φ (d i) * v i)]; exact hd_sum
    rw [Fin.sum_univ_castSucc, he_last] at hsum_e
    have hvi₀ : v i₀ = ∑ j : Fin k', φ (-(d i₀)⁻¹ * d (e j.castSucc)) * v (e j.castSucc) := by
      have h1 : φ (d i₀) * v i₀ = -(∑ j : Fin k', φ (d (e j.castSucc)) * v (e j.castSucc)) :=
        eq_neg_of_add_eq_zero_right hsum_e
      have hφ_nz : φ (d i₀) ≠ 0 := fun h0 => hd_nz (φ.injective (by simpa using h0))
      calc v i₀ = (φ (d i₀))⁻¹ * (φ (d i₀) * v i₀) := by rw [← mul_assoc, inv_mul_cancel₀ hφ_nz, one_mul]
        _ = (φ (d i₀))⁻¹ * (-(∑ j : Fin k', φ (d (e j.castSucc)) * v (e j.castSucc))) := by rw [h1]
        _ = ∑ j : Fin k', (-(φ (d i₀))⁻¹ * φ (d (e j.castSucc))) * v (e j.castSucc) := by
            rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin k', φ (-(d i₀)⁻¹ * d (e j.castSucc)) * v (e j.castSucc) := by
            refine Finset.sum_congr rfl fun j _ => by rw [map_mul, map_neg, map_inv₀]
    -- Now the `k'` vectors `j ↦ v (e j.castSucc)` span `F`, contradicting minimality of `k`!
    have hsmaller : ∃ v' : Fin k' → F, ∀ x : F, ∃ c' : Fin k' → ZMod p,
        x = ∑ j : Fin k', φ (c' j) * v' j := by
      refine ⟨fun j => v (e j.castSucc), fun x => ?_⟩
      obtain ⟨c, rfl⟩ := hv_span x
      rw [← Equiv.sum_comp e (fun i => φ (c i) * v i), Fin.sum_univ_castSucc, he_last, hvi₀,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine ⟨fun j => c (e j.castSucc) + c i₀ * (-(d i₀)⁻¹ * d (e j.castSucc)), ?_⟩
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_add, map_mul, map_neg, map_inv₀]; ring
    exact Nat.find_min hex (by omega : k' < k) hsmaller
  exact ⟨k, hk_pos,
    ⟨(AddEquiv.ofBijective evalComb ⟨hinj, fun x => let ⟨c, hc⟩ := hv_span x; ⟨c, hc.symm⟩⟩).symm⟩⟩

/-- Extract the `j`-th `ZMod p`-coordinate polynomial of `q : TwinPoly F n` under `e : F ≃+ (Fin k → ZMod p)`. -/
noncomputable def coordTwinPoly {F : Type} [CommRing F] {p k n : Nat}
    (e : F ≃+ (Fin k → ZMod p)) (j : Fin k) (q : TwinPoly F n) : TwinPoly (ZMod p) n :=
  ∑ m ∈ q.support, MvPolynomial.monomial m (e (q.coeff m) j)

private theorem coordTwinPoly_spec {F : Type} [CommRing F] {p k n : Nat}
    (e : F ≃+ (Fin k → ZMod p)) (j : Fin k) (q : TwinPoly F n) :
    twinLineSize (coordTwinPoly e j q) ≤ twinLineSize q ∧
    ∀ α : Fin n → Bool, evalTwin α (coordTwinPoly e j q) = e (evalTwin α q) j := by
  classical
  refine ⟨max_le_max (le_refl 1) ?_, fun α => ?_⟩
  · dsimp only [twinSize, AlgebraicProofCore.polySize, coordTwinPoly]
    refine Finset.card_le_card fun m₀ hm₀ => ?_
    by_contra hnot
    have hc0 : (∑ m ∈ q.support, MvPolynomial.monomial m (e (q.coeff m) j)).coeff m₀ = 0 := by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [MvPolynomial.coeff_monomial]
      have hne : m ≠ m₀ := fun h => hnot (h ▸ hm)
      simp [hne]
    exact (MvPolynomial.mem_support_iff.mp hm₀) hc0
  · let monTrue (m : Fin (2 * n) →₀ Nat) : Prop :=
      ∀ w ∈ m.support,
        (if h : w.val < n then α ⟨w.val, h⟩ = true else α ⟨w.val - n, by omega⟩ = false)
    have hev_mon : ∀ {R : Type} [CommRing R] (m : Fin (2 * n) →₀ Nat) (c : R),
        evalTwin α (MvPolynomial.monomial m c) = if monTrue m then c else 0 := by
      intro R _ m c
      dsimp only [evalTwin]
      rw [MvPolynomial.eval_monomial]
      split_ifs with hmt
      · have hp1 : (m.prod fun w d => (twinAssign (F := R) α w) ^ d) = 1 := by
          dsimp only [Finsupp.prod]
          refine Finset.prod_eq_one fun w hw => ?_
          have hw_t := hmt w hw
          dsimp only [twinAssign]
          by_cases hlt : w.val < n
          · simp only [hlt, ↓reduceDIte] at hw_t ⊢; simp [hw_t]
          · simp only [hlt, ↓reduceDIte] at hw_t ⊢; simp [hw_t]
        rw [hp1, mul_one]
      · dsimp only [monTrue] at hmt; push Not at hmt
        obtain ⟨w, hw, hwf⟩ := hmt
        have hp0 : (m.prod fun v d => (twinAssign (F := R) α v) ^ d) = 0 := by
          dsimp only [Finsupp.prod]
          refine Finset.prod_eq_zero hw ?_
          have hd : m w ≠ 0 := Finsupp.mem_support_iff.mp hw
          dsimp only [twinAssign]
          by_cases hlt : w.val < n
          · simp only [hlt, ↓reduceDIte] at hwf ⊢
            have hf : α ⟨w.val, hlt⟩ = false := Bool.eq_false_iff.mpr hwf
            simp [hf, zero_pow hd]
          · simp only [hlt, ↓reduceDIte] at hwf ⊢
            have ht : α ⟨w.val - n, by omega⟩ = true := Bool.eq_true_of_not_eq_false hwf
            simp [ht, zero_pow hd]
        rw [hp0, mul_zero]
    let ej : F →+ ZMod p :=
      { toFun := fun x => e x j
        map_zero' := congrFun (map_zero e) j
        map_add' := fun x y => congrFun (map_add e x y) j }
    have hq_ev : evalTwin α q = ∑ m ∈ q.support, (if monTrue m then q.coeff m else 0) := by
      conv_lhs => rw [q.as_sum]
      dsimp only [evalTwin]; rw [map_sum]
      exact Finset.sum_congr rfl fun m _ => hev_mon m (q.coeff m)
    have hcoord_ev : evalTwin α (coordTwinPoly e j q) =
        ∑ m ∈ q.support, (if monTrue m then e (q.coeff m) j else 0) := by
      dsimp only [coordTwinPoly, evalTwin]; rw [map_sum]
      exact Finset.sum_congr rfl fun m _ => hev_mon m (e (q.coeff m) j)
    rw [hcoord_ev, hq_ev]
    change _ = ej (∑ m ∈ q.support, if monTrue m then q.coeff m else 0)
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · rfl
    · exact (map_zero ej).symm

/-- **BHKS Lemma 19 (`pdl_extField_to_primeField`):**
Given `1 ≤ k` and an additive equivalence `e : F ≃+ (Fin k → ZMod p)` (in particular for any
degree-`k` finite-field extension `𝔽_{p^k}` over `𝔽_p`), any `L : PDL F n s` converts into an
explicit `L' : PDL (ZMod p) n s` computing the identical function with
`L'.rules.length = k * L.rules.length` and `L'.size ≤ k * L.size`. -/
theorem pdl_extField_to_primeField {F : Type} [CommRing F] {p k n s : Nat} (hk : 1 ≤ k)
    (e : F ≃+ (Fin k → ZMod p)) (L : PDL F n s) :
    ∃ L' : PDL (ZMod p) n s,
      (∀ α : Fin n → Bool, L'.eval α = L.eval α) ∧
      L'.rules.length = k * L.rules.length ∧
      L'.size ≤ k * L.size := by
  let L' : PDL (ZMod p) n s :=
    { rules := L.rules.flatMap fun r => (List.finRange k).map fun j => (coordTwinPoly e j r.1, r.2)
      defaultOut := L.defaultOut }
  refine ⟨L', fun α => ?_, ?_, ?_⟩
  · dsimp only [PDL.eval, L']
    have hgen : ∀ rs : List (TwinPoly F n × (Fin s → Bool)),
        pdlEvalRules α L.defaultOut
          (rs.flatMap fun r => (List.finRange k).map fun j => (coordTwinPoly e j r.1, r.2)) =
        pdlEvalRules α L.defaultOut rs := by
      intro rs; induction rs with
      | nil => rfl
      | cons r rest ih =>
          rw [List.flatMap_cons, pdlEvalRules_append, ih]
          let fallback := pdlEvalRules α L.defaultOut rest
          dsimp only [pdlEvalRules]
          split_ifs with hnz
          · have hex_j : ∃ j : Fin k, evalTwin α (coordTwinPoly e j r.1) ≠ 0 := by
              by_contra hall; push Not at hall
              have he0 : e (evalTwin α r.1) = 0 := funext fun j => by
                rw [← (coordTwinPoly_spec e j r.1).2 α]; exact hall j
              exact hnz ((AddEquiv.map_eq_zero_iff e).mp he0)
            obtain ⟨j₀, hj₀⟩ := hex_j
            have hfire : ∀ js : List (Fin k), j₀ ∈ js →
                pdlEvalRules α fallback (js.map fun j => (coordTwinPoly e j r.1, r.2)) = r.2 := by
              intro js; induction js with
              | nil => intro h; cases h
              | cons j tl ihj =>
                  intro hm; rw [List.map_cons]; dsimp only [pdlEvalRules]
                  split_ifs with hj
                  · rfl
                  · rcases List.mem_cons.mp hm with rfl | htl
                    · exact (hj hj₀).elim
                    · exact ihj htl
            exact hfire (List.finRange k) (List.mem_finRange j₀)
          · have hz0 : evalTwin α r.1 = 0 := Classical.not_not.mp hnz
            exact pdlEvalRules_eq_default_of_all_zero fun rule hrule => by
              rcases List.mem_map.mp hrule with ⟨j, _, rfl⟩
              rw [(coordTwinPoly_spec e j r.1).2 α, hz0]
              exact congrFun (map_zero e) j
    exact hgen L.rules
  · dsimp only [L']
    induction L.rules with
    | nil => simp
    | cons r rest ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
          ih, List.length_cons, Nat.mul_succ, Nat.add_comm]
  · dsimp only [PDL.size, L']
    have hsum : ∀ rs : List (TwinPoly F n × (Fin s → Bool)),
        (((rs.flatMap fun r => (List.finRange k).map fun j => (coordTwinPoly e j r.1, r.2)).map
          fun r => twinLineSize r.1)).sum ≤
        k * (rs.map fun r => twinLineSize r.1).sum := by
      intro rs; induction rs with
      | nil => simp
      | cons r rest ih =>
          rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
            Nat.mul_add]
          refine Nat.add_le_add ?_ ih
          simp only [List.map_map, Function.comp_def]
          have hbd : ∀ x ∈ (List.finRange k).map (fun j => twinLineSize (coordTwinPoly e j r.1)),
              x ≤ twinLineSize r.1 := by
            intro x hx; rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
            exact (coordTwinPoly_spec e j r.1).1
          have h1 := List.sum_le_length_nsmul _ _ hbd
          simpa [smul_eq_mul] using h1
    have h1 := hsum L.rules
    rw [Nat.mul_add, Nat.mul_one]
    omega


/-- `countP` over `List.flatMap` equals the sum of mapped `countP`s. -/
theorem countP_flatMap_eq_sum {α β : Type} (xs : List α) (f : α → List β) (Q : β → Bool) :
    (xs.flatMap f).countP Q = (xs.map fun a => (f a).countP Q).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.countP_append, ih]

/-- Cardinality of a filtered `Fin xs.length` equals `xs.countP`. -/
theorem card_filter_fin_eq_countP {α : Type} (xs : List α) (Q : α → Bool) :
    (Finset.univ.filter fun k : Fin xs.length => Q (xs[k.val]'k.isLt) = true).card =
      xs.countP Q := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      let l := a :: rest
      rw [Finset.card_filter, List.countP_cons]
      have hsum : (∑ i : Fin l.length, if Q (l[i.val]'i.isLt) = true then 1 else 0) =
          (if Q a = true then 1 else 0) +
          ∑ j : Fin rest.length, if Q (rest[j.val]'j.isLt) = true then 1 else 0 :=
        Fin.sum_univ_succ (fun i : Fin (rest.length + 1) =>
          if Q (l[i.val]'i.isLt) = true then 1 else 0)
      rw [hsum, ← Finset.card_filter, ih]
      (cases Q a <;> simp); omega

/-- Boolean satisfaction test for a twin-variable monomial `m` on input `x : Cube n`. -/
def twinMonSat {n : Nat} (x : Cube n) (m : Fin (2 * n) →₀ Nat) : Bool :=
  decide (∀ w ∈ m.support,
    if h : w.val < n then x ⟨w.val, h⟩ = true else x ⟨w.val - n, by omega⟩ = false)

/-- Evaluating `q : TwinPoly R n` on `x : Cube n` sums `q.coeff m` over satisfied monomials. -/
theorem evalTwin_eq_sum_twinMonSat {R : Type} [CommRing R] {n : Nat}
    (x : Cube n) (q : TwinPoly R n) :
    evalTwin x q = ∑ m ∈ q.support, if twinMonSat x m then q.coeff m else 0 := by
  classical
  conv_lhs => rw [q.as_sum]
  dsimp only [evalTwin]; rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval_monomial]
  dsimp only [twinMonSat]
  by_cases hsat : ∀ w ∈ m.support,
      if h : w.val < n then x ⟨w.val, h⟩ = true else x ⟨w.val - n, by omega⟩ = false
  · simp only [decide_eq_true hsat, ↓reduceIte]
    have hp1 : (m.prod fun w d => (twinAssign (F := R) x w) ^ d) = 1 := by
      dsimp only [Finsupp.prod]
      refine Finset.prod_eq_one fun w hw => ?_
      have hw_t := hsat w hw
      dsimp only [twinAssign]
      by_cases hlt : w.val < n <;> (simp only [hlt, ↓reduceDIte] at hw_t ⊢; simp [hw_t])
    rw [hp1, mul_one]
  · simp only [decide_eq_false hsat, Bool.false_eq_true, ↓reduceIte]
    push Not at hsat; obtain ⟨w, hw, hwf⟩ := hsat
    have hp0 : (m.prod fun v d => (twinAssign (F := R) x v) ^ d) = 0 := by
      dsimp only [Finsupp.prod]
      refine Finset.prod_eq_zero hw ?_
      have hd : m w ≠ 0 := Finsupp.mem_support_iff.mp hw
      dsimp only [twinAssign]
      by_cases hlt : w.val < n
      · simp only [hlt, ↓reduceDIte] at hwf ⊢
        simp [Bool.eq_false_iff.mpr hwf, zero_pow hd]
      · simp only [hlt, ↓reduceDIte] at hwf ⊢
        simp [Bool.eq_true_of_not_eq_false hwf, zero_pow hd]
    rw [hp0, mul_zero]

/-- Build an injective `Fin bound` embedding from an index map `f : α → Nat`. -/
def mkFinEmb (bound : Nat) {α : Type} (f : α → Nat) (hf : ∀ a, f a < bound)
    (hinj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) : α ↪ Fin bound :=
  ⟨fun a => ⟨f a, hf a⟩, fun ⦃a₁ a₂⦄ h => hinj a₁ a₂ (congrArg Fin.val h)⟩

/-- Re-wrapping `(mkFinEmb bound f hf hinj a).val` in `Fin K` recovers `⟨f a, h⟩`. -/
@[simp] theorem fin_mkFinEmb_eq {K bound : Nat} {α : Type} (f : α → Nat)
    (hf : ∀ a, f a < bound) (hinj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) (a : α)
    (h : (mkFinEmb bound f hf hinj a).val < K) :
    (⟨(mkFinEmb bound f hf hinj a).val, h⟩ : Fin K) = ⟨f a, h⟩ := rfl


end PNP.QBFPolynomialCalculusDegreeCore
