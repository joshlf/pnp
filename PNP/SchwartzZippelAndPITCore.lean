/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IdealProofSystemAndValiant
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

/-!
# Multivariate Schwartz–Zippel Lemma, Randomized `PIT`, and Binary Circuit Encodings

This module establishes the algebraic polynomial identity testing (`PIT`) foundations built atop
`PNP.IdealProofSystemCore` and `PNP.IdealProofSystemAndValiant`:

1. **Multivariate Schwartz–Zippel Lemma over Arbitrary Integral Domains (`Section 1`):**
   - Defines finite product grids `gridPoints n S` and zero loci `gridZeros P S` for
     `P : MvPolynomial (Fin n) R` over any integral domain `R`.
   - Proves `schwartz_zippel_zero_count_le` (`|gridZeros P S| ≤ P.totalDegree * |S|^(n - 1)`) by
     induction on the number of variables `n` via `MvPolynomial.finSuccEquiv` and univariate root
     counting (`Polynomial.card_roots'`), together with `schwartz_zippel_nonzero_point_exists`,
     characteristic-zero non-vanishing (`schwartz_zippel_charZero_exists`), `AlgCircuit` degree
     lifting (`algCircuit_schwartz_zippel`, `algCircuit_isZeroPoly_iff_grid_zero`), and concrete
     specializations over `ℤ`, `ℚ`, and prime fields `ZMod p`.
   - Note: `cslib-community/cslib-frontier` already formalizes a standalone Schwartz–Zippel lemma
     in `CslibFrontier/Foundations/Data/MvPolynomial/SchwartzZippel.lean`; here we provide a
     self-contained integral-domain version integrated directly with `AlgCircuit.toMvPoly`,
     `AlgCircuit.formalDegree`, and our `PIT` / hitting-set interfaces.

2. **`PIT ∈ coRP` Randomized Soundness, Amplification, & Non-Uniform Hitting Sets (`Section 2`):**
   - Proves one-sided randomized soundness (`pit_coRP_error_bound`): on a grid `S` of size
     `2 * d ≤ |S|`, every zero circuit evaluates to `0` everywhere while every nonzero circuit of
     formal degree `≤ d` vanishes on at most half of `S^n`, amplifying to `≤ 2^(-k)` error under
     `k`-fold independent sampling (`pit_coRP_amplified_error_bound`).
   - Proves Adleman-style non-uniform hitting-set existence (`pit_has_poly_hitting_set_nonuniform`):
     every family of `< 2^k` nonzero `n`-variate circuits of formal degree `≤ d` admits a hitting
     set `H ⊆ S^n` of size `≤ k` on any grid `|S| ≥ 2 * d`, with an explicit polynomial cardinality
     bound for all bounded-size unit-constant integer circuits (`unitConstCircuits_has_poly_hsg`).

3. **White-Box `PIT`, Black-Box Hitting-Set Generators, & Computable `circuitPITLang` (`Section 3`):**
   - Formalizes `IsHittingSetFor`, `WhiteBoxPIT`, `ExplicitHSG`, and the black-box-to-white-box
     decision bridge (`ExplicitHSG.toBoundedPIT`).
   - Constructs a self-delimiting binary codec (`encodeAlgCircuitInt` / `decodeAlgCircuitInt`) for
     `AlgCircuit ℤ n`, a computable Schwartz–Zippel zero-tester (`decideAlgCircuitIntZero`), and
     the binary language `circuitPITLang : Word → Bool`.
   - Formalizes unit-constant (`{-1, 0, 1}`) and bit-bounded-constant algebraic circuit classes
     (`HasUnitConstGates`, `HasBitBoundedConsts`, `InUnitConstVP`, `InUnitConstAlgPolySize`,
     `InBitBoundedVP`), proving exact equivalence `inBitBoundedVP_iff_inUnitConstVP` via binary
     double-and-add constant synthesis.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SchwartzZippelPIT

open PNP.IdealProofSystem
open scoped Polynomial

/-- Canonical binary word type (`List Bool`), aliased from `PNP.SATCertificate.Word`. -/
abbrev Word := PNP.SATCertificate.Word

/-! ## Section 1: Multivariate Schwartz–Zippel Lemma over Integral Domains -/

section SchwartzZippel

/-- Finite Cartesian grid `S^n` of all tuples `Fin n → R` with coordinates in `S`. -/
def gridPoints {R : Type} [DecidableEq R] (n : Nat) (S : Finset R) : Finset (Fin n → R) :=
  Fintype.piFinset fun _ : Fin n => S

/-- Membership characterization for `gridPoints n S`. -/
@[simp] theorem mem_gridPoints {R : Type} [DecidableEq R] {n : Nat} {S : Finset R}
    {a : Fin n → R} : a ∈ gridPoints n S ↔ ∀ i : Fin n, a i ∈ S :=
  Fintype.mem_piFinset

/-- Exact cardinality of the product grid `S^n`. -/
@[simp] theorem card_gridPoints {R : Type} [DecidableEq R] (n : Nat) (S : Finset R) :
    (gridPoints n S).card = S.card ^ n := by
  simp only [gridPoints, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Zero locus of `P : MvPolynomial (Fin n) R` inside the finite product grid `S^n`. -/
noncomputable def gridZeros {R : Type} [CommRing R] [DecidableEq R] {n : Nat}
    (P : MvPolynomial (Fin n) R) (S : Finset R) : Finset (Fin n → R) :=
  (gridPoints n S).filter fun a => MvPolynomial.eval a P = 0

/-- Membership characterization for `gridZeros P S`. -/
@[simp] theorem mem_gridZeros {R : Type} [CommRing R] [DecidableEq R] {n : Nat}
    {P : MvPolynomial (Fin n) R} {S : Finset R} {a : Fin n → R} :
    a ∈ gridZeros P S ↔ (∀ i : Fin n, a i ∈ S) ∧ MvPolynomial.eval a P = 0 := by
  simp only [gridZeros, Finset.mem_filter, mem_gridPoints]

/-- Every point of `gridPoints n S` is a root of the zero polynomial. -/
theorem card_gridZeros_zero {R : Type} [CommRing R] [DecidableEq R] (n : Nat) (S : Finset R) :
    (gridZeros (0 : MvPolynomial (Fin n) R) S).card = S.card ^ n := by
  have heq : gridZeros (0 : MvPolynomial (Fin n) R) S = gridPoints n S := by
    ext a; simp only [mem_gridZeros, mem_gridPoints, map_zero, and_true]
  rw [heq, card_gridPoints]

/-- `gridZeros P S` is always a subset of `gridPoints n S`, hence has cardinality `≤ |S|^n`. -/
theorem card_gridZeros_le_pow {R : Type} [CommRing R] [DecidableEq R] {n : Nat}
    (P : MvPolynomial (Fin n) R) (S : Finset R) :
    (gridZeros P S).card ≤ S.card ^ n := by
  calc (gridZeros P S).card
      ≤ (gridPoints n S).card := Finset.card_filter_le _ _
    _ = S.card ^ n := card_gridPoints n S

/-- Degree decomposition along variable `0`: for any `P : MvPolynomial (Fin (n + 1)) R`, writing
`q := MvPolynomial.finSuccEquiv R n P`, we have `q.natDegree + q.leadingCoeff.totalDegree ≤ P.totalDegree`. -/
theorem natDegree_add_leadingCoeff_totalDegree_le {R : Type} [CommRing R] {n : Nat}
    (P : MvPolynomial (Fin (n + 1)) R) :
    let q := MvPolynomial.finSuccEquiv R n P
    q.natDegree + q.leadingCoeff.totalDegree ≤ P.totalDegree := by
  intro q
  by_cases hP : P = 0
  · subst hP; simp [q]
  have hq : q ≠ 0 := by
    intro h0
    exact hP ((MvPolynomial.finSuccEquiv R n).injective (by simpa [q] using h0))
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  rw [MvPolynomial.totalDegree]
  have hne : q.leadingCoeff.support.Nonempty := MvPolynomial.support_nonempty.mpr hlc
  rw [Finset.add_sup hne]
  refine Finset.sup_le fun m hm => ?_
  have hm_nz : q.leadingCoeff.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hcons_nz : P.coeff (Finsupp.cons q.natDegree m) ≠ 0 := by
    rwa [← MvPolynomial.finSuccEquiv_coeff_coeff m P q.natDegree]
  have hcons_mem : Finsupp.cons q.natDegree m ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr hcons_nz
  have hsum : (Finsupp.cons q.natDegree m).sum (fun _ e => e) =
      q.natDegree + m.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Fin.sum_univ_succ]
    simp only [Finsupp.cons_zero, Finsupp.cons_succ]
  have hle := Finset.le_sup (f := fun s : Fin (n + 1) →₀ Nat => s.sum fun _ e => e) hcons_mem
  rw [hsum] at hle
  exact hle

/-- Univariate root bound on a finite subset `S` of an integral domain `R`: any nonzero `p : R[X]`
vanishes on at most `p.natDegree` elements of `S`. -/
theorem card_filter_poly_eval_zero_le {R : Type} [CommRing R] [IsDomain R] [DecidableEq R]
    (p : Polynomial R) (hp : p ≠ 0) (S : Finset R) :
    (S.filter fun r => p.eval r = 0).card ≤ p.natDegree := by
  have hsub : S.filter (fun r => p.eval r = 0) ⊆ p.roots.toFinset := by
    intro r hr
    rw [Finset.mem_filter] at hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hr.2
  calc (S.filter fun r => p.eval r = 0).card
      ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
    _ ≤ p.natDegree := Polynomial.card_roots' p

/-- **Multivariate Schwartz–Zippel Lemma (`schwartz_zippel_zero_count_le`):**
For any nonzero `n`-variate polynomial `P : MvPolynomial (Fin n) R` over an integral domain `R`
and any finite set `S : Finset R`, the number of roots of `P` in `S^n` is at most
`P.totalDegree * |S|^(n - 1)`. (Constructively credits `cslib-frontier`'s
`CslibFrontier/Foundations/Data/MvPolynomial/SchwartzZippel.lean`, adapted here to our
`Fin n` product-grid and `AlgCircuit` stack.) -/
theorem schwartz_zippel_zero_count_le {R : Type} [CommRing R] [IsDomain R] [DecidableEq R] :
    ∀ {n : Nat} (P : MvPolynomial (Fin n) R) (_ : P ≠ 0) (S : Finset R),
      (gridZeros P S).card ≤ P.totalDegree * S.card ^ (n - 1)
  | 0, P, hP, S => by
      have hempty : gridZeros P S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        rw [mem_gridZeros] at ha
        have hP_eq : P = MvPolynomial.C (MvPolynomial.eval a P) := by
          have hev : ∀ Q : MvPolynomial (Fin 0) R,
              (MvPolynomial.isEmptyAlgEquiv R (Fin 0)) Q = MvPolynomial.eval a Q := by
            intro Q
            induction Q using MvPolynomial.induction_on with
            | C r => simp
            | add p q ihp ihq => simp [map_add, ihp, ihq]
            | mul_X _ i _ => exact Fin.elim0 i
          have hsym := (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm_apply_apply P
          rw [hev P] at hsym
          exact hsym.symm
        rw [ha.2, map_zero] at hP_eq
        exact hP hP_eq
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  | k + 1, P, hP, S => by
      let q := MvPolynomial.finSuccEquiv R k P
      have hq : q ≠ 0 := fun h0 =>
        hP ((MvPolynomial.finSuccEquiv R k).injective (by simpa [q] using h0))
      let d := q.natDegree
      let lead : MvPolynomial (Fin k) R := q.leadingCoeff
      have hlead : lead ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
      let split : (Fin (k + 1) → R) → R × (Fin k → R) := fun a => (a 0, Fin.tail a)
      have hsplit_inj : Function.Injective split := by
        intro a b hab
        have h0 : a 0 = b 0 := congrArg Prod.fst hab
        have ht : Fin.tail a = Fin.tail b := congrArg Prod.snd hab
        funext i
        refine Fin.cases h0 (fun j => congrFun ht j) i
      let Z1 : Finset (Fin (k + 1) → R) :=
        (gridZeros P S).filter fun a => MvPolynomial.eval (Fin.tail a) lead = 0
      let Z2 : Finset (Fin (k + 1) → R) :=
        (gridZeros P S).filter fun a => MvPolynomial.eval (Fin.tail a) lead ≠ 0
      have hZ_split : (gridZeros P S).card = Z1.card + Z2.card := by
        simpa [Z1, Z2] using
          (Finset.card_filter_add_card_filter_not
            (s := gridZeros P S) (p := fun a => MvPolynomial.eval (Fin.tail a) lead = 0)).symm
      -- Bound `Z1`: tail is a zero of `lead`, head is arbitrary in `S`.
      have hZ1_sub : Z1.image split ⊆ S ×ˢ gridZeros lead S := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        rw [Finset.mem_filter, mem_gridZeros] at ha
        exact Finset.mem_product.mpr
          ⟨ha.1.1 0, mem_gridZeros.mpr ⟨fun i => ha.1.1 i.succ, ha.2⟩⟩
      have hZ1_card : Z1.card ≤ lead.totalDegree * S.card ^ k := by
        have h1 : Z1.card ≤ S.card * (gridZeros lead S).card := by
          calc Z1.card
              = (Z1.image split).card := (Finset.card_image_of_injective Z1 hsplit_inj).symm
            _ ≤ (S ×ˢ gridZeros lead S).card := Finset.card_le_card hZ1_sub
            _ = S.card * (gridZeros lead S).card := Finset.card_product _ _
        cases k with
        | zero =>
            have hih := schwartz_zippel_zero_count_le lead hlead S
            have hld0 : lead.totalDegree = 0 := by
              rw [MvPolynomial.totalDegree]
              refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m _ => ?_)
              simp [Finsupp.sum_fintype]
            rw [hld0, Nat.zero_mul] at hih
            have hz0 : (gridZeros lead S).card = 0 := Nat.eq_zero_of_le_zero hih
            rw [hz0, Nat.mul_zero] at h1
            exact Nat.le_trans h1 (Nat.zero_le _)
        | succ k' =>
            have hih := schwartz_zippel_zero_count_le lead hlead S
            simp only [Nat.add_sub_cancel] at hih
            calc Z1.card
                ≤ S.card * (gridZeros lead S).card := h1
              _ ≤ S.card * (lead.totalDegree * S.card ^ k') := Nat.mul_le_mul_left _ hih
              _ = lead.totalDegree * S.card ^ (k' + 1) := by rw [Nat.pow_succ]; ring
      -- Bound `Z2`: for each `t ∈ gridPoints k S` with `eval t lead ≠ 0`, at most `d` heads in `S`.
      have hZ2_sub : Z2.image split ⊆
          (gridPoints k S).biUnion fun t =>
            (if MvPolynomial.eval t lead = 0 then ∅
             else (S.filter fun r => (q.map (MvPolynomial.eval t)).eval r = 0).image
               fun r => (r, t)) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        rw [Finset.mem_filter, mem_gridZeros] at ha
        refine Finset.mem_biUnion.mpr ⟨Fin.tail a, mem_gridPoints.mpr (fun i => ha.1.1 i.succ), ?_⟩
        simp only [ha.2, ↓reduceIte, Finset.mem_image, Finset.mem_filter]
        refine ⟨a 0, ⟨ha.1.1 0, ?_⟩, rfl⟩
        have hcons : Fin.cons (a 0) (Fin.tail a) = a := Fin.cons_self_tail a
        have hev := MvPolynomial.eval_eq_eval_mv_eval' (Fin.tail a) (a 0) P
        rw [hcons, ha.1.2] at hev
        exact hev.symm
      have hZ2_card : Z2.card ≤ d * S.card ^ k := by
        calc Z2.card
            = (Z2.image split).card := (Finset.card_image_of_injective Z2 hsplit_inj).symm
          _ ≤ ((gridPoints k S).biUnion fun t =>
                if MvPolynomial.eval t lead = 0 then ∅
                else (S.filter fun r => (q.map (MvPolynomial.eval t)).eval r = 0).image
                  fun r => (r, t)).card := Finset.card_le_card hZ2_sub
          _ ≤ ∑ t ∈ gridPoints k S,
                (if MvPolynomial.eval t lead = 0 then (∅ : Finset (R × (Fin k → R)))
                 else (S.filter fun r => (q.map (MvPolynomial.eval t)).eval r = 0).image
                   fun r => (r, t)).card := Finset.card_biUnion_le
          _ ≤ ∑ _t ∈ gridPoints k S, d := by
                refine Finset.sum_le_sum fun t _ => ?_
                by_cases ht : MvPolynomial.eval t lead = 0
                · simp [ht]
                · simp only [ht, ↓reduceIte]
                  let qt : Polynomial R := q.map (MvPolynomial.eval t)
                  have hqt_coeff : qt.coeff d = MvPolynomial.eval t lead := by
                    dsimp only [qt, lead, d, Polynomial.leadingCoeff]
                    exact Polynomial.coeff_map (MvPolynomial.eval t) q.natDegree
                  have hqt_ne : qt ≠ 0 := by
                    intro h0
                    rw [h0, Polynomial.coeff_zero] at hqt_coeff
                    exact ht hqt_coeff.symm
                  have hqt_deg : qt.natDegree ≤ d := Polynomial.natDegree_map_le
                  calc ((S.filter fun r => qt.eval r = 0).image fun r => (r, t)).card
                      ≤ (S.filter fun r => qt.eval r = 0).card := Finset.card_image_le
                    _ ≤ qt.natDegree := card_filter_poly_eval_zero_le qt hqt_ne S
                    _ ≤ d := hqt_deg
          _ = (gridPoints k S).card * d := by simp [Finset.sum_const, smul_eq_mul]
          _ = d * S.card ^ k := by rw [card_gridPoints, Nat.mul_comm]
      have hdeg := natDegree_add_leadingCoeff_totalDegree_le P
      simp only [Nat.add_sub_cancel]
      calc (gridZeros P S).card
          = Z1.card + Z2.card := hZ_split
        _ ≤ lead.totalDegree * S.card ^ k + d * S.card ^ k := Nat.add_le_add hZ1_card hZ2_card
        _ = (d + lead.totalDegree) * S.card ^ k := by ring
        _ ≤ P.totalDegree * S.card ^ k := Nat.mul_le_mul_right _ hdeg

/-- Degree-parameterized Schwartz–Zippel bound: if `P ≠ 0` and `P.totalDegree ≤ d`, then `P` has at
most `d * |S|^(n - 1)` roots in `S^n`. -/
theorem schwartz_zippel_deg_bound {R : Type} [CommRing R] [IsDomain R] [DecidableEq R]
    {n d : Nat} {P : MvPolynomial (Fin n) R} (hP : P ≠ 0) (hd : P.totalDegree ≤ d)
    (S : Finset R) :
    (gridZeros P S).card ≤ d * S.card ^ (n - 1) :=
  Nat.le_trans (schwartz_zippel_zero_count_le P hP S) (Nat.mul_le_mul_right _ hd)

/-- **Schwartz–Zippel Non-Root Existence (`schwartz_zippel_nonzero_point_exists`):**
If `P : MvPolynomial (Fin n) R` is nonzero of total degree `≤ d` over an integral domain `R` and
`|S| > d`, then there exists a grid point `a ∈ S^n` at which `P(a) ≠ 0`. -/
theorem schwartz_zippel_nonzero_point_exists {R : Type} [CommRing R] [IsDomain R] [DecidableEq R]
    {n d : Nat} {P : MvPolynomial (Fin n) R} (hP : P ≠ 0) (hd : P.totalDegree ≤ d)
    {S : Finset R} (hS : d < S.card) :
    ∃ a ∈ gridPoints n S, MvPolynomial.eval a P ≠ 0 := by
  have hSpos : 0 < S.card := Nat.lt_of_le_of_lt (Nat.zero_le d) hS
  have hlt : (gridZeros P S).card < (gridPoints n S).card := by
    rw [card_gridPoints]
    cases n with
    | zero =>
        have h0 := schwartz_zippel_zero_count_le P hP S
        have htd : P.totalDegree = 0 := by
          rw [MvPolynomial.totalDegree]
          refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m _ => ?_)
          simp [Finsupp.sum_fintype]
        rw [htd, Nat.zero_mul] at h0
        simp only [Nat.pow_zero]; omega
    | succ k =>
        have hbd := schwartz_zippel_deg_bound hP hd S
        simp only [Nat.add_sub_cancel] at hbd
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Nat.lt_of_le_of_lt hbd (Nat.mul_lt_mul_of_pos_right hS (Nat.pow_pos hSpos))
  obtain ⟨a, ha_mem, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨a, ha_mem, fun h0 => ha_not (mem_gridZeros.mpr ⟨mem_gridPoints.mp ha_mem, h0⟩)⟩

/-- Canonical `{0, 1, ..., d}` grid inside any characteristic-zero ring `R`. -/
def natCastGrid (R : Type) [CommRing R] [DecidableEq R] (d : Nat) : Finset R :=
  (Finset.range (d + 1)).image (fun k : Nat => (k : R))

/-- In any characteristic-zero ring `R`, `natCastGrid R d` has exact cardinality `d + 1`. -/
theorem card_natCastGrid (R : Type) [CommRing R] [CharZero R] [DecidableEq R] (d : Nat) :
    (natCastGrid R d).card = d + 1 := by
  unfold natCastGrid
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]

/-- **Characteristic-Zero Non-Vanishing (`schwartz_zippel_charZero_exists`):**
Every nonzero polynomial `P : MvPolynomial (Fin n) R` over an integral domain `R` of characteristic
`0` is nonzero at some point `a : Fin n → R` with coordinates in `{0, ..., P.totalDegree}`. -/
theorem schwartz_zippel_charZero_exists {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    [DecidableEq R] {n : Nat} {P : MvPolynomial (Fin n) R} (hP : P ≠ 0) :
    ∃ a ∈ gridPoints n (natCastGrid R P.totalDegree), MvPolynomial.eval a P ≠ 0 := by
  apply schwartz_zippel_nonzero_point_exists hP (Nat.le_refl _)
  rw [card_natCastGrid]; exact Nat.lt_succ_self _

/-- Evaluation of `C.toMvPoly` via `MvPolynomial.eval a` agrees identically with `C.eval a`. -/
theorem eval_toMvPoly_eq_eval {R : Type} [CommRing R] {n : Nat}
    (C : AlgCircuit R n) (a : Fin n → R) :
    MvPolynomial.eval a C.toMvPoly = C.eval a := by
  exact C.eval₂Hom_toMvPoly (RingHom.id R) a

/-- **Algebraic Circuit Schwartz–Zippel Bound (`algCircuit_schwartz_zippel`):**
For any algebraic circuit `C : AlgCircuit R n` over an integral domain `R` that is not formally
zero (`¬ C.IsZeroPoly`), `C.eval` vanishes on at most `C.formalDegree * |S|^(n - 1)` points of `S^n`. -/
theorem algCircuit_schwartz_zippel {R : Type} [CommRing R] [IsDomain R] [DecidableEq R]
    {n : Nat} (C : AlgCircuit R n) (hC : ¬ C.IsZeroPoly) (S : Finset R) :
    ((gridPoints n S).filter fun a => C.eval a = 0).card ≤
      C.formalDegree * S.card ^ (n - 1) := by
  have hnz : C.toMvPoly ≠ 0 := fun h0 => hC (C.isZeroPoly_iff_toMvPoly_eq_zero.mpr h0)
  have heq : ((gridPoints n S).filter fun a => C.eval a = 0) = gridZeros C.toMvPoly S := by
    ext a; simp only [Finset.mem_filter, gridZeros, eval_toMvPoly_eq_eval]
  rw [heq]
  exact schwartz_zippel_deg_bound hnz C.totalDegree_toMvPoly_le S

/-- **Formal Identity vs. Grid Vanishing Equivalence (`algCircuit_isZeroPoly_iff_grid_zero`):**
Over an integral domain `R` and any finite grid `S` with `C.formalDegree < |S|`, an algebraic
circuit `C` computes the formal zero polynomial if and only if `C.eval a = 0` for all `a ∈ S^n`. -/
theorem algCircuit_isZeroPoly_iff_grid_zero {R : Type} [CommRing R] [IsDomain R] [DecidableEq R]
    {n : Nat} (C : AlgCircuit R n) {S : Finset R} (hS : C.formalDegree < S.card) :
    C.IsZeroPoly ↔ ∀ a ∈ gridPoints n S, C.eval a = 0 := by
  constructor
  · intro h0 a _
    exact h0 (RingHom.id R) a
  · intro hgrid
    by_contra hnz
    have hp : C.toMvPoly ≠ 0 := fun h => hnz (C.isZeroPoly_iff_toMvPoly_eq_zero.mpr h)
    obtain ⟨a, ha, hne⟩ :=
      schwartz_zippel_nonzero_point_exists hp C.totalDegree_toMvPoly_le hS
    rw [eval_toMvPoly_eq_eval] at hne
    exact hne (hgrid a ha)

/-- Concrete integer grid `{0, 1, ..., d}` of cardinality `d + 1`. -/
def intGrid (d : Nat) : Finset ℤ := natCastGrid ℤ d

/-- Cardinality of `intGrid d` equals `d + 1`. -/
@[simp] theorem card_intGrid (d : Nat) : (intGrid d).card = d + 1 :=
  card_natCastGrid ℤ d

/-- Concrete rational grid `{0, 1, ..., d}` of cardinality `d + 1`. -/
def ratGrid (d : Nat) : Finset ℚ := natCastGrid ℚ d

/-- Cardinality of `ratGrid d` equals `d + 1`. -/
@[simp] theorem card_ratGrid (d : Nat) : (ratGrid d).card = d + 1 :=
  card_natCastGrid ℚ d

/-- Concrete full prime-field grid `Finset.univ : Finset (ZMod p)`. -/
def zmodGrid (p : Nat) [NeZero p] : Finset (ZMod p) := Finset.univ

/-- Cardinality of `zmodGrid p` equals `p`. -/
@[simp] theorem card_zmodGrid (p : Nat) [NeZero p] : (zmodGrid p).card = p := by
  simp [zmodGrid, ZMod.card]

/-- Integer specialization of `algCircuit_isZeroPoly_iff_grid_zero`. -/
theorem algCircuit_isZeroPoly_iff_intGrid {n : Nat} (C : AlgCircuit ℤ n) :
    C.IsZeroPoly ↔ ∀ a ∈ gridPoints n (intGrid C.formalDegree), C.eval a = 0 :=
  algCircuit_isZeroPoly_iff_grid_zero C (by rw [card_intGrid]; exact Nat.lt_succ_self _)

/-- Rational specialization of `algCircuit_isZeroPoly_iff_grid_zero`. -/
theorem algCircuit_isZeroPoly_iff_ratGrid {n : Nat} (C : AlgCircuit ℚ n) :
    C.IsZeroPoly ↔ ∀ a ∈ gridPoints n (ratGrid C.formalDegree), C.eval a = 0 :=
  algCircuit_isZeroPoly_iff_grid_zero C (by rw [card_ratGrid]; exact Nat.lt_succ_self _)

/-- Prime-field `ZMod p` specialization of `algCircuit_isZeroPoly_iff_grid_zero` for `p > deg`. -/
theorem algCircuit_isZeroPoly_iff_zmodGrid {p n : Nat} (hp : Nat.Prime p)
    (C : AlgCircuit (ZMod p) n) (hdeg : C.formalDegree < p) :
    have : NeZero p := ⟨hp.ne_zero⟩
    C.IsZeroPoly ↔ ∀ a ∈ gridPoints n (zmodGrid p), C.eval a = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hnt : Nontrivial (ZMod p) := by
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one] at hv
    exact Nat.zero_ne_one hv
  have hnzd : NoZeroDivisors (ZMod p) := ⟨fun {a b} hab => by
    have hv : (a * b).val = 0 := by rw [hab, ZMod.val_zero]
    rw [ZMod.val_mul] at hv
    rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hv) with ha | hb
    · exact Or.inl ((ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt ha (ZMod.val_lt a)))
    · exact Or.inr ((ZMod.val_eq_zero b).mp (Nat.eq_zero_of_dvd_of_lt hb (ZMod.val_lt b)))⟩
  have : IsDomain (ZMod p) := NoZeroDivisors.to_isDomain (ZMod p)
  exact algCircuit_isZeroPoly_iff_grid_zero C (by rw [card_zmodGrid]; exact hdeg)

end SchwartzZippel

/-! ## Section 2: `PIT ∈ coRP` Randomized Soundness, Amplification, & Non-Uniform Hitting Sets -/

section PITRandomizedAndNonUniform

/-- **Algebraic `PIT ∈ coRP` Randomized Soundness (`pit_coRP_error_bound`):**
On any grid `S` of size `|S| ≥ 2 * d` over an integral domain `R`:
- Every zero circuit evaluates to `0` on all `|S|^n` grid points (zero false negatives);
- Every nonzero circuit of formal degree `≤ d` vanishes on at most `|S|^n / 2` grid points
  (`2 * |zeros| ≤ |S|^n`, one-sided error `≤ 1/2`). -/
theorem pit_coRP_error_bound {R : Type} [CommRing R] [IsDomain R] [DecidableEq R]
    {n d : Nat} (C : AlgCircuit R n) (S : Finset R) (hS_2d : 2 * d ≤ S.card) :
    (C.IsZeroPoly → ((gridPoints n S).filter fun a => C.eval a = 0).card = S.card ^ n) ∧
    (¬ C.IsZeroPoly → C.formalDegree ≤ d →
      2 * ((gridPoints n S).filter fun a => C.eval a = 0).card ≤ S.card ^ n) := by
  constructor
  · intro h0
    have heq : ((gridPoints n S).filter fun a => C.eval a = 0) = gridPoints n S := by
      ext a; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro _; exact h0 (RingHom.id R) a
    rw [heq, card_gridPoints]
  · intro hnz hdeg
    have hsz := algCircuit_schwartz_zippel C hnz S
    cases n with
    | zero =>
        have hnz' : C.toMvPoly ≠ 0 := fun h => hnz (C.isZeroPoly_iff_toMvPoly_eq_zero.mpr h)
        have h0 := schwartz_zippel_zero_count_le C.toMvPoly hnz' S
        have htd : C.toMvPoly.totalDegree = 0 := by
          rw [MvPolynomial.totalDegree]
          refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m _ => ?_)
          simp [Finsupp.sum_fintype]
        rw [htd, Nat.zero_mul] at h0
        have heq : ((gridPoints 0 S).filter fun a => C.eval a = 0) = gridZeros C.toMvPoly S := by
          ext a; simp only [Finset.mem_filter, gridZeros, eval_toMvPoly_eq_eval]
        rw [heq]; simp only [Nat.pow_zero]; omega
    | succ k =>
        simp only [Nat.add_sub_cancel] at hsz
        calc 2 * ((gridPoints (k + 1) S).filter fun a => C.eval a = 0).card
            ≤ 2 * (C.formalDegree * S.card ^ k) := Nat.mul_le_mul_left 2 hsz
          _ = (2 * C.formalDegree) * S.card ^ k := by ring
          _ ≤ (2 * d) * S.card ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hdeg)
          _ ≤ S.card * S.card ^ k := Nat.mul_le_mul_right _ hS_2d
          _ = S.card ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Space of `k`-fold independent grid samples `(S^n)^k`. -/
def gridTuples {R : Type} [DecidableEq R] (k n : Nat) (S : Finset R) :
    Finset (Fin k → Fin n → R) :=
  Fintype.piFinset fun _ : Fin k => gridPoints n S

/-- Cardinality of `(S^n)^k` is `(S.card ^ n) ^ k`. -/
@[simp] theorem card_gridTuples {R : Type} [DecidableEq R] (k n : Nat) (S : Finset R) :
    (gridTuples k n S).card = (S.card ^ n) ^ k := by
  simp only [gridTuples, Fintype.card_piFinset, Finset.prod_const, card_gridPoints,
    Finset.card_univ, Fintype.card_fin]

/-- Set of `k`-tuples of grid points on which `C` erroneously evaluates to `0` at every sample. -/
def gridTupleZeros {R : Type} [CommRing R] [DecidableEq R] {n : Nat}
    (k : Nat) (C : AlgCircuit R n) (S : Finset R) : Finset (Fin k → Fin n → R) :=
  Fintype.piFinset fun _ : Fin k => (gridPoints n S).filter fun a => C.eval a = 0

/-- Membership in `gridTupleZeros k C S`: every sample lies in `S^n` and annihilates `C`. -/
@[simp] theorem mem_gridTupleZeros {R : Type} [CommRing R] [DecidableEq R] {n : Nat}
    {k : Nat} {C : AlgCircuit R n} {S : Finset R} {ts : Fin k → Fin n → R} :
    ts ∈ gridTupleZeros k C S ↔
      ∀ j : Fin k, ts j ∈ gridPoints n S ∧ C.eval (ts j) = 0 := by
  simp only [gridTupleZeros, Fintype.mem_piFinset, Finset.mem_filter]

/-- **`k`-Fold Independent Amplification (`pit_coRP_amplified_error_bound`):**
Under `k` independent random grid samples from `S^n` (`|S| ≥ 2 * d`), any nonzero circuit
of formal degree `≤ d` passes all `k` tests on at most `2^(-k)` of `(S^n)^k`. -/
theorem pit_coRP_amplified_error_bound {R : Type} [CommRing R] [IsDomain R] [DecidableEq R]
    {n d k : Nat} (C : AlgCircuit R n) (hC : ¬ C.IsZeroPoly) (hd : C.formalDegree ≤ d)
    (S : Finset R) (hS_2d : 2 * d ≤ S.card) :
    2 ^ k * (gridTupleZeros k C S).card ≤ (S.card ^ n) ^ k := by
  have h1 := (pit_coRP_error_bound C S hS_2d).2 hC hd
  have hcard : (gridTupleZeros k C S).card =
      (((gridPoints n S).filter fun a => C.eval a = 0).card) ^ k := by
    simp only [gridTupleZeros, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hcard, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left h1 k

/-- Hitting-set predicate: `H ⊆ R^n` hits every nonzero algebraic circuit in class `𝒞`. -/
def IsHittingSetFor (R : Type) [CommRing R] {n : Nat}
    (H : Finset (Fin n → R)) (𝒞 : AlgCircuit R n → Prop) : Prop :=
  ∀ C : AlgCircuit R n, 𝒞 C → ¬ C.IsZeroPoly → ∃ a ∈ H, C.eval a ≠ 0

/-- **Adleman-Style Non-Uniform Hitting-Set Existence (`pit_has_poly_hitting_set_nonuniform`):**
For any finite family `ℱ` of `n`-variate circuits of formal degree `≤ d` with `|ℱ| < 2^k` and any
grid `S` with `|S| ≥ max 1 (2 * d)`, there exists a hitting set `H ⊆ S^n` of cardinality `≤ k`
hitting every nonzero circuit in `ℱ`. -/
theorem pit_has_poly_hitting_set_nonuniform {R : Type} [CommRing R] [IsDomain R] [DecidableEq R]
    {n d k : Nat} (ℱ : Finset (AlgCircuit R n))
    (hdeg : ∀ C ∈ ℱ, C.formalDegree ≤ d) (hcard : ℱ.card < 2 ^ k)
    (S : Finset R) (hS_pos : 1 ≤ S.card) (hS_2d : 2 * d ≤ S.card) :
    ∃ H : Finset (Fin n → R), H ⊆ gridPoints n S ∧ H.card ≤ k ∧
      IsHittingSetFor R H (fun C => C ∈ ℱ) := by
  classical
  let ℱnz := ℱ.filter fun C => ¬ C.IsZeroPoly
  let Bad : Finset (Fin k → Fin n → R) := ℱnz.biUnion fun C => gridTupleZeros k C S
  have hBad_sub : Bad ⊆ gridTuples k n S := by
    intro ts hts
    rcases Finset.mem_biUnion.mp hts with ⟨C, _, htsC⟩
    rw [mem_gridTupleZeros] at htsC
    exact Fintype.mem_piFinset.mpr fun j => (htsC j).1
  have hpow_pos : 0 < (S.card ^ n) ^ k := Nat.pow_pos (Nat.pow_pos hS_pos)
  have h2k_Bad : 2 ^ k * Bad.card < 2 ^ k * (gridTuples k n S).card := by
    rw [card_gridTuples]
    calc 2 ^ k * Bad.card
        ≤ 2 ^ k * ∑ C ∈ ℱnz, (gridTupleZeros k C S).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ C ∈ ℱnz, 2 ^ k * (gridTupleZeros k C S).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _C ∈ ℱnz, (S.card ^ n) ^ k := by
          refine Finset.sum_le_sum fun C hC => ?_
          rw [Finset.mem_filter] at hC
          exact pit_coRP_amplified_error_bound C hC.2 (hdeg C hC.1) S hS_2d
      _ = ℱnz.card * (S.card ^ n) ^ k := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ℱ.card * (S.card ^ n) ^ k := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ < 2 ^ k * (S.card ^ n) ^ k := Nat.mul_lt_mul_of_pos_right hcard hpow_pos
  have hBad_lt : Bad.card < (gridTuples k n S).card := Nat.lt_of_mul_lt_mul_left h2k_Bad
  obtain ⟨ts, hts_mem, hts_notBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt
  let H : Finset (Fin n → R) := Finset.univ.image ts
  refine ⟨H, ?_, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
    exact Fintype.mem_piFinset.mp hts_mem j
  · calc H.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
  · intro C hC hnz
    have hCnz : C ∈ ℱnz := Finset.mem_filter.mpr ⟨hC, hnz⟩
    by_contra hnone
    push Not at hnone
    apply hts_notBad
    refine Finset.mem_biUnion.mpr ⟨C, hCnz, mem_gridTupleZeros.mpr fun j => ?_⟩
    exact ⟨Fintype.mem_piFinset.mp hts_mem j, hnone (ts j) (Finset.mem_image_of_mem ts (Finset.mem_univ j))⟩

end PITRandomizedAndNonUniform

/-! ## Section 3: White-Box `PIT`, Explicit Hitting-Set Generators, & `CircuitPIT` -/

section PITInterfacesAndCodec

/-- White-box deterministic `PIT` decider over commutative ring `R`, extending
`IdealProofSystem.PITOracle R`. -/
structure WhiteBoxPIT (R : Type) [CommRing R] where
  decideZero : ∀ {n : Nat}, AlgCircuit R n → Bool
  sound_complete : ∀ {n : Nat} (C : AlgCircuit R n), decideZero C = true ↔ C.IsZeroPoly

/-- Convert a `WhiteBoxPIT R` into an `IdealProofSystem.PITOracle R`. -/
def WhiteBoxPIT.toPITOracle {R : Type} [CommRing R] (W : WhiteBoxPIT R) : PITOracle R where
  isZero := W.decideZero
  spec := W.sound_complete

/-- Convert an `IdealProofSystem.PITOracle R` into a `WhiteBoxPIT R`. -/
def pitOracleToWhiteBox {R : Type} [CommRing R] (O : PITOracle R) : WhiteBoxPIT R where
  decideZero := O.isZero
  sound_complete := O.spec

/-- Black-box `PIT` / Explicit Hitting-Set Generator (`ExplicitHSG`) over commutative ring `R`:
for each parameter `n`, outputs `card n` explicit points in `R^(numVars n)` hitting every nonzero
circuit of `size ≤ sizeBound n` and `formalDegree ≤ degBound n`. -/
structure ExplicitHSG (R : Type) [CommRing R] where
  numVars : Nat → Nat
  sizeBound : Nat → Nat
  degBound : Nat → Nat
  card : Nat → Nat
  pts : (n : Nat) → Fin (card n) → (Fin (numVars n) → R)
  hits : ∀ (n : Nat) (C : AlgCircuit R (numVars n)),
    C.size ≤ sizeBound n → C.formalDegree ≤ degBound n → ¬ C.IsZeroPoly →
    ∃ j : Fin (card n), C.eval (pts n j) ≠ 0

/-- Black-box decision procedure derived from an `ExplicitHSG`: evaluates `C` on every generator
point and returns `true` iff all evaluations vanish. -/
def ExplicitHSG.testCircuit {R : Type} [CommRing R] [DecidableEq R]
    (G : ExplicitHSG R) (n : Nat) (C : AlgCircuit R (G.numVars n)) : Bool :=
  (List.finRange (G.card n)).all fun j => decide (C.eval (G.pts n j) = 0)

/-- **Black-Box-to-White-Box Soundness & Completeness (`ExplicitHSG.testCircuit_iff_isZeroPoly`):**
On every circuit `C` within the generator's size and degree bounds, `G.testCircuit n C = true` if
and only if `C.IsZeroPoly`. -/
theorem ExplicitHSG.testCircuit_iff_isZeroPoly {R : Type} [CommRing R] [DecidableEq R]
    (G : ExplicitHSG R) (n : Nat) (C : AlgCircuit R (G.numVars n))
    (hsize : C.size ≤ G.sizeBound n) (hdeg : C.formalDegree ≤ G.degBound n) :
    G.testCircuit n C = true ↔ C.IsZeroPoly := by
  unfold ExplicitHSG.testCircuit
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  constructor
  · intro hall
    by_contra hnz
    obtain ⟨j, hj⟩ := G.hits n C hsize hdeg hnz
    exact hj (hall j)
  · intro h0 j
    exact h0 (RingHom.id R) (G.pts n j)

/-! ### Self-Delimiting Binary Codec for `AlgCircuit ℤ n` and Computable `circuitPITLang` -/

/-- LSB-first canonical binary digit list of a natural number (`0 ↦ []`). -/
def natToBits : Nat → Word
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: natToBits ((n + 1) / 2)
termination_by n => n
decreasing_by exact Nat.div_lt_self (Nat.succ_pos n) (by decide)

/-- Decode an LSB-first binary digit list back to a natural number. -/
def bitsToNatLSB : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNatLSB bs

/-- `bitsToNatLSB (natToBits k) = k` for every `k : Nat`. -/
theorem bitsToNatLSB_natToBits (k : Nat) : bitsToNatLSB (natToBits k) = k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
      cases k with
      | zero => simp [natToBits, bitsToNatLSB]
      | succ m =>
          rw [natToBits, bitsToNatLSB]
          have hih := ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))
          rw [hih]
          by_cases hmod : (m + 1) % 2 = 1
          · simp [hmod]; omega
          · have h0 : (m + 1) % 2 = 0 := by omega
            simp [h0]; omega

/-- Length bound `(natToBits k).length ≤ k`. -/
theorem natToBits_length_le (k : Nat) : (natToBits k).length ≤ k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
      cases k with
      | zero => simp [natToBits]
      | succ m =>
          rw [natToBits, List.length_cons]
          have hih := ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))
          omega

/-- Logarithmic length bound: `k < 2 ^ b` implies `(natToBits k).length ≤ b`. -/
theorem natToBits_length_le_of_lt_pow {k b : Nat} (h : k < 2 ^ b) :
    (natToBits k).length ≤ b := by
  induction b generalizing k with
  | zero =>
      have hk0 : k = 0 := by simp at h; omega
      subst hk0; simp [natToBits]
  | succ b ih =>
      cases k with
      | zero => simp [natToBits]
      | succ m =>
          rw [natToBits, List.length_cons]
          rw [Nat.pow_succ] at h
          exact Nat.succ_le_succ (ih (by omega))

/-- Self-delimiting binary encoding of a natural number: `unary |bits| ++ bits`. -/
def encodeNatBin (k : Nat) : Word :=
  let bs := natToBits k
  PNP.SATCertificate.unary bs.length ++ bs

/-- Decode a leading `encodeNatBin` prefix from a binary word. -/
def decodeNatBin (w : Word) : Option (Nat × Word) :=
  match PNP.SATCertificate.parseUnary w with
  | none => none
  | some (len, rest) =>
      if len ≤ rest.length then
        some (bitsToNatLSB (rest.take len), rest.drop len)
      else none

/-- `decodeNatBin` is an exact left inverse of `encodeNatBin` on any suffix `rest`. -/
@[simp] theorem decodeNatBin_encodeNatBin (k : Nat) (rest : Word) :
    decodeNatBin (encodeNatBin k ++ rest) = some (k, rest) := by
  unfold encodeNatBin decodeNatBin
  rw [List.append_assoc, PNP.SATCertificate.parseUnary_append]
  have hle : (natToBits k).length ≤ (natToBits k ++ rest).length := by simp
  simp only [hle, ↓reduceIte, List.take_left, List.drop_left, bitsToNatLSB_natToBits]

/-- Self-delimiting binary encoding of a signed integer `z : ℤ`: sign bit plus `encodeNatBin |z|`. -/
def encodeIntBin (z : ℤ) : Word :=
  decide (z < 0) :: encodeNatBin z.natAbs

/-- Decode a leading `encodeIntBin` prefix from a binary word. -/
def decodeIntBin : Word → Option (ℤ × Word)
  | [] => none
  | isNeg :: rest =>
      (decodeNatBin rest).map fun p =>
        (if isNeg then -(p.1 : ℤ) else (p.1 : ℤ), p.2)

/-- `decodeIntBin` is an exact left inverse of `encodeIntBin` on any suffix `rest`. -/
@[simp] theorem decodeIntBin_encodeIntBin (z : ℤ) (rest : Word) :
    decodeIntBin (encodeIntBin z ++ rest) = some (z, rest) := by
  unfold encodeIntBin decodeIntBin
  simp only [List.cons_append, decodeNatBin_encodeNatBin, Option.map_some]
  congr 1
  by_cases hz : z < 0
  · simp only [hz, decide_true, ↓reduceIte, Prod.mk.injEq, and_true]
    omega
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
    omega

/-- Self-delimiting binary encoding of a single `AlgGate ℤ n` using 2-bit opcodes `00..11`. -/
def encodeAlgGateInt {n : Nat} : AlgGate ℤ n → Word
  | .const c => [false, false] ++ encodeIntBin c
  | .var v => [false, true] ++ encodeNatBin v.val
  | .add i j => [true, false] ++ encodeNatBin i ++ encodeNatBin j
  | .mul i j => [true, true] ++ encodeNatBin i ++ encodeNatBin j

/-- Decode a leading `AlgGate ℤ n` prefix from a binary word. -/
def decodeAlgGateInt (n : Nat) : Word → Option (AlgGate ℤ n × Word)
  | false :: false :: rest =>
      (decodeIntBin rest).map fun p => (.const p.1, p.2)
  | false :: true :: rest =>
      (decodeNatBin rest).bind fun p =>
        if h : p.1 < n then some (.var ⟨p.1, h⟩, p.2) else none
  | true :: false :: rest =>
      (decodeNatBin rest).bind fun p1 =>
        (decodeNatBin p1.2).map fun p2 => (.add p1.1 p2.1, p2.2)
  | true :: true :: rest =>
      (decodeNatBin rest).bind fun p1 =>
        (decodeNatBin p1.2).map fun p2 => (.mul p1.1 p2.1, p2.2)
  | _ => none

/-- `decodeAlgGateInt` is an exact left inverse of `encodeAlgGateInt` on any suffix `rest`. -/
@[simp] theorem decodeAlgGateInt_encodeAlgGateInt {n : Nat} (g : AlgGate ℤ n) (rest : Word) :
    decodeAlgGateInt n (encodeAlgGateInt g ++ rest) = some (g, rest) := by
  cases g with
  | const c => simp [encodeAlgGateInt, decodeAlgGateInt]
  | var v =>
      simp only [encodeAlgGateInt, List.cons_append, List.nil_append, decodeAlgGateInt,
        decodeNatBin_encodeNatBin, Option.bind_some, v.isLt, ↓reduceDIte, Fin.eta]
  | add i j =>
      simp only [encodeAlgGateInt, List.append_assoc, List.cons_append, List.nil_append,
        decodeAlgGateInt, decodeNatBin_encodeNatBin, Option.bind_some, Option.map_some]
  | mul i j =>
      simp only [encodeAlgGateInt, List.append_assoc, List.cons_append, List.nil_append,
        decodeAlgGateInt, decodeNatBin_encodeNatBin, Option.bind_some, Option.map_some]

/-- Decode `k` consecutive `AlgGate ℤ n` entries from a binary word. -/
def decodeAlgGateListInt (n : Nat) : Nat → Word → Option (List (AlgGate ℤ n) × Word)
  | 0, w => some ([], w)
  | k + 1, w =>
      (decodeAlgGateInt n w).bind fun p =>
        (decodeAlgGateListInt n k p.2).map fun q => (p.1 :: q.1, q.2)

/-- `decodeAlgGateListInt` recovers any gate list `gs` from `gs.flatMap encodeAlgGateInt ++ rest`. -/
theorem decodeAlgGateListInt_flatMap {n : Nat} :
    ∀ (gs : List (AlgGate ℤ n)) (rest : Word),
      decodeAlgGateListInt n gs.length (gs.flatMap encodeAlgGateInt ++ rest) = some (gs, rest)
  | [], rest => rfl
  | g :: gs, rest => by
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decodeAlgGateListInt,
        decodeAlgGateInt_encodeAlgGateInt, Option.bind_some,
        decodeAlgGateListInt_flatMap gs rest, Option.map_some]

/-- Self-delimiting binary encoding of an integer algebraic circuit `C : AlgCircuit ℤ n`. -/
def encodeAlgCircuitInt {n : Nat} (C : AlgCircuit ℤ n) : Word :=
  encodeNatBin n ++ encodeNatBin C.gates.length ++
    (C.gates.flatMap encodeAlgGateInt) ++ encodeNatBin C.out

/-- Total decoder for `encodeAlgCircuitInt`, rejecting malformed inputs or trailing bits. -/
def decodeAlgCircuitInt (w : Word) : Option ((n : Nat) × AlgCircuit ℤ n) :=
  (decodeNatBin w).bind fun pn =>
    (decodeNatBin pn.2).bind fun pg =>
      (decodeAlgGateListInt pn.1 pg.1 pg.2).bind fun pgl =>
        (decodeNatBin pgl.2).bind fun po =>
          if po.2.isEmpty then some ⟨pn.1, { gates := pgl.1, out := po.1 }⟩ else none

/-- `decodeAlgCircuitInt` is an exact left inverse of `encodeAlgCircuitInt`. -/
@[simp] theorem decodeAlgCircuitInt_encodeAlgCircuitInt {n : Nat} (C : AlgCircuit ℤ n) :
    decodeAlgCircuitInt (encodeAlgCircuitInt C) = some ⟨n, C⟩ := by
  unfold encodeAlgCircuitInt decodeAlgCircuitInt
  rw [List.append_assoc, List.append_assoc, decodeNatBin_encodeNatBin]
  simp only [Option.bind_some, decodeNatBin_encodeNatBin, decodeAlgGateListInt_flatMap]
  have hnil : encodeNatBin C.out = encodeNatBin C.out ++ [] := (List.append_nil _).symm
  rw [hnil, decodeNatBin_encodeNatBin]
  simp only [Option.bind_some, List.isEmpty_nil, ↓reduceIte]

/-- Computable enumeration of all `B^n` tuples `Fin n → ℤ` with coordinates in `{0, ..., B - 1}`. -/
def allBoxPoints : (n B : Nat) → List (Fin n → ℤ)
  | 0, _ => [fun i => i.elim0]
  | n + 1, B =>
      (List.range B).flatMap fun (c : Nat) =>
        (allBoxPoints n B).map fun tail => Fin.cons (c : ℤ) tail

/-- Every point of `gridPoints n (intGrid d)` appears in `allBoxPoints n (d + 1)`, and vice versa. -/
theorem mem_allBoxPoints_iff_mem_intGrid :
    ∀ (n d : Nat) (a : Fin n → ℤ),
      a ∈ allBoxPoints n (d + 1) ↔ a ∈ gridPoints n (intGrid d)
  | 0, d, a => by
      simp only [allBoxPoints, List.mem_singleton, mem_gridPoints]
      exact ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | n + 1, d, a => by
      constructor
      · intro h
        rw [allBoxPoints, List.mem_flatMap] at h
        obtain ⟨c, hc, htail⟩ := h
        rw [List.mem_range] at hc
        rw [List.mem_map] at htail
        obtain ⟨tail, htail_mem, rfl⟩ := htail
        rw [mem_gridPoints]
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, rfl⟩
        · exact (mem_gridPoints.mp ((mem_allBoxPoints_iff_mem_intGrid n d tail).mp htail_mem)) j
      · intro ha
        rw [mem_gridPoints] at ha
        obtain ⟨c, hc_mem, hca⟩ := Finset.mem_image.mp (ha 0)
        have hc : c < d + 1 := Finset.mem_range.mp hc_mem
        rw [allBoxPoints, List.mem_flatMap]
        refine ⟨c, List.mem_range.mpr hc, List.mem_map.mpr ⟨Fin.tail a, ?_, ?_⟩⟩
        · exact (mem_allBoxPoints_iff_mem_intGrid n d (Fin.tail a)).mpr
            (mem_gridPoints.mpr fun j => ha j.succ)
        · funext i
          refine Fin.cases hca (fun _ => rfl) i

/-- Computable Schwartz–Zippel zero-tester for integer algebraic circuits `C : AlgCircuit ℤ n`. -/
def decideAlgCircuitIntZero {n : Nat} (C : AlgCircuit ℤ n) : Bool :=
  (allBoxPoints n (C.formalDegree + 1)).all fun a => decide (C.eval a = 0)

/-- Exact correctness of `decideAlgCircuitIntZero`: returns `true` iff `C.IsZeroPoly`. -/
theorem decideAlgCircuitIntZero_eq_true_iff {n : Nat} (C : AlgCircuit ℤ n) :
    decideAlgCircuitIntZero C = true ↔ C.IsZeroPoly := by
  rw [algCircuit_isZeroPoly_iff_intGrid]
  unfold decideAlgCircuitIntZero
  simp only [List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h a ha => h a ((mem_allBoxPoints_iff_mem_intGrid n C.formalDegree a).mpr ha),
    fun h a ha => h a ((mem_allBoxPoints_iff_mem_intGrid n C.formalDegree a).mp ha)⟩

/-- **Canonical Binary `CircuitPIT` Language (`circuitPITLang`):**
Accepts a binary word `w` if and only if `w` decodes to a valid integer algebraic circuit `C`
computing the formal zero polynomial (`C.IsZeroPoly`). -/
def circuitPITLang (w : Word) : Bool :=
  match decodeAlgCircuitInt w with
  | none => false
  | some ⟨_, C⟩ => decideAlgCircuitIntZero C

/-- `circuitPITLang (encodeAlgCircuitInt C) = true` if and only if `C.IsZeroPoly`. -/
@[simp] theorem circuitPITLang_encode_iff {n : Nat} (C : AlgCircuit ℤ n) :
    circuitPITLang (encodeAlgCircuitInt C) = true ↔ C.IsZeroPoly := by
  simp only [circuitPITLang, decodeAlgCircuitInt_encodeAlgCircuitInt,
    decideAlgCircuitIntZero_eq_true_iff]

/-! ### Unit-Constant and Bit-Bounded-Constant `VP` over `ℤ` -/

/-- Predicate asserting that every constant gate in `C : AlgCircuit ℤ n` belongs to `{-1, 0, 1}`. -/
def HasUnitConstGates {n : Nat} (C : AlgCircuit ℤ n) : Prop :=
  ∀ c : ℤ, AlgGate.const c ∈ C.gates → c = -1 ∨ c = 0 ∨ c = 1

/-- Predicate asserting that every constant gate `c` in `C : AlgCircuit ℤ n` has `|c| < 2^B`. -/
def HasBitBoundedConsts (B : Nat) {n : Nat} (C : AlgCircuit ℤ n) : Prop :=
  ∀ c : ℤ, AlgGate.const c ∈ C.gates → c.natAbs < 2 ^ B

/-- Every unit-constant circuit has bit-bounded constants at `B = 1`. -/
theorem HasUnitConstGates.toBitBounded {n : Nat} {C : AlgCircuit ℤ n}
    (h : HasUnitConstGates C) : HasBitBoundedConsts 1 C := by
  intro c hc
  rcases h c hc with rfl | rfl | rfl <;> decide

/-- Standard Kabanets–Impagliazzo `VP` over `ℤ`: polynomial-size, polynomial-formal-degree
algebraic circuits with unit constants `{-1, 0, 1}`. -/
def InUnitConstVP (P : PolyFamily ℤ) : Prop :=
  IsPolyBounded P.numVars ∧
  ∃ (C : (n : Nat) → AlgCircuit ℤ (P.numVars n)) (cs ks cd kd : Nat),
    (∀ n : Nat, HasUnitConstGates (C n)) ∧
    (∀ n : Nat, (C n).size ≤ cs * (n + 2) ^ ks) ∧
    (∀ n : Nat, (C n).formalDegree ≤ cd * (n + 2) ^ kd) ∧
    (∀ n : Nat, (C n).ComputesAt P n)

/-- Unrestricted-degree polynomial-size unit-constant circuits over `ℤ` ($\mathsf{VP}_{\mathrm{nb}}$
with `{-1, 0, 1}` constants). -/
def InUnitConstAlgPolySize (P : PolyFamily ℤ) : Prop :=
  IsPolyBounded P.numVars ∧
  ∃ (C : (n : Nat) → AlgCircuit ℤ (P.numVars n)) (cs ks : Nat),
    (∀ n : Nat, HasUnitConstGates (C n)) ∧
    (∀ n : Nat, (C n).size ≤ cs * (n + 2) ^ ks) ∧
    (∀ n : Nat, (C n).ComputesAt P n)

/-- Polynomial-size, polynomial-formal-degree circuits over `ℤ` with polynomially bit-bounded
integer constants (`|c| < 2^(cb * (n + 2)^kb)`). -/
def InBitBoundedVP (P : PolyFamily ℤ) : Prop :=
  IsPolyBounded P.numVars ∧
  ∃ (C : (n : Nat) → AlgCircuit ℤ (P.numVars n)) (cs ks cd kd cb kb : Nat),
    (∀ n : Nat, HasBitBoundedConsts (cb * (n + 2) ^ kb) (C n)) ∧
    (∀ n : Nat, (C n).size ≤ cs * (n + 2) ^ ks) ∧
    (∀ n : Nat, (C n).formalDegree ≤ cd * (n + 2) ^ kd) ∧
    (∀ n : Nat, (C n).ComputesAt P n)

/-- Every `InUnitConstVP` family belongs to `IdealProofSystem.InVP ℤ`. -/
theorem inUnitConstVP_implies_inVP {P : PolyFamily ℤ} (h : InUnitConstVP P) : InVP ℤ P := by
  obtain ⟨hv, C, cs, ks, cd, kd, _, hs, hd, hc⟩ := h
  exact ⟨hv, C, cs, ks, cd, kd, hs, hd, hc⟩

/-- Every `InUnitConstVP` family belongs to `InUnitConstAlgPolySize`. -/
theorem inUnitConstVP_implies_inUnitConstAlgPolySize {P : PolyFamily ℤ}
    (h : InUnitConstVP P) : InUnitConstAlgPolySize P := by
  obtain ⟨hv, C, cs, ks, _, _, hu, hs, _, hc⟩ := h
  exact ⟨hv, C, cs, ks, hu, hs, hc⟩

private def emitNatConstFold {n : Nat} (b : AlgBuilder ℤ n) : Word → AlgBuilder ℤ n × Nat
  | [] => (b, 0)
  | bit :: bs =>
      let st := emitNatConstFold b bs
      let s1 := st.1.emitAdd st.2 st.2
      if bit then s1.1.emitAdd s1.2 1 else s1

/-- Synthesize a natural constant `k : Nat` on a seeded `AlgBuilder ℤ n` using only unit-constant
addition gates (`0`, `1`, doubling, `+ 1`), emitting at most `2 * (natToBits k).length` gates. -/
def emitNatConstUnit {n : Nat} (b : AlgBuilder ℤ n) (k : Nat) : AlgBuilder ℤ n × Nat :=
  emitNatConstFold b (natToBits k)

private theorem emitNatConstFold_spec {S : Type} [CommRing S] {n : Nat}
    (ι : ℤ →+* S) (x : Fin n → S) :
    ∀ (bs : Word) {b : AlgBuilder ℤ n}, b.Seeded →
      let res := emitNatConstFold b bs
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + 2 * bs.length ∧
      res.2 < res.1.gates.length ∧
      res.1.evalWire ι x res.2 = (bitsToNatLSB bs : S) ∧
      res.1.wireDeg res.2 = 0 ∧
      (∀ c : ℤ, AlgGate.const c ∈ res.1.gates → AlgGate.const c ∈ b.gates)
  | [], b, hs => by
      have hb := hs.base_wires ι x
      dsimp only [emitNatConstFold, List.length_nil, Nat.mul_zero, Nat.add_zero]
      refine ⟨AlgBuilder.IsPrefix.refl b, Nat.le_refl _, by omega, ?_, hb.2.2.2.2.1, fun _ hc => hc⟩
      simp [bitsToNatLSB, hb.2.1]
  | bit :: bs, b, hs => by
      have hih := emitNatConstFold_spec ι x bs hs
      have hs_st : (emitNatConstFold b bs).1.Seeded := hs.mono hih.1
      have h1 := (emitNatConstFold b bs).1.emitAdd_spec
        (emitNatConstFold b bs).2 (emitNatConstFold b bs).2 ι x
      have hs1 : ((emitNatConstFold b bs).1.emitAdd
          (emitNatConstFold b bs).2 (emitNatConstFold b bs).2).1.Seeded :=
        hs_st.mono h1.1
      have hconst1 : ∀ c : ℤ, AlgGate.const c ∈
          ((emitNatConstFold b bs).1.emitAdd
            (emitNatConstFold b bs).2 (emitNatConstFold b bs).2).1.gates →
          AlgGate.const c ∈ b.gates := by
        intro c hc
        dsimp only [AlgBuilder.emitAdd, AlgBuilder.push] at hc
        rcases List.mem_append.mp hc with hm | hm
        · exact hih.2.2.2.2.2 c hm
        · simp at hm
      cases bit with
      | false =>
          have hdef : emitNatConstFold b (false :: bs) =
              (emitNatConstFold b bs).1.emitAdd
                (emitNatConstFold b bs).2 (emitNatConstFold b bs).2 := rfl
          dsimp only
          rw [hdef]
          refine ⟨hih.1.trans h1.1,
            by have := hih.2.1; have := h1.2.1; simp only [List.length_cons]; omega,
            h1.2.2.1, ?_, ?_, hconst1⟩
          · rw [h1.2.2.2.1, hih.2.2.2.1]
            simp only [bitsToNatLSB, Bool.false_eq_true, ↓reduceIte]; push_cast; ring
          · rw [h1.2.2.2.2, hih.2.2.2.2.1]; rfl
      | true =>
          have hdef : emitNatConstFold b (true :: bs) =
              ((emitNatConstFold b bs).1.emitAdd
                (emitNatConstFold b bs).2 (emitNatConstFold b bs).2).1.emitAdd
                ((emitNatConstFold b bs).1.emitAdd
                  (emitNatConstFold b bs).2 (emitNatConstFold b bs).2).2 1 := rfl
          have h2 := ((emitNatConstFold b bs).1.emitAdd
            (emitNatConstFold b bs).2 (emitNatConstFold b bs).2).1.emitAdd_spec
            ((emitNatConstFold b bs).1.emitAdd
              (emitNatConstFold b bs).2 (emitNatConstFold b bs).2).2 1 ι x
          have hb1 := hs1.base_wires ι x
          dsimp only
          rw [hdef]
          refine ⟨hih.1.trans (h1.1.trans h2.1),
            by have := hih.2.1; have := h1.2.1; have := h2.2.1; simp only [List.length_cons]; omega,
            h2.2.2.1, ?_, ?_, ?_⟩
          · rw [h2.2.2.2.1, h1.2.2.2.1, hih.2.2.2.1, hb1.2.2.1]
            simp only [bitsToNatLSB, ↓reduceIte]; push_cast; ring
          · rw [h2.2.2.2.2, h1.2.2.2.2, hih.2.2.2.2.1, hb1.2.2.2.2.2.1]; rfl
          · intro c hc
            dsimp only [AlgBuilder.emitAdd, AlgBuilder.push] at hc
            rcases List.mem_append.mp hc with hm | hm
            · exact hconst1 c hm
            · simp at hm

/-- Synthesize an arbitrary signed integer constant `c : ℤ` on a seeded `AlgBuilder ℤ n` using
only unit constants `{-1, 0, 1}`, emitting at most `2 * (natToBits c.natAbs).length + 1` gates. -/
def emitIntConstUnit {n : Nat} (b : AlgBuilder ℤ n) (c : ℤ) : AlgBuilder ℤ n × Nat :=
  let s := emitNatConstUnit b c.natAbs
  if c < 0 then s.1.emitNeg s.2 else s

private theorem emitIntConstUnit_spec {S : Type} [CommRing S] {n : Nat}
    (ι : ℤ →+* S) (x : Fin n → S) {b : AlgBuilder ℤ n} (hs : b.Seeded) (c : ℤ) :
    let res := emitIntConstUnit b c
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 2 * (natToBits c.natAbs).length + 1 ∧
    res.2 < res.1.gates.length ∧
    res.1.evalWire ι x res.2 = ι c ∧
    res.1.wireDeg res.2 = 0 ∧
    (∀ d : ℤ, AlgGate.const d ∈ res.1.gates → AlgGate.const d ∈ b.gates) := by
  have hnat := emitNatConstFold_spec ι x (natToBits c.natAbs) hs
  rw [bitsToNatLSB_natToBits] at hnat
  dsimp only [emitIntConstUnit, emitNatConstUnit]
  by_cases hc : c < 0
  · simp only [hc, ↓reduceIte]
    have hneg := AlgBuilder.emitNeg_spec (hs.mono hnat.1)
      (emitNatConstFold b (natToBits c.natAbs)).2 ι x
    refine ⟨hnat.1.trans hneg.1, by have := hnat.2.1; have := hneg.2.1; omega,
      hneg.2.2.1, ?_, ?_, ?_⟩
    · rw [hneg.2.2.2.1, hnat.2.2.2.1]
      have hceq : c = -(c.natAbs : ℤ) := by omega
      conv_rhs => rw [hceq]
      rw [map_neg, map_natCast]
    · rw [hneg.2.2.2.2, hnat.2.2.2.2.1]
    · intro d hd
      dsimp only [AlgBuilder.emitNeg, AlgBuilder.push] at hd
      rcases List.mem_append.mp hd with hm | hm
      · exact hnat.2.2.2.2.2 d hm
      · simp at hm
  · simp only [hc, ↓reduceIte]
    refine ⟨hnat.1, by have := hnat.2.1; omega, hnat.2.2.1, ?_, hnat.2.2.2.2.1, hnat.2.2.2.2.2⟩
    rw [hnat.2.2.2.1]
    have hceq : c = (c.natAbs : ℤ) := by omega
    conv_rhs => rw [hceq]
    rw [map_natCast]

private def compileToUnitStep {n : Nat} :
    List (AlgGate ℤ n) → AlgBuilder ℤ n → List Nat → AlgBuilder ℤ n × List Nat
  | [], b, wires => (b, wires)
  | g :: gs, b, wires =>
      let res := match g with
        | .const c => emitIntConstUnit b c
        | .var v => b.emitVar v
        | .add i j => b.emitAdd (wires.getD i 0) (wires.getD j 0)
        | .mul i j => b.emitMul (wires.getD i 0) (wires.getD j 0)
      compileToUnitStep gs res.1 (wires ++ [res.2])

/-- Compile any integer algebraic circuit `C : AlgCircuit ℤ n` into an equivalent unit-constant
circuit `compileToUnitConst C` with identical semantics and `formalDegree`, blowing up gate count
by at most `2 * B + 1` per gate when `HasBitBoundedConsts B C`. -/
def compileToUnitConst {n : Nat} (C : AlgCircuit ℤ n) : AlgCircuit ℤ n :=
  let res := compileToUnitStep C.gates (AlgBuilder.init ℤ n) []
  res.1.toCircuit (res.2.getD C.out 0)

private theorem compileToUnitStep_spec {S : Type} [CommRing S] {n : Nat} (B : Nat)
    (ι : ℤ →+* S) (x : Fin n → S) :
    ∀ (gs : List (AlgGate ℤ n)) (b : AlgBuilder ℤ n) (wires : List Nat)
      (vals : List S) (degs : List Nat),
      b.Seeded →
      HasUnitConstGates (b.toCircuit 0) →
      (∀ c : ℤ, AlgGate.const c ∈ gs → c.natAbs < 2 ^ B) →
      wires.length = vals.length →
      vals.length = degs.length →
      (∀ k, wires.getD k 0 < b.gates.length) →
      (∀ k, b.evalWire ι x (wires.getD k 0) = vals.getD k 0) →
      (∀ k, b.wireDeg (wires.getD k 0) = degs.getD k 0) →
      let res := compileToUnitStep gs b wires
      HasUnitConstGates (res.1.toCircuit 0) ∧
      res.1.gates.length ≤ b.gates.length + gs.length * (2 * B + 1) ∧
      (∀ k, res.1.evalWire ι x (res.2.getD k 0) =
        (evalAlgGates ι x vals gs).getD k 0) ∧
      (∀ k, res.1.wireDeg (res.2.getD k 0) =
        (evalGateDegs degs gs).getD k 0)
  | [], b, wires, vals, degs, _, hunit, _, _, _, _, hev, hdeg =>
      ⟨hunit, by simp [compileToUnitStep], hev, hdeg⟩
  | g :: gs, b, wires, vals, degs, hs, hunit, hB, hlen1, hlen2, hlt, hev, hdeg => by
      let step := match g with
        | .const c => emitIntConstUnit b c
        | .var v => b.emitVar v
        | .add i j => b.emitAdd (wires.getD i 0) (wires.getD j 0)
        | .mul i j => b.emitMul (wires.getD i 0) (wires.getD j 0)
      have hstep :
          b.IsPrefix step.1 ∧
          step.1.gates.length ≤ b.gates.length + (2 * B + 1) ∧
          step.2 < step.1.gates.length ∧
          step.1.evalWire ι x step.2 = evalAlgGate ι x vals g ∧
          step.1.wireDeg step.2 = evalGateDeg degs g ∧
          HasUnitConstGates (step.1.toCircuit 0) := by
        cases g with
        | const c =>
            dsimp only [step]
            have hc := emitIntConstUnit_spec ι x hs c
            have hbl := natToBits_length_le_of_lt_pow (hB c List.mem_cons_self)
            refine ⟨hc.1, by have := hc.2.1; omega, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
              fun d hd => hunit d (hc.2.2.2.2.2 d hd)⟩
        | var v =>
            dsimp only [step]
            have hv := b.emitVar_spec v ι x
            refine ⟨hv.1, by have := hv.2.1; omega, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2,
              fun d hd => ?_⟩
            dsimp only [AlgBuilder.toCircuit, AlgBuilder.emitVar, AlgBuilder.push] at hd
            rcases List.mem_append.mp hd with hm | hm
            · exact hunit d hm
            · simp at hm
        | add i j =>
            dsimp only [step]
            have ha := b.emitAdd_spec (wires.getD i 0) (wires.getD j 0) ι x
            refine ⟨ha.1, by have := ha.2.1; omega, ha.2.2.1, ?_, ?_, fun d hd => ?_⟩
            · rw [ha.2.2.2.1, hev i, hev j]; rfl
            · rw [ha.2.2.2.2, hdeg i, hdeg j]; rfl
            · dsimp only [AlgBuilder.toCircuit, AlgBuilder.emitAdd, AlgBuilder.push] at hd
              rcases List.mem_append.mp hd with hm | hm
              · exact hunit d hm
              · simp at hm
        | mul i j =>
            dsimp only [step]
            have hm := b.emitMul_spec (wires.getD i 0) (wires.getD j 0) ι x
            refine ⟨hm.1, by have := hm.2.1; omega, hm.2.2.1, ?_, ?_, fun d hd => ?_⟩
            · rw [hm.2.2.2.1, hev i, hev j]; rfl
            · rw [hm.2.2.2.2, hdeg i, hdeg j]; rfl
            · dsimp only [AlgBuilder.toCircuit, AlgBuilder.emitMul, AlgBuilder.push] at hd
              rcases List.mem_append.mp hd with hm' | hm'
              · exact hunit d hm'
              · simp at hm'
      have hb_base := (hs.mono hstep.1).base_wires ι x
      have hgetD_ext : ∀ {α : Type} (xs : List α) (y d : α) (k : Nat),
          (xs ++ [y]).getD k d = if k < xs.length then xs.getD k d else if k = xs.length then y else d := by
        intro α xs y d k
        by_cases hk1 : k < xs.length
        · simp only [hk1, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left hk1]
        · by_cases hk2 : k = xs.length
          · subst hk2
            simp only [lt_irrefl, ↓reduceIte, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
              Option.getD_some]
          · have hge : (xs ++ [y]).length ≤ k := by simp; omega
            simp only [hk1, hk2, ↓reduceIte, List.getD_eq_getElem?_getD,
              List.getElem?_eq_none hge, Option.getD_none]
      have hih := compileToUnitStep_spec B ι x gs step.1 (wires ++ [step.2])
        (vals ++ [evalAlgGate ι x vals g]) (degs ++ [evalGateDeg degs g])
        (hs.mono hstep.1) hstep.2.2.2.2.2
        (fun c hc => hB c (List.mem_cons_of_mem _ hc))
        (by simp [hlen1]) (by simp [hlen2])
        (fun k => by
          rw [hgetD_ext]
          split_ifs with h1 h2
          · exact Nat.lt_of_lt_of_le (hlt k) hstep.1.length_le
          · exact hstep.2.2.1
          · have := hb_base.1; omega)
        (fun k => by
          rw [hgetD_ext, hgetD_ext, hlen1]
          split_ifs with h1 h2
          · rw [hstep.1.evalWire_eq (hlt k), hev k]
          · exact hstep.2.2.2.1
          · exact hb_base.2.1)
        (fun k => by
          rw [hgetD_ext, hgetD_ext, hlen1, hlen2]
          split_ifs with h1 h2
          · rw [hstep.1.wireDeg_eq (hlt k), hdeg k]
          · exact hstep.2.2.2.2.1
          · exact hb_base.2.2.2.2.1)
      refine ⟨hih.1, ?_, hih.2.2.1, hih.2.2.2⟩
      have h1 := hih.2.1
      have h2 := hstep.2.1
      have hdef : compileToUnitStep (g :: gs) b wires =
          compileToUnitStep gs step.1 (wires ++ [step.2]) := rfl
      rw [hdef, List.length_cons, Nat.succ_mul]
      omega

/-- Exact semantic, degree, unit-constant, and size specification of `compileToUnitConst`. -/
theorem compileToUnitConst_spec {n B : Nat} (C : AlgCircuit ℤ n)
    (hB : HasBitBoundedConsts B C) :
    HasUnitConstGates (compileToUnitConst C) ∧
    (compileToUnitConst C).size ≤ C.numGates * (2 * B + 1) + 4 ∧
    (compileToUnitConst C).formalDegree = C.formalDegree ∧
    (compileToUnitConst C).PolyEq C := by
  have hinit := AlgBuilder.init_seeded ℤ n
  have hunit0 : HasUnitConstGates ((AlgBuilder.init ℤ n).toCircuit 0) := by
    intro c hc
    simp only [AlgBuilder.toCircuit, AlgBuilder.init, List.mem_cons, List.not_mem_nil, or_false,
      AlgGate.const.injEq] at hc
    rcases hc with rfl | rfl | rfl <;> omega
  have hspec0 := fun {S : Type} [CommRing S] (ι : ℤ →+* S) (x : Fin n → S) =>
    compileToUnitStep_spec B ι x C.gates (AlgBuilder.init ℤ n) [] [] []
      hinit.1 hunit0 hB rfl rfl
      (fun _ => by rw [hinit.2]; simp)
      (fun _ => by simp [(hinit.1.base_wires ι x).2.1])
      (fun _ => by simp [(hinit.1.base_wires ι x).2.2.2.2.1])
  have hZ := hspec0 (RingHom.id ℤ) (fun _ => 0)
  refine ⟨hZ.1, ?_, hZ.2.2.2 C.out, fun ι x => (hspec0 ι x).2.2.1 C.out⟩
  unfold compileToUnitConst AlgCircuit.size AlgCircuit.numGates AlgBuilder.toCircuit
  dsimp only
  have hlen := hZ.2.1
  rw [hinit.2] at hlen
  omega

/-- **Exact Equivalence of Bit-Bounded `VP` and Unit-Constant `VP` over `ℤ`:**
`InBitBoundedVP P ↔ InUnitConstVP P` for every integer polynomial family `P`. -/
theorem inBitBoundedVP_iff_inUnitConstVP (P : PolyFamily ℤ) :
    InBitBoundedVP P ↔ InUnitConstVP P := by
  constructor
  · rintro ⟨hv, C, cs, ks, cd, kd, cb, kb, hB, hs, hd, hcomp⟩
    refine ⟨hv, fun n => compileToUnitConst (C n), cs * (2 * cb + 1) + 4, ks + kb, cd, kd,
      fun n => (compileToUnitConst_spec (C n) (hB n)).1,
      fun n => ?_,
      fun n => by rw [(compileToUnitConst_spec (C n) (hB n)).2.2.1]; exact hd n,
      fun n S _ ι x => ((compileToUnitConst_spec (C n) (hB n)).2.2.2 ι x).trans (hcomp n ι x)⟩
    have hsp := (compileToUnitConst_spec (C n) (hB n)).2.1
    have hsn : (C n).numGates ≤ cs * (n + 2) ^ ks := by
      have := hs n; unfold AlgCircuit.size AlgCircuit.numGates at *; omega
    have hpow1 : 1 ≤ (n + 2) ^ kb := Nat.one_le_pow _ _ (by omega)
    have hpow2 : 1 ≤ (n + 2) ^ (ks + kb) := Nat.one_le_pow _ _ (by omega)
    have h2B : 2 * (cb * (n + 2) ^ kb) + 1 ≤ (2 * cb + 1) * (n + 2) ^ kb := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
    calc (compileToUnitConst (C n)).size
        ≤ (C n).numGates * (2 * (cb * (n + 2) ^ kb) + 1) + 4 := hsp
      _ ≤ (cs * (n + 2) ^ ks) * ((2 * cb + 1) * (n + 2) ^ kb) + 4 :=
          Nat.add_le_add_right (Nat.mul_le_mul hsn h2B) 4
      _ = cs * (2 * cb + 1) * (n + 2) ^ (ks + kb) + 4 := by
          rw [Nat.pow_add]; ring
      _ ≤ (cs * (2 * cb + 1) + 4) * (n + 2) ^ (ks + kb) := by
          rw [Nat.add_mul]; omega
  · rintro ⟨hv, C, cs, ks, cd, kd, hu, hs, hd, hcomp⟩
    refine ⟨hv, C, cs, ks, cd, kd, 1, 0, fun n => ?_, hs, hd, hcomp⟩
    simpa only [Nat.pow_zero, Nat.mul_one] using (hu n).toBitBounded

/-- Finite set of all well-formed unit-constant `AlgGate ℤ n` with wire references `< s`. -/
def unitGatesUpTo (n s : Nat) : Finset (AlgGate ℤ n) :=
  ({AlgGate.const (-1), AlgGate.const 0, AlgGate.const 1} : Finset (AlgGate ℤ n)) ∪
  (Finset.univ.image AlgGate.var) ∪
  ((Finset.range s ×ˢ Finset.range s).image fun p => AlgGate.add p.1 p.2) ∪
  ((Finset.range s ×ˢ Finset.range s).image fun p => AlgGate.mul p.1 p.2)

/-- Cardinality upper bound for `unitGatesUpTo n s`: at most `3 + n + 2 * s^2`. -/
theorem card_unitGatesUpTo_le (n s : Nat) :
    (unitGatesUpTo n s).card ≤ 3 + n + 2 * s ^ 2 := by
  unfold unitGatesUpTo
  have h1 : ({AlgGate.const (-1), AlgGate.const 0, AlgGate.const 1} : Finset (AlgGate ℤ n)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
  have h2 : (Finset.univ.image (AlgGate.var : Fin n → AlgGate ℤ n)).card ≤ n := by
    calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  have h3 : ((Finset.range s ×ˢ Finset.range s).image fun p => (AlgGate.add p.1 p.2 : AlgGate ℤ n)).card ≤ s ^ 2 := by
    calc _ ≤ (Finset.range s ×ˢ Finset.range s).card := Finset.card_image_le
      _ = s * s := by simp [Finset.card_product]
      _ = s ^ 2 := (Nat.pow_two s).symm
  have h4 : ((Finset.range s ×ˢ Finset.range s).image fun p => (AlgGate.mul p.1 p.2 : AlgGate ℤ n)).card ≤ s ^ 2 := by
    calc _ ≤ (Finset.range s ×ˢ Finset.range s).card := Finset.card_image_le
      _ = s * s := by simp [Finset.card_product]
      _ = s ^ 2 := (Nat.pow_two s).symm
  have hu1 := Finset.card_union_le
    ({AlgGate.const (-1), AlgGate.const 0, AlgGate.const 1} : Finset (AlgGate ℤ n))
    (Finset.univ.image AlgGate.var)
  have hu2 := Finset.card_union_le
    (({AlgGate.const (-1), AlgGate.const 0, AlgGate.const 1} : Finset (AlgGate ℤ n)) ∪
      Finset.univ.image AlgGate.var)
    ((Finset.range s ×ˢ Finset.range s).image fun p => AlgGate.add p.1 p.2)
  have hu3 := Finset.card_union_le
    ((({AlgGate.const (-1), AlgGate.const 0, AlgGate.const 1} : Finset (AlgGate ℤ n)) ∪
      Finset.univ.image AlgGate.var) ∪
      (Finset.range s ×ˢ Finset.range s).image fun p => AlgGate.add p.1 p.2)
    ((Finset.range s ×ˢ Finset.range s).image fun p => AlgGate.mul p.1 p.2)
  omega

/-- Finite family of all well-formed unit-constant `AlgCircuit ℤ n` with at most `s` gates
(and `formalDegree ≤ d`). -/
def boundedUnitCircuits (n s d : Nat) : Finset (AlgCircuit ℤ n) :=
  ((Finset.range (s + 1)).biUnion fun g =>
    ((Fintype.piFinset fun _ : Fin g => unitGatesUpTo n s) ×ˢ Finset.range (s + 1)).image
      fun p => { gates := List.ofFn p.1, out := p.2 }).filter fun C => C.formalDegree ≤ d

private theorem algGatesValid_lt {R : Type} {n : Nat} :
    ∀ (idx : Nat) (gs : List (AlgGate R n)),
      algGatesValid idx gs = true →
      ∀ g ∈ gs, ∀ i j, (g = .add i j ∨ g = .mul i j) → i < idx + gs.length ∧ j < idx + gs.length
  | _, [], _, _, hm => nomatch hm
  | idx, g :: gs, hv, g', hm => by
      simp only [algGatesValid, Bool.and_eq_true] at hv
      rcases List.mem_cons.mp hm with rfl | htl
      · intro i j hij
        rcases hij with rfl | rfl <;>
          (simp only [AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv;
           simp only [List.length_cons]; omega)
      · intro i j hij
        have := algGatesValid_lt (idx + 1) gs hv.2 g' htl i j hij
        simp only [List.length_cons]; omega

/-- Every well-formed unit-constant `C : AlgCircuit ℤ n` with `C.numGates ≤ s` and
`C.formalDegree ≤ d` belongs to `boundedUnitCircuits n s d`. -/
theorem mem_boundedUnitCircuits {n s d : Nat} {C : AlgCircuit ℤ n}
    (hwf : C.WellFormed = true) (hu : HasUnitConstGates C)
    (hsz : C.numGates ≤ s) (hdeg : C.formalDegree ≤ d) :
    C ∈ boundedUnitCircuits n s d := by
  simp only [AlgCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
  rw [boundedUnitCircuits, Finset.mem_filter]
  refine ⟨Finset.mem_biUnion.mpr ⟨C.gates.length, Finset.mem_range.mpr (by
    unfold AlgCircuit.numGates at hsz; omega), Finset.mem_image.mpr ?_⟩, hdeg⟩
  refine ⟨(fun k : Fin C.gates.length => C.gates[k.val]'k.isLt, C.out),
    Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun k => ?_,
      Finset.mem_range.mpr (by unfold AlgCircuit.numGates at hsz; omega)⟩, ?_⟩
  · have hmem : C.gates[k.val]'k.isLt ∈ C.gates := List.getElem_mem k.isLt
    dsimp only
    unfold unitGatesUpTo
    cases hg : C.gates[k.val]'k.isLt with
    | const c =>
        rw [hg] at hmem
        rcases hu c hmem with rfl | rfl | rfl <;> simp
    | var v =>
        simp
    | add i j =>
        rw [hg] at hmem
        have hlt := algGatesValid_lt 0 C.gates hwf.1 (.add i j) hmem i j (Or.inl rfl)
        unfold AlgCircuit.numGates at hsz
        refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (by omega)⟩, rfl⟩))
    | mul i j =>
        rw [hg] at hmem
        have hlt := algGatesValid_lt 0 C.gates hwf.1 (.mul i j) hmem i j (Or.inr rfl)
        unfold AlgCircuit.numGates at hsz
        refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (by omega)⟩, rfl⟩)
  · cases C with
    | mk gates out =>
        simp only [AlgCircuit.mk.injEq, and_true]
        exact List.ofFn_getElem

private theorem card_boundedUnitCircuits_le (n s d : Nat) :
    (boundedUnitCircuits n s d).card ≤ (s + 1) * ((3 + n + 2 * s ^ 2) ^ s * (s + 1)) := by
  let B := 3 + n + 2 * s ^ 2
  have hB1 : 1 ≤ B := by dsimp [B]; omega
  unfold boundedUnitCircuits
  let U : Finset (AlgCircuit ℤ n) :=
    (Finset.range (s + 1)).biUnion fun g =>
      ((Fintype.piFinset fun _ : Fin g => unitGatesUpTo n s) ×ˢ Finset.range (s + 1)).image
        fun p => { gates := List.ofFn p.1, out := p.2 }
  have h1 : (U.filter fun C => C.formalDegree ≤ d).card ≤ U.card := Finset.card_filter_le _ _
  have h2 : U.card ≤ ∑ g ∈ Finset.range (s + 1),
      (((Fintype.piFinset fun _ : Fin g => unitGatesUpTo n s) ×ˢ Finset.range (s + 1)).image
        fun p => ({ gates := List.ofFn p.1, out := p.2 } : AlgCircuit ℤ n)).card :=
    Finset.card_biUnion_le
  have h3 : ∑ g ∈ Finset.range (s + 1),
      (((Fintype.piFinset fun _ : Fin g => unitGatesUpTo n s) ×ˢ Finset.range (s + 1)).image
        fun p => ({ gates := List.ofFn p.1, out := p.2 } : AlgCircuit ℤ n)).card ≤
      ∑ _g ∈ Finset.range (s + 1), B ^ s * (s + 1) := by
    refine Finset.sum_le_sum fun g hg => ?_
    have hgs : g ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hg)
    have himg : (((Fintype.piFinset fun _ : Fin g => unitGatesUpTo n s) ×ˢ Finset.range (s + 1)).image
        fun p => ({ gates := List.ofFn p.1, out := p.2 } : AlgCircuit ℤ n)).card ≤
        ((Fintype.piFinset fun _ : Fin g => unitGatesUpTo n s) ×ˢ Finset.range (s + 1)).card :=
      Finset.card_image_le
    have hprod : ((Fintype.piFinset fun _ : Fin g => unitGatesUpTo n s) ×ˢ Finset.range (s + 1)).card =
        (unitGatesUpTo n s).card ^ g * (s + 1) := by
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Finset.card_range]
    have hpow1 : (unitGatesUpTo n s).card ^ g ≤ B ^ g :=
      Nat.pow_le_pow_left (card_unitGatesUpTo_le n s) g
    have hpow2 : B ^ g ≤ B ^ s := Nat.pow_le_pow_right hB1 hgs
    exact Nat.le_trans himg (hprod ▸ Nat.mul_le_mul_right _ (Nat.le_trans hpow1 hpow2))
  have h4 : ∑ _g ∈ Finset.range (s + 1), B ^ s * (s + 1) = (s + 1) * (B ^ s * (s + 1)) := by
    simp [Finset.sum_const, smul_eq_mul]
  exact Nat.le_trans h1 (Nat.le_trans h2 (h4 ▸ h3))

/-- **Non-Uniform Polynomial-Size Hitting Set for `AlgCircuit ℤ n` (`unitConstCircuits_has_poly_hsg`):**
For all `n, s, d : Nat`, letting `K := (s + 1) * (3 + n + 2 * s^2) + 2 * (s + 1)` (polynomial in
`n` and `s`), there exists a hitting set `H ⊆ (intGrid (2 * d))^n` of cardinality `≤ K` hitting
every nonzero well-formed unit-constant circuit of `≤ s` gates and `formalDegree ≤ d`. -/
theorem unitConstCircuits_has_poly_hsg (n s d : Nat) :
    let K := (s + 1) * (3 + n + 2 * s ^ 2) + 2 * (s + 1)
    ∃ H : Finset (Fin n → ℤ), H ⊆ gridPoints n (intGrid (2 * d)) ∧ H.card ≤ K ∧
      IsHittingSetFor ℤ H (fun C =>
        C.WellFormed = true ∧ HasUnitConstGates C ∧ C.numGates ≤ s ∧ C.formalDegree ≤ d) := by
  intro K
  have hcard : (boundedUnitCircuits n s d).card < 2 ^ K := by
    let B := 3 + n + 2 * s ^ 2
    have hB2 : B ≤ 2 ^ B := Nat.le_of_lt Nat.lt_two_pow_self
    have hsp1 : s + 1 ≤ 2 ^ (s + 1) := Nat.le_of_lt Nat.lt_two_pow_self
    have hBs : B ^ s ≤ 2 ^ (s * B) := by
      calc B ^ s ≤ (2 ^ B) ^ s := Nat.pow_le_pow_left hB2 s
        _ = 2 ^ (s * B) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have h1 : (s + 1) * (B ^ s * (s + 1)) ≤ 2 ^ ((s + 1) + (s * B + (s + 1))) := by
      have hmul := Nat.mul_le_mul hsp1 (Nat.mul_le_mul hBs hsp1)
      rwa [← Nat.pow_add, ← Nat.pow_add] at hmul
    have hlt_exp : (s + 1) + (s * B + (s + 1)) < K := by
      have hK_eq : K = s * B + B + 2 * (s + 1) := by dsimp [K, B]; ring
      have hB_pos : 0 < B := by dsimp [B]; omega
      omega
    exact Nat.lt_of_le_of_lt (Nat.le_trans (card_boundedUnitCircuits_le n s d) h1)
      (Nat.pow_lt_pow_right (by decide) hlt_exp)
  obtain ⟨H, hH_sub, hH_card, hH_hit⟩ :=
    pit_has_poly_hitting_set_nonuniform (boundedUnitCircuits n s d)
      (fun C hC => (Finset.mem_filter.mp hC).2) hcard (intGrid (2 * d))
      (by rw [card_intGrid]; omega) (by rw [card_intGrid]; omega)
  refine ⟨H, hH_sub, hH_card, fun C hC hnz =>
    hH_hit C (mem_boundedUnitCircuits hC.1 hC.2.1 hC.2.2.1 hC.2.2.2) hnz⟩

end PITInterfacesAndCodec

end PNP.SchwartzZippelPIT
