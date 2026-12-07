/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HomogeneousFormulaDecompCore
import PNP.NisanWigdersonESymDepth3LB
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Hrubeš–Yehudayoff Homogeneous Formula & Shpilka–Wigderson Depth-3 Lower Bounds for `ESym`

This module develops both the constructive homogeneous upper bounds and the unconditional,
characteristic-free quadratic lower bounds for computing the elementary symmetric polynomials
`MvPolynomial.esymm (Fin n) F d` (`ESym_{n, d}`), uniting Pavel Hrubeš and Amir Yehudayoff
(*Comput. Complex.* 20(3):559–578, 2011, `doi:10.1007/s00037-011-0007-3`) with Amir Shpilka and
Avi Wigderson (*Comput. Complex.* 10(1):1–27, 2001):

1. **Constructive Homogeneous Upper Bounds for `ESym_{n, d}` (Section 1):**
   - **Divide-and-Conquer Multilinear Homogeneous Formula (`esym_homog_formula_divConq_ub`):**
     Over every `[CommSemiring F]` and all `1 ≤ d ≤ n`, constructs `esymDivConqFormula F n d`
     computing `MvPolynomial.esymm (Fin n) F d` with leaf-size at most
     `n * Nat.choose (ceilLog2Nat n + d - 1) (ceilLog2Nat n)` (`O(n · (log n)^{d-1})` for fixed
     `d`, and `2^{O(log² d)}` quasipolynomial at `n = 2 * d`).
   - **Constant-Degree Linear `O(n)` Homogeneous Formula (`esym_deg2_linear_homog_formula_ub`):**
     Uses Newton's degree-2 identity to construct an exact homogeneous formula of leaf-size `4 * n`
     for `ESym_{n, 2}` (`(2 : F) ≠ 0`).
   - **Pascal DP Homogeneous Arithmetic Circuit (`HomogArithDAG`, `esym_pascal_homog_dag_ub`):**
     Formalizes syntactically homogeneous arithmetic DAG circuits `HomogArithDAG F n d` and
     constructs the Pascal recurrence DAG computing `ESym_{n, d}` in at most `3 * n * d + 2`
     gates (`O(n · d)`).
2. **Characteristic-Free Singular-Locus Cardinality Bound for `ESym_{n, d}` (Section 2):**
   - Proves the exact telescoping identity
     `∑_{k=0}^{m} (-1)^k · ESym_{n, m - k}(p) · p_i^k = ESym(univ.erase i, m)(p)` over every
     commutative ring `K`.
   - Deduces `esym_singular_locus_card_le`: over every `[Field K]` (of **any** characteristic!),
     every singular point `p : Fin n → K` satisfying `∇ ESym_{n, d}(p) = 0` (`1 ≤ d`) takes at
     most `d - 1` distinct coordinate values (`(Finset.univ.image p).card ≤ d - 1`).
3. **Generic Subspace Avoidance & Homogeneous Common Zero Theorem (Section 3):**
   - Proves that a finite collection of proper submodules cannot cover a vector space over an
     infinite field (`exists_notMem_finset_submodules`), constructing an `(n - d + 1)`-dimensional
     subspace avoiding all `(d - 1)`-color coordinate partitions (`exists_avoiding_subspace`).
   - Proves `exists_nonzero_common_zero_of_lt` over any algebraically closed field `[IsAlgClosed K]`
     via Krull's height theorem (`Ideal.height_le_card_of_mem_minimalPrimes_span_finset`), an
     explicit `M`-step chain of coordinate prime ideals below the origin maximal ideal, and
     Hilbert's Nullstellensatz (`MvPolynomial.IsPrime.vanishingIdeal_zeroLocus`).
4. **Unifying Bilinear-Decomposition & Hrubeš–Yehudayoff `Ω(d · (n - d))` Lower Bound (Section 4):**
   - Proves `bilinear_decomp_esym_lb`: over **every** `[Field F]` and `2 ≤ d ≤ n`, any
     homogeneous bilinear decomposition `ESym_{n, d} = ∑_{j=1}^r g_j · h_j` with
     `1 ≤ deg(g_j) < d` satisfies **`n - d + 1 ≤ 2 * r`**.
   - Combines `hy_homog_formula_half_decomp` with `bilinear_decomp_esym_lb` to prove
     `hy_esym_homog_formula_lb`: every syntactic homogeneous formula `Φ : HomogFormula F n d`
     computing `ESym_{n, d}` over **any** field `F` satisfies
     **`(n - d + 1) * (d / 2) ≤ 2 * Φ.leafSize`**, yielding **`Ω(d²)` = `Ω(n²)`** at `n = 2 * d`
     (`hy_esym_half_deg_quadratic_lb`).
5. **Shpilka–Wigderson (2001) `Ω(d · (n - d))` Non-Homogeneous `ΣΠΣ` Lower Bound (Section 5):**
   - Proves by affine-hyperplane gate killing, top-degree univariate extraction, and coordinate-basis
     ideal factorization into `bilinear_decomp_esym_lb` that over **every** `[Field F]` and
     `2 ≤ d ≤ n`, every unrestricted (possibly non-homogeneous) depth-3 circuit
     `C : SigmaPiSigma F n` computing `ESym_{n, d}` satisfies
     **`(n - d + 1) * d ≤ 2 * sigmaPiSigmaTotalFactors C ≤ 2 * sigmaPiSigmaGateCount C`**
     (`sw_esym_depth3_lb`), matching Ben-Or's `O(n²)` upper bound tightly at `n = 2 * d`.
-/

namespace PNP.HYElementarySymmetricFormulaLB

open scoped BigOperators
open PNP.IdealProofSystem
open PNP.AlgebraicNaturalProofsCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.NisanWigdersonESymDepth3LB
open PNP.HomogeneousFormulaDecompCore

/-! ## Section 1: Constructive Homogeneous Upper Bounds for `ESym_{n, d}` -/

/-- Minimal exponent `k` with `n ≤ 2 ^ k` (ceiling base-2 logarithm). -/
def ceilLog2Nat (n : Nat) : Nat :=
  if n ≤ 1 then 0 else 1 + ceilLog2Nat ((n + 1) / 2)
termination_by n
decreasing_by
  omega

/-- Every `n : Nat` satisfies `n ≤ 2 ^ ceilLog2Nat n`. -/
theorem le_two_pow_ceilLog2Nat (n : Nat) : n ≤ 2 ^ ceilLog2Nat n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      unfold ceilLog2Nat
      split_ifs with h
      · simp; omega
      · have hlt : (n + 1) / 2 < n := by omega
        have hrec := ih ((n + 1) / 2) hlt
        rw [Nat.add_comm 1, Nat.pow_succ]
        omega

/-- Upper bound `2 ^ ceilLog2Nat n < 2 * n` for every `n ≥ 1`. -/
theorem two_pow_ceilLog2Nat_lt {n : Nat} (hn : 1 ≤ n) : 2 ^ ceilLog2Nat n < 2 * n := by
  have h2 : ∀ m : Nat, 2 ≤ m → 2 ^ ceilLog2Nat m ≤ 2 * (m - 1) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm
        by_cases hm2 : m = 2
        · subst hm2
          have hc2 : ceilLog2Nat 2 = 1 := by
            unfold ceilLog2Nat; simp; unfold ceilLog2Nat; simp
          rw [hc2]; omega
        · unfold ceilLog2Nat
          have hnot : ¬ m ≤ 1 := by omega
          simp only [hnot, ↓reduceIte]
          have hlt : (m + 1) / 2 < m := by omega
          have hge2 : 2 ≤ (m + 1) / 2 := by omega
          have hrec := ih ((m + 1) / 2) hlt hge2
          rw [Nat.add_comm 1, Nat.pow_succ]
          omega
  by_cases hn1 : n = 1
  · subst hn1
    have hc1 : ceilLog2Nat 1 = 0 := by unfold ceilLog2Nat; simp
    rw [hc1]; omega
  · have := h2 n (by omega)
    omega

/-- Hockey-stick binomial identity: `∑ r ∈ range (m + 1), C(k + r, r) = C(k + m + 1, m)`. -/
theorem sum_choose_hockey_stick (k : Nat) :
    ∀ m : Nat, (∑ r ∈ Finset.range (m + 1), Nat.choose (k + r) r) = Nat.choose (k + m + 1) m
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, sum_choose_hockey_stick k m]
      have h1 : k + (m + 1) + 1 = (k + m + 1) + 1 := by omega
      have h2 : k + (m + 1) = k + m + 1 := by omega
      rw [h1, h2]
      exact (Nat.choose_succ_succ (k + m + 1) m).symm

/-- Disjoint-union convolution identity for subset elementary symmetric polynomials:
`esymmOn (A ∪ B) d = ∑ i ∈ range (d + 1), esymmOn A i * esymmOn B (d - i)` whenever `Disjoint A B`. -/
theorem esymmOn_union_disjoint {n : Nat} {F : Type} [CommSemiring F]
    {A B : Finset (Fin n)} (hdisj : Disjoint A B) (d : Nat) :
    esymmOn (F := F) (A ∪ B) d =
      ∑ i ∈ Finset.range (d + 1), esymmOn (F := F) A i * esymmOn (F := F) B (d - i) := by
  classical
  induction A using Finset.induction_on generalizing d with
  | empty =>
      simp only [Finset.empty_union]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi
        have hlt : (∅ : Finset (Fin n)).card < i := by simp; omega
        rw [esymmOn_eq_zero_of_lt _ hlt, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ d)) hnot
  | insert a S ha ih =>
      have hdisjS : Disjoint S B := Finset.disjoint_of_subset_left (Finset.subset_insert a S) hdisj
      have haB : a ∉ B := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a S)
      have haSB : a ∉ S ∪ B := by simp [ha, haB]
      have herase1 : (insert a (S ∪ B)).erase a = S ∪ B := Finset.erase_insert haSB
      have herase2 : (insert a S).erase a = S := Finset.erase_insert ha
      cases d with
      | zero => simp
      | succ d =>
          rw [Finset.insert_union, esymmOn_split (Finset.mem_insert_self a (S ∪ B)) d, herase1,
            ih hdisjS d, ih hdisjS (d + 1)]
          rw [Finset.mul_sum]
          have hsplit_rhs :
              ∑ i ∈ Finset.range (d + 2),
                esymmOn (F := F) (insert a S) i * esymmOn (F := F) B (d + 1 - i) =
              esymmOn (F := F) (insert a S) 0 * esymmOn (F := F) B (d + 1) +
              ∑ j ∈ Finset.range (d + 1),
                esymmOn (F := F) (insert a S) (j + 1) * esymmOn (F := F) B (d - j) := by
            rw [Finset.sum_range_succ']
            simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
            ring
          rw [hsplit_rhs]
          have hterm : ∀ j ∈ Finset.range (d + 1),
              esymmOn (F := F) (insert a S) (j + 1) * esymmOn (F := F) B (d - j) =
              MvPolynomial.X a * (esymmOn (F := F) S j * esymmOn (F := F) B (d - j)) +
              esymmOn (F := F) S (j + 1) * esymmOn (F := F) B (d - j) := by
            intro j _
            rw [esymmOn_split (Finset.mem_insert_self a S) j, herase2]
            ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
          have hsplit_lhs2 :
              ∑ i ∈ Finset.range (d + 2),
                esymmOn (F := F) S i * esymmOn (F := F) B (d + 1 - i) =
              esymmOn (F := F) S 0 * esymmOn (F := F) B (d + 1) +
              ∑ j ∈ Finset.range (d + 1),
                esymmOn (F := F) S (j + 1) * esymmOn (F := F) B (d - j) := by
            rw [Finset.sum_range_succ']
            simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
            ring
          rw [hsplit_lhs2]
          simp only [esymmOn_zero]
          ring

/-- `esymmOn l.toFinset 1` equals the sum of `MvPolynomial.X i` over a duplicate-free list `l`. -/
theorem esymmOn_toFinset_one {n : Nat} {F : Type} [CommSemiring F]
    (l : List (Fin n)) (hl : l.Nodup) :
    esymmOn (F := F) l.toFinset 1 = (l.map MvPolynomial.X).sum := by
  classical
  induction l with
  | nil =>
      rw [List.toFinset_nil, esymmOn_eq_zero_of_lt _ (by simp)]
      simp
  | cons a tl ih =>
      rw [List.nodup_cons] at hl
      have ha : a ∉ tl.toFinset := by simpa using hl.1
      simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
      rw [esymmOn_split (Finset.mem_insert_self a tl.toFinset) 0, Finset.erase_insert ha,
        esymmOn_zero, mul_one, ih hl.2]

/-- `esymmOn l.toFinset l.length` equals the product of `MvPolynomial.X i` over a duplicate-free
list `l`. -/
theorem esymmOn_toFinset_length {n : Nat} {F : Type} [CommSemiring F]
    (l : List (Fin n)) (hl : l.Nodup) :
    esymmOn (F := F) l.toFinset l.length = (l.map MvPolynomial.X).prod := by
  classical
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hl
  unfold esymmOn
  rw [← hcard, Finset.powersetCard_self, Finset.sum_singleton]
  induction l with
  | nil => simp
  | cons a tl ih =>
      rw [List.nodup_cons] at hl
      have ha : a ∉ tl.toFinset := by simpa using hl.1
      simp only [List.toFinset_cons, Finset.prod_insert ha, List.map_cons, List.prod_cons]
      congr 1
      exact ih hl.2 (List.toFinset_card_of_nodup hl.2)

/-- Divide-and-conquer homogeneous formula construction for `esymmOn l.toFinset d` (`1 ≤ d ≤ l.length`)
with simultaneous evaluation and Hockey-Stick leaf-size bounds (`≤ l.length * C(k + d - 1, d - 1)`
whenever `l.length ≤ 2 ^ k`). -/
theorem exists_esymListFormula {F : Type} [CommSemiring F] {n : Nat} :
    ∀ (k : Nat) (l : List (Fin n)), l.Nodup → l.length ≤ 2 ^ k →
      ∀ (d : Nat), 1 ≤ d → d ≤ l.length →
        ∃ Φ : HomogFormula F n d,
          Φ.eval = esymmOn (F := F) l.toFinset d ∧
          Φ.leafSize ≤ l.length * Nat.choose (k + d - 1) (d - 1) := by
  intro k
  induction k with
  | zero =>
      intro l hl hlen d h1 hd
      have hdeq : d = 1 := by simp at hlen; omega
      subst hdeq
      have hne : l ≠ [] := by intro h; subst h; simp at hd
      refine ⟨HomogFormula.sumList (l.map HomogFormula.var) (by simp [hne]), ?_, ?_⟩
      · rw [HomogFormula.eval_sumList, List.map_map]
        simpa [Function.comp_def] using (esymmOn_toFinset_one (F := F) l hl).symm
      · rw [HomogFormula.leafSize_sumList, List.map_map]
        have hones : ((l.map (HomogFormula.leafSize ∘ HomogFormula.var (F := F))).sum) = l.length := by
          clear hl hlen hd hne
          induction l with
          | nil => simp
          | cons _ tl ih => simp [HomogFormula.leafSize, ih]; omega
        rw [hones]
        simp
  | succ k ih =>
      intro l hl hlen d h1 hd
      by_cases hd1 : d = 1
      · subst hd1
        have hne : l ≠ [] := by intro h; subst h; simp at hd
        refine ⟨HomogFormula.sumList (l.map HomogFormula.var) (by simp [hne]), ?_, ?_⟩
        · rw [HomogFormula.eval_sumList, List.map_map]
          simpa [Function.comp_def] using (esymmOn_toFinset_one (F := F) l hl).symm
        · rw [HomogFormula.leafSize_sumList, List.map_map]
          have hones : ((l.map (HomogFormula.leafSize ∘ HomogFormula.var (F := F))).sum) = l.length := by
            clear hl hlen hd hne
            induction l with
            | nil => simp
            | cons _ tl ih => simp [HomogFormula.leafSize, ih]; omega
          rw [hones]
          simp
      · by_cases hdn : d = l.length
        · subst hdn
          have hne : l ≠ [] := by intro h; subst h; simp at h1
          refine ⟨HomogFormula.prodVars l, ?_, ?_⟩
          · rw [HomogFormula.eval_prodVars, esymmOn_toFinset_length l hl]
          · rw [HomogFormula.leafSize_prodVars l hne]
            have hch : 1 ≤ Nat.choose (k + 1 + l.length - 1) (l.length - 1) :=
              Nat.choose_pos (by omega)
            calc l.length = l.length * 1 := (Nat.mul_one _).symm
              _ ≤ l.length * Nat.choose (k + 1 + l.length - 1) (l.length - 1) :=
                  Nat.mul_le_mul_left _ hch
        · classical
          set m : Nat := l.length / 2
          set L : List (Fin n) := l.take m
          set R : List (Fin n) := l.drop m
          have hLR : L ++ R = l := List.take_append_drop m l
          have hlenLR : L.length + R.length = l.length := by
            rw [← List.length_append, hLR]
          have hL_le : L.length ≤ 2 ^ k := by
            simp only [L, List.length_take]
            rw [Nat.pow_succ] at hlen
            omega
          have hR_le : R.length ≤ 2 ^ k := by
            simp only [R, List.length_drop]
            rw [Nat.pow_succ] at hlen
            omega
          have hnodup_app : (L ++ R).Nodup := by rwa [hLR]
          have hL_nd : L.Nodup := (List.nodup_append.mp hnodup_app).1
          have hR_nd : R.Nodup := (List.nodup_append.mp hnodup_app).2.1
          have hdisj_list : ∀ x ∈ L, x ∉ R := fun x hx hxR =>
            (List.nodup_append.mp hnodup_app).2.2 x hx x hxR rfl
          have hdisj : Disjoint L.toFinset R.toFinset := by
            rw [Finset.disjoint_left]
            intro x hxL hxR
            exact hdisj_list x (List.mem_toFinset.mp hxL) (List.mem_toFinset.mp hxR)
          have hunion : l.toFinset = L.toFinset ∪ R.toFinset := by
            rw [← hLR, List.toFinset_append]
          -- Build each valid term for `i ∈ {0, ..., d}`
          have hterm_exists : ∀ i : Nat, i ≤ d →
              ∃ o : Option (HomogFormula F n d),
                (match o with | none => (0 : MvPolynomial (Fin n) F) | some Φ => Φ.eval) =
                  esymmOn (F := F) L.toFinset i * esymmOn (F := F) R.toFinset (d - i) ∧
                (match o with | none => 0 | some Φ => Φ.leafSize) ≤
                  (if 1 ≤ i ∧ i ≤ L.length then L.length * Nat.choose (k + i - 1) (i - 1) else 0) +
                  (if 1 ≤ d - i ∧ d - i ≤ R.length then
                    R.length * Nat.choose (k + (d - i) - 1) (d - i - 1) else 0) ∧
                (i ≤ L.length ∧ d - i ≤ R.length → o.isSome = true) := by
            intro i hid
            by_cases hvalid : i ≤ L.length ∧ d - i ≤ R.length
            · by_cases hi0 : i = 0
              · subst hi0
                obtain ⟨ΦR, hReval, hRsz⟩ := ih R hR_nd hR_le d h1 (by simpa using hvalid.2)
                refine ⟨some ΦR, ?_, ?_, fun _ => rfl⟩
                · simp [hReval]
                · have hR : d ≤ R.length := by simpa using hvalid.2
                  simp only [Nat.sub_zero, h1, hR, and_self, ↓reduceIte]
                  omega
              · by_cases hid_eq : i = d
                · subst hid_eq
                  obtain ⟨ΦL, hLeval, hLsz⟩ := ih L hL_nd hL_le i h1 hvalid.1
                  refine ⟨some ΦL, ?_, ?_, fun _ => rfl⟩
                  · simp [hLeval]
                  · simp only [Nat.sub_self, h1, hvalid.1, and_self, ↓reduceIte]
                    omega
                · have hi1 : 1 ≤ i := by omega
                  have hdi1 : 1 ≤ d - i := by omega
                  obtain ⟨ΦL, hLeval, hLsz⟩ := ih L hL_nd hL_le i hi1 hvalid.1
                  obtain ⟨ΦR, hReval, hRsz⟩ := ih R hR_nd hR_le (d - i) hdi1 hvalid.2
                  refine ⟨some ((ΦL.mul ΦR).castDeg (by omega)), ?_, ?_, fun _ => rfl⟩
                  · simp [hLeval, hReval]
                  · simp only [HomogFormula.leafSize_castDeg, HomogFormula.leafSize,
                      hi1, hvalid.1, hdi1, hvalid.2, and_self, ↓reduceIte]
                    omega
            · refine ⟨none, ?_, Nat.zero_le _, fun h => absurd h hvalid⟩
              rcases not_and_or.mp hvalid with hLgt | hRgt
              · have hcardL : L.toFinset.card < i := by
                  rw [List.toFinset_card_of_nodup hL_nd]; omega
                rw [esymmOn_eq_zero_of_lt _ hcardL, zero_mul]
              · have hcardR : R.toFinset.card < d - i := by
                  rw [List.toFinset_card_of_nodup hR_nd]; omega
                rw [esymmOn_eq_zero_of_lt _ hcardR, mul_zero]
          choose optF hopt_eval hopt_sz hopt_some using hterm_exists
          let rawList : List (Option (HomogFormula F n d)) :=
            (List.finRange (d + 1)).map fun j => optF j.val (Nat.le_of_lt_succ j.isLt)
          let forms : List (HomogFormula F n d) := rawList.filterMap id
          have hforms_ne : forms ≠ [] := by
            let i0 : Nat := min d L.length
            have hi0_le : i0 ≤ d := Nat.min_le_left d L.length
            have hi0_valid : i0 ≤ L.length ∧ d - i0 ≤ R.length := ⟨Nat.min_le_right d L.length, by omega⟩
            have hsome := hopt_some i0 hi0_le hi0_valid
            cases hEq : optF i0 hi0_le with
            | none => simp [hEq] at hsome
            | some Φ0 =>
                intro hemp
                have hmem : Φ0 ∈ forms := by
                  simp only [forms, rawList, List.mem_filterMap, List.mem_map, List.mem_finRange,
                    true_and, id_eq]
                  exact ⟨some Φ0, ⟨⟨i0, by omega⟩, hEq⟩, rfl⟩
                rw [hemp] at hmem
                simp at hmem
          have hfm_eval : ∀ (os : List (Option (HomogFormula F n d))),
              ((os.filterMap id).map HomogFormula.eval).sum =
                (os.map fun o => match o with | none => 0 | some Φ => Φ.eval).sum := by
            intro os
            induction os with
            | nil => simp
            | cons o tl iho =>
                cases o with
                | none =>
                    change ((tl.filterMap id).map HomogFormula.eval).sum =
                      0 + (tl.map fun o => match o with | none => 0 | some Φ => Φ.eval).sum
                    rw [zero_add, iho]
                | some Φ =>
                    change Φ.eval + ((tl.filterMap id).map HomogFormula.eval).sum =
                      Φ.eval + (tl.map fun o => match o with | none => 0 | some Φ => Φ.eval).sum
                    rw [iho]
          have hfm_sz : ∀ (os : List (Option (HomogFormula F n d))),
              ((os.filterMap id).map HomogFormula.leafSize).sum =
                (os.map fun o => match o with | none => 0 | some Φ => Φ.leafSize).sum := by
            intro os
            induction os with
            | nil => simp
            | cons o tl iho =>
                cases o with
                | none =>
                    change ((tl.filterMap id).map HomogFormula.leafSize).sum =
                      0 + (tl.map fun o => match o with | none => 0 | some Φ => Φ.leafSize).sum
                    rw [zero_add, iho]
                | some Φ =>
                    change Φ.leafSize + ((tl.filterMap id).map HomogFormula.leafSize).sum =
                      Φ.leafSize + (tl.map fun o => match o with | none => 0 | some Φ => Φ.leafSize).sum
                    rw [iho]
          refine ⟨HomogFormula.sumList forms hforms_ne, ?_, ?_⟩
          · rw [HomogFormula.eval_sumList, hfm_eval, hunion, esymmOn_union_disjoint hdisj d]
            simp only [rawList, List.map_map, ← Fin.sum_univ_def, Function.comp_apply]
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ => hopt_eval j.val (Nat.le_of_lt_succ j.isLt)
          · rw [HomogFormula.leafSize_sumList, hfm_sz]
            simp only [rawList, List.map_map, ← Fin.sum_univ_def, Function.comp_apply]
            have hsum_le :
                (∑ j : Fin (d + 1),
                  match optF j.val (Nat.le_of_lt_succ j.isLt) with
                  | none => 0
                  | some Φ => Φ.leafSize) ≤
                (∑ j : Fin (d + 1),
                  (if 1 ≤ j.val ∧ j.val ≤ L.length then
                    L.length * Nat.choose (k + j.val - 1) (j.val - 1) else 0)) +
                (∑ j : Fin (d + 1),
                  (if 1 ≤ d - j.val ∧ d - j.val ≤ R.length then
                    R.length * Nat.choose (k + (d - j.val) - 1) (d - j.val - 1) else 0)) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun j _ => hopt_sz j.val (Nat.le_of_lt_succ j.isLt)
            have hL_sum :
                (∑ j : Fin (d + 1),
                  (if 1 ≤ j.val ∧ j.val ≤ L.length then
                    L.length * Nat.choose (k + j.val - 1) (j.val - 1) else 0)) ≤
                L.length * Nat.choose (k + d) (d - 1) := by
              rw [Fin.sum_univ_eq_sum_range
                (fun i => if 1 ≤ i ∧ i ≤ L.length then
                  L.length * Nat.choose (k + i - 1) (i - 1) else 0) (d + 1)]
              have hd_sub : d = (d - 1) + 1 := by omega
              calc (∑ i ∈ Finset.range (d + 1),
                      if 1 ≤ i ∧ i ≤ L.length then
                        L.length * Nat.choose (k + i - 1) (i - 1) else 0)
                  ≤ ∑ i ∈ Finset.range (d + 1),
                      if 1 ≤ i then L.length * Nat.choose (k + i - 1) (i - 1) else 0 := by
                    refine Finset.sum_le_sum fun i _ => ?_
                    split_ifs <;> omega
                _ = ∑ r ∈ Finset.range d, L.length * Nat.choose (k + r) r := by
                    rw [Finset.sum_range_succ']
                    simp
                _ = L.length * ∑ r ∈ Finset.range ((d - 1) + 1), Nat.choose (k + r) r := by
                    rw [← Finset.mul_sum, ← hd_sub]
                _ = L.length * Nat.choose (k + (d - 1) + 1) (d - 1) := by
                    rw [sum_choose_hockey_stick k (d - 1)]
                _ = L.length * Nat.choose (k + d) (d - 1) := by
                    congr 2; omega
            have hR_sum :
                (∑ j : Fin (d + 1),
                  (if 1 ≤ d - j.val ∧ d - j.val ≤ R.length then
                    R.length * Nat.choose (k + (d - j.val) - 1) (d - j.val - 1) else 0)) ≤
                R.length * Nat.choose (k + d) (d - 1) := by
              have hrev :
                  (∑ j : Fin (d + 1),
                    if 1 ≤ d - j.val ∧ d - j.val ≤ R.length then
                      R.length * Nat.choose (k + (d - j.val) - 1) (d - j.val - 1) else 0) =
                  (∑ j : Fin (d + 1),
                    if 1 ≤ j.val ∧ j.val ≤ R.length then
                      R.length * Nat.choose (k + j.val - 1) (j.val - 1) else 0) := by
                refine Fintype.sum_equiv ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ _ _ ?_
                intro j
                simp [Fin.val_rev]
              rw [hrev, Fin.sum_univ_eq_sum_range
                (fun i => if 1 ≤ i ∧ i ≤ R.length then
                  R.length * Nat.choose (k + i - 1) (i - 1) else 0) (d + 1)]
              have hd_sub : d = (d - 1) + 1 := by omega
              calc (∑ i ∈ Finset.range (d + 1),
                      if 1 ≤ i ∧ i ≤ R.length then
                        R.length * Nat.choose (k + i - 1) (i - 1) else 0)
                  ≤ ∑ i ∈ Finset.range (d + 1),
                      if 1 ≤ i then R.length * Nat.choose (k + i - 1) (i - 1) else 0 := by
                    refine Finset.sum_le_sum fun i _ => ?_
                    split_ifs <;> omega
                _ = ∑ r ∈ Finset.range d, R.length * Nat.choose (k + r) r := by
                    rw [Finset.sum_range_succ']
                    simp
                _ = R.length * ∑ r ∈ Finset.range ((d - 1) + 1), Nat.choose (k + r) r := by
                    rw [← Finset.mul_sum, ← hd_sub]
                _ = R.length * Nat.choose (k + (d - 1) + 1) (d - 1) := by
                    rw [sum_choose_hockey_stick k (d - 1)]
                _ = R.length * Nat.choose (k + d) (d - 1) := by
                    congr 2; omega
            have hidx : k + 1 + d - 1 = k + d := by omega
            rw [hidx]
            calc (∑ j : Fin (d + 1),
                    match optF j.val (Nat.le_of_lt_succ j.isLt) with
                    | none => 0
                    | some Φ => Φ.leafSize)
                ≤ L.length * Nat.choose (k + d) (d - 1) +
                    R.length * Nat.choose (k + d) (d - 1) := by omega
              _ = (L.length + R.length) * Nat.choose (k + d) (d - 1) := by ring
              _ = l.length * Nat.choose (k + d) (d - 1) := by rw [hlenLR]

/-- **Constructive Divide-and-Conquer Homogeneous Formula Upper Bound (`esym_homog_formula_divConq_ub`):**
Over every commutative semiring `[CommSemiring F]` and all `1 ≤ d ≤ n`, there exists a syntactic
homogeneous formula `Φ : HomogFormula F n d` computing `MvPolynomial.esymm (Fin n) F d` of
leaf-size `≤ n * Nat.choose (ceilLog2Nat n + d - 1) (ceilLog2Nat n)` (which equals
`n * Nat.choose (ceilLog2Nat n + d - 1) (d - 1)`, i.e., `O(n · (log n)^{d-1})` for fixed `d` and
`2^{O(log² d)}` quasipolynomial for `ESym_{2d, d}`). -/
theorem esym_homog_formula_divConq_ub (F : Type) [CommSemiring F] {n d : Nat}
    (h1 : 1 ≤ d) (hd : d ≤ n) :
    ∃ Φ : HomogFormula F n d,
      Φ.eval = MvPolynomial.esymm (Fin n) F d ∧
      Φ.leafSize ≤ n * Nat.choose (ceilLog2Nat n + d - 1) (d - 1) ∧
      Φ.leafSize ≤ n * Nat.choose (ceilLog2Nat n + d - 1) (ceilLog2Nat n) := by
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hlen : (List.finRange n).length ≤ 2 ^ ceilLog2Nat n := by
    simpa using le_two_pow_ceilLog2Nat n
  obtain ⟨Φ, heval, hsz⟩ := exists_esymListFormula (F := F) (ceilLog2Nat n) (List.finRange n)
    hnd hlen d h1 (by simpa using hd)
  have hfin : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
    ext i; simp
  rw [hfin, esymmOn_univ] at heval
  simp only [List.length_finRange] at hsz
  have hsymm : Nat.choose (ceilLog2Nat n + d - 1) (d - 1) =
      Nat.choose (ceilLog2Nat n + d - 1) (ceilLog2Nat n) := by
    have hsub : ceilLog2Nat n + d - 1 - (d - 1) = ceilLog2Nat n := by omega
    rw [← Nat.choose_symm (by omega : d - 1 ≤ ceilLog2Nat n + d - 1), hsub]
  exact ⟨Φ, heval, hsz, hsymm ▸ hsz⟩

/-- Power-sum homogeneous formula `∑ i : Fin n, X_i ^ k` of exact leaf-size `k * n` (`1 ≤ k, 1 ≤ n`). -/
def powerSumHomogFormula {F : Type} {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    HomogFormula F n k :=
  let terms : List (HomogFormula F n k) :=
    (List.finRange n).map fun i => ((HomogFormula.var i).powPos k hk).castDeg (Nat.mul_one k)
  HomogFormula.sumList terms (by
    intro h
    have hlen := congrArg List.length h
    simp [terms] at hlen
    omega)

/-- Exact evaluation of `powerSumHomogFormula`. -/
theorem eval_powerSumHomogFormula {F : Type} [CommSemiring F] {n k : Nat}
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (powerSumHomogFormula (F := F) hn hk).eval = ∑ i : Fin n, (MvPolynomial.X i) ^ k := by
  unfold powerSumHomogFormula
  rw [HomogFormula.eval_sumList, List.map_map, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [HomogFormula.eval_powPos]

/-- Exact leaf-size of `powerSumHomogFormula`: equals `k * n`. -/
theorem leafSize_powerSumHomogFormula {F : Type} {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (powerSumHomogFormula (F := F) hn hk).leafSize = k * n := by
  unfold powerSumHomogFormula
  rw [HomogFormula.leafSize_sumList, List.map_map]
  have hconst : ∀ (l : List (Fin n)),
      (l.map (HomogFormula.leafSize ∘ fun i : Fin n =>
        ((HomogFormula.var (F := F) i).powPos k hk).castDeg (Nat.mul_one k))).sum = k * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons i tl ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply,
          HomogFormula.leafSize_castDeg, HomogFormula.leafSize_powPos, HomogFormula.leafSize,
          Nat.mul_one, List.length_cons, ih]
        ring
  simpa [List.length_finRange] using hconst (List.finRange n)

/-- Newton's degree-2 identity: `2 * esymm (Fin n) F 2 = (∑ i, X_i)^2 - ∑ i, X_i^2`. -/
theorem two_mul_esymm_two {F : Type} [CommRing F] (n : Nat) :
    (2 : MvPolynomial (Fin n) F) * MvPolynomial.esymm (Fin n) F 2 =
      (∑ i : Fin n, MvPolynomial.X i) ^ 2 - ∑ i : Fin n, (MvPolynomial.X i) ^ 2 := by
  classical
  rw [← esymmOn_univ 2]
  have hsq : (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F)) ^ 2 =
      (∑ i : Fin n, (MvPolynomial.X i) ^ 2) +
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
        MvPolynomial.X p.1 * MvPolynomial.X p.2 := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ ×ˢ Finset.univ)
      (fun p : Fin n × Fin n => p.1 = p.2)
      (fun p => (MvPolynomial.X p.1 : MvPolynomial (Fin n) F) * MvPolynomial.X p.2)).symm
    rw [hpart]
    congr 1
    refine Finset.sum_bij (fun (p : Fin n × Fin n) _ => p.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h1
      have h1' := (Finset.mem_filter.mp hp₁).2
      have h2' := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext h1 (by rw [← h1', ← h2', h1])
    · intro i _
      exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_univ _⟩, rfl⟩, rfl⟩
    · intro p hp
      have hpeq := (Finset.mem_filter.mp hp).2
      rw [hpeq, sq]
  have hoff :
      (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
        (MvPolynomial.X p.1 : MvPolynomial (Fin n) F) * MvPolynomial.X p.2) =
      2 * esymmOn (F := F) Finset.univ 2 := by
    have hlt_gt :
        (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2) =
        ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2)) ∪
        ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint
        ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2))
        ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    rw [hlt_gt, Finset.sum_union hdisj]
    have hswap :
        (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.2 < p.1),
          (MvPolynomial.X p.1 : MvPolynomial (Fin n) F) * MvPolynomial.X p.2) =
        (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2),
          (MvPolynomial.X p.1 : MvPolynomial (Fin n) F) * MvPolynomial.X p.2) := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_univ _⟩, (Finset.mem_filter.mp hp).2⟩
      · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_univ _⟩, (Finset.mem_filter.mp hq).2⟩, rfl⟩
      · intro p _; exact mul_comm _ _
    rw [hswap, ← two_mul]
    congr 1
    unfold esymmOn
    refine Finset.sum_bij (fun (p : Fin n × Fin n) _ => ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_ ?_
    · intro p hp
      have hlt := (Finset.mem_filter.mp hp).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hmem1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self p₁.1 {p₁.2}
      have hmem2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁.2)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      rcases hmem1 with h11 | h12 <;> rcases hmem2 with h21 | h22
      · exact absurd (h11.trans h21.symm) (ne_of_lt h1)
      · exact Prod.ext h11 h22
      · exact absurd (h12 ▸ h21 ▸ h1) (not_lt_of_gt h2)
      · exact absurd (h12.trans h22.symm) (ne_of_lt h1)
    · intro S hS
      have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_univ _⟩, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_univ _⟩, hgt⟩, Finset.pair_comm b a⟩
    · intro p hp
      have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
      rw [Finset.prod_pair hne]
  rw [hsq, hoff]
  ring

/-- **Linear-Size `O(n)` Homogeneous Formula Upper Bound for `ESym_{n, 2}`
(`esym_deg2_linear_homog_formula_ub`):**
Over every field `[Field F]` with `(2 : F) ≠ 0` and every `1 ≤ n`, `ESym_{n, 2}` is computed by an
explicit homogeneous formula `2⁻¹ • ((∑ X_i)² - ∑ X_i²)` of exact leaf-size `4 * n`. -/
theorem esym_deg2_linear_homog_formula_ub {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {n : Nat} (hn : 1 ≤ n) :
    ∃ Φ : HomogFormula F n 2,
      Φ.eval = MvPolynomial.esymm (Fin n) F 2 ∧
      Φ.leafSize = 4 * n := by
  let p1 : HomogFormula F n 1 := powerSumHomogFormula hn (by omega)
  let p2 : HomogFormula F n 2 := powerSumHomogFormula hn (by omega)
  let Φ : HomogFormula F n 2 :=
    HomogFormula.smul (2 : F)⁻¹ (HomogFormula.add (p1.mul p1) (HomogFormula.smul (-1 : F) p2))
  refine ⟨Φ, ?_, ?_⟩
  · simp only [Φ, HomogFormula.eval_smul, HomogFormula.eval_add, HomogFormula.eval_mul,
      p1, p2, eval_powerSumHomogFormula, pow_one, map_neg, map_one, neg_one_mul]
    have hnewton := two_mul_esymm_two (F := F) n
    have hC2 : (MvPolynomial.C (2 : F) : MvPolynomial (Fin n) F) = 2 := map_ofNat MvPolynomial.C 2
    have hmul : MvPolynomial.C (2 : F)⁻¹ * (MvPolynomial.C (2 : F) * MvPolynomial.esymm (Fin n) F 2) =
        MvPolynomial.esymm (Fin n) F 2 := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h2, map_one, one_mul]
    rw [← hmul, hC2, hnewton]
    ring
  · simp only [Φ, HomogFormula.leafSize, p1, p2, leafSize_powerSumHomogFormula]
    ring

/-- Syntactically homogeneous straight-line arithmetic DAG circuit (`HomogArithDAG F n d`):
every gate carries a declared formal degree, constants have degree `0`, variables have degree `1`,
addition gates combine equal-degree wires, and multiplication gates add wire degrees. -/
structure HomogArithDAG (F : Type) (n d : Nat) where
  -- Underlying straight-line algebraic circuit.
  circuit : AlgCircuit F n
  -- Syntactic degree of every wire index.
  wireDeg : Nat → Nat
  -- Well-formedness of the underlying DAG.
  wellFormed : circuit.WellFormed = true
  -- Output wire has formal degree `d`.
  outDeg : wireDeg circuit.out = d
  -- Every gate respects syntactic homogeneity of `wireDeg`.
  homogGates : ∀ idx (h : idx < circuit.gates.length),
    match circuit.gates[idx] with
    | .const _ => wireDeg idx = 0
    | .var _ => wireDeg idx = 1
    | .add i j => wireDeg i = wireDeg idx ∧ wireDeg j = wireDeg idx
    | .mul i j => wireDeg i + wireDeg j = wireDeg idx

private theorem evalAlgGates_length_lb {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (cM : R → S) (vM : Fin n → S) :
    ∀ (vals : List S) (gs : List (AlgGate R n)),
      (evalAlgGates cM vM vals gs).length = vals.length + gs.length
  | vals, [] => by simp [evalAlgGates]
  | vals, g :: gs => by
      simp only [evalAlgGates, List.length_cons]
      rw [evalAlgGates_length_lb, List.length_append, List.length_singleton]
      omega

private theorem evalAlgGates_append_lb {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (cM : R → S) (vM : Fin n → S) :
    ∀ (vals : List S) (gs₁ gs₂ : List (AlgGate R n)),
      evalAlgGates cM vM vals (gs₁ ++ gs₂) =
        evalAlgGates cM vM (evalAlgGates cM vM vals gs₁) gs₂
  | _, [], _ => rfl
  | _, _ :: gs₁, gs₂ => evalAlgGates_append_lb cM vM _ gs₁ gs₂

private theorem evalAlgGates_prefix_getD_lb {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (cM : R → S) (vM : Fin n → S) :
    ∀ (vals : List S) (gs : List (AlgGate R n)) (w : Nat), w < vals.length →
      (evalAlgGates cM vM vals gs).getD w 0 = vals.getD w 0
  | _, [], _, _ => rfl
  | vals, _ :: gs, w, hw => by
      simp only [evalAlgGates]
      rw [evalAlgGates_prefix_getD_lb cM vM _ gs w (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hw]

/-- Every wire of a `HomogArithDAG` computes a homogeneous polynomial of its declared degree. -/
theorem HomogArithDAG.eval_isHomogeneous {F : Type} [CommRing F] {n d : Nat}
    (D : HomogArithDAG F n d) :
    D.circuit.toMvPoly.IsHomogeneous d := by
  have hwf := D.wellFormed
  simp only [AlgCircuit.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
  have hall : ∀ (k : Nat), k ≤ D.circuit.gates.length →
      ∀ idx < k,
        ((evalAlgGates (R := F) (S := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
          [] (D.circuit.gates.take k)).getD idx 0).IsHomogeneous (D.wireDeg idx) := by
    intro k
    induction k with
    | zero => intro _ idx hlt; omega
    | succ k ih =>
        intro hk
        have hklt : k < D.circuit.gates.length := by omega
        have htake : D.circuit.gates.take (k + 1) =
            D.circuit.gates.take k ++ [D.circuit.gates[k]] := List.take_succ_eq_append_getElem hklt
        have hprev := ih (by omega)
        have hlen_eval : (evalAlgGates (R := F) (S := MvPolynomial (Fin n) F)
            MvPolynomial.C MvPolynomial.X [] (D.circuit.gates.take k)).length = k := by
          rw [evalAlgGates_length_lb, List.length_nil, Nat.zero_add, List.length_take]
          omega
        intro idx hidx
        rw [htake, evalAlgGates_append_lb]
        by_cases hlt : idx < k
        · rw [evalAlgGates_prefix_getD_lb _ _ _ _ _ (by rw [hlen_eval]; exact hlt)]
          exact hprev idx hlt
        · have heq : idx = k := by omega
          subst idx
          have hsnoc : (evalAlgGates (R := F) (S := MvPolynomial (Fin n) F) MvPolynomial.C
              MvPolynomial.X (evalAlgGates MvPolynomial.C MvPolynomial.X [] (D.circuit.gates.take k))
              [D.circuit.gates[k]]).getD k 0 =
              evalAlgGate MvPolynomial.C MvPolynomial.X
                (evalAlgGates MvPolynomial.C MvPolynomial.X [] (D.circuit.gates.take k))
                D.circuit.gates[k] := by
            simp only [evalAlgGates, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (le_of_eq hlen_eval), hlen_eval, Nat.sub_self]
            rfl
          rw [hsnoc]
          have hvalid_k : (D.circuit.gates[k]).valid k = true := by
            have hmem : ∀ (start : Nat) (gs : List (AlgGate F n)),
                algGatesValid start gs = true →
                ∀ j (hj : j < gs.length), (gs[j]).valid (start + j) = true := by
              intro start gs
              induction gs generalizing start with
              | nil => intro _ j hj; simp at hj
              | cons g tl ihg =>
                  intro hval j hj
                  simp only [algGatesValid, Bool.and_eq_true] at hval
                  cases j with
                  | zero => simpa using hval.1
                  | succ j =>
                      have := ihg (start + 1) hval.2 j (by simpa using hj)
                      simpa [show start + 1 + j = start + (j + 1) by omega] using this
            simpa using hmem 0 D.circuit.gates hwf.1 k hklt
          have hhg := D.homogGates k hklt
          cases hg : D.circuit.gates[k] with
          | const c =>
              rw [hg] at hhg
              rw [hhg]
              exact MvPolynomial.isHomogeneous_C (Fin n) c
          | var v =>
              rw [hg] at hhg
              rw [hhg]
              exact MvPolynomial.isHomogeneous_X F v
          | add i j =>
              rw [hg] at hhg hvalid_k
              simp only [AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid_k
              have hi := hprev i hvalid_k.1
              have hj := hprev j hvalid_k.2
              rw [hhg.1] at hi
              rw [hhg.2] at hj
              exact hi.add hj
          | mul i j =>
              rw [hg] at hhg hvalid_k
              simp only [AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid_k
              have hi := hprev i hvalid_k.1
              have hj := hprev j hvalid_k.2
              rw [← hhg]
              exact hi.mul hj
  have hout := hall D.circuit.gates.length (Nat.le_refl _) D.circuit.out hwf.2
  rw [List.take_length, D.outDeg] at hout
  exact hout

private theorem algGatesValid_append_lb {R : Type} {n : Nat} :
    ∀ (idx : Nat) (gs₁ gs₂ : List (AlgGate R n)),
      algGatesValid idx (gs₁ ++ gs₂) =
        (algGatesValid idx gs₁ && algGatesValid (idx + gs₁.length) gs₂)
  | idx, [], gs₂ => by simp [algGatesValid]
  | idx, g :: gs₁, gs₂ => by
      simp only [List.cons_append, algGatesValid, List.length_cons, Bool.and_assoc]
      rw [algGatesValid_append_lb (idx + 1) gs₁ gs₂,
        show idx + 1 + gs₁.length = idx + (gs₁.length + 1) by omega]

private theorem evalAlgGates_snoc_self {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) (gs : List (AlgGate R n)) (g : AlgGate R n) :
    (evalAlgGates ι x [] (gs ++ [g])).getD gs.length 0 =
      evalAlgGate ι x (evalAlgGates ι x [] gs) g := by
  rw [evalAlgGates_append_lb, evalAlgGates, evalAlgGates]
  have hlen : (evalAlgGates ι x [] gs).length = gs.length := by
    rw [evalAlgGates_length_lb, List.length_nil, Nat.zero_add]
  rw [← hlen]
  simp [List.getD_eq_getElem?_getD]

/-- **Pascal DP Homogeneous Arithmetic Circuit Upper Bound (`esym_pascal_homog_dag_ub`):**
Over every commutative ring `[CommRing F]` and all `d ≤ n`, constructs a syntactically homogeneous
straight-line DAG `D : HomogArithDAG F n d` computing `MvPolynomial.esymm (Fin n) F d` via the
Pascal recurrence `dp[r + 1][c] = X_r * dp[r][c - 1] + dp[r][c]` using at most
`2 * n * d + n + 1` gates (`O(n · d)`). -/
theorem esym_pascal_homog_dag_ub (F : Type) [CommRing F] {n d : Nat} (hdn : d ≤ n) :
    ∃ D : HomogArithDAG F n d,
      D.circuit.toMvPoly = MvPolynomial.esymm (Fin n) F d ∧
      D.circuit.numGates ≤ 2 * n * d + n + 1 := by
  classical
  let prefixSet : Nat → Finset (Fin n) := fun r => Finset.univ.filter fun i : Fin n => i.val < r
  have hrow : ∀ r : Nat, r ≤ n →
      ∃ (gs : List (AlgGate F n)) (wdeg : Nat → Nat) (rowW : Nat → Nat),
        algGatesValid 0 gs = true ∧
        gs.length ≤ 2 * r * d + r + 1 ∧
        (∀ idx (h : idx < gs.length), match gs[idx] with
          | .const _ => wdeg idx = 0
          | .var _ => wdeg idx = 1
          | .add i j => wdeg i = wdeg idx ∧ wdeg j = wdeg idx
          | .mul i j => wdeg i + wdeg j = wdeg idx) ∧
        (∀ c : Nat, c ≤ r → c ≤ d →
          rowW c < gs.length ∧ wdeg (rowW c) = c ∧
          (evalAlgGates (R := F) (S := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
            [] gs).getD (rowW c) 0 = esymmOn (F := F) (prefixSet r) c) := by
    intro r
    induction r with
    | zero =>
        intro _
        refine ⟨[.const 1], fun _ => 0, fun _ => 0, ?_, by simp, ?_, ?_⟩
        · simp [algGatesValid, AlgGate.valid]
        · intro idx hidx
          have : idx = 0 := by simp at hidx; omega
          subst this; rfl
        · intro c hcr _
          have hc0 : c = 0 := by omega
          subst hc0
          refine ⟨by simp, rfl, ?_⟩
          simp [evalAlgGates, evalAlgGate]
    | succ r ih =>
        intro hrn
        obtain ⟨gs0, wdeg0, rowW0, hval0, hlen0, hhom0, hspec0⟩ := ih (by omega)
        let v : Fin n := ⟨r, by omega⟩
        -- Append `.var v` at wire `wv := gs0.length`
        let wv : Nat := gs0.length
        let gs1 : List (AlgGate F n) := gs0 ++ [.var v]
        let wdeg1 : Nat → Nat := fun idx => if idx = wv then 1 else wdeg0 idx
        have hval1 : algGatesValid 0 gs1 = true := by
          simp only [gs1]; rw [algGatesValid_append_lb, hval0]; simp [algGatesValid, AlgGate.valid]
        have hhom1 : ∀ idx (h : idx < gs1.length), match gs1[idx] with
            | .const _ => wdeg1 idx = 0
            | .var _ => wdeg1 idx = 1
            | .add i j => wdeg1 i = wdeg1 idx ∧ wdeg1 j = wdeg1 idx
            | .mul i j => wdeg1 i + wdeg1 j = wdeg1 idx := by
          intro idx hidx
          by_cases hlt : idx < gs0.length
          · have hget : gs1[idx] = gs0[idx] := List.getElem_append_left hlt
            have hne : idx ≠ wv := by omega
            have hprev := hhom0 idx hlt
            have hv_idx : (gs0[idx]).valid idx = true := by
              have hmem : ∀ (start : Nat) (gs : List (AlgGate F n)),
                  algGatesValid start gs = true →
                  ∀ j (hj : j < gs.length), (gs[j]).valid (start + j) = true := by
                intro start gs
                induction gs generalizing start with
                | nil => intro _ j hj; simp at hj
                | cons g tl ihg =>
                    intro hval j hj
                    simp only [algGatesValid, Bool.and_eq_true] at hval
                    cases j with
                    | zero => simpa using hval.1
                    | succ j =>
                        have := ihg (start + 1) hval.2 j (by simpa using hj)
                        simpa [show start + 1 + j = start + (j + 1) by omega] using this
              simpa using hmem 0 gs0 hval0 idx hlt
            rw [hget]
            cases hg : gs0[idx] with
            | const _ => rw [hg] at hprev; simpa [wdeg1, hne] using hprev
            | var _ => rw [hg] at hprev; simpa [wdeg1, hne] using hprev
            | add i j =>
                rw [hg] at hprev hv_idx
                simp only [AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv_idx
                have hi : i ≠ wv := by omega
                have hj : j ≠ wv := by omega
                simpa [wdeg1, hne, hi, hj] using hprev
            | mul i j =>
                rw [hg] at hprev hv_idx
                simp only [AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv_idx
                have hi : i ≠ wv := by omega
                have hj : j ≠ wv := by omega
                simpa [wdeg1, hne, hi, hj] using hprev
          · have heq : idx = wv := by simp [gs1, wv] at hidx ⊢; omega
            subst heq
            have hget : gs1[wv] = .var v := by simp [gs1, wv]
            rw [hget]
            simp [wdeg1]
        have hpref_ev : ∀ w < gs0.length,
            (evalAlgGates (R := F) (S := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
              [] gs1).getD w 0 =
            (evalAlgGates (R := F) (S := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
              [] gs0).getD w 0 := by
          intro w hw
          simp only [gs1, evalAlgGates_append_lb]
          apply evalAlgGates_prefix_getD_lb
          rw [evalAlgGates_length_lb, List.length_nil, Nat.zero_add]; exact hw
        have hwv_ev : (evalAlgGates (R := F) (S := MvPolynomial (Fin n) F)
            MvPolynomial.C MvPolynomial.X [] gs1).getD wv 0 = MvPolynomial.X v := by
          simp only [gs1, wv, evalAlgGates_snoc_self, evalAlgGate]
        have hpre_ins : prefixSet (r + 1) = insert v (prefixSet r) := by
          ext i; simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, v, Fin.ext_iff]; omega
        have hv_notmem : v ∉ prefixSet r := by simp [prefixSet, v]
        have herase_v : (prefixSet (r + 1)).erase v = prefixSet r := by
          rw [hpre_ins, Finset.erase_insert hv_notmem]
        have hv_mem : v ∈ prefixSet (r + 1) := by rw [hpre_ins]; exact Finset.mem_insert_self _ _
        -- Now build row `r + 1` columns `c = 0 .. m` by inner induction on `m ≤ min (r + 1) d`.
        have hcol : ∀ m : Nat, m ≤ r + 1 → m ≤ d →
            ∃ (gs : List (AlgGate F n)) (wdeg : Nat → Nat) (rowW : Nat → Nat),
              (∃ ext, gs = gs1 ++ ext) ∧
              algGatesValid 0 gs = true ∧
              gs.length ≤ gs1.length + 2 * m ∧
              (∀ idx < gs1.length, wdeg idx = wdeg1 idx) ∧
              (∀ idx (h : idx < gs.length), match gs[idx] with
                | .const _ => wdeg idx = 0
                | .var _ => wdeg idx = 1
                | .add i j => wdeg i = wdeg idx ∧ wdeg j = wdeg idx
                | .mul i j => wdeg i + wdeg j = wdeg idx) ∧
              (∀ c : Nat, c ≤ m →
                rowW c < gs.length ∧ wdeg (rowW c) = c ∧
                (evalAlgGates (R := F) (S := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
                  [] gs).getD (rowW c) 0 = esymmOn (F := F) (prefixSet (r + 1)) c) := by
          intro m
          induction m with
          | zero =>
              intro _ _
              refine ⟨gs1, wdeg1, fun _ => rowW0 0, ⟨[], by simp⟩, hval1, by simp,
                fun _ _ => rfl, hhom1, ?_⟩
              intro c hc
              have hc0 : c = 0 := by omega
              subst hc0
              have ⟨hw0, hd0, hev0⟩ := hspec0 0 (Nat.zero_le _) (Nat.zero_le _)
              have hne : rowW0 0 ≠ wv := by omega
              refine ⟨by simp only [gs1, List.length_append, List.length_singleton]; omega,
                by simpa [wdeg1, hne] using hd0, ?_⟩
              rw [hpref_ev _ hw0, hev0]; simp
          | succ m ihm =>
              intro hmr hmd
              obtain ⟨gs, wdeg, rowW, ⟨ext, hgs_eq⟩, hval, hlen, hwdeg_eq, hhom, hspec⟩ :=
                ihm (by omega) (by omega)
              have hgs1_le : gs1.length ≤ gs.length :=
                (Nat.le_add_right gs1.length ext.length).trans_eq
                  (by rw [hgs_eq]; exact (List.length_append (as := gs1) (bs := ext)).symm)
              have hgs0_lt_gs1 : gs0.length < gs1.length := by simp [gs1]
              have hprev_ev : ∀ w < gs1.length,
                  (evalAlgGates (R := F) (S := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
                    [] gs).getD w 0 =
                  (evalAlgGates (R := F) (S := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
                    [] gs1).getD w 0 := by
                intro w hw
                rw [hgs_eq, evalAlgGates_append_lb]
                apply evalAlgGates_prefix_getD_lb
                rw [evalAlgGates_length_lb, List.length_nil, Nat.zero_add]; exact hw
              have ⟨hwm_lt, hwm_deg, hwm_ev⟩ := hspec0 m (by omega) (by omega)
              have hwv_lt : wv < gs.length := lt_of_lt_of_le hgs0_lt_gs1 hgs1_le
              have hwm_gs1 : rowW0 m < gs1.length := lt_trans hwm_lt hgs0_lt_gs1
              have hwm_gs : rowW0 m < gs.length := lt_of_lt_of_le hwm_gs1 hgs1_le
              have hwv_wdeg : wdeg wv = 1 := by
                rw [hwdeg_eq wv (by simp [gs1, wv])]; simp [wdeg1]
              have hwm_wdeg : wdeg (rowW0 m) = m := by
                rw [hwdeg_eq (rowW0 m) hwm_gs1]
                have hne : rowW0 m ≠ wv := by omega
                simpa [wdeg1, hne] using hwm_deg
              -- Helper for appending a single valid gate to `(gs, wdeg)`.
              have hpush : ∀ (gsA : List (AlgGate F n)) (wdegA : Nat → Nat) (g : AlgGate F n) (dg : Nat),
                  algGatesValid 0 gsA = true →
                  g.valid gsA.length = true →
                  (∀ idx (h : idx < gsA.length), match gsA[idx] with
                    | .const _ => wdegA idx = 0
                    | .var _ => wdegA idx = 1
                    | .add i j => wdegA i = wdegA idx ∧ wdegA j = wdegA idx
                    | .mul i j => wdegA i + wdegA j = wdegA idx) →
                  (match g with
                    | .const _ => dg = 0
                    | .var _ => dg = 1
                    | .add i j => wdegA i = dg ∧ wdegA j = dg
                    | .mul i j => wdegA i + wdegA j = dg) →
                  let gsB := gsA ++ [g]
                  let wdegB := fun idx => if idx = gsA.length then dg else wdegA idx
                  algGatesValid 0 gsB = true ∧
                  (∀ idx < gsA.length, wdegB idx = wdegA idx) ∧
                  wdegB gsA.length = dg ∧
                  (∀ idx (h : idx < gsB.length), match gsB[idx] with
                    | .const _ => wdegB idx = 0
                    | .var _ => wdegB idx = 1
                    | .add i j => wdegB i = wdegB idx ∧ wdegB j = wdegB idx
                    | .mul i j => wdegB i + wdegB j = wdegB idx) := by
                intro gsA wdegA g dg hvalA hgval hhomA hgdg
                dsimp only
                set gsB : List (AlgGate F n) := gsA ++ [g]
                refine ⟨?_, fun idx hidx => by simp [Nat.ne_of_lt hidx], by simp, ?_⟩
                · simp only [gsB]; rw [algGatesValid_append_lb, hvalA]; simp [algGatesValid, hgval]
                · intro idx hidx
                  by_cases hlt : idx < gsA.length
                  · have hget : gsB[idx] = gsA[idx] := by
                      simp only [gsB]; exact List.getElem_append_left hlt
                    have hne : idx ≠ gsA.length := Nat.ne_of_lt hlt
                    have hprev := hhomA idx hlt
                    have hv_idx : (gsA[idx]).valid idx = true := by
                      have hmem : ∀ (start : Nat) (l : List (AlgGate F n)),
                          algGatesValid start l = true →
                          ∀ j (hj : j < l.length), (l[j]).valid (start + j) = true := by
                        intro start l
                        induction l generalizing start with
                        | nil => intro _ j hj; simp at hj
                        | cons g' tl ihg =>
                            intro hval' j hj
                            simp only [algGatesValid, Bool.and_eq_true] at hval'
                            cases j with
                            | zero => simpa using hval'.1
                            | succ j =>
                                have := ihg (start + 1) hval'.2 j (by simpa using hj)
                                simpa [show start + 1 + j = start + (j + 1) by omega] using this
                      simpa using hmem 0 gsA hvalA idx hlt
                    rw [hget]
                    cases hg' : gsA[idx] with
                    | const _ => rw [hg'] at hprev; simpa [hne] using hprev
                    | var _ => rw [hg'] at hprev; simpa [hne] using hprev
                    | add i j =>
                        rw [hg'] at hprev hv_idx
                        simp only [AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv_idx
                        simpa [hne, show i ≠ gsA.length by omega, show j ≠ gsA.length by omega] using hprev
                    | mul i j =>
                        rw [hg'] at hprev hv_idx
                        simp only [AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv_idx
                        simpa [hne, show i ≠ gsA.length by omega, show j ≠ gsA.length by omega] using hprev
                  · have heq : idx = gsA.length := by simp [gsB] at hidx; omega
                    subst heq
                    have hget : gsB[gsA.length] = g := by simp [gsB]
                    rw [hget]
                    cases g with
                    | const _ => simpa using hgdg
                    | var _ => simpa using hgdg
                    | add i j =>
                        simp only [AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgval
                        simpa [show i ≠ gsA.length by omega, show j ≠ gsA.length by omega] using hgdg
                    | mul i j =>
                        simp only [AlgGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hgval
                        simpa [show i ≠ gsA.length by omega, show j ≠ gsA.length by omega] using hgdg
              -- First push `mul wv (rowW0 m)` of degree `m + 1`.
              have hmul_val : (AlgGate.mul wv (rowW0 m) : AlgGate F n).valid gs.length = true := by
                simp [AlgGate.valid, hwv_lt, hwm_gs]
              have hmul_deg : wdeg wv + wdeg (rowW0 m) = m + 1 := by rw [hwv_wdeg, hwm_wdeg]; omega
              obtain ⟨hvalM, hwdegM_old, hwdegM_new, hhomM⟩ :=
                hpush gs wdeg (.mul wv (rowW0 m)) (m + 1) hval hmul_val hhom hmul_deg
              set wM : Nat := gs.length
              set gsM : List (AlgGate F n) := gs ++ [.mul wv (rowW0 m)]
              set wdegM : Nat → Nat := fun idx => if idx = wM then m + 1 else wdeg idx
              have hwM_ev : (evalAlgGates (R := F) (S := MvPolynomial (Fin n) F)
                  MvPolynomial.C MvPolynomial.X [] gsM).getD wM 0 =
                  MvPolynomial.X v * esymmOn (F := F) (prefixSet r) m := by
                simp only [gsM, wM, evalAlgGates_snoc_self, evalAlgGate]
                rw [hprev_ev wv (by simp [gs1, wv]), hwv_ev,
                  hprev_ev (rowW0 m) hwm_gs1, hpref_ev (rowW0 m) hwm_lt, hwm_ev]
              by_cases hm_eq : m + 1 = r + 1
              · -- Top diagonal `c = r + 1`: `esymmOn (prefixSet r) (r + 1) = 0`, so `wM` suffices!
                have hzero_tail : esymmOn (F := F) (prefixSet r) (m + 1) = 0 := by
                  apply esymmOn_eq_zero_of_lt
                  have hcard : (prefixSet r).card ≤ r := by
                    calc (prefixSet r).card
                        ≤ (Finset.range r).card := by
                          refine Finset.card_le_card_of_injOn Fin.val (fun i hi => ?_)
                            (fun _ _ _ _ h => Fin.ext h)
                          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
                      _ = r := Finset.card_range r
                  omega
                refine ⟨gsM, wdegM, fun c => if c = m + 1 then wM else rowW c,
                  ⟨ext ++ [.mul wv (rowW0 m)], by simp [gsM, hgs_eq, List.append_assoc]⟩,
                  hvalM, by simp [gsM]; omega,
                  fun idx hidx => by rw [hwdegM_old idx (lt_of_lt_of_le hidx hgs1_le), hwdeg_eq idx hidx],
                  hhomM, ?_⟩
                intro c hc
                by_cases hcm : c = m + 1
                · subst hcm
                  refine ⟨by simp [gsM, wM], by simp [wdegM], ?_⟩
                  simp only [↓reduceIte, hwM_ev]
                  rw [esymmOn_split hv_mem m, herase_v, hzero_tail, add_zero]
                · have ⟨hwc, hdc, hevc⟩ := hspec c (by omega)
                  refine ⟨by simp [hcm, gsM]; omega, by simp [hcm, hwdegM_old _ hwc, hdc], ?_⟩
                  simp only [hcm, ↓reduceIte, gsM, evalAlgGates_append_lb]
                  rw [evalAlgGates_prefix_getD_lb _ _ _ _ _ (by
                    rw [evalAlgGates_length_lb, List.length_nil, Nat.zero_add]; exact hwc), hevc]
              · -- Interior cell `m + 1 ≤ r`: push `add wM (rowW0 (m + 1))` of degree `m + 1`!
                have ⟨hwm1_lt, hwm1_deg, hwm1_ev⟩ := hspec0 (m + 1) (by omega) hmd
                have hwm1_gs1 : rowW0 (m + 1) < gs1.length := lt_trans hwm1_lt hgs0_lt_gs1
                have hwm1_gs : rowW0 (m + 1) < gs.length := lt_of_lt_of_le hwm1_gs1 hgs1_le
                have hwm1_gsM : rowW0 (m + 1) < gsM.length := by
                  simp only [gsM, List.length_append, List.length_singleton]; omega
                have hadd_val : (AlgGate.add wM (rowW0 (m + 1)) : AlgGate F n).valid gsM.length = true := by
                  simp only [AlgGate.valid, gsM, wM, List.length_append, List.length_singleton,
                    Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨by omega, by omega⟩
                have hwm1_wdegM : wdegM (rowW0 (m + 1)) = m + 1 := by
                  rw [hwdegM_old _ hwm1_gs, hwdeg_eq _ hwm1_gs1]
                  have hne : rowW0 (m + 1) ≠ wv := by omega
                  simpa [wdeg1, hne] using hwm1_deg
                have hadd_deg : wdegM wM = m + 1 ∧ wdegM (rowW0 (m + 1)) = m + 1 :=
                  ⟨hwdegM_new, hwm1_wdegM⟩
                obtain ⟨hvalA, hwdegA_old, hwdegA_new, hhomA⟩ :=
                  hpush gsM wdegM (.add wM (rowW0 (m + 1))) (m + 1) hvalM hadd_val hhomM hadd_deg
                set wA : Nat := gsM.length
                set gsA : List (AlgGate F n) := gsM ++ [.add wM (rowW0 (m + 1))]
                set wdegA : Nat → Nat := fun idx => if idx = wA then m + 1 else wdegM idx
                refine ⟨gsA, wdegA, fun c => if c = m + 1 then wA else rowW c,
                  ⟨ext ++ [.mul wv (rowW0 m), .add wM (rowW0 (m + 1))], by
                    simp [gsA, gsM, hgs_eq, List.append_assoc]⟩,
                  hvalA, by simp [gsA, gsM]; omega,
                  fun idx hidx => by
                    have hlt_gs : idx < gs.length := lt_of_lt_of_le hidx hgs1_le
                    have hlt_gsM : idx < gsM.length := by simp [gsM]; omega
                    rw [hwdegA_old idx hlt_gsM, hwdegM_old idx hlt_gs, hwdeg_eq idx hidx],
                  hhomA, ?_⟩
                intro c hc
                by_cases hcm : c = m + 1
                · subst hcm
                  refine ⟨by simp [gsA, wA], by simp [wdegA], ?_⟩
                  simp only [↓reduceIte, gsA, wA, evalAlgGates_snoc_self, evalAlgGate, hwM_ev]
                  have hwm1_evM : (evalAlgGates (R := F) (S := MvPolynomial (Fin n) F)
                      MvPolynomial.C MvPolynomial.X [] gsM).getD (rowW0 (m + 1)) 0 =
                      esymmOn (F := F) (prefixSet r) (m + 1) := by
                    simp only [gsM, evalAlgGates_append_lb]
                    rw [evalAlgGates_prefix_getD_lb _ _ _ _ _ (by
                      rw [evalAlgGates_length_lb, List.length_nil, Nat.zero_add]; exact hwm1_gs),
                      hprev_ev _ hwm1_gs1, hpref_ev _ hwm1_lt, hwm1_ev]
                  rw [hwm1_evM, esymmOn_split hv_mem m, herase_v]
                · have ⟨hwc, hdc, hevc⟩ := hspec c (by omega)
                  have hwcM : rowW c < gsM.length := by simp [gsM]; omega
                  refine ⟨by simp [hcm, gsA]; omega,
                    by simp [hcm, hwdegA_old _ hwcM, hwdegM_old _ hwc, hdc], ?_⟩
                  simp only [hcm, ↓reduceIte, gsA, gsM, evalAlgGates_append_lb]
                  rw [evalAlgGates_prefix_getD_lb _ _ _ _ _ (by
                    rw [evalAlgGates_length_lb, evalAlgGates_length_lb, List.length_nil, Nat.zero_add]
                    simp; omega)]
                  rw [evalAlgGates_prefix_getD_lb _ _ _ _ _ (by
                    rw [evalAlgGates_length_lb, List.length_nil, Nat.zero_add]; exact hwc), hevc]
        obtain ⟨gs, wdeg, rowW, _, hval, hlen, _, hhom, hspec⟩ :=
          hcol (min (r + 1) d) (Nat.min_le_left _ _) (Nat.min_le_right _ _)
        refine ⟨gs, wdeg, rowW, hval, ?_, hhom, fun c hcr hcd => hspec c (Nat.le_min.mpr ⟨hcr, hcd⟩)⟩
        have hmin_le : min (r + 1) d ≤ d := Nat.min_le_right _ _
        simp only [gs1, List.length_append, List.length_singleton] at hlen
        have : 2 * (r + 1) * d = 2 * r * d + 2 * d := by ring
        omega
  obtain ⟨gs, wdeg, rowW, hval, hlen, hhom, hspec⟩ := hrow n (Nat.le_refl n)
  have ⟨hw_lt, hw_deg, hw_ev⟩ := hspec d hdn (Nat.le_refl d)
  have hpre_univ : prefixSet n = Finset.univ := by
    ext i; simp [prefixSet]
  rw [hpre_univ, esymmOn_univ] at hw_ev
  refine ⟨{ circuit := ⟨gs, rowW d⟩
            wireDeg := wdeg
            wellFormed := by
              simp only [AlgCircuit.WellFormed, Bool.and_eq_true]
              exact ⟨hval, decide_eq_true hw_lt⟩
            outDeg := hw_deg
            homogGates := hhom }, hw_ev, hlen⟩

/-! ## Section 2: Characteristic-Free Singular-Locus Cardinality Bound for `ESym_{n, d}` -/

/-- **Exact Telescoping Identity for Elementary Symmetric Evaluations (`telescoping_esymmOn_eval`):**
Over every commutative ring `K`, for any point `p : Fin n → K`, coordinate `i : Fin n`, and
`m : Nat`:
`∑ k ∈ range (m + 1), (-1)^k * eval p (esymmOn univ (m - k)) * (p i)^k = eval p (esymmOn (univ.erase i) m)`. -/
theorem telescoping_esymmOn_eval {K : Type} [CommRing K] {n : Nat}
    (p : Fin n → K) (i : Fin n) :
    ∀ m : Nat,
      (∑ k ∈ Finset.range (m + 1),
        (-1 : K) ^ k * MvPolynomial.eval p (esymmOn (F := K) Finset.univ (m - k)) * (p i) ^ k) =
      MvPolynomial.eval p (esymmOn (F := K) (Finset.univ.erase i) m)
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.sub_zero, mul_one, Nat.succ_sub_succ_eq_sub]
      have hsplit := congrArg (MvPolynomial.eval p)
        (esymmOn_split (F := K) (U := Finset.univ) (Finset.mem_univ i) m)
      simp only [map_add, map_mul, MvPolynomial.eval_X] at hsplit
      have htail :
          (∑ k ∈ Finset.range (m + 1),
            (-1 : K) ^ (k + 1) * MvPolynomial.eval p (esymmOn (F := K) Finset.univ (m - k)) *
              (p i) ^ (k + 1)) =
          -(p i * ∑ k ∈ Finset.range (m + 1),
            (-1 : K) ^ k * MvPolynomial.eval p (esymmOn (F := K) Finset.univ (m - k)) *
              (p i) ^ k) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ, pow_succ]
        ring
      rw [htail, telescoping_esymmOn_eval p i m, hsplit]
      ring

/-- **Characteristic-Free Singular-Locus Cardinality Bound (`esym_singular_locus_card_le`):**
Over **every** field `[Field K]` of **any** characteristic, if `1 ≤ d` and `p : Fin n → K` is a
singular point of `MvPolynomial.esymm (Fin n) K d` (meaning every first-order formal partial
derivative vanishes at `p`), then `p` takes at most `d - 1` distinct coordinate values:
`(Finset.univ.image p).card ≤ d - 1`. -/
theorem esym_singular_locus_card_le {K : Type} [Field K] [DecidableEq K] {n d : Nat} (hd : 1 ≤ d)
    (p : Fin n → K)
    (hsing : ∀ i : Fin n,
      MvPolynomial.eval p (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) K d)) = 0) :
    (Finset.univ.image p).card ≤ d - 1 := by
  classical
  let m : Nat := d - 1
  let Q : Polynomial K :=
    ∑ k ∈ Finset.range (m + 1),
      Polynomial.C ((-1 : K) ^ k * MvPolynomial.eval p (esymmOn (F := K) Finset.univ (m - k))) *
        Polynomial.X ^ k
  have hQ_coeff : ∀ j : Nat, Q.coeff j =
      if j < m + 1 then
        (-1 : K) ^ j * MvPolynomial.eval p (esymmOn (F := K) Finset.univ (m - j))
      else 0 := by
    intro j
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hj : j < m + 1
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : j ≠ k := fun h => hj (h ▸ Finset.mem_range.mp hk)
      simp [hne]
  have hQ_lead : Q.coeff m = (-1 : K) ^ m := by
    rw [hQ_coeff m]
    simp
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have := hQ_lead
    rw [h0, Polynomial.coeff_zero] at this
    exact pow_ne_zero m (neg_ne_zero.mpr one_ne_zero) this.symm
  have hQ_deg : Q.natDegree ≤ m := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [hQ_coeff j]
    have : ¬ j < m + 1 := by omega
    simp [this]
  have hroot : ∀ i : Fin n, Q.eval (p i) = 0 := by
    intro i
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [telescoping_esymmOn_eval p i m]
    have hd_eq : d = m + 1 := by omega
    have hpd := hsing i
    rw [← esymmOn_univ d, hd_eq, pderiv_esymmOn_of_mem (Finset.mem_univ i) m] at hpd
    exact hpd
  have hsub : Finset.univ.image p ⊆ Q.roots.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
    exact hroot i
  calc (Finset.univ.image p).card
      ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ m := hQ_deg

/-! ## Section 3: Generic Subspace Avoidance & Homogeneous Common Zero Theorem -/

/-- Every algebraically closed field is infinite. -/
theorem infinite_of_isAlgClosed (K : Type) [Field K] [IsAlgClosed K] : Infinite K := by
  classical
  refine Infinite.of_not_fintype fun hfin => ?_
  let P : Polynomial K := 1 + ∏ a : K, (Polynomial.X - Polynomial.C a)
  have hdeg_prod : (∏ a : K, (Polynomial.X - Polynomial.C a)).natDegree = Fintype.card K := by
    have hmon : ∀ s : Finset K, (∏ a ∈ s, (Polynomial.X - Polynomial.C a)).Monic := fun s =>
      Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a
    have hdeg_s : ∀ s : Finset K, (∏ a ∈ s, (Polynomial.X - Polynomial.C a)).natDegree = s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          rw [(Polynomial.monic_X_sub_C a).natDegree_mul (hmon s),
            Polynomial.natDegree_X_sub_C, ih, Nat.add_comm]
    simp [hdeg_s Finset.univ]
  have hcard_pos : 0 < Fintype.card K := Fintype.card_pos
  have hP_deg : P.natDegree ≠ 0 := by
    have hlt : (1 : Polynomial K).natDegree < (∏ a : K, (Polynomial.X - Polynomial.C a)).natDegree := by
      simp [hdeg_prod, hcard_pos]
    have hEq := Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt
    change P.natDegree = _ at hEq
    rw [hEq, hdeg_prod]
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
    intro hdeg
    have h0 : P.natDegree = 0 := by rw [Polynomial.natDegree, hdeg]; rfl
    exact hP_deg h0)
  have hprod0 : (∏ a : K, (Polynomial.X - Polynomial.C a)).eval r = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
  have h10 : (1 : K) = 0 := by
    have := hr
    simp only [P, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_one, hprod0,
      add_zero] at this
    exact this
  exact one_ne_zero h10

/-- Over an infinite field `K`, a finite collection of proper submodules of a `K`-vector space `V`
cannot cover `V`. -/
theorem exists_notMem_finset_submodules {K V : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] (S : Finset (Submodule K V)) (hprop : ∀ W ∈ S, W ≠ ⊤) :
    ∃ v : V, ∀ W ∈ S, v ∉ W := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => nomatch h⟩
  | insert W₀ S hW₀ ih =>
      have hpropS : ∀ W ∈ S, W ≠ ⊤ := fun W hW => hprop W (Finset.mem_insert_of_mem hW)
      obtain ⟨u, hu⟩ := ih hpropS
      have hW₀_ne : W₀ ≠ ⊤ := hprop W₀ (Finset.mem_insert_self W₀ S)
      by_cases hu0 : u ∉ W₀
      · refine ⟨u, fun W hW => ?_⟩
        rcases Finset.mem_insert.mp hW with rfl | hWS
        · exact hu0
        · exact hu W hWS
      · push Not at hu0
        have hexw : ∃ w : V, w ∉ W₀ := by
          by_contra hall
          push Not at hall
          exact hW₀_ne (Submodule.eq_top_iff'.mpr hall)
        obtain ⟨w, hw⟩ := hexw
        -- For every `W ∈ S`, at most one scalar `t : K` has `u + t • w ∈ W` (since `u ∉ W`).
        have hbad_unique : ∀ W ∈ S, ∀ t₁ t₂ : K,
            u + t₁ • w ∈ W → u + t₂ • w ∈ W → t₁ = t₂ := by
          intro W hW t₁ t₂ h1 h2
          by_contra hne
          have hsub : (t₁ - t₂) • w ∈ W := by
            have := W.sub_mem h1 h2
            simpa [sub_smul] using this
          have hwW : w ∈ W := by
            have hinv := W.smul_mem (t₁ - t₂)⁻¹ hsub
            rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hinv
          have huW : u ∈ W := by
            have := W.sub_mem h1 (W.smul_mem t₁ hwW)
            simpa using this
          exact hu W hW huW
        -- Collect the bad scalar (if any) for each `W ∈ S` into a `Finset K`, plus `0`.
        let badSet : Finset K :=
          insert 0 (S.biUnion fun W =>
            if h : ∃ t : K, u + t • w ∈ W then {Classical.choose h} else ∅)
        obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset badSet
        have ht0 : t ≠ 0 := fun h0 => ht (h0 ▸ Finset.mem_insert_self 0 _)
        refine ⟨u + t • w, fun W hW => ?_⟩
        rcases Finset.mem_insert.mp hW with rfl | hWS
        · intro hmem
          have htw : t • w ∈ W := by
            have := W.sub_mem hmem hu0
            simpa using this
          have hw0 : w ∈ W := by
            have hinv := W.smul_mem t⁻¹ htw
            rwa [smul_smul, inv_mul_cancel₀ ht0, one_smul] at hinv
          exact hw hw0
        · intro hmem
          have hex : ∃ t' : K, u + t' • w ∈ W := ⟨t, hmem⟩
          have hchoose : u + (Classical.choose hex) • w ∈ W := Classical.choose_spec hex
          have hteq : t = Classical.choose hex := hbad_unique W hWS t (Classical.choose hex) hmem hchoose
          apply ht
          refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨W, hWS, ?_⟩)
          simp [hex, hteq]

/-- Color-partition linear map `u ↦ fun i => u (c i)` for `c : Fin n → Fin k`. -/
private def colorLinearMap (K : Type) [Field K] {n k : Nat} (c : Fin n → Fin k) :
    (Fin k → K) →ₗ[K] (Fin n → K) where
  toFun u i := u (c i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every vector `p : Fin n → K` with at most `k` distinct coordinate values (`1 ≤ k`) lies in
the range of `colorLinearMap K c` for some `c : Fin n → Fin k`. -/
private theorem mem_range_colorLinearMap_of_card_le {K : Type} [Field K] [DecidableEq K]
    {n k : Nat} (_hk : 1 ≤ k)
    (p : Fin n → K) (hcard : (Finset.univ.image p).card ≤ k) :
    ∃ c : Fin n → Fin k, p ∈ LinearMap.range (colorLinearMap K c) := by
  classical
  let l : List K := (Finset.univ.image p).toList
  have hl_len : l.length ≤ k := by simpa [l] using hcard
  let u : Fin k → K := fun j => l.getD j.val 0
  have hmem : ∀ i : Fin n, ∃ j : Fin k, u j = p i := by
    intro i
    have hi : p i ∈ l := Finset.mem_toList.mpr (Finset.mem_image_of_mem p (Finset.mem_univ i))
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hi
    refine ⟨⟨idx, lt_of_lt_of_le hidx hl_len⟩, ?_⟩
    simp [u, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, hget]
  choose c hc using hmem
  refine ⟨c, u, ?_⟩
  funext i
  exact hc i

/-- **Generic Avoiding Subspace Construction (`exists_avoiding_subspace`):**
Over every infinite field `K` and `2 ≤ d ≤ n`, there exists a linear map
`T : (Fin (n - d + 1) → K) →ₗ[K] (Fin n → K)` such that every nonzero `y : Fin (n - d + 1) → K`
maps to a vector `T y` with at least `d` distinct coordinate values. -/
theorem exists_avoiding_subspace {K : Type} [Field K] [DecidableEq K] [Infinite K] {n d : Nat}
    (hd : 2 ≤ d) (hdn : d ≤ n) :
    ∃ T : (Fin (n - d + 1) → K) →ₗ[K] (Fin n → K),
      ∀ y : Fin (n - d + 1) → K, y ≠ 0 → d ≤ (Finset.univ.image (T y)).card := by
  classical
  let k : Nat := d - 1
  have hk : 1 ≤ k := by omega
  let W : (Fin n → Fin k) → Submodule K (Fin n → K) := fun c => LinearMap.range (colorLinearMap K c)
  have hW_rank : ∀ c : Fin n → Fin k, Module.finrank K (W c) ≤ k := fun c => by
    calc Module.finrank K (W c)
        ≤ Module.finrank K (Fin k → K) := LinearMap.finrank_range_le _
      _ = k := by simp
  have hstep : ∀ s : Nat, s ≤ n - d + 1 →
      ∃ L : Submodule K (Fin n → K),
        Module.finrank K L = s ∧ ∀ c : Fin n → Fin k, L ⊓ W c = ⊥ := by
    intro s
    induction s with
    | zero =>
        intro _
        exact ⟨⊥, by simp, fun c => bot_inf_eq _⟩
    | succ s ih =>
        intro hs
        obtain ⟨L, hLrank, hLdisj⟩ := ih (by omega)
        let S : Finset (Submodule K (Fin n → K)) := Finset.univ.image fun c => L ⊔ W c
        have hprop : ∀ U ∈ S, U ≠ ⊤ := by
          intro U hU
          obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hU
          intro htop
          have hfin_top : Module.finrank K ↥(L ⊔ W c) = n := by
            rw [htop, finrank_top]
            simp
          have hle := Submodule.finrank_sup_add_finrank_inf_eq L (W c)
          have hWc := hW_rank c
          omega
        obtain ⟨v, hv⟩ := exists_notMem_finset_submodules S hprop
        have hv_all : ∀ c : Fin n → Fin k, v ∉ L ⊔ W c := fun c =>
          hv (L ⊔ W c) (Finset.mem_image_of_mem _ (Finset.mem_univ c))
        let c0 : Fin n → Fin k := fun _ => ⟨0, by omega⟩
        have hv_notL : v ∉ L := fun hmem => hv_all c0 (Submodule.mem_sup_left hmem)
        let L' : Submodule K (Fin n → K) := L ⊔ Submodule.span K {v}
        have hL'_inf : L ⊓ Submodule.span K {v} = ⊥ := by
          rw [eq_bot_iff]
          intro x ⟨hxL, hxv⟩
          obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hxv
          by_cases hα : α = 0
          · simp [hα]
          · exfalso
            have hvL : v ∈ L := by
              have := L.smul_mem α⁻¹ hxL
              rwa [smul_smul, inv_mul_cancel₀ hα, one_smul] at this
            exact hv_notL hvL
        have hv_ne0 : v ≠ 0 := fun h0 => hv_notL (h0 ▸ L.zero_mem)
        have hspan_rank : Module.finrank K (Submodule.span K {v}) = 1 :=
          finrank_span_singleton hv_ne0
        have hL'_rank : Module.finrank K L' = s + 1 := by
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq L (Submodule.span K {v})
          rw [hL'_inf, finrank_bot, add_zero, hLrank, hspan_rank] at hsum
          exact hsum
        refine ⟨L', hL'_rank, fun c => ?_⟩
        rw [eq_bot_iff]
        intro x ⟨hxL', hxW⟩
        obtain ⟨l, hl, y, hy, rfl⟩ := Submodule.mem_sup.mp hxL'
        obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hy
        by_cases hα : α = 0
        · simp only [hα, zero_smul, add_zero] at hxW ⊢
          have : l ∈ L ⊓ W c := ⟨hl, hxW⟩
          rw [hLdisj c] at this
          exact this
        · exfalso
          have hαv : α • v ∈ L ⊔ W c := by
            have hmem : (l + α • v) - l ∈ L ⊔ W c :=
              (L ⊔ W c).sub_mem (Submodule.mem_sup_right hxW) (Submodule.mem_sup_left hl)
            simpa using hmem
          have hvLW : v ∈ L ⊔ W c := by
            have := (L ⊔ W c).smul_mem α⁻¹ hαv
            rwa [smul_smul, inv_mul_cancel₀ hα, one_smul] at this
          exact hv_all c hvLW
  obtain ⟨L, hLrank, hLdisj⟩ := hstep (n - d + 1) (Nat.le_refl _)
  let b : Module.Basis (Fin (n - d + 1)) K L := Module.finBasisOfFinrankEq K L hLrank
  let T : (Fin (n - d + 1) → K) →ₗ[K] (Fin n → K) := L.subtype.comp b.equivFun.symm.toLinearMap
  refine ⟨T, fun y hy => ?_⟩
  have hTy_ne : T y ≠ 0 := by
    intro h0
    have hsub : b.equivFun.symm y = 0 := Subtype.ext h0
    have hy0 : y = 0 := by
      have h1 := congrArg b.equivFun hsub
      rw [LinearEquiv.apply_symm_apply, map_zero] at h1
      exact h1
    exact hy hy0
  have hTy_mem : T y ∈ L := (b.equivFun.symm y).2
  by_contra hlt
  have hle : (Finset.univ.image (T y)).card ≤ k := by omega
  obtain ⟨c, hc⟩ := mem_range_colorLinearMap_of_card_le hk (T y) hle
  have hbot : T y ∈ L ⊓ W c := ⟨hTy_mem, hc⟩
  rw [hLdisj c] at hbot
  exact hTy_ne hbot

/-- **Homogeneous Common Zero Theorem (`exists_nonzero_common_zero_of_lt`):**
Over any algebraically closed field `[Field K] [IsAlgClosed K]`, any `m < M` polynomials
`F : Fin m → MvPolynomial (Fin M) K` vanishing at the origin (`∀ j, eval 0 (F j) = 0`) admit a
**nonzero** common zero `y : Fin M → K` (`y ≠ 0` and `∀ j, eval y (F j) = 0`).

Proved via Krull's height theorem (`Ideal.height_le_card_of_mem_minimalPrimes_span_finset`), an
explicit `M`-step strict chain of coordinate-vanishing prime ideals below the origin maximal ideal,
and Hilbert's Nullstellensatz (`MvPolynomial.IsPrime.vanishingIdeal_zeroLocus`). -/
theorem exists_nonzero_common_zero_of_lt {K : Type} [Field K] [IsAlgClosed K] {m M : Nat}
    (hmM : m < M) (F : Fin m → MvPolynomial (Fin M) K)
    (hzero : ∀ j : Fin m, MvPolynomial.eval 0 (F j) = 0) :
    ∃ y : Fin M → K, y ≠ 0 ∧ ∀ j : Fin m, MvPolynomial.eval y (F j) = 0 := by
  classical
  let R := MvPolynomial (Fin M) K
  let m₀ : Ideal R := MvPolynomial.vanishingIdeal K ({0} : Set (Fin M → K))
  have hm₀_prime : m₀.IsPrime := inferInstance
  let S : Finset R := Finset.univ.image F
  let I : Ideal R := Ideal.span (S : Set R)
  have hI_le : I ≤ m₀ := by
    rw [Ideal.span_le]
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    change F j ∈ MvPolynomial.vanishingIdeal K ({0} : Set (Fin M → K))
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    simpa [MvPolynomial.aeval_eq_eval₂Hom] using hzero j
  obtain ⟨P, hPmin, hPle⟩ := Ideal.exists_minimalPrimes_le hI_le
  have : P.IsPrime := hPmin.1.1
  have hP_height : P.height ≤ (m : ℕ∞) := by
    have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hPmin
    have hcard : S.card ≤ m := by
      calc S.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := Fintype.card_fin m
    exact h1.trans (by exact_mod_cast hcard)
  -- Explicit `M`-step strict chain of prime ideals `Q 0 < Q 1 < ... < Q M = m₀`.
  let projHom : Fin (M + 1) → R →+* R := fun r =>
    MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin M => if i.val < r.val then 0 else MvPolynomial.X i)
  let Q : Fin (M + 1) → PrimeSpectrum R := fun r =>
    ⟨RingHom.ker (projHom r), RingHom.ker_isPrime (projHom r)⟩
  have hQ_strict : StrictMono Q := by
    intro a b hab
    change RingHom.ker (projHom a) < RingHom.ker (projHom b)
    rw [lt_iff_le_and_ne]
    constructor
    · intro p hp
      rw [RingHom.mem_ker] at hp ⊢
      have hfactor : projHom b = (projHom b).comp (projHom a) := by
        apply MvPolynomial.ringHom_ext
        · intro c
          dsimp only [projHom, RingHom.coe_comp, Function.comp_apply]
          rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
        · intro i
          dsimp only [projHom, RingHom.coe_comp, Function.comp_apply]
          rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
          by_cases hia : i.val < a.val
          · have hib : i.val < b.val := lt_trans hia hab
            simp [hia, hib]
          · simp only [hia, ↓reduceIte]
            rw [MvPolynomial.eval₂Hom_X']
      rw [hfactor, RingHom.coe_comp, Function.comp_apply, hp, map_zero]
    · intro heq
      have haM : a.val < M := Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)
      let ia : Fin M := ⟨a.val, haM⟩
      have hmem_b : (MvPolynomial.X ia : R) ∈ RingHom.ker (projHom b) := by
        rw [RingHom.mem_ker]
        dsimp only [projHom]
        rw [MvPolynomial.eval₂Hom_X']
        simp [ia, hab]
      have hmem_a : (MvPolynomial.X ia : R) ∈ RingHom.ker (projHom a) := heq ▸ hmem_b
      rw [RingHom.mem_ker] at hmem_a
      dsimp only [projHom] at hmem_a
      rw [MvPolynomial.eval₂Hom_X'] at hmem_a
      have hnot : ¬ ia.val < a.val := Nat.lt_irrefl _
      simp only [hnot, ↓reduceIte] at hmem_a
      exact MvPolynomial.X_ne_zero ia hmem_a
  have hQ_last : (Q ⟨M, Nat.lt_succ_self M⟩).asIdeal = m₀ := by
    ext p
    change p ∈ RingHom.ker (projHom ⟨M, Nat.lt_succ_self M⟩) ↔
      p ∈ MvPolynomial.vanishingIdeal K ({0} : Set (Fin M → K))
    rw [RingHom.mem_ker, MvPolynomial.mem_vanishingIdeal_singleton_iff]
    have hcomp : projHom ⟨M, Nat.lt_succ_self M⟩ =
        (MvPolynomial.C (σ := Fin M) (R := K)).comp (MvPolynomial.eval (0 : Fin M → K)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; dsimp only [projHom, RingHom.coe_comp, Function.comp_apply]; simp
      · intro i
        dsimp only [projHom, RingHom.coe_comp, Function.comp_apply]
        rw [MvPolynomial.eval₂Hom_X']
        simp [i.isLt]
    rw [hcomp, RingHom.coe_comp, Function.comp_apply, MvPolynomial.C_eq_zero]
    simp [MvPolynomial.aeval_eq_eval₂Hom]
  let chain : LTSeries (PrimeSpectrum R) :=
    { length := M
      toFun := Q
      step := fun i => hQ_strict (Fin.castSucc_lt_succ (i := i)) }
  have hm₀_height : (M : ℕ∞) ≤ m₀.height := by
    have h1 : (chain.length : ℕ∞) ≤ Order.height chain.last := Order.length_le_height_last
    have hlast_eq : chain.last = ⟨m₀, hm₀_prime⟩ := PrimeSpectrum.ext hQ_last
    rw [hlast_eq, ← PrimeSpectrum.height_eq_orderHeight] at h1
    exact h1
  have hP_ne_m₀ : P ≠ m₀ := by
    intro heq
    subst heq
    have hlt : (m : ℕ∞) < (M : ℕ∞) := by exact_mod_cast hmM
    exact not_le_of_gt hlt (hm₀_height.trans hP_height)
  have hP_lt_m₀ : P < m₀ := lt_of_le_of_ne hPle hP_ne_m₀
  obtain ⟨q, hqm₀, hqP⟩ := SetLike.exists_of_lt hP_lt_m₀
  have hnull : MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K P) = P :=
    MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P
  rw [← hnull, MvPolynomial.mem_vanishingIdeal_iff] at hqP
  push Not at hqP
  obtain ⟨y, hyP, hyq⟩ := hqP
  refine ⟨y, ?_, fun j => ?_⟩
  · intro hy0
    subst hy0
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff] at hqm₀
    exact hyq hqm₀
  · have hjP : F j ∈ P := hPmin.1.2 (Ideal.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem F (Finset.mem_univ j))))
    have h0 := hyP (F j) hjP
    simpa [MvPolynomial.aeval_eq_eval₂Hom] using h0

/-! ## Section 4: Unifying Bilinear-Decomposition & Hrubeš–Yehudayoff Lower Bound -/

/- Pullback of a multivariate polynomial along a linear map `T : (Fin M → K) →ₗ[K] (Fin n → K)`. -/
private noncomputable def pullbackLinear {K : Type} [Field K] {n M : Nat}
    (T : (Fin M → K) →ₗ[K] (Fin n → K)) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin M) K :=
  MvPolynomial.aeval fun i : Fin n =>
    ∑ b : Fin M, MvPolynomial.C (T (Pi.single b 1) i) * MvPolynomial.X b

/-- Evaluation commutes with `pullbackLinear T`. -/
private theorem eval_pullbackLinear {K : Type} [Field K] {n M : Nat}
    (T : (Fin M → K) →ₗ[K] (Fin n → K)) (y : Fin M → K) (f : MvPolynomial (Fin n) K) :
    MvPolynomial.eval y (pullbackLinear T f) = MvPolynomial.eval (T y) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [pullbackLinear]
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ihp =>
      rw [map_mul, map_mul, ihp, map_mul]
      simp only [pullbackLinear, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X]
      congr 1
      have hy : y = ∑ b : Fin M, y b • Pi.single b (1 : K) := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hy, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- A homogeneous polynomial of positive degree evaluates to `0` at the origin `0`. -/
private theorem eval_zero_of_isHomogeneous_pos {K : Type} [CommSemiring K] {n d : Nat}
    (hd : 1 ≤ d) {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) :
    MvPolynomial.eval (0 : Fin n → K) f = 0 := by
  rw [MvPolynomial.eval_zero]
  change f.coeff 0 = 0
  by_contra hne
  have hdeg := hf hne
  simp only [Finsupp.weight_apply, Finsupp.sum_zero_index] at hdeg
  omega

/-- Ring homomorphisms `MvPolynomial.map φ` preserve homogeneity of degree `d`. -/
private theorem isHomogeneous_map {F K : Type} [CommSemiring F] [CommSemiring K] {n d : Nat}
    (φ : F →+* K) {f : MvPolynomial (Fin n) F} (hf : f.IsHomogeneous d) :
    (MvPolynomial.map φ f).IsHomogeneous d := by
  intro μ hμ
  rw [MvPolynomial.coeff_map] at hμ
  have hne : f.coeff μ ≠ 0 := fun h0 => hμ (by simp [h0])
  exact hf hne

/-- `MvPolynomial.map φ` sends `MvPolynomial.esymm (Fin n) F d` to `MvPolynomial.esymm (Fin n) K d`. -/
private theorem map_esymm {F K : Type} [CommSemiring F] [CommSemiring K] (φ : F →+* K) (n d : Nat) :
    MvPolynomial.map φ (MvPolynomial.esymm (Fin n) F d) = MvPolynomial.esymm (Fin n) K d := by
  rw [← esymmOn_univ d, ← esymmOn_univ d]
  unfold esymmOn
  simp [map_sum, map_prod]

/-- **Unifying Bilinear-Decomposition Lower Bound for `ESym_{n, d}` (`bilinear_decomp_esym_lb`):**
Over **every** field `[Field F]` of **any** characteristic, for all `2 ≤ d ≤ n`, if
`MvPolynomial.esymm (Fin n) F d = ∑_{j=1}^r g_j · h_j` where every `g_j` is homogeneous of degree
`1 ≤ deg(g_j) < d` and `h_j` is homogeneous of complementary degree `d - deg(g_j)`, then:
**`n - d + 1 ≤ 2 * r`**. -/
theorem bilinear_decomp_esym_lb {F : Type} [Field F] {n d : Nat} (hd : 2 ≤ d) (hdn : d ≤ n)
    (L : List (HomogBilinearTerm F n d))
    (heq : MvPolynomial.esymm (Fin n) F d = (L.map HomogBilinearTerm.eval).sum)
    (hwin : ∀ T ∈ L, 1 ≤ T.gDeg ∧ T.gDeg < d) :
    n - d + 1 ≤ 2 * L.length := by
  classical
  by_contra hlt
  have h2r : 2 * L.length < n - d + 1 := Nat.lt_of_not_ge hlt
  let K := AlgebraicClosure F
  have : Infinite K := infinite_of_isAlgClosed K
  let φ : F →+* K := algebraMap F K
  let r : Nat := L.length
  let gK : Fin r → MvPolynomial (Fin n) K := fun j => MvPolynomial.map φ (L.get j).g
  let hK : Fin r → MvPolynomial (Fin n) K := fun j => MvPolynomial.map φ (L.get j).h
  have hsumK : MvPolynomial.esymm (Fin n) K d = ∑ j : Fin r, gK j * hK j := by
    have hmap := congrArg (MvPolynomial.map φ) heq
    rw [map_esymm] at hmap
    rw [hmap, map_list_sum, List.map_map]
    rw [Fin.sum_univ_def]
    have hlist : (L.map (MvPolynomial.map φ ∘ HomogBilinearTerm.eval)) =
        ((List.finRange r).map fun j : Fin r => gK j * hK j) := by
      refine List.ext_getElem (by simp [r]) fun i hi₁ hi₂ => ?_
      simp [gK, hK, HomogBilinearTerm.eval, List.get_eq_getElem]
    rw [hlist]
  obtain ⟨Tlin, hTlin⟩ := exists_avoiding_subspace (K := K) hd hdn
  -- Pack the `2 * r` pulled-back homogeneous polynomials `Tlin*(gK j)` and `Tlin*(hK j)`
  let polys : Fin (2 * r) → MvPolynomial (Fin (n - d + 1)) K := fun idx =>
    if h : idx.val < r then
      pullbackLinear Tlin (gK ⟨idx.val, h⟩)
    else
      pullbackLinear Tlin (hK ⟨idx.val - r, by omega⟩)
  have hpolys_zero : ∀ idx : Fin (2 * r), MvPolynomial.eval 0 (polys idx) = 0 := by
    intro idx
    simp only [polys]
    split_ifs with h
    · rw [eval_pullbackLinear, map_zero]
      have hT := hwin (L.get ⟨idx.val, h⟩) (List.get_mem L _)
      exact eval_zero_of_isHomogeneous_pos hT.1
        (isHomogeneous_map φ (L.get ⟨idx.val, h⟩).g_homog)
    · rw [eval_pullbackLinear, map_zero]
      let j : Fin r := ⟨idx.val - r, by omega⟩
      have hT := hwin (L.get j) (List.get_mem L j)
      exact eval_zero_of_isHomogeneous_pos (Nat.sub_pos_of_lt hT.2)
        (isHomogeneous_map φ (L.get j).h_homog)
  obtain ⟨y, hy_ne, hy_zero⟩ := exists_nonzero_common_zero_of_lt h2r polys hpolys_zero
  let p : Fin n → K := Tlin y
  have hg_zero : ∀ j : Fin r, MvPolynomial.eval p (gK j) = 0 := fun j => by
    have h := hy_zero ⟨j.val, by omega⟩
    simp only [polys, j.isLt, ↓reduceDIte] at h
    rwa [eval_pullbackLinear] at h
  have hh_zero : ∀ j : Fin r, MvPolynomial.eval p (hK j) = 0 := fun j => by
    have h := hy_zero ⟨r + j.val, by omega⟩
    have hnot : ¬ r + j.val < r := by omega
    have hsub : r + j.val - r = j.val := by omega
    simp only [polys, hnot, ↓reduceDIte] at h
    have heq' : (⟨r + j.val - r, by omega⟩ : Fin r) = j := Fin.ext hsub
    rw [heq', eval_pullbackLinear] at h
    exact h
  have hsing : ∀ i : Fin n,
      MvPolynomial.eval p (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) K d)) = 0 := by
    intro i
    rw [hsumK, map_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      hg_zero j, hh_zero j]
    simp
  have hcard_le := esym_singular_locus_card_le (by omega : 1 ≤ d) p hsing
  have hcard_ge : d ≤ (Finset.univ.image p).card := hTlin y hy_ne
  omega

/-- **Hrubeš–Yehudayoff Homogeneous Formula Lower Bound for `ESym_{n, d}`
(`hy_esym_homog_formula_lb`):**
Over **every** field `[Field F]` of **any** characteristic and all `2 ≤ d ≤ n`, every syntactic
homogeneous arithmetic formula `Φ : HomogFormula F n d` computing `MvPolynomial.esymm (Fin n) F d`
satisfies:
**`(n - d + 1) * (d / 2) ≤ 2 * Φ.leafSize`** (and hence `(n - d + 1) * (d / 2) ≤ 2 * Φ.gateSize`). -/
theorem hy_esym_homog_formula_lb {F : Type} [Field F] {n d : Nat} (hd : 2 ≤ d) (hdn : d ≤ n)
    (Φ : HomogFormula F n d) (hΦ : Φ.eval = MvPolynomial.esymm (Fin n) F d) :
    (n - d + 1) * (d / 2) ≤ 2 * Φ.leafSize ∧ (n - d + 1) * (d / 2) ≤ 2 * Φ.gateSize := by
  obtain ⟨L, hmul, _, hsum, hwin⟩ := hy_homog_formula_half_decomp hd Φ
  have hlb := bilinear_decomp_esym_lb hd hdn L (hΦ.symm.trans hsum)
    (fun T hT => ⟨(hwin T hT).1, (hwin T hT).2.1⟩)
  have hleaf : (n - d + 1) * (d / 2) ≤ 2 * Φ.leafSize := by
    calc (n - d + 1) * (d / 2)
        ≤ (2 * L.length) * (d / 2) := Nat.mul_le_mul_right _ hlb
      _ = 2 * (L.length * (d / 2)) := by ring
      _ ≤ 2 * Φ.leafSize := Nat.mul_le_mul_left 2 hmul
  exact ⟨hleaf, hleaf.trans (Nat.mul_le_mul_left 2 Φ.leafSize_le_gateSize)⟩

/-- **Quadratic `Ω(d²)` = `Ω(n²)` Homogeneous Formula Lower Bound at `n = 2 * d`
(`hy_esym_half_deg_quadratic_lb`):**
Over **every** field `[Field F]` and every `d ≥ 2`, every syntactic homogeneous formula
`Φ : HomogFormula F (2 * d) d` computing `MvPolynomial.esymm (Fin (2 * d)) F d` satisfies
`(d + 1) * (d / 2) ≤ 2 * Φ.leafSize` (in particular, `d ^ 2 ≤ 8 * Φ.leafSize`). -/
theorem hy_esym_half_deg_quadratic_lb {F : Type} [Field F] {d : Nat} (hd : 2 ≤ d)
    (Φ : HomogFormula F (2 * d) d) (hΦ : Φ.eval = MvPolynomial.esymm (Fin (2 * d)) F d) :
    (d + 1) * (d / 2) ≤ 2 * Φ.leafSize ∧ d * d ≤ 8 * Φ.leafSize := by
  have h := (hy_esym_homog_formula_lb hd (by omega : d ≤ 2 * d) Φ hΦ).1
  have hsub : 2 * d - d + 1 = d + 1 := by omega
  rw [hsub] at h
  refine ⟨h, ?_⟩
  have hhalf : d ≤ 2 * (d / 2) + 1 := by omega
  have hsq : d * d ≤ 4 * ((d + 1) * (d / 2)) := by nlinarith
  omega

/-- Unindexed `HomogAlgFormula` wrapper for `hy_esym_homog_formula_lb`. -/
theorem hy_esym_homogAlgFormula_lb {F : Type} [Field F] {n d : Nat} (hd : 2 ≤ d) (hdn : d ≤ n)
    (Φ : HomogAlgFormula F n) (hdeg : Φ.fdeg = d)
    (hΦ : Φ.eval = MvPolynomial.esymm (Fin n) F d) :
    (n - d + 1) * (d / 2) ≤ 2 * Φ.size := by
  rcases Φ with ⟨fdeg, tree⟩
  dsimp only [HomogAlgFormula.size, HomogAlgFormula.eval] at hdeg hΦ ⊢
  subst hdeg
  exact (hy_esym_homog_formula_lb hd hdn tree hΦ).1

/-! ## Section 5: Shpilka–Wigderson (2001) `Ω(d · (n - d))` Non-Homogeneous `ΣΠΣ` Lower Bound -/

/-- Total number of linear-form factors (product-gate input wires) across all product gates of a
`SigmaPiSigma F n` circuit. -/
def sigmaPiSigmaTotalFactors {F : Type} {n : Nat} (C : SigmaPiSigma F n) : Nat :=
  (C.gates.map fun G => G.factors.length).sum

/-- `sigmaPiSigmaTotalFactors C ≤ sigmaPiSigmaGateCount C`. -/
theorem sigmaPiSigmaTotalFactors_le_gateCount {F : Type} {n : Nat} (C : SigmaPiSigma F n) :
    sigmaPiSigmaTotalFactors C ≤ sigmaPiSigmaGateCount C := by
  simp only [sigmaPiSigmaTotalFactors, sigmaPiSigmaGateCount]
  omega

/-- Pointwise evaluation of a `LinearForm K n` at `x : Fin n → K`. -/
private def linearFormEval {K : Type} [CommSemiring K] {n : Nat}
    (L : LinearForm K n) (x : Fin n → K) : K :=
  L.const + ∑ i : Fin n, L.coeffs i * x i

/-- Evaluating `L.toMvPoly` at `x` equals `linearFormEval L x`. -/
private theorem eval_linearForm_toMvPoly {K : Type} [CommSemiring K] {n : Nat}
    (L : LinearForm K n) (x : Fin n → K) :
    MvPolynomial.eval x L.toMvPoly = linearFormEval L x := by
  simp [LinearForm.toMvPoly, linearFormEval, map_add, map_sum, map_mul]

/-- Homogeneous linear functional part of a `LinearForm K n`. -/
private def linearFormHomog {K : Type} [Field K] {n : Nat} (L : LinearForm K n) :
    (Fin n → K) →ₗ[K] K where
  toFun v := ∑ i : Fin n, L.coeffs i * v i
  map_add' u v := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- Affine-restriction killing lemma for a list of `Depth3ProdGate K n`:
returns a nonempty affine subspace `p₀ + V` of codimension `≤ gs.length` on which every gate in
`gs` is constant (either identically `0` because one factor vanishes identically, or constant
because every factor has trivial linear part on `V`). -/
private theorem affine_kill_gates {K : Type} [Field K] {n : Nat} :
    ∀ (gs : List (Depth3ProdGate K n)),
      ∃ (p₀ : Fin n → K) (V : Submodule K (Fin n → K)),
        n - gs.length ≤ Module.finrank K V ∧
        ∀ G ∈ gs,
          (∃ L ∈ G.factors, ∀ v ∈ V, linearFormEval L (p₀ + v) = 0) ∨
          (∀ L ∈ G.factors, ∀ v ∈ V, linearFormHomog L v = 0)
  | [] => ⟨0, ⊤, by simp, fun _ h => nomatch h⟩
  | G :: tl => by
      classical
      obtain ⟨p₀, V, hrank, htl⟩ := affine_kill_gates tl
      by_cases hex : ∃ L ∈ G.factors, ∃ v₀ ∈ V, linearFormHomog L v₀ ≠ 0
      · obtain ⟨L, hLG, v₀, hv₀V, hne⟩ := hex
        let φ : V →ₗ[K] K := (linearFormHomog L).comp V.subtype
        let V' : Submodule K (Fin n → K) := Submodule.map V.subtype (LinearMap.ker φ)
        let α : K := linearFormEval L p₀ / linearFormHomog L v₀
        let p₀' : Fin n → K := p₀ - α • v₀
        have hV'_le : V' ≤ V := by
          intro x hx
          obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hx
          exact y.2
        have hV'_rank : Module.finrank K V ≤ Module.finrank K V' + 1 := by
          have hker_eq : Module.finrank K V' = Module.finrank K (LinearMap.ker φ) :=
            LinearEquiv.finrank_eq (Submodule.equivMapOfInjective V.subtype
              (Submodule.injective_subtype V) (LinearMap.ker φ)).symm
          have hrt := LinearMap.finrank_range_add_finrank_ker φ
          have hrg_le : Module.finrank K (LinearMap.range φ) ≤ 1 := by
            simpa using Submodule.finrank_le (LinearMap.range φ)
          omega
        have hp_shift : ∀ v ∈ V', p₀' + v = p₀ + (v - α • v₀) ∧ v - α • v₀ ∈ V := by
          intro v hv
          refine ⟨by funext i; simp [p₀']; ring, V.sub_mem (hV'_le hv) (V.smul_mem α hv₀V)⟩
        refine ⟨p₀', V', by simp only [List.length_cons]; omega, fun H hH => ?_⟩
        rcases List.mem_cons.mp hH with rfl | hHtl
        · refine Or.inl ⟨L, hLG, fun v hv => ?_⟩
          obtain ⟨⟨u, huV⟩, hu_ker, rfl⟩ := Submodule.mem_map.mp hv
          have hu0 : linearFormHomog L u = 0 := hu_ker
          have hlin : linearFormEval L (p₀' + u) =
              linearFormEval L p₀ - α * linearFormHomog L v₀ + linearFormHomog L u := by
            simp only [linearFormEval, linearFormHomog, LinearMap.coe_mk, AddHom.coe_mk, p₀',
              Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            have : (∑ i : Fin n, L.coeffs i * (p₀ i - α * v₀ i + u i)) =
                (∑ i : Fin n, L.coeffs i * p₀ i) - α * (∑ i : Fin n, L.coeffs i * v₀ i) +
                (∑ i : Fin n, L.coeffs i * u i) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [this]
            ring
          change linearFormEval L (p₀' + u) = 0
          rw [hlin, hu0, add_zero]
          dsimp only [α]
          rw [div_mul_cancel₀ _ hne, sub_self]
        · rcases htl H hHtl with ⟨M, hMH, hM0⟩ | hMconst
          · refine Or.inl ⟨M, hMH, fun v hv => ?_⟩
            have ⟨heq, hmem⟩ := hp_shift v hv
            rw [heq]
            exact hM0 _ hmem
          · exact Or.inr fun M hMH v hv => hMconst M hMH v (hV'_le hv)
      · push Not at hex
        refine ⟨p₀, V, by simp only [List.length_cons]; omega, fun H hH => ?_⟩
        rcases List.mem_cons.mp hH with rfl | hHtl
        · exact Or.inr hex
        · exact htl H hHtl

/- Line restriction of `f : MvPolynomial (Fin n) K` along `T ↦ p₀ + T • v`. -/
private noncomputable def lineRestrict {K : Type} [CommSemiring K] {n : Nat}
    (p₀ v : Fin n → K) : MvPolynomial (Fin n) K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X)

private theorem coeff_mul_add_of_natDegree_le {K : Type} [CommSemiring K]
    {p q : Polynomial K} {a b : Nat} (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · intro ⟨x, y⟩ hxy hne
    have hsum : x + y = a + b := Finset.mem_antidiagonal.mp hxy
    have hcases : a < x ∨ b < y := by
      by_contra hle
      push Not at hle
      apply hne
      exact Prod.ext (by omega) (by omega)
    rcases hcases with hx | hy
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hx), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hy), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : a + b = a + b)) hnot

/-- For a homogeneous polynomial `f` of degree `d`, the `T^d` coefficient of `lineRestrict p₀ v f`
equals `MvPolynomial.eval v f`. -/
private theorem coeff_lineRestrict_of_isHomogeneous {K : Type} [CommSemiring K] {n d : Nat}
    (p₀ v : Fin n → K) {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) :
    (lineRestrict p₀ v f).coeff d = MvPolynomial.eval v f := by
  classical
  have hmono : ∀ (μ : Fin n →₀ Nat) (a : K), μ.sum (fun _ e => e) = d →
      (lineRestrict p₀ v (MvPolynomial.monomial μ a)).coeff d =
        MvPolynomial.eval v (MvPolynomial.monomial μ a) := by
    intro μ a hdeg
    have hprod_deg : ∀ s : Finset (Fin n),
        ((∏ i ∈ s, (Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X) ^ (μ i)).natDegree ≤
          ∑ i ∈ s, μ i) ∧
        ((∏ i ∈ s, (Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X) ^ (μ i)).coeff
          (∑ i ∈ s, μ i) = ∏ i ∈ s, (v i) ^ (μ i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
          have hpow : ∀ e : Nat,
              (((Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X) ^ e).natDegree ≤ e) ∧
              (((Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X) ^ e).coeff e =
                (v i) ^ e) := by
            intro e
            induction e with
            | zero => simp
            | succ e ihe =>
                rw [pow_succ, pow_succ]
                have hlin_deg : (Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 := by
                  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
                  exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
                have hlin_c1 : (Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X).coeff 1 = v i := by
                  rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
                  simp
                refine ⟨(Polynomial.natDegree_mul_le).trans (Nat.add_le_add ihe.1 hlin_deg), ?_⟩
                rw [coeff_mul_add_of_natDegree_le ihe.1 hlin_deg, ihe.2, hlin_c1]
          have h1 := hpow (μ i)
          refine ⟨(Polynomial.natDegree_mul_le).trans (Nat.add_le_add h1.1 ih.1), ?_⟩
          rw [coeff_mul_add_of_natDegree_le h1.1 ih.1, h1.2, ih.2]
    simp only [lineRestrict, MvPolynomial.eval₂Hom_monomial, Polynomial.coeff_C_mul,
      MvPolynomial.eval_monomial]
    have hsum : ∑ i ∈ μ.support, μ i = d := hdeg
    have hfin := (hprod_deg μ.support).2
    rw [hsum] at hfin
    change a * (∏ i ∈ μ.support, (Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X) ^ μ i).coeff d =
      a * ∏ i ∈ μ.support, (v i) ^ μ i
    rw [hfin]
  rw [f.as_sum, map_sum, Polynomial.finsetSum_coeff, map_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hdeg : μ.sum (fun _ e => e) = d := by
    have h := hf (MvPolynomial.mem_support_iff.mp hμ)
    simpa [Finsupp.weight_apply, smul_eq_mul] using h
  exact hmono μ (f.coeff μ) hdeg

/-- Line restriction of a `LinearForm K n` is linear in `T`:
`lineRestrict p₀ v L.toMvPoly = C (linearFormEval L p₀) + C (linearFormHomog L v) * X`. -/
private theorem lineRestrict_linearForm {K : Type} [Field K] {n : Nat}
    (p₀ v : Fin n → K) (L : LinearForm K n) :
    lineRestrict p₀ v L.toMvPoly =
      Polynomial.C (linearFormEval L p₀) + Polynomial.C (linearFormHomog L v) * Polynomial.X := by
  simp only [lineRestrict, LinearForm.toMvPoly, linearFormEval, linearFormHomog, LinearMap.coe_mk,
    AddHom.coe_mk, map_add, map_sum, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
  have hsum : (∑ i : Fin n, Polynomial.C (L.coeffs i) *
      (Polynomial.C (p₀ i) + Polynomial.C (v i) * Polynomial.X)) =
      (∑ i : Fin n, Polynomial.C (L.coeffs i) * Polynomial.C (p₀ i)) +
      (∑ i : Fin n, Polynomial.C (L.coeffs i) * Polynomial.C (v i)) * Polynomial.X := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  ring

/-- Lifting a `Depth3ProdGate` along a coefficient ring homomorphism `φ : F →+* K`. -/
private def mapProdGate {F K : Type} [CommSemiring F] [CommSemiring K] (φ : F →+* K) {n : Nat}
    (G : Depth3ProdGate F n) :
    Depth3ProdGate K n where
  coeff := φ G.coeff
  factors := G.factors.map fun L => ⟨φ L.const, fun i => φ (L.coeffs i)⟩

/-- `mapProdGate φ` commutes with `MvPolynomial.map φ`. -/
private theorem mapProdGate_toMvPoly {F K : Type} [CommSemiring F] [CommSemiring K]
    (φ : F →+* K) {n : Nat} (G : Depth3ProdGate F n) :
    (mapProdGate φ G).toMvPoly = MvPolynomial.map φ G.toMvPoly := by
  simp only [mapProdGate, Depth3ProdGate.toMvPoly, map_mul, MvPolynomial.map_C]
  congr 1
  rw [map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun L _ => ?_
  simp [LinearForm.toMvPoly, map_add, map_sum, map_mul]

private theorem exists_subspace_coord_equiv {K : Type} [Field K] {n : Nat}
    (V : Submodule K (Fin n → K)) :
    ∃ (k r : Nat) (_hkr : k + r = n) (e : (Fin (k + r) → K) ≃ₗ[K] (Fin n → K)),
      k = Module.finrank K V ∧
      ∀ u : Fin k → K, e (Fin.addCases u 0) ∈ V := by
  classical
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  set k : Nat := Module.finrank K V
  set r : Nat := Module.finrank K W
  have hkr : k + r = n := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hVW.sup_eq_top, hVW.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
    simpa [k, r] using h1.symm
  let bV : Module.Basis (Fin k) K V := Module.finBasis K V
  let bW : Module.Basis (Fin r) K W := Module.finBasis K W
  let eProd :=
    (LinearEquiv.prodCongr bV.equivFun.symm bW.equivFun.symm).trans
      (Submodule.prodEquivOfIsCompl V W hVW)
  let eSplit : (Fin (k + r) → K) ≃ₗ[K] ((Fin k → K) × (Fin r → K)) :=
    { toFun := fun y => (fun i => y (Fin.castAdd r i), fun j => y (Fin.natAdd k j))
      invFun := fun p => Fin.addCases p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun y => by
        funext idx
        refine Fin.addCases (fun i => by simp) (fun j => by simp) idx
      right_inv := fun ⟨u, w⟩ => by
        ext i <;> simp }
  refine ⟨k, r, hkr, eSplit.trans eProd, rfl, fun u => ?_⟩
  have hsp : eSplit (Fin.addCases u (0 : Fin r → K)) = (u, 0) := by
    ext i <;> simp [eSplit]
  rw [LinearEquiv.trans_apply, hsp]
  dsimp only [eProd]
  rw [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply]
  dsimp only
  rw [map_zero, Submodule.coe_prodEquivOfIsCompl', Submodule.coe_zero, add_zero]
  exact (bV.equivFun.symm u).2

/-- **Subspace-Vanishing Bilinear Ideal Decomposition (`homog_vanishing_on_subspace_decomp`):**
Over any infinite field `[Field K] [Infinite K]`, if `f : MvPolynomial (Fin n) K` is homogeneous
of degree `d ≥ 2` and vanishes identically on a linear subspace `V : Submodule K (Fin n → K)` of
codimension `r = n - Module.finrank K V`, then `f` decomposes as a sum of at most `r` products
`ℓ_j * h_j` with `ℓ_j` homogeneous of degree `1` and `h_j` homogeneous of degree `d - 1`. -/
theorem homog_vanishing_on_subspace_decomp {K : Type} [Field K] [Infinite K] {n d : Nat}
    (hd : 2 ≤ d) (f : MvPolynomial (Fin n) K) (hf : f.IsHomogeneous d)
    (V : Submodule K (Fin n → K)) (hvan : ∀ v ∈ V, MvPolynomial.eval v f = 0) :
    ∃ L : List (HomogBilinearTerm K n d),
      L.length ≤ n - Module.finrank K V ∧
      f = (L.map HomogBilinearTerm.eval).sum ∧
      ∀ T ∈ L, T.gDeg = 1 := by
  classical
  obtain ⟨k, r, hkr, e, hk_eq, heV⟩ := exists_subspace_coord_equiv V
  have hr_eq : r = n - Module.finrank K V := by omega
  let g : MvPolynomial (Fin (k + r)) K := pullbackLinear e.toLinearMap f
  -- First prove `pullbackLinear` preserves homogeneity of every degree `m`
  have hpull_homog : ∀ {m a b : Nat} (A : (Fin a → K) →ₗ[K] (Fin b → K))
      (p : MvPolynomial (Fin b) K), p.IsHomogeneous m → (pullbackLinear A p).IsHomogeneous m := by
    intro m a b A p hp
    rw [p.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
    have hdeg : ∑ i ∈ μ.support, μ i = m := by
      have h := hp (MvPolynomial.mem_support_iff.mp hμ)
      simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] using h
    simp only [pullbackLinear, MvPolynomial.aeval_monomial]
    have hC := MvPolynomial.isHomogeneous_C (Fin a) (p.coeff μ)
    have hprod : (μ.prod fun i e =>
        (∑ c : Fin a, MvPolynomial.C (A (Pi.single c 1) i) * MvPolynomial.X c) ^ e).IsHomogeneous m := by
      rw [Finsupp.prod]
      have h1 := MvPolynomial.IsHomogeneous.prod μ.support
        (fun i => (∑ c : Fin a, MvPolynomial.C (A (Pi.single c 1) i) * MvPolynomial.X c) ^ (μ i))
        (fun i => μ i) fun i _ => by
          have hlin : (∑ c : Fin a, MvPolynomial.C (A (Pi.single c 1) i) * MvPolynomial.X c).IsHomogeneous 1 :=
            MvPolynomial.IsHomogeneous.sum _ _ _ fun c _ => by
              simpa using (MvPolynomial.isHomogeneous_C (Fin a) (A (Pi.single c 1) i)).mul
                (MvPolynomial.isHomogeneous_X K c)
          simpa using hlin.pow (μ i)
      rwa [hdeg] at h1
    simpa [Algebra.smul_def, MvPolynomial.algebraMap_eq] using hC.mul hprod
  have hg_homog : g.IsHomogeneous d := hpull_homog e.toLinearMap f hf
  -- Evaluating `g` at `(u, 0)` vanishes identically because `e (u, 0) ∈ V`.
  have hg_van : ∀ u : Fin k → K, MvPolynomial.eval (Fin.addCases u (0 : Fin r → K)) g = 0 := by
    intro u
    rw [eval_pullbackLinear]
    exact hvan _ (heV u)
  -- Restrict `g` to the first `k` variables by setting the last `r` variables to `0`.
  let restrVar : Fin (k + r) → MvPolynomial (Fin k) K := fun idx =>
    if h : idx.val < k then MvPolynomial.X ⟨idx.val, h⟩ else 0
  let restr : MvPolynomial (Fin (k + r)) K →+* MvPolynomial (Fin k) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C restrVar
  have hrestr_left : ∀ i : Fin k, restrVar (Fin.castAdd r i) = MvPolynomial.X i := fun i => by
    simp [restrVar, i.isLt]
  have hrestr_right : ∀ j : Fin r, restrVar (Fin.natAdd k j) = 0 := fun j => by
    simp [restrVar]
  have hrestr_zero : restr g = 0 := by
    apply MvPolynomial.funext
    intro u
    have hcomp : (MvPolynomial.eval u).comp restr =
        MvPolynomial.eval (Fin.addCases u (0 : Fin r → K)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [restr]
      · intro idx
        refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
        · simp [restr, hrestr_left]
        · simp [restr, hrestr_right]
    have hev := congrArg (fun h : MvPolynomial (Fin (k + r)) K →+* K => h g) hcomp
    simpa [hg_van u] using hev
  -- Shared lemma: evaluating `restr` on a monomial with zero tail exponents.
  have hrestr_mono_tail0 : ∀ (μ : Fin (k + r) →₀ Nat),
      (∀ j : Fin r, μ (Fin.natAdd k j) = 0) →
      (μ.prod fun idx e => (restrVar idx) ^ e) =
        MvPolynomial.monomial
          (Finsupp.onFinset Finset.univ (fun i : Fin k => μ (Fin.castAdd r i))
            (fun i _ => Finset.mem_univ i)) 1 := by
    intro μ hμ0
    let ν : Fin k →₀ Nat :=
      Finsupp.onFinset Finset.univ (fun i : Fin k => μ (Fin.castAdd r i))
        (fun i _ => Finset.mem_univ i)
    rw [Finsupp.prod, Finset.prod_subset (Finset.subset_univ μ.support) (fun i _ hi => by
      have : μ i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [this])]
    rw [Fin.prod_univ_add]
    have hright : (∏ j : Fin r, (restrVar (Fin.natAdd k j)) ^ μ (Fin.natAdd k j)) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      rw [hμ0 j, pow_zero]
    rw [hright, mul_one]
    have hleft : (∏ i : Fin k, (restrVar (Fin.castAdd r i)) ^ μ (Fin.castAdd r i)) =
        ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) K) ^ (ν i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hrestr_left i]
      rfl
    rw [hleft]
    have hmono_prod : ∀ s : Finset (Fin k),
        (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin k) K) ^ (ν i)) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (ν i)) 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, mul_one]
    have hν_sum : (∑ i : Fin k, Finsupp.single i (ν i)) = ν := Finsupp.univ_sum_single ν
    rw [hmono_prod Finset.univ, hν_sum]
  -- Hence every monomial `μ ∈ g.support` has at least one nonzero exponent in the last `r` coords.
  have hsupp_tail : ∀ μ ∈ g.support, ∃ j : Fin r, 1 ≤ μ (Fin.natAdd k j) := by
    intro μ hμ
    by_contra hnone
    push Not at hnone
    have hμ0 : ∀ j : Fin r, μ (Fin.natAdd k j) = 0 := fun j => Nat.lt_one_iff.mp (hnone j)
    let ν : Fin k →₀ Nat := Finsupp.onFinset Finset.univ (fun i => μ (Fin.castAdd r i))
      (fun i _ => Finset.mem_univ i)
    have hcoeff_restr : (restr g).coeff ν = g.coeff μ := by
      rw [g.as_sum, map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single μ]
      · simp only [restr, MvPolynomial.eval₂Hom_monomial]
        rw [hrestr_mono_tail0 μ hμ0, MvPolynomial.C_mul_monomial, mul_one,
          MvPolynomial.coeff_monomial]
        simp [ν]
      · intro μ' _ hne
        simp only [restr, MvPolynomial.eval₂Hom_monomial]
        by_cases htail' : ∃ j : Fin r, μ' (Fin.natAdd k j) ≠ 0
        · obtain ⟨j, hj⟩ := htail'
          have h0 : (μ'.prod fun idx e => (restrVar idx) ^ e) = 0 := by
            rw [Finsupp.prod]
            refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj) ?_
            rw [hrestr_right j, zero_pow hj]
          rw [h0, mul_zero]
          rfl
        · push Not at htail'
          let ν' : Fin k →₀ Nat := Finsupp.onFinset Finset.univ (fun i => μ' (Fin.castAdd r i))
            (fun i _ => Finset.mem_univ i)
          have hν_ne : ν' ≠ ν := by
            intro heq
            apply hne
            ext idx
            refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
            · exact congrFun (congrArg DFunLike.coe heq) i
            · rw [htail' j, hμ0 j]
          rw [hrestr_mono_tail0 μ' htail', MvPolynomial.C_mul_monomial, mul_one,
            MvPolynomial.coeff_monomial]
          simp [ν', hν_ne]
      · intro hnot; exact absurd hμ hnot
    rw [hrestr_zero] at hcoeff_restr
    have h0 : (0 : MvPolynomial (Fin k) K).coeff ν = 0 := rfl
    rw [h0] at hcoeff_restr
    exact MvPolynomial.mem_support_iff.mp hμ hcoeff_restr.symm
  -- Group monomials of `g` by a chosen tail coordinate `j : Fin r` with `1 ≤ μ (natAdd k j)`.
  let chooseTail : (Fin (k + r) →₀ Nat) → Option (Fin r) := fun μ =>
    if h : ∃ j : Fin r, 1 ≤ μ (Fin.natAdd k j) then some (Classical.choose h) else none
  let q : Fin r → MvPolynomial (Fin (k + r)) K := fun j =>
    ∑ μ ∈ g.support.filter (fun μ => chooseTail μ = some j),
      MvPolynomial.monomial (μ - Finsupp.single (Fin.natAdd k j) 1) (g.coeff μ)
  have hq_homog : ∀ j : Fin r, (q j).IsHomogeneous (d - 1) := by
    intro j
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
    have ⟨hμg, hch⟩ := Finset.mem_filter.mp hμ
    have hdeg : μ.sum (fun _ e => e) = d := by
      have h := hg_homog (MvPolynomial.mem_support_iff.mp hμg)
      simpa [Finsupp.weight_apply, smul_eq_mul] using h
    have h1 : 1 ≤ μ (Fin.natAdd k j) := by
      simp only [chooseTail] at hch
      split_ifs at hch with hex
      cases hch
      exact Classical.choose_spec hex
    have hadd : (μ - Finsupp.single (Fin.natAdd k j) 1) + Finsupp.single (Fin.natAdd k j) 1 = μ := by
      ext idx
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hidx : idx = Fin.natAdd k j
      · subst hidx; simp only [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hidx]; omega
    have hdeg_sub : (μ - Finsupp.single (Fin.natAdd k j) 1).degree = d - 1 := by
      have hsum := congrArg (Finsupp.sum · (fun _ e => e)) hadd
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
        hdeg] at hsum
      change (μ - Finsupp.single (Fin.natAdd k j) 1).sum (fun _ e => e) = d - 1
      omega
    exact MvPolynomial.isHomogeneous_monomial (g.coeff μ) hdeg_sub
  have hg_decomp : g = ∑ j : Fin r, MvPolynomial.X (Fin.natAdd k j) * q j := by
    rw [g.as_sum]
    have hpart : ∀ j : Fin r,
        MvPolynomial.X (Fin.natAdd k j) * q j =
        ∑ μ ∈ g.support.filter (fun μ => chooseTail μ = some j),
          MvPolynomial.monomial μ (g.coeff μ) := by
      intro j
      simp only [q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      have hch := (Finset.mem_filter.mp hμ).2
      have h1 : 1 ≤ μ (Fin.natAdd k j) := by
        simp only [chooseTail] at hch
        split_ifs at hch with hex
        cases hch
        exact Classical.choose_spec hex
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      refine congrArg (fun ν => MvPolynomial.monomial ν (g.coeff μ)) ?_
      ext idx
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hidx : idx = Fin.natAdd k j
      · subst hidx; simp only [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hidx]; omega
    simp_rw [hpart]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext μ
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      constructor
      · intro hμ
        obtain ⟨j0, hj0⟩ := hsupp_tail μ hμ
        have hex : ∃ j : Fin r, 1 ≤ μ (Fin.natAdd k j) := ⟨j0, hj0⟩
        exact ⟨Classical.choose hex, hμ, by simp [chooseTail, hex]⟩
      · rintro ⟨_, hμ, _⟩; exact hμ
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro μ h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact hne (Option.some.inj (e1.symm.trans e2))
  -- Pull `hg_decomp` back via `pullbackLinear e.symm.toLinearMap` to recover `f`!
  have hinv_g : pullbackLinear e.symm.toLinearMap g = f := by
    apply MvPolynomial.funext
    intro x
    rw [eval_pullbackLinear, eval_pullbackLinear]
    simp
  let terms : List (HomogBilinearTerm K n d) :=
    (List.finRange r).map fun j =>
      { gDeg := 1
        gDeg_le := by omega
        g := pullbackLinear e.symm.toLinearMap (MvPolynomial.X (Fin.natAdd k j))
        h := pullbackLinear e.symm.toLinearMap (q j)
        g_homog := hpull_homog e.symm.toLinearMap _ (MvPolynomial.isHomogeneous_X K _)
        h_homog := hpull_homog e.symm.toLinearMap _ (hq_homog j) }
  refine ⟨terms, ?_, ?_, ?_⟩
  · simp [terms, hr_eq]
  · rw [← hinv_g, hg_decomp, map_sum]
    simp only [terms, List.map_map, ← Fin.sum_univ_def, Function.comp_apply,
      HomogBilinearTerm.eval, map_mul]
  · intro T hT
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hT
    rfl

/-- **Shpilka–Wigderson (2001) General Non-Homogeneous `ΣΠΣ` Lower Bound for `ESym_{n, d}`
(`sw_esym_depth3_lb`):**
Over **every** field `[Field F]` of **any** characteristic and all `2 ≤ d ≤ n`, every unrestricted
(possibly non-homogeneous) depth-3 `SigmaPiSigma F n` circuit computing `MvPolynomial.esymm (Fin n) F d`
satisfies:
**`(n - d + 1) * d ≤ 2 * sigmaPiSigmaTotalFactors C`** and
**`(n - d + 1) * d ≤ 2 * sigmaPiSigmaGateCount C`**. -/
theorem sw_esym_depth3_lb {F : Type} [Field F] {n d : Nat} (hd : 2 ≤ d) (hdn : d ≤ n)
    (C : SigmaPiSigma F n) (hC : C.toMvPoly = MvPolynomial.esymm (Fin n) F d) :
    (n - d + 1) * d ≤ 2 * sigmaPiSigmaTotalFactors C ∧
    (n - d + 1) * d ≤ 2 * sigmaPiSigmaGateCount C := by
  classical
  let K := AlgebraicClosure F
  have : Infinite K := infinite_of_isAlgClosed K
  let φ : F →+* K := algebraMap F K
  let gatesK : List (Depth3ProdGate K n) := C.gates.map (mapProdGate φ)
  let highGates : List (Depth3ProdGate K n) := gatesK.filter fun G => decide (d ≤ G.factors.length)
  have hhigh_mul : highGates.length * d ≤ sigmaPiSigmaTotalFactors C := by
    have haux : ∀ gs : List (Depth3ProdGate F n),
        ((gs.map (mapProdGate φ)).filter fun G : Depth3ProdGate K n => decide (d ≤ G.factors.length)).length * d ≤
          (gs.map fun G : Depth3ProdGate F n => G.factors.length).sum := by
      intro gs
      induction gs with
      | nil => simp
      | cons G tl ih =>
          simp only [List.map_cons, List.filter_cons, List.sum_cons, mapProdGate, List.length_map]
          by_cases hG : d ≤ G.factors.length
          · simp only [decide_eq_true hG, ↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]
            omega
          · simp only [decide_eq_false hG, Bool.false_eq_true, ↓reduceIte]
            omega
    exact haux C.gates
  obtain ⟨p₀, V, hVrank, hkill⟩ := affine_kill_gates highGates
  have hsumK : MvPolynomial.esymm (Fin n) K d = (gatesK.map Depth3ProdGate.toMvPoly).sum := by
    have hmap := congrArg (MvPolynomial.map φ) hC.symm
    rw [map_esymm] at hmap
    rw [hmap]
    simp only [Depth3SPS.toMvPoly, gatesK, map_list_sum, List.map_map]
    congr 1
    exact List.map_congr_left fun G _ => (mapProdGate_toMvPoly φ G).symm
  -- Every `v ∈ V` satisfies `eval v (esymm (Fin n) K d) = 0` because every gate in `gatesK` has
  -- `lineRestrict p₀ v` of degree `< d`!
  have hvan : ∀ v ∈ V, MvPolynomial.eval v (MvPolynomial.esymm (Fin n) K d) = 0 := by
    intro v hv
    have hes_hom : (MvPolynomial.esymm (Fin n) K d).IsHomogeneous d := by
      rw [← esymmOn_univ d]; exact esymmOn_isHomogeneous Finset.univ d
    rw [← coeff_lineRestrict_of_isHomogeneous p₀ v hes_hom, hsumK, map_list_sum, List.map_map]
    have hlist_coeff : ∀ (ps : List (Polynomial K)),
        (∀ p ∈ ps, p.coeff d = 0) → ps.sum.coeff d = 0 := by
      intro ps
      induction ps with
      | nil => intro _; simp
      | cons p tl ih =>
          intro h
          simp only [List.sum_cons, Polynomial.coeff_add, h p (by simp), zero_add]
          exact ih fun q hq => h q (by simp [hq])
    apply hlist_coeff
    intro q hq
    obtain ⟨G, hGmem, rfl⟩ := List.mem_map.mp hq
    dsimp only [Function.comp_apply]
    by_cases hGd : d ≤ G.factors.length
    · have hGhi : G ∈ highGates := List.mem_filter.mpr ⟨hGmem, decide_eq_true hGd⟩
      rcases hkill G hGhi with ⟨L, hLG, hL0⟩ | hGconst
      · -- Factor `L` vanishes identically on `p₀ + V`, so `lineRestrict p₀ v L.toMvPoly = 0`!
        have hLp0 : linearFormEval L p₀ = 0 := by
          simpa using hL0 0 V.zero_mem
        have hLv : linearFormHomog L v = 0 := by
          have h1 := hL0 v hv
          have hsplit : linearFormEval L (p₀ + v) = linearFormEval L p₀ + linearFormHomog L v := by
            simp only [linearFormEval, linearFormHomog, LinearMap.coe_mk, AddHom.coe_mk,
              Pi.add_apply, mul_add, Finset.sum_add_distrib]
            ring
          rw [hsplit, hLp0, zero_add] at h1
          exact h1
        have hLpoly0 : lineRestrict p₀ v L.toMvPoly = 0 := by
          rw [lineRestrict_linearForm, hLp0, hLv]; simp
        have hG0 : lineRestrict p₀ v G.toMvPoly = 0 := by
          simp only [Depth3ProdGate.toMvPoly, map_mul, map_list_prod, List.map_map]
          have hmem0 : (0 : Polynomial K) ∈
              G.factors.map (lineRestrict p₀ v ∘ LinearForm.toMvPoly) :=
            List.mem_map.mpr ⟨L, hLG, hLpoly0⟩
          rw [List.prod_eq_zero hmem0, mul_zero]
        rw [hG0, Polynomial.coeff_zero]
      · -- Every factor is constant along `p₀ + T • v`, so `G` has `natDegree = 0 < d`!
        have hconst_prod : ∃ c : K, lineRestrict p₀ v G.toMvPoly = Polynomial.C c := by
          have hfac : ∀ fs : List (LinearForm K n),
              (∀ L ∈ fs, linearFormHomog L v = 0) →
              ∃ a : K, (fs.map (lineRestrict p₀ v ∘ LinearForm.toMvPoly)).prod = Polynomial.C a := by
            intro fs
            induction fs with
            | nil => intro _; exact ⟨1, by simp⟩
            | cons L tl ih =>
                intro hfs
                obtain ⟨a, ha⟩ := ih fun M hM => hfs M (by simp [hM])
                refine ⟨linearFormEval L p₀ * a, ?_⟩
                simp only [List.map_cons, List.prod_cons, Function.comp_apply, ha,
                  lineRestrict_linearForm, hfs L (by simp), map_zero, zero_mul, add_zero, map_mul]
          obtain ⟨a, ha⟩ := hfac G.factors fun L hL => hGconst L hL v hv
          refine ⟨G.coeff * a, ?_⟩
          simp only [Depth3ProdGate.toMvPoly, map_mul, map_list_prod, List.map_map]
          rw [ha, show lineRestrict p₀ v (MvPolynomial.C G.coeff) = Polynomial.C G.coeff by
            simp [lineRestrict]]
        obtain ⟨c, hc⟩ := hconst_prod
        rw [hc, Polynomial.coeff_C]
        have hd0 : d ≠ 0 := by omega
        simp [hd0]
    · -- Low-degree gate (`G.factors.length < d`): `natDegree (lineRestrict p₀ v G.toMvPoly) < d`!
      have hdeg_le : (lineRestrict p₀ v G.toMvPoly).natDegree ≤ G.factors.length := by
        simp only [Depth3ProdGate.toMvPoly, map_mul, map_list_prod, List.map_map,
          lineRestrict, MvPolynomial.eval₂Hom_C]
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        have hprod_le : ∀ fs : List (LinearForm K n),
            (fs.map (lineRestrict p₀ v ∘ LinearForm.toMvPoly)).prod.natDegree ≤ fs.length := by
          intro fs
          induction fs with
          | nil => simp
          | cons L tl ih =>
              simp only [List.map_cons, List.prod_cons, List.length_cons, Function.comp_apply]
              have hL_deg : (lineRestrict p₀ v L.toMvPoly).natDegree ≤ 1 := by
                rw [lineRestrict_linearForm]
                refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
                exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
              exact (Polynomial.natDegree_mul_le).trans (by omega)
        exact hprod_le G.factors
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_le (by omega))
  have hes_hom : (MvPolynomial.esymm (Fin n) K d).IsHomogeneous d := by
    rw [← esymmOn_univ d]; exact esymmOn_isHomogeneous Finset.univ d
  obtain ⟨L, hLlen, hLsum, hLdeg⟩ :=
    homog_vanishing_on_subspace_decomp hd (MvPolynomial.esymm (Fin n) K d) hes_hom V hvan
  have hlb := bilinear_decomp_esym_lb hd hdn L hLsum (fun T hT => by rw [hLdeg T hT]; omega)
  have hcodim_le : n - Module.finrank K V ≤ highGates.length := by omega
  have hlen_le : L.length ≤ highGates.length := hLlen.trans hcodim_le
  have hfac : (n - d + 1) * d ≤ 2 * sigmaPiSigmaTotalFactors C := by
    calc (n - d + 1) * d
        ≤ (2 * L.length) * d := Nat.mul_le_mul_right d hlb
      _ ≤ (2 * highGates.length) * d := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 hlen_le)
      _ = 2 * (highGates.length * d) := by ring
      _ ≤ 2 * sigmaPiSigmaTotalFactors C := Nat.mul_le_mul_left 2 hhigh_mul
  exact ⟨hfac, hfac.trans (Nat.mul_le_mul_left 2 (sigmaPiSigmaTotalFactors_le_gateCount C))⟩

/-- **Quadratic `Ω(d²)` = `Ω(n²)` Non-Homogeneous `ΣΠΣ` Lower Bound at `n = 2 * d`
(`sw_esym_half_deg_quadratic_lb`):**
Over **every** field `[Field F]` and `d ≥ 2`, every unrestricted (possibly non-homogeneous)
depth-3 `SigmaPiSigma F (2 * d)` circuit computing `ESym_{2d, d}` satisfies
`(d + 1) * d ≤ 2 * sigmaPiSigmaTotalFactors C` and `(d + 1) * d ≤ 2 * sigmaPiSigmaGateCount C`. -/
theorem sw_esym_half_deg_quadratic_lb {F : Type} [Field F] {d : Nat} (hd : 2 ≤ d)
    (C : SigmaPiSigma F (2 * d)) (hC : C.toMvPoly = MvPolynomial.esymm (Fin (2 * d)) F d) :
    (d + 1) * d ≤ 2 * sigmaPiSigmaTotalFactors C ∧
    (d + 1) * d ≤ 2 * sigmaPiSigmaGateCount C := by
  have h := sw_esym_depth3_lb hd (by omega : d ≤ 2 * d) C hC
  have hsub : 2 * d - d + 1 = d + 1 := by omega
  simpa [hsub] using h

end PNP.HYElementarySymmetricFormulaLB
