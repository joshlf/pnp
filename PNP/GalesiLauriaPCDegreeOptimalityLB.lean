/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BonetGalesiWidthOptimalityLB
import PNP.PCRSizeDegreeTradeoff
import PNP.SheraliAdamsCore

/-!
# Galesi–Lauria All-Field `PC_F`/`PCR_F` Degree & `SA` Rank Lower Bounds & `IPS` Optimality

Mechanizes the Galesi–Lauria (*ACM Trans. Comput. Logic* 11(4):Art. 24, 2010,
*"Optimality of size-degree tradeoffs for polynomial calculus"*) field-independent `Ω(n) = Ω(√N)`
Polynomial Calculus (`PC_F` and `PCR_F`) degree lower bound for constant-width `MGT(G)`
(`mgtCNF (explicitMGTGraph n)`), matching Impagliazzo–Pudlák–Sgall (*Comput. Complex.*
8(2):127–144, 1999) `O(√(N log S))` size–degree optimality alongside Stålmarck's (*Acta
Informatica* 33(3):277–280, 1996, `doi:10.1007/s002360050044`) `O(n^3 log n)` `PCR` upper bound
over every ring, plus an unconditional `Ω(√N)` Sherali–Adams rank lower bound on `GT_n`.

## Main Results

1. **Graded Multilinear Normal-Form Algebra (`Section 1`):**
   - Total graded well-order `mlWeight` on multilinear monomials `Finset (Fin N)`, linear
     multilinearization `mlPoly : MvPolynomial (Fin N) F →ₗ[F] MLPolyF F N`, Boolean evaluation
     invariance `mlEval_mlPoly`, and multilinear variable multiplication `mlPoly_mul_X`.
2. **Expander-Closed Local Ideals & `NF` Stability (`Section 2`):**
   - Idempotence `expanderClosure_idem`, local validity `ValidOn G B α`, expander-closure extension
     `validOn_ext`, and normal-form reduction `mlNF F G B s` proving `mlNF_mono_closed` across nested
     expander closures over every `[Field F]`.
3. **All-Field `Ω(n)` `PC_F`/`PCR_F` Degree Lower Bound & `IPS` Size–Degree Optimality (`Section 3`):**
   - `mgtCNF_explicit_pc_deg_lb` (`n / 512 < π.deg` for `n ≥ 6144` over every `[Field F]`),
   - `mgtCNF_explicit_pcr_deg_lb` (`n / 512 < π.deg` via `pcr_to_pc`), and
   - `ips_pcr_size_degree_tradeoff_optimal` (`O(n^3 log n)` `PCR` refutations vs. `Ω(√N)` degree
     and `IPS` lower bound for `n ≥ 12288`).
4. **Sherali–Adams Permutation Pseudo-Expectation & `Ω(n)` Rank Lower Bound (`Section 4`):**
   - Constructs `gtPermPseudoExpectation` over `gtCNF n` (`(n + 1) / 4` degree) via exact finite
     permutation marginals (`allPermLists`), yielding `gtCNF_sa_rank_lb` (`(n + 1) / 4 < π.degree`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GalesiLauriaPCDegreeOptimalityLB

open Classical in
attribute [local instance] Classical.propDecidable

open scoped BigOperators
open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.OrderingPrincipleSeparation
open PNP.AlgebraicProofCore
open PNP.PCRMultilinearizationCore (cnfMaxLen)
open PNP.PCRSizeDegreeTradeoff
open PNP.GraphOrderingPrincipleCore
open PNP.BonetGalesiWidthOptimalityLB

/-! ## Section 1: Graded Multilinear Normal-Form Polynomial Algebra -/

/-- Binary bitmask weight `∑_{v ∈ s} 2 ^ v.val` on `Finset (Fin N)`. -/
def bitMask {N : Nat} (s : Finset (Fin N)) : Nat :=
  s.sum fun v => 2 ^ v.val

private theorem bitMask_lt_two_pow_of_lt {N : Nat} :
    ∀ (k : Nat) (s : Finset (Fin N)), (∀ v ∈ s, v.val < k) → bitMask s < 2 ^ k
  | 0, s, hs => by
      have hempty : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
        have := hs v hv; omega
      subst hempty
      simp [bitMask]
  | k + 1, s, hs => by
      let sLt := s.filter fun v => v.val < k
      let sEq := s.filter fun v => v.val = k
      have hdisj : Disjoint sLt sEq := Finset.disjoint_left.mpr fun v h1 h2 => by
        have hlt := (Finset.mem_filter.mp h1).2
        have heq := (Finset.mem_filter.mp h2).2
        omega
      have hunion : s = sLt ∪ sEq := Finset.ext fun v => by
        simp only [sLt, sEq, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hv
          have hlt := hs v hv
          by_cases hvk : v.val < k
          · exact Or.inl ⟨hv, hvk⟩
          · exact Or.inr ⟨hv, by omega⟩
        · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      have hsplit : bitMask s = bitMask sLt + bitMask sEq := by
        dsimp only [bitMask]
        rw [hunion, Finset.sum_union hdisj]
      have hlt_sum : bitMask sLt < 2 ^ k :=
        bitMask_lt_two_pow_of_lt k sLt fun v hv => (Finset.mem_filter.mp hv).2
      have heq_card : sEq.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega)
      have heq_sum : bitMask sEq ≤ 2 ^ k := by
        dsimp only [bitMask]
        calc sEq.sum (fun v => 2 ^ v.val)
            = sEq.sum (fun _ => 2 ^ k) := Finset.sum_congr rfl fun v hv => by
                rw [(Finset.mem_filter.mp hv).2]
          _ = sEq.card * 2 ^ k := Finset.sum_const _
          _ ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ heq_card
          _ = 2 ^ k := Nat.one_mul _
      rw [Nat.pow_succ]
      omega

/-- Every `s : Finset (Fin N)` satisfies `bitMask s < 2 ^ N`. -/
theorem bitMask_lt_two_pow {N : Nat} (s : Finset (Fin N)) : bitMask s < 2 ^ N :=
  bitMask_lt_two_pow_of_lt N s fun v _ => v.isLt

/-- Injectivity of `bitMask` on `Finset (Fin N)`. -/
theorem bitMask_inj {N : Nat} {s t : Finset (Fin N)} (h : bitMask s = bitMask t) : s = t := by
  by_contra hne
  let D : Finset (Fin N) := (s \ t) ∪ (t \ s)
  have hD : D.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    apply hne
    ext v
    constructor <;> intro hv
    · by_contra hnt
      have hmem : v ∈ D := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hnt⟩)
      rw [hem] at hmem; exact Finset.notMem_empty v hmem
    · by_contra hns
      have hmem : v ∈ D := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hns⟩)
      rw [hem] at hmem; exact Finset.notMem_empty v hmem
  let vals := D.image Fin.val
  have hvals : vals.Nonempty := Finset.Nonempty.image hD _
  let k := vals.max' hvals
  have hk_mem : k ∈ vals := Finset.max'_mem vals hvals
  obtain ⟨m, hmD, hmk⟩ := Finset.mem_image.mp hk_mem
  have hm_max : ∀ v ∈ D, v.val ≤ k := fun v hv =>
    Finset.le_max' vals v.val (Finset.mem_image_of_mem _ hv)
  let sHi := s.filter fun v => k < v.val
  let sLo := s.filter fun v => v.val ≤ k
  let tHi := t.filter fun v => k < v.val
  let tLo := t.filter fun v => v.val ≤ k
  have hs_split : bitMask s = bitMask sHi + bitMask sLo := by
    dsimp only [bitMask]
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 => by
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega)]
    congr 1
    ext v
    simp only [sHi, sLo, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hv; by_cases hlt : k < v.val <;> [exact Or.inl ⟨hv, hlt⟩; exact Or.inr ⟨hv, by omega⟩]
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  have ht_split : bitMask t = bitMask tHi + bitMask tLo := by
    dsimp only [bitMask]
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 => by
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega)]
    congr 1
    ext v
    simp only [tHi, tLo, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hv; by_cases hlt : k < v.val <;> [exact Or.inl ⟨hv, hlt⟩; exact Or.inr ⟨hv, by omega⟩]
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  have hHi_eq : sHi = tHi := Finset.ext fun v => by
    simp only [sHi, tHi, Finset.mem_filter]
    constructor
    · rintro ⟨hvs, hvk⟩
      refine ⟨?_, hvk⟩
      by_contra hvt
      have hvD : v ∈ D := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvs, hvt⟩)
      have := hm_max v hvD
      omega
    · rintro ⟨hvt, hvk⟩
      refine ⟨?_, hvk⟩
      by_contra hvs
      have hvD : v ∈ D := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvt, hvs⟩)
      have := hm_max v hvD
      omega
  have hLo_eq : bitMask sLo = bitMask tLo := by
    rw [hs_split, ht_split, hHi_eq] at h
    omega
  have h_gap : ∀ (a b : Finset (Fin N)),
      (∀ v : Fin N, k < v.val → (v ∈ a ↔ v ∈ b)) →
      m ∈ a → m ∉ b → bitMask (b.filter fun v => v.val ≤ k) < bitMask (a.filter fun v => v.val ≤ k) := by
    intro a b _ hma hmb
    have hlt_b : bitMask (b.filter fun v => v.val ≤ k) < 2 ^ k := by
      refine bitMask_lt_two_pow_of_lt k _ fun v hv => ?_
      obtain ⟨hvb, hvk⟩ := Finset.mem_filter.mp hv
      have hvm : v ≠ m := fun heq => hmb (heq ▸ hvb)
      have hvval : v.val ≠ k := fun heq => hvm (Fin.ext (by omega))
      omega
    have hge_a : 2 ^ k ≤ bitMask (a.filter fun v => v.val ≤ k) := by
      have hm_in : m ∈ a.filter fun v => v.val ≤ k := Finset.mem_filter.mpr ⟨hma, by omega⟩
      dsimp only [bitMask]
      have hle := Finset.single_le_sum (f := fun v : Fin N => 2 ^ v.val)
        (fun _ _ => Nat.zero_le _) hm_in
      rw [hmk] at hle
      exact hle
    omega
  rcases Finset.mem_union.mp hmD with hms | hmt
  · obtain ⟨hms', hmt'⟩ := Finset.mem_sdiff.mp hms
    have hlt := h_gap s t (fun v hvk => by
      have h1 : v ∈ sHi ↔ v ∈ tHi := by rw [hHi_eq]
      simp only [sHi, tHi, Finset.mem_filter, hvk, and_true] at h1
      exact h1) hms' hmt'
    change bitMask tLo < bitMask sLo at hlt
    omega
  · obtain ⟨hmt', hms'⟩ := Finset.mem_sdiff.mp hmt
    have hlt := h_gap t s (fun v hvk => by
      have h1 : v ∈ sHi ↔ v ∈ tHi := by rw [hHi_eq]
      simp only [sHi, tHi, Finset.mem_filter, hvk, and_true] at h1
      exact h1.symm) hmt' hms'
    change bitMask sLo < bitMask tLo at hlt
    omega

/-- Graded linear order weight `s.card * 2^N + bitMask s` on `Finset (Fin N)`. -/
def mlWeight {N : Nat} (s : Finset (Fin N)) : Nat :=
  s.card * 2 ^ N + bitMask s

/-- `mlWeight` is strictly increasing with cardinality (`s.card < t.card → mlWeight s < mlWeight t`). -/
theorem mlWeight_lt_of_card_lt {N : Nat} {s t : Finset (Fin N)} (h : s.card < t.card) :
    mlWeight s < mlWeight t := by
  dsimp only [mlWeight]
  have hs := bitMask_lt_two_pow s
  have h1 : s.card + 1 ≤ t.card := h
  have hm := Nat.mul_le_mul_right (2 ^ N) h1
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

/-- Subset implies `mlWeight` monotonicity. -/
theorem mlWeight_le_of_subset {N : Nat} {s t : Finset (Fin N)} (h : s ⊆ t) :
    mlWeight s ≤ mlWeight t := by
  by_cases heq : s = t
  · subst heq; exact Nat.le_refl _
  · have hlt : s ⊂ t := Finset.ssubset_iff_subset_ne.mpr ⟨h, heq⟩
    exact Nat.le_of_lt (mlWeight_lt_of_card_lt (Finset.card_lt_card hlt))

/-- Injectivity of `mlWeight` on `Finset (Fin N)`. -/
theorem mlWeight_inj {N : Nat} {s t : Finset (Fin N)} (h : mlWeight s = mlWeight t) : s = t := by
  by_contra hne
  have hbm_ne : bitMask s ≠ bitMask t := fun heq => hne (bitMask_inj heq)
  by_cases hcard : s.card = t.card
  · dsimp only [mlWeight] at h; rw [hcard] at h; exact hbm_ne (by omega)
  · rcases Nat.lt_or_gt_of_ne hcard with hlt | hgt
    · exact Nat.ne_of_lt (mlWeight_lt_of_card_lt hlt) h
    · exact Nat.ne_of_gt (mlWeight_lt_of_card_lt hgt) h

/-- Multilinear polynomial space over `F` supported on `Finset (Fin N)` monomials. -/
abbrev MLPolyF (F : Type) [Zero F] (N : Nat) := Finset (Fin N) →₀ F

/-- `F`-linear multilinearization `mlPoly : MvPolynomial (Fin N) F →ₗ[F] MLPolyF F N`. -/
noncomputable def mlPoly (F : Type) [Field F] {N : Nat} :
    MvPolynomial (Fin N) F →ₗ[F] MLPolyF F N where
  toFun p := p.support.sum fun μ => Finsupp.single μ.support (p.coeff μ)
  map_add' p q := by
    let S := p.support ∪ q.support
    have hsub_pq : (p + q).support ⊆ S := fun μ hμ => by
      by_contra hns
      have hp0 : p.coeff μ = 0 :=
        MvPolynomial.notMem_support_iff.mp fun hp => hns (Finset.mem_union_left _ hp)
      have hq0 : q.coeff μ = 0 :=
        MvPolynomial.notMem_support_iff.mp fun hq => hns (Finset.mem_union_right _ hq)
      have hpq0 : (p + q).coeff μ = 0 := by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hp0, hq0, add_zero]
      exact MvPolynomial.mem_support_iff.mp hμ hpq0
    have hsum_eq : ∀ (r : MvPolynomial (Fin N) F), r.support ⊆ S →
        (r.support.sum fun μ => Finsupp.single μ.support (r.coeff μ)) =
          S.sum fun μ => Finsupp.single μ.support (r.coeff μ) := fun r hsub =>
      Finset.sum_subset hsub fun μ _ hnr => by
        rw [MvPolynomial.notMem_support_iff.mp hnr, Finsupp.single_zero]
    rw [hsum_eq (p + q) hsub_pq, hsum_eq p Finset.subset_union_left,
      hsum_eq q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, Finsupp.single_add]
  map_smul' a p := by
    dsimp only [RingHom.id_apply]
    have hsub : (a • p).support ⊆ p.support := fun μ hμ => by
      by_contra hnp
      have hp0 : p.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hnp
      have hap0 : (a • p).coeff μ = 0 := by rw [MvPolynomial.coeff_smul, hp0, smul_zero]
      exact MvPolynomial.mem_support_iff.mp hμ hap0
    have hsum : ((a • p).support.sum fun μ => Finsupp.single μ.support ((a • p).coeff μ)) =
        p.support.sum fun μ => Finsupp.single μ.support ((a • p).coeff μ) :=
      Finset.sum_subset hsub fun μ _ hnr => by
        rw [MvPolynomial.notMem_support_iff.mp hnr, Finsupp.single_zero]
    rw [hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.coeff_smul, Finsupp.smul_single]

/-- Multilinearizing a single monomial `c * X^μ` produces `Finsupp.single μ.support c`. -/
@[simp] theorem mlPoly_monomial (F : Type) [Field F] {N : Nat} (μ : Fin N →₀ Nat) (c : F) :
    mlPoly F (MvPolynomial.monomial μ c) = Finsupp.single μ.support c := by
  dsimp only [mlPoly, LinearMap.coe_mk, AddHom.coe_mk]
  have hsub : (MvPolynomial.monomial μ c).support ⊆ {μ} := fun ν hν => by
    by_contra hne
    have hne' : μ ≠ ν := fun heq => hne (Finset.mem_singleton.mpr heq.symm)
    have h0 : (MvPolynomial.monomial μ c).coeff ν = 0 := by
      simp [MvPolynomial.coeff_monomial, hne']
    exact MvPolynomial.mem_support_iff.mp hν h0
  rw [Finset.sum_subset hsub fun ν _ hnr => by
      rw [MvPolynomial.notMem_support_iff.mp hnr, Finsupp.single_zero],
    Finset.sum_singleton, MvPolynomial.coeff_monomial]
  simp

/-- Boolean evaluation `mlEval F α : MLPolyF F N →ₗ[F] F` at `α : Fin N → Bool`. -/
noncomputable def mlEval (F : Type) [Field F] {N : Nat} (α : Fin N → Bool) :
    MLPolyF F N →ₗ[F] F where
  toFun f := f.sum fun s c => c * (s.prod fun v => if α v then (1 : F) else 0)
  map_add' _ _ :=
    Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
  map_smul' a f := by
    dsimp only [RingHom.id_apply, Finsupp.sum]
    rw [Finset.sum_subset Finsupp.support_smul (fun s _ hns => by
        rw [Finsupp.notMem_support_iff.mp hns, zero_mul]),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [smul_eq_mul, Finsupp.coe_smul, Pi.smul_apply]
    ring

/-- Evaluating a single multilinear monomial `c * ∏_{v ∈ s} x_v` on Boolean assignment `α`. -/
@[simp] theorem mlEval_single (F : Type) [Field F] {N : Nat} (α : Fin N → Bool)
    (s : Finset (Fin N)) (c : F) :
    mlEval F α (Finsupp.single s c) = c * (s.prod fun v => if α v then (1 : F) else 0) := by
  dsimp only [mlEval, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finsupp.sum_single_index (zero_mul _)

/-- Multilinearization preserves `{0, 1}` Boolean evaluation identically. -/
theorem mlEval_mlPoly (F : Type) [Field F] {N : Nat} (α : Fin N → Bool)
    (p : MvPolynomial (Fin N) F) :
    mlEval F α (mlPoly F p) = MvPolynomial.eval (boolAssign F α) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      rw [MvPolynomial.eval_C, ← MvPolynomial.monomial_zero', mlPoly_monomial,
        Finsupp.support_zero, mlEval_single]
      simp
  | add p q hp hq =>
      rw [map_add, map_add, map_add, hp, hq]
  | mul_X p e hp =>
      have h1 : MvPolynomial.eval (boolAssign F α) (p * MvPolynomial.X e) =
          MvPolynomial.eval (boolAssign F α) p * boolAssign F α e := by
        rw [map_mul, MvPolynomial.eval_X]
      rw [h1, ← hp]
      clear hp h1
      induction p using MvPolynomial.induction_on' with
      | add p q hp hq =>
          rw [add_mul, map_add, map_add, map_add, map_add, add_mul, hp, hq]
      | monomial μ c =>
          have hm1 : MvPolynomial.monomial μ c * MvPolynomial.X e =
              MvPolynomial.monomial (μ + Finsupp.single e 1) c := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
          rw [hm1, mlPoly_monomial, mlPoly_monomial, mlEval_single, mlEval_single]
          have hsupp : (μ + Finsupp.single e 1).support = insert e μ.support := by
            ext v
            simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
            by_cases hv : v = e
            · subst hv; rw [Finsupp.single_eq_same]; simp
            · rw [Finsupp.single_eq_of_ne hv, add_zero]; simp [hv]
          rw [hsupp]
          by_cases he : e ∈ μ.support
          · rw [Finset.insert_eq_of_mem he]
            have hprod : (μ.support.prod fun v => if α v then (1 : F) else 0) * boolAssign F α e =
                μ.support.prod fun v => if α v then (1 : F) else 0 := by
              rw [← Finset.mul_prod_erase μ.support _ he]
              dsimp only [boolAssign]
              by_cases ha : α e = true <;> simp [ha]
            rw [mul_assoc, hprod]
          · rw [Finset.prod_insert he]
            by_cases ha : α e = true <;> simp [boolAssign, ha]

/-- Idempotent multiplication by variable `X_e` on `MLPolyF F N`. -/
noncomputable def mlMulVar (F : Type) [Field F] {N : Nat} (e : Fin N) :
    MLPolyF F N →ₗ[F] MLPolyF F N where
  toFun f := f.sum fun s c => Finsupp.single (insert e s) c
  map_add' _ _ :=
    Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) fun _ _ _ => Finsupp.single_add _ _ _
  map_smul' a f := by
    dsimp only [RingHom.id_apply, Finsupp.sum]
    rw [Finset.sum_subset Finsupp.support_smul (fun s _ hns => by
        rw [Finsupp.notMem_support_iff.mp hns, Finsupp.single_zero]),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finsupp.coe_smul, Pi.smul_apply, Finsupp.smul_single]

/-- `mlPoly (X e * p) = mlMulVar e (mlPoly p)`. -/
theorem mlPoly_mul_X (F : Type) [Field F] {N : Nat} (e : Fin N) (p : MvPolynomial (Fin N) F) :
    mlPoly F (MvPolynomial.X e * p) = mlMulVar F e (mlPoly F p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
      rw [mul_add, map_add, map_add, map_add, hp, hq]
  | monomial μ c =>
      have hm1 : MvPolynomial.X e * MvPolynomial.monomial μ c =
          MvPolynomial.monomial (μ + Finsupp.single e 1) c := by
        rw [mul_comm, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hm1, mlPoly_monomial, mlPoly_monomial]
      dsimp only [mlMulVar, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finsupp.sum_single_index (Finsupp.single_zero _)]
      have hsupp : (μ + Finsupp.single e 1).support = insert e μ.support := by
        ext v
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
        by_cases hv : v = e
        · subst hv; rw [Finsupp.single_eq_same]; simp
        · rw [Finsupp.single_eq_of_ne hv, add_zero]; simp [hv]
      rw [hsupp]

/-- Boolean axioms `X_e^2 - X_e` vanish under `mlPoly`. -/
@[simp] theorem mlPoly_boolAxiom (F : Type) [Field F] {N : Nat} (e : Fin N) :
    mlPoly F (MvPolynomial.X e ^ 2 - MvPolynomial.X e) = 0 := by
  rw [map_sub, pow_two, mlPoly_mul_X]
  have hx : mlPoly F (MvPolynomial.X e : MvPolynomial (Fin N) F) = Finsupp.single {e} 1 := by
    rw [MvPolynomial.X, mlPoly_monomial, Finsupp.support_single]
    simp [one_ne_zero]
  rw [hx]
  dsimp only [mlMulVar, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finsupp.sum_single_index (Finsupp.single_zero _),
    Finset.insert_eq_of_mem (Finset.mem_singleton_self e), sub_self]

/-- Evaluating `mlMulVar F e f` multiplies `mlEval F α f` by `boolAssign F α e`. -/
theorem mlEval_mlMulVar (F : Type) [Field F] {N : Nat} (α : Fin N → Bool) (e : Fin N)
    (f : MLPolyF F N) :
    mlEval F α (mlMulVar F e f) = boolAssign F α e * mlEval F α f := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add s c g hs hc ih =>
      rw [map_add, map_add, map_add, mul_add, ih]
      congr 1
      dsimp only [mlMulVar, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finsupp.sum_single_index (Finsupp.single_zero _), mlEval_single, mlEval_single]
      by_cases he : e ∈ s
      · rw [Finset.insert_eq_of_mem he]
        have h1 : (s.prod fun v => if α v then (1 : F) else 0) =
            boolAssign F α e * (s.prod fun v => if α v then (1 : F) else 0) := by
          rw [← Finset.mul_prod_erase s _ he]
          dsimp only [boolAssign]
          by_cases ha : α e = true <;> simp [ha]
        conv_lhs => rw [h1]
        ring
      · rw [Finset.prod_insert he]
        by_cases ha : α e = true <;> simp [boolAssign, ha, mul_assoc, mul_left_comm]

private theorem support_sum_subset {α β γ : Type*} [DecidableEq α] [AddCommMonoid β]
    (S : Finset γ) (g : γ → (α →₀ β)) :
    (S.sum g).support ⊆ S.biUnion fun c => (g c).support := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      intro x hx
      rw [Finset.sum_insert ha] at hx
      rcases Finset.mem_union.mp (Finsupp.support_add hx) with h1 | h2
      · exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_insert_self _ _, h1⟩
      · exact Finset.mem_biUnion.mpr
          (let ⟨c, hc, hcx⟩ := Finset.mem_biUnion.mp (ih h2); ⟨c, Finset.mem_insert_of_mem hc, hcx⟩)

/-- Every monomial `s ∈ (mlPoly F p).support` has cardinality `≤ polyDeg p`. -/
theorem card_le_of_mem_mlPoly_support {F : Type} [Field F] {N : Nat} {p : MvPolynomial (Fin N) F}
    {s : Finset (Fin N)} (hs : s ∈ (mlPoly F p).support) : s.card ≤ polyDeg p := by
  dsimp only [mlPoly, LinearMap.coe_mk, AddHom.coe_mk] at hs
  have hmem := Finset.mem_biUnion.mp (support_sum_subset p.support _ hs)
  obtain ⟨μ, hμ, hs_eq⟩ := hmem
  have hs1 : s = μ.support := Finset.mem_singleton.mp (Finsupp.support_single_subset hs_eq)
  subst hs1
  have hle_deg : μ.support.card ≤ μ.sum (fun _ k => k) := by
    have h1 : μ.support.card = μ.support.sum (fun _ => (1 : Nat)) := by simp
    rw [h1]
    refine Finset.sum_le_sum fun v hv => ?_
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  have hμ_deg : μ.sum (fun _ k => k) ≤ polyDeg p := MvPolynomial.le_totalDegree hμ
  omega

/-- Variable support of a multilinear monomial `s` inside `clausePoly` only mentions variables of `c`. -/
theorem mem_mlPoly_clausePoly_vars {F : Type} [Field F] {N : Nat} {c : Clause N}
    {s : Finset (Fin N)} (hs : s ∈ (mlPoly F (clausePoly F c)).support) {e : Fin N} (he : e ∈ s) :
    ∃ l ∈ c, l.var = e := by
  induction c generalizing s e with
  | nil =>
      have h1 : clausePoly F ([] : Clause N) = 1 := rfl
      rw [h1, ← MvPolynomial.C_1, ← MvPolynomial.monomial_zero', mlPoly_monomial,
        Finsupp.support_zero] at hs
      have h0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hs)
      subst h0
      cases he
  | cons l ls ih =>
      have hcp : clausePoly F (l :: ls) = litPoly F l * clausePoly F ls := by
        dsimp only [clausePoly, List.map_cons, List.prod_cons]; rfl
      rw [hcp] at hs
      have hl_cases : litPoly F l = 1 - MvPolynomial.X l.var ∨ litPoly F l = MvPolynomial.X l.var := by
        dsimp only [litPoly]; cases l.sign <;> simp
      rcases hl_cases with hl1 | hl2
      · rw [hl1, sub_mul, one_mul, map_sub, mlPoly_mul_X] at hs
        rcases Finset.mem_union.mp (Finsupp.support_sub hs) with hs1 | hs2
        · obtain ⟨l', hl', heq⟩ := ih hs1 he
          exact ⟨l', List.mem_cons_of_mem _ hl', heq⟩
        · dsimp only [mlMulVar, LinearMap.coe_mk, AddHom.coe_mk] at hs2
          have hb := Finset.mem_biUnion.mp (Finsupp.support_sum hs2)
          obtain ⟨t, ht, hst⟩ := hb
          have hs_eq := Finset.mem_singleton.mp (Finsupp.support_single_subset hst)
          subst hs_eq
          rcases Finset.mem_insert.mp he with rfl | het
          · exact ⟨l, List.mem_cons_self, rfl⟩
          · obtain ⟨l', hl', heq⟩ := ih ht het
            exact ⟨l', List.mem_cons_of_mem _ hl', heq⟩
      · rw [hl2, mlPoly_mul_X] at hs
        dsimp only [mlMulVar, LinearMap.coe_mk, AddHom.coe_mk] at hs
        have hb := Finset.mem_biUnion.mp (Finsupp.support_sum hs)
        obtain ⟨t, ht, hst⟩ := hb
        have hs_eq := Finset.mem_singleton.mp (Finsupp.support_single_subset hst)
        subst hs_eq
        rcases Finset.mem_insert.mp he with rfl | het
        · exact ⟨l, List.mem_cons_self, rfl⟩
        · obtain ⟨l', hl', heq⟩ := ih ht het
          exact ⟨l', List.mem_cons_of_mem _ hl', heq⟩

/-! ## Section 2: Expander-Closed Local Ideals & Monotonic Normal-Form Stability -/

private theorem graphReachIn_allow_end {n : Nat} {G : SimpleGraphSpec n} {allow : Fin n → Bool}
    {u v : Fin n} (h : GraphReachIn G allow u v) : allow v = true := by
  induction h with
  | refl ha => exact ha
  | step _ _ _ ih => exact ih

/-- Idempotence of `expanderClosure G`: closing `expanderClosure G S` adds no new vertices. -/
theorem expanderClosure_idem {n : Nat} (G : SimpleGraphSpec n) (S : List (Fin n))
    {v : Fin n} (hv : v ∈ expanderClosure G (expanderClosure G S)) :
    v ∈ expanderClosure G S := by
  by_contra hnv
  have h1 := (mem_expanderClosure_iff G (expanderClosure G S) v).mp hv
  rcases h1 with hv' | hlen
  · exact hnv hv'
  · have hv_prop := (mem_expanderClosure_iff G S v).not.mp hnv
    push Not at hv_prop
    have hv_gt : n / 2 < (compG G (fun w => decide (w ∉ S)) v).length := hv_prop.2
    have hsub : ∀ w ∈ compG G (fun w => decide (w ∉ S)) v,
        w ∈ compG G (fun w => decide (w ∉ expanderClosure G S)) v := fun w hw => by
      have hw_ncl : w ∉ expanderClosure G S := by
        intro hw_cl
        rcases (mem_expanderClosure_iff G S w).mp hw_cl with hwS | hwlen
        · obtain ⟨_, hreach⟩ := (mem_compG_iff_graphReachIn G _ v w).mp hw
          exact absurd hwS (of_decide_eq_true (graphReachIn_allow_end hreach))
        · have hlen_eq := compG_length_eq_of_mem G (fun z => decide (z ∉ S)) hw
          omega
      have hreach := expanderClosure_compl_connected G S hnv hw_ncl
      exact (mem_compG_iff_graphReachIn G _ v w).mpr ⟨decide_eq_true hnv, hreach⟩
    have hcard := mgt_nodup_length_le_of_subset _ _ (compG_nodup G _ v) hsub
    omega

/-- Vertex support of a multilinear edge monomial `s : Finset (Fin (n * n))`. -/
noncomputable def mgtVertsOfFinset {n : Nat} (s : Finset (Fin (n * n))) : List (Fin n) :=
  (List.finRange n).filter fun u =>
    s.toList.any fun e =>
      let p := decodeGtVar n e
      decide (p.1 = u ∨ p.2 = u)

/-- `mgtVertsOfFinset s` is duplicate-free. -/
theorem mgtVertsOfFinset_nodup {n : Nat} (s : Finset (Fin (n * n))) :
    (mgtVertsOfFinset s).Nodup :=
  (List.nodup_finRange n).filter _

/-- Vertex `u` lies in `mgtVertsOfFinset s` iff `u` is an endpoint of some edge variable in `s`. -/
theorem mem_mgtVertsOfFinset_iff {n : Nat} (s : Finset (Fin (n * n))) (u : Fin n) :
    u ∈ mgtVertsOfFinset s ↔
      ∃ e ∈ s, (decodeGtVar n e).1 = u ∨ (decodeGtVar n e).2 = u := by
  dsimp only [mgtVertsOfFinset]
  rw [List.mem_filter]
  simp only [List.any_eq_true, decide_eq_true_eq, Finset.mem_toList]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨List.mem_finRange u, h⟩⟩

/-- Each edge in `s` contributes at most two endpoints, so `(mgtVertsOfFinset s).length ≤ 2 * s.card`. -/
theorem mgtVertsOfFinset_length_le {n : Nat} (s : Finset (Fin (n * n))) :
    (mgtVertsOfFinset s).length ≤ 2 * s.card := by
  let edgeVerts : Fin (n * n) → List (Fin n) := fun e =>
    let p := decodeGtVar n e
    [p.1, p.2]
  have hsub : ∀ u ∈ mgtVertsOfFinset s, u ∈ s.toList.flatMap edgeVerts := by
    intro u hu
    obtain ⟨e, he, hor⟩ := (mem_mgtVertsOfFinset_iff s u).mp hu
    refine List.mem_flatMap.mpr ⟨e, Finset.mem_toList.mpr he, ?_⟩
    rcases hor with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  have hle := mgt_nodup_length_le_of_subset _ _ (mgtVertsOfFinset_nodup s) hsub
  have hflat : (s.toList.flatMap edgeVerts).length = 2 * s.toList.length := by
    induction s.toList with
    | nil => simp
    | cons e es ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, ih]
        simp only [edgeVerts, List.length_cons, List.length_nil]
        omega
  rw [hflat, Finset.length_toList] at hle
  exact hle

/-- Expander closure `expanderClosure G (mgtVertsOfFinset s)` of monomial `s`. -/
noncomputable def mgtClosure {n : Nat} (G : SimpleGraphSpec n) (s : Finset (Fin (n * n))) :
    List (Fin n) :=
  expanderClosure G (mgtVertsOfFinset s)

/-- Edge variable `e` has both endpoints inside vertex list `B`. -/
def inVerts {n : Nat} (B : List (Fin n)) (e : Fin (n * n)) : Bool :=
  decide ((decodeGtVar n e).1 ∈ B && (decodeGtVar n e).2 ∈ B)

/-- Every edge variable `e ∈ s` has both endpoints inside `mgtClosure G s`. -/
theorem mem_mgtClosure_of_inVerts {n : Nat} {G : SimpleGraphSpec n}
    {s : Finset (Fin (n * n))} {e : Fin (n * n)} (he : e ∈ s) :
    inVerts (mgtClosure G s) e = true := by
  dsimp only [inVerts, mgtClosure]
  rw [decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨subset_expanderClosure G _ ((mem_mgtVertsOfFinset_iff s _).mpr ⟨e, he, Or.inl rfl⟩),
    subset_expanderClosure G _ ((mem_mgtVertsOfFinset_iff s _).mpr ⟨e, he, Or.inr rfl⟩)⟩

/-- Local graph-ordering validity `ValidOn G B α`: `α` encodes a strict partial order
(diagonal false, asymmetry, transitivity) with no local maximum at interior vertices of `B`. -/
structure ValidOn {n : Nat} (G : SimpleGraphSpec n) (B : List (Fin n))
    (α : Fin (n * n) → Bool) : Prop where
  asym : ∀ i j : Fin n, i ≠ j → ¬ (α (gtVar n i j) = true ∧ α (gtVar n j i) = true)
  trans : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
    α (gtVar n i j) = true → α (gtVar n j k) = true → α (gtVar n i k) = true
  no_max : ∀ u : Fin n, u ∈ B → (∀ v ∈ nbrs G u, v ∈ B) →
    ∃ v ∈ nbrs G u, α (gtVar n u v) = true
  diag_false : ∀ i : Fin n, α (gtVar n i i) = false

/-- Every strict total order ranking `rk` that avoids local maxima inside `B` satisfies `ValidOn G B`. -/
theorem validOn_of_ranking {n : Nat} (G : SimpleGraphSpec n) (B : List (Fin n))
    (rk : Fin n → Nat)
    (hnomax : ∀ u ∈ B, ∃ v ∈ nbrs G u, rk u < rk v) :
    ValidOn G B (fun e => let p := decodeGtVar n e; if p.1 = p.2 then false else decide (rk p.1 < rk p.2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij ⟨h1, h2⟩
    simp only [decodeGtVar_gtVar, hij, hij.symm, ↓reduceIte, decide_eq_true_eq] at h1 h2
    omega
  · intro i j k hij hjk hik h1 h2
    simp only [decodeGtVar_gtVar, hij, hjk, hik, ↓reduceIte, decide_eq_true_eq] at h1 h2 ⊢
    omega
  · intro u hu _
    obtain ⟨v, hv, hlt⟩ := hnomax u hu
    have huv : u ≠ v := fun heq => by subst heq; exact self_not_mem_nbrs G u hv
    refine ⟨v, hv, ?_⟩
    simp only [decodeGtVar_gtVar, huv, ↓reduceIte, decide_eq_true_eq]
    exact hlt
  · intro i
    simp [decodeGtVar_gtVar]

/-- Monotone inclusion of `ValidOn G B`: shrinking `B` preserves `ValidOn`. -/
theorem validOn_mono {n : Nat} (G : SimpleGraphSpec n) {B1 B2 : List (Fin n)}
    (hsub : ∀ x ∈ B1, x ∈ B2) {α : Fin (n * n) → Bool} (hα : ValidOn G B2 α) :
    ValidOn G B1 α :=
  ⟨hα.asym, hα.trans,
    fun u hu hall => hα.no_max u (hsub u hu) fun v hv => hsub v (hall v hv), hα.diag_false⟩

/-- Extension theorem for `ValidOn`: whenever `S1 ⊆ expanderClosure G S2` and
`4 * (C_exp + 1) * S2.length ≤ n`, every `ValidOn G (expanderClosure G S1) α1` extends
outside `expanderClosure G S1 × expanderClosure G S1` via `extVal` to `ValidOn G (expanderClosure G S2)`. -/
theorem validOn_ext {n C_exp : Nat} (G : SimpleGraphSpec n) {S1 S2 : List (Fin n)}
    (hsub : ∀ x ∈ S1, x ∈ expanderClosure G S2) (hn : 1 ≤ n) (hexp : IsGraphVertexExpander G C_exp)
    (hbound : 4 * (C_exp + 1) * S2.length ≤ n) :
    ∃ extVal : Fin (n * n) → Bool,
      ∀ {α1 : Fin (n * n) → Bool}, ValidOn G (expanderClosure G S1) α1 →
        ValidOn G (expanderClosure G S2)
          (fun e => if inVerts (expanderClosure G S1) e then α1 e else extVal e) := by
  set B1 := expanderClosure G S1
  set B2 := expanderClosure G S2
  have hBsub : ∀ z ∈ B1, z ∈ B2 := fun z hz =>
    expanderClosure_idem G S2 (expanderClosure_mono G hsub hz)
  obtain ⟨r0, hr0⟩ := expanderClosure_compl_nonempty G S2 hn hexp hbound
  set roots := (List.finRange n).filter fun w => decide (w ∉ B2)
  set allow := fun w : Fin n => decide (w ∉ B1)
  have hr0_roots : r0 ∈ roots := List.mem_filter.mpr ⟨List.mem_finRange r0, decide_eq_true hr0⟩
  have hdist_le : ∀ x ∈ B2, x ∉ B1 → bfsDist G allow roots x ≤ n := fun x _ hxB1 => by
    have hr0_nB1 : r0 ∉ B1 := fun hr0B => hr0 (hBsub r0 hr0B)
    have hreach := expanderClosure_compl_connected G S1 hr0_nB1 hxB1
    have hx_comp : x ∈ compG G allow r0 :=
      (mem_compG_iff_graphReachIn G allow r0 x).mpr ⟨decide_eq_true hr0_nB1, hreach⟩
    exact bfsDist_le_n_of_mem_compG G allow roots hr0_roots hx_comp
  have hdist_pos : ∀ x : Fin n, x ∈ B2 → 0 < bfsDist G allow roots x := fun x hxB2 => by
    by_contra hz
    have hz0 : bfsDist G allow roots x = 0 := by omega
    have hrt := ((bfsDist_eq_zero_iff G allow roots x).mp hz0).2
    dsimp only [roots] at hrt
    exact of_decide_eq_true (List.mem_filter.mp hrt).2 hxB2
  let rk_ext : Fin n → Nat := fun x =>
    if x ∈ B2 then (n - bfsDist G allow roots x) * (n + 1) + x.val
    else (n + 1) * (n + 1) + x.val
  have hrk_lt : ∀ x : Fin n, x ∈ B2 →
      (n - bfsDist G allow roots x) * (n + 1) + x.val < (n + 1) * (n + 1) := by
    intro x _
    have hsub_le : n - bfsDist G allow roots x ≤ n := Nat.sub_le n _
    have hxlt : x.val < n + 1 := Nat.lt_trans x.isLt (Nat.lt_succ_self n)
    have hmul : (n - bfsDist G allow roots x) * (n + 1) ≤ n * (n + 1) :=
      Nat.mul_le_mul_right (n + 1) hsub_le
    have hsq : n * (n + 1) + (n + 1) = (n + 1) * (n + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  let extVal : Fin (n * n) → Bool := fun e =>
    let p := decodeGtVar n e
    if p.1 = p.2 then false
    else if p.1 ∈ B1 then (if p.2 ∈ B1 then false else true)
    else if p.2 ∈ B1 then false
    else decide (rk_ext p.1 < rk_ext p.2)
  refine ⟨extVal, fun {α1} hα1 => ?_⟩
  let α2 : Fin (n * n) → Bool := fun e => if inVerts B1 e then α1 e else extVal e
  change ValidOn G B2 α2
  have hα2_val : ∀ i j : Fin n, i ≠ j →
      (i ∈ B1 → j ∈ B1 → α2 (gtVar n i j) = α1 (gtVar n i j)) ∧
      (i ∈ B1 → j ∉ B1 → α2 (gtVar n i j) = true) ∧
      (i ∉ B1 → j ∈ B1 → α2 (gtVar n i j) = false) ∧
      (i ∉ B1 → j ∉ B1 → α2 (gtVar n i j) = decide (rk_ext i < rk_ext j)) := by
    intro i j hij
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hi hj
      have hin : inVerts B1 (gtVar n i j) = true := by
        dsimp only [inVerts]; simp [decodeGtVar_gtVar, hi, hj]
      simp only [α2, hin, ↓reduceIte]
    · intro hi hj
      have hin : inVerts B1 (gtVar n i j) = false := by
        dsimp only [inVerts]; simp [decodeGtVar_gtVar, hi, hj]
      simp only [α2, hin, Bool.false_eq_true, ↓reduceIte, extVal, decodeGtVar_gtVar, hij, hi, hj]
    · intro hi hj
      have hin : inVerts B1 (gtVar n i j) = false := by
        dsimp only [inVerts]; simp [decodeGtVar_gtVar, hi, hj]
      simp only [α2, hin, Bool.false_eq_true, ↓reduceIte, extVal, decodeGtVar_gtVar, hij, hi, hj]
    · intro hi hj
      have hin : inVerts B1 (gtVar n i j) = false := by
        dsimp only [inVerts]; simp [decodeGtVar_gtVar, hi, hj]
      simp only [α2, hin, Bool.false_eq_true, ↓reduceIte, extVal, decodeGtVar_gtVar, hij, hi, hj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij ⟨h1, h2⟩
    by_cases hi : i ∈ B1 <;> by_cases hj : j ∈ B1
    · rw [(hα2_val i j hij).1 hi hj] at h1
      rw [(hα2_val j i hij.symm).1 hj hi] at h2
      exact hα1.asym i j hij ⟨h1, h2⟩
    · rw [(hα2_val j i hij.symm).2.2.1 hj hi] at h2; cases h2
    · rw [(hα2_val i j hij).2.2.1 hi hj] at h1; cases h1
    · rw [(hα2_val i j hij).2.2.2 hi hj] at h1
      rw [(hα2_val j i hij.symm).2.2.2 hj hi] at h2
      simp only [decide_eq_true_eq] at h1 h2
      omega
  · intro i j k hij hjk hik h1 h2
    by_cases hi : i ∈ B1
    · by_cases hk : k ∈ B1
      · by_cases hj : j ∈ B1
        · rw [(hα2_val i j hij).1 hi hj] at h1
          rw [(hα2_val j k hjk).1 hj hk] at h2
          rw [(hα2_val i k hik).1 hi hk]
          exact hα1.trans i j k hij hjk hik h1 h2
        · rw [(hα2_val j k hjk).2.2.1 hj hk] at h2; cases h2
      · exact (hα2_val i k hik).2.1 hi hk
    · by_cases hj : j ∈ B1
      · rw [(hα2_val i j hij).2.2.1 hi hj] at h1; cases h1
      · by_cases hk : k ∈ B1
        · rw [(hα2_val j k hjk).2.2.1 hj hk] at h2; cases h2
        · rw [(hα2_val i j hij).2.2.2 hi hj] at h1
          rw [(hα2_val j k hjk).2.2.2 hj hk] at h2
          rw [(hα2_val i k hik).2.2.2 hi hk]
          simp only [decide_eq_true_eq] at h1 h2 ⊢
          omega
  · intro u huB2 hall_nbrs
    by_cases huB1 : u ∈ B1
    · by_cases h_out : ∃ v ∈ nbrs G u, v ∉ B1
      · obtain ⟨v, hv, hv_nB1⟩ := h_out
        have huv : u ≠ v := fun heq => by subst heq; exact self_not_mem_nbrs G u hv
        exact ⟨v, hv, (hα2_val u v huv).2.1 huB1 hv_nB1⟩
      · have hall_B1 : ∀ v ∈ nbrs G u, v ∈ B1 := fun v hv => by
          by_contra hnv; exact h_out ⟨v, hv, hnv⟩
        obtain ⟨v, hv, hv_val⟩ := hα1.no_max u huB1 hall_B1
        have huv : u ≠ v := fun heq => by subst heq; exact self_not_mem_nbrs G u hv
        refine ⟨v, hv, ?_⟩
        rw [(hα2_val u v huv).1 huB1 (hall_B1 v hv)]
        exact hv_val
    · have hd_le := hdist_le u huB2 huB1
      have hd_pos := hdist_pos u huB2
      obtain ⟨v, hadj_vu, hv_allow, hstep⟩ := bfsDist_pos_nbr G allow roots hd_pos hd_le
      have hadj_uv : G.adj u v = true := (G.symm v u).symm ▸ hadj_vu
      have hv_nbr : v ∈ nbrs G u := (mem_nbrs_iff G u v).mpr hadj_uv
      have hvB1 : v ∉ B1 := of_decide_eq_true hv_allow
      have huv : u ≠ v := fun heq => by subst heq; exact self_not_mem_nbrs G u hv_nbr
      refine ⟨v, hv_nbr, ?_⟩
      rw [(hα2_val u v huv).2.2.2 huB1 hvB1]
      rw [decide_eq_true_eq]
      dsimp only [rk_ext]
      simp only [huB2, ↓reduceIte]
      by_cases hvB2 : v ∈ B2
      · simp only [hvB2, ↓reduceIte]
        have hsub_lt : n - bfsDist G allow roots u + 1 ≤ n - bfsDist G allow roots v := by omega
        have hmul : (n - bfsDist G allow roots u + 1) * (n + 1) ≤
            (n - bfsDist G allow roots v) * (n + 1) :=
          Nat.mul_le_mul_right (n + 1) hsub_lt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have hult : u.val < n + 1 := Nat.lt_trans u.isLt (Nat.lt_succ_self n)
        omega
      · simp only [hvB2, ↓reduceIte]
        exact Nat.lt_of_lt_of_le (hrk_lt u huB2) (Nat.le_add_right _ _)
  · intro i
    by_cases hin : inVerts B1 (gtVar n i i) = true
    · simp only [α2, hin, ↓reduceIte]; exact hα1.diag_false i
    · have hin' : inVerts B1 (gtVar n i i) = false := Bool.eq_false_iff.mpr hin
      simp [α2, hin', extVal, decodeGtVar_gtVar]

/-- Whenever `4 * (C_exp + 1) * S.length ≤ n` and `1 ≤ n`, `ValidOn G (expanderClosure G S)` is
inhabited. -/
theorem validOn_of_expanderClosure {n C_exp : Nat} (G : SimpleGraphSpec n) (S : List (Fin n))
    (hn : 1 ≤ n) (hexp : IsGraphVertexExpander G C_exp)
    (hbound : 4 * (C_exp + 1) * S.length ≤ n) :
    ∃ α : Fin (n * n) → Bool, ValidOn G (expanderClosure G S) α := by
  have hB0 : expanderClosure G [] = [] := by
    have hle := expanderClosure_length_le G [] hexp (by simp)
    simp at hle
    exact hle
  have hα0 : ValidOn G (expanderClosure G [])
      (fun e => let p := decodeGtVar n e; if p.1 = p.2 then false else decide (p.1.val < p.2.val)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij ⟨h1, h2⟩
      simp only [decodeGtVar_gtVar, hij, hij.symm, ↓reduceIte, decide_eq_true_eq] at h1 h2
      omega
    · intro i j k hij hjk hik h1 h2
      simp only [decodeGtVar_gtVar, hij, hjk, hik, ↓reduceIte, decide_eq_true_eq] at h1 h2 ⊢
      omega
    · intro u hu; rw [hB0] at hu; cases hu
    · intro i; simp [decodeGtVar_gtVar]
  obtain ⟨extVal, hext⟩ := validOn_ext G (S1 := []) (S2 := S) (fun _ hx => by cases hx) hn hexp hbound
  exact ⟨_, hext hα0⟩

/-- Local zero-ideal `MgtLocalIdeal F G B` of multilinear polynomials supported on `B × B`
that vanish on all `ValidOn G B` assignments. -/
def MgtLocalIdeal (F : Type) [Field F] {n : Nat} (G : SimpleGraphSpec n) (B : List (Fin n)) :
    Submodule F (MLPolyF F (n * n)) where
  carrier := { f | (∀ s ∈ f.support, ∀ e ∈ s, inVerts B e = true) ∧
    (∀ α : Fin (n * n) → Bool, ValidOn G B α → mlEval F α f = 0) }
  zero_mem' := ⟨(fun _ hs => by cases hs), fun _ _ => map_zero _⟩
  add_mem' hf hg := ⟨fun s hs => by
    rcases Finset.mem_union.mp (Finsupp.support_add hs) with hs1 | hs2
    · exact hf.1 s hs1
    · exact hg.1 s hs2,
    fun α hα => by rw [map_add, hf.2 α hα, hg.2 α hα, add_zero]⟩
  smul_mem' c f hf := ⟨fun s hs => hf.1 s (Finsupp.support_smul hs),
    fun α hα => by rw [map_smul, hf.2 α hα, smul_zero]⟩

private theorem mem_mgtLocalIdeal_iff (F : Type) [Field F] {n : Nat} (G : SimpleGraphSpec n)
    (B : List (Fin n)) (f : MLPolyF F (n * n)) :
    f ∈ MgtLocalIdeal F G B ↔
      (∀ s ∈ f.support, ∀ e ∈ s, inVerts B e = true) ∧
      (∀ α : Fin (n * n) → Bool, ValidOn G B α → mlEval F α f = 0) :=
  Iff.rfl

/-- A multilinear monomial `s` is reducible modulo `MgtLocalIdeal F G B` if `s` is supported on
`B × B` and equals a strictly `mlWeight`-smaller polynomial modulo `MgtLocalIdeal F G B`. -/
def mlRed (F : Type) [Field F] {n : Nat} (G : SimpleGraphSpec n) (B : List (Fin n))
    (s : Finset (Fin (n * n))) : Prop :=
  (∀ e ∈ s, inVerts B e = true) ∧
  ∃ f ∈ MgtLocalIdeal F G B, f s = 1 ∧ ∀ z ∈ f.support, z ≠ s → mlWeight z < mlWeight s

/-- Graded normal form `mlNF F G B s` of multilinear monomial `s` modulo `MgtLocalIdeal F G B`. -/
noncomputable def mlNF (F : Type) [Field F] {n : Nat} (G : SimpleGraphSpec n)
    (B : List (Fin n)) (s : Finset (Fin (n * n))) : MLPolyF F (n * n) :=
  if _hs : ∀ e ∈ s, inVerts B e = true then
    if hr : ∃ f ∈ MgtLocalIdeal F G B,
        f s = 1 ∧ ∀ z ∈ f.support, z ≠ s → mlWeight z < mlWeight s then
      let f := hr.choose
      (f.support.erase s).attach.sum fun z => (-(f z.1)) • mlNF F G B z.1
    else
      Finsupp.single s 1
  else
    0
termination_by mlWeight s
decreasing_by
  exact hr.choose_spec.2.2 z.1 (Finset.mem_of_mem_erase z.2) (Finset.ne_of_mem_erase z.2)

private theorem mlNF_of_red (F : Type) [Field F] {n : Nat} (G : SimpleGraphSpec n)
    (B : List (Fin n)) (s : Finset (Fin (n * n))) (hs : ∀ e ∈ s, inVerts B e = true)
    (hr : ∃ f ∈ MgtLocalIdeal F G B,
        f s = 1 ∧ ∀ z ∈ f.support, z ≠ s → mlWeight z < mlWeight s) :
    mlNF F G B s =
      (hr.choose.support.erase s).sum fun z => (-(hr.choose z)) • mlNF F G B z := by
  conv_lhs => unfold mlNF
  split_ifs
  exact Finset.sum_attach _ fun z => (-(hr.choose z)) • mlNF F G B z

private theorem mlNF_of_not_red (F : Type) [Field F] {n : Nat} (G : SimpleGraphSpec n)
    (B : List (Fin n)) (s : Finset (Fin (n * n))) (hs : ∀ e ∈ s, inVerts B e = true)
    (hr : ¬ ∃ f ∈ MgtLocalIdeal F G B,
        f s = 1 ∧ ∀ z ∈ f.support, z ≠ s → mlWeight z < mlWeight s) :
    mlNF F G B s = Finsupp.single s 1 := by
  conv_lhs => unfold mlNF
  split_ifs
  rfl

private theorem mlNF_of_not_mem (F : Type) [Field F] {n : Nat} (G : SimpleGraphSpec n)
    (B : List (Fin n)) (s : Finset (Fin (n * n))) (hs : ¬ ∀ e ∈ s, inVerts B e = true) :
    mlNF F G B s = 0 := by
  conv_lhs => unfold mlNF
  split_ifs
  rfl

/-- `F`-linear extension of `mlNF F G B` to `MLPolyF F (n * n)`. -/
noncomputable def mlNFLin (F : Type) [Field F] {n : Nat} (G : SimpleGraphSpec n)
    (B : List (Fin n)) : MLPolyF F (n * n) →ₗ[F] MLPolyF F (n * n) where
  toFun p := p.sum fun s c => c • mlNF F G B s
  map_add' _ _ :=
    Finsupp.sum_add_index' (fun _ => zero_smul F _) fun _ _ _ => add_smul _ _ _
  map_smul' a p := by
    dsimp only [RingHom.id_apply, Finsupp.sum]
    rw [Finset.sum_subset Finsupp.support_smul (fun s _ hns => by
        rw [Finsupp.notMem_support_iff.mp hns, zero_smul]),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finsupp.coe_smul, Pi.smul_apply, smul_assoc]

/-- Evaluating `mlNFLin F G B` on a single monomial `c * s` scales `mlNF F G B s` by `c`. -/
theorem mlNFLin_single (F : Type) [Field F] {n : Nat} (G : SimpleGraphSpec n)
    (B : List (Fin n)) (s : Finset (Fin (n * n))) (c : F) :
    mlNFLin F G B (Finsupp.single s c) = c • mlNF F G B s := by
  dsimp only [mlNFLin, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finsupp.sum_single_index (zero_smul F _)

private theorem mlNF_props (F : Type) [Field F] {n : Nat} (G : SimpleGraphSpec n)
    (B : List (Fin n)) (s : Finset (Fin (n * n))) :
    (∀ r ∈ (mlNF F G B s).support,
      (∀ e ∈ r, inVerts B e = true) ∧ mlWeight r ≤ mlWeight s ∧ ¬ mlRed F G B r) ∧
    ((∀ e ∈ s, inVerts B e = true) →
      Finsupp.single s 1 - mlNF F G B s ∈ MgtLocalIdeal F G B) := by
  induction hs_ind : mlWeight s using Nat.strong_induction_on generalizing s with
  | h k ih =>
      by_cases hs : ∀ e ∈ s, inVerts B e = true
      · by_cases hr : ∃ f ∈ MgtLocalIdeal F G B,
            f s = 1 ∧ ∀ z ∈ f.support, z ≠ s → mlWeight z < mlWeight s
        · rw [mlNF_of_red F G B s hs hr]
          set f := hr.choose
          have hfI : f ∈ MgtLocalIdeal F G B := hr.choose_spec.1
          have hfs : f s = 1 := hr.choose_spec.2.1
          have hflt : ∀ z ∈ f.support, z ≠ s → mlWeight z < mlWeight s := hr.choose_spec.2.2
          have hih_z : ∀ z ∈ f.support.erase s,
              (∀ r ∈ (mlNF F G B z).support,
                (∀ e ∈ r, inVerts B e = true) ∧ mlWeight r ≤ mlWeight z ∧ ¬ mlRed F G B r) ∧
              Finsupp.single z 1 - mlNF F G B z ∈ MgtLocalIdeal F G B := by
            intro z hz
            have hlt_z : mlWeight z < mlWeight s :=
              hflt z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz)
            have h1 := ih (mlWeight z) (hs_ind ▸ hlt_z) z rfl
            have hz_in : ∀ e ∈ z, inVerts B e = true := hfI.1 z (Finset.mem_of_mem_erase hz)
            exact ⟨h1.1, h1.2 hz_in⟩
          refine ⟨?_, ?_⟩
          · intro r hr_supp
            have hmem := Finset.mem_biUnion.mp (support_sum_subset (f.support.erase s) _ hr_supp)
            obtain ⟨z, hz, hrz⟩ := hmem
            have hrz' := Finsupp.support_smul hrz
            obtain ⟨hr_in, hr_le, hr_irr⟩ := (hih_z z hz).1 r hrz'
            have hlt_z : mlWeight z < mlWeight s :=
              hflt z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz)
            exact ⟨hr_in, hs_ind ▸ Nat.le_trans hr_le (Nat.le_of_lt hlt_z), hr_irr⟩
          · intro _
            have hsum_eq : f = Finsupp.single s 1 +
                (f.support.erase s).sum fun z => Finsupp.single z (f z) := by
              ext y
              simp only [Finsupp.add_apply, Finsupp.finsetSum_apply]
              by_cases hys : y = s
              · rw [hys]
                simp only [Finsupp.single_eq_same, hfs]
                rw [Finset.sum_eq_zero]
                · rw [add_zero]
                · intro z hz
                  simp [Finsupp.single_apply, Finset.ne_of_mem_erase hz]
              · simp only [Finsupp.single_apply, Ne.symm hys, ↓reduceIte, zero_add]
                by_cases hyf : y ∈ f.support
                · have hy_er : y ∈ f.support.erase s := Finset.mem_erase.mpr ⟨hys, hyf⟩
                  rw [Finset.sum_eq_single y]
                  · simp
                  · intro z _ hzy; simp [Finsupp.single_apply, hzy]
                  · intro hny; exact absurd hy_er hny
                · rw [Finsupp.notMem_support_iff.mp hyf, Finset.sum_eq_zero]
                  intro z hz
                  have hzy : z ≠ y := fun heq => hyf (heq ▸ Finset.mem_of_mem_erase hz)
                  simp [Finsupp.single_apply, hzy]
            have hdiff : Finsupp.single s 1 -
                ((f.support.erase s).sum fun z => (-(f z)) • mlNF F G B z) =
                f + (f.support.erase s).sum fun z =>
                  (-(f z)) • (Finsupp.single z 1 - mlNF F G B z) := by
              conv_lhs => rw [show Finsupp.single s (1 : F) = f -
                ((f.support.erase s).sum fun z => Finsupp.single z (f z)) from eq_sub_of_add_eq hsum_eq.symm]
              rw [sub_eq_add_neg (f - _), sub_eq_add_neg f _, add_assoc]
              congr 1
              rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [← Finsupp.single_neg, smul_sub, Finsupp.smul_single, smul_eq_mul, neg_mul,
                mul_one, neg_smul, sub_eq_add_neg, neg_neg]
            rw [hdiff]
            refine (MgtLocalIdeal F G B).add_mem hfI ((MgtLocalIdeal F G B).sum_mem fun z hz => ?_)
            exact (MgtLocalIdeal F G B).smul_mem (-(f z)) (hih_z z hz).2
        · rw [mlNF_of_not_red F G B s hs hr]
          refine ⟨fun r hr_supp => ?_, fun _ => ?_⟩
          · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hr_supp)
            exact ⟨hs, hs_ind ▸ Nat.le_refl _, fun ⟨_, h⟩ => hr h⟩
          · rw [sub_self]; exact (MgtLocalIdeal F G B).zero_mem
      · rw [mlNF_of_not_mem F G B s hs]
        exact ⟨(fun _ hr => by cases hr), fun hs' => absurd hs' hs⟩

/-- Every monomial appearing in `mlNF F G B s` uses only edge variables inside `B × B`. -/
theorem mlNF_supp_inVerts (F : Type) [Field F] {n : Nat} (G : SimpleGraphSpec n)
    (B : List (Fin n)) (s : Finset (Fin (n * n))) {r : Finset (Fin (n * n))}
    (hr : r ∈ (mlNF F G B s).support) : ∀ e ∈ r, inVerts B e = true :=
  ((mlNF_props F G B s).1 r hr).1

/-- Every monomial appearing in `mlNF F G B s` has `mlWeight ≤ mlWeight s` and is irreducible. -/
theorem mlNF_supp_le (F : Type) [Field F] {n : Nat} (G : SimpleGraphSpec n)
    (B : List (Fin n)) (s : Finset (Fin (n * n))) {r : Finset (Fin (n * n))}
    (hr : r ∈ (mlNF F G B s).support) : mlWeight r ≤ mlWeight s ∧ ¬ mlRed F G B r :=
  ⟨((mlNF_props F G B s).1 r hr).2.1, ((mlNF_props F G B s).1 r hr).2.2⟩

/-- Subtracting `mlNF F G B s` from monomial `s` (supported in `B × B`) lies in `MgtLocalIdeal F G B`. -/
theorem mlNF_sub_mem (F : Type) [Field F] {n : Nat} (G : SimpleGraphSpec n)
    (B : List (Fin n)) {s : Finset (Fin (n * n))} (hs : ∀ e ∈ s, inVerts B e = true) :
    Finsupp.single s 1 - mlNF F G B s ∈ MgtLocalIdeal F G B :=
  (mlNF_props F G B s).2 hs

/-- For every `p` supported on `B × B`, `p - mlNFLin F G B p` belongs to `MgtLocalIdeal F G B`. -/
theorem mlNFLin_sub_mem (F : Type) [Field F] {n : Nat} (G : SimpleGraphSpec n)
    (B : List (Fin n)) {p : MLPolyF F (n * n)}
    (hp : ∀ s ∈ p.support, ∀ e ∈ s, inVerts B e = true) :
    p - mlNFLin F G B p ∈ MgtLocalIdeal F G B := by
  have hgen : ∀ (S : Finset (Finset (Fin (n * n)))) (q : MLPolyF F (n * n)),
      q.support ⊆ S → (∀ s ∈ q.support, ∀ e ∈ s, inVerts B e = true) →
      q - mlNFLin F G B q ∈ MgtLocalIdeal F G B := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro q hq _
        have hq0 : q = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hq)
        subst hq0; simp [(MgtLocalIdeal F G B).zero_mem]
    | @insert a S ha ih =>
        intro q hq_sub hq_in
        let q' := q - Finsupp.single a (q a)
        have hq'_sub : q'.support ⊆ S := fun s hs => by
          have hne : s ≠ a := fun heq => by
            subst heq
            have : q' s = 0 := by simp [q']
            exact Finsupp.mem_support_iff.mp hs this
          have hqs : s ∈ q.support := by
            have := Finsupp.support_sub hs
            rcases Finset.mem_union.mp this with h1 | h2
            · exact h1
            · exact absurd (Finset.mem_singleton.mp (Finsupp.support_single_subset h2)) hne
          exact Finset.mem_of_mem_insert_of_ne (hq_sub hqs) hne
        have hq'_in : ∀ s ∈ q'.support, ∀ e ∈ s, inVerts B e = true := fun s hs => by
          have hne : s ≠ a := fun heq => by
            subst heq; exact Finsupp.mem_support_iff.mp hs (by simp [q'])
          have hqs : s ∈ q.support := by
            rcases Finset.mem_union.mp (Finsupp.support_sub hs) with h1 | h2
            · exact h1
            · exact absurd (Finset.mem_singleton.mp (Finsupp.support_single_subset h2)) hne
          exact hq_in s hqs
        have hih := ih q' hq'_sub hq'_in
        have ha_mem : Finsupp.single a (q a) - mlNFLin F G B (Finsupp.single a (q a)) ∈
            MgtLocalIdeal F G B := by
          by_cases ha_s : a ∈ q.support
          · have hain := hq_in a ha_s
            have hs_eq : Finsupp.single a (q a) = (q a) • Finsupp.single a 1 := by
              simp [Finsupp.smul_single]
            rw [mlNFLin_single, hs_eq, ← smul_sub]
            exact (MgtLocalIdeal F G B).smul_mem (q a) (mlNF_sub_mem F G B hain)
          · have ha0 : q a = 0 := Finsupp.notMem_support_iff.mp ha_s
            rw [ha0, Finsupp.single_zero, map_zero, sub_zero]
            exact (MgtLocalIdeal F G B).zero_mem
        have hq_eq : q = q' + Finsupp.single a (q a) := by simp [q']
        have hres : q - mlNFLin F G B q =
            (q' - mlNFLin F G B q') +
            (Finsupp.single a (q a) - mlNFLin F G B (Finsupp.single a (q a))) := by
          conv_lhs => rw [hq_eq, map_add]
          abel
        rw [hres]
        exact (MgtLocalIdeal F G B).add_mem hih ha_mem
  exact hgen p.support p (Finset.Subset.refl _) hp

/-- Linear normal form `mlNFLin F G B` annihilates every polynomial in `MgtLocalIdeal F G B`. -/
theorem mlNFLin_eq_zero_of_mem (F : Type) [Field F] {n : Nat} (G : SimpleGraphSpec n)
    (B : List (Fin n)) {f : MLPolyF F (n * n)} (hf : f ∈ MgtLocalIdeal F G B) :
    mlNFLin F G B f = 0 := by
  set g := mlNFLin F G B f
  have hgI : g ∈ MgtLocalIdeal F G B := by
    have hsub := mlNFLin_sub_mem F G B hf.1
    have hdiff : g = f - (f - g) := by abel
    rw [hdiff]
    exact (MgtLocalIdeal F G B).sub_mem hf hsub
  have hg_irr : ∀ r ∈ g.support, ¬ mlRed F G B r := fun r hr => by
    dsimp only [g, mlNFLin, LinearMap.coe_mk, AddHom.coe_mk] at hr
    obtain ⟨s, _, hrs⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hr)
    exact (mlNF_supp_le F G B s (Finsupp.support_smul hrs)).2
  by_contra hne
  have hsupp_ne : g.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  let wts := g.support.image mlWeight
  have hwts_ne : wts.Nonempty := Finset.Nonempty.image hsupp_ne _
  let k := wts.max' hwts_ne
  obtain ⟨m, hm_supp, hmk⟩ := Finset.mem_image.mp (Finset.max'_mem wts hwts_ne)
  have hm_nz : g m ≠ 0 := Finsupp.mem_support_iff.mp hm_supp
  let h := (g m)⁻¹ • g
  have hhI : h ∈ MgtLocalIdeal F G B := (MgtLocalIdeal F G B).smul_mem _ hgI
  have hhm : h m = 1 := by simp [h, inv_mul_cancel₀ hm_nz]
  have hhlt : ∀ z ∈ h.support, z ≠ m → mlWeight z < mlWeight m := fun z hz hzm => by
    have hzg : z ∈ g.support := Finsupp.support_smul hz
    have hle : mlWeight z ≤ mlWeight m := by
      rw [hmk]; exact Finset.le_max' wts _ (Finset.mem_image_of_mem _ hzg)
    have hne_w : mlWeight z ≠ mlWeight m := fun heq => hzm (mlWeight_inj heq)
    omega
  exact hg_irr m hm_supp ⟨hgI.1 m hm_supp, h, hhI, hhm, hhlt⟩

/-- Linear normal form `mlNFLin F G B` acts as the identity on irreducible polynomials over `B × B`. -/
theorem mlNFLin_eq_self_of_irr (F : Type) [Field F] {n : Nat} (G : SimpleGraphSpec n)
    (B : List (Fin n)) (p : MLPolyF F (n * n))
    (hin : ∀ r ∈ p.support, ∀ e ∈ r, inVerts B e = true)
    (hirr : ∀ r ∈ p.support, ¬ mlRed F G B r) :
    mlNFLin F G B p = p := by
  have hgen : ∀ (S : Finset (Finset (Fin (n * n)))) (q : MLPolyF F (n * n)),
      q.support ⊆ S → (∀ r ∈ q.support, ∀ e ∈ r, inVerts B e = true) →
      (∀ r ∈ q.support, ¬ mlRed F G B r) → mlNFLin F G B q = q := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro q hq _ _
        have hq0 : q = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hq)
        subst hq0; simp
    | @insert a S ha ih =>
        intro q hq_sub hq_in hq_irr
        let q' := q - Finsupp.single a (q a)
        have hq'_sub : q'.support ⊆ S := fun s hs => by
          have hne : s ≠ a := fun heq => by subst heq; exact Finsupp.mem_support_iff.mp hs (by simp [q'])
          have hqs : s ∈ q.support := by
            rcases Finset.mem_union.mp (Finsupp.support_sub hs) with h1 | h2
            · exact h1
            · exact absurd (Finset.mem_singleton.mp (Finsupp.support_single_subset h2)) hne
          exact Finset.mem_of_mem_insert_of_ne (hq_sub hqs) hne
        have hq'_in : ∀ s ∈ q'.support, ∀ e ∈ s, inVerts B e = true := fun s hs => by
          have hne : s ≠ a := fun heq => by subst heq; exact Finsupp.mem_support_iff.mp hs (by simp [q'])
          have hqs : s ∈ q.support := by
            rcases Finset.mem_union.mp (Finsupp.support_sub hs) with h1 | h2
            · exact h1
            · exact absurd (Finset.mem_singleton.mp (Finsupp.support_single_subset h2)) hne
          exact hq_in s hqs
        have hq'_irr : ∀ s ∈ q'.support, ¬ mlRed F G B s := fun s hs => by
          have hne : s ≠ a := fun heq => by subst heq; exact Finsupp.mem_support_iff.mp hs (by simp [q'])
          have hqs : s ∈ q.support := by
            rcases Finset.mem_union.mp (Finsupp.support_sub hs) with h1 | h2
            · exact h1
            · exact absurd (Finset.mem_singleton.mp (Finsupp.support_single_subset h2)) hne
          exact hq_irr s hqs
        have hih := ih q' hq'_sub hq'_in hq'_irr
        have ha_eq : mlNFLin F G B (Finsupp.single a (q a)) = Finsupp.single a (q a) := by
          by_cases has : a ∈ q.support
          · have ha_in := hq_in a has
            have ha_not_red : ¬ ∃ f ∈ MgtLocalIdeal F G B,
                f a = 1 ∧ ∀ z ∈ f.support, z ≠ a → mlWeight z < mlWeight a :=
              fun hex => hq_irr a has ⟨ha_in, hex⟩
            rw [mlNFLin_single, mlNF_of_not_red F G B a ha_in ha_not_red,
              Finsupp.smul_single, smul_eq_mul, mul_one]
          · have ha0 : q a = 0 := Finsupp.notMem_support_iff.mp has
            rw [ha0, Finsupp.single_zero, map_zero]
        have hq_eq : q = q' + Finsupp.single a (q a) := by simp [q']
        conv_lhs => rw [hq_eq, map_add, hih, ha_eq, ← hq_eq]
  exact hgen p.support p (Finset.Subset.refl _) hin hirr

/-- Substitution `substOut F B1 extVal f` replacing variables outside `B1 × B1` by constants
`extVal : Fin (n * n) → Bool`. -/
noncomputable def substOut (F : Type) [Field F] {n : Nat} (B1 : List (Fin n))
    (extVal : Fin (n * n) → Bool) : MLPolyF F (n * n) →ₗ[F] MLPolyF F (n * n) where
  toFun p := p.sum fun s c =>
    if ∃ e ∈ s, inVerts B1 e = false ∧ extVal e = false then 0
    else Finsupp.single (s.filter (fun e => inVerts B1 e)) c
  map_add' _ _ := by
    refine Finsupp.sum_add_index' (fun _ => by split_ifs <;> simp) (fun _ _ _ => ?_)
    split_ifs <;> simp [Finsupp.single_add]
  map_smul' a p := by
    dsimp only [RingHom.id_apply, Finsupp.sum]
    rw [Finset.sum_subset Finsupp.support_smul (fun s _ hns => by
        rw [Finsupp.notMem_support_iff.mp hns]
        split_ifs <;> simp),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finsupp.coe_smul, Pi.smul_apply]
    split_ifs
    · simp
    · exact (Finsupp.smul_single a _ _).symm

private theorem substOut_single (F : Type) [Field F] {n : Nat} (B1 : List (Fin n))
    (extVal : Fin (n * n) → Bool) (s : Finset (Fin (n * n))) (c : F) :
    substOut F B1 extVal (Finsupp.single s c) =
      if ∃ e ∈ s, inVerts B1 e = false ∧ extVal e = false then 0
      else Finsupp.single (s.filter (fun e => inVerts B1 e)) c := by
  dsimp only [substOut, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finsupp.sum_single_index (by split_ifs <;> simp)

private theorem mlEval_substOut (F : Type) [Field F] {n : Nat} (B1 : List (Fin n))
    (extVal α1 : Fin (n * n) → Bool) (p : MLPolyF F (n * n)) :
    mlEval F α1 (substOut F B1 extVal p) =
      mlEval F (fun e => if inVerts B1 e then α1 e else extVal e) p := by
  induction p using Finsupp.induction with
  | zero => simp
  | single_add s c g hs hc ih =>
      rw [map_add, map_add, map_add, ih]
      congr 1
      rw [substOut_single]
      by_cases hkill : ∃ e ∈ s, inVerts B1 e = false ∧ extVal e = false
      · simp only [hkill, ↓reduceIte, map_zero, mlEval_single]
        obtain ⟨e, he, hin, hext⟩ := hkill
        have hzero : (if (if inVerts B1 e = true then α1 e else extVal e) = true then (1 : F) else 0) = 0 := by
          simp [hin, hext]
        have hprod0 : (s.prod fun v =>
            if (if inVerts B1 v = true then α1 v else extVal v) = true then (1 : F) else 0) = 0 :=
          Finset.prod_eq_zero he hzero
        rw [hprod0, mul_zero]
      · simp only [hkill, ↓reduceIte, mlEval_single]
        congr 1
        let sIn := s.filter fun e => inVerts B1 e = true
        let sOut := s.filter fun e => inVerts B1 e = false
        have hdisj : Disjoint sIn sOut := Finset.disjoint_left.mpr fun e h1 h2 => by
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          simp_all
        have hunion : s = sIn ∪ sOut := Finset.ext fun e => by
          simp only [sIn, sOut, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro he
            by_cases hi : inVerts B1 e = true
            · exact Or.inl ⟨he, hi⟩
            · exact Or.inr ⟨he, Bool.eq_false_iff.mpr hi⟩
          · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
        have hprod_out : (sOut.prod fun v =>
            if (if inVerts B1 v = true then α1 v else extVal v) = true then (1 : F) else 0) = 1 := by
          refine Finset.prod_eq_one fun v hv => ?_
          obtain ⟨hvs, hvin⟩ := Finset.mem_filter.mp hv
          have hvext : extVal v = true := by
            by_contra hf
            exact hkill ⟨v, hvs, hvin, Bool.eq_false_iff.mpr hf⟩
          simp [hvin, hvext]
        have hprod_in : (sIn.prod fun v => if α1 v = true then (1 : F) else 0) =
            (sIn.prod fun v => if (if inVerts B1 v = true then α1 v else extVal v) = true then (1 : F) else 0) :=
          Finset.prod_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]; simp
        conv_rhs => rw [hunion, Finset.prod_union hdisj, hprod_out, mul_one]
        exact hprod_in

/-- **Monotonic Normal-Form Stability Across Expander Closures (`mlNF_mono_closed`):**
Whenever `S1 ⊆ expanderClosure G S2`, `4 * (C_exp + 1) * S2.length ≤ n`, `1 ≤ n`, and monomial
`w` only mentions edges in `expanderClosure G S1`, its normal form modulo
`MgtLocalIdeal F G (expanderClosure G S2)` equals its normal form modulo
`MgtLocalIdeal F G (expanderClosure G S1)`. -/
theorem mlNF_mono_closed (F : Type) [Field F] {n C_exp : Nat} (G : SimpleGraphSpec n)
    {S1 S2 : List (Fin n)} (hsub : ∀ x ∈ S1, x ∈ expanderClosure G S2) (hn : 1 ≤ n)
    (hexp : IsGraphVertexExpander G C_exp) (hbound : 4 * (C_exp + 1) * S2.length ≤ n)
    {w : Finset (Fin (n * n))} (hw : ∀ e ∈ w, inVerts (expanderClosure G S1) e = true) :
    mlNF F G (expanderClosure G S2) w = mlNF F G (expanderClosure G S1) w := by
  set B1 := expanderClosure G S1
  set B2 := expanderClosure G S2
  have hBsub : ∀ z ∈ B1, z ∈ B2 := fun z hz =>
    expanderClosure_idem G S2 (expanderClosure_mono G hsub hz)
  have hinVerts_mono : ∀ e : Fin (n * n), inVerts B1 e = true → inVerts B2 e = true := by
    intro e he
    dsimp only [inVerts] at he ⊢
    rw [decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at he ⊢
    exact ⟨hBsub _ he.1, hBsub _ he.2⟩
  have hI_mono : ∀ g ∈ MgtLocalIdeal F G B1, g ∈ MgtLocalIdeal F G B2 := fun g hg =>
    ⟨fun s hs e he => hinVerts_mono e (hg.1 s hs e he),
      fun α hα => hg.2 α (validOn_mono G hBsub hα)⟩
  obtain ⟨extVal, hext⟩ := validOn_ext G hsub hn hexp hbound
  have hIrr_mono : ∀ r : Finset (Fin (n * n)),
      (∀ e ∈ r, inVerts B1 e = true) → ¬ mlRed F G B1 r → ¬ mlRed F G B2 r := by
    intro r hr_in hr_nirr ⟨_, f, hfI, hfr, hflt⟩
    apply hr_nirr
    refine ⟨hr_in, substOut F B1 extVal f, ?_, ?_, ?_⟩
    · refine ⟨fun z' hz' e he => ?_, fun α1 hα1 => ?_⟩
      · dsimp only [substOut, LinearMap.coe_mk, AddHom.coe_mk] at hz'
        obtain ⟨z, _, hzf⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hz')
        by_cases hkill : ∃ e' ∈ z, inVerts B1 e' = false ∧ extVal e' = false
        · simp only [hkill, ↓reduceIte, Finsupp.support_zero, Finset.notMem_empty] at hzf
        · simp only [hkill, ↓reduceIte] at hzf
          obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hzf)
          exact (Finset.mem_filter.mp he).2
      · rw [mlEval_substOut]
        exact hfI.2 _ (hext hα1)
    · change (f.support.sum fun s =>
          if ∃ e ∈ s, inVerts B1 e = false ∧ extVal e = false then (0 : MLPolyF F (n * n))
          else Finsupp.single (s.filter fun e => inVerts B1 e) (f s)) r = 1
      rw [Finsupp.finsetSum_apply]
      have h_single : ∀ z ∈ f.support,
          (if ∃ e ∈ z, inVerts B1 e = false ∧ extVal e = false then (0 : MLPolyF F (n * n))
            else Finsupp.single (z.filter fun e => inVerts B1 e) (f z)) r =
            if z = r then 1 else 0 := fun z hz => by
        by_cases hzr : z = r
        · subst hzr
          have hno : ¬ ∃ e ∈ z, inVerts B1 e = false ∧ extVal e = false := fun ⟨e, he, hf, _⟩ => by
            rw [hr_in e he] at hf; cases hf
          have hfilt : z.filter (fun e => inVerts B1 e) = z :=
            Finset.filter_true_of_mem fun e he => hr_in e he
          simp only [hno, ↓reduceIte, hfilt, Finsupp.single_eq_same, hfr]
        · simp only [hzr, ↓reduceIte]
          by_cases hkill : ∃ e ∈ z, inVerts B1 e = false ∧ extVal e = false
          · simp only [hkill, ↓reduceIte, Finsupp.coe_zero, Pi.zero_apply]
          · simp only [hkill, ↓reduceIte]
            have hlt_w : mlWeight (z.filter fun e => inVerts B1 e) < mlWeight r :=
              Nat.lt_of_le_of_lt (mlWeight_le_of_subset (Finset.filter_subset _ z)) (hflt z hz hzr)
            have hne_f : z.filter (fun e => inVerts B1 e) ≠ r := fun heq => by
              rw [heq] at hlt_w; exact Nat.lt_irrefl _ hlt_w
            exact Finsupp.single_eq_of_ne hne_f.symm
      rw [Finset.sum_congr rfl h_single]
      by_cases hr_supp : r ∈ f.support
      · rw [Finset.sum_eq_single r (fun z _ hzr => by simp [hzr]) (fun h => absurd hr_supp h)]
        simp
      · exfalso
        have : f r = 0 := Finsupp.notMem_support_iff.mp hr_supp
        rw [hfr] at this
        exact one_ne_zero this
    · intro z' hz' hz'r
      dsimp only [substOut, LinearMap.coe_mk, AddHom.coe_mk] at hz'
      obtain ⟨z, hz, hzf⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hz')
      by_cases hkill : ∃ e ∈ z, inVerts B1 e = false ∧ extVal e = false
      · simp only [hkill, ↓reduceIte, Finsupp.support_zero, Finset.notMem_empty] at hzf
      · simp only [hkill, ↓reduceIte] at hzf
        obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hzf)
        have hzr : z ≠ r := fun heq => by
          subst heq
          have hfilt : z.filter (fun e => inVerts B1 e) = z :=
            Finset.filter_true_of_mem fun e he => hr_in e he
          exact hz'r hfilt
        exact Nat.lt_of_le_of_lt (mlWeight_le_of_subset (Finset.filter_subset _ z)) (hflt z hz hzr)
  have hsub_mem : Finsupp.single w 1 - mlNF F G B1 w ∈ MgtLocalIdeal F G B2 :=
    hI_mono _ (mlNF_sub_mem F G B1 hw)
  have hlin0 := mlNFLin_eq_zero_of_mem F G B2 hsub_mem
  rw [map_sub, mlNFLin_single, one_smul] at hlin0
  have heq_lin : mlNF F G B2 w = mlNFLin F G B2 (mlNF F G B1 w) := sub_eq_zero.mp hlin0
  rw [heq_lin]
  exact mlNFLin_eq_self_of_irr F G B2 (mlNF F G B1 w)
    (fun r hr e he => hinVerts_mono e (mlNF_supp_inVerts F G B1 w hr e he))
    (fun r hr => hIrr_mono r (mlNF_supp_inVerts F G B1 w hr) (mlNF_supp_le F G B1 w hr).2)

/-- Whenever `1 ≤ n` and `IsGraphVertexExpander G C_exp`, `mlNF F G (expanderClosure G []) ∅ = single ∅ 1`. -/
theorem mlNF_empty (F : Type) [Field F] {n C_exp : Nat} (G : SimpleGraphSpec n)
    (hn : 1 ≤ n) (hexp : IsGraphVertexExpander G C_exp) :
    mlNF F G (expanderClosure G []) ∅ = Finsupp.single ∅ 1 := by
  have h_in : ∀ e ∈ (∅ : Finset (Fin (n * n))), inVerts (expanderClosure G []) e = true :=
    fun _ h => nomatch h
  obtain ⟨α, hα⟩ := validOn_of_expanderClosure G [] hn hexp (by simp)
  have h_nred : ¬ ∃ f ∈ MgtLocalIdeal F G (expanderClosure G []),
      f ∅ = 1 ∧ ∀ z ∈ f.support, z ≠ ∅ → mlWeight z < mlWeight (∅ : Finset (Fin (n * n))) := by
    rintro ⟨f, hfI, hf1, hlt⟩
    simp only [mlWeight, Finset.card_empty, Nat.zero_mul, bitMask, Finset.sum_empty, Nat.add_zero] at hlt
    have hsupp : f.support = {∅} := by
      ext z
      constructor
      · intro hz
        by_cases hz0 : z = ∅
        · exact hz0 ▸ Finset.mem_singleton_self _
        · exact absurd (hlt z hz hz0) (Nat.not_lt_zero _)
      · intro hz
        obtain rfl := Finset.mem_singleton.mp hz
        exact Finsupp.mem_support_iff.mpr (by rw [hf1]; exact one_ne_zero)
    have hf_eq : f = Finsupp.single ∅ 1 := by
      ext z
      by_cases hz0 : z = ∅
      · subst hz0; simp [hf1]
      · have hnz : z ∉ f.support := by rw [hsupp]; exact Finset.notMem_singleton.mpr hz0
        rw [Finsupp.notMem_support_iff.mp hnz]
        simp [Finsupp.single_apply, Ne.symm hz0]
    have hev := hfI.2 α hα
    rw [hf_eq, mlEval_single, Finset.prod_empty, mul_one] at hev
    exact one_ne_zero hev
  exact mlNF_of_not_red F G (expanderClosure G []) ∅ h_in h_nred

/-! ## Section 3: All-Field `Ω(√N)` `PC_F`/`PCR_F` Degree Lower Bound & `IPS` Trade-Off Optimality -/

/-- Galesi–Lauria `F`-linear `R`-operator `glROp F G : MvPolynomial (Fin (n * n)) F →ₗ[F] MLPolyF F (n * n)`,
reducing each multilinearized monomial `s` modulo `MgtLocalIdeal F G (mgtClosure G s)`. -/
noncomputable def glROpML (F : Type) [Field F] {n : Nat} (G : SimpleGraphSpec n) :
    MLPolyF F (n * n) →ₗ[F] MLPolyF F (n * n) where
  toFun f := f.sum fun s c => c • mlNF F G (mgtClosure G s) s
  map_add' _ _ :=
    Finsupp.sum_add_index' (fun _ => zero_smul F _) fun _ _ _ => add_smul _ _ _
  map_smul' a f := by
    dsimp only [RingHom.id_apply, Finsupp.sum]
    rw [Finset.sum_subset Finsupp.support_smul (fun s _ hns => by
        rw [Finsupp.notMem_support_iff.mp hns, zero_smul]),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finsupp.coe_smul, Pi.smul_apply, smul_assoc]

/-- Composition of `glROpML F G` with `mlPoly F`. -/
noncomputable def glROp (F : Type) [Field F] {n : Nat} (G : SimpleGraphSpec n) :
    MvPolynomial (Fin (n * n)) F →ₗ[F] MLPolyF F (n * n) :=
  (glROpML F G).comp (mlPoly F)

private theorem glROpML_single (F : Type) [Field F] {n : Nat} (G : SimpleGraphSpec n)
    (s : Finset (Fin (n * n))) (c : F) :
    glROpML F G (Finsupp.single s c) = c • mlNF F G (mgtClosure G s) s := by
  dsimp only [glROpML, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finsupp.sum_single_index (zero_smul F _)

private theorem glROp_one (F : Type) [Field F] {n C_exp : Nat} (G : SimpleGraphSpec n)
    (hn : 1 ≤ n) (hexp : IsGraphVertexExpander G C_exp) :
    glROp F G 1 = Finsupp.single ∅ 1 := by
  dsimp only [glROp, LinearMap.comp_apply]
  have h1 : mlPoly F (1 : MvPolynomial (Fin (n * n)) F) = Finsupp.single ∅ 1 := by
    rw [← MvPolynomial.C_1, ← MvPolynomial.monomial_zero', mlPoly_monomial, Finsupp.support_zero]
  rw [h1, glROpML_single, one_smul]
  have hS0 : mgtVertsOfFinset (∅ : Finset (Fin (n * n))) = [] := by
    dsimp only [mgtVertsOfFinset]
    apply List.filter_eq_nil_iff.mpr
    intro _ _; simp
  dsimp only [mgtClosure]
  rw [hS0]
  exact mlNF_empty F G hn hexp

private theorem glROp_eq_mlNFLin_of_verts_sub (F : Type) [Field F] {n C_exp : Nat}
    (G : SimpleGraphSpec n) {S : List (Fin n)} (hn : 1 ≤ n)
    (hexp : IsGraphVertexExpander G C_exp) (hbound : 4 * (C_exp + 1) * S.length ≤ n)
    (f : MLPolyF F (n * n))
    (hsub : ∀ s ∈ f.support, ∀ u ∈ mgtVertsOfFinset s, u ∈ expanderClosure G S) :
    glROpML F G f = mlNFLin F G (expanderClosure G S) f := by
  have hgen : ∀ (T : Finset (Finset (Fin (n * n)))) (q : MLPolyF F (n * n)),
      q.support ⊆ T →
      (∀ s ∈ q.support, ∀ u ∈ mgtVertsOfFinset s, u ∈ expanderClosure G S) →
      glROpML F G q = mlNFLin F G (expanderClosure G S) q := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro q hq _
        have hq0 : q = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hq)
        subst hq0; simp
    | @insert a T ha ih =>
        intro q hq_sub hq_in
        let q' := q - Finsupp.single a (q a)
        have hq'_sub : q'.support ⊆ T := fun s hs => by
          have hne : s ≠ a := fun heq => by subst heq; exact Finsupp.mem_support_iff.mp hs (by simp [q'])
          have hqs : s ∈ q.support := by
            rcases Finset.mem_union.mp (Finsupp.support_sub hs) with h1 | h2
            · exact h1
            · exact absurd (Finset.mem_singleton.mp (Finsupp.support_single_subset h2)) hne
          exact Finset.mem_of_mem_insert_of_ne (hq_sub hqs) hne
        have hq'_in : ∀ s ∈ q'.support, ∀ u ∈ mgtVertsOfFinset s, u ∈ expanderClosure G S := fun s hs => by
          have hne : s ≠ a := fun heq => by subst heq; exact Finsupp.mem_support_iff.mp hs (by simp [q'])
          have hqs : s ∈ q.support := by
            rcases Finset.mem_union.mp (Finsupp.support_sub hs) with h1 | h2
            · exact h1
            · exact absurd (Finset.mem_singleton.mp (Finsupp.support_single_subset h2)) hne
          exact hq_in s hqs
        have hih := ih q' hq'_sub hq'_in
        have ha_eq : glROpML F G (Finsupp.single a (q a)) =
            mlNFLin F G (expanderClosure G S) (Finsupp.single a (q a)) := by
          by_cases has : a ∈ q.support
          · rw [glROpML_single, mlNFLin_single]
            congr 1
            have hmono := mlNF_mono_closed F G (hq_in a has) hn hexp hbound
              (fun e he => mem_mgtClosure_of_inVerts he)
            exact hmono.symm
          · have ha0 : q a = 0 := Finsupp.notMem_support_iff.mp has
            rw [ha0, Finsupp.single_zero, map_zero, map_zero]
        have hq_eq : q = q' + Finsupp.single a (q a) := by simp [q']
        conv_lhs => rw [hq_eq, map_add, hih, ha_eq]
        conv_rhs => rw [hq_eq, map_add]
  exact hgen f.support f (Finset.Subset.refl _) hsub

private theorem glROp_axiom_zero (F : Type) [Field F] {n C_exp d : Nat} (G : SimpleGraphSpec n)
    (hn : 1 ≤ n) (hd23 : 23 ≤ 2 * d) (hdeg : HasMaxDeg G 22)
    (hexp : IsGraphVertexExpander G C_exp) (hbound : 4 * (C_exp + 1) * (2 * d) ≤ n)
    {c : Clause (n * n)} (hc : c ∈ mgtCNF G) :
    glROp F G (clausePoly F c) = 0 := by
  have hcases : (∃ i j : Fin n, i ≠ j ∧ c = gtAsymClause n i j) ∨
      (∃ i j k : Fin n, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ c = gtTransClause n i j k) ∨
      (∃ u : Fin n, c = mgtNoMaxClause G u) := by
    dsimp only [mgtCNF] at hc
    rcases List.mem_append.mp hc with h12 | hno
    · rcases List.mem_append.mp h12 with hasym | htrans
      · dsimp only [gtAsymClauses] at hasym
        obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hasym
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
        exact Or.inl ⟨i, j, Ne.symm (of_decide_eq_true (List.mem_filter.mp hj).2), rfl⟩
      · dsimp only [gtTransClauses] at htrans
        obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp htrans
        obtain ⟨j, hj, hij⟩ := List.mem_flatMap.mp hi
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hij
        have hfk := (List.mem_filter.mp hk).2
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hfk
        exact Or.inr (Or.inl ⟨i, j, k, Ne.symm (of_decide_eq_true (List.mem_filter.mp hj).2),
          hfk.2.symm, hfk.1.symm, rfl⟩)
    · dsimp only [mgtNoMaxClauses] at hno
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hno
      exact Or.inr (Or.inr ⟨u, rfl⟩)
  have hvanish : ∀ (S : List (Fin n)), S.length ≤ 2 * d →
      (∀ l ∈ c, (decodeGtVar n l.var).1 ∈ S ∧ (decodeGtVar n l.var).2 ∈ S) →
      (∀ α : Fin (n * n) → Bool, ValidOn G (expanderClosure G S) α →
        c.eval α = true) →
      glROp F G (clausePoly F c) = 0 := by
    intro S hSlen hcS hsat
    have hboundS : 4 * (C_exp + 1) * S.length ≤ n := by
      have := Nat.mul_le_mul_left (4 * (C_exp + 1)) hSlen
      omega
    have hsub : ∀ s ∈ (mlPoly F (clausePoly F c)).support,
        ∀ u ∈ mgtVertsOfFinset s, u ∈ expanderClosure G S := by
      intro s hs u hu
      obtain ⟨e, he, hor⟩ := (mem_mgtVertsOfFinset_iff s u).mp hu
      obtain ⟨l, hl, rfl⟩ := mem_mlPoly_clausePoly_vars hs he
      obtain ⟨h1, h2⟩ := hcS l hl
      rcases hor with rfl | rfl
      · exact subset_expanderClosure G S h1
      · exact subset_expanderClosure G S h2
    dsimp only [glROp, LinearMap.comp_apply]
    rw [glROp_eq_mlNFLin_of_verts_sub F G hn hexp hboundS _ hsub]
    refine mlNFLin_eq_zero_of_mem F G (expanderClosure G S)
      ((mem_mgtLocalIdeal_iff F G (expanderClosure G S) _).mpr ⟨fun s hs e he => ?_, fun α hα => ?_⟩)
    · obtain ⟨l, hl, rfl⟩ := mem_mlPoly_clausePoly_vars hs he
      obtain ⟨h1, h2⟩ := hcS l hl
      dsimp only [inVerts]
      rw [decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨subset_expanderClosure G S h1, subset_expanderClosure G S h2⟩
    · rw [mlEval_mlPoly, eval_clausePoly, hsat α hα]
      simp
  rcases hcases with ⟨i, j, hij, rfl⟩ | ⟨i, j, k, hij, hjk, hik, rfl⟩ | ⟨u, rfl⟩
  · refine hvanish [i, j] (by simp; omega) (fun l hl => ?_) (fun α hα => ?_)
    · simp only [gtAsymClause, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp [decodeGtVar_gtVar]
    · by_contra hfal
      have h1 : α (gtVar n i j) = true := by
        cases hv : α (gtVar n i j) with
        | true => rfl
        | false =>
            have ht : (gtAsymClause n i j).eval α = true := by
              simp [gtAsymClause, Clause.eval, Lit.eval, hv]
            exact absurd ht hfal
      have h2 : α (gtVar n j i) = true := by
        cases hv : α (gtVar n j i) with
        | true => rfl
        | false =>
            have ht : (gtAsymClause n i j).eval α = true := by
              simp [gtAsymClause, Clause.eval, Lit.eval, hv]
            exact absurd ht hfal
      exact hα.asym i j hij ⟨h1, h2⟩
  · refine hvanish [i, j, k] (by simp; omega) (fun l hl => ?_) (fun α hα => ?_)
    · simp only [gtTransClause, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp [decodeGtVar_gtVar]
    · by_contra hfal
      have h1 : α (gtVar n i j) = true := by
        cases hv : α (gtVar n i j) with
        | true => rfl
        | false =>
            have ht : (gtTransClause n i j k).eval α = true := by
              simp [gtTransClause, Clause.eval, Lit.eval, hv]
            exact absurd ht hfal
      have h2 : α (gtVar n j k) = true := by
        cases hv : α (gtVar n j k) with
        | true => rfl
        | false =>
            have ht : (gtTransClause n i j k).eval α = true := by
              simp [gtTransClause, Clause.eval, Lit.eval, hv]
            exact absurd ht hfal
      have h3 : α (gtVar n i k) = false := by
        cases hv : α (gtVar n i k) with
        | false => rfl
        | true =>
            have ht : (gtTransClause n i j k).eval α = true := by
              simp [gtTransClause, Clause.eval, Lit.eval, hv]
            exact absurd ht hfal
      have ht := hα.trans i j k hij hjk hik h1 h2
      rw [ht] at h3; cases h3
  · refine hvanish (u :: nbrs G u) (by simp only [List.length_cons]; have := hdeg u; omega)
        (fun l hl => ?_) (fun α hα => ?_)
    · dsimp only [mgtNoMaxClause] at hl
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
      simp [decodeGtVar_gtVar, List.mem_cons_self, List.mem_cons_of_mem u hv]
    · have huB : u ∈ expanderClosure G (u :: nbrs G u) :=
        subset_expanderClosure G _ List.mem_cons_self
      have hnbrB : ∀ v ∈ nbrs G u, v ∈ expanderClosure G (u :: nbrs G u) := fun v hv =>
        subset_expanderClosure G _ (List.mem_cons_of_mem u hv)
      obtain ⟨v, hv, hval⟩ := hα.no_max u huB hnbrB
      rw [Clause.eval_eq_true_iff]
      refine ⟨⟨gtVar n u v, true⟩, List.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
      simp [Lit.eval, hval]

private theorem glROp_mulVar_zero (F : Type) [Field F] {n C_exp d : Nat} (G : SimpleGraphSpec n)
    (hn : 1 ≤ n) (hexp : IsGraphVertexExpander G C_exp) (hbound : 4 * (C_exp + 1) * (2 * d) ≤ n)
    {p : MvPolynomial (Fin (n * n)) F} (hp_deg : polyDeg p + 1 ≤ d) (e : Fin (n * n))
    (hp0 : glROp F G p = 0) :
    glROp F G (MvPolynomial.X e * p) = 0 := by
  dsimp only [glROp, LinearMap.comp_apply] at hp0 ⊢
  rw [mlPoly_mul_X]
  set f := mlPoly F p
  have hf_card : ∀ s ∈ f.support, s.card + 1 ≤ d := fun s hs => by
    have := card_le_of_mem_mlPoly_support hs
    omega
  have hsingle_eq : ∀ s ∈ f.support,
      glROpML F G (mlMulVar F e (Finsupp.single s (f s))) =
      glROpML F G (mlMulVar F e (Finsupp.single s (f s) - (f s) • mlNF F G (mgtClosure G s) s)) +
      glROpML F G (mlMulVar F e ((f s) • mlNF F G (mgtClosure G s) s)) := fun s _ => by
    rw [← map_add, ← map_add, sub_add_cancel]
  have hkill_diff : ∀ (s : Finset (Fin (n * n))) (c : F), s.card + 1 ≤ d →
      glROpML F G (mlMulVar F e (Finsupp.single s c - c • mlNF F G (mgtClosure G s) s)) = 0 := by
    intro s c hs_card
    let S' := mgtVertsOfFinset (insert e s)
    let B' := expanderClosure G S'
    let Bs := mgtClosure G s
    have hS'_len : S'.length ≤ 2 * d := by
      have hcard := mgtVertsOfFinset_length_le (insert e s)
      have hc2 : (insert e s).card ≤ s.card + 1 := Finset.card_insert_le e s
      dsimp only [S']
      omega
    have hboundS' : 4 * (C_exp + 1) * S'.length ≤ n := by
      have := Nat.mul_le_mul_left (4 * (C_exp + 1)) hS'_len
      omega
    have hBs_sub_B' : ∀ v ∈ Bs, v ∈ B' := fun v hv =>
      expanderClosure_mono G (fun x hx => by
        obtain ⟨ex, hex, hor⟩ := (mem_mgtVertsOfFinset_iff s x).mp hx
        exact (mem_mgtVertsOfFinset_iff (insert e s) x).mpr ⟨ex, Finset.mem_insert_of_mem hex, hor⟩) hv
    let diff := Finsupp.single s c - c • mlNF F G Bs s
    have hdiff_mem : diff ∈ MgtLocalIdeal F G Bs := by
      have h1 := mlNF_sub_mem F G Bs (fun ex hex => mem_mgtClosure_of_inVerts hex)
      have hsm := (MgtLocalIdeal F G Bs).smul_mem c h1
      have hdeq : diff = c • (Finsupp.single s 1 - mlNF F G Bs s) := by
        dsimp only [diff]
        rw [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hdeq]
      exact hsm
    have hmul_in_I : mlMulVar F e diff ∈ MgtLocalIdeal F G B' := by
      refine (mem_mgtLocalIdeal_iff F G B' _).mpr ⟨fun t ht ex hex => ?_, fun α' hα' => ?_⟩
      · dsimp only [mlMulVar, LinearMap.coe_mk, AddHom.coe_mk] at ht
        obtain ⟨u, hu, htu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum ht)
        obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset htu)
        rcases Finset.mem_insert.mp hex with hex_eq | hex_u
        · rw [hex_eq]
          exact mem_mgtClosure_of_inVerts (G := G) (s := insert e s) (Finset.mem_insert_self e s)
        · have hin_Bs := ((mem_mgtLocalIdeal_iff F G Bs diff).mp hdiff_mem).1 u hu ex hex_u
          dsimp only [inVerts] at hin_Bs ⊢
          rw [decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hin_Bs ⊢
          exact ⟨hBs_sub_B' _ hin_Bs.1, hBs_sub_B' _ hin_Bs.2⟩
      · rw [mlEval_mlMulVar, ((mem_mgtLocalIdeal_iff F G Bs diff).mp hdiff_mem).2 α'
          (validOn_mono G hBs_sub_B' hα'), mul_zero]
    have hsub_supp : ∀ t ∈ (mlMulVar F e diff).support, ∀ u ∈ mgtVertsOfFinset t, u ∈ B' := by
      intro t ht u hu
      obtain ⟨ex, hex, hor⟩ := (mem_mgtVertsOfFinset_iff t u).mp hu
      have hin := ((mem_mgtLocalIdeal_iff F G B' _).mp hmul_in_I).1 t ht ex hex
      dsimp only [inVerts] at hin
      rw [decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hin
      rcases hor with rfl | rfl <;> [exact hin.1; exact hin.2]
    rw [glROp_eq_mlNFLin_of_verts_sub F G hn hexp hboundS' _ hsub_supp]
    exact mlNFLin_eq_zero_of_mem F G B' hmul_in_I
  have hgen : ∀ (T : Finset (Finset (Fin (n * n)))) (q : MLPolyF F (n * n)),
      q.support ⊆ T → (∀ s ∈ q.support, s.card + 1 ≤ d) →
      glROpML F G (mlMulVar F e q) = glROpML F G (mlMulVar F e (glROpML F G q)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro q hq _
        have hq0 : q = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hq)
        subst hq0; simp
    | @insert a T ha ih =>
        intro q hq_sub hq_card
        let q' := q - Finsupp.single a (q a)
        have hq'_sub : q'.support ⊆ T := fun s hs => by
          have hne : s ≠ a := fun heq => by subst heq; exact Finsupp.mem_support_iff.mp hs (by simp [q'])
          have hqs : s ∈ q.support := by
            rcases Finset.mem_union.mp (Finsupp.support_sub hs) with h1 | h2
            · exact h1
            · exact absurd (Finset.mem_singleton.mp (Finsupp.support_single_subset h2)) hne
          exact Finset.mem_of_mem_insert_of_ne (hq_sub hqs) hne
        have hq'_card : ∀ s ∈ q'.support, s.card + 1 ≤ d := fun s hs => by
          have hne : s ≠ a := fun heq => by subst heq; exact Finsupp.mem_support_iff.mp hs (by simp [q'])
          have hqs : s ∈ q.support := by
            rcases Finset.mem_union.mp (Finsupp.support_sub hs) with h1 | h2
            · exact h1
            · exact absurd (Finset.mem_singleton.mp (Finsupp.support_single_subset h2)) hne
          exact hq_card s hqs
        have hih := ih q' hq'_sub hq'_card
        have ha_eq : glROpML F G (mlMulVar F e (Finsupp.single a (q a))) =
            glROpML F G (mlMulVar F e (glROpML F G (Finsupp.single a (q a)))) := by
          by_cases has : a ∈ q.support
          · rw [glROpML_single]
            have hkill := hkill_diff a (q a) (hq_card a has)
            rw [map_sub, map_sub] at hkill
            exact sub_eq_zero.mp hkill
          · have ha0 : q a = 0 := Finsupp.notMem_support_iff.mp has
            simp only [ha0, Finsupp.single_zero, map_zero]
        have hq_eq : q = q' + Finsupp.single a (q a) := by simp [q']
        conv_lhs => rw [hq_eq, map_add, map_add, hih, ha_eq]
        conv_rhs => rw [hq_eq, map_add, map_add, map_add]
  rw [hgen f.support f (Finset.Subset.refl _) hf_card, hp0, map_zero, map_zero]

private theorem polyDeg_le_of_mul_X_le {F : Type} [Field F] {N : Nat}
    {q : MvPolynomial (Fin N) F} {v : Fin N} {d : Nat}
    (hq0 : q ≠ 0) (hmul : polyDeg (MvPolynomial.X v * q) ≤ d) :
    polyDeg q + 1 ≤ d := by
  dsimp only [polyDeg] at hmul ⊢
  rw [MvPolynomial.totalDegree] at hmul ⊢
  by_cases hne : q.support.Nonempty
  · have hsup : ∀ μ ∈ q.support, (μ.sum fun _ k => k) + 1 ≤ d := fun μ hμ => by
      have hcoeff_ne : (MvPolynomial.X v * q).coeff (μ + Finsupp.single v 1) ≠ 0 := by
        rw [mul_comm, MvPolynomial.coeff_mul_X']
        have hvin : v ∈ (μ + Finsupp.single v 1).support := by
          rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
          omega
        have hsub : (μ + Finsupp.single v 1) - Finsupp.single v 1 = μ := by simp
        simp only [hvin, ↓reduceIte, hsub]
        exact MvPolynomial.mem_support_iff.mp hμ
      have hmem : μ + Finsupp.single v 1 ∈ (MvPolynomial.X v * q).support :=
        MvPolynomial.mem_support_iff.mpr hcoeff_ne
      have hle := Nat.le_trans (Finset.le_sup hmem) hmul
      have hsum : (μ + Finsupp.single v 1).sum (fun _ k => k) = (μ.sum fun _ k => k) + 1 := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      omega
    have hsle : (q.support.sup fun s => s.sum fun _ k => k) ≤ d - 1 :=
      Finset.sup_le fun μ hμ => by have := hsup μ hμ; omega
    have hpos : 1 ≤ d := by
      obtain ⟨μ, hμ⟩ := hne
      have := hsup μ hμ
      omega
    omega
  · exfalso
    rw [Finset.not_nonempty_iff_eq_empty, MvPolynomial.support_eq_empty] at hne
    exact hq0 hne

/-- **Galesi–Lauria All-Field `PC_F` `Ω(n)` (`Ω(√N)`) Degree Lower Bound on Constant-Width `MGT(G)`:**
For **EVERY `[Field F]`** (arbitrary characteristic) and every `n ≥ 6144`, every Polynomial Calculus
refutation `π : PCProof F ((mgtCNF (explicitMGTGraph n)).map (clausePoly F))` satisfies
`n / 512 < π.deg`. -/
theorem mgtCNF_explicit_pc_deg_lb {F : Type} [Field F] {n : Nat} (hn : 6144 ≤ n)
    (π : PCProof F ((mgtCNF (explicitMGTGraph n)).map (clausePoly F))) :
    n / 512 < π.deg := by
  by_contra hle_not
  set d := n / 512
  have hdeg_le : π.deg ≤ d := by omega
  have hd23 : 23 ≤ 2 * d := by dsimp only [d]; omega
  have hn1 : 1 ≤ n := by omega
  have hdegG : HasMaxDeg (explicitMGTGraph n) 22 := explicitMGTGraph_deg_le_22 n (by omega)
  have hexp : IsGraphVertexExpander (explicitMGTGraph n) 31 := explicitMGTGraph_vertexExpander n (by omega)
  have hbound : 4 * (31 + 1) * (2 * d) ≤ n := by
    have hmul : 4 * (31 + 1) * (2 * d) = 256 * d := by omega
    dsimp only [d] at hmul ⊢
    omega
  let axioms := (mgtCNF (explicitMGTGraph n)).map (clausePoly F)
  have hall_deg : ∀ q ∈ pcLines axioms π.steps, polyDeg q ≤ d := fun q hq => by
    have hfold : ∀ (xs : List Nat) (init : Nat),
        (∀ x ∈ xs, x ≤ xs.foldl max init) ∧ init ≤ xs.foldl max init := by
      intro xs
      induction xs with
      | nil => intro init; exact ⟨(fun _ h => nomatch h), Nat.le_refl _⟩
      | cons a as ih =>
          intro init
          dsimp only [List.foldl]
          have h1 := ih (max init a)
          refine ⟨fun x hx => ?_, Nat.le_trans (Nat.le_max_left _ _) h1.2⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact Nat.le_trans (Nat.le_max_right _ _) h1.2
          · exact h1.1 x hx'
    have hle := (hfold ((pcLines axioms π.steps).map polyDeg) 0).1 (polyDeg q)
      (List.mem_map.mpr ⟨q, hq, rfl⟩)
    change polyDeg q ≤ π.deg at hle
    omega
  have hall_zero : ∀ (steps : List (PCStep F (n * n)))
      (acc : List (MvPolynomial (Fin (n * n)) F)),
      (∀ q ∈ acc, polyDeg q ≤ d ∧ glROp F (explicitMGTGraph n) q = 0) →
      (∀ q ∈ pcLinesAux axioms acc steps, polyDeg q ≤ d) →
      ∀ q ∈ pcLinesAux axioms acc steps, glROp F (explicitMGTGraph n) q = 0 := by
    intro steps
    induction steps with
    | nil =>
        intro acc hacc _ q hq
        exact (hacc q hq).2
    | cons st ss ih =>
        intro acc hacc hdeg_all q hq
        dsimp only [pcLinesAux] at hdeg_all hq
        have hmem_new : pcEvalStep axioms acc st ∈
            pcLinesAux axioms (acc ++ [pcEvalStep axioms acc st]) ss := by
          have hgen : ∀ (ss' : List (PCStep F (n * n)))
              (prev : List (MvPolynomial (Fin (n * n)) F)),
              ∀ x ∈ prev, x ∈ pcLinesAux axioms prev ss' := by
            intro ss'
            induction ss' with
            | nil => intro _ _ hx; exact hx
            | cons _ ss'' ih' => intro prev x hx; exact ih' _ x (List.mem_append_left _ hx)
          exact hgen ss _ _ (List.mem_append_right _ List.mem_cons_self)
        have hdeg_new : polyDeg (pcEvalStep axioms acc st) ≤ d := hdeg_all _ hmem_new
        have hzero_new : glROp F (explicitMGTGraph n) (pcEvalStep axioms acc st) = 0 := by
          cases st with
          | axiomStep j =>
              dsimp only [pcEvalStep]
              by_cases hj : j < axioms.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                have hm : axioms[j] ∈ axioms := List.getElem_mem hj
                obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm
                rw [← hce]
                exact glROp_axiom_zero F (explicitMGTGraph n) hn1 hd23 hdegG hexp hbound hc
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                  Option.getD_none, map_zero]
          | boolStep e =>
              dsimp only [pcEvalStep, glROp, LinearMap.comp_apply]
              rw [mlPoly_boolAxiom, map_zero]
          | lincomb a i1 b i2 =>
              dsimp only [pcEvalStep]
              rw [map_add, map_smul, map_smul]
              have hz1 : glROp F (explicitMGTGraph n) (acc.getD i1 0) = 0 := by
                by_cases hi : i1 < acc.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                  exact (hacc _ (List.getElem_mem hi)).2
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                    Option.getD_none, map_zero]
              have hz2 : glROp F (explicitMGTGraph n) (acc.getD i2 0) = 0 := by
                by_cases hi : i2 < acc.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                  exact (hacc _ (List.getElem_mem hi)).2
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                    Option.getD_none, map_zero]
              rw [hz1, hz2, smul_zero, smul_zero, add_zero]
          | mulVar idx v =>
              dsimp only [pcEvalStep] at hdeg_new ⊢
              by_cases hi : idx < acc.length
              · have hget_eq : acc.getD idx 0 = acc[idx] := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
                rw [hget_eq] at hdeg_new ⊢
                have hz_idx := (hacc _ (List.getElem_mem hi)).2
                by_cases hq0 : acc[idx] = 0
                · rw [hq0, mul_zero, map_zero]
                · have hp_deg := polyDeg_le_of_mul_X_le hq0 hdeg_new
                  exact glROp_mulVar_zero F (explicitMGTGraph n) hn1 hexp hbound hp_deg v hz_idx
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                  Option.getD_none, mul_zero, map_zero]
        refine ih (acc ++ [pcEvalStep axioms acc st]) (fun x hx => ?_) hdeg_all q hq
        rcases List.mem_append.mp hx with hx0 | hx1
        · exact hacc x hx0
        · obtain rfl := List.mem_singleton.mp hx1
          exact ⟨hdeg_new, hzero_new⟩
  have h1_mem : (1 : MvPolynomial (Fin (n * n)) F) ∈ pcLines axioms π.steps :=
    List.mem_of_getLast? π.last_one
  have hR1 : glROp F (explicitMGTGraph n) 1 = 0 :=
    hall_zero π.steps [] (fun _ h => nomatch h) hall_deg 1 h1_mem
  rw [glROp_one F (explicitMGTGraph n) hn1 hexp] at hR1
  have h0 := congrArg (fun x : MLPolyF F (n * n) => x ∅) hR1
  simp at h0

/-- **Galesi–Lauria All-Field `PCR_F` `Ω(n)` (`Ω(√N)`) Degree Lower Bound on Constant-Width `MGT(G)`:**
For **EVERY `[Field F]`** and every `n ≥ 6144`, every Polynomial Calculus with Resolution
refutation `π : PCRProof F (mgtCNF (explicitMGTGraph n))` satisfies `n / 512 < π.deg`. -/
theorem mgtCNF_explicit_pcr_deg_lb {F : Type} [Field F] {n : Nat} (hn : 6144 ≤ n)
    (π : PCRProof F (mgtCNF (explicitMGTGraph n))) :
    n / 512 < π.deg := by
  obtain ⟨π', hdeg, _⟩ := pcr_to_pc (fun _ => (0 : Fin 1)) π
  have hlb := mgtCNF_explicit_pc_deg_lb hn π'
  omega

/-- **Galesi–Lauria Asymptotic Optimality of the Impagliazzo–Pudlák–Sgall Size–Degree Trade-Off:**
For **EVERY `[Field F]`** and every `n ≥ 12288`, `cnf := mgtCNF (explicitMGTGraph n)` over
`N = n^2` variables satisfies:
1. Constant initial width `cnfMaxLen cnf ≤ 22` and `cnfWidth cnf ≤ 22`.
2. Polynomial `O(n^3 log n)` (`O(N^{3/2} log N)`) `PCR_F` refutations (following Stålmarck,
   *Acta Informatica* 33(3):277–280, 1996).
3. Linear-in-`n` (`Ω(√N)`) `PC_F` and `PCR_F` degree lower bounds `n / 512 < π.deg`.
4. Matching Impagliazzo–Pudlák–Sgall lower bound
   `2 ^ ((n / 512 - 22) ^ 2 / (8 * (n * n))) ≤ π.size`. -/
theorem ips_pcr_size_degree_tradeoff_optimal {F : Type} [Field F] {n : Nat} (hn : 12288 ≤ n) :
    let cnf := mgtCNF (explicitMGTGraph n)
    cnf.Unsatisfiable ∧
    cnfWidth cnf ≤ 22 ∧
    cnfMaxLen cnf ≤ 22 ∧
    (∃ π : PCRProof F cnf, π.size ≤ 48 * (n + 1) ^ 3 * (Nat.log2 n + 2)) ∧
    (∀ π : PCProof F (cnf.map (clausePoly F)), n / 512 < π.deg) ∧
    (∀ π : PCRProof F cnf, n / 512 < π.deg) ∧
    (∀ π : PCRProof F cnf, 2 ^ ((n / 512 - 22) ^ 2 / (8 * (n * n))) ≤ π.size) := by
  intro cnf
  refine ⟨mgtCNF_unsat _ (by omega), mgtCNF_explicit_width_le_22 n (by omega),
    mgtCNF_explicit_maxLen_le_22 n (by omega),
    mgtCNF_pcr_poly_refutation F (explicitMGTGraph n) (by omega),
    fun π => mgtCNF_explicit_pc_deg_lb (by omega) π,
    fun π => mgtCNF_explicit_pcr_deg_lb (by omega) π, fun π => ?_⟩
  have hmax := mgtCNF_explicit_maxLen_le_22 n (by omega)
  have hmin : ∀ π' : PCRProof F cnf, n / 512 + 1 ≤ π'.deg := fun π' =>
    mgtCNF_explicit_pcr_deg_lb (by omega) π'
  have hips := pcr_degree_to_monomial_size_lb hmin π
  have hexp : n / 512 - 22 ≤ n / 512 + 1 - (cnfMaxLen cnf + 1) := by
    dsimp only [cnf]; omega
  have hsq : (n / 512 - 22) ^ 2 ≤ (n / 512 + 1 - (cnfMaxLen cnf + 1)) ^ 2 :=
    Nat.pow_le_pow_left hexp 2
  have hdiv : (n / 512 - 22) ^ 2 / (8 * (n * n)) ≤
      (n / 512 + 1 - (cnfMaxLen cnf + 1)) ^ 2 / (8 * (n * n)) :=
    Nat.div_le_div_right hsq
  have hdiv : (n / 512 - 22) ^ 2 / (8 * (n * n)) ≤
      (n / 512 + 1 - (cnfMaxLen cnf + 1)) ^ 2 / (8 * (n * n)) :=
    Nat.div_le_div_right hsq
  exact Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two hdiv) hips

/-! ## Section 4: Sherali–Adams Permutation Pseudo-Expectation & `Ω(√N)` Rank Lower Bound -/

private def insertAll {α : Type} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (y :: ·)

/-- All `|U|!` permutations of a vertex list `U`, generated recursively via all-position insertion. -/
def allPermLists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (allPermLists xs).flatMap (insertAll x)

private theorem insertAll_length {α : Type} (x : α) :
    ∀ xs : List α, (insertAll x xs).length = xs.length + 1
  | [] => rfl
  | _ :: ys => by
      dsimp only [insertAll]
      rw [List.length_cons, List.length_map, insertAll_length x ys, List.length_cons]

private theorem insertAll_elem_length {α : Type} (a : α) :
    ∀ {u w : List α}, w ∈ insertAll a u → w.length = u.length + 1
  | [], w, hw => by obtain rfl := List.mem_singleton.mp hw; rfl
  | hd :: tl, w, hw => by
      dsimp only [insertAll] at hw
      rcases List.mem_cons.mp hw with rfl | hmap
      · rfl
      · obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hmap
        rw [List.length_cons, List.length_cons, insertAll_elem_length a hw']

private theorem allPermLists_elem_length {α : Type} :
    ∀ {l1 l2 : List α}, l1 ∈ allPermLists l2 → l1.length = l2.length
  | l1, [], h => by obtain rfl := List.mem_singleton.mp h; rfl
  | l1, z :: zs, h => by
      obtain ⟨σ, hσ, hmem⟩ := List.mem_flatMap.mp h
      rw [insertAll_elem_length z hmem, allPermLists_elem_length hσ, List.length_cons]

private theorem allPermLists_length {α : Type} :
    ∀ xs : List α, (allPermLists xs).length = Nat.factorial xs.length
  | [] => rfl
  | x :: xs => by
      dsimp only [allPermLists, List.length_cons]
      have hconst : ∀ τ ∈ allPermLists xs, (insertAll x τ).length = xs.length + 1 := fun τ hτ => by
        rw [insertAll_length, allPermLists_elem_length hτ]
      have hflat : ∀ (L : List (List α)) (k : Nat),
          (∀ τ ∈ L, (insertAll x τ).length = k) →
          (L.flatMap (insertAll x)).length = L.length * k := by
        intro L k hL
        induction L with
        | nil => simp
        | cons t ts ih =>
            rw [List.flatMap_cons, List.length_append, hL t List.mem_cons_self,
              ih fun u hu => hL u (List.mem_cons_of_mem _ hu), List.length_cons]
            ring
      rw [hflat (allPermLists xs) (xs.length + 1) hconst, allPermLists_length xs, Nat.factorial_succ]
      ring

private theorem allPermLists_length_pos {α : Type} (xs : List α) :
    0 < (allPermLists xs).length := by
  rw [allPermLists_length]
  exact Nat.factorial_pos _

private theorem mem_insertAll_perm {α : Type} {x : α} :
    ∀ {xs σ : List α}, σ ∈ insertAll x xs → σ.Perm (x :: xs)
  | [], σ, h => by obtain rfl := List.mem_singleton.mp h; exact List.Perm.refl _
  | y :: ys, σ, h => by
      dsimp only [insertAll] at h
      rcases List.mem_cons.mp h with rfl | hmap
      · exact List.Perm.refl _
      · obtain ⟨σ', hσ', rfl⟩ := List.mem_map.mp hmap
        exact ((mem_insertAll_perm hσ').cons y).trans (List.Perm.swap x y ys)

private theorem mem_allPermLists_perm {α : Type} :
    ∀ {xs τ : List α}, τ ∈ allPermLists xs → τ.Perm xs
  | [], τ, h => by obtain rfl := List.mem_singleton.mp h; exact List.Perm.refl _
  | x :: xs, τ, h => by
      obtain ⟨σ, hσ, hmem⟩ := List.mem_flatMap.mp h
      exact (mem_insertAll_perm hmem).trans ((mem_allPermLists_perm hσ).cons x)

private theorem append_singleton_mem_insertAll {α : Type} (x : α) :
    ∀ xs : List α, xs ++ [x] ∈ insertAll x xs
  | [] => List.mem_cons_self
  | _ :: ys => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨ys ++ [x], append_singleton_mem_insertAll x ys, rfl⟩)

private theorem flatMap_cons_perm {α β : Type} (l : List α) (f : α → β) (g : α → List β) :
    (l.flatMap fun w => f w :: g w).Perm (l.map f ++ l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a as ih =>
      rw [List.flatMap_cons, List.map_cons]
      refine List.Perm.cons (f a) ?_
      refine (ih.append_left (g a)).trans ?_
      change (g a ++ (as.map f ++ as.flatMap g)).Perm (as.map f ++ (g a ++ as.flatMap g))
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right (as.flatMap g) List.perm_append_comm

private theorem perm_flatMap_left {α β : Type} {l1 l2 : List α} (h : l1.Perm l2) (f : α → List β) :
    (l1.flatMap f).Perm (l2.flatMap f) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons x _ ih => exact ih.append_left (f x)
  | swap x y l =>
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
        ← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem flatMap_perm_congr {α β : Type} (l : List α) {f g : α → List β}
    (h : ∀ x ∈ l, (f x).Perm (g x)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a as ih =>
      rw [List.flatMap_cons, List.flatMap_cons]
      exact (h a List.mem_cons_self).append (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem flatMap_map_cons {α β : Type} (l : List α) (f : α → List β) (g : β → β) :
    (l.flatMap fun w => (f w).map g) = (l.flatMap f).map g := by
  induction l with
  | nil => simp
  | cons w ws ih => simp [List.flatMap_cons, List.map_append, ih]

private theorem insertAll_cons_flatMap_perm {α : Type} (x y z : α) (zs : List α) :
    ((insertAll y (z :: zs)).flatMap (insertAll x)).Perm
      ((x :: y :: z :: zs) :: (y :: x :: z :: zs) ::
        (((insertAll x zs).map fun w => y :: z :: w) ++
          (((insertAll y zs).map fun w => x :: z :: w) ++
            ((insertAll y zs).flatMap (insertAll x)).map (z :: ·)))) := by
  dsimp only [insertAll]
  rw [List.flatMap_cons, List.flatMap_map]
  have hhead : insertAll x (y :: z :: zs) =
      (x :: y :: z :: zs) :: (y :: x :: z :: zs) ::
        ((insertAll x zs).map fun w => y :: z :: w) := by
    dsimp only [insertAll]
    rw [List.map_cons, List.map_map]
    rfl
  have htail : ((insertAll y zs).flatMap fun w => insertAll x (z :: w)).Perm
      (((insertAll y zs).map fun w => x :: z :: w) ++
        ((insertAll y zs).flatMap (insertAll x)).map (z :: ·)) := by
    have hstep : (insertAll y zs).flatMap (fun w => insertAll x (z :: w)) =
        (insertAll y zs).flatMap (fun w => (x :: z :: w) :: (insertAll x w).map (z :: ·)) := rfl
    rw [hstep, ← flatMap_map_cons (insertAll y zs) (insertAll x) (z :: ·)]
    exact flatMap_cons_perm (insertAll y zs) _ _
  rw [hhead, List.cons_append, List.cons_append]
  exact ((htail.append_left ((insertAll x zs).map fun w => y :: z :: w)).cons
    (y :: x :: z :: zs)).cons (x :: y :: z :: zs)

private theorem insertAll_flatMap_comm {α : Type} (x y : α) :
    ∀ τ : List α, ((insertAll y τ).flatMap (insertAll x)).Perm
      ((insertAll x τ).flatMap (insertAll y))
  | [] => by
      dsimp only [insertAll, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_nil]
      exact List.Perm.swap [y, x] [x, y] []
  | z :: zs => by
      have hL := insertAll_cons_flatMap_perm x y z zs
      have hR := insertAll_cons_flatMap_perm y x z zs
      have hmid : (((insertAll x zs).map fun w => y :: z :: w) ++
          (((insertAll y zs).map fun w => x :: z :: w) ++
            ((insertAll y zs).flatMap (insertAll x)).map (z :: ·))).Perm
          (((insertAll y zs).map fun w => x :: z :: w) ++
          (((insertAll x zs).map fun w => y :: z :: w) ++
            ((insertAll x zs).flatMap (insertAll y)).map (z :: ·))) := by
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.perm_append_comm.append ((insertAll_flatMap_comm x y zs).map (z :: ·))
      have htop := ((hmid.cons (y :: x :: z :: zs)).cons (x :: y :: z :: zs)).trans
        (List.Perm.swap (y :: x :: z :: zs) (x :: y :: z :: zs) _)
      exact (hL.trans htop).trans hR.symm

private theorem allPermLists_perm {α : Type} {xs ys : List α} (h : xs.Perm ys) :
    (allPermLists xs).Perm (allPermLists ys) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons x _ ih => exact perm_flatMap_left ih (insertAll x)
  | swap y x l =>
      dsimp only [allPermLists]
      rw [List.flatMap_assoc, List.flatMap_assoc]
      exact flatMap_perm_congr (allPermLists l) fun τ _ => insertAll_flatMap_comm x y τ
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem ratSum_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → ℚ) :
    SheraliAdamsCore.ratSum (l.flatMap f) g =
      SheraliAdamsCore.ratSum l (fun x => SheraliAdamsCore.ratSum (f x) g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [List.flatMap_cons, SheraliAdamsCore.ratSum_append, SheraliAdamsCore.ratSum_cons, ih]

private theorem ratSum_perm {α : Type} {l1 l2 : List α} (h : l1.Perm l2) (f : α → ℚ) :
    SheraliAdamsCore.ratSum l1 f = SheraliAdamsCore.ratSum l2 f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [SheraliAdamsCore.ratSum_cons, ih]
  | swap x y l =>
      simp only [SheraliAdamsCore.ratSum_cons]
      ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem ratSum_le_of_nodup_subset {α : Type} [DecidableEq α]
    {xs ys : List α} (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys)
    {f : α → ℚ} (hnn : ∀ y ∈ ys, 0 ≤ f y) :
    SheraliAdamsCore.ratSum xs f ≤ SheraliAdamsCore.ratSum ys f := by
  induction xs generalizing ys with
  | nil =>
      rw [SheraliAdamsCore.ratSum_nil]
      exact SheraliAdamsCore.ratSum_nonneg hnn
  | cons x rest ih =>
      obtain ⟨hx_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      have hx_ys : x ∈ ys := hsub x List.mem_cons_self
      have hperm : ys.Perm (x :: ys.erase x) := List.perm_cons_erase hx_ys
      rw [ratSum_perm hperm f, SheraliAdamsCore.ratSum_cons, SheraliAdamsCore.ratSum_cons]
      have hsub' : ∀ z ∈ rest, z ∈ ys.erase x := fun z hz => by
        have hzx : z ≠ x := fun heq => hx_nin (heq ▸ hz)
        exact (List.mem_erase_of_ne hzx).mpr (hsub z (List.mem_cons_of_mem _ hz))
      have hnn' : ∀ y ∈ ys.erase x, 0 ≤ f y := fun y hy => hnn y (List.mem_of_mem_erase hy)
      exact add_le_add (le_refl _) (ih hrest_nd hsub' hnn')

private theorem mem_le_ratSum_of_nonneg {α : Type} {xs : List α} {x : α} (hx : x ∈ xs)
    {f : α → ℚ} (hnn : ∀ y ∈ xs, 0 ≤ f y) : f x ≤ SheraliAdamsCore.ratSum xs f := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      rw [SheraliAdamsCore.ratSum_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_add_of_nonneg_right
          (SheraliAdamsCore.ratSum_nonneg fun z hz => hnn z (List.mem_cons_of_mem _ hz))
      · have hy0 : 0 ≤ f y := hnn y List.mem_cons_self
        have ih' := ih hmem fun z hz => hnn z (List.mem_cons_of_mem _ hz)
        linarith

private def rankIn {n : Nat} : List (Fin n) → Fin n → Nat
  | [], _ => 0
  | y :: ys, u => if y = u then 0 else rankIn ys u + 1

private theorem rankIn_lt_length {n : Nat} : ∀ {τ : List (Fin n)} {u : Fin n},
    u ∈ τ → rankIn τ u < τ.length
  | [], _, h => by cases h
  | y :: ys, u, h => by
      dsimp only [rankIn, List.length_cons]
      by_cases hyu : y = u
      · simp [hyu]
      · simp only [hyu, ↓reduceIte]
        rcases List.mem_cons.mp h with rfl | hu
        · exact absurd rfl hyu
        · have := rankIn_lt_length hu; omega

private theorem rankIn_eq_length_of_notMem {n : Nat} : ∀ {τ : List (Fin n)} {u : Fin n},
    u ∉ τ → rankIn τ u = τ.length
  | [], _, _ => rfl
  | y :: ys, u, h => by
      have hyu : y ≠ u := fun heq => h (heq ▸ List.mem_cons_self)
      have huys : u ∉ ys := fun hu => h (List.mem_cons_of_mem _ hu)
      dsimp only [rankIn, List.length_cons]
      simp only [hyu, ↓reduceIte, rankIn_eq_length_of_notMem huys]

private theorem rankIn_insertAll_lt {n : Nat} {x u v : Fin n} (hux : u ≠ x) (hvx : v ≠ x) :
    ∀ {xs σ : List (Fin n)}, σ ∈ insertAll x xs →
      (rankIn σ u < rankIn σ v ↔ rankIn xs u < rankIn xs v)
  | [], σ, h => by
      obtain rfl := List.mem_singleton.mp h
      dsimp only [rankIn]
      simp [hux.symm, hvx.symm]
  | y :: ys, σ, h => by
      dsimp only [insertAll] at h
      rcases List.mem_cons.mp h with rfl | hmap
      · dsimp only [rankIn]
        simp only [hux.symm, hvx.symm, ↓reduceIte]
        exact ⟨fun h1 => Nat.succ_lt_succ_iff.mp h1, fun h1 => Nat.succ_lt_succ h1⟩
      · obtain ⟨σ', hσ', rfl⟩ := List.mem_map.mp hmap
        dsimp only [rankIn]
        by_cases hyu : y = u <;> by_cases hyv : y = v
        · subst hyu; subst hyv; simp
        · have huv : u ≠ v := fun e => hyv (hyu.trans e)
          subst hyu; simp [huv]
        · have huv : u ≠ v := fun e => hyu (hyv.trans e.symm)
          subst hyv; simp [hyu, huv]
        · simp only [hyu, hyv, ↓reduceIte]
          have ih := rankIn_insertAll_lt hux hvx hσ'
          omega

/-- Strict total-order Boolean assignment induced on edge variables `gtVar n i j` by linear vertex
ordering `τ : List (Fin n)`. -/
def orderAssign (n : Nat) (τ : List (Fin n)) : Assignment (n * n) :=
  fun e =>
    let p := decodeGtVar n e
    if p.1 = p.2 then false else decide (rankIn τ p.1 < rankIn τ p.2)

private theorem orderAssign_insertAll_eq {n : Nat} {x : Fin n} {xs σ : List (Fin n)}
    (hσ : σ ∈ insertAll x xs) {e : Fin (n * n)}
    (h1 : (decodeGtVar n e).1 ≠ x) (h2 : (decodeGtVar n e).2 ≠ x) :
    orderAssign n σ e = orderAssign n xs e := by
  dsimp only [orderAssign]
  split_ifs with heq
  · rfl
  · congr 1
    exact propext (rankIn_insertAll_lt h1 h2 hσ)

private theorem orderAssign_tail_lt {n : Nat} {τ : List (Fin n)} {i j : Fin n}
    (hi : i ∈ τ) (hj : j ∉ τ) : orderAssign n (τ ++ [j]) (gtVar n i j) = true := by
  have hij : i ≠ j := fun heq => hj (heq ▸ hi)
  have hrk : ∀ (w : List (Fin n)) (u : Fin n), u ∈ w → rankIn (w ++ [j]) u = rankIn w u := by
    intro w u hu
    induction w with
    | nil => cases hu
    | cons y ys ih =>
        dsimp only [List.cons_append, rankIn]
        by_cases hyu : y = u
        · simp [hyu]
        · rcases List.mem_cons.mp hu with rfl | hu'
          · exact absurd rfl hyu
          · simp [hyu, ih hu']
  have hrk_j : ∀ (w : List (Fin n)), j ∉ w → rankIn (w ++ [j]) j = w.length := by
    intro w hw
    induction w with
    | nil => simp [rankIn]
    | cons y ys ih =>
        have hyj : y ≠ j := fun heq => hw (heq ▸ List.mem_cons_self)
        have hys : j ∉ ys := fun hm => hw (List.mem_cons_of_mem _ hm)
        dsimp only [List.cons_append, rankIn, List.length_cons]
        simp [hyj, ih hys]
  dsimp only [orderAssign]
  simp only [decodeGtVar_gtVar, hij, ↓reduceIte, decide_eq_true_eq]
  rw [hrk τ i hi, hrk_j τ hj]
  exact rankIn_lt_length hi

private theorem orderAssign_asym {n : Nat} (τ : List (Fin n)) (i j : Fin n) (hij : i ≠ j) :
    ¬ (orderAssign n τ (gtVar n i j) = true ∧ orderAssign n τ (gtVar n j i) = true) := by
  rintro ⟨h1, h2⟩
  dsimp only [orderAssign] at h1 h2
  simp only [decodeGtVar_gtVar, hij, hij.symm, ↓reduceIte, decide_eq_true_eq] at h1 h2
  omega

private theorem orderAssign_trans {n : Nat} (τ : List (Fin n)) (i j k : Fin n)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h1 : orderAssign n τ (gtVar n i j) = true)
    (h2 : orderAssign n τ (gtVar n j k) = true) :
    orderAssign n τ (gtVar n i k) = true := by
  dsimp only [orderAssign] at h1 h2 ⊢
  simp only [decodeGtVar_gtVar, hij, hjk, hik, ↓reduceIte, decide_eq_true_eq] at h1 h2 ⊢
  omega

private noncomputable def avgOverPerms {n : Nat} (U : List (Fin n)) (f : List (Fin n) → ℚ) : ℚ :=
  SheraliAdamsCore.ratSum (allPermLists U) f / ((allPermLists U).length : ℚ)

private theorem avgOverPerms_perm {n : Nat} {U1 U2 : List (Fin n)} (h : U1.Perm U2)
    (f : List (Fin n) → ℚ) : avgOverPerms U1 f = avgOverPerms U2 f := by
  dsimp only [avgOverPerms]
  have hp := allPermLists_perm h
  rw [ratSum_perm hp f, hp.length_eq]

private theorem avgOverPerms_nonneg {n : Nat} (U : List (Fin n)) {f : List (Fin n) → ℚ}
    (h : ∀ τ ∈ allPermLists U, 0 ≤ f τ) : 0 ≤ avgOverPerms U f := by
  dsimp only [avgOverPerms]
  exact div_nonneg (SheraliAdamsCore.ratSum_nonneg h) (Nat.cast_nonneg _)

private theorem avgOverPerms_cons_eq {n : Nat} (x : Fin n) (U : List (Fin n))
    (f : List (Fin n) → ℚ)
    (hf : ∀ τ ∈ allPermLists U, ∀ σ ∈ insertAll x τ, f σ = f τ) :
    avgOverPerms (x :: U) f = avgOverPerms U f := by
  dsimp only [avgOverPerms, allPermLists]
  rw [ratSum_flatMap]
  have hsum_in : SheraliAdamsCore.ratSum (allPermLists U)
      (fun τ => SheraliAdamsCore.ratSum (insertAll x τ) f) =
      SheraliAdamsCore.ratSum (allPermLists U)
        (fun τ => ((U.length + 1 : Nat) : ℚ) * f τ) := by
    refine SheraliAdamsCore.ratSum_congr fun τ hτ => ?_
    have hcon := SheraliAdamsCore.ratSum_congr fun σ hσ => hf τ hτ σ hσ
    have hconst : ∀ (xs : List (List (Fin n))) (c : ℚ),
        SheraliAdamsCore.ratSum xs (fun _ => c) = (xs.length : ℚ) * c := by
      intro xs c
      induction xs with
      | nil => simp [SheraliAdamsCore.ratSum_nil]
      | cons _ ts ih =>
          rw [SheraliAdamsCore.ratSum_cons, ih, List.length_cons, Nat.cast_succ, add_mul, one_mul]
          ring
    rw [hcon, hconst, insertAll_length, (mem_allPermLists_perm hτ).length_eq]
  rw [hsum_in, SheraliAdamsCore.ratSum_mul_left]
  have hlen : ((allPermLists (x :: U)).length : ℚ) =
      ((U.length + 1 : Nat) : ℚ) * ((allPermLists U).length : ℚ) := by
    rw [allPermLists_length, List.length_cons, Nat.factorial_succ, allPermLists_length]
    push_cast
    ring
  dsimp only [allPermLists] at hlen
  rw [hlen]
  have hne1 : ((U.length + 1 : Nat) : ℚ) ≠ 0 := by positivity
  have hne2 : ((allPermLists U).length : ℚ) ≠ 0 := by
    have := allPermLists_length_pos U
    exact_mod_cast Nat.ne_of_gt this
  field_simp

private theorem avgOverPerms_subset_nodup {n : Nat} {U1 U2 : List (Fin n)}
    (hnd1 : U1.Nodup) (hnd2 : U2.Nodup) (hsub : ∀ x ∈ U1, x ∈ U2)
    (g : Assignment (n * n) → ℚ)
    (hg : ∀ a1 a2 : Assignment (n * n),
      (∀ e : Fin (n * n), (decodeGtVar n e).1 ∈ U1 → (decodeGtVar n e).2 ∈ U1 → a1 e = a2 e) →
      g a1 = g a2) :
    avgOverPerms U2 (fun τ => g (orderAssign n τ)) =
      avgOverPerms U1 (fun τ => g (orderAssign n τ)) := by
  let extra := U2.filter fun x => decide (x ∉ U1)
  have hnd_ex : extra.Nodup := hnd2.filter _
  have hdisj : ∀ x ∈ extra, x ∉ U1 := fun x hx =>
    of_decide_eq_true (List.mem_filter.mp hx).2
  have hperm : U2.Perm (extra ++ U1) := by
    refine (List.perm_ext_iff_of_nodup hnd2 ?_).mpr fun z => ?_
    · exact List.nodup_append.mpr ⟨hnd_ex, hnd1, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
    · simp only [extra, List.mem_append, List.mem_filter, decide_eq_true_eq]
      constructor
      · intro hz; by_cases h1 : z ∈ U1 <;> [exact Or.inr h1; exact Or.inl ⟨hz, h1⟩]
      · rintro (⟨hz, _⟩ | hz) <;> [exact hz; exact hsub z hz]
  rw [avgOverPerms_perm hperm _]
  have hex_all : ∀ ex : List (Fin n), (∀ x ∈ ex, x ∉ U1) →
      avgOverPerms (ex ++ U1) (fun τ => g (orderAssign n τ)) =
        avgOverPerms U1 (fun τ => g (orderAssign n τ)) := by
    intro ex hex
    induction ex with
    | nil => rfl
    | cons x xs ih =>
        have hx_nU : x ∉ U1 := hex x List.mem_cons_self
        have hxs_nU : ∀ z ∈ xs, z ∉ U1 := fun z hz => hex z (List.mem_cons_of_mem _ hz)
        rw [List.cons_append]
        have hxs_eq : avgOverPerms (x :: (xs ++ U1)) (fun τ => g (orderAssign n τ)) =
            avgOverPerms (xs ++ U1) (fun τ => g (orderAssign n τ)) := by
          refine avgOverPerms_cons_eq x (xs ++ U1) (fun τ => g (orderAssign n τ)) fun τ hτ σ hσ => ?_
          refine hg (orderAssign n σ) (orderAssign n τ) fun e h1 h2 => ?_
          have h1' : (decodeGtVar n e).1 ≠ x := fun heq => hx_nU (heq ▸ h1)
          have h2' : (decodeGtVar n e).2 ≠ x := fun heq => hx_nU (heq ▸ h2)
          exact orderAssign_insertAll_eq hσ h1' h2'
        rw [hxs_eq]
        exact ih hxs_nU
  exact hex_all extra hdisj

private def monoVerts {n : Nat} (m : SheraliAdamsCore.Monomial (n * n)) : List (Fin n) :=
  dedupLits (m.vars.flatMap fun e => [(decodeGtVar n e).1, (decodeGtVar n e).2])

private theorem monoVerts_nodup {n : Nat} (m : SheraliAdamsCore.Monomial (n * n)) :
    (monoVerts m).Nodup :=
  nodup_dedupLits _

private theorem mem_monoVerts_iff {n : Nat} (m : SheraliAdamsCore.Monomial (n * n)) (u : Fin n) :
    u ∈ monoVerts m ↔ ∃ e ∈ m.vars, (decodeGtVar n e).1 = u ∨ (decodeGtVar n e).2 = u := by
  dsimp only [monoVerts]
  rw [mem_dedupLits, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, hu⟩
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact ⟨e, he, Or.inl rfl⟩
    · obtain rfl := List.mem_singleton.mp hu'
      exact ⟨e, he, Or.inr rfl⟩
  · rintro ⟨e, he, hor⟩
    refine ⟨e, he, ?_⟩
    rcases hor with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- Exact uniform permutation marginal `gtPermMono n m` averaging `m.eval` over all `|monoVerts m|!`
strict linear orderings of vertices touched by `m`. -/
noncomputable def gtPermMono (n : Nat) (m : SheraliAdamsCore.Monomial (n * n)) : ℚ :=
  avgOverPerms (monoVerts m) (fun τ => if m.eval (orderAssign n τ) then 1 else 0)

private theorem evalLinear_gtPermMono_eq_avg {n : Nat} (U : List (Fin n)) (hnd : U.Nodup)
    (p : SheraliAdamsCore.MLPoly (n * n))
    (hp : p.varsIn (fun e => (decodeGtVar n e).1 ∈ U ∧ (decodeGtVar n e).2 ∈ U)) :
    SheraliAdamsCore.evalLinear (gtPermMono n) p =
      avgOverPerms U (fun τ => (p.eval (orderAssign n τ) : ℚ)) := by
  have hm_avg : ∀ mc ∈ p.terms,
      gtPermMono n mc.1 =
        avgOverPerms U (fun τ => if mc.1.eval (orderAssign n τ) then 1 else 0) := fun mc hmc => by
    have hsub : ∀ u ∈ monoVerts mc.1, u ∈ U := fun u hu => by
      obtain ⟨e, he, hor⟩ := (mem_monoVerts_iff mc.1 u).mp hu
      obtain ⟨h1, h2⟩ := hp mc hmc e he
      rcases hor with rfl | rfl <;> assumption
    symm
    refine avgOverPerms_subset_nodup (monoVerts_nodup mc.1) hnd hsub
      (fun a => if mc.1.eval a then 1 else 0) fun a1 a2 heq => ?_
    have heval : mc.1.eval a1 = mc.1.eval a2 := by
      dsimp only [SheraliAdamsCore.Monomial.eval]
      have hcongr : ∀ e ∈ mc.1.vars, a1 e = a2 e := fun e he =>
        heq e ((mem_monoVerts_iff mc.1 _).mpr ⟨e, he, Or.inl rfl⟩)
          ((mem_monoVerts_iff mc.1 _).mpr ⟨e, he, Or.inr rfl⟩)
      have hvars_eq : ∀ vs : List (Fin (n * n)), (∀ e ∈ vs, a1 e = a2 e) →
          vs.all (fun v => a1 v) = vs.all (fun v => a2 v) := by
        intro vs hvs
        induction vs with
        | nil => rfl
        | cons e es ih =>
            rw [List.all_cons, List.all_cons, hvs e List.mem_cons_self,
              ih fun z hz => hvs z (List.mem_cons_of_mem _ hz)]
      exact hvars_eq mc.1.vars hcongr
    rw [heval]
  dsimp only [SheraliAdamsCore.evalLinear]
  have h1 : SheraliAdamsCore.ratSum p.terms (fun mc => (mc.2 : ℚ) * gtPermMono n mc.1) =
      SheraliAdamsCore.ratSum p.terms (fun mc =>
        SheraliAdamsCore.ratSum (allPermLists U) (fun τ =>
          if mc.1.eval (orderAssign n τ) then (mc.2 : ℚ) else 0) /
          ((allPermLists U).length : ℚ)) := by
    refine SheraliAdamsCore.ratSum_congr fun mc hmc => ?_
    rw [hm_avg mc hmc]
    dsimp only [avgOverPerms]
    rw [mul_div_assoc', ← SheraliAdamsCore.ratSum_mul_left]
    congr 1
    refine SheraliAdamsCore.ratSum_congr fun τ _ => ?_
    cases mc.1.eval (orderAssign n τ) <;> simp
  rw [h1]
  dsimp only [avgOverPerms]
  simp only [div_eq_mul_inv]
  rw [SheraliAdamsCore.ratSum_mul_right, SheraliAdamsCore.ratSum_comm]
  congr 1
  refine SheraliAdamsCore.ratSum_congr fun τ _ => ?_
  dsimp only [SheraliAdamsCore.MLPoly.eval]
  rw [← SheraliAdamsCore.ratSum_intCast]
  refine SheraliAdamsCore.ratSum_congr fun mc _ => ?_
  cases mc.1.eval (orderAssign n τ) <;> simp

private def localListLitPoly {N : Nat} : List (Lit N) → SheraliAdamsCore.MLPoly N
  | [] => SheraliAdamsCore.MLPoly.one N
  | l :: ls => (SheraliAdamsCore.litPoly l).mul (localListLitPoly ls)

private theorem junta_toMLPoly_equiv_local {N : Nat} (J : SheraliAdamsCore.JuntaTerm N) :
    J.toMLPoly.Equiv (localListLitPoly (dedupLits J.lits)) := by
  have hmem : ∀ l : Lit N, l ∈ J.lits ↔ l ∈ dedupLits J.lits := fun _ => mem_dedupLits.symm
  have h0 := SheraliAdamsCore.JuntaTerm.toMLPoly_equiv_of_mem_iff
    (J₁ := J) (J₂ := ⟨dedupLits J.lits⟩) hmem
  refine h0.trans ?_
  generalize dedupLits J.lits = ls
  induction ls with
  | nil => exact SheraliAdamsCore.MLPoly.Equiv.refl _
  | cons l rest ih =>
      have hm_iff : ∀ x : Lit N,
          x ∈ ((SheraliAdamsCore.JuntaTerm.ofLit l).mul ⟨rest⟩).lits ↔
          x ∈ (⟨l :: rest⟩ : SheraliAdamsCore.JuntaTerm N).lits := fun _ => Iff.rfl
      have h1 := SheraliAdamsCore.JuntaTerm.toMLPoly_equiv_of_mem_iff hm_iff
      have h2 := SheraliAdamsCore.JuntaTerm.toMLPoly_mul_equiv
        (SheraliAdamsCore.JuntaTerm.ofLit l) ⟨rest⟩
      have h3 := SheraliAdamsCore.MLPoly.equiv_mul
        (SheraliAdamsCore.JuntaTerm.toMLPoly_ofLit_equiv l) ih
      exact h1.symm.trans (h2.trans h3)

private theorem litPoly_varsIn {N : Nat} (l : Lit N) (inDom : Fin N → Prop)
    (hl : inDom l.var) : (SheraliAdamsCore.litPoly l).varsIn inDom := by
  intro mc hmc v hv
  rcases l with ⟨w, (_ | _)⟩
  · dsimp only [SheraliAdamsCore.litPoly] at hmc
    rcases List.mem_cons.mp hmc with rfl | hr
    · cases hv
    · obtain rfl := List.mem_singleton.mp hr
      obtain rfl := List.mem_singleton.mp hv
      exact hl
  · dsimp only [SheraliAdamsCore.litPoly, SheraliAdamsCore.MLPoly.var] at hmc
    obtain rfl := List.mem_singleton.mp hmc
    obtain rfl := List.mem_singleton.mp hv
    exact hl

private theorem mul_varsIn {N : Nat} {p q : SheraliAdamsCore.MLPoly N} {inDom : Fin N → Prop}
    (hp : p.varsIn inDom) (hq : q.varsIn inDom) : (p.mul q).varsIn inDom := by
  intro mc hmc v hv
  dsimp only [SheraliAdamsCore.MLPoly.mul] at hmc
  obtain ⟨mc₁, hmc₁, hmap⟩ := List.mem_flatMap.mp hmc
  obtain ⟨mc₂, hmc₂, rfl⟩ := List.mem_map.mp hmap
  rcases (SheraliAdamsCore.Monomial.mem_mul mc₁.1 mc₂.1 v).mp hv with hv1 | hv2
  · exact hp mc₁ hmc₁ v hv1
  · exact hq mc₂ hmc₂ v hv2

private theorem add_varsIn {N : Nat} {p q : SheraliAdamsCore.MLPoly N} {inDom : Fin N → Prop}
    (hp : p.varsIn inDom) (hq : q.varsIn inDom) : (p.add q).varsIn inDom := by
  intro mc hmc v hv
  dsimp only [SheraliAdamsCore.MLPoly.add] at hmc
  rcases List.mem_append.mp hmc with h1 | h2
  · exact hp mc h1 v hv
  · exact hq mc h2 v hv

private theorem localListLitPoly_varsIn {N : Nat} (ls : List (Lit N)) (inDom : Fin N → Prop)
    (h : ∀ l ∈ ls, inDom l.var) : (localListLitPoly ls).varsIn inDom := by
  induction ls with
  | nil =>
      intro mc hmc v hv
      obtain rfl := List.mem_singleton.mp hmc
      cases hv
  | cons l rest ih =>
      exact mul_varsIn (litPoly_varsIn l inDom (h l List.mem_cons_self))
        (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private def rawClausePoly {N : Nat} (c : Clause N) : SheraliAdamsCore.MLPoly N :=
  (c.foldr (fun l acc => (SheraliAdamsCore.litPoly l).add acc)
    (SheraliAdamsCore.MLPoly.zero N)).add (SheraliAdamsCore.MLPoly.const N (-1))

private theorem clausePoly_equiv_raw {N : Nat} (c : Clause N) :
    (SheraliAdamsCore.clausePoly c).Equiv (rawClausePoly c) :=
  SheraliAdamsCore.MLPoly.compress_equiv _

private theorem rawClausePoly_varsIn {N : Nat} (c : Clause N) (inDom : Fin N → Prop)
    (h : ∀ l ∈ c, inDom l.var) : (rawClausePoly c).varsIn inDom := by
  refine add_varsIn ?_ (fun mc hmc v hv => by
    have hconst : SheraliAdamsCore.MLPoly.const N (-1) =
        ⟨[(SheraliAdamsCore.Monomial.one N, -1)]⟩ := rfl
    rw [hconst] at hmc
    obtain rfl := List.mem_singleton.mp hmc
    cases hv)
  induction c with
  | nil => intro mc hmc; cases hmc
  | cons l rest ih =>
      exact add_varsIn (litPoly_varsIn l inDom (h l List.mem_cons_self))
        (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem evalLinear_mul_rawClausePoly {N : Nat} (μ : SheraliAdamsCore.Monomial N → ℚ)
    (p : SheraliAdamsCore.MLPoly N) (c : Clause N) :
    SheraliAdamsCore.evalLinear μ (p.mul (rawClausePoly c)) =
      SheraliAdamsCore.ratSum c (fun l =>
        SheraliAdamsCore.evalLinear μ (p.mul (SheraliAdamsCore.litPoly l))) -
        SheraliAdamsCore.evalLinear μ p := by
  dsimp only [rawClausePoly]
  rw [SheraliAdamsCore.evalLinear_eq_of_equiv μ (SheraliAdamsCore.MLPoly.mul_add_equiv _ _ _),
    SheraliAdamsCore.evalLinear_add]
  have hconst : SheraliAdamsCore.evalLinear μ
      (p.mul (SheraliAdamsCore.MLPoly.const N (-1))) = -SheraliAdamsCore.evalLinear μ p := by
    have hcm : SheraliAdamsCore.MLPoly.const N (-1) =
        ⟨[(SheraliAdamsCore.Monomial.one N, -1)]⟩ := by
      dsimp only [SheraliAdamsCore.MLPoly.const]
      simp
    dsimp only [SheraliAdamsCore.evalLinear, SheraliAdamsCore.MLPoly.mul]
    rw [hcm]
    simp only [List.map_cons, List.map_nil]
    have hflat : (p.terms.flatMap fun mc₁ =>
        [(mc₁.1.mul (SheraliAdamsCore.Monomial.one N), mc₁.2 * (-1))]) =
        p.terms.map fun mc₁ => (mc₁.1, -mc₁.2) := by
      clear hcm
      induction p.terms with
      | nil => rfl
      | cons mc rest ih =>
          rw [List.flatMap_cons, List.map_cons, SheraliAdamsCore.Monomial.mul_one, ih]
          simp
    rw [hflat, SheraliAdamsCore.ratSum_map]
    clear hflat hcm
    induction p.terms with
    | nil => simp [SheraliAdamsCore.ratSum_nil]
    | cons mc rest ih =>
        rw [SheraliAdamsCore.ratSum_cons, SheraliAdamsCore.ratSum_cons, ih]
        simp only [Int.cast_neg]
        ring
  rw [hconst, sub_eq_add_neg]
  congr 1
  induction c with
  | nil =>
      simp only [List.foldr_nil, SheraliAdamsCore.ratSum_nil, SheraliAdamsCore.MLPoly.zero,
        SheraliAdamsCore.MLPoly.mul, SheraliAdamsCore.evalLinear]
      clear hconst
      induction p.terms with
      | nil => rfl
      | cons _ rest ih => simpa [List.flatMap_cons] using ih
  | cons l ls ih =>
      rw [List.foldr_cons, SheraliAdamsCore.ratSum_cons,
        SheraliAdamsCore.evalLinear_eq_of_equiv μ (SheraliAdamsCore.MLPoly.mul_add_equiv _ _ _),
        SheraliAdamsCore.evalLinear_add, ih]

private def juntaVertList (n : Nat) (J : SheraliAdamsCore.JuntaTerm (n * n)) : List (Fin n) :=
  (dedupLits J.lits).flatMap fun l => [(decodeGtVar n l.var).1, (decodeGtVar n l.var).2]

private theorem juntaVertList_length_le {n : Nat} (J : SheraliAdamsCore.JuntaTerm (n * n)) :
    (juntaVertList n J).length ≤ 2 * J.deg := by
  dsimp only [juntaVertList, SheraliAdamsCore.JuntaTerm.deg]
  generalize dedupLits J.lits = ls
  induction ls with
  | nil => simp
  | cons l rest ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      simp only [List.length_cons, List.length_nil]
      omega

private theorem juntaVertList_covers {n : Nat} (J : SheraliAdamsCore.JuntaTerm (n * n)) :
    ∀ l ∈ dedupLits J.lits,
      (decodeGtVar n l.var).1 ∈ juntaVertList n J ∧
      (decodeGtVar n l.var).2 ∈ juntaVertList n J := fun l hl => by
  dsimp only [juntaVertList]
  exact ⟨List.mem_flatMap.mpr ⟨l, hl, List.mem_cons_self⟩,
    List.mem_flatMap.mpr ⟨l, hl, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

/-- **Galesi–Lauria Permutation Sherali–Adams Pseudo-Expectation on `GT_n`:**
For every `n ≥ 2` and degree `d` with `4 * d ≤ n + 1`, averaging every monomial over uniform
permutations of the vertices it touches yields a valid `SheraliAdamsCore.SAPseudoExpectation d (gtCNF n)`. -/
noncomputable def gtPermPseudoExpectation (n d : Nat) (hn : 2 ≤ n) (hd : 4 * d ≤ n + 1) :
    SheraliAdamsCore.SAPseudoExpectation d (gtCNF n) where
  mono := gtPermMono n
  norm_one := by
    dsimp only [SheraliAdamsCore.evalLinear, SheraliAdamsCore.MLPoly.one]
    rw [SheraliAdamsCore.ratSum_cons, SheraliAdamsCore.ratSum_nil, add_zero]
    dsimp only [gtPermMono, monoVerts, avgOverPerms, SheraliAdamsCore.Monomial.one]
    have hde : dedupLits ([] : List (Fin n)) = [] := rfl
    rw [List.flatMap_nil, hde]
    dsimp only [allPermLists]
    simp [SheraliAdamsCore.ratSum_cons, SheraliAdamsCore.ratSum_nil, SheraliAdamsCore.Monomial.eval]
  junta_nonneg := by
    intro J _
    let pJ := localListLitPoly (dedupLits J.lits)
    let U := dedupLits (juntaVertList n J)
    have hnd : U.Nodup := nodup_dedupLits _
    have hvars : pJ.varsIn (fun e => (decodeGtVar n e).1 ∈ U ∧ (decodeGtVar n e).2 ∈ U) := by
      refine localListLitPoly_varsIn _ _ fun l hl => ?_
      obtain ⟨h1, h2⟩ := juntaVertList_covers J l hl
      exact ⟨mem_dedupLits.mpr h1, mem_dedupLits.mpr h2⟩
    rw [SheraliAdamsCore.evalLinear_eq_of_equiv (gtPermMono n) (junta_toMLPoly_equiv_local J),
      evalLinear_gtPermMono_eq_avg U hnd pJ hvars]
    refine avgOverPerms_nonneg U fun τ _ => ?_
    rw [← SheraliAdamsCore.MLPoly.eval_eq_of_equiv (junta_toMLPoly_equiv_local J)]
    exact_mod_cast J.toMLPoly_eval_nonneg (orderAssign n τ)
  axiom_nonneg := by
    intro c hc J hdeg
    let pJ := localListLitPoly (dedupLits J.lits)
    have hpJ_eq : J.toMLPoly.Equiv pJ := junta_toMLPoly_equiv_local J
    have hc_eq : (SheraliAdamsCore.clausePoly c).Equiv (rawClausePoly c) := clausePoly_equiv_raw c
    have hmul_eq : (J.toMLPoly.mul (SheraliAdamsCore.clausePoly c)).Equiv
        (pJ.mul (rawClausePoly c)) :=
      SheraliAdamsCore.MLPoly.equiv_mul hpJ_eq hc_eq
    have hcases : (∃ i j : Fin n, i ≠ j ∧ c = gtAsymClause n i j) ∨
        (∃ i j k : Fin n, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ c = gtTransClause n i j k) ∨
        (∃ i : Fin n, c = gtNoMaxClause n i) := by
      dsimp only [gtCNF] at hc
      rcases List.mem_append.mp hc with h12 | hno
      · rcases List.mem_append.mp h12 with hasym | htrans
        · dsimp only [gtAsymClauses] at hasym
          obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hasym
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
          exact Or.inl ⟨i, j, Ne.symm (of_decide_eq_true (List.mem_filter.mp hj).2), rfl⟩
        · dsimp only [gtTransClauses] at htrans
          obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp htrans
          obtain ⟨j, hj, hij⟩ := List.mem_flatMap.mp hi
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hij
          have hfk := (List.mem_filter.mp hk).2
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hfk
          exact Or.inr (Or.inl ⟨i, j, k, Ne.symm (of_decide_eq_true (List.mem_filter.mp hj).2),
            hfk.2.symm, hfk.1.symm, rfl⟩)
      · dsimp only [gtNoMaxClauses] at hno
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hno
        exact Or.inr (Or.inr ⟨i, rfl⟩)
    rcases hcases with ⟨i, j, hij, rfl⟩ | ⟨i, j, k, hij, hjk, hik, rfl⟩ | ⟨i, rfl⟩
    · let U := dedupLits (i :: j :: juntaVertList n J)
      have hnd : U.Nodup := nodup_dedupLits _
      have hpJ_vars : pJ.varsIn (fun e => (decodeGtVar n e).1 ∈ U ∧ (decodeGtVar n e).2 ∈ U) :=
        localListLitPoly_varsIn _ _ fun l hl => by
          obtain ⟨h1, h2⟩ := juntaVertList_covers J l hl
          exact ⟨mem_dedupLits.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1)),
            mem_dedupLits.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2))⟩
      have hc_vars : (rawClausePoly (gtAsymClause n i j)).varsIn
          (fun e => (decodeGtVar n e).1 ∈ U ∧ (decodeGtVar n e).2 ∈ U) :=
        rawClausePoly_varsIn _ _ fun l hl => by
          simp only [gtAsymClause, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;>
            simp [U, mem_dedupLits, decodeGtVar_gtVar]
      rw [SheraliAdamsCore.evalLinear_eq_of_equiv (gtPermMono n) hmul_eq,
        evalLinear_gtPermMono_eq_avg U hnd _ (mul_varsIn hpJ_vars hc_vars)]
      refine avgOverPerms_nonneg U fun τ _ => ?_
      rw [SheraliAdamsCore.MLPoly.eval_mul, Int.cast_mul]
      rw [← SheraliAdamsCore.MLPoly.eval_eq_of_equiv hpJ_eq,
        ← SheraliAdamsCore.MLPoly.eval_eq_of_equiv hc_eq]
      have hj_nn : (0 : ℚ) ≤ (J.toMLPoly.eval (orderAssign n τ) : ℚ) := by
        exact_mod_cast J.toMLPoly_eval_nonneg (orderAssign n τ)
      have hsat : (gtAsymClause n i j).eval (orderAssign n τ) = true := by
        by_contra hfal
        have h1 : orderAssign n τ (gtVar n i j) = true := by
          cases hv : orderAssign n τ (gtVar n i j) with
          | true => rfl
          | false =>
              have ht : (gtAsymClause n i j).eval (orderAssign n τ) = true := by
                simp [gtAsymClause, Clause.eval, Lit.eval, hv]
              exact absurd ht hfal
        have h2 : orderAssign n τ (gtVar n j i) = true := by
          cases hv : orderAssign n τ (gtVar n j i) with
          | true => rfl
          | false =>
              have ht : (gtAsymClause n i j).eval (orderAssign n τ) = true := by
                simp [gtAsymClause, Clause.eval, Lit.eval, hv]
              exact absurd ht hfal
        exact orderAssign_asym τ i j hij ⟨h1, h2⟩
      have hc_nn : (0 : ℚ) ≤ ((SheraliAdamsCore.clausePoly (gtAsymClause n i j)).eval
          (orderAssign n τ) : ℚ) := by
        exact_mod_cast SheraliAdamsCore.clausePoly_eval_nonneg _ _ hsat
      exact mul_nonneg hj_nn hc_nn
    · let U := dedupLits (i :: j :: k :: juntaVertList n J)
      have hnd : U.Nodup := nodup_dedupLits _
      have hpJ_vars : pJ.varsIn (fun e => (decodeGtVar n e).1 ∈ U ∧ (decodeGtVar n e).2 ∈ U) :=
        localListLitPoly_varsIn _ _ fun l hl => by
          obtain ⟨h1, h2⟩ := juntaVertList_covers J l hl
          exact ⟨mem_dedupLits.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ h1))),
            mem_dedupLits.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ h2)))⟩
      have hc_vars : (rawClausePoly (gtTransClause n i j k)).varsIn
          (fun e => (decodeGtVar n e).1 ∈ U ∧ (decodeGtVar n e).2 ∈ U) :=
        rawClausePoly_varsIn _ _ fun l hl => by
          simp only [gtTransClause, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;>
            simp [U, mem_dedupLits, decodeGtVar_gtVar]
      rw [SheraliAdamsCore.evalLinear_eq_of_equiv (gtPermMono n) hmul_eq,
        evalLinear_gtPermMono_eq_avg U hnd _ (mul_varsIn hpJ_vars hc_vars)]
      refine avgOverPerms_nonneg U fun τ _ => ?_
      rw [SheraliAdamsCore.MLPoly.eval_mul, Int.cast_mul]
      rw [← SheraliAdamsCore.MLPoly.eval_eq_of_equiv hpJ_eq,
        ← SheraliAdamsCore.MLPoly.eval_eq_of_equiv hc_eq]
      have hj_nn : (0 : ℚ) ≤ (J.toMLPoly.eval (orderAssign n τ) : ℚ) := by
        exact_mod_cast J.toMLPoly_eval_nonneg (orderAssign n τ)
      have hsat : (gtTransClause n i j k).eval (orderAssign n τ) = true := by
        by_contra hfal
        have h1 : orderAssign n τ (gtVar n i j) = true := by
          cases hv : orderAssign n τ (gtVar n i j) with
          | true => rfl
          | false =>
              have ht : (gtTransClause n i j k).eval (orderAssign n τ) = true := by
                simp [gtTransClause, Clause.eval, Lit.eval, hv]
              exact absurd ht hfal
        have h2 : orderAssign n τ (gtVar n j k) = true := by
          cases hv : orderAssign n τ (gtVar n j k) with
          | true => rfl
          | false =>
              have ht : (gtTransClause n i j k).eval (orderAssign n τ) = true := by
                simp [gtTransClause, Clause.eval, Lit.eval, hv]
              exact absurd ht hfal
        have h3 : orderAssign n τ (gtVar n i k) = false := by
          cases hv : orderAssign n τ (gtVar n i k) with
          | false => rfl
          | true =>
              have ht : (gtTransClause n i j k).eval (orderAssign n τ) = true := by
                simp [gtTransClause, Clause.eval, Lit.eval, hv]
              exact absurd ht hfal
        have ht := orderAssign_trans τ i j k hij hjk hik h1 h2
        rw [ht] at h3
        cases h3
      have hc_nn : (0 : ℚ) ≤ ((SheraliAdamsCore.clausePoly (gtTransClause n i j k)).eval
          (orderAssign n τ) : ℚ) := by
        exact_mod_cast SheraliAdamsCore.clausePoly_eval_nonneg _ _ hsat
      exact mul_nonneg hj_nn hc_nn
    · have hne_cl : (gtNoMaxClause n i).isEmpty = false := by
        let j0 : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hj0_ne : j0 ≠ i := by
          dsimp only [j0]
          split_ifs with h0 <;> intro heq <;> have hv := congrArg Fin.val heq <;>
            simp only at hv <;> omega
        have hmem : (⟨gtVar n i j0, true⟩ : Lit (n * n)) ∈ gtNoMaxClause n i := by
          dsimp only [gtNoMaxClause]
          exact List.mem_map.mpr ⟨j0, List.mem_filter.mpr
            ⟨List.mem_finRange j0, decide_eq_true hj0_ne⟩, rfl⟩
        cases h : gtNoMaxClause n i with
        | nil => rw [h] at hmem; cases hmem
        | cons _ _ => rfl
      have hax : SheraliAdamsCore.clauseAxDeg (gtNoMaxClause n i) = 1 := by
        dsimp only [SheraliAdamsCore.clauseAxDeg]
        rw [hne_cl]
        rfl
      have hJ_lt : J.deg + 1 ≤ d := by omega
      let U := dedupLits (i :: juntaVertList n J)
      have hndU : U.Nodup := nodup_dedupLits _
      have hiU : i ∈ U := mem_dedupLits.mpr List.mem_cons_self
      have hU_len : U.length ≤ 2 * d - 1 := by
        have h1 : U.length ≤ (i :: juntaVertList n J).length := length_dedupLits_le _
        have h2 := juntaVertList_length_le J
        rw [List.length_cons] at h1
        omega
      have hpJ_vars : pJ.varsIn (fun e => (decodeGtVar n e).1 ∈ U ∧ (decodeGtVar n e).2 ∈ U) :=
        localListLitPoly_varsIn _ _ fun l hl => by
          obtain ⟨h1, h2⟩ := juntaVertList_covers J l hl
          exact ⟨mem_dedupLits.mpr (List.mem_cons_of_mem _ h1),
            mem_dedupLits.mpr (List.mem_cons_of_mem _ h2)⟩
      rw [SheraliAdamsCore.evalLinear_eq_of_equiv (gtPermMono n) hmul_eq,
        evalLinear_mul_rawClausePoly]
      let others := (List.finRange n).filter fun j => decide (j ≠ i)
      let extra := (List.finRange n).filter fun j => decide (j ∉ U)
      have hothers_nd : others.Nodup := (List.nodup_finRange n).filter _
      have hextra_nd : extra.Nodup := (List.nodup_finRange n).filter _
      have hextra_sub : ∀ j ∈ extra, j ∈ others := fun j hj => by
        have hnj : j ∉ U := of_decide_eq_true (List.mem_filter.mp hj).2
        have hne : j ≠ i := fun heq => hnj (heq ▸ hiU)
        exact List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hne⟩
      have hextra_len : U.length + 1 ≤ extra.length := by
        have hcov : ∀ v ∈ List.finRange n, v ∈ extra ++ U := fun v hv => by
          by_cases hvu : v ∈ U
          · exact List.mem_append_right _ hvu
          · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hv, decide_eq_true hvu⟩)
        have hle := mgt_nodup_length_le_of_subset (List.finRange n) (extra ++ U)
          (List.nodup_finRange n) hcov
        rw [List.length_finRange, List.length_append] at hle
        omega
      have hterm_nn : ∀ j ∈ others,
          0 ≤ SheraliAdamsCore.evalLinear (gtPermMono n)
            (pJ.mul (SheraliAdamsCore.litPoly ⟨gtVar n i j, true⟩)) := fun j hj => by
        let Uj := dedupLits (j :: U)
        have hndj : Uj.Nodup := nodup_dedupLits _
        have hpJ_j : pJ.varsIn (fun e => (decodeGtVar n e).1 ∈ Uj ∧ (decodeGtVar n e).2 ∈ Uj) :=
          fun mc hmc e he =>
            let ⟨h1, h2⟩ := hpJ_vars mc hmc e he
            ⟨mem_dedupLits.mpr (List.mem_cons_of_mem _ h1),
             mem_dedupLits.mpr (List.mem_cons_of_mem _ h2)⟩
        have hl_j : (SheraliAdamsCore.litPoly ⟨gtVar n i j, true⟩).varsIn
            (fun e => (decodeGtVar n e).1 ∈ Uj ∧ (decodeGtVar n e).2 ∈ Uj) :=
          litPoly_varsIn _ _ (by
            simp only [decodeGtVar_gtVar]
            exact ⟨mem_dedupLits.mpr (List.mem_cons_of_mem _ hiU),
              mem_dedupLits.mpr List.mem_cons_self⟩)
        rw [evalLinear_gtPermMono_eq_avg Uj hndj _ (mul_varsIn hpJ_j hl_j)]
        refine avgOverPerms_nonneg Uj fun τ _ => ?_
        rw [SheraliAdamsCore.MLPoly.eval_mul, Int.cast_mul,
          ← SheraliAdamsCore.MLPoly.eval_eq_of_equiv hpJ_eq, SheraliAdamsCore.litPoly_eval]
        have hj_nn : (0 : ℚ) ≤ (J.toMLPoly.eval (orderAssign n τ) : ℚ) := by
          exact_mod_cast J.toMLPoly_eval_nonneg (orderAssign n τ)
        have hl_nn : (0 : ℚ) ≤ ((if (⟨gtVar n i j, true⟩ : Lit (n * n)).eval
            (orderAssign n τ) then (1 : Int) else 0 : Int) : ℚ) := by
          split_ifs <;> simp
        exact mul_nonneg hj_nn hl_nn
      have hJ_avg : SheraliAdamsCore.evalLinear (gtPermMono n) pJ =
          avgOverPerms U (fun τ => (J.toMLPoly.eval (orderAssign n τ) : ℚ)) := by
        rw [evalLinear_gtPermMono_eq_avg U hndU pJ hpJ_vars]
        refine congrArg (fun f => avgOverPerms U f) ?_
        funext τ
        rw [SheraliAdamsCore.MLPoly.eval_eq_of_equiv hpJ_eq]
      have hJ_nn : 0 ≤ SheraliAdamsCore.evalLinear (gtPermMono n) pJ := by
        rw [hJ_avg]
        refine avgOverPerms_nonneg U fun τ _ => ?_
        exact_mod_cast J.toMLPoly_eval_nonneg (orderAssign n τ)
      have hextra_lb : ∀ j ∈ extra,
          SheraliAdamsCore.evalLinear (gtPermMono n) pJ / ((U.length + 1 : Nat) : ℚ) ≤
            SheraliAdamsCore.evalLinear (gtPermMono n)
              (pJ.mul (SheraliAdamsCore.litPoly ⟨gtVar n i j, true⟩)) := fun j hj => by
        have hj_nU : j ∉ U := of_decide_eq_true (List.mem_filter.mp hj).2
        have hndj : (j :: U).Nodup := List.nodup_cons.mpr ⟨hj_nU, hndU⟩
        have hpJ_j : pJ.varsIn
            (fun e => (decodeGtVar n e).1 ∈ j :: U ∧ (decodeGtVar n e).2 ∈ j :: U) :=
          fun mc hmc e he =>
            let ⟨h1, h2⟩ := hpJ_vars mc hmc e he
            ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
        have hl_j : (SheraliAdamsCore.litPoly ⟨gtVar n i j, true⟩).varsIn
            (fun e => (decodeGtVar n e).1 ∈ j :: U ∧ (decodeGtVar n e).2 ∈ j :: U) :=
          litPoly_varsIn _ _ (by
            simp only [decodeGtVar_gtVar]
            exact ⟨List.mem_cons_of_mem _ hiU, List.mem_cons_self⟩)
        rw [evalLinear_gtPermMono_eq_avg (j :: U) hndj _ (mul_varsIn hpJ_j hl_j), hJ_avg]
        dsimp only [avgOverPerms, allPermLists]
        rw [ratSum_flatMap]
        have hsum_le : SheraliAdamsCore.ratSum (allPermLists U)
            (fun τ => (J.toMLPoly.eval (orderAssign n τ) : ℚ)) ≤
            SheraliAdamsCore.ratSum (allPermLists U) (fun τ =>
              SheraliAdamsCore.ratSum (insertAll j τ) (fun σ =>
                ((pJ.mul (SheraliAdamsCore.litPoly ⟨gtVar n i j, true⟩)).eval
                  (orderAssign n σ) : ℚ))) := by
          have hcon : SheraliAdamsCore.ratSum (allPermLists U) (fun τ =>
              SheraliAdamsCore.ratSum (insertAll j τ) (fun σ =>
                ((pJ.mul (SheraliAdamsCore.litPoly ⟨gtVar n i j, true⟩)).eval
                  (orderAssign n σ) : ℚ))) =
              SheraliAdamsCore.ratSum (allPermLists U) (fun τ =>
                SheraliAdamsCore.ratSum (insertAll j τ) (fun σ =>
                  (J.toMLPoly.eval (orderAssign n τ) : ℚ) *
                    (if (⟨gtVar n i j, true⟩ : Lit (n * n)).eval (orderAssign n σ)
                      then (1 : ℚ) else 0))) := by
            refine SheraliAdamsCore.ratSum_congr fun τ hτ => SheraliAdamsCore.ratSum_congr
              fun σ hσ => ?_
            rw [SheraliAdamsCore.MLPoly.eval_mul, Int.cast_mul,
              ← SheraliAdamsCore.MLPoly.eval_eq_of_equiv hpJ_eq, SheraliAdamsCore.litPoly_eval]
            have hpJ_same : J.toMLPoly.eval (orderAssign n σ) =
                J.toMLPoly.eval (orderAssign n τ) := by
              rw [J.toMLPoly_eval, J.toMLPoly_eval]
              have hev_eq : J.evalBool (orderAssign n σ) = J.evalBool (orderAssign n τ) := by
                have hev_dedup : ∀ a : Assignment (n * n),
                    J.evalBool a = (dedupLits J.lits).all (fun l => l.eval a) := fun a => by
                  dsimp only [SheraliAdamsCore.JuntaTerm.evalBool]
                  cases hJ : J.lits.all (fun l => l.eval a) with
                  | true =>
                      exact (List.all_eq_true.mpr fun l hl =>
                        List.all_eq_true.mp hJ l (mem_dedupLits.mp hl)).symm
                  | false =>
                      cases h2 : (dedupLits J.lits).all (fun l => l.eval a) with
                      | false => rfl
                      | true =>
                          exfalso
                          have hall : J.lits.all (fun l => l.eval a) = true :=
                            List.all_eq_true.mpr fun l hl =>
                              List.all_eq_true.mp h2 l (mem_dedupLits.mpr hl)
                          rw [hJ] at hall; cases hall
                rw [hev_dedup, hev_dedup]
                have hlit_eq : ∀ l ∈ dedupLits J.lits,
                    l.eval (orderAssign n σ) = l.eval (orderAssign n τ) := fun l hl => by
                  obtain ⟨h1, h2⟩ := juntaVertList_covers J l hl
                  have h1' : (decodeGtVar n l.var).1 ≠ j := fun heq =>
                    hj_nU (heq ▸ mem_dedupLits.mpr (List.mem_cons_of_mem _ h1))
                  have h2' : (decodeGtVar n l.var).2 ≠ j := fun heq =>
                    hj_nU (heq ▸ mem_dedupLits.mpr (List.mem_cons_of_mem _ h2))
                  dsimp only [Lit.eval]
                  rw [orderAssign_insertAll_eq hσ h1' h2']
                generalize dedupLits J.lits = ls at hlit_eq
                induction ls with
                | nil => rfl
                | cons l rest ih =>
                    rw [List.all_cons, List.all_cons, hlit_eq l List.mem_cons_self,
                      ih fun z hz => hlit_eq z (List.mem_cons_of_mem _ hz)]
              rw [hev_eq]
            rw [hpJ_same]
            split_ifs <;> simp
          rw [hcon]
          have hsum_τ : ∀ τ ∈ allPermLists U,
              (J.toMLPoly.eval (orderAssign n τ) : ℚ) ≤
                SheraliAdamsCore.ratSum (insertAll j τ) (fun σ =>
                  (J.toMLPoly.eval (orderAssign n τ) : ℚ) *
                    (if (⟨gtVar n i j, true⟩ : Lit (n * n)).eval (orderAssign n σ)
                      then (1 : ℚ) else 0)) := fun τ hτ => by
            have hpermτ := mem_allPermLists_perm hτ
            have hiτ : i ∈ τ := hpermτ.mem_iff.mpr hiU
            have hjτ : j ∉ τ := fun hm => hj_nU (hpermτ.mem_iff.mp hm)
            have hnn_σ : ∀ σ ∈ insertAll j τ,
                (0 : ℚ) ≤ (J.toMLPoly.eval (orderAssign n τ) : ℚ) *
                  (if (⟨gtVar n i j, true⟩ : Lit (n * n)).eval (orderAssign n σ)
                    then (1 : ℚ) else 0) := fun σ _ => by
              have hj_nn : (0 : ℚ) ≤ (J.toMLPoly.eval (orderAssign n τ) : ℚ) := by
                exact_mod_cast J.toMLPoly_eval_nonneg (orderAssign n τ)
              split_ifs <;> linarith
            have htail := mem_le_ratSum_of_nonneg (append_singleton_mem_insertAll j τ) hnn_σ
            have hval : (⟨gtVar n i j, true⟩ : Lit (n * n)).eval (orderAssign n (τ ++ [j])) = true := by
              dsimp only [Lit.eval]
              simp [orderAssign_tail_lt hiτ hjτ]
            rw [hval] at htail
            simpa only [↓reduceIte, mul_one] using htail
          have hsum_all : ∀ (L : List (List (Fin n)))
              (f g : List (Fin n) → ℚ), (∀ τ ∈ L, f τ ≤ g τ) →
              SheraliAdamsCore.ratSum L f ≤ SheraliAdamsCore.ratSum L g := by
            intro L f g hfg
            induction L with
            | nil => exact le_refl _
            | cons τ rest ih =>
                rw [SheraliAdamsCore.ratSum_cons, SheraliAdamsCore.ratSum_cons]
                exact add_le_add (hfg τ List.mem_cons_self)
                  (ih fun t ht => hfg t (List.mem_cons_of_mem _ ht))
          exact hsum_all (allPermLists U) _ _ hsum_τ
        have hlen_eq : ((allPermLists (j :: U)).length : ℚ) =
            ((U.length + 1 : Nat) : ℚ) * ((allPermLists U).length : ℚ) := by
          rw [allPermLists_length, List.length_cons, Nat.factorial_succ, allPermLists_length]
          push_cast; ring
        dsimp only [allPermLists] at hlen_eq
        rw [hlen_eq, ← div_div]
        have hpos_U : (0 : ℚ) < ((allPermLists U).length : ℚ) := by
          exact_mod_cast allPermLists_length_pos U
        have hpos_U1 : (0 : ℚ) < ((U.length + 1 : Nat) : ℚ) := by positivity
        have hdiv1 := div_le_div_of_nonneg_right hsum_le (le_of_lt hpos_U)
        have hdiv2 := div_le_div_of_nonneg_right hdiv1 (le_of_lt hpos_U1)
        exact le_trans hdiv2 (by rw [div_right_comm])
      have hsum_cl : SheraliAdamsCore.evalLinear (gtPermMono n) pJ ≤
          SheraliAdamsCore.ratSum (gtNoMaxClause n i) (fun l =>
            SheraliAdamsCore.evalLinear (gtPermMono n) (pJ.mul (SheraliAdamsCore.litPoly l))) := by
        have hcmap : gtNoMaxClause n i = others.map (fun j => ⟨gtVar n i j, true⟩) := rfl
        rw [hcmap, SheraliAdamsCore.ratSum_map]
        have hsub_le := ratSum_le_of_nodup_subset hextra_nd hextra_sub hterm_nn
        have hextra_sum_lb :
            ((extra.length : Nat) : ℚ) *
              (SheraliAdamsCore.evalLinear (gtPermMono n) pJ / ((U.length + 1 : Nat) : ℚ)) ≤
              SheraliAdamsCore.ratSum extra (fun j =>
                SheraliAdamsCore.evalLinear (gtPermMono n)
                  (pJ.mul (SheraliAdamsCore.litPoly ⟨gtVar n i j, true⟩))) := by
          have hge : ∀ (xs : List (Fin n)) (c : ℚ) (f : Fin n → ℚ),
              (∀ j ∈ xs, c ≤ f j) → (xs.length : ℚ) * c ≤ SheraliAdamsCore.ratSum xs f := by
            intro xs c f hf
            induction xs with
            | nil => simp [SheraliAdamsCore.ratSum_nil]
            | cons _ ts ih =>
                rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, SheraliAdamsCore.ratSum_cons,
                  add_comm ((ts.length : ℚ) * c) c]
                exact add_le_add (hf _ List.mem_cons_self)
                  (ih fun z hz => hf z (List.mem_cons_of_mem _ hz))
          exact hge extra _ _ hextra_lb
        have hlen_q : ((U.length + 1 : Nat) : ℚ) ≤ (extra.length : ℚ) := by
          exact_mod_cast hextra_len
        have hpos_U1 : (0 : ℚ) < ((U.length + 1 : Nat) : ℚ) := by positivity
        have hnonneg_term : 0 ≤ SheraliAdamsCore.evalLinear (gtPermMono n) pJ /
            ((U.length + 1 : Nat) : ℚ) := div_nonneg hJ_nn (le_of_lt hpos_U1)
        have hmul_le : SheraliAdamsCore.evalLinear (gtPermMono n) pJ ≤
            ((extra.length : Nat) : ℚ) *
              (SheraliAdamsCore.evalLinear (gtPermMono n) pJ / ((U.length + 1 : Nat) : ℚ)) := by
          calc SheraliAdamsCore.evalLinear (gtPermMono n) pJ
              = ((U.length + 1 : Nat) : ℚ) *
                  (SheraliAdamsCore.evalLinear (gtPermMono n) pJ / ((U.length + 1 : Nat) : ℚ)) := by
                field_simp
            _ ≤ ((extra.length : Nat) : ℚ) *
                  (SheraliAdamsCore.evalLinear (gtPermMono n) pJ / ((U.length + 1 : Nat) : ℚ)) :=
                mul_le_mul_of_nonneg_right hlen_q hnonneg_term
        exact le_trans hmul_le (le_trans hextra_sum_lb hsub_le)
      exact sub_nonneg.mpr hsum_cl

/-- **Galesi–Lauria Unconditional `Ω(n)` (`Ω(√N)`) Sherali–Adams Rank Lower Bound on `GT_n`:**
For every `n ≥ 2`, every Sherali–Adams refutation `π : SheraliAdamsCore.SAProof (gtCNF n)` requires
rank/degree `(n + 1) / 4 < π.degree`. -/
theorem gtCNF_sa_rank_lb {n : Nat} (hn : 2 ≤ n) (π : SheraliAdamsCore.SAProof (gtCNF n)) :
    (n + 1) / 4 < π.degree := by
  by_contra hle
  have hdeg : π.degree ≤ (n + 1) / 4 := by omega
  have hd : 4 * ((n + 1) / 4) ≤ n + 1 := Nat.mul_div_le (n + 1) 4
  exact SheraliAdamsCore.sa_pseudoExpectation_blocks_sa_refutation
    (gtPermPseudoExpectation n ((n + 1) / 4) hn hd) π hdeg

end PNP.GalesiLauriaPCDegreeOptimalityLB