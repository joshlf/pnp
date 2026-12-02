/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BIKPPNullstellensatzDesignCore
import Mathlib.Algebra.CharP.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# BIKPRS (1996) Modular Counting `Count_q(N)`, Nullstellensatz `d`-Designs, and Duality

This module establishes the algebraic foundations for the modular counting principles `Count_q(N)`
and exact degree-`d` Nullstellensatz (`NS_F`) duality following Buss, Impagliazzo, Krajíček,
Pudlák, Razborov, & Sgall (*Proof Complexity in Algebraic Systems and Bounded Depth Frege Systems
with Modular Counting*, *Computational Complexity* 6(3):256–298, 1996, `doi:10.1007/BF01294258`)
and Beame, Impagliazzo, Krajíček, Pitassi, & Pudlák (*STOC* 1994 / *Proc. LMS* 73(1):1–26, 1996):

1. **Modular Counting Polynomial System `Count_q(N)` & Perfect Matching Generalization (`Section 1`):**
   - Exposes `countQPolySystem F q N` over any commutative ring `F`, proves unconditional field
     unsatisfiability whenever `¬ (q ∣ N)` (`countQPolySystem_unsat`), and records the exact
     `Count_2(2k+1)` ↔ odd-clique Perfect Matching (`PM_{2k+1}`) equivalence
     (`countQ_two_equiv_pm`).
   - Proves exact degrees of vertex cover (`= 1`) and overlap (`= 2`) equations over fields
     (`countQ_vertex_degree_eq`, `countQ_overlap_degree_eq`), and builds the canonical multilinear
     reduction `multilinReduce` modulo Boolean axioms `{X_e² - X_e}` with non-increasing degree
     (`polyDeg_multilinReduce_le`, `sub_multilinReduce_in_boolSpan`).
2. **Exact Degree-`d` `NS_F` Refutations, `ModQDesign N q d F`, & Bidirectional Duality (`Section 2`):**
   - Defines `ModQSpecDesign F S d` and `ModQDesign N q d F` as linear functionals
     `L : MvPolynomial (Fin S.numE) F →ₗ[F] F` annihilating the degree-`≤ d` `Count_q` ideal while
     satisfying `L(1) ≠ 0`, with normalization to `L(1) = 1`, equivalence with `BIKPPDesign`,
     degree monotonicity, and multilinear invariance.
   - Proves **exact bidirectional BIKPRS/BIKPP design duality** (`bikprs_ns_design_duality` and
     `bikprs_complete_design_duality`): over EVERY field `F`, `Count_q` has a degree-`≤ d`
     Nullstellensatz refutation if and only if no `ModQDesign N q d F` exists.
   - Constructs the trivial degree-`0` design `modQDesign_zero` (`constantCoeff`), proving every
     `NS_F` refutation of `Count_q(N)` (`1 ≤ q ≤ N`) has degree `≥ 1`.
3. **Exact Characteristic-`p` `Count_p` Degree-`1` Upper Bound (`Section 3`):**
   - Proves `ns_countP_deg1_over_charP` and `ns_countP_exact_deg_one_over_charP`: whenever
     `CharP F p`, `2 ≤ p ≤ N`, and `¬ (p ∣ N)`, `Count_p(N)` admits an explicit degree-`1`
     Nullstellensatz refutation (zero Boolean multipliers, linear size) by summing the cover
     equations modulo `p`, matching the degree-`≥ 1` lower bound, and extends to any modulus `m`
     with `p ∣ m` (`ns_countM_deg1_over_char_div_m`).

## Prior Art & Attribution

Constructively builds on `cslib-community/cslib-frontier`, `open-goat/pequalnp-proofs`, and the
published modules `PNP.AlgebraicProofCore`, `PNP.ModularCountingPrinciplesCore`, and
`PNP.BIKPPNullstellensatzDesignCore`.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BIKPRSModularCountingNSBasisCore

open Classical in
attribute [local instance] Classical.propDecidable

open scoped BigOperators
open PNP.AlgebraicProofCore
open PNP.ModularCountingPrinciplesCore
open PNP.BIKPPNullstellensatzDesignCore

/-! ## Section 1: `Count_q(N)` Polynomial System, Exact Degrees, & Multilinear Basis Reduction -/

/-- Canonical BIKPRS polynomial encoding of the modular counting principle `Count_q(N)` over a
commutative ring `F`: vertex cover equations `∑_{e ∋ v} X_e - 1 = 0` and pairwise overlap
equations `X_{e₁} · X_{e₂} = 0` on the `C(N, q)` hyperedges of `K_N^{(q)}`. -/
noncomputable abbrev countQPolySystem (F : Type) [CommRing F] (q N : Nat) :
    List (MvPolynomial (Fin (combLists q N).length) F) :=
  countCompletePolySystem F q N

/-- Unconditional unsatisfiability of `countQPolySystem F q N` over every field `F` whenever
`¬ (q ∣ N)`. -/
theorem countQPolySystem_unsat (F : Type) [Field F] {q N : Nat} (hndiv : ¬ (q ∣ N))
    (x : Fin (combLists q N).length → F)
    (hax : ∀ f ∈ countQPolySystem F q N, MvPolynomial.eval x f = 0)
    (hbool : ∀ e : Fin (combLists q N).length, x e ^ 2 - x e = 0) : False :=
  countPolySystem_unsat (completeCountSpec q N) hndiv x hax hbool

/-- Canonical block `j` (`0 ≤ j < k`) of size `q` inside `Fin N` (`N = q * k`):
`{v : Fin N | v.val / q = j}`. -/
private def canonicalDivBlock (q N j : Nat) : Finset (Fin N) :=
  Finset.univ.filter fun v : Fin N => v.val / q = j

private theorem canonicalDivBlock_card {q k N : Nat} (hq : 1 ≤ q) (hN : N = q * k)
    (j : Fin k) : (canonicalDivBlock q N j.val).card = q := by
  have hq0 : 0 < q := by omega
  have hbij : (canonicalDivBlock q N j.val).card = (Finset.univ : Finset (Fin q)).card := by
    refine Finset.card_bij (fun v _ => ⟨v.val % q, Nat.mod_lt v.val hq0⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro v₁ hv₁ v₂ hv₂ heq
      have hdiv1 : v₁.val / q = j.val := (Finset.mem_filter.mp hv₁).2
      have hdiv2 : v₂.val / q = j.val := (Finset.mem_filter.mp hv₂).2
      have hmod : v₁.val % q = v₂.val % q := congrArg Fin.val heq
      apply Fin.ext
      have h1 := Nat.div_add_mod v₁.val q
      have h2 := Nat.div_add_mod v₂.val q
      rw [hdiv1] at h1
      rw [hdiv2] at h2
      omega
    · intro r _
      have hlt : q * j.val + r.val < N := by
        rw [hN]
        have hj : j.val + 1 ≤ k := j.isLt
        have hm : q * (j.val + 1) ≤ q * k := Nat.mul_le_mul_left q hj
        have hr : r.val < q := r.isLt
        nlinarith
      refine ⟨⟨q * j.val + r.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext ?_⟩
      · dsimp only
        rw [Nat.mul_add_div hq0, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
      · dsimp only
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Whenever `1 ≤ q` and `q ∣ N`, `countCompleteCNF q N` is satisfiable (by partitioning `Fin N`
into consecutive blocks of size `q`). -/
theorem countQ_sat_of_dvd {q N : Nat} (hq : 1 ≤ q) (hdvd : q ∣ N) :
    ∃ α : Fin (combLists q N).length → Bool, (countCompleteCNF q N).eval α = true := by
  obtain ⟨k, hN⟩ := hdvd
  let blockEdge : Fin k → Fin (combLists q N).length := fun j =>
    (existsUnique_combEdgeSet q N (canonicalDivBlock q N j.val)
      (canonicalDivBlock_card hq hN j)).choose
  have hblockEdge : ∀ j : Fin k, combEdgeSet q N (blockEdge j) = canonicalDivBlock q N j.val :=
    fun j => (existsUnique_combEdgeSet q N (canonicalDivBlock q N j.val)
      (canonicalDivBlock_card hq hN j)).choose_spec.1
  let α : Fin (combLists q N).length → Bool := fun e => decide (∃ j : Fin k, e = blockEdge j)
  refine ⟨α, (countCNF_eval_iff (completeCountSpec q N) α).mpr fun v0 => ?_⟩
  let v : Fin N := v0
  change (completeInc q N v).countP α = 1
  have hq0 : 0 < q := by omega
  have hj_lt : v.val / q < k := (Nat.div_lt_iff_lt_mul hq0).mpr (by rw [Nat.mul_comm, ← hN]; exact v.isLt)
  let j₀ : Fin k := ⟨v.val / q, hj_lt⟩
  have hmem_j0 : blockEdge j₀ ∈ completeInc q N v := by
    rw [mem_completeInc_iff, hblockEdge j₀]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
  have hcnt : (completeInc q N v).countP α =
      ((completeInc q N v).toFinset.filter fun e => α e = true).card := by
    have hnd : (completeInc q N v).Nodup := (List.nodup_finRange _).filter _
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1; ext e; simp [List.mem_filter]
  rw [hcnt]
  have hsing : ((completeInc q N v).toFinset.filter fun e => α e = true) = {blockEdge j₀} := by
    ext e
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨he_inc, hαe⟩
      have hv_e : v ∈ combEdgeSet q N e := (mem_completeInc_iff q N v e).mp he_inc
      obtain ⟨j, rfl⟩ := of_decide_eq_true hαe
      rw [hblockEdge j] at hv_e
      have hj_eq : j = j₀ := Fin.ext (Finset.mem_filter.mp hv_e).2.symm
      rw [hj_eq]
    · rintro rfl
      exact ⟨hmem_j0, decide_eq_true ⟨j₀, rfl⟩⟩
  rw [hsing, Finset.card_singleton]

/-- Exact divisibility dichotomy for `Count_q(N)` (`1 ≤ q`): `countCompleteCNF q N` is
unsatisfiable if and only if `¬ (q ∣ N)`, and `countQPolySystem F q N` has a `{0, 1}` root over
any field `F` if and only if `q ∣ N`. -/
theorem countQ_unsat_iff_not_dvd (F : Type) [Field F] {q N : Nat} (hq : 1 ≤ q) :
    ((countCompleteCNF q N).Unsatisfiable ↔ ¬ (q ∣ N)) ∧
    ((∃ x : Fin (combLists q N).length → F,
        (∀ f ∈ countQPolySystem F q N, MvPolynomial.eval x f = 0) ∧
        (∀ e : Fin (combLists q N).length, x e ^ 2 - x e = 0)) ↔ q ∣ N) := by
  constructor
  · constructor
    · intro hunsat hdvd
      obtain ⟨α, hα⟩ := countQ_sat_of_dvd hq hdvd
      have hf := hunsat α
      rw [hα] at hf; cases hf
    · exact fun hndiv => countCompleteCNF_unsat hndiv
  · constructor
    · rintro ⟨x, hax, hbool⟩
      by_contra hndiv
      exact countQPolySystem_unsat F hndiv x hax hbool
    · intro hdvd
      obtain ⟨α, hα⟩ := countQ_sat_of_dvd hq hdvd
      exact ⟨boolAssign F α,
        (countPolySystem_eval_boolAssign_iff (completeCountSpec q N) α).mpr hα,
        fun e => by dsimp only [boolAssign]; cases α e <;> simp⟩

/-- **Perfect Matching (`PM_{2k+1}`) Generalization Witness (`countQ_two_equiv_pm`):**
`Count_2(2k+1)` has exact edge count `C(2k+1, 2)`, each variable uniquely indexes an unordered
pair `{u, v}` (`u < v`) of vertices in `Fin (2k+1)`, every vertex equation over `ZMod 2` equals
`(∑_{e ∋ v} X_e) + 1`, and over any field `F` the system is unsatisfiable. -/
theorem countQ_two_equiv_pm (k : Nat) :
    (combLists 2 (2 * k + 1)).length = Nat.choose (2 * k + 1) 2 ∧
    (∀ e : Fin (combLists 2 (2 * k + 1)).length,
      ∃! p : { q : Fin (2 * k + 1) × Fin (2 * k + 1) // q.1.val < q.2.val },
        combEdgeSet 2 (2 * k + 1) e = {p.val.1, p.val.2}) ∧
    (∀ v : Fin (2 * k + 1),
      vertexCountPoly (ZMod 2) (completeCountSpec 2 (2 * k + 1)) v =
        (∑ e ∈ (completeInc 2 (2 * k + 1) v).toFinset, MvPolynomial.X e) + 1) ∧
    (∀ (F : Type) [Field F] (x : Fin (combLists 2 (2 * k + 1)).length → F),
      (∀ f ∈ countQPolySystem F 2 (2 * k + 1), MvPolynomial.eval x f = 0) →
      (∀ e : Fin (combLists 2 (2 * k + 1)).length, x e ^ 2 - x e = 0) → False) := by
  have h := count2_complete_odd_clique_equiv k
  refine ⟨h.1, h.2.1, h.2.2.1, fun F _ x hax hbool => ?_⟩
  exact countQPolySystem_unsat F (by omega : ¬ (2 ∣ 2 * k + 1)) x hax hbool

/-- In `completeCountSpec q N` with `1 ≤ q ≤ N`, every vertex `v` is incident to at least one
`q`-hyperedge. -/
theorem completeInc_nonempty {q N : Nat} (hq : 1 ≤ q) (hqN : q ≤ N) (v : Fin N) :
    (completeInc q N v).toFinset.Nonempty := by
  have hrem_card : ((Finset.univ : Finset (Fin N)).erase v).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hsub_le : q - 1 ≤ ((Finset.univ : Finset (Fin N)).erase v).card := by omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hsub_le
  have hv_nT : v ∉ T := fun hvT => (Finset.mem_erase.mp (hT_sub hvT)).1 rfl
  have hcard_ins : (insert v T).card = q := by
    rw [Finset.card_insert_of_notMem hv_nT, hT_card]; omega
  obtain ⟨e₀, he₀_eq, _⟩ := existsUnique_combEdgeSet q N (insert v T) hcard_ins
  have hv_e₀ : v ∈ combEdgeSet q N e₀ := he₀_eq ▸ Finset.mem_insert_self v T
  exact ⟨e₀, List.mem_toFinset.mpr ((mem_completeInc_iff q N v e₀).mpr hv_e₀)⟩

/-- Over any nontrivial commutative ring `F`, every vertex cover polynomial
`vertexCountPoly F (completeCountSpec q N) v` (`1 ≤ q ≤ N`) has exact total degree `1`. -/
theorem countQ_vertex_degree_eq (F : Type) [CommRing F] [Nontrivial F] {q N : Nat}
    (hq : 1 ≤ q) (hqN : q ≤ N) (v : Fin N) :
    polyDeg (vertexCountPoly F (completeCountSpec q N) v) = 1 := by
  obtain ⟨e₀, he₀⟩ := completeInc_nonempty hq hqN v
  have hle1 : polyDeg (vertexCountPoly F (completeCountSpec q N) v) ≤ 1 :=
    polyDeg_vertexCountPoly_le (completeCountSpec q N) v
  have hge1 : 1 ≤ polyDeg (vertexCountPoly F (completeCountSpec q N) v) := by
    let g : MvPolynomial (Fin (combLists q N).length) F :=
      (∑ e ∈ (completeInc q N v).toFinset, MvPolynomial.X e) - 1
    have hcoeff : g.coeff (Finsupp.single e₀ 1) = 1 := by
      dsimp only [g]
      have hsub_c : ((∑ e ∈ (completeInc q N v).toFinset,
            (MvPolynomial.X e : MvPolynomial (Fin (combLists q N).length) F)) - 1).coeff
          (Finsupp.single e₀ 1) =
          (∑ e ∈ (completeInc q N v).toFinset,
            (MvPolynomial.X e : MvPolynomial (Fin (combLists q N).length) F)).coeff
            (Finsupp.single e₀ 1) -
          (1 : MvPolynomial (Fin (combLists q N).length) F).coeff (Finsupp.single e₀ 1) :=
        map_sub (MvPolynomial.lcoeff F (Finsupp.single e₀ 1)) _ _
      rw [hsub_c, MvPolynomial.coeff_sum]
      have h1 : (∑ e ∈ (completeInc q N v).toFinset,
          (MvPolynomial.X e : MvPolynomial (Fin (combLists q N).length) F).coeff
            (Finsupp.single e₀ 1)) = 1 := by
        rw [Finset.sum_eq_single e₀]
        · simp [MvPolynomial.coeff_X]
        · intro e _ hne
          rw [MvPolynomial.coeff_X]
          have hne_s : Finsupp.single e 1 ≠ Finsupp.single e₀ 1 := fun h =>
            hne ((Finsupp.single_left_inj (by decide : (1 : Nat) ≠ 0)).mp h)
          simp [hne_s]
        · intro hnot; exact absurd he₀ hnot
      have h0 : (1 : MvPolynomial (Fin (combLists q N).length) F).coeff
          (Finsupp.single e₀ 1) = 0 := by
        rw [MvPolynomial.coeff_one]
        have hne0 : (Finsupp.single e₀ 1 : Fin (combLists q N).length →₀ Nat) ≠ 0 := by
          intro h; have := congrArg (fun fn => fn e₀) h; simp at this
        simp [Ne.symm hne0]
      rw [h1, h0, sub_zero]
    have hmem_s : Finsupp.single e₀ 1 ∈ g.support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
    have hsup : (Finsupp.single e₀ 1).sum (fun _ e => e) ≤ g.totalDegree :=
      Finset.le_sup (f := fun s : Fin (combLists q N).length →₀ Nat => s.sum fun _ e => e) hmem_s
    have hsum1 : (Finsupp.single e₀ 1).sum (fun _ e => e) = 1 := by simp
    rw [hsum1] at hsup
    exact hsup
  omega

/-- Over any nontrivial commutative ring `F`, every product of two variables `X e₁ * X e₂` has
exact total degree `2`. -/
theorem countQ_overlap_degree_eq (F : Type) [CommRing F] [Nontrivial F] {n : Nat}
    (e₁ e₂ : Fin n) :
    polyDeg (MvPolynomial.X e₁ * MvPolynomial.X e₂ : MvPolynomial (Fin n) F) = 2 := by
  have hmul : (MvPolynomial.X e₁ * MvPolynomial.X e₂ : MvPolynomial (Fin n) F) =
      MvPolynomial.monomial (Finsupp.single e₁ 1 + Finsupp.single e₂ 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hmul, polyDeg, MvPolynomial.totalDegree_monomial _ one_ne_zero,
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  simp

/-- Every axiom polynomial `f ∈ countQPolySystem F q N` (`1 ≤ q ≤ N`, `[Nontrivial F]`) has
positive degree (`1 ≤ polyDeg f`). -/
theorem countQPolySystem_pos_deg (F : Type) [CommRing F] [Nontrivial F] {q N : Nat}
    (hq : 1 ≤ q) (hqN : q ≤ N) {f : MvPolynomial (Fin (combLists q N).length) F}
    (hf : f ∈ countQPolySystem F q N) : 1 ≤ polyDeg f := by
  dsimp only [countQPolySystem, countCompletePolySystem, countPolySystem] at hf
  rcases List.mem_append.mp hf with hv | hov
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hv
    exact le_of_eq (countQ_vertex_degree_eq F hq hqN v).symm
  · obtain ⟨v, _, hfv⟩ := List.mem_flatMap.mp hov
    dsimp only [overlapPairPolys, completeCountSpec] at hfv
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hfv
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hi
    by_cases hij : i.val < j.val
    · simp only [hij, ↓reduceIte, Option.some.injEq] at hj
      subst hj
      rw [countQ_overlap_degree_eq F]
      decide
    · simp [hij] at hj

/-- Squarefree exponent vector obtained by clamping every positive exponent of `μ` to `1`. -/
noncomputable def sqfreeExponent {n : Nat} (μ : Fin n →₀ Nat) : Fin n →₀ Nat :=
  μ.support.sum fun i => Finsupp.single i 1

/-- Support of `sqfreeExponent μ` equals `μ.support`. -/
@[simp] theorem sqfreeExponent_support {n : Nat} (μ : Fin n →₀ Nat) :
    (sqfreeExponent μ).support = μ.support := by
  ext i
  dsimp only [sqfreeExponent]
  simp only [Finsupp.mem_support_iff, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq']
  by_cases hi : i ∈ μ.support
  · simp [hi]
  · simp [hi]

/-- Pointwise evaluation of `sqfreeExponent μ`: `1` on `μ.support`, `0` elsewhere. -/
theorem sqfreeExponent_apply {n : Nat} (μ : Fin n →₀ Nat) (i : Fin n) :
    sqfreeExponent μ i = if i ∈ μ.support then 1 else 0 := by
  dsimp only [sqfreeExponent]
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']

/-- Total degree of `sqfreeExponent μ` equals `μ.support.card`, which is at most `μ.sum (·)`. -/
theorem sqfreeExponent_sum_le {n : Nat} (μ : Fin n →₀ Nat) :
    (sqfreeExponent μ).sum (fun _ e => e) ≤ μ.sum (fun _ e => e) := by
  have h1 : (sqfreeExponent μ).sum (fun _ e => e) = μ.support.card := by
    rw [Finsupp.sum, sqfreeExponent_support]
    calc (∑ i ∈ μ.support, sqfreeExponent μ i)
        = ∑ i ∈ μ.support, (1 : Nat) := Finset.sum_congr rfl fun i hi => by
            rw [sqfreeExponent_apply]; simp [hi]
      _ = μ.support.card := by simp
  rw [h1]
  calc μ.support.card = ∑ _i ∈ μ.support, (1 : Nat) := by simp
    _ ≤ ∑ i ∈ μ.support, μ i := Finset.sum_le_sum fun i hi =>
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    _ = μ.sum (fun _ e => e) := rfl

/-- `sqfreeExponent` is idempotent. -/
@[simp] theorem sqfreeExponent_idem {n : Nat} (μ : Fin n →₀ Nat) :
    sqfreeExponent (sqfreeExponent μ) = sqfreeExponent μ := by
  ext i
  rw [sqfreeExponent_apply, sqfreeExponent_support, sqfreeExponent_apply]

/-- Canonical multilinear reduction `multilinReduce R n`: linearly replaces each monomial `μ` by
its squarefree reduction `sqfreeExponent μ`. -/
noncomputable def multilinReduce (R : Type) [CommRing R] (n : Nat) :
    MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R where
  toFun := fun P => ∑ μ ∈ P.support, MvPolynomial.monomial (sqfreeExponent μ) (P.coeff μ)
  map_add' := fun P Q => by
    let U := P.support ∪ Q.support
    have hsum : ∀ (S : MvPolynomial (Fin n) R), S.support ⊆ U →
        (∑ μ ∈ S.support, MvPolynomial.monomial (sqfreeExponent μ) (S.coeff μ)) =
          ∑ μ ∈ U, MvPolynomial.monomial (sqfreeExponent μ) (S.coeff μ) := fun S hS => by
      refine Finset.sum_subset hS fun μ _ hnot => ?_
      rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero]
    rw [hsum (P + Q) MvPolynomial.support_add, hsum P Finset.subset_union_left,
      hsum Q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hc : (P + Q).coeff μ = P.coeff μ + Q.coeff μ := map_add (MvPolynomial.lcoeff R μ) P Q
    rw [hc, map_add]
  map_smul' := fun c P => by
    dsimp only [RingHom.id_apply]
    have hsum : (∑ μ ∈ (c • P).support, MvPolynomial.monomial (sqfreeExponent μ) ((c • P).coeff μ)) =
        ∑ μ ∈ P.support, MvPolynomial.monomial (sqfreeExponent μ) ((c • P).coeff μ) := by
      refine Finset.sum_subset MvPolynomial.support_smul fun μ _ hnot => ?_
      rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero]
    rw [hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.coeff_smul, ← MvPolynomial.smul_monomial]

/-- Evaluation of `multilinReduce` on a single monomial. -/
theorem multilinReduce_monomial {R : Type} [CommRing R] {n : Nat}
    (μ : Fin n →₀ Nat) (c : R) :
    multilinReduce R n (MvPolynomial.monomial μ c) =
      MvPolynomial.monomial (sqfreeExponent μ) c := by
  dsimp only [multilinReduce, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hc : c = 0
  · subst hc; simp
  · rw [MvPolynomial.support_monomial]
    simp only [hc, ↓reduceIte, Finset.sum_singleton, MvPolynomial.coeff_monomial]

private theorem polyDeg_sum_le_loc {R ι : Type} [CommRing R] {n : Nat}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) :
    polyDeg (∑ i ∈ s, f i) ≤ s.sup (fun i => polyDeg (f i)) := by
  induction s using Finset.induction with
  | empty => simp [polyDeg]
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (le_max_left _ _) (le_trans ih (le_max_right _ _)))

/-- Multilinear reduction never increases polynomial total degree. -/
theorem polyDeg_multilinReduce_le {R : Type} [CommRing R] {n : Nat}
    (P : MvPolynomial (Fin n) R) : polyDeg (multilinReduce R n P) ≤ polyDeg P := by
  dsimp only [multilinReduce, LinearMap.coe_mk, AddHom.coe_mk]
  refine le_trans (polyDeg_sum_le_loc _ _) (Finset.sup_le fun μ hμ => ?_)
  have h1 : polyDeg (MvPolynomial.monomial (sqfreeExponent μ) (P.coeff μ)) ≤
      (sqfreeExponent μ).sum (fun _ e => e) :=
    MvPolynomial.totalDegree_monomial_le (sqfreeExponent μ) (c := P.coeff μ)
  have h2 : (sqfreeExponent μ).sum (fun _ e => e) ≤ μ.sum (fun _ e => e) :=
    sqfreeExponent_sum_le μ
  have h3 : μ.sum (fun _ e => e) ≤ polyDeg P :=
    Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hμ
  omega

/-- `multilinReduce` is idempotent on all polynomials. -/
theorem multilinReduce_idempotent {R : Type} [CommRing R] {n : Nat}
    (P : MvPolynomial (Fin n) R) :
    multilinReduce R n (multilinReduce R n P) = multilinReduce R n P := by
  conv_lhs =>
    arg 2
    rw [MvPolynomial.as_sum P]
  rw [map_sum, map_sum]
  conv_rhs =>
    rw [MvPolynomial.as_sum P]
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [multilinReduce_monomial, multilinReduce_monomial, sqfreeExponent_idem]

/-- Degree-`≤ d` submodule spanned by Boolean axiom multiples `P * (X_i² - X_i)` (`deg P + 2 ≤ d`). -/
noncomputable def boolIdealDegSubmodule (R : Type) [CommRing R] (n d : Nat) :
    Submodule R (MvPolynomial (Fin n) R) :=
  Submodule.span R { g | ∃ (P : MvPolynomial (Fin n) R) (i : Fin n),
    polyDeg P + 2 ≤ d ∧ g = P * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) }

private theorem monomial_sub_sqfree_mem_boolIdeal {R : Type} [CommRing R] {n : Nat} :
    ∀ (k : Nat) (μ : Fin n →₀ Nat), μ.sum (fun _ e => e) ≤ k →
      MvPolynomial.monomial μ (1 : R) - MvPolynomial.monomial (sqfreeExponent μ) 1 ∈
        boolIdealDegSubmodule R n k
  | 0, μ, hle => by
      have hμ0 : μ = 0 := by
        ext i
        by_contra hne
        have hi : i ∈ μ.support := Finsupp.mem_support_iff.mpr hne
        have hpos : 1 ≤ μ i := Nat.pos_of_ne_zero hne
        have hsum : μ i ≤ μ.sum (fun _ e => e) :=
          Finset.single_le_sum (f := fun j => μ j) (fun _ _ => Nat.zero_le _) hi
        omega
      subst hμ0
      have hsq0 : sqfreeExponent (0 : Fin n →₀ Nat) = 0 := by ext i; simp [sqfreeExponent_apply]
      rw [hsq0, sub_self]
      exact Submodule.zero_mem _
  | k + 1, μ, hle => by
      by_cases hgt : ∃ i : Fin n, 2 ≤ μ i
      · obtain ⟨i, hi2⟩ := hgt
        let ν : Fin n →₀ Nat := μ - Finsupp.single i 1
        have hμ_eq : μ = ν + Finsupp.single i 1 := by
          ext j
          dsimp only [ν]
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hj : i = j
          · subst hj; simp; omega
          · simp [hj]
        have hν_ge1 : 1 ≤ ν i := by
          dsimp only [ν]; simp; omega
        let ρ : Fin n →₀ Nat := ν - Finsupp.single i 1
        have hν_eq : ν = ρ + Finsupp.single i 1 := by
          ext j
          dsimp only [ρ]
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hj : i = j
          · subst hj; simp; omega
          · simp [hj]
        have hsupp_eq : ν.support = μ.support := by
          ext j
          rw [hμ_eq, Finsupp.mem_support_iff, Finsupp.mem_support_iff, Finsupp.add_apply,
            Finsupp.single_apply]
          by_cases hj : i = j
          · subst hj; simp; omega
          · simp [hj]
        have hsq_eq : sqfreeExponent μ = sqfreeExponent ν := by
          ext j; rw [sqfreeExponent_apply, sqfreeExponent_apply, hsupp_eq]
        have hsum_add : ∀ (a : Fin n →₀ Nat),
            (a + Finsupp.single i 1).sum (fun _ e => e) = a.sum (fun _ e => e) + 1 := fun a => by
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
        have hν_sum : ν.sum (fun _ e => e) ≤ k := by
          have := hsum_add ν; rw [← hμ_eq] at this; omega
        have hρ_sum : ρ.sum (fun _ e => e) + 2 ≤ k + 1 := by
          have h1 := hsum_add ρ; rw [← hν_eq] at h1; omega
        have hstep : MvPolynomial.monomial μ (1 : R) - MvPolynomial.monomial ν 1 =
            MvPolynomial.monomial ρ 1 * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
          rw [mul_sub, sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
            MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial,
            mul_one, ← add_assoc, ← hν_eq, ← hμ_eq]
        have hstep_mem : MvPolynomial.monomial μ (1 : R) - MvPolynomial.monomial ν 1 ∈
            boolIdealDegSubmodule R n (k + 1) := by
          rw [hstep]
          refine Submodule.subset_span ⟨MvPolynomial.monomial ρ 1, i, ?_, rfl⟩
          have hd : polyDeg (MvPolynomial.monomial ρ (1 : R)) ≤ ρ.sum (fun _ e => e) :=
            MvPolynomial.totalDegree_monomial_le ρ (c := (1 : R))
          omega
        have hih_k := monomial_sub_sqfree_mem_boolIdeal (R := R) k ν hν_sum
        have hmono : boolIdealDegSubmodule R n k ≤ boolIdealDegSubmodule R n (k + 1) :=
          Submodule.span_mono fun g ⟨P, j, hd, hg⟩ => ⟨P, j, by omega, hg⟩
        have hih := hmono hih_k
        have hdecomp : MvPolynomial.monomial μ (1 : R) - MvPolynomial.monomial (sqfreeExponent μ) 1 =
            (MvPolynomial.monomial μ 1 - MvPolynomial.monomial ν 1) +
            (MvPolynomial.monomial ν 1 - MvPolynomial.monomial (sqfreeExponent ν) 1) := by
          rw [hsq_eq]; ring
        rw [hdecomp]
        exact Submodule.add_mem _ hstep_mem hih
      · push Not at hgt
        have hsq : sqfreeExponent μ = μ := by
          ext i
          simp only [sqfreeExponent_apply, Finsupp.mem_support_iff]
          have hi := hgt i
          by_cases h0 : μ i = 0
          · simp [h0]
          · split_ifs <;> omega
        rw [hsq, sub_self]
        exact Submodule.zero_mem _

/-- Every polynomial `P` differs from its canonical multilinear form `multilinReduce R n P` by an
element of `boolIdealDegSubmodule R n (polyDeg P)`. -/
theorem sub_multilinReduce_in_boolSpan {R : Type} [CommRing R] {n : Nat}
    (P : MvPolynomial (Fin n) R) :
    P - multilinReduce R n P ∈ boolIdealDegSubmodule R n (polyDeg P) := by
  have heq : P - multilinReduce R n P =
      ∑ μ ∈ P.support, P.coeff μ •
        (MvPolynomial.monomial μ (1 : R) - MvPolynomial.monomial (sqfreeExponent μ) 1) := by
    conv_lhs => arg 1; rw [MvPolynomial.as_sum P]
    dsimp only [multilinReduce, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [smul_sub, MvPolynomial.smul_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [heq]
  refine Submodule.sum_mem _ fun μ hμ => Submodule.smul_mem _ _ ?_
  have hle : μ.sum (fun _ e => e) ≤ polyDeg P :=
    Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hμ
  exact monomial_sub_sqfree_mem_boolIdeal (polyDeg P) μ hle

/-! ## Section 2: `ModQDesign N q d F` and Exact Bidirectional BIKPRS Design Duality -/

/-- **General BIKPRS Degree-`d` `q`-Design (`ModQSpecDesign F S d`):**
an `F`-linear functional `L : MvPolynomial (Fin S.numE) F →ₗ[F] F` annihilating every degree-`≤ d`
multiple of a `Count_q` axiom `f ∈ countPolySystem F S` and every degree-`≤ d` Boolean multiple
`P * (X_e² - X_e)` while satisfying `L(1) ≠ 0`. -/
structure ModQSpecDesign (F : Type) [Field F] {q : Nat} (S : UniformCountSpec q) (d : Nat) where
  -- Linear functional on polynomials over the hyperedge variables of `S`.
  eval : MvPolynomial (Fin S.numE) F →ₗ[F] F
  -- Non-triviality condition `L(1) ≠ 0`.
  eval_one_ne_zero : eval 1 ≠ 0
  -- Annihilates all degree-`≤ d` multiples of counting axioms `f ∈ countPolySystem F S`.
  eval_axiom_mul : ∀ (P f : MvPolynomial (Fin S.numE) F),
    f ∈ countPolySystem F S → polyDeg P + polyDeg f ≤ d → eval (P * f) = 0
  -- Annihilates all degree-`≤ d` multiples of Boolean axioms `X_e² - X_e`.
  eval_bool_mul : ∀ (P : MvPolynomial (Fin S.numE) F) (e : Fin S.numE),
    polyDeg P + 2 ≤ d → eval (P * (MvPolynomial.X e ^ 2 - MvPolynomial.X e)) = 0

/-- **Complete-Hypergraph BIKPRS `d`-Design (`ModQDesign N q d F`):**
a degree-`d` Nullstellensatz design for `Count_q(N)` (`completeCountSpec q N`) over a field `F`. -/
abbrev ModQDesign (N q d : Nat) (F : Type) [Field F] :=
  ModQSpecDesign F (completeCountSpec q N) d

/-- Normalize any `ModQSpecDesign F S d` so that `L(1) = 1`, yielding a `BIKPPDesign F S d`. -/
noncomputable def ModQSpecDesign.toBIKPPDesign {F : Type} [Field F] {q d : Nat}
    {S : UniformCountSpec q} (D : ModQSpecDesign F S d) : BIKPPDesign F S d where
  eval := (D.eval 1)⁻¹ • D.eval
  eval_one := by
    simp only [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ D.eval_one_ne_zero]
  eval_axiom_mul := fun P f hf hdeg => by
    simp only [LinearMap.smul_apply, smul_eq_mul, D.eval_axiom_mul P f hf hdeg, mul_zero]
  eval_bool_mul := fun P e hdeg => by
    simp only [LinearMap.smul_apply, smul_eq_mul, D.eval_bool_mul P e hdeg, mul_zero]

/-- Canonical lift of any `BIKPPDesign F S d` (`L(1) = 1`) to a `ModQSpecDesign F S d`. -/
def BIKPPDesign.toModQSpecDesign {F : Type} [Field F] {q d : Nat}
    {S : UniformCountSpec q} (D : BIKPPDesign F S d) : ModQSpecDesign F S d where
  eval := D.eval
  eval_one_ne_zero := by rw [D.eval_one]; exact one_ne_zero
  eval_axiom_mul := D.eval_axiom_mul
  eval_bool_mul := D.eval_bool_mul

/-- Degree monotonicity: every degree-`d₂` `ModQSpecDesign` restricts to any `d₁ ≤ d₂`. -/
def ModQSpecDesign.mono {F : Type} [Field F] {q d₁ d₂ : Nat} {S : UniformCountSpec q}
    (h : d₁ ≤ d₂) (D : ModQSpecDesign F S d₂) : ModQSpecDesign F S d₁ where
  eval := D.eval
  eval_one_ne_zero := D.eval_one_ne_zero
  eval_axiom_mul := fun P f hf hdeg => D.eval_axiom_mul P f hf (le_trans hdeg h)
  eval_bool_mul := fun P e hdeg => D.eval_bool_mul P e (le_trans hdeg h)

/-- Every `ModQSpecDesign F S d` vanishes on `boolIdealDegSubmodule F S.numE d`, hence agrees on
every degree-`≤ d` polynomial `P` and its multilinear reduction `multilinReduce F S.numE P`. -/
theorem ModQSpecDesign.eval_eq_multilinReduce {F : Type} [Field F] {q d : Nat}
    {S : UniformCountSpec q} (D : ModQSpecDesign F S d)
    (P : MvPolynomial (Fin S.numE) F) (hdeg : polyDeg P ≤ d) :
    D.eval P = D.eval (multilinReduce F S.numE P) := by
  have hker : boolIdealDegSubmodule F S.numE d ≤ LinearMap.ker D.eval := by
    refine Submodule.span_le.mpr ?_
    rintro g ⟨Q, i, hQ, rfl⟩
    exact D.eval_bool_mul Q i hQ
  have hmem : P - multilinReduce F S.numE P ∈ boolIdealDegSubmodule F S.numE d := by
    have h1 := sub_multilinReduce_in_boolSpan P
    have hmono : boolIdealDegSubmodule F S.numE (polyDeg P) ≤ boolIdealDegSubmodule F S.numE d :=
      Submodule.span_mono fun g ⟨Q, i, hd, hg⟩ => ⟨Q, i, le_trans hd hdeg, hg⟩
    exact hmono h1
  have h0 : D.eval (P - multilinReduce F S.numE P) = 0 := hker hmem
  rw [map_sub, sub_eq_zero] at h0
  exact h0

/-- **BIKPRS Design Soundness (`modQSpecDesign_ns_degree_gt`):**
existence of a `ModQSpecDesign F S d` forces EVERY Nullstellensatz refutation of
`countPolySystem F S` to have degree strictly greater than `d`. -/
theorem modQSpecDesign_ns_degree_gt {F : Type} [Field F] {q d : Nat} {S : UniformCountSpec q}
    (D : ModQSpecDesign F S d) (π : AlgNSRefutation F (countPolySystem F S)) :
    d < π.deg :=
  ns_degree_gt_of_bikpp_design D.toBIKPPDesign π

/-- Specialization of BIKPRS design soundness to `ModQDesign N q d F` on `Count_q(N)`. -/
theorem modQDesign_ns_degree_gt {F : Type} [Field F] {N q d : Nat}
    (D : ModQDesign N q d F) (π : AlgNSRefutation F (countQPolySystem F q N)) :
    d < π.deg :=
  modQSpecDesign_ns_degree_gt D π

/-- The `F`-subspace `countIdealDegSubmodule F S d` of `MvPolynomial (Fin S.numE) F` generated by
all degree-`≤ d` axiom multiples `P * f` (`f ∈ countPolySystem F S`) and Boolean multiples
`P * (X_e² - X_e)`. -/
noncomputable def countIdealDegSubmodule (F : Type) [Field F] {q : Nat}
    (S : UniformCountSpec q) (d : Nat) : Submodule F (MvPolynomial (Fin S.numE) F) :=
  Submodule.span F
    ({ g | ∃ (P f : MvPolynomial (Fin S.numE) F),
        f ∈ countPolySystem F S ∧ polyDeg P + polyDeg f ≤ d ∧ g = P * f } ∪
     { g | ∃ (P : MvPolynomial (Fin S.numE) F) (e : Fin S.numE),
        polyDeg P + 2 ≤ d ∧ g = P * (MvPolynomial.X e ^ 2 - MvPolynomial.X e) })

/-- Explicit representation predicate: `P` is a degree-`≤ d` Nullstellensatz combination of
`countPolySystem F S` and Boolean axioms `{X_e² - X_e}`. -/
private def IsCountNSCombDegLe (F : Type) [Field F] {q : Nat}
    (S : UniformCountSpec q) (d : Nat) (P : MvPolynomial (Fin S.numE) F) : Prop :=
  let sys := countPolySystem F S
  ∃ (axP : Fin sys.length → MvPolynomial (Fin S.numE) F)
    (boolP : Fin S.numE → MvPolynomial (Fin S.numE) F),
    P = (∑ j : Fin sys.length, axP j * sys[j.val]) +
        (∑ e : Fin S.numE, boolP e * (MvPolynomial.X e ^ 2 - MvPolynomial.X e)) ∧
    (∀ j : Fin sys.length, axP j = 0 ∨ sys[j.val] = 0 ∨ polyDeg (axP j) + polyDeg sys[j.val] ≤ d) ∧
    (∀ e : Fin S.numE, boolP e = 0 ∨ polyDeg (boolP e) + 2 ≤ d)

private noncomputable def countNSCombSubmodule (F : Type) [Field F] {q : Nat}
    (S : UniformCountSpec q) (d : Nat) : Submodule F (MvPolynomial (Fin S.numE) F) where
  carrier := { P | IsCountNSCombDegLe F S d P }
  zero_mem' := ⟨fun _ => 0, fun _ => 0, by simp, fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
  add_mem' := by
    rintro P₁ P₂ ⟨ax1, b1, h1, hax1, hb1⟩ ⟨ax2, b2, h2, hax2, hb2⟩
    refine ⟨fun j => ax1 j + ax2 j, fun e => b1 e + b2 e, ?_, ?_, ?_⟩
    · rw [h1, h2, add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by rw [add_mul]
    · intro j
      dsimp only
      rcases hax1 j with ha1 | hf | hd1 <;> rcases hax2 j with ha2 | hf2 | hd2
      · exact Or.inl (by rw [ha1, ha2, add_zero])
      · exact Or.inr (Or.inl hf2)
      · exact Or.inr (Or.inr (by rw [ha1, zero_add]; exact hd2))
      · exact Or.inr (Or.inl hf)
      · exact Or.inr (Or.inl hf)
      · exact Or.inr (Or.inl hf)
      · exact Or.inr (Or.inr (by rw [ha2, add_zero]; exact hd1))
      · exact Or.inr (Or.inl hf2)
      · right; right
        have hadd := MvPolynomial.totalDegree_add (ax1 j) (ax2 j)
        dsimp only [polyDeg] at hd1 hd2 ⊢; omega
    · intro e
      dsimp only
      rcases hb1 e with h1' | hd1 <;> rcases hb2 e with h2' | hd2
      · exact Or.inl (by rw [h1', h2', add_zero])
      · exact Or.inr (by rw [h1', zero_add]; exact hd2)
      · exact Or.inr (by rw [h2', add_zero]; exact hd1)
      · right
        have hadd := MvPolynomial.totalDegree_add (b1 e) (b2 e)
        dsimp only [polyDeg] at hd1 hd2 ⊢; omega
  smul_mem' := by
    rintro c P ⟨axP, boolP, hP, hax, hb⟩
    refine ⟨fun j => c • axP j, fun e => c • boolP e, ?_, ?_, ?_⟩
    · rw [hP, smul_add, Finset.smul_sum, Finset.smul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by rw [smul_mul_assoc]
    · intro j
      dsimp only
      rcases hax j with h0 | hf | hd
      · exact Or.inl (by rw [h0, smul_zero])
      · exact Or.inr (Or.inl hf)
      · right; right
        have hsm : polyDeg (c • axP j) ≤ polyDeg (axP j) := by
          rw [MvPolynomial.smul_eq_C_mul]
          exact le_trans (MvPolynomial.totalDegree_mul _ _)
            (by rw [MvPolynomial.totalDegree_C, zero_add]; exact le_refl _)
        omega
    · intro e
      dsimp only
      rcases hb e with h0 | hd
      · exact Or.inl (by rw [h0, smul_zero])
      · right
        have hsm : polyDeg (c • boolP e) ≤ polyDeg (boolP e) := by
          rw [MvPolynomial.smul_eq_C_mul]
          exact le_trans (MvPolynomial.totalDegree_mul _ _)
            (by rw [MvPolynomial.totalDegree_C, zero_add]; exact le_refl _)
        omega

/-- Exact characterization of `1 ∈ countIdealDegSubmodule F S d`: membership of `1` in the
degree-`≤ d` generated subspace is equivalent to existence of a degree-`≤ d` `AlgNSRefutation`. -/
theorem one_mem_countIdealDegSubmodule_iff {F : Type} [Field F] {q : Nat}
    (S : UniformCountSpec q) (d : Nat) :
    (1 : MvPolynomial (Fin S.numE) F) ∈ countIdealDegSubmodule F S d ↔
      ∃ π : AlgNSRefutation F (countPolySystem F S), π.deg ≤ d := by
  let sys := countPolySystem F S
  constructor
  · intro h1
    have hle : countIdealDegSubmodule F S d ≤ countNSCombSubmodule F S d := by
      refine Submodule.span_le.mpr ?_
      rintro g (⟨P, f, hf, hdeg, rfl⟩ | ⟨P, e, hdeg, rfl⟩)
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
        refine ⟨fun j => if j.val = k then P else 0, fun _ => 0, ?_, ?_, fun _ => Or.inl rfl⟩
        · simp only [zero_mul, Finset.sum_const_zero, add_zero]
          rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro j _ hne
            have hjne : j.val ≠ k := fun h => hne (Fin.ext h)
            simp [hjne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro j
          dsimp only
          by_cases hj : j.val = k
          · simp only [hj, ↓reduceIte]
            exact Or.inr (Or.inr hdeg)
          · simp [hj]
      · refine ⟨fun _ => 0, fun e' => if e' = e then P else 0, ?_, fun _ => Or.inl rfl, ?_⟩
        · simp only [zero_mul, Finset.sum_const_zero, zero_add]
          rw [Finset.sum_eq_single e]
          · simp
          · intro e' _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro e'
          by_cases he : e' = e
          · subst he; exact Or.inr (by simp [hdeg])
          · exact Or.inl (by simp [he])
    obtain ⟨axP, boolP, hsum, hax, hbool⟩ := hle h1
    let axL : List (MvPolynomial (Fin S.numE) F) := (List.finRange sys.length).map axP
    have haxL_len : axL.length = sys.length := by simp [axL]
    have hget : ∀ j : Fin sys.length, axL[j.val]'(by rw [haxL_len]; exact j.isLt) = axP j :=
      fun j => by simp [axL]
    refine ⟨{
      axPolys := axL
      axLen := haxL_len
      boolPolys := boolP
      sum_eq_one := by
        have hS : (∑ j : Fin sys.length,
            axL[j.val]'(by rw [haxL_len]; exact j.isLt) * sys[j.val]) =
            ∑ j : Fin sys.length, axP j * sys[j.val] :=
          Finset.sum_congr rfl fun j _ => by rw [hget j]
        rw [hS, ← hsum]
    }, ?_⟩
    dsimp only [AlgNSRefutation.deg]
    refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun e _ => ?_)
    · rw [hget j]
      split_ifs with hcond
      · exact Nat.zero_le _
      · rcases hax j with h0 | hf | hd
        · exact absurd (Or.inl h0) hcond
        · exact absurd (Or.inr hf) hcond
        · exact hd
    · split_ifs with hcond
      · exact Nat.zero_le _
      · rcases hbool e with h0 | hd
        · exact absurd h0 hcond
        · exact hd
  · rintro ⟨π, hdeg⟩
    rw [← π.sum_eq_one]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => ?_)
      (Submodule.sum_mem _ fun e _ => ?_)
    · let p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
      change p * sys[j.val] ∈ countIdealDegSubmodule F S d
      by_cases hp : p = 0
      · rw [hp, zero_mul]; exact Submodule.zero_mem _
      · by_cases hf : sys[j.val] = 0
        · rw [hf, mul_zero]; exact Submodule.zero_mem _
        · have hbd : polyDeg p + polyDeg sys[j.val] ≤ d := by
            have hsup := Finset.le_sup (f := fun k : Fin sys.length =>
              let pk := π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)
              if pk = 0 ∨ sys[k.val] = 0 then 0 else polyDeg pk + polyDeg sys[k.val])
              (Finset.mem_univ j)
            have hle := le_trans (le_trans hsup (le_max_left _ _)) hdeg
            have hne : ¬ (p = 0 ∨ sys[j.val] = 0) := fun h => h.elim hp hf
            simpa [p, hne] using hle
          exact Submodule.subset_span (Or.inl ⟨p, sys[j.val], List.getElem_mem j.isLt, hbd, rfl⟩)
    · by_cases hb : π.boolPolys e = 0
      · rw [hb, zero_mul]; exact Submodule.zero_mem _
      · have hbd : polyDeg (π.boolPolys e) + 2 ≤ d := by
          have hsup := Finset.le_sup (f := fun k : Fin S.numE =>
            if π.boolPolys k = 0 then 0 else polyDeg (π.boolPolys k) + 2) (Finset.mem_univ e)
          have hle := le_trans (le_trans hsup (le_max_right _ _)) hdeg
          simpa [hb] using hle
        exact Submodule.subset_span (Or.inr ⟨π.boolPolys e, e, hbd, rfl⟩)

/-- **Exact Bidirectional BIKPRS / BIKPP Nullstellensatz Design Duality
(`bikprs_ns_design_duality`):**
over EVERY field `F` and EVERY `UniformCountSpec q` `S`, `countPolySystem F S` has a degree-`≤ d`
Nullstellensatz refutation if and only if no degree-`d` design `ModQSpecDesign F S d` exists. -/
theorem bikprs_ns_design_duality (F : Type) [Field F] {q : Nat}
    (S : UniformCountSpec q) (d : Nat) :
    (∃ π : AlgNSRefutation F (countPolySystem F S), π.deg ≤ d) ↔
      IsEmpty (ModQSpecDesign F S d) := by
  constructor
  · rintro ⟨π, hdeg⟩
    exact ⟨fun D => by have hgt := modQSpecDesign_ns_degree_gt D π; omega⟩
  · intro hempty
    by_contra hno
    have h1_not : (1 : MvPolynomial (Fin S.numE) F) ∉ countIdealDegSubmodule F S d := fun h1 =>
      hno ((one_mem_countIdealDegSubmodule_iff S d).mp h1)
    let W := countIdealDegSubmodule F S d
    let q1 : (MvPolynomial (Fin S.numE) F) ⧸ W := Submodule.Quotient.mk 1
    have hq1_ne : q1 ≠ 0 := by
      intro h0
      exact h1_not ((Submodule.Quotient.mk_eq_zero W).mp h0)
    let L1 : Submodule F ((MvPolynomial (Fin S.numE) F) ⧸ W) := Submodule.span F {q1}
    obtain ⟨K, hcompl⟩ := Submodule.exists_isCompl L1
    let toL1 : F →ₗ[F] L1 :=
      { toFun := fun c => ⟨c • q1, Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩
        map_add' := fun a b => Subtype.ext (add_smul a b q1)
        map_smul' := fun r a => Subtype.ext (mul_smul r a q1) }
    have hbij : Function.Bijective toL1 := by
      constructor
      · intro a b hab
        have hval : a • q1 = b • q1 := congrArg Subtype.val hab
        have hsub : (a - b) • q1 = 0 := by rw [sub_smul, hval, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hq1_ne)
      · rintro ⟨x, hx⟩
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
        exact ⟨c, Subtype.ext hc⟩
    let fromL1 : L1 →ₗ[F] F := (LinearEquiv.ofBijective toL1 hbij).symm.toLinearMap
    let proj : ((MvPolynomial (Fin S.numE) F) ⧸ W) →ₗ[F] L1 :=
      Submodule.projectionOnto L1 K hcompl
    let evalMap : MvPolynomial (Fin S.numE) F →ₗ[F] F :=
      fromL1.comp (proj.comp W.mkQ)
    have heval1 : evalMap 1 = 1 := by
      dsimp only [evalMap]
      change fromL1 (proj q1) = 1
      have hq1_mem : q1 ∈ L1 := Submodule.subset_span rfl
      have hproj : proj q1 = ⟨q1, hq1_mem⟩ :=
        Submodule.projectionOnto_apply_left hcompl ⟨q1, hq1_mem⟩
      rw [hproj]
      have hto1 : toL1 1 = ⟨q1, hq1_mem⟩ := Subtype.ext (one_smul F q1)
      rw [← hto1]
      exact (LinearEquiv.ofBijective toL1 hbij).symm_apply_apply 1
    have hkerW : ∀ g ∈ W, evalMap g = 0 := fun g hg => by
      dsimp only [evalMap]
      change fromL1 (proj (W.mkQ g)) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hg, map_zero, map_zero]
    let D : ModQSpecDesign F S d :=
      { eval := evalMap
        eval_one_ne_zero := by rw [heval1]; exact one_ne_zero
        eval_axiom_mul := fun P f hf hdeg =>
          hkerW _ (Submodule.subset_span (Or.inl ⟨P, f, hf, hdeg, rfl⟩))
        eval_bool_mul := fun P e hdeg =>
          hkerW _ (Submodule.subset_span (Or.inr ⟨P, e, hdeg, rfl⟩)) }
    exact hempty.false D

/-- **Complete-Hypergraph BIKPRS Design Duality (`bikprs_complete_design_duality`):**
a degree-`d` design `ModQDesign N q d F` exists if and only if EVERY `AlgNSRefutation F` of
`Count_q(N)` requires degree strictly greater than `d`. -/
theorem bikprs_complete_design_duality (F : Type) [Field F] (N q d : Nat) :
    Nonempty (ModQDesign N q d F) ↔
      ∀ π : AlgNSRefutation F (countQPolySystem F q N), d < π.deg := by
  have h := bikprs_ns_design_duality F (completeCountSpec q N) d
  constructor
  · rintro ⟨D⟩ π
    exact modQDesign_ns_degree_gt D π
  · intro hgt
    by_contra hne
    have hempty : IsEmpty (ModQDesign N q d F) := ⟨fun D => hne ⟨D⟩⟩
    obtain ⟨π, hle⟩ := h.mpr hempty
    exact absurd (hgt π) (Nat.not_lt.mpr hle)

/-- Explicit degree-`0` design `ModQDesign N q 0 F` (`MvPolynomial.constantCoeff`) whenever
`1 ≤ q ≤ N`, certifying that no degree-`0` Nullstellensatz refutation exists. -/
noncomputable def modQDesign_zero (F : Type) [Field F] {q N : Nat}
    (hq : 1 ≤ q) (hqN : q ≤ N) : ModQDesign N q 0 F where
  eval :=
    { toFun := MvPolynomial.constantCoeff
      map_add' := fun a b => map_add MvPolynomial.constantCoeff a b
      map_smul' := fun c a => by simp [MvPolynomial.smul_eq_C_mul] }
  eval_one_ne_zero := by simp
  eval_axiom_mul := fun P f hf hdeg => by
    exfalso
    have hpos : 1 ≤ polyDeg f := countQPolySystem_pos_deg F hq hqN hf
    exact absurd hdeg (by omega)
  eval_bool_mul := fun _ _ hdeg => by omega

/-- Every Nullstellensatz refutation of `Count_q(N)` (`1 ≤ q ≤ N`) over any field `F` has degree
at least `1`. -/
theorem ns_countQ_deg_ge_one (F : Type) [Field F] {q N : Nat} (hq : 1 ≤ q) (hqN : q ≤ N)
    (π : AlgNSRefutation F (countQPolySystem F q N)) : 1 ≤ π.deg :=
  modQDesign_ns_degree_gt (modQDesign_zero F hq hqN) π

/-! ## Section 3: Exact Characteristic-`p` `Count_p` Degree-`1` Upper Bound -/

/-- **Characteristic-`p` `Count_p(N)` Degree-`1` Nullstellensatz Upper Bound
(`ns_countP_deg1_over_charP`):**
whenever `CharP F p` and `¬ (p ∣ N)`, `Count_p(N)` admits an explicit degree-`≤ 1`, zero-Boolean-
multiplier, linear-size Nullstellensatz refutation over `F` obtained by summing the vertex cover
equations modulo `p` (plus a matching degree-`≤ 1` Polynomial Calculus refutation). -/
theorem ns_countP_deg1_over_charP (F : Type) [Field F] {p N : Nat} [CharP F p]
    (hndiv : ¬ (p ∣ N)) :
    (∃ π : AlgNSRefutation F (countQPolySystem F p N),
      π.deg ≤ 1 ∧
      (∀ e : Fin (combLists p N).length, π.boolPolys e = 0) ∧
      π.size ≤ (∑ v : Fin N, ((completeInc p N v).length + 1)) + 1) ∧
    (∃ π : PCProof F (countQPolySystem F p N),
      π.deg ≤ 1 ∧ π.steps.length = 2 * N + 2) := by
  have hpF : (p : F) = 0 := CharP.cast_eq_zero F p
  have hNF : (N : F) ≠ 0 := fun h0 => hndiv ((CharP.cast_eq_zero_iff F p N).mp h0)
  obtain ⟨π_ns, hns⟩ := count_m_ns_degree_one_over_char_div_m (F := F) (completeCountSpec p N) hpF hNF
  obtain ⟨π_pc, hpc⟩ := count_m_pc_degree_one_over_char_div_m (F := F) (completeCountSpec p N) hpF hNF
  exact ⟨⟨π_ns, hns⟩, ⟨π_pc, hpc⟩⟩

/-- **Exact Degree `= 1` Theorem for `Count_p(N)` in Characteristic `p`
(`ns_countP_exact_deg_one_over_charP`):**
when `CharP F p`, `1 ≤ p ≤ N`, and `¬ (p ∣ N)`, `Count_p(N)` has an `AlgNSRefutation F` of exact
degree `1`, and every refutation has degree `≥ 1`. -/
theorem ns_countP_exact_deg_one_over_charP (F : Type) [Field F] {p N : Nat} [CharP F p]
    (hp : 1 ≤ p) (hpN : p ≤ N) (hndiv : ¬ (p ∣ N)) :
    (∃ π : AlgNSRefutation F (countQPolySystem F p N), π.deg = 1) ∧
    (∀ π : AlgNSRefutation F (countQPolySystem F p N), 1 ≤ π.deg) := by
  obtain ⟨⟨π, hle, _, _⟩, _⟩ := ns_countP_deg1_over_charP F hndiv
  have hge := ns_countQ_deg_ge_one F hp hpN π
  exact ⟨⟨π, Nat.le_antisymm hle hge⟩, fun π' => ns_countQ_deg_ge_one F hp hpN π'⟩

/-- **Divisibility Degree-`1` Collapse (`ns_countM_deg1_over_char_div_m`):**
for any field `F` with `CharP F p`, any modulus `m` divisible by `p` (`p ∣ m`), and any
`S : UniformCountSpec m` with `¬ (p ∣ S.numV)`, `countPolySystem F S` has an explicit degree-`≤ 1`
Nullstellensatz refutation and degree-`≤ 1` Polynomial Calculus refutation. -/
theorem ns_countM_deg1_over_char_div_m (F : Type) [Field F] {p m : Nat} [CharP F p]
    (hdiv : p ∣ m) (S : UniformCountSpec m) (hndiv : ¬ (p ∣ S.numV)) :
    (∃ π : AlgNSRefutation F (countPolySystem F S),
      π.deg ≤ 1 ∧
      (∀ e : Fin S.numE, π.boolPolys e = 0) ∧
      π.size ≤ (∑ v : Fin S.numV, ((S.inc v).length + 1)) + 1) ∧
    (∃ π : PCProof F (countPolySystem F S),
      π.deg ≤ 1 ∧ π.steps.length = 2 * S.numV + 2) := by
  have hmF : (m : F) = 0 := (CharP.cast_eq_zero_iff F p m).mpr hdiv
  have hNF : (S.numV : F) ≠ 0 := fun h0 => hndiv ((CharP.cast_eq_zero_iff F p S.numV).mp h0)
  obtain ⟨π_ns, hns⟩ := count_m_ns_degree_one_over_char_div_m (F := F) S hmF hNF
  obtain ⟨π_pc, hpc⟩ := count_m_pc_degree_one_over_char_div_m (F := F) S hmF hNF
  exact ⟨⟨π_ns, hns⟩, ⟨π_pc, hpc⟩⟩

end PNP.BIKPRSModularCountingNSBasisCore
