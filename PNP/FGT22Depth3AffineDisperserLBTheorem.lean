/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FGT22UniversalityZykovCore
import PNP.FGT22TwoCNFProjectionCore
import PNP.GPT22DirectionalAffineExtractorCore
import Mathlib.Data.Fintype.Perm

/-!
# Depth-3 `Σ₃²` and `Σ₃³` Lower Bounds for Affine Dispersers and Degree-2 Polynomials (`FGT22`)

This module formalizes Sections 3.1 (3-CNF projection part), 3.2, and 3.3 of Peter Frankl,
Svyatoslav Gryaznov, and Navid Talebanfard, *A Variant of the VC-Dimension with Applications to
Depth-3 Circuits*, *13th Innovations in Theoretical Computer Science Conference (ITCS 2022)*,
LIPIcs Vol. 215, Art. 72, pp. 72:1–72:19 (`https://doi.org/10.4230/LIPIcs.ITCS.2022.72`;
preprint `https://arxiv.org/abs/2111.09671`), with zero external black-boxes:

1. **`Σ₃^k` Depth-3 Circuits, General CNF Restriction, and Covering Bound (`Section 1`):**
   - Defines `Sigma3kCircuit n k` (disjunction of `k`-CNFs over `PNP.IPZSparsificationCore`),
     general subset restriction `restrictCNF`, width-drop under hitting sets, projection lifting,
     and the covering lower bound `sigma3k_covering_lb`.
2. **`k`-CNF Hitting Sets (`Lemma 21`), Repaired `3`-CNF Linear Projections (`Lemma 22`),
   and Affine-Disperser Lower Bounds (`Theorems 23 & 24`, `Section 2`):**
   - Strips tautological clauses cleanly (`stripTaut`) and proves **`Lemma 21`**: the complement
     of any `k`-universal set `I` hits every non-tautological clause of a `k`-CNF.
   - Incorporates `[FGT22-E3]`: exhibits the exact `3 ∤ n` edge case at `n = 4`
     (`u(4, 3, 3) = 14`, `14³ = 2744 > 2401 = 7⁴`), proves `7¹⁰⁰⁰ < 2²⁸⁰⁸` giving
     `c₃ ≤ log₂(7) / 3 < 0.936 < 29 / 30` (beating the Switching Lemma), and proves repaired
     **`Lemma 22`** with explicit rational `δ = 1 / 4` (`16 · 5³ = 2000 < 2401 = 7⁴`) for all
     `n ≥ 16`.
   - Bridges directly to `PNP.GPT22DirectionalAffineExtractorCore.IsAffineDisperser` to prove
     **`Theorem 23`** (`Σ₃²` lower bound for linear-dimension affine dispersers, even `d > n / 2`,
     plus direct instantiation on `quadTraceFn`) and **`Theorem 24`** (`Σ₃³` lower bound beating
     `2^{0.064 n - o(n)}` for sublinear-dimension affine dispersers).
3. **Inlined PPZ Satisfiability Coding Lemma (`[FGT22-E4]`), Degree-2 `𝔽₂` Schwartz–Zippel,
   Repaired `Lemma 25`, and Repaired `Lemma 26` (`[FGT22-E5]`, `Section 3`):**
   - Proves the PPZ Kraft inequality (`ppz_kraft_ineq`), critical-clause permutation symmetry, and
     AM-GM encoding bound `|sat(φ)|^t ≤ 2^{m(t - 1)}` for isolated `t`-CNF solution sets from
     scratch, giving the tight parity bound `2 · s₃^t(XOR_m) ≥ 2^{m/t}` together with the
     explicit `XOR₂` counterexample disproving the published `2^{m/t}` bound (`1 < 2`).
   - Defines degree-2 `𝔽₂`-polynomials `Deg2Poly n` and semantic variable dependence `DependsOn`,
     proves repaired **`Lemma 25`** and inlined degree-2 `𝔽₂` Schwartz–Zippel
     (`4 · |p⁻¹(1)| ≥ 2ⁿ`), and proves repaired **`Lemma 26`**: every non-degenerate degree-2
     `𝔽₂`-polynomial in `n ≥ 800` variables requires `Σ₃²`-circuit size at least `2^{n/10}`
     (via `β = 81 / 200`, `2³⁵⁹ · 281²⁸¹ ≥ 681²⁸¹`, and AM-GM monotonicity of `(1 + n/t)^t`),
     alongside the degenerate `x₀ x₁` counterexample on `n = 20` variables (`1 < 4`).

## References

- Peter Frankl, Svyatoslav Gryaznov, and Navid Talebanfard (2022), *A Variant of the VC-Dimension
  with Applications to Depth-3 Circuits*, *ITCS 2022*, LIPIcs Vol. 215, Art. 72, pp. 72:1–72:19
  (`https://doi.org/10.4230/LIPIcs.ITCS.2022.72`; `https://arxiv.org/abs/2111.09671`).
- Ramamohan Paturi, Pavel Pudlák, and Francis Zane (1997), *Satisfiability coding lemma*,
  *FOCS 1997*, pp. 566–574 (`https://doi.org/10.1109/SFCS.1997.646146`).
- Svyatoslav Gryaznov, Pavel Pudlák, and Navid Talebanfard (2022), *Linear Branching Programs and
  Directional Affine Extractors*, *CCC 2022*, LIPIcs Vol. 234, Art. 4, pp. 4:1–4:16
  (`https://doi.org/10.4230/LIPIcs.CCC.2022.4`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.FGT22Depth3AffineDisperserLBTheorem

open scoped BigOperators
open Finset
open PNP.IPZSparsificationCore (Lit Clause CNF Assignment clauseHolds cnfHolds IsKCNF)
open PNP.FGT22UniversalityZykovCore
  (SetFamily IsDUniversal HasPropU uExtremal turanCliqueCount fgt22_theorem13_u_exact_large_r
    fgt22_theorem13_family_bound)
open PNP.FGT22TwoCNFProjectionCore
  (satSet mem_satSet satFinset card_satFinset ShatteredAssign shatteredAssign_iff_shattered
    Projection prDim afDim prDim_le_afDim litNeg litHolds litHolds_litNeg
    fgt22_theorem19_twocnf_dim_eq fgt22_lemma20_twocnf_size_bound fgt22_lemma20_twocnf_pr_zero
    exists_affine_eq_afDim exists_proj_eq_prDim)
open PNP.XORCommFourierSparsityCore (vecXor vecZMod)
open PNP.GPT22DirectionalAffineExtractorCore
  (IsAffineDisperser GF2 quadTraceFn gpt22_lemma14_quad_trace_extractor
    isAffineExtractor_to_disperser)

/-! ## Section 1: `Σ₃^k` Depth-3 Circuits, CNF Restriction, and Covering Bound -/

/-- A `Σ₃^k` depth-3 Boolean circuit (`OR ∘ AND ∘ OR_k`), represented as a finite list of `k`-CNF
formulas over `Fin n`. Its top fan-in (size) is `cnfs.length`. -/
structure Sigma3kCircuit (n k : ℕ) where
  -- Top-level disjunction of `k`-CNF subformulas.
  cnfs : List (CNF n)
  -- Every subformula has clause width at most `k`.
  isKCNF : ∀ φ ∈ cnfs, IsKCNF k φ

namespace Sigma3kCircuit

/-- Top fan-in (number of `k`-CNF terms) of a `Σ₃^k` circuit. -/
def size {n k : ℕ} (C : Sigma3kCircuit n k) : ℕ :=
  C.cnfs.length

/-- Boolean evaluation of a `Σ₃^k` circuit on input `σ : Assignment n`. -/
def eval {n k : ℕ} (C : Sigma3kCircuit n k) (σ : Assignment n) : Bool :=
  decide (∃ φ ∈ C.cnfs, cnfHolds σ φ)

/-- `C` computes `f : Assignment n → Bool` iff `C.eval σ = f σ` for all `σ`. -/
def Computes {n k : ℕ} (C : Sigma3kCircuit n k) (f : Assignment n → Bool) : Prop :=
  ∀ σ : Assignment n, C.eval σ = f σ

end Sigma3kCircuit

/-- Number of `1`-inputs `|f⁻¹(1)|` of a Boolean function `f : Assignment n → Bool`. -/
def fOnes {n : ℕ} (f : Assignment n → Bool) : ℕ :=
  (Finset.univ.filter fun σ : Assignment n => f σ = true).card

/-- Fundamental `Σ₃^k` covering lower bound: if every `k`-CNF consistent with `f` accepts at most
`R` assignments, then any `Σ₃^k` circuit computing `f` has `fOnes f ≤ C.size * R`. -/
theorem sigma3k_covering_lb {n k R : ℕ} {f : Assignment n → Bool} (C : Sigma3kCircuit n k)
    (hComp : C.Computes f)
    (hBound : ∀ φ : CNF n, IsKCNF k φ → (∀ σ, cnfHolds σ φ → f σ = true) → (satSet φ).card ≤ R) :
    fOnes f ≤ C.size * R := by
  let ones : Finset (Assignment n) := Finset.univ.filter fun σ => f σ = true
  have hcover : ones ⊆ C.cnfs.toFinset.biUnion satSet := by
    intro σ hσ
    have hf : C.eval σ = true := (hComp σ).trans (mem_filter.1 hσ).2
    rcases of_decide_eq_true hf with ⟨φ, hφmem, hφholds⟩
    exact mem_biUnion.2 ⟨φ, List.mem_toFinset.2 hφmem, mem_satSet.2 hφholds⟩
  have hcons : ∀ φ ∈ C.cnfs, ∀ σ, cnfHolds σ φ → f σ = true := by
    intro φ hφ σ hσ
    rw [← hComp σ]
    exact decide_eq_true ⟨φ, hφ, hσ⟩
  calc fOnes f = ones.card := rfl
    _ ≤ (C.cnfs.toFinset.biUnion satSet).card := card_le_card hcover
    _ ≤ ∑ φ ∈ C.cnfs.toFinset, (satSet φ).card := card_biUnion_le
    _ ≤ ∑ _φ ∈ C.cnfs.toFinset, R := Finset.sum_le_sum fun φ hφ =>
          hBound φ (C.isKCNF φ (List.mem_toFinset.1 hφ)) (hcons φ (List.mem_toFinset.1 hφ))
    _ = C.cnfs.toFinset.card * R := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ C.size * R := Nat.mul_le_mul_right R (List.toFinset_card_le C.cnfs)

/-- Combine a fixed assignment `ρ` outside `I` with a free assignment `τ` on `I` indexed via
`e : Fin m ≃ {x // x ∈ I}`. -/
def mergeAssign {n m : ℕ} (I : Finset (Fin n)) (e : Fin m ≃ {x // x ∈ I})
    (ρ : Assignment n) (τ : Assignment m) : Assignment n :=
  fun i => if hi : i ∈ I then τ (e.symm ⟨i, hi⟩) else ρ i

/-- Evaluating `mergeAssign` at an index inside `I` recovers `τ`. -/
@[simp] theorem mergeAssign_mem {n m : ℕ} {I : Finset (Fin n)} (e : Fin m ≃ {x // x ∈ I})
    (ρ : Assignment n) (τ : Assignment m) {i : Fin n} (hi : i ∈ I) :
    mergeAssign I e ρ τ i = τ (e.symm ⟨i, hi⟩) := by
  simp only [mergeAssign, hi, ↓reduceDIte]

/-- Evaluating `mergeAssign` at `e j` recovers `τ j`. -/
@[simp] theorem mergeAssign_apply_equiv {n m : ℕ} {I : Finset (Fin n)} (e : Fin m ≃ {x // x ∈ I})
    (ρ : Assignment n) (τ : Assignment m) (j : Fin m) :
    mergeAssign I e ρ τ (e j).1 = τ j := by
  rw [mergeAssign_mem e ρ τ (e j).2, Equiv.symm_apply_apply]

/-- Evaluating `mergeAssign` outside `I` recovers `ρ`. -/
@[simp] theorem mergeAssign_notMem {n m : ℕ} {I : Finset (Fin n)} (e : Fin m ≃ {x // x ∈ I})
    (ρ : Assignment n) (τ : Assignment m) {i : Fin n} (hi : i ∉ I) :
    mergeAssign I e ρ τ i = ρ i := by
  simp only [mergeAssign, hi, ↓reduceDIte]

/-- Project a clause `C : Clause n` onto the free variables `I` (indexed via `e : Fin m ≃ I`),
dropping literals outside `I`. -/
def restrictClause {n m : ℕ} (I : Finset (Fin n)) (e : Fin m ≃ {x // x ∈ I})
    (C : Clause n) : Clause m :=
  (C.filter fun l => l.var ∈ I).attach.image
    fun (l : {x : Lit n // x ∈ C.filter fun y => y.var ∈ I}) =>
      let hl : l.1 ∈ C ∧ l.1.var ∈ I := Finset.mem_filter.1 l.2
      ⟨e.symm ⟨l.1.var, hl.2⟩, l.1.val⟩

/-- Restrict a CNF formula `φ` by fixing variables outside `I` according to `ρ`: clauses already
satisfied outside `I` are dropped, and remaining clauses are projected to `Fin m` via `e`. -/
def restrictCNF {n m : ℕ} (I : Finset (Fin n)) (e : Fin m ≃ {x // x ∈ I})
    (ρ : Assignment n) (φ : CNF n) : CNF m :=
  (φ.filter fun C => ¬ ∃ l ∈ C, l.var ∉ I ∧ ρ l.var = l.val).image (restrictClause I e)

/-- Exact semantic preservation of `restrictCNF`: `τ` satisfies `restrictCNF I e ρ φ` iff
`mergeAssign I e ρ τ` satisfies `φ`. -/
theorem cnfHolds_restrictCNF {n m : ℕ} (I : Finset (Fin n)) (e : Fin m ≃ {x // x ∈ I})
    (ρ : Assignment n) (φ : CNF n) (τ : Assignment m) :
    cnfHolds τ (restrictCNF I e ρ φ) ↔ cnfHolds (mergeAssign I e ρ τ) φ := by
  constructor
  · intro h C hC
    by_cases hsat : ∃ l ∈ C, l.var ∉ I ∧ ρ l.var = l.val
    · rcases hsat with ⟨l, hlC, hlNot, hlVal⟩
      exact ⟨l, hlC, by rw [mergeAssign_notMem e ρ τ hlNot, hlVal]⟩
    · have hmem : restrictClause I e C ∈ restrictCNF I e ρ φ :=
        mem_image.2 ⟨C, mem_filter.2 ⟨hC, hsat⟩, rfl⟩
      rcases h (restrictClause I e C) hmem with ⟨l', hl', hτl'⟩
      rcases mem_image.1 hl' with ⟨⟨l, hlF⟩, _, rfl⟩
      have hlC : l ∈ C := (mem_filter.1 hlF).1
      have hlI : l.var ∈ I := (mem_filter.1 hlF).2
      refine ⟨l, hlC, ?_⟩
      rw [mergeAssign_mem e ρ τ hlI]
      exact hτl'
  · intro h D hD
    rcases mem_image.1 hD with ⟨C, hCfilt, rfl⟩
    rcases mem_filter.1 hCfilt with ⟨hC, hnotSat⟩
    rcases h C hC with ⟨l, hlC, hlHolds⟩
    by_cases hlI : l.var ∈ I
    · refine ⟨⟨e.symm ⟨l.var, hlI⟩, l.val⟩, ?_, ?_⟩
      · have hlF : l ∈ C.filter fun x => x.var ∈ I := Finset.mem_filter.2 ⟨hlC, hlI⟩
        exact mem_image.2 ⟨⟨l, hlF⟩, mem_attach _ _, rfl⟩
      · simpa [mergeAssign_mem e ρ τ hlI] using hlHolds
    · exfalso
      apply hnotSat
      refine ⟨l, hlC, hlI, ?_⟩
      simpa [mergeAssign_notMem e ρ τ hlI] using hlHolds

/-- Width of `restrictClause` is at most the original clause width. -/
theorem card_restrictClause_le {n m : ℕ} (I : Finset (Fin n)) (e : Fin m ≃ {x // x ∈ I})
    (C : Clause n) : (restrictClause I e C).card ≤ C.card := by
  calc (restrictClause I e C).card
      ≤ (C.filter fun l => l.var ∈ I).attach.card := card_image_le
    _ = (C.filter fun l => l.var ∈ I).card := card_attach
    _ ≤ C.card := card_filter_le _ _

/-- If `C` contains a literal whose variable lies outside `I`, then `restrictClause I e C` has
strictly smaller cardinality than `C`. -/
theorem card_restrictClause_lt_of_hit {n m : ℕ} (I : Finset (Fin n)) (e : Fin m ≃ {x // x ∈ I})
    {C : Clause n} (hhit : ∃ l ∈ C, l.var ∉ I) : (restrictClause I e C).card < C.card := by
  rcases hhit with ⟨l, hlC, hlNot⟩
  have hlt : (C.filter fun x => x.var ∈ I).card < C.card := by
    apply card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨filter_subset _ C, fun hEq => ?_⟩
    have hlF : l ∈ C.filter fun x => x.var ∈ I := hEq.symm ▸ hlC
    exact hlNot (mem_filter.1 hlF).2
  calc (restrictClause I e C).card
      ≤ (C.filter fun x => x.var ∈ I).attach.card := card_image_le
    _ = (C.filter fun x => x.var ∈ I).card := card_attach
    _ < C.card := hlt

/-- `restrictCNF` preserves the `k`-CNF property. -/
theorem isKCNF_restrictCNF {n m k : ℕ} (I : Finset (Fin n)) (e : Fin m ≃ {x // x ∈ I})
    (ρ : Assignment n) {φ : CNF n} (hk : IsKCNF k φ) : IsKCNF k (restrictCNF I e ρ φ) := by
  intro D hD
  rcases mem_image.1 hD with ⟨C, hC, rfl⟩
  exact (card_restrictClause_le I e C).trans (hk C (mem_filter.1 hC).1)

/-- If every clause of a `(k + 1)`-CNF `φ` is hit outside `I`, then `restrictCNF I e ρ φ` is a
`k`-CNF! -/
theorem isKCNF_restrictCNF_of_hittingSet {n m k : ℕ} (I : Finset (Fin n))
    (e : Fin m ≃ {x // x ∈ I}) (ρ : Assignment n) {φ : CNF n} (hk : IsKCNF (k + 1) φ)
    (hhit : ∀ C ∈ φ, ∃ l ∈ C, l.var ∉ I) : IsKCNF k (restrictCNF I e ρ φ) := by
  intro D hD
  rcases mem_image.1 hD with ⟨C, hC, rfl⟩
  have hCmem : C ∈ φ := (mem_filter.1 hC).1
  have hlt := card_restrictClause_lt_of_hit I e (hhit C hCmem)
  have hle := hk C hCmem
  omega

/-- Lifting a projection from a restricted formula back to the original formula:
`prDim (satSet (restrictCNF I e ρ φ)) ≤ prDim (satSet φ)`. -/
theorem prDim_restrictCNF_le {n m : ℕ} (I : Finset (Fin n)) (e : Fin m ≃ {x // x ∈ I})
    (ρ : Assignment n) (φ : CNF n) :
    prDim (satSet (restrictCNF I e ρ φ)) ≤ prDim (satSet φ) := by
  by_cases hne : (satSet (restrictCNF I e ρ φ)).Nonempty
  · obtain ⟨P, hP⟩ := exists_proj_eq_prDim hne
    let P' : Projection n (prDim (satSet (restrictCNF I e ρ φ))) :=
      { coord := fun i => if hi : i ∈ I then P.coord (e.symm ⟨i, hi⟩) else Sum.inl (ρ i)
        surj := fun j => by
          obtain ⟨k, pol, hk⟩ := P.surj j
          refine ⟨(e k).1, pol, ?_⟩
          simp only [(e k).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply, hk] }
    refine P'.dim_le_prDim fun t => ?_
    rw [mem_satSet]
    have hEq : P'.eval t = mergeAssign I e ρ (P.eval t) := by
      funext i
      by_cases hi : i ∈ I
      · simp only [P', Projection.eval, mergeAssign, hi, ↓reduceDIte]
      · simp only [P', Projection.eval, mergeAssign, hi, ↓reduceDIte]
    rw [hEq, ← cnfHolds_restrictCNF I e ρ φ (P.eval t)]
    exact mem_satSet.1 (hP t)
  · have hno : ∀ d : ℕ, ¬ PNP.FGT22TwoCNFProjectionCore.HasProjOfDim
        (satSet (restrictCNF I e ρ φ)) d := by
      rintro d ⟨P, hP⟩
      exact hne ⟨P.eval (fun _ => false), hP (fun _ => false)⟩
    have hpr0 : prDim (satSet (restrictCNF I e ρ φ)) = 0 := by
      classical
      dsimp only [prDim]
      have hempty : (Finset.range (m + 1)).filter
          (PNP.FGT22TwoCNFProjectionCore.HasProjOfDim (satSet (restrictCNF I e ρ φ))) = ∅ :=
        filter_eq_empty_iff.2 fun d _ => hno d
      convert Finset.sup_empty (f := id)
    rw [hpr0]
    exact Nat.zero_le _

/-- Restrict a `Σ₃^k` circuit onto `I` via `e` and fixed assignment `ρ` outside `I` without
increasing circuit size. -/
def Sigma3kCircuit.restrict {n m k : ℕ} (I : Finset (Fin n)) (e : Fin m ≃ {x // x ∈ I})
    (ρ : Assignment n) (C : Sigma3kCircuit n k) : Sigma3kCircuit m k where
  cnfs := C.cnfs.map (restrictCNF I e ρ)
  isKCNF := fun ψ hψ => by
    rcases List.mem_map.1 hψ with ⟨φ, hφ, rfl⟩
    exact isKCNF_restrictCNF I e ρ (C.isKCNF φ hφ)

/-- Restriction preserves `Σ₃^k` circuit size. -/
@[simp] theorem Sigma3kCircuit.size_restrict {n m k : ℕ} (I : Finset (Fin n))
    (e : Fin m ≃ {x // x ∈ I}) (ρ : Assignment n) (C : Sigma3kCircuit n k) :
    (C.restrict I e ρ).size = C.size := by
  simp [Sigma3kCircuit.size, Sigma3kCircuit.restrict]

/-- Evaluating a restricted `Σ₃^k` circuit agrees with evaluating on `mergeAssign`. -/
theorem Sigma3kCircuit.eval_restrict {n m k : ℕ} (I : Finset (Fin n))
    (e : Fin m ≃ {x // x ∈ I}) (ρ : Assignment n) (C : Sigma3kCircuit n k) (τ : Assignment m) :
    (C.restrict I e ρ).eval τ = C.eval (mergeAssign I e ρ τ) := by
  dsimp only [Sigma3kCircuit.eval, Sigma3kCircuit.restrict]
  exact decide_eq_decide.2 (by
    constructor
    · rintro ⟨ψ, hψ, hholds⟩
      rcases List.mem_map.1 hψ with ⟨φ, hφ, rfl⟩
      exact ⟨φ, hφ, (cnfHolds_restrictCNF I e ρ φ τ).1 hholds⟩
    · rintro ⟨φ, hφ, hholds⟩
      exact ⟨restrictCNF I e ρ φ, List.mem_map.2 ⟨φ, hφ, rfl⟩,
        (cnfHolds_restrictCNF I e ρ φ τ).2 hholds⟩)

/-- Pigeonhole fiber bound for CNF restrictions: there exists `ρ : Assignment n` such that
`(satSet φ).card ≤ 2 ^ (n - I.card) * (satSet (restrictCNF I e ρ φ)).card`. -/
theorem exists_restrictCNF_fiber_ge {n m : ℕ} (I : Finset (Fin n)) (e : Fin m ≃ {x // x ∈ I})
    (φ : CNF n) :
    ∃ ρ : Assignment n,
      (satSet φ).card ≤ 2 ^ (n - I.card) * (satSet (restrictCNF I e ρ φ)).card := by
  let J : Finset (Fin n) := Finset.univ \ I
  have hJcard : J.card = n - I.card := by
    rw [card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin]
  let pad : (J → Bool) → Assignment n := fun r i => if hi : i ∈ J then r ⟨i, hi⟩ else false
  -- Partition `satSet φ` by restriction onto `J`.
  have hsum : ∑ r : (J → Bool), (satSet (restrictCNF I e (pad r) φ)).card = (satSet φ).card := by
    let fiber : (J → Bool) → Finset (Assignment n) := fun r =>
      (satSet φ).filter fun σ => ∀ i : J, σ i.1 = r i
    have hfib_card : ∀ r : (J → Bool),
        (satSet (restrictCNF I e (pad r) φ)).card = (fiber r).card := by
      intro r
      apply Finset.card_bij (fun τ _ => mergeAssign I e (pad r) τ)
      · intro τ hτ
        refine mem_filter.2 ⟨mem_satSet.2 ((cnfHolds_restrictCNF I e (pad r) φ τ).1
          (mem_satSet.1 hτ)), fun i => ?_⟩
        have hiNotI : i.1 ∉ I := (mem_sdiff.1 i.2).2
        rw [mergeAssign_notMem e (pad r) τ hiNotI]
        simp only [pad, i.2, ↓reduceDIte]
      · intro τ₁ _ τ₂ _ hEq
        funext j
        have h := congrFun hEq (e j).1
        simpa [mergeAssign_apply_equiv] using h
      · intro σ hσ
        rcases mem_filter.1 hσ with ⟨hσSat, hσJ⟩
        let τ : Assignment m := fun j => σ (e j).1
        have hmerge : mergeAssign I e (pad r) τ = σ := by
          funext i
          by_cases hi : i ∈ I
          · rw [mergeAssign_mem e (pad r) τ hi]
            simp only [τ, Equiv.apply_symm_apply]
          · have hiJ : i ∈ J := mem_sdiff.2 ⟨mem_univ i, hi⟩
            rw [mergeAssign_notMem e (pad r) τ hi]
            simp only [pad, hiJ, ↓reduceDIte]
            exact (hσJ ⟨i, hiJ⟩).symm
        refine ⟨τ, mem_satSet.2 ((cnfHolds_restrictCNF I e (pad r) φ τ).2
          (hmerge.symm ▸ mem_satSet.1 hσSat)), hmerge⟩
    calc ∑ r : (J → Bool), (satSet (restrictCNF I e (pad r) φ)).card
        = ∑ r : (J → Bool), (fiber r).card := Finset.sum_congr rfl fun r _ => hfib_card r
      _ = (Finset.univ.biUnion fiber).card := by
          rw [Finset.card_biUnion]
          intro r₁ _ r₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro σ h₁ h₂
          apply hne
          funext i
          exact ((mem_filter.1 h₁).2 i).symm.trans ((mem_filter.1 h₂).2 i)
      _ = (satSet φ).card := by
          congr 1
          ext σ
          simp only [mem_biUnion, mem_univ, true_and, fiber, mem_filter]
          exact ⟨fun ⟨_, hσ, _⟩ => hσ, fun hσ => ⟨fun i => σ i.1, hσ, fun _ => rfl⟩⟩
  have hne : (Finset.univ : Finset (J → Bool)).Nonempty := ⟨fun _ => false, mem_univ _⟩
  obtain ⟨r₀, _, hr₀max⟩ := Finset.univ.exists_max_image
    (fun r : (J → Bool) => (satSet (restrictCNF I e (pad r) φ)).card) hne
  refine ⟨pad r₀, ?_⟩
  have hcard_dom : Fintype.card (J → Bool) = 2 ^ (n - I.card) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hJcard]
  calc (satSet φ).card
      = ∑ r : (J → Bool), (satSet (restrictCNF I e (pad r) φ)).card := hsum.symm
    _ ≤ ∑ _r : (J → Bool), (satSet (restrictCNF I e (pad r₀) φ)).card :=
        Finset.sum_le_sum fun r hr => hr₀max r hr
    _ = Fintype.card (J → Bool) * (satSet (restrictCNF I e (pad r₀) φ)).card := by
        rw [Finset.sum_const, card_univ, smul_eq_mul]
    _ = 2 ^ (n - I.card) * (satSet (restrictCNF I e (pad r₀) φ)).card := by rw [hcard_dom]

/-! ## Section 2: `Lemma 21`, Repaired `Lemma 22` (`[FGT22-E3]`), and `Theorems 23–24` -/

/-- Delete tautological clauses (containing both a literal and its negation) from `φ`. -/
def stripTaut {n : ℕ} (φ : CNF n) : CNF n :=
  φ.filter fun C => ∀ l ∈ C, litNeg l ∉ C

/-- `stripTaut` preserves satisfaction identically. -/
theorem cnfHolds_stripTaut {n : ℕ} (σ : Assignment n) (φ : CNF n) :
    cnfHolds σ (stripTaut φ) ↔ cnfHolds σ φ := by
  constructor
  · intro h C hC
    by_cases htaut : ∀ l ∈ C, litNeg l ∉ C
    · exact h C (mem_filter.2 ⟨hC, htaut⟩)
    · push Not at htaut
      rcases htaut with ⟨l, hlC, hnegC⟩
      by_cases hl : litHolds σ l
      · exact ⟨l, hlC, hl⟩
      · exact ⟨litNeg l, hnegC, (litHolds_litNeg σ l).2 hl⟩
  · intro h C hC
    exact h C (mem_filter.1 hC).1

/-- `stripTaut` preserves `satSet` and `IsKCNF`. -/
theorem satSet_stripTaut {n : ℕ} (φ : CNF n) : satSet (stripTaut φ) = satSet φ := by
  ext σ; simp [mem_satSet, cnfHolds_stripTaut]

/-- `stripTaut` preserves the `k`-CNF property. -/
theorem isKCNF_stripTaut {n k : ℕ} {φ : CNF n} (hk : IsKCNF k φ) : IsKCNF k (stripTaut φ) :=
  fun C hC => hk C (mem_filter.1 hC).1

/-- **Lemma 21 (`k`-CNF Hitting Set from `k`-Universality):**
If `φ` is a `k`-CNF and `I` is `k`-universal for `satFinset φ`, then `univ \ I` is a hitting set
for `stripTaut φ` (every non-tautological clause of `φ` contains a variable outside `I`). -/
theorem fgt22_lemma21_kcnf_hitting_set {n k : ℕ} {φ : CNF n} (hk : IsKCNF k φ)
    {I : Finset (Fin n)} (hI : IsDUniversal (satFinset φ) k I) :
    ∀ C ∈ stripTaut φ, ∃ l ∈ C, l.var ∉ I := by
  intro C hC
  rcases mem_filter.1 hC with ⟨hCφ, hNonTaut⟩
  by_contra hAllIn
  push Not at hAllIn
  let V : Finset (Fin n) := C.image Lit.var
  have hVI : V ⊆ I := by
    intro v hv
    rcases mem_image.1 hv with ⟨l, hlC, rfl⟩
    exact hAllIn l hlC
  have hVk : V.card ≤ k := card_image_le.trans (hk C hCφ)
  have hsh : ShatteredAssign (satSet φ) V :=
    shatteredAssign_iff_shattered.2 (hI.2 V hVI hVk)
  -- Build an assignment falsifying every literal in `C` (well-defined since `C` is non-tautological).
  let bad : Fin n → Bool := fun v =>
    if ⟨v, true⟩ ∈ C then false else true
  obtain ⟨σ, hσmem, hσeq⟩ := hsh bad
  have hCgood : clauseHolds σ C := (mem_satSet.1 hσmem) C hCφ
  rcases hCgood with ⟨l, hlC, hσl⟩
  have hlV : l.var ∈ V := mem_image.2 ⟨l, hlC, rfl⟩
  have hval : σ l.var = bad l.var := hσeq l.var hlV
  rw [hval] at hσl
  dsimp only [bad] at hσl
  cases l with
  | mk v b =>
    cases b
    · -- `⟨v, false⟩ ∈ C`, so `⟨v, true⟩ = litNeg ⟨v, false⟩ ∉ C`!
      have hnotT : (⟨v, true⟩ : Lit n) ∉ C := hNonTaut ⟨v, false⟩ hlC
      simp only [hnotT, ↓reduceIte] at hσl
      exact Bool.noConfusion hσl
    · simp only [hlC, ↓reduceIte] at hσl
      exact Bool.false_ne_true hσl

/-- **`[FGT22-E3]` Divisibility Witness (`3 ∤ n`):** At `n = 4` (`m = 1`), `u(4, 3, 3) = 14`, and
`14³ = 2744 > 2401 = 7⁴`, showing `u(3m + 1, 2m + 1, 3) > 7^{(3m+1)/3}` when `3 ∤ n`. -/
theorem fgt22_e3_divisibility_gap_witness :
    uExtremal 4 3 3 = 14 ∧ 7 ^ 4 < 14 ^ 3 := by
  have hu := fgt22_theorem13_u_exact_large_r (n := 4) (r := 3) (d := 3)
    (by omega) (by omega) (by omega)
  exact ⟨by simpa using hu, by decide⟩

/-- **`[FGT22-E3]` Numerical Separation Beating the Switching Lemma:**
Verifies the exact integer inequalities `16 · 5³ < 7⁴`, `25 · 2000³ ≤ 16 · 2401³`,
`7¹⁰⁰⁰ < 2²⁸⁰⁸`, `936 · 30 < 29 · 1000`, and `log 7 / (3 log 2) < 936 / 1000 < 29 / 30`. -/
theorem fgt22_e3_c3_beats_switching_lemma :
    16 * 5 ^ 3 < 7 ^ 4 ∧
    25 * 2000 ^ 3 ≤ 16 * 2401 ^ 3 ∧
    7 ^ 1000 < 2 ^ 2808 ∧
    936 * 30 < 29 * 1000 ∧
    Real.log 7 / (3 * Real.log 2) < (936 : ℝ) / 1000 ∧
    (936 : ℝ) / 1000 < (29 : ℝ) / 30 := by
  have h7 : (7 : ℕ) ^ 1000 < 2 ^ 2808 := by
    have h25 : (7 : ℕ) ^ 25 < 1164 * 2 ^ 60 := by norm_num
    have h1164 : (1164 : ℕ) ^ 5 < 2 ^ 51 := by norm_num
    have h125 : (7 : ℕ) ^ 125 < 2 ^ 351 := by
      calc (7 : ℕ) ^ 125 = ((7 : ℕ) ^ 25) ^ 5 := by
            rw [show (125 : ℕ) = 25 * 5 by rfl, pow_mul]
        _ < (1164 * 2 ^ 60) ^ 5 := Nat.pow_lt_pow_left h25 (by omega)
        _ = 1164 ^ 5 * (2 ^ 60) ^ 5 := by rw [mul_pow]
        _ < 2 ^ 51 * (2 ^ 60) ^ 5 :=
            Nat.mul_lt_mul_of_pos_right h1164 (Nat.pow_pos (Nat.pow_pos (by omega)))
        _ = 2 ^ 351 := by rw [show (351 : ℕ) = 51 + 60 * 5 by rfl, pow_add, pow_mul]
    rw [show (1000 : ℕ) = 125 * 8 by rfl, show (2808 : ℕ) = 351 * 8 by rfl, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left h125 (by omega)
  have hlog : Real.log 7 / (3 * Real.log 2) < (936 : ℝ) / 1000 := by
    have h2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h7R : ((7 : ℝ) ^ (1000 : ℕ)) < (2 : ℝ) ^ (2808 : ℕ) := by exact_mod_cast h7
    have hlog_lt := Real.log_lt_log (pow_pos (by norm_num : (0 : ℝ) < 7) 1000) h7R
    rw [Real.log_pow, Real.log_pow] at hlog_lt
    push_cast at hlog_lt
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * Real.log 2)]
    linarith
  exact ⟨by decide, by decide, h7, by decide, hlog, by norm_num⟩

/-- **Repaired Lemma 22 (`[FGT22-E3]` — Arbitrary `n ≥ 16`, Explicit `δ = 1 / 4`):**
Every `3`-CNF `φ` in `n ≥ 16` variables with more than `2 ^ (n - 3 * (n / 3)) * 7 ^ (n / 3)`
satisfying assignments contains a projection of dimension at least `n / 4 + 1` (hence `≥ n / 4`). -/
theorem fgt22_lemma22_3cnf_linear_projection {n : ℕ} (hn : 16 ≤ n) {φ : CNF n} (h3 : IsKCNF 3 φ)
    (hcard : 2 ^ (n - 3 * (n / 3)) * 7 ^ (n / 3) < (satSet φ).card) :
    n / 4 + 1 ≤ prDim (satSet φ) := by
  set m := n / 3
  set r := n - m
  have hm5 : 5 ≤ m := by omega
  have hrn : r ≤ n := Nat.sub_le n m
  have hcond : (n - r) * 3 ≤ n := by omega
  -- By Theorem 13, `satFinset φ` must have property `U(r + 1, 3)`.
  have hHasU : HasPropU (satFinset φ) (r + 1) 3 := by
    by_contra hnoU
    have hub := fgt22_theorem13_family_bound (n := n) (r := r) (d := 3)
      (by omega) hrn hcond hnoU
    rw [card_satFinset] at hub
    have hsub1 : n - r = m := by omega
    have hsub2 : n - m * 3 = n - 3 * m := by rw [mul_comm]
    have h7 : (2 : ℕ) ^ 3 - 1 = 7 := by decide
    rw [hsub1, hsub2, h7] at hub
    omega
  obtain ⟨I, hIcard, hIuniv⟩ := hHasU
  -- Strip tautologies (`satSet` unchanged) and extract hitting set `univ \ I` via Lemma 21.
  let φ' := stripTaut φ
  have hφ'3 : IsKCNF 3 φ' := isKCNF_stripTaut h3
  have hφ'sat : satSet φ' = satSet φ := satSet_stripTaut φ
  have hhit : ∀ C ∈ φ', ∃ l ∈ C, l.var ∉ I := fgt22_lemma21_kcnf_hitting_set h3 hIuniv
  -- Choose restriction `ρ` outside `I` maximizing the fiber cardinality.
  let e : Fin I.card ≃ {x // x ∈ I} := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  obtain ⟨ρ, hfib⟩ := exists_restrictCNF_fiber_ge I e φ'
  let ψ := restrictCNF I e ρ φ'
  have hψ2 : IsKCNF 2 ψ := isKCNF_restrictCNF_of_hittingSet I e ρ hφ'3 hhit
  have hpr_le : prDim (satSet ψ) ≤ prDim (satSet φ) := by
    rw [← hφ'sat]
    exact prDim_restrictCNF_le I e ρ φ'
  -- Suppose for contradiction `prDim (satSet φ) ≤ n / 4`; then `prDim (satSet ψ) ≤ D := n / 4`.
  by_contra hlt
  set D := n / 4
  have hD4 : 4 ≤ D := by omega
  have hprψ : prDim (satSet ψ) ≤ D := by omega
  have h20 := (fgt22_lemma20_twocnf_size_bound (by omega : 1 ≤ D) hψ2 hprψ).2.1
  -- Since `|I| = n - m + 1 ≤ 3 * D + 4`, we have `|I| + D ≤ 5 * D`, giving `|satSet ψ| ≤ 5 ^ D`.
  have hID : I.card + D ≤ 5 * D := by omega
  have hψ_le : (satSet ψ).card ≤ 5 ^ D := by
    have hpow : D ^ D * (satSet ψ).card ≤ D ^ D * 5 ^ D := by
      calc D ^ D * (satSet ψ).card ≤ (I.card + D) ^ D := h20
        _ ≤ (5 * D) ^ D := Nat.pow_le_pow_left hID D
        _ = D ^ D * 5 ^ D := by rw [mul_pow, mul_comm]
    exact Nat.le_of_mul_le_mul_left hpow (Nat.pow_pos (by omega : 0 < D))
  -- Compare `2 ^ (m - 1) * 5 ^ D` with `7 ^ m` by raising to the 4th power (`25 * 2000^m ≤ 16 * 2401^m`).
  have hmain : 2 ^ (m - 1) * 5 ^ D ≤ 7 ^ m := by
    have h4D : 4 * D ≤ 3 * m + 2 := by omega
    have hbase : 25 * 2000 ^ 3 ≤ 16 * 2401 ^ 3 := by decide
    have hpow_m : 25 * 2000 ^ m ≤ 16 * 2401 ^ m := by
      have hm3 : m = 3 + (m - 3) := by omega
      rw [hm3, pow_add, pow_add]
      have hmon : 2000 ^ (m - 3) ≤ 2401 ^ (m - 3) := Nat.pow_le_pow_left (by omega) _
      calc 25 * (2000 ^ 3 * 2000 ^ (m - 3))
          = (25 * 2000 ^ 3) * 2000 ^ (m - 3) := by ring
        _ ≤ (16 * 2401 ^ 3) * 2401 ^ (m - 3) := Nat.mul_le_mul hbase hmon
        _ = 16 * (2401 ^ 3 * 2401 ^ (m - 3)) := by ring
    have h16_4 : 16 * (2 ^ (m - 1) * 5 ^ D) ^ 4 ≤ 16 * (7 ^ m) ^ 4 := by
      have h2exp : 16 * (2 ^ (m - 1)) ^ 4 = 16 ^ m := by
        have h16 : (16 : ℕ) = 2 ^ 4 := by decide
        rw [h16, ← pow_mul, ← pow_add, ← pow_mul]
        congr 1; omega
      calc 16 * (2 ^ (m - 1) * 5 ^ D) ^ 4
          = (16 * (2 ^ (m - 1)) ^ 4) * 5 ^ (4 * D) := by rw [mul_pow, ← pow_mul]; ring
        _ = 16 ^ m * 5 ^ (4 * D) := by rw [h2exp]
        _ ≤ 16 ^ m * 5 ^ (3 * m + 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h4D)
        _ = 25 * (16 * 5 ^ 3) ^ m := by
            rw [pow_add, mul_pow, ← pow_mul]; ring
        _ = 25 * 2000 ^ m := by norm_num
        _ ≤ 16 * 2401 ^ m := hpow_m
        _ = 16 * (7 ^ 4) ^ m := by norm_num
        _ = 16 * (7 ^ m) ^ 4 := by rw [← pow_mul, ← pow_mul, mul_comm 4 m]
    have h4le : (2 ^ (m - 1) * 5 ^ D) ^ 4 ≤ (7 ^ m) ^ 4 :=
      Nat.le_of_mul_le_mul_left h16_4 (by omega)
    exact (Nat.pow_le_pow_iff_left (by omega : 4 ≠ 0)).1 h4le
  have hrem_ge : 1 ≤ 2 ^ (n - 3 * m) := Nat.one_le_pow _ _ (by omega)
  have hni : n - I.card = m - 1 := by omega
  have hchain : (satSet φ).card ≤ 2 ^ (n - 3 * m) * 7 ^ m := by
    calc (satSet φ).card = (satSet φ').card := hφ'sat.symm ▸ rfl
      _ ≤ 2 ^ (n - I.card) * (satSet ψ).card := hfib
      _ = 2 ^ (m - 1) * (satSet ψ).card := by rw [hni]
      _ ≤ 2 ^ (m - 1) * 5 ^ D := Nat.mul_le_mul_left _ hψ_le
      _ ≤ 7 ^ m := hmain
      _ = 1 * 7 ^ m := (one_mul _).symm
      _ ≤ 2 ^ (n - 3 * m) * 7 ^ m := Nat.mul_le_mul_right _ hrem_ge
  omega

/-- If `f` is a `(d + 1)`-affine disperser and `φ` is consistent with `f`, then
`afDim (satSet φ) ≤ d`. -/
theorem afDim_le_of_isAffineDisperser {n d : ℕ} {f : Assignment n → Bool}
    (hDisp : IsAffineDisperser n (d + 1) f) {φ : CNF n}
    (hCons : ∀ σ, cnfHolds σ φ → f σ = true) :
    afDim (satSet φ) ≤ d := by
  by_contra hgt
  have hge : d + 1 ≤ afDim (satSet φ) := by omega
  have hne : (satSet φ).Nonempty := by
    by_contra hempty
    have hno : ∀ k : ℕ, ¬ PNP.FGT22TwoCNFProjectionCore.HasAffineOfDim (satSet φ) k := by
      rintro k ⟨V, a, _, hsub⟩
      exact hempty ⟨a, hsub a (by rw [PNP.XORCommFourierSparsityCore.vecXor_self]; exact V.zero_mem)⟩
    have haf0 : afDim (satSet φ) = 0 := by
      classical
      dsimp only [afDim]
      have hfilt : (Finset.range (n + 1)).filter
          (PNP.FGT22TwoCNFProjectionCore.HasAffineOfDim (satSet φ)) = ∅ :=
        filter_eq_empty_iff.2 fun k _ => hno k
      convert Finset.sup_empty (f := id)
    omega
  obtain ⟨V, a, hdim, hsub⟩ := exists_affine_eq_afDim hne
  obtain ⟨x, y, hxV, hyV, hne_xy⟩ := hDisp V a (hdim.symm ▸ hge)
  have hx1 : f x = true := hCons x (mem_satSet.1 (hsub x hxV))
  have hy1 : f y = true := hCons y (mem_satSet.1 (hsub y hyV))
  exact hne_xy (hx1.trans hy1.symm)

/-- **Theorem 23 (`Σ₃²` Lower Bound for Linear-Dimension Affine Dispersers):**
For any `(d + 1)`-affine disperser `f` (`1 ≤ d`, including `d > n / 2` where Sauer–Shelah fails),
any `Σ₃²` circuit `C` computing `f` satisfies:
`fOnes f ≤ C.size * k(T_{n, d})`, `d ^ d * fOnes f ≤ C.size * (n + d) ^ d`, and
`(fOnes f : ℝ) / (n / d + 1) ^ d ≤ C.size`. -/
theorem fgt22_theorem23_sigma32_affine_disperser_lb {n d : ℕ} (hd : 1 ≤ d)
    {f : Assignment n → Bool} (hDisp : IsAffineDisperser n (d + 1) f)
    (C : Sigma3kCircuit n 2) (hComp : C.Computes f) :
    fOnes f ≤ C.size * turanCliqueCount n d ∧
    d ^ d * fOnes f ≤ C.size * (n + d) ^ d ∧
    (fOnes f : ℝ) / ((n : ℝ) / (d : ℝ) + 1) ^ d ≤ (C.size : ℝ) := by
  have h1 : fOnes f ≤ C.size * turanCliqueCount n d := by
    refine sigma3k_covering_lb C hComp fun φ h2 hCons => ?_
    have haf : afDim (satSet φ) ≤ d := afDim_le_of_isAffineDisperser hDisp hCons
    have hpr : prDim (satSet φ) ≤ d := (prDim_le_afDim (satSet φ)).trans haf
    exact (fgt22_lemma20_twocnf_size_bound hd h2 hpr).1
  have h2 : d ^ d * fOnes f ≤ C.size * (n + d) ^ d := by
    calc d ^ d * fOnes f ≤ d ^ d * (C.size * turanCliqueCount n d) := Nat.mul_le_mul_left _ h1
      _ = C.size * (d ^ d * turanCliqueCount n d) := by ring
      _ ≤ C.size * (n + d) ^ d :=
          Nat.mul_le_mul_left _ (PNP.FGT22UniversalityZykovCore.mul_turanCliqueCount_le_pow hd)
  have h3 : (fOnes f : ℝ) / ((n : ℝ) / (d : ℝ) + 1) ^ d ≤ (C.size : ℝ) := by
    have hpos : (0 : ℝ) < ((n : ℝ) / (d : ℝ) + 1) ^ d := by positivity
    rw [div_le_iff₀ hpos]
    have hreal : (fOnes f : ℝ) ≤ (C.size : ℝ) * (turanCliqueCount n d : ℝ) := by exact_mod_cast h1
    exact hreal.trans (mul_le_mul_of_nonneg_left
      (PNP.FGT22UniversalityZykovCore.turanCliqueCount_le_real_pow hd) (Nat.cast_nonneg _))
  exact ⟨h1, h2, h3⟩

/-- Concrete instantiation of **Theorem 23** on `GPT22DirectionalAffineExtractorCore.quadTraceFn`
(an explicit `(k + 1)`-affine disperser on `2 * k` variables via `gpt22_lemma14_quad_trace_extractor`):
every `Σ₃²` circuit computing `quadTraceFn` satisfies `fOnes ≤ C.size * 3 ^ k`. -/
theorem fgt22_theorem23_gpt22_quad_trace_instantiation (k : ℕ) (hk : 1 ≤ k)
    {a₀ : GF2 k} (ha₀ : a₀ ≠ 0) (a₁ a₂ a₃ : GF2 k)
    (C : Sigma3kCircuit (2 * k) 2) (hComp : C.Computes (quadTraceFn k hk a₀ a₁ a₂ a₃)) :
    fOnes (quadTraceFn k hk a₀ a₁ a₂ a₃) ≤ C.size * 3 ^ k := by
  have hExt := gpt22_lemma14_quad_trace_extractor k hk 1 ha₀ a₁ a₂ a₃
  have hDisp : IsAffineDisperser (2 * k) (k + 1) (quadTraceFn k hk a₀ a₁ a₂ a₃) :=
    isAffineExtractor_to_disperser (by norm_num : ((2 ^ 1 : ℚ)⁻¹) < 1) hExt
  have h23 := (fgt22_theorem23_sigma32_affine_disperser_lb hk hDisp C hComp).1
  have hturan : turanCliqueCount (2 * k) k = 3 ^ k := by
    have hk0 : k ≠ 0 := by omega
    have hdiv : 2 * k / k = 2 := Nat.mul_div_cancel 2 (by omega : 0 < k)
    have hmod : 2 * k % k = 0 := by
      rw [mul_comm]; exact Nat.mul_mod_right k 2
    simp [turanCliqueCount, hk0, hdiv, hmod]
  rwa [hturan] at h23

/-- **Theorem 24 (`Σ₃³` Lower Bound for Sublinear-Dimension Affine Dispersers):**
For any `n ≥ 16` and any `d`-affine disperser `f` with `d ≤ n / 4 + 1` (covering all `d = o(n)`
affine dispersers), every `Σ₃³` circuit `C` computing `f` satisfies:
`fOnes f ≤ C.size * (2 ^ (n - 3 * (n / 3)) * 7 ^ (n / 3))` and
`(fOnes f : ℝ) ≤ 4 * C.size * 2 ^ (0.936 * n)` (yielding `s₃³(f) ≥ Ω(2^{0.064 n - o(n)})` when
`|f⁻¹(1)| ≥ 2^{n - o(n)}`). -/
theorem fgt22_theorem24_sigma33_affine_disperser_lb {n d : ℕ} (hn : 16 ≤ n) (hd : d ≤ n / 4 + 1)
    {f : Assignment n → Bool} (hDisp : IsAffineDisperser n d f)
    (C : Sigma3kCircuit n 3) (hComp : C.Computes f) :
    fOnes f ≤ C.size * (2 ^ (n - 3 * (n / 3)) * 7 ^ (n / 3)) ∧
    (fOnes f : ℝ) ≤ 4 * (C.size : ℝ) * (2 : ℝ) ^ ((936 : ℝ) / 1000 * (n : ℝ)) := by
  have hDisp' : IsAffineDisperser n (n / 4 + 1) f :=
    fun V a hdim => hDisp V a (hd.trans hdim)
  have h1 : fOnes f ≤ C.size * (2 ^ (n - 3 * (n / 3)) * 7 ^ (n / 3)) := by
    refine sigma3k_covering_lb C hComp fun φ h3 hCons => ?_
    by_contra hgt
    have hlt : 2 ^ (n - 3 * (n / 3)) * 7 ^ (n / 3) < (satSet φ).card := by omega
    have hpr := fgt22_lemma22_3cnf_linear_projection hn h3 hlt
    have haf := afDim_le_of_isAffineDisperser hDisp' hCons
    have hpr_le := prDim_le_afDim (satSet φ)
    omega
  have h7bound : ((2 ^ (n - 3 * (n / 3)) * 7 ^ (n / 3) : ℕ) : ℝ) ≤
      4 * (2 : ℝ) ^ ((936 : ℝ) / 1000 * (n : ℝ)) := by
    have hrem : n - 3 * (n / 3) ≤ 2 := by omega
    have h2rem : ((2 ^ (n - 3 * (n / 3)) : ℕ) : ℝ) ≤ 4 := by
      have : 2 ^ (n - 3 * (n / 3)) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hrem
      exact_mod_cast this
    have h7pow : ((7 ^ (n / 3) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((936 : ℝ) / 1000 * (n : ℝ)) := by
      have h7_1000 : (7 : ℝ) ^ (1000 : ℕ) ≤ (2 : ℝ) ^ (2808 : ℕ) := by
        exact_mod_cast le_of_lt fgt22_e3_c3_beats_switching_lemma.2.2.1
      have h7_le : (7 : ℝ) ≤ (2 : ℝ) ^ ((2808 : ℝ) / 1000) := by
        have h1' := Real.rpow_le_rpow (by positivity) h7_1000 (by positivity : (0 : ℝ) ≤ (1000 : ℝ)⁻¹)
        rw [← Real.rpow_natCast (7 : ℝ) 1000, ← Real.rpow_natCast (2 : ℝ) 2808,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at h1'
        simpa [div_eq_mul_inv] using h1'
      have hm_le : ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) / 3 := by
        have : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
        have hR : (3 : ℝ) * ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      calc ((7 ^ (n / 3) : ℕ) : ℝ) = (7 : ℝ) ^ (n / 3) := by push_cast; rfl
        _ ≤ ((2 : ℝ) ^ ((2808 : ℝ) / 1000)) ^ (n / 3) :=
            pow_le_pow_left₀ (by norm_num) h7_le _
        _ = (2 : ℝ) ^ ((2808 : ℝ) / 1000 * ((n / 3 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
        _ ≤ (2 : ℝ) ^ ((2808 : ℝ) / 1000 * ((n : ℝ) / 3)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonneg_left hm_le (by norm_num))
        _ = (2 : ℝ) ^ ((936 : ℝ) / 1000 * (n : ℝ)) := by congr 1; ring
    have hprod : ((2 ^ (n - 3 * (n / 3)) * 7 ^ (n / 3) : ℕ) : ℝ) =
        ((2 ^ (n - 3 * (n / 3)) : ℕ) : ℝ) * ((7 ^ (n / 3) : ℕ) : ℝ) := by push_cast; rfl
    rw [hprod]
    exact mul_le_mul h2rem h7pow (by positivity) (by norm_num)
  refine ⟨h1, ?_⟩
  have h1R : (fOnes f : ℝ) ≤ (C.size : ℝ) * ((2 ^ (n - 3 * (n / 3)) * 7 ^ (n / 3) : ℕ) : ℝ) := by
    exact_mod_cast h1
  calc (fOnes f : ℝ)
      ≤ (C.size : ℝ) * ((2 ^ (n - 3 * (n / 3)) * 7 ^ (n / 3) : ℕ) : ℝ) := h1R
    _ ≤ (C.size : ℝ) * (4 * (2 : ℝ) ^ ((936 : ℝ) / 1000 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left h7bound (Nat.cast_nonneg _)
    _ = 4 * (C.size : ℝ) * (2 : ℝ) ^ ((936 : ℝ) / 1000 * (n : ℝ)) := by ring

/-! ## Section 3: Inlined PPZ Coding (`[FGT22-E4]`), `Deg2Poly`, & Repaired `Lemmas 25–26` (`[FGT22-E5]`) -/

/-- Affine parity function `b ⊕ (⨁_{i : Fin m} σ i)` on `m` Boolean variables. -/
def affineParity (m : ℕ) (b : Bool) (σ : Assignment m) : Bool :=
  xor b (decide ((Finset.univ.filter fun i : Fin m => σ i = true).card % 2 = 1))

/-- Flipping any single coordinate `i : Fin m` flips `affineParity m b`. -/
theorem affineParity_update_not {m : ℕ} (b : Bool) (σ : Assignment m) (i : Fin m) :
    affineParity m b (Function.update σ i (!σ i)) = !affineParity m b σ := by
  let S := Finset.univ.filter fun j : Fin m => σ j = true
  let S' := Finset.univ.filter fun j : Fin m => Function.update σ i (!σ i) j = true
  have hcard : S'.card % 2 ≠ S.card % 2 := by
    by_cases hσi : σ i = true
    · have hiS : i ∈ S := mem_filter.2 ⟨mem_univ i, hσi⟩
      have hEq : S' = S.erase i := by
        ext j
        simp only [S', S, mem_filter, mem_erase, mem_univ, true_and]
        by_cases hji : j = i
        · subst hji; simp [hσi]
        · simp [Function.update_of_ne hji, hji]
      rw [hEq, card_erase_of_mem hiS]
      have hpos : 1 ≤ S.card := card_pos.2 ⟨i, hiS⟩
      omega
    · have hσf : σ i = false := Bool.eq_false_iff.2 hσi
      have hiNotS : i ∉ S := fun h => hσi (mem_filter.1 h).2
      have hEq : S' = insert i S := by
        ext j
        simp only [S', S, mem_filter, mem_insert, mem_univ, true_and]
        by_cases hji : j = i
        · subst hji; simp [hσf]
        · simp [Function.update_of_ne hji, hji]
      rw [hEq, card_insert_of_notMem hiNotS]
      omega
  dsimp only [affineParity]
  change xor b (decide (S'.card % 2 = 1)) = !xor b (decide (S.card % 2 = 1))
  rcases Nat.mod_two_eq_zero_or_one S.card with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one S'.card with h' | h' <;>
    cases b <;> simp [h, h'] at hcard ⊢

/-- For every `m ≥ 1`, `affineParity m b` has exactly `2 ^ (m - 1)` satisfying (`true`) inputs. -/
theorem fOnes_affineParity {m : ℕ} (hm : 1 ≤ m) (b : Bool) :
    fOnes (affineParity m b) = 2 ^ (m - 1) := by
  let i0 : Fin m := ⟨0, by omega⟩
  let ones := Finset.univ.filter fun σ : Assignment m => affineParity m b σ = true
  let zeros := Finset.univ.filter fun σ : Assignment m => affineParity m b σ = false
  have hbij : ones.card = zeros.card := by
    apply Finset.card_bij (fun σ _ => Function.update σ i0 (!σ i0))
    · intro σ hσ
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [affineParity_update_not, (mem_filter.1 hσ).2]; rfl
    · intro σ₁ _ σ₂ _ hEq
      funext j
      by_cases hj : j = i0
      · subst hj
        have h := congrFun hEq i0
        simp only [Function.update_self] at h
        exact Bool.not_inj h
      · have h := congrFun hEq j
        simpa [Function.update_of_ne hj] using h
    · intro τ hτ
      refine ⟨Function.update τ i0 (!τ i0), mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [affineParity_update_not, (mem_filter.1 hτ).2]; rfl
      · funext j
        by_cases hj : j = i0
        · subst hj; simp
        · simp [Function.update_of_ne hj]
  have hpart : ones.card + zeros.card = 2 ^ m := by
    have hunion : ones ∪ zeros = Finset.univ := by
      ext σ
      simp only [ones, zeros, mem_union, mem_filter, mem_univ, true_and, iff_true]
      cases affineParity m b σ <;> simp
    have hdisj : Disjoint ones zeros := by
      rw [Finset.disjoint_left]
      intro σ h1 h2
      have h1' := (mem_filter.1 h1).2
      have h2' := (mem_filter.1 h2).2
      rw [h1'] at h2'; exact Bool.noConfusion h2'
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
  change ones.card = 2 ^ (m - 1)
  omega

/-- Variable `i` is forced for `(σ, π)` in CNF `φ` when some clause `C ∈ φ` contains a literal
on `i` matching `σ i`, falsifies all other variables of `C`, and places `i` last in `π`. -/
def IsForcedVar {m : ℕ} (φ : CNF m) (π : Equiv.Perm (Fin m)) (σ : Assignment m) (i : Fin m) :
    Prop :=
  ∃ C ∈ φ,
    (∃ l ∈ C, l.var = i) ∧
    (∀ l ∈ C, l.var = i → l.val = σ i) ∧
    (∀ l ∈ C, l.var ≠ i → σ l.var ≠ l.val) ∧
    (∀ l ∈ C, π l.var ≤ π i)

/-- Decidability of `IsForcedVar`. -/
instance instDecidableIsForcedVar {m : ℕ} (φ : CNF m) (π : Equiv.Perm (Fin m)) (σ : Assignment m)
    (i : Fin m) : Decidable (IsForcedVar φ π σ i) := by
  unfold IsForcedVar; infer_instance

/-- The set of forced coordinates of `(σ, π)` in `φ`. -/
def forcedVars {m : ℕ} (φ : CNF m) (π : Equiv.Perm (Fin m)) (σ : Assignment m) : Finset (Fin m) :=
  Finset.univ.filter (IsForcedVar φ π σ)

/-- **PPZ Kraft Inequality (`ppz_kraft_ineq`):** For every `m`, every CNF `φ : CNF m`, and every
permutation `π : Equiv.Perm (Fin m)`,
`∑ σ ∈ satSet φ, 2 ^ (forcedVars φ π σ).card ≤ 2 ^ m`. -/
theorem ppz_kraft_ineq : ∀ (m : ℕ) (φ : CNF m) (π : Equiv.Perm (Fin m)),
    ∑ σ ∈ satSet φ, 2 ^ (forcedVars φ π σ).card ≤ 2 ^ m := by
  intro m
  induction m with
  | zero =>
    intro φ π
    have hcard : (satSet φ).card ≤ 1 := by
      calc (satSet φ).card ≤ (Finset.univ : Finset (Assignment 0)).card := card_le_univ _
        _ = 1 := by rw [card_univ, Fintype.card_fun, Fintype.card_fin]; simp
    have h0 : ∀ σ ∈ satSet φ, (forcedVars φ π σ).card = 0 := fun σ _ => by
      rw [card_eq_zero]; ext i; exact Fin.elim0 i
    calc ∑ σ ∈ satSet φ, 2 ^ (forcedVars φ π σ).card
        = ∑ _σ ∈ satSet φ, 1 := Finset.sum_congr rfl fun σ hσ => by rw [h0 σ hσ, pow_zero]
      _ = (satSet φ).card := by simp
      _ ≤ 2 ^ 0 := hcard
  | succ m ih =>
    intro φ π
    -- Peel off the FIRST variable `v := π.symm 0` in the permutation order.
    let v : Fin (m + 1) := π.symm ⟨0, Nat.succ_pos m⟩
    have hπv : (π v).val = 0 := by simp [v]
    let I : Finset (Fin (m + 1)) := Finset.univ.erase v
    have hIcard : I.card = m := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]; simp
    -- Index `I` directly by `Fin m` using the shifted permutation positions `1..m`!
    let e : Fin m ≃ {x // x ∈ I} :=
      { toFun := fun j => ⟨π.symm ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, mem_erase.2 ⟨fun hEq => by
          have h1 : (π (π.symm ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)).val = (π v).val :=
            congrArg (fun x => (π x).val) hEq
          simp [hπv] at h1, mem_univ _⟩⟩
        invFun := fun x =>
          have hpos : 0 < (π x.1).val := by
            have hne : x.1 ≠ v := (mem_erase.1 x.2).1
            have hπne : π x.1 ≠ π v := fun h => hne (π.injective h)
            have hval : (π x.1).val ≠ 0 := fun h => hπne (Fin.ext (h.trans hπv.symm))
            omega
          ⟨(π x.1).val - 1, by omega⟩
        left_inv := fun j => Fin.ext (by simp)
        right_inv := fun x => Subtype.ext (by
          have hne : x.1 ≠ v := (mem_erase.1 x.2).1
          have hπne : π x.1 ≠ π v := fun h => hne (π.injective h)
          have hval : (π x.1).val ≠ 0 := fun h => hπne (Fin.ext (h.trans hπv.symm))
          have hfin : (⟨(π x.1).val - 1 + 1, by omega⟩ : Fin (m + 1)) = π x.1 :=
            Fin.ext (by dsimp; omega)
          simp [hfin]) }
    -- Under `e`, the induced order on `Fin m` is simply `Equiv.refl (Fin m)`!
    have he_ord : ∀ (a b : {x // x ∈ I}), π a.1 ≤ π b.1 ↔ e.symm a ≤ e.symm b := by
      intro a b
      have ha : 0 < (π a.1).val := by
        have hne : a.1 ≠ v := (mem_erase.1 a.2).1
        have hπne : π a.1 ≠ π v := fun h => hne (π.injective h)
        have hval : (π a.1).val ≠ 0 := fun h => hπne (Fin.ext (h.trans hπv.symm))
        omega
      have hb : 0 < (π b.1).val := by
        have hne : b.1 ≠ v := (mem_erase.1 b.2).1
        have hπne : π b.1 ≠ π v := fun h => hne (π.injective h)
        have hval : (π b.1).val ≠ 0 := fun h => hπne (Fin.ext (h.trans hπv.symm))
        omega
      simp only [Fin.le_iff_val_le_val]
      change (π a.1).val ≤ (π b.1).val ↔ (π a.1).val - 1 ≤ (π b.1).val - 1
      omega
    -- Key monotonicity: fixing `v = b` maps `(forcedVars φ π σ).erase v` into `forcedVars φ_b id τ`.
    have hstep_b : ∀ (b : Bool),
        let ρ : Assignment (m + 1) := fun _ => b
        let φb : CNF m := restrictCNF I e ρ φ
        ∑ σ ∈ (satSet φ).filter (fun σ => σ v = b), 2 ^ ((forcedVars φ π σ).erase v).card ≤
          2 ^ m := by
      intro b ρ φb
      have hmap_le : ∀ σ ∈ (satSet φ).filter (fun σ => σ v = b),
          let τ : Assignment m := fun j => σ (e j).1
          ((forcedVars φ π σ).erase v).card ≤ (forcedVars φb (Equiv.refl (Fin m)) τ).card := by
        intro σ hσ τ
        have hσSat : cnfHolds σ φ := mem_satSet.1 (mem_filter.1 hσ).1
        have hσv : σ v = b := (mem_filter.1 hσ).2
        have hmerge : mergeAssign I e ρ τ = σ := by
          funext i
          by_cases hi : i ∈ I
          · rw [mergeAssign_mem e ρ τ hi]; simp [τ]
          · have hiv : i = v := by
              by_contra hne; exact hi (mem_erase.2 ⟨hne, mem_univ i⟩)
            subst hiv; rw [mergeAssign_notMem e ρ τ hi]; exact hσv.symm
        by_cases hm0 : m = 0
        · have hI0 : I.card = 0 := by omega
          have hsub0 : (forcedVars φ π σ).erase v ⊆ I := fun i hi =>
            mem_erase.2 ⟨(mem_erase.1 hi).1, mem_univ i⟩
          have hcard0 : ((forcedVars φ π σ).erase v).card = 0 :=
            Nat.eq_zero_of_le_zero ((card_le_card hsub0).trans (le_of_eq hI0))
          rw [hcard0]; exact Nat.zero_le _
        · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
          apply Finset.card_le_card_of_injOn (fun i =>
            if hi : i ∈ I then e.symm ⟨i, hi⟩ else ⟨0, hmpos⟩)
          · intro i hi
            rcases mem_erase.1 hi with ⟨hiv, hiForced⟩
            have hiI : i ∈ I := mem_erase.2 ⟨hiv, mem_univ i⟩
            simp only [hiI, ↓reduceDIte]
            refine mem_filter.2 ⟨mem_univ _, ?_⟩
            rcases (mem_filter.1 hiForced).2 with ⟨C, hCφ, ⟨l0, hl0C, hl0v⟩, hsame, hother, hord⟩
            have hnotSat : ¬ ∃ l ∈ C, l.var ∉ I ∧ ρ l.var = l.val := by
              rintro ⟨l, hlC, hlNot, hlVal⟩
              have hlv : l.var = v := by
                by_contra hne; exact hlNot (mem_erase.2 ⟨hne, mem_univ l.var⟩)
              have hne_i : l.var ≠ i := hlv.symm ▸ hiv.symm
              have hneq := hother l hlC hne_i
              rw [hlv, hσv] at hneq
              exact hneq hlVal
            refine ⟨restrictClause I e C, mem_image.2 ⟨C, mem_filter.2 ⟨hCφ, hnotSat⟩, rfl⟩,
              ?_, ?_, ?_, ?_⟩
            · refine ⟨⟨e.symm ⟨i, hiI⟩, l0.val⟩, ?_, rfl⟩
              have hl0F : l0 ∈ C.filter fun x => x.var ∈ I :=
                Finset.mem_filter.2 ⟨hl0C, hl0v.symm ▸ hiI⟩
              refine mem_image.2 ⟨⟨l0, hl0F⟩, mem_attach _ _, ?_⟩
              congr 1
              exact congrArg e.symm (Subtype.ext hl0v)
            · intro l' hl' hvar
              rcases mem_image.1 hl' with ⟨⟨l, hlF⟩, _, rfl⟩
              have hlC := (mem_filter.1 hlF).1
              have hlI := (mem_filter.1 hlF).2
              have hli : l.var = i := by
                have hsub : (⟨l.var, hlI⟩ : {x // x ∈ I}) = ⟨i, hiI⟩ := e.symm.injective hvar
                exact congrArg Subtype.val hsub
              have hval := hsame l hlC hli
              dsimp only [τ]
              rw [Equiv.apply_symm_apply]
              exact hval
            · intro l' hl' hvar
              rcases mem_image.1 hl' with ⟨⟨l, hlF⟩, _, rfl⟩
              have hlC := (mem_filter.1 hlF).1
              have hlI := (mem_filter.1 hlF).2
              have hli : l.var ≠ i := fun h => hvar (by
                have hsub : (⟨l.var, hlI⟩ : {x // x ∈ I}) = ⟨i, hiI⟩ := Subtype.ext h
                exact congrArg e.symm hsub)
              dsimp only [τ]
              rw [Equiv.apply_symm_apply]
              exact hother l hlC hli
            · intro l' hl'
              rcases mem_image.1 hl' with ⟨⟨l, hlF⟩, _, rfl⟩
              have hlC := (mem_filter.1 hlF).1
              have hlI := (mem_filter.1 hlF).2
              exact (he_ord ⟨l.var, hlI⟩ ⟨i, hiI⟩).1 (hord l hlC)
          · intro i₁ hi₁ i₂ hi₂ hEq
            have hi₁I : i₁ ∈ I := mem_erase.2 ⟨(mem_erase.1 hi₁).1, mem_univ i₁⟩
            have hi₂I : i₂ ∈ I := mem_erase.2 ⟨(mem_erase.1 hi₂).1, mem_univ i₂⟩
            dsimp only at hEq
            simp only [hi₁I, hi₂I, ↓reduceDIte] at hEq
            exact congrArg Subtype.val (e.symm.injective hEq)
      -- Biject `(satSet φ).filter (σ v = b)` with `satSet φb` via `σ ↦ (fun j => σ (e j).1)`.
      have hsum_le : ∑ σ ∈ (satSet φ).filter (fun σ => σ v = b), 2 ^ ((forcedVars φ π σ).erase v).card ≤
          ∑ τ ∈ satSet φb, 2 ^ (forcedVars φb (Equiv.refl (Fin m)) τ).card := by
        calc ∑ σ ∈ (satSet φ).filter (fun σ => σ v = b), 2 ^ ((forcedVars φ π σ).erase v).card
            ≤ ∑ σ ∈ (satSet φ).filter (fun σ => σ v = b),
                2 ^ (forcedVars φb (Equiv.refl (Fin m)) (fun j => σ (e j).1)).card :=
              Finset.sum_le_sum fun σ hσ => Nat.pow_le_pow_right (by omega) (hmap_le σ hσ)
          _ = ∑ τ ∈ satSet φb, 2 ^ (forcedVars φb (Equiv.refl (Fin m)) τ).card := by
              apply Finset.sum_bij (fun σ _ => fun j => σ (e j).1)
              · intro σ hσ
                have hmerge : mergeAssign I e ρ (fun j => σ (e j).1) = σ := by
                  funext i
                  by_cases hi : i ∈ I
                  · rw [mergeAssign_mem e ρ _ hi]; simp
                  · have hiv : i = v := by
                      by_contra hne; exact hi (mem_erase.2 ⟨hne, mem_univ i⟩)
                    subst hiv; rw [mergeAssign_notMem e ρ _ hi]; exact (mem_filter.1 hσ).2.symm
                exact mem_satSet.2 ((cnfHolds_restrictCNF I e ρ φ _).2
                  (hmerge.symm ▸ mem_satSet.1 (mem_filter.1 hσ).1))
              · intro σ₁ h₁ σ₂ h₂ hEq
                funext i
                by_cases hi : i ∈ I
                · have h := congrFun hEq (e.symm ⟨i, hi⟩)
                  simpa using h
                · have hiv : i = v := by
                    by_contra hne; exact hi (mem_erase.2 ⟨hne, mem_univ i⟩)
                  subst hiv
                  exact ((mem_filter.1 h₁).2).trans ((mem_filter.1 h₂).2).symm
              · intro τ hτ
                refine ⟨mergeAssign I e ρ τ, mem_filter.2 ⟨mem_satSet.2
                  ((cnfHolds_restrictCNF I e ρ φ τ).1 (mem_satSet.1 hτ)), ?_⟩, ?_⟩
                · rw [mergeAssign_notMem e ρ τ (notMem_erase v _)]
                · funext j; exact mergeAssign_apply_equiv e ρ τ j
              · intro _ _; rfl
      exact hsum_le.trans (ih φb (Equiv.refl (Fin m)))
    -- Split on whether `φ` contains a unit clause on `v` (forcing `v` to `b`).
    by_cases hunit : ∃ b : Bool, ({⟨v, b⟩} : Clause (m + 1)) ∈ φ
    · rcases hunit with ⟨b, hbUnit⟩
      have hall_b : ∀ σ ∈ satSet φ, σ v = b := by
        intro σ hσ
        rcases (mem_satSet.1 hσ) {⟨v, b⟩} hbUnit with ⟨l, hl, hσl⟩
        rw [mem_singleton.1 hl] at hσl
        exact hσl
      have hfilt_eq : (satSet φ).filter (fun σ => σ v = b) = satSet φ := by
        ext σ; simp only [mem_filter]; exact ⟨fun h => h.1, fun h => ⟨h, hall_b σ h⟩⟩
      have hcard_le : ∀ σ ∈ satSet φ, (forcedVars φ π σ).card ≤ ((forcedVars φ π σ).erase v).card + 1 :=
        fun σ _ => by
          by_cases hv : v ∈ forcedVars φ π σ
          · rw [card_erase_add_one hv]
          · rw [erase_eq_of_notMem hv]; omega
      calc ∑ σ ∈ satSet φ, 2 ^ (forcedVars φ π σ).card
          ≤ ∑ σ ∈ satSet φ, 2 ^ (((forcedVars φ π σ).erase v).card + 1) :=
            Finset.sum_le_sum fun σ hσ => Nat.pow_le_pow_right (by omega) (hcard_le σ hσ)
        _ = 2 * ∑ σ ∈ (satSet φ).filter (fun σ => σ v = b),
              2 ^ ((forcedVars φ π σ).erase v).card := by
            rw [hfilt_eq, Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => by rw [pow_succ, mul_comm]
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 (hstep_b b)
        _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
    · -- No unit clause on `v` => `v ∉ forcedVars φ π σ` for EVERY `σ ∈ satSet φ`!
      have hv_not_forced : ∀ σ ∈ satSet φ, v ∉ forcedVars φ π σ := by
        intro σ _ hvF
        rcases (mem_filter.1 hvF).2 with ⟨C, hCφ, ⟨l0, hl0C, hl0v⟩, hsame, _, hord⟩
        have hCeq : C = {⟨v, σ v⟩} := by
          ext l
          simp only [mem_singleton]
          constructor
          · intro hlC
            have hle : (π l.var).val ≤ (π v).val := hord l hlC
            rw [hπv] at hle
            have hlv : l.var = v := π.injective (Fin.ext (by rw [hπv]; omega))
            have hval : l.val = σ v := hlv ▸ hsame l hlC hlv
            cases l; simp_all
          · rintro rfl
            have hval : l0.val = σ v := hsame l0 hl0C hl0v
            have hl0eq : l0 = ⟨v, σ v⟩ := by cases l0; simp_all
            exact hl0eq ▸ hl0C
        exact hunit ⟨σ v, hCeq ▸ hCφ⟩
      have hsplit : satSet φ =
          (satSet φ).filter (fun σ => σ v = false) ∪ (satSet φ).filter (fun σ => σ v = true) := by
        ext σ; simp only [mem_union, mem_filter]
        cases σ v <;> simp
      have hdisj : Disjoint ((satSet φ).filter (fun σ => σ v = false))
          ((satSet φ).filter (fun σ => σ v = true)) := by
        rw [Finset.disjoint_left]
        intro σ h1 h2
        have h1' := (mem_filter.1 h1).2
        have h2' := (mem_filter.1 h2).2
        rw [h1'] at h2'; exact Bool.false_ne_true h2'
      have herase_eq : ∀ σ ∈ satSet φ, ((forcedVars φ π σ).erase v).card = (forcedVars φ π σ).card :=
        fun σ hσ => by rw [erase_eq_of_notMem (hv_not_forced σ hσ)]
      calc ∑ σ ∈ satSet φ, 2 ^ (forcedVars φ π σ).card
          = ∑ σ ∈ (satSet φ).filter (fun σ => σ v = false), 2 ^ (forcedVars φ π σ).card +
            ∑ σ ∈ (satSet φ).filter (fun σ => σ v = true), 2 ^ (forcedVars φ π σ).card := by
              conv_lhs => rw [hsplit, Finset.sum_union hdisj]
        _ = ∑ σ ∈ (satSet φ).filter (fun σ => σ v = false),
              2 ^ ((forcedVars φ π σ).erase v).card +
            ∑ σ ∈ (satSet φ).filter (fun σ => σ v = true),
              2 ^ ((forcedVars φ π σ).erase v).card := by
              congr 1 <;> exact Finset.sum_congr rfl fun σ hσ => by
                rw [herase_eq σ (mem_filter.1 hσ).1]
        _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add (hstep_b false) (hstep_b true)
        _ = 2 ^ (m + 1) := by rw [pow_succ]; ring

/-- **PPZ Satisfiability Coding Lemma (`ppz_kcnf_isolated_sat_bound`):**
If `φ` is a `t`-CNF (`1 ≤ t`) on `m ≥ 1` variables whose satisfying assignments are all isolated
(flipping any single bit leaves `satSet φ`), then `(satSet φ).card ^ t * 2 ^ m ≤ 2 ^ (m * t)`. -/
theorem ppz_kcnf_isolated_sat_bound {m t : ℕ} (_hm : 1 ≤ m) (ht : 1 ≤ t) {φ : CNF m}
    (hK : IsKCNF t φ)
    (hIso : ∀ σ ∈ satSet φ, ∀ i : Fin m, Function.update σ i (!σ i) ∉ satSet φ) :
    (satSet φ).card ^ t * 2 ^ m ≤ 2 ^ (m * t) := by
  -- Step 1: For fixed `σ ∈ satSet φ` and `i : Fin m`, `t * #{π | i ∈ forcedVars φ π σ} ≥ m!`.
  have hcoord_count : ∀ σ ∈ satSet φ, ∀ i : Fin m,
      Nat.factorial m ≤
        t * (Finset.univ.filter fun π : Equiv.Perm (Fin m) => i ∈ forcedVars φ π σ).card := by
    intro σ hσ i
    have hnot : ¬ cnfHolds (Function.update σ i (!σ i)) φ := fun h => hIso σ hσ i (mem_satSet.2 h)
    dsimp only [cnfHolds] at hnot
    push Not at hnot
    rcases hnot with ⟨C, hCφ, hCfals⟩
    dsimp only [clauseHolds] at hCfals
    push Not at hCfals
    -- Since `σ` satisfies `C` and `update σ i (!σ i)` falsifies `C`, `C` is a critical clause for `(σ, i)`.
    have hC_other : ∀ l ∈ C, l.var ≠ i → σ l.var ≠ l.val := by
      intro l hlC hne
      have h := hCfals l hlC
      simpa [Function.update_of_ne hne] using h
    have hC_same : ∀ l ∈ C, l.var = i → l.val = σ i := by
      intro l hlC hEq
      have h := hCfals l hlC
      rw [hEq, Function.update_self] at h
      cases hσi : σ i <;> cases hl : l.val <;> simp [hσi, hl] at h ⊢
    have hC_has : ∃ l ∈ C, l.var = i := by
      rcases (mem_satSet.1 hσ) C hCφ with ⟨l, hlC, hσl⟩
      refine ⟨l, hlC, ?_⟩
      by_contra hne
      exact hC_other l hlC hne hσl
    let V : Finset (Fin m) := C.image Lit.var
    have hiV : i ∈ V := by rcases hC_has with ⟨l, hlC, rfl⟩; exact mem_image.2 ⟨l, hlC, rfl⟩
    have hVt : V.card ≤ t := card_image_le.trans (hK C hCφ)
    -- Every permutation `π` placing `i` last in `V` forces `i`.
    let lastIn (v : Fin m) : Finset (Equiv.Perm (Fin m)) :=
      Finset.univ.filter fun π => ∀ j ∈ V, π j ≤ π v
    have hsub_forced : lastIn i ⊆ Finset.univ.filter fun π => i ∈ forcedVars φ π σ := by
      intro π hπ
      refine mem_filter.2 ⟨mem_univ π, mem_filter.2 ⟨mem_univ i,
        ⟨C, hCφ, hC_has, hC_same, hC_other, fun l hlC =>
          (mem_filter.1 hπ).2 l.var (mem_image.2 ⟨l, hlC, rfl⟩)⟩⟩⟩
    -- All `lastIn v` (`v ∈ V`) have equal cardinality via `π ↦ π * Equiv.swap i v` and partition `Perm (Fin m)`.
    have hsame_card : ∀ v ∈ V, (lastIn v).card = (lastIn i).card := by
      intro v hv
      apply Finset.card_bij (fun π _ => π * Equiv.swap i v)
      · intro π hπ
        refine mem_filter.2 ⟨mem_univ _, fun j hj => ?_⟩
        have hπv := (mem_filter.1 hπ).2
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
        by_cases hji : j = i
        · subst hji; rw [Equiv.swap_apply_left]
        · by_cases hjv : j = v
          · subst hjv; rw [Equiv.swap_apply_right]; exact hπv i hiV
          · rw [Equiv.swap_apply_of_ne_of_ne hji hjv]; exact hπv j hj
      · intro p1 _ p2 _ hEq
        exact mul_right_cancel hEq
      · intro p' hp'
        refine ⟨p' * Equiv.swap i v, mem_filter.2 ⟨mem_univ _, fun j hj => ?_⟩, by
          rw [mul_assoc, Equiv.swap_mul_self, mul_one]⟩
        have hpi := (mem_filter.1 hp').2
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right]
        by_cases hji : j = i
        · subst hji; rw [Equiv.swap_apply_left]; exact hpi v hv
        · by_cases hjv : j = v
          · subst hjv; rw [Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne hji hjv]; exact hpi j hj
    have hcover : (Finset.univ : Finset (Equiv.Perm (Fin m))) ⊆ V.biUnion lastIn := by
      intro π _
      obtain ⟨v, hvV, hvmax⟩ := V.exists_max_image π ⟨i, hiV⟩
      exact mem_biUnion.2 ⟨v, hvV, mem_filter.2 ⟨mem_univ π, hvmax⟩⟩
    have hfact_le : Nat.factorial m ≤ V.card * (lastIn i).card := by
      calc Nat.factorial m = (Finset.univ : Finset (Equiv.Perm (Fin m))).card := by
            rw [card_univ, Fintype.card_perm, Fintype.card_fin]
        _ ≤ (V.biUnion lastIn).card := card_le_card hcover
        _ ≤ ∑ v ∈ V, (lastIn v).card := card_biUnion_le
        _ = ∑ _v ∈ V, (lastIn i).card := Finset.sum_congr rfl hsame_card
        _ = V.card * (lastIn i).card := by rw [Finset.sum_const, smul_eq_mul]
    exact hfact_le.trans (Nat.mul_le_mul hVt (card_le_card hsub_forced))
  -- Step 2: Sum over `i : Fin m` -> `m * m! ≤ t * ∑ π, (forcedVars φ π σ).card`.
  have hsum_forced : ∀ σ ∈ satSet φ,
      m * Nat.factorial m ≤ t * ∑ π : Equiv.Perm (Fin m), (forcedVars φ π σ).card := by
    intro σ hσ
    have hswap : ∑ π : Equiv.Perm (Fin m), (forcedVars φ π σ).card =
        ∑ i : Fin m, (Finset.univ.filter fun π : Equiv.Perm (Fin m) => i ∈ forcedVars φ π σ).card := by
      calc ∑ π : Equiv.Perm (Fin m), (forcedVars φ π σ).card
          = ∑ π : Equiv.Perm (Fin m), ∑ i : Fin m, if i ∈ forcedVars φ π σ then 1 else 0 := by
            refine Finset.sum_congr rfl fun π _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext i; simp
        _ = ∑ i : Fin m, ∑ π : Equiv.Perm (Fin m), if i ∈ forcedVars φ π σ then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ i : Fin m, (Finset.univ.filter fun π => i ∈ forcedVars φ π σ).card := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hswap, Finset.mul_sum]
    calc m * Nat.factorial m = ∑ _i : Fin m, Nat.factorial m := by
          rw [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin m, t * (Finset.univ.filter fun π => i ∈ forcedVars φ π σ).card :=
          Finset.sum_le_sum fun i _ => hcoord_count σ hσ i
  -- Step 3: AM-GM over `π ∈ Perm (Fin m)` + Kraft inequality gives `|satSet φ| * 2^{m/t} ≤ 2^m`.
  have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos m)
  have hperm_card : (Finset.univ : Finset (Equiv.Perm (Fin m))).card = Nat.factorial m := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  have hamgm_each : ∀ σ ∈ satSet φ,
      (2 : ℝ) ^ ((m : ℝ) / (t : ℝ)) ≤
        (Nat.factorial m : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin m), (2 : ℝ) ^ (forcedVars φ π σ).card := by
    intro σ hσ
    let w : Equiv.Perm (Fin m) → ℝ := fun _ => (Nat.factorial m : ℝ)⁻¹
    let f : Equiv.Perm (Fin m) → ℝ := fun π => (2 : ℝ) ^ (forcedVars φ π σ).card
    have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w f
      (fun _ _ => by dsimp only [w]; positivity)
      (by dsimp only [w]; rw [Finset.sum_const, hperm_card, nsmul_eq_mul, mul_inv_cancel₀ hfact_pos.ne'])
      (fun _ _ => by dsimp only [f]; positivity)
    have hrhs : ∑ π : Equiv.Perm (Fin m), w π * f π =
        (Nat.factorial m : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin m), f π := (Finset.mul_sum _ _ _).symm
    have hlhs : ∏ π : Equiv.Perm (Fin m), f π ^ w π =
        (2 : ℝ) ^ ((∑ π : Equiv.Perm (Fin m), ((forcedVars φ π σ).card : ℝ)) / (Nat.factorial m : ℝ)) := by
      have hterm : ∀ π : Equiv.Perm (Fin m),
          f π ^ w π = (2 : ℝ) ^ (((forcedVars φ π σ).card : ℝ) * (Nat.factorial m : ℝ)⁻¹) := by
        intro π
        dsimp only [f, w]
        rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)]
      rw [Finset.prod_congr rfl fun π _ => hterm π,
        ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.sum_mul, div_eq_mul_inv]
    have hexp : (m : ℝ) / (t : ℝ) ≤
        (∑ π : Equiv.Perm (Fin m), ((forcedVars φ π σ).card : ℝ)) / (Nat.factorial m : ℝ) := by
      have hR : (m : ℝ) * (Nat.factorial m : ℝ) ≤
          (t : ℝ) * ∑ π : Equiv.Perm (Fin m), ((forcedVars φ π σ).card : ℝ) := by
        exact_mod_cast hsum_forced σ hσ
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (by omega)
      rw [div_le_div_iff₀ ht_pos hfact_pos]
      linarith
    calc (2 : ℝ) ^ ((m : ℝ) / (t : ℝ))
        ≤ (2 : ℝ) ^ ((∑ π : Equiv.Perm (Fin m), ((forcedVars φ π σ).card : ℝ)) /
            (Nat.factorial m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = ∏ π : Equiv.Perm (Fin m), f π ^ w π := hlhs.symm
      _ ≤ ∑ π : Equiv.Perm (Fin m), w π * f π := hgm
      _ = (Nat.factorial m : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin m), f π := hrhs
  have hreal_bound : ((satSet φ).card : ℝ) * (2 : ℝ) ^ ((m : ℝ) / (t : ℝ)) ≤ (2 : ℝ) ^ m := by
    calc ((satSet φ).card : ℝ) * (2 : ℝ) ^ ((m : ℝ) / (t : ℝ))
        = ∑ _σ ∈ satSet φ, (2 : ℝ) ^ ((m : ℝ) / (t : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ satSet φ, (Nat.factorial m : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin m), (2 : ℝ) ^ (forcedVars φ π σ).card :=
            Finset.sum_le_sum hamgm_each
      _ = (Nat.factorial m : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin m), ∑ σ ∈ satSet φ, (2 : ℝ) ^ (forcedVars φ π σ).card := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (Nat.factorial m : ℝ)⁻¹ * ∑ _π : Equiv.Perm (Fin m), (2 : ℝ) ^ m := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => ?_) (by positivity)
            exact_mod_cast ppz_kraft_ineq m φ π
      _ = (2 : ℝ) ^ m := by
            rw [Finset.sum_const, hperm_card, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hfact_pos.ne', one_mul]
  -- Raise both sides to power `t` and cast back to `ℕ`.
  have hpow : (((satSet φ).card : ℝ) * (2 : ℝ) ^ ((m : ℝ) / (t : ℝ))) ^ t ≤ ((2 : ℝ) ^ m) ^ t :=
    pow_le_pow_left₀ (by positivity) hreal_bound t
  have hlhs_pow : (((satSet φ).card : ℝ) * (2 : ℝ) ^ ((m : ℝ) / (t : ℝ))) ^ t =
      ((satSet φ).card : ℝ) ^ t * (2 : ℝ) ^ m := by
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
      div_mul_cancel₀ _ ht0, Real.rpow_natCast]
  rw [hlhs_pow, ← pow_mul] at hpow
  exact_mod_cast hpow

/-- **Repaired PPZ Parity `Σ₃^t` Lower Bound (`[FGT22-E4]`):**
For every `m ≥ 1`, `t ≥ 1`, and `b : Bool`, any `Σ₃^t` circuit `C` computing `affineParity m b`
satisfies `2 ^ m ≤ (2 * C.size) ^ t` (equivalently `2 * C.size ≥ 2 ^ (m / t)`). -/
theorem ppz_sigma3t_affineParity_lb {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (b : Bool)
    (C : Sigma3kCircuit m t) (hComp : C.Computes (affineParity m b)) :
    2 ^ m ≤ (2 * C.size) ^ t ∧ (2 : ℝ) ^ ((m : ℝ) / (t : ℝ)) ≤ 2 * (C.size : ℝ) := by
  have hbound : ∀ φ : CNF m, IsKCNF t φ →
      (∀ σ, cnfHolds σ φ → affineParity m b σ = true) →
      (satSet φ).card ^ t * 2 ^ m ≤ 2 ^ (m * t) := by
    intro φ hK hCons
    refine ppz_kcnf_isolated_sat_bound hm ht hK fun σ hσ i hflip => ?_
    have h1 := hCons σ (mem_satSet.1 hσ)
    have h2 := hCons (Function.update σ i (!σ i)) (mem_satSet.1 hflip)
    rw [affineParity_update_not, h1] at h2
    exact Bool.false_ne_true h2
  -- Take `R := max_{φ ∈ C.cnfs} |satSet φ|`.
  have hCne : C.cnfs ≠ [] := by
    intro hnil
    have hfpos : 0 < fOnes (affineParity m b) := by
      rw [fOnes_affineParity hm b]; exact Nat.pow_pos (by omega)
    obtain ⟨σ, hσ⟩ := card_pos.1 hfpos
    have h0 : C.eval σ = false := by simp [Sigma3kCircuit.eval, hnil]
    have h1 : C.eval σ = true := (hComp σ).trans (mem_filter.1 hσ).2
    rw [h0] at h1; exact Bool.false_ne_true h1
  have htfne : C.cnfs.toFinset.Nonempty := by
    rcases List.exists_mem_of_ne_nil C.cnfs hCne with ⟨φ, hφ⟩
    exact ⟨φ, List.mem_toFinset.2 hφ⟩
  obtain ⟨φ₀, hφ₀mem, hφ₀max⟩ := C.cnfs.toFinset.exists_max_image (fun φ => (satSet φ).card) htfne
  have hcov : fOnes (affineParity m b) ≤ C.size * (satSet φ₀).card := by
    let ones : Finset (Assignment m) := Finset.univ.filter fun σ => affineParity m b σ = true
    have hsub : ones ⊆ C.cnfs.toFinset.biUnion satSet := by
      intro σ hσ
      have hf : C.eval σ = true := (hComp σ).trans (mem_filter.1 hσ).2
      rcases of_decide_eq_true hf with ⟨φ, hφ, hholds⟩
      exact mem_biUnion.2 ⟨φ, List.mem_toFinset.2 hφ, mem_satSet.2 hholds⟩
    calc fOnes (affineParity m b) = ones.card := rfl
      _ ≤ (C.cnfs.toFinset.biUnion satSet).card := card_le_card hsub
      _ ≤ ∑ φ ∈ C.cnfs.toFinset, (satSet φ).card := card_biUnion_le
      _ ≤ ∑ _φ ∈ C.cnfs.toFinset, (satSet φ₀).card := Finset.sum_le_sum hφ₀max
      _ = C.cnfs.toFinset.card * (satSet φ₀).card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ C.size * (satSet φ₀).card := Nat.mul_le_mul_right _ (List.toFinset_card_le C.cnfs)
  rw [fOnes_affineParity hm b] at hcov
  have h2m : 2 ^ m ≤ (2 * C.size) * (satSet φ₀).card := by
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
    rw [hpow, mul_assoc]
    exact Nat.mul_le_mul_left 2 hcov
  have hφ₀_in : φ₀ ∈ C.cnfs := List.mem_toFinset.1 hφ₀mem
  have hφ₀_cons : ∀ σ, cnfHolds σ φ₀ → affineParity m b σ = true := fun σ hσ => by
    rw [← hComp σ]; exact decide_eq_true ⟨φ₀, hφ₀_in, hσ⟩
  have hppz := hbound φ₀ (C.isKCNF φ₀ hφ₀_in) hφ₀_cons
  have hmul : 2 ^ (m * t) * 2 ^ m ≤ (2 * C.size) ^ t * 2 ^ (m * t) := by
    calc 2 ^ (m * t) * 2 ^ m = (2 ^ m) ^ t * 2 ^ m := by rw [← pow_mul]
      _ ≤ ((2 * C.size) * (satSet φ₀).card) ^ t * 2 ^ m :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2m t)
      _ = (2 * C.size) ^ t * ((satSet φ₀).card ^ t * 2 ^ m) := by rw [mul_pow]; ring
      _ ≤ (2 * C.size) ^ t * 2 ^ (m * t) := Nat.mul_le_mul_left _ hppz
  have hnat : 2 ^ m ≤ (2 * C.size) ^ t := by
    rw [mul_comm (2 ^ (m * t))] at hmul
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega : 0 < 2))
  have hreal : (2 : ℝ) ^ ((m : ℝ) / (t : ℝ)) ≤ 2 * (C.size : ℝ) := by
    have hR : (2 : ℝ) ^ m ≤ (2 * (C.size : ℝ)) ^ t := by exact_mod_cast hnat
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (by omega)
    have h1 := Real.rpow_le_rpow (by positivity) hR (by positivity : (0 : ℝ) ≤ (t : ℝ)⁻¹)
    rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (2 * (C.size : ℝ)),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity),
      mul_inv_cancel₀ ht_pos.ne', Real.rpow_one, ← div_eq_mul_inv] at h1
    exact h1
  exact ⟨hnat, hreal⟩

/-- Explicit `[FGT22-E4]` counterexample to the unguarded `s₃^t(XOR_m) ≥ 2 ^ (m / t)` bound at
`m = 2, t = 2`: `XOR₂` is computed by a single `2`-CNF (`size = 1 < 2 = 2 ^ (2 / 2)`), while the
repaired PPZ bound `2 * size ≥ 2 ^ (2 / 2)` is tight (`2 * 1 = 2`). -/
theorem fgt22_e4_xor2_counterexample :
    ∃ C : Sigma3kCircuit 2 2,
      C.Computes (affineParity 2 false) ∧
      C.size = 1 ∧
      C.size < 2 ^ (2 / 2) ∧
      2 ^ (2 / 2) ≤ 2 * C.size := by
  let φ : CNF 2 := {{⟨0, true⟩, ⟨1, true⟩}, {⟨0, false⟩, ⟨1, false⟩}}
  have h2 : IsKCNF 2 φ := by
    intro D hD
    simp only [φ, mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl <;> exact card_le_two
  let C : Sigma3kCircuit 2 2 := ⟨[φ], fun ψ hψ => (List.mem_singleton.1 hψ) ▸ h2⟩
  refine ⟨C, ?_, rfl, by simp [C, Sigma3kCircuit.size], by simp [C, Sigma3kCircuit.size]⟩
  intro σ
  have hcnf : cnfHolds σ φ ↔ (σ 0 = true ∨ σ 1 = true) ∧ (σ 0 = false ∨ σ 1 = false) := by
    simp only [cnfHolds, clauseHolds, φ, mem_insert, mem_singleton,
      forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left, exists_eq]
  have hpar : affineParity 2 false σ = decide (σ 0 ≠ σ 1) := by
    dsimp only [affineParity]
    have hcard : (Finset.univ.filter fun i : Fin 2 => σ i = true).card =
        (if σ 0 = true then 1 else 0) + (if σ 1 = true then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_two]
    rw [hcard]
    cases h0 : σ 0 <;> cases h1 : σ 1 <;> decide
  rw [hpar]
  dsimp only [Sigma3kCircuit.eval, C]
  simp only [List.mem_singleton, exists_eq_left, hcnf]
  cases h0 : σ 0 <;> cases h1 : σ 1 <;> decide

/-- Canonical representation of a degree-2 polynomial over `𝔽₂` in `n` variables:
`p(x) = const ⊕ (⨁_i lin_i x_i) ⊕ (⨁_{i < j} quad_{i, j} x_i x_j)`. -/
structure Deg2Poly (n : ℕ) where
  -- Constant term.
  const : Bool
  -- Linear coefficients.
  lin : Fin n → Bool
  -- Symmetric zero-diagonal quadratic coefficient matrix.
  quad : Fin n → Fin n → Bool
  -- Symmetry of quadratic coefficients.
  quad_symm : ∀ i j, quad i j = quad j i
  -- Zero diagonal (`x_i² = x_i` is absorbed into `lin`).
  quad_diag : ∀ i, quad i i = false

namespace Deg2Poly

/-- Evaluate a `Deg2Poly n` in `ZMod 2`. -/
def evalZ2 {n : ℕ} (p : Deg2Poly n) (x : Assignment n) : ZMod 2 :=
  (if p.const then 1 else 0) +
  (∑ i : Fin n, if p.lin i && x i then 1 else 0) +
  (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
    if p.quad i j && x i && x j then 1 else 0)

/-- Boolean evaluation `p(x) : Bool` of a degree-2 `𝔽₂`-polynomial. -/
def eval {n : ℕ} (p : Deg2Poly n) (x : Assignment n) : Bool :=
  decide (p.evalZ2 x = 1)

/-- Helper: every `c : ZMod 2` equals `0` or `1`. -/
private theorem zmod2_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Helper: `a + a = 0` in `ZMod 2`. -/
private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- Exact first-order discrete derivative of `p.evalZ2` upon flipping coordinate `k`:
`p(x^(k)) + p(x) = lin k + ∑_{j ≠ k} quad k j * x j` in `ZMod 2`. -/
theorem evalZ2_flip {n : ℕ} (p : Deg2Poly n) (x : Assignment n) (k : Fin n) :
    p.evalZ2 (Function.update x k (!x k)) + p.evalZ2 x =
      (if p.lin k then 1 else 0) + ∑ j : Fin n, if p.quad k j && x j then 1 else 0 := by
  let x' := Function.update x k (!x k)
  -- Linear term difference: only index `k` changes!
  have hlin : (∑ i : Fin n, if p.lin i && x' i then (1 : ZMod 2) else 0) +
      (∑ i : Fin n, if p.lin i && x i then (1 : ZMod 2) else 0) =
      if p.lin k then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin n,
        (if p.lin i && x' i then (1 : ZMod 2) else 0) + (if p.lin i && x i then 1 else 0) =
        if i = k then (if p.lin k then 1 else 0) else 0 := by
      intro i
      by_cases hik : i = k
      · subst hik
        simp only [x', Function.update_self, ↓reduceIte]
        cases p.lin i <;> cases x i <;> decide
      · simp only [x', Function.update_of_ne hik, hik, ↓reduceIte]
        exact zmod2_add_self _
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite_eq']
    simp
  -- Quadratic term difference: only pairs containing `k` change!
  have hquad :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
        if p.quad i j && x' i && x' j then (1 : ZMod 2) else 0) +
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
        if p.quad i j && x i && x j then (1 : ZMod 2) else 0) =
      ∑ j : Fin n, if p.quad k j && x j then (1 : ZMod 2) else 0 := by
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ i : Fin n,
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
          if p.quad i j && x' i && x' j then (1 : ZMod 2) else 0) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
          if p.quad i j && x i && x j then (1 : ZMod 2) else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
          if i = k then (if p.quad k j && x j then 1 else 0)
          else if j = k then (if p.quad k i && x i then 1 else 0)
          else 0 := by
      intro i
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i.val < j.val := (mem_filter.1 hj).2
      have hne_ij : i ≠ j := fun h => by subst h; omega
      by_cases hik : i = k
      · subst hik
        have hjk : j ≠ i := hne_ij.symm
        simp only [x', Function.update_self, Function.update_of_ne hjk, ↓reduceIte]
        cases p.quad i j <;> cases x i <;> cases x j <;> decide
      · by_cases hjk : j = k
        · subst hjk
          simp only [x', Function.update_of_ne hik, Function.update_self, hik, ↓reduceIte]
          rw [p.quad_symm i j]
          cases p.quad j i <;> cases x i <;> cases x j <;> decide
        · simp only [x', Function.update_of_ne hik, Function.update_of_ne hjk, hik, hjk, ↓reduceIte]
          exact zmod2_add_self _
    rw [Finset.sum_congr rfl fun i _ => hinner i]
    -- Split the `i = k` row (`j > k`) and the `j = k` column (`i < k`).
    have hsplit : ∀ i : Fin n,
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
          if i = k then (if p.quad k j && x j then (1 : ZMod 2) else 0)
          else if j = k then (if p.quad k i && x i then 1 else 0)
          else 0) =
        (if i = k then ∑ j ∈ Finset.univ.filter (fun j : Fin n => k.val < j.val),
            if p.quad k j && x j then 1 else 0 else 0) +
        (if i.val < k.val then if p.quad k i && x i then 1 else 0 else 0) := by
      intro i
      by_cases hik : i = k
      · subst hik; simp
      · simp only [hik, ↓reduceIte]
        rw [Finset.sum_ite_eq']
        simp [mem_filter]
    rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [mem_univ, ↓reduceIte]
    rw [← Finset.sum_filter (s := Finset.univ) (p := fun i : Fin n => i.val < k.val)
      (f := fun i : Fin n => if p.quad k i && x i then (1 : ZMod 2) else 0)]
    -- Combine `{j | k < j}` and `{i | i < k}` with the zero `j = k` diagonal term!
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin n => k.val < j.val)
        (Finset.univ.filter fun j : Fin n => j.val < k.val) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2; omega
    rw [← Finset.sum_union hdisj]
    have hunion : (Finset.univ.filter fun j : Fin n => k.val < j.val) ∪
        (Finset.univ.filter fun j : Fin n => j.val < k.val) = Finset.univ.erase k := by
      ext j
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
      constructor
      · rintro (h | h) <;> (intro hEq; subst hEq; omega)
      · intro hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact Or.inr hlt
        · exact Or.inl hgt
    rw [hunion, ← add_sum_erase (s := Finset.univ)
      (f := fun j : Fin n => if p.quad k j && x j then (1 : ZMod 2) else 0) (mem_univ k)]
    simp [p.quad_diag k]
  -- Combine constant + linear + quadratic sums.
  dsimp only [evalZ2]
  have hc : (if p.const then (1 : ZMod 2) else 0) + (if p.const then 1 else 0) = 0 :=
    zmod2_add_self _
  calc _ = ((if p.const then (1 : ZMod 2) else 0) + (if p.const then 1 else 0)) +
            ((∑ i : Fin n, if p.lin i && x' i then (1 : ZMod 2) else 0) +
              (∑ i : Fin n, if p.lin i && x i then 1 else 0)) +
            ((∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
                if p.quad i j && x' i && x' j then (1 : ZMod 2) else 0) +
              (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i.val < j.val),
                if p.quad i j && x i && x j then 1 else 0)) := by ring
    _ = 0 + (if p.lin k then 1 else 0) + ∑ j : Fin n, if p.quad k j && x j then 1 else 0 := by
          rw [hc, hlin, hquad]
    _ = _ := by ring

/-- Variable dependence predicate for a `Deg2Poly n`: `p` depends on variable `i` iff `i` has a
nonzero linear coefficient or participates in a nonzero quadratic monomial. -/
def DependsOn {n : ℕ} (p : Deg2Poly n) (i : Fin n) : Prop :=
  p.lin i = true ∨ ∃ j : Fin n, p.quad i j = true

/-- Semantic characterization: `p.DependsOn i` iff flipping `x_i` changes `p.eval x` on some
input `x`. -/
theorem dependsOn_iff_exists_flip {n : ℕ} (p : Deg2Poly n) (i : Fin n) :
    p.DependsOn i ↔ ∃ x : Assignment n, p.eval (Function.update x i (!x i)) ≠ p.eval x := by
  have hne_iff : ∀ x : Assignment n,
      p.eval (Function.update x i (!x i)) ≠ p.eval x ↔
        p.evalZ2 (Function.update x i (!x i)) + p.evalZ2 x = 1 := by
    intro x
    dsimp only [eval]
    rcases zmod2_zero_or_one (p.evalZ2 (Function.update x i (!x i))) with h1 | h1 <;>
      rcases zmod2_zero_or_one (p.evalZ2 x) with h2 | h2 <;>
      simp [h1, h2]
  constructor
  · intro hdep
    rcases hdep with hlin | ⟨j, hq⟩
    · refine ⟨fun _ => false, (hne_iff _).2 ?_⟩
      rw [p.evalZ2_flip]
      simp [hlin]
    · by_cases hlin : p.lin i = true
      · refine ⟨fun _ => false, (hne_iff _).2 ?_⟩
        rw [p.evalZ2_flip]
        simp [hlin]
      · have hlinf : p.lin i = false := Bool.eq_false_iff.2 hlin
        refine ⟨fun k => decide (k = j), (hne_iff _).2 ?_⟩
        rw [p.evalZ2_flip]
        simp only [hlinf, Bool.false_eq_true, ↓reduceIte, zero_add]
        have hterm : ∀ k : Fin n, (if p.quad i k && decide (k = j) then (1 : ZMod 2) else 0) =
            if k = j then 1 else 0 := by
          intro k
          by_cases hkj : k = j
          · subst hkj; simp [hq]
          · simp [hkj]
        rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_ite_eq']
        simp
  · rintro ⟨x, hne⟩
    have h1 := (hne_iff x).1 hne
    rw [p.evalZ2_flip] at h1
    by_contra hnot
    dsimp only [DependsOn] at hnot
    push Not at hnot
    have hlinf : p.lin i = false := Bool.eq_false_iff.2 hnot.1
    have hqf : ∀ j, p.quad i j = false := fun j => Bool.eq_false_iff.2 (hnot.2 j)
    simp [hlinf, hqf] at h1

/-- Non-degeneracy of a degree-2 polynomial: every variable `i : Fin n` is depended upon. -/
def NonDegenerate {n : ℕ} (p : Deg2Poly n) : Prop :=
  ∀ i : Fin n, p.DependsOn i

/-- Restricting a `Deg2Poly n` to an independent set `I` of its quadratic graph (with `ρ` fixed
outside `I`) yields an affine linear function whose `k`-th coefficient (`k ∈ I`) is
`lin k ⊕ ⨁_{w ∉ I} quad k w · ρ w`. -/
theorem eval_mergeAssign_indep {n m : ℕ} (p : Deg2Poly n) (I : Finset (Fin n))
    (e : Fin m ≃ {x // x ∈ I}) (hInd : ∀ i ∈ I, ∀ j ∈ I, p.quad i j = false)
    (ρ : Assignment n) :
    ∃ (b : Bool) (c : Fin m → Bool),
      (∀ j : Fin m, c j = decide (((if p.lin (e j).1 then (1 : ZMod 2) else 0) +
        ∑ w ∈ Finset.univ \ I, if p.quad (e j).1 w && ρ w then (1 : ZMod 2) else 0) = 1)) ∧
      (∀ τ : Assignment m,
        p.eval (mergeAssign I e ρ τ) =
          xor b (decide ((Finset.univ.filter fun j : Fin m => (c j && τ j) = true).card % 2 = 1))) := by
  let coeffZ2 : Fin m → ZMod 2 := fun j =>
    (if p.lin (e j).1 then 1 else 0) +
    ∑ w ∈ Finset.univ \ I, if p.quad (e j).1 w && ρ w then 1 else 0
  let c : Fin m → Bool := fun j => decide (coeffZ2 j = 1)
  let baseZ2 : ZMod 2 := p.evalZ2 (mergeAssign I e ρ (fun _ => false))
  let b : Bool := decide (baseZ2 = 1)
  refine ⟨b, c, fun _ => rfl, fun τ => ?_⟩
  -- Induct on the number of `true` entries of `τ` using `evalZ2_flip`!
  have hdiff : ∀ τ' : Assignment m,
      p.evalZ2 (mergeAssign I e ρ τ') =
        baseZ2 + ∑ j : Fin m, if c j && τ' j then (1 : ZMod 2) else 0 := by
    intro τ'
    suffices ∀ k : ℕ, ∀ σ : Assignment m,
        (Finset.univ.filter fun j : Fin m => σ j = true).card = k →
        p.evalZ2 (mergeAssign I e ρ σ) =
          baseZ2 + ∑ j : Fin m, if c j && σ j then (1 : ZMod 2) else 0 from
      this _ τ' rfl
    intro k
    induction k with
    | zero =>
      intro σ h0
      have hσf : σ = fun _ => false := by
        funext j
        have hnot : j ∉ Finset.univ.filter fun i : Fin m => σ i = true := by
          rw [card_eq_zero.1 h0]; exact notMem_empty j
        exact Bool.eq_false_iff.2 fun ht => hnot (mem_filter.2 ⟨mem_univ j, ht⟩)
      subst hσf; simp [baseZ2]
    | succ k ih =>
      intro σ hk
      obtain ⟨j0, hj0⟩ := card_pos.1 (by omega : 0 < (Finset.univ.filter fun j => σ j = true).card)
      have hσj0 : σ j0 = true := (mem_filter.1 hj0).2
      let σ' : Assignment m := Function.update σ j0 false
      have hσ'_card : (Finset.univ.filter fun j => σ' j = true).card = k := by
        have hEq : (Finset.univ.filter fun j => σ' j = true) =
            (Finset.univ.filter fun j => σ j = true).erase j0 := by
          ext j
          simp only [σ', mem_filter, mem_erase, mem_univ, true_and]
          by_cases hjj : j = j0
          · subst hjj; simp
          · simp [Function.update_of_ne hjj, hjj]
        rw [hEq, card_erase_of_mem hj0, hk]; simp
      have hmerge_flip : mergeAssign I e ρ σ =
          Function.update (mergeAssign I e ρ σ') (e j0).1 (!(mergeAssign I e ρ σ' (e j0).1)) := by
        funext i
        by_cases hi : i = (e j0).1
        · subst hi
          rw [Function.update_self, mergeAssign_apply_equiv, mergeAssign_apply_equiv]
          simp [σ', hσj0]
        · rw [Function.update_of_ne hi]
          by_cases hiI : i ∈ I
          · rw [mergeAssign_mem e ρ σ hiI, mergeAssign_mem e ρ σ' hiI]
            have hne : e.symm ⟨i, hiI⟩ ≠ j0 := fun h => hi (by
              have h1 : (⟨i, hiI⟩ : {x // x ∈ I}) = e j0 := (Equiv.symm_apply_eq e).1 h
              exact congrArg Subtype.val h1)
            simp [σ', Function.update_of_ne hne]
          · rw [mergeAssign_notMem e ρ σ hiI, mergeAssign_notMem e ρ σ' hiI]
      have hflip := p.evalZ2_flip (mergeAssign I e ρ σ') (e j0).1
      rw [← hmerge_flip] at hflip
      -- Every `w ∈ I` has `p.quad (e j0).1 w = false`, so the sum collapses to `Finset.univ \ I`!
      have hquad_coll : ∑ w : Fin n,
          (if p.quad (e j0).1 w && mergeAssign I e ρ σ' w then (1 : ZMod 2) else 0) =
          ∑ w ∈ Finset.univ \ I, if p.quad (e j0).1 w && ρ w then (1 : ZMod 2) else 0 := by
        rw [← Finset.sum_sdiff (subset_univ I)]
        have hI0 : ∑ w ∈ I, (if p.quad (e j0).1 w && mergeAssign I e ρ σ' w then (1 : ZMod 2) else 0) = 0 := by
          refine Finset.sum_eq_zero fun w hw => by simp [hInd (e j0).1 (e j0).2 w hw]
        rw [hI0, add_zero]
        refine Finset.sum_congr rfl fun w hw => by
          rw [mergeAssign_notMem e ρ σ' (mem_sdiff.1 hw).2]
      rw [hquad_coll] at hflip
      have hcoeff : (if c j0 then (1 : ZMod 2) else 0) = coeffZ2 j0 := by
        dsimp only [c]
        rcases zmod2_zero_or_one (coeffZ2 j0) with h | h <;> simp [h]
      have hsum_step : (∑ j : Fin m, if c j && σ j then (1 : ZMod 2) else 0) =
          (∑ j : Fin m, if c j && σ' j then (1 : ZMod 2) else 0) +
            if c j0 then (1 : ZMod 2) else 0 := by
        rw [← add_sum_erase _ _ (mem_univ j0)]
        conv_rhs => rw [← add_sum_erase _ _ (mem_univ j0)]
        have hrest : ∑ j ∈ Finset.univ.erase j0, (if c j && σ j then (1 : ZMod 2) else 0) =
            ∑ j ∈ Finset.univ.erase j0, (if c j && σ' j then (1 : ZMod 2) else 0) :=
          Finset.sum_congr rfl fun j hj => by simp [σ', Function.update_of_ne (mem_erase.1 hj).1]
        rw [hrest]; simp [σ', hσj0]; ring
      have hih := ih σ' hσ'_card
      have h2zero : p.evalZ2 (mergeAssign I e ρ σ') + p.evalZ2 (mergeAssign I e ρ σ') = 0 :=
        zmod2_add_self _
      calc p.evalZ2 (mergeAssign I e ρ σ)
          = (p.evalZ2 (mergeAssign I e ρ σ) + p.evalZ2 (mergeAssign I e ρ σ')) +
              p.evalZ2 (mergeAssign I e ρ σ') := by rw [add_assoc, h2zero, add_zero]
        _ = coeffZ2 j0 + p.evalZ2 (mergeAssign I e ρ σ') := by rw [hflip]
        _ = (if c j0 then 1 else 0) + (baseZ2 + ∑ j : Fin m, if c j && σ' j then 1 else 0) := by
              rw [hcoeff, hih]
        _ = baseZ2 + ((∑ j : Fin m, if c j && σ' j then 1 else 0) + if c j0 then 1 else 0) := by
              ring
        _ = baseZ2 + ∑ j : Fin m, if c j && σ j then 1 else 0 := by rw [← hsum_step]
  -- Convert `ZMod 2` identity `evalZ2 = baseZ2 + sum` into `Bool` identity `xor b (card % 2 = 1)`.
  have hsum_card : (∑ j : Fin m, if c j && τ j then (1 : ZMod 2) else 0) =
      (((Finset.univ.filter fun j : Fin m => (c j && τ j) = true).card % 2 : ℕ) : ZMod 2) := by
    have h1 : (∑ j : Fin m, if c j && τ j then (1 : ZMod 2) else 0) =
        ((Finset.univ.filter fun j : Fin m => (c j && τ j) = true).card : ZMod 2) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => by cases h : c j && τ j <;> simp [h]
    rw [h1]
    set s := (Finset.univ.filter fun j : Fin m => (c j && τ j) = true).card
    conv_lhs => rw [← Nat.div_add_mod s 2]
    push_cast
    have h2z : (2 : ZMod 2) = 0 := by decide
    rw [h2z, zero_mul, zero_add]
  dsimp only [eval, b]
  rw [hdiff τ, hsum_card]
  rcases zmod2_zero_or_one baseZ2 with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one (Finset.univ.filter fun j : Fin m => (c j && τ j) = true).card
      with hs | hs <;>
    (rw [hb, hs]; decide)

end Deg2Poly

/-- **Repaired Lemma 25 (`[FGT22-E4]`):**
Let `p : Deg2Poly n`, `I` a nonempty independent set of `p`'s quadratic graph on which `p`
depends (`∀ i ∈ I, p.DependsOn i`), and `C : Sigma3kCircuit n t` (`1 ≤ t`) computing `p.eval`.
Then `2 ^ I.card ≤ (2 * C.size) ^ (2 * t)` (equivalently `2 * C.size ≥ 2 ^ (|I| / (2 * t))`). -/
theorem fgt22_lemma25_deg2_indep_set_lb {n t : ℕ} (ht : 1 ≤ t) {p : Deg2Poly n}
    {I : Finset (Fin n)} (hIne : I.Nonempty)
    (hDep : ∀ i ∈ I, p.DependsOn i)
    (hInd : ∀ i ∈ I, ∀ j ∈ I, p.quad i j = false)
    (C : Sigma3kCircuit n t) (hComp : C.Computes p.eval) :
    2 ^ I.card ≤ (2 * C.size) ^ (2 * t) ∧
    (2 : ℝ) ^ ((I.card : ℝ) / (2 * (t : ℝ))) ≤ 2 * (C.size : ℝ) := by
  let J : Finset (Fin n) := Finset.univ \ I
  let e : Fin I.card ≃ {x // x ∈ I} := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  -- For each `r : J → Bool`, define the induced linear coefficient on `j : Fin I.card`.
  let coeff (r : J → Bool) (j : Fin I.card) : ZMod 2 :=
    (if p.lin (e j).1 then 1 else 0) +
    ∑ w ∈ J, if p.quad (e j).1 w && (if hw : w ∈ J then r ⟨w, hw⟩ else false) then 1 else 0
  -- For each `j : Fin I.card`, at least half of all `r : J → Bool` make `coeff r j = 1`!
  have hhalf : ∀ j : Fin I.card,
      Fintype.card (J → Bool) ≤
        2 * (Finset.univ.filter fun r : J → Bool => coeff r j = 1).card := by
    intro j
    by_cases hq : ∃ w ∈ J, p.quad (e j).1 w = true
    · rcases hq with ⟨w0, hw0J, hqw0⟩
      -- Flipping `r ⟨w0, hw0J⟩` flips `coeff r j`, giving a 1-1 bijection between `= 1` and `≠ 1`!
      let flip (r : J → Bool) : J → Bool := Function.update r ⟨w0, hw0J⟩ (!r ⟨w0, hw0J⟩)
      have hflip_coeff : ∀ r : J → Bool, coeff (flip r) j + coeff r j = 1 := by
        intro r
        dsimp only [coeff]
        have hlin2 : (if p.lin (e j).1 then (1 : ZMod 2) else 0) +
            (if p.lin (e j).1 then 1 else 0) = 0 := by cases p.lin (e j).1 <;> decide
        have hsum2 : (∑ w ∈ J, if p.quad (e j).1 w &&
              (if hw : w ∈ J then flip r ⟨w, hw⟩ else false) then (1 : ZMod 2) else 0) +
            (∑ w ∈ J, if p.quad (e j).1 w &&
              (if hw : w ∈ J then r ⟨w, hw⟩ else false) then (1 : ZMod 2) else 0) = 1 := by
          rw [← Finset.sum_add_distrib]
          have hterm : ∀ w ∈ J,
              (if p.quad (e j).1 w && (if hw : w ∈ J then flip r ⟨w, hw⟩ else false)
                then (1 : ZMod 2) else 0) +
              (if p.quad (e j).1 w && (if hw : w ∈ J then r ⟨w, hw⟩ else false)
                then (1 : ZMod 2) else 0) =
              if w = w0 then 1 else 0 := by
            intro w hw
            simp only [hw, ↓reduceDIte]
            by_cases hww : w = w0
            · subst hww
              simp only [flip, Function.update_self, hqw0, Bool.true_and, ↓reduceIte]
              cases r ⟨w, hw⟩ <;> decide
            · have hne : (⟨w, hw⟩ : {x // x ∈ J}) ≠ ⟨w0, hw0J⟩ := fun h => hww (congrArg Subtype.val h)
              simp only [flip, Function.update_of_ne hne, hww, ↓reduceIte]
              cases p.quad (e j).1 w && r ⟨w, hw⟩ <;> decide
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          simp [hw0J]
        calc _ = ((if p.lin (e j).1 then (1 : ZMod 2) else 0) + (if p.lin (e j).1 then 1 else 0)) +
              ((∑ w ∈ J, if p.quad (e j).1 w &&
                  (if hw : w ∈ J then flip r ⟨w, hw⟩ else false) then (1 : ZMod 2) else 0) +
               (∑ w ∈ J, if p.quad (e j).1 w &&
                  (if hw : w ∈ J then r ⟨w, hw⟩ else false) then (1 : ZMod 2) else 0)) := by ring
          _ = 0 + 1 := by rw [hlin2, hsum2]
          _ = 1 := zero_add 1
      let ones := Finset.univ.filter fun r : J → Bool => coeff r j = 1
      let zeros := Finset.univ.filter fun r : J → Bool => coeff r j = 0
      have hbij : ones.card = zeros.card := by
        apply Finset.card_bij (fun r _ => flip r)
        · intro r hr
          refine mem_filter.2 ⟨mem_univ _, ?_⟩
          have h1 := (mem_filter.1 hr).2
          have hf := hflip_coeff r
          rw [h1] at hf
          rcases Deg2Poly.zmod2_zero_or_one (coeff (flip r) j) with h | h
          · exact h
          · rw [h] at hf; exfalso; exact absurd hf (by decide)
        · intro r₁ _ r₂ _ hEq
          funext w
          by_cases hww : w = ⟨w0, hw0J⟩
          · subst hww
            have h := congrFun hEq ⟨w0, hw0J⟩
            simp only [flip, Function.update_self] at h
            exact Bool.not_inj h
          · have h := congrFun hEq w
            simpa [flip, Function.update_of_ne hww] using h
        · intro r hr
          refine ⟨flip r, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
          · have h0 := (mem_filter.1 hr).2
            have hf := hflip_coeff r
            rw [h0, add_zero] at hf
            exact hf
          · funext w
            by_cases hww : w = ⟨w0, hw0J⟩
            · subst hww; simp [flip]
            · simp [flip, Function.update_of_ne hww]
      have hpart : ones.card + zeros.card = Fintype.card (J → Bool) := by
        have hunion : ones ∪ zeros = Finset.univ := by
          ext r; simp only [ones, zeros, mem_union, mem_filter, mem_univ, true_and, iff_true]
          rcases Deg2Poly.zmod2_zero_or_one (coeff r j) with h | h <;> simp [h]
        have hdisj : Disjoint ones zeros := by
          rw [Finset.disjoint_left]; intro r h1 h2
          have h1' := (mem_filter.1 h1).2; have h2' := (mem_filter.1 h2).2
          rw [h1'] at h2'; exact absurd h2' (by decide)
        rw [← card_union_of_disjoint hdisj, hunion, card_univ]
      change Fintype.card (J → Bool) ≤ 2 * ones.card
      omega
    · -- No `w ∈ J` has `quad (e j).1 w = true`; combined with `hInd` and `hDep`, `lin (e j).1 = true`!
      push Not at hq
      have hlin : p.lin (e j).1 = true := by
        rcases hDep (e j).1 (e j).2 with hl | ⟨w, hqw⟩
        · exact hl
        · by_cases hwI : w ∈ I
          · rw [hInd (e j).1 (e j).2 w hwI] at hqw; exact absurd hqw (by decide)
          · exact absurd hqw (hq w (mem_sdiff.2 ⟨mem_univ w, hwI⟩))
      have hall1 : ∀ r : J → Bool, coeff r j = 1 := by
        intro r
        dsimp only [coeff]
        have hsum0 : ∑ w ∈ J, (if p.quad (e j).1 w &&
            (if hw : w ∈ J then r ⟨w, hw⟩ else false) then (1 : ZMod 2) else 0) = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          have hqf : p.quad (e j).1 w = false := Bool.eq_false_iff.2 (hq w hw)
          simp [hqf]
        rw [hsum0]; simp [hlin]
      have hfilt : (Finset.univ.filter fun r : J → Bool => coeff r j = 1) = Finset.univ := by
        ext r; simp [hall1 r]
      rw [hfilt, card_univ]
      omega
  -- Pigeonhole over `r : J → Bool` yields `r₀` with `I.card ≤ 2 * #{j | coeff r₀ j = 1}`.
  have hsum_ge : I.card * Fintype.card (J → Bool) ≤
      2 * ∑ r : J → Bool, (Finset.univ.filter fun j : Fin I.card => coeff r j = 1).card := by
    have hswap : ∑ r : J → Bool, (Finset.univ.filter fun j : Fin I.card => coeff r j = 1).card =
        ∑ j : Fin I.card, (Finset.univ.filter fun r : J → Bool => coeff r j = 1).card := by
      calc ∑ r : J → Bool, (Finset.univ.filter fun j : Fin I.card => coeff r j = 1).card
          = ∑ r : J → Bool, ∑ j : Fin I.card, if coeff r j = 1 then 1 else 0 :=
            Finset.sum_congr rfl fun r _ => by rw [Finset.card_filter]
        _ = ∑ j : Fin I.card, ∑ r : J → Bool, if coeff r j = 1 then 1 else 0 := Finset.sum_comm
        _ = ∑ j : Fin I.card, (Finset.univ.filter fun r : J → Bool => coeff r j = 1).card :=
            Finset.sum_congr rfl fun j _ => by rw [Finset.card_filter]
    rw [hswap, Finset.mul_sum]
    calc I.card * Fintype.card (J → Bool)
        = ∑ _j : Fin I.card, Fintype.card (J → Bool) := by
          rw [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ j : Fin I.card, 2 * (Finset.univ.filter fun r : J → Bool => coeff r j = 1).card :=
          Finset.sum_le_sum fun j _ => hhalf j
  obtain ⟨r₀, _, hr₀max⟩ := Finset.univ.exists_max_image
    (fun r : J → Bool => (Finset.univ.filter fun j : Fin I.card => coeff r j = 1).card)
    ⟨fun _ => false, mem_univ _⟩
  let S : Finset (Fin I.card) := Finset.univ.filter fun j => coeff r₀ j = 1
  have h2S : I.card ≤ 2 * S.card := by
    have hle : I.card * Fintype.card (J → Bool) ≤ (2 * S.card) * Fintype.card (J → Bool) := by
      calc I.card * Fintype.card (J → Bool)
          ≤ 2 * ∑ r : J → Bool, (Finset.univ.filter fun j : Fin I.card => coeff r j = 1).card :=
            hsum_ge
        _ ≤ 2 * ∑ _r : J → Bool, S.card := Nat.mul_le_mul_left 2 (Finset.sum_le_sum hr₀max)
        _ = (2 * S.card) * Fintype.card (J → Bool) := by
            rw [Finset.sum_const, card_univ, smul_eq_mul]; ring
    exact Nat.le_of_mul_le_mul_right hle Fintype.card_pos
  have hSpos : 1 ≤ S.card := by
    have hIpos : 1 ≤ I.card := card_pos.2 hIne
    omega
  -- Restrict `p` and `C` to the active subset `Iact ⊆ I` of size `S.card`,
  -- fixing `J` to `r₀` and `I \ Iact` to `false`.
  let ρ : Assignment n := fun i => if hi : i ∈ J then r₀ ⟨i, hi⟩ else false
  obtain ⟨b, c, hc_spec, heval_eq⟩ := p.eval_mergeAssign_indep I e hInd ρ
  have hc_iff : ∀ j : Fin I.card, c j = true ↔ j ∈ S := by
    intro j
    rw [hc_spec j, decide_eq_true_eq]
    simp only [S, mem_filter, mem_univ, true_and, coeff]
    rfl
  let Iact : Finset (Fin n) := S.image fun j => (e j).1
  have hIact_sub : Iact ⊆ I := fun x hx => by
    rcases mem_image.1 hx with ⟨j, _, rfl⟩; exact (e j).2
  have hIact_card : Iact.card = S.card := by
    rw [card_image_of_injective _ fun j₁ j₂ h => e.injective (Subtype.ext h)]
  let eAct : Fin S.card ≃ {x // x ∈ Iact} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIact_card])).symm
  let C' : Sigma3kCircuit S.card t := C.restrict Iact eAct ρ
  have hC'_comp : C'.Computes (affineParity S.card b) := by
    intro τ
    rw [Sigma3kCircuit.eval_restrict, hComp]
    -- Show `mergeAssign Iact eAct ρ τ = mergeAssign I e ρ τ_ext` where `τ_ext` pads `I \ Iact` with `false`.
    let τext : Assignment I.card := fun j =>
      if hj : (e j).1 ∈ Iact then τ (eAct.symm ⟨(e j).1, hj⟩) else false
    have hmerge_eq : mergeAssign Iact eAct ρ τ = mergeAssign I e ρ τext := by
      funext i
      by_cases hiA : i ∈ Iact
      · have hiI : i ∈ I := hIact_sub hiA
        rw [mergeAssign_mem eAct ρ τ hiA, mergeAssign_mem e ρ τext hiI]
        dsimp only [τext]
        have h1 : (e (e.symm ⟨i, hiI⟩)).1 = i := by simp
        simp only [h1, hiA, ↓reduceDIte]
      · rw [mergeAssign_notMem eAct ρ τ hiA]
        by_cases hiI : i ∈ I
        · rw [mergeAssign_mem e ρ τext hiI]
          have hiNotJ : i ∉ J := fun h => (mem_sdiff.1 h).2 hiI
          simp only [ρ, hiNotJ, ↓reduceDIte, τext]
          have h1 : (e (e.symm ⟨i, hiI⟩)).1 = i := by simp
          simp only [h1, hiA, ↓reduceDIte]
        · rw [mergeAssign_notMem e ρ τext hiI]
    rw [hmerge_eq, heval_eq τext]
    congr 1
    -- Biject `{j : Fin I.card | c j && τext j = true}` with `{k : Fin S.card | τ k = true}`!
    have hcard_eq : (Finset.univ.filter fun j : Fin I.card => (c j && τext j) = true).card =
        (Finset.univ.filter fun k : Fin S.card => τ k = true).card := by
      apply Finset.card_bij (fun j hj =>
        eAct.symm ⟨(e j).1, mem_image.2 ⟨j, (hc_iff j).1 ((Bool.and_eq_true_iff.1 (mem_filter.1 hj).2).1), rfl⟩⟩)
      · intro j hj
        have hct := Bool.and_eq_true_iff.1 (mem_filter.1 hj).2
        have hjS : j ∈ S := (hc_iff j).1 hct.1
        have hjA : (e j).1 ∈ Iact := mem_image.2 ⟨j, hjS, rfl⟩
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have hτe := hct.2
        simp only [τext, hjA, ↓reduceDIte] at hτe
        exact hτe
      · intro j₁ _ j₂ _ hEq
        have h1 : (⟨(e j₁).1, _⟩ : {x // x ∈ Iact}) = ⟨(e j₂).1, _⟩ := eAct.symm.injective hEq
        exact e.injective (Subtype.ext (congrArg (Subtype.val : {x // x ∈ Iact} → Fin n) h1))
      · intro k hk
        have hkm : (eAct k).1 ∈ Iact := (eAct k).2
        rcases mem_image.1 hkm with ⟨j, hjS, hjEq⟩
        have hcj : c j = true := (hc_iff j).2 hjS
        have hjA : (e j).1 ∈ Iact := hjEq.symm ▸ hkm
        have hsym : eAct.symm ⟨(e j).1, hjA⟩ = k := by
          have hsub : (⟨(e j).1, hjA⟩ : {x // x ∈ Iact}) = eAct k := Subtype.ext hjEq
          rw [hsub, Equiv.symm_apply_apply]
        refine ⟨j, mem_filter.2 ⟨mem_univ j, ?_⟩, hsym⟩
        simp only [hcj, Bool.true_and, τext, hjA, ↓reduceDIte, hsym]
        exact (mem_filter.1 hk).2
    rw [hcard_eq]
  have hppz := (ppz_sigma3t_affineParity_lb hSpos ht b C' hC'_comp).1
  rw [Sigma3kCircuit.size_restrict] at hppz
  have hnat : 2 ^ I.card ≤ (2 * C.size) ^ (2 * t) := by
    calc 2 ^ I.card ≤ 2 ^ (2 * S.card) := Nat.pow_le_pow_right (by omega) h2S
      _ = (2 ^ S.card) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ ((2 * C.size) ^ t) ^ 2 := Nat.pow_le_pow_left hppz 2
      _ = (2 * C.size) ^ (2 * t) := by rw [← pow_mul, mul_comm t 2]
  have hreal : (2 : ℝ) ^ ((I.card : ℝ) / (2 * (t : ℝ))) ≤ 2 * (C.size : ℝ) := by
    have hR : (2 : ℝ) ^ I.card ≤ (2 * (C.size : ℝ)) ^ (2 * t) := by exact_mod_cast hnat
    have h2t_pos : (0 : ℝ) < (2 * (t : ℝ)) := by positivity
    have h1 := Real.rpow_le_rpow (by positivity) hR (by positivity : (0 : ℝ) ≤ (2 * (t : ℝ))⁻¹)
    rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (2 * (C.size : ℝ)),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity)] at h1
    have hcast : ((2 * t : ℕ) : ℝ) = 2 * (t : ℝ) := by push_cast; rfl
    rw [hcast, mul_inv_cancel₀ h2t_pos.ne', Real.rpow_one, ← div_eq_mul_inv] at h1
    exact h1
  exact ⟨hnat, hreal⟩

/-- **Inlined Degree-2 `𝔽₂` Schwartz–Zippel Lemma (`fgt22_deg2_schwartz_zippel`):**
Every degree-2 `𝔽₂`-polynomial `p : Deg2Poly n` that is not identically `false` satisfies
`2 ^ n ≤ 4 * fOnes p.eval`. -/
theorem fgt22_deg2_schwartz_zippel :
    ∀ (n : ℕ) (p : Deg2Poly n), (∃ x : Assignment n, p.eval x = true) →
      2 ^ n ≤ 4 * fOnes p.eval := by
  intro n
  induction n with
  | zero =>
    intro p ⟨x, hx⟩
    have hpos : 1 ≤ fOnes p.eval := card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ x, hx⟩⟩
    omega
  | succ n ih =>
    intro p ⟨x0, hx0⟩
    -- Split variable `0` (`Fin.cons`) from the remaining `n` variables `y : Assignment n`.
    let q : Deg2Poly n :=
      { const := p.const
        lin := fun i => p.lin i.succ
        quad := fun i j => p.quad i.succ j.succ
        quad_symm := fun i j => p.quad_symm i.succ j.succ
        quad_diag := fun i => p.quad_diag i.succ }
    -- `p(false, y) = q(y)` and `p(true, y) + p(false, y) = lin 0 + ∑_j quad 0 (j+1) * y_j`!
    have hcons_false : ∀ y : Assignment n, p.evalZ2 (Fin.cons false y) = q.evalZ2 y := by
      intro y
      dsimp only [Deg2Poly.evalZ2, q]
      congr 1
      · congr 1
        rw [Fin.sum_univ_succ]
        simp
      · rw [Fin.sum_univ_succ]
        have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => (0 : Fin (n + 1)).val < j.val),
            (if p.quad 0 j && (Fin.cons false y : Assignment (n + 1)) 0 &&
              (Fin.cons false y : Assignment (n + 1)) j then (1 : ZMod 2) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun i _ => ?_
        symm
        apply Finset.sum_bij (fun j _ => j.succ)
        · intro j hj
          exact mem_filter.2 ⟨mem_univ _, Nat.succ_lt_succ (mem_filter.1 hj).2⟩
        · intro j₁ _ j₂ _ h; exact Fin.succ_injective _ h
        · intro j hj
          have hjgt := (mem_filter.1 hj).2
          simp only [Fin.val_succ] at hjgt
          have hjpos : 0 < j.val := by omega
          refine ⟨⟨j.val - 1, by omega⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, Fin.ext (by dsimp; omega)⟩
          dsimp; omega
        · intro j _; simp
    let L (y : Assignment n) : ZMod 2 :=
      (if p.lin 0 then 1 else 0) + ∑ j : Fin n, if p.quad 0 j.succ && y j then 1 else 0
    have hcons_diff : ∀ y : Assignment n,
        p.evalZ2 (Fin.cons true y) + p.evalZ2 (Fin.cons false y) = L y := by
      intro y
      have hupd : Function.update (Fin.cons (α := fun _ => Bool) false y) (0 : Fin (n + 1))
          (!(Fin.cons (α := fun _ => Bool) false y 0)) = Fin.cons (α := fun _ => Bool) true y := by
        funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      have hflip := p.evalZ2_flip (Fin.cons false y) 0
      rw [hupd] at hflip
      rw [hflip]
      dsimp only [L]
      congr 1
      rw [Fin.sum_univ_succ]
      simp [p.quad_diag 0]
    -- Count `fOnes p.eval` by summing over `y : Assignment n` and `b ∈ {false, true}`.
    have hones_split : fOnes p.eval =
        (Finset.univ.filter fun y : Assignment n => p.eval (Fin.cons false y) = true).card +
        (Finset.univ.filter fun y : Assignment n => p.eval (Fin.cons true y) = true).card := by
      let S0 := (Finset.univ.filter fun σ : Assignment (n + 1) => p.eval σ = true ∧ σ 0 = false)
      let S1 := (Finset.univ.filter fun σ : Assignment (n + 1) => p.eval σ = true ∧ σ 0 = true)
      have hpart : (Finset.univ.filter fun σ : Assignment (n + 1) => p.eval σ = true) = S0 ∪ S1 := by
        ext σ; simp only [S0, S1, mem_union, mem_filter, mem_univ, true_and]
        cases σ 0 <;> simp
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro σ h1 h2
        have h1' := (mem_filter.1 h1).2.2; have h2' := (mem_filter.1 h2).2.2
        rw [h1'] at h2'; exact Bool.false_ne_true h2'
      have hb0 : S0.card = (Finset.univ.filter fun y : Assignment n => p.eval (Fin.cons false y) = true).card := by
        apply Finset.card_bij (fun σ _ => fun i : Fin n => σ i.succ)
        · intro σ hσ
          have hEq : Fin.cons false (fun i : Fin n => σ i.succ) = σ := by
            funext i; refine Fin.cases ?_ (fun j => ?_) i
            · exact (mem_filter.1 hσ).2.2.symm
            · rfl
          exact mem_filter.2 ⟨mem_univ _, hEq.symm ▸ (mem_filter.1 hσ).2.1⟩
        · intro σ₁ h₁ σ₂ h₂ hEq
          funext i; refine Fin.cases ?_ (fun j => congrFun hEq j) i
          exact ((mem_filter.1 h₁).2.2).trans ((mem_filter.1 h₂).2.2).symm
        · intro y hy
          exact ⟨Fin.cons false y, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2, rfl⟩,
            funext fun j => rfl⟩
      have hb1 : S1.card = (Finset.univ.filter fun y : Assignment n => p.eval (Fin.cons true y) = true).card := by
        apply Finset.card_bij (fun σ _ => fun i : Fin n => σ i.succ)
        · intro σ hσ
          have hEq : Fin.cons true (fun i : Fin n => σ i.succ) = σ := by
            funext i; refine Fin.cases ?_ (fun j => ?_) i
            · exact (mem_filter.1 hσ).2.2.symm
            · rfl
          exact mem_filter.2 ⟨mem_univ _, hEq.symm ▸ (mem_filter.1 hσ).2.1⟩
        · intro σ₁ h₁ σ₂ h₂ hEq
          funext i; refine Fin.cases ?_ (fun j => congrFun hEq j) i
          exact ((mem_filter.1 h₁).2.2).trans ((mem_filter.1 h₂).2.2).symm
        · intro y hy
          exact ⟨Fin.cons true y, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2, rfl⟩,
            funext fun j => rfl⟩
      change (Finset.univ.filter fun σ : Assignment (n + 1) => p.eval σ = true).card = _
      rw [hpart, card_union_of_disjoint hdisj, hb0, hb1]
    -- Every `y` with `L y = 1` contributes at least `1` to `fOnes p.eval`!
    have hL_hits : (Finset.univ.filter fun y : Assignment n => L y = 1).card ≤ fOnes p.eval := by
      rw [hones_split]
      have hsub : (Finset.univ.filter fun y : Assignment n => L y = 1) ⊆
          (Finset.univ.filter fun y : Assignment n => p.eval (Fin.cons false y) = true) ∪
          (Finset.univ.filter fun y : Assignment n => p.eval (Fin.cons true y) = true) := by
        intro y hy
        have hLy : L y = 1 := (mem_filter.1 hy).2
        rw [← hcons_diff y] at hLy
        simp only [mem_union, mem_filter, mem_univ, true_and, Deg2Poly.eval, decide_eq_true_eq]
        rcases Deg2Poly.zmod2_zero_or_one (p.evalZ2 (Fin.cons true y)) with h1 | h1 <;>
          rcases Deg2Poly.zmod2_zero_or_one (p.evalZ2 (Fin.cons false y)) with h2 | h2
        · rw [h1, h2] at hLy; exfalso; exact absurd hLy (by decide)
        · exact Or.inl h2
        · exact Or.inr h1
        · rw [h1, h2] at hLy; exfalso; exact absurd hLy (by decide)
      exact (card_le_card hsub).trans (card_union_le _ _)
    -- Case split on `L`: depends on some `y_j`, constant `1`, or constant `0`.
    by_cases hq : ∃ j : Fin n, p.quad 0 j.succ = true
    · rcases hq with ⟨j0, hqj0⟩
      -- Flipping `y j0` flips `L y`, so `2 * #{y | L y = 1} = 2 ^ n`!
      let onesL := Finset.univ.filter fun y : Assignment n => L y = 1
      let zerosL := Finset.univ.filter fun y : Assignment n => L y = 0
      have hflipL : ∀ y : Assignment n, L (Function.update y j0 (!y j0)) + L y = 1 := by
        intro y
        dsimp only [L]
        have hlin2 : (if p.lin 0 then (1 : ZMod 2) else 0) + (if p.lin 0 then 1 else 0) = 0 := by
          cases p.lin 0 <;> decide
        have hsum2 : (∑ j : Fin n, if p.quad 0 j.succ && Function.update y j0 (!y j0) j
              then (1 : ZMod 2) else 0) +
            (∑ j : Fin n, if p.quad 0 j.succ && y j then (1 : ZMod 2) else 0) = 1 := by
          rw [← Finset.sum_add_distrib]
          have hterm : ∀ j : Fin n,
              (if p.quad 0 j.succ && Function.update y j0 (!y j0) j then (1 : ZMod 2) else 0) +
              (if p.quad 0 j.succ && y j then (1 : ZMod 2) else 0) =
              if j = j0 then 1 else 0 := by
            intro j
            by_cases hjj : j = j0
            · subst hjj; simp only [Function.update_self, hqj0, Bool.true_and, ↓reduceIte]
              cases y j <;> decide
            · simp only [Function.update_of_ne hjj, hjj, ↓reduceIte]
              cases p.quad 0 j.succ && y j <;> decide
          rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_ite_eq']
          simp
        calc _ = ((if p.lin 0 then (1 : ZMod 2) else 0) + (if p.lin 0 then 1 else 0)) +
              ((∑ j : Fin n, if p.quad 0 j.succ && Function.update y j0 (!y j0) j
                  then (1 : ZMod 2) else 0) +
               (∑ j : Fin n, if p.quad 0 j.succ && y j then (1 : ZMod 2) else 0)) := by ring
          _ = 0 + 1 := by rw [hlin2, hsum2]
          _ = 1 := zero_add 1
      have hbij : onesL.card = zerosL.card := by
        apply Finset.card_bij (fun y _ => Function.update y j0 (!y j0))
        · intro y hy
          refine mem_filter.2 ⟨mem_univ _, ?_⟩
          have hf := hflipL y
          rw [(mem_filter.1 hy).2] at hf
          rcases Deg2Poly.zmod2_zero_or_one (L (Function.update y j0 (!y j0))) with h | h
          · exact h
          · rw [h] at hf; exfalso; exact absurd hf (by decide)
        · intro y₁ _ y₂ _ hEq
          funext j
          by_cases hjj : j = j0
          · have h := congrFun hEq j
            rw [hjj] at h ⊢
            simp only [Function.update_self] at h
            exact Bool.not_inj h
          · have h := congrFun hEq j; simpa [Function.update_of_ne hjj] using h
        · intro y hy
          refine ⟨Function.update y j0 (!y j0), mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
          · have hf := hflipL y; rw [(mem_filter.1 hy).2, add_zero] at hf; exact hf
          · funext j; by_cases hjj : j = j0
            · subst hjj; simp
            · simp [Function.update_of_ne hjj]
      have hpart : onesL.card + zerosL.card = 2 ^ n := by
        have hunion : onesL ∪ zerosL = Finset.univ := by
          ext y; simp only [onesL, zerosL, mem_union, mem_filter, mem_univ, true_and, iff_true]
          rcases Deg2Poly.zmod2_zero_or_one (L y) with h | h <;> simp [h]
        have hdisj : Disjoint onesL zerosL := by
          rw [Finset.disjoint_left]; intro y h1 h2
          have h1' := (mem_filter.1 h1).2; have h2' := (mem_filter.1 h2).2
          rw [h1'] at h2'; exact absurd h2' (by decide)
        rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
      rw [pow_succ]
      have hLle : onesL.card ≤ fOnes p.eval := hL_hits
      omega
    · push Not at hq
      have hqf : ∀ j : Fin n, p.quad 0 j.succ = false := fun j => Bool.eq_false_iff.2 (hq j)
      by_cases hlin0 : p.lin 0 = true
      · have hL1 : ∀ y : Assignment n, L y = 1 := fun y => by simp [L, hlin0, hqf]
        have hfilt : (Finset.univ.filter fun y : Assignment n => L y = 1) = Finset.univ := by
          ext y; simp [hL1 y]
        rw [hfilt, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hL_hits
        rw [pow_succ]; omega
      · have hlin0f : p.lin 0 = false := Bool.eq_false_iff.2 hlin0
        have hL0 : ∀ y : Assignment n, L y = 0 := fun y => by simp [L, hlin0f, hqf]
        -- `p(true, y) = p(false, y) = q(y)` for every `y`, so `fOnes p = 2 * fOnes q`!
        have heq_y : ∀ y : Assignment n, p.eval (Fin.cons true y) = q.eval y ∧
            p.eval (Fin.cons false y) = q.eval y := by
          intro y
          have h0 := hcons_false y
          have hd := hcons_diff y
          rw [hL0 y, h0] at hd
          have h1 : p.evalZ2 (Fin.cons true y) = q.evalZ2 y := by
            rcases Deg2Poly.zmod2_zero_or_one (p.evalZ2 (Fin.cons true y)) with ha | ha <;>
              rcases Deg2Poly.zmod2_zero_or_one (q.evalZ2 y) with hb | hb <;>
              simp [ha, hb] at hd ⊢
          exact ⟨by simp [Deg2Poly.eval, h1], by simp [Deg2Poly.eval, h0]⟩
        have hq_nonz : ∃ y : Assignment n, q.eval y = true := by
          let y0 : Assignment n := fun i => x0 i.succ
          have hx0_eq : x0 = Fin.cons (x0 0) y0 := by
            funext i; refine Fin.cases rfl (fun j => rfl) i
          rw [hx0_eq] at hx0
          cases hb : x0 0
          · rw [hb, (heq_y y0).2] at hx0; exact ⟨y0, hx0⟩
          · rw [hb, (heq_y y0).1] at hx0; exact ⟨y0, hx0⟩
        have hih := ih q hq_nonz
        have h2q : fOnes p.eval = 2 * fOnes q.eval := by
          rw [hones_split]
          have hA : (Finset.univ.filter fun y : Assignment n => p.eval (Fin.cons false y) = true) =
              Finset.univ.filter fun y : Assignment n => q.eval y = true := by
            ext y; simp [(heq_y y).2]
          have hB : (Finset.univ.filter fun y : Assignment n => p.eval (Fin.cons true y) = true) =
              Finset.univ.filter fun y : Assignment n => q.eval y = true := by
            ext y; simp [(heq_y y).1]
          rw [hA, hB]; dsimp only [fOnes]; ring
        rw [h2q, pow_succ]; omega

/-- Elementary 4-line monotonicity of `t ↦ (1 + a / t) ^ t` on `(0, ∞)` via weighted AM-GM
(`0 ≤ a`, `0 < x ≤ y`). -/
theorem one_add_div_rpow_le {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hxy : x ≤ y) :
    (a / x + 1) ^ x ≤ (a / y + 1) ^ y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hα0 : 0 ≤ x / y := by positivity
  have hα1 : x / y ≤ 1 := (div_le_one hy).2 hxy
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hα0 (sub_nonneg.2 hα1)
    (by positivity : 0 ≤ a / x + 1) (by norm_num : (0 : ℝ) ≤ 1) (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at hamgm
  have hrhs : x / y * (a / x + 1) + (1 - x / y) = a / y + 1 := by
    field_simp; ring
  rw [hrhs] at hamgm
  have hpow := Real.rpow_le_rpow (by positivity) hamgm (le_of_lt hy)
  rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hy.ne'] at hpow
  exact hpow

/-- **Repaired Lemma 26 (`[FGT22-E5]` — Non-Degenerate Degree-2 `𝔽₂`-Polynomials, `n ≥ 800`):**
Every non-degenerate degree-2 `𝔽₂`-polynomial `p : Deg2Poly n` in `n ≥ 800` variables
(`∀ i, p.DependsOn i`) requires `Σ₃²`-circuit size at least `2 ^ (n / 10)`
(proved via `β = 81 / 200`, `2³⁵⁹ · 281²⁸¹ ≥ 681²⁸¹`, and `2 ^ n ≤ C.size ^ 10`). -/
theorem fgt22_lemma26_deg2_sigma32_lb {n : ℕ} (hn : 800 ≤ n) {p : Deg2Poly n}
    (hNonDeg : p.NonDegenerate) (C : Sigma3kCircuit n 2) (hComp : C.Computes p.eval) :
    2 ^ n ≤ C.size ^ 10 ∧
    2 ^ (n / 10) ≤ C.size ∧
    (2 : ℝ) ^ ((n : ℝ) / 10) ≤ (C.size : ℝ) := by
  -- Pick a maximum-cardinality independent set `Imax` of `p`'s quadratic graph.
  let isIndep : Finset (Fin n) → Prop := fun I => ∀ i ∈ I, ∀ j ∈ I, p.quad i j = false
  have h0ind : isIndep ∅ := fun _ h => (notMem_empty _ h).elim
  obtain ⟨Imax, hImax_mem, hImax_max⟩ := (Finset.univ.filter isIndep).exists_max_image Finset.card
    ⟨∅, mem_filter.2 ⟨mem_univ ∅, h0ind⟩⟩
  have hImax_ind : isIndep Imax := (mem_filter.1 hImax_mem).2
  have hnat_main : 2 ^ n ≤ C.size ^ 10 := by
    by_cases hBig : 81 * n ≤ 200 * Imax.card
    · -- Case 1: `|Imax| ≥ (81 / 200) n` => Lemma 25 gives `(2 * C.size) ^ 4 ≥ 2 ^ |Imax|`.
      have hIne : Imax.Nonempty := card_pos.1 (by omega)
      have h25 := (fgt22_lemma25_deg2_indep_set_lb (by omega : 1 ≤ 2) hIne
        (fun i _ => hNonDeg i) hImax_ind C hComp).1
      -- `16 * C.size^4 ≥ 2^|Imax|`, raise to 10th power: `2^(40) * C.size^40 ≥ 2^(10 * |Imax|) ≥ 2^(4 * n + 40)`.
      have hexp : 4 * n + 40 ≤ 10 * Imax.card := by omega
      have hpow40 : 2 ^ 40 * (2 ^ n) ^ 4 ≤ 2 ^ 40 * (C.size ^ 10) ^ 4 := by
        calc 2 ^ 40 * (2 ^ n) ^ 4 = 2 ^ (4 * n + 40) := by rw [← pow_mul, ← pow_add]; congr 1; ring
          _ ≤ 2 ^ (10 * Imax.card) := Nat.pow_le_pow_right (by omega) hexp
          _ = (2 ^ Imax.card) ^ 10 := by rw [← pow_mul, mul_comm]
          _ ≤ ((2 * C.size) ^ 4) ^ 10 := Nat.pow_le_pow_left h25 10
          _ = 2 ^ 40 * (C.size ^ 10) ^ 4 := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have h4le : (2 ^ n) ^ 4 ≤ (C.size ^ 10) ^ 4 :=
        Nat.le_of_mul_le_mul_left hpow40 (by positivity)
      exact (Nat.pow_le_pow_iff_left (by omega : 4 ≠ 0)).1 h4le
    · -- Case 2: `200 * |Imax| < 81 * n` => every projection inside `p⁻¹(1)` has `400 * d < 281 * n`!
      have hSmall : 200 * Imax.card < 81 * n := by omega
      -- Step 2a: Every `2`-CNF `φ ≤ p` has `((satSet φ).card : ℝ) ≤ (681 / 281) ^ (281 * n / 400)`.
      have hsat_ub : ∀ φ : CNF n, IsKCNF 2 φ → (∀ σ, cnfHolds σ φ → p.eval σ = true) →
          ((satSet φ).card : ℝ) ≤ ((681 : ℝ) / 281) ^ ((281 : ℝ) * (n : ℝ) / 400) := by
        intro φ h2 hCons
        by_cases hpr0 : prDim (satSet φ) = 0
        · have hle1 : ((satSet φ).card : ℝ) ≤ 1 := by
            exact_mod_cast fgt22_lemma20_twocnf_pr_zero h2 hpr0
          exact hle1.trans (Real.one_le_rpow (by norm_num) (by positivity))
        · have hne : (satSet φ).Nonempty := by
            by_contra hempty
            have hno : ∀ d : ℕ, ¬ PNP.FGT22TwoCNFProjectionCore.HasProjOfDim (satSet φ) d := by
              rintro d ⟨P, hP⟩; exact hempty ⟨P.eval (fun _ => false), hP (fun _ => false)⟩
            have hz : prDim (satSet φ) = 0 := by
              classical
              dsimp only [prDim]
              have hf : (Finset.range (n + 1)).filter
                  (PNP.FGT22TwoCNFProjectionCore.HasProjOfDim (satSet φ)) = ∅ :=
                filter_eq_empty_iff.2 fun d _ => hno d
              convert Finset.sup_empty (f := id)
            exact hpr0 hz
          set d := prDim (satSet φ)
          obtain ⟨P, hP⟩ := exists_proj_eq_prDim hne
          have hd1 : 1 ≤ d := by omega
          -- Extract singleton parts `J` of `P`.
          let fiber (j : Fin d) : Finset (Fin n) :=
            Finset.univ.filter fun v => ∃ pol : Bool, P.coord v = Sum.inr (j, pol)
          let singleParams : Finset (Fin d) := Finset.univ.filter fun j => (fiber j).card = 1
          let J : Finset (Fin n) := Finset.univ.filter fun v =>
            ∃ j ∈ singleParams, v ∈ fiber j
          -- Every `j ∈ singleParams` has a unique variable in `fiber j`, so `J.card = singleParams.card`.
          have hJ_card : J.card = singleParams.card := by
            have hdisj : (singleParams : Set (Fin d)).PairwiseDisjoint fiber := by
              intro j₁ _ j₂ _ hne
              dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro v hv₁ hv₂
              rcases (mem_filter.1 hv₁).2 with ⟨pol₁, h1⟩
              rcases (mem_filter.1 hv₂).2 with ⟨pol₂, h2'⟩
              exact hne (Prod.mk.inj (Sum.inr.inj (h1.symm.trans h2'))).1
            have hEqJ : J = singleParams.biUnion fiber := by
              ext v; simp only [J, mem_filter, mem_univ, true_and, mem_biUnion]
            rw [hEqJ, card_biUnion hdisj]
            calc ∑ j ∈ singleParams, (fiber j).card = ∑ _j ∈ singleParams, 1 :=
                  Finset.sum_congr rfl fun j hj => (mem_filter.1 hj).2
              _ = singleParams.card := by simp
          -- `J` is an independent set of `p`'s quadratic graph!
          have hJ_ind : isIndep J := by
            intro u hu v hv
            by_contra hq_true
            have hquv : p.quad u v = true := Bool.eq_true_of_not_eq_false hq_true
            have huv : u ≠ v := fun h => by subst h; rw [p.quad_diag u] at hquv; exact Bool.false_ne_true hquv
            rcases (mem_filter.1 hu).2 with ⟨ju, hjuS, huf⟩
            rcases (mem_filter.1 hv).2 with ⟨jv, hjvS, hvf⟩
            rcases (mem_filter.1 huf).2 with ⟨polu, hcu⟩
            rcases (mem_filter.1 hvf).2 with ⟨polv, hcv⟩
            have hju_ne : ju ≠ jv := by
              intro hEq; subst hEq
              have h1 : (fiber ju).card = 1 := (mem_filter.1 hjuS).2
              exact huv (Finset.card_le_one_iff.1 (le_of_eq h1) huf hvf)
            -- Consider the 4 inputs toggling ONLY parameters `ju` and `jv`.
            let t00 : Assignment d := fun _ => false
            let t10 : Assignment d := Function.update t00 ju true
            let t01 : Assignment d := Function.update t00 jv true
            let t11 : Assignment d := Function.update t10 jv true
            -- Because `fiber ju = {u}` and `fiber jv = {v}`, toggling `ju` flips ONLY `u` in `P.eval`!
            have honly_u : ∀ t : Assignment d,
                P.eval (Function.update t ju (!t ju)) =
                  Function.update (P.eval t) u (!(P.eval t u)) := by
              intro t
              funext w
              by_cases hwu : w = u
              · subst hwu
                simp only [Projection.eval, Function.update_self, hcu]
                cases t ju <;> cases polu <;> rfl
              · rw [Function.update_of_ne hwu]
                dsimp only [Projection.eval]
                cases hcw : P.coord w with
                | inl b => rfl
                | inr jp =>
                  rcases jp with ⟨j, pol⟩
                  have hjne : j ≠ ju := by
                    intro hEq; subst hEq
                    have hwf : w ∈ fiber j := mem_filter.2 ⟨mem_univ w, pol, hcw⟩
                    have h1 : (fiber j).card = 1 := (mem_filter.1 hjuS).2
                    exact hwu (Finset.card_le_one_iff.1 (le_of_eq h1) hwf huf)
                  dsimp only
                  rw [Function.update_of_ne hjne]
            have honly_v : ∀ t : Assignment d,
                P.eval (Function.update t jv (!t jv)) =
                  Function.update (P.eval t) v (!(P.eval t v)) := by
              intro t
              funext w
              by_cases hwv : w = v
              · subst hwv
                simp only [Projection.eval, Function.update_self, hcv]
                cases t jv <;> cases polv <;> rfl
              · rw [Function.update_of_ne hwv]
                dsimp only [Projection.eval]
                cases hcw : P.coord w with
                | inl b => rfl
                | inr jp =>
                  rcases jp with ⟨j, pol⟩
                  have hjne : j ≠ jv := by
                    intro hEq; subst hEq
                    have hwf : w ∈ fiber j := mem_filter.2 ⟨mem_univ w, pol, hcw⟩
                    have h1 : (fiber j).card = 1 := (mem_filter.1 hjvS).2
                    exact hwv (Finset.card_le_one_iff.1 (le_of_eq h1) hwf hvf)
                  dsimp only
                  rw [Function.update_of_ne hjne]
            have ht10_eq : P.eval t10 = Function.update (P.eval t00) u (!(P.eval t00 u)) := by
              simpa [t10, t00] using honly_u t00
            have ht01_eq : P.eval t01 = Function.update (P.eval t00) v (!(P.eval t00 v)) := by
              simpa [t01, t00] using honly_v t00
            have ht11_eq : P.eval t11 = Function.update (P.eval t10) v (!(P.eval t10 v)) := by
              have h0 : t10 jv = false := by simp [t10, t00, Function.update_of_ne hju_ne.symm]
              simpa [t11, h0] using honly_v t10
            -- All 4 evaluations satisfy `φ`, hence `p.eval = true`, hence `p.evalZ2 = 1`!
            have hval1 : ∀ t : Assignment d, p.evalZ2 (P.eval t) = 1 := fun t =>
              of_decide_eq_true (hCons (P.eval t) (mem_satSet.1 (hP t)))
            -- Second derivative `p(t11) + p(t10) + p(t01) + p(t00)` equals `quad v u = 1`, yet `1+1+1+1 = 0`!
            have hd1 := p.evalZ2_flip (P.eval t10) v
            rw [← ht11_eq, hval1 t11, hval1 t10] at hd1
            have hd0 := p.evalZ2_flip (P.eval t00) v
            rw [← ht01_eq, hval1 t01, hval1 t00] at hd0
            have hsum_zero : ((if p.lin v then (1 : ZMod 2) else 0) +
                ∑ w : Fin n, if p.quad v w && P.eval t10 w then (1 : ZMod 2) else 0) +
                ((if p.lin v then (1 : ZMod 2) else 0) +
                ∑ w : Fin n, if p.quad v w && P.eval t00 w then (1 : ZMod 2) else 0) = 0 := by
              rw [← hd1, ← hd0]; decide
            have hsum_one : ((if p.lin v then (1 : ZMod 2) else 0) +
                ∑ w : Fin n, if p.quad v w && P.eval t10 w then (1 : ZMod 2) else 0) +
                ((if p.lin v then (1 : ZMod 2) else 0) +
                ∑ w : Fin n, if p.quad v w && P.eval t00 w then (1 : ZMod 2) else 0) = 1 := by
              have hlin2 : (if p.lin v then (1 : ZMod 2) else 0) + (if p.lin v then 1 else 0) = 0 := by
                cases p.lin v <;> decide
              have hq2 : (∑ w : Fin n, if p.quad v w && P.eval t10 w then (1 : ZMod 2) else 0) +
                  (∑ w : Fin n, if p.quad v w && P.eval t00 w then (1 : ZMod 2) else 0) = 1 := by
                rw [← Finset.sum_add_distrib]
                have hterm : ∀ w : Fin n,
                    (if p.quad v w && P.eval t10 w then (1 : ZMod 2) else 0) +
                    (if p.quad v w && P.eval t00 w then (1 : ZMod 2) else 0) =
                    if w = u then 1 else 0 := by
                  intro w
                  rw [ht10_eq]
                  by_cases hwu : w = u
                  · subst hwu
                    rw [p.quad_symm v w, hquv]
                    simp only [Function.update_self, Bool.true_and, ↓reduceIte]
                    cases P.eval t00 w <;> decide
                  · simp only [Function.update_of_ne hwu, hwu, ↓reduceIte]
                    cases p.quad v w && P.eval t00 w <;> decide
                rw [Finset.sum_congr rfl fun w _ => hterm w, Finset.sum_ite_eq']
                simp
              calc _ = ((if p.lin v then (1 : ZMod 2) else 0) + (if p.lin v then 1 else 0)) +
                    ((∑ w : Fin n, if p.quad v w && P.eval t10 w then (1 : ZMod 2) else 0) +
                     (∑ w : Fin n, if p.quad v w && P.eval t00 w then (1 : ZMod 2) else 0)) := by ring
                _ = 0 + 1 := by rw [hlin2, hq2]
                _ = 1 := zero_add 1
            rw [hsum_one] at hsum_zero
            exact absurd hsum_zero (by decide)
          have hJ_le_Imax : J.card ≤ Imax.card :=
            hImax_max J (mem_filter.2 ⟨mem_univ J, hJ_ind⟩)
          -- Count total variables across fibers of `P`: `n ≥ |J| + 2 * (d - |J|) = 2 * d - |J|`.
          have hfib_disj : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint fiber := by
            intro j₁ _ j₂ _ hne
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro v hv₁ hv₂
            rcases (mem_filter.1 hv₁).2 with ⟨_, h1⟩
            rcases (mem_filter.1 hv₂).2 with ⟨_, h2'⟩
            exact hne (Prod.mk.inj (Sum.inr.inj (h1.symm.trans h2'))).1
          have hfib_ge : ∀ j : Fin d, 1 ≤ (fiber j).card := fun j => by
            obtain ⟨i, pol, hi⟩ := P.surj j
            exact card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, pol, hi⟩⟩
          have h2d_le : 2 * d ≤ n + J.card := by
            have hsum_le_n : ∑ j : Fin d, (fiber j).card ≤ n := by
              rw [← card_biUnion hfib_disj]
              exact (card_le_univ _).trans (by simp)
            have hlower : ∑ j : Fin d, (if j ∈ singleParams then 1 else 2) ≤
                ∑ j : Fin d, (fiber j).card := by
              refine Finset.sum_le_sum fun j _ => ?_
              by_cases hj : j ∈ singleParams
              · simp only [hj, ↓reduceIte]; exact hfib_ge j
              · simp only [hj, ↓reduceIte]
                have hne1 : (fiber j).card ≠ 1 := fun h => hj (mem_filter.2 ⟨mem_univ j, h⟩)
                have hge1 := hfib_ge j
                omega
            have hsplit : ∑ j : Fin d, (if j ∈ singleParams then (1 : ℕ) else 2) =
                singleParams.card + 2 * (d - singleParams.card) := by
              rw [← Finset.sum_sdiff (subset_univ singleParams), add_comm]
              have h1 : ∑ j ∈ singleParams, (if j ∈ singleParams then (1 : ℕ) else 2) =
                  singleParams.card := by
                calc ∑ j ∈ singleParams, (if j ∈ singleParams then (1 : ℕ) else 2)
                    = ∑ _j ∈ singleParams, 1 := Finset.sum_congr rfl fun j hj => by simp [hj]
                  _ = singleParams.card := by simp
              have h2' : ∑ j ∈ Finset.univ \ singleParams, (if j ∈ singleParams then (1 : ℕ) else 2) =
                  2 * (d - singleParams.card) := by
                calc ∑ j ∈ Finset.univ \ singleParams, (if j ∈ singleParams then (1 : ℕ) else 2)
                    = ∑ _j ∈ Finset.univ \ singleParams, 2 := Finset.sum_congr rfl fun j hj => by
                        simp [(mem_sdiff.1 hj).2]
                  _ = (Finset.univ \ singleParams).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
                  _ = 2 * (d - singleParams.card) := by
                        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, mul_comm]
              rw [h1, h2']
            have hsp_le : singleParams.card ≤ d := (card_le_univ _).trans (by simp)
            rw [hsplit, ← hJ_card] at hlower
            omega
          -- Hence `400 * d ≤ 281 * n`, so `(d : ℝ) ≤ (281 / 400) * n`.
          have hd_real : (d : ℝ) ≤ (281 : ℝ) * (n : ℝ) / 400 := by
            have h400 : 400 * d ≤ 281 * n := by omega
            have hR : (400 : ℝ) * (d : ℝ) ≤ (281 : ℝ) * (n : ℝ) := by exact_mod_cast h400
            linarith
          have h20 := (fgt22_lemma20_twocnf_size_bound hd1 h2 (le_refl d)).2.2
          have hmon := one_add_div_rpow_le (Nat.cast_nonneg n) (Nat.cast_pos.2 (by omega : 0 < d))
            hd_real
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
          have h681 : (n : ℝ) / ((281 : ℝ) * (n : ℝ) / 400) + 1 = (681 : ℝ) / 281 := by
            field_simp [hn_pos.ne']; ring
          rw [h681] at hmon
          calc ((satSet φ).card : ℝ) ≤ ((n : ℝ) / (d : ℝ) + 1) ^ d := h20
            _ = ((n : ℝ) / (d : ℝ) + 1) ^ (d : ℝ) := (Real.rpow_natCast _ d).symm
            _ ≤ ((681 : ℝ) / 281) ^ ((281 : ℝ) * (n : ℝ) / 400) := hmon
      -- Step 2b: Combine Schwartz–Zippel (`4 * fOnes ≥ 2 ^ n`) with covering bound and `2^359 * 281^281 ≥ 681^281`!
      have hNonZero : ∃ x : Assignment n, p.eval x = true := by
        have h0 : Fin n := ⟨0, by omega⟩
        obtain ⟨x, hne⟩ := (p.dependsOn_iff_exists_flip h0).1 (hNonDeg h0)
        by_cases hx : p.eval x = true
        · exact ⟨x, hx⟩
        · have hxf : p.eval x = false := Bool.eq_false_iff.2 hx
          rw [hxf] at hne
          exact ⟨Function.update x h0 (!x h0), Bool.eq_true_of_not_eq_false hne⟩
      have hsz := fgt22_deg2_schwartz_zippel n p hNonZero
      -- Cover `fOnes p.eval` by `C.cnfs` in `ℝ`.
      have hcov_R : (fOnes p.eval : ℝ) ≤
          (C.size : ℝ) * ((681 : ℝ) / 281) ^ ((281 : ℝ) * (n : ℝ) / 400) := by
        let ones : Finset (Assignment n) := Finset.univ.filter fun σ => p.eval σ = true
        have hcover : ones ⊆ C.cnfs.toFinset.biUnion satSet := by
          intro σ hσ
          have hf : C.eval σ = true := (hComp σ).trans (mem_filter.1 hσ).2
          rcases of_decide_eq_true hf with ⟨φ, hφ, hholds⟩
          exact mem_biUnion.2 ⟨φ, List.mem_toFinset.2 hφ, mem_satSet.2 hholds⟩
        have hsum_nat : fOnes p.eval ≤ ∑ φ ∈ C.cnfs.toFinset, (satSet φ).card :=
          (card_le_card hcover).trans card_biUnion_le
        have hsum_R : (fOnes p.eval : ℝ) ≤ ∑ φ ∈ C.cnfs.toFinset, ((satSet φ).card : ℝ) := by
          exact_mod_cast hsum_nat
        calc (fOnes p.eval : ℝ)
            ≤ ∑ φ ∈ C.cnfs.toFinset, ((satSet φ).card : ℝ) := hsum_R
          _ ≤ ∑ _φ ∈ C.cnfs.toFinset, ((681 : ℝ) / 281) ^ ((281 : ℝ) * (n : ℝ) / 400) := by
              refine Finset.sum_le_sum fun φ hφ => ?_
              have hφin : φ ∈ C.cnfs := List.mem_toFinset.1 hφ
              refine hsat_ub φ (C.isKCNF φ hφin) fun σ hσ => ?_
              rw [← hComp σ]; exact decide_eq_true ⟨φ, hφin, hσ⟩
          _ = (C.cnfs.toFinset.card : ℝ) * ((681 : ℝ) / 281) ^ ((281 : ℝ) * (n : ℝ) / 400) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (C.size : ℝ) * ((681 : ℝ) / 281) ^ ((281 : ℝ) * (n : ℝ) / 400) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.2 (List.toFinset_card_le C.cnfs))
                (by positivity)
      -- Exact integer anchor `2 ^ 359 * 281 ^ 281 ≥ 681 ^ 281` proves `2 ^ n ≤ C.size ^ 10` for ALL `n ≥ 800`!
      have hkey_int : (681 : ℕ) ^ 281 ≤ 2 ^ 359 * 281 ^ 281 := by
        rw [show (281 : ℕ) = 140 + 141 by rfl, show (359 : ℕ) = 179 + 180 by rfl,
          pow_add, pow_add, pow_add]
        norm_num
      have hkey_R : ((681 : ℝ) / 281) ^ (281 : ℕ) ≤ (2 : ℝ) ^ (359 : ℕ) := by
        rw [div_pow, div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 281) 281)]
        exact_mod_cast hkey_int
      -- Combine `2 ^ n ≤ 4 * C.size * (681/281)^(281 n / 400)` raised to 400th power.
      have hsz_R : (2 : ℝ) ^ n ≤ 4 * (C.size : ℝ) * ((681 : ℝ) / 281) ^ ((281 : ℝ) * (n : ℝ) / 400) := by
        have h1 : (2 : ℝ) ^ n ≤ 4 * (fOnes p.eval : ℝ) := by exact_mod_cast hsz
        linarith [mul_le_mul_of_nonneg_left hcov_R (by norm_num : (0 : ℝ) ≤ 4)]
      have h400_lhs : ((2 : ℝ) ^ n) ^ 400 ≤
          (4 * (C.size : ℝ) * ((681 : ℝ) / 281) ^ ((281 : ℝ) * (n : ℝ) / 400)) ^ 400 :=
        pow_le_pow_left₀ (by positivity) hsz_R 400
      have hrpow400 : (((681 : ℝ) / 281) ^ ((281 : ℝ) * (n : ℝ) / 400)) ^ (400 : ℕ) =
          (((681 : ℝ) / 281) ^ (281 : ℕ)) ^ n := by
        rw [← Real.rpow_natCast (((681 : ℝ) / 281) ^ _), ← Real.rpow_mul (by positivity)]
        have hex : (281 : ℝ) * (n : ℝ) / 400 * (400 : ℕ) = ((281 * n : ℕ) : ℝ) := by
          push_cast; ring
        rw [hex, Real.rpow_natCast, pow_mul]
      have h400_rhs :
          (4 * (C.size : ℝ) * ((681 : ℝ) / 281) ^ ((281 : ℝ) * (n : ℝ) / 400)) ^ 400 ≤
          (2 : ℝ) ^ (800 + 359 * n) * (C.size : ℝ) ^ 400 := by
        rw [mul_pow, mul_pow, hrpow400]
        have h4pow : (4 : ℝ) ^ (400 : ℕ) = (2 : ℝ) ^ (800 : ℕ) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        have hbase_n : (((681 : ℝ) / 281) ^ (281 : ℕ)) ^ n ≤ (2 : ℝ) ^ (359 * n) := by
          calc (((681 : ℝ) / 281) ^ (281 : ℕ)) ^ n
              ≤ ((2 : ℝ) ^ (359 : ℕ)) ^ n := pow_le_pow_left₀ (by positivity) hkey_R n
            _ = (2 : ℝ) ^ (359 * n) := by rw [← pow_mul]
        rw [h4pow]
        calc (2 : ℝ) ^ 800 * (C.size : ℝ) ^ 400 * (((681 : ℝ) / 281) ^ 281) ^ n
            ≤ (2 : ℝ) ^ 800 * (C.size : ℝ) ^ 400 * (2 : ℝ) ^ (359 * n) :=
              mul_le_mul_of_nonneg_left hbase_n
                (mul_nonneg (pow_nonneg (by norm_num) 800) (pow_nonneg (Nat.cast_nonneg _) 400))
          _ = (2 : ℝ) ^ (800 + 359 * n) * (C.size : ℝ) ^ 400 := by rw [pow_add, mul_right_comm]
      have hcomb : (2 : ℝ) ^ (400 * n) ≤ (2 : ℝ) ^ (800 + 359 * n) * (C.size : ℝ) ^ 400 := by
        have h := h400_lhs.trans h400_rhs
        rwa [← pow_mul, mul_comm n 400] at h
      have hcomb_nat : 2 ^ (400 * n) ≤ 2 ^ (800 + 359 * n) * C.size ^ 400 := by
        exact_mod_cast hcomb
      have hexp : 800 + 359 * n + 40 * n ≤ 400 * n := by omega
      have hpow40 : 2 ^ (800 + 359 * n) * (2 ^ n) ^ 40 ≤ 2 ^ (800 + 359 * n) * (C.size ^ 10) ^ 40 := by
        calc 2 ^ (800 + 359 * n) * (2 ^ n) ^ 40
            = 2 ^ (800 + 359 * n + 40 * n) := by rw [← pow_mul, ← pow_add]; congr 1; ring
          _ ≤ 2 ^ (400 * n) := Nat.pow_le_pow_right (by omega) hexp
          _ ≤ 2 ^ (800 + 359 * n) * C.size ^ 400 := hcomb_nat
          _ = 2 ^ (800 + 359 * n) * (C.size ^ 10) ^ 40 := by rw [← pow_mul]
      have h40le : (2 ^ n) ^ 40 ≤ (C.size ^ 10) ^ 40 :=
        Nat.le_of_mul_le_mul_left hpow40 (by positivity)
      exact (Nat.pow_le_pow_iff_left (by omega : 40 ≠ 0)).1 h40le
  -- Deduce `2 ^ (n / 10) ≤ C.size` and `(2 : ℝ) ^ (n / 10) ≤ C.size`.
  have hfloor : 2 ^ (n / 10) ≤ C.size := by
    have hpow : (2 ^ (n / 10)) ^ 10 ≤ C.size ^ 10 := by
      calc (2 ^ (n / 10)) ^ 10 = 2 ^ (10 * (n / 10)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.mul_div_le n 10)
        _ ≤ C.size ^ 10 := hnat_main
    exact (Nat.pow_le_pow_iff_left (by omega : 10 ≠ 0)).1 hpow
  have hreal : (2 : ℝ) ^ ((n : ℝ) / 10) ≤ (C.size : ℝ) := by
    have hR : (2 : ℝ) ^ n ≤ (C.size : ℝ) ^ (10 : ℕ) := by exact_mod_cast hnat_main
    have h1 := Real.rpow_le_rpow (by positivity) hR (by positivity : (0 : ℝ) ≤ (10 : ℝ)⁻¹)
    rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (C.size : ℝ),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity)] at h1
    have h10 : ((10 : ℕ) : ℝ) * (10 : ℝ)⁻¹ = 1 := by norm_num
    rw [h10, Real.rpow_one, ← div_eq_mul_inv] at h1
    exact h1
  exact ⟨hnat_main, hfloor, hreal⟩

/-- Explicit `[FGT22-E5]` counterexample demonstrating why non-degeneracy is mandatory in Lemma 26:
the degenerate degree-2 polynomial `p(x) = x₀ · x₁` in `n = 20` variables is computed by a single
`2`-CNF (`size = 1 < 4 = 2 ^ (20 / 10)`). -/
theorem fgt22_e5_degenerate_poly_counterexample :
    ∃ (p : Deg2Poly 20) (C : Sigma3kCircuit 20 2),
      ¬ p.NonDegenerate ∧
      C.Computes p.eval ∧
      C.size = 1 ∧
      C.size < 2 ^ (20 / 10) := by
  let p : Deg2Poly 20 :=
    { const := false
      lin := fun _ => false
      quad := fun i j => decide ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))
      quad_symm := fun i j => by
        rcases i with ⟨iv, _⟩; rcases j with ⟨jv, _⟩
        simp [or_comm, and_comm]
      quad_diag := fun i => by simp; omega }
  let φ : CNF 20 := {{⟨⟨0, by omega⟩, true⟩}, {⟨⟨1, by omega⟩, true⟩}}
  have h2 : IsKCNF 2 φ := by
    intro D hD
    simp only [φ, mem_insert, mem_singleton] at hD
    rcases hD with rfl | rfl <;> simp
  let C : Sigma3kCircuit 20 2 := ⟨[φ], fun ψ hψ => (List.mem_singleton.1 hψ) ▸ h2⟩
  refine ⟨p, C, ?_, ?_, rfl, by simp [C, Sigma3kCircuit.size]⟩
  · intro hnd
    rcases hnd ⟨2, by omega⟩ with hlin | ⟨j, hq⟩
    · simp [p] at hlin
    · simp [p] at hq
  · intro σ
    have hcnf : cnfHolds σ φ ↔ σ ⟨0, by omega⟩ = true ∧ σ ⟨1, by omega⟩ = true := by
      simp only [cnfHolds, clauseHolds, φ, mem_insert, mem_singleton,
        forall_eq_or_imp, forall_eq, exists_eq_left, exists_eq]
    have hpeval : p.eval σ = (σ ⟨0, by omega⟩ && σ ⟨1, by omega⟩) := by
      have hz : p.evalZ2 σ = if σ ⟨0, by omega⟩ && σ ⟨1, by omega⟩ then 1 else 0 := by
        dsimp only [Deg2Poly.evalZ2, p]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Finset.sum_const_zero, zero_add]
        have houter : ∀ i : Fin 20,
            (∑ j ∈ Finset.univ.filter (fun j : Fin 20 => i.val < j.val),
              if decide (i.val = 0 ∧ j.val = 1 ∨ i.val = 1 ∧ j.val = 0) && σ i && σ j
                then (1 : ZMod 2) else 0) =
            if i = ⟨0, by omega⟩ then (if σ ⟨0, by omega⟩ && σ ⟨1, by omega⟩ then 1 else 0)
            else 0 := by
          intro i
          by_cases hi0 : i = ⟨0, by omega⟩
          · subst hi0
            simp only [↓reduceIte]
            trans (∑ j ∈ Finset.univ.filter (fun j : Fin 20 => (0 : ℕ) < j.val),
              if j = ⟨1, by omega⟩ then (if σ ⟨0, by omega⟩ && σ ⟨1, by omega⟩ then (1 : ZMod 2) else 0)
              else 0)
            · refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj1 : j = ⟨1, by omega⟩
              · subst hj1; simp
              · have hjne : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
                simp only [hj1, ↓reduceIte]
                have hdec : decide ((True ∧ j.val = 1) ∨ (0 : ℕ) = 1 ∧ j.val = 0) = false := by
                  rw [decide_eq_false_iff_not]; omega
                rw [hdec]; rfl
            · rw [Finset.sum_ite_eq']; simp [mem_filter]
          · simp only [hi0, ↓reduceIte]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hij : i.val < j.val := (mem_filter.1 hj).2
            have hi0' : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
            have hdec : decide (i.val = 0 ∧ j.val = 1 ∨ i.val = 1 ∧ j.val = 0) = false := by
              rw [decide_eq_false_iff_not]; omega
            rw [hdec]; rfl
        rw [Finset.sum_congr rfl fun i _ => houter i, Finset.sum_ite_eq']
        simp
      dsimp only [Deg2Poly.eval]
      rw [hz]
      cases σ ⟨0, by omega⟩ <;> cases σ ⟨1, by omega⟩ <;> decide
    rw [hpeval]
    dsimp only [Sigma3kCircuit.eval, C]
    simp only [List.mem_singleton, exists_eq_left, hcnf]
    cases σ ⟨0, by omega⟩ <;> cases σ ⟨1, by omega⟩ <;> decide

end PNP.FGT22Depth3AffineDisperserLBTheorem
