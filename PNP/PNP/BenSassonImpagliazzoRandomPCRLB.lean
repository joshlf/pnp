/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RandomKCNFExpansionConcentrationCore
import PNP.AlekhnovichRazborovExpanderPC

/-!
# Ben-Sasson–Impagliazzo (2010) & Alekhnovich–Razborov (2001/2003) All-Field `PC_F` & `PCR_F` Lower Bounds

Couples the finite `k`-CNF expansion concentration and unsatisfiability threshold from
`PNP.RandomKCNFExpansionConcentrationCore` with a self-contained arbitrary-field Macaulay /
binomial-remainder `R`-operator over every `[Field F]` and the size–degree / simulation hierarchy
from `PNP.PCRSizeDegreeTradeoff`, `PNP.AlgebraicProofCore`, and `PNP.AlgebraicProofSimulations`:

1. **Submodular Closure Operator `cl(S)` & Unique-Neighbor Avoidance (`Section 1`):**
   - For any vertex-expanding `k`-CNF `F_cnf : KCNF n k m` (`8 * |N(I)| ≥ (8 * k - 9) * |I| + 1`
     on `1 ≤ |I| ≤ r`), defines the submodular potential
     `φ(S, T) := 8 * |N(T) \ S| - (4 * k + 1) * |T|` over `{ T | T.card ≤ r / 2 }` and constructs
     the unique maximal minimizer `kcnfClosure F_cnf r S` (`cl(S)`).
   - Proves `|cl(S)| ≤ 4 * |S| ≤ r / 4` (for `|S| ≤ r / 16`), `cl(∅) = ∅`, monotonicity
     `A ⊆ B → cl(A) ⊆ cl(B)`, absorption `cl(A ∪ N(cl(A))) = cl(A)` and
     `cl(A ∪ N(cl(A)) ∪ {v}) = cl(A ∪ {v})`, clause absorption `i ∈ cl(kcnfRowVars F_cnf i)`, and
     unique-neighbor boundary avoidance outside `cl(S)` (`(uniqueVars(T') \ V_S).Nonempty`).

2. **All-Field Graded Multilinear Normal Form `remVec` & No-New-`V₁`-Pivots (`Section 2`):**
   - Defines the injective degree-respecting monomial key
     `monoKey μ := μ.card * 2 ^ n + ∑ v ∈ μ, 2 ^ v.val` on `Finset (Fin n)`.
   - Over EVERY field `[Field F]`, proves linear independence of non-pivot monomials on `Sat(T)`,
     existence and uniqueness of canonical remainders `remVec F_cnf T μ` (`VanishesOn T (e_μ - r)`),
     support localization `kcnfSetVars F_cnf T ⊆ V → μ ⊆ V → ν ∈ supp(remVec T μ) → ν ⊆ V`, and the
     **Key Reduction Lemma** (`pivotMono_reduction`): if `T₁ ⊆ T₂` (`|T₂| ≤ r / 4`), `N(T₁) ⊆ V₁`,
     and every nonempty `T' ⊆ T₂ \ T₁` has a unique neighbor outside `V₁`, then
     `IsPivot T₂ μ → IsPivot T₁ μ` for all `μ ⊆ V₁` (hence `remVec T₂ μ = remVec T₁ μ`).

3. **All-Field `R`-Operator, `PC_F` Linear Degree, & `2^{Ω(n)}` `PCR_F` / `PC_F` / `AlgNS_F` Bounds (`Section 3`):**
   - Defines the global linear remainder `kcnfROp F_cnf r c := ∑ S, c S • remVec (cl S) S` on
     multilinear polynomials of degree `≤ d_pc := r / (16 * (4 * k + 1))`.
   - Proves `R(1) = 1 ≠ 0`, `R(clausePoly F (F_cnf i).toClause) = 0`, `R(boolAx) = 0`, and
     `R(mlPoly (X_v * q)) = R(mlPoly (X_v * R(q)))` whenever `deg(q) < d_pc`.
   - Deduces unconditional `Ω(n)` `PC_F` degree (`pc_deg_lb`), `Ω(n)` `PCR_F` degree via `pcr_to_pc`,
     and simultaneous `2^{Ω(n)}` refutation-size lower bounds for **`PCR_F`**, **`PC_F`**, and
     **`AlgNS_F`** over **EVERY `[Field F]`** (`random_kcnf_pcr_exp_lb_all_fields`,
     `random_3cnf_pcr_exp_lb_all_fields`).

## References

- Eli Ben-Sasson and Russell Impagliazzo (2010), *"Random CNF's are Hard for the Polynomial
  Calculus"*, *Comput. Complex.* (`doi:10.1007/s00037-010-0293-1`, preliminary *FOCS 1999*).
- Michael Alekhnovich and Alexander A. Razborov (2003), *"Lower Bounds for Polynomial Calculus:
  Non-Binomial Case"*, *SIAM J. Comput.* 33(1):1–24 (preliminary *FOCS 2001*).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BenSassonImpagliazzoRandomPCRLB

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.FiniteSearch (Assignment)
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.RandomKCNFExpansionConcentrationCore
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations
open PNP.PCRSizeDegreeTradeoff
open PNP.AlekhnovichRazborovExpanderPC (exp_lb_of_pSimulates)
open PNP.BussFregePHP (cnfSize)
open PNP.PCRMultilinearizationCore (cnfMaxLen cnfMaxLen_le_of_all)

/-! ## Section 1: Submodular Closure Operator `cl(S)` & Unique-Neighbor Avoidance -/

/-- Strict vertex expansion predicate on a `k`-CNF formula `F_cnf : KCNF n k m` up to radius `r`:
every nonempty clause subset `I : Finset (Fin m)` of size `≤ r` satisfies
`(8 * k - 9) * I.card + 1 ≤ 8 * (kcnfSetVars F_cnf I).card`. -/
def IsKCNFVertexExpander {n k m : Nat} (F_cnf : KCNF n k m) (r : Nat) : Prop :=
  ∀ I : Finset (Fin m), 1 ≤ I.card → I.card ≤ r →
    (8 * k - 9) * I.card + 1 ≤ 8 * (kcnfSetVars F_cnf I).card

/-- Every formula outside `badVertexExpKCNFs n k m r 1 8` satisfies `IsKCNFVertexExpander F_cnf r`. -/
theorem badVertexExpKCNFs_complement_isKCNFVertexExpander {n k m r : Nat}
    {F_cnf : KCNF n k m} (hgood : F_cnf ∉ badVertexExpKCNFs n k m r 1 8) :
    IsKCNFVertexExpander F_cnf r := by
  classical
  intro I hI1 hIr
  have hnot : ¬ (kcnfSetVars F_cnf I).card ≤ kcnfThreshold 1 8 k I.card := by
    intro hle
    apply hgood
    simp only [badVertexExpKCNFs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨I, hI1, hIr, hle⟩
  have hlt : kcnfThreshold 1 8 k I.card < (kcnfSetVars F_cnf I).card :=
    Nat.lt_of_not_ge hnot
  dsimp only [kcnfThreshold] at hlt
  have hmul : (8 * (k - 1) - 1) * I.card < (kcnfSetVars F_cnf I).card * 8 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mp hlt
  have h8 : 8 * (k - 1) - 1 = 8 * k - 9 := by
    by_cases hk1 : 1 ≤ k
    · have : 8 * (k - 1) = 8 * k - 8 := by
        have hk' : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
        nth_rw 2 [hk']
        rw [Nat.mul_add, Nat.mul_one]
        omega
      omega
    · have : k = 0 := by omega
      subst this; simp
  rw [h8, Nat.mul_comm _ 8] at hmul
  exact Nat.succ_le_of_lt hmul

/-- Submodular potential `φ(S, T) := 8 * |N(T) \ S| - (4 * k + 1) * |T|` over `ℤ`. -/
noncomputable def kcnfPotential {n k m : Nat} (F_cnf : KCNF n k m)
    (S : Finset (Fin n)) (T : Finset (Fin m)) : Int :=
  (8 : Int) * ((kcnfSetVars F_cnf T \ S).card : Int) - (4 * (k : Int) + 1) * (T.card : Int)

private theorem kcnfSetVars_union {n k m : Nat} (F_cnf : KCNF n k m) (T₁ T₂ : Finset (Fin m)) :
    kcnfSetVars F_cnf (T₁ ∪ T₂) = kcnfSetVars F_cnf T₁ ∪ kcnfSetVars F_cnf T₂ := by
  ext v
  simp only [kcnfSetVars, Finset.mem_biUnion, Finset.mem_union]
  exact ⟨fun ⟨i, hi, hv⟩ => hi.elim (fun h => Or.inl ⟨i, h, hv⟩) (fun h => Or.inr ⟨i, h, hv⟩),
    fun h => h.elim (fun ⟨i, hi, hv⟩ => ⟨i, Or.inl hi, hv⟩) (fun ⟨i, hi, hv⟩ => ⟨i, Or.inr hi, hv⟩)⟩

private theorem kcnfSetVars_mono {n k m : Nat} (F_cnf : KCNF n k m) {T₁ T₂ : Finset (Fin m)}
    (h : T₁ ⊆ T₂) : kcnfSetVars F_cnf T₁ ⊆ kcnfSetVars F_cnf T₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

private theorem kcnfSetVars_inter_subset {n k m : Nat} (F_cnf : KCNF n k m)
    (T₁ T₂ : Finset (Fin m)) :
    kcnfSetVars F_cnf (T₁ ∩ T₂) ⊆ kcnfSetVars F_cnf T₁ ∩ kcnfSetVars F_cnf T₂ :=
  Finset.subset_inter (kcnfSetVars_mono F_cnf Finset.inter_subset_left)
    (kcnfSetVars_mono F_cnf Finset.inter_subset_right)

private theorem kcnfRowVars_card_le {n k m : Nat} (F_cnf : KCNF n k m) (i : Fin m) :
    (kcnfRowVars F_cnf i).card ≤ k := by
  dsimp only [kcnfRowVars]
  exact le_trans Finset.card_image_le (by simp)

private theorem kcnfSetVars_card_le {n k m : Nat} (F_cnf : KCNF n k m) (T : Finset (Fin m)) :
    (kcnfSetVars F_cnf T).card ≤ k * T.card := by
  classical
  dsimp only [kcnfSetVars]
  calc (T.biUnion (kcnfRowVars F_cnf)).card
      ≤ ∑ i ∈ T, (kcnfRowVars F_cnf i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ T, k := Finset.sum_le_sum fun i _ => kcnfRowVars_card_le F_cnf i
    _ = T.card * k := by rw [Finset.sum_const, smul_eq_mul]
    _ = k * T.card := Nat.mul_comm _ _

private theorem kcnfPotential_submodular {n k m : Nat} (F_cnf : KCNF n k m)
    (S : Finset (Fin n)) (T₁ T₂ : Finset (Fin m)) :
    kcnfPotential F_cnf S (T₁ ∪ T₂) + kcnfPotential F_cnf S (T₁ ∩ T₂) ≤
      kcnfPotential F_cnf S T₁ + kcnfPotential F_cnf S T₂ := by
  have hunion : (kcnfSetVars F_cnf (T₁ ∪ T₂) \ S) =
      (kcnfSetVars F_cnf T₁ \ S) ∪ (kcnfSetVars F_cnf T₂ \ S) := by
    rw [kcnfSetVars_union, Finset.union_sdiff_distrib]
  have hinter : (kcnfSetVars F_cnf (T₁ ∩ T₂) \ S) ⊆
      (kcnfSetVars F_cnf T₁ \ S) ∩ (kcnfSetVars F_cnf T₂ \ S) := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    have hmem := kcnfSetVars_inter_subset F_cnf T₁ T₂ hv.1
    rw [Finset.mem_inter] at hmem
    exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hmem.1, hv.2⟩,
      Finset.mem_sdiff.mpr ⟨hmem.2, hv.2⟩⟩
  have hcard_vars : (kcnfSetVars F_cnf (T₁ ∪ T₂) \ S).card +
      (kcnfSetVars F_cnf (T₁ ∩ T₂) \ S).card ≤
      (kcnfSetVars F_cnf T₁ \ S).card + (kcnfSetVars F_cnf T₂ \ S).card := by
    rw [hunion]
    have h1 := Finset.card_le_card hinter
    have h2 := Finset.card_union_add_card_inter (kcnfSetVars F_cnf T₁ \ S) (kcnfSetVars F_cnf T₂ \ S)
    omega
  have hcard_T : (T₁ ∪ T₂).card + (T₁ ∩ T₂).card = T₁.card + T₂.card :=
    Finset.card_union_add_card_inter T₁ T₂
  have hcard_varsZ : ((kcnfSetVars F_cnf (T₁ ∪ T₂) \ S).card : Int) +
      ((kcnfSetVars F_cnf (T₁ ∩ T₂) \ S).card : Int) ≤
      ((kcnfSetVars F_cnf T₁ \ S).card : Int) + ((kcnfSetVars F_cnf T₂ \ S).card : Int) := by
    exact_mod_cast hcard_vars
  have hcard_TZ : ((T₁ ∪ T₂).card : Int) + ((T₁ ∩ T₂).card : Int) =
      (T₁.card : Int) + (T₂.card : Int) := by
    exact_mod_cast hcard_T
  dsimp only [kcnfPotential]
  have hlin : (4 * (k : Int) + 1) * ((T₁ ∪ T₂).card : Int) +
      (4 * (k : Int) + 1) * ((T₁ ∩ T₂).card : Int) =
      (4 * (k : Int) + 1) * (T₁.card : Int) + (4 * (k : Int) + 1) * (T₂.card : Int) := by
    rw [← mul_add, hcard_TZ, mul_add]
  linarith

private theorem kcnfPotential_nonpos_size_le {n k m r : Nat} {F_cnf : KCNF n k m}
    (hk : 3 ≤ k) (hexp : IsKCNFVertexExpander F_cnf r)
    {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hTr : T.card ≤ r) (hphi : kcnfPotential F_cnf S T ≤ 0) :
    T.card ≤ 4 * S.card := by
  by_cases hT0 : T.card = 0
  · rw [hT0]; exact Nat.zero_le _
  · have hT1 : 1 ≤ T.card := Nat.pos_of_ne_zero hT0
    have hv := hexp T hT1 hTr
    have hcov : (kcnfSetVars F_cnf T).card ≤ (kcnfSetVars F_cnf T \ S).card + S.card := by
      have : kcnfSetVars F_cnf T ⊆ (kcnfSetVars F_cnf T \ S) ∪ S := fun v hv =>
        if hvS : v ∈ S then Finset.mem_union_right _ hvS
        else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvS⟩)
      exact le_trans (Finset.card_le_card this) (Finset.card_union_le _ _)
    have hphiZ : (8 : Int) * ((kcnfSetVars F_cnf T \ S).card : Int) ≤
        (4 * (k : Int) + 1) * (T.card : Int) := by
      dsimp only [kcnfPotential] at hphi
      linarith
    have hphiN : 8 * (kcnfSetVars F_cnf T \ S).card ≤ (4 * k + 1) * T.card := by
      exact_mod_cast hphiZ
    have hcomb : (8 * k - 9) * T.card + 1 ≤ (4 * k + 1) * T.card + 8 * S.card := by
      calc (8 * k - 9) * T.card + 1 ≤ 8 * (kcnfSetVars F_cnf T).card := hv
        _ ≤ 8 * ((kcnfSetVars F_cnf T \ S).card + S.card) := Nat.mul_le_mul_left 8 hcov
        _ = 8 * (kcnfSetVars F_cnf T \ S).card + 8 * S.card := by ring
        _ ≤ (4 * k + 1) * T.card + 8 * S.card := Nat.add_le_add_right hphiN _
    have hdiff : 2 * T.card + (4 * k + 1) * T.card ≤ (8 * k - 9) * T.card := by
      have h4k : 2 + (4 * k + 1) ≤ 8 * k - 9 := by omega
      calc 2 * T.card + (4 * k + 1) * T.card = (2 + (4 * k + 1)) * T.card := by ring
        _ ≤ (8 * k - 9) * T.card := Nat.mul_le_mul_right _ h4k
    omega

private noncomputable def candSets {m : Nat} (r : Nat) : Finset (Finset (Fin m)) := by
  classical
  exact (Finset.univ : Finset (Finset (Fin m))).filter (fun T => T.card ≤ r / 2)

private noncomputable def minPotVal {n k m : Nat} (F_cnf : KCNF n k m) (r : Nat)
    (S : Finset (Fin n)) : Int := by
  classical
  exact ((candSets (m := m) r).image (kcnfPotential F_cnf S)).min' (by
    refine ⟨kcnfPotential F_cnf S ∅, Finset.mem_image.mpr ⟨∅, ?_, rfl⟩⟩
    simp [candSets])

private noncomputable def minPotSets {n k m : Nat} (F_cnf : KCNF n k m) (r : Nat)
    (S : Finset (Fin n)) : Finset (Finset (Fin m)) := by
  classical
  exact (candSets (m := m) r).filter (fun T => kcnfPotential F_cnf S T = minPotVal F_cnf r S)

/-- Canonical Alekhnovich–Razborov / Ben-Sasson–Impagliazzo closure `cl(S)` of a variable set
`S : Finset (Fin n)`: the unique maximal minimizer of `kcnfPotential F_cnf S` over `{T | T.card ≤ r / 2}`. -/
noncomputable def kcnfClosure {n k m : Nat} (F_cnf : KCNF n k m) (r : Nat)
    (S : Finset (Fin n)) : Finset (Fin m) :=
  (minPotSets F_cnf r S).biUnion id

private theorem minPotVal_le {n k m : Nat} (F_cnf : KCNF n k m) (r : Nat)
    (S : Finset (Fin n)) {T : Finset (Fin m)} (hT : T.card ≤ r / 2) :
    minPotVal F_cnf r S ≤ kcnfPotential F_cnf S T := by
  classical
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩, rfl⟩

private theorem minPotVal_nonpos {n k m : Nat} (F_cnf : KCNF n k m) (r : Nat)
    (S : Finset (Fin n)) : minPotVal F_cnf r S ≤ 0 := by
  simpa [kcnfPotential, kcnfSetVars] using minPotVal_le F_cnf r S (T := ∅) (Nat.zero_le _)

private theorem minPotSets_mem_spec {n k m : Nat} {F_cnf : KCNF n k m} {r : Nat}
    (hk : 3 ≤ k) (hexp : IsKCNFVertexExpander F_cnf r)
    {S : Finset (Fin n)} (hS : 16 * S.card ≤ r)
    {T : Finset (Fin m)} (hT : T ∈ minPotSets F_cnf r S) :
    T.card ≤ r / 4 ∧ kcnfPotential F_cnf S T = minPotVal F_cnf r S := by
  classical
  simp only [minPotSets, candSets, Finset.mem_filter, Finset.mem_univ, true_and] at hT
  have hTr : T.card ≤ r := le_trans hT.1 (Nat.div_le_self r 2)
  have hle : kcnfPotential F_cnf S T ≤ 0 := hT.2 ▸ minPotVal_nonpos F_cnf r S
  have h4S := kcnfPotential_nonpos_size_le hk hexp hTr hle
  exact ⟨by omega, hT.2⟩

private theorem minPotSets_nonempty {n k m : Nat} (F_cnf : KCNF n k m) (r : Nat)
    (S : Finset (Fin n)) : (minPotSets F_cnf r S).Nonempty := by
  classical
  have hmem : minPotVal F_cnf r S ∈ (candSets (m := m) r).image (kcnfPotential F_cnf S) :=
    Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨T, hT, hTeq⟩
  exact ⟨T, Finset.mem_filter.mpr ⟨hT, hTeq⟩⟩

/-- Every minimizer in `minPotSets` is contained in `kcnfClosure F_cnf r S`, and `kcnfClosure` is
itself the unique maximum minimizer with `(kcnfClosure F_cnf r S).card ≤ 4 * S.card ≤ r / 4`. -/
theorem kcnfClosure_spec {n k m : Nat} {F_cnf : KCNF n k m} {r : Nat}
    (hk : 3 ≤ k) (hexp : IsKCNFVertexExpander F_cnf r)
    {S : Finset (Fin n)} (hS : 16 * S.card ≤ r) :
    (kcnfClosure F_cnf r S).card ≤ 4 * S.card ∧
    (kcnfClosure F_cnf r S).card ≤ r / 4 ∧
    kcnfPotential F_cnf S (kcnfClosure F_cnf r S) = minPotVal F_cnf r S ∧
    (∀ T : Finset (Fin m), T.card ≤ r / 2 →
      kcnfPotential F_cnf S T = minPotVal F_cnf r S → T ⊆ kcnfClosure F_cnf r S) ∧
    (∀ T : Finset (Fin m), T.card ≤ r / 2 →
      minPotVal F_cnf r S ≤ kcnfPotential F_cnf S T) := by
  classical
  have hbi_closed : ∀ (U : Finset (Finset (Fin m))), U.Nonempty →
      U ⊆ minPotSets F_cnf r S → (U.biUnion id) ∈ minPotSets F_cnf r S := by
    intro U hUne hUsub
    induction U using Finset.induction with
    | empty => exact False.elim (Finset.not_nonempty_empty hUne)
    | @insert A U' hAnin ih =>
        by_cases hU'ne : U'.Nonempty
        · have hU'mem := ih hU'ne (Finset.Subset.trans (Finset.subset_insert A U') hUsub)
          have hAmem := hUsub (Finset.mem_insert_self A U')
          have hAspec := minPotSets_mem_spec hk hexp hS hAmem
          have hUspec := minPotSets_mem_spec hk hexp hS hU'mem
          let V := U'.biUnion id
          have hAV_len : (A ∪ V).card ≤ r / 2 := by
            have hA4 := hAspec.1
            have hV4 : V.card ≤ r / 4 := hUspec.1
            have hle : (A ∪ V).card ≤ A.card + V.card := Finset.card_union_le A V
            omega
          have hAV_inter_len : (A ∩ V).card ≤ r / 2 := by
            have hle : (A ∩ V).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
            omega
          have hsubm := kcnfPotential_submodular F_cnf S A V
          have hminU : minPotVal F_cnf r S ≤ kcnfPotential F_cnf S (A ∪ V) :=
            minPotVal_le F_cnf r S hAV_len
          have hminI : minPotVal F_cnf r S ≤ kcnfPotential F_cnf S (A ∩ V) :=
            minPotVal_le F_cnf r S hAV_inter_len
          have heqU : kcnfPotential F_cnf S (A ∪ V) = minPotVal F_cnf r S := by
            linarith [hAspec.2, hUspec.2]
          rw [Finset.biUnion_insert, id_eq]
          simp only [minPotSets, candSets, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hAV_len, heqU⟩
        · have hU'empty : U' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU'ne
          subst hU'empty
          simpa using hUsub (Finset.mem_insert_self A ∅)
  have hcl_mem : kcnfClosure F_cnf r S ∈ minPotSets F_cnf r S :=
    hbi_closed (minPotSets F_cnf r S) (minPotSets_nonempty F_cnf r S) (Finset.Subset.refl _)
  have hspec := minPotSets_mem_spec hk hexp hS hcl_mem
  have h4S := kcnfPotential_nonpos_size_le hk hexp (le_trans hspec.1 (Nat.div_le_self r 4))
    (hspec.2 ▸ minPotVal_nonpos F_cnf r S)
  refine ⟨h4S, hspec.1, hspec.2, ?_, fun T hT => minPotVal_le F_cnf r S hT⟩
  intro T hT hTeq
  have hTmem : T ∈ minPotSets F_cnf r S := by
    simp only [minPotSets, candSets, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hT, hTeq⟩
  exact Finset.subset_biUnion_of_mem id hTmem

/-- Closure of `∅` is `∅`. -/
theorem kcnfClosure_empty {n k m r : Nat} {F_cnf : KCNF n k m}
    (hk : 3 ≤ k) (hexp : IsKCNFVertexExpander F_cnf r) :
    kcnfClosure F_cnf r ∅ = ∅ := by
  have h4 := (kcnfClosure_spec hk hexp (S := ∅) (by simp)).1
  simp only [Finset.card_empty, Nat.mul_zero, Nat.le_zero, Finset.card_eq_zero] at h4
  exact h4

/-- Monotonicity of `kcnfClosure`: `A ⊆ B → kcnfClosure F_cnf r A ⊆ kcnfClosure F_cnf r B`. -/
theorem kcnfClosure_mono {n k m r : Nat} {F_cnf : KCNF n k m}
    (hk : 3 ≤ k) (hexp : IsKCNFVertexExpander F_cnf r)
    {A B : Finset (Fin n)} (hAB : A ⊆ B) (hB : 16 * B.card ≤ r) :
    kcnfClosure F_cnf r A ⊆ kcnfClosure F_cnf r B := by
  have hA : 16 * A.card ≤ r := le_trans (Nat.mul_le_mul_left 16 (Finset.card_le_card hAB)) hB
  let T₁ := kcnfClosure F_cnf r A
  let T₂ := kcnfClosure F_cnf r B
  have hspecA := kcnfClosure_spec hk hexp hA
  have hspecB := kcnfClosure_spec hk hexp hB
  let Tu := T₁ ∪ T₂
  let Ti := T₁ ∩ T₂
  have hTu_len : Tu.card ≤ r / 2 := by
    have : Tu.card ≤ T₁.card + T₂.card := Finset.card_union_le T₁ T₂
    have : T₁.card ≤ r / 4 := hspecA.2.1
    have : T₂.card ≤ r / 4 := hspecB.2.1
    omega
  have hTi_len : Ti.card ≤ r / 2 := by
    have hTiA : Ti.card ≤ T₁.card := Finset.card_le_card Finset.inter_subset_left
    have hA4 : T₁.card ≤ r / 4 := hspecA.2.1
    omega
  have hphiA_le : kcnfPotential F_cnf A T₁ ≤ kcnfPotential F_cnf A Ti := by
    rw [hspecA.2.2.1]
    exact hspecA.2.2.2.2 Ti hTi_len
  -- Set inclusion `(N(Tu) \ B) \ (N(T₂) \ B) ⊆ (N(T₁) \ A) \ (N(Ti) \ A)`
  have hdiff_sub : (kcnfSetVars F_cnf Tu \ B) \ (kcnfSetVars F_cnf T₂ \ B) ⊆
      (kcnfSetVars F_cnf T₁ \ A) \ (kcnfSetVars F_cnf Ti \ A) := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    have hv1 := Finset.mem_sdiff.mp hv.1
    have hvTu : v ∈ kcnfSetVars F_cnf Tu := hv1.1
    have hvB : v ∉ B := hv1.2
    have hvT₂ : v ∉ kcnfSetVars F_cnf T₂ := fun h => hv.2 (Finset.mem_sdiff.mpr ⟨h, hvB⟩)
    have hvT₁ : v ∈ kcnfSetVars F_cnf T₁ := by
      dsimp only [Tu] at hvTu
      rw [kcnfSetVars_union, Finset.mem_union] at hvTu
      exact hvTu.elim id fun h => absurd h hvT₂
    have hvA : v ∉ A := fun h => hvB (hAB h)
    have hvTi : v ∉ kcnfSetVars F_cnf Ti := fun h =>
      hvT₂ (kcnfSetVars_mono F_cnf Finset.inter_subset_right h)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvT₁, hvA⟩,
      fun h => hvTi (Finset.mem_sdiff.mp h).1⟩
  have hcard_vars_diff :
      ((kcnfSetVars F_cnf Tu \ B).card : Int) - ((kcnfSetVars F_cnf T₂ \ B).card : Int) ≤
      ((kcnfSetVars F_cnf T₁ \ A).card : Int) - ((kcnfSetVars F_cnf Ti \ A).card : Int) := by
    have hsub1 : kcnfSetVars F_cnf T₂ \ B ⊆ kcnfSetVars F_cnf Tu \ B :=
      Finset.sdiff_subset_sdiff (kcnfSetVars_mono F_cnf Finset.subset_union_right) (Finset.Subset.refl _)
    have hsub2 : kcnfSetVars F_cnf Ti \ A ⊆ kcnfSetVars F_cnf T₁ \ A :=
      Finset.sdiff_subset_sdiff (kcnfSetVars_mono F_cnf Finset.inter_subset_left) (Finset.Subset.refl _)
    have hcard_sdiff_sub : ∀ {s t : Finset (Fin n)}, t ⊆ s → (s \ t).card = s.card - t.card := by
      intro s t hts
      have hunion : (s \ t) ∪ t = s := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => hts h2),
          fun hx => if hxt : x ∈ t then Or.inr hxt else Or.inl ⟨hx, hxt⟩⟩
      have hc := Finset.card_union_of_disjoint (s := s \ t) (t := t) disjoint_sdiff_self_left
      rw [hunion] at hc
      omega
    have hle := Finset.card_le_card hdiff_sub
    rw [hcard_sdiff_sub hsub1, hcard_sdiff_sub hsub2] at hle
    have hc1 : (kcnfSetVars F_cnf T₂ \ B).card ≤ (kcnfSetVars F_cnf Tu \ B).card :=
      Finset.card_le_card hsub1
    have hc2 : (kcnfSetVars F_cnf Ti \ A).card ≤ (kcnfSetVars F_cnf T₁ \ A).card :=
      Finset.card_le_card hsub2
    omega
  have hcard_T_diff : (Tu.card : Int) - (T₂.card : Int) = (T₁.card : Int) - (Ti.card : Int) := by
    have := Finset.card_union_add_card_inter T₁ T₂
    have hZ : ((T₁ ∪ T₂).card : Int) + ((T₁ ∩ T₂).card : Int) = (T₁.card : Int) + (T₂.card : Int) := by
      exact_mod_cast this
    dsimp only [Tu, Ti]
    linarith
  have hphiB_le : kcnfPotential F_cnf B Tu ≤ kcnfPotential F_cnf B T₂ := by
    dsimp only [kcnfPotential] at hphiA_le ⊢
    have hmul_T : (4 * (k : Int) + 1) * (Tu.card : Int) - (4 * (k : Int) + 1) * (T₂.card : Int) =
        (4 * (k : Int) + 1) * (T₁.card : Int) - (4 * (k : Int) + 1) * (Ti.card : Int) := by
      rw [← mul_sub, hcard_T_diff, mul_sub]
    linarith only [hphiA_le, hcard_vars_diff, hmul_T]
  have hphiB_min : kcnfPotential F_cnf B Tu = minPotVal F_cnf r B := by
    have h1 := hspecB.2.2.2.2 Tu hTu_len
    have h2 : kcnfPotential F_cnf B T₂ = minPotVal F_cnf r B := hspecB.2.2.1
    omega
  have hTu_sub : Tu ⊆ T₂ := hspecB.2.2.2.1 Tu hTu_len hphiB_min
  exact Finset.Subset.trans Finset.subset_union_left hTu_sub

/-- Expansion strictly outside `kcnfClosure F_cnf r S`: every nonempty `T' : Finset (Fin m)`
disjoint from `cl(S)` with `T'.card ≤ r / 4` satisfies
`(4 * k + 1) * T'.card < 8 * (kcnfSetVars F_cnf T' \ (S ∪ kcnfSetVars F_cnf (kcnfClosure F_cnf r S))).card`. -/
theorem kcnfClosure_outside_vertex_expansion {n k m r : Nat} {F_cnf : KCNF n k m}
    (hk : 3 ≤ k) (hexp : IsKCNFVertexExpander F_cnf r)
    {S : Finset (Fin n)} (hS : 16 * S.card ≤ r)
    {T' : Finset (Fin m)} (hT'ne : T'.Nonempty) (hT'r : T'.card ≤ r / 4)
    (hdisj : Disjoint T' (kcnfClosure F_cnf r S)) :
    (4 * k + 1) * T'.card <
      8 * (kcnfSetVars F_cnf T' \ (S ∪ kcnfSetVars F_cnf (kcnfClosure F_cnf r S))).card := by
  let clS := kcnfClosure F_cnf r S
  have hspec := kcnfClosure_spec hk hexp hS
  let U := clS ∪ T'
  have hUr : U.card ≤ r / 2 := by
    change (clS ∪ T').card ≤ r / 2
    have := Finset.card_union_le clS T'
    have hcl : clS.card ≤ r / 4 := hspec.2.1
    omega
  have hU_not_sub : ¬ U ⊆ clS := by
    intro hsub
    rcases hT'ne with ⟨i, hi⟩
    have hmem := hsub (Finset.mem_union_right _ hi)
    exact (Finset.disjoint_left.mp hdisj) hi hmem
  have hpot_strict : kcnfPotential F_cnf S clS < kcnfPotential F_cnf S U := by
    have hle := hspec.2.2.2.2 U hUr
    rw [← hspec.2.2.1] at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      apply hU_not_sub
      exact hspec.2.2.2.1 U hUr (heq.symm.trans hspec.2.2.1)
  have hU_card : U.card = clS.card + T'.card := Finset.card_union_of_disjoint hdisj.symm
  have hvars_eq : kcnfSetVars F_cnf U \ S =
      (kcnfSetVars F_cnf clS \ S) ∪
        (kcnfSetVars F_cnf T' \ (S ∪ kcnfSetVars F_cnf clS)) := by
    ext v
    simp only [U, kcnfSetVars_union, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h, hvS⟩ => h.elim (fun h1 => Or.inl ⟨h1, hvS⟩)
        (fun h2 => if h1 : v ∈ kcnfSetVars F_cnf clS then Or.inl ⟨h1, hvS⟩
          else Or.inr ⟨h2, fun ho => ho.elim hvS h1⟩),
      fun h => h.elim (fun ⟨h1, hvS⟩ => ⟨Or.inl h1, hvS⟩)
        (fun ⟨h2, hnot⟩ => ⟨Or.inr h2, fun hvS => hnot (Or.inl hvS)⟩)⟩
  have hvars_card : (kcnfSetVars F_cnf U \ S).card ≤
      (kcnfSetVars F_cnf clS \ S).card +
        (kcnfSetVars F_cnf T' \ (S ∪ kcnfSetVars F_cnf clS)).card := by
    rw [hvars_eq]
    exact Finset.card_union_le _ _
  have hZ : (4 * (k : Int) + 1) * (T'.card : Int) <
      (8 : Int) * ((kcnfSetVars F_cnf T' \ (S ∪ kcnfSetVars F_cnf clS)).card : Int) := by
    dsimp only [kcnfPotential] at hpot_strict
    have h1 : (U.card : Int) = (clS.card : Int) + (T'.card : Int) := by exact_mod_cast hU_card
    have h1m : (4 * (k : Int) + 1) * (U.card : Int) =
        (4 * (k : Int) + 1) * (clS.card : Int) + (4 * (k : Int) + 1) * (T'.card : Int) := by
      rw [h1, mul_add]
    have h2 : ((kcnfSetVars F_cnf U \ S).card : Int) ≤
        ((kcnfSetVars F_cnf clS \ S).card : Int) +
          ((kcnfSetVars F_cnf T' \ (S ∪ kcnfSetVars F_cnf clS)).card : Int) := by
      exact_mod_cast hvars_card
    linarith only [hpot_strict, h1m, h2]
  exact_mod_cast hZ

/-- Unique variable boundary avoiding `V : Finset (Fin n)`: columns `v ∉ V` incident to
EXACTLY one clause in `T`. -/
def kcnfUniqueVarsOutside {n k m : Nat} (F_cnf : KCNF n k m)
    (T : Finset (Fin m)) (V : Finset (Fin n)) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun v =>
    v ∉ V ∧ (T.filter (fun i => v ∈ kcnfRowVars F_cnf i)).card = 1)

private theorem two_mul_ge1_le_eq1_plus_deg (d : Nat) :
    2 * (if 1 ≤ d then 1 else 0) ≤ (if d = 1 then 1 else 0) + d := by
  cases d with
  | zero => simp
  | succ k => cases k with | zero => simp | succ k' => simp

/-- Any nonempty clause subset `T' : Finset (Fin m)` satisfying
`(4 * k + 1) * T'.card ≤ 8 * (kcnfSetVars F_cnf T' \ V).card` possesses at least one unique-neighbor
variable `v ∈ kcnfUniqueVarsOutside F_cnf T' V`. -/
theorem kcnfUniqueVarsOutside_nonempty {n k m : Nat} (F_cnf : KCNF n k m)
    (T' : Finset (Fin m)) (V : Finset (Fin n)) (hT'ne : T'.Nonempty)
    (hexp : (4 * k + 1) * T'.card ≤ 8 * (kcnfSetVars F_cnf T' \ V).card) :
    (kcnfUniqueVarsOutside F_cnf T' V).Nonempty := by
  classical
  let colDeg : Fin n → Nat := fun v => (T'.filter (fun i => v ∈ kcnfRowVars F_cnf i)).card
  have hsum_deg : (∑ v ∈ (kcnfSetVars F_cnf T' \ V), colDeg v) ≤ k * T'.card := by
    calc ∑ v ∈ (kcnfSetVars F_cnf T' \ V), colDeg v
        ≤ ∑ v : Fin n, colDeg v := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = ∑ v : Fin n, ∑ i ∈ T', if v ∈ kcnfRowVars F_cnf i then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [colDeg, Finset.card_filter]
      _ = ∑ i ∈ T', ∑ v : Fin n, (if v ∈ kcnfRowVars F_cnf i then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ i ∈ T', (kcnfRowVars F_cnf i).card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Finset.card_filter]
      _ ≤ ∑ _i ∈ T', k := Finset.sum_le_sum fun i _ => kcnfRowVars_card_le F_cnf i
      _ = k * T'.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have h2_le : 2 * (kcnfSetVars F_cnf T' \ V).card ≤
      (kcnfUniqueVarsOutside F_cnf T' V).card + k * T'.card := by
    have h1 : 2 * (kcnfSetVars F_cnf T' \ V).card =
        ∑ _v ∈ (kcnfSetVars F_cnf T' \ V), 2 := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have h2 : ∀ v ∈ kcnfSetVars F_cnf T' \ V,
        2 ≤ (if v ∈ kcnfUniqueVarsOutside F_cnf T' V then 1 else 0) + colDeg v := by
      intro v hv
      rw [Finset.mem_sdiff, mem_kcnfSetVars_iff] at hv
      obtain ⟨⟨i, hi, r, rfl⟩, hvV⟩ := hv
      have hpos : 1 ≤ colDeg (F_cnf i r).var := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi,
        Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩⟩
      have hmemU : (F_cnf i r).var ∈ kcnfUniqueVarsOutside F_cnf T' V ↔
          colDeg (F_cnf i r).var = 1 := by
        simp [kcnfUniqueVarsOutside, colDeg, hvV]
      have hite := two_mul_ge1_le_eq1_plus_deg (colDeg (F_cnf i r).var)
      have hpos_ite : (if 1 ≤ colDeg (F_cnf i r).var then 1 else 0) = 1 := by simp [hpos]
      rw [hpos_ite] at hite
      by_cases h1eq : colDeg (F_cnf i r).var = 1
      · have hm : (F_cnf i r).var ∈ kcnfUniqueVarsOutside F_cnf T' V := hmemU.mpr h1eq
        simp [hm, h1eq]
      · have h2d : 2 ≤ colDeg (F_cnf i r).var := by omega
        omega
    have hsum2 := Finset.sum_le_sum h2
    rw [← h1, Finset.sum_add_distrib] at hsum2
    have huniq_sub : kcnfUniqueVarsOutside F_cnf T' V ⊆ kcnfSetVars F_cnf T' \ V := by
      intro v hv
      simp only [kcnfUniqueVarsOutside, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have h1 : ∃ i ∈ T', v ∈ kcnfRowVars F_cnf i := by
        have hpos : (T'.filter (fun i => v ∈ kcnfRowVars F_cnf i)).Nonempty :=
          Finset.card_pos.mp (by omega)
        rcases hpos with ⟨i, hi⟩
        exact ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
      rcases h1 with ⟨i, hiT, hvi⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hiT, hvi⟩, hv.1⟩
    have hcard_uniq : (∑ v ∈ kcnfSetVars F_cnf T' \ V,
        (if v ∈ kcnfUniqueVarsOutside F_cnf T' V then 1 else 0)) =
        (kcnfUniqueVarsOutside F_cnf T' V).card := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr huniq_sub]
      simp
    rw [hcard_uniq] at hsum2
    exact le_trans hsum2 (Nat.add_le_add_left hsum_deg _)
  have hT'pos : 1 ≤ T'.card := Finset.card_pos.mpr hT'ne
  have hmul : (4 * k + 1) * T'.card = 4 * (k * T'.card) + T'.card := by ring
  rw [hmul] at hexp
  have h8 : 8 * (kcnfUniqueVarsOutside F_cnf T' V).card ≥ 2 * T'.card := by omega
  have hpos_u : 0 < (kcnfUniqueVarsOutside F_cnf T' V).card := by omega
  exact Finset.card_pos.mp hpos_u

/-- Extended variable boundary `V_S := S ∪ kcnfSetVars F_cnf (kcnfClosure F_cnf r S)`. -/
noncomputable def kcnfClosureVars {n k m : Nat} (F_cnf : KCNF n k m) (r : Nat)
    (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ kcnfSetVars F_cnf (kcnfClosure F_cnf r S)

private theorem kcnfClosureVars_card_le {n k m r : Nat} {F_cnf : KCNF n k m}
    (hk : 3 ≤ k) (hexp : IsKCNFVertexExpander F_cnf r)
    {S : Finset (Fin n)} (hS : 16 * S.card ≤ r) :
    (kcnfClosureVars F_cnf r S).card ≤ (4 * k + 1) * S.card := by
  have hcl := (kcnfClosure_spec hk hexp hS).1
  have hnv := kcnfSetVars_card_le F_cnf (kcnfClosure F_cnf r S)
  calc (kcnfClosureVars F_cnf r S).card
      ≤ S.card + (kcnfSetVars F_cnf (kcnfClosure F_cnf r S)).card := Finset.card_union_le _ _
    _ ≤ S.card + k * (kcnfClosure F_cnf r S).card := Nat.add_le_add_left hnv _
    _ ≤ S.card + k * (4 * S.card) := Nat.add_le_add_left (Nat.mul_le_mul_left k hcl) _
    _ = (4 * k + 1) * S.card := by ring

/-- Closure absorption `cl(V_A ∪ {v}) = cl(A ∪ {v})` (and `cl(V_A) = cl(A)`) whenever
`16 * (4 * k + 1) * (A.card + 1) ≤ r` (or `v ∈ A` / singleton). -/
theorem kcnfClosure_vars_insert_eq {n k m r : Nat} {F_cnf : KCNF n k m}
    (hk : 3 ≤ k) (hexp : IsKCNFVertexExpander F_cnf r)
    {A : Finset (Fin n)} {v : Fin n}
    (hbound : 16 * ((4 * k + 1) * A.card + 1) ≤ r) :
    kcnfClosure F_cnf r (kcnfClosureVars F_cnf r A ∪ {v}) = kcnfClosure F_cnf r (A ∪ {v}) := by
  have hA16 : 16 * A.card ≤ r := by
    have h1 : A.card ≤ (4 * k + 1) * A.card + 1 := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_succ _)
    omega
  have hVA16 : 16 * (kcnfClosureVars F_cnf r A ∪ {v}).card ≤ r := by
    have h1 := kcnfClosureVars_card_le hk hexp hA16
    have h2 : (kcnfClosureVars F_cnf r A ∪ {v}).card ≤ (kcnfClosureVars F_cnf r A).card + 1 :=
      le_trans (Finset.card_union_le _ _) (by simp)
    omega
  have hAv16 : 16 * (A ∪ {v}).card ≤ r := by
    have hsub : A ∪ {v} ⊆ kcnfClosureVars F_cnf r A ∪ {v} :=
      Finset.union_subset_union_left Finset.subset_union_left
    exact le_trans (Nat.mul_le_mul_left 16 (Finset.card_le_card hsub)) hVA16
  have hsub_le : kcnfClosure F_cnf r (A ∪ {v}) ⊆
      kcnfClosure F_cnf r (kcnfClosureVars F_cnf r A ∪ {v}) :=
    kcnfClosure_mono hk hexp (Finset.union_subset_union_left Finset.subset_union_left) hVA16
  apply Finset.Subset.antisymm _ hsub_le
  by_contra hnot
  let T1 := kcnfClosure F_cnf r (A ∪ {v})
  let T2 := kcnfClosure F_cnf r (kcnfClosureVars F_cnf r A ∪ {v})
  let T' := T2 \ T1
  have hT'ne : T'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hnot (Finset.sdiff_eq_empty_iff_subset.mp hemp)
  have hdisj : Disjoint T' T1 := disjoint_sdiff_self_left
  have hspec2 := kcnfClosure_spec hk hexp hVA16
  have hT'r : T'.card ≤ r / 4 :=
    le_trans (Finset.card_le_card Finset.sdiff_subset) hspec2.2.1
  have hout := kcnfClosure_outside_vertex_expansion hk hexp hAv16 hT'ne hT'r hdisj
  -- Note `kcnfClosure F_cnf r A ⊆ T1`, so `(V_A ∪ {v}) ∪ N(T1) = (A ∪ {v}) ∪ N(T1)`.
  have hA_sub_Av : kcnfClosure F_cnf r A ⊆ T1 :=
    kcnfClosure_mono hk hexp Finset.subset_union_left hAv16
  have hN_sub : kcnfSetVars F_cnf (kcnfClosure F_cnf r A) ⊆ kcnfSetVars F_cnf T1 :=
    kcnfSetVars_mono F_cnf hA_sub_Av
  have hV_eq : (kcnfClosureVars F_cnf r A ∪ {v}) ∪ kcnfSetVars F_cnf T1 =
      (A ∪ {v}) ∪ kcnfSetVars F_cnf T1 := by
    ext w
    simp only [kcnfClosureVars, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (((hwA | hwNA) | hwv) | hwNT1)
      · exact Or.inl (Or.inl hwA)
      · exact Or.inr (hN_sub hwNA)
      · exact Or.inl (Or.inr hwv)
      · exact Or.inr hwNT1
    · rintro ((hwA | hwv) | hwNT1)
      · exact Or.inl (Or.inl (Or.inl hwA))
      · exact Or.inl (Or.inr hwv)
      · exact Or.inr hwNT1
  have hT2_eq : T2 = T1 ∪ T' := (Finset.union_sdiff_of_subset hsub_le).symm
  have hvars_eq : kcnfSetVars F_cnf T2 \ (kcnfClosureVars F_cnf r A ∪ {v}) =
      (kcnfSetVars F_cnf T1 \ (kcnfClosureVars F_cnf r A ∪ {v})) ∪
        (kcnfSetVars F_cnf T' \ ((A ∪ {v}) ∪ kcnfSetVars F_cnf T1)) := by
    rw [← hV_eq]
    ext w
    simp only [hT2_eq, kcnfSetVars_union, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h, hwV⟩ => h.elim (fun h1 => Or.inl ⟨h1, hwV⟩)
        (fun h2 => if h1 : w ∈ kcnfSetVars F_cnf T1 then Or.inl ⟨h1, hwV⟩
          else Or.inr ⟨h2, fun ho => ho.elim hwV h1⟩),
      fun h => h.elim (fun ⟨h1, hwV⟩ => ⟨Or.inl h1, hwV⟩)
        (fun ⟨h2, hnot⟩ => ⟨Or.inr h2, fun hwV => hnot (Or.inl hwV)⟩)⟩
  have hdisj_vars : Disjoint (kcnfSetVars F_cnf T1 \ (kcnfClosureVars F_cnf r A ∪ {v}))
      (kcnfSetVars F_cnf T' \ ((A ∪ {v}) ∪ kcnfSetVars F_cnf T1)) :=
    Finset.disjoint_left.mpr fun _ hw1 hw2 =>
      (Finset.mem_sdiff.mp hw2).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hw1).1)
  have hvars_card : (kcnfSetVars F_cnf T2 \ (kcnfClosureVars F_cnf r A ∪ {v})).card =
      (kcnfSetVars F_cnf T1 \ (kcnfClosureVars F_cnf r A ∪ {v})).card +
        (kcnfSetVars F_cnf T' \ ((A ∪ {v}) ∪ kcnfSetVars F_cnf T1)).card := by
    rw [hvars_eq]
    exact Finset.card_union_of_disjoint hdisj_vars
  have hT2_card : T2.card = T1.card + T'.card := by
    rw [hT2_eq]
    exact Finset.card_union_of_disjoint hdisj.symm
  have hpot_lt : kcnfPotential F_cnf (kcnfClosureVars F_cnf r A ∪ {v}) T1 <
      kcnfPotential F_cnf (kcnfClosureVars F_cnf r A ∪ {v}) T2 := by
    dsimp only [kcnfPotential]
    have h1 : (T2.card : Int) = (T1.card : Int) + (T'.card : Int) := by exact_mod_cast hT2_card
    have h1m : (4 * (k : Int) + 1) * (T2.card : Int) =
        (4 * (k : Int) + 1) * (T1.card : Int) + (4 * (k : Int) + 1) * (T'.card : Int) := by
      rw [h1, mul_add]
    have h2 : ((kcnfSetVars F_cnf T2 \ (kcnfClosureVars F_cnf r A ∪ {v})).card : Int) =
        ((kcnfSetVars F_cnf T1 \ (kcnfClosureVars F_cnf r A ∪ {v})).card : Int) +
          ((kcnfSetVars F_cnf T' \ ((A ∪ {v}) ∪ kcnfSetVars F_cnf T1)).card : Int) := by
      exact_mod_cast hvars_card
    have houtZ : (4 * (k : Int) + 1) * (T'.card : Int) <
        (8 : Int) * ((kcnfSetVars F_cnf T' \ ((A ∪ {v}) ∪ kcnfSetVars F_cnf T1)).card : Int) := by
      exact_mod_cast hout
    linarith only [h1m, h2, houtZ]
  have hT1_len : T1.card ≤ r / 2 :=
    le_trans (kcnfClosure_spec hk hexp hAv16).2.1 (by omega)
  have hmin2 := hspec2.2.2.2.2 T1 hT1_len
  rw [← hspec2.2.2.1] at hmin2
  linarith only [hpot_lt, hmin2]

/-- Absorption `cl(V_A) = cl(A)` whenever `16 * (4 * k + 1) * A.card ≤ r`. -/
theorem kcnfClosure_vars_eq {n k m r : Nat} {F_cnf : KCNF n k m}
    (hk : 3 ≤ k) (hexp : IsKCNFVertexExpander F_cnf r)
    {A : Finset (Fin n)} (hbound : 16 * ((4 * k + 1) * A.card) ≤ r) :
    kcnfClosure F_cnf r (kcnfClosureVars F_cnf r A) = kcnfClosure F_cnf r A := by
  by_cases hAne : A.Nonempty
  · rcases hAne with ⟨v, hv⟩
    have hv_A : A ∪ {v} = A := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hv)
    have hv_VA : kcnfClosureVars F_cnf r A ∪ {v} = kcnfClosureVars F_cnf r A :=
      Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hv))
    by_cases h1 : 16 * ((4 * k + 1) * A.card + 1) ≤ r
    · have := kcnfClosure_vars_insert_eq hk hexp h1 (v := v)
      rwa [hv_A, hv_VA] at this
    · -- Even without `+ 1`, `cl(V_A) \ cl(A) = ∅` follows by the exact same direct comparison
      have hA16 : 16 * A.card ≤ r := by
        have : A.card ≤ (4 * k + 1) * A.card := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hVA16 : 16 * (kcnfClosureVars F_cnf r A).card ≤ r := by
        have := kcnfClosureVars_card_le hk hexp hA16
        omega
      have hsub : kcnfClosure F_cnf r A ⊆ kcnfClosure F_cnf r (kcnfClosureVars F_cnf r A) :=
        kcnfClosure_mono hk hexp Finset.subset_union_left hVA16
      apply Finset.Subset.antisymm _ hsub
      by_contra hnot
      let T1 := kcnfClosure F_cnf r A
      let T2 := kcnfClosure F_cnf r (kcnfClosureVars F_cnf r A)
      let T' := T2 \ T1
      have hT'ne : T'.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he =>
        hnot (Finset.sdiff_eq_empty_iff_subset.mp he)
      have hdisj : Disjoint T' T1 := disjoint_sdiff_self_left
      have hspec2 := kcnfClosure_spec hk hexp hVA16
      have hT'r : T'.card ≤ r / 4 :=
        le_trans (Finset.card_le_card Finset.sdiff_subset) hspec2.2.1
      have hout := kcnfClosure_outside_vertex_expansion hk hexp hA16 hT'ne hT'r hdisj
      have hT2_eq : T2 = T1 ∪ T' := (Finset.union_sdiff_of_subset hsub).symm
      have hvars_eq : kcnfSetVars F_cnf T2 \ kcnfClosureVars F_cnf r A =
          kcnfSetVars F_cnf T' \ kcnfClosureVars F_cnf r A := by
        ext w
        simp only [hT2_eq, kcnfSetVars_union, kcnfClosureVars, Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h, hnot⟩ => ⟨h.elim (fun h1 => absurd (Or.inr h1) hnot) id, hnot⟩,
          fun ⟨h, hnot⟩ => ⟨Or.inr h, hnot⟩⟩
      have hT2_card : T2.card = T1.card + T'.card := by
        rw [hT2_eq]; exact Finset.card_union_of_disjoint hdisj.symm
      have hpot_lt : kcnfPotential F_cnf (kcnfClosureVars F_cnf r A) T1 <
          kcnfPotential F_cnf (kcnfClosureVars F_cnf r A) T2 := by
        have hN0 : (kcnfSetVars F_cnf T1 \ kcnfClosureVars F_cnf r A).card = 0 := by
          rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
          exact Finset.subset_union_right
        dsimp only [kcnfPotential]
        rw [hN0, hvars_eq, Nat.cast_zero, mul_zero, zero_sub]
        have h1' : (T2.card : Int) = (T1.card : Int) + (T'.card : Int) := by exact_mod_cast hT2_card
        have houtZ : (4 * (k : Int) + 1) * (T'.card : Int) <
            (8 : Int) * ((kcnfSetVars F_cnf T' \ kcnfClosureVars F_cnf r A).card : Int) := by
          change (4 * (k : Int) + 1) * (T'.card : Int) <
            (8 : Int) * ((kcnfSetVars F_cnf T' \ (A ∪ kcnfSetVars F_cnf T1)).card : Int)
          exact_mod_cast hout
        rw [h1', mul_add]
        linarith only [houtZ]
      have hT1_len : T1.card ≤ r / 2 :=
        le_trans (kcnfClosure_spec hk hexp hA16).2.1 (by omega)
      have hmin2 := hspec2.2.2.2.2 T1 hT1_len
      rw [← hspec2.2.2.1] at hmin2
      linarith only [hpot_lt, hmin2]
  · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
    subst hAe
    have hcl0 := kcnfClosure_empty hk hexp
    have hV0 : kcnfClosureVars F_cnf r ∅ = ∅ := by
      simp [kcnfClosureVars, hcl0, kcnfSetVars]
    rw [hV0]

/-- Every clause `i : Fin m` is absorbed into the closure of its own variables `kcnfRowVars F_cnf i`
whenever `16 * k ≤ r` and `4 * k + 1 ≤ r / 2`. -/
theorem mem_kcnfClosure_rowVars {n k m r : Nat} {F_cnf : KCNF n k m}
    (hk : 3 ≤ k) (hexp : IsKCNFVertexExpander F_cnf r)
    (hr : 16 * k ≤ r) (i : Fin m) :
    i ∈ kcnfClosure F_cnf r (kcnfRowVars F_cnf i) := by
  let S := kcnfRowVars F_cnf i
  have hS16 : 16 * S.card ≤ r :=
    le_trans (Nat.mul_le_mul_left 16 (kcnfRowVars_card_le F_cnf i)) hr
  have hspec := kcnfClosure_spec hk hexp hS16
  by_contra hnin
  let U := insert i (kcnfClosure F_cnf r S)
  have hU_len : U.card ≤ r / 2 := by
    have h1 : U.card ≤ (kcnfClosure F_cnf r S).card + 1 := Finset.card_insert_le _ _
    have h2 := hspec.2.1
    omega
  have hU_vars : kcnfSetVars F_cnf U \ S = kcnfSetVars F_cnf (kcnfClosure F_cnf r S) \ S := by
    ext v
    simp only [U, S, kcnfSetVars, Finset.biUnion_insert, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h, hvS⟩ => ⟨h.elim (fun h1 => absurd h1 hvS) id, hvS⟩,
      fun ⟨h, hvS⟩ => ⟨Or.inr h, hvS⟩⟩
  have hU_card : U.card = (kcnfClosure F_cnf r S).card + 1 := Finset.card_insert_of_notMem hnin
  have hpot_lt : kcnfPotential F_cnf S U < kcnfPotential F_cnf S (kcnfClosure F_cnf r S) := by
    dsimp only [kcnfPotential]
    rw [hU_vars]
    have h1 : (U.card : Int) = ((kcnfClosure F_cnf r S).card : Int) + 1 := by exact_mod_cast hU_card
    have hkZ : (0 : Int) < 4 * (k : Int) + 1 := by exact_mod_cast (by omega : 0 < 4 * k + 1)
    rw [h1, mul_add, mul_one]
    linarith only [hkZ]
  have hmin := hspec.2.2.2.2 U hU_len
  rw [← hspec.2.2.1] at hmin
  linarith only [hpot_lt, hmin]

/-! ## Section 2: All-Field Graded Multilinear Normal Form `remVec` & No-New-`V₁`-Pivots -/

/-- Degree-first, binary-lexicographic monomial key on squarefree variable subsets `S : Finset (Fin n)`:
`monoKey n S := S.card * 2 ^ n + ∑ v ∈ S, 2 ^ v.val`. Strictly injective and degree-respecting. -/
def monoKey (n : Nat) (S : Finset (Fin n)) : Nat :=
  S.card * 2 ^ n + ∑ v ∈ S, 2 ^ v.val

private theorem sum_range_pow2_add_one (k : Nat) :
    (∑ i ∈ Finset.range k, 2 ^ i) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, Nat.pow_succ]
      omega

private theorem sum_finset_pow2_lt {n : Nat} (S : Finset (Fin n)) :
    (∑ v ∈ S, 2 ^ v.val) < 2 ^ n := by
  have h1 : (∑ v ∈ S, 2 ^ v.val) = ∑ i ∈ S.image Fin.val, 2 ^ i := by
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact Fin.ext hab
  have hsub : S.image Fin.val ⊆ Finset.range n := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩
    exact Finset.mem_range.mpr v.isLt
  have h2 : ∑ i ∈ S.image Fin.val, 2 ^ i ≤ ∑ i ∈ Finset.range n, 2 ^ i :=
    Finset.sum_le_sum_of_subset hsub
  have h3 := sum_range_pow2_add_one n
  omega

private theorem monoKey_div_eq {n : Nat} (S : Finset (Fin n)) :
    monoKey n S / 2 ^ n = S.card := by
  dsimp only [monoKey]
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
  rw [Nat.mul_comm S.card (2 ^ n), Nat.mul_add_div hpos,
    Nat.div_eq_of_lt (sum_finset_pow2_lt S), Nat.add_zero]

private theorem monoKey_mod_eq {n : Nat} (S : Finset (Fin n)) :
    monoKey n S % 2 ^ n = ∑ v ∈ S, 2 ^ v.val := by
  dsimp only [monoKey]
  rw [Nat.mul_comm S.card (2 ^ n), Nat.mul_add_mod, Nat.mod_eq_of_lt (sum_finset_pow2_lt S)]

private theorem sum_pow2_inj {n : Nat} {S₁ S₂ : Finset (Fin n)}
    (heq : (∑ v ∈ S₁, 2 ^ v.val) = ∑ v ∈ S₂, 2 ^ v.val) : S₁ = S₂ := by
  by_contra hne
  let D := (S₁ \ S₂) ∪ (S₂ \ S₁)
  have hDne : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hDe
    apply hne
    have h12 : S₁ \ S₂ = ∅ := Finset.subset_empty.mp
      (Finset.Subset.trans Finset.subset_union_left (le_of_eq hDe))
    have h21 : S₂ \ S₁ = ∅ := Finset.subset_empty.mp
      (Finset.Subset.trans Finset.subset_union_right (le_of_eq hDe))
    exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h12)
      (Finset.sdiff_eq_empty_iff_subset.mp h21)
  obtain ⟨m₀, hm₀D, hm₀_max⟩ := Finset.exists_max_image D Fin.val hDne
  have hsplit1 : (∑ v ∈ S₁, 2 ^ v.val) =
      (∑ v ∈ S₁ ∩ S₂, 2 ^ v.val) + ∑ v ∈ S₁ \ S₂, 2 ^ v.val := by
    have hunion : (S₁ ∩ S₂) ∪ (S₁ \ S₂) = S₁ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => h2.1),
        fun h => if h2 : v ∈ S₂ then Or.inl ⟨h, h2⟩ else Or.inr ⟨h, h2⟩⟩
    have hdisj : Disjoint (S₁ ∩ S₂) (S₁ \ S₂) := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    rw [← Finset.sum_union hdisj, hunion]
  have hsplit2 : (∑ v ∈ S₂, 2 ^ v.val) =
      (∑ v ∈ S₁ ∩ S₂, 2 ^ v.val) + ∑ v ∈ S₂ \ S₁, 2 ^ v.val := by
    have hunion : (S₁ ∩ S₂) ∪ (S₂ \ S₁) = S₂ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun h => h.elim (fun h1 => h1.2) (fun h2 => h2.1),
        fun h => if h1 : v ∈ S₁ then Or.inl ⟨h1, h⟩ else Or.inr ⟨h, h1⟩⟩
    have hdisj : Disjoint (S₁ ∩ S₂) (S₂ \ S₁) := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    rw [← Finset.sum_union hdisj, hunion]
  have hdiff_eq : (∑ v ∈ S₁ \ S₂, 2 ^ v.val) = ∑ v ∈ S₂ \ S₁, 2 ^ v.val := by
    rw [hsplit1, hsplit2] at heq
    omega
  have bound_pow2 : ∀ (T : Finset (Fin n)), m₀ ∉ T → (∀ u ∈ T, u.val ≤ m₀.val) →
      (∑ u ∈ T, 2 ^ u.val) < 2 ^ m₀.val := by
    intro T hmT hle
    have himg : (∑ u ∈ T, 2 ^ u.val) = ∑ j ∈ T.image Fin.val, 2 ^ j := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact Fin.ext hab
    have hsub : T.image Fin.val ⊆ Finset.range m₀.val := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨u, huT, rfl⟩
      have h1 := hle u huT
      have hne' : u.val ≠ m₀.val := fun he => hmT (by convert huT; exact Fin.ext he.symm)
      exact Finset.mem_range.mpr (Nat.lt_of_le_of_ne h1 hne')
    have hs := Finset.sum_le_sum_of_subset (f := fun j => 2 ^ j) hsub
    have hpow := sum_range_pow2_add_one m₀.val
    omega
  rcases Finset.mem_union.mp hm₀D with hm12 | hm21
  · have hge : 2 ^ m₀.val ≤ ∑ v ∈ S₁ \ S₂, 2 ^ v.val :=
      Finset.single_le_sum (f := fun v : Fin n => 2 ^ v.val) (fun _ _ => Nat.zero_le _) hm12
    have hlt := bound_pow2 (S₂ \ S₁) (fun h => (Finset.mem_sdiff.mp hm12).2 (Finset.mem_sdiff.mp h).1)
      fun u hu => hm₀_max u (Finset.mem_union_right _ hu)
    omega
  · have hge : 2 ^ m₀.val ≤ ∑ v ∈ S₂ \ S₁, 2 ^ v.val :=
      Finset.single_le_sum (f := fun v : Fin n => 2 ^ v.val) (fun _ _ => Nat.zero_le _) hm21
    have hlt := bound_pow2 (S₁ \ S₂) (fun h => (Finset.mem_sdiff.mp hm21).2 (Finset.mem_sdiff.mp h).1)
      fun u hu => hm₀_max u (Finset.mem_union_left _ hu)
    omega

/-- `monoKey n` is strictly injective on `Finset (Fin n)`. -/
theorem monoKey_inj {n : Nat} {S₁ S₂ : Finset (Fin n)}
    (h : monoKey n S₁ = monoKey n S₂) : S₁ = S₂ := by
  have hm : monoKey n S₁ % 2 ^ n = monoKey n S₂ % 2 ^ n := congrArg (· % 2 ^ n) h
  rw [monoKey_mod_eq, monoKey_mod_eq] at hm
  exact sum_pow2_inj hm

/-- `monoKey n S₁ ≤ monoKey n S₂ → S₁.card ≤ S₂.card`. -/
theorem monoKey_card_le_of_le {n : Nat} {S₁ S₂ : Finset (Fin n)}
    (h : monoKey n S₁ ≤ monoKey n S₂) : S₁.card ≤ S₂.card := by
  rw [← monoKey_div_eq S₁, ← monoKey_div_eq S₂]
  exact Nat.div_le_div_right h

/-- `S₁.card < S₂.card → monoKey n S₁ < monoKey n S₂`. -/
theorem monoKey_lt_of_card_lt {n : Nat} {S₁ S₂ : Finset (Fin n)}
    (h : S₁.card < S₂.card) : monoKey n S₁ < monoKey n S₂ := by
  dsimp only [monoKey]
  have hlt := sum_finset_pow2_lt S₁
  have h1 : S₁.card * 2 ^ n + ∑ v ∈ S₁, 2 ^ v.val < (S₁.card + 1) * 2 ^ n := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2 : (S₁.card + 1) * 2 ^ n ≤ S₂.card * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) h
  omega

/-- Boolean indicator of a multilinear monomial `∏_{v ∈ S} x_v` on truth assignment `α`. -/
def monoEvalBool {n : Nat} (S : Finset (Fin n)) (α : Assignment n) : Bool :=
  decide (∀ v ∈ S, α v = true)

/-- Evaluation of a coefficient-indexed multilinear polynomial `c : Finset (Fin n) → F`
on Boolean truth assignment `α : Assignment n`. -/
noncomputable def evalMV (F : Type) [Field F] {n : Nat}
    (c : Finset (Fin n) → F) (α : Assignment n) : F :=
  ∑ S : Finset (Fin n), if monoEvalBool S α then c S else 0

/-- Standard basis vector `unitVec F S` corresponding to the single monomial `∏_{v ∈ S} x_v`. -/
noncomputable def unitVec (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) : Finset (Fin n) → F :=
  fun T => if T = S then 1 else 0

private theorem evalMV_zero (F : Type) [Field F] {n : Nat} (α : Assignment n) :
    evalMV F (0 : Finset (Fin n) → F) α = 0 := by
  simp [evalMV]

private theorem evalMV_add (F : Type) [Field F] {n : Nat}
    (c₁ c₂ : Finset (Fin n) → F) (α : Assignment n) :
    evalMV F (c₁ + c₂) α = evalMV F c₁ α + evalMV F c₂ α := by
  dsimp only [evalMV]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : monoEvalBool S α = true <;> simp [h]

private theorem evalMV_neg (F : Type) [Field F] {n : Nat}
    (c : Finset (Fin n) → F) (α : Assignment n) :
    evalMV F (-c) α = -evalMV F c α := by
  dsimp only [evalMV]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : monoEvalBool S α = true <;> simp [h]

private theorem evalMV_sub (F : Type) [Field F] {n : Nat}
    (c₁ c₂ : Finset (Fin n) → F) (α : Assignment n) :
    evalMV F (c₁ - c₂) α = evalMV F c₁ α - evalMV F c₂ α := by
  rw [sub_eq_add_neg, evalMV_add, evalMV_neg, sub_eq_add_neg]

private theorem evalMV_smul (F : Type) [Field F] {n : Nat}
    (a : F) (c : Finset (Fin n) → F) (α : Assignment n) :
    evalMV F (a • c) α = a * evalMV F c α := by
  dsimp only [evalMV]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : monoEvalBool S α = true <;> simp [h]

private theorem evalMV_sum {ι : Type} (F : Type) [Field F] {n : Nat}
    (s : Finset ι) (f : ι → Finset (Fin n) → F) (α : Assignment n) :
    evalMV F (∑ i ∈ s, f i) α = ∑ i ∈ s, evalMV F (f i) α := by
  classical
  induction s using Finset.induction with
  | empty => simp [evalMV_zero]
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalMV_add, ih]

private theorem evalMV_unitVec (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) (α : Assignment n) :
    evalMV F (unitVec F S) α = if monoEvalBool S α then 1 else 0 := by
  dsimp only [evalMV, unitVec]
  have heq : ∀ T : Finset (Fin n),
      (if monoEvalBool T α then (if T = S then (1 : F) else 0) else 0) =
        if T = S then (if monoEvalBool S α then (1 : F) else 0) else 0 := by
    intro T
    by_cases hT : T = S
    · subst hT; simp
    · simp [hT]
  rw [Finset.sum_congr rfl fun T _ => heq T, Finset.sum_ite_eq']
  simp

/-- Squarefree exponent vector `Fin n →₀ Nat` representing `∏_{v ∈ S} x_v`. -/
noncomputable def monoOfFinset {n : Nat} (S : Finset (Fin n)) : Fin n →₀ Nat :=
  ∑ v ∈ S, Finsupp.single v 1

private theorem monoOfFinset_apply {n : Nat} (S : Finset (Fin n)) (v : Fin n) :
    monoOfFinset S v = if v ∈ S then 1 else 0 := by
  classical
  induction S using Finset.induction with
  | empty => simp [monoOfFinset]
  | @insert a t ha ih =>
      simp only [monoOfFinset, Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply] at ih ⊢
      rw [Finsupp.single_apply, ih]
      by_cases hva : a = v <;> by_cases hvt : v ∈ t
      · exfalso; exact ha (hva ▸ hvt)
      · subst hva; simp [hvt]
      · simp [hva, hvt, Finset.mem_insert]
      · have hva' : v ≠ a := fun h => hva h.symm
        simp [hva, hva', hvt, Finset.mem_insert]

private theorem monoOfFinset_inj {n : Nat} {S₁ S₂ : Finset (Fin n)} :
    monoOfFinset S₁ = monoOfFinset S₂ ↔ S₁ = S₂ := by
  constructor
  · intro h
    ext v
    have h1 := congrFun (congrArg DFunLike.coe h) v
    rw [monoOfFinset_apply, monoOfFinset_apply] at h1
    by_cases hv1 : v ∈ S₁ <;> by_cases hv2 : v ∈ S₂ <;> simp_all
  · rintro rfl; rfl

private theorem clampMono_eq_monoOfFinset_support {n : Nat} (μ : Fin n →₀ Nat) :
    clampMono μ = monoOfFinset μ.support := by
  ext v
  rw [clampMono_apply, monoOfFinset_apply]
  by_cases hv : μ v = 0 <;> simp [hv, Finsupp.mem_support_iff]

private theorem clampMono_monoOfFinset {n : Nat} (S : Finset (Fin n)) :
    clampMono (monoOfFinset S) = monoOfFinset S := by
  ext v
  rw [clampMono_apply, monoOfFinset_apply]
  by_cases hv : v ∈ S <;> simp [hv]

private theorem monoOfFinset_empty {n : Nat} : monoOfFinset (∅ : Finset (Fin n)) = 0 := by
  simp [monoOfFinset]

private theorem monoOfFinset_insert {n : Nat} (v : Fin n) (S : Finset (Fin n)) :
    clampMono (monoOfFinset S + Finsupp.single v 1) = monoOfFinset (insert v S) := by
  ext w
  rw [clampMono_apply, Finsupp.coe_add, Pi.add_apply, monoOfFinset_apply, monoOfFinset_apply,
    Finsupp.single_apply]
  by_cases hvw : v = w <;> by_cases hwS : w ∈ S <;> simp [hvw, hwS, Finset.mem_insert, eq_comm]

private theorem monoOfFinset_sum_eq_card {n : Nat} (S : Finset (Fin n)) :
    (monoOfFinset S).sum (fun _ k => k) = S.card := by
  classical
  have hsub : (monoOfFinset S).support ⊆ S := by
    intro v hv
    rw [Finsupp.mem_support_iff, monoOfFinset_apply] at hv
    by_contra hnv
    simp [hnv] at hv
  rw [Finsupp.sum, Finset.sum_subset hsub]
  · calc ∑ v ∈ S, monoOfFinset S v = ∑ _v ∈ S, 1 := Finset.sum_congr rfl fun v hv => by
          simp [monoOfFinset_apply, hv]
      _ = S.card := by simp
  · intro v _ hnv
    exact Finsupp.notMem_support_iff.mp hnv

/-- Extract squarefree multilinear coefficients `Finset (Fin n) → F` from `mlPoly p`. -/
noncomputable def toMLCoeffs {F : Type} [Field F] {n : Nat}
    (p : MvPolynomial (Fin n) F) (S : Finset (Fin n)) : F :=
  (mlPoly p).coeff (monoOfFinset S)

/-- Reconstruct a multilinear `MvPolynomial (Fin n) F` from `c : Finset (Fin n) → F`. -/
noncomputable def fromMLCoeffs (F : Type) [Field F] {n : Nat}
    (c : Finset (Fin n) → F) : MvPolynomial (Fin n) F :=
  ∑ S : Finset (Fin n), MvPolynomial.monomial (monoOfFinset S) (c S)

private theorem fromMLCoeffs_toMLCoeffs {F : Type} [Field F] {n : Nat}
    (p : MvPolynomial (Fin n) F) :
    fromMLCoeffs F (toMLCoeffs p) = mlPoly p := by
  ext μ
  dsimp only [fromMLCoeffs, toMLCoeffs]
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hex : ∃ S : Finset (Fin n), monoOfFinset S = μ
  · obtain ⟨S₀, rfl⟩ := hex
    have heq : ∀ S : Finset (Fin n),
        (if monoOfFinset S = monoOfFinset S₀ then (mlPoly p).coeff (monoOfFinset S) else 0) =
          if S = S₀ then (mlPoly p).coeff (monoOfFinset S₀) else 0 := by
      intro S
      by_cases hS : S = S₀
      · subst hS; simp
      · have hne : monoOfFinset S ≠ monoOfFinset S₀ := fun h => hS (monoOfFinset_inj.mp h)
        simp [hS, hne]
    rw [Finset.sum_congr rfl fun S _ => heq S, Finset.sum_ite_eq']
    simp
  · refine Eq.trans (Finset.sum_eq_zero fun S _ => ?_) ?_
    · have hne : monoOfFinset S ≠ μ := fun h => hex ⟨S, h⟩
      simp [hne]
    · symm
      rw [mlPoly_eq_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun τ _ => ?_
      rw [MvPolynomial.coeff_monomial, clampMono_eq_monoOfFinset_support]
      have hne : monoOfFinset τ.support ≠ μ := fun h => hex ⟨τ.support, h⟩
      simp [hne]

private theorem toMLCoeffs_fromMLCoeffs {F : Type} [Field F] {n : Nat}
    (c : Finset (Fin n) → F) :
    toMLCoeffs (fromMLCoeffs F c) = c := by
  ext S
  dsimp only [toMLCoeffs, fromMLCoeffs]
  rw [mlPoly_sum]
  simp_rw [mlPoly_monomial, clampMono_monoOfFinset]
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial, monoOfFinset_inj]
  simp [Finset.sum_ite_eq']

private theorem toMLCoeffs_zero (F : Type) [Field F] {n : Nat} :
    toMLCoeffs (0 : MvPolynomial (Fin n) F) = 0 := by
  ext S
  simp [toMLCoeffs]

private theorem mlPoly_smul {F : Type} [Field F] {n : Nat}
    (a : F) (p : MvPolynomial (Fin n) F) :
    mlPoly (a • p) = a • mlPoly p := by
  nth_rw 1 [MvPolynomial.as_sum p]
  rw [Finset.smul_sum, mlPoly_sum]
  simp_rw [MvPolynomial.smul_monomial, mlPoly_monomial]
  rw [mlPoly_eq_sum, Finset.smul_sum]
  simp_rw [MvPolynomial.smul_monomial]

private theorem toMLCoeffs_smul {F : Type} [Field F] {n : Nat}
    (a : F) (p : MvPolynomial (Fin n) F) :
    toMLCoeffs (a • p) = a • toMLCoeffs p := by
  ext S
  simp [toMLCoeffs, mlPoly_smul, MvPolynomial.coeff_smul]

private theorem fromMLCoeffs_zero (F : Type) [Field F] {n : Nat} :
    fromMLCoeffs F (0 : Finset (Fin n) → F) = 0 := by
  simp [fromMLCoeffs]

private theorem fromMLCoeffs_add (F : Type) [Field F] {n : Nat}
    (c₁ c₂ : Finset (Fin n) → F) :
    fromMLCoeffs F (c₁ + c₂) = fromMLCoeffs F c₁ + fromMLCoeffs F c₂ := by
  dsimp only [fromMLCoeffs]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  exact map_add (MvPolynomial.monomial (monoOfFinset S)) (c₁ S) (c₂ S)

private theorem toMLCoeffs_add {F : Type} [Field F] {n : Nat}
    (p q : MvPolynomial (Fin n) F) :
    toMLCoeffs (p + q) = toMLCoeffs p + toMLCoeffs q := by
  have heq : fromMLCoeffs F (toMLCoeffs (p + q)) =
      fromMLCoeffs F (toMLCoeffs p + toMLCoeffs q) := by
    rw [fromMLCoeffs_toMLCoeffs, mlPoly_add, fromMLCoeffs_add,
      fromMLCoeffs_toMLCoeffs, fromMLCoeffs_toMLCoeffs]
  have h1 := congrArg (toMLCoeffs (F := F) (n := n)) heq
  rwa [toMLCoeffs_fromMLCoeffs, toMLCoeffs_fromMLCoeffs] at h1

private theorem fromMLCoeffs_smul (F : Type) [Field F] {n : Nat}
    (a : F) (c : Finset (Fin n) → F) :
    fromMLCoeffs F (a • c) = a • fromMLCoeffs F c := by
  dsimp only [fromMLCoeffs]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, MvPolynomial.smul_monomial, smul_eq_mul]

private theorem fromMLCoeffs_unitVec (F : Type) [Field F] {n : Nat} (S : Finset (Fin n)) :
    fromMLCoeffs F (unitVec F S) = MvPolynomial.monomial (monoOfFinset S) 1 := by
  dsimp only [fromMLCoeffs, unitVec]
  have heq : ∀ T : Finset (Fin n),
      MvPolynomial.monomial (monoOfFinset T) (if T = S then (1 : F) else 0) =
        if T = S then MvPolynomial.monomial (monoOfFinset S) (1 : F) else 0 := by
    intro T
    by_cases h : T = S
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl fun T _ => heq T, Finset.sum_ite_eq']
  simp

private theorem fromMLCoeffs_unitVec_empty (F : Type) [Field F] {n : Nat} :
    fromMLCoeffs F (unitVec F (∅ : Finset (Fin n))) = 1 := by
  rw [fromMLCoeffs_unitVec, monoOfFinset_empty]
  simp

private theorem card_le_polyDeg_of_toMLCoeffs_ne_zero {F : Type} [Field F] {n : Nat}
    {p : MvPolynomial (Fin n) F} {S : Finset (Fin n)} (hne : toMLCoeffs p S ≠ 0) :
    S.card ≤ polyDeg p := by
  dsimp only [toMLCoeffs] at hne
  rw [mlPoly_eq_sum, MvPolynomial.coeff_sum] at hne
  have hex : ∃ τ ∈ p.support,
      (MvPolynomial.monomial (clampMono τ) (p.coeff τ)).coeff (monoOfFinset S) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finset.sum_eq_zero hall)
  rcases hex with ⟨τ, hτ, hcoeff⟩
  rw [MvPolynomial.coeff_monomial] at hcoeff
  have heq : clampMono τ = monoOfFinset S := by
    by_contra hneq
    simp [hneq] at hcoeff
  rw [clampMono_eq_monoOfFinset_support, monoOfFinset_inj] at heq
  subst heq
  have hle_sum : τ.support.card ≤ τ.sum (fun _ k => k) := by
    rw [Finsupp.sum]
    calc τ.support.card = ∑ _v ∈ τ.support, 1 := by simp
      _ ≤ ∑ v ∈ τ.support, τ v := Finset.sum_le_sum fun v hv =>
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  exact le_trans hle_sum (MvPolynomial.le_totalDegree hτ)

private theorem polyDeg_fromMLCoeffs_le {F : Type} [Field F] {n : Nat}
    {c : Finset (Fin n) → F} {d : Nat} (hc : ∀ S, c S ≠ 0 → S.card ≤ d) :
    polyDeg (fromMLCoeffs F c) ≤ d := by
  classical
  dsimp only [polyDeg, MvPolynomial.totalDegree, fromMLCoeffs]
  apply Finset.sup_le
  intro μ hμ
  have hmem := Finset.mem_of_subset MvPolynomial.support_sum hμ
  rcases Finset.mem_biUnion.mp hmem with ⟨S, _, hμS⟩
  have hcS : c S ≠ 0 := by
    intro h0
    rw [h0, MvPolynomial.monomial_zero, MvPolynomial.support_zero] at hμS
    cases hμS
  have hμeq : μ = monoOfFinset S := by
    simp only [MvPolynomial.support_monomial, hcS, ite_false] at hμS
    exact Finset.mem_singleton.mp hμS
  rw [hμeq, monoOfFinset_sum_eq_card]
  exact hc S hcS

private theorem eval_boolAssign_monoOfFinset (F : Type) [Field F] {n : Nat}
    (S : Finset (Fin n)) (α : Assignment n) (a : F) :
    MvPolynomial.eval (boolAssign F α) (MvPolynomial.monomial (monoOfFinset S) a) =
      if monoEvalBool S α then a else 0 := by
  rw [MvPolynomial.eval_monomial]
  dsimp only [Finsupp.prod]
  have hprod : (∏ v ∈ (monoOfFinset S).support, boolAssign F α v ^ (monoOfFinset S v)) =
      if monoEvalBool S α then (1 : F) else 0 := by
    have hsub : (monoOfFinset S).support ⊆ S := by
      intro v hv
      rw [Finsupp.mem_support_iff, monoOfFinset_apply] at hv
      by_contra hnv
      simp [hnv] at hv
    have hsub_eq : (monoOfFinset S).support = S := by
      refine Finset.Subset.antisymm hsub fun v hv => ?_
      rw [Finsupp.mem_support_iff, monoOfFinset_apply]
      simp [hv]
    rw [hsub_eq]
    have hterm : ∀ v ∈ S, boolAssign F α v ^ monoOfFinset S v = if α v = true then (1 : F) else 0 := by
      intro v hv
      simp [monoOfFinset_apply, hv, boolAssign]
    rw [Finset.prod_congr rfl hterm]
    by_cases hall : ∀ v ∈ S, α v = true
    · have hm : monoEvalBool S α = true := decide_eq_true hall
      rw [hm]
      simp only [ite_true]
      exact Finset.prod_eq_one fun v hv => by simp [hall v hv]
    · have hm : monoEvalBool S α = false := decide_eq_false hall
      rw [hm]
      push Not at hall
      rcases hall with ⟨v, hvS, hvF⟩
      exact Finset.prod_eq_zero hvS (by simp [hvF])
  rw [hprod]
  by_cases hm : monoEvalBool S α = true <;> simp [hm]

private theorem eval_boolAssign_fromMLCoeffs (F : Type) [Field F] {n : Nat}
    (c : Finset (Fin n) → F) (α : Assignment n) :
    MvPolynomial.eval (boolAssign F α) (fromMLCoeffs F c) = evalMV F c α := by
  dsimp only [fromMLCoeffs, evalMV]
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ => eval_boolAssign_monoOfFinset F S α (c S)

private theorem eval_boolAssign_mlPoly (F : Type) [Field F] {n : Nat}
    (p : MvPolynomial (Fin n) F) (α : Assignment n) :
    MvPolynomial.eval (boolAssign F α) (mlPoly p) = MvPolynomial.eval (boolAssign F α) p := by
  nth_rw 2 [MvPolynomial.as_sum p]
  rw [mlPoly_eq_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  dsimp only [Finsupp.prod]
  congr 1
  rw [clampMono_eq_monoOfFinset_support]
  have h1 : (∏ v ∈ (monoOfFinset μ.support).support,
      boolAssign F α v ^ (monoOfFinset μ.support v)) =
      ∏ v ∈ μ.support, boolAssign F α v ^ (μ v) := by
    have hsup : (monoOfFinset μ.support).support = μ.support := by
      ext v
      by_cases hv : v ∈ μ.support <;> simp [Finsupp.mem_support_iff, monoOfFinset_apply, hv]
    rw [hsup]
    refine Finset.prod_congr rfl fun v hv => ?_
    have hvne : μ v ≠ 0 := Finsupp.mem_support_iff.mp hv
    simp [monoOfFinset_apply, hv, boolAssign, hvne]
  exact h1

private theorem eval_boolAssign_eq_evalMV_toMLCoeffs (F : Type) [Field F] {n : Nat}
    (p : MvPolynomial (Fin n) F) (α : Assignment n) :
    MvPolynomial.eval (boolAssign F α) p = evalMV F (toMLCoeffs p) α := by
  rw [← eval_boolAssign_mlPoly, ← fromMLCoeffs_toMLCoeffs p, eval_boolAssign_fromMLCoeffs]

/-- Satisfaction of clause set `T : Finset (Fin m)` of `F_cnf` under truth assignment `α`. -/
def SatClauseSet {n k m : Nat} (F_cnf : KCNF n k m) (T : Finset (Fin m))
    (α : Assignment n) : Prop :=
  ∀ i ∈ T, (F_cnf i).toClause.eval α = true

/-- A multilinear vector `c : Finset (Fin n) → F` vanishes on all assignments satisfying `T`. -/
def VanishesOn (F : Type) [Field F] {n k m : Nat} (F_cnf : KCNF n k m)
    (T : Finset (Fin m)) (c : Finset (Fin n) → F) : Prop :=
  ∀ α : Assignment n, SatClauseSet F_cnf T α → evalMV F c α = 0

private theorem vanishesOn_zero (F : Type) [Field F] {n k m : Nat}
    (F_cnf : KCNF n k m) (T : Finset (Fin m)) : VanishesOn F F_cnf T 0 :=
  fun α _ => evalMV_zero F α

private theorem vanishesOn_add (F : Type) [Field F] {n k m : Nat}
    {F_cnf : KCNF n k m} {T : Finset (Fin m)} {c₁ c₂ : Finset (Fin n) → F}
    (h1 : VanishesOn F F_cnf T c₁) (h2 : VanishesOn F F_cnf T c₂) :
    VanishesOn F F_cnf T (c₁ + c₂) := fun α hα => by
  rw [evalMV_add, h1 α hα, h2 α hα, add_zero]

private theorem vanishesOn_sub (F : Type) [Field F] {n k m : Nat}
    {F_cnf : KCNF n k m} {T : Finset (Fin m)} {c₁ c₂ : Finset (Fin n) → F}
    (h1 : VanishesOn F F_cnf T c₁) (h2 : VanishesOn F F_cnf T c₂) :
    VanishesOn F F_cnf T (c₁ - c₂) := fun α hα => by
  rw [evalMV_sub, h1 α hα, h2 α hα, sub_zero]

private theorem vanishesOn_smul (F : Type) [Field F] {n k m : Nat}
    {F_cnf : KCNF n k m} {T : Finset (Fin m)} (a : F) {c : Finset (Fin n) → F}
    (hc : VanishesOn F F_cnf T c) : VanishesOn F F_cnf T (a • c) := fun α hα => by
  rw [evalMV_smul, hc α hα, mul_zero]

private theorem vanishesOn_sum {ι : Type} (F : Type) [Field F] {n k m : Nat}
    {F_cnf : KCNF n k m} {T : Finset (Fin m)} (s : Finset ι)
    (f : ι → Finset (Fin n) → F) (hf : ∀ i ∈ s, VanishesOn F F_cnf T (f i)) :
    VanishesOn F F_cnf T (∑ i ∈ s, f i) := fun α hα => by
  rw [evalMV_sum]
  exact Finset.sum_eq_zero fun i hi => hf i hi α hα

private theorem vanishesOn_mono_clauses (F : Type) [Field F] {n k m : Nat}
    {F_cnf : KCNF n k m} {T₁ T₂ : Finset (Fin m)} (h12 : T₁ ⊆ T₂)
    {c : Finset (Fin n) → F} (hc : VanishesOn F F_cnf T₁ c) :
    VanishesOn F F_cnf T₂ c := fun α hα =>
  hc α fun i hi => hα i (h12 hi)

/-- Pivot monomial predicate relative to clause set `T`: `μ` is `T`-dependent on strictly smaller
monomials `ν` (under `monoKey n`) via a polynomial vanishing on `SatClauseSet F_cnf T`. -/
def IsPivot (F : Type) [Field F] {n k m : Nat} (F_cnf : KCNF n k m)
    (T : Finset (Fin m)) (μ : Finset (Fin n)) : Prop :=
  ∃ c : Finset (Fin n) → F,
    (∀ ν, c ν ≠ 0 → monoKey n ν < monoKey n μ) ∧
    VanishesOn F F_cnf T (unitVec F μ - c)

/-- Support independence predicate: no monomial in the support of `c` is a `T`-pivot. -/
def Indep (F : Type) [Field F] {n k m : Nat} (F_cnf : KCNF n k m)
    (T : Finset (Fin m)) (c : Finset (Fin n) → F) : Prop :=
  ∀ μ, c μ ≠ 0 → ¬ IsPivot F F_cnf T μ

private theorem indep_zero (F : Type) [Field F] {n k m : Nat}
    (F_cnf : KCNF n k m) (T : Finset (Fin m)) : Indep F F_cnf T 0 :=
  fun _ h => absurd rfl h

private theorem indep_add (F : Type) [Field F] {n k m : Nat}
    {F_cnf : KCNF n k m} {T : Finset (Fin m)} {c₁ c₂ : Finset (Fin n) → F}
    (h1 : Indep F F_cnf T c₁) (h2 : Indep F F_cnf T c₂) :
    Indep F F_cnf T (c₁ + c₂) := by
  intro μ hne
  by_cases hc1 : c₁ μ = 0
  · have hc2 : c₂ μ ≠ 0 := by intro h0; apply hne; simp [hc1, h0]
    exact h2 μ hc2
  · exact h1 μ hc1

private theorem indep_sub (F : Type) [Field F] {n k m : Nat}
    {F_cnf : KCNF n k m} {T : Finset (Fin m)} {c₁ c₂ : Finset (Fin n) → F}
    (h1 : Indep F F_cnf T c₁) (h2 : Indep F F_cnf T c₂) :
    Indep F F_cnf T (c₁ - c₂) := by
  intro μ hne
  by_cases hc1 : c₁ μ = 0
  · have hc2 : c₂ μ ≠ 0 := by intro h0; apply hne; simp [hc1, h0]
    exact h2 μ hc2
  · exact h1 μ hc1

private theorem indep_smul (F : Type) [Field F] {n k m : Nat}
    {F_cnf : KCNF n k m} {T : Finset (Fin m)} (a : F) {c : Finset (Fin n) → F}
    (hc : Indep F F_cnf T c) : Indep F F_cnf T (a • c) := by
  intro μ hne
  apply hc μ
  intro h0
  apply hne
  simp [h0]

private theorem indep_sum {ι : Type} (F : Type) [Field F] {n k m : Nat}
    {F_cnf : KCNF n k m} {T : Finset (Fin m)} (s : Finset ι)
    (f : ι → Finset (Fin n) → F) (hf : ∀ i ∈ s, Indep F F_cnf T (f i)) :
    Indep F F_cnf T (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [indep_zero]
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact indep_add F (hf a (Finset.mem_insert_self a t))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Any `T`-independent multilinear polynomial vanishing on `SatClauseSet F_cnf T` is `0`. -/
theorem indep_vanishes_eq_zero (F : Type) [Field F] {n k m : Nat}
    {F_cnf : KCNF n k m} {T : Finset (Fin m)} {c : Finset (Fin n) → F}
    (hind : Indep F F_cnf T c) (hvan : VanishesOn F F_cnf T c) : c = 0 := by
  classical
  by_contra hne
  let supp : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => c S ≠ 0)
  have hne_supp : supp.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    apply hne
    ext S
    have hnot : S ∉ supp := he ▸ Finset.notMem_empty S
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    exact hnot
  obtain ⟨μ₀, hμ₀s, hμ₀_max⟩ := Finset.exists_max_image supp (monoKey n) hne_supp
  have hcμ₀ : c μ₀ ≠ 0 := (Finset.mem_filter.mp hμ₀s).2
  let c₀ : Finset (Fin n) → F := -(c μ₀)⁻¹ • (c - c μ₀ • unitVec F μ₀)
  have hc₀_supp : ∀ ν, c₀ ν ≠ 0 → monoKey n ν < monoKey n μ₀ := by
    intro ν hν
    dsimp only [c₀] at hν
    by_cases hνμ : ν = μ₀
    · exfalso; subst hνμ; apply hν; simp [unitVec]
    · have hcν : c ν ≠ 0 := by
        intro h0
        apply hν
        simp [unitVec, hνμ, h0]
      have hνs : ν ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcν⟩
      have hle := hμ₀_max ν hνs
      have hneq : monoKey n ν ≠ monoKey n μ₀ := fun heq => hνμ (monoKey_inj heq)
      exact Nat.lt_of_le_of_ne hle hneq
  have hc₀_eq : unitVec F μ₀ - c₀ = (c μ₀)⁻¹ • c := by
    ext ν
    simp only [c₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, unitVec]
    by_cases hν : ν = μ₀
    · subst hν; simp [hcμ₀]
    · simp [hν]
  have hc₀_van : VanishesOn F F_cnf T (unitVec F μ₀ - c₀) := by
    rw [hc₀_eq]
    exact vanishesOn_smul F (c μ₀)⁻¹ hvan
  exact hind μ₀ hcμ₀ ⟨c₀, hc₀_supp, hc₀_van⟩

private theorem remVec_exists_aux (F : Type) [Field F] {n k m : Nat}
    (F_cnf : KCNF n k m) (T : Finset (Fin m)) :
    ∀ K : Nat, ∀ μ : Finset (Fin n), monoKey n μ = K →
      ∃ r : Finset (Fin n) → F,
        (∀ ν, r ν ≠ 0 → monoKey n ν ≤ monoKey n μ) ∧
        Indep F F_cnf T r ∧
        VanishesOn F F_cnf T (unitVec F μ - r) := by
  classical
  intro K
  induction K using Nat.strong_induction_on with
  | h K ih =>
      intro μ hμK
      by_cases hpiv : IsPivot F F_cnf T μ
      · obtain ⟨c, hc_supp, hc_van⟩ := hpiv
        have hrem : ∀ ν : Finset (Fin n), c ν ≠ 0 →
            ∃ rν : Finset (Fin n) → F,
              (∀ τ, rν τ ≠ 0 → monoKey n τ ≤ monoKey n ν) ∧
              Indep F F_cnf T rν ∧
              VanishesOn F F_cnf T (unitVec F ν - rν) := fun ν hν =>
          ih (monoKey n ν) (hμK ▸ hc_supp ν hν) ν rfl
        let r_of : Finset (Fin n) → Finset (Fin n) → F := fun ν =>
          if hν : c ν ≠ 0 then Classical.choose (hrem ν hν) else 0
        let r : Finset (Fin n) → F := ∑ ν : Finset (Fin n), c ν • r_of ν
        refine ⟨r, ?_, ?_, ?_⟩
        · intro τ hτ
          dsimp only [r] at hτ
          rw [Finset.sum_apply] at hτ
          have hex : ∃ ν : Finset (Fin n), (c ν • r_of ν) τ ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hτ (Finset.sum_eq_zero fun ν _ => hall ν)
          rcases hex with ⟨ν, hντ⟩
          have hcν : c ν ≠ 0 := by
            intro h0
            apply hντ
            simp [h0]
          have hτν : (r_of ν) τ ≠ 0 := by
            intro h0
            apply hντ
            simp [h0]
          have hspec := Classical.choose_spec (hrem ν hcν)
          have hreq : r_of ν = Classical.choose (hrem ν hcν) := by simp [r_of, hcν]
          have hτle : monoKey n τ ≤ monoKey n ν := by
            rw [hreq] at hτν
            exact hspec.1 τ hτν
          exact le_of_lt (lt_of_le_of_lt hτle (hc_supp ν hcν))
        · refine indep_sum F _ _ fun ν _ => indep_smul F (c ν) ?_
          by_cases hcν : c ν = 0
          · simp [r_of, hcν, indep_zero]
          · have hreq : r_of ν = Classical.choose (hrem ν hcν) := by simp [r_of, hcν]
            rw [hreq]
            exact (Classical.choose_spec (hrem ν hcν)).2.1
        · have hdecom : unitVec F μ - r =
              (unitVec F μ - c) + ∑ ν : Finset (Fin n), c ν • (unitVec F ν - r_of ν) := by
            have hsum_c : (∑ ν : Finset (Fin n), c ν • unitVec F ν) = c := by
              ext τ
              rw [Finset.sum_apply]
              have heq : ∀ ν : Finset (Fin n), (c ν • unitVec F ν) τ = if ν = τ then c τ else 0 := by
                intro ν
                by_cases h : ν = τ
                · subst h; simp [unitVec]
                · have h' : τ ≠ ν := fun e => h e.symm
                  simp [unitVec, h, h']
              rw [Finset.sum_congr rfl fun ν _ => heq ν, Finset.sum_ite_eq']
              simp
            ext τ
            simp only [r, Pi.add_apply, Pi.sub_apply]
            have hs : (∑ ν : Finset (Fin n), c ν • (unitVec F ν - r_of ν)) τ =
                (∑ ν : Finset (Fin n), c ν • unitVec F ν) τ -
                  (∑ ν : Finset (Fin n), c ν • r_of ν) τ := by
              simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
                Finset.sum_sub_distrib]
            rw [hs, hsum_c]
            ring
          rw [hdecom]
          refine vanishesOn_add F hc_van (vanishesOn_sum F _ _ fun ν _ => ?_)
          by_cases hcν : c ν = 0
          · simp [hcν, vanishesOn_zero]
          · refine vanishesOn_smul F (c ν) ?_
            have hreq : r_of ν = Classical.choose (hrem ν hcν) := by simp [r_of, hcν]
            rw [hreq]
            exact (Classical.choose_spec (hrem ν hcν)).2.2
      · refine ⟨unitVec F μ, ?_, ?_, ?_⟩
        · intro ν hν
          by_cases h : ν = μ
          · subst h; exact le_rfl
          · exfalso; apply hν; simp [unitVec, h]
        · intro ν hν
          have heq : ν = μ := by
            by_contra h
            apply hν; simp [unitVec, h]
          subst heq; exact hpiv
        · rw [sub_self]
          exact vanishesOn_zero F F_cnf T

/-- Canonical remainder of monomial `μ : Finset (Fin n)` modulo `SatClauseSet F_cnf T` over `[Field F]`. -/
noncomputable def remVec (F : Type) [Field F] {n k m : Nat} (F_cnf : KCNF n k m)
    (T : Finset (Fin m)) (μ : Finset (Fin n)) : Finset (Fin n) → F :=
  Classical.choose (remVec_exists_aux F F_cnf T (monoKey n μ) μ rfl)

/-- Fundamental specification of `remVec F F_cnf T μ`: support at `monoKey ≤ monoKey n μ`,
`T`-independence (`Indep`), and remainder equivalence (`VanishesOn T (unitVec μ - remVec T μ)`). -/
theorem remVec_spec (F : Type) [Field F] {n k m : Nat} (F_cnf : KCNF n k m)
    (T : Finset (Fin m)) (μ : Finset (Fin n)) :
    (∀ ν, remVec F F_cnf T μ ν ≠ 0 → monoKey n ν ≤ monoKey n μ) ∧
    Indep F F_cnf T (remVec F F_cnf T μ) ∧
    VanishesOn F F_cnf T (unitVec F μ - remVec F F_cnf T μ) :=
  Classical.choose_spec (remVec_exists_aux F F_cnf T (monoKey n μ) μ rfl)

/-- Uniqueness of canonical remainder `remVec`: any `T`-independent vector `r` equivalent to
`unitVec F μ` modulo `SatClauseSet F_cnf T` equals `remVec F F_cnf T μ`. -/
theorem remVec_unique (F : Type) [Field F] {n k m : Nat} {F_cnf : KCNF n k m}
    {T : Finset (Fin m)} {μ : Finset (Fin n)} {r : Finset (Fin n) → F}
    (hind : Indep F F_cnf T r) (hvan : VanishesOn F F_cnf T (unitVec F μ - r)) :
    r = remVec F F_cnf T μ := by
  have hsp := remVec_spec F F_cnf T μ
  have hdiff_ind : Indep F F_cnf T (r - remVec F F_cnf T μ) := indep_sub F hind hsp.2.1
  have hdiff_eq : r - remVec F F_cnf T μ =
      (unitVec F μ - remVec F F_cnf T μ) - (unitVec F μ - r) := by
    ext ν; simp
  have hdiff_van : VanishesOn F F_cnf T (r - remVec F F_cnf T μ) := by
    rw [hdiff_eq]
    exact vanishesOn_sub F hsp.2.2 hvan
  exact sub_eq_zero.mp (indep_vanishes_eq_zero F hdiff_ind hdiff_van)

/-- Degree monotonicity of `remVec`: `remVec F F_cnf T μ ν ≠ 0 → ν.card ≤ μ.card`. -/
theorem remVec_card_le (F : Type) [Field F] {n k m : Nat} {F_cnf : KCNF n k m}
    {T : Finset (Fin m)} {μ ν : Finset (Fin n)}
    (h : remVec F F_cnf T μ ν ≠ 0) : ν.card ≤ μ.card :=
  monoKey_card_le_of_le ((remVec_spec F F_cnf T μ).1 ν h)

/-- If `¬ IsPivot F F_cnf T μ`, then `remVec F F_cnf T μ = unitVec F μ`. -/
theorem remVec_eq_unitVec_of_not_pivot (F : Type) [Field F] {n k m : Nat}
    {F_cnf : KCNF n k m} {T : Finset (Fin m)} {μ : Finset (Fin n)}
    (hnp : ¬ IsPivot F F_cnf T μ) :
    remVec F F_cnf T μ = unitVec F μ := by
  symm
  refine remVec_unique F (r := unitVec F μ) ?_ ?_
  · intro ν hν
    by_cases h : ν = μ
    · subst h; exact hnp
    · exfalso; apply hν; simp [unitVec, h]
  · rw [sub_self]
    exact vanishesOn_zero F F_cnf T

/-- Linear extension of `remVec F F_cnf T` to arbitrary multilinear vectors `c : Finset (Fin n) → F`. -/
noncomputable def remLin (F : Type) [Field F] {n k m : Nat} (F_cnf : KCNF n k m)
    (T : Finset (Fin m)) (c : Finset (Fin n) → F) : Finset (Fin n) → F :=
  ∑ S : Finset (Fin n), c S • remVec F F_cnf T S

private theorem remLin_indep (F : Type) [Field F] {n k m : Nat} (F_cnf : KCNF n k m)
    (T : Finset (Fin m)) (c : Finset (Fin n) → F) :
    Indep F F_cnf T (remLin F F_cnf T c) :=
  indep_sum F _ _ fun S _ => indep_smul F (c S) (remVec_spec F F_cnf T S).2.1

private theorem remLin_vanishes_diff (F : Type) [Field F] {n k m : Nat} (F_cnf : KCNF n k m)
    (T : Finset (Fin m)) (c : Finset (Fin n) → F) :
    VanishesOn F F_cnf T (c - remLin F F_cnf T c) := by
  have hdecom : c - remLin F F_cnf T c =
      ∑ S : Finset (Fin n), c S • (unitVec F S - remVec F F_cnf T S) := by
    ext τ
    have hsum_c : (∑ S : Finset (Fin n), c S • unitVec F S) τ = c τ := by
      rw [Finset.sum_apply]
      have heq : ∀ S : Finset (Fin n), (c S • unitVec F S) τ = if S = τ then c τ else 0 := by
        intro S
        by_cases h : S = τ
        · subst h; simp [unitVec]
        · have h' : τ ≠ S := fun e => h e.symm
          simp [unitVec, h, h']
      rw [Finset.sum_congr rfl fun S _ => heq S, Finset.sum_ite_eq']
      simp
    simp only [remLin, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib]
    rw [← hsum_c, Finset.sum_apply]
    simp [Pi.smul_apply, smul_eq_mul]
  rw [hdecom]
  exact vanishesOn_sum F _ _ fun S _ => vanishesOn_smul F (c S) (remVec_spec F F_cnf T S).2.2

/-- If `c` vanishes on `SatClauseSet F_cnf T`, then `remLin F F_cnf T c = 0`. -/
theorem remLin_eq_zero_of_vanishes (F : Type) [Field F] {n k m : Nat} {F_cnf : KCNF n k m}
    {T : Finset (Fin m)} {c : Finset (Fin n) → F} (hvan : VanishesOn F F_cnf T c) :
    remLin F F_cnf T c = 0 := by
  have hvan_rem : VanishesOn F F_cnf T (remLin F F_cnf T c) := by
    have heq : remLin F F_cnf T c = c - (c - remLin F F_cnf T c) := by ext ν; simp
    rw [heq]
    exact vanishesOn_sub F hvan (remLin_vanishes_diff F F_cnf T c)
  exact indep_vanishes_eq_zero F (remLin_indep F F_cnf T c) hvan_rem

private theorem remLin_add (F : Type) [Field F] {n k m : Nat} (F_cnf : KCNF n k m)
    (T : Finset (Fin m)) (c₁ c₂ : Finset (Fin n) → F) :
    remLin F F_cnf T (c₁ + c₂) = remLin F F_cnf T c₁ + remLin F F_cnf T c₂ := by
  dsimp only [remLin]
  simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]

private theorem remLin_sub (F : Type) [Field F] {n k m : Nat} (F_cnf : KCNF n k m)
    (T : Finset (Fin m)) (c₁ c₂ : Finset (Fin n) → F) :
    remLin F F_cnf T (c₁ - c₂) = remLin F F_cnf T c₁ - remLin F F_cnf T c₂ := by
  dsimp only [remLin]
  simp_rw [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

private def zeroOutside {n : Nat} (V : Finset (Fin n)) (α : Assignment n) : Assignment n :=
  fun v => if v ∈ V then α v else false

private def restrictOut (F : Type) [Field F] {n : Nat} (V : Finset (Fin n))
    (c : Finset (Fin n) → F) : Finset (Fin n) → F :=
  fun ν => if ν ⊆ V then c ν else 0

private theorem satClauseSet_zeroOutside {n k m : Nat} {F_cnf : KCNF n k m}
    {T : Finset (Fin m)} {V : Finset (Fin n)} (hTV : kcnfSetVars F_cnf T ⊆ V)
    {α : Assignment n} (hα : SatClauseSet F_cnf T α) :
    SatClauseSet F_cnf T (zeroOutside V α) := by
  intro i hiT
  have hcl := hα i hiT
  rw [Clause.eval_eq_true_iff] at hcl ⊢
  rcases hcl with ⟨l, hl, hle⟩
  refine ⟨l, hl, ?_⟩
  dsimp only [KClause.toClause] at hl
  rw [List.mem_map] at hl
  rcases hl with ⟨r, _, rfl⟩
  have hvar : (F_cnf i r).var ∈ V :=
    hTV (Finset.mem_biUnion.mpr ⟨i, hiT, Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩)
  dsimp only [Lit.eval, zeroOutside] at hle ⊢
  simp [hvar, hle]

private theorem evalMV_zeroOutside (F : Type) [Field F] {n : Nat}
    (V : Finset (Fin n)) (c : Finset (Fin n) → F) (α : Assignment n) :
    evalMV F c (zeroOutside V α) = evalMV F (restrictOut F V c) α := by
  dsimp only [evalMV, restrictOut]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hSV : S ⊆ V
  · have heqv : (∀ v ∈ S, zeroOutside V α v = true) ↔ ∀ v ∈ S, α v = true := by
      constructor <;> intro h v hv <;> have hvS := hSV hv
      · have := h v hv; dsimp only [zeroOutside] at this; simpa [hvS] using this
      · dsimp only [zeroOutside]; simp [hvS, h v hv]
    have hm : monoEvalBool S (zeroOutside V α) = monoEvalBool S α := by
      dsimp only [monoEvalBool]
      by_cases hall : ∀ v ∈ S, α v = true <;> simp [hall, heqv]
    simp [hm, hSV]
  · have hfalse : monoEvalBool S (zeroOutside V α) = false := by
      rw [monoEvalBool, decide_eq_false_iff_not]
      intro hall
      apply hSV
      intro v hv
      have := hall v hv
      dsimp only [zeroOutside] at this
      by_contra hvV
      simp [hvV] at this
    simp [hfalse, hSV]

/-- Variable localization for `remVec`: if `kcnfSetVars F_cnf T ⊆ V` and `μ ⊆ V`, then every
monomial `ν` in the support of `remVec F F_cnf T μ` satisfies `ν ⊆ V`. -/
theorem remVec_vars_subset (F : Type) [Field F] {n k m : Nat} {F_cnf : KCNF n k m}
    {T : Finset (Fin m)} {V : Finset (Fin n)} (hTV : kcnfSetVars F_cnf T ⊆ V)
    {μ : Finset (Fin n)} (hμ : μ ⊆ V) {ν : Finset (Fin n)}
    (hν : remVec F F_cnf T μ ν ≠ 0) : ν ⊆ V := by
  have hsp := remVec_spec F F_cnf T μ
  have hres_eq : restrictOut F V (remVec F F_cnf T μ) = remVec F F_cnf T μ := by
    refine remVec_unique F ?_ ?_
    · intro τ hτ
      apply hsp.2.1 τ
      intro h0
      apply hτ
      simp [restrictOut, h0]
    · have hres_diff : unitVec F μ - restrictOut F V (remVec F F_cnf T μ) =
          restrictOut F V (unitVec F μ - remVec F F_cnf T μ) := by
        ext τ
        dsimp only [restrictOut, Pi.sub_apply, unitVec]
        by_cases hτV : τ ⊆ V
        · simp [hτV]
        · have hneq : τ ≠ μ := fun h => hτV (h ▸ hμ)
          simp [hτV, hneq]
      rw [hres_diff]
      intro α hα
      rw [← evalMV_zeroOutside]
      exact hsp.2.2 (zeroOutside V α) (satClauseSet_zeroOutside hTV hα)
  by_contra hnV
  apply hν
  rw [← hres_eq]
  simp [restrictOut, hnV]

private theorem kclause_eval_update_of_not_mem {n k m : Nat} {F_cnf : KCNF n k m}
    {j : Fin m} {v : Fin n} (hv : v ∉ kcnfRowVars F_cnf j) (α : Assignment n) (b : Bool) :
    (F_cnf j).toClause.eval (Function.update α v b) = (F_cnf j).toClause.eval α := by
  have heq : ∀ l ∈ (F_cnf j).toClause, l.eval (Function.update α v b) = l.eval α := by
    intro l hl
    dsimp only [KClause.toClause] at hl
    rw [List.mem_map] at hl
    rcases hl with ⟨r, _, rfl⟩
    have hneq : (F_cnf j r).var ≠ v := fun h =>
      hv (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, h⟩)
    dsimp only [Lit.eval]
    rw [Function.update_of_ne hneq]
  exact Bool.eq_iff_iff.mpr (by
    rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
    exact ⟨fun ⟨l, hl, h1⟩ => ⟨l, hl, heq l hl ▸ h1⟩,
      fun ⟨l, hl, h1⟩ => ⟨l, hl, (heq l hl).symm ▸ h1⟩⟩)

private theorem kclause_eval_update_satisfies {n k m : Nat} {F_cnf : KCNF n k m}
    {i₀ : Fin m} {v : Fin n} (hv : v ∈ kcnfRowVars F_cnf i₀) :
    ∃ s₀ : Bool, ∀ α : Assignment n, (F_cnf i₀).toClause.eval (Function.update α v s₀) = true := by
  rcases Finset.mem_image.mp hv with ⟨r₀, _, hr₀⟩
  refine ⟨(F_cnf i₀ r₀).sign, fun α => ?_⟩
  rw [Clause.eval_eq_true_iff]
  refine ⟨F_cnf i₀ r₀, List.mem_map.mpr ⟨r₀, List.mem_finRange r₀, rfl⟩, ?_⟩
  dsimp only [Lit.eval]
  rw [hr₀, Function.update_self]
  simp

private def substVarMV (F : Type) [Field F] {n : Nat} (v : Fin n) (s₀ : Bool)
    (q : Finset (Fin n) → F) : Finset (Fin n) → F :=
  fun ν => if v ∈ ν then 0 else q ν + if s₀ then q (insert v ν) else 0

private theorem evalMV_substVarMV (F : Type) [Field F] {n : Nat} (v : Fin n) (s₀ : Bool)
    (q : Finset (Fin n) → F) (α : Assignment n) :
    evalMV F (substVarMV F v s₀ q) α = evalMV F q (Function.update α v s₀) := by
  classical
  cases s₀
  · dsimp only [evalMV, substVarMV]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hvS : v ∈ S
    · have hf : monoEvalBool S (Function.update α v false) = false := by
        rw [monoEvalBool, decide_eq_false_iff_not]
        intro h
        have := h v hvS
        simp [Function.update_self] at this
      simp [hvS, hf]
    · have hm : monoEvalBool S (Function.update α v false) = monoEvalBool S α := by
        dsimp only [monoEvalBool]
        have heqv : (∀ w ∈ S, Function.update α v false w = true) ↔ ∀ w ∈ S, α w = true := by
          constructor <;> intro h w hw <;> have hneq : w ≠ v := fun he => hvS (he ▸ hw)
          · have := h w hw; rwa [Function.update_of_ne hneq] at this
          · rw [Function.update_of_ne hneq]; exact h w hw
        by_cases h : ∀ w ∈ S, α w = true
        · rw [decide_eq_true h, decide_eq_true (heqv.mpr h)]
        · rw [decide_eq_false h, decide_eq_false (fun h' => h (heqv.mp h'))]
      simp [hvS, hm]
  · have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin n)))
      (fun S => v ∉ S) (fun S => if monoEvalBool S (Function.update α v true) then q S else 0)
    have hpart_in :
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => ¬ v ∉ S),
          if monoEvalBool S (Function.update α v true) then q S else 0) =
        ∑ ν ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun ν => v ∉ ν),
          if monoEvalBool ν α then q (insert v ν) else 0 := by
      refine Finset.sum_bij (fun S _ => S.erase v) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          not_true_eq_false, false_and, not_false_eq_true]
      · intro S₁ hS₁ S₂ hS₂ heq
        have hv1 : v ∈ S₁ := not_not.mp (Finset.mem_filter.mp hS₁).2
        have hv2 : v ∈ S₂ := not_not.mp (Finset.mem_filter.mp hS₂).2
        rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
      · intro ν hν
        have hnv : v ∉ ν := (Finset.mem_filter.mp hν).2
        refine ⟨insert v ν, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
          Finset.erase_insert hnv⟩
      · intro S hS
        have hvS : v ∈ S := not_not.mp (Finset.mem_filter.mp hS).2
        have hm : monoEvalBool S (Function.update α v true) = monoEvalBool (S.erase v) α := by
          dsimp only [monoEvalBool]
          have heqv : (∀ w ∈ S, Function.update α v true w = true) ↔
              ∀ w ∈ S.erase v, α w = true := by
            constructor
            · intro h w hw
              rcases Finset.mem_erase.mp hw with ⟨hne, hwS⟩
              have := h w hwS
              rwa [Function.update_of_ne hne] at this
            · intro h w hw
              by_cases hwv : w = v
              · subst hwv; simp
              · rw [Function.update_of_ne hwv]
                exact h w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
          by_cases h : ∀ w ∈ S.erase v, α w = true
          · rw [decide_eq_true h, decide_eq_true (heqv.mpr h)]
          · rw [decide_eq_false h, decide_eq_false (fun h' => h (heqv.mp h'))]
        rw [hm, Finset.insert_erase hvS]
    have hpart_out :
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => v ∉ S),
          if monoEvalBool S (Function.update α v true) then q S else 0) =
        ∑ ν ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun ν => v ∉ ν),
          if monoEvalBool ν α then q ν else 0 := by
      refine Finset.sum_congr rfl fun ν hν => ?_
      have hnv : v ∉ ν := (Finset.mem_filter.mp hν).2
      have hm : monoEvalBool ν (Function.update α v true) = monoEvalBool ν α := by
        dsimp only [monoEvalBool]
        have heqv : (∀ w ∈ ν, Function.update α v true w = true) ↔ ∀ w ∈ ν, α w = true := by
          constructor <;> intro h w hw <;> have hneq : w ≠ v := fun he => hnv (he ▸ hw)
          · have := h w hw; rwa [Function.update_of_ne hneq] at this
          · rw [Function.update_of_ne hneq]; exact h w hw
        by_cases h : ∀ w ∈ ν, α w = true
        · rw [decide_eq_true h, decide_eq_true (heqv.mpr h)]
        · rw [decide_eq_false h, decide_eq_false (fun h' => h (heqv.mp h'))]
      rw [hm]
    have hcomb :
        (∑ ν ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun ν => v ∉ ν),
          ((if monoEvalBool ν α then q ν else 0) +
            (if monoEvalBool ν α then q (insert v ν) else 0))) =
        ∑ S : Finset (Fin n), if monoEvalBool S α then substVarMV F v true q S else 0 := by
      have hsp2 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin n)))
        (fun S => v ∉ S) (fun S => if monoEvalBool S α then substVarMV F v true q S else 0)
      have hz2 : (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => ¬ v ∉ S),
          if monoEvalBool S α then substVarMV F v true q S else 0) = 0 := by
        refine Finset.sum_eq_zero fun S hS => ?_
        have hvS : v ∈ S := not_not.mp (Finset.mem_filter.mp hS).2
        simp [substVarMV, hvS]
      rw [← hsp2, hz2, add_zero]
      refine Finset.sum_congr rfl fun ν hν => ?_
      have hnv : v ∉ ν := (Finset.mem_filter.mp hν).2
      dsimp only [substVarMV]
      simp only [hnv, ite_false, ite_true]
      by_cases hm : monoEvalBool ν α = true <;> simp [hm]
    symm
    dsimp only [evalMV]
    rw [← hsplit, hpart_out, hpart_in, ← Finset.sum_add_distrib, hcomb]

/-- **Key No-New-`V₁`-Pivots Lemma (`pivotMono_reduction`):**
Suppose `T₁ ⊆ T₂`, `kcnfSetVars F_cnf T₁ ⊆ V₁`, and every nonempty clause subset `T' ⊆ T₂ \ T₁`
possesses a unique-neighbor variable outside `V₁` (`(kcnfUniqueVarsOutside F_cnf T' V₁).Nonempty`).
Then for every monomial `μ ⊆ V₁`, every `T₂`-pivot is already a `T₁`-pivot. -/
theorem pivotMono_reduction (F : Type) [Field F] {n k m : Nat} {F_cnf : KCNF n k m}
    {T₁ T₂ : Finset (Fin m)} {V₁ : Finset (Fin n)} (hT12 : T₁ ⊆ T₂)
    (hN1 : kcnfSetVars F_cnf T₁ ⊆ V₁)
    (huniq : ∀ T' : Finset (Fin m), T'.Nonempty → T' ⊆ T₂ \ T₁ →
      (kcnfUniqueVarsOutside F_cnf T' V₁).Nonempty)
    {μ : Finset (Fin n)} (hμV : μ ⊆ V₁)
    (hpiv2 : IsPivot F F_cnf T₂ μ) : IsPivot F F_cnf T₁ μ := by
  classical
  let HasWitness : Finset (Fin m) → Prop := fun T' =>
    ∃ c : Finset (Fin n) → F,
      (∀ ν, c ν ≠ 0 → monoKey n ν < monoKey n μ) ∧
      VanishesOn F F_cnf (T₁ ∪ T') (unitVec F μ - c)
  let cands : Finset (Finset (Fin m)) :=
    (T₂ \ T₁).powerset.filter (fun T' => HasWitness T')
  have hcands_ne : cands.Nonempty := by
    refine ⟨T₂ \ T₁, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, ?_⟩⟩
    dsimp only [HasWitness]
    rwa [Finset.union_sdiff_of_subset hT12]
  obtain ⟨T0, hT0_mem, hT0_min⟩ := Finset.exists_min_image cands Finset.card hcands_ne
  rw [Finset.mem_filter, Finset.mem_powerset] at hT0_mem
  obtain ⟨hT0_sub, ⟨c0, hc0_supp, hc0_van⟩⟩ := hT0_mem
  by_cases hT0_empty : T0 = ∅
  · subst hT0_empty
    rw [Finset.union_empty] at hc0_van
    exact ⟨c0, hc0_supp, hc0_van⟩
  · exfalso
    have hT0_ne : T0.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT0_empty
    obtain ⟨v, hv⟩ := huniq T0 hT0_ne hT0_sub
    simp only [kcnfUniqueVarsOutside, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hvV₁, hvCard⟩ := hv
    have hvμ : v ∉ μ := fun h => hvV₁ (hμV h)
    have hnot_T1 : ∀ j ∈ T₁, v ∉ kcnfRowVars F_cnf j := fun j hj => fun hvj =>
      hvV₁ (hN1 (Finset.mem_biUnion.mpr ⟨j, hj, hvj⟩))
    have hfilt_card : (T0.filter (fun i => v ∈ kcnfRowVars F_cnf i)).card = 1 := hvCard
    rcases Finset.card_eq_one.mp hfilt_card with ⟨i₀, hi₀_eq⟩
    have hi₀_mem : i₀ ∈ T0.filter (fun i => v ∈ kcnfRowVars F_cnf i) := by
      rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
    have hi₀T0 : i₀ ∈ T0 := (Finset.mem_filter.mp hi₀_mem).1
    have hi₀v : v ∈ kcnfRowVars F_cnf i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hnot_erase : ∀ j ∈ T0.erase i₀, v ∉ kcnfRowVars F_cnf j := by
      intro j hj hvj
      have hjT0 : j ∈ T0 := (Finset.mem_erase.mp hj).2
      have hjne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      have hjf : j ∈ T0.filter (fun i => v ∈ kcnfRowVars F_cnf i) := Finset.mem_filter.mpr ⟨hjT0, hvj⟩
      rw [hi₀_eq, Finset.mem_singleton] at hjf
      exact hjne hjf
    obtain ⟨s₀, hs₀⟩ := kclause_eval_update_satisfies hi₀v
    let q' : Finset (Fin n) → F := substVarMV F v s₀ (unitVec F μ - c0)
    let c' : Finset (Fin n) → F := unitVec F μ - q'
    have hq'μ : q' μ = 1 := by
      dsimp only [q', substVarMV]
      simp only [hvμ, ite_false]
      have hc0μ : c0 μ = 0 := by
        by_contra h
        exact Nat.lt_irrefl (monoKey n μ) (hc0_supp μ h)
      have hsubμ : (unitVec F μ - c0) μ = 1 := by simp [unitVec, hc0μ]
      have hins_neq : insert v μ ≠ μ := fun h => hvμ (h ▸ Finset.mem_insert_self v μ)
      have hins_card : μ.card < (insert v μ).card := by
        rw [Finset.card_insert_of_notMem hvμ]; omega
      have hins_c0 : c0 (insert v μ) = 0 := by
        by_contra h
        have hlt1 := hc0_supp (insert v μ) h
        have hlt2 := monoKey_lt_of_card_lt hins_card
        omega
      have hsub_ins : (unitVec F μ - c0) (insert v μ) = 0 := by
        simp [Pi.sub_apply, unitVec, hins_neq, hins_c0]
      rw [hsubμ, hsub_ins]
      cases s₀ <;> simp
    have hc'_supp : ∀ ν, c' ν ≠ 0 → monoKey n ν < monoKey n μ := by
      intro ν hν
      dsimp only [c'] at hν
      by_cases hνμ : ν = μ
      · exfalso; subst hνμ; apply hν; simp [unitVec, hq'μ]
      · have hq'ν : q' ν ≠ 0 := by
          intro h0; apply hν; simp [unitVec, hνμ, h0]
        dsimp only [q', substVarMV] at hq'ν
        by_cases hvν : v ∈ ν
        · exfalso; apply hq'ν; simp [hvν]
        · simp only [hvν, ite_false] at hq'ν
          by_cases hq1 : (unitVec F μ - c0) ν = 0
          · have hs_ins : s₀ = true ∧ (unitVec F μ - c0) (insert v ν) ≠ 0 := by
              cases hs0 : s₀
              · simp [hs0, hq1] at hq'ν
              · refine ⟨rfl, fun h0 => hq'ν (by simp [hs0, hq1, h0])⟩
            have hins_neq : insert v ν ≠ μ := fun h => hvμ (h ▸ Finset.mem_insert_self v ν)
            have hc0_ins : c0 (insert v ν) ≠ 0 := by
              intro h0; apply hs_ins.2; simp [Pi.sub_apply, unitVec, hins_neq, h0]
            have hcard_lt : ν.card < (insert v ν).card := by
              rw [Finset.card_insert_of_notMem hvν]; omega
            exact lt_trans (monoKey_lt_of_card_lt hcard_lt) (hc0_supp (insert v ν) hc0_ins)
          · have hc0ν : c0 ν ≠ 0 := by
              intro h0; apply hq1; simp [Pi.sub_apply, unitVec, hνμ, h0]
            exact hc0_supp ν hc0ν
    have hc'_van : VanishesOn F F_cnf (T₁ ∪ T0.erase i₀) (unitVec F μ - c') := by
      have heq : unitVec F μ - c' = q' := by ext τ; dsimp only [c']; simp
      rw [heq]
      intro α hα
      rw [evalMV_substVarMV]
      apply hc0_van (Function.update α v s₀)
      intro j hj
      rw [Finset.mem_union] at hj
      rcases hj with hj1 | hj0
      · rw [kclause_eval_update_of_not_mem (hnot_T1 j hj1)]
        exact hα j (Finset.mem_union_left _ hj1)
      · by_cases hji : j = i₀
        · subst hji; exact hs₀ α
        · have hj_er : j ∈ T0.erase i₀ := Finset.mem_erase.mpr ⟨hji, hj0⟩
          rw [kclause_eval_update_of_not_mem (hnot_erase j hj_er)]
          exact hα j (Finset.mem_union_right _ hj_er)
    have hmem_er : T0.erase i₀ ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset i₀ T0) hT0_sub),
        ⟨c', hc'_supp, hc'_van⟩⟩
    have hle_min := hT0_min (T0.erase i₀) hmem_er
    have hcard_er : (T0.erase i₀).card = T0.card - 1 := Finset.card_erase_of_mem hi₀T0
    have hpos_T0 : 1 ≤ T0.card := Finset.card_pos.mpr hT0_ne
    omega

/-- **Canonical Remainder Compatibility (`remVec_compat_of_reduction`):**
Under the hypotheses of `pivotMono_reduction`, `remVec F F_cnf T₂ μ = remVec F F_cnf T₁ μ`
for every monomial `μ ⊆ V₁`. -/
theorem remVec_compat_of_reduction (F : Type) [Field F] {n k m : Nat} {F_cnf : KCNF n k m}
    {T₁ T₂ : Finset (Fin m)} {V₁ : Finset (Fin n)} (hT12 : T₁ ⊆ T₂)
    (hN1 : kcnfSetVars F_cnf T₁ ⊆ V₁)
    (huniq : ∀ T' : Finset (Fin m), T'.Nonempty → T' ⊆ T₂ \ T₁ →
      (kcnfUniqueVarsOutside F_cnf T' V₁).Nonempty)
    {μ : Finset (Fin n)} (hμV : μ ⊆ V₁) :
    remVec F F_cnf T₂ μ = remVec F F_cnf T₁ μ := by
  have hsp1 := remVec_spec F F_cnf T₁ μ
  have hind2 : Indep F F_cnf T₂ (remVec F F_cnf T₁ μ) := by
    intro ν hν hpiv2
    have hνV : ν ⊆ V₁ := remVec_vars_subset F hN1 hμV hν
    exact hsp1.2.1 ν hν (pivotMono_reduction F hT12 hN1 huniq hνV hpiv2)
  have hvan2 : VanishesOn F F_cnf T₂ (unitVec F μ - remVec F F_cnf T₁ μ) :=
    vanishesOn_mono_clauses F hT12 hsp1.2.2
  exact (remVec_unique F hind2 hvan2).symm

/-! ## Section 3: All-Field `kcnfROp` Operator, Linear `PC_F` / `PCR_F` Degree, & `2^{Ω(n)}` Size Bounds -/

/-- Global multilinear `R`-operator acting on coefficient vectors `c : Finset (Fin n) → F`:
reduces each monomial `S` modulo its local closure `kcnfClosure F_cnf r S`. -/
noncomputable def kcnfROpMV (F : Type) [Field F] {n k m : Nat} (F_cnf : KCNF n k m) (r : Nat)
    (c : Finset (Fin n) → F) : Finset (Fin n) → F :=
  ∑ S : Finset (Fin n), c S • remVec F F_cnf (kcnfClosure F_cnf r S) S

/-- Ben-Sasson–Impagliazzo (2010) / Alekhnovich–Razborov (2003) global polynomial reduction
operator `R : MvPolynomial (Fin n) F → MvPolynomial (Fin n) F` over arbitrary `[Field F]`. -/
noncomputable def kcnfROp (F : Type) [Field F] {n k m : Nat} (F_cnf : KCNF n k m) (r : Nat)
    (p : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  fromMLCoeffs F (kcnfROpMV F F_cnf r (toMLCoeffs p))

private theorem kcnfROpMV_zero (F : Type) [Field F] {n k m : Nat}
    (F_cnf : KCNF n k m) (r : Nat) :
    kcnfROpMV F F_cnf r 0 = 0 := by
  simp [kcnfROpMV]

private theorem kcnfROpMV_add (F : Type) [Field F] {n k m : Nat}
    (F_cnf : KCNF n k m) (r : Nat) (c₁ c₂ : Finset (Fin n) → F) :
    kcnfROpMV F F_cnf r (c₁ + c₂) = kcnfROpMV F F_cnf r c₁ + kcnfROpMV F F_cnf r c₂ := by
  dsimp only [kcnfROpMV]
  simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]

private theorem kcnfROpMV_smul (F : Type) [Field F] {n k m : Nat}
    (F_cnf : KCNF n k m) (r : Nat) (a : F) (c : Finset (Fin n) → F) :
    kcnfROpMV F F_cnf r (a • c) = a • kcnfROpMV F F_cnf r c := by
  dsimp only [kcnfROpMV]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_smul]

private theorem kcnfROpMV_sum {ι : Type} (F : Type) [Field F] {n k m : Nat}
    (F_cnf : KCNF n k m) (r : Nat) (s : Finset ι) (f : ι → Finset (Fin n) → F) :
    kcnfROpMV F F_cnf r (∑ i ∈ s, f i) = ∑ i ∈ s, kcnfROpMV F F_cnf r (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [kcnfROpMV_zero]
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, kcnfROpMV_add, ih]

private theorem kcnfROpMV_unitVec (F : Type) [Field F] {n k m : Nat}
    (F_cnf : KCNF n k m) (r : Nat) (S : Finset (Fin n)) :
    kcnfROpMV F F_cnf r (unitVec F S) = remVec F F_cnf (kcnfClosure F_cnf r S) S := by
  dsimp only [kcnfROpMV, unitVec]
  have heq : ∀ T : Finset (Fin n),
      (if T = S then (1 : F) else 0) • remVec F F_cnf (kcnfClosure F_cnf r T) T =
        if T = S then remVec F F_cnf (kcnfClosure F_cnf r S) S else 0 := by
    intro T
    by_cases h : T = S
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl fun T _ => heq T, Finset.sum_ite_eq']
  simp

private theorem kcnfROp_zero (F : Type) [Field F] {n k m : Nat}
    (F_cnf : KCNF n k m) (r : Nat) :
    kcnfROp F F_cnf r 0 = 0 := by
  simp [kcnfROp, toMLCoeffs_zero, kcnfROpMV_zero, fromMLCoeffs_zero]

private theorem kcnfROp_add (F : Type) [Field F] {n k m : Nat}
    (F_cnf : KCNF n k m) (r : Nat) (p q : MvPolynomial (Fin n) F) :
    kcnfROp F F_cnf r (p + q) = kcnfROp F F_cnf r p + kcnfROp F F_cnf r q := by
  simp [kcnfROp, toMLCoeffs_add, kcnfROpMV_add, fromMLCoeffs_add]

private theorem kcnfROp_smul (F : Type) [Field F] {n k m : Nat}
    (F_cnf : KCNF n k m) (r : Nat) (a : F) (p : MvPolynomial (Fin n) F) :
    kcnfROp F F_cnf r (a • p) = a • kcnfROp F F_cnf r p := by
  simp [kcnfROp, toMLCoeffs_smul, kcnfROpMV_smul, fromMLCoeffs_smul]

private theorem toMLCoeffs_mlPoly {F : Type} [Field F] {n : Nat}
    (p : MvPolynomial (Fin n) F) :
    toMLCoeffs (mlPoly p) = toMLCoeffs p := by
  rw [← fromMLCoeffs_toMLCoeffs p, toMLCoeffs_fromMLCoeffs]

private theorem kcnfROp_mlPoly (F : Type) [Field F] {n k m : Nat}
    (F_cnf : KCNF n k m) (r : Nat) (p : MvPolynomial (Fin n) F) :
    kcnfROp F F_cnf r (mlPoly p) = kcnfROp F F_cnf r p := by
  simp [kcnfROp, toMLCoeffs_mlPoly]

private theorem kcnfROp_boolAx (F : Type) [Field F] {n k m : Nat}
    (F_cnf : KCNF n k m) (r : Nat) (i : Fin n) :
    kcnfROp F F_cnf r (MvPolynomial.X i ^ 2 - MvPolynomial.X i) = 0 := by
  rw [← kcnfROp_mlPoly]
  have hz : mlPoly (1 * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) : MvPolynomial (Fin n) F) = 0 :=
    mlPoly_mul_boolAx 1 i
  rw [one_mul] at hz
  rw [hz, kcnfROp_zero]

/-- Nonvanishing on `1`: `kcnfROp F F_cnf r 1 ≠ 0` whenever `hk : 3 ≤ k` and `IsKCNFVertexExpander`. -/
theorem kcnfROp_one_ne_zero (F : Type) [Field F] {n k m r : Nat}
    {F_cnf : KCNF n k m} (hk : 3 ≤ k) (hexp : IsKCNFVertexExpander F_cnf r) :
    kcnfROp F F_cnf r (1 : MvPolynomial (Fin n) F) ≠ 0 := by
  have hto1 : toMLCoeffs (1 : MvPolynomial (Fin n) F) = unitVec F (∅ : Finset (Fin n)) := by
    nth_rw 1 [← fromMLCoeffs_unitVec_empty F (n := n)]
    exact toMLCoeffs_fromMLCoeffs _
  have hnpiv : ¬ IsPivot F F_cnf (∅ : Finset (Fin m)) (∅ : Finset (Fin n)) := by
    rintro ⟨c, hc_supp, hc_van⟩
    have hc0 : c = 0 := by
      ext ν
      by_contra hne
      have hlt := hc_supp ν hne
      have h0 : monoKey n (∅ : Finset (Fin n)) = 0 := by simp [monoKey]
      omega
    subst hc0
    rw [sub_zero] at hc_van
    have hsat : SatClauseSet F_cnf (∅ : Finset (Fin m)) (fun _ => false) := fun _ hi => by cases hi
    have hev := hc_van (fun _ => false) hsat
    rw [evalMV_unitVec] at hev
    have hm : monoEvalBool (∅ : Finset (Fin n)) (fun _ => false) = true := by
      simp [monoEvalBool]
    rw [hm] at hev
    simp at hev
  have hrem : remVec F F_cnf (kcnfClosure F_cnf r ∅) (∅ : Finset (Fin n)) = unitVec F ∅ := by
    rw [kcnfClosure_empty hk hexp]
    exact remVec_eq_unitVec_of_not_pivot F hnpiv
  have hop1 : kcnfROp F F_cnf r (1 : MvPolynomial (Fin n) F) = 1 := by
    dsimp only [kcnfROp]
    rw [hto1, kcnfROpMV_unitVec, hrem, fromMLCoeffs_unitVec_empty]
  rw [hop1]
  exact one_ne_zero

private def PolyVarsIn {F : Type} [Field F] {n : Nat}
    (V : Finset (Fin n)) (p : MvPolynomial (Fin n) F) : Prop :=
  ∀ μ ∈ p.support, μ.support ⊆ V

private theorem polyVarsIn_zero (F : Type) [Field F] {n : Nat} (V : Finset (Fin n)) :
    PolyVarsIn V (0 : MvPolynomial (Fin n) F) := by
  intro μ hμ
  rw [MvPolynomial.support_zero] at hμ
  cases hμ

private theorem polyVarsIn_one (F : Type) [Field F] {n : Nat} (V : Finset (Fin n)) :
    PolyVarsIn V (1 : MvPolynomial (Fin n) F) := by
  intro μ hμ
  have h1 : (1 : MvPolynomial (Fin n) F) = MvPolynomial.monomial 0 1 := rfl
  rw [h1] at hμ
  have h0 : μ = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)
  subst h0
  simp

private theorem polyVarsIn_neg {F : Type} [Field F] {n : Nat} {V : Finset (Fin n)}
    {p : MvPolynomial (Fin n) F} (hp : PolyVarsIn V p) : PolyVarsIn V (-p) := by
  intro μ hμ
  have hcoeff : (-p).coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
  apply hp μ
  rw [MvPolynomial.mem_support_iff]
  intro h0
  apply hcoeff
  simp [h0]

private theorem polyVarsIn_add {F : Type} [Field F] {n : Nat} {V : Finset (Fin n)}
    {p q : MvPolynomial (Fin n) F} (hp : PolyVarsIn V p) (hq : PolyVarsIn V q) :
    PolyVarsIn V (p + q) := by
  intro μ hμ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with hm | hm
  · exact hp μ hm
  · exact hq μ hm

private theorem polyVarsIn_sub {F : Type} [Field F] {n : Nat} {V : Finset (Fin n)}
    {p q : MvPolynomial (Fin n) F} (hp : PolyVarsIn V p) (hq : PolyVarsIn V q) :
    PolyVarsIn V (p - q) := by
  rw [sub_eq_add_neg]
  exact polyVarsIn_add hp (polyVarsIn_neg hq)

private theorem polyVarsIn_mul {F : Type} [Field F] {n : Nat} {V : Finset (Fin n)}
    {p q : MvPolynomial (Fin n) F} (hp : PolyVarsIn V p) (hq : PolyVarsIn V q) :
    PolyVarsIn V (p * q) := by
  intro μ hμ
  have hmul : p * q = ∑ μ₁ ∈ p.support, ∑ μ₂ ∈ q.support,
      MvPolynomial.monomial (μ₁ + μ₂) (p.coeff μ₁ * q.coeff μ₂) := by
    nth_rw 1 [MvPolynomial.as_sum p, MvPolynomial.as_sum q]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ₂ _ => ?_
    rw [MvPolynomial.monomial_mul_monomial]
  rw [hmul] at hμ
  have hmem := Finset.mem_of_subset MvPolynomial.support_sum hμ
  rcases Finset.mem_biUnion.mp hmem with ⟨μ₁, hμ₁, hμ₂'⟩
  have hmem2 := Finset.mem_of_subset MvPolynomial.support_sum hμ₂'
  rcases Finset.mem_biUnion.mp hmem2 with ⟨μ₂, hμ₂, hsing⟩
  have heq : μ = μ₁ + μ₂ := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hsing)
  subst heq
  exact Finset.Subset.trans Finsupp.support_add (Finset.union_subset (hp μ₁ hμ₁) (hq μ₂ hμ₂))

private theorem mv_X_eq_monomial (F : Type) [Field F] {n : Nat} (v : Fin n) :
    (MvPolynomial.X v : MvPolynomial (Fin n) F) = MvPolynomial.monomial (Finsupp.single v 1) 1 := by
  rw [← pow_one (MvPolynomial.X v : MvPolynomial (Fin n) F), MvPolynomial.X_pow_eq_monomial]

private theorem polyVarsIn_X (F : Type) [Field F] {n : Nat} {V : Finset (Fin n)}
    {v : Fin n} (hv : v ∈ V) : PolyVarsIn V (MvPolynomial.X v : MvPolynomial (Fin n) F) := by
  intro μ hμ
  rw [mv_X_eq_monomial] at hμ
  have h0 : μ = Finsupp.single v 1 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)
  subst h0
  exact Finset.Subset.trans Finsupp.support_single_subset (Finset.singleton_subset_iff.mpr hv)

private theorem polyVarsIn_litPoly (F : Type) [Field F] {n : Nat} {V : Finset (Fin n)}
    {l : Lit n} (hv : l.var ∈ V) : PolyVarsIn V (litPoly F l) := by
  dsimp only [litPoly]
  cases l.sign
  · exact polyVarsIn_X F hv
  · exact polyVarsIn_sub (polyVarsIn_one F V) (polyVarsIn_X F hv)

private theorem polyVarsIn_clausePoly (F : Type) [Field F] {n : Nat} {V : Finset (Fin n)}
    {c : Clause n} (hc : ∀ l ∈ c, l.var ∈ V) : PolyVarsIn V (clausePoly F c) := by
  dsimp only [clausePoly]
  induction c with
  | nil => simp [polyVarsIn_one]
  | cons l ls ih =>
      rw [List.map_cons, List.prod_cons]
      exact polyVarsIn_mul (polyVarsIn_litPoly F (hc l List.mem_cons_self))
        (ih fun l' hl' => hc l' (List.mem_cons_of_mem l hl'))

private theorem toMLCoeffs_subset_of_polyVarsIn {F : Type} [Field F] {n : Nat}
    {V : Finset (Fin n)} {p : MvPolynomial (Fin n) F} (hp : PolyVarsIn V p)
    {S : Finset (Fin n)} (hne : toMLCoeffs p S ≠ 0) : S ⊆ V := by
  classical
  dsimp only [toMLCoeffs] at hne
  rw [mlPoly_eq_sum, MvPolynomial.coeff_sum] at hne
  have hex : ∃ τ ∈ p.support,
      (MvPolynomial.monomial (clampMono τ) (p.coeff τ)).coeff (monoOfFinset S) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finset.sum_eq_zero hall)
  rcases hex with ⟨τ, hτ, hcoeff⟩
  rw [MvPolynomial.coeff_monomial] at hcoeff
  have heq : clampMono τ = monoOfFinset S := by
    by_contra hneq
    simp [hneq] at hcoeff
  rw [clampMono_eq_monoOfFinset_support, monoOfFinset_inj] at heq
  subst heq
  exact hp τ hτ

private theorem closure_outside_unique_of_sub {n k m r : Nat} {F_cnf : KCNF n k m}
    (hk : 3 ≤ k) (hexp : IsKCNFVertexExpander F_cnf r)
    {S : Finset (Fin n)} (hS16 : 16 * S.card ≤ r)
    {T₂ : Finset (Fin m)} (hT₂ : T₂.card ≤ r / 4) (_h12 : kcnfClosure F_cnf r S ⊆ T₂) :
    ∀ T' : Finset (Fin m), T'.Nonempty → T' ⊆ T₂ \ kcnfClosure F_cnf r S →
      (kcnfUniqueVarsOutside F_cnf T' (kcnfClosureVars F_cnf r S)).Nonempty := by
  intro T' hT'ne hT'sub
  have hT'r : T'.card ≤ r / 4 :=
    le_trans (Finset.card_le_card (Finset.Subset.trans hT'sub Finset.sdiff_subset)) hT₂
  have hdisj : Disjoint T' (kcnfClosure F_cnf r S) :=
    Finset.disjoint_left.mpr fun i hi => (Finset.mem_sdiff.mp (hT'sub hi)).2
  have hout := kcnfClosure_outside_vertex_expansion hk hexp hS16 hT'ne hT'r hdisj
  have hle : (4 * k + 1) * T'.card ≤
      8 * (kcnfSetVars F_cnf T' \ kcnfClosureVars F_cnf r S).card := by
    change (4 * k + 1) * T'.card ≤
      8 * (kcnfSetVars F_cnf T' \ (S ∪ kcnfSetVars F_cnf (kcnfClosure F_cnf r S))).card
    exact le_of_lt hout
  exact kcnfUniqueVarsOutside_nonempty F_cnf T' (kcnfClosureVars F_cnf r S) hT'ne hle

/-- Every clause axiom `clausePoly F (F_cnf i).toClause` maps to `0` under `kcnfROp F F_cnf r`
whenever `hk : 3 ≤ k`, `IsKCNFVertexExpander F_cnf r`, and `16 * k ≤ r`. -/
theorem kcnfROp_clausePoly_eq_zero (F : Type) [Field F] {n k m r : Nat}
    {F_cnf : KCNF n k m} (hk : 3 ≤ k) (hexp : IsKCNFVertexExpander F_cnf r)
    (hr : 16 * k ≤ r) (i : Fin m) :
    kcnfROp F F_cnf r (clausePoly F (F_cnf i).toClause) = 0 := by
  classical
  let c := toMLCoeffs (clausePoly F (F_cnf i).toClause)
  let V_i := kcnfRowVars F_cnf i
  let T₂ := kcnfClosure F_cnf r V_i
  have hrVi : 16 * V_i.card ≤ r :=
    le_trans (Nat.mul_le_mul_left 16 (kcnfRowVars_card_le F_cnf i)) hr
  have hT₂_len : T₂.card ≤ r / 4 := (kcnfClosure_spec hk hexp hrVi).2.1
  have hvars : PolyVarsIn V_i (clausePoly F (F_cnf i).toClause) := by
    refine polyVarsIn_clausePoly F fun l hl => ?_
    dsimp only [KClause.toClause] at hl
    rw [List.mem_map] at hl
    rcases hl with ⟨r₀, _, rfl⟩
    exact Finset.mem_image.mpr ⟨r₀, Finset.mem_univ _, rfl⟩
  have hrem_eq : kcnfROpMV F F_cnf r c = remLin F F_cnf T₂ c := by
    dsimp only [kcnfROpMV, remLin]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hcS : c S = 0
    · simp [hcS]
    · have hSV : S ⊆ V_i := toMLCoeffs_subset_of_polyVarsIn hvars hcS
      have hS16 : 16 * S.card ≤ r := le_trans (Nat.mul_le_mul_left 16 (Finset.card_le_card hSV)) hrVi
      have h12 : kcnfClosure F_cnf r S ⊆ T₂ := kcnfClosure_mono hk hexp hSV hrVi
      have hcompat := remVec_compat_of_reduction F h12 Finset.subset_union_right
        (closure_outside_unique_of_sub hk hexp hS16 hT₂_len h12) Finset.subset_union_left
      rw [hcompat]
  have hvan : VanishesOn F F_cnf T₂ c := by
    intro α hα
    rw [← eval_boolAssign_eq_evalMV_toMLCoeffs, eval_clausePoly]
    have hiT₂ : i ∈ T₂ := mem_kcnfClosure_rowVars hk hexp hr i
    simp [hα i hiT₂]
  have hzero : remLin F F_cnf T₂ c = 0 := remLin_eq_zero_of_vanishes F hvan
  dsimp only [kcnfROp]
  change fromMLCoeffs F (kcnfROpMV F F_cnf r c) = 0
  rw [hrem_eq, hzero, fromMLCoeffs_zero]

private theorem toMLCoeffs_X_mul_unitVec (F : Type) [Field F] {n : Nat}
    (v : Fin n) (S : Finset (Fin n)) :
    toMLCoeffs (MvPolynomial.X v * fromMLCoeffs F (unitVec F S)) = unitVec F (insert v S) := by
  rw [fromMLCoeffs_unitVec, mv_X_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [← toMLCoeffs_mlPoly, mlPoly_monomial, add_comm, monoOfFinset_insert, ← fromMLCoeffs_unitVec,
    toMLCoeffs_fromMLCoeffs]

private theorem toMLCoeffs_sum {ι : Type} (F : Type) [Field F] {n : Nat}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) F) :
    toMLCoeffs (∑ i ∈ s, f i) = ∑ i ∈ s, toMLCoeffs (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [toMLCoeffs_zero]
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toMLCoeffs_add, ih]

private theorem fromMLCoeffs_eq_sum_unitVec (F : Type) [Field F] {n : Nat}
    (c : Finset (Fin n) → F) :
    fromMLCoeffs F c = ∑ S : Finset (Fin n), c S • fromMLCoeffs F (unitVec F S) := by
  calc fromMLCoeffs F c = ∑ S : Finset (Fin n), MvPolynomial.monomial (monoOfFinset S) (c S) := rfl
    _ = ∑ S : Finset (Fin n), c S • MvPolynomial.monomial (monoOfFinset S) 1 :=
        Finset.sum_congr rfl fun S _ => by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    _ = ∑ S : Finset (Fin n), c S • fromMLCoeffs F (unitVec F S) :=
        Finset.sum_congr rfl fun S _ => by rw [fromMLCoeffs_unitVec]

private theorem toMLCoeffs_X_mul (F : Type) [Field F] {n : Nat}
    (v : Fin n) (p : MvPolynomial (Fin n) F) :
    toMLCoeffs (MvPolynomial.X v * p) =
      ∑ S : Finset (Fin n), toMLCoeffs p S • unitVec F (insert v S) := by
  have hml : mlPoly (MvPolynomial.X v * p) =
      mlPoly (MvPolynomial.X v * fromMLCoeffs F (toMLCoeffs p)) := by
    rw [mul_comm (MvPolynomial.X v) p, mlPoly_mul_left, mul_comm (mlPoly p) (MvPolynomial.X v),
      ← fromMLCoeffs_toMLCoeffs p]
  rw [← toMLCoeffs_mlPoly, hml, toMLCoeffs_mlPoly]
  nth_rw 1 [fromMLCoeffs_eq_sum_unitVec F (toMLCoeffs p)]
  rw [Finset.mul_sum, toMLCoeffs_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mul_smul_comm, toMLCoeffs_smul, toMLCoeffs_X_mul_unitVec]

private theorem toMLCoeffs_X_mul_fromMLCoeffs (F : Type) [Field F] {n : Nat}
    (v : Fin n) (c : Finset (Fin n) → F) :
    toMLCoeffs (MvPolynomial.X v * fromMLCoeffs F c) =
      ∑ S : Finset (Fin n), c S • unitVec F (insert v S) := by
  rw [toMLCoeffs_X_mul, toMLCoeffs_fromMLCoeffs]

/-- Multiplicative compatibility of `kcnfROp`: for every polynomial `q` of degree strictly below
`r / (16 * (4 * k + 1))` and every variable `v : Fin n`,
`kcnfROp F F_cnf r (X_v * q) = kcnfROp F F_cnf r (X_v * kcnfROp F F_cnf r q)`. -/
theorem kcnfROp_mulVar_compat (F : Type) [Field F] {n k m r : Nat}
    {F_cnf : KCNF n k m} (hk : 3 ≤ k) (hexp : IsKCNFVertexExpander F_cnf r)
    {q : MvPolynomial (Fin n) F} (hq : polyDeg q < r / (16 * (4 * k + 1))) (v : Fin n) :
    kcnfROp F F_cnf r (MvPolynomial.X v * q) =
      kcnfROp F F_cnf r (MvPolynomial.X v * kcnfROp F F_cnf r q) := by
  let d_pc := r / (16 * (4 * k + 1))
  have hsingle : ∀ S : Finset (Fin n), S.card < d_pc →
      kcnfROpMV F F_cnf r (unitVec F (insert v S)) =
        kcnfROpMV F F_cnf r
          (toMLCoeffs (MvPolynomial.X v * fromMLCoeffs F (remVec F F_cnf (kcnfClosure F_cnf r S) S))) := by
    intro S hS_lt
    have hS_bound : 16 * ((4 * k + 1) * S.card + 1) ≤ r :=
      calc 16 * ((4 * k + 1) * S.card + 1)
          ≤ 16 * ((4 * k + 1) * (S.card + 1)) := by
            apply Nat.mul_le_mul_left
            rw [Nat.mul_add, Nat.mul_one]
            exact Nat.add_le_add_left (by omega) _
        _ = (16 * (4 * k + 1)) * (S.card + 1) := by ring
        _ ≤ (16 * (4 * k + 1)) * d_pc := Nat.mul_le_mul_left _ hS_lt
        _ ≤ r := Nat.mul_div_le r (16 * (4 * k + 1))
    have hS16 : 16 * S.card ≤ r :=
      calc 16 * S.card
          ≤ 16 * ((4 * k + 1) * S.card + 1) :=
            Nat.mul_le_mul_left _ (le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_succ _))
        _ ≤ r := hS_bound
    have hins_bound : 16 * ((4 * k + 1) * (insert v S).card) ≤ r :=
      calc 16 * ((4 * k + 1) * (insert v S).card)
          = (16 * (4 * k + 1)) * (insert v S).card := by ring
        _ ≤ (16 * (4 * k + 1)) * (S.card + 1) :=
            Nat.mul_le_mul_left _ (Finset.card_insert_le v S)
        _ ≤ (16 * (4 * k + 1)) * d_pc := Nat.mul_le_mul_left _ hS_lt
        _ ≤ r := Nat.mul_div_le r (16 * (4 * k + 1))
    have hins16 : 16 * (insert v S).card ≤ r :=
      calc 16 * (insert v S).card
          ≤ 16 * ((4 * k + 1) * (insert v S).card) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
        _ ≤ r := hins_bound
    let T₂ := kcnfClosure F_cnf r (insert v S)
    have hT₂_len : T₂.card ≤ r / 4 := (kcnfClosure_spec hk hexp hins16).2.1
    let rS := remVec F F_cnf (kcnfClosure F_cnf r S) S
    let V_S := kcnfClosureVars F_cnf r S
    have hV_S_bound : 16 * (V_S ∪ {v}).card ≤ r := by
      have hv1 : V_S.card ≤ (4 * k + 1) * S.card := kcnfClosureVars_card_le hk hexp hS16
      have hv2 : (V_S ∪ {v}).card ≤ V_S.card + 1 := le_trans (Finset.card_union_le _ _) (by simp)
      calc 16 * (V_S ∪ {v}).card
          ≤ 16 * ((4 * k + 1) * S.card + 1) := Nat.mul_le_mul_left 16 (by omega)
        _ ≤ r := hS_bound
    have hRHS_eq : kcnfROpMV F F_cnf r (toMLCoeffs (MvPolynomial.X v * fromMLCoeffs F rS)) =
        remLin F F_cnf T₂ (toMLCoeffs (MvPolynomial.X v * fromMLCoeffs F rS)) := by
      rw [toMLCoeffs_X_mul_fromMLCoeffs, kcnfROpMV_sum]
      dsimp only [remLin]
      have hT_congr : ∀ T : Finset (Fin n),
          kcnfROpMV F F_cnf r (rS T • unitVec F (insert v T)) =
            (∑ x : Finset (Fin n),
              (rS T • unitVec F (insert v T)) x • remVec F F_cnf T₂ x) := by
        intro T
        rw [kcnfROpMV_smul, kcnfROpMV_unitVec]
        have hunit_rem : (∑ x : Finset (Fin n),
            (rS T • unitVec F (insert v T)) x • remVec F F_cnf T₂ x) =
            rS T • remVec F F_cnf T₂ (insert v T) := by
          have heq : ∀ x : Finset (Fin n),
              (rS T • unitVec F (insert v T)) x • remVec F F_cnf T₂ x =
                if x = insert v T then rS T • remVec F F_cnf T₂ (insert v T) else 0 := by
            intro x
            by_cases hx : x = insert v T
            · subst hx; simp [unitVec]
            · simp [unitVec, hx]
          rw [Finset.sum_congr rfl fun x _ => heq x, Finset.sum_ite_eq']
          simp
        rw [hunit_rem]
        by_cases hrT : rS T = 0
        · simp [hrT]
        · have hTV : T ⊆ V_S := remVec_vars_subset F Finset.subset_union_right
            Finset.subset_union_left hrT
          have hinsT_sub : insert v T ⊆ V_S ∪ {v} := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hwT
            · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
            · exact Finset.mem_union_left _ (hTV hwT)
          have hinsT16 : 16 * (insert v T).card ≤ r :=
            le_trans (Nat.mul_le_mul_left 16 (Finset.card_le_card hinsT_sub)) hV_S_bound
          have hcl_sub : kcnfClosure F_cnf r (insert v T) ⊆ T₂ := by
            have h1 : kcnfClosure F_cnf r (insert v T) ⊆ kcnfClosure F_cnf r (V_S ∪ {v}) :=
              kcnfClosure_mono hk hexp hinsT_sub hV_S_bound
            have h2 : kcnfClosure F_cnf r (V_S ∪ {v}) = kcnfClosure F_cnf r (S ∪ {v}) :=
              kcnfClosure_vars_insert_eq hk hexp hS_bound
            have h3 : S ∪ {v} = insert v S := by
              rw [Finset.union_comm, ← Finset.insert_eq]
            rwa [h2, h3] at h1
          have hcompat := remVec_compat_of_reduction F hcl_sub Finset.subset_union_right
            (closure_outside_unique_of_sub hk hexp hinsT16 hT₂_len hcl_sub)
            Finset.subset_union_left
          rw [hcompat]
      have hsplit_sum :
          (∑ T : Finset (Fin n), kcnfROpMV F F_cnf r (rS T • unitVec F (insert v T))) =
          ∑ T : Finset (Fin n),
            ∑ x : Finset (Fin n), (rS T • unitVec F (insert v T)) x • remVec F F_cnf T₂ x :=
        Finset.sum_congr rfl fun T _ => hT_congr T
      rw [hsplit_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_apply, Finset.sum_smul]
    have hLHS_eq : kcnfROpMV F F_cnf r (unitVec F (insert v S)) =
        remLin F F_cnf T₂ (unitVec F (insert v S)) := by
      rw [kcnfROpMV_unitVec]
      dsimp only [remLin]
      symm
      have heq : ∀ x : Finset (Fin n),
          unitVec F (insert v S) x • remVec F F_cnf T₂ x =
            if x = insert v S then remVec F F_cnf T₂ (insert v S) else 0 := by
        intro x
        by_cases hx : x = insert v S
        · subst hx; simp [unitVec]
        · simp [unitVec, hx]
      rw [Finset.sum_congr rfl fun x _ => heq x, Finset.sum_ite_eq']
      simp
      rfl
    rw [hLHS_eq, hRHS_eq]
    apply sub_eq_zero.mp
    rw [← remLin_sub]
    refine remLin_eq_zero_of_vanishes F ?_
    have hclS_sub : kcnfClosure F_cnf r S ⊆ T₂ :=
      kcnfClosure_mono hk hexp (Finset.subset_insert v S) hins16
    intro α hα
    have hαS : SatClauseSet F_cnf (kcnfClosure F_cnf r S) α := fun i hi => hα i (hclS_sub hi)
    have hvanS : evalMV F (unitVec F S - rS) α = 0 :=
      (remVec_spec F F_cnf (kcnfClosure F_cnf r S) S).2.2 α hαS
    have hev1 : evalMV F (unitVec F (insert v S)) α =
        MvPolynomial.eval (boolAssign F α) (MvPolynomial.X v * fromMLCoeffs F (unitVec F S)) := by
      rw [← toMLCoeffs_X_mul_unitVec F v S, ← eval_boolAssign_eq_evalMV_toMLCoeffs]
    have hev2 : evalMV F (toMLCoeffs (MvPolynomial.X v * fromMLCoeffs F rS)) α =
        MvPolynomial.eval (boolAssign F α) (MvPolynomial.X v * fromMLCoeffs F rS) :=
      (eval_boolAssign_eq_evalMV_toMLCoeffs F _ α).symm
    have hsub_coeffs : fromMLCoeffs F (unitVec F S) - fromMLCoeffs F rS =
        fromMLCoeffs F (unitVec F S - rS) := by
      dsimp only [fromMLCoeffs]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      exact (map_sub (MvPolynomial.monomial (monoOfFinset T)) (unitVec F S T) (rS T)).symm
    rw [evalMV_sub, hev1, hev2, map_mul, map_mul, ← mul_sub, ← map_sub, hsub_coeffs,
      eval_boolAssign_fromMLCoeffs, hvanS, mul_zero]
  dsimp only [kcnfROp]
  congr 1
  rw [toMLCoeffs_X_mul]
  have hRHS_mv : toMLCoeffs (MvPolynomial.X v * fromMLCoeffs F (kcnfROpMV F F_cnf r (toMLCoeffs q))) =
      ∑ S : Finset (Fin n), toMLCoeffs q S •
        toMLCoeffs (MvPolynomial.X v * fromMLCoeffs F (remVec F F_cnf (kcnfClosure F_cnf r S) S)) := by
    dsimp only [kcnfROpMV]
    have hfc : fromMLCoeffs F (∑ S : Finset (Fin n), toMLCoeffs q S • remVec F F_cnf (kcnfClosure F_cnf r S) S) =
        ∑ S : Finset (Fin n), toMLCoeffs q S • fromMLCoeffs F (remVec F F_cnf (kcnfClosure F_cnf r S) S) := by
      dsimp only [fromMLCoeffs]
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul]
    rw [hfc, Finset.mul_sum, toMLCoeffs_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [mul_smul_comm, toMLCoeffs_smul]
  rw [hRHS_mv, kcnfROpMV_sum, kcnfROpMV_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [kcnfROpMV_smul, kcnfROpMV_smul]
  by_cases hqS : toMLCoeffs q S = 0
  · simp [hqS]
  · have hdegS : S.card < d_pc := lt_of_le_of_lt (card_le_polyDeg_of_toMLCoeffs_ne_zero hqS) hq
    rw [hsingle S hdegS]

private theorem polyDeg_mul_X_ge {F : Type} [Field F] {n : Nat} (v : Fin n)
    {q : MvPolynomial (Fin n) F} (hq : q ≠ 0) :
    polyDeg q + 1 ≤ polyDeg (MvPolynomial.X v * q) := by
  have hne : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
  obtain ⟨μ, hμ, hμ_max⟩ := Finset.exists_max_image q.support (fun τ => τ.sum (fun _ k => k)) hne
  have hdeg_le : polyDeg q ≤ μ.sum (fun _ k => k) :=
    Finset.sup_le fun τ hτ => hμ_max τ hτ
  have hXmul : (MvPolynomial.X v * q).coeff (μ + Finsupp.single v 1) = q.coeff μ := by
    nth_rw 1 [MvPolynomial.as_sum q]
    rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ τ ∈ q.support,
        (MvPolynomial.X v * MvPolynomial.monomial τ (q.coeff τ)).coeff (μ + Finsupp.single v 1) =
          if τ = μ then q.coeff μ else 0 := by
      intro τ _
      rw [mv_X_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial,
        add_comm]
      by_cases hτμ : τ = μ
      · subst hτμ; simp
      · have hne' : τ + Finsupp.single v 1 ≠ μ + Finsupp.single v 1 := fun h =>
          hτμ (add_right_cancel h)
        simp [hτμ, hne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hμ]
  have hmem_supp : μ + Finsupp.single v 1 ∈ (MvPolynomial.X v * q).support := by
    rw [MvPolynomial.mem_support_iff, hXmul]
    exact MvPolynomial.mem_support_iff.mp hμ
  have hsum_add : (μ + Finsupp.single v 1).sum (fun _ k => k) = μ.sum (fun _ k => k) + 1 := by
    rw [Finsupp.sum_add_index (fun _ _ => rfl) (fun _ _ _ _ => rfl), Finsupp.sum_single_index rfl]
  have hle_deg := MvPolynomial.le_totalDegree hmem_supp
  dsimp only [polyDeg] at hdeg_le ⊢
  omega

private theorem mem_pcLinesAux_of_mem {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) :
    ∀ (steps : List (PCStep R n)) (acc : List (MvPolynomial (Fin n) R))
      {p : MvPolynomial (Fin n) R}, p ∈ acc → p ∈ pcLinesAux axioms acc steps := by
  intro steps
  induction steps with
  | nil => intro acc p hp; exact hp
  | cons s ss ih =>
      intro acc p hp
      exact ih _ (List.mem_append_left _ hp)

private theorem pcEvalStep_getD_mem_or_zero {R : Type} [CommRing R] {n : Nat}
    (l : List (MvPolynomial (Fin n) R)) (idx : Nat) :
    l.getD idx 0 = 0 ∨ l.getD idx 0 ∈ l := by
  by_cases h : idx < l.length
  · right
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  · left
    exact List.getD_eq_default _ _ (Nat.le_of_not_lt h)

/-- **All-Field Vertex-Expander `PC_F` Degree Lower Bound (`kcnf_pc_deg_lb`):**
For every `k ≥ 3`, vertex-expanding `F_cnf : KCNF n k m` with `16 * k ≤ r`, and EVERY field
`[Field F]`, every `PC_F` refutation `π` of `F_cnf.toCNF` has degree at least `r / (16 * (4 * k + 1)) + 1`. -/
theorem kcnf_pc_deg_lb (F : Type) [Field F] {n k m r : Nat} {F_cnf : KCNF n k m}
    (hk : 3 ≤ k) (hexp : IsKCNFVertexExpander F_cnf r) (hr : 16 * k ≤ r)
    (π : PCProof F (F_cnf.toCNF.map (clausePoly F))) :
    r / (16 * (4 * k + 1)) + 1 ≤ π.deg := by
  by_contra hlt
  have hdeg_le : π.deg ≤ r / (16 * (4 * k + 1)) := Nat.le_of_not_lt hlt
  let axioms := F_cnf.toCNF.map (clausePoly F)
  have hall_deg : ∀ p ∈ pcLines axioms π.steps, polyDeg p ≤ r / (16 * (4 * k + 1)) := by
    intro p hp
    have hfold : ∀ (ls : List Nat) (init : Nat),
        (∀ x ∈ ls, x ≤ ls.foldl max init) ∧ init ≤ ls.foldl max init := by
      intro ls
      induction ls with
      | nil => intro init; exact ⟨fun _ h => (by cases h), le_rfl⟩
      | cons a as ih =>
          intro init
          obtain ⟨ih1, ih2⟩ := ih (max init a)
          refine ⟨fun x hx => ?_, le_trans (le_max_left _ _) ih2⟩
          rcases List.mem_cons.mp hx with rfl | hm
          · exact le_trans (le_max_right _ _) ih2
          · exact ih1 x hm
    have hmx := (hfold ((pcLines axioms π.steps).map polyDeg) 0).1 (polyDeg p)
      (List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact le_trans hmx hdeg_le
  have hax_zero : ∀ j : Nat, kcnfROp F F_cnf r (axioms.getD j 0) = 0 := by
    intro j
    rcases pcEvalStep_getD_mem_or_zero axioms j with h0 | hm
    · rw [h0, kcnfROp_zero]
    · obtain ⟨c, hc, heqc⟩ := List.mem_map.mp hm
      dsimp only [KCNF.toCNF] at hc
      obtain ⟨i, _, heqi⟩ := List.mem_map.mp hc
      rw [← heqc, ← heqi]
      exact kcnfROp_clausePoly_eq_zero F hk hexp hr i
  have hinv : ∀ (steps : List (PCStep F n)) (acc : List (MvPolynomial (Fin n) F)),
      (∀ p ∈ acc, kcnfROp F F_cnf r p = 0) →
      (∀ p ∈ pcLinesAux axioms acc steps, polyDeg p ≤ r / (16 * (4 * k + 1))) →
      ∀ p ∈ pcLinesAux axioms acc steps, kcnfROp F F_cnf r p = 0 := by
    intro steps
    induction steps with
    | nil => intro acc hacc _ p hp; exact hacc p hp
    | cons s ss ih =>
        intro acc hacc hdegs p hp
        refine ih (acc ++ [pcEvalStep axioms acc s]) ?_ hdegs p hp
        intro q hq
        rcases List.mem_append.mp hq with hqa | hqs
        · exact hacc q hqa
        · have hqeq : q = pcEvalStep axioms acc s := List.mem_singleton.mp hqs
          subst hqeq
          have hq_mem : pcEvalStep axioms acc s ∈ pcLinesAux axioms acc (s :: ss) :=
            mem_pcLinesAux_of_mem axioms ss _ (List.mem_append_right acc (List.mem_singleton_self _))
          have hq_deg : polyDeg (pcEvalStep axioms acc s) ≤ r / (16 * (4 * k + 1)) :=
            hdegs _ hq_mem
          cases s with
          | axiomStep j => exact hax_zero j
          | boolStep i => exact kcnfROp_boolAx F F_cnf r i
          | lincomb a idx₁ b idx₂ =>
              dsimp only [pcEvalStep]
              have h1 : kcnfROp F F_cnf r (acc.getD idx₁ 0) = 0 := by
                rcases pcEvalStep_getD_mem_or_zero acc idx₁ with h0 | hm
                · rw [h0, kcnfROp_zero]
                · exact hacc _ hm
              have h2 : kcnfROp F F_cnf r (acc.getD idx₂ 0) = 0 := by
                rcases pcEvalStep_getD_mem_or_zero acc idx₂ with h0 | hm
                · rw [h0, kcnfROp_zero]
                · exact hacc _ hm
              rw [kcnfROp_add, kcnfROp_smul, kcnfROp_smul, h1, h2, smul_zero, smul_zero, add_zero]
          | mulVar idx v =>
              dsimp only [pcEvalStep] at hq_deg ⊢
              by_cases h0 : acc.getD idx 0 = 0
              · rw [h0, mul_zero, kcnfROp_zero]
              · have hdeg_lt : polyDeg (acc.getD idx 0) < r / (16 * (4 * k + 1)) := by
                  have hge := polyDeg_mul_X_ge v h0
                  omega
                have hzero : kcnfROp F F_cnf r (acc.getD idx 0) = 0 := by
                  rcases pcEvalStep_getD_mem_or_zero acc idx with hz | hm
                  · exact absurd hz h0
                  · exact hacc _ hm
                rw [kcnfROp_mulVar_compat F hk hexp hdeg_lt v, hzero, mul_zero, kcnfROp_zero]
  have h1_mem : (1 : MvPolynomial (Fin n) F) ∈ pcLines axioms π.steps :=
    List.mem_of_getLast? π.last_one
  have h1_zero := hinv π.steps [] (fun _ h => by cases h) hall_deg 1 h1_mem
  exact kcnfROp_one_ne_zero F hk hexp h1_zero

/-- **All-Field Vertex-Expander `PCR_F` Degree Lower Bound (`kcnf_pcr_deg_lb`):**
lifted via `pcr_to_pc` over every `[Field F]`. -/
theorem kcnf_pcr_deg_lb (F : Type) [Field F] {n k m r : Nat} {F_cnf : KCNF n k m}
    (hk : 3 ≤ k) (hexp : IsKCNFVertexExpander F_cnf r) (hr : 16 * k ≤ r)
    (π : PCRProof F F_cnf.toCNF) :
    r / (16 * (4 * k + 1)) + 1 ≤ π.deg := by
  obtain ⟨π', hdeg_le, _⟩ := pcr_to_pc (R := F) (id : Fin n → Fin n) π
  exact le_trans (kcnf_pc_deg_lb F hk hexp hr π') hdeg_le

private theorem kcnf_toCNF_cnfMaxLen_le {n k m : Nat} (F_cnf : KCNF n k m) :
    cnfMaxLen F_cnf.toCNF ≤ k := by
  refine cnfMaxLen_le_of_all fun c hc => ?_
  dsimp only [KCNF.toCNF] at hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  simp [KClause.toClause]

/-- **All-Field Vertex-Expander `PCR_F` Exponential Monomial-Size Lower Bound (`kcnf_pcr_size_lb`):**
coupled via `pcr_degree_to_monomial_size_lb` over every `[Field F]`. -/
theorem kcnf_pcr_size_lb (F : Type) [Field F] {n k m r : Nat} {F_cnf : KCNF n k m}
    (hk : 3 ≤ k) (hexp : IsKCNFVertexExpander F_cnf r) (hr : 16 * k ≤ r)
    (π : PCRProof F F_cnf.toCNF) :
    2 ^ ((r / (16 * (4 * k + 1)) - k) ^ 2 / (8 * n)) ≤ π.size := by
  have hdeg_min : ∀ π' : PCRProof F F_cnf.toCNF, r / (16 * (4 * k + 1)) + 1 ≤ π'.deg :=
    fun π' => kcnf_pcr_deg_lb F hk hexp hr π'
  have hsz := pcr_degree_to_monomial_size_lb hdeg_min π
  have hmax := kcnf_toCNF_cnfMaxLen_le F_cnf
  have hsub_le : r / (16 * (4 * k + 1)) - k ≤
      r / (16 * (4 * k + 1)) + 1 - (cnfMaxLen F_cnf.toCNF + 1) := by omega
  have hsq := Nat.pow_le_pow_left hsub_le 2
  have hdiv := Nat.div_le_div_right (c := 8 * n) hsq
  exact le_trans (Nat.pow_le_pow_right (by decide) hdiv) hsz

/-- High-probability set of good `m = Δ * n`-clause `k`-CNFs for all-field `PC_F` and `PCR_F`
lower bounds: unsatisfiable and outside `badVertexExpKCNFs n k (Δ * n) (expLinRadius k Δ n) 1 8`. -/
noncomputable def goodRandomPCKCNFs (n k Δ : Nat) : Finset (KCNF n k (Δ * n)) := by
  classical
  exact (Finset.univ : Finset (KCNF n k (Δ * n))).filter (fun F_cnf =>
    F_cnf.toCNF.Unsatisfiable ∧
    F_cnf ∉ badVertexExpKCNFs n k (Δ * n) (expLinRadius k Δ n) 1 8)

/-- Uniform `PC_F` / `PCR_F` linear-degree divisor constant `32 * expM0 k Δ * (4 * k + 1)`. -/
def pcDegConst (k Δ : Nat) : Nat :=
  32 * expM0 k Δ * (4 * k + 1)

/-- Uniform `PCR_F` exponential-size constant (independent of field `F` and `n`). -/
def pcrExpConst (k Δ : Nat) : Nat :=
  max (k * (2 * pcDegConst k Δ) + 1) (16 * (2 * pcDegConst k Δ) ^ 2)

/-- Every `F_cnf ∈ goodRandomPCKCNFs n k Δ` already lies in `goodRandomKCNFs n k Δ` whenever `3 ≤ k`. -/
theorem goodRandomPCKCNFs_subset_goodRandomKCNFs {n k Δ : Nat} (hk : 3 ≤ k) :
    goodRandomPCKCNFs n k Δ ⊆ goodRandomKCNFs n k Δ := by
  intro F_cnf hF
  classical
  simp only [goodRandomPCKCNFs, Finset.mem_filter, Finset.mem_univ, true_and] at hF
  simp only [goodRandomKCNFs, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hF.1, ?_⟩
  have hfrac := badVertexExpKCNFs_complement_fracBoundaryExpander hk (b := 1) (d := 8)
    (by decide) (by omega) hF.2
  have heq : 8 * (k - 2) - 2 * 1 = 8 * k - 18 := by omega
  rwa [heq] at hfrac

private theorem pow2_ge_sq_of_ge8 : ∀ q : Nat, 8 ≤ q → q * q ≤ 2 ^ q := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
      intro hq
      by_cases h8 : q = 8
      · subst h8; decide
      · have hq1 : 8 ≤ q - 1 := by omega
        have ih' := ih (q - 1) (by omega) hq1
        have hstep : q * q ≤ 2 * ((q - 1) * (q - 1)) := by
          have : q = (q - 1) + 1 := by omega
          nth_rw 1 2 [this]
          have h9 : 8 ≤ q - 1 := hq1
          nlinarith only [h9]
        have hpow : 2 ^ q = 2 * 2 ^ (q - 1) := by
          have : q = (q - 1) + 1 := by omega
          nth_rw 1 [this]
          rw [Nat.pow_succ, Nat.mul_comm]
        omega

private theorem kcnf_cnfSize_le {n k m : Nat} (F_cnf : KCNF n k m) :
    cnfSize F_cnf.toCNF ≤ m * (k + 1) := by
  have hgen : ∀ (L : CNF n), (∀ c ∈ L, c.length ≤ k) → cnfSize L ≤ L.length * (k + 1) := by
    intro L
    induction L with
    | nil => intro _; simp [cnfSize]
    | cons c cs ih =>
        intro h
        have hc := h c List.mem_cons_self
        have hcs := ih fun d hd => h d (List.mem_cons_of_mem c hd)
        simp only [cnfSize, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
  have hall : ∀ c ∈ F_cnf.toCNF, c.length ≤ k := by
    intro c hc
    dsimp only [KCNF.toCNF] at hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    simp [KClause.toClause]
  have h1 := hgen F_cnf.toCNF hall
  have hlen : F_cnf.toCNF.length = m := by simp [KCNF.toCNF]
  rwa [hlen] at h1

private theorem expM0_pos {k Δ : Nat} (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) : 1 ≤ expM0 k Δ := by
  have h1 : 1 ≤ expConcBase k := by
    dsimp only [expConcBase]
    have h3 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    have hk1 : 1 ≤ (k - 1) ^ k := Nat.one_le_pow k (k - 1) (by omega)
    nlinarith only [h3, hk1]
  dsimp only [expM0]
  exact Nat.one_le_pow 8 _ (by nlinarith only [h1, hΔ])

/-- **Ben-Sasson–Impagliazzo (2010) & Alekhnovich–Razborov (2003) All-Field Random `k`-CNF
Lower Bound (`random_kcnf_pcr_exp_lb_all_fields`):**
for every `k ≥ 3`, density `Δ` above the unsatisfiability threshold `(2 : ℝ)^k * Real.log 2 ≤ Δ`,
and every `n ≥ 1`:
1. The good vertex-expander unsatisfiable set `goodRandomPCKCNFs n k Δ ⊆ goodRandomKCNFs n k Δ` has
   complement fraction `≤ goodRandomKCNFBadConst k Δ / n`;
2. On EVERY `F_cnf ∈ goodRandomPCKCNFs n k Δ` and OVER EVERY FIELD `(F : Type) [Field F]`:
   - `PC_F` and `PCR_F` require linear degree `≥ n / pcDegConst k Δ + 1` (for `16 * k ≤ expLinRadius k Δ n`);
   - `PCR_F` requires exponential monomial size `≥ 2 ^ (n / pcrExpConst k Δ)` with uniform constant
     `pcrExpConst k Δ` independent of `[Field F]` and `n`. -/
theorem random_kcnf_pcr_exp_lb_all_fields {n k Δ : Nat} (hn : 1 ≤ n) (hk : 3 ≤ k)
    (hΔ_thresh : (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)) :
    (Finset.univ \ goodRandomPCKCNFs n k Δ).card * n ≤
      goodRandomKCNFBadConst k Δ * Fintype.card (KCNF n k (Δ * n)) ∧
    (∀ F_cnf ∈ goodRandomPCKCNFs n k Δ,
      F_cnf.toCNF.Unsatisfiable ∧
      F_cnf ∈ goodRandomKCNFs n k Δ ∧
      ∀ (F : Type) [Field F],
        (16 * k ≤ expLinRadius k Δ n →
          (∀ π : PCProof F (F_cnf.toCNF.map (clausePoly F)), n / pcDegConst k Δ + 1 ≤ π.deg) ∧
          (∀ π : PCRProof F F_cnf.toCNF, n / pcDegConst k Δ + 1 ≤ π.deg)) ∧
        (∀ π : PCRProof F F_cnf.toCNF, 2 ^ (n / pcrExpConst k Δ) ≤ π.size)) := by
  classical
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hΔ_pos_R : (0 : ℝ) < (Δ : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hlog2_pos) hΔ_thresh
  have hΔ1 : 1 ≤ Δ := by
    by_contra h0
    have : Δ = 0 := by omega
    subst this
    norm_num at hΔ_pos_R
  have hsim := goodRandomKCNF_simultaneous_whp hn hk hΔ_thresh
  let N₀ := Fintype.card (KCNF n k (Δ * n))
  let U := unsatDecayBase k Δ
  have hU1 : 1 ≤ U := by
    have h8 : 8 ≤ 2 ^ k := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk)
    have hp := Nat.one_le_pow Δ (2 ^ k - 1) (by omega)
    dsimp only [U, unsatDecayBase]
    omega
  have hbad_whp : (Finset.univ \ goodRandomPCKCNFs n k Δ).card * n ≤
      goodRandomKCNFBadConst k Δ * N₀ := by
    by_cases hn_small : n < 64 * U ^ 2
    · have hc : (Finset.univ \ goodRandomPCKCNFs n k Δ).card ≤ N₀ := by
        simpa [N₀] using Finset.card_le_univ (Finset.univ \ goodRandomPCKCNFs n k Δ)
      calc (Finset.univ \ goodRandomPCKCNFs n k Δ).card * n
          ≤ N₀ * (64 * U ^ 2) := Nat.mul_le_mul hc (le_of_lt hn_small)
        _ = (64 * U ^ 2) * N₀ := Nat.mul_comm _ _
        _ ≤ goodRandomKCNFBadConst k Δ * N₀ := Nat.mul_le_mul_right _ (le_max_right _ _)
    · have hn_ge : 64 * U ^ 2 ≤ n := Nat.le_of_not_lt hn_small
      have hq_ge : 64 * U ≤ n / U := by
        rw [Nat.le_div_iff_mul_le hU1]
        have : 64 * U * U = 64 * U ^ 2 := by ring
        omega
      have hq8 : 8 ≤ n / U := le_trans (by omega) hq_ge
      have hsq := pow2_ge_sq_of_ge8 (n / U) hq8
      have hn_le_2q : n ≤ 2 ^ (n / U) := by
        have hlt : n < U * (n / U + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
          exact Nat.lt_div_mul_add hU1
        have h1 : U * (n / U + 1) ≤ (n / U) * (n / U) := by
          have : U + 1 ≤ 2 * U := by omega
          calc U * (n / U + 1) = U * (n / U) + U := by ring
            _ ≤ (n / U) * (n / U) := by
              have huq : U ≤ n / U := le_trans (by omega) hq_ge
              have hq1 : U * (n / U) + U ≤ (64 * U) * (n / U) := by
                have h2u : 2 ≤ 64 * U := by omega
                have : U ≤ n / U := huq
                nlinarith only [hU1, huq]
              nlinarith only [hq1, hq_ge]
        omega
      have hsat_le : (satKCNFs n k (Δ * n)).card * n ≤ N₀ := by
        calc (satKCNFs n k (Δ * n)).card * n
            ≤ (satKCNFs n k (Δ * n)).card * 2 ^ (n / U) := Nat.mul_le_mul_left _ hn_le_2q
          _ ≤ N₀ := hsim.2.1
      have hbv := badVertexExpKCNFs_card_linear_O_inv_n hk hn hΔ1 (le_rfl : Δ * n ≤ Δ * n)
      have hcov : Finset.univ \ goodRandomPCKCNFs n k Δ ⊆
          satKCNFs n k (Δ * n) ∪ badVertexExpKCNFs n k (Δ * n) (expLinRadius k Δ n) 1 8 := by
        intro F_cnf hF
        have hnot : ¬ (F_cnf.toCNF.Unsatisfiable ∧
            F_cnf ∉ badVertexExpKCNFs n k (Δ * n) (expLinRadius k Δ n) 1 8) := by
          simpa [goodRandomPCKCNFs] using (Finset.mem_sdiff.mp hF).2
        by_cases hs : F_cnf ∈ satKCNFs n k (Δ * n)
        · exact Finset.mem_union_left _ hs
        · refine Finset.mem_union_right _ ?_
          by_contra hnb
          apply hnot
          refine ⟨?_, hnb⟩
          intro α
          by_contra hne
          apply hs
          simp only [satKCNFs, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨α, ?_⟩
          cases hv : F_cnf.toCNF.eval α <;> simp_all
      have hcard_un : (Finset.univ \ goodRandomPCKCNFs n k Δ).card ≤
          (satKCNFs n k (Δ * n)).card +
            (badVertexExpKCNFs n k (Δ * n) (expLinRadius k Δ n) 1 8).card :=
        le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
      calc (Finset.univ \ goodRandomPCKCNFs n k Δ).card * n
          ≤ ((satKCNFs n k (Δ * n)).card +
              (badVertexExpKCNFs n k (Δ * n) (expLinRadius k Δ n) 1 8).card) * n :=
            Nat.mul_le_mul_right n hcard_un
        _ = (satKCNFs n k (Δ * n)).card * n +
              (badVertexExpKCNFs n k (Δ * n) (expLinRadius k Δ n) 1 8).card * n := Nat.add_mul _ _ _
        _ ≤ N₀ + expBadConst k Δ * N₀ := Nat.add_le_add hsat_le hbv
        _ = (expBadConst k Δ + 1) * N₀ := by ring
        _ ≤ goodRandomKCNFBadConst k Δ * N₀ := Nat.mul_le_mul_right _ (le_max_left _ _)
  refine ⟨hbad_whp, fun F_cnf hF => ?_⟩
  have hF_good := goodRandomPCKCNFs_subset_goodRandomKCNFs hk hF
  simp only [goodRandomPCKCNFs, Finset.mem_filter, Finset.mem_univ, true_and] at hF
  have hexp : IsKCNFVertexExpander F_cnf (expLinRadius k Δ n) :=
    badVertexExpKCNFs_complement_isKCNFVertexExpander hF.2
  have hdiv_eq : expLinRadius k Δ n / (16 * (4 * k + 1)) = n / pcDegConst k Δ := by
    dsimp only [expLinRadius, pcDegConst]
    rw [Nat.div_div_eq_div_mul]
    congr 1
    ring
  refine ⟨hF.1, hF_good, fun F _ => ⟨fun hr => ⟨fun π => ?_, fun π => ?_⟩, fun π => ?_⟩⟩
  · have hpc := kcnf_pc_deg_lb F hk hexp hr π
    rwa [hdiv_eq] at hpc
  · have hpcr := kcnf_pcr_deg_lb F hk hexp hr π
    rwa [hdiv_eq] at hpcr
  · by_cases hbig : pcrExpConst k Δ ≤ n
    · let D_pcr := 2 * pcDegConst k Δ
      have hD_pos : 1 ≤ D_pcr := by
        have hm := expM0_pos hk hΔ1
        dsimp only [D_pcr, pcDegConst]
        nlinarith only [hm, hk]
      have hn_kD : k * D_pcr ≤ n :=
        le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) hbig)
      have hn_16D2 : 16 * D_pcr ^ 2 ≤ n := le_trans (le_max_right _ _) hbig
      have h16k : 16 * k ≤ expLinRadius k Δ n := by
        dsimp only [expLinRadius]
        rw [Nat.le_div_iff_mul_le (by have := expM0_pos hk hΔ1; omega)]
        have hD_ge : 32 * expM0 k Δ ≤ D_pcr := by
          dsimp only [D_pcr, pcDegConst]
          have := expM0_pos hk hΔ1
          nlinarith only [hk, this]
        calc 16 * k * (2 * expM0 k Δ) = k * (32 * expM0 k Δ) := by ring
          _ ≤ k * D_pcr := Nat.mul_le_mul_left k hD_ge
          _ ≤ n := hn_kD
      have hsz := kcnf_pcr_size_lb F hk hexp h16k π
      rw [hdiv_eq] at hsz
      let q := n / D_pcr
      have hq_ge_k : k ≤ q := (Nat.le_div_iff_mul_le hD_pos).mpr hn_kD
      have hq1 : 1 ≤ q := le_trans (by omega : 1 ≤ k) hq_ge_k
      have hq_sub : q ≤ n / pcDegConst k Δ - k := by
        have hq2 : 2 * q ≤ n / pcDegConst k Δ := by
          have : q = (n / pcDegConst k Δ) / 2 := by
            dsimp only [q, D_pcr]
            rw [Nat.mul_comm 2 (pcDegConst k Δ), ← Nat.div_div_eq_div_mul]
          rw [this]
          exact Nat.mul_div_le (n / pcDegConst k Δ) 2
        omega
      have hn_lt : 8 * n ≤ 16 * D_pcr * q := by
        have hlt : n < D_pcr * (q + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
          exact Nat.lt_div_mul_add hD_pos
        have h2q : q + 1 ≤ 2 * q := by omega
        have hle : n ≤ 2 * D_pcr * q := by
          have := Nat.mul_le_mul_left D_pcr h2q
          nlinarith only [hlt, this]
        calc 8 * n ≤ 8 * (2 * D_pcr * q) := Nat.mul_le_mul_left 8 hle
          _ = 16 * D_pcr * q := by ring
      have hexp_le : n / pcrExpConst k Δ ≤ (n / pcDegConst k Δ - k) ^ 2 / (8 * n) := by
        have h1 : n / pcrExpConst k Δ ≤ n / (16 * D_pcr ^ 2) :=
          Nat.div_le_div_left (le_max_right _ _) (by positivity)
        have h2 : n / (16 * D_pcr ^ 2) = q / (16 * D_pcr) := by
          dsimp only [q]
          rw [Nat.div_div_eq_div_mul]
          congr 1
          ring
        have h3 : q / (16 * D_pcr) ≤ q ^ 2 / (8 * n) := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          calc q / (16 * D_pcr) * (8 * n)
              ≤ q / (16 * D_pcr) * (16 * D_pcr * q) := Nat.mul_le_mul_left _ hn_lt
            _ = q * (q / (16 * D_pcr) * (16 * D_pcr)) := by ring
            _ ≤ q * q := Nat.mul_le_mul_left q (Nat.div_mul_le_self q (16 * D_pcr))
            _ = q ^ 2 := by ring
        have h4 : q ^ 2 / (8 * n) ≤ (n / pcDegConst k Δ - k) ^ 2 / (8 * n) :=
          Nat.div_le_div_right (Nat.pow_le_pow_left hq_sub 2)
        omega
      exact le_trans (Nat.pow_le_pow_right (by decide) hexp_le) hsz
    · have hz : n / pcrExpConst k Δ = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hbig)
      rw [hz, Nat.pow_zero]
      exact π.one_le_size

/-- **All-Field `PC_F` & `AlgNS_F` Lifting Along Expander Sequences (`random_kcnf_pc_algns_exp_lb_of_family`):**
for ANY family `F_fam : (n : Nat) → KCNF n k (Δ * n)` landing in `goodRandomPCKCNFs n k Δ`
(such sequences exist unconditionally above threshold for all `n > goodRandomKCNFBadConst k Δ`)
and EVERY field `(F : Type) [Field F]`, both `PCProof F` and `AlgNSRefutation F` require size
`≥ 2 ^ (n / C_F)` for all `n ≥ C_F`. -/
theorem random_kcnf_pc_algns_exp_lb_of_family {k Δ : Nat} (hk : 3 ≤ k)
    (hΔ_thresh : (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ))
    (F_fam : (n : Nat) → KCNF n k (Δ * n))
    (hgood : ∀ n : Nat, 1 ≤ n → F_fam n ∈ goodRandomPCKCNFs n k Δ) :
    (∀ n : Nat, ∀ (F : Type) [Field F], ∀ π : PCRProof F (F_fam n).toCNF,
      2 ^ (n / pcrExpConst k Δ) ≤ π.size) ∧
    (∀ (F : Type) [Field F], ∃ C_F : Nat, 1 ≤ C_F ∧ ∀ n, C_F ≤ n →
      (∀ π : PCProof F ((F_fam n).toCNF.map (clausePoly F)), 2 ^ (n / C_F) ≤ π.size) ∧
      (∀ π : AlgNSRefutation F ((F_fam n).toCNF.map (clausePoly F)), 2 ^ (n / C_F) ≤ π.size)) := by
  have hC_pos : 1 ≤ pcrExpConst k Δ := le_trans (by decide : 1 ≤ 1)
    (le_trans (Nat.le_add_left 1 _) (le_max_left _ _))
  have hpcr_all : ∀ n : Nat, ∀ (F : Type) [Field F], ∀ π : PCRProof F (F_fam n).toCNF,
      2 ^ (n / pcrExpConst k Δ) ≤ π.size := by
    intro n F _ π
    by_cases hn0 : n = 0
    · subst hn0; simp [π.one_le_size]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      exact (((random_kcnf_pcr_exp_lb_all_fields hn1 hk hΔ_thresh).2 (F_fam n) (hgood n hn1)).2.2
        F).2 π
  refine ⟨hpcr_all, fun F _ => ?_⟩
  have hcs : ∀ n : Nat, cnfSize (F_fam n).toCNF ≤ (Δ * (k + 1)) * (n + 2) := fun n =>
    calc cnfSize (F_fam n).toCNF ≤ (Δ * n) * (k + 1) := kcnf_cnfSize_le (F_fam n)
      _ = Δ * (k + 1) * n := by ring
      _ ≤ Δ * (k + 1) * (n + 2) := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨C_pc, hC_pc, hpc_lb⟩ := exp_lb_of_pSimulates (pcr_p_simulates_pc F)
    (fun n => n) (fun n => (F_fam n).toCNF) (C_v := 1) (C_s := Δ * (k + 1))
    (C_lb := pcrExpConst k Δ) hC_pos (fun n => by omega) hcs
    (fun n _ π' => hpcr_all n F π')
  obtain ⟨C_ns, hC_ns, hns_lb⟩ := exp_lb_of_pSimulates (pcr_p_simulates_algNS F)
    (fun n => n) (fun n => (F_fam n).toCNF) (C_v := 1) (C_s := Δ * (k + 1))
    (C_lb := pcrExpConst k Δ) hC_pos (fun n => by omega) hcs
    (fun n _ π' => hpcr_all n F π')
  let C_F := max C_pc C_ns
  refine ⟨C_F, le_trans hC_pc (le_max_left _ _), fun n hn => ⟨fun π => ?_, fun π => ?_⟩⟩
  · exact le_trans
      (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (le_max_left _ _) hC_pc))
      (hpc_lb n (le_trans (le_max_left _ _) hn) π)
  · exact le_trans
      (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (le_max_right _ _) hC_ns))
      (hns_lb n (le_trans (le_max_right _ _) hn) π)

/-- Existence of good vertex-expander random `k`-CNFs for all `n > goodRandomKCNFBadConst k Δ`. -/
theorem goodRandomPCKCNFs_nonempty {n k Δ : Nat} (hn : goodRandomKCNFBadConst k Δ < n)
    (hk : 3 ≤ k) (hΔ_thresh : (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)) :
    (goodRandomPCKCNFs n k Δ).Nonempty := by
  have hn1 : 1 ≤ n := by omega
  have hbad := (random_kcnf_pcr_exp_lb_all_fields hn1 hk hΔ_thresh).1
  have hN0_pos : 0 < Fintype.card (KCNF n k (Δ * n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
    exact Fintype.card_pos_iff.mpr ⟨fun _ _ => ⟨⟨0, hn1⟩, true⟩⟩
  have hlt : (Finset.univ \ goodRandomPCKCNFs n k Δ).card < Fintype.card (KCNF n k (Δ * n)) := by
    nlinarith only [hbad, hn, hN0_pos]
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  rw [hemp, Finset.sdiff_empty, Finset.card_univ] at hlt
  exact Nat.lt_irrefl _ hlt

/-- **Random `3`-CNF All-Field `PC_F` & `PCR_F` Specialization at `Δ ≥ 6` (`random_3cnf_pcr_exp_lb_all_fields`):**
for `k = 3`, `6 ≤ Δ`, and `n ≥ 1`, `8 * ln 2 < 6 ≤ Δ` holds unconditionally, giving `1 - O(1/n)`
whp `2^{Ω(n)}` `PCR_F` size and `Ω(n)` `PC_F`/`PCR_F` degree bounds over **every field `[Field F]`**. -/
theorem random_3cnf_pcr_exp_lb_all_fields {n Δ : Nat} (hn : 1 ≤ n) (hΔ : 6 ≤ Δ) :
    (Finset.univ \ goodRandomPCKCNFs n 3 Δ).card * n ≤
      goodRandomKCNFBadConst 3 Δ * Fintype.card (KCNF n 3 (Δ * n)) ∧
    (∀ F_cnf ∈ goodRandomPCKCNFs n 3 Δ,
      F_cnf.toCNF.Unsatisfiable ∧
      F_cnf ∈ goodRandomKCNFs n 3 Δ ∧
      ∀ (F : Type) [Field F],
        (48 ≤ expLinRadius 3 Δ n →
          (∀ π : PCProof F (F_cnf.toCNF.map (clausePoly F)), n / pcDegConst 3 Δ + 1 ≤ π.deg) ∧
          (∀ π : PCRProof F F_cnf.toCNF, n / pcDegConst 3 Δ + 1 ≤ π.deg)) ∧
        (∀ π : PCRProof F F_cnf.toCNF, 2 ^ (n / pcrExpConst 3 Δ) ≤ π.size)) := by
  have hlog2 : Real.log 2 < 3 / 4 := by
    have h4 : (2 : ℝ) < Real.exp (3 / 4) := by
      have hs := Real.sum_le_exp_of_nonneg (x := (3 : ℝ) / 4) (by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
      norm_num at hs
      exact lt_of_lt_of_le (by norm_num) hs
    have hlog := Real.log_lt_log (by norm_num) h4
    rwa [Real.log_exp] at hlog
  have hthresh : (2 : ℝ) ^ 3 * Real.log 2 ≤ (Δ : ℝ) := by
    have hΔR : (6 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    nlinarith only [hlog2, hΔR]
  simpa using random_kcnf_pcr_exp_lb_all_fields hn (by decide : 3 ≤ 3) hthresh

end PNP.BenSassonImpagliazzoRandomPCRLB

