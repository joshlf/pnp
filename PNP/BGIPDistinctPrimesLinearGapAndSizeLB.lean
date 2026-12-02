/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BGIPBinomialExpansionDegreeLB
import PNP.IPSPCSizeDegreeTradeoff
import PNP.AlgebraicProofSimulations
import PNP.AlekhnovichRazborovExpanderPC

/-!
# BGIP Sharp Linear Degree Gaps, Ring Generalization (`ℤ_m` vs. `ℤ_r`), and `2^{Ω(n)}` `PCR` Separations

This module combines the constant-degree characteristic-`p` / `ZMod m` collapse of
`BGIPBinomialIdealAndModPTseitinCore` with the uniform linear `Ω(n)` degree lower bounds of
`BGIPBinomialExpansionDegreeLB` and the Impagliazzo–Pudlák–Sgall size–degree trade-offs
(`pcr_degree_to_monomial_size_lb`, `ips_pc_size_degree_tradeoff`) to establish the main separation
theorems of Buss–Grigoriev–Impagliazzo–Pitassi (*JCSS* **62**(2):267–289, 2001,
`doi:10.1006/jcss.2000.1726`):

1. **Ring-homomorphism pullback (`Section 1`):** Any ring homomorphism `φ : R →+* S` induces
   degree- and size-nonincreasing maps on `AlgNSRefutation`, `PCProof`, and `PCRProof`
   (`mapAlgNS_cnf`, `mapPC_cnf`, `mapPCR_cnf`), yielding `PSimulates` transfers
   (`pSimulates_of_ringHom`) and quotient-field degree lower bounds over `ZMod r` and `ℤ`
   (`bgip_ring_hom_degree_lb`).
2. **Explicit `MOD_m` expander family and `2^{Ω_m(n)}` size lower bounds (`Section 2`):**
   `explicitModMTseitinCNF m n` is unconditionally unsatisfiable for every `m ≥ 2`, has width
   `≤ 22 * (m - 1)` and linear CNF size, admits constant-degree `≤ 22 * (m - 1)` and quadratic-size
   `AlgNS_{ℤ_m}` / constant-degree `PC_{ℤ_m}` refutations (`explicitModMTseitinCNF_zmodM_ub`), and
   requires degree `> n / 200` and `2 ^ (n / C_lb)` monomial size in both `PC_R` and `PCR_R` over
   every nontrivial commutative ring `R` mapping to a field `F` with `(m : F) ≠ 0`
   (`explicitModMTseitinCNF_exp_size_lb`).
3. **Sharp distinct-prime gaps, `PC_ℚ` / `PC_ℤ` domination, and `ℤ_m` vs. `ℤ_r` ring dichotomy
   (`Section 3`):**
   - For **every pair of distinct primes `p ≠ q`**, `O_p(1)` (`≤ 22 * (p - 1)`) vs. `> n / 200`
     linear degree gaps in both directions (`bgip_distinct_primes_linear_degree_gap`), plus
     unconditional `2^{Ω(n)}` `PCR` size separations and pairwise incomparability
     `NS_{𝔽_p} ⋈_p NS_{𝔽_q}`, `PC_{𝔽_p} ⋈_p PC_{𝔽_q}`, `PCR_{𝔽_p} ⋈_p PCR_{𝔽_q}`
     (`bgip_distinct_primes_incomparability`).
   - For **every prime `p ≥ 2`**, every characteristic-`0` field `F` (including `ℚ`) and `ℤ` suffer
     a `≤ 22 * (p - 1)` vs. `> n / 200` linear degree gap and `2^{Ω_p(n)}` size gap against
     `PC_{𝔽_p}` / `AlgNS_{𝔽_p}` (`bgip_charZero_and_int_linear_gap`).
   - **Ring generalization (`ℤ_m` vs. `ℤ_r`):** whenever `m, r ≥ 2` and `m` has a prime factor
     `p ∤ r`, `MOD_p` Tseitin separates `𝔽_p` from `ℤ_r`, while `MOD_r` Tseitin separates `ℤ_r`
     (`≤ 22 * (r - 1)` degree, polynomial size) from `ℤ_m` (`> n / 200` degree, `2^{Ω_r(n)}`
     `PCR_{ℤ_m}` size) via `ZMod m →+* ZMod p` (`bgip_ring_prime_factor_separation`). When each of
     `m, r` has a prime factor not dividing the other, `NS_{ℤ_m} ⋈_p NS_{ℤ_r}`,
     `PC_{ℤ_m} ⋈_p PC_{ℤ_r}`, and `PCR_{ℤ_m} ⋈_p PCR_{ℤ_r}` hold with two-sided linear degree gaps
     (`bgip_ring_mutual_incomparability`), whereas `r ∣ m` gives degree- and size-preserving
     simulation of `ℤ_m` by `ℤ_r` (`bgip_ring_divisibility_simulates`).

## References

- Samuel R. Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001), *Linear gaps
  between degrees for the polynomial calculus modulo distinct primes*, J. Comput. Syst. Sci.
  62(2):267–289 (`doi:10.1006/jcss.2000.1726`).
- Russell Impagliazzo, Pavel Pudlák, and Jiří Sgall (1999), *Lower bounds for the polynomial
  calculus and the Gröbner basis algorithm*, Comput. Complexity 8(2):127–144.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BGIPDistinctPrimesLinearGapAndSizeLB

open Classical in
attribute [local instance] Classical.propDecidable

open scoped BigOperators
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.BussFregePHP (cnfSize PSimulates)
open PNP.DAGResolutionWidthSize (TseitinGraph incEdges totalCharge xorList)
open PNP.AlgebraicProofCore (polyDeg polySize litPoly clausePoly PCStep pcEvalStep pcLinesAux
  pcLines PCProof AlgNSRefutation pcrClausePoly twinBoolAx pcrAxioms PCRProof
  algNSCNFSystem pcCNFSystem pcrCNFSystem pc_p_simulates_algNS
  polyDeg_clausePoly_le polySize_C_le)
open PNP.AlgebraicProofSimulations (pcr_p_simulates_pc pcr_p_simulates_algNS)
open PNP.PCRMultilinearizationCore (cnfMaxLen cnfMaxLen_le_of_all)
open PNP.PCRSizeDegreeTradeoff (pcr_degree_to_monomial_size_lb)
open PNP.IPSPCSizeDegreeTradeoff (axiomsMaxDeg axiomsMaxDeg_le_of_all ips_pc_size_degree_tradeoff)
open PNP.AlekhnovichRazborovExpanderPC (PIncomparable not_pSimulates_of_poly_and_exp
  exp_lb_of_pSimulates)
open PNP.GrigorievLinearNSAndPCLowerBound (explicitTseitinGraph numE_pos_of_connected
  explicit_grigorievHyp)
open PNP.AlekhnovichRazborovTseitinWidthLB (explicit_mgt_tseitin_dagRes_exp_lb)
open PNP.BGIPBinomialIdealAndModPTseitinCore
open PNP.BGIPBinomialExpansionDegreeLB

/-! ## Section 1: Ring-Homomorphism Pullback for `AlgNS`, `PC`, and `PCR` -/

section RingHomPullback

variable {R S : Type} [CommRing R] [CommRing S]

/-- Applying `MvPolynomial.map φ` cannot increase `polyDeg`. -/
theorem polyDeg_map_le (φ : R →+* S) {n : Nat} (p : MvPolynomial (Fin n) R) :
    polyDeg (MvPolynomial.map φ p) ≤ polyDeg p :=
  Finset.sup_mono (MvPolynomial.support_map_subset φ p)

/-- Applying `MvPolynomial.map φ` cannot increase monomial count `polySize`. -/
theorem polySize_map_le (φ : R →+* S) {n : Nat} (p : MvPolynomial (Fin n) R) :
    polySize (MvPolynomial.map φ p) ≤ polySize p :=
  Finset.card_le_card (MvPolynomial.support_map_subset φ p)

/-- `MvPolynomial.map φ` preserves `litPoly`. -/
theorem map_litPoly (φ : R →+* S) {n : Nat} (l : Lit n) :
    MvPolynomial.map φ (litPoly R l) = litPoly S l := by
  dsimp only [litPoly]
  cases l.sign <;> simp

/-- `MvPolynomial.map φ` preserves `clausePoly`. -/
theorem map_clausePoly (φ : R →+* S) {n : Nat} (c : Clause n) :
    MvPolynomial.map φ (clausePoly R c) = clausePoly S c := by
  dsimp only [clausePoly]
  rw [map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun l _ => map_litPoly φ l

/-- `MvPolynomial.map φ` preserves `pcrClausePoly`. -/
theorem map_pcrClausePoly (φ : R →+* S) {n : Nat} (c : Clause n) :
    MvPolynomial.map φ (pcrClausePoly R c) = pcrClausePoly S c := by
  dsimp only [pcrClausePoly]
  rw [map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun l _ => by simp

/-- `MvPolynomial.map φ` preserves `twinBoolAx`. -/
theorem map_twinBoolAx (φ : R →+* S) {n : Nat} (v : Fin n) :
    MvPolynomial.map φ (twinBoolAx R v) = twinBoolAx S v := by
  simp [twinBoolAx]

/-- `MvPolynomial.map φ` maps `pcrAxioms R cnf` to `pcrAxioms S cnf`. -/
theorem map_pcrAxioms (φ : R →+* S) {n : Nat} (cnf : CNF n) :
    (pcrAxioms R cnf).map (MvPolynomial.map φ) = pcrAxioms S cnf := by
  dsimp only [pcrAxioms]
  rw [List.map_append, List.map_map, List.map_map]
  congr 1
  · exact List.map_congr_left fun c _ => map_pcrClausePoly φ c
  · exact List.map_congr_left fun v _ => map_twinBoolAx φ v

/-- Map a single `PCStep R n` along `φ : R →+* S`. -/
def mapPCStep (φ : R →+* S) {n : Nat} : PCStep R n → PCStep S n
  | .axiomStep j => .axiomStep j
  | .boolStep i => .boolStep i
  | .lincomb a i₁ b i₂ => .lincomb (φ a) i₁ (φ b) i₂
  | .mulVar idx v => .mulVar idx v

private theorem list_getD_map_zero {α β : Type} [Zero α] [Zero β] (f : α → β) (hf0 : f 0 = 0) :
    ∀ (xs : List α) (idx : Nat), (xs.map f).getD idx 0 = f (xs.getD idx 0)
  | [], idx => by simp [hf0]
  | _ :: _, 0 => rfl
  | _ :: xs, idx + 1 => list_getD_map_zero f hf0 xs idx

private theorem pcEvalStep_map (φ : R →+* S) {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (acc : List (MvPolynomial (Fin n) R))
    (s : PCStep R n) :
    pcEvalStep (axioms.map (MvPolynomial.map φ)) (acc.map (MvPolynomial.map φ)) (mapPCStep φ s) =
      MvPolynomial.map φ (pcEvalStep axioms acc s) := by
  cases s with
  | axiomStep j =>
      exact list_getD_map_zero (MvPolynomial.map φ) (map_zero _) axioms j
  | boolStep i =>
      simp [mapPCStep, pcEvalStep]
  | lincomb a i₁ b i₂ =>
      simp only [mapPCStep, pcEvalStep, list_getD_map_zero (MvPolynomial.map φ) (map_zero _),
        map_add, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]
  | mulVar idx v =>
      simp only [mapPCStep, pcEvalStep, list_getD_map_zero (MvPolynomial.map φ) (map_zero _),
        map_mul, MvPolynomial.map_X]

private theorem pcLinesAux_map (φ : R →+* S) {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) :
    ∀ (ss : List (PCStep R n)) (acc : List (MvPolynomial (Fin n) R)),
      pcLinesAux (axioms.map (MvPolynomial.map φ)) (acc.map (MvPolynomial.map φ))
        (ss.map (mapPCStep φ)) =
        (pcLinesAux axioms acc ss).map (MvPolynomial.map φ)
  | [], _ => rfl
  | s :: ss, acc => by
      simp only [List.map_cons, pcLinesAux]
      rw [pcEvalStep_map, ← List.map_singleton, ← List.map_append]
      exact pcLinesAux_map φ axioms ss _

/-- Map a `PCProof R axioms` along `φ : R →+* S` to `PCProof S (axioms.map (MvPolynomial.map φ))`. -/
noncomputable def mapPCProof (φ : R →+* S) {n : Nat} {axioms : List (MvPolynomial (Fin n) R)}
    (π : PCProof R axioms) : PCProof S (axioms.map (MvPolynomial.map φ)) where
  steps := π.steps.map (mapPCStep φ)
  last_one := by
    have hlines : pcLines (axioms.map (MvPolynomial.map φ)) (π.steps.map (mapPCStep φ)) =
        (pcLines axioms π.steps).map (MvPolynomial.map φ) :=
      pcLinesAux_map φ axioms π.steps []
    change (pcLines (axioms.map (MvPolynomial.map φ)) (π.steps.map (mapPCStep φ))).getLast? = some 1
    rw [hlines, List.getLast?_map, π.last_one]
    simp

private theorem foldl_max_map_le {α : Type} (f g : α → Nat) (hfg : ∀ x, f x ≤ g x) :
    ∀ (xs : List α) (a b : Nat), a ≤ b →
      (xs.map f).foldl max a ≤ (xs.map g).foldl max b
  | [], _, _, hab => hab
  | x :: xs, a, b, hab =>
      foldl_max_map_le f g hfg xs (max a (f x)) (max b (g x)) (max_le_max hab (hfg x))

private theorem list_sum_map_le {α : Type} (f g : α → Nat) (hfg : ∀ x, f x ≤ g x) :
    ∀ xs : List α, (xs.map f).sum ≤ (xs.map g).sum
  | [] => le_rfl
  | x :: xs => Nat.add_le_add (hfg x) (list_sum_map_le f g hfg xs)

/-- Mapping a `PCProof` along `φ : R →+* S` does not increase degree. -/
theorem mapPCProof_deg_le (φ : R →+* S) {n : Nat} {axioms : List (MvPolynomial (Fin n) R)}
    (π : PCProof R axioms) : (mapPCProof φ π).deg ≤ π.deg := by
  dsimp only [PCProof.deg, mapPCProof]
  have hlines : pcLines (axioms.map (MvPolynomial.map φ)) (π.steps.map (mapPCStep φ)) =
      (pcLines axioms π.steps).map (MvPolynomial.map φ) :=
    pcLinesAux_map φ axioms π.steps []
  rw [hlines, List.map_map]
  exact foldl_max_map_le (polyDeg ∘ MvPolynomial.map φ) polyDeg (fun p => polyDeg_map_le φ p)
    (pcLines axioms π.steps) 0 0 le_rfl

/-- Mapping a `PCProof` along `φ : R →+* S` does not increase monomial size. -/
theorem mapPCProof_size_le (φ : R →+* S) {n : Nat} {axioms : List (MvPolynomial (Fin n) R)}
    (π : PCProof R axioms) : (mapPCProof φ π).size ≤ π.size := by
  dsimp only [PCProof.size, mapPCProof]
  have hlines : pcLines (axioms.map (MvPolynomial.map φ)) (π.steps.map (mapPCStep φ)) =
      (pcLines axioms π.steps).map (MvPolynomial.map φ) :=
    pcLinesAux_map φ axioms π.steps []
  rw [hlines, List.map_map]
  exact Nat.add_le_add_right
    (list_sum_map_le (polySize ∘ MvPolynomial.map φ) polySize (fun p => polySize_map_le φ p)
      (pcLines axioms π.steps)) 1

/-- Map an `AlgNSRefutation R axioms` along `φ : R →+* S`. -/
noncomputable def mapAlgNSRefutation (φ : R →+* S) {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : AlgNSRefutation R axioms) :
    AlgNSRefutation S (axioms.map (MvPolynomial.map φ)) where
  axPolys := π.axPolys.map (MvPolynomial.map φ)
  axLen := by simp [π.axLen]
  boolPolys := fun i => MvPolynomial.map φ (π.boolPolys i)
  sum_eq_one := by
    have h := congrArg (MvPolynomial.map φ) π.sum_eq_one
    rw [map_add, map_sum, map_sum, map_one] at h
    rw [← h]
    congr 1
    · refine Fintype.sum_equiv (Fin.castOrderIso (List.length_map _)).toEquiv _ _ fun j => ?_
      simp [List.getElem_map]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp

/-- Mapping an `AlgNSRefutation` along `φ : R →+* S` does not increase degree. -/
theorem mapAlgNSRefutation_deg_le (φ : R →+* S) {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : AlgNSRefutation R axioms) :
    (mapAlgNSRefutation φ π).deg ≤ π.deg := by
  dsimp only [AlgNSRefutation.deg, mapAlgNSRefutation]
  refine max_le (le_trans ?_ (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
  · refine Finset.sup_le fun j _ => ?_
    have hj : j.val < axioms.length := by simpa using j.isLt
    let j' : Fin axioms.length := ⟨j.val, hj⟩
    refine le_trans ?_ (Finset.le_sup (Finset.mem_univ j'))
    dsimp only [j']
    simp only [List.getElem_map]
    by_cases h1 : MvPolynomial.map φ (π.axPolys[j.val]'(by rw [π.axLen]; exact hj)) = 0 ∨
        MvPolynomial.map φ axioms[j.val] = 0
    · simp only [h1, ↓reduceIte]; exact Nat.zero_le _
    · by_cases h2 : π.axPolys[j.val]'(by rw [π.axLen]; exact hj) = 0 ∨ axioms[j.val] = 0
      · exfalso
        rcases h2 with h2 | h2
        · exact h1 (Or.inl (by rw [h2, map_zero]))
        · exact h1 (Or.inr (by rw [h2, map_zero]))
      · simp only [h1, h2, ↓reduceIte]
        exact Nat.add_le_add (polyDeg_map_le φ _) (polyDeg_map_le φ _)
  · refine Finset.sup_le fun i _ => ?_
    refine le_trans ?_ (Finset.le_sup (Finset.mem_univ i))
    by_cases h1 : MvPolynomial.map φ (π.boolPolys i) = 0
    · simp only [h1, ↓reduceIte]; exact Nat.zero_le _
    · by_cases h2 : π.boolPolys i = 0
      · exact False.elim (h1 (by rw [h2, map_zero]))
      · simp only [h1, h2, ↓reduceIte]
        exact Nat.add_le_add_right (polyDeg_map_le φ _) 2

/-- Mapping an `AlgNSRefutation` along `φ : R →+* S` does not increase monomial size. -/
theorem mapAlgNSRefutation_size_le (φ : R →+* S) {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : AlgNSRefutation R axioms) :
    (mapAlgNSRefutation φ π).size ≤ π.size := by
  dsimp only [AlgNSRefutation.size, mapAlgNSRefutation]
  let ax' := π.axPolys.map (MvPolynomial.map φ)
  let A' := axioms.map (MvPolynomial.map φ)
  have hlenA : A'.length = axioms.length := List.length_map _
  have hlenAx : ax'.length = A'.length := by simp only [ax', A', List.length_map, π.axLen]
  have h1 : (∑ j : Fin A'.length,
      polySize (ax'[j.val]'(by rw [hlenAx]; exact j.isLt)) * polySize A'[j.val]) ≤
      ∑ j : Fin axioms.length,
        polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize axioms[j.val] := by
    rw [Fintype.sum_equiv (Fin.castOrderIso hlenA).toEquiv _
      (fun j : Fin axioms.length =>
        polySize (MvPolynomial.map φ (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt))) *
          polySize (MvPolynomial.map φ axioms[j.val]))
      (fun j => by dsimp only [ax', A']; simp [List.getElem_map])]
    exact Finset.sum_le_sum fun j _ =>
      Nat.mul_le_mul (polySize_map_le φ _) (polySize_map_le φ _)
  have h2 : (∑ i : Fin n, polySize (MvPolynomial.map φ (π.boolPolys i)) * 2) ≤
      ∑ i : Fin n, polySize (π.boolPolys i) * 2 :=
    Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right 2 (polySize_map_le φ _)
  change (∑ j : Fin A'.length,
      polySize (ax'[j.val]'(by rw [hlenAx]; exact j.isLt)) * polySize A'[j.val]) + _ + 1 ≤ _
  omega

private theorem cast_algNS_deg_size {n : Nat} {a₁ a₂ : List (MvPolynomial (Fin n) S)}
    (h : a₁ = a₂) (π : AlgNSRefutation S a₁) :
    (h ▸ π).deg = π.deg ∧ (h ▸ π).size = π.size := by
  subst h; exact ⟨rfl, rfl⟩

private theorem cast_pc_deg_size {n : Nat} {a₁ a₂ : List (MvPolynomial (Fin n) S)}
    (h : a₁ = a₂) (π : PCProof S a₁) :
    (h ▸ π).deg = π.deg ∧ (h ▸ π).size = π.size := by
  subst h; exact ⟨rfl, rfl⟩

/-- Pullback of `AlgNSRefutation` on a CNF along `φ : R →+* S` preserving `deg` and `size`. -/
theorem mapAlgNS_cnf (φ : R →+* S) {n : Nat} {cnf : CNF n}
    (π : AlgNSRefutation R (cnf.map (clausePoly R))) :
    ∃ π' : AlgNSRefutation S (cnf.map (clausePoly S)), π'.deg ≤ π.deg ∧ π'.size ≤ π.size := by
  have heq : (cnf.map (clausePoly R)).map (MvPolynomial.map φ) = cnf.map (clausePoly S) := by
    rw [List.map_map]; exact List.map_congr_left fun c _ => map_clausePoly φ c
  obtain ⟨hdeg, hsz⟩ := cast_algNS_deg_size heq (mapAlgNSRefutation φ π)
  exact ⟨heq ▸ mapAlgNSRefutation φ π,
    hdeg.symm ▸ mapAlgNSRefutation_deg_le φ π,
    hsz.symm ▸ mapAlgNSRefutation_size_le φ π⟩

/-- Pullback of `PCProof` on a CNF along `φ : R →+* S` preserving `deg` and `size`. -/
theorem mapPC_cnf (φ : R →+* S) {n : Nat} {cnf : CNF n}
    (π : PCProof R (cnf.map (clausePoly R))) :
    ∃ π' : PCProof S (cnf.map (clausePoly S)), π'.deg ≤ π.deg ∧ π'.size ≤ π.size := by
  have heq : (cnf.map (clausePoly R)).map (MvPolynomial.map φ) = cnf.map (clausePoly S) := by
    rw [List.map_map]; exact List.map_congr_left fun c _ => map_clausePoly φ c
  obtain ⟨hdeg, hsz⟩ := cast_pc_deg_size heq (mapPCProof φ π)
  exact ⟨heq ▸ mapPCProof φ π,
    hdeg.symm ▸ mapPCProof_deg_le φ π,
    hsz.symm ▸ mapPCProof_size_le φ π⟩

/-- Pullback of `PCRProof` on a CNF along `φ : R →+* S` preserving `deg` and `size`. -/
theorem mapPCR_cnf (φ : R →+* S) {n : Nat} {cnf : CNF n} (π : PCRProof R cnf) :
    ∃ π' : PCRProof S cnf, π'.deg ≤ π.deg ∧ π'.size ≤ π.size := by
  have heq : (pcrAxioms R cnf).map (MvPolynomial.map φ) = pcrAxioms S cnf := map_pcrAxioms φ cnf
  obtain ⟨hdeg, hsz⟩ := cast_pc_deg_size heq (mapPCProof φ π)
  exact ⟨(heq ▸ mapPCProof φ π : PCProof S (pcrAxioms S cnf)),
    hdeg.symm ▸ mapPCProof_deg_le φ π,
    hsz.symm ▸ mapPCProof_size_le φ π⟩

/-- **Ring-homomorphism `p`-simulation (`pSimulates_of_ringHom`):** any ring homomorphism
`φ : R →+* S` between nontrivial commutative rings induces linear-size `p`-simulations
`NS_S ≤_p NS_R`, `PC_S ≤_p PC_R`, and `PCR_S ≤_p PCR_R`. -/
theorem pSimulates_of_ringHom [Nontrivial R] [Nontrivial S] (φ : R →+* S) :
    PSimulates (algNSCNFSystem S) (algNSCNFSystem R) ∧
    PSimulates (pcCNFSystem S) (pcCNFSystem R) ∧
    PSimulates (pcrCNFSystem S) (pcrCNFSystem R) := by
  refine ⟨⟨1, 1, fun {n cnf} π => ?_⟩, ⟨1, 1, fun {n cnf} π => ?_⟩, ⟨1, 1, fun {n cnf} π => ?_⟩⟩
  · obtain ⟨π', _, hsz⟩ := mapAlgNS_cnf φ π
    exact ⟨π', by change π'.size ≤ 1 * (π.size + cnfSize cnf + n + 2) ^ 1; simp only [one_mul, pow_one]; omega⟩
  · obtain ⟨π', _, hsz⟩ := mapPC_cnf φ π
    exact ⟨π', by change π'.size ≤ 1 * (π.size + cnfSize cnf + n + 2) ^ 1; simp only [one_mul, pow_one]; omega⟩
  · obtain ⟨π', _, hsz⟩ := mapPCR_cnf φ π
    exact ⟨π', by change π'.size ≤ 1 * (π.size + cnfSize cnf + n + 2) ^ 1; simp only [one_mul, pow_one]; omega⟩

/-- **Ring-homomorphism degree lower bound transfer (`bgip_ring_hom_degree_lb`):**
if a commutative ring `R` admits a ring homomorphism `φ : R →+* F` into ANY field `F` with
`(m : F) ≠ 0`, then for `n ≥ 4200` every `AlgNS_R`, `PC_R`, and `PCR_R` refutation of
`modMTseitinCNF m (explicitTseitinGraph n) χ` has degree `> (n / 93 - 1) / 2`. -/
theorem bgip_ring_hom_degree_lb {F : Type} [Field F] (φ : R →+* F) {m : Nat} [NeZero m]
    (hm : 2 ≤ m) (hmF : (m : F) ≠ 0) (n : Nat) (hn : 4200 ≤ n)
    (χ : Fin (explicitTseitinGraph n).numV → ZMod m) :
    (∀ π : AlgNSRefutation R ((modMTseitinCNF m (explicitTseitinGraph n) χ).map (clausePoly R)),
      (n / 93 - 1) / 2 < π.deg) ∧
    (∀ π : PCProof R ((modMTseitinCNF m (explicitTseitinGraph n) χ).map (clausePoly R)),
      (n / 93 - 1) / 2 < π.deg) ∧
    (∀ π : PCRProof R (modMTseitinCNF m (explicitTseitinGraph n) χ),
      (n / 93 - 1) / 2 < π.deg) := by
  obtain ⟨h1, h2, h3⟩ := bgip_explicit_modMTseitin_degree_lb hm hmF n hn χ
  refine ⟨fun π => ?_, fun π => ?_, fun π => ?_⟩
  · obtain ⟨π', hdeg, _⟩ := mapAlgNS_cnf φ π; exact lt_of_lt_of_le (h1 π') hdeg
  · obtain ⟨π', hdeg, _⟩ := mapPC_cnf φ π; exact lt_of_lt_of_le (h2 π') hdeg
  · obtain ⟨π', hdeg, _⟩ := mapPCR_cnf φ π; exact lt_of_lt_of_le (h3 π') hdeg

end RingHomPullback

/-! ## Section 2: Canonical `MOD_m` Expander Tseitin Family & `2^{Ω_m(n)}` Size Lower Bounds -/

section ExplicitFamilyAndSizeLB

/-- Variable count of `explicitModMTseitinCNF m n`: `(m - 1) * (explicitTseitinGraph n).numE` for
`64 ≤ n`, and `0` for `n < 64`. -/
def explicitModMTseitinVars (m n : Nat) : Nat :=
  if 64 ≤ n then (m - 1) * (explicitTseitinGraph n).numE else 0

/-- Canonical explicit `MOD_m` Tseitin CNF family on `explicitTseitinGraph n` with unit defect
`χ(0) = 1` for `n ≥ 64` (and `[[]]` for `n < 64`). -/
def explicitModMTseitinCNF (m n : Nat) [NeZero m] : CNF (explicitModMTseitinVars m n) :=
  if hn : 64 ≤ n then
    (show (m - 1) * (explicitTseitinGraph n).numE = explicitModMTseitinVars m n by
      simp [explicitModMTseitinVars, hn]) ▸
      modMTseitinCNF m (explicitTseitinGraph n)
        (unitChargeModM m (explicitTseitinGraph n) (by change 0 < n; omega))
  else
    [[]]

/-- Helper: `explicitTseitinGraph n` has max vertex degree `≤ 22` and `numE ≤ 22 * n` for `64 ≤ n`. -/
theorem explicitTseitinGraph_deg_and_edges (n : Nat) (hn : 64 ≤ n) :
    (∀ v : Fin (explicitTseitinGraph n).numV, (incEdges (explicitTseitinGraph n) v).length ≤ 22) ∧
    (explicitTseitinGraph n).numE ≤ 22 * n := by
  let χ₂ : Fin (explicitTseitinGraph n).numV → Bool := fun v => decide (v.val = 0)
  have hodd : totalCharge (explicitTseitinGraph n) χ₂ = true := by
    have h1 : ∀ (L : List (Fin (explicitTseitinGraph n).numV))
        (f : Fin (explicitTseitinGraph n).numV → Bool),
        (∀ x ∈ L, x.val ≠ 0 → f x = false) → L.Nodup →
        xorList f L =
          if ⟨0, by change 0 < n; omega⟩ ∈ L then f ⟨0, by change 0 < n; omega⟩ else false := by
      intro L f hf hnd; induction L with
      | nil => rfl
      | cons a rest ih =>
          rw [List.nodup_cons] at hnd
          change xor (f a) (xorList f rest) = _
          rw [ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hnd.2]
          by_cases ha0 : a = ⟨0, by change 0 < n; omega⟩
          · subst ha0; simp [hnd.1]
          · have hfa : f a = false := hf a List.mem_cons_self (fun h => ha0 (Fin.ext h))
            simp [hfa, Ne.symm ha0]
    dsimp only [totalCharge]
    rw [h1 _ χ₂ (fun x _ hx => by simp [χ₂, hx]) (List.nodup_finRange _)]
    simp [χ₂, List.mem_finRange]
  have hexpl := explicit_mgt_tseitin_dagRes_exp_lb n hn χ₂ hodd
  exact ⟨hexpl.1, hexpl.2.1⟩

private theorem cast_cnf_prop {P : (k : Nat) → CNF k → Prop} {n₁ n₂ : Nat}
    (h : n₁ = n₂) (f : CNF n₁) (hf : P n₁ f) : P n₂ (h ▸ f) := by
  subst h; exact hf

/-- Unconditional unsatisfiability of `explicitModMTseitinCNF m n` for every `m ≥ 2` and `n`. -/
theorem explicitModMTseitinCNF_unsat {m : Nat} [NeZero m] (hm : 2 ≤ m) (n : Nat) :
    (explicitModMTseitinCNF m n).Unsatisfiable := by
  dsimp only [explicitModMTseitinCNF]
  split_ifs with hn
  · have hne : totalChargeModM (explicitTseitinGraph n)
        (unitChargeModM m (explicitTseitinGraph n) (by change 0 < n; omega)) ≠ 0 := by
      rw [totalChargeModM_unitCharge]
      have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
      exact one_ne_zero
    have hunsat := modMTseitinCNF_unsat_of_totalCharge_ne_zero (explicitTseitinGraph n)
      (unitChargeModM m (explicitTseitinGraph n) (by change 0 < n; omega)) hne
    have heq : (m - 1) * (explicitTseitinGraph n).numE = explicitModMTseitinVars m n := by
      simp [explicitModMTseitinVars, hn]
    exact cast_cnf_prop (P := fun _ f => f.Unsatisfiable) heq _ hunsat
  · intro a; simp [CNF.eval, Clause.eval]

/-- Structural width, variable count, and linear CNF size bounds for `explicitModMTseitinCNF m n`. -/
theorem explicitModMTseitinCNF_props {m : Nat} [NeZero m] (hm : 2 ≤ m) :
    ∃ C_v C_s : Nat,
      (∀ n, explicitModMTseitinVars m n ≤ C_v * (n + 2)) ∧
      (∀ n, ∀ c ∈ explicitModMTseitinCNF m n, c.length ≤ 22 * (m - 1)) ∧
      (∀ n, cnfSize (explicitModMTseitinCNF m n) ≤ C_s * (n + 2)) := by
  refine ⟨22 * m, (22 * m ^ 2 + m ^ 22) * (22 * m + 1) + 1, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · dsimp only [explicitModMTseitinVars]
    split_ifs with hn
    · have hE := (explicitTseitinGraph_deg_and_edges n hn).2
      have hm1 : m - 1 ≤ m := Nat.sub_le m 1
      calc (m - 1) * (explicitTseitinGraph n).numE
          ≤ m * (22 * n) := Nat.mul_le_mul hm1 hE
        _ = 22 * m * n := by ring
        _ ≤ 22 * m * (n + 2) := Nat.mul_le_mul_left _ (Nat.le_add_right n 2)
    · exact Nat.zero_le _
  · dsimp only [explicitModMTseitinCNF]
    split_ifs with hn
    · have heq : (m - 1) * (explicitTseitinGraph n).numE = explicitModMTseitinVars m n := by
        simp [explicitModMTseitinVars, hn]
      have hΔ := (explicitTseitinGraph_deg_and_edges n hn).1
      have hpr := (modMTseitinCNF_props hm (explicitTseitinGraph n)
        (unitChargeModM m (explicitTseitinGraph n) (by change 0 < n; omega)) 22 hΔ).1
      have hmax : max 2 (22 * (m - 1)) = 22 * (m - 1) := max_eq_right (by omega)
      rw [hmax] at hpr
      exact cast_cnf_prop (P := fun _ f => ∀ c ∈ f, c.length ≤ 22 * (m - 1)) heq _ hpr
    · intro c hc; rw [List.mem_singleton.mp hc]; exact Nat.zero_le _
  · dsimp only [explicitModMTseitinCNF]
    split_ifs with hn
    · have heq : (m - 1) * (explicitTseitinGraph n).numE = explicitModMTseitinVars m n := by
        simp [explicitModMTseitinVars, hn]
      have ⟨hΔ, hE⟩ := explicitTseitinGraph_deg_and_edges n hn
      have hsz := (modMTseitinCNF_props hm (explicitTseitinGraph n)
        (unitChargeModM m (explicitTseitinGraph n) (by change 0 < n; omega)) 22 hΔ).2
      have hmax : max 2 (22 * (m - 1)) = 22 * (m - 1) := max_eq_right (by omega)
      rw [hmax] at hsz
      have hsz_fin : cnfSize (modMTseitinCNF m (explicitTseitinGraph n)
          (unitChargeModM m (explicitTseitinGraph n) (by change 0 < n; omega))) ≤
          ((22 * m ^ 2 + m ^ 22) * (22 * m + 1) + 1) * (n + 2) := by
        refine le_trans hsz ?_
        have hV_le : (explicitTseitinGraph n).numV ≤ n := le_rfl
        have hm1 : m - 1 ≤ m := Nat.sub_le m 1
        have h1 : (explicitTseitinGraph n).numE * (m - 1) ^ 2 +
              (explicitTseitinGraph n).numV * m ^ 22 ≤
            (22 * m ^ 2 + m ^ 22) * n := by
          have hsq : (m - 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm1 2
          have hEm : (explicitTseitinGraph n).numE * (m - 1) ^ 2 ≤ (22 * n) * m ^ 2 :=
            Nat.mul_le_mul hE hsq
          have hVm : (explicitTseitinGraph n).numV * m ^ 22 ≤ n * m ^ 22 :=
            Nat.mul_le_mul_right _ hV_le
          calc (explicitTseitinGraph n).numE * (m - 1) ^ 2 +
                (explicitTseitinGraph n).numV * m ^ 22
              ≤ 22 * n * m ^ 2 + n * m ^ 22 := Nat.add_le_add hEm hVm
            _ = (22 * m ^ 2 + m ^ 22) * n := by ring
        have h2 : 22 * (m - 1) + 1 ≤ 22 * m + 1 := by omega
        calc ((explicitTseitinGraph n).numE * (m - 1) ^ 2 +
              (explicitTseitinGraph n).numV * m ^ 22) * (22 * (m - 1) + 1)
            ≤ ((22 * m ^ 2 + m ^ 22) * n) * (22 * m + 1) := Nat.mul_le_mul h1 h2
          _ = ((22 * m ^ 2 + m ^ 22) * (22 * m + 1)) * n := by ring
          _ ≤ ((22 * m ^ 2 + m ^ 22) * (22 * m + 1) + 1) * (n + 2) :=
              Nat.mul_le_mul (Nat.le_add_right _ 1) (Nat.le_add_right n 2)
      exact cast_cnf_prop (P := fun _ f => cnfSize f ≤ _) heq _ hsz_fin
    · have h1 : cnfSize ([[]] : CNF (explicitModMTseitinVars m n)) = 1 := by simp [cnfSize]
      rw [h1]
      exact le_trans (by decide : 1 ≤ 1 * 2)
        (Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 2 n))

/-- **Constant-degree and polynomial-size `ZMod m` refutation of `explicitModMTseitinCNF m n`
(`explicitModMTseitinCNF_zmodM_ub`):** for every `m ≥ 2`, there exists `C_ub` such that for every
`n`, `explicitModMTseitinCNF m n` admits:
1. a zero-Boolean-axiom `AlgNSRefutation (ZMod m)` of degree `≤ 22 * (m - 1)` and monomial size
   `≤ C_ub * (n + 2) ^ 2`;
2. a `PCProof (ZMod m)` of degree `≤ 22 * (m - 1)`. -/
theorem explicitModMTseitinCNF_zmodM_ub {m : Nat} [NeZero m] (hm : 2 ≤ m) :
    ∃ C_ub : Nat, ∀ n : Nat,
      (∃ π : AlgNSRefutation (ZMod m) ((explicitModMTseitinCNF m n).map (clausePoly (ZMod m))),
        π.deg ≤ 22 * (m - 1) ∧ π.size ≤ C_ub * (n + 2) ^ 2) ∧
      (∃ π : PCProof (ZMod m) ((explicitModMTseitinCNF m n).map (clausePoly (ZMod m))),
        π.deg ≤ 22 * (m - 1)) := by
  let C_ub := 22 * m ^ 2 * (m ^ 22 * (22 * (m * 2 ^ m) ^ 22) * 4) +
    m ^ 22 * 2 ^ (22 * m) + 4
  refine ⟨C_ub, fun n => ?_⟩
  by_cases hn : 64 ≤ n
  · have heq : (m - 1) * (explicitTseitinGraph n).numE = explicitModMTseitinVars m n := by
      simp [explicitModMTseitinVars, hn]
    have hcnf : explicitModMTseitinCNF m n =
        heq ▸ modMTseitinCNF m (explicitTseitinGraph n)
          (unitChargeModM m (explicitTseitinGraph n) (by change 0 < n; omega)) := by
      simp [explicitModMTseitinCNF, hn]
    rw [hcnf]
    have ⟨hΔ, hE⟩ := explicitTseitinGraph_deg_and_edges n hn
    have hunit : IsUnit (totalChargeModM (explicitTseitinGraph n)
        (unitChargeModM m (explicitTseitinGraph n) (by change 0 < n; omega))) := by
      rw [totalChargeModM_unitCharge]; exact isUnit_one
    obtain ⟨⟨π_ns, hdeg_ns, _, hsz_ns⟩, ⟨π_pc, hdeg_pc⟩⟩ :=
      modMTseitin_zmodM_algNS_deg_and_size_ub hm (explicitTseitinGraph n)
        (unitChargeModM m (explicitTseitinGraph n) (by change 0 < n; omega)) hunit 22 hΔ
    have hmax : max 2 (22 * (m - 1)) = 22 * (m - 1) := max_eq_right (by omega)
    rw [hmax] at hdeg_ns hdeg_pc
    have hsz_poly : π_ns.size ≤ C_ub * (n + 2) ^ 2 := by
      refine le_trans hsz_ns ?_
      have hV_le : (explicitTseitinGraph n).numV ≤ n := le_rfl
      have hm1 : m - 1 ≤ m := Nat.sub_le m 1
      have hsq : (m - 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm1 2
      have hpow2 : 2 ^ (22 * (m - 1)) ≤ 2 ^ (22 * m) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 22 hm1)
      have hn_le : n ≤ (n + 2) ^ 2 := by nlinarith
      have hnn_le : n * n ≤ (n + 2) ^ 2 := by nlinarith
      have hterm1 : (explicitTseitinGraph n).numE * (m - 1) ^ 2 *
            ((explicitTseitinGraph n).numV * m ^ 22 * (22 * (m * 2 ^ m) ^ 22) * 4) ≤
          22 * m ^ 2 * (m ^ 22 * (22 * (m * 2 ^ m) ^ 22) * 4) * (n + 2) ^ 2 := by
        have hV_f : (explicitTseitinGraph n).numV * m ^ 22 * (22 * (m * 2 ^ m) ^ 22) * 4 ≤
            n * m ^ 22 * (22 * (m * 2 ^ m) ^ 22) * 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hV_le))
        calc (explicitTseitinGraph n).numE * (m - 1) ^ 2 *
              ((explicitTseitinGraph n).numV * m ^ 22 * (22 * (m * 2 ^ m) ^ 22) * 4)
            ≤ (22 * n) * m ^ 2 * (n * m ^ 22 * (22 * (m * 2 ^ m) ^ 22) * 4) :=
              Nat.mul_le_mul (Nat.mul_le_mul hE hsq) hV_f
          _ = 22 * m ^ 2 * (m ^ 22 * (22 * (m * 2 ^ m) ^ 22) * 4) * (n * n) := by ring
          _ ≤ 22 * m ^ 2 * (m ^ 22 * (22 * (m * 2 ^ m) ^ 22) * 4) * (n + 2) ^ 2 :=
              Nat.mul_le_mul_left _ hnn_le
      have hterm2 : (explicitTseitinGraph n).numV * m ^ 22 * 2 ^ (22 * (m - 1)) ≤
          m ^ 22 * 2 ^ (22 * m) * (n + 2) ^ 2 := by
        calc (explicitTseitinGraph n).numV * m ^ 22 * 2 ^ (22 * (m - 1))
            ≤ n * m ^ 22 * 2 ^ (22 * m) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ hV_le) hpow2
          _ = m ^ 22 * 2 ^ (22 * m) * n := by ring
          _ ≤ m ^ 22 * 2 ^ (22 * m) * (n + 2) ^ 2 := Nat.mul_le_mul_left _ hn_le
      have hterm3 : 1 ≤ 4 * (n + 2) ^ 2 := by nlinarith
      dsimp only [C_ub]
      calc _ ≤ 22 * m ^ 2 * (m ^ 22 * (22 * (m * 2 ^ m) ^ 22) * 4) * (n + 2) ^ 2 +
              m ^ 22 * 2 ^ (22 * m) * (n + 2) ^ 2 + 4 * (n + 2) ^ 2 :=
            Nat.add_le_add (Nat.add_le_add hterm1 hterm2) hterm3
        _ = (22 * m ^ 2 * (m ^ 22 * (22 * (m * 2 ^ m) ^ 22) * 4) +
              m ^ 22 * 2 ^ (22 * m) + 4) * (n + 2) ^ 2 := by ring
    exact cast_cnf_prop (P := fun _ f =>
      (∃ π : AlgNSRefutation (ZMod m) (f.map (clausePoly (ZMod m))),
        π.deg ≤ 22 * (m - 1) ∧ π.size ≤ C_ub * (n + 2) ^ 2) ∧
      (∃ π : PCProof (ZMod m) (f.map (clausePoly (ZMod m))),
        π.deg ≤ 22 * (m - 1))) heq _ ⟨⟨π_ns, hdeg_ns, hsz_poly⟩, ⟨π_pc, hdeg_pc⟩⟩
  · -- Base case `n < 64`: `[[]]` has a 1-step degree-0 refutation of size ≤ 2:
    have hcnf : explicitModMTseitinCNF m n = [[]] := by simp [explicitModMTseitinCNF, hn]
    rw [hcnf]
    let π₀ : AlgNSRefutation (ZMod m) (([[]] : CNF (explicitModMTseitinVars m n)).map
        (clausePoly (ZMod m))) :=
      { axPolys := [1]
        axLen := rfl
        boolPolys := fun _ => 0
        sum_eq_one := by simp [clausePoly] }
    have hdeg₀ : π₀.deg ≤ 22 * (m - 1) := by
      unfold AlgNSRefutation.deg
      refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun _ _ => by simp [π₀])
      have hj0 : j.val = 0 := by
        have hlt := j.isLt
        simp only [List.length_map, List.length_cons, List.length_nil] at hlt
        omega
      simp [π₀, hj0, clausePoly, polyDeg]
    have hsz₀ : π₀.size ≤ C_ub * (n + 2) ^ 2 := by
      dsimp only [AlgNSRefutation.size, π₀]
      have h1 : polySize (1 : MvPolynomial (Fin (explicitModMTseitinVars m n)) (ZMod m)) ≤ 1 := by
        simpa only [map_one] using
          polySize_C_le (R := ZMod m) (n := explicitModMTseitinVars m n) (1 : ZMod m)
      let ax0 : List (MvPolynomial (Fin (explicitModMTseitinVars m n)) (ZMod m)) := [1]
      let cnf0 : List (MvPolynomial (Fin (explicitModMTseitinVars m n)) (ZMod m)) :=
        ([[]] : CNF (explicitModMTseitinVars m n)).map (clausePoly (ZMod m))
      have hsum : (∑ j : Fin 1,
          polySize (ax0[j.val]'(by exact j.isLt)) * polySize (cnf0[j.val]'(by exact j.isLt))) ≤ 1 := by
        rw [Fin.sum_univ_one]
        simp only [ax0, cnf0, List.map_cons, List.map_nil, List.getElem_cons_zero, clausePoly,
          List.prod_nil]
        exact Nat.mul_le_mul h1 h1
      have hbool : (∑ _ : Fin (explicitModMTseitinVars m n),
          polySize (0 : MvPolynomial (Fin (explicitModMTseitinVars m n)) (ZMod m)) * 2) = 0 := by
        simp [polySize]
      change (∑ j : Fin 1,
          polySize (ax0[j.val]'(by exact j.isLt)) * polySize (cnf0[j.val]'(by exact j.isLt))) +
        _ + 1 ≤ _
      rw [hbool, add_zero]
      have hC4 : 4 ≤ C_ub := by dsimp only [C_ub]; omega
      have h4n : 2 ≤ C_ub * (n + 2) ^ 2 := by nlinarith
      omega
    obtain ⟨π_pc₀, hpc₀⟩ := algNS_to_pc_deg_le π₀
    exact ⟨⟨π₀, hdeg₀, hsz₀⟩, ⟨π_pc₀, le_trans hpc₀ hdeg₀⟩⟩

/-- **Unconditional `Ω(n)` degree and `2^{Ω_m(n)}` monomial-size lower bounds for `PCR_R` and
`PC_R` (`explicitModMTseitinCNF_exp_size_lb`):** for EVERY modulus `m ≥ 2` and EVERY nontrivial
commutative ring `R` admitting a ring homomorphism `φ : R →+* F` to a field `F` with `(m : F) ≠ 0`,
for `C_lb = 200000000 * m ^ 2` and all `n ≥ C_lb`:
1. Every `π : PCRProof R (explicitModMTseitinCNF m n)` satisfies `n / 200 < π.deg` and
   `2 ^ (n / C_lb) ≤ π.size`;
2. Every `π : PCProof R ((explicitModMTseitinCNF m n).map (clausePoly R))` satisfies
   `n / 200 < π.deg` and `2 ^ (n / C_lb) ≤ π.size`;
3. Every `π : AlgNSRefutation R ((explicitModMTseitinCNF m n).map (clausePoly R))` satisfies
   `n / 200 < π.deg`. -/
theorem explicitModMTseitinCNF_exp_size_lb {R F : Type} [CommRing R] [Nontrivial R] [Field F]
    (φ : R →+* F) {m : Nat} [NeZero m] (hm : 2 ≤ m) (hmF : (m : F) ≠ 0) :
    let C_lb := 200000000 * m ^ 2
    1 ≤ C_lb ∧ ∀ n : Nat, C_lb ≤ n →
      (∀ π : PCRProof R (explicitModMTseitinCNF m n), n / 200 < π.deg ∧ 2 ^ (n / C_lb) ≤ π.size) ∧
      (∀ π : PCProof R ((explicitModMTseitinCNF m n).map (clausePoly R)),
        n / 200 < π.deg ∧ 2 ^ (n / C_lb) ≤ π.size) ∧
      (∀ π : AlgNSRefutation R ((explicitModMTseitinCNF m n).map (clausePoly R)),
        n / 200 < π.deg) := by
  let C_lb := 200000000 * m ^ 2
  have hClb_ge : 800000000 ≤ C_lb := by dsimp only [C_lb]; nlinarith
  refine ⟨by omega, fun n hn => ?_⟩
  have hn64 : 64 ≤ n := by omega
  have hn4200 : 4200 ≤ n := by omega
  have heq_v : (m - 1) * (explicitTseitinGraph n).numE = explicitModMTseitinVars m n := by
    simp [explicitModMTseitinVars, hn64]
  let χ := unitChargeModM m (explicitTseitinGraph n) (by change 0 < n; omega)
  have hcnf_eq : explicitModMTseitinCNF m n =
      heq_v ▸ modMTseitinCNF m (explicitTseitinGraph n) χ := by
    simp [explicitModMTseitinCNF, hn64, χ]
  obtain ⟨hns_raw, hpc_raw, hpcr_raw⟩ := bgip_ring_hom_degree_lb φ hm hmF n hn4200 χ
  have hdiv200 : n / 200 ≤ (n / 93 - 1) / 2 := by omega
  -- Transfer degree bounds across `heq_v` and `hcnf_eq`:
  rw [hcnf_eq]
  refine cast_cnf_prop (P := fun _ f =>
      (∀ π : PCRProof R f, n / 200 < π.deg ∧ 2 ^ (n / C_lb) ≤ π.size) ∧
      (∀ π : PCProof R (f.map (clausePoly R)), n / 200 < π.deg ∧ 2 ^ (n / C_lb) ≤ π.size) ∧
      (∀ π : AlgNSRefutation R (f.map (clausePoly R)), n / 200 < π.deg))
    heq_v (modMTseitinCNF m (explicitTseitinGraph n) χ) ?_
  have hns : ∀ π : AlgNSRefutation R ((modMTseitinCNF m (explicitTseitinGraph n) χ).map
      (clausePoly R)), n / 200 < π.deg := fun π => lt_of_le_of_lt hdiv200 (hns_raw π)
  have hpc_d : ∀ π : PCProof R ((modMTseitinCNF m (explicitTseitinGraph n) χ).map
      (clausePoly R)), (n / 93 - 1) / 2 + 1 ≤ π.deg := fun π => hpc_raw π
  have hpcr_d : ∀ π : PCRProof R (modMTseitinCNF m (explicitTseitinGraph n) χ),
      (n / 93 - 1) / 2 + 1 ≤ π.deg := fun π => hpcr_raw π
  -- Common exponent lower bound `n / C_lb ≤ (n / 400) ^ 2 / (176 * m * n)`:
  have ⟨hΔ, hE⟩ := explicitTseitinGraph_deg_and_edges n hn64
  have hEpos : 0 < (explicitTseitinGraph n).numE :=
    numE_pos_of_connected (explicit_grigorievHyp n hn64 0 (by omega)).conn
      (by change 2 ≤ n; omega)
  have hN_pos : 0 < (m - 1) * (explicitTseitinGraph n).numE :=
    Nat.mul_pos (by omega) hEpos
  have hN_le : (m - 1) * (explicitTseitinGraph n).numE ≤ 22 * m * n := by
    have hm1 : m - 1 ≤ m := Nat.sub_le m 1
    calc (m - 1) * (explicitTseitinGraph n).numE
        ≤ m * (22 * n) := Nat.mul_le_mul hm1 hE
      _ = 22 * m * n := by ring
  have hmaxLen : cnfMaxLen (modMTseitinCNF m (explicitTseitinGraph n) χ) ≤ 22 * (m - 1) := by
    refine cnfMaxLen_le_of_all fun c hc => ?_
    have h1 := (modMTseitinCNF_props hm (explicitTseitinGraph n) χ 22 hΔ).1 c hc
    have hmax : max 2 (22 * (m - 1)) = 22 * (m - 1) := max_eq_right (by omega)
    rwa [hmax] at h1
  have hmaxAx : axiomsMaxDeg ((modMTseitinCNF m (explicitTseitinGraph n) χ).map (clausePoly R)) ≤
      22 * (m - 1) := by
    refine axiomsMaxDeg_le_of_all fun f hf => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
    have h1 := (modMTseitinCNF_props hm (explicitTseitinGraph n) χ 22 hΔ).1 c hc
    have hmax : max 2 (22 * (m - 1)) = 22 * (m - 1) := max_eq_right (by omega)
    rw [hmax] at h1
    exact le_trans (polyDeg_clausePoly_le R c) h1
  have h22m_le : 22 * (m - 1) + 1 ≤ n / 400 := by
    have h1 : 22 * m + 1 ≤ 500000 * m ^ 2 := by nlinarith
    have h2 : 500000 * m ^ 2 ≤ C_lb / 400 := by
      dsimp only [C_lb]
      exact (Nat.le_div_iff_mul_le (by decide)).mpr (by ring_nf; exact le_rfl)
    have h3 : C_lb / 400 ≤ n / 400 := Nat.div_le_div_right hn
    omega
  have hnum_ge : n / 400 ≤ (n / 93 - 1) / 2 + 1 - (22 * (m - 1) + 1) := by omega
  have hexp_core : n / C_lb ≤ (n / 400) ^ 2 / (176 * m * n) := by
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    have hdiv_le : n / C_lb * C_lb ≤ n := Nat.div_mul_le_self n C_lb
    have hC_ge : 176 * m * (4 * 400 * 400) ≤ C_lb := by
      dsimp only [C_lb]
      have hm_sq : m ≤ m ^ 2 := by nlinarith
      have hmul : 176 * m * (4 * 400 * 400) = 112640000 * m := by ring
      rw [hmul]; nlinarith
    have hmul_le : (n / C_lb) * (176 * m * (4 * 400 * 400)) ≤ n :=
      le_trans (Nat.mul_le_mul_left _ hC_ge) hdiv_le
    have hsq : (n / C_lb) * (176 * m * n) * (4 * 400 * 400) ≤ n * n := by
      calc (n / C_lb) * (176 * m * n) * (4 * 400 * 400)
          = ((n / C_lb) * (176 * m * (4 * 400 * 400))) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hmul_le
    have h4sq : n * n ≤ (4 * 400 * 400) * ((n / 400) * (n / 400)) := by
      have h2n : n ≤ 2 * (400 * (n / 400)) := by omega
      calc n * n ≤ (2 * (400 * (n / 400))) * (2 * (400 * (n / 400))) :=
            Nat.mul_le_mul h2n h2n
        _ = (4 * 400 * 400) * ((n / 400) * (n / 400)) := by ring
    have hfin := Nat.le_of_mul_le_mul_right
      (le_trans hsq (by rw [Nat.mul_comm (4 * 400 * 400)] at h4sq; exact h4sq)) (by decide)
    simpa only [Nat.pow_two] using hfin
  refine ⟨fun π => ⟨lt_of_le_of_lt hdiv200 (hpcr_raw π), ?_⟩,
    fun π => ⟨lt_of_le_of_lt hdiv200 (hpc_raw π), ?_⟩, hns⟩
  · have hips := pcr_degree_to_monomial_size_lb hpcr_d π
    refine le_trans (Nat.pow_le_pow_right (by decide) ?_) hips
    calc n / C_lb ≤ (n / 400) ^ 2 / (176 * m * n) := hexp_core
      _ ≤ ((n / 93 - 1) / 2 + 1 -
            (cnfMaxLen (modMTseitinCNF m (explicitTseitinGraph n) χ) + 1)) ^ 2 / (176 * m * n) :=
          Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 2)
      _ ≤ ((n / 93 - 1) / 2 + 1 -
            (cnfMaxLen (modMTseitinCNF m (explicitTseitinGraph n) χ) + 1)) ^ 2 /
            (8 * ((m - 1) * (explicitTseitinGraph n).numE)) :=
          Nat.div_le_div_left
            (le_trans (Nat.mul_le_mul_left 8 hN_le) (by rw [show 8 * (22 * m * n) = 176 * m * n by ring]))
            (by omega)
  · have hips := ips_pc_size_degree_tradeoff hpc_d π
    refine le_trans (Nat.pow_le_pow_right (by decide) ?_) hips
    calc n / C_lb ≤ (n / 400) ^ 2 / (176 * m * n) := hexp_core
      _ ≤ ((n / 93 - 1) / 2 + 1 -
            (axiomsMaxDeg ((modMTseitinCNF m (explicitTseitinGraph n) χ).map (clausePoly R)) + 1)) ^ 2 /
            (176 * m * n) :=
          Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 2)
      _ ≤ ((n / 93 - 1) / 2 + 1 -
            (axiomsMaxDeg ((modMTseitinCNF m (explicitTseitinGraph n) χ).map (clausePoly R)) + 1)) ^ 2 /
            (4 * ((m - 1) * (explicitTseitinGraph n).numE)) :=
          Nat.div_le_div_left
            (le_trans (Nat.mul_le_mul_left 4 hN_le)
              (by have : 4 * (22 * m * n) ≤ 176 * m * n := by nlinarith
                  exact this))
            (by omega)

/-- Helper: if `R` admits a ring homomorphism `φ : R →+* F` to a field `F` with `(m : F) ≠ 0`,
then `NS_R`, `PC_R`, and `PCR_R` cannot `p`-simulate `NS_{ℤ_m}`, `PC_{ℤ_m}`, or `PCR_{ℤ_m}`. -/
theorem not_pSimulates_zmodM_of_ringHom {R F : Type} [CommRing R] [Nontrivial R] [Field F]
    (φ : R →+* F) {m : Nat} [NeZero m] (hm : 2 ≤ m) (hmF : (m : F) ≠ 0) :
    haveI : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
    ¬ PSimulates (algNSCNFSystem R) (algNSCNFSystem (ZMod m)) ∧
    ¬ PSimulates (pcCNFSystem R) (pcCNFSystem (ZMod m)) ∧
    ¬ PSimulates (pcrCNFSystem R) (pcrCNFSystem (ZMod m)) ∧
    ¬ PSimulates (pcrCNFSystem R) (algNSCNFSystem (ZMod m)) := by
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  obtain ⟨C_v, C_s, hV, _, hcs⟩ := explicitModMTseitinCNF_props (m := m) hm
  obtain ⟨C_ub, hub⟩ := explicitModMTseitinCNF_zmodM_ub (m := m) hm
  have hns_ub : ∀ n, ∃ π : (algNSCNFSystem (ZMod m)).Proof (explicitModMTseitinCNF m n),
      (algNSCNFSystem (ZMod m)).size π ≤ C_ub * (n + 2) ^ 2 := fun n => by
    obtain ⟨π, _, hsz⟩ := (hub n).1; exact ⟨π, hsz⟩
  have hpc_ub : ∃ C d : Nat, 1 ≤ d ∧ ∀ n,
      ∃ π : (pcCNFSystem (ZMod m)).Proof (explicitModMTseitinCNF m n),
        (pcCNFSystem (ZMod m)).size π ≤ C * (n + 2) ^ d := by
    obtain ⟨c, k, hsim⟩ := pc_p_simulates_algNS (ZMod m)
    let A := C_ub + C_s + C_v + 1
    refine ⟨c * A ^ k, max 1 (2 * k), le_max_left _ _, fun n => ?_⟩
    obtain ⟨p0, hp0⟩ := hns_ub n
    obtain ⟨p1, hp1⟩ := hsim p0
    refine ⟨p1, le_trans hp1 ?_⟩
    have h1 : n + 2 ≤ (n + 2) ^ 2 := by nlinarith
    have hZ : (algNSCNFSystem (ZMod m)).size p0 + cnfSize (explicitModMTseitinCNF m n) +
        explicitModMTseitinVars m n + 2 ≤ A * (n + 2) ^ 2 := by
      have h1' := hcs n; have h2' := hV n
      have h1s : C_s * (n + 2) ≤ C_s * (n + 2) ^ 2 := Nat.mul_le_mul_left _ h1
      have h2s : C_v * (n + 2) ≤ C_v * (n + 2) ^ 2 := Nat.mul_le_mul_left _ h1
      have h3s : 2 ≤ 1 * (n + 2) ^ 2 := by nlinarith
      dsimp only [A]; nlinarith
    calc c * ((algNSCNFSystem (ZMod m)).size p0 + cnfSize (explicitModMTseitinCNF m n) +
            explicitModMTseitinVars m n + 2) ^ k
        ≤ c * (A * (n + 2) ^ 2) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hZ k)
      _ = (c * A ^ k) * (n + 2) ^ (2 * k) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
      _ ≤ (c * A ^ k) * (n + 2) ^ max 1 (2 * k) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hpcr_ub : ∃ C d : Nat, 1 ≤ d ∧ ∀ n,
      ∃ π : (pcrCNFSystem (ZMod m)).Proof (explicitModMTseitinCNF m n),
        (pcrCNFSystem (ZMod m)).size π ≤ C * (n + 2) ^ d := by
    obtain ⟨c, k, hsim⟩ := pcr_p_simulates_algNS (ZMod m)
    let A := C_ub + C_s + C_v + 1
    refine ⟨c * A ^ k, max 1 (2 * k), le_max_left _ _, fun n => ?_⟩
    obtain ⟨p0, hp0⟩ := hns_ub n
    obtain ⟨p1, hp1⟩ := hsim p0
    refine ⟨p1, le_trans hp1 ?_⟩
    have h1 : n + 2 ≤ (n + 2) ^ 2 := by nlinarith
    have hZ : (algNSCNFSystem (ZMod m)).size p0 + cnfSize (explicitModMTseitinCNF m n) +
        explicitModMTseitinVars m n + 2 ≤ A * (n + 2) ^ 2 := by
      have h1' := hcs n; have h2' := hV n
      have h1s : C_s * (n + 2) ≤ C_s * (n + 2) ^ 2 := Nat.mul_le_mul_left _ h1
      have h2s : C_v * (n + 2) ≤ C_v * (n + 2) ^ 2 := Nat.mul_le_mul_left _ h1
      have h3s : 2 ≤ 1 * (n + 2) ^ 2 := by nlinarith
      dsimp only [A]; nlinarith
    calc c * ((algNSCNFSystem (ZMod m)).size p0 + cnfSize (explicitModMTseitinCNF m n) +
            explicitModMTseitinVars m n + 2) ^ k
        ≤ c * (A * (n + 2) ^ 2) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hZ k)
      _ = (c * A ^ k) * (n + 2) ^ (2 * k) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
      _ ≤ (c * A ^ k) * (n + 2) ^ max 1 (2 * k) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  obtain ⟨hC_lb, hexp⟩ := explicitModMTseitinCNF_exp_size_lb φ hm hmF
  let C_lb := 200000000 * m ^ 2
  have hexp_pcr : ∀ n, C_lb ≤ n →
      ∀ π : (pcrCNFSystem R).Proof (explicitModMTseitinCNF m n),
        2 ^ (n / C_lb) ≤ (pcrCNFSystem R).size π := fun n hn π => ((hexp n hn).1 π).2
  have hexp_pc : ∀ n, C_lb ≤ n →
      ∀ π : (pcCNFSystem R).Proof (explicitModMTseitinCNF m n),
        2 ^ (n / C_lb) ≤ (pcCNFSystem R).size π := fun n hn π => ((hexp n hn).2.1 π).2
  obtain ⟨C_ns_lb, hC_ns_lb, hexp_ns⟩ := exp_lb_of_pSimulates (pcr_p_simulates_algNS R)
    (explicitModMTseitinVars m) (fun n => explicitModMTseitinCNF m n) hC_lb hV hcs hexp_pcr
  obtain ⟨Cpc, dpc, hdpc, hpc_poly⟩ := hpc_ub
  obtain ⟨Cpcr, dpcr, hdpcr, hpcr_poly⟩ := hpcr_ub
  exact ⟨not_pSimulates_of_poly_and_exp (explicitModMTseitinVars m)
      (fun n => explicitModMTseitinCNF m n) (by decide : 1 ≤ 2) hC_ns_lb hV hcs hns_ub hexp_ns,
    not_pSimulates_of_poly_and_exp (explicitModMTseitinVars m)
      (fun n => explicitModMTseitinCNF m n) hdpc hC_lb hV hcs hpc_poly hexp_pc,
    not_pSimulates_of_poly_and_exp (explicitModMTseitinVars m)
      (fun n => explicitModMTseitinCNF m n) hdpcr hC_lb hV hcs hpcr_poly hexp_pcr,
    not_pSimulates_of_poly_and_exp (explicitModMTseitinVars m)
      (fun n => explicitModMTseitinCNF m n) (by decide : 1 ≤ 2) hC_lb hV hcs hns_ub hexp_pcr⟩

end ExplicitFamilyAndSizeLB

/-! ## Section 3: Distinct-Prime Linear Gaps, `PC_ℚ` / `PC_ℤ` Domination, & Ring `ℤ_m` vs. `ℤ_r` -/

section MainSeparations

/-- Helper: `(p : ZMod q) ≠ 0` for any distinct primes `p ≠ q`. -/
theorem prime_cast_ne_zero_zmod {p q : Nat} [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q) :
    (p : ZMod q) ≠ 0 := by
  intro h0
  have hdvd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h0
  exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp hdvd).symm

/-- **BGIP Sharp `O(1)` vs. `Ω(n)` Linear Degree Gap for Every Pair of Distinct Primes
(`bgip_distinct_primes_linear_degree_gap`):**
for EVERY pair of distinct primes `p ≠ q` and EVERY `n ≥ 4200`:
1. On `explicitModMTseitinCNF p n`, `AlgNS_{𝔽_p}` and `PC_{𝔽_p}` refute in constant degree
   `≤ 22 * (p - 1)`, while every `AlgNS_{𝔽_q}`, `PC_{𝔽_q}`, and `PCR_{𝔽_q}` refutation has
   linear degree `> n / 200`;
2. Symmetrically, on `explicitModMTseitinCNF q n`, `AlgNS_{𝔽_q}` and `PC_{𝔽_q}` refute in constant
   degree `≤ 22 * (q - 1)`, while every `AlgNS_{𝔽_p}`, `PC_{𝔽_p}`, and `PCR_{𝔽_p}` refutation has
   linear degree `> n / 200`. -/
theorem bgip_distinct_primes_linear_degree_gap (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) (n : Nat) (hn : 4200 ≤ n) :
    ((∃ π : AlgNSRefutation (ZMod p) ((explicitModMTseitinCNF p n).map (clausePoly (ZMod p))),
        π.deg ≤ 22 * (p - 1)) ∧
     (∃ π : PCProof (ZMod p) ((explicitModMTseitinCNF p n).map (clausePoly (ZMod p))),
        π.deg ≤ 22 * (p - 1)) ∧
     (∀ π : AlgNSRefutation (ZMod q) ((explicitModMTseitinCNF p n).map (clausePoly (ZMod q))),
        n / 200 < π.deg) ∧
     (∀ π : PCProof (ZMod q) ((explicitModMTseitinCNF p n).map (clausePoly (ZMod q))),
        n / 200 < π.deg) ∧
     (∀ π : PCRProof (ZMod q) (explicitModMTseitinCNF p n), n / 200 < π.deg)) ∧
    ((∃ π : AlgNSRefutation (ZMod q) ((explicitModMTseitinCNF q n).map (clausePoly (ZMod q))),
        π.deg ≤ 22 * (q - 1)) ∧
     (∃ π : PCProof (ZMod q) ((explicitModMTseitinCNF q n).map (clausePoly (ZMod q))),
        π.deg ≤ 22 * (q - 1)) ∧
     (∀ π : AlgNSRefutation (ZMod p) ((explicitModMTseitinCNF q n).map (clausePoly (ZMod p))),
        n / 200 < π.deg) ∧
     (∀ π : PCProof (ZMod p) ((explicitModMTseitinCNF q n).map (clausePoly (ZMod p))),
        n / 200 < π.deg) ∧
     (∀ π : PCRProof (ZMod p) (explicitModMTseitinCNF q n), n / 200 < π.deg)) := by
  have hdir : ∀ (r s : Nat) [Fact r.Prime] [Fact s.Prime], r ≠ s →
      (∃ π : AlgNSRefutation (ZMod r) ((explicitModMTseitinCNF r n).map (clausePoly (ZMod r))),
        π.deg ≤ 22 * (r - 1)) ∧
      (∃ π : PCProof (ZMod r) ((explicitModMTseitinCNF r n).map (clausePoly (ZMod r))),
        π.deg ≤ 22 * (r - 1)) ∧
      (∀ π : AlgNSRefutation (ZMod s) ((explicitModMTseitinCNF r n).map (clausePoly (ZMod s))),
        n / 200 < π.deg) ∧
      (∀ π : PCProof (ZMod s) ((explicitModMTseitinCNF r n).map (clausePoly (ZMod s))),
        n / 200 < π.deg) ∧
      (∀ π : PCRProof (ZMod s) (explicitModMTseitinCNF r n), n / 200 < π.deg) := by
    intro r s _ _ hrs
    have hr2 : 2 ≤ r := (Fact.out : r.Prime).two_le
    obtain ⟨_, hub⟩ := explicitModMTseitinCNF_zmodM_ub (m := r) hr2
    obtain ⟨⟨πns, hns, _⟩, ⟨πpc, hpc⟩⟩ := hub n
    have hn64 : 64 ≤ n := by omega
    have heq_v : (r - 1) * (explicitTseitinGraph n).numE = explicitModMTseitinVars r n := by
      simp [explicitModMTseitinVars, hn64]
    let χ := unitChargeModM r (explicitTseitinGraph n) (by change 0 < n; omega)
    have hcnf : explicitModMTseitinCNF r n = heq_v ▸ modMTseitinCNF r (explicitTseitinGraph n) χ := by
      simp [explicitModMTseitinCNF, hn64, χ]
    obtain ⟨h1, h2, h3, _⟩ := bgip_explicit_modMTseitin_degree_lb_linear (F := ZMod s) hr2
      (prime_cast_ne_zero_zmod hrs) n hn χ
    refine ⟨⟨πns, hns⟩, ⟨πpc, hpc⟩, ?_, ?_, ?_⟩
    · rw [hcnf]
      exact cast_cnf_prop
        (P := fun _ f => ∀ π : AlgNSRefutation (ZMod s) (f.map (clausePoly (ZMod s))), n / 200 < π.deg)
        heq_v _ h1
    · rw [hcnf]
      exact cast_cnf_prop
        (P := fun _ f => ∀ π : PCProof (ZMod s) (f.map (clausePoly (ZMod s))), n / 200 < π.deg)
        heq_v _ h2
    · rw [hcnf]
      exact cast_cnf_prop
        (P := fun _ f => ∀ π : PCRProof (ZMod s) f, n / 200 < π.deg)
        heq_v _ h3
  exact ⟨hdir p q hne, hdir q p hne.symm⟩

/-- **Distinct-prime `2^{Ω(n)}` `PCR` size separation and pairwise incomparability
(`bgip_distinct_primes_incomparability`):** for EVERY pair of distinct primes `p ≠ q`,
1. `NS_{𝔽_p} ⋈_p NS_{𝔽_q}`, `PC_{𝔽_p} ⋈_p PC_{𝔽_q}`, `PCR_{𝔽_p} ⋈_p PCR_{𝔽_q}`;
2. `explicitModMTseitinCNF p n` has quadratic-size, constant-degree `≤ 22 * (p - 1)` `AlgNS_{𝔽_p}`
   refutations and requires `2 ^ (n / (200000000 * p ^ 2))` monomials in both `PC_{𝔽_q}` and
   `PCR_{𝔽_q}` (and symmetrically with `p` and `q` swapped). -/
theorem bgip_distinct_primes_incomparability (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) :
    PIncomparable (algNSCNFSystem (ZMod p)) (algNSCNFSystem (ZMod q)) ∧
    PIncomparable (pcCNFSystem (ZMod p)) (pcCNFSystem (ZMod q)) ∧
    PIncomparable (pcrCNFSystem (ZMod p)) (pcrCNFSystem (ZMod q)) ∧
    (∀ n, 200000000 * p ^ 2 ≤ n →
      (∀ π : PCRProof (ZMod q) (explicitModMTseitinCNF p n),
        n / 200 < π.deg ∧ 2 ^ (n / (200000000 * p ^ 2)) ≤ π.size) ∧
      (∀ π : PCProof (ZMod q) ((explicitModMTseitinCNF p n).map (clausePoly (ZMod q))),
        n / 200 < π.deg ∧ 2 ^ (n / (200000000 * p ^ 2)) ≤ π.size)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have h1 := not_pSimulates_zmodM_of_ringHom (RingHom.id (ZMod q)) hp2
    (prime_cast_ne_zero_zmod hne)
  have h2 := not_pSimulates_zmodM_of_ringHom (RingHom.id (ZMod p)) hq2
    (prime_cast_ne_zero_zmod hne.symm)
  have hexp := (explicitModMTseitinCNF_exp_size_lb (RingHom.id (ZMod q)) hp2
    (prime_cast_ne_zero_zmod hne)).2
  exact ⟨⟨h2.1, h1.1⟩, ⟨h2.2.1, h1.2.1⟩, ⟨h2.2.2.1, h1.2.2.1⟩,
    fun n hn => ⟨(hexp n hn).1, (hexp n hn).2.1⟩⟩

/-- **Characteristic-`0` (`ℚ`) and integer (`ℤ`) linear degree gap & exponential size separation
against every `PC_{𝔽_p}` (`bgip_charZero_and_int_linear_gap`):** for EVERY prime `p ≥ 2` and EVERY
characteristic-`0` field `F` (in particular `F = ℚ`):
1. On `explicitModMTseitinCNF p n` (`n ≥ 4200`), `AlgNS_{𝔽_p}` and `PC_{𝔽_p}` refute in constant
   degree `≤ 22 * (p - 1)`, while `AlgNS_F`, `PC_F`, `PCR_F` and `AlgNS_ℤ`, `PC_ℤ`, `PCR_ℤ` require
   linear degree `> n / 200`;
2. For `n ≥ 200000000 * p ^ 2`, `PC_F`, `PCR_F`, `PC_ℤ`, `PCR_ℤ` all require
   `≥ 2 ^ (n / (200000000 * p ^ 2))` monomials;
3. None of `NS_F`, `PC_F`, `PCR_F`, `NS_ℤ`, `PC_ℤ`, `PCR_ℤ` `p`-simulates `NS_{𝔽_p}`, `PC_{𝔽_p}`,
   or `PCR_{𝔽_p}`. -/
theorem bgip_charZero_and_int_linear_gap (p : Nat) [Fact p.Prime] (F : Type) [Field F]
    [CharZero F] :
    (∀ n, 4200 ≤ n →
      (∃ π : AlgNSRefutation (ZMod p) ((explicitModMTseitinCNF p n).map (clausePoly (ZMod p))),
        π.deg ≤ 22 * (p - 1)) ∧
      (∃ π : PCProof (ZMod p) ((explicitModMTseitinCNF p n).map (clausePoly (ZMod p))),
        π.deg ≤ 22 * (p - 1)) ∧
      (∀ π : PCProof F ((explicitModMTseitinCNF p n).map (clausePoly F)), n / 200 < π.deg) ∧
      (∀ π : PCRProof F (explicitModMTseitinCNF p n), n / 200 < π.deg) ∧
      (∀ π : PCProof ℤ ((explicitModMTseitinCNF p n).map (clausePoly ℤ)), n / 200 < π.deg) ∧
      (∀ π : PCRProof ℤ (explicitModMTseitinCNF p n), n / 200 < π.deg)) ∧
    (∀ n, 200000000 * p ^ 2 ≤ n →
      (∀ π : PCRProof F (explicitModMTseitinCNF p n),
        2 ^ (n / (200000000 * p ^ 2)) ≤ π.size) ∧
      (∀ π : PCRProof ℤ (explicitModMTseitinCNF p n),
        2 ^ (n / (200000000 * p ^ 2)) ≤ π.size)) ∧
    (¬ PSimulates (pcrCNFSystem F) (algNSCNFSystem (ZMod p)) ∧
     ¬ PSimulates (pcCNFSystem F) (pcCNFSystem (ZMod p)) ∧
     ¬ PSimulates (pcrCNFSystem ℤ) (algNSCNFSystem (ZMod p)) ∧
     ¬ PSimulates (pcCNFSystem ℤ) (pcCNFSystem (ZMod p))) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpF : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hF_ns := not_pSimulates_zmodM_of_ringHom (RingHom.id F) hp2 hpF
  have hZ_ns := not_pSimulates_zmodM_of_ringHom (Int.castRingHom ℚ) hp2 hpQ
  have hF_exp := (explicitModMTseitinCNF_exp_size_lb (RingHom.id F) hp2 hpF).2
  have hZ_exp := (explicitModMTseitinCNF_exp_size_lb (Int.castRingHom ℚ) hp2 hpQ).2
  obtain ⟨_, hub⟩ := explicitModMTseitinCNF_zmodM_ub (m := p) hp2
  refine ⟨fun n hn => ?_, fun n hn => ⟨fun π => ((hF_exp n hn).1 π).2,
      fun π => ((hZ_exp n hn).1 π).2⟩,
    ⟨hF_ns.2.2.2, hF_ns.2.1, hZ_ns.2.2.2, hZ_ns.2.1⟩⟩
  obtain ⟨⟨πns, hns, _⟩, ⟨πpc, hpc⟩⟩ := hub n
  have hn64 : 64 ≤ n := by omega
  have heq_v : (p - 1) * (explicitTseitinGraph n).numE = explicitModMTseitinVars p n := by
    simp [explicitModMTseitinVars, hn64]
  let χ := unitChargeModM p (explicitTseitinGraph n) (by change 0 < n; omega)
  have hcnf : explicitModMTseitinCNF p n = heq_v ▸ modMTseitinCNF p (explicitTseitinGraph n) χ := by
    simp [explicitModMTseitinCNF, hn64, χ]
  have hdiv : n / 200 ≤ (n / 93 - 1) / 2 := by omega
  obtain ⟨_, hpcF, hpcrF⟩ := bgip_ring_hom_degree_lb (RingHom.id F) hp2 hpF n hn χ
  obtain ⟨_, hpcZ, hpcrZ⟩ := bgip_ring_hom_degree_lb (Int.castRingHom ℚ) hp2 hpQ n hn χ
  refine ⟨⟨πns, hns⟩, ⟨πpc, hpc⟩, ?_, ?_, ?_, ?_⟩
  · rw [hcnf]
    exact cast_cnf_prop
      (P := fun _ f => ∀ π : PCProof F (f.map (clausePoly F)), n / 200 < π.deg)
      heq_v _ (fun π => lt_of_le_of_lt hdiv (hpcF π))
  · rw [hcnf]
    exact cast_cnf_prop
      (P := fun _ f => ∀ π : PCRProof F f, n / 200 < π.deg)
      heq_v _ (fun π => lt_of_le_of_lt hdiv (hpcrF π))
  · rw [hcnf]
    exact cast_cnf_prop
      (P := fun _ f => ∀ π : PCProof ℤ (f.map (clausePoly ℤ)), n / 200 < π.deg)
      heq_v _ (fun π => lt_of_le_of_lt hdiv (hpcZ π))
  · rw [hcnf]
    exact cast_cnf_prop
      (P := fun _ f => ∀ π : PCRProof ℤ f, n / 200 < π.deg)
      heq_v _ (fun π => lt_of_le_of_lt hdiv (hpcrZ π))

/-- **Ring generalization via quotient homomorphism `ZMod r →+* ZMod q`
(`bgip_ring_prime_factor_separation`):**
for ANY integers `m, r ≥ 2` and ANY prime `p` with `p ∣ m` and `¬ (p ∣ r)`:
1. **On `MOD_p` Tseitin (`ZMod p` vs. `ZMod r`):** `AlgNS_{𝔽_p}` and `PC_{𝔽_p}` refute
   `explicitModMTseitinCNF p n` in constant degree `≤ 22 * (p - 1)`, while via the quotient
   homomorphism `ZMod r →+* ZMod q` (`q = r.minFac ≠ p`), `AlgNS_{ℤ_r}`, `PC_{ℤ_r}`, and
   `PCR_{ℤ_r}` require degree `> n / 200` (`n ≥ 4200`) and `2 ^ (n / (200000000 * p ^ 2))`
   monomial size, yielding `¬ PSimulates (pcrCNFSystem (ZMod r)) (algNSCNFSystem (ZMod p))`;
2. **On `MOD_r` Tseitin (`ZMod r` vs. `ZMod m`):** `AlgNS_{ℤ_r}` and `PC_{ℤ_r}` refute
   `explicitModMTseitinCNF r n` in constant degree `≤ 22 * (r - 1)`, while via the quotient
   homomorphism `ZMod m →+* ZMod p` (`(r : ZMod p) ≠ 0`), `AlgNS_{ℤ_m}`, `PC_{ℤ_m}`, and
   `PCR_{ℤ_m}` require degree `> n / 200` (`n ≥ 4200`) and `2 ^ (n / (200000000 * r ^ 2))`
   monomial size, yielding `¬ PSimulates (pcrCNFSystem (ZMod m)) (algNSCNFSystem (ZMod r))`,
   `¬ PSimulates (pcCNFSystem (ZMod m)) (pcCNFSystem (ZMod r))`, and
   `¬ PSimulates (pcrCNFSystem (ZMod m)) (pcrCNFSystem (ZMod r))`. -/
theorem bgip_ring_prime_factor_separation {m r p : Nat} [NeZero m] [NeZero r] [Fact p.Prime]
    (hm : 2 ≤ m) (hr : 2 ≤ r) (hpm : p ∣ m) (hpr : ¬ (p ∣ r)) :
    haveI : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
    haveI : Nontrivial (ZMod r) := ZMod.nontrivial_iff.mpr (by omega)
    -- Part 1: `MOD_p` Tseitin separates `𝔽_p` (`O(1)`) from `ℤ_r` (`Ω(n)` degree & `2^{Ω(n)}` size)
    ((∀ n, 4200 ≤ n →
        (∃ π : PCProof (ZMod p) ((explicitModMTseitinCNF p n).map (clausePoly (ZMod p))),
          π.deg ≤ 22 * (p - 1)) ∧
        (∀ π : PCProof (ZMod r) ((explicitModMTseitinCNF p n).map (clausePoly (ZMod r))),
          n / 200 < π.deg) ∧
        (∀ π : PCRProof (ZMod r) (explicitModMTseitinCNF p n), n / 200 < π.deg)) ∧
     (∀ n, 200000000 * p ^ 2 ≤ n →
        ∀ π : PCRProof (ZMod r) (explicitModMTseitinCNF p n),
          2 ^ (n / (200000000 * p ^ 2)) ≤ π.size) ∧
     ¬ PSimulates (pcrCNFSystem (ZMod r)) (algNSCNFSystem (ZMod p))) ∧
    -- Part 2: `MOD_r` Tseitin separates `ℤ_r` (`O(1)`) from `ℤ_m` (`Ω(n)` degree & `2^{Ω(n)}` size)
    ((∀ n, 4200 ≤ n →
        (∃ π : PCProof (ZMod r) ((explicitModMTseitinCNF r n).map (clausePoly (ZMod r))),
          π.deg ≤ 22 * (r - 1)) ∧
        (∀ π : PCProof (ZMod m) ((explicitModMTseitinCNF r n).map (clausePoly (ZMod m))),
          n / 200 < π.deg) ∧
        (∀ π : PCRProof (ZMod m) (explicitModMTseitinCNF r n), n / 200 < π.deg)) ∧
     (∀ n, 200000000 * r ^ 2 ≤ n →
        ∀ π : PCRProof (ZMod m) (explicitModMTseitinCNF r n),
          2 ^ (n / (200000000 * r ^ 2)) ≤ π.size) ∧
     ¬ PSimulates (algNSCNFSystem (ZMod m)) (algNSCNFSystem (ZMod r)) ∧
     ¬ PSimulates (pcCNFSystem (ZMod m)) (pcCNFSystem (ZMod r)) ∧
     ¬ PSimulates (pcrCNFSystem (ZMod m)) (pcrCNFSystem (ZMod r))) := by
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  have : Nontrivial (ZMod r) := ZMod.nontrivial_iff.mpr (by omega)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  -- Quotient `φ_r : ZMod r →+* ZMod q` for prime `q = r.minFac ≠ p`:
  let q := r.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have : Fact q.Prime := ⟨hq_prime⟩
  have hqr : q ∣ r := Nat.minFac_dvd r
  have hpq : p ≠ q := fun heq => hpr (heq ▸ hqr)
  let φ_r : ZMod r →+* ZMod q := ZMod.castHom hqr (ZMod q)
  have hp_in_q : (p : ZMod q) ≠ 0 := prime_cast_ne_zero_zmod hpq
  -- Quotient `φ_m : ZMod m →+* ZMod p` with `(r : ZMod p) ≠ 0`:
  let φ_m : ZMod m →+* ZMod p := ZMod.castHom hpm (ZMod p)
  have hr_in_p : (r : ZMod p) ≠ 0 := fun h0 => hpr ((ZMod.natCast_eq_zero_iff r p).mp h0)
  obtain ⟨_, hub_p⟩ := explicitModMTseitinCNF_zmodM_ub (m := p) hp2
  obtain ⟨_, hub_r⟩ := explicitModMTseitinCNF_zmodM_ub (m := r) hr
  have hexp_p := (explicitModMTseitinCNF_exp_size_lb φ_r hp2 hp_in_q).2
  have hexp_r := (explicitModMTseitinCNF_exp_size_lb φ_m hr hr_in_p).2
  have hns_p := not_pSimulates_zmodM_of_ringHom φ_r hp2 hp_in_q
  have hns_r := not_pSimulates_zmodM_of_ringHom φ_m hr hr_in_p
  refine ⟨⟨fun n hn => ?_, fun n hn π => ((hexp_p n hn).1 π).2, hns_p.2.2.2⟩,
    ⟨fun n hn => ?_, fun n hn π => ((hexp_r n hn).1 π).2,
      hns_r.1, hns_r.2.1, hns_r.2.2.1⟩⟩
  · have hn64 : 64 ≤ n := by omega
    have heq_v : (p - 1) * (explicitTseitinGraph n).numE = explicitModMTseitinVars p n := by
      simp [explicitModMTseitinVars, hn64]
    let χ := unitChargeModM p (explicitTseitinGraph n) (by change 0 < n; omega)
    have hcnf : explicitModMTseitinCNF p n = heq_v ▸ modMTseitinCNF p (explicitTseitinGraph n) χ := by
      simp [explicitModMTseitinCNF, hn64, χ]
    have hdiv : n / 200 ≤ (n / 93 - 1) / 2 := by omega
    obtain ⟨_, hpcR, hpcrR⟩ := bgip_ring_hom_degree_lb φ_r hp2 hp_in_q n hn χ
    refine ⟨(hub_p n).2, ?_, ?_⟩
    · rw [hcnf]
      exact cast_cnf_prop
        (P := fun _ f => ∀ π : PCProof (ZMod r) (f.map (clausePoly (ZMod r))), n / 200 < π.deg)
        heq_v _ (fun π => lt_of_le_of_lt hdiv (hpcR π))
    · rw [hcnf]
      exact cast_cnf_prop
        (P := fun _ f => ∀ π : PCRProof (ZMod r) f, n / 200 < π.deg)
        heq_v _ (fun π => lt_of_le_of_lt hdiv (hpcrR π))
  · have hn64 : 64 ≤ n := by omega
    have heq_v : (r - 1) * (explicitTseitinGraph n).numE = explicitModMTseitinVars r n := by
      simp [explicitModMTseitinVars, hn64]
    let χ := unitChargeModM r (explicitTseitinGraph n) (by change 0 < n; omega)
    have hcnf : explicitModMTseitinCNF r n = heq_v ▸ modMTseitinCNF r (explicitTseitinGraph n) χ := by
      simp [explicitModMTseitinCNF, hn64, χ]
    have hdiv : n / 200 ≤ (n / 93 - 1) / 2 := by omega
    obtain ⟨_, hpcM, hpcrM⟩ := bgip_ring_hom_degree_lb φ_m hr hr_in_p n hn χ
    refine ⟨(hub_r n).2, ?_, ?_⟩
    · rw [hcnf]
      exact cast_cnf_prop
        (P := fun _ f => ∀ π : PCProof (ZMod m) (f.map (clausePoly (ZMod m))), n / 200 < π.deg)
        heq_v _ (fun π => lt_of_le_of_lt hdiv (hpcM π))
    · rw [hcnf]
      exact cast_cnf_prop
        (P := fun _ f => ∀ π : PCRProof (ZMod m) f, n / 200 < π.deg)
        heq_v _ (fun π => lt_of_le_of_lt hdiv (hpcrM π))

/-- **Mutual ring incomparability (`bgip_ring_mutual_incomparability`):** whenever `m, r ≥ 2` each
have a prime factor not dividing the other, `ZMod m` and `ZMod r` are pairwise `p`-incomparable
across `NS`, `PC`, and `PCR`, with two-sided `O(1)` vs. `Ω(n)` linear degree gaps. -/
theorem bgip_ring_mutual_incomparability {m r : Nat} [NeZero m] [NeZero r]
    (hm : 2 ≤ m) (hr : 2 ≤ r)
    (h1 : ∃ p, p.Prime ∧ p ∣ m ∧ ¬ (p ∣ r))
    (h2 : ∃ q, q.Prime ∧ q ∣ r ∧ ¬ (q ∣ m)) :
    haveI : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
    haveI : Nontrivial (ZMod r) := ZMod.nontrivial_iff.mpr (by omega)
    PIncomparable (algNSCNFSystem (ZMod m)) (algNSCNFSystem (ZMod r)) ∧
    PIncomparable (pcCNFSystem (ZMod m)) (pcCNFSystem (ZMod r)) ∧
    PIncomparable (pcrCNFSystem (ZMod m)) (pcrCNFSystem (ZMod r)) := by
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  have : Nontrivial (ZMod r) := ZMod.nontrivial_iff.mpr (by omega)
  obtain ⟨p, hp, hpm, hpr⟩ := h1
  obtain ⟨q, hq, hqr, hqm⟩ := h2
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have s1 := (bgip_ring_prime_factor_separation (m := m) (r := r) (p := p) hm hr hpm hpr).2.2.2
  have s2 := (bgip_ring_prime_factor_separation (m := r) (r := m) (p := q) hr hm hqr hqm).2.2.2
  exact ⟨⟨s1.1, s2.1⟩, ⟨s1.2.1, s2.2.1⟩, ⟨s1.2.2, s2.2.2⟩⟩

/-- **Ring divisibility simulation (`bgip_ring_divisibility_simulates`):** whenever `r ∣ m`
(`2 ≤ r`, `2 ≤ m`), the quotient homomorphism `ZMod m →+* ZMod r` induces degree- and
size-nonincreasing `p`-simulations of `NS_{ℤ_m}`, `PC_{ℤ_m}`, and `PCR_{ℤ_m}` by `ZMod r`. -/
theorem bgip_ring_divisibility_simulates {m r : Nat} [NeZero m] [NeZero r]
    (hm : 2 ≤ m) (hr : 2 ≤ r) (hdvd : r ∣ m) :
    haveI : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
    haveI : Nontrivial (ZMod r) := ZMod.nontrivial_iff.mpr (by omega)
    PSimulates (algNSCNFSystem (ZMod r)) (algNSCNFSystem (ZMod m)) ∧
    PSimulates (pcCNFSystem (ZMod r)) (pcCNFSystem (ZMod m)) ∧
    PSimulates (pcrCNFSystem (ZMod r)) (pcrCNFSystem (ZMod m)) := by
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  have : Nontrivial (ZMod r) := ZMod.nontrivial_iff.mpr (by omega)
  exact pSimulates_of_ringHom (ZMod.castHom hdvd (ZMod r))

end MainSeparations

end PNP.BGIPDistinctPrimesLinearGapAndSizeLB
