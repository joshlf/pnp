/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RandomKCNFExpansionConcentrationCore
import PNP.ChvatalSzemerediRandomResLB
import PNP.BenSassonImpagliazzoRandomPCRLB
import PNP.ExpanderSoSLowerBounds
import PNP.CDCLRestartsEquivDAGRes

/-!
# Random `k`-SAT Proof-Complexity Atlas: Simultaneous `2^{Ω(n)}` Collapses vs. Cutting Planes

Synthesizes the complete constant-width (`k ≥ 3`, linear density `m = Δ · n`) and superlinear
random `k`-CNF proof-complexity landscape into one cohesive verified atlas:

1. **Random `k`-CNF Sum-of-Squares (`SoS`) & Sherali–Adams (`SA`) Lower Bounds (`Section 1`):**
   - Extends the Grigoriev–Schoenebeck `𝔽₂` coset pseudo-expectation machinery from integer
     unique-neighbor boundary expansion to arbitrary fractional boundary expanders
     `IsFracBoundaryExpander (kcnfMatrix F) r cNum cDen` (`1 ≤ cNum`, `1 ≤ cDen`, capturing
     **`k = 3`** at `6 / 8 = 3 / 4` as well as all `k ≥ 4`).
   - Embeds consistent `𝔽₂` XOR signs into every non-tautological `k`-clause and handles
     tautological clauses directly via local junta decompositions, building a valid
     `SoSPseudoExpectation ((cNum * (r / 2)) / cDen - 2 * k) F.toCNF` (`fracBoundary_kcnf_sos_pseudoExpectation`).
   - Couples with `AtseriasHakoniemiSizeDegree` (`sos_degree_to_monomial_size_lb_quad`,
     `sosPseudo_to_saPseudo`, `sa_degree_to_saSize_lb`) to prove high-probability `Ω(n)` degree
     and `2^{Ω(n)}` size lower bounds for **`SoS`** (`SoSProof.monomialSize` & `SoSProof.size`)
     and **`SA`** (`SAProof.size`) on `goodRandomKCNFs n k Δ` (including `k = 3`, `Δ ≥ 6`).

2. **`CDCL + Restarts` Exponential Lower Bounds (`Section 2`):**
   - Combines `cdcl_equiv_dagRes` (`PNP.CDCLRestartsEquivDAGRes`) with `exp_lb_of_pSimulates` and
     `ChvatalSzemerediRandomResLB` to lift `2^{Ω(n)}` random `k`-CNF and `3`-CNF `DAGRes` lower
     bounds to **`CDCL + Restarts`** (`cdclSystem`).

3. **Cutting Planes (`CP`) High-Width Lower Bound vs. Constant-Width Frontier (`Section 3`):**
   - Pairs the Hrubeš–Pudlák logarithmic-width random `k`-CNF Cutting Planes exponential lower
     bound (`k = Θ(log n)`, `PNP.HrubesPudlakRandomCNFCPLB`) with an explicit `Prop` formulation
     of the open `k = 3` random-CNF Cutting Planes lower-bound frontier (`Random3CNFCPLowerBoundOpenProblem`).

4. **Grand Random `k`-SAT & `3`-SAT Proof-Complexity Atlas (`Section 4`):**
   - `random_kcnf_proof_complexity_grand_atlas` and `random_3cnf_proof_complexity_grand_atlas`:
     packages `whp` `1 - O(1/n)` unsatisfiability (`Module 1`), `DAGRes` & `TreeRes` (`Module 2`),
     `CDCL + Restarts` (`Section 2`), all-field `PC_F` / `PCR_F` / `AlgNS_F` (`Module 3`), `SoS` &
     `SA` (`Section 1`), `BSW` superlinear density thresholds (`Module 2`), and the `CP` regime
     boundary (`Section 3`).

## References

- V. Chvátal and E. Szemerédi (1988), *"Many hard examples for resolution"*, *J. ACM* 35(4):759–768.
- E. Ben-Sasson and A. Wigderson (2001), *"Short proofs are narrow—resolution made simple"*,
  *J. ACM* 48(2):149–169.
- E. Ben-Sasson and R. Impagliazzo (2010), *"Random CNF's are Hard for the Polynomial Calculus"*,
  *Comput. Complex.* (`doi:10.1007/s00037-010-0293-1`, preliminary *FOCS 1999*).
- M. Alekhnovich and A. A. Razborov (2003), *SIAM J. Comput.* 33(1):1–24 (preliminary *FOCS 2001*).
- D. Grigoriev (2001) & G. Schoenebeck (2008), linear-level Positivstellensatz / Lasserre (`SoS`) bounds.
- A. Atserias and T. Hakoniemi (2021), *SIAM J. Comput.* 50(4):1155–1194.
- K. Pipatsrisawat and A. Darwiche (2011); A. Atserias, J. K. Fichte, and M. Thurley (2011), *SICOMP*.
- P. Hrubeš and P. Pudlák (2017/2018), *Comput. Complex.* / *FOCS 2017*, random `Θ(log n)`-CNF `CP` LB.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RandomSATProofComplexityAtlas

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.FiniteSearch (Assignment)
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.RandomKCNFExpansionConcentrationCore
open PNP.ChvatalSzemerediRandomResLB
open PNP.BenSassonImpagliazzoRandomPCRLB
open PNP.SumOfSquaresCoreAndDuality
open PNP.AtseriasHakoniemiSizeDegree
open PNP.ABSRWGenerator
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot)
open PNP.AC02FregeWRPBarrier (rowSupport)
open PNP.BussFregePHP (cnfSize PSimulates)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.CDCLRestartsEquivDAGRes (cdcl_equiv_dagRes)
open PNP.CDCLAssertingLearningCore (cdclSystem CDCLRefutation)
open PNP.AlekhnovichRazborovExpanderPC (exp_lb_of_pSimulates)
open PNP.SheraliAdamsCore
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.DAGResolutionWidthSize (DAGResProof treeResWidth)

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] (l₁ l₂ : List α)
    (hnd : l₁.Nodup) (hsub : l₁ ⊆ l₂) : l₁.length ≤ l₂.length := by
  classical
  rw [← List.toFinset_card_of_nodup hnd]
  have hf : l₁.toFinset ⊆ l₂.toFinset := fun x hx =>
    List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))
  exact le_trans (Finset.card_le_card hf) (List.toFinset_card_le l₂)

/-! ## Section 1: Fractional Boundary-Expander `SoS` & `SA` Pseudo-Expectations for `KCNF` -/

private def kcnfVecSupp {k : Nat} (u : Fin k → Bool) : List (Fin k) :=
  (List.finRange k).filter (fun i => u i)

private def kcnfVecWt {k : Nat} (u : Fin k → Bool) : Nat :=
  (kcnfVecSupp u).length

private def kcnfVecXor {k : Nat} (u v : Fin k → Bool) : Fin k → Bool :=
  fun i => xor (u i) (v i)

private def kcnfColSum {m n : Nat} (M : F2Matrix m n) (lam : Fin m → Bool) : Fin n → Bool :=
  fun j => f2Dot lam (fun i => M i j)

private theorem kcnfVecSupp_nodup {k : Nat} (u : Fin k → Bool) : (kcnfVecSupp u).Nodup :=
  List.Nodup.filter _ (List.nodup_finRange k)

private theorem mem_kcnfVecSupp_iff {k : Nat} (u : Fin k → Bool) (i : Fin k) :
    i ∈ kcnfVecSupp u ↔ u i = true := by
  simp [kcnfVecSupp, List.mem_filter, List.mem_finRange]

private theorem kcnfVecWt_zero {k : Nat} : kcnfVecWt (fun _ : Fin k => false) = 0 := by
  simp [kcnfVecWt, kcnfVecSupp]

private theorem eq_zero_of_kcnfVecWt_zero {k : Nat} {u : Fin k → Bool} (h : kcnfVecWt u = 0) :
    u = (fun _ => false) := by
  funext i
  by_contra hne
  have ht : u i = true := by cases h1 : u i <;> simp_all
  have hmem : i ∈ kcnfVecSupp u := (mem_kcnfVecSupp_iff u i).mpr ht
  have hl : (kcnfVecSupp u).length = 0 := h
  rw [List.length_eq_zero_iff.mp hl] at hmem
  cases hmem

private theorem kcnfVecXor_comm {k : Nat} (u v : Fin k → Bool) : kcnfVecXor u v = kcnfVecXor v u := by
  funext i; exact Bool.xor_comm (u i) (v i)

private theorem kcnfVecXor_assoc {k : Nat} (u v w : Fin k → Bool) :
    kcnfVecXor (kcnfVecXor u v) w = kcnfVecXor u (kcnfVecXor v w) := by
  funext i; exact Bool.xor_assoc (u i) (v i) (w i)

private theorem kcnfVecXor_self {k : Nat} (u : Fin k → Bool) :
    kcnfVecXor u u = (fun _ => false) := by
  funext i; simp [kcnfVecXor]

private theorem kcnfVecXor_zero_right {k : Nat} (u : Fin k → Bool) :
    kcnfVecXor u (fun _ => false) = u := by
  funext i; simp [kcnfVecXor]

private theorem kcnfVecXor_eq_zero_iff {k : Nat} (u v : Fin k → Bool) :
    kcnfVecXor u v = (fun _ => false) ↔ u = v := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    cases hu : u i <;> cases hv : v i <;> simp [kcnfVecXor, hu, hv] at hi ⊢
  · intro h; subst h; exact kcnfVecXor_self u

private theorem kcnfVecWt_xor_le {k : Nat} (u v : Fin k → Bool) :
    kcnfVecWt (kcnfVecXor u v) ≤ kcnfVecWt u + kcnfVecWt v := by
  have hsub : kcnfVecSupp (kcnfVecXor u v) ⊆ kcnfVecSupp u ++ kcnfVecSupp v := by
    intro i hi
    rw [mem_kcnfVecSupp_iff] at hi
    dsimp only [kcnfVecXor] at hi
    rw [List.mem_append, mem_kcnfVecSupp_iff, mem_kcnfVecSupp_iff]
    cases hu : u i <;> cases hv : v i <;> simp [hu, hv] at hi ⊢
  have hle := nodup_length_le_of_subset (kcnfVecSupp (kcnfVecXor u v))
    (kcnfVecSupp u ++ kcnfVecSupp v) (kcnfVecSupp_nodup _) hsub
  simpa [kcnfVecWt, List.length_append] using hle

private theorem kcnfVecWt_single_le {k : Nat} (i₀ : Fin k) :
    kcnfVecWt (fun i => decide (i = i₀)) ≤ 1 := by
  have hsub : kcnfVecSupp (fun i => decide (i = i₀)) ⊆ [i₀] := by
    intro i hi
    rw [mem_kcnfVecSupp_iff] at hi
    simp only [decide_eq_true_eq] at hi
    simp [hi]
  have hle := nodup_length_le_of_subset _ [i₀] (kcnfVecSupp_nodup _) hsub
  simpa [kcnfVecWt] using hle

private theorem kcnfVecWt_colRow_le {m n W : Nat} {M : F2Matrix m n} (hwt : HasBoundedRowWeight M W)
    (i : Fin m) : kcnfVecWt (fun j => M i j) ≤ W := by
  have hsub : kcnfVecSupp (fun j => M i j) ⊆ rowSupport M i := by
    intro j hj
    rw [mem_kcnfVecSupp_iff] at hj
    exact (mem_rowSupport_iff M i j).mpr hj
  have hle := nodup_length_le_of_subset _ (rowSupport M i) (kcnfVecSupp_nodup _) hsub
  exact le_trans hle (hwt i)

private def kcnfXorList {n : Nat} (a : Assignment n) : List (Fin n) → Bool
  | [] => false
  | v :: vs => xor (a v) (kcnfXorList a vs)

private theorem kcnfXorList_congr {n : Nat} {a b : Assignment n} :
    ∀ {vs : List (Fin n)}, (∀ v ∈ vs, a v = b v) → kcnfXorList a vs = kcnfXorList b vs
  | [], _ => rfl
  | v :: rest, h => by
      dsimp only [kcnfXorList]
      rw [h v List.mem_cons_self, kcnfXorList_congr fun w hw => h w (List.mem_cons_of_mem v hw)]

private theorem foldl_xor_kcnf {α : Type} (f : α → Bool) :
    ∀ (xs : List α) (init : Bool),
      xs.foldl (fun acc x => acc ^^ f x) init =
        (init ^^ (xs.foldl (fun acc x => acc ^^ f x) false))
  | [], init => by simp
  | x :: rest, init => by
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_kcnf f rest (init ^^ f x), foldl_xor_kcnf f rest (f x), Bool.xor_assoc]

private theorem f2Dot_zero_left {k : Nat} (x : Fin k → Bool) :
    f2Dot (fun _ => false) x = false := by
  dsimp only [f2Dot]
  have hgen : ∀ (l : List (Fin k)),
      l.foldl (fun acc i => acc ^^ (fun _ : Fin k => false) i && x i) false = false := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih =>
        simp only [List.foldl_cons]
        exact ih
  exact hgen (List.finRange k)

private theorem f2Dot_comm {k : Nat} (u v : Fin k → Bool) : f2Dot u v = f2Dot v u := by
  dsimp only [f2Dot]
  have hcongr : ∀ l : List (Fin k),
      l.foldl (fun acc i => acc ^^ u i && v i) false =
        l.foldl (fun acc i => acc ^^ v i && u i) false := by
    intro l
    induction l with
    | nil => rfl
    | cons a rest ih =>
        simp only [List.foldl_cons, Bool.false_xor]
        rw [foldl_xor_kcnf (fun i => u i && v i) rest (u a && v a)]
        rw [foldl_xor_kcnf (fun i => v i && u i) rest (v a && u a)]
        rw [Bool.and_comm (u a) (v a), ih]
  exact hcongr (List.finRange k)

private theorem f2Dot_zero_right {k : Nat} (u : Fin k → Bool) :
    f2Dot u (fun _ => false) = false := by
  rw [f2Dot_comm, f2Dot_zero_left]

private theorem f2Dot_xor_left {k : Nat} (u v w : Fin k → Bool) :
    f2Dot (kcnfVecXor u v) w = xor (f2Dot u w) (f2Dot v w) := by
  dsimp only [f2Dot]
  have hgen : ∀ (l : List (Fin k)),
      l.foldl (fun acc i => acc ^^ kcnfVecXor u v i && w i) false =
        xor (l.foldl (fun acc i => acc ^^ u i && w i) false)
            (l.foldl (fun acc i => acc ^^ v i && w i) false) := by
    intro l
    induction l with
    | nil => rfl
    | cons i rest ih =>
        simp only [List.foldl_cons, Bool.false_xor]
        rw [foldl_xor_kcnf (fun j => kcnfVecXor u v j && w j) rest (kcnfVecXor u v i && w i)]
        rw [foldl_xor_kcnf (fun j => u j && w j) rest (u i && w i)]
        rw [foldl_xor_kcnf (fun j => v j && w j) rest (v i && w i), ih]
        dsimp only [kcnfVecXor]
        cases u i <;> cases v i <;> cases w i <;>
          cases rest.foldl (fun acc j => acc ^^ u j && w j) false <;>
          cases rest.foldl (fun acc j => acc ^^ v j && w j) false <;> rfl
  exact hgen (List.finRange k)

private theorem f2Dot_xor_right {k : Nat} (u v w : Fin k → Bool) :
    f2Dot u (kcnfVecXor v w) = xor (f2Dot u v) (f2Dot u w) := by
  rw [f2Dot_comm, f2Dot_xor_left, f2Dot_comm v u, f2Dot_comm w u]

private theorem f2Dot_single {k : Nat} (i₀ : Fin k) (x : Fin k → Bool) :
    f2Dot (fun i => decide (i = i₀)) x = x i₀ := by
  dsimp only [f2Dot]
  have hgen : ∀ (l : List (Fin k)), l.Nodup →
      l.foldl (fun acc i => acc ^^ decide (i = i₀) && x i) false =
        if i₀ ∈ l then x i₀ else false := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a rest ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons, Bool.false_xor]
        rw [foldl_xor_kcnf (fun i => decide (i = i₀) && x i) rest (decide (a = i₀) && x a), ih hnd.2]
        by_cases ha : a = i₀
        · subst ha
          simp [hnd.1]
        · have ha' : decide (a = i₀) = false := decide_eq_false ha
          simp only [ha', Bool.false_and, Bool.false_xor, List.mem_cons, Ne.symm ha, false_or]
  simpa [List.mem_finRange] using hgen (List.finRange k) (List.nodup_finRange k)

private theorem kcnfColSum_zero {m n : Nat} (M : F2Matrix m n) :
    kcnfColSum M (fun _ => false) = (fun _ => false) := by
  funext j; exact f2Dot_zero_left _

private theorem kcnfColSum_xor {m n : Nat} (M : F2Matrix m n) (u v : Fin m → Bool) :
    kcnfColSum M (kcnfVecXor u v) = kcnfVecXor (kcnfColSum M u) (kcnfColSum M v) := by
  funext j; exact f2Dot_xor_left _ _ _

private theorem kcnfColSum_single {m n : Nat} (M : F2Matrix m n) (i₀ : Fin m) :
    kcnfColSum M (fun i => decide (i = i₀)) = (fun j => M i₀ j) := by
  funext j; exact f2Dot_single i₀ _

private theorem f2Dot_eq_true_of_uniqueNeighbor {m n : Nat} (M : F2Matrix m n)
    (lam : Fin m → Bool) (j : Fin n) (hj : j ∈ uniqueNeighbors M (kcnfVecSupp lam)) :
    kcnfColSum M lam j = true := by
  obtain ⟨i₀, hi₀_mem, hMi₀, huniq, _⟩ :=
    uniqueNeighbor_unique_row M (I := kcnfVecSupp lam) (j := j) hj
  have hlam : lam = kcnfVecXor (fun i => decide (i = i₀))
      (fun i => if i = i₀ then false else lam i) := by
    funext i
    by_cases hi : i = i₀
    · subst hi
      have hl : lam i = true := (mem_kcnfVecSupp_iff lam i).mp hi₀_mem
      simp [kcnfVecXor, hl]
    · simp [kcnfVecXor, hi]
  have hrest0 : f2Dot (fun i => if i = i₀ then false else lam i) (fun i => M i j) = false := by
    dsimp only [f2Dot]
    have hgen : ∀ (l : List (Fin m)),
        l.foldl (fun acc i => acc ^^ (if i = i₀ then false else lam i) && M i j) false = false := by
      intro l
      induction l with
      | nil => rfl
      | cons a rest ih =>
          simp only [List.foldl_cons, Bool.false_xor]
          rw [foldl_xor_kcnf (fun i => (if i = i₀ then false else lam i) && M i j) rest
            ((if a = i₀ then false else lam a) && M a j), ih, Bool.xor_false]
          by_cases ha : a = i₀
          · simp [ha]
          · by_cases hla : lam a = true
            · have hm : M a j = false := huniq a ((mem_kcnfVecSupp_iff lam a).mpr hla) ha
              simp [ha, hm]
            · have hl : lam a = false := by
                cases h1 : lam a
                · rfl
                · exact absurd h1 hla
              simp [ha, hl]
    exact hgen (List.finRange m)
  dsimp only [kcnfColSum]
  rw [hlam, f2Dot_xor_left, f2Dot_single, hrest0]
  simp [hMi₀]

private theorem frac_colSum_wt_lb {m n r cNum cDen : Nat} {M : F2Matrix m n}
    (hbe : IsFracBoundaryExpander M r cNum cDen) {lam : Fin m → Bool} (hwt : kcnfVecWt lam ≤ r) :
    cNum * kcnfVecWt lam ≤ cDen * kcnfVecWt (kcnfColSum M lam) := by
  have hbe_lam := hbe (kcnfVecSupp lam) (kcnfVecSupp_nodup lam) hwt
  have hsub := nodup_length_le_of_subset (uniqueNeighbors M (kcnfVecSupp lam))
    (kcnfVecSupp (kcnfColSum M lam)) (uniqueNeighbors_nodup M _) fun j hj =>
      (mem_kcnfVecSupp_iff _ j).mpr (f2Dot_eq_true_of_uniqueNeighbor M lam j hj)
  exact le_trans hbe_lam (Nat.mul_le_mul_left cDen hsub)

private theorem frac_gs_cert_unique {m n r cNum cDen : Nat} {M : F2Matrix m n}
    (hbe : IsFracBoundaryExpander M r cNum cDen) (hc : 1 ≤ cNum) {K : Nat} (h2K : 2 * K ≤ r)
    {l1 l2 : Fin m → Bool} (hl1 : kcnfVecWt l1 ≤ K) (hl2 : kcnfVecWt l2 ≤ K)
    (heq : kcnfColSum M l1 = kcnfColSum M l2) : l1 = l2 := by
  have hdiff : kcnfColSum M (kcnfVecXor l1 l2) = (fun _ => false) := by
    rw [kcnfColSum_xor, heq, kcnfVecXor_self]
  have hwt0 : kcnfVecWt (kcnfColSum M (kcnfVecXor l1 l2)) = 0 := by
    rw [hdiff]; exact kcnfVecWt_zero
  have hbd : cNum * kcnfVecWt (kcnfVecXor l1 l2) ≤ 0 := by
    have h1 := frac_colSum_wt_lb hbe (le_trans (kcnfVecWt_xor_le l1 l2) (by omega))
    rw [hwt0, Nat.mul_zero] at h1
    exact h1
  have hzw : kcnfVecWt (kcnfVecXor l1 l2) = 0 := by
    by_contra hnz
    have hp : 1 ≤ kcnfVecWt (kcnfVecXor l1 l2) := Nat.pos_of_ne_zero hnz
    have hm : 1 ≤ cNum * kcnfVecWt (kcnfVecXor l1 l2) := Nat.mul_le_mul hc hp
    omega
  exact (kcnfVecXor_eq_zero_iff l1 l2).mp (eq_zero_of_kcnfVecWt_zero hzw)

private def kcnfChiEval {n : Nat} (U a : Fin n → Bool) : ℚ :=
  if f2Dot U a then -1 else 1

private theorem kcnfChiEval_zero_left {n : Nat} (a : Fin n → Bool) :
    kcnfChiEval (fun _ => false) a = 1 := by
  simp [kcnfChiEval, f2Dot_zero_left]

private theorem kcnfChiEval_zero_right {n : Nat} (U : Fin n → Bool) :
    kcnfChiEval U (fun _ => false) = 1 := by
  simp [kcnfChiEval, f2Dot_zero_right]

private theorem kcnfChiEval_xor_left {n : Nat} (U V a : Fin n → Bool) :
    kcnfChiEval U a * kcnfChiEval V a = kcnfChiEval (kcnfVecXor U V) a := by
  dsimp only [kcnfChiEval]
  rw [f2Dot_xor_left]
  cases f2Dot U a <;> cases f2Dot V a <;> norm_num

private theorem kcnfChiEval_xor_right {n : Nat} (U a b : Fin n → Bool) :
    kcnfChiEval U a * kcnfChiEval U b = kcnfChiEval U (kcnfVecXor a b) := by
  dsimp only [kcnfChiEval]
  rw [f2Dot_xor_right]
  cases f2Dot U a <;> cases f2Dot U b <;> norm_num

private theorem sum_kcnfChiEval_eq {n : Nat} (x : Fin n → Bool) :
    (∑ U : Fin n → Bool, kcnfChiEval U x) = if x = (fun _ => false) then (2 ^ n : ℚ) else 0 := by
  classical
  by_cases hx : x = (fun _ => false)
  · subst hx
    simp_rw [kcnfChiEval_zero_right]
    simp [Finset.sum_const, Fintype.card_fun, Fintype.card_bool]
  · simp only [hx, ite_false]
    have hex : ∃ j₀ : Fin n, x j₀ = true := by
      by_contra h
      apply hx
      funext j
      cases hj : x j
      · rfl
      · exfalso; exact h ⟨j, hj⟩
    obtain ⟨j₀, hj₀⟩ := hex
    let flip : (Fin n → Bool) → (Fin n → Bool) := fun U =>
      kcnfVecXor U (fun j => decide (j = j₀))
    have hflip_inv : Function.Involutive flip := by
      intro U; funext j
      dsimp only [flip, kcnfVecXor]
      cases U j <;> cases decide (j = j₀) <;> rfl
    have hflip_neg : ∀ U : Fin n → Bool, kcnfChiEval (flip U) x = -kcnfChiEval U x := by
      intro U
      dsimp only [flip, kcnfChiEval]
      rw [f2Dot_xor_left, f2Dot_single, hj₀]
      cases f2Dot U x <;> norm_num
    have hsum_eq : (∑ U : Fin n → Bool, kcnfChiEval U x) =
        ∑ U : Fin n → Bool, -kcnfChiEval U x := by
      calc ∑ U : Fin n → Bool, kcnfChiEval U x
          = ∑ U : Fin n → Bool, kcnfChiEval (flip U) x :=
            (Equiv.sum_comp (Function.Involutive.toPerm flip hflip_inv) (fun U => kcnfChiEval U x)).symm
        _ = ∑ U : Fin n → Bool, -kcnfChiEval U x := Finset.sum_congr rfl fun U _ => hflip_neg U
    rw [Finset.sum_neg_distrib] at hsum_eq
    linarith only [hsum_eq]

private noncomputable def kcnfQHat {n : Nat} (q : QMLPoly n) (U : Fin n → Bool) : ℚ :=
  (∑ a : Fin n → Bool, q.evalQ a * kcnfChiEval U a) / (2 ^ n : ℚ)

private theorem kcnfQHat_fourier_inversion {n : Nat} (q : QMLPoly n) (a : Assignment n) :
    q.evalQ a = ∑ U : Fin n → Bool, kcnfQHat q U * kcnfChiEval U a := by
  classical
  dsimp only [kcnfQHat]
  have h1 : (∑ U : Fin n → Bool, ((∑ b : Fin n → Bool, q.evalQ b * kcnfChiEval U b) / (2 ^ n : ℚ)) *
      kcnfChiEval U a) =
      ∑ b : Fin n → Bool, q.evalQ b * ((∑ U : Fin n → Bool, kcnfChiEval U (kcnfVecXor b a)) / (2 ^ n : ℚ)) := by
    calc (∑ U : Fin n → Bool, ((∑ b : Fin n → Bool, q.evalQ b * kcnfChiEval U b) / (2 ^ n : ℚ)) *
          kcnfChiEval U a)
        = ∑ U : Fin n → Bool, ∑ b : Fin n → Bool,
            q.evalQ b * kcnfChiEval U b * kcnfChiEval U a / (2 ^ n : ℚ) := by
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by rw [div_mul_eq_mul_div]
      _ = ∑ b : Fin n → Bool, ∑ U : Fin n → Bool,
            q.evalQ b * kcnfChiEval U (kcnfVecXor b a) / (2 ^ n : ℚ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun U _ => ?_
          rw [mul_assoc, kcnfChiEval_xor_right]
      _ = ∑ b : Fin n → Bool, q.evalQ b * ((∑ U : Fin n → Bool, kcnfChiEval U (kcnfVecXor b a)) / (2 ^ n : ℚ)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
  rw [h1]
  have heq : ∀ b : Fin n → Bool,
      q.evalQ b * ((∑ U : Fin n → Bool, kcnfChiEval U (kcnfVecXor b a)) / (2 ^ n : ℚ)) =
        if b = a then q.evalQ a else 0 := by
    intro b
    rw [sum_kcnfChiEval_eq]
    by_cases hba : b = a
    · subst hba
      rw [kcnfVecXor_self]
      have hpos : (2 ^ n : ℚ) ≠ 0 := by positivity
      simp [hpos]
    · have hnz : kcnfVecXor b a ≠ (fun _ => false) := fun h =>
        hba ((kcnfVecXor_eq_zero_iff b a).mp h)
      simp [hnz, hba]
  rw [Finset.sum_congr rfl fun b _ => heq b, Finset.sum_ite_eq']
  simp

private theorem kcnfQHat_mul {n : Nat} (p q : QMLPoly n) (W : Fin n → Bool) :
    kcnfQHat (p.mul q) W = ∑ U : Fin n → Bool, kcnfQHat p U * kcnfQHat q (kcnfVecXor U W) := by
  classical
  dsimp only [kcnfQHat]
  have hexp : (∑ a : Fin n → Bool, (p.mul q).evalQ a * kcnfChiEval W a) =
      ∑ U : Fin n → Bool, kcnfQHat p U *
        (∑ a : Fin n → Bool, q.evalQ a * kcnfChiEval (kcnfVecXor U W) a) := by
    have hstep : ∀ a : Fin n → Bool,
        (p.mul q).evalQ a * kcnfChiEval W a =
          ∑ U : Fin n → Bool, kcnfQHat p U * (q.evalQ a * kcnfChiEval (kcnfVecXor U W) a) := by
      intro a
      rw [QMLPoly.evalQ_mul, kcnfQHat_fourier_inversion p a, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [← kcnfChiEval_xor_left]
      ring
    rw [Finset.sum_congr rfl fun a _ => hstep a, Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [← Finset.mul_sum]
  rw [hexp, Finset.sum_div]
  refine Finset.sum_congr rfl fun U _ => ?_
  dsimp only [kcnfQHat]
  ring

private theorem qml_maxDeg_foldl_bound {n : Nat} (ts : List (Monomial n × ℚ)) (init : Nat) :
    init ≤ ts.foldl (fun d mc => if mc.2 = 0 then d else max d mc.1.deg) init ∧
    (∀ mc ∈ ts, mc.2 ≠ 0 →
      mc.1.deg ≤ ts.foldl (fun d mc => if mc.2 = 0 then d else max d mc.1.deg) init) := by
  induction ts generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
  | cons a as ih =>
      dsimp only [List.foldl_cons]
      by_cases ha0 : a.2 = 0
      · simp only [ha0, ite_true]
        obtain ⟨ih1, ih2⟩ := ih init
        exact ⟨ih1, fun mc hmc hnz => by
          rcases List.mem_cons.mp hmc with rfl | hm
          · exact absurd ha0 hnz
          · exact ih2 mc hm hnz⟩
      · simp only [ha0, ite_false]
        obtain ⟨ih1, ih2⟩ := ih (max init a.1.deg)
        exact ⟨le_trans (le_max_left _ _) ih1, fun mc hmc hnz => by
          rcases List.mem_cons.mp hmc with rfl | hm
          · exact le_trans (le_max_right _ _) ih1
          · exact ih2 mc hm hnz⟩

private theorem kcnfQHat_eq_zero_of_maxDeg_lt {n : Nat} (q : QMLPoly n) (U : Fin n → Bool)
    (h : q.maxDeg < kcnfVecWt U) : kcnfQHat q U = 0 := by
  classical
  have hterm_zero : ∀ m : Monomial n, m.deg < kcnfVecWt U →
      (∑ a : Fin n → Bool, monoEvalQ m a * kcnfChiEval U a) = 0 := by
    intro m hm
    have hex : ∃ j₀ : Fin n, U j₀ = true ∧ j₀ ∉ m.vars := by
      by_contra hall
      have hsub : kcnfVecSupp U ⊆ m.vars := by
        intro j hj
        by_contra hj_nm
        exact hall ⟨j, (mem_kcnfVecSupp_iff U j).mp hj, hj_nm⟩
      have hle := nodup_length_le_of_subset _ m.vars (kcnfVecSupp_nodup U) hsub
      dsimp only [Monomial.deg, kcnfVecWt] at hm
      omega
    obtain ⟨j₀, hj₀U, hj₀_nm⟩ := hex
    let flip : (Fin n → Bool) → (Fin n → Bool) := fun a => fun j => if j = j₀ then !(a j) else a j
    have hflip_inv : Function.Involutive flip := by
      intro a; funext j
      by_cases hj : j = j₀ <;> simp [flip, hj]
    have hmono : ∀ a : Fin n → Bool, monoEvalQ m (flip a) = monoEvalQ m a := by
      intro a
      have hall_gen : ∀ (l : List (Fin n)), j₀ ∉ l → l.all (fun v => flip a v) = l.all a := by
        intro l hl
        induction l with
        | nil => rfl
        | cons v vs ihs =>
            have hv_ne : v ≠ j₀ := fun hv => hl (hv ▸ List.mem_cons_self)
            have ih' := ihs (fun hvs => hl (List.mem_cons_of_mem v hvs))
            simp only [List.all_cons]
            rw [show flip a v = a v by simp [flip, hv_ne], ih']
      have hall := hall_gen m.vars hj₀_nm
      simp only [monoEvalQ, Monomial.eval, hall]
      rfl
    have hchi : ∀ a : Fin n → Bool, kcnfChiEval U (flip a) = -kcnfChiEval U a := by
      intro a
      have hfl : flip a = kcnfVecXor a (fun j => decide (j = j₀)) := by
        funext j; by_cases hj : j = j₀ <;> simp [flip, kcnfVecXor, hj]
      dsimp only [kcnfChiEval]
      rw [hfl, f2Dot_xor_right, f2Dot_comm U (fun j => decide (j = j₀)), f2Dot_single, hj₀U]
      cases f2Dot U a <;> norm_num
    have hsum_eq : (∑ a : Fin n → Bool, monoEvalQ m a * kcnfChiEval U a) =
        ∑ a : Fin n → Bool, -(monoEvalQ m a * kcnfChiEval U a) := by
      calc ∑ a : Fin n → Bool, monoEvalQ m a * kcnfChiEval U a
          = ∑ a : Fin n → Bool, monoEvalQ m (flip a) * kcnfChiEval U (flip a) :=
            (Equiv.sum_comp (Function.Involutive.toPerm flip hflip_inv)
              (fun a => monoEvalQ m a * kcnfChiEval U a)).symm
        _ = ∑ a : Fin n → Bool, -(monoEvalQ m a * kcnfChiEval U a) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hmono, hchi]; ring
    rw [Finset.sum_neg_distrib] at hsum_eq
    linarith only [hsum_eq]
  have hsum_ts : ∀ ts : List (Monomial n × ℚ),
      (∀ mc ∈ ts, mc.2 ≠ 0 → mc.1.deg < kcnfVecWt U) →
      (∑ a : Fin n → Bool, ratSum ts (fun mc => mc.2 * monoEvalQ mc.1 a) * kcnfChiEval U a) = 0 := by
    intro ts
    induction ts with
    | nil => intro _; simp [ratSum_nil]
    | cons mc rest ih =>
        intro hts
        simp only [ratSum_cons, add_mul, Finset.sum_add_distrib]
        have hrest : (∑ a : Fin n → Bool,
            ratSum rest (fun mc' => mc'.2 * monoEvalQ mc'.1 a) * kcnfChiEval U a) = 0 :=
          ih fun mc' hmc' hnz => hts mc' (List.mem_cons_of_mem mc hmc') hnz
        rw [hrest, add_zero]
        by_cases h0 : mc.2 = 0
        · simp [h0]
        · have hdeg := hts mc List.mem_cons_self h0
          have hmul : (∑ a : Fin n → Bool, (mc.2 * monoEvalQ mc.1 a) * kcnfChiEval U a) =
              mc.2 * ∑ a : Fin n → Bool, monoEvalQ mc.1 a * kcnfChiEval U a := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
          rw [hmul, hterm_zero mc.1 hdeg, mul_zero]
  dsimp only [kcnfQHat]
  have hts : ∀ mc ∈ q.terms, mc.2 ≠ 0 → mc.1.deg < kcnfVecWt U := fun mc hmc hnz =>
    lt_of_le_of_lt ((qml_maxDeg_foldl_bound q.terms 0).2 mc hmc hnz) h
  have h0 : (∑ a : Fin n → Bool, q.evalQ a * kcnfChiEval U a) = 0 := by
    dsimp only [QMLPoly.evalQ]
    exact hsum_ts q.terms hts
  rw [h0, zero_div]

private theorem kcnfQHat_one {n : Nat} (U : Fin n → Bool) :
    kcnfQHat (QMLPoly.one n) U = if U = (fun _ => false) then 1 else 0 := by
  dsimp only [kcnfQHat]
  simp_rw [QMLPoly.evalQ_one, one_mul]
  have hswap : (∑ a : Fin n → Bool, kcnfChiEval U a) = ∑ a : Fin n → Bool, kcnfChiEval a U :=
    Finset.sum_congr rfl fun a _ => by simp [kcnfChiEval, f2Dot_comm U a]
  rw [hswap, sum_kcnfChiEval_eq U]
  by_cases hU : U = (fun _ => false)
  · have hpos : (2 ^ n : ℚ) ≠ 0 := by positivity
    simp [hU, div_self hpos]
  · simp [hU]

private noncomputable def kcnfGSChiExp {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (K : Nat) (U : Fin n → Bool) : ℚ :=
  if h : ∃ lam : Fin m → Bool, kcnfVecWt lam ≤ K ∧ kcnfColSum M lam = U then
    if f2Dot (Classical.choose h) b then -1 else 1
  else 0

private theorem kcnfGSChiExp_of_witness {m n r cNum cDen : Nat} {M : F2Matrix m n} (b : Fin m → Bool)
    (hbe : IsFracBoundaryExpander M r cNum cDen) (hc : 1 ≤ cNum) {K : Nat} (h2K : 2 * K ≤ r)
    {lam : Fin m → Bool} (hlam : kcnfVecWt lam ≤ K) :
    kcnfGSChiExp M b K (kcnfColSum M lam) = if f2Dot lam b then -1 else 1 := by
  classical
  dsimp only [kcnfGSChiExp]
  have hex : ∃ lam_1 : Fin m → Bool, kcnfVecWt lam_1 ≤ K ∧ kcnfColSum M lam_1 = kcnfColSum M lam :=
    ⟨lam, hlam, rfl⟩
  split
  · have hspec := Classical.choose_spec ‹_›
    have heq := frac_gs_cert_unique hbe hc h2K hspec.1 hlam hspec.2
    rw [heq]
  · exact absurd hex ‹_›

private def kcnfMonoHat {n : Nat} (m : Monomial n) (U : Fin n → Bool) : ℚ :=
  (∑ a : Fin n → Bool, monoEvalQ m a * kcnfChiEval U a) / (2 ^ n : ℚ)

private noncomputable def kcnfGSMu {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (K : Nat) (mon : Monomial n) : ℚ :=
  ∑ U : Fin n → Bool, kcnfMonoHat mon U * kcnfGSChiExp M b K U

private noncomputable def kcnfGSEval {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (K : Nat) (f : QMLPoly n) : ℚ :=
  ∑ U : Fin n → Bool, kcnfQHat f U * kcnfGSChiExp M b K U

private theorem kcnfQHat_eq_ratSum {n : Nat} (p : QMLPoly n) (U : Fin n → Bool) :
    kcnfQHat p U = ratSum p.terms (fun mc => mc.2 * kcnfMonoHat mc.1 U) := by
  dsimp only [kcnfQHat, kcnfMonoHat, QMLPoly.evalQ]
  have hts : ∀ ts : List (Monomial n × ℚ),
      (∑ a : Fin n → Bool, ratSum ts (fun mc => mc.2 * monoEvalQ mc.1 a) * kcnfChiEval U a) / (2 ^ n : ℚ) =
      ratSum ts (fun mc => mc.2 * ((∑ a : Fin n → Bool, monoEvalQ mc.1 a * kcnfChiEval U a) / (2 ^ n : ℚ))) := by
    intro ts
    induction ts with
    | nil => simp [ratSum_nil]
    | cons mc rest ih =>
        simp only [ratSum_cons, add_mul, Finset.sum_add_distrib, add_div, ih]
        congr 1
        have hmul : (∑ a : Fin n → Bool, mc.2 * monoEvalQ mc.1 a * kcnfChiEval U a) =
            mc.2 * ∑ a : Fin n → Bool, monoEvalQ mc.1 a * kcnfChiEval U a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [hmul, mul_div_assoc]
  exact hts p.terms

private theorem evalLinearQ_kcnfGSMu {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (K : Nat) (p : QMLPoly n) :
    evalLinearQ (kcnfGSMu M b K) p = kcnfGSEval M b K p := by
  dsimp only [evalLinearQ, kcnfGSEval]
  rw [Finset.sum_congr rfl fun U _ => by rw [kcnfQHat_eq_ratSum p U]]
  have hts : ∀ ts : List (Monomial n × ℚ),
      ratSum ts (fun mc => mc.2 * kcnfGSMu M b K mc.1) =
      ∑ U : Fin n → Bool, ratSum ts (fun mc => mc.2 * kcnfMonoHat mc.1 U) * kcnfGSChiExp M b K U := by
    intro ts
    induction ts with
    | nil => simp [ratSum_nil]
    | cons mc rest ih =>
        simp only [ratSum_cons, ih, add_mul, Finset.sum_add_distrib]
        congr 1
        dsimp only [kcnfGSMu]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U _ => by ring
  exact hts p.terms

private theorem kcnfGSEval_congr {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (K : Nat) {p q : QMLPoly n} (hpq : ∀ a : Assignment n, p.evalQ a = q.evalQ a) :
    kcnfGSEval M b K p = kcnfGSEval M b K q := by
  dsimp only [kcnfGSEval, kcnfQHat]
  refine Finset.sum_congr rfl fun U _ => ?_
  have hs : (∑ a : Fin n → Bool, p.evalQ a * kcnfChiEval U a) =
      ∑ a : Fin n → Bool, q.evalQ a * kcnfChiEval U a :=
    Finset.sum_congr rfl fun a _ => by rw [hpq a]
  rw [hs]

private theorem kcnfGSEval_one {m n r cNum cDen : Nat} {M : F2Matrix m n} (b : Fin m → Bool)
    (hbe : IsFracBoundaryExpander M r cNum cDen) (hc : 1 ≤ cNum) {K : Nat} (h2K : 2 * K ≤ r) :
    kcnfGSEval M b K (QMLPoly.one n) = 1 := by
  classical
  dsimp only [kcnfGSEval]
  have h0 : kcnfGSChiExp M b K (fun _ => false) = 1 := by
    have hlam : kcnfVecWt (fun _ : Fin m => false) ≤ K := by rw [kcnfVecWt_zero]; exact Nat.zero_le _
    have hcol : kcnfColSum M (fun _ : Fin m => false) = (fun _ : Fin n => false) := kcnfColSum_zero M
    have hdot : f2Dot (fun _ : Fin m => false) b = false := f2Dot_zero_left b
    rw [← hcol, kcnfGSChiExp_of_witness b hbe hc h2K hlam, hdot]
    simp
  have hterm : ∀ U : Fin n → Bool,
      kcnfQHat (QMLPoly.one n) U * kcnfGSChiExp M b K U =
        if U = (fun _ => false) then 1 else 0 := by
    intro U
    rw [kcnfQHat_one]
    by_cases hU : U = (fun _ => false)
    · subst hU; simp [h0]
    · simp [hU]
  rw [Finset.sum_congr rfl fun U _ => hterm U, Finset.sum_ite_eq']
  simp

private theorem kcnfGSEval_add {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool) (K : Nat)
    (p q : QMLPoly n) :
    kcnfGSEval M b K (p.add q) = kcnfGSEval M b K p + kcnfGSEval M b K q := by
  dsimp only [kcnfGSEval, kcnfQHat]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U _ => ?_
  have hsum : (∑ a : Fin n → Bool, (p.add q).evalQ a * kcnfChiEval U a) =
      (∑ a : Fin n → Bool, p.evalQ a * kcnfChiEval U a) +
      (∑ a : Fin n → Bool, q.evalQ a * kcnfChiEval U a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [QMLPoly.evalQ_add]
    ring
  rw [hsum, add_div, add_mul]

private theorem kcnfGSEval_scale {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool) (K : Nat)
    (c : ℚ) (p : QMLPoly n) :
    kcnfGSEval M b K (QMLPoly.scale c p) = c * kcnfGSEval M b K p := by
  dsimp only [kcnfGSEval, kcnfQHat]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  have hsum : (∑ a : Fin n → Bool, (QMLPoly.scale c p).evalQ a * kcnfChiEval U a) =
      c * ∑ a : Fin n → Bool, p.evalQ a * kcnfChiEval U a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [QMLPoly.evalQ_scale]
    ring
  rw [hsum, mul_div_assoc]
  ring

private theorem frac_gs_sq_nonneg {m n r cNum cDen : Nat} {M : F2Matrix m n} (b : Fin m → Bool)
    (hbe : IsFracBoundaryExpander M r cNum cDen) (hc : 1 ≤ cNum) {K : Nat} (h2K : 2 * K ≤ r)
    (q : QMLPoly n) (hqdeg : cDen * (2 * q.maxDeg) ≤ cNum * K) :
    0 ≤ kcnfGSEval M b K (q.mul q) := by
  classical
  have hexp : kcnfGSEval M b K (q.mul q) =
      ∑ U : Fin n → Bool, ∑ V : Fin n → Bool,
        kcnfQHat q U * kcnfQHat q V * kcnfGSChiExp M b K (kcnfVecXor U V) := by
    dsimp only [kcnfGSEval]
    simp_rw [kcnfQHat_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    let shift : (Fin n → Bool) → (Fin n → Bool) := fun W => kcnfVecXor U W
    have hshift_inv : Function.Involutive shift := fun W => by
      funext j; dsimp only [shift, kcnfVecXor]; cases U j <;> cases W j <;> rfl
    have hstep : (∑ W : Fin n → Bool, kcnfQHat q U * kcnfQHat q (shift W) * kcnfGSChiExp M b K W) =
        ∑ V : Fin n → Bool, kcnfQHat q U * kcnfQHat q (shift (shift V)) * kcnfGSChiExp M b K (shift V) :=
      (Equiv.sum_comp (Function.Involutive.toPerm shift hshift_inv)
        (fun W => kcnfQHat q U * kcnfQHat q (shift W) * kcnfGSChiExp M b K W)).symm
    rw [hstep]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [hshift_inv V]
  let S_sub := {U : Fin n → Bool // kcnfVecWt U ≤ q.maxDeg}
  let rel : S_sub → S_sub → Prop := fun x y =>
    ∃ lam : Fin m → Bool, kcnfVecWt lam ≤ K ∧ kcnfColSum M lam = kcnfVecXor x.1 y.1
  have hrel_refl : ∀ x : S_sub, rel x x := fun x =>
    ⟨fun _ => false, by rw [kcnfVecWt_zero]; exact Nat.zero_le _, by rw [kcnfColSum_zero, kcnfVecXor_self]⟩
  have hrel_symm : ∀ {x y : S_sub}, rel x y → rel y x := fun ⟨lam, hwt, hcol⟩ =>
    ⟨lam, hwt, by rw [hcol, kcnfVecXor_comm]⟩
  have hrel_trans : ∀ {x y z : S_sub}, rel x y → rel y z → rel x z := by
    intro x y z ⟨l1, hw1, hc1⟩ ⟨l2, hw2, hc2⟩
    refine ⟨kcnfVecXor l1 l2, ?_, ?_⟩
    · have hw12_r : kcnfVecWt (kcnfVecXor l1 l2) ≤ r := le_trans (kcnfVecWt_xor_le l1 l2) (by omega)
      have hcol12 : kcnfColSum M (kcnfVecXor l1 l2) = kcnfVecXor x.1 z.1 := by
        rw [kcnfColSum_xor, hc1, hc2]
        funext j; dsimp only [kcnfVecXor]; cases x.1 j <;> cases y.1 j <;> cases z.1 j <;> rfl
      have hbd := frac_colSum_wt_lb hbe hw12_r
      rw [hcol12] at hbd
      have hwxz : kcnfVecWt (kcnfVecXor x.1 z.1) ≤ 2 * q.maxDeg := by
        have := kcnfVecWt_xor_le x.1 z.1
        have hx := x.2
        have hz := z.2
        omega
      have hmul : cNum * kcnfVecWt (kcnfVecXor l1 l2) ≤ cNum * K :=
        le_trans hbd (le_trans (Nat.mul_le_mul_left cDen hwxz) hqdeg)
      exact Nat.le_of_mul_le_mul_left hmul hc
    · rw [kcnfColSum_xor, hc1, hc2]
      funext j; dsimp only [kcnfVecXor]; cases x.1 j <;> cases y.1 j <;> cases z.1 j <;> rfl
  let s : Setoid S_sub := ⟨rel, ⟨hrel_refl, hrel_symm, hrel_trans⟩⟩
  let g : S_sub → Quotient s := Quotient.mk s
  let sign : S_sub → ℚ := fun x => kcnfGSChiExp M b K (kcnfVecXor (Quotient.out (g x)).1 x.1)
  have hsub_sum : (∑ U : Fin n → Bool, ∑ V : Fin n → Bool,
        kcnfQHat q U * kcnfQHat q V * kcnfGSChiExp M b K (kcnfVecXor U V)) =
      ∑ x : S_sub, ∑ y : S_sub,
        kcnfQHat q x.1 * kcnfQHat q y.1 * kcnfGSChiExp M b K (kcnfVecXor x.1 y.1) := by
    let S_fin : Finset (Fin n → Bool) := Finset.univ.filter fun U => kcnfVecWt U ≤ q.maxDeg
    have hmemS : ∀ U : Fin n → Bool, U ∈ S_fin ↔ kcnfVecWt U ≤ q.maxDeg := by simp [S_fin]
    have hV_sub : ∀ U : Fin n → Bool,
        (∑ V : Fin n → Bool, kcnfQHat q U * kcnfQHat q V * kcnfGSChiExp M b K (kcnfVecXor U V)) =
        ∑ y : S_sub, kcnfQHat q U * kcnfQHat q y.1 * kcnfGSChiExp M b K (kcnfVecXor U y.1) := by
      intro U
      rw [← Finset.sum_subtype S_fin hmemS
        (fun V => kcnfQHat q U * kcnfQHat q V * kcnfGSChiExp M b K (kcnfVecXor U V))]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun V _ => ?_
      by_cases hV : kcnfVecWt V ≤ q.maxDeg
      · simp [hV]
      · have hq0 : kcnfQHat q V = 0 := kcnfQHat_eq_zero_of_maxDeg_lt q V (Nat.lt_of_not_ge hV)
        simp [hV, hq0]
    have hU_sub2 : (∑ U : Fin n → Bool, ∑ y : S_sub,
          kcnfQHat q U * kcnfQHat q y.1 * kcnfGSChiExp M b K (kcnfVecXor U y.1)) =
        ∑ x : S_sub, ∑ y : S_sub,
          kcnfQHat q x.1 * kcnfQHat q y.1 * kcnfGSChiExp M b K (kcnfVecXor x.1 y.1) := by
      rw [← Finset.sum_subtype S_fin hmemS
        (fun U => ∑ y : S_sub, kcnfQHat q U * kcnfQHat q y.1 * kcnfGSChiExp M b K (kcnfVecXor U y.1))]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases hU : kcnfVecWt U ≤ q.maxDeg
      · simp [hU]
      · have hq0 : kcnfQHat q U = 0 := kcnfQHat_eq_zero_of_maxDeg_lt q U (Nat.lt_of_not_ge hU)
        simp [hU, hq0]
    calc (∑ U : Fin n → Bool, ∑ V : Fin n → Bool,
            kcnfQHat q U * kcnfQHat q V * kcnfGSChiExp M b K (kcnfVecXor U V))
        = ∑ U : Fin n → Bool, ∑ y : S_sub,
            kcnfQHat q U * kcnfQHat q y.1 * kcnfGSChiExp M b K (kcnfVecXor U y.1) :=
          Finset.sum_congr rfl fun U _ => hV_sub U
      _ = ∑ x : S_sub, ∑ y : S_sub,
            kcnfQHat q x.1 * kcnfQHat q y.1 * kcnfGSChiExp M b K (kcnfVecXor x.1 y.1) := hU_sub2
  have hxy_eq : ∀ x y : S_sub,
      kcnfQHat q x.1 * kcnfQHat q y.1 * kcnfGSChiExp M b K (kcnfVecXor x.1 y.1) =
        if g x = g y then (kcnfQHat q x.1 * sign x) * (kcnfQHat q y.1 * sign y) else 0 := by
    intro x y
    by_cases hxy : g x = g y
    · simp only [hxy, ite_true]
      have hox : rel (Quotient.out (g x)) x := Quotient.exact (Quotient.out_eq (g x))
      have hoy : rel (Quotient.out (g y)) y := Quotient.exact (Quotient.out_eq (g y))
      obtain ⟨lx, hwx, hcx⟩ := hox
      obtain ⟨ly, hwy, hcy⟩ := hoy
      have hout : (Quotient.out (g x)).1 = (Quotient.out (g y)).1 := by rw [hxy]
      have hlxy_wt_r : kcnfVecWt (kcnfVecXor lx ly) ≤ r := le_trans (kcnfVecWt_xor_le lx ly) (by omega)
      have hlxy_col : kcnfColSum M (kcnfVecXor lx ly) = kcnfVecXor x.1 y.1 := by
        rw [kcnfColSum_xor, hcx, hcy, hout]
        funext j; dsimp only [kcnfVecXor]; cases (Quotient.out (g y)).1 j <;> cases x.1 j <;> cases y.1 j <;> rfl
      have hbd := frac_colSum_wt_lb hbe hlxy_wt_r
      rw [hlxy_col] at hbd
      have hwxy_deg : kcnfVecWt (kcnfVecXor x.1 y.1) ≤ 2 * q.maxDeg := by
        have := kcnfVecWt_xor_le x.1 y.1
        have hx := x.2
        have hy := y.2
        omega
      have hlxy_wt : kcnfVecWt (kcnfVecXor lx ly) ≤ K :=
        Nat.le_of_mul_le_mul_left (le_trans hbd (le_trans (Nat.mul_le_mul_left cDen hwxy_deg) hqdeg)) hc
      have hsx : sign x = if f2Dot lx b then -1 else 1 := by
        dsimp only [sign]; rw [← hcx]; exact kcnfGSChiExp_of_witness b hbe hc h2K hwx
      have hsy : sign y = if f2Dot ly b then -1 else 1 := by
        dsimp only [sign]; rw [← hcy]; exact kcnfGSChiExp_of_witness b hbe hc h2K hwy
      have hsxy : kcnfGSChiExp M b K (kcnfVecXor x.1 y.1) = if f2Dot (kcnfVecXor lx ly) b then -1 else 1 := by
        rw [← hlxy_col]; exact kcnfGSChiExp_of_witness b hbe hc h2K hlxy_wt
      have hsign_prod : sign x * sign y = kcnfGSChiExp M b K (kcnfVecXor x.1 y.1) := by
        rw [hsx, hsy, hsxy, f2Dot_xor_left]
        cases f2Dot lx b <;> cases f2Dot ly b <;> norm_num
      rw [← hsign_prod]; ring
    · simp only [hxy, ite_false]
      have hnrel : ¬ rel x y := fun h => hxy (Quotient.sound h)
      have h0 : kcnfGSChiExp M b K (kcnfVecXor x.1 y.1) = 0 := by
        dsimp only [kcnfGSChiExp]
        split
        · exact absurd ‹_› hnrel
        · rfl
      rw [h0, mul_zero]
  have hfib : (∑ x : S_sub, ∑ y : S_sub,
        if g x = g y then (kcnfQHat q x.1 * sign x) * (kcnfQHat q y.1 * sign y) else 0) =
      ∑ c : Quotient s, (∑ x ∈ Finset.univ.filter (fun x : S_sub => g x = c), kcnfQHat q x.1 * sign x) ^ 2 := by
    have hsplit : ∀ fn : S_sub → ℚ, (∑ x : S_sub, fn x) =
        ∑ c : Quotient s, ∑ x ∈ Finset.univ.filter (fun x : S_sub => g x = c), fn x := by
      intro fn
      calc ∑ x : S_sub, fn x
          = ∑ x : S_sub, ∑ c : Quotient s, (if c = g x then fn x else 0) :=
            Finset.sum_congr rfl fun x _ => by
              simp [Finset.sum_ite_eq']
        _ = ∑ c : Quotient s, ∑ x : S_sub, (if c = g x then fn x else 0) := Finset.sum_comm
        _ = ∑ c : Quotient s, ∑ x : S_sub, (if g x = c then fn x else 0) :=
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => by
              by_cases hcx : c = g x
              · simp only [hcx, ite_true]
              · have hxc : g x ≠ c := fun h => hcx h.symm
                simp only [hcx, hxc, ite_false]
        _ = ∑ c : Quotient s, ∑ x ∈ Finset.univ.filter (fun x : S_sub => g x = c), fn x :=
            Finset.sum_congr rfl fun c _ => (Finset.sum_filter _ fn).symm
    rw [hsplit (fun x => ∑ y : S_sub, if g x = g y then (kcnfQHat q x.1 * sign x) * (kcnfQHat q y.1 * sign y) else 0)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxc : g x = c := (Finset.mem_filter.mp hx).2
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hyc : g y = c
    · have hxy : g x = g y := by rw [hxc, hyc]
      simp [hyc, hxy]
    · have hxy : g x ≠ g y := by rw [hxc]; exact fun h => hyc h.symm
      simp [hyc, hxy]
  rw [hexp, hsub_sum, Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hxy_eq x y, hfib]
  exact Finset.sum_nonneg fun c _ => sq_nonneg _

private theorem kcnfXorList_filter_eq_foldl {n : Nat} (a : Assignment n) (p : Fin n → Bool) :
    ∀ l : List (Fin n),
      kcnfXorList a (l.filter p) = l.foldl (fun acc j => xor acc (p j && a j)) false := by
  intro l
  induction l with
  | nil => rfl
  | cons j rest ih =>
      simp only [List.filter_cons, List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_kcnf (fun x => p x && a x) rest (p j && a j), ← ih]
      cases hp : p j <;> simp [kcnfXorList, hp]

private theorem kcnfXorList_rowSupport_eq_f2Dot {m n : Nat} (M : F2Matrix m n) (i₀ : Fin m)
    (a : Assignment n) :
    kcnfXorList a (rowSupport M i₀) = f2Dot (fun j => M i₀ j) a := by
  dsimp only [rowSupport, f2Dot]
  exact kcnfXorList_filter_eq_foldl a (fun j => M i₀ j) (List.finRange n)

private def kcnfLitQ {n : Nat} (v : Fin n) (val : Bool) : QMLPoly n :=
  QMLPoly.ofLit ⟨v, val⟩

private theorem kcnfLitQ_maxDeg_le {n : Nat} (v : Fin n) (val : Bool) :
    (kcnfLitQ v val).maxDeg ≤ 1 :=
  QMLPoly.maxDeg_ofLit_le ⟨v, val⟩

private theorem kcnfLitQ_eval {n : Nat} (v : Fin n) (val : Bool) (a : Assignment n) :
    (kcnfLitQ v val).evalQ a = if a v = val then 1 else 0 := by
  dsimp only [kcnfLitQ, QMLPoly.ofLit]
  rw [QMLPoly.evalQ_ofMLPoly, litPoly_eval]
  cases val <;> cases ha : a v <;> simp [Lit.eval, ha]

private def kcnfChiVar {n : Nat} (v : Fin n) : QMLPoly n :=
  (QMLPoly.one n).add (QMLPoly.scale (-2 : ℚ) (kcnfLitQ v true))

private theorem kcnfChiVar_maxDeg_le {n : Nat} (v : Fin n) : (kcnfChiVar v).maxDeg ≤ 1 := by
  dsimp only [kcnfChiVar]
  have h1 : (QMLPoly.one n).maxDeg = 0 := QMLPoly.maxDeg_one
  have h2 := QMLPoly.maxDeg_scale_le (-2 : ℚ) (kcnfLitQ v true)
  have h3 := kcnfLitQ_maxDeg_le v true
  have h4 := QMLPoly.maxDeg_add_le (QMLPoly.one n) (QMLPoly.scale (-2 : ℚ) (kcnfLitQ v true))
  omega

private theorem kcnfChiVar_eval {n : Nat} (v : Fin n) (a : Assignment n) :
    (kcnfChiVar v).evalQ a = if a v then -1 else 1 := by
  dsimp only [kcnfChiVar]
  rw [QMLPoly.evalQ_add, QMLPoly.evalQ_one, QMLPoly.evalQ_scale, kcnfLitQ_eval]
  cases a v <;> norm_num

private def kcnfChiList {n : Nat} : List (Fin n) → QMLPoly n
  | [] => QMLPoly.one n
  | v :: vs => (kcnfChiVar v).mul (kcnfChiList vs)

private theorem kcnfChiList_maxDeg_le {n : Nat} :
    ∀ vs : List (Fin n), (kcnfChiList vs).maxDeg ≤ vs.length
  | [] => by simp [kcnfChiList, QMLPoly.maxDeg_one]
  | v :: vs => by
      dsimp only [kcnfChiList, List.length_cons]
      have hmul := QMLPoly.maxDeg_mul_le (kcnfChiVar v) (kcnfChiList vs)
      have hv := kcnfChiVar_maxDeg_le v
      have ih := kcnfChiList_maxDeg_le vs
      omega

private theorem kcnfChiList_eval {n : Nat} :
    ∀ (vs : List (Fin n)) (a : Assignment n),
      (kcnfChiList vs).evalQ a = if kcnfXorList a vs then -1 else 1
  | [], _ => by simp [kcnfChiList, QMLPoly.evalQ_one, kcnfXorList]
  | v :: vs, a => by
      dsimp only [kcnfChiList, kcnfXorList]
      rw [QMLPoly.evalQ_mul, kcnfChiVar_eval, kcnfChiList_eval vs a]
      have hsign : ∀ b₁ b₂ : Bool,
          ((if b₁ = true then (-1 : ℚ) else 1) * if b₂ = true then -1 else 1) =
            if (b₁ ^^ b₂) = true then -1 else 1 := fun b₁ b₂ => by
        cases b₁ <;> cases b₂ <;> norm_num
      exact hsign (a v) (kcnfXorList a vs)

private def kcnfChiRow {m n : Nat} (M : F2Matrix m n) (i₀ : Fin m) : QMLPoly n :=
  kcnfChiList (rowSupport M i₀)

private theorem kcnfChiRow_maxDeg_le {m n k : Nat} {M : F2Matrix m n} (hwt : HasBoundedRowWeight M k)
    (i₀ : Fin m) : (kcnfChiRow M i₀).maxDeg ≤ k :=
  le_trans (kcnfChiList_maxDeg_le (rowSupport M i₀)) (hwt i₀)

private theorem kcnfChiRow_eval {m n : Nat} (M : F2Matrix m n) (i₀ : Fin m) (a : Assignment n) :
    (kcnfChiRow M i₀).evalQ a = kcnfChiEval (kcnfColSum M (fun i => decide (i = i₀))) a := by
  dsimp only [kcnfChiRow, kcnfChiEval]
  rw [kcnfChiList_eval, kcnfXorList_rowSupport_eq_f2Dot, kcnfColSum_single]

private theorem kcnfQHat_mul_chiRow {m n : Nat} (M : F2Matrix m n) (i₀ : Fin m)
    (p : QMLPoly n) (U : Fin n → Bool) :
    kcnfQHat (p.mul (kcnfChiRow M i₀)) U =
      kcnfQHat p (kcnfVecXor U (kcnfColSum M (fun i => decide (i = i₀)))) := by
  dsimp only [kcnfQHat]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [QMLPoly.evalQ_mul, kcnfChiRow_eval, mul_assoc, kcnfChiEval_xor_left, kcnfVecXor_comm]

private theorem kcnfGSEval_mul_chiRow {m n k r cNum cDen : Nat} {M : F2Matrix m n}
    (b : Fin m → Bool) (hbe : IsFracBoundaryExpander M r cNum cDen) (hc : 1 ≤ cNum)
    (hwt : HasBoundedRowWeight M k) {K : Nat} (hK1 : 1 ≤ K) (h2K : 2 * K ≤ r)
    (i₀ : Fin m) (p : QMLPoly n) (hp : cDen * (p.maxDeg + k) ≤ cNum * K) :
    kcnfGSEval M b K (p.mul (kcnfChiRow M i₀)) =
      (if b i₀ then -1 else 1) * kcnfGSEval M b K p := by
  classical
  let e₀ : Fin n → Bool := kcnfColSum M (fun i => decide (i = i₀))
  let s₀ : ℚ := if b i₀ then -1 else 1
  have he₀_wt : kcnfVecWt e₀ ≤ k := by
    dsimp only [e₀]; rw [kcnfColSum_single]; exact kcnfVecWt_colRow_le hwt i₀
  have hshift : kcnfGSEval M b K (p.mul (kcnfChiRow M i₀)) =
      ∑ V : Fin n → Bool, kcnfQHat p V * kcnfGSChiExp M b K (kcnfVecXor V e₀) := by
    dsimp only [kcnfGSEval]
    simp_rw [kcnfQHat_mul_chiRow]
    let sh : (Fin n → Bool) → (Fin n → Bool) := fun U => kcnfVecXor U e₀
    have hsh_inv : Function.Involutive sh := fun U => by
      funext j; dsimp only [sh, kcnfVecXor]; cases U j <;> cases e₀ j <;> rfl
    calc (∑ U : Fin n → Bool, kcnfQHat p (sh U) * kcnfGSChiExp M b K U)
        = ∑ V : Fin n → Bool, kcnfQHat p (sh (sh V)) * kcnfGSChiExp M b K (sh V) :=
          (Equiv.sum_comp (Function.Involutive.toPerm sh hsh_inv)
            (fun U => kcnfQHat p (sh U) * kcnfGSChiExp M b K U)).symm
      _ = ∑ V : Fin n → Bool, kcnfQHat p V * kcnfGSChiExp M b K (kcnfVecXor V e₀) := by
          refine Finset.sum_congr rfl fun V _ => ?_; rw [hsh_inv V]
  rw [hshift]
  dsimp only [kcnfGSEval]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  by_cases hV : kcnfVecWt V ≤ p.maxDeg
  · by_cases hex : ∃ lam : Fin m → Bool, kcnfVecWt lam ≤ K ∧ kcnfColSum M lam = V
    · obtain ⟨lam, hlam_wt, hlam_col⟩ := hex
      let lam' : Fin m → Bool := kcnfVecXor lam (fun i => decide (i = i₀))
      have hlam'_col : kcnfColSum M lam' = kcnfVecXor V e₀ := by
        dsimp only [lam', e₀]; rw [kcnfColSum_xor, hlam_col]
      have hlam'_wt_r : kcnfVecWt lam' ≤ r := by
        calc kcnfVecWt lam' ≤ kcnfVecWt lam + kcnfVecWt (fun i => decide (i = i₀)) :=
              kcnfVecWt_xor_le lam (fun i => decide (i = i₀))
          _ ≤ K + 1 := Nat.add_le_add hlam_wt (kcnfVecWt_single_le i₀)
          _ ≤ r := by omega
      have hbd := frac_colSum_wt_lb hbe hlam'_wt_r
      rw [hlam'_col] at hbd
      have hve_wt : kcnfVecWt (kcnfVecXor V e₀) ≤ p.maxDeg + k :=
        le_trans (kcnfVecWt_xor_le V e₀) (by omega)
      have hlam'_wt : kcnfVecWt lam' ≤ K :=
        Nat.le_of_mul_le_mul_left (le_trans hbd (le_trans (Nat.mul_le_mul_left cDen hve_wt) hp)) hc
      have hchiV : kcnfGSChiExp M b K V = if f2Dot lam b then -1 else 1 := by
        rw [← hlam_col]; exact kcnfGSChiExp_of_witness b hbe hc h2K hlam_wt
      have hchiVe : kcnfGSChiExp M b K (kcnfVecXor V e₀) = if f2Dot lam' b then -1 else 1 := by
        rw [← hlam'_col]; exact kcnfGSChiExp_of_witness b hbe hc h2K hlam'_wt
      rw [hchiV, hchiVe]
      have hdot : f2Dot lam' b = xor (f2Dot lam b) (b i₀) := by
        dsimp only [lam']; rw [f2Dot_xor_left, f2Dot_single]
      rw [hdot]
      have hsigns : (if xor (f2Dot lam b) (b i₀) then (-1 : ℚ) else 1) =
          (if b i₀ then -1 else 1) * (if f2Dot lam b then -1 else 1) := by
        cases f2Dot lam b <;> cases b i₀ <;> norm_num
      rw [hsigns]; ring
    · have hex' : ¬ ∃ lam' : Fin m → Bool, kcnfVecWt lam' ≤ K ∧ kcnfColSum M lam' = kcnfVecXor V e₀ := by
        intro ⟨lam', hlam'_wt, hlam'_col⟩
        apply hex
        let lam : Fin m → Bool := kcnfVecXor lam' (fun i => decide (i = i₀))
        refine ⟨lam, ?_, ?_⟩
        · have hlam_wt_r : kcnfVecWt lam ≤ r := by
            calc kcnfVecWt lam ≤ kcnfVecWt lam' + kcnfVecWt (fun i => decide (i = i₀)) :=
                  kcnfVecWt_xor_le lam' (fun i => decide (i = i₀))
              _ ≤ K + 1 := Nat.add_le_add hlam'_wt (kcnfVecWt_single_le i₀)
              _ ≤ r := by omega
          have hlam_col : kcnfColSum M lam = V := by
            dsimp only [lam]; rw [kcnfColSum_xor, hlam'_col]
            funext j; dsimp only [kcnfVecXor, e₀]; cases V j <;> cases kcnfColSum M (fun i => decide (i = i₀)) j <;> rfl
          have hbd := frac_colSum_wt_lb hbe hlam_wt_r
          rw [hlam_col] at hbd
          have hpV : cDen * kcnfVecWt V ≤ cNum * K :=
            le_trans (Nat.mul_le_mul_left cDen (Nat.le_trans hV (Nat.le_add_right _ _))) hp
          exact Nat.le_of_mul_le_mul_left (le_trans hbd hpV) hc
        · dsimp only [lam]; rw [kcnfColSum_xor, hlam'_col]
          funext j; dsimp only [kcnfVecXor, e₀]; cases V j <;> cases kcnfColSum M (fun i => decide (i = i₀)) j <;> rfl
      have h0V : kcnfGSChiExp M b K V = 0 := by
        dsimp only [kcnfGSChiExp]; split
        · exact absurd ‹_› hex
        · rfl
      have h0Ve : kcnfGSChiExp M b K (kcnfVecXor V e₀) = 0 := by
        dsimp only [kcnfGSChiExp]; split
        · exact absurd ‹_› hex'
        · rfl
      rw [h0V, h0Ve]; ring
  · have hq0 : kcnfQHat p V = 0 := kcnfQHat_eq_zero_of_maxDeg_lt p V (Nat.lt_of_not_ge hV)
    rw [hq0]; ring

private def kcnfIndPoly {n : Nat} : List (Fin n) → Assignment n → QMLPoly n
  | [], _ => QMLPoly.one n
  | v :: vs, β => (kcnfLitQ v (β v)).mul (kcnfIndPoly vs β)

private theorem kcnfIndPoly_maxDeg_le {n : Nat} :
    ∀ (S : List (Fin n)) (β : Assignment n), (kcnfIndPoly S β).maxDeg ≤ S.length
  | [], _ => by simp [kcnfIndPoly, QMLPoly.maxDeg_one]
  | v :: vs, β => by
      dsimp only [kcnfIndPoly, List.length_cons]
      have hmul := QMLPoly.maxDeg_mul_le (kcnfLitQ v (β v)) (kcnfIndPoly vs β)
      have hv := kcnfLitQ_maxDeg_le v (β v)
      have ih := kcnfIndPoly_maxDeg_le vs β
      omega

private theorem kcnfIndPoly_eval {n : Nat} :
    ∀ (S : List (Fin n)) (β a : Assignment n),
      (kcnfIndPoly S β).evalQ a = if S.all (fun v => decide (a v = β v)) then 1 else 0
  | [], _, _ => by simp [kcnfIndPoly, QMLPoly.evalQ_one]
  | v :: vs, β, a => by
      dsimp only [kcnfIndPoly, List.all_cons]
      rw [QMLPoly.evalQ_mul, kcnfLitQ_eval, kcnfIndPoly_eval vs β a]
      by_cases hv : a v = β v <;> by_cases hvs : vs.all (fun w => decide (a w = β w)) = true <;>
        simp [hv, hvs]

private def kcnfIndList {n : Nat} : List (Fin n) → List (Assignment n)
  | [] => [fun _ => false]
  | v :: vs =>
      (kcnfIndList vs).map (fun β w => if w = v then true else β w) ++
      (kcnfIndList vs).map (fun β w => if w = v then false else β w)

private def kcnfPolyFromList {n : Nat} : List (ℚ × QMLPoly n) → QMLPoly n
  | [] => QMLPoly.zero n
  | cp :: rest => (QMLPoly.scale cp.1 cp.2).add (kcnfPolyFromList rest)

private theorem kcnfPolyFromList_evalQ {n : Nat} :
    ∀ (ts : List (ℚ × QMLPoly n)) (a : Assignment n),
      (kcnfPolyFromList ts).evalQ a = ratSum ts (fun cp => cp.1 * cp.2.evalQ a)
  | [], _ => by simp [kcnfPolyFromList, QMLPoly.evalQ_zero, ratSum_nil]
  | cp :: rest, a => by
      dsimp only [kcnfPolyFromList]
      rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, kcnfPolyFromList_evalQ rest a, ratSum_cons]

private theorem kcnfGSEval_polyFromList {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool) (K : Nat) :
    ∀ ts : List (ℚ × QMLPoly n),
      kcnfGSEval M b K (kcnfPolyFromList ts) = ratSum ts (fun cp => cp.1 * kcnfGSEval M b K cp.2)
  | [] => by
      dsimp only [kcnfPolyFromList, ratSum_nil, kcnfGSEval, kcnfQHat]
      simp [QMLPoly.evalQ_zero]
  | cp :: rest => by
      dsimp only [kcnfPolyFromList]
      rw [kcnfGSEval_add, kcnfGSEval_scale, kcnfGSEval_polyFromList M b K rest, ratSum_cons]

private theorem ratSum_indList_eq {n : Nat} : ∀ (S : List (Fin n)), S.Nodup →
    ∀ (fn : Assignment n → ℚ),
      (∀ a₁ a₂ : Assignment n, (∀ v ∈ S, a₁ v = a₂ v) → fn a₁ = fn a₂) →
      ∀ a : Assignment n,
        ratSum (kcnfIndList S) (fun β => fn β * (kcnfIndPoly S β).evalQ a) = fn a
  | [], _, fn, hfn, a => by
      dsimp only [kcnfIndList]
      rw [ratSum_cons, ratSum_nil, add_zero, kcnfIndPoly_eval]
      simp only [List.all_nil, ite_true, mul_one]
      exact hfn (fun _ => false) a (fun _ h => by cases h)
  | v :: vs, hnd, fn, hfn, a => by
      rw [List.nodup_cons] at hnd
      dsimp only [kcnfIndList]
      rw [ratSum_append]
      let updT : Assignment n → Assignment n := fun β w => if w = v then true else β w
      let updF : Assignment n → Assignment n := fun β w => if w = v then false else β w
      have hmapT : ratSum ((kcnfIndList vs).map updT) (fun β => fn β * (kcnfIndPoly (v :: vs) β).evalQ a) =
          if a v = true then ratSum (kcnfIndList vs) (fun β => fn (updT β) * (kcnfIndPoly vs β).evalQ a)
          else 0 := by
        rw [ratSum_map]
        have hterm : ∀ β : Assignment n,
            fn (updT β) * (kcnfIndPoly (v :: vs) (updT β)).evalQ a =
              if a v = true then fn (updT β) * (kcnfIndPoly vs β).evalQ a else 0 := by
          intro β
          dsimp only [kcnfIndPoly]
          rw [QMLPoly.evalQ_mul, kcnfLitQ_eval]
          have hvt : updT β v = true := by simp [updT]
          have hind : (kcnfIndPoly vs (updT β)).evalQ a = (kcnfIndPoly vs β).evalQ a := by
            rw [kcnfIndPoly_eval, kcnfIndPoly_eval]
            have hcongr : ∀ w ∈ vs, updT β w = β w := fun w hw => by
              have hne : w ≠ v := fun he => hnd.1 (he ▸ hw)
              simp [updT, hne]
            have hall2 : vs.all (fun w => decide (a w = updT β w)) =
                vs.all (fun w => decide (a w = β w)) := by
              clear * - hcongr
              induction vs with
              | nil => rfl
              | cons u us ihs =>
                  simp only [List.all_cons]
                  rw [hcongr u List.mem_cons_self, ihs fun x hx => hcongr x (List.mem_cons_of_mem u hx)]
            rw [hall2]
          rw [hvt, hind]
          by_cases hav : a v = true <;> simp [hav]
        have hsub : ∀ l : List (Assignment n),
            ratSum l (fun β => fn (updT β) * (kcnfIndPoly (v :: vs) (updT β)).evalQ a) =
              if a v = true then ratSum l (fun β => fn (updT β) * (kcnfIndPoly vs β).evalQ a) else 0 := by
          intro l
          induction l with
          | nil => by_cases hav : a v = true <;> simp [hav, ratSum_nil]
          | cons b bs ihb =>
              rw [ratSum_cons, hterm b, ihb]
              by_cases hav : a v = true
              · simp [hav, ratSum_cons]
              · simp [hav]
        exact hsub (kcnfIndList vs)
      have hmapF : ratSum ((kcnfIndList vs).map updF) (fun β => fn β * (kcnfIndPoly (v :: vs) β).evalQ a) =
          if a v = false then ratSum (kcnfIndList vs) (fun β => fn (updF β) * (kcnfIndPoly vs β).evalQ a)
          else 0 := by
        rw [ratSum_map]
        have hterm : ∀ β : Assignment n,
            fn (updF β) * (kcnfIndPoly (v :: vs) (updF β)).evalQ a =
              if a v = false then fn (updF β) * (kcnfIndPoly vs β).evalQ a else 0 := by
          intro β
          dsimp only [kcnfIndPoly]
          rw [QMLPoly.evalQ_mul, kcnfLitQ_eval]
          have hvf : updF β v = false := by simp [updF]
          have hcongr : ∀ w ∈ vs, updF β w = β w := fun w hw => by
            have hne : w ≠ v := fun he => hnd.1 (he ▸ hw)
            simp [updF, hne]
          have hind : (kcnfIndPoly vs (updF β)).evalQ a = (kcnfIndPoly vs β).evalQ a := by
            rw [kcnfIndPoly_eval, kcnfIndPoly_eval]
            have hall2 : vs.all (fun w => decide (a w = updF β w)) =
                vs.all (fun w => decide (a w = β w)) := by
              clear * - hcongr
              induction vs with
              | nil => rfl
              | cons u us ihs =>
                  simp only [List.all_cons]
                  rw [hcongr u List.mem_cons_self, ihs fun x hx => hcongr x (List.mem_cons_of_mem u hx)]
            rw [hall2]
          rw [hvf, hind]
          by_cases hav : a v = false <;> simp [hav]
        have hsub : ∀ l : List (Assignment n),
            ratSum l (fun β => fn (updF β) * (kcnfIndPoly (v :: vs) (updF β)).evalQ a) =
              if a v = false then ratSum l (fun β => fn (updF β) * (kcnfIndPoly vs β).evalQ a) else 0 := by
          intro l
          induction l with
          | nil => by_cases hav : a v = false <;> simp [hav, ratSum_nil]
          | cons b bs ihb =>
              rw [ratSum_cons, hterm b, ihb]
              by_cases hav : a v = false
              · simp [hav, ratSum_cons]
              · simp [hav]
        exact hsub (kcnfIndList vs)
      rw [hmapT, hmapF]
      have hfnT : ∀ a₁ a₂ : Assignment n, (∀ w ∈ vs, a₁ w = a₂ w) → fn (updT a₁) = fn (updT a₂) := by
        intro a₁ a₂ ha
        refine hfn (updT a₁) (updT a₂) fun w hw => ?_
        rcases List.mem_cons.mp hw with rfl | hws
        · simp [updT]
        · have hne : w ≠ v := fun h => hnd.1 (h ▸ hws)
          simp [updT, hne, ha w hws]
      have hfnF : ∀ a₁ a₂ : Assignment n, (∀ w ∈ vs, a₁ w = a₂ w) → fn (updF a₁) = fn (updF a₂) := by
        intro a₁ a₂ ha
        refine hfn (updF a₁) (updF a₂) fun w hw => ?_
        rcases List.mem_cons.mp hw with rfl | hws
        · simp [updF]
        · have hne : w ≠ v := fun h => hnd.1 (h ▸ hws)
          simp [updF, hne, ha w hws]
      have ihT := ratSum_indList_eq vs hnd.2 (fun β => fn (updT β)) hfnT a
      have ihF := ratSum_indList_eq vs hnd.2 (fun β => fn (updF β)) hfnF a
      rw [ihT, ihF]
      cases hav : a v
      · simp [hav]
        exact hfn (updF a) a fun w _ => by
          by_cases hw : w = v
          · subst hw; simp [updF, hav]
          · simp [updF, hw]
      · simp [hav]
        exact hfn (updT a) a fun w _ => by
          by_cases hw : w = v
          · subst hw; simp [updT, hav]
          · simp [updT, hw]

private theorem clause_ofClause_congr_on_supp {n : Nat} (c : Clause n) (S : List (Fin n))
    (hcov : ∀ l ∈ c, l.var ∈ S) (a₁ a₂ : Assignment n) (ha : ∀ v ∈ S, a₁ v = a₂ v) :
    (QMLPoly.ofClause c).evalQ a₁ = (QMLPoly.ofClause c).evalQ a₂ := by
  dsimp only [QMLPoly.ofClause]
  rw [QMLPoly.evalQ_ofMLPoly, QMLPoly.evalQ_ofMLPoly, clausePoly_eval_eq, clausePoly_eval_eq]
  have hsum : intSum c (fun l => if l.eval a₁ = true then 1 else 0) =
      intSum c (fun l => if l.eval a₂ = true then 1 else 0) := by
    induction c with
    | nil => rfl
    | cons l ls ih =>
        rw [intSum_cons, intSum_cons]
        have hl : l.eval a₁ = l.eval a₂ := by
          dsimp only [Lit.eval]
          rw [ha l.var (hcov l List.mem_cons_self)]
        rw [hl, ih fun l' hl' => hcov l' (List.mem_cons_of_mem l hl')]
  rw [hsum]

private theorem kcnfGSEval_junta_sq_nonneg {m n k r cNum cDen : Nat} {M : F2Matrix m n}
    (b : Fin m → Bool) (hbe : IsFracBoundaryExpander M r cNum cDen) (hc : 1 ≤ cNum)
    {K : Nat} (h2K : 2 * K ≤ r) (S : List (Fin n)) (hS_nd : S.Nodup) (hS_len : S.length ≤ k)
    (g f : QMLPoly n) (hg_nonneg : ∀ a : Assignment n, 0 ≤ g.evalQ a)
    (hg_dep : ∀ a₁ a₂ : Assignment n, (∀ v ∈ S, a₁ v = a₂ v) → g.evalQ a₁ = g.evalQ a₂)
    (hfdeg : cDen * (2 * (f.maxDeg + k)) ≤ cNum * K) :
    0 ≤ kcnfGSEval M b K ((f.mul f).mul g) := by
  let ts : List (ℚ × QMLPoly n) :=
    (kcnfIndList S).map fun β => (g.evalQ β, (f.mul (kcnfIndPoly S β)).mul (f.mul (kcnfIndPoly S β)))
  have heq : ∀ a : Assignment n, ((f.mul f).mul g).evalQ a = (kcnfPolyFromList ts).evalQ a := by
    intro a
    rw [kcnfPolyFromList_evalQ]
    dsimp only [ts]
    rw [ratSum_map]
    have hmul_sum : ∀ l : List (Assignment n),
        ratSum l (fun β => g.evalQ β * ((f.mul (kcnfIndPoly S β)).mul (f.mul (kcnfIndPoly S β))).evalQ a) =
        (f.evalQ a * f.evalQ a) * ratSum l (fun β => g.evalQ β * (kcnfIndPoly S β).evalQ a) := by
      intro l
      induction l with
      | nil => simp [ratSum_nil]
      | cons β bs ihb =>
          rw [ratSum_cons, ratSum_cons, ihb]
          have hind_sq : ((f.mul (kcnfIndPoly S β)).mul (f.mul (kcnfIndPoly S β))).evalQ a =
              (f.evalQ a * f.evalQ a) * (kcnfIndPoly S β).evalQ a := by
            rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_mul, kcnfIndPoly_eval]
            by_cases h : S.all (fun v => decide (a v = β v)) = true
            · simp [h]
            · simp [h]
          rw [hind_sq]; ring
    rw [hmul_sum, ratSum_indList_eq S hS_nd (fun a => g.evalQ a) hg_dep a,
      QMLPoly.evalQ_mul, QMLPoly.evalQ_mul]
  rw [kcnfGSEval_congr M b K heq, kcnfGSEval_polyFromList]
  dsimp only [ts]
  rw [ratSum_map]
  have hnonneg : ∀ l : List (Assignment n),
      0 ≤ ratSum l (fun β => g.evalQ β *
        kcnfGSEval M b K ((f.mul (kcnfIndPoly S β)).mul (f.mul (kcnfIndPoly S β)))) := by
    intro l
    induction l with
    | nil => simp [ratSum_nil]
    | cons β bs ihb =>
        rw [ratSum_cons]
        have hqdeg : cDen * (2 * (f.mul (kcnfIndPoly S β)).maxDeg) ≤ cNum * K := by
          have hm1 := QMLPoly.maxDeg_mul_le f (kcnfIndPoly S β)
          have hm2 := le_trans (kcnfIndPoly_maxDeg_le S β) hS_len
          have hm3 : 2 * (f.mul (kcnfIndPoly S β)).maxDeg ≤ 2 * (f.maxDeg + k) := by omega
          exact le_trans (Nat.mul_le_mul_left cDen hm3) hfdeg
        have hterm := mul_nonneg (hg_nonneg β) (frac_gs_sq_nonneg b hbe hc h2K _ hqdeg)
        linarith only [hterm, ihb]
  exact hnonneg (kcnfIndList S)

/-- **Fractional Boundary-Expander `SoS` Pseudo-Expectation for `KCNF`
(`fracBoundary_kcnf_sos_pseudoExpectation`):**
for ANY `F : KCNF n k m` (`1 ≤ k`) whose incidence matrix `kcnfMatrix F` is a fractional
`(r, cNum / cDen)`-boundary expander (`1 ≤ cNum`, `1 ≤ cDen`), there exists an explicit
degree-`((cNum * (r / 2)) / cDen - 2 * k)` Sum-of-Squares pseudo-expectation `SoSPseudoExpectation`
refuting low-degree `SoSProof`s on `F.toCNF`. -/
noncomputable def fracBoundary_kcnf_sos_pseudoExpectation {n k m r cNum cDen : Nat}
    (F : KCNF n k m) (hk : 1 ≤ k) (hcNum : 1 ≤ cNum) (hcDen : 1 ≤ cDen)
    (hexp : IsFracBoundaryExpander (kcnfMatrix F) r cNum cDen) :
    SoSPseudoExpectation ((cNum * (r / 2)) / cDen - 2 * k) F.toCNF := by
  classical
  let K : Nat := r / 2
  let D : Nat := (cNum * K) / cDen - 2 * k
  let M : F2Matrix m n := kcnfMatrix F
  let b : Fin m → Bool := fun i =>
    if h : ∃ α₀ : Assignment n, (F i).toClause.eval α₀ = false then
      !(kcnfXorList (Classical.choose h) (rowSupport M i))
    else false
  have h2K : 2 * K ≤ r := by dsimp only [K]; omega
  have hwt : HasBoundedRowWeight M k := kcnfMatrix_rowWeight_le F
  refine ⟨kcnfGSMu M b K, ?_, ?_, ?_⟩
  · rw [evalLinearQ_kcnfGSMu]
    exact kcnfGSEval_one b hexp hcNum h2K
  · intro q hq
    rw [evalLinearQ_kcnfGSMu]
    have hq_num : cDen * (2 * q.maxDeg) ≤ cNum * K := by
      have hle : 2 * q.maxDeg ≤ (cNum * K) / cDen := by
        dsimp only [K]
        exact le_trans hq (Nat.sub_le _ _)
      exact le_trans (Nat.mul_le_mul_left cDen hle) (Nat.mul_div_le (cNum * K) cDen)
    exact frac_gs_sq_nonneg b hexp hcNum h2K q hq_num
  · intro c hc_mem f hf
    rw [evalLinearQ_kcnfGSMu]
    dsimp only [KCNF.toCNF] at hc_mem
    obtain ⟨i₀, _, rfl⟩ := List.mem_map.mp hc_mem
    let cl := (F i₀).toClause
    have hcl_ne : cl.isEmpty = false := by
      dsimp only [cl, KClause.toClause]
      cases hfr : List.finRange k with
      | nil =>
          have hlen : (List.finRange k).length = k := List.length_finRange
          rw [hfr, List.length_nil] at hlen
          omega
      | cons _ _ => rfl
    have hax1 : clauseAxDeg cl = 1 := by
      dsimp only [clauseAxDeg]; simp [hcl_ne]
    have hf_bd : 2 * f.maxDeg + 1 + 2 * k ≤ (cNum * K) / cDen := by
      have h1 := hf
      rw [hax1] at h1
      dsimp only [K] at *
      omega
    have hD_num : cDen * (2 * f.maxDeg + 1 + 2 * k) ≤ cNum * K :=
      le_trans (Nat.mul_le_mul_left cDen hf_bd) (Nat.mul_div_le (cNum * K) cDen)
    have hK1 : 1 ≤ K := by
      by_contra h0
      have hK0 : K = 0 := by omega
      rw [hK0, Nat.mul_zero] at hD_num
      have hpos : 1 ≤ cDen * (2 * f.maxDeg + 1 + 2 * k) := Nat.mul_pos hcDen (by omega)
      omega
    let S := rowSupport M i₀
    have hS_nd : S.Nodup := rowSupport_nodup M i₀
    have hS_len : S.length ≤ k := hwt i₀
    have hcov : ∀ l ∈ cl, l.var ∈ S := by
      intro l hl
      obtain ⟨r₀, _, rfl⟩ := List.mem_map.mp hl
      exact (mem_rowSupport_iff M i₀ (F i₀ r₀).var).mpr (by
        dsimp only [M, kcnfMatrix]
        exact decide_eq_true_eq.mpr ⟨r₀, rfl⟩)
    have hsq_deg : cDen * (2 * (f.maxDeg + k)) ≤ cNum * K :=
      le_trans (Nat.mul_le_mul_left cDen (by omega)) hD_num
    by_cases hnon : ∃ α₀ : Assignment n, cl.eval α₀ = false
    · let s₀ : ℚ := if b i₀ then -1 else 1
      let P : QMLPoly n := (QMLPoly.one n).add (QMLPoly.scale s₀ (kcnfChiRow M i₀))
      let halfP : QMLPoly n := QMLPoly.scale (1 / 2 : ℚ) P
      let R : QMLPoly n := halfP.mul (QMLPoly.ofClause cl)
      let hcPoly : QMLPoly n := (f.mul f).mul (QMLPoly.ofClause cl)
      have hhc_deg : hcPoly.maxDeg ≤ 2 * f.maxDeg + 1 := by
        dsimp only [hcPoly]
        have h1 := QMLPoly.maxDeg_mul_le (f.mul f) (QMLPoly.ofClause cl)
        have h2 := QMLPoly.maxDeg_mul_le f f
        have h3 := le_trans (QMLPoly.maxDeg_ofClause_le cl) (by rw [hax1])
        omega
      have hhc_k : cDen * (hcPoly.maxDeg + k) ≤ cNum * K :=
        le_trans (Nat.mul_le_mul_left cDen (by omega)) hD_num
      have hkernel : kcnfGSEval M b K (hcPoly.mul P) = 2 * kcnfGSEval M b K hcPoly := by
        have hcon : ∀ a : Assignment n,
            (hcPoly.mul P).evalQ a =
              ((hcPoly.mul (QMLPoly.one n)).add
                (QMLPoly.scale s₀ (hcPoly.mul (kcnfChiRow M i₀)))).evalQ a := by
          intro a
          simp only [hcPoly, P, QMLPoly.evalQ_mul, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_one]
          ring
        rw [kcnfGSEval_congr M b K hcon, kcnfGSEval_add, kcnfGSEval_scale]
        have h1 : kcnfGSEval M b K (hcPoly.mul (QMLPoly.one n)) = kcnfGSEval M b K hcPoly :=
          kcnfGSEval_congr M b K fun a => by rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_one, mul_one]
        have h2 : kcnfGSEval M b K (hcPoly.mul (kcnfChiRow M i₀)) = s₀ * kcnfGSEval M b K hcPoly :=
          kcnfGSEval_mul_chiRow b hexp hcNum hwt hK1 h2K i₀ hcPoly hhc_k
        have hs0_sq : s₀ * s₀ = 1 := by dsimp only [s₀]; cases b i₀ <;> norm_num
        rw [h1, h2]
        calc kcnfGSEval M b K hcPoly + s₀ * (s₀ * kcnfGSEval M b K hcPoly)
            = kcnfGSEval M b K hcPoly + (s₀ * s₀) * kcnfGSEval M b K hcPoly := by ring
          _ = 2 * kcnfGSEval M b K hcPoly := by rw [hs0_sq]; ring
      have hhalf_eq : ∀ a : Assignment n, (hcPoly.mul P).evalQ a = (QMLPoly.scale 2 ((f.mul f).mul R)).evalQ a := by
        intro a
        simp only [hcPoly, R, halfP, QMLPoly.evalQ_mul, QMLPoly.evalQ_scale]
        ring
      have heq_eval : kcnfGSEval M b K hcPoly = kcnfGSEval M b K ((f.mul f).mul R) := by
        have h2 := hkernel
        rw [kcnfGSEval_congr M b K hhalf_eq, kcnfGSEval_scale] at h2
        linarith only [h2]
      let α₀ := Classical.choose hnon
      have hα₀ : cl.eval α₀ = false := Classical.choose_spec hnon
      have hbi_eq : b i₀ = !(kcnfXorList α₀ S) := by
        dsimp only [b]
        split_ifs with h
        · have hspec : cl.eval (Classical.choose h) = false := Classical.choose_spec h
          have hagree : ∀ v ∈ S, Classical.choose h v = α₀ v := by
            intro v hv
            have hM : M i₀ v = true := (mem_rowSupport_iff M i₀ v).mp hv
            dsimp only [M, kcnfMatrix] at hM
            obtain ⟨r₀, hr₀⟩ := decide_eq_true_eq.mp hM
            have hmem_l : F i₀ r₀ ∈ cl := List.mem_map.mpr ⟨r₀, List.mem_finRange r₀, rfl⟩
            have hl1 : (F i₀ r₀).eval (Classical.choose h) = false := by
              by_contra hnt
              have ht : (F i₀ r₀).eval (Classical.choose h) = true := by
                cases hv' : (F i₀ r₀).eval (Classical.choose h)
                · exact absurd hv' hnt
                · rfl
              have hclt : cl.eval (Classical.choose h) = true := by
                dsimp only [cl, Clause.eval]; exact List.any_eq_true.mpr ⟨F i₀ r₀, hmem_l, ht⟩
              rw [hspec] at hclt; cases hclt
            have hl2 : (F i₀ r₀).eval α₀ = false := by
              by_contra hnt
              have ht : (F i₀ r₀).eval α₀ = true := by
                cases hv' : (F i₀ r₀).eval α₀
                · exact absurd hv' hnt
                · rfl
              have hclt : cl.eval α₀ = true := by
                dsimp only [cl, Clause.eval]; exact List.any_eq_true.mpr ⟨F i₀ r₀, hmem_l, ht⟩
              rw [hα₀] at hclt; cases hclt
            dsimp only [Lit.eval] at hl1 hl2
            rw [hr₀] at hl1 hl2
          rw [kcnfXorList_congr hagree]
        · exact absurd hnon h
      have hchi_row_eq : ∀ a : Assignment n,
          (kcnfChiRow M i₀).evalQ a = if kcnfXorList a S then -1 else 1 := fun a => by
        rw [kcnfChiRow_eval, kcnfChiEval, kcnfColSum_single, ← kcnfXorList_rowSupport_eq_f2Dot]
      have hR_nonneg : ∀ a : Assignment n, 0 ≤ R.evalQ a := by
        intro a
        dsimp only [R, halfP, P]
        rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_scale, QMLPoly.evalQ_add, QMLPoly.evalQ_one,
          QMLPoly.evalQ_scale, hchi_row_eq a]
        by_cases hxa : kcnfXorList a S = b i₀
        · have hs_prod : s₀ * (if kcnfXorList a S then (-1 : ℚ) else 1) = 1 := by
            dsimp only [s₀]; rw [hxa]; cases b i₀ <;> norm_num
          have hhalf1 : (1 / 2 : ℚ) * (1 + s₀ * (if kcnfXorList a S then (-1 : ℚ) else 1)) = 1 := by
            rw [hs_prod]; norm_num
          rw [hhalf1, one_mul, QMLPoly.evalQ_ofClause_nonneg]
          have hdiff : ∃ v ∈ S, a v ≠ α₀ v := by
            by_contra hall
            have hagree : ∀ v ∈ S, a v = α₀ v := fun v hv => by
              by_contra hne; exact hall ⟨v, hv, hne⟩
            have hxor := kcnfXorList_congr hagree
            rw [hxa, hbi_eq] at hxor
            cases hk0 : kcnfXorList α₀ S <;> simp [hk0] at hxor
          obtain ⟨v, hvS, hvne⟩ := hdiff
          have hM : M i₀ v = true := (mem_rowSupport_iff M i₀ v).mp hvS
          dsimp only [M, kcnfMatrix] at hM
          obtain ⟨r₀, hr₀⟩ := decide_eq_true_eq.mp hM
          have hmem_l : F i₀ r₀ ∈ cl := List.mem_map.mpr ⟨r₀, List.mem_finRange r₀, rfl⟩
          have hlα : (F i₀ r₀).eval α₀ = false := by
            by_contra hnt
            have ht : (F i₀ r₀).eval α₀ = true := by
              cases hv' : (F i₀ r₀).eval α₀
              · exact absurd hv' hnt
              · rfl
            have hclt : cl.eval α₀ = true := by
              dsimp only [cl, Clause.eval]; exact List.any_eq_true.mpr ⟨F i₀ r₀, hmem_l, ht⟩
            rw [hα₀] at hclt; cases hclt
          have hla : (F i₀ r₀).eval a = true := by
            dsimp only [Lit.eval] at hlα ⊢
            rw [hr₀] at hlα ⊢
            cases hsign : (F i₀ r₀).sign <;> cases ha' : a v <;> cases hα' : α₀ v <;>
              simp [hsign, ha', hα'] at hlα hvne ⊢
          dsimp only [cl, Clause.eval]
          exact List.any_eq_true.mpr ⟨F i₀ r₀, hmem_l, hla⟩
        · have hxne : kcnfXorList a S = !(b i₀) := by
            cases hk' : kcnfXorList a S <;> cases hb' : b i₀ <;>
              (rw [hk', hb'] at hxa; first | rfl | exact absurd rfl hxa)
          have hs_prod : s₀ * (if kcnfXorList a S then (-1 : ℚ) else 1) = -1 := by
            dsimp only [s₀]; rw [hxne]; cases b i₀ <;> norm_num
          rw [hs_prod]; norm_num
      have hR_dep : ∀ a₁ a₂ : Assignment n, (∀ v ∈ S, a₁ v = a₂ v) → R.evalQ a₁ = R.evalQ a₂ := by
        intro a₁ a₂ ha
        dsimp only [R, halfP, P]
        rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_mul, QMLPoly.evalQ_scale, QMLPoly.evalQ_scale,
          QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_one, QMLPoly.evalQ_one,
          QMLPoly.evalQ_scale, QMLPoly.evalQ_scale,
          hchi_row_eq a₁, hchi_row_eq a₂, kcnfXorList_congr ha,
          clause_ofClause_congr_on_supp cl S hcov a₁ a₂ ha]
      rw [heq_eval]
      exact kcnfGSEval_junta_sq_nonneg b hexp hcNum h2K S hS_nd hS_len R f hR_nonneg hR_dep hsq_deg
    · have hR_nonneg : ∀ a : Assignment n, 0 ≤ (QMLPoly.ofClause cl).evalQ a := fun a => by
        rw [QMLPoly.evalQ_ofClause_nonneg]
        by_contra hnt
        have hf_a : cl.eval a = false := by
          cases hc : cl.eval a
          · rfl
          · exact absurd hc hnt
        exact hnon ⟨a, hf_a⟩
      have hR_dep : ∀ a₁ a₂ : Assignment n, (∀ v ∈ S, a₁ v = a₂ v) →
          (QMLPoly.ofClause cl).evalQ a₁ = (QMLPoly.ofClause cl).evalQ a₂ :=
        clause_ofClause_congr_on_supp cl S hcov
      exact kcnfGSEval_junta_sq_nonneg b hexp hcNum h2K S hS_nd hS_len
        (QMLPoly.ofClause cl) f hR_nonneg hR_dep hsq_deg

/-- **Fractional Boundary-Expander `SoS` & `SA` Degree/Size Lower Bound (`kcnf_fracBoundary_sos_sa_lb`):**
for any `F : KCNF n k m` (`0 < n`, `1 ≤ k`) whose incidence matrix `kcnfMatrix F` is an
`(r, cNum / cDen)`-fractional boundary expander (`1 ≤ cNum`, `1 ≤ cDen`) with `D := (cNum * (r / 2)) / cDen - 2 * k`:
1. `F.toCNF` admits a valid degree-`D` `SoSPseudoExpectation`, ruling out every `SoSProof` of degree `≤ D`;
2. If `4 ≤ D`, every `SoSProof F.toCNF` has `2 ^ (((D - 2) / 4) ^ 2 / (2 * (n + D))) ≤ π.monomialSize`;
3. For every `d` with `2 * d ≤ D` and every `k_sa` with `k_sa + 1 ≤ d`, every `SAProof F.toCNF` has
   `d < π.degree`, `2 ^ ((d - k_sa - 1) / ((2 * n + k_sa) / (k_sa + 1))) ≤ π.termCount`, and `≤ π.size`. -/
theorem kcnf_fracBoundary_sos_sa_lb {n k m r cNum cDen : Nat} (F : KCNF n k m)
    (hn : 0 < n) (hk : 1 ≤ k) (hcNum : 1 ≤ cNum) (hcDen : 1 ≤ cDen)
    (hexp : IsFracBoundaryExpander (kcnfMatrix F) r cNum cDen) :
    let D := (cNum * (r / 2)) / cDen - 2 * k
    Nonempty (SoSPseudoExpectation D F.toCNF) ∧
    (∀ π : SoSProof F.toCNF, D < π.degree) ∧
    (4 ≤ D → ∀ π : SoSProof F.toCNF, 2 ^ (((D - 2) / 4) ^ 2 / (2 * (n + D))) ≤ π.monomialSize) ∧
    (∀ d : Nat, 2 * d ≤ D →
      Nonempty (SAPseudoExpectation d F.toCNF) ∧
      (∀ π : SAProof F.toCNF, d < π.degree) ∧
      (∀ k_sa : Nat, k_sa + 1 ≤ d → ∀ π : SAProof F.toCNF,
        2 ^ ((d - k_sa - 1) / ((2 * n + k_sa) / (k_sa + 1))) ≤ π.termCount ∧
        2 ^ ((d - k_sa - 1) / ((2 * n + k_sa) / (k_sa + 1))) ≤ π.size)) := by
  intro D
  let E : SoSPseudoExpectation D F.toCNF :=
    fracBoundary_kcnf_sos_pseudoExpectation F hk hcNum hcDen hexp
  refine ⟨⟨E⟩, fun π => ?_, fun h4 π => ?_, fun d hd => ?_⟩
  · by_contra hle
    exact sos_sound_via_pseudoExpectation E π (Nat.le_of_not_lt hle)
  · exact sos_degree_to_monomial_size_lb_quad hn h4 E π
  · let Esa : SAPseudoExpectation d F.toCNF := sosPseudo_to_saPseudo E hd
    refine ⟨⟨Esa⟩, fun π => ?_, fun k_sa hksa π => ⟨?_, ?_⟩⟩
    · by_contra hle
      exact sa_pseudoExpectation_blocks_sa_refutation Esa π (Nat.le_of_not_lt hle)
    · exact sa_degree_to_size_lb hn Esa hksa π
    · exact sa_degree_to_saSize_lb hn Esa hksa π

/-- Linear `SoS` & `SA` degree constant `64 * expM0 k Δ`: good linear-density random `k`-CNFs
with `n ≥ randomKCNFSOSThreshold k Δ` force `SoS` degree `≥ 8 * (n / sosDegConst k Δ)` and
`SA` degree `≥ 4 * (n / sosDegConst k Δ)`. -/
def sosDegConst (k Δ : Nat) : Nat :=
  64 * expM0 k Δ

/-- Exponential `SoS` monomial-size and `SA` size denominator constant `65536 * (expM0 k Δ) ^ 2`. -/
def sosSAExpConst (k Δ : Nat) : Nat :=
  65536 * (expM0 k Δ) ^ 2

/-- Variable threshold `64 * expM0 k Δ * (k + 4)` above which good random `k`-CNFs enjoy
simultaneous linear `SoS`/`SA` degree and `2 ^ (n / sosSAExpConst k Δ)` size lower bounds. -/
def randomKCNFSOSThreshold (k Δ : Nat) : Nat :=
  64 * expM0 k Δ * (k + 4)

/-- **Grigoriev (2001), Schoenebeck (2008), & Atserias–Hakoniemi (2021) High-Probability
Linear-Density Random `k`-CNF `SoS` & `SA` Exponential Lower Bounds (`random_kcnf_sos_sa_exp_lb`):**
for EVERY `k ≥ 3`, EVERY density `(2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)`, and EVERY
`n ≥ randomKCNFSOSThreshold k Δ`:
1. Every `F ∈ goodRandomKCNFs n k Δ` requires `SoS` degree `> n / sosDegConst k Δ` and
   `SoS` monomial size `≥ 2 ^ (n / sosSAExpConst k Δ)` (for both `SoSProof.monomialSize` and `SoSProof.size`);
2. Every `F ∈ goodRandomKCNFs n k Δ` requires `SA` degree `> n / sosDegConst k Δ` and
   `SA` size `≥ 2 ^ (n / sosSAExpConst k Δ)` (for both `SAProof.termCount` and `SAProof.size`);
3. The bad complement fraction is at most `goodRandomKCNFBadConst k Δ / n` (`O(1 / n)`). -/
theorem random_kcnf_sos_sa_exp_lb {n k Δ : Nat} (hk : 3 ≤ k)
    (hΔ_thresh : (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ))
    (hn : randomKCNFSOSThreshold k Δ ≤ n) :
    (∀ F ∈ goodRandomKCNFs n k Δ,
      F.toCNF.Unsatisfiable ∧
      (∀ π : SoSProof F.toCNF,
        n / sosDegConst k Δ < π.degree ∧
        2 ^ (n / sosSAExpConst k Δ) ≤ π.monomialSize) ∧
      (∀ π : SAProof F.toCNF,
        n / sosDegConst k Δ < π.degree ∧
        2 ^ (n / sosSAExpConst k Δ) ≤ π.termCount ∧
        2 ^ (n / sosSAExpConst k Δ) ≤ π.size)) ∧
    (Finset.univ \ goodRandomKCNFs n k Δ).card * n ≤
      goodRandomKCNFBadConst k Δ * Fintype.card (KCNF n k (Δ * n)) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hΔ_pos_R : (0 : ℝ) < (Δ : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hlog2_pos) hΔ_thresh
  have hΔ1 : 1 ≤ Δ := by
    by_contra h0
    have : Δ = 0 := by omega
    subst this
    norm_num at hΔ_pos_R
  let M0 : Nat := expM0 k Δ
  have hk_le_3pow : k ≤ 3 ^ k := by
    clear * - hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
        calc m + 1 ≤ 3 ^ m + 1 := Nat.add_le_add_right ih 1
          _ ≤ 3 ^ m * 3 := by
              have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
              omega
          _ = 3 ^ (m + 1) := (Nat.pow_succ 3 m).symm
  have hM0_pos : 1 ≤ M0 := by
    have h1 : 1 ≤ (k - 1) ^ k := Nat.one_le_pow k (k - 1) (by omega)
    have h3 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
    have hb : 1 ≤ expConcBase k * Δ :=
      Nat.mul_pos (Nat.mul_pos (by omega) h1) hΔ1
    exact Nat.one_le_pow 8 _ hb
  have hk_le_M0 : k ≤ M0 := by
    have hb1 : expConcBase k * Δ ≥ 3 ^ k := by
      dsimp only [expConcBase]
      have h1 : 1 ≤ (k - 1) ^ k := Nat.one_le_pow k (k - 1) (by omega)
      calc 3 ^ k = 1 * 3 ^ k * 1 * 1 := by ring
        _ ≤ 3 * 3 ^ k * (k - 1) ^ k * Δ := by
            refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) h1) hΔ1
        _ = (3 * 3 ^ k * (k - 1) ^ k) * Δ := by ring
    have hpow : (expConcBase k * Δ) ^ 1 ≤ (expConcBase k * Δ) ^ 8 :=
      Nat.pow_le_pow_right (le_trans (Nat.one_le_pow k 3 (by omega)) hb1) (by omega)
    exact le_trans hk_le_3pow (le_trans (by simpa using hb1) hpow)
  let p : Nat := n / sosDegConst k Δ
  have hp_ge : k + 4 ≤ p := by
    dsimp only [p, sosDegConst]
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    exact hn
  have hp7 : 7 ≤ p := by omega
  have h64Mp : 64 * M0 * p ≤ n := Nat.mul_div_le n (sosDegConst k Δ)
  have h2p_le_n : 2 * p ≤ n := by nlinarith only [h64Mp, hM0_pos]
  have hn1 : 1 ≤ n := by omega
  have hn_lt_128Mp : n ≤ 128 * M0 * p := by
    have hrem : n % (64 * M0) < 64 * M0 := Nat.mod_lt n (by omega)
    have hdiv : 64 * M0 * p + n % (64 * M0) = n := Nat.div_add_mod n (64 * M0)
    have hp1 : 1 ≤ p := by omega
    exact Nat.le_of_lt (calc n < 64 * M0 * p + 64 * M0 := by omega
      _ ≤ 64 * M0 * p + 64 * M0 * p := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hp1) _
      _ = 128 * M0 * p := by ring)
  obtain ⟨hmem, _, hbad⟩ := goodRandomKCNF_simultaneous_whp hn1 hk hΔ_thresh
  refine ⟨fun F hF => ?_, hbad⟩
  obtain ⟨hunsat, hexp⟩ := hmem F hF
  let r : Nat := expLinRadius k Δ n
  let K : Nat := r / 2
  let D : Nat := ((8 * k - 18) * K) / 8 - 2 * k
  have hr_ge : 32 * p ≤ r := by
    dsimp only [r, expLinRadius, M0]
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc (32 * p) * (2 * expM0 k Δ) = 64 * M0 * p := by dsimp only [M0]; ring
      _ ≤ n := h64Mp
  have hK_ge : 16 * p ≤ K := by dsimp only [K]; omega
  have hcNum6 : 6 ≤ 8 * k - 18 := by omega
  have hD_ge_10p : 10 * p ≤ D := by
    have hq8 : 12 * p ≤ ((8 * k - 18) * K) / 8 := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc (12 * p) * 8 = 6 * (16 * p) := by ring
        _ ≤ 6 * K := Nat.mul_le_mul_left 6 hK_ge
        _ ≤ (8 * k - 18) * K := Nat.mul_le_mul_right K hcNum6
    dsimp only [D]
    omega
  have hD_ge_8p : 8 * p ≤ D := by omega
  have hD4 : 4 ≤ D := by omega
  have hD_le_n : D ≤ n := by
    have hK_le : 4 * M0 * K ≤ n := by
      have h1 : 2 * K ≤ n / (2 * M0) := by dsimp only [K, r, expLinRadius, M0]; omega
      calc 4 * M0 * K = (2 * K) * (2 * M0) := by ring
        _ ≤ (n / (2 * M0)) * (2 * M0) := Nat.mul_le_mul_right _ h1
        _ ≤ n := Nat.div_mul_le_self n (2 * M0)
    have hnum_le : (8 * k - 18) * K ≤ 8 * (k * K) := by
      have hle : 8 * k - 18 ≤ 8 * k := Nat.sub_le _ _
      calc (8 * k - 18) * K ≤ (8 * k) * K := Nat.mul_le_mul_right K hle
        _ = 8 * (k * K) := by ring
    have hdiv_le : ((8 * k - 18) * K) / 8 ≤ k * K :=
      Nat.div_le_of_le_mul hnum_le
    have hkK_le : k * K ≤ 4 * M0 * K := Nat.mul_le_mul_right K (by omega)
    dsimp only [D]
    omega
  let t : Nat := n / sosSAExpConst k Δ
  have ht_bd : 512 * M0 * t ≤ p := by
    have ht_mul : 65536 * M0 ^ 2 * t ≤ n := Nat.mul_div_le n (sosSAExpConst k Δ)
    have hmul : (128 * M0) * (512 * M0 * t) ≤ (128 * M0) * p := by
      calc (128 * M0) * (512 * M0 * t) = 65536 * M0 ^ 2 * t := by ring
        _ ≤ n := ht_mul
        _ ≤ 128 * M0 * p := hn_lt_128Mp
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hmain := kcnf_fracBoundary_sos_sa_lb F hn1 (by omega) (by omega) (by omega) hexp
  dsimp only at hmain
  obtain ⟨_, hSosDeg, hSosSz, hSA⟩ := hmain
  have ht_sos : t ≤ ((D - 2) / 4) ^ 2 / (2 * (n + D)) := by
    have hD2 : p ≤ (D - 2) / 4 := by omega
    have hnD : 2 * (n + D) ≤ 4 * n := by omega
    have hnD_pos : 0 < 2 * (n + D) := by omega
    rw [Nat.le_div_iff_mul_le hnD_pos]
    calc t * (2 * (n + D)) ≤ t * (4 * n) := Nat.mul_le_mul_left t hnD
      _ ≤ t * (4 * (128 * M0 * p)) := Nat.mul_le_mul_left t (Nat.mul_le_mul_left 4 hn_lt_128Mp)
      _ = (512 * M0 * t) * p := by ring
      _ ≤ p * p := Nat.mul_le_mul_right p ht_bd
      _ ≤ ((D - 2) / 4) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hD2 hD2
  let d : Nat := D / 2
  have hd_le : 2 * d ≤ D := by dsimp only [d]; omega
  have hd_ge : 4 * p ≤ d := by dsimp only [d]; omega
  obtain ⟨_, hSADeg, hSASz⟩ := hSA d hd_le
  let k_sa : Nat := 2 * p - 1
  have hk_sa1 : k_sa + 1 = 2 * p := by dsimp only [k_sa]; omega
  have hk_sa_le : k_sa + 1 ≤ d := by omega
  have h2n_pos : 0 < (2 * n + k_sa) / (k_sa + 1) := by
    rw [Nat.div_pos_iff]
    exact ⟨by omega, by omega⟩
  have h2n_ub : (2 * n + k_sa) / (k_sa + 1) ≤ 192 * M0 := by
    refine Nat.div_le_of_le_mul ?_
    rw [hk_sa1]
    have hkn : k_sa ≤ n := by omega
    calc 2 * n + k_sa ≤ 3 * n := by omega
      _ ≤ 3 * (128 * M0 * p) := Nat.mul_le_mul_left 3 hn_lt_128Mp
      _ = (2 * p) * (192 * M0) := by ring
  have ht_sa : t ≤ (d - k_sa - 1) / ((2 * n + k_sa) / (k_sa + 1)) := by
    rw [Nat.le_div_iff_mul_le h2n_pos]
    calc t * ((2 * n + k_sa) / (k_sa + 1)) ≤ t * (192 * M0) := Nat.mul_le_mul_left t h2n_ub
      _ ≤ 512 * M0 * t := by
          have : 192 * M0 * t ≤ 512 * M0 * t := Nat.mul_le_mul_right t (Nat.mul_le_mul_right M0 (by omega))
          linarith only [this]
      _ ≤ p := ht_bd
      _ ≤ d - k_sa - 1 := by omega
  refine ⟨hunsat, fun π => ⟨?_, ?_⟩, fun π => ⟨?_, ?_, ?_⟩⟩
  · exact lt_of_le_of_lt (by omega : p ≤ D) (hSosDeg π)
  · exact le_trans (Nat.pow_le_pow_right (by decide) ht_sos) (hSosSz hD4 π)
  · exact lt_of_le_of_lt (by omega : p ≤ d) (hSADeg π)
  · exact le_trans (Nat.pow_le_pow_right (by decide) ht_sa) (hSASz k_sa hk_sa_le π).1
  · exact le_trans (Nat.pow_le_pow_right (by decide) ht_sa) (hSASz k_sa hk_sa_le π).2

/-- **Random `3`-CNF High-Probability `2^{Ω(n)}` `SoS` & `SA` Lower Bound (`random_3cnf_sos_sa_exp_lb`):**
specialized directly to `k = 3` and every integer density `Δ ≥ 6` (`8 * Real.log 2 < 6 ≤ Δ`). -/
theorem random_3cnf_sos_sa_exp_lb {n Δ : Nat} (hΔ : 6 ≤ Δ)
    (hn : randomKCNFSOSThreshold 3 Δ ≤ n) :
    (∀ F ∈ goodRandomKCNFs n 3 Δ,
      F.toCNF.Unsatisfiable ∧
      (∀ π : SoSProof F.toCNF,
        n / sosDegConst 3 Δ < π.degree ∧
        2 ^ (n / sosSAExpConst 3 Δ) ≤ π.monomialSize) ∧
      (∀ π : SAProof F.toCNF,
        n / sosDegConst 3 Δ < π.degree ∧
        2 ^ (n / sosSAExpConst 3 Δ) ≤ π.termCount ∧
        2 ^ (n / sosSAExpConst 3 Δ) ≤ π.size)) ∧
    (Finset.univ \ goodRandomKCNFs n 3 Δ).card * n ≤
      goodRandomKCNFBadConst 3 Δ * Fintype.card (KCNF n 3 (Δ * n)) := by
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
  exact random_kcnf_sos_sa_exp_lb (by decide : 3 ≤ 3) hthresh hn

/-! ## Section 2: `CDCL + Restarts` Exponential Lower Bounds via `cdcl_equiv_dagRes` -/

private theorem local_kcnf_cnfSize_le {n k m : Nat} (F : KCNF n k m) :
    cnfSize F.toCNF ≤ m * (k + 1) := by
  have hlen : ∀ l : List (Fin m), cnfSize (l.map fun i => (F i).toClause) ≤ l.length * (k + 1) := by
    intro l
    induction l with
    | nil => simp [cnfSize]
    | cons i is ih =>
        rw [List.map_cons, List.length_cons]
        have hc : (F i).toClause.length + 1 = k + 1 := by
          dsimp only [KClause.toClause]
          simp [List.length_map, List.length_finRange]
        have hstep : cnfSize ((F i).toClause :: is.map fun j => (F j).toClause) =
            ((F i).toClause.length + 1) + cnfSize (is.map fun j => (F j).toClause) := rfl
        rw [hstep, hc]
        calc k + 1 + cnfSize (is.map fun j => (F j).toClause) ≤ k + 1 + is.length * (k + 1) :=
              Nat.add_le_add_left ih (k + 1)
          _ = (is.length + 1) * (k + 1) := by ring
  simpa [KCNF.toCNF, List.length_finRange] using hlen (List.finRange m)

/-- Existence of good unsatisfiable linear-boundary-expander `KCNF n k (Δ * n)` whenever
`goodRandomKCNFBadConst k Δ < n`. -/
theorem goodRandomKCNFs_nonempty_of_lt {n k Δ : Nat} (hn : goodRandomKCNFBadConst k Δ < n)
    (hk : 3 ≤ k) (hΔ_thresh : (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)) :
    (goodRandomKCNFs n k Δ).Nonempty := by
  have hn1 : 1 ≤ n := by omega
  have hbad := (goodRandomKCNF_simultaneous_whp hn1 hk hΔ_thresh).2.2
  have hN0_pos : 0 < Fintype.card (KCNF n k (Δ * n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
    exact Fintype.card_pos_iff.mpr ⟨fun _ _ => ⟨⟨0, hn1⟩, true⟩⟩
  have hlt : (Finset.univ \ goodRandomKCNFs n k Δ).card < Fintype.card (KCNF n k (Δ * n)) := by
    nlinarith only [hbad, hn, hN0_pos]
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  rw [hemp, Finset.sdiff_empty, Finset.card_univ] at hlt
  exact Nat.lt_irrefl _ hlt

/-- **High-Probability `2^{Ω(n)}` `CDCL + Restarts` Lower Bound Along Good Expander Families
(`random_kcnf_cdcl_exp_lb_of_family`):**
by Pipatsrisawat–Darwiche / Atserias–Fichte–Thurley polynomial equivalence `cdcl_equiv_dagRes`
(`PSimulates dagResSystem cdclSystem`), ANY family `F_fam : (n : Nat) → KCNF n k (Δ * n)`
landing in `goodRandomKCNFs n k Δ` above `randomKCNFDAGThreshold k Δ` (which exists unconditionally
for all `n > goodRandomKCNFBadConst k Δ` and holds with probability `1 - O(1/n)`) forces
exponential refutation size `2 ^ (n / C) ≤ π.size` for every **`CDCL + Restarts`** refutation
`π : CDCLRefutation (F_fam n).toCNF`. -/
theorem random_kcnf_cdcl_exp_lb_of_family {k Δ : Nat} (hk : 3 ≤ k)
    (hΔ_thresh : (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ))
    (F_fam : (n : Nat) → KCNF n k (Δ * n))
    (hgood : ∀ n : Nat, randomKCNFDAGThreshold k Δ ≤ n → F_fam n ∈ goodRandomKCNFs n k Δ) :
    ∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
      ∀ π : CDCLRefutation (F_fam n).toCNF, 2 ^ (n / C) ≤ π.size := by
  let C_lb : Nat := max (randomKCNFDAGThreshold k Δ) (randomKCNFDAGSizeConst k Δ)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hΔ_pos_R : (0 : ℝ) < (Δ : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hlog2_pos) hΔ_thresh
  have hΔ1 : 1 ≤ Δ := by
    by_contra h0
    have : Δ = 0 := by omega
    subst this
    norm_num at hΔ_pos_R
  have hM0_pos : 1 ≤ expM0 k Δ := by
    have h1 : 1 ≤ (k - 1) ^ k := Nat.one_le_pow k (k - 1) (by omega)
    have h3 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
    have hb : 1 ≤ expConcBase k * Δ :=
      Nat.mul_pos (Nat.mul_pos (by omega) h1) hΔ1
    exact Nat.one_le_pow 8 _ hb
  have hT1 : 1 ≤ randomKCNFDAGThreshold k Δ := by
    dsimp only [randomKCNFDAGThreshold]
    exact Nat.mul_pos (Nat.mul_pos (by omega) hM0_pos) (by omega)
  have hClb_pos : 1 ≤ C_lb := le_trans hT1 (le_max_left _ _)
  have hcs : ∀ n : Nat, cnfSize (F_fam n).toCNF ≤ (Δ * (k + 1)) * (n + 2) := fun n =>
    calc cnfSize (F_fam n).toCNF ≤ (Δ * n) * (k + 1) := local_kcnf_cnfSize_le (F_fam n)
      _ = Δ * (k + 1) * n := by ring
      _ ≤ Δ * (k + 1) * (n + 2) := Nat.mul_le_mul_left _ (by omega)
  have hdag_lb : ∀ n : Nat, C_lb ≤ n →
      ∀ π' : dagResSystem.Proof (F_fam n).toCNF, 2 ^ (n / C_lb) ≤ dagResSystem.size π' := by
    intro n hn π'
    have hTn : randomKCNFDAGThreshold k Δ ≤ n := le_trans (le_max_left _ _) hn
    have hCsz : randomKCNFDAGSizeConst k Δ ≤ C_lb := le_max_right _ _
    have hdiv : n / C_lb ≤ n / randomKCNFDAGSizeConst k Δ := by
      have hsz1 : 1 ≤ randomKCNFDAGSizeConst k Δ := by
        dsimp only [randomKCNFDAGSizeConst]
        exact Nat.mul_pos (by omega) (Nat.pow_pos hM0_pos)
      exact Nat.div_le_div_left hCsz hsz1
    have hcs_main := (chvatal_szemeredi_random_kcnf_dagRes_exp_lb hk hΔ_thresh hTn).1
      (F_fam n) (hgood n hTn)
    exact le_trans (Nat.pow_le_pow_right (by decide) hdiv) (hcs_main.2.1 π').2
  obtain ⟨C, hC1, hC_lb⟩ := exp_lb_of_pSimulates cdcl_equiv_dagRes.2
    (fun n => n) (fun n => (F_fam n).toCNF) (C_v := 1) (C_s := Δ * (k + 1))
    (C_lb := C_lb) hClb_pos (fun n => by omega) hcs hdag_lb
  exact ⟨C, hC1, fun n hn π => hC_lb n hn π⟩

/-- **Random `3`-CNF `CDCL + Restarts` Exponential Lower Bound (`random_3cnf_cdcl_exp_lb_of_family`):**
specialization of `random_kcnf_cdcl_exp_lb_of_family` to `k = 3` and every integer density `Δ ≥ 6`. -/
theorem random_3cnf_cdcl_exp_lb_of_family {Δ : Nat} (hΔ : 6 ≤ Δ)
    (F_fam : (n : Nat) → KCNF n 3 (Δ * n))
    (hgood : ∀ n : Nat, randomKCNFDAGThreshold 3 Δ ≤ n → F_fam n ∈ goodRandomKCNFs n 3 Δ) :
    ∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
      ∀ π : CDCLRefutation (F_fam n).toCNF, 2 ^ (n / C) ≤ π.size := by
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
  exact random_kcnf_cdcl_exp_lb_of_family (by decide : 3 ≤ 3) hthresh F_fam hgood

/-! ## Section 3: Cutting Planes (`CP`) High-Width Lower Bound vs. Constant-Width Open Frontier -/

open Classical in
/-- **Hrubeš–Pudlák Logarithmic-Width Random `k`-CNF Cutting Planes Lower Bound
(`cp_log_width_random_kcnf_exp_lb`):**
packages the unconditional `2 ^ (hpParamT n₀ - 1)` Cutting Planes refutation size lower bound
at `k = hpParamK n₀ = Θ(log n₀)` and `m = hpParamM n₀ = Θ(n₀ · 2 ^ k)` (`112 ≤ n₀.log2`),
with bad/satisfiable formula fraction at most `2 ^ (- hpParamL n₀)`. -/
theorem cp_log_width_random_kcnf_exp_lb {n₀ : Nat} (hln : 112 ≤ Nat.log2 n₀) :
    have badAndSat := Finset.univ.filter fun F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀) =>
      ¬HrubesPudlakGoodKCNF n₀ F ∨ ∃ α, F.toCNF.eval α = true
    2 ^ hpParamL n₀ * badAndSat.card ≤
        Fintype.card (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) ∧
      ∀ F ∉ badAndSat,
        F.toCNF.Unsatisfiable ∧
        ∀ π : PNP.BoundedDepthFregeAndInterpolation.CPProof F.toCNF,
          2 ^ (hpParamT n₀ - 1) ≤ π.size := by
  have hhp := hrubes_pudlak_random_kcnf_cp_exp_lb hln
  dsimp only at hhp ⊢
  let badOurs : Finset (KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀)) :=
    Finset.univ.filter fun F => ¬HrubesPudlakGoodKCNF n₀ F ∨ ∃ α, F.toCNF.eval α = true
  have hmem_eq : ∀ F, F ∈ badOurs ↔
      (¬HrubesPudlakGoodKCNF n₀ F ∨ ∃ α, F.toCNF.eval α = true) := by
    intro F
    simp only [badOurs, Finset.mem_filter, Finset.mem_univ, true_and]
  have heq : badOurs =
      @Finset.filter _ (fun F => ¬HrubesPudlakGoodKCNF n₀ F ∨ ∃ α, F.toCNF.eval α = true)
        (Classical.decPred _) Finset.univ := by
    ext F
    simp only [hmem_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  change 2 ^ hpParamL n₀ * badOurs.card ≤ _ ∧ ∀ F ∉ badOurs, _
  rw [heq]
  exact hhp

/-- **Open Frontier — Constant-Width (`k = 3`) Random-CNF Cutting Planes Lower Bound
(`Random3CNFCPLowerBoundOpenProblem`):**
captures formally that proving high-probability `2^{Ω(n)}` Cutting Planes refutation size lower
bounds for linear-density random `3`-CNFs (`Δ ≥ 6`, matching the unconditional collapses proved
above for `DAGRes`, `TreeRes`, `CDCL + Restarts`, `PC_F`, `PCR_F`, `SoS`, and `SA`) remains open
in proof complexity beyond the logarithmic-width regime of `cp_log_width_random_kcnf_exp_lb`. -/
def Random3CNFCPLowerBoundOpenProblem : Prop :=
  ∃ Δ C : Nat, 6 ≤ Δ ∧ 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
    ∃ good : Finset (KCNF n 3 (Δ * n)),
      (Finset.univ \ good).card * n ≤ C * Fintype.card (KCNF n 3 (Δ * n)) ∧
      ∀ F ∈ good, F.toCNF.Unsatisfiable ∧
        ∀ π : PNP.BoundedDepthFregeAndInterpolation.CPProof F.toCNF, 2 ^ (n / C) ≤ π.size

/-! ## Section 4: Grand Random `k`-SAT & `3`-SAT Proof-Complexity Atlas -/

open Classical in
/-- **Grand Random `k`-SAT Proof-Complexity Atlas (`random_kcnf_proof_complexity_grand_atlas`):**
simultaneously synthesizes for every constant width `k ≥ 3`, every clause density above threshold
`(2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)`, and every `n ≥ max (randomKCNFDAGThreshold k Δ) (randomKCNFSOSThreshold k Δ)`:
1. **`O(1 / n)` Simultaneous Good Event (`goodRandomKPCs` = `goodRandomPCKCNFs n k Δ`):**
   `goodRandomPCKCNFs n k Δ ⊆ goodRandomKCNFs n k Δ`, unsatisfiable with probability
   `≥ 1 - 2 ^ (- (n / unsatDecayBase k Δ))`, and non-good fraction at most
   `goodRandomKCNFBadConst k Δ / n`;
2. **Simultaneous Constant-Width `2^{Ω(n)}` Proof-Complexity Collapse:**
   every `F_cnf ∈ goodRandomPCKCNFs n k Δ` simultaneously forces:
   - **`DAGRes` & `TreeRes`** (`Chvátal–Szemerédi 1988`, `BSW 2001`):
     width `≥ n / randomKCNFWidthConst k Δ`, `DAGRes` size `≥ 2 ^ (n / randomKCNFDAGSizeConst k Δ)`,
     and `TreeRes` size `≥ 2 ^ (n / randomKCNFWidthConst k Δ)`;
   - **All-Field `PC_F` & `PCR_F`** (`Ben-Sasson–Impagliazzo 2010`, *Comput. Complex.*):
     `PCR_F` size `≥ 2 ^ (n / pcrExpConst k Δ)` over **every** field `[Field F]` (plus `PC_F`/`PCR_F`
     degree `≥ n / pcDegConst k Δ + 1` once `16 * k ≤ expLinRadius k Δ n`);
   - **`SoS` & `SA`** (`Grigoriev 2001`, `Schoenebeck 2008`, `Atserias–Hakoniemi 2021`):
     `SoS` degree `> n / sosDegConst k Δ`, `SoS` monomial size `≥ 2 ^ (n / sosSAExpConst k Δ)`,
     `SA` degree `> n / sosDegConst k Δ`, and `SA` size (`termCount` & `size`) `≥ 2 ^ (n / sosSAExpConst k Δ)`;
3. **Expander-Sequence Lifting (`CDCL + Restarts` & `PC_F` / `AlgNS_F`):**
   along any family `F_fam` hitting `goodRandomPCKCNFs`, `CDCL + Restarts` (`cdclSystem`), `PCR_F`,
   `PC_F`, and `AlgNS_F` all require `2 ^ (n / C)` size for large `n`;
4. **Superlinear `BSW` Thresholds & `CP` Regime Boundary:**
   packages `bsw_density_exponent_thresholds` and the logarithmic-width `CP` bound
   `cp_log_width_random_kcnf_exp_lb` alongside `Random3CNFCPLowerBoundOpenProblem`. -/
theorem random_kcnf_proof_complexity_grand_atlas {n k Δ : Nat} (hk : 3 ≤ k)
    (hΔ_thresh : (2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ))
    (hn : max (randomKCNFDAGThreshold k Δ) (randomKCNFSOSThreshold k Δ) ≤ n) :
    (satKCNFs n k (Δ * n)).card * 2 ^ (n / unsatDecayBase k Δ) ≤ Fintype.card (KCNF n k (Δ * n)) ∧
    (Finset.univ \ goodRandomPCKCNFs n k Δ).card * n ≤
      goodRandomKCNFBadConst k Δ * Fintype.card (KCNF n k (Δ * n)) ∧
    (∀ F_cnf ∈ goodRandomPCKCNFs n k Δ,
      F_cnf.toCNF.Unsatisfiable ∧
      F_cnf ∈ goodRandomKCNFs n k Δ ∧
      (∀ π : DAGResProof F_cnf.toCNF,
        n / randomKCNFWidthConst k Δ ≤ π.width ∧
        2 ^ (n / randomKCNFDAGSizeConst k Δ) ≤ π.size) ∧
      (∀ t : TreeResProof F_cnf.toCNF,
        n / randomKCNFWidthConst k Δ ≤ treeResWidth t.tree ∧
        2 ^ (n / randomKCNFWidthConst k Δ) ≤ t.tree.size) ∧
      (∀ (F : Type) [Field F],
        (16 * k ≤ expLinRadius k Δ n →
          (∀ π : PNP.AlgebraicProofCore.PCProof F (F_cnf.toCNF.map (PNP.AlgebraicProofCore.clausePoly F)),
            n / pcDegConst k Δ + 1 ≤ π.deg) ∧
          (∀ π : PNP.AlgebraicProofCore.PCRProof F F_cnf.toCNF,
            n / pcDegConst k Δ + 1 ≤ π.deg)) ∧
        (∀ π : PNP.AlgebraicProofCore.PCRProof F F_cnf.toCNF,
          2 ^ (n / pcrExpConst k Δ) ≤ π.size)) ∧
      (∀ π : SoSProof F_cnf.toCNF,
        n / sosDegConst k Δ < π.degree ∧
        2 ^ (n / sosSAExpConst k Δ) ≤ π.monomialSize) ∧
      (∀ π : SAProof F_cnf.toCNF,
        n / sosDegConst k Δ < π.degree ∧
        2 ^ (n / sosSAExpConst k Δ) ≤ π.termCount ∧
        2 ^ (n / sosSAExpConst k Δ) ≤ π.size)) ∧
    (∀ (F_fam : (n' : Nat) → KCNF n' k (Δ * n')),
      (∀ n', 1 ≤ n' → F_fam n' ∈ goodRandomPCKCNFs n' k Δ) →
      (∃ C : Nat, 1 ≤ C ∧ ∀ n', C ≤ n' →
        ∀ π : CDCLRefutation (F_fam n').toCNF, 2 ^ (n' / C) ≤ π.size) ∧
      (∀ (F : Type) [Field F], ∃ C_F : Nat, 1 ≤ C_F ∧ ∀ n', C_F ≤ n' →
        (∀ π : PNP.AlgebraicProofCore.PCProof F ((F_fam n').toCNF.map (PNP.AlgebraicProofCore.clausePoly F)),
          2 ^ (n' / C_F) ≤ π.size) ∧
        (∀ π : PNP.AlgebraicProofCore.AlgNSRefutation F
            ((F_fam n').toCNF.map (PNP.AlgebraicProofCore.clausePoly F)),
          2 ^ (n' / C_F) ≤ π.size))) ∧
    (∀ n₀ : Nat, 112 ≤ Nat.log2 n₀ →
      ∀ F ∉ Finset.univ.filter (fun F : KCNF (n₀ + n₀) (hpParamK n₀) (hpParamM n₀) =>
          ¬HrubesPudlakGoodKCNF n₀ F ∨ ∃ α, F.toCNF.eval α = true),
        F.toCNF.Unsatisfiable ∧
        ∀ π : PNP.BoundedDepthFregeAndInterpolation.CPProof F.toCNF,
          2 ^ (hpParamT n₀ - 1) ≤ π.size) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hΔ_pos_R : (0 : ℝ) < (Δ : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hlog2_pos) hΔ_thresh
  have hΔ1 : 1 ≤ Δ := by
    by_contra h0
    have : Δ = 0 := by omega
    subst this
    norm_num at hΔ_pos_R
  have hM0_pos : 1 ≤ expM0 k Δ := by
    have h1 : 1 ≤ (k - 1) ^ k := Nat.one_le_pow k (k - 1) (by omega)
    have h3 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by omega)
    have hb : 1 ≤ expConcBase k * Δ :=
      Nat.mul_pos (Nat.mul_pos (by omega) h1) hΔ1
    exact Nat.one_le_pow 8 _ hb
  have hn_dag : randomKCNFDAGThreshold k Δ ≤ n := le_trans (le_max_left _ _) hn
  have hn_sos : randomKCNFSOSThreshold k Δ ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by
    have : 1 ≤ randomKCNFDAGThreshold k Δ := by
      dsimp only [randomKCNFDAGThreshold]
      exact Nat.mul_pos (Nat.mul_pos (by omega) hM0_pos) (by omega)
    omega
  obtain ⟨hcs_good, hsat, _⟩ := chvatal_szemeredi_random_kcnf_dagRes_exp_lb hk hΔ_thresh hn_dag
  obtain ⟨hsos_good, _⟩ := random_kcnf_sos_sa_exp_lb hk hΔ_thresh hn_sos
  obtain ⟨hbad_pc, hpc_good⟩ := random_kcnf_pcr_exp_lb_all_fields hn1 hk hΔ_thresh
  refine ⟨hsat, hbad_pc, fun F_cnf hF => ?_, fun F_fam hfam => ?_, fun n₀ hn₀ F hF => ?_⟩
  · obtain ⟨hunsat, hgood, hpcF⟩ := hpc_good F_cnf hF
    obtain ⟨_, hdagF, htreeF⟩ := hcs_good F_cnf hgood
    obtain ⟨_, hsosF, hsaF⟩ := hsos_good F_cnf hgood
    exact ⟨hunsat, hgood, hdagF, htreeF, hpcF, hsosF, hsaF⟩
  · have hgood_kcnf : ∀ n', randomKCNFDAGThreshold k Δ ≤ n' → F_fam n' ∈ goodRandomKCNFs n' k Δ := by
      intro n' hn'
      have hn'1 : 1 ≤ n' := by
        have : 1 ≤ randomKCNFDAGThreshold k Δ := by
          dsimp only [randomKCNFDAGThreshold]
          exact Nat.mul_pos (Nat.mul_pos (by omega) hM0_pos) (by omega)
        omega
      exact ((random_kcnf_pcr_exp_lb_all_fields hn'1 hk hΔ_thresh).2 (F_fam n') (hfam n' hn'1)).2.1
    refine ⟨random_kcnf_cdcl_exp_lb_of_family hk hΔ_thresh F_fam hgood_kcnf,
      (random_kcnf_pc_algns_exp_lb_of_family hk hΔ_thresh F_fam hfam).2⟩
  · exact (cp_log_width_random_kcnf_exp_lb hn₀).2 F hF

/-- **Grand Random `3`-SAT Proof-Complexity Atlas (`random_3cnf_proof_complexity_grand_atlas`):**
specializes `random_kcnf_proof_complexity_grand_atlas` cleanly to `k = 3` and every integer density
`Δ ≥ 6` (`8 * Real.log 2 < 6 ≤ Δ`), uniting `DAGRes`, `TreeRes`, `CDCL + Restarts`, all-field
`PC_F` / `PCR_F` / `AlgNS_F`, `SoS`, and `SA` `2^{Ω(n)}` collapses above `6 * n` clauses alongside
the `Θ(log n)` Cutting Planes bound. -/
theorem random_3cnf_proof_complexity_grand_atlas {n Δ : Nat} (hΔ : 6 ≤ Δ)
    (hn : max (randomKCNFDAGThreshold 3 Δ) (randomKCNFSOSThreshold 3 Δ) ≤ n) :
    (satKCNFs n 3 (Δ * n)).card * 2 ^ (n / unsatDecayBase 3 Δ) ≤ Fintype.card (KCNF n 3 (Δ * n)) ∧
    (Finset.univ \ goodRandomPCKCNFs n 3 Δ).card * n ≤
      goodRandomKCNFBadConst 3 Δ * Fintype.card (KCNF n 3 (Δ * n)) ∧
    (∀ F_cnf ∈ goodRandomPCKCNFs n 3 Δ,
      F_cnf.toCNF.Unsatisfiable ∧
      F_cnf ∈ goodRandomKCNFs n 3 Δ ∧
      (∀ π : DAGResProof F_cnf.toCNF,
        n / randomKCNFWidthConst 3 Δ ≤ π.width ∧
        2 ^ (n / randomKCNFDAGSizeConst 3 Δ) ≤ π.size) ∧
      (∀ t : TreeResProof F_cnf.toCNF,
        n / randomKCNFWidthConst 3 Δ ≤ treeResWidth t.tree ∧
        2 ^ (n / randomKCNFWidthConst 3 Δ) ≤ t.tree.size) ∧
      (∀ (F : Type) [Field F],
        (48 ≤ expLinRadius 3 Δ n →
          (∀ π : PNP.AlgebraicProofCore.PCProof F (F_cnf.toCNF.map (PNP.AlgebraicProofCore.clausePoly F)),
            n / pcDegConst 3 Δ + 1 ≤ π.deg) ∧
          (∀ π : PNP.AlgebraicProofCore.PCRProof F F_cnf.toCNF,
            n / pcDegConst 3 Δ + 1 ≤ π.deg)) ∧
        (∀ π : PNP.AlgebraicProofCore.PCRProof F F_cnf.toCNF,
          2 ^ (n / pcrExpConst 3 Δ) ≤ π.size)) ∧
      (∀ π : SoSProof F_cnf.toCNF,
        n / sosDegConst 3 Δ < π.degree ∧
        2 ^ (n / sosSAExpConst 3 Δ) ≤ π.monomialSize) ∧
      (∀ π : SAProof F_cnf.toCNF,
        n / sosDegConst 3 Δ < π.degree ∧
        2 ^ (n / sosSAExpConst 3 Δ) ≤ π.termCount ∧
        2 ^ (n / sosSAExpConst 3 Δ) ≤ π.size)) ∧
    (∀ (F_fam : (n' : Nat) → KCNF n' 3 (Δ * n')),
      (∀ n', 1 ≤ n' → F_fam n' ∈ goodRandomPCKCNFs n' 3 Δ) →
      (∃ C : Nat, 1 ≤ C ∧ ∀ n', C ≤ n' →
        ∀ π : CDCLRefutation (F_fam n').toCNF, 2 ^ (n' / C) ≤ π.size) ∧
      (∀ (F : Type) [Field F], ∃ C_F : Nat, 1 ≤ C_F ∧ ∀ n', C_F ≤ n' →
        (∀ π : PNP.AlgebraicProofCore.PCProof F ((F_fam n').toCNF.map (PNP.AlgebraicProofCore.clausePoly F)),
          2 ^ (n' / C_F) ≤ π.size) ∧
        (∀ π : PNP.AlgebraicProofCore.AlgNSRefutation F
            ((F_fam n').toCNF.map (PNP.AlgebraicProofCore.clausePoly F)),
          2 ^ (n' / C_F) ≤ π.size))) := by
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
  have hmain := random_kcnf_proof_complexity_grand_atlas (by decide : 3 ≤ 3) hthresh hn
  refine ⟨hmain.1, hmain.2.1, fun F_cnf hF => ?_, hmain.2.2.2.1⟩
  have hrow := hmain.2.2.1 F_cnf hF
  refine ⟨hrow.1, hrow.2.1, hrow.2.2.1, hrow.2.2.2.1, fun F _ => ?_, hrow.2.2.2.2.2.1, hrow.2.2.2.2.2.2⟩
  exact ⟨fun h48 => (hrow.2.2.2.2.1 F).1 (by omega), (hrow.2.2.2.2.1 F).2⟩

end PNP.RandomSATProofComplexityAtlas


