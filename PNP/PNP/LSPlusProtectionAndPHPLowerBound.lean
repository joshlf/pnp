/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CliqueCardinalityLSPlusSeparation
import PNP.ExpanderSoSLowerBounds

/-!
# `LS₊` Semidefinite Moment-Matrix Protection, `Ω(n)` Round Lower Bounds & `PHP_n` Dichotomy

This module completes the lower-bound and structural protection theory for semidefinite
Lovász–Schrijver (`LS₊`):

1. **Constructive Rational PSD Matrices, `L D Lᵀ` Factorization & `N_+(K)` Protection:**
   - Defines rational quadratic forms `quadForm Y v`, symmetric bilinear forms `bilinForm Y u v`,
     the constructive rational positive-semidefinite predicate `IsRatSOSPSD Y`, and explicit
     Schur-complement rational factorization `LDLTFactorization Y` (`L` unit lower triangular,
     `D ≥ 0`), proving `isRatSOSPSD_iff_exists_ldlt` purely constructively over `ℚ`.
   - Defines `PSDProtectionWitness K Y y` (`LSProtected K Y y` plus `IsRatSOSPSD Y`) and the
     inductive matrix operator `LSPlusMatPolytope r P` (`N_+^r(P)`), proves the exact bilinear
     identity `evalMomentQ_mul_eq_bilinForm`, and establishes full `LS₊` round soundness
     (`lsPlusDeriv_sound_lsPlusMatPolytope`, `lsPlusMatPolytope_subset_lsPlusPolytope`, and
     `lsPlusCNFProof_sound_lsPlusMatPolytope`).

2. **Unconditional `Ω(n)`-Round `LS₊` Lower Bounds (`allCubeCNF`, `unsatParityCNF`, Expander Tseitin):**
   - Constructs the explicit rank-`1` plus non-negative diagonal PSD moment matrix `prodMomentMat x`
     on half-integral faces `HalfFace (k + 2)` (`LSPlusMatPolytope k P x`), yielding unconditional
     `n - 1` `LS₊` round lower bounds on both `allCubeCNF n` (`allCubeCNF_lsPlus_linear_round_lb`)
     and `unsatParityCNF n` (`unsatParityCNF_lsPlus_linear_round_lb`) for `n ≥ 2`.
   - Converts any `SoSPseudoExpectation D cnf` with `2 * r + 2 ≤ D` into an explicit
     `LSPlusMatPolytope r (cnfToPolySystem cnf)` survival witness (`sosPseudo_to_lsPlusMatPolytope`),
     and lifts the Grigoriev–Schoenebeck expander lower bound to an unconditional `Ω(n)`-round `LS₊`
     lower bound on `explicitExpanderMat n` (`lsPlus_expander_tseitin_linear_round_lb`).

3. **Exact `N_+(PHP_n) = ∅` Impossibility & 4-Way `PHP_n` Rank Dichotomy:**
   - Proves `php_has_no_psd_protection_witness`: no `FracSol (cnfToPolySystem (phpCNF n))` point
     admits a `PSDProtectionWitness`, forcing `LSPlusMatPolytope r (cnfToPolySystem (phpCNF n)) = ∅`
     for every `r ≥ 1` (`php_lsPlusMatPolytope_empty`), even though `N^r(PHP_n)` survives `n - 2`
     linear `LS` rounds.
   - Synthesizes the full 4-paradigm separation `php_lsPlus_vs_ls_and_cg` contrasting `LS₊`
     (`1` round, `O(n³)`), Chvátal–Gomory / Cutting Planes (`O(log n)` rank), linear `LS`
     (`n - 1` rounds), and `TreeSA` (`2^{n - 1}` size).

## Literature & Prior-Art Context

- **Lovász–Schrijver `N_+(K)` & Protection:** Lovász & Schrijver (1991) introduced the
  semidefinite lift-and-project operator `N_+(K)` and established `1`-round refutation vs `Ω(n)`
  round lower bounds across `0/1` polytopes.
- **Tseitin & Hypercube `LS₊` Lower Bounds:** Grigoriev (2001) and Schoenebeck (2008) established
  linear `SoS` degree lower bounds implying `Ω(n)` `LS₊` round lower bounds on Tseitin expanders;
  hypercube / parity CNFs preserve half-integral product moments for `n - 2` `LS₊` rounds.
- **Pigeonhole `PHP_n` Dichotomy:** Grigoriev, Hirsch & Pasechnik (2002) proved `1`-round `O(n³)`
  refutation of `PHP_n` in `LS₊` (here matched by `N_+(PHP_n) = ∅`), separating `LS₊` from
  `O(log n)`-rank `CG` and `Ω(n)`-round `LS`.
- **Lean 4 semidefinite and proof-complexity context:** Builds directly on `PNP.LovaszSchrijverPSDCore`,
  `PNP.CliqueCardinalityLSPlusSeparation`, `PNP.ChvatalGomoryRankBounds`, and
  `PNP.ExpanderSoSLowerBounds`, alongside open-source Lean 4 prior art including
  `cslib-community/cslib-frontier` (`LovaszTheta.lean`, `SumOfSquares/*`) and
  `open-goat/pequalnp-proofs` (`Defs/SearchSoS.lean`).
-/

namespace PNP.LSPlusProtectionAndPHPLowerBound

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Classical
open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons)
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.SoSAndSheraliAdamsAtlas (qmlPoly_equiv_of_forall_eval)
open PNP.ChvatalGomoryRankCore hiding ratSum ratSum_nil ratSum_cons ratSum_append ratSum_map
  ratSum_congr ratSum_add ratSum_mul_left ratSum_mul_right ratSum_const ratSum_zero ratSum_comm
  ratSum_nonneg_of_forall
open PNP.ChvatalGomoryRankBounds
open PNP.LovaszSchrijverPSDCore
open PNP.SheraliAdamsPHPLowerBound
open PNP.CliqueCardinalityLSPlusSeparation
open PNP.ExpanderSoSLowerBounds (explicitExpander_sos_degree_lb explicitExpander_sos_pseudoExpectation
  boundaryExpander_sos_pseudoExpectation)
open PNP.ABSRWGenerator (explicitExpanderMat explicitExpanderMat_boundary_expander
  explicitExpanderMat_rowWeight_le_8 f2_inconsistent_has_dual_cert)
open PNP.AC02FregeWRPBarrier (f2LinearSystemCNF f2LinearSystemCNF_eval_iff
  f2LinearSystem_unsat_of_dual_cert)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2MatVec)

/-! ## Section 1: Constructive Rational PSD Matrices, `L D Lᵀ` Factorization & `N_+(K)` Protection -/

private theorem cgRatSum_eq_ratSum {α : Type} (xs : List α) (f : α → ℚ) :
    PNP.ChvatalGomoryRankCore.ratSum xs f = ratSum xs f := by
  induction xs with
  | nil => rfl
  | cons x rest ih => rw [PNP.ChvatalGomoryRankCore.ratSum_cons, ratSum_cons, ih]

private theorem ratSum_neg {α : Type} (xs : List α) (f : α → ℚ) :
    ratSum xs (fun x => -f x) = -ratSum xs f := by
  induction xs with
  | nil => simp
  | cons x rest ih => rw [ratSum_cons, ratSum_cons, ih]; ring

private theorem ratSum_ite_eq_of_nodup {α : Type} [DecidableEq α]
    {xs : List α} (hnd : xs.Nodup) {u : α} (hm : u ∈ xs) (g : α → ℚ) :
    ratSum xs (fun v => if v = u then g v else 0) = g u := by
  induction xs with
  | nil => cases hm
  | cons y ys ih =>
      obtain ⟨hyn, hys⟩ := List.nodup_cons.mp hnd
      rw [ratSum_cons]
      rcases List.mem_cons.mp hm with rfl | hmy
      · have hz : ratSum ys (fun v => if v = u then g v else 0) = 0 :=
          ratSum_zero_of_all fun w hw => by have hne : w ≠ u := fun e => hyn (e ▸ hw); simp [hne]
        rw [hz, add_zero]
        simp
      · have hne : y ≠ u := fun e => hyn (e ▸ hmy)
        simp [hne, ih hys hmy]

private theorem ratSum_finRange_succ {m : Nat} (f : Fin (m + 1) → ℚ) :
    ratSum (List.finRange (m + 1)) f =
      f 0 + ratSum (List.finRange m) (fun i => f i.succ) := by
  rw [List.finRange_succ, ratSum_cons, ratSum_map]

private theorem ratSum_comm_list {α β : Type} (xs : List α) (ys : List β) (f : α → β → ℚ) :
    ratSum xs (fun x => ratSum ys (fun y => f x y)) =
      ratSum ys (fun y => ratSum xs (fun x => f x y)) := by
  induction xs with
  | nil =>
      rw [ratSum_nil]
      exact (ratSum_zero_of_all fun _ _ => ratSum_nil _).symm
  | cons x rest ih =>
      rw [ratSum_cons, ih, ← ratSum_add]
      refine ratSum_congr fun y _ => by rw [ratSum_cons]

private theorem ratSum_sub {α : Type} (xs : List α) (f g : α → ℚ) :
    ratSum xs (fun x => f x - g x) = ratSum xs f - ratSum xs g := by
  have h : ratSum xs (fun x => f x + -g x) = ratSum xs f + ratSum xs (fun x => -g x) :=
    ratSum_add xs f (fun x => -g x)
  simpa [sub_eq_add_neg, ratSum_neg] using h

private theorem ratSum_mul_self_nonneg {α : Type} (xs : List α) (f : α → ℚ)
    (w : α → ℚ) (hw : ∀ x ∈ xs, 0 ≤ w x) :
    0 ≤ ratSum xs (fun x => w x * (f x * f x)) := by
  refine ratSum_nonneg fun x hx => ?_
  exact mul_nonneg (hw x hx) (mul_self_nonneg (f x))

private theorem ratSum_le_of_all {α : Type} {xs : List α} {f g : α → ℚ}
    (h : ∀ x ∈ xs, f x ≤ g x) : ratSum xs f ≤ ratSum xs g := by
  have hdiff : 0 ≤ ratSum xs (fun x => g x - f x) :=
    ratSum_nonneg fun x hx => sub_nonneg.mpr (h x hx)
  rw [ratSum_sub] at hdiff
  linarith

private theorem ratSum_const_local {α : Type} (xs : List α) (c : ℚ) :
    ratSum xs (fun _ => c) = (xs.length : ℚ) * c := by
  induction xs with
  | nil => simp [ratSum_nil]
  | cons _ rest ih => simp [ratSum_cons, ih]; ring

private theorem qmlSemDeg_one_le {n : Nat} : qmlSemDeg (QMLPoly.one n) ≤ 1 := by
  rw [qmlSemDeg_le_iff]
  intro m hm
  unfold QMLPoly.one QMLPoly.coeff at hm
  simp only [ratSum_cons, ratSum_nil, add_zero] at hm
  split_ifs at hm with heq
  · subst heq; simp [Monomial.one, Monomial.deg]
  · contradiction

private theorem qmlSemDeg_add_le {n : Nat} (p q : QMLPoly n) :
    qmlSemDeg (p.add q) ≤ max (qmlSemDeg p) (qmlSemDeg q) := by
  rw [qmlSemDeg_le_iff]
  intro m hm
  rw [QMLPoly.coeff_add] at hm
  by_cases hp : p.coeff m = 0
  · rw [hp, zero_add] at hm
    exact le_trans ((qmlSemDeg_le_iff q _).mp le_rfl m hm) (le_max_right _ _)
  · exact le_trans ((qmlSemDeg_le_iff p _).mp le_rfl m hp) (le_max_left _ _)

private theorem qmlSemDeg_scale_le {n : Nat} (c : ℚ) (p : QMLPoly n) :
    qmlSemDeg (p.scale c) ≤ qmlSemDeg p := by
  rw [qmlSemDeg_le_iff]
  intro m hm
  rw [QMLPoly.coeff_scale] at hm
  have hp : p.coeff m ≠ 0 := fun e => hm (by simp [e])
  exact (qmlSemDeg_le_iff p _).mp le_rfl m hp

/-- Rational bilinear form `uᵀ Y v` over `Fin m`. -/
def bilinForm {m : Nat} (Y : Fin m → Fin m → ℚ) (u v : Fin m → ℚ) : ℚ :=
  ratSum (List.finRange m) (fun i => u i * ratSum (List.finRange m) (fun j => Y i j * v j))

/-- Rational quadratic form `vᵀ Y v` over `Fin m`. -/
def quadForm {m : Nat} (Y : Fin m → Fin m → ℚ) (v : Fin m → ℚ) : ℚ :=
  bilinForm Y v v

/-- Symmetry of `bilinForm Y u v` when `Y` is symmetric. -/
theorem bilinForm_symm {m : Nat} {Y : Fin m → Fin m → ℚ}
    (hsym : ∀ i j : Fin m, Y i j = Y j i) (u v : Fin m → ℚ) :
    bilinForm Y u v = bilinForm Y v u := by
  dsimp only [bilinForm]
  have h1 : ratSum (List.finRange m) (fun i => u i * ratSum (List.finRange m) (fun j => Y i j * v j)) =
      ratSum (List.finRange m) (fun i => ratSum (List.finRange m) (fun j => u i * (Y i j * v j))) :=
    ratSum_congr fun i _ => (ratSum_mul_left (u i) (List.finRange m) _).symm
  have h2 : ratSum (List.finRange m) (fun j => v j * ratSum (List.finRange m) (fun i => Y j i * u i)) =
      ratSum (List.finRange m) (fun j => ratSum (List.finRange m) (fun i => v j * (Y j i * u i))) :=
    ratSum_congr fun j _ => (ratSum_mul_left (v j) (List.finRange m) _).symm
  rw [h1, h2, ratSum_comm_list]
  refine ratSum_congr fun j _ => ratSum_congr fun i _ => ?_
  rw [hsym i j]
  ring

private theorem quadForm_finRange_succ {m : Nat} (Y : Fin (m + 1) → Fin (m + 1) → ℚ)
    (v₀ : ℚ) (w : Fin m → ℚ) :
    quadForm Y (Fin.cases v₀ w) =
      v₀ * (Y 0 0 * v₀ + ratSum (List.finRange m) (fun j => Y 0 j.succ * w j)) +
      ratSum (List.finRange m) (fun i =>
        w i * (Y i.succ 0 * v₀ + ratSum (List.finRange m) (fun j => Y i.succ j.succ * w j))) := by
  dsimp only [quadForm, bilinForm]
  rw [ratSum_finRange_succ]
  congr 1
  · simp only [Fin.cases_zero]
    rw [ratSum_finRange_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]
  · refine ratSum_congr fun i _ => ?_
    simp only [Fin.cases_succ]
    rw [ratSum_finRange_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]

/-- Constructive rational positive semidefiniteness `∀ v, 0 ≤ vᵀ Y v`. -/
def IsRatSOSPSD {m : Nat} (Y : Fin m → Fin m → ℚ) : Prop :=
  ∀ v : Fin m → ℚ, 0 ≤ quadForm Y v

/-- Nonnegative matrix addition preserves `IsRatSOSPSD`. -/
theorem isRatSOSPSD_add {m : Nat} {Y₁ Y₂ : Fin m → Fin m → ℚ}
    (h1 : IsRatSOSPSD Y₁) (h2 : IsRatSOSPSD Y₂) :
    IsRatSOSPSD (fun i j => Y₁ i j + Y₂ i j) := by
  intro v
  have hsum : quadForm (fun i j => Y₁ i j + Y₂ i j) v = quadForm Y₁ v + quadForm Y₂ v := by
    dsimp only [quadForm, bilinForm]
    rw [← ratSum_add]
    refine ratSum_congr fun i _ => ?_
    have hin : ratSum (List.finRange m) (fun j => (Y₁ i j + Y₂ i j) * v j) =
        ratSum (List.finRange m) (fun j => Y₁ i j * v j) +
        ratSum (List.finRange m) (fun j => Y₂ i j * v j) := by
      rw [← ratSum_add]; exact ratSum_congr fun j _ => by ring
    rw [hin]
    ring
  rw [hsum]
  exact add_nonneg (h1 v) (h2 v)

/-- Every scaled rank-`1` outer product `c * (u i * u j)` (`0 ≤ c`) is `IsRatSOSPSD`. -/
theorem isRatSOSPSD_rankOne {m : Nat} (c : ℚ) (hc : 0 ≤ c) (u : Fin m → ℚ) :
    IsRatSOSPSD (fun i j => c * (u i * u j)) := by
  intro v
  let s := ratSum (List.finRange m) (fun j => u j * v j)
  have hq : quadForm (fun i j => c * (u i * u j)) v = c * (s * s) := by
    dsimp only [quadForm, bilinForm, s]
    have hcon : ∀ i : Fin m,
        v i * ratSum (List.finRange m) (fun j => c * (u i * u j) * v j) =
        c * (u i * v i) * ratSum (List.finRange m) (fun j => u j * v j) := by
      intro i
      have hmul : ratSum (List.finRange m) (fun j => c * (u i * u j) * v j) =
          c * u i * ratSum (List.finRange m) (fun j => u j * v j) := by
        rw [← ratSum_mul_left]
        exact ratSum_congr fun j _ => by ring
      rw [hmul]
      ring
    rw [ratSum_congr (fun i _ => hcon i), ← ratSum_mul_right, ← ratSum_mul_left]
    exact ratSum_congr fun i _ => by ring
  rw [hq]
  exact mul_nonneg hc (mul_self_nonneg s)

/-- Any nonnegative diagonal matrix `diag d` (`0 ≤ d i`) is `IsRatSOSPSD`. -/
theorem isRatSOSPSD_diag {m : Nat} (d : Fin m → ℚ) (hd : ∀ i : Fin m, 0 ≤ d i) :
    IsRatSOSPSD (fun i j => if i = j then d i else 0) := by
  intro v
  have hq : quadForm (fun i j => if i = j then d i else 0) v =
      ratSum (List.finRange m) (fun i => d i * (v i * v i)) := by
    dsimp only [quadForm, bilinForm]
    refine ratSum_congr fun i _ => ?_
    have hin : ratSum (List.finRange m) (fun j => (if i = j then d i else 0) * v j) =
        ratSum (List.finRange m) (fun j => if j = i then d i * v j else 0) :=
      ratSum_congr fun j _ => by
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, Ne.symm hji]
    rw [hin, ratSum_ite_eq_of_nodup (List.nodup_finRange m) (List.mem_finRange i)]
    ring
  rw [hq]
  exact ratSum_mul_self_nonneg (List.finRange m) v d (fun i _ => hd i)

/-- Explicit rational `L D Lᵀ` Cholesky factorization of a symmetric matrix `Y : Fin m → Fin m → ℚ`,
with unit lower-triangular `L` and nonnegative diagonal `D ≥ 0`. -/
structure LDLTFactorization {m : Nat} (Y : Fin m → Fin m → ℚ) where
  -- Nonnegative diagonal entries `D k ≥ 0`.
  D : Fin m → ℚ
  -- Unit lower-triangular entries `L i j` (`L i i = 1`, `L i j = 0` for `i < j`).
  L : Fin m → Fin m → ℚ
  -- Nonnegativity of `D`.
  D_nonneg : ∀ k : Fin m, 0 ≤ D k
  -- Unit diagonal property `L i i = 1`.
  L_diag : ∀ i : Fin m, L i i = 1
  -- Strict lower-triangularity `L i j = 0` for `i < j`.
  L_lower : ∀ i j : Fin m, i.val < j.val → L i j = 0
  -- Exact rational factorization `Y = L D Lᵀ`.
  factor : ∀ i j : Fin m, Y i j = ratSum (List.finRange m) (fun k => L i k * D k * L j k)

/-- Evaluating `quadForm Y v` along an `LDLTFactorization Y` gives `∑ k, D k * ((Lᵀ v)_k)²`. -/
theorem ldlt_quadForm_eq {m : Nat} {Y : Fin m → Fin m → ℚ} (F : LDLTFactorization Y)
    (v : Fin m → ℚ) :
    quadForm Y v = ratSum (List.finRange m) (fun k =>
      F.D k * (ratSum (List.finRange m) (fun i => F.L i k * v i) *
        ratSum (List.finRange m) (fun j => F.L j k * v j))) := by
  dsimp only [quadForm, bilinForm]
  have h1 : ratSum (List.finRange m) (fun i => v i * ratSum (List.finRange m) (fun j => Y i j * v j)) =
      ratSum (List.finRange m) (fun i => ratSum (List.finRange m) (fun k =>
        F.D k * (F.L i k * v i) * ratSum (List.finRange m) (fun j => F.L j k * v j))) := by
    refine ratSum_congr fun i _ => ?_
    have hin : ratSum (List.finRange m) (fun j => Y i j * v j) =
        ratSum (List.finRange m) (fun k =>
          F.D k * F.L i k * ratSum (List.finRange m) (fun j => F.L j k * v j)) := by
      have hfac : ratSum (List.finRange m) (fun j => Y i j * v j) =
          ratSum (List.finRange m) (fun j =>
            ratSum (List.finRange m) (fun k => F.L i k * F.D k * F.L j k * v j)) := by
        refine ratSum_congr fun j _ => ?_
        rw [F.factor i j, ← ratSum_mul_right]
      rw [hfac, ratSum_comm_list]
      refine ratSum_congr fun k _ => ?_
      have hr : ratSum (List.finRange m) (fun j => F.L i k * F.D k * F.L j k * v j) =
          F.D k * F.L i k * ratSum (List.finRange m) (fun j => F.L j k * v j) := by
        rw [← ratSum_mul_left]
        refine ratSum_congr fun j _ => by ring
      exact hr
    rw [hin, ← ratSum_mul_left]
    refine ratSum_congr fun k _ => by ring
  rw [h1, ratSum_comm_list]
  refine ratSum_congr fun k _ => ?_
  have h2 : ratSum (List.finRange m) (fun i =>
      F.D k * (F.L i k * v i) * ratSum (List.finRange m) (fun j => F.L j k * v j)) =
      F.D k * (ratSum (List.finRange m) (fun i => F.L i k * v i) *
        ratSum (List.finRange m) (fun j => F.L j k * v j)) := by
    let S := ratSum (List.finRange m) (fun j => F.L j k * v j)
    have hmul : ratSum (List.finRange m) (fun i => F.D k * (F.L i k * v i) * S) =
        F.D k * S * ratSum (List.finRange m) (fun i => F.L i k * v i) := by
      rw [← ratSum_mul_left]
      exact ratSum_congr fun i _ => by ring
    dsimp only [S] at hmul
    rw [hmul]
    ring
  exact h2

/-- Any matrix admitting an `LDLTFactorization Y` is `IsRatSOSPSD Y`. -/
theorem ldlt_implies_isRatSOSPSD {m : Nat} {Y : Fin m → Fin m → ℚ} (F : LDLTFactorization Y) :
    IsRatSOSPSD Y := by
  intro v
  rw [ldlt_quadForm_eq F v]
  exact ratSum_mul_self_nonneg (List.finRange m)
    (fun k => ratSum (List.finRange m) (fun i => F.L i k * v i)) F.D (fun k _ => F.D_nonneg k)

/-- Every symmetric `IsRatSOSPSD` rational matrix admits an explicit `LDLTFactorization` over `ℚ`
by constructive Schur-complement induction. -/
theorem isRatSOSPSD_implies_ldlt : ∀ {m : Nat} (Y : Fin m → Fin m → ℚ),
    (∀ i j : Fin m, Y i j = Y j i) → IsRatSOSPSD Y → Nonempty (LDLTFactorization Y)
  | 0, _, _, _ =>
      ⟨{ D := Fin.elim0
         L := fun i => Fin.elim0 i
         D_nonneg := fun i => Fin.elim0 i
         L_diag := fun i => Fin.elim0 i
         L_lower := fun i => Fin.elim0 i
         factor := fun i => Fin.elim0 i }⟩
  | m' + 1, Y, hsym, hpsd => by
      have h00_nonneg : 0 ≤ Y 0 0 := by
        have hv := hpsd (Fin.cases 1 (fun _ => 0))
        rw [quadForm_finRange_succ] at hv
        have hz : ratSum (List.finRange m') (fun j => Y 0 j.succ * (0 : ℚ)) = 0 :=
          ratSum_zero_of_all fun _ _ => mul_zero _
        have hz2 : ratSum (List.finRange m') (fun i => (0 : ℚ) *
            (Y i.succ 0 * 1 + ratSum (List.finRange m') (fun j => Y i.succ j.succ * 0))) = 0 :=
          ratSum_zero_of_all fun _ _ => zero_mul _
        rw [hz, hz2] at hv
        linarith
      rcases eq_or_lt_of_le h00_nonneg with h00_eq | h00_pos
      · have hcol0 : ∀ i : Fin m', Y 0 i.succ = 0 := by
          intro i
          by_contra hne
          let C : ℚ := -(Y i.succ i.succ + 1) / (2 * Y 0 i.succ)
          let w : Fin m' → ℚ := fun j => if j = i then 1 else 0
          have hv := hpsd (Fin.cases C w)
          rw [quadForm_finRange_succ] at hv
          have hw1 : ratSum (List.finRange m') (fun j => Y 0 j.succ * w j) = Y 0 i.succ := by
            have hcon : ∀ j : Fin m', Y 0 j.succ * w j = if j = i then Y 0 j.succ else 0 := by
              intro j; dsimp only [w]; split_ifs <;> ring
            rw [ratSum_congr (fun j _ => hcon j),
              ratSum_ite_eq_of_nodup (List.nodup_finRange m') (List.mem_finRange i)]
          have hw2 : ratSum (List.finRange m') (fun k => w k *
              (Y k.succ 0 * C + ratSum (List.finRange m') (fun j => Y k.succ j.succ * w j))) =
              Y i.succ 0 * C + Y i.succ i.succ := by
            have hin : ∀ k : Fin m',
                ratSum (List.finRange m') (fun j => Y k.succ j.succ * w j) = Y k.succ i.succ := by
              intro k
              have hcon : ∀ j : Fin m',
                  Y k.succ j.succ * w j = if j = i then Y k.succ j.succ else 0 := by
                intro j; dsimp only [w]; split_ifs <;> ring
              rw [ratSum_congr (fun j _ => hcon j),
                ratSum_ite_eq_of_nodup (List.nodup_finRange m') (List.mem_finRange i)]
            have hcon : ∀ k : Fin m',
                w k * (Y k.succ 0 * C + ratSum (List.finRange m') (fun j => Y k.succ j.succ * w j)) =
                  if k = i then Y k.succ 0 * C + Y k.succ i.succ else 0 := by
              intro k
              rw [hin k]
              dsimp only [w]
              split_ifs <;> ring
            rw [ratSum_congr (fun k _ => hcon k),
              ratSum_ite_eq_of_nodup (List.nodup_finRange m') (List.mem_finRange i)]
          rw [← h00_eq, hw1, hw2, ← hsym 0 i.succ] at hv
          have h2ne : 2 * Y 0 i.succ ≠ 0 := mul_ne_zero (by norm_num) hne
          have hval : C * (0 * C + Y 0 i.succ) + (Y 0 i.succ * C + Y i.succ i.succ) = -1 := by
            dsimp only [C]
            field_simp [h2ne]
            ring
          linarith
        have hsym' : ∀ i j : Fin m', Y i.succ j.succ = Y j.succ i.succ :=
          fun i j => hsym i.succ j.succ
        have hpsd' : IsRatSOSPSD (fun i j : Fin m' => Y i.succ j.succ) := by
          intro w
          have hv := hpsd (Fin.cases 0 w)
          rw [quadForm_finRange_succ] at hv
          simpa [quadForm, bilinForm] using hv
        obtain ⟨F'⟩ := isRatSOSPSD_implies_ldlt (fun i j : Fin m' => Y i.succ j.succ) hsym' hpsd'
        refine ⟨{ D := Fin.cases 0 F'.D
                  L := Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (F'.L i))
                  D_nonneg := Fin.cases (le_refl 0) F'.D_nonneg
                  L_diag := Fin.cases (by simp) (fun i => by simp [F'.L_diag i])
                  L_lower := fun i j hlt => by
                    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
                      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
                    · simp at hlt
                    · simp
                    · simp at hlt
                    · simpa using F'.L_lower i' j' (by simpa using hlt)
                  factor := fun i j => by
                    rw [ratSum_finRange_succ]
                    refine Fin.cases
                      (Fin.cases (by
                        have hz : ratSum (List.finRange m') (fun k => (0 : ℚ) * F'.D k * 0) = 0 :=
                          ratSum_zero_of_all fun _ _ => by ring
                        simpa [← h00_eq] using hz.symm)
                        (fun j' => by
                          have hz : ratSum (List.finRange m') (fun k => (0 : ℚ) * F'.D k * F'.L j' k) = 0 :=
                            ratSum_zero_of_all fun _ _ => by ring
                          simpa [hcol0 j'] using hz.symm) j)
                      (fun i' => Fin.cases (by
                        have hz : ratSum (List.finRange m') (fun k => F'.L i' k * F'.D k * 0) = 0 :=
                          ratSum_zero_of_all fun _ _ => by ring
                        simpa [hsym i'.succ 0, hcol0 i'] using hz.symm)
                        (fun j' => by simpa using F'.factor i' j') j) i }⟩
      · let S : Fin m' → Fin m' → ℚ := fun i j => Y i.succ j.succ - Y i.succ 0 * Y j.succ 0 / Y 0 0
        have hsymS : ∀ i j : Fin m', S i j = S j i := fun i j => by
          dsimp only [S]; rw [hsym i.succ j.succ]; ring
        have h0ne : Y 0 0 ≠ 0 := ne_of_gt h00_pos
        have hpsdS : IsRatSOSPSD S := by
          intro w
          let u := ratSum (List.finRange m') (fun j => Y j.succ 0 * w j)
          let v₀ := -u / Y 0 0
          have hv := hpsd (Fin.cases v₀ w)
          rw [quadForm_finRange_succ] at hv
          have hu1 : ratSum (List.finRange m') (fun j => Y 0 j.succ * w j) = u :=
            ratSum_congr fun j _ => by rw [hsym 0 j.succ]
          have htop : v₀ * (Y 0 0 * v₀ + u) = 0 := by
            dsimp only [v₀]
            field_simp [h0ne]
            ring
          rw [hu1, htop, zero_add] at hv
          have hquadS : quadForm S w =
              ratSum (List.finRange m') (fun i =>
                w i * (Y i.succ 0 * v₀ + ratSum (List.finRange m') (fun j => Y i.succ j.succ * w j))) := by
            dsimp only [quadForm, bilinForm, S]
            refine ratSum_congr fun i _ => ?_
            have hsub_in : ratSum (List.finRange m')
                (fun j => (Y i.succ j.succ - Y i.succ 0 * Y j.succ 0 / Y 0 0) * w j) =
                ratSum (List.finRange m') (fun j => Y i.succ j.succ * w j) -
                ratSum (List.finRange m') (fun j => Y i.succ 0 * Y j.succ 0 / Y 0 0 * w j) := by
              rw [← ratSum_sub]; exact ratSum_congr fun j _ => by ring
            have hfac : ratSum (List.finRange m') (fun j => Y i.succ 0 * Y j.succ 0 / Y 0 0 * w j) =
                (Y i.succ 0 / Y 0 0) * u := by
              dsimp only [u]
              rw [← ratSum_mul_left]
              refine ratSum_congr fun j _ => by ring
            rw [hsub_in, hfac]
            dsimp only [v₀]
            congr 1
            field_simp [h0ne]
            ring
          rw [hquadS]
          exact hv
        obtain ⟨F'⟩ := isRatSOSPSD_implies_ldlt S hsymS hpsdS
        refine ⟨{ D := Fin.cases (Y 0 0) F'.D
                  L := Fin.cases (Fin.cases 1 (fun _ => 0))
                    (fun i => Fin.cases (Y i.succ 0 / Y 0 0) (F'.L i))
                  D_nonneg := Fin.cases h00_nonneg F'.D_nonneg
                  L_diag := Fin.cases (by simp) (fun i => by simp [F'.L_diag i])
                  L_lower := fun i j hlt => by
                    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
                      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
                    · simp at hlt
                    · simp
                    · simp at hlt
                    · simpa using F'.L_lower i' j' (by simpa using hlt)
                  factor := fun i j => by
                    rw [ratSum_finRange_succ]
                    refine Fin.cases
                      (Fin.cases (by
                        have hz : ratSum (List.finRange m') (fun k => (0 : ℚ) * F'.D k * 0) = 0 :=
                          ratSum_zero_of_all fun _ _ => by ring
                        simpa using hz)
                        (fun j' => by
                          have hz : ratSum (List.finRange m') (fun k => (0 : ℚ) * F'.D k * F'.L j' k) = 0 :=
                            ratSum_zero_of_all fun _ _ => by ring
                          simp only [Fin.cases_zero, Fin.cases_succ, hz, add_zero]
                          rw [hsym 0 j'.succ]
                          field_simp [h0ne]) j)
                      (fun i' => Fin.cases (by
                        have hz : ratSum (List.finRange m') (fun k => F'.L i' k * F'.D k * 0) = 0 :=
                          ratSum_zero_of_all fun _ _ => by ring
                        simp only [Fin.cases_zero, Fin.cases_succ, hz, add_zero]
                        field_simp [h0ne])
                        (fun j' => by
                          simp only [Fin.cases_succ]
                          rw [← F'.factor i' j']
                          dsimp only [S]
                          simp only [Fin.cases_zero]
                          field_simp [h0ne]
                          ring) j) i }⟩

/-- Constructive equivalence: a symmetric matrix `Y : Fin m → Fin m → ℚ` is `IsRatSOSPSD Y` if and
only if it admits a rational `LDLTFactorization Y`. -/
theorem isRatSOSPSD_iff_exists_ldlt {m : Nat} (Y : Fin m → Fin m → ℚ)
    (hsym : ∀ i j : Fin m, Y i j = Y j i) :
    IsRatSOSPSD Y ↔ Nonempty (LDLTFactorization Y) :=
  ⟨isRatSOSPSD_implies_ldlt Y hsym, fun ⟨F⟩ => ldlt_implies_isRatSOSPSD F⟩

/-- Semidefinite Lovász–Schrijver moment-matrix protection witness `PSDProtectionWitness K Y y`
(`M_+(K)` / `N_+(K)`): extends symmetric linear moment-matrix protection `LSProtected K Y y` with
constructive rational positive semidefiniteness `IsRatSOSPSD Y`. -/
structure PSDProtectionWitness {n : Nat} (K : (Fin n → ℚ) → Prop)
    (Y : Fin (n + 1) → Fin (n + 1) → ℚ) (y : Fin n → ℚ) : Prop
    extends LSProtected K Y y where
  -- Constructive rational PSD condition `∀ v, 0 ≤ vᵀ Y v`.
  psd : IsRatSOSPSD Y

/-- Inductive `r`-th matrix-protected semidefinite Lovász–Schrijver polytope `LSPlusMatPolytope r P`
(`N_+^r(P) ⊆ [0, 1]^n`). -/
def LSPlusMatPolytope {n : Nat} : Nat → PolySystem n → (Fin n → ℚ) → Prop
  | 0, P, x => FracSol P x
  | r + 1, P, x =>
      ∃ Y : Fin (n + 1) → Fin (n + 1) → ℚ, PSDProtectionWitness (LSPlusMatPolytope r P) Y x

/-- Every `x ∈ LSPlusMatPolytope r P` lies in `LSPolytope r P` (`N_+^r(P) ⊆ N^r(P)`). -/
theorem lsPlusMatPolytope_subset_lsPolytope {n : Nat} :
    ∀ (r : Nat) (P : PolySystem n) (x : Fin n → ℚ),
      LSPlusMatPolytope r P x → LSPolytope r P x
  | 0, _, _, hx => hx
  | r + 1, P, x, ⟨Y, hY⟩ => by
      refine ⟨Y, ⟨hY.symm, hY.norm_zero, hY.diag_eq, ?_, ?_, ?_⟩⟩
      · refine ⟨hY.col_zero.1, hY.col_zero.2.1, fun h0 =>
          lsPlusMatPolytope_subset_lsPolytope r P _ (hY.col_zero.2.2 h0)⟩
      · intro j
        refine ⟨(hY.col_pos j).1, (hY.col_pos j).2.1, fun h0 =>
          lsPlusMatPolytope_subset_lsPolytope r P _ ((hY.col_pos j).2.2 h0)⟩
      · intro j
        refine ⟨(hY.col_neg j).1, (hY.col_neg j).2.1, fun h0 =>
          lsPlusMatPolytope_subset_lsPolytope r P _ ((hY.col_neg j).2.2 h0)⟩

/-- Every `x ∈ LSPlusMatPolytope r P` lies in `InUnitCube x`. -/
theorem lsPlusMatPolytope_inUnitCube {n : Nat} (r : Nat) (P : PolySystem n) (x : Fin n → ℚ)
    (hx : LSPlusMatPolytope r P x) : InUnitCube x :=
  lsPolytope_inUnitCube r P x (lsPlusMatPolytope_subset_lsPolytope r P x hx)

/-- One-step monotonicity `LSPlusMatPolytope (r + 1) P x → LSPlusMatPolytope r P x`. -/
theorem lsPlusMatPolytope_succ_subset {n : Nat} (r : Nat) (P : PolySystem n) (x : Fin n → ℚ)
    (hx : LSPlusMatPolytope (r + 1) P x) : LSPlusMatPolytope r P x := by
  obtain ⟨Y, hY⟩ := hx
  have h0 : InConePoly (LSPlusMatPolytope r P) 1 x := by
    simpa [hY.norm_zero, (hY.diag_eq _).2.1] using hY.col_zero
  have hsub := h0.2.2 zero_lt_one
  have hunit : (fun i => x i / (1 : ℚ)) = x := funext fun i => div_one (x i)
  rwa [hunit] at hsub

/-- General monotonicity `k ≤ r → LSPlusMatPolytope r P x → LSPlusMatPolytope k P x`. -/
theorem lsPlusMatPolytope_mono_le {n : Nat} {k r : Nat} (hkr : k ≤ r) (P : PolySystem n)
    (x : Fin n → ℚ) (hx : LSPlusMatPolytope r P x) : LSPlusMatPolytope k P x := by
  induction r with
  | zero =>
      have hk : k = 0 := Nat.le_zero.mp hkr
      subst hk; exact hx
  | succ r' ih =>
      rcases Nat.lt_or_eq_of_le hkr with hlt | rfl
      · exact ih (Nat.le_of_lt_succ hlt) (lsPlusMatPolytope_succ_subset r' P x hx)
      · exact hx

/-- Bilinear moment identity: for any symmetric `Y` matching `LSProtected` header identities and any
linear polynomials `q, p` (`qmlSemDeg ≤ 1`), `evalMomentQ Y (q.mul p)` equals `bilinForm Y` on the
affine coefficient vectors of `q` and `p`. -/
theorem evalMomentQ_mul_eq_bilinForm {n : Nat}
    {Y : Fin (n + 1) → Fin (n + 1) → ℚ} {y : Fin n → ℚ}
    (hsym : ∀ a b : Fin (n + 1), Y a b = Y b a)
    (h0 : Y 0 0 = 1)
    (hdiag : ∀ i : Fin n, Y 0 i.succ = y i ∧ Y i.succ 0 = y i ∧ Y i.succ i.succ = y i)
    {q p : QMLPoly n} (hq : qmlSemDeg q ≤ 1) (hp : qmlSemDeg p ≤ 1) :
    evalMomentQ Y (q.mul p) =
      bilinForm Y
        (Fin.cases (q.coeff (Monomial.one n)) (fun i => q.coeff (Monomial.var i)))
        (Fin.cases (p.coeff (Monomial.one n)) (fun j => p.coeff (Monomial.var j))) := by
  let fq := AffineForm.ofQMLPoly q
  have hq_eq : q.Equiv fq.toQMLPoly := qmlPoly_semDeg_le_one_equiv_affineForm hq
  have hmul_eq : (q.mul p).Equiv (fq.toQMLPoly.mul p) :=
    QMLPoly.equiv_mul hq_eq (QMLPoly.Equiv.refl p)
  rw [evalMomentQ_eq_of_equiv Y hmul_eq]
  dsimp only [AffineForm.toQMLPoly]
  have hdist : (((QMLPoly.const n fq.const).add ((List.finRange n).foldr
      (fun i acc => ((QMLPoly.var i).scale (fq.coeff i)).add acc) (QMLPoly.zero n))).mul p).Equiv
      ((p.scale fq.const).add (((List.finRange n).foldr
        (fun i acc => ((QMLPoly.var i).scale (fq.coeff i)).add acc) (QMLPoly.zero n)).mul p)) := by
    refine (QMLPoly.add_mul_equiv _ _ _).trans (QMLPoly.equiv_add ?_ (QMLPoly.Equiv.refl _))
    refine qmlPoly_equiv_of_forall_eval fun a => by simp
  rw [evalMomentQ_eq_of_equiv Y hdist, evalMomentQ_add, evalMomentQ_scale,
    evalMomentQ_of_semDeg_le_one h0 (fun j => (hdiag j).1) hp]
  have hsum_fold : ∀ (xs : List (Fin n)),
      evalMomentQ Y ((xs.foldr (fun i acc => ((QMLPoly.var i).scale (fq.coeff i)).add acc)
        (QMLPoly.zero n)).mul p) =
      ratSum xs (fun i => fq.coeff i * (Y i.succ 0 * p.coeff (Monomial.one n) +
        ratSum (List.finRange n) (fun j => Y i.succ j.succ * p.coeff (Monomial.var j)))) := by
    intro xs
    induction xs with
    | nil =>
        have hz : ((QMLPoly.zero n).mul p).Equiv (QMLPoly.zero n) :=
          qmlPoly_equiv_of_forall_eval fun a => by simp
        rw [List.foldr_nil, evalMomentQ_eq_of_equiv Y hz]
        have hzc : ∀ m : Monomial n, (QMLPoly.zero n).coeff m = 0 := fun m => by
          simp [QMLPoly.zero, QMLPoly.coeff, ratSum_nil]
        dsimp only [evalMomentQ]
        simp only [hzc, zero_mul, ratSum_zero_of_all fun _ _ => rfl, add_zero, ratSum_nil]
    | cons i rest ih =>
        have hstep : ((((QMLPoly.var i).scale (fq.coeff i)).add (rest.foldr
            (fun i acc => ((QMLPoly.var i).scale (fq.coeff i)).add acc) (QMLPoly.zero n))).mul p).Equiv
            ((((QMLPoly.var i).mul p).scale (fq.coeff i)).add ((rest.foldr
              (fun i acc => ((QMLPoly.var i).scale (fq.coeff i)).add acc) (QMLPoly.zero n)).mul p)) :=
          (QMLPoly.add_mul_equiv _ _ _).trans
            (QMLPoly.equiv_add (QMLPoly.scale_mul_equiv _ _ _) (QMLPoly.Equiv.refl _))
        rw [List.foldr_cons, evalMomentQ_eq_of_equiv Y hstep, evalMomentQ_add, evalMomentQ_scale, ih,
          ratSum_cons]
        congr 1
        have hvar_lit : QMLPoly.var i = QMLPoly.ofLit ⟨i, true⟩ := by
          rw [QMLPoly.ofLit]
          dsimp only [litPoly, QMLPoly.var]
          simp
          rfl
        rw [hvar_lit, evalMomentQ_liftLit_of_semDeg_le_one hsym h0 hdiag ⟨i, true⟩ hp]
        simp only [↓reduceIte]
        have hcol_sym : Y 0 i.succ = Y i.succ 0 := hsym 0 i.succ
        have hin_sym : ratSum (List.finRange n) (fun j => Y j.succ i.succ * p.coeff (Monomial.var j)) =
            ratSum (List.finRange n) (fun j => Y i.succ j.succ * p.coeff (Monomial.var j)) :=
          ratSum_congr fun j _ => by rw [hsym j.succ i.succ]
        rw [hcol_sym, hin_sym]
  rw [hsum_fold]
  dsimp only [bilinForm]
  rw [ratSum_finRange_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  congr 1
  · dsimp only [evalPointQ]
    rw [ratSum_finRange_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, h0]
    congr 1
    rw [one_mul]
    congr 1
    exact ratSum_congr fun j _ => by rw [(hdiag j).1]; ring
  · refine ratSum_congr fun i _ => ?_
    congr 1
    rw [ratSum_finRange_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]

/-- Square evaluation under `PSDProtectionWitness`: if `q.maxDeg ≤ 1`, then
`evalMomentQ Y (q.mul q) = quadForm Y v ≥ 0` where `v = [q₀, q₁, ..., q_n]`. -/
theorem evalMomentQ_sq_eq_quadForm {n : Nat}
    {Y : Fin (n + 1) → Fin (n + 1) → ℚ} {y : Fin n → ℚ}
    (hsym : ∀ a b : Fin (n + 1), Y a b = Y b a)
    (h0 : Y 0 0 = 1)
    (hdiag : ∀ i : Fin n, Y 0 i.succ = y i ∧ Y i.succ 0 = y i ∧ Y i.succ i.succ = y i)
    {q : QMLPoly n} (hq : qmlSemDeg q ≤ 1) :
    evalMomentQ Y (q.mul q) =
      quadForm Y (Fin.cases (q.coeff (Monomial.one n)) (fun i => q.coeff (Monomial.var i))) :=
  evalMomentQ_mul_eq_bilinForm hsym h0 hdiag hq hq

private theorem evalPointQ_inConePoly_lsPlus {n : Nat} {K : (Fin n → ℚ) → Prop}
    {c₀ : ℚ} {c : Fin n → ℚ} (hcone : InConePoly K c₀ c)
    {p : QMLPoly n} (hK : ∀ z, K z → 0 ≤ evalPointQ z p) :
    0 ≤ c₀ * p.coeff (Monomial.one n) +
      ratSum (List.finRange n) (fun i => c i * p.coeff (Monomial.var i)) := by
  rcases eq_or_lt_of_le hcone.1 with hc0 | hc0_pos
  · have hc_zero : ∀ i, c i = 0 := fun i => by
      have hci := hcone.2.1 i
      linarith
    have hsum0 : ratSum (List.finRange n) (fun i => c i * p.coeff (Monomial.var i)) = 0 :=
      ratSum_zero_of_all fun i _ => by simp [hc_zero i]
    rw [← hc0, zero_mul, hsum0, add_zero]
  · have hkz : 0 ≤ evalPointQ (fun i => c i / c₀) p := hK _ (hcone.2.2 hc0_pos)
    dsimp only [evalPointQ] at hkz
    have hne : c₀ ≠ 0 := ne_of_gt hc0_pos
    have hmul : 0 ≤ c₀ * (p.coeff (Monomial.one n) +
        ratSum (List.finRange n) (fun i => p.coeff (Monomial.var i) * (c i / c₀))) :=
      mul_nonneg hcone.1 hkz
    have heq : c₀ * (p.coeff (Monomial.one n) +
        ratSum (List.finRange n) (fun i => p.coeff (Monomial.var i) * (c i / c₀))) =
        c₀ * p.coeff (Monomial.one n) +
          ratSum (List.finRange n) (fun i => c i * p.coeff (Monomial.var i)) := by
      rw [mul_add, ← ratSum_mul_left]
      congr 1
      refine ratSum_congr fun i _ => ?_
      field_simp [hne]
    rwa [← heq]

private theorem evalPointQ_one {n : Nat} (y : Fin n → ℚ) :
    evalPointQ y (QMLPoly.one n) = 1 := by
  dsimp only [evalPointQ]
  have h1 : (QMLPoly.one n).coeff (Monomial.one n) = 1 := by
    unfold QMLPoly.one QMLPoly.coeff
    simp
  have hv : ∀ i : Fin n, (QMLPoly.one n).coeff (Monomial.var i) = 0 := by
    intro i
    unfold QMLPoly.one QMLPoly.coeff
    have hne : Monomial.one n ≠ Monomial.var i := fun h => by
      have := congrArg Monomial.vars h; simp [Monomial.one, Monomial.var] at this
    simp [hne]
  rw [h1, ratSum_zero_of_all fun i _ => by simp [hv i], add_zero]

private theorem evalPointQ_const {n : Nat} (y : Fin n → ℚ) (c : ℚ) :
    evalPointQ y (QMLPoly.const n c) = c := by
  have heq : (QMLPoly.const n c).Equiv ((QMLPoly.one n).scale c) :=
    qmlPoly_equiv_of_forall_eval fun a => by simp
  rw [evalPointQ_eq_of_equiv y heq, evalPointQ_scale, evalPointQ_one, mul_one]

/-- Product-moment matrix `prodMomentMat x`:
`Y_{0,0} = 1`, `Y_{0,i+1} = Y_{i+1,0} = Y_{i+1,i+1} = x_i`, and `Y_{i+1,j+1} = x_i * x_j` for `i ≠ j`. -/
def prodMomentMat {n : Nat} (x : Fin n → ℚ) : Fin (n + 1) → Fin (n + 1) → ℚ :=
  Fin.cases (Fin.cases 1 x) (fun i => Fin.cases (x i) (fun j => if i = j then x i else x i * x j))

/-- Symmetry of `prodMomentMat x`. -/
theorem prodMomentMat_symm {n : Nat} (x : Fin n → ℚ) :
    ∀ a b : Fin (n + 1), prodMomentMat x a b = prodMomentMat x b a := by
  refine Fin.cases ?_ ?_
  · refine Fin.cases rfl (fun _ => rfl)
  · intro i
    refine Fin.cases rfl ?_
    intro j
    dsimp only [prodMomentMat]
    simp only [Fin.cases_succ]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := fun h => hij h.symm
      simp [hij, hji, mul_comm]

/-- Positive semidefiniteness `IsRatSOSPSD (prodMomentMat x)` for every `x ∈ [0, 1]^n`
via explicit rank-`1` plus non-negative diagonal decomposition `[1, x][1, x]ᵀ + diag(0, x_i(1-x_i))`. -/
theorem prodMomentMat_psd {n : Nat} {x : Fin n → ℚ} (hx : InUnitCube x) :
    IsRatSOSPSD (prodMomentMat x) := by
  let u : Fin (n + 1) → ℚ := Fin.cases 1 x
  let d : Fin (n + 1) → ℚ := Fin.cases 0 (fun i => x i * (1 - x i))
  have hd : ∀ a : Fin (n + 1), 0 ≤ d a := Fin.cases (le_refl 0) fun i =>
    mul_nonneg (hx i).1 (sub_nonneg.mpr (hx i).2)
  have hdecomp : prodMomentMat x = fun a b => (1 : ℚ) * (u a * u b) + (if a = b then d a else 0) := by
    funext a b
    revert b
    refine Fin.cases ?_ ?_ a
    · refine Fin.cases (by simp [prodMomentMat, u, d]) (fun j => by
        simp [prodMomentMat, u, d, (Fin.succ_ne_zero j).symm])
    · intro i
      refine Fin.cases (by simp [prodMomentMat, u, d, Fin.succ_ne_zero i]) ?_
      intro j
      dsimp only [prodMomentMat, u, d]
      simp only [Fin.cases_succ, Fin.succ_inj]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]
  rw [hdecomp]
  exact isRatSOSPSD_add (isRatSOSPSD_rankOne 1 zero_le_one u) (isRatSOSPSD_diag d hd)

private theorem lsPlusSteps_sound_lsPlusMatPolytope {n : Nat} (P : PolySystem n)
    (axioms : List (QMLPoly n))
    (hax : ∀ ax ∈ axioms, ax.maxDeg ≤ 1 ∧ ∀ z : Fin n → ℚ, FracSol P z → 0 ≤ evalPointQ z ax) :
    ∀ (r : Nat) (steps : List (LSPlusStep n)) (y : Fin n → ℚ),
      LSPlusMatPolytope r P y →
      lsPlusStepsValid axioms [] steps = true →
      ∀ j < (lsPlusRun [] steps).length,
        ((lsPlusRun [] steps).getD j (.zero n)).degBound ≤ 1 →
        ((lsPlusRun [] steps).getD j (.zero n)).round ≤ r →
        0 ≤ evalPointQ y ((lsPlusRun [] steps).getD j (.zero n)).poly := by
  intro r
  induction r with
  | zero =>
      intro steps y hy hval j hj _ hround
      let Y₀ := prodMomentMat y
      have hy0_cube : InUnitCube y := hy.1
      have hsym₀ : ∀ a b : Fin (n + 1), Y₀ a b = Y₀ b a := prodMomentMat_symm y
      have h0₀ : Y₀ 0 0 = 1 := rfl
      have hdiag₀ : ∀ i : Fin n, Y₀ 0 i.succ = y i ∧ Y₀ i.succ 0 = y i ∧ Y₀ i.succ i.succ = y i := by
        intro i; exact ⟨rfl, rfl, by simp [Y₀, prodMomentMat]⟩
      have hpsd₀ : IsRatSOSPSD Y₀ := prodMomentMat_psd hy0_cube
      have hinv : ∀ (ss pref : List (LSPlusStep n)),
          lsPlusStepsValid axioms [] pref = true →
          lsPlusStepsValid axioms (lsPlusRun [] pref) ss = true →
          (∀ m < (lsPlusRun [] pref).length,
            ((lsPlusRun [] pref).getD m (.zero n)).round = 0 →
            0 ≤ evalMomentQ Y₀ ((lsPlusRun [] pref).getD m (.zero n)).poly) →
          ∀ m < (lsPlusRun (lsPlusRun [] pref) ss).length,
            ((lsPlusRun (lsPlusRun [] pref) ss).getD m (.zero n)).round = 0 →
            0 ≤ evalMomentQ Y₀ ((lsPlusRun (lsPlusRun [] pref) ss).getD m (.zero n)).poly := by
        intro ss
        induction ss with
        | nil => intro pref _ _ hm m hm_lt hm_r; exact hm m hm_lt hm_r
        | cons s rest ihr =>
            intro pref hpref hv hm m hm_lt hm_r
            simp only [lsPlusStepsValid, Bool.and_eq_true] at hv
            have hnext_val : lsPlusStepsValid axioms [] (pref ++ [s]) = true := by
              rw [lsPlusStepsValid_append, hpref]; simp [lsPlusStepsValid, hv.1]
            have hnext_run : lsPlusRun [] (pref ++ [s]) =
                lsPlusRun [] pref ++ [s.evalLine (lsPlusRun [] pref)] := by
              rw [lsPlusRun_append]; rfl
            dsimp only [lsPlusRun] at hv hm_lt hm_r ⊢
            rw [← hnext_run] at hv hm_lt hm_r ⊢
            refine ihr (pref ++ [s]) hnext_val hv.2 (fun idx hidx hidxr => ?_) m hm_lt hm_r
            rw [hnext_run, List.length_append, List.length_singleton] at hidx
            by_cases hlt : idx < (lsPlusRun [] pref).length
            · simp only [hnext_run, List.getD_eq_getElem?_getD,
                List.getElem?_append_left hlt] at hidxr ⊢
              exact hm idx hlt hidxr
            · have heq : idx = (lsPlusRun [] pref).length := by omega
              subst heq
              simp only [hnext_run, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hidxr ⊢
              have hsv := hv.1
              cases s with
              | axiomPoly p =>
                  simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
                  have hsd : qmlSemDeg p ≤ 1 := le_trans (qmlSemDeg_le_maxDeg _) (hax p hsv.1).1
                  dsimp only [LSPlusStep.evalLine]
                  rw [evalMomentQ_of_semDeg_le_one h0₀ (fun v => (hdiag₀ v).1) hsd]
                  exact (hax p hsv.1).2 y hy
              | axiomLit l =>
                  have hsd : qmlSemDeg (QMLPoly.ofLit l) ≤ 1 :=
                    le_trans (qmlSemDeg_le_maxDeg _) (QMLPoly.maxDeg_ofLit_le l)
                  dsimp only [LSPlusStep.evalLine]
                  rw [evalMomentQ_of_semDeg_le_one h0₀ (fun v => (hdiag₀ v).1) hsd]
                  exact evalPointQ_ofLit_nonneg hy0_cube l
              | axiomOne =>
                  dsimp only [LSPlusStep.evalLine]
                  rw [evalMomentQ_of_semDeg_le_one h0₀ (fun v => (hdiag₀ v).1) qmlSemDeg_one_le,
                    evalPointQ_one]
                  exact zero_le_one
              | add i₁ i₂ =>
                  simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
                  dsimp only [LSPlusStep.evalLine] at hidxr ⊢
                  have hr1 : ((lsPlusRun [] pref).getD i₁ (.zero n)).round = 0 := by omega
                  have hr2 : ((lsPlusRun [] pref).getD i₂ (.zero n)).round = 0 := by omega
                  rw [evalMomentQ_eq_of_equiv Y₀ (QMLPoly.compress_equiv _), evalMomentQ_add]
                  exact add_nonneg (hm i₁ hsv.1 hr1) (hm i₂ hsv.2 hr2)
              | scale c idx₀ =>
                  simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
                  dsimp only [LSPlusStep.evalLine] at hidxr ⊢
                  rw [evalMomentQ_eq_of_equiv Y₀ (QMLPoly.compress_equiv _), evalMomentQ_scale]
                  exact mul_nonneg hsv.2 (hm idx₀ hsv.1 hidxr)
              | liftLit _ idx₀ =>
                  dsimp only [LSPlusStep.evalLine] at hidxr
                  omega
              | sqCut c q =>
                  simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
                  have hqd : qmlSemDeg q ≤ 1 := le_trans (qmlSemDeg_le_maxDeg _) hsv.2
                  dsimp only [LSPlusStep.evalLine]
                  rw [evalMomentQ_eq_of_equiv Y₀ (QMLPoly.compress_equiv _), evalMomentQ_scale,
                    evalMomentQ_sq_eq_quadForm hsym₀ h0₀ hdiag₀ hqd]
                  exact mul_nonneg hsv.1 (hpsd₀ _)
              | projectLinear idx₀ =>
                  simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
                  dsimp only [LSPlusStep.evalLine] at hidxr ⊢
                  rw [evalMomentQ_eq_of_equiv Y₀ (QMLPoly.compress_equiv _)]
                  exact hm idx₀ hsv.1 hidxr
      have hmom := hinv steps [] rfl hval (fun _ h => False.elim (Nat.not_lt_zero _ h))
        j hj (Nat.le_zero.mp hround)
      have hmax := lsPlusSteps_linear_invariant axioms steps [] hval
        (fun _ h => False.elim (Nat.not_lt_zero _ h)) j hj (by assumption)
      have hsem : qmlSemDeg ((lsPlusRun [] steps).getD j (.zero n)).poly ≤ 1 :=
        le_trans (qmlSemDeg_le_maxDeg _) hmax
      rw [← evalMomentQ_of_semDeg_le_one h0₀ (fun v => (hdiag₀ v).1) hsem]
      exact hmom
  | succ k₀ ih_round =>
      intro steps y hy hval j hj hdeg_j hround_j
      have hy0 : FracSol P y := lsPlusMatPolytope_mono_le (Nat.zero_le (k₀ + 1)) P y hy
      obtain ⟨Y, hY⟩ := hy
      have hinv : ∀ (ss pref : List (LSPlusStep n)),
          lsPlusStepsValid axioms [] pref = true →
          lsPlusStepsValid axioms (lsPlusRun [] pref) ss = true →
          (∀ m < (lsPlusRun [] pref).length,
            ((lsPlusRun [] pref).getD m (.zero n)).round ≤ k₀ + 1 →
            0 ≤ evalMomentQ Y ((lsPlusRun [] pref).getD m (.zero n)).poly) →
          ∀ m < (lsPlusRun (lsPlusRun [] pref) ss).length,
            ((lsPlusRun (lsPlusRun [] pref) ss).getD m (.zero n)).round ≤ k₀ + 1 →
            0 ≤ evalMomentQ Y ((lsPlusRun (lsPlusRun [] pref) ss).getD m (.zero n)).poly := by
        intro ss
        induction ss with
        | nil => intro pref _ _ hm m hm_lt hm_r; exact hm m hm_lt hm_r
        | cons s rest ihr =>
            intro pref hpref hv hm m hm_lt hm_r
            simp only [lsPlusStepsValid, Bool.and_eq_true] at hv
            have hnext_val : lsPlusStepsValid axioms [] (pref ++ [s]) = true := by
              rw [lsPlusStepsValid_append, hpref]; simp [lsPlusStepsValid, hv.1]
            have hnext_run : lsPlusRun [] (pref ++ [s]) =
                lsPlusRun [] pref ++ [s.evalLine (lsPlusRun [] pref)] := by
              rw [lsPlusRun_append]; rfl
            dsimp only [lsPlusRun] at hv hm_lt hm_r ⊢
            rw [← hnext_run] at hv hm_lt hm_r ⊢
            refine ihr (pref ++ [s]) hnext_val hv.2 (fun idx hidx hidxr => ?_) m hm_lt hm_r
            rw [hnext_run, List.length_append, List.length_singleton] at hidx
            by_cases hlt : idx < (lsPlusRun [] pref).length
            · simp only [hnext_run, List.getD_eq_getElem?_getD,
                List.getElem?_append_left hlt] at hidxr ⊢
              exact hm idx hlt hidxr
            · have heq : idx = (lsPlusRun [] pref).length := by omega
              subst heq
              simp only [hnext_run, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hidxr ⊢
              have hsv := hv.1
              cases s with
              | axiomPoly p =>
                  simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
                  have hsd : qmlSemDeg p ≤ 1 := le_trans (qmlSemDeg_le_maxDeg _) (hax p hsv.1).1
                  dsimp only [LSPlusStep.evalLine]
                  rw [evalMomentQ_of_semDeg_le_one hY.norm_zero (fun v => (hY.diag_eq v).1) hsd]
                  exact (hax p hsv.1).2 y hy0
              | axiomLit l =>
                  have hsd : qmlSemDeg (QMLPoly.ofLit l) ≤ 1 :=
                    le_trans (qmlSemDeg_le_maxDeg _) (QMLPoly.maxDeg_ofLit_le l)
                  dsimp only [LSPlusStep.evalLine]
                  rw [evalMomentQ_of_semDeg_le_one hY.norm_zero (fun v => (hY.diag_eq v).1) hsd]
                  exact evalPointQ_ofLit_nonneg hy0.1 l
              | axiomOne =>
                  dsimp only [LSPlusStep.evalLine]
                  rw [evalMomentQ_of_semDeg_le_one hY.norm_zero (fun v => (hY.diag_eq v).1)
                    qmlSemDeg_one_le, evalPointQ_one]
                  exact zero_le_one
              | add i₁ i₂ =>
                  simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
                  dsimp only [LSPlusStep.evalLine] at hidxr ⊢
                  have hr1 : ((lsPlusRun [] pref).getD i₁ (.zero n)).round ≤ k₀ + 1 := by omega
                  have hr2 : ((lsPlusRun [] pref).getD i₂ (.zero n)).round ≤ k₀ + 1 := by omega
                  rw [evalMomentQ_eq_of_equiv Y (QMLPoly.compress_equiv _), evalMomentQ_add]
                  exact add_nonneg (hm i₁ hsv.1 hr1) (hm i₂ hsv.2 hr2)
              | scale c idx₀ =>
                  simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
                  dsimp only [LSPlusStep.evalLine] at hidxr ⊢
                  rw [evalMomentQ_eq_of_equiv Y (QMLPoly.compress_equiv _), evalMomentQ_scale]
                  exact mul_nonneg hsv.2 (hm idx₀ hsv.1 hidxr)
              | liftLit l idx₀ =>
                  simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
                  dsimp only [LSPlusStep.evalLine] at hidxr ⊢
                  have hprev_round : ((lsPlusRun [] pref).getD idx₀ (.zero n)).round ≤ k₀ := by omega
                  have hprev_max : ((lsPlusRun [] pref).getD idx₀ (.zero n)).poly.maxDeg ≤ 1 :=
                    lsPlusSteps_linear_invariant axioms pref [] hpref
                      (fun _ h => False.elim (Nat.not_lt_zero _ h)) idx₀ hsv.1 hsv.2
                  have hsd : qmlSemDeg ((lsPlusRun [] pref).getD idx₀ (.zero n)).poly ≤ 1 :=
                    le_trans (qmlSemDeg_le_maxDeg _) hprev_max
                  rw [evalMomentQ_eq_of_equiv Y (QMLPoly.compress_equiv _),
                    evalMomentQ_liftLit_of_semDeg_le_one hY.symm hY.norm_zero hY.diag_eq l hsd]
                  have hK : ∀ z, LSPlusMatPolytope k₀ P z →
                      0 ≤ evalPointQ z ((lsPlusRun [] pref).getD idx₀ (.zero n)).poly :=
                    fun z hz => ih_round pref z hz hpref idx₀ hsv.1 hsv.2 hprev_round
                  cases hs : l.sign
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    exact evalPointQ_inConePoly_lsPlus (hY.col_neg l.var) hK
                  · simp only [↓reduceIte]
                    exact evalPointQ_inConePoly_lsPlus (hY.col_pos l.var) hK
              | sqCut c q =>
                  simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
                  have hqd : qmlSemDeg q ≤ 1 := le_trans (qmlSemDeg_le_maxDeg _) hsv.2
                  dsimp only [LSPlusStep.evalLine]
                  rw [evalMomentQ_eq_of_equiv Y (QMLPoly.compress_equiv _), evalMomentQ_scale,
                    evalMomentQ_sq_eq_quadForm hY.symm hY.norm_zero hY.diag_eq hqd]
                  exact mul_nonneg hsv.1 (hY.psd _)
              | projectLinear idx₀ =>
                  simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
                  dsimp only [LSPlusStep.evalLine] at hidxr ⊢
                  rw [evalMomentQ_eq_of_equiv Y (QMLPoly.compress_equiv _)]
                  exact hm idx₀ hsv.1 hidxr
      have hmom := hinv steps [] rfl hval (fun _ h => False.elim (Nat.not_lt_zero _ h)) j hj hround_j
      have hmax := lsPlusSteps_linear_invariant axioms steps [] hval
        (fun _ h => False.elim (Nat.not_lt_zero _ h)) j hj hdeg_j
      have hsem : qmlSemDeg ((lsPlusRun [] steps).getD j (.zero n)).poly ≤ 1 :=
        le_trans (qmlSemDeg_le_maxDeg _) hmax
      rw [← evalMomentQ_of_semDeg_le_one hY.norm_zero (fun v => (hY.diag_eq v).1) hsem]
      exact hmom

/-- **Main `LS₊` Matrix-Protection Soundness (`lsPlusDeriv_sound_lsPlusMatPolytope`):**
Every `r`-round `LS₊` derivation from `polySystemToQMLAxioms P` holds on every point
`y ∈ LSPlusMatPolytope r P`. -/
theorem lsPlusDeriv_sound_lsPlusMatPolytope {n r : Nat} {P : PolySystem n} {target : QMLPoly n}
    (hD : HasLSPlusRoundDeriv (polySystemToQMLAxioms P) r target) {y : Fin n → ℚ}
    (hy : LSPlusMatPolytope r P y) : 0 ≤ evalPointQ y target := by
  obtain ⟨D⟩ := hD
  have hax : ∀ ax ∈ polySystemToQMLAxioms P,
      ax.maxDeg ≤ 1 ∧ ∀ z : Fin n → ℚ, FracSol P z → 0 ≤ evalPointQ z ax := by
    intro ax hmem
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hmem
    exact ⟨cpLineqToQMLPoly_maxDeg_le l, fun z hz =>
      (evalPointQ_cpLineqToQMLPoly_nonneg_iff z l).mpr (hz.2 l hl)⟩
  have hpos : 0 < D.steps.length := List.length_pos_of_ne_nil D.nonempty
  have hlen : (lsPlusRun [] D.steps).length = D.steps.length := by
    rw [lsPlusRun_length, List.length_nil, Nat.zero_add]
  have hlt : D.steps.length - 1 < (lsPlusRun [] D.steps).length := by
    rw [hlen]; exact Nat.sub_lt hpos Nat.one_pos
  have hnn := lsPlusSteps_sound_lsPlusMatPolytope P (polySystemToQMLAxioms P) hax
    r D.steps y hy D.valid (D.steps.length - 1) hlt D.last_linear D.last_round_le
  rwa [evalPointQ_eq_of_equiv y D.derives_target] at hnn

/-- Every point in `LSPlusMatPolytope r P` belongs to `LSPlusPolytope r P` (`N_+^r(P)`). -/
theorem lsPlusMatPolytope_subset_lsPlusPolytope {n : Nat} (r : Nat) (P : PolySystem n)
    (y : Fin n → ℚ) (hy : LSPlusMatPolytope r P y) : LSPlusPolytope r P y :=
  ⟨lsPlusMatPolytope_inUnitCube r P y hy, fun _ hD => lsPlusDeriv_sound_lsPlusMatPolytope hD hy⟩

private theorem eval_lit_bool (b₁ b₂ : Bool) :
    (if b₂ = true then if b₁ = true then (1 : ℚ) else 0
      else 1 - if b₁ = true then 1 else 0) =
    ((if (b₁ == b₂) = true then (1 : Int) else 0 : Int) : ℚ) := by
  cases b₁ <;> cases b₂ <;> norm_num

/-- Exact multilinear polynomial equivalence between `QMLPoly.ofClause c` and
`cpLineqToQMLPoly (clauseToCPLineq c)` for every clause `c : Clause n`. -/
theorem ofClause_equiv_cpLineqToQMLPoly {n : Nat} (c : Clause n) :
    (QMLPoly.ofClause c).Equiv (cpLineqToQMLPoly (clauseToCPLineq c)) := by
  refine qmlPoly_equiv_of_forall_eval fun a => ?_
  rw [QMLPoly.ofClause, QMLPoly.evalQ_ofMLPoly, clausePoly_eval_eq,
    ← evalPointQ_assignToRat a (le_trans (qmlSemDeg_le_maxDeg _) (cpLineqToQMLPoly_maxDeg_le _)),
    evalPointQ_cpLineqToQMLPoly]
  have hrhs : ((clauseToCPLineq c).rhs : ℚ) =
      1 - (intSum c (fun l => if l.sign then 0 else 1) : ℚ) := by
    dsimp only [clauseToCPLineq]
    rw [Int.cast_sub, Int.cast_one]
  have hlhs := clauseToCPLineq_lhsQ_add_negs c (assignToRat a)
  rw [cgRatSum_eq_ratSum] at hlhs
  have hsum : ratSum c (fun l => if l.sign then assignToRat a l.var else 1 - assignToRat a l.var) =
      (intSum c (fun l => if l.eval a then 1 else 0) : ℚ) := by
    clear hlhs hrhs
    induction c with
    | nil => simp [intSum_nil]
    | cons l rest ih =>
        simp only [ratSum_cons, intSum_cons, Int.cast_add, ih]
        congr 1
        dsimp only [assignToRat, Lit.eval]
        exact eval_lit_bool (a l.var) l.sign
  rw [hrhs]
  push_cast
  linarith

/-- Soundness of dynamic `LSPlusProof` against `LSPlusMatPolytope r P` whenever every axiom holds
linearly on `FracSol P`. -/
theorem lsPlusProof_sound_lsPlusMatPolytope {n r : Nat} {P : PolySystem n}
    {axioms : List (QMLPoly n)}
    (hax : ∀ ax ∈ axioms, ax.maxDeg ≤ 1 ∧ ∀ z : Fin n → ℚ, FracSol P z → 0 ≤ evalPointQ z ax)
    (π : LSPlusProof axioms) {y : Fin n → ℚ} (hy : LSPlusMatPolytope r P y) :
    ¬ π.rounds ≤ r := by
  intro hle
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlen : (lsPlusRun [] π.steps).length = π.steps.length := by
    rw [lsPlusRun_length, List.length_nil, Nat.zero_add]
  have hlt : π.steps.length - 1 < (lsPlusRun [] π.steps).length := by
    rw [hlen]; exact Nat.sub_lt hpos Nat.one_pos
  have heq : ((lsPlusRun [] π.steps).getD (π.steps.length - 1) (.zero n)).poly.Equiv
      (QMLPoly.const n (-π.denom)) :=
    (QMLPoly.equivBool_eq_true_iff _ _).mp π.last_refutes
  have hsem : qmlSemDeg ((lsPlusRun [] π.steps).getD (π.steps.length - 1) (.zero n)).poly ≤ 1 := by
    rw [qmlSemDeg_eq_of_equiv heq]
    have h1 : (QMLPoly.const n (-π.denom)).Equiv ((QMLPoly.one n).scale (-π.denom)) :=
      qmlPoly_equiv_of_forall_eval fun a => by simp
    rw [qmlSemDeg_eq_of_equiv h1]
    exact le_trans (qmlSemDeg_scale_le _ _) qmlSemDeg_one_le
  -- Check `degBound` via projecting `LSPlusRoundDeriv` through `(last_refutes)` line or direct `evalMomentQ`.
  have hmom_nonneg : ∀ y₀ : Fin n → ℚ, LSPlusMatPolytope r P y₀ →
      0 ≤ evalPointQ y₀ ((lsPlusRun [] π.steps).getD (π.steps.length - 1) (.zero n)).poly := by
    intro y₀ hy₀
    let target := QMLPoly.const n (-π.denom)
    let projStep : LSPlusStep n := .projectLinear (π.steps.length - 1)
    let steps' := π.steps ++ [projStep]
    have hval' : lsPlusStepsValid axioms [] steps' = true := by
      rw [lsPlusStepsValid_append, π.valid]
      simp [lsPlusStepsValid, projStep, LSPlusStep.isValid, hlt]
      simpa [List.getD_eq_getElem?_getD, hlt] using hsem
    have hlen' : (lsPlusRun [] steps').length = steps'.length := by
      rw [lsPlusRun_length, List.length_nil, Nat.zero_add]
    have hlast_eq : (lsPlusRun [] steps').getD (steps'.length - 1) (.zero n) =
        projStep.evalLine (lsPlusRun [] π.steps) := by
      dsimp only [steps']
      rw [lsPlusRun_append, List.length_append, List.length_singleton, Nat.add_sub_cancel]
      simp only [lsPlusRun, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
    have hlt' : steps'.length - 1 < (lsPlusRun [] steps').length := by
      rw [hlen']; dsimp only [steps']; rw [List.length_append, List.length_singleton]; omega
    have hdeg' : ((lsPlusRun [] steps').getD (steps'.length - 1) (.zero n)).degBound ≤ 1 := by
      rw [hlast_eq]; simp [projStep, LSPlusStep.evalLine]
    have hr' : ((lsPlusRun [] steps').getD (steps'.length - 1) (.zero n)).round ≤ r := by
      rw [hlast_eq]; dsimp only [projStep, LSPlusStep.evalLine]; exact hle
    have hnn := lsPlusSteps_sound_lsPlusMatPolytope P axioms hax r steps' y₀ hy₀ hval'
      (steps'.length - 1) hlt' hdeg' hr'
    rw [hlast_eq] at hnn
    dsimp only [projStep, LSPlusStep.evalLine] at hnn
    rwa [evalPointQ_eq_of_equiv y₀ (QMLPoly.compress_equiv _)] at hnn
  have hnn := hmom_nonneg y hy
  rw [evalPointQ_eq_of_equiv y heq, evalPointQ_const] at hnn
  linarith [π.denom_pos]

/-- Soundness of `LSPlusCNFProof cnf` against `LSPlusMatPolytope r (cnfToPolySystem cnf)`:
any surviving `LSPlusMatPolytope r` point forces every `LSPlusCNFProof cnf` to have `r < π.rounds`. -/
theorem lsPlusCNFProof_sound_lsPlusMatPolytope {n r : Nat} {cnf : CNF n}
    (π : LSPlusCNFProof cnf) {y : Fin n → ℚ}
    (hy : LSPlusMatPolytope r (cnfToPolySystem cnf) y) : ¬ π.rounds ≤ r := by
  refine lsPlusProof_sound_lsPlusMatPolytope (P := cnfToPolySystem cnf) (axioms := cnfToQMLAxioms cnf)
    ?_ π hy
  intro ax hmem
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
  refine ⟨le_trans (QMLPoly.maxDeg_ofClause_le c) ?_, fun z hz => ?_⟩
  · dsimp only [clauseAxDeg]; split_ifs <;> omega
  · rw [evalPointQ_eq_of_equiv z (ofClause_equiv_cpLineqToQMLPoly c),
      evalPointQ_cpLineqToQMLPoly_nonneg_iff]
    exact hz.2 (clauseToCPLineq c) (List.mem_map.mpr ⟨c, hc, rfl⟩)

/-! ## Section 2: Unconditional `Ω(n)`-Round `LS₊` Lower Bounds on Hypercubes, Parity & Expanders -/

/-- For any half-integral point `x ∈ K` whose adjacent flips `x[j := 0], x[j := 1]` along
every `x_j = 1 / 2` stay in `K`, the product moment matrix `prodMomentMat x` gives a full
`PSDProtectionWitness K (prodMomentMat x) x`. -/
theorem halfIntegral_prodMomentMat_psdProtected {n : Nat} {K : (Fin n → ℚ) → Prop}
    {x : Fin n → ℚ} (hx : HalfIntegral x) (hKx : K x)
    (hflip : ∀ j : Fin n, x j = (1 : ℚ) / 2 → K (updatePoint x j 0) ∧ K (updatePoint x j 1)) :
    PSDProtectionWitness K (prodMomentMat x) x := by
  have hcube := halfIntegral_inUnitCube hx
  refine ⟨⟨prodMomentMat_symm x, rfl, fun i => ⟨rfl, rfl, by simp [prodMomentMat]⟩, ?_, ?_, ?_⟩,
    prodMomentMat_psd hcube⟩
  · refine ⟨zero_le_one, fun i => ?_, fun _ => ?_⟩
    · simp only [prodMomentMat, Fin.cases_zero, Fin.cases_succ]
      exact hcube i
    · have hid : (fun i : Fin n => prodMomentMat x i.succ 0 / prodMomentMat x 0 0) = x :=
        funext fun i => by simp [prodMomentMat]
      rwa [hid]
  · intro j
    refine ⟨(hcube j).1, fun i => ?_, fun hjpos => ?_⟩
    · dsimp only [prodMomentMat]
      simp only [Fin.cases_zero, Fin.cases_succ]
      by_cases hij : i = j
      · subst hij; simp [hcube i]
      · simp only [hij, ↓reduceIte]
        exact ⟨mul_nonneg (hcube i).1 (hcube j).1,
          mul_le_of_le_one_left (hcube j).1 (hcube i).2⟩
    · rcases hx j with hj0 | hjhalf | hj1
      · dsimp only [prodMomentMat] at hjpos
        simp only [Fin.cases_zero, Fin.cases_succ, hj0] at hjpos
        exact False.elim (lt_irrefl (0 : ℚ) hjpos)
      · have heq : (fun i : Fin n => prodMomentMat x i.succ j.succ / prodMomentMat x 0 j.succ) =
            updatePoint x j 1 := by
          funext i
          dsimp only [prodMomentMat, updatePoint]
          simp only [Fin.cases_zero, Fin.cases_succ]
          by_cases hij : i = j
          · subst hij
            have hne : x i ≠ 0 := by linarith
            simp [hne]
          · have hne : x j ≠ 0 := by linarith
            simp only [hij, ↓reduceIte]
            field_simp [hne]
        rw [heq]
        exact (hflip j hjhalf).2
      · have heq : (fun i : Fin n => prodMomentMat x i.succ j.succ / prodMomentMat x 0 j.succ) = x := by
          funext i
          dsimp only [prodMomentMat]
          simp only [Fin.cases_zero, Fin.cases_succ]
          by_cases hij : i = j
          · subst hij; simp [hj1]
          · simp [hij, hj1]
        rwa [heq]
  · intro j
    have h1j : 0 ≤ 1 - prodMomentMat x 0 j.succ := sub_nonneg.mpr (hcube j).2
    refine ⟨h1j, fun i => ?_, fun hjpos => ?_⟩
    · dsimp only [prodMomentMat]
      simp only [Fin.cases_zero, Fin.cases_succ]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, sub_self, le_refl, true_and]; exact sub_nonneg.mpr (hcube i).2
      · simp only [hij, ↓reduceIte]
        have hfac : x i - x i * x j = x i * (1 - x j) := by ring
        rw [hfac]
        exact ⟨mul_nonneg (hcube i).1 (sub_nonneg.mpr (hcube j).2),
          mul_le_of_le_one_left (sub_nonneg.mpr (hcube j).2) (hcube i).2⟩
    · rcases hx j with hj0 | hjhalf | hj1
      · have heq : (fun i : Fin n => (prodMomentMat x i.succ 0 - prodMomentMat x i.succ j.succ) /
            (1 - prodMomentMat x 0 j.succ)) = x := by
          funext i
          dsimp only [prodMomentMat]
          simp only [Fin.cases_zero, Fin.cases_succ]
          by_cases hij : i = j
          · subst hij; simp [hj0]
          · simp [hij, hj0]
        rwa [heq]
      · have heq : (fun i : Fin n => (prodMomentMat x i.succ 0 - prodMomentMat x i.succ j.succ) /
            (1 - prodMomentMat x 0 j.succ)) = updatePoint x j 0 := by
          funext i
          dsimp only [prodMomentMat, updatePoint]
          simp only [Fin.cases_zero, Fin.cases_succ]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : (1 : ℚ) - x j ≠ 0 := by linarith
            simp only [hij, ↓reduceIte]
            have hfac : x i - x i * x j = x i * (1 - x j) := by ring
            rw [hfac]
            field_simp [hne]
        rw [heq]
        exact (hflip j hjhalf).1
      · dsimp only [prodMomentMat] at hjpos
        simp only [Fin.cases_zero, Fin.cases_succ, hj1, sub_self] at hjpos
        exact False.elim (lt_irrefl (0 : ℚ) hjpos)

private theorem filter_length_update_from_half_local {n : Nat} (x : Fin n → ℚ) (i : Fin n)
    (hi : x i = (1 : ℚ) / 2) (val : ℚ) (hval : val ≠ (1 : ℚ) / 2) :
    numHalves x = numHalves (updatePoint x i val) + 1 := by
  dsimp only [numHalves]
  have hgen : ∀ (xs : List (Fin n)), xs.Nodup → i ∈ xs →
      (xs.filter (fun j => decide (x j = (1 : ℚ) / 2))).length =
      (xs.filter (fun j => decide (updatePoint x i val j = (1 : ℚ) / 2))).length + 1 := by
    intro xs hnd hmem
    induction xs with
    | nil => cases hmem
    | cons a as ih =>
        obtain ⟨ha_nin, has_nd⟩ := List.nodup_cons.mp hnd
        rcases List.mem_cons.mp hmem with h_eq | has
        · subst h_eq
          have htail : as.filter (fun k => decide (updatePoint x i val k = (1 : ℚ) / 2)) =
              as.filter (fun k => decide (x k = (1 : ℚ) / 2)) := by
            refine List.filter_congr fun k hk => ?_
            have hne : k ≠ i := fun h => ha_nin (h ▸ hk)
            rw [updatePoint_ne x hne]
          simp only [List.filter_cons, updatePoint_self, decide_eq_false hval,
            decide_eq_true hi, ↓reduceIte, Bool.false_eq_true, List.length_cons, htail]
        · have hne : a ≠ i := fun h => ha_nin (h ▸ has)
          have ih' := ih has_nd has
          simp only [List.filter_cons, updatePoint_ne x hne]
          cases decide (x a = (1 : ℚ) / 2) <;> simp only [↓reduceIte, Bool.false_eq_true,
            List.length_cons] <;> omega
  exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)

private theorem halfFace_survives_lsPlusMatPolytope {n : Nat} (P : PolySystem n)
    (hbase : ∀ x : Fin n → ℚ, HalfFace 2 x → FracSol P x) :
    ∀ (k : Nat) (x : Fin n → ℚ), HalfFace (k + 2) x → LSPlusMatPolytope k P x := by
  intro k
  induction k with
  | zero => intro x hx; exact hbase x hx
  | succ k' ih =>
      intro x hx
      refine ⟨prodMomentMat x, halfIntegral_prodMomentMat_psdProtected hx.1
        (ih x ⟨hx.1, Nat.le_trans (Nat.le_succ _) hx.2⟩) (fun j hj => ⟨?_, ?_⟩)⟩
      · have hnum := filter_length_update_from_half_local x j hj 0 (by norm_num)
        exact ih _ ⟨halfIntegral_update_zero hx.1 j, by have := hx.2; omega⟩
      · have hnum := filter_length_update_from_half_local x j hj 1 (by norm_num)
        exact ih _ ⟨halfIntegral_update_one hx.1 j, by have := hx.2; omega⟩

/-- Every point on `HalfFace 2` lies in `FracSol (cnfToPolySystem (unsatParityCNF n))`. -/
theorem halfFace_two_fracSol_unsatParityCNF {n : Nat} {x : Fin n → ℚ} (hx : HalfFace 2 x) :
    FracSol (cnfToPolySystem (unsatParityCNF n)) x := by
  refine ⟨halfIntegral_inUnitCube hx.1, ?_⟩
  intro l hl
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
  have hvars : c.map Lit.var = List.finRange n := by
    rcases List.mem_append.mp hc with h1 | h2
    · exact parityClausesAux_map_var _ _ c h1
    · exact parityClausesAux_map_var _ _ c h2
  refine clause_holdsQ_of_two_halves c (halfIntegral_inUnitCube hx.1) ?_
  have hfilt : (c.filter (fun lt => decide (x lt.var = (1 : ℚ) / 2))).length =
      ((c.map Lit.var).filter (fun v => decide (x v = (1 : ℚ) / 2))).length := by
    rw [List.filter_map, List.length_map]
    rfl
  rw [hfilt, hvars]
  exact hx.2

private theorem allHalves_in_halfFace {n : Nat} :
    HalfFace n (fun _ : Fin n => (1 : ℚ) / 2) := by
  refine ⟨fun _ => Or.inr (Or.inl rfl), ?_⟩
  dsimp only [numHalves]
  have hf : (List.finRange n).filter (fun _ => decide ((1 : ℚ) / 2 = (1 : ℚ) / 2)) =
      List.finRange n := List.filter_eq_self.mpr (fun _ _ => decide_eq_true rfl)
  rw [hf, List.length_finRange]

/-- **Unconditional Exact Linear `n - 1` `LS₊` Round Lower Bound on `allCubeCNF n` (`n ≥ 2`):**
`(1/2, ..., 1/2) ∈ LSPlusMatPolytope (n - 2) (cnfToPolySystem (allCubeCNF n))` (and `LSPlusPolytope`),
so every `LSPlusCNFProof (allCubeCNF n)` requires at least `n - 1` rounds. -/
theorem allCubeCNF_lsPlus_linear_round_lb {n : Nat} (hn : 2 ≤ n) :
    (allCubeCNF n).Unsatisfiable ∧
    LSPlusMatPolytope (n - 2) (cnfToPolySystem (allCubeCNF n)) (fun _ => (1 : ℚ) / 2) ∧
    (∀ π : LSPlusCNFProof (allCubeCNF n), n - 1 ≤ π.rounds) := by
  have hsurv : LSPlusMatPolytope (n - 2) (cnfToPolySystem (allCubeCNF n)) (fun _ => (1 : ℚ) / 2) := by
    refine halfFace_survives_lsPlusMatPolytope (cnfToPolySystem (allCubeCNF n))
      (fun _ hx => halfFace_two_fracSol_allCubeCNF hx) (n - 2) (fun _ => (1 : ℚ) / 2) ?_
    have hh := allHalves_in_halfFace (n := n)
    refine ⟨hh.1, ?_⟩
    have hnum := hh.2
    omega
  refine ⟨allCubeCNF_unsat n, hsurv, fun π => ?_⟩
  by_contra hlt
  have hle : π.rounds ≤ n - 2 := by omega
  exact lsPlusCNFProof_sound_lsPlusMatPolytope π hsurv hle

/-- **Unconditional Exact Linear `n - 1` `LS₊` Round Lower Bound on `unsatParityCNF n` (`n ≥ 2`):**
`(1/2, ..., 1/2) ∈ LSPlusMatPolytope (n - 2) (cnfToPolySystem (unsatParityCNF n))`, forcing
`n - 1 ≤ π.rounds` for every `LSPlusCNFProof (unsatParityCNF n)`. -/
theorem unsatParityCNF_lsPlus_linear_round_lb {n : Nat} (hn : 2 ≤ n) :
    (unsatParityCNF n).Unsatisfiable ∧
    LSPlusMatPolytope (n - 2) (cnfToPolySystem (unsatParityCNF n)) (fun _ => (1 : ℚ) / 2) ∧
    (∀ π : LSPlusCNFProof (unsatParityCNF n), n - 1 ≤ π.rounds) := by
  have hsurv : LSPlusMatPolytope (n - 2) (cnfToPolySystem (unsatParityCNF n)) (fun _ => (1 : ℚ) / 2) := by
    refine halfFace_survives_lsPlusMatPolytope (cnfToPolySystem (unsatParityCNF n))
      (fun _ hx => halfFace_two_fracSol_unsatParityCNF hx) (n - 2) (fun _ => (1 : ℚ) / 2) ?_
    have hh := allHalves_in_halfFace (n := n)
    refine ⟨hh.1, ?_⟩
    have hnum := hh.2
    omega
  refine ⟨unsatParityCNF_unsat n, hsurv, fun π => ?_⟩
  by_contra hlt
  have hle : π.rounds ≤ n - 2 := by omega
  exact lsPlusCNFProof_sound_lsPlusMatPolytope π hsurv hle

private theorem evalPointQ_eq_sosPseudo_eval {n D : Nat} {cnf : CNF n}
    (E : SoSPseudoExpectation D cnf) {p : QMLPoly n} (hp : qmlSemDeg p ≤ 1) :
    evalPointQ (fun i => E.eval (QMLPoly.var i)) p = E.eval p := by
  have heq := qmlPoly_semDeg_le_one_equiv_affineForm hp
  rw [evalPointQ_eq_of_equiv _ heq, E.eval_eq_of_equiv heq]
  let f := AffineForm.ofQMLPoly p
  have hc_one : E.eval (QMLPoly.const n f.const) = f.const := by
    have hce : (QMLPoly.const n f.const).Equiv ((QMLPoly.one n).scale f.const) :=
      qmlPoly_equiv_of_forall_eval fun a => by simp
    rw [E.eval_eq_of_equiv hce]
    dsimp only [SoSPseudoExpectation.eval]
    rw [evalLinearQ_scale, E.norm_one, mul_one]
  have hfold_eval : ∀ xs : List (Fin n),
      E.eval (xs.foldr (fun i acc => ((QMLPoly.var i).scale (f.coeff i)).add acc)
        (QMLPoly.zero n)) =
      ratSum xs (fun i => f.coeff i * E.eval (QMLPoly.var i)) := by
    intro xs
    induction xs with
    | nil =>
        dsimp only [SoSPseudoExpectation.eval]
        simp [evalLinearQ, QMLPoly.zero, ratSum_nil]
    | cons i rest ih =>
        dsimp only [List.foldr_cons, SoSPseudoExpectation.eval] at ih ⊢
        rw [evalLinearQ_add, evalLinearQ_scale, ratSum_cons, ih]
  have h1 : f.toQMLPoly.coeff (Monomial.one n) = f.const := by
    dsimp only [AffineForm.toQMLPoly]
    rw [QMLPoly.coeff_add, QMLPoly.coeff_const]
    simp only [↓reduceIte]
    have hz : ∀ xs : List (Fin n),
        (xs.foldr (fun i acc => ((QMLPoly.var i).scale (f.coeff i)).add acc)
          (QMLPoly.zero n)).coeff (Monomial.one n) = 0 := by
      intro xs
      induction xs with
      | nil => simp [QMLPoly.zero, QMLPoly.coeff]
      | cons i rest ih =>
          simp only [List.foldr_cons, QMLPoly.coeff_add, QMLPoly.coeff_scale, ih, add_zero]
          have hne : Monomial.var i ≠ Monomial.one n := fun h => by
            have := congrArg Monomial.vars h; simp [Monomial.var, Monomial.one] at this
          simp [QMLPoly.var, QMLPoly.coeff, hne]
    rw [hz, add_zero]
  have hvar : ∀ j : Fin n, f.toQMLPoly.coeff (Monomial.var j) = f.coeff j := by
    intro j
    dsimp only [AffineForm.toQMLPoly]
    rw [QMLPoly.coeff_add, QMLPoly.coeff_const]
    have hne : Monomial.var j ≠ Monomial.one n := fun h => by
      have := congrArg Monomial.vars h; simp [Monomial.var, Monomial.one] at this
    simp only [hne, ↓reduceIte, zero_add]
    have hz : ∀ xs : List (Fin n), xs.Nodup →
        (xs.foldr (fun i acc => ((QMLPoly.var i).scale (f.coeff i)).add acc)
          (QMLPoly.zero n)).coeff (Monomial.var j) =
        if j ∈ xs then f.coeff j else 0 := by
      intro xs hnd
      induction xs with
      | nil => simp [QMLPoly.zero, QMLPoly.coeff]
      | cons i rest ih =>
          obtain ⟨hin, hrs⟩ := List.nodup_cons.mp hnd
          simp only [List.foldr_cons, QMLPoly.coeff_add, QMLPoly.coeff_scale, ih hrs]
          by_cases hij : i = j
          · subst hij
            simp [QMLPoly.var, QMLPoly.coeff, hin]
          · have hmv : Monomial.var i ≠ Monomial.var j := fun h => by
              have := congrArg Monomial.vars h; simp [Monomial.var] at this; exact hij this
            have hmem : (j ∈ i :: rest) ↔ (j ∈ rest) := by
              simp [Ne.symm hij]
            simp [QMLPoly.var, QMLPoly.coeff, hmv, hmem]
    rw [hz (List.finRange n) (List.nodup_finRange n)]
    simp [List.mem_finRange]
  dsimp only [evalPointQ]
  change f.toQMLPoly.coeff (Monomial.one n) +
      ratSum (List.finRange n) (fun i => f.toQMLPoly.coeff (Monomial.var i) * E.eval (QMLPoly.var i)) =
    E.eval f.toQMLPoly
  rw [h1]
  have hcon : ratSum (List.finRange n) (fun i => f.toQMLPoly.coeff (Monomial.var i) * E.eval (QMLPoly.var i)) =
      ratSum (List.finRange n) (fun i => f.coeff i * E.eval (QMLPoly.var i)) :=
    ratSum_congr fun i _ => by rw [hvar i]
  rw [hcon]
  dsimp only [AffineForm.toQMLPoly]
  dsimp only [SoSPseudoExpectation.eval] at hc_one hfold_eval ⊢
  rw [evalLinearQ_add, hc_one, hfold_eval]

private theorem lit_eq_var_pos {n : Nat} (i : Fin n) :
    QMLPoly.ofLit ⟨i, true⟩ = QMLPoly.var i := by
  rw [QMLPoly.ofLit]
  dsimp only [litPoly, QMLPoly.var]
  simp
  rfl

private theorem lit_neg_equiv {n : Nat} (i : Fin n) :
    (QMLPoly.ofLit ⟨i, false⟩).Equiv ((QMLPoly.one n).add ((QMLPoly.var i).scale (-1))) := by
  refine qmlPoly_equiv_of_forall_eval fun a => ?_
  rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval, QMLPoly.evalQ_add,
    QMLPoly.evalQ_one, QMLPoly.evalQ_scale, qmlPoly_evalQ_var_eq]
  cases ha : a i <;> simp [Lit.eval, ha]

private theorem ofLit_mul_ofLit_idem {n : Nat} (l₁ l₂ : Lit n) :
    (((QMLPoly.ofLit l₁).mul (QMLPoly.ofLit l₂)).mul
      ((QMLPoly.ofLit l₁).mul (QMLPoly.ofLit l₂))).Equiv
      ((QMLPoly.ofLit l₁).mul (QMLPoly.ofLit l₂)) := by
  refine qmlPoly_equiv_of_forall_eval fun a => ?_
  rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_mul, QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval,
    QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
  cases l₁.eval a <;> cases l₂.eval a <;> simp

/-- **Sum-of-Squares Pseudo-Expectation to `N_+^r` Matrix Protection (`sosPseudo_to_lsPlusMatPolytope`):**
Every valid degree-`D` `SoSPseudoExpectation D cnf` with `2 * r + 2 ≤ D` projects directly to a
surviving point `fun i => E.eval (QMLPoly.var i)` in `LSPlusMatPolytope r (cnfToPolySystem cnf)`
(via degree-`2` conditioning `SoSPseudoExpectation.condition`). -/
theorem sosPseudo_to_lsPlusMatPolytope : ∀ {n r D : Nat} {cnf : CNF n}
    (E : SoSPseudoExpectation D cnf), 2 * r + 2 ≤ D →
    LSPlusMatPolytope r (cnfToPolySystem cnf) (fun i => E.eval (QMLPoly.var i))
  | n, 0, D, cnf, E, hD => by
      refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
      · have hn := E.eval_ofLit_nonneg hD ⟨i, true⟩
        rwa [lit_eq_var_pos i] at hn
      · have hn := E.eval_ofLit_nonneg hD ⟨i, false⟩
        have had := E.eval_pos_add_neg i
        rw [lit_eq_var_pos i] at had
        linarith
      · intro l hl
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
        rw [← evalPointQ_cpLineqToQMLPoly_nonneg_iff]
        rw [← evalPointQ_eq_of_equiv _ (ofClause_equiv_cpLineqToQMLPoly c)]
        have hsd : qmlSemDeg (QMLPoly.ofClause c) ≤ 1 := by
          refine le_trans (qmlSemDeg_le_maxDeg _) (le_trans (QMLPoly.maxDeg_ofClause_le c) ?_)
          dsimp only [clauseAxDeg]; split_ifs <;> omega
        rw [evalPointQ_eq_sosPseudo_eval E hsd]
        have hax := E.axiom_nonneg c hc (QMLPoly.one n) (by
          have h1 : (QMLPoly.one n).maxDeg = 0 := by
            unfold QMLPoly.one QMLPoly.maxDeg; simp [Monomial.one, Monomial.deg]
          dsimp only [clauseAxDeg]; split_ifs <;> omega)
        change 0 ≤ E.eval (((QMLPoly.one n).mul (QMLPoly.one n)).mul (QMLPoly.ofClause c)) at hax
        have hm1 : ((QMLPoly.one n).mul (QMLPoly.one n)).mul (QMLPoly.ofClause c) |>.Equiv
            (QMLPoly.ofClause c) := by
          refine (QMLPoly.equiv_mul (QMLPoly.one_mul_equiv _) (QMLPoly.Equiv.refl _)).trans
            (QMLPoly.one_mul_equiv _)
        rw [E.eval_eq_of_equiv hm1] at hax
        exact hax
  | n, r' + 1, D, cnf, E, hD => by
      let Y : Fin (n + 1) → Fin (n + 1) → ℚ :=
        Fin.cases (Fin.cases 1 (fun j => E.eval (QMLPoly.var j)))
          (fun i => Fin.cases (E.eval (QMLPoly.var i))
            (fun j => E.eval ((QMLPoly.var i).mul (QMLPoly.var j))))
      have hsym : ∀ a b : Fin (n + 1), Y a b = Y b a := by
        refine Fin.cases ?_ ?_
        · refine Fin.cases rfl (fun _ => rfl)
        · intro i
          refine Fin.cases rfl ?_
          intro j
          dsimp only [Y]
          simp only [Fin.cases_succ]
          exact E.eval_eq_of_equiv (QMLPoly.mul_comm_equiv _ _)
      have hdiag : ∀ i : Fin n,
          Y 0 i.succ = E.eval (QMLPoly.var i) ∧
          Y i.succ 0 = E.eval (QMLPoly.var i) ∧
          Y i.succ i.succ = E.eval (QMLPoly.var i) := by
        intro i
        refine ⟨rfl, rfl, ?_⟩
        dsimp only [Y]
        simp only [Fin.cases_succ]
        rw [← lit_eq_var_pos i]
        exact E.eval_eq_of_equiv (QMLPoly.ofLit_mul_self_equiv ⟨i, true⟩)
      have hpsd : IsRatSOSPSD Y := by
        intro v
        let q : QMLPoly n := (QMLPoly.const n (v 0)).add
          ((List.finRange n).foldr (fun i acc => ((QMLPoly.var i).scale (v i.succ)).add acc)
            (QMLPoly.zero n))
        have hq_max : q.maxDeg ≤ 1 := by
          dsimp only [q]
          refine le_trans (QMLPoly.maxDeg_add_le _ _) (max_le (by simp) ?_)
          induction (List.finRange n) with
          | nil => simp
          | cons i rest ih =>
              simp only [List.foldr_cons]
              exact le_trans (QMLPoly.maxDeg_add_le _ _)
                (max_le (le_trans (QMLPoly.maxDeg_scale_le _ _) (qmlPoly_maxDeg_var_le i)) ih)
        have hq_sem : qmlSemDeg q ≤ 1 := le_trans (qmlSemDeg_le_maxDeg _) hq_max
        have hq_mul : ∀ rPoly : QMLPoly n,
            E.eval (q.mul rPoly) =
              v 0 * E.eval rPoly +
                ratSum (List.finRange n) (fun i => v i.succ * E.eval ((QMLPoly.var i).mul rPoly)) := by
          intro rPoly
          have hdist : (q.mul rPoly).Equiv ((rPoly.scale (v 0)).add
              (((List.finRange n).foldr (fun i acc => ((QMLPoly.var i).scale (v i.succ)).add acc)
                (QMLPoly.zero n)).mul rPoly)) := by
            dsimp only [q]
            refine (QMLPoly.add_mul_equiv _ _ _).trans (QMLPoly.equiv_add ?_ (QMLPoly.Equiv.refl _))
            refine qmlPoly_equiv_of_forall_eval fun a => by simp
          have he_add : ∀ p₁ p₂ : QMLPoly n, E.eval (p₁.add p₂) = E.eval p₁ + E.eval p₂ :=
            fun p₁ p₂ => by dsimp only [SoSPseudoExpectation.eval]; rw [evalLinearQ_add]
          have he_scale : ∀ c : ℚ, ∀ p₁ : QMLPoly n, E.eval (p₁.scale c) = c * E.eval p₁ :=
            fun c p₁ => by dsimp only [SoSPseudoExpectation.eval]; rw [evalLinearQ_scale]
          rw [E.eval_eq_of_equiv hdist, he_add, he_scale]
          congr 1
          induction (List.finRange n) with
          | nil =>
              have hz : ((QMLPoly.zero n).mul rPoly).Equiv (QMLPoly.zero n) :=
                qmlPoly_equiv_of_forall_eval fun a => by simp
              rw [List.foldr_nil, E.eval_eq_of_equiv hz]
              dsimp only [SoSPseudoExpectation.eval, evalLinearQ, QMLPoly.zero]
              simp [ratSum_nil]
          | cons i rest ih =>
              have hstep : ((((QMLPoly.var i).scale (v i.succ)).add (rest.foldr
                  (fun i acc => ((QMLPoly.var i).scale (v i.succ)).add acc) (QMLPoly.zero n))).mul
                    rPoly).Equiv
                  ((((QMLPoly.var i).mul rPoly).scale (v i.succ)).add ((rest.foldr
                    (fun i acc => ((QMLPoly.var i).scale (v i.succ)).add acc) (QMLPoly.zero n)).mul
                      rPoly)) :=
                (QMLPoly.add_mul_equiv _ _ _).trans
                  (QMLPoly.equiv_add (QMLPoly.scale_mul_equiv _ _ _) (QMLPoly.Equiv.refl _))
              rw [List.foldr_cons, E.eval_eq_of_equiv hstep, he_add, he_scale, ratSum_cons, ih]
        have hq_single : E.eval q =
            v 0 + ratSum (List.finRange n) (fun j => v j.succ * E.eval (QMLPoly.var j)) := by
          have hm1 : (q.mul (QMLPoly.one n)).Equiv q := QMLPoly.mul_one_equiv q
          rw [← E.eval_eq_of_equiv hm1, hq_mul (QMLPoly.one n)]
          have hn1 : E.eval (QMLPoly.one n) = 1 := E.norm_one
          rw [hn1, mul_one]
          congr 1
          refine ratSum_congr fun j _ => ?_
          rw [E.eval_eq_of_equiv (QMLPoly.mul_one_equiv (QMLPoly.var j))]
        have hq_var : ∀ i : Fin n, E.eval ((QMLPoly.var i).mul q) =
            v 0 * E.eval (QMLPoly.var i) +
              ratSum (List.finRange n)
                (fun j => v j.succ * E.eval ((QMLPoly.var i).mul (QMLPoly.var j))) := by
          intro i
          rw [E.eval_eq_of_equiv (QMLPoly.mul_comm_equiv _ _), hq_mul (QMLPoly.var i)]
          congr 1
          refine ratSum_congr fun j _ => ?_
          rw [E.eval_eq_of_equiv (QMLPoly.mul_comm_equiv (QMLPoly.var j) (QMLPoly.var i))]
        have hq_eval : E.eval (q.mul q) = quadForm Y v := by
          have hv_eq : v = Fin.cases (v 0) (fun i => v i.succ) := by
            funext a
            rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;> simp
          conv_rhs => rw [hv_eq]
          rw [quadForm_finRange_succ, hq_mul q, hq_single]
          dsimp only [Y]
          simp only [Fin.cases_zero, Fin.cases_succ, one_mul]
          congr 1
          · congr 1
            congr 1
            exact ratSum_congr fun j _ => by ring
          · refine ratSum_congr fun i _ => ?_
            rw [hq_var i]
            congr 1
            congr 1
            · ring
            · exact ratSum_congr fun j _ => by ring
        rw [← hq_eval]
        exact E.sq_nonneg q (by omega)
      have hy_cube : InUnitCube (fun i => E.eval (QMLPoly.var i)) := by
        intro i
        have h1 := E.eval_ofLit_nonneg (by omega) ⟨i, true⟩
        have h2 := E.eval_ofLit_nonneg (by omega) ⟨i, false⟩
        have had := E.eval_pos_add_neg i
        rw [lit_eq_var_pos i] at h1 had
        exact ⟨h1, by linarith⟩
      refine ⟨Y, ⟨hsym, rfl, hdiag, ?_, ?_, ?_⟩, hpsd⟩
      · refine ⟨zero_le_one, fun i => ?_, fun _ => ?_⟩
        · dsimp only [Y]; simp only [Fin.cases_zero, Fin.cases_succ]; exact hy_cube i
        · have heq : (fun i : Fin n => Y i.succ 0 / Y 0 0) = fun i => E.eval (QMLPoly.var i) :=
            funext fun i => by simp [Y]
          rw [heq]
          exact sosPseudo_to_lsPlusMatPolytope E (by omega)
      · intro j
        have h0_nn : 0 ≤ Y 0 j.succ := by
          dsimp only [Y]; simp only [Fin.cases_zero, Fin.cases_succ]; exact (hy_cube j).1
        refine ⟨h0_nn, fun i => ⟨?_, ?_⟩, fun hjpos => ?_⟩
        · dsimp only [Y]
          simp only [Fin.cases_zero, Fin.cases_succ]
          rw [← lit_eq_var_pos i, ← lit_eq_var_pos j,
            ← E.eval_eq_of_equiv (ofLit_mul_ofLit_idem ⟨i, true⟩ ⟨j, true⟩)]
          exact E.sq_nonneg _ (by
            have hm := QMLPoly.maxDeg_mul_le (QMLPoly.ofLit ⟨i, true⟩) (QMLPoly.ofLit ⟨j, true⟩)
            have hi := QMLPoly.maxDeg_ofLit_le (⟨i, true⟩ : Lit n)
            have hj := QMLPoly.maxDeg_ofLit_le (⟨j, true⟩ : Lit n)
            omega)
        · dsimp only [Y]
          simp only [Fin.cases_zero, Fin.cases_succ]
          have hsub_eq : E.eval (QMLPoly.var j) - E.eval ((QMLPoly.var i).mul (QMLPoly.var j)) =
              E.eval ((QMLPoly.ofLit ⟨j, true⟩).mul (QMLPoly.ofLit ⟨i, false⟩)) := by
            have heqv : ((QMLPoly.ofLit ⟨j, true⟩).mul (QMLPoly.ofLit ⟨i, false⟩)).Equiv
                ((QMLPoly.var j).add (((QMLPoly.var i).mul (QMLPoly.var j)).scale (-1))) := by
              refine qmlPoly_equiv_of_forall_eval fun a => ?_
              rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul,
                QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval, QMLPoly.ofLit,
                QMLPoly.evalQ_ofMLPoly, litPoly_eval, qmlPoly_evalQ_var_eq, qmlPoly_evalQ_var_eq]
              by_cases ha_i : a i = true <;> by_cases ha_j : a j = true <;>
                simp [Lit.eval, ha_i, ha_j]
            rw [E.eval_eq_of_equiv heqv]
            dsimp only [SoSPseudoExpectation.eval]
            rw [evalLinearQ_add, evalLinearQ_scale]
            ring
          have hnn : 0 ≤ E.eval (QMLPoly.var j) - E.eval ((QMLPoly.var i).mul (QMLPoly.var j)) := by
            rw [hsub_eq, ← E.eval_eq_of_equiv (ofLit_mul_ofLit_idem ⟨j, true⟩ ⟨i, false⟩)]
            exact E.sq_nonneg _ (by
              have hm := QMLPoly.maxDeg_mul_le (QMLPoly.ofLit ⟨j, true⟩) (QMLPoly.ofLit ⟨i, false⟩)
              have hj := QMLPoly.maxDeg_ofLit_le (⟨j, true⟩ : Lit n)
              have hi := QMLPoly.maxDeg_ofLit_le (⟨i, false⟩ : Lit n)
              omega)
          linarith
        · have hy_idem : ((QMLPoly.var j).mul (QMLPoly.var j)).Equiv (QMLPoly.var j) := by
            rw [← lit_eq_var_pos j]; exact QMLPoly.ofLit_mul_self_equiv ⟨j, true⟩
          have hjpos' : 0 < E.eval (QMLPoly.var j) := by
            simpa [Y] using hjpos
          let E' := E.condition (by omega) (QMLPoly.var j) (qmlPoly_maxDeg_var_le j) hy_idem hjpos'
          have heq : (fun i : Fin n => Y i.succ j.succ / Y 0 j.succ) =
              fun i => E'.eval (QMLPoly.var i) := by
            funext i
            dsimp only [Y, E']
            simp only [Fin.cases_zero, Fin.cases_succ]
            rw [E.condition_eval, E.eval_eq_of_equiv (QMLPoly.mul_comm_equiv _ _)]
          rw [heq]
          exact sosPseudo_to_lsPlusMatPolytope E' (by omega)
      · intro j
        have h0_nn : 0 ≤ 1 - Y 0 j.succ := by
          dsimp only [Y]; simp only [Fin.cases_zero, Fin.cases_succ]; exact sub_nonneg.mpr (hy_cube j).2
        have hj_neg_eq : E.eval (QMLPoly.ofLit ⟨j, false⟩) = 1 - Y 0 j.succ := by
          have had := E.eval_pos_add_neg j
          rw [lit_eq_var_pos j] at had
          dsimp only [Y]; simp only [Fin.cases_zero, Fin.cases_succ]
          linarith
        refine ⟨h0_nn, fun i => ⟨?_, ?_⟩, fun hjpos => ?_⟩
        · dsimp only [Y]
          simp only [Fin.cases_zero, Fin.cases_succ]
          have hsub_eq : E.eval (QMLPoly.var i) - E.eval ((QMLPoly.var i).mul (QMLPoly.var j)) =
              E.eval ((QMLPoly.ofLit ⟨j, false⟩).mul (QMLPoly.ofLit ⟨i, true⟩)) := by
            have heqv : ((QMLPoly.ofLit ⟨j, false⟩).mul (QMLPoly.ofLit ⟨i, true⟩)).Equiv
                ((QMLPoly.var i).add (((QMLPoly.var i).mul (QMLPoly.var j)).scale (-1))) := by
              refine qmlPoly_equiv_of_forall_eval fun a => ?_
              rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul,
                QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval, QMLPoly.ofLit,
                QMLPoly.evalQ_ofMLPoly, litPoly_eval, qmlPoly_evalQ_var_eq, qmlPoly_evalQ_var_eq]
              by_cases ha_i : a i = true <;> by_cases ha_j : a j = true <;>
                simp [Lit.eval, ha_i, ha_j]
            rw [E.eval_eq_of_equiv heqv]
            dsimp only [SoSPseudoExpectation.eval]
            rw [evalLinearQ_add, evalLinearQ_scale]
            ring
          rw [hsub_eq, ← E.eval_eq_of_equiv (ofLit_mul_ofLit_idem ⟨j, false⟩ ⟨i, true⟩)]
          exact E.sq_nonneg _ (by
            have hm := QMLPoly.maxDeg_mul_le (QMLPoly.ofLit ⟨j, false⟩) (QMLPoly.ofLit ⟨i, true⟩)
            have hj := QMLPoly.maxDeg_ofLit_le (⟨j, false⟩ : Lit n)
            have hi := QMLPoly.maxDeg_ofLit_le (⟨i, true⟩ : Lit n)
            omega)
        · dsimp only [Y]
          simp only [Fin.cases_zero, Fin.cases_succ]
          have hsub_eq : (1 - E.eval (QMLPoly.var j)) -
              (E.eval (QMLPoly.var i) - E.eval ((QMLPoly.var i).mul (QMLPoly.var j))) =
              E.eval ((QMLPoly.ofLit ⟨j, false⟩).mul (QMLPoly.ofLit ⟨i, false⟩)) := by
            have heqv : ((QMLPoly.ofLit ⟨j, false⟩).mul (QMLPoly.ofLit ⟨i, false⟩)).Equiv
                (((QMLPoly.one n).add ((QMLPoly.var j).scale (-1))).add
                  (((QMLPoly.var i).add (((QMLPoly.var i).mul (QMLPoly.var j)).scale (-1))).scale (-1))) := by
              refine qmlPoly_equiv_of_forall_eval fun a => ?_
              rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_one,
                QMLPoly.evalQ_scale, QMLPoly.evalQ_scale, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
                QMLPoly.evalQ_mul, QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval,
                QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval, qmlPoly_evalQ_var_eq,
                qmlPoly_evalQ_var_eq]
              by_cases ha_i : a i = true <;> by_cases ha_j : a j = true <;>
                simp [Lit.eval, ha_i, ha_j]
            rw [E.eval_eq_of_equiv heqv]
            dsimp only [SoSPseudoExpectation.eval]
            rw [evalLinearQ_add, evalLinearQ_add, evalLinearQ_scale, evalLinearQ_scale,
              evalLinearQ_add, evalLinearQ_scale, E.norm_one]
            ring
          have hnn : 0 ≤ (1 - E.eval (QMLPoly.var j)) -
              (E.eval (QMLPoly.var i) - E.eval ((QMLPoly.var i).mul (QMLPoly.var j))) := by
            rw [hsub_eq, ← E.eval_eq_of_equiv (ofLit_mul_ofLit_idem ⟨j, false⟩ ⟨i, false⟩)]
            exact E.sq_nonneg _ (by
              have hm := QMLPoly.maxDeg_mul_le (QMLPoly.ofLit ⟨j, false⟩) (QMLPoly.ofLit ⟨i, false⟩)
              have hj := QMLPoly.maxDeg_ofLit_le (⟨j, false⟩ : Lit n)
              have hi := QMLPoly.maxDeg_ofLit_le (⟨i, false⟩ : Lit n)
              omega)
          linarith
        · have hjpos' : 0 < E.eval (QMLPoly.ofLit ⟨j, false⟩) := by linarith
          let E' := E.condition (by omega) (QMLPoly.ofLit ⟨j, false⟩)
            (QMLPoly.maxDeg_ofLit_le _) (QMLPoly.ofLit_mul_self_equiv _) hjpos'
          have heq : (fun i : Fin n => (Y i.succ 0 - Y i.succ j.succ) / (1 - Y 0 j.succ)) =
              fun i => E'.eval (QMLPoly.var i) := by
            funext i
            have hce := E.condition_eval (by omega) (QMLPoly.ofLit ⟨j, false⟩)
              (QMLPoly.maxDeg_ofLit_le _) (QMLPoly.ofLit_mul_self_equiv _) hjpos' (QMLPoly.var i)
            dsimp only [Y, E']
            simp only [Fin.cases_zero, Fin.cases_succ]
            rw [hce, hj_neg_eq]
            have hY_neg : 1 - Y 0 j.succ = 1 - E.eval (QMLPoly.var j) := rfl
            rw [hY_neg]
            have hnum : E.eval ((QMLPoly.ofLit ⟨j, false⟩).mul (QMLPoly.var i)) =
                E.eval (QMLPoly.var i) - E.eval ((QMLPoly.var i).mul (QMLPoly.var j)) := by
              have heqv : ((QMLPoly.ofLit ⟨j, false⟩).mul (QMLPoly.var i)).Equiv
                  ((QMLPoly.var i).add (((QMLPoly.var i).mul (QMLPoly.var j)).scale (-1))) := by
                refine qmlPoly_equiv_of_forall_eval fun a => ?_
                rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul,
                  QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval, qmlPoly_evalQ_var_eq,
                  qmlPoly_evalQ_var_eq]
                by_cases ha_i : a i = true <;> by_cases ha_j : a j = true <;>
                  simp [Lit.eval, ha_i, ha_j]
              rw [E.eval_eq_of_equiv heqv]
              dsimp only [SoSPseudoExpectation.eval]
              rw [evalLinearQ_add, evalLinearQ_scale]
              ring
            rw [hnum]
          rw [heq]
          exact sosPseudo_to_lsPlusMatPolytope E' (by omega)

/-- **Grigoriev–Schoenebeck Linear `LS₊` Round Lower Bound on Expander Tseitin Systems
(`lsPlus_expander_tseitin_linear_round_lb`):**
For every `n ≥ 12080` and every RHS `b : Fin (2 * n) → Bool` outside the `𝔽₂`-column space of
`explicitExpanderMat n`:
1. `f2LinearSystemCNF (explicitExpanderMat n) b` is unsatisfiable;
2. `LSPlusMatPolytope ((n / 604 - 1) / 2 - 9) (cnfToPolySystem (f2LinearSystemCNF (explicitExpanderMat n) b))`
   is nonempty (witnessed by `explicitExpander_sos_pseudoExpectation`);
3. Every `LSPlusCNFProof (f2LinearSystemCNF (explicitExpanderMat n) b)` requires
   **linearly many `LS₊` rounds**: `n / 604 - 18 < 2 * π.rounds + 2` (and `n / 1208 - 9 ≤ π.rounds`). -/
theorem lsPlus_expander_tseitin_linear_round_lb (n : Nat) (hn : 12080 ≤ n)
    (b : Fin (2 * n) → Bool) (hunsat : ∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) :
    (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
    (∃ y : Fin n → ℚ, LSPlusMatPolytope ((n / 604 - 1) / 2 - 9)
      (cnfToPolySystem (f2LinearSystemCNF (explicitExpanderMat n) b)) y) ∧
    (∀ π : LSPlusCNFProof (f2LinearSystemCNF (explicitExpanderMat n) b),
      n / 604 - 18 < 2 * π.rounds + 2 ∧ n / 1208 - 9 ≤ π.rounds) := by
  obtain ⟨u, hker, hrhs⟩ := f2_inconsistent_has_dual_cert (explicitExpanderMat n) b hunsat
  have hU := f2LinearSystem_unsat_of_dual_cert (explicitExpanderMat n) b u hker hrhs
  let E := explicitExpander_sos_pseudoExpectation n hn b
  have hsurv : LSPlusMatPolytope ((n / 604 - 1) / 2 - 9)
      (cnfToPolySystem (f2LinearSystemCNF (explicitExpanderMat n) b))
      (fun i => E.eval (QMLPoly.var i)) :=
    sosPseudo_to_lsPlusMatPolytope E (by omega)
  refine ⟨hU, ⟨_, hsurv⟩, fun π => ?_⟩
  have hsos := explicitExpander_sos_degree_lb n (by omega) b (lsPlusToSoS π)
  have hdeg : (lsPlusToSoS π).degree ≤ 2 * π.rounds + 2 := lsPlus_embeds_in_sos π
  rcases hsos with hgt | hlt
  · have h2 : n / 604 - 18 < 2 * π.rounds + 2 := Nat.lt_of_lt_of_le hgt hdeg
    exact ⟨h2, by omega⟩
  · exfalso; omega

/-! ## Section 3: Exact `N_+(PHP_n) = ∅` Impossibility & 4-Way `PHP_n` Rank Dichotomy -/

private theorem decodePhpVar_phpVar {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    decodePhpVar n (phpVar n i j) = (i, j) := by
  have heq := phpVar_inj (phpVar_decodePhpVar n (phpVar n i j))
  exact Prod.ext heq.1 heq.2

private theorem ratSum_phpHole_eq {n : Nat} (j : Fin n) (f : Fin ((n + 1) * n) → ℚ) :
    ratSum (List.finRange ((n + 1) * n)) (fun a => if (decodePhpVar n a).2 = j then f a else 0) =
      ratSum (List.finRange (n + 1)) (fun i => f (phpVar n i j)) := by
  have hsplit : ∀ a : Fin ((n + 1) * n),
      (if (decodePhpVar n a).2 = j then f a else 0) =
        ratSum (List.finRange (n + 1)) (fun i => if i = (decodePhpVar n a).1 ∧
          (decodePhpVar n a).2 = j then f a else 0) := by
    intro a
    by_cases hj : (decodePhpVar n a).2 = j
    · simp only [hj, ↓reduceIte, and_true]
      exact (ratSum_ite_eq_of_nodup (List.nodup_finRange (n + 1))
        (List.mem_finRange (decodePhpVar n a).1) (fun _ => f a)).symm
    · simp only [hj, ↓reduceIte, and_false]
      exact (ratSum_zero_of_all fun _ _ => rfl).symm
  rw [ratSum_congr (fun a _ => hsplit a), ratSum_comm_list]
  refine ratSum_congr fun i _ => ?_
  have hiff : ∀ a : Fin ((n + 1) * n),
      (i = (decodePhpVar n a).1 ∧ (decodePhpVar n a).2 = j) ↔ a = phpVar n i j := by
    intro a
    constructor
    · rintro ⟨hi, hj⟩
      rw [← phpVar_decodePhpVar n a, ← hi, hj]
    · intro ha
      subst ha
      simp [decodePhpVar_phpVar i j]
  have hcon : ∀ a : Fin ((n + 1) * n),
      (if i = (decodePhpVar n a).1 ∧ (decodePhpVar n a).2 = j then f a else 0) =
      if a = phpVar n i j then f a else 0 :=
    fun a => if_congr (hiff a) rfl rfl
  rw [ratSum_congr (fun a _ => hcon a),
    ratSum_ite_eq_of_nodup (List.nodup_finRange ((n + 1) * n)) (List.mem_finRange (phpVar n i j))]

private theorem phpTotality_fracSol_ge_one {n : Nat} {y : Fin ((n + 1) * n) → ℚ}
    (hy : FracSol (cnfToPolySystem (phpCNF n)) y) (i : Fin (n + 1)) :
    1 ≤ ratSum (List.finRange n) (fun j => y (phpVar n i j)) := by
  have hcl : cpHoldsQ (clauseToCPLineq (phpTotalityClause n i)) y :=
    hy.2 _ (List.mem_map.mpr ⟨_, phpTotalityClause_mem_phpCNF n i, rfl⟩)
  have hsum := clauseToCPLineq_lhsQ_add_negs (phpTotalityClause n i) y
  rw [cgRatSum_eq_ratSum] at hsum
  have hneg0 : (intSum (phpTotalityClause n i) (fun l => if l.sign then 0 else 1) : ℚ) = 0 := by
    have hz : intSum (phpTotalityClause n i) (fun l => if l.sign then 0 else 1) = 0 := by
      dsimp only [phpTotalityClause]
      induction (List.finRange n) with
      | nil => exact intSum_nil _
      | cons j rest ih =>
          rw [List.map_cons, intSum_cons]
          simp [ih]
    rw [hz, Int.cast_zero]
  have hrhs1 : ((clauseToCPLineq (phpTotalityClause n i)).rhs : ℚ) = 1 := by
    dsimp only [clauseToCPLineq]
    have hz : intSum (phpTotalityClause n i) (fun l => if l.sign then 0 else 1) = 0 := by
      have : ((intSum (phpTotalityClause n i) (fun l => if l.sign then 0 else 1) : Int) : ℚ) = 0 := hneg0
      exact_mod_cast this
    rw [hz]
    norm_num
  have hlhs_eq : cpLhsQ (clauseToCPLineq (phpTotalityClause n i)) y =
      ratSum (List.finRange n) (fun j => y (phpVar n i j)) := by
    rw [hneg0, add_zero] at hsum
    rw [hsum]
    dsimp only [phpTotalityClause]
    rw [ratSum_map]
    exact ratSum_congr fun j _ => rfl
  dsimp only [cpHoldsQ] at hcl
  linarith

private theorem phpInjectivity_fracSol_le_one {n : Nat} {z : Fin ((n + 1) * n) → ℚ}
    (hz : FracSol (cnfToPolySystem (phpCNF n)) z) {i₁ i₂ : Fin (n + 1)} (hne : i₁ ≠ i₂)
    (j : Fin n) : z (phpVar n i₁ j) + z (phpVar n i₂ j) ≤ 1 := by
  have hcl : cpHoldsQ (clauseToCPLineq (phpInjectivityClause n i₁ i₂ j)) z := by
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hz.2 _ (List.mem_map.mpr ⟨_, phpInjectivityClause_mem_phpCNF hlt j, rfl⟩)
    · have hcl' := hz.2 _ (List.mem_map.mpr ⟨_, phpInjectivityClause_mem_phpCNF hlt j, rfl⟩)
      have hsum := clauseToCPLineq_lhsQ_add_negs (phpInjectivityClause n i₂ i₁ j) z
      rw [cgRatSum_eq_ratSum] at hsum
      have hneg2 : (intSum (phpInjectivityClause n i₂ i₁ j) (fun l => if l.sign then 0 else 1) : ℚ) = 2 := by
        dsimp only [phpInjectivityClause]
        rw [intSum_cons, intSum_cons, intSum_nil]
        norm_num
      have hrhs : ((clauseToCPLineq (phpInjectivityClause n i₂ i₁ j)).rhs : ℚ) = -1 := by
        dsimp only [clauseToCPLineq, phpInjectivityClause]
        rw [intSum_cons, intSum_cons, intSum_nil]
        norm_num
      rw [hneg2] at hsum
      dsimp only [cpHoldsQ, phpInjectivityClause] at hcl' hsum ⊢
      rw [ratSum_cons, ratSum_cons, ratSum_nil] at hsum
      have hcp : cpLhsQ (clauseToCPLineq [{ var := phpVar n i₂ j, sign := false },
          { var := phpVar n i₁ j, sign := false }]) z =
          -z (phpVar n i₂ j) - z (phpVar n i₁ j) := by
        simp only [Bool.false_eq_true, ↓reduceIte] at hsum
        linarith
      have hr : -1 ≤ -z (phpVar n i₂ j) - z (phpVar n i₁ j) := by
        change ((clauseToCPLineq (phpInjectivityClause n i₂ i₁ j)).rhs : ℚ) ≤
            cpLhsQ (clauseToCPLineq (phpInjectivityClause n i₂ i₁ j)) z at hcl'
        dsimp only [phpInjectivityClause] at hcl'
        rw [← hcp]
        have hrhs' : ((clauseToCPLineq [{ var := phpVar n i₂ j, sign := false },
            { var := phpVar n i₁ j, sign := false }]).rhs : ℚ) = -1 := hrhs
        linarith
      have hsum_target := clauseToCPLineq_lhsQ_add_negs (phpInjectivityClause n i₁ i₂ j) z
      rw [cgRatSum_eq_ratSum] at hsum_target
      have hneg_t : (intSum (phpInjectivityClause n i₁ i₂ j) (fun l => if l.sign then 0 else 1) : ℚ) = 2 := by
        dsimp only [phpInjectivityClause]
        rw [intSum_cons, intSum_cons, intSum_nil]
        norm_num
      rw [hneg_t] at hsum_target
      dsimp only [phpInjectivityClause] at hsum_target
      rw [ratSum_cons, ratSum_cons, ratSum_nil] at hsum_target
      have hcp_t : cpLhsQ (clauseToCPLineq [{ var := phpVar n i₁ j, sign := false },
          { var := phpVar n i₂ j, sign := false }]) z =
          -z (phpVar n i₁ j) - z (phpVar n i₂ j) := by
        simp only [Bool.false_eq_true, ↓reduceIte] at hsum_target
        linarith
      have hrhs_t : ((clauseToCPLineq [{ var := phpVar n i₁ j, sign := false },
          { var := phpVar n i₂ j, sign := false }]).rhs : ℚ) = -1 := by
        dsimp only [clauseToCPLineq]
        rw [intSum_cons, intSum_cons, intSum_nil]; norm_num
      linarith
  have hsum := clauseToCPLineq_lhsQ_add_negs (phpInjectivityClause n i₁ i₂ j) z
  rw [cgRatSum_eq_ratSum] at hsum
  have hneg_t : (intSum (phpInjectivityClause n i₁ i₂ j) (fun l => if l.sign then 0 else 1) : ℚ) = 2 := by
    dsimp only [phpInjectivityClause]
    rw [intSum_cons, intSum_cons, intSum_nil]
    norm_num
  rw [hneg_t] at hsum
  dsimp only [phpInjectivityClause] at hsum
  rw [ratSum_cons, ratSum_cons, ratSum_nil] at hsum
  have hcp_t : cpLhsQ (clauseToCPLineq (phpInjectivityClause n i₁ i₂ j)) z =
      -z (phpVar n i₁ j) - z (phpVar n i₂ j) := by
    dsimp only [phpInjectivityClause]
    simp only [Bool.false_eq_true, ↓reduceIte] at hsum
    linarith
  have hrhs : ((clauseToCPLineq (phpInjectivityClause n i₁ i₂ j)).rhs : ℚ) = -1 := by
    dsimp only [clauseToCPLineq, phpInjectivityClause]
    rw [intSum_cons, intSum_cons, intSum_nil]; norm_num
  dsimp only [cpHoldsQ] at hcl
  linarith

/-- **Exact `M_+(PHP_n) = ∅` Impossibility (`php_has_no_psd_protection_witness`):**
For every `n : Nat`, no rational vector `y` and symmetric matrix `Y` satisfies
`PSDProtectionWitness (FracSol (cnfToPolySystem (phpCNF n))) Y y`: PSD constraints on each hole's
moment block force `∑_i y_{i,j} ≤ 1` (`j < n`), contradicting pigeon totality `∑_j y_{i,j} ≥ 1`. -/
theorem php_has_no_psd_protection_witness (n : Nat)
    (Y : Fin ((n + 1) * n + 1) → Fin ((n + 1) * n + 1) → ℚ) (y : Fin ((n + 1) * n) → ℚ) :
    ¬ PSDProtectionWitness (FracSol (cnfToPolySystem (phpCNF n))) Y y := by
  intro hY
  have hy0 : FracSol (cnfToPolySystem (phpCNF n)) y := by
    have h0 := hY.col_zero
    have heq : (fun a : Fin ((n + 1) * n) => Y a.succ 0 / Y 0 0) = y := funext fun a => by
      rw [hY.norm_zero, (hY.diag_eq a).2.1, div_one]
    rw [← heq]
    exact h0.2.2 (by rw [hY.norm_zero]; exact zero_lt_one)
  have hpig : (n + 1 : ℚ) ≤
      ratSum (List.finRange (n + 1)) (fun i => ratSum (List.finRange n) (fun j => y (phpVar n i j))) := by
    have hc : (n + 1 : ℚ) = ratSum (List.finRange (n + 1)) (fun _ => (1 : ℚ)) := by
      rw [ratSum_const_local, List.length_finRange]; push_cast; ring
    rw [hc]
    exact ratSum_le_of_all fun i _ => phpTotality_fracSol_ge_one hy0 i
  have hhole_le : ∀ j : Fin n, ratSum (List.finRange (n + 1)) (fun i => y (phpVar n i j)) ≤ 1 := by
    intro j
    have hzero_off : ∀ i₁ i₂ : Fin (n + 1), i₁ ≠ i₂ →
        Y (phpVar n i₁ j).succ (phpVar n i₂ j).succ = 0 := by
      intro i₁ i₂ hne
      let u := phpVar n i₁ j
      let w := phpVar n i₂ j
      have hcol := hY.col_pos u
      rcases eq_or_lt_of_le hcol.1 with h0 | hpos
      · have hw := hcol.2.1 w
        have hwe : Y w.succ u.succ = 0 := by linarith
        rwa [hY.symm u.succ w.succ]
      · let z : Fin ((n + 1) * n) → ℚ := fun a => Y a.succ u.succ / Y 0 u.succ
        have hz : FracSol (cnfToPolySystem (phpCNF n)) z := hcol.2.2 hpos
        have hzu : z u = 1 := by
          dsimp only [z]
          rw [(hY.diag_eq u).2.2, (hY.diag_eq u).1, div_self]
          have : Y 0 u.succ ≠ 0 := ne_of_gt hpos
          rwa [← (hY.diag_eq u).1]
        have hinj := phpInjectivity_fracSol_le_one hz hne j
        have hzw_nn : 0 ≤ z w := (hz.1 w).1
        have hzw0 : z w = 0 := by linarith
        have hnum0 : Y w.succ u.succ = 0 := by
          dsimp only [z] at hzw0
          rw [div_eq_zero_iff] at hzw0
          rcases hzw0 with h | h
          · exact h
          · exact False.elim (ne_of_gt hpos h)
        rwa [hY.symm u.succ w.succ]
    let v : Fin ((n + 1) * n + 1) → ℚ :=
      Fin.cases 1 (fun a => if (decodePhpVar n a).2 = j then -1 else 0)
    have hquad := hY.psd v
    rw [quadForm_finRange_succ] at hquad
    let S := ratSum (List.finRange (n + 1)) (fun i => y (phpVar n i j))
    have hrow0 : ratSum (List.finRange ((n + 1) * n)) (fun a => Y 0 a.succ * v a.succ) = -S := by
      dsimp only [v]
      simp only [Fin.cases_succ]
      have hcon : ∀ a : Fin ((n + 1) * n),
          Y 0 a.succ * (if (decodePhpVar n a).2 = j then (-1 : ℚ) else 0) =
          if (decodePhpVar n a).2 = j then -y a else 0 := by
        intro a; rw [(hY.diag_eq a).1]; split_ifs <;> ring
      rw [ratSum_congr (fun a _ => hcon a), ratSum_phpHole_eq j (fun a => -y a), ratSum_neg]
    have hblock : ratSum (List.finRange ((n + 1) * n)) (fun a => v a.succ *
        (Y a.succ 0 * 1 + ratSum (List.finRange ((n + 1) * n)) (fun b => Y a.succ b.succ * v b.succ))) =
        0 := by
      have hin : ∀ a : Fin ((n + 1) * n),
          v a.succ * (Y a.succ 0 * 1 +
            ratSum (List.finRange ((n + 1) * n)) (fun b => Y a.succ b.succ * v b.succ)) =
          if (decodePhpVar n a).2 = j then -(y a -
            ratSum (List.finRange (n + 1)) (fun i₂ => Y a.succ (phpVar n i₂ j).succ)) else 0 := by
        intro a
        dsimp only [v]
        simp only [Fin.cases_succ]
        by_cases ha : (decodePhpVar n a).2 = j
        · simp only [ha, ↓reduceIte]
          have hb : ratSum (List.finRange ((n + 1) * n)) (fun b =>
              Y a.succ b.succ * (if (decodePhpVar n b).2 = j then (-1 : ℚ) else 0)) =
              -ratSum (List.finRange (n + 1)) (fun i₂ => Y a.succ (phpVar n i₂ j).succ) := by
            have hcb : ∀ b : Fin ((n + 1) * n),
                Y a.succ b.succ * (if (decodePhpVar n b).2 = j then (-1 : ℚ) else 0) =
                if (decodePhpVar n b).2 = j then -Y a.succ b.succ else 0 := by
              intro b; split_ifs <;> ring
            rw [ratSum_congr (fun b _ => hcb b), ratSum_phpHole_eq j (fun b => -Y a.succ b.succ),
              ratSum_neg]
          rw [hb, (hY.diag_eq a).2.1]
          ring
        · simp [ha]
      rw [ratSum_congr (fun a _ => hin a),
        ratSum_phpHole_eq j (fun a => -(y a -
          ratSum (List.finRange (n + 1)) (fun i₂ => Y a.succ (phpVar n i₂ j).succ))),
        ratSum_neg]
      have hall0 : ratSum (List.finRange (n + 1)) (fun i₁ => y (phpVar n i₁ j) -
          ratSum (List.finRange (n + 1)) (fun i₂ => Y (phpVar n i₁ j).succ (phpVar n i₂ j).succ)) = 0 := by
        refine ratSum_zero_of_all fun i₁ _ => ?_
        have hdiag_only : ratSum (List.finRange (n + 1))
            (fun i₂ => Y (phpVar n i₁ j).succ (phpVar n i₂ j).succ) = y (phpVar n i₁ j) := by
          have hcon : ∀ i₂ : Fin (n + 1),
              Y (phpVar n i₁ j).succ (phpVar n i₂ j).succ =
              if i₂ = i₁ then y (phpVar n i₁ j) else 0 := by
            intro i₂
            by_cases heq : i₂ = i₁
            · subst heq; simp [(hY.diag_eq (phpVar n i₂ j)).2.2]
            · simp [heq, hzero_off i₁ i₂ (fun h => heq h.symm)]
          rw [ratSum_congr (fun i₂ _ => hcon i₂),
            ratSum_ite_eq_of_nodup (List.nodup_finRange (n + 1)) (List.mem_finRange i₁)]
        rw [hdiag_only, sub_self]
      rw [hall0, neg_zero]
    dsimp only [v] at hrow0 hblock
    simp only [Fin.cases_succ] at hrow0 hblock
    rw [hY.norm_zero, mul_one, hrow0, hblock, add_zero] at hquad
    linarith
  have hall_holes :
      ratSum (List.finRange n) (fun j => ratSum (List.finRange (n + 1)) (fun i => y (phpVar n i j))) ≤
      (n : ℚ) := by
    have hc : (n : ℚ) = ratSum (List.finRange n) (fun _ => (1 : ℚ)) := by
      rw [ratSum_const_local, List.length_finRange]; ring
    rw [hc]
    exact ratSum_le_of_all fun j _ => hhole_le j
  rw [ratSum_comm_list] at hpig
  linarith

/-- **Exact Round-`1` `LS₊` Collapse on `PHP_n` (`php_lsPlusMatPolytope_empty`):**
For every `n : Nat` and `r ≥ 1`, `LSPlusMatPolytope r (cnfToPolySystem (phpCNF n))` is empty. -/
theorem php_lsPlusMatPolytope_empty {n r : Nat} (hr : 1 ≤ r) (y : Fin ((n + 1) * n) → ℚ) :
    ¬ LSPlusMatPolytope r (cnfToPolySystem (phpCNF n)) y := by
  intro hy
  have hy1 : LSPlusMatPolytope 1 (cnfToPolySystem (phpCNF n)) y :=
    lsPlusMatPolytope_mono_le hr (cnfToPolySystem (phpCNF n)) y hy
  obtain ⟨Y, hY⟩ := hy1
  exact php_has_no_psd_protection_witness n Y y hY

/-- **4-Paradigm `PHP_n` Dichotomy (`php_lsPlus_vs_ls_and_cg`):**
On `phpCNF n`, unifies the exact separation across four lift-and-project / cutting-planes
proof systems:
1. `LS₊` Matrix Protection collapses at Round `1` (`LSPlusMatPolytope 1 (cnfToPolySystem (phpCNF n)) = ∅`);
2. `LS₊` proves `phpCNF n` unsatisfiable in **at most `1` round** and **`≤ 6 * (n + 1) ^ 3 + 20` steps**;
3. Linear Lovász–Schrijver (`LSProof`) requires **`n - 1` rounds**;
4. Chvátal–Gomory / Cutting Planes (`CPProof`) requires only **`Nat.log 2 n + 1` rounds**;
5. Tree Sherali–Adams (`TreeSAProof`) requires exponential size **`≥ 2 ^ (n - 1)`**. -/
theorem php_lsPlus_vs_ls_and_cg (n : Nat) :
    (∀ r : Nat, 1 ≤ r → ∀ y, ¬ LSPlusMatPolytope r (cnfToPolySystem (phpCNF n)) y) ∧
    (∃ π : LSPlusCNFProof (phpCNF n), π.rounds ≤ 1 ∧ π.size ≤ 6 * (n + 1) ^ 3 + 20) ∧
    (∀ π : LSProof (phpCNF n), n - 1 ≤ π.rounds ∧ n ≤ π.rounds + 1) ∧
    (HasCGRefutation (Nat.log 2 n + 1) (cnfToPolySystem (phpCNF n)) ∧
      ∃ π : CPProof (phpCNF n), cpDivisionDepth π ≤ Nat.log 2 n + 1) ∧
    (∀ T : TreeSAProof (phpCNF n), 2 ^ (n - 1) ≤ T.leaves ∧ 2 ^ (n - 1) ≤ T.size) :=
  ⟨fun _ hr y => php_lsPlusMatPolytope_empty hr y,
   php_lsPlus_round1_poly_refutation n,
   fun π => php_lovasz_schrijver_rounds_lower_bound n π,
   php_cgRank_natLog_upper_bound n,
   fun T => php_tree_sa_exp_lower_bound n T⟩

end PNP.LSPlusProtectionAndPHPLowerBound


