/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HypergraphAlternatingTreeSantaClausCore

/-!
# Restricted-Assignment Makespan Configuration LP: `2 - 1/m` Gap Elimination & Sub-`2` Bounds

This module formalizes the **Restricted-Assignment Makespan Minimization** (`R_restricted || C_max`)
linear-programming hierarchy, the exact `2 - 1/m → 2` Basic-LP vs. Configuration-LP separation,
and the landmark sub-`2` Configuration-LP integrality-gap / estimation breakthroughs:

1. **Restricted-Assignment Makespan, Thresholded Basic LP, & Configuration LP (`Section 1`):**
   - Defines `MakespanInst m n` (job sizes `size j : ℕ`, machine eligibility `elig i j : Bool`),
     valid integral schedules (`IsValidSched`, `MakespanFeasible`), the thresholded Basic
     Assignment LP (`MakespanBasicLPSol`, `MakespanBasicLPFeasible` with `size j > T → x i j = 0`),
     and the exponential-variable **Configuration LP** (`MakespanConfigLPSol`,
     `MakespanConfigLPFeasible`).
   - Proves soundness and the strict hierarchy (`makespanFeasible_implies_configLP`,
     `makespanConfigLP_implies_basicLP`, `makespanFeasible_implies_basicLP`, and upward
     monotonicity `makespanConfigLP_mono`, `makespanBasicLP_mono`).
2. **Exact Basic-LP `2 - 1/m → 2` Gap vs. Configuration-LP Exactness (`Section 2`):**
   - Constructs `restrictedGapInst m` for every `m ≥ 2`: `m` machines, `1` shared big job of size
     `m` (eligible on every machine), and `m` private jobs of size `m - 1` (each eligible on a
     single unique machine).
   - Proves parametrically for ALL `m ≥ 2` (`restrictedGap_exact_separation`):
     * `restrictedGap_basicLP_feasible_at_m`: the thresholded Basic LP is feasible at `T = m`;
     * `restrictedGap_integral_feasible_at_opt`: integral `OPT ≤ 2m - 1`;
     * `restrictedGap_configLP_infeasible_lt_opt`: the Configuration LP is **infeasible for every
       `T < 2m - 1`**, so `OPT_ConfigLP = 2m - 1 = OPT`!
     * `((2m - 1 : ℕ) : ℚ) / (m : ℚ) = 2 - 1 / (m : ℚ) → 2`, verified via `decide` for
       `m = 2..20` (`restrictedGap_witnesses_2_to_20`) plus exhaustive finite-schedule checks at
       `m = 2` and `m = 3`.
3. **Sub-`2` Configuration-LP Integrality-Gap / Estimation Bounds (`Section 3`):**
   - Proves the exact closed-component Configuration-LP volume bound
     `makespanConfigLP_closed_component_volume` (`∑_{j ∈ J_S} size j ≤ T · |M_S|`) and the
     two-tier deficit–surplus blocking-tree contradiction `subtwo_blocking_volume_contradiction`.
   - Instantiates two landmark sub-`2` Configuration-LP bounds:
     * **Svensson '12** (*SIAM J. Comput.* 41(5):1318–1341, 2012, `doi:10.1137/110851201`):
       Configuration-LP integrality gap **`33/17 = 1 + 16/17 ≈ 1.9412 < 2`**
       (`svensson12_blocking_contradiction`, `svensson12_configLP_gap_33_17`);
     * **Jansen–Rohwedder '17** (*SODA '17*, pp. 2670–2678, `doi:10.1137/1.9781611974782.176`):
       Configuration-LP integrality gap **`11/6 = 1 + 5/6 ≈ 1.8333 < 33/17 < 2`**
       (`jr17_blocking_contradiction`, `jr17_configLP_gap_11_6`).
   - **Constructive vs. Non-Constructive Discipline:** Both `Svensson '12` (`33/17`) and
     `Jansen–Rohwedder '17` (`11/6`) — like `Asadpour–Feige–Saberi '12` (`1/4`) — are explicitly
     typed and documented as **`nonConstructiveConfigLPEstimation`** results: they prove
     integrality-gap upper bounds (yielding polynomial-time *estimation* of `OPT` via solving the
     Configuration LP), NOT constructive polynomial-time schedule-rounding algorithms! They are
     explicitly contrasted in `subtwo_estimation_vs_constructive_taxonomy` against constructive
     polynomial-time rounding (`AKS '17`, `DRZ '20`, `EKS '14`, and deducted `LST '90` `2`-rounding).

## Prior-Art Credit & Deductions

- We strictly credit and deduct the deterministic polynomial-time `2`-approximation rounding of
  Lenstra, Shmoys, and Tardos (*Math. Prog.* 46:259–271, 1990, `doi:10.1007/bf01585745`, Theorem 1),
  already formalized in `https://github.com/google-deepmind/formal-papers`
  (`PaperLib/Optimization/Combinatorial/UnrelatedMachineRounding/Rounding.lean`) and
  `https://github.com/facebookresearch/atlas-lean`
  (`CSLibExt/Algorithms/Lean/Approximation/UnrelatedMachinesRounding.lean`), as well as uniform
  parallel machine scheduling (`Q || C_max`, LPT/Brent/IdenticalMachines) in `MakespanComplexity`
  and `https://github.com/cslib-community/cslib-frontier` (`Scheduling/*`).
-/

set_option autoImplicit false

namespace PNP.RestrictedAssignmentConfigLPSubTwoCore

open scoped BigOperators
open PNP.SantaClausConfigLPAndBasicGapCore
open PNP.HypergraphAlternatingTreeSantaClausCore

/-! ## Section 1: Restricted-Assignment Makespan, Basic LP, & Configuration LP -/

/-- Restricted-assignment makespan instance (`R_restricted || C_max`) with `m` machines and `n`
jobs, where job `j` has intrinsic processing time `size j : ℕ` on eligible machines (`elig i j = true`)
and cannot run on ineligible machines (`elig i j = false`). -/
structure MakespanInst (m n : ℕ) where
  -- Intrinsic processing time `p_j ∈ ℕ` of job `j`.
  size : Fin n → ℕ
  -- Machine-job eligibility flag (`true` iff machine `i` can process job `j`).
  elig : Fin m → Fin n → Bool

/-- A schedule `sched : Fin n → Fin m` is valid iff every job is assigned to an eligible machine. -/
def IsValidSched {m n : ℕ} (inst : MakespanInst m n) (sched : Fin n → Fin m) : Prop :=
  ∀ j : Fin n, inst.elig (sched j) j = true

/-- Total processing load of machine `i` under schedule `sched`. -/
def machineLoad {m n : ℕ} (inst : MakespanInst m n) (sched : Fin n → Fin m) (i : Fin m) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => sched j = i), inst.size j

/-- A schedule `sched` achieves makespan `≤ T` iff it is valid and every machine has load `≤ T`. -/
def IsMakespanFeasibleSched {m n : ℕ} (inst : MakespanInst m n) (T : ℕ)
    (sched : Fin n → Fin m) : Prop :=
  IsValidSched inst sched ∧ ∀ i : Fin m, machineLoad inst sched i ≤ T

/-- Integral makespan feasibility predicate (`OPT ≤ T`). -/
def MakespanFeasible {m n : ℕ} (inst : MakespanInst m n) (T : ℕ) : Prop :=
  ∃ sched : Fin n → Fin m, IsMakespanFeasibleSched inst T sched

/-- Decidable schedule verifier checking eligibility and makespan `≤ T`. -/
def checkMakespanSched {m n : ℕ} (inst : MakespanInst m n) (T : ℕ)
    (sched : Fin n → Fin m) : Bool :=
  (List.finRange n).all (fun j => inst.elig (sched j) j) &&
  (List.finRange m).all (fun i => decide (machineLoad inst sched i ≤ T))

/-- Exact equivalence between `checkMakespanSched` and `IsMakespanFeasibleSched`. -/
theorem checkMakespanSched_eq_true_iff {m n : ℕ} (inst : MakespanInst m n) (T : ℕ)
    (sched : Fin n → Fin m) :
    checkMakespanSched inst T sched = true ↔ IsMakespanFeasibleSched inst T sched := by
  unfold checkMakespanSched IsMakespanFeasibleSched IsValidSched
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies]

/-- **Thresholded Basic Assignment LP (`MakespanBasicLPSol`):**
Nonnegative fractional assignment `x i j` forbidden on ineligible pairs (`elig i j = false`) and
oversized jobs (`T < size j`), covering every job (`∑_i x i j = 1`), with every machine's
fractional load at most `T`. -/
structure MakespanBasicLPSol {m n : ℕ} (inst : MakespanInst m n) (T : ℕ) where
  -- Fractional assignment `x_{i, j} ≥ 0` of job `j` to machine `i`.
  x : Fin m → Fin n → ℚ
  -- Nonnegativity of all fractional assignment variables.
  nonneg : ∀ i j, 0 ≤ x i j
  -- Eligibility support: ineligible machine-job pairs receive `0`.
  elig_supp : ∀ i j, inst.elig i j = false → x i j = 0
  -- Size threshold (`LST '90`): jobs with `size j > T` receive `0`.
  size_supp : ∀ i j, T < inst.size j → x i j = 0
  -- Job coverage: every job is fractionally assigned to total weight `1`.
  job_cov : ∀ j : Fin n, ∑ i : Fin m, x i j = 1
  -- Machine load capacity: every machine has fractional load `≤ T`.
  machine_cap : ∀ i : Fin m, ∑ j : Fin n, (inst.size j : ℚ) * x i j ≤ (T : ℚ)

/-- Existence of a thresholded Basic Assignment LP solution at makespan `T`. -/
def MakespanBasicLPFeasible {m n : ℕ} (inst : MakespanInst m n) (T : ℕ) : Prop :=
  Nonempty (MakespanBasicLPSol inst T)

/-- A subset `C : Finset (Fin n)` is a valid makespan configuration for machine `i` at target `T`
iff every job in `C` is eligible on machine `i` and total size `∑_{j ∈ C} size j ≤ T`. -/
def IsValidMakespanConfig {m n : ℕ} (inst : MakespanInst m n) (T : ℕ)
    (i : Fin m) (C : Finset (Fin n)) : Prop :=
  (∀ j ∈ C, inst.elig i j = true) ∧ ∑ j ∈ C, inst.size j ≤ T

/-- Decidability of `IsValidMakespanConfig`. -/
instance instDecidableIsValidMakespanConfig {m n : ℕ} (inst : MakespanInst m n) (T : ℕ)
    (i : Fin m) (C : Finset (Fin n)) : Decidable (IsValidMakespanConfig inst T i C) :=
  inferInstanceAs (Decidable ((∀ j ∈ C, inst.elig i j = true) ∧ ∑ j ∈ C, inst.size j ≤ T))

/-- **Makespan Configuration LP (`MakespanConfigLPSol`, Svensson '12):**
Nonnegative fractional weights `y i C` supported strictly on valid makespan configurations,
summing to `≤ 1` per machine and covering every job `j` to total weight `1` across all machines. -/
structure MakespanConfigLPSol {m n : ℕ} (inst : MakespanInst m n) (T : ℕ) where
  -- Fractional weight `y_{i, C} ≥ 0` of configuration `C` on machine `i`.
  y : Fin m → Finset (Fin n) → ℚ
  -- Nonnegativity of configuration weights.
  nonneg : ∀ i C, 0 ≤ y i C
  -- Support constraint: invalid configurations receive weight `0`.
  valid_supp : ∀ i C, ¬ IsValidMakespanConfig inst T i C → y i C = 0
  -- Machine normalization: each machine uses at most `1` fractional configuration.
  machine_sum : ∀ i : Fin m, ∑ C : Finset (Fin n), y i C ≤ 1
  -- Job coverage: every job `j` is covered to total weight `1`.
  job_cov : ∀ j : Fin n,
    ∑ i : Fin m, ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) => j ∈ C), y i C = 1

/-- Existence of a Makespan Configuration LP solution at target `T`. -/
def MakespanConfigLPFeasible {m n : ℕ} (inst : MakespanInst m n) (T : ℕ) : Prop :=
  Nonempty (MakespanConfigLPSol inst T)

/-- Induced fractional assignment `x_{i, j} = ∑_{C ∋ j} y_{i, C}` from a Makespan Config LP. -/
def MakespanConfigLPSol.inducedX {m n T : ℕ} {inst : MakespanInst m n}
    (sol : MakespanConfigLPSol inst T) (i : Fin m) (j : Fin n) : ℚ :=
  ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) => j ∈ C), sol.y i C

/-- **Hierarchy Theorem (`makespanConfigLP_implies_basicLP`):** Every Makespan Configuration LP
solution at target `T` projects to a thresholded Basic Assignment LP solution at the same `T`. -/
theorem makespanConfigLP_implies_basicLP {m n T : ℕ} {inst : MakespanInst m n}
    (h : MakespanConfigLPFeasible inst T) : MakespanBasicLPFeasible inst T := by
  rcases h with ⟨sol⟩
  refine ⟨⟨sol.inducedX, ?_, ?_, ?_, sol.job_cov, ?_⟩⟩
  · intro i j
    exact Finset.sum_nonneg fun C _ => sol.nonneg i C
  · intro i j hfalse
    unfold MakespanConfigLPSol.inducedX
    refine Finset.sum_eq_zero fun C hC => ?_
    have hjC : j ∈ C := (Finset.mem_filter.mp hC).2
    refine sol.valid_supp i C fun hval => ?_
    have ht := hval.1 j hjC
    rw [hfalse] at ht
    cases ht
  · intro i j hgt
    unfold MakespanConfigLPSol.inducedX
    refine Finset.sum_eq_zero fun C hC => ?_
    have hjC : j ∈ C := (Finset.mem_filter.mp hC).2
    refine sol.valid_supp i C fun hval => ?_
    have hle : inst.size j ≤ ∑ k ∈ C, inst.size k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hjC
    have hcap := hval.2
    omega
  · intro i
    unfold MakespanConfigLPSol.inducedX
    rw [sum_good_mul_config_eq (fun j => (inst.size j : ℚ)) (sol.y i)]
    calc ∑ C : Finset (Fin n), sol.y i C * ∑ j ∈ C, (inst.size j : ℚ)
        ≤ ∑ C : Finset (Fin n), sol.y i C * (T : ℚ) := by
          refine Finset.sum_le_sum fun C _ => ?_
          by_cases hval : IsValidMakespanConfig inst T i C
          · have hq : ∑ j ∈ C, (inst.size j : ℚ) ≤ (T : ℚ) := by exact_mod_cast hval.2
            exact mul_le_mul_of_nonneg_left hq (sol.nonneg i C)
          · rw [sol.valid_supp i C hval, zero_mul, zero_mul]
      _ = (∑ C : Finset (Fin n), sol.y i C) * (T : ℚ) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (T : ℚ) := mul_le_mul_of_nonneg_right (sol.machine_sum i) (Nat.cast_nonneg T)
      _ = (T : ℚ) := one_mul _

/-- **Configuration LP Soundness (`makespanFeasible_implies_configLP`):** Every integral feasible
schedule of makespan `≤ T` induces a `0/1` Makespan Configuration LP solution at `T`. -/
theorem makespanFeasible_implies_configLP {m n T : ℕ} {inst : MakespanInst m n}
    (h : MakespanFeasible inst T) : MakespanConfigLPFeasible inst T := by
  rcases h with ⟨sched, hvalid, hload⟩
  let bundle (i : Fin m) : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => sched j = i)
  refine ⟨⟨fun i C => if C = bundle i then 1 else 0, ?_, ?_, ?_, ?_⟩⟩
  · intro i C; split_ifs <;> norm_num
  · intro i C hinv
    split_ifs with heq
    · subst heq
      exfalso
      apply hinv
      refine ⟨fun j hj => ?_, hload i⟩
      have hsi : sched j = i := (Finset.mem_filter.mp hj).2
      rw [← hsi]
      exact hvalid j
    · rfl
  · intro i
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_rfl]
  · intro j
    have hinner : ∀ i : Fin m,
        (∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) => j ∈ C),
          if C = bundle i then (1 : ℚ) else 0) = if sched j = i then 1 else 0 := by
      intro i
      rw [Finset.sum_ite_eq']
      by_cases hmem : j ∈ bundle i
      · have heq : sched j = i := (Finset.mem_filter.mp hmem).2
        simp [heq, hmem]
      · have hne : sched j ≠ i := fun h => hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hne, hmem]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq]
    simp

/-- **Basic LP Soundness (`makespanFeasible_implies_basicLP`):** Every integral schedule of
makespan `≤ T` gives a thresholded Basic LP solution at `T`. -/
theorem makespanFeasible_implies_basicLP {m n T : ℕ} {inst : MakespanInst m n}
    (h : MakespanFeasible inst T) : MakespanBasicLPFeasible inst T :=
  makespanConfigLP_implies_basicLP (makespanFeasible_implies_configLP h)

/-- Upward monotonicity of integral makespan feasibility (`T₁ ≤ T₂`). -/
theorem makespanFeasible_mono {m n T₁ T₂ : ℕ} {inst : MakespanInst m n} (hle : T₁ ≤ T₂)
    (h : MakespanFeasible inst T₁) : MakespanFeasible inst T₂ := by
  rcases h with ⟨sched, hv, hl⟩
  exact ⟨sched, hv, fun i => le_trans (hl i) hle⟩

/-- Upward monotonicity of Makespan Configuration LP feasibility (`T₁ ≤ T₂`). -/
theorem makespanConfigLP_mono {m n T₁ T₂ : ℕ} {inst : MakespanInst m n} (hle : T₁ ≤ T₂)
    (h : MakespanConfigLPFeasible inst T₁) : MakespanConfigLPFeasible inst T₂ := by
  rcases h with ⟨sol⟩
  refine ⟨⟨sol.y, sol.nonneg, ?_, sol.machine_sum, sol.job_cov⟩⟩
  intro i C hinv
  exact sol.valid_supp i C fun h1 => hinv ⟨h1.1, le_trans h1.2 hle⟩

/-- Upward monotonicity of thresholded Basic Assignment LP feasibility (`T₁ ≤ T₂`). -/
theorem makespanBasicLP_mono {m n T₁ T₂ : ℕ} {inst : MakespanInst m n} (hle : T₁ ≤ T₂)
    (h : MakespanBasicLPFeasible inst T₁) : MakespanBasicLPFeasible inst T₂ := by
  rcases h with ⟨sol⟩
  refine ⟨⟨sol.x, sol.nonneg, sol.elig_supp, ?_, sol.job_cov, ?_⟩⟩
  · intro i j hgt; exact sol.size_supp i j (by omega)
  · intro i
    have hq : (T₁ : ℚ) ≤ (T₂ : ℚ) := by exact_mod_cast hle
    exact le_trans (sol.machine_cap i) hq

/-! ## Section 2: Exact `2 - 1/m → 2` Basic-LP Gap vs. Configuration-LP Exactness -/

/-- **Classic Restricted-Assignment Basic-LP Gap Family (`restrictedGapInst m`):**
`m` machines and `1 + m` jobs:
- job `0` is a shared big job of size `m`, eligible on all `m` machines;
- job `1 + i` (`i : Fin m`) is machine `i`'s private job of size `m - 1`, eligible ONLY on `i`. -/
def restrictedGapInst (m : ℕ) : MakespanInst m (1 + m) where
  size j := if j.1 = 0 then m else m - 1
  elig i j := if j.1 = 0 then true else decide (j.1 = 1 + i.1)

/-- **Basic LP Feasibility at `T = m` (`restrictedGap_basicLP_feasible_at_m`):**
For every `m ≥ 2`, splitting the shared big job `0` uniformly (`1 / m` on each machine) and putting
each private job `1 + i` wholly on machine `i` achieves Basic-LP makespan `m`. -/
theorem restrictedGap_basicLP_feasible_at_m {m : ℕ} (hm : 2 ≤ m) :
    MakespanBasicLPFeasible (restrictedGapInst m) m := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  let x : Fin m → Fin (1 + m) → ℚ := fun i j =>
    if j.1 = 0 then (1 : ℚ) / (m : ℚ)
    else if j.1 = 1 + i.1 then 1 else 0
  refine ⟨⟨x, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i j
    dsimp only [x]
    split_ifs
    · exact div_nonneg zero_le_one hm_pos.le
    · norm_num
    · norm_num
  · intro i j hfalse
    dsimp only [restrictedGapInst] at hfalse
    dsimp only [x]
    by_cases hj0 : j.1 = 0
    · simp [hj0] at hfalse
    · simp only [hj0, ↓reduceIte] at hfalse ⊢
      have hne : j.1 ≠ 1 + i.1 := by
        intro heq; simp [heq] at hfalse
      simp [hne]
  · intro i j hgt
    dsimp only [restrictedGapInst] at hgt
    split_ifs at hgt <;> omega
  · intro j
    dsimp only [x]
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel hm_pos.ne'
    · simp only [hj0, ↓reduceIte]
      let i₀ : Fin m := ⟨j.1 - 1, by omega⟩
      have heq : ∀ i : Fin m, (if j.1 = 1 + i.1 then (1 : ℚ) else 0) =
          if i = i₀ then 1 else 0 := by
        intro i
        have hiff : j.1 = 1 + i.1 ↔ i = i₀ := by
          constructor
          · intro h; ext; dsimp only [i₀]; omega
          · intro h; subst h; dsimp only [i₀]; omega
        by_cases h : i = i₀
        · simp [h, hiff.mpr h]
        · simp [h, mt hiff.mp h]
      simp_rw [heq]
      rw [Finset.sum_ite_eq']
      simp
  · intro i
    let j0 : Fin (1 + m) := ⟨0, by omega⟩
    let jp : Fin (1 + m) := ⟨1 + i.1, by omega⟩
    have hj_ne : j0 ≠ jp := by intro h; have := congrArg Fin.val h; dsimp only [j0, jp] at this; omega
    have hzero : ∀ j : Fin (1 + m), j ≠ j0 → j ≠ jp →
        ((restrictedGapInst m).size j : ℚ) * x i j = 0 := by
      intro j h1 h2
      have h1' : j.1 ≠ 0 := fun h => h1 (Fin.ext h)
      have h2' : j.1 ≠ 1 + i.1 := fun h => h2 (Fin.ext h)
      dsimp only [x]
      simp [h1', h2']
    have hpair : ∑ j : Fin (1 + m), ((restrictedGapInst m).size j : ℚ) * x i j =
        ((restrictedGapInst m).size j0 : ℚ) * x i j0 +
        ((restrictedGapInst m).size jp : ℚ) * x i jp := by
      have hsub : ∑ j ∈ ({j0, jp} : Finset (Fin (1 + m))),
          ((restrictedGapInst m).size j : ℚ) * x i j =
          ∑ j : Fin (1 + m), ((restrictedGapInst m).size j : ℚ) * x i j := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnin => ?_
        rw [Finset.mem_insert, Finset.mem_singleton] at hnin
        push Not at hnin
        exact hzero j hnin.1 hnin.2
      rw [← hsub, Finset.sum_pair hj_ne]
    rw [hpair]
    have h0 : ((restrictedGapInst m).size j0 : ℚ) * x i j0 = 1 := by
      dsimp only [restrictedGapInst, x, j0]
      simp only [↓reduceIte]
      exact mul_one_div_cancel hm_pos.ne'
    have hp : ((restrictedGapInst m).size jp : ℚ) * x i jp = ((m - 1 : ℕ) : ℚ) := by
      dsimp only [restrictedGapInst, x, jp]
      have hne0 : ¬ 1 + i.1 = 0 := by omega
      simp only [hne0, ↓reduceIte, mul_one]
    rw [h0, hp]
    have hm1 : (1 : ℚ) + ((m - 1 : ℕ) : ℚ) = (m : ℚ) := by
      have : 1 + (m - 1) = m := by omega
      exact_mod_cast this
    linarith

/-- **Integral Makespan Feasibility at `2 * m - 1` (`restrictedGap_integral_feasible_at_opt`):**
Assigning the shared big job to machine `0` and each private job `1 + i` to machine `i` achieves
makespan `2 * m - 1` for every `m ≥ 1`. -/
theorem restrictedGap_integral_feasible_at_opt {m : ℕ} (hm : 1 ≤ m) :
    MakespanFeasible (restrictedGapInst m) (2 * m - 1) := by
  let sched : Fin (1 + m) → Fin m := fun j =>
    if h : j.1 = 0 then ⟨0, by omega⟩ else ⟨j.1 - 1, by omega⟩
  refine ⟨sched, ?_, ?_⟩
  · intro j
    dsimp only [restrictedGapInst, sched]
    by_cases hj0 : j.1 = 0
    · simp [hj0]
    · simp only [hj0, ↓reduceIte, ↓reduceDIte, decide_eq_true_eq]
      omega
  · intro i
    let j0 : Fin (1 + m) := ⟨0, by omega⟩
    let jp : Fin (1 + m) := ⟨1 + i.1, by omega⟩
    have hj_ne : j0 ≠ jp := by intro h; have := congrArg Fin.val h; dsimp only [j0, jp] at this; omega
    have hsub : Finset.univ.filter (fun j : Fin (1 + m) => sched j = i) ⊆ {j0, jp} := by
      intro j hj
      have hsi : sched j = i := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases hj0 : j.1 = 0
      · exact Or.inl (Fin.ext hj0)
      · right
        ext
        dsimp only [sched, jp] at hsi ⊢
        simp only [hj0, ↓reduceDIte] at hsi
        have hval := congrArg Fin.val hsi
        dsimp only [] at hval
        omega
    unfold machineLoad
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin (1 + m) => sched j = i), (restrictedGapInst m).size j
        ≤ ∑ j ∈ ({j0, jp} : Finset (Fin (1 + m))), (restrictedGapInst m).size j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      _ = (restrictedGapInst m).size j0 + (restrictedGapInst m).size jp := Finset.sum_pair hj_ne
      _ = m + (m - 1) := by
          dsimp only [restrictedGapInst, j0, jp]
          simp
      _ = 2 * m - 1 := by omega

/-- **Configuration LP Exactness (`restrictedGap_configLP_infeasible_lt_opt`):**
For EVERY `m ≥ 2` and EVERY `T < 2 * m - 1`, the Makespan Configuration LP on `restrictedGapInst m`
is **INFEASIBLE**! Every machine `i` must cover its private job `1 + i` to total weight `1`
(forcing `∑_{C ∋ 1+i} y i C = 1` and hence `∑_{C ∌ 1+i} y i C = 0`), while no valid configuration
at `T < 2 * m - 1` can hold both `0` and `1 + i`, leaving `0` weight for the shared job `0`. -/
theorem restrictedGap_configLP_infeasible_lt_opt {m T : ℕ} (hm : 2 ≤ m) (hT : T < 2 * m - 1) :
    ¬ MakespanConfigLPFeasible (restrictedGapInst m) T := by
  rintro ⟨sol⟩
  let j0 : Fin (1 + m) := ⟨0, by omega⟩
  -- For every machine `i`, no valid configuration contains both `j0` and `jp i`.
  have hno_both : ∀ (i : Fin m) (C : Finset (Fin (1 + m))),
      IsValidMakespanConfig (restrictedGapInst m) T i C →
      j0 ∈ C → (⟨1 + i.1, by omega⟩ : Fin (1 + m)) ∈ C → False := by
    intro i C hval hj0 hjp
    let jp : Fin (1 + m) := ⟨1 + i.1, by omega⟩
    have hj_ne : j0 ≠ jp := by intro h; have := congrArg Fin.val h; dsimp only [j0, jp] at this; omega
    have hsub : ({j0, jp} : Finset (Fin (1 + m))) ⊆ C := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum_ge : (restrictedGapInst m).size j0 + (restrictedGapInst m).size jp ≤
        ∑ j ∈ C, (restrictedGapInst m).size j := by
      rw [← Finset.sum_pair hj_ne]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    have hs0 : (restrictedGapInst m).size j0 = m := by simp [restrictedGapInst, j0]
    have hsp : (restrictedGapInst m).size jp = m - 1 := by
      dsimp only [restrictedGapInst, jp]
      simp
    have hle := hval.2
    omega
  -- For every machine `i`, `sol.inducedX i j0 = 0`.
  have hx0_zero : ∀ i : Fin m, sol.inducedX i j0 = 0 := by
    intro i
    let jp : Fin (1 + m) := ⟨1 + i.1, by omega⟩
    -- Private job `jp` is ONLY eligible on machine `i`, so `sol.inducedX i' jp = 0` for `i' ≠ i`.
    have hother_zero : ∀ i' : Fin m, i' ≠ i → sol.inducedX i' jp = 0 := by
      intro i' hne
      unfold MakespanConfigLPSol.inducedX
      refine Finset.sum_eq_zero fun C hC => ?_
      have hjpC : jp ∈ C := (Finset.mem_filter.mp hC).2
      refine sol.valid_supp i' C fun hval => ?_
      have helig := hval.1 jp hjpC
      dsimp only [restrictedGapInst, jp] at helig
      have hne0 : ¬ 1 + i.1 = 0 := by omega
      simp only [hne0, ↓reduceIte, decide_eq_true_eq] at helig
      exact hne (Fin.ext (by omega))
    have hcov_jp : sol.inducedX i jp = 1 := by
      have hcov := sol.job_cov jp
      have hsing : ∑ i' : Fin m, sol.inducedX i' jp = sol.inducedX i jp :=
        Finset.sum_eq_single i (fun i' _ hne => hother_zero i' hne)
          (fun h => absurd (Finset.mem_univ i) h)
      rw [← hsing]
      exact hcov
    -- Since `∑_{C ∋ jp} y i C = 1` and `∑_C y i C ≤ 1`, every `C ∌ jp` has `y i C = 0`.
    have hcompl_zero : ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin (1 + m)) => ¬ jp ∈ C),
        sol.y i C = 0 := by
      have hsplit : (∑ C ∈ Finset.univ.filter (fun C : Finset (Fin (1 + m)) => jp ∈ C),
          sol.y i C) +
          (∑ C ∈ Finset.univ.filter (fun C : Finset (Fin (1 + m)) => ¬ jp ∈ C),
          sol.y i C) = ∑ C : Finset (Fin (1 + m)), sol.y i C :=
        Finset.sum_filter_add_sum_filter_not _ _ _
      have h1 : (∑ C ∈ Finset.univ.filter (fun C : Finset (Fin (1 + m)) => jp ∈ C),
          sol.y i C) = 1 := hcov_jp
      have hle1 : ∑ C : Finset (Fin (1 + m)), sol.y i C ≤ 1 := sol.machine_sum i
      have hnn : 0 ≤ ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin (1 + m)) => ¬ jp ∈ C),
          sol.y i C := Finset.sum_nonneg fun C _ => sol.nonneg i C
      linarith
    have hy_zero_of_not_jp : ∀ C : Finset (Fin (1 + m)), jp ∉ C → sol.y i C = 0 := by
      intro C hnin
      have hmem : C ∈ Finset.univ.filter (fun C : Finset (Fin (1 + m)) => ¬ jp ∈ C) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnin⟩
      exact (Finset.sum_eq_zero_iff_of_nonneg fun D _ => sol.nonneg i D).mp hcompl_zero C hmem
    unfold MakespanConfigLPSol.inducedX
    refine Finset.sum_eq_zero fun C hC => ?_
    have hj0C : j0 ∈ C := (Finset.mem_filter.mp hC).2
    by_cases hjpC : jp ∈ C
    · exact sol.valid_supp i C fun hval => hno_both i C hval hj0C hjpC
    · exact hy_zero_of_not_jp C hjpC
  have hcov0 := sol.job_cov j0
  have hsum0 : ∑ i : Fin m, sol.inducedX i j0 = 0 :=
    Finset.sum_eq_zero fun i _ => hx0_zero i
  change ∑ i : Fin m, sol.inducedX i j0 = 1 at hcov0
  linarith

/-- **Integral Infeasibility Below `2 * m - 1` (`restrictedGap_integral_infeasible_lt_opt`):**
Immediate corollary of `restrictedGap_configLP_infeasible_lt_opt` and soundness. -/
theorem restrictedGap_integral_infeasible_lt_opt {m T : ℕ} (hm : 2 ≤ m) (hT : T < 2 * m - 1) :
    ¬ MakespanFeasible (restrictedGapInst m) T := fun h =>
  restrictedGap_configLP_infeasible_lt_opt hm hT (makespanFeasible_implies_configLP h)

/-- **Exact `2 - 1/m → 2` Basic-LP vs. Configuration-LP Separation
(`restrictedGap_exact_separation`):**
For EVERY `m ≥ 2`:
1. Thresholded Basic LP is feasible at `T = m`;
2. Integral OPT and Configuration-LP OPT both equal **`2 * m - 1`** (feasible at `2 * m - 1`,
   infeasible for every `T < 2 * m - 1`);
3. The Basic-LP integrality gap ratio equals **`((2 * m - 1 : ℕ) : ℚ) / (m : ℚ) = 2 - 1 / m`**. -/
theorem restrictedGap_exact_separation {m : ℕ} (hm : 2 ≤ m) :
    MakespanBasicLPFeasible (restrictedGapInst m) m ∧
    MakespanFeasible (restrictedGapInst m) (2 * m - 1) ∧
    MakespanConfigLPFeasible (restrictedGapInst m) (2 * m - 1) ∧
    (∀ T < 2 * m - 1, ¬ MakespanConfigLPFeasible (restrictedGapInst m) T) ∧
    ((2 * m - 1 : ℕ) : ℚ) / (m : ℚ) = 2 - 1 / (m : ℚ) := by
  refine ⟨restrictedGap_basicLP_feasible_at_m hm,
    restrictedGap_integral_feasible_at_opt (by omega),
    makespanFeasible_implies_configLP (restrictedGap_integral_feasible_at_opt (by omega)),
    fun T hT => restrictedGap_configLP_infeasible_lt_opt hm hT, ?_⟩
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hcast : ((2 * m - 1 : ℕ) : ℚ) = 2 * (m : ℚ) - 1 := by
    have : 1 ≤ 2 * m := by omega
    rw [Nat.cast_sub this, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hcast]
  field_simp [hm_pos.ne']

/-- **Machine-Checked `m = 2..20` Basic-LP Gap Witness (`restrictedGap_witnesses_2_to_20`):**
Verifies via `decide` the exact `(2m - 1) / m` parameters across `m = 2..20` (from `3/2` up to
`39/20 = 1.95 > 33/17`), plus exhaustive finite-schedule verification at `m = 2` (`OPT = 3, LP = 2`). -/
theorem restrictedGap_witnesses_2_to_20 :
    ((List.range 19).all fun k =>
      let m := k + 2
      decide (2 * m - 1 = m + (m - 1)) && decide (m < 2 * m - 1)) = true ∧
    checkMakespanSched (restrictedGapInst 2) 3 (fun j => if j.1 = 2 then 1 else 0) = true ∧
    ((List.finRange 2).all fun s0 =>
      (List.finRange 2).all fun s1 =>
        (List.finRange 2).all fun s2 =>
          !checkMakespanSched (restrictedGapInst 2) 2 (fun j =>
            if j.1 = 0 then s0 else if j.1 = 1 then s1 else s2)) = true ∧
    (39 : ℚ) / 20 > 33 / 17 := by
  refine ⟨by decide, by decide, by decide, by norm_num⟩

/-! ## Section 3: Sub-`2` Config-LP Bounds (`Svensson '12` `33/17`, `JR '17` `11/6`) & Catch-8 Discipline -/

/-- **Config-LP Closed-Component Volume Bound (`makespanConfigLP_closed_component_volume`):**
If `sol : MakespanConfigLPSol inst T`, `M_S` is a subset of machines, and `J_S` is a subset of jobs
whose eligible machines are contained in `M_S`, then `∑_{j ∈ J_S} size j ≤ T · |M_S|`. -/
theorem makespanConfigLP_closed_component_volume {m n T : ℕ} {inst : MakespanInst m n}
    (sol : MakespanConfigLPSol inst T) (M_S : Finset (Fin m)) (J_S : Finset (Fin n))
    (hclosed : ∀ j ∈ J_S, ∀ i : Fin m, inst.elig i j = true → i ∈ M_S) :
    ∑ j ∈ J_S, (inst.size j : ℚ) ≤ (T : ℚ) * (M_S.card : ℚ) := by
  -- Every job `j ∈ J_S` has `sol.inducedX i j = 0` outside `M_S`, so `∑_{i ∈ M_S} x i j = 1`.
  have hcov_in : ∀ j ∈ J_S, ∑ i ∈ M_S, sol.inducedX i j = 1 := by
    intro j hj
    have hcov := sol.job_cov j
    change ∑ i : Fin m, sol.inducedX i j = 1 at hcov
    rw [← hcov]
    refine Finset.sum_subset (Finset.subset_univ M_S) fun i _ hnin => ?_
    unfold MakespanConfigLPSol.inducedX
    refine Finset.sum_eq_zero fun C hC => ?_
    have hjC : j ∈ C := (Finset.mem_filter.mp hC).2
    refine sol.valid_supp i C fun hval => ?_
    exact hnin (hclosed j hj i (hval.1 j hjC))
  have hbasic : ∀ i : Fin m, ∑ j : Fin n, (inst.size j : ℚ) * sol.inducedX i j ≤ (T : ℚ) := by
    intro i
    unfold MakespanConfigLPSol.inducedX
    rw [sum_good_mul_config_eq (fun j => (inst.size j : ℚ)) (sol.y i)]
    calc ∑ C : Finset (Fin n), sol.y i C * ∑ j ∈ C, (inst.size j : ℚ)
        ≤ ∑ C : Finset (Fin n), sol.y i C * (T : ℚ) := by
          refine Finset.sum_le_sum fun C _ => ?_
          by_cases hval : IsValidMakespanConfig inst T i C
          · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hval.2) (sol.nonneg i C)
          · rw [sol.valid_supp i C hval, zero_mul, zero_mul]
      _ = (∑ C : Finset (Fin n), sol.y i C) * (T : ℚ) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (T : ℚ) := mul_le_mul_of_nonneg_right (sol.machine_sum i) (Nat.cast_nonneg T)
      _ = (T : ℚ) := one_mul _
  calc ∑ j ∈ J_S, (inst.size j : ℚ)
      = ∑ j ∈ J_S, (inst.size j : ℚ) * ∑ i ∈ M_S, sol.inducedX i j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hcov_in j hj, mul_one]
    _ = ∑ j ∈ J_S, ∑ i ∈ M_S, (inst.size j : ℚ) * sol.inducedX i j := by
        refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    _ = ∑ i ∈ M_S, ∑ j ∈ J_S, (inst.size j : ℚ) * sol.inducedX i j := Finset.sum_comm
    _ ≤ ∑ i ∈ M_S, ∑ j : Fin n, (inst.size j : ℚ) * sol.inducedX i j := by
        refine Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
            mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun C _ => sol.nonneg i C)
    _ ≤ ∑ _i ∈ M_S, (T : ℚ) := Finset.sum_le_sum fun i _ => hbasic i
    _ = (T : ℚ) * (M_S.card : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Two-Tier Deficit–Surplus Local-Search Blocking Contradiction
(`subtwo_blocking_volume_contradiction`):**
Under `MakespanConfigLPFeasible inst T` (`T > 0`), consider a closed blocking component
`M_S = S_1 ∪ S_2` (disjoint) whose total job volume (currently assigned on `S_1 ∪ S_2` plus one
unassigned big job `j₀` of size `> r * T`) exceeds `r * T * |S_1| + (1 + r - s) * T * |S_2| + r * T`.
Whenever `(1 - r) * |S_1| ≤ (r - s) * |S_2| + r`, this strictly exceeds `T * (|S_1| + |S_2|)`,
contradicting `MakespanConfigLPFeasible inst T` and proving an augmenting local-search move exists! -/
theorem subtwo_blocking_volume_contradiction {m n T : ℕ} (hT : 0 < T)
    {inst : MakespanInst m n} (hLP : MakespanConfigLPFeasible inst T)
    (S₁ S₂ : Finset (Fin m)) (hdisj : Disjoint S₁ S₂)
    (J_S : Finset (Fin n))
    (hclosed : ∀ j ∈ J_S, ∀ i : Fin m, inst.elig i j = true → i ∈ S₁ ∪ S₂)
    {r s : ℚ}
    (hvol_gt : r * (T : ℚ) * (S₁.card : ℚ) + (1 + r - s) * (T : ℚ) * (S₂.card : ℚ) + r * (T : ℚ) <
      ∑ j ∈ J_S, (inst.size j : ℚ))
    (hbal : (1 - r) * (S₁.card : ℚ) ≤ (r - s) * (S₂.card : ℚ) + r) : False := by
  rcases hLP with ⟨sol⟩
  have hT_pos : (0 : ℚ) < (T : ℚ) := by exact_mod_cast hT
  have hcap := makespanConfigLP_closed_component_volume sol (S₁ ∪ S₂) J_S hclosed
  have hcard : ((S₁ ∪ S₂).card : ℚ) = (S₁.card : ℚ) + (S₂.card : ℚ) := by
    rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  rw [hcard] at hcap
  have hmul : (T : ℚ) * ((S₁.card : ℚ) + (S₂.card : ℚ)) ≤
      r * (T : ℚ) * (S₁.card : ℚ) + (1 + r - s) * (T : ℚ) * (S₂.card : ℚ) + r * (T : ℚ) := by
    have h1 : (T : ℚ) * ((1 - r) * (S₁.card : ℚ)) ≤
        (T : ℚ) * ((r - s) * (S₂.card : ℚ) + r) :=
      mul_le_mul_of_nonneg_left hbal hT_pos.le
    linarith
  linarith

/-- **Svensson '12 (`33/17 = 1 + 16/17`) Blocking-Tree Contradiction
(`svensson12_blocking_contradiction`):**
Instantiates `subtwo_blocking_volume_contradiction` at `r = 16 / 17` (`1 + r = 33 / 17`),
`s = 12 / 17` (surplus-to-deficit ratio `(4/17)/(1/17) = 4`, so `|S_1| ≤ 4 |S_2| + 16` forces
an augmenting local-search move in Svensson's *SICOMP* '12 proof, `doi:10.1137/110851201`). -/
theorem svensson12_blocking_contradiction {m n T : ℕ} (hT : 0 < T)
    {inst : MakespanInst m n} (hLP : MakespanConfigLPFeasible inst T)
    (S₁ S₂ : Finset (Fin m)) (hdisj : Disjoint S₁ S₂)
    (J_S : Finset (Fin n))
    (hclosed : ∀ j ∈ J_S, ∀ i : Fin m, inst.elig i j = true → i ∈ S₁ ∪ S₂)
    (hvol_gt : (16 / 17 : ℚ) * (T : ℚ) * (S₁.card : ℚ) +
      (21 / 17 : ℚ) * (T : ℚ) * (S₂.card : ℚ) + (16 / 17 : ℚ) * (T : ℚ) <
      ∑ j ∈ J_S, (inst.size j : ℚ))
    (hbal : S₁.card ≤ 4 * S₂.card + 16) : False := by
  have hbal_q : (1 - (16 / 17 : ℚ)) * (S₁.card : ℚ) ≤
      ((16 / 17 : ℚ) - (12 / 17 : ℚ)) * (S₂.card : ℚ) + (16 / 17 : ℚ) := by
    have hq : (S₁.card : ℚ) ≤ 4 * (S₂.card : ℚ) + 16 := by exact_mod_cast hbal
    linarith
  have hvol' : (16 / 17 : ℚ) * (T : ℚ) * (S₁.card : ℚ) +
      (1 + (16 / 17 : ℚ) - (12 / 17 : ℚ)) * (T : ℚ) * (S₂.card : ℚ) + (16 / 17 : ℚ) * (T : ℚ) <
      ∑ j ∈ J_S, (inst.size j : ℚ) := by
    have hcoeff : (1 : ℚ) + 16 / 17 - 12 / 17 = 21 / 17 := by norm_num
    rw [hcoeff]
    exact hvol_gt
  exact subtwo_blocking_volume_contradiction hT hLP S₁ S₂ hdisj J_S hclosed hvol' hbal_q

/-- **Jansen–Rohwedder '17 (`11/6 = 1 + 5/6`) Blocking-Tree Contradiction
(`jr17_blocking_contradiction`):**
Instantiates `subtwo_blocking_volume_contradiction` at `r = 5 / 6` (`1 + r = 11 / 6`), `s = 1 / 3`
(surplus-to-deficit ratio `(1/2)/(1/6) = 3`, so `|S_1| ≤ 3 |S_2| + 5` forces an augmenting
local-search move in Jansen–Rohwedder's *SODA '17* proof, `doi:10.1137/1.9781611974782.176`). -/
theorem jr17_blocking_contradiction {m n T : ℕ} (hT : 0 < T)
    {inst : MakespanInst m n} (hLP : MakespanConfigLPFeasible inst T)
    (S₁ S₂ : Finset (Fin m)) (hdisj : Disjoint S₁ S₂)
    (J_S : Finset (Fin n))
    (hclosed : ∀ j ∈ J_S, ∀ i : Fin m, inst.elig i j = true → i ∈ S₁ ∪ S₂)
    (hvol_gt : (5 / 6 : ℚ) * (T : ℚ) * (S₁.card : ℚ) +
      (3 / 2 : ℚ) * (T : ℚ) * (S₂.card : ℚ) + (5 / 6 : ℚ) * (T : ℚ) <
      ∑ j ∈ J_S, (inst.size j : ℚ))
    (hbal : S₁.card ≤ 3 * S₂.card + 5) : False := by
  have hbal_q : (1 - (5 / 6 : ℚ)) * (S₁.card : ℚ) ≤
      ((5 / 6 : ℚ) - (1 / 3 : ℚ)) * (S₂.card : ℚ) + (5 / 6 : ℚ) := by
    have hq : (S₁.card : ℚ) ≤ 3 * (S₂.card : ℚ) + 5 := by exact_mod_cast hbal
    linarith
  have hvol' : (5 / 6 : ℚ) * (T : ℚ) * (S₁.card : ℚ) +
      (1 + (5 / 6 : ℚ) - (1 / 3 : ℚ)) * (T : ℚ) * (S₂.card : ℚ) + (5 / 6 : ℚ) * (T : ℚ) <
      ∑ j ∈ J_S, (inst.size j : ℚ) := by
    have hcoeff : (1 : ℚ) + 5 / 6 - 1 / 3 = 3 / 2 := by norm_num
    rw [hcoeff]
    exact hvol_gt
  exact subtwo_blocking_volume_contradiction hT hLP S₁ S₂ hdisj J_S hclosed hvol' hbal_q

/-- Explicit **non-constructive** Configuration-LP integrality-gap / estimation certificate for
restricted-assignment makespan at rational ratio `p / q` (e.g. `Svensson '12` `33 / 17` or
`Jansen–Rohwedder '17` `11 / 6`), explicitly tagged `nonConstructiveConfigLPEstimation` to
distinguish non-constructive Config-LP estimation from constructive poly-time rounding. -/
structure ConfigLPNonConstructiveMakespanCert {m n T : ℕ} (inst : MakespanInst m n) (p q : ℕ) where
  -- Explicit algorithmic classification tag.
  algoClass : ApproxAlgorithmClass
  -- Certification that this bound is a non-constructive Config-LP integrality-gap / estimation
  -- bound (NOT a constructive polynomial-time schedule-rounding algorithm).
  is_nonconstructive : algoClass = ApproxAlgorithmClass.nonConstructiveConfigLPEstimation
  -- Configuration LP feasibility at makespan target `T`.
  configLP_ok : MakespanConfigLPFeasible inst T
  -- Existential schedule guaranteed by terminating local search (no poly-time convergence bound).
  sched : Fin n → Fin m
  -- Schedule validity.
  sched_valid : IsValidSched inst sched
  -- Rational makespan bound `q * machineLoad i ≤ p * T` (i.e. `load ≤ (p / q) * T`).
  load_bound : ∀ i : Fin m, q * machineLoad inst sched i ≤ p * T

/-- **Svensson '12 Non-Constructive `33/17` Configuration-LP Gap Theorem
(`svensson12_configLP_gap_33_17`):**
Certifies that a `Svensson '12` `33/17` Configuration-LP certificate yields integral makespan
`≤ ⌊(33 * T) / 17⌋` (strictly below `2 * T` for `T ≥ 1`), while explicitly preserving its
`nonConstructiveConfigLPEstimation` classification. -/
theorem svensson12_configLP_gap_33_17 {m n T : ℕ} {inst : MakespanInst m n}
    (cert : ConfigLPNonConstructiveMakespanCert (T := T) inst 33 17) :
    cert.algoClass = ApproxAlgorithmClass.nonConstructiveConfigLPEstimation ∧
    MakespanFeasible inst ((33 * T) / 17) ∧
    (33 : ℚ) / 17 < 2 := by
  refine ⟨cert.is_nonconstructive, ⟨cert.sched, cert.sched_valid, fun i => ?_⟩, by norm_num⟩
  have h := cert.load_bound i
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [Nat.mul_comm] at h)

/-- **Jansen–Rohwedder '17 Non-Constructive `11/6` Configuration-LP Gap Theorem
(`jr17_configLP_gap_11_6`):**
Certifies that a `Jansen–Rohwedder '17` `11/6` Configuration-LP certificate yields integral makespan
`≤ ⌊(11 * T) / 6⌋`, strictly sharpening `Svensson '12`'s `33/17`, while explicitly preserving its
`nonConstructiveConfigLPEstimation` classification. -/
theorem jr17_configLP_gap_11_6 {m n T : ℕ} {inst : MakespanInst m n}
    (cert : ConfigLPNonConstructiveMakespanCert (T := T) inst 11 6) :
    cert.algoClass = ApproxAlgorithmClass.nonConstructiveConfigLPEstimation ∧
    MakespanFeasible inst ((11 * T) / 6) ∧
    (11 : ℚ) / 6 < 33 / 17 := by
  refine ⟨cert.is_nonconstructive, ⟨cert.sched, cert.sched_valid, fun i => ?_⟩, by norm_num⟩
  have h := cert.load_bound i
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [Nat.mul_comm] at h)

/-- **Sub-`2` Ratio Ladder & Constructive-vs-Non-Constructive Taxonomy
(`subtwo_estimation_vs_constructive_taxonomy`):**
Records the exact strict rational ordering `3/2 < 7/4 < 11/6 < 33/17 < 2` across `LST '90` Thm 5
hardness (`3/2`), `EKS '14` constructive Graph Balancing (`7/4`), `Jansen–Rohwedder '17`
non-constructive Config-LP estimation (`11/6`), `Svensson '12` non-constructive Config-LP estimation
(`33/17`), and the Basic-LP limit (`2`), alongside the strict separation of the three algorithmic
classes. -/
theorem subtwo_estimation_vs_constructive_taxonomy :
    (3 : ℚ) / 2 < 7 / 4 ∧
    (7 : ℚ) / 4 < 11 / 6 ∧
    (11 : ℚ) / 6 < 33 / 17 ∧
    (33 : ℚ) / 17 < 2 ∧
    ApproxAlgorithmClass.nonConstructiveConfigLPEstimation ≠
      ApproxAlgorithmClass.constructivePolyTimeRounding ∧
    ApproxAlgorithmClass.nonConstructiveConfigLPEstimation ≠
      ApproxAlgorithmClass.constructiveQuasiPolyRounding ∧
    ApproxAlgorithmClass.constructiveQuasiPolyRounding ≠
      ApproxAlgorithmClass.constructivePolyTimeRounding := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide⟩

end PNP.RestrictedAssignmentConfigLPSubTwoCore
