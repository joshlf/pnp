/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DelporteFRR22KISModelCore
import PNP.DelporteFRR22BorowskyGafniIS
import PNP.DelporteFRR22BGSimulation
import PNP.DelporteFRR22BorowskyGafniTheorem
import PNP.DelporteFRR22AgreementEquivTheorem
import PNP.DelporteFRR22ImpossibilityTheorem
import PNP.DelporteFRR22Alg3WeightedBG
import PNP.DelporteFRR22ConsensusSeparationTheorem

/-!
# Unified `t`-Resilient `k`-Immediate Snapshot Computability Atlas (`DelporteFRR22`)

Zero-direct-Mathlib top-level atlas unifying the complete, self-contained mechanization of:
- Carole Delporte-Gallet (Carole Delporte), Hugues Fauconnier, Sergio Rajsbaum, and Michel Raynal,
  *t-Resilient k-Immediate Snapshot and its Relation with Agreement Problems*,
  *Information and Computation* **285** (2022), Art. 104815,
  `https://doi.org/10.1016/j.ic.2021.104815` (arXiv:2010.00096v1; preliminary versions
  *SIROCCO 2016*, LNCS 9988, `https://doi.org/10.1007/978-3-319-48314-6_12`, and
  *SSS 2020*, LNCS 12514, `https://doi.org/10.1007/978-3-030-64348-5_8`).

## Verified Theorem Map

1. **Self-Contained Foundations (No External Black Boxes):**
   - **Borowsky–Gafni (1993):** Wait-free Immediate Snapshot (`IS`) implemented in pure SWMR
     registers (`bgAlgo_implements_waitFree_IS`), together with the oracle-elimination compiler
     `compileIS` (`compileIS_solvesXSetAgree`, `compileIS_implementsKIS`, `compileIS_implementsIS`).
   - **Loui–Abu-Amara (1987):** Impossibility of `1`-resilient consensus in pure SWMR registers
     for all `n ≥ 2` (`no_swmr_consensus_ge2`) and its `2`-process wait-free specialization
     (`no_swmr_consensus_two`).
2. **Structural Properties, Monotonicity, and Impossibilities (`Theorems 1–3`, `Lemma 1`):**
   - **Theorem 1 (`Section 3.1`):** Minimum-view existence and containment structure
     (`theorem1_minView_property`, non-vacuous form `theorem1_nonvacuous`).
   - **Monotonicity:** Every `t`-IS object satisfies `k`-IS for `t ≤ k` (`monotonicity_tIS_to_kIS`,
     `implementsKIS_mono`, `implementsKIS_of_le_t`).
   - **Theorem 2 (`Section 3.2`, Zone D):** `k`-IS is impossible in `CARW_{n,t}[k < t]` under any
     oracle contract (`theorem2_k_lt_t_impossible`), including consensus
     (`theorem2_cons_k_lt_t_impossible`).
   - **Theorem 3 (`Section 3.2`):** `k`-IS is impossible in pure SWMR read/write memory whenever
     `1 ≤ t < n` and `k < n - 1` (`theorem3_kIS_impossible_pure_swmr`,
     `theorem3_kIS_t_le_k_impossible`).
   - **Lemma 1 (`Section 6`):** Any terminating `write_snapshot_k` invocation witnesses a step at
     which at least `n - k` processes are simultaneously inside the `k`-IS object
     (`lemma1_inside_kIS`).
3. **Agreement Reductions and Zone A Equivalence (`Algorithms 1–2`, `Theorems 4–6`, `Corollary 1`):**
   - **Theorem 4 (`Section 4`):** Repaired Algorithm 1 (`≥ n - t` collect threshold with `Option`
     sentinel) solves `t`-resilient `x`-set agreement from `k`-IS for
     `x = max(1, k + t - (n - 2))` across `t ≤ k < n - 1` (`theorem4_core`,
     `theorem4_alg1_solvesXSetAgree`).
   - **Corollary 1 (`Section 4`):** Specialization `x = 1`: Algorithm 1 solves consensus from
     `k`-IS throughout Zone A (`1 ≤ t < n / 2`, `t ≤ k ≤ n - 1 - t`,
     `corollary1_alg1_solvesConsensus`).
   - **Theorem 5 (`Section 5.1`):** Compiled Algorithm 2 implements `k`-IS from consensus objects
     and SWMR registers whenever `t ≤ k` (`alg2_implementsKIS`, `theorem5_kIS_from_consensus`).
   - **Theorem 6 (`Section 5.2`, Zone A):** Consensus and `k`-IS are computationally equivalent
     throughout Zone A (`theorem6_consensus_kIS_equiv`).
4. **Zone C Consensus Separation (`Algorithm 3`, `Theorem 7`):**
   - **Theorem 7 (`Section 6`, Zone C):** Direct 2-process pure-SWMR weighted Borowsky–Gafni
     simulation `alg3` proves that no algorithm solves `t`-resilient consensus from `k`-IS objects
     when `n / 2 ≤ t ≤ k < n` (`alg3_solvesConsensus`, `theorem7_consensus_impossible_from_kIS`,
     resilient-oracle corollary `theorem7_consensus_impossible_resilient`), establishing strict
     separation of Consensus over `k`-IS across Zone C (`theorem7_zoneC_strict_separation`).
5. **Four-Zone Computability Map (Figure 1) and Table 1 (`n = 11`) Exact Witness:**
   - Exact partition `kisZone` into Zones A, B, C, D (`kisZone_iff_zoneA`, `kisZone_iff_zoneB`,
     `kisZone_iff_zoneC`, `kisZone_iff_zoneD`), exact equivalence `xsaBound n t k = 1 ↔ zoneA`
     (`xsaBound_eq_one_iff_zoneA`), complete 55-cell Table 1 (`n = 11`) equality witness
     (`table1_n11_exact`), and unified four-zone theorem
     (`delporteFRR22_four_zone_computability_map`).
-/

set_option autoImplicit false

namespace PNP.DelporteFRR22KISAtlas

open PNP.DelporteFRR22KISModelCore
open PNP.DelporteFRR22BorowskyGafniIS
open PNP.DelporteFRR22BGSimulation
open PNP.DelporteFRR22BorowskyGafniTheorem
open PNP.DelporteFRR22AgreementEquivTheorem
open PNP.DelporteFRR22ImpossibilityTheorem
open PNP.DelporteFRR22Alg3WeightedBG
open PNP.DelporteFRR22ConsensusSeparationTheorem

/-! ## Section 1: Figure 1 Four-Zone Computability Partition and `x`-SA Bound -/

/-- The four computability zones of Figure 1 in Delporte et al. (2022) for `1 ≤ t < n` and
`k < n - 1`:
- `zoneA`: `1 ≤ t < n / 2` and `t ≤ k ≤ n - 1 - t` (`k`-IS and consensus are equivalent);
- `zoneB`: `1 ≤ t < n / 2` and `n - 1 - t < k < n - 1` (`k`-IS implements `x`-SA with `x ≥ 2`,
  consensus implements `k`-IS, exact consensus separation open);
- `zoneC`: `n / 2 ≤ t ≤ k < n - 1` (consensus is strictly stronger than `k`-IS);
- `zoneD`: `k < t` (`k`-IS is impossible even with consensus). -/
inductive KISZone where
  -- Consensus and `k`-IS are computationally equivalent (`t < n / 2`, `t ≤ k ≤ n - 1 - t`).
  | zoneA
  -- Intermediate region (`t < n / 2`, `n - 1 - t < k < n - 1`, `x ≥ 2`).
  | zoneB
  -- Consensus is strictly stronger than `k`-IS (`n / 2 ≤ t ≤ k < n - 1`).
  | zoneC
  -- `k`-IS is impossible even with consensus (`k < t`).
  | zoneD
  deriving DecidableEq, Repr

/-- The `x`-set agreement parameter achieved by Algorithm 1 from `k`-IS in `CARW_{n,t}`:
`x = max(1, k + t - (n - 2))` (Theorem 4 and Table 1). -/
def xsaBound (n t k : ℕ) : ℕ :=
  max 1 (k + t - (n - 2))

/-- Figure 1 zone classifier for parameters `(n, t, k)`. -/
def kisZone (n t k : ℕ) : KISZone :=
  if k < t then .zoneD
  else if n ≤ 2 * t then .zoneC
  else if k ≤ n - 1 - t then .zoneA
  else .zoneB

/-- Characterization of **Zone D**: `kisZone n t k = .zoneD ↔ k < t`. -/
theorem kisZone_iff_zoneD (n t k : ℕ) :
    kisZone n t k = .zoneD ↔ k < t := by
  unfold kisZone
  split_ifs <;> simp_all

/-- Characterization of **Zone C**: `kisZone n t k = .zoneC ↔ t ≤ k ∧ n ≤ 2 * t`. -/
theorem kisZone_iff_zoneC (n t k : ℕ) :
    kisZone n t k = .zoneC ↔ t ≤ k ∧ n ≤ 2 * t := by
  unfold kisZone
  split_ifs <;> simp_all

/-- Characterization of **Zone A**:
`kisZone n t k = .zoneA ↔ t ≤ k ∧ 2 * t < n ∧ k ≤ n - 1 - t`. -/
theorem kisZone_iff_zoneA (n t k : ℕ) :
    kisZone n t k = .zoneA ↔ t ≤ k ∧ 2 * t < n ∧ k ≤ n - 1 - t := by
  unfold kisZone
  split_ifs <;> simp_all

/-- Characterization of **Zone B**:
`kisZone n t k = .zoneB ↔ t ≤ k ∧ 2 * t < n ∧ n - 1 - t < k`. -/
theorem kisZone_iff_zoneB (n t k : ℕ) :
    kisZone n t k = .zoneB ↔ t ≤ k ∧ 2 * t < n ∧ n - 1 - t < k := by
  unfold kisZone
  split_ifs <;> simp_all

/-- For `1 ≤ t ≤ k < n - 1`, Algorithm 1 achieves consensus (`xsaBound n t k = 1`) if and only if
`(n, t, k)` lies in **Zone A**. -/
theorem xsaBound_eq_one_iff_zoneA {n t k : ℕ} (htk : t ≤ k) (hk : k < n - 1) :
    xsaBound n t k = 1 ↔ kisZone n t k = .zoneA := by
  rw [kisZone_iff_zoneA]
  unfold xsaBound
  constructor
  · intro h
    have hle : k + t - (n - 2) ≤ 1 := by omega
    exact ⟨htk, by omega, by omega⟩
  · rintro ⟨_, hlt, hkle⟩
    exact Nat.max_eq_left (by omega)

/-- Outside Zone A (within Zones B and C), `xsaBound n t k ≥ 2`. -/
theorem two_le_xsaBound_of_zoneBC {n t k : ℕ} (htk : t ≤ k) (hk : k < n - 1)
    (hnotA : kisZone n t k ≠ .zoneA) :
    2 ≤ xsaBound n t k := by
  have hne : xsaBound n t k ≠ 1 := fun h => hnotA ((xsaBound_eq_one_iff_zoneA htk hk).mp h)
  have hge : 1 ≤ xsaBound n t k := Nat.le_max_left _ _
  omega

/-- At the wait-free boundary `k = n - 1` (`1 ≤ t < n`), the formula `xsaBound n t (n - 1)` equals
`t + 1`, matching the rightmost column of Table 1. -/
theorem xsaBound_waitFree {n t : ℕ} (ht1 : 1 ≤ t) (htn : t < n) :
    xsaBound n t (n - 1) = t + 1 := by
  unfold xsaBound
  omega

/-! ## Section 2: Table 1 (`n = 11`) Exact Formula and Zone Witnesses -/

/-- Exact entries `(t, k, x)` of all 55 upper-triangular cells (`1 ≤ t ≤ k ≤ 10`) in Table 1
(*From `k`-IS to `x`-SA with `x = max(1, t + k - (n - 2))`, `n = 11`*). -/
def table1EntriesN11 : List (ℕ × ℕ × ℕ) :=
  [ (1, 1, 1), (1, 2, 1), (1, 3, 1), (1, 4, 1), (1, 5, 1),
    (1, 6, 1), (1, 7, 1), (1, 8, 1), (1, 9, 1), (1, 10, 2),
    (2, 2, 1), (2, 3, 1), (2, 4, 1), (2, 5, 1), (2, 6, 1),
    (2, 7, 1), (2, 8, 1), (2, 9, 2), (2, 10, 3),
    (3, 3, 1), (3, 4, 1), (3, 5, 1), (3, 6, 1), (3, 7, 1),
    (3, 8, 2), (3, 9, 3), (3, 10, 4),
    (4, 4, 1), (4, 5, 1), (4, 6, 1), (4, 7, 2), (4, 8, 3),
    (4, 9, 4), (4, 10, 5),
    (5, 5, 1), (5, 6, 2), (5, 7, 3), (5, 8, 4), (5, 9, 5), (5, 10, 6),
    (6, 6, 3), (6, 7, 4), (6, 8, 5), (6, 9, 6), (6, 10, 7),
    (7, 7, 5), (7, 8, 6), (7, 9, 7), (7, 10, 8),
    (8, 8, 7), (8, 9, 8), (8, 10, 9),
    (9, 9, 9), (9, 10, 10),
    (10, 10, 11) ]

/-- **Table 1 (`n = 11`) Exact Witness:** Every one of the 55 cells in Table 1 of Delporte et al.
(2022) matches `xsaBound 11 t k`. -/
theorem table1_n11_exact :
    table1EntriesN11.length = 55 ∧
    table1EntriesN11.all (fun e => decide (xsaBound 11 e.1 e.2.1 = e.2.2)) = true := by
  decide

/-- **Figure 1 Boundary Witnesses (`n = 11`):** Exact zone classification across all four zones
`A, B, C, D` at the boundary cells `(5, 5)`, `(2, 8)`, `(5, 6)`, `(2, 9)`, `(6, 6)`, `(9, 9)`,
and `(6, 5)`. -/
theorem figure1_n11_zone_witnesses :
    kisZone 11 5 5 = .zoneA ∧
    kisZone 11 2 8 = .zoneA ∧
    kisZone 11 5 6 = .zoneB ∧
    kisZone 11 2 9 = .zoneB ∧
    kisZone 11 6 6 = .zoneC ∧
    kisZone 11 9 9 = .zoneC ∧
    kisZone 11 6 5 = .zoneD := by
  decide

/-! ## Section 3: Unified Theorem Suites and Four-Zone Computability Map -/

/-- **Self-Contained Foundations Suite:**
1. Borowsky–Gafni (1993) wait-free `IS` in pure SWMR registers (`bgAlgo_implements_waitFree_IS`).
2. Loui–Abu-Amara (1987) impossibility of `1`-resilient consensus in pure SWMR registers for all
   `n ≥ 2` (`no_swmr_consensus_ge2`) and its `2`-process wait-free specialization
   (`no_swmr_consensus_two`). -/
theorem foundations_suite :
    (∀ (n : ℕ) (V : Type) [DecidableEq V], ImplementsIS (bgAlgo n V) (emptyOracleSpec n)) ∧
    (∀ {n : ℕ} {RId RVal State V : Type} [DecidableEq RId]
      {A : SWMRAlgo n RId RVal State V V} {v0 v1 : V},
      2 ≤ n → v0 ≠ v1 → ¬ SolvesConsensus A (emptyOracleSpec n) 1) ∧
    (∀ {RId RVal State V : Type} [DecidableEq RId]
      {A : SWMRAlgo 2 RId RVal State V V} {v0 v1 : V},
      v0 ≠ v1 → ¬ SolvesConsensus A (emptyOracleSpec 2) 1) :=
  ⟨fun n V _ => bgAlgo_implements_waitFree_IS n V,
   fun hn hne => no_swmr_consensus_ge2 hn hne,
   fun hne => no_swmr_consensus_two hne⟩

/-- **Structural Properties and Impossibility Suite (`Theorems 1–3`, `Monotonicity`, `Lemma 1`):**
1. **Theorem 1:** Minimum-view property of `k`-IS runs (`theorem1_minView_property`).
2. **Monotonicity:** `t ≤ k` implies every valid `t`-IS run is a valid `k`-IS run
   (`monotonicity_tIS_to_kIS`).
3. **Theorem 2 (Zone D):** `k`-IS is impossible in `CARW_{n,t}[k < t]` under any oracle contract
   (`theorem2_k_lt_t_impossible`).
4. **Theorem 3:** `k`-IS is impossible in pure SWMR memory for `1 ≤ t < n` and `k < n - 1`
   (`theorem3_kIS_impossible_pure_swmr`).
5. **Lemma 1:** Terminating `k`-IS invocation witnesses at least `n - k` processes simultaneously
   inside the object (`lemma1_inside_kIS`). -/
theorem structural_and_impossibility_suite :
    (∀ {n k : ℕ} {V : Type} {r : KISRun n V},
      IsValidKIS k r → (∃ i S, r.view i = some S) →
      ∃ minView : Finset (Fin n × V), ∃ S : Finset (Fin n),
        (∃ i, r.view i = some minView) ∧
        n - k ≤ minView.card ∧
        S.card = minView.card ∧
        (∀ p ∈ S, (r.invoked p).isSome ∧ (r.view p = some minView ∨ r.view p = none)) ∧
        (∀ j Vj, r.view j = some Vj → minView ⊆ Vj)) ∧
    (∀ {n t k : ℕ} {V : Type} {r : KISRun n V},
      t ≤ k → IsValidKIS t r → IsValidKIS k r) ∧
    (∀ {n t k : ℕ} {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
      {OIn OOut : OId → Type} {State V : Type} [Nonempty V],
      k < t → t < n →
      ∀ (A : CARWAlgo n RId RVal OId OIn OOut State V (Finset (Fin n × V)))
        (O : OracleSpec n OId OIn OOut),
        ¬ ImplementsKIS A O t k) ∧
    (∀ {n t k : ℕ} {RId RVal State V : Type} [DecidableEq RId] [Nonempty V],
      1 ≤ t → t < n → k < n - 1 →
      ∀ (A : SWMRAlgo n RId RVal State V (Finset (Fin n × V))),
        ¬ ImplementsKIS A (emptyOracleSpec n) t k) ∧
    (∀ {n k : ℕ} {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
      {State In Out V : Type}
      (A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State In Out)
      (inp : Fin n → In) (sched : ℕ → StepEvent n OId (fun _ => Finset (Fin n × V))),
      ValidInfRun A (kisOracleSpec n k OId V) (initCARWConfig A inp) sched →
      ∀ o : OId,
        (∃ m p S, ((cfgAt A (initCARWConfig A inp) sched m).oracle o).resp p = some S) →
        ∃ τ : ℕ, n - k ≤ (insideOracle ((cfgAt A (initCARWConfig A inp) sched τ).oracle o)).card) :=
  ⟨fun hV hS => theorem1_minView_property hV hS,
   fun htk hV => monotonicity_tIS_to_kIS htk hV,
   fun hkt htn A O => theorem2_k_lt_t_impossible hkt htn A O,
   fun ht1 htn hk A => theorem3_kIS_impossible_pure_swmr ht1 htn hk A,
   fun A inp sched hV o hT => lemma1_inside_kIS A inp sched hV o hT⟩

/-- **Agreement, Equivalence, and Separation Suite (`Theorems 4–7`, `Corollary 1`):**
1. **Theorem 4:** Algorithm 1 solves `t`-resilient `x`-set agreement from `k`-IS for
   `x = xsaBound n t k` whenever `t ≤ k < n - 1`.
2. **Corollary 1:** Algorithm 1 solves `t`-resilient consensus from `k`-IS throughout Zone A.
3. **Theorem 5:** Compiled Algorithm 2 implements `k`-IS from consensus objects whenever `t ≤ k`.
4. **Theorem 6:** Consensus and `k`-IS are computationally equivalent throughout Zone A.
5. **Theorem 7:** No algorithm solves `t`-resilient consensus from `k`-IS objects (under either
   `kisOracleSpec` or `kisResilientOracleSpec`) whenever `n ≤ 2 * t` and `t ≤ k < n`. -/
theorem agreement_equivalence_and_separation_suite :
    (∀ {n t k : ℕ} {V : Type} [DecidableEq V] (σ : ViewSelector n V),
      t ≤ k → k < n - 1 →
      SolvesXSetAgree (alg1 n t V σ) (kisOracleSpec n k Unit V) t (xsaBound n t k)) ∧
    (∀ {n t k : ℕ} {V : Type} [DecidableEq V] (σ : ViewSelector n V),
      1 ≤ t → 2 * t < n → t ≤ k → k ≤ n - 1 - t →
      SolvesConsensus (alg1 n t V σ) (kisOracleSpec n k Unit V) t) ∧
    (∀ {n t k : ℕ} {V : Type} [DecidableEq V],
      t ≤ k →
      ImplementsKIS (compileIS (alg2 n k V)) (consOracleSpec n Unit (Finset (Fin n × V))) t k) ∧
    (∀ {n t k : ℕ} {V : Type} [DecidableEq V] (σ : ViewSelector n V),
      1 ≤ t → 2 * t < n → t ≤ k → k ≤ n - 1 - t →
      SolvesConsensus (alg1 n t V σ) (kisOracleSpec n k Unit V) t ∧
      ImplementsKIS (compileIS (alg2 n k V)) (consOracleSpec n Unit (Finset (Fin n × V))) t k) ∧
    (∀ {n t k : ℕ} {RId RVal OId State V : Type} [DecidableEq RId] [DecidableEq OId]
      {v0 v1 : V},
      n ≤ 2 * t → (htk : t ≤ k) → k < n → v0 ≠ v1 →
      ∀ (A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V),
        ¬ SolvesConsensus A (kisOracleSpec n k OId V) t ∧
        ¬ SolvesConsensus A (kisResilientOracleSpec n t k OId V htk) t) :=
  ⟨fun σ htk hk => theorem4_alg1_solvesXSetAgree σ htk hk,
   fun σ ht1 ht htk hk => corollary1_alg1_solvesConsensus σ ht1 ht htk hk,
   fun htk => theorem5_kIS_from_consensus htk,
   fun σ ht1 ht htk hk => theorem6_consensus_kIS_equiv σ ht1 ht htk hk,
   fun hHalf htk hkn hne A =>
     ⟨theorem7_consensus_impossible_from_kIS hHalf htk hkn hne A,
      theorem7_consensus_impossible_resilient hHalf htk hkn hne A⟩⟩

/-- **Complete Four-Zone Computability Map (Figure 1, Section 7):**
For any `1 ≤ t < n`, `k < n - 1`, value type `V` with two distinct values `v0 ≠ v1`, and
view selector `σ : ViewSelector n V`:
- `k`-IS is always impossible in pure SWMR registers (`Theorem 3`);
- in **Zone D** (`k < t`), `k`-IS is impossible under any oracle contract (`Theorem 2`);
- in **Zone A** (`1 ≤ t < n / 2`, `t ≤ k ≤ n - 1 - t`), `k`-IS and consensus are computationally
  equivalent (`Theorem 6`), with `xsaBound n t k = 1`;
- in **Zone B** (`1 ≤ t < n / 2`, `n - 1 - t < k < n - 1`), `k`-IS implements `xsaBound n t k`-SA
  with `xsaBound n t k ≥ 2` (`Theorem 4`) and consensus implements `k`-IS (`Theorem 5`);
- in **Zone C** (`n / 2 ≤ t ≤ k < n - 1`), `k`-IS implements `xsaBound n t k`-SA (`Theorem 4`),
  consensus implements `k`-IS (`Theorem 5`), and consensus is strictly stronger than `k`-IS
  (`Theorem 7`). -/
theorem delporteFRR22_four_zone_computability_map {n t k : ℕ} {V : Type} [DecidableEq V]
    (ht1 : 1 ≤ t) (htn : t < n) (hk : k < n - 1)
    {v0 v1 : V} (hne : v0 ≠ v1) (σ : ViewSelector n V) :
    (∀ {RId RVal State : Type} [DecidableEq RId]
      (A : SWMRAlgo n RId RVal State V (Finset (Fin n × V))),
      ¬ ImplementsKIS A (emptyOracleSpec n) t k) ∧
    match kisZone n t k with
    | .zoneD =>
        ∀ {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
          {OIn OOut : OId → Type} {State : Type}
          (A : CARWAlgo n RId RVal OId OIn OOut State V (Finset (Fin n × V)))
          (O : OracleSpec n OId OIn OOut),
          ¬ ImplementsKIS A O t k
    | .zoneA =>
        xsaBound n t k = 1 ∧
        SolvesConsensus (alg1 n t V σ) (kisOracleSpec n k Unit V) t ∧
        ImplementsKIS (compileIS (alg2 n k V)) (consOracleSpec n Unit (Finset (Fin n × V))) t k
    | .zoneB =>
        2 ≤ xsaBound n t k ∧
        SolvesXSetAgree (alg1 n t V σ) (kisOracleSpec n k Unit V) t (xsaBound n t k) ∧
        ImplementsKIS (compileIS (alg2 n k V)) (consOracleSpec n Unit (Finset (Fin n × V))) t k
    | .zoneC =>
        2 ≤ xsaBound n t k ∧
        SolvesXSetAgree (alg1 n t V σ) (kisOracleSpec n k Unit V) t (xsaBound n t k) ∧
        ImplementsKIS (compileIS (alg2 n k V)) (consOracleSpec n Unit (Finset (Fin n × V))) t k ∧
        ∀ {RId RVal OId State : Type} [DecidableEq RId] [DecidableEq OId]
          (A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => Finset (Fin n × V)) State V V),
          ¬ SolvesConsensus A (kisOracleSpec n k OId V) t := by
  have : Nonempty V := ⟨v0⟩
  refine ⟨fun A => theorem3_kIS_impossible_pure_swmr ht1 htn hk A, ?_⟩
  cases hz : kisZone n t k with
  | zoneD =>
      have hkt : k < t := (kisZone_iff_zoneD n t k).mp hz
      intro _ _ _ _ _ _ _ _ A O
      exact theorem2_k_lt_t_impossible hkt htn A O
  | zoneA =>
      obtain ⟨htk, hlt, hkle⟩ := (kisZone_iff_zoneA n t k).mp hz
      exact ⟨(xsaBound_eq_one_iff_zoneA htk hk).mpr hz,
        corollary1_alg1_solvesConsensus σ ht1 hlt htk hkle,
        theorem5_kIS_from_consensus htk⟩
  | zoneB =>
      obtain ⟨htk, _, _⟩ := (kisZone_iff_zoneB n t k).mp hz
      exact ⟨two_le_xsaBound_of_zoneBC htk hk (by rw [hz]; intro h; cases h),
        theorem4_alg1_solvesXSetAgree σ htk hk,
        theorem5_kIS_from_consensus htk⟩
  | zoneC =>
      obtain ⟨htk, hHalf⟩ := (kisZone_iff_zoneC n t k).mp hz
      exact ⟨two_le_xsaBound_of_zoneBC htk hk (by rw [hz]; intro h; cases h),
        theorem4_alg1_solvesXSetAgree σ htk hk,
        theorem5_kIS_from_consensus htk,
        fun A => theorem7_consensus_impossible_from_kIS hHalf htk (by omega) hne A⟩

end PNP.DelporteFRR22KISAtlas
