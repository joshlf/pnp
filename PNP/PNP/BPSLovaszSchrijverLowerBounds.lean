/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BPSNOFDiscrepancyAndGIPBounds
import PNP.BHPThKStrictHierarchyAndGaps
import PNP.SemiDefiniteInterpolationHorizonAtlas
import PNP.TreeCPVsDAGCP
import PNP.MultilinearTseitinAndSeparations

/-!
# Unconditional Tree-Like Lovász–Schrijver (`LS` / `LS₊`) and `Th(k)` Lower Bounds from NOF

This module combines the Beame–Pitassi–Segerlind (2007) proof-to-protocol simulation
(`PNP.MultipartyNOFAndLSProtocolCore`) with our unconditional Babai–Nisan–Szegedy discrepancy
bounds for `GIP_{n,k}` and `DISJ_{k,N}` (`PNP.BPSNOFDiscrepancyAndGIPBounds`) to prove
unconditional exponential lower bounds and rank separations for tree-like Lovász–Schrijver
(`Tree-LS`, `Tree-LS₊`) and degree-`d` threshold (`Tree-Th(d)`) proof systems:

1. **Unconditional Discharge of `NOFSearchLB` on `H_{k,N}` (`Section 1`):**
   - Reduces `k`-party Set Disjointness `DISJ_{k,N}` (`disj k N`) directly to the falsified-axiom
     search problem of `H_{k,N}` (`hForm k N`) via `nofMap (fun idx => decide (idx ≠ N))`
     (`hForm_nofSearchLB_of_disj`).
   - Discharges `NOFSearchLB k (bpsDisjN (k - 1) d) d` unconditionally for every `k ≥ 2` and
     `d ≥ 4` (`hForm_nofSearchLB_unconditional`), and `NOFSearchLB 3 (262144 * d ^ 18) d` for
     `k = 3` (`hForm3_nofSearchLB_unconditional`).

2. **Unconditional Exponential `Tree-LS`, `Tree-LS₊`, and `Tree-Th(2)` Lower Bounds (`Section 2`):**
   - Proves that every tree-like `LS` (`allowPSD = false`) and semidefinite `LS₊`
     (`allowPSD = true`) refutation of `H_{3, N}` (`N = 262144 * d ^ 18`) with line weights
     `5 ≤ W`, `2 * W < 2 ^ b` requires:
     - rank `d ≤ 3 * b * π_ls.deriv.depth` (`Ω(N^{1/18} / b)`),
     - exponential size `3 ^ t < 2 ^ t * π_ls.deriv.axLeaves` and
       `3 ^ t < 2 ^ t * π_ls.deriv.size` whenever `3 * b * (t + 3) < d` (`2^{Ω(N^{1/18} / b)}`),
     - explicit logarithmic lower bound `d ≤ 3 * b * (2 * Nat.clog 2 π_ls.deriv.axLeaves + 3)`
     (`hForm3_treeLSPlus_exp_lb`, `hForm3_treeLS_exp_lb`, `hForm3_treeLSPlus_only_exp_lb`).
   - Proves the equal-weight (`W = N`) superpolynomial/exponential separation against `Tree-Th(3)`:
     `H_{3, N}` has a `Tree-Th(3)` refutation of weight `N`, depth `⌈log₂ N⌉ + 1`, and size
     `2 ^ (⌈log₂ N⌉ + 1) + 1`, while every `Tree-LS` and `Tree-LS₊` refutation of weight `≤ N`
     exceeds every fixed polynomial `c * (N + 2) ^ deg` (`hForm3_treeLSPlus_beats_poly`).

3. **Unconditional General-`k` Strict Threshold Hierarchy `Th(k - 1) ⊊ Th(k)` (`Section 3`):**
   - Upgrades `BHPThKStrictHierarchyAndGaps.bhp_thk_strict_hierarchy` to a completely
     unconditional theorem for EVERY `k ≥ 2` (`hForm_treeThD_unconditional_bounds`,
     `unconditional_thK_strict_hierarchy`, `hForm_rank_closure_gap_unconditional`), pairing
     `O(log N)` depth / `O(N)` size `Tree-Th(k)` refutations against `Ω(N^{ε_k} / (k * b))` rank
     and `2^{Ω(N^{ε_k} / (k * b))}` size lower bounds for `Tree-Th(k - 1)` plus consistent
     rank-`ρ` semantic `Th(k - 1)` closures.

4. **Direct `GIP_{n,k}` Search Lower Bounds & Pure-CNF BPS Transfer (`Section 4`):**
   - Establishes unconditional `Ω(n / 4^k)` (`k = 3`: `n ≤ 12 * π.cost + 2`) search lower bounds
     for any NOF search problem determining `GIP_{n,k}` (`gip_search_lb_of_postproc`,
     `gipForm_nofSearchLB`).
   - Proves the exact pure-CNF BPS transfer theorem (`bps_cnf_treeLSPlus_lb_of_nof_search_lb`):
     any 3-party variable-partitioned width-`w` CNF with 3-party NOF falsified-clause search
     complexity `≥ L` requires `L ≤ 3 * b * depth` and `3 ^ t < 2 ^ t * size` for `Tree-LS` and
     `Tree-LS₊` whenever `w + 1 ≤ W` and `2 * W < 2 ^ b`.

5. **Multi-System Separations & Proof-Complexity Landscape (`Section 5`):**
   - Contrasts our unconditional `Tree-LS` / `Tree-LS₊` / `Tree-Th(k - 1)` exponential bounds
     against `Tree-Th(k)`, `Tree-CP ⊊_p DAG-CP`, `Tree-CP ⋈_p DAGRes`, `PHP_n` (`O(n³)`
     `Pure-LS₀` / `1`-round `LS₊` DAG / `Frege` vs `LS` / `TreeSA` / `SA`), and expander
     `𝔽₂`-Tseitin (`Ω(n)`-round `LS₊` / `2^{Ω(n)}` `SoS` & `SA` vs `poly(n)` extension-free
     `fMC_F` over every field) (`bps_multi_system_separations`).

## References

- Paul Beame, Toniann Pitassi, and Nathan Segerlind, *Lower bounds for Lovász–Schrijver systems
  and beyond follow from multiparty communication complexity*, SIAM J. Comput. 37(3):845–869,
  2007 (prelim. version ICALP 2005).
- László Babai, Noam Nisan, and Mario Szegedy, *Multiparty protocols, pseudorandom generators for
  logspace, and time-space trade-offs*, J. Comput. System Sci. 45(2):204–232, 1992.
- Paul Beame, Trinh Huynh, and Toniann Pitassi, *Hardness amplification in proof complexity*,
  STOC 2010, pp. 87–96.
- Toniann Pitassi and Nathan Segerlind, *Exponential lower bounds and integrality gaps for
  tree-like Lovász–Schrijver procedures*, SIAM J. Comput. 41(1):128–159, 2012.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BPSLovaszSchrijverLowerBounds

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (CNF phpCNF)
open PNP.BoundedDepthFregeAndInterpolation (dagResSystem cuttingPlanesSystem)
open PNP.BussFregePHP (PSimulates FregeRefutation)
open PNP.SheraliAdamsCore (SAProof LSProof)
open PNP.SheraliAdamsPHPLowerBound (TreeSAProof)
open PNP.SumOfSquaresCoreAndDuality (SoSProof)
open PNP.LovaszSchrijverPSDCore (LSPlusCNFProof)
open PNP.LSAndLSPlusDAGProofCore (PureLS0DAGProof)
open PNP.LSPlusSemidefiniteCore (LSPlusDAGProof)
open PNP.ABSRWGenerator (explicitExpanderMat)
open PNP.AC02FregeWRPBarrier (f2LinearSystemCNF)
open PNP.ExtendedFregeTFNPWitnessing (f2MatVec)
open PNP.DegreeKThresholdAndCCProofCore
open PNP.BHPThKStrictHierarchyAndGaps
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.TreeCPCommunicationCore (treeCPSystem)
open PNP.TreeCPVsDAGCP (treeCP_strictly_p_dominated_by_dagCP treeCP_incomparable_dagRes)
open PNP.SemiDefiniteInterpolationHorizonAtlas (ls_lsplus_dag_hierarchy_and_round_atlas)
open PNP.SyntacticMultilinearCalculusCore (fMCProof cnfToMLForms)
open PNP.BoundaryExpanderKCNFCore (expanderMod2CNF)
open PNP.MultilinearTseitinAndSeparations (fmc_expanderMod2_poly_all_fields)

/-! ## Section 1: Unconditional Discharge of `NOFSearchLB` on `H_{k,N}` -/

/-- Reducing `k`-party Set Disjointness `disj k N` to the falsified-axiom search problem of
`H_{k, N}` (`hForm k N`): if a protocol outputs axiom index `idx`, then `idx ≠ N` holds iff
some gadget coordinate is all-`true`. -/
theorem hForm_nofSearchLB_of_disj {k N L : Nat}
    (hdisj : ∀ π : NOFProtocol k (fun _ => Fin N → Bool) Bool,
      (∀ x, π.eval x = disj k N x) → L ≤ π.cost) :
    NOFSearchLB k N L := by
  intro π hsol
  let πb : NOFProtocol k (fun _ => Fin N → Bool) Bool :=
    nofMap (fun idx => decide (idx ≠ N)) π
  have hcomp : ∀ x : NOFDomain k (fun _ => Fin N → Bool), πb.eval x = disj k N x := by
    intro x
    rw [nofMap_eval]
    obtain ⟨hlt, hfalse⟩ := hsol x
    change π.eval x < ((hForm k N).map (fun ℓ x => ℓ (nofEnc x))).length at hlt
    change axLine ((hForm k N).map (fun ℓ x => ℓ (nofEnc x))) (π.eval x) x = false at hfalse
    have hlt' : π.eval x < N + 1 := by
      simpa [List.length_map, hForm_length] using hlt
    have hax_false : axLine (hForm k N) (π.eval x) (nofEnc x) = false := by
      have hlen : π.eval x < (hForm k N).length := by rwa [hForm_length]
      simp only [axLine, List.getElem?_map, List.getElem?_eq_getElem hlen,
        Option.map_some, Option.getD_some] at hfalse ⊢
      exact hfalse
    have hallOn_iff : ∀ i : Fin N, allOn (nofEnc x) i = true ↔ ∀ j : Fin k, x j i = true := by
      intro i
      simp only [allOn, List.all_eq_true, List.mem_finRange, forall_const, nofEnc]
    by_cases hne : π.eval x = N
    · rw [hne] at hax_false
      rw [axLine_hForm_big, bigPoly_line] at hax_false
      have hno : ¬∃ i : Fin N, allOn (nofEnc x) i = true := by
        simpa [decide_eq_false_iff_not] using hax_false
      have hno' : ¬∃ i : Fin N, ∀ j : Fin k, x j i = true := by
        rintro ⟨i, hi⟩
        exact hno ⟨i, (hallOn_iff i).mpr hi⟩
      rw [hne, disj]
      have hdec : decide (∃ i : Fin N, ∀ j : Fin k, x j i = true) = false :=
        decide_eq_false hno'
      rw [hdec]
      simp
    · have hltN : π.eval x < N := by omega
      rw [axLine_hForm_unit (π.eval x) hltN, unitPoly_line, Bool.not_eq_false'] at hax_false
      have hex : ∃ i : Fin N, ∀ j : Fin k, x j i = true :=
        ⟨⟨π.eval x, hltN⟩, (hallOn_iff ⟨π.eval x, hltN⟩).mp hax_false⟩
      rw [disj, decide_eq_true hex, decide_eq_true hne]
  have hlb := hdisj πb hcomp
  rwa [nofMap_cost] at hlb

/-- **Unconditional General-`k` NOF Search Lower Bound (`hForm_nofSearchLB_unconditional`):**
For every `k ≥ 2` and `d ≥ 4`, every `k`-party NOF protocol solving the falsified-axiom search
problem of `H_{k, bpsDisjN (k - 1) d}` has communication cost at least `d`
(`Ω(N^{1 / (2 + 2(k - 1) 2^{k - 1})})`), unconditionally discharging
`BHPThKStrictHierarchyAndGaps.NOFSearchLB`. -/
theorem hForm_nofSearchLB_unconditional {k d : Nat} (hk : 2 ≤ k) (hd : 4 ≤ d) :
    NOFSearchLB k (bpsDisjN (k - 1) d) d := by
  obtain ⟨m_p, rfl⟩ : ∃ m_p, k = m_p + 1 := ⟨k - 1, by omega⟩
  have hm : 1 ≤ m_p := by omega
  simpa only [Nat.add_sub_cancel] using
    hForm_nofSearchLB_of_disj (k := m_p + 1) (N := bpsDisjN m_p d) (L := d)
      (fun π hcomp => disj_nof_comm_lb hm hd π hcomp)

/-- **Unconditional 3-Party NOF Search Lower Bound (`hForm3_nofSearchLB_unconditional`):**
For every `d ≥ 4`, every 3-party NOF protocol solving the falsified-axiom search problem of
`H_{3, 262144 * d ^ 18}` has communication cost at least `d` (`Ω(N^{1/18})`). -/
theorem hForm3_nofSearchLB_unconditional {d : Nat} (hd : 4 ≤ d) :
    NOFSearchLB 3 (262144 * d ^ 18) d :=
  hForm_nofSearchLB_of_disj (fun π hcomp => disj3_nof_comm_lb hd π hcomp)

/-! ## Section 2: Unconditional Exponential `Tree-LS`, `Tree-LS₊`, and `Tree-Th(2)` Lower Bounds -/

/-- Every non-`B` axiom (`i ≠ N`, `i < N`) of `H_{3, N}` is a degree-`1` (hence degree-`≤ 2`)
threshold line of weight `≤ W` whenever `5 ≤ W`. -/
theorem hForm3_unit_isThLine2 {N W : Nat} (hW : 5 ≤ W) (i : Nat) (hne : i ≠ N)
    (hlt : i < (hForm 3 N).length) :
    IsThLine 2 W (axLine (hForm 3 N) i) := by
  have hltN : i < N := by
    rw [hForm_length] at hlt
    omega
  rw [axLine_hForm_unit i hltN]
  exact isThLine_mono (by decide : 1 ≤ 2) hW (unitPoly_isThLine (by decide) ⟨i, hltN⟩)

/-- **Unconditional Exponential Lower Bound for Tree-Like `LS` and `LS₊`
(`hForm3_treeLSPlus_exp_lb`):**
For every `d ≥ 4`, let `N = 262144 * d ^ 18`. Every tree-like `LS` (`allowPSD = false`) or
semidefinite `LS₊` (`allowPSD = true`) refutation `π_ls` of `H_{3, N}` with line weights
`5 ≤ W` and `2 * W < 2 ^ b` satisfies:
1. rank (depth) lower bound: `d ≤ 3 * b * π_ls.deriv.depth` (`Ω(N^{1/18} / b)`);
2. exponential size lower bound: for every `t` with `3 * b * (t + 3) < d`,
   `3 ^ t < 2 ^ t * π_ls.deriv.axLeaves` and `3 ^ t < 2 ^ t * π_ls.deriv.size`
   (`2^{Ω(N^{1/18} / b)}`);
3. explicit logarithmic lower bound: `d ≤ 3 * b * (2 * Nat.clog 2 π_ls.deriv.axLeaves + 3)`. -/
theorem hForm3_treeLSPlus_exp_lb {allowPSD : Bool} {d W b : Nat} (hd : 4 ≤ d)
    (hW : 5 ≤ W) (hb : 2 * W < 2 ^ b)
    (π_ls : TreeLSRefutation allowPSD W (hForm 3 (262144 * d ^ 18))) :
    d ≤ 3 * b * π_ls.deriv.depth ∧
    (∀ t, 3 * b * (t + 3) < d →
      3 ^ t < 2 ^ t * π_ls.deriv.axLeaves ∧ 3 ^ t < 2 ^ t * π_ls.deriv.size) ∧
    d ≤ 3 * b * (2 * Nat.clog 2 π_ls.deriv.axLeaves + 3) :=
  treeLSPlus_bounds_of_nof_search_lb (e := 262144 * d ^ 18)
    (hForm3_nofSearchLB_unconditional hd) hb (hForm3_unit_isThLine2 hW) π_ls

/-- Named specialization of `hForm3_treeLSPlus_exp_lb` to tree-like `LS` (`allowPSD = false`). -/
theorem hForm3_treeLS_exp_lb {d W b : Nat} (hd : 4 ≤ d) (hW : 5 ≤ W) (hb : 2 * W < 2 ^ b)
    (π_ls : TreeLSProof W (hForm 3 (262144 * d ^ 18))) :
    d ≤ 3 * b * π_ls.deriv.depth ∧
    (∀ t, 3 * b * (t + 3) < d →
      3 ^ t < 2 ^ t * π_ls.deriv.axLeaves ∧ 3 ^ t < 2 ^ t * π_ls.deriv.size) ∧
    d ≤ 3 * b * (2 * Nat.clog 2 π_ls.deriv.axLeaves + 3) :=
  hForm3_treeLSPlus_exp_lb hd hW hb π_ls

/-- Named specialization of `hForm3_treeLSPlus_exp_lb` to tree-like semidefinite `LS₊`
(`allowPSD = true`). -/
theorem hForm3_treeLSPlus_only_exp_lb {d W b : Nat} (hd : 4 ≤ d) (hW : 5 ≤ W) (hb : 2 * W < 2 ^ b)
    (π_ls : TreeLSPlusProof W (hForm 3 (262144 * d ^ 18))) :
    d ≤ 3 * b * π_ls.deriv.depth ∧
    (∀ t, 3 * b * (t + 3) < d →
      3 ^ t < 2 ^ t * π_ls.deriv.axLeaves ∧ 3 ^ t < 2 ^ t * π_ls.deriv.size) ∧
    d ≤ 3 * b * (2 * Nat.clog 2 π_ls.deriv.axLeaves + 3) :=
  hForm3_treeLSPlus_exp_lb hd hW hb π_ls

/-- Helper: `2 ^ (2 * t) ≤ 3 ^ t * 2 ^ t`? No, exact elementary inequality `2 ^ s < (3/2)^{2 s}`
in pure `Nat`: `2 ^ (2 * s + 1) * 2 ^ (2 * s) < 3 ^ (2 * s)` fails for `2^2 = 4 > 3`, so we use
`2 ^ s * 2 ^ (2 * s) ≤ 3 ^ (2 * s)` (`8 ^ s ≤ 9 ^ s`)! -/
theorem two_pow_mul_le_three_pow_double (s : Nat) :
    2 ^ s * 2 ^ (2 * s) ≤ 3 ^ (2 * s) := by
  have h1 : 2 ^ s * 2 ^ (2 * s) = 8 ^ s := by
    calc
      2 ^ s * 2 ^ (2 * s) = 2 ^ (s + 2 * s) := (Nat.pow_add 2 s (2 * s)).symm
      _ = 2 ^ (3 * s) := by congr 1; omega
      _ = (2 ^ 3) ^ s := Nat.pow_mul 2 3 s
      _ = 8 ^ s := rfl
  have h2 : 3 ^ (2 * s) = 9 ^ s := Nat.pow_mul 3 2 s
  rw [h1, h2]
  exact Nat.pow_le_pow_left (by decide : 8 ≤ 9) s

/-- Helper: `2 ^ r` eventually strictly exceeds any quadratic `A * r ^ 2 + B * r + C`. -/
private theorem quad_lt_two_pow_of_large (A B C : Nat) :
    ∃ r : Nat, 2 ≤ r ∧ A * r ^ 2 + B * r + C < 2 ^ r := by
  have hcube : ∀ n : Nat, 10 ≤ n → n ^ 3 < 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
        rw [Nat.pow_succ]
        have hstep : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by
          have hm2 : 100 ≤ m * m := by nlinarith
          have : m ^ 3 = m * m * m := by ring
          have : (m + 1) ^ 3 = m * m * m + 3 * (m * m) + 3 * m + 1 := by ring
          nlinarith
        have hmul : 2 * m ^ 3 < 2 ^ m * 2 := by omega
        exact lt_of_le_of_lt hstep hmul
  let r := max 10 (A + B + C + 2)
  refine ⟨r, by omega, ?_⟩
  have h1 : 10 ≤ r := le_max_left _ _
  have h2 : A + B + C + 2 ≤ r := le_max_right _ _
  have h3 : r ^ 3 < 2 ^ r := hcube r h1
  have hq : A * r ^ 2 + B * r + C ≤ r ^ 3 := by
    have hr3 : r ^ 3 = r * r ^ 2 := by ring
    have hr2 : r ≤ r ^ 2 := by nlinarith
    have h1' : 1 ≤ r ^ 2 := by nlinarith
    nlinarith
  omega

/-- **Unconditional Equal-Weight Superpolynomial Separation: `Tree-LS` / `Tree-LS₊` vs `Tree-Th(3)`
(`hForm3_treeLSPlus_beats_poly`):**
For every polynomial bound `c * (N + 2) ^ deg`, there exists `d ≥ 4` (with `N = 262144 * d ^ 18`)
such that:
1. `H_{3, N}` has a `Tree-Th(3)` refutation of weight `N`, depth `⌈log₂ N⌉ + 1`, and size
   `2 ^ (⌈log₂ N⌉ + 1) + 1`;
2. every `Tree-LS` and `Tree-LS₊` refutation of `H_{3, N}` with weights `≤ N` has size strictly
   exceeding `c * (N + 2) ^ deg`. -/
theorem hForm3_treeLSPlus_beats_poly (c deg : Nat) :
    ∃ d : Nat, 4 ≤ d ∧
      let N := 262144 * d ^ 18
      (∃ T : SemTree (HVar 3 N → Bool),
        ThKRefutation 3 N (hForm 3 N) T ∧
        T.depth = Nat.clog 2 N + 1 ∧
        T.size = 2 ^ (Nat.clog 2 N + 1) + 1) ∧
      ∀ (allowPSD : Bool) (π_ls : TreeLSRefutation allowPSD N (hForm 3 N)),
        c * (N + 2) ^ deg < π_ls.deriv.size := by
  let A := 1944 * deg + 1
  let B := 108 * c + 4320 * deg + 270
  let C := 120 * c + 2400 * deg + 300
  obtain ⟨r, hr2, hbig⟩ := quad_lt_two_pow_of_large A B C
  let d := 2 ^ r
  have hd4 : 4 ≤ d := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr2
  let N := 262144 * d ^ 18
  have hNpos : 1 ≤ N := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have hN5 : 5 ≤ N := by
    have : 1 ≤ d ^ 18 := Nat.pow_pos (by omega)
    dsimp only [N]; omega
  refine ⟨d, hd4, hForm_thK_refutation 3 N (by decide) hNpos, ?_⟩
  intro allowPSD π_ls
  let b := 20 + 18 * r
  have hb : 2 * N < 2 ^ b := by
    have hpow : d ^ 18 = 2 ^ (18 * r) := by
      dsimp only [d]
      rw [← Nat.pow_mul, Nat.mul_comm]
    have h2N : 2 * N = 2 ^ (19 + 18 * r) := by
      dsimp only [N]
      rw [hpow, show 2 * (262144 * 2 ^ (18 * r)) = 2 ^ 19 * 2 ^ (18 * r) by ring, ← Nat.pow_add]
    have hsucc : b = (19 + 18 * r) + 1 := by omega
    rw [h2N, hsucc, Nat.pow_succ]
    have hpos : 0 < 2 ^ (19 + 18 * r) := Nat.pow_pos (by decide)
    omega
  have hlb := hForm3_treeLSPlus_exp_lb hd4 hN5 hb π_ls
  let s := c + 20 * deg + 18 * r * deg + 1
  have hpoly_le : c * (N + 2) ^ deg ≤ 2 ^ s := by
    have hc_le : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
    have hN2_le : N + 2 ≤ 2 ^ (20 + 18 * r) := by
      have : 2 * N < 2 ^ (20 + 18 * r) := hb
      omega
    have hpow_le : (N + 2) ^ deg ≤ 2 ^ ((20 + 18 * r) * deg) := by
      calc (N + 2) ^ deg ≤ (2 ^ (20 + 18 * r)) ^ deg := Nat.pow_le_pow_left hN2_le deg
        _ = 2 ^ ((20 + 18 * r) * deg) := (Nat.pow_mul 2 _ deg).symm
    calc
      c * (N + 2) ^ deg ≤ 2 ^ c * 2 ^ ((20 + 18 * r) * deg) := Nat.mul_le_mul hc_le hpow_le
      _ = 2 ^ (c + (20 + 18 * r) * deg) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by dsimp only [s]; nlinarith)
  have ht_lt : 3 * b * (2 * s + 3) < d := by
    have hle : 3 * b * (2 * s + 3) ≤ A * r ^ 2 + B * r + C := by
      dsimp only [b, s, A, B, C]
      nlinarith
    exact lt_of_le_of_lt hle hbig
  have h3 := (hlb.2.1 (2 * s) ht_lt).2
  have h2s := two_pow_mul_le_three_pow_double s
  have hstrict : 2 ^ s * 2 ^ (2 * s) < 2 ^ (2 * s) * π_ls.deriv.size :=
    lt_of_le_of_lt h2s h3
  have hsz : 2 ^ s < π_ls.deriv.size := by
    rw [Nat.mul_comm (2 ^ s)] at hstrict
    exact Nat.lt_of_mul_lt_mul_left hstrict
  exact lt_of_le_of_lt hpoly_le hsz

/-! ## Section 3: Unconditional General-`k` Strict Threshold Hierarchy `Th(k - 1) ⊊ Th(k)` -/

/-- **Unconditional `Tree-Th(k - 1)` Rank & Size Lower Bounds on `H_{k, N}`
(`hForm_treeThD_unconditional_bounds`):**
For EVERY `k ≥ 2`, `d ≥ 4`, `2 * k - 1 ≤ W`, `2 * W < 2 ^ b`, and every `Th(k - 1)` refutation
`T` of `H_{k, bpsDisjN (k - 1) d}` of weight `≤ W`:
1. `d ≤ k * b * T.depth`;
2. for every `t` with `k * b * (t + 3) < d`, `3 ^ t < 2 ^ t * T.axLeaves`;
3. `d ≤ k * b * (2 * Nat.clog 2 T.axLeaves + 3)`. -/
theorem hForm_treeThD_unconditional_bounds {k d W b : Nat} (hk : 2 ≤ k) (hd : 4 ≤ d)
    (hW : 2 * k - 1 ≤ W) (hb : 2 * W < 2 ^ b)
    {T : SemTree (HVar k (bpsDisjN (k - 1) d) → Bool)}
    (h : ThKRefutation (k - 1) W (hForm k (bpsDisjN (k - 1) d)) T) :
    d ≤ (k * b) * T.depth ∧
    (∀ t, (k * b) * (t + 3) < d → 3 ^ t < 2 ^ t * T.axLeaves) ∧
    d ≤ (k * b) * (2 * Nat.clog 2 T.axLeaves + 3) := by
  obtain ⟨m_p, rfl⟩ : ∃ m_p, k = m_p + 1 := ⟨k - 1, by omega⟩
  have hm : 1 ≤ m_p := by omega
  have hhyp : NOFSearchLB (m_p + 1) (bpsDisjN m_p d) d := by
    simpa only [Nat.add_sub_cancel] using hForm_nofSearchLB_unconditional (k := m_p + 1) hk hd
  have hax : ∀ i, i ≠ bpsDisjN m_p d → i < (hForm (m_p + 1) (bpsDisjN m_p d)).length →
      IsThLine m_p W (axLine (hForm (m_p + 1) (bpsDisjN m_p d)) i) := by
    intro i hne hlt
    have hlt' : i < bpsDisjN m_p d := by
      rw [hForm_length] at hlt
      omega
    rw [axLine_hForm_unit i hlt']
    exact isThLine_mono hm hW (unitPoly_isThLine (by omega) ⟨i, hlt'⟩)
  simpa only [Nat.add_sub_cancel] using
    treeThD_bounds_of_nof_search_lb (d := m_p) (e := bpsDisjN m_p d) hhyp hb hax h

/-- **Unconditional Rank-Closure Gap for Every `k ≥ 2` (`hForm_rank_closure_gap_unconditional`):**
For every `k ≥ 2`, `d ≥ 4`, `2 * k - 1 ≤ W`, `2 * W < 2 ^ b`, and `ρ` with `k * b * ρ < d`,
`H_{k, bpsDisjN (k - 1) d}` has no `Th(k - 1)` refutation of rank `≤ ρ`, and every rank-`≤ ρ`
semantic `Th(k - 1)` derivation from `H_{k, bpsDisjN (k - 1) d}` has a satisfiable conclusion. -/
theorem hForm_rank_closure_gap_unconditional {k d W b ρ : Nat} (hk : 2 ≤ k) (hd : 4 ≤ d)
    (hW : 2 * k - 1 ≤ W) (hb : 2 * W < 2 ^ b) (hρ : k * b * ρ < d) :
    NoLowRankRefutation (k - 1) W ρ (hForm k (bpsDisjN (k - 1) d)) ∧
    ∀ T : SemTree (HVar k (bpsDisjN (k - 1) d) → Bool),
      T.Valid (hForm k (bpsDisjN (k - 1) d)) →
      (∀ σ, T.HypsTrue σ) →
      T.NonAxLines (IsThLine (k - 1) W) →
      T.depth ≤ ρ →
      ∃ σ, T.line σ = true := by
  have hgap : NoLowRankRefutation (k - 1) W ρ (hForm k (bpsDisjN (k - 1) d)) := by
    intro T hT
    have hdep := (hForm_treeThD_unconditional_bounds hk hd hW hb hT).1
    by_contra hle
    have : k * b * T.depth ≤ k * b * ρ := Nat.mul_le_mul_left _ (by omega)
    omega
  exact ⟨hgap, fun T hv hh hl hd' => rank_gap_closure_consistent hgap T hv hh hl hd'⟩

/-- **Unconditional Strict `Th(k)` Rank & Tree-Size Hierarchy for All `k ≥ 2`
(`unconditional_thK_strict_hierarchy`):**
Removes the `NOFSearchLB` assumption from `BHPThKStrictHierarchyAndGaps.bhp_thk_strict_hierarchy`:
1. Monotonicity: `Th(k - 1, W) ⊆ Th(k, W)` on the same trees;
2. Upper bound: for all `k ≥ 2` and `d ≥ 4`, `H_{k, N}` (`N = bpsDisjN (k - 1) d`) admits a
   tree-like `Th(k)` refutation of weight `N`, depth `⌈log₂ N⌉ + 1`, and size
   `2 ^ (⌈log₂ N⌉ + 1) + 1`;
3. Unconditional lower bound: for all `k ≥ 2`, `d ≥ 4`, `2 * k - 1 ≤ W`, `2 * W < 2 ^ b`, every
   `Th(k - 1)` refutation of `H_{k, N}` with weight `≤ W` has rank `d ≤ k * b * T.depth` and
   exponential tree size `3 ^ t < 2 ^ t * T.axLeaves` whenever `k * b * (t + 3) < d`;
4. Unconditional rank-closure consistency below `d / (k * b)`. -/
theorem unconditional_thK_strict_hierarchy :
    (∀ {V : Type} (k W : Nat) (Φ : List ((V → Bool) → Bool)) (T : SemTree (V → Bool)),
      ThKRefutation (k - 1) W Φ T → ThKRefutation k W Φ T) ∧
    (∀ k d : Nat, 2 ≤ k → 4 ≤ d →
      let N := bpsDisjN (k - 1) d
      (∃ T : SemTree (HVar k N → Bool),
        ThKRefutation k N (hForm k N) T ∧
        T.depth = Nat.clog 2 N + 1 ∧
        T.size = 2 ^ (Nat.clog 2 N + 1) + 1) ∧
      (∀ W b : Nat, 2 * k - 1 ≤ W → 2 * W < 2 ^ b →
        ∀ T : SemTree (HVar k N → Bool), ThKRefutation (k - 1) W (hForm k N) T →
          d ≤ (k * b) * T.depth ∧
          (∀ t, (k * b) * (t + 3) < d → 3 ^ t < 2 ^ t * T.axLeaves) ∧
          d ≤ (k * b) * (2 * Nat.clog 2 T.axLeaves + 3)) ∧
      (∀ W b ρ : Nat, 2 * k - 1 ≤ W → 2 * W < 2 ^ b → k * b * ρ < d →
        NoLowRankRefutation (k - 1) W ρ (hForm k N))) := by
  refine ⟨fun k W Φ T h => thKRefutation_mono (Nat.sub_le k 1) (Nat.le_refl W) h,
    fun k d hk hd => ?_⟩
  have hNpos : 1 ≤ bpsDisjN (k - 1) d := by
    rw [bpsDisjN]
    have hLpos : 1 ≤ bpsAlphaL (k - 1) d := by
      rw [bpsAlphaL]
      have hk1 : 0 < k - 1 := by omega
      have hd2 : 0 < 4 * d ^ 2 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
      exact Nat.mul_pos hk1 (Nat.pow_pos hd2)
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hLpos)
  exact ⟨hForm_thK_refutation k (bpsDisjN (k - 1) d) (by omega) hNpos,
    fun W b hW hb T hT => hForm_treeThD_unconditional_bounds hk hd hW hb hT,
    fun W b ρ hW hb hρ => (hForm_rank_closure_gap_unconditional hk hd hW hb hρ).1⟩

/-! ## Section 4: Direct `GIP_{n,k}` Search Lower Bounds & Pure-CNF BPS Transfer -/

/-- Any `(m + 1)`-party NOF search protocol whose output determines `GIP_{n, m + 1}` via a
post-processing predicate `g : Nat → Bool` satisfies `n < 4 ^ m * (π.cost + 1)` (and
`n ≤ 12 * π.cost + 2` for `m = 2`, i.e., 3 parties). -/
theorem gip_search_lb_of_postproc {m n : Nat} (hm : 1 ≤ m)
    (π : NOFProtocol (m + 1) (fun _ => Fin n → Bool) Nat) (g : Nat → Bool)
    (hpost : ∀ x, g (π.eval x) = gip (m + 1) n x) :
    n < 4 ^ m * (π.cost + 1) := by
  let πb : NOFProtocol (m + 1) (fun _ => Fin n → Bool) Bool := nofMap g π
  have hcomp : ∀ x, πb.eval x = gip (m + 1) n x := fun x => by
    rw [nofMap_eval]
    exact hpost x
  have hlb := gip_nof_comm_lb hm n πb hcomp
  rwa [nofMap_cost] at hlb

/-- Decode an assignment `σ : HVar k n → Bool` back into a `k`-party NOF domain tuple. -/
def nofDec {k n : Nat} (σ : HVar k n → Bool) : NOFDomain k (fun _ => Fin n → Bool) :=
  fun j i => σ ⟨j, i⟩

/-- Two-axiom semantic contradiction expressing `GIP_{n,k}(x) ∧ ¬GIP_{n,k}(x)`. -/
def gipForm (k n : Nat) : List ((HVar k n → Bool) → Bool) :=
  [fun σ => gip k n (nofDec σ), fun σ => !gip k n (nofDec σ)]

/-- Unconditional `Ω(n / 4^m)` (and `Ω(n)` for `k = 3`: `n ≤ 12 * π.cost + 2`) NOF search lower
bound for `gipForm (m + 1) n`. -/
theorem gipForm_nofSearchLB {m n : Nat} (hm : 1 ≤ m)
    (π : NOFProtocol (m + 1) (fun _ => Fin n → Bool) Nat)
    (hsol : SolvesSearch (nofModel (m + 1) (fun _ => Fin n → Bool))
      ((gipForm (m + 1) n).map (fun ℓ x => ℓ (nofEnc x))) π) :
    n < 4 ^ m * (π.cost + 1) ∧ (m = 2 → n ≤ 12 * π.cost + 2) := by
  have hpost : ∀ x : NOFDomain (m + 1) (fun _ => Fin n → Bool),
      decide (π.eval x = 1) = gip (m + 1) n x := by
    intro x
    obtain ⟨hlt, hfalse⟩ := hsol x
    change π.eval x < ((gipForm (m + 1) n).map (fun ℓ x => ℓ (nofEnc x))).length at hlt
    change axLine ((gipForm (m + 1) n).map (fun ℓ x => ℓ (nofEnc x))) (π.eval x) x = false at hfalse
    have hlt2 : π.eval x < 2 := by simpa [gipForm] using hlt
    have hdec : nofDec (nofEnc x) = x := rfl
    cases hv : π.eval x with
    | zero =>
        rw [hv] at hfalse
        simp only [axLine, gipForm, List.map_cons, List.map_nil, List.getElem?_cons_zero,
          Option.getD_some, hdec] at hfalse
        simp [hfalse]
    | succ r =>
        have hr : r = 0 := by omega
        subst hr
        rw [hv] at hfalse
        simp only [axLine, gipForm, List.map_cons, List.map_nil, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some, hdec, Bool.not_eq_false'] at hfalse
        simp [hfalse]
  refine ⟨gip_search_lb_of_postproc hm π (fun idx => decide (idx = 1)) hpost, fun hm2 => ?_⟩
  subst hm2
  let πb : NOFProtocol 3 (fun _ => Fin n → Bool) Bool := nofMap (fun idx => decide (idx = 1)) π
  have hcomp : ∀ x, πb.eval x = gip 3 n x := fun x => by
    rw [nofMap_eval]
    exact hpost x
  have hlb := gip3_nof_comm_lb n πb hcomp
  rwa [nofMap_cost] at hlb

/-- Reindexing a polynomial along a variable bijection preserves degree, weight, and evaluation. -/
private def reindexPoly {V W : Type} (e : V ≃ W) (p : Poly V) : Poly W :=
  p.map fun t => (t.1, t.2.map e)

private theorem reindexPoly_degLe {V W : Type} (e : V ≃ W) {k : Nat} {p : Poly V}
    (hp : DegLe k p) : DegLe k (reindexPoly e p) := by
  intro t ht
  simp only [reindexPoly, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  simpa using hp t' ht'

private theorem reindexPoly_weight {V W : Type} (e : V ≃ W) (p : Poly V) :
    polyWeight (reindexPoly e p) = polyWeight p := by
  induction p with
  | nil => rfl
  | cons t ps ih =>
      dsimp only [reindexPoly] at ih ⊢
      simp only [List.map_cons, polyWeight, ih]

private theorem reindexPoly_eval {V W : Type} (e : V ≃ W) (p : Poly V) (σ : W → Bool) :
    polyEval (reindexPoly e p) σ = polyEval p (fun v => σ (e v)) := by
  induction p with
  | nil => rfl
  | cons t ps ih =>
      dsimp only [reindexPoly, polyEval] at ih ⊢
      rw [List.map_cons, PNP.ThresholdAndNaturalProofsFrontier.intSum_cons,
        PNP.ThresholdAndNaturalProofsFrontier.intSum_cons, ih]
      simp only [monoEval, List.all_map, Function.comp_def]

private theorem isThLine_reindex {V W : Type} (e : V ≃ W) {k M : Nat} {ℓ : (V → Bool) → Bool}
    (hℓ : IsThLine k M ℓ) : IsThLine k M (fun σ : W → Bool => ℓ (fun v => σ (e v))) := by
  obtain ⟨p, hdeg, hw, hsem⟩ := hℓ
  refine ⟨reindexPoly e p, reindexPoly_degLe e hdeg, by rwa [reindexPoly_weight], fun σ => ?_⟩
  simp only [polyLine, reindexPoly_eval]
  exact hsem (fun v => σ (e v))

/-- **BPS Pure-CNF Transfer Theorem for Tree-Like `LS` and `LS₊`
(`bps_cnf_treeLSPlus_lb_of_nof_search_lb`):**
Let `cnf : CNF n` be any CNF whose clauses have width at most `w`, with variables partitioned
across 3 parties via `e : Fin n ≃ NOFVar B`. If every 3-party NOF protocol solving the
falsified-clause search problem of `cnf` costs at least `L`, then every `Tree-LS` (`allowPSD =
false`) or semidefinite `Tree-LS₊` (`allowPSD = true`) CNF refutation `π_ls` of `cnf` with line
weights `2 * w + 1 ≤ W` and `2 * W < 2 ^ b` satisfies:
1. rank (depth) lower bound: `L ≤ 3 * b * π_ls.deriv.depth`;
2. exponential size lower bound: `3 ^ t < 2 ^ t * π_ls.deriv.axLeaves` and
   `3 ^ t < 2 ^ t * π_ls.deriv.size` whenever `3 * b * (t + 3) < L`;
3. explicit logarithmic bound: `L ≤ 3 * b * (2 * Nat.clog 2 π_ls.deriv.axLeaves + 3)`. -/
theorem bps_cnf_treeLSPlus_lb_of_nof_search_lb {n w W b L : Nat} {allowPSD : Bool}
    {B : Fin 3 → Type} {cnf : CNF n} (e : Fin n ≃ NOFVar B)
    (hwidth : ∀ c ∈ cnf, c.length ≤ w) (hW : 2 * w + 1 ≤ W) (hb : 2 * W < 2 ^ b)
    (hlb : ∀ π : NOFProtocol 3 (fun j => B j → Bool) Nat,
      SolvesSearch (nofModel 3 (fun j => B j → Bool))
        ((cnfLines cnf).map (fun ℓ x => ℓ (fun v => nofEnc x (e v)))) π → L ≤ π.cost)
    (π_ls : TreeLSRefutation allowPSD W (cnfLines cnf)) :
    L ≤ 3 * b * π_ls.deriv.depth ∧
    (∀ t, 3 * b * (t + 3) < L →
      3 ^ t < 2 ^ t * π_ls.deriv.axLeaves ∧ 3 ^ t < 2 ^ t * π_ls.deriv.size) ∧
    L ≤ 3 * b * (2 * Nat.clog 2 π_ls.deriv.axLeaves + 3) := by
  obtain ⟨hth, hleaves, hdepth, _⟩ := treeLSPlus_embeds_in_treeTh2 π_ls
  let pullAssign : (NOFVar B → Bool) → Assignment n := fun σ v => σ (e v)
  let Φ' : List ((NOFVar B → Bool) → Bool) := (cnfLines cnf).map (fun ℓ σ => ℓ (pullAssign σ))
  let T' : SemTree (NOFVar B → Bool) := π_ls.deriv.toSemTree.pull pullAssign
  have hth' : ThKRefutation 2 W Φ' T' := by
    refine ⟨⟨SemTree.pull_valid pullAssign _ hth.refutes.valid,
      fun σ => (SemTree.pull_hypsTrue pullAssign σ _).mpr (hth.refutes.hyps _),
      fun σ => by rw [SemTree.pull_line]; exact hth.refutes.root _⟩,
      SemTree.pull_nonAxLines pullAssign (fun _ hℓ => isThLine_reindex e hℓ) _ hth.lines⟩
  have hax' : ∀ i, i ≠ Φ'.length → i < Φ'.length → IsThLine 2 W (axLine Φ' i) := by
    intro i _ hlt
    have hlt_cnf : i < cnf.length := by simpa [Φ', cnfLines] using hlt
    have hmem : cnf[i]'hlt_cnf ∈ cnf := List.getElem_mem hlt_cnf
    have hcl : IsThLine 1 (2 * w + 1) (fun a : Assignment n => (cnf[i]'hlt_cnf).eval a) :=
      isThLine_mono (Nat.le_refl 1) (by have := hwidth _ hmem; omega)
        (cnfClause_isThLine (cnf[i]'hlt_cnf))
    have hcl2 : IsThLine 2 W (fun a : Assignment n => (cnf[i]'hlt_cnf).eval a) :=
      isThLine_mono (by decide : 1 ≤ 2) hW hcl
    have hax_eq : axLine Φ' i = fun σ => (cnf[i]'hlt_cnf).eval (pullAssign σ) := by
      funext σ
      simp only [axLine, Φ', cnfLines, List.getElem?_map, List.getElem?_eq_getElem hlt_cnf,
        Option.map_some, Option.getD_some]
    rw [hax_eq]
    exact isThLine_reindex e hcl2
  have hmap_eq : Φ'.map (fun ℓ x => ℓ (nofEnc x)) =
      (cnfLines cnf).map (fun ℓ x => ℓ (fun v => nofEnc x (e v))) := by
    simp [Φ', pullAssign, List.map_map, Function.comp_def]
  have hlb' : ∀ π : NOFProtocol 3 (fun j => B j → Bool) Nat,
      SolvesSearch (nofModel 3 (fun j => B j → Bool)) (Φ'.map (fun ℓ x => ℓ (nofEnc x))) π →
      L ≤ π.cost := by
    rw [hmap_eq]
    exact hlb
  have hres := treeThD_bounds_of_nof_search_lb (d := 2) (e := Φ'.length) hlb' hb hax' hth'
  have hd_eq : T'.depth = π_ls.deriv.depth := by rw [SemTree.pull_depth, hdepth]
  have hl_eq : T'.axLeaves = π_ls.deriv.axLeaves := by rw [SemTree.pull_axLeaves, hleaves]
  rw [hd_eq, hl_eq] at hres
  refine ⟨hres.1, fun t ht => ?_, hres.2.2⟩
  have hax_lt := hres.2.1 t ht
  exact ⟨hax_lt, lt_of_lt_of_le hax_lt (Nat.mul_le_mul_left _ π_ls.deriv.axLeaves_le_size)⟩

/-! ## Section 5: Multi-System Separations & Proof-Complexity Landscape -/

/-- **BPS Multi-System Separation & Proof-Complexity Context (`bps_multi_system_separations`):**
Unites our unconditional `Tree-LS` / `Tree-LS₊` / `Tree-Th(k - 1)` exponential lower bounds and
strict threshold hierarchy with the surrounding proof-complexity separation landscape:
1. Equal-weight superpolynomial/exponential separation of `Tree-LS` / `Tree-LS₊` vs `Tree-Th(3)`
   on `H_{3, 262144 * d ^ 18}` (`hForm3_treeLSPlus_beats_poly`);
2. Unconditional strict hierarchy `Th(k - 1) ⊊ Th(k)` for every `k ≥ 2`
   (`unconditional_thK_strict_hierarchy`);
3. Strict tree-vs-DAG separation `Tree-CP ⊊_p DAG-CP` and incomparability `Tree-CP ⋈_p DAGRes`
   (`TreeCPVsDAGCP`);
4. `PHP_n`: `O(n³)` `Pure-LS₀`, `1`-round `LS₊` DAG, and `poly(n)` `Frege` vs `n - 1` `LS`
   rounds, `2 ^ (n - 1)` `TreeSA`, and degree-`n` `SA` (`SemiDefiniteInterpolationHorizonAtlas`);
5. Expander `𝔽₂`-Tseitin (`f2LinearSystemCNF` / `expanderMod2CNF`): `Ω(n)`-round `LS₊` and
   `2 ^ Ω(n)` `SoS` / `SA` lower bounds vs extension-free `poly(n)` `fMC_F` over every field `F`
   (`SemiDefiniteInterpolationHorizonAtlas`, `MultilinearTseitinAndSeparations`). -/
theorem bps_multi_system_separations :
    (∀ c deg : Nat, ∃ d : Nat, 4 ≤ d ∧
      let N := 262144 * d ^ 18
      (∃ T : SemTree (HVar 3 N → Bool),
        ThKRefutation 3 N (hForm 3 N) T ∧
        T.depth = Nat.clog 2 N + 1 ∧
        T.size = 2 ^ (Nat.clog 2 N + 1) + 1) ∧
      ∀ (allowPSD : Bool) (π_ls : TreeLSRefutation allowPSD N (hForm 3 N)),
        c * (N + 2) ^ deg < π_ls.deriv.size) ∧
    (PSimulates cuttingPlanesSystem treeCPSystem ∧
      ¬ PSimulates treeCPSystem cuttingPlanesSystem ∧
      ¬ PSimulates treeCPSystem dagResSystem ∧
      ¬ PSimulates dagResSystem treeCPSystem) ∧
    (∀ n : Nat,
      (∃ π0 : PureLS0DAGProof (phpCNF n), π0.size ≤ 4 * (n + 1) ^ 3 + 10) ∧
      (∃ πp : LSPlusDAGProof (phpCNF n),
        πp.rounds ≤ 1 ∧ πp.size ≤ 4 * (n + 1) ^ 3 + 10 ∧ πp.wireSize ≤ 6 * (n + 1) ^ 3 + 20) ∧
      (∀ π : LSProof (phpCNF n), n - 1 ≤ π.rounds) ∧
      (∀ T : TreeSAProof (phpCNF n), 2 ^ (n - 1) ≤ T.leaves ∧ 2 ^ (n - 1) ≤ T.size) ∧
      (∀ π : SAProof (phpCNF n), n ≤ π.degree) ∧
      (∃ πf : FregeRefutation (phpCNF n), πf.symbolSize ≤ 2 ^ 49 * (n + 2) ^ 19)) ∧
    ((∀ (n : Nat), 12080 ≤ n → ∀ b : Fin (2 * n) → Bool,
        (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
        (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
        (∀ π : LSPlusCNFProof (f2LinearSystemCNF (explicitExpanderMat n) b),
          n / 1208 - 9 ≤ π.rounds)) ∧
      (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat), C ≤ n → ∀ b : Fin (2 * n) → Bool,
        (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
        (∀ π : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b),
          2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
        (∀ π : SAProof (f2LinearSystemCNF (explicitExpanderMat n) b),
          2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size)) ∧
      (∀ (F : Type) [Field F], ∃ C K : Nat, 1 ≤ K ∧ ∀ n : Nat,
        ∃ π : fMCProof F (cnfToMLForms F (expanderMod2CNF n)), π.size ≤ C * (n + 2) ^ K)) := by
  have hcp := treeCP_strictly_p_dominated_by_dagCP
  have hinc := treeCP_incomparable_dagRes
  have hls := ls_lsplus_dag_hierarchy_and_round_atlas
  exact ⟨hForm3_treeLSPlus_beats_poly, ⟨hcp.1, hcp.2, hinc.1, hinc.2⟩, hls.2.1,
    ⟨hls.2.2.2.1, hls.2.2.2.2, fmc_expanderMod2_poly_all_fields⟩⟩

end PNP.BPSLovaszSchrijverLowerBounds
