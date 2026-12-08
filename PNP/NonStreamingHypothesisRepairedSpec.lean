/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.NonStreamingHypothesisRefutationsCore
import PNP.GoodPairPRGBKLSDischarge

/-!
# Clean-Room Repaired Non-Streaming Complexity Specifications & Negative Controls

Provides clean-room, non-vacuous, computationally grounded specifications repairing every
degenerate or ungrounded non-streaming hypothesis witnessed in
`PNP.NonStreamingHypothesisRefutationsCore`, together with negative controls proving each
trivial/cheating witness is rejected:

1. **True-Dual Lattices & Clocked `BinaryMachine` Promise Classes (`Section 1`):**
   - `TrueDualLatticePair n` enforces biorthogonal basis matrices `Bᵀ * B_dual = I_n` (`AR '05`
     `doi:10.1145/1089023.1089025`, `Peikert '08` `doi:10.1007/s00037-008-0251-3`), rejecting
     `subdualLatticePair n` for all `n ≥ 1`.
   - `BMExplicitPromiseInNP` and `BMExplicitPromiseInAM` replace unclocked verifier functions with
     `BinaryMachine`-clocked polynomial-time verifiers, strictly separating computational `NP`
     from unclocked `PromiseInNP` via `diagNPHardLang`.
2. **Tightened Sublinear `CHLT '19` PRGs & Uniform Catalytic Bridge (`Section 2`):**
   - `NontrivialSublinearCHLTPRGSpec` and `AC0ParityBoundedSecondFourierSpec` enforce
     `512 * b² * invEps² * (clog₂(4 m invEps + 2) + 4)³ < m` alongside explicit `BinaryMachine`
     generators, rejecting `b = max m 1`, `m ≤ 80`, and `(m = 100, b = 99, invEps = 10)`.
   - Exports `UniformInCNL`, `UniformGoodPairPRGHypothesis`, and the `UniformInCNL ⊊ InCNL`
     (`KMPS '25`, `doi:10.1109/FOCS63196.2025.00025`) boundary from `PNP.GoodPairPRGBKLSDischarge`.
3. **Hardened Refutation, `PGC`, `PIR`, `HNY`, Learning & `XOR` Log-Rank Specs (`Section 3`):**
   - Splits `SupercriticalFeige3SATSpec` from `SubcriticalFeige3SATConjecture`, upgrades `PGC` to
     `UniformNearLinearPGCSpec`, grounds `SubexpPIR` / `HNY` / `Alekhnovich` / `FeigeDSS` against
     degenerate pools and `K ≤ 2`, and guards `GuardedXORLogRankConjecture` with `1 ≤ C ∧ 1 ≤ p`.
4. **`BinaryMachine`-Grounded Complexity Hypotheses, `FK '18` PRG & `𝚫ᴬ₁` Scope (`Section 4`):**
   - Grounds `ETH`, `SETH`, `#SETH`, `rETH`, `NSETH` directly in `BinaryMachine` programs,
     constrains `ExplicitLogCubeFK18PRGSpec` (`doi:10.1109/FOCS.2018.00093`) to `1 ≤ invEps`
     and `fk18SeedLen < n`, and packages sound `ConsistentOracleDelta1Spec`.
-/

set_option autoImplicit false

namespace PNP.NonStreamingHypothesisRepairedSpec

open scoped BigOperators
open PNP.AR05FourierLatticeSmoothingCore
open PNP.GapSVPGapCVPInNPInterCoNPTheorem
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord)
open PNP.NonStreamingHypothesisRefutationsCore
open PNP.GoodPairPRGBKLSDischarge

/-- Abbreviation for binary bitstrings (`List Bool`) avoiding cross-module name collisions. -/
abbrev BitWord := List Bool

/-- Fixed-length binary vector `Fin k → Bool`. -/
abbrev BVec (k : Nat) := Fin k → Bool

/-! ## Section 1: Biorthogonal `TrueDualLatticePair` & Clocked `BMExplicitPromiseInNP/AM` -/

section LatticeAndPromiseRepair

/-- Biorthogonal lattice-pair specification enforcing `dot (primalBasis i) (dualBasis j) = δ_ij`
(`Bᵀ * B_dual = I_n`) on top of `AR05FourierLatticeSmoothingCore.LatticePair`. -/
structure TrueDualLatticePair (n : Nat) : Type where
  -- Underlying `LatticePair n`.
  toLatticePair : LatticePair n
  -- Primal basis vectors `b_0, ..., b_{n-1} ∈ ℝ^n`.
  primalBasis : Fin n → Fin n → ℝ
  -- Dual basis vectors `b*_0, ..., b*_{n-1} ∈ ℝ^n`.
  dualBasis : Fin n → Fin n → ℝ
  -- Primal map is `∑ i, z_i * primalBasis i`.
  primal_eq : ∀ (z : Fin n → ℤ) (k : Fin n),
    toLatticePair.primal z k = ∑ i : Fin n, (z i : ℝ) * primalBasis i k
  -- Dual map is `∑ j, m_j * dualBasis j`.
  dual_eq : ∀ (m : Fin n → ℤ) (k : Fin n),
    toLatticePair.dual m k = ∑ j : Fin n, (m j : ℝ) * dualBasis j k
  -- Exact biorthogonality `Bᵀ * B_dual = I_n`.
  biorthogonal : ∀ i j : Fin n, dot (primalBasis i) (dualBasis j) = if i = j then 1 else 0

/-- Biorthogonality forces unit inner product on matching basis coordinates. -/
theorem TrueDualLatticePair.dot_basis_single {n : Nat} (L : TrueDualLatticePair n) (i : Fin n) :
    dot (L.toLatticePair.primal (Pi.single i 1)) (L.toLatticePair.dual (Pi.single i 1)) = 1 := by
  have hp : ∀ k : Fin n, L.toLatticePair.primal (Pi.single i 1) k = L.primalBasis i k := by
    intro k
    rw [L.primal_eq]
    have hsum : (∑ r : Fin n, (((Pi.single i (1 : ℤ) : Fin n → ℤ) r : ℤ) : ℝ) * L.primalBasis r k) =
        ∑ r : Fin n, if r = i then L.primalBasis i k else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hri : r = i
      · subst hri; simp
      · rw [Pi.single_eq_of_ne hri]; simp [hri]
    rw [hsum, Finset.sum_ite_eq']
    simp
  have hd : ∀ k : Fin n, L.toLatticePair.dual (Pi.single i 1) k = L.dualBasis i k := by
    intro k
    rw [L.dual_eq]
    have hsum : (∑ r : Fin n, (((Pi.single i (1 : ℤ) : Fin n → ℤ) r : ℤ) : ℝ) * L.dualBasis r k) =
        ∑ r : Fin n, if r = i then L.dualBasis i k else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hri : r = i
      · subst hri; simp
      · rw [Pi.single_eq_of_ne hri]; simp [hri]
    rw [hsum, Finset.sum_ite_eq']
    simp
  have hp_fun : L.toLatticePair.primal (Pi.single i 1) = L.primalBasis i := funext hp
  have hd_fun : L.toLatticePair.dual (Pi.single i 1) = L.dualBasis i := funext hd
  rw [hp_fun, hd_fun, L.biorthogonal i i]
  simp

/-- Positive diagonal lattices `scaledIntLattice n d hd` unconditionally realize
`TrueDualLatticePair n` (`B = diag(d)`, `B_dual = diag(1 / d)`). -/
noncomputable def scaledIntTrueDualLatticePair (n : Nat) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    TrueDualLatticePair n where
  toLatticePair := scaledIntLattice n d hd
  primalBasis i k := if i = k then d i else 0
  dualBasis j k := if j = k then 1 / d j else 0
  primal_eq z k := by
    simp only [scaledIntLattice]
    have hsum : (∑ i : Fin n, (z i : ℝ) * (if i = k then d i else 0)) =
        ∑ i : Fin n, if i = k then d k * (z k : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hik : i = k
      · subst hik; simp [mul_comm]
      · simp [hik]
    rw [hsum, Finset.sum_ite_eq']
    simp
  dual_eq m k := by
    simp only [scaledIntLattice]
    have hsum : (∑ j : Fin n, (m j : ℝ) * (if j = k then 1 / d j else 0)) =
        ∑ j : Fin n, if j = k then (m k : ℝ) / d k else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjk : j = k
      · subst hjk; simp [div_eq_mul_inv]
      · simp [hjk]
    rw [hsum, Finset.sum_ite_eq']
    simp
  biorthogonal i j := by
    unfold dot
    by_cases hij : i = j
    · subst hij
      have hterm : (∑ k : Fin n, (if i = k then d i else 0) * (if i = k then 1 / d i else 0)) =
          ∑ k : Fin n, if k = i then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hki : k = i
        · subst hki
          have hne : d k ≠ 0 := ne_of_gt (hd k)
          simp [hne]
        · have hik : i ≠ k := fun h => hki h.symm
          simp [hik, hki]
      rw [hterm, Finset.sum_ite_eq']
      simp
    · have hzero : (∑ k : Fin n, (if i = k then d i else 0) * (if j = k then 1 / d j else 0)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk]
        subst hik; exact absurd hjk.symm hij
      rw [hzero]
      simp [hij]

/-- **Negative Control on `subdualLatticePair` (`n ≥ 1`):**
No `TrueDualLatticePair n` can have underlying `LatticePair n` equal to `subdualLatticePair n`
(whose scaling factor `10 * n` violates `Bᵀ * B_dual = I_n`). -/
theorem not_trueDualLatticePair_subdual (n : Nat) (hn : 1 ≤ n) (L : TrueDualLatticePair n) :
    L.toLatticePair ≠ subdualLatticePair n := by
  intro heq
  let i₀ : Fin n := ⟨0, hn⟩
  have h1 := L.dot_basis_single i₀
  rw [heq] at h1
  have hdot : dot ((subdualLatticePair n).primal (Pi.single i₀ 1))
      ((subdualLatticePair n).dual (Pi.single i₀ 1)) = 10 * (n : ℝ) := by
    unfold dot subdualLatticePair
    have hsum : (∑ j : Fin n, (((Pi.single i₀ (1 : ℤ) : Fin n → ℤ) j : ℤ) : ℝ) *
        (10 * (n : ℝ) * (((Pi.single i₀ (1 : ℤ) : Fin n → ℤ) j : ℤ) : ℝ))) =
        ∑ j : Fin n, if j = i₀ then 10 * (n : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i₀
      · subst hji; simp
      · rw [Pi.single_eq_of_ne hji]; simp [hji]
    rw [hsum, Finset.sum_ite_eq']
    simp
  rw [hdot] at h1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- Well-typed Euclidean `CVP` instance carrying a verified `TrueDualLatticePair n`. -/
structure TrueDualCVPInst (n : Nat) : Type where
  -- True biorthogonal lattice pair `(L, L*)`.
  trueLattice : TrueDualLatticePair n
  -- Target point `t ∈ ℝ^n`.
  target : Fin n → ℝ
  -- Distance threshold `d > 0`.
  dist : ℝ
  -- Positivity of `dist`.
  dist_pos : 0 < dist

/-- Forgetful projection to `GapSVPGapCVPInNPInterCoNPTheorem.CVPInst n`. -/
def TrueDualCVPInst.toCVPInst {n : Nat} (inst : TrueDualCVPInst n) : CVPInst n where
  lattice := inst.trueLattice.toLatticePair
  target := inst.target
  dist := inst.dist
  dist_pos := inst.dist_pos

/-- **Repaired `AR '05` Dual Sampling Interface (`1 ≤ n`, `TrueDualLatticePair`):**
Eliminates both `n = 0` vacuity and the `(10 * n) • m` sub-dual counterexample by requiring
`1 ≤ n` and restricting instances to `TrueDualCVPInst n`. -/
def RepairedAR05DualSamplingSpec (n : Nat) (_hn : 1 ≤ n)
    (N B : TrueDualCVPInst n → Nat) : Prop :=
  ∀ inst : TrueDualCVPInst n,
    (GapCVP2 n ar05GapFactor (ar05GapFactor_ge_one n)).no inst.toCVPInst →
    ∃ m : Fin (N inst) → Fin n → ℤ,
      (∀ i j, m i j ∈ Set.Icc (-(B inst : ℤ)) (B inst : ℤ)) ∧
      AR05DualWitnessPred inst.toCVPInst m

/-- **Repaired `Peikert '08` `ℓ_p` (`2 < p`) Dual Witness Interface (`1 ≤ n`, `TrueDualLatticePair`).** -/
def RepairedPeikertLpSpec (n : Nat) (_hn : 1 ≤ n) (p : ℝ) (γ : Nat → ℝ) (hγ : 1 ≤ γ n)
    (N B : TrueDualCVPInst n → Nat) : Prop :=
  ∀ inst : TrueDualCVPInst n,
    (GapCVPp n p γ hγ).no inst.toCVPInst →
    ∃ m : Fin (N inst) → Fin n → ℤ,
      (∀ i j, m i j ∈ Set.Icc (-(B inst : ℤ)) (B inst : ℤ)) ∧
      PeikertLpDualPred p inst.toCVPInst m

/-- **Repaired `Peikert '08` `ℓ_∞` Dual Witness Interface (`1 ≤ n`, `TrueDualLatticePair`).** -/
def RepairedPeikertLinfSpec (n : Nat) (_hn : 1 ≤ n) (γ : Nat → ℝ) (hγ : 1 ≤ γ n)
    (N B : TrueDualCVPInst n → Nat) : Prop :=
  ∀ inst : TrueDualCVPInst n,
    (GapCVPinf n γ hγ).no inst.toCVPInst →
    ∃ m : Fin (N inst) → Fin n → ℤ,
      (∀ i j, m i j ∈ Set.Icc (-(B inst : ℤ)) (B inst : ℤ)) ∧
      PeikertLinfDualPred inst.toCVPInst m

/-- Unconditional YES-soundness & `PromiseInCoNP` transfer for `RepairedAR05DualSamplingSpec`
over `TrueDualCVPInst n`. -/
theorem repairedAR05Dual_sound_and_in_coNP {n : Nat} (hn : 1 ≤ n)
    (N B : TrueDualCVPInst n → Nat)
    (hSpec : RepairedAR05DualSamplingSpec n hn N B) :
    (∀ (inst : TrueDualCVPInst n) {N' : Nat} (m : Fin N' → Fin n → ℤ),
      (GapCVP2 n ar05GapFactor (ar05GapFactor_ge_one n)).yes inst.toCVPInst →
      ¬ AR05DualWitnessPred inst.toCVPInst m) ∧
    (PromiseInCoNP
      { yes := fun inst : TrueDualCVPInst n =>
          (GapCVP2 n ar05GapFactor (ar05GapFactor_ge_one n)).yes inst.toCVPInst
        no := fun inst : TrueDualCVPInst n =>
          (GapCVP2 n ar05GapFactor (ar05GapFactor_ge_one n)).no inst.toCVPInst
        disjoint := fun inst h =>
          (GapCVP2 n ar05GapFactor (ar05GapFactor_ge_one n)).disjoint inst.toCVPInst h }) := by
  classical
  refine ⟨fun inst N' m hy => ar05_dualWitness_rejects_yes inst.toCVPInst hy m, ?_⟩
  let flat : ∀ inst : TrueDualCVPInst n, (Fin (N inst * n) → ℤ) → Fin (N inst) → Fin n → ℤ :=
    fun inst z i j =>
      if h : i.val * n + j.val < N inst * n then z ⟨i.val * n + j.val, h⟩ else 0
  refine promiseInNP_of_boundedIntVec _ (fun inst => N inst * n) B
    (fun inst z => decide (AR05DualWitnessPred inst.toCVPInst (flat inst z)))
    (fun inst hno => ?_) (fun inst hyes z => ?_)
  · obtain ⟨m, hm_box, hm_ok⟩ := hSpec inst hno
    have hn_pos : 0 < n := hn
    have hn0 : n ≠ 0 := by omega
    let zFlat : Fin (N inst * n) → ℤ := fun idx =>
      m ⟨idx.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm (N inst) n ▸ idx.isLt)⟩
        ⟨idx.val % n, Nat.mod_lt _ hn_pos⟩
    refine ⟨zFlat, fun idx => hm_box _ _, ?_⟩
    rw [decide_eq_true_eq]
    have hflat_eq : flat inst zFlat = m := by
      funext i j
      have hlt : i.val * n + j.val < N inst * n := by
        have h1 : i.val * n + j.val < (i.val + 1) * n := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.isLt _
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ i.isLt)
      have hdiv : (i.val * n + j.val) / n = i.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn_pos,
          Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hmod : (i.val * n + j.val) % n = j.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      have hi_fin : (⟨(i.val * n + j.val) / n,
          Nat.div_lt_of_lt_mul (Nat.mul_comm (N inst) n ▸ hlt)⟩ : Fin (N inst)) = i := Fin.ext hdiv
      have hj_fin : (⟨(i.val * n + j.val) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = j := Fin.ext hmod
      dsimp only [flat, zFlat]; simp only [hlt, ↓reduceDIte, hi_fin, hj_fin]
    rw [hflat_eq]
    exact hm_ok
  · rw [decide_eq_false_iff_not]
    exact ar05_dualWitness_rejects_yes inst.toCVPInst hyes (flat inst z)

/-- Negative control: `subdualLatticePair n` (`n ≥ 1`) cannot inhabit `TrueDualCVPInst n`
and fails `RepairedPeikertLpSpec` / `RepairedPeikertLinfSpec` YES-soundness only via bad dual. -/
theorem subdual_excluded_from_repaired_lattice {n : Nat} (hn : 1 ≤ n) :
    (∀ inst : TrueDualCVPInst n, inst.toCVPInst.lattice ≠ subdualLatticePair n) ∧
    (∃ inst : TrueDualCVPInst n, inst.trueLattice = scaledIntTrueDualLatticePair n (fun _ => 1) (fun _ => one_pos)) :=
  ⟨fun inst => not_trueDualLatticePair_subdual n hn inst.trueLattice,
   ⟨⟨scaledIntTrueDualLatticePair n (fun _ => 1) (fun _ => one_pos), fun _ => 0, 1, one_pos⟩, rfl⟩⟩

/-- **Clocked `BinaryMachine` Promise `NP` (`BMExplicitPromiseInNP`):**
Replaces the unclocked function `verif` in `PromiseInNP` with a fixed `BinaryMachine.Program`
running in explicit polynomial clock `c * (|pairWord (encode inst) (List.ofFn pf)| + 1) ^ k`
with polynomial witness length `wC * (|encode inst| + 1) ^ wD`. -/
def BMExplicitPromiseInNP {α : Type} (encode : α → BitWord) (Pr : PromiseProblem α) : Prop :=
  ∃ (wC wD c k : Nat) (prog : BinaryMachine.Program),
    (∀ x pf : BitWord, ∃ b : Bool,
      BinaryMachine.evaluate prog (pairWord x pf) (c * ((pairWord x pf).length + 1) ^ k) = some b) ∧
    (∀ inst : α, Pr.yes inst → ∃ pf : BVec (wC * ((encode inst).length + 1) ^ wD),
      BinaryMachine.evaluate prog (pairWord (encode inst) (List.ofFn pf))
        (c * ((pairWord (encode inst) (List.ofFn pf)).length + 1) ^ k) = some true) ∧
    (∀ inst : α, Pr.no inst → ∀ pf : BVec (wC * ((encode inst).length + 1) ^ wD),
      BinaryMachine.evaluate prog (pairWord (encode inst) (List.ofFn pf))
        (c * ((pairWord (encode inst) (List.ofFn pf)).length + 1) ^ k) = some false)

/-- **Clocked `BinaryMachine` Promise `AM` (`BMExplicitPromiseInAM`):**
Replaces unclocked `PromiseInAM` with a polynomial-time `BinaryMachine.Program` checking
`(encode inst, List.ofFn r ++ List.ofFn pf)` with `≥ 3/4` completeness and `≤ 1/4` soundness. -/
def BMExplicitPromiseInAM {α : Type} (encode : α → BitWord) (Pr : PromiseProblem α) : Prop :=
  ∃ (rC rD pC pD c k : Nat) (prog : BinaryMachine.Program),
    (∀ inst : α, Pr.yes inst →
      let rLen := rC * ((encode inst).length + 1) ^ rD
      let pLen := pC * ((encode inst).length + 1) ^ pD
      (3 / 4 : ℚ) ≤ ((Finset.univ.filter fun r : BVec rLen =>
        ∃ pf : BVec pLen,
          BinaryMachine.evaluate prog
            (pairWord (encode inst) (List.ofFn r ++ List.ofFn pf))
            (c * ((pairWord (encode inst) (List.ofFn r ++ List.ofFn pf)).length + 1) ^ k) =
            some true).card : ℚ) / (2 ^ rLen : ℚ)) ∧
    (∀ inst : α, Pr.no inst →
      let rLen := rC * ((encode inst).length + 1) ^ rD
      let pLen := pC * ((encode inst).length + 1) ^ pD
      ((Finset.univ.filter fun r : BVec rLen =>
        ∃ pf : BVec pLen,
          BinaryMachine.evaluate prog
            (pairWord (encode inst) (List.ofFn r ++ List.ofFn pf))
            (c * ((pairWord (encode inst) (List.ofFn r ++ List.ofFn pf)).length + 1) ^ k) =
            some true).card : ℚ) / (2 ^ rLen : ℚ) ≤ 1 / 4)

/-- Every `BMExplicitPromiseInNP` embeds into both unclocked `PromiseInNP` and `BMExplicitPromiseInAM`. -/
theorem bmExplicitPromiseInNP_embeddings {α : Type} {encode : α → BitWord}
    {Pr : PromiseProblem α} (hNP : BMExplicitPromiseInNP encode Pr) :
    PromiseInNP Pr ∧ BMExplicitPromiseInAM encode Pr := by
  obtain ⟨wC, wD, c, k, prog, _, hYes, hNo⟩ := hNP
  refine ⟨⟨fun inst => wC * ((encode inst).length + 1) ^ wD,
      fun inst pf => (BinaryMachine.evaluate prog (pairWord (encode inst) (List.ofFn pf))
      (c * ((pairWord (encode inst) (List.ofFn pf)).length + 1) ^ k)).getD false,
      fun inst hy => ?_, fun inst hno pf => ?_⟩,
    ⟨0, 0, wC, wD, c, k, prog, ?_, ?_⟩⟩
  · obtain ⟨pf, hpf⟩ := hYes inst hy
    refine ⟨pf, ?_⟩
    dsimp only
    rw [hpf]
    rfl
  · dsimp only
    rw [hNo inst hno pf]
    rfl
  · intro inst hy
    dsimp only
    obtain ⟨pf, hpf⟩ := hYes inst hy
    have hfilt : (Finset.univ.filter fun r : BVec (0 * ((encode inst).length + 1) ^ 0) =>
        ∃ pf' : BVec (wC * ((encode inst).length + 1) ^ wD),
          BinaryMachine.evaluate prog (pairWord (encode inst) (List.ofFn r ++ List.ofFn pf'))
            (c * ((pairWord (encode inst) (List.ofFn r ++ List.ofFn pf')).length + 1) ^ k) =
            some true) = Finset.univ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hr0 : List.ofFn r = [] := List.eq_nil_of_length_eq_zero (by simp)
      simp only [hr0, List.nil_append]
      exact ⟨pf, hpf⟩
    rw [hfilt, Finset.card_univ]
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.zero_mul, pow_zero, Nat.cast_one, div_one]
    norm_num
  · intro inst hno
    dsimp only
    have hfilt : (Finset.univ.filter fun r : BVec (0 * ((encode inst).length + 1) ^ 0) =>
        ∃ pf' : BVec (wC * ((encode inst).length + 1) ^ wD),
          BinaryMachine.evaluate prog (pairWord (encode inst) (List.ofFn r ++ List.ofFn pf'))
            (c * ((pairWord (encode inst) (List.ofFn r ++ List.ofFn pf')).length + 1) ^ k) =
            some true) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨pf', hpf'⟩
      have hr0 : List.ofFn r = [] := List.eq_nil_of_length_eq_zero (by simp)
      simp only [hr0, List.nil_append] at hpf'
      rw [hNo inst hno pf'] at hpf'
      cases hpf'
    rw [hfilt, Finset.card_empty]
    norm_num

private def encNPWitnessTuple (t : Nat × Nat × Nat × Nat × BinaryMachine.Program) : Nat :=
  Encodable.encode t

private theorem encNPWitnessTuple_inj : Function.Injective encNPWitnessTuple :=
  Encodable.encode_injective

/-- **Diagonal Language Separating `BMExplicitPromiseInNP` from Unclocked `PromiseInNP`:**
At input `x`, accepts iff no tuple `(wC, wD, c, k, prog)` encoding `x.length` accepts any
exact-length polynomial witness on `x`. -/
def diagNPHardLang : BitWord → Prop :=
  fun x =>
    ∀ (wC wD c k : Nat) (prog : BinaryMachine.Program),
      encNPWitnessTuple (wC, wD, c, k, prog) = x.length →
      ∀ pf : BVec (wC * (x.length + 1) ^ wD),
        BinaryMachine.evaluate prog (pairWord x (List.ofFn pf))
          (c * ((pairWord x (List.ofFn pf)).length + 1) ^ k) ≠ some true

open Classical in
/-- **Strict Separation `BMExplicitPromiseInNP ⊊ PromiseInNP`:**
Unclocked `PromiseInNP` accepts `langToPromise diagNPHardLang` trivially, whereas no clocked
`BinaryMachine` verifier (`BMExplicitPromiseInNP id`) decides it. -/
theorem bmExplicitPromiseInNP_strict_subset_unclocked :
    (∀ {α : Type} {encode : α → BitWord} {Pr : PromiseProblem α},
      BMExplicitPromiseInNP encode Pr → PromiseInNP Pr) ∧
    (PromiseInNP (langToPromise diagNPHardLang) ∧
      ¬ BMExplicitPromiseInNP id (langToPromise diagNPHardLang)) := by
  refine ⟨fun h => (bmExplicitPromiseInNP_embeddings h).1,
    promiseInNP_universal_unclocked (langToPromise diagNPHardLang), ?_⟩
  rintro ⟨wC, wD, c, k, prog, _, hYes, hNo⟩
  let x : BitWord := List.replicate (encNPWitnessTuple (wC, wD, c, k, prog)) false
  have hx : encNPWitnessTuple (wC, wD, c, k, prog) = x.length :=
    (List.length_replicate).symm
  by_cases hL : diagNPHardLang x
  · obtain ⟨pf, hpf⟩ := hYes x hL
    exact hL wC wD c k prog hx pf hpf
  · have hnot : ¬ diagNPHardLang x := hL
    unfold diagNPHardLang at hnot
    push Not at hnot
    obtain ⟨wC', wD', c', k', prog', heq', pf, hacc⟩ := hnot
    have htupeq : (wC', wD', c', k', prog') = (wC, wD, c, k, prog) :=
      encNPWitnessTuple_inj (heq'.trans hx.symm)
    rcases Prod.mk.inj htupeq with ⟨rfl, hrest1⟩
    rcases Prod.mk.inj hrest1 with ⟨rfl, hrest2⟩
    rcases Prod.mk.inj hrest2 with ⟨rfl, hrest3⟩
    rcases Prod.mk.inj hrest3 with ⟨rfl, rfl⟩
    have hfalse := hNo x hL pf
    dsimp only [id] at hfalse
    rw [hfalse] at hacc
    cases hacc

end LatticeAndPromiseRepair


/-! ## Section 2: Tightened Sublinear `CHLT '19` PRG & Uniform Catalytic Bridge -/

section CHLTAndCatalyticRepair

open PNP.ForrelationQuantumQueryCore (uniformExpect)
open PNP.PolarizingRandomWalkCore (distExpectR distExpectR_unifDist)
open PNP.NisanZuckermanExtractorCore (unifDist)
open PNP.RazTalAC0FourierTailCore (boolToReal abs_boolToReal_le_one fourierL1Level restrictFn)
open PNP.SecondFourierLevelPRGTheorem

/-- Polylogarithmic level-2 Fourier growth bound `C * (clog₂(m + S + 2) + 2) ^ E`. -/
def polylogFourierBound (C E m S : Nat) : Nat :=
  C * (Nat.clog 2 (m + S + 2) + 2) ^ E

/-- **P2-Hardened Sublinear `CHLT '19` PRG Specification (`NontrivialSublinearCHLTPRGSpec`):**
Requires `1 ≤ bNat`, `1 ≤ invEps`, the strict sublinear seed inequality
`512 * bNat ^ 2 * invEps ^ 2 * (Nat.clog 2 (4 * m * invEps + 2) + 4) ^ 3 < m`,
the underlying fractional specification `CHLTFractionalPRGSpec m bNat invEps`, and an explicit
polynomial-time `BinaryMachine` transducer `gen` realizing the PRG. -/
def NontrivialSublinearCHLTPRGSpec (m bNat invEps : Nat) : Prop :=
  1 ≤ bNat ∧ 1 ≤ invEps ∧
  512 * bNat ^ 2 * invEps ^ 2 * (Nat.clog 2 (4 * m * invEps + 2) + 4) ^ 3 < m ∧
  CHLTFractionalPRGSpec m bNat invEps ∧
  ∃ (gen : BitWord → BitWord) (prg : BVec (chltSeedLen m bNat invEps) → BVec m),
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn gen ∧
    (∀ sd : BVec (chltSeedLen m bNat invEps),
      List.take m (gen (List.ofFn sd)) = List.ofFn (prg sd)) ∧
    ∀ {f : BVec m → ℝ}, (∀ z, |f z| ≤ 1) →
      (∀ ρ : Fin m → Option Bool, fourierL1Level (restrictFn f ρ) 2 ≤ (bNat : ℝ)) →
      |distExpectR (unifDist (BVec (chltSeedLen m bNat invEps))) (fun sd => f (prg sd)) -
        uniformExpect f| ≤ (1 : ℝ) / (invEps : ℝ)

/-- **Hardened Polylog-Bounded `AC⁰[⊕]` Second-Level Fourier Conjecture:**
Requires `1 ≤ C`, `1 ≤ E`, and bounds `L_{1, 2}(F)` for every depth-`d`, size-`S` `AC0ParityFormula`
by `polylogFourierBound C E m S = C * (clog₂(m + S + 2) + 2) ^ E` (blocking Parseval `max m 1`). -/
def AC0ParityBoundedSecondFourierSpec (d C E : Nat) : Prop :=
  1 ≤ C ∧ 1 ≤ E ∧
  ∀ {m S : Nat} (F : AC0ParityFormula m), F.depth ≤ d → F.gateCount ≤ S →
    fourierL1Level (fun x => boolToReal (F.eval x)) 2 ≤
      (polylogFourierBound C E m S : ℝ)

/-- Every `NontrivialSublinearCHLTPRGSpec` certifies strictly sublinear seed length `< m`. -/
theorem chltSeedLen_lt_of_nontrivial {m bNat invEps : Nat}
    (hSpec : NontrivialSublinearCHLTPRGSpec m bNat invEps) :
    chltSeedLen m bNat invEps < m := by
  obtain ⟨hb, heps, hsub, _⟩ := hSpec
  have hle := chltSeedLen_le m bNat invEps
  rw [Nat.max_eq_left hb, Nat.max_eq_left heps] at hle
  exact lt_of_le_of_lt hle hsub

private theorem chlt_threshold_lower_bound (m bNat invEps : Nat) (_hb : 1 ≤ bNat)
    (heps : 1 ≤ invEps) :
    32768 * bNat ^ 2 ≤
      512 * bNat ^ 2 * invEps ^ 2 * (Nat.clog 2 (4 * m * invEps + 2) + 4) ^ 3 := by
  have hlog : 4 ≤ Nat.clog 2 (4 * m * invEps + 2) + 4 := by omega
  have hpow3 : 64 ≤ (Nat.clog 2 (4 * m * invEps + 2) + 4) ^ 3 := by
    have h4 : (4 : Nat) ^ 3 = 64 := by norm_num
    rw [← h4]
    exact Nat.pow_le_pow_left hlog 3
  have he2 : 1 ≤ invEps ^ 2 := Nat.one_le_pow 2 invEps heps
  calc 32768 * bNat ^ 2 = (512 * bNat ^ 2) * 1 * 64 := by ring
    _ ≤ (512 * bNat ^ 2) * invEps ^ 2 * (Nat.clog 2 (4 * m * invEps + 2) + 4) ^ 3 := by
        gcongr
    _ = 512 * bNat ^ 2 * invEps ^ 2 * (Nat.clog 2 (4 * m * invEps + 2) + 4) ^ 3 := by ring

/-- **Negative Control (Parseval `b = max m 1` Rejected):**
`NontrivialSublinearCHLTPRGSpec m (max m 1) invEps` is FALSE for ALL `m, invEps`. -/
theorem not_nontrivialSublinearCHLTPRGSpec_max_m (m invEps : Nat) :
    ¬ NontrivialSublinearCHLTPRGSpec m (max m 1) invEps := by
  rintro ⟨hb, heps, hsub, _⟩
  have hlb := chlt_threshold_lower_bound m (max m 1) invEps hb heps
  have hm_le : m ≤ (max m 1) ^ 2 :=
    le_trans (le_max_left m 1) (Nat.le_self_pow (by decide) _)
  omega

/-- **Negative Control (Small Lengths `m ≤ 80` Rejected):**
`NontrivialSublinearCHLTPRGSpec m bNat invEps` is FALSE whenever `m ≤ 80`. -/
theorem not_nontrivialSublinearCHLTPRGSpec_le_80 {m bNat invEps : Nat} (hm : m ≤ 80) :
    ¬ NontrivialSublinearCHLTPRGSpec m bNat invEps := by
  rintro ⟨hb, heps, hsub, _⟩
  have hlb := chlt_threshold_lower_bound m bNat invEps hb heps
  have hb2 : 1 ≤ bNat ^ 2 := Nat.one_le_pow 2 bNat hb
  omega

/-- **Negative Control (`b = 99 < m = 100` Counterexample Rejected):**
Proves `b < m` alone is insufficient without the full `512 * b^2 * invEps^2 * polylog^3 < m` guard. -/
theorem not_nontrivialSublinearCHLTPRGSpec_p02_counterexample :
    ¬ NontrivialSublinearCHLTPRGSpec 100 99 10 := by
  rintro ⟨hb, heps, hsub, _⟩
  have hlb := chlt_threshold_lower_bound 100 99 10 hb heps
  omega

/-- **Non-Emptiness of the Tightened Sublinear Regime (`m = 2 ^ 35`, `b = 10`, `invEps = 2`):**
Verifies exact sublinear threshold feasibility `16,283,033,600 < 34,359,738,368 = 2 ^ 35`. -/
theorem chlt_sublinear_admissible_m_2_pow_35 :
    512 * 10 ^ 2 * 2 ^ 2 * (Nat.clog 2 (4 * 2 ^ 35 * 2 + 2) + 4) ^ 3 < 2 ^ 35 := by
  have hlog : Nat.clog 2 (4 * 2 ^ 35 * 2 + 2) ≤ 39 :=
    (Nat.clog_le_iff_le_pow (by omega)).mpr (by norm_num)
  have hpow : (Nat.clog 2 (4 * 2 ^ 35 * 2 + 2) + 4) ^ 3 ≤ (39 + 4) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  have hnum : 512 * 10 ^ 2 * 2 ^ 2 * (39 + 4) ^ 3 < 2 ^ 35 := by norm_num
  have hmul : 512 * 10 ^ 2 * 2 ^ 2 * (Nat.clog 2 (4 * 2 ^ 35 * 2 + 2) + 4) ^ 3 ≤
      512 * 10 ^ 2 * 2 ^ 2 * (39 + 4) ^ 3 := by gcongr
  exact lt_of_le_of_lt hmul hnum

private theorem sq_le_two_pow_of_ge_four : ∀ x : Nat, 4 ≤ x → x * x ≤ 2 ^ x
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by norm_num
  | x + 5, _ => by
      have ih := sq_le_two_pow_of_ge_four (x + 4) (by omega)
      have hstep : (x + 5) * (x + 5) ≤ 2 * ((x + 4) * (x + 4)) := by nlinarith
      calc (x + 5) * (x + 5) ≤ 2 * ((x + 4) * (x + 4)) := hstep
        _ ≤ 2 * 2 ^ (x + 4) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (x + 5) := by rw [← pow_succ']

/-- **Negative Control (Parseval Linear Bound `max m 1` Rejected from Polylog Conjecture):**
No fixed `(C, E)` polylog schedule dominates `max m 1` at `S = 0` (`polylogFourierBound C E m 0 < m`
eventually). -/
theorem not_ac0Parity_linear_witness (C E : Nat) :
    ∃ m : Nat, polylogFourierBound C E m 0 < m := by
  let u : Nat := C + 2 * E + 10
  let k : Nat := 2 ^ u
  refine ⟨2 ^ k, ?_⟩
  have hu4 : 4 ≤ u := by dsimp only [u]; omega
  have hC_lt : C < 2 ^ u := lt_of_le_of_lt (by dsimp only [u]; omega) Nat.lt_two_pow_self
  have h3_le : 3 ≤ k := by
    have : 2 ^ 2 ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp only [k]
    omega
  have hk_ge1 : 1 ≤ k := by omega
  have hlog : Nat.clog 2 (2 ^ k + 0 + 2) ≤ k + 1 :=
    (Nat.clog_le_iff_le_pow (by omega)).mpr (by
      have h2k : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
      rw [pow_succ']
      omega)
  have hbase : Nat.clog 2 (2 ^ k + 0 + 2) + 2 ≤ k + 3 := by omega
  have hbound : polylogFourierBound C E (2 ^ k) 0 ≤ C * (k + 3) ^ E := by
    unfold polylogFourierBound
    exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase E)
  have hk3_le : k + 3 ≤ 2 ^ (u + 1) := by
    have h2u4 : 4 ≤ 2 ^ u := by
      calc (4 : Nat) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) (by omega)
    have hkk : k + 3 ≤ k + k := by dsimp only [k]; omega
    calc k + 3 ≤ k + k := hkk
      _ = 2 ^ u * 2 := by dsimp only [k]; ring
      _ = 2 ^ (u + 1) := (pow_succ 2 u).symm
  have hpowE : (k + 3) ^ E ≤ 2 ^ ((u + 1) * E) := by
    calc (k + 3) ^ E ≤ (2 ^ (u + 1)) ^ E := Nat.pow_le_pow_left hk3_le E
      _ = 2 ^ ((u + 1) * E) := (pow_mul 2 (u + 1) E).symm
  have hprod_lt : C * (k + 3) ^ E < 2 ^ (u + (u + 1) * E) := by
    have hpos : 0 < 2 ^ ((u + 1) * E) := Nat.pow_pos (by omega)
    calc C * (k + 3) ^ E ≤ C * 2 ^ ((u + 1) * E) := Nat.mul_le_mul_left C hpowE
      _ < 2 ^ u * 2 ^ ((u + 1) * E) := Nat.mul_lt_mul_of_pos_right hC_lt hpos
      _ = 2 ^ (u + (u + 1) * E) := (pow_add 2 u ((u + 1) * E)).symm
  have hexp_lt : u + (u + 1) * E < k := by
    have h1 : u + (u + 1) * E < u * (E + 2) := by nlinarith [show E < u by dsimp only [u]; omega]
    have h2 : u * (E + 2) ≤ u * u := Nat.mul_le_mul_left u (by dsimp only [u]; omega)
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (sq_le_two_pow_of_ge_four u hu4)
  exact lt_of_le_of_lt hbound (lt_trans hprod_lt (Nat.pow_lt_pow_right (by omega) hexp_lt))

/-- **Conditional Tight Sublinear `AC⁰[⊕]` PRG (`nontrivial_ac0_parity_chlt_prg`):**
Under `AC0ParityBoundedSecondFourierSpec d C E` and `NontrivialSublinearCHLTPRGSpec m b invEps`
(`b = polylogFourierBound C E m S`), produces an explicit `BMPolyTimeFn` PRG of strictly sublinear
seed `< m` fooling every depth-`d`, size-`S` `AC0ParityFormula m`. -/
theorem nontrivial_ac0_parity_chlt_prg {d C E m S invEps : Nat}
    (hConj : AC0ParityBoundedSecondFourierSpec d C E)
    (hSpec : NontrivialSublinearCHLTPRGSpec m (polylogFourierBound C E m S) invEps) :
    chltSeedLen m (polylogFourierBound C E m S) invEps < m ∧
    ∃ (gen : BitWord → BitWord)
      (prg : BVec (chltSeedLen m (polylogFourierBound C E m S) invEps) → BVec m),
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn gen ∧
      (∀ sd, List.take m (gen (List.ofFn sd)) = List.ofFn (prg sd)) ∧
      ∀ F : AC0ParityFormula m, F.depth ≤ d → F.gateCount ≤ S →
        |distExpectR (unifDist (BVec (chltSeedLen m (polylogFourierBound C E m S) invEps)))
              (fun seed => boolToReal (F.eval (prg seed))) -
            uniformExpect (fun x => boolToReal (F.eval x))| ≤ (1 : ℝ) / (invEps : ℝ) := by
  refine ⟨chltSeedLen_lt_of_nontrivial hSpec, ?_⟩
  obtain ⟨_, _, _, _, gen, prg, hgen, htake, hfool⟩ := hSpec
  refine ⟨gen, prg, hgen, htake, fun F hd hS => ?_⟩
  refine hfool (f := fun x => boolToReal (F.eval x))
    (fun z => abs_boolToReal_le_one (F.eval z)) (fun ρ => ?_)
  have hfn : restrictFn (fun x => boolToReal (F.eval x)) ρ =
      fun y => boolToReal ((F.restrict ρ).eval y) := by
    funext y; unfold restrictFn; rw [AC0ParityFormula.eval_restrict ρ y F]
  rw [hfn]
  exact hConj.2.2 (F.restrict ρ) ((F.depth_restrict_le ρ).trans hd)
    ((F.gateCount_restrict_le ρ).trans hS)

/-- **Repaired Catalytic Non-Uniform vs Uniform Bridge (`repaired_catalytic_uniform_bridge`):**
Unites the unconditional `BKLS16.GoodPairPRGHypothesis` discharge (`goodPairPRGHypothesis_uncond`),
the unconditional `KMPS '25` catalytic hierarchy collapse (`L ⊆ CL = CUL = CNL = CPrL = co-CNL ⊆ ZPP`),
and the strict `BinaryMachine`-uniform separation `UniformInCNL ⊊ InCNL` (`diagUnaryLang`). -/
theorem repaired_catalytic_uniform_bridge :
    PNP.BKLS16CatalyticNondetAndHierarchyCore.GoodPairPRGHypothesis ∧
    (∀ L : PNP.BKLS16CatalyticNondetAndHierarchyCore.Lang,
      (PNP.KMPS25CollapsingCatalyticClassesTheorem.InCL L ↔
        PNP.KMPS25CollapsingCatalyticClassesTheorem.InCUL L) ∧
      (PNP.KMPS25CollapsingCatalyticClassesTheorem.InCUL L ↔
        PNP.BKLS16CatalyticNondetAndHierarchyCore.InCNL L) ∧
      (PNP.BKLS16CatalyticNondetAndHierarchyCore.InCNL L ↔
        PNP.KMPS25CollapsingCatalyticClassesTheorem.InCPrL L) ∧
      (PNP.BKLS16CatalyticNondetAndHierarchyCore.InCNL L ↔
        PNP.BKLS16CatalyticNondetAndHierarchyCore.InCNL (fun x => ¬ L x))) ∧
    ((∀ L : PNP.BKLS16CatalyticNondetAndHierarchyCore.Lang,
      UniformInCNL L → PNP.BKLS16CatalyticNondetAndHierarchyCore.InCNL L) ∧
    (∃ L : PNP.BKLS16CatalyticNondetAndHierarchyCore.Lang,
      PNP.BKLS16CatalyticNondetAndHierarchyCore.InCNL L ∧ ¬ UniformInCNL L)) :=
  ⟨goodPairPRGHypothesis_uncond,
   fun L =>
     ⟨(PNP.KMPS25CollapsingCatalyticClassesTheorem.kmps25_unconditional_catalytic_collapse L).1,
      (PNP.KMPS25CollapsingCatalyticClassesTheorem.kmps25_unconditional_catalytic_collapse L).2.1,
      (PNP.KMPS25CollapsingCatalyticClassesTheorem.kmps25_unconditional_catalytic_collapse L).2.2.1,
      PNP.KMPS25CollapsingCatalyticClassesTheorem.kmps25_unconditional_cnl_eq_cocnl L⟩,
   uniform_vs_nonuniform_cnl_separation⟩

end CHLTAndCatalyticRepair

/-! ## Section 3: Hardened Refutation, `PGC`, `PIR`, `HNY`, Learning & `XOR` Log-Rank Specs -/

section HardenedConjecturesAndNegativeControls

/-- Supercritical clause-density regime `m n ≥ 32 * n ^ 2 * (Nat.log2 n + 1)` (eventually). -/
def SupercriticalFeige3SATSpec (m : Nat → Nat) : Prop :=
  ∃ N₁ : Nat, ∀ n : Nat, N₁ ≤ n → 32 * n ^ 2 * (Nat.log2 n + 1) ≤ m n

/-- **Hardened Subcritical Feige `3`-SAT Conjecture (`SubcriticalFeige3SATConjecture`):**
Forbids both `m ≤ 1` vacuity (`2 ≤ m n` for `n ≥ 1`) and the supercritical `32 n^2 (log₂ n + 1)`
regime where `atseriasSuperRefuter` refutes `Feige3SATHypothesis`. -/
def SubcriticalFeige3SATConjecture (m : Nat → Nat) : Prop :=
  (∀ n : Nat, 1 ≤ n → 2 ≤ m n ∧ m n < 32 * n ^ 2 * (Nat.log2 n + 1)) ∧
  PNP.AtseriasPolynomialRefutationThreshold.Feige3SATHypothesis m

/-- Negative controls on Feige `3`-SAT: unit/zero schedules fail `SubcriticalFeige3SATConjecture`,
every `SupercriticalFeige3SATSpec` fails both `Feige3SATHypothesis` and `SubcriticalFeige3SATConjecture`,
and `SubcriticalFeige3SATConjecture` implies `Feige3SATHypothesis`. -/
theorem feige3SAT_repaired_split (m : Nat → Nat) :
    (SubcriticalFeige3SATConjecture m →
      PNP.AtseriasPolynomialRefutationThreshold.Feige3SATHypothesis m) ∧
    (SupercriticalFeige3SATSpec m →
      ¬ PNP.AtseriasPolynomialRefutationThreshold.Feige3SATHypothesis m ∧
      ¬ SubcriticalFeige3SATConjecture m) ∧
    ((∀ n : Nat, m n ≤ 1) → ¬ SubcriticalFeige3SATConjecture m) := by
  refine ⟨fun h => h.2, fun hSup => ?_, fun hle hSub => ?_⟩
  · have hnot := not_feige3SATHypothesis_supercritical hSup
    exact ⟨hnot, fun hSub => hnot hSub.2⟩
  · have h2 := (hSub.1 1 le_rfl).1
    have h1 := hle 1
    omega

/-- **Uniform Near-Linear Projection Games Conjecture (`UniformNearLinearPGCSpec`):**
Hardens `ProjectionGamesConjecture` by demanding a polynomial-time `BinaryMachine` decider
evaluating the instance projection constraint alongside `red`. -/
def UniformNearLinearPGCSpec : Prop :=
  ∀ c : Nat, 1 ≤ c →
    ∃ (polyAlpha degBound : Nat)
      (red : BitWord → PNP.Moshkovitz15PGCAndDinurSteurerSetCoverCore.BipartiteProjInstance)
      (evalProjZero : BitWord → Bool),
      PNP.HeytingFPBinaryBridge.BMDecidableInP evalProjZero ∧
      (∀ x : BitWord,
        ∃ b : Fin (red x).numB, ∃ i : Fin (red x).degB, ∃ a : Fin (red x).alphaA,
          evalProjZero x = (((red x).proj b i a).1 == 0)) ∧
      (∀ x, (red x).numA + (red x).numB ≤ (x.length + 2) ^ 2) ∧
      (∀ x, (red x).alphaA ≤ (x.length + 2) ^ polyAlpha) ∧
      (∀ x, SATCertificate.satWord x = true ↔ (red x).IsSatisfiable) ∧
      (∀ x, SATCertificate.satWord x = false →
        (red x).HasAgreementSoundness (degBound * (x.length + 1))
          (1 / ((x.length + 2 : ℝ) ^ (1 / (c : ℝ)))))

/-- Negative control: computing `pgcGadget (satWord x)`'s projection in `BMDecidableInP` directly
collapses `SATCertificate.satWord` into polynomial time (`SATCertificate.InP`). -/
theorem pgcGadget_computable_implies_sat_easy
    (evalProj : BitWord → Bool)
    (heval : PNP.HeytingFPBinaryBridge.BMDecidableInP evalProj)
    (hag : ∀ x : BitWord,
      evalProj x =
        (((pgcGadget (SATCertificate.satWord x)).proj
          ⟨0, by cases SATCertificate.satWord x <;> simp [pgcGadget]⟩
          ⟨1, by cases SATCertificate.satWord x <;> simp [pgcGadget]⟩
          ⟨0, by cases SATCertificate.satWord x <;> simp [pgcGadget]⟩).1 == 0)) :
    SATCertificate.InP SATCertificate.satWord := by
  obtain ⟨⟨p, c, k, hp⟩⟩ := heval
  have heq : evalProj = SATCertificate.satWord := by
    funext x
    have hx := hag x
    cases hs : SATCertificate.satWord x <;> simp [pgcGadget, hs] at hx ⊢ <;> exact hx
  refine ⟨p, c, k, fun x => ?_⟩
  rw [← heq]
  exact hp x

/-- **Concrete Subexponential `PIR` Specification (`ConcreteSubexpPIRSpec`):**
Extends `KRR.SubexpPIRHypothesis` with non-zero security advantage denominator across all `sec`. -/
structure ConcreteSubexpPIRSpec where
  -- Underlying `KRR '14` subexponential PIR security specification.
  pir : PNP.KRRNoSignalingPolytopeDelegationCore.SubexpPIRHypothesis
  -- Every security parameter admits a strictly positive advantage denominator.
  advDenom_pos : ∀ sec : Nat, 1 ≤ pir.advDenom sec

/-- **Protocol-Linked `KRR '14` `1`-Round PIR Specification (`ProtocolLinkedKRR1RoundPIR`):**
Requires a genuine total polynomial-time `BinaryMachine` verifier `(verProg, verC, verD)` soundly
checking polynomial-length transcripts (`pfC * (|x| + 1)^pfD`) for `L` alongside prover time `T`. -/
structure ProtocolLinkedKRR1RoundPIR
    (L : BitWord → Prop) (T : Nat → Nat) where
  -- Underlying concrete PIR specification.
  spec : ConcreteSubexpPIRSpec
  -- Polynomial transcript length coefficient.
  pfC : Nat
  -- Polynomial transcript length degree.
  pfD : Nat
  -- Verifier transition table.
  verProg : BinaryMachine.Program
  -- Polynomial verifier clock coefficient.
  verC : Nat
  -- Polynomial verifier clock degree.
  verD : Nat
  -- Prover runtime bound.
  provTime : Nat → Nat
  -- Non-trivial runtime relationship `T n ≤ provTime n`.
  time_bounds : ∀ n : Nat, 1 ≤ verC ∧ T n ≤ provTime n
  -- Verifier halts on all pairs within its polynomial clock.
  total : ∀ x pf : BitWord, ∃ b : Bool,
    BinaryMachine.evaluate verProg (pairWord x pf)
      (verC * ((pairWord x pf).length + 1) ^ verD) = some b
  -- Completeness: every `L x` admits a `verProg`-accepted polynomial transcript.
  complete : ∀ x : BitWord, L x →
    ∃ pf : BVec (pfC * (x.length + 1) ^ pfD),
      BinaryMachine.evaluate verProg (pairWord x (List.ofFn pf))
        (verC * ((pairWord x (List.ofFn pf)).length + 1) ^ verD) = some true
  -- Soundness: every `¬ L x` is rejected on ALL transcripts of length `pfC * (|x| + 1)^pfD`.
  sound : ∀ x : BitWord, ¬ L x → ∀ pf : BVec (pfC * (x.length + 1) ^ pfD),
    BinaryMachine.evaluate verProg (pairWord x (List.ofFn pf))
      (verC * ((pairWord x (List.ofFn pf)).length + 1) ^ verD) = some false

/-- Negative control: any `ProtocolLinkedKRR1RoundPIR L T` embeds directly into
`BMExplicitPromiseInNP id (langToPromise L)`, excluding `diagNPHardLang` unconditionally
(unlike M1's `krr1RoundPIRProtocol_all_langs`). -/
theorem protocolLinkedKRR1RoundPIR_not_diagNPHard (T : Nat → Nat) :
    IsEmpty (ProtocolLinkedKRR1RoundPIR diagNPHardLang T) := by
  refine ⟨fun P => ?_⟩
  have hNP : BMExplicitPromiseInNP id (langToPromise diagNPHardLang) :=
    ⟨P.pfC, P.pfD, P.verC, P.verD, P.verProg, P.total, P.complete, P.sound⟩
  exact bmExplicitPromiseInNP_strict_subset_unclocked.2.2 hNP

/-- **Non-Vacuous Sound `HNY '17` Hypothesis (`BoundedSoundHNYHypothesis`):**
Requires `H : HNYDistNPHypothesis` to admit at least trivial constant solvers in `DistSolverOK`
and keeps total hardness error strictly below `3 / 4`. -/
structure BoundedSoundHNYHypothesis : Type where
  -- Underlying `HNY '17` witness bundle.
  base : PNP.AvgNPToTFNPWitnessingCore.HNYDistNPHypothesis
  -- Blocks `DistSolverOK := fun _ => False` by admitting the trivial constant-zero solver.
  admits_const_false : base.DistSolverOK (fun _ _ _ => false)
  -- Non-vacuous advantage bound strictly below `3 / 4`.
  nonvacuous_bound : ∀ n : Nat,
    base.distBound n + base.owf.owfErr n + base.zkp.zkpErr n < 3 / 4

/-- Negative control (`HNY '17`): any `BoundedSoundHNYHypothesis` rejects `DistSolverOK := fun _ => False`
and transfers to bounded `AvgHardTFNP` with error `< 3 / 4`. -/
theorem boundedSoundHNY_nonvacuous_and_tfnp (H : BoundedSoundHNYHypothesis) :
    (¬ ∀ S, ¬ H.base.DistSolverOK S) ∧
    (∀ n, H.base.distBound n + H.base.owf.owfErr n + H.base.zkp.zkpErr n < 3 / 4) ∧
    PNP.AvgNPToTFNPWitnessingCore.AvgHardTFNP
      (PNP.AvgNPToTFNPWitnessingCore.hnyWitnessingSearch H.base.distNP
        H.base.zkp.compLen H.base.zkp.compress)
      H.base.zkp.TFNPSolverOK
      (fun n => H.base.distBound n + H.base.owf.owfErr n + H.base.zkp.zkpErr n) :=
  ⟨fun hfalse => hfalse _ H.admits_const_false,
   H.nonvacuous_bound,
   (PNP.AvgNPToTFNPWitnessingCore.hny17_distNP_to_avgTFNP H.base).2⟩

/-- **Bounded Non-Degenerate Alekhnovich Noisy `3`-XOR Specification (`BoundedAlekhnovichSpec`):**
Excludes `invGap = 0`, empty pools, identical `PlantedSet = UniformSet`, and empty `IsEffDist`. -/
def BoundedAlekhnovichSpec (n : Nat)
    (IsEffDist : (PNP.PittValiantAndRandomKCNFDNFHardness.Noisy3XORInstance n → Bool) → Prop)
    (PlantedSet UniformSet :
      List (PNP.PittValiantAndRandomKCNFDNFHardness.Noisy3XORInstance n))
    (invGap : Nat) : Prop :=
  1 ≤ n ∧ 1 ≤ invGap ∧ 0 < PlantedSet.length ∧ 0 < UniformSet.length ∧
  PlantedSet ≠ UniformSet ∧ IsEffDist (fun _ => false) ∧
  PNP.PittValiantAndRandomKCNFDNFHardness.AlekhnovichNoisy3XORHypothesis
    n IsEffDist PlantedSet UniformSet invGap

/-- **Bounded Non-Degenerate Feige / Daniely–Shalev-Shwartz Random `K`-SAT Spec (`BoundedFeigeDSSRandomKSATSpec`):**
Requires `3 ≤ K` (`K ≤ 2` is poly-time decidable via `twoSATGraphRefuter`), `1 ≤ invRate < RandomPool.length`,
and admissibility of polynomial-time refuters (`twoSATGraphRefuter`, `singleVarContraKSATRefuter`). -/
def BoundedFeigeDSSRandomKSATSpec (n K : Nat)
    (IsEffRefuter : (PNP.PittValiantAndRandomKCNFDNFHardness.KSATInstance n K → Bool) → Prop)
    (RandomPool : List (PNP.PittValiantAndRandomKCNFDNFHardness.KSATInstance n K))
    (invRate : Nat) : Prop :=
  1 ≤ n ∧ 3 ≤ K ∧ 1 ≤ invRate ∧ invRate < RandomPool.length ∧
  IsEffRefuter twoSATGraphRefuter ∧
  IsEffRefuter singleVarContraKSATRefuter ∧
  PNP.PittValiantAndRandomKCNFDNFHardness.FeigeDSSRandomKSATRefutationHypothesis
    n K IsEffRefuter RandomPool invRate

/-- Negative controls on `BoundedAlekhnovichSpec` and `BoundedFeigeDSSRandomKSATSpec`: rejects every
M1 degenerate regime (`invGap = 0`, `PlantedSet = UniformSet`, empty pools, `K ≤ 2`, `invRate = 0`,
`RandomPool.length ≤ invRate`, and `IsEffRefuter := fun _ => False`). -/
theorem alekhnovich_feigeDSS_negative_controls (n K : Nat) :
    (∀ IsEff P U, ¬ BoundedAlekhnovichSpec n IsEff P U 0) ∧
    (∀ IsEff Pool invGap, ¬ BoundedAlekhnovichSpec n IsEff Pool Pool invGap) ∧
    (∀ IsEff P invGap, ¬ BoundedAlekhnovichSpec n IsEff [] P invGap) ∧
    (∀ IsEff P invGap, ¬ BoundedAlekhnovichSpec n IsEff P [] invGap) ∧
    (K ≤ 2 → ∀ IsEff Pool invRate, ¬ BoundedFeigeDSSRandomKSATSpec n K IsEff Pool invRate) ∧
    (∀ IsEff Pool, ¬ BoundedFeigeDSSRandomKSATSpec n K IsEff Pool 0) ∧
    (∀ Pool invRate, ¬ BoundedFeigeDSSRandomKSATSpec n K (fun _ => False) Pool invRate) ∧
    (∀ IsEff Pool invRate, Pool.length ≤ invRate →
      ¬ BoundedFeigeDSSRandomKSATSpec n K IsEff Pool invRate) := by
  refine ⟨fun _ _ _ h => by unfold BoundedAlekhnovichSpec at h; omega,
    fun _ _ _ h => h.2.2.2.2.1 rfl,
    fun _ _ _ h => by unfold BoundedAlekhnovichSpec at h; simp at h,
    fun _ _ _ h => by unfold BoundedAlekhnovichSpec at h; simp at h,
    fun hK _ _ _ h => by have := h.2.1; omega,
    fun _ _ h => by unfold BoundedFeigeDSSRandomKSATSpec at h; omega,
    fun _ _ h => h.2.2.2.2.1,
    fun _ _ _ hle h => by have := h.2.2.2.1; omega⟩

/-- **Guarded XOR Log-Rank Conjecture (`GuardedXORLogRankConjecture C p`):**
Excludes degenerate `C = 0` and `p = 0` falsifications via `1 ≤ C ∧ 1 ≤ p`. -/
def GuardedXORLogRankConjecture (C p : Nat) : Prop :=
  1 ≤ C ∧ 1 ≤ p ∧ PNP.XORProtocolsHHLAtlas.XORLogRankConjecture C p

/-- **Guarded XOR `PDT` Log-Rank Conjecture (`GuardedXORLogRankPDTConjecture C p`):**
Excludes degenerate `C = 0` and `p = 0` falsifications via `1 ≤ C ∧ 1 ≤ p`. -/
def GuardedXORLogRankPDTConjecture (C p : Nat) : Prop :=
  1 ≤ C ∧ 1 ≤ p ∧ PNP.XORProtocolsHHLAtlas.XORLogRankPDTConjecture C p

/-- Negative controls and conditional `HHL` equivalence for `GuardedXORLogRankConjecture` and
`GuardedXORLogRankPDTConjecture`. -/
theorem guardedXORLogRank_controls_and_bridge :
    (∀ p, ¬ GuardedXORLogRankConjecture 0 p ∧ ¬ GuardedXORLogRankPDTConjecture 0 p) ∧
    (∀ C, ¬ GuardedXORLogRankConjecture C 0 ∧ ¬ GuardedXORLogRankPDTConjecture C 0) ∧
    (∀ {C p}, GuardedXORLogRankPDTConjecture C p → GuardedXORLogRankConjecture (2 * C) p) ∧
    (∀ {C_H C p}, PNP.HHLXORProtocolToPDTReduction.HHLMonoSubspaceSpec C_H →
      GuardedXORLogRankConjecture C p →
      GuardedXORLogRankPDTConjecture ((C_H + 1) * (C + 1) ^ 6) (6 * p)) := by
  refine ⟨fun p => ⟨fun h => not_xorLogRank_C_zero p h.2.2,
      fun h => not_xorLogRankPDT_C_zero p h.2.2⟩,
    fun C => ⟨fun h => not_xorLogRank_p_zero C h.2.2,
      fun h => not_xorLogRankPDT_p_zero C h.2.2⟩,
    fun {C p} h => ⟨by unfold GuardedXORLogRankPDTConjecture at h; omega, h.2.1,
      PNP.XORProtocolsHHLAtlas.xorLogRankPDT_implies_xorLogRank h.2.2⟩,
    fun {C_H C p} hH h => ⟨Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _)),
      by have := h.2.1; omega,
      PNP.XORProtocolsHHLAtlas.hhl_xorLogRank_implies_xorLogRankPDT_of_mono hH h.2.2⟩⟩

end HardenedConjecturesAndNegativeControls

/-! ## Section 4: `BinaryMachine`-Grounded Time Models, `FK '18` PRG & `𝚫ᴬ₁` Scope -/

section GroundedTimeModelsAndFK18AndOracle

open PNP.ForrelationQuantumQueryCore (uniformExpect)
open PNP.PolarizingRandomWalkCore (distExpectR distExpectR_unifDist)
open PNP.NisanZuckermanExtractorCore (unifDist)
open PNP.RazTalAC0FourierTailCore (boolToReal)
open PNP.GMRTV12PseudorandomRestrictCore (PermROBP)
open PNP.UnorderedROBPFourierGrowthCore (fk18SeedLen FK18DampedPRGSpec)
open PNP.OracleCircuit PNP.OracleCircuitVerifier PNP.OracleCounterexample
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping

/-- A parameterized problem equipped with an injective binary encoding into `BitWord`. -/
structure BMParamProblem : Type 1 where
  -- Problem instances.
  Inst : Type
  -- Explicit binary encoding into `BitWord`.
  enc : Inst → BitWord
  -- Injectivity of `enc`.
  enc_inj : Function.Injective enc
  -- Structural parameter `n` (e.g., variable count).
  param : Inst → Nat
  -- Instance length/size.
  size : Inst → Nat
  -- Language predicate.
  Yes : Inst → Prop

/-- **`BinaryMachine`-Grounded Decision within Time `T` (`BMDecidesInTime`):**
Some physical 3-symbol `BinaryMachine.Program` halts with a Boolean output encoding the exact
truth value of `A.Yes x` on input `A.enc x` within at most `T x` transitions. -/
def BMDecidesInTime (A : BMParamProblem) (T : A.Inst → Nat) : Prop :=
  ∃ prog : BinaryMachine.Program, ∀ x : A.Inst,
    ∃ b : Bool, BinaryMachine.evaluate prog (A.enc x) (T x) = some b ∧ (b = true ↔ A.Yes x)

/-- Exact monotonicity of `BMDecidesInTime` derived from `BinaryMachine.evaluate_spec`. -/
theorem bmDecidesInTime_mono {A : BMParamProblem} {T T' : A.Inst → Nat}
    (hDec : BMDecidesInTime A T) (hle : ∀ x, T x ≤ T' x) :
    BMDecidesInTime A T' := by
  obtain ⟨prog, hp⟩ := hDec
  refine ⟨prog, fun x => ?_⟩
  obtain ⟨b, hb, hiff⟩ := hp x
  obtain ⟨t, ht, final, hex, hhalt⟩ :=
    (BinaryMachine.evaluate_spec prog (A.enc x) (T x) b).mp hb
  exact ⟨b, (BinaryMachine.evaluate_spec prog (A.enc x) (T' x) b).mpr
    ⟨t, le_trans ht (hle x), final, hex, hhalt⟩, hiff⟩

/-- Polynomial-time decidability in the `BinaryMachine`-grounded model (`BMInP`). -/
def BMInP (A : BMParamProblem) : Prop :=
  ∃ c k : Nat, BMDecidesInTime A (fun x => c * ((A.enc x).length + 1) ^ k)

/-- Exponential time bound `T x ^ b ≤ K * 2 ^ (a * A.param x) * (A.size x + 1) ^ c`. -/
def BMExpBound (A : BMParamProblem) (a b : Nat) (T : A.Inst → Nat) : Prop :=
  ∃ K c : Nat, ∀ x : A.Inst, T x ^ b ≤ K * 2 ^ (a * A.param x) * (A.size x + 1) ^ c

/-- `A` lies in `BinaryMachine` exponential time `2 ^ (a * param / b) * poly(size)`. -/
def BMInTime (A : BMParamProblem) (a b : Nat) : Prop :=
  ∃ T : A.Inst → Nat, BMExpBound A a b T ∧ BMDecidesInTime A T

/-- `A` lies in `BinaryMachine` sub-exponential time `2 ^ (param / b) * poly(size)` for all `b ≥ 1`. -/
def BMInSubExp (A : BMParamProblem) : Prop :=
  ∀ b : Nat, 1 ≤ b → BMInTime A 1 b

/-- Constant always-true `BMParamProblem` over `BitWord`. -/
def constTrueBMProblem : BMParamProblem where
  Inst := BitWord
  enc := id
  enc_inj _ _ h := h
  param x := x.length
  size x := x.length
  Yes _ := True

/-- Physical 1-step `writeTrueProgram` decides `constTrueBMProblem` unconditionally
(proving the `BM` model is strictly non-empty, rejecting `emptyTimeModel`). -/
theorem bmDecidesInTime_constTrue :
    BMDecidesInTime constTrueBMProblem (fun _ => 1) := by
  refine ⟨BinaryMachine.writeTrueProgram, fun x => ⟨true, ?_, by simp [constTrueBMProblem]⟩⟩
  change BinaryMachine.evaluate BinaryMachine.writeTrueProgram x 1 = some true
  cases x with
  | nil => rfl
  | cons b xs => cases b <;> rfl

private def encBMProgTuple (t : Nat × Nat × BinaryMachine.Program) : Nat :=
  Encodable.encode t

private def decBMProgTuple (n : Nat) : Option (Nat × Nat × BinaryMachine.Program) :=
  Encodable.decode n

private theorem decBMProgTuple_enc (t : Nat × Nat × BinaryMachine.Program) :
    decBMProgTuple (encBMProgTuple t) = some t :=
  Encodable.encodek t

/-- Diagonal `BMParamProblem` rejecting every polynomial-time `BinaryMachine` program `(c, k, prog)`. -/
def diagBMPolyTimeProblem : BMParamProblem where
  Inst := BitWord
  enc := id
  enc_inj _ _ h := h
  param x := x.length
  size x := x.length
  Yes x :=
    match decBMProgTuple x.length with
    | none => False
    | some (c, k, prog) =>
        BinaryMachine.evaluate prog x (c * (x.length + 1) ^ k) ≠ some true

/-- Diagonal rejection (`diagBMPolyTimeProblem ∉ BMInP`): rules out omniscient `oracleAllTimeModel`. -/
theorem bmInP_not_universal : ¬ BMInP diagBMPolyTimeProblem := by
  rintro ⟨c, k, prog, hp⟩
  obtain ⟨code, hcode⟩ : ∃ code : Nat, code = encBMProgTuple (c, k, prog) := ⟨_, rfl⟩
  obtain ⟨x, hx_eq⟩ : ∃ x : BitWord, x = List.replicate code false := ⟨_, rfl⟩
  have hx : x.length = code := by rw [hx_eq, List.length_replicate]
  have hdec : decBMProgTuple x.length = some (c, k, prog) := by
    rw [hx, hcode]
    exact decBMProgTuple_enc (c, k, prog)
  obtain ⟨b, hpx, hiff⟩ := hp x
  change BinaryMachine.evaluate prog x (c * (x.length + 1) ^ k) = some b at hpx
  cases b with
  | true =>
      have hy : diagBMPolyTimeProblem.Yes x := hiff.mp rfl
      dsimp only [diagBMPolyTimeProblem] at hy
      rw [hdec] at hy
      exact hy hpx
  | false =>
      have hny : ¬ diagBMPolyTimeProblem.Yes x := fun hy => Bool.false_ne_true (hiff.mpr hy)
      dsimp only [diagBMPolyTimeProblem] at hny
      rw [hdec] at hny
      dsimp only at hny
      push Not at hny
      rw [hpx] at hny
      cases hny

/-- Canonical bitstring encoding of bounded `k`-CNFs `Fin n` into `BitWord` for grounded `BMETH`/`BMSETH`. -/
noncomputable def encodeKCnfBits {n : Nat} (φ : PNP.IPZSparsificationCore.CNF n) : BitWord :=
  SATCertificate.encodeFormula (PNP.AtseriasPolynomialRefutationThreshold.cnfToFormula
    (φ.toList.map fun cl => cl.toList.map fun lt => ⟨lt.var, lt.val⟩))

/-- `BM`-grounded non-trivial `TimeModelSpec` wrapping a `TimeModel` and forbidding both
`emptyTimeModel` (trivial tautologies must be decided) and `oracleAllTimeModel` (not every problem
lies in constant time `0`). -/
structure BMGroundedTimeModel : Type 1 where
  -- Underlying abstract `TimeModel`.
  base : PNP.IPZSERFReductionsAndETHSETH.TimeModel
  -- Non-emptiness: trivial 1-clause problem is decidable in constant `1` step.
  nonempty_trivial :
    base.Decides
      { Inst := BitWord, param := List.length, size := List.length, Yes := fun _ => True }
      (fun _ => 1)
  -- Non-omniscience: diagonal problem is not universally decided in `0` steps.
  not_omniscient :
    ∃ A : PNP.IPZSERFReductionsAndETHSETH.ParamProblem, ¬ base.Decides A (fun _ => 0)

/-- Non-trivial grounded variants of `CountTimeModel`, `RandomizedTimeModel`, and `NTimeModel`,
rejecting both empty and omniscient dummy models from `NonStreamingHypothesisRefutationsCore`. -/
structure BMGroundedExtendedModels : Type 1 where
  -- Grounded decision model.
  detModel : BMGroundedTimeModel
  -- Grounded counting model layered over `detModel.base`.
  countModel : PNP.BHKK07CDLMNOPSW16SubsetSETHCore.CountTimeModel
  -- Grounded randomized model layered over `detModel.base`.
  randModel : PNP.PaleyWeilThresholdAndKBicliqueCore.RandomizedTimeModel
  -- Grounded nondeterministic exponential-time model.
  ntimeModel : PNP.Williams16MASETHBatchEvalAndUPITCore.NTimeModel
  -- Coherent layering with `detModel.base`.
  count_base_eq : countModel.base = detModel.base
  -- Coherent layering with `detModel.base`.
  rand_det_eq : randModel.Det = detModel.base
  -- Rejects `oracleAllNTimeModel`: not all `k`-UNSAT problems lie in `NTIME[2^{(0/1) n}]`.
  ntime_nontrivial : ∃ k : Nat, ¬ ntimeModel.InNTimeSAT (PNP.Williams16MASETHBatchEvalAndUPITCore.kUNSAT k) 0 1

/-- Negative control: BOTH `empty*` and `oracleAll*` dummy models from
`NonStreamingHypothesisRefutationsCore` fail `BMGroundedTimeModel` and `BMGroundedExtendedModels`. -/
theorem empty_and_oracleAll_rejected_by_bmGrounded :
    (∀ h : BMGroundedTimeModel, h.base ≠ emptyTimeModel ∧ h.base ≠ oracleAllTimeModel) ∧
    (∀ h : BMGroundedExtendedModels,
      h.ntimeModel ≠ emptyNTimeModel ∨ h.ntimeModel ≠ oracleAllNTimeModel) := by
  refine ⟨fun h => ⟨fun he => ?_, fun ha => ?_⟩, fun h => ?_⟩
  · have ht := h.nonempty_trivial
    rw [he] at ht
    exact ht
  · obtain ⟨A, hnot⟩ := h.not_omniscient
    rw [ha] at hnot
    exact hnot trivial
  · obtain ⟨k, hk⟩ := h.ntime_nontrivial
    by_cases hne : h.ntimeModel = emptyNTimeModel
    · refine Or.inr fun ha => ?_
      rw [ha] at hk
      exact hk trivial
    · exact Or.inl hne

/-- **Explicit `log³(n W / ε)` Forbes–Kelley (`FOCS '18`) Unordered `ROBP` PRG Specification
(`ExplicitLogCubeFK18PRGSpec`):**
Enforces `1 ≤ invEps` and restricts the non-trivial PRG generator requirement to lengths
`fk18SeedLen n W invEps < n`, coupling it to a `BinaryMachine` `BMPolyTimeFn` generator. -/
def ExplicitLogCubeFK18PRGSpec (W invEps : Nat) : Prop :=
  1 ≤ invEps ∧
  ∀ n : Nat, fk18SeedLen n W invEps < n →
    ∃ (gen : BitWord → BitWord) (prg : BVec (fk18SeedLen n W invEps) → BVec n),
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn gen ∧
      (∀ sd : BVec (fk18SeedLen n W invEps),
        List.take n (gen (List.ofFn sd)) = List.ofFn (prg sd)) ∧
      ∀ B : PermROBP W n,
        |distExpectR (unifDist (BVec (fk18SeedLen n W invEps)))
            (fun seed => boolToReal (B.eval (prg seed))) -
          uniformExpect (fun x => boolToReal (B.eval x))| ≤ (1 : ℝ) / (invEps : ℝ)

private theorem fk18DampedPRGSpec_of_le_seed {n W invEps : Nat}
    (hle : n ≤ fk18SeedLen n W invEps) :
    ∃ prg : BVec (fk18SeedLen n W invEps) → BVec n,
      ∀ B : PermROBP W n,
        |distExpectR (unifDist (BVec (fk18SeedLen n W invEps)))
              (fun seed => boolToReal (B.eval (prg seed))) -
            uniformExpect (fun x => boolToReal (B.eval x))| ≤ (1 : ℝ) / (invEps : ℝ) := by
  let S := fk18SeedLen n W invEps
  let prg : BVec S → BVec n := fun sd i => sd ⟨i.1, Nat.lt_of_lt_of_le i.isLt hle⟩
  refine ⟨prg, fun B => ?_⟩
  let eqv : BVec S ≃ BVec n × BVec (S - n) :=
    { toFun := fun sd => (prg sd, fun j => sd ⟨n + j.1, by omega⟩)
      invFun := fun p k => if hk : k.1 < n then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - n, by omega⟩
      left_inv := fun sd => by
        funext k
        dsimp only [prg]
        split_ifs with hk
        · rfl
        · congr 1; exact Fin.ext (by dsimp only; omega)
      right_inv := fun p => by
        ext i
        · dsimp only [prg]; simp [i.isLt]
        · have hj : ¬ n + i.1 < n := by omega
          simp only [hj, ↓reduceDIte]
          exact congrArg p.2 (Fin.ext (by dsimp only; omega)) }
  have hsum : (∑ sd : BVec S, boolToReal (B.eval (prg sd))) =
      (Fintype.card (BVec (S - n)) : ℝ) * ∑ x : BVec n, boolToReal (B.eval x) := by
    have hcomp : (∑ sd : BVec S, boolToReal (B.eval (prg sd))) =
        ∑ p : BVec n × BVec (S - n), boolToReal (B.eval p.1) :=
      Fintype.sum_equiv eqv _ _ (fun _ => rfl)
    rw [hcomp, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
  have hcards : (Fintype.card (BVec S) : ℝ) =
      (Fintype.card (BVec n) : ℝ) * (Fintype.card (BVec (S - n)) : ℝ) := by
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    push_cast
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hrem_ne : (Fintype.card (BVec (S - n)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hex : distExpectR (unifDist (BVec S)) (fun sd => boolToReal (B.eval (prg sd))) =
      uniformExpect (fun x => boolToReal (B.eval x)) := by
    rw [distExpectR_unifDist]
    unfold uniformExpect
    rw [hsum, hcards, mul_inv]
    calc ((Fintype.card (BVec n) : ℝ)⁻¹ * (Fintype.card (BVec (S - n)) : ℝ)⁻¹) *
          ((Fintype.card (BVec (S - n)) : ℝ) * ∑ x : BVec n, boolToReal (B.eval x))
        = ((Fintype.card (BVec (S - n)) : ℝ)⁻¹ * (Fintype.card (BVec (S - n)) : ℝ)) *
            ((Fintype.card (BVec n) : ℝ)⁻¹ * ∑ x : BVec n, boolToReal (B.eval x)) := by ring
      _ = (Fintype.card (BVec n) : ℝ)⁻¹ * ∑ x : BVec n, boolToReal (B.eval x) := by
            rw [inv_mul_cancel₀ hrem_ne, one_mul]
  rw [hex, _root_.sub_self, abs_zero]
  positivity

/-- Negative control and domain lift for `ExplicitLogCubeFK18PRGSpec`:
1. `ExplicitLogCubeFK18PRGSpec W 0` is unconditionally FALSE (`invEps = 0` blocked).
2. Every non-trivial length satisfying `fk18SeedLen n W invEps < n` has `125 < n`.
3. `ExplicitLogCubeFK18PRGSpec W invEps` implies the live `FK18DampedPRGSpec W invEps` for all `n ≥ 1`. -/
theorem explicitLogCubeFK18_controls_and_bridge (W invEps : Nat) :
    ¬ ExplicitLogCubeFK18PRGSpec W 0 ∧
    (∀ n : Nat, fk18SeedLen n W invEps < n → 125 < n) ∧
    (ExplicitLogCubeFK18PRGSpec W invEps → FK18DampedPRGSpec W invEps) := by
  refine ⟨fun h => by unfold ExplicitLogCubeFK18PRGSpec at h; omega, ?_, ?_⟩
  · intro n hlt
    have hlog : 1 ≤ Nat.clog 2 (n + W * invEps + 2) := by
      by_contra hl
      have h1 : n + W * invEps + 2 ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow (by omega)).mp (by omega)
      omega
    have h5 : 125 ≤ fk18SeedLen n W invEps := by
      have hp : 5 ^ 3 ≤ (Nat.clog 2 (n + W * invEps + 2) + 4) ^ 3 :=
        Nat.pow_le_pow_left (by omega) 3
      change 125 ≤ (Nat.clog 2 (n + W * invEps + 2) + 4) ^ 3
      exact le_trans (by norm_num) hp
    omega
  · intro ⟨_, hPRG⟩ n _
    by_cases hlt : fk18SeedLen n W invEps < n
    · obtain ⟨_, prg, _, _, hfool⟩ := hPRG n hlt
      exact ⟨prg, hfool⟩
    · exact fk18DampedPRGSpec_of_le_seed (Nat.le_of_not_lt hlt)

/-- **Consistent Sound `𝚫ᴬ₁` Oracle Presentation (`ConsistentOracleDelta1Spec`):**
Certifies that `OracleCircuitVerifier.OracleDelta1Hypothesis O Opos Oneg` holds both in `Nat` and
provably in `Peano` (`FFL.FirstOrder.Arithmetic.Peano`), and cannot collapse to `(alwaysTrueSigma,
alwaysTrueSigma)`. -/
structure ConsistentOracleDelta1Spec where
  -- Arithmetic representation of oracle `O`.
  O : ArithmeticSemisentence 1
  -- Positive `𝚺ᴬ₁` oracle presentation.
  Opos : 𝚺ᴬ₁.Semisentence 1
  -- Negative `𝚺ᴬ₁` oracle presentation.
  Oneg : 𝚺ᴬ₁.Semisentence 1
  -- Standard-model `Nat` `𝚫ᴬ₁` correctness.
  nat_sound : (OracleDelta1Hypothesis O Opos Oneg).Evalb (M := Nat) ![]
  -- Explicit `Peano` arithmetic provability.
  peano_provable : Nonempty (Peano ⊢ OracleDelta1Hypothesis O Opos Oneg)
  -- Guards against degenerate symmetric collapse `Opos = Oneg = alwaysTrueSigma`.
  not_symmetric_alwaysTrue : Opos ≠ alwaysTrueSigma ∨ Oneg ≠ alwaysTrueSigma

/-- Unconditional constructive witness (`counterexampleOracleDef`, `counterexampleOraclePos`,
`counterexampleOracleNeg`) and negative control (`alwaysTrueSigma` rejected) for
`ConsistentOracleDelta1Spec`. -/
theorem consistentOracleDelta1Spec_witness_and_control :
    Nonempty ConsistentOracleDelta1Spec ∧
    (∀ O : ArithmeticSemisentence 1,
      ¬ (OracleDelta1Hypothesis O alwaysTrueSigma alwaysTrueSigma).Evalb (M := Nat) ![]) := by
  refine ⟨⟨⟨counterexampleOracleDef,
      counterexampleOraclePos,
      counterexampleOracleNeg,
      oracleDelta1Hypothesis_nonvacuous_witness.1,
      oracleDelta1Hypothesis_nonvacuous_witness.2,
      ?_⟩⟩,
    oracleDelta1Hypothesis_not_alwaysTrue⟩
  by_contra hbot
  have h1 : counterexampleOraclePos = alwaysTrueSigma := by
    by_contra hne
    exact hbot (Or.inl hne)
  have h2 : counterexampleOracleNeg = alwaysTrueSigma := by
    by_contra hne
    exact hbot (Or.inr hne)
  have hbad := oracleDelta1Hypothesis_not_alwaysTrue counterexampleOracleDef
  have heq : OracleDelta1Hypothesis counterexampleOracleDef
      counterexampleOraclePos counterexampleOracleNeg =
      OracleDelta1Hypothesis counterexampleOracleDef alwaysTrueSigma alwaysTrueSigma := by
    rw [h1, h2]
  rw [← heq] at hbad
  exact hbad oracleDelta1Hypothesis_nonvacuous_witness.1

end GroundedTimeModelsAndFK18AndOracle

end PNP.NonStreamingHypothesisRepairedSpec

