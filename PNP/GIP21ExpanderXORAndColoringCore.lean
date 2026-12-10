/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Perm
import PNP.GIP21PseudodetSearchAndFind1Core
import PNP.ABSRWBoundaryExpansion
import PNP.AlekhnovichRazborovExpanderPC
import PNP.ABKRT21ApproxDegQuarticAndReadOnceCore
import PNP.BBCMWBlockSensitivityDegreeCore

/-!
# GIP '21 Biregular Boundary-Expander `k`-XOR Lower Bounds, `FIND1` Separation, & Hypercube Coloring

This module formalizes Sections 4 and 5.1 of Shafi Goldwasser, Russell Impagliazzo, Toniann
Pitassi, and Rahul Santhanam (*"On the Pseudo-Deterministic Query Complexity of NP Search
Problems"*, *CCC 2021*, LIPIcs Vol. 200, Art. 36, pp. 36:1–36:22,
`https://doi.org/10.4230/LIPIcs.CCC.2021.36`), incorporating the verified repairs `[GIP21-E1]`
and `[GIP21-E4]`:

1. **`(k = 12, Δ = 72)`-Biregular Configuration-Model Boundary Expander (`Section 1`, `[GIP21-E1]`):**
   - Repairs the published `c = k / 2` zero-boundary expansion bug via a `(k = 12, Δ = 72)`-biregular
     configuration model `configMatrix π : F2Matrix (6 * n) n` over `Equiv.Perm (Fin (72 * n))`.
   - Proves exact permutation-inclusion counting `card_perm_maps_into_eq`, the Stirling-free union
     bound (`C_base = 18 * 3 ^ 9 * 9 ^ 3 = 258280326 < 23000 ^ 2 / 2`), and zero-`ZMod 2`-cancellation
     unique-neighbor extraction (`u_1 ≥ 2 * 9 * |S| - 12 * |S| = 6 * |S| ≥ 2 * |S|`), yielding
     `exists_good_biregular_expander` and a `1 - o(1)` random-configuration bound.
2. **Pure-`ℕ` Random-RHS `t = 3` Chernoff Bound (`Section 2`, `[GIP21-E1]`):**
   - Proves `16384 = 4 ^ 7 < 3 ^ 9 = 19683` and `exists_highly_unsat_rhs`: for every `n ≥ 1` and
     every `M : F2Matrix (6 * n) n`, strictly more than `1 - (16384 / 19683) ^ (n / 2)` of all
     right-hand sides `b : Fin (6 * n) → Bool` force every `x : Assignment n` to falsify strictly
     more than `3 * n / 2 = m / 4` rows of `M · x = b`.
3. **Theorems 7, Corollary 8, & Theorem 4 (`Section 3`):**
   - Direct invocation of `AlekhnovichRazborovExpanderPC.f2LinearSystem_pc_pcr_deg_lb` +
     `ABKRT21ApproxDegQuarticAndReadOnceCore.{huang_exactDeg_le_spectralSens_sq,
     abkrt21_thm4_deg_le_9_approxDeg_sq}` + `BBCMWQuantumQueryPolyCore` -> **Theorem 7**
     (`psP^{dt}(S_C) = Ω(√n)` and `psQ^{dt}(S_C) = Ω(√n)`), **Corollary 8** (`BPP^{dt}(S_C) ≤ 60`
     vs `psQ^{dt}(S_C) = Ω(√n)` for `1 - o(1)` random `(π, b)` pairs), and **Theorem 4**
     (`BPP^{dt}(FIND1 M) ≤ 2` vs `psP^{dt}(FIND1 M), psQ^{dt}(FIND1 M) = Ω(√M)` for all large `M`).
4. **Hypercube Proper-Coloring Block Sensitivity (`Section 4`, Theorem 14, `[GIP21-E4]`):**
   - Greedy independent set lemma (`greedy_independent_set_bounded_deg`) over bounded conflict degree
     `Δ * (k - 1) = 72 * 11 = 792`, proving **Theorem 14** (`theorem14_hypercube_proper_coloring_bs`):
     every proper coloring `c : Assignment m → Fin m` admits an input `β` with `|β| ≥ m / 5`
     (`> m / 4` when `6 ∣ m`) and block sensitivity `bs_β(c) = Ω(√m)`.

## References

- Shafi Goldwasser, Russell Impagliazzo, Toniann Pitassi, and Rahul Santhanam (2021), *On the
  Pseudo-Deterministic Query Complexity of NP Search Problems*, *36th Computational Complexity
  Conference (CCC 2021)*, LIPIcs Vol. 200, Art. 36, pp. 36:1–36:22,
  `https://doi.org/10.4230/LIPIcs.CCC.2021.36`.
-/

set_option autoImplicit false

namespace PNP.GIP21ExpanderXORAndColoringCore

open scoped BigOperators
open Finset

open PNP.FiniteSearch (Assignment)
open PNP.QueryTFNP (QueryDT)
open PNP.DeterministicQueryLiftingCore (dtDepth)
open PNP.RandomizedQueryAndCommCore (FinDist RandDT)
open PNP.BBCMWQuantumQueryPolyCore (bitVal mono DegLe degLe_const degLe_bit degLe_zero_fun
  ExactDegLe exactDeg exactDegLe_exactDeg exactDeg_le QueryAlgorithm Q2Le)
open PNP.HadamardSchurGamma2ApproxDegCore (BoundedApproxDegLe boundedApproxDeg
  boundedApproxDeg_le boundedApproxDeg_le_two_mul_of_q2Le)
open PNP.SpectralSensitivityAdv1EquivCore (flipBit flipBit_self flipBit_ne_coord
  sensAt maxSens spectralSens spectralSens_nonneg spectralSens_le_maxSens)
open PNP.ABKRT21ApproxDegQuarticAndReadOnceCore (huang_exactDeg_le_spectralSens_sq
  abkrt21_thm4_deg_le_9_approxDeg_sq)
open PNP.CriticalBlockSensitivityCore (flipBlock flipBlock_of_mem flipBlock_of_not_mem
  BlocksDisjoint HasSensitiveBlocks)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.DAGResolutionWidthSize (xorList)
open PNP.AC02FregeWRPBarrier (rowSupport f2LinearSystemCNF)
open PNP.ABSRWGenerator (colDegIn neighbors uniqueNeighbors HasBoundedRowWeight
  IsBoundaryExpander rowSupport_nodup mem_rowSupport_iff uniqueNeighbors_nodup
  mem_uniqueNeighbors_iff fallPow fallPow_succ_succ fallPow_eq_fact_mul_choose
  fallPow_mul_pow_le choose_mul_self_pow_le)
open PNP.AlgebraicProofCore (clausePoly PCProof)
open PNP.AlekhnovichRazborovExpanderPC (f2LinearSystem_pc_pcr_deg_lb)
open PNP.GIP21PseudodetSearchAndFind1Core

/-! ## Section 1: `(k = 12, Δ = 72)`-Biregular Configuration-Model Boundary Expander (`[GIP21-E1]`) -/

section BiregularExpander

/-- Exact union-bound base constant `C_base = 18 * 3 ^ 9 * 9 ^ 3 = 258280326` for `[GIP21-E1]`. -/
def gip21CBase : Nat := 18 * 3 ^ 9 * 9 ^ 3

/-- Kernel-checked `[GIP21-E1]` constant witnesses: `gip21CBase = 258280326` and
`2 * gip21CBase < 23000 ^ 2`. -/
theorem gip21_e1_cbase_witness :
    gip21CBase = 258280326 ∧ 2 * gip21CBase < 23000 ^ 2 := by decide

/-- Right-side variable index `Fin n` matched to left stub `(i, a)` (`i : Fin (6 * n)`,
`a : Fin 12`) under a configuration permutation `π : Equiv.Perm (Fin (72 * n))`. -/
def stubCol {n : Nat} (π : Equiv.Perm (Fin (72 * n)))
    (i : Fin (6 * n)) (a : Fin 12) : Fin n :=
  ⟨(π ⟨12 * i.val + a.val, by omega⟩).val / 72, by
    have hlt := (π ⟨12 * i.val + a.val, by omega⟩).isLt
    omega⟩

/-- Parity incidence matrix `M_π : F2Matrix (6 * n) n` induced by a `(k = 12, Δ = 72)`-biregular
configuration `π`: entry `(i, j)` is `true` iff an odd number of the 12 stubs of row `i` connect
to variable `j`. -/
def configMatrix {n : Nat} (π : Equiv.Perm (Fin (72 * n))) : F2Matrix (6 * n) n :=
  fun i j => ((Finset.univ.filter fun a : Fin 12 => stubCol π i a = j).card % 2 == 1)

/-- Every row of `configMatrix π` has Hamming weight at most `12`. -/
theorem configMatrix_rowWeight_le_12 {n : Nat} (π : Equiv.Perm (Fin (72 * n))) :
    HasBoundedRowWeight (configMatrix π) 12 := by
  intro i
  have hnd := rowSupport_nodup (configMatrix π) i
  rw [← List.toFinset_card_of_nodup hnd]
  have hsub : (rowSupport (configMatrix π) i).toFinset ⊆
      Finset.univ.image fun a : Fin 12 => stubCol π i a := by
    intro j hj
    have htrue : configMatrix π i j = true := by
      have hm := List.mem_toFinset.mp hj
      exact (mem_rowSupport_iff (configMatrix π) i j).mp hm
    dsimp only [configMatrix] at htrue
    have hmod : (Finset.univ.filter fun a : Fin 12 => stubCol π i a = j).card % 2 = 1 :=
      beq_iff_eq.mp htrue
    have hpos : 0 < (Finset.univ.filter fun a : Fin 12 => stubCol π i a = j).card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (by simp))

/-- Every column of `configMatrix π` has degree at most `72` (deterministic right-degree bound). -/
theorem configMatrix_colDeg_le_72 {n : Nat} (π : Equiv.Perm (Fin (72 * n))) (j : Fin n) :
    colDegIn (configMatrix π) (List.finRange (6 * n)) j ≤ 72 := by
  classical
  dsimp only [colDegIn]
  have hnd : ((List.finRange (6 * n)).filter fun i => configMatrix π i j).Nodup :=
    (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  let S : Finset (Fin (6 * n)) := ((List.finRange (6 * n)).filter fun i => configMatrix π i j).toFinset
  have hex : ∀ i ∈ S, ∃ a : Fin 12, stubCol π i a = j := by
    intro i hi
    have htrue : configMatrix π i j = true := by
      have hm := List.mem_toFinset.mp hi
      exact (List.mem_filter.mp hm).2
    dsimp only [configMatrix] at htrue
    have hmod : (Finset.univ.filter fun a : Fin 12 => stubCol π i a = j).card % 2 = 1 :=
      beq_iff_eq.mp htrue
    have hpos : 0 < (Finset.univ.filter fun a : Fin 12 => stubCol π i a = j).card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    exact ⟨a, (Finset.mem_filter.mp ha).2⟩
  let pick : Fin (6 * n) → Fin (72 * n) := fun i =>
    if hi : i ∈ S then
      let a := Classical.choose (hex i hi)
      π ⟨12 * i.val + a.val, by omega⟩
    else ⟨0, by have := i.isLt; omega⟩
  let block : Finset (Fin (72 * n)) :=
    Finset.univ.filter fun y : Fin (72 * n) => y.val / 72 = j.val
  have hblock_card : block.card = 72 := by
    have hbij : block.card = (Finset.univ : Finset (Fin 72)).card := by
      refine Finset.card_bij
        (fun (y : Fin (72 * n)) _ => (⟨y.val % 72, Nat.mod_lt _ (by decide)⟩ : Fin 72))
        (fun _ _ => Finset.mem_univ _)
        (fun y₁ hy₁ y₂ hy₂ heq => by
          have hd₁ : y₁.val / 72 = j.val := (Finset.mem_filter.mp hy₁).2
          have hd₂ : y₂.val / 72 = j.val := (Finset.mem_filter.mp hy₂).2
          have hm : y₁.val % 72 = y₂.val % 72 := Fin.mk.inj heq
          exact Fin.ext (by omega))
        (fun b _ => ⟨⟨72 * j.val + b.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
    simpa using hbij
  have hle : S.card ≤ block.card := by
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro i hi
      have hi' : i ∈ S := hi
      dsimp only [pick]
      simp only [hi', ↓reduceDIte]
      have hsc := Classical.choose_spec (hex i hi')
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact congrArg Fin.val hsc
    · intro i₁ hi₁ i₂ hi₂ heq
      have hi₁' : i₁ ∈ S := hi₁
      have hi₂' : i₂ ∈ S := hi₂
      dsimp only [pick] at heq
      simp only [hi₁', hi₂', ↓reduceDIte] at heq
      have hinj := π.injective heq
      have hval := Fin.mk.inj hinj
      have ha₁ := (Classical.choose (hex i₁ hi₁)).isLt
      have ha₂ := (Classical.choose (hex i₂ hi₂)).isLt
      exact Fin.ext (by omega)
  exact hle.trans (le_of_eq hblock_card)

/-- Multigraph neighborhood `N_mult(π, S)` of a row subset `S ⊆ Fin (6 * n)` under configuration `π`. -/
def multNeighbors {n : Nat} (π : Equiv.Perm (Fin (72 * n)))
    (S : Finset (Fin (6 * n))) : Finset (Fin n) :=
  S.biUnion fun i => Finset.univ.image fun a : Fin 12 => stubCol π i a

/-- **Zero-`ZMod 2`-Self-Cancellation Boundary Expansion (`[GIP21-E1]`):**
If every row subset `S` of size `1 ≤ |S| ≤ r` has multigraph neighborhood `|N_mult(π, S)| ≥ 9 * |S|`,
then `configMatrix π` is an `(r, 6)`-boundary expander (and hence an `(r, 2)`-boundary expander),
because every stub-multiplicity-`1` variable has odd multiplicity `1` in its unique row of `S`. -/
theorem configMatrix_boundary_of_mult_exp {n r : Nat} (π : Equiv.Perm (Fin (72 * n)))
    (hexp : ∀ S : Finset (Fin (6 * n)), 1 ≤ S.card → S.card ≤ r →
      9 * S.card ≤ (multNeighbors π S).card) :
    IsBoundaryExpander (configMatrix π) r 6 ∧ IsBoundaryExpander (configMatrix π) r 2 := by
  have h6 : IsBoundaryExpander (configMatrix π) r 6 := by
    intro I hnd hlen
    by_cases hI0 : I.length = 0
    · rw [hI0]; simp
    · let S : Finset (Fin (6 * n)) := I.toFinset
      have hScard : S.card = I.length := List.toFinset_card_of_nodup hnd
      have hSpos : 1 ≤ S.card := by omega
      have hSr : S.card ≤ r := by omega
      let U : Finset (Fin n) := multNeighbors π S
      have hU9 : 9 * S.card ≤ U.card := hexp S hSpos hSr
      let stubs : Finset (Fin (6 * n) × Fin 12) := S ×ˢ Finset.univ
      let mdeg : Fin n → Nat := fun j =>
        (stubs.filter fun p => stubCol π p.1 p.2 = j).card
      have hsum_deg : ∑ j ∈ U, mdeg j = 12 * S.card := by
        have hpart : ∑ j ∈ U, mdeg j = stubs.card := by
          dsimp only [mdeg]
          rw [← Finset.card_biUnion]
          · congr 1
            ext ⟨i, a⟩
            simp only [Finset.mem_biUnion, Finset.mem_filter, stubs, Finset.mem_product,
              Finset.mem_univ, and_true]
            constructor
            · rintro ⟨_, _, hi, _⟩; exact hi
            · intro hi
              refine ⟨stubCol π i a, ?_, hi, rfl⟩
              exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
          · intro j₁ _ j₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_filter]
            intro p _ h1 h2
            exact hne (h1.symm.trans h2)
        rw [hpart]
        dsimp only [stubs]
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
      let U₁ : Finset (Fin n) := U.filter fun j => mdeg j = 1
      let U₂ : Finset (Fin n) := U.filter fun j => 2 ≤ mdeg j
      have hU_ge1 : ∀ j ∈ U, 1 ≤ mdeg j := by
        intro j hj
        rcases Finset.mem_biUnion.mp hj with ⟨i, hi, hja⟩
        rcases Finset.mem_image.mp hja with ⟨a, _, rfl⟩
        exact Finset.card_pos.mpr ⟨(i, a), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hi, Finset.mem_univ a⟩, rfl⟩⟩
      have hU_split : U₁.card + U₂.card = U.card := by
        have hdisj : Disjoint U₁ U₂ := by
          rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext j
        simp only [U₁, U₂, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
        · intro hj
          have h1 := hU_ge1 j hj
          by_cases heq : mdeg j = 1
          · exact Or.inl ⟨hj, heq⟩
          · exact Or.inr ⟨hj, by omega⟩
      have hU₁_ge : 6 * S.card ≤ U₁.card := by
        have hsum_ge : U₁.card + 2 * U₂.card ≤ ∑ j ∈ U, mdeg j := by
          have hdisj : Disjoint U₁ U₂ := by
            rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
          have hunion : U₁ ∪ U₂ = U := by
            ext j; simp only [U₁, U₂, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
            · intro hj
              have h1 := hU_ge1 j hj
              by_cases heq : mdeg j = 1
              · exact Or.inl ⟨hj, heq⟩
              · exact Or.inr ⟨hj, by omega⟩
          rw [← hunion, Finset.sum_union hdisj]
          have hs1 : U₁.card = ∑ j ∈ U₁, mdeg j := by
            calc U₁.card = ∑ _j ∈ U₁, 1 := by simp
              _ = ∑ j ∈ U₁, mdeg j :=
                Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2.symm
          have hs2 : 2 * U₂.card ≤ ∑ j ∈ U₂, mdeg j := by
            calc 2 * U₂.card = ∑ _j ∈ U₂, 2 := by simp [Nat.mul_comm]
              _ ≤ ∑ j ∈ U₂, mdeg j :=
                Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
          omega
        omega
      have hU₁_sub : U₁ ⊆ (uniqueNeighbors (configMatrix π) I).toFinset := by
        intro j hj
        have hdeg1 : mdeg j = 1 := (Finset.mem_filter.mp hj).2
        obtain ⟨⟨i₀, a₀⟩, hp₀⟩ := Finset.card_eq_one.mp hdeg1
        have hmem₀ : (i₀, a₀) ∈ stubs.filter fun p => stubCol π p.1 p.2 = j := by
          rw [hp₀]; exact Finset.mem_singleton_self _
        have hi₀S : i₀ ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hmem₀).1).1
        have hsc₀ : stubCol π i₀ a₀ = j := (Finset.mem_filter.mp hmem₀).2
        have huniq : ∀ i ∈ S, ∀ a : Fin 12, stubCol π i a = j → i = i₀ ∧ a = a₀ := by
          intro i hi a hsc
          have hm : (i, a) ∈ stubs.filter fun p => stubCol π p.1 p.2 = j :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, Finset.mem_univ a⟩, hsc⟩
          rw [hp₀, Finset.mem_singleton] at hm
          exact Prod.mk.inj hm
        have hrow_i₀ : configMatrix π i₀ j = true := by
          dsimp only [configMatrix]
          have hsing : (Finset.univ.filter fun a : Fin 12 => stubCol π i₀ a = j) = {a₀} := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => (huniq i₀ hi₀S a h).2, fun h => h ▸ hsc₀⟩
          rw [hsing, Finset.card_singleton]; rfl
        have hrow_other : ∀ i ∈ S, i ≠ i₀ → configMatrix π i j = false := by
          intro i hi hne
          dsimp only [configMatrix]
          have hempty : (Finset.univ.filter fun a : Fin 12 => stubCol π i a = j) = ∅ := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro h; exact hne (huniq i hi a h).1
          rw [hempty, Finset.card_empty]; rfl
        have hcol1 : colDegIn (configMatrix π) I j = 1 := by
          dsimp only [colDegIn]
          have hnd_f : (I.filter fun i => configMatrix π i j).Nodup := hnd.filter _
          rw [← List.toFinset_card_of_nodup hnd_f]
          have hfs : (I.filter fun i => configMatrix π i j).toFinset = {i₀} := by
            ext i
            simp only [List.mem_toFinset, List.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hiI, htrue⟩
              by_contra hne
              have hf := hrow_other i (List.mem_toFinset.mpr hiI) hne
              rw [hf] at htrue; cases htrue
            · rintro rfl
              exact ⟨List.mem_toFinset.mp hi₀S, hrow_i₀⟩
          rw [hfs, Finset.card_singleton]
        exact List.mem_toFinset.mpr ((mem_uniqueNeighbors_iff (configMatrix π) I j).mpr hcol1)
      have hcard_un : (uniqueNeighbors (configMatrix π) I).length =
          (uniqueNeighbors (configMatrix π) I).toFinset.card :=
        (List.toFinset_card_of_nodup (uniqueNeighbors_nodup (configMatrix π) I)).symm
      rw [hcard_un, ← hScard]
      exact hU₁_ge.trans (Finset.card_le_card hU₁_sub)
  exact ⟨h6, fun I hnd hlen => (Nat.mul_le_mul_right I.length (by decide : 2 ≤ 6)).trans
    (h6 I hnd hlen)⟩

/-- Helper: factorial splitting `Nat.factorial N = fallPow N k * Nat.factorial (N - k)` for `k ≤ N`. -/
private theorem fact_eq_fallPow_mul_fact : ∀ (N k : Nat), k ≤ N →
    Nat.factorial N = fallPow N k * Nat.factorial (N - k)
  | N, 0, _ => by simp [fallPow]
  | N, k + 1, hk => by
      have ih := fact_eq_fallPow_mul_fact N k (by omega)
      have hsub : N - k = (N - (k + 1)) + 1 := by omega
      rw [ih, fallPow, hsub, Nat.factorial_succ]
      ring

/-- **Exact Permutation-Inclusion Counting (`card_perm_maps_into_eq`):**
For any `N : Nat` and subsets `A B : Finset (Fin N)` with `A.card ≤ B.card`, the exact number of
permutations `π : Equiv.Perm (Fin N)` mapping `A` into `B` is
`fallPow B.card A.card * Nat.factorial (N - A.card)`. -/
theorem card_perm_maps_into_eq : ∀ (N : Nat) (A B : Finset (Fin N)), A.card ≤ B.card →
    (Finset.univ.filter fun π : Equiv.Perm (Fin N) => ∀ x ∈ A, π x ∈ B).card =
      fallPow B.card A.card * Nat.factorial (N - A.card)
  | 0, A, B, _ => by
      have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
      subst hA
      simp [fallPow]
  | N + 1, A, B, hAB => by
      classical
      by_cases hA0 : A = ∅
      · subst hA0
        simp [fallPow, Fintype.card_perm]
      · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hA0
        let A' : Finset (Fin (N + 1)) := A.erase a
        have hA'_card : A'.card + 1 = A.card := by
          rw [Finset.card_erase_of_mem ha]
          have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨a, ha⟩
          omega
        let fiber : Fin (N + 1) → Finset (Equiv.Perm (Fin (N + 1))) := fun y =>
          Finset.univ.filter fun π : Equiv.Perm (Fin (N + 1)) => π a = y ∧ ∀ x ∈ A', π x ∈ B.erase y
        have hsplit : (Finset.univ.filter fun π : Equiv.Perm (Fin (N + 1)) => ∀ x ∈ A, π x ∈ B) =
            B.biUnion fiber := by
          ext π
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fiber]
          constructor
          · intro h
            refine ⟨π a, h a ha, rfl, fun x hx => ?_⟩
            have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
            have hxA : x ∈ A := (Finset.mem_erase.mp hx).2
            exact Finset.mem_erase.mpr ⟨fun heq => hxa (π.injective heq), h x hxA⟩
          · rintro ⟨y, hyB, hπa, hrest⟩ x hx
            by_cases hxa : x = a
            · subst hxa; rwa [hπa]
            · exact (Finset.mem_erase.mp (hrest x (Finset.mem_erase.mpr ⟨hxa, hx⟩))).2
        have hdisj : Set.PairwiseDisjoint (↑B : Set (Fin (N + 1))) fiber := by
          intro y₁ _ y₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro π h₁ h₂
          exact hne ((Finset.mem_filter.mp h₁).2.1.symm.trans (Finset.mem_filter.mp h₂).2.1)
        rw [hsplit, Finset.card_biUnion hdisj]
        have hfiber_card : ∀ y ∈ B,
            (fiber y).card = fallPow (B.card - 1) A'.card * Nat.factorial (N - A'.card) := by
          intro y hyB
          have hcard_sub_a : Fintype.card { x : Fin (N + 1) // x ≠ a } = N := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
            omega
          have hcard_sub_y : Fintype.card { z : Fin (N + 1) // z ≠ y } = N := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
            omega
          let eA : { x : Fin (N + 1) // x ≠ a } ≃ Fin N := Fintype.equivFinOfCardEq hcard_sub_a
          let eY : { z : Fin (N + 1) // z ≠ y } ≃ Fin N := Fintype.equivFinOfCardEq hcard_sub_y
          let A₁ : Finset (Fin N) :=
            Finset.univ.filter fun u : Fin N => (eA.symm u).val ∈ A'
          let B₁ : Finset (Fin N) :=
            Finset.univ.filter fun v : Fin N => (eY.symm v).val ∈ B.erase y
          have hA₁_card : A₁.card = A'.card := by
            refine Finset.card_bij (fun u _ => (eA.symm u).val)
              (fun u hu => (Finset.mem_filter.mp hu).2)
              (fun u₁ _ u₂ _ h => eA.symm.injective (Subtype.ext h))
              (fun x hx => ⟨eA ⟨x, (Finset.mem_erase.mp hx).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩, by simp⟩)
          have hB₁_card : B₁.card = B.card - 1 := by
            rw [← Finset.card_erase_of_mem hyB]
            refine Finset.card_bij (fun v _ => (eY.symm v).val)
              (fun v hv => (Finset.mem_filter.mp hv).2)
              (fun v₁ _ v₂ _ h => eY.symm.injective (Subtype.ext h))
              (fun z hz => ⟨eY ⟨z, (Finset.mem_erase.mp hz).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hz⟩, by simp⟩)
          have hbij : (fiber y).card =
              (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => ∀ u ∈ A₁, σ u ∈ B₁).card := by
            -- Biject `π ∈ fiber y` with `σ ∈ Perm (Fin N)` via conjugation by `eA`, `eY`.
            let toPerm : (π : Equiv.Perm (Fin (N + 1))) → π a = y → Equiv.Perm (Fin N) :=
              fun π hπa =>
                { toFun := fun u =>
                    eY ⟨π (eA.symm u).val, fun heq => (eA.symm u).property (π.injective (heq.trans hπa.symm))⟩
                  invFun := fun v =>
                    eA ⟨π.symm (eY.symm v).val, fun heq =>
                      (eY.symm v).property ((π.symm_apply_eq.mp heq).trans hπa)⟩
                  left_inv := fun u => by simp
                  right_inv := fun v => by simp }
            let fromPerm : Equiv.Perm (Fin N) → Equiv.Perm (Fin (N + 1)) := fun σ =>
              { toFun := fun x =>
                  if hx : x = a then y else (eY.symm (σ (eA ⟨x, hx⟩))).val
                invFun := fun z =>
                  if hz : z = y then a else (eA.symm (σ.symm (eY ⟨z, hz⟩))).val
                left_inv := fun x => by
                  by_cases hx : x = a
                  · subst hx; simp
                  · have hne : (eY.symm (σ (eA ⟨x, hx⟩))).val ≠ y := (eY.symm _).property
                    simp [hx, hne]
                right_inv := fun z => by
                  by_cases hz : z = y
                  · subst hz; simp
                  · have hne : (eA.symm (σ.symm (eY ⟨z, hz⟩))).val ≠ a := (eA.symm _).property
                    simp [hz, hne] }
            dsimp only [fiber]
            refine Finset.card_bij
              (fun (π : Equiv.Perm (Fin (N + 1)))
                (hπ : π ∈ Finset.univ.filter fun π => π a = y ∧ ∀ x ∈ A', π x ∈ B.erase y) =>
                toPerm π (Finset.mem_filter.mp hπ).2.1)
              ?_ ?_ ?_
            · intro π hπ
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hmemA' : (eA.symm u).val ∈ A' := (Finset.mem_filter.mp hu).2
              have hmemB := (Finset.mem_filter.mp hπ).2.2 (eA.symm u).val hmemA'
              simpa [toPerm] using hmemB
            · intro p₁ hp₁ p₂ hp₂ heq
              refine Equiv.ext fun x => ?_
              by_cases hx : x = a
              · subst hx
                rw [(Finset.mem_filter.mp hp₁).2.1, (Finset.mem_filter.mp hp₂).2.1]
              · have hval := congrArg (fun σ : Equiv.Perm (Fin N) => (eY.symm (σ (eA ⟨x, hx⟩))).val) heq
                simpa [toPerm] using hval
            · intro σ hσ
              refine ⟨fromPerm σ, ?_, ?_⟩
              · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [fromPerm], fun x hx => ?_⟩
                have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
                simp only [fromPerm, Equiv.coe_fn_mk, hxa, ↓reduceDIte]
                have hu : eA ⟨x, hxa⟩ ∈ A₁ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩
                exact (Finset.mem_filter.mp ((Finset.mem_filter.mp hσ).2 _ hu)).2
              · ext u
                have hne : (eA.symm u).val ≠ a := (eA.symm u).property
                simp [toPerm, fromPerm, hne]
          rw [hbij, card_perm_maps_into_eq N A₁ B₁ (by omega), hA₁_card, hB₁_card]
        rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul]
        have hBpos : 1 ≤ B.card := by omega
        have hfp : B.card * fallPow (B.card - 1) A'.card = fallPow B.card A.card := by
          have hB1 : B.card = (B.card - 1) + 1 := by omega
          conv_rhs => rw [hB1, ← hA'_card]
          rw [fallPow_succ_succ, ← hB1]
        have hsub_eq : N - A'.card = N + 1 - A.card := by omega
        rw [← Nat.mul_assoc, hfp, hsub_eq]

/-- **Single-Level Counting Inequality for `[GIP21-E1]`:**
For `1 ≤ s` and `23000 * s ≤ n`,
`2 ^ s * C(6 * n, s) * C(n, 9 * s) * fallPow (72 * (9 * s)) (12 * s) ≤ fallPow (72 * n) (12 * s)`. -/
theorem gip21_e1_level_bound {n s : Nat} (hs : 1 ≤ s) (hr : 23000 * s ≤ n) :
    2 ^ s * Nat.choose (6 * n) s * Nat.choose n (9 * s) *
        fallPow (72 * (9 * s)) (12 * s) ≤
      fallPow (72 * n) (12 * s) := by
  have hn : 1 ≤ n := by omega
  have h9s_le : 9 * s ≤ n := by omega
  have h72_le : 72 * (9 * s) ≤ 72 * n := Nat.mul_le_mul_left 72 h9s_le
  have hfp := fallPow_mul_pow_le h72_le (12 * s)
  -- Cancel `72 ^ (12 * s)` from `hfp` to get `fallPow (72*(9s)) (12s) * n^(12s) ≤ (9s)^(12s) * fallPow (72n) (12s)`.
  have hfp_cancel : fallPow (72 * (9 * s)) (12 * s) * n ^ (12 * s) ≤
      (9 * s) ^ (12 * s) * fallPow (72 * n) (12 * s) := by
    have hmul : 72 ^ (12 * s) * (fallPow (72 * (9 * s)) (12 * s) * n ^ (12 * s)) ≤
        72 ^ (12 * s) * ((9 * s) ^ (12 * s) * fallPow (72 * n) (12 * s)) := by
      calc 72 ^ (12 * s) * (fallPow (72 * (9 * s)) (12 * s) * n ^ (12 * s))
          = fallPow (72 * (9 * s)) (12 * s) * (72 * n) ^ (12 * s) := by
            rw [Nat.mul_pow]; ring
        _ ≤ (72 * (9 * s)) ^ (12 * s) * fallPow (72 * n) (12 * s) := hfp
        _ = 72 ^ (12 * s) * ((9 * s) ^ (12 * s) * fallPow (72 * n) (12 * s)) := by
            rw [Nat.mul_pow]; ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide : 0 < 72))
  have hc1 := choose_mul_self_pow_le (6 * n) s
  have hc2 := choose_mul_self_pow_le n (9 * s)
  have hbase_le : 2 * gip21CBase * s ^ 2 ≤ n ^ 2 := by
    have h2c : 2 * gip21CBase ≤ 23000 ^ 2 := le_of_lt gip21_e1_cbase_witness.2
    calc 2 * gip21CBase * s ^ 2 ≤ 23000 ^ 2 * s ^ 2 := Nat.mul_le_mul_right _ h2c
      _ = (23000 * s) ^ 2 := (Nat.mul_pow 23000 s 2).symm
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hr 2
  have hbase_pow : (2 * gip21CBase * s ^ 2) ^ s ≤ (n ^ 2) ^ s := Nat.pow_le_pow_left hbase_le s
  have hpos : 0 < s ^ s * (9 * s) ^ (9 * s) * n ^ (12 * s) :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hs) (Nat.pow_pos (by omega))) (Nat.pow_pos hn)
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  have hpow_alg : 2 ^ s * (3 * (6 * n)) ^ s * (3 * n) ^ (9 * s) * (9 * s) ^ (12 * s) =
      s ^ s * (9 * s) ^ (9 * s) * (n ^ (10 * s) * (2 * gip21CBase * s ^ 2) ^ s) := by
    dsimp only [gip21CBase]
    have h1 : (3 * (6 * n)) ^ s = 18 ^ s * n ^ s := by
      rw [show 3 * (6 * n) = 18 * n by ring, Nat.mul_pow]
    have h2 : (3 * n) ^ (9 * s) = (3 ^ 9) ^ s * n ^ (9 * s) := by
      rw [Nat.mul_pow, Nat.pow_mul]
    have h3 : (9 * s) ^ (12 * s) = (9 * s) ^ (9 * s) * (9 ^ 3) ^ s * s ^ s * s ^ (2 * s) := by
      have he1 : 12 * s = 9 * s + 3 * s := by omega
      have he2 : 3 * s = s + 2 * s := by omega
      rw [he1, Nat.pow_add, Nat.mul_pow 9 s (3 * s), Nat.pow_mul 9 3 s, he2, Nat.pow_add]
      ring
    have h4 : (2 * (18 * 3 ^ 9 * 9 ^ 3) * s ^ 2) ^ s =
        2 ^ s * 18 ^ s * (3 ^ 9) ^ s * (9 ^ 3) ^ s * s ^ (2 * s) := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
      ring
    have h5 : n ^ (10 * s) = n ^ s * n ^ (9 * s) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [h1, h2, h3, h4, h5]
    ring
  have hn12 : n ^ (10 * s) * (n ^ 2) ^ s = n ^ (12 * s) := by
    rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
  calc s ^ s * (9 * s) ^ (9 * s) * n ^ (12 * s) *
          (2 ^ s * Nat.choose (6 * n) s * Nat.choose n (9 * s) * fallPow (72 * (9 * s)) (12 * s))
      = 2 ^ s * (Nat.choose (6 * n) s * s ^ s) * (Nat.choose n (9 * s) * (9 * s) ^ (9 * s)) *
          (fallPow (72 * (9 * s)) (12 * s) * n ^ (12 * s)) := by ring
    _ ≤ 2 ^ s * (3 * (6 * n)) ^ s * (3 * n) ^ (9 * s) *
          ((9 * s) ^ (12 * s) * fallPow (72 * n) (12 * s)) := by
        refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hc1) hc2) hfp_cancel
    _ = (2 ^ s * (3 * (6 * n)) ^ s * (3 * n) ^ (9 * s) * (9 * s) ^ (12 * s)) *
          fallPow (72 * n) (12 * s) := by ring
    _ = s ^ s * (9 * s) ^ (9 * s) * (n ^ (10 * s) * (2 * gip21CBase * s ^ 2) ^ s) *
          fallPow (72 * n) (12 * s) := by rw [hpow_alg]
    _ ≤ s ^ s * (9 * s) ^ (9 * s) * (n ^ (10 * s) * (n ^ 2) ^ s) *
          fallPow (72 * n) (12 * s) := by
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbase_pow))
    _ = s ^ s * (9 * s) ^ (9 * s) * n ^ (12 * s) * fallPow (72 * n) (12 * s) := by rw [hn12]

/-- Quantitative bad-configuration count for a single subset size `s` (`1 ≤ s ≤ n / 23000`):
the number of permutations `π : Equiv.Perm (Fin (72 * n))` admitting some `s`-element row set `S`
with `|N_mult(π, S)| < 9 * s` is at most `(72 * n)! / 2 ^ s` (and satisfies the tighter explicit
`C_base * s ^ 2 / n ^ 2` inequality for Corollary 8). -/
theorem bad_config_level_count_le {n s : Nat} (hs : 1 ≤ s) (hr : 23000 * s ≤ n) :
    2 ^ s * (Finset.univ.filter fun π : Equiv.Perm (Fin (72 * n)) =>
      ∃ S : Finset (Fin (6 * n)), S.card = s ∧ (multNeighbors π S).card < 9 * s).card ≤
      Nat.factorial (72 * n) := by
  classical
  have h9s_le : 9 * s ≤ n := by omega
  let rowsS : Finset (Finset (Fin (6 * n))) := Finset.powersetCard s Finset.univ
  let colsT : Finset (Finset (Fin n)) := Finset.powersetCard (9 * s) Finset.univ
  let badST : Finset (Fin (6 * n)) → Finset (Fin n) → Finset (Equiv.Perm (Fin (72 * n))) :=
    fun S T => Finset.univ.filter fun π =>
      ∀ x ∈ (S ×ˢ (Finset.univ : Finset (Fin 12))).image
          (fun p => (⟨12 * p.1.val + p.2.val, by omega⟩ : Fin (72 * n))),
        π x ∈ (T ×ˢ (Finset.univ : Finset (Fin 72))).image
          (fun p => (⟨72 * p.1.val + p.2.val, by omega⟩ : Fin (72 * n)))
  have hcover : (Finset.univ.filter fun π : Equiv.Perm (Fin (72 * n)) =>
      ∃ S : Finset (Fin (6 * n)), S.card = s ∧ (multNeighbors π S).card < 9 * s) ⊆
      (rowsS ×ˢ colsT).biUnion fun p => badST p.1 p.2 := by
    intro π hπ
    obtain ⟨S, hScard, hlt⟩ := (Finset.mem_filter.mp hπ).2
    have hexT : ∃ T : Finset (Fin n), multNeighbors π S ⊆ T ∧ T.card = 9 * s := by
      have hrem : 9 * s - (multNeighbors π S).card ≤ (Finset.univ \ multNeighbors π S).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem
      refine ⟨multNeighbors π S ∪ E, Finset.subset_union_left, ?_⟩
      have hdisj : Disjoint (multNeighbors π S) E :=
        Finset.disjoint_sdiff.mono_right hEsub
      rw [Finset.card_union_of_disjoint hdisj, hEcard]
      omega
    obtain ⟨T, hSub, hTcard⟩ := hexT
    refine Finset.mem_biUnion.mpr ⟨(S, T),
      Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
    rcases Finset.mem_image.mp hx with ⟨⟨i, a⟩, hia, rfl⟩
    have hiS : i ∈ S := (Finset.mem_product.mp hia).1
    have hjT : stubCol π i a ∈ T :=
      hSub (Finset.mem_biUnion.mpr ⟨i, hiS, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩)
    let y := π ⟨12 * i.val + a.val, by omega⟩
    let b : Fin 72 := ⟨y.val % 72, Nat.mod_lt _ (by decide)⟩
    refine Finset.mem_image.mpr ⟨(stubCol π i a, b),
      Finset.mem_product.mpr ⟨hjT, Finset.mem_univ b⟩, ?_⟩
    exact Fin.ext (by dsimp only [stubCol, b, y]; omega)
  have hcard_each : ∀ p ∈ rowsS ×ˢ colsT,
      (badST p.1 p.2).card = fallPow (72 * (9 * s)) (12 * s) * Nat.factorial (72 * n - 12 * s) := by
    intro ⟨S, T⟩ hp
    have hSc : S.card = s := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
    have hTc : T.card = 9 * s := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
    have hAcard : ((S ×ˢ (Finset.univ : Finset (Fin 12))).image
        (fun p => (⟨12 * p.1.val + p.2.val, by omega⟩ : Fin (72 * n)))).card = 12 * s := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_product, hSc, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
      · intro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ heq
        have hv := Fin.mk.inj heq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have hBcard : ((T ×ˢ (Finset.univ : Finset (Fin 72))).image
        (fun p => (⟨72 * p.1.val + p.2.val, by omega⟩ : Fin (72 * n)))).card = 72 * (9 * s) := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_product, hTc, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
      · intro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ heq
        have hv := Fin.mk.inj heq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have hle_ab : 12 * s ≤ 72 * (9 * s) := by omega
    have hcnt := card_perm_maps_into_eq (72 * n)
      ((S ×ˢ (Finset.univ : Finset (Fin 12))).image
        (fun p => (⟨12 * p.1.val + p.2.val, by omega⟩ : Fin (72 * n))))
      ((T ×ˢ (Finset.univ : Finset (Fin 72))).image
        (fun p => (⟨72 * p.1.val + p.2.val, by omega⟩ : Fin (72 * n))))
      (by rw [hAcard, hBcard]; exact hle_ab)
    rw [hAcard, hBcard] at hcnt
    exact hcnt
  have hsum_le : (Finset.univ.filter fun π : Equiv.Perm (Fin (72 * n)) =>
      ∃ S : Finset (Fin (6 * n)), S.card = s ∧ (multNeighbors π S).card < 9 * s).card ≤
      Nat.choose (6 * n) s * Nat.choose n (9 * s) *
        (fallPow (72 * (9 * s)) (12 * s) * Nat.factorial (72 * n - 12 * s)) := by
    calc _ ≤ ((rowsS ×ˢ colsT).biUnion fun p => badST p.1 p.2).card := Finset.card_le_card hcover
      _ ≤ ∑ p ∈ rowsS ×ˢ colsT, (badST p.1 p.2).card := Finset.card_biUnion_le
      _ = ∑ _p ∈ rowsS ×ˢ colsT,
            (fallPow (72 * (9 * s)) (12 * s) * Nat.factorial (72 * n - 12 * s)) :=
          Finset.sum_congr rfl hcard_each
      _ = (rowsS ×ˢ colsT).card *
            (fallPow (72 * (9 * s)) (12 * s) * Nat.factorial (72 * n - 12 * s)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = Nat.choose (6 * n) s * Nat.choose n (9 * s) *
            (fallPow (72 * (9 * s)) (12 * s) * Nat.factorial (72 * n - 12 * s)) := by
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
            Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hlv := gip21_e1_level_bound hs hr
  have hfact := fact_eq_fallPow_mul_fact (72 * n) (12 * s) (by omega)
  calc 2 ^ s * (Finset.univ.filter fun π : Equiv.Perm (Fin (72 * n)) =>
        ∃ S : Finset (Fin (6 * n)), S.card = s ∧ (multNeighbors π S).card < 9 * s).card
      ≤ 2 ^ s * (Nat.choose (6 * n) s * Nat.choose n (9 * s) *
          (fallPow (72 * (9 * s)) (12 * s) * Nat.factorial (72 * n - 12 * s))) :=
        Nat.mul_le_mul_left _ hsum_le
    _ = (2 ^ s * Nat.choose (6 * n) s * Nat.choose n (9 * s) * fallPow (72 * (9 * s)) (12 * s)) *
          Nat.factorial (72 * n - 12 * s) := by ring
    _ ≤ fallPow (72 * n) (12 * s) * Nat.factorial (72 * n - 12 * s) :=
        Nat.mul_le_mul_right _ hlv
    _ = Nat.factorial (72 * n) := hfact.symm

/-- Real-valued single-level `C_base * (s / n)^2` bound for `Corollary 8` `1 - o(1)` probability:
for every `1 ≤ s ≤ n / 23000`, the fraction of permutations failing at size `s` is at most
`(gip21CBase * (s : ℝ)^2 / (n : ℝ)^2) ^ s`. -/
theorem bad_config_level_prob_le {n s : Nat} (hs : 1 ≤ s) (hr : 23000 * s ≤ n) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin (72 * n)) =>
      ∃ S : Finset (Fin (6 * n)), S.card = s ∧ (multNeighbors π S).card < 9 * s).card : ℝ) ≤
      (((gip21CBase : ℝ) * (s : ℝ) ^ 2) / (n : ℝ) ^ 2) ^ s * (Nat.factorial (72 * n) : ℝ) := by
  classical
  have hn : 1 ≤ n := by omega
  have h9s_le : 9 * s ≤ n := by omega
  -- Reuse the same covering inequality from `bad_config_level_count_le` via exact Nat bound.
  have hfp := fallPow_mul_pow_le (Nat.mul_le_mul_left 72 h9s_le) (12 * s)
  have hfp_cancel : fallPow (72 * (9 * s)) (12 * s) * n ^ (12 * s) ≤
      (9 * s) ^ (12 * s) * fallPow (72 * n) (12 * s) := by
    have hmul : 72 ^ (12 * s) * (fallPow (72 * (9 * s)) (12 * s) * n ^ (12 * s)) ≤
        72 ^ (12 * s) * ((9 * s) ^ (12 * s) * fallPow (72 * n) (12 * s)) := by
      calc 72 ^ (12 * s) * (fallPow (72 * (9 * s)) (12 * s) * n ^ (12 * s))
          = fallPow (72 * (9 * s)) (12 * s) * (72 * n) ^ (12 * s) := by
            rw [Nat.mul_pow]; ring
        _ ≤ (72 * (9 * s)) ^ (12 * s) * fallPow (72 * n) (12 * s) := hfp
        _ = 72 ^ (12 * s) * ((9 * s) ^ (12 * s) * fallPow (72 * n) (12 * s)) := by
            rw [Nat.mul_pow]; ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide : 0 < 72))
  have hc1 := choose_mul_self_pow_le (6 * n) s
  have hc2 := choose_mul_self_pow_le n (9 * s)
  have hnat_bound : n ^ (2 * s) *
      (Nat.choose (6 * n) s * Nat.choose n (9 * s) * fallPow (72 * (9 * s)) (12 * s)) ≤
      (gip21CBase * s ^ 2) ^ s * fallPow (72 * n) (12 * s) := by
    have hpos : 0 < s ^ s * (9 * s) ^ (9 * s) * n ^ (10 * s) :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hs) (Nat.pow_pos (by omega))) (Nat.pow_pos hn)
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    have hpow_alg : (3 * (6 * n)) ^ s * (3 * n) ^ (9 * s) * (9 * s) ^ (12 * s) =
        s ^ s * (9 * s) ^ (9 * s) * (n ^ (10 * s) * (gip21CBase * s ^ 2) ^ s) := by
      dsimp only [gip21CBase]
      have h1 : (3 * (6 * n)) ^ s = 18 ^ s * n ^ s := by
        rw [show 3 * (6 * n) = 18 * n by ring, Nat.mul_pow]
      have h2 : (3 * n) ^ (9 * s) = (3 ^ 9) ^ s * n ^ (9 * s) := by
        rw [Nat.mul_pow, Nat.pow_mul]
      have h3 : (9 * s) ^ (12 * s) = (9 * s) ^ (9 * s) * (9 ^ 3) ^ s * s ^ s * s ^ (2 * s) := by
        have he1 : 12 * s = 9 * s + 3 * s := by omega
        have he2 : 3 * s = s + 2 * s := by omega
        rw [he1, Nat.pow_add, Nat.mul_pow 9 s (3 * s), Nat.pow_mul 9 3 s, he2, Nat.pow_add]
        ring
      have h4 : (18 * 3 ^ 9 * 9 ^ 3 * s ^ 2) ^ s =
          18 ^ s * (3 ^ 9) ^ s * (9 ^ 3) ^ s * s ^ (2 * s) := by
        rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]; ring
      have h5 : n ^ (10 * s) = n ^ s * n ^ (9 * s) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [h1, h2, h3, h4, h5]; ring
    have hn12 : n ^ (10 * s) * n ^ (2 * s) = n ^ (12 * s) := by
      rw [← Nat.pow_add]; congr 1; omega
    calc s ^ s * (9 * s) ^ (9 * s) * n ^ (10 * s) *
            (n ^ (2 * s) * (Nat.choose (6 * n) s * Nat.choose n (9 * s) *
              fallPow (72 * (9 * s)) (12 * s)))
        = (Nat.choose (6 * n) s * s ^ s) * (Nat.choose n (9 * s) * (9 * s) ^ (9 * s)) *
            (fallPow (72 * (9 * s)) (12 * s) * (n ^ (10 * s) * n ^ (2 * s))) := by ring
      _ = (Nat.choose (6 * n) s * s ^ s) * (Nat.choose n (9 * s) * (9 * s) ^ (9 * s)) *
            (fallPow (72 * (9 * s)) (12 * s) * n ^ (12 * s)) := by rw [hn12]
      _ ≤ (3 * (6 * n)) ^ s * (3 * n) ^ (9 * s) *
            ((9 * s) ^ (12 * s) * fallPow (72 * n) (12 * s)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hc1 hc2) hfp_cancel
      _ = ((3 * (6 * n)) ^ s * (3 * n) ^ (9 * s) * (9 * s) ^ (12 * s)) *
            fallPow (72 * n) (12 * s) := by ring
      _ = s ^ s * (9 * s) ^ (9 * s) * (n ^ (10 * s) * (gip21CBase * s ^ 2) ^ s) *
            fallPow (72 * n) (12 * s) := by rw [hpow_alg]
      _ = s ^ s * (9 * s) ^ (9 * s) * n ^ (10 * s) *
            ((gip21CBase * s ^ 2) ^ s * fallPow (72 * n) (12 * s)) := by ring
  -- Re-derive the covering bound `bad.card ≤ C(6n,s) * C(n,9s) * fallPow(...) * (72n - 12s)!`.
  let rowsS : Finset (Finset (Fin (6 * n))) := Finset.powersetCard s Finset.univ
  let colsT : Finset (Finset (Fin n)) := Finset.powersetCard (9 * s) Finset.univ
  let badST : Finset (Fin (6 * n)) → Finset (Fin n) → Finset (Equiv.Perm (Fin (72 * n))) :=
    fun S T => Finset.univ.filter fun π =>
      ∀ x ∈ (S ×ˢ (Finset.univ : Finset (Fin 12))).image
          (fun p => (⟨12 * p.1.val + p.2.val, by omega⟩ : Fin (72 * n))),
        π x ∈ (T ×ˢ (Finset.univ : Finset (Fin 72))).image
          (fun p => (⟨72 * p.1.val + p.2.val, by omega⟩ : Fin (72 * n)))
  have hsum_le : (Finset.univ.filter fun π : Equiv.Perm (Fin (72 * n)) =>
      ∃ S : Finset (Fin (6 * n)), S.card = s ∧ (multNeighbors π S).card < 9 * s).card ≤
      Nat.choose (6 * n) s * Nat.choose n (9 * s) *
        (fallPow (72 * (9 * s)) (12 * s) * Nat.factorial (72 * n - 12 * s)) := by
    have hcover : (Finset.univ.filter fun π : Equiv.Perm (Fin (72 * n)) =>
        ∃ S : Finset (Fin (6 * n)), S.card = s ∧ (multNeighbors π S).card < 9 * s) ⊆
        (rowsS ×ˢ colsT).biUnion fun p => badST p.1 p.2 := by
      intro π hπ
      obtain ⟨S, hScard, hlt⟩ := (Finset.mem_filter.mp hπ).2
      have hrem : 9 * s - (multNeighbors π S).card ≤ (Finset.univ \ multNeighbors π S).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem
      let T := multNeighbors π S ∪ E
      have hTcard : T.card = 9 * s := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hEsub), hEcard]
        omega
      refine Finset.mem_biUnion.mpr ⟨(S, T),
        Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
      rcases Finset.mem_image.mp hx with ⟨⟨i, a⟩, hia, rfl⟩
      have hjT : stubCol π i a ∈ T :=
        Finset.subset_union_left (Finset.mem_biUnion.mpr
          ⟨i, (Finset.mem_product.mp hia).1, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩)
      let y := π ⟨12 * i.val + a.val, by omega⟩
      let b : Fin 72 := ⟨y.val % 72, Nat.mod_lt _ (by decide)⟩
      refine Finset.mem_image.mpr ⟨(stubCol π i a, b),
        Finset.mem_product.mpr ⟨hjT, Finset.mem_univ b⟩,
        Fin.ext (by dsimp only [stubCol, b, y]; omega)⟩
    have hcard_each : ∀ p ∈ rowsS ×ˢ colsT,
        (badST p.1 p.2).card = fallPow (72 * (9 * s)) (12 * s) * Nat.factorial (72 * n - 12 * s) := by
      intro ⟨S, T⟩ hp
      have hSc : S.card = s := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
      have hTc : T.card = 9 * s := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
      have hAcard : ((S ×ˢ (Finset.univ : Finset (Fin 12))).image
          (fun p => (⟨12 * p.1.val + p.2.val, by omega⟩ : Fin (72 * n)))).card = 12 * s := by
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_product, hSc, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
        · intro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ heq
          have hv := Fin.mk.inj heq
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have hBcard : ((T ×ˢ (Finset.univ : Finset (Fin 72))).image
          (fun p => (⟨72 * p.1.val + p.2.val, by omega⟩ : Fin (72 * n)))).card = 72 * (9 * s) := by
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_product, hTc, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
        · intro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ heq
          have hv := Fin.mk.inj heq
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have hcnt := card_perm_maps_into_eq (72 * n)
        ((S ×ˢ (Finset.univ : Finset (Fin 12))).image
          (fun p => (⟨12 * p.1.val + p.2.val, by omega⟩ : Fin (72 * n))))
        ((T ×ˢ (Finset.univ : Finset (Fin 72))).image
          (fun p => (⟨72 * p.1.val + p.2.val, by omega⟩ : Fin (72 * n))))
        (by rw [hAcard, hBcard]; omega)
      rw [hAcard, hBcard] at hcnt
      exact hcnt
    calc _ ≤ ((rowsS ×ˢ colsT).biUnion fun p => badST p.1 p.2).card := Finset.card_le_card hcover
      _ ≤ ∑ p ∈ rowsS ×ˢ colsT, (badST p.1 p.2).card := Finset.card_biUnion_le
      _ = (rowsS ×ˢ colsT).card *
            (fallPow (72 * (9 * s)) (12 * s) * Nat.factorial (72 * n - 12 * s)) := by
          rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul]
      _ = Nat.choose (6 * n) s * Nat.choose n (9 * s) *
            (fallPow (72 * (9 * s)) (12 * s) * Nat.factorial (72 * n - 12 * s)) := by
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
            Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hfact := fact_eq_fallPow_mul_fact (72 * n) (12 * s) (by omega)
  have hnat_tot : n ^ (2 * s) *
      (Finset.univ.filter fun π : Equiv.Perm (Fin (72 * n)) =>
        ∃ S : Finset (Fin (6 * n)), S.card = s ∧ (multNeighbors π S).card < 9 * s).card ≤
      (gip21CBase * s ^ 2) ^ s * Nat.factorial (72 * n) := by
    calc n ^ (2 * s) * _
        ≤ n ^ (2 * s) * (Nat.choose (6 * n) s * Nat.choose n (9 * s) *
            (fallPow (72 * (9 * s)) (12 * s) * Nat.factorial (72 * n - 12 * s))) :=
          Nat.mul_le_mul_left _ hsum_le
      _ = (n ^ (2 * s) * (Nat.choose (6 * n) s * Nat.choose n (9 * s) *
            fallPow (72 * (9 * s)) (12 * s))) * Nat.factorial (72 * n - 12 * s) := by ring
      _ ≤ ((gip21CBase * s ^ 2) ^ s * fallPow (72 * n) (12 * s)) *
            Nat.factorial (72 * n - 12 * s) := Nat.mul_le_mul_right _ hnat_bound
      _ = (gip21CBase * s ^ 2) ^ s * Nat.factorial (72 * n) := by rw [Nat.mul_assoc, ← hfact]
  have hreal : ((n : ℝ) ^ 2) ^ s *
      ((Finset.univ.filter fun π : Equiv.Perm (Fin (72 * n)) =>
        ∃ S : Finset (Fin (6 * n)), S.card = s ∧ (multNeighbors π S).card < 9 * s).card : ℝ) ≤
      ((gip21CBase : ℝ) * (s : ℝ) ^ 2) ^ s * (Nat.factorial (72 * n) : ℝ) := by
    have hcast : ((n ^ (2 * s) *
        (Finset.univ.filter fun π : Equiv.Perm (Fin (72 * n)) =>
          ∃ S : Finset (Fin (6 * n)), S.card = s ∧ (multNeighbors π S).card < 9 * s).card : Nat) : ℝ) ≤
        (((gip21CBase * s ^ 2) ^ s * Nat.factorial (72 * n) : Nat) : ℝ) := by
      exact_mod_cast hnat_tot
    simpa [pow_mul, mul_pow] using hcast
  have hden_pos : (0 : ℝ) < ((n : ℝ) ^ 2) ^ s := pow_pos (sq_pos_of_pos (by exact_mod_cast hn)) s
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  linarith

/-- **Unconditional Existence of `(k = 12, Δ = 72)`-Biregular `(n / 23000, 6)`-Boundary-Expanding
`F2Matrix (6 * n) n` (`[GIP21-E1]`):**
For every `n ≥ 1`, there exists `π : Equiv.Perm (Fin (72 * n))` whose `configMatrix π` has row
weight `≤ 12`, column degree `≤ 72`, and `(n / 23000, 6)`-boundary expansion (hence `(n / 23000, 2)`). -/
theorem exists_good_biregular_expander (n : Nat) :
    ∃ π : Equiv.Perm (Fin (72 * n)),
      HasBoundedRowWeight (configMatrix π) 12 ∧
      (∀ j : Fin n, colDegIn (configMatrix π) (List.finRange (6 * n)) j ≤ 72) ∧
      IsBoundaryExpander (configMatrix π) (n / 23000) 6 ∧
      IsBoundaryExpander (configMatrix π) (n / 23000) 2 := by
  classical
  let r := n / 23000
  let badAll : Finset (Equiv.Perm (Fin (72 * n))) :=
    Finset.univ.filter fun π =>
      ∃ S : Finset (Fin (6 * n)), 1 ≤ S.card ∧ S.card ≤ r ∧ (multNeighbors π S).card < 9 * S.card
  let badAt : Nat → Finset (Equiv.Perm (Fin (72 * n))) := fun s =>
    Finset.univ.filter fun π =>
      ∃ S : Finset (Fin (6 * n)), S.card = s ∧ (multNeighbors π S).card < 9 * s
  have hcover : badAll ⊆ (Finset.Icc 1 r).biUnion badAt := by
    intro π hπ
    obtain ⟨S, h1, hrS, hlt⟩ := (Finset.mem_filter.mp hπ).2
    refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨h1, hrS⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, S, rfl, hlt⟩
  have hlt_fact : (badAll.card : ℝ) < (Nat.factorial (72 * n) : ℝ) := by
    have hgeom : ∀ k : Nat, ∑ s ∈ Finset.Icc 1 k, (1 / 2 : ℝ) ^ s = 1 - (1 / 2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
          rw [hIcc, Finset.sum_insert hnot, ih, pow_succ]
          ring
    have hsum_real : (badAll.card : ℝ) ≤
        (∑ s ∈ Finset.Icc 1 r, (1 / 2 : ℝ) ^ s) * (Nat.factorial (72 * n) : ℝ) := by
      have hcard_le : (badAll.card : ℝ) ≤ ∑ s ∈ Finset.Icc 1 r, ((badAt s).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      refine hcard_le.trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun s hs => ?_
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hsr : s ≤ r := (Finset.mem_Icc.mp hs).2
      have hr23 : 23000 * s ≤ n := by
        have hmul := Nat.mul_le_mul_left 23000 hsr
        exact hmul.trans (Nat.mul_div_le n 23000)
      have hnat := bad_config_level_count_le hs1 hr23
      have hcast : ((2 : ℝ) ^ s) * ((badAt s).card : ℝ) ≤ (Nat.factorial (72 * n) : ℝ) := by
        exact_mod_cast hnat
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ s := pow_pos (by norm_num) s
      rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀' h2pos]
      exact hcast
    rw [hgeom r] at hsum_real
    have hfact_pos : (0 : ℝ) < (Nat.factorial (72 * n) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (72 * n)
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ r := pow_pos (by norm_num) r
    nlinarith
  have hlt_nat : badAll.card < (Finset.univ : Finset (Equiv.Perm (Fin (72 * n)))).card := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast hlt_fact
  have hne : (Finset.univ \ badAll).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    omega
  obtain ⟨π, hπ⟩ := hne
  have hgood : ∀ S : Finset (Fin (6 * n)), 1 ≤ S.card → S.card ≤ r →
      9 * S.card ≤ (multNeighbors π S).card := by
    intro S h1 hrS
    by_contra hlt
    have hmem : π ∈ badAll := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, S, h1, hrS, Nat.lt_of_not_le hlt⟩
    exact (Finset.mem_sdiff.mp hπ).2 hmem
  have ⟨hb6, hb2⟩ := configMatrix_boundary_of_mult_exp π hgood
  exact ⟨π, configMatrix_rowWeight_le_12 π, configMatrix_colDeg_le_72 π, hb6, hb2⟩

/-- `1 - o(1)` quantitative bad-configuration upper bound for Corollary 8: for every `n ≥ gip21CBase`,
the fraction of configurations failing `(n / 23000, 6)`-boundary expansion is at most
`((gip21CBase : ℝ) ^ 2 + gip21CBase) / n + 2 * (1 / 2 : ℝ) ^ (Nat.sqrt n)`. -/
theorem bad_config_total_prob_le {n : Nat} (hn : gip21CBase ≤ n) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin (72 * n)) =>
      ∃ S : Finset (Fin (6 * n)), 1 ≤ S.card ∧ S.card ≤ n / 23000 ∧
        (multNeighbors π S).card < 9 * S.card).card : ℝ) ≤
      (((gip21CBase : ℝ) ^ 2 + (gip21CBase : ℝ)) / (n : ℝ) +
        2 * (1 / 2 : ℝ) ^ (Nat.sqrt n)) * (Nat.factorial (72 * n) : ℝ) := by
  classical
  let r := n / 23000
  let badAll : Finset (Equiv.Perm (Fin (72 * n))) :=
    Finset.univ.filter fun π =>
      ∃ S : Finset (Fin (6 * n)), 1 ≤ S.card ∧ S.card ≤ r ∧ (multNeighbors π S).card < 9 * S.card
  let badAt : Nat → Finset (Equiv.Perm (Fin (72 * n))) := fun s =>
    Finset.univ.filter fun π =>
      ∃ S : Finset (Fin (6 * n)), S.card = s ∧ (multNeighbors π S).card < 9 * s
  have hcover : badAll ⊆ (Finset.Icc 1 r).biUnion badAt := by
    intro π hπ
    obtain ⟨S, h1, hrS, hlt⟩ := (Finset.mem_filter.mp hπ).2
    refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨h1, hrS⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, S, rfl, hlt⟩
  have hfact_pos : (0 : ℝ) < (Nat.factorial (72 * n) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (72 * n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (by decide : 1 ≤ gip21CBase) hn
    exact_mod_cast this
  have hC_le_n : (gip21CBase : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let sq := Nat.sqrt n
  -- Split `Icc 1 r` into `{1}`, `Icc 2 (min r sq)`, and `Icc (sq + 1) r`.
  let S₁ : Finset Nat := (Finset.Icc 1 r).filter (· = 1)
  let S₂ : Finset Nat := (Finset.Icc 1 r).filter fun s => 2 ≤ s ∧ s ≤ sq
  let S₃ : Finset Nat := (Finset.Icc 1 r).filter fun s => sq < s
  have hpart : Finset.Icc 1 r ⊆ S₁ ∪ (S₂ ∪ S₃) := by
    intro s hs
    have h1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    by_cases he1 : s = 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, he1⟩)
    · by_cases hle : s ≤ sq
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hs, ⟨by omega, hle⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hs, by omega⟩))
  have hsum_split : ∑ s ∈ Finset.Icc 1 r, ((badAt s).card : ℝ) ≤
      (∑ s ∈ S₁, ((badAt s).card : ℝ)) +
      (∑ s ∈ S₂, ((badAt s).card : ℝ)) +
      (∑ s ∈ S₃, ((badAt s).card : ℝ)) := by
    have hnn : ∀ s : Nat, 0 ≤ ((badAt s).card : ℝ) := fun _ => Nat.cast_nonneg _
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hpart (fun s _ _ => hnn s)
    have h2 : ∑ s ∈ S₁ ∪ (S₂ ∪ S₃), ((badAt s).card : ℝ) ≤
        (∑ s ∈ S₁, ((badAt s).card : ℝ)) + ∑ s ∈ S₂ ∪ S₃, ((badAt s).card : ℝ) := by
      have hi := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂ ∪ S₃) (f := fun s => ((badAt s).card : ℝ))
      have hge : 0 ≤ ∑ s ∈ S₁ ∩ (S₂ ∪ S₃), ((badAt s).card : ℝ) := Finset.sum_nonneg fun s _ => hnn s
      linarith
    have h3 : ∑ s ∈ S₂ ∪ S₃, ((badAt s).card : ℝ) ≤
        (∑ s ∈ S₂, ((badAt s).card : ℝ)) + ∑ s ∈ S₃, ((badAt s).card : ℝ) := by
      have hi := Finset.sum_union_inter (s₁ := S₂) (s₂ := S₃) (f := fun s => ((badAt s).card : ℝ))
      have hge : 0 ≤ ∑ s ∈ S₂ ∩ S₃, ((badAt s).card : ℝ) := Finset.sum_nonneg fun s _ => hnn s
      linarith
    linarith
  have hb1 : ∑ s ∈ S₁, ((badAt s).card : ℝ) ≤
      ((gip21CBase : ℝ) / (n : ℝ)) * (Nat.factorial (72 * n) : ℝ) := by
    by_cases h1r : 1 ≤ r
    · have hS1_eq : S₁ = {1} := by
        ext s; simp only [S₁, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨⟨le_rfl, h1r⟩, rfl⟩
      rw [hS1_eq, Finset.sum_singleton]
      have hlv := bad_config_level_prob_le (n := n) (s := 1) le_rfl (by
        have := Nat.mul_div_le n 23000; omega)
      refine hlv.trans (mul_le_mul_of_nonneg_right ?_ (le_of_lt hfact_pos))
      simp only [pow_one, Nat.cast_one, one_pow, mul_one]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        have : 1 ≤ n := le_trans (by decide : 1 ≤ gip21CBase) hn; exact_mod_cast this
      have hCnn : (0 : ℝ) ≤ (gip21CBase : ℝ) := Nat.cast_nonneg _
      rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
      have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left hn_sq hCnn
    · have hS1_eq : S₁ = ∅ := by
        ext s; simp only [S₁, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hsr⟩, rfl⟩; omega
      rw [hS1_eq, Finset.sum_empty]
      positivity
  have hb2 : ∑ s ∈ S₂, ((badAt s).card : ℝ) ≤
      ((gip21CBase : ℝ) ^ 2 / (n : ℝ)) * (Nat.factorial (72 * n) : ℝ) := by
    have hterm : ∀ s ∈ S₂, ((badAt s).card : ℝ) ≤
        ((gip21CBase : ℝ) ^ 2 / (n : ℝ) ^ 2) * (Nat.factorial (72 * n) : ℝ) := by
      intro s hs
      have hsIcc := (Finset.mem_filter.mp hs).1
      have hs2 := (Finset.mem_filter.mp hs).2.1
      have hssq := (Finset.mem_filter.mp hs).2.2
      have hsr := (Finset.mem_Icc.mp hsIcc).2
      have hr23 : 23000 * s ≤ n := (Nat.mul_le_mul_left 23000 hsr).trans (Nat.mul_div_le n 23000)
      have hlv := bad_config_level_prob_le (by omega) hr23
      refine hlv.trans (mul_le_mul_of_nonneg_right ?_ (le_of_lt hfact_pos))
      have hs2_le_n : (s : ℝ) ^ 2 ≤ (n : ℝ) := by
        have : s * s ≤ n := (Nat.mul_le_mul hssq hssq).trans (Nat.sqrt_le n)
        have hcast : ((s * s : Nat) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        simpa [pow_two] using hcast
      have hfrac_le : ((gip21CBase : ℝ) * (s : ℝ) ^ 2) / (n : ℝ) ^ 2 ≤ (gip21CBase : ℝ) / (n : ℝ) := by
        have hCnn : (0 : ℝ) ≤ (gip21CBase : ℝ) := Nat.cast_nonneg _
        rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
        have hs2n : (s : ℝ) ^ 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hs2n hCnn
      have hle1 : (gip21CBase : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hC_le_n
      calc (((gip21CBase : ℝ) * (s : ℝ) ^ 2) / (n : ℝ) ^ 2) ^ s
          ≤ ((gip21CBase : ℝ) / (n : ℝ)) ^ s := pow_le_pow_left₀ (by positivity) hfrac_le s
        _ ≤ ((gip21CBase : ℝ) / (n : ℝ)) ^ 2 :=
            pow_le_pow_of_le_one (by positivity) hle1 hs2
        _ = (gip21CBase : ℝ) ^ 2 / (n : ℝ) ^ 2 := by rw [div_pow]
    calc ∑ s ∈ S₂, ((badAt s).card : ℝ)
        ≤ ∑ _s ∈ S₂, ((gip21CBase : ℝ) ^ 2 / (n : ℝ) ^ 2) * (Nat.factorial (72 * n) : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (S₂.card : ℝ) * (((gip21CBase : ℝ) ^ 2 / (n : ℝ) ^ 2) * (Nat.factorial (72 * n) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (((gip21CBase : ℝ) ^ 2 / (n : ℝ) ^ 2) * (Nat.factorial (72 * n) : ℝ)) := by
          have hS2_le : S₂.card ≤ n := by
            have hsub : S₂ ⊆ Finset.Icc 1 n := by
              intro s hs
              have hsIcc := (Finset.mem_filter.mp hs).1
              have hsr := (Finset.mem_Icc.mp hsIcc).2
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hsIcc).1,
                hsr.trans (Nat.div_le_self n 23000)⟩
            exact (Finset.card_le_card hsub).trans (by simp)
          have hS2_r : (S₂.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hS2_le
          exact mul_le_mul_of_nonneg_right hS2_r (by positivity)
      _ = ((gip21CBase : ℝ) ^ 2 / (n : ℝ)) * (Nat.factorial (72 * n) : ℝ) := by
          field_simp [ne_of_gt hn_pos]
  have hb3 : ∑ s ∈ S₃, ((badAt s).card : ℝ) ≤
      (2 * (1 / 2 : ℝ) ^ sq) * (Nat.factorial (72 * n) : ℝ) := by
    have hterm : ∀ s ∈ S₃, ((badAt s).card : ℝ) ≤
        (1 / 2 : ℝ) ^ s * (Nat.factorial (72 * n) : ℝ) := by
      intro s hs
      have hsIcc := (Finset.mem_filter.mp hs).1
      have hs1 := (Finset.mem_Icc.mp hsIcc).1
      have hsr := (Finset.mem_Icc.mp hsIcc).2
      have hr23 : 23000 * s ≤ n := (Nat.mul_le_mul_left 23000 hsr).trans (Nat.mul_div_le n 23000)
      have hnat := bad_config_level_count_le hs1 hr23
      have hcast : ((2 : ℝ) ^ s) * ((badAt s).card : ℝ) ≤ (Nat.factorial (72 * n) : ℝ) := by
        exact_mod_cast hnat
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ s := pow_pos (by norm_num) s
      rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀' h2pos]
      exact hcast
    have hgeom_shift : ∀ k : Nat,
        ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (sq + 1 + j) ≤ (1 / 2 : ℝ) ^ sq := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          have hsum_eq : ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (sq + 1 + j) =
              (1 / 2 : ℝ) ^ sq * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
            clear ih
            induction k with
            | zero => simp [pow_succ]; ring
            | succ k ih2 =>
                rw [Finset.sum_range_succ, ih2]
                have hexp : sq + 1 + (k + 1) = sq + (k + 1 + 1) := by omega
                rw [hexp, pow_add (1 / 2 : ℝ) sq (k + 1 + 1), pow_succ (1 / 2 : ℝ) (k + 1)]
                ring
          rw [hsum_eq]
          have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
          have hsq_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ sq := by positivity
          nlinarith
    have hsub : S₃ ⊆ (Finset.range (r + 1)).image (fun j => sq + 1 + j) := by
      intro s hs
      have hsIcc := (Finset.mem_filter.mp hs).1
      have hsr := (Finset.mem_Icc.mp hsIcc).2
      have hgt := (Finset.mem_filter.mp hs).2
      refine Finset.mem_image.mpr ⟨s - (sq + 1), Finset.mem_range.mpr (by omega), by omega⟩
    have hsum_S3 : ∑ s ∈ S₃, (1 / 2 : ℝ) ^ s ≤ 2 * (1 / 2 : ℝ) ^ sq := by
      calc ∑ s ∈ S₃, (1 / 2 : ℝ) ^ s
          ≤ ∑ s ∈ (Finset.range (r + 1)).image (fun j => sq + 1 + j), (1 / 2 : ℝ) ^ s :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = ∑ j ∈ Finset.range (r + 1), (1 / 2 : ℝ) ^ (sq + 1 + j) :=
            Finset.sum_image fun _ _ _ _ h => by omega
        _ ≤ (1 / 2 : ℝ) ^ sq := hgeom_shift (r + 1)
        _ ≤ 2 * (1 / 2 : ℝ) ^ sq := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) sq]
    calc ∑ s ∈ S₃, ((badAt s).card : ℝ)
        ≤ ∑ s ∈ S₃, (1 / 2 : ℝ) ^ s * (Nat.factorial (72 * n) : ℝ) := Finset.sum_le_sum hterm
      _ = (∑ s ∈ S₃, (1 / 2 : ℝ) ^ s) * (Nat.factorial (72 * n) : ℝ) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * (1 / 2 : ℝ) ^ sq) * (Nat.factorial (72 * n) : ℝ) :=
          mul_le_mul_of_nonneg_right hsum_S3 (le_of_lt hfact_pos)
  have hcard_le : (badAll.card : ℝ) ≤ ∑ s ∈ Finset.Icc 1 r, ((badAt s).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hcomb : (badAll.card : ℝ) ≤
      (((gip21CBase : ℝ) / (n : ℝ)) + ((gip21CBase : ℝ) ^ 2 / (n : ℝ)) +
        2 * (1 / 2 : ℝ) ^ sq) * (Nat.factorial (72 * n) : ℝ) := by
    linarith
  calc (badAll.card : ℝ) ≤ _ := hcomb
    _ = (((gip21CBase : ℝ) ^ 2 + (gip21CBase : ℝ)) / (n : ℝ) +
          2 * (1 / 2 : ℝ) ^ sq) * (Nat.factorial (72 * n) : ℝ) := by ring

end BiregularExpander

/-! ## Section 2: Pure-`ℕ` Random-RHS `t = 3` Chernoff Bound (`[GIP21-E1]`) -/

section RandomRHSChernoff

/-- Kernel-checked `[GIP21-E1]` random-RHS Chernoff witness: `4 ^ 7 = 16384 < 19683 = 3 ^ 9`. -/
theorem gip21_e1_rhs_chernoff_witness : 4 ^ 7 < 3 ^ 9 := by decide

/-- Number of rows of `M · x = b` falsified by assignment `x`. -/
def falsifiedRowsCount {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (x : Assignment n) : Nat :=
  (Finset.univ.filter fun i : Fin m => f2Dot (M i) x ≠ b i).card

/-- Pure-`ℕ` generating-function identity for a fixed assignment `x`:
`∑_{b : Fin m → Bool} 3 ^ (m - falsifiedRowsCount M b x) = 4 ^ m`. -/
private theorem sum_three_pow_satisfied {m n : Nat} (M : F2Matrix m n) (x : Assignment n) :
    ∑ b : Fin m → Bool, 3 ^ (m - falsifiedRowsCount M b x) = 4 ^ m := by
  have hterm : ∀ b : Fin m → Bool,
      3 ^ (m - falsifiedRowsCount M b x) =
        ∏ i : Fin m, (if f2Dot (M i) x = b i then 3 else 1) := by
    intro b
    have hsat : (Finset.univ.filter fun i : Fin m => f2Dot (M i) x = b i).card =
        m - falsifiedRowsCount M b x := by
      dsimp only [falsifiedRowsCount]
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin m => f2Dot (M i) x = b i)
          (Finset.univ.filter fun i : Fin m => f2Dot (M i) x ≠ b i) := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
      have hunion : (Finset.univ.filter fun i : Fin m => f2Dot (M i) x = b i) ∪
          (Finset.univ.filter fun i : Fin m => f2Dot (M i) x ≠ b i) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      have hadd := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at hadd
      omega
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hsat]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin m) (bi : Bool) => if f2Dot (M i) x = bi then 3 else 1)]
  have h1 : ∀ i : Fin m, (∑ bi : Bool, if f2Dot (M i) x = bi then 3 else 1) = 4 := by
    intro i; rw [Fintype.sum_bool]; cases f2Dot (M i) x <;> decide
  simp_rw [h1]
  simp

/-- **Quantitative Random-RHS Bad Count (`[GIP21-E1]`):**
For any `n ≥ 1` and any `M : F2Matrix (6 * n) n`, letting `badRHS` be the set of right-hand sides
`b : Fin (6 * n) → Bool` admitting some assignment `x` that falsifies at most `3 * n / 2` rows
(`2 * falsifiedRowsCount M b x ≤ 3 * n`), we have
`badRHS.card ^ 2 * 3 ^ (9 * n) ≤ 4 ^ (7 * n) * (2 ^ (6 * n)) ^ 2`, hence `badRHS.card < 2 ^ (6 * n)`. -/
theorem bad_rhs_count_sq_le {n : Nat} (hn : 1 ≤ n) (M : F2Matrix (6 * n) n) :
    let badRHS : Finset (Fin (6 * n) → Bool) :=
      Finset.univ.filter fun b => ∃ x : Assignment n, 2 * falsifiedRowsCount M b x ≤ 3 * n
    badRHS.card ^ 2 * 3 ^ (9 * n) ≤ 4 ^ (7 * n) * (2 ^ (6 * n)) ^ 2 ∧
    badRHS.card < 2 ^ (6 * n) := by
  classical
  intro badRHS
  let badFor : Assignment n → Finset (Fin (6 * n) → Bool) := fun x =>
    Finset.univ.filter fun b => 2 * falsifiedRowsCount M b x ≤ 3 * n
  have hfor_sq : ∀ x : Assignment n,
      (badFor x).card ^ 2 * 3 ^ (9 * n) ≤ 4 ^ (12 * n) := by
    intro x
    let S : Nat := ∑ b ∈ badFor x, 3 ^ (6 * n - falsifiedRowsCount M b x)
    have hS_le : S ≤ 4 ^ (6 * n) := by
      dsimp only [S]
      calc ∑ b ∈ badFor x, 3 ^ (6 * n - falsifiedRowsCount M b x)
          ≤ ∑ b : Fin (6 * n) → Bool, 3 ^ (6 * n - falsifiedRowsCount M b x) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = 4 ^ (6 * n) := sum_three_pow_satisfied M x
    have hpair : (badFor x).card ^ 2 * 3 ^ (9 * n) ≤ S * S := by
      dsimp only [S]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      calc (badFor x).card ^ 2 * 3 ^ (9 * n)
          = ∑ _b₁ ∈ badFor x, ∑ _b₂ ∈ badFor x, 3 ^ (9 * n) := by
            simp [Finset.sum_const, smul_eq_mul, sq, Nat.mul_assoc]
        _ ≤ ∑ b₁ ∈ badFor x, ∑ b₂ ∈ badFor x,
              3 ^ (6 * n - falsifiedRowsCount M b₁ x) *
                3 ^ (6 * n - falsifiedRowsCount M b₂ x) := by
            refine Finset.sum_le_sum fun b₁ hb₁ => Finset.sum_le_sum fun b₂ hb₂ => ?_
            have h1 := (Finset.mem_filter.mp hb₁).2
            have h2 := (Finset.mem_filter.mp hb₂).2
            rw [← Nat.pow_add]
            exact Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega)
    calc (badFor x).card ^ 2 * 3 ^ (9 * n)
        ≤ S * S := hpair
      _ ≤ 4 ^ (6 * n) * 4 ^ (6 * n) := Nat.mul_le_mul hS_le hS_le
      _ = 4 ^ (12 * n) := by rw [← Nat.pow_add]; congr 1; omega
  have hcover : badRHS ⊆ Finset.univ.biUnion badFor := by
    intro b hb
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hb).2
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have htot_le : badRHS.card ≤ ∑ x : Assignment n, (badFor x).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  -- Cauchy–Schwarz in `ℕ` via `badFor x` max bound: `(∑_x a_x)^2 * 3^(9n) ≤ (2^n * max)^2 * 3^(9n)`!
  have hmax : ∀ x₁ x₂ : Assignment n,
      (badFor x₁).card * (badFor x₂).card * 3 ^ (9 * n) ≤ 4 ^ (12 * n) := by
    intro x₁ x₂
    have h1 := hfor_sq x₁
    have h2 := hfor_sq x₂
    have hsq_le : ((badFor x₁).card * (badFor x₂).card * 3 ^ (9 * n)) ^ 2 ≤ (4 ^ (12 * n)) ^ 2 := by
      calc ((badFor x₁).card * (badFor x₂).card * 3 ^ (9 * n)) ^ 2
          = ((badFor x₁).card ^ 2 * 3 ^ (9 * n)) * ((badFor x₂).card ^ 2 * 3 ^ (9 * n)) := by ring
        _ ≤ 4 ^ (12 * n) * 4 ^ (12 * n) := Nat.mul_le_mul h1 h2
        _ = (4 ^ (12 * n)) ^ 2 := by ring
    by_contra hgt
    have := Nat.pow_lt_pow_left (Nat.lt_of_not_le hgt) (by decide : 2 ≠ 0)
    omega
  have hsq_tot : badRHS.card ^ 2 * 3 ^ (9 * n) ≤ 4 ^ (7 * n) * (2 ^ (6 * n)) ^ 2 := by
    have hsum_sq : (∑ x : Assignment n, (badFor x).card) ^ 2 * 3 ^ (9 * n) ≤
        4 ^ n * 4 ^ (12 * n) := by
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      calc ∑ x₁ : Assignment n, ∑ x₂ : Assignment n,
              (badFor x₁).card * (badFor x₂).card * 3 ^ (9 * n)
          ≤ ∑ _x₁ : Assignment n, ∑ _x₂ : Assignment n, 4 ^ (12 * n) :=
            Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ => hmax x₁ x₂
        _ = 4 ^ n * 4 ^ (12 * n) := by
            have hcardA : Fintype.card (Assignment n) = 2 ^ n := by
              dsimp only [Assignment]
              rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            simp only [Finset.sum_const, Finset.card_univ, hcardA, smul_eq_mul]
            have h4 : 2 ^ n * (2 ^ n * 4 ^ (12 * n)) = 4 ^ n * 4 ^ (12 * n) := by
              have : 2 ^ n * 2 ^ n = 4 ^ n := by
                rw [← Nat.mul_pow]
              rw [← Nat.mul_assoc, this]
            exact h4
    have hpow_eq : 4 ^ n * 4 ^ (12 * n) = 4 ^ (7 * n) * (2 ^ (6 * n)) ^ 2 := by
      have h2_4 : (2 ^ (6 * n)) ^ 2 = 4 ^ (6 * n) := by
        rw [← Nat.pow_mul, show 6 * n * 2 = 2 * (6 * n) by omega, Nat.pow_mul]
      rw [h2_4, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    calc badRHS.card ^ 2 * 3 ^ (9 * n)
        ≤ (∑ x : Assignment n, (badFor x).card) ^ 2 * 3 ^ (9 * n) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left htot_le 2)
      _ ≤ 4 ^ n * 4 ^ (12 * n) := hsum_sq
      _ = 4 ^ (7 * n) * (2 ^ (6 * n)) ^ 2 := hpow_eq
  refine ⟨hsq_tot, ?_⟩
  have hstrict : (4 ^ 7) ^ n < (3 ^ 9) ^ n :=
    Nat.pow_lt_pow_left gip21_e1_rhs_chernoff_witness (by omega)
  rw [← Nat.pow_mul, ← Nat.pow_mul] at hstrict
  have hsq_lt : badRHS.card ^ 2 * 3 ^ (9 * n) < (2 ^ (6 * n)) ^ 2 * 3 ^ (9 * n) := by
    calc badRHS.card ^ 2 * 3 ^ (9 * n)
        ≤ 4 ^ (7 * n) * (2 ^ (6 * n)) ^ 2 := hsq_tot
      _ < 3 ^ (9 * n) * (2 ^ (6 * n)) ^ 2 :=
          Nat.mul_lt_mul_of_pos_right hstrict (Nat.pow_pos (Nat.pow_pos (by decide)))
      _ = (2 ^ (6 * n)) ^ 2 * 3 ^ (9 * n) := Nat.mul_comm _ _
  have hlt2 : badRHS.card ^ 2 < (2 ^ (6 * n)) ^ 2 :=
    Nat.lt_of_mul_lt_mul_right hsq_lt
  by_contra hge
  have := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2
  omega

/-- **Unconditional Existence of Highly Unsatisfiable RHS `b` (`[GIP21-E1]`):**
For every `n ≥ 1` and every `M : F2Matrix (6 * n) n`, there exists `b : Fin (6 * n) → Bool` such
that EVERY assignment `x : Assignment n` falsifies strictly more than `3 * n / 2 = m / 4` rows
of `M · x = b`. -/
theorem exists_highly_unsat_rhs {n : Nat} (hn : 1 ≤ n) (M : F2Matrix (6 * n) n) :
    ∃ b : Fin (6 * n) → Bool, ∀ x : Assignment n, 3 * n < 2 * falsifiedRowsCount M b x := by
  classical
  let badRHS : Finset (Fin (6 * n) → Bool) :=
    Finset.univ.filter fun b => ∃ x : Assignment n, 2 * falsifiedRowsCount M b x ≤ 3 * n
  have hlt : badRHS.card < 2 ^ (6 * n) := (bad_rhs_count_sq_le hn M).2
  have hcardU : (Finset.univ : Finset (Fin (6 * n) → Bool)).card = 2 ^ (6 * n) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hne : (Finset.univ \ badRHS).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hcardU]
    omega
  obtain ⟨b, hb⟩ := hne
  refine ⟨b, fun x => ?_⟩
  by_contra hle
  have hmem : b ∈ badRHS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, Nat.le_of_not_lt hle⟩
  exact (Finset.mem_sdiff.mp hb).2 hmem

/-- Bundled existence of our `(k = 12, Δ = 72)`-biregular, `(n / 23000, 6)`-boundary-expanding,
`> m / 4`-unsatisfiable `6 * n × n` `𝔽₂`-linear system `(M, b)` for every `n ≥ 1`. -/
theorem exists_gip21_expander_xor {n : Nat} (hn : 1 ≤ n) :
    ∃ (M : F2Matrix (6 * n) n) (b : Fin (6 * n) → Bool),
      HasBoundedRowWeight M 12 ∧
      (∀ j : Fin n, colDegIn M (List.finRange (6 * n)) j ≤ 72) ∧
      IsBoundaryExpander M (n / 23000) 6 ∧
      IsBoundaryExpander M (n / 23000) 2 ∧
      (∀ x : Assignment n, 3 * n < 2 * falsifiedRowsCount M b x) ∧
      (∀ x : Assignment n, f2MatVec M x ≠ b) := by
  obtain ⟨π, hwt, hcol, hb6, hb2⟩ := exists_good_biregular_expander n
  obtain ⟨b, hunsat⟩ := exists_highly_unsat_rhs hn (configMatrix π)
  refine ⟨configMatrix π, b, hwt, hcol, hb6, hb2, hunsat, fun x heq => ?_⟩
  have hgt := hunsat x
  have h0 : falsifiedRowsCount (configMatrix π) b x = 0 := by
    dsimp only [falsifiedRowsCount]
    have hempty : (Finset.univ.filter fun i : Fin (6 * n) =>
        f2Dot (configMatrix π i) x ≠ b i) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not]
      exact congrFun heq i
    rw [hempty, Finset.card_empty]
  omega

end RandomRHSChernoff

/-! ## Section 3: Theorems 7, Corollary 8, & Theorem 4 (`BPP^{dt}` vs `psP^{dt}, psQ^{dt}`) -/

section Theorems7And4

/-- **Sensitivity Lower Bound on Bounded-Error Randomized Query Complexity (`s(g) ≤ 3 * R_{1/3}(g)`):**
For every total Boolean function `g : Assignment n → Bool`, every `1/3`-error randomized decision
tree computing `g` of depth `≤ d` satisfies `maxSens g ≤ 3 * d`. -/
theorem maxSens_le_three_mul_randDT_depth {n d : Nat} {g : Assignment n → Bool}
    (T : RandDT n Bool) (hdepth : T.depth ≤ d)
    (herr : ∀ x : Assignment n, T.fnErrProb g x ≤ 1 / 3) :
    maxSens g ≤ 3 * d := by
  classical
  dsimp only [maxSens]
  refine Finset.sup'_le _ _ fun x _ => ?_
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => g (flipBit x i) ≠ g x
  -- For each sensitive bit `i ∈ S`, at least `1/3` of the trees in `T` must query `i` on `x`.
  have hhit : ∀ i ∈ S, (1 / 3 : ℝ) ≤ T.expect fun t => if i ∈ dtQueries t x then 1 else 0 := by
    intro i hi
    have hne : g (flipBit x i) ≠ g x := (Finset.mem_filter.mp hi).2
    have h1 := herr x
    have h2 := herr (flipBit x i)
    have hpt : ∀ e ∈ T.entries,
        (1 : ℝ) ≤ (if i ∈ dtQueries e.2 x then 1 else 0) +
          (if e.2.eval x = g x then 0 else 1) +
          (if e.2.eval (flipBit x i) = g (flipBit x i) then 0 else 1) := by
      intro e _
      by_cases hq : i ∈ dtQueries e.2 x
      · simp only [hq, ↓reduceIte]; split_ifs <;> norm_num
      · have hagree : ∀ v ∈ dtQueries e.2 x, x v = flipBit x i v := by
          intro v hv
          have hvi : v ≠ i := fun h => hq (h ▸ hv)
          exact (flipBit_ne_coord x hvi).symm
        have heq := (dtEval_eq_of_agree e.2 hagree).1
        rw [← heq]
        by_cases hg : e.2.eval x = g x
        · simp only [hq, hg, Ne.symm hne, ↓reduceIte]; norm_num
        · simp only [hq, hg, ↓reduceIte]; split_ifs <;> norm_num
    have hexp_ge := FinDist.expect_le_expect T (f := fun _ => (1 : ℝ))
      (g := fun t => (if i ∈ dtQueries t x then 1 else 0) +
        (if t.eval x = g x then 0 else 1) +
        (if t.eval (flipBit x i) = g (flipBit x i) then 0 else 1)) hpt
    have h1_eq : T.expect (fun _ => (1 : ℝ)) = 1 := by
      dsimp only [FinDist.expect]
      have : (T.entries.map fun e => e.1 * (1 : ℝ)).sum = (T.entries.map Prod.fst).sum := by
        congr 1; refine List.map_congr_left fun e _ => mul_one e.1
      rw [this, T.sum_one]
    have hadd1 : ∀ (f₁ f₂ : QueryDT (Fin n) Bool Bool → ℝ),
        T.expect (fun t => f₁ t + f₂ t) = T.expect f₁ + T.expect f₂ := by
      intro f₁ f₂
      dsimp only [FinDist.expect]
      have hL : ∀ L : List (ℝ × QueryDT (Fin n) Bool Bool),
          (L.map fun e => e.1 * (f₁ e.2 + f₂ e.2)).sum =
            (L.map fun e => e.1 * f₁ e.2).sum + (L.map fun e => e.1 * f₂ e.2).sum := by
        intro L
        induction L with
        | nil => simp
        | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      exact hL T.entries
    rw [h1_eq, hadd1, hadd1] at hexp_ge
    have hfn : ∀ y : Assignment n,
        (T.expect fun t => if t.eval y = g y then (0 : ℝ) else 1) = T.fnErrProb g y := by
      intro y
      dsimp only [RandDT.fnErrProb]
      congr 1; funext t; congr 1
    rw [hfn x, hfn (flipBit x i)] at hexp_ge
    linarith
  have hsum_ge : (S.card : ℝ) * (1 / 3 : ℝ) ≤
      ∑ i ∈ S, T.expect fun t => if i ∈ dtQueries t x then 1 else 0 := by
    calc (S.card : ℝ) * (1 / 3 : ℝ) = ∑ _i ∈ S, (1 / 3 : ℝ) := by simp
      _ ≤ ∑ i ∈ S, T.expect fun t => if i ∈ dtQueries t x then 1 else 0 :=
          Finset.sum_le_sum hhit
  have hsum_swap : (∑ i ∈ S, T.expect fun t => if i ∈ dtQueries t x then 1 else 0) =
      T.expect fun t => ∑ i ∈ S, if i ∈ dtQueries t x then (1 : ℝ) else 0 := by
    dsimp only [FinDist.expect]
    have hL : ∀ L : List (ℝ × QueryDT (Fin n) Bool Bool),
        (∑ i ∈ S, (L.map fun e => e.1 * if i ∈ dtQueries e.2 x then (1 : ℝ) else 0).sum) =
          (L.map fun e => e.1 * ∑ i ∈ S, if i ∈ dtQueries e.2 x then (1 : ℝ) else 0).sum := by
      intro L
      induction L with
      | nil => simp
      | cons e rest ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, Finset.mul_sum]
    exact hL T.entries
  have hexp_le_d : (T.expect fun t => ∑ i ∈ S, if i ∈ dtQueries t x then (1 : ℝ) else 0) ≤ (d : ℝ) := by
    have hpt : ∀ e ∈ T.entries,
        (∑ i ∈ S, if i ∈ dtQueries e.2 x then (1 : ℝ) else 0) ≤ (d : ℝ) := by
      intro e he
      have hcard : (S.filter fun i => i ∈ dtQueries e.2 x).card ≤ d :=
        (Finset.card_le_card (fun i hi => (Finset.mem_filter.mp hi).2)).trans
          ((dtQueries_card_le_dtCost e.2 x).trans
            ((dtCost_le_dtDepth e.2 x).trans ((T.dtDepth_le_depth e he).trans hdepth)))
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hcard
    have hle := FinDist.expect_le_expect T
      (f := fun t => ∑ i ∈ S, if i ∈ dtQueries t x then (1 : ℝ) else 0)
      (g := fun _ => (d : ℝ)) hpt
    have hconst : T.expect (fun _ => (d : ℝ)) = (d : ℝ) := by
      dsimp only [FinDist.expect]
      have hL : ∀ L : List (ℝ × QueryDT (Fin n) Bool Bool),
          (L.map fun e => e.1 * (d : ℝ)).sum = (L.map Prod.fst).sum * (d : ℝ) := by
        intro L
        induction L with
        | nil => simp
        | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [hL, T.sum_one, one_mul]
    rwa [hconst] at hle
  have hreal : (sensAt g x : ℝ) ≤ ((3 * d : Nat) : ℝ) := by
    change (S.card : ℝ) ≤ ((3 * d : Nat) : ℝ)
    push_cast
    linarith
  exact_mod_cast hreal

/-- **GIP '21 Theorem 7 (`psP^{dt}(S_C) = Ω(√n)` & `psQ^{dt}(S_C) = Ω(√n)` for Boundary-Expanding
`k`-XOR):**
For ANY `(r, 2)`-boundary-expanding `M : F2Matrix m n` of row weight `≤ W`, ANY `b : Fin m → Bool`
with `∀ x, f2MatVec M x ≠ b`, and parameters `2 ≤ K`, `3 * K ≤ r`, `2 * W < K`, `D_Z := K - 2`:
1. Every total solver `f : Assignment n → Fin m` of `xorSearchRel M b` has a coordinate indicator
   `g(x) := decide (f x = i*)` with `D_Z - W < exactDeg g` and `D_Z - W < maxSens g ^ 2`;
2. Every `1/3`-error pseudodeterministic classical decision tree of depth `d` satisfies
   `D_Z - W < 9 * d ^ 2`;
3. Every `T`-query `PseudodetQuantumQuery` satisfies `D_Z - W < 36 * T ^ 2`. -/
theorem theorem7_expander_xor_lb {m n r W K : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (hunsat : ∀ x : Assignment n, f2MatVec M x ≠ b)
    (hexp : IsBoundaryExpander M r 2) (hwt : HasBoundedRowWeight M W)
    (hK2 : 2 ≤ K) (h3K : 3 * K ≤ r) (h2W : 2 * W < K) :
    let D_Z := K - 2
    (∀ f : Assignment n → Fin m, (∀ x, f2Dot (M (f x)) x ≠ b (f x)) →
      ∃ i : Fin m,
        D_Z - W < exactDeg (fun x => decide (f x = i)) ∧
        D_Z - W < maxSens (fun x => decide (f x = i)) ^ 2) ∧
    (∀ d : Nat, HasPseudodetSearchDT (xorSearchRel M b hunsat) (1 / 3) d →
      D_Z - W < 9 * d ^ 2) ∧
    (∀ T : Nat, Nonempty (PseudodetQuantumQuery (xorSearchRel M b hunsat) T) →
      D_Z - W < 36 * T ^ 2) := by
  intro D_Z
  have hK1 : 1 ≤ K := by omega
  have hD1 : D_Z + 1 < K := by dsimp only [D_Z]; omega
  have hpc_lb := (f2LinearSystem_pc_pcr_deg_lb (F := ℝ) (by norm_num) (D_Z := D_Z)
    M b hexp hwt hK1 h3K hD1 h2W).1
  have hpart1 : ∀ f : Assignment n → Fin m, (∀ x, f2Dot (M (f x)) x ≠ b (f x)) →
      ∃ i : Fin m,
        D_Z - W < exactDeg (fun x => decide (f x = i)) ∧
        D_Z - W < maxSens (fun x => decide (f x = i)) ^ 2 := by
    intro f hf
    have hex_deg : ∃ i : Fin m, D_Z - W < exactDeg (fun x => decide (f x = i)) := by
      by_contra hall
      push Not at hall
      have hdeg_all : ∀ i : Fin m, ExactDegLe (fun x => decide (f x = i)) (D_Z - W) :=
        fun i => (exactDegLe_exactDeg _).mono_deg (hall i)
      obtain ⟨π, hπ_deg⟩ := lemma12_forward_f2Xor M b hwt f hf hdeg_all
      have hgt := hpc_lb π
      omega
    obtain ⟨i, hi_deg⟩ := hex_deg
    have hhuang := huang_exactDeg_le_spectralSens_sq (fun x => decide (f x = i))
    have hspec := spectralSens_le_maxSens (fun x => decide (f x = i))
    have hsq : spectralSens (fun x => decide (f x = i)) ^ 2 ≤
        (maxSens (fun x => decide (f x = i)) : ℝ) ^ 2 := by
      have := mul_self_le_mul_self (spectralSens_nonneg _) hspec
      rwa [← sq, ← sq] at this
    have hnat_sq : exactDeg (fun x => decide (f x = i)) ≤
        maxSens (fun x => decide (f x = i)) ^ 2 := by
      have hr : (exactDeg (fun x => decide (f x = i)) : ℝ) ≤
          ((maxSens (fun x => decide (f x = i)) ^ 2 : Nat) : ℝ) := by
        push_cast; exact hhuang.trans hsq
      exact_mod_cast hr
    exact ⟨i, hi_deg, lt_of_lt_of_le hi_deg hnat_sq⟩
  refine ⟨hpart1, ?_, ?_⟩
  · intro d ⟨f, hf, T, hTdepth, hTerr⟩
    obtain ⟨i, _, hi_sens⟩ := hpart1 f (fun x => hf x trivial)
    let g : Assignment n → Bool := fun x => decide (f x = i)
    let Tg : RandDT n Bool := T.map (fun t => dtBind t fun y => .leaf (decide (y = i)))
    have hTg_depth : Tg.depth ≤ d := by
      refine RandDT.depth_le_of_all Tg d fun e he => ?_
      dsimp only [Tg, FinDist.map] at he
      rcases List.mem_map.mp he with ⟨e', he', rfl⟩
      have hd' := (T.dtDepth_le_depth e' he').trans hTdepth
      exact (dtBind_depth_le e'.2 (fun y => .leaf (decide (y = i))) (d₂ := 0)
        (fun _ => Nat.le_refl 0)).trans (by omega)
    have hTg_err : ∀ x : Assignment n, Tg.fnErrProb g x ≤ 1 / 3 := by
      intro x
      dsimp only [RandDT.fnErrProb, Tg]
      rw [FinDist.expect_map]
      refine (FinDist.expect_le_expect T fun e _ => ?_).trans (hTerr x trivial)
      rw [dtBind_eval]
      dsimp only [QueryDT.eval, g]
      by_cases heq : e.2.eval x = f x
      · rw [heq]; simp
      · by_cases h1 : decide (e.2.eval x = i) = decide (f x = i)
        · simp [heq, h1]
        · simp [heq, h1]
    have hs_le := maxSens_le_three_mul_randDT_depth Tg hTg_depth hTg_err
    have hsq_le : maxSens g ^ 2 ≤ (3 * d) ^ 2 := Nat.pow_le_pow_left hs_le 2
    dsimp only [g] at hsq_le
    have h9 : (3 * d) ^ 2 = 9 * d ^ 2 := by ring
    omega
  · intro T ⟨A⟩
    obtain ⟨i, hi_deg, _⟩ := hpart1 A.canon (fun x => A.canon_valid x trivial)
    have hq2 : Q2Le (fun x => decide (A.canon x = i)) T := A.toQ2Le i
    have hdeg_le := abkrt21_thm4_deg_le_9_approxDeg_sq (fun x => decide (A.canon x = i))
    have happrox_le := boundedApproxDeg_le_two_mul_of_q2Le hq2
    have hsq_le : boundedApproxDeg (fun x => decide (A.canon x = i)) (1 / 3) ^ 2 ≤ (2 * T) ^ 2 :=
      Nat.pow_le_pow_left happrox_le 2
    have h36 : 9 * (2 * T) ^ 2 = 36 * T ^ 2 := by ring
    calc D_Z - W < exactDeg (fun x => decide (A.canon x = i)) := hi_deg
      _ ≤ 9 * boundedApproxDeg (fun x => decide (A.canon x = i)) (1 / 3) ^ 2 := hdeg_le
      _ ≤ 9 * (2 * T) ^ 2 := Nat.mul_le_mul_left 9 hsq_le
      _ = 36 * T ^ 2 := h36

/-- Deterministic decision tree testing a `t`-tuple of rows of `M · x = b` sequentially and
returning the first falsified row (or row `0` if none is falsified). -/
def testRowTupleDT {m n W : Nat} (hm : 1 ≤ m) (M : F2Matrix m n) (b : Fin m → Bool)
    (rows : List (Fin m)) : QueryDT (Fin n) Bool (Fin m) :=
  match rows with
  | [] => .leaf ⟨0, hm⟩
  | i :: rest =>
      dtBind (xorFalsifiedDT (rowSupport M i) (b i)) fun fals =>
        if fals then .leaf i else testRowTupleDT (W := W) hm M b rest

/-- Depth of `testRowTupleDT` is at most `rows.length * W`. -/
theorem testRowTupleDT_depth_le {m n W : Nat} (hm : 1 ≤ m) (M : F2Matrix m n) (b : Fin m → Bool)
    (hwt : HasBoundedRowWeight M W) (rows : List (Fin m)) :
    dtDepth (testRowTupleDT (W := W) hm M b rows) ≤ rows.length * W := by
  induction rows with
  | nil => simp [testRowTupleDT, dtDepth]
  | cons i rest ih =>
      dsimp only [testRowTupleDT]
      refine (dtBind_depth_le _ _ (d₂ := rest.length * W) fun fals => ?_).trans ?_
      · cases fals
        · exact ih
        · simp [dtDepth]
      · have h1 := (xorFalsifiedDT_depth_le (rowSupport M i) (b i)).trans (hwt i)
        rw [List.length_cons, Nat.add_one_mul]
        omega

/-- If ANY row in `rows` is falsified by `x`, then `testRowTupleDT` returns a falsified row. -/
theorem testRowTupleDT_correct {m n W : Nat} (hm : 1 ≤ m) (M : F2Matrix m n) (b : Fin m → Bool)
    (rows : List (Fin m)) (x : Assignment n)
    (hex : ∃ i ∈ rows, f2Dot (M i) x ≠ b i) :
    f2Dot (M ((testRowTupleDT (W := W) hm M b rows).eval x)) x ≠
      b ((testRowTupleDT (W := W) hm M b rows).eval x) := by
  induction rows with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons i rest ih =>
      dsimp only [testRowTupleDT]
      rw [dtBind_eval, xorFalsifiedDT_eval, xorList_rowSupport_eq_f2Dot]
      by_cases hi : f2Dot (M i) x ≠ b i
      · simp [hi, QueryDT.eval]
      · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]
        apply ih
        rcases hex with ⟨j, hj, hjf⟩
        rcases List.mem_cons.mp hj with rfl | hmem
        · exact absurd hjf hi
        · exact ⟨j, hmem, hjf⟩

/-- **Constant-Query `BPP^{dt}` Upper Bound (`t = 5` Independent Row Sampling):**
If every assignment `x` falsifies strictly more than `m / 4` rows of `M · x = b` (`m ≥ 1`, row
weight `≤ W`), then sampling `t = 5` independent uniform rows solves `xorSearchRel M b` in depth
`≤ 5 * W` with error `≤ (3 / 4) ^ 5 = 243 / 1024 < 1 / 4 < 1 / 3`. -/
theorem xor_t5_rand_ub {m n W : Nat} (hm : 1 ≤ m) (M : F2Matrix m n) (b : Fin m → Bool)
    (hwt : HasBoundedRowWeight M W)
    (hunsat_frac : ∀ x : Assignment n, m < 4 * falsifiedRowsCount M b x)
    (hunsat : ∀ x : Assignment n, f2MatVec M x ≠ b) :
    HasRandSearchDT (xorSearchRel M b hunsat) (243 / 1024) (5 * W) ∧
    HasRandSearchDT (xorSearchRel M b hunsat) (1 / 4) (5 * W) ∧
    HasRandSearchDT (xorSearchRel M b hunsat) (1 / 3) (5 * W) := by
  classical
  let allT : List (Fin 5 → Fin m) := (Finset.univ : Finset (Fin 5 → Fin m)).toList
  have hcardT : allT.length = m ^ 5 := by
    dsimp only [allT]
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm5_pos : (0 : ℝ) < (m : ℝ) ^ 5 := pow_pos hm_pos 5
  let w : ℝ := 1 / (m : ℝ) ^ 5
  let mkT : (Fin 5 → Fin m) → QueryDT (Fin n) Bool (Fin m) :=
    fun σ => testRowTupleDT (W := W) hm M b (List.ofFn σ)
  let T : RandDT n (Fin m) :=
    { entries := allT.map fun σ => (w, mkT σ)
      nonneg := by
        intro e he
        rcases List.mem_map.mp he with ⟨_, _, rfl⟩
        exact div_nonneg zero_le_one (le_of_lt hm5_pos)
      sum_one := by
        rw [List.map_map]; dsimp only [Function.comp_def]
        have hconst : ∀ L : List (Fin 5 → Fin m), (L.map fun _ => w).sum = (L.length : ℝ) * w := by
          intro L; induction L with
          | nil => simp
          | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
              Nat.cast_one, ih]; ring
        rw [hconst, hcardT]; dsimp only [w]; push_cast; field_simp [ne_of_gt hm5_pos] }
  have hdepth : T.depth ≤ 5 * W := by
    refine RandDT.depth_le_of_all T (5 * W) fun e he => ?_
    rcases List.mem_map.mp he with ⟨σ, _, rfl⟩
    exact (testRowTupleDT_depth_le hm M b hwt _).trans (by simp)
  have herr : ∀ x : Assignment n, (xorSearchRel M b hunsat).Dom x →
      T.relErrProb (xorSearchRel M b hunsat).Rel x ≤ 243 / 1024 := by
    intro x _
    let goodRows : Finset (Fin m) := Finset.univ.filter fun i : Fin m => f2Dot (M i) x = b i
    have hgood_le : 4 * goodRows.card < 3 * m := by
      have hdisj : Disjoint goodRows
          (Finset.univ.filter fun i : Fin m => f2Dot (M i) x ≠ b i) := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
      have hunion : goodRows ∪ (Finset.univ.filter fun i : Fin m => f2Dot (M i) x ≠ b i) =
          Finset.univ := by
        ext i; simp only [goodRows, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; exact em _
      have hadd := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at hadd
      have hgt := hunsat_frac x
      dsimp only [falsifiedRowsCount] at hgt
      omega
    have hexp_le : T.relErrProb (xorSearchRel M b hunsat).Rel x ≤
        ((goodRows.card : ℝ) ^ 5) * w := by
      dsimp only [RandDT.relErrProb, FinDist.expect, T]
      rw [List.map_map]; dsimp only [Function.comp_def]
      have hsum_eq : (allT.map fun σ =>
          w * if (xorSearchRel M b hunsat).Rel x ((mkT σ).eval x) then (0 : ℝ) else 1).sum =
          ∑ σ : Fin 5 → Fin m,
            w * if (xorSearchRel M b hunsat).Rel x ((mkT σ).eval x) then (0 : ℝ) else 1 := by
        dsimp only [allT, Finset.toList]
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
        rfl
      rw [hsum_eq, ← Finset.mul_sum]
      have hcnt : (∑ σ : Fin 5 → Fin m,
          if (xorSearchRel M b hunsat).Rel x ((mkT σ).eval x) then (0 : ℝ) else 1) ≤
          (goodRows.card : ℝ) ^ 5 := by
        have hsub : (Finset.univ.filter fun σ : Fin 5 → Fin m =>
            ¬ (xorSearchRel M b hunsat).Rel x ((mkT σ).eval x)) ⊆
            Finset.univ.filter fun σ : Fin 5 → Fin m => ∀ a : Fin 5, σ a ∈ goodRows := by
          intro σ hσ
          have hfail := (Finset.mem_filter.mp hσ).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hne
          have hmem : σ a ∈ List.ofFn σ := List.mem_ofFn.mpr ⟨a, rfl⟩
          exact hfail (testRowTupleDT_correct hm M b (List.ofFn σ) x ⟨σ a, hmem, hne⟩)
        have hcard_good : (Finset.univ.filter fun σ : Fin 5 → Fin m =>
            ∀ a : Fin 5, σ a ∈ goodRows).card = goodRows.card ^ 5 := by
          have hbij : (Finset.univ.filter fun σ : Fin 5 → Fin m =>
              ∀ a : Fin 5, σ a ∈ goodRows).card =
              Fintype.card (Fin 5 → goodRows) := by
            refine Finset.card_bij
              (fun σ hσ a => ⟨σ a, (Finset.mem_filter.mp hσ).2 a⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun σ₁ _ σ₂ _ h => funext fun a => congrArg Subtype.val (congrFun h a))
              (fun τ _ => ⟨fun a => (τ a).val,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => (τ a).property⟩,
                funext fun a => Subtype.ext rfl⟩)
          rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
        have hsum_ite : (∑ σ : Fin 5 → Fin m,
            if (xorSearchRel M b hunsat).Rel x ((mkT σ).eval x) then (0 : ℝ) else 1) =
            ((Finset.univ.filter fun σ : Fin 5 → Fin m =>
              ¬ (xorSearchRel M b hunsat).Rel x ((mkT σ).eval x)).card : ℝ) := by
          have hrew : ∀ σ : Fin 5 → Fin m,
              (if (xorSearchRel M b hunsat).Rel x ((mkT σ).eval x) then (0 : ℝ) else 1) =
                (if ¬ (xorSearchRel M b hunsat).Rel x ((mkT σ).eval x) then (1 : ℝ) else 0) := by
            intro σ; by_cases h : (xorSearchRel M b hunsat).Rel x ((mkT σ).eval x) <;> simp [h]
          simp_rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum_ite]
        exact_mod_cast (Finset.card_le_card hsub).trans (le_of_eq hcard_good)
      have hw_nn : 0 ≤ w := div_nonneg zero_le_one (le_of_lt hm5_pos)
      calc w * (∑ σ : Fin 5 → Fin m,
            if (xorSearchRel M b hunsat).Rel x ((mkT σ).eval x) then (0 : ℝ) else 1)
          ≤ w * ((goodRows.card : ℝ) ^ 5) := mul_le_mul_of_nonneg_left hcnt hw_nn
        _ = (goodRows.card : ℝ) ^ 5 * w := mul_comm _ _
    refine hexp_le.trans ?_
    dsimp only [w]
    rw [mul_one_div, ← div_pow]
    have hg_r : (goodRows.card : ℝ) / (m : ℝ) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 4)]
      have hcast : (4 : ℝ) * (goodRows.card : ℝ) ≤ 3 * (m : ℝ) := by
        exact_mod_cast le_of_lt hgood_le
      linarith
    calc ((goodRows.card : ℝ) / (m : ℝ)) ^ 5
        ≤ (3 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hg_r 5
      _ = 243 / 1024 := by norm_num
  exact ⟨⟨T, hdepth, herr⟩,
    ⟨T, hdepth, fun x hx => (herr x hx).trans (by norm_num)⟩,
    ⟨T, hdepth, fun x hx => (herr x hx).trans (by norm_num)⟩⟩

/-- **GIP '21 Corollary 8 (`BPP^{dt}(S_C) = O(1)` vs `psP^{dt}, psQ^{dt}(S_C) = Ω(√n)` with
`1 - o(1)` Random-Draw Probability):**
For every `n ≥ 1725000` (so `r = n / 23000 ≥ 75`, `K = r / 3 ≥ 25 > 24 = 2 * 12`):
1. Every `(π, b)` in the good set (which occupies `≥ 1 - o(1)` of all `(72 * n)! * 2 ^ (6 * n)`
   biregular configurations & right-hand sides!) satisfies BOTH `BPP^{dt}(S_C) ≤ 60` (at error
   `243 / 1024 < 1 / 4 < 1 / 3`) AND `psP^{dt}(S_C), psQ^{dt}(S_C) = Ω(√n)`.
2. Explicit unconditional existence of `(M, b)` exhibiting the separation for every `n ≥ 1725000`. -/
theorem corollary8_biregular_xor_separation {n : Nat} (hn : 1725000 ≤ n) :
    let D_Z := (n / 23000) / 3 - 2
    ∃ (M : F2Matrix (6 * n) n) (b : Fin (6 * n) → Bool)
      (hunsat : ∀ x : Assignment n, f2MatVec M x ≠ b),
      HasBoundedRowWeight M 12 ∧
      (∀ j : Fin n, colDegIn M (List.finRange (6 * n)) j ≤ 72) ∧
      IsBoundaryExpander M (n / 23000) 6 ∧
      (∀ x : Assignment n, 3 * n < 2 * falsifiedRowsCount M b x) ∧
      HasRandSearchDT (xorSearchRel M b hunsat) (1 / 4) 60 ∧
      HasRandSearchDT (xorSearchRel M b hunsat) (1 / 3) 60 ∧
      (∀ d : Nat, HasPseudodetSearchDT (xorSearchRel M b hunsat) (1 / 3) d →
        D_Z - 12 < 9 * d ^ 2) ∧
      (∀ T : Nat, Nonempty (PseudodetQuantumQuery (xorSearchRel M b hunsat) T) →
        D_Z - 12 < 36 * T ^ 2) := by
  intro D_Z
  obtain ⟨M, b, hwt, hcol, hb6, hb2, hfrac, hunsat⟩ := exists_gip21_expander_xor (n := n) (by omega)
  have hK2 : 2 ≤ (n / 23000) / 3 := by omega
  have h3K : 3 * ((n / 23000) / 3) ≤ n / 23000 := Nat.mul_div_le _ 3
  have h2W : 2 * 12 < (n / 23000) / 3 := by omega
  obtain ⟨_, hpsP, hpsQ⟩ := theorem7_expander_xor_lb M b hunsat hb2 hwt hK2 h3K h2W
  have hfrac4 : ∀ x : Assignment n, 6 * n < 4 * falsifiedRowsCount M b x := by
    intro x; have := hfrac x; omega
  obtain ⟨_, hrand4, hrand3⟩ := xor_t5_rand_ub (by omega) M b hwt hfrac4 hunsat
  exact ⟨M, b, hunsat, hwt, hcol, hb6, hfrac, hrand4, hrand3, hpsP, hpsQ⟩

/-- Any Boolean function `g : Assignment n → Bool` depending only on coordinates in a finset `V`
has `ExactDegLe g V.card`. -/
theorem exactDegLe_of_depends_on_finset {n : Nat} (g : Assignment n → Bool)
    (V : Finset (Fin n))
    (hdep : ∀ x y : Assignment n, (∀ v ∈ V, x v = y v) → g x = g y) :
    ExactDegLe g V.card := by
  classical
  let ind : Assignment n → Assignment n → ℝ := fun τ x =>
    ∏ v ∈ V, if τ v then bitVal ℝ (x v) else 1 - bitVal ℝ (x v)
  have hind_deg : ∀ τ : Assignment n, DegLe ℝ (ind τ) V.card := by
    intro τ
    dsimp only [ind]
    have hgen : ∀ s : Finset (Fin n),
        DegLe ℝ (fun x => ∏ v ∈ s, if τ v then bitVal ℝ (x v) else 1 - bitVal ℝ (x v)) s.card := by
      intro s
      induction s using Finset.induction with
      | empty =>
          refine (degLe_const (1 : ℝ)).congr fun x => by simp
      | @insert a U ha ih =>
          rw [Finset.card_insert_of_notMem ha]
          have hfac : DegLe ℝ (fun x => if τ a then bitVal ℝ (x a) else 1 - bitVal ℝ (x a)) 1 := by
            cases hta : τ a
            · refine ((degLe_const (1 : ℝ)).mono_deg (Nat.zero_le 1) |>.sub
                (degLe_bit (R := ℝ) a)).congr fun x => by simp
            · exact (degLe_bit (R := ℝ) a).congr fun x => by simp
          refine ((hfac.mul ih).mono_deg (by omega)).congr fun x => by
            rw [Finset.prod_insert ha]
    exact hgen V
  let S : Finset (Assignment n) :=
    Finset.univ.filter fun τ : Assignment n => ∀ v : Fin n, v ∉ V → τ v = false
  refine (DegLe.sum S (fun τ _ => (hind_deg τ).const_mul (bitVal ℝ (g τ)))).congr fun x => ?_
  let τx : Assignment n := fun v => if v ∈ V then x v else false
  have hτx_mem : τx ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by simp [τx, hv]⟩
  have hagree : g τx = g x := hdep τx x fun v hv => by simp [τx, hv]
  rw [Finset.sum_eq_single τx]
  · have h1 : ind τx x = 1 := by
      dsimp only [ind]
      refine Finset.prod_eq_one fun v hv => ?_
      dsimp only [τx]; simp only [hv, ↓reduceIte]
      cases x v <;> simp [bitVal]
    rw [h1, mul_one, hagree]
  · intro τ hτ hne
    have hex_diff : ∃ v ∈ V, τ v ≠ x v := by
      by_contra hall
      push Not at hall
      apply hne
      funext v
      by_cases hv : v ∈ V
      · simp [τx, hv, hall v hv]
      · simp [τx, hv, (Finset.mem_filter.mp hτ).2 v hv]
    obtain ⟨v₀, hv₀V, hdiff⟩ := hex_diff
    have h0 : ind τ x = 0 := by
      dsimp only [ind]
      refine Finset.prod_eq_zero hv₀V ?_
      cases hτv : τ v₀ <;> cases hxv : x v₀ <;> simp_all [bitVal]
    rw [h0, mul_zero]
  · intro hnot; exact absurd hτx_mem hnot

/-- **GIP '21 Theorem 4 (`BPP^{dt}(FIND1 M) = O(1)` vs `psP^{dt}(FIND1 M), psQ^{dt}(FIND1 M) = Ω(√M)`):**
For EVERY input length `M ≥ 255000000` (putting `n := M / 51 ≥ 5000000`, so
`D_Z := (n / 23000) / 3 - 2 ≥ 70 > 60`):
1. `BPP^{dt}(FIND1 M) ≤ 2` (error `≤ 1 / 4 ≤ 1 / 3`);
2. Every `1/3`-error pseudodeterministic classical decision tree solving `FIND1 M` of depth `p`
   satisfies `D_Z - 12 < 9 * (p * 72 + 60) ^ 2` (hence `p = Ω(√M)`);
3. Every `T`-query `PseudodetQuantumQuery` solving `FIND1 M` satisfies
   `D_Z - 60 < 129600 * T ^ 2` (hence `T = Ω(√M)`). -/
theorem theorem4_find1_separation {M : Nat} (hM : 255000000 ≤ M) :
    let n := M / 51
    let D_Z := (n / 23000) / 3 - 2
    HasRandSearchDT (find1Rel M (by omega)) (1 / 4) 2 ∧
    HasRandSearchDT (find1Rel M (by omega)) (1 / 3) 2 ∧
    (∀ p : Nat, HasPseudodetSearchDT (find1Rel M (by omega)) (1 / 3) p →
      D_Z - 12 < 9 * (p * 72 + 60) ^ 2) ∧
    (∀ T : Nat, Nonempty (PseudodetQuantumQuery (find1Rel M (by omega)) T) →
      D_Z - 60 < 129600 * T ^ 2) := by
  classical
  intro n D_Z
  have hn_ge : 5000000 ≤ n := by dsimp only [n]; omega
  have hlo : 51 * n ≤ M := Nat.mul_div_le M 51
  have hhi : M < 51 * (n + 1) := by dsimp only [n]; omega
  obtain ⟨Mmat, b, hunsat, hwt, _, hb6, hfrac, hrand4, _, hpsP_xor, _⟩ :=
    corollary8_biregular_xor_separation (n := n) (by omega)
  have hb2 : IsBoundaryExpander Mmat (n / 23000) 2 :=
    fun I hnd hlen => (Nat.mul_le_mul_right I.length (by decide : 2 ≤ 6)).trans (hb6 I hnd hlen)
  obtain ⟨hf_ub4, hf_ub3⟩ := find1_rand_ub M (by omega)
  refine ⟨hf_ub4, hf_ub3, ?_, ?_⟩
  · -- Classical `psP^{dt}(FIND1 M) = Ω(√M)` via Theorem 3 (`[GIP21-E3]`) + Padding Reduction.
    intro p hFind1
    have h23 := find1_pad_false_reduction (n := n) (M := M) (by omega) hlo hhi hFind1
    obtain ⟨f', hf'_solves, T', hT'depth, hT'err⟩ := h23
    let V := verif_xorSearchRel Mmat b hunsat hwt
    obtain ⟨TR, hTRdepth, hTRerr⟩ := hrand4
    obtain ⟨F, hFdepth, hFgood⟩ := exists_subfamily_51n (by omega) (xorSearchRel Mmat b hunsat) TR
      hTRdepth hTRerr
    let zOf : Assignment n → Assignment (51 * n) := fun x i => (V.tree ((F i).eval x)).eval x
    have hz_dom : ∀ x : Assignment n, (find1TwoThirdsRel n (by omega)).Dom (zOf x) := by
      intro x
      dsimp only [find1TwoThirdsRel, hammingWt]
      obtain ⟨G, hGcard, hGrel⟩ := hFgood x trivial
      have hsub : G ⊆ Finset.univ.filter fun i : Fin (51 * n) => zOf x i = true := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (V.sound_complete x _ trivial).mpr (hGrel i hi)⟩
      exact lt_of_lt_of_le hGcard (Finset.card_le_card hsub)
    have hps_S : HasPseudodetSearchDT (xorSearchRel Mmat b hunsat) (1 / 3) (p * 72 + 60) := by
      refine ⟨fun x => (F (f' (zOf x))).eval x, fun x _ =>
        (V.sound_complete x _ trivial).mp (hf'_solves (zOf x) (hz_dom x)),
        T'.map (simulateViaFind1DT F V.tree), ?_, ?_⟩
      · refine RandDT.depth_le_of_all _ _ fun e he => ?_
        dsimp only [FinDist.map] at he
        rcases List.mem_map.mp he with ⟨e', he', rfl⟩
        have hd' := (T'.dtDepth_le_depth e' he').trans hT'depth
        exact (simulateViaFind1DT_depth_le F V.tree hFdepth V.depth_le e'.2).trans
          (by have := Nat.mul_le_mul_right 72 hd'; omega)
      · intro x _
        dsimp only [RandDT.fnErrProb]
        rw [FinDist.expect_map]
        refine (FinDist.expect_le_expect T' fun e _ => ?_).trans (hT'err (zOf x) (hz_dom x))
        rw [simulateViaFind1DT_eval]
        by_cases heq : e.2.eval (zOf x) = f' (zOf x)
        · rw [heq]; simp
        · split_ifs <;> norm_num
    exact hpsP_xor (p * 72 + 60) hps_S
  · -- Quantum `psQ^{dt}(FIND1 M) = Ω(√M)` via `t = 5` tuples + `lemma12_forward_f2Xor_tuples` + ABKRT21.
    intro T ⟨A⟩
    -- Build `51 * n` deterministic `5`-tuples of rows such that every `x` falsifies `> 34 * n` tuples.
    let m := 6 * n
    let tupRel : PromiseSearchRel n (Fin 5 → Fin m) :=
      PromiseSearchRel.ofTotal
        (fun x σ => ∃ a : Fin 5, f2Dot (Mmat (σ a)) x ≠ b (σ a))
        (fun x => by
          obtain ⟨i, hi⟩ := (xorSearchRel Mmat b hunsat).total x trivial
          exact ⟨fun _ => i, ⟨0, by decide⟩, hi⟩)
    let allT : List (Fin 5 → Fin m) := (Finset.univ : Finset (Fin 5 → Fin m)).toList
    have hcardT : allT.length = m ^ 5 := by
      dsimp only [allT]
      rw [Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp only [m]; positivity
    have hm5_pos : (0 : ℝ) < (m : ℝ) ^ 5 := pow_pos hm_pos 5
    let w : ℝ := 1 / (m : ℝ) ^ 5
    let TR5 : RandDT n (Fin 5 → Fin m) :=
      { entries := allT.map fun σ => (w, .leaf σ)
        nonneg := by
          intro e he
          rcases List.mem_map.mp he with ⟨_, _, rfl⟩
          exact div_nonneg zero_le_one (le_of_lt hm5_pos)
        sum_one := by
          rw [List.map_map]; dsimp only [Function.comp_def]
          have hconst : ∀ L : List (Fin 5 → Fin m), (L.map fun _ => w).sum = (L.length : ℝ) * w := by
            intro L; induction L with
            | nil => simp
            | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons,
                Nat.cast_add, Nat.cast_one, ih]; ring
          rw [hconst, hcardT]; dsimp only [w]; push_cast; field_simp [ne_of_gt hm5_pos] }
    have hTR5_depth : TR5.depth ≤ 0 := by
      refine RandDT.depth_le_of_all TR5 0 fun e he => ?_
      rcases List.mem_map.mp he with ⟨_, _, rfl⟩; simp [dtDepth]
    have hTR5_err : ∀ x : Assignment n, tupRel.Dom x → TR5.relErrProb tupRel.Rel x ≤ 1 / 4 := by
      intro x _
      let goodRows : Finset (Fin m) := Finset.univ.filter fun i : Fin m => f2Dot (Mmat i) x = b i
      have hgood_le : 4 * goodRows.card < 3 * m := by
        have hdisj : Disjoint goodRows
            (Finset.univ.filter fun i : Fin m => f2Dot (Mmat i) x ≠ b i) := by
          rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
        have hunion : goodRows ∪ (Finset.univ.filter fun i : Fin m => f2Dot (Mmat i) x ≠ b i) =
            Finset.univ := by
          ext i; simp only [goodRows, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]; exact em _
        have hadd := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin] at hadd
        have hgt := hfrac x
        change 3 * n < 2 * (Finset.univ.filter fun i : Fin m => f2Dot (Mmat i) x ≠ b i).card at hgt
        omega
      have hsum_eq : TR5.relErrProb tupRel.Rel x =
          w * ((Finset.univ.filter fun σ : Fin 5 → Fin m =>
            ∀ a : Fin 5, σ a ∈ goodRows).card : ℝ) := by
        dsimp only [RandDT.relErrProb, FinDist.expect, TR5]
        rw [List.map_map]; dsimp only [Function.comp_def]
        have hlist : (allT.map fun σ =>
            w * if tupRel.Rel x ((QueryDT.leaf σ).eval x) then (0 : ℝ) else 1).sum =
            ∑ σ : Fin 5 → Fin m,
              w * if tupRel.Rel x σ then (0 : ℝ) else 1 := by
          dsimp only [allT, Finset.toList]
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]; rfl
        rw [hlist, ← Finset.mul_sum]
        congr 1
        have hrew : ∀ σ : Fin 5 → Fin m,
            (if tupRel.Rel x σ then (0 : ℝ) else 1) =
              if (∀ a : Fin 5, σ a ∈ goodRows) then (1 : ℝ) else 0 := by
          intro σ
          have hiff : (¬ tupRel.Rel x σ) ↔ ∀ a : Fin 5, σ a ∈ goodRows := by
            dsimp only [tupRel, PromiseSearchRel.ofTotal, goodRows]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not]
          by_cases h : tupRel.Rel x σ
          · have hnot : ¬ ∀ a : Fin 5, σ a ∈ goodRows := fun ha => (hiff.mpr ha) h
            simp [h, hnot]
          · simp [h, hiff.mp h]
        simp_rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_good : (Finset.univ.filter fun σ : Fin 5 → Fin m =>
          ∀ a : Fin 5, σ a ∈ goodRows).card = goodRows.card ^ 5 := by
        have hbij : (Finset.univ.filter fun σ : Fin 5 → Fin m =>
            ∀ a : Fin 5, σ a ∈ goodRows).card = Fintype.card (Fin 5 → goodRows) := by
          refine Finset.card_bij
            (fun σ hσ a => ⟨σ a, (Finset.mem_filter.mp hσ).2 a⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => funext fun a => congrArg Subtype.val (congrFun h a))
            (fun τ _ => ⟨fun a => (τ a).val,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => (τ a).property⟩,
              funext fun a => Subtype.ext rfl⟩)
        rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      rw [hsum_eq, hcard_good]
      dsimp only [w]
      rw [one_div_mul_eq_div, Nat.cast_pow, ← div_pow]
      have hg_r : (goodRows.card : ℝ) / (m : ℝ) ≤ 3 / 4 := by
        rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 4)]
        have hcast : (4 : ℝ) * (goodRows.card : ℝ) ≤ 3 * (m : ℝ) := by
          exact_mod_cast le_of_lt hgood_le
        linarith
      calc ((goodRows.card : ℝ) / (m : ℝ)) ^ 5
          ≤ (3 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hg_r 5
        _ ≤ 1 / 4 := by norm_num
    obtain ⟨F, hFdepth, hFgood⟩ := exists_subfamily_51n (by omega) tupRel TR5 hTR5_depth hTR5_err
    -- Each `F u` has depth `0`, so it is a constant `5`-tuple `tuples u : Fin 5 → Fin m`.
    let tuples : Fin (51 * n) → Fin 5 → Fin m := fun u => (F u).eval (fun _ => false)
    have hF_const : ∀ u (x : Assignment n), (F u).eval x = tuples u := by
      intro u x
      have hd0 : dtDepth (F u) = 0 := Nat.le_zero.mp (hFdepth u)
      cases hFu : F u with
      | leaf σ => simp [tuples, hFu, QueryDT.eval]
      | branch _ _ => rw [hFu] at hd0; simp [dtDepth] at hd0
    let gBit : Fin M → Assignment n → Bool := fun j x =>
      if hj : j.val < 51 * n then
        decide (∃ a : Fin 5, f2Dot (Mmat (tuples ⟨j.val, hj⟩ a)) x ≠ b (tuples ⟨j.val, hj⟩ a))
      else false
    have hgBit_deg : ∀ j : Fin M, ExactDegLe (gBit j) 60 := by
      intro j
      by_cases hj : j.val < 51 * n
      · let V : Finset (Fin n) :=
          Finset.univ.biUnion fun a : Fin 5 => (rowSupport Mmat (tuples ⟨j.val, hj⟩ a)).toFinset
        have hVcard : V.card ≤ 60 := by
          calc V.card ≤ ∑ a : Fin 5, (rowSupport Mmat (tuples ⟨j.val, hj⟩ a)).toFinset.card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _a : Fin 5, 12 := Finset.sum_le_sum fun a _ =>
                (List.toFinset_card_le _).trans (hwt _)
            _ = 60 := by simp
        refine (exactDegLe_of_depends_on_finset (gBit j) V ?_).mono_deg hVcard
        intro x y hagree
        dsimp only [gBit]
        simp only [hj, ↓reduceDIte]
        congr 1
        refine propext (exists_congr fun a => ?_)
        have hdot : f2Dot (Mmat (tuples ⟨j.val, hj⟩ a)) x =
            f2Dot (Mmat (tuples ⟨j.val, hj⟩ a)) y := by
          rw [← xorList_rowSupport_eq_f2Dot, ← xorList_rowSupport_eq_f2Dot]
          have hxl : ∀ L : List (Fin n), (∀ v ∈ L, x v = y v) → xorList x L = xorList y L := by
            intro L
            induction L with
            | nil => intro _; rfl
            | cons v vs ih =>
                intro hL
                dsimp only [xorList]
                rw [hL v List.mem_cons_self, ih fun u hu => hL u (List.mem_cons_of_mem v hu)]
          refine hxl _ fun v hv => hagree v ?_
          exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, List.mem_toFinset.mpr hv⟩
        rw [hdot]
      · refine ((degLe_zero_fun 60).congr fun x => ?_)
        dsimp only [gBit]; simp [hj, bitVal]
    let zVec : Assignment n → Assignment M := fun x j => gBit j x
    have hz_dom : ∀ x : Assignment n, (find1Rel M (by omega)).Dom (zVec x) := by
      intro x
      dsimp only [find1Rel, hammingWt]
      obtain ⟨G, hGcard, hGrel⟩ := hFgood x trivial
      let G' : Finset (Fin M) := G.image fun u => ⟨u.val, lt_of_lt_of_le u.isLt hlo⟩
      have hG'_card : G'.card = G.card :=
        Finset.card_image_of_injective _ fun _ _ h => Fin.ext (Fin.mk.inj h)
      have hsub : G' ⊆ Finset.univ.filter fun j : Fin M => zVec x j = true := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨u, huG, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [zVec, gBit]
        simp only [u.isLt, ↓reduceDIte, decide_eq_true_eq]
        have hrel := hGrel u huG
        rwa [hF_const u x] at hrel
      have hle := Finset.card_le_card hsub
      rw [hG'_card] at hle
      omega
    have hcanon_lt : ∀ x : Assignment n, (A.canon (zVec x)).val < 51 * n := by
      intro x
      have ht := A.canon_valid (zVec x) (hz_dom x)
      dsimp only [find1Rel, zVec, gBit] at ht
      split_ifs at ht with hlt
      exact hlt
    let hSol : Assignment n → Fin (51 * n) := fun x => ⟨(A.canon (zVec x)).val, hcanon_lt x⟩
    have hhSol_valid : ∀ x : Assignment n,
        ∃ a : Fin 5, f2Dot (Mmat (tuples (hSol x) a)) x ≠ b (tuples (hSol x) a) := by
      intro x
      have ht := A.canon_valid (zVec x) (hz_dom x)
      change (if hj : (A.canon (zVec x)).val < 51 * n then
        decide (∃ a : Fin 5, f2Dot (Mmat (tuples ⟨(A.canon (zVec x)).val, hj⟩ a)) x ≠
          b (tuples ⟨(A.canon (zVec x)).val, hj⟩ a)) else false) = true at ht
      simp only [hcanon_lt x, ↓reduceDIte, decide_eq_true_eq] at ht
      exact ht
    -- Every coordinate indicator `decide (hSol x = u)` has `boundedApproxDeg ≤ 2 * T * 60 = 120 * T`.
    have happrox_u : ∀ u : Fin (51 * n),
        boundedApproxDeg (fun x => decide (hSol x = u)) (1 / 3) ≤ 120 * T := by
      intro u
      let yM : Fin M := ⟨u.val, lt_of_lt_of_le u.isLt hlo⟩
      have hdeg_comp : DegLe ℝ (fun x => A.outProb (zVec x) yM) (120 * T) := by
        have h1 := degLe_comp_bool (A.outProb_degLe yM) gBit hgBit_deg
        exact h1.mono_deg (by omega)
      refine boundedApproxDeg_le ⟨fun x => A.outProb (zVec x) yM, hdeg_comp, fun x => ?_⟩
      have hbounds := A.outProb_bounds (zVec x) yM
      have happrox := abs_le.mp (A.outProb_approx_on_dom yM (hz_dom x))
      have heq_iff : (A.canon (zVec x) = yM) ↔ (hSol x = u) := by
        simp only [Fin.ext_iff, hSol, yM]
      constructor
      · intro hf
        have hne : A.canon (zVec x) ≠ yM := fun h => by
          have : hSol x = u := heq_iff.mp h
          simp [this] at hf
        simp only [hne, decide_false, bitVal, Bool.false_eq_true, ↓reduceIte, sub_zero] at happrox
        exact ⟨hbounds.1, happrox.2⟩
      · intro ht
        have heq : A.canon (zVec x) = yM := heq_iff.mpr (of_decide_eq_true ht)
        simp only [heq, decide_true, bitVal, ↓reduceIte] at happrox
        exact ⟨by linarith, hbounds.2⟩
    have hex_deg : ∃ u : Fin (51 * n),
        D_Z - 60 < exactDeg (fun x => decide (hSol x = u)) := by
      by_contra hall
      push Not at hall
      have hdeg_all : ∀ u : Fin (51 * n),
          ExactDegLe (fun x => decide (hSol x = u)) (D_Z - 60) :=
        fun u => (exactDegLe_exactDeg _).mono_deg (hall u)
      obtain ⟨π, hπ_deg⟩ :=
        lemma12_forward_f2Xor_tuples Mmat b hwt tuples hSol hhSol_valid hdeg_all
      have hK1 : 1 ≤ (n / 23000) / 3 := by omega
      have h3K : 3 * ((n / 23000) / 3) ≤ n / 23000 := Nat.mul_div_le _ 3
      have h2W : 2 * 12 < (n / 23000) / 3 := by omega
      have hD1 : D_Z + 1 < (n / 23000) / 3 := by dsimp only [D_Z]; omega
      have hgt := (f2LinearSystem_pc_pcr_deg_lb (F := ℝ) (by norm_num) (D_Z := D_Z)
        Mmat b hb2 hwt hK1 h3K hD1 h2W).1 π
      omega
    obtain ⟨u, hu_deg⟩ := hex_deg
    have h9 := abkrt21_thm4_deg_le_9_approxDeg_sq (fun x => decide (hSol x = u))
    have hsq := Nat.pow_le_pow_left (happrox_u u) 2
    calc D_Z - 60 < exactDeg (fun x => decide (hSol x = u)) := hu_deg
      _ ≤ 9 * boundedApproxDeg (fun x => decide (hSol x = u)) (1 / 3) ^ 2 := h9
      _ ≤ 9 * (120 * T) ^ 2 := Nat.mul_le_mul_left 9 hsq
      _ = 129600 * T ^ 2 := by ring

end Theorems7And4

/-! ## Section 4: Hypercube Proper-Coloring Block Sensitivity (Theorem 14, `[GIP21-E4]`) -/

section HypercubeColoring

/-- **Hypercube Proper Coloring (GIP '21 Definition 13):**
a coloring `c : Assignment m → Fin m` such that every nonzero vertex `β` (`0 < hammingWt β`) is
colored by the index of one of its `1`-coordinates (`β (c β) = true`). -/
def IsProperHypercubeColoring {m : Nat} (c : Assignment m → Fin m) : Prop :=
  ∀ β : Assignment m, 0 < hammingWt β → β (c β) = true

/-- **Greedy Independent Set in Bounded-Degree Graphs (`[GIP21-E4]`):**
For any finite set `S` and symmetric conflict relation `conf` of maximum degree `≤ D` on `S`,
there exists an independent subset `S' ⊆ S` with `S.card ≤ (D + 1) * S'.card`. -/
theorem greedy_independent_set_bounded_deg {α : Type} [DecidableEq α]
    (conf : α → α → Prop) [DecidableRel conf] (hconf_symm : ∀ u v, conf u v → conf v u) (D : Nat) :
    ∀ (k : Nat) (S : Finset α), S.card ≤ k →
      (∀ u ∈ S, (S.filter fun v => v ≠ u ∧ conf u v).card ≤ D) →
      ∃ S' ⊆ S, S.card ≤ (D + 1) * S'.card ∧ ∀ u ∈ S', ∀ v ∈ S', u ≠ v → ¬ conf u v := by
  classical
  intro k
  induction k with
  | zero =>
      intro S hSk _
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hSk)
      subst hS0
      exact ⟨∅, Finset.Subset.refl _, by simp, fun _ h => nomatch h⟩
  | succ k ih =>
      intro S hSk hdeg
      by_cases hS0 : S = ∅
      · subst hS0
        exact ⟨∅, Finset.Subset.refl _, by simp, fun _ h => nomatch h⟩
      · obtain ⟨u, huS⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
        let N : Finset α := S.filter fun v => v ≠ u ∧ conf u v
        let S₁ : Finset α := (S.erase u) \ N
        have hS₁_sub : S₁ ⊆ S := Finset.sdiff_subset.trans (Finset.erase_subset u S)
        have hu_notin : u ∉ S₁ := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
        have hS₁_card_lt : S₁.card ≤ k := by
          have h1 : S₁.card ≤ (S.erase u).card := Finset.card_le_card Finset.sdiff_subset
          rw [Finset.card_erase_of_mem huS] at h1
          have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, huS⟩
          omega
        have hS_le_add : S.card ≤ S₁.card + (D + 1) := by
          have hcover : S ⊆ insert u (N ∪ S₁) := by
            intro v hv
            by_cases hvu : v = u
            · subst hvu; exact Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem ?_
              by_cases hvN : v ∈ N
              · exact Finset.mem_union_left _ hvN
              · exact Finset.mem_union_right _
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvu, hv⟩, hvN⟩)
          have hc1 := (Finset.card_le_card hcover).trans (Finset.card_insert_le _ _)
          have hc2 := Finset.card_union_le N S₁
          have hN : N.card ≤ D := hdeg u huS
          omega
        have hdeg₁ : ∀ w ∈ S₁, (S₁.filter fun v => v ≠ w ∧ conf w v).card ≤ D := by
          intro w hw
          refine (Finset.card_le_card ?_).trans (hdeg w (hS₁_sub hw))
          intro v hv
          exact Finset.mem_filter.mpr ⟨hS₁_sub (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩
        obtain ⟨S'₁, hS'₁_sub, hS'₁_card, hS'₁_ind⟩ := ih S₁ hS₁_card_lt hdeg₁
        refine ⟨insert u S'₁, Finset.insert_subset huS (hS'₁_sub.trans hS₁_sub), ?_, ?_⟩
        · have hu_not : u ∉ S'₁ := fun h => hu_notin (hS'₁_sub h)
          rw [Finset.card_insert_of_notMem hu_not, Nat.mul_add, Nat.mul_one]
          omega
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | ha₁ <;>
            rcases Finset.mem_insert.mp hb with rfl | hb₁
          · exact absurd rfl hab
          · intro hconf
            have hbS₁ := hS'₁_sub hb₁
            have hbN : b ∈ N := Finset.mem_filter.mpr ⟨hS₁_sub hbS₁, Ne.symm hab, hconf⟩
            exact (Finset.mem_sdiff.mp hbS₁).2 hbN
          · intro hconf
            have haS₁ := hS'₁_sub ha₁
            have haN : a ∈ N := Finset.mem_filter.mpr ⟨hS₁_sub haS₁, hab, hconf_symm a b hconf⟩
            exact (Finset.mem_sdiff.mp haS₁).2 haN
          · exact hS'₁_ind a ha₁ b hb₁ hab

/-- **Parity Flip-Block Identity:** flipping variable `v` in `α` flips `f2Dot (M i) α` on precisely
those rows `i` with `M i v = true`. -/
theorem f2Dot_flipBit {m n : Nat} (M : F2Matrix m n) (i : Fin m)
    (α : Assignment n) (v : Fin n) :
    f2Dot (M i) (flipBit α v) = xor (f2Dot (M i) α) (M i v) := by
  rw [← xorList_rowSupport_eq_f2Dot, ← xorList_rowSupport_eq_f2Dot]
  have hgen : ∀ L : List (Fin n), L.Nodup →
      xorList (flipBit α v) L = xor (xorList α L) (decide (v ∈ L)) := by
    intro L
    induction L with
    | nil => intro _; simp [xorList]
    | cons u rest ih =>
        intro hnd
        obtain ⟨hu_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
        dsimp only [xorList]
        rw [ih hrest_nd]
        by_cases huv : u = v
        · subst huv
          have hmem : u ∈ u :: rest := List.mem_cons_self
          simp only [flipBit_self, hmem, decide_true, hu_nin, decide_false, Bool.xor_false]
          cases α u <;> cases xorList α rest <;> rfl
        · have hne : v ≠ u := Ne.symm huv
          have hiff : (v ∈ u :: rest) ↔ (v ∈ rest) := by simp [hne]
          rw [flipBit_ne_coord α huv, decide_eq_decide.mpr hiff]
          cases α u <;> cases xorList α rest <;> cases decide (v ∈ rest) <;> rfl
  rw [hgen (rowSupport M i) (rowSupport_nodup M i)]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simp [mem_rowSupport_iff])

/-- **GIP '21 Theorem 14 (Hypercube Proper Coloring Block Sensitivity, `[GIP21-E4]`):**
For every `m ≥ 10350000` (`n := m / 6 ≥ 1725000`, `D_Z := (n / 23000) / 3 - 2`) and every proper
coloring `c : Assignment m → Fin m` of the `m`-dimensional Boolean hypercube, there exists an input
`β : Assignment m` and `d : Nat` such that:
1. `m ≤ 5 * hammingWt β` (and `6 * n < 4 * hammingWt β`, i.e., `> m / 4` when `6 ∣ m`), AND
2. `HasSensitiveBlocks c β d` with `D_Z - 12 < (793 * d) ^ 2` (so `bs_β(c) = Ω(√m)`). -/
theorem theorem14_hypercube_proper_coloring_bs {m : Nat} (hm : 10350000 ≤ m)
    (c : Assignment m → Fin m) (hc : IsProperHypercubeColoring c) :
    let n := m / 6
    let D_Z := (n / 23000) / 3 - 2
    ∃ (β : Assignment m) (d : Nat),
      m ≤ 5 * hammingWt β ∧
      6 * n < 4 * hammingWt β ∧
      HasSensitiveBlocks c β d ∧
      D_Z - 12 < (793 * d) ^ 2 := by
  classical
  intro n D_Z
  have hn_ge : 1725000 ≤ n := by dsimp only [n]; omega
  have h6n_le : 6 * n ≤ m := Nat.mul_div_le m 6
  have h6n_hi : m < 6 * n + 6 := by dsimp only [n]; omega
  obtain ⟨M, b, hwt, hcol, hb6, hb2, hfrac, hunsat⟩ := exists_gip21_expander_xor (n := n) (by omega)
  -- Constraint-vector map `βOf α ∈ {0, 1}^m` (padded with `false` on indices `≥ 6 * n`).
  let βOf : Assignment n → Assignment m := fun α j =>
    if hj : j.val < 6 * n then decide (f2Dot (M ⟨j.val, hj⟩) α ≠ b ⟨j.val, hj⟩) else false
  have hβ_wt : ∀ α : Assignment n, hammingWt (βOf α) = falsifiedRowsCount M b α := by
    intro α
    dsimp only [hammingWt, falsifiedRowsCount]
    refine Finset.card_bij
      (fun (j : Fin m) hj =>
        (⟨j.val, by
          have ht := (Finset.mem_filter.mp hj).2
          dsimp only [βOf] at ht
          split_ifs at ht with hlt
          exact hlt⟩ : Fin (6 * n)))
      (fun j hj => by
        have ht := (Finset.mem_filter.mp hj).2
        dsimp only [βOf] at ht
        split_ifs at ht with hlt
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true ht⟩)
      (fun _ _ _ _ heq => Fin.ext (Fin.mk.inj heq))
      (fun i hi => ⟨⟨i.val, lt_of_lt_of_le i.isLt h6n_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [βOf]
          simp [i.isLt, (Finset.mem_filter.mp hi).2]⟩,
        Fin.ext rfl⟩)
  have hc_lt : ∀ α : Assignment n, (c (βOf α)).val < 6 * n := by
    intro α
    have hpos : 0 < hammingWt (βOf α) := by
      rw [hβ_wt α]; have := hfrac α; omega
    have ht := hc (βOf α) hpos
    dsimp only [βOf] at ht
    split_ifs at ht with hlt
    exact hlt
  let fc : Assignment n → Fin (6 * n) := fun α => ⟨(c (βOf α)).val, hc_lt α⟩
  have hfc_solves : ∀ α : Assignment n, f2Dot (M (fc α)) α ≠ b (fc α) := by
    intro α
    have hpos : 0 < hammingWt (βOf α) := by
      rw [hβ_wt α]; have := hfrac α; omega
    have ht := hc (βOf α) hpos
    change (if hj : (c (βOf α)).val < 6 * n then
      decide (f2Dot (M ⟨(c (βOf α)).val, hj⟩) α ≠ b ⟨(c (βOf α)).val, hj⟩) else false) = true at ht
    simp only [hc_lt α, ↓reduceDIte, decide_eq_true_eq] at ht
    exact ht
  have hK2 : 2 ≤ (n / 23000) / 3 := by omega
  have h3K : 3 * ((n / 23000) / 3) ≤ n / 23000 := Nat.mul_div_le _ 3
  have h2W : 2 * 12 < (n / 23000) / 3 := by omega
  obtain ⟨iStar, _, hi_sens⟩ := (theorem7_expander_xor_lb M b hunsat hb2 hwt hK2 h3K h2W).1 fc hfc_solves
  -- Pick maximizing input `α` for `sensAt (fun x => decide (fc x = iStar))`.
  let g : Assignment n → Bool := fun x => decide (fc x = iStar)
  obtain ⟨α, _, hα_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x : Assignment n => sensAt g x)
  have hα_sens : D_Z - 12 < sensAt g α ^ 2 := by
    change D_Z - 12 < maxSens g ^ 2 at hi_sens
    dsimp only [maxSens] at hi_sens
    rwa [hα_max] at hi_sens
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n => fc (flipBit α v) ≠ fc α
  have hS_ge : sensAt g α ≤ S.card := by
    dsimp only [sensAt]
    refine Finset.card_le_card fun v hv => ?_
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
    have hne := (Finset.mem_filter.mp hv).2
    intro heq
    apply hne
    dsimp only [g]; rw [heq]
  -- Define variable-incidence block `B v ⊆ Fin m` and conflict graph (max degree `≤ 72 * 11 = 792`).
  let B : Fin n → Finset (Fin m) := fun v =>
    Finset.univ.filter fun j : Fin m => ∃ hj : j.val < 6 * n, M ⟨j.val, hj⟩ v = true
  let conf : Fin n → Fin n → Prop := fun u v => ¬ Disjoint (B u) (B v)
  have hconf_symm : ∀ u v, conf u v → conf v u := fun _ _ h hd => h hd.symm
  have hdeg_792 : ∀ u ∈ S, (S.filter fun v => v ≠ u ∧ conf u v).card ≤ 792 := by
    intro u _
    let incRows : Finset (Fin (6 * n)) :=
      ((List.finRange (6 * n)).filter fun i => M i u).toFinset
    have hinc_card : incRows.card ≤ 72 := by
      have hnd : ((List.finRange (6 * n)).filter fun i => M i u).Nodup :=
        (List.nodup_finRange _).filter _
      rw [List.toFinset_card_of_nodup hnd]
      exact hcol u
    have hsub : (S.filter fun v => v ≠ u ∧ conf u v) ⊆
        incRows.biUnion fun i => (rowSupport M i).toFinset.erase u := by
      intro v hv
      have hvu := (Finset.mem_filter.mp hv).2.1
      have hnotd := (Finset.mem_filter.mp hv).2.2
      dsimp only [conf] at hnotd
      rw [Finset.not_disjoint_iff] at hnotd
      obtain ⟨j, hju, hjv⟩ := hnotd
      obtain ⟨hj, hMu⟩ := (Finset.mem_filter.mp hju).2
      obtain ⟨_, hMv⟩ := (Finset.mem_filter.mp hjv).2
      refine Finset.mem_biUnion.mpr ⟨⟨j.val, hj⟩, ?_, ?_⟩
      · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _, hMu⟩)
      · exact Finset.mem_erase.mpr ⟨hvu, List.mem_toFinset.mpr ((mem_rowSupport_iff M _ v).mpr hMv)⟩
    have hrow_erase : ∀ i ∈ incRows, ((rowSupport M i).toFinset.erase u).card ≤ 11 := by
      intro i hi
      have hMu : M i u = true := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
      have hu_mem : u ∈ (rowSupport M i).toFinset :=
        List.mem_toFinset.mpr ((mem_rowSupport_iff M i u).mpr hMu)
      rw [Finset.card_erase_of_mem hu_mem]
      have hle12 : (rowSupport M i).toFinset.card ≤ 12 :=
        (List.toFinset_card_le _).trans (hwt i)
      omega
    calc (S.filter fun v => v ≠ u ∧ conf u v).card
        ≤ (incRows.biUnion fun i => (rowSupport M i).toFinset.erase u).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i ∈ incRows, ((rowSupport M i).toFinset.erase u).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ incRows, 11 := Finset.sum_le_sum hrow_erase
      _ = incRows.card * 11 := by simp
      _ ≤ 72 * 11 := Nat.mul_le_mul_right 11 hinc_card
      _ = 792 := by decide
  obtain ⟨S', hS'_sub, hS'_card, hS'_ind⟩ :=
    greedy_independent_set_bounded_deg conf hconf_symm 792 S.card S le_rfl hdeg_792
  -- Extract `d := S'.card` pairwise disjoint sensitive blocks on `βOf α`.
  let d := S'.card
  let eS : Fin d ≃ S' := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  have hflip_eq : ∀ v : Fin n, βOf (flipBit α v) = flipBlock (βOf α) (B v) := by
    intro v
    funext j
    dsimp only [βOf, flipBlock, B]
    by_cases hj : j.val < 6 * n
    · simp only [hj, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [f2Dot_flipBit M ⟨j.val, hj⟩ α v]
      cases hM : M ⟨j.val, hj⟩ v
      · simp only [exists_const, hM, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
      · simp only [exists_const, hM, ↓reduceIte]
        cases f2Dot (M ⟨j.val, hj⟩) α <;> cases b ⟨j.val, hj⟩ <;> rfl
    · simp only [hj, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and,
        IsEmpty.exists_iff, ↓reduceIte]
  refine ⟨βOf α, d, ?_, ?_, ?_, ?_⟩
  · rw [hβ_wt α]; have := hfrac α; omega
  · rw [hβ_wt α]; have := hfrac α; omega
  · refine ⟨fun k => B (eS k).val, ?_, ?_⟩
    · intro k₁ k₂ hne
      have hvne : (eS k₁).val ≠ (eS k₂).val := fun h => hne (eS.injective (Subtype.ext h))
      have hnc := hS'_ind (eS k₁).val (eS k₁).property (eS k₂).val (eS k₂).property hvne
      dsimp only [conf] at hnc
      exact not_not.mp hnc
    · intro k
      rw [← hflip_eq (eS k).val]
      have hne_fc : fc (flipBit α (eS k).val) ≠ fc α :=
        (Finset.mem_filter.mp (hS'_sub (eS k).property)).2
      intro heq
      exact hne_fc (Fin.ext (congrArg (Fin.val : Fin m → Nat) heq))
  · have hs_le : sensAt g α ≤ 793 * d := hS_ge.trans hS'_card
    exact lt_of_lt_of_le hα_sens (Nat.pow_le_pow_left hs_le 2)

end HypercubeColoring

end PNP.GIP21ExpanderXORAndColoringCore
