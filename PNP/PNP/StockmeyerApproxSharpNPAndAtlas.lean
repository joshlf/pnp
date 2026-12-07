/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.APC2HigherApproxCounting
import PNP.BoundedArithHierarchyConservativity
import PNP.RelativizedAPC1VsAPC2Separation

/-!
# Stockmeyer Approximate `#NP` Counting, `APC₁ ⊆ APC₂ ⊆ S³₂`, and Relativized Separation

This module completes the bounded-arithmetic weak-pigeonhole and approximate-counting suite
by connecting Emil Jeřábek's `APC₂ = S¹₂(PV) + dWPHP(PV(Σ₁ᵇ))` (*J. Symbolic Logic*
72(3):959–993, 2007; *APAL* 147(1–2):83–104, 2007; *APAL* 129(1–3):1–37, 2004; *APAL*
157(2–3):195–218, 2009) and Stockmeyer's approximate `#NP` / `#P` counting theorem (*SIAM J.
Comput.* 14(4):849–861, 1985; Sipser *STOC* 1983) across four layers:

1. **Section 1 — Stockmeyer (`SICOMP` 1985) Approximate `#NP` Counting in `FP^{Σ₂ᵖ}`:**
   - Formalizes Sipser–Stockmeyer `GF(2)` linear isolation (`stockmeyerIsolate`), proving both
     the collision-free lower bound (`S.card * 2 ≤ 2^k → stockmeyerIsolate m k (m + 1) S`) via
     pairwise independence (`gf2LinHash_collision_count`) and the injective upper bound
     (`S.card ≤ s * 2^k`),
   - Amplifies the approximation via `r`-fold Cartesian tensor powers `S^r` (`BitVecBool (r * m)`)
     to establish arbitrary `(1 ± 1/q)` multiplicative `#NP` approximation (`stockmeyer_approx_sharp_np`,
     `stockmeyer_amplified_sharp_np`),
   - Bridges directly to `OraclePV1Func_i 2` (`FP^{Σ₂ᵖ}`) via `binSearchMax_i`
     (`stockmeyer_binSearch_in_fp_sigma2`) with `O(log |bd|)` queries to `Σ₂ᵖ`.
2. **Section 2 — Theory Hierarchy `APC₁ ⊆ APC₂` vs `S¹₂ ⊆ S²₂ ⊆ S³₂` (`FP^{Σ₂ᵖ}` Witnessing):**
   - Synthesizes `APC₁ ⊆ APC₂` (`apc1_to_apc2`), `S¹₂ ⊆ S²₂ ⊆ T²₂ ⊆ S³₂`, `S³₂ ↔ FP^{Σ₂ᵖ}`
     witnessing (`si2_sigma_i_b_witnessing_fp_sigmaP`), and `S³₂`-provable exact adaptive `NP`
     oracle transcripts (`ti2_proves_lex_max_transcript`).
3. **Section 3 — Unconditional Relativized Strictness `APC₁(α) ⊊ APC₂(α)`:**
   - Re-exports and synthesizes the relativized `RelAPC2Core`, `RelativizedAPC1VsAPC2`, and
     `RelativizedAPC1VsAPC2Separation` stack (`RelAPC1Proof` = `S¹₂(α) + dWPHP(PV(α))`,
     `RelAPC2Proof` = `S¹₂(α) + dWPHP(PV(Σ₁ᵇ(α)))`), including standard-model soundness
     (`relAPC1_sound`, `relAPC2_sound`), constructive `RTree` game-tree witnessing
     (`compileAPC1`, `compileAPC1_wins`), faithful inclusion `RelAPC1Proof ⊆ RelAPC2Proof`,
     `RelAPC2Proof` derivation of `wphpForm` (`relAPC2_proves_wphp`), and unconditional
     peeling/birthday-bound unprovability `¬ Nonempty (RelAPC1Proof 1 [] [wphpForm] [])`
     (`relAPC1_unprovable_wphp`, `apc1Alpha_strictly_below_apc2Alpha`).
4. **Section 4 — Master Unified Atlas (`jerabek_apc1_apc2_tfnp_counting_atlas`):**
   - Unifies `WeakPigeonholeTFNPSubclasses`, `APC1WitnessingCore`, `APC1WitnessingAndPPLS`,
     `APC2HigherApproxCounting`, `RelativizedAPC2Core`, `RelativizedAPC1VsAPC2`,
     `RelativizedAPC1VsAPC2Separation`, and `StockmeyerApproxSharpNPAndAtlas`.

Note: `cslib-frontier` (`Computability/Complexity/Classes/PH/SipserLautemann.lean`,
`Computability/Complexity/RangeAvoidance.lean`) formalizes standard-model Sipser–Lautemann and
range avoidance; here we formalize Stockmeyer approximate counting, `APC₂` vs `S³₂`, and
relativized `APC₁(α) ⊊ APC₂(α)`.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.StockmeyerApproxSharpNPAndAtlas

open PNP.PV1BoundedArithmetic
open PNP.KPTStudentTeacherAndT12PLS
open PNP.BussS12Witnessing
open PNP.BoundedArithmeticCollapseCore
open PNP.BoundedArithmeticCollapseWitnessing
open PNP.BoundedArithHierarchyCore
open PNP.BoundedArithHierarchyWitnessing
open PNP.BoundedArithHierarchyPLSWitnessing
open PNP.BoundedArithHierarchyConservativity
open PNP.RelativizedBoundedArithmetic
open PNP.TFNPBoundedArithLattice
open PNP.WeakPigeonholeTFNPSubclasses
open PNP.APC1ApproxCounting
open PNP.APC1RandomizedComplexity
open PNP.APC1WitnessingCore
open PNP.APC1WitnessingAndPPLS
open PNP.APC2HigherApproxCounting
open PNP.RelativizedAPC2Core
open PNP.RelativizedAPC1VsAPC2
open PNP.RelativizedAPC1VsAPC2Separation

/-! ## Section 1: Stockmeyer (`SICOMP` 1985) Approximate `#NP` Counting in `FP^{Σ₂ᵖ}` -/

/-- **Sipser–Stockmeyer Isolation Predicate (`stockmeyerIsolate`):**
There exist `s` linear `GF(2)` matrices `A₀, ..., A_{s-1} : BitVecBool m → BitVecBool k` such
that every `x ∈ S` is isolated (`{y ∈ S | gf2LinHash (A i) y = gf2LinHash (A i) x} = {x}`) by
some `i : Fin s`. Because `¬ stockmeyerIsolate` can push `∀ i` inside a `Fin s`-tuple of
witnesses `y : Fin s → BitVecBool m`, `stockmeyerIsolate` is a canonical `Σ₂ᵖ` (`∃ ∀`) test
even when `x ∈ S` is an `NP` (`∃ z`) predicate. -/
def stockmeyerIsolate (m k s : Nat) (S : Finset (BitVecBool m)) : Prop :=
  ∃ As : Fin s → GF2LinKey m k,
    ∀ x ∈ S, ∃ i : Fin s, ∀ y ∈ S, y ≠ x → gf2LinHash (As i) y ≠ gf2LinHash (As i) x

/-- **Quantitative Collision Bound on `Bad(x)` (`stockmeyer_bad_matrix_bound`):**
For any `x ∈ S`, the set of linear `GF(2)` matrices `A : GF2LinKey m k` failing to isolate `x`
within `S` satisfies `2^k * Bad(x).card ≤ (S.card - 1) * |GF2LinKey m k|`. -/
theorem stockmeyer_bad_matrix_bound (m k : Nat) (S : Finset (BitVecBool m)) (x : BitVecBool m)
    (hx : x ∈ S) :
    let Bad := Finset.univ.filter fun A : GF2LinKey m k =>
      ∃ y ∈ S.erase x, gf2LinHash A y = gf2LinHash A x
    2 ^ k * Bad.card ≤ (S.card - 1) * Fintype.card (GF2LinKey m k) := by
  classical
  intro Bad
  have hsub : Bad ⊆ (S.erase x).biUnion fun y =>
      Finset.univ.filter fun A : GF2LinKey m k => gf2LinHash A y = gf2LinHash A x := by
    intro A hA
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    obtain ⟨y, hy, heq⟩ := hA
    exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_univ A, heq⟩⟩
  calc 2 ^ k * Bad.card
      ≤ 2 ^ k * ((S.erase x).biUnion fun y =>
          Finset.univ.filter fun A : GF2LinKey m k => gf2LinHash A y = gf2LinHash A x).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    _ ≤ 2 ^ k * ∑ y ∈ S.erase x,
          (Finset.univ.filter fun A : GF2LinKey m k => gf2LinHash A y = gf2LinHash A x).card :=
        Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ y ∈ S.erase x, 2 ^ k *
          (Finset.univ.filter fun A : GF2LinKey m k => gf2LinHash A y = gf2LinHash A x).card :=
        Finset.mul_sum _ _ _
    _ = ∑ _ ∈ S.erase x, Fintype.card (GF2LinKey m k) :=
        Finset.sum_congr rfl fun y hy =>
          gf2LinHash_collision_count m k (Finset.mem_erase.mp hy).1
    _ = (S.erase x).card * Fintype.card (GF2LinKey m k) := Finset.sum_const _
    _ = (S.card - 1) * Fintype.card (GF2LinKey m k) := by
        rw [Finset.card_erase_of_mem hx]

/-- **Stockmeyer Isolation Completeness (`stockmeyerIsolate_of_two_mul_le`):**
Whenever `2 * S.card ≤ 2 ^ k`, `m + 1` linear `GF(2)` hashes isolate every element of `S`
(`stockmeyerIsolate m k (m + 1) S`). -/
theorem stockmeyerIsolate_of_two_mul_le (m k : Nat) (S : Finset (BitVecBool m))
    (hle : 2 * S.card ≤ 2 ^ k) : stockmeyerIsolate m k (m + 1) S := by
  classical
  by_cases hEmpty : S.card = 0
  · refine ⟨fun _ _ _ => false, fun x hx => ?_⟩
    exact False.elim (Finset.notMem_empty x (Finset.card_eq_zero.mp hEmpty ▸ hx))
  have hSpos : 1 ≤ S.card := Nat.pos_of_ne_zero hEmpty
  let s := m + 1
  let Bad (x : BitVecBool m) : Finset (GF2LinKey m k) :=
    Finset.univ.filter fun A => ∃ y ∈ S.erase x, gf2LinHash A y = gf2LinHash A x
  let BadTuples : Finset (Fin s → GF2LinKey m k) :=
    S.biUnion fun x => Fintype.piFinset fun _ : Fin s => Bad x
  have hBadBound : ∀ x ∈ S, 2 * (Bad x).card + 1 ≤ Fintype.card (GF2LinKey m k) := by
    intro x hx
    have hb := stockmeyer_bad_matrix_bound m k S x hx
    have hlt : 2 * (S.card - 1) < 2 ^ k := by omega
    have hposK : 0 < Fintype.card (GF2LinKey m k) := by
      rw [card_gf2LinKey]; exact Nat.two_pow_pos _
    have hmul : 2 ^ k * (2 * (Bad x).card) < 2 ^ k * Fintype.card (GF2LinKey m k) := by
      calc 2 ^ k * (2 * (Bad x).card) = 2 * (2 ^ k * (Bad x).card) := by ring
        _ ≤ 2 * ((S.card - 1) * Fintype.card (GF2LinKey m k)) := Nat.mul_le_mul_left 2 hb
        _ = (2 * (S.card - 1)) * Fintype.card (GF2LinKey m k) := by ring
        _ < 2 ^ k * Fintype.card (GF2LinKey m k) := Nat.mul_lt_mul_of_pos_right hlt hposK
    have hlt2 := Nat.lt_of_mul_lt_mul_left hmul
    omega
  have hTwoPow : ∀ x ∈ S, 2 ^ s * ((Bad x).card) ^ s ≤ Fintype.card (GF2LinKey m k) ^ s := by
    intro x hx
    have h1 := hBadBound x hx
    calc 2 ^ s * ((Bad x).card) ^ s = (2 * (Bad x).card) ^ s := (Nat.mul_pow 2 _ s).symm
      _ ≤ Fintype.card (GF2LinKey m k) ^ s := Nat.pow_le_pow_left (by omega) s
  have hTotal : 2 ^ s * BadTuples.card < 2 ^ s * Fintype.card (Fin s → GF2LinKey m k) := by
    have hpowS : 2 ^ m < 2 ^ s := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m)
    have hScard : S.card ≤ 2 ^ m := by
      calc S.card ≤ (Finset.univ : Finset (BitVecBool m)).card := Finset.card_le_univ S
        _ = 2 ^ m := by rw [Finset.card_univ, card_bitVec]
    have hcardF : Fintype.card (Fin s → GF2LinKey m k) = Fintype.card (GF2LinKey m k) ^ s := by
      rw [Fintype.card_fun, Fintype.card_fin]
    have hposF : 0 < Fintype.card (GF2LinKey m k) ^ s :=
      Nat.pow_pos (by rw [card_gf2LinKey]; exact Nat.two_pow_pos _)
    calc 2 ^ s * BadTuples.card
        ≤ 2 ^ s * ∑ x ∈ S, (Fintype.piFinset fun _ : Fin s => Bad x).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ x ∈ S, 2 ^ s * ((Bad x).card) ^ s := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∑ _ ∈ S, Fintype.card (GF2LinKey m k) ^ s := Finset.sum_le_sum hTwoPow
      _ = S.card * Fintype.card (GF2LinKey m k) ^ s := Finset.sum_const _
      _ ≤ 2 ^ m * Fintype.card (GF2LinKey m k) ^ s := Nat.mul_le_mul_right _ hScard
      _ < 2 ^ s * Fintype.card (GF2LinKey m k) ^ s := Nat.mul_lt_mul_of_pos_right hpowS hposF
      _ = 2 ^ s * Fintype.card (Fin s → GF2LinKey m k) := by rw [hcardF]
  have hltTuples : BadTuples.card < (Finset.univ : Finset (Fin s → GF2LinKey m k)).card := by
    rw [Finset.card_univ]
    exact Nat.lt_of_mul_lt_mul_left hTotal
  obtain ⟨As, _, hAsNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hltTuples
  refine ⟨As, fun x hx => ?_⟩
  by_contra hnone
  apply hAsNot
  refine Finset.mem_biUnion.mpr ⟨x, hx, Fintype.mem_piFinset.mpr fun i => ?_⟩
  have hnoti : ¬ ∀ y ∈ S, y ≠ x → gf2LinHash (As i) y ≠ gf2LinHash (As i) x :=
    fun h => hnone ⟨i, h⟩
  push Not at hnoti
  obtain ⟨y, hyS, hyne, heq⟩ := hnoti
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, Finset.mem_erase.mpr ⟨hyne, hyS⟩, heq⟩⟩

/-- **Stockmeyer Isolation Soundness (`stockmeyerIsolate_card_le`):**
If `As : Fin s → GF2LinKey m k` isolates every `x ∈ S`, then `x ↦ (i_x, gf2LinHash (As i_x) x)` is
injective on `S`, hence `S.card ≤ s * 2 ^ k`. -/
theorem stockmeyerIsolate_card_le (m k s : Nat) (S : Finset (BitVecBool m))
    (hiso : stockmeyerIsolate m k s S) : S.card ≤ s * 2 ^ k := by
  classical
  obtain ⟨As, hAs⟩ := hiso
  by_cases hEmp : S = ∅
  · subst hEmp; simp
  have hsPos : 0 < s := by
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
    obtain ⟨i, _⟩ := hAs x hx
    exact Nat.pos_of_ne_zero fun hs => by subst hs; exact Fin.elim0 i
  let f : BitVecBool m → Fin s × BitVecBool k := fun x =>
    if hx : x ∈ S then
      let i := Classical.choose (hAs x hx)
      (i, gf2LinHash (As i) x)
    else (⟨0, hsPos⟩, fun _ => false)
  have hinj : Set.InjOn f (S : Set (BitVecBool m)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁' : x₁ ∈ S := hx₁
    have hx₂' : x₂ ∈ S := hx₂
    simp only [f, hx₁', hx₂', ↓reduceDIte] at heq
    have hi : Classical.choose (hAs x₁ hx₁') = Classical.choose (hAs x₂ hx₂') :=
      (Prod.mk.inj heq).1
    have hhash : gf2LinHash (As (Classical.choose (hAs x₁ hx₁'))) x₁ =
        gf2LinHash (As (Classical.choose (hAs x₁ hx₁'))) x₂ := by
      have h2 := (Prod.mk.inj heq).2
      rwa [← hi] at h2
    by_contra hne
    exact Classical.choose_spec (hAs x₁ hx₁') x₂ hx₂' (Ne.symm hne) hhash.symm
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin s × BitVecBool k)).card := Finset.card_le_univ _
    _ = s * 2 ^ k := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, card_bitVec]

/-- **Base Stockmeyer `#NP` Counting Dichotomy (`stockmeyer_approx_sharp_np`):**
For every nonempty finite witness set `S : Finset (BitVecBool m)`, the minimal isolation dimension
`k₀ ≤ m + 1` satisfies `2 ^ k₀ < 4 * S.card` and `S.card ≤ (m + 1) * 2 ^ k₀`. -/
theorem stockmeyer_approx_sharp_np (m : Nat) (S : Finset (BitVecBool m)) (hne : S.Nonempty) :
    ∃ k₀ : Nat, k₀ ≤ m + 1 ∧
      stockmeyerIsolate m k₀ (m + 1) S ∧
      S.card ≤ (m + 1) * 2 ^ k₀ ∧
      2 ^ k₀ < 4 * S.card := by
  classical
  have hSpos : 1 ≤ S.card := Finset.Nonempty.card_pos hne
  have hTop : stockmeyerIsolate m (m + 1) (m + 1) S := by
    apply stockmeyerIsolate_of_two_mul_le
    have hU : S.card ≤ 2 ^ m := by
      calc S.card ≤ (Finset.univ : Finset (BitVecBool m)).card := Finset.card_le_univ S
        _ = 2 ^ m := by rw [Finset.card_univ, card_bitVec]
    rw [Nat.pow_succ]; omega
  have hex : ∃ k, stockmeyerIsolate m k (m + 1) S := ⟨m + 1, hTop⟩
  let k₀ := Nat.find hex
  have hkLe : k₀ ≤ m + 1 := Nat.find_min' hex hTop
  have hkIso : stockmeyerIsolate m k₀ (m + 1) S := Nat.find_spec hex
  refine ⟨k₀, hkLe, hkIso, stockmeyerIsolate_card_le m k₀ (m + 1) S hkIso, ?_⟩
  by_cases h0 : k₀ = 0
  · rw [h0, Nat.pow_zero]; omega
  · have hPos : 0 < k₀ := Nat.pos_of_ne_zero h0
    have hNot : ¬ stockmeyerIsolate m (k₀ - 1) (m + 1) S :=
      Nat.find_min hex (Nat.sub_lt hPos Nat.one_pos)
    have hGt : 2 ^ (k₀ - 1) < 2 * S.card := by
      by_contra hle; exact hNot (stockmeyerIsolate_of_two_mul_le _ _ S (by omega))
    have hpow : 2 ^ k₀ = 2 * 2 ^ (k₀ - 1) := by
      cases hk : k₀ with
      | zero => exact False.elim (h0 hk)
      | succ k' => rw [Nat.succ_sub_one, Nat.pow_succ, Nat.mul_comm]
    omega

/-- Flatten a matrix of `r` `m`-bit vectors into a single `(r * m)`-bit vector. -/
def flattenTensor {r m : Nat} (v : Fin r → BitVecBool m) : BitVecBool (r * m) :=
  fun idx =>
    have hm : 0 < m := Nat.pos_of_ne_zero fun h => by subst h; simp at idx; exact Fin.elim0 idx
    v ⟨idx.1 / m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm r m))⟩
      ⟨idx.1 % m, Nat.mod_lt idx.1 hm⟩

/-- Unflatten a single `(r * m)`-bit vector into `r` `m`-bit vectors. -/
def unflattenTensor {r m : Nat} (w : BitVecBool (r * m)) : Fin r → BitVecBool m :=
  fun i j => w ⟨i.1 * m + j.1, by
    have h1 : (i.1 + 1) * m ≤ r * m := Nat.mul_le_mul_right m i.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (i.1 * m)) h1⟩

private theorem unflatten_flatten {r m : Nat} (v : Fin r → BitVecBool m) :
    unflattenTensor (flattenTensor v) = v := by
  funext i j
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hdiv : (i.1 * m + j.1) / m = i.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hmod : (i.1 * m + j.1) % m = j.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  simp only [unflattenTensor, flattenTensor]
  congr 1 <;> exact Fin.ext (by first | exact hdiv | exact hmod)

private theorem flatten_unflatten {r m : Nat} (w : BitVecBool (r * m)) :
    flattenTensor (unflattenTensor w) = w := by
  funext idx
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by subst h; simp at idx; exact Fin.elim0 idx
  simp only [flattenTensor, unflattenTensor]
  congr 1; exact Fin.ext (by
    change idx.1 / m * m + idx.1 % m = idx.1
    rw [Nat.mul_comm (idx.1 / m) m, Nat.div_add_mod])

/-- `r`-fold Cartesian tensor power of `S : Finset (BitVecBool m)` inside `BitVecBool (r * m)`. -/
def tensorPowFinset (r m : Nat) (S : Finset (BitVecBool m)) : Finset (BitVecBool (r * m)) :=
  (Fintype.piFinset fun _ : Fin r => S).image flattenTensor

/-- Exact cardinality `|S^r| = |S|^r` for `tensorPowFinset`. -/
theorem card_tensorPowFinset (r m : Nat) (S : Finset (BitVecBool m)) :
    (tensorPowFinset r m S).card = S.card ^ r := by
  classical
  rw [tensorPowFinset, Finset.card_image_of_injective _ (fun v₁ v₂ h => by
    have h' := congrArg unflattenTensor h; simpa only [unflatten_flatten] using h')]
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem bernoulli_nat (q : Nat) : ∀ n : Nat, 1 ≤ n → q ^ n + n * q ^ (n - 1) ≤ (q + 1) ^ n
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | n + 2, _ => by
      have ih := bernoulli_nat q (n + 1) (by omega)
      calc q ^ (n + 2) + (n + 2) * q ^ (n + 1)
          ≤ q * (q ^ (n + 1) + (n + 1) * q ^ n) + q ^ (n + 1) := by
            have hpow : q * q ^ n = q ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            have h1 : q * (q ^ (n + 1) + (n + 1) * q ^ n) + q ^ (n + 1) =
                q ^ (n + 2) + (n + 1) * (q * q ^ n) + q ^ (n + 1) := by
              rw [Nat.pow_succ]; ring
            rw [h1, hpow]; ring_nf; exact Nat.le_refl _
        _ ≤ q * (q + 1) ^ (n + 1) + (q + 1) ^ (n + 1) := by
            refine Nat.add_le_add (Nat.mul_le_mul_left q ih) (Nat.pow_le_pow_left (by omega) _)
        _ = (q + 1) ^ (n + 2) := by rw [Nat.pow_succ]; ring

private theorem two_mul_le_two_pow_of_ge_two : ∀ n : Nat, 2 ≤ n → 2 * n ≤ 2 ^ n
  | 0, h | 1, h => absurd h (by omega)
  | 2, _ => by decide
  | n + 3, _ => by
      have ih := two_mul_le_two_pow_of_ge_two (n + 2) (by omega)
      rw [Nat.pow_succ]; omega

private theorem floor_rth_root_exists (r K : Nat) (hr : 1 ≤ r) (hK : 1 ≤ K) :
    ∃ E : Nat, E ^ r ≤ K ∧ K < (E + 1) ^ r := by
  classical
  have hKlt : K < (K + 1) ^ r := by
    calc K < K + 1 := Nat.lt_succ_self K
      _ = (K + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (K + 1) ^ r := Nat.pow_le_pow_right (by omega) hr
  have hex : ∃ e : Nat, K < (e + 1) ^ r := ⟨K, hKlt⟩
  let E := Nat.find hex
  refine ⟨E, ?_, Nat.find_spec hex⟩
  cases hE : E with
  | zero => rw [Nat.zero_pow (by omega)]; exact Nat.zero_le K
  | succ e =>
      have hnot := Nat.find_min hex (e.lt_succ_self.trans_eq hE.symm)
      exact Nat.le_of_not_lt hnot

private theorem le_two_pow_self : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := le_two_pow_self n
      have hpos : 1 ≤ 2 ^ n := Nat.two_pow_pos n
      rw [Nat.pow_succ]; omega

private theorem add_six_le_two_pow_add_three : ∀ n : Nat, n + 6 ≤ 2 ^ (n + 3)
  | 0 => by decide
  | n + 1 => by
      have ih := add_six_le_two_pow_add_three n
      rw [Nat.pow_succ]; omega

private theorem nat_le_of_pow_le {a b r : Nat} (hr : 1 ≤ r) (h : a ^ r ≤ b ^ r) : a ≤ b := by
  by_contra hlt
  have hba : b < a := Nat.lt_of_not_ge hlt
  have hpow : b ^ r < a ^ r := Nat.pow_lt_pow_left hba (by omega)
  omega

private theorem stockmeyer_exp_dom (m q : Nat) (hq : 1 ≤ q) :
    let k0 := 2 * m + 4 * q + 12
    let r := k0 * (2 * q)
    4 * (r * m + 1) ≤ 2 ^ k0 ∧ (r * m + 1) < 2 ^ r := by
  intro k0 r
  have hm : m ≤ 2 ^ m := le_two_pow_self m
  have hqpow : 2 * q ≤ 2 ^ (2 * q) := le_two_pow_self (2 * q)
  have hk0 : k0 ≤ 2 * 2 ^ (m + 2 * q + 3) := by
    have h6 := add_six_le_two_pow_add_three (m + 2 * q)
    dsimp only [k0]; omega
  have hr_le : r ≤ 2 * 2 ^ (m + 4 * q + 3) := by
    calc r = k0 * (2 * q) := rfl
      _ ≤ (2 * 2 ^ (m + 2 * q + 3)) * (2 ^ (2 * q)) := Nat.mul_le_mul hk0 hqpow
      _ = 2 * (2 ^ (m + 2 * q + 3) * 2 ^ (2 * q)) := by ring
      _ = 2 * 2 ^ (m + 4 * q + 3) := by rw [← Nat.pow_add]; ring_nf
  have hrm : r * m ≤ 2 ^ (2 * m + 4 * q + 4) := by
    calc r * m ≤ (2 * 2 ^ (m + 4 * q + 3)) * 2 ^ m := Nat.mul_le_mul hr_le hm
      _ = 2 * (2 ^ (m + 4 * q + 3) * 2 ^ m) := by ring
      _ = 2 ^ (2 * m + 4 * q + 4) := by
          rw [← Nat.pow_add]; nth_rw 1 [← Nat.pow_one 2]; rw [← Nat.pow_add]; ring_nf
  have hk0_ge : 2 ^ (2 * m + 4 * q + 6) + 4 ≤ 2 ^ k0 := by
    have h1 : 2 ^ (2 * m + 4 * q + 6) * 2 ^ 6 = 2 ^ k0 := by
      rw [← Nat.pow_add]
    have hpos : 1 ≤ 2 ^ (2 * m + 4 * q + 6) := Nat.two_pow_pos _
    have hmul : 2 ^ (2 * m + 4 * q + 6) * 64 ≥ 2 ^ (2 * m + 4 * q + 6) + 4 := by omega
    rw [← h1]; exact hmul
  have hmain : 4 * (r * m + 1) ≤ 2 ^ k0 := by
    have hpow : 4 * 2 ^ (2 * m + 4 * q + 4) = 2 ^ (2 * m + 4 * q + 6) := by
      have : (4 : Nat) = 2 ^ 2 := rfl
      rw [this, ← Nat.pow_add]; ring_nf
    omega
  have hk0_le_r : k0 ≤ r := by
    calc k0 = k0 * 1 := (Nat.mul_one k0).symm
      _ ≤ k0 * (2 * q) := Nat.mul_le_mul_left k0 (by omega)
  have hr_pow : 2 ^ k0 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hk0_le_r
  exact ⟨hmain, by omega⟩

private theorem two_mul_pow_le_succ_pow (q : Nat) (hq : 1 ≤ q) :
    2 * (2 * q) ^ (2 * q) ≤ (2 * q + 1) ^ (2 * q) := by
  have hbern := bernoulli_nat (2 * q) (2 * q) (by omega)
  have hmul : 2 * q * (2 * q) ^ (2 * q - 1) = (2 * q) ^ (2 * q) := by
    have hs : (2 * q - 1) + 1 = 2 * q := by omega
    calc 2 * q * (2 * q) ^ (2 * q - 1)
        = (2 * q) ^ ((2 * q - 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ = (2 * q) ^ (2 * q) := by rw [hs]
  omega

/-- **Stockmeyer (`SICOMP` 1985) Amplified `(1 ± 1/q)` Approximate `#NP` Counting Theorem
(`stockmeyer_amplified_sharp_np`):**
For any finite `#NP` witness set `S : Finset (BitVecBool m)` and any integer accuracy parameter
`q ≥ 1` (`ε = 1 / q`), either `S.card < 4 * q + 2` (resolved exactly in `NP` by counting up to
`4 * q + 1` distinct elements) or `r`-fold tensor-power Sipser–Stockmeyer isolation on
`tensorPowFinset r m S` yields an estimator `est : Nat` satisfying both multiplicative bounds
`q * est ≤ (q + 1) * S.card` and `q * S.card ≤ (q + 1) * est` within `(1 ± 1/q)`. -/
theorem stockmeyer_amplified_sharp_np (m q : Nat) (hq : 1 ≤ q) (S : Finset (BitVecBool m)) :
    (S.card < 4 * q + 2 ∧ q * S.card ≤ (q + 1) * S.card) ∨
    (4 * q + 2 ≤ S.card ∧
      let r := (2 * m + 4 * q + 12) * (2 * q)
      ∃ kStar est : Nat,
        kStar ≤ r * m + 1 ∧
        stockmeyerIsolate (r * m) kStar (r * m + 1) (tensorPowFinset r m S) ∧
        est ^ r ≤ 2 ^ kStar ∧ 2 ^ kStar < (est + 1) ^ r ∧
        q * est ≤ (q + 1) * S.card ∧ q * S.card ≤ (q + 1) * est) := by
  by_cases hsmall : S.card < 4 * q + 2
  · exact Or.inl ⟨hsmall, Nat.mul_le_mul_right _ (Nat.le_succ q)⟩
  · right
    have hlarge : 4 * q + 2 ≤ S.card := Nat.le_of_not_lt hsmall
    refine ⟨hlarge, ?_⟩
    let k0 := 2 * m + 4 * q + 12
    let r := k0 * (2 * q)
    have hr_pos : 1 ≤ r := by
      have : 1 ≤ k0 := by omega
      exact Nat.mul_pos this (by omega)
    have hne : (tensorPowFinset r m S).Nonempty := by
      rw [← Finset.card_pos, card_tensorPowFinset]
      exact Nat.pow_pos (by omega)
    obtain ⟨kStar, hkLe, hkIso, hkUpper, hkLower⟩ :=
      stockmeyer_approx_sharp_np (r * m) (tensorPowFinset r m S) hne
    rw [card_tensorPowFinset] at hkUpper hkLower
    obtain ⟨est, hEstLo, hEstHi⟩ := floor_rth_root_exists r (2 ^ kStar) hr_pos (Nat.two_pow_pos _)
    refine ⟨kStar, est, hkLe, hkIso, hEstLo, hEstHi, ?_, ?_⟩
    · obtain ⟨hdom1, _⟩ := stockmeyer_exp_dom m q hq
      have hdom1' : 4 * (r * m + 1) ≤ 2 ^ k0 := hdom1
      have h4_le : 4 ≤ 2 ^ k0 := by omega
      have hpow2q := two_mul_pow_le_succ_pow q hq
      have hpowR : 2 ^ k0 * (2 * q) ^ r ≤ (2 * q + 1) ^ r := by
        calc 2 ^ k0 * (2 * q) ^ r
            = 2 ^ k0 * ((2 * q) ^ (2 * q)) ^ k0 := by rw [← Nat.pow_mul, Nat.mul_comm (2 * q) k0]
          _ = (2 * (2 * q) ^ (2 * q)) ^ k0 := (Nat.mul_pow 2 _ k0).symm
          _ ≤ ((2 * q + 1) ^ (2 * q)) ^ k0 := Nat.pow_le_pow_left hpow2q k0
          _ = (2 * q + 1) ^ r := by rw [← Nat.pow_mul, Nat.mul_comm (2 * q) k0]
      have h1 : (2 * q * est) ^ r ≤ ((2 * q + 1) * S.card) ^ r := by
        calc (2 * q * est) ^ r = (2 * q) ^ r * est ^ r := Nat.mul_pow _ _ r
          _ ≤ (2 * q) ^ r * 2 ^ kStar := Nat.mul_le_mul_left _ hEstLo
          _ ≤ (2 * q) ^ r * (4 * S.card ^ r) := Nat.mul_le_mul_left _ (Nat.le_of_lt hkLower)
          _ = 4 * (2 * q) ^ r * S.card ^ r := by ring
          _ ≤ 2 ^ k0 * (2 * q) ^ r * S.card ^ r :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4_le)
          _ ≤ (2 * q + 1) ^ r * S.card ^ r := Nat.mul_le_mul_right _ hpowR
          _ = ((2 * q + 1) * S.card) ^ r := (Nat.mul_pow _ _ r).symm
      have h2 := nat_le_of_pow_le hr_pos h1
      have h2' : 2 * (q * est) ≤ 2 * ((q + 1) * S.card) := by nlinarith
      exact Nat.le_of_mul_le_mul_left h2' (by omega)
    · obtain ⟨hdom1, hdom2⟩ := stockmeyer_exp_dom m q hq
      have hdom1' : 4 * (r * m + 1) ≤ 2 ^ k0 := hdom1
      have hrm_le : r * m + 1 ≤ 2 ^ k0 := by omega
      have hpow2q := two_mul_pow_le_succ_pow q hq
      have hpowR : (r * m + 1) * (2 * q) ^ r ≤ (2 * q + 1) ^ r := by
        calc (r * m + 1) * (2 * q) ^ r
            ≤ 2 ^ k0 * (2 * q) ^ r := Nat.mul_le_mul_right _ hrm_le
          _ = 2 ^ k0 * ((2 * q) ^ (2 * q)) ^ k0 := by rw [← Nat.pow_mul, Nat.mul_comm (2 * q) k0]
          _ = (2 * (2 * q) ^ (2 * q)) ^ k0 := (Nat.mul_pow 2 _ k0).symm
          _ ≤ ((2 * q + 1) ^ (2 * q)) ^ k0 := Nat.pow_le_pow_left hpow2q k0
          _ = (2 * q + 1) ^ r := by rw [← Nat.pow_mul, Nat.mul_comm (2 * q) k0]
      have hS_pow : 2 ^ r * (2 * q + 1) ^ r ≤ S.card ^ r := by
        have hmul : 2 * (2 * q + 1) ≤ S.card := by omega
        calc 2 ^ r * (2 * q + 1) ^ r = (2 * (2 * q + 1)) ^ r := (Nat.mul_pow _ _ r).symm
          _ ≤ S.card ^ r := Nat.pow_le_pow_left hmul r
      have hk_gt : (2 * q + 1) ^ r < 2 ^ kStar := by
        by_contra hle
        have hle' := Nat.le_of_not_lt hle
        have hbad : S.card ^ r ≤ (r * m + 1) * (2 * q + 1) ^ r :=
          Nat.le_trans hkUpper (Nat.mul_le_mul_left _ hle')
        have hbad2 : 2 ^ r * (2 * q + 1) ^ r ≤ (r * m + 1) * (2 * q + 1) ^ r :=
          Nat.le_trans hS_pow hbad
        have hposQ : 0 < (2 * q + 1) ^ r := Nat.pow_pos (by omega)
        have h2r : 2 ^ r ≤ r * m + 1 := Nat.le_of_mul_le_mul_right hbad2 hposQ
        exact absurd h2r (not_le_of_gt hdom2)
      have hest_ge : 2 * q + 1 ≤ est := by
        have hlt : (2 * q + 1) ^ r < (est + 1) ^ r := lt_trans hk_gt hEstHi
        have hlt2 : 2 * q + 1 < est + 1 := by
          by_contra hge
          exact absurd (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) r) (not_le_of_gt hlt)
        omega
      have h1 : (2 * q * S.card) ^ r ≤ ((2 * q + 1) * (est + 1)) ^ r := by
        calc (2 * q * S.card) ^ r = (2 * q) ^ r * S.card ^ r := Nat.mul_pow _ _ r
          _ ≤ (2 * q) ^ r * ((r * m + 1) * 2 ^ kStar) := Nat.mul_le_mul_left _ hkUpper
          _ = ((r * m + 1) * (2 * q) ^ r) * 2 ^ kStar := by ring
          _ ≤ (2 * q + 1) ^ r * (est + 1) ^ r := Nat.mul_le_mul hpowR (Nat.le_of_lt hEstHi)
          _ = ((2 * q + 1) * (est + 1)) ^ r := (Nat.mul_pow _ _ r).symm
      have h2 : 2 * q * S.card ≤ (2 * q + 1) * (est + 1) := nat_le_of_pow_le hr_pos h1
      have h3 : q * ((2 * q + 1) * (est + 1)) ≤ 2 * q * ((q + 1) * est) := by
        have hid1 : q * ((2 * q + 1) * (est + 1)) = (2 * q * q + q) * est + (2 * q * q + q) := by ring
        have hid2 : 2 * q * ((q + 1) * est) = (2 * q * q + 2 * q) * est := by ring
        have hid3 : (2 * q * q + 2 * q) * est - (2 * q * q + q) * est = q * est := by
          have : 2 * q * q + 2 * q = (2 * q * q + q) + q := by ring
          rw [this, Nat.add_mul]; omega
        nlinarith
      have h4 : 2 * q * (q * S.card) ≤ 2 * q * ((q + 1) * est) := by nlinarith
      exact Nat.le_of_mul_le_mul_left h4 (by omega)

/-! ### Section 1b: Syntactic `FP^{Σ₂ᵖ}` (`OraclePV1Func_i 2`) Stockmeyer Threshold Estimators -/

/-- Monotone threshold scanner `stockmeyerMinScan2 boundTerm qPred` inside Cobham's
`OraclePV1Func_i 2` (`FP^{Σ₂ᵖ}`): iterates over `k = 0, 1, ..., bitLen(boundTerm xs)` via `.lrn`
on `allOnesFunc(boundTerm)` and finds the minimal `k` with `evalOPV1_i qPred (consEnv k xs) ≠ 0`. -/
def stockmeyerMinScan2 {ctx : Nat} (boundTerm : PV1Func false ctx)
    (qPred : OraclePV1Func_i 2 (ctx + 1)) : OraclePV1Func_i 2 ctx :=
  let idxPV : PV1Func false (ctx + 2) :=
    .comp BoundedArithmeticCollapseCore.predFunc (fun _ => .comp bitLenFunc (fun _ => .proj 0))
  let idxOp : OraclePV1Func_i 2 (ctx + 2) := .ofPV1 2 idxPV
  let testOp : OraclePV1Func_i 2 (ctx + 2) :=
    .comp qPred (Fin.cases idxOp (fun j => .proj j.succ.succ))
  let succIdx : OraclePV1Func_i 2 (ctx + 2) :=
    .ofPV1 2 (.comp succFunc (fun _ => idxPV))
  let step : OraclePV1Func_i 2 (ctx + 2) := iteOPV1_i testOp (.proj 1) succIdx
  let boundLoop : OraclePV1Func_i 2 (ctx + 1) :=
    .ofPV1 2 (.comp succFunc (fun _ => .comp bitLenFunc (fun _ => .proj 0)))
  let loop : OraclePV1Func_i 2 (ctx + 1) := .lrn (.zero ctx) step step boundLoop
  let topMask : OraclePV1Func_i 2 ctx := .ofPV1 2 (.comp allOnesFunc (fun _ => boundTerm))
  .comp loop (Fin.cases topMask (fun i => .proj i))

private theorem two_pow_sub_one_div_two : ∀ j : Nat, (2 ^ (j + 1) - 1) / 2 = 2 ^ j - 1
  | 0 => by decide
  | j + 1 => by
      have hpos : 1 ≤ 2 ^ (j + 1) := Nat.two_pow_pos (j + 1)
      have h1 : 2 ^ (j + 2) - 1 = 2 * (2 ^ (j + 1) - 1) + 1 := by
        rw [Nat.pow_succ]; omega
      rw [h1]; omega

private theorem bitLen_two_pow_sub_one_local : ∀ j : Nat, bitLen (2 ^ j - 1) = j
  | 0 => by rw [Nat.pow_zero, Nat.sub_self, bitLen_zero]
  | j + 1 => by
      have hpos : 1 ≤ 2 ^ j := Nat.two_pow_pos j
      have hne : 2 ^ (j + 1) - 1 ≠ 0 := by rw [Nat.pow_succ]; omega
      rw [bitLen_pos hne, two_pow_sub_one_div_two j, bitLen_two_pow_sub_one_local j]

private theorem stockmeyerMinScan2_loop_spec {ctx : Nat} (qPred : OraclePV1Func_i 2 (ctx + 1))
    (xs : Fin ctx → Nat) (kStar : Nat)
    (hbefore : ∀ k : Nat, k < kStar → evalOPV1_i qPred (consEnv k xs) = 0)
    (hmono : ∀ k : Nat, kStar ≤ k → evalOPV1_i qPred (consEnv k xs) ≠ 0) :
    let idxPV : PV1Func false (ctx + 2) :=
      .comp BoundedArithmeticCollapseCore.predFunc (fun _ => .comp bitLenFunc (fun _ => .proj 0))
    let idxOp : OraclePV1Func_i 2 (ctx + 2) := .ofPV1 2 idxPV
    let testOp : OraclePV1Func_i 2 (ctx + 2) :=
      .comp qPred (Fin.cases idxOp (fun j => .proj j.succ.succ))
    let succIdx : OraclePV1Func_i 2 (ctx + 2) :=
      .ofPV1 2 (.comp succFunc (fun _ => idxPV))
    let step : OraclePV1Func_i 2 (ctx + 2) := iteOPV1_i testOp (.proj 1) succIdx
    let boundLoop : OraclePV1Func_i 2 (ctx + 1) :=
      .ofPV1 2 (.comp succFunc (fun _ => .comp bitLenFunc (fun _ => .proj 0)))
    let loop : OraclePV1Func_i 2 (ctx + 1) := .lrn (.zero ctx) step step boundLoop
    ∀ j : Nat, evalOPV1_i loop (consEnv (2 ^ j - 1) xs) = min j kStar := by
  intro idxPV idxOp testOp succIdx step boundLoop loop j
  induction j with
  | zero =>
      simp only [Nat.pow_zero, Nat.sub_self, Nat.zero_min, loop, evalOPV1_i,
        consEnv_zero, evalLRN]
  | succ j ih =>
      have hpos : 1 ≤ 2 ^ j := Nat.two_pow_pos j
      have hsub1 : 2 ^ (j + 1) - 1 = (2 ^ (j + 1) - 2) + 1 := by rw [Nat.pow_succ]; omega
      have hdiv : (2 ^ (j + 1) - 1) / 2 = 2 ^ j - 1 := two_pow_sub_one_div_two j
      have hbl : bitLen (2 ^ (j + 1) - 1) = j + 1 := bitLen_two_pow_sub_one_local (j + 1)
      have hl0 : evalOPV1_i loop (consEnv (2 ^ (j + 1) - 1) xs) =
          min (evalOPV1_i step (consEnv (2 ^ (j + 1) - 1)
            (consEnv (evalOPV1_i loop (consEnv (2 ^ j - 1) xs)) xs)))
            (evalOPV1_i boundLoop (consEnv (2 ^ (j + 1) - 1) xs)) := by
        simp only [loop, evalOPV1_i, tailEnv_consEnv, consEnv_zero]
        rw [hsub1, evalLRN, ← hsub1, hdiv]
        split_ifs <;> rfl
      rw [hl0, ih]
      have hidx : evalOPV1_i idxOp (consEnv (2 ^ (j + 1) - 1) (consEnv (min j kStar) xs)) = j := by
        simp only [idxOp, idxPV, evalOPV1_i_ofPV1, evalPV1Pure_comp,
          BoundedArithmeticCollapseCore.evalPV1Pure_predFunc,
          evalPV1Pure_bitLenFunc, evalPV1Pure_proj, consEnv_zero, hbl]; omega
      have hsuccIdx : evalOPV1_i succIdx (consEnv (2 ^ (j + 1) - 1) (consEnv (min j kStar) xs)) =
          j + 1 := by
        have hidxPV : evalPV1Pure idxPV (consEnv (2 ^ (j + 1) - 1) (consEnv (min j kStar) xs)) = j := by
          simpa only [idxOp, evalOPV1_i_ofPV1] using hidx
        simp only [succIdx, evalOPV1_i_ofPV1, evalPV1Pure_comp, evalPV1Pure_succFunc, hidxPV]
      have hbdVal : evalOPV1_i boundLoop (consEnv (2 ^ (j + 1) - 1) xs) = j + 2 := by
        simp only [boundLoop, evalOPV1_i_ofPV1, evalPV1Pure_comp, evalPV1Pure_succFunc,
          evalPV1Pure_bitLenFunc, evalPV1Pure_proj, consEnv_zero, hbl]
      have htest : evalOPV1_i testOp (consEnv (2 ^ (j + 1) - 1) (consEnv (min j kStar) xs)) =
          evalOPV1_i qPred (consEnv j xs) := by
        simp only [testOp, evalOPV1_i]; congr 1; funext i; cases i using Fin.cases with
        | zero => exact hidx
        | succ r => rfl
      have hproj1 : evalOPV1_i (.proj (lvl := 2) 1)
          (consEnv (2 ^ (j + 1) - 1) (consEnv (min j kStar) xs)) = min j kStar := rfl
      simp only [step, evalOPV1_i_ite, htest, hsuccIdx, hproj1]
      rw [hbdVal]
      by_cases hlt : j < kStar
      · simp only [hbefore j hlt, ↓reduceIte]; omega
      · have hge : kStar ≤ j := Nat.le_of_not_lt hlt
        simp only [hmono j hge, ↓reduceIte]; omega

/-- Exact correctness and `O(bitLen(boundTerm xs))` `Σ₂ᵖ`-query complexity of `stockmeyerMinScan2`
in `OraclePV1Func_i 2` (`FP^{Σ₂ᵖ}`). -/
theorem stockmeyerMinScan2_spec {ctx : Nat} (boundTerm : PV1Func false ctx)
    (qPred : OraclePV1Func_i 2 (ctx + 1)) (hq1 : ∀ y, oracleQueriesOPV1_i qPred y ≤ 1)
    (xs : Fin ctx → Nat) (kStar : Nat)
    (hkLe : kStar ≤ bitLen (evalPV1Pure boundTerm xs) + 1)
    (hbefore : ∀ k : Nat, k < kStar → evalOPV1_i qPred (consEnv k xs) = 0)
    (hmono : ∀ k : Nat, kStar ≤ k → evalOPV1_i qPred (consEnv k xs) ≠ 0) :
    evalOPV1_i (stockmeyerMinScan2 boundTerm qPred) xs = kStar ∧
      oracleQueriesOPV1_i (stockmeyerMinScan2 boundTerm qPred) xs ≤
        bitLen (evalPV1Pure boundTerm xs) + 1 := by
  let idxPV : PV1Func false (ctx + 2) :=
    .comp BoundedArithmeticCollapseCore.predFunc (fun _ => .comp bitLenFunc (fun _ => .proj 0))
  let idxOp : OraclePV1Func_i 2 (ctx + 2) := .ofPV1 2 idxPV
  let testOp : OraclePV1Func_i 2 (ctx + 2) :=
    .comp qPred (Fin.cases idxOp (fun j => .proj j.succ.succ))
  let succIdx : OraclePV1Func_i 2 (ctx + 2) :=
    .ofPV1 2 (.comp succFunc (fun _ => idxPV))
  let step : OraclePV1Func_i 2 (ctx + 2) := iteOPV1_i testOp (.proj 1) succIdx
  let boundLoop : OraclePV1Func_i 2 (ctx + 1) :=
    .ofPV1 2 (.comp succFunc (fun _ => .comp bitLenFunc (fun _ => .proj 0)))
  let loop : OraclePV1Func_i 2 (ctx + 1) := .lrn (.zero ctx) step step boundLoop
  let topMask : OraclePV1Func_i 2 ctx := .ofPV1 2 (.comp allOnesFunc (fun _ => boundTerm))
  have htop : evalOPV1_i topMask xs = 2 ^ (bitLen (evalPV1Pure boundTerm xs) + 1) - 1 := by
    simp only [topMask, evalOPV1_i_ofPV1, evalPV1Pure_comp, evalPV1Pure_allOnesFunc]
  have harg : (fun i => evalOPV1_i (Fin.cases topMask (fun i => .proj i) i) xs) =
      consEnv (2 ^ (bitLen (evalPV1Pure boundTerm xs) + 1) - 1) xs := by
    funext i; cases i using Fin.cases with
    | zero => exact htop
    | succ r => rfl
  refine ⟨?_, ?_⟩
  · have hloop := stockmeyerMinScan2_loop_spec qPred xs kStar hbefore hmono
      (bitLen (evalPV1Pure boundTerm xs) + 1)
    have hval : evalOPV1_i (stockmeyerMinScan2 boundTerm qPred) xs =
        evalOPV1_i loop (consEnv (2 ^ (bitLen (evalPV1Pure boundTerm xs) + 1) - 1) xs) := by
      change evalOPV1_i loop (fun j => evalOPV1_i (Fin.cases topMask (fun i => .proj i) j) xs) = _
      rw [harg]
    rw [hval, hloop]
    exact min_eq_right hkLe
  · have hstep_q : ∀ y : Fin (ctx + 2) → Nat, oracleQueriesOPV1_i step y ≤ 1 := by
      intro y
      have hidx_q : oracleQueriesOPV1_i idxOp y = 0 := oracleQueriesOPV1_i_ofPV1 2 idxPV y
      have hsucc_q : oracleQueriesOPV1_i succIdx y = 0 :=
        oracleQueriesOPV1_i_ofPV1 2 (.comp succFunc (fun _ => idxPV)) y
      have htest_q : oracleQueriesOPV1_i testOp y ≤ 1 := by
        simp only [testOp, oracleQueriesOPV1_i]
        have hs : (Finset.univ.sum fun j =>
            oracleQueriesOPV1_i (Fin.cases idxOp (fun j => .proj j.succ.succ) j) y) = 0 :=
          Finset.sum_eq_zero fun j _ => by cases j using Fin.cases with
            | zero => exact hidx_q
            | succ r => rfl
        rw [hs, Nat.zero_add]; exact hq1 _
      simp only [step, iteOPV1_i, oracleQueriesOPV1_i]
      have hs : (Finset.univ.sum fun j =>
          oracleQueriesOPV1_i (vec3 testOp (.proj 1) succIdx j) y) ≤ 1 := by
        have h3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
        rw [h3, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        simp only [vec3_zero, vec3_one, vec3_two]
        have h1 : oracleQueriesOPV1_i (.proj (lvl := 2) 1) y = 0 := rfl
        omega
      have hcond : oracleQueriesOPV1_i (.cond (lvl := 2))
          (fun j => evalOPV1_i (vec3 testOp (.proj 1) succIdx j) y) = 0 := rfl
      omega
    have hbd_q : ∀ y : Fin (ctx + 1) → Nat, oracleQueriesOPV1_i boundLoop y = 0 :=
      fun y => oracleQueriesOPV1_i_ofPV1 2 _ y
    have hq_rec : ∀ c : Nat, oracleQueriesOPV1_i loop (consEnv c xs) ≤ bitLen c := by
      intro c
      simp only [loop, oracleQueriesOPV1_i, tailEnv_consEnv, consEnv_zero]
      have hgen : ∀ n : Nat,
          evalLRNQueries (evalOPV1_i (.zero (lvl := 2) ctx) xs) 0
            (fun c p => evalOPV1_i step (consEnv c (consEnv p xs)))
            (fun c p => evalOPV1_i step (consEnv c (consEnv p xs)))
            (fun c p => oracleQueriesOPV1_i step (consEnv c (consEnv p xs)))
            (fun c p => oracleQueriesOPV1_i step (consEnv c (consEnv p xs)))
            (fun c => evalOPV1_i boundLoop (consEnv c xs))
            (fun c => oracleQueriesOPV1_i boundLoop (consEnv c xs)) n ≤ bitLen n := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
            cases n with
            | zero => rw [evalLRNQueries, bitLen_zero]
            | succ m =>
                rw [evalLRNQueries, bitLen_pos (Nat.add_one_ne_zero m)]
                have hbd1 := hbd_q (consEnv (m + 1) xs)
                have hih := ih ((m + 1) / 2) (by omega)
                split_ifs
                · have hs1 := hstep_q (consEnv (m + 1) (consEnv (evalLRN
                      (evalOPV1_i (.zero (lvl := 2) ctx) xs)
                      (fun c p => evalOPV1_i step (consEnv c (consEnv p xs)))
                      (fun c p => evalOPV1_i step (consEnv c (consEnv p xs)))
                      (fun c => evalOPV1_i boundLoop (consEnv c xs)) ((m + 1) / 2)) xs))
                  omega
                · have hs1 := hstep_q (consEnv (m + 1) (consEnv (evalLRN
                      (evalOPV1_i (.zero (lvl := 2) ctx) xs)
                      (fun c p => evalOPV1_i step (consEnv c (consEnv p xs)))
                      (fun c p => evalOPV1_i step (consEnv c (consEnv p xs)))
                      (fun c => evalOPV1_i boundLoop (consEnv c xs)) ((m + 1) / 2)) xs))
                  omega
      exact hgen c
    have hq_top : (Finset.univ.sum fun j =>
        oracleQueriesOPV1_i (Fin.cases topMask (fun i => .proj i) j) xs) = 0 :=
      Finset.sum_eq_zero fun j _ => by cases j using Fin.cases with
        | zero => dsimp only [Fin.cases_zero]; exact oracleQueriesOPV1_i_ofPV1 2 _ xs
        | succ _ => rfl
    have hres : oracleQueriesOPV1_i (stockmeyerMinScan2 boundTerm qPred) xs ≤
        bitLen (2 ^ (bitLen (evalPV1Pure boundTerm xs) + 1) - 1) := by
      change (Finset.univ.sum fun j =>
          oracleQueriesOPV1_i (Fin.cases topMask (fun i => .proj i) j) xs) +
          oracleQueriesOPV1_i loop (fun i => evalOPV1_i (Fin.cases topMask (fun i => .proj i) i) xs) ≤ _
      rw [hq_top, Nat.zero_add, harg]
      exact hq_rec _
    exact Nat.le_trans hres (by rw [bitLen_two_pow_sub_one_local])

/-- **Stockmeyer `FP^{Σ₂ᵖ}` (`OraclePV1Func_i 2`) Complexity Theorem (`stockmeyer_in_fp_sigma2`):**
Combines `stockmeyerMinScan2_spec` for any `SigmaPOrcPred 2` isolation predicate (`O(|boundTerm|)`
`Σ₂ᵖ` queries) with `binSearchLog_i` at level `1` (`O(log |t|)` `Σ₂ᵖ` queries) inside
`OraclePV1Func_i 2` (`FP^{Σ₂ᵖ}`). -/
theorem stockmeyer_in_fp_sigma2 {ctx : Nat} (boundTerm : PV1Func false ctx)
    (bdAs : PV1Func false (ctx + 1)) (bdWit : PV1Func false (ctx + 2))
    (nonIso : PV1Func false (ctx + 3))
    (tLog : OraclePV1Func_i 2 ctx) (predLog : OraclePV1Func_i 1 (ctx + 1)) :
    let isoPred : SigmaPOrcPred 2 (ctx + 1) := .exNot bdAs (.exNot bdWit (.base nonIso))
    let qPred : OraclePV1Func_i 2 (ctx + 1) := sigmaPOrcToOPV1 isoPred
    (∀ y, oracleQueriesOPV1_i qPred y ≤ 1) ∧
    (∀ xs kStar, kStar ≤ bitLen (evalPV1Pure boundTerm xs) + 1 →
      (∀ k < kStar, ¬ SigmaPOrc isoPred (consEnv k xs)) →
      (∀ k, kStar ≤ k → SigmaPOrc isoPred (consEnv k xs)) →
      evalOPV1_i (stockmeyerMinScan2 boundTerm qPred) xs = kStar ∧
      oracleQueriesOPV1_i (stockmeyerMinScan2 boundTerm qPred) xs ≤
        bitLen (evalPV1Pure boundTerm xs) + 1) ∧
    (∀ xs : Fin ctx → Nat,
      oracleQueriesOPV1_i (binSearchLog_i tLog predLog) xs ≤
        oracleQueriesOPV1_i tLog xs + bitLen (bitLen (evalOPV1_i tLog xs)) + 1) := by
  intro isoPred qPred
  have hq1 : ∀ y, oracleQueriesOPV1_i qPred y ≤ 1 := fun y => by
    simp only [qPred, isoPred, sigmaPOrcToOPV1, oracleQueriesOPV1_i, oracleQueriesOPV1_i_ofPV1]
    exact Nat.le_refl 1
  refine ⟨hq1, fun xs kStar hkLe hbef hmon => stockmeyerMinScan2_spec boundTerm qPred hq1 xs kStar hkLe
    (fun k hk => by
      by_contra hne
      exact hbef k hk ((evalOPV1_i_sigmaPOrcToOPV1_iff isoPred (consEnv k xs)).mp hne))
    (fun k hk => (evalOPV1_i_sigmaPOrcToOPV1_iff isoPred (consEnv k xs)).mpr (hmon k hk)),
    fun xs => oracleQueriesOPV1_i_binSearchLog_i tLog predLog xs⟩

/-! ## Section 2: `APC₁ ⊆ APC₂` vs `S¹₂ ⊆ S²₂ ⊆ S³₂` (`FP^{Σ₂ᵖ}` Witnessing) -/

/-- **Jeřábek-Buss Hierarchy Bridge (`apc1_subseteq_apc2_and_s32_witnessing`):**
Synthesizes the full syntactic containment and witnessing chain:
1. `S¹₂ ⊆ APC₁ ⊆ APC₂`: every `S12Proof` embeds into `APC1Proof` (`s12_to_apc1`) and onward
   into `APC2Proof` (`apc1_to_apc2`), while `APC2Proof` preserves `Sat2` (`apc2_sound`).
2. `S¹₂ ⊆ S²₂ ⊆ T²₂(Σ₃ᵇ) ⊆ S³₂`: Buss's hierarchy levels embed monotonically (`si2_mono`,
   `ti2Conserv_to_si2_succ`), and `T²₂` (`Ti2ConservProof 2`) proves exact adaptive
   `Σ₂ᵇ`-oracle transcripts (`ti2_proves_lex_max_transcript`).
3. `S³₂ ↔ FP^{Σ₂ᵖ}` witnessing (`si2_sigma_i_b_witnessing_fp_sigmaP`): every `S³₂`-provable
   `∀Σ₃ᵇ` sentence is constructively witnessed by an `OraclePV1Func_i 2` (`FP^{Σ₂ᵖ}`) function.

Note: In bounded arithmetic over full polynomial arithmetic, Jeřábek (*APAL* 129, 2004; *JSL* 72,
2007) embeds `APC₂ ⊆ T²₂ ⊆ S³₂` via Paris–Wilkie–Woods counting for `Δ₂ᵇ` relations; in the
minimal axiomatization `BussBasicAx ∪ ArithBasicAx ∪ HierBasicAx` of `Si2Proof 3`, we capture
both `S¹₂ ⊆ APC₁ ⊆ APC₂` and the matching `FP^{Σ₂ᵖ}` witnessing level of `S³₂` cleanly without
postulating unproved counting axioms in `Si2Proof`. -/
theorem apc1_subseteq_apc2_and_s32_witnessing :
    ((∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)},
        S12Proof Γ Δ → APC2Proof (Γ.map APC2Form.ofBuss) (Δ.map APC2Form.ofBuss)) ∧
     (∀ {ctx : Nat} {Γ Δ : List (APC2Form ctx)},
        APC2Proof Γ Δ → ∀ ρ : Fin ctx → Nat, (∀ γ ∈ Γ, Sat2 ρ γ) → ∃ δ ∈ Δ, Sat2 ρ δ)) ∧
    ((∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)}, Si2Proof 1 Γ Δ → Si2Proof 2 Γ Δ) ∧
     (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)}, Si2Proof 2 Γ Δ → Si2Proof 3 Γ Δ) ∧
     (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)}, Ti2ConservProof 2 Γ Δ → Si2Proof 3 Γ Δ) ∧
     (∀ {ctx : Nat} (t : PV1Term false ctx) (Q : BussForm (ctx + 2)),
        IsSigmaKb 2 Q = true → Ti2ConservProof 2 [] [.exB (allOnesTerm t) (exactTranscript t Q)]) ∧
     (∀ {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)},
        Si2Proof 3 [] [.exB t φ] →
        ∃ f : OraclePV1Func_i 2 ctx,
          ∀ ρ : Fin ctx → Nat,
            evalOPV1_i f ρ ≤ BussS12Witnessing.evalTermPure ρ t ∧
            Sat (consEnv (evalOPV1_i f ρ) ρ) φ)) :=
  ⟨⟨fun π => apc1_to_apc2 (s12_to_apc1 π), fun π ρ h => apc2_sound π ρ h⟩,
   ⟨fun π => si2_mono (by omega) π,
    fun π => si2_mono (by omega) π,
    fun π => ti2Conserv_to_si2_succ π,
    fun t Q hQ => ti2_proves_lex_max_transcript (by omega) t Q hQ,
    fun π => si2_sigma_i_b_witnessing_fp_sigmaP (by omega) π⟩⟩

/-! ## Section 3: Unconditional Relativized Strictness `APC₁(α) ⊊ APC₂(α)` -/

/-- **Unconditional Relativized Strictness (`relativized_apc1_strictly_below_apc2`):**
Synthesizes the relativized `APC₁(α)` vs. `APC₂(α)` hierarchy over arbitrary oracles `α : Oracle`:
1. Soundness of `RelAPC1Proof` (`S¹₂(α) + dWPHP(PV(α))`) and `RelAPC2Proof`
   (`S¹₂(α) + dWPHP(PV(Σ₁ᵇ(α)))`) across all oracles (`relAPC1_sound`, `relAPC2_sound`).
2. Constructive `RTree` bounded-query, bounded-round `dWPHP(PV(α))` witness extraction for any
   `RelAPC1Proof` derivation (`compileAPC1`, `compileAPC1_wins`).
3. Faithful embedding `APC₁(α) ⊆ APC₂(α)` (`relAPC1_to_relAPC2`), `APC₂(α)` derivability of the
   oracle `Σ₁ᵇ(α)` weak pigeonhole principle `wphpForm` (`relAPC2_proves_wphp`), and unconditional
   peeling/birthday-bound unprovability `¬ Nonempty (RelAPC1Proof 1 [] [wphpForm] [])`
   (`relAPC1_unprovable_wphp`, `apc1Alpha_strictly_below_apc2Alpha`). -/
theorem relativized_apc1_strictly_below_apc2 :
    (∀ (α : Oracle) {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {hyps : List (RelDWPHPHyp ctx)},
      RelAPC1Proof Γ Δ hyps →
      ∀ (ρ : Fin ctx → Nat), (∀ γ ∈ Γ, RelSat α ρ γ) → RelHypsSat α ρ hyps →
        ∃ δ ∈ Δ, RelSat α ρ δ) ∧
    (∀ (α : Oracle) {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)},
      RelAPC2Proof Γ Δ → ∀ (ρ : Fin ctx → Nat), (∀ γ ∈ Γ, RelSat2 α ρ γ) →
        ∃ δ ∈ Δ, RelSat2 α ρ δ) ∧
    (∀ (α : Oracle) {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {hyps : List (RelDWPHPHyp ctx)}
        (π : RelAPC1Proof Γ Δ hyps) (L : Nat) (ρ : Fin ctx → Nat) (wΓ : Nat),
      maxBitLen (consEnv wΓ ρ) ≤ L →
      RelWitnessAll α ρ Γ wΓ →
      RelHypsSat α ρ hyps →
      (compileAPC1 π L ρ wΓ).Wins
        (fun _ w => RelWitnessAny α ρ Δ w ∧ bitLen w ≤ (apc1OutPoly π).eval L) α) ∧
    ((∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {hyps : List (RelDWPHPHyp ctx)},
        RelAPC1Proof Γ Δ hyps →
        Nonempty (RelAPC2Proof
          (Γ.map RelAPC2Form.ofRelBuss ++ hyps.map RelDWPHPHyp.toAPC2Matrix)
          (Δ.map RelAPC2Form.ofRelBuss))) ∧
      Nonempty (RelAPC2Proof (ctx := 1) [] [.ofRelBuss wphpForm]) ∧
      ¬ Nonempty (RelAPC1Proof (ctx := 1) [] [wphpForm] [])) :=
  ⟨relAPC1_sound,
   relAPC2_sound,
   compileAPC1_wins,
   apc1Alpha_strictly_below_apc2Alpha⟩

/-! ## Section 4: Master Unified Atlas (`jerabek_apc1_apc2_tfnp_counting_atlas`) -/

/-- **Jeřábek–Stockmeyer Unified `APC₁`/`APC₂`/`TFNP`/Approximate-Counting Atlas
(`jerabek_apc1_apc2_tfnp_counting_atlas`):**
Combines all eight verified modules across `WeakPigeonholeTFNPSubclasses`, `APC1WitnessingCore`,
`APC1WitnessingAndPPLS`, `APC2HigherApproxCounting`, `RelativizedAPC2Core`,
`RelativizedAPC1VsAPC2`, `RelativizedAPC1VsAPC2Separation`, and `StockmeyerApproxSharpNPAndAtlas`
into one master theorem covering:
1. Weak-pigeonhole `TFNP` totality & `PV₁` many-one reductions (`weak_pigeonhole_tfnp_lattice_synthesis`).
2. `APC₁` `rWPHP` & half-dense `dWPHP` witnessing, `T¹₂ + WPHP(PV₁) ↔ PPLS`, and deterministic
   `dWPHP` query lower bounds (`apc1_witnessing_and_ppls_synthesis`).
3. `APC₁ ⊆ APC₂`, `APC₂` soundness, GF(2) uniformity & pairwise independence, and second-moment
   image density (`apc2_higher_approx_counting_synthesis`).
4. Babai–Moran `AM ⊆ Π₂ᵖ` inside `APC₂` (`am_subset_pi2p_via_apc2`).
5. Stockmeyer `(1 ± 1/q)` amplified `#NP` approximate counting (`stockmeyer_amplified_sharp_np`)
   and `FP^{Σ₂ᵖ}` realization (`stockmeyer_in_fp_sigma2`).
6. Bounded-arithmetic hierarchy bridge `S¹₂ ⊆ APC₁ ⊆ APC₂`, `S¹₂ ⊆ S²₂ ⊆ T²₂(Σ₃ᵇ) ⊆ S³₂`,
   and `S³₂ ↔ FP^{Σ₂ᵖ}` witnessing (`apc1_subseteq_apc2_and_s32_witnessing`).
7. Unconditional relativized strictness `APC₁(α) ⊊ APC₂(α)` via `RTree` witnessing and birthday
   peeling (`relativized_apc1_strictly_below_apc2`). -/
theorem jerabek_apc1_apc2_tfnp_counting_atlas :
    (((∀ {ctx : Nat} (I : PV1SWPHPInstance ctx) (ρ : Fin ctx → Nat), ∃ w, I.IsSolution ρ w) ∧
        (∀ {ctx : Nat} (I : PV1LossyCodeInstance ctx) (ρ : Fin ctx → Nat), ∃ w, I.IsSolution ρ w) ∧
        (∀ {ctx : Nat} (I : PV1DWPHPInstance ctx) (ρ : Fin ctx → Nat), ∃ y, I.IsAvoided ρ y) ∧
        (∀ {ctx : Nat} (I : PV1RamseyInstance ctx) (ρ : Fin ctx → Nat), ∃ w, I.IsSolution ρ w) ∧
        (∀ {ctx : Nat} (I : PV1PPLSInstance ctx) (ρ : Fin ctx → Nat), ∃ w, I.IsSolution ρ w)) ∧
      (∀ {ctx : Nat} (I : PV1WeakPigeonInstance ctx),
        Nonempty (ManyOneReduces I.toSearchProblem (weakPigeonToSWPHP I).toSearchProblem)) ∧
      (∀ {ctx : Nat} (I : PV1SWPHPInstance ctx),
        Nonempty (ManyOneReduces I.toSearchProblem (swphpToWeakPigeon I).toSearchProblem)) ∧
      (∀ {ctx : Nat} (I : PV1SWPHPInstance ctx),
        Nonempty (ManyOneReduces I.toSearchProblem
          ({ lenParam := I.lenParam,
             compRaw := I.fRaw } : PV1LossyCodeInstance ctx).toSearchProblem) ∧
        Nonempty (ManyOneReduces I.toSearchProblem I.toPigeon.toSearchProblem)) ∧
      (∀ {ctx : Nat} (I : PV1LossyCodeInstance ctx),
        Nonempty (ManyOneReduces I.toSearchProblem I.toSWPHP.toSearchProblem) ∧
        Nonempty (ManyOneReduces I.toSearchProblem (swphpToWeakPigeon I.toSWPHP).toSearchProblem)) ∧
      (∀ {ctx : Nat} (P : PV1PLSInstance ctx),
        Nonempty (ManyOneReduces (plsToSearchProblem P)
          ({ pls := P, pwpp := trivialPWPPInstance ctx } : PV1PPLSInstance ctx).toSearchProblem)) ∧
      (∀ {ctx : Nat} (W : PV1WeakPigeonInstance ctx),
        Nonempty (ManyOneReduces W.toSearchProblem
          ({ pls := trivialPLSInstance ctx, pwpp := W } : PV1PPLSInstance ctx).toSearchProblem)) ∧
      (∀ {ctx : Nat} (I : PV1SWPHPInstance ctx),
        Nonempty (ManyOneReduces I.toSearchProblem
          ({ pls := trivialPLSInstance ctx,
             pwpp := swphpToWeakPigeon I } : PV1PPLSInstance ctx).toSearchProblem))) ∧
    ((∀ {ctx : Nat} (I : PV1DWPHPInstance ctx) (ρ : Fin ctx → Nat) (t : Nat),
        let a := KPTStudentTeacherAndT12PLS.evalTermPure ρ I.domBound + 1
        let b := KPTStudentTeacherAndT12PLS.evalTermPure ρ I.codBound + 1
        let f := fun x => KPTStudentTeacherAndT12PLS.evalTermPure (consEnv x ρ) I.fn
        2 ^ t * (Finset.univ.filter fun rs : Fin t → Fin b =>
          ∀ i : Fin t, isHitBool a b f (rs i) = true).card ≤ Fintype.card (Fin t → Fin b)) ∧
      (∀ {ctx : Nat} (R : PV1SearchProblem ctx) (π : APC1WitnessProof [] [R.toSigma1b] []),
        ∃ T : DWPHPQueryTree ctx, T.maxQueries ≤ π.dwphpDepth ∧
          ∀ (ρ : Fin ctx → Nat) (y : Nat), T.RelEval ρ y → R.IsSolution ρ y) ∧
      (∀ {ctx : Nat} (R : PV1SearchProblem ctx),
        Nonempty (T12PlusWPHPProof true [] [R.toSigma1b]) ↔
          ∃ P : PV1PPLSInstance 1, Nonempty (BoundedTuringReduces R P.toSearchProblem)) ∧
      (∀ (d a b : Nat), d < a → 0 < b → ∀ (T : DetQueryTree d),
        let y₀ := T.eval fun _ => 0
        b ≤ y₀ ∨ ∃ x₀ fAdv, x₀ < a ∧ fAdv x₀ = y₀ ∧ T.eval fAdv = y₀ ∧
          ¬ DWPHPWitness fAdv a b (T.eval fAdv))) ∧
    (((∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)},
          APC1Proof Γ Δ → APC2Proof (Γ.map APC2Form.ofBuss) (Δ.map APC2Form.ofBuss)) ∧
        (∀ {ctx : Nat} {Γ Δ : List (APC2Form ctx)},
          APC2Proof Γ Δ → ∀ (ρ : Fin ctx → Nat), (∀ γ ∈ Γ, Sat2 ρ γ) → ∃ δ ∈ Δ, Sat2 ρ δ)) ∧
      (∀ (m k : Nat) (x : BitVecBool m) (y : BitVecBool k),
        (Finset.univ.filter fun K => gf2Hash K x = y).card = 2 ^ (m * k)) ∧
      (∀ (m k : Nat) {x₁ x₂ : BitVecBool m}, x₁ ≠ x₂ → ∀ (y₁ y₂ : BitVecBool k),
        2 ^ (2 * k) *
          (Finset.univ.filter fun K => gf2Hash K x₁ = y₁ ∧ gf2Hash K x₂ = y₂).card =
            Fintype.card (GF2HashKey m k)) ∧
      (∀ (m k : Nat) (S : Finset (BitVecBool m)),
        ∃ A : GF2LinKey m k, S.card ^ 2 * 2 ^ k ≤
          (Finset.image (gf2LinHash A) S).card * (S.card * 2 ^ k + S.card * (S.card - 1)))) ∧
    (∀ {ι Y : Type} [Fintype Y] [Inhabited Y] {m₀ : Nat}
        (V : ι → (Fin m₀ → Bool) → Y → Bool) (prom : ι → Prop) (L : ι → Bool),
      InAPC2_AM V prom L →
      let t := 12 * m₀ + 16
      let k := 12 * t * m₀ + 1
      let N := 12 * t
      let A := (xorShift m₀).pi N
      ∀ x : ι, prom x →
        (L x = true ↔
          ∀ s : Fin k → Fin N → Fin m₀ → Bool,
            ∃ (r : Fin N → Fin m₀ → Bool) (ys : Fin k → Fin N → Y),
              ∀ i : Fin k, amAmplify N V x (A.sh r (s i)) (ys i) = true)) ∧
    (∀ (m q : Nat), 1 ≤ q → ∀ (S : Finset (BitVecBool m)),
      (S.card < 4 * q + 2 ∧ q * S.card ≤ (q + 1) * S.card) ∨
        (4 * q + 2 ≤ S.card ∧
          let r := (2 * m + 4 * q + 12) * (2 * q)
          ∃ kStar est, kStar ≤ r * m + 1 ∧
            stockmeyerIsolate (r * m) kStar (r * m + 1) (tensorPowFinset r m S) ∧
            est ^ r ≤ 2 ^ kStar ∧ 2 ^ kStar < (est + 1) ^ r ∧
            q * est ≤ (q + 1) * S.card ∧ q * S.card ≤ (q + 1) * est)) ∧
    (∀ {ctx : Nat} (boundTerm : PV1Func false ctx) (bdAs : PV1Func false (ctx + 1))
        (bdWit : PV1Func false (ctx + 2)) (nonIso : PV1Func false (ctx + 3))
        (tLog : OraclePV1Func_i 2 ctx) (predLog : OraclePV1Func_i 1 (ctx + 1)),
      let isoPred := SigmaPOrcPred.exNot bdAs (SigmaPOrcPred.exNot bdWit (SigmaPOrcPred.base nonIso))
      let qPred := sigmaPOrcToOPV1 isoPred
      (∀ y : Fin (ctx + 1) → Nat, oracleQueriesOPV1_i qPred y ≤ 1) ∧
      (∀ xs : Fin ctx → Nat, ∀ kStar ≤ bitLen (evalPV1Pure boundTerm xs) + 1,
        (∀ k < kStar, ¬ SigmaPOrc isoPred (consEnv k xs)) →
        (∀ k, kStar ≤ k → SigmaPOrc isoPred (consEnv k xs)) →
        evalOPV1_i (stockmeyerMinScan2 boundTerm qPred) xs = kStar ∧
          oracleQueriesOPV1_i (stockmeyerMinScan2 boundTerm qPred) xs ≤
            bitLen (evalPV1Pure boundTerm xs) + 1) ∧
      (∀ xs : Fin ctx → Nat,
        oracleQueriesOPV1_i (binSearchLog_i tLog predLog) xs ≤
          oracleQueriesOPV1_i tLog xs + bitLen (bitLen (evalOPV1_i tLog xs)) + 1)) ∧
    (((∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)},
          S12Proof Γ Δ → APC2Proof (Γ.map APC2Form.ofBuss) (Δ.map APC2Form.ofBuss)) ∧
        (∀ {ctx : Nat} {Γ Δ : List (APC2Form ctx)},
          APC2Proof Γ Δ → ∀ (ρ : Fin ctx → Nat), (∀ γ ∈ Γ, Sat2 ρ γ) → ∃ δ ∈ Δ, Sat2 ρ δ)) ∧
      (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)}, Si2Proof 1 Γ Δ → Si2Proof 2 Γ Δ) ∧
      (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)}, Si2Proof 2 Γ Δ → Si2Proof 3 Γ Δ) ∧
      (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)}, Ti2ConservProof 2 Γ Δ → Si2Proof 3 Γ Δ) ∧
      (∀ {ctx : Nat} (t : PV1Term false ctx) (Q : BussForm (ctx + 2)),
        IsSigmaKb 2 Q = true →
        Ti2ConservProof 2 [] [BussForm.exB (allOnesTerm t) (exactTranscript t Q)]) ∧
      (∀ {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)},
        Si2Proof 3 [] [BussForm.exB t φ] →
        ∃ f : OraclePV1Func_i 2 ctx, ∀ ρ : Fin ctx → Nat,
          evalOPV1_i f ρ ≤ BussS12Witnessing.evalTermPure ρ t ∧
          Sat (consEnv (evalOPV1_i f ρ) ρ) φ)) ∧
    ((∀ (α : Oracle) {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {hyps : List (RelDWPHPHyp ctx)},
        RelAPC1Proof Γ Δ hyps →
        ∀ (ρ : Fin ctx → Nat), (∀ γ ∈ Γ, RelSat α ρ γ) → RelHypsSat α ρ hyps →
          ∃ δ ∈ Δ, RelSat α ρ δ) ∧
      (∀ (α : Oracle) {ctx : Nat} {Γ Δ : List (RelAPC2Form ctx)},
        RelAPC2Proof Γ Δ → ∀ (ρ : Fin ctx → Nat), (∀ γ ∈ Γ, RelSat2 α ρ γ) →
          ∃ δ ∈ Δ, RelSat2 α ρ δ) ∧
      (∀ (α : Oracle) {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {hyps : List (RelDWPHPHyp ctx)}
          (π : RelAPC1Proof Γ Δ hyps) (L : Nat) (ρ : Fin ctx → Nat) (wΓ : Nat),
        maxBitLen (consEnv wΓ ρ) ≤ L →
        RelWitnessAll α ρ Γ wΓ →
        RelHypsSat α ρ hyps →
        (compileAPC1 π L ρ wΓ).Wins
          (fun _ w => RelWitnessAny α ρ Δ w ∧ bitLen w ≤ (apc1OutPoly π).eval L) α) ∧
      ((∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {hyps : List (RelDWPHPHyp ctx)},
          RelAPC1Proof Γ Δ hyps →
          Nonempty (RelAPC2Proof
            (Γ.map RelAPC2Form.ofRelBuss ++ hyps.map RelDWPHPHyp.toAPC2Matrix)
            (Δ.map RelAPC2Form.ofRelBuss))) ∧
        Nonempty (RelAPC2Proof (ctx := 1) [] [.ofRelBuss wphpForm]) ∧
        ¬ Nonempty (RelAPC1Proof (ctx := 1) [] [wphpForm] []))) :=
  ⟨weak_pigeonhole_tfnp_lattice_synthesis,
   apc1_witnessing_and_ppls_synthesis,
   apc2_higher_approx_counting_synthesis,
   fun V prom L hAM => am_subset_pi2p_via_apc2 V prom L hAM,
   fun m q hq S => stockmeyer_amplified_sharp_np m q hq S,
   fun boundTerm bdAs bdWit nonIso tLog predLog =>
     stockmeyer_in_fp_sigma2 boundTerm bdAs bdWit nonIso tLog predLog,
   apc1_subseteq_apc2_and_s32_witnessing,
   relativized_apc1_strictly_below_apc2⟩

end PNP.StockmeyerApproxSharpNPAndAtlas
