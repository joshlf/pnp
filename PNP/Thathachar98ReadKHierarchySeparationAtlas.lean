/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Thathachar98HyperplanarPredicatesAndUpperBounds
import PNP.Thathachar98PseudoRectangleChebyshev
import PNP.Thathachar98AlmostUniversalHashMixing
import PNP.Thathachar98ExpLowerBoundsTheorem
import PNP.Ajtai05BooleanBPCore
import PNP.BooleanBranchingProgramAjtai05Atlas
import PNP.RegularResAndROBP
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Strict Syntactic Read-`k` Branching Program Hierarchy Separation Atlas

This zero-direct-Mathlib atlas module synthesizes the complete Thathachar (1998,
`doi:10.1145/276698.276881`) strict syntactic read-`k` branching program hierarchy formalization
across `PNP.Thathachar98HyperplanarPredicatesAndUpperBounds`,
`PNP.Thathachar98PseudoRectangleChebyshev`, `PNP.Thathachar98AlmostUniversalHashMixing`, and
`PNP.Thathachar98ExpLowerBoundsTheorem`, and bridges it into the repository's Boolean branching
program time-space tradeoff (`PNP.BooleanBranchingProgramAjtai05Atlas`), read-once resolution
duality (`PNP.RegularResAndROBP`), and complexity-theoretic / bounded-arithmetic barriers:

1. **Strict Syntactic Read-`k` Hierarchy Separations (`Section 1`):**
   - **Theorem 2 (`thathachar98_theorem2_bpk1_not_in_nbpk`, `BP_{k+1} \ NBP_k`):** for every
     `k ≥ 1`, `HSP_3^{k+1}` admits an explicit linear-size deterministic syntactic read-`(k + 1)`
     branching program (`hspUpperBP`), while every syntactic read-`k` nondeterministic branching
     program computing `HSP_3^{k+1}` requires exponential size `2 ^ (s / hspExpDenom k)`.
   - **Theorem 1 (`thathachar98_theorem1_strict_bpk_hierarchy`, `BP_k ⊊ BP_{k+1}`):** strict
     inclusion `BP_k ⊆ BP_{k+1}` coupled with the exponential deterministic read-`k` lower bound
     inherited via `SyntacticBP.toNBP`.
   - **Theorem 16 (`thathachar98_theorem16_bpk1_not_in_bpbpk`, `BP_{k+1} \ BPBP_k^ε`):** for
     every `k ≥ 1` and two-sided error `0 ≤ ε < 1/2`, `CHSP_3^{k+1}` admits an explicit linear-size
     deterministic syntactic read-`(k + 1)` branching program (`chspUpperBP`), while every syntactic
     read-`k` bounded-error probabilistic branching program computing `CHSP_3^{k+1}` with error `ε`
     requires exponential size `2 ^ (s / chspExpDenom k)`.
2. **Cross-Trunk Branching Program & Peano-Free Barrier Bridges (`Section 2`):**
   - Faithfully embeds every deterministic `SyntacticBP n` into `Ajtai05BooleanBPCore.BoolBP n`
     (`syntacticBPToBoolBP`), preserving vertex count, Boolean evaluation, and read-`k` query
     bounds (`syntacticBPToBoolBP_size`, `syntacticBPToBoolBP_eval`,
     `syntacticBPToBoolBP_isReadK`), and links to `ajtai05_boolean_bp_headline` and
     `regularRes_duality_and_embeddings` (`bridge_ajtai05_and_regularRes_robp`).
   - Connects to all four Peano-free complexity and bounded-arithmetic barriers
     (`bridge_four_peano_free_barriers`).
3. **Master Unconditional Atlas (`Section 3`, `thathachar98_readk_hierarchy_unconditional_atlas`):**
   - Unites Lemma 4 (`2^{2k}` variance denominator), Lemma 5, hash-mixing & Mod-3 orthogonal cap
     bounds, Theorems 1, 2, and 16, and all cross-trunk bridges with **zero** Peano-consistency
     hypothesis.
4. **Single Isolated `Peano`-Consistency Capstone (`Section 4`,
   `thathachar98_grand_barrier_peano_capstone`):**
   - Sole declaration across this five-module formalization assuming
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.Thathachar98ReadKHierarchySeparationAtlas

open PNP.Thathachar98
open PNP.Ajtai05BooleanBPCore

/-! ## Section 1: Strict Syntactic Read-`k` Hierarchy Separations (Theorems 1, 2, 16) -/

private theorem poly_lt_exp_side (k c d D : Nat) (hD : 1 ≤ D) :
    ∃ s₀ : Nat, ∀ s : Nat, s₀ ≤ s → c * (2 * s ^ (k + 1)) ^ d + c < 2 ^ (s / D) := by
  let A := (k + 1) * d + 1
  let C := c * (2 ^ d + 1)
  let E := C + (2 * D) ^ A + A
  let m₀ := 8 * (E + 1) ^ 2 + 2
  refine ⟨max 1 (D * m₀), fun s hs => ?_⟩
  have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hs
  have hmBig : m₀ ≤ s / D :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by
      have := le_trans (le_max_right 1 (D * m₀)) hs; rw [Nat.mul_comm]; exact this)
  let m := s / D
  have hm2 : 2 ≤ m := le_trans (Nat.le_add_left 2 _) hmBig
  have hm8 : 8 * (E + 1) ^ 2 ≤ m := le_trans (Nat.le_add_right _ 2) hmBig
  have hsm : s ≤ 2 * D * m := by
    have hlt : s < m * D + D := Nat.lt_div_mul_add (by omega)
    have h1 : (m + 1) * D ≤ 2 * m * D := Nat.mul_le_mul_right D (by omega)
    have h2 : 2 * m * D = 2 * D * m := by rw [Nat.mul_assoc, Nat.mul_comm m D, ← Nat.mul_assoc]
    rw [Nat.succ_mul] at h1; omega
  have hPoly : c * (2 * s ^ (k + 1)) ^ d + c ≤ C * s ^ A := by
    have hSA : s ^ ((k + 1) * d) ≤ s ^ A := Nat.pow_le_pow_right hs1 (Nat.le_succ _)
    have h1 : c * (2 * s ^ (k + 1)) ^ d ≤ c * 2 ^ d * s ^ A := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_left (c * 2 ^ d) hSA
    have hCeq : C = c * 2 ^ d + c := by dsimp only [C]; rw [Nat.mul_add, Nat.mul_one]
    have hAdd : c * 2 ^ d * s ^ A + c ≤ C * s ^ A := by
      rw [hCeq, Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right c (Nat.one_le_pow A s hs1)) _
    exact le_trans (Nat.add_le_add_right h1 c) hAdd
  have hCpow : C ≤ m ^ C := le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left hm2 C)
  have hDpow : (2 * D) ^ A ≤ m ^ ((2 * D) ^ A) :=
    le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left hm2 ((2 * D) ^ A))
  calc c * (2 * s ^ (k + 1)) ^ d + c
      ≤ C * s ^ A := hPoly
    _ ≤ C * (2 * D * m) ^ A := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hsm A)
    _ = C * (2 * D) ^ A * m ^ A := by rw [Nat.mul_pow, ← Nat.mul_assoc]
    _ ≤ m ^ C * m ^ ((2 * D) ^ A) * m ^ A :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hCpow hDpow)
    _ = m ^ E := by rw [← Nat.pow_add, ← Nat.pow_add]
    _ ≤ 2 ^ (m / 2) := nat_pow_le_two_pow_half E m hm8
    _ < 2 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)

/-- **Theorem 2 (`BP_{k+1} \ NBP_k`, Thathachar 1998, `doi:10.1145/276698.276881`):**
For every `k ≥ 1`:
1. `HSP 3 k s hs` has an explicit linear-size deterministic syntactic read-`(k + 1)` branching
   program (`hspUpperBP`) of size `(k + 1) * s ^ (k + 1) * 9 + 2`;
2. Every syntactic read-`k` nondeterministic branching program computing `HSP 3 k s hs` has at
   least `2 ^ (s / hspExpDenom k)` vertices once `s ≥ th98MinS k`;
3. For every polynomial bound `c * n ^ d + c`, all sufficiently large `s` separate `BP_{k+1}`
   from `NBP_k` on `HSP 3 k s hs`. -/
theorem thathachar98_theorem2_bpk1_not_in_nbpk (k : Nat) (hk : 1 ≤ k) :
    (∀ (s : Nat) (hs : 0 < s),
      ∃ B : SyntacticBP (s ^ (k + 1)),
        B.IsReadK (k + 1) ∧ B.Computes (HSP 3 k s hs) ∧
        B.size = (k + 1) * s ^ (k + 1) * 9 + 2) ∧
    (∀ (s : Nat) (hs : 0 < s), th98MinS k ≤ s →
      ∀ P : SyntacticNBP (s ^ (k + 1)),
        P.IsReadK k → P.Computes (HSP 3 k s hs) →
        2 ^ (s / hspExpDenom k) ≤ P.size) ∧
    (∀ c d : Nat, ∃ s₀ : Nat, ∀ s : Nat, s₀ ≤ s →
      ∃ hs : 0 < s,
        (∃ B : SyntacticBP (s ^ (k + 1)),
          B.IsReadK (k + 1) ∧ B.Computes (HSP 3 k s hs) ∧
          B.size = (k + 1) * s ^ (k + 1) * 9 + 2) ∧
        (∀ P : SyntacticNBP (s ^ (k + 1)),
          P.IsReadK k → P.Computes (HSP 3 k s hs) →
          c * (s ^ (k + 1)) ^ d + c < P.size)) := by
  refine ⟨fun s hs => ⟨hspUpperBP 3 k s (by decide) hs, hspUpperBP_isReadK 3 k s (by decide) hs,
      hspUpperBP_computes 3 k s (by decide) hs,
      by rw [hspUpperBP_size 3 k s (by decide) hs]; omega⟩,
    fun s hs hsMin P hRK hComp => hsp_nbp_exp_lower_bound hk hsMin hs P hRK hComp,
    fun c d => ?_⟩
  have hDPos : 1 ≤ hspExpDenom k := by
    unfold hspExpDenom hspL0
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (pairDivisor_pos k)
  obtain ⟨s₁, hs₁⟩ := poly_lt_exp_side k c d (hspExpDenom k) hDPos
  refine ⟨max (max 1 (th98MinS k)) s₁, fun s hs => ?_⟩
  have hsPos : 0 < s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have hsMin : th98MinS k ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
  have hs1 : s₁ ≤ s := le_trans (le_max_right _ _) hs
  refine ⟨hsPos,
    ⟨hspUpperBP 3 k s (by decide) hsPos, hspUpperBP_isReadK 3 k s (by decide) hsPos,
      hspUpperBP_computes 3 k s (by decide) hsPos,
      by rw [hspUpperBP_size 3 k s (by decide) hsPos]; omega⟩,
    fun P hRK hComp => ?_⟩
  have hLB := hsp_nbp_exp_lower_bound hk hsMin hsPos P hRK hComp
  have hPoly : c * (s ^ (k + 1)) ^ d + c ≤ c * (2 * s ^ (k + 1)) ^ d + c := by
    have h2 : s ^ (k + 1) ≤ 2 * s ^ (k + 1) := Nat.le_mul_of_pos_left _ (by decide)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left c (Nat.pow_le_pow_left h2 d)) c
  exact lt_of_le_of_lt hPoly (lt_of_lt_of_le (hs₁ s hs1) hLB)

/-- **Theorem 1 (`BP_k ⊊ BP_{k+1}`, Thathachar 1998, `doi:10.1145/276698.276881`):**
For every `k ≥ 1`, syntactic read-`k` deterministic branching programs are strictly contained in
syntactic read-`(k + 1)` deterministic branching programs:
1. Every syntactic read-`k` `BP` is syntactic read-`(k + 1)`;
2. Every syntactic read-`k` `BP` computing `HSP 3 k s hs` satisfies
   `2 ^ (s / hspExpDenom k) ≤ B.size + 1` once `s ≥ th98MinS k`;
3. For every polynomial bound `c * n ^ d + c`, all sufficiently large `s` exhibit a linear-size
   `BP_{k+1}` computing `HSP 3 k s hs` while no `BP_k` of size `≤ c * n ^ d + c` computes it. -/
theorem thathachar98_theorem1_strict_bpk_hierarchy (k : Nat) (hk : 1 ≤ k) :
    (∀ {n : Nat} (B : SyntacticBP n), B.IsReadK k → B.IsReadK (k + 1)) ∧
    (∀ (s : Nat) (hs : 0 < s), th98MinS k ≤ s →
      ∀ B : SyntacticBP (s ^ (k + 1)),
        B.IsReadK k → B.Computes (HSP 3 k s hs) →
        2 ^ (s / hspExpDenom k) ≤ B.size + 1) ∧
    (∀ c d : Nat, ∃ s₀ : Nat, ∀ s : Nat, s₀ ≤ s →
      ∃ hs : 0 < s,
        (∃ B₁ : SyntacticBP (s ^ (k + 1)),
          B₁.IsReadK (k + 1) ∧ B₁.Computes (HSP 3 k s hs) ∧
          B₁.size = (k + 1) * s ^ (k + 1) * 9 + 2) ∧
        (∀ B₀ : SyntacticBP (s ^ (k + 1)),
          B₀.IsReadK k → B₀.Computes (HSP 3 k s hs) →
          c * (s ^ (k + 1)) ^ d + c < B₀.size)) := by
  have hDetToNBP : ∀ {n : Nat} (B : SyntacticBP n) {f : BoolInput n → Bool},
      B.IsReadK k → B.Computes f →
      B.toNBP.IsReadK k ∧ B.toNBP.Computes f ∧ B.toNBP.size = B.size + 1 := by
    intro n B f hRK hComp
    refine ⟨B.toNBP_isReadK hRK, fun x => ?_, rfl⟩
    rw [B.toNBP_eval_iff x, hComp x]
  have hT2 := thathachar98_theorem2_bpk1_not_in_nbpk k hk
  refine ⟨fun B hRK => hRK.mono (Nat.le_succ k), fun s hs hsMin B hRK hComp => ?_, fun c d => ?_⟩
  · obtain ⟨hNRK, hNComp, hNSize⟩ := hDetToNBP B hRK hComp
    rw [← hNSize]; exact hT2.2.1 s hs hsMin B.toNBP hNRK hNComp
  · obtain ⟨s₀, hs₀⟩ := hT2.2.2 (c + 1) d
    refine ⟨s₀, fun s hs => ?_⟩
    obtain ⟨hsPos, hUpper, hLower⟩ := hs₀ s hs
    refine ⟨hsPos, hUpper, fun B₀ hRK hComp => ?_⟩
    obtain ⟨hNRK, hNComp, hNSize⟩ := hDetToNBP B₀ hRK hComp
    have hGt := hLower B₀.toNBP hNRK hNComp; rw [hNSize] at hGt
    have : c * (s ^ (k + 1)) ^ d ≤ (c + 1) * (s ^ (k + 1)) ^ d :=
      Nat.mul_le_mul_right _ (Nat.le_succ c)
    omega

/-- **Theorem 16 (`BP_{k+1} \ BPBP_k^ε`, Thathachar 1998, `doi:10.1145/276698.276881`):**
For every `k ≥ 1` and two-sided error bound `0 ≤ ε < 1/2`:
1. `CHSP 3 k s hs` has an explicit linear-size deterministic syntactic read-`(k + 1)` branching
   program (`chspUpperBP`) of size `2 * ((k + 1) * s ^ (k + 1) * 9 + 2)`;
2. Every syntactic read-`k` bounded-error probabilistic branching program computing `CHSP 3 k s hs`
   with error `ε` has at least `2 ^ (s / chspExpDenom k)` vertices once `s ≥ chspMinS k ε`;
3. For every polynomial bound `c * n ^ d + c`, all sufficiently large `s` separate `BP_{k+1}`
   from `BPBP_k^ε` on `CHSP 3 k s hs`. -/
theorem thathachar98_theorem16_bpk1_not_in_bpbpk (k : Nat) (hk : 1 ≤ k) (ε : ℚ)
    (_hEps0 : 0 ≤ ε) (hEps : ε < 1 / 2) :
    (∀ (s : Nat) (hs : 0 < s),
      ∃ B : SyntacticBP (2 * s ^ (k + 1)),
        B.IsReadK (k + 1) ∧ B.Computes (CHSP 3 k s hs) ∧
        B.size = 2 * ((k + 1) * s ^ (k + 1) * 9 + 2)) ∧
    (∀ (s : Nat) (hs : 0 < s), chspMinS k ε ≤ s →
      ∀ P : SyntacticBPBP (2 * s ^ (k + 1)),
        P.IsReadK k → P.ComputesWithError (CHSP 3 k s hs) ε →
        2 ^ (s / chspExpDenom k) ≤ P.size) ∧
    (∀ c d : Nat, ∃ s₀ : Nat, ∀ s : Nat, s₀ ≤ s →
      ∃ hs : 0 < s,
        (∃ B : SyntacticBP (2 * s ^ (k + 1)),
          B.IsReadK (k + 1) ∧ B.Computes (CHSP 3 k s hs) ∧
          B.size = 2 * ((k + 1) * s ^ (k + 1) * 9 + 2)) ∧
        (∀ P : SyntacticBPBP (2 * s ^ (k + 1)),
          P.IsReadK k → P.ComputesWithError (CHSP 3 k s hs) ε →
          c * (2 * s ^ (k + 1)) ^ d + c < P.size)) := by
  refine ⟨fun s hs => ⟨chspUpperBP 3 k s (by decide) hs, chspUpperBP_isReadK 3 k s (by decide) hs,
      chspUpperBP_computes 3 k s (by decide) hs,
      by rw [chspUpperBP_size 3 k s (by decide) hs]; omega⟩,
    fun s hs hsMin P hRK hComp => chsp_bpbp_exp_lower_bound hk hEps hsMin hs P hRK hComp,
    fun c d => ?_⟩
  have hDPos : 1 ≤ chspExpDenom k := by
    unfold chspExpDenom chspL0
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (pairDivisor_pos k)
  obtain ⟨s₁, hs₁⟩ := poly_lt_exp_side k c d (chspExpDenom k) hDPos
  refine ⟨max (max 1 (chspMinS k ε)) s₁, fun s hs => ?_⟩
  have hsPos : 0 < s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have hsMin : chspMinS k ε ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
  have hs1 : s₁ ≤ s := le_trans (le_max_right _ _) hs
  refine ⟨hsPos,
    ⟨chspUpperBP 3 k s (by decide) hsPos, chspUpperBP_isReadK 3 k s (by decide) hsPos,
      chspUpperBP_computes 3 k s (by decide) hsPos,
      by rw [chspUpperBP_size 3 k s (by decide) hsPos]; omega⟩,
    fun P hRK hComp => lt_of_lt_of_le (hs₁ s hs1)
      (chsp_bpbp_exp_lower_bound hk hEps hsMin hsPos P hRK hComp)⟩

/-! ## Section 2: Cross-Trunk Branching Program and Peano-Free Barrier Bridges -/

private theorem stepFrom_succ_left {n S : Nat} (isSink : Fin S → Bool) (var : Fin S → Fin n)
    (next : Fin S → Bool → Fin S) (x : Input n) (s : Fin S) (t : Nat) :
    stepFrom isSink var next x s (t + 1) =
      stepFrom isSink var next x (if isSink s then s else next s (x (var s))) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change (let cur := stepFrom isSink var next x s (t + 1)
        if isSink cur then cur else next cur (x (var cur))) = _
      rw [ih]; rfl

private theorem stepFrom_of_isSink {n S : Nat} (isSink : Fin S → Bool) (var : Fin S → Fin n)
    (next : Fin S → Bool → Fin S) (x : Input n) {s : Fin S} (hs : isSink s = true) (t : Nat) :
    stepFrom isSink var next x s t = s := by
  induction t with | zero => rfl | succ t ih => simp only [stepFrom, ih, hs, ↓reduceIte]

private theorem stepFrom_eq_runSinkFrom {n : Nat} (B : SyntacticBP n) (x : BoolInput n) :
    ∀ (m : Nat) (u : Fin B.numVertices) (T : Nat),
      B.rank u ≤ m → B.rank u ≤ T →
      stepFrom B.isSink B.var B.next x u T = B.runSinkFrom x u := by
  intro m
  induction m with
  | zero =>
      intro u T hm _
      have hu : B.isSink u = true := by
        cases hs : B.isSink u with
        | true => rfl
        | false => have := B.rank_lt u false hs; omega
      rw [stepFrom_of_isSink B.isSink B.var B.next x hu T, SyntacticBP.runSinkFrom]; simp [hu]
  | succ m ih =>
      intro u T hm hT
      by_cases h : B.isSink u = false
      · have hlt := B.rank_lt u (x (B.var u)) h
        cases T with
        | zero => omega
        | succ T' =>
            rw [stepFrom_succ_left]; simp only [h, Bool.false_eq_true, ↓reduceIte]
            conv_rhs => rw [SyntacticBP.runSinkFrom]
            simp only [h, ↓reduceDIte]
            exact ih (B.next u (x (B.var u))) T' (by omega) (by omega)
      · have hu : B.isSink u = true := Bool.eq_true_of_not_eq_false h
        rw [stepFrom_of_isSink B.isSink B.var B.next x hu T, SyntacticBP.runSinkFrom]; simp [hu]

private theorem queryCount_eq_runTraceFrom {n : Nat} (B : SyntacticBP n) (x : BoolInput n)
    (v : Fin n) :
    ∀ (m : Nat) (u : Fin B.numVertices) (T : Nat),
      B.rank u ≤ m → B.rank u ≤ T →
      ((Finset.range T).filter fun t =>
        B.isSink (stepFrom B.isSink B.var B.next x u t) = false ∧
        B.var (stepFrom B.isSink B.var B.next x u t) = v).card =
        (detWalkVars (B.runTraceFrom x u)).count v := by
  have hSinkCase : ∀ (u : Fin B.numVertices) (T : Nat), B.isSink u = true →
      ((Finset.range T).filter fun t =>
        B.isSink (stepFrom B.isSink B.var B.next x u t) = false ∧
        B.var (stepFrom B.isSink B.var B.next x u t) = v).card =
        (detWalkVars (B.runTraceFrom x u)).count v := by
    intro u T hu
    have hEmpty : ((Finset.range T).filter fun t =>
        B.isSink (stepFrom B.isSink B.var B.next x u t) = false ∧
        B.var (stepFrom B.isSink B.var B.next x u t) = v) = ∅ := by
      ext t; simp [stepFrom_of_isSink B.isSink B.var B.next x hu t, hu]
    rw [hEmpty, Finset.card_empty, SyntacticBP.runTraceFrom]; simp [hu, detWalkVars]
  intro m
  induction m with
  | zero =>
      intro u T hm _
      refine hSinkCase u T ?_
      cases hs : B.isSink u with
      | true => rfl
      | false => have := B.rank_lt u false hs; omega
  | succ m ih =>
      intro u T hm hT
      by_cases h : B.isSink u = false
      · have hlt := B.rank_lt u (x (B.var u)) h
        cases T with
        | zero => omega
        | succ T' =>
            have hRange : Finset.range (T' + 1) = insert 0 ((Finset.range T').image Nat.succ) := by
              ext t; cases t <;> simp
            have hNotMem : 0 ∉ (Finset.range T').image Nat.succ := by simp
            have hShift : (((Finset.range T').image Nat.succ).filter fun t =>
                B.isSink (stepFrom B.isSink B.var B.next x u t) = false ∧
                B.var (stepFrom B.isSink B.var B.next x u t) = v).card =
                ((Finset.range T').filter fun t =>
                  B.isSink (stepFrom B.isSink B.var B.next x (B.next u (x (B.var u))) t) = false ∧
                  B.var (stepFrom B.isSink B.var B.next x (B.next u (x (B.var u))) t) = v).card := by
              rw [Finset.filter_image, Finset.card_image_of_injective _ Nat.succ_injective]
              congr 1; ext t
              simp only [Finset.mem_filter, Finset.mem_range, stepFrom_succ_left, h,
                Bool.false_eq_true, ↓reduceIte]
            have hRec := ih (B.next u (x (B.var u))) T' (by omega) (by omega)
            rw [hRange, Finset.filter_insert]
            conv_rhs => rw [SyntacticBP.runTraceFrom]
            simp only [h, ↓reduceDIte, detWalkVars, List.map_cons, List.count_cons]
            have h0eq : (B.isSink (stepFrom B.isSink B.var B.next x u 0) = false ∧
                B.var (stepFrom B.isSink B.var B.next x u 0) = v) ↔ B.var u = v := by
              simp [stepFrom, h]
            simp only [h0eq]
            by_cases hv : B.var u = v
            · have hNotF : 0 ∉ ((Finset.range T').image Nat.succ).filter fun t =>
                  B.isSink (stepFrom B.isSink B.var B.next x u t) = false ∧
                  B.var (stepFrom B.isSink B.var B.next x u t) = v := fun hm0 =>
                hNotMem (Finset.mem_filter.mp hm0).1
              simp only [hv, ↓reduceIte, beq_self_eq_true]
              rw [Finset.card_insert_of_notMem hNotF, hShift, hRec, detWalkVars, hv]
            · simp only [hv, ↓reduceIte, beq_iff_eq, Nat.add_zero]
              rw [hShift, hRec, detWalkVars]
      · exact hSinkCase u T (Bool.eq_true_of_not_eq_false h)

/-- Faithful embedding of a deterministic `SyntacticBP n` into `Ajtai05BooleanBPCore.BoolBP n`
with length bound `B.rank B.start`. -/
def syntacticBPToBoolBP {n : Nat} (B : SyntacticBP n) : BoolBP n where
  size := B.numVertices
  size_pos := Nat.lt_of_le_of_lt (Nat.zero_le B.start.val) B.start.isLt
  length := B.rank B.start
  start := B.start
  isSink := B.isSink
  var := B.var
  next := B.next
  out := B.out
  halts x := by
    rw [stepFrom_eq_runSinkFrom B x (B.rank B.start) B.start (B.rank B.start) le_rfl le_rfl]
    exact (B.runTraceFrom_spec x B.start).2.2.1

/-- `syntacticBPToBoolBP` preserves vertex count identically. -/
theorem syntacticBPToBoolBP_size {n : Nat} (B : SyntacticBP n) :
    (syntacticBPToBoolBP B).size = B.size := rfl

/-- `syntacticBPToBoolBP` preserves Boolean evaluation on every input `x`. -/
theorem syntacticBPToBoolBP_eval {n : Nat} (B : SyntacticBP n) (x : BoolInput n) :
    (syntacticBPToBoolBP B).eval x = B.eval x := by
  dsimp only [BoolBP.eval, BoolBP.stateAt, syntacticBPToBoolBP]
  rw [stepFrom_eq_runSinkFrom B x (B.rank B.start) B.start (B.rank B.start) le_rfl le_rfl]
  exact (B.runTraceFrom_spec x B.start).2.2.2.symm

/-- Every syntactic read-`k` `SyntacticBP` embeds as a semantic read-`k` `BoolBP`. -/
theorem syntacticBPToBoolBP_isReadK {n k : Nat} {B : SyntacticBP n} (hRK : B.IsReadK k) :
    (syntacticBPToBoolBP B).IsReadK k := by
  intro x v
  have hEq : ((Finset.range (syntacticBPToBoolBP B).length).filter fun t =>
      (syntacticBPToBoolBP B).isSink ((syntacticBPToBoolBP B).stateAt x t) = false ∧
      (syntacticBPToBoolBP B).var ((syntacticBPToBoolBP B).stateAt x t) = v).card =
      ((Finset.range (B.rank B.start)).filter fun t =>
        B.isSink (stepFrom B.isSink B.var B.next x B.start t) = false ∧
        B.var (stepFrom B.isSink B.var B.next x B.start t) = v).card := rfl
  rw [hEq, queryCount_eq_runTraceFrom B x v (B.rank B.start) B.start (B.rank B.start) le_rfl le_rfl]
  exact hRK B.start (B.runSinkFrom x B.start) (B.runTraceFrom x B.start)
    (B.runTraceFrom_spec x B.start).1 v

/-- **Bridge 1 — `Ajtai05` Boolean Branching Programs & `RegularRes = SearchROBP` Duality
(`bridge_ajtai05_and_regularRes_robp`):**
Combines the faithful `SyntacticBP ↪ BoolBP` embedding with Ajtai's Boolean branching program
time-space tradeoff (`ajtai05_boolean_bp_headline`) and the `TreeRes ≤_p RegularRes = SearchROBP
≤_p DAGRes` duality (`regularRes_duality_and_embeddings`). -/
theorem bridge_ajtai05_and_regularRes_robp :
    (∀ {n : Nat} (B : SyntacticBP n),
      (syntacticBPToBoolBP B).size = B.size ∧
      (∀ x : BoolInput n, (syntacticBPToBoolBP B).eval x = B.eval x) ∧
      (∀ k : Nat, B.IsReadK k → (syntacticBPToBoolBP B).IsReadK k)) ∧
    (type_of% PNP.BooleanBranchingProgramAjtai05Atlas.ajtai05_boolean_bp_headline) ∧
    (type_of% PNP.RegularResAndROBP.regularRes_duality_and_embeddings) :=
  ⟨fun B => ⟨syntacticBPToBoolBP_size B, syntacticBPToBoolBP_eval B,
      fun _ hRK => syntacticBPToBoolBP_isReadK hRK⟩,
   PNP.BooleanBranchingProgramAjtai05Atlas.ajtai05_boolean_bp_headline,
   PNP.RegularResAndROBP.regularRes_duality_and_embeddings⟩

/-- **Bridge 2 — All Four Peano-Free Complexity & Bounded-Arithmetic Barriers
(`bridge_four_peano_free_barriers`):**
Connects the syntactic read-`k` branching program hierarchy formalization to all four Peano-free
barrier trunks (`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`,
and `GrandBarrierSynthesis`). -/
theorem bridge_four_peano_free_barriers :
    (type_of% PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence) ∧
    (type_of% (fun {n : Nat} =>
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1 (n := n))) ∧
    (type_of% PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence,
   fun {n} =>
     PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1 (n := n),
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

/-! ## Section 3: Master Peano-Free Unconditional Read-`k` Hierarchy Atlas -/

/-- **Master Peano-Free Syntactic Read-`k` Branching Program Hierarchy Atlas
(`thathachar98_readk_hierarchy_unconditional_atlas`):**
Unites Lemma 4 (`2^{2k}` variance-denominator segment coloring), Lemma 5 (AM-GM pseudo-rectangle
decompositions), pairwise-uniform hash mixing, Hoeffding box balance, exact `GF(3)` Fourier cap
and discrepancy bounds, greedy identity-pair extraction, Theorems 1 (`BP_k ⊊ BP_{k+1}`), 2
(`BP_{k+1} \ NBP_k`), and 16 (`BP_{k+1} \ BPBP_k^ε`), the `Ajtai05`/`RegularResAndROBP` bridge,
and all four Peano-free barriers into one unconditional theorem **without** any Peano-consistency
hypothesis. -/
theorem thathachar98_readk_hierarchy_unconditional_atlas :
    (type_of% @lemma4_segment_coloring) ∧
    (type_of% @lemma4_family_coloring) ∧
    (type_of% @lemma5_nbp_pseudo_rectangle_cover) ∧
    (type_of% @lemma5_family_bp_partition) ∧
    (type_of% @almost_universal_mixing_variance) ∧
    (type_of% @exists_box_balanced_partition) ∧
    (type_of% @zmod3_orthogonal_cap_bound) ∧
    (type_of% @chsp_box_fourier_bound) ∧
    (type_of% @exists_identity_pair_system) ∧
    (type_of% thathachar98_theorem1_strict_bpk_hierarchy) ∧
    (type_of% thathachar98_theorem2_bpk1_not_in_nbpk) ∧
    (type_of% thathachar98_theorem16_bpk1_not_in_bpbpk) ∧
    (type_of% bridge_ajtai05_and_regularRes_robp) ∧
    (type_of% bridge_four_peano_free_barriers) :=
  ⟨@lemma4_segment_coloring,
   @lemma4_family_coloring,
   @lemma5_nbp_pseudo_rectangle_cover,
   @lemma5_family_bp_partition,
   @almost_universal_mixing_variance,
   @exists_box_balanced_partition,
   @zmod3_orthogonal_cap_bound,
   @chsp_box_fourier_bound,
   @exists_identity_pair_system,
   thathachar98_theorem1_strict_bpk_hierarchy,
   thathachar98_theorem2_bpk1_not_in_nbpk,
   thathachar98_theorem16_bpk1_not_in_bpbpk,
   bridge_ajtai05_and_regularRes_robp,
   bridge_four_peano_free_barriers⟩

/-! ## Section 4: Single Isolated `Peano`-Consistency Grand Barrier Capstone -/

/-- **Single Isolated `Peano`-Consistency Grand Barrier Capstone
(`thathachar98_grand_barrier_peano_capstone`):**
The **sole** declaration across this five-module formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
`thathachar98_readk_hierarchy_unconditional_atlas` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. Unrelativized `P vs NP`
remains open and is not claimed. -/
theorem thathachar98_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% thathachar98_readk_hierarchy_unconditional_atlas) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨thathachar98_readk_hierarchy_unconditional_atlas,
    ⟨hbar.1.1.1, hbar.1.1.2.2.2.2.2.2⟩⟩

end PNP.Thathachar98ReadKHierarchySeparationAtlas
