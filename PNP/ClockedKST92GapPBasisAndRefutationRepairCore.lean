/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KST92StabilizerTowerAndGapPCore
import PNP.KST92GAInSPPAndGIInLWPPCore
import PNP.KST92LownessForPPAndSharpnessTheorem
import PNP.GraphIsomorphismLowPPKST92Atlas
import PNP.HeytingFPBinaryBridge
import PNP.ClockedAlternationCore
import PNP.ClockedClassRefutationAndKernelCore
import PNP.OptimalProofSystems
import PNP.ClockedKST92GapPBasisBase

/-!
# Clocked KST92 `GapPBasis` Soundness Repair and Graph Isomorphism `PP`-Lowness

This module provides an additive clean-room repair of the unclocked `GapPBasis` abstraction
in `PNP.KST92StabilizerTowerAndGapPCore` and re-anchors the counting-complexity upper bounds and
oracle-lowness theorems of Köbler, Schöning, and Torán (*Comput. Complex.* 2(4):301–330, 1992,
`https://doi.org/10.1007/bf01200427`) onto physical polynomial-time clocked `BinaryMachine`
transducers (`PNP.HeytingFPBinaryBridge.BMPolyTimeFn`):

1. **Section 1 — Additive Refutation of Unclocked `GapPBasis` Collapse:**
   - Proves `kst92_poly_oracle_elim_vacuous_collapse` and `kst92_gapPBasis_universal_collapse`:
     the unclocked `GapPBasis.poly_oracle_elim` implication premise becomes identically false when
     instantiated with `N := SignedNTM.zero.toOracle`, `F := SignedNTM.one.add SignedNTM.one`
     (`F.gap [] = 2`), and `h := fun _ => 1`, collapsing `ℬ.PolySigned` to `∀ M, True` for every
     `ℬ : GapPBasis`, and collapsing `InDetP ℬ`, `InSPP ℬ`, `InLWPP ℬ`, `InPP ℬ`, and `InCEqP ℬ`
     to every language `Word → Prop`.
   - Proves `kst92_combinatorialGapPBasis_collapses_all`.

2. **Section 2 — `CorePolyTimeFn` Unary/Binary Arithmetic, Bounded Loops, & Tree Indexing:**
   - Develops `takeU`, `dropU`, `allFalseW`, `ltU`, `leU`, `unaryMaxW`, `halveW`, `unaryDivModU`,
     `unarySqrtW`, canonical LSB-first binary numbers `natToBin` / `trimBin` with `binAddW`,
     `binSubW`, `binLeW`, `binLtW`, `binMulW`, `binDivW`, and bounded-index loop combinator
     `forRange` (with `forAllRange` and `countRangeU`) in `CorePolyTimeFn` (`BMPolyTimeFn`),
     together with `nodeAtTree`.

3. **Section 3 — `ClockedGapPBasis`, Physical `bmClockedGapPBasis`, & Cantor Anti-Collapse:**
   - Defines `ClockedGapPBasis` requiring `PolyLen` computability of witness/query/target bounds,
     `BMPolyTimeFn` computability of `PolyTarget`, and constructive `elimOracleNTM` compilation.
   - Constructs `bmClockedGapPBasis : ClockedGapPBasis` backed by `BMPolyTimeFn` and proves
     Cantor diagonal anti-collapse (`kst92_bmClockedGapPBasis_not_collapse`,
     `kst92_bmClockedGapPBasis_target_not_collapse`, `kst92_bmClockedGapPBasis_oracle_not_collapse`).

4. **Section 4 — Clocked KST92 Lowness, `bmKSTGraphBasis`, & `PP^{GI} = PP`:**
   - Re-anchors `InGapP'`, `InDetP'`, `InSPP'`, `InLWPP'`, `InPP'`, `InCEqP'`, `InParityP'`, and
     their oracle counterparts over `ClockedGapPBasis`, proving `clocked_kst92_gapPOracle_scaled_in_gapP`,
     `clocked_kst92_SPP_low_for_GapP`, `clocked_kst92_LWPP_low_for_PP_and_CEqP`,
     `clocked_kst92_SPP_low_for_SPP_and_ParityP`, and `clocked_kst92_inDetP_subset_inPP`.
   - Constructs the physical `bmKSTGraphBasis : ClockedKSTGraphBasis bmClockedGapPBasis`, yielding
     genuine clocked `GA ∈ SPP`, `GI ∈ LWPP`, `PP^{GI} = PP`, `C=P^{GI} = C=P`, `SPP^{GA} = SPP`,
     `⊕P^{GA} = ⊕P`, and the `NP ≤_T^p GI` lowness barrier.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ClockedKST92GapPBasisAndRefutationRepairCore

open scoped BigOperators
open PNP.KST92
open PNP.HeytingRefutationLattice hiding Word bitsToNat bitsToNat_lt_two_pow
open PNP.HeytingFPBinaryBridge
open PNP.ClockedKST92GapPBasisBase hiding Word

/-- Binary word alias (`List Bool`) shared with `PNP.KST92` and `PNP.HeytingFPBinaryBridge`. -/
abbrev Word : Type := PNP.KST92.Word

/-! ## Section 1: Additive Refutation of Unclocked `GapPBasis.poly_oracle_elim` Collapse -/

section UnclockedGapPBasisRefutation

/-- **Refutation of Unclocked `GapPBasis.poly_oracle_elim` (`kst92_poly_oracle_elim_vacuous_collapse`):**
Whenever `ℬ.PolySigned (SignedNTM.one.add SignedNTM.one)` holds, taking `N := SignedNTM.zero.toOracle`,
`F := SignedNTM.one.add SignedNTM.one` (`F.gap [] = 2`), and `h := fun _ => 1` makes the
`poly_oracle_elim` implication premise vacuously false at `y = []`, proving `ℬ.PolySigned M` for
every `M : SignedNTM`. -/
theorem kst92_poly_oracle_elim_vacuous_collapse (ℬ : GapPBasis)
    (h2 : ℬ.PolySigned (SignedNTM.one.add SignedNTM.one)) :
    ∀ M : SignedNTM, ℬ.PolySigned M := by
  intro M
  refine ℬ.poly_oracle_elim SignedNTM.zero.toOracle (SignedNTM.one.add SignedNTM.one)
    (fun _ => 1) (ℬ.poly_toOracle ℬ.poly_zero) h2 ℬ.polyTarget_one M ?_
  intro x A hF
  have h0 := hF [] (by simp [SignedNTM.toOracle])
  have htwo : (SignedNTM.one.add SignedNTM.one).gap [] = 2 := by
    rw [SignedNTM.gap_add, SignedNTM.gap_one]
    decide
  rw [htwo] at h0
  cases hA : A [] <;> simp [hA] at h0

/-- **Universal Unconditional Collapse of Every `GapPBasis` (`kst92_gapPBasis_universal_collapse`):**
Because `ℬ.poly_add ℬ.poly_one ℬ.poly_one` always certifies `SignedNTM.one.add SignedNTM.one`,
every `ℬ : GapPBasis` collapses unconditionally to `∀ M : SignedNTM, ℬ.PolySigned M`. -/
theorem kst92_gapPBasis_universal_collapse (ℬ : GapPBasis) :
    ∀ M : SignedNTM, ℬ.PolySigned M :=
  kst92_poly_oracle_elim_vacuous_collapse ℬ (ℬ.poly_add ℬ.poly_one ℬ.poly_one)

/-- The canonical `combinatorialGapPBasis` collapses trivially to all `SignedNTM`s. -/
theorem kst92_combinatorialGapPBasis_collapses_all :
    ∀ M : SignedNTM, combinatorialGapPBasis.PolySigned M :=
  fun _ => trivial

/-- Every unclocked `GapPBasis` admits every arbitrary language `L : Word → Prop` inside `InDetP`,
`InSPP`, `InLWPP`, `InPP`, and `InCEqP`. -/
theorem kst92_unclocked_classes_collapse_all (ℬ : GapPBasis) (L : Word → Prop) :
    InDetP ℬ L ∧ InSPP ℬ L ∧ InLWPP ℬ L ∧ InPP ℬ L ∧ InCEqP ℬ L := by
  let M : SignedNTM :=
    { wLen := fun _ => 0
      wLen_poly := polyBound_const 0
      leaf := fun x _ => @ite LeafSign (L x) (Classical.propDecidable (L x)) .accept .neutral }
  have hM : ℬ.PolySigned M := kst92_gapPBasis_universal_collapse ℬ M
  have hGap : ∀ x : Word, (L x → M.gap x = 1) ∧ (¬ L x → M.gap x = 0) := by
    intro x
    have hg : M.gap x =
        (@ite LeafSign (L x) (Classical.propDecidable (L x)) .accept .neutral).toInt := by
      unfold SignedNTM.gap
      dsimp only [M]
      rw [Fintype.sum_eq_single (fun i : Fin 0 => Fin.elim0 i)
        (fun f hf => absurd (funext fun i => Fin.elim0 i) hf)]
    rw [hg]
    by_cases hx : L x
    · exact ⟨fun _ => by simp [hx, LeafSign.toInt], fun h => absurd hx h⟩
    · exact ⟨fun h => absurd h hx, fun _ => by simp [hx, LeafSign.toInt]⟩
  have hDet : InDetP ℬ L := ⟨M, hM, fun _ => rfl, hGap⟩
  have hSPP : InSPP ℬ L := inDetP_subset_inSPP hDet
  have hLWPP : InLWPP ℬ L := inSPP_subset_inLWPP hSPP
  have hPP : InPP ℬ L := inLWPP_subset_inPP hLWPP
  have hCEq : InCEqP ℬ L := inSPP_subset_inCEqP hSPP
  exact ⟨hDet, hSPP, hLWPP, hPP, hCEq⟩

end UnclockedGapPBasisRefutation

/-! ## Section 3: `ClockedGapPBasis`, Physical `bmClockedGapPBasis`, & Cantor Anti-Collapse -/

section ClockedGapPBasisAndPhysicalBM

/-- Clocked, `BinaryMachine`-groundable replacement for unclocked `GapPBasis`:
- every length bound (`wLen`, `qLen`, `mLen`, target bit-length `b`, `bH`, `wFMax`) must satisfy `PolyLen`;
- `PolyTarget` requires genuine polynomial-time computability of the target alongside a `PolyLen` bit bound;
- `poly_oracle_elim` directly certifies `elimOracleNTM` (eliminating the ungrounded `∀ x A', ...` premise). -/
structure ClockedGapPBasis where
  -- Predicate certifying polynomial-time unary-length computability of length functions `ℕ → ℕ`.
  PolyLen : (ℕ → ℕ) → Prop
  -- Predicate certifying polynomial-time computability of a `SignedNTM`'s leaf function.
  PolySigned : SignedNTM → Prop
  -- Predicate certifying polynomial-time computability of an `OracleSignedNTM`'s adaptive tree.
  PolyOracle : OracleSignedNTM → Prop
  -- Predicate certifying polynomial-time computability of a length-only `LWPP` target `h : ℕ → ℕ`.
  PolyTarget : (ℕ → ℕ) → Prop
  -- Every `PolyLen` function satisfies `PolyBound`.
  polyLen_bound : ∀ {p : ℕ → ℕ}, PolyLen p → PolyBound p
  -- Constants satisfy `PolyLen`.
  polyLen_const : ∀ c : ℕ, PolyLen (fun _ => c)
  -- The identity satisfies `PolyLen`.
  polyLen_id : PolyLen (fun n => n)
  -- Pointwise sums preserve `PolyLen`.
  polyLen_add : ∀ {p q : ℕ → ℕ}, PolyLen p → PolyLen q → PolyLen (fun n => p n + q n)
  -- Pointwise products preserve `PolyLen`.
  polyLen_mul : ∀ {p q : ℕ → ℕ}, PolyLen p → PolyLen q → PolyLen (fun n => p n * q n)
  -- Canonical polynomial budgets `c * (n + 1)^d` satisfy `PolyLen`.
  polyLen_budget : ∀ c d : ℕ, PolyLen (fun n => c * (n + 1) ^ d)
  -- Every `PolySigned` machine's `wLen` satisfies `PolyLen`.
  polySigned_wLen : ∀ {M : SignedNTM}, PolySigned M → PolyLen M.wLen
  -- Every `PolyOracle` machine's bounds satisfy `PolyLen`.
  polyOracle_bounds : ∀ {N : OracleSignedNTM}, PolyOracle N →
    PolyLen N.wLen ∧ PolyLen N.qLen ∧ PolyLen N.mLen
  -- Every `PolyTarget` has a `PolyLen` bit-length bound `h ℓ ≤ 2 ^ b ℓ`.
  polyTarget_bound : ∀ {h : ℕ → ℕ}, PolyTarget h →
    ∃ b : ℕ → ℕ, PolyLen b ∧ ∀ ℓ : ℕ, h ℓ ≤ 2 ^ b ℓ
  -- Constant `0` signed machine is in `PolySigned`.
  poly_zero : PolySigned SignedNTM.zero
  -- Constant `1` signed machine is in `PolySigned`.
  poly_one : PolySigned SignedNTM.one
  -- Constant target `1` is in `PolyTarget`.
  polyTarget_one : PolyTarget (fun _ => 1)
  -- Pointwise target products preserve `PolyTarget`.
  polyTarget_mul : ∀ {h₁ h₂ : ℕ → ℕ}, PolyTarget h₁ → PolyTarget h₂ →
    PolyTarget (fun ℓ => h₁ ℓ * h₂ ℓ)
  -- Cumulative target power `n ↦ (∏_{ℓ ≤ m(n)} h ℓ) ^ q(n)` preserves `PolyTarget`.
  polyTarget_uniform_pow : ∀ {h m q : ℕ → ℕ}, PolyTarget h → PolyLen m → PolyLen q →
    PolyTarget (fun n => (∏ ℓ ∈ Finset.range (m n + 1), h ℓ) ^ q n)
  -- Closure of `PolySigned` under negation.
  poly_neg : ∀ {M : SignedNTM}, PolySigned M → PolySigned M.neg
  -- Closure of `PolySigned` under addition.
  poly_add : ∀ {M₁ M₂ : SignedNTM}, PolySigned M₁ → PolySigned M₂ → PolySigned (M₁.add M₂)
  -- Closure of `PolySigned` under multiplication.
  poly_mul : ∀ {M₁ M₂ : SignedNTM}, PolySigned M₁ → PolySigned M₂ → PolySigned (M₁.mul M₂)
  -- Embedding of oracle-free machines into zero-query oracle machines.
  poly_toOracle : ∀ {M : SignedNTM}, PolySigned M → PolyOracle M.toOracle
  -- Any `PolyTarget h` can be realized as a length-only `GapP` machine.
  polyTarget_inGapP : ∀ {h : ℕ → ℕ}, PolyTarget h →
    ∃ M : SignedNTM, PolySigned M ∧ ∀ x : Word, M.gap x = (h x.length : ℤ)
  -- Direct constructive compilation of `elimOracleNTM N F h bH wFMax` into `PolySigned`.
  poly_oracle_elim : ∀ (N : OracleSignedNTM) (F : SignedNTM) (h bH wFMax : ℕ → ℕ)
    (hbH : PolyBound bH) (hwFMax : PolyBound wFMax),
    PolyOracle N → PolySigned F → PolyTarget h → PolyLen bH → PolyLen wFMax →
    (∀ n, uniformTarget h (N.mLen n) ≤ 2 ^ bH n) →
    (∀ n, ∀ y : Word, y.length ≤ N.mLen n → F.wLen y.length ≤ wFMax n) →
    PolySigned (elimOracleNTM N F h bH wFMax hbH hwFMax)

/-- Concrete `BinaryMachine`-backed `PolyLen` predicate. -/
def bmPolyLen (p : ℕ → ℕ) : Prop :=
  PolyBound p ∧ CorePolyTimeFn (fun u => List.replicate (p u.length) true)

private theorem polyBound_budget (c d : ℕ) : PolyBound (fun n => c * (n + 1) ^ d) := by
  refine ⟨c * 2 ^ d, d, fun n => ?_⟩
  have h1 : n + 1 ≤ 2 * max n 1 := by omega
  have hpow : (n + 1) ^ d ≤ (2 * max n 1) ^ d := Nat.pow_le_pow_left h1 d
  have hmax : (max n 1) ^ d ≤ n ^ d + 1 := by
    by_cases hn : n ≤ 1
    · have : max n 1 = 1 := max_eq_right hn
      rw [this, one_pow]
      omega
    · have : max n 1 = n := max_eq_left (by omega)
      rw [this]
      omega
  calc
    c * (n + 1) ^ d ≤ c * (2 * max n 1) ^ d := Nat.mul_le_mul_left c hpow
    _ = (c * 2 ^ d) * (max n 1) ^ d := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ (c * 2 ^ d) * (n ^ d + 1) := Nat.mul_le_mul_left _ hmax
    _ = (c * 2 ^ d) * n ^ d + c * 2 ^ d := by rw [Nat.mul_add, Nat.mul_one]

private theorem bmPolyLen_const (c : ℕ) : bmPolyLen (fun _ => c) :=
  ⟨polyBound_const c, core_const _⟩

private theorem bmPolyLen_id : bmPolyLen (fun n => n) :=
  ⟨polyBound_id, (core_tailW_of (core_polyBudget 1 1)).of_eq fun u => by simp⟩

private theorem bmPolyLen_add {p q : ℕ → ℕ} (hp : bmPolyLen p) (hq : bmPolyLen q) :
    bmPolyLen (fun n => p n + q n) :=
  ⟨polyBound_add hp.1 hq.1, (core_append hp.2 hq.2).of_eq fun u => by rw [List.replicate_add]⟩

private theorem bmPolyLen_mul {p q : ℕ → ℕ} (hp : bmPolyLen p) (hq : bmPolyLen q) :
    bmPolyLen (fun n => p n * q n) :=
  ⟨polyBound_mul hp.1 hq.1,
    (core_unaryLenMul hp.2 hq.2).of_eq fun u => by simp⟩

private theorem bmPolyLen_budget (c d : ℕ) : bmPolyLen (fun n => c * (n + 1) ^ d) :=
  ⟨polyBound_budget c d, core_polyBudget c d⟩

private theorem bmPolyLen_max {p q : ℕ → ℕ} (hp : bmPolyLen p) (hq : bmPolyLen q) :
    bmPolyLen (fun n => max (p n) (q n)) :=
  ⟨polyBound_max hp.1 hq.1,
    (core_comp2 core_unaryMaxW hp.2 hq.2).of_eq fun u => by
      unfold unaryMaxW
      dsimp only
      rw [dropU_eq_drop]
      cases Nat.le_total (p u.length) (q u.length) with
      | inl hle =>
          rw [max_eq_right hle, List.length_replicate, List.drop_replicate, ← List.replicate_add]
          congr 1; omega
      | inr hle =>
          rw [max_eq_left hle, List.length_replicate,
            List.drop_eq_nil_iff.mpr (by simp [hle]), List.append_nil]⟩

private theorem polyLen_comp_envelope {p m : ℕ → ℕ} (hp : PolyBound p) (hm : PolyBound m) :
    ∃ r : ℕ → ℕ, bmPolyLen r ∧ ∀ n ℓ : ℕ, ℓ ≤ m n → p ℓ ≤ r n := by
  obtain ⟨r₀, ⟨c, d, hcr⟩, _, hrm⟩ := polyBound_comp_envelope hp hm
  refine ⟨fun n => c * (n + 1) ^ d + c,
    bmPolyLen_add (bmPolyLen_budget c d) (bmPolyLen_const c), fun n ℓ hℓ => ?_⟩
  calc
    p ℓ ≤ r₀ n := hrm n ℓ hℓ
    _ ≤ c * n ^ d + c := hcr n
    _ ≤ c * (n + 1) ^ d + c :=
      Nat.add_le_add_right (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.le_succ n) d)) c

/-- Concrete `BinaryMachine`-backed `PolySigned` predicate. -/
def bmPolySigned (M : SignedNTM) : Prop :=
  bmPolyLen M.wLen ∧
    BMPolyTimeFn (fun z => encSign (M.leaf (fstWord z) ((sndWord z).take (M.wLen (fstWord z).length))))

/-- Concrete `BinaryMachine`-backed `PolyOracle` predicate. -/
def bmPolyOracle (N : OracleSignedNTM) : Prop :=
  bmPolyLen N.wLen ∧ bmPolyLen N.qLen ∧ bmPolyLen N.mLen ∧
    BMPolyTimeFn (fun z =>
      nodeAtTree (N.tree (fstWord z) ((fstWord (sndWord z)).take (N.wLen (fstWord z).length)))
        (sndWord (sndWord z)))

/-- Concrete `BinaryMachine`-backed `PolyTarget` predicate. -/
def bmPolyTarget (h : ℕ → ℕ) : Prop :=
  ∃ b : ℕ → ℕ, bmPolyLen b ∧ (∀ ℓ : ℕ, h ℓ ≤ 2 ^ b ℓ) ∧
    BMPolyTimeFn (fun u => natToBin (h u.length))

private theorem bmPolyLen_pow_bound {p : ℕ → ℕ} (hp : PolyBound p) :
    ∃ c k : ℕ, ∀ u : Word, p u.length + 1 ≤ c * (u.length + 1) ^ k := by
  rcases hp with ⟨c, k, hc⟩
  refine ⟨2 * c + 1, k, fun u => ?_⟩
  have h2 : u.length ^ k ≤ (u.length + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ _) _
  have h3 : 0 < (u.length + 1) ^ k := Nat.pow_pos (Nat.succ_pos _)
  have h1 : p u.length + 1 ≤ c * u.length ^ k + (c + 1) := by have := hc u.length; omega
  calc
    p u.length + 1 ≤ c * u.length ^ k + (c + 1) := h1
    _ ≤ c * (u.length + 1) ^ k + (c + 1) * (u.length + 1) ^ k :=
      Nat.add_le_add (Nat.mul_le_mul_left c h2) (Nat.le_mul_of_pos_right (c + 1) h3)
    _ = (2 * c + 1) * (u.length + 1) ^ k := by ring

private theorem forRange_natToBin_prod (n : ℕ) (f : Word → ℕ) :
    forRange n (natToBin 1) (fun idx st => trimBin (binMulW st (natToBin (f idx)))) =
      natToBin (∏ k ∈ Finset.range n, f (List.replicate k true)) := by
  have hinv : ∀ (r k : ℕ) (acc : Word),
      acc = natToBin (∏ j ∈ Finset.range k, f (List.replicate j true)) →
      forRangeAux r k acc (fun idx st => trimBin (binMulW st (natToBin (f idx)))) =
        natToBin (∏ j ∈ Finset.range (k + r), f (List.replicate j true)) := by
    intro r; induction r with
    | zero => intro k acc hacc; simpa [forRangeAux] using hacc
    | succ r ih =>
        intro k acc hacc; subst hacc; dsimp only [forRangeAux]
        have hstep : trimBin (binMulW (natToBin (∏ j ∈ Finset.range k, f (List.replicate j true)))
            (natToBin (f (List.replicate k true)))) =
            natToBin (∏ j ∈ Finset.range (k + 1), f (List.replicate j true)) := by
          rw [binMulW_eq, bitsToNat_natToBin, bitsToNat_natToBin, trimBin_eq_natToBin,
            bitsToNat_natToBin, Finset.prod_range_succ]
        rw [ih (k + 1) _ hstep, show (k + 1) + r = k + (r + 1) by omega]
  unfold forRange; simpa [Nat.zero_add] using hinv n 0 (natToBin 1) (by simp)

private theorem core_uniformTargetBin {h m : ℕ → ℕ} (hh : bmPolyTarget h) (hm : bmPolyLen m) :
    CorePolyTimeFn (fun u => natToBin (uniformTarget h (m u.length))) := by
  rcases hh with ⟨b, hbLen, hbBound, hhBM⟩
  have hhCore := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hhBM
  obtain ⟨r, hrLen, hrBound⟩ := polyLen_comp_envelope hbLen.1 hm.1
  let bH : ℕ → ℕ := fun n => (m n + 1) * r n
  have hPartBound : ∀ (n k : ℕ), k ≤ m n + 1 → (∏ ℓ ∈ Finset.range k, h ℓ) ≤ 2 ^ bH n := fun n k hk => by
    calc ∏ ℓ ∈ Finset.range k, h ℓ
        ≤ ∏ _ℓ ∈ Finset.range k, 2 ^ r n := Finset.prod_le_prod fun ℓ hℓ =>
          le_trans (hbBound ℓ) (Nat.pow_le_pow_right (by omega)
            (hrBound n ℓ (Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.mem_range.mp hℓ) hk))))
      _ = 2 ^ (r n * k) := by simp [← pow_mul]
      _ ≤ 2 ^ bH n := Nat.pow_le_pow_right (by omega)
          (by dsimp only [bH]; rw [mul_comm (m n + 1) (r n)]; exact Nat.mul_le_mul_left (r n) hk)
  obtain ⟨cH, kH, hbH_le⟩ := bmPolyLen_pow_bound (bmPolyLen_mul (bmPolyLen_add hm (bmPolyLen_const 1)) hrLen).1
  have hm1Core : CorePolyTimeFn (fun u => List.replicate (m u.length + 1) true) :=
    (core_consBit_of hm.2 true).of_eq fun u => by simp [List.replicate_succ]
  have hloop := core_forRange hm1Core (core_const (natToBin 1))
    (body := fun _ idx st => trimBin (binMulW st (natToBin (h idx.length))))
    (core_comp core_trimBin
      (core_comp2 core_binMulW (core_snd_of core_snd) (core_comp hhCore (core_fst_of core_snd))))
    (fun u k st => k ≤ m u.length + 1 ∧ st = natToBin (∏ ℓ ∈ Finset.range k, h ℓ)) cH kH
    (fun _ => ⟨Nat.zero_le _, by simp⟩)
    (fun u k st ⟨_, hst⟩ hlt => by
      subst hst; refine ⟨by simpa using hlt, ?_⟩
      rw [binMulW_eq, bitsToNat_natToBin, bitsToNat_natToBin, List.length_replicate,
        trimBin_eq_natToBin, bitsToNat_natToBin, Finset.prod_range_succ])
    (fun u k st ⟨hk, hst⟩ _ => by
      subst hst; exact le_trans (natToBin_length_le_of_le_two_pow (hPartBound u.length k hk)) (hbH_le u))
  exact hloop.of_eq fun u => by
    simpa [uniformTarget] using forRange_natToBin_prod (m u.length + 1) (fun idx => h idx.length)

private theorem bmPolyTarget_uniform_pow {h m q : ℕ → ℕ}
    (hh : bmPolyTarget h) (hm : bmPolyLen m) (hq : bmPolyLen q) :
    bmPolyTarget (fun n => (∏ ℓ ∈ Finset.range (m n + 1), h ℓ) ^ q n) := by
  rcases hh with ⟨b, hbLen, hbBound, hhBM⟩
  obtain ⟨r, hrLen, hrBound⟩ := polyLen_comp_envelope hbLen.1 hm.1
  let bH : ℕ → ℕ := fun n => (m n + 1) * r n
  have hbHLen : bmPolyLen bH := bmPolyLen_mul (bmPolyLen_add hm (bmPolyLen_const 1)) hrLen
  let bS : ℕ → ℕ := fun n => q n * bH n
  have hProdBound : ∀ n : ℕ, uniformTarget h (m n) ≤ 2 ^ bH n := fun n => by
    unfold uniformTarget
    calc ∏ ℓ ∈ Finset.range (m n + 1), h ℓ
        ≤ ∏ _ℓ ∈ Finset.range (m n + 1), 2 ^ r n := Finset.prod_le_prod fun ℓ hℓ =>
          le_trans (hbBound ℓ) (Nat.pow_le_pow_right (by omega)
            (hrBound n ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))))
      _ = 2 ^ bH n := by simp [← pow_mul, mul_comm, bH]
  have hPowBound : ∀ n : ℕ, (∏ ℓ ∈ Finset.range (m n + 1), h ℓ) ^ q n ≤ 2 ^ bS n := fun n => by
    calc (∏ ℓ ∈ Finset.range (m n + 1), h ℓ) ^ q n
        ≤ (2 ^ bH n) ^ q n := Nat.pow_le_pow_left (hProdBound n) (q n)
      _ = 2 ^ bS n := by rw [← pow_mul, mul_comm]
  have hBaseBin := core_uniformTargetBin ⟨b, hbLen, hbBound, hhBM⟩ hm
  obtain ⟨cS, kS, hbS_le⟩ := bmPolyLen_pow_bound (bmPolyLen_mul hq hbHLen).1
  have hloop := core_forRange hq.2 (core_const (natToBin 1))
    (body := fun u _ st => trimBin (binMulW st (natToBin (uniformTarget h (m u.length)))))
    (core_comp core_trimBin (core_comp2 core_binMulW (core_snd_of core_snd) (core_comp hBaseBin core_fst)))
    (fun u k st => k ≤ q u.length ∧ st = natToBin ((uniformTarget h (m u.length)) ^ k)) cS kS
    (fun _ => ⟨Nat.zero_le _, by simp⟩)
    (fun u k st ⟨_, hst⟩ hlt => by
      subst hst; refine ⟨by simpa using hlt, ?_⟩
      rw [binMulW_eq, bitsToNat_natToBin, bitsToNat_natToBin, trimBin_eq_natToBin, bitsToNat_natToBin, pow_succ])
    (fun u k st ⟨hk, hst⟩ _ => by
      subst hst
      have hlePow : (uniformTarget h (m u.length)) ^ k ≤ 2 ^ bS u.length := by
        calc (uniformTarget h (m u.length)) ^ k
            ≤ (2 ^ bH u.length) ^ k := Nat.pow_le_pow_left (hProdBound u.length) k
          _ = 2 ^ (bH u.length * k) := by rw [← pow_mul]
          _ ≤ 2 ^ bS u.length := Nat.pow_le_pow_right (by omega)
              (by dsimp only [bS]; rw [mul_comm (q u.length) (bH u.length)]; exact Nat.mul_le_mul_left _ hk)
      exact le_trans (natToBin_length_le_of_le_two_pow hlePow) (hbS_le u))
  have hPowCore : CorePolyTimeFn (fun u => natToBin ((∏ ℓ ∈ Finset.range (m u.length + 1), h ℓ) ^ q u.length)) :=
    hloop.of_eq fun u => by
      simpa [uniformTarget, Finset.prod_const, Finset.card_range] using
        forRange_natToBin_prod (q u.length) (fun _ => uniformTarget h (m u.length))
  exact ⟨bS, bmPolyLen_mul hq hbHLen, fun ℓ => by simpa [uniformTarget] using hPowBound ℓ,
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp hPowCore⟩

private theorem bmPolyTarget_one : bmPolyTarget (fun _ => 1) :=
  ⟨fun _ => 0, bmPolyLen_const 0, fun _ => by simp,
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const (natToBin 1))⟩

private theorem bmPolyTarget_mul {h₁ h₂ : ℕ → ℕ}
    (hh₁ : bmPolyTarget h₁) (hh₂ : bmPolyTarget h₂) :
    bmPolyTarget (fun ℓ => h₁ ℓ * h₂ ℓ) := by
  rcases hh₁ with ⟨b₁, hb₁, hle₁, hm₁⟩
  rcases hh₂ with ⟨b₂, hb₂, hle₂, hm₂⟩
  have hc₁ := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hm₁
  have hc₂ := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hm₂
  have hmul : CorePolyTimeFn (fun u => natToBin (h₁ u.length * h₂ u.length)) :=
    (core_comp core_trimBin (core_comp2 core_binMulW hc₁ hc₂)).of_eq fun u => by
      rw [binMulW_eq, bitsToNat_natToBin, bitsToNat_natToBin, trimBin_eq_natToBin, bitsToNat_natToBin]
  refine ⟨fun ℓ => b₁ ℓ + b₂ ℓ, bmPolyLen_add hb₁ hb₂, fun ℓ => ?_,
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp hmul⟩
  rw [pow_add]
  exact Nat.mul_le_mul (hle₁ ℓ) (hle₂ ℓ)

private theorem bmPolyTarget_inGapP {h : ℕ → ℕ} (hh : bmPolyTarget h) :
    ∃ M : SignedNTM, bmPolySigned M ∧ ∀ x : Word, M.gap x = (h x.length : ℤ) := by
  rcases hh with ⟨b, hbLen, hbBound, hhBM⟩
  have hhCore := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hhBM
  let M := SignedNTM.natScalar (fun x => h x.length) b hbLen.1
  have hwTake : CorePolyTimeFn (fun z => (sndWord z).take (b (fstWord z).length)) :=
    (core_comp2 core_takeU (core_comp hbLen.2 core_fst) core_snd).of_eq fun z => by
      rw [takeU_eq_take, List.length_replicate]
  have hltCore : CorePolyTimeFn (fun z =>
      [binLtW (trimBin ((sndWord z).take (b (fstWord z).length)))
        (natToBin (h (fstWord z).length))]) :=
    core_comp2_bool core_binLtW (core_comp core_trimBin hwTake) (core_comp hhCore core_fst)
  have hleafCore : CorePolyTimeFn (fun z =>
      encSign (M.leaf (fstWord z) ((sndWord z).take (M.wLen (fstWord z).length)))) :=
    (core_iteBool hltCore (core_const (encSign .accept)) (core_const (encSign .neutral))).of_eq
      fun z => by
        dsimp only [M, SignedNTM.natScalar]
        rw [binLtW_eq_decide, trimBin_eq_natToBin, bitsToNat_natToBin, bitsToNat_natToBin]
        by_cases hlt : bitsToNat ((sndWord z).take (b (fstWord z).length)) < h (fstWord z).length <;>
          simp [hlt]
  exact ⟨M, ⟨hbLen, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hleafCore⟩,
    fun x => SignedNTM.gap_natScalar (fun x => h x.length) b hbLen.1 x (hbBound x.length)⟩

private theorem bmPolySigned_zero : bmPolySigned SignedNTM.zero :=
  ⟨bmPolyLen_const 0, (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const (encSign .neutral))⟩

private theorem bmPolySigned_one : bmPolySigned SignedNTM.one :=
  ⟨bmPolyLen_const 0, (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const (encSign .accept))⟩

private theorem bmPolySigned_neg {M : SignedNTM} (hM : bmPolySigned M) :
    bmPolySigned M.neg := by
  have hCore := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hM.2
  refine ⟨hM.1, (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    ((core_comp core_signNegW hCore).of_eq fun z => by simp [SignedNTM.neg])⟩

private theorem addLeaf_ite_eq (M₁ M₂ : SignedNTM) (x w : Word) :
    (if w.isEmpty then encSign .neutral
      else if w.take 1 == [true] then
        if allFalse (w.tail.drop (M₂.wLen x.length)) then
          encSign (M₂.leaf x (w.tail.take (M₂.wLen x.length)))
        else encSign .neutral
      else
        if allFalse (w.tail.drop (M₁.wLen x.length)) then
          encSign (M₁.leaf x (w.tail.take (M₁.wLen x.length)))
        else encSign .neutral) =
      encSign (match w with
        | false :: rest =>
            if allFalse (rest.drop (M₁.wLen x.length)) then M₁.leaf x (rest.take (M₁.wLen x.length))
            else .neutral
        | true :: rest =>
            if allFalse (rest.drop (M₂.wLen x.length)) then M₂.leaf x (rest.take (M₂.wLen x.length))
            else .neutral
        | [] => .neutral) := by
  cases w with
  | nil => rfl
  | cons b rs =>
      cases b
      · by_cases ha : allFalse (rs.drop (M₁.wLen x.length)) = true <;>
          simp [List.isEmpty, ha]
      · by_cases ha : allFalse (rs.drop (M₂.wLen x.length)) = true <;>
          simp [List.isEmpty, ha]

private theorem bmPolySigned_add {M₁ M₂ : SignedNTM}
    (h1 : bmPolySigned M₁) (h2 : bmPolySigned M₂) : bmPolySigned (M₁.add M₂) := by
  have hc1 := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr h1.2
  have hc2 := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr h2.2
  have hwMax := bmPolyLen_max h1.1 h2.1
  have hwAdd := bmPolyLen_add hwMax (bmPolyLen_const 1)
  have hww : CorePolyTimeFn (fun z => (sndWord z).take ((M₁.add M₂).wLen (fstWord z).length)) :=
    (core_comp2 core_takeU (core_comp hwAdd.2 core_fst) core_snd).of_eq fun z => by
      rw [takeU_eq_take, List.length_replicate]; rfl
  have hrest : CorePolyTimeFn (fun z => ((sndWord z).take ((M₁.add M₂).wLen (fstWord z).length)).tail) :=
    core_tailW_of hww
  let hpad1 := core_comp core_allFalse_kst (core_comp2 core_dropU (core_comp h1.1.2 core_fst) hrest)
  let hpad2 := core_comp core_allFalse_kst (core_comp2 core_dropU (core_comp h2.1.2 core_fst) hrest)
  let hb1 := core_iteBool hpad1 (core_comp hc1 (core_pair core_fst hrest)) (core_const (encSign .neutral))
  let hb2 := core_iteBool hpad2 (core_comp hc2 (core_pair core_fst hrest)) (core_const (encSign .neutral))
  let hhead := core_eq (core_comp2 core_takeU (core_const [true]) hww) (core_const [true])
  have hleaf : CorePolyTimeFn (fun z =>
      encSign ((M₁.add M₂).leaf (fstWord z)
        ((sndWord z).take ((M₁.add M₂).wLen (fstWord z).length)))) :=
    (core_iteBool (core_isNil_of hww) (core_const (encSign .neutral))
      (core_iteBool hhead hb2 hb1)).of_eq fun z => by
      simp only [dropU_eq_drop, takeU_eq_take, List.length_replicate,
        List.length_singleton, fstWord_pairWord, sndWord_pairWord]
      exact addLeaf_ite_eq M₁ M₂ (fstWord z)
        ((sndWord z).take ((M₁.add M₂).wLen (fstWord z).length))
  exact ⟨hwAdd, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hleaf⟩

private theorem bmPolySigned_mul {M₁ M₂ : SignedNTM}
    (h1 : bmPolySigned M₁) (h2 : bmPolySigned M₂) : bmPolySigned (M₁.mul M₂) := by
  have hc1 := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr h1.2
  have hc2 := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr h2.2
  have hwMul := bmPolyLen_add h1.1 h2.1
  have hww : CorePolyTimeFn (fun z => (sndWord z).take ((M₁.mul M₂).wLen (fstWord z).length)) :=
    (core_comp2 core_takeU (core_comp hwMul.2 core_fst) core_snd).of_eq fun z => by
      rw [takeU_eq_take, List.length_replicate]; rfl
  have hdrop : CorePolyTimeFn (fun z =>
      ((sndWord z).take ((M₁.mul M₂).wLen (fstWord z).length)).drop (M₁.wLen (fstWord z).length)) :=
    (core_comp2 core_dropU (core_comp h1.1.2 core_fst) hww).of_eq fun z => by
      rw [dropU_eq_drop, List.length_replicate]
  have hleaf : CorePolyTimeFn (fun z =>
      encSign ((M₁.mul M₂).leaf (fstWord z)
        ((sndWord z).take ((M₁.mul M₂).wLen (fstWord z).length)))) :=
    (core_comp2 core_signMulW
      (core_comp hc1 (core_pair core_fst hww))
      (core_comp hc2 (core_pair core_fst hdrop))).of_eq fun z => by
      dsimp only [SignedNTM.mul]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord, signMulW_encSign]
      have hlen1 : (((sndWord z).take (M₁.wLen (fstWord z).length + M₂.wLen (fstWord z).length)).take
          (M₁.wLen (fstWord z).length)) =
          ((sndWord z).take (M₁.wLen (fstWord z).length)) := by
        rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
      have hlen2 : (((sndWord z).take (M₁.wLen (fstWord z).length + M₂.wLen (fstWord z).length)).drop
          (M₁.wLen (fstWord z).length)).length ≤ M₂.wLen (fstWord z).length := by
        rw [List.length_drop, List.length_take]
        have := Nat.min_le_right (sndWord z).length
          (M₁.wLen (fstWord z).length + M₂.wLen (fstWord z).length)
        omega
      rw [hlen1, List.take_of_length_le hlen2]
  exact ⟨hwMul, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hleaf⟩

private theorem bmPolySigned_toOracle {M : SignedNTM} (hM : bmPolySigned M) :
    bmPolyOracle M.toOracle := by
  have hc := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hM.2
  have hnode : CorePolyTimeFn (fun z =>
      nodeAtTree (M.toOracle.tree (fstWord z)
          ((fstWord (sndWord z)).take (M.toOracle.wLen (fstWord z).length)))
        (sndWord (sndWord z))) :=
    (core_consBit_of (core_comp hc (core_pair core_fst (core_fst_of core_snd))) true).of_eq fun z => by
      simp [SignedNTM.toOracle, nodeAtTree]
  exact ⟨hM.1, bmPolyLen_const 0, bmPolyLen_const 0, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hnode⟩

private theorem leafSign_mul_assoc (a b c : LeafSign) : (a.mul b).mul c = a.mul (b.mul c) := by
  cases a <;> cases b <;> cases c <;> rfl

@[simp] private theorem leafSign_mul_neutral (a : LeafSign) : a.mul .neutral = .neutral := by
  cases a <;> rfl

@[simp] private theorem leafSign_accept_mul (a : LeafSign) : LeafSign.accept.mul a = a := rfl

@[simp] private theorem leafSign_neutral_mul (a : LeafSign) : LeafSign.neutral.mul a = .neutral := by
  cases a <;> rfl

@[simp] private theorem leafSign_mul_accept (a : LeafSign) : a.mul .accept = a := by
  cases a <;> rfl

private theorem signMulW_length (a b : Word) : (signMulW a b).length = 2 := by
  unfold signMulW
  cases (decSign a).mul (decSign b) <;> rfl

private def elimLeafOut (Hbin wFMaxU accSign pfx wStep wRest : Word) : Word :=
  if leU [true, true] wStep then
    if getBitW wStep [] == [true] then pairWord [false, false] (pairWord pfx wRest)
    else if getBitW wStep [true] == [true] then pairWord [false, false] (pairWord pfx wRest)
    else
      let rest := dropU [true, true] wStep
      if allFalse (takeU wFMaxU rest) then
        if binLtW (trimBin (dropU wFMaxU rest)) Hbin then pairWord accSign (pairWord pfx wRest)
        else pairWord [false, false] (pairWord pfx wRest)
      else pairWord [false, false] (pairWord pfx wRest)
  else pairWord [false, false] (pairWord pfx wRest)

private theorem elimLeafOut_length (Hbin wFMaxU accSign pfx wStep wRest : Word)
    (hsL : accSign.length = 2) :
    ∃ s : Word, elimLeafOut Hbin wFMaxU accSign pfx wStep wRest = pairWord s (pairWord pfx wRest) ∧
      s.length = 2 := by
  simp only [elimLeafOut]
  split_ifs <;> exact ⟨_, rfl, by first | exact hsL | rfl⟩

private theorem core_elimLeafOut
    {pHbin pwFMax pAcc pPfx pwStep pwRest : Word → Word}
    (hH : CorePolyTimeFn pHbin) (hWF : CorePolyTimeFn pwFMax)
    (hA : CorePolyTimeFn pAcc) (hP : CorePolyTimeFn pPfx)
    (hS : CorePolyTimeFn pwStep) (hR : CorePolyTimeFn pwRest) :
    CorePolyTimeFn (fun p =>
      elimLeafOut (pHbin p) (pwFMax p) (pAcc p) (pPfx p) (pwStep p) (pwRest p)) := by
  let cNeu := core_const [false, false]
  let cZero := core_pair cNeu (core_pair hP hR)
  let cTwo := core_comp2_bool core_leU (core_const [true, true]) hS
  let cB0 := core_eq (core_comp2 core_getBitW hS (core_const [])) (core_const [true])
  let cB1 := core_eq (core_comp2 core_getBitW hS (core_const [true])) (core_const [true])
  let cRest := core_comp2 core_dropU (core_const [true, true]) hS
  let cAllF := core_comp core_allFalse_kst (core_comp2 core_takeU hWF cRest)
  let cLt := core_comp2_bool core_binLtW (core_comp core_trimBin (core_comp2 core_dropU hWF cRest)) hH
  exact (core_iteBool cTwo
    (core_iteBool cB0 cZero (core_iteBool cB1 cZero
      (core_iteBool cAllF (core_iteBool cLt (core_pair hA (core_pair hP hR)) cZero) cZero)))
    cZero).of_eq fun p => rfl

private theorem elimLeafOut_spec (H wFMax : ℕ) (acc : LeafSign) (pfx wStep wRest : Word) :
    elimLeafOut (natToBin H) (List.replicate wFMax true) (encSign acc) pfx wStep wRest =
      let sStep : LeafSign :=
        match wStep with
        | false :: false :: rest =>
            if allFalse (rest.take wFMax) && decide (bitsToNat (rest.drop wFMax) < H) then .accept
            else .neutral
        | _ => .neutral
      pairWord (encSign (acc.mul sStep)) (pairWord pfx wRest) := by
  unfold elimLeafOut
  cases wStep with
  | nil => simp [leU, dropU_eq_drop]; rfl
  | cons b0 t1 =>
      cases t1 with
      | nil => simp [leU, dropU_eq_drop]; rfl
      | cons b1 rest =>
          have h2 : leU [true, true] (b0 :: b1 :: rest) = true := by simp [leU, dropU_eq_drop]
          have h0 : (getBitW (b0 :: b1 :: rest) [] == [true]) = b0 := by cases b0 <;> simp [getBitW_eq]
          have h1 : (getBitW (b0 :: b1 :: rest) [true] == [true]) = b1 := by cases b1 <;> simp [getBitW_eq]
          simp only [h2, h0, h1, ↓reduceIte, dropU_eq_drop, takeU_eq_take, List.length_cons,
            List.length_nil, List.length_replicate, List.drop_succ_cons, List.drop_zero,
            binLtW_eq_decide, trimBin_eq_natToBin, bitsToNat_natToBin]
          cases b0 <;> cases b1 <;> simp only [↓reduceIte, Bool.false_eq_true]
          · by_cases hAF : allFalse (rest.take wFMax) = true
            · by_cases hLt : bitsToNat (rest.drop wFMax) < H
              · simp [hAF, hLt]
              · simp [hAF, hLt]; rfl
            · simp [hAF]; rfl
          · simp; rfl
          · simp; rfl
          · simp; rfl

private def elimFBOut (Hbin wFMaxU accSign pfx wStep wRest : Word) : Word :=
  let rest := dropU [true, true] wStep
  let nextSign :=
    if allFalse (takeU wFMaxU rest) then
      if binLtW (trimBin (dropU wFMaxU rest)) Hbin then accSign else [false, false]
    else [false, false]
  pairWord nextSign (pairWord (pfx ++ [false]) wRest)

private theorem elimFBOut_length (Hbin wFMaxU accSign pfx wStep wRest : Word)
    (hsL : accSign.length = 2) :
    ∃ s : Word, elimFBOut Hbin wFMaxU accSign pfx wStep wRest =
      pairWord s (pairWord (pfx ++ [false]) wRest) ∧ s.length = 2 := by
  simp only [elimFBOut]
  split_ifs <;> exact ⟨_, rfl, by first | exact hsL | rfl⟩

private theorem core_elimFBOut
    {pHbin pwFMax pAcc pPfx pwStep pwRest : Word → Word}
    (hH : CorePolyTimeFn pHbin) (hWF : CorePolyTimeFn pwFMax)
    (hA : CorePolyTimeFn pAcc) (hP : CorePolyTimeFn pPfx)
    (hS : CorePolyTimeFn pwStep) (hR : CorePolyTimeFn pwRest) :
    CorePolyTimeFn (fun p =>
      elimFBOut (pHbin p) (pwFMax p) (pAcc p) (pPfx p) (pwStep p) (pwRest p)) := by
  let cRest := core_comp2 core_dropU (core_const [true, true]) hS
  let cAllF := core_comp core_allFalse_kst (core_comp2 core_takeU hWF cRest)
  let cLt := core_comp2_bool core_binLtW (core_comp core_trimBin (core_comp2 core_dropU hWF cRest)) hH
  exact (core_pair (core_iteBool cAllF (core_iteBool cLt hA (core_const [false, false]))
    (core_const [false, false]))
    (core_pair (core_append hP (core_const [false])) hR)).of_eq fun p => rfl

private theorem elimFBOut_spec (H wFMax : ℕ) (acc : LeafSign) (pfx rest wRest : Word) :
    elimFBOut (natToBin H) (List.replicate wFMax true) (encSign acc) pfx
      (false :: false :: rest) wRest =
      let sStep : LeafSign :=
        if allFalse (rest.take wFMax) && decide (bitsToNat (rest.drop wFMax) < H) then .accept
        else .neutral
      pairWord (encSign (acc.mul sStep)) (pairWord (pfx ++ [false]) wRest) := by
  unfold elimFBOut
  simp only [dropU_eq_drop, takeU_eq_take, List.length_cons, List.length_nil,
    List.length_replicate, List.drop_succ_cons, List.drop_zero, binLtW_eq_decide,
    trimBin_eq_natToBin, bitsToNat_natToBin]
  by_cases hAF : allFalse (rest.take wFMax) = true
  · by_cases hLt : bitsToNat (rest.drop wFMax) < H
    · simp [hAF, hLt]
    · simp [hAF, hLt]; rfl
  · simp [hAF]; rfl

@[simp] private theorem signMulW_neutral_right (a : Word) :
    signMulW a [false, false] = [false, false] := by
  unfold signMulW
  cases decSign a <;> rfl

@[simp] private theorem signMulW_accept_right (a : LeafSign) :
    signMulW (encSign a) [true, true] = encSign a := by
  cases a <;> rfl

private def elimTBOut (Hbin wFMaxU accSign pfx wStep wRest sFRaw hQBin wFqU : Word) : Word :=
  let b0 := (getBitW wStep [] == [true])
  let rest := dropU [true, true] wStep
  let wF := takeU wFMaxU rest
  let wSc := dropU wFMaxU rest
  let sF := if allFalse (dropU wFqU wF) then sFRaw else [false, false]
  let sF' := if b0 then sF else signNegW sF
  let sSc := if binLtW (trimBin wSc) (binDivW Hbin hQBin) then [true, true] else [false, false]
  pairWord (signMulW accSign (signMulW sF' sSc))
    (pairWord (pfx ++ if b0 then [true] else [false]) wRest)

private theorem elimTBOut_length (Hbin wFMaxU accSign pfx wStep wRest sFRaw hQBin wFqU : Word) :
    ∃ s : Word, elimTBOut Hbin wFMaxU accSign pfx wStep wRest sFRaw hQBin wFqU =
      pairWord s (pairWord (pfx ++ if getBitW wStep [] == [true] then [true] else [false]) wRest) ∧
      s.length = 2 :=
  ⟨_, rfl, signMulW_length _ _⟩

private theorem core_elimTBOut
    {pHbin pwFMax pAcc pPfx pwStep pwRest psF phQ pwFq : Word → Word}
    (hH : CorePolyTimeFn pHbin) (hWF : CorePolyTimeFn pwFMax)
    (hA : CorePolyTimeFn pAcc) (hP : CorePolyTimeFn pPfx)
    (hS : CorePolyTimeFn pwStep) (hR : CorePolyTimeFn pwRest)
    (hsF : CorePolyTimeFn psF) (hhQ : CorePolyTimeFn phQ) (hwFq : CorePolyTimeFn pwFq) :
    CorePolyTimeFn (fun p =>
      elimTBOut (pHbin p) (pwFMax p) (pAcc p) (pPfx p) (pwStep p) (pwRest p)
        (psF p) (phQ p) (pwFq p)) := by
  let cB0 := core_eq (core_comp2 core_getBitW hS (core_const [])) (core_const [true])
  let cRest := core_comp2 core_dropU (core_const [true, true]) hS
  let cWF := core_comp2 core_takeU hWF cRest
  let cWSc := core_comp2 core_dropU hWF cRest
  have hSF : CorePolyTimeFn (fun p =>
      if allFalse (dropU (pwFq p) (takeU (pwFMax p) (dropU [true, true] (pwStep p)))) then psF p
      else [false, false]) :=
    core_iteBool (core_comp core_allFalse_kst (core_comp2 core_dropU hwFq cWF))
      hsF (core_const [false, false])
  let cSF' := core_iteBool cB0 hSF (core_comp core_signNegW hSF)
  let cSSc := core_iteBool
    (core_comp2_bool core_binLtW (core_comp core_trimBin cWSc) (core_comp2 core_binDivW hH hhQ))
    (core_const [true, true]) (core_const [false, false])
  exact (core_pair (core_comp2 core_signMulW hA (core_comp2 core_signMulW cSF' cSSc))
    (core_pair (core_append hP (core_iteBool cB0 (core_const [true]) (core_const [false]))) hR)).of_eq
      fun p => rfl

private theorem elimTBOut_spec (H hq wFMax wFq : ℕ) (acc fSign : LeafSign)
    (b0 b1 : Bool) (pfx rest wRest : Word) :
    elimTBOut (natToBin H) (List.replicate wFMax true) (encSign acc) pfx
      (b0 :: b1 :: rest) wRest (encSign fSign) (natToBin hq) (List.replicate wFq true) =
      let sF : LeafSign :=
        if allFalse ((rest.take wFMax).drop wFq) then if b0 then fSign else fSign.neg else .neutral
      let sSc : LeafSign := if bitsToNat (rest.drop wFMax) < H / hq then .accept else .neutral
      pairWord (encSign (acc.mul (sF.mul sSc))) (pairWord (pfx ++ [b0]) wRest) := by
  unfold elimTBOut
  have hb0E : (getBitW (b0 :: b1 :: rest) [] == [true]) = b0 := by cases b0 <;> simp [getBitW_eq]
  simp only [hb0E, dropU_eq_drop, takeU_eq_take, List.length_cons, List.length_nil,
    List.length_replicate, List.drop_succ_cons, List.drop_zero, binDivW_eq, binLtW_eq_decide,
    trimBin_eq_natToBin, bitsToNat_natToBin]
  by_cases hAF : allFalse ((rest.take wFMax).drop wFq) = true <;>
    by_cases hLt : bitsToNat (rest.drop wFMax) < H / hq <;>
    cases b0 <;> cases acc <;> cases fSign <;>
    (simp [hAF, hLt]; try exact congrArg (fun x => pairWord x _) rfl)

private theorem forRange_preserves_inv (n : ℕ) (init : Word) (step : Word → Word → Word)
    (P : ℕ → Word → Prop) (h0 : P 0 init)
    (hStep : ∀ k st, P k st → k < n → P (k + 1) (step (List.replicate k true) st)) :
    P n (forRange n init step) := by
  have haux : ∀ r k acc, P k acc →
      (∀ j st, k ≤ j → j < k + r → P j st → P (j + 1) (step (List.replicate j true) st)) →
      P (k + r) (forRangeAux r k acc step) := by
    intro r
    induction r with
    | zero => intro k acc h _; simpa [forRangeAux] using h
    | succ r ih =>
        intro k acc hk hs
        have h1 : P (k + 1) (step (List.replicate k true) acc) := hs k acc (le_refl k) (by omega) hk
        simpa [forRangeAux, show k + (r + 1) = (k + 1) + r by omega] using
          ih (k + 1) _ h1 (fun j st hj1 hj2 => hs j st (by omega) (by omega))
  simpa [forRange, Nat.zero_add] using haux n 0 init h0 (fun j st _ hj hp => hStep j st hp (by omega))

private theorem core_beqBool {a b : Word → Bool}
    (ha : CorePolyTimeFn (fun p => [a p])) (hb : CorePolyTimeFn (fun p => [b p])) :
    CorePolyTimeFn (fun p => [a p == b p]) :=
  (core_eq ha hb).of_eq fun p => by cases a p <;> cases b p <;> rfl

private theorem nodeAtTree_congr_fst (N : OracleSignedNTM) {u v : Word} (huv : u = v)
    (w pfx : Word) :
    nodeAtTree (N.tree u (w.take (N.wLen u.length))) pfx =
      nodeAtTree (N.tree v (w.take (N.wLen v.length))) pfx := by
  subst huv; rfl

private theorem elimTreeLeaf_congr_z {F : SignedNTM} {h : ℕ → ℕ} {bH wFMax : ℕ → ℕ}
    {N : OracleSignedNTM} {a b : Word} (hab : a = b) (wNFn wTFn : Word → Word) :
    elimTreeLeaf F h (uniformTarget h (N.mLen (fstWord a).length)) (bH (fstWord a).length)
      (wFMax (fstWord a).length) (N.tree (fstWord a) (wNFn a)) (wTFn a) =
      elimTreeLeaf F h (uniformTarget h (N.mLen (fstWord b).length)) (bH (fstWord b).length)
        (wFMax (fstWord b).length) (N.tree (fstWord b) (wNFn b)) (wTFn b) := by
  subst hab; rfl

private theorem nodeAtTree_congr_ctx (N : OracleSignedNTM) {a b : Word} (hab : a = b)
    (wNFn : Word → Word) (pfx : Word) :
    nodeAtTree (N.tree (fstWord a) (wNFn a)) pfx =
      nodeAtTree (N.tree (fstWord b) (wNFn b)) pfx := by
  subst hab; rfl

private theorem bmPolySigned_elimOracleNTM
    (N : OracleSignedNTM) (F : SignedNTM) (h bH wFMax : ℕ → ℕ)
    (hbH : PolyBound bH) (hwFMax : PolyBound wFMax)
    (hN : bmPolyOracle N) (hF : bmPolySigned F) (hh : bmPolyTarget h)
    (hbHLen : bmPolyLen bH) (hwFMaxLen : bmPolyLen wFMax) :
    bmPolySigned (elimOracleNTM N F h bH wFMax hbH hwFMax) := by
  rcases hN with ⟨hwN, hqN, hmN, htreeBM⟩
  rcases hF with ⟨hwF, hFBM⟩
  rcases hh with ⟨bT, hbTLen, hbTBound, hhBM⟩
  have htreeCore := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr htreeBM
  have hFCore := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hFBM
  have hhCore := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hhBM
  have hHBinCore : CorePolyTimeFn (fun u => natToBin (uniformTarget h (N.mLen u.length))) :=
    core_uniformTargetBin ⟨bT, hbTLen, hbTBound, hhBM⟩ hmN
  have hStepLen : bmPolyLen (fun n => elimStepLen (bH n) (wFMax n)) :=
    bmPolyLen_add (bmPolyLen_add (bmPolyLen_add hwFMaxLen hbHLen) (bmPolyLen_const 1)) (bmPolyLen_const 1)
  have hwElim : bmPolyLen (elimOracleNTM N F h bH wFMax hbH hwFMax).wLen :=
    bmPolyLen_add hwN (bmPolyLen_mul hqN hStepLen)
  let ctxFn : Word → Word := fun z =>
    pairWord z (natToBin (uniformTarget h (N.mLen (fstWord z).length)))
  have hctx : CorePolyTimeFn ctxFn := core_pair core_id (core_comp hHBinCore core_fst)
  let wNFn : Word → Word := fun z =>
    ((sndWord z).take ((elimOracleNTM N F h bH wFMax hbH hwFMax).wLen (fstWord z).length)).take
      (N.wLen (fstWord z).length)
  let wTreeFn : Word → Word := fun z =>
    ((sndWord z).take ((elimOracleNTM N F h bH wFMax hbH hwFMax).wLen (fstWord z).length)).drop
      (N.wLen (fstWord z).length)
  have hwwZ : CorePolyTimeFn (fun z =>
      (sndWord z).take ((elimOracleNTM N F h bH wFMax hbH hwFMax).wLen (fstWord z).length)) :=
    (core_comp2 core_takeU (core_comp hwElim.2 core_fst) core_snd).of_eq fun z => by
      rw [takeU_eq_take, List.length_replicate]
  have hwNZ : CorePolyTimeFn wNFn :=
    (core_comp2 core_takeU (core_comp hwN.2 core_fst) hwwZ).of_eq fun z => by
      dsimp only [wNFn]; rw [takeU_eq_take, List.length_replicate]
  have hwTreeZ : CorePolyTimeFn wTreeFn :=
    (core_comp2 core_dropU (core_comp hwN.2 core_fst) hwwZ).of_eq fun z => by
      dsimp only [wTreeFn]; rw [dropU_eq_drop, List.length_replicate]
  let elimStep : Word → Word → Word → Word := fun ctx _ st =>
    let z := fstWord ctx; let Hbin := sndWord ctx; let x := fstWord z
    let accSign := fstWord st; let pfx := fstWord (sndWord st); let wRem := sndWord (sndWord st)
    if accSign == [false, false] then pairWord [false, false] (pairWord pfx wRem)
    else
      let stepWU := List.replicate (elimStepLen (bH x.length) (wFMax x.length)) true
      let wStep := takeU stepWU wRem; let wRest := dropU stepWU wRem
      let node := nodeAtTree (N.tree x ((wNFn z).take (N.wLen x.length))) pfx
      let wFMaxU := List.replicate (wFMax x.length) true
      if takeU [true] node == [true] then elimLeafOut Hbin wFMaxU accSign pfx wStep wRest
      else if leU [true, true] wStep then
        if (getBitW wStep [] == [true]) == (getBitW wStep [true] == [true]) then
          if getBitW wStep [] == [true] then pairWord [false, false] (pairWord pfx wRest)
          else elimFBOut Hbin wFMaxU accSign pfx wStep wRest
        else
          let q := node.tail
          let wF := takeU wFMaxU (dropU [true, true] wStep)
          elimTBOut Hbin wFMaxU accSign pfx wStep wRest
            (encSign (F.leaf q (wF.take (F.wLen q.length)))) (natToBin (h q.length))
            (List.replicate (F.wLen q.length) true)
      else pairWord [false, false] (pairWord pfx wRest)
  have hbodyCore : CorePolyTimeFn (fun p =>
      elimStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let cZ := core_fst_of core_fst; let cHbin := core_snd_of core_fst; let cX := core_fst_of cZ
    let cSt := core_snd_of core_snd; let cAcc := core_fst_of cSt
    let cPfx := core_fst_of (core_snd_of cSt); let cWRem := core_snd_of (core_snd_of cSt)
    let cStepW := core_comp hStepLen.2 cX
    let cWStep := core_comp2 core_takeU cStepW cWRem
    let cWRest := core_comp2 core_dropU cStepW cWRem
    let cNodeRaw := core_comp htreeCore (core_pair cX (core_pair (core_comp hwNZ cZ) cPfx))
    have hNodeCore : CorePolyTimeFn (fun p =>
        nodeAtTree (N.tree (fstWord (fstWord (fstWord p)))
            ((wNFn (fstWord (fstWord p))).take (N.wLen (fstWord (fstWord (fstWord p))).length)))
          (fstWord (sndWord (sndWord (sndWord p))))) :=
      cNodeRaw.of_eq fun p => by
        rw [nodeAtTree_congr_fst N (fstWord_pairWord _ _)]
        rw [sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
    let cWFMax := core_comp hwFMaxLen.2 cX
    let cB0 := core_eq (core_comp2 core_getBitW cWStep (core_const [])) (core_const [true])
    let cB1 := core_eq (core_comp2 core_getBitW cWStep (core_const [true])) (core_const [true])
    let cQ := core_tailW_of hNodeCore
    let cWF := core_comp2 core_takeU cWFMax (core_comp2 core_dropU (core_const [true, true]) cWStep)
    let hFCore2 : CorePolyTimeFn2 (fun q w => encSign (F.leaf q (w.take (F.wLen q.length)))) := hFCore
    let cF := core_comp2 hFCore2 cQ cWF
    let cZero := core_pair (core_const [false, false]) (core_pair cPfx cWRest)
    exact (core_iteBool (core_eq cAcc (core_const [false, false]))
      (core_pair (core_const [false, false]) (core_pair cPfx cWRem))
      (core_iteBool (core_eq (core_comp2 core_takeU (core_const [true]) hNodeCore) (core_const [true]))
        (core_elimLeafOut cHbin cWFMax cAcc cPfx cWStep cWRest)
        (core_iteBool (core_comp2_bool core_leU (core_const [true, true]) cWStep)
          (core_iteBool (core_beqBool cB0 cB1)
            (core_iteBool cB0 cZero (core_elimFBOut cHbin cWFMax cAcc cPfx cWStep cWRest))
            (core_elimTBOut cHbin cWFMax cAcc cPfx cWStep cWRest
              cF (core_comp hhCore cQ) (core_comp hwF.2 cQ)))
          cZero))).of_eq fun p => rfl
  let StructInv : Word → ℕ → Word → Prop := fun ctx j st =>
    let z := fstWord ctx
    ∃ s pfx wRem : Word, st = pairWord s (pairWord pfx wRem) ∧
      s.length = 2 ∧ pfx.length ≤ j ∧ wRem.length ≤ z.length
  let SemInv : Word → ℕ → Word → Prop := fun ctx j st =>
    let z := fstWord ctx; let x := fstWord z
    (fstWord st = [false, false] ∧
        elimTreeLeaf F h (uniformTarget h (N.mLen x.length))
          (bH x.length) (wFMax x.length) (N.tree x (wNFn z)) (wTreeFn z) = .neutral) ∨
    (∃ (acc : LeafSign) (pfx wRem : Word) (r : ℕ),
      j + r = N.qLen x.length ∧ st = pairWord (encSign acc) (pairWord pfx wRem) ∧
      ∃ tJ : OracleQueryTree r,
        (∀ suf, nodeAtTree (N.tree x (wNFn z)) (pfx ++ suf) = nodeAtTree tJ suf) ∧
        acc.mul (elimTreeLeaf F h (uniformTarget h (N.mLen x.length))
          (bH x.length) (wFMax x.length) tJ wRem) =
        elimTreeLeaf F h (uniformTarget h (N.mLen x.length))
          (bH x.length) (wFMax x.length) (N.tree x (wNFn z)) (wTreeFn z))
  let Inv : Word → ℕ → Word → Prop := fun ctx j st =>
    StructInv ctx j st ∧
      (sndWord ctx = natToBin (uniformTarget h (N.mLen (fstWord (fstWord ctx)).length)) →
        j ≤ N.qLen (fstWord (fstWord ctx)).length → SemInv ctx j st)
  have hStepStruct : ∀ (ctx : Word) (j : ℕ) (st : Word),
      StructInv ctx j st → StructInv ctx (j + 1) (elimStep ctx (List.replicate j true) st) := by
    intro ctx j st ⟨s, pfx, wRem, hst, hsL, hpfxL, hwRemL⟩
    subst hst
    have hwDrop : (dropU (List.replicate (elimStepLen (bH (fstWord (fstWord ctx)).length)
        (wFMax (fstWord (fstWord ctx)).length)) true) wRem).length ≤ (fstWord ctx).length := by
      rw [dropU_eq_drop]; simp only [List.length_drop]; omega
    dsimp only [elimStep]
    simp only [fstWord_pairWord, sndWord_pairWord]
    split_ifs
    · exact ⟨[false, false], pfx, wRem, rfl, rfl, Nat.le_trans hpfxL (Nat.le_succ j), hwRemL⟩
    · obtain ⟨s', hs', hs'L⟩ := elimLeafOut_length _ _ _ pfx _ _ hsL
      exact ⟨s', pfx, _, hs', hs'L, Nat.le_trans hpfxL (Nat.le_succ j), hwDrop⟩
    · exact ⟨[false, false], pfx, _, rfl, rfl, Nat.le_trans hpfxL (Nat.le_succ j), hwDrop⟩
    · obtain ⟨s', hs', hs'L⟩ := elimFBOut_length _ _ s pfx _ _ hsL
      exact ⟨s', pfx ++ [false], _, hs', hs'L, by simp; omega, hwDrop⟩
    · obtain ⟨s', hs', hs'L⟩ := elimTBOut_length (sndWord ctx) _ s pfx _ _ _ _ _
      exact ⟨s', _, _, hs', hs'L, by simp; split_ifs <;> simp <;> omega, hwDrop⟩
    · exact ⟨[false, false], pfx, _, rfl, rfl, Nat.le_trans hpfxL (Nat.le_succ j), hwDrop⟩
  have hStepSem : ∀ (ctx : Word) (j : ℕ) (st : Word),
      SemInv ctx j st →
      sndWord ctx = natToBin (uniformTarget h (N.mLen (fstWord (fstWord ctx)).length)) →
      j < N.qLen (fstWord (fstWord ctx)).length →
      SemInv ctx (j + 1) (elimStep ctx (List.replicate j true) st) := by
    intro ctx j st hdisj hCtxH hjlt
    rcases hdisj with ⟨hAccF, hTreeNeu⟩ | ⟨acc, pfx, wRem, r, hsum, hstEq, tJ, hNode, hMul⟩
    · dsimp only [elimStep]; rw [hAccF]; exact Or.inl ⟨rfl, hTreeNeu⟩
    · subst hstEq
      cases r with
      | zero => omega
      | succ r' =>
          have hwLenTake : (wNFn (fstWord ctx)).length ≤ N.wLen (fstWord (fstWord ctx)).length := by
            dsimp only [wNFn]; simp [List.length_take]
          by_cases hNeuAcc : acc = .neutral
          · subst hNeuAcc
            dsimp only [elimStep]
            simp only [fstWord_pairWord, sndWord_pairWord, encSign, beq_self_eq_true, ↓reduceIte]
            exact Or.inl ⟨rfl, by simpa [LeafSign.mul] using hMul.symm⟩
          · have hAccNe : (encSign acc == [false, false]) = false := by cases acc <;> simp_all [encSign]
            cases tJ with
            | leaf s =>
                have hnd : nodeAtTree (N.tree (fstWord (fstWord ctx)) (wNFn (fstWord ctx))) pfx =
                    true :: encSign s := by simpa [nodeAtTree] using hNode []
                dsimp only [elimStep]
                rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
                  List.take_of_length_le hwLenTake, hnd, hCtxH]
                simp only [hAccNe, Bool.false_eq_true, ↓reduceIte, takeU_eq_take,
                  List.length_singleton, List.take_succ_cons, List.take_zero, beq_self_eq_true,
                  List.length_replicate]
                rw [elimLeafOut_spec]
                cases hw : wRem.take (elimStepLen (bH (fstWord (fstWord ctx)).length)
                    (wFMax (fstWord (fstWord ctx)).length)) with
                | nil => exact Or.inl ⟨by simp [encSign], by rw [← hMul]; simp [elimTreeLeaf, hw]⟩
                | cons b0 t1 =>
                    cases t1 with
                    | nil => exact Or.inl ⟨by simp [encSign], by rw [← hMul]; simp [elimTreeLeaf, hw]⟩
                    | cons b1 rest =>
                        cases b0 <;> cases b1 <;> simp only []
                        · by_cases hC : allFalse (rest.take (wFMax (fstWord (fstWord ctx)).length)) &&
                              decide (bitsToNat (rest.drop (wFMax (fstWord (fstWord ctx)).length)) <
                                uniformTarget h (N.mLen (fstWord (fstWord ctx)).length))
                          · simp only [hC, ↓reduceIte]
                            refine Or.inr ⟨acc, pfx, dropU (List.replicate (elimStepLen
                              (bH (fstWord (fstWord ctx)).length)
                              (wFMax (fstWord (fstWord ctx)).length)) true) wRem, r', by omega,
                              by simp [leafSign_mul_accept], .leaf s,
                              fun suf => by simpa [nodeAtTree] using hNode suf, ?_⟩
                            rw [← hMul]; simp [elimTreeLeaf, hw, hC, LeafSign.mul, dropU_eq_drop]
                          · simp only [hC, Bool.false_eq_true, ↓reduceIte]
                            exact Or.inl ⟨by simp [encSign], by rw [← hMul]; simp [elimTreeLeaf, hw, hC]⟩
                        · exact Or.inl ⟨by simp [encSign], by rw [← hMul]; simp [elimTreeLeaf, hw]⟩
                        · exact Or.inl ⟨by simp [encSign], by rw [← hMul]; simp [elimTreeLeaf, hw]⟩
                        · exact Or.inl ⟨by simp [encSign], by rw [← hMul]; simp [elimTreeLeaf, hw]⟩
            | branch q onFalse onTrue =>
                have hnd : nodeAtTree (N.tree (fstWord (fstWord ctx)) (wNFn (fstWord ctx))) pfx =
                    false :: q := by simpa [nodeAtTree] using hNode []
                have hHeadF : ([false] == [true]) = false := rfl
                dsimp only [elimStep]
                rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
                  List.take_of_length_le hwLenTake, hnd, hCtxH]
                simp only [hAccNe, Bool.false_eq_true, ↓reduceIte, takeU_eq_take,
                  List.length_singleton, List.take_succ_cons, List.take_zero, hHeadF, List.tail_cons,
                  List.length_replicate]
                cases hw : wRem.take (elimStepLen (bH (fstWord (fstWord ctx)).length)
                    (wFMax (fstWord (fstWord ctx)).length)) with
                | nil =>
                    simp [leU, dropU_eq_drop]
                    exact Or.inl ⟨by simp, by rw [← hMul]; simp [elimTreeLeaf, hw]⟩
                | cons b0 t1 =>
                    cases t1 with
                    | nil =>
                        simp [leU, dropU_eq_drop]
                        exact Or.inl ⟨by simp, by rw [← hMul]; simp [elimTreeLeaf, hw]⟩
                    | cons b1 rest =>
                        have h2 : leU [true, true] (b0 :: b1 :: rest) = true := by simp [leU, dropU_eq_drop]
                        have h0 : (getBitW (b0 :: b1 :: rest) [] == [true]) = b0 := by
                          cases b0 <;> simp [getBitW_eq]
                        have h1 : (getBitW (b0 :: b1 :: rest) [true] == [true]) = b1 := by
                          cases b1 <;> simp [getBitW_eq]
                        simp only [h2, h0, h1, ↓reduceIte]
                        cases b0 <;> cases b1
                        · simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
                          rw [elimFBOut_spec]
                          let sStep := if allFalse (rest.take (wFMax (fstWord (fstWord ctx)).length)) &&
                              decide (bitsToNat (rest.drop (wFMax (fstWord (fstWord ctx)).length)) <
                                uniformTarget h (N.mLen (fstWord (fstWord ctx)).length))
                            then LeafSign.accept else .neutral
                          refine Or.inr ⟨acc.mul sStep, pfx ++ [false], _, r', by omega, rfl, onFalse,
                            fun suf => by rw [List.append_assoc]; simpa [nodeAtTree] using hNode ([false] ++ suf),
                            ?_⟩
                          rw [leafSign_mul_assoc, ← hMul]
                          simp [elimTreeLeaf, hw, sStep, dropU_eq_drop]
                        · simp only [show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                          have hWFtake : (((dropU [true, true] (false :: true :: rest)).take
                              (wFMax (fstWord (fstWord ctx)).length)).take (F.wLen q.length)) =
                              (rest.take (wFMax (fstWord (fstWord ctx)).length)).take (F.wLen q.length) := by
                            simp [dropU_eq_drop]
                          rw [hWFtake, elimTBOut_spec]
                          let sF : LeafSign := if allFalse ((rest.take (wFMax
                              (fstWord (fstWord ctx)).length)).drop (F.wLen q.length)) then
                            (F.leaf q ((rest.take (wFMax (fstWord (fstWord ctx)).length)).take
                              (F.wLen q.length))).neg else .neutral
                          let sSc : LeafSign := if bitsToNat (rest.drop
                              (wFMax (fstWord (fstWord ctx)).length)) <
                              uniformTarget h (N.mLen (fstWord (fstWord ctx)).length) / h q.length then
                            .accept else .neutral
                          refine Or.inr ⟨acc.mul (sF.mul sSc), pfx ++ [false], _, r', by omega, rfl, onFalse,
                            fun suf => by rw [List.append_assoc]; simpa [nodeAtTree] using hNode ([false] ++ suf),
                            ?_⟩
                          rw [leafSign_mul_assoc, ← hMul]
                          simp [elimTreeLeaf, hw, sF, sSc, dropU_eq_drop]
                        · simp only [show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                          have hWFtake : (((dropU [true, true] (true :: false :: rest)).take
                              (wFMax (fstWord (fstWord ctx)).length)).take (F.wLen q.length)) =
                              (rest.take (wFMax (fstWord (fstWord ctx)).length)).take (F.wLen q.length) := by
                            simp [dropU_eq_drop]
                          rw [hWFtake, elimTBOut_spec]
                          let sF : LeafSign := if allFalse ((rest.take (wFMax
                              (fstWord (fstWord ctx)).length)).drop (F.wLen q.length)) then
                            F.leaf q ((rest.take (wFMax (fstWord (fstWord ctx)).length)).take
                              (F.wLen q.length)) else .neutral
                          let sSc : LeafSign := if bitsToNat (rest.drop
                              (wFMax (fstWord (fstWord ctx)).length)) <
                              uniformTarget h (N.mLen (fstWord (fstWord ctx)).length) / h q.length then
                            .accept else .neutral
                          refine Or.inr ⟨acc.mul (sF.mul sSc), pfx ++ [true], _, r', by omega, rfl, onTrue,
                            fun suf => by rw [List.append_assoc]; simpa [nodeAtTree] using hNode ([true] ++ suf),
                            ?_⟩
                          rw [leafSign_mul_assoc, ← hMul]
                          simp [elimTreeLeaf, hw, sF, sSc, dropU_eq_drop]
                        · simp only [beq_self_eq_true, ↓reduceIte]
                          exact Or.inl ⟨by simp, by rw [← hMul]; simp [elimTreeLeaf, hw]⟩
  let qLenCtx : Word → Word := fun ctx => List.replicate (N.qLen (fstWord (fstWord ctx)).length) true
  have hqLenCtx : CorePolyTimeFn qLenCtx := core_comp hqN.2 (core_comp core_fst core_fst)
  let initCtx : Word → Word := fun ctx =>
    pairWord (encSign .accept) (pairWord [] (wTreeFn (fstWord ctx)))
  have hinitCtx : CorePolyTimeFn initCtx :=
    core_pair (core_const (encSign .accept)) (core_pair (core_const []) (core_comp hwTreeZ core_fst))
  obtain ⟨cQ, kQ, hcQ⟩ := hqN.1
  let B := 4 * cQ + 8
  let K := max kQ 1
  have hwTreeLe : ∀ z : Word, (wTreeFn z).length ≤ z.length := fun z => by
    dsimp only [wTreeFn]
    calc
      (((sndWord z).take _).drop _).length ≤ ((sndWord z).take _).length := by simp [List.length_drop]
      _ ≤ (sndWord z).length := List.length_take_le _ _
      _ ≤ z.length := sndWord_length_le _
  have hloop := core_forRange hqLenCtx hinitCtx hbodyCore Inv B K
    (fun ctx => ⟨⟨encSign .accept, [], wTreeFn (fstWord ctx), rfl, rfl, le_rfl, hwTreeLe _⟩,
      fun _ _ => Or.inr ⟨.accept, [], wTreeFn (fstWord ctx), N.qLen (fstWord (fstWord ctx)).length,
        Nat.zero_add _, rfl, N.tree (fstWord (fstWord ctx)) (wNFn (fstWord ctx)), fun _ => rfl, rfl⟩⟩)
    (fun ctx j st ⟨hSt, hSm⟩ hj =>
      ⟨hStepStruct ctx j st hSt,
       fun hCtxH hj1 => hStepSem ctx j st (hSm hCtxH (by simp [qLenCtx] at hj; omega))
         hCtxH (by simp [qLenCtx] at hj; exact hj)⟩)
    (fun ctx j st ⟨⟨s, pfx, wRem, hst, hsL, hpfxL, hwRemL⟩, _⟩ hj => by
      subst hst
      have hxCtx : (fstWord (fstWord ctx)).length ≤ ctx.length :=
        le_trans (fstWord_length_le _) (fstWord_length_le _)
      have hzCtx : (fstWord ctx).length ≤ ctx.length := fstWord_length_le _
      have hjQ : j ≤ N.qLen (fstWord (fstWord ctx)).length := by simpa [qLenCtx] using hj
      have hq1 : N.qLen (fstWord (fstWord ctx)).length ≤ cQ * (ctx.length + 1) ^ K + cQ := by
        calc
          N.qLen (fstWord (fstWord ctx)).length ≤ cQ * (fstWord (fstWord ctx)).length ^ kQ + cQ := hcQ _
          _ ≤ cQ * (ctx.length + 1) ^ K + cQ := by
                refine Nat.add_le_add_right (Nat.mul_le_mul_left cQ ?_) cQ
                exact le_trans (Nat.pow_le_pow_left (Nat.le_trans hxCtx (Nat.le_succ _)) kQ)
                  (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
      have hk1 : 1 ≤ (ctx.length + 1) ^ K := Nat.one_le_pow K _ (Nat.succ_pos _)
      have hzPow : ctx.length ≤ (ctx.length + 1) ^ K :=
        le_trans (Nat.le_succ _) (Nat.le_self_pow (by omega : K ≠ 0) _)
      have hcQo : cQ ≤ cQ * (ctx.length + 1) ^ K := Nat.le_mul_of_pos_right cQ hk1
      simp only [pairWord_length, hsL]
      dsimp only [B]
      rw [Nat.add_mul, Nat.mul_assoc]
      omega)
  have hleafCore : CorePolyTimeFn (fun z =>
      encSign ((elimOracleNTM N F h bH wFMax hbH hwFMax).leaf (fstWord z)
        ((sndWord z).take ((elimOracleNTM N F h bH wFMax hbH hwFMax).wLen (fstWord z).length)))) := by
    let resFn : Word → Word := fun z =>
      forRange (qLenCtx (ctxFn z)).length (initCtx (ctxFn z)) (elimStep (ctxFn z))
    have hres : CorePolyTimeFn resFn := core_comp hloop hctx
    let finalNodeFn : Word → Word := fun z =>
      nodeAtTree (N.tree (fstWord z) ((wNFn z).take (N.wLen (fstWord z).length)))
        (fstWord (sndWord (resFn z)))
    have hfinalNode : CorePolyTimeFn finalNodeFn :=
      (core_comp htreeCore (core_pair core_fst (core_pair hwNZ (core_fst_of (core_snd_of hres))))).of_eq
        fun z => by
        rw [nodeAtTree_congr_fst N (fstWord_pairWord _ _)]
        rw [sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
    let finalSign := core_iteBool (core_eq (core_fst_of hres) (core_const [false, false]))
      (core_const [false, false])
      (core_comp2 core_signMulW (core_fst_of hres) (core_tailW_of hfinalNode))
    exact finalSign.of_eq fun z => by
      have hctxF : fstWord (ctxFn z) = z := fstWord_pairWord _ _
      have hInvEnd : Inv (ctxFn z) (qLenCtx (ctxFn z)).length (resFn z) :=
        forRange_preserves_inv (qLenCtx (ctxFn z)).length (initCtx (ctxFn z))
          (elimStep (ctxFn z)) (Inv (ctxFn z))
          ⟨⟨encSign .accept, [], wTreeFn (fstWord (ctxFn z)), rfl, rfl, le_rfl, hwTreeLe _⟩,
            fun _ _ => Or.inr ⟨.accept, [], wTreeFn (fstWord (ctxFn z)),
              N.qLen (fstWord (fstWord (ctxFn z))).length,
              Nat.zero_add _, rfl, N.tree (fstWord (fstWord (ctxFn z))) (wNFn (fstWord (ctxFn z))),
              fun _ => rfl, rfl⟩⟩
          (fun k st ⟨hSt, hSm⟩ hk =>
            ⟨hStepStruct (ctxFn z) k st hSt,
             fun hCtxH hk1 => hStepSem (ctxFn z) k st
               (hSm hCtxH (by simp [qLenCtx] at hk ⊢; omega))
               hCtxH (by simp [qLenCtx] at hk; exact hk)⟩)
      have hEnd := hInvEnd.2 (by simp [ctxFn]) (by simp [qLenCtx])
      have hqLenEq : (qLenCtx (ctxFn z)).length = N.qLen (fstWord z).length := by
        simp [qLenCtx, hctxF]
      have hwLenTake : (wNFn z).length ≤ N.wLen (fstWord z).length := by
        dsimp only [wNFn]; simp [List.length_take]
      dsimp only [elimOracleNTM, finalNodeFn]
      change (if fstWord (resFn z) == [false, false] then [false, false]
        else signMulW (fstWord (resFn z))
          (nodeAtTree (N.tree (fstWord z) ((wNFn z).take (N.wLen (fstWord z).length)))
            (fstWord (sndWord (resFn z)))).tail) = _
      rw [List.take_of_length_le hwLenTake]
      have hTreeEq : elimTreeLeaf F h (uniformTarget h (N.mLen (fstWord z).length))
          (bH (fstWord z).length) (wFMax (fstWord z).length)
          (N.tree (fstWord z) (wNFn z)) (wTreeFn z) =
          elimTreeLeaf F h (uniformTarget h (N.mLen (fstWord z).length))
            (bH (fstWord z).length) (wFMax (fstWord z).length)
            (N.tree (fstWord z) (((sndWord z).take (N.wLen (fstWord z).length +
              N.qLen (fstWord z).length * elimStepLen (bH (fstWord z).length)
                (wFMax (fstWord z).length))).take (N.wLen (fstWord z).length)))
            (((sndWord z).take (N.wLen (fstWord z).length +
              N.qLen (fstWord z).length * elimStepLen (bH (fstWord z).length)
                (wFMax (fstWord z).length))).drop (N.wLen (fstWord z).length)) := rfl
      rw [← hTreeEq]
      rcases hEnd with ⟨hAccF, hNeu⟩ | ⟨acc, pfx, wRem, r, hsum, hstEq, tJ, hNode, hMul⟩
      · rw [elimTreeLeaf_congr_z hctxF wNFn wTreeFn] at hNeu
        simp [hAccF, hNeu, encSign]
      · have hr0 : r = 0 := by rw [hqLenEq, hctxF] at hsum; omega
        subst hr0
        cases tJ with
        | leaf s =>
            have hnd : nodeAtTree (N.tree (fstWord z) (wNFn z)) pfx = true :: encSign s := by
              rw [← nodeAtTree_congr_ctx N hctxF wNFn pfx]
              simpa [nodeAtTree] using hNode []
            rw [elimTreeLeaf_congr_z hctxF wNFn wTreeFn] at hMul
            rw [hstEq, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, hnd, List.tail_cons, ← hMul]
            simp only [elimTreeLeaf]
            cases acc <;> cases s <;> simp only [signMulW_encSign, encSign, LeafSign.mul,
              beq_self_eq_true, ↓reduceIte] <;> decide
  exact ⟨hwElim, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hleafCore⟩

/-- Concrete `BinaryMachine`-backed `ClockedGapPBasis` instance proving full physical consistency
without any unclocked or non-uniform gap hypotheses. -/
noncomputable def bmClockedGapPBasis : ClockedGapPBasis where
  PolyLen := bmPolyLen
  PolySigned := bmPolySigned
  PolyOracle := bmPolyOracle
  PolyTarget := bmPolyTarget
  polyLen_bound := fun h => h.1
  polyLen_const := bmPolyLen_const
  polyLen_id := bmPolyLen_id
  polyLen_add := bmPolyLen_add
  polyLen_mul := bmPolyLen_mul
  polyLen_budget := bmPolyLen_budget
  polySigned_wLen := fun h => h.1
  polyOracle_bounds := fun h => ⟨h.1, h.2.1, h.2.2.1⟩
  polyTarget_bound := fun ⟨b, hb, hle, _⟩ => ⟨b, hb, hle⟩
  poly_zero := bmPolySigned_zero
  poly_one := bmPolySigned_one
  polyTarget_one := bmPolyTarget_one
  polyTarget_mul := bmPolyTarget_mul
  polyTarget_uniform_pow := bmPolyTarget_uniform_pow
  poly_neg := bmPolySigned_neg
  poly_add := bmPolySigned_add
  poly_mul := bmPolySigned_mul
  poly_toOracle := bmPolySigned_toOracle
  polyTarget_inGapP := bmPolyTarget_inGapP
  poly_oracle_elim := fun N F h bH wFMax hbH hwFMax hN hF hh hbHLen hwFMaxLen _ _ =>
    bmPolySigned_elimOracleNTM N F h bH wFMax hbH hwFMax hN hF hh hbHLen hwFMaxLen

/-- Clocked `GapP` relative to `ClockedGapPBasis`. -/
def InGapP' (ℬ : ClockedGapPBasis) (f : Word → ℤ) : Prop :=
  ∃ M : SignedNTM, ℬ.PolySigned M ∧ ∀ x : Word, M.gap x = f x

/-- Clocked zero-witness deterministic `P` relative to `ClockedGapPBasis`. -/
def InDetP' (ℬ : ClockedGapPBasis) (L : Word → Prop) : Prop :=
  ∃ M : SignedNTM, ℬ.PolySigned M ∧ (∀ n, M.wLen n = 0) ∧
    ∀ x : Word, (L x → M.gap x = 1) ∧ (¬ L x → M.gap x = 0)

/-- Clocked `SPP` relative to `ClockedGapPBasis`. -/
def InSPP' (ℬ : ClockedGapPBasis) (L : Word → Prop) : Prop :=
  ∃ f : Word → ℤ, InGapP' ℬ f ∧ ∀ x : Word, (L x → f x = 1) ∧ (¬ L x → f x = 0)

/-- Clocked `LWPP` relative to `ClockedGapPBasis`. -/
def InLWPP' (ℬ : ClockedGapPBasis) (L : Word → Prop) : Prop :=
  ∃ (f : Word → ℤ) (h : ℕ → ℕ),
    InGapP' ℬ f ∧ ℬ.PolyTarget h ∧ (∀ ℓ, 0 < h ℓ) ∧
      ∀ x : Word, (L x → f x = (h x.length : ℤ)) ∧ (¬ L x → f x = 0)

/-- Clocked `PP` relative to `ClockedGapPBasis`. -/
def InPP' (ℬ : ClockedGapPBasis) (L : Word → Prop) : Prop :=
  ∃ f : Word → ℤ, InGapP' ℬ f ∧ ∀ x : Word, L x ↔ 0 < f x

/-- Clocked `C=P` relative to `ClockedGapPBasis`. -/
def InCEqP' (ℬ : ClockedGapPBasis) (L : Word → Prop) : Prop :=
  ∃ f : Word → ℤ, InGapP' ℬ f ∧ ∀ x : Word, L x ↔ f x = 0

/-- Clocked `⊕P` (`ParityP`) relative to `ClockedGapPBasis`. -/
def InParityP' (ℬ : ClockedGapPBasis) (L : Word → Prop) : Prop :=
  ∃ f : Word → ℤ, InGapP' ℬ f ∧ ∀ x : Word, L x ↔ f x % 2 ≠ 0

private def wordsOfLen : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

private theorem sum_wordsOfLen (m : ℕ) (f : Word → ℤ) :
    ((wordsOfLen m).map f).sum = ∑ w : Fin m → Bool, f (List.ofFn w) := by
  induction m generalizing f with
  | zero =>
      simp only [wordsOfLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      symm
      rw [Fintype.sum_eq_single (fun i => Fin.elim0 i)
        (fun g hg => absurd (funext fun i => Fin.elim0 i) hg)]
      rfl
  | succ m ih =>
      simp only [wordsOfLen, List.map_append, List.sum_append, List.map_map, Function.comp_def]
      rw [ih (fun w => f (false :: w)), ih (fun w => f (true :: w))]
      rw [Fintype.sum_equiv (headTailBoolEquiv m) _
        (fun p : Bool × (Fin m → Bool) => f (p.1 :: List.ofFn p.2))
        (fun v => by rw [ofFn_succ_eq]; rfl)]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      dsimp only
      ring

private def bmLenDecode (e : ℕ) (x : Word) : ℕ :=
  let code := (Nat.unpair e).1
  let c := (Nat.unpair (Nat.unpair e).2).1
  let k := (Nat.unpair (Nat.unpair e).2).2
  ((evalTransducer (BinaryMachine.decodeProgram code) x (c * (x.length + 1) ^ k)).getD []).length

private def bmGapEvalEnum (e : ℕ) (x : Word) : ℤ :=
  let eW := (Nat.unpair e).1
  let eL := (Nat.unpair e).2
  let codeL := (Nat.unpair eL).1
  let cL := (Nat.unpair (Nat.unpair eL).2).1
  let kL := (Nat.unpair (Nat.unpair eL).2).2
  let w := bmLenDecode eW x
  ((wordsOfLen w).map fun ww =>
    (decSign ((evalTransducer (BinaryMachine.decodeProgram codeL) (pairWord x ww)
      (cL * ((pairWord x ww).length + 1) ^ kL)).getD [false, false])).toInt).sum

private theorem bmGapEvalEnum_covers (M : SignedNTM) (hM : bmPolySigned M) :
    ∃ e : ℕ, ∀ x : Word, M.gap x = bmGapEvalEnum e x := by
  obtain ⟨wW⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp hM.1.2
  obtain ⟨wL⟩ := hM.2
  let eW := Nat.pair (Encodable.encode wW.prog) (Nat.pair wW.coeff wW.deg)
  let eL := Nat.pair (Encodable.encode wL.prog) (Nat.pair wL.coeff wL.deg)
  refine ⟨Nat.pair eW eL, fun x => ?_⟩
  have hlen : bmLenDecode eW x = M.wLen x.length := by
    simp [bmLenDecode, eW, Nat.unpair_pair, wW.spec x]
  dsimp only [bmGapEvalEnum, eL]
  rw [Nat.unpair_pair, Nat.unpair_pair, Nat.unpair_pair]
  simp only [hlen, sum_wordsOfLen]
  unfold SignedNTM.gap
  refine Finset.sum_congr rfl fun w _ => ?_
  have hwTake : (List.ofFn w).take (M.wLen x.length) = List.ofFn w := by
    simp [List.take_of_length_le]
  have hev := wL.spec (pairWord x (List.ofFn w))
  simp only [fstWord_pairWord, sndWord_pairWord, hwTake] at hev
  rw [show BinaryMachine.decodeProgram (Encodable.encode wL.prog) = wL.prog by simp, hev]
  simp [decSign_encSign]

private def kst92BMDiagLang (x : Word) : Prop :=
  let e := x.length / 3
  if x.length % 3 = 0 then bmGapEvalEnum e x ≤ 0
  else if x.length % 3 = 1 then bmGapEvalEnum e x ≠ 0
  else bmGapEvalEnum e x % 2 = 0

/-- **Cantor Anti-Collapse Across All `bmClockedGapPBasis` Counting Classes
(`kst92_bmClockedGapPBasis_classes_anti_collapse`):**
Explicit diagonalization proves that `bmClockedGapPBasis` does not collapse `GapP`, `PP`, `C=P`,
`⊕P`, `LWPP`, `SPP`, or `DetP` to arbitrary functions or languages. -/
theorem kst92_bmClockedGapPBasis_classes_anti_collapse :
    ∃ (g_diag : Word → ℤ) (L_diag : Word → Prop),
      ¬ InGapP' bmClockedGapPBasis g_diag ∧
      ¬ InPP' bmClockedGapPBasis L_diag ∧
      ¬ InCEqP' bmClockedGapPBasis L_diag ∧
      ¬ InParityP' bmClockedGapPBasis L_diag ∧
      ¬ InLWPP' bmClockedGapPBasis L_diag ∧
      ¬ InSPP' bmClockedGapPBasis L_diag ∧
      ¬ InDetP' bmClockedGapPBasis L_diag := by
  let g_diag : Word → ℤ := fun x => if bmGapEvalEnum x.length x ≤ 0 then 1 else 0
  have hg : ¬ InGapP' bmClockedGapPBasis g_diag := by
    rintro ⟨M, hM, hMg⟩
    obtain ⟨e, he⟩ := bmGapEvalEnum_covers M hM
    have h1 := hMg (List.replicate e true)
    rw [he] at h1
    dsimp only [g_diag] at h1
    simp only [List.length_replicate] at h1
    split_ifs at h1 <;> omega
  have hPP : ¬ InPP' bmClockedGapPBasis kst92BMDiagLang := by
    rintro ⟨f, ⟨M, hM, hMf⟩, hSpec⟩
    obtain ⟨e, he⟩ := bmGapEvalEnum_covers M hM
    let x := List.replicate (3 * e) true
    have hxMod : x.length % 3 = 0 := by simp [x]
    have hxDiv : x.length / 3 = e := by simp [x]
    have hs := hSpec x
    have hf : f x = bmGapEvalEnum e x := by rw [← hMf x, he x]
    dsimp only [kst92BMDiagLang] at hs
    simp only [hxMod, ↓reduceIte, hxDiv, hf] at hs
    omega
  have hCEq : ¬ InCEqP' bmClockedGapPBasis kst92BMDiagLang := by
    rintro ⟨f, ⟨M, hM, hMf⟩, hSpec⟩
    obtain ⟨e, he⟩ := bmGapEvalEnum_covers M hM
    let x := List.replicate (3 * e + 1) true
    have hxMod : x.length % 3 = 1 := by simp [x]
    have hxDiv : x.length / 3 = e := by simp [x]; omega
    have hs := hSpec x
    have hf : f x = bmGapEvalEnum e x := by rw [← hMf x, he x]
    dsimp only [kst92BMDiagLang] at hs
    simp only [hxMod, (by decide : (1 : ℕ) ≠ 0), ↓reduceIte, hxDiv, hf] at hs
    have h0 : bmGapEvalEnum e x = 0 := by
      by_contra hne
      exact hne (hs.mp hne)
    exact (hs.mpr h0) h0
  have hPar : ¬ InParityP' bmClockedGapPBasis kst92BMDiagLang := by
    rintro ⟨f, ⟨M, hM, hMf⟩, hSpec⟩
    obtain ⟨e, he⟩ := bmGapEvalEnum_covers M hM
    let x := List.replicate (3 * e + 2) true
    have hxMod : x.length % 3 = 2 := by simp [x]
    have hxDiv : x.length / 3 = e := by simp [x]; omega
    have hs := hSpec x
    have hf : f x = bmGapEvalEnum e x := by rw [← hMf x, he x]
    dsimp only [kst92BMDiagLang] at hs
    simp only [hxMod, (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1),
      ↓reduceIte, hxDiv, hf] at hs
    omega
  have hLWPP : ¬ InLWPP' bmClockedGapPBasis kst92BMDiagLang := by
    rintro ⟨f, h, hf, _, hpos, hSpec⟩
    apply hPP
    refine ⟨f, hf, fun x => ?_⟩
    by_cases hx : kst92BMDiagLang x
    · have hgt : (0 : ℤ) < (h x.length : ℤ) := Int.natCast_pos.mpr (hpos x.length)
      exact ⟨fun _ => (hSpec x).1 hx ▸ hgt, fun _ => hx⟩
    · exact ⟨fun h1 => absurd h1 hx, fun hgt => by rw [(hSpec x).2 hx] at hgt; exact absurd hgt (lt_irrefl 0)⟩
  have hSPP : ¬ InSPP' bmClockedGapPBasis kst92BMDiagLang := by
    rintro ⟨f, hf, hSpec⟩
    exact hLWPP ⟨f, fun _ => 1, hf, bmClockedGapPBasis.polyTarget_one, fun _ => Nat.one_pos, hSpec⟩
  have hDetP : ¬ InDetP' bmClockedGapPBasis kst92BMDiagLang := by
    rintro ⟨M, hM, _, hSpec⟩
    exact hSPP ⟨M.gap, ⟨M, hM, fun _ => rfl⟩, hSpec⟩
  exact ⟨g_diag, kst92BMDiagLang, hg, hPP, hCEq, hPar, hLWPP, hSPP, hDetP⟩

/-- Language-only non-collapse corollary for `bmClockedGapPBasis`. -/
theorem kst92_bmClockedGapPBasis_not_collapse :
    ∃ L : Word → Prop,
      ¬ InPP' bmClockedGapPBasis L ∧ ¬ InCEqP' bmClockedGapPBasis L ∧
      ¬ InParityP' bmClockedGapPBasis L ∧ ¬ InLWPP' bmClockedGapPBasis L ∧
      ¬ InSPP' bmClockedGapPBasis L ∧ ¬ InDetP' bmClockedGapPBasis L :=
  let ⟨_, L, _, hPP, hCEq, hPar, hLWPP, hSPP, hDetP⟩ := kst92_bmClockedGapPBasis_classes_anti_collapse
  ⟨L, hPP, hCEq, hPar, hLWPP, hSPP, hDetP⟩

/-- Explicit Cantor diagonal target `ℕ → ℕ` escaping `bmClockedGapPBasis.PolyTarget`. -/
def kst92BMDiagTarget (n : ℕ) : ℕ :=
  let code := (Nat.unpair n).1
  let c := (Nat.unpair (Nat.unpair n).2).1
  let k := (Nat.unpair (Nat.unpair n).2).2
  match evalTransducer (BinaryMachine.decodeProgram code) (List.replicate n true)
      (c * (n + 1) ^ k) with
  | some w => bitsToNat w + 1
  | none => 1

/-- **Anti-Collapse for `bmClockedGapPBasis.PolyTarget` (`kst92_bmClockedGapPBasis_target_not_collapse`):**
There exists an explicit `ℕ → ℕ` target function outside `bmClockedGapPBasis.PolyTarget`. -/
theorem kst92_bmClockedGapPBasis_target_not_collapse :
    ∃ h : ℕ → ℕ, ¬ bmClockedGapPBasis.PolyTarget h := by
  refine ⟨kst92BMDiagTarget, fun ⟨_, _, _, wBM⟩ => ?_⟩
  rcases wBM with ⟨w⟩
  let n := Nat.pair (Encodable.encode w.prog) (Nat.pair w.coeff w.deg)
  have hev : evalTransducer (BinaryMachine.decodeProgram (Nat.unpair n).1) (List.replicate n true)
      ((Nat.unpair (Nat.unpair n).2).1 * (n + 1) ^ (Nat.unpair (Nat.unpair n).2).2) =
      some (natToBin (kst92BMDiagTarget n)) := by
    simpa [n] using w.spec (List.replicate n true)
  have hEq : kst92BMDiagTarget n = bitsToNat (natToBin (kst92BMDiagTarget n)) + 1 := by
    conv_lhs => unfold kst92BMDiagTarget
    dsimp only
    rw [hev]
  rw [bitsToNat_natToBin] at hEq
  omega

private def evalTreeCode (qRem : ℕ) (evalNode : Word → Word) (A : Word → Bool) (pfx : Word) : ℤ :=
  match qRem with
  | 0 => (decSign (evalNode pfx).tail).toInt
  | k + 1 =>
      let node := evalNode pfx
      if node.headD false then (decSign node.tail).toInt
      else evalTreeCode k evalNode A (pfx ++ [A node.tail])

private theorem evalTreeCode_eq {qRem : ℕ} (t : OracleQueryTree qRem)
    (evalNode : Word → Word) (A : Word → Bool) (pfx : Word)
    (hEq : ∀ suf, evalNode (pfx ++ suf) = nodeAtTree t suf) :
    evalTreeCode qRem evalNode A pfx = (t.eval A).toInt := by
  induction t generalizing pfx with
  | leaf s =>
      have h0 : evalNode pfx = true :: encSign s := by simpa [nodeAtTree] using hEq []
      cases ‹ℕ› <;> simp [evalTreeCode, h0, OracleQueryTree.eval, decSign_encSign]
  | branch q onFalse onTrue ihF ihT =>
      have h0 : evalNode pfx = false :: q := by simpa [nodeAtTree] using hEq []
      simp only [evalTreeCode, h0, List.headD_cons, Bool.false_eq_true, ↓reduceIte,
        List.tail_cons, OracleQueryTree.eval]
      cases hAq : A q with
      | false =>
          exact ihF (pfx ++ [false]) fun suf => by
            rw [List.append_assoc]; simpa [nodeAtTree, hAq] using hEq ([false] ++ suf)
      | true =>
          exact ihT (pfx ++ [true]) fun suf => by
            rw [List.append_assoc]; simpa [nodeAtTree, hAq] using hEq ([true] ++ suf)

private def evalNodeOf (codeT cT kT : ℕ) (x w pfx : Word) : Word :=
  let arg := pairWord x (pairWord w pfx)
  (evalTransducer (BinaryMachine.decodeProgram codeT) arg (cT * (arg.length + 1) ^ kT)).getD []

private noncomputable def bmOracleGapEnum (A : Word → Prop) (e : ℕ) (x : Word) : ℤ :=
  let p1 := Nat.unpair e; let p2 := Nat.unpair p1.2
  let eW := p1.1; let eQ := p2.1; let eT := p2.2
  let codeT := (Nat.unpair eT).1; let cT := (Nat.unpair (Nat.unpair eT).2).1
  let kT := (Nat.unpair (Nat.unpair eT).2).2
  let w := bmLenDecode eW x; let q := bmLenDecode eQ x
  ((wordsOfLen w).map fun ww => (evalTreeCode q (evalNodeOf codeT cT kT x ww) (oracleBool A) [] : ℤ)).sum

private theorem bmOracleGapEnum_covers (A : Word → Prop) (N : OracleSignedNTM)
    (hN : bmClockedGapPBasis.PolyOracle N) :
    ∃ e : ℕ, ∀ x : Word, N.gap (oracleBool A) x = bmOracleGapEnum A e x := by
  rcases hN with ⟨hwN, hqN, _, htreeBM⟩
  obtain ⟨wW⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp hwN.2
  obtain ⟨wQ⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp hqN.2
  rcases htreeBM with ⟨wT⟩
  let eW := Nat.pair (Encodable.encode wW.prog) (Nat.pair wW.coeff wW.deg)
  let eQ := Nat.pair (Encodable.encode wQ.prog) (Nat.pair wQ.coeff wQ.deg)
  let eT := Nat.pair (Encodable.encode wT.prog) (Nat.pair wT.coeff wT.deg)
  refine ⟨Nat.pair eW (Nat.pair eQ eT), fun x => ?_⟩
  have hw : bmLenDecode eW x = N.wLen x.length := by simp [bmLenDecode, eW, Nat.unpair_pair, wW.spec x]
  have hq : bmLenDecode eQ x = N.qLen x.length := by simp [bmLenDecode, eQ, Nat.unpair_pair, wQ.spec x]
  have hSum := sum_wordsOfLen (N.wLen x.length) (fun ww =>
    (evalTreeCode (N.qLen x.length) (evalNodeOf (Encodable.encode wT.prog) wT.coeff wT.deg x ww)
      (oracleBool A) [] : ℤ))
  dsimp only [bmOracleGapEnum]
  rw [Nat.unpair_pair, Nat.unpair_pair, Nat.unpair_pair, Nat.unpair_pair]
  simp only [hw, hq, hSum]
  unfold OracleSignedNTM.gap
  refine Finset.sum_congr rfl fun w _ => ?_
  symm
  refine evalTreeCode_eq (N.tree x (List.ofFn w)) _ (oracleBool A) [] fun suf => ?_
  have hev := wT.spec (pairWord x (pairWord (List.ofFn w) suf))
  rw [nodeAtTree_congr_fst N (fstWord_pairWord _ _), sndWord_pairWord, fstWord_pairWord, sndWord_pairWord] at hev
  rw [List.take_of_length_le (by simp)] at hev
  dsimp only [evalNodeOf]
  simp only [List.nil_append, show BinaryMachine.decodeProgram (Encodable.encode wT.prog) = wT.prog by simp,
    hev, Option.getD_some]

/-- Universal countable diagonalization helper for oracle gap functions over
`bmClockedGapPBasis.PolyOracle`. -/
theorem kst92_bmPolyOracle_not_collapse (A : Word → Prop) :
    ∃ g : Word → ℤ, ¬ ∃ N : OracleSignedNTM,
      bmClockedGapPBasis.PolyOracle N ∧ ∀ x : Word, N.gap (oracleBool A) x = g x := by
  refine ⟨fun x => if bmOracleGapEnum A x.length x = 0 then 1 else 0, ?_⟩
  rintro ⟨N, hN, hNg⟩
  obtain ⟨e, he⟩ := bmOracleGapEnum_covers A N hN
  have h1 := hNg (List.replicate e true)
  rw [he] at h1
  simp only [List.length_replicate] at h1
  split_ifs at h1 <;> omega

end ClockedGapPBasisAndPhysicalBM

/-! ## Section 4: Clocked KST92 Lowness, `bmKSTGraphBasis`, & `PP^{GI} = PP` -/

section ClockedKST92LownessAndGraphs

/-- Clocked `GapP^A` relative to `ℬ : ClockedGapPBasis`. -/
def InGapPOracle' (ℬ : ClockedGapPBasis) (A : Word → Prop) (f : Word → ℤ) : Prop :=
  ∃ N : OracleSignedNTM, ℬ.PolyOracle N ∧ ∀ x : Word, N.gap (oracleBool A) x = f x

/-- Clocked `PP^A` relative to `ℬ : ClockedGapPBasis`. -/
def InPPOracle' (ℬ : ClockedGapPBasis) (A : Word → Prop) (L : Word → Prop) : Prop :=
  ∃ f : Word → ℤ, InGapPOracle' ℬ A f ∧ ∀ x : Word, L x ↔ 0 < f x

/-- Clocked `C=P^A` relative to `ℬ : ClockedGapPBasis`. -/
def InCEqPOracle' (ℬ : ClockedGapPBasis) (A : Word → Prop) (L : Word → Prop) : Prop :=
  ∃ f : Word → ℤ, InGapPOracle' ℬ A f ∧ ∀ x : Word, L x ↔ f x = 0

/-- Clocked `SPP^A` relative to `ℬ : ClockedGapPBasis`. -/
def InSPPOracle' (ℬ : ClockedGapPBasis) (A : Word → Prop) (L : Word → Prop) : Prop :=
  ∃ f : Word → ℤ, InGapPOracle' ℬ A f ∧ ∀ x : Word, (L x → f x = 1) ∧ (¬ L x → f x = 0)

/-- Clocked `LWPP^A` relative to `ℬ : ClockedGapPBasis`. -/
def InLWPPOracle' (ℬ : ClockedGapPBasis) (A : Word → Prop) (L : Word → Prop) : Prop :=
  ∃ (f : Word → ℤ) (h : ℕ → ℕ),
    InGapPOracle' ℬ A f ∧ ℬ.PolyTarget h ∧ (∀ ℓ, 0 < h ℓ) ∧
      ∀ x : Word, (L x → f x = (h x.length : ℤ)) ∧ (¬ L x → f x = 0)

/-- Clocked `⊕P^A` relative to `ℬ : ClockedGapPBasis`. -/
def InParityPOracle' (ℬ : ClockedGapPBasis) (A : Word → Prop) (L : Word → Prop) : Prop :=
  ∃ f : Word → ℤ, InGapPOracle' ℬ A f ∧ ∀ x : Word, L x ↔ f x % 2 ≠ 0

/-- Clocked polynomial-time adaptive Turing reduction `L ≤_T^p A` relative to `ℬ`. -/
def PolyTuringRed' (ℬ : ClockedGapPBasis) (L A : Word → Prop) : Prop :=
  ∃ N : OracleSignedNTM, ℬ.PolyOracle N ∧ (∀ n, N.wLen n = 0) ∧
    ∀ x : Word, (L x → N.gap (oracleBool A) x = 1) ∧ (¬ L x → N.gap (oracleBool A) x = 0)

private theorem inGapP_subset_inGapPOracle' {ℬ : ClockedGapPBasis} {A : Word → Prop} {f : Word → ℤ}
    (hf : InGapP' ℬ f) : InGapPOracle' ℬ A f :=
  let ⟨M, hM, hEq⟩ := hf
  ⟨M.toOracle, ℬ.poly_toOracle hM, fun x => by rw [SignedNTM.toOracle_gap, hEq x]⟩

private theorem inPP_subset_inPPOracle' {ℬ : ClockedGapPBasis} {A L : Word → Prop} (hL : InPP' ℬ L) :
    InPPOracle' ℬ A L :=
  let ⟨f, hf, hS⟩ := hL; ⟨f, inGapP_subset_inGapPOracle' hf, hS⟩

private theorem inCEqP_subset_inCEqPOracle' {ℬ : ClockedGapPBasis} {A L : Word → Prop} (hL : InCEqP' ℬ L) :
    InCEqPOracle' ℬ A L :=
  let ⟨f, hf, hS⟩ := hL; ⟨f, inGapP_subset_inGapPOracle' hf, hS⟩

private theorem inSPP_subset_inSPPOracle' {ℬ : ClockedGapPBasis} {A L : Word → Prop} (hL : InSPP' ℬ L) :
    InSPPOracle' ℬ A L :=
  let ⟨f, hf, hS⟩ := hL; ⟨f, inGapP_subset_inGapPOracle' hf, hS⟩

private theorem inLWPP_subset_inLWPPOracle' {ℬ : ClockedGapPBasis} {A L : Word → Prop} (hL : InLWPP' ℬ L) :
    InLWPPOracle' ℬ A L :=
  let ⟨f, h, hf, hT, hp, hS⟩ := hL; ⟨f, h, inGapP_subset_inGapPOracle' hf, hT, hp, hS⟩

private theorem inParityP_subset_inParityPOracle' {ℬ : ClockedGapPBasis} {A L : Word → Prop}
    (hL : InParityP' ℬ L) : InParityPOracle' ℬ A L :=
  let ⟨f, hf, hS⟩ := hL; ⟨f, inGapP_subset_inGapPOracle' hf, hS⟩

private theorem polyTuringRed'_subset_inLWPPOracle {ℬ : ClockedGapPBasis} {L A : Word → Prop}
    (hRed : PolyTuringRed' ℬ L A) : InSPPOracle' ℬ A L ∧ InLWPPOracle' ℬ A L :=
  let ⟨N, hN, _, hS⟩ := hRed
  ⟨⟨N.gap (oracleBool A), ⟨N, hN, fun _ => rfl⟩, hS⟩,
   ⟨N.gap (oracleBool A), fun _ => 1, ⟨N, hN, fun _ => rfl⟩, ℬ.polyTarget_one, fun _ => Nat.one_pos, hS⟩⟩

private noncomputable def bmOracleDiagLang (A : Word → Prop) (x : Word) : Prop :=
  let e := x.length / 3
  if x.length % 3 = 0 then bmOracleGapEnum A e x ≤ 0
  else if x.length % 3 = 1 then bmOracleGapEnum A e x ≠ 0
  else bmOracleGapEnum A e x % 2 = 0

/-- **Oracle Anti-Collapse (`kst92_bmClockedGapPBasis_oracle_not_collapse`):**
For every oracle `A : Word → Prop`, explicit Cantor diagonalization produces `L` outside
`PP^A`, `C=P^A`, `⊕P^A`, `LWPP^A`, `SPP^A`, and `P^A` over `bmClockedGapPBasis`. -/
theorem kst92_bmClockedGapPBasis_oracle_not_collapse (A : Word → Prop) :
    ∃ L : Word → Prop,
      ¬ InPPOracle' bmClockedGapPBasis A L ∧ ¬ InCEqPOracle' bmClockedGapPBasis A L ∧
      ¬ InParityPOracle' bmClockedGapPBasis A L ∧ ¬ InLWPPOracle' bmClockedGapPBasis A L ∧
      ¬ InSPPOracle' bmClockedGapPBasis A L ∧ ¬ PolyTuringRed' bmClockedGapPBasis L A := by
  have hPP : ¬ InPPOracle' bmClockedGapPBasis A (bmOracleDiagLang A) := by
    rintro ⟨f, ⟨N, hN, hNf⟩, hSpec⟩
    obtain ⟨e, he⟩ := bmOracleGapEnum_covers A N hN
    let x := List.replicate (3 * e) true
    have hs := hSpec x; have hf : f x = bmOracleGapEnum A e x := by rw [← hNf x, he x]
    dsimp only [bmOracleDiagLang] at hs
    simp only [show x.length % 3 = 0 by simp [x], ↓reduceIte, show x.length / 3 = e by simp [x], hf] at hs
    omega
  have hCEq : ¬ InCEqPOracle' bmClockedGapPBasis A (bmOracleDiagLang A) := by
    rintro ⟨f, ⟨N, hN, hNf⟩, hSpec⟩
    obtain ⟨e, he⟩ := bmOracleGapEnum_covers A N hN
    let x := List.replicate (3 * e + 1) true
    have hs := hSpec x; have hf : f x = bmOracleGapEnum A e x := by rw [← hNf x, he x]
    dsimp only [bmOracleDiagLang] at hs
    simp only [show x.length % 3 = 1 by simp [x], (by decide : (1 : ℕ) ≠ 0), ↓reduceIte,
      show x.length / 3 = e by simp [x]; omega, hf] at hs
    have h0 : bmOracleGapEnum A e x = 0 := by by_contra hne; exact hne (hs.mp hne)
    exact (hs.mpr h0) h0
  have hPar : ¬ InParityPOracle' bmClockedGapPBasis A (bmOracleDiagLang A) := by
    rintro ⟨f, ⟨N, hN, hNf⟩, hSpec⟩
    obtain ⟨e, he⟩ := bmOracleGapEnum_covers A N hN
    let x := List.replicate (3 * e + 2) true
    have hs := hSpec x; have hf : f x = bmOracleGapEnum A e x := by rw [← hNf x, he x]
    dsimp only [bmOracleDiagLang] at hs
    simp only [show x.length % 3 = 2 by simp [x], (by decide : (2 : ℕ) ≠ 0),
      (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, show x.length / 3 = e by simp [x]; omega, hf] at hs
    omega
  have hLWPP : ¬ InLWPPOracle' bmClockedGapPBasis A (bmOracleDiagLang A) := by
    rintro ⟨f, h, hf, _, hpos, hSpec⟩; apply hPP; refine ⟨f, hf, fun x => ?_⟩
    by_cases hx : bmOracleDiagLang A x
    · exact ⟨fun _ => (hSpec x).1 hx ▸ Int.natCast_pos.mpr (hpos x.length), fun _ => hx⟩
    · exact ⟨fun h1 => absurd h1 hx, fun hgt => by rw [(hSpec x).2 hx] at hgt; exact absurd hgt (lt_irrefl 0)⟩
  have hSPP : ¬ InSPPOracle' bmClockedGapPBasis A (bmOracleDiagLang A) := fun ⟨f, hf, hSpec⟩ =>
    hLWPP ⟨f, fun _ => 1, hf, bmClockedGapPBasis.polyTarget_one, fun _ => Nat.one_pos, hSpec⟩
  have hRed : ¬ PolyTuringRed' bmClockedGapPBasis (bmOracleDiagLang A) A := fun hR =>
    hSPP (polyTuringRed'_subset_inLWPPOracle hR).1
  exact ⟨bmOracleDiagLang A, hPP, hCEq, hPar, hLWPP, hSPP, hRed⟩

private theorem polyLen_comp_envelope_basis (ℬ : ClockedGapPBasis) {p m : ℕ → ℕ}
    (hp : ℬ.PolyLen p) (hm : ℬ.PolyLen m) :
    ∃ r : ℕ → ℕ, ℬ.PolyLen r ∧ ∀ n ℓ : ℕ, ℓ ≤ m n → p ℓ ≤ r n := by
  obtain ⟨r₀, ⟨c, d, hcr⟩, _, hrm⟩ := polyBound_comp_envelope (ℬ.polyLen_bound hp) (ℬ.polyLen_bound hm)
  refine ⟨fun n => c * (n + 1) ^ d + c, ℬ.polyLen_add (ℬ.polyLen_budget c d) (ℬ.polyLen_const c), fun n ℓ hℓ => ?_⟩
  exact le_trans (hrm n ℓ hℓ) (le_trans (hcr n)
    (Nat.add_le_add_right (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.le_succ n) d)) c))

/-- **Clocked Master `GapP^A` Simulation (`clocked_kst92_gapPOracle_scaled_in_gapP`):**
Every `GapP^A` function for `A ∈ InLWPP' ℬ` equals `(S |x|)⁻¹ · g_sim x` for `g_sim ∈ GapP`
and positive `PolyTarget` scaling factor `S`. -/
theorem clocked_kst92_gapPOracle_scaled_in_gapP {ℬ : ClockedGapPBasis} {A : Word → Prop} (hA : InLWPP' ℬ A)
    {g : Word → ℤ} (hg : InGapPOracle' ℬ A g) :
    ∃ (g_sim : Word → ℤ) (S : ℕ → ℕ),
      InGapP' ℬ g_sim ∧ ℬ.PolyTarget S ∧ (∀ ℓ, 0 < S ℓ) ∧ ∀ x : Word, g_sim x = (S x.length : ℤ) * g x := by
  obtain ⟨f, h, ⟨F, hFPoly, hFGap⟩, hTarget, hPos, hSpec⟩ := hA
  obtain ⟨N, hNPoly, hNGap⟩ := hg
  obtain ⟨b, hbLen, hbBound⟩ := ℬ.polyTarget_bound hTarget
  obtain ⟨hN_w, hN_q, hN_m⟩ := ℬ.polyOracle_bounds hNPoly
  obtain ⟨rB, hrBLen, hrBBound⟩ := polyLen_comp_envelope_basis ℬ hbLen hN_m
  obtain ⟨wFMax, hwFLen, hwFBound⟩ := polyLen_comp_envelope_basis ℬ (ℬ.polySigned_wLen hFPoly) hN_m
  let bH : ℕ → ℕ := fun n => (N.mLen n + 1) * rB n
  have hbHLen : ℬ.PolyLen bH := ℬ.polyLen_mul (ℬ.polyLen_add hN_m (ℬ.polyLen_const 1)) hrBLen
  have hbHPoly : PolyBound bH := ℬ.polyLen_bound hbHLen
  have hwFPoly : PolyBound wFMax := ℬ.polyLen_bound hwFLen
  have hHBound : ∀ n, uniformTarget h (N.mLen n) ≤ 2 ^ bH n := fun n => by
    unfold uniformTarget
    calc ∏ ℓ ∈ Finset.range (N.mLen n + 1), h ℓ
        ≤ ∏ _ℓ ∈ Finset.range (N.mLen n + 1), 2 ^ rB n := Finset.prod_le_prod fun ℓ hℓ =>
          le_trans (hbBound ℓ) (Nat.pow_le_pow_right (by omega)
            (hrBBound n ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))))
      _ = 2 ^ bH n := by simp [← pow_mul, mul_comm, bH]
  have hwFWord : ∀ n, ∀ y : Word, y.length ≤ N.mLen n → F.wLen y.length ≤ wFMax n :=
    fun n y hy => hwFBound n y.length hy
  let M_sim := elimOracleNTM N F h bH wFMax hbHPoly hwFPoly
  have hMPoly : ℬ.PolySigned M_sim :=
    ℬ.poly_oracle_elim N F h bH wFMax hbHPoly hwFPoly hNPoly hFPoly hTarget hbHLen hwFLen hHBound hwFWord
  have hFA : ∀ (x y : Word), y.length ≤ N.mLen x.length →
      F.gap y = if oracleBool A y then (h y.length : ℤ) else 0 := fun _ y _ => by
    rw [hFGap y]
    by_cases hy : A y
    · simp [(oracleBool_eq_true_iff A y).mpr hy, (hSpec y).1 hy]
    · simp [(oracleBool_eq_false_iff A y).mpr hy, (hSpec y).2 hy]
  let S : ℕ → ℕ := fun n => (∏ ℓ ∈ Finset.range (N.mLen n + 1), h ℓ) ^ N.qLen n
  refine ⟨M_sim.gap, S, ⟨M_sim, hMPoly, fun _ => rfl⟩, ℬ.polyTarget_uniform_pow hTarget hN_m hN_q,
    fun n => pow_pos (uniformTarget_pos hPos (N.mLen n)) _, fun x => ?_⟩
  rw [elimOracleNTM_gap N F h bH wFMax hbHPoly hwFPoly hHBound hwFWord x (oracleBool A) (hFA x), hNGap x]
  simp [S, uniformTarget]

/-- **Clocked `SPP` Lowness for `GapP` (`clocked_kst92_SPP_low_for_GapP`):** `GapP^A = GapP`. -/
theorem clocked_kst92_SPP_low_for_GapP {ℬ : ClockedGapPBasis} {A : Word → Prop} (hA : InSPP' ℬ A)
    {g : Word → ℤ} (hg : InGapPOracle' ℬ A g) : InGapP' ℬ g := by
  obtain ⟨f, ⟨F, hFPoly, hFGap⟩, hSpec⟩ := hA
  obtain ⟨N, hNPoly, hNGap⟩ := hg
  obtain ⟨_, _, hN_m⟩ := ℬ.polyOracle_bounds hNPoly
  obtain ⟨wFMax, hwFLen, hwFBound⟩ := polyLen_comp_envelope_basis ℬ (ℬ.polySigned_wLen hFPoly) hN_m
  let h1 : ℕ → ℕ := fun _ => 1; let bH : ℕ → ℕ := fun _ => 0
  have hbHLen : ℬ.PolyLen bH := ℬ.polyLen_const 0
  have hbHPoly : PolyBound bH := ℬ.polyLen_bound hbHLen
  have hwFPoly : PolyBound wFMax := ℬ.polyLen_bound hwFLen
  have hHBound : ∀ n, uniformTarget h1 (N.mLen n) ≤ 2 ^ bH n := fun n => by simp [uniformTarget, h1, bH]
  have hwFWord : ∀ n, ∀ y : Word, y.length ≤ N.mLen n → F.wLen y.length ≤ wFMax n :=
    fun n y hy => hwFBound n y.length hy
  let M_sim := elimOracleNTM N F h1 bH wFMax hbHPoly hwFPoly
  refine ⟨M_sim, ℬ.poly_oracle_elim N F h1 bH wFMax hbHPoly hwFPoly hNPoly hFPoly
    ℬ.polyTarget_one hbHLen hwFLen hHBound hwFWord, fun x => ?_⟩
  have hFA : ∀ y : Word, y.length ≤ N.mLen x.length →
      F.gap y = if oracleBool A y then (h1 y.length : ℤ) else 0 := fun y _ => by
    rw [hFGap y]; by_cases hy : A y
    · simp [(oracleBool_eq_true_iff A y).mpr hy, h1, (hSpec y).1 hy]
    · simp [(oracleBool_eq_false_iff A y).mpr hy, (hSpec y).2 hy]
  have hSim := elimOracleNTM_gap N F h1 bH wFMax hbHPoly hwFPoly hHBound hwFWord x (oracleBool A) hFA
  simpa [uniformTarget, h1] using hSim.trans (congrArg _ (hNGap x))

private theorem inSPP'_subset_inLWPP' {ℬ : ClockedGapPBasis} {A : Word → Prop} (hA : InSPP' ℬ A) :
    InLWPP' ℬ A :=
  let ⟨f, hf, hS⟩ := hA; ⟨f, fun _ => 1, hf, ℬ.polyTarget_one, fun _ => Nat.one_pos, hS⟩

/-- **Clocked `LWPP` Lowness (`clocked_kst92_LWPP_low_for_PP_and_CEqP`):**
Every `A ∈ InLWPP' ℬ` is low for `PP`, `C=P`, and `LWPP`. -/
theorem clocked_kst92_LWPP_low_for_PP_and_CEqP {ℬ : ClockedGapPBasis} (A : Word → Prop) (hA : InLWPP' ℬ A) :
    InPPOracle' ℬ A = InPP' ℬ ∧ InCEqPOracle' ℬ A = InCEqP' ℬ ∧ InLWPPOracle' ℬ A = InLWPP' ℬ := by
  refine ⟨funext fun L => propext ⟨?_, inPP_subset_inPPOracle'⟩,
    funext fun L => propext ⟨?_, inCEqP_subset_inCEqPOracle'⟩,
    funext fun L => propext ⟨?_, inLWPP_subset_inLWPPOracle'⟩⟩
  · rintro ⟨g, hg, hS⟩
    obtain ⟨gs, S, hgs, _, hSp, hEq⟩ := clocked_kst92_gapPOracle_scaled_in_gapP hA hg
    exact ⟨gs, hgs, fun x => by
      rw [hS x, hEq x]; exact (mul_pos_iff_of_pos_left (Int.natCast_pos.mpr (hSp x.length))).symm⟩
  · rintro ⟨g, hg, hS⟩
    obtain ⟨gs, S, hgs, _, hSp, hEq⟩ := clocked_kst92_gapPOracle_scaled_in_gapP hA hg
    refine ⟨gs, hgs, fun x => ?_⟩
    have hSne : (S x.length : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (hSp x.length))
    rw [hS x, hEq x]; exact ⟨fun h0 => by rw [h0, mul_zero], fun h0 => (mul_eq_zero.mp h0).resolve_left hSne⟩
  · rintro ⟨g, hL, hg, hLT, hLp, hS⟩
    obtain ⟨gs, S, hgs, hST, hSp, hEq⟩ := clocked_kst92_gapPOracle_scaled_in_gapP hA hg
    exact ⟨gs, fun ℓ => S ℓ * hL ℓ, hgs, ℬ.polyTarget_mul hST hLT,
      fun ℓ => Nat.mul_pos (hSp ℓ) (hLp ℓ), fun x =>
      ⟨fun hx => by rw [hEq x, (hS x).1 hx, Nat.cast_mul],
       fun hx => by rw [hEq x, (hS x).2 hx, mul_zero]⟩⟩

/-- **Clocked `SPP` Lowness (`clocked_kst92_SPP_low_for_SPP_and_ParityP`):**
Every `A ∈ InSPP' ℬ` is low for `SPP`, `⊕P`, `PP`, and `C=P`. -/
theorem clocked_kst92_SPP_low_for_SPP_and_ParityP {ℬ : ClockedGapPBasis} (A : Word → Prop) (hA : InSPP' ℬ A) :
    InSPPOracle' ℬ A = InSPP' ℬ ∧ InParityPOracle' ℬ A = InParityP' ℬ ∧
      InPPOracle' ℬ A = InPP' ℬ ∧ InCEqPOracle' ℬ A = InCEqP' ℬ :=
  ⟨funext fun _ => propext
      ⟨fun ⟨g, hg, hS⟩ => ⟨g, clocked_kst92_SPP_low_for_GapP hA hg, hS⟩, inSPP_subset_inSPPOracle'⟩,
   funext fun _ => propext
      ⟨fun ⟨g, hg, hS⟩ => ⟨g, clocked_kst92_SPP_low_for_GapP hA hg, hS⟩,
       inParityP_subset_inParityPOracle'⟩,
   (clocked_kst92_LWPP_low_for_PP_and_CEqP A (inSPP'_subset_inLWPP' hA)).1,
   (clocked_kst92_LWPP_low_for_PP_and_CEqP A (inSPP'_subset_inLWPP' hA)).2.1⟩

/-- Standard inclusion `DetP ⊆ SPP ⊆ LWPP ∩ ⊕P ∩ C=P ∩ PP` over any `ClockedGapPBasis`. -/
theorem clocked_kst92_inDetP_subset_inPP {ℬ : ClockedGapPBasis} {L : Word → Prop} (hL : InDetP' ℬ L) :
    InSPP' ℬ L ∧ InLWPP' ℬ L ∧ InParityP' ℬ L ∧ InCEqP' ℬ L ∧ InPP' ℬ L := by
  obtain ⟨M, hM, _, hS⟩ := hL
  have hSPP : InSPP' ℬ L := ⟨M.gap, ⟨M, hM, fun _ => rfl⟩, hS⟩
  have hLWPP := inSPP'_subset_inLWPP' hSPP
  have hPar : InParityP' ℬ L := ⟨M.gap, ⟨M, hM, fun _ => rfl⟩, fun x =>
    ⟨fun hx => by rw [(hS x).1 hx]; decide, fun hne => by by_contra hnx; rw [(hS x).2 hnx] at hne; simp at hne⟩⟩
  have hCEq : InCEqP' ℬ L := ⟨fun x => 1 - M.gap x,
    ⟨SignedNTM.one.sub M, ℬ.poly_add ℬ.poly_one (ℬ.poly_neg hM), fun x => by simp [SignedNTM.gap_sub]⟩,
    fun x => ⟨fun hx => by dsimp only; rw [(hS x).1 hx]; simp,
      fun h0 => by dsimp only at h0; by_contra hnx; rw [(hS x).2 hnx] at h0; simp at h0⟩⟩
  have hPP : InPP' ℬ L := ⟨M.gap, ⟨M, hM, fun _ => rfl⟩, fun x =>
    ⟨fun hx => by rw [(hS x).1 hx]; decide, fun hlt => by by_contra hnx; rw [(hS x).2 hnx] at hlt; simp at hlt⟩⟩
  exact ⟨hSPP, hLWPP, hPar, hCEq, hPP⟩

/-! ### Physical `BinaryMachine` Compilation of `GA`/`GI` Graphs (`bmKSTGraphBasis`) -/

private theorem core_andB {a b : Word → Bool}
    (ha : CorePolyTimeFn (fun p => [a p])) (hb : CorePolyTimeFn (fun p => [b p])) :
    CorePolyTimeFn (fun p => [a p && b p]) :=
  (core_iteBool ha hb (core_const [false])).of_eq fun p => by cases a p <;> cases b p <;> rfl

private theorem core_notB_of {a : Word → Bool} (ha : CorePolyTimeFn (fun p => [a p])) :
    CorePolyTimeFn (fun p => [!a p]) :=
  (core_iteBool ha (core_const [false]) (core_const [true])).of_eq fun p => by cases a p <;> rfl

private theorem core_allFalse_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [allFalse (f x)]) :=
  core_comp (g := fun w => [allFalse w]) core_allFalse_kst hf

private def matBitW (w nU u v : Word) : Word := getBitW w (List.replicate (u.length * nU.length) true ++ v)
private def matBitB (w nU u v : Word) : Bool := (matBitW w nU u v).headD false

private theorem matBitB_eq (w nU u v : Word) :
    matBitB w nU u v = w.getD (u.length * nU.length + v.length) false := by
  unfold matBitB matBitW; rw [getBitW_eq]; simp

private theorem core_matBitB {pw pn pu pv : Word → Word}
    (hw : CorePolyTimeFn pw) (hn : CorePolyTimeFn pn) (hu : CorePolyTimeFn pu) (hv : CorePolyTimeFn pv) :
    CorePolyTimeFn (fun p => [matBitB (pw p) (pn p) (pu p) (pv p)]) :=
  (core_comp2 core_getBitW hw (core_append (core_unaryLenMul hu hn) hv)).of_eq fun p => by
    dsimp only [matBitB, matBitW]; rw [getBitW_eq]; rfl

private def validGraphB (x : Word) : Bool :=
  let nU := unarySqrtW x
  eqLenU x (List.replicate (nU.length * nU.length) true) &&
    forAllRange nU.length fun u =>
      !(matBitB x nU u u) && forAllRange nU.length fun v => matBitB x nU u v == matBitB x nU v u

private theorem validGraphB_eq (x : Word) : validGraphB x = (decodeGraph x).isSome := by
  unfold validGraphB
  simp only [unarySqrtW_eq_replicate, eqLenU_eq_decide, List.length_replicate]
  cases hd : decodeGraph x with
  | none =>
      simp only [Option.isSome_none, Bool.eq_false_iff]
      intro ht
      simp only [Bool.and_eq_true, decide_eq_true_eq, forAllRange_eq_true_iff, Bool.not_eq_true',
        beq_iff_eq, matBitB_eq, List.length_replicate] at ht
      rcases ht with ⟨hLen, hAll⟩
      have hSymm : ∀ u v : Fin (Nat.sqrt x.length),
          x.getD (u.val * Nat.sqrt x.length + v.val) false =
            x.getD (v.val * Nat.sqrt x.length + u.val) false :=
        fun u v => (hAll u.val u.isLt).2 v.val v.isLt
      have hLoop : ∀ u : Fin (Nat.sqrt x.length),
          x.getD (u.val * Nat.sqrt x.length + u.val) false = false :=
        fun u => (hAll u.val u.isLt).1
      have hSome : decodeGraph x =
          some ⟨Nat.sqrt x.length, ⟨fun u v => x.getD (u.val * Nat.sqrt x.length + v.val) false,
            hSymm, hLoop⟩⟩ := by
        unfold decodeGraph; dsimp only
        split_ifs; rfl
      rw [hd] at hSome; cases hSome
  | some p =>
      rcases p with ⟨n, G⟩
      unfold decodeGraph at hd; dsimp only at hd
      split_ifs at hd with hLen hSymm hLoop
      simp only [Option.isSome_some, Bool.and_eq_true, decide_eq_true_eq, forAllRange_eq_true_iff,
        Bool.not_eq_true', beq_iff_eq, matBitB_eq, List.length_replicate]
      exact ⟨hLen, fun i hi => ⟨hLoop ⟨i, hi⟩, fun j hj => hSymm ⟨i, hi⟩ ⟨j, hj⟩⟩⟩

private theorem core_validGraphB : CorePolyTimeFn (fun x => [validGraphB x]) := by
  have hn := core_unarySqrtW
  let symmP : Word → Word → Bool := fun z v =>
    matBitB (fstWord z) (unarySqrtW (fstWord z)) (sndWord z) v ==
      matBitB (fstWord z) (unarySqrtW (fstWord z)) v (sndWord z)
  have hSymm : CorePolyTimeFn (fun q => [symmP (fstWord q) (sndWord q)]) :=
    core_beqBool
      (core_matBitB (core_fst_of core_fst) (core_comp hn (core_fst_of core_fst))
        (core_snd_of core_fst) core_snd)
      (core_matBitB (core_fst_of core_fst) (core_comp hn (core_fst_of core_fst))
        core_snd (core_snd_of core_fst))
  have hAllV := core_forAllRange (core_comp hn core_fst) hSymm
  let rowP : Word → Word → Bool := fun x u =>
    !(matBitB x (unarySqrtW x) u u) && forAllRange (unarySqrtW x).length (symmP (pairWord x u))
  have hRow : CorePolyTimeFn (fun z => [rowP (fstWord z) (sndWord z)]) :=
    (core_andB (core_notB_of (core_matBitB core_fst (core_comp hn core_fst) core_snd core_snd)) hAllV).of_eq
      fun z => by dsimp only [rowP, symmP]; simp [fstWord_pairWord, sndWord_pairWord]
  have hAllU := core_forAllRange hn hRow
  exact (core_andB (core_comp2_bool core_eqLenU core_id (core_unaryLenMul hn hn)) hAllU).of_eq
    fun x => by simp [validGraphB, rowP, symmP, fstWord_pairWord, sndWord_pairWord]

private theorem core_validGraphB_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [validGraphB (f x)]) :=
  core_comp (g := fun w => [validGraphB w]) core_validGraphB hf

private def findImgW (w nU u : Word) : Word :=
  forRange nU.length [] fun v st => if matBitB w nU u v then v else st

private theorem core_findImgW {pw pn pu : Word → Word}
    (hw : CorePolyTimeFn pw) (hn : CorePolyTimeFn pn) (hu : CorePolyTimeFn pu) :
    CorePolyTimeFn (fun p => findImgW (pw p) (pn p) (pu p)) := by
  let step : Word → Word → Word → Word := fun z v st =>
    if matBitB (fstWord z) (fstWord (sndWord z)) (sndWord (sndWord z)) v then v else st
  have hbody : CorePolyTimeFn (fun q => step (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    core_iteBool (core_matBitB (core_fst_of core_fst) (core_fst_of (core_snd_of core_fst))
        (core_snd_of (core_snd_of core_fst)) (core_fst_of core_snd))
      (core_fst_of core_snd) (core_snd_of core_snd)
  have hloop := core_forRange (core_fst_of core_snd) (core_const []) hbody
    (fun z _ st => st.length ≤ (fstWord (sndWord z)).length) 1 1
    (fun _ => Nat.zero_le _) (fun z k st hle hlt => by
      dsimp only [step]; split_ifs <;> [exact le_trans (by simp) (Nat.le_of_lt hlt); exact hle])
    (fun z k st hle _ => by
      have h1 := fstWord_length_le (sndWord z)
      have h2 := sndWord_length_le z
      rw [Nat.one_mul, Nat.pow_one]; omega)
  exact (core_comp hloop (core_pair hw (core_pair hn hu))).of_eq fun p => by
    simp [findImgW, step, fstWord_pairWord, sndWord_pairWord]

private def isPermMatB (nU w : Word) : Bool :=
  eqLenU w (List.replicate (nU.length * nU.length) true) &&
    forAllRange nU.length (fun u => countRangeU nU.length (fun v => matBitB w nU u v) == [true]) &&
    forAllRange nU.length (fun v => countRangeU nU.length (fun u => matBitB w nU u v) == [true])

private theorem core_isPermMatB {pn pw : Word → Word} (hn : CorePolyTimeFn pn) (hw : CorePolyTimeFn pw) :
    CorePolyTimeFn (fun p => [isPermMatB (pn p) (pw p)]) := by
  let rPred : Word → Word → Bool := fun q v => matBitB (fstWord (fstWord q)) (sndWord (fstWord q)) (sndWord q) v
  let cPred : Word → Word → Bool := fun q u => matBitB (fstWord (fstWord q)) (sndWord (fstWord q)) u (sndWord q)
  have hRowP : CorePolyTimeFn (fun p => [rPred (fstWord p) (sndWord p)]) :=
    core_matBitB (core_fst_of (core_fst_of core_fst)) (core_snd_of (core_fst_of core_fst))
      (core_snd_of core_fst) core_snd
  have hColP : CorePolyTimeFn (fun p => [cPred (fstWord p) (sndWord p)]) :=
    core_matBitB (core_fst_of (core_fst_of core_fst)) (core_snd_of (core_fst_of core_fst))
      core_snd (core_snd_of core_fst)
  have hRowRaw : CorePolyTimeFn (fun q => [countRangeU (sndWord (fstWord q)).length (rPred q) == [true]]) :=
    core_eq (core_countRangeU (core_snd_of core_fst) hRowP) (core_const [true])
  have hColRaw : CorePolyTimeFn (fun q => [countRangeU (sndWord (fstWord q)).length (cPred q) == [true]]) :=
    core_eq (core_countRangeU (core_snd_of core_fst) hColP) (core_const [true])
  have hRow : CorePolyTimeFn (fun z => [forAllRange (sndWord z).length (fun u =>
      countRangeU (sndWord z).length (fun v => matBitB (fstWord z) (sndWord z) u v) == [true])]) :=
    core_forAllRange core_snd ((core_comp hRowRaw (core_pair core_fst core_snd)).of_eq fun q =>
      congrArg (fun b => [b == [true]]) (congrArg₂ countRangeU
        (by simp only [fstWord_pairWord, sndWord_pairWord])
        (funext fun v => by simp only [rPred, fstWord_pairWord, sndWord_pairWord])))
  have hCol : CorePolyTimeFn (fun z => [forAllRange (sndWord z).length (fun v =>
      countRangeU (sndWord z).length (fun u => matBitB (fstWord z) (sndWord z) u v) == [true])]) :=
    core_forAllRange core_snd ((core_comp hColRaw (core_pair core_fst core_snd)).of_eq fun q =>
      congrArg (fun b => [b == [true]]) (congrArg₂ countRangeU
        (by simp only [fstWord_pairWord, sndWord_pairWord])
        (funext fun u => by simp only [cPred, fstWord_pairWord, sndWord_pairWord])))
  exact (core_comp (core_andB (core_andB
      (core_comp2_bool core_eqLenU core_fst (core_unaryLenMul core_snd core_snd)) hRow) hCol)
    (core_pair hw hn)).of_eq fun p => by
    simp only [isPermMatB, fstWord_pairWord, sndWord_pairWord]

private theorem isPermMatB_iff {n : ℕ} {w : Word} :
    isPermMatB (List.replicate n true) w = true ↔ (matBitsToPerm n w).isSome := by
  unfold isPermMatB
  simp only [Bool.and_eq_true, eqLenU_eq_decide, decide_eq_true_eq, List.length_replicate,
    forAllRange_eq_true_iff, beq_iff_eq, countRangeU_eq_replicate]
  constructor
  · rintro ⟨⟨hLen, hR⟩, hC⟩
    have hRow : ∀ u : Fin n, ∃ v : Fin n, w.getD (u.val * n + v.val) false = true ∧
        ∀ v' : Fin n, w.getD (u.val * n + v'.val) false = true → v' = v := fun u => by
      have hcard : (Finset.univ.filter fun v : Fin n => w.getD (u.val * n + v.val) false = true).card = 1 := by
        have hlen := congrArg List.length (hR u.val u.isLt)
        simpa [matBitB_eq, List.length_replicate, List.length_singleton] using hlen
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
      refine ⟨v, by
        have hm := Finset.mem_singleton_self v; rw [← hv] at hm; exact (Finset.mem_filter.mp hm).2,
        fun v' hv' => by
          have hm : v' ∈ ({v} : Finset (Fin n)) := by rw [← hv]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v', hv'⟩
          exact Finset.mem_singleton.mp hm⟩
    have hCol : ∀ v : Fin n, ∃ u : Fin n, w.getD (u.val * n + v.val) false = true ∧
        ∀ u' : Fin n, w.getD (u'.val * n + v.val) false = true → u' = u := fun v => by
      have hcard : (Finset.univ.filter fun u : Fin n => w.getD (u.val * n + v.val) false = true).card = 1 := by
        have hlen := congrArg List.length (hC v.val v.isLt)
        simpa [matBitB_eq, List.length_replicate, List.length_singleton] using hlen
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
      refine ⟨u, by
        have hm := Finset.mem_singleton_self u; rw [← hu] at hm; exact (Finset.mem_filter.mp hm).2,
        fun u' hu' => by
          have hm : u' ∈ ({u} : Finset (Fin n)) := by rw [← hu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u', hu'⟩
          exact Finset.mem_singleton.mp hm⟩
    unfold matBitsToPerm; dsimp only
    split_ifs; rfl
  · intro hs
    obtain ⟨π, hπ⟩ := Option.isSome_iff_exists.mp hs
    have hw := eq_permToMatBits_of_matBitsToPerm hπ
    subst hw
    refine ⟨⟨permToMatBits_length π, fun i hi => ?_⟩, fun j hj => ?_⟩
    · have hf : (Finset.univ.filter fun v : Fin n =>
          matBitB (permToMatBits π) (List.replicate n true) (List.replicate i true)
            (List.replicate v.val true) = true) = {π ⟨i, hi⟩} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, matBitB_eq, List.length_replicate,
          Finset.mem_singleton]
        rw [permToMatBits_getD π ⟨i, hi⟩ v]
        simp only [decide_eq_true_eq]
        exact eq_comm
      rw [hf, Finset.card_singleton]; rfl
    · have hf : (Finset.univ.filter fun u : Fin n =>
          matBitB (permToMatBits π) (List.replicate n true) (List.replicate u.val true)
            (List.replicate j true) = true) = {π.symm ⟨j, hj⟩} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, matBitB_eq, List.length_replicate,
          Finset.mem_singleton]
        rw [permToMatBits_getD π u ⟨j, hj⟩]
        simp only [decide_eq_true_eq]
        exact (Equiv.eq_symm_apply π).symm
      rw [hf, Finset.card_singleton]; rfl

private theorem findImgW_permToMatBits {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n) :
    findImgW (permToMatBits π) (List.replicate n true) (List.replicate u.val true) =
      List.replicate (π u).val true := by
  have haux : ∀ (r k : ℕ) (acc : Word), k + r = n →
      (k ≤ (π u).val ∨ acc = List.replicate (π u).val true) →
      forRangeAux r k acc (fun v st =>
        if matBitB (permToMatBits π) (List.replicate n true) (List.replicate u.val true) v then v else st) =
      List.replicate (π u).val true := by
    intro r; induction r with
    | zero => intro k acc hkr hOr; simp only [forRangeAux]; rcases hOr with hle | rfl <;> [omega; rfl]
    | succ r ih =>
        intro k acc hkr hOr; dsimp only [forRangeAux]
        have hmb : matBitB (permToMatBits π) (List.replicate n true) (List.replicate u.val true)
            (List.replicate k true) = decide ((π u).val = k) := by
          rw [matBitB_eq, List.length_replicate, List.length_replicate, List.length_replicate]
          have := permToMatBits_getD π u ⟨k, by omega⟩
          simpa [Fin.ext_iff] using this
        rw [hmb]
        by_cases hEq : (π u).val = k
        · simp only [decide_eq_true hEq, ↓reduceIte]
          exact ih (k + 1) _ (by omega) (Or.inr (by rw [hEq]))
        · simp only [decide_eq_false hEq, Bool.false_eq_true, ↓reduceIte]
          exact ih (k + 1) acc (by omega)
            (by rcases hOr with h | rfl <;> [exact Or.inl (by omega); exact Or.inr rfl])
  unfold findImgW; simp only [List.length_replicate]
  exact haux n 0 [] (Nat.zero_add n) (Or.inl (Nat.zero_le _))

private def isIsoMatB (x₀ x₁ nU w : Word) : Bool :=
  isPermMatB nU w && forAllRange nU.length fun u =>
    forAllRange nU.length fun v => matBitB x₁ nU (findImgW w nU u) (findImgW w nU v) == matBitB x₀ nU u v

private theorem core_isIsoMatB {px0 px1 pn pw : Word → Word}
    (hx0 : CorePolyTimeFn px0) (hx1 : CorePolyTimeFn px1)
    (hn : CorePolyTimeFn pn) (hw : CorePolyTimeFn pw) :
    CorePolyTimeFn (fun p => [isIsoMatB (px0 p) (px1 p) (pn p) (pw p)]) := by
  have cn := core_fst_of core_snd; have cw := core_snd_of core_snd
  let r_p := core_fst_of core_fst
  let r_x0 := core_fst_of (core_fst_of r_p)
  let r_x1 := core_snd_of (core_fst_of r_p)
  let r_n := core_fst_of (core_snd_of r_p)
  let r_w := core_snd_of (core_snd_of r_p)
  let r_u := core_snd_of core_fst
  let r_v := core_snd
  let vPred : Word → Word → Bool := fun q v =>
    matBitB (sndWord (fstWord (fstWord q))) (fstWord (sndWord (fstWord q)))
      (findImgW (sndWord (sndWord (fstWord q))) (fstWord (sndWord (fstWord q))) (sndWord q))
      (findImgW (sndWord (sndWord (fstWord q))) (fstWord (sndWord (fstWord q))) v) ==
    matBitB (fstWord (fstWord (fstWord q))) (fstWord (sndWord (fstWord q))) (sndWord q) v
  have hVP : CorePolyTimeFn (fun r => [vPred (fstWord r) (sndWord r)]) :=
    core_beqBool
      (core_matBitB r_x1 r_n (core_findImgW r_w r_n r_u) (core_findImgW r_w r_n r_v))
      (core_matBitB r_x0 r_n r_u r_v)
  have hAllV := core_forAllRange (core_comp cn core_fst) hVP
  let uPred : Word → Word → Bool := fun p u =>
    forAllRange (fstWord (sndWord p)).length (vPred (pairWord p u))
  have hAllV' : CorePolyTimeFn (fun q => [uPred (fstWord q) (sndWord q)]) :=
    (core_comp hAllV (core_pair core_fst core_snd)).of_eq fun q => by
      dsimp only [uPred]; simp only [fstWord_pairWord, sndWord_pairWord]
  have hAllU := core_forAllRange cn hAllV'
  exact (core_comp (core_andB (core_isPermMatB cn cw) hAllU)
    (core_pair (core_pair hx0 hx1) (core_pair hn hw))).of_eq fun p => by
    simp [isIsoMatB, uPred, vPred, fstWord_pairWord, sndWord_pairWord]

private theorem isIsoMatB_eq {n : ℕ} {G₀ G₁ : Graph n} {x₀ x₁ w : Word}
    (hx0 : ∀ u v : Fin n, x₀.getD (u.val * n + v.val) false = G₀.adj u v)
    (hx1 : ∀ u v : Fin n, x₁.getD (u.val * n + v.val) false = G₁.adj u v) :
    isIsoMatB x₀ x₁ (List.replicate n true) w =
      match matBitsToPerm n w with | some π => decide (π ∈ isoSet G₀ G₁) | none => false := by
  cases hm : matBitsToPerm n w with
  | none =>
      have hp : isPermMatB (List.replicate n true) w = false :=
        Bool.eq_false_iff.mpr fun ht => by have := isPermMatB_iff.mp ht; rw [hm] at this; simp at this
      simp [isIsoMatB, hp]
  | some π =>
      have hw := eq_permToMatBits_of_matBitsToPerm hm
      subst hw
      have hp : isPermMatB (List.replicate n true) (permToMatBits π) = true :=
        isPermMatB_iff.mpr (by rw [hm]; rfl)
      simp only [isIsoMatB, hp, Bool.true_and, List.length_replicate]
      rw [Bool.eq_iff_iff, forAllRange_eq_true_iff, decide_eq_true_iff, mem_isoSet]
      simp only [forAllRange_eq_true_iff, beq_iff_eq, matBitB_eq, List.length_replicate]
      constructor
      · intro h u v
        have h1 := h u.val u.isLt v.val v.isLt
        rw [findImgW_permToMatBits π u, findImgW_permToMatBits π v,
          List.length_replicate, List.length_replicate, hx1, hx0] at h1
        exact h1
      · intro h i hi j hj
        rw [findImgW_permToMatBits π ⟨i, hi⟩, findImgW_permToMatBits π ⟨j, hj⟩,
          List.length_replicate, List.length_replicate, hx1, hx0 ⟨i, hi⟩ ⟨j, hj⟩]
        exact h ⟨i, hi⟩ ⟨j, hj⟩

private theorem forRangeAux_signMulW_finRange (r j : ℕ) (acc : LeafSign) (f : ℕ → LeafSign) :
    forRangeAux r j (encSign acc) (fun idx st => signMulW st (encSign (f idx.length))) =
      encSign (acc.mul (LeafSign.listProd ((List.finRange r).map fun i => f (j + i.val)))) := by
  induction r generalizing j acc with
  | zero => simp [forRangeAux, LeafSign.listProd]
  | succ r ih =>
      dsimp only [forRangeAux]
      rw [List.length_replicate, signMulW_encSign, ih (j + 1) (acc.mul (f j)),
        List.finRange_succ, List.map_cons, List.map_map, LeafSign.listProd, leafSign_mul_assoc]
      congr 3; simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

private theorem bmPolySigned_polyProd (k w : ℕ → ℕ) (hk : PolyBound k) (hw : PolyBound w)
    (leaf : Word → ℕ → Word → LeafSign) (hkb : bmPolyLen k) (hwb : bmPolyLen w)
    (hlCore : CorePolyTimeFn (fun p =>
      encSign (leaf (fstWord p) (fstWord (sndWord p)).length (sndWord (sndWord p))))) :
    bmPolySigned (SignedNTM.polyProd k w hk hw leaf) := by
  have hmulLen := bmPolyLen_mul hkb hwb
  have hww : CorePolyTimeFn (fun z => (sndWord z).take (k (fstWord z).length * w (fstWord z).length)) :=
    (core_comp2 core_takeU (core_comp hmulLen.2 core_fst) core_snd).of_eq fun z => by
      rw [takeU_eq_take, List.length_replicate]
  have harg := core_pair core_fst hww
  let step : Word → Word → Word → Word := fun z idx acc =>
    signMulW acc (encSign (leaf (fstWord z) idx.length
      (((sndWord z).drop (idx.length * w (fstWord z).length)).take (w (fstWord z).length))))
  have hbody : CorePolyTimeFn (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_comp2 core_signMulW (core_snd_of core_snd) (core_comp hlCore
      (core_pair (core_fst_of core_fst) (core_pair (core_fst_of core_snd)
        (core_comp2 core_takeU (core_comp hwb.2 (core_fst_of core_fst))
          (core_comp2 core_dropU (core_unaryLenMul (core_fst_of core_snd)
            (core_comp hwb.2 (core_fst_of core_fst))) (core_snd_of core_fst))))))).of_eq fun p => by
      dsimp only [step]; simp [takeU_eq_take, dropU_eq_drop, fstWord_pairWord, sndWord_pairWord]
  have hloop := core_forRange (core_comp hkb.2 core_fst) (core_const (encSign .accept)) hbody
    (fun _ _ st => st.length = 2) 2 0 (fun _ => rfl) (fun _ _ _ _ _ => signMulW_length _ _)
    (fun _ _ _ h2 _ => by simp [h2])
  have hres : CorePolyTimeFn (fun z => encSign ((SignedNTM.polyProd k w hk hw leaf).leaf (fstWord z)
      ((sndWord z).take ((SignedNTM.polyProd k w hk hw leaf).wLen (fstWord z).length)))) :=
    (core_comp hloop harg).of_eq fun z => by
      dsimp only [SignedNTM.polyProd, forRange, step]
      simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate]
      simpa [LeafSign.mul] using forRangeAux_signMulW_finRange (k (fstWord z).length) 0 .accept (fun i =>
        leaf (fstWord z) i ((((sndWord z).take (k (fstWord z).length * w (fstWord z).length)).drop
          (i * w (fstWord z).length)).take (w (fstWord z).length)))
  exact ⟨hmulLen, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hres⟩

private def allPrefixFixB (nU w bnd : Word) : Bool :=
  forAllRange nU.length fun k => if ltU k bnd then eqLenU (findImgW w nU k) k else true

private theorem core_allPrefixFixB {pn pw pbnd : Word → Word}
    (hn : CorePolyTimeFn pn) (hw : CorePolyTimeFn pw) (hbnd : CorePolyTimeFn pbnd) :
    CorePolyTimeFn (fun p => [allPrefixFixB (pn p) (pw p) (pbnd p)]) := by
  let pred : Word → Word → Bool := fun c j =>
    if ltU j (sndWord (sndWord c)) then eqLenU (findImgW (fstWord (sndWord c)) (fstWord c) j) j else true
  have hPred : CorePolyTimeFn (fun r => [pred (fstWord r) (sndWord r)]) :=
    (core_iteBool
      (core_comp2_bool core_ltU core_snd (core_snd_of (core_snd_of core_fst)))
      (core_comp2_bool core_eqLenU
        (core_findImgW (core_fst_of (core_snd_of core_fst)) (core_fst_of core_fst) core_snd) core_snd)
      (core_const [true])).of_eq fun r => by dsimp only [pred]; split_ifs <;> rfl
  exact (core_comp (core_forAllRange core_fst hPred)
    (core_pair hn (core_pair hw hbnd))).of_eq fun p => by
    simp [allPrefixFixB, pred, fstWord_pairWord, sndWord_pairWord]

private theorem allPrefixFixB_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (m : ℕ) :
    allPrefixFixB (List.replicate n true) (permToMatBits π) (List.replicate m true) =
      decide (∀ k : Fin n, k.val < m → π k = k) := by
  unfold allPrefixFixB
  rw [Bool.eq_iff_iff, forAllRange_eq_true_iff, decide_eq_true_iff]
  simp only [List.length_replicate]
  constructor
  · intro h k hk
    have h1 := h k.val k.isLt
    simp only [ltU_eq_decide, List.length_replicate, hk, decide_true, ↓reduceIte,
      findImgW_permToMatBits π k, eqLenU_eq_decide, decide_eq_true_eq] at h1
    exact Fin.ext h1
  · intro h i hi
    by_cases him : i < m
    · simp only [ltU_eq_decide, List.length_replicate, him, decide_true, ↓reduceIte]
      have hf := findImgW_permToMatBits π ⟨i, hi⟩
      rw [hf, eqLenU_eq_decide, List.length_replicate, List.length_replicate, decide_eq_true_eq]
      exact congrArg Fin.val (h ⟨i, hi⟩ him)
    · simp [ltU_eq_decide, him]

private def dGapPairLeafW (x nU idxU w : Word) : Word :=
  let qr := unaryDivModU idxU nU
  let iU := fstWord qr; let jU := sndWord qr
  if ltU iU nU && ltU jU nU then
    if ltU iU jU then
      if w.isEmpty then [false, false]
      else if (w.headD false) == false then
        if isIsoMatB x x nU w.tail && allPrefixFixB nU w.tail (true :: iU) then [true, true]
        else [false, false]
      else
        if isIsoMatB x x nU w.tail && allPrefixFixB nU w.tail iU &&
            eqLenU (findImgW w.tail nU iU) jU then [true, false]
        else [false, false]
    else if allFalse w then [true, true] else [false, false]
  else [false, false]

private theorem core_dGapPairLeafW {px pn pidx pw : Word → Word}
    (hx : CorePolyTimeFn px) (hn : CorePolyTimeFn pn) (hidx : CorePolyTimeFn pidx) (hw : CorePolyTimeFn pw) :
    CorePolyTimeFn (fun p => dGapPairLeafW (px p) (pn p) (pidx p) (pw p)) := by
  let ctxFn := fun p => pairWord (pairWord (px p) (pn p)) (pairWord (pidx p) (pw p))
  have hctx := core_pair (core_pair hx hn) (core_pair hidx hw)
  have cx := core_fst_of core_fst; have cn := core_snd_of core_fst
  have cqr := core_comp2 core_unaryDivModU (core_fst_of core_snd) cn
  have ciU := core_fst_of cqr; have cjU := core_snd_of cqr; have cw := core_snd_of core_snd
  have cwT := core_tailW_of cw
  have hIso := core_isIsoMatB cx cx cn cwT
  have hStab := core_allPrefixFixB cn cwT (core_consBit_of ciU true)
  have hTrans := core_andB (core_andB hIso (core_allPrefixFixB cn cwT ciU))
    (core_comp2_bool core_eqLenU (core_findImgW cwT cn ciU) cjU)
  have hFst := core_eq (core_headBit_of cw) (core_const [false])
  have hIn := core_iteBool (core_comp2_bool core_ltU ciU cjU)
    (core_iteBool (core_isNil_of cw) (core_const [false, false])
      (core_iteBool hFst
        (core_iteBool (core_andB hIso hStab) (core_const [true, true]) (core_const [false, false]))
        (core_iteBool hTrans (core_const [true, false]) (core_const [false, false]))))
    (core_iteBool (core_allFalse_of cw) (core_const [true, true]) (core_const [false, false]))
  exact (core_comp (core_iteBool (core_andB (core_comp2_bool core_ltU ciU cn) (core_comp2_bool core_ltU cjU cn))
      hIn (core_const [false, false])) hctx).of_eq fun p => by
    dsimp only [dGapPairLeafW]
    simp only [fstWord_pairWord, sndWord_pairWord]
    cases pw p with
    | nil => rfl
    | cons b _ => cases b <;> rfl

private theorem dGapPairLeafW_eq {n : ℕ} {G : Graph n} {x : Word}
    (hx : ∀ u v : Fin n, x.getD (u.val * n + v.val) false = G.adj u v) (idxU w : Word) :
    dGapPairLeafW x (List.replicate n true) idxU w = encSign (dGapPairLeaf G idxU.length w) := by
  unfold dGapPairLeafW dGapPairLeaf
  dsimp only
  by_cases hn0 : n = 0
  · subst hn0; simp [unaryDivModU, ltU_eq_decide]; rfl
  · have hPos : 0 < n := Nat.pos_of_ne_zero hn0
    have hqr : unaryDivModU idxU (List.replicate n true) =
        pairWord (List.replicate (idxU.length / n) true) (List.replicate (idxU.length % n) true) := by
      simpa using unaryDivModU_eq idxU (List.replicate n true) (by simpa using hPos)
    rw [hqr, fstWord_pairWord, sndWord_pairWord]
    simp only [ltU_eq_decide, List.length_replicate]
    by_cases hi : idxU.length / n < n
    · have hj : idxU.length % n < n := Nat.mod_lt _ hPos
      simp only [hi, hj, ↓reduceDIte, decide_true, Bool.and_self, ↓reduceIte]
      let i : Fin n := ⟨idxU.length / n, hi⟩; let j : Fin n := ⟨idxU.length % n, hj⟩
      by_cases hij : idxU.length / n < idxU.length % n
      · simp only [hij, decide_true, ↓reduceIte]
        cases w with
        | nil => rfl
        | cons b rest =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
            have hIso := isIsoMatB_eq (G₀ := G) (G₁ := G) hx hx (w := rest)
            simp only [isoSet] at hIso
            cases b
            · simp only [beq_self_eq_true, ↓reduceIte, hIso]
              cases hm : matBitsToPerm n rest with
              | none => rfl
              | some π =>
                  have hw := eq_permToMatBits_of_matBitsToPerm hm; subst hw
                  dsimp only
                  have hF := allPrefixFixB_eq π (i.val + 1)
                  have hLtLe : (∀ k : Fin n, k.val < i.val + 1 → π k = k) ↔
                      (∀ k : Fin n, k.val ≤ idxU.length / n → π k = k) := by
                    simp [i, Nat.lt_succ_iff]
                  change (if decide (π ∈ autSet G) &&
                      allPrefixFixB (List.replicate n true) (permToMatBits π) (true :: List.replicate i.val true) then
                      [true, true] else [false, false]) = _
                  rw [← List.replicate_succ, hF]
                  by_cases hA : IsAut G π <;> by_cases hP : ∀ k : Fin n, k.val < i.val + 1 → π k = k
                  · simp [hA, eq_true hP, eq_true (hLtLe.mp hP), mem_autStab, mem_autSet, i, encSign]
                  · simp [hA, eq_false hP, eq_false (mt hLtLe.mpr hP), mem_autStab, mem_autSet, i, encSign]
                  · simp [hA, eq_true hP, eq_true (hLtLe.mp hP), mem_autStab, mem_autSet, i, encSign]
                  · simp [hA, eq_false hP, eq_false (mt hLtLe.mpr hP), mem_autStab, mem_autSet, i, encSign]
            · simp only [show (true == false) = false by rfl, Bool.false_eq_true, ↓reduceIte, hIso]
              cases hm : matBitsToPerm n rest with
              | none => rfl
              | some π =>
                  have hw := eq_permToMatBits_of_matBitsToPerm hm; subst hw
                  dsimp only
                  have hPi : (∀ k : Fin n, k.val < i.val → π k = k) ↔
                      (∀ k : Fin n, k.val < idxU.length / n → π k = k) := Iff.rfl
                  rw [allPrefixFixB_eq π i.val, findImgW_permToMatBits π i, eqLenU_eq_decide,
                    List.length_replicate, List.length_replicate]
                  have hiVal : i.val = idxU.length / n := rfl
                  by_cases hA : IsAut G π
                  · by_cases hP : ∀ k : Fin n, k.val < i.val → π k = k
                    · by_cases hE : (π ⟨idxU.length / n, hi⟩).val = idxU.length % n
                      · have hi' : π ⟨idxU.length / n, hi⟩ = ⟨idxU.length % n, hj⟩ := Fin.ext hE
                        simp [hA, eq_true hP, eq_true (hPi.mp hP), hE, hi',
                          mem_autTrans, mem_autStab, mem_autSet, i, j, encSign]
                      · have hi' : π ⟨idxU.length / n, hi⟩ ≠ ⟨idxU.length % n, hj⟩ :=
                          fun hh => hE (congrArg Fin.val hh)
                        simp [hA, eq_true hP, eq_true (hPi.mp hP), hE, hi',
                          mem_autTrans, mem_autStab, mem_autSet, i, j, encSign]
                    · simp [hA, eq_false hP, eq_false (mt hPi.mpr hP),
                        mem_autTrans, mem_autStab, mem_autSet, hiVal, encSign]
                  · simp [hA, mem_autTrans, mem_autSet, encSign]
      · simp only [hij, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases allFalse w <;> rfl
    · simp [hi]; rfl

private theorem decodeGraph_adj {x : Word} {n : ℕ} {G : Graph n} (h : decodeGraph x = some ⟨n, G⟩) :
    ∀ u v : Fin n, x.getD (u.val * n + v.val) false = G.adj u v := by
  unfold decodeGraph at h; dsimp only at h
  split_ifs at h with hLen hSymm hLoop
  cases h; exact fun _ _ => rfl

private theorem bmPolySigned_rigidGapNTM : bmPolySigned rigidGapNTM := by
  unfold rigidGapNTM
  refine bmPolySigned_polyProd _ _ _ _ _ bmPolyLen_id (bmPolyLen_add bmPolyLen_id (bmPolyLen_const 1)) ?_
  have hCore := core_iteBool (core_validGraphB_of core_fst)
    (core_dGapPairLeafW core_fst (core_comp core_unarySqrtW core_fst) (core_fst_of core_snd) (core_snd_of core_snd))
    (core_iteBool (core_isNil_of (core_fst_of core_snd)) (core_const [false, false]) (core_const [true, true]))
  exact hCore.of_eq fun p => by
    cases hd : decodeGraph (fstWord p) with
    | none =>
        have hv : validGraphB (fstWord p) = false := by rw [validGraphB_eq, hd]; rfl
        simp only [hv, Bool.false_eq_true, ↓reduceIte, hd]
        cases fstWord (sndWord p) <;> rfl
    | some g =>
        rcases g with ⟨n, G⟩
        have hv : validGraphB (fstWord p) = true := by rw [validGraphB_eq, hd]; rfl
        have hn : Nat.sqrt (fstWord p).length = n := by
          unfold decodeGraph at hd; dsimp only at hd; split_ifs at hd; cases hd; rfl
        have hn' : (decodeGraph (fstWord p)).getD ⟨0, emptyGraph 0⟩ = ⟨n, G⟩ := by simp [hd]
        simp only [hv, ↓reduceIte]
        rw [unarySqrtW_eq_replicate, hn]
        exact dGapPairLeafW_eq (decodeGraph_adj hd) (fstWord (sndWord p)) (sndWord (sndWord p))

private theorem bmPolySigned_validGraphNTM : bmPolySigned validGraphNTM := by
  refine ⟨bmPolyLen_const 0, (corePolyTimeFn_iff_bmPolyTimeFn _).mp ?_⟩
  exact (core_iteBool (core_validGraphB_of core_fst) (core_const [true, true])
    (core_const [false, false])).of_eq fun z => by
    dsimp only [validGraphNTM]; rw [← validGraphB_eq]; cases validGraphB (fstWord z) <;> rfl

private def giTargetBinW (u : Word) : Word :=
  let nU := unarySqrtW (halveW u)
  let factBin := forRange nU.length (natToBin 1) fun j st =>
    trimBin (binMulW st (binAddW (unaryToBin j) [true]))
  let expU := true :: halveW (List.replicate (nU.length * nU.tail.length) true)
  forRange expU.length (natToBin 1) fun _ st => trimBin (binMulW st factBin)

private theorem core_giTargetBinW : CorePolyTimeFn giTargetBinW := by
  have hn := core_comp core_unarySqrtW core_halveW
  let fStep : Word → Word → Word → Word := fun _ j st =>
    trimBin (binMulW st (binAddW (unaryToBin j) [true]))
  have hFactBody : CorePolyTimeFn (fun p => fStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_comp core_trimBin (core_comp2 core_binMulW (core_snd_of core_snd)
      (core_comp2 core_binAddW (core_comp core_unaryToBin (core_fst_of core_snd)) (core_const [true])))).of_eq
      fun _ => by dsimp only [fStep]
  have hFactLoop := core_forRange hn (core_const (natToBin 1)) hFactBody
    (fun u k st => k ≤ Nat.sqrt (u.length / 2) ∧ st = natToBin k.factorial) 2 1
    (fun _ => ⟨Nat.zero_le _, rfl⟩)
    (fun u k st ⟨_, hst⟩ hlt => by
      subst hst; rw [unarySqrtW_eq_replicate, halveW_eq_replicate, List.length_replicate,
        List.length_replicate] at hlt
      refine ⟨hlt, ?_⟩
      dsimp only [fStep]
      rw [unaryToBin_eq, List.length_replicate, binAddW_eq, bitsToNat_natToBin, show bitsToNat [true] = 1 by decide,
        binMulW_eq, bitsToNat_natToBin, bitsToNat_natToBin, trimBin_eq_natToBin, bitsToNat_natToBin,
        mul_comm, Nat.factorial_succ])
    (fun u k st ⟨hk, hst⟩ _ => by
      subst hst
      have hk2 : k * k ≤ u.length := le_trans (Nat.mul_le_mul hk hk)
        (le_trans (Nat.sqrt_le _) (Nat.div_le_self _ 2))
      have hle := natToBin_length_le_of_le_two_pow (le_trans (factorial_le_two_pow_sq k)
        (Nat.pow_le_pow_right (by omega) hk2))
      rw [Nat.pow_one]; omega)
  have hexp := core_consBit_of (core_comp core_halveW (core_unaryLenMul hn (core_tailW_of hn))) true
  let pStep : Word → Word → Word → Word := fun u _ st =>
    trimBin (binMulW st (forRange (unarySqrtW (halveW u)).length (natToBin 1) (fStep u)))
  have hPowBody : CorePolyTimeFn (fun p => pStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_comp core_trimBin (core_comp2 core_binMulW (core_snd_of core_snd) (core_comp hFactLoop core_fst))).of_eq
      fun p => by dsimp only [pStep, fStep]
  have hPowLoop := core_forRange hexp (core_const (natToBin 1)) hPowBody
    (fun u k st => k ≤ 1 + (Nat.sqrt (u.length / 2)) * (Nat.sqrt (u.length / 2) - 1) / 2 ∧
      st = natToBin ((Nat.sqrt (u.length / 2)).factorial ^ k)) 2 2
    (fun _ => ⟨Nat.zero_le _, rfl⟩)
    (fun u k st ⟨_, hst⟩ hlt => by
      subst hst
      have hFactVal : forRange (unarySqrtW (halveW u)).length (natToBin 1) (fStep u) =
          natToBin (Nat.sqrt (u.length / 2)).factorial := by
        have hinv : ∀ (r j : ℕ), forRangeAux r j (natToBin j.factorial) (fStep u) =
            natToBin (j + r).factorial := by
          intro r; induction r with
          | zero => intro j; simp [forRangeAux]
          | succ r ih =>
              intro j; dsimp only [forRangeAux, fStep]
              have hs : trimBin (binMulW (natToBin j.factorial) (binAddW (unaryToBin (List.replicate j true)) [true])) =
                  natToBin (j + 1).factorial := by
                rw [unaryToBin_eq, List.length_replicate, binAddW_eq, bitsToNat_natToBin,
                  show bitsToNat [true] = 1 by decide, binMulW_eq, bitsToNat_natToBin, bitsToNat_natToBin,
                  trimBin_eq_natToBin, bitsToNat_natToBin, mul_comm, Nat.factorial_succ]
              rw [hs, show j + (r + 1) = (j + 1) + r by omega]; exact ih (j + 1)
        unfold forRange; rw [unarySqrtW_eq_replicate, halveW_eq_replicate, List.length_replicate, List.length_replicate]
        simpa using hinv (Nat.sqrt (u.length / 2)) 0
      refine ⟨?_, ?_⟩
      · simp only [unarySqrtW_eq_replicate, halveW_eq_replicate, List.length_cons, List.length_replicate,
          List.length_tail] at hlt; omega
      · dsimp only [pStep]
        rw [hFactVal, binMulW_eq, bitsToNat_natToBin, bitsToNat_natToBin, trimBin_eq_natToBin,
          bitsToNat_natToBin, pow_succ])
    (fun u k st ⟨hk, hst⟩ _ => by
      subst hst
      have hPowLe : (Nat.sqrt (u.length / 2)).factorial ^ k ≤ giTargetOfLen u.length :=
        Nat.pow_le_pow_right (Nat.factorial_pos _) hk
      have h2 := natToBin_length_le_of_le_two_pow (le_trans hPowLe (giTargetOfLen_le_two_pow u.length))
      have hsq : u.length * (1 + u.length) + 1 ≤ 2 * (u.length + 1) ^ 2 := by nlinarith
      exact le_trans h2 hsq)
  exact hPowLoop.of_eq fun _ => rfl

private theorem giTargetBinW_eq (u : Word) : giTargetBinW u = natToBin (giTargetOfLen u.length) := by
  have hFact : forRange (unarySqrtW (halveW u)).length (natToBin 1)
      (fun j st => trimBin (binMulW st (binAddW (unaryToBin j) [true]))) =
      natToBin (Nat.sqrt (u.length / 2)).factorial := by
    have hinv : ∀ (r j : ℕ), forRangeAux r j (natToBin j.factorial)
        (fun j st => trimBin (binMulW st (binAddW (unaryToBin j) [true]))) = natToBin (j + r).factorial := by
      intro r; induction r with
      | zero => intro j; simp [forRangeAux]
      | succ r ih =>
          intro j; dsimp only [forRangeAux]
          have hs : trimBin (binMulW (natToBin j.factorial) (binAddW (unaryToBin (List.replicate j true)) [true])) =
              natToBin (j + 1).factorial := by
            rw [unaryToBin_eq, List.length_replicate, binAddW_eq, bitsToNat_natToBin,
              show bitsToNat [true] = 1 by decide, binMulW_eq, bitsToNat_natToBin, bitsToNat_natToBin,
              trimBin_eq_natToBin, bitsToNat_natToBin, mul_comm, Nat.factorial_succ]
          rw [hs, show j + (r + 1) = (j + 1) + r by omega]; exact ih (j + 1)
    unfold forRange; rw [unarySqrtW_eq_replicate, halveW_eq_replicate, List.length_replicate, List.length_replicate]
    simpa using hinv (Nat.sqrt (u.length / 2)) 0
  have hPow : ∀ (r k : ℕ) (b : ℕ),
      forRangeAux r k (natToBin (b ^ k)) (fun _ st => trimBin (binMulW st (natToBin b))) =
        natToBin (b ^ (k + r)) := by
    intro r; induction r with
    | zero => intro k b; simp [forRangeAux]
    | succ r ih =>
        intro k b; dsimp only [forRangeAux]
        rw [binMulW_eq, bitsToNat_natToBin, bitsToNat_natToBin, trimBin_eq_natToBin, bitsToNat_natToBin,
          ← pow_succ, show k + (r + 1) = (k + 1) + r by omega]; exact ih (k + 1) b
  unfold giTargetBinW giTargetOfLen giTarget
  dsimp only; rw [hFact]; unfold forRange
  simp only [unarySqrtW_eq_replicate, halveW_eq_replicate, List.length_cons,
    List.length_replicate, List.length_tail]
  have h1 : 1 + Nat.sqrt (u.length / 2) * (Nat.sqrt (u.length / 2) - 1) / 2 =
      Nat.sqrt (u.length / 2) * (Nat.sqrt (u.length / 2) - 1) / 2 + 1 := Nat.add_comm 1 _
  rw [← h1]
  simpa [Nat.zero_add] using hPow (1 + Nat.sqrt (u.length / 2) * (Nat.sqrt (u.length / 2) - 1) / 2) 0
    (Nat.sqrt (u.length / 2)).factorial

private theorem bmPolyTarget_giTargetOfLen : bmPolyTarget giTargetOfLen :=
  ⟨fun ℓ => ℓ * (1 + ℓ), bmPolyLen_mul bmPolyLen_id (bmPolyLen_add (bmPolyLen_const 1) bmPolyLen_id),
   giTargetOfLen_le_two_pow, (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_giTargetBinW.of_eq giTargetBinW_eq)⟩

private def isUpperMaskB (nU wB : Word) : Bool :=
  eqLenU wB (List.replicate (nU.length * nU.length) true) &&
    forAllRange nU.length fun i =>
      forAllRange nU.length fun j => if leU j i then !matBitB wB nU i j else true

private theorem core_isUpperMaskB {pn pw : Word → Word} (hn : CorePolyTimeFn pn) (hw : CorePolyTimeFn pw) :
    CorePolyTimeFn (fun p => [isUpperMaskB (pn p) (pw p)]) := by
  let jPred : Word → Word → Bool := fun q j =>
    if leU j (sndWord q) then !matBitB (sndWord (fstWord q)) (fstWord (fstWord q)) (sndWord q) j else true
  have hJP : CorePolyTimeFn (fun r => [jPred (fstWord r) (sndWord r)]) :=
    (core_iteBool (core_comp2_bool core_leU core_snd (core_snd_of core_fst))
      (core_notB_of (core_matBitB (core_snd_of (core_fst_of core_fst)) (core_fst_of (core_fst_of core_fst))
        (core_snd_of core_fst) core_snd))
      (core_const [true])).of_eq fun r => by dsimp only [jPred]; split_ifs <;> rfl
  have hAllJ := core_forAllRange (core_fst_of core_fst) hJP
  let iPred : Word → Word → Bool := fun z i => forAllRange (fstWord z).length (jPred (pairWord z i))
  have hAllJ' : CorePolyTimeFn (fun q => [iPred (fstWord q) (sndWord q)]) :=
    (core_comp hAllJ (core_pair core_fst core_snd)).of_eq fun q => by
      dsimp only [iPred]; simp only [fstWord_pairWord, sndWord_pairWord]
  have hAllI := core_forAllRange core_fst hAllJ'
  exact (core_comp (core_andB (core_comp2_bool core_eqLenU core_snd (core_unaryLenMul core_fst core_fst))
    hAllI) (core_pair hn hw)).of_eq fun p => by
    simp [isUpperMaskB, iPred, jPred, fstWord_pairWord, sndWord_pairWord]

private theorem isUpperMaskB_iff {n : ℕ} {w : Word} :
    isUpperMaskB (List.replicate n true) w = true ↔ (bitsToUpperMask n w).isSome := by
  unfold isUpperMaskB bitsToUpperMask
  simp only [eqLenU_eq_decide, List.length_replicate, Bool.and_eq_true, decide_eq_true_eq,
    forAllRange_eq_true_iff, matBitB_eq]
  constructor
  · rintro ⟨hLen, hTri⟩
    have ht : ∀ i j : Fin n, ¬ i.val < j.val → w.getD (i.val * n + j.val) false = false := by
      intro i j hij
      have h1 := hTri i.val i.isLt j.val j.isLt
      simp only [leU_eq_decide, List.length_replicate, show j.val ≤ i.val from Nat.not_lt.mp hij,
        decide_true, ↓reduceIte, Bool.not_eq_true'] at h1
      exact h1
    simp only [hLen, ↓reduceIte, dite_eq_left_of_eq_true (eq_true ht)]
    rfl
  · intro hs
    split_ifs at hs with hLen hTri
    · refine ⟨hLen, fun i hi j hj => ?_⟩
      by_cases hij : j ≤ i
      · simp only [leU_eq_decide, List.length_replicate, hij, decide_true, ↓reduceIte, Bool.not_eq_true']
        exact hTri ⟨i, hi⟩ ⟨j, hj⟩ (Nat.not_lt.mpr hij)
      · simp [leU_eq_decide, hij]
    · simp at hs
    · simp at hs

private def stabEstBinW (nU wB kU : Word) : Word :=
  forRange nU.length (natToBin 1) fun rU st =>
    if ltU rU kU then st
    else trimBin (binMulW st (unaryToBin (true :: countRangeU nU.length (fun jU => ltU rU jU && matBitB wB nU rU jU))))

private theorem core_stabEstBinW {pn pw pk : Word → Word}
    (hn : CorePolyTimeFn pn) (hw : CorePolyTimeFn pw) (hk : CorePolyTimeFn pk) :
    CorePolyTimeFn (fun p => stabEstBinW (pn p) (pw p) (pk p)) := by
  let ck := core_snd_of (core_snd_of core_fst)
  let cr := core_fst_of core_snd; let cst := core_snd_of core_snd
  let jPred : Word → Word → Bool := fun q j =>
    ltU (sndWord q) j && matBitB (fstWord (sndWord (fstWord q))) (fstWord (fstWord q)) (sndWord q) j
  have hJP : CorePolyTimeFn (fun r => [jPred (fstWord r) (sndWord r)]) :=
    core_andB (core_comp2_bool core_ltU (core_snd_of core_fst) core_snd)
      (core_matBitB (core_fst_of (core_snd_of (core_fst_of core_fst))) (core_fst_of (core_fst_of core_fst))
        (core_snd_of core_fst) core_snd)
  have hCnt : CorePolyTimeFn (fun p =>
      countRangeU (fstWord (fstWord p)).length (jPred (pairWord (fstWord p) (fstWord (sndWord p))))) :=
    (core_comp (core_countRangeU (core_fst_of core_fst) hJP) (core_pair core_fst cr)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  let step : Word → Word → Word → Word := fun z rU st =>
    if ltU rU (sndWord (sndWord z)) then st
    else trimBin (binMulW st (unaryToBin (true :: countRangeU (fstWord z).length (jPred (pairWord z rU)))))
  have hStep : CorePolyTimeFn (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_comp2_bool core_ltU cr ck) cst
      (core_comp core_trimBin (core_comp2 core_binMulW cst
        (core_comp core_unaryToBin (core_consBit_of hCnt true))))).of_eq fun p => by
      dsimp only [step]
  have hloop := core_forRange core_fst (core_const (natToBin 1)) hStep
    (fun z j st => st = natToBin (bitsToNat st) ∧ bitsToNat st ≤ (Nat.max 1 (fstWord z).length) ^ j) 2 2
    (fun _ => ⟨by rw [bitsToNat_natToBin], by rw [bitsToNat_natToBin]; simp⟩)
    (fun z j st ⟨hCan, hle⟩ _ => by
      dsimp only [step]
      split_ifs
      · exact ⟨hCan, le_trans hle (Nat.pow_le_pow_right (Nat.le_max_left _ _) (Nat.le_succ _))⟩
      · refine ⟨by rw [trimBin_eq_natToBin, bitsToNat_natToBin], ?_⟩
        rw [binMulW_eq, trimBin_eq_natToBin, bitsToNat_natToBin, bitsToNat_natToBin, unaryToBin_eq,
          bitsToNat_natToBin, List.length_cons, countRangeU_eq_replicate, List.length_replicate, pow_succ]
        have hCard : (Finset.univ.filter fun x : Fin (fstWord z).length =>
            jPred (pairWord z (List.replicate j true)) (List.replicate x.val true) = true).card ≤
            (fstWord z).length :=
          le_trans (Finset.card_filter_le _ _) (by simp)
        have hFac : (Finset.univ.filter fun x : Fin (fstWord z).length =>
            jPred (pairWord z (List.replicate j true)) (List.replicate x.val true) = true).card + 1 ≤
            max 1 (fstWord z).length := by
          by_cases h0 : (fstWord z).length = 0
          · have hc0 : (Finset.univ.filter fun x : Fin (fstWord z).length =>
                jPred (pairWord z (List.replicate j true)) (List.replicate x.val true) = true).card = 0 :=
              Nat.eq_zero_of_le_zero (by rw [← h0]; exact hCard)
            rw [hc0, h0]; simp
          · have hPos : 0 < (fstWord z).length := Nat.pos_of_ne_zero h0
            have hNot0 : (⟨0, hPos⟩ : Fin (fstWord z).length) ∉ Finset.univ.filter (fun x : Fin (fstWord z).length =>
                jPred (pairWord z (List.replicate j true)) (List.replicate x.val true) = true) := by
              simp [jPred, ltU_eq_decide]
            have hStrict : Finset.univ.filter (fun x : Fin (fstWord z).length =>
                jPred (pairWord z (List.replicate j true)) (List.replicate x.val true) = true) ⊂ Finset.univ :=
              Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun hEq => by
                have hMem : (⟨0, hPos⟩ : Fin (fstWord z).length) ∈ Finset.univ := Finset.mem_univ _
                rw [← hEq] at hMem; exact hNot0 hMem⟩
            have hLtCard : (Finset.univ.filter fun x : Fin (fstWord z).length =>
                jPred (pairWord z (List.replicate j true)) (List.replicate x.val true) = true).card <
                (fstWord z).length := by
              simpa using Finset.card_lt_card hStrict
            rw [Nat.max_eq_right hPos]; omega
        exact Nat.mul_le_mul hle hFac)
    (fun z j st ⟨hCan, hle⟩ hj => by
      have hn1 : (fstWord z).length ≤ z.length := fstWord_length_le z
      have hPow2 : max 1 (fstWord z).length ≤ 2 ^ (fstWord z).length := by
        cases hl : (fstWord z).length with
        | zero => simp
        | succ m =>
            have h2 := Nat.lt_two_pow_self (n := m + 1)
            rw [Nat.max_eq_right (by omega)]; omega
      have hst2 : bitsToNat st ≤ 2 ^ (z.length * z.length) := by
        refine le_trans hle (le_trans (Nat.pow_le_pow_left hPow2 j) ?_)
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul hn1 (le_trans hj hn1))
      rw [hCan]
      have hbin := natToBin_length_le_of_le_two_pow hst2
      have hsq : z.length * z.length + 1 ≤ 2 * (z.length + 1) ^ 2 := by nlinarith
      exact le_trans hbin hsq)
  exact (core_comp hloop (core_pair hn (core_pair hw hk))).of_eq fun p => by
    dsimp only [stabEstBinW, step, jPred]; simp only [fstWord_pairWord, sndWord_pairWord]

private theorem stabEstBinW_le_two_pow_sq (nU wB kU : Word) :
    bitsToNat (stabEstBinW nU wB kU) ≤ 2 ^ (nU.length * nU.length) := by
  let step : Word → Word → Word := fun rU st =>
    if ltU rU kU then st
    else trimBin (binMulW st (unaryToBin (true :: countRangeU nU.length (fun jU => ltU rU jU && matBitB wB nU rU jU))))
  have haux : ∀ r k acc, bitsToNat acc ≤ (max 1 nU.length) ^ k →
      bitsToNat (forRangeAux r k acc step) ≤ (max 1 nU.length) ^ (k + r) := by
    intro r; induction r with
    | zero => intro k acc h; simpa [forRangeAux] using h
    | succ r ih =>
        intro k acc h; dsimp only [forRangeAux, step]
        split_ifs
        · simpa [show k + (r + 1) = (k + 1) + r by omega] using
            ih (k + 1) acc (le_trans h (Nat.pow_le_pow_right (Nat.le_max_left _ _) (Nat.le_succ _)))
        · refine (ih (k + 1) _ ?_).trans (Nat.pow_le_pow_right (Nat.le_max_left _ _) (by omega))
          rw [binMulW_eq, trimBin_eq_natToBin, bitsToNat_natToBin, bitsToNat_natToBin, unaryToBin_eq,
            bitsToNat_natToBin, List.length_cons, countRangeU_eq_replicate, List.length_replicate, pow_succ]
          have hC : (Finset.univ.filter fun x : Fin nU.length =>
              (ltU (List.replicate k true) (List.replicate x.val true) &&
                matBitB wB nU (List.replicate k true) (List.replicate x.val true)) = true).card ≤ nU.length :=
            le_trans (Finset.card_filter_le _ _) (by simp)
          have hF : (Finset.univ.filter fun x : Fin nU.length =>
              (ltU (List.replicate k true) (List.replicate x.val true) &&
                matBitB wB nU (List.replicate k true) (List.replicate x.val true)) = true).card + 1 ≤
              max 1 nU.length := by
            by_cases h0 : nU.length = 0
            · have hc0 : (Finset.univ.filter fun x : Fin nU.length =>
                  (ltU (List.replicate k true) (List.replicate x.val true) &&
                    matBitB wB nU (List.replicate k true) (List.replicate x.val true)) = true).card = 0 :=
                Nat.eq_zero_of_le_zero (by rw [← h0]; exact hC)
              rw [hc0, h0]; simp
            · have hPos : 0 < nU.length := Nat.pos_of_ne_zero h0
              have hNot0 : (⟨0, hPos⟩ : Fin nU.length) ∉ Finset.univ.filter (fun x : Fin nU.length =>
                  (ltU (List.replicate k true) (List.replicate x.val true) &&
                    matBitB wB nU (List.replicate k true) (List.replicate x.val true)) = true) := by
                simp [ltU_eq_decide]
              have hStrict : Finset.univ.filter (fun x : Fin nU.length =>
                  (ltU (List.replicate k true) (List.replicate x.val true) &&
                    matBitB wB nU (List.replicate k true) (List.replicate x.val true)) = true) ⊂ Finset.univ :=
                Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun hEq => by
                  have hMem : (⟨0, hPos⟩ : Fin nU.length) ∈ Finset.univ := Finset.mem_univ _
                  rw [← hEq] at hMem; exact hNot0 hMem⟩
              have hLtCard : (Finset.univ.filter fun x : Fin nU.length =>
                  (ltU (List.replicate k true) (List.replicate x.val true) &&
                    matBitB wB nU (List.replicate k true) (List.replicate x.val true)) = true).card <
                  nU.length := by
                simpa using Finset.card_lt_card hStrict
              rw [Nat.max_eq_right hPos]; omega
          exact Nat.mul_le_mul h hF
  have hPow2 : max 1 nU.length ≤ 2 ^ nU.length := by
    cases hl : nU.length with
    | zero => simp
    | succ m => have := Nat.lt_two_pow_self (n := m + 1); rw [Nat.max_eq_right (by omega)]; omega
  have h2 := Nat.pow_le_pow_left hPow2 nU.length
  rw [← pow_mul] at h2
  refine le_trans (haux nU.length 0 (natToBin 1) (by rw [bitsToNat_natToBin]; simp)) ?_
  rw [zero_add]
  exact h2

private theorem stabEstBinW_eq {n : ℕ} {B : UpperMask n} {wB : Word} (hwB : bitsToUpperMask n wB = some B)
    (k : ℕ) : stabEstBinW (List.replicate n true) wB (List.replicate k true) = natToBin (stabEst B k) := by
  have hwEq := eq_upperMaskToBits_of_bitsToUpperMask hwB
  let step : Word → Word → Word := fun rU st =>
    if ltU rU (List.replicate k true) then st
    else trimBin (binMulW st (unaryToBin (true :: countRangeU n
      (fun jU => ltU rU jU && matBitB wB (List.replicate n true) rU jU))))
  have haux : ∀ (r j : ℕ), j + r = n →
      forRangeAux r j (natToBin (∏ t ∈ Finset.univ.filter (fun t : Fin n => k ≤ t.val ∧ t.val < j),
        ((maskSet B t).card + 1))) step =
      natToBin (∏ t ∈ Finset.univ.filter (fun t : Fin n => k ≤ t.val ∧ t.val < j + r),
        ((maskSet B t).card + 1)) := by
    intro r; induction r with
    | zero => intro j _; simp [forRangeAux]
    | succ r ih =>
        intro j hjr; dsimp only [forRangeAux, step]
        by_cases hjk : j < k
        · have hCond : ltU (List.replicate j true) (List.replicate k true) = true := by simp [ltU_eq_decide, hjk]
          simp only [hCond, ↓reduceIte]
          have hFilt : (Finset.univ.filter fun t : Fin n => k ≤ t.val ∧ t.val < j + 1) =
              Finset.univ.filter fun t : Fin n => k ≤ t.val ∧ t.val < j := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor <;> rintro ⟨ht1, ht2⟩ <;> omega
          rw [← hFilt, show j + (r + 1) = (j + 1) + r by omega]; exact ih (j + 1) (by omega)
        · have hCond : ltU (List.replicate j true) (List.replicate k true) = false := by simp [ltU_eq_decide, hjk]
          simp only [hCond, Bool.false_eq_true, ↓reduceIte]
          have hj : j < n := by omega
          have hIns : (Finset.univ.filter fun t : Fin n => k ≤ t.val ∧ t.val < j + 1) =
              insert ⟨j, hj⟩ (Finset.univ.filter fun t : Fin n => k ≤ t.val ∧ t.val < j) := by
            ext t; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]; omega
          have hNot : (⟨j, hj⟩ : Fin n) ∉ Finset.univ.filter (fun t : Fin n => k ≤ t.val ∧ t.val < j) := by simp
          have hCnt : (Finset.univ.filter fun v : Fin n =>
              (ltU (List.replicate j true) (List.replicate v.val true) &&
                matBitB wB (List.replicate n true) (List.replicate j true) (List.replicate v.val true)) = true).card =
              (maskSet B ⟨j, hj⟩).card := by
            congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
              ltU_eq_decide, decide_eq_true_eq, matBitB_eq, List.length_replicate, maskSet, mem_upperVertices]
            rw [hwEq, upperMaskToBits_getD B ⟨j, hj⟩ v]
          rw [binMulW_eq, bitsToNat_natToBin, unaryToBin_eq, bitsToNat_natToBin, List.length_cons,
            countRangeU_eq_replicate, List.length_replicate, hCnt, trimBin_eq_natToBin, bitsToNat_natToBin,
            mul_comm, ← Finset.prod_insert (f := fun t : Fin n => (maskSet B t).card + 1) hNot, ← hIns]
          rw [show j + (r + 1) = (j + 1) + r by omega]; exact ih (j + 1) (by omega)
  unfold stabEstBinW stabEst forRange
  have h0 := haux n 0 (Nat.zero_add n)
  simp only [Nat.not_lt_zero, and_false, Finset.filter_false, Finset.prod_empty, Nat.zero_add] at h0
  have hF : (Finset.univ.filter fun t : Fin n => k ≤ t.val ∧ t.val < n) =
      Finset.univ.filter fun t : Fin n => k ≤ t.val := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨(·.1), fun ht => ⟨ht, t.isLt⟩⟩
  simpa [hF, step] using h0

private def binPowMulW (cntU acc baseBin : Word) : Word :=
  forRange cntU.length acc fun _ st => trimBin (binMulW st baseBin)

private theorem core_binPowMulW {pc pa pb : Word → Word}
    (hc : CorePolyTimeFn pc) (ha : CorePolyTimeFn pa) (hb : CorePolyTimeFn pb) :
    CorePolyTimeFn (fun p => binPowMulW (pc p) (pa p) (pb p)) := by
  let step : Word → Word → Word → Word := fun z _ st => trimBin (binMulW st (sndWord (sndWord z)))
  have hStep : CorePolyTimeFn (fun q => step (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
    (core_comp core_trimBin (core_comp2 core_binMulW (core_snd_of core_snd) (core_snd_of (core_snd_of core_fst)))).of_eq
      fun _ => by dsimp only [step]
  have hloop := core_forRange core_fst (core_fst_of core_snd) hStep
    (fun z k st => (k = 0 ∧ st = fstWord (sndWord z) ∨ 0 < k ∧ st = natToBin (bitsToNat st)) ∧
      bitsToNat st < 2 ^ ((fstWord (sndWord z)).length + k * (sndWord (sndWord z)).length)) 2 2
    (fun z => ⟨Or.inl ⟨rfl, rfl⟩, by simpa using bitsToNat_lt_two_pow (fstWord (sndWord z))⟩)
    (fun z k st ⟨_, hst⟩ _ => by
      dsimp only [step]
      have hMul : bitsToNat (trimBin (binMulW st (sndWord (sndWord z)))) <
          2 ^ ((fstWord (sndWord z)).length + (k + 1) * (sndWord (sndWord z)).length) := by
        rw [trimBin_eq_natToBin, bitsToNat_natToBin, binMulW_eq, bitsToNat_natToBin]
        have hbLt := bitsToNat_lt_two_pow (sndWord (sndWord z))
        rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, pow_add]
        exact Nat.lt_of_lt_of_le (by rw [Nat.succ_mul, Nat.mul_succ]; omega) (Nat.mul_le_mul hst hbLt)
      exact ⟨Or.inr ⟨Nat.succ_pos k, by rw [trimBin_eq_natToBin, bitsToNat_natToBin]⟩, hMul⟩)
    (fun z k st ⟨hK, hlt⟩ hk => by
      have h1 := fstWord_length_le z
      have h2 := le_trans (fstWord_length_le (sndWord z)) (sndWord_length_le z)
      have h3 := le_trans (sndWord_length_le (sndWord z)) (sndWord_length_le z)
      have hL : (fstWord (sndWord z)).length + k * (sndWord (sndWord z)).length + 1 ≤ 2 * (z.length + 1) ^ 2 := by
        nlinarith
      rcases hK with ⟨rfl, rfl⟩ | ⟨_, hCan⟩
      · nlinarith
      · rw [hCan]; exact le_trans (natToBin_length_le_of_le_two_pow (Nat.le_of_lt hlt)) hL)
  exact (core_comp hloop (core_pair hc (core_pair ha hb))).of_eq fun p => by
    simp [binPowMulW, step, fstWord_pairWord, sndWord_pairWord]

private theorem binPowMulW_eq (cntU acc baseBin : Word) :
    bitsToNat (binPowMulW cntU acc baseBin) = bitsToNat acc * (bitsToNat baseBin) ^ cntU.length := by
  let step : Word → Word → Word := fun _ st => trimBin (binMulW st baseBin)
  have haux : ∀ r k st, bitsToNat (forRangeAux r k st step) = bitsToNat st * (bitsToNat baseBin) ^ r := by
    intro r; induction r with
    | zero => intro k st; simp [forRangeAux]
    | succ r ih =>
        intro k st; dsimp only [forRangeAux, step]
        rw [ih (k + 1) _, trimBin_eq_natToBin, bitsToNat_natToBin, binMulW_eq, bitsToNat_natToBin,
          mul_assoc, ← pow_succ']
  exact haux cntU.length 0 acc

private theorem binPowMulW_can (cntU acc baseBin : Word) (hpos : 0 < cntU.length) :
    binPowMulW cntU acc baseBin = natToBin (bitsToNat acc * (bitsToNat baseBin) ^ cntU.length) := by
  cases hl : cntU.length with
  | zero => omega
  | succ m =>
      let step : Word → Word → Word := fun _ st => trimBin (binMulW st baseBin)
      have haux : ∀ r k st, 0 < r →
          forRangeAux r k st step = natToBin (bitsToNat st * (bitsToNat baseBin) ^ r) := by
        intro r; induction r with
        | zero => intro _ _ hr; omega
        | succ r ih =>
            intro k st _
            dsimp only [forRangeAux, step]
            cases r with
            | zero =>
                simp [forRangeAux, trimBin_eq_natToBin, binMulW_eq, bitsToNat_natToBin]
            | succ r' =>
                rw [ih (k + 1) _ (Nat.succ_pos _), trimBin_eq_natToBin, bitsToNat_natToBin,
                  binMulW_eq, bitsToNat_natToBin, mul_assoc, ← pow_succ']
      exact haux (m + 1) 0 acc (Nat.succ_pos m) ▸ (hl ▸ rfl)

private def normDenomBinW (nU wB : Word) : Word :=
  trimBin (forRange nU.length (stabEstBinW nU wB []) fun iU acc =>
    binPowMulW (dropU (true :: iU) nU) acc (stabEstBinW nU wB (true :: iU)))

private theorem stabEstBinW_can (nU wB kU : Word) :
    stabEstBinW nU wB kU = natToBin (bitsToNat (stabEstBinW nU wB kU)) := by
  have hAuxCan : ∀ r k st (f : Word → Word → Word), st = natToBin (bitsToNat st) →
      forRangeAux r k st (fun rU st => if ltU rU kU then st else trimBin (f rU st)) =
      natToBin (bitsToNat (forRangeAux r k st
        (fun rU st => if ltU rU kU then st else trimBin (f rU st)))) := by
    intro r; induction r with
    | zero => intro _ _ _ h; exact h
    | succ r ih =>
        intro k st f hst; dsimp only [forRangeAux]; split_ifs
        · exact ih (k + 1) st f hst
        · exact ih (k + 1) _ f (by rw [trimBin_eq_natToBin, bitsToNat_natToBin])
  unfold stabEstBinW forRange
  exact hAuxCan nU.length 0 (natToBin 1) _ (by rw [bitsToNat_natToBin])

private theorem core_normDenomBinW {pn pw : Word → Word} (hn : CorePolyTimeFn pn) (hw : CorePolyTimeFn pw) :
    CorePolyTimeFn (fun p => normDenomBinW (pn p) (pw p)) := by
  let step : Word → Word → Word → Word := fun z iU acc =>
    binPowMulW (dropU (true :: iU) (fstWord z)) acc (stabEstBinW (fstWord z) (sndWord z) (true :: iU))
  have hStep : CorePolyTimeFn (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_binPowMulW (core_comp2 core_dropU (core_consBit_of (core_fst_of core_snd) true)
        (core_fst_of core_fst))
      (core_snd_of core_snd) (core_stabEstBinW (core_fst_of core_fst) (core_snd_of core_fst)
        (core_consBit_of (core_fst_of core_snd) true))
  have hInit := core_stabEstBinW core_fst core_snd (core_const [])
  have hloop := core_forRange core_fst hInit hStep
    (fun z k acc => bitsToNat acc ≤ 2 ^ ((1 + k * (fstWord z).length) * ((fstWord z).length * (fstWord z).length)) ∧
      acc.length ≤ 2 * (z.length + 1) ^ 4) 2 4
    (fun z => by
      have hle := stabEstBinW_le_two_pow_sq (fstWord z) (sndWord z) []
      have hz := fstWord_length_le z
      have hCan := stabEstBinW_can (fstWord z) (sndWord z) []
      refine ⟨by simpa using hle, ?_⟩
      rw [hCan]
      have h2 := natToBin_length_le_of_le_two_pow (le_trans hle (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul hz hz)))
      have hq : z.length * z.length + 1 ≤ 2 * (z.length + 1) ^ 4 := by nlinarith [pow_two (z.length + 1)]
      exact le_trans h2 hq)
    (fun z k acc ⟨hle, hlen⟩ hk => by
      dsimp only [step]
      have hMul : bitsToNat (binPowMulW (dropU (true :: List.replicate k true) (fstWord z)) acc
          (stabEstBinW (fstWord z) (sndWord z) (true :: List.replicate k true))) ≤
          2 ^ ((1 + (k + 1) * (fstWord z).length) * ((fstWord z).length * (fstWord z).length)) := by
        rw [binPowMulW_eq, dropU_eq_drop, List.length_drop, List.length_cons, List.length_replicate]
        have hsI := stabEstBinW_le_two_pow_sq (fstWord z) (sndWord z) (true :: List.replicate k true)
        have hPow : bitsToNat (stabEstBinW (fstWord z) (sndWord z) (true :: List.replicate k true)) ^
            ((fstWord z).length - (k + 1)) ≤
            2 ^ ((fstWord z).length * ((fstWord z).length * (fstWord z).length)) := by
          refine le_trans (Nat.pow_le_pow_left hsI _) ?_
          rw [← pow_mul]
          refine Nat.pow_le_pow_right (by omega) ?_
          calc
            (fstWord z).length * (fstWord z).length * ((fstWord z).length - (k + 1)) ≤
                (fstWord z).length * (fstWord z).length * (fstWord z).length :=
              Nat.mul_le_mul_left _ (Nat.sub_le _ _)
            _ = (fstWord z).length * ((fstWord z).length * (fstWord z).length) := by ring
        refine le_trans (Nat.mul_le_mul hle hPow) ?_
        rw [← pow_add, ← Nat.add_mul, Nat.add_assoc 1, ← Nat.succ_mul]
      refine ⟨hMul, ?_⟩
      by_cases hdrop : ((dropU (true :: List.replicate k true) (fstWord z))).length = 0
      · have hE : binPowMulW (dropU (true :: List.replicate k true) (fstWord z)) acc
            (stabEstBinW (fstWord z) (sndWord z) (true :: List.replicate k true)) = acc := by
          unfold binPowMulW forRange; rw [hdrop]; rfl
        rw [hE]; exact hlen
      · rw [binPowMulW_can _ _ _ (Nat.pos_of_ne_zero hdrop), ← binPowMulW_eq]
        have hn1 := fstWord_length_le z
        have hk1 : k + 1 ≤ z.length := le_trans hk hn1
        have hExp : (1 + (k + 1) * (fstWord z).length) * ((fstWord z).length * (fstWord z).length) ≤
            (1 + z.length * z.length) * (z.length * z.length) :=
          Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul hk1 hn1) 1) (Nat.mul_le_mul hn1 hn1)
        have h2 := natToBin_length_le_of_le_two_pow (le_trans hMul (Nat.pow_le_pow_right (by omega) hExp))
        have hq : (1 + z.length * z.length) * (z.length * z.length) + 1 ≤ 2 * (z.length + 1) ^ 4 := by
          nlinarith [sq_nonneg (z.length * z.length), sq_nonneg z.length]
        exact le_trans h2 hq)
    (fun _ _ _ ⟨_, hlen⟩ _ => hlen)
  exact (core_comp core_trimBin (core_comp hloop (core_pair hn hw))).of_eq fun p => by
    simp [normDenomBinW, step, fstWord_pairWord, sndWord_pairWord]

private theorem normDenomBinW_eq {n : ℕ} {B : UpperMask n} {wB : Word}
    (hwB : bitsToUpperMask n wB = some B) :
    normDenomBinW (List.replicate n true) wB = natToBin (normDenom B) := by
  let step : Word → Word → Word := fun iU acc =>
    binPowMulW (dropU (true :: iU) (List.replicate n true)) acc
      (stabEstBinW (List.replicate n true) wB (true :: iU))
  have haux : ∀ (r k : ℕ) (acc : Word), k + r = n →
      bitsToNat acc = stabEst B 0 * ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
        (stabEst B (i.val + 1)) ^ (n - 1 - i.val) →
      bitsToNat (forRangeAux r k acc step) =
        stabEst B 0 * ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k + r),
          (stabEst B (i.val + 1)) ^ (n - 1 - i.val) := by
    intro r; induction r with
    | zero => intro k acc _ h; simpa [forRangeAux] using h
    | succ r ih =>
        intro k acc hkr hacc; dsimp only [forRangeAux, step]
        have hk : k < n := by omega
        have hSt : stabEstBinW (List.replicate n true) wB (true :: List.replicate k true) =
            natToBin (stabEst B (k + 1)) := by
          simpa [List.replicate_succ] using stabEstBinW_eq hwB (k + 1)
        have hDrop : (dropU (true :: List.replicate k true) (List.replicate n true)).length = n - 1 - k := by
          rw [dropU_eq_drop, List.length_drop, List.length_cons, List.length_replicate, List.length_replicate]; omega
        have hNext : bitsToNat (binPowMulW (dropU (true :: List.replicate k true) (List.replicate n true)) acc
            (stabEstBinW (List.replicate n true) wB (true :: List.replicate k true))) =
            stabEst B 0 * ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k + 1),
              (stabEst B (i.val + 1)) ^ (n - 1 - i.val) := by
          rw [binPowMulW_eq, hDrop, hSt, bitsToNat_natToBin, hacc, mul_assoc]
          have hIns : (Finset.univ.filter fun i : Fin n => i.val < k + 1) =
              insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n => i.val < k) := by
            ext i; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]; omega
          have hNot : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.val < k) := by simp
          rw [hIns, Finset.prod_insert hNot, mul_comm ((stabEst B (k + 1)) ^ (n - 1 - k))]
        simpa [show k + (r + 1) = (k + 1) + r by omega] using ih (k + 1) _ (by omega) hNext
  unfold normDenomBinW normDenom forRange
  rw [trimBin_eq_natToBin]
  congr 1
  have h0 : bitsToNat (stabEstBinW (List.replicate n true) wB []) = stabEst B 0 := by
    simpa [bitsToNat_natToBin] using congrArg bitsToNat (stabEstBinW_eq hwB 0)
  have hF := haux n 0 (stabEstBinW (List.replicate n true) wB []) (Nat.zero_add n) (by simp [h0])
  simpa [Finset.filter_true_of_mem (fun (i : Fin n) _ => i.isLt), step] using hF

private def orbitPinPairLeafW (x₀ wB nU idxU w : Word) : Word :=
  let qr := unaryDivModU idxU nU
  let iU := fstWord qr; let jU := sndWord qr
  if ltU iU nU && ltU jU nU then
    if ltU iU jU then
      if matBitB wB nU iU jU then
        if w.isEmpty then [false, false]
        else if (w.headD false) == false then
          if isIsoMatB x₀ x₀ nU w.tail && allPrefixFixB nU w.tail iU &&
              eqLenU (findImgW w.tail nU iU) jU then [true, true]
          else [false, false]
        else [false, false]
      else dGapPairLeafW x₀ nU idxU w
    else if allFalse w then [true, true] else [false, false]
  else [false, false]

private theorem core_orbitPinPairLeafW {px pwB pn pidx pw : Word → Word}
    (hx : CorePolyTimeFn px) (hwB : CorePolyTimeFn pwB) (hn : CorePolyTimeFn pn)
    (hidx : CorePolyTimeFn pidx) (hw : CorePolyTimeFn pw) :
    CorePolyTimeFn (fun p => orbitPinPairLeafW (px p) (pwB p) (pn p) (pidx p) (pw p)) := by
  let ctxFn := fun p => pairWord (pairWord (px p) (pwB p)) (pairWord (pn p) (pairWord (pidx p) (pw p)))
  have hctx := core_pair (core_pair hx hwB) (core_pair hn (core_pair hidx hw))
  have cx := core_fst_of core_fst; have cwB := core_snd_of core_fst
  have cn := core_fst_of core_snd; have cidx := core_fst_of (core_snd_of core_snd)
  have cw := core_snd_of (core_snd_of core_snd); have cwT := core_tailW_of cw
  have cqr := core_comp2 core_unaryDivModU cidx cn; have ciU := core_fst_of cqr; have cjU := core_snd_of cqr
  have hTrans := core_andB (core_andB (core_isIsoMatB cx cx cn cwT) (core_allPrefixFixB cn cwT ciU))
    (core_comp2_bool core_eqLenU (core_findImgW cwT cn ciU) cjU)
  have hMat := core_matBitB cwB cn ciU cjU
  have hTrue := core_iteBool (core_isNil_of cw) (core_const [false, false])
    (core_iteBool (core_eq (core_headBit_of cw) (core_const [false]))
      (core_iteBool hTrans (core_const [true, true]) (core_const [false, false]))
      (core_const [false, false]))
  have hLt := core_iteBool hMat hTrue (core_dGapPairLeafW cx cn cidx cw)
  have hIn := core_iteBool (core_comp2_bool core_ltU ciU cjU) hLt
    (core_iteBool (core_allFalse_of cw) (core_const [true, true]) (core_const [false, false]))
  exact (core_comp (core_iteBool (core_andB (core_comp2_bool core_ltU ciU cn) (core_comp2_bool core_ltU cjU cn))
    hIn (core_const [false, false])) hctx).of_eq fun p => by
    dsimp only [orbitPinPairLeafW]
    simp only [fstWord_pairWord, sndWord_pairWord]
    cases pw p with
    | nil => rfl
    | cons b _ => cases b <;> rfl

private theorem orbitPinPairLeafW_eq {n : ℕ} {G₀ : Graph n} {B : UpperMask n} {x₀ wB : Word}
    (hx0 : ∀ u v : Fin n, x₀.getD (u.val * n + v.val) false = G₀.adj u v)
    (hwB : bitsToUpperMask n wB = some B) (idxU w : Word) :
    orbitPinPairLeafW x₀ wB (List.replicate n true) idxU w = encSign (orbitPinPairLeaf G₀ B idxU.length w) := by
  have hwEq := eq_upperMaskToBits_of_bitsToUpperMask hwB
  unfold orbitPinPairLeafW orbitPinPairLeaf; dsimp only
  by_cases hn0 : n = 0
  · subst hn0; simp [unaryDivModU, ltU_eq_decide]; rfl
  · have hPos : 0 < n := Nat.pos_of_ne_zero hn0
    have hqr : unaryDivModU idxU (List.replicate n true) =
        pairWord (List.replicate (idxU.length / n) true) (List.replicate (idxU.length % n) true) := by
      simpa using unaryDivModU_eq idxU (List.replicate n true) (by simpa using hPos)
    rw [hqr, fstWord_pairWord, sndWord_pairWord]
    simp only [ltU_eq_decide, List.length_replicate]
    by_cases hi : idxU.length / n < n
    · have hj : idxU.length % n < n := Nat.mod_lt _ hPos
      simp only [hi, hj, ↓reduceDIte, decide_true, Bool.and_self, ↓reduceIte]
      let i : Fin n := ⟨idxU.length / n, hi⟩; let j : Fin n := ⟨idxU.length % n, hj⟩
      by_cases hij : idxU.length / n < idxU.length % n
      · simp only [hij, decide_true, ↓reduceIte]
        have hBit : matBitB wB (List.replicate n true) (List.replicate i.val true)
            (List.replicate j.val true) = B.val i j := by
          rw [matBitB_eq, List.length_replicate, List.length_replicate, List.length_replicate,
            hwEq, upperMaskToBits_getD]
        rw [hBit]
        by_cases hBv : B.val i j = true
        · have hBv' : B.val ⟨idxU.length / n, hi⟩ ⟨idxU.length % n, hj⟩ = true := hBv
          simp only [hBv, hBv', ↓reduceIte]
          cases w with
          | nil => rfl
          | cons b rest =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
              cases b
              · simp only [beq_self_eq_true, ↓reduceIte]
                have hIso := isIsoMatB_eq (G₀ := G₀) (G₁ := G₀) hx0 hx0 (w := rest)
                simp only [isoSet] at hIso; simp only [hIso]
                cases hm : matBitsToPerm n rest with
                | none => rfl
                | some π =>
                    have hw := eq_permToMatBits_of_matBitsToPerm hm; subst hw
                    have hPi : (∀ k : Fin n, k.val < i.val → π k = k) ↔
                        (∀ k : Fin n, k.val < idxU.length / n → π k = k) := Iff.rfl
                    have hiVal : i.val = idxU.length / n := rfl
                    rw [allPrefixFixB_eq π i.val, findImgW_permToMatBits π i, eqLenU_eq_decide,
                      List.length_replicate, List.length_replicate]
                    by_cases hA : IsAut G₀ π
                    · by_cases hP : ∀ k : Fin n, k.val < i.val → π k = k
                      · by_cases hE : (π ⟨idxU.length / n, hi⟩).val = idxU.length % n
                        · have hi' : π ⟨idxU.length / n, hi⟩ = ⟨idxU.length % n, hj⟩ := Fin.ext hE
                          simp [hA, eq_true hP, eq_true (hPi.mp hP), hE, hi',
                            mem_autTrans, mem_autStab, mem_autSet, i, j, encSign]
                        · have hi' : π ⟨idxU.length / n, hi⟩ ≠ ⟨idxU.length % n, hj⟩ :=
                            fun hh => hE (congrArg Fin.val hh)
                          simp [hA, eq_true hP, eq_true (hPi.mp hP), hE, hi',
                            mem_autTrans, mem_autStab, mem_autSet, i, j, encSign]
                      · simp [hA, eq_false hP, eq_false (mt hPi.mpr hP),
                          mem_autTrans, mem_autStab, mem_autSet, hiVal, encSign]
                    · simp [hA, mem_autTrans, mem_autSet, encSign]
              · simp [encSign]
        · have hBf : B.val i j = false := Bool.eq_false_iff.mpr hBv
          have hBf' : B.val ⟨idxU.length / n, hi⟩ ⟨idxU.length % n, hj⟩ = false := hBf
          simp only [hBf, hBf', Bool.false_eq_true, ↓reduceIte]
          exact dGapPairLeafW_eq hx0 idxU w
      · simp only [hij, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases allFalse w <;> rfl
    · simp [hi]; rfl

private theorem bmPolyLen_giWitnessLen : bmPolyLen giWitnessLen := by
  have hHalf : bmPolyLen (fun L => L / 2) :=
    ⟨polyBound_mono (fun L => Nat.div_le_self L 2) polyBound_id,
      core_halveW.of_eq fun u => halveW_eq_replicate u⟩
  exact bmPolyLen_add hHalf (bmPolyLen_add hHalf
    (bmPolyLen_add (bmPolyLen_mul hHalf (bmPolyLen_add hHalf (bmPolyLen_const 1)))
      (bmPolyLen_mul bmPolyLen_id (bmPolyLen_add (bmPolyLen_const 1) bmPolyLen_id))))

private theorem decodeGraphPair_some_eq {x : Word} {n : ℕ} {G₀ G₁ : Graph n}
    (h : decodeGraphPair x = some ⟨n, (G₀, G₁)⟩) :
    x.length = 2 * (n * n) ∧ n = Nat.sqrt (x.length / 2) ∧
      decodeGraph (x.take (n * n)) = some ⟨n, G₀⟩ ∧
      decodeGraph (x.drop (n * n)) = some ⟨n, G₁⟩ := by
  unfold decodeGraphPair at h; dsimp only at h
  split_ifs at h with hLen
  cases hg0 : decodeGraph (x.take (Nat.sqrt (x.length / 2) * Nat.sqrt (x.length / 2))) with
  | none => rw [hg0] at h; cases h
  | some g0 =>
      cases hg1 : decodeGraph (x.drop (Nat.sqrt (x.length / 2) * Nat.sqrt (x.length / 2))) with
      | none => rw [hg0, hg1] at h; cases h
      | some g1 =>
          rw [hg0, hg1] at h
          rcases g0 with ⟨n0, H0⟩; rcases g1 with ⟨n1, H1⟩
          dsimp only at h; split_ifs at h with hn0 hn1
          cases h; subst hn0 hn1
          exact ⟨hLen, rfl, hg0, hg1⟩

private def giPinStepW (x ww idxU acc : Word) : Word :=
  let halfU := halveW x; let nU := unarySqrtW halfU
  let mU := List.replicate (nU.length * nU.length) true
  let wB := takeU halfU ww
  let wPin := takeU (List.replicate (halfU.length * (true :: halfU).length) true)
    (dropU halfU (dropU halfU ww))
  signMulW acc (orbitPinPairLeafW (takeU mU x) wB nU idxU
    (takeU (true :: halfU) (dropU (List.replicate (idxU.length * (true :: halfU).length) true) wPin)))

private def giGapAuxW (x ww : Word) : Word :=
  let halfU := halveW x; let nU := unarySqrtW halfU
  let mU := List.replicate (nU.length * nU.length) true
  let x₀ := takeU mU x; let x₁ := dropU mU x
  let wB := takeU halfU ww; let r1 := dropU halfU ww
  let wIso := takeU halfU r1; let r2 := dropU halfU r1
  let pinLen := List.replicate (halfU.length * (true :: halfU).length) true
  let wScal := dropU pinLen r2
  if (eqLenU x (mU ++ mU) && validGraphB x₀ && validGraphB x₁) && isUpperMaskB nU wB then
    let sIso := if isIsoMatB x₀ x₁ nU wIso then [true, true] else [false, false]
    let sPin := forRange halfU.length (encSign .accept) (giPinStepW x ww)
    let sScal := if binLtW (trimBin wScal) (binDivW (giTargetBinW x) (normDenomBinW nU wB))
      then [true, true] else [false, false]
    signMulW (signMulW sIso sPin) sScal
  else [false, false]

private def giGapLeafW (z : Word) : Word :=
  giGapAuxW (fstWord z) ((sndWord z).take (giWitnessLen (fstWord z).length))

private theorem core_giGapLeafW : CorePolyTimeFn giGapLeafW := by
  have hww : CorePolyTimeFn (fun z => (sndWord z).take (giWitnessLen (fstWord z).length)) :=
    (core_comp2 core_takeU (core_comp bmPolyLen_giWitnessLen.2 core_fst) core_snd).of_eq fun z => by
      rw [takeU_eq_take, List.length_replicate]
  let cx := core_fst; let chalf := core_comp core_halveW cx
  let cn := core_comp core_unarySqrtW chalf
  let cm := core_unaryLenMul cn cn
  let cx0 := core_comp2 core_takeU cm cx; let cx1 := core_comp2 core_dropU cm cx
  let cwB := core_comp2 core_takeU chalf hww; let cr1 := core_comp2 core_dropU chalf hww
  let cwIso := core_comp2 core_takeU chalf cr1; let cr2 := core_comp2 core_dropU chalf cr1
  let cpinLen := core_unaryLenMul chalf (core_consBit_of chalf true)
  let cwScal := core_comp2 core_dropU cpinLen cr2
  have hValid := core_andB (core_andB (core_comp2_bool core_eqLenU cx (core_append cm cm))
    ((core_comp core_validGraphB cx0).of_eq fun _ => rfl))
    ((core_comp core_validGraphB cx1).of_eq fun _ => rfl)
  have hMask := core_isUpperMaskB cn cwB
  have hsIso := core_iteBool (core_isIsoMatB cx0 cx1 cn cwIso)
    (core_const [true, true]) (core_const [false, false])
  let gStep : Word → Word → Word → Word := fun z' idxU acc =>
    giPinStepW (fstWord z') (sndWord z') idxU acc
  have hPinStep : CorePolyTimeFn (fun p => gStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let pX := core_fst_of core_fst; let pW := core_snd_of core_fst
    let pHalf := core_comp core_halveW pX; let pN := core_comp core_unarySqrtW pHalf
    let pM := core_unaryLenMul pN pN
    let pWB := core_comp2 core_takeU pHalf pW
    let pWPin := core_comp2 core_takeU (core_unaryLenMul pHalf (core_consBit_of pHalf true))
      (core_comp2 core_dropU pHalf (core_comp2 core_dropU pHalf pW))
    let pIdx := core_fst_of core_snd; let pAcc := core_snd_of core_snd
    let pSlice := core_comp2 core_takeU (core_consBit_of pHalf true)
      (core_comp2 core_dropU (core_unaryLenMul pIdx (core_consBit_of pHalf true)) pWPin)
    exact (core_comp2 core_signMulW pAcc
      (core_orbitPinPairLeafW (core_comp2 core_takeU pM pX) pWB pN pIdx pSlice)).of_eq fun p => by
      dsimp only [gStep, giPinStepW]
  have hPinLoop := core_forRange (core_comp core_halveW core_fst) (core_const (encSign .accept)) hPinStep
    (fun _ _ st => st.length = 2) 2 0 (fun _ => rfl) (fun _ _ _ _ _ => signMulW_length _ _)
    (fun _ _ _ h2 _ => by simp [h2])
  have hsPin : CorePolyTimeFn (fun z => forRange (halveW (fstWord z)).length (encSign .accept)
      (giPinStepW (fstWord z) ((sndWord z).take (giWitnessLen (fstWord z).length)))) :=
    (core_comp hPinLoop (core_pair core_fst hww)).of_eq fun z => by
      dsimp only [forRange, gStep]; simp only [fstWord_pairWord, sndWord_pairWord]
  have hsScal := core_iteBool (core_comp2_bool core_binLtW (core_comp core_trimBin cwScal)
      (core_comp2 core_binDivW (core_comp core_giTargetBinW cx) (core_normDenomBinW cn cwB)))
    (core_const [true, true]) (core_const [false, false])
  have hBody := core_iteBool (core_andB hValid hMask)
    (core_comp2 core_signMulW (core_comp2 core_signMulW hsIso hsPin) hsScal) (core_const [false, false])
  exact hBody.of_eq fun z => by dsimp only [giGapLeafW, giGapAuxW]

private theorem giGapAuxW_eq (x ww : Word) :
    giGapAuxW x ww = encSign (giGapNTM.leaf x ww) := by
  unfold giGapAuxW giGapNTM; dsimp only
  cases hd : decodeGraphPair x with
  | none =>
      have hv : (eqLenU x (List.replicate ((unarySqrtW (halveW x)).length *
            (unarySqrtW (halveW x)).length) true ++
          List.replicate ((unarySqrtW (halveW x)).length * (unarySqrtW (halveW x)).length) true) &&
          validGraphB (takeU (List.replicate ((unarySqrtW (halveW x)).length *
            (unarySqrtW (halveW x)).length) true) x) &&
          validGraphB (dropU (List.replicate ((unarySqrtW (halveW x)).length *
            (unarySqrtW (halveW x)).length) true) x)) = false := by
        rw [Bool.eq_false_iff]; intro ht
        simp only [Bool.and_eq_true, eqLenU_eq_decide, decide_eq_true_eq, List.length_append,
          List.length_replicate, unarySqrtW_eq_replicate, halveW_eq_replicate, takeU_eq_take,
          dropU_eq_drop, validGraphB_eq, Option.isSome_iff_exists] at ht
        rcases ht with ⟨⟨hLx, ⟨⟨n0, G0⟩, hG0⟩⟩, ⟨⟨n1, G1⟩, hG1⟩⟩
        let n := Nat.sqrt (x.length / 2)
        have hLx' : x.length = 2 * (n * n) := by dsimp only [n] at hLx ⊢; omega
        have hEqL : (x.take (Nat.sqrt (x.length / 2) * Nat.sqrt (x.length / 2))).length = n * n := by
          rw [List.length_take]; dsimp only [n]; omega
        have hn0 : n0 = n := by
          unfold decodeGraph at hG0; dsimp only at hG0; split_ifs at hG0
          cases hG0; rw [hEqL, Nat.sqrt_eq]
        have hEqR : (x.drop (Nat.sqrt (x.length / 2) * Nat.sqrt (x.length / 2))).length = n * n := by
          rw [List.length_drop]; dsimp only [n]; omega
        have hn1 : n1 = n := by
          unfold decodeGraph at hG1; dsimp only at hG1; split_ifs at hG1
          cases hG1; rw [hEqR, Nat.sqrt_eq]
        have hP : decodeGraphPair x = some ⟨n, (hn0 ▸ G0, hn1 ▸ G1)⟩ := by
          unfold decodeGraphPair; dsimp only
          have hIf : (x.length = 2 * ((x.length / 2).sqrt * (x.length / 2).sqrt)) = True := eq_true hLx'
          rw [hG0, hG1]
          simp only [hIf, ↓reduceIte]
          split_ifs
          · rfl
          · exact absurd hn0 ‹_›
        rw [hd] at hP; cases hP
      simp only [hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
  | some p =>
      rcases p with ⟨m, H0, H1⟩
      obtain ⟨hxLen, hmSqrt, hg0', hg1'⟩ := decodeGraphPair_some_eq hd
      have hm : x.length / 2 = m * m := by rw [hxLen]; omega
      have hX0Adj : ∀ u v : Fin m,
          (x.take (m * m)).getD (u.val * m + v.val) false = H0.adj u v :=
        fun u v => decodeGraph_adj hg0' u v
      have hX1Adj : ∀ u v : Fin m,
          (x.drop (m * m)).getD (u.val * m + v.val) false = H1.adj u v :=
        fun u v => decodeGraph_adj hg1' u v
      have hv : (eqLenU x (List.replicate ((unarySqrtW (halveW x)).length *
            (unarySqrtW (halveW x)).length) true ++
          List.replicate ((unarySqrtW (halveW x)).length *
            (unarySqrtW (halveW x)).length) true) &&
          validGraphB (takeU (List.replicate ((unarySqrtW (halveW x)).length *
            (unarySqrtW (halveW x)).length) true) x) &&
          validGraphB (dropU (List.replicate ((unarySqrtW (halveW x)).length *
            (unarySqrtW (halveW x)).length) true) x)) = true := by
        simp only [Bool.and_eq_true, eqLenU_eq_decide, decide_eq_true_eq, List.length_append,
          unarySqrtW_eq_replicate, halveW_eq_replicate, hm, Nat.sqrt_eq,
          List.length_replicate, takeU_eq_take, dropU_eq_drop, validGraphB_eq]
        refine ⟨⟨by omega, ?_⟩, ?_⟩ <;> [rw [hg0']; rw [hg1']] <;> rfl
      rw [hv]
      simp only [Bool.true_and, unarySqrtW_eq_replicate, halveW_eq_replicate, List.length_replicate,
        takeU_eq_take, dropU_eq_drop, hm, Nat.sqrt_eq]
      cases hB : bitsToUpperMask m (ww.take (m * m)) with
      | none =>
          have hMb : isUpperMaskB (List.replicate m true) (ww.take (m * m)) = false :=
            Bool.eq_false_iff.mpr (mt isUpperMaskB_iff.mp (by rw [hB]; simp))
          simp only [hMb, Bool.false_eq_true, ↓reduceIte]; rfl
      | some B =>
          have hMb : isUpperMaskB (List.replicate m true) (ww.take (m * m)) = true :=
            isUpperMaskB_iff.mpr (by rw [hB]; simp)
          simp only [hMb, ↓reduceIte]
          have hsI := isIsoMatB_eq hX0Adj hX1Adj (w := (ww.drop (m * m)).take (m * m))
          have hnDen := normDenomBinW_eq hB
          have hTarg : giTargetBinW x = natToBin (giTarget m) := by
            rw [giTargetBinW_eq]; unfold giTargetOfLen; rw [hm, Nat.sqrt_eq]
          have hPinF : giPinStepW x ww = fun idxU acc =>
              signMulW acc (encSign (orbitPinPairLeaf H0 B idxU.length
                ((((ww.drop (m * m)).drop (m * m)).take (m * m * (m * m + 1))).drop
                  (idxU.length * (m * m + 1)) |>.take (m * m + 1)))) := by
            funext idxU acc; unfold giPinStepW; dsimp only
            simp only [unarySqrtW_eq_replicate, halveW_eq_replicate, List.length_replicate,
              takeU_eq_take, dropU_eq_drop, List.length_cons, hm, Nat.sqrt_eq]
            exact congrArg (signMulW acc) (orbitPinPairLeafW_eq hX0Adj hB idxU _)
          have hPinL : forRange (m * m) (encSign .accept) (giPinStepW x ww) =
              encSign (LeafSign.listProd ((List.finRange (m * m)).map fun i =>
                orbitPinPairLeaf H0 B i.val
                  ((((ww.drop (m * m)).drop (m * m)).take (m * m * (m * m + 1))).drop
                    (i.val * (m * m + 1)) |>.take (m * m + 1)))) := by
            rw [hPinF]
            simpa [forRange, LeafSign.mul] using forRangeAux_signMulW_finRange (m * m) 0 .accept
              (fun i => orbitPinPairLeaf H0 B i
                ((((ww.drop (m * m)).drop (m * m)).take (m * m * (m * m + 1))).drop
                  (i * (m * m + 1)) |>.take (m * m + 1)))
          have hFinMap : ∀ (a b : ℕ) (f : ℕ → LeafSign), a = b →
              ((List.finRange a).map fun i : Fin a => f i.val) =
                (List.finRange b).map fun i : Fin b => f i.val := by
            intro a b f h; subst h; rfl
          have hFinR := hFinMap (x.length / 2) (m * m) (fun i => orbitPinPairLeaf H0 B i
            ((((ww.drop (m * m)).drop (m * m)).take (m * m * (m * m + 1))).drop
              (i * (m * m + 1)) |>.take (m * m + 1))) hm
          simp only [hPinL, hFinR, List.length_replicate, hsI, hnDen, hTarg, binDivW_eq, bitsToNat_natToBin,
            binLtW_eq_decide, trimBin_eq_natToBin]
          simp only [List.drop_drop, List.length_cons, List.length_replicate, decide_eq_true_eq]
          have hT_enc : ([true, true] : Word) = encSign .accept := rfl
          have hF_enc : ([false, false] : Word) = encSign .neutral := rfl
          cases hmI : matBitsToPerm m ((ww.drop (m * m)).take (m * m)) with
          | none =>
              simp only [Bool.false_eq_true, ↓reduceIte, hT_enc, hF_enc]
              split_ifs <;> simp only [signMulW_encSign, leafSign_neutral_mul, leafSign_mul_neutral]
          | some π =>
              simp only [decide_eq_true_eq, hT_enc, hF_enc]
              split_ifs <;> simp only [signMulW_encSign, leafSign_accept_mul, leafSign_mul_accept,
                leafSign_neutral_mul, leafSign_mul_neutral]

private theorem bmPolySigned_giGapNTM : bmPolySigned giGapNTM :=
  ⟨bmPolyLen_giWitnessLen, (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_giGapLeafW.of_eq fun z =>
    giGapAuxW_eq (fstWord z) ((sndWord z).take (giGapNTM.wLen (fstWord z).length)))⟩

/-- Clocked graph-basis interface certifying polynomial-time computability of the concrete KST92
graph machines (`validGraphNTM`, `rigidGapNTM`, `giGapNTM`) and `giTargetOfLen` in `ℬ`. -/
structure ClockedKSTGraphBasis (ℬ : ClockedGapPBasis) : Prop where
  -- `rigidGapNTM` belongs to `ℬ.PolySigned`.
  poly_rigidGap : ℬ.PolySigned rigidGapNTM
  -- `validGraphNTM` belongs to `ℬ.PolySigned`.
  poly_validGraph : ℬ.PolySigned validGraphNTM
  -- `giGapNTM` belongs to `ℬ.PolySigned`.
  poly_giGap : ℬ.PolySigned giGapNTM
  -- `giTargetOfLen` belongs to `ℬ.PolyTarget`.
  polyTarget_giTarget : ℬ.PolyTarget giTargetOfLen

/-- Concrete `BinaryMachine` witness `bmKSTGraphBasis : ClockedKSTGraphBasis bmClockedGapPBasis`. -/
theorem bmKSTGraphBasis : ClockedKSTGraphBasis bmClockedGapPBasis where
  poly_rigidGap := bmPolySigned_rigidGapNTM
  poly_validGraph := bmPolySigned_validGraphNTM
  poly_giGap := bmPolySigned_giGapNTM
  polyTarget_giTarget := bmPolyTarget_giTargetOfLen

/-- **Clocked `GA, co-GA ∈ SPP` (`clocked_kst92_ga_and_coga_in_SPP`):**
Both Graph Automorphism (`gaLang`), its rigid complement (`coGaLang`), and `¬ gaLang` lie in
`SPP ⊆ ⊕P ∩ C=P ∩ PP` over `ℬ`. -/
theorem clocked_kst92_ga_and_coga_in_SPP {ℬ : ClockedGapPBasis} (hG : ClockedKSTGraphBasis ℬ) :
    InSPP' ℬ gaLang ∧ InSPP' ℬ coGaLang ∧ InSPP' ℬ (fun x => ¬ gaLang x) := by
  have hCoGA : InSPP' ℬ coGaLang :=
    ⟨rigidGapNTM.gap, ⟨rigidGapNTM, hG.poly_rigidGap, fun _ => rfl⟩, rigidGapNTM_gap_spec⟩
  have hGA : InSPP' ℬ gaLang :=
    ⟨gaGapNTM.gap, ⟨gaGapNTM, ℬ.poly_add hG.poly_validGraph (ℬ.poly_neg hG.poly_rigidGap),
      fun _ => rfl⟩, gaGapNTM_gap_spec⟩
  have hComp : InSPP' ℬ (fun x => ¬ gaLang x) :=
    ⟨fun x => 1 - gaGapNTM.gap x,
      ⟨SignedNTM.one.sub gaGapNTM,
        ℬ.poly_add ℬ.poly_one (ℬ.poly_neg (ℬ.poly_add hG.poly_validGraph (ℬ.poly_neg hG.poly_rigidGap))),
        fun x => by simp [SignedNTM.gap_sub]⟩,
      fun x => ⟨fun hn => by dsimp only; rw [(gaGapNTM_gap_spec x).2 hn]; simp,
        fun hn => by dsimp only; have h1 := (gaGapNTM_gap_spec x).1 (not_not.mp hn); rw [h1]; simp⟩⟩
  exact ⟨hGA, hCoGA, hComp⟩

/-- **Clocked `GI ∈ LWPP` (`clocked_kst92_gi_in_LWPP`):**
Graph Isomorphism (`giLang`) and `GNI` lie in `InLWPP' ℬ`, and `giLang ∈ InPP' ℬ ∩ InCEqP' ℬ`. -/
theorem clocked_kst92_gi_in_LWPP {ℬ : ClockedGapPBasis} (hG : ClockedKSTGraphBasis ℬ) :
    InLWPP' ℬ giLang ∧ InLWPP' ℬ (fun x => ¬ giLang x) ∧ InPP' ℬ giLang ∧ InCEqP' ℬ giLang := by
  have hGI : InLWPP' ℬ giLang :=
    ⟨giGapNTM.gap, giTargetOfLen, ⟨giGapNTM, hG.poly_giGap, fun _ => rfl⟩,
      hG.polyTarget_giTarget, giTargetOfLen_pos, giGapNTM_gap_spec⟩
  obtain ⟨M, hM, hTarget⟩ := ℬ.polyTarget_inGapP hG.polyTarget_giTarget
  have hComp : InLWPP' ℬ (fun x => ¬ giLang x) :=
    ⟨fun x => M.gap x - giGapNTM.gap x, giTargetOfLen,
      ⟨M.sub giGapNTM, ℬ.poly_add hM (ℬ.poly_neg hG.poly_giGap), fun x => by simp [SignedNTM.gap_sub]⟩,
      hG.polyTarget_giTarget, giTargetOfLen_pos, fun x =>
        ⟨fun hn => by dsimp only; rw [hTarget x, (giGapNTM_gap_spec x).2 hn, sub_zero],
         fun hn => by dsimp only; rw [hTarget x, (giGapNTM_gap_spec x).1 (not_not.mp hn), sub_self]⟩⟩
  have hPP : InPP' ℬ giLang := ⟨giGapNTM.gap, ⟨giGapNTM, hG.poly_giGap, fun _ => rfl⟩, fun x =>
    ⟨fun hx => by rw [(giGapNTM_gap_spec x).1 hx]; exact Int.natCast_pos.mpr (giTargetOfLen_pos _),
     fun hgt => by by_contra hnx; rw [(giGapNTM_gap_spec x).2 hnx] at hgt; simp at hgt⟩⟩
  have hCEq : InCEqP' ℬ giLang := ⟨fun x => M.gap x - giGapNTM.gap x,
    ⟨M.sub giGapNTM, ℬ.poly_add hM (ℬ.poly_neg hG.poly_giGap), fun x => by simp [SignedNTM.gap_sub]⟩,
    fun x => ⟨fun hx => by dsimp only; rw [hTarget x, (giGapNTM_gap_spec x).1 hx, sub_self],
      fun h0 => by
        dsimp only at h0
        by_contra hnx
        rw [hTarget x, (giGapNTM_gap_spec x).2 hnx, sub_zero] at h0
        have := giTargetOfLen_pos x.length; omega⟩⟩
  exact ⟨hGI, hComp, hPP, hCEq⟩

/-- **Clocked Main Graph Lowness Synthesis (`clocked_kst92_graph_lowness_synthesis`):**
For any `ClockedKSTGraphBasis ℬ` (in particular `bmKSTGraphBasis`):
- `PP^{GI} = PP`, `C=P^{GI} = C=P`, `LWPP^{GI} = LWPP`;
- `SPP^{GA} = SPP`, `⊕P^{GA} = ⊕P`, `PP^{GA} = PP`, `C=P^{GA} = C=P`;
- `NP`-completeness barrier: any class `𝒞` Turing-reducible to `GI` collapses into `LWPP` and is
  low for `PP` and `C=P`. -/
theorem clocked_kst92_graph_lowness_synthesis {ℬ : ClockedGapPBasis} (hG : ClockedKSTGraphBasis ℬ) :
    (InPPOracle' ℬ giLang = InPP' ℬ ∧ InCEqPOracle' ℬ giLang = InCEqP' ℬ ∧
      InLWPPOracle' ℬ giLang = InLWPP' ℬ) ∧
    (InSPPOracle' ℬ gaLang = InSPP' ℬ ∧ InParityPOracle' ℬ gaLang = InParityP' ℬ ∧
      InPPOracle' ℬ gaLang = InPP' ℬ ∧ InCEqPOracle' ℬ gaLang = InCEqP' ℬ) ∧
    (∀ (𝒞 : (Word → Prop) → Prop), (∀ L, 𝒞 L → PolyTuringRed' ℬ L giLang) →
      ∀ L, 𝒞 L → InLWPP' ℬ L ∧ InPPOracle' ℬ L = InPP' ℬ ∧ InCEqPOracle' ℬ L = InCEqP' ℬ) := by
  have hGI := clocked_kst92_LWPP_low_for_PP_and_CEqP giLang (clocked_kst92_gi_in_LWPP hG).1
  refine ⟨hGI, clocked_kst92_SPP_low_for_SPP_and_ParityP gaLang (clocked_kst92_ga_and_coga_in_SPP hG).1,
    fun 𝒞 hHard L hLC => ?_⟩
  have hLWPP : InLWPP' ℬ L := (congrFun hGI.2.2 L).mp (polyTuringRed'_subset_inLWPPOracle (hHard L hLC)).2
  exact ⟨hLWPP, (clocked_kst92_LWPP_low_for_PP_and_CEqP L hLWPP).1,
    (clocked_kst92_LWPP_low_for_PP_and_CEqP L hLWPP).2.1⟩

end ClockedKST92LownessAndGraphs

end PNP.ClockedKST92GapPBasisAndRefutationRepairCore
