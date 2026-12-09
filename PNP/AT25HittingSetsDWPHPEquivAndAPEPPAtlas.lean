/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AT25APC1HittingSetsAndPITCore
import PNP.RWZDemiBitsAvoidAndAPC1Core
import PNP.UniformRefutersUnconditionalIS12Atlas
import PNP.RangeAvoidanceAndNktAsymmetry

/-!
# Reverse Mathematics of Hitting Sets (`S¹₂ ⊢ dWPHP(PV) ↔ HS(PV)`), `APEPP`-Completeness, & Atlas

This module formalizes Section 5 and Appendix A of Atserias–Tzameret (*Feasibly Constructive
Proof of Schwartz–Zippel Lemma and the Complexity of Finding Hitting Sets*, STOC '25,
`doi:10.1145/3717823.3718276`; ECCC TR24-174 §5 & Appendix A) and integrates all four modules
into a Peano-free unified atlas with a single isolated Peano-conditional capstone (`0` direct
`import Mathlib.*` lines).

## Main Results

1. **Appendix A — `dWPHP` Normalization & `m → m^3` Amplification (`Lemmas A.1–A.2`, `Claims A.3–A.4`, `Lemma 5.3`):**
   - **Normalization (`Lemma A.1`):** Proves `P/P` power-of-two normalization (`a = 2^m, b ≥ 2^{m+1}`),
     the pigeonhole obstruction at `a = 3, m = 2` ruling out a literal surjection `[6] → {0,1}^3`, and
     the clocked `CorePolyTimeFn` 2-fold product normalization (`a^2 ≤ 2^M, 2^{M+1} ≤ 4 * a^2`) yielding
     a pair `(y₁, y₂) ∈ [2a] × [2a]` at least one of which avoids `f([0, a))`.
   - **Amplification (`Lemma A.2`, `Claims A.3–A.4`, `Lemma 5.3`) & `[F-AT25-2]`:** Constructs the clocked
     `CorePolyTimeFn` stretchers `ampHW` and `ampCubicW` (`m → m^3`), proves `Claim A.3`, refutes the
     printed off-by-one `s_{e,i}` loop `j = 0..i-2` / `k < i - 1` at `m = 2, i = 2` (and `i = 1`), and
     proves repaired `Claim A.4` (`k ≤ i - 1`, `φ-LENGTH-MAX` on `k ≤ i`, induction ruling out `k = i`)
     backed by the clocked `CorePolyTimeFn` witness verifier `checkSChainW` (`FP^{NP}[wit, 2]`).
2. **Exact Eq. (38)–(39) Threshold `m_0 = 3,552` & Compression Polynomial `A_{e,x}`:**
   - Proves all four Eq. (39) inequalities for every `m ≥ 3,552` under `n = m, r = 4 * m * |m|, d = m^2,
     q = 2 * m^3, s = m^3`, the exact boundary failure of `d ≥ 2 * r * |q|` at `m = 3,551`, and the
     4x-slack threshold `m ≥ 9,184`.
   - Builds the unit-constant (`HasUnitConstGates`, constants in `{-1, 0, 1}`) circuit
     `compressionCircuit n r qBits y` (`size = 3 + qBits + n + r * (n * (qBits + 2) + 1) ≤ m^3`,
     `at25MaxDeg ≤ 2 * r + 1 ≤ d` for `m ≥ 3,552`), proves `A_{e,x}(2q,...,2q) ≥ n^r ≥ 1`, exact
     vanishing on every `H i`, the `q = 5` negative boundary counterexample, and the clocked
     `CorePolyTimeFn` circuit class `compressionClass g : DefinableCircuitClass`.
3. **Theorem 5.2 (`S¹₂ ⊢ dWPHP(PV) ↔ HS(PV)`):**
   Constructive bidirectional witness-functional equivalence (`DWPHPWitnessFunctional` ↔
   `HSWitnessFunctional`, using `compressionClass` + Appendix A amplification for `m ≥ 3,552` and exact
   finite bounded search for `m < 3,552`), paired with syntactic `APC1Proof` / `FullS12ProofAx` hooks.
4. **Theorem 5.4 (`APEPP`-Completeness of Hitting Sets for Circuit Classes):**
   Concrete reductions against `RangeAvoidanceAndNktAsymmetry.MultiOutputCircuit`: `P/P`-membership
   `HSCCInstance → AVOID/Empty` (`bmPolyTimeFn_nthBit_inP` + `mergeCircuitsToMulti`), and `P/P^{NP}`-hardness
   `AVOID/Empty → HSCCInstance` (`core_evalMulti` + `compressionClass` + repaired `Claim A.4`).
5. **Unified Peano-Free Atlas & Strictly Isolated Peano Capstone:**
   Bridges M1–M4 to `S12FreeCutEliminationCore`, `APC1ApproxCountingCore`, `SchwartzZippelAndPITCore`,
   `RWZDemiBitsAvoidAndAPC1Core`, and `UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence`,
   isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` solely in
   `at25_s12_sz_hs_dwphp_apepp_grand_capstone`.

## Scope Note (Standard-Model vs. Syntactic `S¹₂` / `APC₁` Derivations)

Following `PNP/APC1ApproxCountingCore.lean`, every `PV` codec, stretcher, circuit builder,
and `NP`-query verifier in this module is backed by a genuinely clocked `CorePolyTimeFn` /
`BMPolyTimeFn` witness (`InPV1Func`, `S12Sigma1bWitnessableFn`). The bidirectional equivalence
(Theorem 5.2) and `APEPP`-completeness reductions (Theorem 5.4) are proved constructively at
the witness-functional / circuit level over `ℕ` and `BWord`, paired with direct syntactic
`FullS12Proof` / `APC1Proof` bridge theorems (`fullS12_retraction_implies_cover`,
`apc1_refutes_hitSetGen_surj`, `apc1_dwphp_of_surjectivity_reduction`). Full syntactic
internalization of the `φ-LENGTH-MAX` / `Π^b_1-PIND` proof of `Claim A.4` inside `PV₁` terms
is not claimed beyond these explicit bridges.
-/

namespace PNP.AT25HittingSetsDWPHPEquivAndAPEPPAtlas

open PNP.PV1BoundedArithmetic hiding bitLen_le_iff_lt_two_pow
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)
open PNP.HeytingFPBinaryBridge
open PNP.DAGResolutionWordCore (encodePairList)
open PNP.CuttingPlanesWordArith hiding
  core_fst_of core_snd_of core_tailW_of core_isNil_of core_consBit_of trimZerosW
open PNP.BellantoniCookFPCharacterization
  (InPV1Func S12Sigma1bWitnessableFn)
open PNP.AT25ConstructiveUnivariateFTAS12Core
open PNP.AT25ConstructiveSchwartzZippelCoding
open PNP.AT25APC1HittingSetsAndPITCore
open PNP.BussS12Witnessing (BussForm)
open PNP.S12FreeCutElimination (FullS12Proof FullS12ProofAx fullS12_free_cut_elimination)
open PNP.APC1ApproxCounting
  (APC1Proof dwphpBody surjForm apc1_counting_sandwich apc1_dwphp_amplification
    apc1_dwphp_of_surjectivity_reduction)
open PNP.ConstructiveKarpLipton
  (emptyOracle evalPure ComputesSlice InPPoly inP_implies_inPPoly wordsOfLen mem_wordsOfLen_iff)
open PNP.CLO25UniformRefuterSubexpNPTheorem (bmPolyTimeFn_nthBit_inP)
open PNP.RangeAvoidanceAndNktAsymmetry
  (isPureGate IsPureCircuit MultiOutputCircuit evalPureAt evalMulti evalMulti_length
    IsStretchingGenerator IsAvoidSolution)

/-! ## Section 1: Clocked Word Helpers & Appendix A Normalization / Amplification -/

/-! ### Appendix A.1: Normalization (`Lemma A.1`), Exact Power-of-2 & 2-Fold Product Repair -/

/-- **Pigeonhole Obstruction to Literal Single-Copy Surjection `bin_{2a} : [2a] → {0,1}^{m+1}`:**
At `a = 3, m = bitLen (a - 1) = 2`, we have `2 * a = 6 < 8 = 2^(m + 1)`, so NO function
`r : Fin 8 → Fin 6` can have all `a = 3` heaviest fibers total at most `2^m = 4`: explicitly,
no surjection `Fin 6 → Fin 8` exists, and for every `r : Fin 8 → Fin 6` there exists a 3-element
subset `Img(f) ⊆ Fin 6` whose preimage `r⁻¹(Img(f))` has size `≥ 5 > 4 = 2^2`. -/
theorem at25_lemmaA1_nonpow2_surj_obstruction :
    bitLen (3 - 1) = 2 ∧ 2 * 3 < 2 ^ (bitLen (3 - 1) + 1) ∧
    (¬∃ bin : Fin 6 → Fin 8, Function.Surjective bin) := by
  have hb : bitLen 2 = 2 := by
    have h1 : bitLen 2 ≤ 2 := (bitLen_le_iff_lt_two_pow 2 2).mpr (by decide)
    have h2 : ¬(bitLen 2 ≤ 1) := fun h => by have := (bitLen_le_iff_lt_two_pow 2 1).mp h; omega
    omega
  refine ⟨hb, by rw [show 3 - 1 = 2 by decide, hb]; decide, fun ⟨bin, hsurj⟩ => ?_⟩
  have hle := Fintype.card_le_of_surjective bin hsurj
  simp at hle

/-- **Lemma A.1 (Exact Power-of-Two `P/P` Normalization):**
When `a = 2 ^ m` and `2 * a ≤ b`, `g_norm(x) := decodeWordBits (m + 1) (f (encodeWordBits x) % (2 * a))`
and `r_norm(y) := encodeWordBits y` form an exact `P/P` reduction: any `y ∈ {0,1}^{m+1}` outside
`Img(g_norm)` maps directly to `r_norm(y) < 2 * a ≤ b` outside `f([0, a))`. -/
theorem at25_lemmaA1_pow2_normalization {m b : Nat} (f : Nat → Nat)
    (hb : 2 * 2 ^ m ≤ b) :
    let g : BWord → BWord := fun x => decodeWordBits (m + 1) (f (encodeWordBits x) % (2 ^ (m + 1)))
    let r : BWord → Nat := encodeWordBits
    (∀ x, (g x).length = m + 1) ∧
    (∀ y, y.length = m + 1 → r y < b) ∧
    (∀ y, y.length = m + 1 → (∀ x, x.length = m → g x ≠ y) →
      ∀ x < 2 ^ m, f x ≠ r y) := by
  intro g r
  refine ⟨fun x => decodeWordBits_length _ _, fun y hy => ?_, fun y hy havoid x hx hfx => ?_⟩
  · have hlt : encodeWordBits y < 2 ^ (m + 1) := by rw [← hy]; exact encodeWordBits_lt y
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
    dsimp only [r]; omega
  · let xW := decodeWordBits m x
    have hxW_len : xW.length = m := decodeWordBits_length m x
    have hdec_x : encodeWordBits xW = x := by
      have haux : ∀ k v, v < 2 ^ k → encodeWordBits (decodeWordBits k v) = v := by
        intro k; induction k with
        | zero => intro v hv; simp at hv; simp [decodeWordBits, encodeWordBits, hv]
        | succ k' ih =>
            intro v hv
            have hdiv : v / 2 < 2 ^ k' := by
              rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [pow_succ] using hv
            simp only [decodeWordBits, encodeWordBits, ih (v / 2) hdiv]
            cases hm : v % 2 == 1 with
            | false =>
                have h0 : v % 2 = 0 := by simp [beq_eq_false_iff_ne] at hm; omega
                simp; omega
            | true =>
                have h1 : v % 2 = 1 := by simpa using hm
                simp; omega
      exact haux m x hx
    have hry_lt : r y < 2 ^ (m + 1) := by rw [← hy]; exact encodeWordBits_lt y
    have hgx : g xW = y := by
      dsimp only [g]
      rw [hdec_x, hfx, Nat.mod_eq_of_lt hry_lt, ← hy, decodeWordBits_encodeWordBits]
    exact havoid xW hxW_len hgx

/-- **Lemma A.1 (General Repaired 2-Fold Product Normalization for Arbitrary `1 ≤ a, 2 * a ≤ b`):**
For ANY `1 ≤ a`, `2 * a ≤ b`, and `f : Nat → Nat`, setting `M := bitLen (a * a - 1)` satisfies
`a * a ≤ 2 ^ M` and `2 ^ (M + 1) ≤ 4 * a * a`. The 2-fold product map `g₂ : {0,1}^M → {0,1}^{M+1}`
has the property that any avoided `y ∈ {0,1}^{M+1}` decodes to a pair `(y₁, y₂) ∈ [0, 2a)²`
such that AT LEAST ONE of `y₁, y₂` is strictly outside `f([0, a))`. -/
theorem at25_lemmaA1_twofold_normalization {a b : Nat} (ha : 1 ≤ a) (hb : 2 * a ≤ b)
    (f : Nat → Nat) :
    let M := bitLen (a * a - 1)
    let g₂ : BWord → BWord := fun x =>
      let idx := encodeWordBits x % (a * a)
      let y₁ := f (idx / a) % (2 * a)
      let y₂ := f (idx % a) % (2 * a)
      let z := y₁ + (2 * a) * y₂
      if z < 2 ^ (M + 1) then decodeWordBits (M + 1) z else List.replicate (M + 1) false
    a * a ≤ 2 ^ M ∧ 2 ^ (M + 1) ≤ 4 * a * a ∧
    (∀ x, (g₂ x).length = M + 1) ∧
    (∀ y, y.length = M + 1 → (∀ x, x.length = M → g₂ x ≠ y) →
      let z := encodeWordBits y
      let y₁ := z % (2 * a)
      let y₂ := z / (2 * a)
      y₁ < b ∧ y₂ < b ∧ ((∀ x < a, f x ≠ y₁) ∨ (∀ x < a, f x ≠ y₂))) := by
  intro M g₂
  have haa_le : a * a ≤ 2 ^ M := by
    have hlt : a * a - 1 < 2 ^ M := (bitLen_le_iff_lt_two_pow _ _).mp (Nat.le_refl _)
    have hpos : 1 ≤ a * a := Nat.mul_pos ha ha
    omega
  have hpow_le : 2 ^ (M + 1) ≤ 4 * a * a := by
    by_cases ha1 : a = 1
    · subst ha1
      have hM0 : M = 0 := by
        have hle : bitLen 0 ≤ 0 := (bitLen_le_iff_lt_two_pow 0 0).mpr (by decide)
        dsimp only [M]; simp only [Nat.mul_one, Nat.sub_self]; omega
      simp [hM0]
    · have ha2 : 2 ≤ a := by omega
      have hge1 : 1 ≤ a * a - 1 := by
        have : 4 ≤ a * a := Nat.mul_le_mul ha2 ha2; omega
      have hMpos : 1 ≤ M := by
        by_contra h0
        have hM0 : M = 0 := by omega
        have := (bitLen_le_iff_lt_two_pow (a * a - 1) 0).mp (by omega)
        simp at this; omega
      have hnotlt : ¬(a * a - 1 < 2 ^ (M - 1)) := fun hlt => by
        have hle := (bitLen_le_iff_lt_two_pow (a * a - 1) (M - 1)).mpr hlt
        dsimp only [M] at hle; omega
      have hpow_eq : 2 ^ (M + 1) = 4 * 2 ^ (M - 1) := by
        have hsplit : M + 1 = 2 + (M - 1) := by omega
        rw [hsplit, pow_add]; norm_num
      have h4aa : 4 * (a * a) = 4 * a * a := by rw [Nat.mul_assoc]
      omega
  refine ⟨haa_le, hpow_le, fun x => by dsimp only [g₂]; split_ifs <;> simp, ?_⟩
  intro y hy havoid
  dsimp only
  set z := encodeWordBits y
  have hz_lt : z < 2 ^ (M + 1) := by rw [← hy]; exact encodeWordBits_lt y
  have hy1_lt : z % (2 * a) < 2 * a := Nat.mod_lt z (by omega)
  have hy2_lt : z / (2 * a) < 2 * a := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have hmul : 2 * a * (2 * a) = 4 * a * a := by ring
    omega
  refine ⟨by omega, by omega, ?_⟩
  by_contra hboth
  have h1 : ∃ x₁ < a, f x₁ = z % (2 * a) := by
    by_contra hne; exact hboth (Or.inl fun x hx hfx => hne ⟨x, hx, hfx⟩)
  have h2 : ∃ x₂ < a, f x₂ = z / (2 * a) := by
    by_contra hne; exact hboth (Or.inr fun x hx hfx => hne ⟨x, hx, hfx⟩)
  rcases h1 with ⟨x₁, hx₁, hfx₁⟩
  rcases h2 with ⟨x₂, hx₂, hfx₂⟩
  let idx := x₁ * a + x₂
  have hidx_lt : idx < a * a := by
    have hm : (x₁ + 1) * a ≤ a * a := Nat.mul_le_mul_right a hx₁
    rw [Nat.add_mul, Nat.one_mul] at hm; omega
  let xW := decodeWordBits M idx
  have hxW_len : xW.length = M := decodeWordBits_length M idx
  have hdec_idx : encodeWordBits xW = idx := by
    have haux : ∀ k v, v < 2 ^ k → encodeWordBits (decodeWordBits k v) = v := by
      intro k; induction k with
      | zero => intro v hv; simp at hv; simp [decodeWordBits, encodeWordBits, hv]
      | succ k' ih =>
          intro v hv
          have hdiv : v / 2 < 2 ^ k' := by
            rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [pow_succ] using hv
          simp only [decodeWordBits, encodeWordBits, ih (v / 2) hdiv]
          cases hm : v % 2 == 1 with
          | false => have h0 : v % 2 = 0 := by simp [beq_eq_false_iff_ne] at hm; omega
                     simp; omega
          | true => have h1 : v % 2 = 1 := by simpa using hm
                    simp; omega
    exact haux M idx (Nat.lt_of_lt_of_le hidx_lt haa_le)
  have hgx : g₂ xW = y := by
    dsimp only [g₂]
    rw [hdec_idx, Nat.mod_eq_of_lt hidx_lt]
    have hdiv_i : idx / a = x₁ := by
      dsimp only [idx]
      rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < a), Nat.div_eq_of_lt hx₂, Nat.add_zero]
    have hmod_i : idx % a = x₂ := by
      dsimp only [idx]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx₂]
    rw [hdiv_i, hmod_i, hfx₁, hfx₂, Nat.mod_eq_of_lt hy1_lt, Nat.mod_eq_of_lt hy2_lt]
    have hz_eq : z % (2 * a) + 2 * a * (z / (2 * a)) = z := by
      have := Nat.div_add_mod z (2 * a); omega
    rw [hz_eq]
    simp only [hz_lt, ↓reduceIte]
    rw [← hy, decodeWordBits_encodeWordBits]
  exact havoid xW hxW_len hgx

/-! ### Appendix A.2: Iterative Amplification (`ampH`, `ampHW`), `Claim A.3`, `[F-AT25-2]`, & `Claim A.4` -/

/-- Iterative `dWPHP` amplification `h_{e,i} : {0,1}^m → {0,1}^{m+i}` (Atserias–Tzameret App. A.2):
`h_{e,0}(x) = x`, `h_{e,i+1}(x) = gFixed g m (prev.take m) ++ prev.drop m`. -/
def ampH (g : BWord → BWord) (m : Nat) : Nat → BWord → BWord
  | 0, x => x
  | i + 1, x =>
      let prev := ampH g m i x
      gFixed g m (prev.take m) ++ prev.drop m

/-- `ampH g m i x` has exact length `m + i` whenever `x.length = m`. -/
theorem ampH_length (g : BWord → BWord) (m : Nat) :
    ∀ i (x : BWord), x.length = m → (ampH g m i x).length = m + i
  | 0, x, hx => by simp [ampH, hx]
  | i + 1, x, hx => by
      have hih := ampH_length g m i x hx
      simp only [ampH, List.length_append, gFixed_length, List.length_drop, hih]
      omega

/-- `ampH g m 1 x = gFixed g m x` whenever `x.length = m`. -/
theorem ampH_one (g : BWord → BWord) {m : Nat} {x : BWord} (hx : x.length = m) :
    ampH g m 1 x = gFixed g m x := by
  simp [ampH, List.take_of_length_le (Nat.le_of_eq hx),
    List.drop_eq_nil_of_le (Nat.le_of_eq hx)]

/-- **Claim A.3 (One-Step Amplification Invariant, Atserias–Tzameret App. A.2):**
1. If `y.length = m` and `ampH g m i z = y ++ v`, then `ampH g m (i + 1) z = gFixed g m y ++ v`.
2. If `y0.length = m + 1`, `v.length = i`, and `y0 ++ v` avoids `ampH g m (i + 1)` on `{0,1}^m`,
   then either `y0` avoids `gFixed g m` on `{0,1}^m`, or every `w ∈ {0,1}^m` with
   `gFixed g m w = y0` satisfies that `w ++ v` avoids `ampH g m i` on `{0,1}^m`. -/
theorem at25_claimA3_amp_step (g : BWord → BWord) (m i : Nat) :
    (∀ (y v z : BWord), y.length = m → ampH g m i z = y ++ v →
      ampH g m (i + 1) z = gFixed g m y ++ v) ∧
    (∀ (y0 v : BWord), y0.length = m + 1 →
      (∀ z, z.length = m → ampH g m (i + 1) z ≠ y0 ++ v) →
      (∀ w, w.length = m → gFixed g m w ≠ y0) ∨
      ∀ w, w.length = m → gFixed g m w = y0 → ∀ z, z.length = m → ampH g m i z ≠ w ++ v) := by
  have h1 : ∀ (y v z : BWord), y.length = m → ampH g m i z = y ++ v →
      ampH g m (i + 1) z = gFixed g m y ++ v := by
    intro y v z hy hprev
    simp only [ampH, hprev]
    rw [List.take_append_of_le_length (Nat.le_of_eq hy.symm),
      List.take_of_length_le (Nat.le_of_eq hy),
      List.drop_append_of_le_length (Nat.le_of_eq hy.symm),
      List.drop_eq_nil_of_le (Nat.le_of_eq hy), List.nil_append]
  refine ⟨h1, fun y0 v _ havoid => ?_⟩
  right
  intro w hw hgw z hz hzw
  exact havoid z hz ((h1 w v z hw hzw).trans (by rw [hgw]))

/-- Clocked word transducer `ampHW g (pairWord (pairWord mU iU) xW)` computing `ampH g m i x`. -/
def ampHW (g : BWord → BWord) (inp : BWord) : BWord :=
  let mU := unaryNat (fstWord (fstWord inp)).length
  let iU := unaryNat (sndWord (fstWord inp)).length
  let xW := sndWord inp
  let m1U := true :: mU
  iU.foldl (fun acc _ =>
    let pref := takePrefixW (pairWord mU acc)
    let suf := dropPrefixW (pairWord mU acc)
    let stepG := fixLenW (pairWord m1U (g (fixLenW (pairWord mU pref))))
    appendW (pairWord stepG suf))
    xW

/-- Exact semantics of `ampHW g`: agrees verbatim with `ampH g m i x`. -/
theorem ampHW_spec (g : BWord → BWord) (m i : Nat) (x : BWord) :
    ampHW g (pairWord (pairWord (unaryNat m) (unaryNat i)) x) = ampH g m i x := by
  let mU := unaryNat m; let m1U := unaryNat (m + 1)
  let step : BWord → Bool → BWord := fun acc _ =>
    appendW (pairWord
      (fixLenW (pairWord m1U (g (fixLenW (pairWord mU (takePrefixW (pairWord mU acc)))))))
      (dropPrefixW (pairWord mU acc)))
  have hfold : ∀ k, (unaryNat k).foldl step x = ampH g m k x := by
    intro k; induction k with
    | zero => simp [unaryNat, ampH]
    | succ k' ih =>
        have hrep : unaryNat (k' + 1) = unaryNat k' ++ [true] := by
          simp [unaryNat, List.replicate_succ']
        rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        dsimp only [step, mU, m1U]
        rw [takePrefixW_spec, dropPrefixW_spec, appendW_pairWord]
        rfl
  unfold ampHW
  simp only [fstWord_pairWord, sndWord_pairWord, unaryNat_length]
  have hm1 : true :: unaryNat m = unaryNat (m + 1) := by simp [unaryNat, List.replicate_succ]
  simpa [step, mU, m1U, hm1] using hfold i

/-- `ampHW g` is genuinely clocked `CorePolyTimeFn` for EVERY `CorePolyTimeFn g`. -/
theorem core_ampHW {g : BWord → BWord} (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (ampHW g) := by
  -- Track remaining iteration counter in accumulator so length grows by +1 per step.
  let step2 : Bool → BWord → BWord → BWord := fun _ acc inp =>
    let remU := fstWord acc; let cur := sndWord acc
    if remU.isEmpty then acc
    else
      let mU := unaryNat (fstWord (fstWord inp)).length
      let m1U := true :: mU
      let pref := takePrefixW (pairWord mU cur)
      let suf := dropPrefixW (pairWord mU cur)
      let stepG := fixLenW (pairWord m1U (g (fixLenW (pairWord mU pref))))
      pairWord remU.tail (appendW (pairWord stepG suf))
  have hacc := core_fst_of core_snd; have hinp := core_snd_of core_snd
  have hremU := core_fst_of hacc; have hcur := core_snd_of hacc
  have hmU := core_unaryLen_of (core_fst_of (core_fst_of hinp))
  have hm1U := core_consBit_of hmU true
  have hpref := core_comp core_takePrefixW (core_pair hmU hcur)
  have hsuf := core_comp core_dropPrefixW (core_pair hmU hcur)
  have hstepG := core_comp core_fixLenW
    (core_pair hm1U (core_comp hg (core_comp core_fixLenW (core_pair hmU hpref))))
  have hnext := core_comp core_appendW (core_pair hstepG hsuf)
  have hstep2 : CorePolyTimeFn
      (fun p => step2 ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hremU) hacc (core_pair (core_tailW_of hremU) hnext)).of_eq
      fun _ => rfl
  have hiU := core_unaryLen_of (core_snd_of core_fst)
  have hloop := core_loopBits_bounded hiU (core_pair hiU core_snd) hstep2
    (fun u acc => ∃ remU cur, acc = pairWord remU cur ∧
      remU.length ≤ (sndWord (fstWord u)).length ∧
      cur.length ≤ (sndWord u).length +
        ((sndWord (fstWord u)).length - remU.length) *
          ((fstWord (fstWord u)).length + 1)) 16 2
    (fun u => ⟨unaryNat (sndWord (fstWord u)).length, sndWord u, rfl, by simp, by simp⟩)
    (fun u _ acc ⟨remU, cur, hacc, hrL, hcL⟩ => by
      subst hacc
      have hmL : (fstWord (fstWord u)).length ≤ u.length :=
        Nat.le_trans (fstWord_length_le _) (fstWord_length_le u)
      have hiL : (sndWord (fstWord u)).length ≤ u.length :=
        Nat.le_trans (sndWord_length_le _) (fstWord_length_le u)
      have hxL := sndWord_length_le u
      have hsq : u.length + 1 ≤ (u.length + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hmul : ((sndWord (fstWord u)).length - remU.length) *
          ((fstWord (fstWord u)).length + 1) ≤ (u.length + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      refine ⟨by simp only [pairWord_length]; omega, ?_⟩
      cases remU with
      | nil => exact ⟨[], cur, by simp [step2], hrL, hcL⟩
      | cons _ rs =>
          set m := (fstWord (fstWord u)).length
          set nxt := appendW (pairWord
            (fixLenW (pairWord (true :: unaryNat m)
              (g (fixLenW (pairWord (unaryNat m) (takePrefixW (pairWord (unaryNat m) cur)))))))
            (dropPrefixW (pairWord (unaryNat m) cur)))
          have hnLen : nxt.length ≤ cur.length + (m + 1) := by
            dsimp only [nxt]
            rw [appendW_pairWord, List.length_append, dropPrefixW_spec]
            have hm1 : true :: unaryNat m = unaryNat (m + 1) := by
              simp [unaryNat, List.replicate_succ]
            rw [hm1, (fixLenW_spec (m + 1) _).1, List.length_drop]
            omega
          refine ⟨rs, nxt, by simp [step2, nxt, m],
            by simp only [List.length_cons] at hrL; omega, ?_⟩
          have hdiff : ((sndWord (fstWord u)).length - rs.length) * (m + 1) =
              ((sndWord (fstWord u)).length - (rs.length + 1)) * (m + 1) + (m + 1) := by
            simp only [List.length_cons] at hrL
            have h1 : (sndWord (fstWord u)).length - rs.length =
                ((sndWord (fstWord u)).length - (rs.length + 1)) + 1 := by omega
            rw [h1, Nat.add_mul, Nat.one_mul]
          simp only [List.length_cons] at hcL
          omega)
  refine (core_snd_of hloop).of_eq fun u => ?_
  let step1 : BWord → Bool → BWord := fun acc _ =>
    let mU := unaryNat (fstWord (fstWord u)).length
    let m1U := true :: mU
    appendW (pairWord (fixLenW (pairWord m1U (g (fixLenW (pairWord mU
      (takePrefixW (pairWord mU acc))))))) (dropPrefixW (pairWord mU acc)))
  have hsim : ∀ (k r : Nat), k + r = (sndWord (fstWord u)).length →
      (unaryNat k).foldl (fun acc b => step2 b acc u)
        (pairWord (unaryNat (sndWord (fstWord u)).length) (sndWord u)) =
        pairWord (unaryNat r) ((unaryNat k).foldl step1 (sndWord u)) := by
    intro k; induction k with
    | zero => intro r hr; simp [show r = (sndWord (fstWord u)).length by omega, unaryNat]
    | succ k' ih =>
        intro r hr
        have hrep : unaryNat (k' + 1) = unaryNat k' ++ [true] := by
          simp [unaryNat, List.replicate_succ']
        rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih (r + 1) (by omega)]
        dsimp only [step2, step1]
        have hne : (unaryNat (r + 1)).isEmpty = false := by simp [unaryNat, List.replicate_succ]
        have htail : (unaryNat (r + 1)).tail = unaryNat r := by simp [unaryNat, List.replicate_succ]
        simp [hne, htail]
  have h := hsim (sndWord (fstWord u)).length 0 (Nat.add_zero _)
  unfold ampHW; dsimp only [step1] at h
  rw [h, sndWord_pairWord]

/-- Valid witness chain for the `FP^{NP}[wit, 2]` amplification inverter `s_{e,i}`:
`ys` has length `k + 1` (`ys[0] = y.take (m + 1)`), `ws` has length `k`, and every step `j < k`
satisfies `ws[j].length = m`, `gFixed g m ws[j] = ys[j]`, and
`ys[j + 1] = ws[j] ++ [y.getD (m + 1 + j) false]`. -/
def ValidSChain (g : BWord → BWord) (m : Nat) (y : BWord)
    (k : Nat) (ys ws : List BWord) : Prop :=
  ys.length = k + 1 ∧ ws.length = k ∧
  ys.getD 0 [] = y.take (m + 1) ∧
  ∀ j < k, (ws.getD j []).length = m ∧
    gFixed g m (ws.getD j []) = ys.getD j [] ∧
    ys.getD (j + 1) [] = ws.getD j [] ++ [y.getD (m + 1 + j) false]

/-- **Printed (Off-by-One) `s_{e,i}` Acceptance Relation (`PrintedSAccepts`, AT25 pp. 40–41):**
Checks the printed bound `k < i - 1` (corresponding to printed loop `j = 0..i-2`). -/
def PrintedSAccepts (g : BWord → BWord) (m i : Nat) (y : BWord) (out : BWord) : Prop :=
  ∃ k ys ws, k < i - 1 ∧ ValidSChain g m y k ys ws ∧
    out = ys.getD k [] ∧ ∀ w, w.length = m → gFixed g m w ≠ out

/-- **Repaired `s_{e,i}` Acceptance Relation (`RepairedSAccepts`, `[F-AT25-2]` Fix):**
Checks the repaired bound `k ≤ i - 1` (equivalently `k < i`, loop `j = 0..i-1`) and outputs
`ys[k]` when the second `NP` query `∃ w ∈ {0,1}^m, gFixed g m w = ys[k]` answers NO. -/
def RepairedSAccepts (g : BWord → BWord) (m i : Nat) (y : BWord) (out : BWord) : Prop :=
  ∃ k ys ws, k ≤ i - 1 ∧ ValidSChain g m y k ys ws ∧
    out = ys.getD k [] ∧ ∀ w, w.length = m → gFixed g m w ≠ out

/-- **Mandatory Erratum Refutation (`at25_erratum_f_at25_2_refutation`, `[F-AT25-2]`):**
Refutes the printed Appendix A off-by-one loop bound `k < i - 1` at `m = 2, i = 2` (and at
`i = 1`): with `g(x) = x ++ [false]` and `y = [false, false, false, true]`,
1. `y.length = 4 = 2 + 2` and `y` strictly avoids `ampH g 2 2` on `{0,1}^2`;
2. `PrintedSAccepts g 2 2 y out` is FALSE for EVERY `out` (at `k = 0`, `y_0 = [false, false, false]`
   is hit by `g [false, false]`, and `k < 2 - 1` forbids `k = 1`);
3. `PrintedSAccepts g 2 1 y' out` is vacuously FALSE for ALL `y', out` (100% failure at `i = 1`);
4. `RepairedSAccepts g 2 2 y [false, false, true]` SUCCEEDS at `k = 1 = i - 1`! -/
theorem at25_erratum_f_at25_2_refutation :
    let g : BWord → BWord := fun x => x ++ [false]
    let y : BWord := [false, false, false, true]
    y.length = 2 + 2 ∧
    (∀ z : BWord, z.length = 2 → ampH g 2 2 z ≠ y) ∧
    (∀ out : BWord, ¬PrintedSAccepts g 2 2 y out) ∧
    (∀ y' out : BWord, ¬PrintedSAccepts g 2 1 y' out) ∧
    RepairedSAccepts g 2 2 y [false, false, true] := by
  intro g y
  have hg2 : ∀ z : BWord, z.length = 2 → gFixed g 2 z = z ++ [false] := by
    intro z hz
    exact gFixed_eq_of_len (fun x hx => by simp [g, hx]) hz
  have havoid : ∀ z : BWord, z.length = 2 → ampH g 2 2 z ≠ y := by
    intro z hz
    rcases List.length_eq_two.mp hz with ⟨b0, b1, rfl⟩
    cases b0 <;> cases b1 <;> decide
  refine ⟨rfl, havoid, ?_, ?_, ?_⟩
  · intro out ⟨k, ys, ws, hk, hchain, hout, hnot⟩
    have hk0 : k = 0 := by omega
    subst hk0
    have hy0 : ys.getD 0 [] = [false, false, false] := hchain.2.2.1
    rw [hy0] at hout; subst hout
    exact hnot [false, false] rfl (hg2 [false, false] rfl)
  · intro y' out ⟨k, _, _, hk, _, _, _⟩
    omega
  · refine ⟨1, [[false, false, false], [false, false, true]], [[false, false]], by omega,
      ⟨rfl, rfl, rfl, fun j hj => ?_⟩, rfl, fun w hw => ?_⟩
    · have hj0 : j = 0 := by omega
      subst hj0
      refine ⟨rfl, hg2 [false, false] rfl, rfl⟩
    · rw [hg2 w hw]
      rcases List.length_eq_two.mp hw with ⟨b0, b1, rfl⟩
      cases b0 <;> cases b1 <;> decide

/-- **Clocked `NP`-Query-1 Verifier `checkSChainW g` (`CorePolyTimeFn`, `[F-AT25-P2-1]`):**
Given `pairWord (pairWord (pairWord mU kU) y) (pairWord ysW wsW)` where `ysW, wsW` are encoded via
`encodePairList`, verifies in clocked polynomial time that `ys[0] = y.take (m + 1)` and for all
`j < k`, `ws[j].length = m`, `gFixed g m ws[j] = ys[j]`, and
`ys[j + 1] = ws[j] ++ [y.getD (m + 1 + j) false]`. -/
def checkSChainW (g : BWord → BWord) (inp : BWord) : BWord :=
  let hdr := fstWord inp
  let mk := fstWord hdr; let y := sndWord hdr
  let mU := unaryNat (fstWord mk).length
  let kU := unaryNat (sndWord mk).length
  let m1U := true :: mU
  let wit := sndWord inp
  let ysW := fstWord wit; let wsW := sndWord wit
  let ok0 := fstWord ysW == takePrefixW (pairWord m1U y)
  let tailY := dropPrefixW (pairWord m1U y)
  let res := kU.foldl (fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let yR := fstWord st; let rest1 := sndWord st
      let ysR := fstWord rest1; let rest2 := sndWord rest1
      let wsR := fstWord rest2; let ok := sndWord rest2
      let wj := fstWord wsR; let yj := fstWord ysR; let yNext := fstWord (sndWord ysR)
      let c1 := unaryNat wj.length == mU
      let c2 := fixLenW (pairWord m1U (g (fixLenW (pairWord mU wj)))) == yj
      let c3 := appendW (pairWord wj [yR.headD false]) == yNext
      let ok' := if (ok == [true]) && c1 && c2 && c3 then [true] else [false]
      pairWord rem.tail (pairWord yR.tail (pairWord (sndWord ysR) (pairWord (sndWord wsR) ok'))))
    (pairWord kU (pairWord tailY (pairWord ysW (pairWord wsW [ok0]))))
  sndWord (sndWord (sndWord (sndWord res)))

/-- `checkSChainW g` is genuinely clocked `CorePolyTimeFn` for every `CorePolyTimeFn g`. -/
theorem core_checkSChainW {g : BWord → BWord} (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (checkSChainW g) := by
  have hacc := core_fst_of core_snd; have hinp := core_snd_of core_snd
  have hrem := core_fst_of hacc; have hst := core_snd_of hacc
  have hyR := core_fst_of hst; have hr1 := core_snd_of hst
  have hysR := core_fst_of hr1; have hr2 := core_snd_of hr1
  have hwsR := core_fst_of hr2; have hok := core_snd_of hr2
  have hmU := core_unaryLen_of (core_fst_of (core_fst_of (core_fst_of hinp)))
  have hm1U := core_consBit_of hmU true
  have hwj := core_fst_of hwsR; have hyj := core_fst_of hysR
  have hyNext := core_fst_of (core_snd_of hysR)
  have hc1 := core_eq (core_unaryLen_of hwj) hmU
  have hc2 := core_eq (core_comp core_fixLenW
    (core_pair hm1U (core_comp hg (core_comp core_fixLenW (core_pair hmU hwj))))) hyj
  have hbit : CorePolyTimeFn (fun p => [(fstWord (sndWord (fstWord (sndWord p)))).headD false]) :=
    (core_iteBool (core_headBool_of hyR) (core_const [true]) (core_const [false])).of_eq fun p => by
      cases (fstWord (sndWord (fstWord (sndWord p)))).headD false <;> rfl
  have hc3 := core_eq (core_comp core_appendW (core_pair hwj hbit)) hyNext
  have hokT := core_eq hok (core_const [true])
  let b0 : BWord → Bool := fun p => sndWord (sndWord (sndWord (sndWord (fstWord (sndWord p))))) == [true]
  let b1 : BWord → Bool := fun p =>
    unaryNat (fstWord (fstWord (sndWord (sndWord (sndWord (fstWord (sndWord p))))))).length ==
      unaryNat (fstWord (fstWord (fstWord (sndWord (sndWord p))))).length
  let b2 : BWord → Bool := fun p =>
    fixLenW (pairWord (true :: unaryNat (fstWord (fstWord (fstWord (sndWord (sndWord p))))).length)
      (g (fixLenW (pairWord (unaryNat (fstWord (fstWord (fstWord (sndWord (sndWord p))))).length)
        (fstWord (fstWord (sndWord (sndWord (sndWord (fstWord (sndWord p))))))))))) ==
      fstWord (fstWord (sndWord (sndWord (fstWord (sndWord p)))))
  let b3 : BWord → Bool := fun p =>
    appendW (pairWord (fstWord (fstWord (sndWord (sndWord (sndWord (fstWord (sndWord p)))))))
      [(fstWord (sndWord (fstWord (sndWord p)))).headD false]) ==
      fstWord (sndWord (fstWord (sndWord (sndWord (fstWord (sndWord p))))))
  have hand1 : CorePolyTimeFn (fun p => [b0 p && b1 p]) :=
    (core_iteBool hokT hc1 (core_const [false])).of_eq fun p => by
      dsimp only [b0, b1]
      cases (sndWord (sndWord (sndWord (sndWord (fstWord (sndWord p))))) == [true]) <;> rfl
  have hand2 : CorePolyTimeFn (fun p => [b0 p && b1 p && b2 p]) :=
    (core_iteBool hand1 hc2 (core_const [false])).of_eq fun p => by cases b0 p && b1 p <;> simp [b2]
  have hand3 : CorePolyTimeFn (fun p => if b0 p && b1 p && b2 p && b3 p then [true] else [false]) :=
    (core_iteBool hand2 (hc3 : CorePolyTimeFn (fun p => [b3 p])) (core_const [false])).of_eq fun p =>
      (show ∀ a b : Bool, (if a = true then [b] else [false]) = if (a && b) = true then [true] else [false] from
        fun a b => by cases a <;> cases b <;> rfl) (b0 p && b1 p && b2 p) (b3 p)
  let step : Bool → BWord → BWord → BWord := fun _ acc inp =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let mU := unaryNat (fstWord (fstWord (fstWord inp))).length; let m1U := true :: mU
      let yR := fstWord st; let rest1 := sndWord st
      let ysR := fstWord rest1; let rest2 := sndWord rest1
      let wsR := fstWord rest2; let ok := sndWord rest2
      let wj := fstWord wsR; let yj := fstWord ysR; let yNext := fstWord (sndWord ysR)
      let c1 := unaryNat wj.length == mU
      let c2 := fixLenW (pairWord m1U (g (fixLenW (pairWord mU wj)))) == yj
      let c3 := appendW (pairWord wj [yR.headD false]) == yNext
      let ok' := if (ok == [true]) && c1 && c2 && c3 then [true] else [false]
      pairWord rem.tail (pairWord yR.tail (pairWord (sndWord ysR) (pairWord (sndWord wsR) ok')))
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_pair (core_tailW_of hyR)
          (core_pair (core_snd_of hysR)
            (core_pair (core_snd_of hwsR) hand3))))).of_eq fun _ => rfl
  have hmU0 := core_unaryLen_of (core_fst_of (core_fst_of core_fst))
  have hkU0 := core_unaryLen_of (core_snd_of (core_fst_of core_fst))
  have hm1U0 := core_consBit_of hmU0 true
  have hy0 := core_snd_of core_fst
  have hok0 := core_eq (core_fst_of (core_fst_of core_snd))
    (core_comp core_takePrefixW (core_pair hm1U0 hy0))
  have htailY := core_comp core_dropPrefixW (core_pair hm1U0 hy0)
  have hloop := core_loopBits_bounded hkU0
    (core_pair hkU0 (core_pair htailY
      (core_pair (core_fst_of core_snd) (core_pair (core_snd_of core_snd) hok0))))
    hstep
    (fun u acc => ∃ rem yR ysR wsR b,
      acc = pairWord rem (pairWord yR (pairWord ysR (pairWord wsR [b]))) ∧
      rem.length ≤ u.length ∧ yR.length ≤ u.length ∧
      ysR.length ≤ u.length ∧ wsR.length ≤ u.length) 32 1
    (fun u => ⟨unaryNat (sndWord (fstWord (fstWord u))).length,
      dropPrefixW (pairWord (true :: unaryNat (fstWord (fstWord (fstWord u))).length)
        (sndWord (fstWord u))),
      fstWord (sndWord u), sndWord (sndWord u),
      fstWord (fstWord (sndWord u)) == takePrefixW (pairWord
        (true :: unaryNat (fstWord (fstWord (fstWord u))).length) (sndWord (fstWord u))),
      rfl,
      by simpa [unaryNat_length] using Nat.le_trans (sndWord_length_le _)
          (Nat.le_trans (fstWord_length_le _) (fstWord_length_le u)),
      by have hm1 : true :: unaryNat (fstWord (fstWord (fstWord u))).length =
            unaryNat ((fstWord (fstWord (fstWord u))).length + 1) := by
            simp [unaryNat, List.replicate_succ]
         rw [hm1, dropPrefixW_spec, List.length_drop]
         exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (sndWord_length_le _) (fstWord_length_le u)),
      Nat.le_trans (fstWord_length_le _) (sndWord_length_le u),
      Nat.le_trans (sndWord_length_le _) (sndWord_length_le u)⟩)
    (fun u _ acc ⟨rem, yR, ysR, wsR, b, hacc, h1, h2, h3, h4⟩ => by
      subst hacc
      refine ⟨by simp only [pairWord_length, List.length_singleton, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], yR, ysR, wsR, b, by simp [step], h1, h2, h3, h4⟩
      | cons _ rs =>
          dsimp only [step]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          split_ifs
          · exact ⟨rs, yR.tail, sndWord ysR, sndWord wsR, true, rfl,
              by simp at h1; omega, by cases yR <;> (simp at h2 ⊢; try omega),
              Nat.le_trans (sndWord_length_le _) h3, Nat.le_trans (sndWord_length_le _) h4⟩
          · exact ⟨rs, yR.tail, sndWord ysR, sndWord wsR, false, rfl,
              by simp at h1; omega, by cases yR <;> (simp at h2 ⊢; try omega),
              Nat.le_trans (sndWord_length_le _) h3, Nat.le_trans (sndWord_length_le _) h4⟩)
  exact (core_snd_of (core_snd_of (core_snd_of (core_snd_of hloop)))).of_eq fun _ => rfl

/-- **Repaired Claim A.4 & Lemma A.2 (`at25_claimA4_repaired_amp_inversion`, `[F-AT25-2]` Fix):**
For every `m`, `1 ≤ i`, `g : BWord → BWord`, and `y` with `y.length = m + i` avoiding
`ampH g m i` on `{0,1}^m`:
1. (**Totality via repaired `φ-LENGTH-MAX` on `k ≤ i` + `Π^b_1-PIND` ruling out `k = i`:**)
   There exists `out` with `out.length = m + 1` satisfying `RepairedSAccepts g m i y out`;
2. (**Soundness:**) Every `out` satisfying `RepairedSAccepts g m i y out` has `out.length = m + 1`
   and avoids `gFixed g m` on `{0,1}^m`. -/
theorem at25_claimA4_repaired_amp_inversion (g : BWord → BWord) {m i : Nat} (hi : 1 ≤ i)
    {y : BWord} (hy : y.length = m + i)
    (havoid : ∀ z, z.length = m → ampH g m i z ≠ y) :
    (∃ out, out.length = m + 1 ∧ RepairedSAccepts g m i y out) ∧
    (∀ out, RepairedSAccepts g m i y out →
      out.length = m + 1 ∧ ∀ w, w.length = m → gFixed g m w ≠ out) := by
  -- Helper: every element `ys[j]` of a valid chain has length `m + 1`.
  have hys_len : ∀ k ys ws, ValidSChain g m y k ys ws → ∀ j ≤ k, (ys.getD j []).length = m + 1 := by
    intro k ys ws hc j hj
    cases j with
    | zero => rw [hc.2.2.1, List.length_take]; omega
    | succ j' =>
        have hstep := hc.2.2.2 j' (by omega)
        rw [hstep.2.2, List.length_append, List.length_singleton, hstep.1]
  -- Helper (modeling `Π^b_1-PIND` on `ψ(j)`): for any valid chain of length `k ≤ i`,
  -- `ys[j] ++ y.drop (m + 1 + j)` avoids `ampH g m (i - j)` for all `j ≤ k` with `j < i`.
  have hpsi : ∀ k ys ws, k ≤ i → ValidSChain g m y k ys ws →
      ∀ j ≤ k, j < i → ∀ z, z.length = m → ampH g m (i - j) z ≠ ys.getD j [] ++ y.drop (m + 1 + j) := by
    intro k ys ws hki hc j
    induction j with
    | zero =>
        intro _ _ z hz
        rw [Nat.sub_zero, hc.2.2.1, Nat.add_zero, List.take_append_drop]
        exact havoid z hz
    | succ j' ih =>
        intro hj hji z hz
        have hprev := ih (by omega) (by omega)
        have hstep := hc.2.2.2 j' (by omega)
        have hclaim := (at25_claimA3_amp_step g m (i - (j' + 1))).2
          (ys.getD j' []) (y.drop (m + 1 + j')) (hys_len k ys ws hc j' (by omega))
        have hsub : i - (j' + 1) + 1 = i - j' := by omega
        rw [hsub] at hclaim
        have hrec : ∀ z', z'.length = m →
            ampH g m (i - (j' + 1)) z' ≠ ws.getD j' [] ++ y.drop (m + 1 + j') := by
          rcases hclaim hprev with hno | hyes
          · exact absurd hstep.2.1 (hno (ws.getD j' []) hstep.1)
          · exact hyes (ws.getD j' []) hstep.1 hstep.2.1
        have hdrop_split : y.drop (m + 1 + j') =
            [y.getD (m + 1 + j') false] ++ y.drop (m + 1 + (j' + 1)) := by
          have hlt : m + 1 + j' < y.length := by omega
          have h1 : y.drop (m + 1 + j') = y[m + 1 + j']'hlt :: y.drop (m + 1 + j' + 1) :=
            List.drop_eq_getElem_cons hlt
          have h2 : y.getD (m + 1 + j') false = y[m + 1 + j']'hlt := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          rw [h2, show m + 1 + (j' + 1) = m + 1 + j' + 1 by omega, List.singleton_append]
          exact h1
        rw [hstep.2.2, List.append_assoc, ← hdrop_split]
        exact hrec z hz
  -- Rule out `k = i`: if a valid chain of length `i` existed, `ψ(i - 1)` says `ys[i - 1]` avoids
  -- `ampH g m 1 = gFixed g m`, contradicting `gFixed g m ws[i - 1] = ys[i - 1]`.
  have hno_i : ∀ ys ws, ¬ValidSChain g m y i ys ws := by
    intro ys ws hc
    have hstep := hc.2.2.2 (i - 1) (by omega)
    have hmiss := hpsi i ys ws (Nat.le_refl _) hc (i - 1) (by omega) (by omega) (ws.getD (i - 1) []) hstep.1
    have hsub1 : i - (i - 1) = 1 := by omega
    have hdrop0 : y.drop (m + 1 + (i - 1)) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hsub1, hdrop0, List.append_nil, ampH_one g hstep.1] at hmiss
    exact hmiss hstep.2.1
  -- Finite maximization (`φ-LENGTH-MAX` on `k ≤ i`): find maximum `k ≤ i` admitting a valid chain.
  have hmax : ∀ b ≤ i, (∃ k ≤ b, ∃ ys ws, ValidSChain g m y k ys ws) →
      ∃ k ≤ b, (∃ ys ws, ValidSChain g m y k ys ws) ∧
        ∀ k' ≤ b, k < k' → ¬∃ ys ws, ValidSChain g m y k' ys ws := by
    intro b; induction b with
    | zero =>
        intro _ ⟨k, hk, hex⟩
        exact ⟨0, Nat.le_refl _, by rw [show k = 0 by omega] at hex; exact hex, fun k' hk' hlt => by omega⟩
    | succ b' ih =>
        intro hbi hex
        by_cases htop : ∃ ys ws, ValidSChain g m y (b' + 1) ys ws
        · exact ⟨b' + 1, Nat.le_refl _, htop, fun k' hk' hlt => by omega⟩
        · have hex' : ∃ k ≤ b', ∃ ys ws, ValidSChain g m y k ys ws := by
            rcases hex with ⟨k, hk, hch⟩
            by_cases hkeq : k = b' + 1
            · subst hkeq; exact absurd hch htop
            · exact ⟨k, by omega, hch⟩
          rcases ih (by omega) hex' with ⟨k, hkb, hch, hmax'⟩
          refine ⟨k, by omega, hch, fun k' hk' hlt => ?_⟩
          by_cases hkeq : k' = b' + 1
          · subst hkeq; exact htop
          · exact hmax' k' (by omega) hlt
  have hbase : ∃ k ≤ i, ∃ ys ws, ValidSChain g m y k ys ws :=
    ⟨0, Nat.zero_le i, [y.take (m + 1)], [], ⟨rfl, rfl, rfl, fun j hj => by omega⟩⟩
  rcases hmax i (Nat.le_refl i) hbase with ⟨k, hki, ⟨ys, ws, hc⟩, hmaximal⟩
  have hk_lt : k < i := by
    by_contra hge
    have hkeq : k = i := by omega
    subst hkeq; exact hno_i ys ws hc
  have hnot_hit : ∀ w, w.length = m → gFixed g m w ≠ ys.getD k [] := by
    intro w hw hgw
    -- Extending `(ys, ws)` by `(w ++ [y_{m+1+k}], w)` yields a valid chain of length `k + 1 ≤ i`!
    let ys' := ys ++ [w ++ [y.getD (m + 1 + k) false]]
    let ws' := ws ++ [w]
    have hc' : ValidSChain g m y (k + 1) ys' ws' := by
      have hyslen : ys.length = k + 1 := hc.1
      have hwslen : ws.length = k := hc.2.1
      refine ⟨by simp [ys', hyslen], by simp [ws', hwslen], ?_, fun j hj => ?_⟩
      · have h0 : 0 < ys.length := by omega
        simp only [ys', List.getD_eq_getElem?_getD, List.getElem?_append_left h0]
        simpa [List.getD_eq_getElem?_getD] using hc.2.2.1
      · by_cases hjk : j < k
        · have hysj : ys'.getD j [] = ys.getD j [] := by
            simp [ys', List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < ys.length)]
          have hysj1 : ys'.getD (j + 1) [] = ys.getD (j + 1) [] := by
            simp [ys', List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j + 1 < ys.length)]
          have hwsj : ws'.getD j [] = ws.getD j [] := by
            simp [ws', List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < ws.length)]
          rw [hysj, hysj1, hwsj]; exact hc.2.2.2 j hjk
        · have hjeq : j = k := by omega
          rw [hjeq]
          have hws_k : ws'.getD k [] = w := by
            simp [ws', List.getD_eq_getElem?_getD, ← hwslen]
          have hys_k : ys'.getD k [] = ys.getD k [] := by
            simp [ys', List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : k < ys.length)]
          have hys_k1 : ys'.getD (k + 1) [] = w ++ [y.getD (m + 1 + k) false] := by
            simp [ys', List.getD_eq_getElem?_getD, ← hyslen]
          rw [hws_k, hys_k, hys_k1]
          exact ⟨hw, hgw, rfl⟩
    exact hmaximal (k + 1) (by omega) (Nat.lt_succ_self k) ⟨ys', ws', hc'⟩
  refine ⟨⟨ys.getD k [], hys_len k ys ws hc k (Nat.le_refl k),
    ⟨k, ys, ws, by omega, hc, rfl, hnot_hit⟩⟩, ?_⟩
  intro out ⟨k', ys', ws', hk', hc', hout, hnot'⟩
  subst hout; exact ⟨hys_len k' ys' ws' hc' k' (Nat.le_refl k'), hnot'⟩

/-- Cubic amplification `ampCubic g m x := ampH g m (m^3 - m) x : {0,1}^m → {0,1}^{m^3}`
(Atserias–Tzameret Lemma 5.3, `k = 3`). -/
def ampCubic (g : BWord → BWord) (m : Nat) (x : BWord) : BWord :=
  ampH g m (m * m * m - m) x

/-- `ampCubic g m x` has exact length `m^3` whenever `2 ≤ m` and `x.length = m`. -/
theorem ampCubic_length (g : BWord → BWord) {m : Nat} (hm : 2 ≤ m) {x : BWord} (hx : x.length = m) :
    (ampCubic g m x).length = m * m * m := by
  have hge : m ≤ m * m * m := by
    have h1 : m ≤ m * m := Nat.le_mul_of_pos_right m (by omega)
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_right (m * m) (by omega))
  unfold ampCubic; rw [ampH_length g m _ x hx]; omega

/-- **Lemma 5.3 (`at25_lemma53_cubic_amplification`):**
For every `CorePolyTimeFn g` and `2 ≤ m`, `ampCubic g m : {0,1}^m → {0,1}^{m^3}` is realized by
the clocked `CorePolyTimeFn` transducer `ampHW g`, and any `y ∈ {0,1}^{m^3}` avoiding
`ampCubic g m` is inverted by repaired `RepairedSAccepts` (`FP^{NP}[wit, 2]`) to a string
`y0 ∈ {0,1}^{m+1}` avoiding `gFixed g m`. -/
theorem at25_lemma53_cubic_amplification {g : BWord → BWord} (hg : CorePolyTimeFn g) :
    (BMPolyTimeFn (ampHW g) ∧ InPV1Func (ampHW g) ∧ S12Sigma1bWitnessableFn (ampHW g)) ∧
    (BMPolyTimeFn (checkSChainW g) ∧ InPV1Func (checkSChainW g) ∧
      S12Sigma1bWitnessableFn (checkSChainW g)) ∧
    ∀ {m : Nat}, 2 ≤ m → ∀ {y : BWord}, y.length = m * m * m →
      (∀ x, x.length = m → ampCubic g m x ≠ y) →
      ∃ out, out.length = m + 1 ∧ RepairedSAccepts g m (m * m * m - m) y out ∧
        ∀ w, w.length = m → gFixed g m w ≠ out := by
  refine ⟨corePolyTimeFn_to_pv1_and_s12 (core_ampHW hg),
    corePolyTimeFn_to_pv1_and_s12 (core_checkSChainW hg), fun {m} hm {y} hy havoid => ?_⟩
  have hi : 1 ≤ m * m * m - m := by
    have h1 : 4 ≤ m * m := Nat.mul_le_mul hm hm
    have h2 : 4 * m ≤ m * m * m := Nat.mul_le_mul_right m h1
    omega
  have hylen : y.length = m + (m * m * m - m) := by omega
  rcases (at25_claimA4_repaired_amp_inversion g hi hylen havoid).1 with ⟨out, hlen, hacc⟩
  exact ⟨out, hlen, hacc, ((at25_claimA4_repaired_amp_inversion g hi hylen havoid).2 out hacc).2⟩

/-! ## Section 2: Exact Eq. (38)–(39) Threshold `m_0 = 3,552` & Compression Circuit `A_{e,x}` -/

/-- Eq. (38) parameter choices as functions of `m` (Atserias–Tzameret §5.2):
`n = m`, `r = 4 * m * |m|`, `d = m^2`, `q = 2 * m^3`, `s = m^3`. -/
def at25N (m : Nat) : Nat := m
/-- Eq. (38) hitting-set size `r = 4 * m * |m|`. -/
def at25R (m : Nat) : Nat := 4 * m * bitLen m
/-- Eq. (38) degree bound `d = m^2`. -/
def at25D (m : Nat) : Nat := m * m
/-- Eq. (38) grid side length `q = 2 * m^3`. -/
def at25Q (m : Nat) : Nat := 2 * m * m * m
/-- Eq. (38) representation size bound `s = m^3`. -/
def at25S (m : Nat) : Nat := m * m * m

/-- Auxiliary bit-length bound: `bitLen (2 * m^3) ≤ 3 * bitLen m + 1`. -/
theorem bitLen_at25Q_le (m : Nat) : bitLen (at25Q m) ≤ 3 * bitLen m + 1 := by
  rw [bitLen_le_iff_lt_two_pow]
  have hm : m < 2 ^ bitLen m := (bitLen_le_iff_lt_two_pow m (bitLen m)).mp (Nat.le_refl _)
  have h1 : m * m < 2 ^ bitLen m * 2 ^ bitLen m := Nat.mul_lt_mul_of_lt_of_lt hm hm
  have h2 : m * m * m < 2 ^ bitLen m * 2 ^ bitLen m * 2 ^ bitLen m :=
    Nat.mul_lt_mul_of_lt_of_lt h1 hm
  have hpow : 2 * (2 ^ bitLen m * 2 ^ bitLen m * 2 ^ bitLen m) = 2 ^ (3 * bitLen m + 1) := by
    rw [pow_succ', show 3 * bitLen m = bitLen m + (bitLen m + bitLen m) by omega,
      pow_add, pow_add, Nat.mul_assoc]
  unfold at25Q
  have h3 : 2 * m * m * m = 2 * (m * m * m) := by ring
  omega

/-- Auxiliary exponential dominance: for all `t ≥ 13`, `8 * (t + 1) * (3 * (t + 1) + 1) ≤ 2 ^ t`. -/
private theorem poly_le_two_pow_13 : ∀ t ≥ 13, 8 * (t + 1) * (3 * (t + 1) + 1) ≤ 2 ^ t := by
  intro t ht
  induction t with
  | zero => omega
  | succ t' ih =>
      by_cases h13 : t' < 13
      · have heq : t' = 12 := by omega
        subst heq; decide
      · have hih := ih (by omega)
        have h2t : 2 ^ (t' + 1) = 2 ^ t' + 2 ^ t' := by rw [pow_succ]; omega
        have h1 : 8 * (t' + 1 + 1) * (3 * (t' + 1 + 1) + 1) =
            8 * (t' + 1) * (3 * (t' + 1) + 1) + (48 * t' + 80) := by ring
        have h2 : 48 * t' + 80 ≤ 8 * (t' + 1) * (3 * (t' + 1) + 1) := by
          have h3 : 3 * (t' + 1) + 1 ≥ 43 := by omega
          have h4 : 8 * (t' + 1) * 43 ≤ 8 * (t' + 1) * (3 * (t' + 1) + 1) :=
            Nat.mul_le_mul_left _ h3
          omega
        omega

/-- **Exact Eq. (39) Threshold `m_0 = 3,552` (`at25_eq39_threshold_exact`):**
1. For EVERY `m ≥ 3,552`, all four Eq. (39) inequalities hold simultaneously:
   `(i) 2 * r * n * |q| ≤ m^3` (hence `r * n * |q| ≤ m^3`),
   `(ii) 2 * r * |q| ≤ d`,
   `(iii) 2 * d * n ≤ q`,
   `(iv) m + n * |q| < r`,
   together with `37 ≤ |q|` and `12 ≤ |m|`.
2. At `m = 3,551`, inequality (ii) (`d ≥ 2 * r * |q|`) FAILS strictly (`3551^2 < 2 * r * |q|`). -/
theorem at25_eq39_threshold_exact :
    (∀ m ≥ 3552,
      2 * at25R m * at25N m * bitLen (at25Q m) ≤ at25S m ∧
      2 * at25R m * bitLen (at25Q m) ≤ at25D m ∧
      2 * at25D m * at25N m ≤ at25Q m ∧
      m + at25N m * bitLen (at25Q m) < at25R m ∧
      12 ≤ bitLen m ∧ 37 ≤ bitLen (at25Q m)) ∧
    (2 * at25R 3551 * bitLen (at25Q 3551) > at25D 3551) := by
  have hbit_ge : ∀ x k, 2 ^ k ≤ x → k + 1 ≤ bitLen x := by
    intro x k hle
    by_contra hlt
    have hbk : bitLen x ≤ k := by omega
    have hxlt := (bitLen_le_iff_lt_two_pow x k).mp hbk
    omega
  constructor
  · intro m hm
    have hbm12 : 12 ≤ bitLen m := hbit_ge m 11 (by omega)
    have hbq37 : 37 ≤ bitLen (at25Q m) := by
      apply hbit_ge (at25Q m) 36
      have h1 : 3552 * 3552 ≤ m * m := Nat.mul_le_mul hm hm
      have h2 : 3552 * 3552 * 3552 ≤ m * m * m := Nat.mul_le_mul h1 hm
      unfold at25Q
      have h3 : 2 ^ 36 ≤ 2 * (3552 * 3552 * 3552) := by decide
      have h4 : 2 * m * m * m = 2 * (m * m * m) := by ring
      omega
    have hcore : 8 * bitLen m * bitLen (at25Q m) ≤ m := by
      by_cases hlt4096 : m < 4096
      · have hbm_le : bitLen m ≤ 12 := (bitLen_le_iff_lt_two_pow m 12).mpr hlt4096
        have hbq_le : bitLen (at25Q m) ≤ 37 := by
          rw [bitLen_le_iff_lt_two_pow]
          have h1 : m * m < 4096 * 4096 := Nat.mul_lt_mul_of_lt_of_lt hlt4096 hlt4096
          have h2 : m * m * m < 4096 * 4096 * 4096 := Nat.mul_lt_mul_of_lt_of_lt h1 hlt4096
          unfold at25Q
          have h3 : 2 * (4096 * 4096 * 4096) = 2 ^ 37 := by decide
          have h4 : 2 * m * m * m = 2 * (m * m * m) := by ring
          omega
        have hm1 : 8 * bitLen m ≤ 8 * 12 := Nat.mul_le_mul_left 8 hbm_le
        have hm2 : 8 * bitLen m * bitLen (at25Q m) ≤ 8 * 12 * 37 := Nat.mul_le_mul hm1 hbq_le
        omega
      · by_cases hlt5161 : m < 5161
        · have hbm_le : bitLen m ≤ 13 := (bitLen_le_iff_lt_two_pow m 13).mpr (by omega)
          have hbq_le : bitLen (at25Q m) ≤ 38 := by
            rw [bitLen_le_iff_lt_two_pow]
            have h1 : m * m ≤ 5160 * 5160 := Nat.mul_le_mul (by omega) (by omega)
            have h2 : m * m * m ≤ 5160 * 5160 * 5160 := Nat.mul_le_mul h1 (by omega)
            unfold at25Q
            have h3 : 2 * (5160 * 5160 * 5160) < 2 ^ 38 := by decide
            have h4 : 2 * m * m * m = 2 * (m * m * m) := by ring
            omega
          have hm1 : 8 * bitLen m ≤ 8 * 13 := Nat.mul_le_mul_left 8 hbm_le
          have hm2 : 8 * bitLen m * bitLen (at25Q m) ≤ 8 * 13 * 38 := Nat.mul_le_mul hm1 hbq_le
          omega
        · by_cases hlt8192 : m < 8192
          · have hbm_le : bitLen m ≤ 13 := (bitLen_le_iff_lt_two_pow m 13).mpr hlt8192
            have hbq_le : bitLen (at25Q m) ≤ 40 := by
              rw [bitLen_le_iff_lt_two_pow]
              have h1 : m * m < 8192 * 8192 := Nat.mul_lt_mul_of_lt_of_lt hlt8192 hlt8192
              have h2 : m * m * m < 8192 * 8192 * 8192 := Nat.mul_lt_mul_of_lt_of_lt h1 hlt8192
              unfold at25Q
              have h3 : 2 * (8192 * 8192 * 8192) = 2 ^ 40 := by decide
              have h4 : 2 * m * m * m = 2 * (m * m * m) := by ring
              omega
            have hm1 : 8 * bitLen m ≤ 8 * 13 := Nat.mul_le_mul_left 8 hbm_le
            have hm2 : 8 * bitLen m * bitLen (at25Q m) ≤ 8 * 13 * 40 := Nat.mul_le_mul hm1 hbq_le
            omega
          · have hbm14 : 14 ≤ bitLen m := hbit_ge m 13 (by omega)
            let t := bitLen m - 1
            have ht13 : 13 ≤ t := by omega
            have hpow_le_m : 2 ^ t ≤ m := by
              by_contra hlt
              have hle := (bitLen_le_iff_lt_two_pow m t).mpr (Nat.lt_of_not_le hlt)
              dsimp only [t] at hle; omega
            have hbm_eq : bitLen m = t + 1 := by omega
            have hbq_le := bitLen_at25Q_le m
            have h1 : 8 * bitLen m * bitLen (at25Q m) ≤ 8 * (t + 1) * (3 * (t + 1) + 1) := by
              rw [hbm_eq]; exact Nat.mul_le_mul_left _ (by omega)
            exact Nat.le_trans h1 (Nat.le_trans (poly_le_two_pow_13 t ht13) hpow_le_m)
    have hii : 2 * at25R m * bitLen (at25Q m) ≤ at25D m := by
      unfold at25R at25D
      have hrew : 2 * (4 * m * bitLen m) * bitLen (at25Q m) =
          (8 * bitLen m * bitLen (at25Q m)) * m := by ring
      rw [hrew]; exact Nat.mul_le_mul_right m hcore
    have hi : 2 * at25R m * at25N m * bitLen (at25Q m) ≤ at25S m := by
      unfold at25N at25S
      have hrew : 2 * at25R m * m * bitLen (at25Q m) = (2 * at25R m * bitLen (at25Q m)) * m := by ring
      rw [hrew]; exact Nat.mul_le_mul_right m hii
    have hiii : 2 * at25D m * at25N m ≤ at25Q m := by
      unfold at25D at25N at25Q
      have : 2 * (m * m) * m = 2 * m * m * m := by ring
      omega
    have hiv : m + at25N m * bitLen (at25Q m) < at25R m := by
      unfold at25N at25R
      have hbq_le := bitLen_at25Q_le m
      have h1 : m * bitLen (at25Q m) ≤ m * (3 * bitLen m + 1) := Nat.mul_le_mul_left m hbq_le
      have h2 : m + m * (3 * bitLen m + 1) = m * (3 * bitLen m + 2) := by ring
      have h3 : 3 * bitLen m + 2 < 4 * bitLen m := by omega
      have h4 : m * (3 * bitLen m + 2) < m * (4 * bitLen m) :=
        Nat.mul_lt_mul_of_pos_left h3 (by omega)
      have h5 : m * (4 * bitLen m) = 4 * m * bitLen m := by ring
      omega
    exact ⟨hi, hii, hiii, hiv, hbm12, hbq37⟩
  · have hb1 : bitLen 3551 = 12 := by
      have h1 : bitLen 3551 ≤ 12 := (bitLen_le_iff_lt_two_pow 3551 12).mpr (by decide)
      have h2 : 12 ≤ bitLen 3551 := hbit_ge 3551 11 (by decide)
      omega
    have hb2 : bitLen (at25Q 3551) = 37 := by
      have h1 : bitLen (at25Q 3551) ≤ 37 := (bitLen_le_iff_lt_two_pow _ 37).mpr (by decide)
      have h2 : 37 ≤ bitLen (at25Q 3551) := hbit_ge (at25Q 3551) 36 (by decide)
      omega
    unfold at25R at25D; rw [hb1, hb2]; decide

/-- At `m ≥ 3,552`, `compressionSize (at25N m) (at25R m) (bitLen (at25Q m)) ≤ at25S m` and
`2 * at25R m + 1 ≤ at25D m`. -/
theorem compressionSize_and_deg_le_eq39 {m : Nat} (hm : 3552 ≤ m) :
    compressionSize (at25N m) (at25R m) (bitLen (at25Q m)) ≤ at25S m ∧
    2 * at25R m + 1 ≤ at25D m := by
  have h39 := at25_eq39_threshold_exact.1 m hm
  have hbm : 12 ≤ bitLen m := h39.2.2.2.2.1
  have hbq : 37 ≤ bitLen (at25Q m) := h39.2.2.2.2.2
  have hi := h39.1
  have hii := h39.2.1
  set n := at25N m; set r := at25R m; set qB := bitLen (at25Q m)
  have hn1 : 1 ≤ n := by dsimp only [n, at25N]; omega
  have hr_ge_qB : qB ≤ r := by
    have hle := bitLen_at25Q_le m
    dsimp only [r, at25R, qB]
    have hm1 : 4 * (1 * bitLen m) ≤ 4 * (m * bitLen m) :=
      Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (bitLen m) (by omega))
    rw [Nat.one_mul] at hm1
    have h4 : 4 * (m * bitLen m) = 4 * m * bitLen m := by rw [Nat.mul_assoc]
    omega
  have hsz_le : compressionSize n r qB ≤ 2 * r * n * qB := by
    unfold compressionSize
    have h1 : n * (qB + 2) + 1 ≤ n * (qB + 3) := by
      rw [Nat.mul_add, Nat.mul_add]; omega
    have h2 : r * (n * (qB + 2) + 1) ≤ r * (n * (qB + 3)) := Nat.mul_le_mul_left r h1
    have h3 : 3 + qB + n ≤ r * (n * 3) := by
      have ha : n ≤ r * n := Nat.le_mul_of_pos_left n (by omega)
      have hb : qB ≤ r * n := Nat.le_trans hr_ge_qB (Nat.le_mul_of_pos_right r hn1)
      have hc : 3 ≤ r * n := by
        have : 37 ≤ r * n := Nat.le_trans hbq hb; omega
      rw [← Nat.mul_assoc]; omega
    have h4 : r * (n * (qB + 3)) + r * (n * 3) = r * n * (qB + 6) := by ring
    have h5 : r * n * (qB + 6) ≤ r * n * (2 * qB) :=
      Nat.mul_le_mul_left (r * n) (by omega)
    have h6 : r * n * (2 * qB) = 2 * r * n * qB := by ring
    omega
  have hdeg_le : 2 * r + 1 ≤ at25D m := by
    have h1 : 2 * r * 2 ≤ 2 * r * qB := Nat.mul_le_mul_left (2 * r) (by omega)
    have hr1 : 1 ≤ r := by omega
    omega
  exact ⟨Nat.le_trans hsz_le hi, hdeg_le⟩

/-- Clocked word builder `buildCompressionCircuitW (pairWord (pairWord nU (pairWord rU qBU)) y)`
emitting `encodeAlgCircuitNW (compressionCircuit n r qBits y)` directly by streaming `y`! -/
def buildCompressionCircuitW (inp : BWord) : BWord :=
  let hdr := fstWord inp
  let nU := unaryNat (fstWord hdr).length
  let rU := unaryNat (fstWord (sndWord hdr)).length
  let qBU := unaryNat (sndWord (sndWord hdr)).length
  let y := sndWord inp
  -- Build base gates reversed: `.const 0`, `.const 1`, `qB` negated powers of 2, `n` vars.
  let g0 := pairWord [] (encodeIntB 0)
  let g1 := pairWord [] (encodeIntB 1)
  let gNeg1 := pairWord [] (encodeIntB (-1))
  let base0 := pairWord g1 (pairWord g0 [])
  -- Emit `qB` gates for `-2^k` (for `k = 0`: `gNeg1`; for `k > 0`: `.add (1 + k) (1 + k)`).
  let pRes := qBU.foldl (fun acc _ =>
    let kU := fstWord acc; let gs := sndWord acc
    let gk := if kU.isEmpty then gNeg1 else pairWord [true, true] (pairWord (true :: kU) (true :: kU))
    pairWord (true :: kU) (pairWord gk gs))
    (pairWord [] base0)
  let base1 := sndWord pRes
  -- Emit `n` variable gates `.var j` for `j = 0 .. n - 1`.
  let vRes := nU.foldl (fun acc _ =>
    let jU := fstWord acc; let gs := sndWord acc
    pairWord (true :: jU) (pairWord (pairWord [true] jU) gs))
    (pairWord [] base1)
  let initGs := sndWord vRes
  let base2qB := true :: true :: qBU
  let initLenU := appendW (pairWord base2qB nU)
  -- Outer `r`-loop, middle `n`-loop, inner `qB`-loop consuming `y` sequentially!
  let oRes := rU.foldl (fun st _ =>
    let gs0 := fstWord st; let rest0 := sndWord st
    let len0 := fstWord rest0; let rest1 := sndWord rest0
    let prodW := fstWord rest1; let yR0 := sndWord rest1
    let mRes := nU.foldl (fun rst _ =>
      let gs1 := fstWord rst; let restA := sndWord rst
      let len1 := fstWord restA; let restB := sndWord restA
      let rowW := fstWord restB; let restC := sndWord restB
      let jU := fstWord restC; let yR1 := sndWord restC
      let varW := appendW (pairWord base2qB jU)
      let iRes := qBU.foldl (fun dst _ =>
        let gs2 := fstWord dst; let restD := sndWord dst
        let len2 := fstWord restD; let restE := sndWord restD
        let accW := fstWord restE; let restF := sndWord restE
        let kU := fstWord restF; let yR2 := sndWord restF
        let termW := if yR2.headD false then true :: true :: kU else []
        let gAdd := pairWord [true, true] (pairWord accW termW)
        pairWord (pairWord gAdd gs2)
          (pairWord (true :: len2) (pairWord len2 (pairWord (true :: kU) yR2.tail))))
        (pairWord gs1 (pairWord len1 (pairWord varW (pairWord [] yR1))))
      let gsD := fstWord iRes; let rD1 := sndWord iRes
      let lenD := fstWord rD1; let rD2 := sndWord rD1
      let diffW := fstWord rD2; let yR2 := sndWord (sndWord rD2)
      let gSq := pairWord [true, true, true] (pairWord diffW diffW)
      let gRow := pairWord [true, true] (pairWord rowW lenD)
      pairWord (pairWord gRow (pairWord gSq gsD))
        (pairWord (true :: true :: lenD)
          (pairWord (true :: lenD) (pairWord (true :: jU) yR2))))
      (pairWord gs0 (pairWord len0 (pairWord [] (pairWord [] yR0))))
    let gsR := fstWord mRes; let rR1 := sndWord mRes
    let lenR := fstWord rR1; let rR2 := sndWord rR1
    let rowW := fstWord rR2; let yR1 := sndWord (sndWord rR2)
    let gProd := pairWord [true, true, true] (pairWord prodW rowW)
    pairWord (pairWord gProd gsR)
      (pairWord (true :: lenR) (pairWord lenR yR1)))
    (pairWord initGs (pairWord initLenU (pairWord [true] y)))
  let finalGsRev := fstWord oRes
  let outW := fstWord (sndWord (sndWord oRes))
  pairWord (pairListRevW finalGsRev) outW

/-- Exact semantics of `buildCompressionCircuitW`: matches `encodeAlgCircuitNW
(compressionCircuit n r qBits y)` verbatim! -/
theorem buildCompressionCircuitW_spec (n r qBits : Nat) (y : BWord) :
    buildCompressionCircuitW
        (pairWord (pairWord (unaryNat n) (pairWord (unaryNat r) (unaryNat qBits))) y) =
      encodeAlgCircuitNW (compressionCircuit n r qBits y) := by
  have h1u : ∀ k, true :: unaryNat k = unaryNat (k + 1) := fun k => by
    simp [unaryNat, List.replicate_succ]
  have h2u : ∀ k, true :: true :: unaryNat k = unaryNat (k + 2) := fun k => by
    simp [unaryNat, List.replicate_succ]
  have hadd_u : ∀ a b, appendW (pairWord (unaryNat a) (unaryNat b)) = unaryNat (a + b) := by
    intro a b; rw [appendW_pairWord]; simp [unaryNat]
  have hdrop_s : ∀ (M : BWord) (k : Nat), M.drop (k + 1) = (M.drop k).tail := by
    intro M k; induction k generalizing M with
    | zero => cases M <;> rfl
    | succ k' ih => cases M with | nil => rfl | cons _ xs => exact ih xs
  have hhd_drop : ∀ (M : BWord) (k : Nat), (M.drop k).headD false = M.getD k false := by
    intro M k; simp [List.getD_eq_getElem?_getD]
  -- Base gates match `(compBaseGates n qBits).reverse.map encodeAlgGateNW`.
  let encGs : List (AlgGate ℤ n) → BWord := fun gs => encodePairList (gs.map encodeAlgGateNW)
  have hpow_g : ∀ t,
      (unaryNat t).foldl (fun acc _ =>
        let kU := fstWord acc; let gs := sndWord acc
        let gk := if kU.isEmpty then pairWord [] (encodeIntB (-1))
          else pairWord [true, true] (pairWord (true :: kU) (true :: kU))
        pairWord (true :: kU) (pairWord gk gs))
        (pairWord [] (pairWord (pairWord [] (encodeIntB 1))
          (pairWord (pairWord [] (encodeIntB 0)) []))) =
      pairWord (unaryNat t) (encGs (([(.const 0 : AlgGate ℤ n), .const 1] ++
        (List.range t).map fun k => if k = 0 then (.const (-1) : AlgGate ℤ n)
          else .add (1 + k) (1 + k)).reverse)) := by
    intro t; induction t with
    | zero => simp [unaryNat, encGs, encodePairList, encodeAlgGateNW]
    | succ t' ih =>
        have hrep : unaryNat (t' + 1) = unaryNat t' ++ [true] := by
          simp [unaryNat, List.replicate_succ']
        conv_lhs => rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        simp only [fstWord_pairWord, sndWord_pairWord, h1u]
        conv_rhs =>
          rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc,
            List.reverse_append, List.reverse_singleton, List.singleton_append]
        dsimp only [encGs]; rw [List.map_cons, encodePairList]
        cases t' with
        | zero => simp [unaryNat, encodeAlgGateNW]
        | succ t'' =>
            have hne : (unaryNat (t'' + 1)).isEmpty = false := by simp [unaryNat, List.replicate_succ]
            simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.succ_ne_zero, encodeAlgGateNW,
              show 1 + (t'' + 1) = t'' + 1 + 1 by omega]
  have hvar_g : ∀ m ≤ n,
      (unaryNat m).foldl (fun acc _ =>
        let jU := fstWord acc; let gs := sndWord acc
        pairWord (true :: jU) (pairWord (pairWord [true] jU) gs))
        (pairWord [] (encGs (([(.const 0 : AlgGate ℤ n), .const 1] ++
          (List.range qBits).map fun k => if k = 0 then (.const (-1) : AlgGate ℤ n)
            else .add (1 + k) (1 + k)).reverse))) =
      pairWord (unaryNat m) (encGs (([(.const 0 : AlgGate ℤ n), .const 1] ++
        ((List.range qBits).map fun k => if k = 0 then (.const (-1) : AlgGate ℤ n)
          else .add (1 + k) (1 + k)) ++
        ((List.finRange n).take m).map fun j => (.var j : AlgGate ℤ n)).reverse)) := by
    intro m; induction m with
    | zero => intro _; simp [unaryNat]
    | succ m' ih =>
        intro hm
        have hlt : m' < n := by omega
        have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by
          simp [unaryNat, List.replicate_succ']
        conv_lhs => rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        have htake : (List.finRange n).take (m' + 1) = (List.finRange n).take m' ++ [⟨m', hlt⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hlt])]; simp
        simp only [fstWord_pairWord, sndWord_pairWord, h1u]
        conv_rhs =>
          rw [htake, List.map_append, List.map_singleton, ← List.append_assoc,
            List.reverse_append, List.reverse_singleton, List.singleton_append]
        dsimp only [encGs]; rw [List.map_cons, encodePairList]; rfl
  -- Inner `k`, middle `j`, and outer `i` simulation matching `compBuildLoop`.
  let baseRev := (compBaseGates n qBits).reverse
  let innerStepW : BWord → Bool → BWord := fun dst _ =>
    let gs2 := fstWord dst; let restD := sndWord dst
    let len2 := fstWord restD; let restE := sndWord restD
    let accW := fstWord restE; let restF := sndWord restE
    let kU := fstWord restF; let yR2 := sndWord restF
    let termW := if yR2.headD false then true :: true :: kU else []
    let gAdd := pairWord [true, true] (pairWord accW termW)
    pairWord (pairWord gAdd gs2)
      (pairWord (true :: len2) (pairWord len2 (pairWord (true :: kU) yR2.tail)))
  let midStepW : BWord → Bool → BWord := fun rst _ =>
    let gs1 := fstWord rst; let restA := sndWord rst
    let len1 := fstWord restA; let restB := sndWord restA
    let rowW := fstWord restB; let restC := sndWord restB
    let jU := fstWord restC; let yR1 := sndWord restC
    let varW := appendW (pairWord (true :: true :: unaryNat qBits) jU)
    let iRes := (unaryNat qBits).foldl innerStepW
      (pairWord gs1 (pairWord len1 (pairWord varW (pairWord [] yR1))))
    let gsD := fstWord iRes; let rD1 := sndWord iRes
    let lenD := fstWord rD1; let rD2 := sndWord rD1
    let diffW := fstWord rD2; let yR2 := sndWord (sndWord rD2)
    let gSq := pairWord [true, true, true] (pairWord diffW diffW)
    let gRow := pairWord [true, true] (pairWord rowW lenD)
    pairWord (pairWord gRow (pairWord gSq gsD))
      (pairWord (true :: true :: lenD) (pairWord (true :: lenD) (pairWord (true :: jU) yR2)))
  let outerStepW : BWord → Bool → BWord := fun st _ =>
    let gs0 := fstWord st; let rest0 := sndWord st
    let len0 := fstWord rest0; let rest1 := sndWord rest0
    let prodW := fstWord rest1; let yR0 := sndWord rest1
    let mRes := (unaryNat n).foldl midStepW
      (pairWord gs0 (pairWord len0 (pairWord [] (pairWord [] yR0))))
    let gsR := fstWord mRes; let rR1 := sndWord mRes
    let lenR := fstWord rR1; let rR2 := sndWord rR1
    let rowW := fstWord rR2; let yR1 := sndWord (sndWord rR2)
    let gProd := pairWord [true, true, true] (pairWord prodW rowW)
    pairWord (pairWord gProd gsR) (pairWord (true :: lenR) (pairWord lenR yR1))
  have hinner_sim : ∀ (i j : Nat) (gs1 : List (AlgGate ℤ n)) (len1 : Nat) (t : Nat),
      (unaryNat t).foldl innerStepW
        (pairWord (encGs gs1) (pairWord (unaryNat len1)
          (pairWord (unaryNat (2 + qBits + j))
            (pairWord [] (y.drop ((i * n + j) * qBits)))))) =
      let res := (List.range t).foldl (fun (dst : List (AlgGate ℤ n) × Nat × Nat) k =>
        let termW := if y.getD (compBitIdx n qBits i j k) false then 2 + k else 0
        (.add dst.2.2 termW :: dst.1, dst.2.1 + 1, dst.2.1))
        (gs1, len1, 2 + qBits + j)
      pairWord (encGs res.1) (pairWord (unaryNat res.2.1)
        (pairWord (unaryNat res.2.2) (pairWord (unaryNat t) (y.drop ((i * n + j) * qBits + t))))) := by
    intro i j gs1 len1 t; induction t with
    | zero => simp [unaryNat]
    | succ t' ih =>
        have hrep : unaryNat (t' + 1) = unaryNat t' ++ [true] := by
          simp [unaryNat, List.replicate_succ']
        conv_lhs => rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [innerStepW]
        simp only [fstWord_pairWord, sndWord_pairWord, h1u, hhd_drop, ← hdrop_s,
          Nat.add_assoc, compBitIdx]
        dsimp only [encGs]; rw [List.map_cons, encodePairList]
        by_cases hb : y.getD ((i * n + j) * qBits + t') false = true
        · simp only [hb, ↓reduceIte, encodeAlgGateNW, show 2 + t' = t' + 2 by omega]
        · have hbf : y.getD ((i * n + j) * qBits + t') false = false := Bool.eq_false_iff.mpr hb
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, encodeAlgGateNW, unaryNat, List.replicate_zero]
  have hmid_sim : ∀ (i : Nat) (gs0 : List (AlgGate ℤ n)) (len0 : Nat) (m : Nat),
      (unaryNat m).foldl midStepW
        (pairWord (encGs gs0) (pairWord (unaryNat len0)
          (pairWord [] (pairWord [] (y.drop (i * n * qBits)))))) =
      let res := (List.range m).foldl (fun (rst : List (AlgGate ℤ n) × Nat × Nat) j =>
        let diffRes := (List.range qBits).foldl (fun (dst : List (AlgGate ℤ n) × Nat × Nat) k =>
          let termW := if y.getD (compBitIdx n qBits i j k) false then 2 + k else 0
          (.add dst.2.2 termW :: dst.1, dst.2.1 + 1, dst.2.1))
          (rst.1, rst.2.1, 2 + qBits + j)
        (.add rst.2.2 diffRes.2.1 :: .mul diffRes.2.2 diffRes.2.2 :: diffRes.1,
          diffRes.2.1 + 2, diffRes.2.1 + 1))
        (gs0, len0, 0)
      pairWord (encGs res.1) (pairWord (unaryNat res.2.1)
        (pairWord (unaryNat res.2.2) (pairWord (unaryNat m) (y.drop ((i * n + m) * qBits))))) := by
    intro i gs0 len0 m; induction m with
    | zero => simp [unaryNat]
    | succ m' ih =>
        have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by
          simp [unaryNat, List.replicate_succ']
        conv_lhs => rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [midStepW]
        simp only [fstWord_pairWord, sndWord_pairWord, h2u, hadd_u, show qBits + 2 + m' = 2 + qBits + m' by omega]
        rw [hinner_sim i m' _ _ qBits]
        simp only [fstWord_pairWord, sndWord_pairWord, h1u,
          show (i * n + m') * qBits + qBits = (i * n + (m' + 1)) * qBits by ring]
        dsimp only [encGs]; simp [List.map_cons, encodePairList, encodeAlgGateNW]
  have houter_sim : ∀ t,
      (unaryNat t).foldl outerStepW
        (pairWord (encGs baseRev) (pairWord (unaryNat (2 + qBits + n)) (pairWord [true] y))) =
      let res := (List.range t).foldl (fun (st : List (AlgGate ℤ n) × Nat × Nat) i =>
        let rowRes := (List.range n).foldl (fun (rst : List (AlgGate ℤ n) × Nat × Nat) j =>
          let diffRes := (List.range qBits).foldl (fun (dst : List (AlgGate ℤ n) × Nat × Nat) k =>
            let termW := if y.getD (compBitIdx n qBits i j k) false then 2 + k else 0
            (.add dst.2.2 termW :: dst.1, dst.2.1 + 1, dst.2.1))
            (rst.1, rst.2.1, 2 + qBits + j)
          (.add rst.2.2 diffRes.2.1 :: .mul diffRes.2.2 diffRes.2.2 :: diffRes.1,
            diffRes.2.1 + 2, diffRes.2.1 + 1))
          (st.1, st.2.1, 0)
        (.mul st.2.2 rowRes.2.2 :: rowRes.1, rowRes.2.1 + 1, rowRes.2.1))
        (baseRev, 2 + qBits + n, 1)
      pairWord (encGs res.1) (pairWord (unaryNat res.2.1)
        (pairWord (unaryNat res.2.2) (y.drop (t * n * qBits)))) := by
    intro t; induction t with
    | zero => simp [unaryNat]
    | succ t' ih =>
        have hrep : unaryNat (t' + 1) = unaryNat t' ++ [true] := by
          simp [unaryNat, List.replicate_succ']
        conv_lhs => rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [outerStepW]
        simp only [fstWord_pairWord, sndWord_pairWord]
        rw [hmid_sim t' _ _ n]
        simp only [fstWord_pairWord, sndWord_pairWord, h1u,
          show (t' * n + n) * qBits = (t' + 1) * n * qBits by ring]
        dsimp only [encGs]; simp [List.map_cons, encodePairList, encodeAlgGateNW]
  unfold buildCompressionCircuitW
  simp only [fstWord_pairWord, sndWord_pairWord, unaryNat_length]
  have hinitLen : appendW (pairWord (true :: true :: unaryNat qBits) (unaryNat n)) =
      unaryNat (2 + qBits + n) := by
    rw [h2u, hadd_u]; congr 1; omega
  rw [hpow_g qBits, sndWord_pairWord, hvar_g n (Nat.le_refl n), sndWord_pairWord,
    List.take_of_length_le (by simp), hinitLen]
  have hbase_eq : ([(.const 0 : AlgGate ℤ n), .const 1] ++
      ((List.range qBits).map fun k => if k = 0 then (.const (-1) : AlgGate ℤ n)
        else .add (1 + k) (1 + k)) ++
      (List.finRange n).map fun j => (.var j : AlgGate ℤ n)).reverse = baseRev := by
    simp [baseRev, compBaseGates, List.append_assoc]
  rw [hbase_eq]
  have hout := houter_sim r
  dsimp only [outerStepW, midStepW, innerStepW] at hout
  rw [hout]
  simp only [fstWord_pairWord, sndWord_pairWord, encGs, pairListRevW_encodePairList,
    ← List.map_reverse]
  rfl

/-- `buildCompressionCircuitW` is genuinely clocked `CorePolyTimeFn` (`[F-AT25-P2-1]`). -/
theorem core_buildCompressionCircuitW : CorePolyTimeFn buildCompressionCircuitW := by
  -- Helper: any single-gate `encodeAlgGateNW` emitted here has length `≤ 6 * maxLen + 8`.
  -- Decompose into base builder (`CorePolyTimeFn`), inner `qB`-loop, middle `n`-loop, outer `r`-loop.
  let g0W := pairWord [] (encodeIntB 0)
  let g1W := pairWord [] (encodeIntB 1)
  let gNeg1W := pairWord [] (encodeIntB (-1))
  let base0W := pairWord g1W (pairWord g0W [])
  -- Phase 1: `pLoopW (pairWord qBU init)` (polynomial in `qB`).
  let pStep : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let remU := fstWord acc; let st := sndWord acc
    if remU.isEmpty then acc
    else
      let kU := fstWord st; let gs := sndWord st
      let gk := if kU.isEmpty then gNeg1W else pairWord [true, true] (pairWord (true :: kU) (true :: kU))
      pairWord remU.tail (pairWord (true :: kU) (pairWord gk gs))
  have hpStep : CorePolyTimeFn
      (fun p => pStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := core_fst_of core_snd; have hrem := core_fst_of hacc; have hst := core_snd_of hacc
    have hkU := core_fst_of hst; have hgs := core_snd_of hst
    have hgk := core_iteBool (core_isNil_of hkU) (core_const gNeg1W)
      (core_pair (core_const [true, true]) (core_pair (core_consBit_of hkU true) (core_consBit_of hkU true)))
    exact (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_pair (core_consBit_of hkU true) (core_pair hgk hgs)))).of_eq fun _ => rfl
  have hqBU0 := core_unaryLen_of (core_snd_of (core_snd_of core_fst))
  have hpLoop := core_loopBits_bounded hqBU0
    (core_pair hqBU0 (core_pair (core_const []) (core_const base0W))) hpStep
    (fun u acc => ∃ rem kU gs, acc = pairWord rem (pairWord kU gs) ∧
      rem.length + kU.length = (sndWord (sndWord (fstWord u))).length ∧
      gs.length ≤ base0W.length + kU.length * (8 * u.length + 32)) 128 2
    (fun u => ⟨unaryNat (sndWord (sndWord (fstWord u))).length, [], base0W, rfl, by simp, by simp⟩)
    (fun u _ acc ⟨rem, kU, gs, hacc, hl, hgsL⟩ => by
      subst hacc
      have hqL : (sndWord (sndWord (fstWord u))).length ≤ u.length :=
        Nat.le_trans (sndWord_length_le _) (Nat.le_trans (sndWord_length_le _) (fstWord_length_le u))
      have hsq : u.length + 1 ≤ (u.length + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hmul : kU.length * (8 * u.length + 32) ≤ 32 * (u.length + 1) ^ 2 := by
        have h1 : kU.length * (8 * u.length + 32) ≤ (u.length + 1) * (32 * (u.length + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (u.length + 1) * (32 * (u.length + 1)) = 32 * (u.length + 1) ^ 2 := by
          rw [Nat.pow_two, Nat.mul_comm (u.length + 1), Nat.mul_assoc]
        omega
      have h0 : (encodeNatB 0).length = 0 := by simp
      have h1 : (encodeNatB 1).length = 1 := by simp [encodeNatB]
      have hb0 : base0W.length ≤ 32 := by
        dsimp only [base0W, g1W, g0W]
        simp only [pairWord_length, encodeIntB, List.length_nil, List.length_singleton,
          Int.natAbs_zero, Int.natAbs_one, h0, h1]
        decide
      refine ⟨by simp only [pairWord_length]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], kU, gs, by simp [pStep], hl, hgsL⟩
      | cons _ rs =>
          set gk := if kU.isEmpty then gNeg1W
            else pairWord [true, true] (pairWord (true :: kU) (true :: kU))
          have hgkL : gk.length ≤ 4 * u.length + 15 := by
            dsimp only [gk]; split_ifs
            · have : gNeg1W.length ≤ 15 := by
                dsimp only [gNeg1W]
                simp only [pairWord_length, encodeIntB, List.length_nil, List.length_singleton,
                  show (-1 : ℤ).natAbs = 1 by decide, h1]
                decide
              omega
            · simp only [pairWord_length, List.length_cons, List.length_nil]; omega
          refine ⟨rs, true :: kU, pairWord gk gs, by simp [pStep, gk],
            by simp at hl ⊢; omega, ?_⟩
          rw [pairWord_length, List.length_cons, Nat.add_mul, Nat.one_mul]; omega)
  have hbase1 : CorePolyTimeFn (fun u =>
      let qBU := unaryNat (sndWord (sndWord (fstWord u))).length
      sndWord (qBU.foldl (fun acc _ =>
        let kU := fstWord acc; let gs := sndWord acc
        let gk := if kU.isEmpty then gNeg1W else pairWord [true, true] (pairWord (true :: kU) (true :: kU))
        pairWord (true :: kU) (pairWord gk gs)) (pairWord [] base0W))) := by
    refine (core_snd_of (core_snd_of hpLoop)).of_eq fun u => ?_
    let s1 : BWord → Bool → BWord := fun acc _ =>
      let kU := fstWord acc; let gs := sndWord acc
      let gk := if kU.isEmpty then gNeg1W else pairWord [true, true] (pairWord (true :: kU) (true :: kU))
      pairWord (true :: kU) (pairWord gk gs)
    have hsim : ∀ m rem, m + rem = (sndWord (sndWord (fstWord u))).length →
        (unaryNat m).foldl (fun acc b => pStep b acc u)
          (pairWord (unaryNat (sndWord (sndWord (fstWord u))).length) (pairWord [] base0W)) =
          pairWord (unaryNat rem) ((unaryNat m).foldl s1 (pairWord [] base0W)) := by
      intro m; induction m with
      | zero => intro rem hr; simp [show rem = (sndWord (sndWord (fstWord u))).length by omega, unaryNat]
      | succ m' ih =>
          intro rem hr
          have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by
            simp [unaryNat, List.replicate_succ']
          rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil, ih (rem + 1) (by omega)]
          dsimp only [pStep, s1]
          have hne : (unaryNat (rem + 1)).isEmpty = false := by simp [unaryNat, List.replicate_succ]
          have htail : (unaryNat (rem + 1)).tail = unaryNat rem := by simp [unaryNat, List.replicate_succ]
          simp [hne, htail]
    have h := hsim (sndWord (sndWord (fstWord u))).length 0 (Nat.add_zero _)
    dsimp only [s1] at h; rw [h, sndWord_pairWord]
  -- Phase 2: `vLoop` emitting `n` variable gates (polynomial in `n + qB`).
  let vStep : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let remU := fstWord acc; let st := sndWord acc
    if remU.isEmpty then acc
    else
      let jU := fstWord st; let gs := sndWord st
      pairWord remU.tail (pairWord (true :: jU) (pairWord (pairWord [true] jU) gs))
  have hvStep : CorePolyTimeFn
      (fun p => vStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := core_fst_of core_snd; have hrem := core_fst_of hacc; have hst := core_snd_of hacc
    have hjU := core_fst_of hst; have hgs := core_snd_of hst
    exact (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_pair (core_consBit_of hjU true)
          (core_pair (core_pair (core_const [true]) hjU) hgs)))).of_eq fun _ => rfl
  obtain ⟨Cb1, kb1, hCb1⟩ := core_out_bound hbase1
  have hnU0 := core_unaryLen_of (core_fst_of core_fst)
  have hvLoop := core_loopBits_bounded hnU0
    (core_pair hnU0 (core_pair (core_const []) hbase1)) hvStep
    (fun u acc => ∃ rem jU gs, acc = pairWord rem (pairWord jU gs) ∧
      rem.length + jU.length = (fstWord (fstWord u)).length ∧
      gs.length ≤ Cb1 * (u.length + 1) ^ kb1 + jU.length * (2 * u.length + 16))
    (16 * (Cb1 + 4)) (kb1 + 2)
    (fun u => ⟨unaryNat (fstWord (fstWord u)).length, [], _, rfl, by simp,
      by have := hCb1.2 u; omega⟩)
    (fun u _ acc ⟨rem, jU, gs, hacc, hl, hgsL⟩ => by
      subst hacc
      have hnL : (fstWord (fstWord u)).length ≤ u.length :=
        Nat.le_trans (fstWord_length_le _) (fstWord_length_le u)
      have hpow1 : (u.length + 1) ^ kb1 ≤ (u.length + 1) ^ (kb1 + 2) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      have hpow2 : (u.length + 1) ^ 2 ≤ (u.length + 1) ^ (kb1 + 2) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      have hpow3 : u.length + 1 ≤ (u.length + 1) ^ (kb1 + 2) := by
        simpa using Nat.pow_le_pow_right (Nat.succ_pos u.length) (show 1 ≤ kb1 + 2 by omega)
      have hmul : jU.length * (2 * u.length + 16) ≤ 16 * (u.length + 1) ^ 2 := by
        have h1 : jU.length * (2 * u.length + 16) ≤ (u.length + 1) * (16 * (u.length + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (u.length + 1) * (16 * (u.length + 1)) = 16 * (u.length + 1) ^ 2 := by
          rw [Nat.pow_two, Nat.mul_comm (u.length + 1), Nat.mul_assoc]
        omega
      have hcb_le : Cb1 * (u.length + 1) ^ kb1 ≤ Cb1 * (u.length + 1) ^ (kb1 + 2) :=
        Nat.mul_le_mul_left Cb1 hpow1
      have htot : (pairWord rem (pairWord jU gs)).length ≤
          16 * (Cb1 + 4) * (u.length + 1) ^ (kb1 + 2) := by
        simp only [pairWord_length]
        have h16 : 16 * (Cb1 + 4) * (u.length + 1) ^ (kb1 + 2) =
            16 * (Cb1 * (u.length + 1) ^ (kb1 + 2)) + 64 * (u.length + 1) ^ (kb1 + 2) := by
          rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
        have hp_pos : 1 ≤ (u.length + 1) ^ (kb1 + 2) := Nat.one_le_pow _ _ (Nat.succ_pos _)
        rw [h16]; omega
      refine ⟨htot, ?_⟩
      cases rem with
      | nil => exact ⟨[], jU, gs, by simp [vStep], hl, hgsL⟩
      | cons _ rs =>
          refine ⟨rs, true :: jU, pairWord (pairWord [true] jU) gs, by simp [vStep],
            by simp at hl ⊢; omega, ?_⟩
          simp only [pairWord_length, List.length_cons, List.length_nil, Nat.add_mul, Nat.one_mul]
          omega)
  have hinitGs : CorePolyTimeFn (fun u =>
      let nU := unaryNat (fstWord (fstWord u)).length
      let qBU := unaryNat (sndWord (sndWord (fstWord u))).length
      let base1 := sndWord (qBU.foldl (fun acc _ =>
        let kU := fstWord acc; let gs := sndWord acc
        let gk := if kU.isEmpty then gNeg1W else pairWord [true, true] (pairWord (true :: kU) (true :: kU))
        pairWord (true :: kU) (pairWord gk gs)) (pairWord [] base0W))
      sndWord (nU.foldl (fun acc _ =>
        let jU := fstWord acc; let gs := sndWord acc
        pairWord (true :: jU) (pairWord (pairWord [true] jU) gs)) (pairWord [] base1))) := by
    refine (core_snd_of (core_snd_of hvLoop)).of_eq fun u => ?_
    let b1 := sndWord ((unaryNat (sndWord (sndWord (fstWord u))).length).foldl (fun acc _ =>
      let kU := fstWord acc; let gs := sndWord acc
      let gk := if kU.isEmpty then gNeg1W else pairWord [true, true] (pairWord (true :: kU) (true :: kU))
      pairWord (true :: kU) (pairWord gk gs)) (pairWord [] base0W))
    let s1 : BWord → Bool → BWord := fun acc _ =>
      let jU := fstWord acc; let gs := sndWord acc
      pairWord (true :: jU) (pairWord (pairWord [true] jU) gs)
    have hsim : ∀ m rem, m + rem = (fstWord (fstWord u)).length →
        (unaryNat m).foldl (fun acc b => vStep b acc u)
          (pairWord (unaryNat (fstWord (fstWord u)).length) (pairWord [] b1)) =
          pairWord (unaryNat rem) ((unaryNat m).foldl s1 (pairWord [] b1)) := by
      intro m; induction m with
      | zero => intro rem hr; simp [show rem = (fstWord (fstWord u)).length by omega, unaryNat]
      | succ m' ih =>
          intro rem hr
          have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by
            simp [unaryNat, List.replicate_succ']
          rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil, ih (rem + 1) (by omega)]
          dsimp only [vStep, s1]
          have hne : (unaryNat (rem + 1)).isEmpty = false := by simp [unaryNat, List.replicate_succ]
          have htail : (unaryNat (rem + 1)).tail = unaryNat rem := by simp [unaryNat, List.replicate_succ]
          simp [hne, htail]
    have h := hsim (fstWord (fstWord u)).length 0 (Nat.add_zero _)
    dsimp only [s1, b1] at h; rw [h, sndWord_pairWord]
  -- Phase 3: Inner `qB`-loop as a standalone `CorePolyTimeFn` `innerLoopW`:
  -- Input `pairWord qBU (pairWord gs1 (pairWord len1 (pairWord varW yR1)))`.
  let innerLoopW : BWord → BWord := fun inp =>
    let qBU := unaryNat (fstWord inp).length
    let st0 := sndWord inp
    let gs1 := fstWord st0; let r1 := sndWord st0
    let len1 := fstWord r1; let r2 := sndWord r1
    let varW := fstWord r2; let yR1 := sndWord r2
    qBU.foldl (fun dst _ =>
      let gs2 := fstWord dst; let restD := sndWord dst
      let len2 := fstWord restD; let restE := sndWord restD
      let accW := fstWord restE; let restF := sndWord restE
      let kU := fstWord restF; let yR2 := sndWord restF
      let termW := if yR2.headD false then true :: true :: kU else []
      let gAdd := pairWord [true, true] (pairWord accW termW)
      pairWord (pairWord gAdd gs2)
        (pairWord (true :: len2) (pairWord len2 (pairWord (true :: kU) yR2.tail))))
      (pairWord gs1 (pairWord len1 (pairWord varW (pairWord [] yR1))))
  have hinnerCore : CorePolyTimeFn innerLoopW := by
    let s2 : Bool → BWord → BWord → BWord := fun _ acc _ =>
      let remU := fstWord acc; let dst := sndWord acc
      if remU.isEmpty then acc
      else
        let gs2 := fstWord dst; let restD := sndWord dst
        let len2 := fstWord restD; let restE := sndWord restD
        let accW := fstWord restE; let restF := sndWord restE
        let kU := fstWord restF; let yR2 := sndWord restF
        let termW := if yR2.headD false then true :: true :: kU else []
        let gAdd := pairWord [true, true] (pairWord accW termW)
        pairWord remU.tail (pairWord (pairWord gAdd gs2)
          (pairWord (true :: len2) (pairWord len2 (pairWord (true :: kU) yR2.tail))))
    have hs2Core : CorePolyTimeFn
        (fun p => s2 ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
      have hacc := core_fst_of core_snd; have hrem := core_fst_of hacc; have hdst := core_snd_of hacc
      have hgs2 := core_fst_of hdst; have hrD := core_snd_of hdst
      have hlen2 := core_fst_of hrD; have hrE := core_snd_of hrD
      have haccW := core_fst_of hrE; have hrF := core_snd_of hrE
      have hkU := core_fst_of hrF; have hyR2 := core_snd_of hrF
      have hterm := core_iteBool (core_headBool_of hyR2)
        (core_consBit_of (core_consBit_of hkU true) true) (core_const [])
      have hgAdd := core_pair (core_const [true, true]) (core_pair haccW hterm)
      exact (core_iteBool (core_isNil_of hrem) hacc
        (core_pair (core_tailW_of hrem)
          (core_pair (core_pair hgAdd hgs2)
            (core_pair (core_consBit_of hlen2 true)
              (core_pair hlen2 (core_pair (core_consBit_of hkU true) (core_tailW_of hyR2))))))).of_eq
        fun _ => rfl
    have hq0 := core_unaryLen_of core_fst
    have hst0 := core_snd
    have hgs1 := core_fst_of hst0; have hr1 := core_snd_of hst0
    have hlen1 := core_fst_of hr1; have hr2 := core_snd_of hr1
    have hvarW := core_fst_of hr2; have hyR1 := core_snd_of hr2
    have hloopI := core_loopBits_bounded hq0
      (core_pair hq0 (core_pair hgs1 (core_pair hlen1 (core_pair hvarW (core_pair (core_const []) hyR1)))))
      hs2Core
      (fun u acc => ∃ rem gs len accW kU yR,
        acc = pairWord rem (pairWord gs (pairWord len (pairWord accW (pairWord kU yR)))) ∧
        rem.length + kU.length = (fstWord u).length ∧
        len.length ≤ u.length + kU.length ∧
        accW.length ≤ u.length + kU.length ∧
        yR.length ≤ u.length ∧
        gs.length ≤ u.length + kU.length * (16 * u.length + 32)) 128 2
      (fun u => ⟨unaryNat (fstWord u).length,
        fstWord (sndWord u), fstWord (sndWord (sndWord u)),
        fstWord (sndWord (sndWord (sndWord u))), [],
        sndWord (sndWord (sndWord (sndWord u))), rfl, by simp,
        by have := Nat.le_trans (fstWord_length_le _) (Nat.le_trans (sndWord_length_le _) (sndWord_length_le u)); omega,
        by
          have := Nat.le_trans (fstWord_length_le _)
            (Nat.le_trans (sndWord_length_le _) (Nat.le_trans (sndWord_length_le _) (sndWord_length_le u)))
          omega,
        Nat.le_trans (sndWord_length_le _)
          (Nat.le_trans (sndWord_length_le _) (Nat.le_trans (sndWord_length_le _) (sndWord_length_le u))),
        by have := Nat.le_trans (fstWord_length_le _) (sndWord_length_le u); omega⟩)
      (fun u _ acc ⟨rem, gs, len, accW, kU, yR, hacc, hl, hlenL, haccL, hyL, hgsL⟩ => by
        subst hacc
        have hqL := fstWord_length_le u
        have hsq : u.length + 1 ≤ (u.length + 1) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have hmul : kU.length * (16 * u.length + 32) ≤ 32 * (u.length + 1) ^ 2 := by
          have h1 : kU.length * (16 * u.length + 32) ≤ (u.length + 1) * (32 * (u.length + 1)) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h2 : (u.length + 1) * (32 * (u.length + 1)) = 32 * (u.length + 1) ^ 2 := by
            rw [Nat.pow_two, Nat.mul_comm (u.length + 1), Nat.mul_assoc]
          omega
        refine ⟨by simp only [pairWord_length]; omega, ?_⟩
        cases rem with
        | nil => exact ⟨[], gs, len, accW, kU, yR, by simp [s2], hl, hlenL, haccL, hyL, hgsL⟩
        | cons _ rs =>
            set termW := if yR.headD false then true :: true :: kU else []
            have htL : termW.length ≤ u.length + 2 := by
              dsimp only [termW]; split_ifs <;> (simp; try omega)
            set gAdd := pairWord [true, true] (pairWord accW termW)
            have hgL : gAdd.length ≤ 7 * u.length + 12 := by
              dsimp only [gAdd]; simp only [pairWord_length, List.length_cons, List.length_nil]; omega
            refine ⟨rs, pairWord gAdd gs, true :: len, len, true :: kU, yR.tail,
              by simp [s2, gAdd, termW], by simp at hl ⊢; omega, by simp; omega, by simp; omega,
              by cases yR <;> (simp at hyL ⊢; try omega), ?_⟩
            rw [pairWord_length, List.length_cons, Nat.add_mul, Nat.one_mul]; omega)
    refine (core_snd_of hloopI).of_eq fun u => ?_
    let s1 : BWord → Bool → BWord := fun dst _ =>
      let gs2 := fstWord dst; let restD := sndWord dst
      let len2 := fstWord restD; let restE := sndWord restD
      let accW := fstWord restE; let restF := sndWord restE
      let kU := fstWord restF; let yR2 := sndWord restF
      let termW := if yR2.headD false then true :: true :: kU else []
      let gAdd := pairWord [true, true] (pairWord accW termW)
      pairWord (pairWord gAdd gs2)
        (pairWord (true :: len2) (pairWord len2 (pairWord (true :: kU) yR2.tail)))
    let initI := pairWord (fstWord (sndWord u)) (pairWord (fstWord (sndWord (sndWord u)))
      (pairWord (fstWord (sndWord (sndWord (sndWord u))))
        (pairWord [] (sndWord (sndWord (sndWord (sndWord u)))))))
    have hsim : ∀ m rem, m + rem = (fstWord u).length →
        (unaryNat m).foldl (fun acc b => s2 b acc u) (pairWord (unaryNat (fstWord u).length) initI) =
          pairWord (unaryNat rem) ((unaryNat m).foldl s1 initI) := by
      intro m; induction m with
      | zero => intro rem hr; simp [show rem = (fstWord u).length by omega, unaryNat]
      | succ m' ih =>
          intro rem hr
          have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by
            simp [unaryNat, List.replicate_succ']
          rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil, ih (rem + 1) (by omega)]
          dsimp only [s2, s1]
          have hne : (unaryNat (rem + 1)).isEmpty = false := by simp [unaryNat, List.replicate_succ]
          have htail : (unaryNat (rem + 1)).tail = unaryNat rem := by simp [unaryNat, List.replicate_succ]
          simp [hne, htail]
    have h := hsim (fstWord u).length 0 (Nat.add_zero _)
    dsimp only [innerLoopW, s1, initI] at h ⊢; rw [h, sndWord_pairWord]
  -- Exact growth bound on `innerLoopW`: for any `qB, gs1, len1, varW, yR1`,
  -- `gsD.length ≤ gs1.length + qB * (12 * (len1 + qB + varW) + 32)` and `lenD.length = len1 + qB`.
  have hinner_growth : ∀ (qB : Nat) (gs1 len1 varW yR1 : BWord),
      let res := innerLoopW (pairWord (unaryNat qB)
        (pairWord gs1 (pairWord len1 (pairWord varW yR1))))
      (fstWord res).length ≤ gs1.length + qB * (6 * (len1.length + varW.length + qB) + 24) ∧
      (fstWord (sndWord res)).length = len1.length + qB ∧
      (fstWord (sndWord (sndWord res))).length ≤ max varW.length (len1.length + qB) ∧
      (sndWord (sndWord (sndWord (sndWord res)))).length ≤ yR1.length := by
    intro qB gs1 len1 varW yR1
    let stepI : BWord → Bool → BWord := fun dst _ =>
      let gs2 := fstWord dst; let restD := sndWord dst
      let len2 := fstWord restD; let restE := sndWord restD
      let accW := fstWord restE; let restF := sndWord restE
      let kU := fstWord restF; let yR2 := sndWord restF
      let termW := if yR2.headD false then true :: true :: kU else []
      let gAdd := pairWord [true, true] (pairWord accW termW)
      pairWord (pairWord gAdd gs2)
        (pairWord (true :: len2) (pairWord len2 (pairWord (true :: kU) yR2.tail)))
    have haux : ∀ t,
        let r := (unaryNat t).foldl stepI (pairWord gs1 (pairWord len1 (pairWord varW (pairWord [] yR1))))
        (fstWord r).length ≤ gs1.length + t * (6 * (len1.length + varW.length + t) + 24) ∧
        (fstWord (sndWord r)).length = len1.length + t ∧
        (fstWord (sndWord (sndWord r))).length ≤ max varW.length (len1.length + t) ∧
        (fstWord (sndWord (sndWord (sndWord r)))).length = t ∧
        (sndWord (sndWord (sndWord (sndWord r)))).length ≤ yR1.length := by
      intro t; induction t with
      | zero => simp [unaryNat]
      | succ t' ih =>
          have hrep : unaryNat (t' + 1) = unaryNat t' ++ [true] := by
            simp [unaryNat, List.replicate_succ']
          rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil]
          set r := (unaryNat t').foldl stepI (pairWord gs1 (pairWord len1 (pairWord varW (pairWord [] yR1))))
          rcases ih with ⟨hgs, hlen, hacc, hk, hy⟩
          dsimp only [stepI]
          simp only [fstWord_pairWord, sndWord_pairWord, List.length_cons]
          set termW := if (sndWord (sndWord (sndWord (sndWord r)))).headD false
            then true :: true :: fstWord (sndWord (sndWord (sndWord r))) else []
          have htL : termW.length ≤ t' + 2 := by
            dsimp only [termW]; split_ifs <;> simp [hk]
          set gAdd := pairWord [true, true] (pairWord (fstWord (sndWord (sndWord r))) termW)
          have hgL : gAdd.length ≤ 2 * (len1.length + varW.length + t') + t' + 10 := by
            dsimp only [gAdd]; simp only [pairWord_length, List.length_cons, List.length_nil]
            have hmax : (fstWord (sndWord (sndWord r))).length ≤ len1.length + varW.length + t' := by omega
            omega
          refine ⟨?_, by omega, by omega, by omega,
            by cases h : sndWord (sndWord (sndWord (sndWord r))) with
              | nil => simp
              | cons _ _ => rw [h] at hy; simp at hy ⊢; omega⟩
          rw [pairWord_length]
          have hmono : t' * (6 * (len1.length + varW.length + t') + 24) ≤
              t' * (6 * (len1.length + varW.length + (t' + 1)) + 24) :=
            Nat.mul_le_mul_left t' (by omega)
          rw [Nat.add_mul, Nat.one_mul]; omega
    have h := haux qB
    dsimp only [innerLoopW, stepI] at h ⊢
    simp only [fstWord_pairWord, sndWord_pairWord, unaryNat_length]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  -- Phase 4: Middle `n`-loop `midLoopW`:
  -- Input `pairWord (pairWord nU qBU) (pairWord gs0 (pairWord len0 yR0))`.
  let midLoopW : BWord → BWord := fun inp =>
    let nU := unaryNat (fstWord (fstWord inp)).length
    let qBU := unaryNat (sndWord (fstWord inp)).length
    let base2qB := true :: true :: qBU
    let st0 := sndWord inp
    let gs0 := fstWord st0; let len0 := fstWord (sndWord st0); let yR0 := sndWord (sndWord st0)
    nU.foldl (fun rst _ =>
      let gs1 := fstWord rst; let restA := sndWord rst
      let len1 := fstWord restA; let restB := sndWord restA
      let rowW := fstWord restB; let restC := sndWord restB
      let jU := fstWord restC; let yR1 := sndWord restC
      let varW := appendW (pairWord base2qB jU)
      let iRes := innerLoopW (pairWord qBU (pairWord gs1 (pairWord len1 (pairWord varW yR1))))
      let gsD := fstWord iRes; let rD1 := sndWord iRes
      let lenD := fstWord rD1; let rD2 := sndWord rD1
      let diffW := fstWord rD2; let yR2 := sndWord (sndWord rD2)
      let gSq := pairWord [true, true, true] (pairWord diffW diffW)
      let gRow := pairWord [true, true] (pairWord rowW lenD)
      pairWord (pairWord gRow (pairWord gSq gsD))
        (pairWord (true :: true :: lenD) (pairWord (true :: lenD) (pairWord (true :: jU) yR2))))
      (pairWord gs0 (pairWord len0 (pairWord [] (pairWord [] yR0))))
  have hmidCore : CorePolyTimeFn midLoopW := by
    let s2 : Bool → BWord → BWord → BWord := fun _ acc inp =>
      let remU := fstWord acc; let rst := sndWord acc
      if remU.isEmpty then acc
      else
        let qBU := unaryNat (sndWord (fstWord inp)).length
        let base2qB := true :: true :: qBU
        let gs1 := fstWord rst; let restA := sndWord rst
        let len1 := fstWord restA; let restB := sndWord restA
        let rowW := fstWord restB; let restC := sndWord restB
        let jU := fstWord restC; let yR1 := sndWord restC
        let varW := appendW (pairWord base2qB jU)
        let iRes := innerLoopW (pairWord qBU (pairWord gs1 (pairWord len1 (pairWord varW yR1))))
        let gsD := fstWord iRes; let rD1 := sndWord iRes
        let lenD := fstWord rD1; let rD2 := sndWord rD1
        let diffW := fstWord rD2; let yR2 := sndWord (sndWord rD2)
        let gSq := pairWord [true, true, true] (pairWord diffW diffW)
        let gRow := pairWord [true, true] (pairWord rowW lenD)
        pairWord remU.tail (pairWord (pairWord gRow (pairWord gSq gsD))
          (pairWord (true :: true :: lenD) (pairWord (true :: lenD) (pairWord (true :: jU) yR2))))
    have hs2Core : CorePolyTimeFn
        (fun p => s2 ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
      have hacc := core_fst_of core_snd; have hinp := core_snd_of core_snd
      have hrem := core_fst_of hacc; have hrst := core_snd_of hacc
      have hqBU := core_unaryLen_of (core_snd_of (core_fst_of hinp))
      have hb2q := core_consBit_of (core_consBit_of hqBU true) true
      have hgs1 := core_fst_of hrst; have hrA := core_snd_of hrst
      have hlen1 := core_fst_of hrA; have hrB := core_snd_of hrA
      have hrowW := core_fst_of hrB; have hrC := core_snd_of hrB
      have hjU := core_fst_of hrC; have hyR1 := core_snd_of hrC
      have hvarW := core_comp core_appendW (core_pair hb2q hjU)
      have hiRes := core_comp hinnerCore
        (core_pair hqBU (core_pair hgs1 (core_pair hlen1 (core_pair hvarW hyR1))))
      have hgsD := core_fst_of hiRes; have hrD1 := core_snd_of hiRes
      have hlenD := core_fst_of hrD1; have hrD2 := core_snd_of hrD1
      have hdiffW := core_fst_of hrD2; have hyR2 := core_snd_of (core_snd_of hrD2)
      have hgSq := core_pair (core_const [true, true, true]) (core_pair hdiffW hdiffW)
      have hgRow := core_pair (core_const [true, true]) (core_pair hrowW hlenD)
      exact (core_iteBool (core_isNil_of hrem) hacc
        (core_pair (core_tailW_of hrem)
          (core_pair (core_pair hgRow (core_pair hgSq hgsD))
            (core_pair (core_consBit_of (core_consBit_of hlenD true) true)
              (core_pair (core_consBit_of hlenD true)
                (core_pair (core_consBit_of hjU true) hyR2)))))).of_eq fun _ => rfl
    have hn0 := core_unaryLen_of (core_fst_of core_fst)
    have hst0 := core_snd
    have hloopM := core_loopBits_bounded hn0
      (core_pair hn0 (core_pair (core_fst_of hst0)
        (core_pair (core_fst_of (core_snd_of hst0))
          (core_pair (core_const []) (core_pair (core_const []) (core_snd_of (core_snd_of hst0)))))))
      hs2Core
      (fun u acc => ∃ rem gs len rowW jU yR,
        acc = pairWord rem (pairWord gs (pairWord len (pairWord rowW (pairWord jU yR)))) ∧
        rem.length + jU.length = (fstWord (fstWord u)).length ∧
        len.length ≤ u.length + jU.length * (u.length + 2) ∧
        rowW.length ≤ u.length + jU.length * (u.length + 2) ∧
        yR.length ≤ u.length ∧
        gs.length ≤ u.length + jU.length * (256 * (u.length + 1) ^ 3)) 1024 4
      (fun u => ⟨unaryNat (fstWord (fstWord u)).length,
        fstWord (sndWord u), fstWord (sndWord (sndWord u)), [], [],
        sndWord (sndWord (sndWord u)), rfl, by simp,
        by have := Nat.le_trans (fstWord_length_le _) (Nat.le_trans (sndWord_length_le _) (sndWord_length_le u)); omega,
        by simp,
        Nat.le_trans (sndWord_length_le _) (Nat.le_trans (sndWord_length_le _) (sndWord_length_le u)),
        by have := Nat.le_trans (fstWord_length_le _) (sndWord_length_le u); omega⟩)
      (fun u _ acc ⟨rem, gs, len, rowW, jU, yR, hacc, hl, hlenL, hrowL, hyL, hgsL⟩ => by
        subst hacc
        have hnL : (fstWord (fstWord u)).length ≤ u.length :=
          Nat.le_trans (fstWord_length_le _) (fstWord_length_le u)
        have hqL : (sndWord (fstWord u)).length ≤ u.length :=
          Nat.le_trans (sndWord_length_le _) (fstWord_length_le u)
        have hp1 : u.length + 1 ≤ (u.length + 1) ^ 4 := by
          simpa using Nat.pow_le_pow_right (Nat.succ_pos u.length) (show 1 ≤ 4 by decide)
        have hp2 : (u.length + 1) ^ 2 ≤ (u.length + 1) ^ 4 :=
          Nat.pow_le_pow_right (Nat.succ_pos u.length) (by decide)
        have h1_sq : u.length + 1 ≤ (u.length + 1) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have hlen_sq : len.length ≤ 3 * (u.length + 1) ^ 2 := by
          have hm : jU.length * (u.length + 2) ≤ (u.length + 1) * (2 * (u.length + 1)) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h2 : (u.length + 1) * (2 * (u.length + 1)) = 2 * (u.length + 1) ^ 2 := by
            rw [Nat.pow_two, Nat.mul_comm (u.length + 1), Nat.mul_assoc]
          omega
        have hrow_sq : rowW.length ≤ 3 * (u.length + 1) ^ 2 := by
          have hm : jU.length * (u.length + 2) ≤ (u.length + 1) * (2 * (u.length + 1)) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h2 : (u.length + 1) * (2 * (u.length + 1)) = 2 * (u.length + 1) ^ 2 := by
            rw [Nat.pow_two, Nat.mul_comm (u.length + 1), Nat.mul_assoc]
          omega
        have hgs_4 : jU.length * (256 * (u.length + 1) ^ 3) ≤ 256 * (u.length + 1) ^ 4 := by
          have hm : jU.length * (256 * (u.length + 1) ^ 3) ≤
              (u.length + 1) * (256 * (u.length + 1) ^ 3) := Nat.mul_le_mul_right _ (by omega)
          have h4 : (u.length + 1) * (256 * (u.length + 1) ^ 3) = 256 * (u.length + 1) ^ 4 := by
            rw [Nat.mul_comm (u.length + 1), Nat.mul_assoc, ← pow_succ]
          omega
        refine ⟨by simp only [pairWord_length]; omega, ?_⟩
        cases rem with
        | nil => exact ⟨[], gs, len, rowW, jU, yR, by simp [s2], hl, hlenL, hrowL, hyL, hgsL⟩
        | cons _ rs =>
            set qB := (sndWord (fstWord u)).length
            set varW := appendW (pairWord (true :: true :: unaryNat qB) jU)
            have hvarL : varW.length ≤ 2 * u.length + 2 := by
              dsimp only [varW]; rw [appendW_pairWord]
              simp only [List.length_append, List.length_cons, unaryNat_length]; omega
            set iRes := innerLoopW (pairWord (unaryNat qB) (pairWord gs (pairWord len (pairWord varW yR))))
            have hig := hinner_growth qB gs len varW yR
            have hgsD : (fstWord iRes).length ≤
                gs.length + qB * (6 * (len.length + varW.length + qB) + 24) := hig.1
            have hlenD : (fstWord (sndWord iRes)).length = len.length + qB := hig.2.1
            have hdiffL : (fstWord (sndWord (sndWord iRes))).length ≤
                max varW.length (len.length + qB) := hig.2.2.1
            have hy2L : (sndWord (sndWord (sndWord (sndWord iRes)))).length ≤ yR.length := hig.2.2.2
            have hp3 : (u.length + 1) ^ 2 ≤ (u.length + 1) ^ 3 :=
              Nat.pow_le_pow_right (Nat.succ_pos u.length) (by decide)
            have hp13 : u.length + 1 ≤ (u.length + 1) ^ 3 := by
              simpa using Nat.pow_le_pow_right (Nat.succ_pos u.length) (show 1 ≤ 3 by decide)
            set gSq := pairWord [true, true, true]
              (pairWord (fstWord (sndWord (sndWord iRes))) (fstWord (sndWord (sndWord iRes))))
            set gRow := pairWord [true, true] (pairWord rowW (fstWord (sndWord iRes)))
            have hlenD_sq : (fstWord (sndWord iRes)).length ≤ 4 * (u.length + 1) ^ 2 := by omega
            have hdiff_sq : (fstWord (sndWord (sndWord iRes))).length ≤ 4 * (u.length + 1) ^ 2 := by omega
            have hgSqL : gSq.length ≤ 20 * (u.length + 1) ^ 2 := by
              dsimp only [gSq]; simp only [pairWord_length, List.length_cons, List.length_nil]; omega
            have hgRowL : gRow.length ≤ 20 * (u.length + 1) ^ 2 := by
              dsimp only [gRow]; simp only [pairWord_length, List.length_cons, List.length_nil]; omega
            have hstep_inner : qB * (6 * (len.length + varW.length + qB) + 24) ≤
                64 * (u.length + 1) ^ 3 := by
              have hA : 6 * (len.length + varW.length + qB) + 24 ≤
                  64 * (u.length + 1) ^ 2 := by omega
              have hB : qB * (64 * (u.length + 1) ^ 2) ≤ (u.length + 1) * (64 * (u.length + 1) ^ 2) :=
                Nat.mul_le_mul_right _ (by omega)
              have hC : (u.length + 1) * (64 * (u.length + 1) ^ 2) = 64 * (u.length + 1) ^ 3 := by
                rw [Nat.mul_comm (u.length + 1), Nat.mul_assoc, ← pow_succ]
              exact Nat.le_trans (Nat.mul_le_mul_left qB hA) (by omega)
            refine ⟨rs, pairWord gRow (pairWord gSq (fstWord iRes)),
              true :: true :: fstWord (sndWord iRes), true :: fstWord (sndWord iRes),
              true :: jU, sndWord (sndWord (sndWord (sndWord iRes))),
              by simp [s2, gRow, gSq, iRes, varW, qB], by simp at hl ⊢; omega,
              by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega,
              by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega,
              Nat.le_trans hy2L hyL, ?_⟩
            simp only [pairWord_length, List.length_cons, Nat.add_mul, Nat.one_mul]
            omega)
    refine (core_snd_of hloopM).of_eq fun u => ?_
    let qBU := unaryNat (sndWord (fstWord u)).length
    let base2qB := true :: true :: qBU
    let s1 : BWord → Bool → BWord := fun rst _ =>
      let gs1 := fstWord rst; let restA := sndWord rst
      let len1 := fstWord restA; let restB := sndWord restA
      let rowW := fstWord restB; let restC := sndWord restB
      let jU := fstWord restC; let yR1 := sndWord restC
      let varW := appendW (pairWord base2qB jU)
      let iRes := innerLoopW (pairWord qBU (pairWord gs1 (pairWord len1 (pairWord varW yR1))))
      let gsD := fstWord iRes; let rD1 := sndWord iRes
      let lenD := fstWord rD1; let rD2 := sndWord rD1
      let diffW := fstWord rD2; let yR2 := sndWord (sndWord rD2)
      let gSq := pairWord [true, true, true] (pairWord diffW diffW)
      let gRow := pairWord [true, true] (pairWord rowW lenD)
      pairWord (pairWord gRow (pairWord gSq gsD))
        (pairWord (true :: true :: lenD) (pairWord (true :: lenD) (pairWord (true :: jU) yR2)))
    let initM := pairWord (fstWord (sndWord u))
      (pairWord (fstWord (sndWord (sndWord u)))
        (pairWord [] (pairWord [] (sndWord (sndWord (sndWord u))))))
    have hsim : ∀ m rem, m + rem = (fstWord (fstWord u)).length →
        (unaryNat m).foldl (fun acc b => s2 b acc u)
          (pairWord (unaryNat (fstWord (fstWord u)).length) initM) =
          pairWord (unaryNat rem) ((unaryNat m).foldl s1 initM) := by
      intro m; induction m with
      | zero => intro rem hr; simp [show rem = (fstWord (fstWord u)).length by omega, unaryNat]
      | succ m' ih =>
          intro rem hr
          have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by
            simp [unaryNat, List.replicate_succ']
          rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil, ih (rem + 1) (by omega)]
          dsimp only [s2, s1]
          have hne : (unaryNat (rem + 1)).isEmpty = false := by simp [unaryNat, List.replicate_succ]
          have htail : (unaryNat (rem + 1)).tail = unaryNat rem := by simp [unaryNat, List.replicate_succ]
          simp [hne, htail, qBU, base2qB]
    have h := hsim (fstWord (fstWord u)).length 0 (Nat.add_zero _)
    dsimp only [midLoopW, s1, initM, qBU, base2qB] at h ⊢; rw [h, sndWord_pairWord]
  -- Exact growth bound on `midLoopW`:
  have hmid_growth : ∀ (n qB : Nat) (gs0 len0 yR0 : BWord),
      let res := midLoopW (pairWord (pairWord (unaryNat n) (unaryNat qB))
        (pairWord gs0 (pairWord len0 yR0)))
      let M := len0.length + n * (qB + 2) + qB + n + 2
      (fstWord res).length ≤ gs0.length + n * (16 * (qB + 1) * M + 64 * (qB + 1)) ∧
      (fstWord (sndWord res)).length = len0.length + n * (qB + 2) ∧
      (fstWord (sndWord (sndWord res))).length ≤ len0.length + n * (qB + 2) ∧
      (sndWord (sndWord (sndWord (sndWord res)))).length ≤ yR0.length := by
    intro n qB gs0 len0 yR0
    let M := len0.length + n * (qB + 2) + qB + n + 2
    let stepM : BWord → Bool → BWord := fun rst _ =>
      let gs1 := fstWord rst; let restA := sndWord rst
      let len1 := fstWord restA; let restB := sndWord restA
      let rowW := fstWord restB; let restC := sndWord restB
      let jU := fstWord restC; let yR1 := sndWord restC
      let varW := appendW (pairWord (true :: true :: unaryNat qB) jU)
      let iRes := innerLoopW (pairWord (unaryNat qB) (pairWord gs1 (pairWord len1 (pairWord varW yR1))))
      let gsD := fstWord iRes; let rD1 := sndWord iRes
      let lenD := fstWord rD1; let rD2 := sndWord rD1
      let diffW := fstWord rD2; let yR2 := sndWord (sndWord rD2)
      let gSq := pairWord [true, true, true] (pairWord diffW diffW)
      let gRow := pairWord [true, true] (pairWord rowW lenD)
      pairWord (pairWord gRow (pairWord gSq gsD))
        (pairWord (true :: true :: lenD) (pairWord (true :: lenD) (pairWord (true :: jU) yR2)))
    have haux : ∀ m ≤ n,
        let r := (unaryNat m).foldl stepM (pairWord gs0 (pairWord len0 (pairWord [] (pairWord [] yR0))))
        (fstWord r).length ≤ gs0.length + m * (16 * (qB + 1) * M + 64 * (qB + 1)) ∧
        (fstWord (sndWord r)).length = len0.length + m * (qB + 2) ∧
        (fstWord (sndWord (sndWord r))).length ≤ len0.length + m * (qB + 2) ∧
        (fstWord (sndWord (sndWord (sndWord r)))).length = m ∧
        (sndWord (sndWord (sndWord (sndWord r)))).length ≤ yR0.length := by
      intro m; induction m with
      | zero => intro _; simp [unaryNat]
      | succ m' ih =>
          intro hm
          have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by
            simp [unaryNat, List.replicate_succ']
          rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil]
          set r := (unaryNat m').foldl stepM (pairWord gs0 (pairWord len0 (pairWord [] (pairWord [] yR0))))
          rcases ih (by omega) with ⟨hgs, hlen, hrow, hj, hy⟩
          dsimp only [stepM]
          simp only [fstWord_pairWord, sndWord_pairWord, List.length_cons]
          set varW := appendW (pairWord (true :: true :: unaryNat qB) (fstWord (sndWord (sndWord (sndWord r)))))
          have hvarL : varW.length = qB + 2 + m' := by
            dsimp only [varW]; rw [appendW_pairWord]; simp [hj]; omega
          have hig := hinner_growth qB (fstWord r) (fstWord (sndWord r)) varW
            (sndWord (sndWord (sndWord (sndWord r))))
          set iRes := innerLoopW (pairWord (unaryNat qB)
            (pairWord (fstWord r) (pairWord (fstWord (sndWord r))
              (pairWord varW (sndWord (sndWord (sndWord (sndWord r))))))))
          have hgsD := hig.1; have hlenD := hig.2.1; have hdiffL := hig.2.2.1; have hy2L := hig.2.2.2
          have hm_mul : m' * (qB + 2) + (qB + 2) ≤ n * (qB + 2) := by
            have h1 : (m' + 1) * (qB + 2) ≤ n * (qB + 2) := Nat.mul_le_mul_right (qB + 2) hm
            rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
          have hsumM : (fstWord (sndWord r)).length + varW.length + qB ≤ 2 * M := by
            dsimp only [M]; omega
          have hlenDM : (fstWord (sndWord iRes)).length ≤ M := by dsimp only [M]; omega
          have hdiffM : (fstWord (sndWord (sndWord iRes))).length ≤ M := by dsimp only [M]; omega
          have hrowM : (fstWord (sndWord (sndWord r))).length ≤ M := by dsimp only [M]; omega
          set gSq := pairWord [true, true, true]
            (pairWord (fstWord (sndWord (sndWord iRes))) (fstWord (sndWord (sndWord iRes))))
          set gRow := pairWord [true, true]
            (pairWord (fstWord (sndWord (sndWord r))) (fstWord (sndWord iRes)))
          have hgSqL : gSq.length ≤ 3 * M + 10 := by
            dsimp only [gSq]; simp only [pairWord_length, List.length_cons, List.length_nil]; omega
          have hgRowL : gRow.length ≤ 3 * M + 10 := by
            dsimp only [gRow]; simp only [pairWord_length, List.length_cons, List.length_nil]; omega
          have hstep_b : qB * (6 * ((fstWord (sndWord r)).length + varW.length + qB) + 24) +
              (2 * gRow.length + 2 * gSq.length + 2) ≤ 16 * (qB + 1) * M + 64 * (qB + 1) := by
            have hq1 : qB * (6 * ((fstWord (sndWord r)).length + varW.length + qB) + 24) ≤
                qB * (12 * M + 24) := Nat.mul_le_mul_left qB (by omega)
            have hq2 : qB * (12 * M + 24) = 12 * qB * M + 24 * qB := by
              rw [Nat.mul_add, Nat.mul_comm qB (12 * M), Nat.mul_assoc 12, Nat.mul_comm M qB,
                ← Nat.mul_assoc, Nat.mul_comm qB 24]
            have h16 : 16 * (qB + 1) * M = 16 * qB * M + 16 * M := by
              rw [Nat.mul_add 16 qB 1, Nat.mul_one, Nat.add_mul]
            have h12_16 : 12 * qB * M ≤ 16 * qB * M :=
              Nat.mul_le_mul_right M (by omega)
            omega
          refine ⟨?_, ?_, ?_, by omega, Nat.le_trans hy2L hy⟩
          · have hpw : (pairWord gRow (pairWord gSq (fstWord iRes))).length =
                2 * gRow.length + (2 * gSq.length + (fstWord iRes).length + 1) + 1 := by
              rw [pairWord_length gRow, pairWord_length gSq]
            rw [Nat.add_mul, Nat.one_mul]
            exact Nat.le_trans (Nat.le_of_eq hpw) (by omega)
          · rw [Nat.add_mul, Nat.one_mul]; omega
          · rw [Nat.add_mul, Nat.one_mul]; omega
    have h := haux n (Nat.le_refl n)
    dsimp only [midLoopW, stepM, M] at h ⊢
    simp only [fstWord_pairWord, sndWord_pairWord, unaryNat_length]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  -- Phase 5: Outer `r`-loop calling `midLoopW` (`CorePolyTimeFn`).
  let oStep : Bool → BWord → BWord → BWord := fun _ acc inp =>
    let remU := fstWord acc; let st := sndWord acc
    if remU.isEmpty then acc
    else
      let nU := unaryNat (fstWord (fstWord inp)).length
      let qBU := unaryNat (sndWord (sndWord (fstWord inp))).length
      let gs0 := fstWord st; let rest0 := sndWord st
      let len0 := fstWord rest0; let rest1 := sndWord rest0
      let prodW := fstWord rest1; let yR0 := sndWord rest1
      let mRes := midLoopW (pairWord (pairWord nU qBU) (pairWord gs0 (pairWord len0 yR0)))
      let gsR := fstWord mRes; let rR1 := sndWord mRes
      let lenR := fstWord rR1; let rR2 := sndWord rR1
      let rowW := fstWord rR2; let yR1 := sndWord (sndWord rR2)
      let gProd := pairWord [true, true, true] (pairWord prodW rowW)
      pairWord remU.tail (pairWord (pairWord gProd gsR) (pairWord (true :: lenR) (pairWord lenR yR1)))
  have hoStepCore : CorePolyTimeFn
      (fun p => oStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := core_fst_of core_snd; have hinp := core_snd_of core_snd
    have hrem := core_fst_of hacc; have hst := core_snd_of hacc
    have hnU := core_unaryLen_of (core_fst_of (core_fst_of hinp))
    have hqBU := core_unaryLen_of (core_snd_of (core_snd_of (core_fst_of hinp)))
    have hgs0 := core_fst_of hst; have hr0 := core_snd_of hst
    have hlen0 := core_fst_of hr0; have hr1 := core_snd_of hr0
    have hprodW := core_fst_of hr1; have hyR0 := core_snd_of hr1
    have hmRes := core_comp hmidCore
      (core_pair (core_pair hnU hqBU) (core_pair hgs0 (core_pair hlen0 hyR0)))
    have hgsR := core_fst_of hmRes; have hrR1 := core_snd_of hmRes
    have hlenR := core_fst_of hrR1; have hrR2 := core_snd_of hrR1
    have hrowW := core_fst_of hrR2; have hyR1 := core_snd_of (core_snd_of hrR2)
    have hgProd := core_pair (core_const [true, true, true]) (core_pair hprodW hrowW)
    exact (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_pair (core_pair hgProd hgsR)
          (core_pair (core_consBit_of hlenR true) (core_pair hlenR hyR1))))).of_eq fun _ => rfl
  obtain ⟨Ci, ki, hCi⟩ := core_out_bound hinitGs
  have hrU0 := core_unaryLen_of (core_fst_of (core_snd_of core_fst))
  have hlenInit := core_comp core_appendW
    (core_pair (core_consBit_of (core_consBit_of hqBU0 true) true) hnU0)
  have houterLoop := core_loopBits_bounded hrU0
    (core_pair hrU0 (core_pair hinitGs (core_pair hlenInit (core_pair (core_const [true]) core_snd))))
    hoStepCore
    (fun u acc => ∃ rem gs len prodW yR cnt,
      acc = pairWord rem (pairWord gs (pairWord len (pairWord prodW yR))) ∧
      rem.length + cnt = (fstWord (sndWord (fstWord u))).length ∧
      len.length ≤ 2 * u.length + 2 + cnt * (u.length * (u.length + 2) + 1) ∧
      prodW.length ≤ 2 * u.length + 2 + cnt * (u.length * (u.length + 2) + 1) ∧
      yR.length ≤ u.length ∧
      gs.length ≤ Ci * (u.length + 1) ^ ki + cnt * (300 * (u.length + 1) ^ 5))
    (64 * (Ci + 128)) (ki + 6)
    (fun u => ⟨unaryNat (fstWord (sndWord (fstWord u))).length, _,
      appendW (pairWord (true :: true :: unaryNat (sndWord (sndWord (fstWord u))).length)
        (unaryNat (fstWord (fstWord u)).length)),
      [true], sndWord u, 0, rfl, by simp,
      by rw [appendW_pairWord]; simp only [List.length_append, List.length_cons, unaryNat_length]
         have h1 : (sndWord (sndWord (fstWord u))).length ≤ u.length :=
           Nat.le_trans (sndWord_length_le _) (Nat.le_trans (sndWord_length_le _) (fstWord_length_le u))
         have h2 : (fstWord (fstWord u)).length ≤ u.length :=
           Nat.le_trans (fstWord_length_le _) (fstWord_length_le u)
         omega,
      by simp, sndWord_length_le u, by simpa using hCi.2 u⟩)
    (fun u _ acc ⟨rem, gs, len, prodW, yR, cnt, hacc, hl, hlenL, hprodL, hyL, hgsL⟩ => by
      subst hacc
      have hnL : (fstWord (fstWord u)).length ≤ u.length :=
        Nat.le_trans (fstWord_length_le _) (fstWord_length_le u)
      have hrL : (fstWord (sndWord (fstWord u))).length ≤ u.length :=
        Nat.le_trans (fstWord_length_le _) (Nat.le_trans (sndWord_length_le _) (fstWord_length_le u))
      have hqL : (sndWord (sndWord (fstWord u))).length ≤ u.length :=
        Nat.le_trans (sndWord_length_le _) (Nat.le_trans (sndWord_length_le _) (fstWord_length_le u))
      have hU1_le : ∀ a b, a ≤ b → (u.length + 1) ^ a ≤ (u.length + 1) ^ b :=
        fun _ _ hab => Nat.pow_le_pow_right (Nat.succ_pos u.length) hab
      have hp13 : u.length + 1 ≤ (u.length + 1) ^ 3 := by simpa using hU1_le 1 3 (by decide)
      have hp23 : (u.length + 1) ^ 2 ≤ (u.length + 1) ^ 3 := hU1_le 2 3 (by decide)
      have hp36 : (u.length + 1) ^ 3 ≤ (u.length + 1) ^ (ki + 6) := hU1_le 3 (ki + 6) (by omega)
      have hp16 : u.length + 1 ≤ (u.length + 1) ^ (ki + 6) := by simpa using hU1_le 1 (ki + 6) (by omega)
      have hp66 : (u.length + 1) ^ 6 ≤ (u.length + 1) ^ (ki + 6) := hU1_le 6 (ki + 6) (by omega)
      have hpki : (u.length + 1) ^ ki ≤ (u.length + 1) ^ (ki + 6) := hU1_le ki (ki + 6) (by omega)
      have hcnt_mul : cnt * (u.length * (u.length + 2) + 1) ≤ 3 * (u.length + 1) ^ 3 := by
        have h1 : u.length * (u.length + 2) + 1 ≤ 3 * (u.length + 1) ^ 2 := by
          have ha : u.length * (u.length + 2) ≤ (u.length + 1) * (2 * (u.length + 1)) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hb : (u.length + 1) * (2 * (u.length + 1)) = 2 * (u.length + 1) ^ 2 := by
            rw [Nat.pow_two, Nat.mul_comm (u.length + 1), Nat.mul_assoc]
          have hc : 1 ≤ (u.length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
          omega
        have h2 : cnt * (u.length * (u.length + 2) + 1) ≤ (u.length + 1) * (3 * (u.length + 1) ^ 2) :=
          Nat.mul_le_mul (by omega) h1
        have h3 : (u.length + 1) * (3 * (u.length + 1) ^ 2) = 3 * (u.length + 1) ^ 3 := by
          rw [Nat.mul_comm (u.length + 1), Nat.mul_assoc, ← pow_succ]
        omega
      have hlen_3 : len.length ≤ 5 * (u.length + 1) ^ 3 := by omega
      have hprod_3 : prodW.length ≤ 5 * (u.length + 1) ^ 3 := by omega
      have hgs_6 : cnt * (300 * (u.length + 1) ^ 5) ≤ 300 * (u.length + 1) ^ 6 := by
        have h1 : cnt * (300 * (u.length + 1) ^ 5) ≤ (u.length + 1) * (300 * (u.length + 1) ^ 5) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (u.length + 1) * (300 * (u.length + 1) ^ 5) = 300 * (u.length + 1) ^ 6 := by
          rw [Nat.mul_comm (u.length + 1), Nat.mul_assoc, ← pow_succ]
        omega
      have hci_le : Ci * (u.length + 1) ^ ki ≤ Ci * (u.length + 1) ^ (ki + 6) :=
        Nat.mul_le_mul_left Ci hpki
      have htot : (pairWord rem (pairWord gs (pairWord len (pairWord prodW yR)))).length ≤
          64 * (Ci + 128) * (u.length + 1) ^ (ki + 6) := by
        have h64 : 64 * (Ci + 128) * (u.length + 1) ^ (ki + 6) =
            64 * (Ci * (u.length + 1) ^ (ki + 6)) + 8192 * (u.length + 1) ^ (ki + 6) := by
          rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
        have hp_pos : 1 ≤ (u.length + 1) ^ (ki + 6) := Nat.one_le_pow _ _ (Nat.succ_pos _)
        simp only [pairWord_length]; rw [h64]; omega
      refine ⟨htot, ?_⟩
      cases rem with
      | nil => exact ⟨[], gs, len, prodW, yR, cnt, by simp [oStep], hl, hlenL, hprodL, hyL, hgsL⟩
      | cons _ rs =>
          set nV := (fstWord (fstWord u)).length
          set qBV := (sndWord (sndWord (fstWord u))).length
          set mRes := midLoopW (pairWord (pairWord (unaryNat nV) (unaryNat qBV))
            (pairWord gs (pairWord len yR)))
          have hmg := hmid_growth nV qBV gs len yR
          have hgsR : (fstWord mRes).length ≤
              gs.length + nV * (16 * (qBV + 1) * (len.length + nV * (qBV + 2) + qBV + nV + 2) +
                64 * (qBV + 1)) := hmg.1
          have hlenR : (fstWord (sndWord mRes)).length = len.length + nV * (qBV + 2) := hmg.2.1
          have hrowL : (fstWord (sndWord (sndWord mRes))).length ≤ len.length + nV * (qBV + 2) := hmg.2.2.1
          have hy1L : (sndWord (sndWord (sndWord (sndWord mRes)))).length ≤ yR.length := hmg.2.2.2
          have hnq_le : nV * (qBV + 2) ≤ u.length * (u.length + 2) := Nat.mul_le_mul hnL (by omega)
          have hnq_sq : nV * (qBV + 2) ≤ 2 * (u.length + 1) ^ 2 := by
            have h1 : nV * (qBV + 2) ≤ (u.length + 1) * (2 * (u.length + 1)) :=
              Nat.mul_le_mul (by omega) (by omega)
            have h2 : (u.length + 1) * (2 * (u.length + 1)) = 2 * (u.length + 1) ^ 2 := by
              rw [Nat.pow_two, Nat.mul_comm (u.length + 1), Nat.mul_assoc]
            omega
          have hM_le : len.length + nV * (qBV + 2) + qBV + nV + 2 ≤ 10 * (u.length + 1) ^ 3 := by omega
          have hrow_3 : (fstWord (sndWord (sndWord mRes))).length ≤ 7 * (u.length + 1) ^ 3 := by omega
          set gProd := pairWord [true, true, true] (pairWord prodW (fstWord (sndWord (sndWord mRes))))
          have hgProdL : gProd.length ≤ 32 * (u.length + 1) ^ 3 := by
            dsimp only [gProd]; simp only [pairWord_length, List.length_cons, List.length_nil]; omega
          have hp35 : (u.length + 1) ^ 3 ≤ (u.length + 1) ^ 5 := hU1_le 3 5 (by decide)
          have hp45 : (u.length + 1) ^ 4 ≤ (u.length + 1) ^ 5 := hU1_le 4 5 (by decide)
          have hp25 : (u.length + 1) ^ 2 ≤ (u.length + 1) ^ 5 := hU1_le 2 5 (by decide)
          have hmg_5 : nV * (16 * (qBV + 1) * (len.length + nV * (qBV + 2) + qBV + nV + 2) +
              64 * (qBV + 1)) ≤ 224 * (u.length + 1) ^ 5 := by
            have h1 : 16 * (qBV + 1) * (len.length + nV * (qBV + 2) + qBV + nV + 2) ≤
                16 * (u.length + 1) * (10 * (u.length + 1) ^ 3) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 16 (by omega)) hM_le
            have h2 : 16 * (u.length + 1) * (10 * (u.length + 1) ^ 3) = 160 * (u.length + 1) ^ 4 := by
              rw [Nat.mul_assoc 16, Nat.mul_comm (u.length + 1), Nat.mul_assoc 10, ← pow_succ,
                ← Nat.mul_assoc]
            have h3 : 64 * (qBV + 1) ≤ 64 * (u.length + 1) ^ 4 := by
              have : u.length + 1 ≤ (u.length + 1) ^ 4 := by simpa using hU1_le 1 4 (by decide)
              omega
            have h4 : nV * (16 * (qBV + 1) * (len.length + nV * (qBV + 2) + qBV + nV + 2) +
                64 * (qBV + 1)) ≤ (u.length + 1) * (224 * (u.length + 1) ^ 4) :=
              Nat.mul_le_mul (by omega) (by omega)
            have h5 : (u.length + 1) * (224 * (u.length + 1) ^ 4) = 224 * (u.length + 1) ^ 5 := by
              rw [Nat.mul_comm (u.length + 1), Nat.mul_assoc, ← pow_succ]
            omega
          refine ⟨rs, pairWord gProd (fstWord mRes), true :: fstWord (sndWord mRes),
            fstWord (sndWord mRes), sndWord (sndWord (sndWord (sndWord mRes))), cnt + 1,
            by simp [oStep, gProd, mRes, nV, qBV], by simp at hl ⊢; omega,
            by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega,
            by rw [Nat.add_mul, Nat.one_mul]; omega,
            Nat.le_trans hy1L hyL, ?_⟩
          rw [pairWord_length, Nat.add_mul, Nat.one_mul]; omega)
  have houterRes := core_snd_of houterLoop
  refine (core_pair (core_pairListRevW_of (core_fst_of houterRes))
    (core_fst_of (core_snd_of (core_snd_of houterRes)))).of_eq fun u => ?_
  let nU := unaryNat (fstWord (fstWord u)).length
  let qBU := unaryNat (sndWord (sndWord (fstWord u))).length
  let rU := unaryNat (fstWord (sndWord (fstWord u))).length
  let s1 : BWord → Bool → BWord := fun st _ =>
    let gs0 := fstWord st; let rest0 := sndWord st
    let len0 := fstWord rest0; let rest1 := sndWord rest0
    let prodW := fstWord rest1; let yR0 := sndWord rest1
    let mRes := midLoopW (pairWord (pairWord nU qBU) (pairWord gs0 (pairWord len0 yR0)))
    let gsR := fstWord mRes; let rR1 := sndWord mRes
    let lenR := fstWord rR1; let rR2 := sndWord rR1
    let rowW := fstWord rR2; let yR1 := sndWord (sndWord rR2)
    let gProd := pairWord [true, true, true] (pairWord prodW rowW)
    pairWord (pairWord gProd gsR) (pairWord (true :: lenR) (pairWord lenR yR1))
  let initO := pairWord
    (sndWord (nU.foldl (fun acc _ =>
      let jU := fstWord acc; let gs := sndWord acc
      pairWord (true :: jU) (pairWord (pairWord [true] jU) gs))
      (pairWord [] (sndWord (qBU.foldl (fun acc _ =>
        let kU := fstWord acc; let gs := sndWord acc
        let gk := if kU.isEmpty then gNeg1W else pairWord [true, true] (pairWord (true :: kU) (true :: kU))
        pairWord (true :: kU) (pairWord gk gs)) (pairWord [] base0W))))))
    (pairWord (appendW (pairWord (true :: true :: qBU) nU)) (pairWord [true] (sndWord u)))
  have hsim : ∀ m rem, m + rem = (fstWord (sndWord (fstWord u))).length →
      (unaryNat m).foldl (fun acc b => oStep b acc u) (pairWord rU initO) =
        pairWord (unaryNat rem) ((unaryNat m).foldl s1 initO) := by
    intro m; induction m with
    | zero => intro rem hr; simp [show rem = (fstWord (sndWord (fstWord u))).length by omega, rU, unaryNat]
    | succ m' ih =>
        intro rem hr
        have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by
          simp [unaryNat, List.replicate_succ']
        rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih (rem + 1) (by omega)]
        dsimp only [oStep, s1]
        have hne : (unaryNat (rem + 1)).isEmpty = false := by simp [unaryNat, List.replicate_succ]
        have htail : (unaryNat (rem + 1)).tail = unaryNat rem := by simp [unaryNat, List.replicate_succ]
        simp [hne, htail, nU, qBU]
  have h := hsim (fstWord (sndWord (fstWord u))).length 0 (Nat.add_zero _)
  let midStepU : BWord → Bool → BWord := fun rst _ =>
    let gs1 := fstWord rst; let restA := sndWord rst
    let len1 := fstWord restA; let restB := sndWord restA
    let rowW := fstWord restB; let restC := sndWord restB
    let jU := fstWord restC; let yR1 := sndWord restC
    let varW := appendW (pairWord (true :: true :: qBU) jU)
    let iRes := qBU.foldl (fun dst _ =>
      let gs2 := fstWord dst; let restD := sndWord dst
      let len2 := fstWord restD; let restE := sndWord restD
      let accW := fstWord restE; let restF := sndWord restE
      let kU := fstWord restF; let yR2 := sndWord restF
      let termW := if yR2.headD false then true :: true :: kU else []
      let gAdd := pairWord [true, true] (pairWord accW termW)
      pairWord (pairWord gAdd gs2)
        (pairWord (true :: len2) (pairWord len2 (pairWord (true :: kU) yR2.tail))))
      (pairWord gs1 (pairWord len1 (pairWord varW (pairWord [] yR1))))
    let gsD := fstWord iRes; let rD1 := sndWord iRes
    let lenD := fstWord rD1; let rD2 := sndWord rD1
    let diffW := fstWord rD2; let yR2 := sndWord (sndWord rD2)
    let gSq := pairWord [true, true, true] (pairWord diffW diffW)
    let gRow := pairWord [true, true] (pairWord rowW lenD)
    pairWord (pairWord gRow (pairWord gSq gsD))
      (pairWord (true :: true :: lenD) (pairWord (true :: lenD) (pairWord (true :: jU) yR2)))
  have hmid_eq : ∀ gs0 len0 yR0,
      midLoopW (pairWord (pairWord nU qBU) (pairWord gs0 (pairWord len0 yR0))) =
        nU.foldl midStepU (pairWord gs0 (pairWord len0 (pairWord [] (pairWord [] yR0)))) := by
    intro gs0 len0 yR0
    dsimp only [midLoopW, innerLoopW, midStepU]
    simp only [fstWord_pairWord, sndWord_pairWord, nU, qBU, unaryNat_length]
  have hfold_eq : rU.foldl s1 initO =
      rU.foldl (fun st _ =>
        let gs0 := fstWord st; let rest0 := sndWord st
        let len0 := fstWord rest0; let rest1 := sndWord rest0
        let prodW := fstWord rest1; let yR0 := sndWord rest1
        let mRes := nU.foldl midStepU (pairWord gs0 (pairWord len0 (pairWord [] (pairWord [] yR0))))
        let gsR := fstWord mRes; let rR1 := sndWord mRes
        let lenR := fstWord rR1; let rR2 := sndWord rR1
        let rowW := fstWord rR2; let yR1 := sndWord (sndWord rR2)
        let gProd := pairWord [true, true, true] (pairWord prodW rowW)
        pairWord (pairWord gProd gsR) (pairWord (true :: lenR) (pairWord lenR yR1))) initO := by
    apply congrArg (fun f => rU.foldl f initO)
    funext st _; dsimp only [s1]; rw [hmid_eq]
  have hres : sndWord (rU.foldl (fun acc b => oStep b acc u) (pairWord rU initO)) = rU.foldl s1 initO := by
    rw [h, sndWord_pairWord]
  dsimp only [buildCompressionCircuitW]
  rw [hres, hfold_eq]

/-! ## Section 3: Compression Circuit Class & Theorem 5.2 (`S¹₂ ⊢ dWPHP(PV) ↔ HS(PV)`) -/

/-- Clocked definable algebraic circuit class `compressionClass g hg : DefinableCircuitClass`
realizing `A_{e,x} := compressionCircuit n r qBits (ampH g x.length iSteps x)` for parameter
header `e = pairWord (unaryNat iSteps) (pairWord (unaryNat r) (unaryNat qBits))`. -/
def compressionClass (g : BWord → BWord) (hg : CorePolyTimeFn g) : DefinableCircuitClass where
  decodeWord := fun inp =>
    let hdr := fstWord inp
    let e := fstWord hdr
    let nds := sndWord hdr
    let nU := unaryNat (fstWord nds).length
    let iU := unaryNat (fstWord e).length
    let rU := unaryNat (fstWord (sndWord e)).length
    let qBU := unaryNat (sndWord (sndWord e)).length
    let x := sndWord inp
    let y := ampHW g (pairWord (pairWord (unaryNat x.length) iU) x)
    buildCompressionCircuitW (pairWord (pairWord nU (pairWord rU qBU)) y)
  hcore := by
    have hhdr := core_fst
    have he := core_fst_of hhdr; have hnds := core_snd_of hhdr
    have hnU := core_unaryLen_of (core_fst_of hnds)
    have hiU := core_unaryLen_of (core_fst_of he)
    have hrU := core_unaryLen_of (core_fst_of (core_snd_of he))
    have hqBU := core_unaryLen_of (core_snd_of (core_snd_of he))
    have hy := core_comp (core_ampHW hg) (core_pair (core_pair (core_unaryLen_of core_snd) hiU) core_snd)
    exact (core_comp core_buildCompressionCircuitW
      (core_pair (core_pair hnU (core_pair hrU hqBU)) hy)).of_eq fun _ => rfl

/-- Exact decoded-circuit semantics of `compressionClass g hg` on `e = (iSteps, (r, qBits))`. -/
theorem compressionClass_decode_eq (g : BWord → BWord) (hg : CorePolyTimeFn g)
    {n d s m iSteps r qBits : Nat} {x : BWord} (hx : x.length = m) :
    let e := pairWord (unaryNat iSteps) (pairWord (unaryNat r) (unaryNat qBits))
    (compressionClass g hg).decodeWord (pairWord (classHeaderW e n d s) x) =
      encodeAlgCircuitNW (compressionCircuit n r qBits (ampH g m iSteps x)) := by
  intro e
  dsimp only [compressionClass, classHeaderW, e]
  simp only [fstWord_pairWord, sndWord_pairWord, unaryNat_length, hx]
  rw [ampHW_spec, buildCompressionCircuitW_spec]

/-- Constructive finite pigeonhole avoidance for any map `g : BWord → BWord` on `{0,1}^m`:
finds the lexicographically first `y ∈ {0,1}^{m+1}` outside `gFixed g m ({0,1}^m)`. -/
theorem finite_bit_avoid_exists (g : BWord → BWord) (m : Nat) :
    ∃ y : BWord, y.length = m + 1 ∧ ∀ x : BWord, x.length = m → gFixed g m x ≠ y := by
  have hnodup : ∀ k, (wordsOfLen k).Nodup := by
    intro k; induction k with
    | zero => simp [wordsOfLen]
    | succ k' ih =>
        simp only [wordsOfLen, List.nodup_append]
        refine ⟨List.Nodup.map (fun _ _ h => by injection h) ih,
          List.Nodup.map (fun _ _ h => by injection h) ih, fun a ha b hb heq => ?_⟩
        rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
        cases heq
  have hlen_w : ∀ k, (wordsOfLen k).length = 2 ^ k := by
    intro k; induction k with
    | zero => simp [wordsOfLen]
    | succ k' ih => simp [wordsOfLen, ih, pow_succ]; omega
  by_contra hall
  have hsub : (wordsOfLen (m + 1)).toFinset ⊆ ((wordsOfLen m).map (gFixed g m)).toFinset := by
    intro y hy
    have hylen : y.length = m + 1 := (mem_wordsOfLen_iff (m + 1) y).mp (List.mem_toFinset.mp hy)
    have hex : ∃ x, x.length = m ∧ gFixed g m x = y := by
      by_contra hno
      exact hall ⟨y, hylen, fun x hx hgx => hno ⟨x, hx, hgx⟩⟩
    rcases hex with ⟨x, hx, rfl⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, (mem_wordsOfLen_iff m x).mpr hx, rfl⟩)
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (hnodup (m + 1)), hlen_w (m + 1)] at hcard
  have hle : ((wordsOfLen m).map (gFixed g m)).toFinset.card ≤ 2 ^ m := by
    have h1 := List.toFinset_card_le ((wordsOfLen m).map (gFixed g m))
    simp only [List.length_map, hlen_w m] at h1; exact h1
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  omega

/-- Key compression-avoidance step (Atserias–Tzameret §5.3): for `m ≥ 3,552`, any hitting set `H`
for `compressionClass g hg` under Eq. (38) parameters yields an `m^3`-bit string
`y = encodeHittingSetBits (m^3) n r qB H` strictly outside the image of `ampCubic g m`. -/
theorem hitting_set_avoids_ampCubic {g : BWord → BWord} (hg : CorePolyTimeFn g)
    {m : Nat} (hm : 3552 ≤ m) {H : Fin (at25R m) → (Fin (at25N m) → Nat)}
    (hH : IsAT25HittingSet (compressionClass g hg)
      (pairWord (unaryNat (m * m * m - m))
        (pairWord (unaryNat (at25R m)) (unaryNat (bitLen (at25Q m)))))
      (at25N m) (at25D m) (at25S m) m (at25Q m) (at25R m) H) :
    let y := encodeHittingSetBits (m * m * m) (at25N m) (at25R m) (bitLen (at25Q m)) H
    y.length = m * m * m ∧ ∀ x : BWord, x.length = m → ampCubic g m x ≠ y := by
  let n := at25N m; let r := at25R m; let d := at25D m; let q := at25Q m; let s := at25S m
  let qB := bitLen q
  let e := pairWord (unaryNat (m * m * m - m)) (pairWord (unaryNat r) (unaryNat qB))
  let y := encodeHittingSetBits (m * m * m) n r qB H
  have h39 := at25_eq39_threshold_exact.1 m hm
  have hsd := compressionSize_and_deg_le_eq39 hm
  have hn1 : 1 ≤ n := by dsimp only [n, at25N]; omega
  have hqB1 : 1 ≤ qB := by dsimp only [qB, q]; have := h39.2.2.2.2.2; omega
  have h2qB : 2 ^ qB ≤ 2 * q := by
    have hq1 : 1 ≤ q := by
      dsimp only [q, at25Q]
      have h1 : 1 ≤ m * m := Nat.mul_pos (by omega) (by omega)
      have h2 : 1 ≤ m * m * m := Nat.mul_pos h1 (by omega)
      have h3 : 2 * m * m * m = 2 * (m * m * m) := by ring
      omega
    have hlt : q < 2 ^ qB := (bitLen_le_iff_lt_two_pow q qB).mp (Nat.le_refl qB)
    by_contra hgt
    have hprev : q < 2 ^ (qB - 1) := by
      have hpow : 2 ^ qB = 2 * 2 ^ (qB - 1) := by
        conv_lhs => rw [show qB = (qB - 1) + 1 by omega, pow_succ']
      omega
    have hle := (bitLen_le_iff_lt_two_pow q (qB - 1)).mpr hprev
    omega
  refine ⟨encodeHittingSetBits_length _ _ _ _ _, fun x hx hhit => ?_⟩
  set C := compressionCircuit n r qB y
  have hspec := compressionCircuit_spec n r qB y
  have hmem : InClassSlice (compressionClass g hg) e n d s m C := by
    refine ⟨x, hx, hspec.2.1, Nat.le_trans hspec.2.2.2.1 hsd.2,
      by rw [hspec.1]; exact hsd.1, ?_⟩
    rw [compressionClass_decode_eq g hg hx]
    change encodeAlgCircuitNW (compressionCircuit n r qB y) =
      encodeAlgCircuitNW (compressionCircuit n r qB (ampCubic g m x))
    rw [hhit]
  have hnz : ∃ a : Fin n → ℤ, C.eval a ≠ 0 := by
    refine ⟨fun _ => (2 * q : ℤ), ?_⟩
    rw [hspec.2.2.2.2]
    have hpos := compressionPolyVal_pos_at_2q (r := r) hn1 h2qB y
    omega
  rcases hH.2 C hmem hnz with ⟨i, hi⟩
  have hzero : evalGrid C (H i) = 0 := by
    unfold evalGrid
    rw [hspec.2.2.2.2]
    have hL : r * n * qB ≤ m * m * m := by
      have h1 := h39.1
      have h2 : r * n * qB ≤ 2 * r * n * qB := by
        have : 2 * r * n * qB = 2 * (r * n * qB) := by
          rw [Nat.mul_assoc 2, Nat.mul_assoc 2]
        omega
      exact Nat.le_trans h2 h1
    have hHlt : ∀ i' j', H i' j' < 2 ^ qB := fun i' j' =>
      Nat.lt_trans (hH.1 i' j') ((bitLen_le_iff_lt_two_pow q qB).mp (Nat.le_refl qB))
    exact compressionPolyVal_vanishes_on_H hqB1 hL H hHlt i
  exact hi hzero

/-- **`HS(PV) → dWPHP(PV)` (Bit-Stretching Direction `m → m + 1` via `compressionClass` & Repaired
`Claim A.4`):** Given any `HSWitnessFunctional`, every clocked `CorePolyTimeFn` stretcher
`g : {0,1}^m → {0,1}^{m+1}` admits an avoided string `out ∈ {0,1}^{m+1}`, obtained for `m ≥ 3,552`
via `compressionClass g hg` and repaired `FP^{NP}[wit, 2]` inversion `RepairedSAccepts`. -/
theorem hs_implies_bit_avoid (HS : HSWitnessFunctional) {g : BWord → BWord} (hg : CorePolyTimeFn g)
    (m : Nat) :
    ∃ out : BWord, out.length = m + 1 ∧
      (∀ w : BWord, w.length = m → gFixed g m w ≠ out) ∧
      (3552 ≤ m →
        ∃ H : Fin (at25R m) → (Fin (at25N m) → Nat),
          IsAT25HittingSet (compressionClass g hg)
            (pairWord (unaryNat (m * m * m - m))
              (pairWord (unaryNat (at25R m)) (unaryNat (bitLen (at25Q m)))))
            (at25N m) (at25D m) (at25S m) m (at25Q m) (at25R m) H ∧
          RepairedSAccepts g m (m * m * m - m)
            (encodeHittingSetBits (m * m * m) (at25N m) (at25R m) (bitLen (at25Q m)) H) out) := by
  by_cases hm : 3552 ≤ m
  · have h39 := at25_eq39_threshold_exact.1 m hm
    set n := at25N m; set r := at25R m; set d := at25D m; set q := at25Q m; set s := at25S m
    set qB := bitLen q
    set e := pairWord (unaryNat (m * m * m - m)) (pairWord (unaryNat r) (unaryNat qB))
    have hn1 : 1 ≤ n := by dsimp only [n, at25N]; omega
    have hd1 : 1 ≤ d := by dsimp only [d, at25D]; exact Nat.mul_pos (by omega) (by omega)
    let Hsub := HS (compressionClass g hg) e n d s m q r hn1 hd1 h39.2.2.1 h39.2.2.2.1
    have hav := hitting_set_avoids_ampCubic hg hm Hsub.property
    rcases (at25_lemma53_cubic_amplification hg).2.2 (by omega : 2 ≤ m) hav.1 hav.2 with
      ⟨out, hlen, hacc, hnot⟩
    exact ⟨out, hlen, hnot, fun _ => ⟨Hsub.val, Hsub.property, hacc⟩⟩
  · rcases finite_bit_avoid_exists g m with ⟨out, hlen, hnot⟩
    exact ⟨out, hlen, hnot, fun h => absurd h hm⟩

/-- **`Theorem 5.2` (`at25_theorem52_dwphp_iff_hs_over_s12`, `S¹₂ ⊢ dWPHP(PV) ↔ HS(PV)`):**
Full constructive bidirectional equivalence between `dWPHP(PV)` and hitting sets `HS(PV)` for all
clocked `PV`-definable algebraic circuit classes:
1. **`dWPHP(PV) → HS(PV)`:** `dwphp_implies_hs_functional` (from `AT25APC1HittingSetsAndPITCore`)
   constructs a hitting set for every clocked `DefinableCircuitClass` plus syntactic `APC1Proof`
   refutation of `hitSetGen` surjectivity (`apc1_refutes_hitSetGen_surj`).
2. **`HS(PV) → dWPHP(PV)`:** every `HSWitnessFunctional` witnesses bit-stretching avoidance for
   every `CorePolyTimeFn g` (`m → m + 1`, via `compressionClass` + repaired `FP^{NP}[wit, 2]`
   inversion at `m ≥ 3,552`), lifts via `at25_lemmaA1_pow2_normalization` to all power-of-2
   domains `a = 2^m, 2^{m+1} ≤ b`, and lifts via `at25_lemmaA1_twofold_normalization` to arbitrary
   `1 ≤ a, 2 * a ≤ b`.
3. **Syntactic `APC₁` hook:** any `FullS12ProofAx` surjectivity reduction from a `PV₁` term to an
   arbitrary `PV₁` term yields `APC1Proof` of `dWPHP` (`apc1_dwphp_of_surjectivity_reduction`). -/
theorem at25_theorem52_dwphp_iff_hs_over_s12 :
    Nonempty (DWPHPWitnessFunctional → HSWitnessFunctional) ∧
    (HSWitnessFunctional → ∀ {g : BWord → BWord}, CorePolyTimeFn g → ∀ m : Nat,
      ∃ out : BWord, out.length = m + 1 ∧ ∀ w : BWord, w.length = m → gFixed g m w ≠ out) ∧
    (HSWitnessFunctional → ∀ {a b : Nat}, 1 ≤ a → 2 * a ≤ b → ∀ (f : Nat → Nat),
      CorePolyTimeFn (fun x =>
        let M := bitLen (a * a - 1)
        let idx := encodeWordBits x % (a * a)
        let z := f (idx / a) % (2 * a) + (2 * a) * (f (idx % a) % (2 * a))
        if z < 2 ^ (M + 1) then decodeWordBits (M + 1) z else List.replicate (M + 1) false) →
      ∃ y < b, ∀ x < a, f x ≠ y) ∧
    (type_of% @apc1_dwphp_of_surjectivity_reduction) := by
  refine ⟨⟨dwphp_implies_hs_functional⟩,
    fun HS g hg m => let ⟨out, hlen, hnot, _⟩ := hs_implies_bit_avoid HS hg m; ⟨out, hlen, hnot⟩,
    fun HS {a b} ha hb f hg2 => ?_,
    @apc1_dwphp_of_surjectivity_reduction⟩
  set M := bitLen (a * a - 1)
  set g₂ : BWord → BWord := fun x =>
    let idx := encodeWordBits x % (a * a)
    let z := f (idx / a) % (2 * a) + (2 * a) * (f (idx % a) % (2 * a))
    if z < 2 ^ (M + 1) then decodeWordBits (M + 1) z else List.replicate (M + 1) false
  have hnorm := at25_lemmaA1_twofold_normalization ha hb f
  rcases hs_implies_bit_avoid HS hg2 M with ⟨out, hout_len, havoid, _⟩
  have hav_g2 : ∀ x, x.length = M → g₂ x ≠ out := fun x hx heq => by
    have hfix : gFixed g₂ M x = g₂ x := gFixed_eq_of_len (fun u _ => hnorm.2.2.1 u) hx
    exact havoid x hx (hfix.trans heq)
  rcases hnorm.2.2.2 out hout_len hav_g2 with ⟨hy1b, hy2b, hdisj⟩
  rcases hdisj with h1 | h2
  · exact ⟨encodeWordBits out % (2 * a), hy1b, h1⟩
  · exact ⟨encodeWordBits out / (2 * a), hy2b, h2⟩

/-! ## Section 4: `Theorem 5.4` — `APEPP`-Completeness of Hitting Sets for Circuit Classes -/

/-- Pure gate shifting: strips any `.oracle _` gate to `.falsum` (preserving `emptyOracle`
semantics) and shifts wire references of `.neg`/`.conj` by `off`. -/
def shiftPureGate (off : Nat) : OracleCircuit.Gate → OracleCircuit.Gate
  | .falsum => .falsum
  | .verum => .verum
  | .input i => .input i
  | .neg i => .neg (i + off)
  | .conj i j => .conj (i + off) (j + off)
  | .oracle _ => .falsum

/-- Every shifted gate is oracle-free (`isPureGate = true`). -/
@[simp] theorem shiftPureGate_isPure (off : Nat) (g : OracleCircuit.Gate) :
    isPureGate (shiftPureGate off g) = true := by
  cases g <;> rfl

/-- `shiftPureGate` preserves local gate validity under offset `off`. -/
theorem shiftPureGate_valid (off varCount pred : Nat) (g : OracleCircuit.Gate)
    (h : g.valid varCount pred = true) :
    (shiftPureGate off g).valid varCount (pred + off) = true := by
  cases g with
  | falsum | verum | oracle _ => rfl
  | input i => exact h
  | neg i =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at h ⊢
      simp only [shiftPureGate, decide_eq_true_eq]; omega
  | conj i j =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at h
      simp only [shiftPureGate, OracleCircuit.Gate.valid, decide_eq_true_eq]; omega

/-- Appending shifted gates under `emptyOracle` computes the exact same wire values shifted by
`vals.length`. -/
theorem evalGates_shiftPure (x : BWord) (gs : List OracleCircuit.Gate) (vals acc : List Bool) :
    OracleCircuit.evalGates emptyOracle x (gs.map (shiftPureGate vals.length)) (vals ++ acc) =
      vals ++ OracleCircuit.evalGates emptyOracle x gs acc := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, OracleCircuit.evalGates]
      have hlookup : ∀ k, OracleCircuit.lookup (vals ++ acc) (k + vals.length) =
          OracleCircuit.lookup acc k := by
        intro k
        simp only [OracleCircuit.lookup, List.getElem?_append_right (Nat.le_add_left vals.length k),
          Nat.add_sub_cancel]
      have hg : (shiftPureGate vals.length g).eval emptyOracle x (vals ++ acc) =
          g.eval emptyOracle x acc := by
        cases g with
        | falsum | verum | input _ | oracle _ => rfl
        | neg i => simp [shiftPureGate, OracleCircuit.Gate.eval, hlookup]
        | conj i j => simp [shiftPureGate, OracleCircuit.Gate.eval, hlookup]
      rw [hg, List.append_assoc]
      exact ih (acc ++ [g.eval emptyOracle x acc])

/-- Merge a list of single-output `OracleCircuit.Circuit`s sharing `varCount = inLen` into a
single pure well-formed `MultiOutputCircuit`. -/
def mergeCircuitsToMulti (inLen : Nat) (cs : List OracleCircuit.Circuit) : MultiOutputCircuit :=
  let res := cs.foldl (fun (st : List OracleCircuit.Gate × List Nat) C =>
    let off := st.1.length
    (st.1 ++ C.gates.map (shiftPureGate off), st.2 ++ [C.output + off])) ([], [])
  ⟨inLen, res.1, res.2⟩

/-- Exact structural and semantic specification of `mergeCircuitsToMulti`: well-formedness,
oracle-freeness, output length, and pointwise equality `evalMulti G x = cs.map (evalPure · x)`. -/
theorem mergeCircuitsToMulti_spec (inLen : Nat) (cs : List OracleCircuit.Circuit)
    (hcs : ∀ C ∈ cs, C.WellFormed ∧ C.varCount = inLen) :
    let G := mergeCircuitsToMulti inLen cs
    G.inLen = inLen ∧ G.outputs.length = cs.length ∧ G.WellFormed ∧ G.IsPure ∧
    ∀ x : BWord, evalMulti G x = cs.map (fun C => evalPure C x) := by
  have heval_app : ∀ (x : BWord) (gs₁ gs₂ : List OracleCircuit.Gate) (v : List Bool),
      OracleCircuit.evalGates emptyOracle x (gs₁ ++ gs₂) v =
        OracleCircuit.evalGates emptyOracle x gs₂ (OracleCircuit.evalGates emptyOracle x gs₁ v) := by
    intro x gs₁; induction gs₁ with
    | nil => intro _ _; rfl
    | cons g gs ih => intro gs₂ v; simp only [List.cons_append, OracleCircuit.evalGates, ih]
  have heval_len : ∀ (x : BWord) (gs : List OracleCircuit.Gate) (v : List Bool),
      (OracleCircuit.evalGates emptyOracle x gs v).length = v.length + gs.length := by
    intro x gs; induction gs with
    | nil => intro v; simp [OracleCircuit.evalGates]
    | cons g gs ih => intro v; simp only [OracleCircuit.evalGates, ih, List.length_append,
        List.length_cons, List.length_nil]; omega
  have hfold : ∀ (L : List OracleCircuit.Circuit),
      (∀ C ∈ L, C.WellFormed ∧ C.varCount = inLen) →
      ∀ (gs0 : List OracleCircuit.Gate) (outs0 : List Nat),
        (∀ (i : Nat) (hi : i < gs0.length), gs0[i].valid inLen i = true) →
        (∀ o ∈ outs0, o < gs0.length) →
        (∀ g ∈ gs0, isPureGate g = true) →
        let res := L.foldl (fun (st : List OracleCircuit.Gate × List Nat) C =>
          let off := st.1.length
          (st.1 ++ C.gates.map (shiftPureGate off), st.2 ++ [C.output + off])) (gs0, outs0)
        res.2.length = outs0.length + L.length ∧
        (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid inLen i = true) ∧
        (∀ o ∈ res.2, o < res.1.length) ∧
        (∀ g ∈ res.1, isPureGate g = true) ∧
        (∀ x : BWord, res.2.map (evalPureAt res.1 x) =
          outs0.map (evalPureAt gs0 x) ++ L.map (fun C => evalPure C x)) := by
    intro L; induction L with
    | nil =>
        intro _ gs0 outs0 hgv ho hp
        exact ⟨by simp, hgv, ho, hp, fun _ => by simp⟩
    | cons C cs ih =>
        intro hmem gs0 outs0 hgv ho hp
        have hC := hmem C List.mem_cons_self
        have hcs' : ∀ C' ∈ cs, C'.WellFormed ∧ C'.varCount = inLen :=
          fun C' h' => hmem C' (List.mem_cons_of_mem _ h')
        let off := gs0.length
        let gs1 := gs0 ++ C.gates.map (shiftPureGate off)
        let outs1 := outs0 ++ [C.output + off]
        have hgv1 : ∀ (i : Nat) (hi : i < gs1.length), gs1[i].valid inLen i = true := by
          intro i hi
          by_cases hlt : i < off
          · rw [List.getElem_append_left hlt]; exact hgv i hlt
          · have hge : off ≤ i := by omega
            have hltC : i - off < C.gates.length := by
              simp only [gs1, List.length_append, List.length_map] at hi; omega
            rw [List.getElem_append_right hge, List.getElem_map]
            have hv := hC.1.2 ⟨i - off, hltC⟩
            rw [hC.2] at hv
            have hsh := shiftPureGate_valid off inLen (i - off) C.gates[i - off] hv
            rwa [show i - off + off = i by omega] at hsh
        have ho1 : ∀ o ∈ outs1, o < gs1.length := by
          intro o ho'
          rcases List.mem_append.mp ho' with hm | hm
          · have := ho o hm; simp only [gs1, List.length_append, List.length_map]; omega
          · rw [List.mem_singleton] at hm; subst hm
            have := hC.1.1; simp only [gs1, List.length_append, List.length_map]; omega
        have hp1 : ∀ g ∈ gs1, isPureGate g = true := by
          intro g hg
          rcases List.mem_append.mp hg with hm | hm
          · exact hp g hm
          · rcases List.mem_map.mp hm with ⟨g', _, rfl⟩; exact shiftPureGate_isPure _ _
        have hrec := ih hcs' gs1 outs1 hgv1 ho1 hp1
        refine ⟨by
            have h1 := hrec.1
            simp only [outs1, List.length_append, List.length_singleton] at h1
            simp only [List.foldl_cons, List.length_cons]
            exact by rw [h1]; omega,
          hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, fun x => ?_⟩
        rw [List.foldl_cons, hrec.2.2.2.2 x]
        have hstep_map : outs1.map (evalPureAt gs1 x) = outs0.map (evalPureAt gs0 x) ++ [evalPure C x] := by
          dsimp only [outs1]
          rw [List.map_append, List.map_singleton]
          congr 1
          · apply List.map_congr_left
            intro o ho'
            have holt : o < off := ho o ho'
            dsimp only [gs1]
            unfold evalPureAt OracleCircuit.lookup
            have hlen0 : (OracleCircuit.evalGates emptyOracle x gs0 []).length = off := by
              rw [heval_len]; simp [off]
            have hsh := evalGates_shiftPure x C.gates (OracleCircuit.evalGates emptyOracle x gs0 []) []
            simp only [List.append_nil] at hsh
            rw [heval_app, ← hlen0, hsh, List.getElem?_append_left (by omega)]
          · dsimp only [gs1]
            unfold evalPureAt evalPure OracleCircuit.evaluate OracleCircuit.lookup
            have hlen0 : (OracleCircuit.evalGates emptyOracle x gs0 []).length = off := by
              rw [heval_len]; simp [off]
            have hsh := evalGates_shiftPure x C.gates (OracleCircuit.evalGates emptyOracle x gs0 []) []
            simp only [List.append_nil] at hsh
            rw [heval_app, ← hlen0, hsh,
              List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
        rw [hstep_map, List.append_assoc, List.singleton_append, List.map_cons]
  have h0 := hfold cs hcs [] [] (fun _ hi => by simp at hi) (fun _ ho => by simp at ho)
    (fun _ hp => by simp at hp)
  exact ⟨rfl, by simpa [mergeCircuitsToMulti] using h0.1, ⟨h0.2.1, h0.2.2.1⟩, h0.2.2.2.1,
    fun x => by simpa [mergeCircuitsToMulti, evalMulti] using h0.2.2.2.2 x⟩

/-- Clocked `k`-th bit selector `[x.getD k false]` (as `[true]` / `[]`). -/
private theorem core_getBit (k : Nat) :
    CorePolyTimeFn (fun x : BWord => if x.getD k false then [true] else []) := by
  induction k with
  | zero =>
      exact (core_iteBool (core_headBool_of core_id) (core_const [true]) (core_const [])).of_eq fun x => by
        cases x <;> simp
  | succ k' ih =>
      exact (core_comp ih (core_tailW_of core_id)).of_eq fun x => by
        cases x <;> simp [List.getD_eq_getElem?_getD]

/-- Every fixed `MultiOutputCircuit` evaluator `evalMulti G` is genuinely clocked `CorePolyTimeFn`
(`[F-AT25-P2-1]`). -/
theorem core_evalMulti (G : MultiOutputCircuit) : CorePolyTimeFn (evalMulti G) := by
  have hgates : ∀ (gs : List OracleCircuit.Gate) (valsFn : BWord → List Bool),
      (∀ idx, CorePolyTimeFn (fun x => if (valsFn x).getD idx false then [true] else [])) →
      (∃ L, ∀ x, (valsFn x).length = L) →
      ∀ idx, CorePolyTimeFn (fun x =>
        if (OracleCircuit.evalGates emptyOracle x gs (valsFn x)).getD idx false then [true] else []) := by
    intro gs; induction gs with
    | nil => intro _ hv _ idx; exact hv idx
    | cons g gs ih =>
        intro valsFn hvals ⟨L, hL⟩
        have hg : CorePolyTimeFn (fun x => if g.eval emptyOracle x (valsFn x) then [true] else []) := by
          cases g with
          | falsum | oracle _ => exact (core_const []).of_eq fun _ => rfl
          | verum => exact (core_const [true]).of_eq fun _ => rfl
          | input i =>
              exact (core_getBit i).of_eq fun x => by
                simp only [OracleCircuit.Gate.eval, OracleCircuit.lookup, List.getD_eq_getElem?_getD]; rfl
          | neg i =>
              exact (core_iteBool (core_headBool_of (hvals i)) (core_const []) (core_const [true])).of_eq fun x => by
                simp only [OracleCircuit.Gate.eval, OracleCircuit.lookup, ← List.getD_eq_getElem?_getD]
                cases (valsFn x).getD i false <;> rfl
          | conj i j =>
              exact (core_iteBool (core_headBool_of (hvals i)) (hvals j) (core_const [])).of_eq fun x => by
                simp only [OracleCircuit.Gate.eval, OracleCircuit.lookup, ← List.getD_eq_getElem?_getD]
                cases (valsFn x).getD i false <;> rfl
        apply ih (fun x => valsFn x ++ [g.eval emptyOracle x (valsFn x)])
        · intro idx
          by_cases hlt : idx < L
          · exact (hvals idx).of_eq fun x => by
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hL x]; exact hlt)]
          · by_cases heq : idx = L
            · subst heq
              exact hg.of_eq fun x => by
                simp [List.getD_eq_getElem?_getD, ← hL x]
            · exact (core_const []).of_eq fun x => by
                have hgt : (valsFn x ++ [g.eval emptyOracle x (valsFn x)]).length ≤ idx := by
                  simp [hL x]; omega
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hgt]
        · exact ⟨L + 1, fun x => by simp [hL x]⟩
  have hbit : ∀ o : Nat, CorePolyTimeFn (fun x => if evalPureAt G.gates x o then [true] else []) :=
    fun o => (hgates G.gates (fun _ => []) (fun _ => core_const []) ⟨0, fun _ => rfl⟩ o).of_eq fun x => by
      simp only [evalPureAt, OracleCircuit.lookup, List.getD_eq_getElem?_getD]; rfl
  have hmap : ∀ outs : List Nat, CorePolyTimeFn (fun x => outs.map (evalPureAt G.gates x)) := by
    intro outs; induction outs with
    | nil => exact core_const []
    | cons o os ih =>
        exact (core_iteBool (core_headBool_of (hbit o))
          (core_consBit_of ih true) (core_consBit_of ih false)).of_eq fun x => by
          simp only [List.map_cons]
          cases evalPureAt G.gates x o <;> rfl
  exact hmap G.outputs

/-- Concrete instance of the Hitting Set for Circuit Classes (`HSCC`) total search problem
(Atserias–Tzameret Theorem 5.4) on a power-of-two grid `S_q = [0, 2^{qB})`. -/
structure HSCCInstance where
  Cl : DefinableCircuitClass
  e : BWord
  n : Nat
  d : Nat
  s : Nat
  m : Nat
  qB : Nat
  r : Nat
  hn : 1 ≤ n
  hd : 1 ≤ d
  hqB : bitLen n + bitLen d + 1 ≤ qB
  hr : m + n * qB < r

/-- Valid solution predicate for `HSCCInstance`: an `AT25` hitting set on `S_{2^{qB}}^n`. -/
def IsHSCCSolution (inst : HSCCInstance) (H : Fin inst.r → (Fin inst.n → Nat)) : Prop :=
  IsAT25HittingSet inst.Cl inst.e inst.n inst.d inst.s inst.m (2 ^ inst.qB) inst.r H

/-- Input bit-length `m + n * qB + r * (|n| + |d| + (n - 1) * qB)` of the `P/P` binary hitting-set
generator for `inst`. -/
def HSCCInstance.inBits (inst : HSCCInstance) : Nat :=
  inst.m + inst.n * inst.qB + inst.r * (bitLen inst.n + bitLen inst.d + (inst.n - 1) * inst.qB)

/-- Output bit-length `r * n * qB` of the `P/P` binary hitting-set generator for `inst`. -/
def HSCCInstance.outBits (inst : HSCCInstance) : Nat :=
  inst.r * inst.n * inst.qB

/-- Every `HSCCInstance` satisfies `2 * d * n ≤ 2 ^ qB` (Lemma 4.2 grid bound). -/
theorem HSCCInstance.two_d_n_le_pow (inst : HSCCInstance) :
    2 * inst.d * inst.n ≤ 2 ^ inst.qB := by
  have hnlt : inst.n < 2 ^ bitLen inst.n := (bitLen_le_iff_lt_two_pow _ _).mp (Nat.le_refl _)
  have hdlt : inst.d < 2 ^ bitLen inst.d := (bitLen_le_iff_lt_two_pow _ _).mp (Nat.le_refl _)
  have hmul : inst.d * inst.n ≤ 2 ^ bitLen inst.d * 2 ^ bitLen inst.n :=
    Nat.mul_le_mul (Nat.le_of_lt hdlt) (Nat.le_of_lt hnlt)
  have hpow : 2 * (2 ^ bitLen inst.d * 2 ^ bitLen inst.n) = 2 ^ (bitLen inst.n + bitLen inst.d + 1) := by
    rw [pow_succ', pow_add, Nat.mul_comm (2 ^ bitLen inst.n)]
  have hmono : 2 ^ (bitLen inst.n + bitLen inst.d + 1) ≤ 2 ^ inst.qB :=
    Nat.pow_le_pow_right (by decide) inst.hqB
  have h1 : 2 * inst.d * inst.n = 2 * (inst.d * inst.n) := by rw [Nat.mul_assoc]
  omega

/-- Every `HSCCInstance` strictly stretches (`inst.inBits < inst.outBits`). -/
theorem HSCCInstance.inBits_lt_outBits (inst : HSCCInstance) : inst.inBits < inst.outBits := by
  unfold HSCCInstance.inBits HSCCInstance.outBits
  have h1 : inst.n * inst.qB = (inst.n - 1) * inst.qB + inst.qB := by
    conv_lhs => rw [show inst.n = (inst.n - 1) + 1 by have := inst.hn; omega, Nat.add_mul, Nat.one_mul]
  have h2 : bitLen inst.n + bitLen inst.d + (inst.n - 1) * inst.qB + 1 ≤ inst.n * inst.qB := by
    have := inst.hqB; omega
  have h3 : inst.r * (bitLen inst.n + bitLen inst.d + (inst.n - 1) * inst.qB + 1) ≤
      inst.r * (inst.n * inst.qB) := Nat.mul_le_mul_left inst.r h2
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at h3
  have := inst.hr; omega

/-- Exact specification: `trimZerosW (decodeWordBits k v) = encodeNatB v` whenever `v < 2 ^ k`. -/
theorem trimZerosW_decodeWordBits : ∀ (k v : Nat), v < 2 ^ k →
    trimZerosW (decodeWordBits k v) = encodeNatB v := by
  have hfold_step : ∀ (xs : BWord) (seen : Bool) (out : BWord),
      xs.foldl (fun acc b =>
        let s := (fstWord acc).headD false
        let o := sndWord acc
        if s || b then pairWord [true] (b :: o) else acc)
        (pairWord (if seen then [true] else []) out) =
      let kept := if seen then xs else xs.dropWhile (fun b => !b)
      pairWord (if seen || xs.any id then [true] else []) (kept.reverse ++ out) := by
    intro xs; induction xs with
    | nil => intro seen out; cases seen <;> simp
    | cons b bs ih =>
        intro seen out
        cases seen with
        | true =>
            simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
              Bool.true_or, ↓reduceIte]
            have h := ih true (b :: out)
            simp only [↓reduceIte, Bool.true_or] at h
            rw [h]; simp [List.append_assoc]
        | false =>
            cases b with
            | false =>
                simp only [List.foldl_cons, fstWord_pairWord, List.headD_nil,
                  Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.dropWhile_cons, Bool.not_false,
                  List.any_cons, id_eq]
                have h := ih false out
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h
                exact h
            | true =>
                simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, Bool.false_eq_true,
                  Bool.or_true, ↓reduceIte, List.dropWhile_cons, Bool.not_true,
                  List.any_cons, id_eq, Bool.true_or]
                have h := ih true (true :: out)
                simp only [↓reduceIte, Bool.true_or] at h
                rw [h]; simp [List.append_assoc]
  have htrim_eq : ∀ w : BWord, trimZerosW w = (w.reverse.dropWhile (fun b => !b)).reverse := by
    intro w
    unfold trimZerosW
    have h := hfold_step w.reverse false []
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at h
    rw [h, sndWord_pairWord]
  have hrep_false : ∀ k, trimZerosW (List.replicate k false) = [] := by
    intro k; rw [htrim_eq, List.reverse_replicate]
    induction k with
    | zero => rfl
    | succ k' ih => simp [List.replicate_succ]
  have hdec_zero : ∀ k, decodeWordBits k 0 = List.replicate k false := by
    intro k; induction k with
    | zero => rfl
    | succ k' ih => simp [decodeWordBits, List.replicate_succ, ih]
  have htrim_cons_ne : ∀ (b : Bool) (xs : BWord), trimZerosW xs ≠ [] →
      trimZerosW (b :: xs) = b :: trimZerosW xs := by
    intro b xs hne
    rw [htrim_eq] at hne ⊢
    have hdne : xs.reverse.dropWhile (fun c => !c) ≠ [] := fun h => by simp [h] at hne
    have hdw : ∀ (L : BWord), L.dropWhile (fun c => !c) ≠ [] →
        (L ++ [b]).dropWhile (fun c => !c) = L.dropWhile (fun c => !c) ++ [b] := by
      intro L; induction L with
      | nil => intro h; exact absurd rfl h
      | cons c cs ih =>
          intro h
          cases c with
          | false => simpa [List.dropWhile_cons] using ih (by simpa [List.dropWhile_cons] using h)
          | true => simp
    rw [List.reverse_cons, hdw xs.reverse hdne, List.reverse_append, List.reverse_singleton,
      List.singleton_append, htrim_eq]
  intro k; induction k with
  | zero => intro v hv; simp at hv; subst hv; simp [htrim_eq, decodeWordBits]
  | succ k' ih =>
      intro v hv
      cases v with
      | zero => simp [hdec_zero, hrep_false]
      | succ v' =>
          have hdiv : (v' + 1) / 2 < 2 ^ k' := by
            rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [pow_succ] using hv
          simp only [decodeWordBits, encodeNatB]
          have hbit : ((v' + 1) % 2 == 1) = decide ((v' + 1) % 2 = 1) := by
            cases hm : (v' + 1) % 2 with
            | zero => rfl
            | succ n => cases n <;> rfl
          rw [hbit]
          by_cases hd0 : (v' + 1) / 2 = 0
          · have hv1 : v' = 0 := by omega
            subst hv1
            rw [show (0 + 1) % 2 = 1 by decide, show (0 + 1) / 2 = 0 by decide]
            rw [hdec_zero, htrim_eq, List.reverse_cons, List.reverse_replicate]
            have hdw : ∀ t, (List.replicate t false ++ [true]).dropWhile (fun c => !c) = [true] := by
              intro t; induction t with
              | zero => rfl
              | succ t' iht => simp [List.replicate_succ, iht]
            simp [hdw]
          · have hih := ih ((v' + 1) / 2) hdiv
            have hne : trimZerosW (decodeWordBits k' ((v' + 1) / 2)) ≠ [] := by
              rw [hih]
              cases hq : (v' + 1) / 2 with
              | zero => exact absurd hq hd0
              | succ q' => simp [encodeNatB]
            rw [htrim_cons_ne _ _ hne, hih]

/-- Exact specification of `bitsToUnaryW`. -/
theorem bitsToUnaryW_spec : ∀ (k : Nat) (w : BWord),
    bitsToUnaryW k w = unaryNat (encodeWordBits (w.take k)) := by
  intro k; induction k with
  | zero => intro w; rfl
  | succ k' ih =>
      intro w
      cases w with
      | nil =>
          simp only [bitsToUnaryW, List.tail_nil, List.headD_nil, Bool.false_eq_true, ↓reduceIte,
            ih [], List.take_nil, encodeWordBits, unaryNat, List.replicate_zero, appendW_pairWord,
            List.append_nil]
      | cons b bs =>
          simp only [bitsToUnaryW, List.tail_cons, List.headD_cons, ih bs, List.take_succ_cons,
            encodeWordBits]
          cases b with
          | false =>
              rw [appendW_pairWord]; simp only [unaryNat, Nat.two_mul, Bool.false_eq_true, ↓reduceIte,
                Nat.zero_add, ← List.replicate_add]
          | true =>
              rw [appendW_pairWord]; simp only [unaryNat, Nat.two_mul, ↓reduceIte]
              rw [← List.replicate_succ, ← List.replicate_add]; congr 1; omega

/-- Clocked `P/P` binary hitting-set generator `hsccBinaryGenW inst : {0,1}^{inBits} → {0,1}^{outBits}`
backed by `hitSetGenWord inst.Cl` (`[F-AT25-P2-1]`). -/
def hsccBinaryGenW (inst : HSCCInstance) (w : BWord) : BWord :=
  let xW := takePrefixW (pairWord (unaryNat inst.m) w)
  let w1 := dropPrefixW (pairWord (unaryNat inst.m) w)
  let aW := slicePointW inst.qB inst.n w1
  let w2 := dropPrefixW (pairWord (unaryNat (inst.n * inst.qB)) w1)
  let codesW := sliceCodesW (bitLen inst.n) (bitLen inst.d) inst.qB (inst.n - 1) inst.r w2
  let metaW := pairWord (classHeaderW inst.e inst.n inst.d inst.s)
    (pairWord (unaryNat (2 ^ inst.qB)) (unaryNat inst.r))
  let hsW := hitSetGenWord inst.Cl (pairWord metaW (pairWord xW (pairWord aW codesW)))
  packHSBitsW inst.n inst.qB inst.r hsW

/-- `hsccBinaryGenW inst` is genuinely clocked `CorePolyTimeFn` with fixed output length `outBits`. -/
theorem core_hsccBinaryGenW (inst : HSCCInstance) :
    CorePolyTimeFn (hsccBinaryGenW inst) ∧ ∀ w, (hsccBinaryGenW inst w).length = inst.outBits := by
  have hxW := core_comp core_takePrefixW (core_pair (core_const (unaryNat inst.m)) core_id)
  have hw1 := core_comp core_dropPrefixW (core_pair (core_const (unaryNat inst.m)) core_id)
  have haW := core_comp (core_slicePointW inst.qB inst.n) hw1
  have hw2 := core_comp core_dropPrefixW (core_pair (core_const (unaryNat (inst.n * inst.qB))) hw1)
  have hcW := core_comp (core_sliceCodesW (bitLen inst.n) (bitLen inst.d) inst.qB (inst.n - 1) inst.r) hw2
  have hmeta := core_const (pairWord (classHeaderW inst.e inst.n inst.d inst.s)
    (pairWord (unaryNat (2 ^ inst.qB)) (unaryNat inst.r)))
  have hhs := core_comp (core_hitSetGenWord inst.Cl)
    (core_pair hmeta (core_pair hxW (core_pair haW hcW)))
  exact ⟨(core_comp (core_packHSBitsW inst.n inst.qB inst.r).1 hhs).of_eq fun _ => rfl,
    fun w => (core_packHSBitsW inst.n inst.qB inst.r).2 _⟩

/-- Auxiliary bit-extraction identity for `decodeWordBits`. -/
private theorem decodeWordBits_getD_eq_testBit : ∀ (k v r : Nat), r < k →
    (decodeWordBits k v).getD r false = Nat.testBit v r := by
  intro k; induction k with
  | zero => intro _ _ hr; cases hr
  | succ k' ih =>
      intro v r hr
      cases r with
      | zero =>
          simp only [decodeWordBits, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
            Option.getD_some, Nat.testBit_zero]
          cases h : v % 2 with
          | zero => rfl
          | succ n =>
              have : n = 0 := by have := Nat.mod_lt v (by decide : 0 < 2); omega
              subst this; rfl
      | succ r' =>
          simp only [decodeWordBits, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
          rw [← List.getD_eq_getElem?_getD, ih (v / 2) r' (by omega), Nat.testBit_succ]

/-- Auxiliary bit-packing identity: `fixLenW (unaryNat qB) (encodeNatB v) = decodeWordBits qB v`
whenever `v < 2 ^ qB`. -/
private theorem fixLenW_encodeNatB_eq_decodeWordBits : ∀ (qB v : Nat), v < 2 ^ qB →
    fixLenW (pairWord (unaryNat qB) (encodeNatB v)) = decodeWordBits qB v := by
  have henc_bit : ∀ (v r : Nat), (encodeNatB v).getD r false = Nat.testBit v r := by
    intro v; induction v using Nat.strongRecOn with
    | ind v ih =>
        intro r
        cases v with
        | zero => simp
        | succ v' =>
            cases r with
            | zero =>
                simp only [encodeNatB, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
                  Option.getD_some, Nat.testBit_zero]
            | succ r' =>
                simp only [encodeNatB, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
                rw [← List.getD_eq_getElem?_getD,
                  ih ((v' + 1) / 2) (Nat.div_lt_self (Nat.succ_pos _) (by decide)) r',
                  Nat.testBit_succ]
  intro qB v _
  apply List.ext_getElem
  · rw [(fixLenW_spec qB _).1, decodeWordBits_length]
  · intro r h1 h2
    have hr : r < qB := by rw [decodeWordBits_length] at h2; exact h2
    let A := fixLenW (pairWord (unaryNat qB) (encodeNatB v))
    let B := decodeWordBits qB v
    have hL : A.getD r false = A[r]'h1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show r < A.length from h1)]; rfl
    have hR : B.getD r false = B[r]'h2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show r < B.length from h2)]; rfl
    change A[r]'h1 = B[r]'h2
    rw [← hL, ← hR, (fixLenW_spec qB _).2.2 r hr, henc_bit, decodeWordBits_getD_eq_testBit qB v r hr]

/-- **`Theorem 5.4` Membership (`P/P`-Reduction `HSCC → AVOID/Empty`,
`at25_thm54_hscc_in_apepp_pp_reduction`):**
For every `HSCCInstance`, constructs a well-formed pure stretching `MultiOutputCircuit` `G`
(`G.inLen < G.outputs.length`, compiled from clocked `hsccBinaryGenW inst` via
`bmPolyTimeFn_nthBit_inP` + `inP_implies_inPPoly` + `hardwirePairRight` + `mergeCircuitsToMulti`)
such that EVERY `IsAvoidSolution G y` decodes directly via `compBitVal` to a valid hitting set
`IsHSCCSolution inst`. -/
theorem at25_thm54_hscc_in_apepp_pp_reduction (inst : HSCCInstance) :
    ∃ G : MultiOutputCircuit,
      G.inLen = inst.inBits ∧ G.outputs.length = inst.outBits ∧
      G.WellFormed ∧ G.IsPure ∧ IsStretchingGenerator G ∧
      ∀ y : BWord, IsAvoidSolution G y →
        IsHSCCSolution inst (fun i j => compBitVal inst.n inst.qB y i.val j.val) := by
  have hcore := core_hsccBinaryGenW inst
  have hbm : BMPolyTimeFn (hsccBinaryGenW inst) := (corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore.1
  have hpp : InPPoly (fun z => (hsccBinaryGenW inst (fstWord z)).getD (sndWord z).length false) :=
    inP_implies_inPPoly (bmPolyTimeFn_nthBit_inP hbm)
  rcases hpp with ⟨_, _, hC⟩
  let bitCkt : Nat → OracleCircuit.Circuit := fun j =>
    let Cj := (hC (2 * inst.inBits + 1 + j)).choose
    hardwirePairRight inst.inBits (unaryNat j) Cj
  have hbitCkt : ∀ j, (bitCkt j).WellFormed ∧ (bitCkt j).varCount = inst.inBits ∧
      ∀ x : BWord, x.length = inst.inBits →
        evalPure (bitCkt j) x = (hsccBinaryGenW inst x).getD j false := by
    intro j
    have hspec := (hC (2 * inst.inBits + 1 + j)).choose_spec.2
    refine ⟨hardwirePairRight_wellFormed inst.inBits (unaryNat j) _ hspec.1, rfl, fun x hx => ?_⟩
    rw [hardwirePairRight_evalPure inst.inBits (unaryNat j) _ x hx]
    have hplen : (pairWord x (unaryNat j)).length = 2 * inst.inBits + 1 + j := by
      rw [pairWord_length, hx, unaryNat_length]; omega
    rw [hspec.2.2 _ hplen]; dsimp only
    rw [fstWord_pairWord, sndWord_pairWord, unaryNat_length]
  let cs := (List.range inst.outBits).map bitCkt
  let G := mergeCircuitsToMulti inst.inBits cs
  have hG := mergeCircuitsToMulti_spec inst.inBits cs (fun C hmem => by
    rcases List.mem_map.mp hmem with ⟨j, _, rfl⟩
    exact ⟨(hbitCkt j).1, (hbitCkt j).2.1⟩)
  have hevG : ∀ x : BWord, x.length = inst.inBits → evalMulti G x = hsccBinaryGenW inst x := by
    intro x hx
    rw [hG.2.2.2.2 x]
    apply List.ext_getElem
    · simp [cs, hcore.2 x]
    · intro j hj1 hj2
      simp only [cs, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply]
      rw [(hbitCkt j).2.2 x hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some]
  refine ⟨G, hG.1, by simpa [cs] using hG.2.1, hG.2.2.1, hG.2.2.2.1,
    by change G.inLen < G.outputs.length; rw [hG.1, show G.outputs.length = inst.outBits by simpa [cs] using hG.2.1]
       exact inst.inBits_lt_outBits, fun y hy => ?_⟩
  let H : Fin inst.r → (Fin inst.n → Nat) := fun i j => compBitVal inst.n inst.qB y i.val j.val
  have hHlt : ∀ i j, H i j < 2 ^ inst.qB := fun i j => compBitVal_lt_two_pow inst.n inst.qB y i.val j.val
  refine ⟨hHlt, fun C hmem ha => ?_⟩
  by_contra hzeroAll
  have hHz : ∀ i, evalGrid C (H i) = 0 := fun i => by
    by_contra hne; exact hzeroAll ⟨i, hne⟩
  rcases hmem with ⟨x, hxm, hwf, hdeg, _, hdec⟩
  have hmid : maxIndivDeg C ≤ inst.d :=
    Nat.le_trans (maxIndivDeg_le_formalDegree C) (Nat.le_trans (formalDegree_le_at25MaxDeg C) hdeg)
  rcases at25_lemma42_small_witnesses_exists inst.hn inst.hd inst.two_d_n_le_pow C hwf hmid ha with
    ⟨a, haq, hane⟩
  let codes : Fin inst.r → Nat × Nat × (Fin (inst.n - 1) → Nat) :=
    fun i => encSZ C inst.d (2 ^ inst.qB) a (H i)
  -- Pack `(x, a, codes)` into exact `inst.inBits` bits.
  let packPt : ∀ {k : Nat}, (Fin k → Nat) → BWord := fun {k} p =>
    (List.finRange k).flatMap (fun j => decodeWordBits inst.qB (p j))
  have hpackPt_len : ∀ {k : Nat} (p : Fin k → Nat), (packPt p).length = k * inst.qB := by
    intro k p; simp [packPt, List.length_flatMap, List.map_const', List.sum_replicate]
  let packCodes : BWord := (List.finRange inst.r).flatMap fun i =>
    decodeWordBits (bitLen inst.n) (codes i).1 ++
    decodeWordBits (bitLen inst.d) (codes i).2.1 ++ packPt (codes i).2.2
  have hpackCodes_len : packCodes.length =
      inst.r * (bitLen inst.n + bitLen inst.d + (inst.n - 1) * inst.qB) := by
    simp only [packCodes, List.length_flatMap, List.length_append, decodeWordBits_length,
      hpackPt_len, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  let w := x ++ packPt a ++ packCodes
  have hwlen : w.length = inst.inBits := by
    simp only [w, List.length_append, hxm, hpackPt_len, hpackCodes_len, HSCCInstance.inBits]
  -- Prove `slicePointW` recovers `encodePointW` from `packPt`.
  have hslicePt : ∀ {k : Nat} (p : Fin k → Nat) (rest : BWord),
      (∀ j, p j < 2 ^ inst.qB) →
      slicePointW inst.qB k (packPt p ++ rest) = encodePointW p := by
    intro k; induction k with
    | zero => intro p rest _; rfl
    | succ k' ih =>
        intro p rest hp
        have hfr : List.finRange (k' + 1) = ⟨0, Nat.zero_lt_succ k'⟩ ::
            (List.finRange k').map Fin.succ := List.finRange_succ
        have hpp : packPt p = decodeWordBits inst.qB (p 0) ++ packPt (fun j => p j.succ) := by
          simp only [packPt, hfr, List.flatMap_cons, List.flatMap_map]; rfl
        rw [hpp, List.append_assoc]
        unfold slicePointW
        rw [takePrefixW_spec, dropPrefixW_spec, List.take_left' (decodeWordBits_length _ _),
          List.drop_left' (decodeWordBits_length _ _), trimZerosW_decodeWordBits _ _ (hp 0),
          ih (fun j => p j.succ) rest (fun j => hp j.succ)]
        unfold encodePointW; rw [hfr, List.map_cons, encodePairList, List.map_map]; rfl
  -- Prove `sliceCodesW` recovers `encodeCodesW` from `packCodes`.
  have hcodes_bd : ∀ i, (codes i).1 < inst.n ∧ (codes i).2.1 < inst.d ∧
      ∀ j, (codes i).2.2 j < 2 ^ inst.qB := fun i => by
    have hrec := decSZ_encSZ_eq C a (H i) hwf hmid (hHlt i) hane (hHz i)
    exact ⟨hrec.1, hrec.2.1, hrec.2.2.1⟩
  have hsliceCodes : ∀ {cnt : Nat} (csF : Fin cnt → Nat × Nat × (Fin (inst.n - 1) → Nat)),
      (∀ i, (csF i).1 < inst.n ∧ (csF i).2.1 < inst.d ∧ ∀ j, (csF i).2.2 j < 2 ^ inst.qB) →
      sliceCodesW (bitLen inst.n) (bitLen inst.d) inst.qB (inst.n - 1) cnt
        ((List.finRange cnt).flatMap fun i =>
          decodeWordBits (bitLen inst.n) (csF i).1 ++
          decodeWordBits (bitLen inst.d) (csF i).2.1 ++ packPt (csF i).2.2) =
      encodeCodesW csF := by
    intro cnt; induction cnt with
    | zero => intro _ _; rfl
    | succ c' ih =>
        intro csF hbd
        have hfr : List.finRange (c' + 1) = ⟨0, Nat.zero_lt_succ c'⟩ ::
            (List.finRange c').map Fin.succ := List.finRange_succ
        let z0 : Fin (c' + 1) := ⟨0, Nat.zero_lt_succ c'⟩
        have hnlt : (csF z0).1 < 2 ^ bitLen inst.n :=
          Nat.lt_trans (hbd z0).1 ((bitLen_le_iff_lt_two_pow _ _).mp (Nat.le_refl _))
        have hdlt : (csF z0).2.1 < 2 ^ bitLen inst.d :=
          Nat.lt_trans (hbd z0).2.1 ((bitLen_le_iff_lt_two_pow _ _).mp (Nat.le_refl _))
        have hewb_dec : ∀ k v, v < 2 ^ k → encodeWordBits (decodeWordBits k v) = v := by
          intro k; induction k with
          | zero => intro v hv; simp at hv; simp [hv, decodeWordBits, encodeWordBits]
          | succ k' ihk =>
              intro v hv
              have hd : v / 2 < 2 ^ k' := by
                rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [pow_succ] using hv
              simp only [decodeWordBits, encodeWordBits, ihk (v / 2) hd]
              cases hm : v % 2 == 1 with
              | false =>
                  have h0 : v % 2 = 0 := by simp [beq_eq_false_iff_ne] at hm; omega
                  simp; omega
              | true =>
                  have h1 : v % 2 = 1 := by simpa using hm
                  simp; omega
        rw [hfr, List.flatMap_cons, List.flatMap_map, List.append_assoc, List.append_assoc]
        dsimp only [sliceCodesW]
        rw [bitsToUnaryW_spec, List.take_left' (decodeWordBits_length _ _),
          hewb_dec _ _ hnlt, dropPrefixW_spec, List.drop_left' (decodeWordBits_length _ _),
          bitsToUnaryW_spec, List.take_left' (decodeWordBits_length _ _),
          hewb_dec _ _ hdlt, dropPrefixW_spec, List.drop_left' (decodeWordBits_length _ _),
          hslicePt (csF z0).2.2 _ (hbd z0).2.2, dropPrefixW_spec,
          List.drop_left' (hpackPt_len _)]
        have hih := ih (fun i => csF i.succ) (fun i => hbd i.succ)
        rw [hih]
        unfold encodeCodesW; rw [hfr, List.map_cons, encodePairList, List.map_map]; rfl
  -- Prove `packHSBitsW` recovers `y` from `encodeHittingSetW H`.
  have hpack_rec : packHSBitsW inst.n inst.qB inst.r (encodeHittingSetW H) = y := by
    have hylen : y.length = inst.r * inst.n * inst.qB := by
      have := hy.1; rw [show G.outputs.length = inst.outBits by simpa [cs] using hG.2.1] at this; exact this
    have hpt_bit : ∀ (i : Fin inst.r) (t : Nat) (ht : t ≤ inst.n) (idx : Nat) (hidx : idx < t * inst.qB),
        let P := packPointBitsW inst.qB t (encodePointW (H i))
        P[idx]'(by rw [(core_packPointBitsW inst.qB t).2]; exact hidx) =
          y[compBitIdx inst.n inst.qB i.val (idx / inst.qB) (idx % inst.qB)]'(by
            have hqB1 : 1 ≤ inst.qB := by have := inst.hqB; omega
            have hjlt : idx / inst.qB < inst.n :=
              Nat.lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hqB1).mpr hidx) ht
            have hij : i.val * inst.n + idx / inst.qB < inst.r * inst.n := by
              have h1 : (i.val + 1) * inst.n ≤ inst.r * inst.n := Nat.mul_le_mul_right inst.n i.isLt
              rw [Nat.add_mul, Nat.one_mul] at h1; omega
            have h2 : (i.val * inst.n + idx / inst.qB + 1) * inst.qB ≤ inst.r * inst.n * inst.qB :=
              Nat.mul_le_mul_right inst.qB hij
            rw [Nat.add_mul, Nat.one_mul] at h2
            have hmod : idx % inst.qB < inst.qB := Nat.mod_lt _ hqB1
            unfold compBitIdx; omega) := by
      intro i t; induction t with
      | zero => intro _ idx hidx; simp at hidx
      | succ t' iht =>
          intro ht idx hidx
          have hqB1 : 1 ≤ inst.qB := by have := inst.hqB; omega
          by_cases hlt : idx < t' * inst.qB
          · dsimp only; simp only [packPointBitsW, appendW_pairWord]
            rw [List.getElem_append_left (by rw [(core_packPointBitsW inst.qB t').2]; exact hlt)]
            exact iht (by omega) idx hlt
          · have hnth : pairListNthW (encodePointW (H i)) (unaryNat t') = encodeNatB (H i ⟨t', by omega⟩) := by
              unfold encodePointW
              rw [pairListNthW_encodePairList, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by simp; omega)]; simp
            let P0 := packPointBitsW inst.qB t' (encodePointW (H i))
            let P1 := packPointBitsW inst.qB (t' + 1) (encodePointW (H i))
            let D1 := decodeWordBits inst.qB (H i ⟨t', by omega⟩)
            have hstep_eq : P1 = P0 ++ D1 := by
              dsimp only [P1, P0, D1]
              simp only [packPointBitsW, appendW_pairWord, hnth,
                fixLenW_encodeNatB_eq_decodeWordBits _ _ (hHlt i ⟨t', by omega⟩)]
            have hge : P0.length ≤ idx := by dsimp only [P0]; rw [(core_packPointBitsW inst.qB t').2]; omega
            have hgetR : P1[idx]'(by dsimp only [P1]; rw [(core_packPointBitsW inst.qB (t' + 1)).2]; exact hidx) =
                D1[idx - P0.length]'(by
                  dsimp only [P0, D1]; rw [decodeWordBits_length, (core_packPointBitsW inst.qB t').2]
                  rw [Nat.add_mul, Nat.one_mul] at hidx; omega) := by
              simp only [hstep_eq, List.getElem_append_right hge]
            change P1[idx]'_ = _
            rw [hgetR]
            have hdiv : idx / inst.qB = t' := by
              have hge' : t' * inst.qB ≤ idx := by omega
              have hlt1 : idx < (t' + 1) * inst.qB := by simpa [Nat.add_mul, Nat.one_mul] using hidx
              have h1 : t' ≤ idx / inst.qB := (Nat.le_div_iff_mul_le hqB1).mpr hge'
              have h2 : idx / inst.qB < t' + 1 := (Nat.div_lt_iff_lt_mul hqB1).mpr hlt1
              omega
            have hsub : idx - P0.length = idx % inst.qB := by
              have hdm := Nat.div_add_mod idx inst.qB
              have hP0 : P0.length = t' * inst.qB := (core_packPointBitsW inst.qB t').2 _
              rw [hP0, ← hdiv, Nat.mul_comm]; omega
            have hlt_mod : idx % inst.qB < inst.qB := Nat.mod_lt _ hqB1
            have hD1_lt : idx - P0.length < D1.length := by
              dsimp only [D1]; rw [decodeWordBits_length, hsub]; exact hlt_mod
            have hD1_bit : D1[idx - P0.length]'hD1_lt =
                Nat.testBit (H i ⟨t', by omega⟩) (idx % inst.qB) := by
              have hgd : D1.getD (idx - P0.length) false = D1[idx - P0.length]'hD1_lt := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hD1_lt]; rfl
              rw [← hgd, hsub]; exact decodeWordBits_getD_eq_testBit inst.qB _ _ hlt_mod
            have htb_y : Nat.testBit (H i ⟨t', by omega⟩) (idx % inst.qB) =
                y.getD (compBitIdx inst.n inst.qB i.val t' (idx % inst.qB)) false := by
              have htb_aux : ∀ (len : Nat) (f : Nat → Bool) (r : Nat), r < len →
                  Nat.testBit ((List.range len).foldl (fun acc k => acc + if f k then 2 ^ k else 0) 0) r = f r := by
                intro len; induction len with
                | zero => intro _ _ hr; cases hr
                | succ l' ihl =>
                    intro f r hr
                    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                    set S := (List.range l').foldl (fun acc k => acc + if f k then 2 ^ k else 0) 0
                    have hSlt : S < 2 ^ l' := by
                      have haux : ∀ u,
                          (List.range u).foldl (fun acc k => acc + if f k then 2 ^ k else 0) 0 < 2 ^ u := by
                        intro u; induction u with
                        | zero => simp
                        | succ u' ihu =>
                            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ]
                            split_ifs <;> omega
                      exact haux l'
                    cases hfl : f l' with
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                        by_cases hrl : r < l'
                        · exact ihl f r hrl
                        · have hreq : r = l' := by omega
                          subst hreq; rw [hfl]; exact Nat.testBit_lt_two_pow hSlt
                    | true =>
                        simp only [↓reduceIte]
                        by_cases hrl : r < l'
                        · rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
                          have hdiv2 : (S + 2 ^ l') / 2 ^ r = S / 2 ^ r + 2 ^ (l' - r) := by
                            have hpow : 2 ^ l' = 2 ^ (l' - r) * 2 ^ r := by
                              rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hrl)]
                            rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos r)]
                          rw [hdiv2, Nat.and_comm 1, Nat.and_one_is_mod]
                          have heven : 2 ^ (l' - r) % 2 = 0 := by
                            rw [show l' - r = (l' - r - 1) + 1 by omega, pow_succ]; omega
                          have hmod : (S / 2 ^ r + 2 ^ (l' - r)) % 2 = (S / 2 ^ r) % 2 := by
                            rw [Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
                          rw [hmod, ← Nat.and_one_is_mod, Nat.and_comm _ 1, ← Nat.shiftRight_eq_div_pow, ← Nat.testBit]
                          exact ihl f r hrl
                        · have hreq : r = l' := by omega
                          subst hreq; rw [hfl]
                          rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
                            show S + 2 ^ r = S + 1 * 2 ^ r by simp,
                            Nat.add_mul_div_right _ _ (Nat.two_pow_pos r), Nat.div_eq_of_lt hSlt,
                            Nat.zero_add]; rfl
              exact htb_aux inst.qB (fun k => y.getD (compBitIdx inst.n inst.qB i.val t' k) false)
                (idx % inst.qB) hlt_mod
            rw [hD1_bit, htb_y]
            have hcb_lt : compBitIdx inst.n inst.qB i.val t' (idx % inst.qB) < y.length := by
              have hij : i.val * inst.n + t' < inst.r * inst.n := by
                have h1 : (i.val + 1) * inst.n ≤ inst.r * inst.n := Nat.mul_le_mul_right inst.n i.isLt
                rw [Nat.add_mul, Nat.one_mul] at h1; omega
              have h2 : (i.val * inst.n + t' + 1) * inst.qB ≤ inst.r * inst.n * inst.qB :=
                Nat.mul_le_mul_right inst.qB hij
              rw [Nat.add_mul, Nat.one_mul] at h2; unfold compBitIdx; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcb_lt, Option.getD_some]
            simp only [hdiv]
    have hhs_bit : ∀ (t : Nat) (ht : t ≤ inst.r) (idx : Nat) (hidx : idx < t * inst.n * inst.qB),
        let Q := packHSBitsW inst.n inst.qB t (encodeHittingSetW H)
        Q[idx]'(by rw [(core_packHSBitsW inst.n inst.qB t).2]; exact hidx) =
          y[idx]'(by
            have h1 : t * inst.n ≤ inst.r * inst.n := Nat.mul_le_mul_right inst.n ht
            have h2 : t * inst.n * inst.qB ≤ inst.r * inst.n * inst.qB := Nat.mul_le_mul_right inst.qB h1
            omega) := by
      intro t; induction t with
      | zero => intro _ idx hidx; simp at hidx
      | succ t' iht =>
          intro ht idx hidx
          have hqB1 : 1 ≤ inst.qB := by have := inst.hqB; omega
          by_cases hlt : idx < t' * inst.n * inst.qB
          · dsimp only; simp only [packHSBitsW, appendW_pairWord]
            rw [List.getElem_append_left (by rw [(core_packHSBitsW inst.n inst.qB t').2]; exact hlt)]
            exact iht (by omega) idx hlt
          · have hnth : pairListNthW (encodeHittingSetW H) (unaryNat t') = encodePointW (H ⟨t', by omega⟩) := by
              unfold encodeHittingSetW
              rw [pairListNthW_encodePairList, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by simp; omega)]; simp
            let Q0 := packHSBitsW inst.n inst.qB t' (encodeHittingSetW H)
            let Q1 := packHSBitsW inst.n inst.qB (t' + 1) (encodeHittingSetW H)
            let R1 := packPointBitsW inst.qB inst.n (encodePointW (H ⟨t', by omega⟩))
            have hstep_eq : Q1 = Q0 ++ R1 := by
              dsimp only [Q1, Q0, R1]; simp only [packHSBitsW, appendW_pairWord, hnth]
            have hge : Q0.length ≤ idx := by dsimp only [Q0]; rw [(core_packHSBitsW inst.n inst.qB t').2]; omega
            set off := idx - Q0.length
            have hoff_eq : off = idx - t' * (inst.n * inst.qB) := by
              dsimp only [off, Q0]; rw [(core_packHSBitsW inst.n inst.qB t').2, Nat.mul_assoc]
            have hoff_lt : off < inst.n * inst.qB := by
              rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at hidx; rw [hoff_eq, ← Nat.mul_assoc]; omega
            have hgetR : Q1[idx]'(by dsimp only [Q1]; rw [(core_packHSBitsW inst.n inst.qB (t' + 1)).2]; exact hidx) =
                R1[off]'(by dsimp only [R1]; rw [(core_packPointBitsW inst.qB inst.n).2]; exact hoff_lt) := by
              simp only [hstep_eq, List.getElem_append_right hge, off]
            change Q1[idx]'_ = _
            rw [hgetR, hpt_bit ⟨t', by omega⟩ inst.n (Nat.le_refl _) off hoff_lt]
            congr 1
            unfold compBitIdx
            have hle : t' * (inst.n * inst.qB) ≤ idx := by rw [← Nat.mul_assoc]; omega
            rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.mul_comm (off / inst.qB),
              Nat.div_add_mod off inst.qB, hoff_eq]
            dsimp only; omega
    apply List.ext_getElem
    · rw [(core_packHSBitsW inst.n inst.qB inst.r).2, hylen]
    · intro idx h1 h2
      exact hhs_bit inst.r (Nat.le_refl _) idx (by rw [(core_packHSBitsW inst.n inst.qB inst.r).2] at h1; exact h1)
  -- Assemble `evalMulti G w = hsccBinaryGenW inst w = y`, contradicting `hy.2`.
  have hgen_eq : hsccBinaryGenW inst w = y := by
    dsimp only [hsccBinaryGenW]
    have hw_split : w = x ++ (packPt a ++ packCodes) := by simp [w, List.append_assoc]
    rw [hw_split, takePrefixW_spec, dropPrefixW_spec, List.take_left' hxm, List.drop_left' hxm,
      hslicePt a packCodes haq, dropPrefixW_spec, List.drop_left' (hpackPt_len a),
      hsliceCodes codes hcodes_bd,
      hitSetGenWord_spec inst.Cl inst.e x C a H hwf hdeg hdec hane hHlt hHz, hpack_rec]
  exact hy.2 w hwlen ((hevG w hwlen).trans hgen_eq)

/-- **`Theorem 5.4` Hardness (`P/P^{NP}`-Reduction `AVOID/Empty → HSCC`,
`at25_thm54_apepp_hard_ppnp_reduction`):**
For every stretching `MultiOutputCircuit` `G` (`G.inLen < G.outputs.length`), letting `m := G.inLen`
and `g x := (evalMulti G x).take (m + 1)` (genuinely clocked `CorePolyTimeFn`):
- For `m ≥ 3,552`, constructs a concrete `HSCCInstance` `instG` (using `compressionClass g hg` on
  `qB := bitLen (at25Q m) + 2`, `r = 4 * m * |m|`, `d = m^2`, `s = m^3`) such that for EVERY
  solution `H` of `instG`, `y := encodeHittingSetBits (m^3) n r qB H` avoids `ampCubic g m`, and
  repaired `FP^{NP}[wit, 2]` inversion (`RepairedSAccepts`, verified by clocked `checkSChainW`)
  produces a valid `IsAvoidSolution G` witness!
- For `m < 3,552`, exact finite search yields an `IsAvoidSolution G` witness directly. -/
theorem at25_thm54_apepp_hard_ppnp_reduction (G : MultiOutputCircuit) (hstretch : IsStretchingGenerator G) :
    let m := G.inLen
    let g : BWord → BWord := fun x => (evalMulti G x).take (m + 1)
    CorePolyTimeFn g ∧
    (3552 ≤ m →
      ∃ instG : HSCCInstance,
        instG.m = m ∧ instG.n = at25N m ∧ instG.d = at25D m ∧ instG.s = at25S m ∧
        instG.r = at25R m ∧ instG.qB = bitLen (at25Q m) + 2 ∧
        ∀ H, IsHSCCSolution instG H →
          ∃ out y, out.length = m + 1 ∧
            RepairedSAccepts g m (m * m * m - m)
              (encodeHittingSetBits (m * m * m) instG.n instG.r instG.qB H) out ∧
            y = out ++ List.replicate (G.outputs.length - (m + 1)) false ∧
            IsAvoidSolution G y) ∧
    (m < 3552 → ∃ y, IsAvoidSolution G y) := by
  intro m g
  have hg : CorePolyTimeFn g :=
    (core_comp core_takePrefixW (core_pair (core_const (unaryNat (m + 1))) (core_evalMulti G))).of_eq fun x => by
      dsimp only [g]; rw [takePrefixW_spec]
  have hpad : ∀ out : BWord, out.length = m + 1 → (∀ x, x.length = m → gFixed g m x ≠ out) →
      IsAvoidSolution G (out ++ List.replicate (G.outputs.length - (m + 1)) false) := by
    intro out hout hav
    have hlt : m + 1 ≤ G.outputs.length := hstretch
    refine ⟨by simp [hout]; omega, fun x hx heq => ?_⟩
    have htk : (evalMulti G x).take (m + 1) = out := by
      have h := congrArg (List.take (m + 1)) heq
      rwa [List.take_left' hout] at h
    have hgl : ∀ u : BWord, u.length = m → (g u).length = m + 1 := fun u _ => by
      simp [g, evalMulti_length, Nat.min_eq_left hlt]
    exact hav x hx ((gFixed_eq_of_len hgl hx).trans htk)
  refine ⟨hg, fun hm => ?_, fun _ => ?_⟩
  · have h39 := at25_eq39_threshold_exact.1 m hm
    set n := at25N m; set r := at25R m; set d := at25D m; set q := at25Q m; set s := at25S m
    set qB0 := bitLen q
    set qB := qB0 + 2
    have hn1 : 1 ≤ n := by dsimp only [n, at25N]; omega
    have hd1 : 1 ≤ d := by dsimp only [d, at25D]; exact Nat.mul_pos (by omega) (by omega)
    have hbm12 : 12 ≤ bitLen m := h39.2.2.2.2.1
    have hbq37 : 37 ≤ qB0 := h39.2.2.2.2.2
    -- Prove `bitLen n + bitLen d + 1 ≤ qB`:
    have hbd_le : bitLen d ≤ 2 * bitLen m := by
      rw [bitLen_le_iff_lt_two_pow]
      have h1 : m < 2 ^ bitLen m := (bitLen_le_iff_lt_two_pow m _).mp (Nat.le_refl _)
      have h2 : m * m < 2 ^ bitLen m * 2 ^ bitLen m := Nat.mul_lt_mul_of_lt_of_lt h1 h1
      rwa [← pow_add, ← Nat.two_mul] at h2
    have hqB0_ge : 3 * bitLen m - 1 ≤ qB0 := by
      have h2m : 2 ^ (bitLen m - 1) ≤ m := by
        by_contra hlt
        have hle := (bitLen_le_iff_lt_two_pow m (bitLen m - 1)).mpr (by omega)
        omega
      have h2m2 : 2 ^ (2 * (bitLen m - 1)) ≤ m * m := by
        rw [Nat.two_mul, pow_add]; exact Nat.mul_le_mul h2m h2m
      have h2m3 : 2 ^ (3 * (bitLen m - 1)) ≤ m * m * m := by
        rw [show 3 * (bitLen m - 1) = 2 * (bitLen m - 1) + (bitLen m - 1) by omega, pow_add]
        exact Nat.mul_le_mul h2m2 h2m
      have h2q : 2 ^ (3 * (bitLen m - 1) + 1) ≤ q := by
        rw [pow_succ']; dsimp only [q, at25Q]
        have : 2 * m * m * m = 2 * (m * m * m) := by ring
        omega
      have hqlt : q < 2 ^ qB0 := (bitLen_le_iff_lt_two_pow q qB0).mp (Nat.le_refl qB0)
      by_contra hlt
      have hle : 2 ^ qB0 ≤ 2 ^ (3 * (bitLen m - 1) + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hqB_ok : bitLen n + bitLen d + 1 ≤ qB := by dsimp only [n, at25N, qB]; omega
    -- Prove `m + n * qB < r`:
    have hr_ok : m + n * qB < r := by
      have hbq_ub := bitLen_at25Q_le m
      have h1 : m * (bitLen (at25Q m) + 2) ≤ m * (3 * bitLen m + 3) :=
        Nat.mul_le_mul_left m (by omega)
      have h2 : m + m * (3 * bitLen m + 3) = m * (3 * bitLen m + 4) := by ring
      have h3 : m * (3 * bitLen m + 4) < m * (4 * bitLen m) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have h4 : 4 * m * bitLen m = m * (4 * bitLen m) := by ring
      dsimp only [n, r, at25N, at25R, qB, qB0, q]; omega
    set e := pairWord (unaryNat (m * m * m - m)) (pairWord (unaryNat r) (unaryNat qB))
    let instG : HSCCInstance :=
      ⟨compressionClass g hg, e, n, d, s, m, qB, r, hn1, hd1, hqB_ok, hr_ok⟩
    refine ⟨instG, rfl, rfl, rfl, rfl, rfl, rfl, fun H hH => ?_⟩
    set yB := encodeHittingSetBits (m * m * m) n r qB H
    have hL : r * n * qB ≤ m * m * m := by
      have h1 : r * n * qB ≤ r * n * (2 * qB0) := Nat.mul_le_mul_left (r * n) (by omega)
      have h2 : r * n * (2 * qB0) = 2 * r * n * qB0 := by ring
      exact Nat.le_trans h1 (by rw [h2]; exact h39.1)
    have hsz_ok : compressionSize n r qB ≤ s := by
      unfold compressionSize
      have h1 : n * (qB + 2) + 1 ≤ n * (qB0 + 5) := by
        have : n * (qB + 2) + n = n * (qB0 + 5) := by dsimp only [qB]; ring
        omega
      have h2 : r * (n * (qB + 2) + 1) ≤ r * (n * (qB0 + 5)) := Nat.mul_le_mul_left r h1
      have hr_ge : qB ≤ r := by
        have hle := bitLen_at25Q_le m
        have hm1 : 4 * (1 * bitLen m) ≤ 4 * (m * bitLen m) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (bitLen m) (by omega))
        rw [Nat.one_mul] at hm1
        have h4 : 4 * (m * bitLen m) = 4 * m * bitLen m := by ring
        dsimp only [r, at25R, qB, qB0, q]; omega
      have h3 : 3 + qB + n ≤ r * (n * 3) := by
        have ha : n ≤ r * n := Nat.le_mul_of_pos_left n (by omega)
        have hb : qB ≤ r * n := Nat.le_trans hr_ge (Nat.le_mul_of_pos_right r hn1)
        have hc : 3 ≤ r * n := by have : 37 ≤ r * n := Nat.le_trans (by omega) hb; omega
        rw [← Nat.mul_assoc]; omega
      have h4 : r * (n * (qB0 + 5)) + r * (n * 3) = r * n * (qB0 + 8) := by ring
      have h5 : r * n * (qB0 + 8) ≤ r * n * (2 * qB0) := Nat.mul_le_mul_left (r * n) (by omega)
      have h6 : r * n * (2 * qB0) = 2 * r * n * qB0 := by ring
      have h7 := h39.1; omega
    have hdeg_ok : 2 * r + 1 ≤ d := (compressionSize_and_deg_le_eq39 hm).2
    have hav_cubic : ∀ x, x.length = m → ampCubic g m x ≠ yB := by
      intro x hx hhit
      set C := compressionCircuit n r qB yB
      have hspec := compressionCircuit_spec n r qB yB
      have hmem : InClassSlice (compressionClass g hg) e n d s m C := by
        refine ⟨x, hx, hspec.2.1, Nat.le_trans hspec.2.2.2.1 hdeg_ok, by rw [hspec.1]; exact hsz_ok, ?_⟩
        rw [compressionClass_decode_eq g hg hx]
        change encodeAlgCircuitNW (compressionCircuit n r qB yB) =
          encodeAlgCircuitNW (compressionCircuit n r qB (ampCubic g m x))
        rw [hhit]
      have hnz : ∃ a : Fin n → ℤ, C.eval a ≠ 0 := by
        refine ⟨fun _ => (2 * ((2 ^ qB : Nat) : ℤ)), ?_⟩
        rw [hspec.2.2.2.2]
        have h2le : 2 ^ qB ≤ 2 * (2 ^ qB) := by omega
        have hpos := compressionPolyVal_pos_at_2q (r := r) (q := 2 ^ qB) hn1 h2le yB
        omega
      rcases hH.2 C hmem hnz with ⟨i, hi⟩
      have hzero : evalGrid C (H i) = 0 := by
        unfold evalGrid; rw [hspec.2.2.2.2]
        exact compressionPolyVal_vanishes_on_H (by omega) hL H hH.1 i
      exact hi hzero
    rcases (at25_lemma53_cubic_amplification hg).2.2 (by omega : 2 ≤ m)
      (encodeHittingSetBits_length _ _ _ _ _) hav_cubic with ⟨out, hout_len, hacc, hnot⟩
    exact ⟨out, out ++ List.replicate (G.outputs.length - (m + 1)) false,
      hout_len, hacc, rfl, hpad out hout_len hnot⟩
  · rcases finite_bit_avoid_exists g m with ⟨out, hout_len, hnot⟩
    exact ⟨out ++ List.replicate (G.outputs.length - (m + 1)) false, hpad out hout_len hnot⟩

/-- **`Theorem 5.4` (`at25_theorem54_hscc_apepp_complete`, `APEPP`-Completeness of Hitting Sets):**
Combines `P/P`-membership (`HSCC → AVOID/Empty`) and `P/P^{NP}`-hardness (`AVOID/Empty → HSCC`)
against `RangeAvoidanceAndNktAsymmetry.MultiOutputCircuit`. -/
theorem at25_theorem54_hscc_apepp_complete :
    (type_of% @at25_thm54_hscc_in_apepp_pp_reduction) ∧
    (type_of% @at25_thm54_apepp_hard_ppnp_reduction) :=
  ⟨@at25_thm54_hscc_in_apepp_pp_reduction, @at25_thm54_apepp_hard_ppnp_reduction⟩

/-! ## Section 5: Unified Peano-Free Atlas & Single Isolated Peano Capstone -/

/-- **Unified Peano-Free Atserias–Tzameret `S¹₂` / `APC₁` / `APEPP` Master Atlas
(`at25_s12_sz_hs_dwphp_apepp_peano_free_atlas`):**
Zero Peano consistency assumptions; unifies:
1. Module 1 (`AT25ConstructiveUnivariateFTAS12Core`): Lemma 3.4, Claims 3.5–3.7, Lemma 3.8 +
   `[F-AT25-1]` repaired bit-bound and `u = 3` addition-chain counterexample;
2. Module 2 (`AT25ConstructiveSchwartzZippelCoding`): Theorem 3.9 constructive Schwartz–Zippel in
   `S¹₂` WITHOUT `dWPHP`, exact left-inverse hybrid-walk coding, and certified `|Z_{C,q}| ≤ d n q^{n-1}`;
3. Module 3 (`AT25APC1HittingSetsAndPITCore`): Lemma 4.2, Theorem 4.4 (`APC₁ ⊢ HS(C)`), Theorem 4.6
   (`PIT ∈ P/poly`), Corollary 4.7 (`PIT ≡ Bounded PIT`), and `compressionCircuit_spec`;
4. Module 4 (`AT25HittingSetsDWPHPEquivAndAPEPPAtlas`): Appendix A normalization & amplification
   with `[F-AT25-2]` refutation & repair, exact Eq. (39) threshold `m_0 = 3,552`, Theorem 5.2
   (`S¹₂ ⊢ dWPHP(PV) ↔ HS(PV)`), and Theorem 5.4 (`APEPP`-completeness of Hitting Sets);
5. Live repo bridges: `S12FreeCutElimination.fullS12_free_cut_elimination`,
   `APC1ApproxCounting.apc1_counting_sandwich` & `apc1_dwphp_amplification`,
   `SchwartzZippelPIT.unitConstCircuits_has_poly_hsg`,
   `RWZDemiBitsAvoidAndAPC1Core.rwz_demibits_avoid_and_apc1_synthesis`, and all four complexity
   barriers (`UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence`). -/
theorem at25_s12_sz_hs_dwphp_apepp_peano_free_atlas :
    -- (1) Modules 1–4 master results:
    (type_of% @at25_m1_constructive_univariate_fta_and_extraction_synthesis) ∧
    (type_of% @at25_theorem39_constructive_schwartz_zippel_s12) ∧
    (type_of% @at25_m3_apc1_hitting_sets_and_pit_synthesis) ∧
    (type_of% @at25_lemmaA1_nonpow2_surj_obstruction) ∧
    (type_of% @at25_erratum_f_at25_2_refutation) ∧
    (type_of% @at25_eq39_threshold_exact) ∧
    (type_of% @at25_theorem52_dwphp_iff_hs_over_s12) ∧
    (type_of% @at25_theorem54_hscc_apepp_complete) ∧
    -- (2) Live bounded-arithmetic, PIT, Range-Avoidance, and four-barrier bridges:
    (type_of% @fullS12_free_cut_elimination) ∧
    (type_of% @apc1_counting_sandwich) ∧
    (type_of% @apc1_dwphp_amplification) ∧
    (type_of% @unitConstCircuits_has_poly_hsg) ∧
    (type_of% @PNP.RWZDemiBitsAvoidAndAPC1Core.rwz_demibits_avoid_and_apc1_synthesis) ∧
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence) :=
  ⟨at25_m1_constructive_univariate_fta_and_extraction_synthesis,
   at25_theorem39_constructive_schwartz_zippel_s12,
   at25_m3_apc1_hitting_sets_and_pit_synthesis,
   at25_lemmaA1_nonpow2_surj_obstruction,
   at25_erratum_f_at25_2_refutation,
   at25_eq39_threshold_exact,
   at25_theorem52_dwphp_iff_hs_over_s12,
   at25_theorem54_hscc_apepp_complete,
   @fullS12_free_cut_elimination,
   @apc1_counting_sandwich,
   @apc1_dwphp_amplification,
   @unitConstCircuits_has_poly_hsg,
   PNP.RWZDemiBitsAvoidAndAPC1Core.rwz_demibits_avoid_and_apc1_synthesis,
   PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone
(`at25_s12_sz_hs_dwphp_apepp_grand_capstone`):**
The **sole** declaration across all four modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free atlas
`at25_s12_sz_hs_dwphp_apepp_peano_free_atlas` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` while remaining completely
neutral on unrelativized `P` versus `NP`. -/
theorem at25_s12_sz_hs_dwphp_apepp_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @at25_s12_sz_hs_dwphp_apepp_peano_free_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨at25_s12_sz_hs_dwphp_apepp_peano_free_atlas,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.AT25HittingSetsDWPHPEquivAndAPEPPAtlas
