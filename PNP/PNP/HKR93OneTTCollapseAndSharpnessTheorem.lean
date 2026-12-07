/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HKR93SelfDiagonalizingECore

/-!
# General Collapse, `NP = co-NP` and `2-tt` Sharpness, and Kernel-Checked Witnesses

This module proves Flagship Theorems 2 and 3 accompanying Homer, Kurtz, and Royer (1993),
*"On 1-truth-table-hard languages"*, *Theoretical Computer Science* 115(2):383–389,
`doi:10.1016/0304-3975(93)90126-e`:

## Main Results

1. **General Complement-Closed Collapse (`hkr93_general_complement_closed_collapse`, Section 1):**
   - Verifies `ClosedUnderPDispatch` for `InE` and `InEXP` (`inE_closedUnderPDispatch`,
     `inEXP_closedUnderPDispatch`) and packages both the unrestricted `auxDiagLang`-closed collapse
     (`E`, `EXP`, and any super-polynomial complement-closed class) and the fixed-degree
     `ClosedUnderPDispatch` collapse (covering `PSPACE`, `Δ_k^P`, and `NP` under `NP = co-NP`).
2. **Concrete `InE`-Completeness and `P ⊊ E` Time-Hierarchy Separation (Section 2):**
   - Concrete universal linear-exponent halting language `boundedHaltE` proved `≤_m^p`-complete
     for `InE` (`boundedHaltE_mComplete_E`).
   - Concrete diagonal language `diagNotInP ∈ InE \ InP` (`diagNotInP_inE`, `diagNotInP_not_inP`),
     yielding `boundedHaltE_not_inP` and automatic nontriviality of every `≤_{1-tt}^p`-hard
     language for `InE` (`oneTT_hard_E_nontrivial`).
3. **Contrast 1 — Complement Closure Is Essential (`np_1tt_hard_collapse_iff_np_eq_conp`, Section 3):**
   - Concrete `InNP`-complete universal bounded-verification language `boundedHaltNP`
     (`boundedHaltNP_inNP`, `boundedHaltNP_mHard_NP`) and its complement `coBoundedHaltNP`, which
     is unconditionally `≤_{1-tt}^p`-hard for `InNP` (`coBoundedHaltNP_1ttHard_NP`).
   - Proves `inNP_closed_under_redM`, `inNP_branch_inP`, and the exact `NP = co-NP` equivalences:
     - `coBoundedHaltNP` is `≤_m^p`-hard for `InNP` iff `NP = co-NP`;
     - `ClosedUnderPDispatch InNP` holds iff `NP = co-NP`;
     - if every `≤_{1-tt}^p`-hard language for `InNP` is `≤_m^p`-hard for `InNP`, then `NP = co-NP`;
     - conversely, if `NP = co-NP`, then for every fixed degree `d`, every `≤_{1-tt}^{O(n^d)}`-hard
       language for `InNP` is `≤_m^p`-hard for `InNP`.
4. **Contrast 2 — Why `1-tt` Cannot Be Upgraded to `2-tt`
   (`twoTT_hard_strictly_weaker_than_m_hard_in_E`, Section 4):**
   - Constructs a language `h2SplitLang` via stagewise XOR-splitting diagonalization over
     `boundedHaltE` (`h2SplitLang (false :: u) = s u`, `h2SplitLang (true :: u) = xor (s u) (K u)`),
     proving unconditionally that `h2SplitLang` is **`≤_{2-tt}^p`-hard for `InE`** while **neither
     `≤_m^p`-hard nor `≤_{1-tt}^p`-hard for `InE`**.
   - Proves the algebraic 2-query truth-table obstructions (`twoTT_xor_no_single_query_factor`,
     `twoTT_and_no_single_query_factor`): neither `XOR` nor `AND` factors through any 1-query mode.
5. **Flagship Theorem 3 — Kernel-Checked `rfl`/`decide` Witnesses (Section 5):**
   - Exhaustively checks the HKR 4-mode cancellation law, the 2-query `XOR`/`AND` single-query
     obstructions, and concrete `WProg` executions of `auxDiagProg` on all four modes by
     `decide`/`rfl`.
-/

set_option autoImplicit false

namespace PNP.HKR93

/-! ## Section 1: Closure Properties of `InE`, `InEXP`, and General Collapse -/

/-- `InE` is closed under polynomial-time many-one pullbacks? Note: `InE` is NOT closed under
super-linear polynomial pullbacks (`|T x| = |x|^2` turns `2^{O(|T x|)}` into `2^{O(|x|^2)} ∈ EXP`);
`InEXP` IS closed under arbitrary `RedM`, while `InE` is closed under linear-length `RedM` (such
as `unaryPayload`). We record `inEXP_closedUnderPDispatch` directly and state the exact
linear-length pullback closure for `InE`. -/
theorem inEXP_closed_under_redM {A B : Lang} (hred : RedM A B) (hB : InEXP B) : InEXP A := by
  rcases hred with ⟨T, hT⟩
  rcases hB with ⟨pB, cB, kB, hpB⟩
  refine ⟨.comp pB T.prog, cB * (T.c + 2) ^ kB + T.c + 6, max (T.k + 1) ((T.k + 1) * kB),
    fun x => ?_⟩
  rcases T.halts x with ⟨sT, hsT⟩
  rcases hpB (T.fn x) with ⟨sB, hsB⟩
  have hsT_le := evalProg_steps_le hsT
  have hsB_le := evalProg_steps_le hsB
  have hlen := T.len_le x
  have hpoly : cB * ((T.fn x).length + 1) ^ kB ≤
      cB * (T.c + 2) ^ kB * (x.length + 1) ^ ((T.k + 1) * kB) :=
    poly_comp_bound hlen
  set K := max (T.k + 1) ((T.k + 1) * kB)
  set C := cB * (T.c + 2) ^ kB + T.c + 6
  have hpow1 : (x.length + 1) ^ T.k ≤ (x.length + 1) ^ K :=
    succ_pow_le_succ_pow x.length (by omega)
  have hpow2 : (x.length + 1) ^ ((T.k + 1) * kB) ≤ (x.length + 1) ^ K :=
    succ_pow_le_succ_pow x.length (le_max_right _ _)
  have hpow0 : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow K _ (Nat.succ_pos _)
  have hlin : x.length + 1 ≤ (x.length + 1) ^ K := by
    simpa using succ_pow_le_succ_pow x.length (show 1 ≤ K by omega)
  have hT_exp : sT ≤ 2 ^ ((T.c + 1) * (x.length + 1) ^ K) := by
    have ha : sT ≤ T.c * (x.length + 1) ^ K :=
      le_trans hsT_le (Nat.mul_le_mul_left T.c hpow1)
    have hb : T.c * (x.length + 1) ^ K ≤ 2 ^ (T.c * (x.length + 1) ^ K) * 2 ^ ((x.length + 1) ^ K) := by
      have hc1 : T.c ≤ 2 ^ (T.c * (x.length + 1) ^ K) :=
        le_trans (le_two_pow T.c) (Nat.pow_le_pow_right (by decide) (by nlinarith))
      have hc2 : (x.length + 1) ^ K ≤ 2 ^ ((x.length + 1) ^ K) := le_two_pow _
      exact Nat.mul_le_mul hc1 hc2
    have hmul : 2 ^ (T.c * (x.length + 1) ^ K) * 2 ^ ((x.length + 1) ^ K) =
        2 ^ ((T.c + 1) * (x.length + 1) ^ K) := by
      rw [← Nat.pow_add]; ring_nf
    omega
  have hB_exp : sB ≤ 2 ^ (cB * (T.c + 2) ^ kB * (x.length + 1) ^ K) := by
    have h1 : cB * ((T.fn x).length + 1) ^ kB ≤ cB * (T.c + 2) ^ kB * (x.length + 1) ^ K :=
      le_trans hpoly (Nat.mul_le_mul_left _ hpow2)
    exact le_trans hsB_le (Nat.pow_le_pow_right (by decide) h1)
  have htot : 1 + sT + sB ≤ 2 ^ (C * (x.length + 1) ^ K) := by
    have hge1 : (T.c + 1) * (x.length + 1) ^ K + 2 ≤ C * (x.length + 1) ^ K := by
      have : C * (x.length + 1) ^ K =
          cB * (T.c + 2) ^ kB * (x.length + 1) ^ K + (T.c + 1) * (x.length + 1) ^ K +
            5 * (x.length + 1) ^ K := by ring
      omega
    have hge2 : cB * (T.c + 2) ^ kB * (x.length + 1) ^ K + 2 ≤ C * (x.length + 1) ^ K := by
      have : C * (x.length + 1) ^ K =
          cB * (T.c + 2) ^ kB * (x.length + 1) ^ K + (T.c + 6) * (x.length + 1) ^ K := by ring
      nlinarith
    have h1 : 4 * 2 ^ ((T.c + 1) * (x.length + 1) ^ K) ≤ 2 ^ (C * (x.length + 1) ^ K) := by
      have : 4 * 2 ^ ((T.c + 1) * (x.length + 1) ^ K) = 2 ^ ((T.c + 1) * (x.length + 1) ^ K + 2) := by
        rw [Nat.pow_add]; ring
      rw [this]; exact Nat.pow_le_pow_right (by decide) hge1
    have h2 : 4 * 2 ^ (cB * (T.c + 2) ^ kB * (x.length + 1) ^ K) ≤ 2 ^ (C * (x.length + 1) ^ K) := by
      have : 4 * 2 ^ (cB * (T.c + 2) ^ kB * (x.length + 1) ^ K) =
          2 ^ (cB * (T.c + 2) ^ kB * (x.length + 1) ^ K + 2) := by
        rw [Nat.pow_add]; ring
      rw [this]; exact Nat.pow_le_pow_right (by decide) hge2
    have hpos : 1 ≤ 2 ^ ((T.c + 1) * (x.length + 1) ^ K) := Nat.one_le_pow _ 2 (by decide)
    omega
  refine ⟨1 + sT + sB, ?_⟩
  have hev := evalProg_comp (evalProg_at_used hsT) (evalProg_at_used hsB) htot
  simpa [hT x] using hev

/-- `InEXP` is closed under `InP`-guarded conditional branching. -/
theorem inEXP_branch_inP {P A B : Lang} (hP : InP P) (hA : InEXP A) (hB : InEXP B) :
    InEXP (fun w => if P w then A w else B w) := by
  rcases inE_subset_inEXP (inP_subset_inE hP) with ⟨pP, cP, kP, hpP⟩
  rcases hA with ⟨pA, cA, kA, hpA⟩
  rcases hB with ⟨pB, cB, kB, hpB⟩
  set K := max kP (max kA kB)
  set C := cP + cA + cB + 4
  refine ⟨.branch pP pA pB, C, K, fun w => ?_⟩
  rcases hpP w with ⟨sP, hsP⟩
  have hsP_le := evalProg_steps_le hsP
  have hpowP : (w.length + 1) ^ kP ≤ (w.length + 1) ^ K :=
    succ_pow_le_succ_pow w.length (le_max_left _ _)
  have hpowA : (w.length + 1) ^ kA ≤ (w.length + 1) ^ K :=
    succ_pow_le_succ_pow w.length (by omega)
  have hpowB : (w.length + 1) ^ kB ≤ (w.length + 1) ^ K :=
    succ_pow_le_succ_pow w.length (by omega)
  have hpow0 : 1 ≤ (w.length + 1) ^ K := Nat.one_le_pow K _ (Nat.succ_pos _)
  have hsP_bound : sP ≤ 2 ^ (cP * (w.length + 1) ^ K) :=
    le_trans hsP_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left cP hpowP))
  cases hPw : P w with
  | true =>
      rcases hpA w with ⟨sA, hsA⟩
      have hsA_bound : sA ≤ 2 ^ (cA * (w.length + 1) ^ K) :=
        le_trans (evalProg_steps_le hsA)
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left cA hpowA))
      have htot : 1 + sP + sA ≤ 2 ^ (C * (w.length + 1) ^ K) := by
        have hgeP : cP * (w.length + 1) ^ K + 2 ≤ C * (w.length + 1) ^ K := by
          have : C * (w.length + 1) ^ K =
              cP * (w.length + 1) ^ K + (cA + cB + 4) * (w.length + 1) ^ K := by ring
          nlinarith
        have hgeA : cA * (w.length + 1) ^ K + 2 ≤ C * (w.length + 1) ^ K := by
          have : C * (w.length + 1) ^ K =
              cA * (w.length + 1) ^ K + (cP + cB + 4) * (w.length + 1) ^ K := by ring
          nlinarith
        have h1 : 4 * 2 ^ (cP * (w.length + 1) ^ K) ≤ 2 ^ (C * (w.length + 1) ^ K) := by
          have : 4 * 2 ^ (cP * (w.length + 1) ^ K) = 2 ^ (cP * (w.length + 1) ^ K + 2) := by
            rw [Nat.pow_add]; ring
          rw [this]; exact Nat.pow_le_pow_right (by decide) hgeP
        have h2 : 4 * 2 ^ (cA * (w.length + 1) ^ K) ≤ 2 ^ (C * (w.length + 1) ^ K) := by
          have : 4 * 2 ^ (cA * (w.length + 1) ^ K) = 2 ^ (cA * (w.length + 1) ^ K + 2) := by
            rw [Nat.pow_add]; ring
          rw [this]; exact Nat.pow_le_pow_right (by decide) hgeA
        have hpos : 1 ≤ 2 ^ (cP * (w.length + 1) ^ K) := Nat.one_le_pow _ 2 (by decide)
        omega
      refine ⟨1 + sP + sA, ?_⟩
      have hev := evalProg_branch_true (f := pB) (evalProg_at_used hsP)
        (by simp [headBool, hPw]) (evalProg_at_used hsA) htot
      simpa [hPw] using hev
  | false =>
      rcases hpB w with ⟨sB, hsB⟩
      have hsB_bound : sB ≤ 2 ^ (cB * (w.length + 1) ^ K) :=
        le_trans (evalProg_steps_le hsB)
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left cB hpowB))
      have htot : 1 + sP + sB ≤ 2 ^ (C * (w.length + 1) ^ K) := by
        have hgeP : cP * (w.length + 1) ^ K + 2 ≤ C * (w.length + 1) ^ K := by
          have : C * (w.length + 1) ^ K =
              cP * (w.length + 1) ^ K + (cA + cB + 4) * (w.length + 1) ^ K := by ring
          nlinarith
        have hgeB : cB * (w.length + 1) ^ K + 2 ≤ C * (w.length + 1) ^ K := by
          have : C * (w.length + 1) ^ K =
              cB * (w.length + 1) ^ K + (cP + cA + 4) * (w.length + 1) ^ K := by ring
          nlinarith
        have h1 : 4 * 2 ^ (cP * (w.length + 1) ^ K) ≤ 2 ^ (C * (w.length + 1) ^ K) := by
          have : 4 * 2 ^ (cP * (w.length + 1) ^ K) = 2 ^ (cP * (w.length + 1) ^ K + 2) := by
            rw [Nat.pow_add]; ring
          rw [this]; exact Nat.pow_le_pow_right (by decide) hgeP
        have h2 : 4 * 2 ^ (cB * (w.length + 1) ^ K) ≤ 2 ^ (C * (w.length + 1) ^ K) := by
          have : 4 * 2 ^ (cB * (w.length + 1) ^ K) = 2 ^ (cB * (w.length + 1) ^ K + 2) := by
            rw [Nat.pow_add]; ring
          rw [this]; exact Nat.pow_le_pow_right (by decide) hgeB
        have hpos : 1 ≤ 2 ^ (cP * (w.length + 1) ^ K) := Nat.one_le_pow _ 2 (by decide)
        omega
      refine ⟨1 + sP + sB, ?_⟩
      have hev := evalProg_branch_false (t := pA) (evalProg_at_used hsP)
        (by simp [headBool, hPw]) (evalProg_at_used hsB) htot
      simpa [hPw] using hev

/-- `InEXP` satisfies `ClosedUnderPDispatch`. -/
theorem inEXP_closedUnderPDispatch : ClosedUnderPDispatch InEXP where
  compl := fun hL => inEXP_compl hL
  const := fun b => inE_subset_inEXP (inP_subset_inE (constLang_inP b))
  redM := fun hred hB => inEXP_closed_under_redM hred hB
  branchP := fun hP hA hB => inEXP_branch_inP hP hA hB

/-- `InP` satisfies `ClosedUnderPDispatch`. -/
theorem inP_closedUnderPDispatch : ClosedUnderPDispatch InP where
  compl := fun hL => inP_compl hL
  const := constLang_inP
  redM := fun {A B} ⟨T, hT⟩ hB => by
    have hcomp := inP_comp_polyTransducer hB T
    have heq : (fun x => B (T.fn x)) = A := funext fun x => (hT x).symm
    exact heq ▸ hcomp
  branchP := fun {P A B} hP hA hB => by
    rcases hP with ⟨pP, cP, kP, hpP⟩
    rcases hA with ⟨pA, cA, kA, hpA⟩
    rcases hB with ⟨pB, cB, kB, hpB⟩
    let TP : PolyTransducer := ⟨pP, cP, kP, fun w => [P w], hpP⟩
    let TA : PolyTransducer := ⟨pA, cA, kA, fun w => [A w], hpA⟩
    let TB : PolyTransducer := ⟨pB, cB, kB, fun w => [B w], hpB⟩
    let T := PolyTransducer.branch TP TA TB
    refine ⟨T.prog, T.c, T.k, fun w => ?_⟩
    rcases T.halts w with ⟨used, hu⟩
    have hfn : T.fn w = [if P w then A w else B w] := by
      simp only [T, TP, TA, TB, PolyTransducer.branch, headBool]
      by_cases h : P w <;> simp [h]
    rw [hfn] at hu
    exact ⟨used, hu⟩

/-- **Flagship Theorem 2 (`hkr93_general_complement_closed_collapse`):**
Unifies the two structural collapse regimes of Homer, Kurtz, and Royer (`1993`):
1. For EVERY class `𝒞` closed under `auxDiagLang` (instantiated unconditionally for `InE` and
   `InEXP`), full polynomial-time `≤_{1-tt}^p`-hardness coincides with `≤_m^p`-hardness (and
   completeness).
2. For EVERY class `𝒞` satisfying `ClosedUnderPDispatch 𝒞` (closed under complement, constants,
   many-one pullbacks, and `InP`-guarded branching — including `InP`, `InEXP`, `PSPACE`-type
   classes, and `InNP` under `NP = co-NP`), every fixed-degree `≤_{1-tt}^{O(n^d)}`-hard language
   is `≤_m^p`-hard for `𝒞`. -/
theorem hkr93_general_complement_closed_collapse :
    (∀ (𝒞 : Lang → Prop), (∀ L, 𝒞 L → 𝒞 (auxDiagLang L)) → ∀ H : Lang,
      (Is1TTHard 𝒞 H ↔ IsMHard 𝒞 H) ∧ (Is1TTComplete 𝒞 H ↔ IsMComplete 𝒞 H)) ∧
    (∀ H : Lang, (Is1TTHard InE H ↔ IsMHard InE H) ∧ (Is1TTComplete InE H ↔ IsMComplete InE H)) ∧
    (∀ H : Lang, (Is1TTHard InEXP H ↔ IsMHard InEXP H) ∧
      (Is1TTComplete InEXP H ↔ IsMComplete InEXP H)) ∧
    (∀ (𝒞 : Lang → Prop), ClosedUnderPDispatch 𝒞 → ∀ (d : Nat) (H : Lang),
      Is1TTDegHard 𝒞 d H → IsMHard 𝒞 H) :=
  ⟨fun _ hcl H => hkr93_general_class_1tt_eq_m hcl H,
   fun H => ⟨hkr93_1tt_hard_iff_m_hard_E H, hkr93_1tt_complete_iff_m_complete_E H⟩,
   fun H => ⟨hkr93_1tt_hard_iff_m_hard_EXP H, hkr93_1tt_complete_iff_m_complete_EXP H⟩,
   fun _ h𝒞 d _ hH => hkr93_general_complement_closed_deg_collapse h𝒞 d hH⟩

/-! ## Section 2: Concrete `InE`-Completeness and `P ⊊ E` Separation -/

/-- Concrete universal `E`-complete language `boundedHaltE`:
on `w = unary e ++ pairWord x pad`, accepts iff `decodeProg e` halts on `x` within `2 ^ w.length`
steps with leading output bit `true`. -/
def boundedHaltE (w : Word) : Bool :=
  match parseUnary w with
  | none => false
  | some (e, y) =>
      match unpairWord y with
      | none => false
      | some (x, _) =>
          match evalProg (decodeProg e) x (2 ^ w.length) with
          | some (out, _) => headBool out
          | none => false

/-- Concrete universal `WProg` deciding `boundedHaltE` in `E = DTIME(2^{O(n)})`. -/
def boundedHaltEProg : WProg :=
  let sim := WProg.sim .expLin .unaryTag (.comp .unpairFst .unaryRest) .id
  .branch .isUnary
    (.branch (.comp .isPair .unaryRest)
      (.branch (.comp .headBit sim)
        (.branch (.comp .headBit (.comp .tail sim)) (.const [true]) (.const [false]))
        (.const [false]))
      (.const [false]))
    (.const [false])

/-- `boundedHaltE` belongs to `InE`. -/
theorem boundedHaltE_inE : InE boundedHaltE := by
  refine ⟨boundedHaltEProg, 10, fun w => ?_⟩
  set F := 2 ^ (10 * (w.length + 1))
  have hw_le : w.length + 1 ≤ 2 ^ (3 * (w.length + 1)) := by
    have h1 : w.length + 1 ≤ 2 ^ w.length := succ_le_two_pow w.length
    exact le_trans h1 (Nat.pow_le_pow_right (by decide) (by omega))
  have hpow3 : 16 * 2 ^ (3 * (w.length + 1)) + 64 ≤ F := by
    have h1 : 16 * 2 ^ (3 * (w.length + 1)) = 2 ^ (3 * (w.length + 1) + 4) := by
      rw [Nat.pow_add]; ring
    have h2 : 2 ^ (3 * (w.length + 1) + 4) ≤ 2 ^ (9 * (w.length + 1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 64 ≤ 2 ^ (9 * (w.length + 1)) :=
      le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega))
    have h4 : 2 * 2 ^ (9 * (w.length + 1)) ≤ F := by
      have : 2 * 2 ^ (9 * (w.length + 1)) = 2 ^ (9 * (w.length + 1) + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [this]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have his : evalProg .isUnary w (w.length + 1) =
      some (match parseUnary w with | some _ => [true] | none => [false], w.length + 1) := by
    unfold evalProg; cases parseUnary w <;> simp
  have hconstF : evalProg (.const [false]) w 2 = some ([false], 2) := by simp [evalProg]
  have hconstT : evalProg (.const [true]) w 2 = some ([true], 2) := by simp [evalProg]
  cases hp : parseUnary w with
  | none =>
      have hev := evalProg_branch_false
        (t := .branch (.comp .isPair .unaryRest)
          (.branch (.comp .headBit (.sim .expLin .unaryTag (.comp .unpairFst .unaryRest) .id))
            (.branch (.comp .headBit (.comp .tail
                (.sim .expLin .unaryTag (.comp .unpairFst .unaryRest) .id)))
              (.const [true]) (.const [false]))
            (.const [false]))
          (.const [false]))
        (by simpa [hp] using his) rfl hconstF (fuel := F) (by omega)
      exact ⟨_, by simpa [boundedHaltEProg, boundedHaltE, hp] using hev⟩
  | some p =>
      rcases p with ⟨e, y⟩
      have hlen := parseUnary_length hp
      have hrest : evalProg .unaryRest w (w.length + 1) = some (y, w.length + 1) := by
        unfold evalProg; simp [hp]
      have hisP : evalProg (.comp .isPair .unaryRest) w (1 + (w.length + 1) + (y.length + 1)) =
          some (match unpairWord y with | some _ => [true] | none => [false],
            1 + (w.length + 1) + (y.length + 1)) :=
        evalProg_comp hrest (by unfold evalProg; cases unpairWord y <;> simp) (Nat.le_refl _)
      cases hu : unpairWord y with
      | none =>
          have hbr1 := evalProg_branch_false
            (t := .branch (.comp .headBit (.sim .expLin .unaryTag (.comp .unpairFst .unaryRest) .id))
              (.branch (.comp .headBit (.comp .tail
                  (.sim .expLin .unaryTag (.comp .unpairFst .unaryRest) .id)))
                (.const [true]) (.const [false]))
              (.const [false]))
            (by simpa [hu] using hisP) rfl hconstF (Nat.le_refl _)
          have hev := evalProg_branch_true (f := .const [false])
            (by simpa [hp] using his) rfl hbr1 (fuel := F) (by omega)
          exact ⟨_, by simpa [boundedHaltEProg, boundedHaltE, hp, hu] using hev⟩
      | some q =>
          rcases q with ⟨x, pad⟩
          have hc : evalProg .unaryTag w (w.length + 1) = some (unary e, w.length + 1) := by
            unfold evalProg; simp [hp]
          have hfst : evalProg (.comp .unpairFst .unaryRest) w
              (1 + (w.length + 1) + (y.length + 1)) =
              some (x, 1 + (w.length + 1) + (y.length + 1)) :=
            evalProg_comp hrest (by unfold evalProg; simp [hu]) (Nat.le_refl _)
          have hb : evalProg .id w 1 = some (w, 1) := by unfold evalProg; simp
          set S := 1 + (w.length + 1) + (1 + (w.length + 1) + (y.length + 1)) + 1 +
            ((e + 1) * (2 ^ w.length + 1) + 1)
          have hy_le : y.length ≤ w.length := by omega
          have hS_le : S ≤ 2 ^ (3 * (w.length + 1)) + 3 * (w.length + 1) + 4 := by
            have he_le : e ≤ w.length := by omega
            have h1 : e + 1 ≤ 2 ^ w.length :=
              le_trans (Nat.add_le_add_right he_le 1) (succ_le_two_pow w.length)
            have h2 : 1 ≤ 2 ^ w.length := Nat.one_le_pow w.length 2 (by decide)
            have h3 : (e + 1) * (2 ^ w.length + 1) ≤ 2 * (2 ^ w.length * 2 ^ w.length) := by
              have hmul : (e + 1) * (2 ^ w.length + 1) ≤ 2 ^ w.length * (2 * 2 ^ w.length) :=
                Nat.mul_le_mul h1 (by omega)
              have hr : 2 ^ w.length * (2 * 2 ^ w.length) = 2 * (2 ^ w.length * 2 ^ w.length) := by
                ring
              omega
            have hpow : 2 ^ (3 * (w.length + 1)) =
                8 * (2 ^ w.length * (2 ^ w.length * 2 ^ w.length)) := by
              have hmul : 3 * (w.length + 1) = 3 + (w.length + (w.length + w.length)) := by omega
              rw [hmul, Nat.pow_add, Nat.pow_add, Nat.pow_add]
            have hsq : 2 ^ w.length * 2 ^ w.length ≤ 2 ^ w.length * (2 ^ w.length * 2 ^ w.length) :=
              Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
            have hlin2 : 2 ^ w.length ≤ 2 ^ w.length * 2 ^ w.length :=
              Nat.le_mul_of_pos_right _ (by omega)
            dsimp only [S]
            omega
          have hsim := evalProg_sim (bk := .expLin) hc hfst hb (fuel := S) (by
            simp [S, evalBudget])
          simp only [unaryLen_unary, evalBudget] at hsim
          cases hrun : evalProg (decodeProg e) x (2 ^ w.length) with
          | none =>
              rw [hrun] at hsim
              have hhead : evalProg (.comp .headBit
                  (.sim .expLin .unaryTag (.comp .unpairFst .unaryRest) .id)) w (1 + S + 1) =
                  some ([false], 1 + S + 1) :=
                evalProg_comp hsim (evalProg_headBit_exact [false]) (Nat.le_refl _)
              have hbr2 := evalProg_branch_false
                (t := .branch (.comp .headBit (.comp .tail
                    (.sim .expLin .unaryTag (.comp .unpairFst .unaryRest) .id)))
                  (.const [true]) (.const [false]))
                hhead rfl hconstF (Nat.le_refl _)
              have hbr1 := evalProg_branch_true (f := .const [false])
                (by simpa [hu] using hisP) rfl hbr2 (Nat.le_refl _)
              have hev := evalProg_branch_true (f := .const [false])
                (by simpa [hp] using his) rfl hbr1 (fuel := F) (by omega)
              exact ⟨_, by simpa [boundedHaltEProg, boundedHaltE, hp, hu, hrun] using hev⟩
          | some r =>
              rcases r with ⟨out, _⟩
              rw [hrun] at hsim
              have hhead : evalProg (.comp .headBit
                  (.sim .expLin .unaryTag (.comp .unpairFst .unaryRest) .id)) w (1 + S + 1) =
                  some ([true], 1 + S + 1) :=
                evalProg_comp hsim (evalProg_headBit_exact (true :: out)) (Nat.le_refl _)
              have htail : evalProg (.comp .tail
                  (.sim .expLin .unaryTag (.comp .unpairFst .unaryRest) .id)) w (1 + S + 1) =
                  some (out, 1 + S + 1) :=
                evalProg_comp hsim (by unfold evalProg; simp) (Nat.le_refl _)
              have hb0 : evalProg (.comp .headBit (.comp .tail
                  (.sim .expLin .unaryTag (.comp .unpairFst .unaryRest) .id))) w
                  (1 + (1 + S + 1) + 1) =
                  some (PolyTransducer.headBit.fn out, 1 + (1 + S + 1) + 1) :=
                evalProg_comp htail (evalProg_headBit_exact out) (Nat.le_refl _)
              cases hbo : headBool out with
              | true =>
                  have hbr3 := evalProg_branch_true (f := .const [false])
                    hb0 (by simp [hbo]) hconstT (Nat.le_refl _)
                  have hbr2 := evalProg_branch_true (f := .const [false])
                    hhead rfl hbr3 (Nat.le_refl _)
                  have hbr1 := evalProg_branch_true (f := .const [false])
                    (by simpa [hu] using hisP) rfl hbr2 (Nat.le_refl _)
                  have hev := evalProg_branch_true (f := .const [false])
                    (by simpa [hp] using his) rfl hbr1 (fuel := F) (by omega)
                  exact ⟨_, by simpa [boundedHaltEProg, boundedHaltE, hp, hu, hrun, hbo] using hev⟩
              | false =>
                  have hbr3 := evalProg_branch_false (t := .const [true])
                    hb0 (by simp [hbo]) hconstF (Nat.le_refl _)
                  have hbr2 := evalProg_branch_true (f := .const [false])
                    hhead rfl hbr3 (Nat.le_refl _)
                  have hbr1 := evalProg_branch_true (f := .const [false])
                    (by simpa [hu] using hisP) rfl hbr2 (Nat.le_refl _)
                  have hev := evalProg_branch_true (f := .const [false])
                    (by simpa [hp] using his) rfl hbr1 (fuel := F) (by omega)
                  exact ⟨_, by simpa [boundedHaltEProg, boundedHaltE, hp, hu, hrun, hbo] using hev⟩

/-- `boundedHaltE` is `≤_m^p`-hard for `InE` via a linear-time padding reduction. -/
theorem boundedHaltE_mHard_E : IsMHard InE boundedHaltE := by
  intro L hL
  rcases hL with ⟨p, d, hp⟩
  let Tf : PolyTransducer :=
    PolyTransducer.append
      (PolyTransducer.const (unary (encodeProg p)))
      (PolyTransducer.pair PolyTransducer.id (PolyTransducer.repZero d 1))
  refine ⟨Tf, fun x => ?_⟩
  let padW : Word := List.replicate (d * (x.length + 1) ^ 1) false
  let w : Word := unary (encodeProg p) ++ pairWord x padW
  have hTf : Tf.fn x = w := rfl
  rw [hTf]
  have hw_len : d * (x.length + 1) ≤ w.length := by
    simp only [w, padW, List.length_append, unary_length, pairWord_length, List.length_replicate,
      pow_one]
    omega
  rcases hp x with ⟨used, hrun⟩
  have hrun' : evalProg p x (2 ^ w.length) = some ([L x], used) :=
    evalProg_fuel_mono _ p x [L x] used (2 ^ w.length) hrun
      (Nat.pow_le_pow_right (by decide) hw_len)
  unfold boundedHaltE
  simp only [w, parseUnary_append, unpairWord_pairWord, decodeProg_encodeProg, hrun']
  rfl

/-- `boundedHaltE` is `≤_m^p`-complete for `InE`. -/
theorem boundedHaltE_mComplete_E : IsMComplete InE boundedHaltE :=
  ⟨boundedHaltE_inE, boundedHaltE_mHard_E⟩

/-- Concrete diagonal language `diagNotInP ∈ InE \ InP`: on `w = unary e ++ x`, simulates
`decodeProg e.unpair.1` on `w` for `2 ^ w.length` steps and negates its leading output bit. -/
def diagNotInP (w : Word) : Bool :=
  match parseUnary w with
  | none => false
  | some (e, _) =>
      match evalProg (decodeProg e.unpair.1) w (2 ^ w.length) with
      | some (out, _) => !headBool out
      | none => true

/-- Concrete `WProg` deciding `diagNotInP` in `InE`. -/
def diagNotInPProg : WProg :=
  .branch .isUnary
    (.branch (.comp .headBit auxDiagSimProg)
      (.comp .notBit (.comp .tail auxDiagSimProg))
      (.const [true]))
    (.const [false])

/-- `diagNotInP` belongs to `InE`. -/
theorem diagNotInP_inE : InE diagNotInP := by
  refine ⟨diagNotInPProg, 10, fun w => ?_⟩
  set F := 2 ^ (10 * (w.length + 1))
  have hw_le : w.length + 1 ≤ 2 ^ (3 * (w.length + 1)) :=
    le_trans (succ_le_two_pow w.length) (Nat.pow_le_pow_right (by decide) (by omega))
  have hpow3 : 8 * 2 ^ (3 * (w.length + 1)) + 32 ≤ F := by
    have h1 : 8 * 2 ^ (3 * (w.length + 1)) = 2 ^ (3 * (w.length + 1) + 3) := by
      rw [Nat.pow_add]; ring
    have h2 : 2 ^ (3 * (w.length + 1) + 3) ≤ 2 ^ (9 * (w.length + 1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 32 ≤ 2 ^ (9 * (w.length + 1)) :=
      le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
    have h4 : 2 * 2 ^ (9 * (w.length + 1)) ≤ F := by
      have : 2 * 2 ^ (9 * (w.length + 1)) = 2 ^ (9 * (w.length + 1) + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [this]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have his : evalProg .isUnary w (w.length + 1) =
      some (match parseUnary w with | some _ => [true] | none => [false], w.length + 1) := by
    unfold evalProg; cases parseUnary w <;> simp
  cases hp : parseUnary w with
  | none =>
      have hconstF : evalProg (.const [false]) w 2 = some ([false], 2) := by simp [evalProg]
      have hev := evalProg_branch_false
        (t := .branch (.comp .headBit auxDiagSimProg)
          (.comp .notBit (.comp .tail auxDiagSimProg)) (.const [true]))
        (by simpa [hp] using his) rfl hconstF (fuel := F) (by omega)
      exact ⟨_, by simpa [diagNotInPProg, diagNotInP, hp] using hev⟩
  | some p =>
      rcases p with ⟨e, x⟩
      have hlen := parseUnary_length hp
      have hS_le := auxDiagSimSteps_le w e (by omega)
      set S := auxDiagSimSteps w e
      have hsim := evalProg_auxDiagSimProg hp
      cases hrun : evalProg (decodeProg e.unpair.1) w (2 ^ w.length) with
      | none =>
          rw [hrun] at hsim
          have hhead : evalProg (.comp .headBit auxDiagSimProg) w (1 + S + 1) =
              some ([false], 1 + S + 1) :=
            evalProg_comp hsim (evalProg_headBit_exact [false]) (Nat.le_refl _)
          have hconstT : evalProg (.const [true]) w 2 = some ([true], 2) := by simp [evalProg]
          have hbr := evalProg_branch_false (t := .comp .notBit (.comp .tail auxDiagSimProg))
            hhead rfl hconstT (Nat.le_refl _)
          have hev := evalProg_branch_true (f := .const [false])
            (by simpa [hp] using his) rfl hbr (fuel := F) (by omega)
          exact ⟨_, by simpa [diagNotInPProg, diagNotInP, hp, hrun] using hev⟩
      | some r =>
          rcases r with ⟨out, _⟩
          rw [hrun] at hsim
          have hhead : evalProg (.comp .headBit auxDiagSimProg) w (1 + S + 1) =
              some ([true], 1 + S + 1) :=
            evalProg_comp hsim (evalProg_headBit_exact (true :: out)) (Nat.le_refl _)
          have htail : evalProg (.comp .tail auxDiagSimProg) w (1 + S + 1) =
              some (out, 1 + S + 1) :=
            evalProg_comp hsim (by unfold evalProg; simp) (Nat.le_refl _)
          have hnot : evalProg (.comp .notBit (.comp .tail auxDiagSimProg)) w
              (1 + (1 + S + 1) + 1) = some ([!headBool out], 1 + (1 + S + 1) + 1) :=
            evalProg_comp htail (by unfold evalProg; simp) (Nat.le_refl _)
          have hbr := evalProg_branch_true (f := .const [true]) hhead rfl hnot (Nat.le_refl _)
          have hev := evalProg_branch_true (f := .const [false])
            (by simpa [hp] using his) rfl hbr (fuel := F) (by omega)
          exact ⟨_, by simpa [diagNotInPProg, diagNotInP, hp, hrun] using hev⟩

/-- Concrete deterministic time-hierarchy separation `P ⊊ E`: `diagNotInP ∉ InP`. -/
theorem diagNotInP_not_inP : ¬ InP diagNotInP := by
  rintro ⟨p, c, k, hp⟩
  rcases exists_pad_poly_le_exp c k with ⟨pad, hpad⟩
  let e : Nat := Nat.pair (encodeProg p) pad
  let w : Word := unary e
  have hw_len : pad ≤ w.length := by
    have hp_le : pad ≤ e := by simpa [e] using Nat.unpair_right_le e
    simp only [w, unary_length]
    omega
  rcases hp w with ⟨used, hrun⟩
  have hrun_exp : evalProg p w (2 ^ w.length) = some ([diagNotInP w], used) :=
    evalProg_fuel_mono _ p w [diagNotInP w] used (2 ^ w.length) hrun (hpad w.length hw_len)
  have hdiag : diagNotInP w = !diagNotInP w := by
    have hpu : parseUnary w = some (e, []) := by
      simpa [w] using parseUnary_append e []
    have hdec : decodeProg e.unpair.1 = p := by simp [e]
    calc diagNotInP w
        = match parseUnary w with
          | none => false
          | some (e', _) =>
              match evalProg (decodeProg e'.unpair.1) w (2 ^ w.length) with
              | some (out, _) => !headBool out
              | none => true := rfl
      _ = !diagNotInP w := by simp [hpu, hdec, hrun_exp, headBool]
  cases h : diagNotInP w <;> simp [h] at hdiag

/-- The `E`-complete language `boundedHaltE` does not belong to `InP`. -/
theorem boundedHaltE_not_inP : ¬ InP boundedHaltE := by
  intro hP
  rcases boundedHaltE_mHard_E diagNotInP diagNotInP_inE with ⟨T, hT⟩
  have hdiagP : InP diagNotInP := by
    have hcomp := inP_comp_polyTransducer hP T
    have heq : (fun x => boundedHaltE (T.fn x)) = diagNotInP := funext fun x => (hT x).symm
    exact heq ▸ hcomp
  exact diagNotInP_not_inP hdiagP

/-- Every `≤_{1-tt}^p`-hard language for `InE` is automatically nontrivial (`∃ y n, H y ∧ ¬ H n`). -/
theorem oneTT_hard_E_nontrivial {H : Lang} (hH : Is1TTHard InE H) :
    ∃ h_yes h_no : Word, H h_yes = true ∧ H h_no = false :=
  oneTT_hard_nontrivial hH ⟨diagNotInP, diagNotInP_inE, diagNotInP_not_inP⟩

/-! ## Section 3: Contrast 1 — Why Complement Closure Is Essential (`NP` vs. `co-NP`) -/

/-- Concrete `InNP`-complete universal bounded-verification language `boundedHaltNP`:
on `w = pairWord pWord (pairWord x (pairWord mWord tWord))`, accepts iff there exists a witness
`v` with `v.length ≤ mWord.length` such that `decodeProg (unaryLen pWord)` accepts `pairWord x v`
with output `[true]` within `tWord.length` steps. -/
noncomputable def boundedHaltNP (w : Word) : Bool :=
  match unpairWord w with
  | none => false
  | some (pWord, rest1) =>
      match unpairWord rest1 with
      | none => false
      | some (x, rest2) =>
          match unpairWord rest2 with
          | none => false
          | some (mWord, tWord) =>
              @decide (∃ v : Word, v.length ≤ mWord.length ∧
                ∃ used, evalProg (decodeProg (unaryLen pWord)) (pairWord x v) tWord.length =
                  some ([true], used)) (Classical.propDecidable _)

/-- Complement of `boundedHaltNP` (concrete analogue of `UNSAT` for `InNP`). -/
noncomputable def coBoundedHaltNP : Lang := complLang boundedHaltNP

/-- Concrete polynomial-time verifier `WProg` for `boundedHaltNP` on `pairWord w v`. -/
def boundedHaltNPVerifier : WProg :=
  let wP := WProg.unpairFst
  let vP := WProg.unpairSnd
  let pWordP := WProg.comp .unpairFst wP
  let r1P := WProg.comp .unpairSnd wP
  let xP := WProg.comp .unpairFst r1P
  let r2P := WProg.comp .unpairSnd r1P
  let mWordP := WProg.comp .unpairFst r2P
  let tWordP := WProg.comp .unpairSnd r2P
  let sim := WProg.sim .wordLen pWordP (.pair xP vP) tWordP
  .branch (.comp .isPair wP)
    (.branch (.comp .isPair r1P)
      (.branch (.comp .isPair r2P)
        (.branch (.leLen vP mWordP)
          (.branch (.comp .headBit sim)
            (.comp (.eqConst [true]) (.comp .tail sim))
            (.const [false]))
          (.const [false]))
        (.const [false]))
      (.const [false]))
    (.const [false])

/-- `boundedHaltNP` belongs to `InNP`. -/
theorem boundedHaltNP_inNP : InNP boundedHaltNP := by
  refine ⟨boundedHaltNPVerifier, 1, 1, 256, 2, fun w => ?_⟩
  constructor
  · intro htrue
    unfold boundedHaltNP at htrue
    cases h1 : unpairWord w with
    | none => simp [h1] at htrue
    | some p1 =>
        rcases p1 with ⟨pWord, rest1⟩
        simp only [h1] at htrue
        cases h2 : unpairWord rest1 with
        | none => simp [h2] at htrue
        | some p2 =>
            rcases p2 with ⟨x, rest2⟩
            simp only [h2] at htrue
            cases h3 : unpairWord rest2 with
            | none => simp [h3] at htrue
            | some p3 =>
                rcases p3 with ⟨mWord, tWord⟩
                simp only [h3, decide_eq_true_eq] at htrue
                rcases htrue with ⟨v, hv_len, sInner, hsInner⟩
                have hl1 := unpairWord_length_le h1
                have hl2 := unpairWord_length_le h2
                have hl3 := unpairWord_length_le h3
                have hv_bound : v.length ≤ 1 * (w.length + 1) ^ 1 := by
                  simp only [one_mul, pow_one]
                  omega
                refine ⟨v, hv_bound, ?_⟩
                set z := pairWord w v
                have hz_len : z.length = 2 * w.length + v.length + 1 := pairWord_length w v
                have hz_le : z.length ≤ 3 * w.length + 1 := by omega
                -- Evaluate all subprograms cleanly at their exact step counts.
                have hwP : evalProg .unpairFst z (z.length + 1) = some (w, z.length + 1) := by
                  simp [evalProg, z]
                have hvP : evalProg .unpairSnd z (z.length + 1) = some (v, z.length + 1) := by
                  simp [evalProg, z]
                have his1 : evalProg (.comp .isPair .unpairFst) z
                    (1 + (z.length + 1) + (w.length + 1)) =
                    some ([true], 1 + (z.length + 1) + (w.length + 1)) :=
                  evalProg_comp hwP (by simp [evalProg, h1]) (Nat.le_refl _)
                have hr1P : evalProg (.comp .unpairSnd .unpairFst) z
                    (1 + (z.length + 1) + (w.length + 1)) =
                    some (rest1, 1 + (z.length + 1) + (w.length + 1)) :=
                  evalProg_comp hwP (by simp [evalProg, h1]) (Nat.le_refl _)
                have his2 : evalProg (.comp .isPair (.comp .unpairSnd .unpairFst)) z
                    (1 + (1 + (z.length + 1) + (w.length + 1)) + (rest1.length + 1)) =
                    some ([true], 1 + (1 + (z.length + 1) + (w.length + 1)) + (rest1.length + 1)) :=
                  evalProg_comp hr1P (by simp [evalProg, h2]) (Nat.le_refl _)
                have hr2P : evalProg (.comp .unpairSnd (.comp .unpairSnd .unpairFst)) z
                    (1 + (1 + (z.length + 1) + (w.length + 1)) + (rest1.length + 1)) =
                    some (rest2, 1 + (1 + (z.length + 1) + (w.length + 1)) + (rest1.length + 1)) :=
                  evalProg_comp hr1P (by simp [evalProg, h2]) (Nat.le_refl _)
                have his3 : evalProg (.comp .isPair
                    (.comp .unpairSnd (.comp .unpairSnd .unpairFst))) z
                    (1 + (1 + (1 + (z.length + 1) + (w.length + 1)) + (rest1.length + 1)) +
                      (rest2.length + 1)) =
                    some ([true],
                      1 + (1 + (1 + (z.length + 1) + (w.length + 1)) + (rest1.length + 1)) +
                        (rest2.length + 1)) :=
                  evalProg_comp hr2P (by simp [evalProg, h3]) (Nat.le_refl _)
                have hpWordP : evalProg (.comp .unpairFst .unpairFst) z
                    (1 + (z.length + 1) + (w.length + 1)) =
                    some (pWord, 1 + (z.length + 1) + (w.length + 1)) :=
                  evalProg_comp hwP (by simp [evalProg, h1]) (Nat.le_refl _)
                have hxP : evalProg (.comp .unpairFst (.comp .unpairSnd .unpairFst)) z
                    (1 + (1 + (z.length + 1) + (w.length + 1)) + (rest1.length + 1)) =
                    some (x, 1 + (1 + (z.length + 1) + (w.length + 1)) + (rest1.length + 1)) :=
                  evalProg_comp hr1P (by simp [evalProg, h2]) (Nat.le_refl _)
                have hmWordP : evalProg (.comp .unpairFst
                    (.comp .unpairSnd (.comp .unpairSnd .unpairFst))) z
                    (1 + (1 + (1 + (z.length + 1) + (w.length + 1)) + (rest1.length + 1)) +
                      (rest2.length + 1)) =
                    some (mWord,
                      1 + (1 + (1 + (z.length + 1) + (w.length + 1)) + (rest1.length + 1)) +
                        (rest2.length + 1)) :=
                  evalProg_comp hr2P (by simp [evalProg, h3]) (Nat.le_refl _)
                have htWordP : evalProg (.comp .unpairSnd
                    (.comp .unpairSnd (.comp .unpairSnd .unpairFst))) z
                    (1 + (1 + (1 + (z.length + 1) + (w.length + 1)) + (rest1.length + 1)) +
                      (rest2.length + 1)) =
                    some (tWord,
                      1 + (1 + (1 + (z.length + 1) + (w.length + 1)) + (rest1.length + 1)) +
                        (rest2.length + 1)) :=
                  evalProg_comp hr2P (by simp [evalProg, h3]) (Nat.le_refl _)
                have hle := evalProg_leLen hvP hmWordP (Nat.le_refl _)
                simp only [hv_len, decide_true] at hle
                have hpairXV := evalProg_pair hxP hvP (Nat.le_refl _)
                have hsim := evalProg_sim (bk := .wordLen) hpWordP hpairXV htWordP (Nat.le_refl _)
                simp only [evalBudget, hsInner] at hsim
                have hhead := evalProg_comp hsim (evalProg_headBit_exact (true :: [true])) (Nat.le_refl _)
                have htail := evalProg_comp hsim (by unfold evalProg; simp :
                  evalProg .tail (true :: [true]) 1 = some ([true], 1)) (Nat.le_refl _)
                have heqT := evalProg_comp htail (by unfold evalProg; simp :
                  evalProg (.eqConst [true]) [true] 3 = some ([true], 3)) (Nat.le_refl _)
                have hbr5 := evalProg_branch_true (f := .const [false]) hhead rfl heqT (Nat.le_refl _)
                have hbr4 := evalProg_branch_true (f := .const [false]) hle rfl hbr5 (Nat.le_refl _)
                have hbr3 := evalProg_branch_true (f := .const [false]) his3 rfl hbr4 (Nat.le_refl _)
                have hbr2 := evalProg_branch_true (f := .const [false]) his2 rfl hbr3 (Nat.le_refl _)
                have hbr1 := evalProg_branch_true (f := .const [false]) his1 rfl hbr2 (Nat.le_refl _)
                have hcode_le : unaryLen pWord ≤ w.length :=
                  le_trans (unaryLen_le_length pWord) hl1.1
                have hprod_le : (unaryLen pWord + 1) * (tWord.length + 1) ≤ (w.length + 1) ^ 2 := by
                  have : (w.length + 1) ^ 2 = (w.length + 1) * (w.length + 1) := by ring
                  rw [this]
                  exact Nat.mul_le_mul (by omega) (by omega)
                have hlin_sq : w.length + 1 ≤ (w.length + 1) ^ 2 := by
                  have : (w.length + 1) ^ 2 = (w.length + 1) * (w.length + 1) := by ring
                  nlinarith
                refine ⟨_, evalProg_fuel_mono _ boundedHaltNPVerifier z [true] _
                  (256 * (w.length + 1) ^ 2) hbr1 ?_⟩
                omega
  · rintro ⟨v, _, used, hev⟩
    -- Unpack `boundedHaltNPVerifier` accepting `pairWord w v`.
    unfold boundedHaltNP
    set z := pairWord w v
    have hrun := evalProg_at_used hev
    -- Trace each outer branch of `boundedHaltNPVerifier` via `evalProg_unique`.
    have hwP : evalProg .unpairFst z (z.length + 1) = some (w, z.length + 1) := by
      simp [evalProg, z]
    have hvP : evalProg .unpairSnd z (z.length + 1) = some (v, z.length + 1) := by
      simp [evalProg, z]
    have hconstF : evalProg (.const [false]) z 2 = some ([false], 2) := by simp [evalProg]
    cases h1 : unpairWord w with
    | none =>
        have his1 : evalProg (.comp .isPair .unpairFst) z
            (1 + (z.length + 1) + (w.length + 1)) =
            some ([false], 1 + (z.length + 1) + (w.length + 1)) :=
          evalProg_comp hwP (by simp [evalProg, h1]) (Nat.le_refl _)
        have hfalse := evalProg_branch_false
          (t := .branch (.comp .isPair (.comp .unpairSnd .unpairFst))
            (.branch (.comp .isPair (.comp .unpairSnd (.comp .unpairSnd .unpairFst)))
              (.branch (.leLen .unpairSnd (.comp .unpairFst
                  (.comp .unpairSnd (.comp .unpairSnd .unpairFst))))
                (.branch (.comp .headBit (.sim .wordLen (.comp .unpairFst .unpairFst)
                    (.pair (.comp .unpairFst (.comp .unpairSnd .unpairFst)) .unpairSnd)
                    (.comp .unpairSnd (.comp .unpairSnd (.comp .unpairSnd .unpairFst)))))
                  (.comp (.eqConst [true]) (.comp .tail (.sim .wordLen (.comp .unpairFst .unpairFst)
                    (.pair (.comp .unpairFst (.comp .unpairSnd .unpairFst)) .unpairSnd)
                    (.comp .unpairSnd (.comp .unpairSnd (.comp .unpairSnd .unpairFst))))))
                  (.const [false]))
                (.const [false]))
              (.const [false]))
            (.const [false]))
          his1 rfl hconstF (Nat.le_refl _)
        have hEq := (evalProg_unique hev hfalse).1
        simp at hEq
    | some p1 =>
        rcases p1 with ⟨pWord, rest1⟩
        have his1 : evalProg (.comp .isPair .unpairFst) z
            (1 + (z.length + 1) + (w.length + 1)) =
            some ([true], 1 + (z.length + 1) + (w.length + 1)) :=
          evalProg_comp hwP (by simp [evalProg, h1]) (Nat.le_refl _)
        have hr1P : evalProg (.comp .unpairSnd .unpairFst) z
            (1 + (z.length + 1) + (w.length + 1)) =
            some (rest1, 1 + (z.length + 1) + (w.length + 1)) :=
          evalProg_comp hwP (by simp [evalProg, h1]) (Nat.le_refl _)
        cases h2 : unpairWord rest1 with
        | none =>
            have his2 : evalProg (.comp .isPair (.comp .unpairSnd .unpairFst)) z
                (1 + (1 + (z.length + 1) + (w.length + 1)) + (rest1.length + 1)) =
                some ([false], 1 + (1 + (z.length + 1) + (w.length + 1)) + (rest1.length + 1)) :=
              evalProg_comp hr1P (by simp [evalProg, h2]) (Nat.le_refl _)
            have hbr2 := evalProg_branch_false
              (t := .branch (.comp .isPair (.comp .unpairSnd (.comp .unpairSnd .unpairFst)))
                (.branch (.leLen .unpairSnd (.comp .unpairFst
                    (.comp .unpairSnd (.comp .unpairSnd .unpairFst))))
                  (.branch (.comp .headBit (.sim .wordLen (.comp .unpairFst .unpairFst)
                      (.pair (.comp .unpairFst (.comp .unpairSnd .unpairFst)) .unpairSnd)
                      (.comp .unpairSnd (.comp .unpairSnd (.comp .unpairSnd .unpairFst)))))
                    (.comp (.eqConst [true]) (.comp .tail (.sim .wordLen (.comp .unpairFst .unpairFst)
                      (.pair (.comp .unpairFst (.comp .unpairSnd .unpairFst)) .unpairSnd)
                      (.comp .unpairSnd (.comp .unpairSnd (.comp .unpairSnd .unpairFst))))))
                    (.const [false]))
                  (.const [false]))
                (.const [false]))
              his2 rfl hconstF (Nat.le_refl _)
            have hfalse := evalProg_branch_true (f := .const [false]) his1 rfl hbr2 (Nat.le_refl _)
            have hEq := (evalProg_unique hev hfalse).1
            simp at hEq
        | some p2 =>
            rcases p2 with ⟨x, rest2⟩
            have his2 : evalProg (.comp .isPair (.comp .unpairSnd .unpairFst)) z
                (1 + (1 + (z.length + 1) + (w.length + 1)) + (rest1.length + 1)) =
                some ([true], 1 + (1 + (z.length + 1) + (w.length + 1)) + (rest1.length + 1)) :=
              evalProg_comp hr1P (by simp [evalProg, h2]) (Nat.le_refl _)
            have hr2P : evalProg (.comp .unpairSnd (.comp .unpairSnd .unpairFst)) z
                (1 + (1 + (z.length + 1) + (w.length + 1)) + (rest1.length + 1)) =
                some (rest2, 1 + (1 + (z.length + 1) + (w.length + 1)) + (rest1.length + 1)) :=
              evalProg_comp hr1P (by simp [evalProg, h2]) (Nat.le_refl _)
            cases h3 : unpairWord rest2 with
            | none =>
                have his3 := evalProg_comp hr2P (by simp [evalProg, h3] :
                  evalProg .isPair rest2 (rest2.length + 1) = some ([false], rest2.length + 1))
                  (Nat.le_refl _)
                have hbr3 := evalProg_branch_false
                  (t := .branch (.leLen .unpairSnd (.comp .unpairFst
                      (.comp .unpairSnd (.comp .unpairSnd .unpairFst))))
                    (.branch (.comp .headBit (.sim .wordLen (.comp .unpairFst .unpairFst)
                        (.pair (.comp .unpairFst (.comp .unpairSnd .unpairFst)) .unpairSnd)
                        (.comp .unpairSnd (.comp .unpairSnd (.comp .unpairSnd .unpairFst)))))
                      (.comp (.eqConst [true]) (.comp .tail (.sim .wordLen
                        (.comp .unpairFst .unpairFst)
                        (.pair (.comp .unpairFst (.comp .unpairSnd .unpairFst)) .unpairSnd)
                        (.comp .unpairSnd (.comp .unpairSnd (.comp .unpairSnd .unpairFst))))))
                      (.const [false]))
                    (.const [false]))
                  his3 rfl hconstF (Nat.le_refl _)
                have hbr2 := evalProg_branch_true (f := .const [false]) his2 rfl hbr3 (Nat.le_refl _)
                have hfalse := evalProg_branch_true (f := .const [false]) his1 rfl hbr2 (Nat.le_refl _)
                have hEq := (evalProg_unique hev hfalse).1
                simp at hEq
            | some p3 =>
                rcases p3 with ⟨mWord, tWord⟩
                simp only [h2, h3, decide_eq_true_eq]
                have his3 := evalProg_comp hr2P (by simp [evalProg, h3] :
                  evalProg .isPair rest2 (rest2.length + 1) = some ([true], rest2.length + 1))
                  (Nat.le_refl _)
                have hpWordP := evalProg_comp hwP (by simp [evalProg, h1] :
                  evalProg .unpairFst w (w.length + 1) = some (pWord, w.length + 1)) (Nat.le_refl _)
                have hxP := evalProg_comp hr1P (by simp [evalProg, h2] :
                  evalProg .unpairFst rest1 (rest1.length + 1) = some (x, rest1.length + 1))
                  (Nat.le_refl _)
                have hmWordP := evalProg_comp hr2P (by simp [evalProg, h3] :
                  evalProg .unpairFst rest2 (rest2.length + 1) = some (mWord, rest2.length + 1))
                  (Nat.le_refl _)
                have htWordP := evalProg_comp hr2P (by simp [evalProg, h3] :
                  evalProg .unpairSnd rest2 (rest2.length + 1) = some (tWord, rest2.length + 1))
                  (Nat.le_refl _)
                by_cases hvm : v.length ≤ mWord.length
                · have hle := evalProg_leLen hvP hmWordP (Nat.le_refl _)
                  simp only [hvm, decide_true] at hle
                  have hpairXV := evalProg_pair hxP hvP (Nat.le_refl _)
                  have hsim := evalProg_sim (bk := .wordLen) hpWordP hpairXV htWordP (Nat.le_refl _)
                  simp only [evalBudget] at hsim
                  cases hinner : evalProg (decodeProg (unaryLen pWord)) (pairWord x v) tWord.length with
                  | none =>
                      rw [hinner] at hsim
                      have hhead := evalProg_comp hsim (evalProg_headBit_exact [false]) (Nat.le_refl _)
                      have hbr5 := evalProg_branch_false
                        (t := .comp (.eqConst [true]) (.comp .tail
                          (.sim .wordLen (.comp .unpairFst .unpairFst)
                            (.pair (.comp .unpairFst (.comp .unpairSnd .unpairFst)) .unpairSnd)
                            (.comp .unpairSnd (.comp .unpairSnd (.comp .unpairSnd .unpairFst))))))
                        hhead rfl hconstF (Nat.le_refl _)
                      have hbr4 := evalProg_branch_true (f := .const [false]) hle rfl hbr5 (Nat.le_refl _)
                      have hbr3 := evalProg_branch_true (f := .const [false]) his3 rfl hbr4 (Nat.le_refl _)
                      have hbr2 := evalProg_branch_true (f := .const [false]) his2 rfl hbr3 (Nat.le_refl _)
                      have hfalse := evalProg_branch_true (f := .const [false]) his1 rfl hbr2 (Nat.le_refl _)
                      have hEq := (evalProg_unique hev hfalse).1
                      simp at hEq
                  | some r =>
                      rcases r with ⟨out, sInner⟩
                      rw [hinner] at hsim
                      have hhead := evalProg_comp hsim (evalProg_headBit_exact (true :: out)) (Nat.le_refl _)
                      have htail := evalProg_comp hsim (by unfold evalProg; simp :
                        evalProg .tail (true :: out) 1 = some (out, 1)) (Nat.le_refl _)
                      have heqOut := evalProg_comp htail (by unfold evalProg; simp :
                        evalProg (.eqConst [true]) out (out.length + 1 + 1) =
                          some ([decide (out = [true])], out.length + 1 + 1)) (Nat.le_refl _)
                      have hbr5 := evalProg_branch_true (f := .const [false]) hhead rfl heqOut (Nat.le_refl _)
                      have hbr4 := evalProg_branch_true (f := .const [false]) hle rfl hbr5 (Nat.le_refl _)
                      have hbr3 := evalProg_branch_true (f := .const [false]) his3 rfl hbr4 (Nat.le_refl _)
                      have hbr2 := evalProg_branch_true (f := .const [false]) his2 rfl hbr3 (Nat.le_refl _)
                      have hres := evalProg_branch_true (f := .const [false]) his1 rfl hbr2 (Nat.le_refl _)
                      have hEq := (evalProg_unique hev hres).1
                      simp only [List.cons.injEq, and_true] at hEq
                      have hout : out = [true] := by simpa using hEq.symm
                      subst hout
                      exact ⟨v, hvm, sInner, hinner⟩
                · have hle := evalProg_leLen hvP hmWordP (Nat.le_refl _)
                  simp only [hvm, decide_false] at hle
                  have hbr4 := evalProg_branch_false
                    (t := .branch (.comp .headBit (.sim .wordLen (.comp .unpairFst .unpairFst)
                        (.pair (.comp .unpairFst (.comp .unpairSnd .unpairFst)) .unpairSnd)
                        (.comp .unpairSnd (.comp .unpairSnd (.comp .unpairSnd .unpairFst)))))
                      (.comp (.eqConst [true]) (.comp .tail (.sim .wordLen
                        (.comp .unpairFst .unpairFst)
                        (.pair (.comp .unpairFst (.comp .unpairSnd .unpairFst)) .unpairSnd)
                        (.comp .unpairSnd (.comp .unpairSnd (.comp .unpairSnd .unpairFst))))))
                      (.const [false]))
                    hle rfl hconstF (Nat.le_refl _)
                  have hbr3 := evalProg_branch_true (f := .const [false]) his3 rfl hbr4 (Nat.le_refl _)
                  have hbr2 := evalProg_branch_true (f := .const [false]) his2 rfl hbr3 (Nat.le_refl _)
                  have hfalse := evalProg_branch_true (f := .const [false]) his1 rfl hbr2 (Nat.le_refl _)
                  have hEq := (evalProg_unique hev hfalse).1
                  simp at hEq

/-- `boundedHaltNP` is `≤_m^p`-hard for `InNP`. -/
theorem boundedHaltNP_mHard_NP : IsMHard InNP boundedHaltNP := by
  intro L hL
  rcases hL with ⟨p, cw, kw, ct, kt, hp⟩
  let Tf : PolyTransducer :=
    PolyTransducer.pair (PolyTransducer.const (unary (encodeProg p)))
      (PolyTransducer.pair PolyTransducer.id
        (PolyTransducer.pair (PolyTransducer.repZero cw kw) (PolyTransducer.repZero ct kt)))
  refine ⟨Tf, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [hp x]
  unfold boundedHaltNP
  dsimp only [Tf, PolyTransducer.pair, PolyTransducer.const, PolyTransducer.id,
    PolyTransducer.repZero]
  simp [List.length_replicate]

/-- `coBoundedHaltNP` is unconditionally `≤_{1-tt}^p`-hard for `InNP`. -/
theorem coBoundedHaltNP_1ttHard_NP : Is1TTHard InNP coBoundedHaltNP :=
  fun L hL => redM_comp_red1TT (boundedHaltNP_mHard_NP L hL) (red1TT_compl boundedHaltNP)

/-- `InNP` is closed under polynomial-time many-one reductions (`RedM`). -/
theorem inNP_closed_under_redM {A B : Lang} (hred : RedM A B) (hB : InNP B) : InNP A := by
  rcases hred with ⟨T, hT⟩
  rcases hB with ⟨pB, cw, kw, ct, kt, hpB⟩
  let Tx : WProg := .comp T.prog .unpairFst
  let Tm : WProg := .comp (.repZero cw kw) Tx
  let Tt : WProg := .comp (.repZero ct kt) Tx
  let Tsim : WProg := .sim .wordLen (.const (unary (encodeProg pB))) (.pair Tx .unpairSnd) Tt
  let verProg : WProg :=
    .branch (.leLen .unpairSnd Tm)
      (.branch (.comp .headBit Tsim)
        (.comp (.eqConst [true]) (.comp .tail Tsim))
        (.const [false]))
      (.const [false])
  let cw' := cw * (T.c + 2) ^ kw
  let kw' := (T.k + 1) * kw
  let ct_in := ct * (T.c + 2) ^ kt
  let kt_in := (T.k + 1) * kt
  let C_len := T.c + 1
  let K_len := T.k + 1
  let C_sim := (encodeProg pB + 1) * (ct_in + 1)
  let K_tot := max (max K_len (max kw' kt_in)) (max T.k 1)
  let C_tot := 32 + 12 * (2 + cw') + 12 * T.c + 12 * C_len + 12 * cw' + 12 * ct_in + 4 * C_sim +
      4 * (encodeProg pB + 2)
  refine ⟨verProg, cw', kw', C_tot, K_tot, fun x => ?_⟩
  rw [hT x, hpB (T.fn x)]
  have hlenT := T.len_le x
  have hcw_le : cw * ((T.fn x).length + 1) ^ kw ≤ cw' * (x.length + 1) ^ kw' :=
    poly_comp_bound hlenT
  have hct_le : ct * ((T.fn x).length + 1) ^ kt ≤ ct_in * (x.length + 1) ^ kt_in :=
    poly_comp_bound hlenT
  -- Helper evaluating `verProg` on `pairWord x v` for any `v` with `v.length ≤ cw' * (x.length+1)^kw'`.
  have hpow0 : 1 ≤ (x.length + 1) ^ K_tot := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hpow_lin : x.length + 1 ≤ (x.length + 1) ^ K_tot := by
    simpa using succ_pow_le_succ_pow x.length (show 1 ≤ K_tot by omega)
  have hpow_Tk : (x.length + 1) ^ T.k ≤ (x.length + 1) ^ K_tot :=
    succ_pow_le_succ_pow x.length (by omega)
  have hpow_Klen : (x.length + 1) ^ K_len ≤ (x.length + 1) ^ K_tot :=
    succ_pow_le_succ_pow x.length (by omega)
  have hpow_kw' : (x.length + 1) ^ kw' ≤ (x.length + 1) ^ K_tot :=
    succ_pow_le_succ_pow x.length (by omega)
  have hpow_kt' : (x.length + 1) ^ kt_in ≤ (x.length + 1) ^ K_tot :=
    succ_pow_le_succ_pow x.length (by omega)
  have hTfn_le : (T.fn x).length ≤ C_len * (x.length + 1) ^ K_tot :=
    le_trans hlenT (Nat.mul_le_mul_left C_len hpow_Klen)
  have hcw_tot : cw * ((T.fn x).length + 1) ^ kw ≤ cw' * (x.length + 1) ^ K_tot :=
    le_trans hcw_le (Nat.mul_le_mul_left cw' hpow_kw')
  have hct_tot : ct * ((T.fn x).length + 1) ^ kt ≤ ct_in * (x.length + 1) ^ K_tot :=
    le_trans hct_le (Nat.mul_le_mul_left ct_in hpow_kt')
  constructor
  · rintro ⟨v, hv_len, sInner, hsInner⟩
    have hv_bound : v.length ≤ cw' * (x.length + 1) ^ kw' := le_trans hv_len hcw_le
    refine ⟨v, hv_bound, ?_⟩
    set z := pairWord x v
    have hz_len : z.length = 2 * x.length + v.length + 1 := pairWord_length x v
    have hv_tot : v.length ≤ cw' * (x.length + 1) ^ K_tot :=
      le_trans hv_bound (Nat.mul_le_mul_left cw' hpow_kw')
    have hz_tot : z.length ≤ (2 + cw') * (x.length + 1) ^ K_tot := by
      have : (2 + cw') * (x.length + 1) ^ K_tot =
          2 * (x.length + 1) ^ K_tot + cw' * (x.length + 1) ^ K_tot := by ring
      omega
    rcases T.halts x with ⟨sT, hsT⟩
    have hsT_tot : sT ≤ T.c * (x.length + 1) ^ K_tot :=
      le_trans (evalProg_steps_le hsT) (Nat.mul_le_mul_left T.c hpow_Tk)
    have hxP : evalProg .unpairFst z (z.length + 1) = some (x, z.length + 1) := by
      unfold evalProg; simp [z]
    have hvP : evalProg .unpairSnd z (z.length + 1) = some (v, z.length + 1) := by
      unfold evalProg; simp [z]
    have hTx : evalProg Tx z (1 + (z.length + 1) + sT) =
        some (T.fn x, 1 + (z.length + 1) + sT) :=
      evalProg_comp hxP (evalProg_at_used hsT) (Nat.le_refl _)
    have hrepM : evalProg (.repZero cw kw) (T.fn x) (cw * ((T.fn x).length + 1) ^ kw + 1) =
        some (List.replicate (cw * ((T.fn x).length + 1) ^ kw) false,
          cw * ((T.fn x).length + 1) ^ kw + 1) := by
      unfold evalProg; simp
    have hTm := evalProg_comp hTx hrepM (Nat.le_refl _)
    have hrepT : evalProg (.repZero ct kt) (T.fn x) (ct * ((T.fn x).length + 1) ^ kt + 1) =
        some (List.replicate (ct * ((T.fn x).length + 1) ^ kt) false,
          ct * ((T.fn x).length + 1) ^ kt + 1) := by
      unfold evalProg; simp
    have hTt := evalProg_comp hTx hrepT (Nat.le_refl _)
    have hle := evalProg_leLen hvP hTm (Nat.le_refl _)
    simp only [hv_len, List.length_replicate, decide_true] at hle
    have hcode : evalProg (.const (unary (encodeProg pB))) z (encodeProg pB + 2) =
        some (unary (encodeProg pB), encodeProg pB + 2) := by
      unfold evalProg; simp
    have hpairXV := evalProg_pair hTx hvP (Nat.le_refl _)
    have hsim := evalProg_sim (bk := .wordLen) hcode hpairXV hTt (Nat.le_refl _)
    simp only [unaryLen_unary, decodeProg_encodeProg, evalBudget, List.length_replicate,
      hsInner] at hsim
    have hhead := evalProg_comp hsim (evalProg_headBit_exact (true :: [true])) (Nat.le_refl _)
    have htail := evalProg_comp hsim (by unfold evalProg; simp :
      evalProg .tail (true :: [true]) 1 = some ([true], 1)) (Nat.le_refl _)
    have heqT := evalProg_comp htail (by unfold evalProg; simp :
      evalProg (.eqConst [true]) [true] 3 = some ([true], 3)) (Nat.le_refl _)
    have hbr2 := evalProg_branch_true (f := .const [false]) hhead rfl heqT (Nat.le_refl _)
    have hbr1 := evalProg_branch_true (f := .const [false]) hle rfl hbr2 (Nat.le_refl _)
    have hsim_prod : (encodeProg pB + 1) * (ct * ((T.fn x).length + 1) ^ kt + 1) ≤
        C_sim * (x.length + 1) ^ K_tot := by
      have h1 : ct * ((T.fn x).length + 1) ^ kt + 1 ≤ (ct_in + 1) * (x.length + 1) ^ K_tot := by
        have : (ct_in + 1) * (x.length + 1) ^ K_tot =
            ct_in * (x.length + 1) ^ K_tot + (x.length + 1) ^ K_tot := by ring
        omega
      calc (encodeProg pB + 1) * (ct * ((T.fn x).length + 1) ^ kt + 1)
          ≤ (encodeProg pB + 1) * ((ct_in + 1) * (x.length + 1) ^ K_tot) :=
            Nat.mul_le_mul_left _ h1
        _ = C_sim * (x.length + 1) ^ K_tot := by ring
    exact ⟨_, evalProg_fuel_mono _ verProg z [true] _ (C_tot * (x.length + 1) ^ K_tot) hbr1 (by
      have hC : C_tot * (x.length + 1) ^ K_tot =
          32 * (x.length + 1) ^ K_tot + 12 * ((2 + cw') * (x.length + 1) ^ K_tot) +
          12 * (T.c * (x.length + 1) ^ K_tot) + 12 * (C_len * (x.length + 1) ^ K_tot) +
          12 * (cw' * (x.length + 1) ^ K_tot) + 12 * (ct_in * (x.length + 1) ^ K_tot) +
          4 * (C_sim * (x.length + 1) ^ K_tot) +
          4 * ((encodeProg pB + 2) * (x.length + 1) ^ K_tot) := by
        dsimp only [C_tot]; ring
      have hcode_le : encodeProg pB + 2 ≤ (encodeProg pB + 2) * (x.length + 1) ^ K_tot :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega)⟩
  · rintro ⟨v, _, used, hev⟩
    set z := pairWord x v
    rcases T.halts x with ⟨sT, hsT⟩
    have hxP : evalProg .unpairFst z (z.length + 1) = some (x, z.length + 1) := by
      unfold evalProg; simp [z]
    have hvP : evalProg .unpairSnd z (z.length + 1) = some (v, z.length + 1) := by
      unfold evalProg; simp [z]
    have hTx := evalProg_comp hxP (evalProg_at_used hsT) (Nat.le_refl _)
    have hrepM : evalProg (.repZero cw kw) (T.fn x) (cw * ((T.fn x).length + 1) ^ kw + 1) =
        some (List.replicate (cw * ((T.fn x).length + 1) ^ kw) false,
          cw * ((T.fn x).length + 1) ^ kw + 1) := by
      unfold evalProg; simp
    have hTm := evalProg_comp hTx hrepM (Nat.le_refl _)
    have hconstF : evalProg (.const [false]) z 2 = some ([false], 2) := by simp [evalProg]
    by_cases hv_len : v.length ≤ cw * ((T.fn x).length + 1) ^ kw
    · have hle := evalProg_leLen hvP hTm (Nat.le_refl _)
      simp only [hv_len, List.length_replicate, decide_true] at hle
      have hrepT : evalProg (.repZero ct kt) (T.fn x) (ct * ((T.fn x).length + 1) ^ kt + 1) =
          some (List.replicate (ct * ((T.fn x).length + 1) ^ kt) false,
            ct * ((T.fn x).length + 1) ^ kt + 1) := by
        unfold evalProg; simp
      have hTt := evalProg_comp hTx hrepT (Nat.le_refl _)
      have hcode : evalProg (.const (unary (encodeProg pB))) z (encodeProg pB + 2) =
          some (unary (encodeProg pB), encodeProg pB + 2) := by
        unfold evalProg; simp
      have hpairXV := evalProg_pair hTx hvP (Nat.le_refl _)
      have hsim := evalProg_sim (bk := .wordLen) hcode hpairXV hTt (Nat.le_refl _)
      simp only [unaryLen_unary, decodeProg_encodeProg, evalBudget, List.length_replicate] at hsim
      cases hinner : evalProg pB (pairWord (T.fn x) v) (ct * ((T.fn x).length + 1) ^ kt) with
      | none =>
          rw [hinner] at hsim
          have hhead := evalProg_comp hsim (evalProg_headBit_exact [false]) (Nat.le_refl _)
          have hbr2 := evalProg_branch_false
            (t := .comp (.eqConst [true]) (.comp .tail Tsim)) hhead rfl hconstF (Nat.le_refl _)
          have hfalse := evalProg_branch_true (f := .const [false]) hle rfl hbr2 (Nat.le_refl _)
          have hEq := (evalProg_unique hev hfalse).1
          simp at hEq
      | some r =>
          rcases r with ⟨out, sInner⟩
          rw [hinner] at hsim
          have hhead := evalProg_comp hsim (evalProg_headBit_exact (true :: out)) (Nat.le_refl _)
          have htail := evalProg_comp hsim (by unfold evalProg; simp :
            evalProg .tail (true :: out) 1 = some (out, 1)) (Nat.le_refl _)
          have heqOut := evalProg_comp htail (by unfold evalProg; simp :
            evalProg (.eqConst [true]) out (out.length + 1 + 1) =
              some ([decide (out = [true])], out.length + 1 + 1)) (Nat.le_refl _)
          have hbr2 := evalProg_branch_true (f := .const [false]) hhead rfl heqOut (Nat.le_refl _)
          have hres := evalProg_branch_true (f := .const [false]) hle rfl hbr2 (Nat.le_refl _)
          have hEq := (evalProg_unique hev hres).1
          simp only [List.cons.injEq, and_true] at hEq
          have hout : out = [true] := by simpa using hEq.symm
          subst hout
          exact ⟨v, hv_len, sInner, hinner⟩
    · have hle := evalProg_leLen hvP hTm (Nat.le_refl _)
      simp only [hv_len, List.length_replicate, decide_false] at hle
      have hfalse := evalProg_branch_false
        (t := .branch (.comp .headBit Tsim)
          (.comp (.eqConst [true]) (.comp .tail Tsim)) (.const [false]))
        hle rfl hconstF (Nat.le_refl _)
      have hEq := (evalProg_unique hev hfalse).1
      simp at hEq

/-- `InNP` is closed under `InP`-guarded conditional branching. -/
theorem inNP_branch_inP {P A B : Lang} (hP : InP P) (hA : InNP A) (hB : InNP B) :
    InNP (fun x => if P x then A x else B x) := by
  rcases hP with ⟨pP, cP, kP, hpP⟩
  rcases hA with ⟨pA, cwA, kwA, ctA, ktA, hpA⟩
  rcases hB with ⟨pB, cwB, kwB, ctB, ktB, hpB⟩
  let TsimA : WProg := .sim .wordLen (.const (unary (encodeProg pA))) .id
    (.comp (.repZero ctA ktA) .unpairFst)
  let TsimB : WProg := .sim .wordLen (.const (unary (encodeProg pB))) .id
    (.comp (.repZero ctB ktB) .unpairFst)
  let branchA : WProg :=
    .branch (.leLen .unpairSnd (.comp (.repZero cwA kwA) .unpairFst))
      (.branch (.comp .headBit TsimA)
        (.comp (.eqConst [true]) (.comp .tail TsimA))
        (.const [false]))
      (.const [false])
  let branchB : WProg :=
    .branch (.leLen .unpairSnd (.comp (.repZero cwB kwB) .unpairFst))
      (.branch (.comp .headBit TsimB)
        (.comp (.eqConst [true]) (.comp .tail TsimB))
        (.const [false]))
      (.const [false])
  let verProg : WProg := .branch (.comp pP .unpairFst) branchA branchB
  let cw := max cwA cwB
  let kw := max kwA kwB
  let K_tot := max (max kP (max kwA kwB)) (max (max ktA ktB) 1)
  let C_simA := (encodeProg pA + 1) * (ctA + 1)
  let C_simB := (encodeProg pB + 1) * (ctB + 1)
  let C_tot := 64 + cP + 12 * (2 + cw) + 12 * (cwA + cwB) + 12 * (ctA + ctB) +
      4 * (C_simA + C_simB) + 4 * (encodeProg pA + encodeProg pB + 4)
  refine ⟨verProg, cw, kw, C_tot, K_tot, fun x => ?_⟩
  have hpow0 : 1 ≤ (x.length + 1) ^ K_tot := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hpow_lin : x.length + 1 ≤ (x.length + 1) ^ K_tot := by
    simpa using succ_pow_le_succ_pow x.length (show 1 ≤ K_tot by omega)
  have hpow_kP : (x.length + 1) ^ kP ≤ (x.length + 1) ^ K_tot :=
    succ_pow_le_succ_pow x.length (by omega)
  have hpow_kwA : (x.length + 1) ^ kwA ≤ (x.length + 1) ^ K_tot :=
    succ_pow_le_succ_pow x.length (by omega)
  have hpow_kwB : (x.length + 1) ^ kwB ≤ (x.length + 1) ^ K_tot :=
    succ_pow_le_succ_pow x.length (by omega)
  have hpow_ktA : (x.length + 1) ^ ktA ≤ (x.length + 1) ^ K_tot :=
    succ_pow_le_succ_pow x.length (by omega)
  have hpow_ktB : (x.length + 1) ^ ktB ≤ (x.length + 1) ^ K_tot :=
    succ_pow_le_succ_pow x.length (by omega)
  have hpow_kw : (x.length + 1) ^ kw ≤ (x.length + 1) ^ K_tot :=
    succ_pow_le_succ_pow x.length (by omega)
  rcases hpP x with ⟨sP, hsP⟩
  have hsP_tot : sP ≤ cP * (x.length + 1) ^ K_tot :=
    le_trans (evalProg_steps_le hsP) (Nat.mul_le_mul_left cP hpow_kP)
  cases hPx : P x with
  | true =>
      simp only [hPx, ite_true]
      rw [hpA x]
      constructor
      · rintro ⟨v, hv_len, sInner, hsInner⟩
        have hv_bound : v.length ≤ cw * (x.length + 1) ^ kw :=
          le_trans hv_len (Nat.mul_le_mul (le_max_left _ _)
            (succ_pow_le_succ_pow x.length (le_max_left _ _)))
        refine ⟨v, hv_bound, ?_⟩
        set z := pairWord x v
        have hz_len : z.length = 2 * x.length + v.length + 1 := pairWord_length x v
        have hv_tot : v.length ≤ cw * (x.length + 1) ^ K_tot :=
          le_trans hv_bound (Nat.mul_le_mul_left cw hpow_kw)
        have hz_tot : z.length ≤ (2 + cw) * (x.length + 1) ^ K_tot := by
          have : (2 + cw) * (x.length + 1) ^ K_tot =
              2 * (x.length + 1) ^ K_tot + cw * (x.length + 1) ^ K_tot := by ring
          omega
        have hxP : evalProg .unpairFst z (z.length + 1) = some (x, z.length + 1) := by
          unfold evalProg; simp [z]
        have hvP : evalProg .unpairSnd z (z.length + 1) = some (v, z.length + 1) := by
          unfold evalProg; simp [z]
        have hcond := evalProg_comp hxP (evalProg_at_used hsP) (Nat.le_refl _)
        have hrepM : evalProg (.repZero cwA kwA) x (cwA * (x.length + 1) ^ kwA + 1) =
            some (List.replicate (cwA * (x.length + 1) ^ kwA) false,
              cwA * (x.length + 1) ^ kwA + 1) := by
          unfold evalProg; simp
        have hTm := evalProg_comp hxP hrepM (Nat.le_refl _)
        have hle := evalProg_leLen hvP hTm (Nat.le_refl _)
        simp only [hv_len, List.length_replicate, decide_true] at hle
        have hrepT : evalProg (.repZero ctA ktA) x (ctA * (x.length + 1) ^ ktA + 1) =
            some (List.replicate (ctA * (x.length + 1) ^ ktA) false,
              ctA * (x.length + 1) ^ ktA + 1) := by
          unfold evalProg; simp
        have hTt := evalProg_comp hxP hrepT (Nat.le_refl _)
        have hcode : evalProg (.const (unary (encodeProg pA))) z (encodeProg pA + 2) =
            some (unary (encodeProg pA), encodeProg pA + 2) := by
          unfold evalProg; simp
        have hid : evalProg .id z 1 = some (z, 1) := by unfold evalProg; simp
        have hsim := evalProg_sim (bk := .wordLen) hcode hid hTt (Nat.le_refl _)
        simp only [unaryLen_unary, decodeProg_encodeProg, evalBudget, List.length_replicate,
          z, hsInner] at hsim
        have hhead := evalProg_comp hsim (evalProg_headBit_exact (true :: [true])) (Nat.le_refl _)
        have htail := evalProg_comp hsim (by unfold evalProg; simp :
          evalProg .tail (true :: [true]) 1 = some ([true], 1)) (Nat.le_refl _)
        have heqT := evalProg_comp htail (by unfold evalProg; simp :
          evalProg (.eqConst [true]) [true] 3 = some ([true], 3)) (Nat.le_refl _)
        have hbr2 := evalProg_branch_true (f := .const [false]) hhead rfl heqT (Nat.le_refl _)
        have hbr1 := evalProg_branch_true (f := .const [false]) hle rfl hbr2 (Nat.le_refl _)
        have hbr0 := evalProg_branch_true (f := branchB) hcond (by simp [headBool, hPx]) hbr1
          (Nat.le_refl _)
        have hsim_prod : (encodeProg pA + 1) * (ctA * (x.length + 1) ^ ktA + 1) ≤
            C_simA * (x.length + 1) ^ K_tot := by
          have h1 : ctA * (x.length + 1) ^ ktA + 1 ≤ (ctA + 1) * (x.length + 1) ^ K_tot := by
            have ha := Nat.mul_le_mul_left ctA hpow_ktA
            have : (ctA + 1) * (x.length + 1) ^ K_tot =
                ctA * (x.length + 1) ^ K_tot + (x.length + 1) ^ K_tot := by ring
            omega
          calc (encodeProg pA + 1) * (ctA * (x.length + 1) ^ ktA + 1)
              ≤ (encodeProg pA + 1) * ((ctA + 1) * (x.length + 1) ^ K_tot) :=
                Nat.mul_le_mul_left _ h1
            _ = C_simA * (x.length + 1) ^ K_tot := by ring
        exact ⟨_, evalProg_fuel_mono _ verProg z [true] _ (C_tot * (x.length + 1) ^ K_tot) hbr0 (by
          have hzl : (pairWord x v).length = z.length := rfl
          have hcwA_tot : cwA * (x.length + 1) ^ kwA ≤ cwA * (x.length + 1) ^ K_tot :=
            Nat.mul_le_mul_left cwA hpow_kwA
          have hctA_tot : ctA * (x.length + 1) ^ ktA ≤ ctA * (x.length + 1) ^ K_tot :=
            Nat.mul_le_mul_left ctA hpow_ktA
          have hcode_le : encodeProg pA + 2 ≤
              (encodeProg pA + encodeProg pB + 4) * (x.length + 1) ^ K_tot :=
            le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
          have hC : C_tot * (x.length + 1) ^ K_tot =
              64 * (x.length + 1) ^ K_tot + cP * (x.length + 1) ^ K_tot +
              12 * ((2 + cw) * (x.length + 1) ^ K_tot) +
              12 * ((cwA + cwB) * (x.length + 1) ^ K_tot) +
              12 * ((ctA + ctB) * (x.length + 1) ^ K_tot) +
              4 * ((C_simA + C_simB) * (x.length + 1) ^ K_tot) +
              4 * ((encodeProg pA + encodeProg pB + 4) * (x.length + 1) ^ K_tot) := by
            dsimp only [C_tot]; ring
          have h1 : (cwA + cwB) * (x.length + 1) ^ K_tot =
              cwA * (x.length + 1) ^ K_tot + cwB * (x.length + 1) ^ K_tot := by ring
          have h2 : (ctA + ctB) * (x.length + 1) ^ K_tot =
              ctA * (x.length + 1) ^ K_tot + ctB * (x.length + 1) ^ K_tot := by ring
          have h3 : (C_simA + C_simB) * (x.length + 1) ^ K_tot =
              C_simA * (x.length + 1) ^ K_tot + C_simB * (x.length + 1) ^ K_tot := by ring
          omega)⟩
      · rintro ⟨v, _, used, hev⟩
        set z := pairWord x v
        have hxP : evalProg .unpairFst z (z.length + 1) = some (x, z.length + 1) := by
          unfold evalProg; simp [z]
        have hvP : evalProg .unpairSnd z (z.length + 1) = some (v, z.length + 1) := by
          unfold evalProg; simp [z]
        have hcond := evalProg_comp hxP (evalProg_at_used hsP) (Nat.le_refl _)
        have hrepM : evalProg (.repZero cwA kwA) x (cwA * (x.length + 1) ^ kwA + 1) =
            some (List.replicate (cwA * (x.length + 1) ^ kwA) false,
              cwA * (x.length + 1) ^ kwA + 1) := by
          unfold evalProg; simp
        have hTm := evalProg_comp hxP hrepM (Nat.le_refl _)
        have hconstF : evalProg (.const [false]) z 2 = some ([false], 2) := by simp [evalProg]
        by_cases hv_len : v.length ≤ cwA * (x.length + 1) ^ kwA
        · have hle := evalProg_leLen hvP hTm (Nat.le_refl _)
          simp only [hv_len, List.length_replicate, decide_true] at hle
          have hrepT : evalProg (.repZero ctA ktA) x (ctA * (x.length + 1) ^ ktA + 1) =
              some (List.replicate (ctA * (x.length + 1) ^ ktA) false,
                ctA * (x.length + 1) ^ ktA + 1) := by
            unfold evalProg; simp
          have hTt := evalProg_comp hxP hrepT (Nat.le_refl _)
          have hcode : evalProg (.const (unary (encodeProg pA))) z (encodeProg pA + 2) =
              some (unary (encodeProg pA), encodeProg pA + 2) := by
            unfold evalProg; simp
          have hid : evalProg .id z 1 = some (z, 1) := by unfold evalProg; simp
          have hsim := evalProg_sim (bk := .wordLen) hcode hid hTt (Nat.le_refl _)
          simp only [unaryLen_unary, decodeProg_encodeProg, evalBudget, List.length_replicate,
            z] at hsim
          cases hinner : evalProg pA (pairWord x v) (ctA * (x.length + 1) ^ ktA) with
          | none =>
              rw [hinner] at hsim
              have hhead := evalProg_comp hsim (evalProg_headBit_exact [false]) (Nat.le_refl _)
              have hbr2 := evalProg_branch_false
                (t := .comp (.eqConst [true]) (.comp .tail TsimA)) hhead rfl hconstF (Nat.le_refl _)
              have hbr1 := evalProg_branch_true (f := .const [false]) hle rfl hbr2 (Nat.le_refl _)
              have hfalse := evalProg_branch_true (f := branchB) hcond
                (by simp [headBool, hPx]) hbr1 (Nat.le_refl _)
              have hEq := (evalProg_unique hev hfalse).1
              simp at hEq
          | some r =>
              rcases r with ⟨out, sInner⟩
              rw [hinner] at hsim
              have hhead := evalProg_comp hsim (evalProg_headBit_exact (true :: out)) (Nat.le_refl _)
              have htail := evalProg_comp hsim (by unfold evalProg; simp :
                evalProg .tail (true :: out) 1 = some (out, 1)) (Nat.le_refl _)
              have heqOut := evalProg_comp htail (by unfold evalProg; simp :
                evalProg (.eqConst [true]) out (out.length + 1 + 1) =
                  some ([decide (out = [true])], out.length + 1 + 1)) (Nat.le_refl _)
              have hbr2 := evalProg_branch_true (f := .const [false]) hhead rfl heqOut (Nat.le_refl _)
              have hbr1 := evalProg_branch_true (f := .const [false]) hle rfl hbr2 (Nat.le_refl _)
              have hres := evalProg_branch_true (f := branchB) hcond
                (by simp [headBool, hPx]) hbr1 (Nat.le_refl _)
              have hEq := (evalProg_unique hev hres).1
              simp only [List.cons.injEq, and_true] at hEq
              have hout : out = [true] := by simpa using hEq.symm
              subst hout
              exact ⟨v, hv_len, sInner, hinner⟩
        · have hle := evalProg_leLen hvP hTm (Nat.le_refl _)
          simp only [hv_len, List.length_replicate, decide_false] at hle
          have hbr1 := evalProg_branch_false
            (t := .branch (.comp .headBit TsimA)
              (.comp (.eqConst [true]) (.comp .tail TsimA)) (.const [false]))
            hle rfl hconstF (Nat.le_refl _)
          have hfalse := evalProg_branch_true (f := branchB) hcond
            (by simp [headBool, hPx]) hbr1 (Nat.le_refl _)
          have hEq := (evalProg_unique hev hfalse).1
          simp at hEq
  | false =>
      simp only [hPx, Bool.false_eq_true, ite_false]
      rw [hpB x]
      constructor
      · rintro ⟨v, hv_len, sInner, hsInner⟩
        have hv_bound : v.length ≤ cw * (x.length + 1) ^ kw :=
          le_trans hv_len (Nat.mul_le_mul (le_max_right _ _)
            (succ_pow_le_succ_pow x.length (le_max_right _ _)))
        refine ⟨v, hv_bound, ?_⟩
        set z := pairWord x v
        have hz_len : z.length = 2 * x.length + v.length + 1 := pairWord_length x v
        have hv_tot : v.length ≤ cw * (x.length + 1) ^ K_tot :=
          le_trans hv_bound (Nat.mul_le_mul_left cw hpow_kw)
        have hz_tot : z.length ≤ (2 + cw) * (x.length + 1) ^ K_tot := by
          have : (2 + cw) * (x.length + 1) ^ K_tot =
              2 * (x.length + 1) ^ K_tot + cw * (x.length + 1) ^ K_tot := by ring
          omega
        have hxP : evalProg .unpairFst z (z.length + 1) = some (x, z.length + 1) := by
          unfold evalProg; simp [z]
        have hvP : evalProg .unpairSnd z (z.length + 1) = some (v, z.length + 1) := by
          unfold evalProg; simp [z]
        have hcond := evalProg_comp hxP (evalProg_at_used hsP) (Nat.le_refl _)
        have hrepM : evalProg (.repZero cwB kwB) x (cwB * (x.length + 1) ^ kwB + 1) =
            some (List.replicate (cwB * (x.length + 1) ^ kwB) false,
              cwB * (x.length + 1) ^ kwB + 1) := by
          unfold evalProg; simp
        have hTm := evalProg_comp hxP hrepM (Nat.le_refl _)
        have hle := evalProg_leLen hvP hTm (Nat.le_refl _)
        simp only [hv_len, List.length_replicate, decide_true] at hle
        have hrepT : evalProg (.repZero ctB ktB) x (ctB * (x.length + 1) ^ ktB + 1) =
            some (List.replicate (ctB * (x.length + 1) ^ ktB) false,
              ctB * (x.length + 1) ^ ktB + 1) := by
          unfold evalProg; simp
        have hTt := evalProg_comp hxP hrepT (Nat.le_refl _)
        have hcode : evalProg (.const (unary (encodeProg pB))) z (encodeProg pB + 2) =
            some (unary (encodeProg pB), encodeProg pB + 2) := by
          unfold evalProg; simp
        have hid : evalProg .id z 1 = some (z, 1) := by unfold evalProg; simp
        have hsim := evalProg_sim (bk := .wordLen) hcode hid hTt (Nat.le_refl _)
        simp only [unaryLen_unary, decodeProg_encodeProg, evalBudget, List.length_replicate,
          z, hsInner] at hsim
        have hhead := evalProg_comp hsim (evalProg_headBit_exact (true :: [true])) (Nat.le_refl _)
        have htail := evalProg_comp hsim (by unfold evalProg; simp :
          evalProg .tail (true :: [true]) 1 = some ([true], 1)) (Nat.le_refl _)
        have heqT := evalProg_comp htail (by unfold evalProg; simp :
          evalProg (.eqConst [true]) [true] 3 = some ([true], 3)) (Nat.le_refl _)
        have hbr2 := evalProg_branch_true (f := .const [false]) hhead rfl heqT (Nat.le_refl _)
        have hbr1 := evalProg_branch_true (f := .const [false]) hle rfl hbr2 (Nat.le_refl _)
        have hbr0 := evalProg_branch_false (t := branchA) hcond (by simp [headBool, hPx]) hbr1
          (Nat.le_refl _)
        have hsim_prod : (encodeProg pB + 1) * (ctB * (x.length + 1) ^ ktB + 1) ≤
            C_simB * (x.length + 1) ^ K_tot := by
          have h1 : ctB * (x.length + 1) ^ ktB + 1 ≤ (ctB + 1) * (x.length + 1) ^ K_tot := by
            have ha := Nat.mul_le_mul_left ctB hpow_ktB
            have : (ctB + 1) * (x.length + 1) ^ K_tot =
                ctB * (x.length + 1) ^ K_tot + (x.length + 1) ^ K_tot := by ring
            omega
          calc (encodeProg pB + 1) * (ctB * (x.length + 1) ^ ktB + 1)
              ≤ (encodeProg pB + 1) * ((ctB + 1) * (x.length + 1) ^ K_tot) :=
                Nat.mul_le_mul_left _ h1
            _ = C_simB * (x.length + 1) ^ K_tot := by ring
        exact ⟨_, evalProg_fuel_mono _ verProg z [true] _ (C_tot * (x.length + 1) ^ K_tot) hbr0 (by
          have hzl : (pairWord x v).length = z.length := rfl
          have hcwB_tot : cwB * (x.length + 1) ^ kwB ≤ cwB * (x.length + 1) ^ K_tot :=
            Nat.mul_le_mul_left cwB hpow_kwB
          have hctB_tot : ctB * (x.length + 1) ^ ktB ≤ ctB * (x.length + 1) ^ K_tot :=
            Nat.mul_le_mul_left ctB hpow_ktB
          have hcode_le : encodeProg pB + 2 ≤
              (encodeProg pA + encodeProg pB + 4) * (x.length + 1) ^ K_tot :=
            le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
          have hC : C_tot * (x.length + 1) ^ K_tot =
              64 * (x.length + 1) ^ K_tot + cP * (x.length + 1) ^ K_tot +
              12 * ((2 + cw) * (x.length + 1) ^ K_tot) +
              12 * ((cwA + cwB) * (x.length + 1) ^ K_tot) +
              12 * ((ctA + ctB) * (x.length + 1) ^ K_tot) +
              4 * ((C_simA + C_simB) * (x.length + 1) ^ K_tot) +
              4 * ((encodeProg pA + encodeProg pB + 4) * (x.length + 1) ^ K_tot) := by
            dsimp only [C_tot]; ring
          have h1 : (cwA + cwB) * (x.length + 1) ^ K_tot =
              cwA * (x.length + 1) ^ K_tot + cwB * (x.length + 1) ^ K_tot := by ring
          have h2 : (ctA + ctB) * (x.length + 1) ^ K_tot =
              ctA * (x.length + 1) ^ K_tot + ctB * (x.length + 1) ^ K_tot := by ring
          have h3 : (C_simA + C_simB) * (x.length + 1) ^ K_tot =
              C_simA * (x.length + 1) ^ K_tot + C_simB * (x.length + 1) ^ K_tot := by ring
          omega)⟩
      · rintro ⟨v, _, used, hev⟩
        set z := pairWord x v
        have hxP : evalProg .unpairFst z (z.length + 1) = some (x, z.length + 1) := by
          unfold evalProg; simp [z]
        have hvP : evalProg .unpairSnd z (z.length + 1) = some (v, z.length + 1) := by
          unfold evalProg; simp [z]
        have hcond := evalProg_comp hxP (evalProg_at_used hsP) (Nat.le_refl _)
        have hrepM : evalProg (.repZero cwB kwB) x (cwB * (x.length + 1) ^ kwB + 1) =
            some (List.replicate (cwB * (x.length + 1) ^ kwB) false,
              cwB * (x.length + 1) ^ kwB + 1) := by
          unfold evalProg; simp
        have hTm := evalProg_comp hxP hrepM (Nat.le_refl _)
        have hconstF : evalProg (.const [false]) z 2 = some ([false], 2) := by simp [evalProg]
        by_cases hv_len : v.length ≤ cwB * (x.length + 1) ^ kwB
        · have hle := evalProg_leLen hvP hTm (Nat.le_refl _)
          simp only [hv_len, List.length_replicate, decide_true] at hle
          have hrepT : evalProg (.repZero ctB ktB) x (ctB * (x.length + 1) ^ ktB + 1) =
              some (List.replicate (ctB * (x.length + 1) ^ ktB) false,
                ctB * (x.length + 1) ^ ktB + 1) := by
            unfold evalProg; simp
          have hTt := evalProg_comp hxP hrepT (Nat.le_refl _)
          have hcode : evalProg (.const (unary (encodeProg pB))) z (encodeProg pB + 2) =
              some (unary (encodeProg pB), encodeProg pB + 2) := by
            unfold evalProg; simp
          have hid : evalProg .id z 1 = some (z, 1) := by unfold evalProg; simp
          have hsim := evalProg_sim (bk := .wordLen) hcode hid hTt (Nat.le_refl _)
          simp only [unaryLen_unary, decodeProg_encodeProg, evalBudget, List.length_replicate,
            z] at hsim
          cases hinner : evalProg pB (pairWord x v) (ctB * (x.length + 1) ^ ktB) with
          | none =>
              rw [hinner] at hsim
              have hhead := evalProg_comp hsim (evalProg_headBit_exact [false]) (Nat.le_refl _)
              have hbr2 := evalProg_branch_false
                (t := .comp (.eqConst [true]) (.comp .tail TsimB)) hhead rfl hconstF (Nat.le_refl _)
              have hbr1 := evalProg_branch_true (f := .const [false]) hle rfl hbr2 (Nat.le_refl _)
              have hfalse := evalProg_branch_false (t := branchA) hcond
                (by simp [headBool, hPx]) hbr1 (Nat.le_refl _)
              have hEq := (evalProg_unique hev hfalse).1
              simp at hEq
          | some r =>
              rcases r with ⟨out, sInner⟩
              rw [hinner] at hsim
              have hhead := evalProg_comp hsim (evalProg_headBit_exact (true :: out)) (Nat.le_refl _)
              have htail := evalProg_comp hsim (by unfold evalProg; simp :
                evalProg .tail (true :: out) 1 = some (out, 1)) (Nat.le_refl _)
              have heqOut := evalProg_comp htail (by unfold evalProg; simp :
                evalProg (.eqConst [true]) out (out.length + 1 + 1) =
                  some ([decide (out = [true])], out.length + 1 + 1)) (Nat.le_refl _)
              have hbr2 := evalProg_branch_true (f := .const [false]) hhead rfl heqOut (Nat.le_refl _)
              have hbr1 := evalProg_branch_true (f := .const [false]) hle rfl hbr2 (Nat.le_refl _)
              have hres := evalProg_branch_false (t := branchA) hcond
                (by simp [headBool, hPx]) hbr1 (Nat.le_refl _)
              have hEq := (evalProg_unique hev hres).1
              simp only [List.cons.injEq, and_true] at hEq
              have hout : out = [true] := by simpa using hEq.symm
              subst hout
              exact ⟨v, hv_len, sInner, hinner⟩
        · have hle := evalProg_leLen hvP hTm (Nat.le_refl _)
          simp only [hv_len, List.length_replicate, decide_false] at hle
          have hbr1 := evalProg_branch_false
            (t := .branch (.comp .headBit TsimB)
              (.comp (.eqConst [true]) (.comp .tail TsimB)) (.const [false]))
            hle rfl hconstF (Nat.le_refl _)
          have hfalse := evalProg_branch_false (t := branchA) hcond
            (by simp [headBool, hPx]) hbr1 (Nat.le_refl _)
          have hEq := (evalProg_unique hev hfalse).1
          simp at hEq

/-- `InNP` satisfies `ClosedUnderPDispatch` if and only if `InNP` is closed under complement
(`NP = co-NP`). -/
theorem inNP_closedUnderPDispatch_iff_compl :
    ClosedUnderPDispatch InNP ↔ (∀ L : Lang, InNP L → InNP (complLang L)) := by
  constructor
  · intro hC L hL
    exact hC.compl hL
  · intro hcompl
    exact
      { compl := fun hL => hcompl _ hL
        const := fun b => inP_subset_inNP (constLang_inP b)
        redM := fun hred hB => inNP_closed_under_redM hred hB
        branchP := fun hP hA hB => inNP_branch_inP hP hA hB }

/-- **Contrast 1 (`np_1tt_hard_collapse_iff_np_eq_conp`):**
Why complement closure is essential in Homer–Kurtz–Royer (`1993`):
1. `coBoundedHaltNP` is unconditionally `≤_{1-tt}^p`-hard for `InNP`.
2. `coBoundedHaltNP` is `≤_m^p`-hard for `InNP` **if and only if** `InNP = co-InNP`.
3. If every `≤_{1-tt}^p`-hard language for `InNP` is `≤_m^p`-hard for `InNP`, then `InNP = co-InNP`.
4. Conversely, if `InNP = co-InNP`, then `InNP` satisfies `ClosedUnderPDispatch` and for every
   fixed degree `d`, every `≤_{1-tt}^{O(n^d)}`-hard language for `InNP` is `≤_m^p`-hard for `InNP`
   (and `coBoundedHaltNP` is `≤_m^p`-complete for `InNP`). -/
theorem np_1tt_hard_collapse_iff_np_eq_conp :
    Is1TTHard InNP coBoundedHaltNP ∧
    (IsMHard InNP coBoundedHaltNP ↔ (∀ L : Lang, InNP L → InNP (complLang L))) ∧
    ((∀ H : Lang, Is1TTHard InNP H → IsMHard InNP H) →
      (∀ L : Lang, InNP L → InNP (complLang L))) ∧
    ((∀ L : Lang, InNP L → InNP (complLang L)) →
      IsMComplete InNP coBoundedHaltNP ∧
      ∀ (d : Nat) (H : Lang), Is1TTDegHard InNP d H → IsMHard InNP H) := by
  have hiff : IsMHard InNP coBoundedHaltNP ↔ (∀ L : Lang, InNP L → InNP (complLang L)) := by
    constructor
    · intro hm L hL
      rcases hm boundedHaltNP boundedHaltNP_inNP with ⟨T1, hT1⟩
      have hcoM : RedM coBoundedHaltNP boundedHaltNP := by
        refine ⟨T1, fun x => ?_⟩
        have h := hT1 x
        unfold coBoundedHaltNP complLang at h ⊢
        cases h1 : boundedHaltNP x <;> cases h2 : boundedHaltNP (T1.fn x) <;> simp [h1, h2] at h ⊢
      rcases boundedHaltNP_mHard_NP L hL with ⟨T2, hT2⟩
      have hLco : RedM (complLang L) coBoundedHaltNP := by
        refine ⟨T2, fun x => ?_⟩
        simp [complLang, coBoundedHaltNP, hT2 x]
      exact inNP_closed_under_redM (manyOne_trans hLco hcoM) boundedHaltNP_inNP
    · intro hcompl L hL
      rcases boundedHaltNP_mHard_NP (complLang L) (hcompl L hL) with ⟨T, hT⟩
      refine ⟨T, fun x => ?_⟩
      have h := hT x
      unfold coBoundedHaltNP complLang at h ⊢
      cases h1 : L x <;> cases h2 : boundedHaltNP (T.fn x) <;> simp [h1, h2] at h ⊢
  refine ⟨coBoundedHaltNP_1ttHard_NP, hiff, fun hall => hiff.mp (hall coBoundedHaltNP coBoundedHaltNP_1ttHard_NP),
    fun hcompl => ?_⟩
  have hC := inNP_closedUnderPDispatch_iff_compl.mpr hcompl
  exact ⟨⟨hcompl boundedHaltNP boundedHaltNP_inNP, hiff.mpr hcompl⟩,
    fun d H hH => hkr93_general_complement_closed_deg_collapse hC d hH⟩

/-! ## Section 4: Contrast 2 — Strict Separation of `≤_{2-tt}^p`-Hardness from `≤_m^p`-Hardness in `E` -/

/-- Effective enumeration of all polynomial-time transducers `f_e : Word → Word` indexed by
`e = Nat.pair (encodeProg p) (Nat.pair c k)`. -/
def enumPolyFn (e : Nat) (x : Word) : Word :=
  let p := decodeProg e.unpair.1
  let c := e.unpair.2.unpair.1
  let k := e.unpair.2.unpair.2
  match evalProg p x (c * (x.length + 1) ^ k) with
  | some (out, _) => out
  | none => []

/-- Every `PolyTransducer` appears in `enumPolyFn` at `Nat.pair (encodeProg T.prog) (Nat.pair T.c T.k)`. -/
theorem enumPolyFn_code (T : PolyTransducer) (x : Word) :
    enumPolyFn (Nat.pair (encodeProg T.prog) (Nat.pair T.c T.k)) x = T.fn x := by
  unfold enumPolyFn
  simp only [Nat.unpair_pair, decodeProg_encodeProg]
  rcases T.halts x with ⟨used, hrun⟩
  rw [hrun]

/-- Finite list of all binary words of exact length `n`. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (List.cons false) ++ (wordsOfLen n).map (List.cons true)

/-- Every binary word `w` of length `n` belongs to `wordsOfLen n`. -/
theorem mem_wordsOfLen : ∀ (w : Word), w ∈ wordsOfLen w.length
  | [] => by simp [wordsOfLen]
  | false :: ws => by
      simp only [List.length_cons, wordsOfLen, List.mem_append, List.mem_map]
      left
      exact ⟨ws, mem_wordsOfLen ws, rfl⟩
  | true :: ws => by
      simp only [List.length_cons, wordsOfLen, List.mem_append, List.mem_map]
      right
      exact ⟨ws, mem_wordsOfLen ws, rfl⟩

/-- Finite list of all binary words of length at most `N`. -/
def wordsUpTo : Nat → List Word
  | 0 => wordsOfLen 0
  | n + 1 => wordsOfLen (n + 1) ++ wordsUpTo n

/-- Every binary word `w` with `w.length ≤ N` belongs to `wordsUpTo N`. -/
theorem mem_wordsUpTo {w : Word} : ∀ {N : Nat}, w.length ≤ N → w ∈ wordsUpTo N
  | 0, h => by
      have h0 : w.length = 0 := by omega
      simpa [wordsUpTo, h0] using mem_wordsOfLen w
  | n + 1, h => by
      simp only [wordsUpTo, List.mem_append]
      by_cases heq : w.length = n + 1
      · left; simpa [heq] using mem_wordsOfLen w
      · right; exact mem_wordsUpTo (by omega)

/-- Stagewise XOR-splitting diagonalization state `(N, s)` where `N` is the frozen length
threshold and `s : Word → Bool` holds the split-bit assignment. -/
noncomputable def h2Stage : Nat → Nat × (Word → Bool)
  | 0 => (0, fun _ => false)
  | e + 1 => by
      classical
      let prev := h2Stage e
      let N := prev.1
      let s := prev.2
      let P : Prop := ∃ w : Word, ∃ b : Bool, ∃ u : Word, enumPolyFn e w = b :: u ∧ N ≤ u.length
      exact if h : P then
        let w := Classical.choose h
        let hb := Classical.choose_spec h
        let b := Classical.choose hb
        let hu := Classical.choose_spec hb
        let u := Classical.choose hu
        let val : Bool := if b then xor (!boundedHaltE w) (boundedHaltE u) else !boundedHaltE w
        (u.length + 1, fun v => if v = u then val else s v)
      else
        (N, s)

/-- Frozen length threshold `(h2Stage e).1` is monotone in `e`. -/
theorem h2Stage_fst_step (e : Nat) : (h2Stage e).1 ≤ (h2Stage (e + 1)).1 := by
  rw [h2Stage]
  dsimp only
  split
  · rename_i h
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
    omega
  · exact Nat.le_refl _

/-- Frozen length threshold `(h2Stage e).1` is monotone across arbitrary `e₁ ≤ e₂`. -/
theorem h2Stage_fst_mono {e₁ e₂ : Nat} (hle : e₁ ≤ e₂) :
    (h2Stage e₁).1 ≤ (h2Stage e₂).1 := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact le_trans ih (h2Stage_fst_step m)

/-- Once `u.length < (h2Stage e).1`, the split bit `(h2Stage e).2 u` is permanently frozen. -/
theorem h2Stage_snd_stable_step {e : Nat} {u : Word} (hu : u.length < (h2Stage e).1) :
    (h2Stage (e + 1)).2 u = (h2Stage e).2 u := by
  rw [h2Stage]
  dsimp only
  split
  · rename_i h
    dsimp only
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
    have hne : u ≠ Classical.choose (Classical.choose_spec (Classical.choose_spec h)) := by
      intro heq
      rw [heq] at hu
      omega
    exact ite_eq_right_iff.mpr fun heq => False.elim (hne heq)
  · rfl

/-- Stabilization across arbitrary `e₁ ≤ e₂`: frozen bits never change at later stages. -/
theorem h2Stage_snd_stable {e₁ e₂ : Nat} (hle : e₁ ≤ e₂) {u : Word}
    (hu : u.length < (h2Stage e₁).1) :
    (h2Stage e₂).2 u = (h2Stage e₁).2 u := by
  induction hle with
  | refl => rfl
  | @step m hm ih =>
      have hm_lt : u.length < (h2Stage m).1 := lt_of_lt_of_le hu (h2Stage_fst_mono hm)
      rw [h2Stage_snd_stable_step hm_lt, ih]

/-- Limit split-bit assignment `sFinal`: takes the permanently stabilized value of `(h2Stage e).2 u`
whenever `u` is eventually frozen, and `false` otherwise. -/
noncomputable def h2SFinal (u : Word) : Bool := by
  classical
  exact if h : ∃ e : Nat, u.length < (h2Stage e).1 then
    (h2Stage (Classical.choose h)).2 u
  else
    false

/-- At any stage `e` where `u.length < (h2Stage e).1`, `h2SFinal u = (h2Stage e).2 u`. -/
theorem h2SFinal_eq_stage {e : Nat} {u : Word} (hu : u.length < (h2Stage e).1) :
    h2SFinal u = (h2Stage e).2 u := by
  have hex : ∃ k : Nat, u.length < (h2Stage k).1 := ⟨e, hu⟩
  unfold h2SFinal
  simp only [hex, dite_true]
  set k := Classical.choose hex
  have hk : u.length < (h2Stage k).1 := Classical.choose_spec hex
  rcases Nat.le_total k e with hke | hek
  · exact (h2Stage_snd_stable hke hk).symm
  · exact h2Stage_snd_stable hek hu

/-- The XOR-split language `h2SplitLang`: encodes `boundedHaltE u` as the XOR of two queries
`false :: u` and `true :: u`, while diagonalizing against every polynomial-time many-one
reduction `boundedHaltE ≤_m^p h2SplitLang`. -/
noncomputable def h2SplitLang : Lang
  | [] => false
  | false :: u => h2SFinal u
  | true :: u => xor (h2SFinal u) (boundedHaltE u)

/-- `boundedHaltE ≤_{2-tt}^p h2SplitLang` via the 2-query `XOR` reduction
`q₁(x) = false :: x`, `q₂(x) = true :: x`. -/
theorem boundedHaltE_red2TT_h2SplitLang : Red2TT boundedHaltE h2SplitLang := by
  let T := PolyTransducer.append
    (PolyTransducer.const (encodeTwoTTBits xorTable))
    (PolyTransducer.pair (PolyTransducer.consBit false) (PolyTransducer.consBit true))
  refine ⟨T, fun x => ⟨false :: x, true :: x, ?_, ?_⟩⟩
  · simp [T, PolyTransducer.append, PolyTransducer.const, PolyTransducer.pair,
      PolyTransducer.consBit]
  · simp only [T, PolyTransducer.append, PolyTransducer.const, PolyTransducer.pair,
      PolyTransducer.consBit, twoTTOfWord_encodeTwoTTBits, evalTwoTT_xorTable, h2SplitLang]
    cases h2SFinal x <;> cases boundedHaltE x <;> rfl

/-- `h2SplitLang` is unconditionally `≤_{2-tt}^p`-hard for `InE`. -/
theorem h2SplitLang_2ttHard_E : Is2TTHard InE h2SplitLang :=
  fun L hL => redM_comp_red2TT (boundedHaltE_mHard_E L hL) boundedHaltE_red2TT_h2SplitLang

/-- `h2SplitLang` is NOT `≤_m^p`-hard for `InE`. -/
theorem h2SplitLang_not_mHard_E : ¬ IsMHard InE h2SplitLang := by
  intro hm
  rcases hm boundedHaltE boundedHaltE_inE with ⟨T, hT⟩
  let e : Nat := Nat.pair (encodeProg T.prog) (Nat.pair T.c T.k)
  have he_fn : ∀ w : Word, enumPolyFn e w = T.fn w := fun w => enumPolyFn_code T w
  let N : Nat := (h2Stage e).1
  by_cases hP : ∃ w : Word, ∃ b : Bool, ∃ u : Word, enumPolyFn e w = b :: u ∧ N ≤ u.length
  · -- Unbounded-range case: stage `e` explicitly flipped `h2SFinal u` to refute `T` on witness `w`.
    let w := Classical.choose hP
    let hb := Classical.choose_spec hP
    let b := Classical.choose hb
    let hu := Classical.choose_spec hb
    let u := Classical.choose hu
    have hspec : enumPolyFn e w = b :: u ∧ N ≤ u.length := Classical.choose_spec hu
    have hstage_eq : (h2Stage (e + 1)).1 = u.length + 1 ∧
        (h2Stage (e + 1)).2 u =
          (if b then xor (!boundedHaltE w) (boundedHaltE u) else !boundedHaltE w) := by
      rw [h2Stage]
      dsimp only
      split
      · exact ⟨rfl, ite_eq_left_iff.mpr fun hne => False.elim (hne rfl)⟩
      · contradiction
    have hu_lt : u.length < (h2Stage (e + 1)).1 := by omega
    have hs_val : h2SFinal u =
        (if b then xor (!boundedHaltE w) (boundedHaltE u) else !boundedHaltE w) := by
      rw [h2SFinal_eq_stage hu_lt, hstage_eq.2]
    have hTw : T.fn w = b :: u := by rw [← he_fn w]; exact hspec.1
    have hcontra := hT w
    rw [hTw] at hcontra
    cases hb_eq : b with
    | false =>
        rw [hb_eq] at hcontra hs_val
        simp only [h2SplitLang, hs_val, Bool.false_eq_true, ite_false] at hcontra
        cases hbw : boundedHaltE w <;> simp [hbw] at hcontra
    | true =>
        rw [hb_eq] at hcontra hs_val
        simp only [h2SplitLang, hs_val, ite_true] at hcontra
        cases hbw : boundedHaltE w <;> cases hbu : boundedHaltE u <;> simp [hbw, hbu] at hcontra
  · -- Bounded-range case: `(T.fn w).length ≤ N` for all `w`, so `boundedHaltE = h2SplitLang ∘ T`
    -- factors through a finite lookup table and lies in `InP`, contradicting `boundedHaltE_not_inP`.
    have hlen_le : ∀ w : Word, (T.fn w).length ≤ N := by
      intro w
      cases hw : T.fn w with
      | nil => simp
      | cons b u =>
          by_contra hgt
          apply hP
          refine ⟨w, b, u, ?_, by simp only [List.length_cons] at hgt; omega⟩
          rw [he_fn w, hw]
    let ws : List Word := (wordsUpTo N).filter h2SplitLang
    have hfin : InP (fun y => decide (y ∈ ws)) := finite_lang_inP ws
    have hpull : InP (fun x => decide (T.fn x ∈ ws)) := inP_comp_polyTransducer hfin T
    have heq : (fun x => decide (T.fn x ∈ ws)) = boundedHaltE := by
      funext x
      rw [hT x]
      have hmem_up : T.fn x ∈ wordsUpTo N := mem_wordsUpTo (hlen_le x)
      simp [ws, List.mem_filter, hmem_up]
    rw [heq] at hpull
    exact boundedHaltE_not_inP hpull

/-- **Contrast 2 (`twoTT_hard_strictly_weaker_than_m_hard_in_E`):**
In `E = DTIME(2^{O(n)})`, polynomial-time `2-tt`-hardness is STRICTLY weaker than `1-tt`-hardness
and many-one hardness: there exists an explicit language `H₂` (`h2SplitLang`) that is
`≤_{2-tt}^p`-hard for `InE`, yet NEITHER `≤_{1-tt}^p`-hard NOR `≤_m^p`-hard for `InE`. -/
theorem twoTT_hard_strictly_weaker_than_m_hard_in_E :
    ∃ H₂ : Lang, Is2TTHard InE H₂ ∧ ¬ Is1TTHard InE H₂ ∧ ¬ IsMHard InE H₂ :=
  ⟨h2SplitLang, h2SplitLang_2ttHard_E,
   fun h1 => h2SplitLang_not_mHard_E ((hkr93_1tt_hard_iff_m_hard_E h2SplitLang).mp h1),
   h2SplitLang_not_mHard_E⟩

/-- Algebraic `2-tt` `XOR` obstruction: `xor b₁ b₂` cannot be represented by any single-query
`OneTTMode` applied to either `b₁` or `b₂`. -/
theorem twoTT_xor_no_single_query_factor :
    (∀ m : OneTTMode, ¬ ∀ b₁ b₂ : Bool, evalTwoTT xorTable b₁ b₂ = evalMode m b₁) ∧
    (∀ m : OneTTMode, ¬ ∀ b₁ b₂ : Bool, evalTwoTT xorTable b₁ b₂ = evalMode m b₂) := by
  constructor
  · intro m h
    have h0 := h false false
    have h1 := h false true
    cases m <;> simp [evalTwoTT, xorTable, evalMode] at h0 h1
  · intro m h
    have h0 := h false false
    have h1 := h true false
    cases m <;> simp [evalTwoTT, xorTable, evalMode] at h0 h1

/-- Algebraic `2-tt` `AND` obstruction: `b₁ && b₂` cannot be represented by any single-query
`OneTTMode` applied to either `b₁` or `b₂`. -/
theorem twoTT_and_no_single_query_factor :
    (∀ m : OneTTMode, ¬ ∀ b₁ b₂ : Bool, evalTwoTT andTable b₁ b₂ = evalMode m b₁) ∧
    (∀ m : OneTTMode, ¬ ∀ b₁ b₂ : Bool, evalTwoTT andTable b₁ b₂ = evalMode m b₂) := by
  constructor
  · intro m h
    have h0 := h true false
    have h1 := h true true
    cases m <;> simp [evalTwoTT, andTable, evalMode] at h0 h1
  · intro m h
    have h0 := h false true
    have h1 := h true true
    cases m <;> simp [evalTwoTT, andTable, evalMode] at h0 h1

/-! ## Section 5: Flagship Theorem 3 — Kernel-Checked `rfl`/`decide` Witnesses -/

/-- Truth-table formulation of the HKR 4-mode diagonal rule: maps `(mode, lVal)` to the target
Boolean value placed in `D_L`. -/
def hkrModeDiagValue (m : OneTTMode) (lVal : Bool) : Bool :=
  match m with
  | .constFalse => true
  | .constTrue => false
  | .posId => lVal
  | .negNot => !lVal

/-- **Kernel-Checked Witness 1 (`hkr93_four_mode_cancellation_decide`):**
Exhaustively verified by `decide` over all `4 × 2 × 2 = 16` combinations of `(mode, lVal, hVal)`:
whenever `hkrModeDiagValue m lVal = evalMode m hVal`, the constant modes `constFalse` and
`constTrue` are impossible and `lVal = hVal` holds identically (double negation cancels `negNot`). -/
theorem hkr93_four_mode_cancellation_decide :
    ([OneTTMode.constFalse, .posId, .negNot, .constTrue].all fun m =>
      [false, true].all fun lVal =>
        [false, true].all fun hVal =>
          if hkrModeDiagValue m lVal == evalMode m hVal then
            (m != .constFalse) && (m != .constTrue) && (lVal == hVal)
          else true) = true := by
  decide

/-- **Kernel-Checked Witness 2 (`hkr93_twoTT_xor_and_obstruction_decide`):**
Exhaustively verified by `decide`: across all 4 `OneTTMode` values and both query projections,
neither `xorTable` nor `andTable` admits a 1-query factor. -/
theorem hkr93_twoTT_xor_and_obstruction_decide :
    ([OneTTMode.constFalse, .posId, .negNot, .constTrue].all fun m =>
      ([false, true].any fun b1 => [false, true].any fun b2 =>
        evalTwoTT xorTable b1 b2 != evalMode m b1) &&
      ([false, true].any fun b1 => [false, true].any fun b2 =>
        evalTwoTT xorTable b1 b2 != evalMode m b2) &&
      ([false, true].any fun b1 => [false, true].any fun b2 =>
        evalTwoTT andTable b1 b2 != evalMode m b1) &&
      ([false, true].any fun b1 => [false, true].any fun b2 =>
        evalTwoTT andTable b1 b2 != evalMode m b2)) = true := by
  decide

/-- **Kernel-Checked Witness 3 (`hkr93_mode_codec_roundtrip_rfl`):**
Concrete `rfl` verification of the 2-bit `OneTTMode` header codec and `TwoTTTable` `XOR`/`AND`
evaluation on concrete query payloads. -/
theorem hkr93_mode_codec_roundtrip_rfl :
    modeOfWord (encodeModeBits .constFalse ++ [true]) = .constFalse ∧
    modeOfWord (encodeModeBits .posId ++ [true]) = .posId ∧
    modeOfWord (encodeModeBits .negNot ++ [true]) = .negNot ∧
    modeOfWord (encodeModeBits .constTrue ++ [true]) = .constTrue ∧
    queryOfWord (encodeModeBits .negNot ++ [true, false, true]) = [true, false, true] ∧
    evalTwoTT (twoTTOfWord (encodeTwoTTBits xorTable ++ [])) true false = true ∧
    evalTwoTT (twoTTOfWord (encodeTwoTTBits xorTable ++ [])) true true = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Kernel-Checked Witness 4 (`hkr93_concrete_evalProg_rfl`):**
Concrete execution of `evalProg` on a `WProg` negating reduction (`negNot`) and positive reduction
(`posId`), confirming exact step-counted evaluation and Gödel round-trip. -/
theorem hkr93_concrete_evalProg_rfl :
    evalProg (.append (.const (encodeModeBits .negNot)) .id) [true] 10 =
      some ([true, false, true], 8) ∧
    evalProg (.append (.const (encodeModeBits .posId)) .id) [true] 10 =
      some ([false, true, true], 8) ∧
    decodeProg (encodeProg (.comp .notBit .headBit)) = .comp .notBit .headBit := by
  refine ⟨?_, ?_, decodeProg_encodeProg _⟩
  · exact evalProg_append (by unfold evalProg; simp [encodeModeBits] :
        evalProg (.const (encodeModeBits .negNot)) [true] 3 = some ([true, false], 3))
      (by unfold evalProg; simp : evalProg .id [true] 1 = some ([true], 1)) (by simp)
  · exact evalProg_append (by unfold evalProg; simp [encodeModeBits] :
        evalProg (.const (encodeModeBits .posId)) [true] 3 = some ([false, true], 3))
      (by unfold evalProg; simp : evalProg .id [true] 1 = some ([true], 1)) (by simp)

end PNP.HKR93

