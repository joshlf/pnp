/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.LY90PhaseDiagonalizerCore

/-!
# Longpré–Young (1990): Conditional `NP` Cook-over-Karp Speedup & Adaptive Prefix-Witness Search

This module formalizes Flagship Theorems 2 and 3 of
Luc Longpré & Paul Young (1990), *"Cook reducibility is faster than Karp reducibility in NP"*,
*Journal of Computer and System Sciences* **41**(3):389–401
(`doi:10.1016/0022-0000(90)90026-h`; preliminary version in *3rd IEEE Structure in Complexity
Theory*, pp. 293–302, 1988, `doi:10.1109/sct.1988.5288`), over the three-phase delayed
diagonalizer from `PNP.LY90PhaseDiagonalizerCore`.

## Main Results

1. **Flagship Theorem 2 (`ly90_cook_faster_than_karp_in_np`, Section 1):**
   Assuming `∃ L, InNP L ∧ ¬ InP L`, for every fixed degree `k ≥ 1`, constructs explicit
   languages `ly90LangA, ly90LangB ∈ InNP` with `¬ InP ly90LangA ∧ ¬ InP ly90LangB`, a uniform
   quadratic-time Cook reduction `∃ C, CookRedIn (fun n => C * (n + 1) ^ 2) A B`, and
   `¬ ManyOneRedIn (fun n => n ^ k + k) A B`.
2. **Flagship Theorem 3 (`ly90_adaptive_prefix_witness_speedup`, Section 2):**
   Explicit adaptive `m`-round binary-search oracle machine `prefixWitnessProg` recovering full
   `NP` witnesses from `ly90PrefixOracle V wLen` in `O(tL n + m · (n + m))` Cook steps,
   contrasted with deterministic time-transfer lower bounds for `NonAdaptiveOneTTRedIn` and
   `ManyOneRedIn`.
-/

namespace PNP.LY90

/-! ## Section 1: Flagship Theorem 2 — Longpré–Young Conditional `NP` Speedup -/

/-- Computes `encPair (encPair (natToUnary (s / 3)) (natToUnary (s % 3))) (natToUnary rem)`
where `(s, rem) = phaseOf x.length`, in `O(|x|^2)` steps. -/
def phaseInfoProg (codeP : Nat) : WordProg :=
  .comp toUnaryLenProg
    (.comp (ly90PhaseOfProg codeP)
      (mkPairProg (.comp (.pairL .id) divMod3Prog) (.pairR .id)))

/-- Evaluates `[decide ((phaseOf x.length).1 % 3 = 0)]` in `O(|x|^2)` steps. -/
def isEvenPhaseProg (codeP : Nat) : WordProg :=
  .branch (.pairR (.pairL (phaseInfoProg codeP)))
    (.const [true]) (.const [false]) (.const [false])

/-- Evaluates `[decide (s % 3 = 2 ∧ rem = 0 ∧ x = natToUnary x.length)]` in `O(|x|^2)` steps. -/
def isDiagPointProg (codeP : Nat) : WordProg :=
  .comp (mkPairProg .id (phaseInfoProg codeP))
    (.branch (.pairR (.pairR .id))
      (.branch (.tail (.pairR (.pairL (.pairR .id))))
        (.const [false]) (.const [false]) (.comp (.pairL .id) allTrueProg))
      (.const [false]) (.const [false]))

private theorem evalWordProg_phaseInfoProg {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k codeP : Nat)
    (hcodeP : decodeProg codeP = ly90PhaseProg spec.v spec.cw spec.kw k)
    (x : Word) {F : Nat} (hF : (codeP + 1200) * (x.length + 1) ^ 2 ≤ F) :
    let res := phaseOf spec hL_notP k x.length
    ∃ t, t ≤ (codeP + 1200) * (x.length + 1) ^ 2 ∧
      evalWordProg F (phaseInfoProg codeP) x =
        some (encPair (encPair (natToUnary (res.1 / 3)) (natToUnary (res.1 % 3)))
          (natToUnary res.2), t) := by
  intro res
  have hspec := phaseOf_spec spec hL_notP k x.length
  have hs_le : res.1 ≤ x.length := le_trans (le_phaseStart spec hL_notP k res.1) hspec.1
  have hrem_le : res.2 ≤ x.length := by rw [hspec.2.2]; omega
  set ph := encPair (natToUnary res.1) (natToUnary res.2)
  have hph_len : ph.length = 2 * res.1 + 1 + res.2 := by simp [ph]
  have htu := evalWordProg_toUnaryLenProg x (le_refl _)
  obtain ⟨tp, htp, hp⟩ := evalWordProg_ly90PhaseOfProg spec hL_notP k codeP hcodeP x.length
    ((codeP + 600) * (x.length + 1) ^ 2) (le_refl _)
  have hpL : evalWordProg (ph.length + 2) (.pairL .id) ph = some (natToUnary res.1, ph.length + 2) := by
    have h := evalWordProg_pairL (F := ph.length + 2) (evalWordProg_id (F := 1) ph (le_refl 1)) (by omega)
    rw [show 1 + ph.length + 1 = ph.length + 2 by omega] at h
    simpa only [ph, pairLeft_encPair] using h
  have hpR : evalWordProg (ph.length + 2) (.pairR .id) ph = some (natToUnary res.2, ph.length + 2) := by
    have h := evalWordProg_pairR (F := ph.length + 2) (evalWordProg_id (F := 1) ph (le_refl 1)) (by omega)
    rw [show 1 + ph.length + 1 = ph.length + 2 by omega] at h
    simpa only [ph, pairRight_encPair] using h
  obtain ⟨tdm, htdm, hdm⟩ := evalWordProg_divMod3Prog res.1 (F := 80 * (res.1 + 1) ^ 2 + 120) (le_refl _)
  set Fdm := (ph.length + 2) + (80 * (res.1 + 1) ^ 2 + 120)
  have hcdm : evalWordProg Fdm (.comp (.pairL .id) divMod3Prog) ph =
      some (encPair (natToUnary (res.1 / 3)) (natToUnary (res.1 % 3)), (ph.length + 2) + tdm) :=
    evalWordProg_comp hpL hdm (by dsimp only [Fdm]; omega)
  set Fmk := 2 * Fdm + (ph.length + 2) +
    5 * (encPair (natToUnary (res.1 / 3)) (natToUnary (res.1 % 3))).length + res.2 + 5
  obtain ⟨smk, hsmk, hmk⟩ := evalWordProg_mkPairProg hcdm hpR (F := Fmk)
    (by simp only [natToUnary_length, Fmk]; omega)
  have hsmk_le : smk ≤ Fmk := evalWordProg_steps_le hmk
  have hsq : (res.1 + 1) ^ 2 ≤ (x.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hlin : x.length + 1 ≤ (x.length + 1) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
  have h1 : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hFmk_le : Fmk ≤ 550 * (x.length + 1) ^ 2 := by
    have hdiv_le : res.1 / 3 ≤ x.length := le_trans (Nat.div_le_self _ 3) hs_le
    have hmod_le : res.1 % 3 ≤ 2 := by omega
    have henc : (encPair (natToUnary (res.1 / 3)) (natToUnary (res.1 % 3))).length =
        2 * (res.1 / 3) + 1 + res.1 % 3 := by simp
    dsimp only [Fmk, Fdm]; rw [henc]
    have : 2 * (80 * (res.1 + 1) ^ 2) ≤ 160 * (x.length + 1) ^ 2 := by omega
    have : 2 * ph.length + ph.length + 5 * (2 * (res.1 / 3) + 1 + res.1 % 3) + res.2 + 255 ≤
        390 * (x.length + 1) ^ 2 := by nlinarith
    omega
  have htot : (2 * x.length + 5) + ((codeP + 600) * (x.length + 1) ^ 2 + Fmk) ≤
      (codeP + 1200) * (x.length + 1) ^ 2 := by
    have h2 : 2 * x.length + 5 ≤ 50 * (x.length + 1) ^ 2 := by nlinarith
    have h3 : (codeP + 1200) * (x.length + 1) ^ 2 =
        (codeP + 600) * (x.length + 1) ^ 2 + 550 * (x.length + 1) ^ 2 + 50 * (x.length + 1) ^ 2 := by
      ring
    omega
  have hinner := evalWordProg_comp (F := (codeP + 600) * (x.length + 1) ^ 2 + Fmk) hp hmk (by omega)
  refine ⟨(2 * x.length + 5) + (tp + smk), by omega, ?_⟩
  rw [phaseInfoProg]
  apply evalWordProg_comp htu hinner; omega

private theorem evalWordProg_isEvenPhaseProg {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k codeP : Nat)
    (hcodeP : decodeProg codeP = ly90PhaseProg spec.v spec.cw spec.kw k)
    (x : Word) {F : Nat} (hF : (codeP + 1250) * (x.length + 1) ^ 2 ≤ F) :
    ∃ t, t ≤ (codeP + 1250) * (x.length + 1) ^ 2 ∧
      evalWordProg F (isEvenPhaseProg codeP) x =
        some ([decide ((phaseOf spec hL_notP k x.length).1 % 3 = 0)], t) := by
  set res := phaseOf spec hL_notP k x.length
  have hspec := phaseOf_spec spec hL_notP k x.length
  have hs_le : res.1 ≤ x.length := le_trans (le_phaseStart spec hL_notP k res.1) hspec.1
  have hrem_le : res.2 ≤ x.length := by rw [hspec.2.2]; omega
  obtain ⟨t1, ht1, h1⟩ := evalWordProg_phaseInfoProg spec hL_notP k codeP hcodeP x
    (F := (codeP + 1200) * (x.length + 1) ^ 2) (le_refl _)
  set inner := encPair (natToUnary (res.1 / 3)) (natToUnary (res.1 % 3))
  set out := encPair inner (natToUnary res.2)
  have hinner_len : inner.length ≤ 2 * x.length + 4 := by
    simp only [inner, encPair_length, natToUnary_length]
    have := Nat.div_le_self res.1 3; omega
  have hout_len : out.length ≤ 5 * x.length + 10 := by
    simp only [out, encPair_length, natToUnary_length]; omega
  set Fp := (codeP + 1200) * (x.length + 1) ^ 2 + out.length + inner.length + 2
  have hpL : evalWordProg ((codeP + 1200) * (x.length + 1) ^ 2 + out.length + 1)
      (.pairL (phaseInfoProg codeP)) x = some (inner, t1 + out.length + 1) := by
    have h := evalWordProg_pairL (F := (codeP + 1200) * (x.length + 1) ^ 2 + out.length + 1) h1 (by omega)
    simpa only [out, pairLeft_encPair] using h
  have hpR : evalWordProg Fp (.pairR (.pairL (phaseInfoProg codeP))) x =
      some (natToUnary (res.1 % 3), t1 + out.length + 1 + inner.length + 1) := by
    have h := evalWordProg_pairR (F := Fp) hpL (by dsimp only [Fp]; omega)
    simpa only [inner, pairRight_encPair] using h
  have hFp_le : Fp + 4 ≤ (codeP + 1250) * (x.length + 1) ^ 2 := by
    have hlin : out.length + inner.length + 6 ≤ 50 * (x.length + 1) ^ 2 := by nlinarith
    have hsplit : (codeP + 1250) * (x.length + 1) ^ 2 =
        (codeP + 1200) * (x.length + 1) ^ 2 + 50 * (x.length + 1) ^ 2 := by ring
    dsimp only [Fp]; omega
  have hct : evalWordProg 2 (.const [true]) x = some ([true], 2) := evalWordProg_const [true] x (by simp)
  have hcf : evalWordProg 2 (.const [false]) x = some ([false], 2) := evalWordProg_const [false] x (by simp)
  have hmod : res.1 % 3 = 0 ∨ res.1 % 3 = 1 ∨ res.1 % 3 = 2 := by omega
  rcases hmod with h0 | h1m | h2m
  · rw [h0] at hpR ⊢
    simp only [decide_true]
    have hpR0 : evalWordProg Fp (.pairR (.pairL (phaseInfoProg codeP))) x =
        some ([], t1 + out.length + 1 + inner.length + 1) := by
      simpa only [natToUnary, List.replicate_zero] using hpR
    refine ⟨(t1 + out.length + 1 + inner.length + 1) + 2 + 1, by dsimp only [Fp] at hFp_le; omega, ?_⟩
    rw [isEvenPhaseProg]; apply evalWordProg_branch_nil hpR0 hct; omega
  · rw [h1m] at hpR ⊢
    have hne : ¬ (1 = 0) := by decide
    rw [decide_eq_false hne]
    have hpR1 : evalWordProg Fp (.pairR (.pairL (phaseInfoProg codeP))) x =
        some (true :: [], t1 + out.length + 1 + inner.length + 1) := by
      simpa only [natToUnary, List.replicate_one] using hpR
    refine ⟨(t1 + out.length + 1 + inner.length + 1) + 2 + 1, by dsimp only [Fp] at hFp_le; omega, ?_⟩
    rw [isEvenPhaseProg]; apply evalWordProg_branch_true hpR1 hcf; omega
  · rw [h2m] at hpR ⊢
    have hne : ¬ (2 = 0) := by decide
    rw [decide_eq_false hne]
    have hpR2 : evalWordProg Fp (.pairR (.pairL (phaseInfoProg codeP))) x =
        some (true :: [true], t1 + out.length + 1 + inner.length + 1) := by
      simpa only [natToUnary, List.replicate_succ, List.replicate_zero] using hpR
    refine ⟨(t1 + out.length + 1 + inner.length + 1) + 2 + 1, by dsimp only [Fp] at hFp_le; omega, ?_⟩
    rw [isEvenPhaseProg]; apply evalWordProg_branch_true hpR2 hcf; omega

private theorem evalWordProg_isDiagPointProg {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k codeP : Nat)
    (hcodeP : decodeProg codeP = ly90PhaseProg spec.v spec.cw spec.kw k)
    (x : Word) {F : Nat} (hF : (codeP + 1350) * (x.length + 1) ^ 2 ≤ F) :
    let res := phaseOf spec hL_notP k x.length
    ∃ t, t ≤ (codeP + 1350) * (x.length + 1) ^ 2 ∧
      evalWordProg F (isDiagPointProg codeP) x =
        some ([decide (res.1 % 3 = 2 ∧ res.2 = 0 ∧ x = natToUnary x.length)], t) := by
  intro res
  have hspec := phaseOf_spec spec hL_notP k x.length
  have hs_le : res.1 ≤ x.length := le_trans (le_phaseStart spec hL_notP k res.1) hspec.1
  have hrem_le : res.2 ≤ x.length := by rw [hspec.2.2]; omega
  set inner := encPair (natToUnary (res.1 / 3)) (natToUnary (res.1 % 3))
  set info := encPair inner (natToUnary res.2)
  set st := encPair x info
  have hinner_len : inner.length ≤ 2 * x.length + 4 := by
    simp only [inner, encPair_length, natToUnary_length]
    have := Nat.div_le_self res.1 3; omega
  have hinfo_len : info.length ≤ 5 * x.length + 10 := by
    simp only [info, encPair_length, natToUnary_length]; omega
  have hst_len : st.length ≤ 7 * x.length + 12 := by
    simp only [st, encPair_length]; omega
  have hid := evalWordProg_id (F := 1) x (le_refl 1)
  obtain ⟨ti, hti, hi⟩ := evalWordProg_phaseInfoProg spec hL_notP k codeP hcodeP x
    (F := (codeP + 1200) * (x.length + 1) ^ 2) (le_refl _)
  set Fmk := 2 * 1 + (codeP + 1200) * (x.length + 1) ^ 2 + 5 * x.length + info.length + 5
  obtain ⟨smk, hsmk, hmk⟩ := evalWordProg_mkPairProg hid hi (F := Fmk) (le_refl _)
  have hsmk_le : smk ≤ Fmk := evalWordProg_steps_le hmk
  have hpL : evalWordProg (st.length + 2) (.pairL .id) st = some (x, st.length + 2) := by
    have h := evalWordProg_pairL (F := st.length + 2) (evalWordProg_id (F := 1) st (le_refl 1)) (by omega)
    rw [show 1 + st.length + 1 = st.length + 2 by omega] at h
    simpa only [st, pairLeft_encPair] using h
  have hpR : evalWordProg (st.length + 2) (.pairR .id) st = some (info, st.length + 2) := by
    have h := evalWordProg_pairR (F := st.length + 2) (evalWordProg_id (F := 1) st (le_refl 1)) (by omega)
    rw [show 1 + st.length + 1 = st.length + 2 by omega] at h
    simpa only [st, pairRight_encPair] using h
  have hrem : evalWordProg (st.length + info.length + 3) (.pairR (.pairR .id)) st =
      some (natToUnary res.2, st.length + info.length + 3) := by
    have h := evalWordProg_pairR (F := st.length + info.length + 3) hpR (by omega)
    rw [show st.length + 2 + info.length + 1 = st.length + info.length + 3 by omega] at h
    simpa only [info, pairRight_encPair] using h
  have hcf : evalWordProg 2 (.const [false]) st = some ([false], 2) := evalWordProg_const [false] st (by simp)
  have hbody : ∃ tb, tb ≤ 100 * (x.length + 1) ^ 2 ∧
      evalWordProg (100 * (x.length + 1) ^ 2)
        (.branch (.pairR (.pairR .id))
          (.branch (.tail (.pairR (.pairL (.pairR .id))))
            (.const [false]) (.const [false]) (.comp (.pairL .id) allTrueProg))
          (.const [false]) (.const [false])) st =
        some ([decide (res.1 % 3 = 2 ∧ res.2 = 0 ∧ x = natToUnary x.length)], tb) := by
    cases hrem_c : res.2 with
    | succ r' =>
        have hfalse : ¬ (res.1 % 3 = 2 ∧ r' + 1 = 0 ∧ x = natToUnary x.length) := by omega
        rw [decide_eq_false hfalse]
        rw [hrem_c] at hrem
        have hrem1 : evalWordProg (st.length + info.length + 3) (.pairR (.pairR .id)) st =
            some (true :: natToUnary r', st.length + info.length + 3) := by
          simpa only [natToUnary, List.replicate_succ] using hrem
        have hbd : st.length + info.length + 6 ≤ 100 * (x.length + 1) ^ 2 := by nlinarith
        refine ⟨(st.length + info.length + 3) + 2 + 1, by omega, ?_⟩
        apply evalWordProg_branch_true hrem1 hcf; omega
    | zero =>
        rw [hrem_c] at hrem
        have hrem0 : evalWordProg (st.length + info.length + 3) (.pairR (.pairR .id)) st =
            some ([], st.length + info.length + 3) := by
          simpa only [natToUnary, List.replicate_zero] using hrem
        have hdm : evalWordProg (st.length + info.length + 3) (.pairL (.pairR .id)) st =
            some (inner, st.length + info.length + 3) := by
          have h := evalWordProg_pairL (F := st.length + info.length + 3) hpR (by omega)
          rw [show st.length + 2 + info.length + 1 = st.length + info.length + 3 by omega] at h
          simpa only [info, pairLeft_encPair] using h
        have hrm : evalWordProg (st.length + info.length + inner.length + 4)
            (.pairR (.pairL (.pairR .id))) st =
            some (natToUnary (res.1 % 3), st.length + info.length + inner.length + 4) := by
          have h := evalWordProg_pairR (F := st.length + info.length + inner.length + 4) hdm (by omega)
          rw [show st.length + info.length + 3 + inner.length + 1 =
            st.length + info.length + inner.length + 4 by omega] at h
          simpa only [inner, pairRight_encPair] using h
        have htrm : evalWordProg (st.length + info.length + inner.length + 5)
            (.tail (.pairR (.pairL (.pairR .id)))) st =
            some ((natToUnary (res.1 % 3)).tail, st.length + info.length + inner.length + 5) :=
          evalWordProg_tail hrm (by omega)
        have hbd60 : st.length + info.length + inner.length + 5 + (st.length + 2 + (10 * x.length + 16)) + 2 ≤
            70 * (x.length + 1) ^ 2 := by nlinarith
        have hbd100 : (st.length + info.length + 3) + 70 * (x.length + 1) ^ 2 + 2 ≤
            100 * (x.length + 1) ^ 2 := by nlinarith
        have hmod : res.1 % 3 = 0 ∨ res.1 % 3 = 1 ∨ res.1 % 3 = 2 := by omega
        rcases hmod with h0 | h1m | h2m
        · rw [h0] at htrm ⊢
          have hfalse : ¬ (0 = 2 ∧ 0 = 0 ∧ x = natToUnary x.length) := by omega
          rw [decide_eq_false hfalse]
          have htrm0 : evalWordProg (st.length + info.length + inner.length + 5)
              (.tail (.pairR (.pairL (.pairR .id)))) st =
              some ([], st.length + info.length + inner.length + 5) := by
            simpa only [natToUnary, List.replicate_zero, List.tail_nil] using htrm
          have hbr : evalWordProg (70 * (x.length + 1) ^ 2)
              (.branch (.tail (.pairR (.pairL (.pairR .id))))
                (.const [false]) (.const [false]) (.comp (.pairL .id) allTrueProg)) st =
              some ([false], (st.length + info.length + inner.length + 5) + 2 + 1) := by
            apply evalWordProg_branch_nil htrm0 hcf; omega
          refine ⟨(st.length + info.length + 3) +
              ((st.length + info.length + inner.length + 5) + 2 + 1) + 1, by omega, ?_⟩
          apply evalWordProg_branch_nil hrem0 hbr; omega
        · rw [h1m] at htrm ⊢
          have hfalse : ¬ (1 = 2 ∧ 0 = 0 ∧ x = natToUnary x.length) := by omega
          rw [decide_eq_false hfalse]
          have htrm0 : evalWordProg (st.length + info.length + inner.length + 5)
              (.tail (.pairR (.pairL (.pairR .id)))) st =
              some ([], st.length + info.length + inner.length + 5) := by
            simpa only [natToUnary, List.replicate_one, List.tail_cons] using htrm
          have hbr : evalWordProg (70 * (x.length + 1) ^ 2)
              (.branch (.tail (.pairR (.pairL (.pairR .id))))
                (.const [false]) (.const [false]) (.comp (.pairL .id) allTrueProg)) st =
              some ([false], (st.length + info.length + inner.length + 5) + 2 + 1) := by
            apply evalWordProg_branch_nil htrm0 hcf; omega
          refine ⟨(st.length + info.length + 3) +
              ((st.length + info.length + inner.length + 5) + 2 + 1) + 1, by omega, ?_⟩
          apply evalWordProg_branch_nil hrem0 hbr; omega
        · rw [h2m] at htrm ⊢
          have htrm1 : evalWordProg (st.length + info.length + inner.length + 5)
              (.tail (.pairR (.pairL (.pairR .id)))) st =
              some ([true], st.length + info.length + inner.length + 5) := by
            simpa only [natToUnary, List.replicate_succ, List.replicate_zero, List.tail_cons] using htrm
          obtain ⟨ta, hta, ha⟩ := evalWordProg_allTrueProg x (F := 10 * x.length + 16) (by omega)
          have hcomp : evalWordProg ((st.length + 2) + (10 * x.length + 16))
              (.comp (.pairL .id) allTrueProg) st =
              some ([decide (x = natToUnary x.length)], (st.length + 2) + ta) :=
            evalWordProg_comp hpL ha (by omega)
          have hbr : evalWordProg (70 * (x.length + 1) ^ 2)
              (.branch (.tail (.pairR (.pairL (.pairR .id))))
                (.const [false]) (.const [false]) (.comp (.pairL .id) allTrueProg)) st =
              some ([decide (x = natToUnary x.length)],
                (st.length + info.length + inner.length + 5) + ((st.length + 2) + ta) + 1) := by
            apply evalWordProg_branch_true htrm1 hcomp; omega
          have hdec : decide (2 = 2 ∧ 0 = 0 ∧ x = natToUnary x.length) =
              decide (x = natToUnary x.length) := by simp
          rw [hdec]
          refine ⟨(st.length + info.length + 3) +
              ((st.length + info.length + inner.length + 5) + ((st.length + 2) + ta) + 1) + 1,
              by omega, ?_⟩
          apply evalWordProg_branch_nil hrem0 hbr; omega
  obtain ⟨tb, htb, hb⟩ := hbody
  have htot : Fmk + 100 * (x.length + 1) ^ 2 ≤ (codeP + 1350) * (x.length + 1) ^ 2 := by
    have hlin : 5 * x.length + info.length + 7 ≤ 50 * (x.length + 1) ^ 2 := by nlinarith
    have hsplit : (codeP + 1350) * (x.length + 1) ^ 2 =
        (codeP + 1200) * (x.length + 1) ^ 2 + 50 * (x.length + 1) ^ 2 + 100 * (x.length + 1) ^ 2 := by
      ring
    dsimp only [Fmk]; omega
  refine ⟨smk + tb, by omega, ?_⟩
  rw [isDiagPointProg]
  apply evalWordProg_comp hmk hb; omega

/-- Tail-recursive evaluator for the `true`-branch of `ly90LangB`: at `x = natToUnary n_e`
(`phaseOf x.length = (3*e + 2, 0)`), simulates `decodeProg e` on `true :: x` for
`(x.length + 1)^k + k` steps and mirrors `ly90LangB y` whenever `y ≠ true :: x`. -/
noncomputable def ly90DiagEval {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k : Nat) (x : Word) : Bool :=
  let ph := phaseOf spec hL_notP k x.length
  if ph.1 % 3 = 2 ∧ ph.2 = 0 ∧ x = natToUnary x.length then
    match evalWordProg ((x.length + 1) ^ k + k) (decodeProg (ph.1 / 3)) (true :: x) with
    | none => false
    | some (y, _) =>
        match y with
        | [] => false
        | false :: w' =>
            if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then L w' else false
        | true :: w' =>
            if w'.length < x.length then
              ly90DiagEval spec hL_notP k w'
            else false
  else false
termination_by x.length

/-- Longpré–Young `NP` target language `B`: equals `L` on `false :: x` during EVEN phases and
`ly90DiagEval` on `true :: x`. -/
noncomputable def ly90LangB {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k : Nat) : Word → Bool
  | [] => false
  | false :: x => if (phaseOf spec hL_notP k x.length).1 % 3 = 0 then L x else false
  | true :: x => ly90DiagEval spec hL_notP k x

/-- Longpré–Young `NP` source language `A`: agrees with `ly90LangB` everywhere except
complementing `ly90LangB (true :: natToUnary n_e)` at the degree-`k` diagonal points. -/
noncomputable def ly90LangA {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k : Nat) : Word → Bool
  | [] => false
  | false :: x => ly90LangB spec hL_notP k (false :: x)
  | true :: x =>
      let ph := phaseOf spec hL_notP k x.length
      if ph.1 % 3 = 2 ∧ ph.2 = 0 ∧ x = natToUnary x.length then
        !(ly90DiagEval spec hL_notP k x)
      else false

/-- Uniform `O(n^2)` Cook reduction `OracleWordProg` reducing `ly90LangA` to `ly90LangB` via at
most one oracle query plus conditional negation at diagonal points. -/
def ly90CookProg (codeP : Nat) : OracleWordProg :=
  .branch .id
    (.const [false])
    (.query .id)
    (.branch (embedProg (.comp (.tail .id) (isDiagPointProg codeP)))
      (.const [false])
      (.const [false])
      (.branch (.query .id) (.const [true]) (.const [true]) (.const [false])))

/-- Uniform quadratic-time Cook reduction `ly90LangA ≤_T^{O(n^2)} ly90LangB`. -/
theorem ly90_np_cook_red_quad {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k : Nat) :
    ∃ C : Nat, CookRedIn (fun n => C * (n + 1) ^ 2)
      (ly90LangA spec hL_notP k) (ly90LangB spec hL_notP k) := by
  obtain ⟨codeP, hcodeP⟩ : ∃ codeP : Nat, decodeProg codeP = ly90PhaseProg spec.v spec.cw spec.kw k :=
    ⟨encodeProg _, decodeProg_encodeProg _⟩
  refine ⟨codeP + 1500, ly90CookProg codeP, fun z => ?_⟩
  set B := ly90LangB spec hL_notP k
  set A := ly90LangA spec hL_notP k
  have hF : (codeP + 1400) * (z.length + 1) ^ 2 + z.length + 30 ≤ (codeP + 1500) * (z.length + 1) ^ 2 := by
    have h1 : z.length + 30 ≤ 100 * (z.length + 1) ^ 2 := by nlinarith
    have h2 : (codeP + 1500) * (z.length + 1) ^ 2 =
        (codeP + 1400) * (z.length + 1) ^ 2 + 100 * (z.length + 1) ^ 2 := by ring
    omega
  cases z with
  | nil =>
      refine ⟨[false], 1 + 2 + 1, ?_, rfl⟩
      rw [ly90CookProg, evalOracleProg]
      have hid : evalOracleProg B ((codeP + 1500) * (0 + 1) ^ 2) .id [] = some ([], 1) := by
        rw [evalOracleProg]; exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      have hcf : evalOracleProg B ((codeP + 1500) * (0 + 1) ^ 2 - 1 - 1) (.const [false]) [] =
          some ([false], 2) := by
        rw [evalOracleProg]
        exact guardSteps_eq_some.mpr
          ⟨by simp only [List.length_cons, List.length_nil]; omega, rfl, rfl⟩
      simp only [List.length_nil, hid, hcf]
      exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  | cons b x =>
      cases b with
      | false =>
          refine ⟨[B (false :: x)], 1 + (1 + (false :: x).length + 1) + 1, ?_, by
            dsimp only [A, B]; rw [ly90LangA]; cases ly90LangB spec hL_notP k (false :: x) <;> rfl⟩
          set F0 := (codeP + 1500) * ((false :: x).length + 1) ^ 2
          change evalOracleProg B F0 (ly90CookProg codeP) (false :: x) = _
          rw [ly90CookProg, evalOracleProg]
          have hid : evalOracleProg B F0 .id (false :: x) = some (false :: x, 1) := by
            rw [evalOracleProg]; exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          have hq : evalOracleProg B (F0 - 1 - 1) (.query .id) (false :: x) =
              some ([B (false :: x)], 1 + (false :: x).length + 1) := by
            rw [evalOracleProg, evalOracleProg]
            have h1 : guardSteps (F0 - 1 - 1) 1 (false :: x) = some (false :: x, 1) :=
              guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
            simp only [h1]
            exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          simp only [hid, hq]
          exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
      | true =>
          set F0 := (codeP + 1500) * ((true :: x).length + 1) ^ 2
          have hid : evalOracleProg B F0 .id (true :: x) = some (true :: x, 1) := by
            rw [evalOracleProg]; exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
          have htl : evalWordProg 2 (.tail .id) (true :: x) = some (x, 2) := by
            have h := evalWordProg_tail (F := 2) (evalWordProg_id (F := 1) (true :: x) (le_refl 1)) (by omega)
            simpa only [List.tail_cons] using h
          obtain ⟨td, htd, hd⟩ := evalWordProg_isDiagPointProg spec hL_notP k codeP hcodeP x
            (F := (codeP + 1350) * (x.length + 1) ^ 2) (le_refl _)
          have hcomp : evalWordProg (2 + (codeP + 1350) * (x.length + 1) ^ 2)
              (.comp (.tail .id) (isDiagPointProg codeP)) (true :: x) =
              some ([decide ((phaseOf spec hL_notP k x.length).1 % 3 = 2 ∧
                (phaseOf spec hL_notP k x.length).2 = 0 ∧ x = natToUnary x.length)], 2 + td) :=
            evalWordProg_comp htl hd (by omega)
          have hcomp_le : 2 + (codeP + 1350) * (x.length + 1) ^ 2 ≤ F0 - 1 - 1 := by
            have hsq : (x.length + 1) ^ 2 ≤ ((true :: x).length + 1) ^ 2 :=
              Nat.pow_le_pow_left (by simp) 2
            have h1 : (codeP + 1350) * (x.length + 1) ^ 2 ≤
                (codeP + 1350) * ((true :: x).length + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
            have h2 : 50 * ((true :: x).length + 1) ^ 2 ≥ 50 := by
              have : 1 ≤ ((true :: x).length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
              omega
            have h3 : F0 = (codeP + 1350) * ((true :: x).length + 1) ^ 2 +
                150 * ((true :: x).length + 1) ^ 2 := by dsimp only [F0]; ring
            omega
          have hcond : evalOracleProg B (F0 - 1 - 1)
              (embedProg (.comp (.tail .id) (isDiagPointProg codeP))) (true :: x) =
              some ([decide ((phaseOf spec hL_notP k x.length).1 % 3 = 2 ∧
                (phaseOf spec hL_notP k x.length).2 = 0 ∧ x = natToUnary x.length)], 2 + td) := by
            rw [evalOracleProg_embedProg]
            exact evalWordProg_mono hcomp_le _ _ hcomp
          have htd_le : 2 + td ≤ 2 + (codeP + 1350) * (x.length + 1) ^ 2 := by omega
          by_cases hdp : (phaseOf spec hL_notP k x.length).1 % 3 = 2 ∧
              (phaseOf spec hL_notP k x.length).2 = 0 ∧ x = natToUnary x.length
          · rw [decide_eq_true hdp] at hcond
            set rem1 := F0 - 1 - 1 - (2 + td) - 1
            have hrem1 : (true :: x).length + 10 ≤ rem1 := by
              have hsq : (x.length + 1) ^ 2 ≤ ((true :: x).length + 1) ^ 2 :=
                Nat.pow_le_pow_left (by simp) 2
              have h1 : (codeP + 1350) * (x.length + 1) ^ 2 ≤
                  (codeP + 1350) * ((true :: x).length + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
              have h2 : (true :: x).length + 20 ≤ 150 * ((true :: x).length + 1) ^ 2 := by nlinarith
              have h3 : F0 = (codeP + 1350) * ((true :: x).length + 1) ^ 2 +
                  150 * ((true :: x).length + 1) ^ 2 := by dsimp only [F0]; ring
              dsimp only [rem1]; omega
            have hq : evalOracleProg B rem1 (.query .id) (true :: x) =
                some ([B (true :: x)], 1 + (true :: x).length + 1) := by
              rw [evalOracleProg, evalOracleProg]
              have h1 : guardSteps rem1 1 (true :: x) = some (true :: x, 1) :=
                guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
              simp only [h1]
              exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
            have hneg : evalOracleProg B rem1
                (.branch (.query .id) (.const [true]) (.const [true]) (.const [false])) (true :: x) =
                some ([!(B (true :: x))], (1 + (true :: x).length + 1) + 2 + 1) := by
              rw [evalOracleProg, hq]
              cases hB : B (true :: x) with
              | false =>
                  dsimp only
                  have hct : evalOracleProg B (rem1 - (1 + (true :: x).length + 1) - 1)
                      (.const [true]) (true :: x) = some ([true], 2) := by
                    rw [evalOracleProg]
                    exact guardSteps_eq_some.mpr
                      ⟨by simp only [List.length_cons, List.length_nil] at hrem1 ⊢; omega, rfl, rfl⟩
                  simp only [hct]
                  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
              | true =>
                  dsimp only
                  have hcf : evalOracleProg B (rem1 - (1 + (true :: x).length + 1) - 1)
                      (.const [false]) (true :: x) = some ([false], 2) := by
                    rw [evalOracleProg]
                    exact guardSteps_eq_some.mpr
                      ⟨by simp only [List.length_cons, List.length_nil] at hrem1 ⊢; omega, rfl, rfl⟩
                  simp only [hcf]
                  exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
            refine ⟨[!(B (true :: x))],
              1 + ((2 + td) + ((1 + (true :: x).length + 1) + 2 + 1) + 1) + 1, ?_, ?_⟩
            · change evalOracleProg B F0 (ly90CookProg codeP) (true :: x) = _
              rw [ly90CookProg, evalOracleProg]; simp only [hid]
              rw [evalOracleProg]; simp only [hcond]
              rw [show F0 - 1 - 1 - (2 + td) - 1 = rem1 from rfl, hneg]
              have hinner_g : guardSteps (F0 - 1 - 1)
                  ((2 + td) + ((1 + (true :: x).length + 1) + 2 + 1) + 1) [!(B (true :: x))] =
                  some ([!(B (true :: x))], (2 + td) + ((1 + (true :: x).length + 1) + 2 + 1) + 1) :=
                guardSteps_eq_some.mpr ⟨by dsimp only [rem1] at hrem1; omega, rfl, rfl⟩
              simp only [hinner_g]
              exact guardSteps_eq_some.mpr ⟨by dsimp only [rem1] at hrem1; omega, rfl, rfl⟩
            · dsimp only [A, B]; rw [ly90LangA, ly90LangB]
              rw [ite_eq_left_of_eq_true _ _ (eq_true hdp)]
              cases ly90DiagEval spec hL_notP k x <;> rfl
          · rw [decide_eq_false hdp] at hcond
            set rem1 := F0 - 1 - 1 - (2 + td) - 1
            have hrem1 : 10 ≤ rem1 := by
              have hsq : (x.length + 1) ^ 2 ≤ ((true :: x).length + 1) ^ 2 :=
                Nat.pow_le_pow_left (by simp) 2
              have h1 : (codeP + 1350) * (x.length + 1) ^ 2 ≤
                  (codeP + 1350) * ((true :: x).length + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
              have h2 : 20 ≤ 150 * ((true :: x).length + 1) ^ 2 := by nlinarith
              have h3 : F0 = (codeP + 1350) * ((true :: x).length + 1) ^ 2 +
                  150 * ((true :: x).length + 1) ^ 2 := by dsimp only [F0]; ring
              dsimp only [rem1]; omega
            have hcf : evalOracleProg B rem1 (.const [false]) (true :: x) = some ([false], 2) := by
              rw [evalOracleProg]
              exact guardSteps_eq_some.mpr ⟨by simp only [List.length_cons, List.length_nil]; omega, rfl, rfl⟩
            refine ⟨[false], 1 + ((2 + td) + 2 + 1) + 1, ?_, ?_⟩
            · change evalOracleProg B F0 (ly90CookProg codeP) (true :: x) = _
              rw [ly90CookProg, evalOracleProg]; simp only [hid]
              rw [evalOracleProg]; simp only [hcond]
              rw [show F0 - 1 - 1 - (2 + td) - 1 = rem1 from rfl, hcf]
              have hinner_g : guardSteps (F0 - 1 - 1) ((2 + td) + 2 + 1) [false] =
                  some ([false], (2 + td) + 2 + 1) :=
                guardSteps_eq_some.mpr ⟨by dsimp only [rem1] at hrem1; omega, rfl, rfl⟩
              simp only [hinner_g]
              exact guardSteps_eq_some.mpr ⟨by dsimp only [rem1] at hrem1; omega, rfl, rfl⟩
            · dsimp only [A]; rw [ly90LangA]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hdp)]; rfl

/-- Diagonalization against every `n^k + k`-time Karp reduction from `ly90LangA` to `ly90LangB`. -/
theorem ly90_np_no_karp {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k : Nat) :
    ¬ ManyOneRedIn (fun n => n ^ k + k)
      (ly90LangA spec hL_notP k) (ly90LangB spec hL_notP k) := by
  rintro ⟨p, hp⟩
  set e := encodeProg p
  set n_e := phaseStart spec hL_notP k (3 * e + 2)
  set x := natToUnary n_e
  obtain ⟨y, s, hs, hAB⟩ := hp (true :: x)
  have hxlen : x.length = n_e := natToUnary_length n_e
  have hph : phaseOf spec hL_notP k n_e = (3 * e + 2, 0) := by
    have hlt : n_e < phaseStart spec hL_notP k (3 * e + 2 + 1) :=
      phaseStart_strictMono spec hL_notP k (Nat.lt_succ_self _)
    have h := phaseOf_eq_of_bounds spec hL_notP k n_e (3 * e + 2) (le_refl _) hlt
    change phaseOf spec hL_notP k n_e = (3 * e + 2, n_e - n_e) at h
    rwa [Nat.sub_self] at h
  have hdp : (phaseOf spec hL_notP k x.length).1 % 3 = 2 ∧
      (phaseOf spec hL_notP k x.length).2 = 0 ∧ x = natToUnary x.length := by
    rw [hxlen, hph]; exact ⟨by omega, rfl, rfl⟩
  have hA_neg : ly90LangA spec hL_notP k (true :: x) = !(ly90LangB spec hL_notP k (true :: x)) := by
    rw [ly90LangA, ly90LangB]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hdp)]
  let evalY : Word → Bool
    | [] => false
    | false :: w' => if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then L w' else false
    | true :: w' => if w'.length < n_e then ly90DiagEval spec hL_notP k w' else false
  have hB_eq : ly90LangB spec hL_notP k (true :: x) = evalY y := by
    change ly90DiagEval spec hL_notP k x = evalY y
    rw [ly90DiagEval]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hdp), hxlen, hph]
    have hdiv : (3 * e + 2) / 3 = e := by omega
    rw [hdiv, decodeProg_encodeProg]
    have hs' : evalWordProg ((n_e + 1) ^ k + k) p (true :: x) = some (y, s) := by
      simpa only [List.length_cons, hxlen] using hs
    rw [hs']
  have hy_len : y.length ≤ (n_e + 1) + ((n_e + 1) ^ k + k) := by
    have h1 := evalWordProg_output_len_le hs
    have hs_le := evalWordProg_steps_le hs
    simp only [List.length_cons, hxlen] at h1 hs_le; omega
  have hgap := oddDiagPhase_gap_ge spec hL_notP k e
  change n_e + ((n_e + 1) ^ k + k) + 10 < phaseStart spec hL_notP k (3 * (e + 1)) at hgap
  have hy_lt : y.length < phaseStart spec hL_notP k (3 * (e + 1)) := by omega
  cases hy : y with
  | nil =>
      rw [hy] at hB_eq hAB
      rw [hA_neg, hB_eq] at hAB
      simp [ly90LangB, evalY] at hAB
  | cons b w' =>
      cases b with
      | false =>
          rw [hy] at hB_eq hAB
          rw [hA_neg, hB_eq] at hAB
          change (!(if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then L w' else false)) =
            (if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then L w' else false) at hAB
          cases hb : (if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then L w' else false) <;>
            simp [hb] at hAB
      | true =>
          rw [hy] at hB_eq hAB hy_lt
          change ly90LangB spec hL_notP k (true :: x) =
            (if w'.length < n_e then ly90DiagEval spec hL_notP k w' else false) at hB_eq
          by_cases hw_lt : w'.length < n_e
          · simp only [hw_lt, ↓reduceIte] at hB_eq
            rw [hA_neg, hB_eq] at hAB
            change (!(ly90DiagEval spec hL_notP k w')) = ly90DiagEval spec hL_notP k w' at hAB
            cases hb : ly90DiagEval spec hL_notP k w' <;> simp [hb] at hAB
          · by_cases hwx : w' = x
            · subst hwx
              rw [hA_neg] at hAB
              cases hb : ly90LangB spec hL_notP k (true :: x) <;> simp [hb] at hAB
            · simp only [hw_lt, ↓reduceIte] at hB_eq
              have hBy_false : ly90LangB spec hL_notP k (true :: w') = false := by
                change ly90DiagEval spec hL_notP k w' = false
                rw [ly90DiagEval]
                split_ifs with hdp'
                · exfalso
                  have hsp := phaseOf_spec spec hL_notP k w'.length
                  have hps_eq : w'.length = phaseStart spec hL_notP k (phaseOf spec hL_notP k w'.length).1 := by
                    omega
                  have hs_lt : (phaseOf spec hL_notP k w'.length).1 < 3 * (e + 1) := by
                    by_contra hge
                    have := (phaseStart_strictMono spec hL_notP k).monotone
                      (show 3 * (e + 1) ≤ (phaseOf spec hL_notP k w'.length).1 by omega)
                    simp only [List.length_cons] at hy_lt; omega
                  have hs_ge : 3 * e + 2 ≤ (phaseOf spec hL_notP k w'.length).1 := by
                    by_contra hlt'
                    have := phaseStart_strictMono spec hL_notP k
                      (show (phaseOf spec hL_notP k w'.length).1 < 3 * e + 2 by omega)
                    change phaseStart spec hL_notP k (phaseOf spec hL_notP k w'.length).1 < n_e at this
                    omega
                  have hs_eq : (phaseOf spec hL_notP k w'.length).1 = 3 * e + 2 := by omega
                  have hw_len_eq : w'.length = n_e := by rw [hps_eq, hs_eq]
                  exact hwx (by rw [hdp'.2.2, hw_len_eq])
                · rfl
              rw [hA_neg, hB_eq, hBy_false] at hAB
              cases hAB

/-- Neither `ly90LangA` nor `ly90LangB` lies in `InP` (any language agreeing with `L` on
`false :: z` throughout EVEN phases escapes `InP`). -/
theorem ly90_np_not_inP {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k : Nat) {F : Word → Bool}
    (hF : ∀ z : Word, (phaseOf spec hL_notP k z.length).1 % 3 = 0 → F (false :: z) = L z) :
    ¬ InP F := by
  rintro ⟨c, d, q, hq⟩
  set M := c + 2 * d + 4
  set q' := padIdProg M q
  set e := encodeProg q'
  have hMe : M ≤ e := encodeProg_padIdProg_ge M q
  obtain ⟨z₀, hz₀_ge, hz₀_lt, hz₀_dis⟩ := evenPhase_disagreement_witness spec hL_notP k e
  have hph : phaseOf spec hL_notP k z₀.length = (3 * e, z₀.length - phaseStart spec hL_notP k (3 * e)) :=
    phaseOf_eq_of_bounds spec hL_notP k z₀.length (3 * e) hz₀_ge hz₀_lt
  have heven : (phaseOf spec hL_notP k z₀.length).1 % 3 = 0 := by rw [hph]; omega
  obtain ⟨y, s, hs, htb⟩ := hq (false :: z₀)
  have hpad := evalWordProg_padIdProg M hs
  have hbound : c * ((false :: z₀).length + 1) ^ d + M ≤ (z₀.length + 2) ^ e := by
    simp only [List.length_cons]
    have h2c : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
    have h2d : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    have hprod : 16 * ((c + 1) * (d + 1)) ≤ 16 * (2 ^ c * 2 ^ d) :=
      Nat.mul_le_mul_left 16 (Nat.mul_le_mul h2c h2d)
    have hlin : c + M ≤ 2 ^ (c + d + 4) := by
      have hpow : 2 ^ (c + d + 4) = 16 * (2 ^ c * 2 ^ d) := by
        rw [Nat.pow_add, Nat.pow_add]; ring
      rw [hpow]; dsimp only [M]; nlinarith
    have hpow_base : 2 ^ (c + d + 4) ≤ (z₀.length + 2) ^ (c + d + 4) :=
      Nat.pow_le_pow_left (by omega) _
    have hpow_d1 : 1 ≤ (z₀.length + 2) ^ d := Nat.one_le_pow _ _ (by omega)
    have hmul : (c + M) * (z₀.length + 2) ^ d ≤ (z₀.length + 2) ^ M := by
      calc (c + M) * (z₀.length + 2) ^ d
          ≤ (z₀.length + 2) ^ (c + d + 4) * (z₀.length + 2) ^ d :=
            Nat.mul_le_mul_right _ (le_trans hlin hpow_base)
        _ = (z₀.length + 2) ^ (c + d + 4 + d) := (Nat.pow_add _ _ _).symm
        _ = (z₀.length + 2) ^ M := by congr 1; dsimp only [M]; omega
    have hMe_pow : (z₀.length + 2) ^ M ≤ (z₀.length + 2) ^ e :=
      Nat.pow_le_pow_right (by omega) hMe
    have hdist : c * (z₀.length + 2) ^ d + M ≤ (c + M) * (z₀.length + 2) ^ d := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right M (by omega)) _
    exact le_trans hdist (le_trans hmul hMe_pow)
  have hev : evalWordProg ((z₀.length + 2) ^ e) (decodeProg e) (false :: z₀) = some (y, s + M) := by
    rw [show decodeProg e = q' from decodeProg_encodeProg q']
    exact evalWordProg_mono hbound q' (false :: z₀) hpad
  exact hz₀_dis ⟨y, s + M, hev, htb.trans (hF z₀ heven)⟩

/-- Dispatch body for `ly90DiagStepProg` after computing `s2 = encPair cur simRes`. -/
def ly90DiagDispatchProg (codeP codeBrute : Nat) : WordProg :=
  .branch (.pairR .id)
    (.const [false, false])
    (.const [false, false])
    (.branch (.pairR (.tail (.pairR .id)))
      (.const [false, false])
      (.branch (.comp (.tail (.pairR (.tail (.pairR .id)))) (isEvenPhaseProg codeP))
        (.const [false, false])
        (.const [false, false])
        (.cons false (.pairR (.tail
          (.sim (.const (natToUnary codeBrute)) (.tail (.pairR (.tail (.pairR .id)))) (.pairL .id))))))
      (.branch (.comp (mkPairProg (.comp (.tail (.pairR (.tail (.pairR .id)))) toUnaryLenProg)
          (.pairL .id)) ltUnaryProg)
        (.const [false, false])
        (.const [false, false])
        (.cons true (.tail (.pairR (.tail (.pairR .id)))))))

/-- One tail-recursive step of `ly90DiagEvalProg`: operates on `true :: cur`, checking whether
`cur` is a diagonal point and either halting with `false :: [b]` or recursing to `true :: w'`
with `w'.length < cur.length`. -/
def ly90DiagStepProg (codeP codeBrute k : Nat) : WordProg :=
  .comp (mkPairProg (.tail .id) (.comp (.tail .id) (phaseInfoProg codeP)))
    (.branch (.pairR (.pairR .id))
      (.branch (.tail (.pairR (.pairL (.pairR .id))))
        (.const [false, false])
        (.const [false, false])
        (.branch (.comp (.pairL .id) allTrueProg)
          (.const [false, false])
          (.const [false, false])
          (.comp (mkPairProg (.pairL .id)
              (.sim (.pairL (.pairL (.pairR .id))) (.cons true (.pairL .id))
                (.append (.comp (.cons true (.pairL .id)) (powUnaryProg k)) (.const (natToUnary k)))))
            (ly90DiagDispatchProg codeP codeBrute))))
      (.const [false, false])
      (.const [false, false]))

/-- Total polynomial-time `WordProg` computing `[ly90DiagEval spec hL_notP k x]` on every `x`. -/
def ly90DiagEvalProg (codeP codeBrute k : Nat) : WordProg :=
  .comp (.cons true .id) (.tail (.iter (ly90DiagStepProg codeP codeBrute k)))

private noncomputable def ly90DiagDispatchOut {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k n_e : Nat) : Word → Word
  | true :: rest =>
      match pairRight rest with
      | [] => [false, false]
      | false :: w' =>
          if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then [false, L w'] else [false, false]
      | true :: w' =>
          if w'.length < n_e then true :: w' else [false, false]
  | _ => [false, false]

private theorem evalWordProg_ly90DiagDispatch {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k codeP codeBrute : Nat) (hk : 1 ≤ k)
    (hcodeP : decodeProg codeP = ly90PhaseProg spec.v spec.cw spec.kw k)
    (hcodeB : decodeProg codeBrute = bruteDecideProg spec.v spec.cw spec.kw) :
    ∃ Cd : Nat, 1 ≤ Cd ∧ ∀ (e : Nat) (simRes : Word) (F : Nat),
      let n_e := phaseStart spec hL_notP k (3 * e + 2)
      let cur := natToUnary n_e
      (simRes = [false] ∨ ∃ ts y, ts ≤ (n_e + 1) ^ k + k ∧
        evalWordProg ((n_e + 1) ^ k + k) (decodeProg e) (true :: cur) = some (y, ts) ∧
        simRes = true :: encPair (unary ts) y) →
      Cd * (n_e + 1) ^ (2 * k + 2) ≤ F →
      ∃ t, t ≤ Cd * (n_e + 1) ^ (2 * k + 2) ∧
        evalWordProg F (ly90DiagDispatchProg codeP codeBrute) (encPair cur simRes) =
          some (ly90DiagDispatchOut spec hL_notP k n_e simRes, t) := by
  refine ⟨(codeP + 1400) * (k + 4) ^ 2 + codeBrute + 2000, by omega, fun e simRes F => ?_⟩
  intro n_e cur hsim hF
  set Cd := (codeP + 1400) * (k + 4) ^ 2 + codeBrute + 2000
  set s2 := encPair cur simRes
  have h1p : 1 ≤ (n_e + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  have h1p2 : 1 ≤ (n_e + 1) ^ (2 * k + 2) := Nat.one_le_pow _ _ (by omega)
  have hne_pk : n_e + 1 ≤ (n_e + 1) ^ k := Nat.le_self_pow (by omega : k ≠ 0) _
  have hpk_2k : (n_e + 1) ^ k ≤ (n_e + 1) ^ (2 * k + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h2k_2k2 : (n_e + 1) ^ (2 * k) ≤ (n_e + 1) ^ (2 * k + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsim_len : simRes.length ≤ 4 * (n_e + 1) ^ k + 4 * k + 2 * n_e + 10 := by
    rcases hsim with rfl | ⟨ts, y, hts, hy, rfl⟩
    · simp
    · have hy_len := evalWordProg_output_len_le hy
      simp only [List.length_cons, encPair_length, unary_length, cur, natToUnary_length] at hy_len ⊢
      omega
  have hs2_len : s2.length ≤ 4 * (n_e + 1) ^ k + 4 * k + 4 * n_e + 12 := by
    simp only [s2, encPair_length, cur, natToUnary_length]; omega
  have hpL : evalWordProg (s2.length + 2) (.pairL .id) s2 = some (cur, s2.length + 2) := by
    have h := evalWordProg_pairL (F := s2.length + 2) (evalWordProg_id (F := 1) s2 (le_refl 1)) (by omega)
    rw [show 1 + s2.length + 1 = s2.length + 2 by omega] at h
    simpa only [s2, pairLeft_encPair] using h
  have hpR : evalWordProg (s2.length + 2) (.pairR .id) s2 = some (simRes, s2.length + 2) := by
    have h := evalWordProg_pairR (F := s2.length + 2) (evalWordProg_id (F := 1) s2 (le_refl 1)) (by omega)
    rw [show 1 + s2.length + 1 = s2.length + 2 by omega] at h
    simpa only [s2, pairRight_encPair] using h
  have hcf : evalWordProg 3 (.const [false, false]) s2 = some ([false, false], 3) :=
    evalWordProg_const [false, false] s2 (by decide)
  have hs2_big : s2.length ≤ 10 * (k + 4) * (n_e + 1) ^ k := by
    have h1 : 4 * k + 12 ≤ 4 * (k + 4) * (n_e + 1) ^ k := by nlinarith only [h1p]
    nlinarith only [hs2_len, hne_pk, h1]
  have hs2_bound : s2.length + 20 ≤ 200 * (k + 4) ^ 2 * (n_e + 1) ^ (2 * k + 2) := by
    have h10 : 10 * (k + 4) + 20 ≤ 200 * (k + 4) ^ 2 := by nlinarith only []
    have hmul := Nat.mul_le_mul h10 hpk_2k
    nlinarith only [hs2_big, hmul, h1p, h1p2]
  have hCd_ge200 : 1200 * (k + 4) ^ 2 * (n_e + 1) ^ (2 * k + 2) ≤ Cd * (n_e + 1) ^ (2 * k + 2) := by
    have : 1200 * (k + 4) ^ 2 ≤ Cd := by dsimp only [Cd]; nlinarith only []
    exact Nat.mul_le_mul_right _ this
  have h2s2_cd : 4 * s2.length + 40 ≤ Cd * (n_e + 1) ^ (2 * k + 2) := by
    nlinarith only [hs2_bound, hCd_ge200]
  rcases hsim with rfl | ⟨ts, y, hts, hy, rfl⟩
  · refine ⟨(s2.length + 2) + 3 + 1, by omega, ?_⟩
    rw [ly90DiagDispatchProg]
    apply evalWordProg_branch_false hpR hcf; omega
  · set rest := encPair (unary ts) y
    have hrest_len : rest.length ≤ s2.length := by
      simp only [s2, rest, encPair_length, List.length_cons]; omega
    have htl : evalWordProg (s2.length + 3) (.tail (.pairR .id)) s2 = some (rest, s2.length + 3) := by
      have h := evalWordProg_tail (F := s2.length + 3) hpR (by omega)
      simpa only [List.tail_cons] using h
    have hy_ev : evalWordProg (s2.length + rest.length + 4) (.pairR (.tail (.pairR .id))) s2 =
        some (y, s2.length + rest.length + 4) := by
      have h := evalWordProg_pairR (F := s2.length + rest.length + 4) htl (by omega)
      rw [show s2.length + 3 + rest.length + 1 = s2.length + rest.length + 4 by omega] at h
      simpa only [rest, pairRight_encPair] using h
    have hy_len : y.length ≤ (n_e + 1) + ((n_e + 1) ^ k + k) := by
      have h1 := evalWordProg_output_len_le hy
      simp only [List.length_cons, cur, natToUnary_length] at h1; omega
    cases hyc : y with
    | nil =>
        rw [hyc] at hy_ev
        have hbr : evalWordProg (F - (s2.length + 2) - 1)
            (.branch (.pairR (.tail (.pairR .id))) (.const [false, false])
              (.branch (.comp (.tail (.pairR (.tail (.pairR .id)))) (isEvenPhaseProg codeP))
                (.const [false, false]) (.const [false, false])
                (.cons false (.pairR (.tail (.sim (.const (natToUnary codeBrute))
                  (.tail (.pairR (.tail (.pairR .id)))) (.pairL .id))))))
              (.branch (.comp (mkPairProg (.comp (.tail (.pairR (.tail (.pairR .id)))) toUnaryLenProg)
                  (.pairL .id)) ltUnaryProg)
                (.const [false, false]) (.const [false, false])
                (.cons true (.tail (.pairR (.tail (.pairR .id))))))) s2 =
            some ([false, false], (s2.length + rest.length + 4) + 3 + 1) := by
          apply evalWordProg_branch_nil hy_ev hcf; omega
        refine ⟨(s2.length + 2) + ((s2.length + rest.length + 4) + 3 + 1) + 1, by omega, ?_⟩
        have hout : ly90DiagDispatchOut spec hL_notP k n_e (true :: rest) = [false, false] := by
          simp only [ly90DiagDispatchOut, rest, pairRight_encPair, hyc]
        rw [hout, ly90DiagDispatchProg]
        apply evalWordProg_branch_true hpR hbr; omega
    | cons b w' =>
        rw [hyc] at hy_ev hy_len
        have hw'_ev : evalWordProg (s2.length + rest.length + 5)
            (.tail (.pairR (.tail (.pairR .id)))) s2 =
            some (w', s2.length + rest.length + 5) := by
          have h := evalWordProg_tail (F := s2.length + rest.length + 5) hy_ev (by omega)
          simpa only [List.tail_cons] using h
        have hw'_le : w'.length + 1 ≤ (k + 2) * (n_e + 1) ^ k := by
          simp only [List.length_cons] at hy_len
          have hk_le : k ≤ k * (n_e + 1) ^ k := Nat.le_mul_of_pos_right k (by omega)
          nlinarith only [hy_len, hne_pk, hk_le]
        have hw'_sq : (w'.length + 1) ^ 2 ≤ (k + 2) ^ 2 * (n_e + 1) ^ (2 * k) := by
          calc (w'.length + 1) ^ 2 ≤ ((k + 2) * (n_e + 1) ^ k) ^ 2 := Nat.pow_le_pow_left hw'_le 2
            _ = (k + 2) ^ 2 * ((n_e + 1) ^ k) ^ 2 := Nat.mul_pow _ _ 2
            _ = (k + 2) ^ 2 * (n_e + 1) ^ (2 * k) := by rw [← Nat.pow_mul, Nat.mul_comm k 2]
        cases b with
        | false =>
            obtain ⟨te, hte, hev⟩ := evalWordProg_isEvenPhaseProg spec hL_notP k codeP hcodeP w'
              (F := (codeP + 1250) * (w'.length + 1) ^ 2) (le_refl _)
            set Fcond := (s2.length + rest.length + 5) + (codeP + 1250) * (w'.length + 1) ^ 2
            have hcond := evalWordProg_comp (F := Fcond) hw'_ev hev (by dsimp only [Fcond]; omega)
            have hcond_le : Fcond ≤ (codeP + 1250) * (k + 2) ^ 2 * (n_e + 1) ^ (2 * k + 2) +
                2 * s2.length + 10 := by
              have h1 : (codeP + 1250) * (w'.length + 1) ^ 2 ≤
                  (codeP + 1250) * ((k + 2) ^ 2 * (n_e + 1) ^ (2 * k + 2)) :=
                Nat.mul_le_mul_left _ (le_trans hw'_sq (Nat.mul_le_mul_left _ h2k_2k2))
              dsimp only [Fcond]; nlinarith only [h1, hrest_len]
            have hB_le : codeBrute ≤ codeBrute * (n_e + 1) ^ (2 * k + 2) :=
              Nat.le_mul_of_pos_right _ (by omega)
            have hP_le : (codeP + 1250) * (k + 2) ^ 2 * (n_e + 1) ^ (2 * k + 2) +
                120 * (k + 4) ^ 2 * (n_e + 1) ^ (2 * k + 2) ≤
                (codeP + 1400) * (k + 4) ^ 2 * (n_e + 1) ^ (2 * k + 2) := by
              have h1 : (codeP + 1250) * (k + 2) ^ 2 ≤ (codeP + 1250) * (k + 4) ^ 2 :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
              have h2 := Nat.mul_le_mul_right ((n_e + 1) ^ (2 * k + 2)) h1
              nlinarith only [h2, h1p2]
            have hs_small : 10 * s2.length + 10 * n_e + 100 ≤
                120 * (k + 4) ^ 2 * (n_e + 1) ^ (2 * k + 2) := by
              have h10 : 10 * (10 * (k + 4)) + 110 ≤ 120 * (k + 4) ^ 2 := by nlinarith only []
              have hmul := Nat.mul_le_mul h10 hpk_2k
              nlinarith only [hs2_big, hne_pk, h1p, h1p2, hmul]
            have hCd_eq : Cd * (n_e + 1) ^ (2 * k + 2) =
                (codeP + 1400) * (k + 4) ^ 2 * (n_e + 1) ^ (2 * k + 2) +
                  codeBrute * (n_e + 1) ^ (2 * k + 2) + 2000 * (n_e + 1) ^ (2 * k + 2) := by
              dsimp only [Cd]; ring
            have hbr_f : ∃ tf, tf ≤ Fcond + codeBrute + 4 * s2.length + 5 * n_e + 40 ∧
                evalWordProg (F - (s2.length + 2) - 1 - (s2.length + rest.length + 4) - 1)
                  (.branch (.comp (.tail (.pairR (.tail (.pairR .id)))) (isEvenPhaseProg codeP))
                    (.const [false, false]) (.const [false, false])
                    (.cons false (.pairR (.tail (.sim (.const (natToUnary codeBrute))
                      (.tail (.pairR (.tail (.pairR .id)))) (.pairL .id)))))) s2 =
                  some (if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then [false, L w']
                    else [false, false], tf) := by
              by_cases hev_w : (phaseOf spec hL_notP k w'.length).1 % 3 = 0
              · rw [decide_eq_true hev_w] at hcond
                simp only [hev_w, ↓reduceIte]
                have hgap := oddDiagPhase_gap_ge spec hL_notP k e
                change n_e + ((n_e + 1) ^ k + k) + 10 < phaseStart spec hL_notP k (3 * (e + 1)) at hgap
                have hw'_gap : w'.length < phaseStart spec hL_notP k (3 * (e + 1)) := by
                  simp only [List.length_cons] at hy_len; omega
                have hw'_lt_b : w'.length < phaseStart spec hL_notP k (3 * e + 1) := by
                  have hsp := phaseOf_spec spec hL_notP k w'.length
                  have hs_lt : (phaseOf spec hL_notP k w'.length).1 < 3 * (e + 1) := by
                    by_contra hge
                    have := (phaseStart_strictMono spec hL_notP k).monotone
                      (show 3 * (e + 1) ≤ (phaseOf spec hL_notP k w'.length).1 by omega)
                    omega
                  have hs_le : (phaseOf spec hL_notP k w'.length).1 + 1 ≤ 3 * e + 1 := by omega
                  exact lt_of_lt_of_le hsp.2.1 ((phaseStart_strictMono spec hL_notP k).monotone hs_le)
                obtain ⟨tb, htb⟩ := oddWaitPhase_brute_halts spec hL_notP k e hw'_lt_b
                have htb_le : tb ≤ n_e := evalWordProg_steps_le htb
                have hcB : evalWordProg (codeBrute + 1) (.const (natToUnary codeBrute)) s2 =
                    some (natToUnary codeBrute, codeBrute + 1) := by
                  simpa only [natToUnary_length] using
                    evalWordProg_const (F := codeBrute + 1) (natToUnary codeBrute) s2 (by simp)
                set Fsim := (codeBrute + 1) + (s2.length + rest.length + 5) + (s2.length + 2) +
                  2 * n_e + 10
                have hsimB : evalWordProg Fsim
                    (.sim (.const (natToUnary codeBrute))
                      (.tail (.pairR (.tail (.pairR .id)))) (.pairL .id)) s2 =
                    some (true :: encPair (unary tb) [L w'],
                      (codeBrute + 1) + (s2.length + rest.length + 5) + (s2.length + 2) + 2 * tb + 1 + 5) := by
                  have h := evalWordProg_sim_some (F := Fsim) hcB hw'_ev hpL
                    (by simpa only [natToUnary_length, cur, hcodeB] using htb)
                    (by simp only [natToUnary_length, cur, List.length_singleton, Fsim]; omega)
                  simpa only [List.length_singleton] using h
                have htlB : evalWordProg (Fsim + 1)
                    (.tail (.sim (.const (natToUnary codeBrute))
                      (.tail (.pairR (.tail (.pairR .id)))) (.pairL .id))) s2 =
                    some (encPair (unary tb) [L w'],
                      ((codeBrute + 1) + (s2.length + rest.length + 5) + (s2.length + 2) + 2 * tb + 1 + 5) + 1) := by
                  have h := evalWordProg_tail (F := Fsim + 1) hsimB (by dsimp only [Fsim]; omega)
                  simpa only [List.tail_cons] using h
                have hprB : evalWordProg (Fsim + (2 * tb + 4) + 2)
                    (.pairR (.tail (.sim (.const (natToUnary codeBrute))
                      (.tail (.pairR (.tail (.pairR .id)))) (.pairL .id)))) s2 =
                    some ([L w'],
                      (((codeBrute + 1) + (s2.length + rest.length + 5) + (s2.length + 2) + 2 * tb + 1 + 5) + 1) +
                        (encPair (unary tb) [L w']).length + 1) := by
                  have hlen_p : (encPair (unary tb) [L w']).length = 2 * tb + 4 := by
                    simp only [encPair_length, unary_length, List.length_singleton]; omega
                  have h := evalWordProg_pairR (F := Fsim + (2 * tb + 4) + 2) htlB
                    (by rw [hlen_p]; dsimp only [Fsim]; omega)
                  simpa only [pairRight_encPair] using h
                have hconsB := evalWordProg_cons (F := Fsim + (2 * tb + 4) + 3) false hprB (by
                  simp only [encPair_length, unary_length, List.length_singleton, Fsim]; omega)
                have hrem_ok : Fcond + (Fsim + (2 * tb + 4) + 3) + 1 + (s2.length + 2) + 1 +
                    (s2.length + rest.length + 4) + 1 ≤ F := by
                  dsimp only [Fsim] at *; omega
                have htb_s : ((codeBrute + 1) + (s2.length + rest.length + 5) + (s2.length + 2) + 2 * tb + 1 + 5) +
                    1 + (encPair (unary tb) [L w']).length + 1 + 1 ≤ codeBrute + 4 * s2.length + 5 * n_e + 35 := by
                  simp only [encPair_length, unary_length, List.length_singleton]; omega
                refine ⟨((s2.length + rest.length + 5) + te) +
                    ((((codeBrute + 1) + (s2.length + rest.length + 5) + (s2.length + 2) + 2 * tb + 1 + 5) +
                      1 + (encPair (unary tb) [L w']).length + 1) + 1) + 1, by
                  have : (s2.length + rest.length + 5) + te ≤ Fcond := by dsimp only [Fcond]; omega
                  omega, ?_⟩
                apply evalWordProg_branch_true hcond hconsB
                have : (s2.length + rest.length + 5) + te ≤ Fcond := by dsimp only [Fcond]; omega
                omega
              · rw [decide_eq_false hev_w] at hcond
                simp only [hev_w, ↓reduceIte]
                have hrem_ok : Fcond + 4 + (s2.length + 2) + 1 + (s2.length + rest.length + 4) + 1 ≤ F := by
                  omega
                refine ⟨((s2.length + rest.length + 5) + te) + 3 + 1, by dsimp only [Fcond]; omega, ?_⟩
                apply evalWordProg_branch_false hcond hcf
                have : (s2.length + rest.length + 5) + te ≤ Fcond := by dsimp only [Fcond]; omega
                omega
            obtain ⟨tf, htf, hbr_f_ev⟩ := hbr_f
            have htot_f : (s2.length + 2) + ((s2.length + rest.length + 4) + tf + 1) + 1 ≤
                Cd * (n_e + 1) ^ (2 * k + 2) := by
              omega
            have hbr_m : evalWordProg (F - (s2.length + 2) - 1)
                (.branch (.pairR (.tail (.pairR .id))) (.const [false, false])
                  (.branch (.comp (.tail (.pairR (.tail (.pairR .id)))) (isEvenPhaseProg codeP))
                    (.const [false, false]) (.const [false, false])
                    (.cons false (.pairR (.tail (.sim (.const (natToUnary codeBrute))
                      (.tail (.pairR (.tail (.pairR .id)))) (.pairL .id))))))
                  (.branch (.comp (mkPairProg (.comp (.tail (.pairR (.tail (.pairR .id)))) toUnaryLenProg)
                      (.pairL .id)) ltUnaryProg)
                    (.const [false, false]) (.const [false, false])
                    (.cons true (.tail (.pairR (.tail (.pairR .id))))))) s2 =
                some (if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then [false, L w']
                  else [false, false], (s2.length + rest.length + 4) + tf + 1) := by
              apply evalWordProg_branch_false hy_ev hbr_f_ev; omega
            refine ⟨(s2.length + 2) + ((s2.length + rest.length + 4) + tf + 1) + 1, htot_f, ?_⟩
            have hout : ly90DiagDispatchOut spec hL_notP k n_e (true :: rest) =
                (if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then [false, L w'] else [false, false]) := by
              simp only [ly90DiagDispatchOut, rest, pairRight_encPair, hyc]
            rw [hout, ly90DiagDispatchProg]
            apply evalWordProg_branch_true hpR hbr_m; omega
        | true =>
            have htuW := evalWordProg_comp (F := (s2.length + rest.length + 5) + (2 * w'.length + 5))
              hw'_ev (evalWordProg_toUnaryLenProg w' (le_refl _)) (by omega)
            set Fmk := 2 * ((s2.length + rest.length + 5) + (2 * w'.length + 5)) + (s2.length + 2) +
              5 * w'.length + n_e + 5
            obtain ⟨smk, hsmk, hmk⟩ := evalWordProg_mkPairProg htuW hpL (F := Fmk)
              (by simp only [natToUnary_length, cur, Fmk]; omega)
            have hsmk_le : smk ≤ Fmk := evalWordProg_steps_le hmk
            obtain ⟨slt, hslt, hlt⟩ := evalWordProg_ltUnaryProg w'.length n_e
              (F := 40 * (w'.length + 1) * (w'.length + n_e + 2)) (le_refl _)
            set Fcond := max Fmk (smk + 40 * (w'.length + 1) * (w'.length + n_e + 2))
            have hcond : evalWordProg Fcond
                (.comp (mkPairProg (.comp (.tail (.pairR (.tail (.pairR .id)))) toUnaryLenProg)
                  (.pairL .id)) ltUnaryProg) s2 =
                some ([decide (w'.length < n_e)], smk + slt) :=
              evalWordProg_comp hmk hlt (le_refl _)
            have hFcond_le : Fcond ≤ 100 * (k + 4) ^ 2 * (n_e + 1) ^ (2 * k + 2) := by
              have h1 : w'.length + n_e + 2 ≤ (k + 3) * (n_e + 1) ^ k := by
                nlinarith only [hw'_le, hne_pk]
              have h2 : (w'.length + 1) * (w'.length + n_e + 2) ≤
                  ((k + 2) * (n_e + 1) ^ k) * ((k + 3) * (n_e + 1) ^ k) :=
                Nat.mul_le_mul hw'_le h1
              have h3 : ((k + 2) * (n_e + 1) ^ k) * ((k + 3) * (n_e + 1) ^ k) =
                  (k + 2) * (k + 3) * (n_e + 1) ^ (2 * k) := by
                rw [Nat.two_mul, Nat.pow_add]; ring
              have h4 : 40 * ((k + 2) * (k + 3)) ≤ 40 * (k + 4) ^ 2 := by nlinarith only []
              have h5 : 40 * (w'.length + 1) * (w'.length + n_e + 2) ≤
                  40 * (k + 4) ^ 2 * (n_e + 1) ^ (2 * k + 2) := by
                calc 40 * (w'.length + 1) * (w'.length + n_e + 2)
                    = 40 * ((w'.length + 1) * (w'.length + n_e + 2)) := by ring
                  _ ≤ 40 * ((k + 2) * (k + 3) * (n_e + 1) ^ (2 * k)) := by rw [← h3]; exact Nat.mul_le_mul_left 40 h2
                  _ = 40 * ((k + 2) * (k + 3)) * (n_e + 1) ^ (2 * k) := by ring
                  _ ≤ 40 * (k + 4) ^ 2 * (n_e + 1) ^ (2 * k + 2) := Nat.mul_le_mul h4 h2k_2k2
              have hFmk_le : Fmk ≤ 55 * (k + 4) ^ 2 * (n_e + 1) ^ (2 * k + 2) := by
                have h6 : 5 * s2.length + 9 * w'.length + n_e + 30 ≤
                    55 * (k + 4) ^ 2 * (n_e + 1) ^ (2 * k + 2) := by
                  have ha : 5 * (10 * (k + 4)) + 9 * (k + 2) + 32 ≤ 55 * (k + 4) ^ 2 := by
                    nlinarith only []
                  have hmul := Nat.mul_le_mul ha hpk_2k
                  nlinarith only [hs2_big, hw'_le, hne_pk, h1p, h1p2, hmul]
                dsimp only [Fmk]; omega
              dsimp only [Fcond]
              exact max_le (by nlinarith only [hFmk_le]) (by nlinarith only [hFmk_le, hsmk_le, h5])
            have hcond_s : smk + slt ≤ Fcond := evalWordProg_steps_le hcond
            have htot_ok : Fcond + 6 * s2.length + 40 ≤ Cd * (n_e + 1) ^ (2 * k + 2) := by
              have hs_s : 6 * s2.length + 40 ≤ 70 * (k + 4) ^ 2 * (n_e + 1) ^ (2 * k + 2) := by
                have h6 : 6 * (10 * (k + 4)) + 40 ≤ 70 * (k + 4) ^ 2 := by nlinarith only []
                have hmul := Nat.mul_le_mul h6 hpk_2k
                nlinarith only [hs2_big, h1p, h1p2, hmul]
              nlinarith only [hFcond_le, hs_s, hCd_ge200]
            by_cases hw_lt : w'.length < n_e
            · rw [decide_eq_true hw_lt] at hcond
              have hcw' := evalWordProg_cons (F := s2.length + rest.length + 6) true hw'_ev (by omega)
              have hbr_t : evalWordProg (F - (s2.length + 2) - 1 - (s2.length + rest.length + 4) - 1)
                  (.branch (.comp (mkPairProg (.comp (.tail (.pairR (.tail (.pairR .id)))) toUnaryLenProg)
                      (.pairL .id)) ltUnaryProg)
                    (.const [false, false]) (.const [false, false])
                    (.cons true (.tail (.pairR (.tail (.pairR .id)))))) s2 =
                  some (true :: w', (smk + slt) + (s2.length + rest.length + 6) + 1) := by
                apply evalWordProg_branch_true hcond hcw'; omega
              have hbr_m : evalWordProg (F - (s2.length + 2) - 1)
                  (.branch (.pairR (.tail (.pairR .id))) (.const [false, false])
                    (.branch (.comp (.tail (.pairR (.tail (.pairR .id)))) (isEvenPhaseProg codeP))
                      (.const [false, false]) (.const [false, false])
                      (.cons false (.pairR (.tail (.sim (.const (natToUnary codeBrute))
                        (.tail (.pairR (.tail (.pairR .id)))) (.pairL .id))))))
                    (.branch (.comp (mkPairProg (.comp (.tail (.pairR (.tail (.pairR .id)))) toUnaryLenProg)
                        (.pairL .id)) ltUnaryProg)
                      (.const [false, false]) (.const [false, false])
                      (.cons true (.tail (.pairR (.tail (.pairR .id))))))) s2 =
                  some (true :: w', (s2.length + rest.length + 4) +
                    ((smk + slt) + (s2.length + rest.length + 6) + 1) + 1) := by
                apply evalWordProg_branch_true hy_ev hbr_t; omega
              refine ⟨(s2.length + 2) + ((s2.length + rest.length + 4) +
                  ((smk + slt) + (s2.length + rest.length + 6) + 1) + 1) + 1, by omega, ?_⟩
              have hout : ly90DiagDispatchOut spec hL_notP k n_e (true :: rest) = true :: w' := by
                simp only [ly90DiagDispatchOut, rest, pairRight_encPair, hyc, hw_lt, ↓reduceIte]
              rw [hout, ly90DiagDispatchProg]
              apply evalWordProg_branch_true hpR hbr_m; omega
            · rw [decide_eq_false hw_lt] at hcond
              have hbr_t : evalWordProg (F - (s2.length + 2) - 1 - (s2.length + rest.length + 4) - 1)
                  (.branch (.comp (mkPairProg (.comp (.tail (.pairR (.tail (.pairR .id)))) toUnaryLenProg)
                      (.pairL .id)) ltUnaryProg)
                    (.const [false, false]) (.const [false, false])
                    (.cons true (.tail (.pairR (.tail (.pairR .id)))))) s2 =
                  some ([false, false], (smk + slt) + 3 + 1) := by
                apply evalWordProg_branch_false hcond hcf; omega
              have hbr_m : evalWordProg (F - (s2.length + 2) - 1)
                  (.branch (.pairR (.tail (.pairR .id))) (.const [false, false])
                    (.branch (.comp (.tail (.pairR (.tail (.pairR .id)))) (isEvenPhaseProg codeP))
                      (.const [false, false]) (.const [false, false])
                      (.cons false (.pairR (.tail (.sim (.const (natToUnary codeBrute))
                        (.tail (.pairR (.tail (.pairR .id)))) (.pairL .id))))))
                    (.branch (.comp (mkPairProg (.comp (.tail (.pairR (.tail (.pairR .id)))) toUnaryLenProg)
                        (.pairL .id)) ltUnaryProg)
                      (.const [false, false]) (.const [false, false])
                      (.cons true (.tail (.pairR (.tail (.pairR .id))))))) s2 =
                  some ([false, false], (s2.length + rest.length + 4) + ((smk + slt) + 3 + 1) + 1) := by
                apply evalWordProg_branch_true hy_ev hbr_t; omega
              refine ⟨(s2.length + 2) + ((s2.length + rest.length + 4) + ((smk + slt) + 3 + 1) + 1) + 1,
                by omega, ?_⟩
              have hout : ly90DiagDispatchOut spec hL_notP k n_e (true :: rest) = [false, false] := by
                simp only [ly90DiagDispatchOut, rest, pairRight_encPair, hyc, hw_lt, ↓reduceIte]
              rw [hout, ly90DiagDispatchProg]
              apply evalWordProg_branch_true hpR hbr_m; omega

private theorem evalWordProg_ly90DiagStep {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k codeP codeBrute : Nat) (hk : 1 ≤ k)
    (hcodeP : decodeProg codeP = ly90PhaseProg spec.v spec.cw spec.kw k)
    (hcodeB : decodeProg codeBrute = bruteDecideProg spec.v spec.cw spec.kw) :
    ∃ Cs : Nat, 1 ≤ Cs ∧ ∀ (cur : Word) (M : Nat), Cs * (cur.length + 1) ^ (2 * k + 4) ≤ M →
      ∃ t, t ≤ Cs * (cur.length + 1) ^ (2 * k + 4) ∧
        evalWordProg M (ly90DiagStepProg codeP codeBrute k) (true :: cur) =
          some (let ph := phaseOf spec hL_notP k cur.length
            if ph.1 % 3 = 2 ∧ ph.2 = 0 ∧ cur = natToUnary cur.length then
              match evalWordProg ((cur.length + 1) ^ k + k) (decodeProg (ph.1 / 3)) (true :: cur) with
              | none => [false, false]
              | some (y, _) =>
                  match y with
                  | [] => [false, false]
                  | false :: w' =>
                      if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then [false, L w']
                      else [false, false]
                  | true :: w' =>
                      if w'.length < cur.length then true :: w' else [false, false]
            else [false, false], t) := by
  obtain ⟨Cp, hCp1, hCp⟩ := evalWordProg_powUnaryProg k
  obtain ⟨Cd, hCd1, hCd⟩ := evalWordProg_ly90DiagDispatch spec hL_notP k codeP codeBrute hk hcodeP hcodeB
  set Cs := codeP + Cp * 2 ^ (k + 2) + Cd + 20 * k + 2200
  refine ⟨Cs, by omega, fun cur M hM => ?_⟩
  set res := phaseOf spec hL_notP k cur.length
  have hspec := phaseOf_spec spec hL_notP k cur.length
  have hs_le : res.1 ≤ cur.length := le_trans (le_phaseStart spec hL_notP k res.1) hspec.1
  have hrem_le : res.2 ≤ cur.length := by rw [hspec.2.2]; omega
  set inner := encPair (natToUnary (res.1 / 3)) (natToUnary (res.1 % 3))
  set info := encPair inner (natToUnary res.2)
  set st := encPair cur info
  have hinner_len : inner.length ≤ 2 * cur.length + 4 := by
    simp only [inner, encPair_length, natToUnary_length]; have := Nat.div_le_self res.1 3; omega
  have hinfo_len : info.length ≤ 5 * cur.length + 10 := by
    simp only [info, encPair_length, natToUnary_length]; omega
  have hst_len : st.length ≤ 7 * cur.length + 12 := by
    simp only [st, encPair_length]; omega
  have h1p : 1 ≤ (cur.length + 1) ^ (2 * k + 4) := Nat.one_le_pow _ _ (by omega)
  have h2_p : (cur.length + 1) ^ 2 ≤ (cur.length + 1) ^ (2 * k + 4) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h2k2_p : (cur.length + 1) ^ (2 * k + 2) ≤ (cur.length + 1) ^ (2 * k + 4) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hk2_p : (cur.length + 1) ^ (k + 2) ≤ (cur.length + 1) ^ (2 * k + 4) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have htl : evalWordProg 2 (.tail .id) (true :: cur) = some (cur, 2) := by
    have h := evalWordProg_tail (F := 2) (evalWordProg_id (F := 1) (true :: cur) (le_refl 1)) (by omega)
    simpa only [List.tail_cons] using h
  obtain ⟨ti, hti, hi⟩ := evalWordProg_phaseInfoProg spec hL_notP k codeP hcodeP cur
    (F := (codeP + 1200) * (cur.length + 1) ^ 2) (le_refl _)
  have hci := evalWordProg_comp (F := 2 + (codeP + 1200) * (cur.length + 1) ^ 2) htl hi (by omega)
  set Fpre := 2 * 2 + (2 + (codeP + 1200) * (cur.length + 1) ^ 2) + 5 * cur.length + info.length + 5
  obtain ⟨spre, hspre, hpre⟩ := evalWordProg_mkPairProg htl hci (F := Fpre) (le_refl _)
  have hspre_le : spre ≤ Fpre := evalWordProg_steps_le hpre
  have hFpre_le : Fpre ≤ (codeP + 1250) * (cur.length + 1) ^ (2 * k + 4) := by
    have h1 : 5 * cur.length + info.length + 11 ≤ 50 * (cur.length + 1) ^ 2 := by
      nlinarith only [hinfo_len]
    have h2 : (codeP + 1250) * (cur.length + 1) ^ 2 =
        (codeP + 1200) * (cur.length + 1) ^ 2 + 50 * (cur.length + 1) ^ 2 := by ring
    have h3 : (codeP + 1250) * (cur.length + 1) ^ 2 ≤
        (codeP + 1250) * (cur.length + 1) ^ (2 * k + 4) := Nat.mul_le_mul_left _ h2_p
    dsimp only [Fpre]; omega
  have hpL : evalWordProg (st.length + 2) (.pairL .id) st = some (cur, st.length + 2) := by
    have h := evalWordProg_pairL (F := st.length + 2) (evalWordProg_id (F := 1) st (le_refl 1)) (by omega)
    rw [show 1 + st.length + 1 = st.length + 2 by omega] at h
    simpa only [st, pairLeft_encPair] using h
  have hpR : evalWordProg (st.length + 2) (.pairR .id) st = some (info, st.length + 2) := by
    have h := evalWordProg_pairR (F := st.length + 2) (evalWordProg_id (F := 1) st (le_refl 1)) (by omega)
    rw [show 1 + st.length + 1 = st.length + 2 by omega] at h
    simpa only [st, pairRight_encPair] using h
  have hrem : evalWordProg (st.length + info.length + 3) (.pairR (.pairR .id)) st =
      some (natToUnary res.2, st.length + info.length + 3) := by
    have h := evalWordProg_pairR (F := st.length + info.length + 3) hpR (by omega)
    rw [show st.length + 2 + info.length + 1 = st.length + info.length + 3 by omega] at h
    simpa only [info, pairRight_encPair] using h
  have hcf : evalWordProg 3 (.const [false, false]) st = some ([false, false], 3) :=
    evalWordProg_const [false, false] st (by decide)
  set Fbody := M - spre
  have hCs_split : Cs * (cur.length + 1) ^ (2 * k + 4) =
      (codeP + 1250) * (cur.length + 1) ^ (2 * k + 4) +
        Cp * 2 ^ (k + 2) * (cur.length + 1) ^ (2 * k + 4) +
        Cd * (cur.length + 1) ^ (2 * k + 4) +
        (20 * k + 950) * (cur.length + 1) ^ (2 * k + 4) := by
    dsimp only [Cs]; ring
  have hFbody_ge : (Cp * 2 ^ (k + 2) + Cd + 20 * k + 950) * (cur.length + 1) ^ (2 * k + 4) ≤ Fbody := by
    have h1 : (Cp * 2 ^ (k + 2) + Cd + 20 * k + 950) * (cur.length + 1) ^ (2 * k + 4) =
        Cp * 2 ^ (k + 2) * (cur.length + 1) ^ (2 * k + 4) +
        Cd * (cur.length + 1) ^ (2 * k + 4) +
        (20 * k + 950) * (cur.length + 1) ^ (2 * k + 4) := by ring
    dsimp only [Fbody]; omega
  have hbody : ∃ tb, tb ≤ (Cp * 2 ^ (k + 2) + Cd + 20 * k + 950) * (cur.length + 1) ^ (2 * k + 4) ∧
      evalWordProg Fbody
        (.branch (.pairR (.pairR .id))
          (.branch (.tail (.pairR (.pairL (.pairR .id))))
            (.const [false, false]) (.const [false, false])
            (.branch (.comp (.pairL .id) allTrueProg)
              (.const [false, false]) (.const [false, false])
              (.comp (mkPairProg (.pairL .id)
                  (.sim (.pairL (.pairL (.pairR .id))) (.cons true (.pairL .id))
                    (.append (.comp (.cons true (.pairL .id)) (powUnaryProg k)) (.const (natToUnary k)))))
                (ly90DiagDispatchProg codeP codeBrute))))
          (.const [false, false]) (.const [false, false])) st =
        some (if res.1 % 3 = 2 ∧ res.2 = 0 ∧ cur = natToUnary cur.length then
            match evalWordProg ((cur.length + 1) ^ k + k) (decodeProg (res.1 / 3)) (true :: cur) with
            | none => [false, false]
            | some (y, _) =>
                match y with
                | [] => [false, false]
                | false :: w' =>
                    if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then [false, L w']
                    else [false, false]
                | true :: w' =>
                    if w'.length < cur.length then true :: w' else [false, false]
          else [false, false], tb) := by
    cases hrem_c : res.2 with
    | succ r' =>
        have hfalse : ¬ (res.1 % 3 = 2 ∧ r' + 1 = 0 ∧ cur = natToUnary cur.length) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hfalse)]
        rw [hrem_c] at hrem
        have hrem1 : evalWordProg (st.length + info.length + 3) (.pairR (.pairR .id)) st =
            some (true :: natToUnary r', st.length + info.length + 3) := by
          simpa only [natToUnary, List.replicate_succ] using hrem
        have hsm : (st.length + info.length + 3) + 4 ≤ 100 * (cur.length + 1) ^ (2 * k + 4) := by
          have : st.length + info.length + 7 ≤ 100 * (cur.length + 1) ^ 2 := by
            nlinarith only [hst_len, hinfo_len]
          exact le_trans this (Nat.mul_le_mul_left 100 h2_p)
        have h950 : 100 * (cur.length + 1) ^ (2 * k + 4) ≤
            (Cp * 2 ^ (k + 2) + Cd + 20 * k + 950) * (cur.length + 1) ^ (2 * k + 4) :=
          Nat.mul_le_mul_right _ (by omega)
        refine ⟨(st.length + info.length + 3) + 3 + 1, by omega, ?_⟩
        apply evalWordProg_branch_true hrem1 hcf; omega
    | zero =>
        rw [hrem_c] at hrem
        have hrem0 : evalWordProg (st.length + info.length + 3) (.pairR (.pairR .id)) st =
            some ([], st.length + info.length + 3) := by
          simpa only [natToUnary, List.replicate_zero] using hrem
        have hdm : evalWordProg (st.length + info.length + 3) (.pairL (.pairR .id)) st =
            some (inner, st.length + info.length + 3) := by
          have h := evalWordProg_pairL (F := st.length + info.length + 3) hpR (by omega)
          rw [show st.length + 2 + info.length + 1 = st.length + info.length + 3 by omega] at h
          simpa only [info, pairLeft_encPair] using h
        have hrm : evalWordProg (st.length + info.length + inner.length + 4)
            (.pairR (.pairL (.pairR .id))) st =
            some (natToUnary (res.1 % 3), st.length + info.length + inner.length + 4) := by
          have h := evalWordProg_pairR (F := st.length + info.length + inner.length + 4) hdm (by omega)
          rw [show st.length + info.length + 3 + inner.length + 1 =
            st.length + info.length + inner.length + 4 by omega] at h
          simpa only [inner, pairRight_encPair] using h
        have htrm : evalWordProg (st.length + info.length + inner.length + 5)
            (.tail (.pairR (.pairL (.pairR .id)))) st =
            some ((natToUnary (res.1 % 3)).tail, st.length + info.length + inner.length + 5) :=
          evalWordProg_tail hrm (by omega)
        have hsm_all : 2 * (st.length + info.length + inner.length + 5) + 20 * cur.length + 50 ≤
            200 * (cur.length + 1) ^ (2 * k + 4) := by
          have : 2 * (st.length + info.length + inner.length + 5) + 20 * cur.length + 50 ≤
              200 * (cur.length + 1) ^ 2 := by nlinarith only [hst_len, hinfo_len, hinner_len]
          exact le_trans this (Nat.mul_le_mul_left 200 h2_p)
        have hmod : res.1 % 3 = 0 ∨ res.1 % 3 = 1 ∨ res.1 % 3 = 2 := by omega
        rcases hmod with h0 | h1m | h2m
        · have hfalse : ¬ (res.1 % 3 = 2 ∧ 0 = 0 ∧ cur = natToUnary cur.length) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hfalse)]
          rw [h0] at htrm
          have htrm0 : evalWordProg (st.length + info.length + inner.length + 5)
              (.tail (.pairR (.pairL (.pairR .id)))) st =
              some ([], st.length + info.length + inner.length + 5) := by
            simpa only [natToUnary, List.replicate_zero, List.tail_nil] using htrm
          have h950 : 200 * (cur.length + 1) ^ (2 * k + 4) ≤
              (Cp * 2 ^ (k + 2) + Cd + 20 * k + 950) * (cur.length + 1) ^ (2 * k + 4) :=
            Nat.mul_le_mul_right _ (by omega)
          have hbr1 : evalWordProg (Fbody - (st.length + info.length + 3) - 1)
              (.branch (.tail (.pairR (.pairL (.pairR .id))))
                (.const [false, false]) (.const [false, false])
                (.branch (.comp (.pairL .id) allTrueProg)
                  (.const [false, false]) (.const [false, false])
                  (.comp (mkPairProg (.pairL .id)
                      (.sim (.pairL (.pairL (.pairR .id))) (.cons true (.pairL .id))
                        (.append (.comp (.cons true (.pairL .id)) (powUnaryProg k)) (.const (natToUnary k)))))
                    (ly90DiagDispatchProg codeP codeBrute)))) st =
              some ([false, false], (st.length + info.length + inner.length + 5) + 3 + 1) := by
            apply evalWordProg_branch_nil htrm0 hcf; omega
          refine ⟨(st.length + info.length + 3) +
              ((st.length + info.length + inner.length + 5) + 3 + 1) + 1, by omega, ?_⟩
          apply evalWordProg_branch_nil hrem0 hbr1; omega
        · have hfalse : ¬ (res.1 % 3 = 2 ∧ 0 = 0 ∧ cur = natToUnary cur.length) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hfalse)]
          rw [h1m] at htrm
          have htrm0 : evalWordProg (st.length + info.length + inner.length + 5)
              (.tail (.pairR (.pairL (.pairR .id)))) st =
              some ([], st.length + info.length + inner.length + 5) := by
            simpa only [natToUnary, List.replicate_one, List.tail_cons] using htrm
          have h950 : 200 * (cur.length + 1) ^ (2 * k + 4) ≤
              (Cp * 2 ^ (k + 2) + Cd + 20 * k + 950) * (cur.length + 1) ^ (2 * k + 4) :=
            Nat.mul_le_mul_right _ (by omega)
          have hbr1 : evalWordProg (Fbody - (st.length + info.length + 3) - 1)
              (.branch (.tail (.pairR (.pairL (.pairR .id))))
                (.const [false, false]) (.const [false, false])
                (.branch (.comp (.pairL .id) allTrueProg)
                  (.const [false, false]) (.const [false, false])
                  (.comp (mkPairProg (.pairL .id)
                      (.sim (.pairL (.pairL (.pairR .id))) (.cons true (.pairL .id))
                        (.append (.comp (.cons true (.pairL .id)) (powUnaryProg k)) (.const (natToUnary k)))))
                    (ly90DiagDispatchProg codeP codeBrute)))) st =
              some ([false, false], (st.length + info.length + inner.length + 5) + 3 + 1) := by
            apply evalWordProg_branch_nil htrm0 hcf; omega
          refine ⟨(st.length + info.length + 3) +
              ((st.length + info.length + inner.length + 5) + 3 + 1) + 1, by omega, ?_⟩
          apply evalWordProg_branch_nil hrem0 hbr1; omega
        · rw [h2m] at htrm
          have htrm1 : evalWordProg (st.length + info.length + inner.length + 5)
              (.tail (.pairR (.pairL (.pairR .id)))) st =
              some ([true], st.length + info.length + inner.length + 5) := by
            simpa only [natToUnary, List.replicate_succ, List.replicate_zero, List.tail_cons] using htrm
          obtain ⟨ta, hta, ha⟩ := evalWordProg_allTrueProg cur (F := 10 * cur.length + 16) (by omega)
          have hca : evalWordProg ((st.length + 2) + (10 * cur.length + 16))
              (.comp (.pairL .id) allTrueProg) st =
              some ([decide (cur = natToUnary cur.length)], (st.length + 2) + ta) :=
            evalWordProg_comp hpL ha (by omega)
          by_cases hall : cur = natToUnary cur.length
          · rw [decide_eq_true hall] at hca
            have hdp : res.1 % 3 = 2 ∧ 0 = 0 ∧ cur = natToUnary cur.length := ⟨h2m, rfl, hall⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true hdp)]
            set e := res.1 / 3
            have hs_eq : res.1 = 3 * e + 2 := by omega
            have hlen_eq : cur.length = phaseStart spec hL_notP k (3 * e + 2) := by
              have h1 : phaseStart spec hL_notP k res.1 ≤ cur.length := hspec.1
              have h2 : res.2 = cur.length - phaseStart spec hL_notP k res.1 := hspec.2.2
              rw [hrem_c] at h2; rw [← hs_eq]; omega
            have hcur_st : cur.length ≤ st.length := by simp only [st, encPair_length]; omega
            have hinfo_st : info.length ≤ st.length := by simp only [st, encPair_length]; omega
            have hinner_st : inner.length ≤ st.length := by
              simp only [st, info, encPair_length]; omega
            have he_ev : evalWordProg (st.length + info.length + inner.length + 4)
                (.pairL (.pairL (.pairR .id))) st =
                some (natToUnary e, st.length + info.length + inner.length + 4) := by
              have h := evalWordProg_pairL (F := st.length + info.length + inner.length + 4) hdm (by omega)
              rw [show st.length + info.length + 3 + inner.length + 1 =
                st.length + info.length + inner.length + 4 by omega] at h
              simpa only [inner, pairLeft_encPair] using h
            have hcur1 : evalWordProg (st.length + 3) (.cons true (.pairL .id)) st =
                some (true :: cur, st.length + 3) :=
              evalWordProg_cons true hpL (by omega)
            have hcur1_u : true :: cur = natToUnary (cur.length + 1) := by
              conv_lhs => rw [hall]
              rfl
            obtain ⟨tpw, htpw, hpw⟩ := hCp (cur.length + 1)
              (Cp * (cur.length + 2) ^ (k + 2)) (le_refl _)
            have htpw' : tpw ≤ Cp * (cur.length + 2) ^ (k + 2) := htpw
            have hcpw : evalWordProg ((st.length + 3) + Cp * (cur.length + 2) ^ (k + 2))
                (.comp (.cons true (.pairL .id)) (powUnaryProg k)) st =
                some (natToUnary ((cur.length + 1) ^ k), (st.length + 3) + tpw) := by
              rw [← hcur1_u] at hpw
              exact evalWordProg_comp hcur1 hpw (by omega)
            have hck : evalWordProg (k + 1) (.const (natToUnary k)) st =
                some (natToUnary k, k + 1) := by
              simpa only [natToUnary_length] using evalWordProg_const (F := k + 1) (natToUnary k) st (by simp)
            set Fbud := ((st.length + 3) + Cp * (cur.length + 2) ^ (k + 2)) + (k + 1) +
              (cur.length + 1) ^ k + k + 1
            have hbud : evalWordProg Fbud
                (.append (.comp (.cons true (.pairL .id)) (powUnaryProg k)) (.const (natToUnary k))) st =
                some (natToUnary ((cur.length + 1) ^ k + k),
                  ((st.length + 3) + tpw) + (k + 1) + (cur.length + 1) ^ k + k + 1) := by
              have h := evalWordProg_append (F := Fbud) hcpw hck
                (by simp only [natToUnary_length, Fbud]; omega)
              have hrep : natToUnary ((cur.length + 1) ^ k) ++ natToUnary k =
                  natToUnary ((cur.length + 1) ^ k + k) := (List.replicate_add _ _ true).symm
              simpa only [natToUnary_length, hrep] using h
            have hpow2k : (cur.length + 2) ^ (k + 2) ≤ 2 ^ (k + 2) * (cur.length + 1) ^ (k + 2) := by
              calc (cur.length + 2) ^ (k + 2) ≤ (2 * (cur.length + 1)) ^ (k + 2) :=
                    Nat.pow_le_pow_left (by omega) _
                _ = 2 ^ (k + 2) * (cur.length + 1) ^ (k + 2) := Nat.mul_pow _ _ _
            have hFbud_le : Fbud ≤ Cp * 2 ^ (k + 2) * (cur.length + 1) ^ (2 * k + 4) +
                (2 * k + 50) * (cur.length + 1) ^ (2 * k + 4) := by
              have h1 : Cp * (cur.length + 2) ^ (k + 2) ≤
                  Cp * 2 ^ (k + 2) * (cur.length + 1) ^ (2 * k + 4) := by
                calc Cp * (cur.length + 2) ^ (k + 2)
                    ≤ Cp * (2 ^ (k + 2) * (cur.length + 1) ^ (k + 2)) := Nat.mul_le_mul_left _ hpow2k
                  _ = Cp * 2 ^ (k + 2) * (cur.length + 1) ^ (k + 2) := by ring
                  _ ≤ Cp * 2 ^ (k + 2) * (cur.length + 1) ^ (2 * k + 4) := Nat.mul_le_mul_left _ hk2_p
              have h2 : (cur.length + 1) ^ k ≤ (cur.length + 1) ^ (2 * k + 4) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              have h3 : st.length + 5 ≤ 40 * (cur.length + 1) ^ (2 * k + 4) := by
                have : st.length + 5 ≤ 40 * (cur.length + 1) ^ 2 := by nlinarith only [hst_len]
                exact le_trans this (Nat.mul_le_mul_left 40 h2_p)
              have h4 : 2 * k ≤ 2 * k * (cur.length + 1) ^ (2 * k + 4) :=
                Nat.le_mul_of_pos_right _ (by omega)
              have h5 : (cur.length + 1) ^ k + 2 ≤ 10 * (cur.length + 1) ^ (2 * k + 4) := by
                nlinarith only [h1p, h2]
              dsimp only [Fbud]
              have hsplit : (2 * k + 50) * (cur.length + 1) ^ (2 * k + 4) =
                  2 * k * (cur.length + 1) ^ (2 * k + 4) + 40 * (cur.length + 1) ^ (2 * k + 4) +
                  10 * (cur.length + 1) ^ (2 * k + 4) := by ring
              omega
            have hbud_s : ((st.length + 3) + tpw) + (k + 1) + (cur.length + 1) ^ k + k + 1 ≤ Fbud :=
              evalWordProg_steps_le hbud
            have hsim_run : ∃ simRes tsim,
                ((simRes = [false] ∧
                    evalWordProg ((cur.length + 1) ^ k + k) (decodeProg e) (true :: cur) = none) ∨
                  ∃ ts y, ts ≤ (cur.length + 1) ^ k + k ∧
                    evalWordProg ((cur.length + 1) ^ k + k) (decodeProg e) (true :: cur) = some (y, ts) ∧
                    simRes = true :: encPair (unary ts) y) ∧
                simRes.length ≤ 4 * (cur.length + 1) ^ k + 4 * k + 2 * cur.length + 10 ∧
                tsim ≤ Fbud + 4 * (cur.length + 1) ^ k + 4 * k + 5 * st.length + 50 ∧
                evalWordProg (Fbud + 4 * (cur.length + 1) ^ k + 4 * k + 5 * st.length + 50)
                  (.sim (.pairL (.pairL (.pairR .id))) (.cons true (.pairL .id))
                    (.append (.comp (.cons true (.pairL .id)) (powUnaryProg k)) (.const (natToUnary k)))) st =
                  some (simRes, tsim) := by
              cases hs_ev : evalWordProg ((cur.length + 1) ^ k + k) (decodeProg e) (true :: cur) with
              | none =>
                  have h1 := evalWordProg_sim_none
                    (F := Fbud + 4 * (cur.length + 1) ^ k + 4 * k + 5 * st.length + 50)
                    he_ev hcur1 hbud (by simpa only [natToUnary_length] using hs_ev)
                    (by simp only [natToUnary_length]; omega)
                  exact ⟨[false], _, Or.inl ⟨rfl, rfl⟩, by simp, evalWordProg_steps_le h1, h1⟩
              | some r =>
                  rcases r with ⟨y, ts⟩
                  have hts_le : ts ≤ (cur.length + 1) ^ k + k := evalWordProg_steps_le hs_ev
                  have hy_len := evalWordProg_output_len_le hs_ev
                  simp only [List.length_cons] at hy_len
                  have h1 := evalWordProg_sim_some
                    (F := Fbud + 4 * (cur.length + 1) ^ k + 4 * k + 5 * st.length + 50)
                    he_ev hcur1 hbud (by simpa only [natToUnary_length] using hs_ev)
                    (by simp only [natToUnary_length]; omega)
                  refine ⟨true :: encPair (unary ts) y, _, Or.inr ⟨ts, y, hts_le, rfl, rfl⟩,
                    ?_, evalWordProg_steps_le h1, h1⟩
                  simp only [List.length_cons, encPair_length, unary_length]; omega
            obtain ⟨simRes, tsim, hsim_spec, hsim_len, htsim_le, hsim_ev⟩ := hsim_run
            set Fsim := Fbud + 4 * (cur.length + 1) ^ k + 4 * k + 5 * st.length + 50
            set Fm2 := 2 * (st.length + 2) + Fsim + 5 * cur.length + simRes.length + 5
            obtain ⟨sm2, hsm2, hmk2⟩ := evalWordProg_mkPairProg hpL hsim_ev (F := Fm2) (le_refl _)
            have hsm2_le : sm2 ≤ Fm2 := evalWordProg_steps_le hmk2
            have hsim_spec' : simRes = [false] ∨ ∃ ts y,
                ts ≤ (phaseStart spec hL_notP k (3 * e + 2) + 1) ^ k + k ∧
                evalWordProg ((phaseStart spec hL_notP k (3 * e + 2) + 1) ^ k + k)
                  (decodeProg e) (true :: natToUnary (phaseStart spec hL_notP k (3 * e + 2))) =
                  some (y, ts) ∧ simRes = true :: encPair (unary ts) y := by
              rw [← hlen_eq, ← hall]
              exact hsim_spec.imp (fun h => h.1) id
            obtain ⟨td, htd, hdisp⟩ := hCd e simRes (Cd * (cur.length + 1) ^ (2 * k + 2))
              hsim_spec' (by rw [← hlen_eq])
            rw [← hlen_eq] at htd
            rw [← hlen_eq, ← hall] at hdisp
            have hcomp2 := evalWordProg_comp (F := Fm2 + Cd * (cur.length + 1) ^ (2 * k + 2))
              hmk2 hdisp (by omega)
            have hFm2_le : Fm2 ≤ Cp * 2 ^ (k + 2) * (cur.length + 1) ^ (2 * k + 4) +
                (15 * k + 400) * (cur.length + 1) ^ (2 * k + 4) := by
              have hpk : (cur.length + 1) ^ k ≤ (cur.length + 1) ^ (2 * k + 4) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              have hst_b : 7 * st.length + 7 * cur.length + 70 ≤ 300 * (cur.length + 1) ^ (2 * k + 4) := by
                have : 7 * st.length + 7 * cur.length + 70 ≤ 300 * (cur.length + 1) ^ 2 := by
                  nlinarith only [hst_len]
                exact le_trans this (Nat.mul_le_mul_left 300 h2_p)
              have hk_b : 8 * k ≤ 8 * k * (cur.length + 1) ^ (2 * k + 4) :=
                Nat.le_mul_of_pos_right _ (by omega)
              have hpk_50 : 8 * (cur.length + 1) ^ k + 10 ≤ 50 * (cur.length + 1) ^ (2 * k + 4) := by
                nlinarith only [h1p, hpk]
              have hsplit : (15 * k + 400) * (cur.length + 1) ^ (2 * k + 4) =
                  (2 * k + 50) * (cur.length + 1) ^ (2 * k + 4) +
                  8 * k * (cur.length + 1) ^ (2 * k + 4) +
                  5 * k * (cur.length + 1) ^ (2 * k + 4) +
                  300 * (cur.length + 1) ^ (2 * k + 4) +
                  50 * (cur.length + 1) ^ (2 * k + 4) := by ring
              dsimp only [Fm2, Fsim]; omega
            have hCd_p : Cd * (cur.length + 1) ^ (2 * k + 2) ≤ Cd * (cur.length + 1) ^ (2 * k + 4) :=
              Nat.mul_le_mul_left Cd h2k2_p
            set outWord : Word :=
              match evalWordProg ((cur.length + 1) ^ k + k) (decodeProg e) (true :: cur) with
              | none => [false, false]
              | some (y, _) =>
                  match y with
                  | [] => [false, false]
                  | false :: w' =>
                      if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then [false, L w']
                      else [false, false]
                  | true :: w' =>
                      if w'.length < cur.length then true :: w' else [false, false]
            have hmatch_eq : ly90DiagDispatchOut spec hL_notP k cur.length simRes = outWord := by
              dsimp only [outWord]
              rcases hsim_spec with ⟨rfl, hnone⟩ | ⟨ts, y, _, hy, rfl⟩
              · rw [hnone]; rfl
              · rw [hy]; simp only [ly90DiagDispatchOut, pairRight_encPair]
            have htotal_ok : (st.length + info.length + 3) +
                ((st.length + info.length + inner.length + 5) +
                  (((st.length + 2) + (10 * cur.length + 16)) +
                    (Fm2 + Cd * (cur.length + 1) ^ (2 * k + 2)) + 1) + 1) + 1 ≤
                (Cp * 2 ^ (k + 2) + Cd + 20 * k + 950) * (cur.length + 1) ^ (2 * k + 4) := by
              have hsplit : (Cp * 2 ^ (k + 2) + Cd + 20 * k + 950) * (cur.length + 1) ^ (2 * k + 4) =
                  Cp * 2 ^ (k + 2) * (cur.length + 1) ^ (2 * k + 4) +
                  Cd * (cur.length + 1) ^ (2 * k + 4) +
                  (15 * k + 400) * (cur.length + 1) ^ (2 * k + 4) +
                  5 * k * (cur.length + 1) ^ (2 * k + 4) +
                  550 * (cur.length + 1) ^ (2 * k + 4) := by ring
              have hst_small : 3 * st.length + 2 * info.length + inner.length + 10 * cur.length + 30 ≤
                  550 * (cur.length + 1) ^ (2 * k + 4) := by
                have : 3 * st.length + 2 * info.length + inner.length + 10 * cur.length + 30 ≤
                    550 * (cur.length + 1) ^ 2 := by nlinarith only [hst_len, hinfo_len, hinner_len]
                exact le_trans this (Nat.mul_le_mul_left 550 h2_p)
              omega
            rw [hmatch_eq] at hcomp2
            have hbr2 : evalWordProg (Fbody - (st.length + info.length + 3) - 1 -
                (st.length + info.length + inner.length + 5) - 1)
                (.branch (.comp (.pairL .id) allTrueProg) (.const [false, false]) (.const [false, false])
                  (.comp (mkPairProg (.pairL .id)
                      (.sim (.pairL (.pairL (.pairR .id))) (.cons true (.pairL .id))
                        (.append (.comp (.cons true (.pairL .id)) (powUnaryProg k)) (.const (natToUnary k)))))
                    (ly90DiagDispatchProg codeP codeBrute))) st =
                some (outWord, ((st.length + 2) + ta) + (sm2 + td) + 1) := by
              apply evalWordProg_branch_true hca hcomp2; omega
            have hbr1 : evalWordProg (Fbody - (st.length + info.length + 3) - 1)
                (.branch (.tail (.pairR (.pairL (.pairR .id))))
                  (.const [false, false]) (.const [false, false])
                  (.branch (.comp (.pairL .id) allTrueProg) (.const [false, false]) (.const [false, false])
                    (.comp (mkPairProg (.pairL .id)
                        (.sim (.pairL (.pairL (.pairR .id))) (.cons true (.pairL .id))
                          (.append (.comp (.cons true (.pairL .id)) (powUnaryProg k)) (.const (natToUnary k)))))
                      (ly90DiagDispatchProg codeP codeBrute)))) st =
                some (outWord, (st.length + info.length + inner.length + 5) +
                  (((st.length + 2) + ta) + (sm2 + td) + 1) + 1) := by
              apply evalWordProg_branch_true htrm1 hbr2; omega
            refine ⟨(st.length + info.length + 3) + ((st.length + info.length + inner.length + 5) +
                (((st.length + 2) + ta) + (sm2 + td) + 1) + 1) + 1, by omega, ?_⟩
            apply evalWordProg_branch_nil hrem0 hbr1; omega
          · rw [decide_eq_false hall] at hca
            have hfalse : ¬ (res.1 % 3 = 2 ∧ 0 = 0 ∧ cur = natToUnary cur.length) := by tauto
            rw [ite_eq_right_of_eq_false _ _ (eq_false hfalse)]
            have h950 : 200 * (cur.length + 1) ^ (2 * k + 4) ≤
                (Cp * 2 ^ (k + 2) + Cd + 20 * k + 950) * (cur.length + 1) ^ (2 * k + 4) :=
              Nat.mul_le_mul_right _ (by omega)
            have hbr2 : evalWordProg (Fbody - (st.length + info.length + 3) - 1 -
                (st.length + info.length + inner.length + 5) - 1)
                (.branch (.comp (.pairL .id) allTrueProg) (.const [false, false]) (.const [false, false])
                  (.comp (mkPairProg (.pairL .id)
                      (.sim (.pairL (.pairL (.pairR .id))) (.cons true (.pairL .id))
                        (.append (.comp (.cons true (.pairL .id)) (powUnaryProg k)) (.const (natToUnary k)))))
                    (ly90DiagDispatchProg codeP codeBrute))) st =
                some ([false, false], ((st.length + 2) + ta) + 3 + 1) := by
              apply evalWordProg_branch_false hca hcf; omega
            have hbr1 : evalWordProg (Fbody - (st.length + info.length + 3) - 1)
                (.branch (.tail (.pairR (.pairL (.pairR .id))))
                  (.const [false, false]) (.const [false, false])
                  (.branch (.comp (.pairL .id) allTrueProg) (.const [false, false]) (.const [false, false])
                    (.comp (mkPairProg (.pairL .id)
                        (.sim (.pairL (.pairL (.pairR .id))) (.cons true (.pairL .id))
                          (.append (.comp (.cons true (.pairL .id)) (powUnaryProg k)) (.const (natToUnary k)))))
                      (ly90DiagDispatchProg codeP codeBrute)))) st =
                some ([false, false], (st.length + info.length + inner.length + 5) +
                  (((st.length + 2) + ta) + 3 + 1) + 1) := by
              apply evalWordProg_branch_true htrm1 hbr2; omega
            refine ⟨(st.length + info.length + 3) + ((st.length + info.length + inner.length + 5) +
                (((st.length + 2) + ta) + 3 + 1) + 1) + 1, by omega, ?_⟩
            apply evalWordProg_branch_nil hrem0 hbr1; omega
  obtain ⟨tb, htb, hb⟩ := hbody
  refine ⟨spre + tb, by
    have h1 : (Cp * 2 ^ (k + 2) + Cd + 20 * k + 950) * (cur.length + 1) ^ (2 * k + 4) =
        Cp * 2 ^ (k + 2) * (cur.length + 1) ^ (2 * k + 4) +
        Cd * (cur.length + 1) ^ (2 * k + 4) +
        (20 * k + 950) * (cur.length + 1) ^ (2 * k + 4) := by ring
    omega, ?_⟩
  rw [ly90DiagStepProg]
  apply evalWordProg_comp hpre hb; dsimp only [Fbody]; omega

private theorem evalWordProg_ly90DiagEvalProg {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) (k codeP codeBrute : Nat) (hk : 1 ≤ k)
    (hcodeP : decodeProg codeP = ly90PhaseProg spec.v spec.cw spec.kw k)
    (hcodeB : decodeProg codeBrute = bruteDecideProg spec.v spec.cw spec.kw) :
    ∃ C : Nat, 1 ≤ C ∧ ∀ (x : Word) (F : Nat), C * (x.length + 1) ^ (2 * k + 5) ≤ F →
      ∃ t, t ≤ C * (x.length + 1) ^ (2 * k + 5) ∧
        evalWordProg F (ly90DiagEvalProg codeP codeBrute k) x =
          some ([ly90DiagEval spec hL_notP k x], t) := by
  obtain ⟨Cs, hCs1, hstep⟩ := evalWordProg_ly90DiagStep spec hL_notP k codeP codeBrute hk hcodeP hcodeB
  refine ⟨Cs + 20, by omega, fun x F hF => ?_⟩
  have hloop : ∀ (n : Nat) (cur : Word) (M : Nat),
      cur.length ≤ n → (n + 1) * (Cs * (n + 1) ^ (2 * k + 4) + 4) + 4 ≤ M →
      ∃ t, t ≤ (n + 1) * (Cs * (n + 1) ^ (2 * k + 4) + 4) + 4 ∧
        evalWordProg M (.iter (ly90DiagStepProg codeP codeBrute k)) (true :: cur) =
          some ([false, ly90DiagEval spec hL_notP k cur], t) := by
    intro n
    induction n with
    | zero =>
        intro cur M hlen hM
        have hcur_step : Cs * (cur.length + 1) ^ (2 * k + 4) ≤ M - 1 := by
          have h1 : (cur.length + 1) ^ (2 * k + 4) ≤ (0 + 1) ^ (2 * k + 4) :=
            Nat.pow_le_pow_left (by omega) _
          have h2 : Cs * (cur.length + 1) ^ (2 * k + 4) ≤ Cs * (0 + 1) ^ (2 * k + 4) :=
            Nat.mul_le_mul_left Cs h1
          have h3 : (0 + 1) * (Cs * (0 + 1) ^ (2 * k + 4) + 4) = Cs * (0 + 1) ^ (2 * k + 4) + 4 :=
            Nat.one_mul _
          omega
        obtain ⟨t1, ht1, h1⟩ := hstep cur (M - 1) hcur_step
        have h1_le : t1 ≤ Cs * (0 + 1) ^ (2 * k + 4) :=
          le_trans ht1 (Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left (by omega) _))
        have hcur_eq : (let ph := phaseOf spec hL_notP k cur.length
            if ph.1 % 3 = 2 ∧ ph.2 = 0 ∧ cur = natToUnary cur.length then
              match evalWordProg ((cur.length + 1) ^ k + k) (decodeProg (ph.1 / 3)) (true :: cur) with
              | none => [false, false]
              | some (y, _) =>
                  match y with
                  | [] => [false, false]
                  | false :: w' =>
                      if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then [false, L w']
                      else [false, false]
                  | true :: w' =>
                      if w'.length < cur.length then true :: w' else [false, false]
            else [false, false]) = [false, ly90DiagEval spec hL_notP k cur] := by
          rw [ly90DiagEval]
          dsimp only
          split_ifs with hdp
          · cases evalWordProg ((cur.length + 1) ^ k + k)
              (decodeProg ((phaseOf spec hL_notP k cur.length).1 / 3)) (true :: cur) with
            | none => rfl
            | some r =>
                rcases r with ⟨y, s_r⟩
                cases y with
                | nil => rfl
                | cons b w' =>
                    cases b with
                    | false => dsimp only; split_ifs <;> rfl
                    | true =>
                        dsimp only
                        have hnot : ¬ w'.length < cur.length := by omega
                        simp only [hnot, ↓reduceIte]
          · rfl
        rw [hcur_eq] at h1
        have h2 := evalWordProg_iter_false (ly90DiagStepProg codeP codeBrute k)
          [ly90DiagEval spec hL_notP k cur] (F := M - 1 - t1) (by
            have : (0 + 1) * (Cs * (0 + 1) ^ (2 * k + 4) + 4) = Cs * (0 + 1) ^ (2 * k + 4) + 4 :=
              Nat.one_mul _
            omega)
        refine ⟨1 + t1 + 1, by
          have : (0 + 1) * (Cs * (0 + 1) ^ (2 * k + 4) + 4) = Cs * (0 + 1) ^ (2 * k + 4) + 4 :=
            Nat.one_mul _
          omega, ?_⟩
        apply evalWordProg_iter_true h1 h2
        have : (0 + 1) * (Cs * (0 + 1) ^ (2 * k + 4) + 4) = Cs * (0 + 1) ^ (2 * k + 4) + 4 :=
          Nat.one_mul _
        omega
    | succ n' ih =>
        intro cur M hlen hM
        set B := Cs * (n' + 1 + 1) ^ (2 * k + 4) + 4
        have hB_prev : Cs * (n' + 1) ^ (2 * k + 4) + 4 ≤ B := by
          dsimp only [B]
          exact Nat.add_le_add_right (Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left (by omega) _)) 4
        have hmul : (n' + 1 + 1) * B = (n' + 1) * B + B := by ring
        have hcur_pow : Cs * (cur.length + 1) ^ (2 * k + 4) ≤ Cs * (n' + 1 + 1) ^ (2 * k + 4) :=
          Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left (by omega) _)
        have hgeB : B ≤ (n' + 1 + 1) * B := Nat.le_mul_of_pos_left B (by omega)
        have hcur_step : Cs * (cur.length + 1) ^ (2 * k + 4) ≤ M - 1 := by
          have : Cs * (n' + 1 + 1) ^ (2 * k + 4) + 4 = B := rfl
          omega
        obtain ⟨t1, ht1, h1⟩ := hstep cur (M - 1) hcur_step
        have ht1B : 1 + t1 + 1 ≤ B := by
          have : Cs * (n' + 1 + 1) ^ (2 * k + 4) + 4 = B := rfl
          omega
        have hdone : ∀ b : Bool,
            evalWordProg (M - 1) (ly90DiagStepProg codeP codeBrute k) (true :: cur) = some ([false, b], t1) →
            b = ly90DiagEval spec hL_notP k cur →
            ∃ t, t ≤ (n' + 1 + 1) * B + 4 ∧
              evalWordProg M (.iter (ly90DiagStepProg codeP codeBrute k)) (true :: cur) =
                some ([false, ly90DiagEval spec hL_notP k cur], t) := by
          intro b h1b hb_eq
          rw [hb_eq] at h1b
          have h2 := evalWordProg_iter_false (ly90DiagStepProg codeP codeBrute k)
            [ly90DiagEval spec hL_notP k cur] (F := M - 1 - t1) (by omega)
          refine ⟨1 + t1 + 1, by omega, ?_⟩
          apply evalWordProg_iter_true h1b h2; omega
        dsimp only at h1
        by_cases hdp : (phaseOf spec hL_notP k cur.length).1 % 3 = 2 ∧
            (phaseOf spec hL_notP k cur.length).2 = 0 ∧ cur = natToUnary cur.length
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hdp)] at h1
          cases hsim : evalWordProg ((cur.length + 1) ^ k + k)
              (decodeProg ((phaseOf spec hL_notP k cur.length).1 / 3)) (true :: cur) with
          | none =>
              rw [hsim] at h1
              exact hdone false h1 (by
                rw [ly90DiagEval]
                rw [ite_eq_left_of_eq_true _ _ (eq_true hdp), hsim])
          | some r =>
              rcases r with ⟨y, s_r⟩
              rw [hsim] at h1; dsimp only at h1
              cases hy : y with
              | nil =>
                  rw [hy] at h1
                  exact hdone false h1 (by
                    rw [ly90DiagEval]
                    rw [ite_eq_left_of_eq_true _ _ (eq_true hdp), hsim, hy])
              | cons b w' =>
                  rw [hy] at h1
                  cases b with
                  | false =>
                      dsimp only at h1
                      exact hdone (if (phaseOf spec hL_notP k w'.length).1 % 3 = 0 then L w' else false)
                        (by split_ifs at h1 ⊢ <;> exact h1)
                        (by
                          rw [ly90DiagEval]
                          rw [ite_eq_left_of_eq_true _ _ (eq_true hdp), hsim, hy])
                  | true =>
                      dsimp only at h1
                      by_cases hwlt : w'.length < cur.length
                      · rw [ite_eq_left_of_eq_true _ _ (eq_true hwlt)] at h1
                        have hM' : (n' + 1) * (Cs * (n' + 1) ^ (2 * k + 4) + 4) + 4 ≤ M - 1 - t1 := by
                          have hle : (n' + 1) * (Cs * (n' + 1) ^ (2 * k + 4) + 4) ≤ (n' + 1) * B :=
                            Nat.mul_le_mul_left _ hB_prev
                          rw [hmul] at hM; omega
                        obtain ⟨t2, ht2, h2⟩ := ih w' (M - 1 - t1) (by omega) hM'
                        have hval : ly90DiagEval spec hL_notP k w' = ly90DiagEval spec hL_notP k cur := by
                          conv_rhs => rw [ly90DiagEval]
                          rw [ite_eq_left_of_eq_true _ _ (eq_true hdp), hsim, hy]
                          simp only [hwlt, ↓reduceIte]
                        rw [hval] at h2
                        have hle2 : (n' + 1) * (Cs * (n' + 1) ^ (2 * k + 4) + 4) ≤ (n' + 1) * B :=
                          Nat.mul_le_mul_left _ hB_prev
                        refine ⟨1 + t1 + t2, by rw [hmul]; omega, ?_⟩
                        apply evalWordProg_iter_true h1 h2; rw [hmul] at hM; omega
                      · rw [ite_eq_right_of_eq_false _ _ (eq_false hwlt)] at h1
                        exact hdone false h1 (by
                          rw [ly90DiagEval]
                          rw [ite_eq_left_of_eq_true _ _ (eq_true hdp), hsim, hy]
                          simp only [hwlt, ↓reduceIte])
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hdp)] at h1
          exact hdone false h1 (by
            rw [ly90DiagEval]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hdp)])
  have hc := evalWordProg_cons (F := 2) true (evalWordProg_id (F := 1) x (le_refl 1)) (by omega)
  have hB_tot : (x.length + 1) * (Cs * (x.length + 1) ^ (2 * k + 4) + 4) + 4 + 4 ≤
      (Cs + 20) * (x.length + 1) ^ (2 * k + 5) := by
    have hpow : (x.length + 1) * (x.length + 1) ^ (2 * k + 4) = (x.length + 1) ^ (2 * k + 5) := by
      conv_rhs => rw [Nat.pow_succ']
    have hlin : 4 * (x.length + 1) + 8 ≤ 20 * (x.length + 1) ^ (2 * k + 5) := by
      have : x.length + 1 ≤ (x.length + 1) ^ (2 * k + 5) :=
        Nat.le_self_pow (by omega : 2 * k + 5 ≠ 0) _
      nlinarith
    have h1 : (x.length + 1) * (Cs * (x.length + 1) ^ (2 * k + 4) + 4) =
        Cs * (x.length + 1) ^ (2 * k + 5) + 4 * (x.length + 1) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (x.length + 1) Cs, Nat.mul_assoc, hpow,
        Nat.mul_comm (x.length + 1) 4]
    have h2 : (Cs + 20) * (x.length + 1) ^ (2 * k + 5) =
        Cs * (x.length + 1) ^ (2 * k + 5) + 20 * (x.length + 1) ^ (2 * k + 5) := by ring
    rw [h1]; omega
  obtain ⟨tl, htl, hl⟩ := hloop x.length x (F - 3) (le_refl _) (by omega)
  have htail := evalWordProg_tail (F := F - 2) hl (by omega)
  simp only [List.tail_cons] at htail
  refine ⟨2 + (tl + 1), by omega, ?_⟩
  rw [ly90DiagEvalProg]
  apply evalWordProg_comp hc htail; omega

/-- Verifier `WordProg` for `ly90LangB`: takes `encPair z w` and runs `spec.v` on EVEN
`false :: x` inputs or `ly90DiagEvalProg` on `true :: x` inputs. -/
def ly90VerifBProg (v : WordProg) (codeP codeBrute k : Nat) : WordProg :=
  .branch (.pairL .id)
    (.const [false])
    (.branch (.comp (.tail (.pairL .id)) (isEvenPhaseProg codeP))
      (.const [false])
      (.const [false])
      (.comp (mkPairProg (.tail (.pairL .id)) (.pairR .id)) v))
    (.comp (.tail (.pairL .id)) (ly90DiagEvalProg codeP codeBrute k))

/-- Verifier `WordProg` for `ly90LangA`: agrees with `ly90VerifBProg` on `false :: x` and
complements `ly90DiagEvalProg` at diagonal points `true :: natToUnary n_e`. -/
def ly90VerifAProg (v : WordProg) (codeP codeBrute k : Nat) : WordProg :=
  .branch (.pairL .id)
    (.const [false])
    (.branch (.comp (.tail (.pairL .id)) (isEvenPhaseProg codeP))
      (.const [false])
      (.const [false])
      (.comp (mkPairProg (.tail (.pairL .id)) (.pairR .id)) v))
    (.branch (.comp (.tail (.pairL .id)) (isDiagPointProg codeP))
      (.const [false])
      (.const [false])
      (notBoolProg (.comp (.tail (.pairL .id)) (ly90DiagEvalProg codeP codeBrute k))))

/-- Both `ly90LangB` and `ly90LangA` belong to `InNP` (realized by total polynomial-time
`WordProg` verifiers with zero oracle gap). -/
theorem ly90_np_membership {L : Word → Bool} (spec : NPVerifSpec L)
    (hL_notP : ¬ InP L) {k : Nat} (hk : 1 ≤ k) :
    InNP (ly90LangB spec hL_notP k) ∧ InNP (ly90LangA spec hL_notP k) := by
  obtain ⟨codeP, hcodeP⟩ : ∃ codeP : Nat, decodeProg codeP = ly90PhaseProg spec.v spec.cw spec.kw k :=
    ⟨encodeProg _, decodeProg_encodeProg _⟩
  obtain ⟨codeBrute, hcodeB⟩ :
      ∃ codeBrute : Nat, decodeProg codeBrute = bruteDecideProg spec.v spec.cw spec.kw :=
    ⟨encodeProg _, decodeProg_encodeProg _⟩
  obtain ⟨Cd, hCd1, hCd⟩ := evalWordProg_ly90DiagEvalProg spec hL_notP k codeP codeBrute hk hcodeP hcodeB
  set D := max spec.kt (2 * k + 5) + 2
  set C := codeP + Cd + spec.ct + 1500
  have hcore : ∀ (z w : Word),
      let N := z.length + w.length + 1
      let F := C * N ^ D
      (∃ y s, evalWordProg F (ly90VerifBProg spec.v codeP codeBrute k) (encPair z w) = some (y, s) ∧
        (toBool y = true → ly90LangB spec hL_notP k z = true) ∧
        (match z with
          | [] => toBool y = false
          | false :: x =>
              (phaseOf spec hL_notP k x.length).1 % 3 = 0 →
                ∀ yv sv, evalWordProg (spec.ct * (x.length + w.length + 1) ^ spec.kt) spec.v
                  (encPair x w) = some (yv, sv) → toBool y = toBool yv
          | true :: x => toBool y = ly90DiagEval spec hL_notP k x)) ∧
      (∃ y s, evalWordProg F (ly90VerifAProg spec.v codeP codeBrute k) (encPair z w) = some (y, s) ∧
        (toBool y = true → ly90LangA spec hL_notP k z = true) ∧
        (match z with
          | [] => toBool y = false
          | false :: x =>
              (phaseOf spec hL_notP k x.length).1 % 3 = 0 →
                ∀ yv sv, evalWordProg (spec.ct * (x.length + w.length + 1) ^ spec.kt) spec.v
                  (encPair x w) = some (yv, sv) → toBool y = toBool yv
          | true :: x => toBool y = ly90LangA spec hL_notP k (true :: x))) := by
    intro z w N F
    set inp := encPair z w
    have hinp : inp.length = 2 * z.length + 1 + w.length := by simp [inp]
    have hN1 : 1 ≤ N := by dsimp only [N]; omega
    have hND : N ≤ N ^ D := Nat.le_self_pow (by dsimp only [D]; omega) N
    have hN2 : N ^ 2 ≤ N ^ D := Nat.pow_le_pow_right hN1 (by dsimp only [D]; omega)
    have hNkt : N ^ spec.kt ≤ N ^ D := Nat.pow_le_pow_right hN1 (by dsimp only [D]; omega)
    have hN2k5 : N ^ (2 * k + 5) ≤ N ^ D := Nat.pow_le_pow_right hN1 (by dsimp only [D]; omega)
    have hF_split : F = codeP * N ^ D + Cd * N ^ D + spec.ct * N ^ D + 1500 * N ^ D := by
      dsimp only [F, C]; ring
    have hpL : evalWordProg (inp.length + 2) (.pairL .id) inp = some (z, inp.length + 2) := by
      have h := evalWordProg_pairL (F := inp.length + 2) (evalWordProg_id (F := 1) inp (le_refl 1)) (by omega)
      rw [show 1 + inp.length + 1 = inp.length + 2 by omega] at h
      simpa only [inp, pairLeft_encPair] using h
    have hpR : evalWordProg (inp.length + 2) (.pairR .id) inp = some (w, inp.length + 2) := by
      have h := evalWordProg_pairR (F := inp.length + 2) (evalWordProg_id (F := 1) inp (le_refl 1)) (by omega)
      rw [show 1 + inp.length + 1 = inp.length + 2 by omega] at h
      simpa only [inp, pairRight_encPair] using h
    have hcf : evalWordProg 2 (.const [false]) inp = some ([false], 2) :=
      evalWordProg_const [false] inp (by simp)
    have hinp_le : inp.length + 20 ≤ 25 * N ^ D := by
      have : inp.length + 20 ≤ 25 * N := by dsimp only [N]; omega
      exact le_trans this (Nat.mul_le_mul_left 25 hND)
    cases z with
    | nil =>
        have hB_ev : evalWordProg F (ly90VerifBProg spec.v codeP codeBrute k) inp =
            some ([false], (inp.length + 2) + 2 + 1) := by
          rw [ly90VerifBProg]; apply evalWordProg_branch_nil hpL hcf; omega
        have hA_ev : evalWordProg F (ly90VerifAProg spec.v codeP codeBrute k) inp =
            some ([false], (inp.length + 2) + 2 + 1) := by
          rw [ly90VerifAProg]; apply evalWordProg_branch_nil hpL hcf; omega
        exact ⟨⟨[false], _, hB_ev, by simp [toBool], rfl⟩, ⟨[false], _, hA_ev, by simp [toBool], rfl⟩⟩
    | cons b x =>
        have htl : evalWordProg (inp.length + 3) (.tail (.pairL .id)) inp = some (x, inp.length + 3) := by
          have h := evalWordProg_tail (F := inp.length + 3) hpL (by omega)
          simpa only [List.tail_cons] using h
        have hxN : x.length + 1 ≤ N := by simp only [N, List.length_cons]; omega
        cases b with
        | false =>
            obtain ⟨te, hte, hev⟩ := evalWordProg_isEvenPhaseProg spec hL_notP k codeP hcodeP x
              (F := (codeP + 1250) * (x.length + 1) ^ 2) (le_refl _)
            have hce := evalWordProg_comp (F := (inp.length + 3) + (codeP + 1250) * (x.length + 1) ^ 2)
              htl hev (by omega)
            have hce_le : (codeP + 1250) * (x.length + 1) ^ 2 ≤ (codeP + 1250) * N ^ D :=
              Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hxN 2) hN2)
            have hbr : ∃ y sb,
                evalWordProg (F - (inp.length + 2) - 1)
                  (.branch (.comp (.tail (.pairL .id)) (isEvenPhaseProg codeP))
                    (.const [false]) (.const [false])
                    (.comp (mkPairProg (.tail (.pairL .id)) (.pairR .id)) spec.v)) inp = some (y, sb) ∧
                (toBool y = true → ly90LangB spec hL_notP k (false :: x) = true) ∧
                ((phaseOf spec hL_notP k x.length).1 % 3 = 0 →
                  ∀ yv sv, evalWordProg (spec.ct * (x.length + w.length + 1) ^ spec.kt) spec.v
                    (encPair x w) = some (yv, sv) → toBool y = toBool yv) := by
              by_cases hev_x : (phaseOf spec hL_notP k x.length).1 % 3 = 0
              · rw [decide_eq_true hev_x] at hce
                set Fm := 2 * (inp.length + 3) + (inp.length + 2) + 5 * x.length + w.length + 5
                obtain ⟨sm, hsm, hmk⟩ := evalWordProg_mkPairProg htl hpR (F := Fm) (le_refl _)
                have hsm_le : sm ≤ Fm := evalWordProg_steps_le hmk
                have hFm_le : Fm ≤ 40 * N ^ D := by
                  have : Fm ≤ 40 * N := by dsimp only [Fm, N]; simp only [List.length_cons] at hinp; omega
                  exact le_trans this (Nat.mul_le_mul_left 40 hND)
                obtain ⟨yv, sv, hsv⟩ := spec.total x w
                have hvt_le : spec.ct * (x.length + w.length + 1) ^ spec.kt ≤ spec.ct * N ^ D :=
                  Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left
                    (by simp only [N, List.length_cons]; omega) _) hNkt)
                have hcv := evalWordProg_comp (F := Fm + spec.ct * (x.length + w.length + 1) ^ spec.kt)
                  hmk hsv (by omega)
                have h1250 : (codeP + 1250) * N ^ D = codeP * N ^ D + 1250 * N ^ D := by ring
                refine ⟨yv, ((inp.length + 3) + te) + (sm + sv) + 1, ?_, ?_, ?_⟩
                · apply evalWordProg_branch_true hce hcv; omega
                · intro htb
                  simp only [ly90LangB, hev_x, ↓reduceIte]
                  exact spec.sound x w yv sv hsv htb
                · intro _ yv' sv' hsv'
                  have heq := evalWordProg_det hsv hsv'
                  cases heq; rfl
              · rw [decide_eq_false hev_x] at hce
                have h1250 : (codeP + 1250) * N ^ D = codeP * N ^ D + 1250 * N ^ D := by ring
                refine ⟨[false], ((inp.length + 3) + te) + 2 + 1, ?_, by simp [toBool], fun h => absurd h hev_x⟩
                apply evalWordProg_branch_false hce hcf; omega
            obtain ⟨y, sb, hbr_ev, hsound_b, hcomp_b⟩ := hbr
            have hB_ev : evalWordProg F (ly90VerifBProg spec.v codeP codeBrute k) inp =
                some (y, (inp.length + 2) + sb + 1) := by
              rw [ly90VerifBProg]; apply evalWordProg_branch_false hpL hbr_ev; omega
            have hA_ev : evalWordProg F (ly90VerifAProg spec.v codeP codeBrute k) inp =
                some (y, (inp.length + 2) + sb + 1) := by
              rw [ly90VerifAProg]; apply evalWordProg_branch_false hpL hbr_ev; omega
            exact ⟨⟨y, _, hB_ev, hsound_b, hcomp_b⟩, ⟨y, _, hA_ev, hsound_b, hcomp_b⟩⟩
        | true =>
            obtain ⟨td, htd, hdev⟩ := hCd x (Cd * (x.length + 1) ^ (2 * k + 5)) (le_refl _)
            have hCd_le : Cd * (x.length + 1) ^ (2 * k + 5) ≤ Cd * N ^ D :=
              Nat.mul_le_mul_left Cd (le_trans (Nat.pow_le_pow_left hxN _) hN2k5)
            have hcd := evalWordProg_comp (F := (inp.length + 3) + Cd * (x.length + 1) ^ (2 * k + 5))
              htl hdev (by omega)
            have hB_ev : evalWordProg F (ly90VerifBProg spec.v codeP codeBrute k) inp =
                some ([ly90DiagEval spec hL_notP k x], (inp.length + 2) + ((inp.length + 3) + td) + 1) := by
              rw [ly90VerifBProg]; apply evalWordProg_branch_true hpL hcd; omega
            obtain ⟨tdp, htdp, hdp_ev⟩ := evalWordProg_isDiagPointProg spec hL_notP k codeP hcodeP x
              (F := (codeP + 1350) * (x.length + 1) ^ 2) (le_refl _)
            have hcdp := evalWordProg_comp (F := (inp.length + 3) + (codeP + 1350) * (x.length + 1) ^ 2)
              htl hdp_ev (by omega)
            have hcdp_le : (codeP + 1350) * (x.length + 1) ^ 2 ≤ (codeP + 1350) * N ^ D :=
              Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hxN 2) hN2)
            have h1350 : (codeP + 1350) * N ^ D = codeP * N ^ D + 1350 * N ^ D := by ring
            have hA_res : ∃ y s, evalWordProg F (ly90VerifAProg spec.v codeP codeBrute k) inp =
                some (y, s) ∧ toBool y = ly90LangA spec hL_notP k (true :: x) := by
              by_cases hdp : (phaseOf spec hL_notP k x.length).1 % 3 = 2 ∧
                  (phaseOf spec hL_notP k x.length).2 = 0 ∧ x = natToUnary x.length
              · rw [decide_eq_true hdp] at hcdp
                have hneg := evalWordProg_notBoolProg
                  (F := (inp.length + 3) + Cd * (x.length + 1) ^ (2 * k + 5) + 3) hcd (by omega)
                have hbrA : evalWordProg (F - (inp.length + 2) - 1)
                    (.branch (.comp (.tail (.pairL .id)) (isDiagPointProg codeP))
                      (.const [false]) (.const [false])
                      (notBoolProg (.comp (.tail (.pairL .id)) (ly90DiagEvalProg codeP codeBrute k)))) inp =
                    some ([!(toBool [ly90DiagEval spec hL_notP k x])],
                      ((inp.length + 3) + tdp) + (((inp.length + 3) + td) + 3) + 1) := by
                  apply evalWordProg_branch_true hcdp hneg; omega
                refine ⟨[!(toBool [ly90DiagEval spec hL_notP k x])],
                  (inp.length + 2) + (((inp.length + 3) + tdp) + (((inp.length + 3) + td) + 3) + 1) + 1,
                  ?_, ?_⟩
                · rw [ly90VerifAProg]; apply evalWordProg_branch_true hpL hbrA; omega
                · rw [ly90LangA]
                  rw [ite_eq_left_of_eq_true _ _ (eq_true hdp)]
                  cases ly90DiagEval spec hL_notP k x <;> rfl
              · rw [decide_eq_false hdp] at hcdp
                have hbrA : evalWordProg (F - (inp.length + 2) - 1)
                    (.branch (.comp (.tail (.pairL .id)) (isDiagPointProg codeP))
                      (.const [false]) (.const [false])
                      (notBoolProg (.comp (.tail (.pairL .id)) (ly90DiagEvalProg codeP codeBrute k)))) inp =
                    some ([false], ((inp.length + 3) + tdp) + 2 + 1) := by
                  apply evalWordProg_branch_false hcdp hcf; omega
                refine ⟨[false], (inp.length + 2) + (((inp.length + 3) + tdp) + 2 + 1) + 1, ?_, ?_⟩
                · rw [ly90VerifAProg]; apply evalWordProg_branch_true hpL hbrA; omega
                · rw [ly90LangA]
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hdp)]; rfl
            obtain ⟨yA, sA, hA_ev, hA_tb⟩ := hA_res
            refine ⟨⟨[ly90DiagEval spec hL_notP k x], _, hB_ev, ?_, ?_⟩,
              ⟨yA, sA, hA_ev, fun h => hA_tb.symm.trans h, hA_tb⟩⟩
            · intro h; simp only [ly90LangB]; cases hval : ly90DiagEval spec hL_notP k x <;> simp [hval, toBool] at h ⊢
            · dsimp only; cases ly90DiagEval spec hL_notP k x <;> rfl
  refine ⟨⟨ly90VerifBProg spec.v codeP codeBrute k, spec.cw, spec.kw, C, D,
      fun z w => let ⟨y, s, hs, _, _⟩ := (hcore z w).1; ⟨y, s, hs⟩, ?_, ?_⟩,
    ⟨ly90VerifAProg spec.v codeP codeBrute k, spec.cw, spec.kw, C, D,
      fun z w => let ⟨y, s, hs, _, _⟩ := (hcore z w).2; ⟨y, s, hs⟩, ?_, ?_⟩⟩
  · intro z hBz
    cases z with
    | nil => simp [ly90LangB] at hBz
    | cons b x =>
        cases b with
        | false =>
            simp only [ly90LangB] at hBz
            split_ifs at hBz with hev
            obtain ⟨w, hw_len, yv, sv, hsv, htbv⟩ := spec.complete x hBz
            have hw_le : w.length ≤ spec.cw * ((false :: x).length + 1) ^ spec.kw :=
              le_trans hw_len (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp) _))
            obtain ⟨y, s, hs, _, hcmp⟩ := (hcore (false :: x) w).1
            exact ⟨w, hw_le, y, s, hs, (hcmp hev yv sv hsv).trans htbv⟩
        | true =>
            obtain ⟨y, s, hs, _, hcmp⟩ := (hcore (true :: x) []).1
            exact ⟨[], Nat.zero_le _, y, s, hs, hcmp.trans hBz⟩
  · intro z w y s hs htb
    obtain ⟨y', s', hs', hsound, _⟩ := (hcore z w).1
    have heq := evalWordProg_det hs' hs; cases heq; exact hsound htb
  · intro z hAz
    cases z with
    | nil => simp [ly90LangA] at hAz
    | cons b x =>
        cases b with
        | false =>
            simp only [ly90LangA, ly90LangB] at hAz
            split_ifs at hAz with hev
            obtain ⟨w, hw_len, yv, sv, hsv, htbv⟩ := spec.complete x hAz
            have hw_le : w.length ≤ spec.cw * ((false :: x).length + 1) ^ spec.kw :=
              le_trans hw_len (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp) _))
            obtain ⟨y, s, hs, _, hcmp⟩ := (hcore (false :: x) w).2
            exact ⟨w, hw_le, y, s, hs, (hcmp hev yv sv hsv).trans htbv⟩
        | true =>
            obtain ⟨y, s, hs, _, hcmp⟩ := (hcore (true :: x) []).2
            exact ⟨[], Nat.zero_le _, y, s, hs, hcmp.trans hAz⟩
  · intro z w y s hs htb
    obtain ⟨y', s', hs', hsound, _⟩ := (hcore z w).2
    have heq := evalWordProg_det hs' hs; cases heq; exact hsound htb

/-- **Flagship Theorem 2 (Longpré–Young 1990 Conditional `NP` Speedup):**
Assuming `NP ≠ P` (i.e., `∃ L, InNP L ∧ ¬ InP L`), for every polynomial degree `k ≥ 1`, there
exist explicit languages `A, B ∈ InNP` (both with total polynomial-time `WordProg` verifiers and
zero oracle gap) such that:
1. `¬ InP A ∧ ¬ InP B`;
2. `∃ C, CookRedIn (fun n => C * (n + 1) ^ 2) A B` (uniform quadratic-time Cook reduction
   independent of the Karp degree `k`); and
3. `¬ ManyOneRedIn (fun n => n ^ k + k) A B` (no `n^k + k`-time Karp reduction from `A` to `B`). -/
theorem ly90_cook_faster_than_karp_in_np
    (hNP_ne_P : ∃ L : Word → Bool, InNP L ∧ ¬ InP L)
    (k : Nat) (hk : 1 ≤ k) :
    ∃ A B : Word → Bool,
      InNP A ∧ InNP B ∧
      ¬ InP A ∧ ¬ InP B ∧
      (∃ C : Nat, CookRedIn (fun n => C * (n + 1) ^ 2) A B) ∧
      ¬ ManyOneRedIn (fun n => n ^ k + k) A B := by
  obtain ⟨L, ⟨v, cw, kw, ct, kt, htot, hcomp, hsound⟩, hL_notP⟩ := hNP_ne_P
  let spec : NPVerifSpec L := ⟨v, cw, kw, ct, kt, htot, hcomp, hsound⟩
  have hmem := ly90_np_membership spec hL_notP hk
  refine ⟨ly90LangA spec hL_notP k, ly90LangB spec hL_notP k, hmem.2, hmem.1, ?_, ?_,
    ly90_np_cook_red_quad spec hL_notP k, ly90_np_no_karp spec hL_notP k⟩
  · exact ly90_np_not_inP spec hL_notP k (fun z hev => by simp [ly90LangA, ly90LangB, hev])
  · exact ly90_np_not_inP spec hL_notP k (fun z hev => by simp [ly90LangB, hev])

/-! ## Section 2: Adaptive Prefix-Witness Search and Flagship Theorem 3 -/

/-- Pure `WordProg` building the next adaptive prefix-witness loop state
`true :: encPair (encPair x rem') (u ++ [bit])` from `true :: encPair (encPair x (true :: rem')) u`. -/
def prefixWitnessNextWordProg (bit : Bool) : WordProg :=
  .cons true
    (mkPairProg
      (mkPairProg (.pairL (.pairL (.tail .id))) (.tail (.pairR (.pairL (.tail .id)))))
      (.append (.pairR (.tail .id)) (.const [bit])))

/-- Pure `WordProg` building the prefix-extension query `encPair x (u ++ [true])` from loop state
`true :: encPair (encPair x rem) u`. -/
def prefixWitnessQueryWordProg : WordProg :=
  mkPairProg (.pairL (.pairL (.tail .id))) (.append (.pairR (.tail .id)) (.const [true]))

/-- One adaptive round of prefix-witness reconstruction: inspects the unary remaining-length
counter `rem`; halts with `false :: u` when `rem = []`, and otherwise queries the prefix oracle
on `encPair x (u ++ [true])` to extend `u` by `true` or `false`. -/
def prefixWitnessStepProg : OracleWordProg :=
  .branch (embedProg (.pairR (.pairL (.tail .id))))
    (embedProg (.cons false (.pairR (.tail .id))))
    (embedProg (.cons false (.pairR (.tail .id))))
    (.branch (.query (embedProg prefixWitnessQueryWordProg))
      (embedProg (prefixWitnessNextWordProg false))
      (embedProg (prefixWitnessNextWordProg false))
      (embedProg (prefixWitnessNextWordProg true)))

/-- Adaptive `OracleWordProg` reconstructing a length-`wLen |x|` witness for `x` via `wLen |x|`
adaptive prefix queries to `ly90PrefixOracle V wLen`, parameterized by a `WordProg` `wLenProg`
computing `natToUnary (wLen |x|)`. -/
def prefixWitnessProg (wLenProg : WordProg) : OracleWordProg :=
  .tail (.comp
    (embedProg (.cons true (mkPairProg (mkPairProg .id wLenProg) (.const []))))
    (.iter prefixWitnessStepProg))

/-- One-query Cook decision `OracleWordProg` querying `ly90PrefixOracle V wLen` on `encPair x []`
to decide `∃ w, |w| = wLen |x| ∧ V x w = true`. -/
def prefixDecisionProg : OracleWordProg :=
  .query (embedProg (mkPairProg .id (.const [])))

/-- Existential witness language induced by a verifier `V` and witness length `wLen`. -/
noncomputable def prefixExistLang (V : Word → Word → Bool) (wLen : Nat → Nat) (x : Word) : Bool :=
  open Classical in
  decide (∃ w : Word, w.length = wLen x.length ∧ V x w = true)

private theorem evalWordProg_prefixWitnessQuery (x rem u : Word) :
    let st := true :: encPair (encPair x rem) u
    ∃ s, s ≤ 14 * st.length + 40 ∧
      evalWordProg (14 * st.length + 40) prefixWitnessQueryWordProg st =
        some (encPair x (u ++ [true]), s) := by
  intro st
  set xr := encPair x rem
  have hxr_le : xr.length ≤ st.length := by
    simp only [st, xr, List.length_cons, encPair_length]; omega
  have hx_le : x.length ≤ st.length := by
    simp only [st, List.length_cons, encPair_length]; omega
  have hu_le : u.length ≤ st.length := by
    simp only [st, List.length_cons, encPair_length]; omega
  have htl : evalWordProg 2 (.tail .id) st = some (encPair xr u, 2) := by
    simpa only [st, List.tail_cons] using
      evalWordProg_tail (F := 2) (evalWordProg_id (F := 1) st (le_refl 1)) (by omega)
  have hpL : evalWordProg (st.length + 2) (.pairL (.tail .id)) st = some (xr, st.length + 2) := by
    have h := evalWordProg_pairL (F := st.length + 2) htl
      (by simp only [st, xr, List.length_cons]; omega)
    have hstep : 2 + (encPair xr u).length + 1 = st.length + 2 := by
      simp only [st, xr, List.length_cons]; omega
    rw [hstep] at h
    simpa only [pairLeft_encPair] using h
  have hpLL : evalWordProg (st.length + xr.length + 3) (.pairL (.pairL (.tail .id))) st =
      some (x, st.length + xr.length + 3) := by
    have h := evalWordProg_pairL (F := st.length + xr.length + 3) hpL (by omega)
    rw [show st.length + 2 + xr.length + 1 = st.length + xr.length + 3 by omega] at h
    simpa only [xr, pairLeft_encPair] using h
  have hpR : evalWordProg (st.length + 2) (.pairR (.tail .id)) st = some (u, st.length + 2) := by
    have h := evalWordProg_pairR (F := st.length + 2) htl
      (by simp only [st, xr, List.length_cons]; omega)
    have hstep : 2 + (encPair xr u).length + 1 = st.length + 2 := by
      simp only [st, xr, List.length_cons]; omega
    rw [hstep] at h
    simpa only [pairRight_encPair] using h
  have hct : evalWordProg 2 (.const [true]) st = some ([true], 2) :=
    evalWordProg_const [true] st (by decide)
  have happ : evalWordProg (st.length + u.length + 6) (.append (.pairR (.tail .id)) (.const [true])) st =
      some (u ++ [true], (st.length + 2) + 2 + u.length + 1 + 1) := by
    have h := evalWordProg_append (F := st.length + u.length + 6) hpR hct
      (by simp only [List.length_singleton]; omega)
    simpa only [List.length_singleton] using h
  obtain ⟨s, hs, hev⟩ := evalWordProg_mkPairProg hpLL happ (F := 14 * st.length + 40)
    (by simp only [List.length_append, List.length_singleton]; omega)
  exact ⟨s, by simp only [List.length_append, List.length_singleton] at hs; omega, hev⟩

private theorem evalWordProg_prefixWitnessNext (x rem' u : Word) (bit : Bool) :
    let st := true :: encPair (encPair x (true :: rem')) u
    ∃ s, s ≤ 32 * st.length + 80 ∧
      evalWordProg (32 * st.length + 80) (prefixWitnessNextWordProg bit) st =
        some (true :: encPair (encPair x rem') (u ++ [bit]), s) := by
  intro st
  set xr := encPair x (true :: rem')
  have hxr_le : xr.length ≤ st.length := by
    simp only [st, xr, List.length_cons, encPair_length]; omega
  have hx_le : x.length ≤ st.length := by
    simp only [st, List.length_cons, encPair_length]; omega
  have hrem_le : rem'.length ≤ st.length := by
    simp only [st, List.length_cons, encPair_length]; omega
  have hu_le : u.length ≤ st.length := by
    simp only [st, List.length_cons, encPair_length]; omega
  have htl : evalWordProg 2 (.tail .id) st = some (encPair xr u, 2) := by
    simpa only [st, List.tail_cons] using
      evalWordProg_tail (F := 2) (evalWordProg_id (F := 1) st (le_refl 1)) (by omega)
  have hpL : evalWordProg (st.length + 2) (.pairL (.tail .id)) st = some (xr, st.length + 2) := by
    have h := evalWordProg_pairL (F := st.length + 2) htl
      (by simp only [st, xr, List.length_cons]; omega)
    have hstep : 2 + (encPair xr u).length + 1 = st.length + 2 := by
      simp only [st, xr, List.length_cons]; omega
    rw [hstep] at h
    simpa only [pairLeft_encPair] using h
  have hpLL : evalWordProg (st.length + xr.length + 3) (.pairL (.pairL (.tail .id))) st =
      some (x, st.length + xr.length + 3) := by
    have h := evalWordProg_pairL (F := st.length + xr.length + 3) hpL (by omega)
    rw [show st.length + 2 + xr.length + 1 = st.length + xr.length + 3 by omega] at h
    simpa only [xr, pairLeft_encPair] using h
  have hpRL : evalWordProg (st.length + xr.length + 3) (.pairR (.pairL (.tail .id))) st =
      some (true :: rem', st.length + xr.length + 3) := by
    have h := evalWordProg_pairR (F := st.length + xr.length + 3) hpL (by omega)
    rw [show st.length + 2 + xr.length + 1 = st.length + xr.length + 3 by omega] at h
    simpa only [xr, pairRight_encPair] using h
  have htlRL : evalWordProg (st.length + xr.length + 4) (.tail (.pairR (.pairL (.tail .id)))) st =
      some (rem', st.length + xr.length + 4) := by
    simpa only [List.tail_cons] using
      evalWordProg_tail (F := st.length + xr.length + 4) hpRL (by omega)
  have hpR : evalWordProg (st.length + 2) (.pairR (.tail .id)) st = some (u, st.length + 2) := by
    have h := evalWordProg_pairR (F := st.length + 2) htl
      (by simp only [st, xr, List.length_cons]; omega)
    have hstep : 2 + (encPair xr u).length + 1 = st.length + 2 := by
      simp only [st, xr, List.length_cons]; omega
    rw [hstep] at h
    simpa only [pairRight_encPair] using h
  have hcb : evalWordProg 2 (.const [bit]) st = some ([bit], 2) :=
    evalWordProg_const [bit] st (by simp)
  have happ : evalWordProg (st.length + u.length + 6) (.append (.pairR (.tail .id)) (.const [bit])) st =
      some (u ++ [bit], (st.length + 2) + 2 + u.length + 1 + 1) := by
    have h := evalWordProg_append (F := st.length + u.length + 6) hpR hcb
      (by simp only [List.length_singleton]; omega)
    simpa only [List.length_singleton] using h
  obtain ⟨s1, hs1, hmk1⟩ := evalWordProg_mkPairProg hpLL htlRL (F := 12 * st.length + 25) (by omega)
  have hxrem_le : (encPair x rem').length ≤ st.length := by
    simp only [st, encPair_length, List.length_cons]; omega
  obtain ⟨s2, hs2, hmk2⟩ := evalWordProg_mkPairProg hmk1 happ (F := 32 * st.length + 78)
    (by simp only [List.length_append, List.length_singleton]; omega)
  have hc := evalWordProg_cons (F := 32 * st.length + 80) true hmk2
    (by simp only [List.length_append, List.length_singleton] at hs2; omega)
  exact ⟨s2 + 1, by simp only [List.length_append, List.length_singleton] at hs2; omega, hc⟩

/-- Exact operational evaluation and correctness of `prefixWitnessProg`: using `ly90PrefixOracle V wLen`,
reconstructs a length-`wLen |x|` witness in `O(tL(|x|) + wLen(|x|) · (|x| + wLen(|x|)))` adaptive Cook
steps whenever a valid witness exists. -/
theorem evalOracleProg_prefixWitnessProg
    (V : Word → Word → Bool) (wLen : Nat → Nat) (wLenProg : WordProg) (tL : Nat → Nat)
    (hwLen : ∀ x : Word, ∃ s, s ≤ tL x.length ∧
      evalWordProg (tL x.length) wLenProg x = some (natToUnary (wLen x.length), s))
    (x : Word) :
    let O := ly90PrefixOracle V wLen
    let B := 4 * tL x.length + 350 * (wLen x.length + 1) * (x.length + wLen x.length + 2)
    ∃ w s, s ≤ B ∧
      evalOracleProg O B (prefixWitnessProg wLenProg) x = some (w, s) ∧
      w.length = wLen x.length ∧
      ((∃ w₀ : Word, w₀.length = wLen x.length ∧ V x w₀ = true) → V x w = true) := by
  intro O B
  set m := wLen x.length
  set n := x.length
  set stepB := 300 * (n + m + 2)
  have hloop : ∀ (r : Nat) (u : Word) (M : Nat),
      u.length + r = m →
      (r + 1) * stepB + 4 ≤ M →
      ∃ w s, s ≤ (r + 1) * stepB + 4 ∧
        evalOracleProg O M (.iter prefixWitnessStepProg) (true :: encPair (encPair x (natToUnary r)) u) =
          some (false :: w, s) ∧
        w.length = m ∧
        ((∃ v : Word, u.length + v.length = m ∧ V x (u ++ v) = true) → V x w = true) := by
    intro r
    induction r with
    | zero =>
        intro u M hur hM
        set st := true :: encPair (encPair x (natToUnary 0)) u
        have hst_len : st.length ≤ 4 * n + 2 * m + 5 := by
          simp only [st, natToUnary, List.replicate_zero, List.length_cons, encPair_length,
            List.length_nil]; omega
        have htl : evalWordProg 2 (.tail .id) st = some (encPair (encPair x []) u, 2) := by
          simpa only [st, natToUnary, List.replicate_zero, List.tail_cons] using
            evalWordProg_tail (F := 2) (evalWordProg_id (F := 1) st (le_refl 1)) (by omega)
        have hpL : evalWordProg (st.length + 2) (.pairL (.tail .id)) st =
            some (encPair x [], st.length + 2) := by
          have h := evalWordProg_pairL (F := st.length + 2) htl
            (by simp only [st, natToUnary, List.replicate_zero, List.length_cons]; omega)
          have hstep : 2 + (encPair (encPair x []) u).length + 1 = st.length + 2 := by
            simp only [st, natToUnary, List.replicate_zero, List.length_cons]; omega
          rw [hstep] at h
          simpa only [pairLeft_encPair] using h
        have hpRL : evalWordProg (st.length + (encPair x []).length + 3)
            (.pairR (.pairL (.tail .id))) st =
            some ([], st.length + (encPair x []).length + 3) := by
          have h := evalWordProg_pairR (F := st.length + (encPair x []).length + 3) hpL (by omega)
          rw [show st.length + 2 + (encPair x []).length + 1 =
            st.length + (encPair x []).length + 3 by omega] at h
          simpa only [pairRight_encPair] using h
        have hpR : evalWordProg (st.length + 2) (.pairR (.tail .id)) st = some (u, st.length + 2) := by
          have h := evalWordProg_pairR (F := st.length + 2) htl
            (by simp only [st, natToUnary, List.replicate_zero, List.length_cons]; omega)
          have hstep : 2 + (encPair (encPair x []) u).length + 1 = st.length + 2 := by
            simp only [st, natToUnary, List.replicate_zero, List.length_cons]; omega
          rw [hstep] at h
          simpa only [pairRight_encPair] using h
        have hhalt := evalWordProg_cons (F := st.length + 3) false hpR (by omega)
        have hstep_le : (st.length + (encPair x []).length + 3) + (st.length + 3) + 1 ≤ stepB - 10 := by
          simp only [encPair_length, List.length_nil, stepB]; omega
        have hstep_ev : evalOracleProg O (M - 1) prefixWitnessStepProg st =
            some (false :: u, (st.length + (encPair x []).length + 3) + (st.length + 3) + 1) := by
          rw [prefixWitnessStepProg, evalOracleProg]
          have hc : evalOracleProg O (M - 1) (embedProg (.pairR (.pairL (.tail .id)))) st =
              some ([], st.length + (encPair x []).length + 3) := by
            rw [evalOracleProg_embedProg]
            exact evalWordProg_mono (by simp only [stepB] at hM hstep_le ⊢; omega) _ _ hpRL
          have hb : evalOracleProg O (M - 1 - (st.length + (encPair x []).length + 3) - 1)
              (embedProg (.cons false (.pairR (.tail .id)))) st =
              some (false :: u, st.length + 3) := by
            rw [evalOracleProg_embedProg]
            exact evalWordProg_mono (by simp only [stepB] at hM hstep_le ⊢; omega) _ _ hhalt
          simp only [hc, hb]
          exact guardSteps_eq_some.mpr ⟨by simp only [stepB] at hM hstep_le ⊢; omega, rfl, rfl⟩
        have hM_pos : M ≠ 0 := by simp only [stepB] at hM; omega
        set s1 := (st.length + (encPair x []).length + 3) + (st.length + 3) + 1
        refine ⟨u, 1 + s1 + 1, by simp only [s1, stepB] at hstep_le ⊢; omega, ?_, by omega, ?_⟩
        · rw [evalOracleProg]; simp only [hM_pos, ↓reduceDIte]
          rw [show evalOracleProg O (M - 1) prefixWitnessStepProg
              (true :: encPair (encPair x (natToUnary 0)) u) = some (false :: u, s1) from hstep_ev]
          dsimp only
          rw [evalOracleProg]
          have hf : guardSteps (M - 1 - s1) 1 (false :: u) = some (false :: u, 1) :=
            guardSteps_eq_some.mpr ⟨by simp only [s1, stepB] at hM hstep_le ⊢; omega, rfl, rfl⟩
          simp only [hf]
          exact guardSteps_eq_some.mpr ⟨by simp only [s1, stepB] at hM hstep_le ⊢; omega, rfl, rfl⟩
        · rintro ⟨v, hvlen, hVv⟩
          have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hv0; simpa only [List.append_nil] using hVv
    | succ r' ih =>
        intro u M hur hM
        set st := true :: encPair (encPair x (natToUnary (r' + 1))) u
        have hst_len : st.length ≤ 4 * n + 2 * m + 5 := by
          simp only [st, natToUnary_length, List.length_cons, encPair_length]; omega
        have htl : evalWordProg 2 (.tail .id) st =
            some (encPair (encPair x (true :: natToUnary r')) u, 2) := by
          simpa only [st, natToUnary, List.replicate_succ, List.tail_cons] using
            evalWordProg_tail (F := 2) (evalWordProg_id (F := 1) st (le_refl 1)) (by omega)
        have hpL : evalWordProg (st.length + 2) (.pairL (.tail .id)) st =
            some (encPair x (true :: natToUnary r'), st.length + 2) := by
          have h := evalWordProg_pairL (F := st.length + 2) htl
            (by simp only [st, natToUnary, List.replicate_succ, List.length_cons]; omega)
          have hstep : 2 + (encPair (encPair x (true :: natToUnary r')) u).length + 1 = st.length + 2 := by
            simp only [st, natToUnary, List.replicate_succ, List.length_cons]; omega
          rw [hstep] at h
          simpa only [pairLeft_encPair] using h
        have hpRL : evalWordProg (st.length + (encPair x (true :: natToUnary r')).length + 3)
            (.pairR (.pairL (.tail .id))) st =
            some (true :: natToUnary r', st.length + (encPair x (true :: natToUnary r')).length + 3) := by
          have h := evalWordProg_pairR
            (F := st.length + (encPair x (true :: natToUnary r')).length + 3) hpL (by omega)
          rw [show st.length + 2 + (encPair x (true :: natToUnary r')).length + 1 =
            st.length + (encPair x (true :: natToUnary r')).length + 3 by omega] at h
          simpa only [pairRight_encPair] using h
        have hst_eq : true :: encPair (encPair x (true :: natToUnary r')) u = st := rfl
        obtain ⟨sq, hsq, hq_w⟩ := evalWordProg_prefixWitnessQuery x (true :: natToUnary r') u
        obtain ⟨snT, hsnT, hnT_w⟩ := evalWordProg_prefixWitnessNext x (natToUnary r') u true
        obtain ⟨snF, hsnF, hnF_w⟩ := evalWordProg_prefixWitnessNext x (natToUnary r') u false
        rw [hst_eq] at hsq hq_w hsnT hnT_w hsnF hnF_w
        set bit := O (encPair x (u ++ [true]))
        set s_rem := st.length + (encPair x (true :: natToUnary r')).length + 3
        set qWord := encPair x (u ++ [true])
        have hqWord_len : qWord.length ≤ 2 * n + m + 3 := by
          simp only [qWord, encPair_length, List.length_append, List.length_singleton]; omega
        have hrem_len : (encPair x (true :: natToUnary r')).length ≤ 2 * n + m + 2 := by
          simp only [encPair_length, List.length_cons, natToUnary_length]; omega
        have hstep_bud : s_rem + ((sq + qWord.length + 1) + (32 * st.length + 80) + 1) + 1 ≤
            stepB - 10 := by
          have h1 : 50 * st.length + 2 * (2 * n + m + 3) + 150 ≤ stepB - 10 := by
            simp only [stepB]; omega
          simp only [s_rem] at *; omega
        have hM_mul : (r' + 1 + 1) * stepB = (r' + 1) * stepB + stepB := by ring
        have hM_ge : stepB + 4 ≤ M := by
          have : stepB ≤ (r' + 1 + 1) * stepB := Nat.le_mul_of_pos_left stepB (by omega)
          omega
        set s_next := if bit = true then snT else snF
        have hs_next_le : s_next ≤ 32 * st.length + 80 := by
          dsimp only [s_next]; split_ifs <;> omega
        set s1 := s_rem + ((sq + qWord.length + 1) + s_next + 1) + 1
        have hs1_le : s1 ≤ stepB - 10 := by dsimp only [s1]; omega
        have hstep_ev : evalOracleProg O (M - 1) prefixWitnessStepProg st =
            some (true :: encPair (encPair x (natToUnary r')) (u ++ [bit]), s1) := by
          rw [prefixWitnessStepProg, evalOracleProg]
          have hc1 : evalOracleProg O (M - 1) (embedProg (.pairR (.pairL (.tail .id)))) st =
              some (true :: natToUnary r', s_rem) := by
            rw [evalOracleProg_embedProg]
            exact evalWordProg_mono (by omega) _ _ hpRL
          simp only [hc1]
          set M1 := M - 1 - s_rem - 1
          rw [evalOracleProg]
          have hq_ev : evalOracleProg O M1 (.query (embedProg prefixWitnessQueryWordProg)) st =
              some ([bit], sq + qWord.length + 1) := by
            rw [evalOracleProg, evalOracleProg_embedProg]
            have hq1 : evalWordProg M1 prefixWitnessQueryWordProg st = some (qWord, sq) :=
              evalWordProg_mono (by dsimp only [M1]; omega) _ _ hq_w
            simp only [hq1]
            exact guardSteps_eq_some.mpr ⟨by dsimp only [M1]; omega, rfl, rfl⟩
          simp only [hq_ev]
          cases hbit : bit with
          | true =>
              dsimp only
              have hnt : evalOracleProg O (M1 - (sq + qWord.length + 1) - 1)
                  (embedProg (prefixWitnessNextWordProg true)) st =
                  some (true :: encPair (encPair x (natToUnary r')) (u ++ [true]), snT) := by
                rw [evalOracleProg_embedProg]
                exact evalWordProg_mono (by dsimp only [M1]; omega) _ _ hnT_w
              simp only [hnt]
              have hg1 : guardSteps M1 ((sq + qWord.length + 1) + snT + 1)
                  (true :: encPair (encPair x (natToUnary r')) (u ++ [true])) =
                  some (true :: encPair (encPair x (natToUnary r')) (u ++ [true]),
                    (sq + qWord.length + 1) + snT + 1) :=
                guardSteps_eq_some.mpr ⟨by dsimp only [M1]; omega, rfl, rfl⟩
              simp only [hg1]
              have hs1_eq : s_rem + ((sq + qWord.length + 1) + snT + 1) + 1 = s1 := by
                simp only [s1, s_next, hbit, ↓reduceIte]
              rw [hs1_eq]
              exact guardSteps_eq_some.mpr ⟨by clear * - hM_ge hs1_le; omega, rfl, rfl⟩
          | false =>
              dsimp only
              have hnf : evalOracleProg O (M1 - (sq + qWord.length + 1) - 1)
                  (embedProg (prefixWitnessNextWordProg false)) st =
                  some (true :: encPair (encPair x (natToUnary r')) (u ++ [false]), snF) := by
                rw [evalOracleProg_embedProg]
                exact evalWordProg_mono (by dsimp only [M1]; omega) _ _ hnF_w
              simp only [hnf]
              have hg1 : guardSteps M1 ((sq + qWord.length + 1) + snF + 1)
                  (true :: encPair (encPair x (natToUnary r')) (u ++ [false])) =
                  some (true :: encPair (encPair x (natToUnary r')) (u ++ [false]),
                    (sq + qWord.length + 1) + snF + 1) :=
                guardSteps_eq_some.mpr ⟨by dsimp only [M1]; omega, rfl, rfl⟩
              simp only [hg1]
              have hs1_eq : s_rem + ((sq + qWord.length + 1) + snF + 1) + 1 = s1 := by
                simp only [s1, s_next, hbit, Bool.false_eq_true, ↓reduceIte]
              rw [hs1_eq]
              exact guardSteps_eq_some.mpr ⟨by clear * - hM_ge hs1_le; omega, rfl, rfl⟩
        have hs1_add : s1 + 10 ≤ stepB :=
          (Nat.le_sub_iff_add_le (by dsimp only [stepB]; omega)).mp hs1_le
        have hM_rec : (r' + 1) * stepB + 4 ≤ M - 1 - s1 :=
          Nat.le_sub_of_add_le (Nat.le_sub_of_add_le (by linarith only [hM, hM_mul, hs1_add]))
        obtain ⟨w, s2, hs2, hrec, hwlen, hcorr⟩ :=
          ih (u ++ [bit]) (M - 1 - s1) (by simp only [List.length_append, List.length_singleton]; omega)
            hM_rec
        have hM_pos : M ≠ 0 := by linarith only [hM_ge]
        refine ⟨w, 1 + s1 + s2, by linarith only [hM_mul, hs1_add, hs2], ?_, hwlen, ?_⟩
        · rw [evalOracleProg]; simp only [hM_pos, ↓reduceDIte]
          rw [show evalOracleProg O (M - 1) prefixWitnessStepProg
              (true :: encPair (encPair x (natToUnary (r' + 1))) u) =
              some (true :: encPair (encPair x (natToUnary r')) (u ++ [bit]), s1) from hstep_ev]
          simp only [hrec]
          exact guardSteps_eq_some.mpr ⟨by linarith only [hM, hM_mul, hs1_add, hs2], rfl, rfl⟩
        · rintro ⟨v, hvlen, hVv⟩
          apply hcorr
          cases hbit : bit with
          | true =>
              have hO : ly90PrefixOracle V wLen (encPair x (u ++ [true])) = true := hbit
              exact (ly90PrefixOracle_encPair V wLen x (u ++ [true])).mp hO
          | false =>
              cases hv : v with
              | nil => simp only [hv, List.length_nil] at hvlen; omega
              | cons b v' =>
                  cases b with
                  | true =>
                      exfalso
                      have hex : ∃ v₁, (u ++ [true]).length + v₁.length = wLen x.length ∧
                          V x ((u ++ [true]) ++ v₁) = true :=
                        ⟨v', by simp only [hv, List.length_cons, List.length_append,
                            List.length_nil] at hvlen ⊢; dsimp only [m] at hvlen; omega,
                          by simpa only [hv, List.append_assoc, List.singleton_append] using hVv⟩
                      have hO := (ly90PrefixOracle_encPair V wLen x (u ++ [true])).mpr hex
                      change bit = true at hO
                      rw [hbit] at hO; cases hO
                  | false =>
                      exact ⟨v', by simp only [hv, List.length_cons, List.length_append,
                          List.length_nil] at hvlen ⊢; omega,
                        by simpa only [hv, List.append_assoc, List.singleton_append] using hVv⟩
  obtain ⟨sL, hsL, hL⟩ := hwLen x
  change sL ≤ tL n at hsL
  change evalWordProg (tL n) wLenProg x = some (natToUnary m, sL) at hL
  have hid := evalWordProg_id (F := 1) x (le_refl 1)
  set Fm1 := 2 * 1 + tL n + 5 * n + m + 5
  obtain ⟨sm1, hsm1, hmk1⟩ := evalWordProg_mkPairProg hid hL (F := Fm1)
    (by simp only [natToUnary_length, Fm1]; dsimp only [n]; omega)
  have hsm1_le : sm1 ≤ Fm1 := evalWordProg_steps_le hmk1
  have hcnil : evalWordProg 1 (.const []) x = some ([], 1) := evalWordProg_const [] x (by decide)
  set Fm2 := 2 * Fm1 + 1 + 5 * (encPair x (natToUnary m)).length + 0 + 5
  obtain ⟨sm2, hsm2, hmk2⟩ := evalWordProg_mkPairProg hmk1 hcnil (F := Fm2)
    (by simp only [List.length_nil, Fm2]; omega)
  have hsm2_le : sm2 ≤ Fm2 := evalWordProg_steps_le hmk2
  have hinit := evalWordProg_cons (F := Fm2 + 1) true hmk2 (by omega)
  have hFm2_le : Fm2 + 6 ≤ 4 * tL n + 50 * (n + m + 2) := by
    simp only [Fm2, Fm1, encPair_length, natToUnary_length]; dsimp only [n]; omega
  have hB_split : B = 4 * tL n + 50 * (m + 1) * (n + m + 2) + (m + 1) * stepB := by
    dsimp only [B, stepB, n, m]; ring
  have h50_ge : 50 * (n + m + 2) ≤ 50 * (m + 1) * (n + m + 2) := by
    have : 50 * (n + m + 2) * 1 ≤ 50 * (n + m + 2) * (m + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith only [this]
  have hB_rem : (m + 1) * stepB + 4 ≤ B - (sm2 + 1) := by omega
  obtain ⟨w, s_it, hs_it, hit, hwlen, hcorr⟩ := hloop m [] (B - (sm2 + 1)) (by simp) hB_rem
  have hinit_o : evalOracleProg O B
      (embedProg (.cons true (mkPairProg (mkPairProg .id wLenProg) (.const [])))) x =
      some (true :: encPair (encPair x (natToUnary m)) [], sm2 + 1) := by
    rw [evalOracleProg_embedProg]
    exact evalWordProg_mono (by omega) _ _ hinit
  have hcomp : evalOracleProg O B
      (.comp (embedProg (.cons true (mkPairProg (mkPairProg .id wLenProg) (.const []))))
        (.iter prefixWitnessStepProg)) x = some (false :: w, (sm2 + 1) + s_it) := by
    rw [evalOracleProg]; simp only [hinit_o, hit]
    exact guardSteps_eq_some.mpr ⟨by omega, rfl, rfl⟩
  have htot : (sm2 + 1) + s_it + 1 ≤ B := by omega
  refine ⟨w, (sm2 + 1) + s_it + 1, htot, ?_, hwlen, ?_⟩
  · rw [prefixWitnessProg, evalOracleProg]; simp only [hcomp]
    exact guardSteps_eq_some.mpr ⟨htot, rfl, rfl⟩
  · rintro ⟨w₀, hw₀_len, hVw₀⟩
    exact hcorr ⟨w₀, by simpa only [List.length_nil, Nat.zero_add] using hw₀_len,
      by simpa only [List.nil_append] using hVw₀⟩

/-- Linear-time 1-query Cook reduction from `prefixExistLang V wLen` to `ly90PrefixOracle V wLen`. -/
theorem prefixDecision_cookRedIn (V : Word → Word → Bool) (wLen : Nat → Nat) :
    CookRedIn (fun n => 10 * n + 20) (prefixExistLang V wLen) (ly90PrefixOracle V wLen) := by
  refine ⟨prefixDecisionProg, fun x => ?_⟩
  have hid := evalWordProg_id (F := 1) x (le_refl 1)
  have hcnil : evalWordProg 1 (.const []) x = some ([], 1) := evalWordProg_const [] x (by decide)
  obtain ⟨sm, hsm, hmk⟩ := evalWordProg_mkPairProg hid hcnil (F := 5 * x.length + 8)
    (by simp only [List.length_nil]; omega)
  have hsm_le : sm ≤ 5 * x.length + 8 := evalWordProg_steps_le hmk
  refine ⟨[ly90PrefixOracle V wLen (encPair x [])], sm + (encPair x []).length + 1, ?_, ?_⟩
  · rw [prefixDecisionProg, evalOracleProg, evalOracleProg_embedProg]
    have hmk' : evalWordProg (10 * x.length + 20) (mkPairProg .id (.const [])) x =
        some (encPair x [], sm) :=
      evalWordProg_mono (by omega) _ _ hmk
    simp only [hmk']
    exact guardSteps_eq_some.mpr ⟨by simp only [encPair_length, List.length_nil]; omega, rfl, rfl⟩
  · have hiff : ly90PrefixOracle V wLen (encPair x []) = true ↔
        prefixExistLang V wLen x = true := by
      rw [ly90PrefixOracle_encPair]
      simp only [prefixExistLang, List.length_nil, Nat.zero_add, List.nil_append, decide_eq_true_eq]
    cases h1 : ly90PrefixOracle V wLen (encPair x []) <;>
      cases h2 : prefixExistLang V wLen x <;>
      simp [h1, h2, toBool] at hiff ⊢

/-- **Flagship Theorem 3 (Adaptive Cook Prefix-Witness Speedup vs. Non-Adaptive `1-tt`):**
Unites four complementary fine-grained results:
1. Adaptive `wLen`-round prefix search (`prefixWitnessProg`) reconstructs a length-`wLen |x|`
   witness for any verifier `V` in `O(tL(|x|) + wLen(|x|) · (|x| + wLen(|x|)))` steps with oracle
   `ly90PrefixOracle V wLen`;
2. `prefixExistLang V wLen ≤_T^{10n + 20} ly90PrefixOracle V wLen` in linear Cook time;
3. Non-adaptive `1-tt` reductions (`NonAdaptiveOneTTRedIn`) transfer deterministic time bounds
   directly (`InDTIME t₂ B → NonAdaptiveOneTTRedIn t₁ A B → InDTIME (2*t₁ + t₂ ∘ (id + t₁) + 12) A`);
4. Unconditionally in `E`, `ly90ELang ≤_T^{2n + 14} ly90EOracle` beats EVERY sub-`2^n` non-adaptive
   `1-tt` reduction (hence every sub-`2^n` Karp reduction). -/
theorem ly90_adaptive_prefix_witness_speedup :
    (∀ (V : Word → Word → Bool) (wLen : Nat → Nat) (wLenProg : WordProg) (tL : Nat → Nat),
      (∀ x : Word, ∃ s, s ≤ tL x.length ∧
        evalWordProg (tL x.length) wLenProg x = some (natToUnary (wLen x.length), s)) →
      ∀ x : Word,
        let B := 4 * tL x.length + 350 * (wLen x.length + 1) * (x.length + wLen x.length + 2)
        ∃ w s, s ≤ B ∧
          evalOracleProg (ly90PrefixOracle V wLen) B (prefixWitnessProg wLenProg) x = some (w, s) ∧
          w.length = wLen x.length ∧
          ((∃ w₀ : Word, w₀.length = wLen x.length ∧ V x w₀ = true) → V x w = true)) ∧
    (∀ (V : Word → Word → Bool) (wLen : Nat → Nat),
      CookRedIn (fun n => 10 * n + 20) (prefixExistLang V wLen) (ly90PrefixOracle V wLen)) ∧
    (∀ {t₁ t₂ : Nat → Nat} {A B : Word → Bool},
      (∀ a b, a ≤ b → t₂ a ≤ t₂ b) →
      NonAdaptiveOneTTRedIn t₁ A B →
      InDTIME t₂ B →
      InDTIME (fun n => 2 * t₁ n + t₂ (n + t₁ n) + 12) A) ∧
    (InE ly90ELang ∧ InE ly90EOracle ∧
      CookRedIn (fun n => 2 * n + 14) ly90ELang ly90EOracle ∧
      ∀ t : Nat → Nat, (∃ N₀ : Nat, ∀ n ≥ N₀, t n ≤ 2 ^ n) →
        ¬ NonAdaptiveOneTTRedIn t ly90ELang ly90EOracle) :=
  ⟨fun V wLen wLenProg tL hwLen x => evalOracleProg_prefixWitnessProg V wLen wLenProg tL hwLen x,
   fun V wLen => prefixDecision_cookRedIn V wLen,
   fun hmono hred hB => nonAdaptiveOneTTRedIn_transfer_dtime hmono hred hB,
   ⟨ly90ELang_inE, ly90EOracle_inE, ly90_e_cook_red_linear, fun _ ht => ly90_e_no_one_tt ht⟩⟩

end PNP.LY90
