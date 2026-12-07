/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CH90LucasBinomialAndModPCore
import PNP.CH90OracleSimulatorCore
import PNP.CH90FewPInParityPAndClosureCore

/-!
# Cai–Hemachandra (1990): Hierarchy Applications, Exact-Counting Inclusions, Sharpness, and Witnesses

This module assembles the flagship complexity-class theorems, Boolean-hierarchy collapse,
exact-counting and majority-class inclusions (`US ⊆ C=P ⊆ PP`, `FewP ⊆ C=P ∩ co-C=P ⊆ PP`),
exact sharpness theorems, and executable `decide` witnesses for Jin-Yi Cai and Lane A. Hemachandra,
*On the Power of Parity Polynomial Time*, Mathematical Systems Theory 23(2):95–106, 1990
(`doi:10.1007/bf02090768`; 6th STACS '89, LNCS 349, pp. 229–240, `doi:10.1007/bfb0028987`).

## Main Results

1. **Boolean Hierarchy Collapse (`InBH`, `InBHUnion`, `ch90_bh_fewP_subset_modP`,
   `ch90_bh_fewP_subset_parityP`, `ch90_bh_parityP_eq_parityP`):**
   Defines the Boolean hierarchy `BH(C)` over any language class `C` and proves
   `BH(FewP) ⊆ Mod_p P` for every prime `p`, `BH(FewP) ⊆ ⊕P`, and `BH(⊕P) = ⊕P`.
2. **Exact-Counting and Majority Inclusions (`InCeqP`, `InCoCeqP`, `InPP`, `InUS`,
   `ch90_fewP_subset_ceqP`, `ch90_exact_counting_and_pp_inclusions`):**
   Proves `US ⊆ C=P ⊆ PP`, `co-US ⊆ co-C=P ⊆ PP`, `NP ⊆ co-C=P ⊆ PP`, and
   `FewP ⊆ C=P ∩ co-C=P ⊆ PP`, realizing the parity-signed product
   `∏_{m=1}^{b(n)} (#W - m) = 0` with concrete polynomial-time `#P` verifiers.
3. **Flagship Theorems 1 & 2 (`ch90_fewP_in_all_modP_and_parityP`,
   `ch90_fewP_turing_and_bh_in_parityP`):**
   - `InP ⊆ InUP ⊆ InFewP ⊆ (⋂_{p prime} InModP p) ⊆ InParityP`;
   - `P^{FewP} ⊆ ⊕P^{FewP} = ⊕P`, `P^{⊕P} = ⊕P`, `⊕P^{⊕P} = ⊕P`, `BH(FewP) ⊆ ⊕P`, and
     the corresponding prime-modulus generalizations.
4. **Sharpness Theorems (`ch90_lucas_indicator_fails_at_prime_pow`,
   `ch90_lucas_window_minimal`, `ch90_composite_modulus_four_failure`,
   `ch90_composite_modulus_six_failure`):**
   Proves that the window ceiling `m < p ^ k` is razor-sharp (`chIndicatorNat p k (t * p ^ k) % p = 0`
   for every `t ≥ 1` and `k ≥ 1`) and that composite moduli `p = 4, 6` break the Fermat/Lucas
   indicator construction.
5. **Executable `decide` Witnesses:**
   Kernel-evaluated `decide` witnesses for `p = 2, k = 4` (`m ∈ 0..15` and `m = 16` failure),
   `p = 3, k = 2` (`m ∈ 0..8` and `m = 9` failure), composite `p = 4` failure, strictly increasing
   witness tuple counting on a 4-element `Finset Word` (`r = 0..4`), and concrete `OracleProg`
   execution.
-/

namespace PNP.CH90HierarchyApplicationsAndSharpnessTheorem

open Finset
open PNP.CH90LucasBinomialAndModPCore
open PNP.CH90OracleSimulatorCore
open PNP.CH90FewPInParityPAndClosureCore

/-! ## Section 1: Boolean Hierarchy `BH(C)` and Collapse `BH(FewP) ⊆ ⊕P` -/

/-- Level-`k` Boolean hierarchy `BH_k(C)` over a language class `C`: starts with `C` at level `1`
and closes upward under difference (`L₁ ∧ ¬L₂`) and union (`L₁ ∨ L₂`) with languages in `C`. -/
inductive InBH (C : Lang → Prop) : Nat → Lang → Prop
  | level1 {L : Lang} : C L → InBH C 1 L
  | diff {k : Nat} {L₁ L₂ : Lang} :
      InBH C k L₁ → C L₂ → InBH C (k + 1) (fun x => L₁ x && !L₂ x)
  | union {k : Nat} {L₁ L₂ : Lang} :
      InBH C k L₁ → C L₂ → InBH C (k + 1) (fun x => L₁ x || L₂ x)

/-- The full Boolean hierarchy `BH(C) = ⋃_k BH_k(C)`. -/
def InBHUnion (C : Lang → Prop) (L : Lang) : Prop :=
  ∃ k : Nat, InBH C k L

/-- Monotonicity of `InBH`: if `C₁ ⊆ C₂`, then `BH_k(C₁) ⊆ BH_k(C₂)`. -/
theorem inBH_mono {C₁ C₂ : Lang → Prop} (hsub : ∀ L, C₁ L → C₂ L) {k : Nat} {L : Lang}
    (h : InBH C₁ k L) : InBH C₂ k L := by
  induction h with
  | level1 hL => exact .level1 (hsub _ hL)
  | diff _ hL₂ ih => exact .diff ih (hsub _ hL₂)
  | union _ hL₂ ih => exact .union ih (hsub _ hL₂)

/-- Monotonicity of `InBHUnion`: if `C₁ ⊆ C₂`, then `BH(C₁) ⊆ BH(C₂)`. -/
theorem inBHUnion_mono {C₁ C₂ : Lang → Prop} (hsub : ∀ L, C₁ L → C₂ L) {L : Lang}
    (h : InBHUnion C₁ L) : InBHUnion C₂ L :=
  let ⟨k, hk⟩ := h; ⟨k, inBH_mono hsub hk⟩

/-- Every level `BH_k(Mod_p P)` collapses into `Mod_p P` for every prime `p`. -/
theorem ch90_bh_level_modP_subset_modP {p : Nat} (hp : Nat.Prime p) {k : Nat} {L : Lang}
    (h : InBH (InModP p) k L) : InModP p L := by
  induction h with
  | level1 hL => exact hL
  | diff _ hL₂ ih => exact ch90_modP_closed_and hp ih (ch90_modP_closed_compl hp hL₂)
  | union _ hL₂ ih => exact ch90_modP_closed_or hp ih hL₂

/-- `BH(Mod_p P) = Mod_p P` for every prime `p`. -/
theorem ch90_bh_modP_eq_modP {p : Nat} (hp : Nat.Prime p) (L : Lang) :
    InBHUnion (InModP p) L ↔ InModP p L :=
  ⟨fun ⟨_, hk⟩ => ch90_bh_level_modP_subset_modP hp hk, fun hL => ⟨1, .level1 hL⟩⟩

/-- `BH(⊕P) = ⊕P`: the Boolean hierarchy over `⊕P` collapses to `⊕P`. -/
theorem ch90_bh_parityP_eq_parityP (L : Lang) :
    InBHUnion InParityP L ↔ InParityP L :=
  ch90_bh_modP_eq_modP Nat.prime_two L

/-- `BH(FewP) ⊆ Mod_p P` for every prime `p`. -/
theorem ch90_bh_fewP_subset_modP {p : Nat} (hp : Nat.Prime p) {L : Lang}
    (h : InBHUnion InFewP L) : InModP p L :=
  (ch90_bh_modP_eq_modP hp L).mp (inBHUnion_mono (fun _ hF => ch90_fewP_subset_modP hp hF) h)

/-- **Cai–Hemachandra Boolean Hierarchy Collapse (`ch90_bh_fewP_subset_parityP`):**
`BH(FewP) ⊆ ⊕P`. -/
theorem ch90_bh_fewP_subset_parityP {L : Lang} (h : InBHUnion InFewP L) : InParityP L :=
  ch90_bh_fewP_subset_modP Nat.prime_two h

/-! ## Section 2: Exact-Counting & Majority Classes (`C=P`, `co-C=P`, `PP`, `US`) -/

/-- Exact counting polynomial time `C=P`: `L x = true` iff two `#P` functions agree on `x`
(equivalently, a `GapP` function vanishes on `x`). -/
def InCeqP (L : Lang) : Prop :=
  ∃ f g : Word → Nat, InSharpP f ∧ InSharpP g ∧ ∀ x : Word, L x = true ↔ f x = g x

/-- Complement of exact counting polynomial time `co-C=P`: `L x = true` iff two `#P` functions
differ on `x`. -/
def InCoCeqP (L : Lang) : Prop :=
  ∃ f g : Word → Nat, InSharpP f ∧ InSharpP g ∧ ∀ x : Word, L x = true ↔ f x ≠ g x

/-- Probabilistic polynomial time `PP` (GapP characterization): `L x = true` iff `g x < f x` for
two `#P` functions `f, g`. -/
def InPP (L : Lang) : Prop :=
  ∃ f g : Word → Nat, InSharpP f ∧ InSharpP g ∧ ∀ x : Word, L x = true ↔ g x < f x

/-- Unique-solution polynomial time `US` (Blass–Gurevich 1982): `L x = true` iff an oracle-free
polynomial-time verifier has *exactly one* accepting witness. -/
def InUS (L : Lang) : Prop :=
  ∃ (V : OracleProg) (T q : PolyBound),
    PolyTimeProg V T ∧ ∀ x : Word, L x = true ↔ witnessCount V q x = 1

/-- `InCoCeqP` is the exact complement class of `InCeqP`. -/
theorem inCoCeqP_iff_compl_inCeqP (L : Lang) :
    InCoCeqP L ↔ InCeqP (fun x => !L x) := by
  constructor
  · rintro ⟨f, g, hf, hg, hL⟩
    refine ⟨f, g, hf, hg, fun x => ?_⟩
    cases hLx : L x <;> simp [hLx] at hL ⊢
    · by_contra hne; exact Bool.noConfusion (hLx.symm.trans ((hL x).mpr hne))
    · exact (hL x).mp hLx
  · rintro ⟨f, g, hf, hg, hL⟩
    refine ⟨f, g, hf, hg, fun x => ?_⟩
    have hLx' := hL x
    cases hLx : L x <;>
      simp only [hLx, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        true_iff, false_iff, ne_eq, not_not] at hLx' ⊢
    · exact hLx'
    · exact hLx'

/-- `US ⊆ C=P`: checking `witnessCount V q x = 1` is an exact `#P` equality. -/
theorem ch90_us_subset_ceqP {L : Lang} (hL : InUS L) : InCeqP L := by
  obtain ⟨V, T, q, hV, hacc⟩ := hL
  exact ⟨witnessCount V q, fun _ => 1, ⟨V, T, q, hV, fun _ => rfl⟩, sharpP_const 1, hacc⟩

/-- `co-US ⊆ co-C=P`: the complement of every `US` language lies in `co-C=P`. -/
theorem ch90_coUS_subset_coCeqP {L : Lang} (hL : InUS L) : InCoCeqP (fun x => !L x) := by
  rw [inCoCeqP_iff_compl_inCeqP]
  simpa using ch90_us_subset_ceqP hL

/-- `NP ⊆ co-C=P`: checking `1 ≤ witnessCount V q x` is equivalent to `witnessCount V q x ≠ 0`. -/
theorem ch90_np_subset_coCeqP {L : Lang} (hL : InNP L) : InCoCeqP L := by
  obtain ⟨V, T, q, hV, hacc⟩ := hL
  refine ⟨witnessCount V q, fun _ => 0, ⟨V, T, q, hV, fun _ => rfl⟩, sharpP_const 0, fun x => ?_⟩
  rw [hacc x]; dsimp only; omega

/-- `FewP ⊆ co-C=P` (directly via `FewP ⊆ NP ⊆ co-C=P`). -/
theorem ch90_fewP_subset_coCeqP {L : Lang} (hL : InFewP L) : InCoCeqP L :=
  ch90_np_subset_coCeqP (inFewP_subset_inNP hL)

/-- `C=P ⊆ PP` via the quadratic identity `f = g ↔ f^2 + g^2 < 2 * f * g + 1`. -/
theorem ch90_ceqP_subset_pp {L : Lang} (hL : InCeqP L) : InPP L := by
  obtain ⟨f, g, hf, hg, hacc⟩ := hL
  refine ⟨fun x => 2 * (f x * g x) + 1, fun x => f x * f x + g x * g x,
    sharpP_add (sharpP_mul (sharpP_const 2) (sharpP_mul hf hg)) (sharpP_const 1),
    sharpP_add (sharpP_mul hf hf) (sharpP_mul hg hg), fun x => ?_⟩
  rw [hacc x]; dsimp only
  constructor
  · intro heq; rw [heq]; omega
  · intro hlt
    have hsq : ((f x : Int) - (g x : Int)) ^ 2 =
        (f x : Int) * (f x : Int) + (g x : Int) * (g x : Int) - 2 * ((f x : Int) * (g x : Int)) := by ring
    have hnn : 0 ≤ ((f x : Int) - (g x : Int)) ^ 2 := sq_nonneg _
    have hltZ : (f x : Int) * (f x : Int) + (g x : Int) * (g x : Int) <
        2 * ((f x : Int) * (g x : Int)) + 1 := by exact_mod_cast hlt
    have h0 : ((f x : Int) - (g x : Int)) ^ 2 = 0 := by omega
    have hsub : (f x : Int) - (g x : Int) = 0 := sq_eq_zero_iff.mp h0
    omega

/-- `co-C=P ⊆ PP` via the strict inequality `f ≠ g ↔ 2 * f * g < f^2 + g^2`. -/
theorem ch90_coCeqP_subset_pp {L : Lang} (hL : InCoCeqP L) : InPP L := by
  obtain ⟨f, g, hf, hg, hacc⟩ := hL
  refine ⟨fun x => f x * f x + g x * g x, fun x => 2 * (f x * g x),
    sharpP_add (sharpP_mul hf hf) (sharpP_mul hg hg),
    sharpP_mul (sharpP_const 2) (sharpP_mul hf hg), fun x => ?_⟩
  rw [hacc x]; dsimp only
  constructor
  · intro hne
    have hneZ : (f x : Int) - (g x : Int) ≠ 0 := by omega
    have hpos : 0 < ((f x : Int) - (g x : Int)) ^ 2 := by positivity
    have hsq : ((f x : Int) - (g x : Int)) ^ 2 =
        (f x : Int) * (f x : Int) + (g x : Int) * (g x : Int) - 2 * ((f x : Int) * (g x : Int)) := by ring
    have hltZ : 2 * ((f x : Int) * (g x : Int)) <
        (f x : Int) * (f x : Int) + (g x : Int) * (g x : Int) := by omega
    exact_mod_cast hltZ
  · intro hlt heq; rw [heq] at hlt; omega

/-! ### Parity-Signed `#P` Realization of `∏_{m=1}^{b(n)} (#W - m)` (`FewP ⊆ C=P`) -/

/-- Step program counting `true` bits of a word in unary: `acc = pairWord cnt rem`. -/
def countTrueStep : OracleProg :=
  let acc := OracleProg.snd .id
  let cnt := OracleProg.fst acc
  let rem := OracleProg.snd acc
  .ite (.isNil rem) acc
    (.pair (.ite (.head rem) (.cons true cnt) cnt) (.tail rem))

/-- Oracle-free `OracleProg` returning `List.replicate (w.count true) true`. -/
def countTrueProg : OracleProg :=
  .fst (.iter .id (.pair (.const []) .id) countTrueStep)

/-- `countTrueProg` is oracle-free. -/
theorem countTrueProg_isOracleFree : countTrueProg.isOracleFree = true := rfl

/-- `countTrueProg` runs in polynomial time. -/
theorem polyTimeProg_countTrueProg : ∃ T, PolyTimeProg countTrueProg T := by
  obtain ⟨Tst, hst⟩ : ∃ Ts, PolyTimeProg countTrueStep Ts := by
    obtain ⟨Tid, hid⟩ := polyTimeProg_id
    obtain ⟨Tacc, hacc⟩ := polyTimeProg_snd hid
    obtain ⟨Tc, hc⟩ := polyTimeProg_fst hacc
    obtain ⟨Tr, hr⟩ := polyTimeProg_snd hacc
    obtain ⟨Tni, hni⟩ := polyTimeProg_isNil hr
    obtain ⟨Th, hh⟩ := polyTimeProg_head hr
    obtain ⟨Ttl, htl⟩ := polyTimeProg_tail hr
    obtain ⟨Tcs, hcs⟩ := polyTimeProg_cons true hc
    obtain ⟨Tc', hc'⟩ := polyTimeProg_ite hh hcs hc
    obtain ⟨Tp, hp⟩ := polyTimeProg_pair hc' htl
    exact polyTimeProg_ite hni hacc hp
  let inB : PolyBound := (PolyBound.linear.scale 5).add (PolyBound.const 10)
  let Sb : PolyBound := Tst.comp inB
  let perIt : PolyBound := Sb.add ((PolyBound.linear.scale 5).add (PolyBound.const 14))
  let itB : PolyBound := ((PolyBound.linear.scale 6).add (PolyBound.linear.mul perIt)).add (PolyBound.const 10)
  refine ⟨(itB.scale 4).add (PolyBound.const 10), countTrueProg_isOracleFree, fun z => ?_⟩
  have hstepInv : ∀ acc : Word,
      (fstWord acc).length + (sndWord acc).length ≤ z.length →
      acc.length ≤ 2 * z.length + 4 →
      (runProg countTrueStep emptyOracle (pairWord z acc)).steps ≤ Sb.eval z.length ∧
      (fstWord (runProg countTrueStep emptyOracle (pairWord z acc)).val).length +
        (sndWord (runProg countTrueStep emptyOracle (pairWord z acc)).val).length ≤ z.length ∧
      (runProg countTrueStep emptyOracle (pairWord z acc)).val.length ≤ 2 * z.length + 4 := by
    intro acc hsum hlen
    have hpL : (pairWord z acc).length ≤ inB.eval z.length := by
      rw [pairWord_length]
      have ha := PolyBound.le_eval_add (PolyBound.linear.scale 5) (PolyBound.const 10) z.length
      simp only [PolyBound.eval_scale, PolyBound.eval_linear, PolyBound.eval_const] at ha
      dsimp only [inB]; omega
    have hS := Nat.le_trans (hst.2 _)
      (Nat.le_trans (Tst.eval_mono hpL) (PolyBound.le_eval_comp Tst inB z.length))
    refine ⟨hS, ?_⟩
    simp only [countTrueStep, runProg, sndWord_pairWord]
    cases hr : sndWord acc with
    | nil =>
        simp only [List.isEmpty_nil, wordToBool_singleton, ↓reduceIte]
        exact ⟨hsum, hlen⟩
    | cons b bs =>
        rw [hr, List.length_cons] at hsum
        simp only [List.isEmpty_cons, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte,
          List.headD_cons, List.tail_cons]
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
          pairWord_length, List.length_cons] <;> omega
  have hiterB : ∀ (k : Nat) (acc : ProgResult),
      (fstWord acc.val).length + (sndWord acc.val).length ≤ z.length →
      acc.val.length ≤ 2 * z.length + 4 →
      (runIter (runProg countTrueStep emptyOracle) z k acc).steps ≤
        acc.steps + k * (Sb.eval z.length + 4 * z.length + 7) := by
    intro k; induction k with
    | zero => intro _ _ _; simp [runIter]
    | succ k ihk =>
        intro acc hs hl
        obtain ⟨hS, hs', hl'⟩ := hstepInv acc.val hs hl
        have hrec := ihk ⟨(runProg countTrueStep emptyOracle (pairWord z acc.val)).val,
          acc.steps + (runProg countTrueStep emptyOracle (pairWord z acc.val)).steps +
            2 * z.length + acc.val.length + 3,
          acc.queries ++ (runProg countTrueStep emptyOracle (pairWord z acc.val)).queries⟩ hs' hl'
        have hm : (k + 1) * (Sb.eval z.length + 4 * z.length + 7) =
            k * (Sb.eval z.length + 4 * z.length + 7) + (Sb.eval z.length + 4 * z.length + 7) := by
          rw [Nat.add_mul, Nat.one_mul]
        dsimp only [runIter] at hrec ⊢; omega
  let iterP : OracleProg := .iter .id (.pair (.const []) .id) countTrueStep
  have hiterSteps : (runProg iterP emptyOracle z).steps ≤ itB.eval z.length := by
    have hres := hiterB z.length
      ⟨pairWord [] z, (z.length + 1) + ((1 + (z.length + 1)) + 2 * 0 + z.length + 3) + 1, []⟩
      (by simp [fstWord_pairWord, sndWord_pairWord])
      (by simp only [pairWord_length, List.length_nil]; omega)
    have hper : Sb.eval z.length + 4 * z.length + 7 ≤ perIt.eval z.length := by
      have hp1 := PolyBound.le_eval_add Sb ((PolyBound.linear.scale 5).add (PolyBound.const 14)) z.length
      have hp2 := PolyBound.le_eval_add (PolyBound.linear.scale 5) (PolyBound.const 14) z.length
      simp only [PolyBound.eval_scale, PolyBound.eval_linear, PolyBound.eval_const] at hp1 hp2
      dsimp only [perIt]; omega
    have hloop : z.length * (Sb.eval z.length + 4 * z.length + 7) ≤
        (PolyBound.linear.mul perIt).eval z.length := by
      simp only [PolyBound.eval_mul, PolyBound.eval_linear]; exact Nat.mul_le_mul (by omega) hper
    have ha1 := PolyBound.le_eval_add (PolyBound.linear.scale 6) (PolyBound.linear.mul perIt) z.length
    have ha2 := PolyBound.le_eval_add ((PolyBound.linear.scale 6).add (PolyBound.linear.mul perIt))
      (PolyBound.const 10) z.length
    simp only [PolyBound.eval_scale, PolyBound.eval_linear, PolyBound.eval_const] at ha1 ha2
    have heq : (runProg iterP emptyOracle z).steps =
        (runIter (runProg countTrueStep emptyOracle) z z.length
          ⟨pairWord [] z, (z.length + 1) + ((1 + (z.length + 1)) + 2 * 0 + z.length + 3) + 1, []⟩).steps := by
      simp [iterP, runProg]
    rw [heq]; dsimp only [itB] at hres ⊢; omega
  have hvalLe := runProg_val_length_le_steps iterP emptyOracle z
  have hfin : (runProg countTrueProg emptyOracle z).steps ≤ 2 * itB.eval z.length + 1 := by
    change (runProg (.fst iterP) emptyOracle z).steps ≤ _; simp only [runProg]; omega
  have ha := PolyBound.le_eval_add (itB.scale 4) (PolyBound.const 10) z.length
  simp only [PolyBound.eval_scale, PolyBound.eval_const] at ha; omega

/-- Exact specification of `countTrueProg`: returns `List.replicate (w.count true) true`. -/
theorem runProg_countTrueProg_val (w : Word) :
    (runProg countTrueProg emptyOracle w).val = List.replicate (w.count true) true := by
  have hinv : ∀ (k : Nat) (c : Nat) (rem : Word), rem.length ≤ k →
      (runIter (runProg countTrueStep emptyOracle) w k
        ⟨pairWord (List.replicate c true) rem, 1, []⟩).val =
      pairWord (List.replicate (c + rem.count true) true) [] := by
    intro k; induction k with
    | zero =>
        intro c rem hle
        cases rem with
        | nil => simp [runIter]
        | cons _ _ => simp at hle
    | succ k ih =>
        intro c rem hle
        cases rem with
        | nil =>
            have hst : (runProg countTrueStep emptyOracle
                (pairWord w (pairWord (List.replicate c true) []))).val =
                pairWord (List.replicate c true) [] := by
              simp [countTrueStep, runProg, sndWord_pairWord]
            dsimp only [runIter]
            apply Eq.trans (runIter_val_congr_acc (runProg countTrueStep emptyOracle) w k _
              ⟨pairWord (List.replicate c true) [], 1, []⟩ ?_)
            · simpa using ih c [] (Nat.zero_le _)
            · exact hst
        | cons b bs =>
            cases b
            · have hst : (runProg countTrueStep emptyOracle
                  (pairWord w (pairWord (List.replicate c true) (false :: bs)))).val =
                  pairWord (List.replicate c true) bs := by
                simp [countTrueStep, runProg, fstWord_pairWord, sndWord_pairWord]
              dsimp only [runIter]
              apply Eq.trans (runIter_val_congr_acc (runProg countTrueStep emptyOracle) w k _
                ⟨pairWord (List.replicate c true) bs, 1, []⟩ ?_)
              · simpa [List.count_cons] using ih c bs (by simp at hle; omega)
              · exact hst
            · have hst : (runProg countTrueStep emptyOracle
                  (pairWord w (pairWord (List.replicate c true) (true :: bs)))).val =
                  pairWord (List.replicate (c + 1) true) bs := by
                simp [countTrueStep, runProg, fstWord_pairWord, sndWord_pairWord, List.replicate_succ]
              dsimp only [runIter]
              apply Eq.trans (runIter_val_congr_acc (runProg countTrueStep emptyOracle) w k _
                ⟨pairWord (List.replicate (c + 1) true) bs, 1, []⟩ ?_)
              · have hrec := ih (c + 1) bs (by simp at hle; omega)
                simpa [List.count_cons, Nat.add_assoc, Nat.add_comm 1] using hrec
              · exact hst
  have hcongr : ∀ s qs,
      (runIter (runProg countTrueStep emptyOracle) w w.length ⟨pairWord [] w, s, qs⟩).val =
      (runIter (runProg countTrueStep emptyOracle) w w.length ⟨pairWord (List.replicate 0 true) w, 1, []⟩).val :=
    fun _ _ => runIter_val_congr_acc _ w w.length _ _ rfl
  simp only [countTrueProg, runProg]
  rw [hcongr, hinv w.length 0 w le_rfl, fstWord_pairWord, Nat.zero_add]

/-- Among `m`-bit words, exactly `m` words have Hamming weight (`count true`) equal to `1`. -/
theorem card_filter_count_true_eq_one (m : Nat) :
    ((fixedLenWords m).filter (fun u => decide (u.count true = 1))).card = m := by
  induction m with
  | zero => simp [fixedLenWords]
  | succ m ih =>
      have hfilt :
          (fixedLenWords (m + 1)).filter (fun u => decide (u.count true = 1)) =
          (fixedLenWords (m + 1)).filter (fun u =>
            if u.headD false then u.tail == List.replicate m false
            else decide (u.tail.count true = 1)) := by
        refine Finset.filter_congr fun u hu => ?_
        have hlen : u.length = m + 1 := mem_fixedLenWords.mp hu
        cases u with
        | nil => simp at hlen
        | cons b bs =>
            have hbsLen : bs.length = m := by simp at hlen; omega
            cases b
            · simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
                List.count_cons, beq_iff_eq, Nat.add_zero]
              exact Iff.rfl
            · simp only [List.headD_cons, ↓reduceIte, List.tail_cons, List.count_cons, beq_self_eq_true,
                Nat.add_eq_right]
              have h0 : bs.count true = 0 ↔ bs = List.replicate m false := by
                rw [List.count_eq_zero]
                constructor
                · intro hnt
                  apply List.ext_getElem (by simp [hbsLen])
                  intro i hi1 hi2
                  simp only [List.getElem_replicate]
                  cases hbi : bs[i]
                  · rfl
                  · exfalso; exact hnt (hbi ▸ List.getElem_mem hi1)
                · rintro rfl; simp
              by_cases hc : bs.count true = 0
              · rw [h0.mp hc]; simp [List.count_replicate]
              · have hne : bs ≠ List.replicate m false := fun h => hc (h0.mpr h)
                simp [hc, beq_eq_false_iff_ne.mpr hne]
      rw [hfilt,
        card_filter_fixedLenWords_cons m (fun v => decide (v.count true = 1))
          (fun v => v == List.replicate m false),
        ih, card_filter_allZeros]

/-- Single-slot verifier for the `m`-th factor `(#W - m)` of `∏_{m=1}^{B} (#W - m)`.
Input: `pairWord x (pairWord uQ (pairWord uB (pairWord uM seg)))` with `seg.length = 1 + |uQ| + |uB|`.
Tag `false` (`+1` sign): `V(x, w)` and `mPart` all zeros (`#W` choices).
Tag `true` (`-1` sign): `wPart` all zeros and `mPart` one-hot in first `m = |uM|` bits (`m` choices). -/
def gapSlotCheckProg (V : OracleProg) : OracleProg :=
  let x := OracleProg.fst .id
  let uQ := OracleProg.fst (.snd .id)
  let uB := OracleProg.fst (.snd (.snd .id))
  let uM := OracleProg.fst (.snd (.snd (.snd .id)))
  let seg := OracleProg.snd (.snd (.snd (.snd .id)))
  let tag := OracleProg.head seg
  let body := OracleProg.tail seg
  let uBodyLen := OracleProg.append uQ uB
  let lenOk := OracleProg.eqWord (.lenUnary body) (.lenUnary uBodyLen)
  let wPart := OracleProg.take uQ body
  let mPart := OracleProg.drop uQ body
  let posBranch := OracleProg.andB (.comp V (.pair x wPart)) (.eqWord mPart (.zeros mPart))
  let mPref := OracleProg.take uM mPart
  let mSuff := OracleProg.drop uM mPart
  let oneHot := OracleProg.andB
    (.eqWord (.comp countTrueProg mPref) (.const [true]))
    (.eqWord mSuff (.zeros mSuff))
  let negBranch := OracleProg.andB (.eqWord wPart (.zeros wPart)) oneHot
  .andB lenOk (.ite tag negBranch posBranch)

/-- `gapSlotCheckProg V` is oracle-free whenever `V` is oracle-free. -/
theorem gapSlotCheckProg_isOracleFree {V : OracleProg} (hV : V.isOracleFree = true) :
    (gapSlotCheckProg V).isOracleFree = true := by
  simp [gapSlotCheckProg, OracleProg.isOracleFree, hV, countTrueProg_isOracleFree]

/-- `gapSlotCheckProg V` runs in polynomial time whenever `V` does. -/
theorem polyTimeProg_gapSlotCheckProg {V : OracleProg} {TV : PolyBound} (hV : PolyTimeProg V TV) :
    ∃ T, PolyTimeProg (gapSlotCheckProg V) T := by
  obtain ⟨Tid, hid⟩ := polyTimeProg_id
  obtain ⟨Tx, hx⟩ := polyTimeProg_fst hid
  obtain ⟨Ts1, hs1⟩ := polyTimeProg_snd hid
  obtain ⟨TuQ, huQ⟩ := polyTimeProg_fst hs1
  obtain ⟨Ts2, hs2⟩ := polyTimeProg_snd hs1
  obtain ⟨TuB, huB⟩ := polyTimeProg_fst hs2
  obtain ⟨Ts3, hs3⟩ := polyTimeProg_snd hs2
  obtain ⟨TuM, huM⟩ := polyTimeProg_fst hs3
  obtain ⟨Tsg, hsg⟩ := polyTimeProg_snd hs3
  obtain ⟨Ttg, htg⟩ := polyTimeProg_head hsg
  obtain ⟨Tbd, hbd⟩ := polyTimeProg_tail hsg
  obtain ⟨Tubl, hubl⟩ := polyTimeProg_append huQ huB
  obtain ⟨Tl1, hl1⟩ := polyTimeProg_lenUnary hbd
  obtain ⟨Tl2, hl2⟩ := polyTimeProg_lenUnary hubl
  obtain ⟨Tlok, hlok⟩ := polyTimeProg_eqWord hl1 hl2
  obtain ⟨Twp, hwp⟩ := polyTimeProg_take huQ hbd
  obtain ⟨Tmp, hmp⟩ := polyTimeProg_drop huQ hbd
  obtain ⟨Tpx, hpx⟩ := polyTimeProg_pair hx hwp
  obtain ⟨Tv, hv⟩ := polyTimeProg_comp hV hpx
  obtain ⟨Tzm, hzm⟩ := polyTimeProg_zeros hmp
  obtain ⟨Tem, hem⟩ := polyTimeProg_eqWord hmp hzm
  obtain ⟨Tpos, hpos⟩ := polyTimeProg_andB hv hem
  obtain ⟨Tmpr, hmpr⟩ := polyTimeProg_take huM hmp
  obtain ⟨Tmsf, hmsf⟩ := polyTimeProg_drop huM hmp
  obtain ⟨Tct, hct⟩ := polyTimeProg_countTrueProg
  obtain ⟨Tcm, hcm⟩ := polyTimeProg_comp hct hmpr
  obtain ⟨T1, h1⟩ := polyTimeProg_const [true]
  obtain ⟨Te1, he1⟩ := polyTimeProg_eqWord hcm h1
  obtain ⟨Tzs, hzs⟩ := polyTimeProg_zeros hmsf
  obtain ⟨Tes, hes⟩ := polyTimeProg_eqWord hmsf hzs
  obtain ⟨Toh, hoh⟩ := polyTimeProg_andB he1 hes
  obtain ⟨Tzw, hzw⟩ := polyTimeProg_zeros hwp
  obtain ⟨Tew, hew⟩ := polyTimeProg_eqWord hwp hzw
  obtain ⟨Tneg, hneg⟩ := polyTimeProg_andB hew hoh
  obtain ⟨Tite, hite⟩ := polyTimeProg_ite htg hneg hpos
  exact polyTimeProg_andB hlok hite

/-- Exact counts of tag=`false` and tag=`true` accepting segments for `gapSlotCheckProg V` on
`(1 + qn + B)`-bit words equal `witnessCount V q x` and `m`, respectively (for `m ≤ B`). -/
theorem card_filter_gapSlotCheckProg (V : OracleProg) (q : PolyBound) (x uQ uB uM : Word)
    (huQ : uQ.length = q.eval x.length) (hmB : uM.length ≤ uB.length) :
    ((fixedLenWords (q.eval x.length + uB.length)).filter (fun body =>
      wordToBool (runProg (gapSlotCheckProg V) emptyOracle
        (pairWord x (pairWord uQ (pairWord uB (pairWord uM (false :: body)))))).val)).card =
      witnessCount V q x ∧
    ((fixedLenWords (q.eval x.length + uB.length)).filter (fun body =>
      wordToBool (runProg (gapSlotCheckProg V) emptyOracle
        (pairWord x (pairWord uQ (pairWord uB (pairWord uM (true :: body)))))).val)).card =
      uM.length := by
  constructor
  · have hfilt :
        (fixedLenWords (q.eval x.length + uB.length)).filter (fun body =>
          wordToBool (runProg (gapSlotCheckProg V) emptyOracle
            (pairWord x (pairWord uQ (pairWord uB (pairWord uM (false :: body)))))).val) =
        (fixedLenWords (q.eval x.length + uB.length)).filter (fun body =>
          accepts V x (body.take (q.eval x.length)) &&
            (body.drop (q.eval x.length) == List.replicate uB.length false)) := by
      refine Finset.filter_congr fun body hbody => ?_
      have hlen : body.length = q.eval x.length + uB.length := mem_fixedLenWords.mp hbody
      simp only [gapSlotCheckProg, runProg, fstWord_pairWord, sndWord_pairWord,
        List.headD_cons, List.tail_cons, List.length_append, huQ, hlen, beq_self_eq_true,
        wordToBool_singleton, Bool.true_and, Bool.false_eq_true, ↓reduceIte, accepts, acceptsRel,
        List.length_drop, Nat.add_sub_cancel_left]
    rw [hfilt, card_filter_padZeros (q.eval x.length) uB.length (fun w => accepts V x w)]
    rfl
  · have hfilt :
        (fixedLenWords (q.eval x.length + uB.length)).filter (fun body =>
          wordToBool (runProg (gapSlotCheckProg V) emptyOracle
            (pairWord x (pairWord uQ (pairWord uB (pairWord uM (true :: body)))))).val) =
        (fixedLenWords (q.eval x.length + uB.length)).filter (fun body =>
          (body.take (q.eval x.length) == List.replicate (q.eval x.length) false) &&
          ((List.replicate ((body.drop (q.eval x.length)).take uM.length |>.count true) true == [true]) &&
            ((body.drop (q.eval x.length)).drop uM.length ==
              List.replicate (uB.length - uM.length) false))) := by
      refine Finset.filter_congr fun body hbody => ?_
      have hlen : body.length = q.eval x.length + uB.length := mem_fixedLenWords.mp hbody
      have htkL : (body.take (q.eval x.length)).length = q.eval x.length := by
        simp [List.length_take, hlen]
      have hdrL : (body.drop (q.eval x.length)).length = uB.length := by
        simp [List.length_drop, hlen]
      simp only [gapSlotCheckProg, runProg, fstWord_pairWord, sndWord_pairWord,
        List.headD_cons, List.tail_cons, List.length_append, huQ, hlen, beq_self_eq_true,
        wordToBool_singleton, Bool.true_and, ↓reduceIte, htkL, runProg_countTrueProg_val,
        List.length_drop, hdrL]
    rw [hfilt,
      card_filter_fixedLenWords_mul (q.eval x.length) uB.length
        (fun u => u == List.replicate (q.eval x.length) false)
        (fun v => (List.replicate ((v.take uM.length).count true) true == [true]) &&
          (v.drop uM.length == List.replicate (uB.length - uM.length) false)),
      card_filter_allZeros, Nat.one_mul]
    let padB := uB.length - uM.length
    have hsplit : uB.length = uM.length + padB := (Nat.add_sub_of_le hmB).symm
    change ((fixedLenWords uB.length).filter (fun v =>
      (List.replicate ((v.take uM.length).count true) true == [true]) &&
      (v.drop uM.length == List.replicate padB false))).card = _
    rw [hsplit,
      card_filter_padZeros uM.length padB
        (fun r => List.replicate (r.count true) true == [true])]
    have heq : (fixedLenWords uM.length).filter (fun r => List.replicate (r.count true) true == [true]) =
        (fixedLenWords uM.length).filter (fun r => decide (r.count true = 1)) := by
      refine Finset.filter_congr fun r _ => ?_
      have hiff : List.replicate (r.count true) true = [true] ↔ r.count true = 1 := by
        constructor
        · intro h; have := congrArg List.length h; simpa using this
        · intro h; rw [h]; rfl
      by_cases hc : r.count true = 1
      · simp [hc]
      · simp [hc, beq_eq_false_iff_ne.mpr (mt hiff.mp hc)]
    rw [heq, card_filter_count_true_eq_one]

/-- Loop step checking one slot of the parity-signed product `∏_{m=1}^{B} (#W - m)`.
Outer input: `env = pairWord x (pairWord uQ (pairWord uB w))`.
Accumulator: `acc = pairWord ok (pairWord par (pairWord uM rem))`. -/
def gapProductStep (V : OracleProg) : OracleProg :=
  let env := OracleProg.fst .id
  let acc := OracleProg.snd .id
  let x := OracleProg.fst env
  let uQ := OracleProg.fst (.snd env)
  let uB := OracleProg.fst (.snd (.snd env))
  let ok := OracleProg.fst acc
  let par := OracleProg.fst (.snd acc)
  let uM := OracleProg.fst (.snd (.snd acc))
  let rem := OracleProg.snd (.snd (.snd acc))
  let uSegLen := OracleProg.cons true (.append uQ uB)
  let seg := OracleProg.take uSegLen rem
  let rem' := OracleProg.drop uSegLen rem
  let tag := OracleProg.head seg
  let slotOk := OracleProg.comp (gapSlotCheckProg V)
    (.pair x (.pair uQ (.pair uB (.pair uM seg))))
  let par' := OracleProg.ite tag (.notB par) par
  .ite ok (.pair slotOk (.pair par' (.pair (.cons true uM) rem'))) acc

/-- `gapProductStep V` is oracle-free whenever `V` is oracle-free. -/
theorem gapProductStep_isOracleFree {V : OracleProg} (hV : V.isOracleFree = true) :
    (gapProductStep V).isOracleFree = true := by
  simp [gapProductStep, OracleProg.isOracleFree, gapSlotCheckProg_isOracleFree hV]

/-- `gapProductStep V` runs in polynomial time whenever `V` does. -/
theorem polyTimeProg_gapProductStep {V : OracleProg} {TV : PolyBound} (hV : PolyTimeProg V TV) :
    ∃ T, PolyTimeProg (gapProductStep V) T := by
  obtain ⟨Tid, hid⟩ := polyTimeProg_id
  obtain ⟨Tenv, henv⟩ := polyTimeProg_fst hid
  obtain ⟨Tacc, hacc⟩ := polyTimeProg_snd hid
  obtain ⟨Tx, hx⟩ := polyTimeProg_fst henv
  obtain ⟨Te1, he1⟩ := polyTimeProg_snd henv
  obtain ⟨TuQ, huQ⟩ := polyTimeProg_fst he1
  obtain ⟨Te2, he2⟩ := polyTimeProg_snd he1
  obtain ⟨TuB, huB⟩ := polyTimeProg_fst he2
  obtain ⟨Tok, hok⟩ := polyTimeProg_fst hacc
  obtain ⟨Ta1, ha1⟩ := polyTimeProg_snd hacc
  obtain ⟨Tpr, hpr⟩ := polyTimeProg_fst ha1
  obtain ⟨Ta2, ha2⟩ := polyTimeProg_snd ha1
  obtain ⟨TuM, huM⟩ := polyTimeProg_fst ha2
  obtain ⟨Trm, hrm⟩ := polyTimeProg_snd ha2
  obtain ⟨Tqb, hqb⟩ := polyTimeProg_append huQ huB
  obtain ⟨Tsl, hsl⟩ := polyTimeProg_cons true hqb
  obtain ⟨Tsg, hsg⟩ := polyTimeProg_take hsl hrm
  obtain ⟨Trm', hrm'⟩ := polyTimeProg_drop hsl hrm
  obtain ⟨Ttg, htg⟩ := polyTimeProg_head hsg
  obtain ⟨Tgsc, hgsc⟩ := polyTimeProg_gapSlotCheckProg hV
  obtain ⟨Tp1, hp1⟩ := polyTimeProg_pair huM hsg
  obtain ⟨Tp2, hp2⟩ := polyTimeProg_pair huB hp1
  obtain ⟨Tp3, hp3⟩ := polyTimeProg_pair huQ hp2
  obtain ⟨Tp4, hp4⟩ := polyTimeProg_pair hx hp3
  obtain ⟨Tsok, hsok⟩ := polyTimeProg_comp hgsc hp4
  obtain ⟨Tnp, hnp⟩ := polyTimeProg_notB hpr
  obtain ⟨Tpr', hpr'⟩ := polyTimeProg_ite htg hnp hpr
  obtain ⟨TuM', huM'⟩ := polyTimeProg_cons true huM
  obtain ⟨Tq1, hq1⟩ := polyTimeProg_pair huM' hrm'
  obtain ⟨Tq2, hq2⟩ := polyTimeProg_pair hpr' hq1
  obtain ⟨Tq3, hq3⟩ := polyTimeProg_pair hsok hq2
  exact polyTimeProg_ite hok hq3 hacc

/-- Full parity-filtered verifier for `∏_{m=1}^{b(|x|)} (#W - m)`: when `targetPar = false`,
counts even-parity (`+1`) tuples; when `targetPar = true`, counts odd-parity (`-1`) tuples. -/
def gapProductVerifier (V : OracleProg) (q b : PolyBound) (targetPar : Bool) : OracleProg :=
  let x := OracleProg.fst .id
  let w := OracleProg.snd .id
  let uQ := OracleProg.comp (polyUnaryProg q) x
  let uB := OracleProg.comp (polyUnaryProg b) x
  let env := OracleProg.pair x (.pair uQ (.pair uB w))
  let initAcc := OracleProg.pair (.const [true])
    (.pair (.const [false]) (.pair (.const [true]) (.snd (.snd (.snd .id)))))
  let res := OracleProg.comp (.iter (.fst (.snd (.snd .id))) initAcc (gapProductStep V)) env
  let resOk := OracleProg.fst res
  let resPar := OracleProg.fst (.snd res)
  let resRem := OracleProg.snd (.snd (.snd res))
  let parMatch := OracleProg.eqWord resPar (.const [targetPar])
  let remZero := OracleProg.eqWord resRem (.zeros resRem)
  .ite (.isPair .id) (.andB resOk (.andB parMatch remZero)) (.const [false])

/-- Polynomial witness length bound `b(n) * (1 + q(n) + b(n))` for `gapProductVerifier`. -/
def gapProductWitnessLen (q b : PolyBound) : PolyBound :=
  b.mul ((PolyBound.const 1).add (q.add b))

/-- `gapProductVerifier V q b targetPar` runs in polynomial time whenever `V` does. -/
theorem polyTimeProg_gapProductVerifier {V : OracleProg} {TV : PolyBound} (hV : PolyTimeProg V TV)
    (q b : PolyBound) (targetPar : Bool) :
    ∃ T, PolyTimeProg (gapProductVerifier V q b targetPar) T := by
  obtain ⟨Tstep, hstep⟩ := polyTimeProg_gapProductStep hV
  obtain ⟨Tid, hid⟩ := polyTimeProg_id
  obtain ⟨Tip, hip⟩ := polyTimeProg_isPair hid
  obtain ⟨Tx, hx⟩ := polyTimeProg_fst hid
  obtain ⟨Tw, hw⟩ := polyTimeProg_snd hid
  obtain ⟨Tq, hq⟩ := polyTimeProg_polyUnaryProg q
  obtain ⟨Tb, hb⟩ := polyTimeProg_polyUnaryProg b
  obtain ⟨TuQ, huQ⟩ := polyTimeProg_comp hq hx
  obtain ⟨TuB, huB⟩ := polyTimeProg_comp hb hx
  obtain ⟨Te1, he1⟩ := polyTimeProg_pair huB hw
  obtain ⟨Te2, he2⟩ := polyTimeProg_pair huQ he1
  obtain ⟨Tenv, henv⟩ := polyTimeProg_pair hx he2
  let initAccP : OracleProg := .pair (.const [true])
    (.pair (.const [false]) (.pair (.const [true]) (.snd (.snd (.snd .id)))))
  let iterP : OracleProg := .iter (.fst (.snd (.snd .id))) initAccP (gapProductStep V)
  have hiterPoly : ∃ Titer, PolyTimeProg iterP Titer := by
    obtain ⟨Ts1, hs1⟩ := polyTimeProg_snd hid
    obtain ⟨Ts2, hs2⟩ := polyTimeProg_snd hs1
    obtain ⟨TbP, hbP⟩ := polyTimeProg_fst hs2
    obtain ⟨Ts3, hs3⟩ := polyTimeProg_snd hs2
    obtain ⟨Tct, hct⟩ := polyTimeProg_const [true]
    obtain ⟨Tcf, hcf⟩ := polyTimeProg_const [false]
    obtain ⟨Ti1, hi1⟩ := polyTimeProg_pair hct hs3
    obtain ⟨Ti2, hi2⟩ := polyTimeProg_pair hcf hi1
    obtain ⟨TiP, hiP⟩ := polyTimeProg_pair hct hi2
    let inB : PolyBound := (PolyBound.linear.scale 8).add (PolyBound.const 20)
    let Sb : PolyBound := Tstep.comp inB
    let perIt : PolyBound := Sb.add ((PolyBound.linear.scale 8).add (PolyBound.const 26))
    let totB : PolyBound := ((TbP.add TiP).add (PolyBound.linear.mul perIt)).add (PolyBound.const 10)
    have hOF : iterP.isOracleFree = true := by
      simp [iterP, initAccP, OracleProg.isOracleFree, gapProductStep_isOracleFree hV.1]
    refine ⟨totB, hOF, fun env => ?_⟩
    have hstepInv : ∀ (j : Nat) (acc : Word),
        (fstWord (sndWord acc)).length ≤ 1 →
        (fstWord (sndWord (sndWord acc))).length ≤ j + 1 →
        (sndWord (sndWord (sndWord acc))).length ≤ env.length →
        acc.length ≤ 2 * (j + 1) + env.length + 14 →
        j ≤ env.length →
        (runProg (gapProductStep V) emptyOracle (pairWord env acc)).steps ≤ Sb.eval env.length ∧
        (fstWord (sndWord (runProg (gapProductStep V) emptyOracle (pairWord env acc)).val)).length ≤ 1 ∧
        (fstWord (sndWord (sndWord (runProg (gapProductStep V) emptyOracle (pairWord env acc)).val))).length ≤ j + 2 ∧
        (sndWord (sndWord (sndWord (runProg (gapProductStep V) emptyOracle
          (pairWord env acc)).val))).length ≤ env.length ∧
        (runProg (gapProductStep V) emptyOracle (pairWord env acc)).val.length ≤ 2 * (j + 2) + env.length + 14 := by
      intro j acc hpL hmL hrL haL hjL
      have hpairL : (pairWord env acc).length ≤ inB.eval env.length := by
        rw [pairWord_length]
        have ha := PolyBound.le_eval_add (PolyBound.linear.scale 8) (PolyBound.const 20) env.length
        simp only [PolyBound.eval_scale, PolyBound.eval_linear, PolyBound.eval_const] at ha
        dsimp only [inB]; omega
      have hS := Nat.le_trans (hstep.2 _)
        (Nat.le_trans (Tstep.eval_mono hpairL) (PolyBound.le_eval_comp Tstep inB env.length))
      refine ⟨hS, ?_⟩
      have hlen1 : ∀ z, (runProg (gapSlotCheckProg V) emptyOracle z).val.length = 1 :=
        fun z => by simp [gapSlotCheckProg, runProg]
      have hvalEq : (runProg (gapProductStep V) emptyOracle (pairWord env acc)).val =
          if wordToBool (fstWord acc) = true then
            let uQ := fstWord (sndWord env)
            let uB := fstWord (sndWord (sndWord env))
            let rem := sndWord (sndWord (sndWord acc))
            let seg := rem.take (uQ.length + uB.length + 1)
            let slotOk := (runProg (gapSlotCheckProg V) emptyOracle
              (pairWord (fstWord env) (pairWord uQ (pairWord uB
                (pairWord (fstWord (sndWord (sndWord acc))) seg))))).val
            let nextPar := if seg.headD false = true then
              [!wordToBool (fstWord (sndWord acc))] else fstWord (sndWord acc)
            pairWord slotOk (pairWord nextPar
              (pairWord (true :: fstWord (sndWord (sndWord acc))) (rem.drop (uQ.length + uB.length + 1))))
          else acc := by
        simp only [gapProductStep, runProg, fstWord_pairWord, sndWord_pairWord,
          wordToBool_singleton, List.length_cons, List.length_append]
        split_ifs <;> rfl
      rw [hvalEq]
      split_ifs
      · have hpar1 : ∀ b : Bool,
            (if b = true then [!wordToBool (fstWord (sndWord acc))]
             else fstWord (sndWord acc)).length ≤ 1 := by
          intro b; cases b <;> simp [hpL]
        have hpar' := hpar1 (((sndWord (sndWord (sndWord acc))).take
          ((fstWord (sndWord env)).length + (fstWord (sndWord (sndWord env))).length + 1)).headD false)
        simp only [fstWord_pairWord, sndWord_pairWord, pairWord_length, hlen1, List.length_cons,
          List.length_drop]
        omega
      · exact ⟨hpL, by omega, hrL, by omega⟩
    have hiterB : ∀ (k j : Nat) (acc : ProgResult),
        j + k ≤ env.length →
        (fstWord (sndWord acc.val)).length ≤ 1 →
        (fstWord (sndWord (sndWord acc.val))).length ≤ j + 1 →
        (sndWord (sndWord (sndWord acc.val))).length ≤ env.length →
        acc.val.length ≤ 2 * (j + 1) + env.length + 14 →
        (runIter (runProg (gapProductStep V) emptyOracle) env k acc).steps ≤
          acc.steps + k * (Sb.eval env.length + 5 * env.length + 20) := by
      intro k; induction k with
      | zero => intro _ _ _ _ _ _ _; simp [runIter]
      | succ k ihk =>
          intro j acc hjk hpL hmL hrL haL
          obtain ⟨hS, hp', hm', hr', ha'⟩ := hstepInv j acc.val hpL hmL hrL haL (by omega)
          have hrec := ihk (j + 1)
            ⟨(runProg (gapProductStep V) emptyOracle (pairWord env acc.val)).val,
              acc.steps + (runProg (gapProductStep V) emptyOracle (pairWord env acc.val)).steps +
                2 * env.length + acc.val.length + 3,
              acc.queries ++ (runProg (gapProductStep V) emptyOracle (pairWord env acc.val)).queries⟩
            (by omega) hp' hm' hr' ha'
          have hm : (k + 1) * (Sb.eval env.length + 5 * env.length + 20) =
              k * (Sb.eval env.length + 5 * env.length + 20) + (Sb.eval env.length + 5 * env.length + 20) := by
            rw [Nat.add_mul, Nat.one_mul]
          dsimp only [runIter] at hrec ⊢; omega
    have huBle : (fstWord (sndWord (sndWord env))).length ≤ env.length :=
      Nat.le_trans (fstWord_length_le _) (Nat.le_trans (sndWord_length_le _) (sndWord_length_le _))
    have hremle : (sndWord (sndWord (sndWord env))).length ≤ env.length :=
      Nat.le_trans (sndWord_length_le _) (Nat.le_trans (sndWord_length_le _) (sndWord_length_le _))
    have hres := hiterB (fstWord (sndWord (sndWord env))).length 0
      ⟨pairWord [true] (pairWord [false] (pairWord [true] (sndWord (sndWord (sndWord env))))),
        (runProg (.fst (.snd (.snd .id))) emptyOracle env).steps +
          (runProg initAccP emptyOracle env).steps + 1,
        (runProg (.fst (.snd (.snd .id))) emptyOracle env).queries ++
          (runProg initAccP emptyOracle env).queries⟩
      (by omega)
      (by simp [fstWord_pairWord, sndWord_pairWord])
      (by simp [fstWord_pairWord, sndWord_pairWord])
      (by simp [sndWord_pairWord]; exact hremle)
      (by simp only [pairWord_length, List.length_singleton]; omega)
    have hper : Sb.eval env.length + 5 * env.length + 20 ≤ perIt.eval env.length := by
      have hp1 := PolyBound.le_eval_add Sb ((PolyBound.linear.scale 8).add (PolyBound.const 26)) env.length
      have hp2 := PolyBound.le_eval_add (PolyBound.linear.scale 8) (PolyBound.const 26) env.length
      simp only [PolyBound.eval_scale, PolyBound.eval_linear, PolyBound.eval_const] at hp1 hp2
      dsimp only [perIt]; omega
    have hloop : (fstWord (sndWord (sndWord env))).length * (Sb.eval env.length + 5 * env.length + 20) ≤
        (PolyBound.linear.mul perIt).eval env.length := by
      simp only [PolyBound.eval_mul, PolyBound.eval_linear]; exact Nat.mul_le_mul (by omega) hper
    have hbS := hbP.2 env; have hiS := hiP.2 env
    have ha1 := PolyBound.le_eval_add TbP TiP env.length
    have ha2 := PolyBound.le_eval_add (TbP.add TiP) (PolyBound.linear.mul perIt) env.length
    have ha3 := PolyBound.le_eval_add ((TbP.add TiP).add (PolyBound.linear.mul perIt)) (PolyBound.const 10) env.length
    simp only [PolyBound.eval_const] at ha3
    have hiterEq : (runProg iterP emptyOracle env).steps =
        (runIter (runProg (gapProductStep V) emptyOracle) env (fstWord (sndWord (sndWord env))).length
          ⟨pairWord [true] (pairWord [false] (pairWord [true] (sndWord (sndWord (sndWord env))))),
            (runProg (.fst (.snd (.snd .id))) emptyOracle env).steps +
              (runProg initAccP emptyOracle env).steps + 1,
            (runProg (.fst (.snd (.snd .id))) emptyOracle env).queries ++
              (runProg initAccP emptyOracle env).queries⟩).steps := by
      simp [iterP, initAccP, runProg]
    rw [hiterEq]; dsimp only [totB, initAccP] at hres ⊢; omega
  obtain ⟨Titer, hiter⟩ := hiterPoly
  obtain ⟨Tres, hres⟩ := polyTimeProg_comp hiter henv
  obtain ⟨TrOk, hrOk⟩ := polyTimeProg_fst hres
  obtain ⟨Ts1, hs1⟩ := polyTimeProg_snd hres
  obtain ⟨TrPar, hrPar⟩ := polyTimeProg_fst hs1
  obtain ⟨Ts2, hs2⟩ := polyTimeProg_snd hs1
  obtain ⟨TrRem, hrRem⟩ := polyTimeProg_snd hs2
  obtain ⟨Ttp, htp⟩ := polyTimeProg_const [targetPar]
  obtain ⟨Tpm, hpm⟩ := polyTimeProg_eqWord hrPar htp
  obtain ⟨Tzr, hzr⟩ := polyTimeProg_zeros hrRem
  obtain ⟨Trz, hrz⟩ := polyTimeProg_eqWord hrRem hzr
  obtain ⟨Ta1, ha1⟩ := polyTimeProg_andB hpm hrz
  obtain ⟨Ta2, ha2⟩ := polyTimeProg_andB hrOk ha1
  obtain ⟨Tcf, hcf⟩ := polyTimeProg_const [false]
  exact polyTimeProg_ite hip ha2 hcf

/-- Recursive parity-signed tail specification of `gapProductVerifier`. -/
def gapTailPred (V : OracleProg) (x uQ uB : Word) (targetPar : Bool) :
    Nat → Nat → Bool → Word → Bool
  | 0, _, par, rem => (par == targetPar) && (rem == List.replicate rem.length false)
  | d + 1, m, par, rem =>
      let segLen := 1 + uQ.length + uB.length
      let seg := rem.take segLen
      let tag := seg.headD false
      wordToBool (runProg (gapSlotCheckProg V) emptyOracle
        (pairWord x (pairWord uQ (pairWord uB (pairWord (List.replicate m true) seg))))).val &&
      gapTailPred V x uQ uB targetPar d (m + 1) (if tag then !par else par) (rem.drop segLen)

/-- Running `d` iterations of `gapProductStep V` computes `ok && gapTailPred`. -/
private theorem runIter_gapProductStep (V : OracleProg) (x uQ uB w : Word) (targetPar : Bool) :
    ∀ (d m : Nat) (ok par : Bool) (rem : Word),
      let env := pairWord x (pairWord uQ (pairWord uB w))
      let fin := (runIter (runProg (gapProductStep V) emptyOracle) env d
        ⟨pairWord [ok] (pairWord [par] (pairWord (List.replicate m true) rem)), 1, []⟩).val
      (wordToBool (fstWord fin) && (fstWord (sndWord fin) == [targetPar]) &&
        (sndWord (sndWord (sndWord fin)) == List.replicate (sndWord (sndWord (sndWord fin))).length false)) =
      (ok && gapTailPred V x uQ uB targetPar d m par rem) := by
  let env := pairWord x (pairWord uQ (pairWord uB w))
  intro d; induction d with
  | zero =>
      intro m ok par rem
      simp only [runIter, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, gapTailPred]
      cases ok <;> cases par <;> cases targetPar <;> simp
  | succ d ih =>
      intro m ok par rem
      cases ok
      · have hstay : ∀ (t : Nat) (a : Word),
            (runIter (runProg (gapProductStep V) emptyOracle) env t ⟨pairWord [false] a, 1, []⟩).val =
            pairWord [false] a := by
          intro t; induction t with
          | zero => intro _; rfl
          | succ t iht =>
              intro a
              have hst : (runProg (gapProductStep V) emptyOracle
                  (pairWord env (pairWord [false] a))).val = pairWord [false] a := by
                simp [gapProductStep, runProg, fstWord_pairWord, sndWord_pairWord]
              dsimp only [runIter]
              apply Eq.trans (runIter_val_congr_acc (runProg (gapProductStep V) emptyOracle) env t _
                ⟨pairWord [false] a, 1, []⟩ ?_)
              · exact iht a
              · exact hst
        dsimp only [env]
        rw [hstay (d + 1)]
        simp [fstWord_pairWord]
      · let segLen := 1 + uQ.length + uB.length
        let seg := rem.take segLen
        let tag := seg.headD false
        let slotOk := wordToBool (runProg (gapSlotCheckProg V) emptyOracle
          (pairWord x (pairWord uQ (pairWord uB (pairWord (List.replicate m true) seg))))).val
        have hchkSing : ∀ z, (runProg (gapSlotCheckProg V) emptyOracle z).val =
            [wordToBool (runProg (gapSlotCheckProg V) emptyOracle z).val] :=
          fun z => by simp [gapSlotCheckProg, runProg]
        have hst : (runProg (gapProductStep V) emptyOracle
            (pairWord env (pairWord [true] (pairWord [par] (pairWord (List.replicate m true) rem))))).val =
            pairWord [slotOk] (pairWord [if tag then !par else par]
              (pairWord (List.replicate (m + 1) true) (rem.drop segLen))) := by
          simp only [gapProductStep, env, runProg, fstWord_pairWord, sndWord_pairWord,
            wordToBool_singleton, ↓reduceIte, List.length_cons, List.length_append,
            List.replicate_succ]
          have hlenEq : uQ.length + uB.length + 1 = segLen := by omega
          rw [hlenEq, hchkSing]
          split_ifs <;> rfl
        dsimp only [runIter]
        have hstepEq :
            (runIter (runProg (gapProductStep V) emptyOracle) env d
              ⟨(runProg (gapProductStep V) emptyOracle
                  (pairWord env (pairWord [true] (pairWord [par] (pairWord (List.replicate m true) rem))))).val,
                1 + (runProg (gapProductStep V) emptyOracle
                  (pairWord env (pairWord [true] (pairWord [par] (pairWord (List.replicate m true) rem))))).steps +
                  2 * env.length +
                  (pairWord [true] (pairWord [par] (pairWord (List.replicate m true) rem))).length + 3,
                [] ++ (runProg (gapProductStep V) emptyOracle
                  (pairWord env
                    (pairWord [true] (pairWord [par] (pairWord (List.replicate m true) rem))))).queries⟩).val =
            (runIter (runProg (gapProductStep V) emptyOracle) env d
              ⟨pairWord [slotOk] (pairWord [if tag then !par else par]
                (pairWord (List.replicate (m + 1) true) (rem.drop segLen))), 1, []⟩).val :=
          runIter_val_congr_acc (runProg (gapProductStep V) emptyOracle) env d
            _ ⟨pairWord [slotOk] (pairWord [if tag then !par else par]
              (pairWord (List.replicate (m + 1) true) (rem.drop segLen))), 1, []⟩ hst
        dsimp only [env] at hstepEq ⊢
        rw [hstepEq]
        have hrec := ih (m + 1) slotOk (if tag then !par else par) (rem.drop segLen)
        simpa [gapTailPred, segLen, seg, tag, slotOk] using hrec

/-- Signed difference `(evenCount : ℤ) - (oddCount : ℤ)` of `gapTailPred` equals
`∏ i ∈ Finset.range d, ((witnessCount V q x : ℤ) - (m + i : ℤ))` (with sign `(-1)^par`). -/
theorem signed_card_gapTailPred (V : OracleProg) (q : PolyBound) (x uQ uB : Word)
    (huQ : uQ.length = q.eval x.length) (pad : Nat) :
    ∀ (d m : Nat) (par : Bool),
      m + d ≤ uB.length + 1 →
      1 ≤ m →
      (((fixedLenWords (d * (1 + q.eval x.length + uB.length) + pad)).filter
          (fun rem => gapTailPred V x uQ uB false d m par rem)).card : Int) -
      (((fixedLenWords (d * (1 + q.eval x.length + uB.length) + pad)).filter
          (fun rem => gapTailPred V x uQ uB true d m par rem)).card : Int) =
      (if par then -1 else 1) * ∏ i ∈ Finset.range d, ((witnessCount V q x : Int) - ((m + i : Nat) : Int)) := by
  intro d; induction d with
  | zero =>
      intro m par _ _
      simp only [Nat.zero_mul, Nat.zero_add, Finset.range_zero, Finset.prod_empty, mul_one]
      have h0 : ∀ tp : Bool,
          ((fixedLenWords pad).filter (fun rem => gapTailPred V x uQ uB tp 0 m par rem)).card =
          if par = tp then 1 else 0 := by
        intro tp
        by_cases h : par = tp
        · subst h
          have hfilt : (fixedLenWords pad).filter (fun rem => gapTailPred V x uQ uB par 0 m par rem) =
              (fixedLenWords pad).filter (fun rem => rem == List.replicate pad false) :=
            Finset.filter_congr fun rem hrem => by simp [gapTailPred, mem_fixedLenWords.mp hrem]
          rw [hfilt, card_filter_allZeros]; simp
        · have hbeq : (par == tp) = false := beq_eq_false_iff_ne.mpr h
          simp [gapTailPred, hbeq, h]
      rw [h0 false, h0 true]
      cases par <;> simp
  | succ d ih =>
      intro m par hmd hm1
      let bodyLen := q.eval x.length + uB.length
      let segLen := 1 + bodyLen
      let restLen := d * segLen + pad
      have hlen : (d + 1) * segLen + pad = (bodyLen + 1) + restLen := by
        dsimp only [segLen, restLen]; rw [Nat.add_mul, Nat.one_mul]; omega
      have hstep : ∀ tp : Bool,
          ((fixedLenWords ((d + 1) * (1 + q.eval x.length + uB.length) + pad)).filter
            (fun rem => gapTailPred V x uQ uB tp (d + 1) m par rem)).card =
          witnessCount V q x *
            ((fixedLenWords restLen).filter (fun r => gapTailPred V x uQ uB tp d (m + 1) par r)).card +
          m *
            ((fixedLenWords restLen).filter (fun r => gapTailPred V x uQ uB tp d (m + 1) (!par) r)).card := by
        intro tp
        have hsegEq : 1 + q.eval x.length + uB.length = segLen := by
          dsimp only [segLen, bodyLen]; omega
        rw [hsegEq, hlen]
        have hfilt :
            (fixedLenWords ((bodyLen + 1) + restLen)).filter
              (fun rem => gapTailPred V x uQ uB tp (d + 1) m par rem) =
            (fixedLenWords ((bodyLen + 1) + restLen)).filter
              (fun rem =>
                let seg := rem.take (bodyLen + 1)
                let r := rem.drop (bodyLen + 1)
                if seg.headD false then
                  wordToBool (runProg (gapSlotCheckProg V) emptyOracle
                    (pairWord x (pairWord uQ (pairWord uB (pairWord (List.replicate m true) seg))))).val &&
                    gapTailPred V x uQ uB tp d (m + 1) (!par) r
                else
                  wordToBool (runProg (gapSlotCheckProg V) emptyOracle
                    (pairWord x (pairWord uQ (pairWord uB (pairWord (List.replicate m true) seg))))).val &&
                    gapTailPred V x uQ uB tp d (m + 1) par r) := by
          refine Finset.filter_congr fun rem _ => ?_
          have hse : 1 + uQ.length + uB.length = bodyLen + 1 := by omega
          simp only [gapTailPred, hse]
          cases (rem.take (bodyLen + 1)).headD false <;> simp
        rw [hfilt,
          card_filter_fixedLenWords_add (bodyLen + 1) restLen
            (fun seg r =>
              if seg.headD false then
                wordToBool (runProg (gapSlotCheckProg V) emptyOracle
                  (pairWord x (pairWord uQ (pairWord uB (pairWord (List.replicate m true) seg))))).val &&
                  gapTailPred V x uQ uB tp d (m + 1) (!par) r
              else
                wordToBool (runProg (gapSlotCheckProg V) emptyOracle
                  (pairWord x (pairWord uQ (pairWord uB (pairWord (List.replicate m true) seg))))).val &&
                  gapTailPred V x uQ uB tp d (m + 1) par r)]
        -- Split `fixedLenWords (bodyLen + 1)` by leading tag bit.
        have hsplit : ∀ (F : Word → Nat),
            ∑ seg ∈ fixedLenWords (bodyLen + 1), F seg =
            ∑ body ∈ fixedLenWords bodyLen, F (false :: body) +
            ∑ body ∈ fixedLenWords bodyLen, F (true :: body) := by
          intro F
          have hunion : fixedLenWords (bodyLen + 1) =
              (fixedLenWords bodyLen).image (List.cons false) ∪
              (fixedLenWords bodyLen).image (List.cons true) := by
            ext w; simp only [mem_fixedLenWords, Finset.mem_union, Finset.mem_image]
            cases w with
            | nil => simp
            | cons b ws => cases b <;> simp
          have hdisj : Disjoint
              ((fixedLenWords bodyLen).image (List.cons false))
              ((fixedLenWords bodyLen).image (List.cons true)) := by
            rw [Finset.disjoint_left]; intro w h1 h2
            rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨_, _, hv⟩
            exact Bool.noConfusion (List.cons.inj hv).1
          rw [hunion, Finset.sum_union hdisj,
            Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
            Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
        rw [hsplit]
        obtain ⟨hposC, hnegC⟩ := card_filter_gapSlotCheckProg V q x uQ uB (List.replicate m true) huQ
          (by simp; omega)
        simp only [List.length_replicate] at hnegC
        have h0sum : ∑ body ∈ fixedLenWords bodyLen,
            ((fixedLenWords restLen).filter (fun r =>
              if (false :: body).headD false then
                wordToBool (runProg (gapSlotCheckProg V) emptyOracle
                  (pairWord x (pairWord uQ (pairWord uB (pairWord (List.replicate m true) (false :: body)))))).val &&
                  gapTailPred V x uQ uB tp d (m + 1) (!par) r
              else
                wordToBool (runProg (gapSlotCheckProg V) emptyOracle
                  (pairWord x (pairWord uQ (pairWord uB (pairWord (List.replicate m true) (false :: body)))))).val &&
                  gapTailPred V x uQ uB tp d (m + 1) par r)).card =
            witnessCount V q x *
              ((fixedLenWords restLen).filter (fun r => gapTailPred V x uQ uB tp d (m + 1) par r)).card := by
          have hcongr : ∀ body ∈ fixedLenWords bodyLen,
              ((fixedLenWords restLen).filter (fun r =>
                if (false :: body).headD false then
                  wordToBool (runProg (gapSlotCheckProg V) emptyOracle
                    (pairWord x (pairWord uQ (pairWord uB (pairWord (List.replicate m true) (false :: body)))))).val &&
                    gapTailPred V x uQ uB tp d (m + 1) (!par) r
                else
                  wordToBool (runProg (gapSlotCheckProg V) emptyOracle
                    (pairWord x (pairWord uQ (pairWord uB (pairWord (List.replicate m true) (false :: body)))))).val &&
                    gapTailPred V x uQ uB tp d (m + 1) par r)).card =
              if wordToBool (runProg (gapSlotCheckProg V) emptyOracle
                  (pairWord x (pairWord uQ (pairWord uB
                    (pairWord (List.replicate m true) (false :: body)))))).val = true
              then ((fixedLenWords restLen).filter (fun r => gapTailPred V x uQ uB tp d (m + 1) par r)).card
              else 0 := by
            intro body _
            cases hok : wordToBool (runProg (gapSlotCheckProg V) emptyOracle
                (pairWord x (pairWord uQ (pairWord uB
                  (pairWord (List.replicate m true) (false :: body)))))).val <;> simp
          rw [Finset.sum_congr rfl hcongr, Finset.sum_ite, Finset.sum_const_zero, Nat.add_zero,
            Finset.sum_const, smul_eq_mul, hposC]
        have h1sum : ∑ body ∈ fixedLenWords bodyLen,
            ((fixedLenWords restLen).filter (fun r =>
              if (true :: body).headD false then
                wordToBool (runProg (gapSlotCheckProg V) emptyOracle
                  (pairWord x (pairWord uQ (pairWord uB (pairWord (List.replicate m true) (true :: body)))))).val &&
                  gapTailPred V x uQ uB tp d (m + 1) (!par) r
              else
                wordToBool (runProg (gapSlotCheckProg V) emptyOracle
                  (pairWord x (pairWord uQ (pairWord uB (pairWord (List.replicate m true) (true :: body)))))).val &&
                  gapTailPred V x uQ uB tp d (m + 1) par r)).card =
            m *
              ((fixedLenWords restLen).filter (fun r => gapTailPred V x uQ uB tp d (m + 1) (!par) r)).card := by
          have hcongr : ∀ body ∈ fixedLenWords bodyLen,
              ((fixedLenWords restLen).filter (fun r =>
                if (true :: body).headD false then
                  wordToBool (runProg (gapSlotCheckProg V) emptyOracle
                    (pairWord x (pairWord uQ (pairWord uB (pairWord (List.replicate m true) (true :: body)))))).val &&
                    gapTailPred V x uQ uB tp d (m + 1) (!par) r
                else
                  wordToBool (runProg (gapSlotCheckProg V) emptyOracle
                    (pairWord x (pairWord uQ (pairWord uB (pairWord (List.replicate m true) (true :: body)))))).val &&
                    gapTailPred V x uQ uB tp d (m + 1) par r)).card =
              if wordToBool (runProg (gapSlotCheckProg V) emptyOracle
                  (pairWord x (pairWord uQ (pairWord uB (pairWord (List.replicate m true) (true :: body)))))).val = true
              then ((fixedLenWords restLen).filter (fun r => gapTailPred V x uQ uB tp d (m + 1) (!par) r)).card
              else 0 := by
            intro body _
            cases hok : wordToBool (runProg (gapSlotCheckProg V) emptyOracle
                (pairWord x (pairWord uQ (pairWord uB (pairWord (List.replicate m true) (true :: body)))))).val <;> simp
          rw [Finset.sum_congr rfl hcongr, Finset.sum_ite, Finset.sum_const_zero, Nat.add_zero,
            Finset.sum_const, smul_eq_mul, hnegC]
        rw [h0sum, h1sum]
      rw [hstep false, hstep true]
      have ih1 := ih (m + 1) par (by omega) (by omega)
      have ih2 := ih (m + 1) (!par) (by omega) (by omega)
      have hrestEq : restLen = d * (1 + q.eval x.length + uB.length) + pad := by
        dsimp only [restLen, segLen, bodyLen]; ring
      rw [hrestEq]
      have hprodSucc : ∏ i ∈ Finset.range (d + 1), ((witnessCount V q x : Int) - ((m + i : Nat) : Int)) =
          ((witnessCount V q x : Int) - (m : Int)) *
          ∏ i ∈ Finset.range d, ((witnessCount V q x : Int) - ((m + 1 + i : Nat) : Int)) := by
        rw [Finset.prod_range_succ', mul_comm]
        simp only [Nat.add_zero]
        congr 1
        apply Finset.prod_congr rfl
        intro i _; congr 2; ring
      rw [hprodSucc]
      have h1 := congrArg ((witnessCount V q x : Int) * ·) ih1
      have h2 := congrArg ((m : Int) * ·) ih2
      push_cast at h1 h2 ⊢
      cases par <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
        linarith

/-- **Cai–Hemachandra Exact-Counting Inclusion (`ch90_fewP_subset_ceqP`):**
`FewP ⊆ C=P`, proved via the parity-signed `#P` realization of `∏_{m=1}^{b(|x|)} (#W - m) = 0`. -/
theorem ch90_fewP_subset_ceqP {L : Lang} (hL : InFewP L) : InCeqP L := by
  obtain ⟨V, T, q, b, hV, hbound, hacc⟩ := hL
  let qG := gapProductWitnessLen q b
  let Vpos := gapProductVerifier V q b false
  let Vneg := gapProductVerifier V q b true
  obtain ⟨Tp, hVp⟩ := polyTimeProg_gapProductVerifier hV q b false
  obtain ⟨Tn, hVn⟩ := polyTimeProg_gapProductVerifier hV q b true
  refine ⟨witnessCount Vpos qG, witnessCount Vneg qG,
    ⟨Vpos, Tp, qG, hVp, fun _ => rfl⟩, ⟨Vneg, Tn, qG, hVn, fun _ => rfl⟩, fun x => ?_⟩
  let n := x.length
  let B := b.eval n
  let qn := q.eval n
  have hle : B * (1 + qn + B) ≤ qG.eval n := by
    simp only [qG, gapProductWitnessLen, PolyBound.eval_mul]
    have h1 := PolyBound.le_eval_add (PolyBound.const 1) (q.add b) n
    have h2 := PolyBound.le_eval_add q b n
    simp only [PolyBound.eval_const] at h1
    exact Nat.mul_le_mul_left B (by dsimp only [qn, B]; omega)
  let pad := qG.eval n - B * (1 + qn + B)
  have hsplit : qG.eval n = B * (1 + qn + B) + pad := (Nat.add_sub_of_le hle).symm
  let uQ := List.replicate qn true
  let uB := List.replicate B true
  have hwcEq : ∀ tp : Bool,
      witnessCount (gapProductVerifier V q b tp) qG x =
      ((fixedLenWords (B * (1 + qn + B) + pad)).filter
        (fun w => gapTailPred V x uQ uB tp B 1 false w)).card := by
    intro tp
    simp only [witnessCount, witnessCountRel]
    rw [hsplit]
    congr 1
    refine Finset.filter_congr fun w _ => ?_
    simp only [acceptsRel, gapProductVerifier, runProg, isPairWord_pairWord, wordToBool_singleton,
      ↓reduceIte, fstWord_pairWord, sndWord_pairWord, runProg_polyUnaryProg_val, List.length_replicate]
    let env := pairWord x (pairWord uQ (pairWord uB w))
    have hcongr : ∀ s qs,
        (runIter (runProg (gapProductStep V) emptyOracle) env B
          ⟨pairWord [true] (pairWord [false] (pairWord [true] w)), s, qs⟩).val =
        (runIter (runProg (gapProductStep V) emptyOracle) env B
          ⟨pairWord [true] (pairWord [false] (pairWord (List.replicate 1 true) w)), 1, []⟩).val :=
      fun _ _ => runIter_val_congr_acc _ env B _ _ rfl
    have hinv := runIter_gapProductStep V x uQ uB w tp B 1 true false w
    simp only [Bool.true_and] at hinv
    dsimp only [env, uQ, uB, qn, B, n] at hcongr hinv ⊢
    rw [hcongr, ← Bool.and_assoc, hinv]
  have hdiff : (witnessCount Vpos qG x : Int) - (witnessCount Vneg qG x : Int) =
      ∏ i ∈ Finset.range B, ((witnessCount V q x : Int) - ((1 + i : Nat) : Int)) := by
    rw [hwcEq false, hwcEq true]
    have hsd := signed_card_gapTailPred V q x uQ uB (by simp [uQ, qn, n]) pad B 1 false
      (by simp only [uB, List.length_replicate]; omega) le_rfl
    simpa only [uB, List.length_replicate, qn, n, Bool.false_eq_true, ↓reduceIte, one_mul] using hsd
  rw [hacc x]
  have hiffZ : witnessCount Vpos qG x = witnessCount Vneg qG x ↔
      (witnessCount Vpos qG x : Int) - (witnessCount Vneg qG x : Int) = 0 := by omega
  rw [hiffZ, hdiff, Finset.prod_eq_zero_iff]
  constructor
  · intro h1
    have hleB : witnessCount V q x ≤ B := hbound x
    refine ⟨witnessCount V q x - 1, Finset.mem_range.mpr (by omega), ?_⟩
    have : 1 + (witnessCount V q x - 1) = witnessCount V q x := by omega
    rw [this]; omega
  · rintro ⟨i, hi, h0⟩
    have h1 : witnessCount V q x = 1 + i := by omega
    omega

/-- **Exact-Counting and Majority Inclusions (`ch90_exact_counting_and_pp_inclusions`):**
Bundles `US ⊆ C=P ⊆ PP`, `co-US ⊆ co-C=P ⊆ PP`, `NP ⊆ co-C=P ⊆ PP`, and
`FewP ⊆ C=P ∩ co-C=P ⊆ PP`. -/
theorem ch90_exact_counting_and_pp_inclusions :
    (∀ L, InUS L → InCeqP L ∧ InPP L) ∧
    (∀ L, InUS L → InCoCeqP (fun x => !L x) ∧ InPP (fun x => !L x)) ∧
    (∀ L, InNP L → InCoCeqP L ∧ InPP L) ∧
    (∀ L, InFewP L → InCeqP L ∧ InCoCeqP L ∧ InPP L) :=
  ⟨fun _ h => ⟨ch90_us_subset_ceqP h, ch90_ceqP_subset_pp (ch90_us_subset_ceqP h)⟩,
   fun _ h => ⟨ch90_coUS_subset_coCeqP h, ch90_coCeqP_subset_pp (ch90_coUS_subset_coCeqP h)⟩,
   fun _ h => ⟨ch90_np_subset_coCeqP h, ch90_coCeqP_subset_pp (ch90_np_subset_coCeqP h)⟩,
   fun _ h => ⟨ch90_fewP_subset_ceqP h, ch90_fewP_subset_coCeqP h,
     ch90_ceqP_subset_pp (ch90_fewP_subset_ceqP h)⟩⟩

/-! ## Section 3: Cai–Hemachandra Flagship Theorems 1 & 2 -/

/-- **Cai–Hemachandra Flagship Theorem 1 (`ch90_fewP_in_all_modP_and_parityP`):**
Full inclusion chain `P ⊆ UP ⊆ FewP ⊆ (⋂_{p prime} Mod_p P) ⊆ ⊕P`. -/
theorem ch90_fewP_in_all_modP_and_parityP :
    (∀ L, InP L → InUP L) ∧
    (∀ L, InUP L → InFewP L) ∧
    (∀ L, InFewP L → ∀ p : Nat, Nat.Prime p → InModP p L) ∧
    (∀ L, (∀ p : Nat, Nat.Prime p → InModP p L) → InParityP L) ∧
    (∀ L, InFewP L → InParityP L) :=
  ⟨fun _ h => inP_subset_inUP h,
   fun _ h => inUP_subset_inFewP h,
   fun _ hL _ hp => ch90_fewP_subset_modP hp hL,
   fun _ h => h 2 Nat.prime_two,
   fun _ hL => ch90_fewP_subset_parityP hL⟩

/-- **Cai–Hemachandra Flagship Theorem 2 (`ch90_fewP_turing_and_bh_in_parityP`):**
Full Turing, oracle, and Boolean-hierarchy closure package:
`P^{FewP} ⊆ ⊕P^{FewP} = ⊕P`, `P^{⊕P} = ⊕P`, `⊕P^{⊕P} = ⊕P`, `BH(FewP) ⊆ ⊕P`, `BH(⊕P) = ⊕P`,
and the prime-modulus generalizations `P^{FewP} ⊆ Mod_p P^{FewP} = Mod_p P`, `BH(FewP) ⊆ Mod_p P`. -/
theorem ch90_fewP_turing_and_bh_in_parityP :
    (∀ A L, InFewP A → InPRel A L → InParityP L) ∧
    (∀ A L, InFewP A → InParityPRel A L → InParityP L) ∧
    (∀ A L, InParityP A → InPRel A L → InParityP L) ∧
    (∀ A L, InParityP A → InParityPRel A L → InParityP L) ∧
    (∀ L, InBHUnion InFewP L → InParityP L) ∧
    (∀ L, InBHUnion InParityP L ↔ InParityP L) ∧
    (∀ p, Nat.Prime p → ∀ A L, InFewP A → InPRel A L → InModP p L) ∧
    (∀ p, Nat.Prime p → ∀ A L, InFewP A → InModPRel p A L → InModP p L) ∧
    (∀ p, Nat.Prime p → ∀ A L, InModP p A → InModPRel p A L → InModP p L) ∧
    (∀ p, Nat.Prime p → ∀ L, InBHUnion InFewP L → InModP p L) :=
  ⟨fun _ _ hA hL => ch90_P_fewP_subset_parityP hA hL,
   fun _ _ hA hL => ch90_parityP_fewP_eq_parityP hA hL,
   fun _ _ hA hL => ch90_P_parityP_eq_parityP hA hL,
   fun _ _ hA hL => ch90_parityP_oracle_self_closure hA hL,
   fun _ h => ch90_bh_fewP_subset_parityP h,
   fun L => ch90_bh_parityP_eq_parityP L,
   fun _ hp _ _ hA hL => ch90_P_fewP_subset_modP hp hA hL,
   fun _ hp _ _ hA hL => ch90_modP_fewP_eq_modP hp hA hL,
   fun _ hp _ _ hA hL => ch90_modP_oracle_self_closure hp hA hL,
   fun _ hp _ h => ch90_bh_fewP_subset_modP hp h⟩

/-! ## Section 4: Sharpness Theorems (Ceiling Tightness at `p ^ k` & Composite Moduli Failure) -/

/-- **Sharpness Theorem 1 (`ch90_lucas_indicator_fails_at_prime_pow`):**
For every prime `p`, window height `k ≥ 1`, and positive multiple `t * p ^ k` (in particular
`m = p ^ k` at `t = 1`), the Cai–Hemachandra Lucas indicator vanishes modulo `p`:
`chIndicatorNat p k (t * p ^ k) % p = 0` and `chIndicatorZMod p k (t * p ^ k) = 0`.
This proves the `m < p ^ k` witness ceiling is razor-sharp and explains why `FewP`'s polynomial
witness ceiling cannot be dropped to obtain `NP ⊆ ⊕P`. -/
theorem ch90_lucas_indicator_fails_at_prime_pow {p : Nat} (hp : Nat.Prime p) {k : Nat}
    (_hk : 1 ≤ k) (t : Nat) :
    chIndicatorNat p k (t * p ^ k) % p = 0 ∧ chIndicatorZMod p k (t * p ^ k) = 0 := by
  have hp1 : 1 ≤ p := hp.one_le
  have hsubPos : 0 < p - 1 := by have := hp.two_le; omega
  have hfac : ∀ j ∈ Finset.range k, chFactorNat p j (t * p ^ k) % p = 1 := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hdiv : (t * p ^ k) / p ^ j % p = 0 := by
      have hkSplit : p ^ k = p ^ j * (p * p ^ (k - j - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      rw [hkSplit, ← Nat.mul_assoc, Nat.mul_comm t (p ^ j), Nat.mul_assoc,
        Nat.mul_div_right _ (Nat.pow_pos hp.pos)]
      have : t * (p * p ^ (k - j - 1)) = p * (t * p ^ (k - j - 1)) := by ring
      rw [this, Nat.mul_mod_right]
    have hch0 : Nat.choose (t * p ^ k) (p ^ j) % p = 0 := by
      rw [lucas_choose_prime_pow hp j (t * p ^ k), hdiv]
    unfold chFactorNat
    rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hch0, Nat.zero_pow hsubPos, Nat.zero_mod,
      Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hp.one_lt]
  have hprod : (∏ j ∈ Finset.range k, chFactorNat p j (t * p ^ k)) % p = 1 := by
    have hZ : ((∏ j ∈ Finset.range k, chFactorNat p j (t * p ^ k) : Nat) : ZMod p) = 1 := by
      rw [Nat.cast_prod]
      apply Finset.prod_eq_one
      intro j hj
      have hm := hfac j hj
      rw [← ZMod.natCast_mod, hm, Nat.cast_one]
    have hcast : ((∏ j ∈ Finset.range k, chFactorNat p j (t * p ^ k) : Nat) : ZMod p) =
        ((1 : Nat) : ZMod p) := by simpa using hZ
    rw [ZMod.natCast_eq_natCast_iff] at hcast
    change _ % p = 1 % p at hcast
    rwa [Nat.mod_eq_of_lt hp.one_lt] at hcast
  have hnat : chIndicatorNat p k (t * p ^ k) % p = 0 := by
    unfold chIndicatorNat
    rw [Nat.add_mod, Nat.mul_mod, hprod, Nat.mul_one, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_comm, Nat.sub_add_cancel hp1, Nat.mod_self]
  have hz : chIndicatorZMod p k (t * p ^ k) = 0 := by
    rw [← chIndicatorNat_cast_zmod hp1, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero hnat
  exact ⟨hnat, hz⟩

/-- Special case at the exact boundary `m = p ^ k`: `chIndicatorNat p k (p ^ k) % p = 0`. -/
theorem ch90_lucas_indicator_zero_at_exact_pow {p : Nat} (hp : Nat.Prime p) {k : Nat} (hk : 1 ≤ k) :
    chIndicatorNat p k (p ^ k) % p = 0 ∧ chIndicatorZMod p k (p ^ k) = 0 := by
  simpa [Nat.one_mul] using ch90_lucas_indicator_fails_at_prime_pow hp hk 1

/-- Optimality of the minimal window height `k = Nat.log p B + 1`: any strictly smaller height
`k' ≤ Nat.log p B` fails on some positive witness count `m ≤ B` (namely `m = p ^ k'`). -/
theorem ch90_lucas_window_minimal {p : Nat} (hp : Nat.Prime p) {B k' : Nat}
    (hB : 1 ≤ B) (hk1 : 1 ≤ k') (hk' : k' ≤ Nat.log p B) :
    ∃ m : Nat, 1 ≤ m ∧ m ≤ B ∧ chIndicatorNat p k' m % p = 0 :=
  ⟨p ^ k', Nat.one_le_pow _ _ hp.pos,
   Nat.le_trans (Nat.pow_le_pow_right hp.pos hk') (Nat.pow_log_le_self p (by omega)),
   (ch90_lucas_indicator_zero_at_exact_pow hp hk1).1⟩

/-- **Sharpness Theorem 2 (`ch90_composite_modulus_four_failure`):**
Composite modulus `p = 4` breaks both Fermat's Little Theorem and Lucas's Theorem for binomial
indicators: `Nat.choose 2 1 = 2`, `(Nat.choose 2 1) ^ 3 % 4 = 0`, `chIndicatorNat 4 2 2 % 4 = 0`
despite `1 ≤ 2 < 4 ^ 2`, and `Nat.choose 4 2 % 4 = 2 ≠ (4 / 4) % 4 = 1`. -/
theorem ch90_composite_modulus_four_failure :
    Nat.choose 2 1 = 2 ∧
    (Nat.choose 2 1) ^ (4 - 1) % 4 = 0 ∧
    chIndicatorNat 4 2 2 % 4 = 0 ∧
    Nat.choose 4 2 % 4 ≠ (4 / 4) % 4 := by
  decide

/-- Composite modulus `p = 6` also breaks the binomial indicator at `m = 2, 3, 4` despite
`1 ≤ m < 6 ^ 2`: `chIndicatorNat 6 2 2 % 6 ≠ 1` and `chIndicatorNat 6 2 3 % 6 ≠ 1`. -/
theorem ch90_composite_modulus_six_failure :
    chIndicatorNat 6 2 2 % 6 ≠ 1 ∧
    chIndicatorNat 6 2 3 % 6 ≠ 1 ∧
    chIndicatorNat 6 2 4 % 6 ≠ 1 := by
  decide

/-! ## Section 5: Executable `decide` Witnesses -/

/-- Executable `decide` witness: for `p = 2, k = 4`, `chIndicatorNat 2 4 m % 2` equals `0` at
`m = 0`, equals `1` for every `1 ≤ m ≤ 15`, and fails (`= 0`) at `m = 16 = 2 ^ 4`. -/
theorem ch90_decide_witness_mod2_k4 :
    chIndicatorNat 2 4 0 % 2 = 0 ∧
    (List.range 15).all (fun i => chIndicatorNat 2 4 (i + 1) % 2 == 1) = true ∧
    chIndicatorNat 2 4 16 % 2 = 0 := by
  decide

/-- Executable `decide` witness: for `p = 3, k = 2`, `chIndicatorNat 3 2 m % 3` equals `0` at
`m = 0`, equals `1` for every `1 ≤ m ≤ 8`, and fails (`= 0`) at `m = 9 = 3 ^ 2`. -/
theorem ch90_decide_witness_mod3_k2 :
    chIndicatorNat 3 2 0 % 3 = 0 ∧
    (List.range 8).all (fun i => chIndicatorNat 3 2 (i + 1) % 3 == 1) = true ∧
    chIndicatorNat 3 2 9 % 3 = 0 := by
  decide

/-- Executable `decide` witness: prime-power Lucas digit extraction `Nat.choose m (p^j) % p = (m / p^j) % p`
checked exhaustively for `p = 2, j ∈ {0,1,2,3}, m ∈ 0..20` and `p = 3, j ∈ {0,1,2}, m ∈ 0..18`. -/
theorem ch90_decide_witness_lucas_digits :
    (List.range 4).all (fun j =>
      (List.range 21).all (fun m => Nat.choose m (2 ^ j) % 2 == (m / 2 ^ j) % 2)) = true ∧
    (List.range 3).all (fun j =>
      (List.range 19).all (fun m => Nat.choose m (3 ^ j) % 3 == (m / 3 ^ j) % 3)) = true := by
  decide

/-- Executable `decide` witness: strictly increasing witness tuple counting over `fixedLenWords 1`
(2 elements, `r = 0, 1, 2` -> `1, 2, 1`) and `fixedLenWords 2` (4 elements, `r = 0, 1, 2` ->
`1, 4, 6`) matches `Nat.choose 2 r` and `Nat.choose 4 r`. -/
theorem ch90_decide_witness_sorted_tuples :
    ((fixedLenWords (0 * 1)).filter (fun w => isStrictlyIncreasing (splitChunks 1 0 w))).card = 1 ∧
    ((fixedLenWords (1 * 1)).filter (fun w => isStrictlyIncreasing (splitChunks 1 1 w))).card = 2 ∧
    ((fixedLenWords (2 * 1)).filter (fun w => isStrictlyIncreasing (splitChunks 1 2 w))).card = 1 ∧
    ((fixedLenWords (0 * 2)).filter (fun w => isStrictlyIncreasing (splitChunks 2 0 w))).card = 1 ∧
    ((fixedLenWords (1 * 2)).filter (fun w => isStrictlyIncreasing (splitChunks 2 1 w))).card = 4 ∧
    ((fixedLenWords (2 * 2)).filter (fun w => isStrictlyIncreasing (splitChunks 2 2 w))).card = 6 := by
  decide

/-- Executable `decide` witness: concrete `OracleProg` execution of `countTrueProg` and
`lookupLogProg`. -/
theorem ch90_decide_witness_oracleProg_exec :
    (runProg countTrueProg emptyOracle [true, false, true, true, false]).val = [true, true, true] ∧
    (runProg lookupLogProg emptyOracle
      (pairWord [true, false] (encLog [(false, [false]), (true, [true, false])]))).val =
      pairWord [true] [true] := by
  decide

end PNP.CH90HierarchyApplicationsAndSharpnessTheorem
