/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GS88HonestOneWayAndUPCore

/-!
# Grollmann–Selman (1988), Theorem 1: `P ≠ UP ↔` Honest One-Way Injections Exist

This module proves the flagship worst-case cryptography equivalence of Joachim Grollmann and
Alan L. Selman, *"Complexity Measures for Public-Key Cryptosystems"*, *SIAM Journal on Computing*
17(2):309–335 (1988), `doi:10.1137/0217018`:

$$P \neq UP \iff \exists f,\ f \text{ is a polynomial-time honest injective worst-case one-way function}.$$

1. **Prefix Inversion Language `prefLang` and Self-Reducibility (Section 1):**
   Defines `prefLang f` (`⟨y, u⟩ ∈ Pref(f) ↔ ∃ x, f x = y ∧ u <+: x`), proves exact 2-child OR
   downward self-reducibility (`prefLang_self_reducible`), and shows `prefLang f ∈ NP` for every
   honest polynomial-time `f` (`prefLang_mem_NP`) and `prefLang f ∈ UP` when `f` is additionally
   injective (`prefLang_mem_UP`).
2. **Bit-by-Bit Prefix Extension Inverter (Section 2):**
   Constructs `invertByPrefix` as a clocked polynomial-time `BinaryMachine` transducer
   (`invertByPrefix_bmPolyTimeFn`) and proves exact range inversion (`invertByPrefix_spec`),
   yielding both `oneWayInjection_implies_P_ne_UP` and `worstCaseOneWay_implies_P_ne_NP`.
3. **Converse Construction `gs88Func` and Theorem 1 Equivalence (Section 3):**
   Given any concrete verifier `V` with polynomial witness bound `cw * (|x| + 1) ^ kw`, constructs
   `gs88Func V cw kw u := if valid(u) ∧ V(x, w) then 1 :: x else 0 :: u`, proving polynomial-time
   computability (`gs88Func_bmPolyTimeFn`), polynomial honesty (`gs88Func_honest`), injectivity
   under `UP` uniqueness (`gs88Func_injective`), and non-invertibility whenever `L ∉ P`
   (`gs88Func_not_polyInvertible`). Combines both directions into
   `gs88_P_ne_UP_iff_oneWay_injection` and its positive contrapositive
   `gs88_P_eq_UP_iff_all_honest_injections_invertible`.
-/

set_option autoImplicit false

namespace PNP.GS88PEqUPIffNoOneWayCore

open PNP.HeytingRefutationLattice (pairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le pairWord_inj)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
  bmPolyTimeFn_comp bmPolyTimeFn_eq bmPolyTimeFn_consBit
  core_id core_const core_fst core_snd core_comp core_consBit_of core_tailW_of
  core_isNil_of core_fst_of core_snd_of core_pair core_append core_eq core_ite
  core_iteBool core_loopBits_bounded core_polyBudget)
open PNP.GS88HonestOneWayAndUPCore

/-! ## Section 1: Prefix Inversion Language `Pref(f)` and Membership in `NP` / `UP` -/

/-- The prefix inversion language `Pref(f)`: accepts canonical pairs `pairWord y u` iff there
exists a preimage `x` of `y` under `f` extending the prefix `u`. -/
noncomputable def prefLang (f : Word → Word) (z : Word) : Bool := by
  classical
  exact decide (isPairWord z = true ∧ ∃ x : Word, f x = fstWord z ∧ sndWord z <+: x)

/-- Specification of `prefLang f` on arbitrary words. -/
theorem prefLang_iff (f : Word → Word) (z : Word) :
    prefLang f z = true ↔ isPairWord z = true ∧ ∃ x : Word, f x = fstWord z ∧ sndWord z <+: x := by
  classical
  simp [prefLang]

/-- Specification of `prefLang f` on canonical pairs `pairWord y u`. -/
theorem prefLang_pair_iff (f : Word → Word) (y u : Word) :
    prefLang f (pairWord y u) = true ↔ ∃ x : Word, f x = y ∧ u <+: x := by
  rw [prefLang_iff]
  simp only [isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord, true_and]

/-- **Downward Self-Reducibility of `Pref(f)`:** `pairWord y u ∈ Pref(f)` holds iff either
`f u = y` directly or one of the two 1-bit extensions `u ++ [false]` / `u ++ [true]` lies in
`Pref(f)`. -/
theorem prefLang_self_reducible (f : Word → Word) (y u : Word) :
    prefLang f (pairWord y u) = true ↔
      f u = y ∨ prefLang f (pairWord y (u ++ [false])) = true ∨
        prefLang f (pairWord y (u ++ [true])) = true := by
  simp only [prefLang_pair_iff]
  constructor
  · rintro ⟨x, hfx, ⟨r, rfl⟩⟩
    cases r with
    | nil =>
        rw [List.append_nil] at hfx
        exact Or.inl hfx
    | cons b rs =>
        cases b with
        | false =>
            exact Or.inr (Or.inl ⟨u ++ false :: rs, hfx,
              ⟨rs, by simp only [List.append_assoc, List.singleton_append]⟩⟩)
        | true =>
            exact Or.inr (Or.inr ⟨u ++ true :: rs, hfx,
              ⟨rs, by simp only [List.append_assoc, List.singleton_append]⟩⟩)
  · rintro (hfu | ⟨x, hfx, hpre⟩ | ⟨x, hfx, hpre⟩)
    · exact ⟨u, hfu, List.prefix_refl u⟩
    · exact ⟨x, hfx, (List.prefix_append u [false]).trans hpre⟩
    · exact ⟨x, hfx, (List.prefix_append u [true]).trans hpre⟩

/-- Concrete polynomial-time witness verifier for `Pref(f)`: checks that `z` is a valid pair
`pairWord y u`, that `f w = y`, and that `u` is a prefix of `w`. -/
def prefVerifier (f : Word → Word) (z w : Word) : Bool :=
  isPairWord z && (f w == fstWord z) && isPrefix (sndWord z) w

/-- `prefVerifier f` is a concrete polynomial-time verifier whenever `f ∈ BMPolyTimeFn`. -/
theorem prefVerifier_polyTime {f : Word → Word} (hf : BMPolyTimeFn f) :
    PolyTimeVerifier (prefVerifier f) := by
  have hfcore : CorePolyTimeFn f := (corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf
  refine (polyTimeVerifier_iff_core (prefVerifier f)).mpr ?_
  have hp1 := core_comp core_isPairWord core_fst
  have hp2 := core_eq (core_comp hfcore core_snd) (core_fst_of core_fst)
  have hp3 : CorePolyTimeFn (fun z => [isPrefix (sndWord (fstWord z)) (sndWord z)]) :=
    (core_comp core_isPrefix (core_pair (core_snd_of core_fst) core_snd)).of_eq fun z => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  exact core_andBool (core_andBool hp1 hp2) hp3

/-- For every honest polynomial-time function `f`, the prefix inversion language `Pref(f)` belongs
to `NP`. -/
theorem prefLang_mem_NP {f : Word → Word} (hf : BMPolyTimeFn f) (hhon : IsHonest f) :
    InNP (prefLang f) := by
  obtain ⟨C, D, hC⟩ := (isHonest_iff_add_one f).mp hhon
  refine ⟨prefVerifier f, C, D, prefVerifier_polyTime hf, fun z => ?_⟩
  rw [prefLang_iff]
  constructor
  · rintro ⟨hpair, x, hfx, hpre⟩
    refine ⟨x, ?_, ?_⟩
    · have hfxLen := hC x
      rw [hfx] at hfxLen
      have hfst : (fstWord z).length ≤ z.length := fstWord_length_le z
      exact le_trans hfxLen (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.succ_le_succ hfst) D))
    · simp only [prefVerifier, hpair, hfx, beq_self_eq_true, (isPrefix_iff _ _).mpr hpre,
        Bool.and_self]
  · rintro ⟨w, _, hw⟩
    simp only [prefVerifier, Bool.and_eq_true, beq_iff_eq, isPrefix_iff] at hw
    exact ⟨hw.1.1, w, hw.1.2, hw.2⟩

/-- For every honest **injective** polynomial-time function `f`, `Pref(f)` belongs to `UP`:
injectivity of `f` forces every accepting preimage witness `w` for `⟨y, u⟩` to be unique. -/
theorem prefLang_mem_UP {f : Word → Word} (hf : BMPolyTimeFn f) (hhon : IsHonest f)
    (hinj : Function.Injective f) : InUP (prefLang f) := by
  obtain ⟨C, D, hC⟩ := (isHonest_iff_add_one f).mp hhon
  refine ⟨prefVerifier f, C, D, prefVerifier_polyTime hf, fun z => ?_, fun z w₁ w₂ h1 h2 => ?_⟩
  · rw [prefLang_iff]
    constructor
    · rintro ⟨hpair, x, hfx, hpre⟩
      refine ⟨x, ?_, ?_⟩
      · have hfxLen := hC x
        rw [hfx] at hfxLen
        have hfst : (fstWord z).length ≤ z.length := fstWord_length_le z
        exact le_trans hfxLen (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.succ_le_succ hfst) D))
      · simp only [prefVerifier, hpair, hfx, beq_self_eq_true, (isPrefix_iff _ _).mpr hpre,
          Bool.and_self]
    · rintro ⟨w, _, hw⟩
      simp only [prefVerifier, Bool.and_eq_true, beq_iff_eq, isPrefix_iff] at hw
      exact ⟨hw.1.1, w, hw.1.2, hw.2⟩
  · simp only [prefVerifier, Bool.and_eq_true, beq_iff_eq] at h1 h2
    exact hinj (h1.1.2.trans h2.1.2.symm)

/-! ## Section 2: Bit-by-Bit Prefix Extension Inverter and Forward Direction -/

/-- One bit-extension step of the prefix-search inverter: if `f u = y` stop at `u`; otherwise
extend `u` by `false` if `⟨y, u ++ [false]⟩ ∈ Pref(f)`, else by `true` if
`⟨y, u ++ [true]⟩ ∈ Pref(f)`. -/
def prefixExtendStep (f : Word → Word) (prefDec : Word → Bool) (u y : Word) : Word :=
  if f u == y then u
  else if prefDec (pairWord y (u ++ [false])) then u ++ [false]
  else if prefDec (pairWord y (u ++ [true])) then u ++ [true]
  else u

/-- Execute `steps` iterations of `prefixExtendStep` starting from the empty prefix `[]`. -/
def invertByPrefixSteps (f : Word → Word) (prefDec : Word → Bool) (steps : Nat) (y : Word) : Word :=
  (List.replicate steps true).foldl (fun u _ => prefixExtendStep f prefDec u y) []

/-- Polynomial-time prefix-search inverter executing `C * (|y| + 1) ^ D` bit-extension steps. -/
def invertByPrefix (f : Word → Word) (prefDec : Word → Bool) (C D : Nat) (y : Word) : Word :=
  invertByPrefixSteps f prefDec (C * (y.length + 1) ^ D) y

private theorem prefixExtendStep_invariant (f : Word → Word) (prefDec : Word → Bool)
    (hdec : ∀ y u, prefDec (pairWord y u) = prefLang f (pairWord y u))
    (y : Word) :
    ∀ (k : Nat) (u : Word),
      (f u = y ∨ (u.length = k ∧ ∃ x, f x = y ∧ u <+: x)) →
      let u' := prefixExtendStep f prefDec u y
      f u' = y ∨ (u'.length = k + 1 ∧ ∃ x, f x = y ∧ u' <+: x) := by
  intro k u hinv
  dsimp only [prefixExtendStep]
  by_cases hfu : f u = y
  · simp only [hfu, beq_self_eq_true, ↓reduceIte]
    exact Or.inl trivial
  · have hbeq : (f u == y) = false := beq_false_of_ne hfu
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rcases hinv with hfu' | ⟨hlen, x, hfx, hpre⟩
    · exact absurd hfu' hfu
    · have hself := (prefLang_self_reducible f y u).mp ((prefLang_pair_iff f y u).mpr ⟨x, hfx, hpre⟩)
      rcases hself with hfu' | h0 | h1
      · exact absurd hfu' hfu
      · have hd0 : prefDec (pairWord y (u ++ [false])) = true := by rw [hdec, h0]
        simp only [hd0, ↓reduceIte]
        refine Or.inr ⟨by simp [hlen], ?_⟩
        exact (prefLang_pair_iff f y (u ++ [false])).mp h0
      · by_cases hd0 : prefDec (pairWord y (u ++ [false])) = true
        · simp only [hd0, ↓reduceIte]
          refine Or.inr ⟨by simp [hlen], ?_⟩
          rw [hdec] at hd0
          exact (prefLang_pair_iff f y (u ++ [false])).mp hd0
        · have hd1 : prefDec (pairWord y (u ++ [true])) = true := by rw [hdec, h1]
          simp only [hd0, ↓reduceIte, hd1]
          refine Or.inr ⟨by simp [hlen], ?_⟩
          exact (prefLang_pair_iff f y (u ++ [true])).mp h1

private theorem foldl_prefixExtendStep_invariant (f : Word → Word) (prefDec : Word → Bool)
    (hdec : ∀ y u, prefDec (pairWord y u) = prefLang f (pairWord y u))
    (y : Word) :
    ∀ (m k : Nat) (u : Word),
      (f u = y ∨ (u.length = k ∧ ∃ x, f x = y ∧ u <+: x)) →
      let out := (List.replicate m true).foldl (fun a _ => prefixExtendStep f prefDec a y) u
      f out = y ∨ (out.length = k + m ∧ ∃ x, f x = y ∧ out <+: x)
  | 0, k, u, hinv => by simpa using hinv
  | m + 1, k, u, hinv => by
      rw [List.replicate_succ, List.foldl_cons]
      have h1 := prefixExtendStep_invariant f prefDec hdec y k u hinv
      have h2 := foldl_prefixExtendStep_invariant f prefDec hdec y m (k + 1)
        (prefixExtendStep f prefDec u y) h1
      simpa only [Nat.add_assoc, Nat.add_comm 1 m] using h2

/-- **Exact Correctness of `invertByPrefixSteps`:** If `prefDec` decides `Pref(f)` on canonical
pairs, `y ∈ Range(f)`, and every preimage `x` of `y` has length at most `steps`, then
`invertByPrefixSteps f prefDec steps y` returns a valid preimage `u` with `f u = y`. -/
theorem invertByPrefixSteps_spec (f : Word → Word) (prefDec : Word → Bool)
    (hdec : ∀ y u, prefDec (pairWord y u) = prefLang f (pairWord y u))
    (steps : Nat) (y : Word) (hrange : InRange f y)
    (hbound : ∀ x : Word, f x = y → x.length ≤ steps) :
    f (invertByPrefixSteps f prefDec steps y) = y := by
  rcases hrange with ⟨x₀, hx₀⟩
  have hinit : f [] = y ∨ (([] : Word).length = 0 ∧ ∃ x, f x = y ∧ ([] : Word) <+: x) :=
    Or.inr ⟨rfl, x₀, hx₀, List.nil_prefix⟩
  have hfin := foldl_prefixExtendStep_invariant f prefDec hdec y steps 0 [] hinit
  simp only [Nat.zero_add] at hfin
  rcases hfin with hok | ⟨hlen, x, hfx, ⟨r, hr⟩⟩
  · exact hok
  · have hxle : x.length ≤ steps := hbound x hfx
    have hrlen : r.length = 0 := by
      have := congrArg List.length hr
      rw [List.length_append, hlen] at this
      omega
    have hrnil : r = [] := List.eq_nil_of_length_eq_zero hrlen
    rw [hrnil, List.append_nil] at hr
    unfold invertByPrefixSteps
    rw [hr, hfx]

/-- **Correctness of `invertByPrefix` on Honest Functions:** If `prefDec` agrees with `Pref(f)`
on canonical pairs and `∀ x, |x| ≤ C * (|f x| + 1) ^ D`, then `invertByPrefix f prefDec C D` is a
right inverse of `f` on `Range(f)`. -/
theorem invertByPrefix_rightInverse (f : Word → Word) (prefDec : Word → Bool)
    (hdec : ∀ y u, prefDec (pairWord y u) = prefLang f (pairWord y u))
    (C D : Nat) (hhon : ∀ x : Word, x.length ≤ C * ((f x).length + 1) ^ D) :
    IsRightInverseOnRange (invertByPrefix f prefDec C D) f := by
  intro x
  exact invertByPrefixSteps_spec f prefDec hdec (C * ((f x).length + 1) ^ D) (f x) ⟨x, rfl⟩
    fun x' hx' => by rw [← hx']; exact hhon x'

private def prefixLoopStep (f : Word → Word) (prefDec : Word → Bool)
    (_ : Bool) (acc y : Word) : Word :=
  let rem := fstWord acc
  let u := sndWord acc
  if rem.isEmpty then acc
  else pairWord rem.tail (prefixExtendStep f prefDec u y)

private theorem prefixExtendStep_length_le (f : Word → Word) (prefDec : Word → Bool) (u y : Word) :
    (prefixExtendStep f prefDec u y).length ≤ u.length + 1 := by
  unfold prefixExtendStep
  split_ifs <;> simp

private theorem foldl_prefixLoopStep (f : Word → Word) (prefDec : Word → Bool) (y : Word) :
    ∀ (m : Nat) (u : Word),
      (List.replicate m true).foldl (fun a b => prefixLoopStep f prefDec b a y)
        (pairWord (List.replicate m true) u) =
        pairWord [] ((List.replicate m true).foldl (fun a _ => prefixExtendStep f prefDec a y) u)
  | 0, u => rfl
  | m + 1, u => by
      simp only [List.replicate_succ, List.foldl_cons, prefixLoopStep, fstWord_pairWord,
        sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
      exact foldl_prefixLoopStep f prefDec y m (prefixExtendStep f prefDec u y)

/-- **Polynomial-Time Compilation of `invertByPrefix`:** If `f ∈ BMPolyTimeFn` and
`prefDec ∈ InP`, then `invertByPrefix f prefDec C D` is computable by a concrete clocked
`BinaryMachine` transducer (`BMPolyTimeFn`). -/
theorem invertByPrefix_bmPolyTimeFn {f : Word → Word} {prefDec : Word → Bool}
    (hf : BMPolyTimeFn f) (hdec : InP prefDec) (C D : Nat) :
    BMPolyTimeFn (invertByPrefix f prefDec C D) := by
  have hfcore : CorePolyTimeFn f := (corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf
  have hdcore : CorePolyTimeFn (fun z => [prefDec z]) := (inP_iff_corePolyTimeBool prefDec).mp hdec
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hu := core_snd_of hacc
  have hy := core_snd_of core_snd
  have hu0 := core_append hu (core_const [false])
  have hu1 := core_append hu (core_const [true])
  have hcondEq := core_eq (core_comp hfcore hu) hy
  have hcond0 := core_comp hdcore (core_pair hy hu0)
  have hcond1 := core_comp hdcore (core_pair hy hu1)
  have hext : CorePolyTimeFn (fun p : Word =>
      prefixExtendStep f prefDec (sndWord (fstWord (sndWord p))) (sndWord (sndWord p))) :=
    (core_iteBool hcondEq hu (core_iteBool hcond0 hu0 (core_iteBool hcond1 hu1 hu))).of_eq fun p => rfl
  have hstep : CorePolyTimeFn (fun p : Word =>
      prefixLoopStep f prefDec ((fstWord p).headD false)
        (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) hext)).of_eq fun p => by
      dsimp only [prefixLoopStep]
      cases fstWord (fstWord (sndWord p)) <;> rfl
  let Inv : Word → Word → Prop := fun y acc =>
    ∃ rem u, acc = pairWord rem u ∧ rem.length + u.length ≤ C * (y.length + 1) ^ D
  have hloop := core_loopBits_bounded (core_polyBudget C D)
    (core_pair (core_polyBudget C D) (core_const [])) hstep Inv (2 * C + 1) D
    (fun y => ⟨List.replicate (C * (y.length + 1) ^ D) true, [], rfl, by simp⟩)
    (fun y _ acc ⟨rem, u, haccEq, hsum⟩ => by
      subst haccEq
      have h1 : 1 ≤ (y.length + 1) ^ D := Nat.one_le_pow D _ (Nat.succ_pos _)
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        omega
      · cases rem with
        | nil =>
            exact ⟨[], u, by simp [prefixLoopStep], hsum⟩
        | cons _ rs =>
            refine ⟨rs, prefixExtendStep f prefDec u y, by simp [prefixLoopStep], ?_⟩
            have hle := prefixExtendStep_length_le f prefDec u y
            simp only [List.length_cons] at hsum
            omega)
  refine (corePolyTimeFn_iff_bmPolyTimeFn _).mp ((core_snd_of hloop).of_eq fun y => ?_)
  have hf' := foldl_prefixLoopStep f prefDec y (C * (y.length + 1) ^ D) []
  simpa only [invertByPrefix, invertByPrefixSteps, sndWord_pairWord] using congrArg sndWord hf'

/-- **Forward Direction of Grollmann–Selman Theorem 1 (`oneWayInjection_implies_P_ne_UP`):**
Any honest injective worst-case one-way function `f` yields `Pref(f) ∈ UP \ P`, hence `P ≠ UP`. -/
theorem oneWayInjection_implies_P_ne_UP {f : Word → Word} (hf : IsOneWayInjection f) :
    InUP (prefLang f) ∧ ¬ InP (prefLang f) := by
  rcases hf with ⟨⟨hbm, hhon, hnotInv⟩, hinj⟩
  refine ⟨prefLang_mem_UP hbm hhon hinj, fun hP => hnotInv ?_⟩
  obtain ⟨C, D, hC⟩ := (isHonest_iff_add_one f).mp hhon
  exact ⟨invertByPrefix f (prefLang f) C D,
    invertByPrefix_bmPolyTimeFn hbm hP C D,
    invertByPrefix_rightInverse f (prefLang f) (fun _ _ => rfl) C D hC⟩

/-- **General Forward Direction (`worstCaseOneWay_implies_P_ne_NP`):**
Any (possibly non-injective) honest worst-case one-way function `f` yields `Pref(f) ∈ NP \ P`,
hence `P ≠ NP`. -/
theorem worstCaseOneWay_implies_P_ne_NP {f : Word → Word} (hf : IsWorstCaseOneWay f) :
    InNP (prefLang f) ∧ ¬ InP (prefLang f) := by
  rcases hf with ⟨hbm, hhon, hnotInv⟩
  refine ⟨prefLang_mem_NP hbm hhon, fun hP => hnotInv ?_⟩
  obtain ⟨C, D, hC⟩ := (isHonest_iff_add_one f).mp hhon
  exact ⟨invertByPrefix f (prefLang f) C D,
    invertByPrefix_bmPolyTimeFn hbm hP C D,
    invertByPrefix_rightInverse f (prefLang f) (fun _ _ => rfl) C D hC⟩

/-! ## Section 3: Converse Construction `gs88Func` and Theorem 1 Equivalence -/

/-- Acceptance guard of the Grollmann–Selman converse function: `u` is a canonical pair
`pairWord x w` with `|w| ≤ cw * (|x| + 1) ^ kw` and `V x w = true`. -/
def gs88Cond (V : Word → Word → Bool) (cw kw : Nat) (u : Word) : Bool :=
  isPairWord u && decide ((sndWord u).length ≤ cw * ((fstWord u).length + 1) ^ kw) &&
    V (fstWord u) (sndWord u)

/-- The Grollmann–Selman converse function `f_V(u)`: collapses accepting pairs `⟨x, w⟩` to
`true :: x` and preserves all other inputs verbatim under tag `false :: u`. -/
def gs88Func (V : Word → Word → Bool) (cw kw : Nat) (u : Word) : Word :=
  if gs88Cond V cw kw u then true :: fstWord u else false :: u

/-- `gs88Func V cw kw` is computable by a concrete clocked `BinaryMachine` transducer whenever
`V` is a concrete polynomial-time verifier. -/
theorem gs88Func_bmPolyTimeFn {V : Word → Word → Bool} (hV : PolyTimeVerifier V) (cw kw : Nat) :
    BMPolyTimeFn (gs88Func V cw kw) := by
  have hVcore : CorePolyTimeFn (fun z => [V (fstWord z) (sndWord z)]) :=
    (polyTimeVerifier_iff_core V).mp hV
  have hcond : CorePolyTimeFn (fun u => [gs88Cond V cw kw u]) :=
    core_andBool (core_andBool core_isPairWord (core_lenLePoly cw kw)) hVcore
  exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    (core_iteBool hcond (core_consBit_of core_fst true) (core_consBit_of core_id false))

/-- `gs88Func V cw kw` is **polynomially honest** for every verifier `V` and witness bound
`cw, kw`. -/
theorem gs88Func_honest (V : Word → Word → Bool) (cw kw : Nat) :
    IsHonest (gs88Func V cw kw) := by
  refine ⟨cw + 3, max kw 1, fun u => ?_⟩
  unfold gs88Func
  by_cases hc : gs88Cond V cw kw u = true
  · simp only [hc, ↓reduceIte, List.length_cons]
    have hcond := hc
    simp only [gs88Cond, Bool.and_eq_true, decide_eq_true_eq] at hcond
    have huEq : pairWord (fstWord u) (sndWord u) = u := pairWord_of_isPairWord hcond.1.1
    have huLen : u.length = 2 * (fstWord u).length + (sndWord u).length + 1 := by
      simpa only [pairWord_length] using congrArg List.length huEq.symm
    set m := (fstWord u).length + 1
    have hm1 : 1 ≤ m := Nat.succ_pos _
    have hmD : m ≤ m ^ max kw 1 := Nat.le_self_pow (by omega) m
    have hpow : m ^ kw ≤ m ^ max kw 1 := Nat.pow_le_pow_right hm1 (le_max_left _ _)
    have h1D : 1 ≤ m ^ max kw 1 := Nat.one_le_pow _ _ hm1
    have hsnd : (sndWord u).length ≤ cw * m ^ max kw 1 :=
      le_trans hcond.1.2 (Nat.mul_le_mul_left cw hpow)
    have hfst : 2 * (fstWord u).length ≤ 2 * m ^ max kw 1 := by omega
    rw [huLen]
    change 2 * (fstWord u).length + (sndWord u).length + 1 ≤
      (cw + 3) * m ^ max kw 1 + (cw + 3)
    rw [Nat.add_mul]
    omega
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    set m := u.length + 1
    have hm1 : 1 ≤ m := Nat.succ_pos _
    have hmD : m ≤ m ^ max kw 1 := Nat.le_self_pow (by omega) m
    have hmul : m ^ max kw 1 ≤ (cw + 3) * m ^ max kw 1 :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega

/-- `gs88Func V cw kw` is **globally injective** whenever `V` is an unambiguous (`UP`) verifier. -/
theorem gs88Func_injective {V : Word → Word → Bool} {cw kw : Nat}
    (huniq : ∀ x w₁ w₂ : Word, V x w₁ = true → V x w₂ = true → w₁ = w₂) :
    Function.Injective (gs88Func V cw kw) := by
  intro u₁ u₂ heq
  unfold gs88Func at heq
  by_cases h1 : gs88Cond V cw kw u₁ = true <;> by_cases h2 : gs88Cond V cw kw u₂ = true
  · simp only [h1, h2, ↓reduceIte, List.cons.injEq, true_and] at heq
    simp only [gs88Cond, Bool.and_eq_true] at h1 h2
    have hw : sndWord u₁ = sndWord u₂ := huniq (fstWord u₁) (sndWord u₁) (sndWord u₂) h1.2
      (by rw [heq]; exact h2.2)
    rw [← pairWord_of_isPairWord h1.1.1, ← pairWord_of_isPairWord h2.1.1, heq, hw]
  · simp [h1, h2] at heq
  · simp [h1, h2] at heq
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and] at heq
    exact heq

/-- `gs88Func V cw kw` is **NOT polynomial-time invertible** whenever the language `L` verified by
`(V, cw, kw)` does not belong to `P`. -/
theorem gs88Func_not_polyInvertible {L : Word → Bool} {V : Word → Word → Bool} {cw kw : Nat}
    (hV : PolyTimeVerifier V)
    (hspec : ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ kw ∧ V x w = true)
    (hNotP : ¬ InP L) :
    ¬ IsPolyInvertible (gs88Func V cw kw) := by
  rintro ⟨g, hg, hrinv⟩
  apply hNotP
  have hf : BMPolyTimeFn (gs88Func V cw kw) := gs88Func_bmPolyTimeFn hV cw kw
  have hdecBM : BMPolyTimeFn (fun x => [gs88Func V cw kw (g (true :: x)) == (true :: x)]) :=
    bmPolyTimeFn_eq (bmPolyTimeFn_comp hf (bmPolyTimeFn_comp hg (bmPolyTimeFn_consBit true)))
      (bmPolyTimeFn_consBit true)
  refine (inP_iff_bmPolyTimeBool L).mpr (hdecBM.of_eq fun x => congrArg (fun b => [b]) ?_)
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, hspec x]
  constructor
  · intro heq
    set u := g (true :: x)
    unfold gs88Func at heq
    by_cases hc : gs88Cond V cw kw u = true
    · simp only [hc, ↓reduceIte, List.cons.injEq, true_and] at heq
      simp only [gs88Cond, Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [heq] at hc
      exact ⟨sndWord u, hc.1.2, hc.2⟩
    · simp [hc] at heq
  · rintro ⟨w, hlen, hv⟩
    have hfw : gs88Func V cw kw (pairWord x w) = true :: x := by
      unfold gs88Func
      have hc : gs88Cond V cw kw (pairWord x w) = true := by
        simp [gs88Cond, isPairWord_pairWord, hlen, hv]
      simp only [hc, ↓reduceIte, fstWord_pairWord]
    have hinv := hrinv (pairWord x w)
    rw [hfw] at hinv
    exact hinv

/-- **Converse Direction of Grollmann–Selman Theorem 1 (`P_ne_UP_implies_oneWayInjection`):**
Every language `L ∈ UP \ P` yields a concrete honest injective worst-case one-way function. -/
theorem P_ne_UP_implies_oneWayInjection :
    (∃ L : Word → Bool, InUP L ∧ ¬ InP L) → ∃ f : Word → Word, IsOneWayInjection f := by
  rintro ⟨L, ⟨V, cw, kw, hV, hspec, huniq⟩, hNotP⟩
  exact ⟨gs88Func V cw kw,
    ⟨gs88Func_bmPolyTimeFn hV cw kw, gs88Func_honest V cw kw,
      gs88Func_not_polyInvertible hV hspec hNotP⟩,
    gs88Func_injective huniq⟩

/-- **General Converse Direction (`P_ne_NP_implies_worstCaseOneWay`):**
Every language `L ∈ NP \ P` yields a concrete honest (not necessarily injective) worst-case
one-way function. -/
theorem P_ne_NP_implies_worstCaseOneWay :
    (∃ L : Word → Bool, InNP L ∧ ¬ InP L) → ∃ f : Word → Word, IsWorstCaseOneWay f := by
  rintro ⟨L, ⟨V, cw, kw, hV, hspec⟩, hNotP⟩
  exact ⟨gs88Func V cw kw,
    gs88Func_bmPolyTimeFn hV cw kw, gs88Func_honest V cw kw,
    gs88Func_not_polyInvertible hV hspec hNotP⟩

/-- **Flagship Theorem 1 (Grollmann–Selman 1988, Theorem 1):**
`P ≠ UP` holds if and only if there exists a polynomial-time honest injective worst-case one-way
function. -/
theorem gs88_P_ne_UP_iff_oneWay_injection :
    (∃ L : Word → Bool, InUP L ∧ ¬ InP L) ↔ ∃ f : Word → Word, IsOneWayInjection f :=
  ⟨P_ne_UP_implies_oneWayInjection,
   fun ⟨f, hf⟩ => ⟨prefLang f, oneWayInjection_implies_P_ne_UP hf⟩⟩

/-- **Positive Contrapositive Form of Grollmann–Selman Theorem 1:**
`UP = P` holds if and only if every honest injective polynomial-time function is polynomial-time
invertible. -/
theorem gs88_P_eq_UP_iff_all_honest_injections_invertible :
    (∀ L : Word → Bool, InUP L → InP L) ↔
      ∀ f : Word → Word, BMPolyTimeFn f → IsHonest f → Function.Injective f → IsPolyInvertible f := by
  constructor
  · intro hEq f hbm hhon hinj
    by_contra hnotInv
    have ⟨hUP, hNotP⟩ := oneWayInjection_implies_P_ne_UP ⟨⟨hbm, hhon, hnotInv⟩, hinj⟩
    exact hNotP (hEq _ hUP)
  · intro hAll L hUP
    by_contra hNotP
    obtain ⟨f, ⟨hbm, hhon, hnotInv⟩, hinj⟩ := P_ne_UP_implies_oneWayInjection ⟨L, hUP, hNotP⟩
    exact hnotInv (hAll f hbm hhon hinj)

end PNP.GS88PEqUPIffNoOneWayCore
