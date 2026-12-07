/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BF99TwoQBoundedQueryOracleCore

/-!
# Easy/Hard String Dichotomy, Advice Collapse, and Level-`k` Prefix Self-Reduction (BF 1999 Core)

This module builds on `PNP.BF99TwoQBoundedQueryOracleCore` to formalize the core machinery behind
Kadin (1988), Yap (1983), Hemaspaandra–Hemaspaandra–Hempel (1997), and Harry Buhrman & Lance
Fortnow, *"Two Queries"*, *J. Comput. System Sci.* **59**(2):182–194 (1999),
`doi:10.1006/jcss.1999.1647`:

1. **Polynomial-Size Advice Classes & Boolean Hierarchy Upward Collapse (`Section 1`):**
   Defines concrete `InSigmaPAdvice k` (`Σ_k^P / poly`), `InPiPAdvice k` (`Π_k^P / poly`),
   `InNPAdvice := InSigmaPAdvice 1` (`NP/poly`), and `InCoNPAdvice := InPiPAdvice 1`
   (`co-NP/poly`), and proves `dp_eq_codp_implies_bh_collapse` (`DP = co-DP → BH = DP`).
2. **Kadin–Buhrman–Fortnow Easy/Hard String Dichotomy (`Section 2`):**
   Defines `IsEasyWitness`, `IsEasyString`, and `IsHardString` for any `co-DP` representation
   `(U, V)` of `D_L(x, y) := (!L x && L y)`, proves:
   - `easy_witness_certifies_mem`: an easy witness for `y` unconditionally certifies `L y = true`,
   - `hard_string_decides_mem_in_sigma`: a single hard string `y*` of length `n` reduces `L` at
     length `n` to the `NP` predicate `U (pairWord · y*)`,
   - `no_hard_string_means_all_easy`: absent any hard string at length `n`, `L` at length `n`
     coincides with the `NP` predicate `IsEasyString`,
   instantiates all three concretely on `sat2Word` / `coSat2Word` / `unsatWord`, and proves
   Kadin's theorem `dp_eq_codp_implies_conp_in_np_poly` (`DP = co-DP → co-NP ⊆ NP/poly`).
3. **Yap's Advice Collapse (`Section 3`):**
   Using the fixed-length left-padded delimiter codec (`pad1` / `unpad1` / `hasDelim`) and a
   `co-NP`-verifiable soundness check on guessed advice strings, proves
   `conp_in_np_poly_implies_pi3_subset_sigma3` (`co-NP ⊆ NP/poly → Π_3^P ⊆ Σ_3^P`) and
   `conp_in_np_poly_implies_ph_sigma3` (`co-NP ⊆ NP/poly → PH = Σ_3^P`).
4. **Buhrman–Fortnow Level-`k` (`k ≥ 2`) No-Search Easy/Hard & Prefix Self-Reduction (`Section 4`):**
   For every `k ≥ 2` (including the crown-jewel `k = 2` case) and every `L ∈ Π_k^P`, constructs
   the concrete `Σ_{k-1}^P` prefix-extension language `prefixExt`, pairs it with `!L ∈ Σ_k^P` via
   `xorExtLang ∈ P^{Σ_k^P_{||}[2]}`, and under `P^{Σ_k^P[1]} = P^{Σ_k^P_{||}[2]}` builds:
   - `witnessInL ∈ Σ_k^P` (sound for `L`),
   - a concrete `CorePolyTimeFn` bit-by-bit prefix self-reducer `selfReducePrefix` (via
     `core_loopBits_bounded` and `core_polyBudget`) guided by `post = neg`, which is exact on all
     prefixes whenever `L y = true` and `witnessInL y = false`,
   - `selfReducedInL ∈ Π_{k-1}^P ⊆ Σ_k^P`, yielding `L y = (witnessInL y || selfReducedInL y)` and
     hence `levelk_parallel2_collapse_pi_to_sigma : ∀ k ≥ 2, P^{Σ_k^P[1]} = P^{Σ_k^P_{||}[2]} → Π_k^P ⊆ Σ_k^P`.
-/

set_option autoImplicit false

namespace PNP.BF99

open PNP.HeytingRefutationLattice (Word pairWord unpairWord fstWord sndWord
  pairWord_length fstWord_pairWord sndWord_pairWord fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Polynomial-Size Advice Classes and Boolean Hierarchy Upward Collapse -/

/-- Concrete non-uniform advice class `Σ_k^P / poly`: `L` is decided by a `Σ_k^P` verifier `V`
given a length-dependent polynomial-size advice string `adv : Nat → Word`. -/
def InSigmaPAdvice (k : Nat) (L : Word → Bool) : Prop :=
  ∃ (V : Word → Bool) (ca da : Nat) (adv : Nat → Word),
    InSigmaP k V ∧
    (∀ n : Nat, (adv n).length ≤ ca * (n + 1) ^ da) ∧
    (∀ x : Word, L x = true ↔ V (pairWord x (adv x.length)) = true)

/-- Concrete non-uniform advice class `Π_k^P / poly`. -/
def InPiPAdvice (k : Nat) (L : Word → Bool) : Prop :=
  ∃ (V : Word → Bool) (ca da : Nat) (adv : Nat → Word),
    InPiP k V ∧
    (∀ n : Nat, (adv n).length ≤ ca * (n + 1) ^ da) ∧
    (∀ x : Word, L x = true ↔ V (pairWord x (adv x.length)) = true)

/-- Concrete `NP / poly` (`Σ_1^P / poly`). -/
abbrev InNPAdvice (L : Word → Bool) : Prop := InSigmaPAdvice 1 L

/-- Concrete `co-NP / poly` (`Π_1^P / poly`). -/
abbrev InCoNPAdvice (L : Word → Bool) : Prop := InPiPAdvice 1 L

/-- Complement duality between `Σ_k^P / poly` and `Π_k^P / poly`. -/
theorem inSigmaPAdvice_compl_iff (k : Nat) (L : Word → Bool) :
    InSigmaPAdvice k (fun x => !L x) ↔ InPiPAdvice k L := by
  constructor
  · rintro ⟨V, ca, da, adv, hV, hadv, hspec⟩
    refine ⟨fun z => !V z, ca, da, adv, (inPiP_compl_iff k V).mpr hV, hadv, fun x => ?_⟩
    have hs := hspec x
    cases hLx : L x <;> cases hVx : V (pairWord x (adv x.length)) <;> simp_all
  · rintro ⟨V, ca, da, adv, hV, hadv, hspec⟩
    refine ⟨fun z => !V z, ca, da, adv, (inSigmaP_compl_iff k V).mpr hV, hadv, fun x => ?_⟩
    have hs := hspec x
    cases hLx : L x <;> cases hVx : V (pairWord x (adv x.length)) <;> simp_all

/-- `InDP` is closed under set difference with any `InNP` language. -/
theorem inDP_diff_inNP {D A : Word → Bool} (hD : InDP D) (hA : InNP A) :
    InDP (fun x => D x && !A x) := by
  rcases hD with ⟨U, V, hU, hV, hspec⟩
  refine ⟨U, fun x => V x || A x, hU, inSigmaP_or hV hA, fun x => ?_⟩
  dsimp only
  rw [hspec x]
  cases U x <;> cases V x <;> cases A x <;> rfl

/-- Under `DP = co-DP`, `InDP` is closed under union with any `InNP` language. -/
theorem inDP_union_inNP_of_dp_eq_codp
    (hsym : ∀ L : Word → Bool, InDP L ↔ InCoDP L)
    {D A : Word → Bool} (hD : InDP D) (hA : InNP A) :
    InDP (fun x => D x || A x) := by
  have hDc : InDP (fun x => !D x) := (hsym _).mpr ((inCoDP_over_compl_iff InNP D).mpr hD)
  have hdiff : InDP (fun x => !D x && !A x) := inDP_diff_inNP hDc hA
  have hco : InCoDP (fun x => D x || A x) := by
    change InCoDP_over InNP (fun x => D x || A x)
    rw [← inDP_over_compl_iff]
    rcases hdiff with ⟨U, V, hU, hV, hspec⟩
    refine ⟨U, V, hU, hV, fun x => ?_⟩
    have hx := hspec x
    dsimp only at hx ⊢
    rw [← hx]
    cases D x <;> cases A x <;> rfl
  exact (hsym _).mpr hco

/-- Every `InNP` language lies in `InDP`. -/
theorem inNP_subset_inDP {L : Word → Bool} (hL : InNP L) : InDP L :=
  ⟨L, fun _ => false, hL, inSigmaP_const 1 false, fun x => by simp⟩

/-- **Boolean Hierarchy Upward Collapse (`dp_eq_codp_implies_bh_collapse`):**
If `DP = co-DP`, then every level `BH_k(NP)` (`k ≥ 2`) and the entire Boolean Hierarchy `BH`
collapse to `DP`. -/
theorem dp_eq_codp_implies_bh_collapse
    (hsym : ∀ L : Word → Bool, InDP L ↔ InCoDP L) :
    (∀ k : Nat, 2 ≤ k → ∀ L : Word → Bool, InBH k L ↔ InDP L) ∧
    (∀ L : Word → Bool, InBHUnion L ↔ InDP L) := by
  have hbh_sub : ∀ k : Nat, ∀ L : Word → Bool, InBH k L → InDP L := by
    intro k
    induction k with
    | zero =>
        intro L hL
        exact ⟨fun _ => false, fun _ => false, inSigmaP_const 1 false, inSigmaP_const 1 false,
          fun x => by simp [hL x]⟩
    | succ k ih =>
        intro L hL
        unfold InBH at hL
        split_ifs at hL with hmod
        · rcases hL with ⟨B, A, hB, hA, hspec⟩
          rcases inDP_union_inNP_of_dp_eq_codp hsym (ih B hB) hA with ⟨U, V, hU, hV, hUV⟩
          exact ⟨U, V, hU, hV, fun x => (hspec x).trans (hUV x)⟩
        · rcases hL with ⟨B, A, hB, hA, hspec⟩
          rcases inDP_diff_inNP (ih B hB) hA with ⟨U, V, hU, hV, hUV⟩
          exact ⟨U, V, hU, hV, fun x => (hspec x).trans (hUV x)⟩
  have hbh_mono : ∀ k : Nat, ∀ L : Word → Bool, InBH k L → InBH (k + 1) L := by
    intro k L hL
    unfold InBH
    split_ifs with hmod
    · exact ⟨L, fun _ => false, hL, inSigmaP_const 1 false, fun x => by simp⟩
    · exact ⟨L, fun _ => false, hL, inSigmaP_const 1 false, fun x => by simp⟩
  have hdp_sub_bh : ∀ k : Nat, 2 ≤ k → ∀ L : Word → Bool, InDP L → InBH k L := by
    intro k hk L hL
    induction hk with
    | refl => exact (inBH_two_iff L).mpr hL
    | step _ ih => exact hbh_mono _ L ih
  refine ⟨fun k hk L => ⟨hbh_sub k L, hdp_sub_bh k hk L⟩,
    fun L => ⟨fun ⟨k, hk⟩ => hbh_sub k L hk, fun hL => ⟨2, (inBH_two_iff L).mpr hL⟩⟩⟩

/-! ## Section 2: Kadin–Buhrman–Fortnow Easy/Hard String Dichotomy (`DP = co-DP → co-NP ⊆ NP/poly`) -/

/-- The `DP` pairing language `D_L(x, y) := (!L x && L y)` for a `co-NP` language `L`. -/
def diffPairLang (L : Word → Bool) (z : Word) : Bool :=
  !L (fstWord z) && L (sndWord z)

/-- Whenever `L ∈ InCoNP`, `diffPairLang L` belongs to `InDP`. -/
theorem diffPairLang_inDP {L : Word → Bool} (hL : InCoNP L) : InDP (diffPairLang L) := by
  have hnotL : InNP (fun x => !L x) := (inSigmaP_compl_iff 1 L).mpr hL
  refine ⟨fun z => !L (fstWord z), fun z => !L (sndWord z),
    inSigmaP_comp hnotL core_fst, inSigmaP_comp hnotL core_snd, fun z => by
      simp [diffPairLang]⟩

/-- A `co-DP` representation `(U, V)` of `diffPairLang L`: `U, V ∈ InNP` satisfy
`(!L x && L y) = (!U (pairWord x y) || V (pairWord x y))` for all `x, y`. -/
def IsCoDPRep (L U V : Word → Bool) : Prop :=
  InNP U ∧ InNP V ∧
  ∀ x y : Word, (!L x && L y) = (!U (pairWord x y) || V (pairWord x y))

/-- Easy-string witness: `x` of length `n` with `L x = false` and `V (pairWord x y) = true`. -/
def IsEasyWitness (L V : Word → Bool) (n : Nat) (x y : Word) : Prop :=
  x.length = n ∧ L x = false ∧ V (pairWord x y) = true

/-- A string `y` is **easy** at length `n` (with respect to `(L, V)`) if it has an easy witness
`x` of length `n`. -/
def IsEasyString (L V : Word → Bool) (n : Nat) (y : Word) : Prop :=
  ∃ x : Word, IsEasyWitness L V n x y

/-- A string `y` is **hard** at length `n` (with respect to `(L, V)`) if `|y| = n`, `L y = true`,
and `y` is NOT easy at length `n`. -/
def IsHardString (L V : Word → Bool) (n : Nat) (y : Word) : Prop :=
  y.length = n ∧ L y = true ∧ ¬IsEasyString L V n y

/-- **Easy Witness Soundness (`easy_witness_certifies_mem`):**
Any easy witness `(x, y)` unconditionally certifies `L y = true`. -/
theorem easy_witness_certifies_mem {L U V : Word → Bool} (hrep : IsCoDPRep L U V)
    {n : Nat} {x y : Word} (hw : IsEasyWitness L V n x y) :
    L y = true := by
  have heq := hrep.2.2 x y
  rcases hw with ⟨_, hLx, hVxy⟩
  cases hLy : L y with
  | true => rfl
  | false =>
      rw [hLx, hLy, hVxy] at heq
      simp at heq

/-- **Hard String Advice Reduction (`hard_string_decides_mem_in_sigma`):**
If `y*` is hard at length `n`, then for every `x` of length `n`,
`L x = true ↔ U (pairWord x y*) = true` (reducing `co-NP` at length `n` to the `NP` predicate `U`). -/
theorem hard_string_decides_mem_in_sigma {L U V : Word → Bool} (hrep : IsCoDPRep L U V)
    {n : Nat} {yStar : Word} (hhard : IsHardString L V n yStar) :
    ∀ x : Word, x.length = n → (L x = true ↔ U (pairWord x yStar) = true) := by
  intro x hx
  rcases hhard with ⟨_, hLy, hnotEasy⟩
  have heq := hrep.2.2 x yStar
  constructor
  · intro hLx
    rw [hLx, hLy] at heq
    cases hU : U (pairWord x yStar) with
    | true => rfl
    | false =>
        rw [hU] at heq
        simp at heq
  · intro hU
    cases hLx : L x with
    | true => rfl
    | false =>
        have hVfalse : V (pairWord x yStar) = false := by
          cases hV : V (pairWord x yStar) with
          | false => rfl
          | true => exact absurd ⟨x, hx, hLx, hV⟩ hnotEasy
        rw [hLx, hLy, hU, hVfalse] at heq
        simp at heq

/-- **No-Hard-String Collapse to Easy Witnesses (`no_hard_string_means_all_easy`):**
If no hard string exists at length `n`, then for every `y` of length `n`,
`L y = true ↔ IsEasyString L V n y`. -/
theorem no_hard_string_means_all_easy {L U V : Word → Bool} (hrep : IsCoDPRep L U V)
    {n : Nat} (hno : ¬∃ yStar : Word, IsHardString L V n yStar) :
    ∀ y : Word, y.length = n → (L y = true ↔ IsEasyString L V n y) := by
  intro y hy
  constructor
  · intro hLy
    by_contra hnotEasy
    exact hno ⟨y, hy, hLy, hnotEasy⟩
  · rintro ⟨x, hw⟩
    exact easy_witness_certifies_mem hrep hw

/-- Concrete `SAT_2` / `UNSAT` specialization of easy-witness soundness: an easy witness for `y`
against a `co-DP` representation of `sat2Word` certifies `unsatWord y = true`. -/
theorem sat2_easy_witness_certifies_unsat {U V : Word → Bool}
    (hrep : IsCoDPRep unsatWord U V) {n : Nat} {x y : Word}
    (hw : IsEasyWitness unsatWord V n x y) : unsatWord y = true :=
  easy_witness_certifies_mem hrep hw

/-- Concrete `SAT_2` / `UNSAT` specialization of the hard-string reduction: a single hard
unsatisfiable formula `y*` of length `n` decides `unsatWord x` for all `|x| = n` via `U (pairWord x y*)`. -/
theorem sat2_hard_string_decides_unsat {U V : Word → Bool}
    (hrep : IsCoDPRep unsatWord U V) {n : Nat} {yStar : Word}
    (hhard : IsHardString unsatWord V n yStar) :
    ∀ x : Word, x.length = n → (unsatWord x = true ↔ U (pairWord x yStar) = true) :=
  hard_string_decides_mem_in_sigma hrep hhard

/-- Concrete `SAT_2` / `UNSAT` specialization when no hard string exists at length `n`:
`unsatWord y` holds iff `IsEasyString unsatWord V n y`. -/
theorem sat2_no_hard_string_all_unsat_easy {U V : Word → Bool}
    (hrep : IsCoDPRep unsatWord U V) {n : Nat}
    (hno : ¬∃ yStar : Word, IsHardString unsatWord V n yStar) :
    ∀ y : Word, y.length = n → (unsatWord y = true ↔ IsEasyString unsatWord V n y) :=
  no_hard_string_means_all_easy hrep hno

/-- Checking `IsEasyString L V y.length y` is a concrete `InNP` (`Σ_1^P`) language whenever
`L ∈ InCoNP` and `V ∈ InNP`. -/
theorem easyString_inNP {L V : Word → Bool} (hL : InCoNP L) (hV : InNP V) :
    ∃ E : Word → Bool, InNP E ∧ ∀ y : Word, E y = true ↔ IsEasyString L V y.length y := by
  classical
  let E (y : Word) : Bool := decide (IsEasyString L V y.length y)
  let body (z : Word) : Bool :=
    decide ((sndWord z).length = (fstWord z).length) &&
    !L (sndWord z) &&
    V (pairWord (sndWord z) (fstWord z))
  have hnotL : InNP (fun x => !L x) := (inSigmaP_compl_iff 1 L).mpr hL
  have hbody : InNP body :=
    inSigmaP_and
      (inSigmaP_and (inP_subset_sigmaP 1 (inP_eqLen core_snd core_fst))
        (inSigmaP_comp hnotL core_snd))
      (inSigmaP_comp hV (core_pair core_snd core_fst))
  have hE : InNP E := by
    refine inSigmaP_exists_poly (c := 1) (d := 1) hbody fun y => ?_
    dsimp only [E, body]
    rw [decide_eq_true_eq]
    simp only [IsEasyString, IsEasyWitness, fstWord_pairWord, sndWord_pairWord,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    constructor
    · rintro ⟨x, hxlen, hLx, hVxy⟩
      exact ⟨x, by simp [hxlen], ⟨hxlen, hLx⟩, hVxy⟩
    · rintro ⟨x, _, ⟨hxlen, hLx⟩, hVxy⟩
      exact ⟨x, hxlen, hLx, hVxy⟩
  exact ⟨E, hE, fun y => by simp [E]⟩

/-- **Kadin's Advice Collapse (`dp_eq_codp_implies_conp_in_np_poly`):**
If `DP = co-DP`, then `co-NP ⊆ NP / poly` (and dually `NP ⊆ co-NP / poly`). -/
theorem dp_eq_codp_implies_conp_in_np_poly
    (hsym : ∀ L : Word → Bool, InDP L ↔ InCoDP L) :
    (∀ L : Word → Bool, InCoNP L → InNPAdvice L) ∧
    (∀ L : Word → Bool, InNP L → InCoNPAdvice L) := by
  classical
  have hconp : ∀ L : Word → Bool, InCoNP L → InNPAdvice L := by
    intro L hL
    have hcodp : InCoDP (diffPairLang L) := (hsym _).mp (diffPairLang_inDP hL)
    rcases hcodp with ⟨U, V, hU, hV, hUV⟩
    have hrep : IsCoDPRep L U V := ⟨hU, hV, fun x y => by
      have h := hUV (pairWord x y)
      simpa [diffPairLang, fstWord_pairWord, sndWord_pairWord] using h⟩
    obtain ⟨E, hE, hEspec⟩ := easyString_inNP hL hV
    let adv (n : Nat) : Word :=
      if h : ∃ yStar : Word, IsHardString L V n yStar then
        true :: Classical.choose h
      else
        [false]
    let Ver (z : Word) : Bool :=
      let x := fstWord z
      let a := sndWord z
      if a.headD false then U (pairWord x a.tail) else E x
    have hVer : InNP Ver := by
      let gT (z : Word) : Bool := (sndWord z).headD false
      have hgT : InP gT := inP_headD_false core_snd
      have h1 := inSigmaP_and (inP_subset_sigmaP 1 hgT)
        (inSigmaP_comp hU (core_pair core_fst (core_tailW_of core_snd)))
      have h2 := inSigmaP_and (inP_subset_sigmaP 1 (inP_not hgT)) (inSigmaP_comp hE core_fst)
      refine inSigmaP_of_eq (inSigmaP_or h1 h2) fun z => ?_
      simp only [Ver, gT]
      cases (sndWord z).headD false <;> simp
    refine ⟨Ver, 1, 1, adv, hVer, fun n => ?_, fun x => ?_⟩
    · dsimp only [adv]
      split_ifs with h
      · have hlen := (Classical.choose_spec h).1
        simp only [List.length_cons, hlen, Nat.pow_one, Nat.one_mul]
        exact Nat.le_refl _
      · simp
    · simp only [Ver, fstWord_pairWord, sndWord_pairWord]
      dsimp only [adv]
      by_cases h : ∃ yStar : Word, IsHardString L V x.length yStar
      · simp only [h, ↓reduceDIte, List.headD_cons, ↓reduceIte, List.tail_cons]
        exact hard_string_decides_mem_in_sigma hrep (Classical.choose_spec h) x rfl
      · simp only [h, ↓reduceDIte, List.headD_cons, Bool.false_eq_true, ↓reduceIte]
        exact (no_hard_string_means_all_easy hrep h x rfl).trans (hEspec x).symm
  refine ⟨hconp, fun L hL => ?_⟩
  change InPiPAdvice 1 L
  rw [← inSigmaPAdvice_compl_iff]
  exact hconp (fun x => !L x) ((inPiP_compl_iff 1 L).mpr hL)

/-! ## Section 3: Yap's Advice Collapse (`co-NP ⊆ NP/poly → Σ_3^P = Π_3^P ∧ PH = Σ_3^P`) -/

/-- Fixed-length-padded wrapper `yapPaddedR R` decoding `(x, (u₁, u₂))` via `unpad1` whenever
both delimiter tags `hasDelim u₁` and `hasDelim u₂` hold. -/
def yapPaddedR (R : Word → Bool) (z : Word) : Bool :=
  let x := fstWord z
  let u₁ := fstWord (sndWord z)
  let u₂ := sndWord (sndWord z)
  if hasDelim u₁ && hasDelim u₂ then
    R (pairWord (pairWord x (unpad1 u₁)) (unpad1 u₂))
  else
    false

/-- `yapPaddedR R` belongs to `InCoNP` whenever `R ∈ InCoNP`. -/
theorem yapPaddedR_inCoNP {R : Word → Bool} (hR : InCoNP R) : InCoNP (yapPaddedR R) := by
  let g (z : Word) : Bool := hasDelim (fstWord (sndWord z)) && hasDelim (sndWord (sndWord z))
  have hg : InP g := inP_and (inP_comp inP_hasDelim (core_fst_of core_snd))
    (inP_comp inP_hasDelim (core_snd_of core_snd))
  have hinner : CorePolyTimeFn (fun z =>
      pairWord (pairWord (fstWord z) (unpad1 (fstWord (sndWord z))))
        (unpad1 (sndWord (sndWord z)))) :=
    core_pair (core_pair core_fst (core_comp core_unpad1 (core_fst_of core_snd)))
      (core_comp core_unpad1 (core_snd_of core_snd))
  refine inPiP_of_eq (inPiP_and (inP_subset_piP 1 hg) (inPiP_comp hR hinner)) fun z => ?_
  simp only [yapPaddedR, g]
  cases hasDelim (fstWord (sndWord z)) && hasDelim (sndWord (sndWord z)) <;> simp

/-- **Yap's Theorem (`conp_in_np_poly_implies_pi3_subset_sigma3`):**
If `co-NP ⊆ NP / poly`, then `Π_3^P ⊆ Σ_3^P` (via a `co-NP`-verifiable soundness check on a
guessed polynomial-size advice string for the fixed-length padded inner `co-NP` kernel). -/
theorem conp_in_np_poly_implies_pi3_subset_sigma3
    (hadv : ∀ L : Word → Bool, InCoNP L → InNPAdvice L) :
    ∀ L : Word → Bool, InPiP 3 L → InSigmaP 3 L := by
  classical
  intro L hL
  rcases hL with ⟨S, c₁, d₁, hS, hLspec⟩
  rcases hS with ⟨R, c₂, d₂, hR, hSspec⟩
  -- Normalize the inner `∃ y₂` bound to a polynomial depending only on `x.length`:
  let c₂' := c₂ * (2 * c₁ + 4) ^ d₂
  let d₂' := max 1 d₁ * d₂
  have hB2_le : ∀ x y₁ : Word, y₁.length ≤ c₁ * (x.length + 1) ^ d₁ →
      c₂ * ((pairWord x y₁).length + 1) ^ d₂ ≤ c₂' * (x.length + 1) ^ d₂' := by
    intro x y₁ hy₁
    have hnx : 1 ≤ x.length + 1 := Nat.succ_pos _
    have hx1 : x.length + 1 ≤ (x.length + 1) ^ max 1 d₁ := Nat.le_self_pow (by omega) _
    have hy1 : y₁.length ≤ c₁ * (x.length + 1) ^ max 1 d₁ :=
      le_trans hy₁ (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hnx (le_max_right _ _)))
    have h1m : 1 ≤ (x.length + 1) ^ max 1 d₁ := Nat.one_le_pow _ _ hnx
    have hpw : (pairWord x y₁).length + 1 ≤ (2 * c₁ + 4) * (x.length + 1) ^ max 1 d₁ := by
      rw [pairWord_length]
      simp only [Nat.add_mul, Nat.mul_assoc]
      omega
    have hpow := Nat.pow_le_pow_left hpw d₂
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    calc c₂ * ((pairWord x y₁).length + 1) ^ d₂
        ≤ c₂ * ((2 * c₁ + 4) ^ d₂ * (x.length + 1) ^ d₂') := Nat.mul_le_mul_left c₂ hpow
      _ = c₂' * (x.length + 1) ^ d₂' := (Nat.mul_assoc _ _ _).symm
  -- Inner `co-NP` predicate guarding `|y₂| ≤ c₂ * (|pairWord x y₁| + 1)^d₂`:
  let R' (z : Word) : Bool :=
    decide ((sndWord z).length ≤ c₂ * ((fstWord z).length + 1) ^ d₂) && R z
  have hR' : InCoNP R' :=
    inPiP_and (inP_subset_piP 1 (inP_len_le_poly core_snd core_fst c₂ d₂)) hR
  -- Apply `co-NP ⊆ NP / poly` to `yapPaddedR R'`:
  obtain ⟨V, ca, da, adv, hV, hadvLen, hVspec⟩ := hadv (yapPaddedR R') (yapPaddedR_inCoNP hR')
  -- Exact polynomial length of `pairWord x (pairWord u₁ u₂)` when `|u₁| = p₁(|x|)+1`, `|u₂| = p₂(|x|)+1`:
  let p₁ (n : Nat) : Nat := c₁ * (n + 1) ^ d₁
  let p₂ (n : Nat) : Nat := c₂' * (n + 1) ^ d₂'
  let M (n : Nat) : Nat := 2 * n + (2 * (p₁ n + 1) + (p₂ n + 1) + 1) + 1
  have hlen_exact : ∀ x u₁ u₂ : Word,
      u₁.length = p₁ x.length + 1 → u₂.length = p₂ x.length + 1 →
      (pairWord x (pairWord u₁ u₂)).length = M x.length := by
    intro x u₁ u₂ hu₁ hu₂
    simp only [pairWord_length, hu₁, hu₂, M]
  -- Advice length bound as a polynomial in `|x|`:
  let dM := max 1 (max d₁ d₂')
  let cM := 2 + 2 * c₁ + c₂' + 6
  have hM_le : ∀ n : Nat, M n ≤ cM * (n + 1) ^ dM := by
    intro n
    have hn : 1 ≤ n + 1 := Nat.succ_pos _
    have h1 : 1 ≤ (n + 1) ^ dM := Nat.one_le_pow _ _ hn
    have hn1 : n + 1 ≤ (n + 1) ^ dM := Nat.le_self_pow (by omega) _
    have hp1 : p₁ n ≤ c₁ * (n + 1) ^ dM :=
      Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hn (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hp2 : p₂ n ≤ c₂' * (n + 1) ^ dM :=
      Nat.mul_le_mul_left c₂' (Nat.pow_le_pow_right hn (le_trans (le_max_right _ _) (le_max_right _ _)))
    dsimp only [M, cM]
    simp only [Nat.add_mul, Nat.mul_assoc]
    omega
  let cAdv := ca * (cM + 1) ^ da
  let dAdv := dM * da
  have hadvM_le : ∀ n : Nat, (adv (M n)).length ≤ cAdv * (n + 1) ^ dAdv := by
    intro n
    exact le_trans (hadvLen (M n))
      (le_trans (Nat.mul_le_mul_left ca (Nat.pow_le_pow_left (Nat.add_le_add_right (hM_le n) 1) da))
        (poly_comp_bound ca da cM dM n))
  -- Predicate 1 (`SoundAdv ∈ InCoNP`): advice `a` never gives a false positive for `yapPaddedR R'`:
  let SoundBody (w : Word) : Bool :=
    let x := fstWord (fstWord w)
    let a := sndWord (fstWord w)
    let u₁ := fstWord (sndWord w)
    let u₂ := sndWord (sndWord w)
    let valid := decide (u₁.length = p₁ x.length + 1) && decide (u₂.length = p₂ x.length + 1)
    !(valid && V (pairWord (pairWord x (pairWord u₁ u₂)) a)) ||
      yapPaddedR R' (pairWord x (pairWord u₁ u₂))
  have hSoundBody : InCoNP SoundBody := by
    have hx : CorePolyTimeFn (fun w => fstWord (fstWord w)) := core_fst_of core_fst
    have ha : CorePolyTimeFn (fun w => sndWord (fstWord w)) := core_snd_of core_fst
    have hu₁ : CorePolyTimeFn (fun w => fstWord (sndWord w)) := core_fst_of core_snd
    have hu₂ : CorePolyTimeFn (fun w => sndWord (sndWord w)) := core_snd_of core_snd
    have hbud1 : CorePolyTimeFn (fun w => true :: List.replicate (p₁ (fstWord (fstWord w)).length) true) :=
      core_consBit_of (core_comp (core_polyBudget c₁ d₁) hx) true
    have hbud2 : CorePolyTimeFn (fun w => true :: List.replicate (p₂ (fstWord (fstWord w)).length) true) :=
      core_consBit_of (core_comp (core_polyBudget c₂' d₂') hx) true
    have hv1 : InP (fun w => decide ((fstWord (sndWord w)).length = p₁ (fstWord (fstWord w)).length + 1)) :=
      inP_of_eq (inP_eqLen hu₁ hbud1) fun w => by simp [List.length_cons, List.length_replicate, p₁]
    have hv2 : InP (fun w => decide ((sndWord (sndWord w)).length = p₂ (fstWord (fstWord w)).length + 1)) :=
      inP_of_eq (inP_eqLen hu₂ hbud2) fun w => by simp [List.length_cons, List.length_replicate, p₂]
    have hvalid : InP (fun w => decide ((fstWord (sndWord w)).length = p₁ (fstWord (fstWord w)).length + 1) &&
        decide ((sndWord (sndWord w)).length = p₂ (fstWord (fstWord w)).length + 1)) :=
      inP_and hv1 hv2
    have hz : CorePolyTimeFn (fun w => pairWord (fstWord (fstWord w))
        (pairWord (fstWord (sndWord w)) (sndWord (sndWord w)))) :=
      core_pair hx (core_pair hu₁ hu₂)
    have hVcomp : InNP (fun w => V (pairWord (pairWord (fstWord (fstWord w))
        (pairWord (fstWord (sndWord w)) (sndWord (sndWord w)))) (sndWord (fstWord w)))) :=
      inSigmaP_comp hV (core_pair hz ha)
    have hnegV : InCoNP (fun w => !(
        (decide ((fstWord (sndWord w)).length = p₁ (fstWord (fstWord w)).length + 1) &&
         decide ((sndWord (sndWord w)).length = p₂ (fstWord (fstWord w)).length + 1)) &&
        V (pairWord (pairWord (fstWord (fstWord w))
          (pairWord (fstWord (sndWord w)) (sndWord (sndWord w)))) (sndWord (fstWord w))))) :=
      (inPiP_compl_iff 1 _).mpr (inSigmaP_and (inP_subset_sigmaP 1 hvalid) hVcomp)
    exact inPiP_or hnegV (inPiP_comp (yapPaddedR_inCoNP hR') hz)
  let cU := 2 * c₁ + c₂' + 5
  let dU := max d₁ d₂'
  let SoundAdv (xa : Word) : Bool :=
    decide (∀ u : Word, u.length ≤ cU * (xa.length + 1) ^ dU → SoundBody (pairWord xa u) = true)
  have hSoundAdv : InCoNP SoundAdv :=
    inPiP_forall_poly (c := cU) (d := dU) hSoundBody fun xa => by simp [SoundAdv]
  -- Predicate 2 (`WitPath ∈ InPiP 2`): for every valid `u₁`, some valid `u₂` is accepted by `V(·, a)`:
  let InnerWit (z : Word) : Bool :=
    let x := fstWord (fstWord (fstWord z))
    let a := sndWord (fstWord (fstWord z))
    let u₁ := sndWord (fstWord z)
    let u₂ := sndWord z
    decide (u₂.length = p₂ x.length + 1) && hasDelim u₂ &&
      V (pairWord (pairWord x (pairWord u₁ u₂)) a)
  have hInnerWit : InNP InnerWit := by
    have hx : CorePolyTimeFn (fun z => fstWord (fstWord (fstWord z))) :=
      core_fst_of (core_fst_of core_fst)
    have ha : CorePolyTimeFn (fun z => sndWord (fstWord (fstWord z))) :=
      core_snd_of (core_fst_of core_fst)
    have hu₁ : CorePolyTimeFn (fun z => sndWord (fstWord z)) := core_snd_of core_fst
    have hu₂ : CorePolyTimeFn sndWord := core_snd
    have hbud2 : CorePolyTimeFn (fun z =>
        true :: List.replicate (p₂ (fstWord (fstWord (fstWord z))).length) true) :=
      core_consBit_of (core_comp (core_polyBudget c₂' d₂') hx) true
    have hv2 : InP (fun z => decide ((sndWord z).length =
        p₂ (fstWord (fstWord (fstWord z))).length + 1)) :=
      inP_of_eq (inP_eqLen hu₂ hbud2) fun z => by simp [List.length_cons, List.length_replicate, p₂]
    have hd2 : InP (fun z => hasDelim (sndWord z)) := inP_comp inP_hasDelim hu₂
    have hVcomp := inSigmaP_comp hV (core_pair (core_pair hx (core_pair hu₁ hu₂)) ha)
    exact inSigmaP_and (inSigmaP_and (inP_subset_sigmaP 1 hv2) (inP_subset_sigmaP 1 hd2)) hVcomp
  let ExistsU2 (xau : Word) : Bool :=
    let x := fstWord (fstWord xau)
    let u₁ := sndWord xau
    !(decide (u₁.length = p₁ x.length + 1) && hasDelim u₁) ||
      decide (∃ u₂ : Word, u₂.length ≤ (c₂' + 1) * (xau.length + 1) ^ d₂' ∧
        InnerWit (pairWord xau u₂) = true)
  have hExistsU2 : InNP ExistsU2 := by
    have hx : CorePolyTimeFn (fun xau => fstWord (fstWord xau)) := core_fst_of core_fst
    have hu₁ : CorePolyTimeFn sndWord := core_snd
    have hbud1 : CorePolyTimeFn (fun xau =>
        true :: List.replicate (p₁ (fstWord (fstWord xau)).length) true) :=
      core_consBit_of (core_comp (core_polyBudget c₁ d₁) hx) true
    have hv1 : InP (fun xau => decide ((sndWord xau).length =
        p₁ (fstWord (fstWord xau)).length + 1)) :=
      inP_of_eq (inP_eqLen hu₁ hbud1) fun xau => by simp [List.length_cons, List.length_replicate, p₁]
    have hguard : InP (fun xau => !(decide ((sndWord xau).length =
        p₁ (fstWord (fstWord xau)).length + 1) && hasDelim (sndWord xau))) :=
      inP_not (inP_and hv1 (inP_comp inP_hasDelim hu₁))
    let E2 (xau : Word) : Bool :=
      decide (∃ u₂ : Word, u₂.length ≤ (c₂' + 1) * (xau.length + 1) ^ d₂' ∧
        InnerWit (pairWord xau u₂) = true)
    have hE2 : InNP E2 :=
      inSigmaP_exists_poly (c := c₂' + 1) (d := d₂') hInnerWit fun xau => by simp [E2]
    exact inSigmaP_or (inP_subset_sigmaP 1 hguard) hE2
  let WitPath (xa : Word) : Bool :=
    decide (∀ u₁ : Word, u₁.length ≤ (c₁ + 1) * (xa.length + 1) ^ d₁ →
      ExistsU2 (pairWord xa u₁) = true)
  have hWitPath : InPiP 2 WitPath :=
    ⟨ExistsU2, c₁ + 1, d₁, hExistsU2, fun xa => by simp [WitPath]⟩
  -- Combine `SoundAdv` (`Π_1 ⊆ Π_2`) and `WitPath` (`Π_2`) under `∃ a`:
  refine ⟨fun xa => SoundAdv xa && WitPath xa, cAdv, dAdv,
    inPiP_and (inPiP_mono_succ hSoundAdv) hWitPath, fun x => ?_⟩
  constructor
  · intro hLx
    let a := adv (M x.length)
    refine ⟨a, hadvM_le x.length, ?_⟩
    simp only [Bool.and_eq_true, SoundAdv, WitPath, decide_eq_true_eq]
    constructor
    · intro u _
      simp only [SoundBody, fstWord_pairWord, sndWord_pairWord]
      cases hval : decide ((fstWord u).length = p₁ x.length + 1) &&
          decide ((sndWord u).length = p₂ x.length + 1) with
      | false => simp
      | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
          cases hVu : V (pairWord (pairWord x (pairWord (fstWord u) (sndWord u))) a) with
          | false => simp
          | true =>
              have hlen := hlen_exact x (fstWord u) (sndWord u) hval.1 hval.2
              have hVu' : V (pairWord (pairWord x (pairWord (fstWord u) (sndWord u)))
                  (adv (pairWord x (pairWord (fstWord u) (sndWord u))).length)) = true := by
                rw [hlen]; exact hVu
              have hRp := (hVspec (pairWord x (pairWord (fstWord u) (sndWord u)))).mpr hVu'
              simp [hRp]
    · intro u₁ _
      simp only [ExistsU2, fstWord_pairWord, sndWord_pairWord]
      cases hguard : decide (u₁.length = p₁ x.length + 1) && hasDelim u₁ with
      | false => simp
      | true =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
          have hy₁_le : (unpad1 u₁).length ≤ p₁ x.length := by
            have hlt := unpad1_length_lt_of_hasDelim hguard.2
            omega
          have hS1 := (hLspec x).mp hLx (unpad1 u₁) hy₁_le
          rcases (hSspec (pairWord x (unpad1 u₁))).mp hS1 with ⟨y₂, hy₂, hRy₂⟩
          have hy₂_le : y₂.length ≤ p₂ x.length := le_trans hy₂ (hB2_le x (unpad1 u₁) hy₁_le)
          let u₂ := pad1 (p₂ x.length) y₂
          have hu₂_len : u₂.length = p₂ x.length + 1 := pad1_length hy₂_le
          have hRp : yapPaddedR R' (pairWord x (pairWord u₁ u₂)) = true := by
            simp only [yapPaddedR, fstWord_pairWord, sndWord_pairWord, hguard.2, u₂,
              hasDelim_pad1, unpad1_pad1, Bool.and_self, ↓reduceIte, R', Bool.and_eq_true,
              decide_eq_true_eq]
            exact ⟨hy₂, hRy₂⟩
          have hVu : V (pairWord (pairWord x (pairWord u₁ u₂)) a) = true := by
            have hlen := hlen_exact x u₁ u₂ hguard.1 hu₂_len
            have h := (hVspec (pairWord x (pairWord u₁ u₂))).mp hRp
            rwa [hlen] at h
          have hx_le : x.length ≤ (pairWord (pairWord x a) u₁).length := by
            rw [pairWord_length, pairWord_length]; omega
          have hu₂_bound : u₂.length ≤ (c₂' + 1) * ((pairWord (pairWord x a) u₁).length + 1) ^ d₂' := by
            have hpow := Nat.pow_le_pow_left (Nat.add_le_add_right hx_le 1) d₂'
            have h1 : 1 ≤ ((pairWord (pairWord x a) u₁).length + 1) ^ d₂' :=
              Nat.one_le_pow _ _ (Nat.succ_pos _)
            rw [hu₂_len, Nat.add_mul, Nat.one_mul]
            have hmul := Nat.mul_le_mul_left c₂' hpow
            dsimp only [p₂]
            omega
          simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
          refine ⟨u₂, hu₂_bound, ?_⟩
          simp only [InnerWit, fstWord_pairWord, sndWord_pairWord, hu₂_len, u₂, hasDelim_pad1,
            decide_true, Bool.and_self, Bool.true_and]
          exact hVu
  · rintro ⟨a, _, hboth⟩
    simp only [Bool.and_eq_true, SoundAdv, WitPath, decide_eq_true_eq] at hboth
    rcases hboth with ⟨hsound, hwit⟩
    refine (hLspec x).mpr fun y₁ hy₁ => ?_
    let u₁ := pad1 (p₁ x.length) y₁
    have hu₁_len : u₁.length = p₁ x.length + 1 := pad1_length hy₁
    have hx_le_xa : x.length ≤ (pairWord x a).length := by rw [pairWord_length]; omega
    have hu₁_bound : u₁.length ≤ (c₁ + 1) * ((pairWord x a).length + 1) ^ d₁ := by
      have hpow := Nat.pow_le_pow_left (Nat.add_le_add_right hx_le_xa 1) d₁
      have h1 : 1 ≤ ((pairWord x a).length + 1) ^ d₁ := Nat.one_le_pow _ _ (Nat.succ_pos _)
      rw [hu₁_len, Nat.add_mul, Nat.one_mul]
      have hmul := Nat.mul_le_mul_left c₁ hpow
      dsimp only [p₁]
      omega
    have hex := hwit u₁ hu₁_bound
    simp only [ExistsU2, fstWord_pairWord, sndWord_pairWord, hu₁_len, u₁, hasDelim_pad1,
      decide_true, Bool.and_self, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hex
    rcases hex with ⟨u₂, _, hIw⟩
    simp only [InnerWit, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
      decide_eq_true_eq] at hIw
    rcases hIw with ⟨⟨hu₂_len, hu₂_del⟩, hVu⟩
    have hu_pair_le : (pairWord u₁ u₂).length ≤ cU * ((pairWord x a).length + 1) ^ dU := by
      have hnx : 1 ≤ (pairWord x a).length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ ((pairWord x a).length + 1) ^ dU := Nat.one_le_pow _ _ hnx
      have hp1 : p₁ x.length ≤ c₁ * ((pairWord x a).length + 1) ^ dU := by
        have h1' := Nat.pow_le_pow_left (Nat.add_le_add_right hx_le_xa 1) d₁
        have h2' := Nat.pow_le_pow_right hnx (le_max_left d₁ d₂')
        exact Nat.mul_le_mul_left c₁ (le_trans h1' h2')
      have hp2 : p₂ x.length ≤ c₂' * ((pairWord x a).length + 1) ^ dU := by
        have h1' := Nat.pow_le_pow_left (Nat.add_le_add_right hx_le_xa 1) d₂'
        have h2' := Nat.pow_le_pow_right hnx (le_max_right d₁ d₂')
        exact Nat.mul_le_mul_left c₂' (le_trans h1' h2')
      rw [pairWord_length, hu₁_len, hu₂_len]
      dsimp only [cU]
      simp only [Nat.add_mul, Nat.mul_assoc]
      omega
    have hsb := hsound (pairWord u₁ u₂) hu_pair_le
    simp only [SoundBody, fstWord_pairWord, sndWord_pairWord, hu₁_len, hu₂_len, decide_true,
      Bool.and_self, hVu, Bool.not_true, Bool.false_or, yapPaddedR, u₁,
      hasDelim_pad1, hu₂_del, ↓reduceIte, unpad1_pad1, R'] at hsb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb
    exact (hSspec (pairWord x y₁)).mpr ⟨unpad1 u₂, hsb.1, hsb.2⟩

/-- **Yap's Polynomial Hierarchy Collapse (`conp_in_np_poly_implies_ph_sigma3`):**
If `co-NP ⊆ NP / poly`, then `Σ_3^P = Π_3^P` and `PH = Σ_3^P`. -/
theorem conp_in_np_poly_implies_ph_sigma3
    (hadv : ∀ L : Word → Bool, InCoNP L → InNPAdvice L) :
    (∀ m : Nat, 3 ≤ m → ∀ L : Word → Bool,
      (InSigmaP m L ↔ InSigmaP 3 L) ∧ (InPiP m L ↔ InSigmaP 3 L)) ∧
    (∀ L : Word → Bool, InPH L ↔ InSigmaP 3 L) :=
  ph_upward_collapse (by omega) (conp_in_np_poly_implies_pi3_subset_sigma3 hadv)

/-! ## Section 4: Buhrman–Fortnow (1999) Level-`k` (`k ≥ 2`) No-Search Easy/Hard & Prefix Self-Reduction -/

/-- One step of the bit-by-bit prefix self-reduction loop: given a `CorePolyTimeFn` predicate
`isNeg : Word → Bool` on `pairWord y (pairWord a pref)` and current accumulator `acc`, appends
`true` if `isNeg (pairWord y (pairWord a (acc ++ [true])))` holds and `false` otherwise. -/
def selfReduceStep (isNeg : Word → Bool) (_ : Bool) (acc u : Word) : Word :=
  let y := fstWord u
  let a := sndWord u
  if isNeg (pairWord y (pairWord a (acc ++ [true]))) then acc ++ [true] else acc ++ [false]

private theorem selfReduceStep_core {isNeg : Word → Bool} (hisNeg : InP isNeg) :
    CorePolyTimeFn (fun p =>
      selfReduceStep isNeg ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hu : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hy : CorePolyTimeFn (fun p => fstWord (sndWord (sndWord p))) := core_fst_of hu
  have ha : CorePolyTimeFn (fun p => sndWord (sndWord (sndWord p))) := core_snd_of hu
  have haccT : CorePolyTimeFn (fun p => fstWord (sndWord p) ++ [true]) :=
    core_append hacc (core_const [true])
  have haccF : CorePolyTimeFn (fun p => fstWord (sndWord p) ++ [false]) :=
    core_append hacc (core_const [false])
  have hcond : InP (fun p => isNeg (pairWord (fstWord (sndWord (sndWord p)))
      (pairWord (sndWord (sndWord (sndWord p))) (fstWord (sndWord p) ++ [true])))) :=
    inP_comp hisNeg (core_pair hy (core_pair ha haccT))
  refine (core_iteBool hcond haccT haccF).of_eq fun p => ?_
  unfold selfReduceStep
  rfl

/-- Concrete `CorePolyTimeFn` bit-by-bit prefix self-reducer of length `c₂ * (|y| + 1)^d₂ + 1`
guided by `isNeg`. -/
def selfReducePrefix (isNeg : Word → Bool) (c₂ d₂ : Nat) (u : Word) : Word :=
  (true :: List.replicate (c₂ * ((fstWord u).length + 1) ^ d₂) true).foldl
    (fun acc b => selfReduceStep isNeg b acc u) []

/-- `selfReducePrefix isNeg c₂ d₂` belongs to `CorePolyTimeFn` (`↔ BMPolyTimeFn`) whenever
`isNeg ∈ InP`. -/
theorem core_selfReducePrefix {isNeg : Word → Bool} (hisNeg : InP isNeg) (c₂ d₂ : Nat) :
    CorePolyTimeFn (selfReducePrefix isNeg c₂ d₂) := by
  have hxs : CorePolyTimeFn (fun u =>
      true :: List.replicate (c₂ * ((fstWord u).length + 1) ^ d₂) true) :=
    core_consBit_of (core_comp (core_polyBudget c₂ d₂) core_fst) true
  let cB := c₂ + 1
  -- Guard step count inside the invariant by pairing a countdown budget with `acc`:
  let stepGuard (_ : Bool) (st u : Word) : Word :=
    let rem := fstWord st
    let acc := sndWord st
    if rem.isEmpty then st
    else pairWord rem.tail (selfReduceStep isNeg true acc u)
  have hstepGuard : CorePolyTimeFn (fun p =>
      stepGuard ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hst : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
    have hu : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
    have hrem : CorePolyTimeFn (fun p => fstWord (fstWord (sndWord p))) := core_fst_of hst
    have hacc : CorePolyTimeFn (fun p => sndWord (fstWord (sndWord p))) := core_snd_of hst
    have hsr := core_comp (selfReduceStep_core hisNeg)
      (core_pair (core_const [true]) (core_pair hacc hu))
    refine (core_iteBool (inP_isEmpty hrem) hst (core_pair (core_tailW_of hrem) hsr)).of_eq fun p => ?_
    simp only [stepGuard, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
  let B (u : Word) : Nat := c₂ * ((fstWord u).length + 1) ^ d₂ + 1
  let P : Word → Word → Prop := fun u st =>
    ∃ rem acc, st = pairWord rem acc ∧ rem.length + acc.length = B u
  have hloop := core_loopBits_bounded hxs (core_pair hxs (core_const [])) hstepGuard
    P (3 * c₂ + 4) d₂
    (fun u => ⟨true :: List.replicate (c₂ * ((fstWord u).length + 1) ^ d₂) true, [], rfl, by
      simp [B]⟩)
    (fun u _ st ⟨rem, acc, hst, hsum⟩ => by
      subst hst
      have hfu : (fstWord u).length ≤ u.length := fstWord_length_le u
      have h1 : 1 ≤ (u.length + 1) ^ d₂ := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hB_le : B u ≤ (c₂ + 1) * (u.length + 1) ^ d₂ := by
        have hpow := Nat.pow_le_pow_left (Nat.add_le_add_right hfu 1) d₂
        dsimp only [B]
        rw [Nat.add_mul, Nat.one_mul]
        have := Nat.mul_le_mul_left c₂ hpow
        omega
      refine ⟨?_, ?_⟩
      · rw [pairWord_length]
        have : 3 * c₂ + 4 = 3 * (c₂ + 1) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        omega
      · cases rem with
        | nil => exact ⟨[], acc, by simp [stepGuard], hsum⟩
        | cons r rs =>
            refine ⟨rs, selfReduceStep isNeg true acc u, by simp [stepGuard], ?_⟩
            have hslen : (selfReduceStep isNeg true acc u).length = acc.length + 1 := by
              unfold selfReduceStep; dsimp only; split_ifs <;> simp
            rw [hslen]
            simp only [List.length_cons] at hsum
            omega)
  have hfold_eq : ∀ (xs rem acc u : Word), xs.length = rem.length →
      xs.foldl (fun st b => stepGuard b st u) (pairWord rem acc) =
        pairWord [] (xs.foldl (fun a b => selfReduceStep isNeg b a u) acc) := by
    intro xs
    induction xs with
    | nil =>
        intro rem acc u hlen
        cases rem with
        | nil => rfl
        | cons _ _ => simp at hlen
    | cons b bs ih =>
        intro rem acc u hlen
        cases rem with
        | nil => simp at hlen
        | cons r rs =>
            simp only [List.foldl_cons, stepGuard, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            have hstep_indep : selfReduceStep isNeg true acc u = selfReduceStep isNeg b acc u := rfl
            rw [hstep_indep]
            exact ih rs (selfReduceStep isNeg b acc u) u (by simp at hlen; exact hlen)
  exact (core_snd_of hloop).of_eq fun u => by
    rw [hfold_eq _ _ [] u rfl, sndWord_pairWord]
    rfl

/-- Exact length and prefix-invariant soundness of `selfReducePrefix`. -/
theorem selfReducePrefix_spec (isNeg : Word → Bool) (c₂ d₂ : Nat) (y a : Word) :
    (selfReducePrefix isNeg c₂ d₂ (pairWord y a)).length = c₂ * (y.length + 1) ^ d₂ + 1 ∧
    ∀ (R : Word → Bool),
      let m := c₂ * (y.length + 1) ^ d₂ + 1
      let Ext (pref : Word) : Prop :=
        pref.length ≤ m ∧ ∃ suf : Word, (pref ++ suf).length = m ∧ R (pref ++ suf) = true
      (∀ pref : Word, pref.length ≤ m →
        (isNeg (pairWord y (pairWord a pref)) = true ↔ Ext pref)) →
      Ext [] →
      R (selfReducePrefix isNeg c₂ d₂ (pairWord y a)) = true := by
  set m := c₂ * (y.length + 1) ^ d₂ + 1
  have hlen_fold : ∀ (k : Nat) (acc : Word),
      ((List.replicate k true).foldl
        (fun a' b => selfReduceStep isNeg b a' (pairWord y a)) acc).length = acc.length + k := by
    intro k
    induction k with
    | zero => intro acc; simp
    | succ k ih =>
        intro acc
        rw [List.replicate_succ, List.foldl_cons, ih]
        have hs : (selfReduceStep isNeg true acc (pairWord y a)).length = acc.length + 1 := by
          unfold selfReduceStep; dsimp only; split_ifs <;> simp
        rw [hs]; omega
  have hlen : (selfReducePrefix isNeg c₂ d₂ (pairWord y a)).length = m := by
    unfold selfReducePrefix
    simp only [fstWord_pairWord, ← List.replicate_succ]
    simpa [m] using hlen_fold m []
  refine ⟨hlen, fun R => ?_⟩
  dsimp only
  intro hexact hExt0
  let Ext (pref : Word) : Prop :=
    pref.length ≤ m ∧ ∃ suf : Word, (pref ++ suf).length = m ∧ R (pref ++ suf) = true
  have hinv : ∀ (k : Nat) (acc : Word), acc.length + k = m → Ext acc →
      Ext ((List.replicate k true).foldl
        (fun a' b => selfReduceStep isNeg b a' (pairWord y a)) acc) := by
    intro k
    induction k with
    | zero => intro acc _ hacc; simpa using hacc
    | succ k ih =>
        intro acc hsum hacc
        rw [List.replicate_succ, List.foldl_cons]
        have hstep_len : (selfReduceStep isNeg true acc (pairWord y a)).length = acc.length + 1 := by
          unfold selfReduceStep; dsimp only; split_ifs <;> simp
        refine ih _ (by omega) ?_
        unfold selfReduceStep
        simp only [fstWord_pairWord, sndWord_pairWord]
        have hleT : (acc ++ [true]).length ≤ m := by simp; omega
        have hleF : (acc ++ [false]).length ≤ m := by simp; omega
        cases hT : isNeg (pairWord y (pairWord a (acc ++ [true]))) with
        | true =>
            simp only [↓reduceIte]
            exact (hexact (acc ++ [true]) hleT).mp hT
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rcases hacc with ⟨_, suf, hsuflen, hRsuf⟩
            cases suf with
            | nil =>
                simp only [List.append_nil] at hsuflen
                omega
            | cons b bs =>
                cases b with
                | false =>
                    refine ⟨hleF, bs, ?_, ?_⟩
                    · simpa [List.append_assoc] using hsuflen
                    · simpa [List.append_assoc] using hRsuf
                | true =>
                    have hExtT : Ext (acc ++ [true]) :=
                      ⟨hleT, bs, by simpa [List.append_assoc] using hsuflen,
                        by simpa [List.append_assoc] using hRsuf⟩
                    have hTt : isNeg (pairWord y (pairWord a (acc ++ [true]))) = true :=
                      (hexact (acc ++ [true]) hleT).mpr hExtT
                    simp [hT] at hTt
  have hfin : Ext (selfReducePrefix isNeg c₂ d₂ (pairWord y a)) := by
    unfold selfReducePrefix
    simp only [fstWord_pairWord, ← List.replicate_succ]
    exact hinv m [] (by simp [m]) hExt0
  rcases hfin with ⟨_, suf, hsuflen, hRsuf⟩
  have hsuf_nil : suf = [] := by
    have : suf.length = 0 := by
      simp only [List.length_append, hlen] at hsuflen
      omega
    exact List.eq_nil_of_length_eq_zero this
  simpa [hsuf_nil] using hRsuf

/-- Boolean truth-table soundness for `WitnessInL`: if any witness disjunct fires under the 1-query
equation `(if a then t else f) = xor e (!l)`, then `l = true`. -/
private theorem bf99_witBody_bool_sound :
    ∀ f t e a l : Bool,
      (if a then t else f) = xor e (!l) →
      ((!f && t && e && a) || (f && !t && !e && a) || (f && t && e) || (!f && !t && !e)) = true →
      l = true := by
  decide

/-- Boolean truth-table hard-case exactness: when `l = true` and no witness disjunct fires under
`(if a then t else f) = xor e (!l)`, `f && !t` equals `e`. -/
private theorem bf99_witBody_bool_hard :
    ∀ f t e a : Bool,
      (if a then t else f) = e →
      ((!f && t && e && a) || (f && !t && !e && a) || (f && t && e) || (!f && !t && !e)) = false →
      (f && !t) = e := by
  decide

/-- Absorbing a polynomial-length universal quantifier over any `Π_k^P` kernel into `Π_{k+1}^P`. -/
private theorem inPiP_forall_poly_succ {k : Nat} {R L : Word → Bool} {c d : Nat}
    (hR : InPiP k R)
    (hspec : ∀ x : Word, L x = true ↔
      ∀ w : Word, w.length ≤ c * (x.length + 1) ^ d → R (pairWord x w) = true) :
    InPiP (k + 1) L := by
  cases k with
  | zero => exact ⟨R, c, d, hR, hspec⟩
  | succ j => exact inPiP_mono_succ (inPiP_forall_poly hR hspec)

/-- **Buhrman–Fortnow (1999) / Hemaspaandra–Hemaspaandra–Hempel (1997) Level-`k` (`k ≥ 2`)
No-Search Easy/Hard Collapse (`levelk_parallel2_collapse_pi_to_sigma`):**
For every `k ≥ 2`, if `P^{Σ_k^P[1]} = P^{Σ_k^P_{||}[2]}`, then `Π_k^P ⊆ Σ_k^P`. -/
theorem levelk_parallel2_collapse_pi_to_sigma {k : Nat} (hk : 2 ≤ k)
    (heq : ∀ L : Word → Bool,
      InPQueryClass 1 (InSigmaP k) L ↔ InPParallelQueryClass 2 (InSigmaP k) L) :
    ∀ L : Word → Bool, InPiP k L → InSigmaP k L := by
  classical
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  intro L hL_orig
  rcases hL_orig with ⟨S, c₁, d₁, hS, hLspec⟩
  have hL : InPiP (k' + 2) L := ⟨S, c₁, d₁, hS, hLspec⟩
  rcases hS with ⟨R, c₂, d₂, hR, hSspec⟩
  -- Normalize the inner `∃ b` length bound to a polynomial depending only on `y.length`:
  let c₂' := c₂ * (2 * c₁ + 4) ^ d₂
  let d₂' := max 1 d₁ * d₂
  have hB2_le : ∀ y a : Word, a.length ≤ c₁ * (y.length + 1) ^ d₁ →
      c₂ * ((pairWord y a).length + 1) ^ d₂ ≤ c₂' * (y.length + 1) ^ d₂' := by
    intro y a ha
    have hny : 1 ≤ y.length + 1 := Nat.succ_pos _
    have hy1 : y.length + 1 ≤ (y.length + 1) ^ max 1 d₁ := Nat.le_self_pow (by omega) _
    have ha1 : a.length ≤ c₁ * (y.length + 1) ^ max 1 d₁ :=
      le_trans ha (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hny (le_max_right _ _)))
    have h1m : 1 ≤ (y.length + 1) ^ max 1 d₁ := Nat.one_le_pow _ _ hny
    have hpw : (pairWord y a).length + 1 ≤ (2 * c₁ + 4) * (y.length + 1) ^ max 1 d₁ := by
      rw [pairWord_length]
      simp only [Nat.add_mul, Nat.mul_assoc]
      omega
    have hpow := Nat.pow_le_pow_left hpw d₂
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    calc c₂ * ((pairWord y a).length + 1) ^ d₂
        ≤ c₂ * ((2 * c₁ + 4) ^ d₂ * (y.length + 1) ^ d₂') := Nat.mul_le_mul_left c₂ hpow
      _ = c₂' * (y.length + 1) ^ d₂' := (Nat.mul_assoc _ _ _).symm
  -- Inner `Π_{k'}^P` predicate on `(pairWord y a, u)` checking delimiter, exact inner length bound, and `R`:
  let Rdel (yau : Word) : Bool :=
    let ya := fstWord yau
    let u := sndWord yau
    hasDelim u &&
    decide ((unpad1 u).length ≤ c₂ * (ya.length + 1) ^ d₂) &&
    R (pairWord ya (unpad1 u))
  have hRdel : InPiP k' Rdel := by
    have hdel : InP (fun yau => hasDelim (sndWord yau)) := inP_comp inP_hasDelim core_snd
    have hlen : InP (fun yau =>
        decide ((unpad1 (sndWord yau)).length ≤ c₂ * ((fstWord yau).length + 1) ^ d₂)) :=
      inP_len_le_poly (core_comp core_unpad1 core_snd) core_fst c₂ d₂
    have hRc := inPiP_comp hR (core_pair core_fst (core_comp core_unpad1 core_snd))
    exact inPiP_and (inPiP_and (inP_subset_piP k' hdel) (inP_subset_piP k' hlen)) hRc
  -- Concrete `Σ_{k'+1}^P` prefix-extension language `ExtLang` on `z = pairWord y (pairWord a pref)`:
  let mLen (n : Nat) : Nat := c₂' * (n + 1) ^ d₂' + 1
  let ExtBody (zs : Word) : Bool :=
    let z := fstWord zs
    let suf := sndWord zs
    let y := fstWord z
    let a := fstWord (sndWord z)
    let pref := sndWord (sndWord z)
    decide (a.length ≤ c₁ * (y.length + 1) ^ d₁) &&
    decide ((pref ++ suf).length = mLen y.length) &&
    Rdel (pairWord (pairWord y a) (pref ++ suf))
  have hExtBody : InPiP k' ExtBody := by
    have hy : CorePolyTimeFn (fun zs => fstWord (fstWord zs)) := core_fst_of core_fst
    have ha : CorePolyTimeFn (fun zs => fstWord (sndWord (fstWord zs))) :=
      core_fst_of (core_snd_of core_fst)
    have hpref : CorePolyTimeFn (fun zs => sndWord (sndWord (fstWord zs))) :=
      core_snd_of (core_snd_of core_fst)
    have hsuf : CorePolyTimeFn sndWord := core_snd
    have hps : CorePolyTimeFn (fun zs => sndWord (sndWord (fstWord zs)) ++ sndWord zs) :=
      core_append hpref hsuf
    have hbudM : CorePolyTimeFn (fun zs =>
        true :: List.replicate (c₂' * ((fstWord (fstWord zs)).length + 1) ^ d₂') true) :=
      core_consBit_of (core_comp (core_polyBudget c₂' d₂') hy) true
    have hga : InP (fun zs => decide ((fstWord (sndWord (fstWord zs))).length ≤
        c₁ * ((fstWord (fstWord zs)).length + 1) ^ d₁)) :=
      inP_len_le_poly ha hy c₁ d₁
    have hgm : InP (fun zs => decide ((sndWord (sndWord (fstWord zs)) ++ sndWord zs).length =
        mLen (fstWord (fstWord zs)).length)) :=
      inP_of_eq (inP_eqLen hps hbudM) fun zs => by simp [List.length_cons, List.length_replicate, mLen]
    have hRc := inPiP_comp hRdel (core_pair (core_pair hy ha) hps)
    exact inPiP_and (inPiP_and (inP_subset_piP k' hga) (inP_subset_piP k' hgm)) hRc
  let ExtLang (z : Word) : Bool :=
    decide (∃ suf : Word, suf.length ≤ (c₂' + 1) * (z.length + 1) ^ d₂' ∧
      ExtBody (pairWord z suf) = true)
  have hExtLang : InSigmaP (k' + 1) ExtLang :=
    ⟨ExtBody, c₂' + 1, d₂', hExtBody, fun z => by simp [ExtLang]⟩
  -- Equivalence of `ExtLang (pairWord y (pairWord a pref))` with exact suffix existence:
  have hExtLang_iff : ∀ y a pref : Word,
      a.length ≤ c₁ * (y.length + 1) ^ d₁ →
      (ExtLang (pairWord y (pairWord a pref)) = true ↔
        pref.length ≤ mLen y.length ∧
        ∃ suf : Word, (pref ++ suf).length = mLen y.length ∧
          Rdel (pairWord (pairWord y a) (pref ++ suf)) = true) := by
    intro y a pref ha
    simp only [ExtLang, decide_eq_true_eq, ExtBody, fstWord_pairWord, sndWord_pairWord,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨suf, _, ⟨_, hlen⟩, hRd⟩
      exact ⟨by simp only [List.length_append] at hlen; omega, suf, hlen, hRd⟩
    · rintro ⟨_, suf, hlen, hRd⟩
      have hy_le : y.length ≤ (pairWord y (pairWord a pref)).length := by
        rw [pairWord_length]; omega
      have hsuf_le : suf.length ≤ (c₂' + 1) * ((pairWord y (pairWord a pref)).length + 1) ^ d₂' := by
        have hpow := Nat.pow_le_pow_left (Nat.add_le_add_right hy_le 1) d₂'
        have h1 : 1 ≤ ((pairWord y (pairWord a pref)).length + 1) ^ d₂' :=
          Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hsl : suf.length ≤ mLen y.length := by simp only [List.length_append] at hlen; omega
        dsimp only [mLen] at hsl
        rw [Nat.add_mul, Nat.one_mul]
        have := Nat.mul_le_mul_left c₂' hpow
        omega
      exact ⟨suf, hsuf_le, ⟨ha, hlen⟩, hRd⟩
  -- Construct `xorExtLang z := xor (ExtLang z) (!L (fstWord z))` in `P^{Σ_{k'+2}^P_{||}[2]}`:
  let xorExtLang (z : Word) : Bool := xor (ExtLang z) (!L (fstWord z))
  have hxor_par2 : InPParallelQueryClass 2 (InSigmaP (k' + 2)) xorExtLang := by
    have hnotL : InSigmaP (k' + 2) (fun y => !L y) := (inSigmaP_compl_iff (k' + 2) L).mpr hL
    let O := taggedUnion ExtLang (fun y => !L y)
    have hO : InSigmaP (k' + 2) O :=
      inSigmaP_taggedUnion (inSigmaP_mono_succ hExtLang) hnotL
    let qs : Fin 2 → Word → Word :=
      fun i => Fin.cases (fun z => false :: z) (fun _ z => true :: fstWord z) i
    have hqs : ∀ i : Fin 2, CorePolyTimeFn (qs i) :=
      fun i => Fin.cases (core_consBit false) (fun _ => core_consBit_of core_fst true) i
    refine ⟨O, hO, ⟨qs, hqs, fun v _ => xor (v 0) (v 1), fun _ => inP_const _⟩, fun z => rfl⟩
  -- Apply the hypothesis `P^{Σ_{k'+2}^P[1]} = P^{Σ_{k'+2}^P_{||}[2]}` to obtain a 1-query machine:
  rcases (heq xorExtLang).mpr hxor_par2 with ⟨A, hA, M, hM⟩
  cases M with
  | query q hq onFalse onTrue =>
      cases onFalse with
      | leaf outF houtF =>
          cases onTrue with
          | leaf outT houtT =>
              have hM_eq : ∀ z : Word,
                  (if A (q z) then outT z else outF z) = xor (ExtLang z) (!L (fstWord z)) :=
                fun z => hM z
              -- Branch 1 (`WitnessInL ∈ Σ_{k'+2}^P`):
              let WitBody (zap : Word) : Bool :=
                let y := fstWord zap
                let ap := sndWord zap
                let a := fstWord ap
                let pref := sndWord ap
                let z := pairWord y (pairWord a pref)
                decide (a.length ≤ c₁ * (y.length + 1) ^ d₁) &&
                decide (pref.length ≤ mLen y.length) &&
                ((!outF z && outT z && ExtLang z && A (q z)) ||
                 (outF z && !outT z && !ExtLang z && A (q z)) ||
                 (outF z && outT z && ExtLang z) ||
                 (!outF z && !outT z && !ExtLang z))
              have hWitBody : InSigmaP (k' + 2) WitBody := by
                have hy : CorePolyTimeFn fstWord := core_fst
                have ha : CorePolyTimeFn (fun zap => fstWord (sndWord zap)) := core_fst_of core_snd
                have hpref : CorePolyTimeFn (fun zap => sndWord (sndWord zap)) := core_snd_of core_snd
                have hz : CorePolyTimeFn (fun zap =>
                    pairWord (fstWord zap) (pairWord (fstWord (sndWord zap)) (sndWord (sndWord zap)))) :=
                  core_pair hy (core_pair ha hpref)
                have hga : InP (fun zap =>
                    decide ((fstWord (sndWord zap)).length ≤ c₁ * ((fstWord zap).length + 1) ^ d₁)) :=
                  inP_len_le_poly ha hy c₁ d₁
                have hbudM : CorePolyTimeFn (fun zap =>
                    true :: List.replicate (c₂' * ((fstWord zap).length + 1) ^ d₂') true) :=
                  core_consBit_of (core_comp (core_polyBudget c₂' d₂') hy) true
                have hgp : InP (fun zap =>
                    decide ((sndWord (sndWord zap)).length ≤ mLen (fstWord zap).length)) :=
                  inP_of_eq (inP_leLen hpref hbudM) fun zap => by
                    simp [List.length_cons, List.length_replicate, mLen]
                have hoF : InP (fun zap => outF (pairWord (fstWord zap)
                    (pairWord (fstWord (sndWord zap)) (sndWord (sndWord zap))))) := inP_comp houtF hz
                have hoT : InP (fun zap => outT (pairWord (fstWord zap)
                    (pairWord (fstWord (sndWord zap)) (sndWord (sndWord zap))))) := inP_comp houtT hz
                have hE_S : InSigmaP (k' + 2) (fun zap => ExtLang (pairWord (fstWord zap)
                    (pairWord (fstWord (sndWord zap)) (sndWord (sndWord zap))))) :=
                  inSigmaP_mono_succ (inSigmaP_comp hExtLang hz)
                have hE_not : InSigmaP (k' + 2) (fun zap => !ExtLang (pairWord (fstWord zap)
                    (pairWord (fstWord (sndWord zap)) (sndWord (sndWord zap))))) :=
                  inPiP_subset_sigma_succ ((inPiP_compl_iff (k' + 1) _).mpr (inSigmaP_comp hExtLang hz))
                have hAq : InSigmaP (k' + 2) (fun zap => A (q (pairWord (fstWord zap)
                    (pairWord (fstWord (sndWord zap)) (sndWord (sndWord zap)))))) :=
                  inSigmaP_comp hA (core_comp hq hz)
                have hd1 := inSigmaP_and (inSigmaP_and
                  (inP_subset_sigmaP (k' + 2) (inP_and (inP_not hoF) hoT)) hE_S) hAq
                have hd2 := inSigmaP_and (inSigmaP_and
                  (inP_subset_sigmaP (k' + 2) (inP_and hoF (inP_not hoT))) hE_not) hAq
                have hd3 := inSigmaP_and (inP_subset_sigmaP (k' + 2) (inP_and hoF hoT)) hE_S
                have hd4 := inSigmaP_and (inP_subset_sigmaP (k' + 2)
                  (inP_and (inP_not hoF) (inP_not hoT))) hE_not
                exact inSigmaP_and (inP_subset_sigmaP (k' + 2) (inP_and hga hgp))
                  (inSigmaP_or (inSigmaP_or (inSigmaP_or hd1 hd2) hd3) hd4)
              let cAP := 2 * c₁ + c₂' + 2
              let dAP := max d₁ d₂'
              let WitnessInL (y : Word) : Bool :=
                decide (∃ ap : Word, ap.length ≤ cAP * (y.length + 1) ^ dAP ∧
                  WitBody (pairWord y ap) = true)
              have hWitnessInL : InSigmaP (k' + 2) WitnessInL :=
                inSigmaP_exists_poly (c := cAP) (d := dAP) hWitBody fun y => by simp [WitnessInL]
              -- Soundness of Branch 1: `WitnessInL y = true → L y = true`.
              have hWit_sound : ∀ y : Word, WitnessInL y = true → L y = true := by
                intro y hwy
                simp only [WitnessInL, decide_eq_true_eq] at hwy
                rcases hwy with ⟨ap, _, hwb⟩
                simp only [WitBody, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true] at hwb
                set z := pairWord y (pairWord (fstWord ap) (sndWord ap))
                have hz_eq := hM_eq z
                simp only [z, fstWord_pairWord] at hz_eq
                exact bf99_witBody_bool_sound (outF z) (outT z) (ExtLang z) (A (q z)) (L y)
                  hz_eq hwb.2
              -- Hard-case exactness: if `L y = true` and `WitnessInL y = false`, then
              -- `isNeg z := outF z && !outT z` decides `ExtLang z` on all `(a, pref)` in range!
              let isNeg (z : Word) : Bool := outF z && !outT z
              have hisNeg : InP isNeg := inP_and houtF (inP_not houtT)
              have hHard_exact : ∀ y : Word, L y = true → WitnessInL y = false →
                  ∀ a pref : Word,
                    a.length ≤ c₁ * (y.length + 1) ^ d₁ →
                    pref.length ≤ mLen y.length →
                    (isNeg (pairWord y (pairWord a pref)) = true ↔
                      ExtLang (pairWord y (pairWord a pref)) = true) := by
                intro y hLy hnotWit a pref ha hpref
                set z := pairWord y (pairWord a pref)
                have hz_eq := hM_eq z
                simp only [z, fstWord_pairWord, hLy, Bool.not_true, Bool.xor_false] at hz_eq
                have hap_le : (pairWord a pref).length ≤ cAP * (y.length + 1) ^ dAP := by
                  have hny : 1 ≤ y.length + 1 := Nat.succ_pos _
                  have h1 : 1 ≤ (y.length + 1) ^ dAP := Nat.one_le_pow _ _ hny
                  have ha' : a.length ≤ c₁ * (y.length + 1) ^ dAP :=
                    le_trans ha (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hny (le_max_left _ _)))
                  have hp' : pref.length ≤ c₂' * (y.length + 1) ^ dAP + 1 :=
                    le_trans hpref (Nat.add_le_add_right
                      (Nat.mul_le_mul_left c₂' (Nat.pow_le_pow_right hny (le_max_right _ _))) 1)
                  rw [pairWord_length]
                  dsimp only [cAP]
                  simp only [Nat.add_mul, Nat.mul_assoc]
                  omega
                have hno_body : WitBody (pairWord y (pairWord a pref)) = false := by
                  cases hb : WitBody (pairWord y (pairWord a pref)) with
                  | false => rfl
                  | true =>
                      have hwt : WitnessInL y = true := by
                        simp only [WitnessInL, decide_eq_true_eq]
                        exact ⟨pairWord a pref, hap_le, hb⟩
                      simp [hnotWit] at hwt
                simp only [WitBody, fstWord_pairWord, sndWord_pairWord, ha, hpref, decide_true,
                  Bool.and_self, Bool.true_and] at hno_body
                have hbe : (outF z && !outT z) = ExtLang z :=
                  bf99_witBody_bool_hard (outF z) (outT z) (ExtLang z) (A (q z)) hz_eq hno_body
                change (outF z && !outT z) = true ↔ ExtLang z = true
                rw [hbe]
              -- Branch 2 (`SelfReducedInL ∈ Π_{k'+1}^P ⊆ Σ_{k'+2}^P`):
              let SRCheck (ya : Word) : Bool :=
                Rdel (pairWord ya (selfReducePrefix isNeg c₂' d₂' ya))
              have hSRCheck : InPiP k' SRCheck :=
                inPiP_comp hRdel (core_pair core_id (core_selfReducePrefix hisNeg c₂' d₂'))
              let SelfReducedInL (y : Word) : Bool :=
                decide (∀ a : Word, a.length ≤ c₁ * (y.length + 1) ^ d₁ →
                  SRCheck (pairWord y a) = true)
              have hSelfReducedInL : InPiP (k' + 1) SelfReducedInL :=
                inPiP_forall_poly_succ (c := c₁) (d := d₁) hSRCheck fun y => by
                  simp [SelfReducedInL]
              -- Soundness of Branch 2: `SelfReducedInL y = true → L y = true`.
              have hSR_sound : ∀ y : Word, SelfReducedInL y = true → L y = true := by
                intro y hsry
                simp only [SelfReducedInL, decide_eq_true_eq] at hsry
                refine (hLspec y).mpr fun a ha => ?_
                have hck := hsry a ha
                simp only [SRCheck, Rdel, fstWord_pairWord, sndWord_pairWord,
                  Bool.and_eq_true, decide_eq_true_eq] at hck
                exact (hSspec (pairWord y a)).mpr ⟨unpad1 (selfReducePrefix isNeg c₂' d₂' (pairWord y a)),
                  hck.1.2, hck.2⟩
              -- Combine Branch 1 (`Σ_{k'+2}^P`) and Branch 2 (`Π_{k'+1}^P ⊆ Σ_{k'+2}^P`):
              refine inSigmaP_of_eq
                (inSigmaP_or hWitnessInL (inPiP_subset_sigma_succ hSelfReducedInL)) fun y => ?_
              apply Bool.eq_iff_iff.mpr
              rw [Bool.or_eq_true]
              constructor
              · rintro (h1 | h2)
                · exact hWit_sound y h1
                · exact hSR_sound y h2
              · intro hLy
                cases hwy : WitnessInL y with
                | true => exact Or.inl rfl
                | false =>
                    refine Or.inr ?_
                    simp only [SelfReducedInL, decide_eq_true_eq]
                    intro a ha
                    have hsr := (selfReducePrefix_spec isNeg c₂' d₂' y a).2
                      (fun u => Rdel (pairWord (pairWord y a) u))
                    have hexact : ∀ pref : Word, pref.length ≤ mLen y.length →
                        (isNeg (pairWord y (pairWord a pref)) = true ↔
                          pref.length ≤ mLen y.length ∧
                          ∃ suf : Word, (pref ++ suf).length = mLen y.length ∧
                            Rdel (pairWord (pairWord y a) (pref ++ suf)) = true) :=
                      fun pref hp =>
                        (hHard_exact y hLy hwy a pref ha hp).trans (hExtLang_iff y a pref ha)
                    have hExt0 : ([] : Word).length ≤ mLen y.length ∧
                        ∃ suf : Word, (([] : Word) ++ suf).length = mLen y.length ∧
                          Rdel (pairWord (pairWord y a) (([] : Word) ++ suf)) = true := by
                      refine ⟨Nat.zero_le _, ?_⟩
                      have hSa := (hLspec y).mp hLy a ha
                      rcases (hSspec (pairWord y a)).mp hSa with ⟨b, hb, hRb⟩
                      have hb_le : b.length ≤ c₂' * (y.length + 1) ^ d₂' :=
                        le_trans hb (hB2_le y a ha)
                      refine ⟨pad1 (c₂' * (y.length + 1) ^ d₂') b,
                        by simpa [mLen] using pad1_length hb_le, ?_⟩
                      simp only [List.nil_append, Rdel, fstWord_pairWord, sndWord_pairWord,
                        hasDelim_pad1, unpad1_pad1, Bool.and_eq_true, decide_eq_true_eq,
                        Bool.true_and]
                      exact ⟨hb, hRb⟩
                    exact hsr hexact hExt0

end PNP.BF99
