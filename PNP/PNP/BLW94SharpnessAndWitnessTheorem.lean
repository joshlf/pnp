/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.BLW94AlmostClassesCore

/-!
# Book–Lutz–Wagner (1994) Sharpness Counterexamples & Executable `decide` Witnesses

Sharpness contrasts and executable finite-prefix witnesses for Ronald V. Book, Jack H. Lutz,
and Klaus W. Wagner (1994), *"An observation on probability versus randomness with applications
to complexity classes"*, *Mathematical Systems Theory* **27**(3):201–209, May 1994
(`doi:10.1007/bf01578842`).

## Contents

1. **Sharpness Counterexample 1 — Why Finite-Variation Closure Is Necessary
   (`blw94_non_invariant_class_escape`):**
   The effective `Σ⁰_2` cylinder class `Cyl [true]` contains an algorithmically random oracle `R`,
   yet violates `ClosedUnderFiniteVariations` and fails `HasFullMeasure` (`μ(Cyl [true]) = 1/2 < 1`).
2. **Sharpness Counterexample 2 — Why `IsComputableLang` & `P = BPP` Cannot Be Dropped
   (`blw94_single_oracle_vs_almost_every`):**
   Every random oracle `R` decides its own language `langOfSeq R` in `P^R` with one query, yet
   `langOfSeq R` is neither computable, nor in `BPP`, nor in `ALMOST(P)`; paired with a concrete
   bounded-prefix majority-vote separation witness over `4`-bit oracle extensions.
3. **Sharpness Counterexample 3 — Why Non-Random Sparse/Compressible Oracles Fail Randomness
   Immunity (`blw94_compressible_oracle_nonrandom`):**
   Every computable oracle (including explicit sparse tally sets) fails `IsRandomOracle` via a
   computable Martin-Löf test, and every arbitrary language `L` embeds into `P^{paddedOracle L}`
   for a non-random compressible oracle `paddedOracle L` failing a fixed uniform Martin-Löf test.
4. **Four Executable `decide`-Checked Finite-Prefix Witnesses:**
   Exact `4`-bit cylinder-measure conservation, Martin-Löf level-`1` vs. level-`2` compressible
   string exclusion, `≥ 2/3` majority-vote `BPP` amplification across `4`-bit oracle extensions,
   and finite-variation bit-flip patch stability.
-/

namespace PNP.BLW94

open scoped BigOperators

/-! ## Section 1: Sharpness Counterexample 1 — Finite-Variation Closure Is Necessary -/

/-- No non-empty finite cylinder `Cyl p` has measure zero. -/
theorem not_hasMeasureZero_cyl (p : Prefix) : ¬ HasMeasureZero (Cyl p) := by
  intro h0
  obtain ⟨U, hUbound, hUcov⟩ := h0 (p.length + 1)
  have hrel : ∀ N : Nat, relMeasure U p N ≤ (1 : ℚ) / 2 := by
    intro N
    have h1 : partialMeasure U N ≤ (1 : ℚ) / (2 ^ (p.length + 1) : ℚ) := hUbound N
    have hterm : ∀ i ∈ Finset.range N,
        optCylRelMeasure (U i) p ≤ (2 ^ p.length : ℚ) * optCylMeasure (U i) := by
      intro i _
      cases hUi : U i with
      | none => simp [optCylRelMeasure, optCylMeasure]
      | some u =>
        simp only [optCylRelMeasure, optCylMeasure, cylRelMeasure, cylMeasure]
        by_cases h1 : u <+: p
        · simp only [h1, ↓reduceIte]
          have hlen : u.length ≤ p.length := List.IsPrefix.length_le h1
          have hpow : (2 : ℚ) ^ u.length ≤ (2 : ℚ) ^ p.length := by
            exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hlen
          have hpos : (0 : ℚ) < (2 : ℚ) ^ u.length := by positivity
          rw [mul_one_div, one_le_div hpos]
          exact hpow
        · by_cases h2 : p <+: u
          · simp only [h1, h2, ↓reduceIte]
            have hlen : p.length ≤ u.length := List.IsPrefix.length_le h2
            have hpow : (2 : ℚ) ^ u.length = (2 : ℚ) ^ p.length * (2 : ℚ) ^ (u.length - p.length) := by
              rw [← pow_add]; congr 1; omega
            have hne1 : (2 : ℚ) ^ p.length ≠ 0 := by positivity
            have hne2 : (2 : ℚ) ^ (u.length - p.length) ≠ 0 := by positivity
            rw [hpow]; field_simp [hne1, hne2]; exact le_refl _
          · simp only [h1, h2, ↓reduceIte]
            positivity
    have hsum : relMeasure U p N ≤ (2 ^ p.length : ℚ) * partialMeasure U N := by
      unfold relMeasure partialMeasure
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have h2 : (2 ^ p.length : ℚ) * ((1 : ℚ) / (2 ^ (p.length + 1) : ℚ)) = (1 : ℚ) / 2 := by
      have hpow : (2 : ℚ) ^ (p.length + 1) = (2 : ℚ) ^ p.length * 2 := by rw [pow_succ]
      have hne : (2 : ℚ) ^ p.length ≠ 0 := by positivity
      rw [hpow]; field_simp [hne]
    exact le_trans hsum (le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) (le_of_eq h2))
  let Ushift : PrefixTest := fun i =>
    match U i with
    | none => none
    | some u =>
      if u <+: p then some []
      else if p <+: u then some (u.drop p.length)
      else none
  have hshift_le : ∀ N : Nat, partialMeasure Ushift N ≤ (1 : ℚ) / 2 := by
    intro N
    have hEq : partialMeasure Ushift N = relMeasure U p N := by
      unfold partialMeasure relMeasure
      refine Finset.sum_congr rfl fun i _ => ?_
      cases hUi : U i with
      | none => simp [Ushift, hUi, optCylMeasure, optCylRelMeasure]
      | some u =>
        simp only [Ushift, hUi, optCylRelMeasure, cylRelMeasure]
        by_cases h1 : u <+: p
        · simp [h1, optCylMeasure, cylMeasure]
        · by_cases h2 : p <+: u
          · simp [h1, h2, optCylMeasure, cylMeasure, List.length_drop]
          · simp [h1, h2, optCylMeasure]
    rw [hEq]; exact hrel N
  obtain ⟨B, hBnot⟩ := exists_seq_not_inOpen_of_measure_lt_one Ushift ((1 : ℚ) / 2)
    (by norm_num) hshift_le
  let A : Seq := fun i => if hi : i < p.length then p[i] else B (i - p.length)
  have hAp : A ∈ Cyl p := by
    intro i hi
    simp only [A, hi, ↓reduceDIte]
  obtain ⟨i, u, hUi, hAu⟩ := hUcov A hAp
  apply hBnot
  rcases (cyl_inter_nonempty_iff u p).mp ⟨A, hAu, hAp⟩ with h1 | h2
  · refine ⟨i, [], ?_, fun _ hlt => by simp at hlt⟩
    simp [Ushift, hUi, h1]
  · refine ⟨i, u.drop p.length, ?_, fun j hj => ?_⟩
    · by_cases h1 : u <+: p
      · exfalso
        exact hBnot ⟨i, [], by simp [Ushift, hUi, h1], fun _ hlt => by simp at hlt⟩
      · simp [Ushift, hUi, h1, h2]
    · have hj' : p.length + j < u.length := by simp [List.length_drop] at hj; omega
      have hAbit := hAu (p.length + j) hj'
      have hnotlt : ¬ (p.length + j < p.length) := by omega
      simp only [A, hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left] at hAbit
      simpa [List.getElem_drop] using hAbit

/-- **Sharpness Counterexample 1 (`blw94_non_invariant_class_escape`):**
Without `ClosedUnderFiniteVariations`, Book–Lutz–Wagner's Theorem 1 fails completely: the
effective `Σ⁰_2` cylinder class `Cyl [true]` contains an algorithmically random oracle `R`, yet
is neither closed under finite variations nor of measure `1`. -/
theorem blw94_non_invariant_class_escape :
    let 𝒞 : Set Seq := Cyl [true]
    IsEffectiveSigma02 𝒞 ∧
    (∃ R : Seq, IsRandomOracle R ∧ R ∈ 𝒞) ∧
    ¬ ClosedUnderFiniteVariations 𝒞 ∧
    ¬ HasFullMeasure 𝒞 := by
  intro 𝒞
  have hPi : IsEffectivePi01 𝒞 := by
    refine ⟨fun _ => some [false],
      isComputablePrefixTest_of_computable _ (Computable.const (encodeOptPrefix (some [false]))),
      fun A => ?_⟩
    constructor
    · intro hA ⟨_, w, hw, hAw⟩
      injection hw with hw; subst hw
      have h1 : A 0 = true := hA 0 (by simp)
      have h2 : A 0 = false := hAw 0 (by simp)
      rw [h1] at h2; cases h2
    · intro hnot i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      cases hA0 : A 0 with
      | true => rfl
      | false =>
        exfalso; apply hnot
        refine ⟨0, [false], rfl, fun j hj => ?_⟩
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; exact hA0
  have hSig : IsEffectiveSigma02 𝒞 :=
    ⟨fun _ => 𝒞, fun _ => hPi, by ext A; simp⟩
  have hRand : ∃ R : Seq, IsRandomOracle R ∧ R ∈ 𝒞 := by
    obtain ⟨R₀, hR₀⟩ := exists_random_oracle
    cases h0 : R₀ 0 with
    | true =>
      exact ⟨R₀, hR₀, fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact h0⟩
    | false =>
      refine ⟨xorPatch {0} R₀, isRandomOracle_xorPatch {0} hR₀, fun i hi => ?_⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simp [xorPatch, h0]
  have hNotFV : ¬ ClosedUnderFiniteVariations 𝒞 := by
    intro hfv
    have hIn : ofPrefix [true] ∈ 𝒞 := ofPrefix_mem_cyl [true]
    have hDiff : FiniteDiff (ofPrefix [true]) (xorPatch {0} (ofPrefix [true])) :=
      finiteDiff_xorPatch {0} (ofPrefix [true])
    have hOut := (hfv (ofPrefix [true]) (xorPatch {0} (ofPrefix [true])) hDiff).mp hIn
    have h0 := hOut 0 (by simp)
    simp [xorPatch, ofPrefix] at h0
  have hNotFull : ¬ HasFullMeasure 𝒞 := by
    intro hFull
    apply not_hasMeasureZero_cyl [false]
    have hsub : Cyl [false] ⊆ 𝒞ᶜ := fun A hAf hAt => by
      have h1 : A 0 = false := hAf 0 (by simp)
      have h2 : A 0 = true := hAt 0 (by simp)
      rw [h1] at h2; cases h2
    exact hasMeasureZero_mono hsub hFull
  exact ⟨hSig, hRand, hNotFV, hNotFull⟩

/-! ## Section 2: Sharpness Counterexample 2 — Single-Oracle vs. Almost-Every & Computability -/

/-- Every oracle `O` decides its own language `langOfSeq O` in `P^O` using `1` query. -/
theorem oracleInP_self (O : Seq) : OracleInP O (langOfSeq O) := by
  let M : OracleWordProg :=
    { queryBound := .const 1
      queryLen := .linear 1
      initState := .const []
      makeQuery := .fst
      stepState := .comp .snd .snd
      finishOut := .snd }
  refine ⟨M, fun x => ?_⟩
  have hlen : x.length ≤ (PolyBound.linear 1).eval x.length := by
    simp [PolyBound.linear, PolyBound.eval]
  unfold OracleWordProg.accepts OracleWordProg.eval
  dsimp only [M]
  have hqb : (PolyBound.const 1).eval x.length = 1 := by simp [PolyBound.const, PolyBound.eval]
  rw [hqb]
  simp only [oracleLoop, WordProg.eval, unpairWord_pairWord, List.take_of_length_le hlen,
    List.headD_cons, langOfSeq, oracleAt]

/-- Every computable sequence `S : Seq` fails `IsRandomOracle S` via a computable Martin-Löf test. -/
theorem not_isRandomOracle_of_computable {S : Seq} (hS : Computable S) :
    ¬ IsRandomOracle S := by
  have htake : Computable (takeSeq S) := by
    have hstep : Computable (fun q : Nat × Nat × Prefix => S q.2.1 :: q.2.2) :=
      Primrec.list_cons.to_comp.comp
        (hS.comp (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd)
    have hrec : Computable (fun n : Nat =>
        (Nat.rec (motive := fun _ => Prefix) ([] : Prefix) (fun i ih => S i :: ih) n).reverse) :=
      Primrec.list_reverse.to_comp.comp
        (@Computable.nat_rec Nat Prefix _ _ id (fun _ => ([] : Prefix))
          (fun _ p => S p.1 :: p.2) Computable.id (Computable.const []) (Computable.to₂ hstep))
    refine hrec.of_eq fun n => ?_
    have haux : ∀ m, (Nat.rec (motive := fun _ => Prefix) ([] : Prefix)
        (fun i ih => S i :: ih) m).reverse = takeSeq S m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        change (S m :: Nat.rec (motive := fun _ => Prefix) ([] : Prefix)
          (fun i ih => S i :: ih) m).reverse = takeSeq S (m + 1)
        rw [List.reverse_cons, ih]
        unfold takeSeq
        rw [List.range_succ, List.map_append, List.map_singleton]
    exact haux n
  let T : MartinLofTest :=
    { cover := fun k n => if n = 0 then some (takeSeq S k) else none
      bound := fun k N => by
        unfold partialMeasure
        cases N with
        | zero => simp
        | succ N =>
          rw [Finset.sum_eq_single 0]
          · simp [optCylMeasure, cylMeasure, takeSeq_length]
          · intro j _ hne; simp [hne, optCylMeasure]
          · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0 }
  have hTcomp : IsComputableMLTest T := by
    refine isComputableMLTest_of_computable T ?_
    have hisZero : Primrec (fun p : Nat => decide ((Nat.unpair p).2 = 0)) :=
      Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 0))
        (Primrec.const true) (Primrec.const false)
    have hcov : Computable (fun p : Nat =>
        if (Nat.unpair p).2 = 0 then some (takeSeq S (Nat.unpair p).1) else none) :=
      (Computable.cond hisZero.to_comp
        (Primrec.option_some.to_comp.comp (htake.comp (Computable.fst.comp Primrec.unpair.to_comp)))
        (Computable.const none)).of_eq fun p => by
        by_cases h : (Nat.unpair p).2 = 0 <;> simp [h]
    exact primrec_encodeOptPrefix.to_comp.comp hcov
  intro hR
  exact hR T hTcomp fun k => ⟨0, takeSeq S k, by simp [T], mem_cyl_takeSeq S k⟩

/-- No algorithmically random oracle `R` has a computable characteristic language `langOfSeq R`. -/
theorem not_isComputableLang_langOfSeq_of_random {R : Seq} (hR : IsRandomOracle R) :
    ¬ IsComputableLang (langOfSeq R) := by
  intro hComp
  apply not_isRandomOracle_of_computable (S := R)
  · have hEq : R = fun n => langOfSeq R (natToWord n) := by
      funext n; simp [langOfSeq, wordToNat_natToWord]
    rw [hEq]
    exact hComp.comp primrec_natToWord.to_comp
  · exact hR

/-- **Sharpness Counterexample 2 (`blw94_single_oracle_vs_almost_every`):**
Separates single-oracle `P^R` decidability from `ALMOST(P) = BPP` and shows why the computability
hypothesis (`IsComputableLang`) cannot be dropped from Flagship Theorem 2b:
1. For every algorithmically random oracle `R`, `langOfSeq R ∈ P^R`, yet `langOfSeq R ∉ BPP` and
   `¬ HasFullMeasure {O | OracleInP O (langOfSeq R)}`;
2. On finite `4`-bit oracle extensions, majority-vote accepts `12 / 16 ≥ 2 / 3` of extensions even
   when `4 / 16` individual oracle slices disagree with the majority decision. -/
theorem blw94_single_oracle_vs_almost_every :
    (∀ R : Seq, IsRandomOracle R →
      OracleInP R (langOfSeq R) ∧
      ¬ IsComputableLang (langOfSeq R) ∧
      ¬ InBPP (langOfSeq R) ∧
      ¬ HasFullMeasure {O : Seq | OracleInP O (langOfSeq R)}) ∧
    (let majPred : Word → Bool := fun w =>
        (w.getD 0 false && w.getD 1 false) || (w.getD 0 false && w.getD 2 false) ||
          (w.getD 1 false && w.getD 2 false) || (w.getD 3 false)
     2 * 2 ^ 4 ≤ 3 * countTrueWords 4 majPred ∧ countTrueWords 4 majPred < 2 ^ 4) := by
  refine ⟨fun R hR => ?_, by decide⟩
  have hSelf := oracleInP_self R
  have hNotComp := not_isComputableLang_langOfSeq_of_random hR
  have hNotBPP : ¬ InBPP (langOfSeq R) := fun hBPP => hNotComp (inBPP_isComputableLang hBPP)
  have hNotAlmost : ¬ HasFullMeasure {O : Seq | OracleInP O (langOfSeq R)} := fun hFull =>
    hNotBPP (almostP_subset_inBPP hFull)
  exact ⟨hSelf, hNotComp, hNotBPP, hNotAlmost⟩

/-! ## Section 3: Sharpness Counterexample 3 — Compressible & Sparse Oracles Fail Randomness -/

/-- Explicit sparse tally oracle: `tallyOracle i = true` iff `i` is a power of `2`. -/
def tallyOracle : Seq := fun i =>
  decide (∃ m ≤ i, i = 2 ^ m)

/-- `tallyOracle` is computable (decided by bounded primitive recursion). -/
theorem computable_tallyOracle : Computable tallyOracle := by
  have hcheck : Primrec₂ (fun (i m : Nat) => decide (i = 2 ^ m)) :=
    Primrec₂.mk ((Primrec.ite (Primrec.eq.comp Primrec.fst
      (primrec_nat_pow.comp (Primrec.const 2) Primrec.snd))
      (Primrec.const true) (Primrec.const false)).of_eq fun ⟨i, m⟩ => by
      by_cases h : i = 2 ^ m <;> simp [h])
  have hrec : Computable (fun i : Nat =>
      Nat.rec (motive := fun _ => Bool) false (fun m ih => decide (i = 2 ^ m) || ih) (i + 1)) :=
    @Computable.nat_rec Nat Bool _ _ (fun i => i + 1) (fun _ => false)
      (fun i p => decide (i = 2 ^ p.1) || p.2)
      Primrec.succ.to_comp (Computable.const false)
      (Computable.to₂ (Primrec.or.to_comp.comp
        (hcheck.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd)))
  refine hrec.of_eq fun i => ?_
  have haux : ∀ k, Nat.rec false (fun m ih => decide (i = 2 ^ m) || ih) k =
      decide (∃ m < k, i = 2 ^ m) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      change (decide (i = 2 ^ k) || Nat.rec false (fun m ih => decide (i = 2 ^ m) || ih) k) = _
      rw [ih]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (rfl | ⟨m, hm, rfl⟩)
        · exact ⟨k, Nat.lt_succ_self k, rfl⟩
        · exact ⟨m, Nat.lt_succ_of_lt hm, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact Or.inr ⟨m, hlt, rfl⟩
        · exact Or.inl rfl
  rw [haux (i + 1)]
  unfold tallyOracle
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨m, hm, h⟩; exact ⟨m, Nat.lt_succ_iff.mp hm, h⟩
  · rintro ⟨m, hm, h⟩; exact ⟨m, Nat.lt_succ_of_le hm, h⟩

/-- Padded compressible oracle encoding an arbitrary language `L` on words starting with `false`,
while forcing every word starting with `true` to `false`. -/
def paddedOracle (L : Lang) : Seq := fun i =>
  match natToWord i with
  | false :: x => L x
  | _ => false

/-- For every language `L`, `paddedOracle L` decides `L` in `P^{paddedOracle L}` via one query. -/
theorem oracleInP_paddedOracle (L : Lang) : OracleInP (paddedOracle L) L := by
  let M : OracleWordProg :=
    { queryBound := .const 1
      queryLen := (PolyBound.linear 1).add (.const 1)
      initState := .const []
      makeQuery := .append (.const [false]) .fst
      stepState := .comp .snd .snd
      finishOut := .snd }
  refine ⟨M, fun x => ?_⟩
  have hlen : (false :: x).length ≤ ((PolyBound.linear 1).add (.const 1)).eval x.length := by
    have h1 := (PolyBound.linear 1).le_add (.const 1) x.length
    have hlin : (PolyBound.linear 1).eval x.length = x.length + 1 := by
      simp [PolyBound.linear, PolyBound.eval]
    have hcon : (PolyBound.const 1).eval x.length = 1 := by
      simp [PolyBound.const, PolyBound.eval]
    rw [hlin, hcon] at h1
    simp only [List.length_cons]; omega
  unfold OracleWordProg.accepts OracleWordProg.eval
  dsimp only [M]
  have hqb : (PolyBound.const 1).eval x.length = 1 := by simp [PolyBound.const, PolyBound.eval]
  rw [hqb]
  simp only [oracleLoop, WordProg.eval, unpairWord_pairWord, List.singleton_append,
    List.take_of_length_le hlen, List.headD_cons, oracleAt, paddedOracle, natToWord_wordToNat]

/-- Every `paddedOracle L` (even for arbitrary/undecidable `L`) is forced to `false` at all
`k` distinct indices `wordToNat (List.replicate (j + 1) true)`, hence fails a single uniform
computable Martin-Löf test! -/
theorem not_isRandomOracle_paddedOracle (L : Lang) : ¬ IsRandomOracle (paddedOracle L) := by
  let idxAt (j : Nat) : Nat := wordToNat (List.replicate (j + 1) true)
  have hidx_inj : Function.Injective idxAt := fun j₁ j₂ h => by
    have h1 := wordToNat_injective h
    have h2 := congrArg List.length h1
    simp at h2; omega
  have hidx_lt : ∀ j k : Nat, j < k → idxAt j < 2 ^ (k + 1) := fun j k hj => by
    have h1 := wordToNat_lt_two_pow (List.replicate (j + 1) true)
    simp only [List.length_replicate] at h1
    have h2 : 2 ^ (j + 1 + 1) ≤ 2 ^ (k + 1) :=
      Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega)
    dsimp only [idxAt]; omega
  have hidx_false : ∀ j : Nat, paddedOracle L (idxAt j) = false := fun j => by
    simp [paddedOracle, idxAt, natToWord_wordToNat, List.replicate_succ]
  let isZeroAtIdx (k : Nat) (w : Prefix) : Bool :=
    (List.range k).all fun j => !(w.getD (idxAt j) false)
  let coverList (k : Nat) : List Prefix :=
    (allWordsOfLen (2 ^ (k + 1))).filter (isZeroAtIdx k)
  have hcover_meas : ∀ k : Nat,
      ((coverList k).map cylMeasure).sum ≤ (1 : ℚ) / (2 ^ k : ℚ) := by
    intro k
    let Mlen := 2 ^ (k + 1)
    let specK : Nat → Option Bool := fun i =>
      if (List.range k).any (fun j => decide (idxAt j = i)) then some false else none
    have hfilt_eq : coverList k = (allWordsOfLen Mlen).filter (matchesSpec specK) := by
      refine List.filter_congr fun w hw => ?_
      have hwL : w.length = Mlen := (mem_allWordsOfLen_iff Mlen w).mp hw
      apply Bool.eq_iff_iff.mpr
      rw [matchesSpec_iff]
      simp only [isZeroAtIdx, List.all_eq_true, List.mem_range, Bool.not_eq_true']
      constructor
      · intro h i _ b hsi
        dsimp only [specK] at hsi
        split_ifs at hsi with hany
        injection hsi with hb; subst hb
        obtain ⟨j, hj, hEq⟩ := List.any_eq_true.mp hany
        rw [← of_decide_eq_true hEq]
        exact h j (List.mem_range.mp hj)
      · intro h j hj
        have hlt : idxAt j < w.length := by rw [hwL]; exact hidx_lt j k hj
        have hspec : specK (idxAt j) = some false := by
          dsimp only [specK]
          have hany : (List.range k).any (fun j' => decide (idxAt j' = idxAt j)) = true :=
            List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, decide_eq_true rfl⟩
          simp [hany]
        exact h (idxAt j) hlt false hspec
    have hcard : ((Finset.range Mlen).filter (fun i => (specK i).isSome)).card = k := by
      have hset : (Finset.range Mlen).filter (fun i => (specK i).isSome) =
          (Finset.range k).image idxAt := by
        ext i
        rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨_, hsome⟩
          dsimp only [specK] at hsome
          split_ifs at hsome with hany
          · obtain ⟨j, hj, hEq⟩ := List.any_eq_true.mp hany
            exact ⟨j, Finset.mem_range.mpr (List.mem_range.mp hj), of_decide_eq_true hEq⟩
          · simp at hsome
        · rintro ⟨j, hj, rfl⟩
          have hj' := Finset.mem_range.mp hj
          refine ⟨hidx_lt j k hj', ?_⟩
          dsimp only [specK]
          have hany : (List.range k).any (fun j' => decide (idxAt j' = idxAt j)) = true :=
            List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj', decide_eq_true rfl⟩
          simp [hany]
      rw [hset, Finset.card_image_of_injective _ hidx_inj, Finset.card_range]
    have hcnt := count_matchesSpec Mlen specK
    rw [hcard, ← hfilt_eq] at hcnt
    have hsum_len : ∀ l : List Prefix, (∀ w ∈ l, w.length = Mlen) →
        (l.map cylMeasure).sum = (l.length : ℚ) / (2 ^ Mlen : ℚ) := by
      intro l hl; induction l with
      | nil => simp
      | cons w tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [ih (fun w' hw' => hl w' (List.mem_cons_of_mem _ hw'))]
        have hwL : w.length = Mlen := hl w List.mem_cons_self
        simp only [cylMeasure, hwL]; ring
    rw [hsum_len (coverList k) (fun w hw => (mem_allWordsOfLen_iff Mlen w).mp (List.mem_filter.mp hw).1)]
    have hpos1 : (0 : ℚ) < (2 ^ Mlen : ℚ) := by positivity
    have hpos2 : (0 : ℚ) < (2 ^ k : ℚ) := by positivity
    rw [div_le_div_iff₀ hpos1 hpos2, one_mul]
    have hcast : ((coverList k).length : ℚ) * (2 ^ k : ℚ) = (2 ^ Mlen : ℚ) := by
      exact_mod_cast hcnt
    linarith
  let T : MartinLofTest :=
    { cover := fun k n => (coverList k)[n]?
      bound := fun k N => le_trans (partialMeasure_list_le (coverList k) N) (hcover_meas k) }
  have hTcomp : IsComputableMLTest T := by
    refine isComputableMLTest_of_computable T ?_
    have hrep : Computable (fun j : Nat => List.replicate (j + 1) true) :=
      (@Computable.nat_rec Nat Word _ _ (fun j => j + 1) (fun _ => ([] : Word))
        (fun _ p => true :: p.2) Primrec.succ.to_comp (Computable.const ([] : Word))
        (Computable.to₂ (Primrec.list_cons.to_comp.comp (Computable.const true)
          (Computable.snd.comp Computable.snd)))).of_eq fun j => by
        have haux : ∀ n, Nat.rec (motive := fun _ => Word) ([] : Word)
            (fun _ ih => true :: ih) n = List.replicate n true := by
          intro n; induction n with
          | zero => rfl
          | succ n ih => exact congrArg (List.cons true) ih
        exact haux (j + 1)
    have hidxC : Computable idxAt := primrec_wordToNat.to_comp.comp hrep
    have hgetD : Primrec₂ (fun (w : Prefix) (i : Nat) => w.getD i false) :=
      Primrec.list_getD false
    have hchk : Computable (fun q : (Nat × Prefix) × Nat => !(q.1.2.getD (idxAt q.2) false)) :=
      Primrec.not.to_comp.comp
        (hgetD.to_comp.comp (Computable.snd.comp Computable.fst) (hidxC.comp Computable.snd))
    have hisZero : Computable (fun p : Nat × Prefix => isZeroAtIdx p.1 p.2) :=
      (computable_list_all (α := Nat × Prefix) (β := Nat) 0 hchk).comp
        (Computable.pair Computable.id (Primrec.list_range.to_comp.comp Computable.fst))
    have hfilt := computable_list_filter_param (α := Nat) (β := Prefix) [] hisZero
    have hcovList : Computable coverList :=
      hfilt.comp (Computable.pair Computable.id
        (primrec_allWordsOfLen.to_comp.comp
          (primrec_nat_pow.to_comp.comp (Computable.const 2)
            (Primrec.succ.to_comp.comp Computable.id))))
    have hcov : Computable (fun p : Nat => (coverList (Nat.unpair p).1)[(Nat.unpair p).2]?) :=
      Primrec.list_getElem?.to_comp.comp
        (hcovList.comp (Computable.fst.comp Primrec.unpair.to_comp))
        (Computable.snd.comp Primrec.unpair.to_comp)
    exact primrec_encodeOptPrefix.to_comp.comp hcov
  intro hR
  apply hR T hTcomp
  intro k
  let w := takeSeq (paddedOracle L) (2 ^ (k + 1))
  have hwMem : w ∈ coverList k := by
    refine List.mem_filter.mpr ⟨(mem_allWordsOfLen_iff _ w).mpr (takeSeq_length _ _), ?_⟩
    simp only [isZeroAtIdx, List.all_eq_true, List.mem_range, Bool.not_eq_true']
    intro j hj
    have hlt : idxAt j < w.length := by rw [takeSeq_length]; exact hidx_lt j k hj
    have hmem : paddedOracle L (idxAt j) = w[idxAt j]'hlt :=
      mem_cyl_takeSeq (paddedOracle L) (2 ^ (k + 1)) (idxAt j) hlt
    simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [← hmem, hidx_false j]
  obtain ⟨n, hn, hEq⟩ := List.getElem_of_mem hwMem
  exact ⟨n, w, by simp [T, List.getElem?_eq_getElem hn, hEq], mem_cyl_takeSeq _ _⟩

/-- **Sharpness Counterexample 3 (`blw94_compressible_oracle_nonrandom`):**
Shows why non-random sparse/compressible oracles fail randomness immunity:
1. The explicit sparse tally oracle `tallyOracle` fails `IsRandomOracle`;
2. Every language `L` (including arbitrary `NP`-hard or undecidable languages) is decided in
   `P^{paddedOracle L}` while `paddedOracle L` fails `IsRandomOracle`. -/
theorem blw94_compressible_oracle_nonrandom :
    ¬ IsRandomOracle tallyOracle ∧
    (∀ L : Lang, OracleInP (paddedOracle L) L ∧ ¬ IsRandomOracle (paddedOracle L)) :=
  ⟨not_isRandomOracle_of_computable computable_tallyOracle,
   fun L => ⟨oracleInP_paddedOracle L, not_isRandomOracle_paddedOracle L⟩⟩

/-! ## Section 4: Four Executable `decide`-Checked Finite-Prefix Witnesses -/

/-- Exact `2 ^ 4`-scaled integer cylinder weight `w ↦ 2 ^ (4 - w.length)` on prefixes of length
`≤ 4` (for executable `decide` verification without noncomputable rational division). -/
def cylWeight4 (w : Prefix) : Nat :=
  2 ^ (4 - w.length)

/-- **Executable `decide` Witness 1 (`blw94_witness_cylinder_conservation_4bit`):**
Exact cylinder-measure conservation on `4`-bit finite prefix trees: the `16` cylinders of length
`4` have total `2 ^ 4`-scaled weight `16`, and the `4` length-`4` extensions of `[true, false]`
sum to `cylWeight4 [true, false] = 4`. -/
theorem blw94_witness_cylinder_conservation_4bit :
    ((allWordsOfLen 4).map cylWeight4).sum = 16 ∧
    (((allWordsOfLen 4).filter (fun w => w.take 2 == [true, false])).map cylWeight4).sum =
      cylWeight4 [true, false] := by
  decide

/-- **Executable `decide` Witness 2 (`blw94_witness_ml_level1_vs_level2_4bit`):**
Exact Martin-Löf level-`1` (`[false]`, measure `1/2`, covering `8/16` words) vs. level-`2`
(`[false, false]`, measure `1/4`, covering `4/16` words) compressible string exclusion over
`{0,1}^4`: `[false, false, false, false]` is covered at both levels while `[true, false, true, true]`
escapes both. -/
theorem blw94_witness_ml_level1_vs_level2_4bit :
    ((allWordsOfLen 4).filter (fun w => listCoversWord [[false]] w)).length = 8 ∧
    ((allWordsOfLen 4).filter (fun w => listCoversWord [[false, false]] w)).length = 4 ∧
    listCoversWord [[false]] [false, false, false, false] = true ∧
    listCoversWord [[false, false]] [false, false, false, false] = true ∧
    listCoversWord [[false]] [true, false, true, true] = false ∧
    listCoversWord [[false, false]] [true, false, true, true] = false := by
  decide

/-- **Executable `decide` Witness 3 (`blw94_witness_bpp_majority_4bit`):**
Exact `≥ 2/3` majority-vote random-slice `BPP` agreement and `3`-trial amplification check across
`4`-bit oracle extensions: a predicate agreeing on `12/16 = 3/4 ≥ 2/3` of `4`-bit words satisfies
`2 * 2^4 ≤ 3 * countTrueWords 4 pred` and `8/9` error reduction on `3` independent `2`-bit trials. -/
theorem blw94_witness_bpp_majority_4bit :
    let pred4 : Word → Bool := fun w => w.getD 0 false || w.getD 1 false
    countTrueWords 4 pred4 = 12 ∧
    2 * 2 ^ 4 ≤ 3 * countTrueWords 4 pred4 ∧
    let pred2 : Word → Bool := fun w => w.getD 0 false || w.getD 1 false
    let maj3 : Word → Bool := fun bs => decide (3 ≤ 2 * countChunkTrue pred2 2 3 bs)
    countTrueWords 6 maj3 = 54 ∧
    54 * 16 > 12 * 64 := by
  decide

/-- **Executable `decide` Witness 4 (`blw94_witness_finite_variation_patch_4bit`):**
Exact finite-variation bit-flip patch stability witness on `4`-bit prefixes: `patchPrefix {0, 2}`
flips coordinates `{0, 2}`, preserves length `4` and coordinates `{1, 3}`, and is strictly
involutive. -/
theorem blw94_witness_finite_variation_patch_4bit :
    let w : Prefix := [true, false, true, false]
    let w' : Prefix := patchPrefix {0, 2} w
    w' = [false, false, false, false] ∧
    patchPrefix {0, 2} w' = w ∧
    w'.length = 4 ∧
    w'.getD 1 false = w.getD 1 false ∧
    w'.getD 3 false = w.getD 3 false := by
  decide

end PNP.BLW94
