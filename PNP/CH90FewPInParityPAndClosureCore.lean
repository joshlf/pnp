/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CH90LucasBinomialAndModPCore
import PNP.CH90OracleSimulatorCore

/-!
# Cai–Hemachandra (1990): `FewP ⊆ Mod_p P`, `FewP ⊆ ⊕P`, and `Mod_p P^{Mod_p P} = Mod_p P`

This module proves the two central theorems of Jin-Yi Cai and Lane A. Hemachandra,
*On the Power of Parity Polynomial Time*, Mathematical Systems Theory 23(2):95–106, 1990
(`doi:10.1007/bf02090768`; 6th STACS '89, LNCS 349, pp. 229–240, `doi:10.1007/bfb0028987`),
over the concrete syntactic clocked `OracleProg` model of `PNP.CH90LucasBinomialAndModPCore`
and the universal oracle-free simulator `compileOracleSim` of `PNP.CH90OracleSimulatorCore`.
Boolean-hierarchy (`BH(FewP) ⊆ ⊕P`), exact-counting (`C=P`, `co-C=P`, `PP`, `US`), and sharpness
corollaries build on this module in `PNP.CH90HierarchyApplicationsAndSharpnessTheorem`.

## Main Theorems

1. **Algebraic `#P` Closures (`sharpP_const`, `sharpP_add`, `sharpP_mul`, `sharpP_pow`,
   `sharpP_finset_prod`):**
   Constant functions, pointwise sums, pointwise products, fixed powers, and finite products of
   `#P` functions all remain in `#P`, realized by explicit oracle-free polynomial-time `OracleProg`
   verifiers over fixed-length witnesses.
2. **Flagship Theorem 1 (`ch90_fewP_subset_modP` and `ch90_fewP_subset_parityP`):**
   For every prime `p`, `InFewP L → InModP p L`; at `p = 2`, `InFewP L → InParityP L` (`FewP ⊆ ⊕P`).
   The verifier realizes the `k`-fold Lucas-indicator product
   `∏_{j < k} (1 + (p - 1) · choose(#W, p^j)^{p - 1})` with `k = ⌊log_p(b(n) + 1)⌋ + 1`. Because
   `∑_{j < k} (p - 1) · p^j = p^k - 1 < p · (b(n) + 1)`, every witness tuple in the entire `k`-fold
   product has total bit-length `O(p · b(n) · q(n)) = poly(n)` with zero exponential blowup.
3. **Flagship Theorem 2 (`ch90_modP_oracle_self_closure`, `ch90_parityP_oracle_self_closure`,
   and `ch90_P_fewP_subset_parityP`):**
   Combining `compileOracleSim` (from `PNP.CH90OracleSimulatorCore`) with per-query `Mod_p P`
   witness-tuple verification yields `Mod_p P^{Mod_p P} = Mod_p P` for every prime `p`,
   `⊕P^{⊕P} = ⊕P`, `P^{Mod_p P} = Mod_p P`, `P^{⊕P} = ⊕P`, `P^{FewP} ⊆ Mod_p P`,
   `Mod_p P^{FewP} = Mod_p P`, `P^{FewP} ⊆ ⊕P`, and `⊕P^{FewP} = ⊕P`.
4. **Boolean, Ring, and Many-One Closures (`ch90_modP_closed_*`, `ch90_parityP_closed_*`):**
   Proves `Mod_p P` and `⊕P` are closed under complement, intersection, union, symmetric difference
   (for `⊕P`), and polynomial-time many-one reductions.
-/

namespace PNP.CH90FewPInParityPAndClosureCore

open Finset
open PNP.CH90LucasBinomialAndModPCore PNP.CH90OracleSimulatorCore

/-! ## Section 1: Fixed-Length Word Counting Lemmas & Algebraic `#P` Closures -/

/-- Exact bijection splitting `fixedLenWords (a + b)` into `(fixedLenWords a) × (fixedLenWords b)`. -/
theorem card_filter_fixedLenWords_add (a b : Nat) (P : Word → Word → Bool) :
    ((fixedLenWords (a + b)).filter (fun w => P (w.take a) (w.drop a))).card =
    ∑ u ∈ fixedLenWords a, ((fixedLenWords b).filter (fun v => P u v)).card := by
  have hbij :
      ((fixedLenWords (a + b)).filter (fun w => P (w.take a) (w.drop a))).card =
      ((fixedLenWords a).sigma (fun u => (fixedLenWords b).filter (fun v => P u v))).card := by
    refine Finset.card_bij
      (fun w _ => ⟨w.take a, w.drop a⟩)
      (fun w hw => ?_)
      (fun w₁ _ w₂ _ heq => ?_)
      (fun p hp => ?_)
    · simp only [Finset.mem_filter, mem_fixedLenWords] at hw
      simp only [Finset.mem_sigma, Finset.mem_filter, mem_fixedLenWords]
      exact ⟨by rw [List.length_take, hw.1]; omega,
        by rw [List.length_drop, hw.1]; omega, hw.2⟩
    · have h1 : w₁.take a = w₂.take a := congrArg Sigma.fst heq
      have h2 : w₁.drop a = w₂.drop a := by
        simpa using congrArg Sigma.snd heq
      rw [← List.take_append_drop a w₁, ← List.take_append_drop a w₂, h1, h2]
    · simp only [Finset.mem_sigma, Finset.mem_filter, mem_fixedLenWords] at hp
      refine ⟨p.1 ++ p.2, ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_fixedLenWords, List.length_append, hp.1, hp.2.1]
        have ht : (p.1 ++ p.2).take a = p.1 := by rw [← hp.1, List.take_left]
        have hd : (p.1 ++ p.2).drop a = p.2 := by rw [← hp.1, List.drop_left]
        exact ⟨trivial, by rw [ht, hd]; exact hp.2.2⟩
      · ext
        · simp [← hp.1]
        · simp [← hp.1]
  rw [hbij, Finset.card_sigma]

/-- Product-rule corollary for independent predicates on `a`-bit prefix and `b`-bit suffix. -/
theorem card_filter_fixedLenWords_mul (a b : Nat) (P Q : Word → Bool) :
    ((fixedLenWords (a + b)).filter (fun w => P (w.take a) && Q (w.drop a))).card =
    ((fixedLenWords a).filter (fun u => P u)).card *
      ((fixedLenWords b).filter (fun v => Q v)).card := by
  rw [card_filter_fixedLenWords_add a b (fun u v => P u && Q v)]
  have hsum : ∀ u ∈ fixedLenWords a,
      ((fixedLenWords b).filter (fun v => P u && Q v)).card =
      if P u = true then ((fixedLenWords b).filter (fun v => Q v)).card else 0 := by
    intro u _
    cases hPu : P u <;> simp
  rw [Finset.sum_congr rfl hsum, Finset.sum_ite, Finset.sum_const_zero, Nat.add_zero,
    Finset.sum_const, smul_eq_mul]

/-- Unique zero-padding count: among `b`-bit words, exactly `1` word equals `List.replicate b false`. -/
theorem card_filter_allZeros (b : Nat) :
    ((fixedLenWords b).filter (fun v => v == List.replicate b false)).card = 1 := by
  have hfilt : (fixedLenWords b).filter (fun v => v == List.replicate b false) =
      {List.replicate b false} := by
    ext v
    simp only [Finset.mem_filter, mem_fixedLenWords, beq_iff_eq, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨List.length_replicate, rfl⟩
  rw [hfilt, Finset.card_singleton]

/-- Padding a fixed-length predicate from `a` bits to `a + b` bits with unique all-`false` tail
preserves its exact accepting count. -/
theorem card_filter_padZeros (a b : Nat) (P : Word → Bool) :
    ((fixedLenWords (a + b)).filter
      (fun w => P (w.take a) && (w.drop a == List.replicate b false))).card =
    ((fixedLenWords a).filter (fun u => P u)).card := by
  rw [card_filter_fixedLenWords_mul a b P (fun v => v == List.replicate b false),
    card_filter_allZeros, Nat.mul_one]

/-- Disjointness by leading bit: partitioning `fixedLenWords (m + 1)` into `false :: _` and
`true :: _` branches. -/
theorem card_filter_fixedLenWords_cons (m : Nat) (P₀ P₁ : Word → Bool) :
    ((fixedLenWords (m + 1)).filter (fun w =>
      if w.headD false then P₁ w.tail else P₀ w.tail)).card =
    ((fixedLenWords m).filter (fun u => P₀ u)).card +
      ((fixedLenWords m).filter (fun u => P₁ u)).card := by
  have heq : (fixedLenWords (m + 1)).filter (fun w =>
        if w.headD false then P₁ w.tail else P₀ w.tail) =
      ((fixedLenWords m).filter (fun u => P₀ u)).image (List.cons false) ∪
      ((fixedLenWords m).filter (fun u => P₁ u)).image (List.cons true) := by
    ext w
    simp only [Finset.mem_filter, mem_fixedLenWords, Finset.mem_union, Finset.mem_image]
    cases w with
    | nil => simp
    | cons b ws =>
        cases b <;> simp
  have hdisj : Disjoint
      (((fixedLenWords m).filter (fun u => P₀ u)).image (List.cons false))
      (((fixedLenWords m).filter (fun u => P₁ u)).image (List.cons true)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨v, _, hv⟩
    exact Bool.noConfusion (List.cons.inj hv).1
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
    Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]

/-- Canonical unary selector word of length `m` having `i` leading `true` bits followed by
`m - i` `false` bits. -/
def unaryCode (m i : Nat) : Word :=
  List.replicate i true ++ List.replicate (m - i) false

/-- Length of `unaryCode m i` equals `m` whenever `i ≤ m`. -/
theorem unaryCode_length {m i : Nat} (hi : i ≤ m) : (unaryCode m i).length = m := by
  simp only [unaryCode, List.length_append, List.length_replicate]; omega

/-- `unaryCode m` is injective on `ℕ`. -/
theorem unaryCode_injective {m i j : Nat}
    (heq : unaryCode m i = unaryCode m j) : i = j := by
  have hcnt := congrArg (fun l => l.count true) heq
  simp only [unaryCode, List.count_append, List.count_replicate] at hcnt
  simpa using hcnt

/-- Oracle-free `OracleProg` recognizing the exact finite set `{unaryCode m i | i < c}` for fixed
constants `c ≤ m + 1`. -/
def checkUnaryLtProg (m : Nat) : Nat → OracleProg
  | 0 => .const [false]
  | c + 1 => .orB (checkUnaryLtProg m c) (.eqWord .id (.const (unaryCode m c)))

/-- `checkUnaryLtProg m c` is oracle-free. -/
theorem checkUnaryLtProg_isOracleFree (m c : Nat) :
    (checkUnaryLtProg m c).isOracleFree = true := by
  induction c with
  | zero => rfl
  | succ c ih => simp [checkUnaryLtProg, ih, OracleProg.isOracleFree]

/-- `checkUnaryLtProg m c` runs in polynomial time. -/
theorem polyTimeProg_checkUnaryLtProg (m c : Nat) :
    ∃ T, PolyTimeProg (checkUnaryLtProg m c) T := by
  induction c with
  | zero => exact polyTimeProg_const [false]
  | succ c ih =>
      obtain ⟨Tc, hc⟩ := ih
      obtain ⟨Tid, hid⟩ := polyTimeProg_id
      obtain ⟨Tu, hu⟩ := polyTimeProg_const (unaryCode m c)
      obtain ⟨Teq, heq⟩ := polyTimeProg_eqWord hid hu
      exact polyTimeProg_orB hc heq

/-- Exact semantics of `checkUnaryLtProg m c`. -/
theorem runProg_checkUnaryLtProg_val (m c : Nat) (w : Word) :
    wordToBool (runProg (checkUnaryLtProg m c) emptyOracle w).val =
    decide (∃ i < c, w = unaryCode m i) := by
  induction c with
  | zero => simp [checkUnaryLtProg, runProg]
  | succ c ih =>
      simp only [checkUnaryLtProg, runProg_orB_val, wordToBool_singleton, ih, runProg]
      by_cases h : ∃ i < c + 1, w = unaryCode m i
      · simp only [h, decide_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
        rcases h with ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inl ⟨i, hlt, rfl⟩
        · exact Or.inr rfl
      · simp only [h, decide_false, Bool.or_eq_false_iff, decide_eq_false_iff_not,
          beq_eq_false_iff_ne]
        refine ⟨fun ⟨i, hi, heq⟩ => h ⟨i, Nat.lt_succ_of_lt hi, heq⟩,
          fun heq => h ⟨c, Nat.lt_succ_self c, heq⟩⟩

/-- Exact count of `m`-bit words accepted by `checkUnaryLtProg m c` equals `c` whenever `c ≤ m + 1`. -/
theorem card_filter_checkUnaryLtProg {m c : Nat} (hc : c ≤ m + 1) :
    ((fixedLenWords m).filter (fun w =>
      wordToBool (runProg (checkUnaryLtProg m c) emptyOracle w).val)).card = c := by
  have hfilt : (fixedLenWords m).filter (fun w =>
        wordToBool (runProg (checkUnaryLtProg m c) emptyOracle w).val) =
      (Finset.range c).image (unaryCode m) := by
    ext w
    simp only [Finset.mem_filter, mem_fixedLenWords, runProg_checkUnaryLtProg_val,
      decide_eq_true_eq, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨unaryCode_length (by omega), i, hi, rfl⟩
  rw [hfilt, Finset.card_image_of_injOn, Finset.card_range]
  intro i _ j _ heq
  exact unaryCode_injective heq

/-- **Constant `#P` Closure (`sharpP_const`):** Every constant function `fun _ => c` is in `#P`. -/
theorem sharpP_const (c : Nat) : InSharpP (fun _ => c) := by
  obtain ⟨Tid, hid⟩ := polyTimeProg_id
  obtain ⟨Tsnd, hsnd⟩ := polyTimeProg_snd hid
  obtain ⟨Tchk, hchk⟩ := polyTimeProg_checkUnaryLtProg c c
  obtain ⟨Tc, hc⟩ := polyTimeProg_comp hchk hsnd
  refine ⟨.comp (checkUnaryLtProg c c) (.snd .id), Tc, PolyBound.const c, hc, fun x => ?_⟩
  simp only [witnessCount, witnessCountRel, PolyBound.eval_const, acceptsRel, runProg,
    sndWord_pairWord]
  exact (card_filter_checkUnaryLtProg (Nat.le_succ c)).symm

/-- Verifier for the pointwise sum `f₁ x + f₂ x` of two `#P` verifiers `V₁, V₂`. -/
def addVerifier (V₁ V₂ : OracleProg) (q₁ q₂ : PolyBound) : OracleProg :=
  let x := OracleProg.fst .id
  let w := OracleProg.snd .id
  let tag := OracleProg.head w
  let rest := OracleProg.tail w
  let u1 := OracleProg.comp (polyUnaryProg q₁) x
  let u2 := OracleProg.comp (polyUnaryProg q₂) x
  let b1 := OracleProg.andB
    (.comp V₁ (.pair x (.take u1 rest)))
    (.eqWord (.drop u1 rest) (.zeros (.drop u1 rest)))
  let b2 := OracleProg.andB
    (.comp V₂ (.pair x (.take u2 rest)))
    (.eqWord (.drop u2 rest) (.zeros (.drop u2 rest)))
  .ite (.isPair .id) (.ite tag b2 b1) (.const [false])

/-- `addVerifier` runs in polynomial time whenever `V₁` and `V₂` do. -/
theorem polyTimeProg_addVerifier {V₁ V₂ : OracleProg} {T₁ T₂ : PolyBound}
    (h₁ : PolyTimeProg V₁ T₁) (h₂ : PolyTimeProg V₂ T₂) (q₁ q₂ : PolyBound) :
    ∃ T, PolyTimeProg (addVerifier V₁ V₂ q₁ q₂) T := by
  obtain ⟨Tid, hid⟩ := polyTimeProg_id
  obtain ⟨Tip, hip⟩ := polyTimeProg_isPair hid
  obtain ⟨Tx, hx⟩ := polyTimeProg_fst hid
  obtain ⟨Tw, hw⟩ := polyTimeProg_snd hid
  obtain ⟨Ttg, htg⟩ := polyTimeProg_head hw
  obtain ⟨Trst, hrst⟩ := polyTimeProg_tail hw
  obtain ⟨Tq1, hq1⟩ := polyTimeProg_polyUnaryProg q₁
  obtain ⟨Tq2, hq2⟩ := polyTimeProg_polyUnaryProg q₂
  obtain ⟨Tu1, hu1⟩ := polyTimeProg_comp hq1 hx
  obtain ⟨Tu2, hu2⟩ := polyTimeProg_comp hq2 hx
  obtain ⟨Ttk1, htk1⟩ := polyTimeProg_take hu1 hrst
  obtain ⟨Tdr1, hdr1⟩ := polyTimeProg_drop hu1 hrst
  obtain ⟨Tz1, hz1⟩ := polyTimeProg_zeros hdr1
  obtain ⟨Teq1, heq1⟩ := polyTimeProg_eqWord hdr1 hz1
  obtain ⟨Tp1, hp1⟩ := polyTimeProg_pair hx htk1
  obtain ⟨Tv1, hv1⟩ := polyTimeProg_comp h₁ hp1
  obtain ⟨Tb1, hb1⟩ := polyTimeProg_andB hv1 heq1
  obtain ⟨Ttk2, htk2⟩ := polyTimeProg_take hu2 hrst
  obtain ⟨Tdr2, hdr2⟩ := polyTimeProg_drop hu2 hrst
  obtain ⟨Tz2, hz2⟩ := polyTimeProg_zeros hdr2
  obtain ⟨Teq2, heq2⟩ := polyTimeProg_eqWord hdr2 hz2
  obtain ⟨Tp2, hp2⟩ := polyTimeProg_pair hx htk2
  obtain ⟨Tv2, hv2⟩ := polyTimeProg_comp h₂ hp2
  obtain ⟨Tb2, hb2⟩ := polyTimeProg_andB hv2 heq2
  obtain ⟨Tbi, hbi⟩ := polyTimeProg_ite htg hb2 hb1
  obtain ⟨Tcf, hcf⟩ := polyTimeProg_const [false]
  exact polyTimeProg_ite hip hbi hcf

/-- **Additive `#P` Closure (`sharpP_add`):** If `f₁, f₂ ∈ #P`, then `f₁ + f₂ ∈ #P`. -/
theorem sharpP_add {f₁ f₂ : Word → Nat} (h₁ : InSharpP f₁) (h₂ : InSharpP f₂) :
    InSharpP (fun x => f₁ x + f₂ x) := by
  obtain ⟨V₁, T₁, q₁, hV₁, hf₁⟩ := h₁
  obtain ⟨V₂, T₂, q₂, hV₂, hf₂⟩ := h₂
  obtain ⟨Ta, hVa⟩ := polyTimeProg_addVerifier hV₁ hV₂ q₁ q₂
  let qMax := q₁.maxBound q₂
  let qSum := qMax.add (PolyBound.const 1)
  refine ⟨addVerifier V₁ V₂ q₁ q₂, Ta, qSum, hVa, fun x => ?_⟩
  dsimp only
  rw [hf₁ x, hf₂ x]
  have hm_ge : 1 ≤ qSum.eval x.length := by
    have := PolyBound.le_eval_add qMax (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at this
    dsimp only [qSum]
    omega
  have hm_eq : qSum.eval x.length = (qSum.eval x.length - 1) + 1 := (Nat.sub_add_cancel hm_ge).symm
  have hle1 : q₁.eval x.length ≤ qSum.eval x.length - 1 := by
    have h1 := PolyBound.le_eval_maxBound_left q₁ q₂ x.length
    have h2 := PolyBound.le_eval_add qMax (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at h2
    dsimp only [qSum, qMax] at h2 ⊢
    omega
  have hle2 : q₂.eval x.length ≤ qSum.eval x.length - 1 := by
    have h1 := PolyBound.le_eval_maxBound_right q₁ q₂ x.length
    have h2 := PolyBound.le_eval_add qMax (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at h2
    dsimp only [qSum, qMax] at h2 ⊢
    omega
  simp only [witnessCount, witnessCountRel]
  rw [hm_eq]
  have hbranch :
      (fixedLenWords (qSum.eval x.length - 1 + 1)).filter
        (fun w => acceptsRel (addVerifier V₁ V₂ q₁ q₂) emptyOracle x w) =
      (fixedLenWords (qSum.eval x.length - 1 + 1)).filter
        (fun w => if w.headD false then
          accepts V₂ x (w.tail.take (q₂.eval x.length)) &&
            (w.tail.drop (q₂.eval x.length) ==
              List.replicate ((qSum.eval x.length - 1) - q₂.eval x.length) false)
        else
          accepts V₁ x (w.tail.take (q₁.eval x.length)) &&
            (w.tail.drop (q₁.eval x.length) ==
              List.replicate ((qSum.eval x.length - 1) - q₁.eval x.length) false)) := by
    refine Finset.filter_congr fun w hw => ?_
    have hwlen : w.length = (qSum.eval x.length - 1) + 1 := mem_fixedLenWords.mp hw
    have htlen : w.tail.length = qSum.eval x.length - 1 := by
      cases w with
      | nil => simp at hwlen
      | cons _ _ => simp at hwlen ⊢; omega
    simp only [acceptsRel, addVerifier, runProg, isPairWord_pairWord, wordToBool_singleton,
      ↓reduceIte, fstWord_pairWord, sndWord_pairWord, runProg_polyUnaryProg_val,
      List.length_replicate, accepts]
    have hsub1 : w.tail.length - q₁.eval x.length = (qSum.eval x.length - 1) - q₁.eval x.length := by
      rw [htlen]
    have hsub2 : w.tail.length - q₂.eval x.length = (qSum.eval x.length - 1) - q₂.eval x.length := by
      rw [htlen]
    cases w.headD false
    · simp only [Bool.false_eq_true, ↓reduceIte, wordToBool_singleton, List.length_drop, hsub1]
    · simp only [↓reduceIte, wordToBool_singleton, List.length_drop, hsub2]
  rw [hbranch,
    card_filter_fixedLenWords_cons (qSum.eval x.length - 1)
      (fun u => accepts V₁ x (u.take (q₁.eval x.length)) &&
        (u.drop (q₁.eval x.length) ==
          List.replicate ((qSum.eval x.length - 1) - q₁.eval x.length) false))
      (fun u => accepts V₂ x (u.take (q₂.eval x.length)) &&
        (u.drop (q₂.eval x.length) ==
          List.replicate ((qSum.eval x.length - 1) - q₂.eval x.length) false))]
  have hs1 : qSum.eval x.length - 1 = q₁.eval x.length + (qSum.eval x.length - 1 - q₁.eval x.length) :=
    (Nat.add_sub_of_le hle1).symm
  have hs2 : qSum.eval x.length - 1 = q₂.eval x.length + (qSum.eval x.length - 1 - q₂.eval x.length) :=
    (Nat.add_sub_of_le hle2).symm
  have hc1 : ((fixedLenWords (qSum.eval x.length - 1)).filter (fun u =>
      accepts V₁ x (u.take (q₁.eval x.length)) &&
        (u.drop (q₁.eval x.length) == List.replicate (qSum.eval x.length - 1 - q₁.eval x.length) false))).card =
      ((fixedLenWords (q₁.eval x.length)).filter (fun u => accepts V₁ x u)).card := by
    have htmp := card_filter_padZeros (q₁.eval x.length) (qSum.eval x.length - 1 - q₁.eval x.length)
      (fun u => accepts V₁ x u)
    rwa [← hs1] at htmp
  have hc2 : ((fixedLenWords (qSum.eval x.length - 1)).filter (fun u =>
      accepts V₂ x (u.take (q₂.eval x.length)) &&
        (u.drop (q₂.eval x.length) == List.replicate (qSum.eval x.length - 1 - q₂.eval x.length) false))).card =
      ((fixedLenWords (q₂.eval x.length)).filter (fun u => accepts V₂ x u)).card := by
    have htmp := card_filter_padZeros (q₂.eval x.length) (qSum.eval x.length - 1 - q₂.eval x.length)
      (fun u => accepts V₂ x u)
    rwa [← hs2] at htmp
  rw [hc1, hc2]
  rfl

/-- Verifier for the pointwise product `f₁ x * f₂ x` of two `#P` verifiers `V₁, V₂`. -/
def mulVerifier (V₁ V₂ : OracleProg) (q₁ : PolyBound) : OracleProg :=
  let x := OracleProg.fst .id
  let w := OracleProg.snd .id
  let u1 := OracleProg.comp (polyUnaryProg q₁) x
  .ite (.isPair .id)
    (.andB (.comp V₁ (.pair x (.take u1 w))) (.comp V₂ (.pair x (.drop u1 w))))
    (.const [false])

/-- `mulVerifier` runs in polynomial time whenever `V₁` and `V₂` do. -/
theorem polyTimeProg_mulVerifier {V₁ V₂ : OracleProg} {T₁ T₂ : PolyBound}
    (h₁ : PolyTimeProg V₁ T₁) (h₂ : PolyTimeProg V₂ T₂) (q₁ : PolyBound) :
    ∃ T, PolyTimeProg (mulVerifier V₁ V₂ q₁) T := by
  obtain ⟨Tid, hid⟩ := polyTimeProg_id
  obtain ⟨Tip, hip⟩ := polyTimeProg_isPair hid
  obtain ⟨Tx, hx⟩ := polyTimeProg_fst hid
  obtain ⟨Tw, hw⟩ := polyTimeProg_snd hid
  obtain ⟨Tq1, hq1⟩ := polyTimeProg_polyUnaryProg q₁
  obtain ⟨Tu1, hu1⟩ := polyTimeProg_comp hq1 hx
  obtain ⟨Ttk, htk⟩ := polyTimeProg_take hu1 hw
  obtain ⟨Tdr, hdr⟩ := polyTimeProg_drop hu1 hw
  obtain ⟨Tp1, hp1⟩ := polyTimeProg_pair hx htk
  obtain ⟨Tp2, hp2⟩ := polyTimeProg_pair hx hdr
  obtain ⟨Tv1, hv1⟩ := polyTimeProg_comp h₁ hp1
  obtain ⟨Tv2, hv2⟩ := polyTimeProg_comp h₂ hp2
  obtain ⟨Tand, hand⟩ := polyTimeProg_andB hv1 hv2
  obtain ⟨Tcf, hcf⟩ := polyTimeProg_const [false]
  exact polyTimeProg_ite hip hand hcf

/-- **Multiplicative `#P` Closure (`sharpP_mul`):** If `f₁, f₂ ∈ #P`, then `f₁ * f₂ ∈ #P`. -/
theorem sharpP_mul {f₁ f₂ : Word → Nat} (h₁ : InSharpP f₁) (h₂ : InSharpP f₂) :
    InSharpP (fun x => f₁ x * f₂ x) := by
  obtain ⟨V₁, T₁, q₁, hV₁, hf₁⟩ := h₁
  obtain ⟨V₂, T₂, q₂, hV₂, hf₂⟩ := h₂
  obtain ⟨Tm, hVm⟩ := polyTimeProg_mulVerifier hV₁ hV₂ q₁
  -- Use `q := q₁.add q₂` with unique zero-padding after `q₁ + q₂` bits.
  let qPad := q₁.add q₂
  let xp := OracleProg.fst .id
  let wp := OracleProg.snd .id
  let u1 := OracleProg.comp (polyUnaryProg q₁) xp
  let u2 := OracleProg.comp (polyUnaryProg q₂) xp
  let u12 := OracleProg.append u1 u2
  let Vmul : OracleProg :=
    .ite (.isPair .id)
      (.andB (.comp (mulVerifier V₁ V₂ q₁) (.pair xp (.take u12 wp)))
        (.eqWord (.drop u12 wp) (.zeros (.drop u12 wp))))
      (.const [false])
  have hVmul : ∃ T, PolyTimeProg Vmul T := by
    obtain ⟨Tid, hid⟩ := polyTimeProg_id
    obtain ⟨Tip, hip⟩ := polyTimeProg_isPair hid
    obtain ⟨Tx, hx⟩ := polyTimeProg_fst hid
    obtain ⟨Tw, hw⟩ := polyTimeProg_snd hid
    obtain ⟨Tq1, hq1⟩ := polyTimeProg_polyUnaryProg q₁
    obtain ⟨Tq2, hq2⟩ := polyTimeProg_polyUnaryProg q₂
    obtain ⟨Tu1, hu1⟩ := polyTimeProg_comp hq1 hx
    obtain ⟨Tu2, hu2⟩ := polyTimeProg_comp hq2 hx
    obtain ⟨Tu12, hu12⟩ := polyTimeProg_append hu1 hu2
    obtain ⟨Ttk, htk⟩ := polyTimeProg_take hu12 hw
    obtain ⟨Tdr, hdr⟩ := polyTimeProg_drop hu12 hw
    obtain ⟨Tz, hz⟩ := polyTimeProg_zeros hdr
    obtain ⟨Teq, heq⟩ := polyTimeProg_eqWord hdr hz
    obtain ⟨Tpx, hpx⟩ := polyTimeProg_pair hx htk
    obtain ⟨Tb, hb⟩ := polyTimeProg_comp hVm hpx
    obtain ⟨Tand, hand⟩ := polyTimeProg_andB hb heq
    obtain ⟨Tcf, hcf⟩ := polyTimeProg_const [false]
    exact polyTimeProg_ite hip hand hcf
  obtain ⟨Tfin, hfin⟩ := hVmul
  refine ⟨Vmul, Tfin, qPad, hfin, fun x => ?_⟩
  dsimp only
  rw [hf₁ x, hf₂ x]
  have hle : q₁.eval x.length + q₂.eval x.length ≤ qPad.eval x.length :=
    PolyBound.le_eval_add q₁ q₂ x.length
  have hsplit : qPad.eval x.length =
      (q₁.eval x.length + q₂.eval x.length) +
        (qPad.eval x.length - (q₁.eval x.length + q₂.eval x.length)) :=
    (Nat.add_sub_of_le hle).symm
  simp only [witnessCount, witnessCountRel]
  rw [hsplit]
  have hfilt :
      (fixedLenWords ((q₁.eval x.length + q₂.eval x.length) +
          (qPad.eval x.length - (q₁.eval x.length + q₂.eval x.length)))).filter
        (fun w => acceptsRel Vmul emptyOracle x w) =
      (fixedLenWords ((q₁.eval x.length + q₂.eval x.length) +
          (qPad.eval x.length - (q₁.eval x.length + q₂.eval x.length)))).filter
        (fun w =>
          (accepts V₁ x ((w.take (q₁.eval x.length + q₂.eval x.length)).take (q₁.eval x.length)) &&
            accepts V₂ x ((w.take (q₁.eval x.length + q₂.eval x.length)).drop (q₁.eval x.length))) &&
          (w.drop (q₁.eval x.length + q₂.eval x.length) ==
            List.replicate (qPad.eval x.length - (q₁.eval x.length + q₂.eval x.length)) false)) := by
    refine Finset.filter_congr fun w hw => ?_
    have hwlen : w.length = (q₁.eval x.length + q₂.eval x.length) +
        (qPad.eval x.length - (q₁.eval x.length + q₂.eval x.length)) := mem_fixedLenWords.mp hw
    simp only [acceptsRel, Vmul, xp, wp, u1, u2, u12, mulVerifier, runProg, isPairWord_pairWord,
      wordToBool_singleton, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
      runProg_polyUnaryProg_val, List.length_append, List.length_replicate, accepts,
      List.length_drop, hwlen, Nat.add_sub_cancel_left]
  rw [hfilt,
    card_filter_padZeros (q₁.eval x.length + q₂.eval x.length)
      (qPad.eval x.length - (q₁.eval x.length + q₂.eval x.length))
      (fun u => accepts V₁ x (u.take (q₁.eval x.length)) &&
        accepts V₂ x (u.drop (q₁.eval x.length))),
    card_filter_fixedLenWords_mul (q₁.eval x.length) (q₂.eval x.length)
      (fun u => accepts V₁ x u) (fun v => accepts V₂ x v)]
  rfl

/-- **Fixed-Power `#P` Closure (`sharpP_pow`):** For any fixed `k : ℕ`, `f ∈ #P → f ^ k ∈ #P`. -/
theorem sharpP_pow {f : Word → Nat} (hf : InSharpP f) (k : Nat) :
    InSharpP (fun x => (f x) ^ k) := by
  induction k with
  | zero => simpa using sharpP_const 1
  | succ k ih =>
      have hmul := sharpP_mul ih hf
      simpa [Nat.pow_succ] using hmul

/-- **Finite-Product `#P` Closure (`sharpP_finset_prod`):** Any finite indexed product of `#P`
functions over a fixed `Finset ι` remains in `#P`. -/
theorem sharpP_finset_prod {ι : Type} [DecidableEq ι] (s : Finset ι) (F : ι → Word → Nat)
    (hF : ∀ i ∈ s, InSharpP (F i)) :
    InSharpP (fun x => ∏ i ∈ s, F i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using sharpP_const 1
  | insert a s ha ih =>
      have hFa : InSharpP (F a) := hF a (Finset.mem_insert_self a s)
      have hFs : InSharpP (fun x => ∏ i ∈ s, F i x) :=
        ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have hmul := sharpP_mul hFa hFs
      simpa [Finset.prod_insert ha] using hmul

/-! ## Section 2: Cai–Hemachandra Lucas-Indicator `#P` Realization (`FewP ⊆ Mod_p P` & `FewP ⊆ ⊕P`) -/

/-- `k`-fold unary concatenation `p x ++ p x ++ … ++ p x` in `OracleProg`. -/
def repeatAppendProg (p : OracleProg) : Nat → OracleProg
  | 0 => .const []
  | k + 1 => .append p (repeatAppendProg p k)

/-- `repeatAppendProg p k` is oracle-free whenever `p` is oracle-free. -/
theorem repeatAppendProg_isOracleFree {p : OracleProg} (hp : p.isOracleFree = true) (k : Nat) :
    (repeatAppendProg p k).isOracleFree = true := by
  induction k with
  | zero => rfl
  | succ k ih => simp [repeatAppendProg, OracleProg.isOracleFree, hp, ih]

/-- `repeatAppendProg p k` runs in polynomial time whenever `p` does. -/
theorem polyTimeProg_repeatAppendProg {p : OracleProg} {T : PolyBound}
    (hp : PolyTimeProg p T) (k : Nat) :
    ∃ T', PolyTimeProg (repeatAppendProg p k) T' := by
  induction k with
  | zero => exact polyTimeProg_const []
  | succ k ih =>
      obtain ⟨Tk, hk⟩ := ih
      exact polyTimeProg_append hp hk

/-- Output of `repeatAppendProg p k` has length `k * |(p x)|`. -/
theorem runProg_repeatAppendProg_val (p : OracleProg) (k : Nat) (x : Word) :
    (runProg (repeatAppendProg p k) emptyOracle x).val =
    (List.replicate k (runProg p emptyOracle x).val).flatten := by
  induction k with
  | zero => rfl
  | succ k ih => simp [repeatAppendProg, runProg, ih, List.replicate_succ]

/-- Length of `repeatAppendProg p k` output equals `k * (runProg p emptyOracle x).val.length`. -/
theorem runProg_repeatAppendProg_length (p : OracleProg) (k : Nat) (x : Word) :
    (runProg (repeatAppendProg p k) emptyOracle x).val.length =
    k * (runProg p emptyOracle x).val.length := by
  induction k with
  | zero => simp [repeatAppendProg, runProg]
  | succ k ih =>
      simp only [repeatAppendProg, runProg, List.length_append, ih, Nat.add_mul, Nat.one_mul]
      omega

/-- Checks `c` consecutive `(uChunk.length)`-bit slices of `w` via `checkSortedChunksProg V`.
Input format: `pairWord x (pairWord uQ (pairWord uR (pairWord uChunk w)))`. -/
def checkTuplePowProg (V : OracleProg) : Nat → OracleProg
  | 0 => .const [true]
  | c + 1 =>
      let x := OracleProg.fst .id
      let uQ := OracleProg.fst (.snd .id)
      let uR := OracleProg.fst (.snd (.snd .id))
      let uChunk := OracleProg.fst (.snd (.snd (.snd .id)))
      let w := OracleProg.snd (.snd (.snd (.snd .id)))
      let firstOk := OracleProg.comp (checkSortedChunksProg V)
        (.pair x (.pair uQ (.pair uR (.take uChunk w))))
      let nextIn := OracleProg.pair x (.pair uQ (.pair uR (.pair uChunk (.drop uChunk w))))
      .andB firstOk (.comp (checkTuplePowProg V c) nextIn)

/-- `checkTuplePowProg V c` is oracle-free whenever `V` is oracle-free. -/
theorem checkTuplePowProg_isOracleFree {V : OracleProg} (hV : V.isOracleFree = true) (c : Nat) :
    (checkTuplePowProg V c).isOracleFree = true := by
  induction c with
  | zero => rfl
  | succ c ih =>
      simp [checkTuplePowProg, OracleProg.isOracleFree, checkSortedChunksProg_isOracleFree hV, ih]

/-- `checkTuplePowProg V c` runs in polynomial time whenever `V` does. -/
theorem polyTimeProg_checkTuplePowProg {V : OracleProg} {TV : PolyBound}
    (hV : PolyTimeProg V TV) (c : Nat) :
    ∃ T, PolyTimeProg (checkTuplePowProg V c) T := by
  induction c with
  | zero => exact polyTimeProg_const [true]
  | succ c ih =>
      obtain ⟨Trec, hrec⟩ := ih
      obtain ⟨Tchk, hchk⟩ := polyTimeProg_checkSortedChunksProg hV
      obtain ⟨Tid, hid⟩ := polyTimeProg_id
      obtain ⟨Tx, hx⟩ := polyTimeProg_fst hid
      obtain ⟨Ts1, hs1⟩ := polyTimeProg_snd hid
      obtain ⟨TuQ, huQ⟩ := polyTimeProg_fst hs1
      obtain ⟨Ts2, hs2⟩ := polyTimeProg_snd hs1
      obtain ⟨TuR, huR⟩ := polyTimeProg_fst hs2
      obtain ⟨Ts3, hs3⟩ := polyTimeProg_snd hs2
      obtain ⟨TuC, huC⟩ := polyTimeProg_fst hs3
      obtain ⟨Tw, hw⟩ := polyTimeProg_snd hs3
      obtain ⟨Ttk, htk⟩ := polyTimeProg_take huC hw
      obtain ⟨Tdr, hdr⟩ := polyTimeProg_drop huC hw
      obtain ⟨Tp1, hp1⟩ := polyTimeProg_pair huR htk
      obtain ⟨Tp2, hp2⟩ := polyTimeProg_pair huQ hp1
      obtain ⟨Tp3, hp3⟩ := polyTimeProg_pair hx hp2
      obtain ⟨Tfst, hfst⟩ := polyTimeProg_comp hchk hp3
      obtain ⟨Tq1, hq1⟩ := polyTimeProg_pair huC hdr
      obtain ⟨Tq2, hq2⟩ := polyTimeProg_pair huR hq1
      obtain ⟨Tq3, hq3⟩ := polyTimeProg_pair huQ hq2
      obtain ⟨Tq4, hq4⟩ := polyTimeProg_pair hx hq3
      obtain ⟨Tsnd, hsnd⟩ := polyTimeProg_comp hrec hq4
      exact polyTimeProg_andB hfst hsnd

/-- Exact functional specification of `checkTuplePowProg V c`. -/
theorem runProg_checkTuplePowProg_val (V : OracleProg) (x uQ uR uChunk : Word) :
    ∀ (c : Nat) (w : Word),
      wordToBool (runProg (checkTuplePowProg V c) emptyOracle
        (pairWord x (pairWord uQ (pairWord uR (pairWord uChunk w))))).val =
      ((splitChunks uChunk.length c w).all (fun seg =>
        decide (seg.length = uR.length * uQ.length) &&
          isStrictlyIncreasing (splitChunks uQ.length uR.length seg) &&
          (splitChunks uQ.length uR.length seg).all (fun u => accepts V x u)))
  | 0, _ => by simp [checkTuplePowProg, runProg, splitChunks]
  | c + 1, w => by
      simp only [checkTuplePowProg, runProg, fstWord_pairWord, sndWord_pairWord,
        wordToBool_singleton, splitChunks, List.all_cons]
      rw [runProg_checkSortedChunksProg_val, runProg_checkTuplePowProg_val V x uQ uR uChunk c]

/-- Exact witness count of `checkTuplePowProg V c` on `(c * (r * q))`-bit strings equals
`(Nat.choose (witnessCount V q x) r) ^ c`. -/
theorem card_filter_checkTuplePowProg (V : OracleProg) (q : PolyBound) (x : Word)
    (r : Nat) (uQ uR uChunk : Word)
    (huQ : uQ.length = q.eval x.length)
    (huR : uR.length = r)
    (huC : uChunk.length = r * q.eval x.length) :
    ∀ c : Nat,
      ((fixedLenWords (c * (r * q.eval x.length))).filter (fun w =>
        wordToBool (runProg (checkTuplePowProg V c) emptyOracle
          (pairWord x (pairWord uQ (pairWord uR (pairWord uChunk w))))).val)).card =
      (Nat.choose (witnessCount V q x) r) ^ c := by
  intro c
  induction c with
  | zero =>
      simp [checkTuplePowProg, runProg, fixedLenWords]
  | succ c ih =>
      have hlenEq : (c + 1) * (r * q.eval x.length) =
          r * q.eval x.length + c * (r * q.eval x.length) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hlenEq]
      have hfilt :
          (fixedLenWords (r * q.eval x.length + c * (r * q.eval x.length))).filter (fun w =>
            wordToBool (runProg (checkTuplePowProg V (c + 1)) emptyOracle
              (pairWord x (pairWord uQ (pairWord uR (pairWord uChunk w))))).val) =
          (fixedLenWords (r * q.eval x.length + c * (r * q.eval x.length))).filter (fun w =>
            wordToBool (runProg (checkSortedChunksProg V) emptyOracle
              (pairWord x (pairWord uQ (pairWord uR (w.take (r * q.eval x.length)))))).val &&
            wordToBool (runProg (checkTuplePowProg V c) emptyOracle
              (pairWord x (pairWord uQ (pairWord uR (pairWord uChunk
                (w.drop (r * q.eval x.length))))))).val) := by
        refine Finset.filter_congr fun w _ => ?_
        simp only [checkTuplePowProg, runProg, fstWord_pairWord, sndWord_pairWord,
          wordToBool_singleton, huC]
      rw [hfilt,
        card_filter_fixedLenWords_mul (r * q.eval x.length) (c * (r * q.eval x.length))
          (fun u => wordToBool (runProg (checkSortedChunksProg V) emptyOracle
            (pairWord x (pairWord uQ (pairWord uR u)))).val)
          (fun v => wordToBool (runProg (checkTuplePowProg V c) emptyOracle
            (pairWord x (pairWord uQ (pairWord uR (pairWord uChunk v))))).val),
        ih, Nat.pow_succ, Nat.mul_comm]
      congr 1
      let S : Finset Word := (fixedLenWords (q.eval x.length)).filter (fun u => accepts V x u)
      have hS : ∀ u ∈ S, u.length = q.eval x.length := fun u hu =>
        mem_fixedLenWords.mp (Finset.mem_filter.mp hu).1
      rw [show witnessCount V q x = S.card from rfl,
        ← choose_sharpP_is_strictly_sorted_tuples S (q.eval x.length) r hS]
      congr 1
      ext w
      simp only [Finset.mem_filter, mem_fixedLenWords]
      constructor
      · rintro ⟨hwlen, hacc⟩
        rw [runProg_checkSortedChunksProg_val, huQ, huR] at hacc
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hacc ⊢
        refine ⟨hwlen, hacc.1.2, fun u hu => ?_⟩
        exact Finset.mem_filter.mpr
          ⟨mem_fixedLenWords.mpr (mem_splitChunks_length hwlen u hu), hacc.2 u hu⟩
      · rintro ⟨hwlen, hrest⟩
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrest
        refine ⟨hwlen, ?_⟩
        rw [runProg_checkSortedChunksProg_val, huQ, huR]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact ⟨⟨hwlen, hrest.1⟩, fun u hu => (Finset.mem_filter.mp (hrest.2 u hu)).2⟩

/-- Single-factor checker for `chFactorNat p j m = 1 + (p - 1) * choose(m, p^j)^(p - 1)`.
Input: `pairWord x (pairWord uQ (pairWord uPow slice))`, where `slice` has expected length
`p + (p - 1) * (uPow.length * uQ.length)`. -/
def chFactorCheckProg (p : Nat) (V : OracleProg) : OracleProg :=
  let x := OracleProg.fst .id
  let uQ := OracleProg.fst (.snd .id)
  let uPow := OracleProg.fst (.snd (.snd .id))
  let slice := OracleProg.snd (.snd (.snd .id))
  let uChunk := OracleProg.comp unaryMulProg (.pair uPow uQ)
  let uTupLen := repeatAppendProg uChunk (p - 1)
  let uSelLen := OracleProg.const (List.replicate (p - 1) true)
  let uBodyLen := OracleProg.append uSelLen uTupLen
  let tag := OracleProg.head slice
  let body := OracleProg.tail slice
  let lenOk := OracleProg.eqWord (.lenUnary body) (.lenUnary uBodyLen)
  let zeroBranch := OracleProg.eqWord body (.zeros body)
  let sel := OracleProg.take uSelLen body
  let tups := OracleProg.drop uSelLen body
  let selOk := OracleProg.comp (checkUnaryLtProg (p - 1) (p - 1)) sel
  let tupsOk := OracleProg.comp (checkTuplePowProg V (p - 1))
    (.pair x (.pair uQ (.pair uPow (.pair uChunk tups))))
  .andB lenOk (.ite tag (.andB selOk tupsOk) zeroBranch)

/-- `chFactorCheckProg p V` is oracle-free whenever `V` is oracle-free. -/
theorem chFactorCheckProg_isOracleFree {p : Nat} {V : OracleProg} (hV : V.isOracleFree = true) :
    (chFactorCheckProg p V).isOracleFree = true := by
  simp [chFactorCheckProg, OracleProg.isOracleFree, repeatAppendProg_isOracleFree,
    checkUnaryLtProg_isOracleFree, checkTuplePowProg_isOracleFree hV]

/-- `chFactorCheckProg p V` runs in polynomial time whenever `V` does. -/
theorem polyTimeProg_chFactorCheckProg (p : Nat) {V : OracleProg} {TV : PolyBound}
    (hV : PolyTimeProg V TV) :
    ∃ T, PolyTimeProg (chFactorCheckProg p V) T := by
  obtain ⟨Tid, hid⟩ := polyTimeProg_id
  obtain ⟨Tx, hx⟩ := polyTimeProg_fst hid
  obtain ⟨Ts1, hs1⟩ := polyTimeProg_snd hid
  obtain ⟨TuQ, huQ⟩ := polyTimeProg_fst hs1
  obtain ⟨Ts2, hs2⟩ := polyTimeProg_snd hs1
  obtain ⟨TuP, huP⟩ := polyTimeProg_fst hs2
  obtain ⟨Tsl, hsl⟩ := polyTimeProg_snd hs2
  obtain ⟨Tm, hm⟩ := polyTimeProg_unaryMulProg
  obtain ⟨Tpr, hpr⟩ := polyTimeProg_pair huP huQ
  obtain ⟨TuC, huC⟩ := polyTimeProg_comp hm hpr
  obtain ⟨TuT, huT⟩ := polyTimeProg_repeatAppendProg huC (p - 1)
  obtain ⟨TuS, huS⟩ := polyTimeProg_const (List.replicate (p - 1) true)
  obtain ⟨TuB, huB⟩ := polyTimeProg_append huS huT
  obtain ⟨Ttg, htg⟩ := polyTimeProg_head hsl
  obtain ⟨Tbd, hbd⟩ := polyTimeProg_tail hsl
  obtain ⟨Tlb1, hlb1⟩ := polyTimeProg_lenUnary hbd
  obtain ⟨Tlb2, hlb2⟩ := polyTimeProg_lenUnary huB
  obtain ⟨Tlok, hlok⟩ := polyTimeProg_eqWord hlb1 hlb2
  obtain ⟨Tz, hz⟩ := polyTimeProg_zeros hbd
  obtain ⟨Tzb, hzb⟩ := polyTimeProg_eqWord hbd hz
  obtain ⟨Tsel, hsel⟩ := polyTimeProg_take huS hbd
  obtain ⟨Ttup, htup⟩ := polyTimeProg_drop huS hbd
  obtain ⟨Tcu, hcu⟩ := polyTimeProg_checkUnaryLtProg (p - 1) (p - 1)
  obtain ⟨Tsok, hsok⟩ := polyTimeProg_comp hcu hsel
  obtain ⟨Tct, hct⟩ := polyTimeProg_checkTuplePowProg hV (p - 1)
  obtain ⟨Tp1, hp1⟩ := polyTimeProg_pair huC htup
  obtain ⟨Tp2, hp2⟩ := polyTimeProg_pair huP hp1
  obtain ⟨Tp3, hp3⟩ := polyTimeProg_pair huQ hp2
  obtain ⟨Tp4, hp4⟩ := polyTimeProg_pair hx hp3
  obtain ⟨Ttok, htok⟩ := polyTimeProg_comp hct hp4
  obtain ⟨Tone, hone⟩ := polyTimeProg_andB hsok htok
  obtain ⟨Tite, hite⟩ := polyTimeProg_ite htg hone hzb
  exact polyTimeProg_andB hlok hite

/-- Exact witness count of `chFactorCheckProg p V` on words of length
`p + (p - 1) * (p ^ j * q.eval x.length)` equals `chFactorNat p j (witnessCount V q x)`. -/
theorem card_filter_chFactorCheckProg {p : Nat} (hp : 1 ≤ p) (V : OracleProg) (q : PolyBound)
    (x : Word) (j : Nat) (uQ uPow : Word)
    (huQ : uQ.length = q.eval x.length)
    (huP : uPow.length = p ^ j) :
    ((fixedLenWords (p + (p - 1) * (p ^ j * q.eval x.length))).filter (fun slice =>
      wordToBool (runProg (chFactorCheckProg p V) emptyOracle
        (pairWord x (pairWord uQ (pairWord uPow slice)))).val)).card =
    chFactorNat p j (witnessCount V q x) := by
  let bodyLen := (p - 1) + (p - 1) * (p ^ j * q.eval x.length)
  have htot : p + (p - 1) * (p ^ j * q.eval x.length) = bodyLen + 1 := by omega
  rw [htot]
  let uChunk := List.replicate (p ^ j * q.eval x.length) true
  have hfilt :
      (fixedLenWords (bodyLen + 1)).filter (fun slice =>
        wordToBool (runProg (chFactorCheckProg p V) emptyOracle
          (pairWord x (pairWord uQ (pairWord uPow slice)))).val) =
      (fixedLenWords (bodyLen + 1)).filter (fun slice =>
        if slice.headD false then
          wordToBool (runProg (checkUnaryLtProg (p - 1) (p - 1)) emptyOracle
            (slice.tail.take (p - 1))).val &&
          wordToBool (runProg (checkTuplePowProg V (p - 1)) emptyOracle
            (pairWord x (pairWord uQ (pairWord uPow (pairWord uChunk
              (slice.tail.drop (p - 1))))))).val
        else
          slice.tail == List.replicate bodyLen false) := by
    refine Finset.filter_congr fun slice hsl => ?_
    have hlen : slice.length = bodyLen + 1 := mem_fixedLenWords.mp hsl
    have htlen : slice.tail.length = bodyLen := by
      cases slice with
      | nil => simp at hlen
      | cons _ _ => simp at hlen ⊢; omega
    simp only [chFactorCheckProg, runProg, fstWord_pairWord, sndWord_pairWord,
      wordToBool_singleton, runProg_unaryMulProg_val, huQ, huP, List.length_append,
      List.length_replicate, runProg_repeatAppendProg_length, htlen]
    have hbodyDef : (p - 1) + (p - 1) * (p ^ j * q.eval x.length) = bodyLen := rfl
    rw [hbodyDef]
    have heqLen : (List.replicate bodyLen true == List.replicate bodyLen true) = true := by simp
    rw [heqLen]
    cases slice.headD false <;> simp [uChunk]
  rw [hfilt,
    card_filter_fixedLenWords_cons bodyLen
      (fun u => u == List.replicate bodyLen false)
      (fun u => wordToBool (runProg (checkUnaryLtProg (p - 1) (p - 1)) emptyOracle
          (u.take (p - 1))).val &&
        wordToBool (runProg (checkTuplePowProg V (p - 1)) emptyOracle
          (pairWord x (pairWord uQ (pairWord uPow (pairWord uChunk
            (u.drop (p - 1))))))).val),
    card_filter_allZeros]
  dsimp only [bodyLen]
  rw [card_filter_fixedLenWords_mul (p - 1) ((p - 1) * (p ^ j * q.eval x.length))
      (fun u => wordToBool (runProg (checkUnaryLtProg (p - 1) (p - 1)) emptyOracle u).val)
      (fun v => wordToBool (runProg (checkTuplePowProg V (p - 1)) emptyOracle
        (pairWord x (pairWord uQ (pairWord uPow (pairWord uChunk v))))).val),
    card_filter_checkUnaryLtProg (Nat.le_succ (p - 1)),
    card_filter_checkTuplePowProg V q x (p ^ j) uQ uPow uChunk huQ huP
      (by simp [uChunk]) (p - 1)]
  rfl

/-- Loop step for the `k`-fold Lucas-indicator product verifier.
Outer input: `env = pairWord x (pairWord uQ (pairWord uB w))`.
Accumulator: `acc = pairWord ok (pairWord uPow rem)`.
While `uPow.length ≤ uB.length`, consumes one factor slice of length
`p + (p - 1) * (uPow.length * uQ.length)` from `rem`, verifies it with `chFactorCheckProg p V`,
and multiplies `uPow` by `p`. Once `uPow.length > uB.length`, leaves `acc` unchanged. -/
def chProductStep (p : Nat) (V : OracleProg) : OracleProg :=
  let env := OracleProg.fst .id
  let acc := OracleProg.snd .id
  let x := OracleProg.fst env
  let uQ := OracleProg.fst (.snd env)
  let uB := OracleProg.fst (.snd (.snd env))
  let ok := OracleProg.fst acc
  let uPow := OracleProg.fst (.snd acc)
  let rem := OracleProg.snd (.snd acc)
  let active := OracleProg.lenLe uPow uB
  let uChunk := OracleProg.comp unaryMulProg (.pair uPow uQ)
  let uSliceLen := OracleProg.append (.const (List.replicate p true))
    (repeatAppendProg uChunk (p - 1))
  let slice := OracleProg.take uSliceLen rem
  let rem' := OracleProg.drop uSliceLen rem
  let facOk := OracleProg.comp (chFactorCheckProg p V)
    (.pair x (.pair uQ (.pair uPow slice)))
  let uPow' := repeatAppendProg uPow p
  .ite (.andB ok active)
    (.pair facOk (.pair uPow' rem'))
    acc

/-- `chProductStep p V` is oracle-free whenever `V` is oracle-free. -/
theorem chProductStep_isOracleFree {p : Nat} {V : OracleProg} (hV : V.isOracleFree = true) :
    (chProductStep p V).isOracleFree = true := by
  have h1 : (repeatAppendProg
      (OracleProg.comp unaryMulProg
        (OracleProg.pair (OracleProg.fst (OracleProg.snd (OracleProg.snd OracleProg.id)))
          (OracleProg.fst (OracleProg.snd (OracleProg.fst OracleProg.id)))))
      (p - 1)).isOracleFree = true :=
    repeatAppendProg_isOracleFree rfl (p - 1)
  have h2 : (repeatAppendProg
      (OracleProg.fst (OracleProg.snd (OracleProg.snd OracleProg.id))) p).isOracleFree = true :=
    repeatAppendProg_isOracleFree rfl p
  simp [chProductStep, OracleProg.isOracleFree, h1, h2, chFactorCheckProg_isOracleFree hV]

/-- `chProductStep p V` runs in polynomial time whenever `V` does. -/
theorem polyTimeProg_chProductStep (p : Nat) {V : OracleProg} {TV : PolyBound}
    (hV : PolyTimeProg V TV) :
    ∃ T, PolyTimeProg (chProductStep p V) T := by
  obtain ⟨Tid, hid⟩ := polyTimeProg_id
  obtain ⟨Tenv, henv⟩ := polyTimeProg_fst hid
  obtain ⟨Tacc, hacc⟩ := polyTimeProg_snd hid
  obtain ⟨Tx, hx⟩ := polyTimeProg_fst henv
  obtain ⟨Ts1, hs1⟩ := polyTimeProg_snd henv
  obtain ⟨TuQ, huQ⟩ := polyTimeProg_fst hs1
  obtain ⟨Ts2, hs2⟩ := polyTimeProg_snd hs1
  obtain ⟨TuB, huB⟩ := polyTimeProg_fst hs2
  obtain ⟨Tok, hok⟩ := polyTimeProg_fst hacc
  obtain ⟨Ta1, ha1⟩ := polyTimeProg_snd hacc
  obtain ⟨TuP, huP⟩ := polyTimeProg_fst ha1
  obtain ⟨Trem, hrem⟩ := polyTimeProg_snd ha1
  obtain ⟨Tact, hact⟩ := polyTimeProg_lenLe huP huB
  obtain ⟨Tga, hga⟩ := polyTimeProg_andB hok hact
  obtain ⟨Tm, hm⟩ := polyTimeProg_unaryMulProg
  obtain ⟨Tpq, hpq⟩ := polyTimeProg_pair huP huQ
  obtain ⟨TuC, huC⟩ := polyTimeProg_comp hm hpq
  obtain ⟨TrepC, hrepC⟩ := polyTimeProg_repeatAppendProg huC (p - 1)
  obtain ⟨Tcp, hcp⟩ := polyTimeProg_const (List.replicate p true)
  obtain ⟨TuS, huS⟩ := polyTimeProg_append hcp hrepC
  obtain ⟨Tsl, hsl⟩ := polyTimeProg_take huS hrem
  obtain ⟨Trm', hrm'⟩ := polyTimeProg_drop huS hrem
  obtain ⟨Tfc, hfc⟩ := polyTimeProg_chFactorCheckProg p hV
  obtain ⟨Tp1, hp1⟩ := polyTimeProg_pair huP hsl
  obtain ⟨Tp2, hp2⟩ := polyTimeProg_pair huQ hp1
  obtain ⟨Tp3, hp3⟩ := polyTimeProg_pair hx hp2
  obtain ⟨Tfok, hfok⟩ := polyTimeProg_comp hfc hp3
  obtain ⟨TuP', huP'⟩ := polyTimeProg_repeatAppendProg huP p
  obtain ⟨Tq1, hq1⟩ := polyTimeProg_pair huP' hrm'
  obtain ⟨Tq2, hq2⟩ := polyTimeProg_pair hfok hq1
  exact polyTimeProg_ite hga hq2 hacc

/-- Total bit-length consumed by the first `k` Lucas factors `j = 0, …, k - 1`. -/
def chPrefixLen (p qn : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => chPrefixLen p qn k + (p + (p - 1) * (p ^ k * qn))

/-- Exact closed form of the prefix bit-length:
`chPrefixLen p qn k = k * p + (p ^ k - 1) * qn`. -/
theorem chPrefixLen_eq {p : Nat} (hp : 1 ≤ p) (qn k : Nat) :
    chPrefixLen p qn k = k * p + (p ^ k - 1) * qn := by
  induction k with
  | zero => simp [chPrefixLen]
  | succ k ih =>
      simp only [chPrefixLen, ih]
      have h1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ (by omega)
      have h2 : p ^ k * p - 1 = (p ^ k - 1) + (p - 1) * p ^ k := by
        have hmul : (p - 1) * p ^ k + 1 * p ^ k = p * p ^ k := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hp]
        rw [Nat.one_mul] at hmul
        have hmul' : p ^ k * p = p * p ^ k := Nat.mul_comm _ _
        omega
      have h3 : ((p ^ k - 1) + (p - 1) * p ^ k) * qn =
          (p ^ k - 1) * qn + (p - 1) * (p ^ k * qn) := by
        rw [Nat.add_mul, Nat.mul_assoc]
      have hkp : (k + 1) * p = k * p + p := by rw [Nat.add_mul, Nat.one_mul]
      rw [Nat.pow_succ, h2, h3, hkp]
      omega

/-- Exact polynomial upper bound on `chPrefixLen p qn (Nat.log p B + 1)` for `p ≥ 2` and `B ≥ 1`:
bounded by `(B + 1) * p + p * B * qn`. -/
theorem chPrefixLen_log_le {p : Nat} (hp : 2 ≤ p) (qn B : Nat) (hB : 1 ≤ B) :
    chPrefixLen p qn (Nat.log p B + 1) ≤ (B + 1) * p + p * B * qn := by
  rw [chPrefixLen_eq (by omega)]
  have hlog_le : Nat.log p B ≤ B := by
    have hlt : B < p ^ B := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp B)
    exact Nat.le_of_lt (Nat.log_lt_of_lt_pow (by omega) hlt)
  have hpow_le : p ^ (Nat.log p B) ≤ B := Nat.pow_log_le_self p (by omega)
  have hpow_succ : p ^ (Nat.log p B + 1) ≤ p * B := by
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left p hpow_le
  have h1 : (Nat.log p B + 1) * p ≤ (B + 1) * p :=
    Nat.mul_le_mul_right p (Nat.add_le_add_right hlog_le 1)
  have h2 : (p ^ (Nat.log p B + 1) - 1) * qn ≤ p * B * qn :=
    Nat.mul_le_mul_right qn (Nat.le_trans (Nat.sub_le _ 1) hpow_succ)
  omega

/-- Concrete polynomial witness-length bound for the full `k`-fold Lucas-indicator product. -/
def chProductWitnessLen (p : Nat) (q b : PolyBound) : PolyBound :=
  let b' := b.add (PolyBound.const 1)
  ((b'.add (PolyBound.const 1)).scale p).add ((b'.scale p).mul q)

/-- `chPrefixLen p (q.eval n) (Nat.log p (b'.eval n) + 1)` fits inside
`(chProductWitnessLen p q b).eval n`. -/
theorem chPrefixLen_le_witnessLen {p : Nat} (hp : 2 ≤ p) (q b : PolyBound) (n : Nat) :
    chPrefixLen p (q.eval n) (Nat.log p ((b.add (PolyBound.const 1)).eval n) + 1) ≤
    (chProductWitnessLen p q b).eval n := by
  let b' := b.add (PolyBound.const 1)
  have hB : 1 ≤ b'.eval n := by
    have := PolyBound.le_eval_add b (PolyBound.const 1) n
    simp only [PolyBound.eval_const] at this
    dsimp only [b']
    omega
  have h1 := chPrefixLen_log_le hp (q.eval n) (b'.eval n) hB
  have h2 := PolyBound.le_eval_add ((b'.add (PolyBound.const 1)).scale p) ((b'.scale p).mul q) n
  have h3 := PolyBound.le_eval_add b' (PolyBound.const 1) n
  simp only [PolyBound.eval_scale, PolyBound.eval_mul, PolyBound.eval_const] at h2 h3
  have h4 : (b'.eval n + 1) * p ≤ p * (b'.add (PolyBound.const 1)).eval n := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left p h3
  change chPrefixLen p (q.eval n) (Nat.log p (b'.eval n) + 1) ≤
    (((b'.add (PolyBound.const 1)).scale p).add ((b'.scale p).mul q)).eval n
  omega

/-- Full oracle-free `OracleProg` verifier for the `k`-fold Lucas-indicator product
`∏_{j < k} chFactorNat p j (witnessCount V q x)` with `k = Nat.log p (b'.eval |x|) + 1`. -/
def chProductVerifier (p : Nat) (V : OracleProg) (q b : PolyBound) : OracleProg :=
  let b' := b.add (PolyBound.const 1)
  let x := OracleProg.fst .id
  let w := OracleProg.snd .id
  let uQ := OracleProg.comp (polyUnaryProg q) x
  let uB := OracleProg.comp (polyUnaryProg b') x
  let env := OracleProg.pair x (.pair uQ (.pair uB w))
  let loopProg := OracleProg.comp
    (.iter (.fst (.snd (.snd .id)))
      (.pair (.const [true]) (.pair (.const [true]) (.snd (.snd (.snd .id)))))
      (chProductStep p V))
    env
  let resOk := OracleProg.fst loopProg
  let resRem := OracleProg.snd (.snd loopProg)
  let tailOk := OracleProg.eqWord resRem (.zeros resRem)
  .ite (.isPair .id) (.andB resOk tailOk) (.const [false])

/-- `chProductVerifier p V q b` runs in polynomial time whenever `V` does. -/
theorem polyTimeProg_chProductVerifier (p : Nat) {V : OracleProg} {TV : PolyBound}
    (hV : PolyTimeProg V TV) (q b : PolyBound) :
    ∃ T, PolyTimeProg (chProductVerifier p V q b) T := by
  let b' := b.add (PolyBound.const 1)
  obtain ⟨Tstep, hstep⟩ := polyTimeProg_chProductStep p hV
  obtain ⟨Tid, hid⟩ := polyTimeProg_id
  obtain ⟨Tip, hip⟩ := polyTimeProg_isPair hid
  obtain ⟨Tx, hx⟩ := polyTimeProg_fst hid
  obtain ⟨Tw, hw⟩ := polyTimeProg_snd hid
  obtain ⟨Tq, hq⟩ := polyTimeProg_polyUnaryProg q
  obtain ⟨Tb', hb'⟩ := polyTimeProg_polyUnaryProg b'
  obtain ⟨TuQ, huQ⟩ := polyTimeProg_comp hq hx
  obtain ⟨TuB, huB⟩ := polyTimeProg_comp hb' hx
  obtain ⟨Te1, he1⟩ := polyTimeProg_pair huB hw
  obtain ⟨Te2, he2⟩ := polyTimeProg_pair huQ he1
  obtain ⟨Tenv, henv⟩ := polyTimeProg_pair hx he2
  -- First prove the inner `.iter` program runs in polynomial time on every `env : Word`!
  let bP : OracleProg := .fst (.snd (.snd .id))
  let iP : OracleProg := .pair (.const [true]) (.pair (.const [true]) (.snd (.snd (.snd .id))))
  let iterP : OracleProg := .iter bP iP (chProductStep p V)
  have hiterPoly : ∃ Titer, PolyTimeProg iterP Titer := by
    obtain ⟨TbP, hbP⟩ : ∃ T, PolyTimeProg bP T := by
      obtain ⟨T1, h1⟩ := polyTimeProg_snd hid
      obtain ⟨T2, h2⟩ := polyTimeProg_snd h1
      exact polyTimeProg_fst h2
    obtain ⟨TiP, hiP⟩ : ∃ T, PolyTimeProg iP T := by
      obtain ⟨T1, h1⟩ := polyTimeProg_snd hid
      obtain ⟨T2, h2⟩ := polyTimeProg_snd h1
      obtain ⟨T3, h3⟩ := polyTimeProg_snd h2
      obtain ⟨Tc1, hc1⟩ := polyTimeProg_const [true]
      obtain ⟨Tp1, hp1⟩ := polyTimeProg_pair hc1 h3
      exact polyTimeProg_pair hc1 hp1
    -- Key invariant: `uPow.length ≤ max 1 (p * env.length)` AND `rem.length ≤ env.length`!
    -- Therefore `acc.length ≤ 2 * (max 1 (p * env.length)) + env.length + 10` at EVERY step!
    let inB : PolyBound := (PolyBound.linear.scale (2 * p + 3)).add (PolyBound.const 14)
    let Sb : PolyBound := Tstep.comp inB
    let perIt : PolyBound := Sb.add ((PolyBound.linear.scale (2 * p + 3)).add (PolyBound.const 18))
    let totalIter : PolyBound :=
      ((TbP.add TiP).add (PolyBound.linear.mul perIt)).add (PolyBound.const 10)
    have hiterOF : iterP.isOracleFree = true := by
      simp [iterP, bP, iP, OracleProg.isOracleFree, chProductStep_isOracleFree hV.1]
    refine ⟨totalIter, hiterOF, fun env => ?_⟩
    have huB_le : (fstWord (sndWord (sndWord env))).length ≤ env.length :=
      Nat.le_trans (fstWord_length_le _) (Nat.le_trans (sndWord_length_le _) (sndWord_length_le _))
    have hrem0_le : (sndWord (sndWord (sndWord env))).length ≤ env.length :=
      Nat.le_trans (sndWord_length_le _) (Nat.le_trans (sndWord_length_le _) (sndWord_length_le _))
    let capU := p * env.length + 1
    let capAcc := 2 * capU + env.length + 10
    have hstepInv : ∀ acc : Word,
        acc.length ≤ capAcc →
        (fstWord (sndWord acc)).length ≤ capU →
        (sndWord (sndWord acc)).length ≤ env.length →
        (runProg (chProductStep p V) emptyOracle (pairWord env acc)).steps ≤ Sb.eval env.length ∧
        (runProg (chProductStep p V) emptyOracle (pairWord env acc)).val.length ≤ capAcc ∧
        (fstWord (sndWord (runProg (chProductStep p V) emptyOracle (pairWord env acc)).val)).length ≤ capU ∧
        (sndWord (sndWord (runProg (chProductStep p V) emptyOracle (pairWord env acc)).val)).length ≤ env.length := by
      intro acc hacc hup hrm
      have hpairLen : (pairWord env acc).length ≤ inB.eval env.length := by
        rw [pairWord_length]
        have h1 := PolyBound.le_eval_add (PolyBound.linear.scale (2 * p + 3))
          (PolyBound.const 14) env.length
        simp only [PolyBound.eval_scale, PolyBound.eval_linear, PolyBound.eval_const] at h1
        have hexp : (2 * p + 3) * (env.length + 1) =
            2 * (p * env.length) + 3 * env.length + 2 * p + 3 := by ring
        rw [hexp] at h1
        dsimp only [inB, capAcc, capU] at hacc ⊢
        omega
      have hS : (runProg (chProductStep p V) emptyOracle (pairWord env acc)).steps ≤ Sb.eval env.length :=
        Nat.le_trans (hstep.2 _)
          (Nat.le_trans (Tstep.eval_mono hpairLen) (PolyBound.le_eval_comp Tstep inB env.length))
      refine ⟨hS, ?_⟩
      simp only [chProductStep, runProg, fstWord_pairWord, sndWord_pairWord]
      by_cases hcond : (wordToBool (fstWord acc) &&
          decide ((fstWord (sndWord acc)).length ≤ (fstWord (sndWord (sndWord env))).length)) = true
      · simp only [hcond, wordToBool_singleton, ↓reduceIte]
        have hupLeB : (fstWord (sndWord acc)).length ≤ env.length := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          exact Nat.le_trans hcond.2 huB_le
        have hup' : (runProg (repeatAppendProg (.fst (.snd (.snd .id))) p) emptyOracle
            (pairWord env acc)).val.length ≤ capU := by
          rw [runProg_repeatAppendProg_length]
          simp only [runProg, sndWord_pairWord]
          have hmul : p * (fstWord (sndWord acc)).length ≤ p * env.length :=
            Nat.mul_le_mul_left p hupLeB
          dsimp only [capU]
          omega
        have hfacLen : ∀ z : Word, (runProg (chFactorCheckProg p V) emptyOracle z).val.length = 1 :=
          fun z => by simp [chFactorCheckProg, runProg]
        refine ⟨?_, ?_, ?_⟩
        · simp only [pairWord_length, hfacLen, List.length_drop]
          dsimp only [capAcc]
          omega
        · simp only [fstWord_pairWord, sndWord_pairWord]
          exact hup'
        · simp only [sndWord_pairWord, List.length_drop]
          omega
      · simp only [hcond, wordToBool_singleton]
        exact ⟨hacc, hup, hrm⟩
    have hiterBound : ∀ (k : Nat) (acc : ProgResult),
        acc.val.length ≤ capAcc →
        (fstWord (sndWord acc.val)).length ≤ capU →
        (sndWord (sndWord acc.val)).length ≤ env.length →
        (runIter (runProg (chProductStep p V) emptyOracle) env k acc).steps ≤
          acc.steps + k * (Sb.eval env.length + 2 * env.length + capAcc + 3) := by
      intro k
      induction k with
      | zero => intro acc _ _ _; simp [runIter]
      | succ k ihk =>
          intro acc ha hu hr
          obtain ⟨hS, ha', hu', hr'⟩ := hstepInv acc.val ha hu hr
          let nextAcc : ProgResult :=
            ⟨(runProg (chProductStep p V) emptyOracle (pairWord env acc.val)).val,
              acc.steps + (runProg (chProductStep p V) emptyOracle (pairWord env acc.val)).steps +
                2 * env.length + acc.val.length + 3,
              acc.queries ++ (runProg (chProductStep p V) emptyOracle (pairWord env acc.val)).queries⟩
          have hrec := ihk nextAcc ha' hu' hr'
          change (runIter (runProg (chProductStep p V) emptyOracle) env k nextAcc).steps ≤ _
          calc (runIter (runProg (chProductStep p V) emptyOracle) env k nextAcc).steps
              ≤ nextAcc.steps + k * (Sb.eval env.length + 2 * env.length + capAcc + 3) := hrec
            _ ≤ acc.steps + (k + 1) * (Sb.eval env.length + 2 * env.length + capAcc + 3) := by
                dsimp only [nextAcc]
                have hmul : (k + 1) * (Sb.eval env.length + 2 * env.length + capAcc + 3) =
                    k * (Sb.eval env.length + 2 * env.length + capAcc + 3) +
                    (Sb.eval env.length + 2 * env.length + capAcc + 3) := by
                  rw [Nat.add_mul, Nat.one_mul]
                rw [hmul]
                omega
    let initAcc : ProgResult :=
      ⟨(runProg iP emptyOracle env).val,
        (runProg bP emptyOracle env).steps + (runProg iP emptyOracle env).steps + 1,
        (runProg bP emptyOracle env).queries ++ (runProg iP emptyOracle env).queries⟩
    have hinitVal : initAcc.val =
        pairWord [true] (pairWord [true] (sndWord (sndWord (sndWord env)))) := by
      simp [initAcc, iP, runProg]
    have hinitLen : initAcc.val.length ≤ capAcc := by
      rw [hinitVal]; simp only [pairWord_length, List.length_singleton]; dsimp only [capAcc, capU]; omega
    have hinitU : (fstWord (sndWord initAcc.val)).length ≤ capU := by
      rw [hinitVal]; simp only [fstWord_pairWord, sndWord_pairWord, List.length_singleton]
      dsimp only [capU]; omega
    have hinitR : (sndWord (sndWord initAcc.val)).length ≤ env.length := by
      rw [hinitVal]; simp only [sndWord_pairWord]; exact hrem0_le
    have hres := hiterBound (runProg bP emptyOracle env).val.length initAcc hinitLen hinitU hinitR
    have hbLen : (runProg bP emptyOracle env).val.length = (fstWord (sndWord (sndWord env))).length := by
      simp [bP, runProg]
    have hper : Sb.eval env.length + 2 * env.length + capAcc + 3 ≤ perIt.eval env.length := by
      have hp1 := PolyBound.le_eval_add Sb
        ((PolyBound.linear.scale (2 * p + 3)).add (PolyBound.const 18)) env.length
      have hp2 := PolyBound.le_eval_add (PolyBound.linear.scale (2 * p + 3))
        (PolyBound.const 18) env.length
      simp only [PolyBound.eval_scale, PolyBound.eval_linear, PolyBound.eval_const] at hp1 hp2
      have hexp : (2 * p + 3) * (env.length + 1) =
          2 * (p * env.length) + 3 * env.length + 2 * p + 3 := by ring
      rw [hexp] at hp2
      dsimp only [perIt, capAcc, capU]
      omega
    have hloop : (runProg bP emptyOracle env).val.length *
        (Sb.eval env.length + 2 * env.length + capAcc + 3) ≤
        (PolyBound.linear.mul perIt).eval env.length := by
      rw [hbLen]
      simp only [PolyBound.eval_mul, PolyBound.eval_linear]
      exact Nat.mul_le_mul (by omega) hper
    have h1 := hbP.2 env
    have h2 := hiP.2 env
    have ha1 := PolyBound.le_eval_add TbP TiP env.length
    have ha2 := PolyBound.le_eval_add (TbP.add TiP) (PolyBound.linear.mul perIt) env.length
    have ha3 := PolyBound.le_eval_add ((TbP.add TiP).add (PolyBound.linear.mul perIt))
      (PolyBound.const 10) env.length
    simp only [PolyBound.eval_const] at ha3
    change (runIter (runProg (chProductStep p V) emptyOracle) env
      (runProg bP emptyOracle env).val.length initAcc).steps ≤ totalIter.eval env.length
    have hinitS : initAcc.steps =
        (runProg bP emptyOracle env).steps + (runProg iP emptyOracle env).steps + 1 := rfl
    rw [hinitS] at hres
    dsimp only [totalIter]
    omega
  obtain ⟨Titer, hiter⟩ := hiterPoly
  obtain ⟨Tlp, hlp⟩ := polyTimeProg_comp hiter henv
  obtain ⟨TrOk, hrOk⟩ := polyTimeProg_fst hlp
  obtain ⟨TrS1, hrS1⟩ := polyTimeProg_snd hlp
  obtain ⟨TrRm, hrRm⟩ := polyTimeProg_snd hrS1
  obtain ⟨Tzr, hzr⟩ := polyTimeProg_zeros hrRm
  obtain ⟨Ttok, htok⟩ := polyTimeProg_eqWord hrRm hzr
  obtain ⟨Tand, hand⟩ := polyTimeProg_andB hrOk htok
  obtain ⟨Tcf, hcf⟩ := polyTimeProg_const [false]
  exact polyTimeProg_ite hip hand hcf

/-- Recursive tail specification of the `k`-fold Cai–Hemachandra Lucas-indicator product:
verifies `d` consecutive factors starting at exponent `j` (`p ^ j, p ^ (j + 1), …, p ^ (j + d - 1)`)
and requires the remaining padding tail to be all `false`. -/
def chProductTailPred (p : Nat) (V : OracleProg) (x uQ : Word) :
    Nat → Nat → Word → Bool
  | _, 0, rem => rem == List.replicate rem.length false
  | j, d + 1, rem =>
      let s := p + (p - 1) * (p ^ j * uQ.length)
      wordToBool (runProg (chFactorCheckProg p V) emptyOracle
        (pairWord x (pairWord uQ (pairWord (List.replicate (p ^ j) true) (rem.take s))))).val &&
      chProductTailPred p V x uQ (j + 1) d (rem.drop s)

/-- Helper: flattening `p` copies of `List.replicate m true` yields `List.replicate (p * m) true`. -/
private theorem flatten_replicate_replicate (p m : Nat) :
    (List.replicate p (List.replicate m true)).flatten = List.replicate (p * m) true := by
  induction p with
  | zero => simp
  | succ p ih =>
      rw [List.replicate_succ, List.flatten_cons, ih, ← List.replicate_add,
        Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Helper loop invariant: executing `steps` iterations of `chProductStep p V` from stage `j`
with `j + steps ≥ k := Nat.log p B + 1` computes `ok && chProductTailPred p V x uQ j (k - j) rem`. -/
private theorem runIter_chProductStep {p : Nat} (hp : 2 ≤ p) (V : OracleProg)
    (x uQ uB w : Word) (hB : 1 ≤ uB.length) :
    ∀ (steps j : Nat) (ok : Bool) (rem : Word),
      Nat.log p uB.length + 1 ≤ j + steps →
      (wordToBool (fstWord (runIter (runProg (chProductStep p V) emptyOracle)
          (pairWord x (pairWord uQ (pairWord uB w))) steps
          ⟨pairWord [ok] (pairWord (List.replicate (p ^ j) true) rem), 1, []⟩).val) &&
        (sndWord (sndWord (runIter (runProg (chProductStep p V) emptyOracle)
            (pairWord x (pairWord uQ (pairWord uB w))) steps
            ⟨pairWord [ok] (pairWord (List.replicate (p ^ j) true) rem), 1, []⟩).val) ==
          List.replicate (sndWord (sndWord (runIter (runProg (chProductStep p V) emptyOracle)
            (pairWord x (pairWord uQ (pairWord uB w))) steps
            ⟨pairWord [ok] (pairWord (List.replicate (p ^ j) true) rem), 1, []⟩).val)).length
            false)) =
      (ok && chProductTailPred p V x uQ j (Nat.log p uB.length + 1 - j) rem) := by
  intro steps
  induction steps with
  | zero =>
      intro j ok rem hkj
      have hsub : Nat.log p uB.length + 1 - j = 0 := by omega
      simp [runIter, fstWord_pairWord, sndWord_pairWord, hsub, chProductTailPred]
  | succ steps ih =>
      intro j ok rem hkj
      let env := pairWord x (pairWord uQ (pairWord uB w))
      let acc : ProgResult :=
        ⟨pairWord [ok] (pairWord (List.replicate (p ^ j) true) rem), 1, []⟩
      have hstepVal :
          (runProg (chProductStep p V) emptyOracle (pairWord env acc.val)).val =
          if ok && decide (p ^ j ≤ uB.length) then
            let s := p + (p - 1) * (p ^ j * uQ.length)
            let facOk := wordToBool (runProg (chFactorCheckProg p V) emptyOracle
              (pairWord x (pairWord uQ (pairWord (List.replicate (p ^ j) true) (rem.take s))))).val
            pairWord [facOk] (pairWord (List.replicate (p ^ (j + 1)) true) (rem.drop s))
          else
            pairWord [ok] (pairWord (List.replicate (p ^ j) true) rem) := by
        simp only [chProductStep, acc, env, runProg, fstWord_pairWord, sndWord_pairWord,
          wordToBool_singleton, List.length_replicate, runProg_unaryMulProg_val,
          runProg_repeatAppendProg_val, List.length_append]
        split_ifs
        · simp only [flatten_replicate_replicate, Nat.pow_succ, Nat.mul_comm p (p ^ j),
            List.length_replicate]
          have hchkSing : ∀ z : Word,
              (runProg (chFactorCheckProg p V) emptyOracle z).val =
              [wordToBool (runProg (chFactorCheckProg p V) emptyOracle z).val] := by
            intro z; simp [chFactorCheckProg, runProg]
          rw [hchkSing, wordToBool_singleton]
        · rfl
      dsimp only [runIter]
      cases ok
      · simp only [Bool.false_and]
        have hvalEq : (runProg (chProductStep p V) emptyOracle (pairWord env acc.val)).val =
            pairWord [false] (pairWord (List.replicate (p ^ j) true) rem) := by
          simpa using hstepVal
        have hcongr := runIter_val_congr_acc (runProg (chProductStep p V) emptyOracle) env steps
          ⟨(runProg (chProductStep p V) emptyOracle (pairWord env acc.val)).val,
            1 + (runProg (chProductStep p V) emptyOracle (pairWord env acc.val)).steps +
              2 * env.length + acc.val.length + 3,
            [] ++ (runProg (chProductStep p V) emptyOracle (pairWord env acc.val)).queries⟩
          ⟨pairWord [false] (pairWord (List.replicate (p ^ j) true) rem), 1, []⟩ hvalEq
        dsimp only [env, acc] at hcongr
        rw [hcongr]
        by_cases hle : Nat.log p uB.length + 1 ≤ j + steps
        · simpa using ih j false rem hle
        · have hstay : ∀ (t : Nat) (r : Word),
              wordToBool (fstWord (runIter (runProg (chProductStep p V) emptyOracle) env t
                ⟨pairWord [false] (pairWord (List.replicate (p ^ j) true) r), 1, []⟩).val) = false := by
            intro t
            induction t with
            | zero => intro r; simp [runIter, fstWord_pairWord]
            | succ t iht =>
                intro r
                let cur := pairWord [false] (pairWord (List.replicate (p ^ j) true) r)
                have hst : (runProg (chProductStep p V) emptyOracle (pairWord env cur)).val = cur := by
                  simp [chProductStep, cur, runProg, fstWord_pairWord, sndWord_pairWord]
                dsimp only [runIter]
                have hc := runIter_val_congr_acc (runProg (chProductStep p V) emptyOracle) env t
                  ⟨(runProg (chProductStep p V) emptyOracle (pairWord env cur)).val,
                    1 + (runProg (chProductStep p V) emptyOracle (pairWord env cur)).steps +
                      2 * env.length + cur.length + 3,
                    [] ++ (runProg (chProductStep p V) emptyOracle (pairWord env cur)).queries⟩
                  ⟨cur, 1, []⟩ hst
                dsimp only [cur] at hc
                rw [hc]
                exact iht r
          rw [hstay steps rem]
          rfl
      · simp only [Bool.true_and]
        by_cases hjk : j < Nat.log p uB.length + 1
        · have hple : p ^ j ≤ uB.length :=
            Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp hjk))
              (Nat.pow_log_le_self p (by omega))
          let s := p + (p - 1) * (p ^ j * uQ.length)
          let facOk := wordToBool (runProg (chFactorCheckProg p V) emptyOracle
            (pairWord x (pairWord uQ (pairWord (List.replicate (p ^ j) true) (rem.take s))))).val
          have hvalEq : (runProg (chProductStep p V) emptyOracle (pairWord env acc.val)).val =
              pairWord [facOk] (pairWord (List.replicate (p ^ (j + 1)) true) (rem.drop s)) := by
            simpa [hple, s, facOk] using hstepVal
          have hcongr := runIter_val_congr_acc (runProg (chProductStep p V) emptyOracle) env steps
            ⟨(runProg (chProductStep p V) emptyOracle (pairWord env acc.val)).val,
              1 + (runProg (chProductStep p V) emptyOracle (pairWord env acc.val)).steps +
                2 * env.length + acc.val.length + 3,
              [] ++ (runProg (chProductStep p V) emptyOracle (pairWord env acc.val)).queries⟩
            ⟨pairWord [facOk] (pairWord (List.replicate (p ^ (j + 1)) true) (rem.drop s)), 1, []⟩
            hvalEq
          dsimp only [env, acc] at hcongr
          rw [hcongr]
          have hrec := ih (j + 1) facOk (rem.drop s) (by omega)
          rw [hrec]
          have hsub : Nat.log p uB.length + 1 - j = (Nat.log p uB.length + 1 - (j + 1)) + 1 := by omega
          rw [hsub]
          rfl
        · have hpgt : uB.length < p ^ j :=
            lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by omega) uB.length)
              (Nat.pow_le_pow_right (by omega) (by omega))
          have hnotle : ¬(p ^ j ≤ uB.length) := Nat.not_le_of_gt hpgt
          have hvalEq : (runProg (chProductStep p V) emptyOracle (pairWord env acc.val)).val =
              pairWord [true] (pairWord (List.replicate (p ^ j) true) rem) := by
            simpa [hnotle] using hstepVal
          have hcongr := runIter_val_congr_acc (runProg (chProductStep p V) emptyOracle) env steps
            ⟨(runProg (chProductStep p V) emptyOracle (pairWord env acc.val)).val,
              1 + (runProg (chProductStep p V) emptyOracle (pairWord env acc.val)).steps +
                2 * env.length + acc.val.length + 3,
              [] ++ (runProg (chProductStep p V) emptyOracle (pairWord env acc.val)).queries⟩
            ⟨pairWord [true] (pairWord (List.replicate (p ^ j) true) rem), 1, []⟩ hvalEq
          dsimp only [env, acc] at hcongr
          rw [hcongr]
          have hrec := ih j true rem (by omega)
          simpa using hrec

/-- Total bit-length of `d` consecutive Cai–Hemachandra factor slices starting at exponent `j`. -/
def chTailLen (p qn j : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => (p + (p - 1) * (p ^ j * qn)) + chTailLen p qn (j + 1) d

/-- `chTailLen p qn 0 k` equals `chPrefixLen p qn k`. -/
theorem chTailLen_zero_eq_prefixLen (p qn k : Nat) :
    chTailLen p qn 0 k = chPrefixLen p qn k := by
  have hgen : ∀ (j d : Nat), chTailLen p qn j d =
      ∑ i ∈ Finset.range d, (p + (p - 1) * (p ^ (j + i) * qn)) := by
    intro j d
    induction d generalizing j with
    | zero => simp [chTailLen]
    | succ d ih =>
        rw [chTailLen, ih (j + 1), Finset.sum_range_succ']
        simp only [Nat.add_zero]
        rw [Nat.add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        have : j + 1 + i = j + (i + 1) := by omega
        rw [this]
  have hpre : chPrefixLen p qn k = ∑ i ∈ Finset.range k, (p + (p - 1) * (p ^ i * qn)) := by
    induction k with
    | zero => simp [chPrefixLen]
    | succ k ih => rw [chPrefixLen, ih, Finset.sum_range_succ]
  rw [hgen 0 k, hpre]
  apply Finset.sum_congr rfl
  intro i _
  simp

/-- Exact witness count of `chProductTailPred` on `(chTailLen p (q.eval |x|) j d + pad)`-bit words
equals `∏ i ∈ Finset.range d, chFactorNat p (j + i) (witnessCount V q x)`. -/
theorem card_filter_chProductTailPred {p : Nat} (hp : 1 ≤ p) (V : OracleProg) (q : PolyBound)
    (x uQ : Word) (huQ : uQ.length = q.eval x.length) (pad : Nat) :
    ∀ (j d : Nat),
      ((fixedLenWords (chTailLen p (q.eval x.length) j d + pad)).filter
        (fun rem => chProductTailPred p V x uQ j d rem)).card =
      ∏ i ∈ Finset.range d, chFactorNat p (j + i) (witnessCount V q x) := by
  intro j d
  induction d generalizing j with
  | zero =>
      simp only [chTailLen, Nat.zero_add, Finset.range_zero, Finset.prod_empty]
      have hfilt : (fixedLenWords pad).filter (fun rem => chProductTailPred p V x uQ j 0 rem) =
          (fixedLenWords pad).filter (fun rem => rem == List.replicate pad false) := by
        refine Finset.filter_congr fun rem hrem => ?_
        rw [chProductTailPred, mem_fixedLenWords.mp hrem]
      rw [hfilt, card_filter_allZeros]
  | succ d ih =>
      rw [chTailLen, Nat.add_assoc]
      have hfilt :
          (fixedLenWords ((p + (p - 1) * (p ^ j * q.eval x.length)) +
              (chTailLen p (q.eval x.length) (j + 1) d + pad))).filter
            (fun rem => chProductTailPred p V x uQ j (d + 1) rem) =
          (fixedLenWords ((p + (p - 1) * (p ^ j * q.eval x.length)) +
              (chTailLen p (q.eval x.length) (j + 1) d + pad))).filter
            (fun rem =>
              wordToBool (runProg (chFactorCheckProg p V) emptyOracle
                (pairWord x (pairWord uQ (pairWord (List.replicate (p ^ j) true)
                  (rem.take (p + (p - 1) * (p ^ j * q.eval x.length))))))).val &&
              chProductTailPred p V x uQ (j + 1) d
                (rem.drop (p + (p - 1) * (p ^ j * q.eval x.length)))) := by
        refine Finset.filter_congr fun rem _ => ?_
        simp only [chProductTailPred, huQ]
      rw [hfilt,
        card_filter_fixedLenWords_mul
          (p + (p - 1) * (p ^ j * q.eval x.length))
          (chTailLen p (q.eval x.length) (j + 1) d + pad)
          (fun slice => wordToBool (runProg (chFactorCheckProg p V) emptyOracle
            (pairWord x (pairWord uQ (pairWord (List.replicate (p ^ j) true) slice)))).val)
          (fun rest => chProductTailPred p V x uQ (j + 1) d rest),
        card_filter_chFactorCheckProg hp V q x j uQ (List.replicate (p ^ j) true) huQ
          (by simp),
        ih (j + 1), Finset.prod_range_succ']
      rw [Nat.mul_comm]
      simp only [Nat.add_zero]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      have : j + 1 + i = j + (i + 1) := by omega
      rw [this]

/-- Exact witness count of `chProductVerifier p V q b` equals the `k`-fold Lucas-indicator
product `∏ j ∈ Finset.range k, chFactorNat p j (witnessCount V q x)` with
`k = Nat.log p ((b.add (PolyBound.const 1)).eval x.length) + 1`. -/
theorem witnessCount_chProductVerifier {p : Nat} (hp : 2 ≤ p) (V : OracleProg)
    (q b : PolyBound) (x : Word) :
    witnessCount (chProductVerifier p V q b) (chProductWitnessLen p q b) x =
    ∏ j ∈ Finset.range (Nat.log p ((b.add (PolyBound.const 1)).eval x.length) + 1),
      chFactorNat p j (witnessCount V q x) := by
  let b' := b.add (PolyBound.const 1)
  let B := b'.eval x.length
  let k := Nat.log p B + 1
  have hB : 1 ≤ B := by
    have := PolyBound.le_eval_add b (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at this
    dsimp only [B, b']
    omega
  have hkLeB : k ≤ B := by
    by_cases hB1 : B = 1
    · simp [k, hB1, Nat.log_one_right]
    · have hB2 : 2 ≤ B := by omega
      have hlt : B < p ^ B := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp B)
      have hlog : Nat.log p B < B := Nat.log_lt_of_lt_pow (by omega) hlt
      exact hlog
  have hlenLe : chTailLen p (q.eval x.length) 0 k ≤ (chProductWitnessLen p q b).eval x.length := by
    rw [chTailLen_zero_eq_prefixLen]
    exact chPrefixLen_le_witnessLen hp q b x.length
  let pad := (chProductWitnessLen p q b).eval x.length - chTailLen p (q.eval x.length) 0 k
  have htot : (chProductWitnessLen p q b).eval x.length = chTailLen p (q.eval x.length) 0 k + pad :=
    (Nat.add_sub_of_le hlenLe).symm
  simp only [witnessCount, witnessCountRel]
  rw [htot]
  let uQ := List.replicate (q.eval x.length) true
  let uB := List.replicate B true
  have hfilt :
      (fixedLenWords (chTailLen p (q.eval x.length) 0 k + pad)).filter
        (fun w => acceptsRel (chProductVerifier p V q b) emptyOracle x w) =
      (fixedLenWords (chTailLen p (q.eval x.length) 0 k + pad)).filter
        (fun w => chProductTailPred p V x uQ 0 k w) := by
    refine Finset.filter_congr fun w _ => ?_
    simp only [acceptsRel, chProductVerifier, runProg, isPairWord_pairWord, wordToBool_singleton,
      ↓reduceIte, fstWord_pairWord, sndWord_pairWord, runProg_polyUnaryProg_val]
    have huBLen : uB.length = B := List.length_replicate
    let env := pairWord x (pairWord uQ (pairWord uB w))
    let initAcc : ProgResult := ⟨pairWord [true] (pairWord [true] w), 1, []⟩
    have hinv := runIter_chProductStep hp V x uQ uB w (by omega) B 0 true w
      (by simp [huBLen]; exact hkLeB)
    simp only [Nat.pow_zero, Nat.sub_zero, Bool.true_and] at hinv
    have h1rep : List.replicate 1 true = [true] := rfl
    rw [h1rep] at hinv
    have hlenEq : (List.replicate B true).length = B := List.length_replicate
    have hcongr : ∀ (s : Nat) (qs : List Word),
        (runIter (runProg (chProductStep p V) emptyOracle) env B
          ⟨pairWord [true] (pairWord [true] w), s, qs⟩).val =
        (runIter (runProg (chProductStep p V) emptyOracle) env B initAcc).val :=
      fun _ _ => runIter_val_congr_acc _ env B _ initAcc rfl
    rw [huBLen] at hinv
    dsimp only [env, initAcc, uQ, uB, B, b', k] at hcongr hinv ⊢
    rw [List.length_replicate, hcongr, hinv]
  rw [hfilt, card_filter_chProductTailPred (by omega) V q x uQ (by simp [uQ]) pad 0 k]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Nat.zero_add]
  rfl

/-- The full Cai–Hemachandra Lucas-indicator function
`x ↦ chIndicatorNat p (Nat.log p ((b.add (PolyBound.const 1)).eval |x|) + 1) (witnessCount V q x)`
is in `#P`. -/
theorem chIndicator_witnessCount_inSharpP {p : Nat} (hp : 2 ≤ p) {V : OracleProg} {TV : PolyBound}
    (hV : PolyTimeProg V TV) (q b : PolyBound) :
    InSharpP (fun x =>
      chIndicatorNat p (Nat.log p ((b.add (PolyBound.const 1)).eval x.length) + 1)
        (witnessCount V q x)) := by
  obtain ⟨Tp, hVp⟩ := polyTimeProg_chProductVerifier p hV q b
  have hprod : InSharpP (fun x =>
      ∏ j ∈ Finset.range (Nat.log p ((b.add (PolyBound.const 1)).eval x.length) + 1),
        chFactorNat p j (witnessCount V q x)) :=
    ⟨chProductVerifier p V q b, Tp, chProductWitnessLen p q b, hVp,
      fun x => (witnessCount_chProductVerifier hp V q b x).symm⟩
  exact sharpP_add (sharpP_const 1) (sharpP_mul (sharpP_const (p - 1)) hprod)

/-- **Cai–Hemachandra Flagship Theorem 1 (General Prime Modulus, `ch90_fewP_subset_modP`):**
For EVERY prime `p`, `FewP ⊆ Mod_p P`. -/
theorem ch90_fewP_subset_modP {p : Nat} (hp : Nat.Prime p) {L : Lang} (hL : InFewP L) :
    InModP p L := by
  obtain ⟨V, T, q, b, hV, hbound, hacc⟩ := hL
  refine ⟨fun x =>
      chIndicatorNat p (Nat.log p ((b.add (PolyBound.const 1)).eval x.length) + 1)
        (witnessCount V q x),
    chIndicator_witnessCount_inSharpP hp.two_le hV q b, fun x => ?_⟩
  let b' := b.add (PolyBound.const 1)
  let k := Nat.log p (b'.eval x.length) + 1
  have hlt : witnessCount V q x < p ^ k := by
    have h1 : b.eval x.length + 1 ≤ b'.eval x.length := by
      have := PolyBound.le_eval_add b (PolyBound.const 1) x.length
      simpa [PolyBound.eval_const] using this
    have h2 : b'.eval x.length < p ^ k := Nat.lt_pow_succ_log_self hp.one_lt (b'.eval x.length)
    have h3 := hbound x
    omega
  have hind := ch90_lucas_indicator_exact hp k
  rw [hacc x]
  dsimp only
  change 1 ≤ witnessCount V q x ↔ chIndicatorNat p k (witnessCount V q x) % p ≠ 0
  by_cases h0 : witnessCount V q x = 0
  · rw [h0, hind.1.1]
    simp
  · have hpos : 1 ≤ witnessCount V q x := by omega
    have h1 : chIndicatorNat p k (witnessCount V q x) % p = 1 := (hind.2 _ hpos hlt).1
    rw [h1]
    simp [hpos]

/-- **Cai–Hemachandra Flagship Theorem 1 (`ch90_fewP_subset_parityP`):**
`FewP ⊆ ⊕P`. -/
theorem ch90_fewP_subset_parityP {L : Lang} (hL : InFewP L) : InParityP L :=
  ch90_fewP_subset_modP Nat.prime_two hL

/-- Corollary: `UP ⊆ Mod_p P` for every prime `p`. -/
theorem ch90_up_subset_modP {p : Nat} (hp : Nat.Prime p) {L : Lang} (hL : InUP L) :
    InModP p L :=
  ch90_fewP_subset_modP hp (inUP_subset_inFewP hL)

/-- Corollary: `UP ⊆ ⊕P`. -/
theorem ch90_up_subset_parityP {L : Lang} (hL : InUP L) : InParityP L :=
  ch90_fewP_subset_parityP (inUP_subset_inFewP hL)

/-! ## Section 3: Oracle Self-Closure (`Mod_p P^{Mod_p P} = Mod_p P`, `⊕P^{⊕P} = ⊕P`) -/

/-- Checks `c` consecutive `uQ.length`-bit accepting witnesses of `V` for input `y`.
Input format: `pairWord y (pairWord uQ w)`. -/
def checkPowWitnessProg (V : OracleProg) : Nat → OracleProg
  | 0 => .const [true]
  | c + 1 =>
      let y := OracleProg.fst .id
      let uQ := OracleProg.fst (.snd .id)
      let w := OracleProg.snd (.snd .id)
      .andB (.comp V (.pair y (.take uQ w)))
        (.comp (checkPowWitnessProg V c) (.pair y (.pair uQ (.drop uQ w))))

/-- `checkPowWitnessProg V c` is oracle-free whenever `V` is oracle-free. -/
theorem checkPowWitnessProg_isOracleFree {V : OracleProg} (hV : V.isOracleFree = true) (c : Nat) :
    (checkPowWitnessProg V c).isOracleFree = true := by
  induction c with
  | zero => rfl
  | succ c ih => simp [checkPowWitnessProg, OracleProg.isOracleFree, hV, ih]

/-- `checkPowWitnessProg V c` runs in polynomial time whenever `V` does. -/
theorem polyTimeProg_checkPowWitnessProg {V : OracleProg} {TV : PolyBound}
    (hV : PolyTimeProg V TV) (c : Nat) :
    ∃ T, PolyTimeProg (checkPowWitnessProg V c) T := by
  induction c with
  | zero => exact polyTimeProg_const [true]
  | succ c ih =>
      obtain ⟨Trec, hrec⟩ := ih
      obtain ⟨Tid, hid⟩ := polyTimeProg_id
      obtain ⟨Ty, hy⟩ := polyTimeProg_fst hid
      obtain ⟨Ts1, hs1⟩ := polyTimeProg_snd hid
      obtain ⟨TuQ, huQ⟩ := polyTimeProg_fst hs1
      obtain ⟨Tw, hw⟩ := polyTimeProg_snd hs1
      obtain ⟨Ttk, htk⟩ := polyTimeProg_take huQ hw
      obtain ⟨Tdr, hdr⟩ := polyTimeProg_drop huQ hw
      obtain ⟨Tp1, hp1⟩ := polyTimeProg_pair hy htk
      obtain ⟨Tv1, hv1⟩ := polyTimeProg_comp hV hp1
      obtain ⟨Tq1, hq1⟩ := polyTimeProg_pair huQ hdr
      obtain ⟨Tq2, hq2⟩ := polyTimeProg_pair hy hq1
      obtain ⟨Tv2, hv2⟩ := polyTimeProg_comp hrec hq2
      exact polyTimeProg_andB hv1 hv2

/-- Exact witness count of `checkPowWitnessProg V c` on `(c * q.eval |y|)`-bit words equals
`(witnessCount V q y) ^ c`. -/
theorem card_filter_checkPowWitnessProg (V : OracleProg) (q : PolyBound) (y uQ : Word)
    (huQ : uQ.length = q.eval y.length) :
    ∀ c : Nat,
      ((fixedLenWords (c * q.eval y.length)).filter (fun w =>
        wordToBool (runProg (checkPowWitnessProg V c) emptyOracle
          (pairWord y (pairWord uQ w))).val)).card =
      (witnessCount V q y) ^ c := by
  intro c; induction c with
  | zero => simp [checkPowWitnessProg, runProg, fixedLenWords]
  | succ c ih =>
      have hlen : (c + 1) * q.eval y.length = q.eval y.length + c * q.eval y.length := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hlen]
      have hfilt :
          (fixedLenWords (q.eval y.length + c * q.eval y.length)).filter (fun w =>
            wordToBool (runProg (checkPowWitnessProg V (c + 1)) emptyOracle
              (pairWord y (pairWord uQ w))).val) =
          (fixedLenWords (q.eval y.length + c * q.eval y.length)).filter (fun w =>
            accepts V y (w.take (q.eval y.length)) &&
            wordToBool (runProg (checkPowWitnessProg V c) emptyOracle
              (pairWord y (pairWord uQ (w.drop (q.eval y.length))))).val) := by
        refine Finset.filter_congr fun w _ => ?_
        simp [checkPowWitnessProg, runProg, fstWord_pairWord, sndWord_pairWord, huQ, accepts, acceptsRel]
      rw [hfilt,
        card_filter_fixedLenWords_mul (q.eval y.length) (c * q.eval y.length)
          (fun u => accepts V y u)
          (fun v => wordToBool (runProg (checkPowWitnessProg V c) emptyOracle
            (pairWord y (pairWord uQ v))).val),
        ih, Nat.pow_succ, Nat.mul_comm]
      rfl

/-- Single oracle-query slot verifier for `Mod_p P` self-closure.
Input: `pairWord b (pairWord y (pairWord uM slice))` where `slice` has length `p + (p - 1) * |uM|`.
For `b = [true]`, accepts `N_A(y)^(p - 1)` slices; for `b = [false]`, accepts
`1 + (p - 1) * N_A(y)^(p - 1)` slices. -/
def modPSlotCheckProg (p : Nat) (V_A : OracleProg) (q_A : PolyBound) : OracleProg :=
  let b := OracleProg.fst .id
  let y := OracleProg.fst (.snd .id)
  let uM := OracleProg.fst (.snd (.snd .id))
  let slice := OracleProg.snd (.snd (.snd .id))
  let uQA := OracleProg.comp (polyUnaryProg q_A) y
  let uWitLen := repeatAppendProg uQA (p - 1)
  let uSelLen := OracleProg.const (List.replicate (p - 1) true)
  let uBodyLen := OracleProg.append uSelLen (repeatAppendProg uM (p - 1))
  let tag := OracleProg.head slice
  let body := OracleProg.tail slice
  let lenOk := OracleProg.eqWord (.lenUnary body) (.lenUnary uBodyLen)
  let sel := OracleProg.take uSelLen body
  let rest := OracleProg.drop uSelLen body
  let wits := OracleProg.take uWitLen rest
  let pad := OracleProg.drop uWitLen rest
  let padOk := OracleProg.eqWord pad (.zeros pad)
  let witOk := OracleProg.andB (.lenLe uWitLen rest)
    (.andB (.comp (checkPowWitnessProg V_A (p - 1)) (.pair y (.pair uQA wits))) padOk)
  let selZero := OracleProg.eqWord sel (.zeros sel)
  let selLt := OracleProg.comp (checkUnaryLtProg (p - 1) (p - 1)) sel
  let bodyZero := OracleProg.eqWord body (.zeros body)
  let trueBranch := OracleProg.andB (.notB tag) (.andB selZero witOk)
  let falseBranch := OracleProg.ite tag (.andB selLt witOk) bodyZero
  .andB lenOk (.ite b trueBranch falseBranch)

/-- `modPSlotCheckProg p V_A q_A` is oracle-free whenever `V_A` is oracle-free. -/
theorem modPSlotCheckProg_isOracleFree {p : Nat} {V_A : OracleProg} (hV : V_A.isOracleFree = true)
    (q_A : PolyBound) : (modPSlotCheckProg p V_A q_A).isOracleFree = true := by
  have h1 : (repeatAppendProg (OracleProg.comp (polyUnaryProg q_A) (OracleProg.fst (.snd .id)))
      (p - 1)).isOracleFree = true :=
    repeatAppendProg_isOracleFree (by simp [OracleProg.isOracleFree, polyUnaryProg_isOracleFree]) _
  have h2 : (repeatAppendProg (OracleProg.fst (.snd (.snd .id))) (p - 1)).isOracleFree = true :=
    repeatAppendProg_isOracleFree rfl _
  simp [modPSlotCheckProg, OracleProg.isOracleFree, h1, h2, polyUnaryProg_isOracleFree,
    checkPowWitnessProg_isOracleFree hV, checkUnaryLtProg_isOracleFree]

/-- `modPSlotCheckProg p V_A q_A` runs in polynomial time whenever `V_A` does. -/
theorem polyTimeProg_modPSlotCheckProg (p : Nat) {V_A : OracleProg} {TV : PolyBound}
    (hV : PolyTimeProg V_A TV) (q_A : PolyBound) :
    ∃ T, PolyTimeProg (modPSlotCheckProg p V_A q_A) T := by
  obtain ⟨Tid, hid⟩ := polyTimeProg_id
  obtain ⟨Tb, hb⟩ := polyTimeProg_fst hid
  obtain ⟨Ts1, hs1⟩ := polyTimeProg_snd hid
  obtain ⟨Ty, hy⟩ := polyTimeProg_fst hs1
  obtain ⟨Ts2, hs2⟩ := polyTimeProg_snd hs1
  obtain ⟨TuM, huM⟩ := polyTimeProg_fst hs2
  obtain ⟨Tsl, hsl⟩ := polyTimeProg_snd hs2
  obtain ⟨TqA, hqA⟩ := polyTimeProg_polyUnaryProg q_A
  obtain ⟨TuQA, huQA⟩ := polyTimeProg_comp hqA hy
  obtain ⟨TuWL, huWL⟩ := polyTimeProg_repeatAppendProg huQA (p - 1)
  obtain ⟨TuSL, huSL⟩ := polyTimeProg_const (List.replicate (p - 1) true)
  obtain ⟨TuMR, huMR⟩ := polyTimeProg_repeatAppendProg huM (p - 1)
  obtain ⟨TuBL, huBL⟩ := polyTimeProg_append huSL huMR
  obtain ⟨Ttg, htg⟩ := polyTimeProg_head hsl
  obtain ⟨Tbd, hbd⟩ := polyTimeProg_tail hsl
  obtain ⟨Tlb1, hlb1⟩ := polyTimeProg_lenUnary hbd
  obtain ⟨Tlb2, hlb2⟩ := polyTimeProg_lenUnary huBL
  obtain ⟨Tlok, hlok⟩ := polyTimeProg_eqWord hlb1 hlb2
  obtain ⟨Tsel, hsel⟩ := polyTimeProg_take huSL hbd
  obtain ⟨Trst, hrst⟩ := polyTimeProg_drop huSL hbd
  obtain ⟨Twts, hwts⟩ := polyTimeProg_take huWL hrst
  obtain ⟨Tpad, hpad⟩ := polyTimeProg_drop huWL hrst
  obtain ⟨Tzpad, hzpad⟩ := polyTimeProg_zeros hpad
  obtain ⟨Tpok, hpok⟩ := polyTimeProg_eqWord hpad hzpad
  obtain ⟨Tlle, hlle⟩ := polyTimeProg_lenLe huWL hrst
  obtain ⟨Tcp, hcp⟩ := polyTimeProg_checkPowWitnessProg hV (p - 1)
  obtain ⟨Tp1, hp1⟩ := polyTimeProg_pair huQA hwts
  obtain ⟨Tp2, hp2⟩ := polyTimeProg_pair hy hp1
  obtain ⟨Tcw, hcw⟩ := polyTimeProg_comp hcp hp2
  obtain ⟨Ta1, ha1⟩ := polyTimeProg_andB hcw hpok
  obtain ⟨Twok, hwok⟩ := polyTimeProg_andB hlle ha1
  obtain ⟨Tzsel, hzsel⟩ := polyTimeProg_zeros hsel
  obtain ⟨Tsz, hsz⟩ := polyTimeProg_eqWord hsel hzsel
  obtain ⟨Tcu, hcu⟩ := polyTimeProg_checkUnaryLtProg (p - 1) (p - 1)
  obtain ⟨Tslt, hslt⟩ := polyTimeProg_comp hcu hsel
  obtain ⟨Tzbd, hzbd⟩ := polyTimeProg_zeros hbd
  obtain ⟨Tbz, hbz⟩ := polyTimeProg_eqWord hbd hzbd
  obtain ⟨Tnt, hnt⟩ := polyTimeProg_notB htg
  obtain ⟨Ttb1, htb1⟩ := polyTimeProg_andB hsz hwok
  obtain ⟨Ttb, htb⟩ := polyTimeProg_andB hnt htb1
  obtain ⟨Tfb1, hfb1⟩ := polyTimeProg_andB hslt hwok
  obtain ⟨Tfb, hfb⟩ := polyTimeProg_ite htg hfb1 hbz
  obtain ⟨Tite, hite⟩ := polyTimeProg_ite hb htb hfb
  exact polyTimeProg_andB hlok hite

/-- Exact mathematical slot multiplicity `C_p(y, b)` for query `y` with guessed answer `b`. -/
def modPSlotCount (p : Nat) (V_A : OracleProg) (q_A : PolyBound) (y : Word) (b : Bool) : Nat :=
  if b then (witnessCount V_A q_A y) ^ (p - 1)
  else 1 + (p - 1) * (witnessCount V_A q_A y) ^ (p - 1)

/-- For prime `p` and `A` recognized by `(V_A, q_A)` modulo `p`, `modPSlotCount` equals `1 (mod p)`
iff `A y = b`, and `0 (mod p)` otherwise. -/
theorem modPSlotCount_mod_prime {p : Nat} (hp : Nat.Prime p) {V_A : OracleProg} {q_A : PolyBound}
    {A : Lang} (hA : ∀ y, A y = true ↔ witnessCount V_A q_A y % p ≠ 0) (y : Word) (b : Bool) :
    modPSlotCount p V_A q_A y b % p = if A y == b then 1 else 0 := by
  have hp1 : 1 ≤ p := hp.one_le
  have hsubPos : 0 < p - 1 := by have := hp.two_le; omega
  have hpow : (witnessCount V_A q_A y) ^ (p - 1) % p = if A y then 1 else 0 := by
    cases hAy : A y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : witnessCount V_A q_A y % p = 0 := by
        by_contra hne; exact Bool.noConfusion (hAy.symm.trans ((hA y).mpr hne))
      rw [Nat.pow_mod, h0, Nat.zero_pow hsubPos, Nat.zero_mod]
    · simp only [↓reduceIte]
      exact nat_fermat_mod_prime hp ((hA y).mp hAy)
  cases b
  · simp only [modPSlotCount, Bool.false_eq_true, ↓reduceIte]
    cases hAy : A y
    · simp only [hAy, Bool.false_eq_true, ↓reduceIte] at hpow
      rw [Nat.add_mod, Nat.mul_mod, hpow, Nat.mul_zero, Nat.zero_mod, Nat.add_zero,
        Nat.mod_mod, Nat.mod_eq_of_lt hp.one_lt]
      simp
    · simp only [hAy, ↓reduceIte] at hpow
      rw [Nat.add_mod, Nat.mul_mod, hpow, Nat.mul_one, Nat.mod_mod, ← Nat.add_mod,
        Nat.add_comm, Nat.sub_add_cancel hp1, Nat.mod_self]
      simp
  · simp only [modPSlotCount, ↓reduceIte]
    cases hAy : A y <;> simp [hAy, hpow]

/-- Exact witness count of `modPSlotCheckProg` on `p + (p - 1) * M`-bit slices equals
`modPSlotCount p V_A q_A y b` whenever `q_A.eval |y| ≤ M`. -/
theorem card_filter_modPSlotCheckProg {p : Nat} (hp : 1 ≤ p) (V_A : OracleProg) (q_A : PolyBound)
    (y uM : Word) (b : Bool) (hM : q_A.eval y.length ≤ uM.length) :
    ((fixedLenWords (p + (p - 1) * uM.length)).filter (fun slice =>
      wordToBool (runProg (modPSlotCheckProg p V_A q_A) emptyOracle
        (pairWord [b] (pairWord y (pairWord uM slice)))).val)).card =
    modPSlotCount p V_A q_A y b := by
  let bodyLen := (p - 1) + (p - 1) * uM.length
  have htot : p + (p - 1) * uM.length = bodyLen + 1 := by omega
  rw [htot]
  let uQA := List.replicate (q_A.eval y.length) true
  let witLen := (p - 1) * q_A.eval y.length
  have hwitLe : witLen ≤ (p - 1) * uM.length := Nat.mul_le_mul_left (p - 1) hM
  let padLen := (p - 1) * uM.length - witLen
  have hrestSplit : (p - 1) * uM.length = witLen + padLen := (Nat.add_sub_of_le hwitLe).symm
  let witPred : Word → Bool := fun r =>
    wordToBool (runProg (checkPowWitnessProg V_A (p - 1)) emptyOracle
      (pairWord y (pairWord uQA (r.take witLen)))).val &&
    (r.drop witLen == List.replicate padLen false)
  have hwitCard : ((fixedLenWords ((p - 1) * uM.length)).filter (fun r => witPred r = true)).card =
      (witnessCount V_A q_A y) ^ (p - 1) := by
    rw [hrestSplit]
    have := card_filter_padZeros witLen padLen
      (fun u => wordToBool (runProg (checkPowWitnessProg V_A (p - 1)) emptyOracle
        (pairWord y (pairWord uQA u))).val)
    simpa [witPred] using this.trans
      (card_filter_checkPowWitnessProg V_A q_A y uQA (by simp [uQA]) (p - 1))
  cases b
  · have hfilt :
        (fixedLenWords (bodyLen + 1)).filter (fun slice =>
          wordToBool (runProg (modPSlotCheckProg p V_A q_A) emptyOracle
            (pairWord [false] (pairWord y (pairWord uM slice)))).val) =
        (fixedLenWords (bodyLen + 1)).filter (fun slice =>
          if slice.headD false then
            wordToBool (runProg (checkUnaryLtProg (p - 1) (p - 1)) emptyOracle
              (slice.tail.take (p - 1))).val && witPred (slice.tail.drop (p - 1))
          else
            slice.tail == List.replicate bodyLen false) := by
      refine Finset.filter_congr fun slice hsl => ?_
      have hlen : slice.length = bodyLen + 1 := mem_fixedLenWords.mp hsl
      have htlen : slice.tail.length = bodyLen := by
        cases slice with
        | nil => simp at hlen
        | cons _ _ => simp at hlen ⊢; omega
      have hrlen : (slice.tail.drop (p - 1)).length = (p - 1) * uM.length := by
        simp only [List.length_drop, htlen, bodyLen]; omega
      simp only [modPSlotCheckProg, runProg, fstWord_pairWord, sndWord_pairWord,
        wordToBool_singleton, Bool.false_eq_true, ↓reduceIte, runProg_polyUnaryProg_val,
        runProg_repeatAppendProg_length, List.length_append, List.length_replicate, htlen, hrlen]
      have hbd : (p - 1) + (p - 1) * uM.length = bodyLen := rfl
      rw [hbd]
      have heqL : (List.replicate bodyLen true == List.replicate bodyLen true) = true := by simp
      have hleW : decide ((p - 1) * q_A.eval y.length ≤ (p - 1) * uM.length) = true :=
        decide_eq_true hwitLe
      rw [heqL, Bool.true_and]
      cases slice.headD false
      · simp
      · simp only [↓reduceIte, wordToBool_singleton, hleW, Bool.true_and, List.length_drop, hrlen]
        rfl
    rw [hfilt,
      card_filter_fixedLenWords_cons bodyLen
        (fun u => u == List.replicate bodyLen false)
        (fun u => wordToBool (runProg (checkUnaryLtProg (p - 1) (p - 1)) emptyOracle
            (u.take (p - 1))).val && witPred (u.drop (p - 1))),
      card_filter_allZeros]
    dsimp only [bodyLen]
    rw [card_filter_fixedLenWords_mul (p - 1) ((p - 1) * uM.length)
        (fun u => wordToBool (runProg (checkUnaryLtProg (p - 1) (p - 1)) emptyOracle u).val)
        witPred,
      card_filter_checkUnaryLtProg (Nat.le_succ (p - 1)), hwitCard]
    rfl
  · have hfilt :
        (fixedLenWords (bodyLen + 1)).filter (fun slice =>
          wordToBool (runProg (modPSlotCheckProg p V_A q_A) emptyOracle
            (pairWord [true] (pairWord y (pairWord uM slice)))).val) =
        (fixedLenWords (bodyLen + 1)).filter (fun slice =>
          if slice.headD false then false
          else (slice.tail.take (p - 1) == List.replicate (p - 1) false) &&
            witPred (slice.tail.drop (p - 1))) := by
      refine Finset.filter_congr fun slice hsl => ?_
      have hlen : slice.length = bodyLen + 1 := mem_fixedLenWords.mp hsl
      have htlen : slice.tail.length = bodyLen := by
        cases slice with
        | nil => simp at hlen
        | cons _ _ => simp at hlen ⊢; omega
      have hrlen : (slice.tail.drop (p - 1)).length = (p - 1) * uM.length := by
        simp only [List.length_drop, htlen, bodyLen]; omega
      have htklen : (slice.tail.take (p - 1)).length = p - 1 := by
        simp only [List.length_take, htlen, bodyLen]; omega
      simp only [modPSlotCheckProg, runProg, fstWord_pairWord, sndWord_pairWord,
        wordToBool_singleton, ↓reduceIte, runProg_polyUnaryProg_val,
        runProg_repeatAppendProg_length, List.length_append, List.length_replicate, htlen, hrlen]
      have hbd : (p - 1) + (p - 1) * uM.length = bodyLen := rfl
      rw [hbd]
      have heqL : (List.replicate bodyLen true == List.replicate bodyLen true) = true := by simp
      have hleW : decide ((p - 1) * q_A.eval y.length ≤ (p - 1) * uM.length) = true :=
        decide_eq_true hwitLe
      rw [heqL, Bool.true_and]
      cases slice.headD false
      · simp only [Bool.not_false, Bool.true_and, htklen, hleW, List.length_drop, hrlen]; rfl
      · simp
    rw [hfilt,
      card_filter_fixedLenWords_cons bodyLen
        (fun u => (u.take (p - 1) == List.replicate (p - 1) false) && witPred (u.drop (p - 1)))
        (fun _ => false)]
    simp only [Bool.false_eq_true, Finset.filter_false, Finset.card_empty, Nat.add_zero]
    dsimp only [bodyLen]
    rw [card_filter_fixedLenWords_mul (p - 1) ((p - 1) * uM.length)
        (fun u => u == List.replicate (p - 1) false) witPred,
      card_filter_allZeros, Nat.one_mul, hwitCard]
    rfl

/-- Loop step checking one query-log entry `(a, y)` against one fixed-width slice of `rem`.
Outer input: `env = pairWord uM _`. Accumulator: `acc = pairWord ok (pairWord logW rem)`. -/
def modPLogCheckStep (p : Nat) (V_A : OracleProg) (q_A : PolyBound) : OracleProg :=
  let uM := OracleProg.fst (.fst .id)
  let acc := OracleProg.snd .id
  let ok := OracleProg.fst acc
  let logW := OracleProg.fst (.snd acc)
  let rem := OracleProg.snd (.snd acc)
  let uSlot := OracleProg.append (.const (List.replicate p true)) (repeatAppendProg uM (p - 1))
  let entry := OracleProg.fst logW
  let logNext := OracleProg.snd logW
  let slice := OracleProg.take uSlot rem
  let remNext := OracleProg.drop uSlot rem
  let slotOk := OracleProg.comp (modPSlotCheckProg p V_A q_A)
    (.pair (.head entry) (.pair (.tail entry) (.pair uM slice)))
  .ite (.andB ok (.isPair logW))
    (.pair slotOk (.pair logNext remNext))
    acc

/-- `modPLogCheckStep p V_A q_A` is oracle-free whenever `V_A` is oracle-free. -/
theorem modPLogCheckStep_isOracleFree {p : Nat} {V_A : OracleProg} (hV : V_A.isOracleFree = true)
    (q_A : PolyBound) : (modPLogCheckStep p V_A q_A).isOracleFree = true := by
  have h1 : (repeatAppendProg (OracleProg.fst (.fst .id)) (p - 1)).isOracleFree = true :=
    repeatAppendProg_isOracleFree rfl _
  simp [modPLogCheckStep, OracleProg.isOracleFree, h1, modPSlotCheckProg_isOracleFree hV q_A]

/-- `modPLogCheckStep p V_A q_A` runs in polynomial time whenever `V_A` does. -/
theorem polyTimeProg_modPLogCheckStep (p : Nat) {V_A : OracleProg} {TV : PolyBound}
    (hV : PolyTimeProg V_A TV) (q_A : PolyBound) :
    ∃ T, PolyTimeProg (modPLogCheckStep p V_A q_A) T := by
  obtain ⟨Tid, hid⟩ := polyTimeProg_id
  obtain ⟨Tenv, henv⟩ := polyTimeProg_fst hid
  obtain ⟨TuM, huM⟩ := polyTimeProg_fst henv
  obtain ⟨Tacc, hacc⟩ := polyTimeProg_snd hid
  obtain ⟨Tok, hok⟩ := polyTimeProg_fst hacc
  obtain ⟨Ts1, hs1⟩ := polyTimeProg_snd hacc
  obtain ⟨Tlw, hlw⟩ := polyTimeProg_fst hs1
  obtain ⟨Trm, hrm⟩ := polyTimeProg_snd hs1
  obtain ⟨Tip, hip⟩ := polyTimeProg_isPair hlw
  obtain ⟨Tga, hga⟩ := polyTimeProg_andB hok hip
  obtain ⟨Tcp, hcp⟩ := polyTimeProg_const (List.replicate p true)
  obtain ⟨Trmu, hrmu⟩ := polyTimeProg_repeatAppendProg huM (p - 1)
  obtain ⟨TuSl, huSl⟩ := polyTimeProg_append hcp hrmu
  obtain ⟨Tent, hent⟩ := polyTimeProg_fst hlw
  obtain ⟨Tln, hln⟩ := polyTimeProg_snd hlw
  obtain ⟨Tsl, hsl⟩ := polyTimeProg_take huSl hrm
  obtain ⟨Trn, hrn⟩ := polyTimeProg_drop huSl hrm
  obtain ⟨Th, hh⟩ := polyTimeProg_head hent
  obtain ⟨Ttl, htl⟩ := polyTimeProg_tail hent
  obtain ⟨Tsc, hsc⟩ := polyTimeProg_modPSlotCheckProg p hV q_A
  obtain ⟨Tp1, hp1⟩ := polyTimeProg_pair huM hsl
  obtain ⟨Tp2, hp2⟩ := polyTimeProg_pair htl hp1
  obtain ⟨Tp3, hp3⟩ := polyTimeProg_pair hh hp2
  obtain ⟨Tsok, hsok⟩ := polyTimeProg_comp hsc hp3
  obtain ⟨Tq1, hq1⟩ := polyTimeProg_pair hln hrn
  obtain ⟨Tq2, hq2⟩ := polyTimeProg_pair hsok hq1
  exact polyTimeProg_ite hga hq2 hacc

/-- Pure recursive specification of verifying every entry in `log` against consecutive slices of
`rem`, with trailing padding forced to all `false`. -/
def modPLogTailPred (p : Nat) (V_A : OracleProg) (q_A : PolyBound) (uM : Word) :
    List (Bool × Word) → Word → Bool
  | [], rem => rem == List.replicate rem.length false
  | (a, y) :: rest, rem =>
      let sw := p + (p - 1) * uM.length
      wordToBool (runProg (modPSlotCheckProg p V_A q_A) emptyOracle
        (pairWord [a] (pairWord y (pairWord uM (rem.take sw))))).val &&
      modPLogTailPred p V_A q_A uM rest (rem.drop sw)

/-- Running `steps ≥ log.length` iterations of `modPLogCheckStep` on any `env = pairWord uM tail`
evaluates `ok && modPLogTailPred`. -/
private theorem runIter_modPLogCheckStep (p : Nat) (V_A : OracleProg) (q_A : PolyBound)
    (uM envTail : Word) :
    ∀ (steps : Nat) (ok : Bool) (log : List (Bool × Word)) (rem : Word),
      log.length ≤ steps →
      let env := pairWord uM envTail
      let fin := (runIter (runProg (modPLogCheckStep p V_A q_A) emptyOracle) env steps
        ⟨pairWord [ok] (pairWord (encLog log) rem), 1, []⟩).val
      (wordToBool (fstWord fin) && (fstWord (sndWord fin)).isEmpty &&
        (sndWord (sndWord fin) == List.replicate (sndWord (sndWord fin)).length false)) =
      (ok && modPLogTailPred p V_A q_A uM log rem) := by
  let env := pairWord uM envTail
  intro steps; induction steps with
  | zero =>
      intro ok log rem hle
      cases log with
      | nil => simp [runIter, encLog, fstWord_pairWord, sndWord_pairWord, modPLogTailPred]
      | cons _ _ => simp at hle
  | succ steps ih =>
      intro ok log rem hle
      have hstay : ∀ (t : Nat) (ok' : Bool) (lw r : Word),
          (ok' = false ∨ lw = []) →
          (runIter (runProg (modPLogCheckStep p V_A q_A) emptyOracle) env t
            ⟨pairWord [ok'] (pairWord lw r), 1, []⟩).val =
          pairWord [ok'] (pairWord lw r) := by
        intro t; induction t with
        | zero => intro _ _ _ _; rfl
        | succ t iht =>
            intro ok' lw r hcond
            let accW := pairWord [ok'] (pairWord lw r)
            have hst : (runProg (modPLogCheckStep p V_A q_A) emptyOracle (pairWord env accW)).val = accW := by
              rcases hcond with rfl | rfl <;>
                simp [modPLogCheckStep, accW, env, runProg, fstWord_pairWord, sndWord_pairWord,
                  isPairWord, unpairWord]
            dsimp only [runIter]
            exact (runIter_val_congr_acc (runProg (modPLogCheckStep p V_A q_A) emptyOracle) env t
              ⟨(runProg (modPLogCheckStep p V_A q_A) emptyOracle (pairWord env accW)).val,
                1 + (runProg (modPLogCheckStep p V_A q_A) emptyOracle (pairWord env accW)).steps +
                  2 * env.length + accW.length + 3,
                [] ++ (runProg (modPLogCheckStep p V_A q_A) emptyOracle (pairWord env accW)).queries⟩
              ⟨accW, 1, []⟩ hst).trans (iht ok' lw r hcond)
      dsimp only [env]
      cases ok
      · rw [hstay (steps + 1) false (encLog log) rem (Or.inl rfl)]
        simp [fstWord_pairWord]
      · cases log with
        | nil =>
            simp only [encLog]
            rw [hstay (steps + 1) true [] rem (Or.inr rfl)]
            simp [fstWord_pairWord, sndWord_pairWord, modPLogTailPred]
        | cons e rest =>
            rcases e with ⟨a, y⟩
            let sw := p + (p - 1) * uM.length
            let slotOk := wordToBool (runProg (modPSlotCheckProg p V_A q_A) emptyOracle
              (pairWord [a] (pairWord y (pairWord uM (rem.take sw))))).val
            have hchkSing : ∀ z, (runProg (modPSlotCheckProg p V_A q_A) emptyOracle z).val =
                [wordToBool (runProg (modPSlotCheckProg p V_A q_A) emptyOracle z).val] :=
              fun z => by simp [modPSlotCheckProg, runProg]
            have hst : (runProg (modPLogCheckStep p V_A q_A) emptyOracle
                (pairWord env (pairWord [true] (pairWord (encLog ((a, y) :: rest)) rem)))).val =
                pairWord [slotOk] (pairWord (encLog rest) (rem.drop sw)) := by
              simp only [modPLogCheckStep, encLog, env, runProg, fstWord_pairWord, sndWord_pairWord,
                isPairWord_pairWord, wordToBool_singleton, Bool.and_self, ↓reduceIte,
                List.headD_cons, List.tail_cons, List.length_append, List.length_replicate,
                runProg_repeatAppendProg_length]
              rw [hchkSing]
            dsimp only [runIter]
            have hstepEq :
                (runIter (runProg (modPLogCheckStep p V_A q_A) emptyOracle) env steps
                  ⟨(runProg (modPLogCheckStep p V_A q_A) emptyOracle
                      (pairWord env (pairWord [true] (pairWord (encLog ((a, y) :: rest)) rem)))).val,
                    1 + (runProg (modPLogCheckStep p V_A q_A) emptyOracle
                      (pairWord env (pairWord [true] (pairWord (encLog ((a, y) :: rest)) rem)))).steps +
                      2 * env.length + (pairWord [true] (pairWord (encLog ((a, y) :: rest)) rem)).length + 3,
                    [] ++ (runProg (modPLogCheckStep p V_A q_A) emptyOracle
                      (pairWord env (pairWord [true] (pairWord (encLog ((a, y) :: rest)) rem)))).queries⟩).val =
                (runIter (runProg (modPLogCheckStep p V_A q_A) emptyOracle) env steps
                  ⟨pairWord [slotOk] (pairWord (encLog rest) (rem.drop sw)), 1, []⟩).val :=
              runIter_val_congr_acc (runProg (modPLogCheckStep p V_A q_A) emptyOracle) env steps
                _ ⟨pairWord [slotOk] (pairWord (encLog rest) (rem.drop sw)), 1, []⟩ hst
            rw [hstepEq]
            have hrec := ih slotOk rest (rem.drop sw) (by simp at hle; omega)
            simpa [modPLogTailPred, sw, slotOk] using hrec

/-- Exact witness count of `modPLogTailPred` on `(Q * (p + (p - 1) * M) + pad)`-bit words equals the
product of `modPSlotCount` across all entries in `log` whenever `log.length ≤ Q`. -/
theorem card_filter_modPLogTailPred {p : Nat} (hp : 1 ≤ p) (V_A : OracleProg) (q_A : PolyBound)
    (uM : Word) (pad : Nat) :
    ∀ (log : List (Bool × Word)) (Q : Nat),
      log.length ≤ Q →
      (∀ e ∈ log, q_A.eval e.2.length ≤ uM.length) →
      ((fixedLenWords (Q * (p + (p - 1) * uM.length) + pad)).filter
        (fun rem => modPLogTailPred p V_A q_A uM log rem)).card =
      (log.map (fun e => modPSlotCount p V_A q_A e.2 e.1)).prod := by
  intro log; induction log with
  | nil =>
      intro Q _ _
      simp only [List.map_nil, List.prod_nil]
      have hfilt : (fixedLenWords (Q * (p + (p - 1) * uM.length) + pad)).filter
          (fun rem => modPLogTailPred p V_A q_A uM [] rem) =
          (fixedLenWords (Q * (p + (p - 1) * uM.length) + pad)).filter
          (fun rem => rem == List.replicate (Q * (p + (p - 1) * uM.length) + pad) false) :=
        Finset.filter_congr fun rem hrem => by rw [modPLogTailPred, mem_fixedLenWords.mp hrem]
      rw [hfilt, card_filter_allZeros]
  | cons e rest ih =>
      intro Q hle hM
      rcases e with ⟨a, y⟩
      cases Q with
      | zero => simp at hle
      | succ Q =>
          have hlen : (Q + 1) * (p + (p - 1) * uM.length) + pad =
              (p + (p - 1) * uM.length) + (Q * (p + (p - 1) * uM.length) + pad) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (Q * _), Nat.add_assoc]
          rw [hlen]
          simp only [List.map_cons, List.prod_cons]
          have hfilt :
              (fixedLenWords (p + (p - 1) * uM.length + (Q * (p + (p - 1) * uM.length) + pad))).filter
                (fun rem => modPLogTailPred p V_A q_A uM ((a, y) :: rest) rem) =
              (fixedLenWords (p + (p - 1) * uM.length + (Q * (p + (p - 1) * uM.length) + pad))).filter
                (fun w =>
                  wordToBool (runProg (modPSlotCheckProg p V_A q_A) emptyOracle
                    (pairWord [a] (pairWord y (pairWord uM (w.take (p + (p - 1) * uM.length)))))).val &&
                  modPLogTailPred p V_A q_A uM rest (w.drop (p + (p - 1) * uM.length))) :=
            Finset.filter_congr fun _ _ => Iff.rfl
          rw [hfilt,
            card_filter_fixedLenWords_mul (p + (p - 1) * uM.length) (Q * (p + (p - 1) * uM.length) + pad)
              (fun slice => wordToBool (runProg (modPSlotCheckProg p V_A q_A) emptyOracle
                (pairWord [a] (pairWord y (pairWord uM slice)))).val)
              (fun rem => modPLogTailPred p V_A q_A uM rest rem),
            card_filter_modPSlotCheckProg hp V_A q_A y uM a (hM (a, y) (List.mem_cons_self ..)),
            ih Q (by simp at hle; omega) (fun e' he' => hM e' (List.mem_cons_of_mem _ he'))]

/-- Modular product of `modPSlotCount` over a log equals `1 (mod p)` iff `A` agrees with every
entry in `log`, and `0 (mod p)` otherwise. -/
theorem list_prod_modPSlotCount_mod {p : Nat} (hp : Nat.Prime p) {V_A : OracleProg}
    {q_A : PolyBound} {A : Lang}
    (hA : ∀ y, A y = true ↔ witnessCount V_A q_A y % p ≠ 0) :
    ∀ log : List (Bool × Word),
      (log.map (fun e => modPSlotCount p V_A q_A e.2 e.1)).prod % p =
      if ∀ e ∈ log, A e.2 = e.1 then 1 else 0 := by
  intro log; induction log with
  | nil => simp [Nat.mod_eq_of_lt hp.one_lt]
  | cons e rest ih =>
      rcases e with ⟨a, y⟩
      simp only [List.map_cons, List.prod_cons]
      rw [Nat.mul_mod, modPSlotCount_mod_prime hp hA y a, ih]
      by_cases hhead : A y = a
      · have hbeq : (A y == a) = true := beq_iff_eq.mpr hhead
        simp only [hbeq, ↓reduceIte, Nat.one_mul]
        split_ifs with h1 h2 h2
        · exact Nat.mod_eq_of_lt hp.one_lt
        · exfalso; exact h2 fun e' he' => by
            rcases List.mem_cons.mp he' with rfl | ht; exact hhead; exact h1 e' ht
        · exfalso; exact h1 fun e' he' => h2 e' (List.mem_cons_of_mem _ he')
        · exact Nat.zero_mod p
      · have hbeq : (A y == a) = false := beq_eq_false_iff_ne.mpr hhead
        have hnot : ¬∀ e' ∈ (a, y) :: rest, A e'.2 = e'.1 := fun h =>
          hhead (h (a, y) (List.mem_cons_self ..))
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_mod, hnot]

/-- Concrete oracle-free verifier simulating `V_L^A` for `Mod_p P^{Mod_p P} = Mod_p P`.
Witness format: `w (q_L bits) ++ ans (Q_b bits) ++ slots (Q_b * (p + (p - 1) * M_b) bits)`. -/
def modPOracleSimVerifier (p : Nat) (V_L : OracleProg) (q_L Q_b M_b : PolyBound)
    (V_A : OracleProg) (q_A : PolyBound) : OracleProg :=
  let x := OracleProg.fst .id
  let wAll := OracleProg.snd .id
  let uQL := OracleProg.comp (polyUnaryProg q_L) x
  let uQ := OracleProg.comp (polyUnaryProg Q_b) x
  let uM := OracleProg.comp (polyUnaryProg M_b) x
  let w := OracleProg.take uQL wAll
  let afterW := OracleProg.drop uQL wAll
  let ans := OracleProg.take uQ afterW
  let slots := OracleProg.drop uQ afterW
  let simOut := OracleProg.comp (compileOracleSim V_L)
    (.pair (.pair x w) (.pair ans (.const [])))
  let outVal := OracleProg.fst simOut
  let ansRem := OracleProg.fst (.snd simOut)
  let logW := OracleProg.snd (.snd simOut)
  let ansZero := OracleProg.eqWord ansRem (.zeros ansRem)
  let logIter := OracleProg.comp
    (.iter (.fst (.snd .id))
      (.pair (.const [true]) (.pair (.fst (.snd (.snd .id))) (.snd (.snd (.snd .id)))))
      (modPLogCheckStep p V_A q_A))
    (.pair uM (.pair uQ (.pair logW slots)))
  let logOk := OracleProg.andB (.andB (.fst logIter) (.isNil (.fst (.snd logIter))))
    (.eqWord (.snd (.snd logIter)) (.zeros (.snd (.snd logIter))))
  .ite (.isPair .id) (.andB outVal (.andB ansZero logOk)) (.const [false])

/-- Polynomial witness length bound for `modPOracleSimVerifier`. -/
def modPOracleSimWitnessLen (p : Nat) (q_L Q_b M_b : PolyBound) : PolyBound :=
  (q_L.add Q_b).add (Q_b.mul ((PolyBound.const p).add (M_b.scale (p - 1))))

/-- `modPOracleSimVerifier` runs in polynomial time whenever `V_L` is clocked polynomial-time
(under all oracles) and `V_A` is oracle-free polynomial-time. -/
theorem polyTimeProg_modPOracleSimVerifier (p : Nat) {V_L : OracleProg} {T_L : PolyBound}
    (hVL : PolyTimeOracleProg V_L T_L) (q_L Q_b M_b : PolyBound)
    {V_A : OracleProg} {T_A : PolyBound} (hVA : PolyTimeProg V_A T_A) (q_A : PolyBound) :
    ∃ T, PolyTimeProg (modPOracleSimVerifier p V_L q_L Q_b M_b V_A q_A) T := by
  obtain ⟨Tid, hid⟩ := polyTimeProg_id
  obtain ⟨Tip, hip⟩ := polyTimeProg_isPair hid
  obtain ⟨Tx, hx⟩ := polyTimeProg_fst hid
  obtain ⟨TwA, hwA⟩ := polyTimeProg_snd hid
  obtain ⟨TqL, hqL⟩ := polyTimeProg_polyUnaryProg q_L
  obtain ⟨TqQ, hqQ⟩ := polyTimeProg_polyUnaryProg Q_b
  obtain ⟨TqM, hqM⟩ := polyTimeProg_polyUnaryProg M_b
  obtain ⟨TuQL, huQL⟩ := polyTimeProg_comp hqL hx
  obtain ⟨TuQ, huQ⟩ := polyTimeProg_comp hqQ hx
  obtain ⟨TuM, huM⟩ := polyTimeProg_comp hqM hx
  obtain ⟨Tw, hw⟩ := polyTimeProg_take huQL hwA
  obtain ⟨Taw, haw⟩ := polyTimeProg_drop huQL hwA
  obtain ⟨Tans, hans⟩ := polyTimeProg_take huQ haw
  obtain ⟨Tsl, hsl⟩ := polyTimeProg_drop huQ haw
  obtain ⟨Tnil, hnil⟩ := polyTimeProg_const []
  obtain ⟨Tpxw, hpxw⟩ := polyTimeProg_pair hx hw
  obtain ⟨Tpan, hpan⟩ := polyTimeProg_pair hans hnil
  obtain ⟨Tsin, hsin⟩ := polyTimeProg_pair hpxw hpan
  -- Step 1: `simOut = compileOracleSim V_L (pairWord (pairWord x w) (pairWord ans []))` is poly-time!
  have hsimOut : ∃ Ts, PolyTimeProg
      (.comp (compileOracleSim V_L) (.pair (.pair (.fst .id) (.take (.comp (polyUnaryProg q_L) (.fst .id)) (.snd .id)))
        (.pair (.take (.comp (polyUnaryProg Q_b) (.fst .id)) (.drop (.comp (polyUnaryProg q_L) (.fst .id)) (.snd .id)))
          (.const [])))) Ts := by
    obtain ⟨C, d, hCd⟩ := compileOracleSim_steps_le V_L
    let inLen : PolyBound := (PolyBound.linear.scale 4).add (PolyBound.const 2)
    let SB : PolyBound := T_L.comp inLen
    let UB : PolyBound := (SB.mul ((SB.scale 2).add (PolyBound.const 6))).add
      ((PolyBound.linear.scale 5).add (PolyBound.const 4))
    let simB : PolyBound := ⟨(C + 1) * SB.coeff * UB.coeff ^ d, SB.deg + d * UB.deg⟩
    have hOF : (OracleProg.comp (compileOracleSim V_L)
        (.pair (.pair (.fst .id) (.take (.comp (polyUnaryProg q_L) (.fst .id)) (.snd .id)))
          (.pair
            (.take (.comp (polyUnaryProg Q_b) (.fst .id))
              (.drop (.comp (polyUnaryProg q_L) (.fst .id)) (.snd .id)))
            (.const [])))).isOracleFree = true := by
      simp [OracleProg.isOracleFree, compileOracleSim_isOracleFree, polyUnaryProg_isOracleFree]
    refine ⟨(Tsin.add simB).add (PolyBound.const 4), hOF, fun z => ?_⟩
    set xW := fstWord z
    set wW := (sndWord z).take (q_L.eval xW.length)
    set ansW := ((sndWord z).drop (q_L.eval xW.length)).take (Q_b.eval xW.length)
    have hxwLen : (pairWord xW wW).length ≤ inLen.eval z.length := by
      have hxle : xW.length ≤ z.length := fstWord_length_le z
      have hwle : wW.length ≤ z.length := by
        have := sndWord_length_le z; simp only [wW, List.length_take]; omega
      have ha1 := PolyBound.le_eval_add (PolyBound.linear.scale 4) (PolyBound.const 2) z.length
      simp only [PolyBound.eval_scale, PolyBound.eval_linear, PolyBound.eval_const] at ha1
      rw [pairWord_length]; dsimp only [inLen] at ha1 ⊢; omega
    obtain ⟨_, _, hnd', _, _⟩ := simEval_sound V_L (pairWord xW wW) ansW [] List.nodup_nil
    let log' := (simEval V_L (pairWord xW wW) ansW []).2.2
    let B : Lang := oracleOfLog log'
    have hAg : ∀ e ∈ log', B e.2 = e.1 := oracleOfLog_agrees hnd'
    have hS : (runProg V_L B (pairWord xW wW)).steps ≤ SB.eval z.length :=
      Nat.le_trans (hVL B (pairWord xW wW))
        (Nat.le_trans (T_L.eval_mono hxwLen) (PolyBound.le_eval_comp T_L inLen z.length))
    have hansLe : ansW.length ≤ z.length := by
      have := sndWord_length_le z; simp only [ansW, List.length_take, List.length_drop]; omega
    have hU : (encLog []).length + (runProg V_L B (pairWord xW wW)).steps *
        (2 * (runProg V_L B (pairWord xW wW)).steps + 6) +
        (pairWord xW wW).length + ansW.length + 1 ≤ UB.eval z.length := by
      have ha1 := PolyBound.le_eval_add (SB.mul ((SB.scale 2).add (PolyBound.const 6)))
        ((PolyBound.linear.scale 5).add (PolyBound.const 4)) z.length
      have ha2 := PolyBound.le_eval_add (SB.scale 2) (PolyBound.const 6) z.length
      have ha3 := PolyBound.le_eval_add (PolyBound.linear.scale 5) (PolyBound.const 4) z.length
      simp only [PolyBound.eval_mul, PolyBound.eval_scale, PolyBound.eval_linear, PolyBound.eval_const] at ha1 ha2 ha3
      have hmul : (runProg V_L B (pairWord xW wW)).steps * (2 * (runProg V_L B (pairWord xW wW)).steps + 6) ≤
          SB.eval z.length * ((SB.scale 2).add (PolyBound.const 6)).eval z.length :=
        Nat.mul_le_mul hS (by omega)
      have hxle : xW.length ≤ z.length := fstWord_length_le z
      have hwle : wW.length ≤ z.length := by
        have := sndWord_length_le z; simp only [wW, List.length_take]; omega
      have hpl : (pairWord xW wW).length = 2 * xW.length + wW.length + 2 := pairWord_length _ _
      simp only [encLog, List.length_nil]
      dsimp only [UB] at ha1 ⊢; omega
    have hsimSt := hCd (pairWord xW wW) ansW [] B (UB.eval z.length) List.nodup_nil hAg hU
    have hsimB : C * (runProg V_L B (pairWord xW wW)).steps * (UB.eval z.length) ^ d ≤ simB.eval z.length := by
      have h1 : C * (runProg V_L B (pairWord xW wW)).steps * (UB.eval z.length) ^ d ≤
          (C + 1) * SB.eval z.length * (UB.eval z.length) ^ d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hS)
      have h2 : (C + 1) * SB.eval z.length * (UB.eval z.length) ^ d = simB.eval z.length := by
        simp only [PolyBound.eval, simB, Nat.mul_pow, pow_add, ← Nat.pow_mul]; ring
      omega
    have hsinVal : (runProg (.pair (.pair (.fst .id) (.take (.comp (polyUnaryProg q_L) (.fst .id)) (.snd .id)))
        (.pair (.take (.comp (polyUnaryProg Q_b) (.fst .id)) (.drop (.comp (polyUnaryProg q_L) (.fst .id)) (.snd .id)))
          (.const []))) emptyOracle z).val = pairWord (pairWord xW wW) (pairWord ansW (encLog [])) := by
      simp [xW, wW, ansW, encLog, runProg, runProg_polyUnaryProg_val]
    have hsinSt := hsin.2 z
    have hcompS : (runProg (.comp (compileOracleSim V_L)
        (.pair (.pair (.fst .id) (.take (.comp (polyUnaryProg q_L) (.fst .id)) (.snd .id)))
          (.pair
            (.take (.comp (polyUnaryProg Q_b) (.fst .id))
              (.drop (.comp (polyUnaryProg q_L) (.fst .id)) (.snd .id)))
            (.const [])))) emptyOracle z).steps =
        (runProg (.pair (.pair (.fst .id) (.take (.comp (polyUnaryProg q_L) (.fst .id)) (.snd .id)))
          (.pair
            (.take (.comp (polyUnaryProg Q_b) (.fst .id))
              (.drop (.comp (polyUnaryProg q_L) (.fst .id)) (.snd .id)))
            (.const []))) emptyOracle z).steps +
        (runProg (compileOracleSim V_L) emptyOracle
          (pairWord (pairWord xW wW) (pairWord ansW (encLog [])))).steps + 1 := by
      change _ + (runProg (compileOracleSim V_L) emptyOracle _).steps + 1 = _
      rw [hsinVal]
    have ha1 := PolyBound.le_eval_add Tsin simB z.length
    have ha2 := PolyBound.le_eval_add (Tsin.add simB) (PolyBound.const 4) z.length
    simp only [PolyBound.eval_const] at ha2
    omega
  obtain ⟨Tsim, hsim⟩ := hsimOut
  obtain ⟨Tout, hout⟩ := polyTimeProg_fst hsim
  obtain ⟨Tsnd1, hsnd1⟩ := polyTimeProg_snd hsim
  obtain ⟨Tar, har⟩ := polyTimeProg_fst hsnd1
  obtain ⟨Tlw, hlw⟩ := polyTimeProg_snd hsnd1
  obtain ⟨Tzar, hzar⟩ := polyTimeProg_zeros har
  obtain ⟨Taz, haz⟩ := polyTimeProg_eqWord har hzar
  -- Step 2: the inner `modPLogCheckStep` `.iter` program runs in polynomial time on every `env`!
  let iterP : OracleProg := .iter (.fst (.snd .id))
    (.pair (.const [true]) (.pair (.fst (.snd (.snd .id))) (.snd (.snd (.snd .id)))))
    (modPLogCheckStep p V_A q_A)
  have hiterPoly : ∃ Titer, PolyTimeProg iterP Titer := by
    obtain ⟨Tstep, hstep⟩ := polyTimeProg_modPLogCheckStep p hVA q_A
    obtain ⟨T1, h1⟩ := polyTimeProg_snd hid
    obtain ⟨TbP, hbP⟩ := polyTimeProg_fst h1
    obtain ⟨T2, h2⟩ := polyTimeProg_snd h1
    obtain ⟨T2f, h2f⟩ := polyTimeProg_fst h2
    obtain ⟨T2s, h2s⟩ := polyTimeProg_snd h2
    obtain ⟨Tct, hct⟩ := polyTimeProg_const [true]
    obtain ⟨Ti1, hi1⟩ := polyTimeProg_pair h2f h2s
    obtain ⟨TiP, hiP⟩ := polyTimeProg_pair hct hi1
    let inB : PolyBound := (PolyBound.linear.scale 5).add (PolyBound.const 12)
    let Sb : PolyBound := Tstep.comp inB
    let perIt : PolyBound := Sb.add ((PolyBound.linear.scale 5).add (PolyBound.const 16))
    let totB : PolyBound := ((TbP.add TiP).add (PolyBound.linear.mul perIt)).add (PolyBound.const 10)
    have hOF : iterP.isOracleFree = true := by
      simp [iterP, OracleProg.isOracleFree, modPLogCheckStep_isOracleFree hVA.1 q_A]
    refine ⟨totB, hOF, fun env => ?_⟩
    have hstepInv : ∀ acc : Word,
        (fstWord (sndWord acc)).length ≤ env.length →
        (sndWord (sndWord acc)).length ≤ env.length →
        acc.length ≤ 3 * env.length + 10 →
        (runProg (modPLogCheckStep p V_A q_A) emptyOracle (pairWord env acc)).steps ≤ Sb.eval env.length ∧
        (fstWord (sndWord (runProg (modPLogCheckStep p V_A q_A) emptyOracle
          (pairWord env acc)).val)).length ≤ env.length ∧
        (sndWord (sndWord (runProg (modPLogCheckStep p V_A q_A) emptyOracle
          (pairWord env acc)).val)).length ≤ env.length ∧
        (runProg (modPLogCheckStep p V_A q_A) emptyOracle (pairWord env acc)).val.length ≤ 3 * env.length + 10 := by
      intro acc hlwL hrmL haccL
      have hpairLen : (pairWord env acc).length ≤ inB.eval env.length := by
        rw [pairWord_length]
        have ha := PolyBound.le_eval_add (PolyBound.linear.scale 5) (PolyBound.const 12) env.length
        simp only [PolyBound.eval_scale, PolyBound.eval_linear, PolyBound.eval_const] at ha
        dsimp only [inB]; omega
      have hS := Nat.le_trans (hstep.2 _)
        (Nat.le_trans (Tstep.eval_mono hpairLen) (PolyBound.le_eval_comp Tstep inB env.length))
      refine ⟨hS, ?_⟩
      simp only [modPLogCheckStep, runProg, fstWord_pairWord, sndWord_pairWord]
      split_ifs
      · have hlen1 : ∀ z, (runProg (modPSlotCheckProg p V_A q_A) emptyOracle z).val.length = 1 :=
          fun z => by simp [modPSlotCheckProg, runProg]
        have hsn := sndWord_length_le (fstWord (sndWord acc))
        simp only [fstWord_pairWord, sndWord_pairWord, pairWord_length, hlen1, List.length_drop]; omega
      · exact ⟨hlwL, hrmL, haccL⟩
    have hiterB : ∀ (k : Nat) (acc : ProgResult),
        (fstWord (sndWord acc.val)).length ≤ env.length →
        (sndWord (sndWord acc.val)).length ≤ env.length →
        acc.val.length ≤ 3 * env.length + 10 →
        (runIter (runProg (modPLogCheckStep p V_A q_A) emptyOracle) env k acc).steps ≤
          acc.steps + k * (Sb.eval env.length + 5 * env.length + 13) := by
      intro k; induction k with
      | zero => intro _ _ _ _; simp [runIter]
      | succ k ihk =>
          intro acc h1' h2' h3'
          obtain ⟨hS, ha1, ha2, ha3⟩ := hstepInv acc.val h1' h2' h3'
          have hrec := ihk ⟨(runProg (modPLogCheckStep p V_A q_A) emptyOracle (pairWord env acc.val)).val,
            acc.steps + (runProg (modPLogCheckStep p V_A q_A) emptyOracle (pairWord env acc.val)).steps +
              2 * env.length + acc.val.length + 3,
            acc.queries ++ (runProg (modPLogCheckStep p V_A q_A) emptyOracle (pairWord env acc.val)).queries⟩
            ha1 ha2 ha3
          have hm : (k + 1) * (Sb.eval env.length + 5 * env.length + 13) =
              k * (Sb.eval env.length + 5 * env.length + 13) + (Sb.eval env.length + 5 * env.length + 13) := by
            rw [Nat.add_mul, Nat.one_mul]
          dsimp only [runIter] at hrec ⊢; omega
    have h1le : (fstWord (sndWord (sndWord env))).length ≤ env.length :=
      Nat.le_trans (fstWord_length_le _) (Nat.le_trans (sndWord_length_le _) (sndWord_length_le _))
    have h2le : (sndWord (sndWord (sndWord env))).length ≤ env.length :=
      Nat.le_trans (sndWord_length_le _) (Nat.le_trans (sndWord_length_le _) (sndWord_length_le _))
    have hble : (fstWord (sndWord env)).length ≤ env.length :=
      Nat.le_trans (fstWord_length_le _) (sndWord_length_le _)
    have hres := hiterB (fstWord (sndWord env)).length
      ⟨pairWord [true] (pairWord (fstWord (sndWord (sndWord env))) (sndWord (sndWord (sndWord env)))),
        (runProg (.fst (.snd .id)) emptyOracle env).steps +
          (runProg (.pair (.const [true]) (.pair (.fst (.snd (.snd .id))) (.snd (.snd (.snd .id)))))
            emptyOracle env).steps + 1,
        (runProg (.fst (.snd .id)) emptyOracle env).queries ++
          (runProg (.pair (.const [true]) (.pair (.fst (.snd (.snd .id))) (.snd (.snd (.snd .id)))))
            emptyOracle env).queries⟩
      (by simp [fstWord_pairWord, sndWord_pairWord]; exact h1le)
      (by simp [sndWord_pairWord]; exact h2le)
      (by simp only [pairWord_length, List.length_singleton]; omega)
    have hper : Sb.eval env.length + 5 * env.length + 13 ≤ perIt.eval env.length := by
      have hp1 := PolyBound.le_eval_add Sb ((PolyBound.linear.scale 5).add (PolyBound.const 16)) env.length
      have hp2 := PolyBound.le_eval_add (PolyBound.linear.scale 5) (PolyBound.const 16) env.length
      simp only [PolyBound.eval_scale, PolyBound.eval_linear, PolyBound.eval_const] at hp1 hp2
      dsimp only [perIt]; omega
    have hloop : (fstWord (sndWord env)).length * (Sb.eval env.length + 5 * env.length + 13) ≤
        (PolyBound.linear.mul perIt).eval env.length := by
      simp only [PolyBound.eval_mul, PolyBound.eval_linear]; exact Nat.mul_le_mul (by omega) hper
    have hbS := hbP.2 env; have hiS := hiP.2 env
    have ha1 := PolyBound.le_eval_add TbP TiP env.length
    have ha2 := PolyBound.le_eval_add (TbP.add TiP) (PolyBound.linear.mul perIt) env.length
    have ha3 := PolyBound.le_eval_add ((TbP.add TiP).add (PolyBound.linear.mul perIt)) (PolyBound.const 10) env.length
    simp only [PolyBound.eval_const] at ha3
    have hiterEq : (runProg iterP emptyOracle env).steps =
        (runIter (runProg (modPLogCheckStep p V_A q_A) emptyOracle) env (fstWord (sndWord env)).length
          ⟨pairWord [true] (pairWord (fstWord (sndWord (sndWord env))) (sndWord (sndWord (sndWord env)))),
            (runProg (.fst (.snd .id)) emptyOracle env).steps +
              (runProg (.pair (.const [true]) (.pair (.fst (.snd (.snd .id))) (.snd (.snd (.snd .id)))))
                emptyOracle env).steps + 1,
            (runProg (.fst (.snd .id)) emptyOracle env).queries ++
              (runProg (.pair (.const [true]) (.pair (.fst (.snd (.snd .id))) (.snd (.snd (.snd .id)))))
                emptyOracle env).queries⟩).steps := by
      simp [iterP, runProg]
    rw [hiterEq]; dsimp only [totB] at hres ⊢; omega
  obtain ⟨Titer, hiter⟩ := hiterPoly
  obtain ⟨Tp1, hp1⟩ := polyTimeProg_pair hlw hsl
  obtain ⟨Tp2, hp2⟩ := polyTimeProg_pair huQ hp1
  obtain ⟨Tp3, hp3⟩ := polyTimeProg_pair huM hp2
  obtain ⟨Tli, hli⟩ := polyTimeProg_comp hiter hp3
  obtain ⟨Tlf, hlf⟩ := polyTimeProg_fst hli
  obtain ⟨Tls, hls⟩ := polyTimeProg_snd hli
  obtain ⟨Tll, hll⟩ := polyTimeProg_fst hls
  obtain ⟨Tln, hln⟩ := polyTimeProg_isNil hll
  obtain ⟨Tla1, hla1⟩ := polyTimeProg_andB hlf hln
  obtain ⟨Tlr, hlr⟩ := polyTimeProg_snd hls
  obtain ⟨Tlz, hlz⟩ := polyTimeProg_zeros hlr
  obtain ⟨Tle, hle⟩ := polyTimeProg_eqWord hlr hlz
  obtain ⟨Tlok, hlok⟩ := polyTimeProg_andB hla1 hle
  obtain ⟨Ta1, ha1⟩ := polyTimeProg_andB haz hlok
  obtain ⟨Ta2, ha2⟩ := polyTimeProg_andB hout ha1
  obtain ⟨Tcf, hcf⟩ := polyTimeProg_const [false]
  exact polyTimeProg_ite hip ha2 hcf

/-- **Papadimitriou–Zachos / Cai–Hemachandra Oracle Self-Closure (`ch90_modP_oracle_self_closure`):**
For every prime `p`, `Mod_p P^{Mod_p P} = Mod_p P`. -/
theorem ch90_modP_oracle_self_closure {p : Nat} (hp : Nat.Prime p) {A L : Lang}
    (hA : InModP p A) (hL : InModPRel p A L) : InModP p L := by
  obtain ⟨f_A, ⟨V_A, T_A, q_A, hVA, hfA⟩, hAacc⟩ := hA
  have hAiff : ∀ y, A y = true ↔ witnessCount V_A q_A y % p ≠ 0 := fun y => by
    rw [hAacc y, hfA y]
  obtain ⟨V_L, T_L, q_L, hVL, hLacc⟩ := hL
  let inLen : PolyBound := ((PolyBound.linear.scale 2).add q_L).add (PolyBound.const 2)
  let Q_b : PolyBound := T_L.comp inLen
  let M_b : PolyBound := q_A.comp Q_b
  let Vsim := modPOracleSimVerifier p V_L q_L Q_b M_b V_A q_A
  let qSim := modPOracleSimWitnessLen p q_L Q_b M_b
  obtain ⟨Tsim, hVsim⟩ := polyTimeProg_modPOracleSimVerifier p hVL q_L Q_b M_b hVA q_A
  refine ⟨witnessCount Vsim qSim, ⟨Vsim, Tsim, qSim, hVsim, fun _ => rfl⟩, fun x => ?_⟩
  rw [hLacc x]
  suffices hmod : witnessCount Vsim qSim x % p = witnessCountRel V_L A q_L x % p by rw [hmod]
  let n := x.length
  let ql := q_L.eval n
  let Q := Q_b.eval n
  let M := M_b.eval n
  let uM := List.replicate M true
  let sw := p + (p - 1) * M
  have hslotLe : Q * sw ≤ (Q_b.mul ((PolyBound.const p).add (M_b.scale (p - 1)))).eval n := by
    simp only [PolyBound.eval_mul]
    have ha := PolyBound.le_eval_add (PolyBound.const p) (M_b.scale (p - 1)) n
    simp only [PolyBound.eval_const, PolyBound.eval_scale] at ha
    exact Nat.mul_le_mul_left Q (by dsimp only [sw, M]; omega)
  have htotLe : (ql + Q) + Q * sw ≤ qSim.eval n := by
    have h1 := PolyBound.le_eval_add (q_L.add Q_b)
      (Q_b.mul ((PolyBound.const p).add (M_b.scale (p - 1)))) n
    have h2 := PolyBound.le_eval_add q_L Q_b n
    dsimp only [qSim, modPOracleSimWitnessLen, ql, Q, sw, M] at h1 h2 hslotLe ⊢; omega
  let padTot := qSim.eval n - ((ql + Q) + Q * sw)
  have hqSimSplit : qSim.eval n = (ql + Q) + (Q * sw + padTot) := by omega
  have hQbound : ∀ (B : Lang) (w : Word), w.length = ql →
      (runProg V_L B (pairWord x w)).steps ≤ Q := by
    intro B w hw
    have hin : (pairWord x w).length ≤ inLen.eval n := by
      have ha1 := PolyBound.le_eval_add ((PolyBound.linear.scale 2).add q_L) (PolyBound.const 2) n
      have ha2 := PolyBound.le_eval_add (PolyBound.linear.scale 2) q_L n
      simp only [PolyBound.eval_scale, PolyBound.eval_linear, PolyBound.eval_const] at ha1 ha2
      rw [pairWord_length, hw]; dsimp only [inLen, ql, n] at ha1 ha2 ⊢; omega
    exact Nat.le_trans (hVL B (pairWord x w))
      (Nat.le_trans (T_L.eval_mono hin) (PolyBound.le_eval_comp T_L inLen n))
  -- Exact rewrite of `witnessCount Vsim qSim x` as a double sum over `w` and `ans`.
  have hcountEq : witnessCount Vsim qSim x =
      ∑ w ∈ fixedLenWords ql, ∑ ans ∈ fixedLenWords Q,
        let r := simEval V_L (pairWord x w) ans []
        if wordToBool r.1 && (r.2.1 == List.replicate r.2.1.length false) then
          (r.2.2.map (fun e => modPSlotCount p V_A q_A e.2 e.1)).prod
        else 0 := by
    simp only [witnessCount, witnessCountRel]
    rw [hqSimSplit]
    have hfilt :
        (fixedLenWords ((ql + Q) + (Q * sw + padTot))).filter
          (fun wAll => acceptsRel Vsim emptyOracle x wAll) =
        (fixedLenWords ((ql + Q) + (Q * sw + padTot))).filter
          (fun wAll =>
            let wa := wAll.take (ql + Q)
            let w := wa.take ql
            let ans := wa.drop ql
            let r := simEval V_L (pairWord x w) ans []
            wordToBool r.1 && (r.2.1 == List.replicate r.2.1.length false) &&
              modPLogTailPred p V_A q_A uM r.2.2 (wAll.drop (ql + Q))) := by
      refine Finset.filter_congr fun wAll hwAll => ?_
      have hwAllLen : wAll.length = (ql + Q) + (Q * sw + padTot) := mem_fixedLenWords.mp hwAll
      have htake1 : wAll.take ql = (wAll.take (ql + Q)).take ql := by
        rw [List.take_take, Nat.min_eq_left (Nat.le_add_right ql Q)]
      have htake2 : (wAll.drop ql).take Q = (wAll.take (ql + Q)).drop ql := by
        rw [List.drop_take]; simp
      have hdrop2 : (wAll.drop ql).drop Q = wAll.drop (ql + Q) := by rw [List.drop_drop]
      let w := (wAll.take (ql + Q)).take ql
      let ans := (wAll.take (ql + Q)).drop ql
      have hwLen : w.length = ql := by
        simp only [w, List.length_take, hwAllLen]; omega
      let r := simEval V_L (pairWord x w) ans []
      obtain ⟨pref, hlog, hnd, _, hAs⟩ := simEval_sound V_L (pairWord x w) ans [] List.nodup_nil
      have hprefEq : r.2.2 = pref := by simpa [r] using hlog
      have hlogLenLe : r.2.2.length ≤ Q := by
        have hB := (hAs (oracleOfLog r.2.2) (oracleOfLog_agrees hnd)).2.2
        have hqS := runProg_queries_length_le_steps V_L (oracleOfLog r.2.2) (pairWord x w)
        have hS := hQbound (oracleOfLog r.2.2) w hwLen
        rw [hprefEq]; omega
      simp only [acceptsRel, Vsim, modPOracleSimVerifier, runProg, isPairWord_pairWord,
        wordToBool_singleton, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
        runProg_polyUnaryProg_val, List.length_replicate]
      dsimp only [ql, Q, M, uM, n] at htake1 htake2 hdrop2 ⊢
      rw [htake1, htake2, hdrop2]
      have hsimVal : (runProg (compileOracleSim V_L) emptyOracle
          (pairWord (pairWord x w) (pairWord ans []))).val =
          pairWord r.1 (pairWord r.2.1 (encLog r.2.2)) :=
        runProg_compileOracleSim_val V_L (pairWord x w) ans []
      dsimp only [w, ans, r, ql, Q, M, uM, n] at hsimVal ⊢
      rw [hsimVal]
      simp only [fstWord_pairWord, sndWord_pairWord]
      have hcongr : ∀ (s : Nat) (qs : List Word),
          (runIter (runProg (modPLogCheckStep p V_A q_A) emptyOracle)
            (pairWord uM (pairWord (List.replicate Q true) (pairWord (encLog r.2.2) (wAll.drop (ql + Q)))))
            Q
            ⟨pairWord [true] (pairWord (encLog r.2.2) (wAll.drop (ql + Q))), s, qs⟩).val =
          (runIter (runProg (modPLogCheckStep p V_A q_A) emptyOracle)
            (pairWord uM (pairWord (List.replicate Q true) (pairWord (encLog r.2.2) (wAll.drop (ql + Q)))))
            Q
            ⟨pairWord [true] (pairWord (encLog r.2.2) (wAll.drop (ql + Q))), 1, []⟩).val :=
        fun _ _ => runIter_val_congr_acc _ _ Q _ _ rfl
      have hiter := runIter_modPLogCheckStep p V_A q_A uM
        (pairWord (List.replicate Q true) (pairWord (encLog r.2.2) (wAll.drop (ql + Q))))
        Q true r.2.2 (wAll.drop (ql + Q)) hlogLenLe
      simp only [Bool.true_and] at hiter
      dsimp only [w, ans, r, ql, Q, M, uM, n] at hcongr hiter ⊢
      rw [hcongr, hiter, Bool.and_assoc]
    rw [hfilt,
      card_filter_fixedLenWords_add (ql + Q) (Q * sw + padTot)
        (fun wa slots =>
          let w := wa.take ql
          let ans := wa.drop ql
          let r := simEval V_L (pairWord x w) ans []
          wordToBool r.1 && (r.2.1 == List.replicate r.2.1.length false) &&
            modPLogTailPred p V_A q_A uM r.2.2 slots)]
    have hinner : ∀ wa ∈ fixedLenWords (ql + Q),
        ((fixedLenWords (Q * sw + padTot)).filter (fun slots =>
          let w := wa.take ql
          let ans := wa.drop ql
          let r := simEval V_L (pairWord x w) ans []
          wordToBool r.1 && (r.2.1 == List.replicate r.2.1.length false) &&
            modPLogTailPred p V_A q_A uM r.2.2 slots)).card =
        let w := wa.take ql
        let ans := wa.drop ql
        let r := simEval V_L (pairWord x w) ans []
        if wordToBool r.1 && (r.2.1 == List.replicate r.2.1.length false) then
          (r.2.2.map (fun e => modPSlotCount p V_A q_A e.2 e.1)).prod
        else 0 := by
      intro wa hwa
      have hwaLen : wa.length = ql + Q := mem_fixedLenWords.mp hwa
      have hwLen : (wa.take ql).length = ql := by simp [List.length_take, hwaLen]
      dsimp only
      set w := wa.take ql
      set ans := wa.drop ql
      set r := simEval V_L (pairWord x w) ans []
      cases hcond : (wordToBool r.1 && (r.2.1 == List.replicate r.2.1.length false))
      · simp
      · simp only [Bool.true_and, ↓reduceIte]
        obtain ⟨pref, hlog, hnd, _, hAs⟩ := simEval_sound V_L (pairWord x w) ans [] List.nodup_nil
        have hprefEq : r.2.2 = pref := by simpa [r] using hlog
        have hB := hAs (oracleOfLog r.2.2) (oracleOfLog_agrees hnd)
        have hS := hQbound (oracleOfLog r.2.2) w hwLen
        have hlogLenLe : r.2.2.length ≤ Q := by
          have := runProg_queries_length_le_steps V_L (oracleOfLog r.2.2) (pairWord x w)
          rw [hprefEq]; omega
        have hqM : ∀ e ∈ r.2.2, q_A.eval e.2.length ≤ uM.length := by
          intro e he
          have heq : e.2 ∈ (runProg V_L (oracleOfLog r.2.2) (pairWord x w)).queries :=
            hB.2.1 e (hprefEq ▸ he)
          have hylen : e.2.length ≤ Q := Nat.le_trans
            (runProg_mem_queries_length_le_steps V_L (oracleOfLog r.2.2) (pairWord x w) e.2 heq) hS
          have hle := Nat.le_trans (q_A.eval_mono hylen) (PolyBound.le_eval_comp q_A Q_b n)
          simpa [uM, M, M_b] using hle
        have hcard := card_filter_modPLogTailPred hp.one_le V_A q_A uM padTot r.2.2 Q hlogLenLe hqM
        simpa [uM, sw] using hcard
    rw [Finset.sum_congr rfl hinner]
    -- Split `fixedLenWords (ql + Q)` into `fixedLenWords ql × fixedLenWords Q`.
    have hsplitSum : ∀ (F : Word → Word → Nat),
        ∑ wa ∈ fixedLenWords (ql + Q), F (wa.take ql) (wa.drop ql) =
        ∑ w ∈ fixedLenWords ql, ∑ ans ∈ fixedLenWords Q, F w ans := by
      intro F
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun wa _ => (wa.take ql, wa.drop ql))
        (fun wa hwa => by
          have hlen := mem_fixedLenWords.mp hwa
          simp only [Finset.mem_product, mem_fixedLenWords, List.length_take, List.length_drop, hlen]
          exact ⟨by omega, by omega⟩)
        (fun wa₁ _ wa₂ _ heq => by
          have h1 : wa₁.take ql = wa₂.take ql := congrArg Prod.fst heq
          have h2 : wa₁.drop ql = wa₂.drop ql := congrArg Prod.snd heq
          rw [← List.take_append_drop ql wa₁, ← List.take_append_drop ql wa₂, h1, h2])
        (fun s hs => by
          simp only [Finset.mem_product, mem_fixedLenWords] at hs
          refine ⟨s.1 ++ s.2, mem_fixedLenWords.mpr (by simp [hs.1, hs.2]), ?_⟩
          ext
          · simp [← hs.1]
          · simp [← hs.1])
        (fun _ _ => rfl)
    exact hsplitSum (fun w ans =>
      let r := simEval V_L (pairWord x w) ans []
      if wordToBool r.1 && (r.2.1 == List.replicate r.2.1.length false) then
        (r.2.2.map (fun e => modPSlotCount p V_A q_A e.2 e.1)).prod
      else 0)
  rw [hcountEq]
  -- Reduce the outer sum modulo `p` and simplify each inner `ans` sum via `simEval_true_oracle_unique`!
  rw [Finset.sum_nat_mod]
  have hinnerMod : ∀ w ∈ fixedLenWords ql,
      (∑ ans ∈ fixedLenWords Q,
        let r := simEval V_L (pairWord x w) ans []
        if wordToBool r.1 && (r.2.1 == List.replicate r.2.1.length false) then
          (r.2.2.map (fun e => modPSlotCount p V_A q_A e.2 e.1)).prod
        else 0) % p =
      (if acceptsRel V_L A x w = true then 1 else 0) % p := by
    intro w hw
    have hwLen : w.length = ql := mem_fixedLenWords.mp hw
    have hqLeQ : (runProg V_L A (pairWord x w)).queries.length ≤ Q :=
      Nat.le_trans (runProg_queries_length_le_steps V_L A (pairWord x w)) (hQbound A w hwLen)
    obtain ⟨trueAns, log', htaLen, _, hAg', hrun', huniq'⟩ :=
      simEval_true_oracle_unique V_L A (pairWord x w) [] List.nodup_nil (by simp)
    let goodAns : Word := trueAns ++ List.replicate (Q - trueAns.length) false
    have hgoodMem : goodAns ∈ fixedLenWords Q :=
      mem_fixedLenWords.mpr (by simp only [goodAns, List.length_append, List.length_replicate]; omega)
    rw [Finset.sum_nat_mod]
    have htermMod : ∀ ans ∈ fixedLenWords Q,
        (let r := simEval V_L (pairWord x w) ans []
          if wordToBool r.1 && (r.2.1 == List.replicate r.2.1.length false) then
            (r.2.2.map (fun e => modPSlotCount p V_A q_A e.2 e.1)).prod
          else 0) % p =
        if ans = goodAns then (if acceptsRel V_L A x w = true then 1 else 0) else 0 := by
      intro ans hans
      have hansLen : ans.length = Q := mem_fixedLenWords.mp hans
      dsimp only
      set r := simEval V_L (pairWord x w) ans []
      by_cases hAgA : ∀ e ∈ r.2.2, A e.2 = e.1
      · obtain ⟨haEq, hvEq, _⟩ := huniq' ans (by omega) hAgA
        by_cases hzeros : r.2.1 = List.replicate r.2.1.length false
        · have hremLen : r.2.1.length = Q - trueAns.length := by
            have hL := congrArg List.length haEq
            simp only [hansLen, List.length_append] at hL
            change (simEval V_L (pairWord x w) ans []).2.1.length = _; omega
          have hansEq : ans = goodAns := by
            rw [haEq, hzeros, hremLen]
          have hbeq : (r.2.1 == List.replicate r.2.1.length false) = true := beq_iff_eq.mpr hzeros
          simp only [hansEq, ↓reduceIte, hbeq, Bool.and_true, acceptsRel]
          rw [hvEq]
          by_cases hacc : wordToBool (runProg V_L A (pairWord x w)).val = true
          · simp only [hacc, ↓reduceIte]
            rw [list_prod_modPSlotCount_mod hp hAiff r.2.2]
            exact ite_eq_left_iff.mpr fun h => absurd hAgA h
          · simp [hacc]
        · have hbeq : (r.2.1 == List.replicate r.2.1.length false) = false :=
            beq_eq_false_iff_ne.mpr hzeros
          have hne : ans ≠ goodAns := by
            intro heq
            have hrunG := hrun' (List.replicate (Q - trueAns.length) false)
            have hremG : r.2.1 = List.replicate (Q - trueAns.length) false := by
              change (simEval V_L (pairWord x w) ans []).2.1 = _
              rw [heq]; dsimp only [goodAns]; rw [hrunG]
            apply hzeros
            rw [hremG, List.length_replicate]
          simp only [hne, hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_mod]
      · have hne : ans ≠ goodAns := by
          intro heq
          apply hAgA
          change ∀ e ∈ (simEval V_L (pairWord x w) ans []).2.2, A e.2 = e.1
          rw [heq]; dsimp only [goodAns]; rw [hrun']; exact hAg'
        simp only [hne, ↓reduceIte]
        split_ifs
        · rw [list_prod_modPSlotCount_mod hp hAiff r.2.2]
          simp only [hAgA, ↓reduceIte]
        · simp
    rw [Finset.sum_congr rfl htermMod, Finset.sum_ite_eq' (fixedLenWords Q) goodAns]
    simp [hgoodMem]
  rw [Finset.sum_congr rfl hinnerMod, ← Finset.sum_nat_mod]
  congr 1
  simp only [witnessCountRel, ql, n, Finset.sum_boole, Nat.cast_id]

/-- **Papadimitriou–Zachos / Cai–Hemachandra Flagship Theorem 2 (`ch90_parityP_oracle_self_closure`):**
`⊕P^{⊕P} = ⊕P`: any language in `⊕P^A` with `A ∈ ⊕P` belongs to `⊕P` (and conversely every
`L ∈ ⊕P` lies in `⊕P^A` for every oracle `A`). -/
theorem ch90_parityP_oracle_self_closure {A L : Lang} (hA : InParityP A) (hL : InParityPRel A L) :
    InParityP L :=
  ch90_modP_oracle_self_closure Nat.prime_two hA hL

/-- Exact equality characterization `L ∈ ⊕P ↔ ∃ A ∈ ⊕P, L ∈ ⊕P^A`. -/
theorem ch90_parityP_self_closure_iff (L : Lang) :
    InParityP L ↔ ∃ A : Lang, InParityP A ∧ InParityPRel A L :=
  ⟨fun hL => ⟨L, hL, inModP_subset_inModPRel L hL⟩,
   fun ⟨_, hA, hL⟩ => ch90_parityP_oracle_self_closure hA hL⟩

/-- `P^{Mod_p P} = Mod_p P` for every prime `p`. -/
theorem ch90_P_modP_eq_modP {p : Nat} (hp : Nat.Prime p) {A L : Lang}
    (hA : InModP p A) (hL : InPRel A L) : InModP p L :=
  ch90_modP_oracle_self_closure hp hA (inPRel_subset_inModPRel hp.two_le hL)

/-- `P^{⊕P} = ⊕P`: parity polynomial time is closed under deterministic polynomial-time Turing
reductions (`≤_T^p`). -/
theorem ch90_P_parityP_eq_parityP {A L : Lang} (hA : InParityP A) (hL : InPRel A L) :
    InParityP L :=
  ch90_P_modP_eq_modP Nat.prime_two hA hL

/-- **Cai–Hemachandra Flagship Theorem 2 (`ch90_P_fewP_subset_modP`):**
For every prime `p`, `P^{FewP} ⊆ Mod_p P`. -/
theorem ch90_P_fewP_subset_modP {p : Nat} (hp : Nat.Prime p) {A L : Lang}
    (hA : InFewP A) (hL : InPRel A L) : InModP p L :=
  ch90_P_modP_eq_modP hp (ch90_fewP_subset_modP hp hA) hL

/-- For every prime `p`, `Mod_p P^{FewP} = Mod_p P`. -/
theorem ch90_modP_fewP_eq_modP {p : Nat} (hp : Nat.Prime p) {A L : Lang}
    (hA : InFewP A) (hL : InModPRel p A L) : InModP p L :=
  ch90_modP_oracle_self_closure hp (ch90_fewP_subset_modP hp hA) hL

/-- **Cai–Hemachandra Flagship Theorem 2 (`ch90_P_fewP_subset_parityP`):**
`P^{FewP} ⊆ ⊕P`. -/
theorem ch90_P_fewP_subset_parityP {A L : Lang} (hA : InFewP A) (hL : InPRel A L) :
    InParityP L :=
  ch90_P_fewP_subset_modP Nat.prime_two hA hL

/-- **Cai–Hemachandra Flagship Theorem 2 (`ch90_parityP_fewP_eq_parityP`):**
`⊕P^{FewP} = ⊕P`. -/
theorem ch90_parityP_fewP_eq_parityP {A L : Lang} (hA : InFewP A) (hL : InParityPRel A L) :
    InParityP L :=
  ch90_modP_fewP_eq_modP Nat.prime_two hA hL

/-! ## Section 4: Boolean, Ring, Complement, and Polynomial-Time Reduction Closures of `Mod_p P` and `⊕P` -/

/-- `Mod_p P` is closed under complement (`co-Mod_p P = Mod_p P`) for every prime `p`. -/
theorem ch90_modP_closed_compl {p : Nat} (hp : Nat.Prime p) {L : Lang} (hL : InModP p L) :
    InModP p (fun x => !L x) := by
  refine ch90_P_modP_eq_modP hp hL ⟨.notB (.query .id), (PolyBound.linear.scale 4).add (PolyBound.const 4), ?_, ?_⟩
  · intro B z
    simp only [runProg]
    have ha := PolyBound.le_eval_add (PolyBound.linear.scale 4) (PolyBound.const 4) z.length
    simp only [PolyBound.eval_scale, PolyBound.eval_linear, PolyBound.eval_const] at ha; omega
  · intro x; simp [runProg]

/-- `⊕P = co-⊕P`: parity polynomial time is closed under complement. -/
theorem ch90_parityP_closed_compl {L : Lang} (hL : InParityP L) : InParityP (fun x => !L x) :=
  ch90_modP_closed_compl Nat.prime_two hL

/-- `Mod_p P` is closed under intersection (`∧`) for every prime `p` via `#P` multiplication. -/
theorem ch90_modP_closed_and {p : Nat} (hp : Nat.Prime p) {L₁ L₂ : Lang}
    (h₁ : InModP p L₁) (h₂ : InModP p L₂) : InModP p (fun x => L₁ x && L₂ x) := by
  obtain ⟨f₁, hf₁, hL₁⟩ := h₁
  obtain ⟨f₂, hf₂, hL₂⟩ := h₂
  refine ⟨fun x => f₁ x * f₂ x, sharpP_mul hf₁ hf₂, fun x => ?_⟩
  simp only [Bool.and_eq_true, hL₁ x, hL₂ x]
  constructor
  · rintro ⟨h1, h2⟩ h0
    rcases hp.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with d1 | d2
    · exact h1 (Nat.mod_eq_zero_of_dvd d1)
    · exact h2 (Nat.mod_eq_zero_of_dvd d2)
  · intro hne
    refine ⟨fun h0 => hne (by rw [Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod]),
      fun h0 => hne (by rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod])⟩

/-- `⊕P` is closed under intersection (`∧`). -/
theorem ch90_parityP_closed_and {L₁ L₂ : Lang} (h₁ : InParityP L₁) (h₂ : InParityP L₂) :
    InParityP (fun x => L₁ x && L₂ x) :=
  ch90_modP_closed_and Nat.prime_two h₁ h₂

/-- `Mod_p P` is closed under union (`∨`) for every prime `p` (De Morgan via complement and `∧`). -/
theorem ch90_modP_closed_or {p : Nat} (hp : Nat.Prime p) {L₁ L₂ : Lang}
    (h₁ : InModP p L₁) (h₂ : InModP p L₂) : InModP p (fun x => L₁ x || L₂ x) := by
  have h := ch90_modP_closed_compl hp
    (ch90_modP_closed_and hp (ch90_modP_closed_compl hp h₁) (ch90_modP_closed_compl hp h₂))
  have heq : (fun x => !(!L₁ x && !L₂ x)) = (fun x => L₁ x || L₂ x) := by
    funext x; cases L₁ x <;> cases L₂ x <;> rfl
  rwa [heq] at h

/-- `⊕P` is closed under union (`∨`). -/
theorem ch90_parityP_closed_or {L₁ L₂ : Lang} (h₁ : InParityP L₁) (h₂ : InParityP L₂) :
    InParityP (fun x => L₁ x || L₂ x) :=
  ch90_modP_closed_or Nat.prime_two h₁ h₂

/-- `⊕P` is closed under symmetric difference / XOR (`xor`). -/
theorem ch90_parityP_closed_xor {L₁ L₂ : Lang} (h₁ : InParityP L₁) (h₂ : InParityP L₂) :
    InParityP (fun x => xor (L₁ x) (L₂ x)) := by
  obtain ⟨f₁, hf₁, hL₁⟩ := (inParityP_iff_odd L₁).mp h₁
  obtain ⟨f₂, hf₂, hL₂⟩ := (inParityP_iff_odd L₂).mp h₂
  refine (inParityP_iff_odd _).mpr ⟨fun x => f₁ x + f₂ x, sharpP_add hf₁ hf₂, fun x => ?_⟩
  have h1 := hL₁ x; have h2 := hL₂ x
  cases hL1 : L₁ x <;> cases hL2 : L₂ x <;> (rw [hL1] at h1; rw [hL2] at h2; simp at h1 h2 ⊢; omega)

/-- Polynomial-time many-one reducibility (`L₁ ≤_m^p L₂`): there exists an oracle-free
polynomial-time `OracleProg` `F` with `L₁ x = L₂ (F x)`. -/
def PolyManyOneRed (L₁ L₂ : Lang) : Prop :=
  ∃ (F : OracleProg) (T : PolyBound),
    PolyTimeProg F T ∧ ∀ x : Word, L₁ x = L₂ (runProg F emptyOracle x).val

/-- `Mod_p P` is closed downward under polynomial-time many-one reductions (`≤_m^p`) for every
prime `p`. -/
theorem ch90_modP_closed_manyOne {p : Nat} (hp : Nat.Prime p) {L₁ L₂ : Lang}
    (hred : PolyManyOneRed L₁ L₂) (h₂ : InModP p L₂) : InModP p L₁ := by
  obtain ⟨F, TF, hF, hFeq⟩ := hred
  refine ch90_P_modP_eq_modP hp h₂ ⟨.query F, (TF.scale 2).add (PolyBound.const 2), ?_, ?_⟩
  · intro B z
    simp only [runProg]
    have hOF := runProg_eq_of_isOracleFree F hF.1 B emptyOracle z
    have hS : (runProg F B z).steps ≤ TF.eval z.length := by rw [hOF.1]; exact hF.2 z
    have hV : (runProg F B z).val.length ≤ (runProg F B z).steps := runProg_val_length_le_steps F B z
    have ha := PolyBound.le_eval_add (TF.scale 2) (PolyBound.const 2) z.length
    simp only [PolyBound.eval_scale, PolyBound.eval_const] at ha; omega
  · intro x
    simp only [runProg, wordToBool_singleton]
    rw [congrArg ProgResult.val (runProg_eq_of_isOracleFree F hF.1 L₂ emptyOracle x).1, ← hFeq x]

/-- `⊕P` is closed downward under polynomial-time many-one reductions (`≤_m^p`). -/
theorem ch90_parityP_closed_manyOne {L₁ L₂ : Lang} (hred : PolyManyOneRed L₁ L₂)
    (h₂ : InParityP L₂) : InParityP L₁ :=
  ch90_modP_closed_manyOne Nat.prime_two hred h₂

end PNP.CH90FewPInParityPAndClosureCore
