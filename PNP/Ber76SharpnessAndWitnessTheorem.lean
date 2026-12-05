/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Ber76CompleteSetStructureCore

/-!
# Berman (1976): Sharpness Contrasts and Executable Witnesses

This module establishes the three structural sharpness theorems complementing the flagship
results of Leonard Berman (1976), *"On the structure of complete sets: Almost everywhere
complexity and infinitely often speedup"*, *17th Annual IEEE Symposium on Foundations of
Computer Science (FOCS '76)*, pp. 76–80 (`doi:10.1109/sfcs.1976.22`), together with
kernel-checked (`decide`) finite witnesses:

1. **Essentiality of Length-Increasing Reductions (`ber76_non_length_increasing_fails_inversion`):**
   - For any `L ∈ E \ P` (instantiated unconditionally by `ber76TwoTTLang`), constructs a
     polynomial-time many-one reduction `f` from `0^*` (`allFalseLang`) to the graph language
     `graphLang L ∈ E \ P` that is injective on `0^*` but exponentially shrinking
     (`2 ^ ((f 0^k).length - 1) ≤ k + 1`, hence `(f 0^k).length < k` for all `k ≥ 4`).
   - Proves that the exact tally image `{ y | ∃ k, f 0^k = y } = graphLang L` is infinite yet
     NOT in `P`, while the bounded length-increasing inversion `tallyImage f` is finite and
     misses infinitely many range elements.
2. **One-Query vs. Two-Query Completeness Separation Inside `E`
   (`ber76_many_one_vs_two_tt_immunity_sep`):**
   - Separates `≤_m^p`-completeness from `≤_{2-tt}^p`-completeness inside `E` via immunity and
     almost-everywhere complexity: every `≤_m^p`-complete set in `E` fails `P`-immunity and
     admits `i.o.` polynomial speedup, whereas `ber76TwoTTLang` is `≤_{2-tt}^p`-complete for `E`
     yet `DTIME(2^n)`-bi-immune, `P`-bi-immune, and `a.e.` polynomial-time hard.
   - Exhibited directly on the canonical pair `(univELang, ber76TwoTTLang)`:
     `univELang ≤_{2-tt}^p ber76TwoTTLang` while `¬ (univELang ≤_m^p ber76TwoTTLang)`.
3. **Non-Complete `P`-Bi-Immune Sets in `E` (`ber76_e_contains_p_bi_immune_not_m_complete`):**
   - Proves that `E` contains `DTIME(2^n)`-bi-immune / `P`-bi-immune / `a.e.`-hard languages,
     and that no `P`-immune or `a.e.`-hard language in `E` can be `≤_m^p`-hard for `E`.
4. **Executable `decide` Witnesses (`Section 4`):**
   - Five finite witnesses verified purely by `decide`, covering bounded tally inversion on
     `Fin 8`, Berman's collision/shrink detector on lengths `1..4`, two-query XOR mask recovery
     over `{0, 1}^3`, bounded easy-subset density gap on prefix cubes, and bounded inversion
     failure for a non-length-increasing tally map.
-/

set_option autoImplicit false

namespace PNP.Ber76

/-! ## Section 1: Essentiality of Length-Increasing Reductions for `f(0^*) ∈ P` -/

/-- Graph language of a decision language `L`: accepts `b :: u` iff `b = L u`, and rejects `[]`. -/
def graphLang (L : Lang) : Lang
  | [] => false
  | b :: u => b == L u

/-- `graphLang L` is in `E` whenever `L` is in `E`. -/
theorem graphLang_inE {L : Lang} (hL : InE L) : InE (graphLang L) := by
  rcases hL with ⟨c, pL, hpL⟩
  let pG : WordProg :=
    .ite (.isNil (.var 0)) (.const [])
      (.eqWord (.headIsTrue (.var 0)) (.call pL (.tail (.var 0))))
  refine ⟨c + 3, pG, fun w => ?_⟩
  have hisnil := evalBound_isNil (evalBound_var [w] 0)
  simp only [List.getElem?_cons_zero, Option.getD_some] at hisnil
  cases w with
  | nil =>
    have hb := evalBound_ite (t := .const [])
      (f := .eqWord (.headIsTrue (.var 0)) (.call pL (.tail (.var 0))))
      hisnil (by simpa [boolToWord] using evalBound_const [[]] [])
    have hpos : 8 ≤ expLinBound (c + 3) 0 := by
      simp only [expLinBound]
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ ((c + 3) * 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact (hb.mono (by simp; omega)).to_evalWordProg
  | cons b u =>
    have hhead : EvalBound (.headIsTrue (.var 0)) [b :: u] (boolToWord b) (1 + 1) := by
      have hv : headIsTrueFn (b :: u) = boolToWord b := by cases b <;> rfl
      simpa [hv] using evalBound_headIsTrue (evalBound_var [b :: u] 0)
    have htail : EvalBound (.tail (.var 0)) [b :: u] u (1 + 1) := by
      simpa using evalBound_tail (evalBound_var [b :: u] 0)
    have hcall := evalBound_call htail (evalBound_of_evalWordProg (hpL u))
    have heq := evalBound_eqWord hhead hcall
    have hbool : (boolToWord b == boolToWord (L u)) = (b == L u) := by
      cases b <;> cases L u <;> rfl
    rw [hbool] at heq
    have hb1 := boolToWord_length_le b
    have hb2 := boolToWord_length_le (L u)
    have hmon_u : expLinBound c u.length ≤ expLinBound c (b :: u).length :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left c (by simp))
    have hbound_cons : expLinBound c (b :: u).length + 32 ≤ expLinBound (c + 3) (b :: u).length := by
      simp only [expLinBound]
      have hsum : (c + 3) * ((b :: u).length + 1) =
          c * ((b :: u).length + 1) + 3 * ((b :: u).length + 1) := by ring
      rw [hsum, pow_add]
      have h64 : 64 ≤ 2 ^ (3 * ((b :: u).length + 1)) := by
        calc 64 = 2 ^ 6 := by decide
          _ ≤ 2 ^ (3 * ((b :: u).length + 1)) := Nat.pow_le_pow_right (by omega) (by simp; omega)
      have h1' : 1 ≤ 2 ^ (c * ((b :: u).length + 1)) := Nat.one_le_two_pow
      nlinarith
    have hite : EvalBound pG [b :: u] (boolToWord (b == L u)) (expLinBound (c + 3) (b :: u).length) :=
      evalBound_ite_false_mono hisnil (by simp [boolToWord]) heq (by omega)
    exact hite.to_evalWordProg

/-- If `L ∉ P`, then `graphLang L ∉ P`. -/
theorem graphLang_not_inP {L : Lang} (hnotP : ¬ InP L) : ¬ InP (graphLang L) := by
  intro hGP
  apply hnotP
  have hpre : InP (fun u => graphLang L (true :: u)) :=
    inP_preimage_polyFn hGP (polyFn_consBit true polyFn_id)
  have heq : (fun u => graphLang L (true :: u)) = L := by
    funext u; simp only [graphLang]; cases L u <;> rfl
  rwa [heq] at hpre

/-- `ber76TwoTTLang` does not belong to `P` (immediate from its `P`-bi-immunity). -/
theorem ber76TwoTTLang_not_inP : ¬ InP ber76TwoTTLang := by
  intro hP
  exact ber76TwoTTLang_isPBiImmune.1.1 (ber76TwoTTLang_isPBiImmune.1.2 ber76TwoTTLang hP (fun _ h => h))

/-- Every `natToWord k` satisfies `2 ^ (natToWord k).length ≤ k + 1`. -/
theorem two_pow_natToWord_length_le (k : Nat) : 2 ^ (natToWord k).length ≤ k + 1 := by
  have hwn : wordToNat (natToWord k) = k := wordToNat_natToWord k
  unfold wordToNat at hwn
  have h1 : 1 ≤ 2 ^ (natToWord k).length := Nat.one_le_two_pow
  omega

/-- Every `natToWord k` satisfies `(natToWord k).length ≤ k`. -/
theorem natToWord_length_le (k : Nat) : (natToWord k).length ≤ k := by
  have h1 := add_one_le_two_pow (natToWord k).length
  have h2 := two_pow_natToWord_length_le k
  omega

/-- For `m ≥ 3`, `m + 3 ≤ 2 ^ m`. -/
theorem add_three_le_two_pow {m : Nat} (hm : 3 ≤ m) : m + 3 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h3 : 3 ≤ m
    · have := ih h3
      rw [pow_succ]; omega
    · have hm2 : m = 2 := by omega
      subst hm2; decide

/-- For all `k ≥ 3`, `(natToWord k).length + 1 ≤ k`. -/
theorem natToWord_length_add_one_le {k : Nat} (hk : 3 ≤ k) : (natToWord k).length + 1 ≤ k := by
  have hpow := two_pow_natToWord_length_le k
  by_cases hm : 3 ≤ (natToWord k).length
  · have := add_three_le_two_pow hm; omega
  · have hlt : (natToWord k).length ≤ 2 := by omega
    omega

/-- For all `k ≥ 4`, `(natToWord k).length + 1 < k`. -/
theorem natToWord_length_add_one_lt {k : Nat} (hk : 4 ≤ k) : (natToWord k).length + 1 < k := by
  have hpow := two_pow_natToWord_length_le k
  by_cases hm : 3 ≤ (natToWord k).length
  · have := add_three_le_two_pow hm; omega
  · have hlt : (natToWord k).length ≤ 2 := by omega
    omega

/-- Non-length-increasing tally-padded projection of a language `L`: maps `0^k` to
`L (natToWord k) :: natToWord k` and all non-tally words to `[]`. -/
def tallyShrinkMap (L : Lang) (w : Word) : Word :=
  if allFalseLang w then L (natToWord w.length) :: natToWord w.length else []

/-- Concrete `WordProg` computing `tallyShrinkMap L` in polynomial time given a `P`-decider `paf`
for `0^*` and an `E`-decider `pL` for `L` running in `expLinBound c`. -/
def tallyShrinkProg (paf pL : WordProg) (c : Nat) : WordProg :=
  .ite paf
    (.letIn (.loop (.var 0) (.const []) (.nextWord (.var 0)))
      (.ite (.eqWord (.sim (.const (encodeProg pL)) (.var 0)
            (.call (polyUnaryProg (2 ^ c) c) (.var 1)))
          (.const [true, true]))
        (.consBit true (.var 0))
        (.consBit false (.var 0))))
    (.const [])

/-- For any `L ∈ E`, `tallyShrinkMap L` is polynomial-time computable (`PolyFn`). -/
theorem tallyShrinkMap_polyFn {L : Lang} (hL : InE L) : PolyFn (tallyShrinkMap L) := by
  rcases hL with ⟨c, pL, hpL⟩
  rcases polyUnaryProg_computes (2 ^ c) c with ⟨cp, dp, hcp⟩
  rcases allFalseLang_inP with ⟨caf, daf, paf, hpaf⟩
  set dM := max (max daf (max dp c)) 2
  refine ⟨tallyShrinkProg paf pL c, caf + cp + 2 ^ c + 2 * (encodeProg pL).length + 40, dM, fun w => ?_⟩
  have hcond : EvalBound paf [w] (boolToWord (allFalseLang w)) (polyBound caf daf w.length) :=
    evalBound_of_evalWordProg (hpaf w)
  set n := w.length + 1
  have hn1 : 1 ≤ n := by omega
  have h0 : 1 ≤ n ^ dM := Nat.one_le_pow _ n hn1
  have hd_af : n ^ daf ≤ n ^ dM :=
    Nat.pow_le_pow_right hn1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  have hd_p : n ^ dp ≤ n ^ dM :=
    Nat.pow_le_pow_right hn1
      (Nat.le_trans (Nat.le_trans (Nat.le_max_left dp c) (Nat.le_max_right daf _)) (Nat.le_max_left _ _))
  have hd_c : n ^ c ≤ n ^ dM :=
    Nat.pow_le_pow_right hn1
      (Nat.le_trans (Nat.le_trans (Nat.le_max_right dp c) (Nat.le_max_right daf _)) (Nat.le_max_left _ _))
  have hd_2 : n ^ 2 ≤ n ^ dM := Nat.pow_le_pow_right hn1 (Nat.le_max_right _ _)
  have hd_1 : n ≤ n ^ dM := by
    calc n = n ^ 1 := by simp
      _ ≤ n ^ 2 := Nat.pow_le_pow_right hn1 (by omega)
      _ ≤ n ^ dM := hd_2
  have hn_eq : w.length + 1 = n := rfl
  have hwl_le : w.length ≤ n := by omega
  have hm_af : caf * n ^ daf ≤ caf * n ^ dM := Nat.mul_le_mul_left caf hd_af
  have hm_p : cp * n ^ dp ≤ cp * n ^ dM := Nat.mul_le_mul_left cp hd_p
  have hm_c : 2 ^ c * n ^ c ≤ 2 ^ c * n ^ dM := Nat.mul_le_mul_left (2 ^ c) hd_c
  have hm_e : 2 * (encodeProg pL).length ≤ (2 * (encodeProg pL).length) * n ^ dM :=
    Nat.le_mul_of_pos_right _ h0
  cases haf : allFalseLang w with
  | false =>
    have hval : tallyShrinkMap L w = [] := by simp [tallyShrinkMap, haf]
    rw [hval]
    have hite : EvalBound (tallyShrinkProg paf pL c) [w] []
        (polyBound (caf + cp + 2 ^ c + 2 * (encodeProg pL).length + 40) dM w.length) :=
      evalBound_ite_false_mono hcond (by simp [haf, boolToWord]) (evalBound_const [w] [])
        (by
          simp only [polyBound, List.length_nil, hn_eq]
          have hdist : (caf + cp + 2 ^ c + 2 * (encodeProg pL).length + 40) * n ^ dM =
              caf * n ^ dM + cp * n ^ dM + 2 ^ c * n ^ dM +
                (2 * (encodeProg pL).length) * n ^ dM + 40 * n ^ dM := by ring
          rw [hdist]
          omega)
    exact hite.to_evalWordProg
  | true =>
    have hval : tallyShrinkMap L w = L (natToWord w.length) :: natToWord w.length := by
      simp [tallyShrinkMap, haf]
    rw [hval]
    set u := natToWord w.length
    have hu_len : u.length ≤ w.length := natToWord_length_le w.length
    have hloop : EvalBound (.loop (.var 0) (.const []) (.nextWord (.var 0))) [w] u
        (1 + 1 + w.length * (w.length + 2) + 1) := by
      let acc : Nat → Word := natToWord
      have hstep : ∀ i < w.length,
          EvalBound (.nextWord (.var 0)) (acc i :: List.replicate i false :: [w]) (acc (i + 1))
            (w.length + 2) := by
        intro i hi
        have h1 := evalBound_nextWord (evalBound_var (acc i :: List.replicate i false :: [w]) 0)
        simp only [List.getElem?_cons_zero, Option.getD_some] at h1
        have hlen_i : (acc i).length ≤ i := natToWord_length_le i
        exact (h1.cast_val rfl).mono (by omega)
      have h1 := evalBound_loop acc (evalBound_var [w] 0)
        (by simpa [acc, natToWord] using evalBound_const [w] [])
        (by simpa using hstep)
      simpa [acc, u] using h1
    set env1 : List Word := [u, w]
    have hcall_bud : EvalBound (.call (polyUnaryProg (2 ^ c) c) (.var 1)) env1
        (List.replicate (polyBound (2 ^ c) c w.length) false)
        (1 + polyBound cp dp w.length + 1) := by
      simpa [env1] using evalBound_call (evalBound_var env1 1) (evalBound_of_evalWordProg (hcp w))
    have hexp_le : expLinBound c u.length ≤ polyBound (2 ^ c) c w.length := by
      simp only [expLinBound, polyBound]
      have hpow_u : 2 ^ (u.length + 1) ≤ 2 * (w.length + 1) := by
        have h2u : 2 ^ u.length ≤ w.length + 1 := two_pow_natToWord_length_le w.length
        rw [pow_succ]; omega
      calc 2 ^ (c * (u.length + 1))
          = (2 ^ (u.length + 1)) ^ c := by rw [← pow_mul, Nat.mul_comm]
        _ ≤ (2 * (w.length + 1)) ^ c := Nat.pow_le_pow_left hpow_u c
        _ = 2 ^ c * (w.length + 1) ^ c := Nat.mul_pow 2 (w.length + 1) c
    have hev_L : evalWordProg pL u (polyBound (2 ^ c) c w.length) = some (boolToWord (L u)) :=
      evalWordProg_fuel_mono (hpL u) hexp_le
    have hsim := evalBound_sim (evalBound_const env1 (encodeProg pL))
      (evalBound_var env1 0) hcall_bud
    simp only [env1, List.getElem?_cons_zero, Option.getD_some, decodeProg_encodeProg,
      List.length_replicate, hev_L] at hsim
    have heq := evalBound_eqWord hsim (evalBound_const env1 [true, true])
    have hbeq : ((true :: boolToWord (L u)) == [true, true]) = L u := by
      cases L u <;> rfl
    rw [hbeq] at heq
    have hsim_len : (true :: boolToWord (L u)).length ≤ 2 := by
      have := boolToWord_length_le (L u); simp; omega
    have hbr : EvalBound
        (.ite (.eqWord (.sim (.const (encodeProg pL)) (.var 0)
              (.call (polyUnaryProg (2 ^ c) c) (.var 1)))
            (.const [true, true]))
          (.consBit true (.var 0)) (.consBit false (.var 0)))
        env1 (L u :: u)
        (2 * (encodeProg pL).length + polyBound cp dp w.length + polyBound (2 ^ c) c w.length +
          w.length + 24) := by
      cases hLu : L u with
      | true =>
        have hc := evalBound_consBit (b := true) (evalBound_var env1 0)
        exact evalBound_ite_true_mono heq (by simp [hLu, boolToWord])
          (by simpa [env1] using hc) (by simp only [List.length_cons, List.length_nil] at hsim_len ⊢; omega)
      | false =>
        have hc := evalBound_consBit (b := false) (evalBound_var env1 0)
        exact evalBound_ite_false_mono heq (by simp [hLu, boolToWord])
          (by simpa [env1] using hc) (by simp only [List.length_cons, List.length_nil] at hsim_len ⊢; omega)
    have hlet := evalBound_letIn hloop hbr
    have hwsq : w.length * (w.length + 2) ≤ n ^ 2 := by
      have : w.length * (w.length + 2) ≤ (w.length + 1) * (w.length + 1) := by nlinarith
      simpa [n, sq] using this
    have hite : EvalBound (tallyShrinkProg paf pL c) [w] (L u :: u)
        (polyBound (caf + cp + 2 ^ c + 2 * (encodeProg pL).length + 40) dM w.length) :=
      evalBound_ite_true_mono hcond (by simp [haf, boolToWord]) hlet
        (by
          simp only [polyBound, hn_eq]
          have hdist : (caf + cp + 2 ^ c + 2 * (encodeProg pL).length + 40) * n ^ dM =
              caf * n ^ dM + cp * n ^ dM + 2 ^ c * n ^ dM +
                (2 * (encodeProg pL).length) * n ^ dM + 40 * n ^ dM := by ring
          rw [hdist]
          omega)
    exact hite.to_evalWordProg

/-- **Sharpness Theorem 1 (General Form — Non-Length-Increasing Reductions Break Tally Inversion):**
For every language `L ∈ E \ P`, `f := tallyShrinkMap L` is a polynomial-time many-one reduction
from `0^*` (`allFalseLang`) to `graphLang L ∈ E \ P` that is injective on `0^*`, strictly shrinks
every `0^k` with `k ≥ 4`, has an infinite non-`P` exact tally range (`graphLang L`), and makes the
bounded length-increasing inverter `tallyImage f` finite (missing infinitely many range words). -/
theorem ber76_non_length_increasing_fails_inversion_of_inE_not_inP {L : Lang}
    (hE : InE L) (hnotP : ¬ InP L) :
    let K := graphLang L
    let f := tallyShrinkMap L
    InE K ∧ ¬ InP K ∧
    PolyFn f ∧
    (∀ w : Word, allFalseLang w = K (f w)) ∧
    Function.Injective (fun k : Nat => f (List.replicate k false)) ∧
    (∀ k : Nat, 4 ≤ k → (f (List.replicate k false)).length < k) ∧
    (∀ y : Word, K y = true ↔ ∃ k : Nat, f (List.replicate k false) = y) ∧
    {y : Word | K y = true}.Infinite ∧
    {y : Word | tallyImage f y = true}.Finite ∧
    {y : Word | (∃ k : Nat, f (List.replicate k false) = y) ∧ tallyImage f y = false}.Infinite := by
  intro K f
  have hKE : InE K := graphLang_inE hE
  have hKnotP : ¬ InP K := graphLang_not_inP hnotP
  have hfP : PolyFn f := tallyShrinkMap_polyFn hE
  have hred : ∀ w : Word, allFalseLang w = K (f w) := by
    intro w
    cases haf : allFalseLang w with
    | false => simp [f, K, tallyShrinkMap, haf, graphLang]
    | true => simp [f, K, tallyShrinkMap, haf, graphLang]
  have hinj : Function.Injective (fun k : Nat => f (List.replicate k false)) := by
    intro k₁ k₂ h
    simp only [f, tallyShrinkMap, allFalseLang_replicate, ↓reduceIte, List.length_replicate,
      List.cons.injEq] at h
    exact natToWord_injective h.2
  have hshrink : ∀ k : Nat, 4 ≤ k → (f (List.replicate k false)).length < k := by
    intro k hk
    simp only [f, tallyShrinkMap, allFalseLang_replicate, ↓reduceIte, List.length_replicate,
      List.length_cons]
    exact natToWord_length_add_one_lt hk
  have hrange : ∀ y : Word, K y = true ↔ ∃ k : Nat, f (List.replicate k false) = y := by
    intro y
    constructor
    · intro hy
      cases y with
      | nil => simp [K, graphLang] at hy
      | cons b u =>
        simp only [K, graphLang, beq_iff_eq] at hy
        refine ⟨wordToNat u, ?_⟩
        simp [f, tallyShrinkMap, hy]
    · rintro ⟨k, rfl⟩
      rw [← hred (List.replicate k false), allFalseLang_replicate]
  have hKinf : {y : Word | K y = true}.Infinite := by
    rw [set_infinite_iff_unbounded]
    intro N
    refine ⟨L (List.replicate N false) :: List.replicate N false, ?_, by simp⟩
    change K (L (List.replicate N false) :: List.replicate N false) = true
    simp [K, graphLang]
  have hti_fin : {y : Word | tallyImage f y = true}.Finite := by
    apply set_finite_of_length_bounded 3
    intro y hy
    change tallyImage f y = true at hy
    rcases (tallyImage_iff f y).mp hy with ⟨k, hk_lt, hfk⟩
    have hfk_len : y.length = (natToWord k).length + 1 := by
      rw [← hfk]
      simp [f, tallyShrinkMap]
    by_cases hk3 : 3 ≤ k
    · have := natToWord_length_add_one_le hk3; omega
    · have hk2 : k ≤ 2 := by omega
      have := natToWord_length_le k; omega
  have hmiss_inf :
      {y : Word | (∃ k : Nat, f (List.replicate k false) = y) ∧ tallyImage f y = false}.Infinite := by
    rw [set_infinite_iff_unbounded]
    intro N
    set u := List.replicate (max N 3) false
    set k := wordToNat u
    have hk3 : 3 ≤ k := by
      have h1 : u.length ≤ 2 ^ u.length - 1 := by have := add_one_le_two_pow u.length; omega
      have h2 : 2 ^ u.length - 1 ≤ wordToNat u := Nat.le_add_right _ _
      have hlen_u : u.length = max N 3 := List.length_replicate
      omega
    refine ⟨f (List.replicate k false), ⟨⟨k, rfl⟩, ?_⟩, ?_⟩
    · by_contra hne
      have ht : tallyImage f (f (List.replicate k false)) = true := by
        cases h : tallyImage f (f (List.replicate k false)) <;> simp_all
      rcases (tallyImage_iff f _).mp ht with ⟨j, hj_lt, hfj⟩
      have hjk : j = k := hinj hfj
      subst hjk
      simp only [f, tallyShrinkMap, allFalseLang_replicate, ↓reduceIte, List.length_replicate,
        List.length_cons] at hj_lt
      have := natToWord_length_add_one_le hk3; omega
    · simp only [f, tallyShrinkMap, allFalseLang_replicate, ↓reduceIte, List.length_replicate,
        List.length_cons, k, natToWord_wordToNat, u, List.length_replicate]
      omega
  exact ⟨hKE, hKnotP, hfP, hred, hinj, hshrink, hrange, hKinf, hti_fin, hmiss_inf⟩

/-- **Sharpness Theorem 1 (Unconditional):**
There exist a language `K ∈ E \ P` and a polynomial-time many-one reduction `f` from `0^*`
to `K` that is injective on `0^*` yet non-length-increasing (`|f(0^k)| < k` for `k ≥ 4`),
whose exact range `f(0^*) = K` is infinite and NOT in `P`, while the bounded length-increasing
inverter `tallyImage f` is finite and misses infinitely many words in `f(0^*)`. -/
theorem ber76_non_length_increasing_fails_inversion :
    ∃ (K : Lang) (f : Word → Word),
      InE K ∧ ¬ InP K ∧
      PolyFn f ∧
      (∀ w : Word, allFalseLang w = K (f w)) ∧
      Function.Injective (fun k : Nat => f (List.replicate k false)) ∧
      (∀ k : Nat, 4 ≤ k → (f (List.replicate k false)).length < k) ∧
      (∀ y : Word, K y = true ↔ ∃ k : Nat, f (List.replicate k false) = y) ∧
      {y : Word | K y = true}.Infinite ∧
      {y : Word | tallyImage f y = true}.Finite ∧
      {y : Word | (∃ k : Nat, f (List.replicate k false) = y) ∧ tallyImage f y = false}.Infinite :=
  ⟨graphLang ber76TwoTTLang, tallyShrinkMap ber76TwoTTLang,
    ber76_non_length_increasing_fails_inversion_of_inE_not_inP
      ber76TwoTTLang_inE ber76TwoTTLang_not_inP⟩

/-! ## Section 2: `≤_m^p` vs. `≤_{2-tt}^p` Immunity Separation Inside `E` -/

/-- Every `≤_m^p`-complete set for `E` is also `≤_{2-tt}^p`-complete for `E`. -/
theorem isMCompleteE_imp_isTwoTTCompleteE {K : Lang} (hK : IsMCompleteE K) :
    IsTwoTTCompleteE K :=
  ⟨hK.1, fun A hA => polyManyOneRed_imp_twoTT (hK.2 A hA)⟩

/-- **Sharpness Theorem 2 (`≤_m^p` vs. `≤_{2-tt}^p` Inside `E`):**
Inside `E`, `1`-query (`≤_m^p`) completeness and `2`-query (`≤_{2-tt}^p`) completeness
strictly separate `i.o.`-easiness from `a.e.`-hardness:
1. Every `≤_m^p`-complete set for `E` is `≤_{2-tt}^p`-complete, fails `P`-immunity and
   `P`-bi-immunity, admits `i.o.` polynomial speedup, and is NOT `a.e.` polynomial hard;
2. `ber76TwoTTLang` is `≤_{2-tt}^p`-complete for `E`, yet IS `DTIME(2^n)`-bi-immune,
   `P`-bi-immune, and `a.e.` polynomial hard (`¬ IsMCompleteE ber76TwoTTLang`);
3. Explicitly on the canonical pair `(univELang, ber76TwoTTLang)` in `E`:
   `univELang ≤_{2-tt}^p ber76TwoTTLang` whereas `¬ (univELang ≤_m^p ber76TwoTTLang)`. -/
theorem ber76_many_one_vs_two_tt_immunity_sep :
    (∀ K : Lang, IsMCompleteE K →
      IsTwoTTCompleteE K ∧ ¬ IsPImmune K ∧ ¬ IsPBiImmune K ∧
        HasPolyIOSpeedup K ∧ ¬ IsPolyHardAE K) ∧
    (∃ B : Lang, IsTwoTTCompleteE B ∧ IsDTIMEBiImmune (fun n => 2 ^ n) B ∧
      IsPBiImmune B ∧ IsPolyHardAE B ∧ ¬ IsMCompleteE B) ∧
    (PolyTwoTTRed univELang ber76TwoTTLang ∧ ¬ PolyManyOneRed univELang ber76TwoTTLang) := by
  refine ⟨fun K hK => ?_, ber76_two_tt_complete_e_bi_immune,
    ber76TwoTTLang_isTwoTTCompleteE.2 univELang univELang_inE, fun hred => ?_⟩
  · rcases ber76_complete_e_not_p_immune_and_io_easy hK with
      ⟨_, _, hnot_imm, _, hnot_bi, hio, hnot_ae⟩
    exact ⟨isMCompleteE_imp_isTwoTTCompleteE hK, hnot_imm, hnot_bi, hio, hnot_ae⟩
  · have hmc : IsMCompleteE ber76TwoTTLang :=
      ⟨ber76TwoTTLang_inE, fun A hA => polyManyOneRed_trans (univELang_isMCompleteE.2 A hA) hred⟩
    rcases ber76_complete_e_not_p_immune_and_io_easy hmc with ⟨_, _, _, _, hnot_bi, _, _⟩
    exact hnot_bi ber76TwoTTLang_isPBiImmune

/-! ## Section 3: Non-Complete `P`-Bi-Immune Sets in `E` -/

/-- No `P`-immune language in `E` can be `≤_m^p`-hard for `E`. -/
theorem not_isMHardE_of_inE_isPImmune {L : Lang} (hE : InE L) (himm : IsPImmune L) :
    ¬ IsMHardE L := by
  intro hhard
  rcases ber76_complete_e_not_p_immune_and_io_easy ⟨hE, hhard⟩ with ⟨_, _, hnot_imm, _, _, _, _⟩
  exact hnot_imm himm

/-- No almost-everywhere polynomial-time hard language in `E` can be `≤_m^p`-hard for `E`. -/
theorem not_isMHardE_of_inE_isPolyHardAE {L : Lang} (hE : InE L) (hae : IsPolyHardAE L) :
    ¬ IsMHardE L := by
  intro hhard
  rcases ber76_complete_e_not_p_immune_and_io_easy ⟨hE, hhard⟩ with ⟨_, _, _, _, _, _, hnot_ae⟩
  exact hnot_ae hae

/-- **Sharpness Theorem 3 (`E` Contains `P`-Bi-Immune Languages, None `≤_m^p`-Complete):**
`E` contains a language that is `DTIME(2^n)`-bi-immune, `P`-bi-immune, and almost-everywhere
polynomial-time hard, and by Berman (1976) no `P`-immune (nor `a.e.`-hard) language in `E`
can be `≤_m^p`-hard or `≤_m^p`-complete for `E`. -/
theorem ber76_e_contains_p_bi_immune_not_m_complete :
    (∃ L : Lang, InE L ∧ IsDTIMEBiImmune (fun n => 2 ^ n) L ∧
      IsPBiImmune L ∧ IsPolyHardAE L ∧ ¬ IsMHardE L ∧ ¬ IsMCompleteE L) ∧
    (∀ L : Lang, InE L → IsPImmune L → ¬ IsMHardE L) ∧
    (∀ L : Lang, InE L → IsPolyHardAE L → ¬ IsMHardE L) := by
  refine ⟨⟨ber76TwoTTLang, ber76TwoTTLang_inE, ber76TwoTTLang_isDTIMEExpBiImmune,
    ber76TwoTTLang_isPBiImmune, isPBiImmune_imp_isPolyHardAE ber76TwoTTLang_isPBiImmune,
    not_isMHardE_of_inE_isPImmune ber76TwoTTLang_inE ber76TwoTTLang_isPBiImmune.1,
    fun hmc => not_isMHardE_of_inE_isPImmune ber76TwoTTLang_inE ber76TwoTTLang_isPBiImmune.1 hmc.2⟩,
    fun _ hE himm => not_isMHardE_of_inE_isPImmune hE himm,
    fun _ hE hae => not_isMHardE_of_inE_isPolyHardAE hE hae⟩

/-! ## Section 4: Executable `decide` Witnesses -/

/-- Sample strictly length-increasing tally map `f_li(x) = true :: x ++ [true]`. -/
def sampleLITallyFn (x : Word) : Word := true :: x ++ [true]

/-- Finite list of all `2^k` binary words of exact length `k`. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | k + 1 => (wordsOfLen k).map (false :: ·) ++ (wordsOfLen k).map (true :: ·)

/-- Finite list of all binary words of length `≤ m`. -/
def wordsUpTo : Nat → List Word
  | 0 => [[]]
  | m + 1 => wordsUpTo m ++ wordsOfLen (m + 1)

/-- **Executable Witness 1 (Length-Increasing Tally Inversion on `Fin 8`):**
For `sampleLITallyFn`, `tallyImage sampleLITallyFn` accepts every image `sampleLITallyFn (0^k)`
for `k ∈ Fin 8` and rejects every non-image word of length `≤ 4`. -/
theorem ber76_witness_tally_range_fin8 :
    (∀ k : Fin 8, tallyImage sampleLITallyFn (sampleLITallyFn (List.replicate k.val false)) = true) ∧
    ((wordsUpTo 4).all (fun y =>
      tallyImage sampleLITallyFn y ==
        (List.range 8).any (fun k => sampleLITallyFn (List.replicate k false) == y))) = true := by
  decide

/-- Concrete toy candidate functions on lengths `1..4`:
`candShrink` shrinks (`tail`), `candCollide` collapses all strings of length `≥ 2` to `[true, true, true]`,
and `candGood` is injective and strictly length-increasing (`x ↦ false :: true :: x`). -/
def candShrink (w : Word) : Word := w.tail

/-- Colliding candidate mapping every word to `[true, true, true]`. -/
def candCollide (_ : Word) : Word := [true, true, true]

/-- Strictly length-increasing injective candidate `w ↦ false :: true :: w`. -/
def candGood (w : Word) : Word := false :: true :: w

/-- Bounded Berman shrink-or-collision detector on a finite candidate `g` over words of length `1..4`. -/
def hasShrinkOrCollisionOnCube (g : Word → Word) : Bool :=
  let cube := (wordsUpTo 4).filter (fun w => !w.isEmpty)
  cube.any (fun x =>
    decide ((g x).length ≤ x.length) ||
    cube.any (fun y => decide (wordToNat y < wordToNat x) && (g y == g x)))

/-- **Executable Witness 2 (Berman Shrink & Collision Detector on Lengths `1..4`):**
On all `30` non-empty binary strings of lengths `1..4`, Berman's shrink/collision detector
flags both `candShrink` and `candCollide` while passing the `1-1` length-increasing `candGood`. -/
theorem ber76_witness_collision_shrink_detector :
    hasShrinkOrCollisionOnCube candShrink = true ∧
    hasShrinkOrCollisionOnCube candCollide = true ∧
    hasShrinkOrCollisionOnCube candGood = false := by
  decide

/-- Two-query XOR encoding `B_toy(0x) = mask x`, `B_toy(1x) = mask x ⊕ target x`. -/
def toyTwoTTEncode (mask target : Word → Bool) : Word → Bool
  | [] => false
  | false :: x => mask x
  | true :: x => xor (mask x) (target x)

/-- Concrete mask function on `{0, 1}^3` (parity of indices `0` and `2`). -/
def toyMask3 (x : Word) : Bool := getBitFn x 0 != getBitFn x 2

/-- Concrete target language on `{0, 1}^3` (majority of the 3 bits). -/
def toyTarget3 (x : Word) : Bool :=
  (getBitFn x 0 && getBitFn x 1) || (getBitFn x 1 && getBitFn x 2) || (getBitFn x 0 && getBitFn x 2)

/-- **Executable Witness 3 (Two-Query XOR Mask Recovery over `{0, 1}^3`):**
For every string `x ∈ {0, 1}^3`, querying `toyTwoTTEncode toyMask3 toyTarget3` at `0x` and `1x`
and taking their XOR recovers `toyTarget3 x` identically, while neither single query equals `toyTarget3`. -/
theorem ber76_witness_two_tt_xor_recovery :
    let B := toyTwoTTEncode toyMask3 toyTarget3
    (wordsOfLen 3).all (fun x => xor (B (false :: x)) (B (true :: x)) == toyTarget3 x) = true ∧
    (wordsOfLen 3).any (fun x => B (false :: x) != toyTarget3 x) = true ∧
    (wordsOfLen 3).any (fun x => B (true :: x) != toyTarget3 x) = true := by
  decide

/-- Finite toy `≤_m^p`-complete-style language accepting every `sampleLITallyFn (0^k)` inside
`wordsUpTo 5`, contrasted with a parity-masked language missing every all-`false` / `sampleLITallyFn`
easy slice. -/
def toyCompleteLike (w : Word) : Bool := tallyImage sampleLITallyFn w

/-- Toy balanced alternating language on prefix cube `wordsUpTo 5` (`w ↦ odd length` iff `head = true`). -/
def toyBalancedMask (w : Word) : Bool :=
  match w with
  | [] => false
  | b :: rest => xor b (decide (rest.length % 2 = 1))

/-- **Executable Witness 4 (Easy-Subset Size Gap on Bounded Prefix Cube `wordsUpTo 5`):**
On `wordsUpTo 5`, the tally image `tallyImage sampleLITallyFn` puts `4` strings (`k = 0..3`)
uniformly inside `toyCompleteLike`, whereas `toyBalancedMask` splits that same easy slice `2` vs. `2`
(containing neither the full easy slice nor its complement). -/
theorem ber76_witness_easy_subset_size_gap :
    let cube := wordsUpTo 5
    let easySlice := cube.filter (fun w => tallyImage sampleLITallyFn w)
    easySlice.length = 4 ∧
    (easySlice.all (fun w => toyCompleteLike w)) = true ∧
    (easySlice.filter (fun w => toyBalancedMask w)).length = 2 ∧
    (easySlice.filter (fun w => !toyBalancedMask w)).length = 2 := by
  decide

/-- **Executable Witness 5 (Non-Length-Increasing Tally Inversion Failure on `k = 0..7`):**
For the shrinking map `tallyShrinkMap toyTarget3`, `tallyImage` captures only `k ∈ {0, 1}`
and misses every range element `f(0^k)` with `k ∈ {2, 3, 4, 5, 6, 7}` even though each lies
in the exact range of `f ↾ 0^*`. -/
theorem ber76_witness_non_li_inversion_miss :
    let f := tallyShrinkMap toyTarget3
    (List.range 8).all (fun k =>
      if k < 2 then tallyImage f (f (List.replicate k false))
      else !tallyImage f (f (List.replicate k false))) = true := by
  decide

end PNP.Ber76
