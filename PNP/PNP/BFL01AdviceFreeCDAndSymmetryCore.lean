/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFL01ReedSolomonIsolationCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Buhrman–Fortnow–Laplante (2001): Advice-Free `CD^p`, `CND^p`, Counting Bounds, and Symmetry

This module formalizes the core complexity theorems of Harry Buhrman, Lance Fortnow, and
Sophie Laplante, *"Resource-Bounded Kolmogorov Complexity Revisited"*,
*SIAM Journal on Computing* **31**(3):887–905 (2001), `doi:10.1137/s009753979834388x`.

## Main Components

1. **Advice-free `CD^p` Coding Theorem (Section 1).**
   - `bfl01_advice_free_cd_upper_bound` (BFL 2001 Theorem 3): for every `L ∈ P`, there exist a
     polynomial clock `T` and constant `c₀` such that every `x ∈ L^{=n}` (`n ≥ 1`) satisfies
     `CD^T(x | 1^n) ≤ 2 * Nat.log 2 |L^{=n}| + 4 * Nat.log 2 n + c₀` with **zero advice** and
     **zero randomness**, using the concrete prime-modulus distinguisher `primeDistProg`.
   - `bfl01_advice_free_rs_cd_upper_bound` and `bfl01_rs_fixed_prime_cd_upper_bound`: the
     corresponding Reed–Solomon Horner-evaluation distinguishers over `ZMod p`.
   - `bfl01_advice_free_cnd_upper_bound` (BFL 2001 Theorem 12): every `L ∈ NP` enjoys the exact
     same advice-free `2 * Nat.log 2 |L^{=n}| + 4 * Nat.log 2 n + c₀` bound for nondeterministic
     distinguishing complexity `CND^T(x | 1^n)`.
2. **Complexity lattice `CND ≤ CD ≤ C + O(1)` (Section 2).** Explicit program transformations
   `distFromGenProg` and `ndFromDetProg` establish `bfl01_cd_le_c_plus_const`,
   `bfl01_cnd_le_cd_plus_const`, `bfl01_cd_vs_cnd_and_c_lattice`, and the conditional collapse
   `bfl01_p_eq_np_cnd_collapse` (`InNP ⊆ InP → CND^p = CD^p` up to additive program constants).
3. **Pigeonhole counting lower bounds and factor-of-2 sandwich (Section 3).**
   `bfl01_counting_lower_bound` proves that in every finite set `S` with `|S| ≥ 2`, strictly more
   than half the strings satisfy `CND^t(x | y) ≥ Nat.log 2 |S| - 1` (and hence the same for `CD^t`).
   Combining with Theorem 3 gives the unconditional advice-free factor-of-2 sandwich
   `bfl01_advice_free_cd_sandwich`.
4. **Symmetry of information for `CD^p` (Section 4).**
   - Unconditional pair subadditivity `bfl01_cd_pair_subadditive`:
     `CD(x, y) ≤ CD(x) + CD(y | x) + 2 * Nat.log 2 (CD(x)) + O(1)`.
   - Unconditional fiber double-counting and prime-isolation decomposition
     `bfl01_symmetry_fiber_isolation` yielding `CND^{poly}(y | (x, 1^m)) ≤ 2 * k + O(log m)` and
     prime isolation of `x` in the heavy-fiber set of size `≤ 2 ^ (s - k)`.
   - Combined `bfl01_cd_symmetry_of_information` uniting unconditional subadditivity, unconditional
     fiber `CND`/prime-isolation decomposition, and conditional `CD^p` collapse when `P = NP` and
     the heavy-fiber predicate lies in `P`.

## Scope Notes

- All machine bounds are proved in the universal clocked `WordProg` system of
  `PNP.BFL01ReedSolomonIsolationCore`.
- In `bfl01_advice_free_cd_upper_bound`, the constant `c₀` equals `(encodeProg (primeDistProg R)).length + 20`,
  depending only on the recognizer `R` and not on `n`, `|L^{=n}|`, or `x`.
- In `bfl01_cd_symmetry_of_information`, the conditional `CD^p` upper bound on the fiber and
  heavy-fiber sets explicitly states its `InP` hypotheses rather than assuming `P = NP` or `PH = P`.
-/

set_option autoImplicit false

namespace PNP.BFL01

/-! ## Section 1: Advice-Free `CD^p` and `CND^p` Upper Bounds (BFL 2001 Theorems 3 & 12) -/

/-- Concrete deterministic prime-modulus distinguisher for a recognizer `R`.
On input `pairWord data (pairWord z y)`, where `data = primePairPayload p r` and `y = unary n`,
accepts iff `|z| = |y|`, `R` accepts `z`, and `natOfBits z % p = r % p`. -/
def primeDistProg (R : WordProg) : WordProg :=
  let pW : WordProg := .comp .halfFst .fst
  let rW : WordProg := .comp .halfSnd .fst
  let zW : WordProg := .comp .fst .snd
  let yW : WordProg := .comp .snd .snd
  (WordProg.lenEq zW yW).andB ((WordProg.comp R zW).andB (.eqW (.modW zW pW) (.modW rW pW)))

/-- Exact acceptance behavior of `primeDistProg R` on a valid prime-pair payload `(p, r)` with `r < p`. -/
theorem accepts_primeDistProg (R : WordProg) {p r n : Nat} (hr : r < p) (z : Word) :
    (primeDistProg R).accepts (pairWord (primePairPayload p r) (pairWord z (unary n))) =
      decide (z.length = n ∧ R.accepts z = true ∧ natOfBits z % p = r) := by
  have hp_dec : natOfBits (halfFst (primePairPayload p r)) = p :=
    natOfBits_halfFst_primePairPayload p r
  have hr_dec : natOfBits (halfSnd (primePairPayload p r)) = r :=
    natOfBits_halfSnd_primePairPayload hr
  have hr_mod : r % p = r := Nat.mod_eq_of_lt hr
  have hmod_iff : (natToBits (natOfBits z % p) = natToBits r) ↔ natOfBits z % p = r := by
    constructor
    · intro h
      have := congrArg natOfBits h
      rwa [natOfBits_natToBits, natOfBits_natToBits] at this
    · intro h
      rw [h]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  dsimp only [primeDistProg]
  rw [WordProg.accepts_andB, WordProg.accepts_andB]
  simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length,
    hp_dec, hr_dec, hr_mod, wordToBool_singleton, Bool.and_eq_true, decide_eq_true_eq, hmod_iff]

/-- Helper polynomial bound upper-bounding `(pairWord data inp).length` whenever
`data.length ≤ c * inp.length + d`. -/
def linearInputScale (c d : Nat) : PolyBound :=
  ⟨2 * c + 1 + 2 * d + 1, 1⟩

/-- Evaluation bound for `linearInputScale`. -/
theorem pairWord_length_le_linearInputScale {c d : Nat} {data inp : Word}
    (hdata : data.length ≤ c * inp.length + d) :
    (pairWord data inp).length ≤ (linearInputScale c d).eval inp.length := by
  simp only [pairWord_length, linearInputScale, PolyBound.eval, pow_one]
  nlinarith

/-- **BFL (2001) Theorem 3 (Recognizer Form): Advice-Free Deterministic `CD^p` Coding Theorem.**
For every clocked word-program recognizer `R`, there exist a polynomial clock `T` and an explicit
constant `c₀ = (encodeProg (primeDistProg R)).length + 20` such that for every `n ≥ 1` and every
`x ∈ sliceSet R n`, `CD^T(x | 1^n) ≤ 2 * Nat.log 2 (sliceSet R n).card + 4 * Nat.log 2 n + c₀`
with **zero advice**. -/
theorem bfl01_advice_free_cd_upper_bound_prog (R : WordProg) :
    ∃ T : PolyBound, ∀ {n : Nat}, 1 ≤ n → ∀ x ∈ sliceSet R n,
      CDLe (fun l => T.eval l) (List.ofFn x) (unary n)
        (2 * Nat.log 2 (sliceSet R n).card + 4 * Nat.log 2 n +
          ((encodeProg (primeDistProg R)).length + 20)) := by
  obtain ⟨Td, hTd⟩ := (primeDistProg R).exists_clock
  let T : PolyBound := Td.comp (linearInputScale 6 20)
  refine ⟨T, fun {n} hn x hx => ?_⟩
  obtain ⟨p, hp_prime, hiso, hlen_log, hlen_lin⟩ :=
    bfl01_prime_pair_encoding_length hn (sliceSet R n) hx
  let r : Nat := natOfBits (List.ofFn x) % p
  have hr_lt : r < p := Nat.mod_lt _ hp_prime.pos
  let data : Word := primePairPayload p r
  refine ⟨encodeProg (primeDistProg R) ++ data, ?_, fun z => ?_⟩
  · rw [List.length_append]
    dsimp only [data, r]
    omega
  · let inp := pairWord z (unary n)
    have hdata_le : data.length ≤ 6 * inp.length + 20 := by
      have hinp : n ≤ inp.length := by
        simp only [inp, pairWord_length, unary_length]
        omega
      dsimp only [data, r]
      omega
    have hcost : (primeDistProg R).cost (pairWord data inp) ≤ T.eval inp.length := by
      have h1 := (hTd (pairWord data inp)).2
      have h2 := Td.mono (pairWord_length_le_linearInputScale hdata_le)
      have h3 := Td.eval_comp_le (linearInputScale 6 20) inp.length
      exact le_trans h1 (le_trans h2 h3)
    refine ⟨(primeDistProg R).eval (pairWord data inp),
      runUniv_encode (primeDistProg R) data inp (T.eval inp.length) hcost, ?_⟩
    change (primeDistProg R).accepts (pairWord data (pairWord z (unary n))) =
      decide (z = List.ofFn x)
    rw [accepts_primeDistProg R hr_lt z]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hz_len, hz_acc, hz_mod⟩
      obtain ⟨y, rfl⟩ := exists_ofFn_of_length hz_len
      have hy_mem : y ∈ sliceSet R n := by simpa [sliceSet] using hz_acc
      exact congrArg List.ofFn (hiso y hy_mem hz_mod)
    · rintro rfl
      refine ⟨by simp, ?_, rfl⟩
      simpa [sliceSet] using hx

/-- **Flagship Theorem 1 (BFL 2001 Theorem 3): Advice-Free `CD^p` Coding Theorem for `P`.**
For every language `L ∈ P`, there exist a polynomial bound `T` and constant `c₀` such that for
every `n ≥ 1` and every `x ∈ L^{=n}`,
`CD^T(x | 1^n) ≤ 2 * Nat.log 2 |L^{=n}| + 4 * Nat.log 2 n + c₀`, with zero advice and zero
randomness. -/
theorem bfl01_advice_free_cd_upper_bound {L : Lang} (hL : InP L) :
    ∃ (T : PolyBound) (c₀ : Nat), ∀ {n : Nat}, 1 ≤ n → ∀ x ∈ sliceSetLang L n,
      CDLe (fun l => T.eval l) (List.ofFn x) (unary n)
        (2 * Nat.log 2 (sliceSetLang L n).card + 4 * Nat.log 2 n + c₀) := by
  obtain ⟨R, _, _, hR⟩ := hL
  obtain ⟨T, hT⟩ := bfl01_advice_free_cd_upper_bound_prog R
  have hslice : ∀ n, sliceSet R n = sliceSetLang L n := by
    intro n
    ext x
    simp [sliceSet, sliceSetLang, hR]
  refine ⟨T, (encodeProg (primeDistProg R)).length + 20, fun {n} hn x hx => ?_⟩
  rw [← hslice n] at hx ⊢
  exact hT hn x hx

/-- Binary payload for Reed–Solomon Horner isolation:
`lenPrefixPair (natToBits p) (natToBitsPad k a ++ natToBitsPad k v)`,
where `k = (natToBits p).length`. -/
def rsTriplePayload (p a v : Nat) : Word :=
  let k := (natToBits p).length
  lenPrefixPair (natToBits p) (natToBitsPad k a ++ natToBitsPad k v)

/-- Concrete deterministic Reed–Solomon Horner distinguisher for a recognizer `R`. -/
def rsDistProg (R : WordProg) : WordProg :=
  let kW : WordProg := .comp .fst .fst
  let bodyW : WordProg := .comp .snd .fst
  let pW : WordProg := .takeBin kW bodyW
  let avW : WordProg := .dropBin kW bodyW
  let aW : WordProg := .comp .halfFst avW
  let vW : WordProg := .comp .halfSnd avW
  let zW : WordProg := .comp .fst .snd
  let yW : WordProg := .comp .snd .snd
  (WordProg.lenEq zW yW).andB ((WordProg.comp R zW).andB (.eqW (.hornerModW pW aW zW) (.modW vW pW)))

/-- Exact acceptance behavior of `rsDistProg R` on `rsTriplePayload p a v` with `a, v < p`. -/
theorem accepts_rsDistProg (R : WordProg) {p a v n : Nat} (ha : a < p) (hv : v < p) (z : Word) :
    (rsDistProg R).accepts (pairWord (rsTriplePayload p a v) (pairWord z (unary n))) =
      decide (z.length = n ∧ R.accepts z = true ∧ hornerMod p a z = v) := by
  have hp_lt : p < 2 ^ (natToBits p).length := by
    have h := natOfBits_lt_two_pow (natToBits p)
    rwa [natOfBits_natToBits] at h
  have hp_dec : natOfBits ((sndWord (rsTriplePayload p a v)).take
      (natOfBits (fstWord (rsTriplePayload p a v)))) = p := by
    unfold rsTriplePayload
    rw [lenPrefixPair_fst, natOfBits_natToBits]
  have hav : (sndWord (rsTriplePayload p a v)).drop
      (natOfBits (fstWord (rsTriplePayload p a v))) =
      natToBitsPad (natToBits p).length a ++ natToBitsPad (natToBits p).length v := by
    unfold rsTriplePayload
    exact lenPrefixPair_snd _ _
  have ha_dec : natOfBits (halfFst ((sndWord (rsTriplePayload p a v)).drop
      (natOfBits (fstWord (rsTriplePayload p a v))))) = a := by
    rw [hav, halfFst_append_of_length_eq (by simp)]
    exact natOfBits_natToBitsPad (lt_trans ha hp_lt)
  have hv_dec : natOfBits (halfSnd ((sndWord (rsTriplePayload p a v)).drop
      (natOfBits (fstWord (rsTriplePayload p a v))))) = v := by
    rw [hav, halfSnd_append_of_length_eq (by simp)]
    exact natOfBits_natToBitsPad (lt_trans hv hp_lt)
  have hv_mod : v % p = v := Nat.mod_eq_of_lt hv
  have hiff : (natToBits (hornerMod p a z) = natToBits v) ↔ hornerMod p a z = v := by
    constructor
    · intro h
      have := congrArg natOfBits h
      rwa [natOfBits_natToBits, natOfBits_natToBits] at this
    · intro h
      rw [h]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  dsimp only [rsDistProg]
  rw [WordProg.accepts_andB, WordProg.accepts_andB]
  simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length,
    hp_dec, ha_dec, hv_dec, hv_mod, wordToBool_singleton, Bool.and_eq_true, decide_eq_true_eq, hiff]

/-- **Advice-Free Reed–Solomon `CD^p` Coding Theorem (via Bertrand's Postulate + `ZMod p`).**
For every `L ∈ P`, every `x ∈ L^{=n}` (`n ≥ 1`) has an advice-free Reed–Solomon Horner
distinguisher of length at most `3 * Nat.log 2 |L^{=n}| + 5 * Nat.log 2 n + c₁`. -/
theorem bfl01_advice_free_rs_cd_upper_bound {L : Lang} (hL : InP L) :
    ∃ (T : PolyBound) (c₁ : Nat), ∀ {n : Nat}, 1 ≤ n → ∀ x ∈ sliceSetLang L n,
      CDLe (fun l => T.eval l) (List.ofFn x) (unary n)
        (3 * Nat.log 2 (sliceSetLang L n).card + 5 * Nat.log 2 n + c₁) := by
  obtain ⟨R, _, _, hR⟩ := hL
  obtain ⟨Td, hTd⟩ := (rsDistProg R).exists_clock
  let T : PolyBound := Td.comp (linearInputScale 10 30)
  have hslice : ∀ n, sliceSet R n = sliceSetLang L n := by
    intro n; ext x; simp [sliceSet, sliceSetLang, hR]
  refine ⟨T, (encodeProg (rsDistProg R)).length + 24, fun {n} hn x hx => ?_⟩
  have hxR : x ∈ sliceSet R n := by rwa [hslice n]
  have hs_pos : 1 ≤ (sliceSet R n).card := Finset.card_pos.mpr ⟨x, hxR⟩
  obtain ⟨p, hp_prime, _, hp_le, hiso_all⟩ := bfl01_deterministic_rs_isolation hn (sliceSet R n) hs_pos
  obtain ⟨a, ha_lt, hiso⟩ := hiso_all x hxR
  let v : Nat := hornerMod p a (List.ofFn x)
  have hv_lt : v < p := hornerMod_lt hp_prime.pos a (List.ofFn x)
  let data : Word := rsTriplePayload p a v
  have hk_bounds := bfl01_rs_bit_length_bounds hp_le
  set k : Nat := (natToBits p).length
  have hk_le : k ≤ Nat.log 2 (sliceSet R n).card + Nat.log 2 n + 3 := hk_bounds.1
  have hs_le : (sliceSet R n).card ≤ 2 ^ n := by
    calc
      (sliceSet R n).card ≤ (Finset.univ : Finset (BinVec n)).card := Finset.card_le_univ _
      _ = 2 ^ n := by simp [Fintype.card_pi]
  have hlog_s : Nat.log 2 (sliceSet R n).card ≤ n := by
    calc
      Nat.log 2 (sliceSet R n).card ≤ Nat.log 2 (2 ^ n) := Nat.log_mono_right hs_le
      _ = n := Nat.log_pow (by decide : 1 < 2) n
  have hlog_n : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have hk_le_8n : k ≤ n * 2 * 2 * 2 := by omega
  have hlog_k : Nat.log 2 k ≤ Nat.log 2 n + 3 := by
    calc
      Nat.log 2 k ≤ Nat.log 2 (n * 2 * 2 * 2) := Nat.log_mono_right hk_le_8n
      _ = Nat.log 2 n + 3 := by
        rw [Nat.log_mul_base (by decide : 1 < 2) (by omega),
          Nat.log_mul_base (by decide : 1 < 2) (by omega),
          Nat.log_mul_base (by decide : 1 < 2) (by omega)]
  have hdata_len : data.length ≤ 3 * k + 2 * Nat.log 2 k + 3 := by
    have h1 := lenPrefixPair_length_le (natToBits p) (natToBitsPad k a ++ natToBitsPad k v)
    simp only [List.length_append, natToBitsPad_length] at h1
    change (lenPrefixPair (natToBits p) (natToBitsPad k a ++ natToBitsPad k v)).length ≤ _
    dsimp only [k] at h1 ⊢
    omega
  refine ⟨encodeProg (rsDistProg R) ++ data, ?_, fun z => ?_⟩
  · rw [List.length_append, ← hslice n]
    omega
  · let inp := pairWord z (unary n)
    have hdata_lin : data.length ≤ 10 * inp.length + 30 := by
      have hinp : n ≤ inp.length := by
        simp only [inp, pairWord_length, unary_length]
        omega
      omega
    have hcost : (rsDistProg R).cost (pairWord data inp) ≤ T.eval inp.length := by
      have h1 := (hTd (pairWord data inp)).2
      have h2 := Td.mono (pairWord_length_le_linearInputScale hdata_lin)
      have h3 := Td.eval_comp_le (linearInputScale 10 30) inp.length
      exact le_trans h1 (le_trans h2 h3)
    refine ⟨(rsDistProg R).eval (pairWord data inp),
      runUniv_encode (rsDistProg R) data inp (T.eval inp.length) hcost, ?_⟩
    change (rsDistProg R).accepts (pairWord data (pairWord z (unary n))) =
      decide (z = List.ofFn x)
    rw [accepts_rsDistProg R ha_lt hv_lt z]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hz_len, hz_acc, hz_horner⟩
      obtain ⟨y, rfl⟩ := exists_ofFn_of_length hz_len
      have hy_mem : y ∈ sliceSet R n := by simpa [sliceSet, WordProg.accepts] using hz_acc
      exact congrArg List.ofFn (hiso y hy_mem hz_horner)
    · rintro rfl
      refine ⟨by simp, ?_, rfl⟩
      simpa [sliceSet, WordProg.accepts] using hxR

/-- Fixed-prime Reed–Solomon distinguisher taking `pairWord (unary n) (natToBits p)` as conditional
input and equal-width `natToBitsPad k a ++ natToBitsPad k v` as payload. -/
def rsFixedPrimeDistProg (R : WordProg) : WordProg :=
  let aW : WordProg := .comp .halfFst .fst
  let vW : WordProg := .comp .halfSnd .fst
  let zW : WordProg := .comp .fst .snd
  let yW : WordProg := .comp .fst (.comp .snd .snd)
  let pW : WordProg := .comp .snd (.comp .snd .snd)
  (WordProg.lenEq zW yW).andB ((WordProg.comp R zW).andB (.eqW (.hornerModW pW aW zW) (.modW vW pW)))

/-- **Fixed-Prime Reed–Solomon `2 log₂ |S| + 2 log₂ n + O(1)` Bound.** Given a prime `p` with
`n * |L^{=n}| < p ≤ 2 * n * |L^{=n}|` in the conditional input `(1^n, p)`, every `x ∈ L^{=n}`
has deterministic distinguishing complexity at most `2 * Nat.log 2 |L^{=n}| + 2 * Nat.log 2 n + c₂`. -/
theorem bfl01_rs_fixed_prime_cd_upper_bound {L : Lang} (hL : InP L) :
    ∃ (T : PolyBound) (c₂ : Nat), ∀ {n : Nat}, 1 ≤ n → 1 ≤ (sliceSetLang L n).card →
      ∃ p : Nat, p.Prime ∧ n * (sliceSetLang L n).card < p ∧ p ≤ 2 * (n * (sliceSetLang L n).card) ∧
        ∀ x ∈ sliceSetLang L n,
          CDLe (fun l => T.eval l) (List.ofFn x) (pairWord (unary n) (natToBits p))
            (2 * Nat.log 2 (sliceSetLang L n).card + 2 * Nat.log 2 n + c₂) := by
  obtain ⟨R, _, _, hR⟩ := hL
  obtain ⟨Td, hTd⟩ := (rsFixedPrimeDistProg R).exists_clock
  let T : PolyBound := Td.comp (linearInputScale 4 10)
  have hslice : ∀ n, sliceSet R n = sliceSetLang L n := by
    intro n; ext x; simp [sliceSet, sliceSetLang, hR]
  refine ⟨T, (encodeProg (rsFixedPrimeDistProg R)).length + 6, fun {n} hn hs_pos => ?_⟩
  rw [← hslice n] at hs_pos ⊢
  obtain ⟨p, hp_prime, hp_gt, hp_le, hiso_all⟩ :=
    bfl01_deterministic_rs_isolation hn (sliceSet R n) hs_pos
  refine ⟨p, hp_prime, hp_gt, hp_le, fun x hx => ?_⟩
  obtain ⟨a, ha_lt, hiso⟩ := hiso_all x hx
  let v : Nat := hornerMod p a (List.ofFn x)
  have hv_lt : v < p := hornerMod_lt hp_prime.pos a (List.ofFn x)
  let k : Nat := (natToBits p).length
  let data : Word := natToBitsPad k a ++ natToBitsPad k v
  have hk_bounds := bfl01_rs_bit_length_bounds hp_le
  have hp_lt : p < 2 ^ k := by
    have h := natOfBits_lt_two_pow (natToBits p)
    rwa [natOfBits_natToBits] at h
  have ha_dec : natOfBits (halfFst data) = a := by
    simp only [data]
    rw [halfFst_append_of_length_eq (by simp)]
    exact natOfBits_natToBitsPad (lt_trans ha_lt hp_lt)
  have hv_dec : natOfBits (halfSnd data) = v := by
    simp only [data]
    rw [halfSnd_append_of_length_eq (by simp)]
    exact natOfBits_natToBitsPad (lt_trans hv_lt hp_lt)
  refine ⟨encodeProg (rsFixedPrimeDistProg R) ++ data, ?_, fun z => ?_⟩
  · have hdata_len : data.length = 2 * k := by simp [data, two_mul]
    rw [List.length_append, hdata_len]
    have := hk_bounds.2.2
    omega
  · let condW := pairWord (unary n) (natToBits p)
    let inp := pairWord z condW
    have hdata_lin : data.length ≤ 4 * inp.length + 10 := by
      have hdata_len : data.length = 2 * k := by simp [data, two_mul]
      have hk_in : k ≤ inp.length := by
        simp only [inp, condW, pairWord_length, unary_length, k]
        omega
      omega
    have hcost : (rsFixedPrimeDistProg R).cost (pairWord data inp) ≤ T.eval inp.length := by
      have h1 := (hTd (pairWord data inp)).2
      have h2 := Td.mono (pairWord_length_le_linearInputScale hdata_lin)
      have h3 := Td.eval_comp_le (linearInputScale 4 10) inp.length
      exact le_trans h1 (le_trans h2 h3)
    refine ⟨(rsFixedPrimeDistProg R).eval (pairWord data inp),
      runUniv_encode (rsFixedPrimeDistProg R) data inp (T.eval inp.length) hcost, ?_⟩
    change (rsFixedPrimeDistProg R).accepts (pairWord data inp) = decide (z = List.ofFn x)
    have hv_mod : v % p = v := Nat.mod_eq_of_lt hv_lt
    have hiff : (natToBits (hornerMod p a z) = natToBits v) ↔ hornerMod p a z = v := by
      constructor
      · intro h
        have := congrArg natOfBits h
        rwa [natOfBits_natToBits, natOfBits_natToBits] at this
      · intro h; rw [h]
    dsimp only [rsFixedPrimeDistProg, inp, condW]
    rw [WordProg.accepts_andB, WordProg.accepts_andB]
    simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length,
      ha_dec, hv_dec, natOfBits_natToBits, hv_mod, wordToBool_singleton]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, hiff]
    constructor
    · rintro ⟨hz_len, hz_acc, hz_horner⟩
      obtain ⟨y, rfl⟩ := exists_ofFn_of_length hz_len
      have hy_mem : y ∈ sliceSet R n := by simpa [sliceSet, WordProg.accepts] using hz_acc
      exact congrArg List.ofFn (hiso y hy_mem hz_horner)
    · rintro rfl
      refine ⟨by simp, ?_, rfl⟩
      simpa [sliceSet, WordProg.accepts] using hx

/-- Program producing a word of exact length `(p.eval w).length ^ d`. -/
def powLenProg : Nat → WordProg → WordProg
  | 0, _ => .const [true]
  | d + 1, p => .mulLen p (powLenProg d p)

/-- Output length of `powLenProg d p` is exactly `(p.eval w).length ^ d`. -/
theorem eval_powLenProg_length (d : Nat) (p : WordProg) (w : Word) :
    ((powLenProg d p).eval w).length = (p.eval w).length ^ d := by
  induction d with
  | zero => simp [powLenProg, WordProg.eval]
  | succ d ih =>
    simp only [powLenProg, WordProg.eval, unary_length, ih, pow_succ']

/-- Program producing a word of exact length `W.eval (p.eval w).length`. -/
def polyLenProg (W : PolyBound) (p : WordProg) : WordProg :=
  .mulLen (.const (unary W.coeff)) (powLenProg W.deg (.app p (.const [true])))

/-- Output length of `polyLenProg W p` is exactly `W.eval (p.eval w).length`. -/
theorem eval_polyLenProg_length (W : PolyBound) (p : WordProg) (w : Word) :
    ((polyLenProg W p).eval w).length = W.eval (p.eval w).length := by
  simp only [polyLenProg, WordProg.eval, unary_length, eval_powLenProg_length, List.length_append,
    List.length_singleton, PolyBound.eval]

/-- Concrete nondeterministic prime-modulus distinguisher for an `NP` verifier `V` with witness
length bound `W`. On input `pairWord data (pairWord (pairWord z w) y)`, checks `|z| = |y|`,
`|w| ≤ W.eval |z|`, `V(z, w) = true`, and `natOfBits z % p = r % p`. -/
def ndPrimeDistProg (V : WordProg) (W : PolyBound) : WordProg :=
  let pW : WordProg := .comp .halfFst .fst
  let rW : WordProg := .comp .halfSnd .fst
  let zwW : WordProg := .comp .fst .snd
  let zW : WordProg := .comp .fst zwW
  let wW : WordProg := .comp .snd zwW
  let yW : WordProg := .comp .snd .snd
  (WordProg.lenEq zW yW).andB
    ((WordProg.notB (.lenLt (polyLenProg W zW) wW)).andB
      ((WordProg.comp V zwW).andB (.eqW (.modW zW pW) (.modW rW pW))))

/-- Exact acceptance behavior of `ndPrimeDistProg V W`. -/
theorem accepts_ndPrimeDistProg (V : WordProg) (W : PolyBound) {p r n : Nat} (hr : r < p)
    (z w : Word) :
    (ndPrimeDistProg V W).accepts
        (pairWord (primePairPayload p r) (pairWord (pairWord z w) (unary n))) =
      decide (z.length = n ∧ w.length ≤ W.eval z.length ∧
        V.accepts (pairWord z w) = true ∧ natOfBits z % p = r) := by
  have hp_dec : natOfBits (halfFst (primePairPayload p r)) = p :=
    natOfBits_halfFst_primePairPayload p r
  have hr_dec : natOfBits (halfSnd (primePairPayload p r)) = r :=
    natOfBits_halfSnd_primePairPayload hr
  have hr_mod : r % p = r := Nat.mod_eq_of_lt hr
  have hiff : (natToBits (natOfBits z % p) = natToBits r) ↔ natOfBits z % p = r := by
    constructor
    · intro h
      have := congrArg natOfBits h
      rwa [natOfBits_natToBits, natOfBits_natToBits] at this
    · intro h; rw [h]
  have hlenW : ((polyLenProg W (.comp .fst (.comp .fst .snd))).eval
      (pairWord (primePairPayload p r) (pairWord (pairWord z w) (unary n)))).length =
      W.eval z.length := by
    rw [eval_polyLenProg_length]
    simp [WordProg.eval]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  dsimp only [ndPrimeDistProg]
  rw [WordProg.accepts_andB, WordProg.accepts_andB, WordProg.accepts_andB, WordProg.accepts_notB]
  simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length,
    hp_dec, hr_dec, hr_mod, wordToBool_singleton, hlenW, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt, hiff]

/-- **BFL (2001) Theorem 12: Advice-Free `CND^p` Coding Theorem for `NP`.**
For every language `L ∈ NP`, there exist a polynomial bound `T` and constant `c₀` such that for
every `n ≥ 1` and every `x ∈ L^{=n}`,
`CND^T(x | 1^n) ≤ 2 * Nat.log 2 |L^{=n}| + 4 * Nat.log 2 n + c₀` with zero advice. -/
theorem bfl01_advice_free_cnd_upper_bound {L : Lang} (hL : InNP L) :
    ∃ (T : PolyBound) (c₀ : Nat), ∀ {n : Nat}, 1 ≤ n → ∀ x ∈ sliceSetLang L n,
      CNDLe (fun l => T.eval l) (List.ofFn x) (unary n)
        (2 * Nat.log 2 (sliceSetLang L n).card + 4 * Nat.log 2 n + c₀) := by
  obtain ⟨V, _, W, _, hV⟩ := hL
  obtain ⟨Td, hTd⟩ := (ndPrimeDistProg V W).exists_clock
  set T : PolyBound := (Td.comp (linearInputScale 6 20)).add W
  refine ⟨T, (encodeProg (ndPrimeDistProg V W)).length + 20, fun {n} hn x hx => ?_⟩
  obtain ⟨p, hp_prime, hiso, hlen_log, hlen_lin⟩ :=
    bfl01_prime_pair_encoding_length hn (sliceSetLang L n) hx
  let r : Nat := natOfBits (List.ofFn x) % p
  have hr_lt : r < p := Nat.mod_lt _ hp_prime.pos
  let data : Word := primePairPayload p r
  have hdata_len_log : data.length ≤ 2 * Nat.log 2 (sliceSetLang L n).card + 4 * Nat.log 2 n + 20 :=
    hlen_log
  have hdata_len_lin : data.length ≤ 6 * n + 20 := hlen_lin
  have hcost_any : ∀ z w : Word,
      (ndPrimeDistProg V W).cost (pairWord data (pairWord (pairWord z w) (unary n))) ≤
        T.eval (pairWord (pairWord z w) (unary n)).length := by
    intro z w
    let inp := pairWord (pairWord z w) (unary n)
    have hdata_le : data.length ≤ 6 * inp.length + 20 := by
      have hinp : n ≤ inp.length := by
        simp only [inp, pairWord_length, unary_length]
        omega
      omega
    have h1 := (hTd (pairWord data inp)).2
    have h2 := Td.mono (pairWord_length_le_linearInputScale hdata_le)
    have h3 := Td.eval_comp_le (linearInputScale 6 20) inp.length
    have h4 := (Td.comp (linearInputScale 6 20)).eval_add_le W inp.length
    change (ndPrimeDistProg V W).cost (pairWord data inp) ≤
      ((Td.comp (linearInputScale 6 20)).add W).eval inp.length
    omega
  refine ⟨encodeProg (ndPrimeDistProg V W) ++ data, ?_, ?_, ?_⟩
  · rw [List.length_append]
    omega
  · have hx_true : L (List.ofFn x) = true := (mem_sliceSetLang L n x).mp hx
    obtain ⟨w, hw_len, hw_acc⟩ := (hV (List.ofFn x)).mp hx_true
    have hw_T : w.length ≤ T.eval (pairWord (List.ofFn x) (unary n)).length := by
      have hle_len : (List.ofFn x).length ≤ (pairWord (List.ofFn x) (unary n)).length := by
        simp only [pairWord_length, List.length_ofFn, unary_length]
        omega
      have h1 := W.mono hle_len
      have h2 := (Td.comp (linearInputScale 6 20)).eval_add_le W
        (pairWord (List.ofFn x) (unary n)).length
      change w.length ≤ ((Td.comp (linearInputScale 6 20)).add W).eval _
      omega
    refine ⟨w, hw_T, (ndPrimeDistProg V W).eval
        (pairWord data (pairWord (pairWord (List.ofFn x) w) (unary n))),
      runUniv_encode (ndPrimeDistProg V W) data _ _ (hcost_any (List.ofFn x) w), ?_⟩
    change (ndPrimeDistProg V W).accepts
      (pairWord data (pairWord (pairWord (List.ofFn x) w) (unary n))) = true
    rw [accepts_ndPrimeDistProg V W hr_lt (List.ofFn x) w]
    have hw_len' : w.length ≤ W.eval n := by simpa using hw_len
    simp [hw_len', hw_acc, r]
  · intro z w hne _
    refine ⟨(ndPrimeDistProg V W).eval
        (pairWord data (pairWord (pairWord z w) (unary n))),
      runUniv_encode (ndPrimeDistProg V W) data _ _ (hcost_any z w), ?_⟩
    change (ndPrimeDistProg V W).accepts
      (pairWord data (pairWord (pairWord z w) (unary n))) = false
    rw [accepts_ndPrimeDistProg V W hr_lt z w]
    apply decide_eq_false
    rintro ⟨hz_len, hw_W, hz_acc, hz_mod⟩
    obtain ⟨y, rfl⟩ := exists_ofFn_of_length hz_len
    have hy_true : L (List.ofFn y) = true := (hV (List.ofFn y)).mpr ⟨w, hw_W, hz_acc⟩
    have hy_mem : y ∈ sliceSetLang L n := (mem_sliceSetLang L n y).mpr hy_true
    exact hne (congrArg List.ofFn (hiso y hy_mem hz_mod))

/-! ## Section 2: Complexity Lattice `CND ≤ CD ≤ C + O(1)` and `P = NP` Collapse -/

/-- Deterministic distinguisher compiled from a generator `P`: on `(data, (z, y))`, runs `P` on
`(data, y)` and compares the output with `z`. -/
def distFromGenProg (P : WordProg) : WordProg :=
  .eqW (.comp .fst .snd) (.comp P (.pair .fst (.comp .snd .snd)))

/-- Exact additive code-length overhead of `distFromGenProg`. -/
theorem encodeProg_distFromGenProg_length (P : WordProg) :
    (encodeProg (distFromGenProg P)).length = (encodeProg P).length + 54 := by
  simp only [distFromGenProg, encodeProg, List.length_append, List.length_cons, List.length_nil,
    unary_length]
  omega

/-- Evaluation of `distFromGenProg P`. -/
theorem eval_distFromGenProg (P : WordProg) (data z y : Word) :
    (distFromGenProg P).eval (pairWord data (pairWord z y)) =
      [decide (z = P.eval (pairWord data y))] := by
  simp [distFromGenProg, WordProg.eval]

/-- Step-cost bound for `distFromGenProg P`. -/
theorem cost_distFromGenProg_le (P : WordProg) (data z y : Word) :
    (distFromGenProg P).cost (pairWord data (pairWord z y)) ≤
      P.cost (pairWord data y) + (P.eval (pairWord data y)).length +
        8 * data.length + 6 * (pairWord z y).length + 20 := by
  simp only [distFromGenProg, WordProg.cost, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
    pairWord_length]
  omega

/-- **`CD ≤ C + O(1)`.** Every generator of `x` given `y` in time `t` yields a deterministic
distinguisher of `x` given `y` that is `54` bits longer. -/
theorem bfl01_cd_le_c_plus_const {t : Nat} {x y : Word} {s : Nat} (h : CLe t x y s) :
    CDLe (fun l => t + x.length + 6 * l + 8 * s + 20) x y (s + 54) := by
  obtain ⟨p, hp, hrun⟩ := h
  obtain ⟨P, data, rfl, hc, hval⟩ := (runUniv_eq_some_iff p y t x).mp hrun
  rw [List.length_append] at hp
  refine ⟨encodeProg (distFromGenProg P) ++ data, ?_, fun z => ?_⟩
  · rw [List.length_append, encodeProg_distFromGenProg_length]
    omega
  · refine ⟨[decide (z = x)], ?_, by simp⟩
    rw [← hval, ← eval_distFromGenProg]
    apply runUniv_encode
    have hcost := cost_distFromGenProg_le P data z y
    dsimp only
    omega

/-- Nondeterministic distinguisher compiled from a deterministic distinguisher `P`: on
`(data, ((z, w), y))`, discards the witness `w` and runs `P` on `(data, (z, y))`. -/
def ndFromDetProg (P : WordProg) : WordProg :=
  .comp P (.pair .fst (.pair (.comp .fst (.comp .fst .snd)) (.comp .snd .snd)))

/-- Exact additive code-length overhead of `ndFromDetProg`. -/
theorem encodeProg_ndFromDetProg_length (P : WordProg) :
    (encodeProg (ndFromDetProg P)).length = (encodeProg P).length + 53 := by
  simp only [ndFromDetProg, encodeProg, List.length_append, List.length_cons, List.length_nil,
    unary_length]
  omega

/-- Evaluation of `ndFromDetProg P`. -/
theorem eval_ndFromDetProg (P : WordProg) (data z w y : Word) :
    (ndFromDetProg P).eval (pairWord data (pairWord (pairWord z w) y)) =
      P.eval (pairWord data (pairWord z y)) := by
  simp [ndFromDetProg, WordProg.eval]

/-- Step-cost bound for `ndFromDetProg P`. -/
theorem cost_ndFromDetProg_le (P : WordProg) (data z w y : Word) :
    (ndFromDetProg P).cost (pairWord data (pairWord (pairWord z w) y)) ≤
      P.cost (pairWord data (pairWord z y)) +
        14 * data.length + 12 * (pairWord (pairWord z w) y).length + 32 := by
  simp only [ndFromDetProg, WordProg.cost, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
    pairWord_length]
  omega

/-- **`CND ≤ CD + O(1)`.** Every deterministic distinguisher for a monotone time bound `t` yields
a nondeterministic distinguisher that is `53` bits longer. -/
theorem bfl01_cnd_le_cd_plus_const {t : Nat → Nat} (ht : Monotone t) {x y : Word} {s : Nat}
    (h : CDLe t x y s) :
    CNDLe (fun l => t l + 12 * l + 14 * s + 32) x y (s + 53) := by
  obtain ⟨p, hp, hdist⟩ := h
  obtain ⟨outx, hrunx, _⟩ := hdist x
  obtain ⟨P, data, rfl, _, _⟩ := (runUniv_eq_some_iff p _ _ outx).mp hrunx
  rw [List.length_append] at hp
  have hrun_all : ∀ z w : Word,
      ∃ out : Word,
        runUniv (encodeProg (ndFromDetProg P) ++ data) (pairWord (pairWord z w) y)
          (t (pairWord (pairWord z w) y).length +
            12 * (pairWord (pairWord z w) y).length + 14 * s + 32) = some out ∧
        wordToBool out = decide (z = x) := by
    intro z w
    obtain ⟨out, hrunz, hout⟩ := hdist z
    obtain ⟨P', data', heq, hc', hval'⟩ := (runUniv_eq_some_iff _ _ _ out).mp hrunz
    have hdec1 := decodeProg_encodeProg P data
    have hdec2 := decodeProg_encodeProg P' data'
    rw [heq] at hdec1
    rw [hdec2] at hdec1
    simp only [Option.some.injEq, Prod.mk.injEq] at hdec1
    obtain ⟨hP, hD⟩ := hdec1
    rw [hP, hD] at hc' hval'
    have hlen_le : (pairWord z y).length ≤ (pairWord (pairWord z w) y).length := by
      simp only [pairWord_length]
      omega
    have ht_le : t (pairWord z y).length ≤ t (pairWord (pairWord z w) y).length := ht hlen_le
    have hcost := cost_ndFromDetProg_le P data z w y
    refine ⟨out, ?_, hout⟩
    rw [← hval', ← eval_ndFromDetProg P data z w y]
    apply runUniv_encode
    omega
  refine ⟨encodeProg (ndFromDetProg P) ++ data, ?_, ?_, ?_⟩
  · rw [List.length_append, encodeProg_ndFromDetProg_length]
    omega
  · obtain ⟨out, hrun, hout⟩ := hrun_all x []
    exact ⟨[], Nat.zero_le _, out, hrun, by simpa using hout⟩
  · intro z w hne _
    obtain ⟨out, hrun, hout⟩ := hrun_all z w
    exact ⟨out, hrun, by simpa [hne] using hout⟩

/-- **Flagship Theorem 2A: The `CND ≤ CD ≤ C + O(1)` Resource-Bounded Kolmogorov Lattice.** -/
theorem bfl01_cd_vs_cnd_and_c_lattice :
    (∀ {t : Nat} {x y : Word} {s : Nat}, CLe t x y s →
      CDLe (fun l => t + x.length + 6 * l + 8 * s + 20) x y (s + 54)) ∧
    (∀ {t : Nat → Nat}, Monotone t → ∀ {x y : Word} {s : Nat}, CDLe t x y s →
      CNDLe (fun l => t l + 12 * l + 14 * s + 32) x y (s + 53)) ∧
    (∀ {t : Nat} {x y : Word} {s : Nat}, CLe t x y s →
      CNDLe (fun l => (t + x.length + 6 * l + 8 * s + 20) + 12 * l + 14 * (s + 54) + 32)
        x y (s + 107)) := by
  refine ⟨fun {_ _ _ _} h => bfl01_cd_le_c_plus_const h,
    fun {_} ht {_ _ _} h => bfl01_cnd_le_cd_plus_const ht h,
    fun {t x y s} h => ?_⟩
  have hcd := bfl01_cd_le_c_plus_const h
  have hmono : Monotone (fun l => t + x.length + 6 * l + 8 * s + 20) := by
    intro a b hab
    dsimp only
    omega
  have hcnd := bfl01_cnd_le_cd_plus_const hmono hcd
  simpa only [Nat.add_assoc] using hcnd

/-- **Conditional `P = NP` Collapse of `CND^p` to `CD^p`.** If `InNP ⊆ InP`, then for every
nondeterministic distinguisher program `P` and polynomial time bound `T`, there exist a polynomial
bound `TQ` and additive constant `c` (depending only on `P` and `T`) such that every `(x, y)`
nondeterministically distinguished by `encodeProg P ++ data` within `T` is deterministically
distinguished within time `l ↦ TQ.eval (2 * data.length + 1 + l)` by a description of length
`data.length + c`. -/
theorem bfl01_p_eq_np_cnd_collapse (hPNP : ∀ L : Lang, InNP L → InP L)
    (P : WordProg) (T : PolyBound) :
    ∃ (TQ : PolyBound) (c : Nat), ∀ (data x y : Word),
      NDistinguishes (fun l => T.eval l) (encodeProg P ++ data) x y →
        CDLe (fun l => TQ.eval (2 * data.length + 1 + l)) x y (data.length + c) := by
  classical
  let L_P : Lang := fun u =>
    decide (∃ w : Word, w.length ≤ T.eval (sndWord u).length ∧
      P.accepts (pairWord (fstWord u)
        (pairWord (pairWord (fstWord (sndWord u)) w) (sndWord (sndWord u)))) = true)
  have hNP : InNP L_P := by
    let uW : WordProg := .fst
    let wW : WordProg := .snd
    let dataW : WordProg := .comp .fst uW
    let zyW : WordProg := .comp .snd uW
    let zW : WordProg := .comp .fst zyW
    let yW : WordProg := .comp .snd zyW
    let V : WordProg :=
      (WordProg.notB (.lenLt (polyLenProg T zyW) wW)).andB
        (.comp P (.pair dataW (.pair (.pair zW wW) yW)))
    obtain ⟨TV, hTV⟩ := V.exists_clock
    refine ⟨V, TV, T, hTV, fun u => ?_⟩
    simp only [L_P, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw_len, hw_acc⟩
      have hw_u : w.length ≤ T.eval u.length :=
        le_trans hw_len (T.mono (sndWord_length_le u))
      refine ⟨w, hw_u, ?_⟩
      have hlenT : ((polyLenProg T zyW).eval (pairWord u w)).length = T.eval (sndWord u).length := by
        rw [eval_polyLenProg_length]
        simp [zyW, uW, WordProg.eval]
      dsimp only [V, uW, wW, dataW, zyW, zW, yW]
      rw [WordProg.accepts_andB, WordProg.accepts_notB]
      simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
        wordToBool_singleton, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, Nat.not_lt]
      refine ⟨?_, hw_acc⟩
      simpa [zyW, uW] using hlenT ▸ hw_len
    · rintro ⟨w, _, hw_acc⟩
      have hlenT : ((polyLenProg T zyW).eval (pairWord u w)).length = T.eval (sndWord u).length := by
        rw [eval_polyLenProg_length]
        simp [zyW, uW, WordProg.eval]
      dsimp only [V, uW, wW, dataW, zyW, zW, yW] at hw_acc
      rw [WordProg.accepts_andB, WordProg.accepts_notB] at hw_acc
      simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
        wordToBool_singleton, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, Nat.not_lt] at hw_acc
      refine ⟨w, ?_, hw_acc.2⟩
      simpa [zyW, uW, hlenT] using hw_acc.1
  obtain ⟨Q, TQ, hTQ, hQ⟩ := hPNP L_P hNP
  refine ⟨TQ, (encodeProg Q).length, fun data x y hnd => ?_⟩
  refine ⟨encodeProg Q ++ data, by rw [List.length_append]; omega, fun z => ?_⟩
  let inp := pairWord z y
  have hcost : Q.cost (pairWord data inp) ≤ TQ.eval (2 * data.length + 1 + inp.length) := by
    have h1 := (hTQ (pairWord data inp)).2
    simpa [pairWord_length] using h1
  refine ⟨Q.eval (pairWord data inp),
    runUniv_encode Q data inp (TQ.eval (2 * data.length + 1 + inp.length)) hcost, ?_⟩
  change Q.accepts (pairWord data (pairWord z y)) = decide (z = x)
  rw [hQ]
  simp only [L_P, fstWord_pairWord, sndWord_pairWord]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨w, hw_len, hw_acc⟩
    by_contra hne
    obtain ⟨out, hrun, hout⟩ := hnd.2 z w hne hw_len
    obtain ⟨P', data', heq, _, hval⟩ := (runUniv_eq_some_iff _ _ _ out).mp hrun
    have hdec := decodeProg_encodeProg P data
    rw [heq, decodeProg_encodeProg] at hdec
    simp only [Option.some.injEq, Prod.mk.injEq] at hdec
    obtain ⟨hP, hD⟩ := hdec
    rw [hP, hD] at hval
    rw [← hval] at hout
    change P.accepts _ = false at hout
    rw [hw_acc] at hout
    exact Bool.noConfusion hout
  · rintro rfl
    obtain ⟨w, hw_len, out, hrun, hout⟩ := hnd.1
    obtain ⟨P', data', heq, _, hval⟩ := (runUniv_eq_some_iff _ _ _ out).mp hrun
    have hdec := decodeProg_encodeProg P data
    rw [heq, decodeProg_encodeProg] at hdec
    simp only [Option.some.injEq, Prod.mk.injEq] at hdec
    obtain ⟨hP, hD⟩ := hdec
    rw [hP, hD] at hval
    rw [← hval] at hout
    exact ⟨w, hw_len, hout⟩

/-! ## Section 3: Pigeonhole Counting Lower Bounds and Advice-Free Factor-of-2 Sandwich -/

/-- The finite set of all binary words of length strictly less than `k`. -/
def wordsLt : Nat → Finset Word
  | 0 => ∅
  | k + 1 =>
    insert [] ((wordsLt k).image (List.cons false) ∪ (wordsLt k).image (List.cons true))

/-- Every word of length strictly less than `k` belongs to `wordsLt k`. -/
theorem mem_wordsLt : ∀ (k : Nat) (w : Word), w.length < k → w ∈ wordsLt k
  | 0, _, h => by omega
  | k + 1, [], _ => by simp [wordsLt]
  | k + 1, false :: w, h => by
    simp only [wordsLt, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    right; left
    exact ⟨w, mem_wordsLt k w (by simpa using h), rfl⟩
  | k + 1, true :: w, h => by
    simp only [wordsLt, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    right; right
    exact ⟨w, mem_wordsLt k w (by simpa using h), rfl⟩

/-- There are strictly fewer than `2 ^ k` binary words of length strictly less than `k`. -/
theorem card_wordsLt_lt : ∀ k : Nat, (wordsLt k).card < 2 ^ k
  | 0 => by simp [wordsLt]
  | k + 1 => by
    have ih := card_wordsLt_lt k
    have h1 : (wordsLt (k + 1)).card ≤
        1 + ((wordsLt k).image (List.cons false) ∪ (wordsLt k).image (List.cons true)).card := by
      change (insert ([] : Word)
        ((wordsLt k).image (List.cons false) ∪ (wordsLt k).image (List.cons true))).card ≤ _
      exact le_trans (Finset.card_insert_le _ _) (by omega)
    have h2 : ((wordsLt k).image (List.cons false) ∪ (wordsLt k).image (List.cons true)).card ≤
        (wordsLt k).card + (wordsLt k).card :=
      le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    rw [pow_succ']
    omega

/-- Fewer than `2 ^ k` words in any finite set `S` have `CND^t(x | y) < k`. -/
theorem card_cnd_lt_bound (t : Nat → Nat) (y : Word) (S : Finset Word) (k : Nat)
    [DecidablePred fun x => ∃ s < k, CNDLe t x y s] :
    (S.filter fun x => ∃ s < k, CNDLe t x y s).card < 2 ^ k := by
  classical
  let comp := S.filter fun x => ∃ s < k, CNDLe t x y s
  let witness : Word → Word := fun x =>
    if h : ∃ s < k, CNDLe t x y s then
      Classical.choose (Classical.choose_spec h).2
    else
      []
  have hmaps : ∀ x ∈ comp, witness x ∈ wordsLt k := by
    intro x hx
    simp only [comp, Finset.mem_filter] at hx
    have hspec := Classical.choose_spec (Classical.choose_spec hx.2).2
    have hslt := (Classical.choose_spec hx.2).1
    simp only [witness, dite_eq_left hx.2]
    exact mem_wordsLt k _ (lt_of_le_of_lt hspec.1 hslt)
  have hinj : Set.InjOn witness (comp : Set Word) := by
    intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_coe, comp, Finset.mem_filter] at hx₁ hx₂
    simp only [witness, dite_eq_left hx₁.2, dite_eq_left hx₂.2] at heq
    have h1 := (Classical.choose_spec (Classical.choose_spec hx₁.2).2).2
    have h2 := (Classical.choose_spec (Classical.choose_spec hx₂.2).2).2
    rw [heq] at h1
    exact h1.unique h2
  have hle : comp.card ≤ (wordsLt k).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
  exact lt_of_le_of_lt hle (card_wordsLt_lt k)

/-- Fewer than `2 ^ k` words in any finite set `S` have `CD^t(x | y) < k`. -/
theorem card_cd_lt_bound (t : Nat → Nat) (y : Word) (S : Finset Word) (k : Nat)
    [DecidablePred fun x => ∃ s < k, CDLe t x y s] :
    (S.filter fun x => ∃ s < k, CDLe t x y s).card < 2 ^ k := by
  classical
  let comp := S.filter fun x => ∃ s < k, CDLe t x y s
  let witness : Word → Word := fun x =>
    if h : ∃ s < k, CDLe t x y s then
      Classical.choose (Classical.choose_spec h).2
    else
      []
  have hmaps : ∀ x ∈ comp, witness x ∈ wordsLt k := by
    intro x hx
    simp only [comp, Finset.mem_filter] at hx
    have hspec := Classical.choose_spec (Classical.choose_spec hx.2).2
    have hslt := (Classical.choose_spec hx.2).1
    simp only [witness, dite_eq_left hx.2]
    exact mem_wordsLt k _ (lt_of_le_of_lt hspec.1 hslt)
  have hinj : Set.InjOn witness (comp : Set Word) := by
    intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_coe, comp, Finset.mem_filter] at hx₁ hx₂
    simp only [witness, dite_eq_left hx₁.2, dite_eq_left hx₂.2] at heq
    have h1 := (Classical.choose_spec (Classical.choose_spec hx₁.2).2).2
    have h2 := (Classical.choose_spec (Classical.choose_spec hx₂.2).2).2
    rw [heq] at h1
    exact h1.unique h2
  have hle : comp.card ≤ (wordsLt k).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
  exact lt_of_le_of_lt hle (card_wordsLt_lt k)

/-- **Flagship Theorem 2B: Exact Pigeonhole Counting Lower Bound (`CND` and `CD`).**
For every finite set `S` of binary words with `2 ≤ S.card`, every conditional input `y`, and every
time bound `t`, strictly more than half of the strings `x ∈ S` have `CND^t(x | y) ≥ Nat.log 2 |S| - 1`
(and likewise strictly more than half have `CD^t(x | y) ≥ Nat.log 2 |S| - 1`). -/
theorem bfl01_counting_lower_bound (t : Nat → Nat) (y : Word) (S : Finset Word)
    (hS : 2 ≤ S.card) :
    (∃ incomp : Finset Word, incomp ⊆ S ∧ S.card < 2 * incomp.card ∧
      ∀ x ∈ incomp, ∀ s < Nat.log 2 S.card - 1, ¬ CNDLe t x y s) ∧
    (∃ incomp : Finset Word, incomp ⊆ S ∧ S.card < 2 * incomp.card ∧
      ∀ x ∈ incomp, ∀ s < Nat.log 2 S.card - 1, ¬ CDLe t x y s) := by
  classical
  set k : Nat := Nat.log 2 S.card - 1
  have hlog_pos : 1 ≤ Nat.log 2 S.card := by
    have h := Nat.log_mono_right (b := 2) hS
    have h2 : Nat.log 2 2 = 1 := by decide
    omega
  have hpow_le : 2 * 2 ^ k ≤ S.card := by
    have hk1 : k + 1 = Nat.log 2 S.card := by omega
    rw [← pow_succ', hk1]
    exact Nat.pow_log_le_self 2 (by omega)
  constructor
  · have hcomp := card_cnd_lt_bound t y S k
    have hpart := Finset.card_filter_add_card_filter_not (s := S)
      (p := fun x => ∃ s < k, CNDLe t x y s)
    refine ⟨S.filter fun x => ¬ ∃ s < k, CNDLe t x y s, Finset.filter_subset _ _,
      by omega, fun x hx s hs hcnd => (Finset.mem_filter.mp hx).2 ⟨s, hs, hcnd⟩⟩
  · have hcomp := card_cd_lt_bound t y S k
    have hpart := Finset.card_filter_add_card_filter_not (s := S)
      (p := fun x => ∃ s < k, CDLe t x y s)
    refine ⟨S.filter fun x => ¬ ∃ s < k, CDLe t x y s, Finset.filter_subset _ _,
      by omega, fun x hx s hs hcd => (Finset.mem_filter.mp hx).2 ⟨s, hs, hcd⟩⟩

/-- At every length `n`, there exists a string `x : BinVec n` that is incompressible for `CD^t`
(and likewise one for `CND^t`) at every length `< n`. -/
theorem bfl01_incompressible_string_exists (t : Nat → Nat) (y : Word) (n : Nat) :
    (∃ x : BinVec n, ∀ s < n, ¬ CDLe t (List.ofFn x) y s) ∧
      (∃ x : BinVec n, ∀ s < n, ¬ CNDLe t (List.ofFn x) y s) := by
  classical
  let cube : Finset Word := (Finset.univ : Finset (BinVec n)).image List.ofFn
  have hcube_card : cube.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ List.ofFn_injective]
    simp [Fintype.card_pi]
  constructor
  · have hcomp := card_cd_lt_bound t y cube n
    have hlt : (cube.filter fun x => ∃ s < n, CDLe t x y s).card < cube.card := by
      rw [hcube_card]; exact hcomp
    obtain ⟨w, hw_mem, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [cube, Finset.mem_image, Finset.mem_univ, true_and] at hw_mem
    obtain ⟨x, rfl⟩ := hw_mem
    refine ⟨x, fun s hs hcd => hw_not ?_⟩
    simp only [Finset.mem_filter]
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), s, hs, hcd⟩
  · have hcomp := card_cnd_lt_bound t y cube n
    have hlt : (cube.filter fun x => ∃ s < n, CNDLe t x y s).card < cube.card := by
      rw [hcube_card]; exact hcomp
    obtain ⟨w, hw_mem, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [cube, Finset.mem_image, Finset.mem_univ, true_and] at hw_mem
    obtain ⟨x, rfl⟩ := hw_mem
    refine ⟨x, fun s hs hcnd => hw_not ?_⟩
    simp only [Finset.mem_filter]
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), s, hs, hcnd⟩

/-- **Unconditional Advice-Free Factor-of-2 `CD^p` Sandwich (BFL 2001).**
For every `L ∈ P`, there exist a polynomial clock `T` and constant `c₀` such that at every length
`n ≥ 1` with `|L^{=n}| ≥ 2`, EVERY `x ∈ L^{=n}` satisfies
`CD^T(x | 1^n) ≤ 2 * Nat.log 2 |L^{=n}| + 4 * Nat.log 2 n + c₀`, while strictly more than half of
`L^{=n}` satisfies `CD^T(x | 1^n) ≥ Nat.log 2 |L^{=n}| - 1`. -/
theorem bfl01_advice_free_cd_sandwich {L : Lang} (hL : InP L) :
    ∃ (T : PolyBound) (c₀ : Nat), ∀ {n : Nat}, 1 ≤ n → 2 ≤ (sliceSetLang L n).card →
      (∀ x ∈ sliceSetLang L n,
        CDLe (fun l => T.eval l) (List.ofFn x) (unary n)
          (2 * Nat.log 2 (sliceSetLang L n).card + 4 * Nat.log 2 n + c₀)) ∧
      (∃ incomp : Finset (BinVec n), incomp ⊆ sliceSetLang L n ∧
        (sliceSetLang L n).card < 2 * incomp.card ∧
        ∀ x ∈ incomp, ∀ s < Nat.log 2 (sliceSetLang L n).card - 1,
          ¬ CDLe (fun l => T.eval l) (List.ofFn x) (unary n) s) := by
  classical
  obtain ⟨T, c₀, hupper⟩ := bfl01_advice_free_cd_upper_bound hL
  refine ⟨T, c₀, fun {n} hn hcard => ⟨hupper hn, ?_⟩⟩
  let S_w : Finset Word := (sliceSetLang L n).image List.ofFn
  have hSw_card : S_w.card = (sliceSetLang L n).card :=
    Finset.card_image_of_injective _ List.ofFn_injective
  obtain ⟨incomp_w, hsub_w, hgt_w, hnot_w⟩ :=
    (bfl01_counting_lower_bound (fun l => T.eval l) (unary n) S_w (by omega)).2
  rw [hSw_card] at hgt_w hnot_w
  let incomp : Finset (BinVec n) :=
    (sliceSetLang L n).filter fun x => List.ofFn x ∈ incomp_w
  have hincomp_img : incomp.image List.ofFn = incomp_w := by
    ext w
    simp only [incomp, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hmem⟩, rfl⟩
      exact hmem
    · intro hw
      have hSw_mem := hsub_w hw
      simp only [S_w, Finset.mem_image] at hSw_mem
      obtain ⟨x, hx, rfl⟩ := hSw_mem
      exact ⟨x, ⟨hx, hw⟩, rfl⟩
  have hincomp_card : incomp.card = incomp_w.card := by
    rw [← hincomp_img, Finset.card_image_of_injective _ List.ofFn_injective]
  refine ⟨incomp, Finset.filter_subset _ _, by omega, fun x hx =>
    hnot_w (List.ofFn x) (Finset.mem_filter.mp hx).2⟩

/-! ## Section 4: Symmetry of Information for `CD^p` -/

/-- Pair distinguisher combining a distinguisher `P₁` for `x | []` and a conditional distinguisher
`P₂` for `y | x`. On `pairWord (lenPrefixPair d₁ d₂) (pairWord z [])`, checks that `z` is a
canonical pair `pairWord z₁ z₂`, `P₁` accepts `(d₁, (z₁, []))`, and `P₂` accepts `(d₂, (z₂, z₁))`. -/
def pairDistProg (P₁ P₂ : WordProg) : WordProg :=
  let kW : WordProg := .comp .fst .fst
  let bodyW : WordProg := .comp .snd .fst
  let d1W : WordProg := .takeBin kW bodyW
  let d2W : WordProg := .dropBin kW bodyW
  let zW : WordProg := .comp .fst .snd
  let z1W : WordProg := .comp .fst zW
  let z2W : WordProg := .comp .snd zW
  (WordProg.eqW zW (.pair z1W z2W)).andB
    ((WordProg.comp P₁ (.pair d1W (.pair z1W (.const [])))).andB
      (.comp P₂ (.pair d2W (.pair z2W z1W))))

/-- Exact additive code-length overhead of `pairDistProg P₁ P₂`. -/
theorem encodeProg_pairDistProg_length (P₁ P₂ : WordProg) :
    (encodeProg (pairDistProg P₁ P₂)).length =
      (encodeProg P₁).length + (encodeProg P₂).length + 261 := by
  simp only [pairDistProg, WordProg.andB, encodeProg, List.length_append, List.length_cons,
    List.length_nil, unary_length]
  omega

/-- Step-cost bound for `pairDistProg P₁ P₂`. -/
theorem cost_pairDistProg_le (P₁ P₂ : WordProg) (d₁ d₂ z : Word) :
    let data := lenPrefixPair d₁ d₂
    (pairDistProg P₁ P₂).cost (pairWord data (pairWord z [])) ≤
      P₁.cost (pairWord d₁ (pairWord (fstWord z) [])) +
        P₂.cost (pairWord d₂ (pairWord (sndWord z) (fstWord z))) +
        60 * data.length + 60 * (pairWord z []).length + 120 := by
  intro data
  have hd1 : (sndWord data).take (natOfBits (fstWord data)) = d₁ := lenPrefixPair_fst d₁ d₂
  have hd2 : (sndWord data).drop (natOfBits (fstWord data)) = d₂ := lenPrefixPair_snd d₁ d₂
  have hd1_le : d₁.length ≤ data.length := by
    simp only [data, lenPrefixPair, pairWord_length, List.length_append]
    omega
  have hd2_le : d₂.length ≤ data.length := by
    simp only [data, lenPrefixPair, pairWord_length, List.length_append]
    omega
  have hz1_le : (fstWord z).length ≤ z.length := fstWord_length_le z
  have hz2_le : (sndWord z).length ≤ z.length := sndWord_length_le z
  have hfst_le : (fstWord data).length ≤ data.length := fstWord_length_le data
  have hsnd_le : (sndWord data).length ≤ data.length := sndWord_length_le data
  dsimp only [pairDistProg, WordProg.andB]
  simp only [WordProg.cost, WordProg.eval, fstWord_pairWord, sndWord_pairWord, hd1, hd2,
    pairWord_length, List.length_nil, wordToBool_singleton]
  split_ifs <;> omega

/-- **Unconditional `CD` Subadditivity (Easy Direction of Symmetry of Information).**
If `CD^{t₁}(x | []) ≤ s₁` and `CD^{t₂}(y | x) ≤ s₂` (with monotone time bounds), then
`CD^{t'}(pairWord x y | []) ≤ s₁ + s₂ + 2 * Nat.log 2 s₁ + 264` for an explicit linear-overhead
time bound `t'`. -/
theorem bfl01_cd_pair_subadditive {t₁ t₂ : Nat → Nat} (ht₁ : Monotone t₁) (ht₂ : Monotone t₂)
    {x y : Word} {s₁ s₂ : Nat} (h₁ : CDLe t₁ x [] s₁) (h₂ : CDLe t₂ y x s₂) :
    CDLe (fun l => t₁ l + t₂ (2 * l + 1) + 60 * l + 180 * (s₁ + s₂) + 300)
      (pairWord x y) [] (s₁ + s₂ + 2 * Nat.log 2 s₁ + 264) := by
  obtain ⟨p₁, hp₁, hdist₁⟩ := h₁
  obtain ⟨p₂, hp₂, hdist₂⟩ := h₂
  obtain ⟨outx, hrunx, _⟩ := hdist₁ x
  obtain ⟨P₁, d₁, rfl, _, _⟩ := (runUniv_eq_some_iff p₁ _ _ outx).mp hrunx
  obtain ⟨outy, hruny, _⟩ := hdist₂ y
  obtain ⟨P₂, d₂, rfl, _, _⟩ := (runUniv_eq_some_iff p₂ _ _ outy).mp hruny
  rw [List.length_append] at hp₁ hp₂
  let data := lenPrefixPair d₁ d₂
  have hdata_len : data.length ≤ d₁.length + d₂.length + 2 * Nat.log 2 d₁.length + 3 :=
    lenPrefixPair_length_le d₁ d₂
  have hlog_d1 : Nat.log 2 d₁.length ≤ Nat.log 2 s₁ := Nat.log_mono_right (by omega)
  have hlog_le_self : Nat.log 2 s₁ ≤ s₁ := Nat.log_le_self 2 s₁
  have hdata_lin : data.length ≤ 3 * (s₁ + s₂) + 3 := by omega
  refine ⟨encodeProg (pairDistProg P₁ P₂) ++ data, ?_, fun z => ?_⟩
  · rw [List.length_append, encodeProg_pairDistProg_length]
    omega
  · obtain ⟨out₁, hrun₁, hout₁⟩ := hdist₁ (fstWord z)
    obtain ⟨P₁', d₁', heq₁, hc₁, hval₁⟩ := (runUniv_eq_some_iff _ _ _ out₁).mp hrun₁
    have hdec₁ := decodeProg_encodeProg P₁ d₁
    rw [heq₁, decodeProg_encodeProg] at hdec₁
    simp only [Option.some.injEq, Prod.mk.injEq] at hdec₁
    obtain ⟨hP1, hD1⟩ := hdec₁
    rw [hP1, hD1] at hc₁ hval₁
    have hz1_le : (pairWord (fstWord z) []).length ≤ (pairWord z []).length := by
      have := fstWord_length_le z
      simp only [pairWord_length, List.length_nil]
      omega
    have ht1_le : P₁.cost (pairWord d₁ (pairWord (fstWord z) [])) ≤ t₁ (pairWord z []).length :=
      le_trans hc₁ (ht₁ hz1_le)
    have hcost_all : (pairDistProg P₁ P₂).cost (pairWord data (pairWord z [])) ≤
        t₁ (pairWord z []).length + t₂ (2 * (pairWord z []).length + 1) +
          60 * (pairWord z []).length + 180 * (s₁ + s₂) + 300 := by
      by_cases hpair : z = pairWord (fstWord z) (sndWord z)
      · by_cases hz1x : fstWord z = x
        · obtain ⟨out₂, hrun₂, _⟩ := hdist₂ (sndWord z)
          obtain ⟨P₂', d₂', heq₂, hc₂, _⟩ := (runUniv_eq_some_iff _ _ _ out₂).mp hrun₂
          have hdec₂ := decodeProg_encodeProg P₂ d₂
          rw [heq₂, decodeProg_encodeProg] at hdec₂
          simp only [Option.some.injEq, Prod.mk.injEq] at hdec₂
          obtain ⟨hP2, hD2⟩ := hdec₂
          rw [hP2, hD2] at hc₂
          rw [← hz1x] at hc₂
          have hz2_le : (pairWord (sndWord z) (fstWord z)).length ≤
              2 * (pairWord z []).length + 1 := by
            have := fstWord_length_le z
            have := sndWord_length_le z
            simp only [pairWord_length, List.length_nil]
            omega
          have ht2_le : P₂.cost (pairWord d₂ (pairWord (sndWord z) (fstWord z))) ≤
              t₂ (2 * (pairWord z []).length + 1) := le_trans hc₂ (ht₂ hz2_le)
          have hbase := cost_pairDistProg_le P₁ P₂ d₁ d₂ z
          dsimp only at hbase
          dsimp only [data] at hdata_lin ⊢
          omega
        · have hp1_false : wordToBool (P₁.eval (pairWord d₁ (pairWord (fstWord z) []))) = false := by
            rw [hval₁, hout₁]
            simp [hz1x]
          have hd1 : (sndWord data).take (natOfBits (fstWord data)) = d₁ := lenPrefixPair_fst d₁ d₂
          have hd1_le : d₁.length ≤ data.length := by
            simp only [data, lenPrefixPair, pairWord_length, List.length_append]
            omega
          have hz1_l : (fstWord z).length ≤ z.length := fstWord_length_le z
          have hz2_l : (sndWord z).length ≤ z.length := sndWord_length_le z
          have hfst_l : (fstWord data).length ≤ data.length := fstWord_length_le data
          have hsnd_l : (sndWord data).length ≤ data.length := sndWord_length_le data
          dsimp only [pairDistProg, WordProg.andB]
          simp only [WordProg.cost, WordProg.eval, fstWord_pairWord, sndWord_pairWord, hd1,
            pairWord_length, List.length_nil, wordToBool_singleton]
          rw [decide_eq_true hpair, hp1_false]
          simp only [ite_true, Bool.false_eq_true, ite_false]
          simp only [pairWord_length, List.length_nil] at ht1_le
          omega
      · have hz1_l : (fstWord z).length ≤ z.length := fstWord_length_le z
        have hz2_l : (sndWord z).length ≤ z.length := sndWord_length_le z
        dsimp only [pairDistProg, WordProg.andB]
        simp only [WordProg.cost, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
          pairWord_length, List.length_nil, wordToBool_singleton]
        rw [decide_eq_false hpair]
        simp only [Bool.false_eq_true, ite_false]
        omega
    refine ⟨(pairDistProg P₁ P₂).eval (pairWord data (pairWord z [])),
      runUniv_encode (pairDistProg P₁ P₂) data (pairWord z []) _ hcost_all, ?_⟩
    change (pairDistProg P₁ P₂).accepts (pairWord data (pairWord z [])) =
      decide (z = pairWord x y)
    have hd1 : (sndWord data).take (natOfBits (fstWord data)) = d₁ := lenPrefixPair_fst d₁ d₂
    have hd2 : (sndWord data).drop (natOfBits (fstWord data)) = d₂ := lenPrefixPair_snd d₁ d₂
    dsimp only [pairDistProg]
    rw [WordProg.accepts_andB, WordProg.accepts_andB]
    simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord, hd1, hd2,
      wordToBool_singleton]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hpair, hacc1, hacc2⟩
      have hz1x : fstWord z = x := by
        rw [hval₁] at hacc1
        rw [hout₁] at hacc1
        simpa using hacc1
      obtain ⟨out₂, hrun₂, hout₂⟩ := hdist₂ (sndWord z)
      obtain ⟨P₂', d₂', heq₂, _, hval₂⟩ := (runUniv_eq_some_iff _ _ _ out₂).mp hrun₂
      have hdec₂ := decodeProg_encodeProg P₂ d₂
      rw [heq₂, decodeProg_encodeProg] at hdec₂
      simp only [Option.some.injEq, Prod.mk.injEq] at hdec₂
      obtain ⟨hP2, hD2⟩ := hdec₂
      rw [hP2, hD2] at hval₂
      rw [hz1x] at hacc2
      have hz2y : sndWord z = y := by
        rw [hval₂] at hacc2
        rw [hout₂] at hacc2
        simpa using hacc2
      rw [hpair, hz1x, hz2y]
    · rintro rfl
      have hz1 : fstWord (pairWord x y) = x := fstWord_pairWord x y
      have hz2 : sndWord (pairWord x y) = y := sndWord_pairWord x y
      refine ⟨by rw [hz1, hz2], ?_, ?_⟩
      · rw [hz1]
        have : P₁.eval (pairWord d₁ (pairWord x [])) = out₁ := by
          simpa [hz1] using hval₁
        rw [this]
        simpa [hz1] using hout₁
      · rw [hz1, hz2]
        obtain ⟨out₂, hrun₂, hout₂⟩ := hdist₂ y
        obtain ⟨P₂', d₂', heq₂, _, hval₂⟩ := (runUniv_eq_some_iff _ _ _ out₂).mp hrun₂
        have hdec₂ := decodeProg_encodeProg P₂ d₂
        rw [heq₂, decodeProg_encodeProg] at hdec₂
        simp only [Option.some.injEq, Prod.mk.injEq] at hdec₂
        obtain ⟨hP2, hD2⟩ := hdec₂
        rw [hP2, hD2] at hval₂
        rw [hval₂]
        simpa using hout₂

/-- The finite fiber of `m`-bit strings `y'` such that `P` generates `pairWord x y'` from some
data string of length at most `s`. -/
noncomputable def genFiber (P : WordProg) (s : Nat) {n : Nat} (x : BinVec n) (m : Nat) :
    Finset (BinVec m) := by
  classical
  exact Finset.univ.filter fun y' : BinVec m =>
    ∃ d ∈ wordsLt (s + 1), P.eval (pairWord d []) = pairWord (List.ofFn x) (List.ofFn y')

/-- The finite set of `n`-bit strings `x'` whose `genFiber` has cardinality at least `2 ^ k`. -/
noncomputable def heavyFiberSet (P : WordProg) (s n m k : Nat) : Finset (BinVec n) := by
  classical
  exact Finset.univ.filter fun x' : BinVec n => 2 ^ k ≤ (genFiber P s x' m).card

/-- Double-counting bound on fibers: the sum of fiber sizes across all `x' : BinVec n` is strictly
smaller than `2 ^ (s + 1)`. -/
theorem sum_card_genFiber_lt (P : WordProg) (s n m : Nat) :
    ∑ x' : BinVec n, (genFiber P s x' m).card < 2 ^ (s + 1) := by
  classical
  let total : Finset (BinVec n × BinVec m) :=
    Finset.univ.sigma (fun x' : BinVec n => genFiber P s x' m) |>.map
      ⟨fun a => (a.1, a.2), fun a b h => by
        cases a; cases b; simp only [Prod.mk.injEq] at h; congr; exact h.1; exact h.2⟩
  have hsum_eq : ∑ x' : BinVec n, (genFiber P s x' m).card = total.card := by
    rw [Finset.card_map, Finset.card_sigma]
  rw [hsum_eq]
  let wit : BinVec n × BinVec m → Word := fun xy =>
    if h : ∃ d ∈ wordsLt (s + 1),
        P.eval (pairWord d []) = pairWord (List.ofFn xy.1) (List.ofFn xy.2) then
      Classical.choose h
    else
      []
  have hmaps : ∀ xy ∈ total, wit xy ∈ wordsLt (s + 1) := by
    intro xy hxy
    simp only [total, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and] at hxy
    obtain ⟨⟨x', y'⟩, hy', rfl⟩ := hxy
    simp only [genFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hy'
    dsimp only [wit]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact absurd hy' h
  have hinj : Set.InjOn wit (total : Set (BinVec n × BinVec m)) := by
    intro xy₁ h₁ xy₂ h₂ heq
    simp only [Finset.mem_coe, total, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ,
      true_and] at h₁ h₂
    obtain ⟨⟨x₁, y₁⟩, hy₁, rfl⟩ := h₁
    obtain ⟨⟨x₂, y₂⟩, hy₂, rfl⟩ := h₂
    simp only [genFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    dsimp only [wit] at heq
    split_ifs at heq with h1 h2
    · have he1 : P.eval (pairWord (Classical.choose h1) []) =
          pairWord (List.ofFn x₁) (List.ofFn y₁) := (Classical.choose_spec h1).2
      have he2 : P.eval (pairWord (Classical.choose h2) []) =
          pairWord (List.ofFn x₂) (List.ofFn y₂) := (Classical.choose_spec h2).2
      rw [heq] at he1
      have hpair : pairWord (List.ofFn x₁) (List.ofFn y₁) =
          pairWord (List.ofFn x₂) (List.ofFn y₂) := he1.symm.trans he2
      have hx : x₁ = x₂ := List.ofFn_injective (by simpa using congrArg fstWord hpair)
      have hy : y₁ = y₂ := List.ofFn_injective (by simpa using congrArg sndWord hpair)
      exact Prod.ext hx hy
    · exact absurd hy₂ h2
    · exact absurd hy₁ h1
    · exact absurd hy₁ h1
  have hle : total.card ≤ (wordsLt (s + 1)).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
  exact lt_of_le_of_lt hle (card_wordsLt_lt (s + 1))

/-- Cardinality bound on the heavy-fiber set: whenever `k ≤ s`,
`(heavyFiberSet P s n m k).card < 2 ^ (s + 1 - k)`, hence `Nat.log 2 (heavyFiberSet P s n m k).card ≤ s - k`. -/
theorem card_heavyFiberSet_lt (P : WordProg) {s n m k : Nat} (hks : k ≤ s) :
    (heavyFiberSet P s n m k).card < 2 ^ (s + 1 - k) ∧
      Nat.log 2 (heavyFiberSet P s n m k).card ≤ s - k := by
  have hmul : 2 ^ k * (heavyFiberSet P s n m k).card < 2 ^ (s + 1) := by
    calc
      2 ^ k * (heavyFiberSet P s n m k).card =
          ∑ _x' ∈ heavyFiberSet P s n m k, 2 ^ k := by simp [Nat.mul_comm]
      _ ≤ ∑ x' ∈ heavyFiberSet P s n m k, (genFiber P s x' m).card := by
        apply Finset.sum_le_sum
        intro x' hx'
        exact (Finset.mem_filter.mp hx').2
      _ ≤ ∑ x' : BinVec n, (genFiber P s x' m).card :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ < 2 ^ (s + 1) := sum_card_genFiber_lt P s n m
  have hpow : 2 ^ (s + 1) = 2 ^ k * 2 ^ (s + 1 - k) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow] at hmul
  have hlt : (heavyFiberSet P s n m k).card < 2 ^ (s + 1 - k) :=
    Nat.lt_of_mul_lt_mul_left hmul
  refine ⟨hlt, ?_⟩
  by_cases h0 : (heavyFiberSet P s n m k).card = 0
  · rw [h0]; simp
  · have hlog_lt : Nat.log 2 (heavyFiberSet P s n m k).card < s + 1 - k :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).mpr hlt
    omega

/-- Nondeterministic fiber distinguisher for `genFiber P s x m`: given data `(p, r)` and candidate
`((z, d), (x, 1^m))`, checks `|z| = m`, `|d| ≤ s`, `P(d, []) = pairWord x z`, and `natOfBits z % p = r`. -/
def ndFiberDistProg (P : WordProg) (s : Nat) : WordProg :=
  let pW : WordProg := .comp .halfFst .fst
  let rW : WordProg := .comp .halfSnd .fst
  let zdW : WordProg := .comp .fst .snd
  let zW : WordProg := .comp .fst zdW
  let dW : WordProg := .comp .snd zdW
  let xyW : WordProg := .comp .snd .snd
  let xW : WordProg := .comp .fst xyW
  let mW : WordProg := .comp .snd xyW
  (WordProg.lenEq zW mW).andB
    ((WordProg.notB (.lenLt (.const (unary s)) dW)).andB
      ((WordProg.eqW (.comp P (.pair dW (.const []))) (.pair xW zW)).andB
        (.eqW (.modW zW pW) (.modW rW pW))))

/-- **Unconditional Fiber Double-Counting & Prime-Isolation Decomposition (BFL 2001).**
For any generator `P`, length bound `s`, and `(x, y)` (`|x| = n ≥ 1`, `|y| = m ≥ 1`) generated by
`P` from data of length at most `s`, setting `k = Nat.log 2 (genFiber P s x m).card`:
1. `k ≤ s`, and `x ∈ heavyFiberSet P s n m k` with `Nat.log 2 (heavyFiberSet P s n m k).card ≤ s - k`;
2. `y` has **unconditional** nondeterministic distinguishing complexity
   `CND^T(y | (x, 1^m)) ≤ 2 * k + 4 * Nat.log 2 m + c_y` (where `T` and `c_y` depend only on `P, s`);
3. `x` is prime-isolated in `heavyFiberSet P s n m k` with payload length `≤ 2 * (s - k) + 4 * Nat.log 2 n + 20`;
4. the two prime-isolation payload lengths sum to at most `2 * s + 4 * Nat.log 2 n + 4 * Nat.log 2 m + 40`. -/
theorem bfl01_symmetry_fiber_isolation (P : WordProg) (s : Nat) :
    ∃ (T : PolyBound) (c_y : Nat),
      ∀ {n m : Nat}, 1 ≤ n → 1 ≤ m → ∀ (x : BinVec n) (y : BinVec m),
        (∃ d : Word, d.length ≤ s ∧ P.eval (pairWord d []) = pairWord (List.ofFn x) (List.ofFn y)) →
        let k := Nat.log 2 (genFiber P s x m).card
        k ≤ s ∧
        x ∈ heavyFiberSet P s n m k ∧
        Nat.log 2 (heavyFiberSet P s n m k).card ≤ s - k ∧
        CNDLe (fun l => T.eval l) (List.ofFn y) (pairWord (List.ofFn x) (unary m))
          (2 * k + 4 * Nat.log 2 m + c_y) ∧
        (∃ px py : Nat, px.Prime ∧ py.Prime ∧
          PrimeIsolates px (heavyFiberSet P s n m k) x ∧
          PrimeIsolates py (genFiber P s x m) y ∧
          (primePairPayload px (natOfBits (List.ofFn x) % px)).length +
            (primePairPayload py (natOfBits (List.ofFn y) % py)).length ≤
            2 * s + 4 * Nat.log 2 n + 4 * Nat.log 2 m + 40) := by
  obtain ⟨Td, hTd⟩ := (ndFiberDistProg P s).exists_clock
  set T : PolyBound := (Td.comp (linearInputScale 6 20)).add (PolyBound.const s)
  refine ⟨T, (encodeProg (ndFiberDistProg P s)).length + 20, fun {n m} hn hm x y hgen => ?_⟩
  intro k
  obtain ⟨d₀, hd₀_le, hd₀_eval⟩ := hgen
  have hy_mem : y ∈ genFiber P s x m := by
    simp only [genFiber, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨d₀, mem_wordsLt (s + 1) d₀ (by omega), hd₀_eval⟩
  have hfib_pos : 1 ≤ (genFiber P s x m).card := Finset.card_pos.mpr ⟨y, hy_mem⟩
  have hfib_lt : (genFiber P s x m).card < 2 ^ (s + 1) := by
    have h1 : (genFiber P s x m).card ≤ ∑ x' : BinVec n, (genFiber P s x' m).card :=
      Finset.single_le_sum (f := fun x' => (genFiber P s x' m).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    exact lt_of_le_of_lt h1 (sum_card_genFiber_lt P s n m)
  have hks : k ≤ s := by
    have hlog_lt : k < s + 1 :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr hfib_lt
    omega
  have hx_heavy : x ∈ heavyFiberSet P s n m k := by
    simp only [heavyFiberSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.pow_log_le_self 2 (by omega)
  have hheavy_log : Nat.log 2 (heavyFiberSet P s n m k).card ≤ s - k :=
    (card_heavyFiberSet_lt P hks).2
  obtain ⟨px, hpx_prime, hpx_iso, hpx_len, _⟩ :=
    bfl01_prime_pair_encoding_length hn (heavyFiberSet P s n m k) hx_heavy
  obtain ⟨py, hpy_prime, hpy_iso, hpy_len, hpy_lin⟩ :=
    bfl01_prime_pair_encoding_length hm (genFiber P s x m) hy_mem
  let ry : Nat := natOfBits (List.ofFn y) % py
  have hry_lt : ry < py := Nat.mod_lt _ hpy_prime.pos
  let data_y : Word := primePairPayload py ry
  have hdatay_log : data_y.length ≤ 2 * k + 4 * Nat.log 2 m + 20 := hpy_len
  have hdatay_lin : data_y.length ≤ 6 * m + 20 := hpy_lin
  let cond_y : Word := pairWord (List.ofFn x) (unary m)
  have hcost_y : ∀ z d : Word,
      (ndFiberDistProg P s).cost (pairWord data_y (pairWord (pairWord z d) cond_y)) ≤
        T.eval (pairWord (pairWord z d) cond_y).length := by
    intro z d
    let inp := pairWord (pairWord z d) cond_y
    have hdata_le : data_y.length ≤ 6 * inp.length + 20 := by
      have hm_le : m ≤ inp.length := by
        simp only [inp, cond_y, pairWord_length, unary_length]
        omega
      omega
    have h1 := (hTd (pairWord data_y inp)).2
    have h2 := Td.mono (pairWord_length_le_linearInputScale hdata_le)
    have h3 := Td.eval_comp_le (linearInputScale 6 20) inp.length
    have h4 := (Td.comp (linearInputScale 6 20)).eval_add_le (PolyBound.const s) inp.length
    change (ndFiberDistProg P s).cost (pairWord data_y inp) ≤
      ((Td.comp (linearInputScale 6 20)).add (PolyBound.const s)).eval inp.length
    omega
  have hacc_eval : ∀ z d : Word,
      (ndFiberDistProg P s).accepts (pairWord data_y (pairWord (pairWord z d) cond_y)) =
        decide (z.length = m ∧ d.length ≤ s ∧
          P.eval (pairWord d []) = pairWord (List.ofFn x) z ∧ natOfBits z % py = ry) := by
    intro z d
    have hp_dec : natOfBits (halfFst data_y) = py := natOfBits_halfFst_primePairPayload py ry
    have hr_dec : natOfBits (halfSnd data_y) = ry := natOfBits_halfSnd_primePairPayload hry_lt
    have hr_mod : ry % py = ry := Nat.mod_eq_of_lt hry_lt
    have hiff : (natToBits (natOfBits z % py) = natToBits ry) ↔ natOfBits z % py = ry := by
      constructor
      · intro h
        have := congrArg natOfBits h
        rwa [natOfBits_natToBits, natOfBits_natToBits] at this
      · intro h; rw [h]
    dsimp only [ndFiberDistProg, cond_y]
    rw [WordProg.accepts_andB, WordProg.accepts_andB, WordProg.accepts_andB, WordProg.accepts_notB]
    simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length,
      hp_dec, hr_dec, hr_mod, wordToBool_singleton]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      Nat.not_lt, hiff]
  have hcnd_y : CNDLe (fun l => T.eval l) (List.ofFn y) cond_y (2 * k + 4 * Nat.log 2 m +
      ((encodeProg (ndFiberDistProg P s)).length + 20)) := by
    refine ⟨encodeProg (ndFiberDistProg P s) ++ data_y, ?_, ?_, ?_⟩
    · rw [List.length_append]
      omega
    · have hd0_T : d₀.length ≤ T.eval (pairWord (List.ofFn y) cond_y).length := by
        have h4 := (Td.comp (linearInputScale 6 20)).eval_add_le (PolyBound.const s)
          (pairWord (List.ofFn y) cond_y).length
        simp only [PolyBound.eval_const] at h4
        change d₀.length ≤ ((Td.comp (linearInputScale 6 20)).add (PolyBound.const s)).eval _
        omega
      refine ⟨d₀, hd0_T, (ndFiberDistProg P s).eval
          (pairWord data_y (pairWord (pairWord (List.ofFn y) d₀) cond_y)),
        runUniv_encode (ndFiberDistProg P s) data_y _ _ (hcost_y (List.ofFn y) d₀), ?_⟩
      change (ndFiberDistProg P s).accepts _ = true
      rw [hacc_eval]
      simp [hd₀_le, hd₀_eval, ry]
    · intro z d hne _
      refine ⟨(ndFiberDistProg P s).eval
          (pairWord data_y (pairWord (pairWord z d) cond_y)),
        runUniv_encode (ndFiberDistProg P s) data_y _ _ (hcost_y z d), ?_⟩
      change (ndFiberDistProg P s).accepts _ = false
      rw [hacc_eval]
      apply decide_eq_false
      rintro ⟨hz_len, hd_le, hd_eq, hz_mod⟩
      obtain ⟨y', rfl⟩ := exists_ofFn_of_length hz_len
      have hy'_mem : y' ∈ genFiber P s x m := by
        simp only [genFiber, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨d, mem_wordsLt (s + 1) d (by omega), hd_eq⟩
      exact hne (congrArg List.ofFn (hpy_iso y' hy'_mem hz_mod))
  refine ⟨hks, hx_heavy, hheavy_log, hcnd_y, px, py, hpx_prime, hpy_prime, hpx_iso, hpy_iso, ?_⟩
  omega

/-- **Flagship Theorem 2C: Symmetry of Information for `CD^p` (BFL 2001).**
Combines:
1. Unconditional subadditivity: `CD(x, y) ≤ CD(x) + CD(y | x) + 2 * log₂(CD(x)) + 264`;
2. Unconditional fiber decomposition: every generated pair `(x, y)` splits into a `CND^{poly}`
   bound `≤ 2 * k + O(log m)` for `y | (x, 1^m)` and a prime-isolated heavy-fiber set for `x` of
   size `≤ 2 ^ (s - k)` whose payload lengths sum to `2 * s + O(log n + log m)`;
3. Conditional deterministic symmetry: whenever the heavy-fiber slice `heavyFiberSet P s n m k`
   and the conditional fiber `genFiber P s x m` are recognized by languages in `InP` (as follows
   from `P = NP` via `PH = P` and approximate counting), BOTH `x | 1^n` and `y | 1^m` possess
   deterministic `CD^{poly}` descriptions of lengths summing to `≤ 2 * s + 4 * log₂ n + 4 * log₂ m + c_x + c_y`. -/
theorem bfl01_cd_symmetry_of_information :
    (∀ {t₁ t₂ : Nat → Nat}, Monotone t₁ → Monotone t₂ → ∀ {x y : Word} {s₁ s₂ : Nat},
      CDLe t₁ x [] s₁ → CDLe t₂ y x s₂ →
        CDLe (fun l => t₁ l + t₂ (2 * l + 1) + 60 * l + 180 * (s₁ + s₂) + 300)
          (pairWord x y) [] (s₁ + s₂ + 2 * Nat.log 2 s₁ + 264)) ∧
    (∀ (P : WordProg) (s : Nat), ∃ (T : PolyBound) (c_y : Nat),
      ∀ {n m : Nat} (_hn : 1 ≤ n) (_hm : 1 ≤ m) (x : BinVec n) (y : BinVec m),
        (∃ d : Word, d.length ≤ s ∧ P.eval (pairWord d []) = pairWord (List.ofFn x) (List.ofFn y)) →
        let k := Nat.log 2 (genFiber P s x m).card
        k ≤ s ∧
        Nat.log 2 (heavyFiberSet P s n m k).card ≤ s - k ∧
        CNDLe (fun l => T.eval l) (List.ofFn y) (pairWord (List.ofFn x) (unary m))
          (2 * k + 4 * Nat.log 2 m + c_y)) ∧
    (∀ {P : WordProg} {s n m : Nat} (_hn : 1 ≤ n) (_hm : 1 ≤ m) (x : BinVec n) (y : BinVec m),
      (∃ d : Word, d.length ≤ s ∧ P.eval (pairWord d []) = pairWord (List.ofFn x) (List.ofFn y)) →
      let k := Nat.log 2 (genFiber P s x m).card
      ∀ {Lx Ly : Lang}, InP Lx → InP Ly →
        sliceSetLang Lx n = heavyFiberSet P s n m k →
        sliceSetLang Ly m = genFiber P s x m →
        ∃ (Tx Ty : PolyBound) (cx cy sx sy : Nat),
          CDLe (fun l => Tx.eval l) (List.ofFn x) (unary n) sx ∧
          CDLe (fun l => Ty.eval l) (List.ofFn y) (unary m) sy ∧
          sx + sy ≤ 2 * s + 4 * Nat.log 2 n + 4 * Nat.log 2 m + cx + cy) := by
  refine ⟨fun {_ _} ht₁ ht₂ {_ _ _ _} h₁ h₂ => bfl01_cd_pair_subadditive ht₁ ht₂ h₁ h₂, ?_, ?_⟩
  · intro P s
    obtain ⟨T, c_y, h⟩ := bfl01_symmetry_fiber_isolation P s
    refine ⟨T, c_y, fun hn hm x y hgen => ?_⟩
    obtain ⟨h1, _, h3, h4, _⟩ := h hn hm x y hgen
    exact ⟨h1, h3, h4⟩
  · intro P s n m hn hm x y hgen k Lx Ly hLx hLy hSx hSy
    obtain ⟨_, _, h⟩ := bfl01_symmetry_fiber_isolation P s
    obtain ⟨hks, hx_heavy, hheavy_log, _, _⟩ := h hn hm x y hgen
    obtain ⟨d₀, hd₀_le, hd₀_eval⟩ := hgen
    have hy_mem : y ∈ genFiber P s x m := by
      simp only [genFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨d₀, mem_wordsLt (s + 1) d₀ (by omega), hd₀_eval⟩
    obtain ⟨Tx, cx, hCDx⟩ := bfl01_advice_free_cd_upper_bound hLx
    obtain ⟨Ty, cy, hCDy⟩ := bfl01_advice_free_cd_upper_bound hLy
    have hx_cd := hCDx hn x (by rwa [hSx])
    have hy_cd := hCDy hm y (by rwa [hSy])
    rw [hSx] at hx_cd
    rw [hSy] at hy_cd
    refine ⟨Tx, Ty, cx, cy,
      2 * Nat.log 2 (heavyFiberSet P s n m k).card + 4 * Nat.log 2 n + cx,
      2 * Nat.log 2 (genFiber P s x m).card + 4 * Nat.log 2 m + cy,
      hx_cd, hy_cd, ?_⟩
    dsimp only [k] at hks hheavy_log ⊢
    omega

end PNP.BFL01

