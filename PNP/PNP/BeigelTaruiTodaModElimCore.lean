/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import PNP.BeigelTaruiModulusPolyCore

/-!
# Beigel–Tarui (1994) `MOD_m` Elimination, Layer Absorption, and Derandomized Compilation

This module formalizes the core elimination and collapse steps of Richard Beigel and Jun Tarui,
*"On `ACC`"*, *Computational Complexity* 4(4):350–366, 1994 (`doi:10.1007/bf01263423`):

1. **Exact Prime-Power `MOD_{p^e}` Polynomial via Lucas's Theorem:**
   - Proves `prime_pow_dvd_iff_forall_choose`: for any prime `p`, exponent `e`, and natural number
     `S`, `p ^ e ∣ S ↔ ∀ j < e, p ∣ Nat.choose S (p ^ j)`.
   - Constructs `modPrimePowPoly p e Ps` of degree `≤ (p ^ e - 1) * d` computing `MOD_{p^e}`
     modulo `p`, and amplifies it via `beigelTaruiPoly k` to modulo `p ^ k` in degree
     `(2 * k - 1) * (p ^ e - 1) * d`.

2. **Exact Composite `MOD_m` Factorization (`m = ∏_{j=1}^r p_j^{e_j}`):**
   - Extracts `primePowerFactors m` with `length ≤ Nat.log 2 m` and proves the Chinese Remainder
     equivalence `S % m ≠ 0 ↔ ∃ pe ∈ primePowerFactors m, S % (pe.1 ^ pe.2) ≠ 0`, together with
     the exact Boolean `OR` polynomial combiner `exactOrPoly`.

3. **Beigel–Tarui `SYM ∘ MOD` Layer Absorption (`absorbModPolyLayer` & `collapseModLayerChain`):**
   - Defines uniform modular polynomial layers `ModPolyLayer W_in W_out` and top symmetric gates
     over nonnegative multilinear polynomials `SymOverPoly W`.
   - Proves `absorbModPolyLayer_spec`: absorbing a `ModPolyLayer` of prime `p` and degree `δ` into
     a top `SymOverPoly` of degree `t` and total weight `≤ B` yields a new `SymOverPoly` on the
     lower layer of degree `t * (2 * k - 1) * δ` (with `k = Nat.log p B + 1`) and modulus `p ^ k`,
     computing the exact same Boolean function on every input.
   - Iterates absorption over any depth-`L` `ModLayerChain` and supports parallel bundling of `T`
     independent trials sharing the same input variables.

4. **Finite-Counting Derandomization & Multi-Output `ACC⁰[m]` Compilation:**
   - Proves `adleman_multi_trial_derandomize` and `sym_sum_exact_recovery` using pure exact
     natural-number counting (`C(T, K) ≤ T ^ K` with error `≤ 1 / (4 * T)` and `K = n + 1`),
     collapsing `T` randomized trials into ONE deterministic top symmetric gate with exact
     integer-division recovery `(Y + M₀) / T = v`.
   - Compiles arbitrary depth-`d` multi-output `ACC⁰[m]` circuits both for general composite
     `m ≥ 2` (into `ModLayerChain` of depth `1 + (r + 1) * d`) and directly modulo `p` for
     prime-power `m = p ^ e` (achieving strictly linear depth exponent `d + 1`).
-/

namespace PNP.BeigelTarui

open Finset Polynomial PNP.WilliamsACC0Bridge

/-! ## Section 1: Lucas's Theorem & Exact Prime-Power `MOD_{p^e}` Polynomials -/

/-- By Lucas's theorem, `Nat.choose S (p ^ j)` equals the `j`-th base-`p` digit `(S / p ^ j) % p`
modulo prime `p`. -/
theorem lucas_choose_prime_pow {p : ℕ} [Fact p.Prime] (S : ℕ) :
    ∀ j : ℕ, Nat.choose S (p ^ j) ≡ (S / p ^ j) % p [MOD p]
  | 0 => by
      simp only [pow_zero, Nat.choose_one_right, Nat.div_one]
      exact (Nat.mod_modEq S p).symm
  | j + 1 => by
      have hdiv : S / p ^ (j + 1) = (S / p) / p ^ j := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [hdiv]
      have hstep := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := S)
        (k := p ^ (j + 1))
      have hmod0 : p ^ (j + 1) % p = 0 := by
        rw [pow_succ', Nat.mul_mod_right]
      have hdivp : p ^ (j + 1) / p = p ^ j := by
        rw [pow_succ', Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
      rw [hmod0, hdivp, Nat.choose_zero_right, one_mul] at hstep
      exact hstep.trans (lucas_choose_prime_pow (S / p) j)

/-- Exact prime-power divisibility criterion from Lucas's theorem:
`p ^ e ∣ S ↔ ∀ j < e, p ∣ Nat.choose S (p ^ j)`. -/
theorem prime_pow_dvd_iff_forall_choose {p : ℕ} [Fact p.Prime] (e S : ℕ) :
    p ^ e ∣ S ↔ ∀ j < e, p ∣ Nat.choose S (p ^ j) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  induction e generalizing S with
  | zero => simp
  | succ e ih =>
      constructor
      · intro hd j hj
        have hpS : p ∣ S := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero e)) hd
        have hpe : p ^ e ∣ S / p := by
          obtain ⟨q, hq⟩ := hd
          refine ⟨q, ?_⟩
          rw [hq, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp]
        cases j with
        | zero => simpa using hpS
        | succ j' =>
            have hchoose := lucas_choose_prime_pow (p := p) S (j' + 1)
            have hchoose' := lucas_choose_prime_pow (p := p) (S / p) j'
            have hdiv : S / p ^ (j' + 1) = (S / p) / p ^ j' := by
              rw [pow_succ', Nat.div_div_eq_div_mul]
            rw [hdiv] at hchoose
            have hmod : Nat.choose S (p ^ (j' + 1)) ≡ Nat.choose (S / p) (p ^ j') [MOD p] :=
              hchoose.trans hchoose'.symm
            have hd' : p ∣ Nat.choose (S / p) (p ^ j') := (ih (S / p)).mp hpe j' (by omega)
            rw [Nat.dvd_iff_mod_eq_zero] at hd' ⊢
            rw [Nat.ModEq] at hmod
            exact hmod.trans hd'
      · intro hall
        have hpS : p ∣ S := by
          simpa using hall 0 (Nat.succ_pos e)
        have hpe : p ^ e ∣ S / p := by
          refine (ih (S / p)).mpr fun j' hj' => ?_
          have hd := hall (j' + 1) (by omega)
          have hchoose := lucas_choose_prime_pow (p := p) S (j' + 1)
          have hchoose' := lucas_choose_prime_pow (p := p) (S / p) j'
          have hdiv : S / p ^ (j' + 1) = (S / p) / p ^ j' := by
            rw [pow_succ', Nat.div_div_eq_div_mul]
          rw [hdiv] at hchoose
          have hmod : Nat.choose (S / p) (p ^ j') ≡ Nat.choose S (p ^ (j' + 1)) [MOD p] :=
            hchoose'.trans hchoose.symm
          rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
          rw [Nat.ModEq] at hmod
          exact hmod.trans hd
        obtain ⟨q, hq⟩ := hpe
        refine ⟨q, ?_⟩
        calc
          S = p * (S / p) := (Nat.mul_div_cancel' hpS).symm
          _ = p * (p ^ e * q) := by rw [hq]
          _ = p ^ (e + 1) * q := by rw [pow_succ', mul_assoc]

/-- Geometric sum identity in `ℕ`: for `1 ≤ p`, `∑ j < e, (p - 1) * p ^ j = p ^ e - 1`. -/
theorem sum_range_pred_mul_pow {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    ∑ j ∈ range e, (p - 1) * p ^ j = p ^ e - 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [sum_range_succ, ih, pow_succ']
      have hpos : 1 ≤ p ^ e := Nat.one_le_pow e p hp
      have hmul : (p - 1) * p ^ e + p ^ e = p * p ^ e := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp)]
      omega

/-- Exact integer polynomial representing `MOD_{p^e}` modulo prime `p`:
`Q_{p^e}(P) = 1 - ∏_{j=0}^{e-1} (1 - (e_{p^j}(P))^{p - 1})`. -/
def modPrimePowPoly {w n : ℕ} (p e : ℕ) (Ps : Fin w → MLPoly n) : MLPoly n :=
  MLPoly.sub (MLPoly.const 1)
    (MLPoly.finProd fun j : Fin e =>
      MLPoly.sub (MLPoly.const 1) (MLPoly.pow (elemSymPoly (p ^ j.val) Ps) (p - 1)))

/-- Degree bound for `modPrimePowPoly`: `deg(Q_{p^e}(P)) ≤ (p ^ e - 1) * d` whenever `1 ≤ p`. -/
theorem modPrimePowPoly_hasDegAtMost {w n p e d : ℕ} (hp : 1 ≤ p) (Ps : Fin w → MLPoly n)
    (hPs : ∀ i, (Ps i).HasDegAtMost d) :
    (modPrimePowPoly p e Ps).HasDegAtMost ((p ^ e - 1) * d) := by
  unfold modPrimePowPoly
  refine MLPoly.hasDegAtMost_sub ((MLPoly.hasDegAtMost_const 1).mono (Nat.zero_le _)) ?_
  have hfp := MLPoly.hasDegAtMost_finProd
    (fun j : Fin e =>
      MLPoly.sub (MLPoly.const 1) (MLPoly.pow (elemSymPoly (p ^ j.val) Ps) (p - 1)))
    (fun j : Fin e => (p - 1) * (p ^ j.val * d))
    (fun j => MLPoly.hasDegAtMost_sub ((MLPoly.hasDegAtMost_const 1).mono (Nat.zero_le _))
      (MLPoly.hasDegAtMost_pow (elemSymPoly_hasDegAtMost Ps hPs) (p - 1)))
  refine hfp.mono ?_
  have hsum : ∑ j : Fin e, (p - 1) * (p ^ j.val * d) = (p ^ e - 1) * d := by
    calc
      ∑ j : Fin e, (p - 1) * (p ^ j.val * d)
          = ∑ j : Fin e, ((p - 1) * p ^ j.val) * d := by
            refine sum_congr rfl fun j _ => by ring
      _ = (∑ j : Fin e, (p - 1) * p ^ j.val) * d := (Finset.sum_mul ..).symm
      _ = (∑ j ∈ range e, (p - 1) * p ^ j) * d := by
            rw [Fin.sum_univ_eq_sum_range (fun j => (p - 1) * p ^ j)]
      _ = (p ^ e - 1) * d := by rw [sum_range_pred_mul_pow hp e]
  exact le_of_eq hsum

/-- Exact mod-`p` evaluation of `modPrimePowPoly p e Ps`: whenever `Ps i` evaluates to `bit(b i)`
modulo prime `p`, `(modPrimePowPoly p e Ps).eval x ≡ bit(countTrue b % p^e ≠ 0) [ZMOD p]`. -/
theorem modPrimePowPoly_eval_modEq {w n p e : ℕ} [Fact p.Prime] (Ps : Fin w → MLPoly n)
    (b : Fin w → Bool) (x : Fin n → Bool)
    (h : ∀ i, (Ps i).eval x ≡ (if b i then 1 else 0) [ZMOD (p : ℤ)]) :
    (modPrimePowPoly p e Ps).eval x ≡
      (if (Finset.univ.filter (fun i : Fin w => b i = true)).card % p ^ e ≠ 0 then 1 else 0)
        [ZMOD (p : ℤ)] := by
  set S := (Finset.univ.filter (fun i : Fin w => b i = true)).card
  rw [← ZMod.intCast_eq_intCast_iff]
  unfold modPrimePowPoly
  simp only [MLPoly.eval_sub, MLPoly.eval_const, MLPoly.eval_finProd, MLPoly.eval_pow,
    Int.cast_sub, Int.cast_one, Int.cast_prod, Int.cast_pow]
  have hsym : ∀ j : Fin e,
      (((elemSymPoly (p ^ j.val) Ps).eval x : ℤ) : ZMod p) = (Nat.choose S (p ^ j.val) : ZMod p) := by
    intro j
    have hm := elemSymPoly_eval_modEq (k := p ^ j.val) (M := p) Ps b x h
    have hz := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hm
    simpa [S] using hz
  simp_rw [hsym]
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
  by_cases hdiv : p ^ e ∣ S
  · have hmod0 : S % p ^ e = 0 := Nat.mod_eq_zero_of_dvd hdiv
    simp only [hmod0, ne_eq, not_true_eq_false, ↓reduceIte, Int.cast_zero]
    have hall : ∀ j : Fin e, (Nat.choose S (p ^ j.val) : ZMod p) = 0 := fun j =>
      (ZMod.natCast_eq_zero_iff _ p).mpr ((prime_pow_dvd_iff_forall_choose e S).mp hdiv j.val j.isLt)
    have hprod : ∏ j : Fin e, (1 - (Nat.choose S (p ^ j.val) : ZMod p) ^ (p - 1)) = 1 :=
      Finset.prod_eq_one fun j _ => by rw [hall j, zero_pow hp1, sub_zero]
    rw [hprod, sub_self]
  · have hmodne : S % p ^ e ≠ 0 := fun h0 => hdiv (Nat.dvd_of_mod_eq_zero h0)
    simp only [hmodne, ne_eq, not_false_eq_true, ↓reduceIte, Int.cast_one]
    have hex : ∃ j : Fin e, ¬ p ∣ Nat.choose S (p ^ j.val) := by
      by_contra hall
      push Not at hall
      exact hdiv ((prime_pow_dvd_iff_forall_choose e S).mpr fun j hj => hall ⟨j, hj⟩)
    obtain ⟨j₀, hj₀⟩ := hex
    have hnz : (Nat.choose S (p ^ j₀.val) : ZMod p) ≠ 0 := by
      intro hz
      exact hj₀ ((ZMod.natCast_eq_zero_iff _ p).mp hz)
    have hzero : ∏ j : Fin e, (1 - (Nat.choose S (p ^ j.val) : ZMod p) ^ (p - 1)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [ZMod.pow_card_sub_one_eq_one hnz, sub_self])
    rw [hzero, sub_zero]

/-- Amplified prime-power `MOD_{p^e}` polynomial modulo `p ^ k` obtained by composing
`beigelTaruiPoly k` with `modPrimePowPoly p e Ps`. -/
noncomputable def modPrimePowAmpPoly {w n : ℕ} (p e k : ℕ) (Ps : Fin w → MLPoly n) : MLPoly n :=
  MLPoly.compUnivar (beigelTaruiPoly k) (modPrimePowPoly p e Ps)

/-- Degree bound for `modPrimePowAmpPoly`: `deg ≤ (2 * k - 1) * ((p ^ e - 1) * d)` for `k ≥ 1`. -/
theorem modPrimePowAmpPoly_hasDegAtMost {w n p e k d : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k)
    (Ps : Fin w → MLPoly n) (hPs : ∀ i, (Ps i).HasDegAtMost d) :
    (modPrimePowAmpPoly p e k Ps).HasDegAtMost ((2 * k - 1) * ((p ^ e - 1) * d)) :=
  (MLPoly.hasDegAtMost_compUnivar (beigelTaruiPoly k)
    (modPrimePowPoly_hasDegAtMost hp Ps hPs)).mono
    (Nat.mul_le_mul_right _ (beigelTaruiPoly_natDegree_le hk))

/-- Exact mod-`p ^ k` evaluation of `modPrimePowAmpPoly p e k Ps`. -/
theorem modPrimePowAmpPoly_eval_modEq {w n p e k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (Ps : Fin w → MLPoly n) (b : Fin w → Bool) (x : Fin n → Bool)
    (h : ∀ i, (Ps i).eval x ≡ (if b i then 1 else 0) [ZMOD (p : ℤ)]) :
    (modPrimePowAmpPoly p e k Ps).eval x ≡
      (if (Finset.univ.filter (fun i : Fin w => b i = true)).card % p ^ e ≠ 0 then 1 else 0)
        [ZMOD ((p ^ k : ℕ) : ℤ)] := by
  unfold modPrimePowAmpPoly
  rw [MLPoly.eval_compUnivar]
  have hm := modPrimePowPoly_eval_modEq (p := p) (e := e) Ps b x h
  split_ifs at hm ⊢
  · exact beigelTaruiPoly_modEq_one hk p _ hm
  · exact beigelTaruiPoly_modEq_zero k p _ hm

/-! ## Section 2: Composite `MOD_m` Factorization & Exact `OR` Combiner -/

/-- Sorted list of prime-power factors `(p, e)` of `m`, where `e = m.factorization p`. -/
def primePowerFactors (m : ℕ) : List (ℕ × ℕ) :=
  (m.primeFactors.sort (· ≤ ·)).map (fun p => (p, m.factorization p))

/-- Every pair `(p, e) ∈ primePowerFactors m` has `p.Prime`, `1 ≤ e`, `p ^ e ∣ m`, `2 ≤ p ^ e`,
and `p ^ e ≤ m`. -/
theorem primePowerFactors_spec {m : ℕ} (hm : 2 ≤ m) {p e : ℕ}
    (hpe : (p, e) ∈ primePowerFactors m) :
    p.Prime ∧ 1 ≤ e ∧ p ^ e ∣ m ∧ 2 ≤ p ^ e ∧ p ^ e ≤ m := by
  unfold primePowerFactors at hpe
  rw [List.mem_map] at hpe
  obtain ⟨q, hq_mem, hq_eq⟩ := hpe
  rw [Finset.mem_sort] at hq_mem
  have hp_eq : q = p := congrArg Prod.fst hq_eq
  have he_eq : m.factorization q = e := congrArg Prod.snd hq_eq
  subst hp_eq
  subst he_eq
  have hprime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hm0 : m ≠ 0 := by omega
  have he1 : 1 ≤ m.factorization q :=
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hq_mem))
  have hdvd : q ^ m.factorization q ∣ m := Nat.ordProj_dvd m q
  have h2 : 2 ≤ q ^ m.factorization q :=
    (hprime.two_le).trans (Nat.le_self_pow (by omega) q)
  have hle : q ^ m.factorization q ≤ m := Nat.le_of_dvd (by omega) hdvd
  exact ⟨hprime, he1, hdvd, h2, hle⟩

/-- For `m ≥ 2`, `primePowerFactors m` is nonempty and has length at most `Nat.log 2 m`. -/
theorem primePowerFactors_length_bounds {m : ℕ} (hm : 2 ≤ m) :
    1 ≤ (primePowerFactors m).length ∧ (primePowerFactors m).length ≤ Nat.log 2 m := by
  unfold primePowerFactors
  rw [List.length_map, Finset.length_sort]
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hge1 : 1 ≤ m.primeFactors.card := Finset.card_pos.mpr hne
  have hpow : 2 ^ m.primeFactors.card ≤ m := by
    calc
      2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
            gcongr with p hp
            have hprime := Nat.prime_of_mem_primeFactors hp
            have he1 : 1 ≤ m.factorization p :=
              Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp))
            exact hprime.two_le.trans (Nat.le_self_pow (by omega) p)
      _ = m := by
            rw [← Nat.support_factorization m]
            exact Nat.prod_factorization_pow_eq_self hm0
  exact ⟨hge1, Nat.le_log_of_pow_le (by omega) hpow⟩

/-- Chinese Remainder divisibility criterion: for `m ≥ 2`, `m ∣ S` iff every prime-power factor
`(p, e) ∈ primePowerFactors m` divides `S`. -/
theorem dvd_iff_forall_primePowerFactors {m : ℕ} (hm : 2 ≤ m) (S : ℕ) :
    m ∣ S ↔ ∀ pe ∈ primePowerFactors m, pe.1 ^ pe.2 ∣ S := by
  constructor
  · intro hd pe hpe
    exact dvd_trans (primePowerFactors_spec hm hpe).2.2.1 hd
  · intro hall
    have hm0 : m ≠ 0 := by omega
    by_cases hS0 : S = 0
    · subst hS0; exact dvd_zero m
    · rw [← Nat.factorization_le_iff_dvd hm0 hS0]
      intro p
      by_cases hp : p ∈ m.primeFactors
      · have hmem : (p, m.factorization p) ∈ primePowerFactors m := by
          unfold primePowerFactors
          exact List.mem_map.mpr ⟨p, (Finset.mem_sort (· ≤ ·)).mpr hp, rfl⟩
        have hd : p ^ m.factorization p ∣ S := hall (p, m.factorization p) hmem
        have hprime := Nat.prime_of_mem_primeFactors hp
        exact (hprime.pow_dvd_iff_le_factorization hS0).mp hd
      · have hz : m.factorization p = 0 := by
          rw [← Nat.support_factorization m] at hp
          exact Finsupp.notMem_support_iff.mp hp
        rw [hz]
        exact Nat.zero_le _

/-- Exact composite `MOD_m` decomposition into prime powers:
`S % m ≠ 0 ↔ ∃ pe ∈ primePowerFactors m, S % (pe.1 ^ pe.2) ≠ 0`. -/
theorem mod_ne_zero_iff_exists_primePowerFactors {m : ℕ} (hm : 2 ≤ m) (S : ℕ) :
    S % m ≠ 0 ↔ ∃ pe ∈ primePowerFactors m, S % (pe.1 ^ pe.2) ≠ 0 := by
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    have hd : m ∣ S := (dvd_iff_forall_primePowerFactors hm S).mpr fun pe hpe =>
      Nat.dvd_of_mod_eq_zero (hall pe hpe)
    exact hne (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨pe, hpe, hne⟩ h0
    have hd : pe.1 ^ pe.2 ∣ S :=
      (dvd_iff_forall_primePowerFactors hm S).mp (Nat.dvd_of_mod_eq_zero h0) pe hpe
    exact hne (Nat.mod_eq_zero_of_dvd hd)

/-- Exact Boolean `OR` polynomial over `r` `{0, 1}`-valued polynomials:
`1 - ∏_{j=0}^{r-1} (1 - Q_j)`. -/
def exactOrPoly {r n : ℕ} (Qs : Fin r → MLPoly n) : MLPoly n :=
  MLPoly.sub (MLPoly.const 1) (MLPoly.finProd fun j : Fin r => MLPoly.sub (MLPoly.const 1) (Qs j))

/-- Degree bound for `exactOrPoly`: `deg ≤ r * d`. -/
theorem exactOrPoly_hasDegAtMost {r n d : ℕ} (Qs : Fin r → MLPoly n)
    (hQs : ∀ j, (Qs j).HasDegAtMost d) :
    (exactOrPoly Qs).HasDegAtMost (r * d) := by
  unfold exactOrPoly
  refine MLPoly.hasDegAtMost_sub ((MLPoly.hasDegAtMost_const 1).mono (Nat.zero_le _)) ?_
  have hfp := MLPoly.hasDegAtMost_finProd
    (fun j : Fin r => MLPoly.sub (MLPoly.const 1) (Qs j))
    (fun _ : Fin r => d)
    (fun j => MLPoly.hasDegAtMost_sub ((MLPoly.hasDegAtMost_const 1).mono (Nat.zero_le _)) (hQs j))
  simpa [Finset.sum_const, smul_eq_mul] using hfp

/-- Exact modular evaluation of `exactOrPoly`: for any modulus `M`, if `Qs j ≡ bit(b j) [ZMOD M]`
for all `j`, then `exactOrPoly Qs ≡ bit(∃ j, b j = true) [ZMOD M]`. -/
theorem exactOrPoly_eval_modEq {r n M : ℕ} (Qs : Fin r → MLPoly n) (b : Fin r → Bool)
    (x : Fin n → Bool) (h : ∀ j, (Qs j).eval x ≡ (if b j then 1 else 0) [ZMOD (M : ℤ)]) :
    (exactOrPoly Qs).eval x ≡ (if ∃ j : Fin r, b j = true then 1 else 0) [ZMOD (M : ℤ)] := by
  unfold exactOrPoly
  rw [MLPoly.eval_sub, MLPoly.eval_const, MLPoly.eval_finProd]
  have hprod :
      ∏ j : Fin r, (MLPoly.sub (MLPoly.const 1) (Qs j)).eval x ≡
      ∏ j : Fin r, (1 - if b j then (1 : ℤ) else 0) [ZMOD (M : ℤ)] := by
    refine intModEq_prod Finset.univ (M : ℤ) _ _ fun j _ => ?_
    rw [MLPoly.eval_sub, MLPoly.eval_const]
    exact (Int.ModEq.refl 1).sub (h j)
  have hres := (Int.ModEq.refl 1).sub hprod
  by_cases hex : ∃ j : Fin r, b j = true
  · obtain ⟨j₀, hj₀⟩ := hex
    have hzero : ∏ j : Fin r, (1 - if b j then (1 : ℤ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    rw [hzero, sub_zero] at hres
    simpa only [show ∃ j : Fin r, b j = true from ⟨j₀, hj₀⟩, ↓reduceIte] using hres
  · have hone : ∏ j : Fin r, (1 - if b j then (1 : ℤ) else 0) = 1 :=
      Finset.prod_eq_one fun j _ => by
        have hbf : b j = false := by
          cases hb : b j
          · rfl
          · exact absurd ⟨j, hb⟩ hex
        simp [hbf]
    rw [hone, sub_self] at hres
    simpa only [hex, ↓reduceIte] using hres

/-! ## Section 3: Beigel–Tarui `SYM ∘ MOD` Layer Absorption (`ModPolyLayer` & `ModLayerChain`) -/

/-- A homogeneous modular polynomial layer mapping `W_in` Boolean wires to `W_out` Boolean wires
via degree-`≤ deg` polynomials representing each output wire modulo a single prime `prime`. -/
structure ModPolyLayer (W_in W_out : ℕ) where
  -- Prime modulus shared by all output polynomials in this layer.
  prime : ℕ
  -- Primality witness for `prime`.
  prime_isPrime : prime.Prime
  -- Uniform multilinear degree upper bound for all output polynomials in this layer.
  deg : ℕ
  -- Output wire polynomials over the `W_in` input wires.
  poly : Fin W_out → MLPoly W_in
  -- Degree certificate for every output polynomial.
  poly_deg : ∀ a, (poly a).HasDegAtMost deg
  -- Exact Boolean semantics of each output wire on `Fin W_in → Bool`.
  eval : Fin W_out → (Fin W_in → Bool) → Bool
  -- Mod-`prime` representation invariant for every output wire and Boolean input.
  represents_mod : ∀ a v, (poly a).eval v ≡ (if eval a v then 1 else 0) [ZMOD (prime : ℤ)]

/-- A top symmetric gate applied to a nonnegative multilinear polynomial of bounded degree and
total coefficient weight `≤ weightBound`. -/
structure SymOverPoly (W : ℕ) where
  -- Top symmetric gate `symGate : ℕ → Bool`.
  symGate : ℕ → Bool
  -- Underlying nonnegative multilinear polynomial.
  poly : MLPoly W
  -- Degree upper bound on `poly`.
  deg : ℕ
  -- Upper bound on the total sum of coefficients `poly.coeffSumNat`.
  weightBound : ℕ
  -- Degree certificate.
  poly_deg : poly.HasDegAtMost deg
  -- Nonnegativity of every monomial coefficient.
  poly_nonneg : ∀ S, 0 ≤ poly S
  -- Total `L₁` coefficient-sum certificate.
  coeff_sum_le : poly.coeffSumNat ≤ weightBound

/-- Evaluates a `SymOverPoly W` on a Boolean vector `v : Fin W → Bool`. -/
def SymOverPoly.eval {W : ℕ} (S : SymOverPoly W) (v : Fin W → Bool) : Bool :=
  S.symGate (S.poly.eval v).toNat

/-- Amplification exponent `k = Nat.log p B + 1` guaranteeing `B < p ^ k` for every prime `p`. -/
def ampExp (p B : ℕ) : ℕ :=
  Nat.log p B + 1

/-- Properties of `ampExp p B`: for `2 ≤ p`, `1 ≤ k`, `B < p ^ k`, and `p ^ k ≤ p * max B 1`. -/
theorem ampExp_spec {p : ℕ} (hp : 2 ≤ p) (B : ℕ) :
    1 ≤ ampExp p B ∧ B < p ^ ampExp p B ∧ p ^ ampExp p B ≤ p * max B 1 := by
  unfold ampExp
  refine ⟨Nat.succ_pos _, Nat.lt_pow_succ_log_self (by omega) B, ?_⟩
  rw [pow_succ, mul_comm]
  by_cases hB : B = 0
  · subst hB
    simp
  · have hpos : 0 < B := Nat.pos_of_ne_zero hB
    have hle : p ^ Nat.log p B ≤ B := Nat.pow_log_le_self p hB
    have hmax : B ≤ max B 1 := le_max_left B 1
    exact Nat.mul_le_mul_left p (hle.trans hmax)

/-- **Beigel–Tarui (1994) Single-Layer `SYM ∘ MOD` Absorption (`absorbModPolyLayer`):**
Absorbs a `ModPolyLayer W_in W_out` (prime `p`, degree `δ`) directly into a top `SymOverPoly W_out`
(degree `t`, total weight `≤ B`) by applying Beigel–Tarui's degree-`(2k - 1)` modulus-amplifying
polynomial `beigelTaruiPoly k` (`k = Nat.log p B + 1`) to every wire polynomial, substituting into
the top polynomial, and reducing coefficients modulo `p ^ k`. -/
noncomputable def absorbModPolyLayer {W_in W_out : ℕ} (top : SymOverPoly W_out)
    (layer : ModPolyLayer W_in W_out) : SymOverPoly W_in :=
  let k := ampExp layer.prime top.weightBound
  let M := layer.prime ^ k
  let ampPolys : Fin W_out → MLPoly W_in :=
    fun a => MLPoly.modReduce M (MLPoly.compUnivar (beigelTaruiPoly k) (layer.poly a))
  let F' : MLPoly W_in := MLPoly.modReduce M (MLPoly.subst top.poly ampPolys)
  let d' := top.deg * ((2 * k - 1) * layer.deg)
  have hM : 1 ≤ M := Nat.one_le_pow k layer.prime layer.prime_isPrime.pos
  have hampDeg : ∀ a, (ampPolys a).HasDegAtMost ((2 * k - 1) * layer.deg) := fun a =>
    MLPoly.hasDegAtMost_modReduce M
      ((MLPoly.hasDegAtMost_compUnivar (beigelTaruiPoly k) (layer.poly_deg a)).mono
        (Nat.mul_le_mul_right _ (beigelTaruiPoly_natDegree_le (Nat.succ_pos _))))
  have hFdeg : F'.HasDegAtMost d' :=
    MLPoly.hasDegAtMost_modReduce M (MLPoly.hasDegAtMost_subst top.poly_deg hampDeg)
  { symGate := fun s => top.symGate (s % M)
    poly := F'
    deg := d'
    weightBound := (W_in + 1) ^ d' * M
    poly_deg := hFdeg
    poly_nonneg := fun S => (MLPoly.modReduce_bounds hM _ S).1
    coeff_sum_le := (MLPoly.coeffSumNat_le_of_deg_bound hFdeg
      (fun S => Nat.le_of_lt (MLPoly.modReduce_toNat_lt hM _ S))).1 }

/-- **Exactness & Quantitative Bounds for `absorbModPolyLayer` (Beigel–Tarui Lemma 5 / Theorem 2):**
On every Boolean input `v : Fin W_in → Bool`, `(absorbModPolyLayer top layer).eval v` equals
`top.eval (fun a => layer.eval a v)` identically, with exact degree `t * (2k - 1) * δ` and every
coefficient strictly less than `p ^ k`. -/
theorem absorbModPolyLayer_spec {W_in W_out : ℕ} (top : SymOverPoly W_out)
    (layer : ModPolyLayer W_in W_out) :
    let k := ampExp layer.prime top.weightBound
    let M := layer.prime ^ k
    (absorbModPolyLayer top layer).deg = top.deg * ((2 * k - 1) * layer.deg) ∧
    (absorbModPolyLayer top layer).weightBound = (W_in + 1) ^ (absorbModPolyLayer top layer).deg * M ∧
    (∀ S, ((absorbModPolyLayer top layer).poly S).toNat < M) ∧
    ∀ v : Fin W_in → Bool,
      (absorbModPolyLayer top layer).eval v = top.eval (fun a => layer.eval a v) := by
  dsimp only
  let k := ampExp layer.prime top.weightBound
  let M := layer.prime ^ k
  have hk1 : 1 ≤ k := Nat.succ_pos _
  have hM1 : 1 ≤ M := Nat.one_le_pow k layer.prime layer.prime_isPrime.pos
  have hBlt : top.weightBound < M := (ampExp_spec layer.prime_isPrime.two_le top.weightBound).2.1
  refine ⟨rfl, rfl, fun S => MLPoly.modReduce_toNat_lt hM1 _ S, fun v => ?_⟩
  unfold absorbModPolyLayer SymOverPoly.eval
  dsimp only
  congr 1
  let ampPolys : Fin W_out → MLPoly W_in :=
    fun a => MLPoly.modReduce M (MLPoly.compUnivar (beigelTaruiPoly k) (layer.poly a))
  let F' : MLPoly W_in := MLPoly.modReduce M (MLPoly.subst top.poly ampPolys)
  let gv : Fin W_out → Bool := fun a => layer.eval a v
  have hamp : ∀ a : Fin W_out,
      (ampPolys a).eval v ≡ boolVecToInt gv a [ZMOD (M : ℤ)] := by
    intro a
    have h1 := MLPoly.eval_modReduce_modEq M (MLPoly.compUnivar (beigelTaruiPoly k) (layer.poly a)) v
    rw [MLPoly.eval_compUnivar] at h1
    have hrep := layer.represents_mod a v
    have h2 : (beigelTaruiPoly k).eval ((layer.poly a).eval v) ≡
        boolVecToInt gv a [ZMOD (M : ℤ)] := by
      dsimp only [boolVecToInt, gv]
      by_cases hg : layer.eval a v = true
      · simp only [hg, ↓reduceIte] at hrep ⊢
        exact beigelTaruiPoly_modEq_one hk1 layer.prime _ hrep
      · simp [hg] at hrep ⊢
        exact beigelTaruiPoly_modEq_zero k layer.prime _ hrep
    exact h1.trans h2
  have hcongr : F'.eval v ≡ top.poly.eval gv [ZMOD (M : ℤ)] := by
    have h1 := MLPoly.eval_modReduce_modEq M (MLPoly.subst top.poly ampPolys) v
    rw [MLPoly.eval_subst] at h1
    exact h1.trans (MLPoly.evalInt_modEq top.poly M hamp)
  have hF'nn : 0 ≤ F'.eval v :=
    (MLPoly.eval_nonneg_and_le_coeffSumNat (fun S => (MLPoly.modReduce_bounds hM1 _ S).1) v).1
  obtain ⟨htopnn, htop_le⟩ := MLPoly.eval_nonneg_and_le_coeffSumNat top.poly_nonneg gv
  have htop_lt : (top.poly.eval gv).toNat < M :=
    Nat.lt_of_le_of_lt (htop_le.trans top.coeff_sum_le) hBlt
  have hnatMod : (F'.eval v).toNat ≡ (top.poly.eval gv).toNat [MOD M] := by
    rw [← Int.natCast_modEq_iff, Int.toNat_of_nonneg hF'nn, Int.toNat_of_nonneg htopnn]
    exact hcongr
  rw [Nat.ModEq] at hnatMod
  rw [hnatMod, Nat.mod_eq_of_lt htop_lt]

/-- A bottom-to-top chain of `ModPolyLayer`s mapping `n` Boolean inputs to `W` output wires. -/
inductive ModLayerChain (n : ℕ) : ℕ → Type
  -- Empty chain (identity on `n` input wires).
  | nil : ModLayerChain n n
  -- Appends one homogeneous modular polynomial layer on top of an existing chain.
  | cons {W_mid W_out : ℕ} (prev : ModLayerChain n W_mid) (layer : ModPolyLayer W_mid W_out) :
      ModLayerChain n W_out

/-- Evaluates a `ModLayerChain n W` on an `n`-bit Boolean input `x`. -/
def ModLayerChain.eval {n : ℕ} : {W : ℕ} → ModLayerChain n W → (Fin n → Bool) → (Fin W → Bool)
  | _, .nil, x => x
  | _, .cons prev layer, x => fun a => layer.eval a (prev.eval x)

/-- Number of modular polynomial layers in a `ModLayerChain`. -/
def ModLayerChain.depth {n : ℕ} : {W : ℕ} → ModLayerChain n W → ℕ
  | _, .nil => 0
  | _, .cons prev _ => prev.depth + 1

/-- Iterated Beigel–Tarui absorption collapsing an entire `ModLayerChain` under a top
`SymOverPoly` into a single `SymOverPoly n` directly over the `n` circuit inputs. -/
noncomputable def collapseModLayerChain {n : ℕ} :
    {W : ℕ} → ModLayerChain n W → SymOverPoly W → SymOverPoly n
  | _, .nil, top => top
  | _, .cons prev layer, top => collapseModLayerChain prev (absorbModPolyLayer top layer)

/-- **Exactness of Iterated Beigel–Tarui Collapse (`collapseModLayerChain_eval`):**
Collapsing any `ModLayerChain` into a top `SymOverPoly` preserves exact Boolean semantics on
every input `x : Fin n → Bool`. -/
theorem collapseModLayerChain_eval {n : ℕ} :
    ∀ {W : ℕ} (chain : ModLayerChain n W) (top : SymOverPoly W) (x : Fin n → Bool),
      (collapseModLayerChain chain top).eval x = top.eval (chain.eval x)
  | _, .nil, _, _ => rfl
  | _, .cons prev layer, top, x => by
      simp only [collapseModLayerChain, ModLayerChain.eval]
      rw [collapseModLayerChain_eval prev (absorbModPolyLayer top layer) x]
      exact (absorbModPolyLayer_spec top layer).2.2.2 (prev.eval x)

/-- Recursive degree-growth recurrence for `L` layers of width `≤ W`, prime `≤ m`, degree `≤ δ`. -/
def btRecState (W m δ : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, st => st
  | L + 1, (t, B) =>
      let k := Nat.log 2 B + 1
      let t' := t * ((2 * k - 1) * δ)
      let B' := (W + 1) ^ t' * (m * max B 1)
      btRecState W m δ L (t', B')

/-- Monotonicity of `btRecState` in `(t, B)` (for `1 ≤ W + 1`). -/
theorem btRecState_mono {W m δ : ℕ} (L : ℕ) {t₁ t₂ B₁ B₂ : ℕ}
    (ht : t₁ ≤ t₂) (hB : B₁ ≤ B₂) :
    (btRecState W m δ L (t₁, B₁)).1 ≤ (btRecState W m δ L (t₂, B₂)).1 ∧
    (btRecState W m δ L (t₁, B₁)).2 ≤ (btRecState W m δ L (t₂, B₂)).2 := by
  induction L generalizing t₁ t₂ B₁ B₂ with
  | zero => exact ⟨ht, hB⟩
  | succ L ih =>
      simp only [btRecState]
      have hk : Nat.log 2 B₁ + 1 ≤ Nat.log 2 B₂ + 1 :=
        Nat.add_le_add_right (Nat.log_mono_right hB) 1
      have ht' : t₁ * ((2 * (Nat.log 2 B₁ + 1) - 1) * δ) ≤
          t₂ * ((2 * (Nat.log 2 B₂ + 1) - 1) * δ) :=
        Nat.mul_le_mul ht (Nat.mul_le_mul_right δ (by omega))
      have hB' : (W + 1) ^ (t₁ * ((2 * (Nat.log 2 B₁ + 1) - 1) * δ)) * (m * max B₁ 1) ≤
          (W + 1) ^ (t₂ * ((2 * (Nat.log 2 B₂ + 1) - 1) * δ)) * (m * max B₂ 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos W) ht')
          (Nat.mul_le_mul_left m (max_le_max_right 1 hB))
      exact ih ht' hB'

/-- Uniform upper-bound predicate on every layer of a `ModLayerChain`. -/
def ModLayerChain.Bounded {n : ℕ} (W m δ : ℕ) : {W_out : ℕ} → ModLayerChain n W_out → Prop
  | _, .nil => True
  | _, .cons (W_mid := W_mid) prev layer =>
      prev.Bounded W m δ ∧ W_mid ≤ W ∧ layer.prime ≤ m ∧ layer.deg ≤ δ

/-- Exact quantitative bound for `collapseModLayerChain`: when every layer has input width `≤ W`,
prime `≤ m`, and degree `≤ δ`, the collapsed `SymOverPoly n` has degree and total weight bounded
by `btRecState W m δ chain.depth (top.deg, top.weightBound)`. -/
theorem collapseModLayerChain_bounds {n W m δ : ℕ} :
    ∀ {W_out : ℕ} (chain : ModLayerChain n W_out) (top : SymOverPoly W_out),
      chain.Bounded W m δ →
      (collapseModLayerChain chain top).deg ≤
        (btRecState W m δ chain.depth (top.deg, top.weightBound)).1 ∧
      (collapseModLayerChain chain top).weightBound ≤
        (btRecState W m δ chain.depth (top.deg, top.weightBound)).2
  | _, .nil, _, _ => ⟨le_rfl, le_rfl⟩
  | _, .cons (W_mid := W_mid) prev layer, top, hb => by
      obtain ⟨hprev, hW, hm, hδ⟩ := hb
      simp only [collapseModLayerChain, ModLayerChain.depth, btRecState]
      have hih := collapseModLayerChain_bounds prev (absorbModPolyLayer top layer) hprev
      have hk_le : ampExp layer.prime top.weightBound ≤ Nat.log 2 top.weightBound + 1 := by
        unfold ampExp
        exact Nat.add_le_add_right
          (Nat.log_anti_left (by omega) layer.prime_isPrime.two_le) 1
      have hdeg_le : (absorbModPolyLayer top layer).deg ≤
          top.deg * ((2 * (Nat.log 2 top.weightBound + 1) - 1) * δ) := by
        rw [(absorbModPolyLayer_spec top layer).1]
        exact Nat.mul_le_mul_left top.deg (Nat.mul_le_mul (by omega) hδ)
      have hM_le : layer.prime ^ ampExp layer.prime top.weightBound ≤ m * max top.weightBound 1 :=
        ((ampExp_spec layer.prime_isPrime.two_le top.weightBound).2.2).trans
          (Nat.mul_le_mul_right _ hm)
      have hwb_le : (absorbModPolyLayer top layer).weightBound ≤
          (W + 1) ^ (top.deg * ((2 * (Nat.log 2 top.weightBound + 1) - 1) * δ)) *
            (m * max top.weightBound 1) := by
        rw [(absorbModPolyLayer_spec top layer).2.1]
        have hpow : (W_mid + 1) ^ (absorbModPolyLayer top layer).deg ≤
            (W + 1) ^ (top.deg * ((2 * (Nat.log 2 top.weightBound + 1) - 1) * δ)) :=
          (Nat.pow_le_pow_left (Nat.add_le_add_right hW 1) _).trans
            (Nat.pow_le_pow_right (Nat.succ_pos W) hdeg_le)
        exact Nat.mul_le_mul hpow hM_le
      have hmono := btRecState_mono (W := W) (m := m) (δ := δ) prev.depth hdeg_le hwb_le
      exact ⟨hih.1.trans hmono.1, hih.2.trans hmono.2⟩

/-- Helper: `Nat.log 2 (a * b) + 1 ≤ (Nat.log 2 a + 1) + (Nat.log 2 b + 1)`. -/
private theorem log2_mul_add_one_le (a b : ℕ) :
    Nat.log 2 (a * b) + 1 ≤ (Nat.log 2 a + 1) + (Nat.log 2 b + 1) := by
  by_cases h : a * b = 0
  · simp [h]; omega
  · have ha : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by omega) a
    have hb : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by omega) b
    have hmul : a * b < 2 ^ ((Nat.log 2 a + 1) + (Nat.log 2 b + 1)) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt ha hb
    have hlog := Nat.log_lt_of_lt_pow h hmul
    omega

/-- Helper: `Nat.log 2 (a ^ k) + 1 ≤ k * (Nat.log 2 a + 1) + 1`. -/
private theorem log2_pow_add_one_le (a k : ℕ) :
    Nat.log 2 (a ^ k) + 1 ≤ k * (Nat.log 2 a + 1) + 1 := by
  by_cases ha : a = 0
  · subst ha
    cases k <;> simp
  · have hlt : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by omega) a
    have hpow : a ^ k ≤ (2 ^ (Nat.log 2 a + 1)) ^ k := Nat.pow_le_pow_left (Nat.le_of_lt hlt) k
    rw [← pow_mul, mul_comm (Nat.log 2 a + 1) k] at hpow
    have hlt2 : a ^ k < 2 ^ (k * (Nat.log 2 a + 1) + 1) := by
      calc
        a ^ k ≤ 2 ^ (k * (Nat.log 2 a + 1)) := hpow
        _ < 2 ^ (k * (Nat.log 2 a + 1) + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
    have hne : a ^ k ≠ 0 := pow_ne_zero k ha
    have hlog := Nat.log_lt_of_lt_pow hne hlt2
    omega

/-- Explicit closed-form upper bound on `btRecState W m δ L (t, B)`:
for `U = max (max t (Nat.log 2 B + 1)) (8 * m * δ * (Nat.log 2 (W + 1) + 2))`,
both the final degree and `Nat.log 2 finalWeight + 1` are at most `U ^ (2 ^ (L + 1) - 1)`. -/
theorem btRecState_closed_form {W m δ L t B : ℕ}
    (hm : 2 ≤ m) (hδ : 1 ≤ δ) (ht : 1 ≤ t) (hB : 1 ≤ B) :
    let U := max (max t (Nat.log 2 B + 1)) (8 * m * δ * (Nat.log 2 (W + 1) + 2))
    (btRecState W m δ L (t, B)).1 ≤ U ^ (2 ^ (L + 1) - 1) ∧
    Nat.log 2 (btRecState W m δ L (t, B)).2 + 1 ≤ U ^ (2 ^ (L + 1) - 1) := by
  intro U
  have hU_ge : 8 * m * δ * (Nat.log 2 (W + 1) + 2) ≤ U := le_max_right _ _
  have hU_pos : 1 ≤ U := by
    have : 1 ≤ 8 * m * δ * (Nat.log 2 (W + 1) + 2) := by
      have h1 : 1 ≤ 8 * m := by omega
      have h2 : 1 ≤ 8 * m * δ := Nat.mul_pos h1 hδ
      exact Nat.mul_pos h2 (by omega)
    exact this.trans hU_ge
  have hgen : ∀ (k : ℕ) (t₀ B₀ : ℕ), 1 ≤ t₀ → 1 ≤ B₀ →
      ∀ (E : ℕ), 1 ≤ E → t₀ ≤ U ^ E → Nat.log 2 B₀ + 1 ≤ U ^ E →
      (btRecState W m δ k (t₀, B₀)).1 ≤ U ^ ((E + 1) * 2 ^ k - 1) ∧
      Nat.log 2 (btRecState W m δ k (t₀, B₀)).2 + 1 ≤ U ^ ((E + 1) * 2 ^ k - 1) := by
    intro k
    induction k with
    | zero =>
        intro t₀ B₀ _ _ E _ ht₀ hB₀
        simpa [btRecState] using ⟨ht₀, hB₀⟩
    | succ k ih =>
        intro t₀ B₀ ht₀1 hB₀1 E hE ht₀ hB₀
        simp only [btRecState]
        let logB := Nat.log 2 B₀ + 1
        let t' := t₀ * ((2 * logB - 1) * δ)
        let B' := (W + 1) ^ t' * (m * max B₀ 1)
        have ht'1 : 1 ≤ t' := by
          have : 1 ≤ 2 * logB - 1 := by omega
          exact Nat.mul_pos ht₀1 (Nat.mul_pos this hδ)
        have hB'1 : 1 ≤ B' :=
          Nat.mul_pos (Nat.pow_pos (Nat.succ_pos W)) (Nat.mul_pos (by omega) (by omega))
        have ht'_le : t' ≤ 2 * δ * U ^ (2 * E) := by
          have h2logB : 2 * logB - 1 ≤ 2 * U ^ E := by omega
          calc
            t' = t₀ * ((2 * logB - 1) * δ) := rfl
            _ ≤ U ^ E * ((2 * U ^ E) * δ) :=
                Nat.mul_le_mul ht₀ (Nat.mul_le_mul_right δ h2logB)
            _ = 2 * δ * (U ^ E * U ^ E) := by ring
            _ = 2 * δ * U ^ (2 * E) := by rw [← pow_add, ← two_mul]
        have hlogm : Nat.log 2 m + 1 ≤ m := by
          have hlt : Nat.log 2 m < m := Nat.log_lt_self 2 (by omega)
          omega
        have hUE_pos : 1 ≤ U ^ (2 * E) := Nat.one_le_pow _ _ hU_pos
        have hlogB'_le : Nat.log 2 B' + 1 ≤ U ^ (2 * E + 1) := by
          have hmaxB : max B₀ 1 = B₀ := max_eq_left hB₀1
          have hstep1 : Nat.log 2 B' + 1 ≤
              (Nat.log 2 ((W + 1) ^ t') + 1) + ((Nat.log 2 m + 1) + logB) := by
            dsimp only [B']
            rw [hmaxB]
            exact (log2_mul_add_one_le _ _).trans
              (Nat.add_le_add_left (log2_mul_add_one_le m B₀) _)
          have hstep2 : Nat.log 2 ((W + 1) ^ t') + 1 ≤ t' * (Nat.log 2 (W + 1) + 1) + 1 :=
            log2_pow_add_one_le (W + 1) t'
          have hlogB_le : logB ≤ U ^ (2 * E) :=
            hB₀.trans (Nat.pow_le_pow_right hU_pos (by omega))
          have hcomb : t' * (Nat.log 2 (W + 1) + 1) + 1 + (Nat.log 2 m + 1 + logB) ≤
              U ^ (2 * E + 1) := by
            calc
              t' * (Nat.log 2 (W + 1) + 1) + 1 + (Nat.log 2 m + 1 + logB)
                  ≤ (2 * δ * U ^ (2 * E)) * (Nat.log 2 (W + 1) + 1) +
                      U ^ (2 * E) + (m * U ^ (2 * E) + U ^ (2 * E)) := by
                    have hmU : m ≤ m * U ^ (2 * E) := Nat.le_mul_of_pos_right m hUE_pos
                    have h1 := Nat.mul_le_mul_right (Nat.log 2 (W + 1) + 1) ht'_le
                    have h2 := hlogm.trans hmU
                    omega
              _ = (2 * δ * (Nat.log 2 (W + 1) + 1) + m + 2) * U ^ (2 * E) := by ring
              _ ≤ (8 * m * δ * (Nat.log 2 (W + 1) + 2)) * U ^ (2 * E) := by
                    apply Nat.mul_le_mul_right
                    have h1 : 2 * δ * (Nat.log 2 (W + 1) + 1) ≤
                        2 * m * δ * (Nat.log 2 (W + 1) + 2) := by
                      have : 2 * δ ≤ 2 * m * δ := by
                        calc 2 * δ = 2 * 1 * δ := by ring
                        _ ≤ 2 * m * δ := by gcongr; omega
                      exact Nat.mul_le_mul this (by omega)
                    have h2 : m + 2 ≤ 2 * m := by omega
                    have h3 : 2 * m ≤ 2 * m * δ * (Nat.log 2 (W + 1) + 2) := by
                      calc 2 * m = 2 * m * 1 * 1 := by ring
                      _ ≤ 2 * m * δ * (Nat.log 2 (W + 1) + 2) := by gcongr; omega
                    have h4 : 2 * m * δ * (Nat.log 2 (W + 1) + 2) +
                        2 * m * δ * (Nat.log 2 (W + 1) + 2) ≤
                        8 * m * δ * (Nat.log 2 (W + 1) + 2) := by
                      set X := m * δ * (Nat.log 2 (W + 1) + 2)
                      linarith
                    linarith
              _ ≤ U * U ^ (2 * E) := Nat.mul_le_mul_right _ hU_ge
              _ = U ^ (2 * E + 1) := by rw [pow_succ, mul_comm]
          exact (hstep1.trans (Nat.add_le_add_right hstep2 _)).trans hcomb
        have ht'_U : t' ≤ U ^ (2 * E + 1) := by
          have h2δ : 2 * δ ≤ U := by
            have : 2 * δ ≤ 8 * m * δ * (Nat.log 2 (W + 1) + 2) := by
              calc 2 * δ = 2 * 1 * δ * 1 := by ring
              _ ≤ 8 * m * δ * (Nat.log 2 (W + 1) + 2) := by gcongr <;> omega
            exact this.trans hU_ge
          calc
            t' ≤ 2 * δ * U ^ (2 * E) := ht'_le
            _ ≤ U * U ^ (2 * E) := Nat.mul_le_mul_right _ h2δ
            _ = U ^ (2 * E + 1) := by rw [pow_succ, mul_comm]
        have hih := ih t' B' ht'1 hB'1 (2 * E + 1) (by omega) ht'_U hlogB'_le
        have hexp : (2 * E + 1 + 1) * 2 ^ k - 1 = (E + 1) * 2 ^ (k + 1) - 1 := by
          rw [pow_succ]; ring_nf
        rwa [hexp] at hih
  have htU : t ≤ U ^ 1 := by
    rw [pow_one]
    exact (le_max_left t _).trans (le_max_left _ _)
  have hBU : Nat.log 2 B + 1 ≤ U ^ 1 := by
    rw [pow_one]
    exact (le_max_right t _).trans (le_max_left _ _)
  have hres := hgen L t B ht hB 1 le_rfl htU hBU
  have hexp : (1 + 1) * 2 ^ L - 1 = 2 ^ (L + 1) - 1 := by
    rw [pow_succ, mul_comm]
  rwa [hexp] at hres

/-! ## Section 4: Exact Finite-Counting Derandomization & `MultiACC0Circuit` Compilation -/

/-- Upper bound `Nat.choose T K ≤ T ^ K` for all `T, K : ℕ`. -/
theorem nat_choose_le_pow (T K : ℕ) : Nat.choose T K ≤ T ^ K := by
  induction K generalizing T with
  | zero => simp
  | succ K ih =>
      cases T with
      | zero => simp
      | succ T =>
          have h1 : (K + 1) * Nat.choose (T + 1) (K + 1) = (T + 1) * Nat.choose T K := by
            rw [mul_comm, ← Nat.add_one_mul_choose_eq T K]
          have h2 : Nat.choose T K ≤ (T + 1) ^ K :=
            (ih T).trans (Nat.pow_le_pow_left (Nat.le_succ T) K)
          have h3 : (K + 1) * Nat.choose (T + 1) (K + 1) ≤ (T + 1) ^ (K + 1) := by
            rw [h1, pow_succ, mul_comm ((T + 1) ^ K)]
            exact Nat.mul_le_mul_left (T + 1) h2
          exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos K)).trans h3

/-- **Exact Multi-Trial Finite Counting Derandomization (`adleman_multi_trial_derandomize`):**
Given a nonempty finite coin space `Ω`, parameters `n, S₀ : ℕ`, `M₀ = (S₀ + 1) * (n + 1)`,
`T = 3 * M₀`, `K = n + 1`, and bad-coin sets `Bad x ⊆ Ω` satisfying `4 * T * (Bad x).card ≤ |Ω|`
for every input `x : Fin n → Bool`, there exists ONE fixed tuple `rs : Fin T → Ω` such that for
EVERY input `x : Fin n → Bool`, strictly fewer than `K = n + 1` trials fall in `Bad x`. -/
theorem adleman_multi_trial_derandomize {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (n S₀ : ℕ) (Bad : (Fin n → Bool) → Finset Ω)
    (hBad : ∀ x : Fin n → Bool, 4 * (3 * ((S₀ + 1) * (n + 1))) * (Bad x).card ≤ Fintype.card Ω) :
    let T := 3 * ((S₀ + 1) * (n + 1))
    ∃ rs : Fin T → Ω, ∀ x : Fin n → Bool,
      (Finset.univ.filter (fun t : Fin T => rs t ∈ Bad x)).card < n + 1 := by
  classical
  dsimp only
  let T := 3 * ((S₀ + 1) * (n + 1))
  let K := n + 1
  have hT_pos : 0 < T := by
    dsimp only [T]
    have : 1 ≤ (S₀ + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos S₀) (Nat.succ_pos n)
    omega
  have hKT : K ≤ T := by
    dsimp only [T, K]
    have : n + 1 ≤ (S₀ + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos S₀)
    omega
  let Fail : (Fin n → Bool) → Finset (Fin T → Ω) := fun x =>
    Finset.univ.filter (fun rs : Fin T → Ω => K ≤ (Finset.univ.filter (fun t => rs t ∈ Bad x)).card)
  -- Step 1: Bound `(Fail x).card` for each fixed `x` via union over `K`-element subsets `I ⊆ Fin T`.
  have hFail_bound : ∀ x : Fin n → Bool,
      4 ^ K * (Fail x).card ≤ Fintype.card (Fin T → Ω) := by
    intro x
    let subBad : Finset (Fin T) → Finset (Fin T → Ω) := fun I =>
      Finset.univ.filter (fun rs : Fin T → Ω => ∀ t ∈ I, rs t ∈ Bad x)
    have hcover : Fail x ⊆ (Finset.powersetCard K (Finset.univ : Finset (Fin T))).biUnion subBad := by
      intro rs hrs
      rw [mem_filter] at hrs
      obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hrs.2
      rw [mem_biUnion]
      refine ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hIcard⟩, ?_⟩
      rw [mem_filter]
      exact ⟨Finset.mem_univ rs, fun t ht => (mem_filter.mp (hIsub ht)).2⟩
    have hsub_card : ∀ I ∈ Finset.powersetCard K (Finset.univ : Finset (Fin T)),
        (subBad I).card = (Bad x).card ^ K * (Fintype.card Ω) ^ (T - K) := by
      intro I hI
      have hIc : I.card = K := (Finset.mem_powersetCard.mp hI).2
      have hpi : subBad I = Fintype.piFinset (fun t : Fin T => if t ∈ I then Bad x else Finset.univ) := by
        ext rs
        simp only [subBad, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
        constructor
        · intro h t; split_ifs with ht; exact h t ht; exact Finset.mem_univ _
        · intro h t ht; simpa [ht] using h t
      rw [hpi, Fintype.card_piFinset]
      have hprod_split :
          ∏ t : Fin T, (if t ∈ I then Bad x else Finset.univ).card =
          (∏ _t ∈ I, (Bad x).card) * (∏ _t ∈ Finset.univ \ I, Fintype.card Ω) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin T => t ∈ I)]
        congr 1
        · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          refine Finset.prod_congr rfl fun t ht => by simp [ht]
        · have hdiff : Finset.univ.filter (fun t : Fin T => t ∉ I) = Finset.univ \ I := by
            ext t; simp
          rw [hdiff]
          refine Finset.prod_congr rfl fun t ht => by
            have hnt : t ∉ I := (Finset.mem_sdiff.mp ht).2
            simp [hnt]
      rw [hprod_split, Finset.prod_const, Finset.prod_const, hIc,
        Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin, hIc]
    have hcard_le : (Fail x).card ≤
        Nat.choose T K * ((Bad x).card ^ K * (Fintype.card Ω) ^ (T - K)) := by
      calc
        (Fail x).card
            ≤ ((Finset.powersetCard K (Finset.univ : Finset (Fin T))).biUnion subBad).card :=
              Finset.card_le_card hcover
        _ ≤ ∑ I ∈ Finset.powersetCard K (Finset.univ : Finset (Fin T)), (subBad I).card :=
              Finset.card_biUnion_le
        _ = ∑ _I ∈ Finset.powersetCard K (Finset.univ : Finset (Fin T)),
              ((Bad x).card ^ K * (Fintype.card Ω) ^ (T - K)) :=
              Finset.sum_congr rfl hsub_card
        _ = Nat.choose T K * ((Bad x).card ^ K * (Fintype.card Ω) ^ (T - K)) := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul]
    have hmul : (4 * T) ^ K * (Fail x).card ≤ T ^ K * (Fintype.card Ω) ^ T := by
      calc
        (4 * T) ^ K * (Fail x).card
            ≤ (4 * T) ^ K * (Nat.choose T K * ((Bad x).card ^ K * (Fintype.card Ω) ^ (T - K))) :=
              Nat.mul_le_mul_left _ hcard_le
        _ = Nat.choose T K * ((4 * T * (Bad x).card) ^ K * (Fintype.card Ω) ^ (T - K)) := by
              rw [mul_pow (4 * T) (Bad x).card K]; ring
        _ ≤ T ^ K * ((Fintype.card Ω) ^ K * (Fintype.card Ω) ^ (T - K)) := by
              apply Nat.mul_le_mul (nat_choose_le_pow T K)
              exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hBad x) K)
        _ = T ^ K * (Fintype.card Ω) ^ T := by
              rw [← pow_add, Nat.add_sub_of_le hKT]
    have hmul' : T ^ K * (4 ^ K * (Fail x).card) ≤ T ^ K * (Fintype.card Ω) ^ T := by
      have heq : T ^ K * (4 ^ K * (Fail x).card) = (4 * T) ^ K * (Fail x).card := by
        rw [← mul_assoc, mul_comm (T ^ K) (4 ^ K), ← mul_pow]
      rw [heq]; exact hmul
    have hTK_pos : 0 < T ^ K := Nat.pow_pos hT_pos
    have hres := Nat.le_of_mul_le_mul_left hmul' hTK_pos
    simpa [Fintype.card_fun, Fintype.card_fin] using hres
  -- Step 2: Union bound over all `2^n` inputs `x : Fin n → Bool`.
  let AllFail : Finset (Fin T → Ω) := Finset.univ.biUnion Fail
  have hAllFail_lt : AllFail.card < Fintype.card (Fin T → Ω) := by
    have hsum : 4 ^ K * AllFail.card ≤ 2 ^ n * Fintype.card (Fin T → Ω) := by
      calc
        4 ^ K * AllFail.card
            ≤ 4 ^ K * ∑ x : Fin n → Bool, (Fail x).card :=
              Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ x : Fin n → Bool, 4 ^ K * (Fail x).card := Finset.mul_sum ..
        _ ≤ ∑ _x : Fin n → Bool, Fintype.card (Fin T → Ω) :=
              Finset.sum_le_sum fun x _ => hFail_bound x
        _ = 2 ^ n * Fintype.card (Fin T → Ω) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin, smul_eq_mul]
    have hpos : 0 < Fintype.card (Fin T → Ω) := Fintype.card_pos
    have h2lt4 : 2 ^ n < 4 ^ K := by
      dsimp only [K]
      calc
        2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n)
        _ ≤ 4 ^ (n + 1) := Nat.pow_le_pow_left (by omega) (n + 1)
    have hlt_mul : 4 ^ K * AllFail.card < 4 ^ K * Fintype.card (Fin T → Ω) :=
      lt_of_le_of_lt hsum (Nat.mul_lt_mul_of_pos_right h2lt4 hpos)
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  have hne : (Finset.univ \ AllFail).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hcard := congrArg Finset.card hempty
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ AllFail), Finset.card_univ,
      Finset.card_empty] at hcard
    omega
  obtain ⟨rs, hrs⟩ := hne
  have hnot : rs ∉ AllFail := (Finset.mem_sdiff.mp hrs).2
  refine ⟨rs, fun x => ?_⟩
  by_contra hge
  push Not at hge
  apply hnot
  rw [Finset.mem_biUnion]
  exact ⟨x, Finset.mem_univ x, Finset.mem_filter.mpr ⟨Finset.mem_univ rs, hge⟩⟩

/-- **Exact Integer-Division Sum Recovery (`sym_sum_exact_recovery`):**
If `Z : Fin T → ℕ` (with `T = 3 * M₀`, `M₀ = (S₀ + 1) * (n + 1)`) takes values `≤ S₀` and agrees
with `v ≤ S₀` on all but strictly fewer than `n + 1` trials, then
`((∑ t : Fin T, Z t) + M₀) / T = v`. -/
theorem sym_sum_exact_recovery (n S₀ v : ℕ) (hv : v ≤ S₀)
    (Z : Fin (3 * ((S₀ + 1) * (n + 1))) → ℕ)
    (hZ : ∀ t, Z t ≤ S₀)
    (herr : (Finset.univ.filter (fun t => Z t ≠ v)).card < n + 1) :
    ((∑ t, Z t) + (S₀ + 1) * (n + 1)) / (3 * ((S₀ + 1) * (n + 1))) = v := by
  let M₀ := (S₀ + 1) * (n + 1)
  let T := 3 * M₀
  let Bad := Finset.univ.filter (fun t : Fin T => Z t ≠ v)
  let Good := Finset.univ.filter (fun t : Fin T => Z t = v)
  have hM₀_pos : 0 < M₀ := Nat.mul_pos (Nat.succ_pos S₀) (Nat.succ_pos n)
  have hT_pos : 0 < T := by dsimp only [T]; omega
  have hsplit : ∑ t : Fin T, Z t = (∑ t ∈ Good, Z t) + (∑ t ∈ Bad, Z t) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin T => Z t = v)]
  have hgood_sum : ∑ t ∈ Good, Z t = Good.card * v := by
    calc
      ∑ t ∈ Good, Z t = ∑ _t ∈ Good, v :=
        Finset.sum_congr rfl fun t ht => (Finset.mem_filter.mp ht).2
      _ = Good.card * v := by simp
  have hcard_sum : Good.card + Bad.card = T := by
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin T))
      (fun t => Z t = v) (fun _ => (1 : ℕ))
    simpa [Good, Bad, Finset.card_univ, Fintype.card_fin] using h1
  have hbad_sum_le : ∑ t ∈ Bad, Z t ≤ Bad.card * S₀ := by
    calc
      ∑ t ∈ Bad, Z t ≤ ∑ _t ∈ Bad, S₀ := Finset.sum_le_sum fun t _ => hZ t
      _ = Bad.card * S₀ := by simp
  have hbad_M₀ : Bad.card * S₀ < M₀ := by
    have hbc : Bad.card ≤ n := Nat.lt_succ_iff.mp herr
    calc
      Bad.card * S₀ ≤ n * S₀ := Nat.mul_le_mul_right S₀ hbc
      _ ≤ n * (S₀ + 1) := Nat.mul_le_mul_left n (Nat.le_succ S₀)
      _ < (n + 1) * (S₀ + 1) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self n) (Nat.succ_pos S₀)
      _ = M₀ := Nat.mul_comm _ _
  have hbad_v_lt : Bad.card * v < M₀ :=
    lt_of_le_of_lt (Nat.mul_le_mul_left Bad.card hv) hbad_M₀
  have hlo : T * v ≤ (∑ t : Fin T, Z t) + M₀ := by
    rw [hsplit, hgood_sum]
    have hTv : Good.card * v + Bad.card * v = T * v := by
      rw [← Nat.add_mul, hcard_sum]
    omega
  have hhi : (∑ t : Fin T, Z t) + M₀ < T * (v + 1) := by
    rw [hsplit, hgood_sum, Nat.mul_succ]
    have hgood_le : Good.card * v ≤ T * v := Nat.mul_le_mul_right v (by omega)
    have h2M : 2 * M₀ < T := by dsimp only [T]; omega
    omega
  have hdiv_ge : v ≤ ((∑ t : Fin T, Z t) + M₀) / T :=
    (Nat.le_div_iff_mul_le hT_pos).mpr (by rw [mul_comm]; exact hlo)
  have hdiv_lt : ((∑ t : Fin T, Z t) + M₀) / T < v + 1 :=
    (Nat.div_lt_iff_lt_mul hT_pos).mpr (by rw [mul_comm]; exact hhi)
  change ((∑ t : Fin T, Z t) + M₀) / T = v
  omega

/-! ### Multi-Output `ACC⁰[m]` Circuits & Direct Compilation -/

/-- Multi-output `ACC⁰[m]` circuit sharing one gate DAG of `gates.length` gates across `outCount`
designated output wires. A single `ACC0Circuit m` is the special case `outCount = 1`. -/
structure MultiACC0Circuit (m : ℕ) where
  -- Number of Boolean input variables.
  varCount : ℕ
  -- Topological list of unbounded fan-in `{const, input, neg, AND, OR, MOD_m}` gates.
  gates : List ACC0GateOp
  -- Number of output wires.
  outCount : ℕ
  -- Output wire indices into `gates`.
  outputs : Fin outCount → ℕ

/-- Well-formedness predicate for `MultiACC0Circuit m`. -/
def MultiACC0Circuit.WellFormed {m : ℕ} (C : MultiACC0Circuit m) : Prop :=
  (∀ j : Fin C.outCount, C.outputs j < C.gates.length) ∧
  ∀ i : Fin C.gates.length, (C.gates[i.val]).valid C.varCount i.val = true

/-- Depth of a `MultiACC0Circuit m`. -/
def MultiACC0Circuit.depth {m : ℕ} (C : MultiACC0Circuit m) : ℕ :=
  (acc0Depths C.gates).foldl max 0

/-- Evaluates wire `i` of `MultiACC0Circuit m` `C` on Boolean vector `x : Fin C.varCount → Bool`. -/
def MultiACC0Circuit.evalWire {m : ℕ} (C : MultiACC0Circuit m) (x : Fin C.varCount → Bool)
    (i : ℕ) : Bool :=
  OracleCircuit.lookup (acc0EvalGates m (List.ofFn x) C.gates []) i

/-- Evaluates output `j` of `MultiACC0Circuit m` `C` on `x : Fin C.varCount → Bool`. -/
def MultiACC0Circuit.evalOut {m : ℕ} (C : MultiACC0Circuit m) (x : Fin C.varCount → Bool)
    (j : Fin C.outCount) : Bool :=
  C.evalWire x (C.outputs j)

/-- Depth of gate `i` inside gate list `gs`. -/
def gateDepthAt (gs : List ACC0GateOp) (i : ℕ) : ℕ :=
  (acc0Depths gs).getD i 0

/-- Helper: `acc0EvalGates` appends one gate value per step, preserving prefixes. -/
private theorem acc0EvalGates_append (m : ℕ) (x : Word) (gs₁ gs₂ : List ACC0GateOp)
    (prev : List Bool) :
    acc0EvalGates m x (gs₁ ++ gs₂) prev = acc0EvalGates m x gs₂ (acc0EvalGates m x gs₁ prev) := by
  unfold acc0EvalGates
  rw [List.foldl_append]

private theorem acc0EvalGates_length (m : ℕ) (x : Word) (gs : List ACC0GateOp) (prev : List Bool) :
    (acc0EvalGates m x gs prev).length = prev.length + gs.length := by
  unfold acc0EvalGates
  induction gs generalizing prev with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem acc0EvalGates_prefix (m : ℕ) (x : Word) (gs : List ACC0GateOp) (prev : List Bool)
    {k : ℕ} (hk : k < prev.length) :
    OracleCircuit.lookup (acc0EvalGates m x gs prev) k = OracleCircuit.lookup prev k := by
  unfold acc0EvalGates
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.foldl_cons]
      have hk' : k < (prev ++ [g.eval m x prev]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [ih _ hk']
      simp only [OracleCircuit.lookup, List.getElem?_append_left hk]

private theorem acc0Depths_append_list (gs₁ gs₂ : List ACC0GateOp) (ds : List ℕ) :
    (gs₁ ++ gs₂).foldl (fun acc g => acc ++ [acc0GateDepth acc g]) ds =
    gs₂.foldl (fun acc g => acc ++ [acc0GateDepth acc g])
      (gs₁.foldl (fun acc g => acc ++ [acc0GateDepth acc g]) ds) :=
  List.foldl_append

private theorem acc0Depths_foldl_length (gs : List ACC0GateOp) (ds : List ℕ) :
    (gs.foldl (fun acc g => acc ++ [acc0GateDepth acc g]) ds).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem acc0Depths_foldl_prefix (gs : List ACC0GateOp) (ds : List ℕ)
    {k : ℕ} (hk : k < ds.length) :
    (gs.foldl (fun acc g => acc ++ [acc0GateDepth acc g]) ds).getD k 0 = ds.getD k 0 := by
  induction gs generalizing ds with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.foldl_cons]
      have hk' : k < (ds ++ [acc0GateDepth ds g]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [ih _ hk']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- Wire `i` of `acc0EvalGates m x gs []` evaluates gate `gs[i]` against the prefix `gs.take i`. -/
theorem acc0EvalGates_get (m : ℕ) (x : Word) (gs : List ACC0GateOp) {i : ℕ} (hi : i < gs.length) :
    OracleCircuit.lookup (acc0EvalGates m x gs []) i =
      (gs[i]).eval m x (acc0EvalGates m x (gs.take i) []) := by
  have hdecomp : gs = gs.take i ++ [gs[i]] ++ gs.drop (i + 1) := by
    have h1 := List.take_append_drop i gs
    have h2 : gs.drop i = gs[i] :: gs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2] at h1
    rw [List.append_assoc]
    exact h1.symm
  conv_lhs => rw [hdecomp]
  rw [acc0EvalGates_append, acc0EvalGates_append]
  have hlen_take : (acc0EvalGates m x (gs.take i) []).length = i := by
    rw [acc0EvalGates_length, List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have hstep : acc0EvalGates m x [gs[i]] (acc0EvalGates m x (gs.take i) []) =
      acc0EvalGates m x (gs.take i) [] ++ [(gs[i]).eval m x (acc0EvalGates m x (gs.take i) [])] := rfl
  rw [hstep, acc0EvalGates_prefix _ _ _ _ (by rw [List.length_append, List.length_singleton, hlen_take]; omega)]
  simp only [OracleCircuit.lookup, List.getElem?_append_right (by rw [hlen_take]), hlen_take,
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- For every valid predecessor wire `s < i`, looking up `s` in `gs.take i` agrees with `gs`. -/
theorem acc0EvalGates_take_lookup (m : ℕ) (x : Word) (gs : List ACC0GateOp)
    {i s : ℕ} (hi : i ≤ gs.length) (hs : s < i) :
    OracleCircuit.lookup (acc0EvalGates m x (gs.take i) []) s =
      OracleCircuit.lookup (acc0EvalGates m x gs []) s := by
  conv_rhs => rw [← List.take_append_drop i gs, acc0EvalGates_append]
  have hlen : (acc0EvalGates m x (gs.take i) []).length = i := by
    rw [acc0EvalGates_length, List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left hi]
  have hs' : s < (acc0EvalGates m x (gs.take i) []).length := by omega
  exact (acc0EvalGates_prefix m x (gs.drop i) _ hs').symm

/-- Depth entry `gateDepthAt gs i` equals `acc0GateDepth` applied to the depth prefix of `gs.take i`. -/
theorem gateDepthAt_eq (gs : List ACC0GateOp) {i : ℕ} (hi : i < gs.length) :
    gateDepthAt gs i = acc0GateDepth (acc0Depths (gs.take i)) (gs[i]) := by
  unfold gateDepthAt acc0Depths
  have hdecomp : gs = gs.take i ++ [gs[i]] ++ gs.drop (i + 1) := by
    have h1 := List.take_append_drop i gs
    have h2 : gs.drop i = gs[i] :: gs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2] at h1
    rw [List.append_assoc]
    exact h1.symm
  conv_lhs => rw [hdecomp]
  rw [acc0Depths_append_list, acc0Depths_append_list]
  have hlen : (acc0Depths (gs.take i)).length = i := by
    unfold acc0Depths
    rw [acc0Depths_foldl_length, List.length_nil, Nat.zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hi)]
  have hstep : [gs[i]].foldl (fun ds g => ds ++ [acc0GateDepth ds g]) (acc0Depths (gs.take i)) =
      acc0Depths (gs.take i) ++ [acc0GateDepth (acc0Depths (gs.take i)) (gs[i])] := rfl
  change ((gs.drop (i + 1)).foldl _ ([gs[i]].foldl _ (acc0Depths (gs.take i)))).getD i 0 = _
  rw [hstep, acc0Depths_foldl_prefix _ _ (by rw [List.length_append, List.length_singleton, hlen]; omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]), hlen,
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  rfl

/-- For every `s < i ≤ gs.length`, `(acc0Depths (gs.take i)).getD s 0 = gateDepthAt gs s`. -/
theorem gateDepthAt_take (gs : List ACC0GateOp) {i s : ℕ} (hi : i ≤ gs.length) (hs : s < i) :
    (acc0Depths (gs.take i)).getD s 0 = gateDepthAt gs s := by
  unfold gateDepthAt acc0Depths
  conv_rhs => rw [← List.take_append_drop i gs, acc0Depths_append_list]
  have hlen : ((gs.take i).foldl (fun ds g => ds ++ [acc0GateDepth ds g]) []).length = i := by
    rw [acc0Depths_foldl_length, List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left hi]
  have hs' : s < ((gs.take i).foldl (fun ds g => ds ++ [acc0GateDepth ds g]) []).length := by omega
  exact (acc0Depths_foldl_prefix (gs.drop i) _ hs').symm

/-- Every gate index `i < gs.length` has depth at most `(acc0Depths gs).foldl max 0`. -/
theorem gateDepthAt_le_depth (gs : List ACC0GateOp) {i : ℕ} (hi : i < gs.length) :
    gateDepthAt gs i ≤ (acc0Depths gs).foldl max 0 := by
  have hfold : ∀ (l : List ℕ) (init : ℕ), init ≤ l.foldl max init ∧ ∀ a ∈ l, a ≤ l.foldl max init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons x l ih =>
        intro init
        simp only [List.foldl_cons]
        obtain ⟨h1, h2⟩ := ih (max init x)
        refine ⟨(le_max_left init x).trans h1, fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact (le_max_right init a).trans h1
        · exact h2 a hmem
  unfold gateDepthAt
  have hlen : (acc0Depths gs).length = gs.length := by
    unfold acc0Depths
    rw [acc0Depths_foldl_length, List.length_nil, Nat.zero_add]
  have hi' : i < (acc0Depths gs).length := hlen ▸ hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  exact (hfold (acc0Depths gs) 0).2 _ (List.getElem_mem hi')

/-- Strict depth decrease for predecessor wires of `andGate`, `orGate`, and `modGate`. -/
theorem gateDepthAt_pred_lt (gs : List ACC0GateOp) {i s : ℕ} (hi : i < gs.length)
    (hs_lt : s < i) (srcs : List ℕ) (hs_mem : s ∈ srcs)
    (hgate : gs[i] = .andGate srcs ∨ gs[i] = .orGate srcs ∨ gs[i] = .modGate srcs) :
    gateDepthAt gs s < gateDepthAt gs i := by
  have hfold : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
      init ≤ l.foldl (fun acc u => max acc (f u)) init ∧
      ∀ u ∈ l, f u ≤ l.foldl (fun acc u => max acc (f u)) init := by
    intro l f
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons x l ih =>
        intro init
        simp only [List.foldl_cons]
        obtain ⟨h1, h2⟩ := ih (max init (f x))
        refine ⟨(le_max_left _ _).trans h1, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hmem
        · exact (le_max_right _ _).trans h1
        · exact h2 u hmem
  rw [gateDepthAt_eq gs hi]
  have hge := (hfold srcs (fun u => (acc0Depths (gs.take i)).getD u 0) 0).2 s hs_mem
  rw [gateDepthAt_take gs (Nat.le_of_lt hi) hs_lt] at hge
  rcases hgate with hg | hg | hg <;> rw [hg] <;> simp only [acc0GateDepth] <;> omega

/-- Resolves a chain of `.neg` gates in `gs` starting at `i` (bounded by fuel) to `(baseIdx, flip)`
where `gs[baseIdx]` is not a `.neg` gate (for well-formed circuits). -/
def resolveNegFuel (gs : List ACC0GateOp) : ℕ → ℕ → ℕ × Bool
  | 0, i => (i, false)
  | fuel + 1, i =>
      match gs[i]? with
      | some (.neg s) =>
          let res := resolveNegFuel gs fuel s
          (res.1, !res.2)
      | _ => (i, false)

/-- Canonical negation-chain resolver starting at gate `i` with fuel `i + 1`. -/
def resolveNeg (gs : List ACC0GateOp) (i : ℕ) : ℕ × Bool :=
  resolveNegFuel gs (i + 1) i

/-- Specification of `resolveNeg`: for any well-formed `MultiACC0Circuit m` `C` and `i < C.gates.length`,
`(base, flip) = resolveNeg C.gates i` satisfies `base ≤ i`, `gs[base]` is not `.neg`,
`gateDepthAt C.gates base = gateDepthAt C.gates i`, and `C.evalWire x i = xor flip (C.evalWire x base)`. -/
theorem resolveNeg_spec {m : ℕ} (C : MultiACC0Circuit m) (hwf : C.WellFormed)
    (i : ℕ) (hi : i < C.gates.length) :
    let res := resolveNeg C.gates i
    res.1 ≤ i ∧
    (∀ s, C.gates[res.1]? ≠ some (.neg s)) ∧
    gateDepthAt C.gates res.1 = gateDepthAt C.gates i ∧
    ∀ x : Fin C.varCount → Bool, C.evalWire x i = xor res.2 (C.evalWire x res.1) := by
  have haux : ∀ (fuel i : ℕ), i < fuel → i < C.gates.length →
      let res := resolveNegFuel C.gates fuel i
      res.1 ≤ i ∧
      (∀ s, C.gates[res.1]? ≠ some (.neg s)) ∧
      gateDepthAt C.gates res.1 = gateDepthAt C.gates i ∧
      ∀ x : Fin C.varCount → Bool, C.evalWire x i = xor res.2 (C.evalWire x res.1) := by
    intro fuel
    induction fuel with
    | zero => intro i hlt; omega
    | succ fuel ih =>
        intro i hlt hi
        unfold resolveNegFuel
        rw [List.getElem?_eq_getElem hi]
        cases hgate : C.gates[i] with
        | neg s =>
            have hvalid := hwf.2 ⟨i, hi⟩
            simp only [hgate, ACC0GateOp.valid, decide_eq_true_eq] at hvalid
            have hs_len : s < C.gates.length := lt_trans hvalid hi
            obtain ⟨h1, h2, h3, h4⟩ := ih s (by omega) hs_len
            refine ⟨h1.trans (Nat.le_of_lt hvalid), h2, ?_, fun x => ?_⟩
            · rw [h3, gateDepthAt_eq C.gates hi, hgate]
              simp only [acc0GateDepth]
              exact (gateDepthAt_take C.gates (Nat.le_of_lt hi) hvalid).symm
            · unfold MultiACC0Circuit.evalWire
              rw [acc0EvalGates_get m (List.ofFn x) C.gates hi, hgate]
              simp only [ACC0GateOp.eval]
              rw [acc0EvalGates_take_lookup m (List.ofFn x) C.gates (Nat.le_of_lt hi) hvalid]
              have hx := h4 x
              unfold MultiACC0Circuit.evalWire at hx
              rw [hx]
              cases (resolveNegFuel C.gates fuel s).2 <;>
                cases OracleCircuit.lookup (acc0EvalGates m (List.ofFn x) C.gates [])
                  (resolveNegFuel C.gates fuel s).1 <;> rfl
        | const _ | input _ | andGate _ | orGate _ | modGate _ =>
            refine ⟨le_rfl, ?_, rfl, fun x => by simp⟩
            intro s hneg
            rw [List.getElem?_eq_getElem hi, hgate] at hneg
            cases hneg
  exact haux (i + 1) i (Nat.lt_succ_self i) hi

/-- Fixed-shape random coin assignment across all `S` gates of a circuit over prime `p`. -/
abbrev CircuitCoin (p ℓ S : ℕ) := Fin S → GateCoin p ℓ S

/-- Coordinate-projection counting lemma: if predicate `P` on `Fin S → α` depends only on
coordinate `i`, then `M * |{ω | P (ω i)}| ≤ |Fin S → α|` whenever `M * |{r | P r}| ≤ |α|`. -/
theorem card_filter_coord_le {α : Type*} [Fintype α] [DecidableEq α] {S M : ℕ}
    (i : Fin S) (P : α → Prop) [DecidablePred P]
    (hP : M * (Finset.univ.filter P).card ≤ Fintype.card α) :
    M * (Finset.univ.filter (fun ω : Fin S → α => P (ω i))).card ≤
      Fintype.card (Fin S → α) := by
  classical
  have hpi :
      Finset.univ.filter (fun ω : Fin S → α => P (ω i)) =
      Fintype.piFinset (fun j : Fin S => if j = i then Finset.univ.filter P else Finset.univ) := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j; split_ifs with hj; subst hj; exact mem_filter.mpr ⟨mem_univ _, h⟩; exact mem_univ _
    · intro h; simpa using h i
  rw [hpi, Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hrest :
      ∏ j ∈ Finset.univ.erase i, (if j = i then Finset.univ.filter P else Finset.univ).card =
      (Fintype.card α) ^ (S - 1) := by
    calc
      ∏ j ∈ Finset.univ.erase i, (if j = i then Finset.univ.filter P else Finset.univ).card
          = ∏ _j ∈ Finset.univ.erase i, Fintype.card α := by
            refine Finset.prod_congr rfl fun j hj => by
              simp [Finset.ne_of_mem_erase hj]
      _ = (Fintype.card α) ^ (S - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
  rw [hrest, ← mul_assoc]
  have hS : 1 ≤ S := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
  calc
    M * (Finset.univ.filter P).card * (Fintype.card α) ^ (S - 1)
        ≤ Fintype.card α * (Fintype.card α) ^ (S - 1) := Nat.mul_le_mul_right _ hP
    _ = (Fintype.card α) ^ S := by
          rw [← pow_succ', Nat.sub_add_cancel hS]
    _ = Fintype.card (Fin S → α) := by simp [Fintype.card_fin]

/-- Single-gate local error event for gate `i : Fin C.gates.length` under coin `ω` on input `x`
over prime `p` (evaluating `probAndPoly`/`probOrPoly` on the true predecessor bits of `C`). -/
def gateLocalError {m : ℕ} (C : MultiACC0Circuit m) (p ℓ : ℕ)
    (i : Fin C.gates.length) (ω : CircuitCoin p ℓ C.gates.length)
    (x : Fin C.varCount → Bool) : Prop :=
  let S := C.gates.length
  match C.gates[i.val] with
  | .andGate srcs =>
      let Ps : Fin S → MLPoly S := fun j => if j.val ∈ srcs then MLPoly.var j else MLPoly.const 1
      let v : Fin S → Bool := fun j => C.evalWire x j.val
      ¬ ((probAndPoly p ℓ (ω i) Ps).eval v ≡
          (if C.evalWire x i.val then 1 else 0) [ZMOD (p : ℤ)])
  | .orGate srcs =>
      let Ps : Fin S → MLPoly S := fun j => if j.val ∈ srcs then MLPoly.var j else MLPoly.const 0
      let v : Fin S → Bool := fun j => C.evalWire x j.val
      ¬ ((probOrPoly p ℓ (ω i) Ps).eval v ≡
          (if C.evalWire x i.val then 1 else 0) [ZMOD (p : ℤ)])
  | _ => False

/-- Circuit-wide single-trial bad coin set: coins `ω` where some gate `i` commits a local error
on input `x`. -/
noncomputable def circuitBadCoins {m : ℕ} (C : MultiACC0Circuit m) (p ℓ : ℕ) [NeZero p]
    (x : Fin C.varCount → Bool) : Finset (CircuitCoin p ℓ C.gates.length) := by
  classical
  exact Finset.univ.filter (fun ω => ∃ i : Fin C.gates.length, gateLocalError C p ℓ i ω x)

/-- Membership characterization for `circuitBadCoins`. -/
theorem mem_circuitBadCoins_iff {m : ℕ} (C : MultiACC0Circuit m) (p ℓ : ℕ) [NeZero p]
    (x : Fin C.varCount → Bool) (ω : CircuitCoin p ℓ C.gates.length) :
    ω ∈ circuitBadCoins C p ℓ x ↔ ∃ i : Fin C.gates.length, gateLocalError C p ℓ i ω x := by
  classical
  unfold circuitBadCoins
  simp

/-- Union bound over all `S = C.gates.length` gates:
`p ^ ℓ * (circuitBadCoins C p ℓ x).card ≤ C.gates.length * Fintype.card (CircuitCoin p ℓ S)`. -/
theorem circuitBadCoins_card_bound {m : ℕ} (C : MultiACC0Circuit m) (hwf : C.WellFormed)
    (p ℓ : ℕ) [Fact p.Prime] (x : Fin C.varCount → Bool) :
    p ^ ℓ * (circuitBadCoins C p ℓ x).card ≤
      C.gates.length * Fintype.card (CircuitCoin p ℓ C.gates.length) := by
  classical
  let S := C.gates.length
  let gateBad : Fin S → Finset (CircuitCoin p ℓ S) := fun i =>
    Finset.univ.filter (fun ω => gateLocalError C p ℓ i ω x)
  have hcover : circuitBadCoins C p ℓ x ⊆ Finset.univ.biUnion gateBad := by
    intro ω hω
    obtain ⟨i, hi⟩ := (mem_circuitBadCoins_iff C p ℓ x ω).mp hω
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hi⟩⟩
  have hperGate : ∀ i : Fin S,
      p ^ ℓ * (gateBad i).card ≤ Fintype.card (CircuitCoin p ℓ S) := by
    intro i
    dsimp only [gateBad]
    unfold gateLocalError
    have hvalid := hwf.2 i
    cases hgate : C.gates[i.val] with
    | const _ | input _ | neg _ | modGate _ =>
        simp
    | andGate srcs =>
        simp only [hgate, ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hvalid
        let Ps : Fin S → MLPoly S := fun j => if j.val ∈ srcs then MLPoly.var j else MLPoly.const 1
        let v : Fin S → Bool := fun j => C.evalWire x j.val
        let b : Fin S → Bool := fun j => if j.val ∈ srcs then C.evalWire x j.val else true
        have hPs : ∀ j : Fin S, (Ps j).eval v ≡ (if b j then 1 else 0) [ZMOD (p : ℤ)] := by
          intro j
          dsimp only [Ps, b, v]
          by_cases hj : j.val ∈ srcs
          · simp [hj, boolVecToInt, Int.ModEq.refl]
          · simp [hj, Int.ModEq.refl]
        have heval_eq : C.evalWire x i.val = true ↔ ∀ j : Fin S, b j = true := by
          unfold MultiACC0Circuit.evalWire
          rw [acc0EvalGates_get m (List.ofFn x) C.gates i.isLt, hgate]
          simp only [ACC0GateOp.eval, List.all_eq_true]
          constructor
          · intro hall j
            dsimp only [b]
            split_ifs with hj
            · have hs_lt : j.val < i.val := hvalid j.val hj
              have hlk := acc0EvalGates_take_lookup m (List.ofFn x) C.gates
                (Nat.le_of_lt i.isLt) hs_lt
              unfold MultiACC0Circuit.evalWire
              rw [← hlk]
              exact hall j.val hj
            · rfl
          · intro hall s hs
            have hs_lt : s < i.val := hvalid s hs
            have hs_S : s < S := lt_trans hs_lt i.isLt
            have hlk := acc0EvalGates_take_lookup m (List.ofFn x) C.gates
              (Nat.le_of_lt i.isLt) hs_lt
            have hs_eval : C.evalWire x s = true := by
              simpa [b, hs] using hall ⟨s, hs_S⟩
            rw [hlk]
            exact hs_eval
        have htarget :
            (if C.evalWire x i.val = true then (1 : ℤ) else 0) =
            (if ∀ j : Fin S, b j = true then 1 else 0) := by
          simp only [heval_eq]
        simp_rw [htarget]
        exact card_filter_coord_le i _ (probAndPoly_error_count Ps b v hPs)
    | orGate srcs =>
        simp only [hgate, ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hvalid
        let Ps : Fin S → MLPoly S := fun j => if j.val ∈ srcs then MLPoly.var j else MLPoly.const 0
        let v : Fin S → Bool := fun j => C.evalWire x j.val
        let b : Fin S → Bool := fun j => if j.val ∈ srcs then C.evalWire x j.val else false
        have hPs : ∀ j : Fin S, (Ps j).eval v ≡ (if b j then 1 else 0) [ZMOD (p : ℤ)] := by
          intro j
          dsimp only [Ps, b, v]
          by_cases hj : j.val ∈ srcs
          · simp [hj, boolVecToInt, Int.ModEq.refl]
          · simp [hj, Int.ModEq.refl]
        have heval_eq : C.evalWire x i.val = true ↔ ∃ j : Fin S, b j = true := by
          unfold MultiACC0Circuit.evalWire
          rw [acc0EvalGates_get m (List.ofFn x) C.gates i.isLt, hgate]
          simp only [ACC0GateOp.eval, List.any_eq_true]
          constructor
          · rintro ⟨s, hs, hval⟩
            have hs_lt : s < i.val := hvalid s hs
            have hs_S : s < S := lt_trans hs_lt i.isLt
            have hlk := acc0EvalGates_take_lookup m (List.ofFn x) C.gates
              (Nat.le_of_lt i.isLt) hs_lt
            refine ⟨⟨s, hs_S⟩, ?_⟩
            dsimp only [b]
            simp only [hs, ↓reduceIte]
            unfold MultiACC0Circuit.evalWire
            rw [← hlk]
            exact hval
          · rintro ⟨j, hj⟩
            dsimp only [b] at hj
            by_cases hmem : j.val ∈ srcs
            · simp only [hmem, ↓reduceIte] at hj
              have hs_lt : j.val < i.val := hvalid j.val hmem
              have hlk := acc0EvalGates_take_lookup m (List.ofFn x) C.gates
                (Nat.le_of_lt i.isLt) hs_lt
              exact ⟨j.val, hmem, by rw [hlk]; exact hj⟩
            · simp only [hmem, ↓reduceIte] at hj
              cases hj
        have htarget :
            (if C.evalWire x i.val = true then (1 : ℤ) else 0) =
            (if ∃ j : Fin S, b j = true then 1 else 0) := by
          simp only [heval_eq]
        simp_rw [htarget]
        exact card_filter_coord_le i _ (probOrPoly_error_count Ps b v hPs)
  calc
    p ^ ℓ * (circuitBadCoins C p ℓ x).card
        ≤ p ^ ℓ * (Finset.univ.biUnion gateBad).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hcover)
    _ ≤ p ^ ℓ * ∑ i : Fin S, (gateBad i).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ i : Fin S, p ^ ℓ * (gateBad i).card := Finset.mul_sum ..
    _ ≤ ∑ _i : Fin S, Fintype.card (CircuitCoin p ℓ S) := Finset.sum_le_sum fun i _ => hperGate i
    _ = S * Fintype.card (CircuitCoin p ℓ S) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### General Composite-Modulus Compilation of `T` Trials into a Single `ModLayerChain` -/

/-- Canonical index equivalence for the constant-width scratchpad of `T` trials, `r + 1` slots
(slot `0` = main gate values, slots `1..r` = prime-power `MOD_{p_j^{e_j}}` outputs), and `S` gates. -/
def scratchEquiv (T r S : ℕ) : (Fin T × Fin (r + 1) × Fin S) ≃ Fin (T * ((r + 1) * S)) :=
  (Equiv.prodCongr (Equiv.refl (Fin T)) finProdFinEquiv).trans finProdFinEquiv

/-- Depth-`0` initialization layer mapping `n` input wires to `T * ((r + 1) * S)` scratchpad wires:
slot `(t, 0, i)` computes every depth-`0` gate (`const`, `input`, and `.neg` chains of them). -/
def depthZeroModLayer {m : ℕ} (C : MultiACC0Circuit m) (_hwf : C.WellFormed) (T r : ℕ) :
    ModPolyLayer C.varCount (T * ((r + 1) * C.gates.length)) :=
  let S := C.gates.length
  let e := scratchEquiv T r S
  let polyOfGate : Fin S → MLPoly C.varCount := fun i =>
    if gateDepthAt C.gates i.val = 0 then
      let res := resolveNeg C.gates i.val
      let basePoly : MLPoly C.varCount :=
        match C.gates[res.1]? with
        | some (.const true) => MLPoly.const 1
        | some (.const false) => MLPoly.const 0
        | some (.input idx) =>
            if h : idx < C.varCount then MLPoly.var ⟨idx, h⟩ else MLPoly.const 0
        | _ => MLPoly.const 0
      if res.2 then MLPoly.sub (MLPoly.const 1) basePoly else basePoly
    else MLPoly.const 0
  let polyFn : Fin (T * ((r + 1) * S)) → MLPoly C.varCount := fun a =>
    let ⟨_, k, i⟩ := e.symm a
    if k.val = 0 then polyOfGate i else MLPoly.const 0
  have hdeg : ∀ a, (polyFn a).HasDegAtMost 1 := by
    intro a
    dsimp only [polyFn]
    have hbase : ∀ (g : Option ACC0GateOp),
        (match g with
        | some (.const true) => MLPoly.const 1
        | some (.const false) => MLPoly.const 0
        | some (.input idx) =>
            if h : idx < C.varCount then MLPoly.var ⟨idx, h⟩ else MLPoly.const 0
        | _ => MLPoly.const 0).HasDegAtMost 1 := by
      intro g
      rcases g with _ | g
      · exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le 1)
      · cases g with
        | const b =>
            cases b <;> exact (MLPoly.hasDegAtMost_const _).mono (Nat.zero_le 1)
        | input idx =>
            by_cases h : idx < C.varCount
            · simp only [h, ↓reduceDIte]; exact MLPoly.hasDegAtMost_var ⟨idx, h⟩
            · simp only [h, ↓reduceDIte]; exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le 1)
        | neg _ | andGate _ | orGate _ | modGate _ =>
            exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le 1)
    by_cases hk0 : (e.symm a).2.1.val = 0
    · simp only [hk0, ↓reduceIte]
      dsimp only [polyOfGate]
      by_cases hd0 : gateDepthAt C.gates (e.symm a).2.2.val = 0
      · simp only [hd0, ↓reduceIte]
        cases hfl : (resolveNeg C.gates (e.symm a).2.2.val).2
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hbase _
        · simp only [↓reduceIte]
          exact MLPoly.hasDegAtMost_sub ((MLPoly.hasDegAtMost_const 1).mono (Nat.zero_le 1)) (hbase _)
      · simp only [hd0, ↓reduceIte]
        exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le 1)
    · simp only [hk0, ↓reduceIte]
      exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le 1)
  { prime := 2
    prime_isPrime := Nat.prime_two
    deg := 1
    poly := polyFn
    poly_deg := hdeg
    eval := fun a x => decide ((polyFn a).eval x % 2 ≠ 0)
    represents_mod := fun a x => by
      have hmod : (polyFn a).eval x % 2 = 0 ∨ (polyFn a).eval x % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · simp only [h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact (Int.modEq_zero_iff_dvd).mpr (Int.dvd_of_emod_eq_zero h0)
      · simp only [h1, ne_eq, one_ne_zero, not_false_eq_true, decide_true, ↓reduceIte]
        rw [Int.ModEq]
        omega }

/-- Correctness of `depthZeroModLayer`: every depth-`0` wire `(t, 0, i)` equals `C.evalWire x i`. -/
theorem depthZeroModLayer_eval_depth0 {m : ℕ} (C : MultiACC0Circuit m) (hwf : C.WellFormed)
    (T r : ℕ) (t : Fin T) (i : Fin C.gates.length) (hdep : gateDepthAt C.gates i.val = 0)
    (x : Fin C.varCount → Bool) :
    (depthZeroModLayer C hwf T r).eval (scratchEquiv T r C.gates.length (t, ⟨0, Nat.succ_pos r⟩, i)) x =
      C.evalWire x i.val := by
  unfold depthZeroModLayer
  dsimp only
  simp only [Equiv.symm_apply_apply, ↓reduceIte, hdep]
  obtain ⟨hbase_le, hnot_neg, hbase_dep, heval_xor⟩ := resolveNeg_spec C hwf i.val i.isLt
  set res := resolveNeg C.gates i.val
  have hbase_lt : res.1 < C.gates.length := lt_of_le_of_lt hbase_le i.isLt
  have hbase_dep0 : gateDepthAt C.gates res.1 = 0 := hbase_dep.trans hdep
  have hval_base :
      (match C.gates[res.1]? with
      | some (.const true) => MLPoly.const 1
      | some (.const false) => MLPoly.const 0
      | some (.input idx) =>
          if h : idx < C.varCount then MLPoly.var ⟨idx, h⟩ else MLPoly.const 0
      | _ => MLPoly.const 0).eval x = if C.evalWire x res.1 then 1 else 0 := by
    rw [List.getElem?_eq_getElem hbase_lt]
    have hvalid := hwf.2 ⟨res.1, hbase_lt⟩
    cases hgate : C.gates[res.1] with
    | const b =>
        have hw : C.evalWire x res.1 = b := by
          unfold MultiACC0Circuit.evalWire
          rw [acc0EvalGates_get m (List.ofFn x) C.gates hbase_lt, hgate]
          rfl
        rw [hw]
        cases b <;> simp
    | input idx =>
        simp only [hgate, ACC0GateOp.valid, decide_eq_true_eq] at hvalid
        have hw : C.evalWire x res.1 = x ⟨idx, hvalid⟩ := by
          unfold MultiACC0Circuit.evalWire
          rw [acc0EvalGates_get m (List.ofFn x) C.gates hbase_lt, hgate]
          simp [ACC0GateOp.eval, OracleCircuit.lookup, hvalid]
        rw [hw]
        simp only [hvalid, ↓reduceDIte, MLPoly.eval_var]
        rfl
    | neg s =>
        exfalso
        exact hnot_neg s (by rw [List.getElem?_eq_getElem hbase_lt, hgate])
    | andGate srcs =>
        exfalso
        rw [gateDepthAt_eq C.gates hbase_lt, hgate] at hbase_dep0
        simp [acc0GateDepth] at hbase_dep0
    | orGate srcs =>
        exfalso
        rw [gateDepthAt_eq C.gates hbase_lt, hgate] at hbase_dep0
        simp [acc0GateDepth] at hbase_dep0
    | modGate srcs =>
        exfalso
        rw [gateDepthAt_eq C.gates hbase_lt, hgate] at hbase_dep0
        simp [acc0GateDepth] at hbase_dep0
  rw [heval_xor x]
  cases hflip : res.2 <;> cases hb : C.evalWire x res.1 <;>
    simp [hb, hval_base]

/-- Sublayer A (prime power `(p, e)` at index `j : Fin r` for depth level `δ`): computes
`MOD_{p^e}` on every depth-`δ` `.modGate` into slot `(t, j.succ, i)` and passes all other wires
through unchanged, using a single prime `p` and degree `p ^ e - 1`. -/
def primePowSubLayer {m : ℕ} (C : MultiACC0Circuit m) (_hwf : C.WellFormed)
    (T r : ℕ) (δ : ℕ) (j : Fin r) (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    ModPolyLayer (T * ((r + 1) * C.gates.length)) (T * ((r + 1) * C.gates.length)) :=
  let S := C.gates.length
  let W := T * ((r + 1) * S)
  let eIdx := scratchEquiv T r S
  haveI : Fact p.Prime := ⟨hp⟩
  have hpe_ge1 : 1 ≤ p ^ e - 1 := by
    have h2 : 2 ≤ p ^ e := hp.two_le.trans (Nat.le_self_pow (by omega) p)
    omega
  let slot0 : Fin T → Fin S → Fin W := fun t u => eIdx (t, ⟨0, Nat.succ_pos r⟩, u)
  let polyFn : Fin W → MLPoly W := fun a =>
    let ⟨t, k, i⟩ := eIdx.symm a
    if k = j.succ then
      if gateDepthAt C.gates i.val = δ then
        match C.gates[i.val] with
        | .modGate srcs =>
            let Ps : Fin srcs.length → MLPoly W := fun u =>
              if h : srcs[u.val] < S then MLPoly.var (slot0 t ⟨srcs[u.val], h⟩) else MLPoly.const 0
            modPrimePowPoly p e Ps
        | _ => MLPoly.const 0
      else MLPoly.const 0
    else MLPoly.var a
  let evalFn : Fin W → (Fin W → Bool) → Bool := fun a v =>
    let ⟨t, k, i⟩ := eIdx.symm a
    if k = j.succ then
      if gateDepthAt C.gates i.val = δ then
        match C.gates[i.val] with
        | .modGate srcs =>
            let b : Fin srcs.length → Bool := fun u =>
              if h : srcs[u.val] < S then v (slot0 t ⟨srcs[u.val], h⟩) else false
            decide ((Finset.univ.filter (fun u : Fin srcs.length => b u = true)).card % p ^ e ≠ 0)
        | _ => false
      else false
    else v a
  { prime := p
    prime_isPrime := hp
    deg := p ^ e - 1
    poly := polyFn
    poly_deg := fun a => by
      dsimp only [polyFn]
      by_cases hkj : (eIdx.symm a).2.1 = j.succ
      · simp only [hkj, ↓reduceIte]
        by_cases hdep : gateDepthAt C.gates (eIdx.symm a).2.2.val = δ
        · simp only [hdep, ↓reduceIte]
          cases hgate : C.gates[(eIdx.symm a).2.2.val] with
          | modGate srcs =>
              have hdeg := modPrimePowPoly_hasDegAtMost (p := p) (e := e) (d := 1) hp.one_le
                (fun u : Fin srcs.length =>
                  if h : srcs[u.val] < S then MLPoly.var (slot0 (eIdx.symm a).1 ⟨srcs[u.val], h⟩)
                  else MLPoly.const 0)
                (fun u => by
                  by_cases h : srcs[u.val] < S
                  · simp only [h, ↓reduceDIte]; exact MLPoly.hasDegAtMost_var _
                  · simp only [h, ↓reduceDIte]; exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le 1))
              simpa only [mul_one] using hdeg
          | const _ | input _ | neg _ | andGate _ | orGate _ =>
              exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le _)
        · simp only [hdep, ↓reduceIte]
          exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le _)
      · simp only [hkj, ↓reduceIte]
        exact (MLPoly.hasDegAtMost_var a).mono hpe_ge1
    eval := evalFn
    represents_mod := fun a v => by
      dsimp only [polyFn, evalFn]
      by_cases hkj : (eIdx.symm a).2.1 = j.succ
      · simp only [hkj, ↓reduceIte]
        by_cases hdep : gateDepthAt C.gates (eIdx.symm a).2.2.val = δ
        · simp only [hdep, ↓reduceIte]
          cases hgate : C.gates[(eIdx.symm a).2.2.val] with
          | modGate srcs =>
              let Ps : Fin srcs.length → MLPoly W := fun u =>
                if h : srcs[u.val] < S then MLPoly.var (slot0 (eIdx.symm a).1 ⟨srcs[u.val], h⟩)
                else MLPoly.const 0
              let b : Fin srcs.length → Bool := fun u =>
                if h : srcs[u.val] < S then v (slot0 (eIdx.symm a).1 ⟨srcs[u.val], h⟩) else false
              have hPs : ∀ u, (Ps u).eval v ≡ (if b u then 1 else 0) [ZMOD (p : ℤ)] := fun u => by
                dsimp only [Ps, b]
                by_cases h : srcs[u.val] < S
                · simp [h, boolVecToInt, Int.ModEq.refl]
                · simp [h, Int.ModEq.refl]
              have hmp := modPrimePowPoly_eval_modEq (p := p) (e := e) Ps b v hPs
              simpa only [decide_eq_true_eq] using hmp
          | const _ | input _ | neg _ | andGate _ | orGate _ =>
              simp [Int.ModEq.refl]
        · simp only [hdep, ↓reduceIte]
          simp [Int.ModEq.refl]
      · simp only [hkj, ↓reduceIte]
        simp [boolVecToInt, Int.ModEq.refl] }

/-- Sublayer B (depth level `δ ≥ 1`, prime `2`, degree `max (max ℓ r) 1`): computes every depth-`δ`
gate (including `.andGate`, `.orGate`, `.modGate` via `exactOrPoly`, and `.neg` chains via
`resolveNeg`) into slot `0`, preserving all depth-`(< δ)` gates in slot `0`. -/
def combineSubLayer {m : ℕ} (C : MultiACC0Circuit m) (T r ℓ δ : ℕ)
    (rs : Fin T → CircuitCoin 2 ℓ C.gates.length) :
    ModPolyLayer (T * ((r + 1) * C.gates.length)) (T * ((r + 1) * C.gates.length)) :=
  let S := C.gates.length
  let W := T * ((r + 1) * S)
  let eIdx := scratchEquiv T r S
  let D := max (max ℓ r) 1
  let slot0 : Fin T → Fin S → Fin W := fun t u => eIdx (t, ⟨0, Nat.succ_pos r⟩, u)
  let basePoly : Fin T → Fin S → MLPoly W := fun t idx =>
    match C.gates[idx.val] with
    | .andGate srcs =>
        let Ps : Fin S → MLPoly W := fun u =>
          if u.val ∈ srcs then MLPoly.var (slot0 t u) else MLPoly.const 1
        probAndPoly 2 ℓ (rs t idx) Ps
    | .orGate srcs =>
        let Ps : Fin S → MLPoly W := fun u =>
          if u.val ∈ srcs then MLPoly.var (slot0 t u) else MLPoly.const 0
        probOrPoly 2 ℓ (rs t idx) Ps
    | .modGate _ =>
        exactOrPoly (fun j : Fin r => MLPoly.var (eIdx (t, j.succ, idx)))
    | _ => MLPoly.const 0
  let polyFn : Fin W → MLPoly W := fun a =>
    let ⟨t, k, i⟩ := eIdx.symm a
    if k.val = 0 then
      if gateDepthAt C.gates i.val < δ then MLPoly.var a
      else if gateDepthAt C.gates i.val = δ then
        let res := resolveNeg C.gates i.val
        if hlt : res.1 < S then
          let q := basePoly t ⟨res.1, hlt⟩
          if res.2 then MLPoly.sub (MLPoly.const 1) q else q
        else MLPoly.const 0
      else MLPoly.const 0
    else MLPoly.const 0
  have hbaseDeg : ∀ t idx, (basePoly t idx).HasDegAtMost D := fun t idx => by
    dsimp only [basePoly]
    cases C.gates[idx.val] with
    | andGate srcs =>
        have h := probAndPoly_hasDegAtMost (p := 2) (ℓ := ℓ) (d := 1) (rs t idx)
          (fun u : Fin S => if u.val ∈ srcs then MLPoly.var (slot0 t u) else MLPoly.const 1)
          (fun u => by
            split_ifs
            · exact MLPoly.hasDegAtMost_var _
            · exact (MLPoly.hasDegAtMost_const 1).mono (Nat.zero_le 1))
        refine h.mono ?_
        dsimp only [D]; omega
    | orGate srcs =>
        have h := probOrPoly_hasDegAtMost (p := 2) (ℓ := ℓ) (d := 1) (rs t idx)
          (fun u : Fin S => if u.val ∈ srcs then MLPoly.var (slot0 t u) else MLPoly.const 0)
          (fun u => by
            split_ifs
            · exact MLPoly.hasDegAtMost_var _
            · exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le 1))
        refine h.mono ?_
        dsimp only [D]; omega
    | modGate _ =>
        have h := exactOrPoly_hasDegAtMost (d := 1)
          (fun j : Fin r => MLPoly.var (eIdx (t, j.succ, idx)))
          (fun _ => MLPoly.hasDegAtMost_var _)
        refine h.mono ?_
        dsimp only [D]; omega
    | const _ | input _ | neg _ =>
        exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le _)
  { prime := 2
    prime_isPrime := Nat.prime_two
    deg := D
    poly := polyFn
    poly_deg := fun a => by
      dsimp only [polyFn]
      by_cases hk0 : (eIdx.symm a).2.1.val = 0
      · simp only [hk0, ↓reduceIte]
        by_cases hlt : gateDepthAt C.gates (eIdx.symm a).2.2.val < δ
        · simp only [hlt, ↓reduceIte]
          exact (MLPoly.hasDegAtMost_var a).mono (le_max_right _ _)
        · simp only [hlt, ↓reduceIte]
          by_cases heq : gateDepthAt C.gates (eIdx.symm a).2.2.val = δ
          · simp only [heq, ↓reduceIte]
            by_cases hres : (resolveNeg C.gates (eIdx.symm a).2.2.val).1 < S
            · simp only [hres, ↓reduceDIte]
              cases (resolveNeg C.gates (eIdx.symm a).2.2.val).2
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact hbaseDeg _ _
              · simp only [↓reduceIte]
                exact MLPoly.hasDegAtMost_sub ((MLPoly.hasDegAtMost_const 1).mono (Nat.zero_le _))
                  (hbaseDeg _ _)
            · simp only [hres, ↓reduceDIte]
              exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le _)
          · simp only [heq, ↓reduceIte]
            exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le _)
      · simp only [hk0, ↓reduceIte]
        exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le _)
    eval := fun a v => decide ((polyFn a).eval v % 2 ≠ 0)
    represents_mod := fun a v => by
      have hmod : (polyFn a).eval v % 2 = 0 ∨ (polyFn a).eval v % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · simp only [h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact Int.modEq_zero_iff_dvd.mpr (Int.dvd_of_emod_eq_zero h0)
      · simp only [h1, ne_eq, one_ne_zero, not_false_eq_true, decide_true, ↓reduceIte]
        rw [Int.ModEq]
        omega }

/-- Appends all `r` prime-power sublayers for depth level `δ` onto an existing chain. -/
def appendPrimePowSubLayers {m : ℕ} (hm : 2 ≤ m) (C : MultiACC0Circuit m) (hwf : C.WellFormed)
    (T δ : ℕ) :
    ∀ (k : ℕ), k ≤ (primePowerFactors m).length →
      ModLayerChain C.varCount (T * (((primePowerFactors m).length + 1) * C.gates.length)) →
      ModLayerChain C.varCount (T * (((primePowerFactors m).length + 1) * C.gates.length))
  | 0, _, chain => chain
  | k + 1, hk, chain =>
      let prev := appendPrimePowSubLayers hm C hwf T δ k (Nat.le_of_succ_le hk) chain
      let ppf := primePowerFactors m
      have hk' : k < ppf.length := Nat.lt_of_succ_le hk
      let pe := ppf[k]'hk'
      have hspec := primePowerFactors_spec hm (List.getElem_mem (l := ppf) hk')
      ModLayerChain.cons prev
        (primePowSubLayer C hwf T ppf.length δ ⟨k, hk'⟩ pe.1 pe.2
          hspec.1 hspec.2.1)

/-- Compiles `T` parallel trials of `MultiACC0Circuit m` `C` up through depth `d` into a single
`ModLayerChain` of depth `1 + ((primePowerFactors m).length + 1) * d`. -/
def compileTrialsToChain {m : ℕ} (hm : 2 ≤ m) (C : MultiACC0Circuit m) (hwf : C.WellFormed)
    (T ℓ : ℕ) (rs : Fin T → CircuitCoin 2 ℓ C.gates.length) :
    ℕ → ModLayerChain C.varCount (T * (((primePowerFactors m).length + 1) * C.gates.length))
  | 0 =>
      ModLayerChain.cons ModLayerChain.nil
        (depthZeroModLayer C hwf T (primePowerFactors m).length)
  | d + 1 =>
      let prev := compileTrialsToChain hm C hwf T ℓ rs d
      let withPP := appendPrimePowSubLayers hm C hwf T (d + 1) (primePowerFactors m).length le_rfl prev
      ModLayerChain.cons withPP
        (combineSubLayer C T (primePowerFactors m).length ℓ (d + 1) rs)

/-- Depth formula for `appendPrimePowSubLayers`. -/
private theorem appendPrimePowSubLayers_depth {m : ℕ} (hm : 2 ≤ m) (C : MultiACC0Circuit m)
    (hwf : C.WellFormed) (T δ : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ (primePowerFactors m).length)
      (chain : ModLayerChain C.varCount (T * (((primePowerFactors m).length + 1) * C.gates.length))),
      (appendPrimePowSubLayers hm C hwf T δ k hk chain).depth = chain.depth + k
  | 0, _, _ => rfl
  | k + 1, hk, chain => by
      simp only [appendPrimePowSubLayers, ModLayerChain.depth]
      rw [appendPrimePowSubLayers_depth hm C hwf T δ k (Nat.le_of_succ_le hk) chain]
      omega

/-- Exact layer-count formula for `compileTrialsToChain`: `1 + (r + 1) * d`. -/
theorem compileTrialsToChain_depth {m : ℕ} (hm : 2 ≤ m) (C : MultiACC0Circuit m)
    (hwf : C.WellFormed) (T ℓ : ℕ) (rs : Fin T → CircuitCoin 2 ℓ C.gates.length) (d : ℕ) :
    (compileTrialsToChain hm C hwf T ℓ rs d).depth =
      1 + ((primePowerFactors m).length + 1) * d := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [compileTrialsToChain, ModLayerChain.depth]
      rw [appendPrimePowSubLayers_depth, ih]
      ring

/-- Layer-boundedness helper for `appendPrimePowSubLayers`. -/
private theorem appendPrimePowSubLayers_bounded {m : ℕ} (hm : 2 ≤ m) (C : MultiACC0Circuit m)
    (hwf : C.WellFormed) (T δ W_max δ_max : ℕ)
    (hW : T * (((primePowerFactors m).length + 1) * C.gates.length) ≤ W_max)
    (hδ : m ≤ δ_max) :
    ∀ (k : ℕ) (hk : k ≤ (primePowerFactors m).length)
      (chain : ModLayerChain C.varCount (T * (((primePowerFactors m).length + 1) * C.gates.length))),
      chain.Bounded W_max m δ_max →
      (appendPrimePowSubLayers hm C hwf T δ k hk chain).Bounded W_max m δ_max
  | 0, _, _, hc => hc
  | k + 1, hk, chain, hc => by
      have hprev := appendPrimePowSubLayers_bounded hm C hwf T δ W_max δ_max hW hδ k
        (Nat.le_of_succ_le hk) chain hc
      have hspec := primePowerFactors_spec hm
        (List.getElem_mem (l := primePowerFactors m) (n := k) (Nat.lt_of_succ_le hk))
      refine ⟨hprev, hW, ?_, ?_⟩
      · exact (Nat.le_self_pow (by omega) _).trans hspec.2.2.2.2
      · exact (Nat.sub_le _ 1).trans (hspec.2.2.2.2.trans hδ)

/-- Uniform layer bounds on `compileTrialsToChain`: every layer has input width
`≤ max C.varCount (T * ((r + 1) * S))`, prime `≤ m`, and degree `≤ max (max ℓ m) 1`. -/
theorem compileTrialsToChain_bounded {m : ℕ} (hm : 2 ≤ m) (C : MultiACC0Circuit m)
    (hwf : C.WellFormed) (T ℓ : ℕ) (rs : Fin T → CircuitCoin 2 ℓ C.gates.length) (d : ℕ) :
    (compileTrialsToChain hm C hwf T ℓ rs d).Bounded
      (max C.varCount (T * (((primePowerFactors m).length + 1) * C.gates.length)))
      m (max (max ℓ m) 1) := by
  let r := (primePowerFactors m).length
  let W_max := max C.varCount (T * ((r + 1) * C.gates.length))
  let δ_max := max (max ℓ m) 1
  have hr_le_m : r ≤ m :=
    (primePowerFactors_length_bounds hm).2.trans (Nat.le_of_lt (Nat.log_lt_self 2 (by omega)))
  induction d with
  | zero =>
      exact ⟨trivial, le_max_left _ _, hm, le_max_right _ _⟩
  | succ d ih =>
      have hpp := appendPrimePowSubLayers_bounded hm C hwf T (d + 1) W_max δ_max
        (le_max_right _ _) ((le_max_right ℓ m).trans (le_max_left _ _)) r le_rfl _ ih
      refine ⟨hpp, le_max_right _ _, hm, ?_⟩
      change max (max ℓ r) 1 ≤ max (max ℓ m) 1
      exact max_le_max_right 1 (max_le_max_left ℓ hr_le_m)

/-- Helper: `appendPrimePowSubLayers` preserves slot `0` and writes exact `MOD_{p_j^{e_j}}` into
slots `j.succ` (`j < k`) for depth-`δ` `.modGate`s. -/
private theorem appendPrimePowSubLayers_eval {m : ℕ} (hm : 2 ≤ m) (C : MultiACC0Circuit m)
    (hwf : C.WellFormed) (T δ : ℕ)
    (chain : ModLayerChain C.varCount (T * (((primePowerFactors m).length + 1) * C.gates.length)))
    (x : Fin C.varCount → Bool) :
    ∀ (k : ℕ) (hk : k ≤ (primePowerFactors m).length),
      let r := (primePowerFactors m).length
      let S := C.gates.length
      let out := (appendPrimePowSubLayers hm C hwf T δ k hk chain).eval x
      (∀ (t : Fin T) (i : Fin S),
        out (scratchEquiv T r S (t, ⟨0, Nat.succ_pos r⟩, i)) =
          chain.eval x (scratchEquiv T r S (t, ⟨0, Nat.succ_pos r⟩, i))) ∧
      (∀ (t : Fin T) (j : Fin r) (_hj : j.val < k) (i : Fin S)
        (_hdep : gateDepthAt C.gates i.val = δ) (srcs : List ℕ) (_hgate : C.gates[i.val] = .modGate srcs),
        let ppf := primePowerFactors m
        let pe := ppf[j.val]'(j.isLt)
        let b : Fin srcs.length → Bool := fun u =>
          if h : srcs[u.val] < S then
            chain.eval x (scratchEquiv T r S (t, ⟨0, Nat.succ_pos r⟩, ⟨srcs[u.val], h⟩))
          else false
        out (scratchEquiv T r S (t, j.succ, i)) =
          decide ((Finset.univ.filter (fun u : Fin srcs.length => b u = true)).card %
            (pe.1 ^ pe.2) ≠ 0))
  | 0, _ => ⟨fun _ _ => rfl, fun _ _ hj => by omega⟩
  | k + 1, hk => by
      obtain ⟨ih0, ihj⟩ := appendPrimePowSubLayers_eval hm C hwf T δ chain x k (Nat.le_of_succ_le hk)
      dsimp only
      let r := (primePowerFactors m).length
      let S := C.gates.length
      let prev := appendPrimePowSubLayers hm C hwf T δ k (Nat.le_of_succ_le hk) chain
      constructor
      · intro t i
        simp only [appendPrimePowSubLayers, ModLayerChain.eval, primePowSubLayer]
        simp only [Equiv.symm_apply_apply]
        have hne : (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) ≠ (⟨k, Nat.lt_of_succ_le hk⟩ : Fin r).succ := by
          intro h; have := congrArg Fin.val h; simp at this
        simp only [hne, ↓reduceIte]
        exact ih0 t i
      · intro t j hj i hdep srcs hgate
        simp only [appendPrimePowSubLayers, ModLayerChain.eval, primePowSubLayer]
        simp only [Equiv.symm_apply_apply]
        by_cases hjk : j.val = k
        · have hjeq : j.succ = (⟨k, Nat.lt_of_succ_le hk⟩ : Fin r).succ := Fin.ext (by simp [hjk])
          simp only [hjeq, ↓reduceIte, hdep, hgate]
          let ppf := primePowerFactors m
          have hk' : k < ppf.length := Nat.lt_of_succ_le hk
          have hpe : ppf[k]'hk' = ppf[j.val]'j.isLt := by
            congr 1; omega
          have hcard :
              (Finset.univ.filter (fun u : Fin srcs.length =>
                (if h : srcs[u.val] < S then
                  prev.eval x (scratchEquiv T r S (t, ⟨0, Nat.succ_pos r⟩, ⟨srcs[u.val], h⟩))
                else false) = true)).card =
              (Finset.univ.filter (fun u : Fin srcs.length =>
                (if h : srcs[u.val] < S then
                  chain.eval x (scratchEquiv T r S (t, ⟨0, Nat.succ_pos r⟩, ⟨srcs[u.val], h⟩))
                else false) = true)).card := by
            congr 1
            ext u
            simp only [mem_filter, mem_univ, true_and]
            by_cases hu : srcs[u.val] < S
            · simp only [hu, ↓reduceDIte]
              have h0 := ih0 t ⟨srcs[u.val], hu⟩
              rw [h0]
            · simp only [hu, ↓reduceDIte]
          change decide ((Finset.univ.filter (fun u : Fin srcs.length =>
            (if h : srcs[u.val] < S then
              prev.eval x (scratchEquiv T r S (t, ⟨0, Nat.succ_pos r⟩, ⟨srcs[u.val], h⟩))
            else false) = true)).card % ((ppf[k]'hk').1 ^ (ppf[k]'hk').2) ≠ 0) = _
          rw [hcard, hpe]
        · have hne : j.succ ≠ (⟨k, Nat.lt_of_succ_le hk⟩ : Fin r).succ := by
            intro h; have := congrArg Fin.val h; simp at this; exact hjk this
          simp only [hne, ↓reduceIte]
          exact ihj t j (by omega) i hdep srcs hgate

/-- Helper: filter length on a list `srcs` equals `Finset.card` over `Fin srcs.length`. -/
private theorem list_filter_length_eq_finset_card (srcs : List ℕ) (f : ℕ → Bool) :
    (srcs.filter f).length =
      (Finset.univ.filter (fun u : Fin srcs.length => f (srcs[u.val]) = true)).card := by
  induction srcs with
  | nil => simp
  | cons a l ih =>
      simp only [List.filter_cons]
      let al : List ℕ := a :: l
      have hcard :
          (Finset.univ.filter (fun u : Fin (l.length + 1) => f al[u.val] = true)).card =
          (if f a = true then 1 else 0) +
          (Finset.univ.filter (fun u : Fin l.length => f l[u.val] = true)).card := by
        rw [Finset.card_filter, Fin.sum_univ_succ]
        simp only [al, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
          Finset.card_filter]
        rfl
      change (if f a = true then a :: l.filter f else l.filter f).length =
        (Finset.univ.filter (fun u : Fin (l.length + 1) => f al[u.val] = true)).card
      rw [hcard, ← ih]
      cases hfa : f a <;> simp [Nat.add_comm]

/-- **Key Soundness Theorem for `compileTrialsToChain` (`compileTrialsToChain_eval_good`):**
For any input `x` and any trial `t : Fin T` whose coin `rs t` is NOT in `circuitBadCoins C 2 ℓ x`,
every gate `i` of depth `≤ d` evaluates in slot `(t, 0, i)` to the exact true wire value
`C.evalWire x i.val`! -/
theorem compileTrialsToChain_eval_good {m : ℕ} (hm : 2 ≤ m) (C : MultiACC0Circuit m)
    (hwf : C.WellFormed) (T ℓ : ℕ) (rs : Fin T → CircuitCoin 2 ℓ C.gates.length)
    (x : Fin C.varCount → Bool) (t : Fin T)
    (hgood : rs t ∉ circuitBadCoins C 2 ℓ x) :
    ∀ (d : ℕ) (i : Fin C.gates.length), gateDepthAt C.gates i.val ≤ d →
      (compileTrialsToChain hm C hwf T ℓ rs d).eval x
        (scratchEquiv T (primePowerFactors m).length C.gates.length
          (t, ⟨0, Nat.succ_pos _⟩, i)) = C.evalWire x i.val := by
  classical
  have hno_err : ∀ i : Fin C.gates.length, ¬ gateLocalError C 2 ℓ i (rs t) x := by
    intro i hi
    exact hgood ((mem_circuitBadCoins_iff C 2 ℓ x (rs t)).mpr ⟨i, hi⟩)
  intro d
  induction d with
  | zero =>
      intro i hdep
      have h0 : gateDepthAt C.gates i.val = 0 := Nat.eq_zero_of_le_zero hdep
      exact depthZeroModLayer_eval_depth0 C hwf T (primePowerFactors m).length t i h0 x
  | succ d ih =>
      intro i hdep
      let r := (primePowerFactors m).length
      let S := C.gates.length
      let prev := compileTrialsToChain hm C hwf T ℓ rs d
      let withPP := appendPrimePowSubLayers hm C hwf T (d + 1) r le_rfl prev
      obtain ⟨hPP0, hPPj⟩ := appendPrimePowSubLayers_eval hm C hwf T (d + 1) prev x r le_rfl
      -- Abstract `v := withPP.eval x` so tactics never unfold `appendPrimePowSubLayers`.
      suffices hstep : ∀ (v : Fin (T * ((r + 1) * S)) → Bool),
          (∀ u : Fin S, v (scratchEquiv T r S (t, ⟨0, Nat.succ_pos r⟩, u)) =
            prev.eval x (scratchEquiv T r S (t, ⟨0, Nat.succ_pos r⟩, u))) →
          (∀ (j : Fin r) (u : Fin S) (_hdep : gateDepthAt C.gates u.val = d + 1)
            (srcs : List ℕ) (_hgate : C.gates[u.val] = .modGate srcs),
            let ppf := primePowerFactors m
            let pe := ppf[j.val]'(j.isLt)
            let b : Fin srcs.length → Bool := fun w =>
              if h : srcs[w.val] < S then
                prev.eval x (scratchEquiv T r S (t, ⟨0, Nat.succ_pos r⟩, ⟨srcs[w.val], h⟩))
              else false
            v (scratchEquiv T r S (t, j.succ, u)) =
              decide ((Finset.univ.filter (fun w : Fin srcs.length => b w = true)).card %
                (pe.1 ^ pe.2) ≠ 0)) →
          (combineSubLayer C T r ℓ (d + 1) rs).eval
            (scratchEquiv T r S (t, ⟨0, Nat.succ_pos r⟩, i)) v = C.evalWire x i.val by
        exact hstep (withPP.eval x) (fun u => hPP0 t u)
          (fun j u hdu srcs hgu => hPPj t j j.isLt u hdu srcs hgu)
      intro v hv0 hvj
      unfold combineSubLayer
      dsimp only
      have hsymm : (scratchEquiv T r C.gates.length).symm
          (scratchEquiv T r S (t, ⟨0, Nat.succ_pos r⟩, i)) = (t, ⟨0, Nat.succ_pos r⟩, i) :=
        Equiv.symm_apply_apply _ _
      simp only [hsymm, ↓reduceIte]
      by_cases hlt : gateDepthAt C.gates i.val < d + 1
      · simp only [hlt, ↓reduceIte, MLPoly.eval_var, boolVecToInt]
        rw [hv0 i, ih i (by omega)]
        cases C.evalWire x i.val <;> rfl
      · have heq : gateDepthAt C.gates i.val = d + 1 := by omega
        simp only [hlt, ↓reduceIte]
        simp only [heq, ↓reduceIte]
        obtain ⟨hbase_le, hnot_neg, hbase_dep, heval_xor⟩ := resolveNeg_spec C hwf i.val i.isLt
        let res := resolveNeg C.gates i.val
        have hbase_lt : res.1 < C.gates.length := lt_of_le_of_lt hbase_le i.isLt
        have hbase_dep_eq : gateDepthAt C.gates res.1 = d + 1 := hbase_dep.trans heq
        have hbase_lt' : (resolveNeg C.gates i.val).1 < C.gates.length := hbase_lt
        simp only [hbase_lt', ↓reduceDIte]
        let baseIdx : Fin S := ⟨res.1, hbase_lt⟩
        have hvalid := hwf.2 baseIdx
        -- Show the unflipped base polynomial evaluates mod 2 to `C.evalWire x baseIdx.val`.
        let qBase : MLPoly (T * ((r + 1) * S)) :=
          match C.gates[baseIdx.val] with
          | .andGate srcs =>
              probAndPoly 2 ℓ (rs t baseIdx)
                (fun u : Fin S =>
                  if u.val ∈ srcs then
                    MLPoly.var (scratchEquiv T r S (t, ⟨0, Nat.succ_pos r⟩, u))
                  else MLPoly.const 1)
          | .orGate srcs =>
              probOrPoly 2 ℓ (rs t baseIdx)
                (fun u : Fin S =>
                  if u.val ∈ srcs then
                    MLPoly.var (scratchEquiv T r S (t, ⟨0, Nat.succ_pos r⟩, u))
                  else MLPoly.const 0)
          | .modGate _ =>
              exactOrPoly (fun j : Fin r => MLPoly.var (scratchEquiv T r S (t, j.succ, baseIdx)))
          | _ => MLPoly.const 0
        have hbase_mod : qBase.eval v ≡ (if C.evalWire x baseIdx.val then 1 else 0) [ZMOD 2] := by
          dsimp only [qBase]
          cases hgate : C.gates[baseIdx.val] with
          | const _ =>
              exfalso
              rw [gateDepthAt_eq C.gates hbase_lt, hgate] at hbase_dep_eq
              simp [acc0GateDepth] at hbase_dep_eq
          | input _ =>
              exfalso
              rw [gateDepthAt_eq C.gates hbase_lt, hgate] at hbase_dep_eq
              simp [acc0GateDepth] at hbase_dep_eq
          | neg s =>
              exfalso
              exact hnot_neg s (by rw [List.getElem?_eq_getElem hbase_lt, hgate])
          | andGate srcs =>
              simp only [hgate, ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hvalid
              have hne := hno_err baseIdx
              unfold gateLocalError at hne
              simp only [hgate] at hne
              push Not at hne
              have heval_eq :
                  (probAndPoly 2 ℓ (rs t baseIdx)
                    (fun u : Fin S =>
                      if u.val ∈ srcs then
                        MLPoly.var (scratchEquiv T r S (t, ⟨0, Nat.succ_pos r⟩, u))
                      else MLPoly.const 1)).eval v =
                  (probAndPoly 2 ℓ (rs t baseIdx)
                    (fun u : Fin S => if u.val ∈ srcs then MLPoly.var u else MLPoly.const 1)).eval
                      (fun u : Fin S => C.evalWire x u.val) := by
                unfold probAndPoly probOrPoly
                simp only [MLPoly.eval_sub, MLPoly.eval_const, MLPoly.eval_finProd, MLPoly.eval_pow,
                  MLPoly.eval_sum, MLPoly.eval_scale]
                refine congrArg (1 - ·) (congrArg (1 - ·) ?_)
                refine Finset.prod_congr rfl fun s _ => congrArg (1 - ·) (congrArg (· ^ (2 - 1)) ?_)
                refine Finset.sum_congr rfl fun u _ => congrArg (_ * ·) (congrArg (1 - ·) ?_)
                split_ifs with hu
                · simp only [MLPoly.eval_var, boolVecToInt]
                  have hu_lt : u.val < baseIdx.val := hvalid u.val hu
                  have hu_dep : gateDepthAt C.gates u.val ≤ d := by
                    have hlt' := gateDepthAt_pred_lt C.gates hbase_lt hu_lt srcs hu (Or.inl hgate)
                    omega
                  rw [hv0 u, ih u hu_dep]
                · simp only [MLPoly.eval_const]
              rw [heval_eq]
              exact hne
          | orGate srcs =>
              simp only [hgate, ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hvalid
              have hne := hno_err baseIdx
              unfold gateLocalError at hne
              simp only [hgate] at hne
              push Not at hne
              have heval_eq :
                  (probOrPoly 2 ℓ (rs t baseIdx)
                    (fun u : Fin S =>
                      if u.val ∈ srcs then
                        MLPoly.var (scratchEquiv T r S (t, ⟨0, Nat.succ_pos r⟩, u))
                      else MLPoly.const 0)).eval v =
                  (probOrPoly 2 ℓ (rs t baseIdx)
                    (fun u : Fin S => if u.val ∈ srcs then MLPoly.var u else MLPoly.const 0)).eval
                      (fun u : Fin S => C.evalWire x u.val) := by
                unfold probOrPoly
                simp only [MLPoly.eval_sub, MLPoly.eval_const, MLPoly.eval_finProd, MLPoly.eval_pow,
                  MLPoly.eval_sum, MLPoly.eval_scale]
                refine congrArg (1 - ·) ?_
                refine Finset.prod_congr rfl fun s _ => congrArg (1 - ·) (congrArg (· ^ (2 - 1)) ?_)
                refine Finset.sum_congr rfl fun u _ => congrArg (_ * ·) ?_
                split_ifs with hu
                · simp only [MLPoly.eval_var, boolVecToInt]
                  have hu_lt : u.val < baseIdx.val := hvalid u.val hu
                  have hu_dep : gateDepthAt C.gates u.val ≤ d := by
                    have hlt' := gateDepthAt_pred_lt C.gates hbase_lt hu_lt srcs hu (Or.inr (Or.inl hgate))
                    omega
                  rw [hv0 u, ih u hu_dep]
                · simp only [MLPoly.eval_const]
              rw [heval_eq]
              exact hne
          | modGate srcs =>
              simp only [hgate, ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hvalid
              let countTrue : ℕ :=
                (srcs.filter (OracleCircuit.lookup
                  (acc0EvalGates m (List.ofFn x) (C.gates.take baseIdx.val) []))).length
              have htrue_mod : C.evalWire x baseIdx.val = decide (countTrue % m ≠ 0) := by
                unfold MultiACC0Circuit.evalWire
                rw [acc0EvalGates_get m (List.ofFn x) C.gates hbase_lt, hgate]
                rfl
              let ppf := primePowerFactors m
              let bj : Fin r → Bool := fun j =>
                let pe := ppf[j.val]'(j.isLt)
                decide (countTrue % (pe.1 ^ pe.2) ≠ 0)
              have hslotj : ∀ j : Fin r,
                  (MLPoly.var (scratchEquiv T r S (t, j.succ, baseIdx))).eval v ≡
                    (if bj j then 1 else 0) [ZMOD 2] := by
                intro j
                rw [MLPoly.eval_var]
                have hpp := hvj j baseIdx hbase_dep_eq srcs hgate
                dsimp only [boolVecToInt]
                rw [hpp]
                have hcard_eq :
                    (Finset.univ.filter (fun u : Fin srcs.length =>
                      (if h : srcs[u.val] < S then
                        prev.eval x (scratchEquiv T r S (t, ⟨0, Nat.succ_pos r⟩, ⟨srcs[u.val], h⟩))
                      else false) = true)).card = countTrue := by
                  dsimp only [countTrue]
                  rw [list_filter_length_eq_finset_card]
                  congr 1
                  ext u
                  simp only [mem_filter, mem_univ, true_and]
                  have hu_mem : srcs[u.val] ∈ srcs := List.getElem_mem u.isLt
                  have hu_lt : srcs[u.val] < baseIdx.val := hvalid srcs[u.val] hu_mem
                  have hu_S : srcs[u.val] < S := lt_trans hu_lt hbase_lt
                  have hu_dep : gateDepthAt C.gates srcs[u.val] ≤ d := by
                    have hlt' := gateDepthAt_pred_lt C.gates hbase_lt hu_lt srcs hu_mem
                      (Or.inr (Or.inr hgate))
                    omega
                  simp only [hu_S, ↓reduceDIte]
                  rw [ih ⟨srcs[u.val], hu_S⟩ hu_dep]
                  unfold MultiACC0Circuit.evalWire
                  rw [acc0EvalGates_take_lookup m (List.ofFn x) C.gates (Nat.le_of_lt hbase_lt) hu_lt]
                rw [hcard_eq]
              have hor := exactOrPoly_eval_modEq (M := 2)
                (fun j : Fin r => MLPoly.var (scratchEquiv T r S (t, j.succ, baseIdx)))
                bj v hslotj
              have hiff : (∃ j : Fin r, bj j = true) ↔ C.evalWire x baseIdx.val = true := by
                rw [htrue_mod, decide_eq_true_eq, mod_ne_zero_iff_exists_primePowerFactors hm]
                constructor
                · rintro ⟨j, hj⟩
                  simp only [bj, decide_eq_true_eq] at hj
                  exact ⟨ppf[j.val]'j.isLt, List.getElem_mem j.isLt, hj⟩
                · rintro ⟨pe, hpe, hne⟩
                  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hpe
                  exact ⟨⟨k, hk⟩, by simpa [bj, ppf] using hne⟩
              simpa only [hiff, Nat.cast_ofNat] using hor
        -- Apply flip and conclude `decide (val % 2 ≠ 0) = C.evalWire x i.val`.
        rw [heval_xor x]
        have hfinal :
            (if res.2 = true then (MLPoly.const 1).sub qBase else qBase).eval v ≡
              (if xor res.2 (C.evalWire x baseIdx.val) then 1 else 0) [ZMOD 2] := by
          cases hfl : res.2
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
            exact hbase_mod
          · simp only [↓reduceIte, MLPoly.eval_sub, MLPoly.eval_const, Bool.true_xor]
            have hsub := (Int.ModEq.refl 1).sub hbase_mod
            have hbit : (1 : ℤ) - (if C.evalWire x baseIdx.val = true then 1 else 0) =
                if (!(C.evalWire x baseIdx.val)) = true then 1 else 0 := by
              cases C.evalWire x baseIdx.val <;> rfl
            rwa [hbit] at hsub
        change decide (((if res.2 = true then (MLPoly.const 1).sub qBase else qBase).eval v) % 2 ≠ 0) = _
        rw [Int.ModEq] at hfinal
        cases hx : xor res.2 (C.evalWire x baseIdx.val)
        · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hfinal ⊢
          rw [hfinal]
          decide
        · simp only [hx, ↓reduceIte] at hfinal ⊢
          rw [hfinal]
          decide

/-! ### Direct Single-Prime Mod-`p` Compilation for Prime-Power Moduli `m = p ^ e` -/

/-- Direct bottom-up mod-`p` compilation of a `MultiACC0Circuit (p ^ e)` up through depth `d`
under coin assignment `ω`, staying modulo `p` across all layers so the degree grows strictly
exponentially as `D ^ d` (exponent linear in `d`!). -/
def compilePrimePowPolys {p e : ℕ} (C : MultiACC0Circuit (p ^ e)) (ℓ : ℕ)
    (ω : CircuitCoin p ℓ C.gates.length) : ℕ → Fin C.gates.length → MLPoly C.varCount
  | 0, i =>
      if gateDepthAt C.gates i.val = 0 then
        let res := resolveNeg C.gates i.val
        let basePoly : MLPoly C.varCount :=
          match C.gates[res.1]? with
          | some (.const true) => MLPoly.const 1
          | some (.const false) => MLPoly.const 0
          | some (.input idx) =>
              if h : idx < C.varCount then MLPoly.var ⟨idx, h⟩ else MLPoly.const 0
          | _ => MLPoly.const 0
        if res.2 then MLPoly.sub (MLPoly.const 1) basePoly else basePoly
      else MLPoly.const 0
  | d + 1, i =>
      let prev := compilePrimePowPolys C ℓ ω d
      let S := C.gates.length
      if gateDepthAt C.gates i.val < d + 1 then prev i
      else if gateDepthAt C.gates i.val = d + 1 then
        let res := resolveNeg C.gates i.val
        if hlt : res.1 < S then
          let baseIdx : Fin S := ⟨res.1, hlt⟩
          let q : MLPoly C.varCount :=
            match C.gates[baseIdx.val] with
            | .andGate srcs =>
                probAndPoly p ℓ (ω baseIdx)
                  (fun u : Fin S => if u.val ∈ srcs then prev u else MLPoly.const 1)
            | .orGate srcs =>
                probOrPoly p ℓ (ω baseIdx)
                  (fun u : Fin S => if u.val ∈ srcs then prev u else MLPoly.const 0)
            | .modGate srcs =>
                modPrimePowPoly p e
                  (fun u : Fin srcs.length =>
                    if h : srcs[u.val] < S then prev ⟨srcs[u.val], h⟩ else MLPoly.const 0)
            | _ => MLPoly.const 0
          if res.2 then MLPoly.sub (MLPoly.const 1) q else q
        else MLPoly.const 0
      else MLPoly.const 0

/-- Degree bound for `compilePrimePowPolys`: strictly `(max (p ^ e - 1) (ℓ * (p - 1))) ^ d`
(linear depth exponent `d`!). -/
theorem compilePrimePowPolys_hasDegAtMost {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (C : MultiACC0Circuit (p ^ e)) (ℓ : ℕ) (ω : CircuitCoin p ℓ C.gates.length) :
    ∀ (d : ℕ) (i : Fin C.gates.length),
      (compilePrimePowPolys C ℓ ω d i).HasDegAtMost
        ((max (p ^ e - 1) (ℓ * (p - 1))) ^ d) := by
  let B := max (p ^ e - 1) (ℓ * (p - 1))
  have hB1 : 1 ≤ B := by
    have h2 : 2 ≤ p ^ e := hp.two_le.trans (Nat.le_self_pow (by omega) p)
    exact (show 1 ≤ p ^ e - 1 by omega).trans (le_max_left _ _)
  intro d
  induction d with
  | zero =>
      intro i
      simp only [compilePrimePowPolys, pow_zero]
      have hbase : ∀ (g : Option ACC0GateOp),
          (match g with
          | some (.const true) => MLPoly.const 1
          | some (.const false) => MLPoly.const 0
          | some (.input idx) =>
              if h : idx < C.varCount then MLPoly.var ⟨idx, h⟩ else MLPoly.const 0
          | _ => MLPoly.const 0).HasDegAtMost 1 := by
        intro g
        rcases g with _ | g
        · exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le 1)
        · cases g with
          | const b => cases b <;> exact (MLPoly.hasDegAtMost_const _).mono (Nat.zero_le 1)
          | input idx =>
              by_cases h : idx < C.varCount
              · simp only [h, ↓reduceDIte]; exact MLPoly.hasDegAtMost_var ⟨idx, h⟩
              · simp only [h, ↓reduceDIte]; exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le 1)
          | neg _ | andGate _ | orGate _ | modGate _ =>
              exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le 1)
      by_cases h0 : gateDepthAt C.gates i.val = 0
      · simp only [h0, ↓reduceIte]
        by_cases hf : (resolveNeg C.gates i.val).2 = true
        · simp only [hf, ↓reduceIte]
          exact MLPoly.hasDegAtMost_sub ((MLPoly.hasDegAtMost_const 1).mono (Nat.zero_le 1)) (hbase _)
        · simp only [hf]
          exact hbase _
      · simp only [h0, ↓reduceIte]
        exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le 1)
  | succ d ih =>
      intro i
      simp only [compilePrimePowPolys]
      have hpow_le : B ^ d ≤ B ^ (d + 1) := Nat.pow_le_pow_right hB1 (Nat.le_succ d)
      have hmul_eq : B * B ^ d = B ^ (d + 1) := by rw [pow_succ, mul_comm]
      split_ifs
      · exact (ih i).mono hpow_le
      · refine MLPoly.hasDegAtMost_sub ((MLPoly.hasDegAtMost_const 1).mono (Nat.zero_le _)) ?_
        cases C.gates[(resolveNeg C.gates i.val).1] with
        | andGate srcs =>
            have h := probAndPoly_hasDegAtMost (p := p) (ℓ := ℓ) (d := B ^ d)
              (ω ⟨(resolveNeg C.gates i.val).1, by assumption⟩)
              (fun u => if u.val ∈ srcs then compilePrimePowPolys C ℓ ω d u else MLPoly.const 1)
              (fun u => by split_ifs; exact ih u; exact (MLPoly.hasDegAtMost_const 1).mono (Nat.zero_le _))
            refine h.mono ?_
            rw [← mul_assoc, ← hmul_eq]
            exact Nat.mul_le_mul_right _ (le_max_right _ _)
        | orGate srcs =>
            have h := probOrPoly_hasDegAtMost (p := p) (ℓ := ℓ) (d := B ^ d)
              (ω ⟨(resolveNeg C.gates i.val).1, by assumption⟩)
              (fun u => if u.val ∈ srcs then compilePrimePowPolys C ℓ ω d u else MLPoly.const 0)
              (fun u => by split_ifs; exact ih u; exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le _))
            refine h.mono ?_
            rw [← mul_assoc, ← hmul_eq]
            exact Nat.mul_le_mul_right _ (le_max_right _ _)
        | modGate srcs =>
            have h := modPrimePowPoly_hasDegAtMost (p := p) (e := e) (d := B ^ d) hp.one_le
              (fun u : Fin srcs.length =>
                if h : srcs[u.val] < C.gates.length then compilePrimePowPolys C ℓ ω d ⟨srcs[u.val], h⟩
                else MLPoly.const 0)
              (fun u => by split_ifs; exact ih _; exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le _))
            refine h.mono ?_
            rw [← hmul_eq]
            exact Nat.mul_le_mul_right _ (le_max_left _ _)
        | const _ | input _ | neg _ =>
            exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le _)
      · cases C.gates[(resolveNeg C.gates i.val).1] with
        | andGate srcs =>
            have h := probAndPoly_hasDegAtMost (p := p) (ℓ := ℓ) (d := B ^ d)
              (ω ⟨(resolveNeg C.gates i.val).1, by assumption⟩)
              (fun u => if u.val ∈ srcs then compilePrimePowPolys C ℓ ω d u else MLPoly.const 1)
              (fun u => by split_ifs; exact ih u; exact (MLPoly.hasDegAtMost_const 1).mono (Nat.zero_le _))
            refine h.mono ?_
            rw [← mul_assoc, ← hmul_eq]
            exact Nat.mul_le_mul_right _ (le_max_right _ _)
        | orGate srcs =>
            have h := probOrPoly_hasDegAtMost (p := p) (ℓ := ℓ) (d := B ^ d)
              (ω ⟨(resolveNeg C.gates i.val).1, by assumption⟩)
              (fun u => if u.val ∈ srcs then compilePrimePowPolys C ℓ ω d u else MLPoly.const 0)
              (fun u => by split_ifs; exact ih u; exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le _))
            refine h.mono ?_
            rw [← mul_assoc, ← hmul_eq]
            exact Nat.mul_le_mul_right _ (le_max_right _ _)
        | modGate srcs =>
            have h := modPrimePowPoly_hasDegAtMost (p := p) (e := e) (d := B ^ d) hp.one_le
              (fun u : Fin srcs.length =>
                if h : srcs[u.val] < C.gates.length then compilePrimePowPolys C ℓ ω d ⟨srcs[u.val], h⟩
                else MLPoly.const 0)
              (fun u => by split_ifs; exact ih _; exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le _))
            refine h.mono ?_
            rw [← hmul_eq]
            exact Nat.mul_le_mul_right _ (le_max_left _ _)
        | const _ | input _ | neg _ =>
            exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le _)
      · exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le _)
      · exact (MLPoly.hasDegAtMost_const 0).mono (Nat.zero_le _)

/-- Every `compilePrimePowPolys` polynomial ALWAYS evaluates to `0` or `1` modulo prime `p`
(even on bad coins!). -/
theorem compilePrimePowPolys_eval_mod_bit {p e : ℕ} [Fact p.Prime]
    (C : MultiACC0Circuit (p ^ e)) (ℓ : ℕ) (ω : CircuitCoin p ℓ C.gates.length)
    (x : Fin C.varCount → Bool) :
    ∀ (d : ℕ) (i : Fin C.gates.length),
      ((compilePrimePowPolys C ℓ ω d i).eval x ≡ 0 [ZMOD (p : ℤ)]) ∨
      ((compilePrimePowPolys C ℓ ω d i).eval x ≡ 1 [ZMOD (p : ℤ)]) := by
  have hflip_bit : ∀ (q : MLPoly C.varCount),
      (q.eval x ≡ 0 [ZMOD (p : ℤ)] ∨ q.eval x ≡ 1 [ZMOD (p : ℤ)]) →
      ((MLPoly.sub (MLPoly.const 1) q).eval x ≡ 0 [ZMOD (p : ℤ)] ∨
       (MLPoly.sub (MLPoly.const 1) q).eval x ≡ 1 [ZMOD (p : ℤ)]) := by
    intro q hq
    rw [MLPoly.eval_sub, MLPoly.eval_const]
    rcases hq with h0 | h1
    · right; simpa using (Int.ModEq.refl 1).sub h0
    · left; simpa using (Int.ModEq.refl 1).sub h1
  intro d
  induction d with
  | zero =>
      intro i
      simp only [compilePrimePowPolys]
      have hbase : ∀ (g : Option ACC0GateOp),
          ((match g with
          | some (.const true) => MLPoly.const 1
          | some (.const false) => MLPoly.const 0
          | some (.input idx) =>
              if h : idx < C.varCount then MLPoly.var ⟨idx, h⟩ else MLPoly.const 0
          | _ => MLPoly.const 0).eval x ≡ 0 [ZMOD (p : ℤ)]) ∨
          ((match g with
          | some (.const true) => MLPoly.const 1
          | some (.const false) => MLPoly.const 0
          | some (.input idx) =>
              if h : idx < C.varCount then MLPoly.var ⟨idx, h⟩ else MLPoly.const 0
          | _ => MLPoly.const 0).eval x ≡ 1 [ZMOD (p : ℤ)]) := by
        intro g
        rcases g with _ | g
        · left; simp [Int.ModEq.refl]
        · cases g with
          | const b => cases b; left; simp [Int.ModEq.refl]; right; simp [Int.ModEq.refl]
          | input idx =>
              by_cases h : idx < C.varCount
              · simp only [h, ↓reduceDIte, MLPoly.eval_var]
                dsimp only [boolVecToInt]
                cases x ⟨idx, h⟩
                · left; simp [Int.ModEq.refl]
                · right; simp [Int.ModEq.refl]
              · simp only [h, ↓reduceDIte]
                left; simp [Int.ModEq.refl]
          | neg _ | andGate _ | orGate _ | modGate _ => left; simp [Int.ModEq.refl]
      split_ifs
      · exact hflip_bit _ (hbase _)
      · exact hbase _
      · left; simp [Int.ModEq.refl]
  | succ d ih =>
      intro i
      simp only [compilePrimePowPolys]
      have hq : ∀ (idx : Fin C.gates.length),
          ((match C.gates[idx.val] with
          | .andGate srcs => probAndPoly p ℓ (ω idx)
              (fun u => if u.val ∈ srcs then compilePrimePowPolys C ℓ ω d u else MLPoly.const 1)
          | .orGate srcs => probOrPoly p ℓ (ω idx)
              (fun u => if u.val ∈ srcs then compilePrimePowPolys C ℓ ω d u else MLPoly.const 0)
          | .modGate srcs => modPrimePowPoly p e
              (fun u : Fin srcs.length =>
                if h : srcs[u.val] < C.gates.length then compilePrimePowPolys C ℓ ω d ⟨srcs[u.val], h⟩
                else MLPoly.const 0)
          | _ => MLPoly.const 0).eval x ≡ 0 [ZMOD (p : ℤ)]) ∨
          ((match C.gates[idx.val] with
          | .andGate srcs => probAndPoly p ℓ (ω idx)
              (fun u => if u.val ∈ srcs then compilePrimePowPolys C ℓ ω d u else MLPoly.const 1)
          | .orGate srcs => probOrPoly p ℓ (ω idx)
              (fun u => if u.val ∈ srcs then compilePrimePowPolys C ℓ ω d u else MLPoly.const 0)
          | .modGate srcs => modPrimePowPoly p e
              (fun u : Fin srcs.length =>
                if h : srcs[u.val] < C.gates.length then compilePrimePowPolys C ℓ ω d ⟨srcs[u.val], h⟩
                else MLPoly.const 0)
          | _ => MLPoly.const 0).eval x ≡ 1 [ZMOD (p : ℤ)]) := by
        intro idx
        cases C.gates[idx.val] with
        | andGate srcs =>
            exact hflip_bit _ (probOrPoly_eval_mod_bit _ _ x)
        | orGate srcs =>
            exact probOrPoly_eval_mod_bit _ _ x
        | modGate srcs =>
            let Ps : Fin srcs.length → MLPoly C.varCount := fun u =>
              if h : srcs[u.val] < C.gates.length then compilePrimePowPolys C ℓ ω d ⟨srcs[u.val], h⟩
              else MLPoly.const 0
            let b : Fin srcs.length → Bool := fun u =>
              decide ((Ps u).eval x % (p : ℤ) ≠ 0)
            have hPs : ∀ u, (Ps u).eval x ≡ (if b u then 1 else 0) [ZMOD (p : ℤ)] := by
              intro u
              have hbit : (Ps u).eval x ≡ 0 [ZMOD (p : ℤ)] ∨ (Ps u).eval x ≡ 1 [ZMOD (p : ℤ)] := by
                dsimp only [Ps]
                split_ifs
                · exact ih _
                · left; simp [Int.ModEq.refl]
              rcases hbit with h0 | h1
              · have hm : (Ps u).eval x % (p : ℤ) = 0 := by rw [Int.ModEq] at h0; simpa using h0
                have hbf : b u = false := by simp only [b, hm, ne_eq, not_true_eq_false, decide_false]
                simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                exact h0
              · have hp1 : (1 : ℤ) % (p : ℤ) = 1 :=
                  Int.emod_eq_of_lt (by norm_num) (Nat.cast_lt.mpr (Fact.out : p.Prime).one_lt)
                have hm : (Ps u).eval x % (p : ℤ) = 1 := by rw [Int.ModEq] at h1; rwa [hp1] at h1
                have hbt : b u = true := by simp only [b, hm, ne_eq, one_ne_zero, not_false_eq_true, decide_true]
                simp only [hbt, ↓reduceIte]
                exact h1
            have hmp := modPrimePowPoly_eval_modEq (p := p) (e := e) Ps b x hPs
            split_ifs at hmp
            · exact Or.inr hmp
            · exact Or.inl hmp
        | const _ | input _ | neg _ => left; simp [Int.ModEq.refl]
      by_cases h1 : gateDepthAt C.gates i.val < d + 1
      · simp only [h1, ↓reduceIte]; exact ih i
      · simp only [h1, ↓reduceIte]
        by_cases h2 : gateDepthAt C.gates i.val = d + 1
        · simp only [h2, ↓reduceIte]
          by_cases h3 : (resolveNeg C.gates i.val).1 < C.gates.length
          · simp only [h3, ↓reduceDIte]
            cases h4 : (resolveNeg C.gates i.val).2
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact hq ⟨(resolveNeg C.gates i.val).1, h3⟩
            · simp only [↓reduceIte]; exact hflip_bit _ (hq ⟨(resolveNeg C.gates i.val).1, h3⟩)
          · simp only [h3, ↓reduceDIte]; left; simp [Int.ModEq.refl]
        · simp only [h2, ↓reduceIte]; left; simp [Int.ModEq.refl]

/-- Soundness of `compilePrimePowPolys`: whenever `ω ∉ circuitBadCoins C p ℓ x`, every gate `i`
of depth `≤ d` satisfies `(compilePrimePowPolys C ℓ ω d i).eval x ≡ bit(C.evalWire x i.val) [ZMOD p]`. -/
theorem compilePrimePowPolys_eval_good {p e : ℕ} [Fact p.Prime]
    (C : MultiACC0Circuit (p ^ e)) (hwf : C.WellFormed) (ℓ : ℕ)
    (ω : CircuitCoin p ℓ C.gates.length) (x : Fin C.varCount → Bool)
    (hgood : ω ∉ circuitBadCoins C p ℓ x) :
    ∀ (d : ℕ) (i : Fin C.gates.length), gateDepthAt C.gates i.val ≤ d →
      (compilePrimePowPolys C ℓ ω d i).eval x ≡
        (if C.evalWire x i.val then 1 else 0) [ZMOD (p : ℤ)] := by
  classical
  have hno_err : ∀ i : Fin C.gates.length, ¬ gateLocalError C p ℓ i ω x := by
    intro i hi
    exact hgood ((mem_circuitBadCoins_iff C p ℓ x ω).mpr ⟨i, hi⟩)
  intro d
  induction d with
  | zero =>
      intro i hdep
      have h0 : gateDepthAt C.gates i.val = 0 := Nat.eq_zero_of_le_zero hdep
      simp only [compilePrimePowPolys, h0, ↓reduceIte]
      obtain ⟨hbase_le, hnot_neg, hbase_dep, heval_xor⟩ := resolveNeg_spec C hwf i.val i.isLt
      set res := resolveNeg C.gates i.val
      have hbase_lt : res.1 < C.gates.length := lt_of_le_of_lt hbase_le i.isLt
      have hbase_dep0 : gateDepthAt C.gates res.1 = 0 := hbase_dep.trans h0
      have hval_base :
          (match C.gates[res.1]? with
          | some (.const true) => MLPoly.const 1
          | some (.const false) => MLPoly.const 0
          | some (.input idx) =>
              if h : idx < C.varCount then MLPoly.var ⟨idx, h⟩ else MLPoly.const 0
          | _ => MLPoly.const 0).eval x = if C.evalWire x res.1 then 1 else 0 := by
        rw [List.getElem?_eq_getElem hbase_lt]
        have hvalid := hwf.2 ⟨res.1, hbase_lt⟩
        cases hgate : C.gates[res.1] with
        | const b =>
            have hw : C.evalWire x res.1 = b := by
              unfold MultiACC0Circuit.evalWire
              rw [acc0EvalGates_get (p ^ e) (List.ofFn x) C.gates hbase_lt, hgate]; rfl
            rw [hw]; cases b <;> simp
        | input idx =>
            simp only [hgate, ACC0GateOp.valid, decide_eq_true_eq] at hvalid
            have hw : C.evalWire x res.1 = x ⟨idx, hvalid⟩ := by
              unfold MultiACC0Circuit.evalWire
              rw [acc0EvalGates_get (p ^ e) (List.ofFn x) C.gates hbase_lt, hgate]
              simp [ACC0GateOp.eval, OracleCircuit.lookup, hvalid]
            rw [hw]
            simp only [hvalid, ↓reduceDIte, MLPoly.eval_var]
            rfl
        | neg s => exact absurd (by rw [List.getElem?_eq_getElem hbase_lt, hgate]) (hnot_neg s)
        | andGate _ | orGate _ | modGate _ =>
            exfalso; rw [gateDepthAt_eq C.gates hbase_lt, hgate] at hbase_dep0
            simp [acc0GateDepth] at hbase_dep0
      rw [heval_xor x]
      cases hfl : res.2 <;> cases hb : C.evalWire x res.1 <;>
        simp [hb, hval_base, Int.ModEq.refl]
  | succ d ih =>
      intro i hdep
      simp only [compilePrimePowPolys]
      by_cases hlt : gateDepthAt C.gates i.val < d + 1
      · simp only [hlt, ↓reduceIte]
        exact ih i (by omega)
      · have heq : gateDepthAt C.gates i.val = d + 1 := by omega
        simp only [hlt, ↓reduceIte]
        simp only [heq, ↓reduceIte]
        obtain ⟨hbase_le, hnot_neg, hbase_dep, heval_xor⟩ := resolveNeg_spec C hwf i.val i.isLt
        set res := resolveNeg C.gates i.val
        have hbase_lt : res.1 < C.gates.length := lt_of_le_of_lt hbase_le i.isLt
        have hbase_dep_eq : gateDepthAt C.gates res.1 = d + 1 := hbase_dep.trans heq
        simp only [hbase_lt, ↓reduceDIte]
        let baseIdx : Fin C.gates.length := ⟨res.1, hbase_lt⟩
        have hvalid := hwf.2 baseIdx
        have hbase_mod :
            (match C.gates[baseIdx.val] with
            | .andGate srcs => probAndPoly p ℓ (ω baseIdx)
                (fun u => if u.val ∈ srcs then compilePrimePowPolys C ℓ ω d u else MLPoly.const 1)
            | .orGate srcs => probOrPoly p ℓ (ω baseIdx)
                (fun u => if u.val ∈ srcs then compilePrimePowPolys C ℓ ω d u else MLPoly.const 0)
            | .modGate srcs => modPrimePowPoly p e
                (fun u : Fin srcs.length =>
                  if h : srcs[u.val] < C.gates.length then compilePrimePowPolys C ℓ ω d ⟨srcs[u.val], h⟩
                  else MLPoly.const 0)
            | _ => MLPoly.const 0).eval x ≡
              (if C.evalWire x baseIdx.val then 1 else 0) [ZMOD (p : ℤ)] := by
          cases hgate : C.gates[baseIdx.val] with
          | const _ | input _ =>
              exfalso; rw [gateDepthAt_eq C.gates hbase_lt, hgate] at hbase_dep_eq
              simp [acc0GateDepth] at hbase_dep_eq
          | neg s => exact absurd (by rw [List.getElem?_eq_getElem hbase_lt, hgate]) (hnot_neg s)
          | andGate srcs =>
              simp only [hgate, ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hvalid
              have hne := hno_err baseIdx
              unfold gateLocalError at hne
              simp only [hgate] at hne
              push Not at hne
              have hcong :
                  (probAndPoly p ℓ (ω baseIdx)
                    (fun u => if u.val ∈ srcs then compilePrimePowPolys C ℓ ω d u else MLPoly.const 1)).eval x ≡
                  (probAndPoly p ℓ (ω baseIdx)
                    (fun u => if u.val ∈ srcs then MLPoly.var u else MLPoly.const 1)).eval
                      (fun u => C.evalWire x u.val) [ZMOD (p : ℤ)] := by
                unfold probAndPoly probOrPoly
                simp only [MLPoly.eval_sub, MLPoly.eval_const, MLPoly.eval_finProd, MLPoly.eval_pow,
                  MLPoly.eval_sum, MLPoly.eval_scale]
                refine (Int.ModEq.refl 1).sub ((Int.ModEq.refl 1).sub ?_)
                refine intModEq_prod Finset.univ (p : ℤ) _ _ fun t _ => ?_
                refine (Int.ModEq.refl 1).sub ?_
                refine Int.ModEq.pow (p - 1) ?_
                refine intModEq_sum Finset.univ (p : ℤ) _ _ fun u _ => ?_
                refine Int.ModEq.mul_left _ ((Int.ModEq.refl 1).sub ?_)
                split_ifs with hu
                · have hu_lt : u.val < baseIdx.val := hvalid u.val hu
                  have hu_dep : gateDepthAt C.gates u.val ≤ d := by
                    have := gateDepthAt_pred_lt C.gates hbase_lt hu_lt srcs hu (Or.inl hgate)
                    omega
                  simpa [MLPoly.eval_var, boolVecToInt] using ih u hu_dep
                · simp [Int.ModEq.refl]
              exact hcong.trans hne
          | orGate srcs =>
              simp only [hgate, ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hvalid
              have hne := hno_err baseIdx
              unfold gateLocalError at hne
              simp only [hgate] at hne
              push Not at hne
              have hcong :
                  (probOrPoly p ℓ (ω baseIdx)
                    (fun u => if u.val ∈ srcs then compilePrimePowPolys C ℓ ω d u else MLPoly.const 0)).eval x ≡
                  (probOrPoly p ℓ (ω baseIdx)
                    (fun u => if u.val ∈ srcs then MLPoly.var u else MLPoly.const 0)).eval
                      (fun u => C.evalWire x u.val) [ZMOD (p : ℤ)] := by
                unfold probOrPoly
                simp only [MLPoly.eval_sub, MLPoly.eval_const, MLPoly.eval_finProd, MLPoly.eval_pow,
                  MLPoly.eval_sum, MLPoly.eval_scale]
                refine (Int.ModEq.refl 1).sub ?_
                refine intModEq_prod Finset.univ (p : ℤ) _ _ fun t _ => ?_
                refine (Int.ModEq.refl 1).sub ?_
                refine Int.ModEq.pow (p - 1) ?_
                refine intModEq_sum Finset.univ (p : ℤ) _ _ fun u _ => ?_
                refine Int.ModEq.mul_left _ ?_
                split_ifs with hu
                · have hu_lt : u.val < baseIdx.val := hvalid u.val hu
                  have hu_dep : gateDepthAt C.gates u.val ≤ d := by
                    have := gateDepthAt_pred_lt C.gates hbase_lt hu_lt srcs hu (Or.inr (Or.inl hgate))
                    omega
                  simpa [MLPoly.eval_var, boolVecToInt] using ih u hu_dep
                · simp [Int.ModEq.refl]
              exact hcong.trans hne
          | modGate srcs =>
              simp only [hgate, ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hvalid
              let Ps : Fin srcs.length → MLPoly C.varCount := fun u =>
                if h : srcs[u.val] < C.gates.length then compilePrimePowPolys C ℓ ω d ⟨srcs[u.val], h⟩
                else MLPoly.const 0
              let b : Fin srcs.length → Bool := fun u =>
                OracleCircuit.lookup (acc0EvalGates (p ^ e) (List.ofFn x) (C.gates.take baseIdx.val) [])
                  srcs[u.val]
              have hPs : ∀ u, (Ps u).eval x ≡ (if b u then 1 else 0) [ZMOD (p : ℤ)] := by
                intro u
                have hu_mem : srcs[u.val] ∈ srcs := List.getElem_mem u.isLt
                have hu_lt : srcs[u.val] < baseIdx.val := hvalid srcs[u.val] hu_mem
                have hu_S : srcs[u.val] < C.gates.length := lt_trans hu_lt hbase_lt
                have hu_dep : gateDepthAt C.gates srcs[u.val] ≤ d := by
                  have := gateDepthAt_pred_lt C.gates hbase_lt hu_lt srcs hu_mem (Or.inr (Or.inr hgate))
                  omega
                dsimp only [Ps, b]
                simp only [hu_S, ↓reduceDIte]
                have hlk := acc0EvalGates_take_lookup (p ^ e) (List.ofFn x) C.gates
                  (Nat.le_of_lt hbase_lt) hu_lt
                have hif :
                    (if OracleCircuit.lookup
                        (acc0EvalGates (p ^ e) (List.ofFn x) (C.gates.take baseIdx.val) [])
                        srcs[u.val] = true
                      then (1 : ℤ) else 0) =
                    (if C.evalWire x srcs[u.val] = true then 1 else 0) := by
                  rw [hlk]; rfl
                rw [hif]
                exact ih ⟨srcs[u.val], hu_S⟩ hu_dep
              have hmp := modPrimePowPoly_eval_modEq (p := p) (e := e) Ps b x hPs
              have hcnt :
                  (Finset.univ.filter (fun u : Fin srcs.length => b u = true)).card =
                  (srcs.filter (OracleCircuit.lookup
                    (acc0EvalGates (p ^ e) (List.ofFn x) (C.gates.take baseIdx.val) []))).length := by
                dsimp only [b]
                exact (list_filter_length_eq_finset_card srcs _).symm
              rw [hcnt] at hmp
              have hwire : C.evalWire x baseIdx.val =
                  decide ((srcs.filter (OracleCircuit.lookup
                    (acc0EvalGates (p ^ e) (List.ofFn x) (C.gates.take baseIdx.val) []))).length % p ^ e ≠ 0) := by
                unfold MultiACC0Circuit.evalWire
                rw [acc0EvalGates_get (p ^ e) (List.ofFn x) C.gates hbase_lt, hgate]; rfl
              rw [hwire]
              simpa only [decide_eq_true_eq] using hmp
        rw [heval_xor x]
        change (if res.2 = true then (MLPoly.const 1).sub _ else _).eval x ≡ _ [ZMOD (p : ℤ)]
        cases hfl : res.2
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
          exact hbase_mod
        · simp only [↓reduceIte, MLPoly.eval_sub, MLPoly.eval_const, Bool.true_xor]
          have hsub := (Int.ModEq.refl 1).sub hbase_mod
          have hbit : (1 : ℤ) - (if C.evalWire x baseIdx.val = true then 1 else 0) =
              if (!(C.evalWire x baseIdx.val)) = true then 1 else 0 := by
            cases C.evalWire x baseIdx.val <;> rfl
          rwa [hbit] at hsub

/-! ## Section 5: End-to-End Derandomized `SYM ∘ ACC⁰[m] ⊆ SymOverPoly` Theorems -/

/-- Helper: `coeffSumNat` of a finite sum of single-variable polynomials `MLPoly.var (f i)` is at
most the cardinality of the index finset. -/
private theorem coeffSumNat_sum_var_le {ι : Type*} {W : ℕ} (s : Finset ι) (f : ι → Fin W) :
    (MLPoly.sum s (fun i => MLPoly.var (f i))).coeffSumNat ≤ s.card := by
  classical
  unfold MLPoly.coeffSumNat MLPoly.sum
  have hpoint : ∀ A : Finset (Fin W),
      (∑ i ∈ s, MLPoly.var (f i) A).toNat ≤ ∑ i ∈ s, (MLPoly.var (f i) A).toNat := by
    intro A
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hadd : (MLPoly.var (f a) A + ∑ x ∈ s, MLPoly.var (f x) A).toNat ≤
            (MLPoly.var (f a) A).toNat + (∑ x ∈ s, MLPoly.var (f x) A).toNat := by
          omega
        exact hadd.trans (Nat.add_le_add_left ih _)
  calc
    ∑ A : Finset (Fin W), (∑ i ∈ s, MLPoly.var (f i) A).toNat
        ≤ ∑ A : Finset (Fin W), ∑ i ∈ s, (MLPoly.var (f i) A).toNat :=
          Finset.sum_le_sum fun A _ => hpoint A
    _ = ∑ i ∈ s, ∑ A : Finset (Fin W), (MLPoly.var (f i) A).toNat := Finset.sum_comm
    _ = ∑ _i ∈ s, 1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : ∀ A : Finset (Fin W),
              (MLPoly.var (f i) A).toNat = if A = {f i} then 1 else 0 := by
            intro A; unfold MLPoly.var; split_ifs <;> rfl
          simp_rw [h1]
          simp
    _ = s.card := by simp

/-- Helper: choosing `ℓ = Nat.log p (4 * T * (S + 1)) + 1` ensures the Adleman error hypothesis
`4 * T * (circuitBadCoins C p ℓ x).card ≤ Fintype.card (CircuitCoin p ℓ S)` for every input `x`. -/
private theorem circuitBadCoins_adleman_bound {m p : ℕ} [Fact p.Prime]
    (C : MultiACC0Circuit m) (hwf : C.WellFormed) (T : ℕ) (x : Fin C.varCount → Bool) :
    let ℓ := Nat.log p (4 * T * (C.gates.length + 1)) + 1
    4 * T * (circuitBadCoins C p ℓ x).card ≤ Fintype.card (CircuitCoin p ℓ C.gates.length) := by
  have hp : p.Prime := Fact.out
  let S := C.gates.length
  let ℓ := Nat.log p (4 * T * (S + 1)) + 1
  have hpow : 4 * T * (S + 1) < p ^ ℓ := Nat.lt_pow_succ_log_self hp.one_lt _
  have h4TS : 4 * T * S ≤ p ^ ℓ := by
    have hle : 4 * T * S ≤ 4 * T * (S + 1) := Nat.mul_le_mul_left (4 * T) (Nat.le_succ S)
    exact hle.trans (Nat.le_of_lt hpow)
  by_cases hS0 : S = 0
  · have hb := circuitBadCoins_card_bound C hwf p ℓ x
    have h0 : p ^ ℓ * (circuitBadCoins C p ℓ x).card = 0 := by
      have : p ^ ℓ * (circuitBadCoins C p ℓ x).card ≤ 0 := by simpa [S, hS0] using hb
      omega
    have hpos : 0 < p ^ ℓ := pow_pos hp.pos ℓ
    have hcard0 : (circuitBadCoins C p ℓ x).card = 0 := by
      rcases Nat.mul_eq_zero.mp h0 with h1 | h2
      · omega
      · exact h2
    simp [ℓ, S, hcard0]
  · have h1 : S * (4 * T * (circuitBadCoins C p ℓ x).card) ≤
        S * Fintype.card (CircuitCoin p ℓ S) := by
      calc
        S * (4 * T * (circuitBadCoins C p ℓ x).card)
            = (4 * T * S) * (circuitBadCoins C p ℓ x).card := by ring
        _ ≤ p ^ ℓ * (circuitBadCoins C p ℓ x).card := Nat.mul_le_mul_right _ h4TS
        _ ≤ S * Fintype.card (CircuitCoin p ℓ S) := circuitBadCoins_card_bound C hwf p ℓ x
    exact Nat.le_of_mul_le_mul_left h1 (Nat.pos_of_ne_zero hS0)

/-- **Beigel–Tarui Composite-Modulus `SYM ∘ ACC⁰[m] ⊆ SymOverPoly` Compilation
(`multiACC0_to_symOverPoly`):**
For every composite or prime modulus `m ≥ 2`, every well-formed multi-output `MultiACC0Circuit m`
`C` (with `n = C.varCount` inputs, `S = C.gates.length` gates, `S₀ = C.outCount` outputs, and depth
`d = C.depth`), and every symmetric top gate `G : ℕ → Bool`, there exists ONE deterministic
`P : SymOverPoly C.varCount` such that:
1. For every `x : Fin n → Bool`,
   `P.eval x = G (Finset.univ.filter (fun j : Fin S₀ => C.evalOut x j = true)).card`;
2. Letting `M₀ = (S₀ + 1) * (n + 1)`, `T = 3 * M₀`, `ℓ = Nat.log 2 (4 * T * (S + 1)) + 1`,
   `r = (primePowerFactors m).length`, `L = 1 + (r + 1) * d`,
   `W_max = max n (T * ((r + 1) * S))`, `δ_max = max (max ℓ m) 1`, `B₀ = max (T * S₀) 1`, and
   `U = max (max 1 (Nat.log 2 B₀ + 1)) (8 * m * δ_max * (Nat.log 2 (W_max + 1) + 2))`,
   both the multilinear degree `P.deg` and `Nat.log 2 P.weightBound + 1` are at most
   `U ^ (2 ^ (L + 1) - 1)` (polylogarithmic in `S + S₀ + n` for every fixed `(d, m)`!). -/
theorem multiACC0_to_symOverPoly {m : ℕ} (hm : 2 ≤ m) (C : MultiACC0Circuit m)
    (hwf : C.WellFormed) (G : ℕ → Bool) :
    let n := C.varCount
    let S := C.gates.length
    let S₀ := C.outCount
    let d := C.depth
    let M₀ := (S₀ + 1) * (n + 1)
    let T := 3 * M₀
    let ℓ := Nat.log 2 (4 * T * (S + 1)) + 1
    let r := (primePowerFactors m).length
    let L := 1 + (r + 1) * d
    let W_max := max n (T * ((r + 1) * S))
    let δ_max := max (max ℓ m) 1
    let B₀ := max (T * S₀) 1
    let U := max (max 1 (Nat.log 2 B₀ + 1)) (8 * m * δ_max * (Nat.log 2 (W_max + 1) + 2))
    ∃ P : SymOverPoly n,
      P.deg ≤ U ^ (2 ^ (L + 1) - 1) ∧
      Nat.log 2 P.weightBound + 1 ≤ U ^ (2 ^ (L + 1) - 1) ∧
      ∀ x : Fin n → Bool,
        P.eval x = G (Finset.univ.filter (fun j : Fin S₀ => C.evalOut x j = true)).card := by
  classical
  dsimp only
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero 2 := ⟨by decide⟩
  let n := C.varCount
  let S := C.gates.length
  let S₀ := C.outCount
  let d := C.depth
  let M₀ := (S₀ + 1) * (n + 1)
  let T := 3 * M₀
  let ℓ := Nat.log 2 (4 * T * (S + 1)) + 1
  let r := (primePowerFactors m).length
  let L := 1 + (r + 1) * d
  let W := T * ((r + 1) * S)
  let W_max := max n W
  let δ_max := max (max ℓ m) 1
  let B₀ := max (T * S₀) 1
  let U := max (max 1 (Nat.log 2 B₀ + 1)) (8 * m * δ_max * (Nat.log 2 (W_max + 1) + 2))
  have : Nonempty (CircuitCoin 2 ℓ S) := ⟨fun _ _ _ => 0⟩
  have hBad : ∀ x : Fin n → Bool,
      4 * T * (circuitBadCoins C 2 ℓ x).card ≤ Fintype.card (CircuitCoin 2 ℓ S) :=
    fun x => circuitBadCoins_adleman_bound (p := 2) C hwf T x
  obtain ⟨rs, hrs⟩ := adleman_multi_trial_derandomize n S₀ (fun x => circuitBadCoins C 2 ℓ x) hBad
  let chain := compileTrialsToChain hm C hwf T ℓ rs d
  let outWire : Fin T × Fin S₀ → Fin W := fun tj =>
    scratchEquiv T r S (tj.1, ⟨0, Nat.succ_pos r⟩, ⟨C.outputs tj.2, hwf.1 tj.2⟩)
  let F₀ : MLPoly W := MLPoly.sum Finset.univ (fun tj : Fin T × Fin S₀ => MLPoly.var (outWire tj))
  have hF₀_deg : F₀.HasDegAtMost 1 :=
    MLPoly.hasDegAtMost_sum Finset.univ _ fun tj _ => MLPoly.hasDegAtMost_var (outWire tj)
  have hF₀_nonneg : ∀ A : Finset (Fin W), 0 ≤ F₀ A := by
    intro A
    unfold F₀ MLPoly.sum
    refine Finset.sum_nonneg fun tj _ => ?_
    dsimp only [MLPoly.var]
    split_ifs <;> norm_num
  have hF₀_sum : F₀.coeffSumNat ≤ B₀ := by
    have h1 := coeffSumNat_sum_var_le (Finset.univ : Finset (Fin T × Fin S₀)) outWire
    have hcard : (Finset.univ : Finset (Fin T × Fin S₀)).card = T * S₀ := by
      simp [Fintype.card_prod, Fintype.card_fin]
    exact (hcard ▸ h1).trans (le_max_left _ _)
  let top : SymOverPoly W :=
    { symGate := fun Y => G ((Y + M₀) / T)
      poly := F₀
      deg := 1
      weightBound := B₀
      poly_deg := hF₀_deg
      poly_nonneg := hF₀_nonneg
      coeff_sum_le := hF₀_sum }
  let P := collapseModLayerChain chain top
  have hdepth : chain.depth = L := compileTrialsToChain_depth hm C hwf T ℓ rs d
  have hbound : chain.Bounded W_max m δ_max := compileTrialsToChain_bounded hm C hwf T ℓ rs d
  obtain ⟨hP_deg, hP_wb⟩ := collapseModLayerChain_bounds chain top hbound
  rw [hdepth] at hP_deg hP_wb
  obtain ⟨hcf_deg, hcf_wb⟩ := btRecState_closed_form (W := W_max) (m := m) (δ := δ_max) (L := L)
    (t := 1) (B := B₀) hm (le_max_right _ _) le_rfl (le_max_right _ _)
  refine ⟨P, hP_deg.trans hcf_deg, ?_, ?_⟩
  · exact (Nat.add_le_add_right (Nat.log_mono_right hP_wb) 1).trans hcf_wb
  · intro x
    change (collapseModLayerChain chain top).eval x = _
    rw [collapseModLayerChain_eval]
    unfold SymOverPoly.eval
    dsimp only [top]
    let Z : Fin T → ℕ := fun t =>
      (Finset.univ.filter (fun j : Fin S₀ => chain.eval x (outWire (t, j)) = true)).card
    have hF₀_eval : (F₀.eval (chain.eval x)).toNat = ∑ t : Fin T, Z t := by
      have hev : F₀.eval (chain.eval x) = ((∑ t : Fin T, Z t : ℕ) : ℤ) := by
        unfold F₀
        rw [MLPoly.eval_sum, Fintype.sum_prod_type]
        push_cast
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [Z]
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [MLPoly.eval_var]
        dsimp only [boolVecToInt]
      rw [hev, Int.toNat_natCast]
    rw [hF₀_eval]
    let v : ℕ := (Finset.univ.filter (fun j : Fin S₀ => C.evalOut x j = true)).card
    have hv : v ≤ S₀ := by
      calc v ≤ (Finset.univ : Finset (Fin S₀)).card := Finset.card_filter_le _ _
        _ = S₀ := by simp
    have hZ : ∀ t : Fin T, Z t ≤ S₀ := fun t => by
      calc Z t ≤ (Finset.univ : Finset (Fin S₀)).card := Finset.card_filter_le _ _
        _ = S₀ := by simp
    have herr : (Finset.univ.filter (fun t : Fin T => Z t ≠ v)).card < n + 1 := by
      have hsub : Finset.univ.filter (fun t : Fin T => Z t ≠ v) ⊆
          Finset.univ.filter (fun t : Fin T => rs t ∈ circuitBadCoins C 2 ℓ x) := by
        intro t ht
        rw [Finset.mem_filter] at ht ⊢
        refine ⟨Finset.mem_univ t, ?_⟩
        by_contra hgood
        apply ht.2
        dsimp only [Z, v]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hdep_j : gateDepthAt C.gates (C.outputs j) ≤ d :=
          gateDepthAt_le_depth C.gates (hwf.1 j)
        have hgood_eval := compileTrialsToChain_eval_good hm C hwf T ℓ rs x t hgood d
          ⟨C.outputs j, hwf.1 j⟩ hdep_j
        rw [hgood_eval]
        exact Iff.rfl
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (hrs x)
    rw [sym_sum_exact_recovery n S₀ v hv Z hZ herr]

/-- **Sharp Prime-Power Beigel–Tarui Compilation (`multiACC0_primePow_to_symOverPoly`):**
For a prime-power modulus `m = p ^ e` (`p` prime, `1 ≤ e`), every well-formed
`MultiACC0Circuit (p ^ e)` `C` (depth `d`, `S` gates, `S₀` outputs, `n` inputs) and symmetric top
gate `G : ℕ → Bool` compile to ONE deterministic `P : SymOverPoly C.varCount` computing
`G (countTrue (C.evalOut x))` identically on all `x : Fin n → Bool` with:
1. **Strictly linear-in-`d` degree exponent**:
   `P.deg = (2 * k - 1) * (max (p ^ e - 1) (ℓ * (p - 1))) ^ d`;
2. **Polynomial per-monomial weight bound**:
   every monomial coefficient `P.poly A` satisfies `0 ≤ P.poly A < p ^ k` where
   `p ^ k ≤ p * max (T * S₀) 1` (and `P.weightBound = (n + 1) ^ P.deg * p ^ k`),
where `M₀ = (S₀ + 1) * (n + 1)`, `T = 3 * M₀`, `ℓ = Nat.log p (4 * T * (S + 1)) + 1`, and
`k = ampExp p (T * S₀)`. -/
theorem multiACC0_primePow_to_symOverPoly {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (C : MultiACC0Circuit (p ^ e)) (hwf : C.WellFormed) (G : ℕ → Bool) :
    let n := C.varCount
    let S := C.gates.length
    let S₀ := C.outCount
    let d := C.depth
    let M₀ := (S₀ + 1) * (n + 1)
    let T := 3 * M₀
    let ℓ := Nat.log p (4 * T * (S + 1)) + 1
    let k := ampExp p (T * S₀)
    let D_deg := (2 * k - 1) * (max (p ^ e - 1) (ℓ * (p - 1))) ^ d
    ∃ P : SymOverPoly n,
      P.deg = D_deg ∧
      P.weightBound = (n + 1) ^ D_deg * p ^ k ∧
      (∀ A : Finset (Fin n), (P.poly A).toNat < p ^ k) ∧
      p ^ k ≤ p * max (T * S₀) 1 ∧
      ∀ x : Fin n → Bool,
        P.eval x = G (Finset.univ.filter (fun j : Fin S₀ => C.evalOut x j = true)).card := by
  classical
  dsimp only
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let n := C.varCount
  let S := C.gates.length
  let S₀ := C.outCount
  let d := C.depth
  let M₀ := (S₀ + 1) * (n + 1)
  let T := 3 * M₀
  let ℓ := Nat.log p (4 * T * (S + 1)) + 1
  let k := ampExp p (T * S₀)
  let M := p ^ k
  let D_base := max (p ^ e - 1) (ℓ * (p - 1))
  let D_deg := (2 * k - 1) * D_base ^ d
  have hamp := ampExp_spec hp.two_le (T * S₀)
  have hk1 : 1 ≤ k := hamp.1
  have hTS_lt_M : T * S₀ < M := hamp.2.1
  have hM_le : M ≤ p * max (T * S₀) 1 := hamp.2.2
  have hM_pos : 1 ≤ M := Nat.one_le_pow k p hp.pos
  have : Nonempty (CircuitCoin p ℓ S) := ⟨fun _ _ _ => 0⟩
  have hBad : ∀ x : Fin n → Bool,
      4 * T * (circuitBadCoins C p ℓ x).card ≤ Fintype.card (CircuitCoin p ℓ S) :=
    fun x => circuitBadCoins_adleman_bound (p := p) C hwf T x
  obtain ⟨rs, hrs⟩ := adleman_multi_trial_derandomize n S₀ (fun x => circuitBadCoins C p ℓ x) hBad
  let q : Fin T → Fin S₀ → MLPoly n := fun t j =>
    compilePrimePowPolys C ℓ (rs t) d ⟨C.outputs j, hwf.1 j⟩
  let A : Fin T → Fin S₀ → MLPoly n := fun t j =>
    MLPoly.compUnivar (beigelTaruiPoly k) (q t j)
  let F_raw : MLPoly n :=
    MLPoly.sum Finset.univ (fun tj : Fin T × Fin S₀ => A tj.1 tj.2)
  let F : MLPoly n := MLPoly.modReduce M F_raw
  have hF_deg : F.HasDegAtMost D_deg := by
    apply MLPoly.hasDegAtMost_modReduce
    apply MLPoly.hasDegAtMost_sum
    intro tj _
    have hq_deg : (q tj.1 tj.2).HasDegAtMost (D_base ^ d) :=
      compilePrimePowPolys_hasDegAtMost hp he C ℓ (rs tj.1) d ⟨C.outputs tj.2, hwf.1 tj.2⟩
    have hcomp := MLPoly.hasDegAtMost_compUnivar (beigelTaruiPoly k) hq_deg
    refine hcomp.mono ?_
    exact Nat.mul_le_mul_right _ (beigelTaruiPoly_natDegree_le hk1)
  have hF_bounds : ∀ U : Finset (Fin n), 0 ≤ F U ∧ F U < (M : ℤ) :=
    MLPoly.modReduce_bounds hM_pos F_raw
  have hF_toNat_lt : ∀ U : Finset (Fin n), (F U).toNat < M :=
    MLPoly.modReduce_toNat_lt hM_pos F_raw
  have hF_sum : F.coeffSumNat ≤ (n + 1) ^ D_deg * M :=
    (MLPoly.coeffSumNat_le_of_deg_bound hF_deg (M := M) fun U =>
      Nat.le_of_lt (hF_toNat_lt U)).1
  let P : SymOverPoly n :=
    { symGate := fun Y => G (((Y % M) + M₀) / T)
      poly := F
      deg := D_deg
      weightBound := (n + 1) ^ D_deg * M
      poly_deg := hF_deg
      poly_nonneg := fun U => (hF_bounds U).1
      coeff_sum_le := hF_sum }
  refine ⟨P, rfl, rfl, hF_toNat_lt, hM_le, fun x => ?_⟩
  unfold SymOverPoly.eval
  dsimp only [P]
  let b : Fin T → Fin S₀ → Bool := fun t j => decide ((q t j).eval x % (p : ℤ) ≠ 0)
  have hq_mod : ∀ t j, (q t j).eval x ≡ (if b t j then 1 else 0) [ZMOD (p : ℤ)] := by
    intro t j
    rcases compilePrimePowPolys_eval_mod_bit C ℓ (rs t) x d ⟨C.outputs j, hwf.1 j⟩ with h0 | h1
    · have hm : (q t j).eval x % (p : ℤ) = 0 := by rw [Int.ModEq] at h0; simpa using h0
      have hbf : b t j = false := by simp only [b, hm, ne_eq, not_true_eq_false, decide_false]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      exact h0
    · have hp1 : (1 : ℤ) % (p : ℤ) = 1 :=
        Int.emod_eq_of_lt (by norm_num) (Nat.cast_lt.mpr hp.one_lt)
      have hm : (q t j).eval x % (p : ℤ) = 1 := by rw [Int.ModEq] at h1; rwa [hp1] at h1
      have hbt : b t j = true := by simp only [b, hm, ne_eq, one_ne_zero, not_false_eq_true, decide_true]
      simp only [hbt, ↓reduceIte]
      exact h1
  have hA_mod : ∀ t j, (A t j).eval x ≡ (if b t j then 1 else 0) [ZMOD (M : ℤ)] := by
    intro t j
    dsimp only [A]
    rw [MLPoly.eval_compUnivar]
    have hqij := hq_mod t j
    cases hbt : b t j
    · simp only [hbt, Bool.false_eq_true, ↓reduceIte] at hqij ⊢
      exact beigelTaruiPoly_modEq_zero k p ((q t j).eval x) hqij
    · simp only [hbt, ↓reduceIte] at hqij ⊢
      exact beigelTaruiPoly_modEq_one hk1 p ((q t j).eval x) hqij
  let Z : Fin T → ℕ := fun t =>
    (Finset.univ.filter (fun j : Fin S₀ => b t j = true)).card
  have hF_mod : F.eval x ≡ ((∑ t : Fin T, Z t : ℕ) : ℤ) [ZMOD (M : ℤ)] := by
    have h1 := MLPoly.eval_modReduce_modEq M F_raw x
    have h2 : F_raw.eval x ≡ ((∑ t : Fin T, Z t : ℕ) : ℤ) [ZMOD (M : ℤ)] := by
      unfold F_raw
      rw [MLPoly.eval_sum, Fintype.sum_prod_type]
      push_cast
      refine intModEq_sum Finset.univ (M : ℤ) _ _ fun t _ => ?_
      dsimp only [Z]
      rw [Finset.card_filter]
      push_cast
      refine intModEq_sum Finset.univ (M : ℤ) _ _ fun j _ => ?_
      have h := hA_mod t j
      cases hb : b t j <;> simpa [hb] using h
    exact h1.trans h2
  have hF_nonneg_eval : 0 ≤ F.eval x := (MLPoly.eval_nonneg_and_le_coeffSumNat (fun U => (hF_bounds U).1) x).1
  have hZ_sum_lt : ∑ t : Fin T, Z t < M := by
    have hle : ∑ t : Fin T, Z t ≤ T * S₀ := by
      calc
        ∑ t : Fin T, Z t ≤ ∑ _t : Fin T, S₀ := Finset.sum_le_sum fun t _ => by
              calc Z t ≤ (Finset.univ : Finset (Fin S₀)).card := Finset.card_filter_le _ _
                _ = S₀ := by simp
        _ = T * S₀ := by simp
    exact lt_of_le_of_lt hle hTS_lt_M
  have hF_toNat_mod : (F.eval x).toNat % M = ∑ t : Fin T, Z t := by
    have hcast : (((F.eval x).toNat : ℤ) % (M : ℤ)) = ((∑ t : Fin T, Z t : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hF_nonneg_eval]
      rw [Int.ModEq] at hF_mod
      rw [hF_mod]
      exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hZ_sum_lt)
    exact_mod_cast hcast
  rw [hF_toNat_mod]
  let v : ℕ := (Finset.univ.filter (fun j : Fin S₀ => C.evalOut x j = true)).card
  have hv : v ≤ S₀ := by
    calc v ≤ (Finset.univ : Finset (Fin S₀)).card := Finset.card_filter_le _ _
      _ = S₀ := by simp
  have hZ : ∀ t : Fin T, Z t ≤ S₀ := fun t => by
    calc Z t ≤ (Finset.univ : Finset (Fin S₀)).card := Finset.card_filter_le _ _
      _ = S₀ := by simp
  have herr : (Finset.univ.filter (fun t : Fin T => Z t ≠ v)).card < n + 1 := by
    have hsub : Finset.univ.filter (fun t : Fin T => Z t ≠ v) ⊆
        Finset.univ.filter (fun t : Fin T => rs t ∈ circuitBadCoins C p ℓ x) := by
      intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨Finset.mem_univ t, ?_⟩
      by_contra hgood
      apply ht.2
      dsimp only [Z, v]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hdep_j : gateDepthAt C.gates (C.outputs j) ≤ d :=
        gateDepthAt_le_depth C.gates (hwf.1 j)
      have hgood_eval := compilePrimePowPolys_eval_good C hwf ℓ (rs t) x hgood d
        ⟨C.outputs j, hwf.1 j⟩ hdep_j
      have hp1 : (1 : ℤ) % (p : ℤ) = 1 :=
        Int.emod_eq_of_lt (by norm_num) (Nat.cast_lt.mpr hp.one_lt)
      dsimp only [b, q]
      rw [Int.ModEq] at hgood_eval
      cases hc : C.evalOut x j
      · have hw : C.evalWire x (C.outputs j) = false := hc
        simp only [hw, Bool.false_eq_true, ↓reduceIte, Int.zero_emod] at hgood_eval
        simp [hgood_eval]
      · have hw : C.evalWire x (C.outputs j) = true := hc
        simp only [hw, ↓reduceIte, hp1] at hgood_eval
        simp [hgood_eval]
    exact lt_of_le_of_lt (Finset.card_le_card hsub) (hrs x)
  rw [sym_sum_exact_recovery n S₀ v hv Z hZ herr]

end PNP.BeigelTarui

