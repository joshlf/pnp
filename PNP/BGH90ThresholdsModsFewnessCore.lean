/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import PNP.BGH90CountingClassOperatorsCore

/-!
# Beigel–Gill–Hertrampf (1990/1992): Thresholds, Parity, Mods, and Fewness Theorems

This module proves the three flagship complexity-theoretic theorems of Richard Beigel, John Gill,
and Ulrich Hertrampf, *"Counting classes: thresholds, parity, mods, and fewness"*,
*Theoretical Computer Science* **103**(1):3–23, Aug 1992 (`doi:10.1016/0304-3975(92)90084-s`;
preliminary version in *7th STACS '90*, LNCS 415, pp. 49–57, 1990,
`doi:10.1007/3-540-52282-4_31`).

## Contents

1. **Section 1 (Modular & Prime-Power Number Theory):**
   - Fermat's Little Theorem in `ℕ` for prime `p` (`fermat_pow_mod_prime`,
     `fermat_compl_mod_prime`, `fermatCheckVal_mod_prime`),
   - Exact Lucas prime-power binomial identity (`lucas_choose_prime_pow`:
     `Nat.choose a (p ^ j) % p = (a / p ^ j) % p`) and divisibility criterion
     `prime_pow_dvd_iff_forall_choose_dvd` (`p ^ r ∣ a ↔ ∀ j < r, p ∣ Nat.choose a (p ^ j)`),
   - Prime-power factorization criterion (`dvd_iff_forall_prime_pow_dvd`).
2. **Section 2 (Flagship Theorem 1 — Prime `Mod_p P` Closures, Prime-Power Collapse, `⊕P` & `C_=P`):**
   - `bgh90_modp_boolean_closed`: for every prime `p`, `Mod_p P` is closed under complement,
     intersection, union, `≤_m^p`, `≤_c^p`, and `≤_d^p`,
   - `bgh90_mod_prime_power_eq_mod_prime`: for every prime `p` and `1 ≤ r`,
     `Mod_{p^r} P = Mod_p P`,
   - `bgh90_modp_self_low_tt` & `bgh90_parity_p_tt_self_closed`: `Mod_p P^{Mod_p P[||]} = Mod_p P`,
     `⊕P^{⊕P[||]} = ⊕P`, and `⊕P` is closed under `≤_{tt}^p`,
   - `bgh90_ceq_p_inter_union_closed`: `C_=P` is closed under union, intersection, `≤_m^p`, and
     `≤_c^p`,
   - Bundled in `bgh90_mod_p_closures_and_fermat_collapse`.
3. **Section 3 (Flagship Theorem 2 — Cai–Hemachandra / BGH90 Fewness Theorem):**
   - `bgh90_few_subset_modp`: `Few ⊆ Mod_p P` for every prime `p` (via modular Newton forward
     differences `binomNewtonMod`),
   - `bgh90_few_subset_ceqp` & `bgh90_few_subset_pp`: `Few ⊆ C_=P` and `Few ⊆ PP` (via signed
     integer Newton forward differences `binomNewtonPos` / `binomNewtonNeg`),
   - Bundled in `bgh90_fewp_subset_parity_and_modp`: `UP ⊆ FewP ⊆ Few ⊆ ⊕P`,
     `FewP ⊆ Mod_p P` for every prime `p`, `FewP ⊆ C_=P`, and `Few ⊆ PP`.
4. **Section 4 (Flagship Theorem 3 — `Mod_k P ⊆ P^{PP}`, Composite CRT Decomposition, & `C_=P ⊆ PP`):**
   - `bgh90_ceqp_subset_pp`: `C_=P ⊆ PP` via `a = b ↔ 2 * a * b + 1 > a² + b²`,
   - `bgh90_modk_subset_p_pp`: `Mod_k P ⊆ P^{PP}` for every `k ≥ 2` via exact `PolyOracleProg`
     binary search against the `PP` threshold oracle `countGeOracle M`,
   - `bgh90_modk_composite_prime_oracle_decomp`: for every `k ≥ 2`, `Mod_k P` reduces in
     `P^{Mod_{p₁} P ⊕ ⋯ ⊕ Mod_{p_s} P}` over the distinct prime factors `p_i ∣ k`,
   - Bundled in `bgh90_mod_k_and_pp_oracle_bounds`.
-/

namespace PNP.BGH90

open scoped BigOperators
open Classical in
attribute [local instance] Classical.propDecidable

/-! ## Section 1: Fermat, Lucas Prime-Power, and Prime Factorization Lemmas -/

/-- **Fermat's Little Theorem in `ℕ` (`fermat_pow_mod_prime`):**
For any prime `p` and natural number `a` with `¬ (p ∣ a)`, `a ^ (p - 1) % p = 1`. -/
theorem fermat_pow_mod_prime {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : ¬ p ∣ a) :
    a ^ (p - 1) % p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h
    exact ha ((ZMod.natCast_eq_zero_iff a p).mp h)
  have hflt : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have hcast : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    simpa [Nat.cast_pow] using hflt
  have hmod : a ^ (p - 1) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hmod
  exact hmod

/-- For any prime `p` and `p ∣ a`, `a ^ (p - 1) % p = 0`. -/
theorem fermat_pow_dvd_prime {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : p ∣ a) :
    a ^ (p - 1) % p = 0 := by
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  exact Nat.mod_eq_zero_of_dvd (dvd_pow ha (Nat.ne_of_gt hpos))

/-- **Fermat Complementation Identity (`fermat_compl_mod_prime`):**
For prime `p`, `(1 + (p - 1) * a ^ (p - 1)) % p = 1` if `p ∣ a`, and `0` if `¬ (p ∣ a)`. -/
theorem fermat_compl_mod_prime {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (1 + (p - 1) * a ^ (p - 1)) % p = if p ∣ a then 1 else 0 := by
  have hp2 : 2 ≤ p := hp.two_le
  by_cases ha : p ∣ a
  · simp only [ha, ↓reduceIte]
    have h0 : a ^ (p - 1) % p = 0 := fermat_pow_dvd_prime hp ha
    calc (1 + (p - 1) * a ^ (p - 1)) % p
        = (1 + ((p - 1) * a ^ (p - 1)) % p) % p := by rw [Nat.add_mod_mod]
      _ = (1 + ((p - 1) % p * (a ^ (p - 1) % p)) % p) % p := by rw [Nat.mul_mod]
      _ = 1 % p := by rw [h0]; simp
      _ = 1 := Nat.mod_eq_of_lt hp.one_lt
  · simp only [ha, ↓reduceIte]
    have h1 : a ^ (p - 1) % p = 1 := fermat_pow_mod_prime hp ha
    calc (1 + (p - 1) * a ^ (p - 1)) % p
        = (1 + ((p - 1) * a ^ (p - 1)) % p) % p := by rw [Nat.add_mod_mod]
      _ = (1 + ((p - 1) % p * (a ^ (p - 1) % p)) % p) % p := by rw [Nat.mul_mod]
      _ = (1 + (p - 1) % p) % p := by rw [h1, Nat.mul_one, Nat.mod_mod]
      _ = (1 + (p - 1)) % p := by rw [Nat.add_mod_mod]
      _ = p % p := by congr 1; omega
      _ = 0 := Nat.mod_self p

/-- **Fermat Single-Query Indicator (`fermatCheckVal_mod_prime`):**
For prime `p`, `fermatCheckVal p c b % p` equals `1` iff `b = decide (¬ p ∣ c)`, and `0` otherwise. -/
theorem fermatCheckVal_mod_prime {p : ℕ} (hp : p.Prime) (c : ℕ) (b : Bool) :
    fermatCheckVal p c b % p = if b = decide (¬ p ∣ c) then 1 else 0 := by
  unfold fermatCheckVal
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [fermat_compl_mod_prime hp c]
    by_cases hc : p ∣ c <;> simp [hc]
  · by_cases hc : p ∣ c
    · simp [hc, fermat_pow_dvd_prime hp hc]
    · simp [hc, fermat_pow_mod_prime hp hc]

/-- **Lucas Prime-Power Binomial Congruence (`lucas_choose_prime_pow`):**
For every prime `p` and all `j, a : ℕ`, `Nat.choose a (p ^ j) % p = (a / p ^ j) % p`. -/
theorem lucas_choose_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ (j a : ℕ), Nat.choose a (p ^ j) % p = (a / p ^ j) % p
  | 0, a => by simp
  | j + 1, a => by
    have : Fact p.Prime := ⟨hp⟩
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := a)
      (k := p ^ (j + 1))
    have hp0 : 0 < p := hp.pos
    have hmodp : p ^ (j + 1) % p = 0 := by
      rw [pow_succ]
      exact Nat.mul_mod_left (p ^ j) p
    have hdivp : p ^ (j + 1) / p = p ^ j := by
      rw [pow_succ]
      exact Nat.mul_div_left (p ^ j) hp0
    rw [Nat.ModEq, hmodp, hdivp, Nat.choose_zero_right, Nat.one_mul] at hluc
    rw [hluc, lucas_choose_prime_pow hp j (a / p), Nat.div_div_eq_div_mul, ← pow_succ']

/-- **Prime-Power Divisibility via Binomial Coefficients (`prime_pow_dvd_iff_forall_choose_dvd`):**
For any prime `p` and `r, a : ℕ`, `p ^ r ∣ a ↔ ∀ j < r, p ∣ Nat.choose a (p ^ j)`. -/
theorem prime_pow_dvd_iff_forall_choose_dvd {p : ℕ} (hp : p.Prime) :
    ∀ (r a : ℕ), p ^ r ∣ a ↔ ∀ j < r, p ∣ Nat.choose a (p ^ j)
  | 0, a => by simp
  | r + 1, a => by
    have h0 : p ∣ a ↔ p ∣ Nat.choose a (p ^ 0) := by simp
    have hstep : p ^ (r + 1) ∣ a ↔ p ∣ a ∧ p ^ r ∣ (a / p) := by
      constructor
      · intro h
        have hpa : p ∣ a := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero r)) h
        refine ⟨hpa, ?_⟩
        rcases h with ⟨q, hq⟩
        have hdiv : a / p = p ^ r * q := by
          rw [hq, pow_succ', Nat.mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
        rw [hdiv]
        exact dvd_mul_right _ _
      · rintro ⟨hpa, hr⟩
        rcases hpa with ⟨q, rfl⟩
        rw [Nat.mul_div_cancel_left _ hp.pos] at hr
        rw [pow_succ']
        exact mul_dvd_mul_left p hr
    rw [hstep, prime_pow_dvd_iff_forall_choose_dvd hp r (a / p)]
    constructor
    · rintro ⟨hpa, hrec⟩ j hj
      cases j with
      | zero => exact h0.mp hpa
      | succ j =>
        have hjr : j < r := Nat.lt_of_succ_lt_succ hj
        have h1 : Nat.choose (a / p) (p ^ j) % p = 0 := Nat.mod_eq_zero_of_dvd (hrec j hjr)
        have h2 : Nat.choose a (p ^ (j + 1)) % p = Nat.choose (a / p) (p ^ j) % p := by
          rw [lucas_choose_prime_pow hp (j + 1) a, lucas_choose_prime_pow hp j (a / p),
            Nat.div_div_eq_div_mul, ← pow_succ']
        exact Nat.dvd_of_mod_eq_zero (h2.trans h1)
    · intro hall
      refine ⟨h0.mpr (hall 0 (Nat.succ_pos r)), fun j hj => ?_⟩
      have h1 : Nat.choose a (p ^ (j + 1)) % p = 0 :=
        Nat.mod_eq_zero_of_dvd (hall (j + 1) (Nat.succ_lt_succ hj))
      have h2 : Nat.choose (a / p) (p ^ j) % p = Nat.choose a (p ^ (j + 1)) % p := by
        rw [lucas_choose_prime_pow hp (j + 1) a, lucas_choose_prime_pow hp j (a / p),
          Nat.div_div_eq_div_mul, ← pow_succ']
      exact Nat.dvd_of_mod_eq_zero (h2.trans h1)

/-- **Prime-Power Factorization Divisibility Criterion (`dvd_iff_forall_prime_pow_dvd`):**
For any `k ≠ 0` and any `a : ℕ`, `k ∣ a ↔ ∀ p ∈ k.primeFactors, p ^ (k.factorization p) ∣ a`. -/
theorem dvd_iff_forall_prime_pow_dvd {k : ℕ} (hk : k ≠ 0) (a : ℕ) :
    k ∣ a ↔ ∀ p ∈ k.primeFactors, p ^ (k.factorization p) ∣ a := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [← Nat.factorization_prime_le_iff_dvd hk ha]
    constructor
    · intro hle p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact (hpp.pow_dvd_iff_le_factorization ha).mpr (hle p hpp)
    · intro hall p hpp
      by_cases hmem : p ∈ k.primeFactors
      · exact (hpp.pow_dvd_iff_le_factorization ha).mp (hall p hmem)
      · have h0 : k.factorization p = 0 := by
          by_contra hne
          exact hmem (Nat.mem_primeFactors.mpr ⟨hpp, Nat.dvd_of_factorization_pos hne, hk⟩)
        rw [h0]
        exact Nat.zero_le _

/-! ## Section 2: Flagship Theorem 1 — Prime `Mod_p P`, Prime-Power Collapse, `⊕P`, and `C_=P` -/

/-- For prime `p`, `Mod_p P` is closed under complement via Fermat's Little Theorem:
`1 + (p - 1) * a^(p - 1)`. -/
theorem bgh90_modp_compl {p : ℕ} (hp : p.Prime) {L : Lang} (hL : InModKP p L) :
    InModKP p (fun x => !L x) := by
  rcases hL with ⟨M, hM⟩
  refine ⟨compAddProg (compConstProg 1)
    (compMulProg (compConstProg (p - 1)) (fermatPowProg M p)), fun x => ?_⟩
  simp only [accCount_compAddProg, accCount_compConstProg, accCount_compMulProg,
    accCount_fermatPowProg]
  have hflt := fermat_compl_mod_prime hp (accCount M x)
  have hx := hM x
  by_cases hd : p ∣ accCount M x
  · simp only [hd, ↓reduceIte] at hflt
    have hLfalse : L x = false := by
      cases h : L x
      · rfl
      · exact absurd hd (hx.mp h)
    have hndvd : ¬ (p ∣ 1 + (p - 1) * accCount M x ^ (p - 1)) := by
      intro hdiv
      have := Nat.mod_eq_zero_of_dvd hdiv
      omega
    simp [hLfalse, hndvd]
  · simp only [hd, ↓reduceIte] at hflt
    have hLtrue : L x = true := hx.mpr hd
    have hdvd : p ∣ 1 + (p - 1) * accCount M x ^ (p - 1) := Nat.dvd_of_mod_eq_zero hflt
    simp [hLtrue, hdvd]

/-- For prime `p`, `Mod_p P` is closed under intersection via sequential product `compMulProg`. -/
theorem bgh90_modp_inter {p : ℕ} (hp : p.Prime) {L₁ L₂ : Lang}
    (h₁ : InModKP p L₁) (h₂ : InModKP p L₂) :
    InModKP p (fun x => L₁ x && L₂ x) := by
  rcases h₁ with ⟨M₁, hM₁⟩
  rcases h₂ with ⟨M₂, hM₂⟩
  refine ⟨compMulProg M₁ M₂, fun x => ?_⟩
  simp only [accCount_compMulProg, Bool.and_eq_true, hM₁ x, hM₂ x, hp.dvd_mul, not_or]

/-- For prime `p`, `Mod_p P` is closed under union via De Morgan and Fermat complementation. -/
theorem bgh90_modp_union {p : ℕ} (hp : p.Prime) {L₁ L₂ : Lang}
    (h₁ : InModKP p L₁) (h₂ : InModKP p L₂) :
    InModKP p (fun x => L₁ x || L₂ x) := by
  have h1c := bgh90_modp_compl hp h₁
  have h2c := bgh90_modp_compl hp h₂
  have hinter := bgh90_modp_inter hp h1c h2c
  have hunion := bgh90_modp_compl hp hinter
  have heq : (fun x => !(!L₁ x && !L₂ x)) = (fun x => L₁ x || L₂ x) := by
    funext x
    cases L₁ x <;> cases L₂ x <;> rfl
  rwa [heq] at hunion

/-- For any modulus `k`, `Mod_k P` is closed under polynomial-time many-one reductions `≤_m^p`. -/
theorem bgh90_modk_closed_many_one {k : ℕ} {A B : Lang}
    (hRed : PolyManyOneRed A B) (hB : InModKP k B) : InModKP k A := by
  rcases hRed with ⟨f, hf⟩
  rcases hB with ⟨M, hM⟩
  refine ⟨compMapProg f M, fun x => ?_⟩
  rw [hf x, accCount_compMapProg]
  exact hM (f.eval x)

/-- Prime divisibility of a list product: `p ∣ l.prod ↔ ∃ a ∈ l, p ∣ a`. -/
private theorem prime_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ l : List ℕ, p ∣ l.prod ↔ ∃ a ∈ l, p ∣ a
  | [] => by
    simp only [List.prod_nil, List.not_mem_nil, false_and, exists_false, iff_false]
    exact hp.not_dvd_one
  | a :: as => by
    simp only [List.prod_cons, hp.dvd_mul, List.mem_cons, exists_eq_or_imp,
      prime_dvd_list_prod hp as]

/-- For prime `p`, `Mod_p P` is closed under conjunctive truth-table reductions `≤_c^p`
via `compProdQueriesProg`. -/
theorem bgh90_modp_closed_conj {p : ℕ} (hp : p.Prime) {A B : Lang}
    (hRed : PolyConjRed A B) (hB : InModKP p B) : InModKP p A := by
  rcases hRed with ⟨Q, hQ⟩
  rcases hB with ⟨M, hM⟩
  refine ⟨compProdQueriesProg Q M, fun x => ?_⟩
  rw [hQ x, accCount_compProdQueriesProg, prime_dvd_list_prod hp]
  simp only [List.mem_map, not_exists, not_and]
  constructor
  · rintro hall a ⟨y, hy, rfl⟩
    exact (hM y).mp (hall y hy)
  · intro hnd y hy
    exact (hM y).mpr (hnd (accCount M y) ⟨y, hy, rfl⟩)

/-- For prime `p`, `Mod_p P` is closed under disjunctive truth-table reductions `≤_d^p`
via De Morgan complementation and `bgh90_modp_closed_conj`. -/
theorem bgh90_modp_closed_disj {p : ℕ} (hp : p.Prime) {A B : Lang}
    (hRed : PolyDisjRed A B) (hB : InModKP p B) : InModKP p A := by
  rcases hRed with ⟨Q, hQ⟩
  have hAc_conj : PolyConjRed (fun x => !A x) (fun y => !B y) := by
    refine ⟨Q, fun x => ?_⟩
    simp only [Bool.not_eq_true']
    constructor
    · intro hAf y hy
      by_contra hBt
      have hBt' : B y = true := by cases h : B y <;> simp_all
      have hAt : A x = true := (hQ x).mpr ⟨y, hy, hBt'⟩
      rw [hAf] at hAt
      exact Bool.noConfusion hAt
    · intro hall
      by_contra hAf
      have hAt : A x = true := by cases h : A x <;> simp_all
      rcases (hQ x).mp hAt with ⟨y, hy, hBt⟩
      have hBf := hall y hy
      rw [hBf] at hBt
      exact Bool.noConfusion hBt
  have hAc : InModKP p (fun x => !A x) :=
    bgh90_modp_closed_conj hp hAc_conj (bgh90_modp_compl hp hB)
  have hAcc := bgh90_modp_compl hp hAc
  have heq : (fun x => !!A x) = A := by funext x; simp
  rwa [heq] at hAcc

/-- **Boolean & Reducibility Closure of Prime `Mod_p P` (`bgh90_modp_boolean_closed`):**
For every prime `p`, `Mod_p P` is closed under complement, intersection, union, `≤_m^p`, `≤_c^p`,
and `≤_d^p`. -/
theorem bgh90_modp_boolean_closed {p : ℕ} (hp : p.Prime) :
    (∀ L, InModKP p L → InModKP p (fun x => !L x)) ∧
    (∀ L₁ L₂, InModKP p L₁ → InModKP p L₂ → InModKP p (fun x => L₁ x && L₂ x)) ∧
    (∀ L₁ L₂, InModKP p L₁ → InModKP p L₂ → InModKP p (fun x => L₁ x || L₂ x)) ∧
    (∀ A B, PolyManyOneRed A B → InModKP p B → InModKP p A) ∧
    (∀ A B, PolyConjRed A B → InModKP p B → InModKP p A) ∧
    (∀ A B, PolyDisjRed A B → InModKP p B → InModKP p A) :=
  ⟨fun _ h => bgh90_modp_compl hp h,
   fun _ _ h₁ h₂ => bgh90_modp_inter hp h₁ h₂,
   fun _ _ h₁ h₂ => bgh90_modp_union hp h₁ h₂,
   fun _ _ hr h => bgh90_modk_closed_many_one hr h,
   fun _ _ hr h => bgh90_modp_closed_conj hp hr h,
   fun _ _ hr h => bgh90_modp_closed_disj hp hr h⟩

/-- Finite disjunction of `r` languages in `Mod_p P` stays in `Mod_p P`. -/
private theorem bgh90_modp_fin_disj {p : ℕ} (hp : p.Prime) :
    ∀ (r : ℕ) (Ls : ℕ → Lang), (∀ j < r, InModKP p (Ls j)) →
      InModKP p (fun x => (List.range r).any (fun j => Ls j x))
  | 0, _, _ => by
    refine ⟨compConstProg 0, fun x => ?_⟩
    simp [accCount_compConstProg]
  | r + 1, Ls, hLs => by
    have hprev := bgh90_modp_fin_disj hp r Ls (fun j hj => hLs j (Nat.lt_succ_of_lt hj))
    have hlast := hLs r (Nat.lt_succ_self r)
    have hunion := bgh90_modp_union hp hprev hlast
    have heq :
        (fun x => (List.range r).any (fun j => Ls j x) || Ls r x) =
        (fun x => (List.range (r + 1)).any (fun j => Ls j x)) := by
      funext x
      rw [List.range_succ, List.any_append]
      simp
    rwa [heq] at hunion

/-- **Prime-Power Collapse Theorem (`bgh90_mod_prime_power_eq_mod_prime` — BGH90):**
For every prime `p` and every exponent `1 ≤ r`, `Mod_{p^r} P = Mod_p P`. -/
theorem bgh90_mod_prime_power_eq_mod_prime {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (L : Lang) :
    InModKP (p ^ r) L ↔ InModKP p L := by
  constructor
  · rintro ⟨M, hM⟩
    let Ls : ℕ → Lang := fun j x => decide (¬ (p ∣ Nat.choose (accCount M x) (p ^ j)))
    have hLs : ∀ j < r, InModKP p (Ls j) := by
      intro j _
      refine ⟨compBinomProg M (p ^ j), fun x => ?_⟩
      simp [Ls, accCount_compBinomProg]
    have hunion := bgh90_modp_fin_disj hp r Ls hLs
    have heq : (fun x => (List.range r).any (fun j => Ls j x)) = L := by
      funext x
      apply Bool.eq_iff_iff.mpr
      rw [hM x, prime_pow_dvd_iff_forall_choose_dvd hp r (accCount M x)]
      simp only [List.any_eq_true, List.mem_range, Ls, decide_eq_true_eq, not_forall, exists_prop]
    rwa [heq] at hunion
  · rintro ⟨M, hM⟩
    refine ⟨compMulProg (compConstProg (p ^ (r - 1))) M, fun x => ?_⟩
    rw [hM x, accCount_compMulProg, accCount_compConstProg]
    have hpr : p ^ r = p ^ (r - 1) * p := by
      have : r = (r - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    rw [hpr]
    have hpos : 0 < p ^ (r - 1) := pow_pos hp.pos (r - 1)
    rw [mul_dvd_mul_iff_left (Nat.ne_of_gt hpos)]

/-- Helper: product of `fermatCheckVal p (accCount M_O (qs.get i)) (a i)` modulo prime `p`
equals `1` if `a = fun i => decide (¬ p ∣ accCount M_O (qs.get i))`, and `0` otherwise. -/
private theorem prod_fermatCheckVal_mod_prime {p : ℕ} (hp : p.Prime) {m : ℕ}
    (c : Fin m → ℕ) (a : BinVec m) :
    (∏ i : Fin m, fermatCheckVal p (c i) (a i)) % p =
      if a = (fun i => decide (¬ p ∣ c i)) then 1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let astar : BinVec m := fun i => decide (¬ p ∣ c i)
  have hcast :
      (((∏ i : Fin m, fermatCheckVal p (c i) (a i) : ℕ) : ZMod p)) =
      if a = astar then (1 : ZMod p) else 0 := by
    push_cast
    by_cases ha : a = astar
    · subst ha
      simp only [↓reduceIte]
      refine Finset.prod_eq_one fun i _ => ?_
      have h1 := fermatCheckVal_mod_prime hp (c i) (astar i)
      simp only [astar, ↓reduceIte] at h1
      have hmod : fermatCheckVal p (c i) (astar i) ≡ 1 [MOD p] := by
        rw [Nat.ModEq, h1, Nat.mod_eq_of_lt hp.one_lt]
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    · simp only [ha, ↓reduceIte]
      have hex : ∃ i : Fin m, a i ≠ astar i := by
        by_contra hall
        exact ha (funext fun i => by_contra fun h => hall ⟨i, h⟩)
      rcases hex with ⟨i0, hi0⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
      have h0 := fermatCheckVal_mod_prime hp (c i0) (a i0)
      simp only [astar, hi0, ↓reduceIte] at h0
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h0)
  by_cases ha : a = astar
  · simp only [ha, ↓reduceIte] at hcast
    simp only [astar, ha, ↓reduceIte]
    have hmod : (∏ i : Fin m, fermatCheckVal p (c i) (astar i)) ≡ 1 [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hcast)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hmod
    exact hmod
  · simp only [ha, ↓reduceIte] at hcast
    simp only [astar, ha, ↓reduceIte]
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hcast)

/-- **Self-Lowness of Prime `Mod_p P` under Parallel Oracle Queries (`bgh90_modp_self_low_tt`):**
For every prime `p`, if `O ∈ Mod_p P` and `L ∈ Mod_p P^{O[||]}`, then `L ∈ Mod_p P`
(`Mod_p P^{Mod_p P[||]} = Mod_p P`). -/
theorem bgh90_modp_self_low_tt {p : ℕ} (hp : p.Prime) {O L : Lang}
    (hO : InModKP p O) (hL : InModPOracle p O L) : InModKP p L := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hO with ⟨M_O, hMO⟩
  rcases hL with ⟨Q, M_base, hBase⟩
  refine ⟨NWordProg.modOracleSim Q M_O M_base p hp.two_le, fun x => ?_⟩
  rw [hBase x]
  simp only [accCount]
  set qs := Q.eval x
  let astar : BinVec qs.length := fun i => decide (¬ p ∣ accCount M_O (qs.get i))
  have hmap : List.ofFn astar = qs.map O := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hi : i < qs.length := by simpa using hi2
      simp only [List.getElem_ofFn, List.getElem_map, astar]
      have hmem := hMO (qs[i]'hi)
      change decide (¬ p ∣ accCount M_O (qs[i]'hi)) = O (qs[i]'hi)
      cases hOx : O (qs[i]'hi)
      · simp only [decide_eq_false_iff_not, not_not]
        by_contra hnd
        have := hmem.mpr hnd
        rw [hOx] at this
        exact Bool.noConfusion this
      · simp only [decide_eq_true_eq]
        exact hmem.mp hOx
  have hsumZ :
      ((∑ a : BinVec qs.length,
          (∏ i : Fin qs.length, fermatCheckVal p (accCount M_O (qs.get i)) (a i)) *
            accCount M_base (pairWord x (List.ofFn a)) : ℕ) : ZMod p) =
      (accCount M_base (pairWord x (qs.map O)) : ZMod p) := by
    push_cast
    rw [Finset.sum_eq_single astar]
    · have h1 := prod_fermatCheckVal_mod_prime hp (fun i => accCount M_O (qs.get i)) astar
      simp only [astar, ↓reduceIte] at h1
      have hz1 : ((∏ i : Fin qs.length,
          fermatCheckVal p (accCount M_O (qs.get i)) (astar i) : ℕ) : ZMod p) = 1 := by
        have hmod : (∏ i : Fin qs.length,
            fermatCheckVal p (accCount M_O (qs.get i)) (astar i)) ≡ 1 [MOD p] := by
          rw [Nat.ModEq, h1, Nat.mod_eq_of_lt hp.one_lt]
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      rw [← Nat.cast_prod, hz1, one_mul, hmap]
    · intro a _ ha
      have h0 := prod_fermatCheckVal_mod_prime hp (fun i => accCount M_O (qs.get i)) a
      simp only [astar, ha, ↓reduceIte] at h0
      have hz0 : ((∏ i : Fin qs.length,
          fermatCheckVal p (accCount M_O (qs.get i)) (a i) : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h0)
      rw [← Nat.cast_prod, hz0, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ astar) hnot
  constructor <;> intro h hdiv
  · apply h
    have hz : ((accCount M_base (pairWord x (qs.map O)) : ℕ) : ZMod p) = 0 := by
      rw [← hsumZ]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    exact (ZMod.natCast_eq_zero_iff _ _).mp hz
  · apply h
    have hz :
        ((∑ a : BinVec qs.length,
            (∏ i : Fin qs.length, fermatCheckVal p (accCount M_O (qs.get i)) (a i)) *
              accCount M_base (pairWord x (List.ofFn a)) : ℕ) : ZMod p) = 0 := by
      rw [hsumZ]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    exact (ZMod.natCast_eq_zero_iff _ _).mp hz

/-- For every prime `p`, `Mod_p P` is closed under polynomial-time truth-table reductions `≤_{tt}^p`. -/
theorem bgh90_modp_closed_tt {p : ℕ} (hp : p.Prime) {A B : Lang}
    (hRed : PolyTTRed A B) (hB : InModKP p B) : InModKP p A := by
  rcases hRed with ⟨T, hT⟩
  have hO : InModPOracle p B A := by
    refine ⟨T.queries, NWordProg.det T.evalPred, fun x => ?_⟩
    rw [hT x]
    simp only [PolyTTProg.eval, accCount]
    cases T.evalPred.eval (pairWord x ((T.queries.eval x).map B))
    · simp
    · simp [hp.not_dvd_one]
  exact bgh90_modp_self_low_tt hp hB hO

/-- **`⊕P` Parallel Self-Lowness & Truth-Table Closure (`bgh90_parity_p_tt_self_closed`):**
`⊕P^{⊕P[||]} = ⊕P` and `⊕P` is closed under `≤_{tt}^p`, complement, intersection, and union. -/
theorem bgh90_parity_p_tt_self_closed :
    (∀ O L, InParityP O → InParityPOracle O L → InParityP L) ∧
    (∀ A B, PolyTTRed A B → InParityP B → InParityP A) ∧
    (∀ L, InParityP L → InParityP (fun x => !L x)) ∧
    (∀ L₁ L₂, InParityP L₁ → InParityP L₂ → InParityP (fun x => L₁ x && L₂ x)) ∧
    (∀ L₁ L₂, InParityP L₁ → InParityP L₂ → InParityP (fun x => L₁ x || L₂ x)) := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  refine ⟨fun O L hO hL => ?_, fun A B hR hB => ?_, fun L hL => ?_,
    fun L₁ L₂ h₁ h₂ => ?_, fun L₁ L₂ h₁ h₂ => ?_⟩
  · exact (inParityP_iff_inModKP_two L).mpr
      (bgh90_modp_self_low_tt hp2 ((inParityP_iff_inModKP_two O).mp hO) hL)
  · exact (inParityP_iff_inModKP_two A).mpr
      (bgh90_modp_closed_tt hp2 hR ((inParityP_iff_inModKP_two B).mp hB))
  · exact (inParityP_iff_inModKP_two _).mpr
      (bgh90_modp_compl hp2 ((inParityP_iff_inModKP_two L).mp hL))
  · exact (inParityP_iff_inModKP_two _).mpr
      (bgh90_modp_inter hp2 ((inParityP_iff_inModKP_two L₁).mp h₁)
        ((inParityP_iff_inModKP_two L₂).mp h₂))
  · exact (inParityP_iff_inModKP_two _).mpr
      (bgh90_modp_union hp2 ((inParityP_iff_inModKP_two L₁).mp h₁)
        ((inParityP_iff_inModKP_two L₂).mp h₂))

/-- `C_=P` is closed under union via the product identity
`(a₁ - b₁)(a₂ - b₂) = 0 ↔ a₁·a₂ + b₁·b₂ = a₁·b₂ + b₁·a₂`. -/
theorem bgh90_ceqp_union {L₁ L₂ : Lang} (h₁ : InCeqP L₁) (h₂ : InCeqP L₂) :
    InCeqP (fun x => L₁ x || L₂ x) := by
  rcases h₁ with ⟨M₁, N₁, hM₁⟩
  rcases h₂ with ⟨M₂, N₂, hM₂⟩
  refine ⟨compAddProg (compMulProg M₁ M₂) (compMulProg N₁ N₂),
    compAddProg (compMulProg M₁ N₂) (compMulProg N₁ M₂), fun x => ?_⟩
  simp only [Bool.or_eq_true, hM₁ x, hM₂ x, accCount_compAddProg, accCount_compMulProg]
  constructor
  · rintro (h | h)
    · rw [h]; ring
    · rw [h]
  · intro heq
    have hz : ((accCount M₁ x : ℤ) - (accCount N₁ x : ℤ)) *
        ((accCount M₂ x : ℤ) - (accCount N₂ x : ℤ)) = 0 := by
      have heqZ : (accCount M₁ x : ℤ) * accCount M₂ x + accCount N₁ x * accCount N₂ x =
          accCount M₁ x * accCount N₂ x + accCount N₁ x * accCount M₂ x := by exact_mod_cast heq
      linarith
    rcases mul_eq_zero.mp hz with h | h
    · left; exact Int.ofNat.inj (sub_eq_zero.mp h)
    · right; exact Int.ofNat.inj (sub_eq_zero.mp h)

/-- `C_=P` is closed under intersection via the sum-of-squares identity
`(a₁ - b₁)² + (a₂ - b₂)² = 0 ↔ a₁² + b₁² + a₂² + b₂² = 2a₁b₁ + 2a₂b₂`. -/
theorem bgh90_ceqp_inter {L₁ L₂ : Lang} (h₁ : InCeqP L₁) (h₂ : InCeqP L₂) :
    InCeqP (fun x => L₁ x && L₂ x) := by
  rcases h₁ with ⟨M₁, N₁, hM₁⟩
  rcases h₂ with ⟨M₂, N₂, hM₂⟩
  let sqSum (P Q : NWordProg) := compAddProg (compMulProg P P) (compMulProg Q Q)
  let twoProd (P Q : NWordProg) := compMulProg (compConstProg 2) (compMulProg P Q)
  refine ⟨compAddProg (sqSum M₁ N₁) (sqSum M₂ N₂),
    compAddProg (twoProd M₁ N₁) (twoProd M₂ N₂), fun x => ?_⟩
  simp only [Bool.and_eq_true, hM₁ x, hM₂ x, sqSum, twoProd,
    accCount_compAddProg, accCount_compMulProg, accCount_compConstProg]
  constructor
  · rintro ⟨h1, h2⟩; rw [h1, h2]; ring
  · intro heq
    have heqZ :
        ((accCount M₁ x : ℤ) - accCount N₁ x) ^ 2 +
          ((accCount M₂ x : ℤ) - accCount N₂ x) ^ 2 = 0 := by
      have hcast :
          ((accCount M₁ x : ℤ) * accCount M₁ x + accCount N₁ x * accCount N₁ x) +
          (accCount M₂ x * accCount M₂ x + accCount N₂ x * accCount N₂ x) =
          2 * (accCount M₁ x * accCount N₁ x) + 2 * (accCount M₂ x * accCount N₂ x) := by
        exact_mod_cast heq
      linarith
    have hs1 : 0 ≤ ((accCount M₁ x : ℤ) - accCount N₁ x) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ ((accCount M₂ x : ℤ) - accCount N₂ x) ^ 2 := sq_nonneg _
    have h1 : ((accCount M₁ x : ℤ) - accCount N₁ x) ^ 2 = 0 := by linarith
    have h2 : ((accCount M₂ x : ℤ) - accCount N₂ x) ^ 2 = 0 := by linarith
    exact ⟨Int.ofNat.inj (sub_eq_zero.mp (sq_eq_zero_iff.mp h1)),
      Int.ofNat.inj (sub_eq_zero.mp (sq_eq_zero_iff.mp h2))⟩

/-- `C_=P` is closed under polynomial-time many-one reductions `≤_m^p`. -/
theorem bgh90_ceqp_closed_many_one {A B : Lang}
    (hRed : PolyManyOneRed A B) (hB : InCeqP B) : InCeqP A := by
  rcases hRed with ⟨f, hf⟩
  rcases hB with ⟨M₁, M₂, hM⟩
  refine ⟨compMapProg f M₁, compMapProg f M₂, fun x => ?_⟩
  rw [hf x, accCount_compMapProg, accCount_compMapProg]
  exact hM (f.eval x)

/-- Helper: sum-of-squares equality over a list of query words. -/
private theorem list_sum_sq_eq_iff (f g : Word → ℕ) :
    ∀ qs : List Word,
      (qs.map (fun y => f y * f y + g y * g y)).sum =
        (qs.map (fun y => 2 * (f y * g y))).sum ↔
      ∀ y ∈ qs, f y = g y
  | [] => by simp
  | y :: ys => by
    simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    have hge_y : 2 * (f y * g y) ≤ f y * f y + g y * g y := by
      have hz : (0 : ℤ) ≤ ((f y : ℤ) - (g y : ℤ)) ^ 2 := sq_nonneg _
      have : (2 * (f y * g y) : ℤ) ≤ (f y * f y + g y * g y : ℤ) := by linarith
      exact_mod_cast this
    have hge_ys :
        (ys.map (fun z => 2 * (f z * g z))).sum ≤
          (ys.map (fun z => f z * f z + g z * g z)).sum := by
      clear y hge_y
      induction ys with
      | nil => simp
      | cons z zs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hz : (0 : ℤ) ≤ ((f z : ℤ) - (g z : ℤ)) ^ 2 := sq_nonneg _
        have h1 : 2 * (f z * g z) ≤ f z * f z + g z * g z := by
          have : (2 * (f z * g z) : ℤ) ≤ (f z * f z + g z * g z : ℤ) := by linarith
          exact_mod_cast this
        omega
    constructor
    · intro heq
      have hy_eq : f y * f y + g y * g y = 2 * (f y * g y) := by omega
      have hys_eq :
          (ys.map (fun z => f z * f z + g z * g z)).sum =
            (ys.map (fun z => 2 * (f z * g z))).sum := by omega
      have hfy : f y = g y := by
        have hz : ((f y : ℤ) - (g y : ℤ)) ^ 2 = 0 := by
          have hc : (f y : ℤ) * f y + g y * g y = 2 * (f y * g y) := by exact_mod_cast hy_eq
          linarith
        exact Int.ofNat.inj (sub_eq_zero.mp (sq_eq_zero_iff.mp hz))
      exact ⟨hfy, (list_sum_sq_eq_iff f g ys).mp hys_eq⟩
    · rintro ⟨hfy, hys⟩
      have hys_eq := (list_sum_sq_eq_iff f g ys).mpr hys
      rw [hfy, hys_eq]
      ring

/-- `C_=P` is closed under polynomial-time conjunctive truth-table reductions `≤_c^p`
via `compSumQueriesProg` and the sum-of-squares identity. -/
theorem bgh90_ceqp_closed_conj {A B : Lang}
    (hRed : PolyConjRed A B) (hB : InCeqP B) : InCeqP A := by
  rcases hRed with ⟨Q, hQ⟩
  rcases hB with ⟨M₁, M₂, hM⟩
  let sqSum := compAddProg (compMulProg M₁ M₁) (compMulProg M₂ M₂)
  let twoProd := compMulProg (compConstProg 2) (compMulProg M₁ M₂)
  refine ⟨compSumQueriesProg Q sqSum, compSumQueriesProg Q twoProd, fun x => ?_⟩
  rw [hQ x, accCount_compSumQueriesProg, accCount_compSumQueriesProg]
  have heq := list_sum_sq_eq_iff (accCount M₁) (accCount M₂) (Q.eval x)
  change (∀ y ∈ Q.eval x, B y = true) ↔
    ((Q.eval x).map (fun y => accCount M₁ y * accCount M₁ y + accCount M₂ y * accCount M₂ y)).sum =
    ((Q.eval x).map (fun y => 2 * (accCount M₁ y * accCount M₂ y))).sum
  rw [heq]
  exact forall₂_congr fun y _ => hM y

/-- **`C_=P` Closure Bundle (`bgh90_ceq_p_inter_union_closed`):**
`C_=P` is closed under union, intersection, `≤_m^p`, and `≤_c^p`. -/
theorem bgh90_ceq_p_inter_union_closed :
    (∀ L₁ L₂, InCeqP L₁ → InCeqP L₂ → InCeqP (fun x => L₁ x || L₂ x)) ∧
    (∀ L₁ L₂, InCeqP L₁ → InCeqP L₂ → InCeqP (fun x => L₁ x && L₂ x)) ∧
    (∀ A B, PolyManyOneRed A B → InCeqP B → InCeqP A) ∧
    (∀ A B, PolyConjRed A B → InCeqP B → InCeqP A) :=
  ⟨fun _ _ h₁ h₂ => bgh90_ceqp_union h₁ h₂,
   fun _ _ h₁ h₂ => bgh90_ceqp_inter h₁ h₂,
   fun _ _ hr h => bgh90_ceqp_closed_many_one hr h,
   fun _ _ hr h => bgh90_ceqp_closed_conj hr h⟩

/-- **Flagship Theorem 1 (`bgh90_mod_p_closures_and_fermat_collapse`):**
Unites prime `Mod_p P` Boolean & reducibility closures (`bgh90_modp_boolean_closed`), the
Beigel–Gill–Hertrampf prime-power collapse `Mod_{p^r} P = Mod_p P`, `⊕P` parallel self-lowness &
`≤_{tt}^p` closure (`bgh90_parity_p_tt_self_closed`), and `C_=P` union/intersection/`≤_c^p`
closures (`bgh90_ceq_p_inter_union_closed`). -/
theorem bgh90_mod_p_closures_and_fermat_collapse :
    (∀ p, p.Prime →
      (∀ L, InModKP p L → InModKP p (fun x => !L x)) ∧
      (∀ L₁ L₂, InModKP p L₁ → InModKP p L₂ → InModKP p (fun x => L₁ x && L₂ x)) ∧
      (∀ L₁ L₂, InModKP p L₁ → InModKP p L₂ → InModKP p (fun x => L₁ x || L₂ x)) ∧
      (∀ A B, PolyManyOneRed A B → InModKP p B → InModKP p A) ∧
      (∀ A B, PolyConjRed A B → InModKP p B → InModKP p A) ∧
      (∀ A B, PolyDisjRed A B → InModKP p B → InModKP p A)) ∧
    (∀ p r, p.Prime → 1 ≤ r → ∀ L, InModKP (p ^ r) L ↔ InModKP p L) ∧
    ((∀ O L, InParityP O → InParityPOracle O L → InParityP L) ∧
      (∀ A B, PolyTTRed A B → InParityP B → InParityP A)) ∧
    ((∀ L₁ L₂, InCeqP L₁ → InCeqP L₂ → InCeqP (fun x => L₁ x || L₂ x)) ∧
      (∀ L₁ L₂, InCeqP L₁ → InCeqP L₂ → InCeqP (fun x => L₁ x && L₂ x)) ∧
      (∀ A B, PolyConjRed A B → InCeqP B → InCeqP A)) :=
  ⟨fun _ hp => bgh90_modp_boolean_closed hp,
   fun _ _ hp hr L => bgh90_mod_prime_power_eq_mod_prime hp hr L,
   ⟨bgh90_parity_p_tt_self_closed.1, bgh90_parity_p_tt_self_closed.2.1⟩,
   ⟨bgh90_ceq_p_inter_union_closed.1, bgh90_ceq_p_inter_union_closed.2.1,
    bgh90_ceq_p_inter_union_closed.2.2.2⟩⟩

/-! ## Section 3: Flagship Theorem 2 — Cai–Hemachandra / BGH90 Fewness Theorem -/

/-- **`Few ⊆ Mod_p P` for Every Prime `p` (`bgh90_few_subset_modp`):**
Using `NWordProg.binomNewtonMod` and `newton_binomial_inversion_mod`, every language in `Few`
(hence every language in `FewP` and `UP`) belongs to `Mod_p P` for every prime `p`. -/
theorem bgh90_few_subset_modp {p : ℕ} (hp : p.Prime) {L : Lang} (hL : InFew L) :
    InModKP p L := by
  rcases hL with ⟨M, b, R, hb, hacc⟩
  refine ⟨NWordProg.binomNewtonMod M b R p hp.two_le, fun x => ?_⟩
  simp only [accCount]
  have hinv := newton_binomial_inversion_mod hp.two_le (evalFewPred R (b.eval x.length) x) (hb x)
  rw [hacc x]
  cases hR : evalFewPred R (b.eval x.length) x (accCount M x)
  · rw [hR] at hinv
    simp only [Bool.false_eq_true, ↓reduceIte] at hinv
    have hdvd : p ∣ ∑ j ∈ Finset.range (b.eval x.length + 1),
        fwdDiffMod p (evalFewPred R (b.eval x.length) x) j 0 * Nat.choose (accCount M x) j :=
      Nat.dvd_of_mod_eq_zero hinv
    simp [hdvd]
  · rw [hR] at hinv
    simp only [↓reduceIte] at hinv
    have hndvd : ¬ (p ∣ ∑ j ∈ Finset.range (b.eval x.length + 1),
        fwdDiffMod p (evalFewPred R (b.eval x.length) x) j 0 * Nat.choose (accCount M x) j) := by
      intro hdvd
      have := Nat.mod_eq_zero_of_dvd hdvd
      omega
    simp [hndvd]

/-- Exact signed difference identity for `binomNewtonPos` and `binomNewtonNeg`:
`(accCount pos : ℤ) - (accCount neg : ℤ) = if L x then 1 else 0`. -/
private theorem binomNewtonPos_sub_neg_eq (M : NWordProg) (b : PolyBound) (R : DWordProg)
    {x : Word} (hb : accCount M x ≤ b.eval x.length) :
    (accCount (NWordProg.binomNewtonPos M b R) x : ℤ) -
      (accCount (NWordProg.binomNewtonNeg M b R) x : ℤ) =
    if evalFewPred R (b.eval x.length) x (accCount M x) then 1 else 0 := by
  simp only [accCount]
  set B := b.eval x.length
  let fi : ℕ → ℤ := fun t => if evalFewPred R B x t then 1 else 0
  have hinv := newton_binomial_inversion_int fi hb
  change _ = fi (accCount M x)
  rw [← hinv]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_mul, fwdDiffPos_sub_fwdDiffNeg]

/-- **`Few ⊆ C_=P` (`bgh90_few_subset_ceqp`):**
Using `binomNewtonPos` and `binomNewtonNeg`, `accCount pos x = accCount neg x + 1 ↔ L x = true`. -/
theorem bgh90_few_subset_ceqp {L : Lang} (hL : InFew L) : InCeqP L := by
  rcases hL with ⟨M, b, R, hb, hacc⟩
  refine ⟨NWordProg.binomNewtonPos M b R,
    compAddProg (NWordProg.binomNewtonNeg M b R) (compConstProg 1), fun x => ?_⟩
  have hsub := binomNewtonPos_sub_neg_eq M b R (hb x)
  rw [hacc x, accCount_compAddProg, accCount_compConstProg]
  cases hR : evalFewPred R (b.eval x.length) x (accCount M x) <;> rw [hR] at hsub <;> simp at hsub ⊢ <;>
    omega

/-- **`Few ⊆ PP` (`bgh90_few_subset_pp`):**
Using `binomNewtonPos` and `binomNewtonNeg`, `accCount pos x > accCount neg x ↔ L x = true`. -/
theorem bgh90_few_subset_pp {L : Lang} (hL : InFew L) : InPP L := by
  rw [inPP_iff_gt]
  rcases hL with ⟨M, b, R, hb, hacc⟩
  refine ⟨NWordProg.binomNewtonPos M b R, NWordProg.binomNewtonNeg M b R, fun x => ?_⟩
  have hsub := binomNewtonPos_sub_neg_eq M b R (hb x)
  rw [hacc x]
  cases hR : evalFewPred R (b.eval x.length) x (accCount M x) <;> rw [hR] at hsub <;> simp at hsub ⊢ <;>
    omega

/-- **Flagship Theorem 2 (`bgh90_fewp_subset_parity_and_modp` — Cai–Hemachandra / BGH90):**
Establishes the complete fewness inclusion lattice:
- `UP ⊆ FewP ⊆ Few ⊆ ⊕P`,
- `FewP ⊆ Mod_p P` and `Few ⊆ Mod_p P` for EVERY prime `p`,
- `FewP ⊆ C_=P` and `Few ⊆ C_=P`,
- `FewP ⊆ PP` and `Few ⊆ PP`. -/
theorem bgh90_fewp_subset_parity_and_modp :
    (∀ L, InUP L → InFewP L) ∧
    (∀ L, InFewP L → InFew L) ∧
    (∀ L, InFew L → InParityP L) ∧
    (∀ p, p.Prime → ∀ L, InFewP L → InModKP p L) ∧
    (∀ p, p.Prime → ∀ L, InFew L → InModKP p L) ∧
    (∀ L, InFewP L → InCeqP L) ∧
    (∀ L, InFew L → InCeqP L) ∧
    (∀ L, InFew L → InPP L) :=
  ⟨fun _ h => inUP_subset_inFewP h,
   fun _ h => inFewP_subset_inFew h,
   fun L h => (inParityP_iff_inModKP_two L).mpr (bgh90_few_subset_modp Nat.prime_two h),
   fun _ hp _ h => bgh90_few_subset_modp hp (inFewP_subset_inFew h),
   fun _ hp _ h => bgh90_few_subset_modp hp h,
   fun _ h => bgh90_few_subset_ceqp (inFewP_subset_inFew h),
   fun _ h => bgh90_few_subset_ceqp h,
   fun _ h => bgh90_few_subset_pp h⟩

/-! ## Section 4: Flagship Theorem 3 — `Mod_k P ⊆ P^{PP}`, Composite CRT Decomposition, & `C_=P ⊆ PP` -/

/-- **`C_=P ⊆ PP` (`bgh90_ceqp_subset_pp`):**
Via the exact integer gap identity `a = b ↔ 2 * a * b + 1 > a² + b²`. -/
theorem bgh90_ceqp_subset_pp {L : Lang} (hL : InCeqP L) : InPP L := by
  rw [inPP_iff_gt]
  rcases hL with ⟨M₁, M₂, hM⟩
  refine ⟨compAddProg (compMulProg (compConstProg 2) (compMulProg M₁ M₂)) (compConstProg 1),
    compAddProg (compMulProg M₁ M₁) (compMulProg M₂ M₂), fun x => ?_⟩
  rw [hM x]
  simp only [accCount_compAddProg, accCount_compMulProg, accCount_compConstProg]
  constructor
  · intro heq
    rw [heq]
    have h2 : 2 * (accCount M₂ x * accCount M₂ x) =
        accCount M₂ x * accCount M₂ x + accCount M₂ x * accCount M₂ x := by ring
    omega
  · intro hgt
    have hz : ((accCount M₁ x : ℤ) - (accCount M₂ x : ℤ)) ^ 2 < 1 := by
      have hgtZ : (accCount M₁ x : ℤ) * accCount M₁ x + accCount M₂ x * accCount M₂ x <
          2 * (accCount M₁ x * accCount M₂ x) + 1 := by exact_mod_cast hgt
      linarith
    have hsq0 : ((accCount M₁ x : ℤ) - (accCount M₂ x : ℤ)) ^ 2 = 0 := by
      have hnn := sq_nonneg ((accCount M₁ x : ℤ) - (accCount M₂ x : ℤ))
      omega
    exact Int.ofNat.inj (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- Exact threshold oracle for `M`: `countGeOracle M z = true ↔ bitsToNat (sndWord z) ≤ accCount M (fstWord z)`. -/
noncomputable def countGeOracle (M : NWordProg) : Lang :=
  fun z => decide (bitsToNat (sndWord z) ≤ accCount M (fstWord z))

/-- `countGeOracle M` lies unconditionally in `PP` for every `NWordProg` `M`. -/
theorem countGeOracle_inPP (M : NWordProg) : InPP (countGeOracle M) := by
  rw [inPP_iff_gt]
  refine ⟨compAddProg (compMapProg PolyTransducer.fst M) (compConstProg 1),
    NWordProg.sndCount (PolyBound.linear 1 0), fun z => ?_⟩
  simp only [countGeOracle, decide_eq_true_eq, accCount_compAddProg, accCount_compMapProg,
    accCount_compConstProg, PolyTransducer.eval, accCount]
  have hlt : bitsToNat (sndWord z) ≤ 2 ^ ((PolyBound.linear 1 0).eval z.length) := by
    have h1 : bitsToNat (sndWord z) < 2 ^ (sndWord z).length := bitsToNat_lt _
    have h2 : (sndWord z).length ≤ z.length := sndWord_length_le z
    have h3 : z.length ≤ (PolyBound.linear 1 0).eval z.length := by
      simpa using PolyBound.le_linear_eval 1 0 z.length
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_trans h2 h3)))
  rw [Nat.min_eq_left hlt]
  omega

/-- Concrete `PolyOracleProg` performing binary search on `[0, 2^(M.witBound.eval |x|)]`
against `countGeOracle M` and testing `accCount M x % k ≠ 0`. -/
def binSearchModProg (M : NWordProg) (k : ℕ) : PolyOracleProg where
  rounds := M.witBound.succ
  init := PolyTransducer.binSearchInit M.witBound
  queryFn := PolyTransducer.binSearchQuery
  stepFn := PolyTransducer.binSearchStep
  acceptFn := DWordProg.mapInput
    (PolyTransducer.comp PolyTransducer.snd PolyTransducer.fst)
    (DWordProg.bitsModNeZero k)

/-- Binary-search loop invariant for `binSearchModProg M k`:
starting from `[lo, hi]` of bit-width `w` containing `T = accCount M x < 2 ^ w` with
`hi - lo < 2 ^ r`, after `r` rounds the final left endpoint equals `T`. -/
private theorem binSearchModProg_loop_spec (M : NWordProg) (k : ℕ) (x : Word) (w : ℕ) :
    ∀ (r : ℕ) (lo hi : Word),
      lo.length = w → hi.length = w →
      bitsToNat lo ≤ accCount M x →
      accCount M x ≤ bitsToNat hi →
      bitsToNat hi - bitsToNat lo < 2 ^ r →
      bitsToNat (fstWord ((binSearchModProg M k).runLoop (countGeOracle M) x r (pairWord lo hi))) =
        accCount M x
  | 0, lo, hi, _, _, hlo, hhi, hspan => by
    simp only [PolyOracleProg.runLoop, fstWord_pairWord]
    have : bitsToNat hi - bitsToNat lo < 1 := by simpa using hspan
    omega
  | r + 1, lo, hi, hloL, hhiL, hlo, hhi, hspan => by
    simp only [PolyOracleProg.runLoop, binSearchModProg, PolyTransducer.eval,
      fstWord_pairWord, sndWord_pairWord, List.headD_cons]
    set a := bitsToNat lo
    set b := bitsToNat hi
    set mid := (a + b + 1) / 2
    have hhi_lt : b < 2 ^ w := by rw [← hhiL]; exact bitsToNat_lt hi
    have hmid_lt : mid < 2 ^ w := by omega
    have hmid_val : bitsToNat (midWord lo hi) = mid := by
      unfold midWord
      rw [hloL]
      exact bitsToNat_natToBits_of_lt hmid_lt
    have hmid_len : (midWord lo hi).length = w := by simp [midWord, hloL]
    have horacle : countGeOracle M (pairWord x (midWord lo hi)) = decide (mid ≤ accCount M x) := by
      simp [countGeOracle, hmid_val]
    rw [horacle]
    by_cases hle : mid ≤ accCount M x
    · simp only [hle, decide_true, ↓reduceIte]
      apply binSearchModProg_loop_spec M k x w r (midWord lo hi) hi hmid_len hhiL
      · rw [hmid_val]; exact hle
      · exact hhi
      · rw [hmid_val]
        have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
        omega
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hdec_val : bitsToNat (decWord (midWord lo hi)) = mid - 1 := by
        unfold decWord
        rw [hmid_len, hmid_val]
        exact bitsToNat_natToBits_of_lt (by omega)
      have hdec_len : (decWord (midWord lo hi)).length = w := by simp [decWord, hmid_len]
      apply binSearchModProg_loop_spec M k x w r lo (decWord (midWord lo hi)) hloL hdec_len
      · exact hlo
      · rw [hdec_val]; omega
      · rw [hdec_val]
        have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
        omega

/-- **`Mod_k P ⊆ P^{PP}` for Every Modulus `k ≥ 2` (`bgh90_modk_subset_p_pp`):**
Every language in `Mod_k P` (prime or composite `k ≥ 2`) is decided by the concrete adaptive
binary-search oracle machine `binSearchModProg M k` with the `PP` oracle `countGeOracle M`. -/
theorem bgh90_modk_subset_p_pp {k : ℕ} (_hk : 2 ≤ k) {L : Lang} (hL : InModKP k L) :
    ∃ O : Lang, InPP O ∧ InPOracle O L := by
  rcases hL with ⟨M, hM⟩
  refine ⟨countGeOracle M, countGeOracle_inPP M, binSearchModProg M k, fun x => ?_⟩
  simp only [PolyOracleProg.eval]
  set b := M.witBound.eval x.length
  have hacc_le : accCount M x ≤ 2 ^ b := accCount_le_two_pow_witBound M x
  have h0_lt : (0 : ℕ) < 2 ^ (b + 1) := by positivity
  have h2b_lt : 2 ^ b < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self b)
  have hlo0 : bitsToNat (natToBits (b + 1) 0) = 0 := bitsToNat_natToBits_of_lt h0_lt
  have hhi0 : bitsToNat (natToBits (b + 1) (2 ^ b)) = 2 ^ b := bitsToNat_natToBits_of_lt h2b_lt
  have hloop := binSearchModProg_loop_spec M k x (b + 1) (b + 1)
    (natToBits (b + 1) 0) (natToBits (b + 1) (2 ^ b))
    (natToBits_length _ _) (natToBits_length _ _)
    (by rw [hlo0]; exact Nat.zero_le _)
    (by rw [hhi0]; exact hacc_le)
    (by rw [hlo0, hhi0]; omega)
  have hfinal :
      (binSearchModProg M k).acceptFn.eval
        (pairWord x ((binSearchModProg M k).runLoop (countGeOracle M) x
          ((binSearchModProg M k).rounds.eval x.length)
          ((binSearchModProg M k).init.eval x))) =
      decide (accCount M x % k ≠ 0) := by
    simp only [binSearchModProg, PolyBound.succ_eval, PolyTransducer.eval, DWordProg.eval,
      sndWord_pairWord]
    change decide (bitsToNat (fstWord ((binSearchModProg M k).runLoop (countGeOracle M) x
      (b + 1) (pairWord (natToBits (b + 1) 0) (natToBits (b + 1) (2 ^ b))))) % k ≠ 0) = _
    rw [hloop]
  rw [hfinal]
  apply Bool.eq_iff_iff.mpr
  rw [hM x, decide_eq_true_eq]
  constructor
  · intro hnd hmod
    exact hnd (Nat.dvd_of_mod_eq_zero hmod)
  · intro hnd hdiv
    exact hnd (Nat.mod_eq_zero_of_dvd hdiv)

/-- Tagged disjoint union `L_0 ⊕ L_1 ⊕ ⋯ ⊕ L_{s-1}` over a finite list of languages `Ls`,
decoding the slice index `i = bitsToNat (fstWord z)` and evaluating `Ls[i] (sndWord z)`. -/
def taggedJoin (Ls : List Lang) : Lang :=
  fun z =>
    match Ls[bitsToNat (fstWord z)]? with
    | some K => K (sndWord z)
    | none => false

/-- Concrete `PolyOracleProg` computing the disjunction `∃ i < s, O (tagWord w i x) = true`
in `s` non-adaptive oracle queries (`0 < s`). -/
def taggedDisjOracleProg (w s : ℕ) (hs : 0 < s) : PolyOracleProg where
  rounds := PolyBound.const s hs
  init := PolyTransducer.tagDisjInit w
  queryFn := PolyTransducer.tagDisjQuery w
  stepFn := PolyTransducer.tagDisjStep w
  acceptFn := DWordProg.mapInput
    (PolyTransducer.comp PolyTransducer.snd PolyTransducer.snd)
    DWordProg.anyBitTrue

/-- Exact loop invariant for `taggedDisjOracleProg w s hs`: running `r` steps starting from
`(idx = k, acc = b)` with `k + r < 2 ^ w` sets the final accumulator bit to
`b || ∃ j < r, O (tagWord w (k + j) x) = true`. -/
private theorem taggedDisjOracleProg_loop_spec (w s : ℕ) (hs : 0 < s) (O : Lang) (x : Word) :
    ∀ (r k : ℕ) (acc : Bool), k + r < 2 ^ w →
      (((sndWord ((taggedDisjOracleProg w s hs).runLoop O x r
          (pairWord (natToBits w k) [acc]))).any id = true) ↔
        (acc = true ∨ ∃ j < r, O (tagWord w (k + j) x) = true))
  | 0, k, acc, _ => by
    simp [PolyOracleProg.runLoop]
  | r + 1, k, acc, hlt => by
    have hq : (taggedDisjOracleProg w s hs).queryFn = PolyTransducer.tagDisjQuery w := rfl
    have hst : (taggedDisjOracleProg w s hs).stepFn = PolyTransducer.tagDisjStep w := rfl
    simp only [PolyOracleProg.runLoop, hq, hst, PolyTransducer.eval,
      fstWord_pairWord, sndWord_pairWord, List.headD_cons]
    have hk_lt : k < 2 ^ w := by omega
    have hk_val : bitsToNat (natToBits w k) = k := bitsToNat_natToBits_of_lt hk_lt
    rw [hk_val]
    have hrec := taggedDisjOracleProg_loop_spec w s hs O x r (k + 1)
      (acc || O (tagWord w k x)) (by omega)
    rw [hrec]
    simp only [Bool.or_eq_true]
    constructor
    · rintro ((hacc | h0) | ⟨j, hj, hOj⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨0, Nat.succ_pos r, by simpa using h0⟩
      · exact Or.inr ⟨j + 1, Nat.succ_lt_succ hj, by
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using hOj⟩
    · rintro (hacc | ⟨j, hj, hOj⟩)
      · exact Or.inl (Or.inl hacc)
      · cases j with
        | zero => exact Or.inl (Or.inr (by simpa using hOj))
        | succ j =>
          exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hj, by
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using hOj⟩

/-- **Composite Modulus Prime-Oracle Decomposition (`bgh90_modk_composite_prime_oracle_decomp`):**
For every modulus `k ≥ 2` and every `L ∈ Mod_k P`, there is an explicit finite list of prime-slice
languages `Ls : List (ℕ × Lang)` (one per distinct prime factor `p ∣ k`) such that every slice
`(p, K) ∈ Ls` satisfies `p.Prime ∧ p ∣ k ∧ InModKP p K` and `L ∈ P^{⨁ K}` via
`taggedDisjOracleProg`. -/
theorem bgh90_modk_composite_prime_oracle_decomp {k : ℕ} (hk : 2 ≤ k) {L : Lang}
    (hL : InModKP k L) :
    ∃ Ls : List (ℕ × Lang),
      (∀ entry ∈ Ls, entry.1.Prime ∧ entry.1 ∣ k ∧ InModKP entry.1 entry.2) ∧
      (∀ x : Word, L x = true ↔ ∃ entry ∈ Ls, entry.2 x = true) ∧
      InPOracle (taggedJoin (Ls.map Prod.snd)) L := by
  rcases hL with ⟨M, hM⟩
  have hk0 : k ≠ 0 := by omega
  let ps : List ℕ := k.primeFactors.toList
  have hps_pos : 0 < ps.length := by
    have hmin : k.minFac ∈ k.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd k, hk0⟩
    have hmem : k.minFac ∈ ps := Finset.mem_toList.mpr hmin
    exact List.length_pos_of_mem hmem
  let sliceLang : ℕ → Lang := fun p x => decide (¬ (p ^ (k.factorization p) ∣ accCount M x))
  let Ls : List (ℕ × Lang) := ps.map (fun p => (p, sliceLang p))
  have hLs_len : Ls.length = ps.length := List.length_map ..
  have hLs_pos : 0 < Ls.length := by rw [hLs_len]; exact hps_pos
  have hSlices : ∀ entry ∈ Ls, entry.1.Prime ∧ entry.1 ∣ k ∧ InModKP entry.1 entry.2 := by
    intro entry hentry
    rcases List.mem_map.mp hentry with ⟨p, hp, rfl⟩
    have hp_mem : p ∈ k.primeFactors := Finset.mem_toList.mp hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd : p ∣ k := Nat.dvd_of_mem_primeFactors hp_mem
    have hr_pos : 1 ≤ k.factorization p := (hpp.dvd_iff_one_le_factorization hk0).mp hpdvd
    have hpr : InModKP (p ^ (k.factorization p)) (sliceLang p) :=
      ⟨M, fun x => by simp [sliceLang]⟩
    exact ⟨hpp, hpdvd, (bgh90_mod_prime_power_eq_mod_prime hpp hr_pos (sliceLang p)).mp hpr⟩
  have hDisj : ∀ x : Word, L x = true ↔ ∃ entry ∈ Ls, entry.2 x = true := by
    intro x
    rw [hM x, dvd_iff_forall_prime_pow_dvd hk0 (accCount M x)]
    simp only [not_forall, Ls, List.mem_map, sliceLang]
    constructor
    · rintro ⟨p, hp, hnd⟩
      exact ⟨(p, _), ⟨p, Finset.mem_toList.mpr hp, rfl⟩, by simpa using hnd⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, hnd⟩
      exact ⟨p, Finset.mem_toList.mp hp, by simpa using hnd⟩
  refine ⟨Ls, hSlices, hDisj, taggedDisjOracleProg Ls.length Ls.length hLs_pos, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [hDisj x]
  simp only [PolyOracleProg.eval, taggedDisjOracleProg, PolyBound.const_eval, PolyTransducer.eval,
    DWordProg.eval, sndWord_pairWord]
  have hlt : 0 + Ls.length < 2 ^ Ls.length := by
    simpa using Nat.lt_two_pow_self (n := Ls.length)
  have hloop := taggedDisjOracleProg_loop_spec Ls.length Ls.length hLs_pos
    (taggedJoin (Ls.map Prod.snd)) x Ls.length 0 false hlt
  change (∃ entry ∈ Ls, entry.2 x = true) ↔
    (sndWord ((taggedDisjOracleProg Ls.length Ls.length hLs_pos).runLoop
      (taggedJoin (Ls.map Prod.snd)) x Ls.length
      (pairWord (natToBits Ls.length 0) [false]))).any id = true
  rw [hloop]
  simp only [Bool.false_eq_true, false_or, Nat.zero_add]
  constructor
  · rintro ⟨entry, hentry, hEx⟩
    rcases List.mem_iff_getElem.mp hentry with ⟨i, hi, rfl⟩
    refine ⟨i, hi, ?_⟩
    have hi_lt : i < 2 ^ Ls.length :=
      Nat.lt_trans hi (Nat.lt_two_pow_self (n := Ls.length))
    simp only [taggedJoin, tagWord, fstWord_pairWord, sndWord_pairWord,
      bitsToNat_natToBits_of_lt hi_lt]
    have hget : (Ls.map Prod.snd)[i]? = some Ls[i].2 := by
      simp [hi]
    rw [hget]
    exact hEx
  · rintro ⟨i, hi, hOx⟩
    have hi_lt : i < 2 ^ Ls.length :=
      Nat.lt_trans hi (Nat.lt_two_pow_self (n := Ls.length))
    simp only [taggedJoin, tagWord, fstWord_pairWord, sndWord_pairWord,
      bitsToNat_natToBits_of_lt hi_lt] at hOx
    have hget : (Ls.map Prod.snd)[i]? = some Ls[i].2 := by
      simp [hi]
    rw [hget] at hOx
    exact ⟨Ls[i], List.getElem_mem hi, hOx⟩

/-- **Flagship Theorem 3 (`bgh90_mod_k_and_pp_oracle_bounds`):**
Unites:
1. `Mod_k P ⊆ P^{PP}` for every `k ≥ 2` (in particular `UP ⊆ FewP ⊆ ⊕P ⊆ P^{PP}`),
2. Composite-modulus prime-oracle decomposition `Mod_k P ⊆ P^{Mod_{p₁} P ⊕ ⋯ ⊕ Mod_{p_s} P}`,
3. Exact threshold/equality inclusions `NP ⊆ PP`, `NP ⊆ co-C_=P`, `coNP ⊆ C_=P`, and `C_=P ⊆ PP`. -/
theorem bgh90_mod_k_and_pp_oracle_bounds :
    (∀ k, 2 ≤ k → ∀ L, InModKP k L → ∃ O, InPP O ∧ InPOracle O L) ∧
    (∀ L, InParityP L → ∃ O, InPP O ∧ InPOracle O L) ∧
    (∀ k, 2 ≤ k → ∀ L, InModKP k L →
      ∃ Ls : List (ℕ × Lang),
        (∀ entry ∈ Ls, entry.1.Prime ∧ entry.1 ∣ k ∧ InModKP entry.1 entry.2) ∧
        (∀ x : Word, L x = true ↔ ∃ entry ∈ Ls, entry.2 x = true) ∧
        InPOracle (taggedJoin (Ls.map Prod.snd)) L) ∧
    (∀ L, InNP L → InPP L) ∧
    (∀ L, InNP L → InCoCeqP L) ∧
    (∀ L, InCoNP L → InCeqP L) ∧
    (∀ L, InCeqP L → InPP L) :=
  ⟨fun _ hk _ h => bgh90_modk_subset_p_pp hk h,
   fun L h => bgh90_modk_subset_p_pp (le_refl 2) ((inParityP_iff_inModKP_two L).mp h),
   fun _ hk _ h => bgh90_modk_composite_prime_oracle_decomp hk h,
   fun _ h => inNP_subset_inPP h,
   fun _ h => inNP_subset_inCoCeqP h,
   fun _ h => inCoNP_subset_inCeqP h,
   fun _ h => bgh90_ceqp_subset_pp h⟩

end PNP.BGH90
