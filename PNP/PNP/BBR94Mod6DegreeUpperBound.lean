/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CompositeModulusPolynomialCore
import Mathlib.Data.Nat.Log

/-!
# Barrington–Beigel–Rudich (`1994`) `O(n^{1/r})` Weak-Degree Polynomials Modulo Composite `m`

This module formalizes the composite-modulus polynomial degree collapse of Barrington, Beigel,
and Rudich (*Comput. Complex.* 4(4):367–382, 1994, *"Representing Boolean functions as
polynomials modulo composite numbers"*): whereas every prime `p` and prime power `p ^ k`
requires linear weak-representation degree `Ω(n)` for `OR_n` (proved in
`PNP.CompositeModulusPolynomialCore`), any composite modulus `M = p_1 ⋯ p_r` divisible by
`r ≥ 2` distinct primes collapses the weak-representation degree of `OR_n` to `O(n^{1/r})` —
specifically `≤ 3 · ⌊√n⌋` modulo `6 = 2 · 3` and `≤ 5 · ⌊n^{1/3}⌋` modulo `30 = 2 · 3 · 5`.

## Related Mechanizations & Scope

Constructively credits external Lean 4 prior art in `cslib-community/cslib-frontier`
(`Circuit/Boolean/Smolensky*`, `ApproximateDegree/*`) and `open-goat/pequalnp-proofs`
(`ProofComplexity/*`). This file constructs the exact BBR94 prime-power divisibility polynomials
over `ZMod p` (both the Pascal binomial form and the factored Lucas digit-product form, proved
coefficient-by-coefficient identical), the general `r`-prime CRT lift achieving `O(n^{1/r})`
weak degree, the explicit `m = 6` (`≤ 3 √n`) and `m = 30` (`≤ 5 n^{1/3}`) polynomials, the
matching `Ω(n^{1/r})` lower bound for symmetric elementary-basis weak representations, and
explicit algebraic witnesses of why prime-field Razborov–Smolensky arguments fail at `ZMod 6`.

## Main Components

1. **Exact Prime-Power Divisibility Polynomials Over `ZMod p` (`Section 1`):**
   - `primePowDivPoly p a n` (degree `≤ p ^ a - 1`) and `bbr94LucasProdPoly p a n`
     (`∏_{j < a} (1 - e_{p^j}(x)^{p - 1})`, degree `≤ p ^ a - 1`), both evaluating to
     `[p ^ a ∣ hw(x)]` over `ZMod p` and proved identical via `multilinear_unique_of_evalBool_eq`.
2. **Computable `r`-th Floor Root & General `r`-Prime CRT Radix-Block Construction (`Section 2`):**
   - `natFloorRoot r n` with `(natFloorRoot r n) ^ r ≤ n < (natFloorRoot r n + 1) ^ r`.
   - `crtIdempotent`, `liftZModPoly`, and `bbr94GeneralPoly` combining `r` distinct primes
     `ps = [p_1, …, p_r]` into a `WeakRepMod ps.prod n (orFin n)` polynomial of degree
     `≤ p_max * natFloorRoot r n`.
   - Concrete specializations:
     - `bbr94Mod6Poly` & `bbr94_weakRep_or_mod6_sqrt_deg` (`≤ 3 * Nat.sqrt n` mod `6`),
     - `bbr94Mod30Poly` & `bbr94_weakRep_or_mod30_cubeRoot_deg` (`≤ 5 * natFloorRoot 3 n` mod `30`).
3. **Matching Symmetric Lower Bound, Asymptotic Separations, & `ZMod 6` Obstructions (`Section 3`):**
   - `bbr94_symmetric_weakRep_lower_bound`: any symmetric elementary-basis weak rep of `OR_n`
     modulo squarefree `M = p_1 ⋯ p_r` of degree `≤ d` satisfies `n < M * (d + 1) ^ r`.
   - `primePow_vs_mod6_strict_degree_separation` and `mod6_vs_mod30_strict_degree_separation`.
   - `zmod6_smolensky_obstruction_witnesses`: zero divisors, Fermat breakdown, and weak-vs-strong
     separation `deg(P_weak) ≤ 3 √n < n = deg(P_strong)` at `m = 6`.
-/

namespace PNP.BBR94Mod6DegreeUpperBound

open PNP.ModularBoundedArith
open PNP.CompositeModulusPolynomialCore
open scoped BigOperators

/-! ## Section 1: Exact Prime-Power Divisibility Polynomials Over `ZMod p` -/

/-- Exact prime-power divisibility polynomial over `ZMod p`:
`e_{p^a - 1}(x_1, …, x_n, 1, …, 1)` of degree `≤ p^a - 1`, evaluating to `1` iff `p^a ∣ hw(x)`
and `0` otherwise. -/
def primePowDivPoly (p a n : Nat) : ZModMLPoly p n :=
  elemSymPoly (p ^ a - 1)
    ((List.finRange n).map MultilinearPoly.var ++
      List.replicate (p ^ a - 1) (MultilinearPoly.const 1))

/-- `primePowDivPoly p a n` has degree at most `p ^ a - 1`. -/
theorem primePowDivPoly_degLe (p a n : Nat) : (primePowDivPoly p a n).degLe (p ^ a - 1) := by
  have h := degLe_elemSymPoly (R := ZMod p) (d := 1) (p ^ a - 1)
    ((List.finRange n).map MultilinearPoly.var ++
      List.replicate (p ^ a - 1) (MultilinearPoly.const 1)) (fun Q hQ => by
        rcases List.mem_append.mp hQ with h1 | h2
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
          exact MultilinearPoly.degLe_var i
        · rw [List.eq_of_mem_replicate h2]
          exact MultilinearPoly.degLe_mono (MultilinearPoly.degLe_const 1) (Nat.zero_le 1))
  simpa [primePowDivPoly] using h

/-- Exact evaluation of `primePowDivPoly p a n` for any prime `p`:
returns `1` iff `p ^ a ∣ hammingWeightBool x`, else `0`. -/
theorem primePowDivPoly_evalBool {p : Nat} [Fact p.Prime] (a n : Nat) (x : Fin n → Bool) :
    (primePowDivPoly p a n).evalBool x = if p ^ a ∣ hammingWeightBool x then 1 else 0 := by
  let Ps : List (MultilinearPoly (ZMod p) n) :=
    (List.finRange n).map MultilinearPoly.var ++
      List.replicate (p ^ a - 1) (MultilinearPoly.const 1)
  let bs : List Bool := (List.finRange n).map x ++ List.replicate (p ^ a - 1) true
  have hlen : bs.length = Ps.length := by simp [bs, Ps]
  have hmatch : ∀ (j : Nat) (hj : j < Ps.length),
      (Ps[j]'hj).eval (MultilinearPoly.boolVecToRing x) =
        MultilinearPoly.boolToRing (bs[j]'(hlen.symm ▸ hj)) := by
    intro j hj
    dsimp only [Ps, bs]
    by_cases hj1 : j < n
    · have h1 : j < ((List.finRange n).map (MultilinearPoly.var (R := ZMod p))).length := by
        simpa using hj1
      have h2 : j < ((List.finRange n).map x).length := by simpa using hj1
      rw [List.getElem_append_left h1, List.getElem_append_left h2]
      simp [List.getElem_map, List.getElem_finRange, MultilinearPoly.boolVecToRing]
    · have hge1 : ((List.finRange n).map (MultilinearPoly.var (R := ZMod p))).length ≤ j := by
        simp; omega
      have hge2 : ((List.finRange n).map x).length ≤ j := by simp; omega
      rw [List.getElem_append_right hge1, List.getElem_append_right hge2,
        List.getElem_replicate, List.getElem_replicate]
      simp [MultilinearPoly.boolToRing]
  have hev := eval_elemSymPoly_bool (R := ZMod p) x Ps bs (p ^ a - 1) hlen hmatch
  have hcnt_vars : ((List.finRange n).map x).countP id = hammingWeightBool x := by
    dsimp only [hammingWeightBool]
    rw [List.countP_map, List.countP_eq_length_filter]
    have hnd : ((List.finRange n).filter (id ∘ x)).Nodup := (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext i; simp
  have hcnt : bs.countP id = hammingWeightBool x + (p ^ a - 1) := by
    dsimp only [bs]
    rw [List.countP_append, hcnt_vars, List.countP_replicate]
    simp
  rw [hcnt, lucas_choose_add_primePow_sub_one a] at hev
  exact hev

/-- Complement polynomial `1 - primePowDivPoly p a n` over `ZMod p`, evaluating to `0` iff
`p ^ a ∣ hw(x)` and `1` otherwise, of degree `≤ p ^ a - 1`. -/
def primePowNonDivPoly (p a n : Nat) : ZModMLPoly p n :=
  MultilinearPoly.compl (primePowDivPoly p a n)

/-- `primePowNonDivPoly p a n` has degree at most `p ^ a - 1`. -/
theorem primePowNonDivPoly_degLe (p a n : Nat) : (primePowNonDivPoly p a n).degLe (p ^ a - 1) :=
  MultilinearPoly.degLe_compl (primePowDivPoly_degLe p a n)

/-- Exact evaluation of `primePowNonDivPoly p a n` for prime `p`. -/
theorem primePowNonDivPoly_evalBool {p : Nat} [Fact p.Prime] (a n : Nat) (x : Fin n → Bool) :
    (primePowNonDivPoly p a n).evalBool x = if p ^ a ∣ hammingWeightBool x then 0 else 1 := by
  dsimp only [ZModMLPoly.evalBool, primePowNonDivPoly]
  rw [MultilinearPoly.eval_compl]
  change 1 - (primePowDivPoly p a n).evalBool x = _
  rw [primePowDivPoly_evalBool]
  split_ifs <;> ring

/-- Classic BBR94 factored Lucas digit-product polynomial over `ZMod p`:
`∏_{j < a} (1 - e_{p^j}(x)^{p - 1})`. -/
def bbr94LucasProdPoly (p a n : Nat) : ZModMLPoly p n :=
  MultilinearPoly.prod01List ((List.range a).map fun j =>
    MultilinearPoly.compl (MultilinearPoly.pow01 (stdElemSym p n (p ^ j)) (p - 1)))

private theorem degLe_prod01List_sum {R : Type*} [CommRing R] {n : Nat} :
    ∀ (Ps : List (MultilinearPoly R n)) (ds : List Nat) (hlen : ds.length = Ps.length),
      (∀ (j : Nat) (hj : j < Ps.length), (Ps[j]'hj).degLe (ds[j]'(hlen.symm ▸ hj))) →
      (MultilinearPoly.prod01List Ps).degLe ds.sum
  | [], [], _, _ => by simpa [MultilinearPoly.prod01List] using MultilinearPoly.degLe_const (n := n) (1 : R)
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | P :: Ps, d :: ds, hlen, hdeg => by
      have hlen' : ds.length = Ps.length := by simpa using hlen
      have hP : P.degLe d := hdeg 0 (Nat.zero_lt_succ _)
      have hPs : (MultilinearPoly.prod01List Ps).degLe ds.sum :=
        degLe_prod01List_sum Ps ds hlen' fun j hj => hdeg (j + 1) (Nat.succ_lt_succ hj)
      simpa [MultilinearPoly.prod01List, List.sum_cons] using MultilinearPoly.degLe_mul01 hP hPs

private theorem sum_range_geometric_pred (p : Nat) (hp : 1 ≤ p) :
    ∀ a : Nat, ((List.range a).map fun j => (p - 1) * p ^ j).sum = p ^ a - 1
  | 0 => by simp
  | a + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        sum_range_geometric_pred p hp a]
      have hpa : 1 ≤ p ^ a := Nat.pow_pos hp
      have hmul : (p - 1) * p ^ a + p ^ a = p * p ^ a := by
        rw [Nat.sub_mul, Nat.one_mul]
        have hle : p ^ a ≤ p * p ^ a := Nat.le_mul_of_pos_left (p ^ a) hp
        omega
      rw [Nat.pow_succ, Nat.mul_comm (p ^ a) p]
      omega

/-- `bbr94LucasProdPoly p a n` has exact degree bound `≤ p ^ a - 1`. -/
theorem bbr94LucasProdPoly_degLe {p : Nat} [Fact p.Prime] (a n : Nat) :
    (bbr94LucasProdPoly p a n).degLe (p ^ a - 1) := by
  have hp : p.Prime := Fact.out
  let Ps := (List.range a).map fun j =>
    MultilinearPoly.compl (MultilinearPoly.pow01 (stdElemSym p n (p ^ j)) (p - 1))
  let ds := (List.range a).map fun j => (p - 1) * p ^ j
  have hlen : ds.length = Ps.length := by simp [ds, Ps]
  have hsum : ds.sum = p ^ a - 1 := sum_range_geometric_pred p hp.pos a
  rw [← hsum]
  refine degLe_prod01List_sum Ps ds hlen fun j hj => ?_
  have hja : j < a := by simpa [Ps] using hj
  simp only [Ps, ds, List.getElem_map, List.getElem_range]
  exact MultilinearPoly.degLe_compl (MultilinearPoly.degLe_pow01 (stdElemSym_degLe p n (p ^ j)) (p - 1))

private theorem dvd_primePow_iff_digits_zero {p : Nat} (hp : 1 ≤ p) :
    ∀ (a s : Nat), p ^ a ∣ s ↔ ∀ j < a, (s / p ^ j) % p = 0
  | 0, s => by simp
  | a + 1, s => by
      constructor
      · intro hdvd j hj
        obtain ⟨k, rfl⟩ := hdvd
        have hlt : j ≤ a := Nat.lt_succ_iff.mp hj
        have hpow : p ^ (a + 1) = p ^ j * (p * p ^ (a - j)) := by
          rw [← Nat.pow_succ', ← pow_add]
          congr 1; omega
        rw [hpow, Nat.mul_assoc, Nat.mul_div_right _ (Nat.pow_pos hp),
          Nat.mul_assoc, Nat.mul_mod_right]
      · intro hall
        have h0 : s % p = 0 := by
          have := hall 0 (Nat.zero_lt_succ a)
          simpa using this
        have hsub : ∀ j < a, ((s / p) / p ^ j) % p = 0 := fun j hj => by
          have h1 := hall (j + 1) (Nat.succ_lt_succ hj)
          rwa [Nat.pow_succ, Nat.mul_comm (p ^ j) p, ← Nat.div_div_eq_div_mul] at h1
        have ih := (dvd_primePow_iff_digits_zero hp a (s / p)).mpr hsub
        obtain ⟨k, hk⟩ := ih
        refine ⟨k, ?_⟩
        have hs : s = p * (s / p) := by
          have hdm := Nat.div_add_mod s p
          omega
        rw [hs, hk, Nat.pow_succ, Nat.mul_comm (p ^ a) p, Nat.mul_assoc]

/-- Exact evaluation of `bbr94LucasProdPoly p a n`: returns `1` iff `p ^ a ∣ hw(x)`, else `0`. -/
theorem bbr94LucasProdPoly_evalBool {p : Nat} [Fact p.Prime] (a n : Nat) (x : Fin n → Bool) :
    (bbr94LucasProdPoly p a n).evalBool x = if p ^ a ∣ hammingWeightBool x then 1 else 0 := by
  have hp : p.Prime := Fact.out
  dsimp only [ZModMLPoly.evalBool, bbr94LucasProdPoly]
  rw [MultilinearPoly.eval_prod01List _ (MultilinearPoly.boolVecToRing_idempotent x), List.map_map]
  have hterm : ∀ j : Nat,
      MultilinearPoly.eval
        (MultilinearPoly.compl (MultilinearPoly.pow01 (stdElemSym p n (p ^ j)) (p - 1)))
        (MultilinearPoly.boolVecToRing x) =
      if (hammingWeightBool x / p ^ j) % p = 0 then (1 : ZMod p) else 0 := by
    intro j
    rw [MultilinearPoly.eval_compl,
      MultilinearPoly.eval_pow01 _ _ (MultilinearPoly.boolVecToRing_idempotent x)]
    change 1 - ((stdElemSym p n (p ^ j)).evalBool x) ^ (p - 1) = _
    rw [stdElemSym_evalBool, lucas_choose_primePow_digit]
    have hlt : (hammingWeightBool x / p ^ j) % p < p := Nat.mod_lt _ hp.pos
    by_cases hz : (hammingWeightBool x / p ^ j) % p = 0
    · simp only [hz, Nat.cast_zero, ↓reduceIte, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt), sub_zero]
    · have hne : (((hammingWeightBool x / p ^ j) % p : Nat) : ZMod p) ≠ 0 := by
        intro hc
        have hdvd := (ZMod.natCast_eq_zero_iff _ p).mp hc
        exact hz (Nat.eq_zero_of_dvd_of_lt hdvd hlt)
      rw [ZMod.pow_card_sub_one_eq_one hne, sub_self]
      simp [hz]
  have hmap : ((List.range a).map
      ((fun P => MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x)) ∘
        fun j => MultilinearPoly.compl (MultilinearPoly.pow01 (stdElemSym p n (p ^ j)) (p - 1)))) =
      (List.range a).map fun j =>
        if (hammingWeightBool x / p ^ j) % p = 0 then (1 : ZMod p) else 0 :=
    List.map_congr_left fun j _ => hterm j
  rw [hmap]
  by_cases hdvd : p ^ a ∣ hammingWeightBool x
  · simp only [hdvd, ↓reduceIte]
    have hall := (dvd_primePow_iff_digits_zero hp.pos a (hammingWeightBool x)).mp hdvd
    exact List.prod_eq_one fun v hv => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      simp [hall j (List.mem_range.mp hj)]
  · simp only [hdvd, ↓reduceIte]
    have hnot : ¬ ∀ j < a, (hammingWeightBool x / p ^ j) % p = 0 :=
      fun hall => hdvd ((dvd_primePow_iff_digits_zero hp.pos a (hammingWeightBool x)).mpr hall)
    push Not at hnot
    obtain ⟨j, hj, hne⟩ := hnot
    have h0mem : (0 : ZMod p) ∈ (List.range a).map fun i =>
        if (hammingWeightBool x / p ^ i) % p = 0 then (1 : ZMod p) else 0 :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, by simp [hne]⟩
    exact List.prod_eq_zero h0mem

/-- Coefficient-by-coefficient identity: the factored BBR94 Lucas digit-product polynomial and
the Pascal binomial divisibility polynomial are literally identical in `ZModMLPoly p n`. -/
theorem bbr94LucasProdPoly_eq_primePowDivPoly {p : Nat} [Fact p.Prime] (a n : Nat) :
    bbr94LucasProdPoly p a n = primePowDivPoly p a n := by
  refine multilinear_unique_of_evalBool_eq fun x => ?_
  change (bbr94LucasProdPoly p a n).evalBool x = (primePowDivPoly p a n).evalBool x
  rw [bbr94LucasProdPoly_evalBool, primePowDivPoly_evalBool]

/-! ## Section 2: Computable `r`-th Root & General `r`-Prime CRT Radix-Block Construction -/

private def natFloorRootAux (r n : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
      if lo + 1 < hi then
        let mid := (lo + hi) / 2
        if mid ^ r ≤ n then natFloorRootAux r n fuel mid hi
        else natFloorRootAux r n fuel lo mid
      else lo

private theorem natFloorRootAux_spec (r n : Nat) :
    ∀ (fuel lo hi : Nat),
      hi - lo ≤ fuel + 1 → lo ^ r ≤ n → n < hi ^ r →
      (natFloorRootAux r n fuel lo hi) ^ r ≤ n ∧
        n < (natFloorRootAux r n fuel lo hi + 1) ^ r
  | 0, lo, hi, hgap, hlo, hhi => by
      dsimp only [natFloorRootAux]
      have hle : hi ≤ lo + 1 := by omega
      have hge : lo < hi := by
        by_contra h
        have hle' : hi ≤ lo := Nat.le_of_not_lt h
        have hpow : hi ^ r ≤ lo ^ r := Nat.pow_le_pow_left hle' r
        omega
      have heq : hi = lo + 1 := by omega
      rw [heq] at hhi
      exact ⟨hlo, hhi⟩
  | fuel + 1, lo, hi, hgap, hlo, hhi => by
      dsimp only [natFloorRootAux]
      by_cases hlt : lo + 1 < hi
      · simp only [hlt, ↓reduceIte]
        by_cases hmid : ((lo + hi) / 2) ^ r ≤ n
        · simp only [hmid, ↓reduceIte]
          exact natFloorRootAux_spec r n fuel ((lo + hi) / 2) hi (by omega) hmid hhi
        · simp only [hmid, ↓reduceIte]
          exact natFloorRootAux_spec r n fuel lo ((lo + hi) / 2) (by omega) hlo
            (Nat.lt_of_not_ge hmid)
      · simp only [hlt, ↓reduceIte]
        have hge : lo < hi := by
          by_contra h
          have hle' : hi ≤ lo := Nat.le_of_not_lt h
          have hpow : hi ^ r ≤ lo ^ r := Nat.pow_le_pow_left hle' r
          omega
        have heq : hi = lo + 1 := by omega
        rw [heq] at hhi
        exact ⟨hlo, hhi⟩

/-- Computable exact integer `r`-th floor root `⌊n^{1/r}⌋` via binary search (`0` when `r = 0`). -/
def natFloorRoot (r n : Nat) : Nat :=
  if r = 0 then 0 else natFloorRootAux r n n 0 (n + 1)

/-- Exact characterization of `natFloorRoot r n` for every `r ≥ 1`:
`(natFloorRoot r n) ^ r ≤ n < (natFloorRoot r n + 1) ^ r`. -/
theorem natFloorRoot_spec {r : Nat} (hr : 1 ≤ r) (n : Nat) :
    (natFloorRoot r n) ^ r ≤ n ∧ n < (natFloorRoot r n + 1) ^ r := by
  have hr0 : r ≠ 0 := by omega
  dsimp only [natFloorRoot]
  simp only [hr0, ↓reduceIte]
  refine natFloorRootAux_spec r n n 0 (n + 1) (by omega) ?_ ?_
  · rw [Nat.zero_pow (by omega)]; exact Nat.zero_le n
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow hr0 (n + 1))

/-- For `r = 2`, `natFloorRoot 2 n` agrees identically with `Nat.sqrt n`. -/
theorem natFloorRoot_two_eq_sqrt (n : Nat) : natFloorRoot 2 n = Nat.sqrt n := by
  obtain ⟨hlo, hhi⟩ := natFloorRoot_spec (r := 2) (by decide) n
  have hs_lo : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hs_hi : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  rw [Nat.pow_two] at hlo hhi
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : natFloorRoot 2 n + 1 ≤ Nat.sqrt n := hlt
    have hm : (natFloorRoot 2 n + 1) * (natFloorRoot 2 n + 1) ≤ Nat.sqrt n * Nat.sqrt n :=
      Nat.mul_le_mul hle hle
    omega
  · have hle : Nat.sqrt n + 1 ≤ natFloorRoot 2 n := hgt
    have hm : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ natFloorRoot 2 n * natFloorRoot 2 n :=
      Nat.mul_le_mul hle hle
    omega

/-- Coefficient lift of a `ZMod p` multilinear polynomial to `ZMod M` via canonical
representatives `(P S).val`. -/
def liftZModPoly (p M n : Nat) (P : ZModMLPoly p n) : ZModMLPoly M n :=
  fun S => ((P S).val : ZMod M)

/-- `liftZModPoly` preserves every degree bound `degLe D`. -/
theorem degLe_liftZModPoly {p M n D : Nat} {P : ZModMLPoly p n} (hP : P.degLe D) :
    (liftZModPoly p M n P).degLe D := by
  intro S hS
  dsimp only [liftZModPoly]
  rw [hP S hS, ZMod.val_zero, Nat.cast_zero]

/-- Reducing `liftZModPoly p M n P` back modulo `p` (for `p ∣ M`, `0 < p`) recovers `P`
identically. -/
theorem mapRingHom_castHom_liftZModPoly {p M n : Nat} (hp : 0 < p) (hdvd : p ∣ M)
    (P : ZModMLPoly p n) :
    MultilinearPoly.mapRingHom (ZMod.castHom hdvd (ZMod p)) (liftZModPoly p M n P) = P := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  funext S
  dsimp only [MultilinearPoly.mapRingHom, liftZModPoly]
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- CRT idempotent `e_p ∈ ZMod M` for a prime factor `p` of a squarefree modulus `M`:
satisfies `e_p ≡ 1 (mod p)` and `e_p ≡ 0 (mod q)` for every other prime factor `q ∣ (M / p)`. -/
def crtIdempotent (p M : Nat) : ZMod M :=
  let mp := M / p
  let invMp : ZMod p := ((mp : ZMod p)⁻¹)
  ((invMp.val * mp : Nat) : ZMod M)

private theorem prime_coprime_prod_of_not_mem {p : Nat} (hp : p.Prime) :
    ∀ {qs : List Nat}, (∀ q ∈ qs, q.Prime) → p ∉ qs → Nat.Coprime p qs.prod
  | [], _, _ => Nat.coprime_one_right p
  | q :: qs, hq, hnot => by
      have hne : p ≠ q := fun h => hnot (h ▸ List.mem_cons_self)
      have hq_pr : q.Prime := hq q List.mem_cons_self
      have hcop1 : Nat.Coprime p q := (Nat.coprime_primes hp hq_pr).mpr hne
      have hcop2 : Nat.Coprime p qs.prod :=
        prime_coprime_prod_of_not_mem hp (fun x hx => hq x (List.mem_cons_of_mem _ hx))
          (fun hm => hnot (List.mem_cons_of_mem _ hm))
      rw [List.prod_cons]
      exact Nat.Coprime.mul_right hcop1 hcop2

private theorem list_prod_div_mem {p : Nat} (hp : 0 < p) :
    ∀ {ps : List Nat}, p ∈ ps → ps.Nodup → (∀ q ∈ ps, q.Prime) →
      p * (ps.prod / p) = ps.prod ∧
      Nat.Coprime p (ps.prod / p) ∧
      (∀ q ∈ ps, q ≠ p → q ∣ ps.prod / p)
  | [], hmem, _, _ => by cases hmem
  | x :: xs, hmem, hnd, hpr => by
      have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hxs_pr : ∀ q ∈ xs, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
      rcases List.mem_cons.mp hmem with rfl | htail
      · have hdiv : (p :: xs).prod / p = xs.prod := by
          rw [List.prod_cons, Nat.mul_div_right _ hp]
        rw [hdiv]
        refine ⟨by rw [List.prod_cons], prime_coprime_prod_of_not_mem (hpr p List.mem_cons_self) hxs_pr hx_not,
          fun q hq hne => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hqxs
        · exact absurd rfl hne
        · exact List.dvd_prod hqxs
      · obtain ⟨hmul, hcop, hdvd_tail⟩ := list_prod_div_mem hp htail hxs_nd hxs_pr
        have hp_dvd_xs : p ∣ xs.prod := List.dvd_prod htail
        have hdiv : (x :: xs).prod / p = x * (xs.prod / p) := by
          rw [List.prod_cons, Nat.mul_div_assoc x hp_dvd_xs]
        rw [hdiv]
        have hx_ne_p : p ≠ x := fun h => hx_not (h ▸ htail)
        have hcop_px : Nat.Coprime p x :=
          (Nat.coprime_primes (hpr p (List.mem_cons_of_mem _ htail)) (hpr x List.mem_cons_self)).mpr hx_ne_p
        refine ⟨by rw [List.prod_cons, ← Nat.mul_assoc, Nat.mul_comm p x, Nat.mul_assoc, hmul],
          Nat.Coprime.mul_right hcop_px hcop, fun q hq hne => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hqxs
        · exact dvd_mul_right q _
        · exact dvd_mul_of_dvd_right (hdvd_tail q hqxs hne) x

/-- `crtIdempotent p ps.prod` reduces to `1` modulo `p`. -/
theorem crtIdempotent_cast_self {ps : List Nat} {p : Nat}
    (hmem : p ∈ ps) (hnd : ps.Nodup) (hpr : ∀ q ∈ ps, q.Prime) (hdvd : p ∣ ps.prod) :
    ZMod.castHom hdvd (ZMod p) (crtIdempotent p ps.prod) = 1 := by
  have hp : p.Prime := hpr p hmem
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, hcop, _⟩ := list_prod_div_mem hp.pos hmem hnd hpr
  dsimp only [crtIdempotent]
  rw [map_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
  have hne : ((ps.prod / p : Nat) : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ ps.prod / p := (ZMod.natCast_eq_zero_iff _ p).mp h0
    have hgcd : Nat.gcd p (ps.prod / p) = p := Nat.gcd_eq_left hd
    have h1 : p = 1 := hgcd.symm.trans hcop
    exact hp.ne_one h1
  exact inv_mul_cancel₀ hne

/-- `crtIdempotent p ps.prod` reduces to `0` modulo any distinct `q ∈ ps`. -/
theorem crtIdempotent_cast_ne {ps : List Nat} {p q : Nat}
    (hp_mem : p ∈ ps) (hq_mem : q ∈ ps) (hne : q ≠ p)
    (hnd : ps.Nodup) (hpr : ∀ r ∈ ps, r.Prime) (hdvd : q ∣ ps.prod) :
    ZMod.castHom hdvd (ZMod q) (crtIdempotent p ps.prod) = 0 := by
  have hp : p.Prime := hpr p hp_mem
  obtain ⟨_, _, hdvd_q⟩ := list_prod_div_mem hp.pos hp_mem hnd hpr
  dsimp only [crtIdempotent]
  rw [map_natCast, Nat.cast_mul]
  have hq0 : ((ps.prod / p : Nat) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ q).mpr (hdvd_q q hq_mem hne)
  rw [hq0, mul_zero]

private theorem list_prod_dvd_of_all_prime_dvd {s : Nat} :
    ∀ {ps : List Nat}, ps.Nodup → (∀ p ∈ ps, p.Prime) → (∀ p ∈ ps, p ∣ s) → ps.prod ∣ s
  | [], _, _, _ => by simp
  | p :: qs, hnd, hpr, hdvd => by
      have ⟨hp_not, hqs_nd⟩ := List.nodup_cons.mp hnd
      have hp : p.Prime := hpr p List.mem_cons_self
      have hqs_pr : ∀ q ∈ qs, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
      have h1 : p ∣ s := hdvd p List.mem_cons_self
      have h2 : qs.prod ∣ s :=
        list_prod_dvd_of_all_prime_dvd hqs_nd hqs_pr fun q hq => hdvd q (List.mem_cons_of_mem _ hq)
      have hcop : Nat.Coprime p qs.prod := prime_coprime_prod_of_not_mem hp hqs_pr hp_not
      rw [List.prod_cons]
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h1 h2

private theorem list_prod_primePow_dvd_of_all_dvd {s : Nat} (exps : Nat → Nat) :
    ∀ {ps : List Nat}, ps.Nodup → (∀ p ∈ ps, p.Prime) →
      (∀ p ∈ ps, p ^ exps p ∣ s) → (ps.map fun p => p ^ exps p).prod ∣ s
  | [], _, _, _ => by simp
  | p :: qs, hnd, hpr, hdvd => by
      have ⟨hp_not, hqs_nd⟩ := List.nodup_cons.mp hnd
      have hp : p.Prime := hpr p List.mem_cons_self
      have hqs_pr : ∀ q ∈ qs, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
      have h1 : p ^ exps p ∣ s := hdvd p List.mem_cons_self
      have h2 : (qs.map fun q => q ^ exps q).prod ∣ s :=
        list_prod_primePow_dvd_of_all_dvd exps hqs_nd hqs_pr
          fun q hq => hdvd q (List.mem_cons_of_mem _ hq)
      have hcop_list : ∀ (rs : List Nat), (∀ r ∈ rs, r.Prime) → p ∉ rs →
          Nat.Coprime (p ^ exps p) (rs.map fun r => r ^ exps r).prod := by
        intro rs hrs hnot
        induction rs with
        | nil => simp
        | cons r rs ih =>
            have hne : p ≠ r := fun h => hnot (h ▸ List.mem_cons_self)
            have hcr : Nat.Coprime p r :=
              (Nat.coprime_primes hp (hrs r List.mem_cons_self)).mpr hne
            have hcrp : Nat.Coprime (p ^ exps p) (r ^ exps r) := hcr.pow _ _
            have ih' := ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))
              (fun hm => hnot (List.mem_cons_of_mem _ hm))
            rw [List.map_cons, List.prod_cons]
            exact Nat.Coprime.mul_right hcrp ih'
      rw [List.map_cons, List.prod_cons]
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (hcop_list qs hqs_pr hp_not) h1 h2

/-- **CRT Zero Criterion for Squarefree Products of Distinct Primes:**
an element `z : ZMod ps.prod` vanishes iff its projection to `ZMod p` vanishes for every `p ∈ ps`. -/
theorem zmod_eq_zero_iff_forall_castHom_eq_zero {ps : List Nat}
    (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, p.Prime) (z : ZMod ps.prod) :
    z = 0 ↔ ∀ (p : Nat) (hmem : p ∈ ps),
      ZMod.castHom (List.dvd_prod hmem) (ZMod p) z = 0 := by
  have hprod_pos : 0 < ps.prod := by
    clear z
    induction ps with
    | nil => simp
    | cons p qs ih =>
        rw [List.prod_cons]
        exact Nat.mul_pos (hpr p List.mem_cons_self).pos
          (ih (List.nodup_cons.mp hnd).2 fun q hq => hpr q (List.mem_cons_of_mem _ hq))
  have : NeZero ps.prod := ⟨Nat.ne_of_gt hprod_pos⟩
  constructor
  · intro hz p hmem
    rw [hz, map_zero]
  · intro hall
    have hdvd_all : ∀ p ∈ ps, p ∣ z.val := fun p hmem => by
      have hcast := hall p hmem
      have hval : ((z.val : Nat) : ZMod p) = 0 := by
        have h1 : ZMod.castHom (List.dvd_prod hmem) (ZMod p) ((z.val : Nat) : ZMod ps.prod) = 0 := by
          rwa [ZMod.natCast_zmod_val]
        rwa [map_natCast] at h1
      exact (ZMod.natCast_eq_zero_iff z.val p).mp hval
    have hdvd_prod : ps.prod ∣ z.val := list_prod_dvd_of_all_prime_dvd hnd hpr hdvd_all
    have hz0 : z.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_prod (ZMod.val_lt z)
    rw [← ZMod.natCast_zmod_val z, hz0, Nat.cast_zero]

/-- Sum of a list of multilinear polynomials. -/
def sumPolyList {R : Type*} [CommRing R] {n : Nat} :
    List (MultilinearPoly R n) → MultilinearPoly R n
  | [] => MultilinearPoly.const 0
  | P :: Ps => MultilinearPoly.add P (sumPolyList Ps)

/-- `sumPolyList` preserves uniform degree bounds `degLe D`. -/
theorem degLe_sumPolyList {R : Type*} [CommRing R] {n D : Nat} :
    ∀ Ps : List (MultilinearPoly R n),
      (∀ P ∈ Ps, P.degLe D) → (sumPolyList Ps).degLe D
  | [], _ => MultilinearPoly.degLe_mono (MultilinearPoly.degLe_const 0) (Nat.zero_le D)
  | P :: Ps, h => by
      have h1 := h P List.mem_cons_self
      have h2 := degLe_sumPolyList Ps fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)
      simpa [sumPolyList] using MultilinearPoly.degLe_add h1 h2

/-- Evaluation of `sumPolyList` equals the list sum of evaluations. -/
theorem eval_sumPolyList {R : Type*} [CommRing R] {n : Nat} (x : Fin n → R) :
    ∀ Ps : List (MultilinearPoly R n),
      (sumPolyList Ps).eval x = (Ps.map fun P => P.eval x).sum
  | [] => by simp [sumPolyList]
  | P :: Ps => by
      simp only [sumPolyList, MultilinearPoly.eval_add, List.map_cons, List.sum_cons,
        eval_sumPolyList x Ps]

/-- General `r`-prime BBR94 CRT weak representing polynomial for `OR_n` modulo `M = ps.prod`
using prime-power exponents `exps : Nat → Nat`. -/
def bbr94GeneralPoly (ps : List Nat) (exps : Nat → Nat) (n : Nat) : ZModMLPoly ps.prod n :=
  sumPolyList (ps.map fun p =>
    MultilinearPoly.smul (crtIdempotent p ps.prod)
      (liftZModPoly p ps.prod n (primePowNonDivPoly p (exps p) n)))

/-- Degree bound for `bbr94GeneralPoly`: bounded by `max_{p ∈ ps} (p ^ exps p - 1)`. -/
theorem bbr94GeneralPoly_degLe (ps : List Nat) (exps : Nat → Nat) (n D : Nat)
    (hD : ∀ p ∈ ps, p ^ exps p - 1 ≤ D) :
    (bbr94GeneralPoly ps exps n).degLe D := by
  refine degLe_sumPolyList _ fun Q hQ => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hQ
  exact MultilinearPoly.degLe_smul _
    (MultilinearPoly.degLe_mono (degLe_liftZModPoly (primePowNonDivPoly_degLe p (exps p) n)) (hD p hp))

/-- Projection of `(bbr94GeneralPoly ps exps n).evalBool x` modulo any `q ∈ ps` equals
`(primePowNonDivPoly q (exps q) n).evalBool x`. -/
theorem bbr94GeneralPoly_cast_evalBool {ps : List Nat} (exps : Nat → Nat) (n : Nat)
    (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, p.Prime)
    {q : Nat} (hq_mem : q ∈ ps) (x : Fin n → Bool) :
    ZMod.castHom (List.dvd_prod hq_mem) (ZMod q) ((bbr94GeneralPoly ps exps n).evalBool x) =
      (primePowNonDivPoly q (exps q) n).evalBool x := by
  let f : ZMod ps.prod →+* ZMod q := ZMod.castHom (List.dvd_prod hq_mem) (ZMod q)
  have hcast_term : ∀ p ∈ ps,
      f ((MultilinearPoly.smul (crtIdempotent p ps.prod)
          (liftZModPoly p ps.prod n (primePowNonDivPoly p (exps p) n))).eval
            (MultilinearPoly.boolVecToRing x)) =
        if p = q then (primePowNonDivPoly q (exps q) n).evalBool x else 0 := by
    intro p hp_mem
    rw [MultilinearPoly.eval_smul, map_mul]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte]
      have hid := crtIdempotent_cast_self hq_mem hnd hpr (List.dvd_prod hq_mem)
      dsimp only [f]
      rw [hid, one_mul]
      have hmap := MultilinearPoly.eval_mapRingHom (ZMod.castHom (List.dvd_prod hq_mem) (ZMod p))
        (liftZModPoly p ps.prod n (primePowNonDivPoly p (exps p) n))
        (MultilinearPoly.boolVecToRing x)
      rw [mapRingHom_castHom_liftZModPoly (hpr p hq_mem).pos (List.dvd_prod hq_mem)] at hmap
      have hvec : (fun i => ZMod.castHom (List.dvd_prod hq_mem) (ZMod p)
          (MultilinearPoly.boolVecToRing (R := ZMod ps.prod) x i)) =
          MultilinearPoly.boolVecToRing (R := ZMod p) x := by
        funext i
        dsimp only [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing]
        cases x i
        · simp [map_zero]
        · simp [map_one]
      rw [hvec] at hmap
      exact hmap.symm
    · simp only [hpq, ↓reduceIte]
      have h0 := crtIdempotent_cast_ne hp_mem hq_mem (Ne.symm hpq) hnd hpr (List.dvd_prod hq_mem)
      dsimp only [f]
      rw [h0, zero_mul]
  have hsum_single : ∀ (l : List Nat), l.Nodup → q ∈ l →
      (l.map fun p => if p = q then (primePowNonDivPoly q (exps q) n).evalBool x else 0).sum =
        (primePowNonDivPoly q (exps q) n).evalBool x := by
    intro l hl_nd hql
    induction l with
    | nil => cases hql
    | cons a as ih =>
        have ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hl_nd
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hql with hqa | htail
        · subst hqa
          simp only [↓reduceIte]
          have hrest : (as.map fun p =>
              if p = q then (primePowNonDivPoly q (exps q) n).evalBool x else 0).sum = 0 := by
            have hall0 : ∀ z ∈ as.map (fun p =>
                if p = q then (primePowNonDivPoly q (exps q) n).evalBool x else 0), z = 0 := by
              intro z hz
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
              have hne : p ≠ q := fun h => ha_not (h ▸ hp)
              simp [hne]
            have hzero_sum : ∀ l : List (ZMod q), (∀ z ∈ l, z = 0) → l.sum = 0 := by
              intro l hl
              induction l with
              | nil => rfl
              | cons z zs ihz =>
                  rw [List.sum_cons, hl z List.mem_cons_self, zero_add]
                  exact ihz fun w hw => hl w (List.mem_cons_of_mem _ hw)
            exact hzero_sum _ hall0
          rw [hrest, add_zero]
        · have hne : a ≠ q := fun h => ha_not (h ▸ htail)
          simp only [hne, ↓reduceIte, zero_add]
          exact ih has_nd htail
  dsimp only [ZModMLPoly.evalBool, bbr94GeneralPoly]
  rw [eval_sumPolyList, map_list_sum, List.map_map, List.map_map]
  have hcongr : (ps.map (((ZMod.castHom (List.dvd_prod hq_mem) (ZMod q)) ∘
      fun P => MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x)) ∘
      fun p => MultilinearPoly.smul (crtIdempotent p ps.prod)
        (liftZModPoly p ps.prod n (primePowNonDivPoly p (exps p) n)))) =
      ps.map fun p => if p = q then (primePowNonDivPoly q (exps q) n).evalBool x else 0 :=
    List.map_congr_left fun p hp_mem => hcast_term p hp_mem
  rw [hcongr]
  exact hsum_single ps hnd hq_mem

/-- **General BBR94 CRT Weak-Representation Criterion (`bbr94GeneralPoly_weakRep`):**
Whenever `n < ∏_{p ∈ ps} p ^ exps p`, `bbr94GeneralPoly ps exps n` weakly represents `OR_n`
modulo `ps.prod`. -/
theorem bbr94GeneralPoly_weakRep {ps : List Nat} (exps : Nat → Nat) (n : Nat)
    (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, p.Prime)
    (hprod_gt : n < (ps.map fun p => p ^ exps p).prod) :
    WeakRepMod ps.prod n (orFin n) (bbr94GeneralPoly ps exps n) := by
  intro x
  rw [zmod_eq_zero_iff_forall_castHom_eq_zero hnd hpr, orFin_eq_false_iff_hw_zero]
  constructor
  · intro hall
    have hdvd_all : ∀ p ∈ ps, p ^ exps p ∣ hammingWeightBool x := by
      intro p hp_mem
      have : Fact p.Prime := ⟨hpr p hp_mem⟩
      have h0 := hall p hp_mem
      rw [bbr94GeneralPoly_cast_evalBool exps n hnd hpr hp_mem x, primePowNonDivPoly_evalBool] at h0
      by_contra hndvd
      simp only [hndvd, ↓reduceIte] at h0
      exact zmod_one_ne_zero (hpr p hp_mem).two_le h0
    have hdvd_prod : (ps.map fun p => p ^ exps p).prod ∣ hammingWeightBool x :=
      list_prod_primePow_dvd_of_all_dvd exps hnd hpr hdvd_all
    have hlt : hammingWeightBool x < (ps.map fun p => p ^ exps p).prod :=
      Nat.lt_of_le_of_lt (hammingWeightBool_le x) hprod_gt
    exact Nat.eq_zero_of_dvd_of_lt hdvd_prod hlt
  · intro hw0 p hp_mem
    have : Fact p.Prime := ⟨hpr p hp_mem⟩
    rw [bbr94GeneralPoly_cast_evalBool exps n hnd hpr hp_mem x, primePowNonDivPoly_evalBool, hw0]
    simp

private theorem list_prod_ge_pow {B : Nat} :
    ∀ (l : List Nat), (∀ a ∈ l, B ≤ a) → B ^ l.length ≤ l.prod
  | [], _ => by simp
  | a :: l, h => by
      rw [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (h a List.mem_cons_self)
        (list_prod_ge_pow l fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Maximum element of a list of natural numbers (`0` for `[]`). -/
def listMaxNat : List Nat → Nat
  | [] => 0
  | a :: l => max a (listMaxNat l)

private theorem mem_le_listMaxNat : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ≤ listMaxNat l
  | [], _, h => by cases h
  | x :: xs, a, h => by
      dsimp only [listMaxNat]
      rcases List.mem_cons.mp h with rfl | htail
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (mem_le_listMaxNat htail) (Nat.le_max_right _ _)

/-- **Barrington–Beigel–Rudich (`1994`) General `r`-Prime Weak-Degree Upper Bound (`O(n^{1/r})`):**
For EVERY non-empty `Nodup` list of `r = ps.length ≥ 1` distinct primes `ps` with product
`M = ps.prod` and maximum prime `p_max = listMaxNat ps`, and EVERY `n : Nat`, `OR_n` admits a
weak representing polynomial modulo `M` of degree at most `p_max * natFloorRoot r n`. -/
theorem bbr94_general_r_primes_weakRep (ps : List Nat) (hne : ps ≠ []) (hnd : ps.Nodup)
    (hpr : ∀ p ∈ ps, p.Prime) (n : Nat) :
    ∃ P : ZModMLPoly ps.prod n,
      WeakRepMod ps.prod n (orFin n) P ∧ P.degree ≤ listMaxNat ps * natFloorRoot ps.length n := by
  cases n with
  | zero =>
      refine ⟨MultilinearPoly.const 0, ?_, ?_⟩
      · intro x
        have hf : orFin 0 x = false := (orFin_eq_false_iff x).mpr fun i => Fin.elim0 i
        simp [ZModMLPoly.evalBool, hf]
      · exact Nat.le_trans
          (ZModMLPoly.degree_le_of_degLe (MultilinearPoly.degLe_const (n := 0) (0 : ZMod ps.prod)))
          (Nat.zero_le _)
  | succ n' =>
      let n := n' + 1
      have hr : 1 ≤ ps.length := List.length_pos_of_ne_nil hne
      let s := natFloorRoot ps.length n
      obtain ⟨hs_le, hs_gt⟩ := natFloorRoot_spec hr n
      have hs_pos : 1 ≤ s := by
        by_contra h0
        have hsz : natFloorRoot ps.length n = 0 := by dsimp only [s] at h0; omega
        rw [hsz, Nat.zero_add, one_pow] at hs_gt
        omega
      let exps : Nat → Nat := fun p => Nat.log p s + 1
      have hpow_ge : ∀ p ∈ ps, s + 1 ≤ p ^ exps p := fun p hp => by
        dsimp only [exps]
        exact Nat.lt_pow_succ_log_self (hpr p hp).one_lt s
      have hprod_gt : n < (ps.map fun p => p ^ exps p).prod := by
        have hge := list_prod_ge_pow (B := s + 1) (ps.map fun p => p ^ exps p) (fun v hv => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
          exact hpow_ge p hp)
        rw [List.length_map] at hge
        exact Nat.lt_of_lt_of_le hs_gt hge
      have hdeg_each : ∀ p ∈ ps, p ^ exps p - 1 ≤ listMaxNat ps * s := fun p hp => by
        have hp_le : p ≤ listMaxNat ps := mem_le_listMaxNat hp
        have hlog : p ^ Nat.log p s ≤ s := Nat.pow_log_le_self p (by omega)
        have hpow : p ^ exps p ≤ p * s := by
          dsimp only [exps]
          rw [Nat.pow_succ, Nat.mul_comm (p ^ Nat.log p s) p]
          exact Nat.mul_le_mul_left p hlog
        have hmul : p * s ≤ listMaxNat ps * s := Nat.mul_le_mul_right s hp_le
        omega
      refine ⟨bbr94GeneralPoly ps exps n, bbr94GeneralPoly_weakRep exps n hnd hpr hprod_gt,
        (bbr94GeneralPoly ps exps n).degree_le_of_degLe
          (bbr94GeneralPoly_degLe ps exps n (listMaxNat ps * s) hdeg_each)⟩

/-- Explicit BBR94 mod-`6` (`2 · 3`) weak representing polynomial for `OR_n`, combining
`3 · (1 - F_2(x)) + 4 · (1 - F_3(x)) (mod 6)` at exponents `a_2 = ⌊log_2 √n⌋ + 1` and
`a_3 = ⌊log_3 √n⌋ + 1` (and `0` at `n = 0`). -/
def bbr94Mod6Poly (n : Nat) : ZModMLPoly 6 n :=
  if n = 0 then MultilinearPoly.const 0
  else
    let s := Nat.sqrt n
    MultilinearPoly.add
      (MultilinearPoly.smul (3 : ZMod 6)
        (liftZModPoly 2 6 n (primePowNonDivPoly 2 (Nat.log 2 s + 1) n)))
      (MultilinearPoly.smul (4 : ZMod 6)
        (liftZModPoly 3 6 n (primePowNonDivPoly 3 (Nat.log 3 s + 1) n)))

/-- **Barrington–Beigel–Rudich (`1994`) Mod-`6` `O(√n)` Weak-Degree Upper Bound:**
For EVERY `n : Nat`, `bbr94Mod6Poly n` weakly represents `OR_n` modulo `6` with explicit degree
`≤ 3 * Nat.sqrt n`. -/
theorem bbr94_weakRep_or_mod6_sqrt_deg (n : Nat) :
    WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧ (bbr94Mod6Poly n).degree ≤ 3 * Nat.sqrt n := by
  cases n with
  | zero =>
      refine ⟨fun x => ?_, ?_⟩
      · have hf : orFin 0 x = false := (orFin_eq_false_iff x).mpr fun i => Fin.elim0 i
        simp [bbr94Mod6Poly, ZModMLPoly.evalBool, hf]
      · dsimp only [bbr94Mod6Poly]
        simp only [↓reduceIte]
        exact ZModMLPoly.degree_le_of_degLe (MultilinearPoly.degLe_const (n := 0) (0 : ZMod 6))
  | succ n' =>
      let n := n' + 1
      let s := Nat.sqrt n
      have hn0 : n ≠ 0 := Nat.succ_ne_zero n'
      have hs_pos : 1 ≤ s := by
        dsimp only [s]
        have h1 : 1 ≤ n := Nat.succ_pos n'
        have hsq := Nat.sqrt_le_sqrt h1
        simpa using hsq
      have h2_ge : s + 1 ≤ 2 ^ (Nat.log 2 s + 1) := Nat.lt_pow_succ_log_self (by decide) s
      have h3_ge : s + 1 ≤ 3 ^ (Nat.log 3 s + 1) := Nat.lt_pow_succ_log_self (by decide) s
      have hprod_gt : n < 2 ^ (Nat.log 2 s + 1) * 3 ^ (Nat.log 3 s + 1) := by
        calc n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
          _ ≤ 2 ^ (Nat.log 2 s + 1) * 3 ^ (Nat.log 3 s + 1) := Nat.mul_le_mul h2_ge h3_ge
      have hd2 : 2 ^ (Nat.log 2 s + 1) - 1 ≤ 3 * s := by
        have hlog : 2 ^ Nat.log 2 s ≤ s := Nat.pow_log_le_self 2 (by omega)
        rw [Nat.pow_succ]; omega
      have hd3 : 3 ^ (Nat.log 3 s + 1) - 1 ≤ 3 * s := by
        have hlog : 3 ^ Nat.log 3 s ≤ s := Nat.pow_log_le_self 3 (by omega)
        rw [Nat.pow_succ]; omega
      have hdeg : (bbr94Mod6Poly n).degLe (3 * s) := by
        dsimp only [bbr94Mod6Poly]
        simp only [hn0, ↓reduceIte]
        have hA := MultilinearPoly.degLe_smul (3 : ZMod 6)
          (MultilinearPoly.degLe_mono (degLe_liftZModPoly (primePowNonDivPoly_degLe 2 (Nat.log 2 s + 1) n)) hd2)
        have hB := MultilinearPoly.degLe_smul (4 : ZMod 6)
          (MultilinearPoly.degLe_mono (degLe_liftZModPoly (primePowNonDivPoly_degLe 3 (Nat.log 3 s + 1) n)) hd3)
        simpa using MultilinearPoly.degLe_add hA hB
      refine ⟨fun x => ?_, (bbr94Mod6Poly n).degree_le_of_degLe hdeg⟩
      have hcast2 : ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) ((bbr94Mod6Poly n).evalBool x) =
          (primePowNonDivPoly 2 (Nat.log 2 s + 1) n).evalBool x := by
        dsimp only [ZModMLPoly.evalBool, bbr94Mod6Poly]
        simp only [hn0, ↓reduceIte, MultilinearPoly.eval_add, MultilinearPoly.eval_smul, map_add, map_mul]
        have h3_2 : ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) (3 : ZMod 6) = 1 := by decide
        have h4_2 : ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) (4 : ZMod 6) = 0 := by decide
        rw [h3_2, h4_2, one_mul, zero_mul, add_zero]
        have hmap := MultilinearPoly.eval_mapRingHom (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2))
          (liftZModPoly 2 6 n (primePowNonDivPoly 2 (Nat.log 2 s + 1) n))
          (MultilinearPoly.boolVecToRing x)
        rw [mapRingHom_castHom_liftZModPoly (by decide) (by decide)] at hmap
        have hvec : (fun i => ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)
            (MultilinearPoly.boolVecToRing (R := ZMod 6) x i)) =
            MultilinearPoly.boolVecToRing (R := ZMod 2) x := by
          funext i; dsimp only [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing]
          cases x i <;> simp
        rw [hvec] at hmap
        exact hmap.symm
      have hcast3 : ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) ((bbr94Mod6Poly n).evalBool x) =
          (primePowNonDivPoly 3 (Nat.log 3 s + 1) n).evalBool x := by
        dsimp only [ZModMLPoly.evalBool, bbr94Mod6Poly]
        simp only [hn0, ↓reduceIte, MultilinearPoly.eval_add, MultilinearPoly.eval_smul, map_add, map_mul]
        have h3_3 : ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) (3 : ZMod 6) = 0 := by decide
        have h4_3 : ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) (4 : ZMod 6) = 1 := by decide
        rw [h3_3, h4_3, zero_mul, one_mul, zero_add]
        have hmap := MultilinearPoly.eval_mapRingHom (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3))
          (liftZModPoly 3 6 n (primePowNonDivPoly 3 (Nat.log 3 s + 1) n))
          (MultilinearPoly.boolVecToRing x)
        rw [mapRingHom_castHom_liftZModPoly (by decide) (by decide)] at hmap
        have hvec : (fun i => ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
            (MultilinearPoly.boolVecToRing (R := ZMod 6) x i)) =
            MultilinearPoly.boolVecToRing (R := ZMod 3) x := by
          funext i; dsimp only [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing]
          cases x i <;> simp
        rw [hvec] at hmap
        exact hmap.symm
      have hcrt6 : ∀ z : ZMod 6, z = 0 ↔
          ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) z = 0 ∧
          ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) z = 0 := by
        intro z
        have h23 := zmod_eq_zero_iff_forall_castHom_eq_zero (ps := [2, 3]) (by decide) (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three) z
        constructor
        · intro hz
          have hall := h23.mp hz
          exact ⟨hall 2 (by simp), hall 3 (by simp)⟩
        · rintro ⟨h2, h3⟩
          refine h23.mpr fun p hp => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact h2
          · exact h3
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      rw [hcrt6, hcast2, hcast3, primePowNonDivPoly_evalBool, primePowNonDivPoly_evalBool,
        orFin_eq_false_iff_hw_zero]
      constructor
      · rintro ⟨h2, h3⟩
        have hd2' : 2 ^ (Nat.log 2 s + 1) ∣ hammingWeightBool x := by
          by_contra hnd; simp only [hnd, ↓reduceIte] at h2
          exact zmod_one_ne_zero (by decide) h2
        have hd3' : 3 ^ (Nat.log 3 s + 1) ∣ hammingWeightBool x := by
          by_contra hnd; simp only [hnd, ↓reduceIte] at h3
          exact zmod_one_ne_zero (by decide) h3
        have hcop : Nat.Coprime (2 ^ (Nat.log 2 s + 1)) (3 ^ (Nat.log 3 s + 1)) :=
          (by decide : Nat.Coprime 2 3).pow _ _
        have hdp := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hd2' hd3'
        exact Nat.eq_zero_of_dvd_of_lt hdp (Nat.lt_of_le_of_lt (hammingWeightBool_le x) hprod_gt)
      · intro hw0
        rw [hw0]; simp

/-- **Barrington–Beigel–Rudich (`1994`) Mod-`30` (`2 · 3 · 5`) `O(n^{1/3})` Weak-Degree Upper Bound:**
For EVERY `n : Nat`, `OR_n` admits a weak representing polynomial modulo `30` of degree at most
`5 * natFloorRoot 3 n`. -/
theorem bbr94_weakRep_or_mod30_cubeRoot_deg (n : Nat) :
    ∃ P : ZModMLPoly 30 n, WeakRepMod 30 n (orFin n) P ∧ P.degree ≤ 5 * natFloorRoot 3 n := by
  have hps := bbr94_general_r_primes_weakRep [2, 3, 5] (by decide) (by decide) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact Nat.prime_five) n
  exact hps

/-! ## Section 3: Symmetric `Ω(n^{1/r})` Lower Bound, Asymptotic Separations, & `ZMod 6` Obstructions -/

/-- A multilinear polynomial `P : ZModMLPoly m n` is a symmetric elementary-basis polynomial of
degree at most `d` if it is a `ZMod m`-linear combination of `e_0, …, e_d`. -/
def IsElemSymPoly (m n d : Nat) (P : ZModMLPoly m n) : Prop :=
  ∃ coeffs : Fin (d + 1) → ZMod m,
    P = MultilinearPoly.sumFin (Finset.univ : Finset (Fin (d + 1)))
      (fun k => MultilinearPoly.smul (coeffs k) (stdElemSym m n k.val))

private theorem exists_vec_with_hammingWeight {n s : Nat} (hs : s ≤ n) :
    ∃ x : Fin n → Bool, hammingWeightBool x = s := by
  refine ⟨fun i => decide (i.val < s), ?_⟩
  dsimp only [hammingWeightBool]
  have hbij : (Finset.univ.filter fun i : Fin n => decide (i.val < s) = true).card =
      (Finset.range s).card := by
    refine Finset.card_bij (fun i _ => i.val)
      (fun i hi => Finset.mem_range.mpr (of_decide_eq_true (Finset.mem_filter.mp hi).2))
      (fun i₁ _ i₂ _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) hs⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true (Finset.mem_range.mp hk)⟩, rfl⟩)
  rw [hbij, Finset.card_range]

/-- **Matching BBR94 Symmetric Lower Bound (`bbr94_symmetric_weakRep_lower_bound`, `Ω(n^{1/r})`):**
For any `Nodup` list of `r = ps.length` distinct primes `ps` with squarefree product `M = ps.prod`,
any symmetric elementary-basis weak representing polynomial of `OR_n` modulo `M` of degree `≤ d`
satisfies `n < M * (d + 1) ^ r`. -/
theorem bbr94_symmetric_weakRep_lower_bound {ps : List Nat} (hnd : ps.Nodup)
    (hpr : ∀ p ∈ ps, p.Prime) {n d : Nat} {P : ZModMLPoly ps.prod n}
    (hsym : IsElemSymPoly ps.prod n d P) (hweak : WeakRepMod ps.prod n (orFin n) P) :
    n < ps.prod * (d + 1) ^ ps.length := by
  let exps : Nat → Nat := fun p => Nat.log p (d + 1) + 1
  let period : Nat := (ps.map fun p => p ^ exps p).prod
  have hper_pos : 0 < period := by
    dsimp only [period]
    clear P hsym hweak
    induction ps with
    | nil => simp
    | cons p qs ih =>
        rw [List.map_cons, List.prod_cons]
        exact Nat.mul_pos (Nat.pow_pos (hpr p List.mem_cons_self).pos)
          (ih (List.nodup_cons.mp hnd).2 fun q hq => hpr q (List.mem_cons_of_mem _ hq))
  have hper_le : period ≤ ps.prod * (d + 1) ^ ps.length := by
    dsimp only [period]
    clear P hsym hweak hper_pos
    induction ps with
    | nil => simp
    | cons p qs ih =>
        have hp : p.Prime := hpr p List.mem_cons_self
        have hpow : p ^ exps p ≤ p * (d + 1) := by
          dsimp only [exps]
          rw [Nat.pow_succ, Nat.mul_comm (p ^ Nat.log p (d + 1)) p]
          exact Nat.mul_le_mul_left p (Nat.pow_log_le_self p (Nat.succ_ne_zero d))
        have ih' := ih (List.nodup_cons.mp hnd).2 fun q hq => hpr q (List.mem_cons_of_mem _ hq)
        rw [List.map_cons, List.prod_cons, List.prod_cons, List.length_cons]
        calc p ^ exps p * (qs.map fun q => q ^ exps q).prod
            ≤ (p * (d + 1)) * (qs.prod * (d + 1) ^ qs.length) := Nat.mul_le_mul hpow ih'
          _ = (p * qs.prod) * ((d + 1) * (d + 1) ^ qs.length) := by ring
          _ = (p * qs.prod) * (d + 1) ^ (qs.length + 1) := by rw [pow_succ']
  by_contra hge
  have hper_le_n : period ≤ n := by omega
  obtain ⟨x, hx_hw⟩ := exists_vec_with_hammingWeight hper_le_n
  obtain ⟨coeffs, rfl⟩ := hsym
  let Q : ZModMLPoly ps.prod n :=
    MultilinearPoly.sumFin (Finset.univ : Finset (Fin (d + 1)))
      (fun k => MultilinearPoly.smul (coeffs k) (stdElemSym ps.prod n k.val))
  have hPx0 : Q.evalBool x = 0 := by
    rw [zmod_eq_zero_iff_forall_castHom_eq_zero hnd hpr]
    intro p hp_mem
    have hp : p.Prime := hpr p hp_mem
    have : Fact p.Prime := ⟨hp⟩
    let f : ZMod ps.prod →+* ZMod p := ZMod.castHom (List.dvd_prod hp_mem) (ZMod p)
    have hpa_dvd : p ^ exps p ∣ period :=
      List.dvd_prod (List.mem_map.mpr ⟨p, hp_mem, rfl⟩)
    obtain ⟨t, ht⟩ := hpa_dvd
    have hchoose_eq : ∀ k : Fin (d + 1),
        ((Nat.choose period k.val : Nat) : ZMod p) = ((Nat.choose 0 k.val : Nat) : ZMod p) := by
      intro k
      have hk_lt : k.val < p ^ exps p :=
        Nat.lt_of_lt_of_le k.isLt (Nat.le_of_lt (Nat.lt_pow_succ_log_self hp.one_lt (d + 1)))
      have hmult : ∀ m : Nat,
          ((Nat.choose (m * p ^ exps p) k.val : Nat) : ZMod p) =
            ((Nat.choose 0 k.val : Nat) : ZMod p) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
            rw [Nat.succ_mul, lucas_choose_periodic_primePow (exps p) (m * p ^ exps p) k.val hk_lt, ihm]
      rw [ht, Nat.mul_comm]
      exact hmult t
    have hzero_vec : Q.evalBool (fun _ => false) = 0 :=
      (hweak (fun _ => false)).mpr ((orFin_eq_false_iff _).mpr fun _ => rfl)
    have hcast_zero : f (Q.evalBool (fun _ => false)) = 0 := by
      rw [hzero_vec, map_zero]
    rw [← hcast_zero]
    dsimp only [ZModMLPoly.evalBool, Q]
    rw [MultilinearPoly.eval_sumFin, MultilinearPoly.eval_sumFin, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MultilinearPoly.eval_smul, MultilinearPoly.eval_smul, map_mul, map_mul]
    congr 1
    change f ((stdElemSym ps.prod n k.val).evalBool x) =
      f ((stdElemSym ps.prod n k.val).evalBool (fun _ => false))
    rw [stdElemSym_evalBool, stdElemSym_evalBool, hx_hw,
      (hammingWeightBool_eq_zero_iff (fun _ : Fin n => false)).mpr (fun _ => rfl)]
    dsimp only [f]
    rw [map_natCast, map_natCast]
    exact hchoose_eq k
  have hor_f : orFin n x = false := (hweak x).mp hPx0
  have hhw0 : hammingWeightBool x = 0 := (orFin_eq_false_iff_hw_zero x).mp hor_f
  omega

/-- Concrete mod-`6` symmetric lower bound: `n < 6 * (d + 1) ^ 2`. -/
theorem bbr94_symmetric_mod6_lower_bound {n d : Nat} {P : ZModMLPoly 6 n}
    (hsym : IsElemSymPoly 6 n d P) (hweak : WeakRepMod 6 n (orFin n) P) :
    n < 6 * (d + 1) ^ 2 := by
  have h := bbr94_symmetric_weakRep_lower_bound (ps := [2, 3]) (by decide) (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl; exact Nat.prime_two; exact Nat.prime_three) hsym hweak
  simpa using h

/-- Concrete mod-`30` symmetric lower bound: `n < 30 * (d + 1) ^ 3`. -/
theorem bbr94_symmetric_mod30_lower_bound {n d : Nat} {P : ZModMLPoly 30 n}
    (hsym : IsElemSymPoly 30 n d P) (hweak : WeakRepMod 30 n (orFin n) P) :
    n < 30 * (d + 1) ^ 3 := by
  have h := bbr94_symmetric_weakRep_lower_bound (ps := [2, 3, 5]) (by decide) (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact Nat.prime_five) hsym hweak
  simpa using h

/-- **Asymptotic Separation: Prime Powers (`Ω(n)`) vs. Composite Mod `6` (`O(√n)`):**
For every prime power `p ^ k` (`k ≥ 1`) and multiplicative factor `C : Nat`, for all
`n ≥ (3 * (C + 1) * (p ^ k - 1) + 1) ^ 2`, every mod-`p^k` weak rep of `OR_n` has degree
strictly greater than `C * (bbr94Mod6Poly n).degree`. -/
theorem primePow_vs_mod6_strict_degree_separation {p k : Nat} [Fact p.Prime] (hk : 1 ≤ k)
    (C : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧
      ∀ P : ZModMLPoly (p ^ k) n, WeakRepMod (p ^ k) n (orFin n) P →
        C * (bbr94Mod6Poly n).degree < P.degree := by
  let q := p ^ k
  let K := 3 * (C + 1) * q + 1
  refine ⟨K ^ 2, fun n hn => ⟨(bbr94_weakRep_or_mod6_sqrt_deg n).1, fun P hP => ?_⟩⟩
  have h6 := (bbr94_weakRep_or_mod6_sqrt_deg n).2
  have hlb := or_weakRep_primePow_deg_linear hk hP
  have hK_le_sqrt : K ≤ Nat.sqrt n := by
    have hsq := Nat.sqrt_le_sqrt hn
    rwa [Nat.pow_two, Nat.sqrt_eq] at hsq
  have hsqrt_sq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hq_pos : 1 ≤ q := Nat.pow_pos (Fact.out : p.Prime).pos
  have hstep : C * (3 * Nat.sqrt n) * (q - 1) < Nat.sqrt n * Nat.sqrt n := by
    have hq_sub : q - 1 ≤ q := Nat.sub_le q 1
    have h1 : C * (3 * Nat.sqrt n) * (q - 1) ≤ (3 * C * q) * Nat.sqrt n := by
      calc C * (3 * Nat.sqrt n) * (q - 1)
          = (3 * C * (q - 1)) * Nat.sqrt n := by ring
        _ ≤ (3 * C * q) * Nat.sqrt n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (3 * C) hq_sub)
    have h2 : (3 * C * q) * Nat.sqrt n < K * Nat.sqrt n := by
      have hpos : 0 < Nat.sqrt n := by dsimp only [K] at hK_le_sqrt; omega
      have hlt : 3 * C * q < K := by dsimp only [K]; nlinarith
      exact Nat.mul_lt_mul_of_pos_right hlt hpos
    have h3 : K * Nat.sqrt n ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul_right _ hK_le_sqrt
    omega
  have hmul_lt : C * (bbr94Mod6Poly n).degree * (q - 1) < P.degree * (q - 1) := by
    have h1 : C * (bbr94Mod6Poly n).degree * (q - 1) ≤ C * (3 * Nat.sqrt n) * (q - 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C h6)
    have h2 : n ≤ P.degree * (q - 1) := by rwa [Nat.mul_comm]
    omega
  exact Nat.lt_of_mul_lt_mul_right hmul_lt

/-- **Asymptotic Separation: Mod `6` (`Ω(√n)` symmetric) vs. Mod `30` (`O(n^{1/3})`):**
For every factor `C`, for sufficiently large `n`, mod `30` admits a weak rep `P₃₀` of `OR_n`
whose degree satisfies `C * P₃₀.degree < d` for every symmetric mod-`6` weak rep of degree `d`. -/
theorem mod6_vs_mod30_strict_degree_separation (C : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      ∃ P₃₀ : ZModMLPoly 30 n, WeakRepMod 30 n (orFin n) P₃₀ ∧
        ∀ (d : Nat) (P₆ : ZModMLPoly 6 n),
          IsElemSymPoly 6 n d P₆ → WeakRepMod 6 n (orFin n) P₆ →
            C * P₃₀.degree < d := by
  let M := 15 * (C + 1) + 2
  refine ⟨M ^ 6, fun n hn => ?_⟩
  obtain ⟨P₃₀, hw30, hd30⟩ := bbr94_weakRep_or_mod30_cubeRoot_deg n
  refine ⟨P₃₀, hw30, fun d P₆ hsym hw6 => ?_⟩
  have hlb6 := bbr94_symmetric_mod6_lower_bound hsym hw6
  obtain ⟨hcr_le, _⟩ := natFloorRoot_spec (r := 3) (by decide) n
  have hM2_le : M ^ 2 ≤ natFloorRoot 3 n := by
    by_contra hlt
    have hle : natFloorRoot 3 n + 1 ≤ M ^ 2 := by omega
    have hpow := Nat.pow_le_pow_left hle 3
    have hgt := (natFloorRoot_spec (r := 3) (by decide) n).2
    have hm6 : (M ^ 2) ^ 3 = M ^ 6 := by ring
    omega
  have hr_pos : 1 ≤ natFloorRoot 3 n := by
    have : 1 ≤ M ^ 2 := Nat.pow_pos (by dsimp only [M]; omega)
    omega
  have h6_bound : 6 * (5 * C * natFloorRoot 3 n + 1) ^ 2 < (natFloorRoot 3 n) ^ 3 := by
    have hlin : 5 * C * natFloorRoot 3 n + 1 ≤ (5 * C + 1) * natFloorRoot 3 n := by nlinarith
    have hsq : (5 * C * natFloorRoot 3 n + 1) ^ 2 ≤ (5 * C + 1) ^ 2 * (natFloorRoot 3 n) ^ 2 := by
      have := Nat.pow_le_pow_left hlin 2
      rwa [Nat.mul_pow] at this
    have hcoef : 6 * (5 * C + 1) ^ 2 < M ^ 2 := by
      dsimp only [M]; nlinarith
    have hmul : 6 * (5 * C + 1) ^ 2 * (natFloorRoot 3 n) ^ 2 <
        natFloorRoot 3 n * (natFloorRoot 3 n) ^ 2 := by
      have hpos2 : 0 < (natFloorRoot 3 n) ^ 2 := Nat.pow_pos hr_pos
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le hcoef hM2_le) hpos2
    have hcube : natFloorRoot 3 n * (natFloorRoot 3 n) ^ 2 = (natFloorRoot 3 n) ^ 3 := by ring
    nlinarith
  have hd_lt : 6 * (C * P₃₀.degree + 1) ^ 2 < 6 * (d + 1) ^ 2 := by
    have h1 : C * P₃₀.degree ≤ 5 * C * natFloorRoot 3 n := by nlinarith
    have h2 : (C * P₃₀.degree + 1) ^ 2 ≤ (5 * C * natFloorRoot 3 n + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    nlinarith
  by_contra hge
  have hle : d + 1 ≤ C * P₃₀.degree + 1 := by omega
  have hsq := Nat.pow_le_pow_left hle 2
  nlinarith

/-- **Explicit Algebraic Breakdown of Prime-Field Smolensky Assumptions at `ZMod 6`:**
1. Zero divisors: `2 ≠ 0`, `3 ≠ 0`, yet `2 * 3 = 0` in `ZMod 6` (`¬ IsDomain (ZMod 6)`).
2. Fermat's Little Theorem fails: `(2 : ZMod 6) ^ 5 ≠ 1` and `(3 : ZMod 6) ^ 5 ≠ 1`.
3. Weak-vs-strong separation at `m = 6`: for every `n ≥ 10`, `bbr94Mod6Poly n` weakly represents
   `OR_n` with strictly sublinear degree `≤ 3 √n < n`, whereas every strong representing polynomial
   of `OR_n` modulo `6` has exact degree `n`. -/
theorem zmod6_smolensky_obstruction_witnesses :
    ((2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) * 3 = 0) ∧
    ((2 : ZMod 6) ^ 5 ≠ 1 ∧ (3 : ZMod 6) ^ 5 ≠ 1) ∧
    (∀ n ≥ 10,
      WeakRepMod 6 n (orFin n) (bbr94Mod6Poly n) ∧
      (bbr94Mod6Poly n).degree < n ∧
      ∀ P : ZModMLPoly 6 n, StrongRepMod 6 n (orFin n) P → P.degree = n) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide⟩, fun n hn => ?_⟩
  obtain ⟨hw, hd⟩ := bbr94_weakRep_or_mod6_sqrt_deg n
  have hlt : 3 * Nat.sqrt n < n := by
    have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have hge3 : 3 ≤ Nat.sqrt n := by
      have h9 : Nat.sqrt (3 * 3) = 3 := Nat.sqrt_eq 3
      have h := Nat.sqrt_le_sqrt (show 3 * 3 ≤ n by omega)
      rwa [h9] at h
    by_cases h3 : Nat.sqrt n = 3
    · omega
    · have hge4 : 4 ≤ Nat.sqrt n := by omega
      nlinarith
  exact ⟨hw, Nat.lt_of_le_of_lt hd hlt, fun P hP => strongRep_or_deg_eq_n (by decide) hP⟩

end PNP.BBR94Mod6DegreeUpperBound
