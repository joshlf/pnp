/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BS94ComplexModPolyCore
import PNP.BBR94Mod6DegreeUpperBound
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Composite-Modulus `MOD_m` Degree Lower Bounds & BBR94 `O(n^{1/r})` Separation

This module establishes the unconditional composite-modulus polynomial degree lower bounds of
Barrington–Straubing (*Comput. Complex.* 4(4):325–338, 1994) and Tardos–Barrington
(*Comput. Complex.* 7(2):99–108, 1998) alongside the matching sublinear `O(n^{1/r})` upper
bound of Barrington–Beigel–Rudich (*Comput. Complex.* 4(4):367–382, 1994):

1. **Prime-Power Zero-Indicator & Simultaneous Zero Lemma (`Section 1`):**
   - Constructs `primePowZeroIndPoly p k n P : ZModMLPoly p n` of degree `≤ (p ^ k - 1) * D`
     evaluating to `[P(x) = 0 mod p ^ k]` over `ZMod p` via elementary symmetric polynomials
     and Lucas's theorem (`lucas_choose_add_primePow_sub_one`).
   - Proves `simultaneous_zero_primePow_polys`: any list of `ZMod (p ^ k)` polynomials vanishing
     at `0^n` whose degree sum satisfies `(p ^ k - 1) * ∑ d_i < n` admits a nonzero simultaneous
     Boolean zero `z ∈ {0, 1}^n`.
2. **Disjoint Block Substitution & Prime-Power Factor Elimination (`Section 2`):**
   - Defines direct coefficient-level block substitution `substBlocks T Q` for pairwise-disjoint
     nonempty blocks `T : Fin t → Finset (Fin n)`, proving exact evaluation, degree preservation,
     and `WeakModPolyRep` preservation on `OR`.
   - Proves `extract_vanishing_blocks_primePow`: any degree-`≤ d` polynomial `Q` over `ZMod (p^k)`
     with `Q(0) = 0` vanishes identically on `B` pairwise-disjoint nonempty blocks whenever
     `totalBlockCost (p ^ k) d B ≤ n`, with BOTH sharp budget bounds `totalBlockCost q d B ≤ q * d * 2 ^ B`
     and `totalBlockCost q d B ≤ q * d * B ^ d`.
   - Proves `eliminate_primePow_factor`: CRT projection eliminates one coprime prime-power factor
     `q = p ^ k` from `m = q * m'` while preserving degree `≤ d` and weak representation of `OR`.
3. **Unconditional Composite-Modulus Lower Bounds (`Section 3`):**
   - `bs94_two_prime_power_or_log_degree_lb`: for `m = p₁^{k₁} · p₂^{k₂}`,
     `n < p₁^{k₁} * d * 2 ^ ((p₂^{k₂} - 1) * d + 1)`.
   - `bs94_mod6_or_log_degree_lb`: for `m = 6`, every weak `MOD_6` rep of `OR_n` (or zero-set `AND_n`)
     satisfies `n < 6 * P.degree * 2 ^ P.degree` and `Nat.log 2 n ≤ 2 * P.degree + 3` (`Ω(log n)`).
   - `bs94_composite_mod_degree_lb`: for EVERY composite `m ≥ 2` with `r = m.primeFactors.card ≥ 2`
     distinct prime factors, every weak `MOD_m` rep of `OR_n` (or zero-set `AND_n`) satisfies
     `n < 2 ^ (r * (m + 1) * P.degree ^ (r - 1))` and `Nat.log 2 n < r * (m + 1) * P.degree ^ (r - 1)`
     (`Ω_m((log n)^{1/(r - 1)})`, unconditionally ruling out constant degree `d = O(1)`).
4. **Matching BBR94 `O(n^{1/r})` Upper Bound & Prime-Power vs. Composite Separation (`Section 4`):**
   - Packages `bbr94_composite_or_degree_ub` (covering `OR_n` and zero-set `AND_n` for `m = 6`,
     `m = 30`, and any squarefree product of `r` distinct primes) and proves
     `bs94_primePow_vs_composite_separation`, separating composite `O(n^{1/r})` from prime-power
     `Ω(n)` while documenting the open gap between `Ω(log n)` and `O(√n)` at `m = 6`.
-/

namespace PNP.BS94PrimePowerAndCompositeDegreeCore

open PNP.ModularBoundedArith
open PNP.CompositeModulusPolynomialCore
open PNP.BBR94Mod6DegreeUpperBound
open PNP.BS94ComplexModPolyCore
open scoped BigOperators

/-! ## Section 1: Prime-Power Zero-Indicator & Simultaneous Zero Lemma -/

private noncomputable def allSubsetsList' (n : Nat) : List (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).toList

private noncomputable def expandPolyMonoList {p k n : Nat} (P : ZModMLPoly (p ^ k) n) :
    List (ZModMLPoly p n) :=
  (allSubsetsList' n).flatMap fun S => List.replicate (P S).val (monoPoly (R := ZMod p) S)

private noncomputable def expandPolyBoolList {p k n : Nat} (P : ZModMLPoly (p ^ k) n)
    (x : Fin n → Bool) : List Bool :=
  (allSubsetsList' n).flatMap fun S => List.replicate (P S).val (decide (∀ i ∈ S, x i = true))

private theorem flatMap_replicate_len {α β : Type*} (w : α → Nat) (f : α → β) (l : List α) :
    (l.flatMap fun a => List.replicate (w a) (f a)).length = (l.map w).sum := by
  induction l with
  | nil => simp
  | cons a ls ih => simp [List.flatMap_cons, List.length_append, List.length_replicate, ih]

private theorem flatMap_replicate_getElem_rel {α β γ : Type*}
    (w : α → Nat) (f : α → β) (g : α → γ) (R : β → γ → Prop)
    (hR : ∀ a, R (f a) (g a)) :
    ∀ (l : List α) (j : Nat)
      (h1 : j < (l.flatMap fun a => List.replicate (w a) (f a)).length)
      (h2 : j < (l.flatMap fun a => List.replicate (w a) (g a)).length),
      R (GetElem.getElem (l.flatMap fun a => List.replicate (w a) (f a)) j h1)
        (GetElem.getElem (l.flatMap fun a => List.replicate (w a) (g a)) j h2)
  | [], _, h1, _ => by simp at h1
  | a :: ls, j, h1, h2 => by
      simp only [List.flatMap_cons]
      let l1 := ls.flatMap fun b => List.replicate (w b) (f b)
      let l2 := ls.flatMap fun b => List.replicate (w b) (g b)
      let r1 := List.replicate (w a) (f a)
      let r2 := List.replicate (w a) (g a)
      have h1' : j < (r1 ++ l1).length := by simpa [r1, l1] using h1
      have h2' : j < (r2 ++ l2).length := by simpa [r2, l2] using h2
      change R (GetElem.getElem (r1 ++ l1) j h1') (GetElem.getElem (r2 ++ l2) j h2')
      by_cases hj : j < w a
      · have hj1 : j < r1.length := by simpa [r1] using hj
        have hj2 : j < r2.length := by simpa [r2] using hj
        rw [List.getElem_append_left hj1, List.getElem_append_left hj2]
        simp only [r1, r2, List.getElem_replicate]
        exact hR a
      · have hge1 : r1.length ≤ j := by simp [r1]; omega
        have hge2 : r2.length ≤ j := by simp [r2]; omega
        rw [List.getElem_append_right hge1, List.getElem_append_right hge2]
        simp only [r1, r2, List.length_replicate]
        exact flatMap_replicate_getElem_rel w f g R hR ls (j - w a) _ _

private theorem expandPolyBoolList_countP_cast {p k n : Nat} [Fact p.Prime]
    (P : ZModMLPoly (p ^ k) n) (x : Fin n → Bool) :
    (((expandPolyBoolList P x).countP id : Nat) : ZMod (p ^ k)) = P.evalBool x := by
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos (Fact.out : p.Prime).pos)⟩
  have hcnt : ∀ l : List (Finset (Fin n)),
      (l.flatMap fun S => List.replicate (P S).val (decide (∀ i ∈ S, x i = true))).countP id =
        (l.map fun S => if (∀ i ∈ S, x i = true) then (P S).val else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons S ls ih =>
        simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons, ih]
        congr 1
        by_cases hS : ∀ i ∈ S, x i = true
        · rw [decide_eq_true hS, ite_eq_left_iff.mpr fun hc => absurd hS hc, List.countP_replicate]
          simp
        · rw [decide_eq_false hS, ite_eq_right_iff.mpr fun hc => absurd hc hS, List.countP_replicate]
          simp
  dsimp only [expandPolyBoolList, allSubsetsList']
  rw [hcnt]
  have hto : ((Finset.univ : Finset (Finset (Fin n))).toList.map
      fun S => if (∀ i ∈ S, x i = true) then (P S).val else 0).sum =
      ∑ S : Finset (Fin n), if (∀ i ∈ S, x i = true) then (P S).val else 0 := by
    calc
      ((Finset.univ : Finset (Finset (Fin n))).toList.map
          fun S => if (∀ i ∈ S, x i = true) then (P S).val else 0).sum
        = ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).toList.toFinset,
            if (∀ i ∈ S, x i = true) then (P S).val else 0 :=
          (List.sum_toFinset _ (Finset.nodup_toList _)).symm
      _ = ∑ S : Finset (Fin n), if (∀ i ∈ S, x i = true) then (P S).val else 0 := by
          rw [Finset.toList_toFinset]
  rw [hto, Nat.cast_sum]
  dsimp only [ZModMLPoly.evalBool, MultilinearPoly.eval, MultilinearPoly.boolVecToRing]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : ∀ i ∈ S, x i = true
  · rw [ite_eq_left_iff.mpr fun hc => absurd hS hc, ZMod.natCast_zmod_val]
    have hprod : (∏ i ∈ S, MultilinearPoly.boolToRing (R := ZMod (p ^ k)) (x i)) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [MultilinearPoly.boolToRing, hS i hi]
    rw [hprod, mul_one]
  · rw [ite_eq_right_iff.mpr fun hc => absurd hc hS, Nat.cast_zero]
    push Not at hS
    obtain ⟨i, hiS, hxi⟩ := hS
    have hxf : x i = false := Bool.eq_false_iff.mpr hxi
    have hprod : (∏ i ∈ S, MultilinearPoly.boolToRing (R := ZMod (p ^ k)) (x i)) = 0 :=
      Finset.prod_eq_zero hiS (by simp [MultilinearPoly.boolToRing, hxf])
    rw [hprod, mul_zero]

/-- Exact `ZMod p` zero-indicator polynomial for a prime-power polynomial `P : ZModMLPoly (p ^ k) n`:
evaluates to `1` over `ZMod p` iff `P(x) = 0 (mod p ^ k)` and `0` otherwise, with degree at most
`(p ^ k - 1) * D` whenever `P.degLe D`. -/
noncomputable def primePowZeroIndPoly (p k n : Nat) (P : ZModMLPoly (p ^ k) n) :
    ZModMLPoly p n :=
  elemSymPoly (p ^ k - 1)
    (expandPolyMonoList P ++ List.replicate (p ^ k - 1) (MultilinearPoly.const 1))

/-- Degree bound for `primePowZeroIndPoly`: if `P.degLe D`, then
`(primePowZeroIndPoly p k n P).degLe ((p ^ k - 1) * D)`. -/
theorem primePowZeroIndPoly_degLe {p k n D : Nat} {P : ZModMLPoly (p ^ k) n}
    (hP : P.degLe D) :
    (primePowZeroIndPoly p k n P).degLe ((p ^ k - 1) * D) := by
  refine degLe_elemSymPoly (p ^ k - 1) _ fun M hM => ?_
  rcases List.mem_append.mp hM with h1 | h2
  · obtain ⟨S, _, hrep⟩ := List.mem_flatMap.mp h1
    obtain ⟨hne, rfl⟩ := List.mem_replicate.mp hrep
    have hPS : P S ≠ 0 := fun h0 => hne (by simp [h0])
    have hcard : S.card ≤ D := by
      by_contra hlt
      exact hPS (hP S (Nat.lt_of_not_ge hlt))
    exact MultilinearPoly.degLe_mono (degLe_monoPoly S) hcard
  · rw [List.eq_of_mem_replicate h2]
    exact MultilinearPoly.degLe_mono (MultilinearPoly.degLe_const 1) (Nat.zero_le D)

/-- Exact Boolean evaluation of `primePowZeroIndPoly`:
over `ZMod p` (`p` prime, `k ≥ 1`), `(primePowZeroIndPoly p k n P).evalBool x` equals `1` if
`P.evalBool x = 0` and `0` otherwise. -/
theorem primePowZeroIndPoly_evalBool {p k n : Nat} [Fact p.Prime] (P : ZModMLPoly (p ^ k) n)
    (x : Fin n → Bool) :
    (primePowZeroIndPoly p k n P).evalBool x = if P.evalBool x = 0 then 1 else 0 := by
  let Ps : List (ZModMLPoly p n) :=
    expandPolyMonoList P ++ List.replicate (p ^ k - 1) (MultilinearPoly.const 1)
  let bs : List Bool := expandPolyBoolList P x ++ List.replicate (p ^ k - 1) true
  have hlen : bs.length = Ps.length := by
    simp only [bs, Ps, List.length_append, List.length_replicate,
      expandPolyBoolList, expandPolyMonoList, flatMap_replicate_len]
  have hmatch : ∀ (j : Nat) (hj : j < Ps.length),
      (Ps[j]'hj).eval (MultilinearPoly.boolVecToRing x) =
        MultilinearPoly.boolToRing (bs[j]'(hlen.symm ▸ hj)) := by
    intro j hj
    dsimp only [Ps, bs]
    by_cases hj1 : j < (expandPolyMonoList P).length
    · have hj2 : j < (expandPolyBoolList P x).length := by
        simpa only [expandPolyBoolList, expandPolyMonoList, flatMap_replicate_len] using hj1
      rw [List.getElem_append_left hj1, List.getElem_append_left hj2]
      exact flatMap_replicate_getElem_rel (fun S => (P S).val)
        (fun S => monoPoly (R := ZMod p) S)
        (fun S => decide (∀ i ∈ S, x i = true))
        (fun M b => M.eval (MultilinearPoly.boolVecToRing x) = MultilinearPoly.boolToRing b)
        (fun S => eval_monoPoly_bool S x) (allSubsetsList' n) j hj1 hj2
    · have hge1 : (expandPolyMonoList P).length ≤ j := Nat.le_of_not_lt hj1
      have hge2 : (expandPolyBoolList P x).length ≤ j := by
        simpa only [expandPolyBoolList, expandPolyMonoList, flatMap_replicate_len] using hge1
      rw [List.getElem_append_right hge1, List.getElem_append_right hge2,
        List.getElem_replicate, List.getElem_replicate]
      simp [MultilinearPoly.boolToRing]
  have hev := eval_elemSymPoly_bool (R := ZMod p) x Ps bs (p ^ k - 1) hlen hmatch
  have hcnt : bs.countP id = (expandPolyBoolList P x).countP id + (p ^ k - 1) := by
    dsimp only [bs]
    rw [List.countP_append, List.countP_replicate]
    simp
  rw [hcnt, lucas_choose_add_primePow_sub_one k] at hev
  have hdvd_iff : p ^ k ∣ (expandPolyBoolList P x).countP id ↔ P.evalBool x = 0 := by
    rw [← ZMod.natCast_eq_zero_iff, expandPolyBoolList_countP_cast P x]
  change (primePowZeroIndPoly p k n P).eval (MultilinearPoly.boolVecToRing x) = _
  dsimp only [primePowZeroIndPoly]
  rw [hev]
  by_cases h0 : P.evalBool x = 0
  · simp [h0, hdvd_iff.mpr h0]
  · have hnd : ¬ p ^ k ∣ (expandPolyBoolList P x).countP id := fun hd => h0 (hdvd_iff.mp hd)
    simp [h0, hnd]

private theorem degLe_prod01List_sum {R : Type*} [CommRing R] {n : Nat} :
    ∀ (Ps : List (MultilinearPoly R n × Nat)),
      (∀ pair ∈ Ps, pair.1.degLe pair.2) →
      (MultilinearPoly.prod01List (Ps.map Prod.fst)).degLe (Ps.map Prod.snd).sum
  | [], _ => by simpa [MultilinearPoly.prod01List] using MultilinearPoly.degLe_const (n := n) (1 : R)
  | (P, d) :: rest, hall => by
      simp only [List.map_cons, MultilinearPoly.prod01List, List.sum_cons]
      have hP : P.degLe d := hall (P, d) (List.mem_cons_self ..)
      have hrest : (MultilinearPoly.prod01List (rest.map Prod.fst)).degLe (rest.map Prod.snd).sum :=
        degLe_prod01List_sum rest fun pair hp => hall pair (List.mem_cons_of_mem _ hp)
      exact MultilinearPoly.degLe_mul01 hP hrest

/-- **Simultaneous Zero Lemma for Prime-Power Polynomials (`simultaneous_zero_primePow_polys`):**
For any prime `p`, exponent `k ≥ 1`, and finite list `Ps` of polynomials over `ZMod (p ^ k)`
with degree bounds `d_i` that all vanish at `0^n`, if `(p ^ k - 1) * ∑ d_i < n`, then there
exists a nonzero Boolean vector `z : Fin n → Bool` (`orFin n z = true`) simultaneously
annihilating every polynomial in `Ps`. -/
theorem simultaneous_zero_primePow_polys {p k n : Nat} [Fact p.Prime]
    (Ps : List (ZModMLPoly (p ^ k) n × Nat))
    (hdeg : ∀ pair ∈ Ps, pair.1.degLe pair.2)
    (hzero : ∀ pair ∈ Ps, pair.1.evalBool (fun _ => false) = 0)
    (hbudget : (p ^ k - 1) * (Ps.map Prod.snd).sum < n) :
    ∃ z : Fin n → Bool, orFin n z = true ∧ ∀ pair ∈ Ps, pair.1.evalBool z = 0 := by
  have hp : p.Prime := Fact.out
  by_contra hno
  push Not at hno
  let inds : List (ZModMLPoly p n × Nat) :=
    Ps.map fun pair => (primePowZeroIndPoly p k n pair.1, (p ^ k - 1) * pair.2)
  let G : ZModMLPoly p n := MultilinearPoly.compl (MultilinearPoly.prod01List (inds.map Prod.fst))
  have hG_deg : G.degLe ((p ^ k - 1) * (Ps.map Prod.snd).sum) := by
    have hsum_gen : ∀ L : List (ZModMLPoly (p ^ k) n × Nat),
        ((L.map fun pair => (primePowZeroIndPoly p k n pair.1, (p ^ k - 1) * pair.2)).map
          Prod.snd).sum = (p ^ k - 1) * (L.map Prod.snd).sum := by
      intro L
      induction L with
      | nil => simp
      | cons pair rest ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          ring
    rw [← hsum_gen Ps]
    refine MultilinearPoly.degLe_compl (degLe_prod01List_sum inds fun q hq => ?_)
    obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hq
    exact primePowZeroIndPoly_degLe (hdeg pair hpair)
  have hG_strong : StrongRepMod p n (orFin n) G := by
    intro x
    have hid := MultilinearPoly.boolVecToRing_idempotent (R := ZMod p) x
    dsimp only [ZModMLPoly.evalBool, G]
    rw [MultilinearPoly.eval_compl, MultilinearPoly.eval_prod01List _ hid]
    cases hor : orFin n x with
    | false =>
        have hx0 : x = (fun _ => false) := funext ((orFin_eq_false_iff x).mp hor)
        subst hx0
        have hprod1 : ((inds.map Prod.fst).map
            (fun Q => Q.eval (MultilinearPoly.boolVecToRing (fun _ => false)))).prod = 1 := by
          refine List.prod_eq_one fun v hv => ?_
          obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hv
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hQ
          obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hq
          change (primePowZeroIndPoly p k n pair.1).evalBool (fun _ => false) = 1
          rw [primePowZeroIndPoly_evalBool, ite_eq_left_iff.mpr fun hc => absurd (hzero pair hpair) hc]
        rw [hprod1, sub_self]
        simp
    | true =>
        obtain ⟨pair, hpair, hne⟩ := hno x hor
        have hmem0 : (0 : ZMod p) ∈ ((inds.map Prod.fst).map
            (fun Q => Q.eval (MultilinearPoly.boolVecToRing x))) := by
          refine List.mem_map.mpr ⟨primePowZeroIndPoly p k n pair.1, ?_, ?_⟩
          · refine List.mem_map.mpr ⟨(primePowZeroIndPoly p k n pair.1, (p ^ k - 1) * pair.2), ?_, rfl⟩
            exact List.mem_map.mpr ⟨pair, hpair, rfl⟩
          · change (primePowZeroIndPoly p k n pair.1).evalBool x = 0
            rw [primePowZeroIndPoly_evalBool, ite_eq_right_iff.mpr (fun h0 => absurd h0 hne)]
        have hprod0 : ((inds.map Prod.fst).map
            (fun Q => Q.eval (MultilinearPoly.boolVecToRing x))).prod = 0 :=
          List.prod_eq_zero hmem0
        rw [hprod0, sub_zero]
        simp
  have hdeg_eq : G.degree = n := strongRep_or_deg_eq_n hp.two_le hG_strong
  have hdeg_le : G.degree ≤ (p ^ k - 1) * (Ps.map Prod.snd).sum := G.degree_le_of_degLe hG_deg
  omega

/-! ## Section 2: Disjoint Block Substitution & Prime-Power Factor Elimination -/

/-- Predicate asserting that `T : Fin t → Finset (Fin n)` is a family of pairwise-disjoint
nonempty variable blocks. -/
def PairwiseDisjointBlocks {n t : Nat} (T : Fin t → Finset (Fin n)) : Prop :=
  (∀ j : Fin t, (T j).Nonempty) ∧ Pairwise (fun j₁ j₂ => Disjoint (T j₁) (T j₂))

/-- Block assignment induced by `T : Fin t → Finset (Fin n)` and block bits `y : Fin t → Bool`:
sets `x_i = y_j` for `i ∈ T j` and `false` outside `⋃ j, T j`. -/
def blockAssign {n t : Nat} (T : Fin t → Finset (Fin n)) (y : Fin t → Bool) (i : Fin n) : Bool :=
  decide (∃ j : Fin t, i ∈ T j ∧ y j = true)

/-- On a coordinate `i ∈ T j` of pairwise-disjoint blocks, `blockAssign T y i = y j`. -/
theorem blockAssign_mem {n t : Nat} {T : Fin t → Finset (Fin n)}
    (hdisj : Pairwise (fun j₁ j₂ => Disjoint (T j₁) (T j₂)))
    (y : Fin t → Bool) {j : Fin t} {i : Fin n} (hi : i ∈ T j) :
    blockAssign T y i = y j := by
  dsimp only [blockAssign]
  cases hy : y j with
  | true =>
      exact decide_eq_true ⟨j, hi, hy⟩
  | false =>
      refine decide_eq_false ?_
      rintro ⟨j', hij', hyj'⟩
      by_cases heq : j' = j
      · subst heq; rw [hy] at hyj'; cases hyj'
      · exact Finset.disjoint_left.mp (hdisj (Ne.symm heq)) hi hij'

/-- Outside `⋃ j, T j`, `blockAssign T y i = false`. -/
theorem blockAssign_not_mem {n t : Nat} (T : Fin t → Finset (Fin n))
    (y : Fin t → Bool) {i : Fin n} (hi : i ∉ Finset.univ.biUnion T) :
    blockAssign T y i = false := by
  dsimp only [blockAssign]
  refine decide_eq_false ?_
  rintro ⟨j, hij, _⟩
  exact hi (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hij⟩)

/-- The set of block indices `j : Fin t` intersected by a monomial `S : Finset (Fin n)`. -/
def touchedBlocks {n t : Nat} (T : Fin t → Finset (Fin n)) (S : Finset (Fin n)) : Finset (Fin t) :=
  Finset.univ.filter fun j : Fin t => (S ∩ T j).Nonempty

/-- For pairwise-disjoint blocks, the number of touched blocks is at most `S.card`. -/
theorem card_touchedBlocks_le {n t : Nat} {T : Fin t → Finset (Fin n)}
    (hdisj : Pairwise (fun j₁ j₂ => Disjoint (T j₁) (T j₂))) (S : Finset (Fin n)) :
    (touchedBlocks T S).card ≤ S.card := by
  have hsub : (touchedBlocks T S).biUnion (fun j => S ∩ T j) ⊆ S := by
    intro i hi
    obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_inter.mp hij).1
  have hpw : ((touchedBlocks T S : Set (Fin t))).PairwiseDisjoint (fun j => S ∩ T j) := by
    intro j₁ _ j₂ _ hne
    exact (hdisj hne).mono Finset.inter_subset_right Finset.inter_subset_right
  calc
    (touchedBlocks T S).card = ∑ _j ∈ touchedBlocks T S, (1 : Nat) := by simp
    _ ≤ ∑ j ∈ touchedBlocks T S, (S ∩ T j).card := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact Finset.Nonempty.card_pos (Finset.mem_filter.mp hj).2
    _ = ((touchedBlocks T S).biUnion (fun j => S ∩ T j)).card := (Finset.card_biUnion hpw).symm
    _ ≤ S.card := Finset.card_le_card hsub

/-- Direct coefficient-level block substitution `substBlocks T Q` substituting `x_i := y_j` for
`i ∈ T j` and `x_i := 0` outside `⋃ j, T j` into `Q : MultilinearPoly R n`. -/
def substBlocks {R : Type*} [CommRing R] {n t : Nat}
    (T : Fin t → Finset (Fin n)) (Q : MultilinearPoly R n) : MultilinearPoly R t :=
  fun I => ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
    S ⊆ Finset.univ.biUnion T ∧ touchedBlocks T S = I), Q S

/-- Block substitution preserves degree bounds `degLe d` on pairwise-disjoint blocks. -/
theorem substBlocks_degLe {R : Type*} [CommRing R] {n t d : Nat}
    {T : Fin t → Finset (Fin n)}
    (hdisj : Pairwise (fun j₁ j₂ => Disjoint (T j₁) (T j₂)))
    {Q : MultilinearPoly R n} (hQ : Q.degLe d) :
    (substBlocks T Q).degLe d := by
  intro I hI
  dsimp only [substBlocks]
  refine Finset.sum_eq_zero fun S hS => ?_
  have htouch : touchedBlocks T S = I := (Finset.mem_filter.mp hS).2.2
  have hle : I.card ≤ S.card := htouch ▸ card_touchedBlocks_le hdisj S
  exact hQ S (Nat.lt_of_lt_of_le hI hle)

/-- Ring-homomorphism pushforward commutes with block substitution. -/
theorem substBlocks_mapRingHom {R S : Type*} [CommRing R] [CommRing S] {n t : Nat}
    (f : R →+* S) (T : Fin t → Finset (Fin n)) (Q : MultilinearPoly R n) :
    MultilinearPoly.mapRingHom f (substBlocks T Q) =
      substBlocks T (MultilinearPoly.mapRingHom f Q) := by
  funext I
  simp [MultilinearPoly.mapRingHom, substBlocks, map_sum]

/-- Exact Boolean evaluation of `substBlocks T Q`:
`(substBlocks T Q)(y) = Q(blockAssign T y)` for every `y : Fin t → Bool`. -/
theorem substBlocks_evalBool {R : Type*} [CommRing R] {n t : Nat}
    {T : Fin t → Finset (Fin n)}
    (hdisj : Pairwise (fun j₁ j₂ => Disjoint (T j₁) (T j₂)))
    (Q : MultilinearPoly R n) (y : Fin t → Bool) :
    evalBoolPoly (substBlocks T Q) y = evalBoolPoly Q (blockAssign T y) := by
  have hmono_eq : ∀ S : Finset (Fin n), S ⊆ Finset.univ.biUnion T →
      (∏ j ∈ touchedBlocks T S, MultilinearPoly.boolVecToRing (R := R) y j) =
      (∏ i ∈ S, MultilinearPoly.boolVecToRing (R := R) (blockAssign T y) i) := by
    intro S hSsub
    by_cases hall : ∀ j ∈ touchedBlocks T S, y j = true
    · have hlhs : (∏ j ∈ touchedBlocks T S, MultilinearPoly.boolVecToRing (R := R) y j) = 1 :=
        Finset.prod_eq_one fun j hj => by
          simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, hall j hj]
      have hrhs : (∏ i ∈ S, MultilinearPoly.boolVecToRing (R := R) (blockAssign T y) i) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.mp (hSsub hi)
        have hjtouch : j ∈ touchedBlocks T S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, Finset.mem_inter.mpr ⟨hi, hij⟩⟩⟩
        dsimp only [MultilinearPoly.boolVecToRing]
        rw [blockAssign_mem hdisj y hij]
        simp [MultilinearPoly.boolToRing, hall j hjtouch]
      rw [hlhs, hrhs]
    · push Not at hall
      obtain ⟨j, hjtouch, hyj⟩ := hall
      have hyf : y j = false := Bool.eq_false_iff.mpr hyj
      have hlhs : (∏ j ∈ touchedBlocks T S, MultilinearPoly.boolVecToRing (R := R) y j) = 0 :=
        Finset.prod_eq_zero hjtouch (by
          simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, hyf])
      obtain ⟨i, hij⟩ := (Finset.mem_filter.mp hjtouch).2
      have ⟨hiS, hiTj⟩ := Finset.mem_inter.mp hij
      have hrhs : (∏ i ∈ S, MultilinearPoly.boolVecToRing (R := R) (blockAssign T y) i) = 0 :=
        Finset.prod_eq_zero hiS (by
          dsimp only [MultilinearPoly.boolVecToRing]
          rw [blockAssign_mem hdisj y hiTj]
          simp [MultilinearPoly.boolToRing, hyf])
      rw [hlhs, hrhs]
  dsimp only [evalBoolPoly, substBlocks, MultilinearPoly.eval]
  calc
    ∑ I : Finset (Fin t),
        (∑ S ∈ Finset.univ.filter (fun S => S ⊆ Finset.univ.biUnion T ∧ touchedBlocks T S = I), Q S) *
          ∏ j ∈ I, MultilinearPoly.boolVecToRing (R := R) y j
      = ∑ I : Finset (Fin t),
          ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) => S ⊆ Finset.univ.biUnion T)).filter
              (fun S => touchedBlocks T S = I),
            Q S * ∏ i ∈ S, MultilinearPoly.boolVecToRing (R := R) (blockAssign T y) i := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.sum_mul]
        have hfilt : Finset.univ.filter (fun S : Finset (Fin n) =>
              S ⊆ Finset.univ.biUnion T ∧ touchedBlocks T S = I) =
            (Finset.univ.filter (fun S : Finset (Fin n) => S ⊆ Finset.univ.biUnion T)).filter
              (fun S => touchedBlocks T S = I) := by
          ext S; simp
        rw [hfilt]
        refine Finset.sum_congr rfl fun S hS => ?_
        have ⟨hS1, hS2⟩ := Finset.mem_filter.mp hS
        have hSsub : S ⊆ Finset.univ.biUnion T := (Finset.mem_filter.mp hS1).2
        rw [← hS2, hmono_eq S hSsub]
    _ = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S ⊆ Finset.univ.biUnion T),
          Q S * ∏ i ∈ S, MultilinearPoly.boolVecToRing (R := R) (blockAssign T y) i := by
        exact Finset.sum_fiberwise_of_maps_to (g := touchedBlocks T)
          (fun _ _ => Finset.mem_univ _) _
    _ = ∑ S : Finset (Fin n),
          Q S * ∏ i ∈ S, MultilinearPoly.boolVecToRing (R := R) (blockAssign T y) i := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot => ?_
        have hnsub : ¬ S ⊆ Finset.univ.biUnion T := fun hsub =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hsub⟩)
        obtain ⟨i, hiS, hiout⟩ := Finset.not_subset.mp hnsub
        have hprod0 : (∏ k ∈ S, MultilinearPoly.boolVecToRing (R := R) (blockAssign T y) k) = 0 :=
          Finset.prod_eq_zero hiS (by
            dsimp only [MultilinearPoly.boolVecToRing]
            rw [blockAssign_not_mem T y hiout]
            simp [MultilinearPoly.boolToRing])
        rw [hprod0, mul_zero]

/-- Block substitution along pairwise-disjoint nonempty blocks preserves `WeakModPolyRep` of `OR`. -/
theorem substBlocks_weakModPolyRep_or {m n t : Nat} {T : Fin t → Finset (Fin n)}
    (hT : PairwiseDisjointBlocks T) {P : ZModMLPoly m n}
    (hP : WeakModPolyRep m n (orFin n) P) :
    WeakModPolyRep m t (orFin t) (substBlocks T P) := by
  intro y
  change evalBoolPoly (substBlocks T P) y = 0 ↔ orFin t y = false
  rw [substBlocks_evalBool hT.2 P y]
  change P.evalBool (blockAssign T y) = 0 ↔ orFin t y = false
  rw [hP (blockAssign T y), orFin_eq_false_iff, orFin_eq_false_iff]
  constructor
  · intro hall j
    obtain ⟨i, hi⟩ := hT.1 j
    have := hall i
    rwa [blockAssign_mem hT.2 y hi] at this
  · intro hall i
    by_cases hmem : i ∈ Finset.univ.biUnion T
    · obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.mp hmem
      rw [blockAssign_mem hT.2 y hij, hall j]
    · exact blockAssign_not_mem T y hmem

/-- Combined assignment extending `blockAssign T y` by `z : Fin M → Bool` on an unused variable
block `U` indexed by `e : Fin M ≃ U`. -/
def combineAssign {n t M : Nat} (T : Fin t → Finset (Fin n)) {U : Finset (Fin n)}
    (e : Fin M ≃ U) (y : Fin t → Bool) (z : Fin M → Bool) (i : Fin n) : Bool :=
  if h : i ∈ U then z (e.symm ⟨i, h⟩) else blockAssign T y i

/-- Coefficient polynomial `Q_I(z)` of `y^I` in `Q(combineAssign T e y z)`. -/
def blockExtendPoly {R : Type*} [CommRing R] {n t M : Nat}
    (T : Fin t → Finset (Fin n)) {U : Finset (Fin n)} (e : Fin M ≃ U)
    (Q : MultilinearPoly R n) (I : Finset (Fin t)) : MultilinearPoly R M :=
  fun Rset => ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
    S ⊆ Finset.univ.biUnion T ∪ U ∧
    touchedBlocks T S = I ∧
    Finset.univ.filter (fun u : Fin M => (e u : Fin n) ∈ S) = Rset), Q S

/-- Degree bound for `blockExtendPoly`: `Q.degLe d → (blockExtendPoly T e Q I).degLe (d - I.card)`
whenever `I.card ≤ d`, and `blockExtendPoly T e Q I = 0` whenever `d < I.card`. -/
theorem blockExtendPoly_degLe {R : Type*} [CommRing R] {n t M d : Nat}
    {T : Fin t → Finset (Fin n)} {U : Finset (Fin n)}
    (hdisj : Pairwise (fun j₁ j₂ => Disjoint (T j₁) (T j₂)))
    (hUdisj : Disjoint (Finset.univ.biUnion T) U)
    (e : Fin M ≃ U) {Q : MultilinearPoly R n} (hQ : Q.degLe d)
    (I : Finset (Fin t)) :
    (blockExtendPoly T e Q I).degLe (d - I.card) := by
  intro Rset hR
  dsimp only [blockExtendPoly]
  refine Finset.sum_eq_zero fun S hS => ?_
  have ⟨_, hIeq, hReq⟩ := (Finset.mem_filter.mp hS).2
  have hA : (touchedBlocks T S).card ≤ (S ∩ Finset.univ.biUnion T).card := by
    have hsub : (touchedBlocks T S).biUnion (fun j => S ∩ T j) ⊆ S ∩ Finset.univ.biUnion T := by
      intro i hi
      obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.mp hi
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hij).1,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, (Finset.mem_inter.mp hij).2⟩⟩
    have hpw : ((touchedBlocks T S : Set (Fin t))).PairwiseDisjoint (fun j => S ∩ T j) := by
      intro j₁ _ j₂ _ hne
      exact (hdisj hne).mono Finset.inter_subset_right Finset.inter_subset_right
    calc
      (touchedBlocks T S).card = ∑ _j ∈ touchedBlocks T S, (1 : Nat) := by simp
      _ ≤ ∑ j ∈ touchedBlocks T S, (S ∩ T j).card := Finset.sum_le_sum fun j hj =>
          Finset.Nonempty.card_pos (Finset.mem_filter.mp hj).2
      _ = ((touchedBlocks T S).biUnion (fun j => S ∩ T j)).card := (Finset.card_biUnion hpw).symm
      _ ≤ (S ∩ Finset.univ.biUnion T).card := Finset.card_le_card hsub
  have hB : Rset.card ≤ (S ∩ U).card := by
    rw [← hReq]
    have hinj : Set.InjOn (fun u : Fin M => (e u : Fin n))
        (Finset.univ.filter (fun u : Fin M => (e u : Fin n) ∈ S) : Set (Fin M)) := by
      intro u₁ _ u₂ _ h
      exact e.injective (Subtype.ext h)
    have himg : (Finset.univ.filter (fun u : Fin M => (e u : Fin n) ∈ S)).image
        (fun u : Fin M => (e u : Fin n)) ⊆ S ∩ U := by
      intro i hi
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hu).2, (e u).2⟩
    calc
      (Finset.univ.filter (fun u : Fin M => (e u : Fin n) ∈ S)).card
        = ((Finset.univ.filter (fun u : Fin M => (e u : Fin n) ∈ S)).image
            (fun u : Fin M => (e u : Fin n))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (S ∩ U).card := Finset.card_le_card himg
  have hdisjSU : Disjoint (S ∩ Finset.univ.biUnion T) (S ∩ U) :=
    hUdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hsum_le : I.card + Rset.card ≤ S.card := by
    rw [← hIeq]
    calc
      (touchedBlocks T S).card + Rset.card
        ≤ (S ∩ Finset.univ.biUnion T).card + (S ∩ U).card := Nat.add_le_add hA hB
      _ = ((S ∩ Finset.univ.biUnion T) ∪ (S ∩ U)).card :=
          (Finset.card_union_of_disjoint hdisjSU).symm
      _ ≤ S.card := Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
          Finset.inter_subset_left)
  exact hQ S (by omega)

/-- When `d < I.card`, `blockExtendPoly T e Q I` is identically zero. -/
theorem blockExtendPoly_eq_zero_of_gt {R : Type*} [CommRing R] {n t M d : Nat}
    {T : Fin t → Finset (Fin n)} {U : Finset (Fin n)}
    (hdisj : Pairwise (fun j₁ j₂ => Disjoint (T j₁) (T j₂)))
    (e : Fin M ≃ U) {Q : MultilinearPoly R n} (hQ : Q.degLe d)
    {I : Finset (Fin t)} (hI : d < I.card) :
    blockExtendPoly T e Q I = 0 := by
  funext Rset
  dsimp only [blockExtendPoly]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hIeq : touchedBlocks T S = I := (Finset.mem_filter.mp hS).2.2.1
  have hle : I.card ≤ S.card := hIeq ▸ card_touchedBlocks_le hdisj S
  exact hQ S (Nat.lt_of_lt_of_le hI hle)

/-- Exact expansion of `Q(combineAssign T e y z)` as a multilinear polynomial in `y` with
coefficients `(blockExtendPoly T e Q I)(z)`. -/
theorem evalBool_combineAssign_eq_sum {R : Type*} [CommRing R] {n t M : Nat}
    {T : Fin t → Finset (Fin n)} {U : Finset (Fin n)}
    (hdisj : Pairwise (fun j₁ j₂ => Disjoint (T j₁) (T j₂)))
    (hUdisj : Disjoint (Finset.univ.biUnion T) U)
    (e : Fin M ≃ U) (Q : MultilinearPoly R n) (y : Fin t → Bool) (z : Fin M → Bool) :
    evalBoolPoly Q (combineAssign T e y z) =
      ∑ I : Finset (Fin t),
        (∏ j ∈ I, MultilinearPoly.boolVecToRing (R := R) y j) *
          evalBoolPoly (blockExtendPoly T e Q I) z := by
  let Sgood : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S : Finset (Fin n) => S ⊆ Finset.univ.biUnion T ∪ U
  let rOf (S : Finset (Fin n)) : Finset (Fin M) :=
    Finset.univ.filter fun u : Fin M => (e u : Fin n) ∈ S
  have hmono : ∀ S ∈ Sgood,
      (∏ i ∈ S, MultilinearPoly.boolVecToRing (R := R) (combineAssign T e y z) i) =
      (∏ j ∈ touchedBlocks T S, MultilinearPoly.boolVecToRing (R := R) y j) *
        (∏ u ∈ rOf S, MultilinearPoly.boolVecToRing (R := R) z u) := by
    intro S hS
    have hSsub : S ⊆ Finset.univ.biUnion T ∪ U := (Finset.mem_filter.mp hS).2
    by_cases h1 : (∀ j ∈ touchedBlocks T S, y j = true) ∧ (∀ u ∈ rOf S, z u = true)
    · have hlhs : (∏ i ∈ S, MultilinearPoly.boolVecToRing (R := R) (combineAssign T e y z) i) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        dsimp only [MultilinearPoly.boolVecToRing, combineAssign]
        by_cases hiU : i ∈ U
        · simp only [hiU, ↓reduceDIte]
          have hu : e.symm ⟨i, hiU⟩ ∈ rOf S := by
            simp only [rOf, Finset.mem_filter, Finset.mem_univ, true_and]
            have : (e (e.symm ⟨i, hiU⟩) : Fin n) = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hiU⟩)
            rwa [this]
          simp [MultilinearPoly.boolToRing, h1.2 _ hu]
        · simp only [hiU, ↓reduceDIte]
          have hiT : i ∈ Finset.univ.biUnion T := (Finset.mem_union.mp (hSsub hi)).resolve_right hiU
          obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.mp hiT
          have hj : j ∈ touchedBlocks T S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, Finset.mem_inter.mpr ⟨hi, hij⟩⟩⟩
          rw [blockAssign_mem hdisj y hij]
          simp [MultilinearPoly.boolToRing, h1.1 j hj]
      have hr1 : (∏ j ∈ touchedBlocks T S, MultilinearPoly.boolVecToRing (R := R) y j) = 1 :=
        Finset.prod_eq_one fun j hj => by
          simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, h1.1 j hj]
      have hr2 : (∏ u ∈ rOf S, MultilinearPoly.boolVecToRing (R := R) z u) = 1 :=
        Finset.prod_eq_one fun u hu => by
          simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, h1.2 u hu]
      rw [hlhs, hr1, hr2, mul_one]
    · by_cases hy : ∀ j ∈ touchedBlocks T S, y j = true
      · have hz : ¬ ∀ u ∈ rOf S, z u = true := fun hz => h1 ⟨hy, hz⟩
        push Not at hz
        obtain ⟨u, hu, hzu⟩ := hz
        have hzf : z u = false := Bool.eq_false_iff.mpr hzu
        have hiS : (e u : Fin n) ∈ S := (Finset.mem_filter.mp hu).2
        have hlhs : (∏ i ∈ S, MultilinearPoly.boolVecToRing (R := R) (combineAssign T e y z) i) = 0 := by
          refine Finset.prod_eq_zero hiS ?_
          dsimp only [MultilinearPoly.boolVecToRing, combineAssign]
          simp only [(e u).2, ↓reduceDIte]
          have heq : e.symm ⟨(e u : Fin n), (e u).2⟩ = u := by
            have : (⟨(e u : Fin n), (e u).2⟩ : U) = e u := Subtype.ext rfl
            rw [this, e.symm_apply_apply]
          rw [heq]
          simp [MultilinearPoly.boolToRing, hzf]
        have hr2 : (∏ u ∈ rOf S, MultilinearPoly.boolVecToRing (R := R) z u) = 0 :=
          Finset.prod_eq_zero hu (by
            simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, hzf])
        rw [hlhs, hr2, mul_zero]
      · push Not at hy
        obtain ⟨j, hj, hyj⟩ := hy
        have hyf : y j = false := Bool.eq_false_iff.mpr hyj
        obtain ⟨i, hij⟩ := (Finset.mem_filter.mp hj).2
        have ⟨hiS, hiTj⟩ := Finset.mem_inter.mp hij
        have hiNotU : i ∉ U :=
          Finset.disjoint_left.mp hUdisj (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hiTj⟩)
        have hlhs : (∏ i ∈ S, MultilinearPoly.boolVecToRing (R := R) (combineAssign T e y z) i) = 0 := by
          refine Finset.prod_eq_zero hiS ?_
          dsimp only [MultilinearPoly.boolVecToRing, combineAssign]
          simp only [hiNotU, ↓reduceDIte]
          rw [blockAssign_mem hdisj y hiTj]
          simp [MultilinearPoly.boolToRing, hyf]
        have hr1 : (∏ j ∈ touchedBlocks T S, MultilinearPoly.boolVecToRing (R := R) y j) = 0 :=
          Finset.prod_eq_zero hj (by
            simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, hyf])
        rw [hlhs, hr1, zero_mul]
  symm
  calc
    ∑ I : Finset (Fin t),
        (∏ j ∈ I, MultilinearPoly.boolVecToRing (R := R) y j) *
          evalBoolPoly (blockExtendPoly T e Q I) z
      = ∑ I : Finset (Fin t), ∑ Rset : Finset (Fin M),
          ∑ S ∈ (Sgood.filter (fun S => touchedBlocks T S = I)).filter (fun S => rOf S = Rset),
            Q S * ((∏ j ∈ touchedBlocks T S, MultilinearPoly.boolVecToRing (R := R) y j) *
              (∏ u ∈ rOf S, MultilinearPoly.boolVecToRing (R := R) z u)) := by
        refine Finset.sum_congr rfl fun I _ => ?_
        dsimp only [evalBoolPoly, blockExtendPoly, MultilinearPoly.eval]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Rset _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        have hfilt : Finset.univ.filter (fun S : Finset (Fin n) =>
              S ⊆ Finset.univ.biUnion T ∪ U ∧ touchedBlocks T S = I ∧ rOf S = Rset) =
            (Sgood.filter (fun S => touchedBlocks T S = I)).filter (fun S => rOf S = Rset) := by
          ext S; simp [Sgood, and_assoc]
        rw [hfilt]
        refine Finset.sum_congr rfl fun S hS => ?_
        have ⟨hS1, hReq⟩ := Finset.mem_filter.mp hS
        have hIeq := (Finset.mem_filter.mp hS1).2
        rw [hIeq, hReq]
        ring
    _ = ∑ I : Finset (Fin t), ∑ S ∈ Sgood.filter (fun S => touchedBlocks T S = I),
          Q S * ((∏ j ∈ touchedBlocks T S, MultilinearPoly.boolVecToRing (R := R) y j) *
            (∏ u ∈ rOf S, MultilinearPoly.boolVecToRing (R := R) z u)) := by
        refine Finset.sum_congr rfl fun I _ => ?_
        exact Finset.sum_fiberwise_of_maps_to (g := rOf) (fun _ _ => Finset.mem_univ _) _
    _ = ∑ S ∈ Sgood,
          Q S * ((∏ j ∈ touchedBlocks T S, MultilinearPoly.boolVecToRing (R := R) y j) *
            (∏ u ∈ rOf S, MultilinearPoly.boolVecToRing (R := R) z u)) := by
        exact Finset.sum_fiberwise_of_maps_to (g := touchedBlocks T) (fun _ _ => Finset.mem_univ _) _
    _ = ∑ S ∈ Sgood, Q S * ∏ i ∈ S, MultilinearPoly.boolVecToRing (R := R) (combineAssign T e y z) i := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [hmono S hS]
    _ = evalBoolPoly Q (combineAssign T e y z) := by
        dsimp only [evalBoolPoly, MultilinearPoly.eval]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot => ?_
        have hnsub : ¬ S ⊆ Finset.univ.biUnion T ∪ U := fun hsub =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hsub⟩)
        obtain ⟨i, hiS, hiout⟩ := Finset.not_subset.mp hnsub
        have hiNotU : i ∉ U := fun h => hiout (Finset.mem_union_right _ h)
        have hiNotT : i ∉ Finset.univ.biUnion T := fun h => hiout (Finset.mem_union_left _ h)
        have hprod0 : (∏ k ∈ S, MultilinearPoly.boolVecToRing (R := R) (combineAssign T e y z) k) = 0 :=
          Finset.prod_eq_zero hiS (by
            dsimp only [MultilinearPoly.boolVecToRing, combineAssign]
            simp only [hiNotU, ↓reduceDIte]
            rw [blockAssign_not_mem T y hiNotT]
            simp [MultilinearPoly.boolToRing])
        rw [hprod0, mul_zero]

/-- Variable budget required at extension step `t` for modulus `q` and degree `d`. -/
def stepBlockCost (q d t : Nat) : Nat :=
  (q - 1) * (∑ I ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun I => I.card < d),
    (d - I.card)) + 1

/-- Total variable budget required to extract `B` vanishing disjoint blocks for modulus `q` and
degree `d`. -/
def totalBlockCost (q d B : Nat) : Nat :=
  ∑ t ∈ Finset.range B, stepBlockCost q d t

/-- One-step block extension: if `substBlocks T Q = 0` and an unused pool `U` has size
`stepBlockCost (p ^ k) d t`, there is a nonempty `W ⊆ U` keeping `substBlocks (Fin.snoc T W) Q = 0`. -/
theorem extend_vanishing_block_primePow {p k n t d : Nat} [Fact p.Prime]
    {T : Fin t → Finset (Fin n)} {U : Finset (Fin n)}
    (hT : PairwiseDisjointBlocks T)
    (hUdisj : Disjoint (Finset.univ.biUnion T) U)
    (hUcard : U.card = stepBlockCost (p ^ k) d t)
    {Q : ZModMLPoly (p ^ k) n} (hQdeg : Q.degLe d) (hQzero : substBlocks T Q = 0) :
    ∃ W : Finset (Fin n), W ⊆ U ∧ W.Nonempty ∧
      substBlocks (Fin.snoc T W) Q = 0 := by
  let M := stepBlockCost (p ^ k) d t
  have hcardU : Fintype.card U = M := by rw [Fintype.card_coe]; exact hUcard
  let e : Fin M ≃ U := (Fintype.equivFinOfCardEq hcardU).symm
  let smallI : Finset (Finset (Fin t)) :=
    (Finset.univ : Finset (Fin t)).powerset.filter (fun I => I.card < d)
  let Ps : List (ZModMLPoly (p ^ k) M × Nat) :=
    smallI.toList.map fun I => (blockExtendPoly T e Q I, d - I.card)
  have hPs_zero_at_false : ∀ I : Finset (Fin t),
      ZModMLPoly.evalBool (blockExtendPoly T e Q I) (fun _ => false) = 0 := by
    let F : MultilinearPoly (ZMod (p ^ k)) t :=
      fun I => ZModMLPoly.evalBool (blockExtendPoly T e Q I) (fun _ => false)
    have hF0 : F = 0 := by
      apply multilinear_unique_of_evalBool_eq
      intro y
      have hcomb : combineAssign T e y (fun _ => false) = blockAssign T y := by
        funext i
        dsimp only [combineAssign]
        by_cases hiU : i ∈ U
        · simp only [hiU, ↓reduceDIte]
          have hiNotT : i ∉ Finset.univ.biUnion T := Finset.disjoint_right.mp hUdisj hiU
          exact (blockAssign_not_mem T y hiNotT).symm
        · simp only [hiU, ↓reduceDIte]
      have hev := evalBool_combineAssign_eq_sum hT.2 hUdisj e Q y (fun _ => false)
      rw [hcomb, ← substBlocks_evalBool hT.2 Q y, hQzero] at hev
      have hlhs : evalBoolPoly (0 : ZModMLPoly (p ^ k) t) y = 0 := by
        simp [evalBoolPoly, MultilinearPoly.eval]
      rw [hlhs] at hev
      have hrhs : MultilinearPoly.eval F (MultilinearPoly.boolVecToRing y) =
          ∑ I : Finset (Fin t),
            (∏ j ∈ I, MultilinearPoly.boolVecToRing (R := ZMod (p ^ k)) y j) *
              evalBoolPoly (blockExtendPoly T e Q I) (fun _ => false) := by
        dsimp only [MultilinearPoly.eval, F, ZModMLPoly.evalBool, evalBoolPoly]
        refine Finset.sum_congr rfl fun I _ => mul_comm _ _
      rw [hrhs, ← hev]
      simp [MultilinearPoly.eval]
    intro I
    exact congrFun hF0 I
  have hPs_deg : ∀ pair ∈ Ps, pair.1.degLe pair.2 := by
    intro pair hp
    obtain ⟨I, _, rfl⟩ := List.mem_map.mp hp
    exact blockExtendPoly_degLe hT.2 hUdisj e hQdeg I
  have hPs_zero : ∀ pair ∈ Ps, pair.1.evalBool (fun _ => false) = 0 := by
    intro pair hp
    obtain ⟨I, _, rfl⟩ := List.mem_map.mp hp
    exact hPs_zero_at_false I
  have hbudget : (p ^ k - 1) * (Ps.map Prod.snd).sum < M := by
    have hsum : (Ps.map Prod.snd).sum = ∑ I ∈ smallI, (d - I.card) := by
      dsimp only [Ps]
      rw [List.map_map]
      simp only [Function.comp_def]
      calc
        (smallI.toList.map fun I => d - I.card).sum
          = ∑ I ∈ smallI.toList.toFinset, (d - I.card) :=
            (List.sum_toFinset _ (Finset.nodup_toList smallI)).symm
        _ = ∑ I ∈ smallI, (d - I.card) := by rw [Finset.toList_toFinset]
    rw [hsum]
    dsimp only [M, stepBlockCost, smallI]
    omega
  obtain ⟨z, hzor, hzvan⟩ := simultaneous_zero_primePow_polys Ps hPs_deg hPs_zero hbudget
  let W : Finset (Fin n) :=
    (Finset.univ.filter fun u : Fin M => z u = true).image (fun u => (e u : Fin n))
  have hWU : W ⊆ U := by
    intro i hi
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
    exact (e u).2
  have hWne : W.Nonempty := by
    obtain ⟨u, hu⟩ := (orFin_eq_true_iff z).mp hzor
    exact ⟨(e u : Fin n), Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, rfl⟩⟩
  have hsnoc_disj : Pairwise (fun j₁ j₂ : Fin (t + 1) =>
      Disjoint (Fin.snoc (α := fun _ => Finset (Fin n)) T W j₁)
        (Fin.snoc (α := fun _ => Finset (Fin n)) T W j₂)) := by
    intro j₁ j₂
    refine Fin.lastCases ?_ (fun i₁ => ?_) j₁ <;> refine Fin.lastCases ?_ (fun i₂ => ?_) j₂ <;> intro hne
    · exact absurd rfl hne
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact (Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem T (Finset.mem_univ i₂))
        hUdisj.symm).mono_left hWU
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact (Finset.disjoint_of_subset_left (Finset.subset_biUnion_of_mem T (Finset.mem_univ i₁))
        hUdisj).mono_right hWU
    · simp only [Fin.snoc_castSucc]
      exact hT.2 (fun heq => hne (congrArg Fin.castSucc heq))
  refine ⟨W, hWU, hWne, ?_⟩
  apply multilinear_unique_of_evalBool_eq
  intro y'
  change evalBoolPoly (substBlocks (Fin.snoc T W) Q) y' =
    MultilinearPoly.eval (0 : ZModMLPoly (p ^ k) (t + 1)) (MultilinearPoly.boolVecToRing y')
  rw [substBlocks_evalBool hsnoc_disj Q y']
  have hzeroR : MultilinearPoly.eval (0 : ZModMLPoly (p ^ k) (t + 1)) (MultilinearPoly.boolVecToRing y') = 0 := by
    simp [MultilinearPoly.eval]
  rw [hzeroR]
  cases hlast : y' (Fin.last t) with
  | false =>
      have hassign : blockAssign (Fin.snoc (α := fun _ => Finset (Fin n)) T W) y' =
          blockAssign T (Fin.init y') := by
        funext i
        by_cases hmemT : i ∈ Finset.univ.biUnion T
        · obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.mp hmemT
          have hij' : i ∈ Fin.snoc (α := fun _ => Finset (Fin n)) T W (Fin.castSucc j) := by
            simpa [Fin.snoc_castSucc] using hij
          rw [blockAssign_mem hsnoc_disj y' hij', blockAssign_mem hT.2 (Fin.init y') hij]
          rfl
        · by_cases hiW : i ∈ W
          · have hij' : i ∈ Fin.snoc (α := fun _ => Finset (Fin n)) T W (Fin.last t) := by
              simpa [Fin.snoc_last] using hiW
            rw [blockAssign_mem hsnoc_disj y' hij', hlast, blockAssign_not_mem T (Fin.init y') hmemT]
          · have hnot : i ∉ Finset.univ.biUnion (Fin.snoc T W) := by
              intro hm
              obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hm
              refine Fin.lastCases ?_ (fun j₀ => ?_) j hj
              · simp only [Fin.snoc_last]; exact hiW
              · simp only [Fin.snoc_castSucc]
                intro h
                exact hmemT (Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, h⟩)
            rw [blockAssign_not_mem (Fin.snoc T W) y' hnot,
              blockAssign_not_mem T (Fin.init y') hmemT]
      rw [hassign, ← substBlocks_evalBool hT.2 Q (Fin.init y'), hQzero]
      simp [evalBoolPoly, MultilinearPoly.eval]
  | true =>
      have hassign : blockAssign (Fin.snoc (α := fun _ => Finset (Fin n)) T W) y' =
          combineAssign T e (Fin.init y') z := by
        funext i
        dsimp only [combineAssign]
        by_cases hiU : i ∈ U
        · simp only [hiU, ↓reduceDIte]
          by_cases hzu : z (e.symm ⟨i, hiU⟩) = true
          · have hiW : i ∈ W := by
              refine Finset.mem_image.mpr ⟨e.symm ⟨i, hiU⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu⟩, ?_⟩
              exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hiU⟩)
            have hij' : i ∈ Fin.snoc (α := fun _ => Finset (Fin n)) T W (Fin.last t) := by
              simpa [Fin.snoc_last] using hiW
            rw [blockAssign_mem hsnoc_disj y' hij', hlast, hzu]
          · have hzf : z (e.symm ⟨i, hiU⟩) = false := Bool.eq_false_iff.mpr hzu
            have hiNotW : i ∉ W := by
              intro hiW
              obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hiW
              have hu_eq : u = e.symm ⟨i, hiU⟩ := by
                apply e.injective
                exact Subtype.ext (heq.trans (congrArg Subtype.val (e.apply_symm_apply ⟨i, hiU⟩)).symm)
              rw [hu_eq] at hu
              exact hzu (Finset.mem_filter.mp hu).2
            have hiNotT : i ∉ Finset.univ.biUnion T := Finset.disjoint_right.mp hUdisj hiU
            have hnot : i ∉ Finset.univ.biUnion (Fin.snoc T W) := by
              intro hm
              obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hm
              refine Fin.lastCases ?_ (fun j₀ => ?_) j hj
              · simp only [Fin.snoc_last]; exact hiNotW
              · simp only [Fin.snoc_castSucc]
                intro h
                exact hiNotT (Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, h⟩)
            rw [blockAssign_not_mem (Fin.snoc T W) y' hnot, hzf]
        · simp only [hiU, ↓reduceDIte]
          have hiNotW : i ∉ W := fun h => hiU (hWU h)
          by_cases hmemT : i ∈ Finset.univ.biUnion T
          · obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.mp hmemT
            have hij' : i ∈ Fin.snoc (α := fun _ => Finset (Fin n)) T W (Fin.castSucc j) := by
              simpa [Fin.snoc_castSucc] using hij
            rw [blockAssign_mem hsnoc_disj y' hij', blockAssign_mem hT.2 (Fin.init y') hij]
            rfl
          · have hnot : i ∉ Finset.univ.biUnion (Fin.snoc T W) := by
              intro hm
              obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hm
              refine Fin.lastCases ?_ (fun j₀ => ?_) j hj
              · simp only [Fin.snoc_last]; exact hiNotW
              · simp only [Fin.snoc_castSucc]
                intro h
                exact hmemT (Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, h⟩)
            rw [blockAssign_not_mem (Fin.snoc T W) y' hnot,
              blockAssign_not_mem T (Fin.init y') hmemT]
      rw [hassign, evalBool_combineAssign_eq_sum hT.2 hUdisj e Q (Fin.init y') z]
      refine Finset.sum_eq_zero fun I _ => ?_
      have hQI : evalBoolPoly (blockExtendPoly T e Q I) z = 0 := by
        by_cases hlt : I.card < d
        · have hmem : (blockExtendPoly T e Q I, d - I.card) ∈ Ps :=
            List.mem_map.mpr ⟨I, Finset.mem_toList.mpr
              (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hlt⟩), rfl⟩
          exact hzvan _ hmem
        · by_cases heq : I.card = d
          · have hdeg0 : (blockExtendPoly T e Q I).degLe 0 := by
              have h := blockExtendPoly_degLe hT.2 hUdisj e hQdeg I
              simpa [heq] using h
            have hc0 : (blockExtendPoly T e Q I) ∅ = 0 := by
              have hz0 := hPs_zero_at_false I
              have hev0 : ZModMLPoly.evalBool (blockExtendPoly T e Q I) (fun _ => false) =
                  (blockExtendPoly T e Q I) ∅ := by
                dsimp only [ZModMLPoly.evalBool, MultilinearPoly.eval]
                rw [Finset.sum_eq_single ∅]
                · simp
                · intro S _ hSne
                  obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
                  have hprod0 : (∏ i ∈ S, MultilinearPoly.boolVecToRing (R := ZMod (p ^ k))
                      (fun _ => false) i) = 0 :=
                    Finset.prod_eq_zero hu (by simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing])
                  rw [hprod0, mul_zero]
                · intro h; exact absurd (Finset.mem_univ ∅) h
              rw [← hev0]; exact hz0
            have hpoly0 : blockExtendPoly T e Q I = 0 := by
              funext Rset
              by_cases hR : Rset = ∅
              · subst hR; exact hc0
              · exact hdeg0 Rset (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hR))
            rw [hpoly0]
            simp [evalBoolPoly, MultilinearPoly.eval]
          · have hgt : d < I.card := by omega
            rw [blockExtendPoly_eq_zero_of_gt hT.2 e hQdeg hgt]
            simp [evalBoolPoly, MultilinearPoly.eval]
      rw [hQI, mul_zero]

/-- **Inductive Extraction of `B` Vanishing Disjoint Blocks (`extract_vanishing_blocks_primePow`):**
For any prime `p`, exponent `k ≥ 1`, and degree-`≤ d` polynomial `Q : ZModMLPoly (p ^ k) n` with
`Q(0^n) = 0`, if `totalBlockCost (p ^ k) d B ≤ n`, then there exist `B` pairwise-disjoint
nonempty blocks `T : Fin B → Finset (Fin n)` with `|⋃ j, T j| ≤ totalBlockCost (p ^ k) d B`
such that `substBlocks T Q = 0`. -/
theorem extract_vanishing_blocks_primePow {p k n d : Nat} [Fact p.Prime]
    {Q : ZModMLPoly (p ^ k) n} (hQdeg : Q.degLe d)
    (hQzero : Q.evalBool (fun _ => false) = 0) :
    ∀ B : Nat, totalBlockCost (p ^ k) d B ≤ n →
      ∃ T : Fin B → Finset (Fin n),
        PairwiseDisjointBlocks T ∧
        (Finset.univ.biUnion T).card ≤ totalBlockCost (p ^ k) d B ∧
        substBlocks T Q = 0
  | 0, _ => by
      refine ⟨Fin.elim0, ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩, ?_, ?_⟩
      · simp [totalBlockCost]
      · apply multilinear_unique_of_evalBool_eq
        intro y
        change evalBoolPoly (substBlocks Fin.elim0 Q) y =
          MultilinearPoly.eval (0 : ZModMLPoly (p ^ k) 0) (MultilinearPoly.boolVecToRing y)
        rw [substBlocks_evalBool (fun j => Fin.elim0 j) Q y]
        have hba : blockAssign (n := n) Fin.elim0 y = (fun _ => false) := by
          funext i
          dsimp only [blockAssign]
          exact decide_eq_false (fun ⟨j, _⟩ => Fin.elim0 j)
        rw [hba]
        change Q.evalBool (fun _ => false) = _
        rw [hQzero]
        simp [MultilinearPoly.eval]
  | B + 1, hle => by
      have htot : totalBlockCost (p ^ k) d (B + 1) =
          totalBlockCost (p ^ k) d B + stepBlockCost (p ^ k) d B := by
        simp [totalBlockCost, Finset.sum_range_succ]
      have hleB : totalBlockCost (p ^ k) d B ≤ n := by omega
      obtain ⟨T, hT, hTcard, hTzero⟩ := extract_vanishing_blocks_primePow hQdeg hQzero B hleB
      let avail : Finset (Fin n) := (Finset.univ.biUnion T)ᶜ
      have havail : stepBlockCost (p ^ k) d B ≤ avail.card := by
        have hc : avail.card = n - (Finset.univ.biUnion T).card := by
          dsimp only [avail]
          rw [Finset.card_compl, Fintype.card_fin]
        omega
      obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq havail
      have hUdisj : Disjoint (Finset.univ.biUnion T) U :=
        Disjoint.mono_right hUsub disjoint_compl_right
      obtain ⟨W, hWU, hWne, hsnocZero⟩ :=
        extend_vanishing_block_primePow hT hUdisj hUcard hQdeg hTzero
      refine ⟨Fin.snoc T W, ?_, ?_, hsnocZero⟩
      · refine ⟨?_, ?_⟩
        · intro j
          refine Fin.lastCases ?_ (fun j₀ => ?_) j
          · simpa [Fin.snoc_last] using hWne
          · simpa [Fin.snoc_castSucc] using hT.1 j₀
        · intro j₁ j₂
          refine Fin.lastCases ?_ (fun i₁ => ?_) j₁ <;> refine Fin.lastCases ?_ (fun i₂ => ?_) j₂ <;> intro hne
          · exact absurd rfl hne
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact (Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem T (Finset.mem_univ i₂))
              hUdisj.symm).mono_left hWU
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact (Finset.disjoint_of_subset_left (Finset.subset_biUnion_of_mem T (Finset.mem_univ i₁))
              hUdisj).mono_right hWU
          · simp only [Fin.snoc_castSucc]
            exact hT.2 (fun heq => hne (congrArg Fin.castSucc heq))
      · have hbi : Finset.univ.biUnion (Fin.snoc T W) ⊆ Finset.univ.biUnion T ∪ U := by
          intro i hi
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi
          refine Fin.lastCases ?_ (fun j₀ => ?_) j hj
          · simp only [Fin.snoc_last]
            intro hiW; exact Finset.mem_union_right _ (hWU hiW)
          · simp only [Fin.snoc_castSucc]
            intro hiT; exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, hiT⟩)
        calc
          (Finset.univ.biUnion (Fin.snoc T W)).card
            ≤ (Finset.univ.biUnion T ∪ U).card := Finset.card_le_card hbi
          _ ≤ (Finset.univ.biUnion T).card + U.card := Finset.card_union_le _ _
          _ ≤ totalBlockCost (p ^ k) d B + stepBlockCost (p ^ k) d B := by omega
          _ = totalBlockCost (p ^ k) d (B + 1) := htot.symm

private theorem evalBool_mapRingHom_zmod {m₁ m₂ n : Nat} (f : ZMod m₁ →+* ZMod m₂)
    (P : ZModMLPoly m₁ n) (x : Fin n → Bool) :
    ZModMLPoly.evalBool (MultilinearPoly.mapRingHom f P) x = f (P.evalBool x) := by
  have hvec : MultilinearPoly.boolVecToRing (R := ZMod m₂) x =
      fun i => f (MultilinearPoly.boolVecToRing (R := ZMod m₁) x i) := by
    funext i
    cases hx : x i <;> simp [MultilinearPoly.boolVecToRing, MultilinearPoly.boolToRing, hx]
  dsimp only [ZModMLPoly.evalBool]
  rw [hvec, MultilinearPoly.eval_mapRingHom]

/-- **Prime-Power Factor Elimination Step (`eliminate_primePow_factor`):**
If `m = p ^ k * m'` with `Nat.Coprime (p ^ k) m'` (`p` prime, `1 ≤ k`, `1 ≤ m'`), and
`P : ZModMLPoly m n` weakly represents `OR_n` with `P.degLe d`, and `totalBlockCost (p ^ k) d B ≤ n`,
then there exists `P' : ZModMLPoly m' B` with `P'.degLe d` weakly representing `OR_B` modulo `m'`. -/
theorem eliminate_primePow_factor {p k m' n d B : Nat} [Fact p.Prime]
    (hcop : Nat.Coprime (p ^ k) m')
    {P : ZModMLPoly (p ^ k * m') n} (hP : WeakModPolyRep (p ^ k * m') n (orFin n) P)
    (hPdeg : P.degLe d) (hbudget : totalBlockCost (p ^ k) d B ≤ n) :
    ∃ P' : ZModMLPoly m' B, P'.degLe d ∧ WeakModPolyRep m' B (orFin B) P' := by
  let castQ : ZMod (p ^ k * m') →+* ZMod (p ^ k) := ZMod.castHom (dvd_mul_right (p ^ k) m') (ZMod (p ^ k))
  let castM' : ZMod (p ^ k * m') →+* ZMod m' := ZMod.castHom (dvd_mul_left m' (p ^ k)) (ZMod m')
  let Q : ZModMLPoly (p ^ k) n := MultilinearPoly.mapRingHom castQ P
  have hQdeg : Q.degLe d := fun S hS => by simp [Q, MultilinearPoly.mapRingHom, hPdeg S hS]
  have hQzero : Q.evalBool (fun _ => false) = 0 := by
    have hP0 : P.evalBool (fun _ => false) = 0 :=
      (hP (fun _ => false)).mpr ((orFin_eq_false_iff _).mpr fun _ => rfl)
    rw [show Q.evalBool (fun _ => false) = castQ (P.evalBool (fun _ => false)) from
      evalBool_mapRingHom_zmod castQ P (fun _ => false), hP0, map_zero]
  obtain ⟨T, hT, _, hTzero⟩ := extract_vanishing_blocks_primePow hQdeg hQzero B hbudget
  let Pblk : ZModMLPoly (p ^ k * m') B := substBlocks T P
  have hPblk_weak : WeakModPolyRep (p ^ k * m') B (orFin B) Pblk :=
    substBlocks_weakModPolyRep_or hT hP
  have hPblk_deg : Pblk.degLe d := substBlocks_degLe hT.2 hPdeg
  let P' : ZModMLPoly m' B := MultilinearPoly.mapRingHom castM' Pblk
  refine ⟨P', fun S hS => by simp [P', MultilinearPoly.mapRingHom, hPblk_deg S hS], ?_⟩
  intro y
  have hmapM' : P'.evalBool y = castM' (Pblk.evalBool y) := evalBool_mapRingHom_zmod castM' Pblk y
  have hmapQ : castQ (Pblk.evalBool y) = 0 := by
    rw [← evalBool_mapRingHom_zmod castQ Pblk y]
    have hcomm : MultilinearPoly.mapRingHom castQ Pblk = substBlocks T Q :=
      substBlocks_mapRingHom castQ T P
    rw [hcomm, hTzero]
    simp [ZModMLPoly.evalBool, MultilinearPoly.eval]
  rw [hmapM', ← hPblk_weak y]
  constructor
  · intro hM'0
    apply (ZMod.chineseRemainder hcop).injective
    rw [map_zero]
    exact Prod.ext (by simpa [ZMod.chineseRemainder, castQ] using hmapQ)
      (by simpa [ZMod.chineseRemainder, castM'] using hM'0)
  · intro h0
    rw [h0, map_zero]

/-! ## Section 3: Budget Upper Bounds & Unconditional Composite-Modulus Lower Bounds -/

/-- Exponential budget bound: `stepBlockCost q d t ≤ q * d * 2 ^ t` for `1 ≤ q`, `1 ≤ d`. -/
theorem stepBlockCost_le_exp {q d : Nat} (hq : 1 ≤ q) (hd : 1 ≤ d) (t : Nat) :
    stepBlockCost q d t ≤ q * d * 2 ^ t := by
  dsimp only [stepBlockCost]
  have hsum : (∑ I ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun I => I.card < d),
      (d - I.card)) ≤ d * 2 ^ t := by
    calc
      ∑ I ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun I => I.card < d), (d - I.card)
        ≤ ∑ _I ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun I => I.card < d), d :=
          Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
      _ ≤ ∑ _I ∈ (Finset.univ : Finset (Fin t)).powerset, d :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ((Finset.univ : Finset (Fin t)).powerset).card * d := by simp
      _ = d * 2 ^ t := by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin, mul_comm]
  have h1 : (q - 1) * (∑ I ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun I => I.card < d),
      (d - I.card)) ≤ (q - 1) * (d * 2 ^ t) := Nat.mul_le_mul_left (q - 1) hsum
  have hpos : 1 ≤ d * 2 ^ t := Nat.mul_pos hd (Nat.pow_pos (by decide))
  have hsplit : (q - 1) * (d * 2 ^ t) + d * 2 ^ t = q * (d * 2 ^ t) := by
    cases q with
    | zero => omega
    | succ q' => simp [Nat.succ_mul]
  rw [mul_assoc]
  omega

/-- Exponential total-cost bound: `totalBlockCost q d B < q * d * 2 ^ B` for `1 ≤ q`, `1 ≤ d`. -/
theorem totalBlockCost_lt_exp {q d B : Nat} (hq : 1 ≤ q) (hd : 1 ≤ d) :
    totalBlockCost q d B < q * d * 2 ^ B := by
  have hgeom : ∀ m : Nat, (∑ t ∈ Finset.range m, 2 ^ t) + 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, Nat.pow_succ]
        omega
  have hsum : totalBlockCost q d B ≤ q * d * ∑ t ∈ Finset.range B, 2 ^ t := by
    dsimp only [totalBlockCost]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => stepBlockCost_le_exp hq hd t
  have hlt : ∑ t ∈ Finset.range B, 2 ^ t < 2 ^ B := by
    have := hgeom B; omega
  have hqd : 0 < q * d := Nat.mul_pos hq hd
  exact Nat.lt_of_le_of_lt hsum (Nat.mul_lt_mul_of_pos_left hlt hqd)

/-- Binomial truncation bound: `∑_{k < d} C(t, k) ≤ (t + 1) ^ (d - 1)` for every `t` and `d ≥ 1`. -/
theorem sum_choose_lt_le_pow {d : Nat} (hd : 1 ≤ d) (t : Nat) :
    (∑ k ∈ Finset.range d, t.choose k) ≤ (t + 1) ^ (d - 1) := by
  have hbin : (t + 1) ^ (d - 1) = ∑ k ∈ Finset.range d, (d - 1).choose k * t ^ k := by
    have hd1 : d - 1 + 1 = d := by omega
    rw [← hd1, add_pow]
    refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  rw [hbin]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkle : k ≤ d - 1 := by
    have := Finset.mem_range.mp hk; omega
  have hch_pos : 1 ≤ (d - 1).choose k := Nat.choose_pos hkle
  have hpow : t.choose k ≤ t ^ k := by
    calc
      t.choose k ≤ k.factorial * t.choose k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
      _ = t.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose t k).symm
      _ ≤ t ^ k := Nat.descFactorial_le_pow t k
  calc
    t.choose k = 1 * t.choose k := (Nat.one_mul _).symm
    _ ≤ (d - 1).choose k * t ^ k := Nat.mul_le_mul hch_pos hpow

/-- Polynomial-in-`t` step-cost bound: `stepBlockCost q d t ≤ q * d * (t + 1) ^ (d - 1)`
for `1 ≤ q`, `1 ≤ d`. -/
theorem stepBlockCost_le_pow {q d : Nat} (hq : 1 ≤ q) (hd : 1 ≤ d) (t : Nat) :
    stepBlockCost q d t ≤ q * d * (t + 1) ^ (d - 1) := by
  dsimp only [stepBlockCost]
  have hcard : ((Finset.univ : Finset (Fin t)).powerset.filter (fun I => I.card < d)).card =
      ∑ k ∈ Finset.range d, t.choose k := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Finset.card)
      (s := (Finset.univ : Finset (Fin t)).powerset.filter (fun I => I.card < d))
      (t := Finset.range d) (fun I hI => Finset.mem_range.mpr (Finset.mem_filter.mp hI).2)
    rw [hfib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k < d := Finset.mem_range.mp hk
    have heq : ((Finset.univ : Finset (Fin t)).powerset.filter (fun I => I.card < d)).filter
        (fun I => I.card = k) = Finset.powersetCard k (Finset.univ : Finset (Fin t)) := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      exact ⟨fun ⟨_, h2⟩ => h2, fun h2 => ⟨h2 ▸ hkd, h2⟩⟩
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsum : (∑ I ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun I => I.card < d),
      (d - I.card)) ≤ d * (t + 1) ^ (d - 1) := by
    calc
      ∑ I ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun I => I.card < d), (d - I.card)
        ≤ ∑ _I ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun I => I.card < d), d :=
          Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
      _ = ((Finset.univ : Finset (Fin t)).powerset.filter (fun I => I.card < d)).card * d := by simp
      _ = d * ∑ k ∈ Finset.range d, t.choose k := by rw [hcard, mul_comm]
      _ ≤ d * (t + 1) ^ (d - 1) := Nat.mul_le_mul_left d (sum_choose_lt_le_pow hd t)
  have h1 : (q - 1) * (∑ I ∈ (Finset.univ : Finset (Fin t)).powerset.filter (fun I => I.card < d),
      (d - I.card)) ≤ (q - 1) * (d * (t + 1) ^ (d - 1)) := Nat.mul_le_mul_left (q - 1) hsum
  have hpos : 1 ≤ d * (t + 1) ^ (d - 1) := Nat.mul_pos hd (Nat.pow_pos (Nat.succ_pos t))
  have hsplit : (q - 1) * (d * (t + 1) ^ (d - 1)) + d * (t + 1) ^ (d - 1) =
      q * (d * (t + 1) ^ (d - 1)) := by
    cases q with
    | zero => omega
    | succ q' => simp [Nat.succ_mul]
  rw [mul_assoc]
  omega

/-- Polynomial-in-`B` total-cost bound: `totalBlockCost q d B ≤ q * d * B ^ d` for `1 ≤ q`, `1 ≤ d`. -/
theorem totalBlockCost_le_pow {q d B : Nat} (hq : 1 ≤ q) (hd : 1 ≤ d) :
    totalBlockCost q d B ≤ q * d * B ^ d := by
  dsimp only [totalBlockCost]
  calc
    ∑ t ∈ Finset.range B, stepBlockCost q d t
      ≤ ∑ _t ∈ Finset.range B, q * d * B ^ (d - 1) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have htle : t + 1 ≤ B := Finset.mem_range.mp ht
        exact Nat.le_trans (stepBlockCost_le_pow hq hd t)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htle (d - 1)))
    _ = B * (q * d * B ^ (d - 1)) := by simp
    _ = q * d * (B * B ^ (d - 1)) := by ring
    _ = q * d * B ^ d := by
        have hd1 : d - 1 + 1 = d := by omega
        rw [mul_comm B (B ^ (d - 1)), ← pow_succ, hd1]

/-- Any weak `MOD_m` representation of `OR_n` for `n ≥ 1` has degree at least `1`. -/
theorem weakModPolyRep_or_degree_pos {m n : Nat} (hn : 1 ≤ n)
    {P : ZModMLPoly m n} (hP : WeakModPolyRep m n (orFin n) P) :
    1 ≤ P.degree := by
  by_contra h0
  have hd0 : P.degree = 0 := by omega
  have hdeg0 : P.degLe 0 := hd0 ▸ P.degLe_degree
  have hP0 : P.evalBool (fun _ => false) = 0 :=
    (hP (fun _ => false)).mpr ((orFin_eq_false_iff _).mpr fun _ => rfl)
  have hconst : ∀ x : Fin n → Bool, P.evalBool x = P ∅ := by
    intro x
    dsimp only [ZModMLPoly.evalBool, MultilinearPoly.eval]
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro S _ hSne
      rw [hdeg0 S (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ ∅) h
  have hPempty : P ∅ = 0 := by rw [← hconst (fun _ => false), hP0]
  have hP1 : P.evalBool (fun _ => true) = 0 := by rw [hconst, hPempty]
  have hf : orFin n (fun _ => true) = false := (hP (fun _ => true)).mp hP1
  have hfalse0 := (orFin_eq_false_iff _).mp hf ⟨0, hn⟩
  cases hfalse0

/-- **Two-Prime-Power Logarithmic Degree Lower Bound (`bs94_two_prime_power_or_log_degree_lb`):**
For ANY two distinct primes `p₁ ≠ p₂`, exponents `k₁, k₂ ≥ 1`, modulus `m = p₁ ^ k₁ * p₂ ^ k₂`,
and `n ≥ 1`, every weak `MOD_m` representation `P` of `OR_n` satisfies
`n < p₁ ^ k₁ * P.degree * 2 ^ ((p₂ ^ k₂ - 1) * P.degree + 1)` (unconditional `Ω_m(log n)`). -/
theorem bs94_two_prime_power_or_log_degree_lb {p₁ p₂ k₁ k₂ n : Nat}
    [Fact p₁.Prime] [Fact p₂.Prime] (hne : p₁ ≠ p₂) (_hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hn : 1 ≤ n)
    {P : ZModMLPoly (p₁ ^ k₁ * p₂ ^ k₂) n}
    (hP : WeakModPolyRep (p₁ ^ k₁ * p₂ ^ k₂) n (orFin n) P) :
    n < p₁ ^ k₁ * P.degree * 2 ^ ((p₂ ^ k₂ - 1) * P.degree + 1) := by
  have hp₁ : p₁.Prime := Fact.out
  have hp₂ : p₂.Prime := Fact.out
  have hq₁ : 1 ≤ p₁ ^ k₁ := Nat.pow_pos hp₁.pos
  have hd1 : 1 ≤ P.degree := weakModPolyRep_or_degree_pos hn hP
  have hcop : Nat.Coprime (p₁ ^ k₁) (p₂ ^ k₂) :=
    ((Nat.coprime_primes hp₁ hp₂).mpr hne).pow k₁ k₂
  let B := (p₂ ^ k₂ - 1) * P.degree + 1
  by_contra hge
  push Not at hge
  have hlt : totalBlockCost (p₁ ^ k₁) P.degree B < n :=
    Nat.lt_of_lt_of_le (totalBlockCost_lt_exp hq₁ hd1) hge
  obtain ⟨P', hP'deg, hP'weak⟩ :=
    eliminate_primePow_factor hcop hP P.degLe_degree (Nat.le_of_lt hlt)
  have hlb := or_weakRep_primePow_deg_linear hk₂ hP'weak
  have hP'le : P'.degree ≤ P.degree := P'.degree_le_of_degLe hP'deg
  have hmul : (p₂ ^ k₂ - 1) * P'.degree ≤ (p₂ ^ k₂ - 1) * P.degree :=
    Nat.mul_le_mul_left _ hP'le
  dsimp only [B] at hlb
  omega

/-- **Unconditional `MOD_6` `Ω(log n)` Degree Lower Bound (`bs94_mod6_or_log_degree_lb`):**
For EVERY `n ≥ 1` and EVERY weak `MOD_6` representation `P` of `OR_n` (or zero-set `AND_n`):
1. `n < 6 * P.degree * 2 ^ P.degree`, and
2. `Nat.log 2 n ≤ 2 * P.degree + 3`. -/
theorem bs94_mod6_or_log_degree_lb {n : Nat} (hn : 1 ≤ n) :
    (∀ P : ZModMLPoly 6 n, WeakModPolyRep 6 n (orFin n) P →
      n < 6 * P.degree * 2 ^ P.degree ∧ Nat.log 2 n ≤ 2 * P.degree + 3) ∧
    (∀ P : ZModMLPoly 6 n, ZeroSetWeakModPolyRep 6 n (andFin n) P →
      n < 6 * P.degree * 2 ^ P.degree ∧ Nat.log 2 n ≤ 2 * P.degree + 3) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hcore : ∀ P : ZModMLPoly 6 n, WeakModPolyRep 6 n (orFin n) P →
      n < 6 * P.degree * 2 ^ P.degree ∧ Nat.log 2 n ≤ 2 * P.degree + 3 := by
    intro P hP
    have h6 : (3 ^ 1 * 2 ^ 1 : Nat) = 6 := by decide
    have hbound : n < 3 ^ 1 * P.degree * 2 ^ ((2 ^ 1 - 1) * P.degree + 1) :=
      bs94_two_prime_power_or_log_degree_lb (p₁ := 3) (p₂ := 2) (k₁ := 1) (k₂ := 1)
        (by decide) le_rfl le_rfl hn hP
    have hlt1 : n < 6 * P.degree * 2 ^ P.degree := by
      have hrew : 3 ^ 1 * P.degree * 2 ^ ((2 ^ 1 - 1) * P.degree + 1) =
          6 * P.degree * 2 ^ P.degree := by
        simp [Nat.pow_succ]; ring
      rwa [hrew] at hbound
    have hlt2 : n < 2 ^ (2 * P.degree + 4) := by
      have hdlt : P.degree < 2 ^ P.degree := Nat.lt_two_pow_self
      have h6lt : 6 < 2 ^ 3 := by decide
      calc
        n < 6 * P.degree * 2 ^ P.degree := hlt1
        _ ≤ 8 * 2 ^ P.degree * 2 ^ P.degree := by
            have h6le : 6 ≤ 8 := by decide
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h6le (Nat.le_of_lt hdlt))
        _ = 2 ^ (2 * P.degree + 3) := by
            have : 8 = 2 ^ 3 := by decide
            rw [this, show 2 * P.degree + 3 = 3 + P.degree + P.degree by omega,
              Nat.pow_add, Nat.pow_add]
        _ < 2 ^ (2 * P.degree + 4) := Nat.pow_lt_pow_right (by decide) (by omega)
    have hlog : Nat.log 2 n < 2 * P.degree + 4 := Nat.log_lt_of_lt_pow (by omega) hlt2
    exact ⟨hlt1, by omega⟩
  refine ⟨hcore, fun P hP => ?_⟩
  have hor := weakModPolyRep_or_of_nand ((zeroSetWeakModPolyRep_and_iff_weak_nand P).mp hP)
  have hdeg := degree_complementInputsPoly P
  simpa [hdeg] using hcore (complementInputsPoly P) hor

/-- Valid prime-power factorization list `qs` of a modulus `M`: each entry `(p, k)` has prime `p`,
exponent `k ≥ 1`, and distinct primes. -/
def ValidPrimePowList (qs : List (Nat × Nat)) : Prop :=
  (qs.map Prod.fst).Nodup ∧ ∀ pk ∈ qs, pk.1.Prime ∧ 1 ≤ pk.2

/-- Product of the prime powers in a factorization list `qs`. -/
def primePowListProd (qs : List (Nat × Nat)) : Nat :=
  (qs.map fun pk => pk.1 ^ pk.2).prod

private theorem coprime_head_tail_primePowList {p k : Nat} {rest : List (Nat × Nat)}
    (h : ValidPrimePowList ((p, k) :: rest)) :
    Nat.Coprime (p ^ k) (primePowListProd rest) := by
  have hp : p.Prime := (h.2 (p, k) (List.mem_cons_self ..)).1
  have hnd : p ∉ rest.map Prod.fst := (List.nodup_cons.mp h.1).1
  dsimp only [primePowListProd]
  refine Nat.coprime_list_prod_right_iff.mpr fun q hq => ?_
  obtain ⟨pk, hpk, rfl⟩ := List.mem_map.mp hq
  have hqpr : pk.1.Prime := (h.2 pk (List.mem_cons_of_mem _ hpk)).1
  have hne : p ≠ pk.1 := fun heq => hnd (List.mem_map.mpr ⟨pk, hpk, heq.symm⟩)
  exact ((Nat.coprime_primes hp hqpr).mpr hne).pow k pk.2

private theorem primePowListProd_ge_two {qs : List (Nat × Nat)} (hne : qs ≠ [])
    (h : ValidPrimePowList qs) : 2 ≤ primePowListProd qs := by
  cases qs with
  | nil => exact absurd rfl hne
  | cons pk rest =>
      have ⟨hp, hk⟩ := h.2 pk (List.mem_cons_self ..)
      have hhead : 2 ≤ pk.1 ^ pk.2 := by
        calc 2 ≤ pk.1 ^ 1 := by rw [pow_one]; exact hp.two_le
          _ ≤ pk.1 ^ pk.2 := Nat.pow_le_pow_right hp.pos hk
      have htail : 1 ≤ primePowListProd rest := by
        dsimp only [primePowListProd]
        refine Nat.pos_of_ne_zero (List.prod_ne_zero fun h0 => ?_)
        obtain ⟨ab, hab, heq⟩ := List.mem_map.mp h0
        exact Nat.ne_of_gt (Nat.pow_pos (h.2 ab (List.mem_cons_of_mem _ hab)).1.pos) heq
      dsimp only [primePowListProd]
      rw [List.map_cons, List.prod_cons]
      exact Nat.le_trans hhead (Nat.le_mul_of_pos_right _ htail)

private theorem nat_le_two_pow (a : Nat) : a ≤ 2 ^ a :=
  Nat.le_of_lt Nat.lt_two_pow_self

private def castModPoly {m₁ m₂ n : Nat} (h : m₁ = m₂) (P : ZModMLPoly m₁ n) : ZModMLPoly m₂ n :=
  h ▸ P

private theorem castModPoly_degree {m₁ m₂ n : Nat} (h : m₁ = m₂) (P : ZModMLPoly m₁ n) :
    (castModPoly h P).degree = P.degree := by
  subst h; rfl

private theorem castModPoly_degLe {m₁ m₂ n d : Nat} (h : m₁ = m₂) {P : ZModMLPoly m₁ n}
    (hd : P.degLe d) : (castModPoly h P).degLe d := by
  subst h; exact hd

private theorem castModPoly_weakModPolyRep {m₁ m₂ n : Nat} (h : m₁ = m₂)
    {f : (Fin n → Bool) → Bool} {P : ZModMLPoly m₁ n}
    (hP : WeakModPolyRep m₁ n f P) : WeakModPolyRep m₂ n f (castModPoly h P) := by
  subst h; exact hP

/-- **General `r`-Prime-Factor Composite Degree Lower Bound on Factorization Lists:**
For ANY valid factorization list `qs` of length `r ≥ 2` with product `M = primePowListProd qs`,
and any `n ≥ 1`, every weak `MOD_M` representation `P` of `OR_n` satisfies
`n < 2 ^ (qs.length * (M + 1) * P.degree ^ (qs.length - 1))`. -/
theorem composite_primePowList_deg_lb :
    ∀ (qs : List (Nat × Nat)), 2 ≤ qs.length → ValidPrimePowList qs →
      ∀ (n : Nat), 1 ≤ n → ∀ (P : ZModMLPoly (primePowListProd qs) n),
        WeakModPolyRep (primePowListProd qs) n (orFin n) P →
        n < 2 ^ (qs.length * (primePowListProd qs + 1) * P.degree ^ (qs.length - 1))
  | [], hlen, _, _, _, _, _ => by simp at hlen
  | [_], hlen, _, _, _, _, _ => by simp at hlen
  | [(p₁, k₁), (p₂, k₂)], _, hval, n, hn, P, hP => by
      have ⟨hp₁, hk₁⟩ := hval.2 (p₁, k₁) (by simp)
      have ⟨hp₂, hk₂⟩ := hval.2 (p₂, k₂) (by simp)
      have : Fact p₁.Prime := ⟨hp₁⟩
      have : Fact p₂.Prime := ⟨hp₂⟩
      have hne : p₁ ≠ p₂ := by
        have hnd := hval.1
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton] at hnd
        exact hnd.1
      have hM : primePowListProd [(p₁, k₁), (p₂, k₂)] = p₁ ^ k₁ * p₂ ^ k₂ := by
        simp [primePowListProd]
      let P' := castModPoly hM P
      have hP' : WeakModPolyRep (p₁ ^ k₁ * p₂ ^ k₂) n (orFin n) P' :=
        castModPoly_weakModPolyRep hM hP
      have hdeg_eq : P'.degree = P.degree := castModPoly_degree hM P
      have hd1 : 1 ≤ P.degree := hdeg_eq ▸ weakModPolyRep_or_degree_pos hn hP'
      have hlt := bs94_two_prime_power_or_log_degree_lb hne hk₁ hk₂ hn hP'
      rw [hdeg_eq] at hlt
      let M := p₁ ^ k₁ * p₂ ^ k₂
      have hq₁le : p₁ ^ k₁ ≤ M := Nat.le_mul_of_pos_right _ (Nat.pow_pos hp₂.pos)
      have hq₂le : p₂ ^ k₂ ≤ M := Nat.le_mul_of_pos_left _ (Nat.pow_pos hp₁.pos)
      have hexp_le : p₁ ^ k₁ + P.degree + ((p₂ ^ k₂ - 1) * P.degree + 1) ≤ 2 * (M + 1) * P.degree := by
        have h1 : p₁ ^ k₁ ≤ M * P.degree := Nat.le_trans hq₁le (Nat.le_mul_of_pos_right _ hd1)
        have h2 : (p₂ ^ k₂ - 1) * P.degree ≤ M * P.degree :=
          Nat.mul_le_mul_right _ (Nat.le_trans (Nat.sub_le _ _) hq₂le)
        have h3 : P.degree + 1 ≤ 2 * P.degree := by omega
        calc
          p₁ ^ k₁ + P.degree + ((p₂ ^ k₂ - 1) * P.degree + 1)
            = p₁ ^ k₁ + (p₂ ^ k₂ - 1) * P.degree + (P.degree + 1) := by omega
          _ ≤ M * P.degree + M * P.degree + 2 * P.degree := by omega
          _ = 2 * (M + 1) * P.degree := by ring
      have hfin : n < 2 ^ (2 * (M + 1) * P.degree) := by
        calc
          n < p₁ ^ k₁ * P.degree * 2 ^ ((p₂ ^ k₂ - 1) * P.degree + 1) := hlt
          _ ≤ 2 ^ (p₁ ^ k₁) * 2 ^ P.degree * 2 ^ ((p₂ ^ k₂ - 1) * P.degree + 1) := by
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (nat_le_two_pow _) (nat_le_two_pow _))
          _ = 2 ^ (p₁ ^ k₁ + P.degree + ((p₂ ^ k₂ - 1) * P.degree + 1)) := by
              rw [← Nat.pow_add, ← Nat.pow_add]
          _ ≤ 2 ^ (2 * (M + 1) * P.degree) := Nat.pow_le_pow_right (by decide) hexp_le
      simpa [hM, M] using hfin
  | (p, k) :: a :: b :: rest, _, hval, n, hn, P, hP => by
      let tail := a :: b :: rest
      have htail_len : 2 ≤ tail.length := by simp [tail]
      have htail_val : ValidPrimePowList tail :=
        ⟨(List.nodup_cons.mp hval.1).2, fun pk hpk => hval.2 pk (List.mem_cons_of_mem _ hpk)⟩
      have ⟨hp, _hk⟩ := hval.2 (p, k) (List.mem_cons_self ..)
      have : Fact p.Prime := ⟨hp⟩
      have hqpos : 1 ≤ p ^ k := Nat.pow_pos hp.pos
      have hM_eq : primePowListProd ((p, k) :: tail) = p ^ k * primePowListProd tail := by
        simp [primePowListProd, tail]
      have hd1 : 1 ≤ P.degree := weakModPolyRep_or_degree_pos hn hP
      let M := primePowListProd ((p, k) :: tail)
      let M' := primePowListProd tail
      let r' := tail.length
      let B := 2 ^ (r' * (M' + 1) * P.degree ^ (r' - 1))
      have hB1 : 1 ≤ B := Nat.pow_pos (by decide)
      have hlt_tot : n < totalBlockCost (p ^ k) P.degree B := by
        by_contra hge
        push Not at hge
        have hcop : Nat.Coprime (p ^ k) M' := coprime_head_tail_primePowList hval
        let Pcast := castModPoly hM_eq P
        have hPcast_weak : WeakModPolyRep (p ^ k * M') n (orFin n) Pcast :=
          castModPoly_weakModPolyRep hM_eq hP
        have hPcast_deg : Pcast.degLe P.degree := castModPoly_degLe hM_eq P.degLe_degree
        obtain ⟨P', hP'deg, hP'weak⟩ :=
          eliminate_primePow_factor hcop hPcast_weak hPcast_deg hge
        have hih := composite_primePowList_deg_lb tail htail_len htail_val B hB1 P' hP'weak
        have hP'le : P'.degree ≤ P.degree := P'.degree_le_of_degLe hP'deg
        have hexp_le : r' * (M' + 1) * P'.degree ^ (r' - 1) ≤
            r' * (M' + 1) * P.degree ^ (r' - 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP'le _)
        have hBle : 2 ^ (r' * (M' + 1) * P'.degree ^ (r' - 1)) ≤ B :=
          Nat.pow_le_pow_right (by decide) hexp_le
        have hltB : B < B := Nat.lt_of_lt_of_le hih hBle
        exact Nat.lt_irrefl B hltB
      have hM'le : M' ≤ M := by
        dsimp only [M, M']
        rw [hM_eq]
        exact Nat.le_mul_of_pos_left _ hqpos
      have hqle : p ^ k ≤ M := by
        dsimp only [M]
        rw [hM_eq]
        exact Nat.le_mul_of_pos_right _ (Nat.le_trans (by decide : 1 ≤ 2)
          (primePowListProd_ge_two (by simp [tail]) htail_val))
      have hpow_bound : totalBlockCost (p ^ k) P.degree B ≤ p ^ k * P.degree * B ^ P.degree :=
        totalBlockCost_le_pow hqpos hd1
      have hr'_eq : ((p, k) :: tail).length = r' + 1 := rfl
      have hexp_main : p ^ k + P.degree + (r' * (M' + 1) * P.degree ^ (r' - 1)) * P.degree ≤
          (r' + 1) * (M + 1) * P.degree ^ r' := by
        have hpow_r : P.degree ^ (r' - 1) * P.degree = P.degree ^ r' := by
          have hr1 : r' - 1 + 1 = r' := by omega
          rw [← pow_succ, hr1]
        have hterm1 : (r' * (M' + 1) * P.degree ^ (r' - 1)) * P.degree ≤
            r' * (M + 1) * P.degree ^ r' := by
          rw [mul_assoc, hpow_r]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hM'le 1))
        have hterm2 : p ^ k + P.degree ≤ (M + 1) * P.degree ^ r' := by
          have h1 : P.degree ^ 1 ≤ P.degree ^ r' := Nat.pow_le_pow_right hd1 (by omega)
          rw [pow_one] at h1
          have h2 : p ^ k ≤ M * P.degree ^ r' :=
            Nat.le_trans hqle (Nat.le_mul_of_pos_right _ (Nat.pow_pos hd1))
          have h3 : P.degree ≤ 1 * P.degree ^ r' := by simpa using h1
          calc
            p ^ k + P.degree ≤ M * P.degree ^ r' + 1 * P.degree ^ r' := Nat.add_le_add h2 h3
            _ = (M + 1) * P.degree ^ r' := by ring
        calc
          p ^ k + P.degree + (r' * (M' + 1) * P.degree ^ (r' - 1)) * P.degree
            ≤ (M + 1) * P.degree ^ r' + r' * (M + 1) * P.degree ^ r' := Nat.add_le_add hterm2 hterm1
          _ = (r' + 1) * (M + 1) * P.degree ^ r' := by ring
      have hfin : n < 2 ^ ((r' + 1) * (M + 1) * P.degree ^ r') := by
        calc
          n < totalBlockCost (p ^ k) P.degree B := hlt_tot
          _ ≤ p ^ k * P.degree * B ^ P.degree := hpow_bound
          _ ≤ 2 ^ (p ^ k) * 2 ^ P.degree * B ^ P.degree :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (nat_le_two_pow _) (nat_le_two_pow _))
          _ = 2 ^ (p ^ k + P.degree + (r' * (M' + 1) * P.degree ^ (r' - 1)) * P.degree) := by
              dsimp only [B]
              rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
          _ ≤ 2 ^ ((r' + 1) * (M + 1) * P.degree ^ r') := Nat.pow_le_pow_right (by decide) hexp_main
      have hgoal : ((p, k) :: a :: b :: rest).length * (primePowListProd ((p, k) :: a :: b :: rest) + 1) *
          P.degree ^ (((p, k) :: a :: b :: rest).length - 1) = (r' + 1) * (M + 1) * P.degree ^ r' := by
        change (r' + 1) * (M + 1) * P.degree ^ (r' + 1 - 1) = _
        simp
      rw [hgoal]
      exact hfin

/-- **Unconditional Composite-Modulus Degree Lower Bound (`bs94_composite_mod_degree_lb`):**
For EVERY composite integer `m ≥ 2` having `r = m.primeFactors.card ≥ 2` distinct prime factors,
and EVERY `n ≥ 1`, every weak `MOD_m` representation `P` of `OR_n` (or zero-set `AND_n`) satisfies:
1. `n < 2 ^ (r * (m + 1) * P.degree ^ (r - 1))`, and
2. `Nat.log 2 n < r * (m + 1) * P.degree ^ (r - 1)`
(yielding `P.degree = Ω_m((log n)^{1/(r - 1)})`, specializing to `Ω_m(log n)` at `r = 2`, and
ruling out constant degree `d = O(1)` unconditionally for EVERY composite modulus `m`). -/
theorem bs94_composite_mod_degree_lb {m n : Nat} (hm : 2 ≤ m) (hr : 2 ≤ m.primeFactors.card)
    (hn : 1 ≤ n) :
    (∀ P : ZModMLPoly m n, WeakModPolyRep m n (orFin n) P →
      n < 2 ^ (m.primeFactors.card * (m + 1) * P.degree ^ (m.primeFactors.card - 1)) ∧
      Nat.log 2 n < m.primeFactors.card * (m + 1) * P.degree ^ (m.primeFactors.card - 1)) ∧
    (∀ P : ZModMLPoly m n, ZeroSetWeakModPolyRep m n (andFin n) P →
      n < 2 ^ (m.primeFactors.card * (m + 1) * P.degree ^ (m.primeFactors.card - 1)) ∧
      Nat.log 2 n < m.primeFactors.card * (m + 1) * P.degree ^ (m.primeFactors.card - 1)) := by
  let qs : List (Nat × Nat) := m.primeFactors.toList.map fun p => (p, m.factorization p)
  have hqs_len : qs.length = m.primeFactors.card := by
    simp [qs, Finset.length_toList]
  have hqs_val : ValidPrimePowList qs := by
    refine ⟨?_, ?_⟩
    · have hmap : qs.map Prod.fst = m.primeFactors.toList := by
        dsimp only [qs]; rw [List.map_map]; simp [Function.comp_def]
      rw [hmap]
      exact Finset.nodup_toList _
    · intro pk hpk
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpk
      have hpm : p ∈ m.primeFactors := Finset.mem_toList.mp hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpm
      have hexp : 0 < m.factorization p := by
        have hmem : p ∈ m.factorization.support := by
          simpa [Nat.support_factorization] using hpm
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
      exact ⟨hpr, hexp⟩
  have hqs_prod : primePowListProd qs = m := by
    dsimp only [primePowListProd, qs]
    rw [List.map_map]
    simp only [Function.comp_def]
    have h1 : (m.primeFactors.toList.map fun p => p ^ m.factorization p).prod =
        ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      calc
        (m.primeFactors.toList.map fun p => p ^ m.factorization p).prod
          = ∏ p ∈ m.primeFactors.toList.toFinset, p ^ m.factorization p :=
            (List.prod_toFinset _ (Finset.nodup_toList m.primeFactors)).symm
        _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by rw [Finset.toList_toFinset]
    rw [h1]
    have h2 : ∏ p ∈ m.primeFactors, p ^ m.factorization p =
        m.factorization.prod (fun p k => p ^ k) := by
      simp [Finsupp.prod, Nat.support_factorization]
    rw [h2]
    exact Nat.prod_factorization_pow_eq_self (by omega)
  have hcore : ∀ P : ZModMLPoly m n, WeakModPolyRep m n (orFin n) P →
      n < 2 ^ (m.primeFactors.card * (m + 1) * P.degree ^ (m.primeFactors.card - 1)) ∧
      Nat.log 2 n < m.primeFactors.card * (m + 1) * P.degree ^ (m.primeFactors.card - 1) := by
    intro P hP
    let P' := castModPoly hqs_prod.symm P
    have hP' : WeakModPolyRep (primePowListProd qs) n (orFin n) P' :=
      castModPoly_weakModPolyRep hqs_prod.symm hP
    have hdeg_eq : P'.degree = P.degree := castModPoly_degree hqs_prod.symm P
    have hlt := composite_primePowList_deg_lb qs (hqs_len.symm ▸ hr) hqs_val n hn P' hP'
    rw [hdeg_eq, hqs_len, hqs_prod] at hlt
    exact ⟨hlt, Nat.log_lt_of_lt_pow (by omega) hlt⟩
  refine ⟨hcore, fun P hP => ?_⟩
  have hor := weakModPolyRep_or_of_nand ((zeroSetWeakModPolyRep_and_iff_weak_nand P).mp hP)
  have hdeg := degree_complementInputsPoly P
  simpa [hdeg] using hcore (complementInputsPoly P) hor

/-! ## Section 4: Matching BBR94 `O(n^{1/r})` Upper Bound & Prime-Power vs. Composite Separation -/

/-- **Barrington–Beigel–Rudich (`1994`) Composite `O(n^{1/r})` Upper Bound
(`bbr94_composite_or_degree_ub`):**
1. For every non-empty `Nodup` list `ps` of `r` distinct primes with product `M = ps.prod`,
   both `OR_n` and zero-set `AND_n` possess weak `MOD_M` representations of degree at most
   `listMaxNat ps * natFloorRoot ps.length n` (`O_M(n^{1/r})`).
2. At `m = 6 = 2 · 3`, both `OR_n` and zero-set `AND_n` possess weak `MOD_6` representations
   of degree at most `3 * Nat.sqrt n` (`O(√n)`).
3. At `m = 30 = 2 · 3 · 5`, both `OR_n` and zero-set `AND_n` possess weak `MOD_30` representations
   of degree at most `5 * natFloorRoot 3 n` (`O(n^{1/3})`). -/
theorem bbr94_composite_or_degree_ub :
    (∀ (ps : List Nat), ps ≠ [] → ps.Nodup → (∀ p ∈ ps, p.Prime) → ∀ n : Nat,
      (∃ P : ZModMLPoly ps.prod n,
        WeakModPolyRep ps.prod n (orFin n) P ∧
        P.degree ≤ listMaxNat ps * natFloorRoot ps.length n) ∧
      (∃ P : ZModMLPoly ps.prod n,
        ZeroSetWeakModPolyRep ps.prod n (andFin n) P ∧
        P.degree ≤ listMaxNat ps * natFloorRoot ps.length n)) ∧
    (∀ n : Nat,
      (∃ P : ZModMLPoly 6 n, WeakModPolyRep 6 n (orFin n) P ∧ P.degree ≤ 3 * Nat.sqrt n) ∧
      (∃ P : ZModMLPoly 6 n, ZeroSetWeakModPolyRep 6 n (andFin n) P ∧ P.degree ≤ 3 * Nat.sqrt n)) ∧
    (∀ n : Nat,
      (∃ P : ZModMLPoly 30 n, WeakModPolyRep 30 n (orFin n) P ∧ P.degree ≤ 5 * natFloorRoot 3 n) ∧
      (∃ P : ZModMLPoly 30 n, ZeroSetWeakModPolyRep 30 n (andFin n) P ∧
        P.degree ≤ 5 * natFloorRoot 3 n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ps hne hnd hpr n
    obtain ⟨P, hP, hdeg⟩ := bbr94_general_r_primes_weakRep ps hne hnd hpr n
    refine ⟨⟨P, hP, hdeg⟩, ⟨complementInputsPoly P, ?_, ?_⟩⟩
    · exact (zeroSetWeakModPolyRep_and_iff_weak_nand _).mpr (weakModPolyRep_nand_of_or hP)
    · simpa [degree_complementInputsPoly] using hdeg
  · intro n
    obtain ⟨hP, hdeg⟩ := bbr94_weakRep_or_mod6_sqrt_deg n
    refine ⟨⟨bbr94Mod6Poly n, hP, hdeg⟩, ⟨complementInputsPoly (bbr94Mod6Poly n), ?_, ?_⟩⟩
    · exact (zeroSetWeakModPolyRep_and_iff_weak_nand _).mpr (weakModPolyRep_nand_of_or hP)
    · simpa [degree_complementInputsPoly] using hdeg
  · intro n
    obtain ⟨P, hP, hdeg⟩ := bbr94_weakRep_or_mod30_cubeRoot_deg n
    refine ⟨⟨P, hP, hdeg⟩, ⟨complementInputsPoly P, ?_, ?_⟩⟩
    · exact (zeroSetWeakModPolyRep_and_iff_weak_nand _).mpr (weakModPolyRep_nand_of_or hP)
    · simpa [degree_complementInputsPoly] using hdeg

/-- **Unconditional Prime-Power vs. Composite Separation (`bs94_primePow_vs_composite_separation`):**
1. For every prime power `p ^ k` (`k ≥ 1`) and every constant factor `C : Nat`, there exists `n`
   where `OR_n` admits a `MOD_6` weak rep `P_6` with `C * P_6.degree < P_{pk}.degree` for EVERY
   `MOD_{p^k}` weak rep `P_{pk}` of `OR_n` (separating composite `O(√n)` from prime-power `Ω(n)`).
2. Simultaneously, at `m = 6`, every weak `MOD_6` rep of `OR_n` (`n ≥ 1`) is bracketed between
   `Nat.log 2 n ≤ 2 * P.degree + 3` (`Ω(log n)`) and the constructive `3 * Nat.sqrt n` (`O(√n)`)
   upper bound. -/
theorem bs94_primePow_vs_composite_separation :
    (∀ (p k : Nat) [Fact p.Prime], 1 ≤ k → ∀ C : Nat,
      ∃ n : Nat, ∃ P6 : ZModMLPoly 6 n, WeakModPolyRep 6 n (orFin n) P6 ∧
        ∀ Ppk : ZModMLPoly (p ^ k) n, WeakModPolyRep (p ^ k) n (orFin n) Ppk →
          C * P6.degree < Ppk.degree) ∧
    (∀ n : Nat, 1 ≤ n →
      (∀ P : ZModMLPoly 6 n, WeakModPolyRep 6 n (orFin n) P →
        n < 6 * P.degree * 2 ^ P.degree ∧ Nat.log 2 n ≤ 2 * P.degree + 3) ∧
      (∃ P : ZModMLPoly 6 n, WeakModPolyRep 6 n (orFin n) P ∧ P.degree ≤ 3 * Nat.sqrt n)) := by
  refine ⟨?_, ?_⟩
  · intro p k _ hk C
    obtain ⟨n₀, hn₀⟩ := primePow_vs_mod6_strict_degree_separation (p := p) hk C
    obtain ⟨hrep, hlt⟩ := hn₀ n₀ le_rfl
    exact ⟨n₀, bbr94Mod6Poly n₀, hrep, hlt⟩
  · intro n hn
    exact ⟨(bs94_mod6_or_log_degree_lb hn).1, (bbr94_composite_or_degree_ub.2.1 n).1⟩

end PNP.BS94PrimePowerAndCompositeDegreeCore
