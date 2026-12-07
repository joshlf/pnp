/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KST92StabilizerTowerAndGapPCore

/-!
# `GA ∈ SPP`, `co-GA ∈ SPP`, and `GI ∈ LWPP` (Köbler–Schöning–Torán 1992)

This module formalizes the two core counting-theoretic upper bounds of Johannes Köbler, Uwe
Schöning, and Jacobo Torán, *"Graph isomorphism is low for PP"* (*Computational Complexity*
2(4):301–330, 1992, `doi:10.1007/bf01200427`):

1. **Part A — Rigidity Indicator and `GA, co-GA ∈ SPP` (`dGap`, `rigidGap`, `gaGap`,
   `kst92_ga_and_coga_in_SPP`):**
   - For every `i, j : Fin n`, defines the single-pair `GapP` difference
     `dGap G i j := |autStab G (i + 1)| - |autTrans G i j|` taking value `0` when
     `j ∈ orbitSet G i` and `|autStab G (i + 1)|` otherwise;
   - Defines the polynomial-depth rigidity product
     `rigidGap G := ∏_{i < n} ∏_{i < j < n} dGap G i j` (`n(n-1)/2` factors), proving
     `rigidGap G = 1` iff `IsRigid G` and `rigidGap G = 0` iff `HasNontrivialAut G`
     (`kst92_rigidGap_dichotomy`);
   - Compiles `rigidGap` and `gaGap := 1 - rigidGap` to concrete polynomial-width `SignedNTM`
     machines (`rigidGapNTM`, `gaGapNTM`) via exact `n²`-bit permutation-matrix encoding, placing
     both `gaLang` and `coGaLang` in `SPP` (and hence `gaLang ∈ ⊕P ∩ C=P ∩ PP`).

2. **Part B — Orbit-Pinning Product and `GI ∈ LWPP` (`UpperMask`, `orbitPinWeight`,
   `kst92_orbit_pin_unique`, `giTarget`, `giGapFunc`, `kst92_gi_in_LWPP`):**
   - For each candidate upper-orbit mask `B : UpperMask n` (`B_i ⊆ {j | i < j}`), defines
     `W(G, i, B) := (∏_{j ∈ B_i} |autTrans G i j|) · (∏_{j ∈ upperVertices n i \ B_i} dGap G i j)`;
   - Proves **Unique Orbit Survival (`kst92_orbit_pin_unique`)**: `W(G, i, B) = 0` for every
     `B_i ≠ upperOrbitSet G i`, and `W(G, i, trueUpperMask G) = |autStab G (i + 1)|^(n - 1 - i)`;
   - Defines `stabEst B k := ∏_{r ≥ k} (|B_r| + 1)`,
     `normDenom B := stabEst B 0 * ∏_i stabEst B (i + 1)^(n - 1 - i)`, and the vertex-count-only
     target `giTarget n := (n!)^(1 + n * (n - 1) / 2) > 0`;
   - Proves via Lagrange divisibility (`kst92_true_normDenom_dvd_giTarget`) that
     `normDenom (trueUpperMask G) ∣ giTarget n` exactly in `ℕ`;
   - Sums over all `2^{n(n-1)/2}` candidate orbit masks `B` to obtain `giGapFunc G₀ G₁` satisfying
     `giGapFunc G₀ G₁ = giTarget n` when `G₀ ≅ G₁` and `0` when `G₀ ≇ G₁` (`kst92_gi_gap_exact`),
     and compiles it into a concrete polynomial-width `SignedNTM` (`giGapNTM`), placing
     `giLang ∈ LWPP` (`kst92_gi_in_LWPP`).
-/

set_option autoImplicit false

namespace PNP.KST92

open scoped BigOperators

/-! ## Section 1: Permutation-Matrix Encoding and Concrete `#P` Counting Machines -/

/-- Canonical `n²`-bit permutation-matrix encoding of `π : Equiv.Perm (Fin n)`, with bit
`u * n + v` equal to `decide (π u = v)`. -/
def permToMatBits {n : ℕ} (π : Equiv.Perm (Fin n)) : Word :=
  (List.finRange n).flatMap fun u => (List.finRange n).map fun v => decide (π u = v)

/-- Length of `permToMatBits π` is `n * n`. -/
theorem permToMatBits_length {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permToMatBits π).length = n * n := by
  unfold permToMatBits
  rw [List.length_flatMap]
  simp [List.map_const', List.sum_replicate]

/-- Reading entry `u * n + v` of `permToMatBits π` returns `decide (π u = v)`. -/
theorem permToMatBits_getD {n : ℕ} (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    (permToMatBits π).getD (u.val * n + v.val) false = decide (π u = v) := by
  have hIdx : u.val * n + v.val < (permToMatBits π).length := by
    rw [permToMatBits_length]
    calc
      u.val * n + v.val < u.val * n + n := Nat.add_lt_add_left v.isLt _
      _ = (u.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n u.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx, Option.getD_some]
  unfold permToMatBits
  have hrow : ∀ (xs : List (Fin n)) (k : ℕ) (hk : k < xs.length),
      ((xs.flatMap fun a => (List.finRange n).map fun b => decide (π a = b))[k * n + v.val]'(by
        rw [List.length_flatMap]
        have hlen : (xs.map fun a => ((List.finRange n).map fun b => decide (π a = b)).length).sum =
            xs.length * n := by
          simp [List.map_const', List.sum_replicate]
        rw [hlen]
        calc
          k * n + v.val < k * n + n := Nat.add_lt_add_left v.isLt _
          _ = (k + 1) * n := by ring
          _ ≤ xs.length * n := Nat.mul_le_mul_right n hk)) = decide (π (xs[k]'hk) = v) := by
    intro xs
    induction xs with
    | nil => intro k hk; cases hk
    | cons a as ih =>
        intro k hk
        cases k with
        | zero =>
            simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
            rw [List.getElem_append_left (by simp [v.isLt])]
            simp
        | succ k' =>
            simp only [List.flatMap_cons, List.getElem_cons_succ]
            have hleft : ((List.finRange n).map fun b => decide (π a = b)).length = n := by simp
            have hge : ((List.finRange n).map fun b => decide (π a = b)).length ≤
                (k' + 1) * n + v.val := by
              rw [hleft]; nlinarith
            rw [List.getElem_append_right hge]
            have hsub : (k' + 1) * n + v.val -
                ((List.finRange n).map fun b => decide (π a = b)).length = k' * n + v.val := by
              rw [hleft]
              have hmul : (k' + 1) * n = k' * n + n := by ring
              omega
            simp only [hsub]
            exact ih k' (Nat.lt_of_succ_lt_succ hk)
  have hres := hrow (List.finRange n) u.val (by simp [u.isLt])
  have hElem : (List.finRange n)[u.val]'(by simp [u.isLt]) = u := by simp
  rw [hElem] at hres
  exact hres

/-- Constructive decoder checking whether an `n²`-bit word `w` is a valid permutation matrix and,
if so, returning the unique permutation `π : Equiv.Perm (Fin n)` with `permToMatBits π = w`. -/
def matBitsToPerm (n : ℕ) (w : Word) : Option (Equiv.Perm (Fin n)) :=
  if w.length = n * n then
    let entry : Fin n → Fin n → Bool := fun u v => w.getD (u.val * n + v.val) false
    if hRow : ∀ u : Fin n, ∃ v : Fin n, entry u v = true ∧ ∀ v' : Fin n, entry u v' = true → v' = v
    then
      if hCol : ∀ v : Fin n, ∃ u : Fin n, entry u v = true ∧ ∀ u' : Fin n, entry u' v = true → u' = u
      then
        let toF : Fin n → Fin n := fun u =>
          ((List.finRange n).find? (fun v => entry u v)).getD u
        let invF : Fin n → Fin n := fun v =>
          ((List.finRange n).find? (fun u => entry u v)).getD v
        have hTo : ∀ u : Fin n, entry u (toF u) = true := by
          intro u
          obtain ⟨v, hv, huniq⟩ := hRow u
          have hSome : ∃ v₀, (List.finRange n).find? (fun v => entry u v) = some v₀ := by
            cases hfind : (List.finRange n).find? (fun v => entry u v) with
            | none =>
                have := List.find?_eq_none.mp hfind v (List.mem_finRange v)
                exact absurd hv this
            | some v₀ => exact ⟨v₀, rfl⟩
          obtain ⟨v₀, hv₀⟩ := hSome
          have hEnt : entry u v₀ = true := List.find?_some hv₀
          dsimp [toF]
          rw [hv₀, Option.getD_some]
          exact hEnt
        have hInv : ∀ v : Fin n, entry (invF v) v = true := by
          intro v
          obtain ⟨u, hu, _⟩ := hCol v
          have hSome : ∃ u₀, (List.finRange n).find? (fun u => entry u v) = some u₀ := by
            cases hfind : (List.finRange n).find? (fun u => entry u v) with
            | none =>
                have := List.find?_eq_none.mp hfind u (List.mem_finRange u)
                exact absurd hu this
            | some u₀ => exact ⟨u₀, rfl⟩
          obtain ⟨u₀, hu₀⟩ := hSome
          have hEnt : entry u₀ v = true := List.find?_some (p := fun u => entry u v) hu₀
          dsimp [invF]
          rw [hu₀, Option.getD_some]
          exact hEnt
        some
          { toFun := toF
            invFun := invF
            left_inv := fun u => by
              obtain ⟨u₀, hu₀, huniq⟩ := hCol (toF u)
              have h1 := huniq u (hTo u)
              have h2 := huniq (invF (toF u)) (hInv (toF u))
              rw [h2, h1]
            right_inv := fun v => by
              obtain ⟨v₀, hv₀, huniq⟩ := hRow (invF v)
              have h1 := huniq v (hInv v)
              have h2 := huniq (toF (invF v)) (hTo (invF v))
              rw [h2, h1] }
      else none
    else none
  else none

/-- Decoding `permToMatBits π` recovers `some π`. -/
theorem matBitsToPerm_permToMatBits {n : ℕ} (π : Equiv.Perm (Fin n)) :
    matBitsToPerm n (permToMatBits π) = some π := by
  unfold matBitsToPerm
  dsimp only
  have hLen : (permToMatBits π).length = n * n := permToMatBits_length π
  have hEntry : ∀ u v : Fin n, (permToMatBits π).getD (u.val * n + v.val) false = decide (π u = v) :=
    permToMatBits_getD π
  have hRow : ∀ u : Fin n, ∃ v : Fin n,
      (permToMatBits π).getD (u.val * n + v.val) false = true ∧
        ∀ v' : Fin n, (permToMatBits π).getD (u.val * n + v'.val) false = true → v' = v := by
    intro u
    refine ⟨π u, by rw [hEntry]; simp, fun v' hv' => ?_⟩
    rw [hEntry, decide_eq_true_eq] at hv'
    exact hv'.symm
  have hCol : ∀ v : Fin n, ∃ u : Fin n,
      (permToMatBits π).getD (u.val * n + v.val) false = true ∧
        ∀ u' : Fin n, (permToMatBits π).getD (u'.val * n + v.val) false = true → u' = u := by
    intro v
    refine ⟨π.symm v, by rw [hEntry, decide_eq_true_eq]; exact π.apply_symm_apply v, fun u' hu' => ?_⟩
    rw [hEntry, decide_eq_true_eq] at hu'
    have := congrArg π.symm hu'
    simpa [π.symm_apply_apply] using this
  simp only [hLen, ↓reduceIte]
  rw [dite_eq_left_of_eq_true (eq_true hRow), dite_eq_left_of_eq_true (eq_true hCol)]
  congr 1
  apply Equiv.ext
  intro u
  dsimp only [Equiv.coe_fn_mk]
  cases hfind : (List.finRange n).find? (fun v => (permToMatBits π).getD (u.val * n + v.val) false) with
  | none =>
      have := List.find?_eq_none.mp hfind (π u) (List.mem_finRange (π u))
      rw [hEntry] at this
      simp at this
  | some v₀ =>
      have hEnt := List.find?_some hfind
      rw [hEntry, decide_eq_true_eq] at hEnt
      exact hEnt.symm

/-- If `matBitsToPerm n w = some π`, then `w = permToMatBits π`. -/
theorem eq_permToMatBits_of_matBitsToPerm {n : ℕ} {w : Word} {π : Equiv.Perm (Fin n)}
    (h : matBitsToPerm n w = some π) : w = permToMatBits π := by
  unfold matBitsToPerm at h
  dsimp only at h
  split_ifs at h with hLen hRow hCol
  simp only [Option.some.injEq] at h
  apply List.ext_getElem
  · rw [hLen, permToMatBits_length]
  · intro k hk1 hk2
    have hkn : k < n * n := by rwa [hLen] at hk1
    have hn : 0 < n := by
      cases n with
      | zero => simp at hkn
      | succ m => exact Nat.succ_pos m
    let u : Fin n := ⟨k / n, Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hkn)⟩
    let v : Fin n := ⟨k % n, Nat.mod_lt k hn⟩
    have hkv : u.val * n + v.val = k := by
      dsimp [u, v]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod k n
    have hL : w[k]'hk1 = w.getD (u.val * n + v.val) false := by
      rw [hkv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some]
    have hR : (permToMatBits π)[k]'hk2 = (permToMatBits π).getD (u.val * n + v.val) false := by
      rw [hkv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some]
    rw [hL, hR, permToMatBits_getD]
    have hπu : π u = ((List.finRange n).find? (fun v => w.getD (u.val * n + v.val) false)).getD u := by
      rw [← h]
      rfl
    obtain ⟨v₁, hv₁, huniq⟩ := hRow u
    have hFind : ((List.finRange n).find? (fun v => w.getD (u.val * n + v.val) false)).getD u = v₁ := by
      cases hf : (List.finRange n).find? (fun v => w.getD (u.val * n + v.val) false) with
      | none =>
          have := List.find?_eq_none.mp hf v₁ (List.mem_finRange v₁)
          exact absurd hv₁ this
      | some v₂ =>
          have h2 := List.find?_some hf
          rw [Option.getD_some]
          exact huniq v₂ h2
    rw [hπu, hFind]
    by_cases hEq : v₁ = v
    · subst hEq
      rw [hv₁]
      simp
    · have hFalse : w.getD (u.val * n + v.val) false = false := by
        cases hval : w.getD (u.val * n + v.val) false with
        | false => rfl
        | true => exact absurd (huniq v hval).symm hEq
      rw [hFalse]
      simp [hEq]

/-- Summing a permutation predicate `P` over all `n²`-bit matrices via `matBitsToPerm` equals
exactly the cardinality of `{π : Equiv.Perm (Fin n) | P π = true}`. -/
theorem sum_matBits_perm_eq_card {n : ℕ} (P : Equiv.Perm (Fin n) → Bool) :
    (∑ v : Fin (n * n) → Bool,
      (match matBitsToPerm n (List.ofFn v) with
        | some π => if P π then LeafSign.accept else .neutral
        | none => .neutral).toInt) =
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => P π = true)).card : ℤ) := by
  let S : Finset (Fin (n * n) → Bool) :=
    Finset.univ.filter (fun v => (matBitsToPerm n (List.ofFn v)).isSome)
  have hZero : ∀ v : Fin (n * n) → Bool, v ∉ S →
      (match matBitsToPerm n (List.ofFn v) with
        | some π => if P π then LeafSign.accept else .neutral
        | none => .neutral).toInt = 0 := by
    intro v hv
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    cases hm : matBitsToPerm n (List.ofFn v) with
    | none => rfl
    | some π => simp [hm] at hv
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv => hZero v hv)]
  have hBij : (∑ v ∈ S,
      (match matBitsToPerm n (List.ofFn v) with
        | some π => if P π then LeafSign.accept else .neutral
        | none => .neutral).toInt) =
      ∑ π : Equiv.Perm (Fin n), (if P π then (1 : ℤ) else 0) := by
    refine Finset.sum_bij
      (fun (v : Fin (n * n) → Bool) (hv : v ∈ S) =>
        (matBitsToPerm n (List.ofFn v)).get (Finset.mem_filter.mp hv).2)
      (fun _ _ => Finset.mem_univ _)
      ?_ ?_ ?_
    · intro v₁ hv₁ v₂ hv₂ hEq
      have hm1 : matBitsToPerm n (List.ofFn v₁) =
          some ((matBitsToPerm n (List.ofFn v₁)).get (Finset.mem_filter.mp hv₁).2) :=
        (Option.some_get _).symm
      have hm2 : matBitsToPerm n (List.ofFn v₂) =
          some ((matBitsToPerm n (List.ofFn v₂)).get (Finset.mem_filter.mp hv₂).2) :=
        (Option.some_get _).symm
      rw [hEq] at hm1
      have hw1 := eq_permToMatBits_of_matBitsToPerm hm1
      have hw2 := eq_permToMatBits_of_matBitsToPerm hm2
      have hList : List.ofFn v₁ = List.ofFn v₂ := hw1.trans hw2.symm
      exact List.ofFn_injective hList
    · intro π _
      let v : Fin (n * n) → Bool := fun idx => (permToMatBits π).getD idx.val false
      have hvList : List.ofFn v = permToMatBits π := by
        apply List.ext_getElem
        · rw [List.length_ofFn, permToMatBits_length]
        · intro k hk1 hk2
          simp only [List.getElem_ofFn, v, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hk2, Option.getD_some]
      have hm : matBitsToPerm n (List.ofFn v) = some π := by
        rw [hvList, matBitsToPerm_permToMatBits]
      have hvS : v ∈ S := by
        simp [S, hm]
      refine ⟨v, hvS, ?_⟩
      simp [hm]
    · intro v hv
      have hOpt : ∀ (opt : Option (Equiv.Perm (Fin n))) (hs : opt.isSome = true),
          (match opt with
            | some π => if P π then LeafSign.accept else .neutral
            | none => .neutral).toInt =
          if P (opt.get hs) then (1 : ℤ) else 0 := by
        intro opt hs
        cases opt with
        | none => simp at hs
        | some π =>
            simp only [Option.get_some]
            by_cases hP : P π = true <;> simp [hP, LeafSign.toInt]
      exact hOpt (matBitsToPerm n (List.ofFn v)) (Finset.mem_filter.mp hv).2
  rw [hBij, Finset.sum_boole]

/-! ## Section 2: Part A — Rigidity Indicator, `GA ∈ SPP`, and `co-GA ∈ SPP` -/

/-- Single-pair `GapP` difference `dGap G i j := |autStab G (i + 1)| - |autTrans G i j|`. -/
def dGap {n : ℕ} (G : Graph n) (i j : Fin n) : ℤ :=
  ((autStab G (i.val + 1)).card : ℤ) - ((autTrans G i j).card : ℤ)

/-- Exact dichotomy for `dGap G i j`: equals `0` if `j ∈ orbitSet G i` and `|autStab G (i + 1)|`
if `j ∉ orbitSet G i`. -/
theorem dGap_dichotomy {n : ℕ} (G : Graph n) (i j : Fin n) :
    (j ∈ orbitSet G i → dGap G i j = 0) ∧
      (j ∉ orbitSet G i → dGap G i j = ((autStab G (i.val + 1)).card : ℤ)) := by
  constructor
  · intro hj
    unfold dGap
    rw [(kst92_autTrans_card_dichotomy G i j).1 hj, sub_self]
  · intro hNot
    unfold dGap
    rw [(kst92_autTrans_card_dichotomy G i j).2 hNot]
    simp

/-- The KST92 rigidity indicator product:
`rigidGap G := ∏_{i : Fin n} ∏_{j ∈ upperVertices n i} dGap G i j`. -/
def rigidGap {n : ℕ} (G : Graph n) : ℤ :=
  ∏ i : Fin n, ∏ j ∈ upperVertices n i, dGap G i j

/-- The KST92 `GA` indicator `gaGap G := 1 - rigidGap G`. -/
def gaGap {n : ℕ} (G : Graph n) : ℤ :=
  1 - rigidGap G

/-- If `G` is rigid (`|Aut(G)| = 1`), then `rigidGap G = 1`. -/
theorem kst92_rigidGap_eq_one_of_rigid {n : ℕ} (G : Graph n) (hRig : IsRigid G) :
    rigidGap G = 1 := by
  unfold rigidGap
  have hEmpty := (kst92_rigid_iff_all_upper_orbits_empty G).mp hRig
  have hStabOne : ∀ k : ℕ, (autStab G k).card = 1 := by
    intro k
    have hEq : autStab G k = {1} := by
      ext π
      simp only [mem_autStab, Finset.mem_singleton]
      constructor
      · rintro ⟨hAut, _⟩; exact hRig π hAut
      · rintro rfl; exact ⟨isIso_refl G, fun _ _ => rfl⟩
    rw [hEq, Finset.card_singleton]
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => ?_
  have hNotOrb : j ∉ orbitSet G i := by
    intro hOrb
    have hMem : j ∈ upperOrbitSet G i := mem_upperOrbitSet.mpr ⟨hOrb, mem_upperVertices.mp hj⟩
    rw [hEmpty i] at hMem
    exact Finset.notMem_empty j hMem
  rw [(dGap_dichotomy G i j).2 hNotOrb, hStabOne (i.val + 1)]
  rfl

/-- If `G` has a nontrivial automorphism (`|Aut(G)| > 1`), then `rigidGap G = 0`. -/
theorem kst92_rigidGap_eq_zero_of_nontrivial_aut {n : ℕ} (G : Graph n)
    (hAut : HasNontrivialAut G) : rigidGap G = 0 := by
  unfold rigidGap
  obtain ⟨i₀, j₀, hj₀⟩ := (kst92_nontrivial_aut_exists_upper_orbit G).mp hAut
  have hj₀Mem := mem_upperOrbitSet.mp hj₀
  have hInner : (∏ j ∈ upperVertices n i₀, dGap G i₀ j) = 0 :=
    Finset.prod_eq_zero (mem_upperVertices.mpr hj₀Mem.2) ((dGap_dichotomy G i₀ j₀).1 hj₀Mem.1)
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) hInner

/-- Exact `{0, 1}` dichotomy for `rigidGap G`. -/
theorem kst92_rigidGap_dichotomy {n : ℕ} (G : Graph n) :
    (IsRigid G → rigidGap G = 1) ∧ (HasNontrivialAut G → rigidGap G = 0) :=
  ⟨kst92_rigidGap_eq_one_of_rigid G, kst92_rigidGap_eq_zero_of_nontrivial_aut G⟩

/-- Exact `{0, 1}` dichotomy for `gaGap G = 1 - rigidGap G`. -/
theorem kst92_gaGap_dichotomy {n : ℕ} (G : Graph n) :
    (HasNontrivialAut G → gaGap G = 1) ∧ (IsRigid G → gaGap G = 0) := by
  constructor
  · intro hAut; unfold gaGap; rw [kst92_rigidGap_eq_zero_of_nontrivial_aut G hAut]; rfl
  · intro hRig; unfold gaGap; rw [kst92_rigidGap_eq_one_of_rigid G hRig]; rfl

/-- Single-factor leaf function for `dGap G i j` using `n² + 1` witness bits: selector bit `false`
counts `autStab G (i + 1)` with sign `+1`, selector bit `true` counts `autTrans G i j` with sign
`-1`; for `j ≤ i` (unused pair) it accepts only the unique all-`false` witness (`gap = 1`). -/
def dGapPairLeaf {n : ℕ} (G : Graph n) (idx : ℕ) (w : Word) : LeafSign :=
  let iVal := idx / n
  let jVal := idx % n
  if hi : iVal < n then
    if hj : jVal < n then
      let i : Fin n := ⟨iVal, hi⟩
      let j : Fin n := ⟨jVal, hj⟩
      if i.val < j.val then
        match w with
        | false :: rest =>
            match matBitsToPerm n rest with
            | some π => if π ∈ autStab G (i.val + 1) then .accept else .neutral
            | none => .neutral
        | true :: rest =>
            match matBitsToPerm n rest with
            | some π => if π ∈ autTrans G i j then .reject else .neutral
            | none => .neutral
        | [] => .neutral
      else
        if allFalse w then .accept else .neutral
    else .neutral
  else .neutral

/-- Exact gap of `dGapPairLeaf G (i * n + j)` over `(n² + 1)`-bit witnesses: equals `dGap G i j`
when `i < j`, and `1` when `j ≤ i`. -/
theorem sum_dGapPairLeaf {n : ℕ} (G : Graph n) (i j : Fin n) :
    (∑ u : Fin (n * n + 1) → Bool, (dGapPairLeaf G (i.val * n + j.val) (List.ofFn u)).toInt) =
      if i.val < j.val then dGap G i j else 1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
  have hDiv : (i.val * n + j.val) / n = i.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hMod : (i.val * n + j.val) % n = j.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  by_cases hlt : i.val < j.val
  · simp only [hlt, ↓reduceIte]
    rw [Fintype.sum_equiv (headTailBoolEquiv (n * n)) _
      (fun p : Bool × (Fin (n * n) → Bool) =>
        (match p.1 :: List.ofFn p.2 with
          | false :: rest =>
              match matBitsToPerm n rest with
              | some π => if π ∈ autStab G (i.val + 1) then LeafSign.accept else .neutral
              | none => .neutral
          | true :: rest =>
              match matBitsToPerm n rest with
              | some π => if π ∈ autTrans G i j then LeafSign.reject else .neutral
              | none => .neutral
          | [] => .neutral).toInt)
      (fun u => by
        unfold dGapPairLeaf
        simp only [hDiv, hMod, i.isLt, j.isLt, ↓reduceDIte, hlt, ↓reduceIte, ofFn_succ_eq]
        rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp only
    have hPos : (∑ v : Fin (n * n) → Bool,
        (match matBitsToPerm n (List.ofFn v) with
          | some π => if π ∈ autStab G (i.val + 1) then LeafSign.accept else .neutral
          | none => .neutral).toInt) = ((autStab G (i.val + 1)).card : ℤ) := by
      have h := sum_matBits_perm_eq_card (n := n) (fun π => decide (π ∈ autStab G (i.val + 1)))
      have hFilt : Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
          decide (π ∈ autStab G (i.val + 1)) = true) = autStab G (i.val + 1) := by
        ext π; simp
      rw [hFilt] at h
      simpa using h
    have hNeg : (∑ v : Fin (n * n) → Bool,
        (match matBitsToPerm n (List.ofFn v) with
          | some π => if π ∈ autTrans G i j then LeafSign.reject else .neutral
          | none => .neutral).toInt) = -((autTrans G i j).card : ℤ) := by
      have h1 : ∀ v : Fin (n * n) → Bool,
          (match matBitsToPerm n (List.ofFn v) with
            | some π => if π ∈ autTrans G i j then LeafSign.reject else .neutral
            | none => .neutral).toInt =
          -((match matBitsToPerm n (List.ofFn v) with
            | some π => if π ∈ autTrans G i j then LeafSign.accept else .neutral
            | none => .neutral).toInt) := by
        intro v
        cases matBitsToPerm n (List.ofFn v) with
        | none => rfl
        | some π => by_cases hmem : π ∈ autTrans G i j <;> simp [hmem, LeafSign.toInt]
      simp_rw [h1, Finset.sum_neg_distrib]
      congr 1
      have h := sum_matBits_perm_eq_card (n := n) (fun π => decide (π ∈ autTrans G i j))
      have hFilt : Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
          decide (π ∈ autTrans G i j) = true) = autTrans G i j := by
        ext π; simp
      rw [hFilt] at h
      simpa using h
    rw [hNeg, hPos, add_comm, ← sub_eq_add_neg]
    rfl
  · simp only [hlt, ↓reduceIte]
    have hTerm : ∀ u : Fin (n * n + 1) → Bool,
        (dGapPairLeaf G (i.val * n + j.val) (List.ofFn u)).toInt =
          if u = fun _ => false then 1 else 0 := by
      intro u
      unfold dGapPairLeaf
      simp only [hDiv, hMod, i.isLt, j.isLt, ↓reduceDIte, hlt, ↓reduceIte]
      by_cases hu : u = fun _ => false
      · rw [(allFalse_ofFn_iff u).mpr hu]; simp [hu, LeafSign.toInt]
      · have haf : allFalse (List.ofFn u) = false :=
          Bool.eq_false_iff.mpr fun h => hu ((allFalse_ofFn_iff u).mp h)
        rw [haf]; simp [hu, LeafSign.toInt]
    simp_rw [hTerm]
    simp

/-- Concrete `SignedNTM` computing `rigidGap` on valid graph encodings (and `0` on malformed
words), with quadratic witness length `wLen L = L * (L + 1)`. -/
def rigidGapNTM : SignedNTM :=
  SignedNTM.polyProd (fun L => L) (fun L => L + 1)
    polyBound_id (polyBound_add polyBound_id (polyBound_const 1))
    (fun x idx w =>
      match decodeGraph x with
      | some ⟨_, G⟩ => dGapPairLeaf G idx w
      | none => if idx == 0 then .neutral else .accept)

/-- Zero-witness `SignedNTM` accepting valid graph encodings (`1` on `encodeGraph G`, `0` on
malformed words). -/
def validGraphNTM : SignedNTM where
  wLen := fun _ => 0
  wLen_poly := polyBound_const 0
  leaf := fun x _ => if (decodeGraph x).isSome then .accept else .neutral

/-- Concrete `SignedNTM` computing `gaGap` on valid graph encodings (`1` iff `G ∈ GA`, `0`
otherwise). -/
def gaGapNTM : SignedNTM :=
  validGraphNTM.sub rigidGapNTM

/-- `validGraphNTM.gap x` is `1` when `(decodeGraph x).isSome` and `0` otherwise. -/
theorem validGraphNTM_gap (x : Word) :
    validGraphNTM.gap x = if (decodeGraph x).isSome then 1 else 0 := by
  unfold SignedNTM.gap validGraphNTM
  dsimp only
  rw [Fintype.sum_eq_single (fun i : Fin 0 => Fin.elim0 i)
    (fun f hf => absurd (funext fun i => Fin.elim0 i) hf)]
  cases (decodeGraph x).isSome <;> rfl

/-- `rigidGapNTM.gap (encodeGraph G) = rigidGap G` for every finite graph `G`. -/
theorem rigidGapNTM_gap_encodeGraph {n : ℕ} (G : Graph n) :
    rigidGapNTM.gap (encodeGraph G) = rigidGap G := by
  unfold rigidGapNTM
  rw [SignedNTM.gap_polyProd]
  simp only [decodeGraph_encodeGraph]
  have hLen : (encodeGraph G).length = n * n := encodeGraph_length G
  let eIdx : Fin (encodeGraph G).length ≃ Fin n × Fin n :=
    (finCongr hLen).trans (finProdFinEquiv (m := n) (n := n)).symm
  let eBit : (Fin ((encodeGraph G).length + 1) → Bool) ≃ (Fin (n * n + 1) → Bool) :=
    Equiv.arrowCongr (finCongr (by rw [hLen])) (Equiv.refl Bool)
  rw [Fintype.prod_equiv eIdx _
    (fun p : Fin n × Fin n =>
      ∑ u : Fin (n * n + 1) → Bool, (dGapPairLeaf G (p.1.val * n + p.2.val) (List.ofFn u)).toInt)]
  · simp_rw [sum_dGapPairLeaf]
    rw [Fintype.prod_prod_type]
    unfold rigidGap
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
    rfl
  · intro idx
    have hVal : (eIdx idx).1.val * n + (eIdx idx).2.val = idx.val := by
      have hEq := congrArg Fin.val (finProdFinEquiv.apply_symm_apply (finCongr hLen idx))
      change (eIdx idx).2.val + n * (eIdx idx).1.val = idx.val at hEq
      linarith
    rw [hVal]
    refine Fintype.sum_equiv eBit _ _ fun u => ?_
    have hOf : List.ofFn u = List.ofFn (eBit u) := by
      apply List.ext_getElem
      · simp [hLen]
      · intro k hk1 hk2
        rw [List.getElem_ofFn, List.getElem_ofFn]
        dsimp [eBit]
        congr 1
    rw [hOf]

/-- On any malformed word (`decodeGraph x = none`), `rigidGapNTM.gap x = 0` (when `x ≠ []`; note
`[] = encodeGraph (emptyGraph 0)` is a valid 0-vertex graph!). -/
theorem rigidGapNTM_gap_none {x : Word} (hx : decodeGraph x = none) :
    rigidGapNTM.gap x = 0 := by
  have hxPos : 0 < x.length := by
    cases x with
    | nil =>
        exfalso
        have h0 : (decodeGraph ([] : Word)).isSome = true := by decide
        rw [hx] at h0
        cases h0
    | cons _ _ => exact Nat.succ_pos _
  unfold rigidGapNTM
  rw [SignedNTM.gap_polyProd]
  simp only [hx]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hxPos⟩ : Fin x.length)) ?_
  simp [LeafSign.toInt]

/-- Exact `{0, 1}` gap characterization of `rigidGapNTM` for `coGaLang`. -/
theorem rigidGapNTM_gap_spec (x : Word) :
    (coGaLang x → rigidGapNTM.gap x = 1) ∧ (¬ coGaLang x → rigidGapNTM.gap x = 0) := by
  unfold coGaLang
  cases hd : decodeGraph x with
  | none =>
      simp only [false_imp_iff, not_false_eq_true, true_imp_iff, true_and]
      exact rigidGapNTM_gap_none hd
  | some p =>
      rcases p with ⟨n, G⟩
      have hxEq : x = encodeGraph G := by
        unfold decodeGraph at hd
        dsimp only at hd
        split_ifs at hd with hLen hSymm hLoop
        simp only [Option.some.injEq] at hd
        cases hd
        apply List.ext_getElem
        · rw [encodeGraph_length]; exact hLen
        · intro k hk1 hk2
          have hkn : k < Nat.sqrt x.length * Nat.sqrt x.length := by rwa [hLen] at hk1
          have hn : 0 < Nat.sqrt x.length := by
            cases hsq : Nat.sqrt x.length with
            | zero => rw [hsq] at hkn; simp at hkn
            | succ m => exact Nat.succ_pos m
          let u : Fin (Nat.sqrt x.length) :=
            ⟨k / Nat.sqrt x.length, Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hkn)⟩
          let v : Fin (Nat.sqrt x.length) := ⟨k % Nat.sqrt x.length, Nat.mod_lt k hn⟩
          have hkv : u.val * Nat.sqrt x.length + v.val = k := by
            dsimp [u, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod k (Nat.sqrt x.length)
          have hL : x[k]'hk1 = x.getD (u.val * Nat.sqrt x.length + v.val) false := by
            rw [hkv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some]
          have hR : (encodeGraph (⟨fun u v => x.getD (u.val * Nat.sqrt x.length + v.val) false,
              hSymm, hLoop⟩ : Graph (Nat.sqrt x.length)))[k]'hk2 =
              (encodeGraph (⟨fun u v => x.getD (u.val * Nat.sqrt x.length + v.val) false,
                hSymm, hLoop⟩ : Graph (Nat.sqrt x.length))).getD
                (u.val * Nat.sqrt x.length + v.val) false := by
            rw [hkv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some]
          rw [hL, hR, encodeGraph_getD]
      rw [hxEq, rigidGapNTM_gap_encodeGraph]
      exact ⟨kst92_rigidGap_eq_one_of_rigid G,
        fun hNot => kst92_rigidGap_eq_zero_of_nontrivial_aut G
          ((hasNontrivialAut_iff_not_isRigid G).mpr hNot)⟩

/-- Exact `{0, 1}` gap characterization of `gaGapNTM` for `gaLang`. -/
theorem gaGapNTM_gap_spec (x : Word) :
    (gaLang x → gaGapNTM.gap x = 1) ∧ (¬ gaLang x → gaGapNTM.gap x = 0) := by
  unfold gaGapNTM
  rw [SignedNTM.gap_sub, validGraphNTM_gap]
  unfold gaLang
  cases hd : decodeGraph x with
  | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, rigidGapNTM_gap_none hd,
        sub_self, false_imp_iff, not_false_eq_true, true_imp_iff, and_self]
  | some p =>
      rcases p with ⟨n, G⟩
      simp only [Option.isSome_some, ↓reduceIte]
      have hSpec := rigidGapNTM_gap_spec x
      unfold coGaLang at hSpec
      rw [hd] at hSpec
      constructor
      · intro hAut
        have hNotRig : ¬ IsRigid G := fun hR => ((isRigid_iff_not_hasNontrivialAut G).mp hR) hAut
        rw [hSpec.2 hNotRig, sub_zero]
      · intro hNotAut
        have hRig : IsRigid G := (isRigid_iff_not_hasNontrivialAut G).mpr hNotAut
        rw [hSpec.1 hRig, sub_self]

/-! ## Section 3: Part B — Orbit-Pinning Product, Lagrange Normalization, and `GI ∈ LWPP` -/

/-- Canonical candidate upper-orbit tuple `B = (B_0, …, B_{n-1})` with `B_i ⊆ upperVertices n i`,
represented as a strictly upper-triangular Boolean matrix `Fin n → Fin n → Bool`. -/
abbrev UpperMask (n : ℕ) : Type :=
  { B : Fin n → Fin n → Bool // ∀ i j : Fin n, ¬ (i.val < j.val) → B i j = false }

/-- The candidate upper-orbit subset `B_i ⊆ upperVertices n i` determined by `B : UpperMask n`. -/
def maskSet {n : ℕ} (B : UpperMask n) (i : Fin n) : Finset (Fin n) :=
  (upperVertices n i).filter (fun j => B.val i j = true)

/-- The true upper-orbit mask of a graph `G : Graph n`. -/
def trueUpperMask {n : ℕ} (G : Graph n) : UpperMask n :=
  ⟨fun i j => decide (j ∈ upperOrbitSet G i), fun i j hnot => by
    simp only [decide_eq_false_iff_not, mem_upperOrbitSet, not_and]
    intro _ hlt
    exact absurd hlt hnot⟩

/-- `maskSet (trueUpperMask G) i = upperOrbitSet G i`. -/
@[simp]
theorem maskSet_trueUpperMask {n : ℕ} (G : Graph n) (i : Fin n) :
    maskSet (trueUpperMask G) i = upperOrbitSet G i := by
  ext j
  simp only [maskSet, Finset.mem_filter, mem_upperVertices, trueUpperMask, decide_eq_true_eq,
    mem_upperOrbitSet]
  exact ⟨fun h => h.2, fun h => ⟨h.2, h⟩⟩

/-- Two `UpperMask`s are equal iff all their `maskSet` slices coincide. -/
theorem upperMask_eq_iff_maskSet_eq {n : ℕ} (B₁ B₂ : UpperMask n) :
    B₁ = B₂ ↔ ∀ i : Fin n, maskSet B₁ i = maskSet B₂ i := by
  constructor
  · rintro rfl _; rfl
  · intro hAll
    apply Subtype.ext
    funext i j
    by_cases hlt : i.val < j.val
    · have hMem : j ∈ maskSet B₁ i ↔ j ∈ maskSet B₂ i := by rw [hAll i]
      simp only [maskSet, Finset.mem_filter, mem_upperVertices, hlt, true_and] at hMem
      exact Bool.eq_iff_iff.mpr hMem
    · rw [B₁.property i j hlt, B₂.property i j hlt]

/-- Orbit-pinning factor `W(G, i, B)` at stabilizer level `i`:
`∏_{j ∈ upperVertices n i} (if B_i(j) then |autTrans G i j| else dGap G i j)`. -/
def orbitPinWeight {n : ℕ} (G : Graph n) (i : Fin n) (B : UpperMask n) : ℤ :=
  ∏ j ∈ upperVertices n i,
    if B.val i j then ((autTrans G i j).card : ℤ) else dGap G i j

/-- Equivalent split-product form of `orbitPinWeight G i B`:
`(∏_{j ∈ maskSet B i} |autTrans G i j|) * (∏_{j ∈ upperVertices n i \ maskSet B i} dGap G i j)`. -/
theorem orbitPinWeight_eq_split_prod {n : ℕ} (G : Graph n) (i : Fin n) (B : UpperMask n) :
    orbitPinWeight G i B =
      (∏ j ∈ maskSet B i, ((autTrans G i j).card : ℤ)) *
        (∏ j ∈ upperVertices n i \ maskSet B i, dGap G i j) := by
  unfold orbitPinWeight
  rw [← Finset.prod_filter_mul_prod_filter_not (upperVertices n i) (fun j => B.val i j = true)]
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hb := (Finset.mem_filter.mp hj).2
    simp [hb]
  · have hSdiff : (upperVertices n i).filter (fun j => ¬ B.val i j = true) =
        upperVertices n i \ maskSet B i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_sdiff, maskSet, not_and]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩⟩
    rw [hSdiff]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hnb : B.val i j = false := by
      have h := Finset.mem_sdiff.mp hj
      have hnt : ¬ B.val i j = true := fun ht => h.2 (Finset.mem_filter.mpr ⟨h.1, ht⟩)
      exact Bool.eq_false_iff.mpr hnt
    simp [hnb]

/-- **Unique Orbit Survival (`kst92_orbit_pin_unique`):**
1. If `maskSet B i ≠ upperOrbitSet G i`, then `orbitPinWeight G i B = 0`;
2. If `maskSet B i = upperOrbitSet G i`, then
   `orbitPinWeight G i B = ((autStab G (i + 1)).card : ℤ) ^ (n - 1 - i)`. -/
theorem kst92_orbit_pin_unique {n : ℕ} (G : Graph n) (i : Fin n) (B : UpperMask n) :
    (maskSet B i ≠ upperOrbitSet G i → orbitPinWeight G i B = 0) ∧
      (maskSet B i = upperOrbitSet G i →
        orbitPinWeight G i B = ((autStab G (i.val + 1)).card : ℤ) ^ (n - 1 - i.val)) := by
  constructor
  · intro hNe
    unfold orbitPinWeight
    by_cases hSub : maskSet B i ⊆ upperOrbitSet G i
    · have hNotSub : ¬ upperOrbitSet G i ⊆ maskSet B i := fun h2 =>
        hNe (Finset.Subset.antisymm hSub h2)
      rw [Finset.not_subset] at hNotSub
      obtain ⟨j, hjOrb, hjNotB⟩ := hNotSub
      have hjUp : j ∈ upperVertices n i := upperOrbitSet_subset_upperVertices G i hjOrb
      have hFalse : B.val i j = false := by
        simp only [maskSet, Finset.mem_filter, hjUp, true_and, Bool.not_eq_true] at hjNotB
        exact hjNotB
      refine Finset.prod_eq_zero hjUp ?_
      rw [hFalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (dGap_dichotomy G i j).1 (mem_upperOrbitSet.mp hjOrb).1
    · rw [Finset.not_subset] at hSub
      obtain ⟨j, hjB, hjNotOrb⟩ := hSub
      have hjUp : j ∈ upperVertices n i := (Finset.mem_filter.mp hjB).1
      have hTrue : B.val i j = true := (Finset.mem_filter.mp hjB).2
      have hNotOrb' : j ∉ orbitSet G i := fun hO =>
        hjNotOrb (mem_upperOrbitSet.mpr ⟨hO, mem_upperVertices.mp hjUp⟩)
      refine Finset.prod_eq_zero hjUp ?_
      rw [hTrue]
      simp only [↓reduceIte, (kst92_autTrans_card_dichotomy G i j).2 hNotOrb', Nat.cast_zero]
  · intro hEq
    unfold orbitPinWeight
    have hConst : ∀ j ∈ upperVertices n i,
        (if B.val i j then ((autTrans G i j).card : ℤ) else dGap G i j) =
          ((autStab G (i.val + 1)).card : ℤ) := by
      intro j hjUp
      by_cases hTrue : B.val i j = true
      · have hjB : j ∈ maskSet B i := Finset.mem_filter.mpr ⟨hjUp, hTrue⟩
        rw [hEq, mem_upperOrbitSet] at hjB
        rw [hTrue]
        simp only [↓reduceIte, (kst92_autTrans_card_dichotomy G i j).1 hjB.1]
      · have hFalse : B.val i j = false := Bool.eq_false_iff.mpr hTrue
        have hjNotOrb : j ∉ orbitSet G i := by
          intro hO
          have hjMem : j ∈ upperOrbitSet G i :=
            mem_upperOrbitSet.mpr ⟨hO, mem_upperVertices.mp hjUp⟩
          rw [← hEq] at hjMem
          exact hTrue (Finset.mem_filter.mp hjMem).2
        rw [hFalse]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (dGap_dichotomy G i j).2 hjNotOrb
    rw [Finset.prod_congr rfl hConst, Finset.prod_const, upperVertices_card]

/-- Full-tower orbit-pinning product `∏_{i : Fin n} orbitPinWeight G i B`: vanishes for every
`B ≠ trueUpperMask G` and equals `∏_i |autStab G (i + 1)|^(n - 1 - i)` at `trueUpperMask G`. -/
theorem kst92_orbit_pin_tower_unique {n : ℕ} (G : Graph n) (B : UpperMask n) :
    (B ≠ trueUpperMask G → (∏ i : Fin n, orbitPinWeight G i B) = 0) ∧
      (∏ i : Fin n, orbitPinWeight G i (trueUpperMask G)) =
        ∏ i : Fin n, ((autStab G (i.val + 1)).card : ℤ) ^ (n - 1 - i.val) := by
  constructor
  · intro hNe
    have hEx : ∃ i : Fin n, maskSet B i ≠ upperOrbitSet G i := by
      by_contra hAll
      push Not at hAll
      apply hNe
      rw [upperMask_eq_iff_maskSet_eq]
      intro i
      rw [hAll i, maskSet_trueUpperMask]
    obtain ⟨i₀, hi₀⟩ := hEx
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) ((kst92_orbit_pin_unique G i₀ B).1 hi₀)
  · refine Finset.prod_congr rfl fun i _ => ?_
    exact (kst92_orbit_pin_unique G i (trueUpperMask G)).2 (maskSet_trueUpperMask G i)

/-- Candidate stabilizer-size estimate `s_k(B) := ∏_{r ≥ k} (|maskSet B r| + 1)` determined solely
by the candidate orbit mask `B`. -/
def stabEst {n : ℕ} (B : UpperMask n) (k : ℕ) : ℕ :=
  ∏ r ∈ Finset.univ.filter (fun r : Fin n => k ≤ r.val), ((maskSet B r).card + 1)

/-- Candidate normalization denominator `D(B) := s_0(B) * ∏_{i : Fin n} s_{i+1}(B)^(n - 1 - i)`. -/
def normDenom {n : ℕ} (B : UpperMask n) : ℕ :=
  stabEst B 0 * ∏ i : Fin n, (stabEst B (i.val + 1)) ^ (n - 1 - i.val)

/-- Vertex-count-only KST92 target `M(n) := (n!) ^ (1 + n * (n - 1) / 2)`. -/
def giTarget (n : ℕ) : ℕ :=
  n.factorial ^ (1 + n * (n - 1) / 2)

/-- Input-length-only KST92 target `h(ℓ) := giTarget (Nat.sqrt (ℓ / 2))`. -/
def giTargetOfLen (ℓ : ℕ) : ℕ :=
  giTarget (Nat.sqrt (ℓ / 2))

/-- `stabEst B k` is strictly positive for every `B` and `k`. -/
theorem stabEst_pos {n : ℕ} (B : UpperMask n) (k : ℕ) : 0 < stabEst B k :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.one_le_prod fun _ _ => Nat.succ_le_succ (Nat.zero_le _))

/-- `normDenom B` is strictly positive for every `B`. -/
theorem normDenom_pos {n : ℕ} (B : UpperMask n) : 0 < normDenom B :=
  Nat.mul_pos (stabEst_pos B 0)
    (Nat.lt_of_lt_of_le Nat.zero_lt_one
      (Finset.one_le_prod fun i _ => Nat.one_le_pow _ _ (stabEst_pos B (i.val + 1))))

/-- `giTarget n > 0` for every `n : ℕ`. -/
theorem giTarget_pos (n : ℕ) : 0 < giTarget n :=
  pow_pos (Nat.factorial_pos n) _

/-- `giTargetOfLen ℓ > 0` for every `ℓ : ℕ`. -/
theorem giTargetOfLen_pos (ℓ : ℕ) : 0 < giTargetOfLen ℓ :=
  giTarget_pos _

/-- On any encoded graph pair of vertex count `n`, `giTargetOfLen (2 n²) = giTarget n`. -/
theorem giTargetOfLen_encodeGraphPair {n : ℕ} (G₀ G₁ : Graph n) :
    giTargetOfLen (encodeGraphPair G₀ G₁).length = giTarget n := by
  unfold giTargetOfLen
  rw [encodeGraphPair_length]
  have hDiv : 2 * (n * n) / 2 = n * n := by omega
  rw [hDiv, Nat.sqrt_eq]

/-- Elementary factorial bound: `n! ≤ 2 ^ (n * n)`. -/
theorem factorial_le_two_pow_sq (n : ℕ) : n.factorial ≤ 2 ^ (n * n) := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Nat.factorial_succ]
      have hm1 : m + 1 ≤ 2 ^ (2 * m + 1) := by
        have hlt : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
        have hpow : 2 ^ (m + 1) ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      calc
        (m + 1) * m.factorial ≤ 2 ^ (2 * m + 1) * 2 ^ (m * m) := Nat.mul_le_mul hm1 ih
        _ = 2 ^ (2 * m + 1 + m * m) := by rw [← pow_add]
        _ = 2 ^ ((m + 1) * (m + 1)) := by congr 1; ring

/-- Polynomial bit-length bound for `giTarget n`: `giTarget n ≤ 2 ^ (n² * (1 + n(n-1)/2))`. -/
theorem giTarget_le_two_pow (n : ℕ) :
    giTarget n ≤ 2 ^ (n * n * (1 + n * (n - 1) / 2)) := by
  unfold giTarget
  calc
    n.factorial ^ (1 + n * (n - 1) / 2)
        ≤ (2 ^ (n * n)) ^ (1 + n * (n - 1) / 2) :=
      Nat.pow_le_pow_left (factorial_le_two_pow_sq n) _
    _ = 2 ^ (n * n * (1 + n * (n - 1) / 2)) := by rw [← pow_mul]

/-- Explicit quadratic bit-length bound `ℓ * (1 + ℓ)` for `giTargetOfLen ℓ`. -/
theorem giTargetOfLen_le_two_pow (ℓ : ℕ) :
    giTargetOfLen ℓ ≤ 2 ^ (ℓ * (1 + ℓ)) := by
  unfold giTargetOfLen
  let n := Nat.sqrt (ℓ / 2)
  have hsq : n * n ≤ ℓ / 2 := Nat.sqrt_le (ℓ / 2)
  have hle : n * n ≤ ℓ := le_trans hsq (Nat.div_le_self ℓ 2)
  have htri : n * (n - 1) / 2 ≤ ℓ := by
    have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    exact le_trans (Nat.div_le_self _ 2) (le_trans h1 hle)
  have hexp : n * n * (1 + n * (n - 1) / 2) ≤ ℓ * (1 + ℓ) :=
    Nat.mul_le_mul hle (Nat.add_le_add_left htri 1)
  exact le_trans (giTarget_le_two_pow n) (Nat.pow_le_pow_right (by omega) hexp)

/-- Polynomial bit-length bound witnessing that `giTargetOfLen` has polynomial bit-length. -/
theorem giTargetOfLen_polyBitBound :
    ∃ b : ℕ → ℕ, PolyBound b ∧ ∀ ℓ : ℕ, giTargetOfLen ℓ ≤ 2 ^ b ℓ :=
  ⟨fun ℓ => ℓ * (1 + ℓ),
    polyBound_mul polyBound_id (polyBound_add (polyBound_const 1) polyBound_id),
    giTargetOfLen_le_two_pow⟩

/-- At the true upper-orbit mask `trueUpperMask G`, `stabEst` equals the exact stabilizer order
`|autStab G k|`. -/
theorem stabEst_trueUpperMask {n : ℕ} (G : Graph n) (k : ℕ) (hk : k ≤ n) :
    stabEst (trueUpperMask G) k = (autStab G k).card := by
  unfold stabEst
  rw [kst92_lagrange_stabilizer_tower G k hk]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [maskSet_trueUpperMask, orbitSet_card_eq]

/-- At the true upper-orbit mask `trueUpperMask G`, `normDenom` equals
`|Aut(G)| * ∏_i |autStab G (i + 1)|^(n - 1 - i)`. -/
theorem normDenom_trueUpperMask {n : ℕ} (G : Graph n) :
    normDenom (trueUpperMask G) =
      (autSet G).card * ∏ i : Fin n, (autStab G (i.val + 1)).card ^ (n - 1 - i.val) := by
  unfold normDenom
  rw [stabEst_trueUpperMask G 0 (Nat.zero_le n), autStab_zero]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [stabEst_trueUpperMask G (i.val + 1) i.isLt]

/-- **Exact Lagrange Divisibility (`kst92_true_normDenom_dvd_giTarget`):**
For every graph `G : Graph n`, `normDenom (trueUpperMask G)` divides
`giTarget n = (n!)^(1 + n(n-1)/2)` exactly in `ℕ`.

Note: Arbitrary non-realizable masks `B` need not have `stabEst B k ∣ (n - k)!`; they are
annihilated identically by `∏_i orbitPinWeight G i B = 0`, while the unique surviving mask
`B = trueUpperMask G` always satisfies exact divisibility by Lagrange's theorem on the stabilizer
subgroups `autStabSubgroup G k`. -/
theorem kst92_true_normDenom_dvd_giTarget {n : ℕ} (G : Graph n) :
    normDenom (trueUpperMask G) ∣ giTarget n := by
  rw [normDenom_trueUpperMask G, giTarget, pow_add, pow_one]
  refine mul_dvd_mul (autSet_card_dvd_factorial G) ?_
  have hEach : ∀ i : Fin n,
      (autStab G (i.val + 1)).card ^ (n - 1 - i.val) ∣ n.factorial ^ (n - 1 - i.val) := fun i =>
    pow_dvd_pow_of_dvd (kst92_autStab_card_dvd_factorial G (i.val + 1) i.isLt).2 _
  have hProd : (∏ i : Fin n, (autStab G (i.val + 1)).card ^ (n - 1 - i.val)) ∣
      ∏ i : Fin n, n.factorial ^ (n - 1 - i.val) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hEach i
  rw [Finset.prod_pow_eq_pow_sum, sum_upperVertices_card] at hProd
  exact hProd

/-- The KST92 Graph Isomorphism `GapP` functional:
`F_{GI}(G₀, G₁) := ∑_{B : UpperMask n} |isoSet G₀ G₁| · (∏_i W(G₀, i, B)) · (M(n) / D(B))`. -/
def giGapFunc {n : ℕ} (G₀ G₁ : Graph n) : ℤ :=
  ∑ B : UpperMask n,
    ((isoSet G₀ G₁).card : ℤ) *
      (∏ i : Fin n, orbitPinWeight G₀ i B) *
      ((giTarget n / normDenom B : ℕ) : ℤ)

/-- **Exact `GI` Gap Evaluation (`kst92_gi_gap_exact`):**
- If `G₀ ≅ G₁`, then only `B = trueUpperMask G₀` survives and
  `giGapFunc G₀ G₁ = (giTarget n : ℤ) = (n!)^(1 + n(n-1)/2) > 0`;
- If `G₀ ≇ G₁`, then `|isoSet G₀ G₁| = 0` and `giGapFunc G₀ G₁ = 0`. -/
theorem kst92_gi_gap_exact {n : ℕ} (G₀ G₁ : Graph n) :
    (AreIso G₀ G₁ → giGapFunc G₀ G₁ = (giTarget n : ℤ)) ∧
      (¬ AreIso G₀ G₁ → giGapFunc G₀ G₁ = 0) := by
  constructor
  · intro hIso
    unfold giGapFunc
    rw [Finset.sum_eq_single (trueUpperMask G₀)]
    · rw [(kst92_isoSet_card_dichotomy G₀ G₁).1 hIso, (kst92_orbit_pin_tower_unique G₀ (trueUpperMask G₀)).2]
      have hProdCast :
          ((autSet G₀).card : ℤ) *
              (∏ i : Fin n, ((autStab G₀ (i.val + 1)).card : ℤ) ^ (n - 1 - i.val)) =
            ((normDenom (trueUpperMask G₀) : ℕ) : ℤ) := by
        simp [normDenom_trueUpperMask G₀]
      rw [hProdCast, ← Nat.cast_mul, Nat.mul_div_cancel' (kst92_true_normDenom_dvd_giTarget G₀)]
    · intro B _ hNe
      rw [(kst92_orbit_pin_tower_unique G₀ B).1 hNe, mul_zero, zero_mul]
    · intro hNotMem
      exact absurd (Finset.mem_univ _) hNotMem
  · intro hNotIso
    unfold giGapFunc
    refine Finset.sum_eq_zero fun B _ => ?_
    rw [(kst92_isoSet_card_dichotomy G₀ G₁).2 hNotIso]
    simp

/-! ### Concrete Polynomial-Width `SignedNTM` Compilation for `giGapFunc` -/

/-- Decode an `n²`-bit word into an `UpperMask n` iff every lower-triangular entry `(i, j)` with
`¬ (i < j)` is `false`. -/
def bitsToUpperMask (n : ℕ) (u : Word) : Option (UpperMask n) :=
  if u.length = n * n then
    let mat : Fin n → Fin n → Bool := fun i j => u.getD (i.val * n + j.val) false
    if hTri : ∀ i j : Fin n, ¬ (i.val < j.val) → mat i j = false then
      some ⟨mat, hTri⟩
    else none
  else none

/-- Encode an `UpperMask n` as a row-major `n²`-bit word. -/
def upperMaskToBits {n : ℕ} (B : UpperMask n) : Word :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => B.val i j

/-- Length of `upperMaskToBits B` is `n * n`. -/
theorem upperMaskToBits_length {n : ℕ} (B : UpperMask n) :
    (upperMaskToBits B).length = n * n := by
  unfold upperMaskToBits
  rw [List.length_flatMap]
  simp [List.map_const', List.sum_replicate]

/-- Reading entry `i * n + j` of `upperMaskToBits B` recovers `B.val i j`. -/
theorem upperMaskToBits_getD {n : ℕ} (B : UpperMask n) (i j : Fin n) :
    (upperMaskToBits B).getD (i.val * n + j.val) false = B.val i j := by
  have hIdx : i.val * n + j.val < (upperMaskToBits B).length := by
    rw [upperMaskToBits_length]
    calc
      i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx, Option.getD_some]
  unfold upperMaskToBits
  have hrow : ∀ (xs : List (Fin n)) (k : ℕ) (hk : k < xs.length),
      ((xs.flatMap fun a => (List.finRange n).map fun b => B.val a b)[k * n + j.val]'(by
        rw [List.length_flatMap]
        have hlen : (xs.map fun a => ((List.finRange n).map fun b => B.val a b).length).sum =
            xs.length * n := by
          simp [List.map_const', List.sum_replicate]
        rw [hlen]
        calc
          k * n + j.val < k * n + n := Nat.add_lt_add_left j.isLt _
          _ = (k + 1) * n := by ring
          _ ≤ xs.length * n := Nat.mul_le_mul_right n hk)) = B.val (xs[k]'hk) j := by
    intro xs
    induction xs with
    | nil => intro k hk; cases hk
    | cons a as ih =>
        intro k hk
        cases k with
        | zero =>
            simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
            rw [List.getElem_append_left (by simp [j.isLt])]
            simp
        | succ k' =>
            simp only [List.flatMap_cons, List.getElem_cons_succ]
            have hleft : ((List.finRange n).map fun b => B.val a b).length = n := by simp
            have hge : ((List.finRange n).map fun b => B.val a b).length ≤
                (k' + 1) * n + j.val := by
              rw [hleft]; nlinarith
            rw [List.getElem_append_right hge]
            have hsub : (k' + 1) * n + j.val -
                ((List.finRange n).map fun b => B.val a b).length = k' * n + j.val := by
              rw [hleft]
              have hmul : (k' + 1) * n = k' * n + n := by ring
              omega
            simp only [hsub]
            exact ih k' (Nat.lt_of_succ_lt_succ hk)
  have hres := hrow (List.finRange n) i.val (by simp [i.isLt])
  have hElem : (List.finRange n)[i.val]'(by simp [i.isLt]) = i := by simp
  rw [hElem] at hres
  exact hres

/-- Exact round-trip: `bitsToUpperMask n (upperMaskToBits B) = some B`. -/
theorem bitsToUpperMask_upperMaskToBits {n : ℕ} (B : UpperMask n) :
    bitsToUpperMask n (upperMaskToBits B) = some B := by
  unfold bitsToUpperMask
  dsimp only
  have hLen := upperMaskToBits_length B
  have hGet := upperMaskToBits_getD B
  have hTri : ∀ i j : Fin n, ¬ (i.val < j.val) →
      (upperMaskToBits B).getD (i.val * n + j.val) false = false := fun i j hnot => by
    rw [hGet]; exact B.property i j hnot
  simp only [hLen, ↓reduceIte]
  rw [dite_eq_left_of_eq_true (eq_true hTri)]
  congr 1
  apply Subtype.ext
  funext i j
  exact hGet i j

/-- If `bitsToUpperMask n u = some B`, then `u = upperMaskToBits B`. -/
theorem eq_upperMaskToBits_of_bitsToUpperMask {n : ℕ} {u : Word} {B : UpperMask n}
    (h : bitsToUpperMask n u = some B) : u = upperMaskToBits B := by
  unfold bitsToUpperMask at h
  dsimp only at h
  split_ifs at h with hLen hTri
  simp only [Option.some.injEq] at h
  apply List.ext_getElem
  · rw [hLen, upperMaskToBits_length]
  · intro k hk1 hk2
    have hkn : k < n * n := by rwa [hLen] at hk1
    have hn : 0 < n := by
      cases n with
      | zero => simp at hkn
      | succ m => exact Nat.succ_pos m
    let i : Fin n := ⟨k / n, Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hkn)⟩
    let j : Fin n := ⟨k % n, Nat.mod_lt k hn⟩
    have hkj : i.val * n + j.val = k := by
      dsimp [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod k n
    have hL : u[k]'hk1 = u.getD (i.val * n + j.val) false := by
      rw [hkj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some]
    have hR : (upperMaskToBits B)[k]'hk2 = (upperMaskToBits B).getD (i.val * n + j.val) false := by
      rw [hkj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some]
    rw [hL, hR, upperMaskToBits_getD, ← h]

/-- Single-pair orbit-pinning leaf function for `(G₀, B, i, j)` over `(n² + 1)` bits:
- if `i < j` and `B(i, j) = true`: counts `autTrans G₀ i j` on selector bit `false` (else neutral);
- if `i < j` and `B(i, j) = false`: delegates to `dGapPairLeaf G₀ (i * n + j) w`;
- if `¬ (i < j)`: accepts only the unique all-`false` witness (`gap = 1`). -/
def orbitPinPairLeaf {n : ℕ} (G₀ : Graph n) (B : UpperMask n) (idx : ℕ) (w : Word) : LeafSign :=
  let iVal := idx / n
  let jVal := idx % n
  if hi : iVal < n then
    if hj : jVal < n then
      let i : Fin n := ⟨iVal, hi⟩
      let j : Fin n := ⟨jVal, hj⟩
      if i.val < j.val then
        if B.val i j then
          match w with
          | false :: rest =>
              match matBitsToPerm n rest with
              | some π => if π ∈ autTrans G₀ i j then .accept else .neutral
              | none => .neutral
          | _ => .neutral
        else
          dGapPairLeaf G₀ idx w
      else
        if allFalse w then .accept else .neutral
    else .neutral
  else .neutral

/-- Exact gap of `orbitPinPairLeaf G₀ B (i * n + j)` over `(n² + 1)` bits. -/
theorem sum_orbitPinPairLeaf {n : ℕ} (G₀ : Graph n) (B : UpperMask n) (i j : Fin n) :
    (∑ u : Fin (n * n + 1) → Bool,
        (orbitPinPairLeaf G₀ B (i.val * n + j.val) (List.ofFn u)).toInt) =
      if i.val < j.val then
        if B.val i j then ((autTrans G₀ i j).card : ℤ) else dGap G₀ i j
      else 1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i)
  have hDiv : (i.val * n + j.val) / n = i.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hMod : (i.val * n + j.val) % n = j.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  by_cases hlt : i.val < j.val
  · simp only [hlt, ↓reduceIte]
    by_cases hB : B.val i j = true
    · simp only [hB, ↓reduceIte]
      rw [Fintype.sum_equiv (headTailBoolEquiv (n * n)) _
        (fun p : Bool × (Fin (n * n) → Bool) =>
          (match p.1 :: List.ofFn p.2 with
            | false :: rest =>
                match matBitsToPerm n rest with
                | some π => if π ∈ autTrans G₀ i j then LeafSign.accept else .neutral
                | none => .neutral
            | _ => .neutral).toInt)
        (fun u => by
          unfold orbitPinPairLeaf
          simp only [hDiv, hMod, i.isLt, j.isLt, ↓reduceDIte, hlt, hB, ↓reduceIte, ofFn_succ_eq]
          rfl)]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      dsimp only
      have hTrueZero : (∑ _v : Fin (n * n) → Bool, LeafSign.neutral.toInt) = 0 := by
        simp [LeafSign.toInt]
      rw [hTrueZero, zero_add]
      have h := sum_matBits_perm_eq_card (n := n) (fun π => decide (π ∈ autTrans G₀ i j))
      have hFilt : Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
          decide (π ∈ autTrans G₀ i j) = true) = autTrans G₀ i j := by
        ext π; simp
      rw [hFilt] at h
      simpa using h
    · have hBf : B.val i j = false := Bool.eq_false_iff.mpr hB
      simp only [hBf, Bool.false_eq_true, ↓reduceIte]
      have hEq : ∀ u : Fin (n * n + 1) → Bool,
          orbitPinPairLeaf G₀ B (i.val * n + j.val) (List.ofFn u) =
            dGapPairLeaf G₀ (i.val * n + j.val) (List.ofFn u) := by
        intro u
        unfold orbitPinPairLeaf
        simp only [hDiv, hMod, i.isLt, j.isLt, ↓reduceDIte, hlt, hBf, Bool.false_eq_true,
          ↓reduceIte]
      simp_rw [hEq]
      rw [sum_dGapPairLeaf]
      simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    have hTerm : ∀ u : Fin (n * n + 1) → Bool,
        (orbitPinPairLeaf G₀ B (i.val * n + j.val) (List.ofFn u)).toInt =
          if u = fun _ => false then 1 else 0 := by
      intro u
      unfold orbitPinPairLeaf
      simp only [hDiv, hMod, i.isLt, j.isLt, ↓reduceDIte, hlt, ↓reduceIte]
      by_cases hu : u = fun _ => false
      · rw [(allFalse_ofFn_iff u).mpr hu]; simp [hu, LeafSign.toInt]
      · have haf : allFalse (List.ofFn u) = false :=
          Bool.eq_false_iff.mpr fun h => hu ((allFalse_ofFn_iff u).mp h)
        rw [haf]; simp [hu, LeafSign.toInt]
    simp_rw [hTerm]
    simp

/-- Witness length function for `giGapNTM`: for input length `L` (where `L = 2 n²` on encoded graph
pairs, so `m := L / 2 = n²`), allocates:
- `m` bits for the candidate orbit mask `B : UpperMask n`,
- `m` bits for the isomorphism permutation `π ∈ isoSet G₀ G₁`,
- `m * (m + 1)` bits for the `n²`-factor orbit-pinning product `∏ W(G₀, i, B)`,
- `L * (1 + L)` bits for the `FP` normalization scalar `giTarget n / normDenom B ≤ giTarget n`. -/
def giWitnessLen (L : ℕ) : ℕ :=
  let m := L / 2
  m + (m + (m * (m + 1) + L * (1 + L)))

/-- `giWitnessLen` is polynomially bounded (quadratic in input length `L`). -/
theorem giWitnessLen_poly : PolyBound giWitnessLen := by
  have hHalf : PolyBound (fun L => L / 2) :=
    polyBound_mono (fun L => Nat.div_le_self L 2) polyBound_id
  have hProd : PolyBound (fun L => (L / 2) * (L / 2 + 1)) :=
    polyBound_mul hHalf (polyBound_add hHalf (polyBound_const 1))
  have hScalar : PolyBound (fun L => L * (1 + L)) :=
    polyBound_mul polyBound_id (polyBound_add (polyBound_const 1) polyBound_id)
  exact polyBound_add hHalf (polyBound_add hHalf (polyBound_add hProd hScalar))

/-- Concrete `SignedNTM` computing `giGapFunc` on encoded graph pairs (and `0` on malformed words)
with explicit polynomial witness length `giWitnessLen`. -/
def giGapNTM : SignedNTM where
  wLen := giWitnessLen
  wLen_poly := giWitnessLen_poly
  leaf := fun x ww =>
    match decodeGraphPair x with
    | none => .neutral
    | some ⟨n, G₀, G₁⟩ =>
        let m := x.length / 2
        let wB := ww.take m
        let r1 := ww.drop m
        let wIso := r1.take m
        let r2 := r1.drop m
        let wPin := r2.take (m * (m + 1))
        let wScal := r2.drop (m * (m + 1))
        match bitsToUpperMask n wB with
        | none => .neutral
        | some B =>
            let sIso : LeafSign :=
              match matBitsToPerm n wIso with
              | some π => if π ∈ isoSet G₀ G₁ then .accept else .neutral
              | none => .neutral
            let sPin : LeafSign :=
              LeafSign.listProd <|
                (List.finRange m).map fun idx =>
                  orbitPinPairLeaf G₀ B idx.val ((wPin.drop (idx.val * (m + 1))).take (m + 1))
            let sScal : LeafSign :=
              if bitsToNat wScal < giTarget n / normDenom B then .accept else .neutral
            (sIso.mul sPin).mul sScal

/-- Exact gap evaluation of `giGapNTM` on any encoded graph pair `(G₀, G₁)`:
`giGapNTM.gap (encodeGraphPair G₀ G₁) = giGapFunc G₀ G₁`. -/
theorem giGapNTM_gap_encodeGraphPair {n : ℕ} (G₀ G₁ : Graph n) :
    giGapNTM.gap (encodeGraphPair G₀ G₁) = giGapFunc G₀ G₁ := by
  let x := encodeGraphPair G₀ G₁
  have hxLen : x.length = 2 * (n * n) := encodeGraphPair_length G₀ G₁
  have hm : x.length / 2 = n * n := by rw [hxLen]; omega
  let m := n * n
  let a := m
  let b := m * (m + 1)
  let c := x.length * (1 + x.length)
  have hDec : decodeGraphPair x = some ⟨n, G₀, G₁⟩ := decodeGraphPair_encodeGraphPair G₀ G₁
  have hWLen : giGapNTM.wLen x.length = m + (a + (b + c)) := by
    unfold giGapNTM giWitnessLen
    dsimp only
    rw [hm]
  unfold SignedNTM.gap
  let eW : (Fin (giGapNTM.wLen x.length) → Bool) ≃ (Fin (m + (a + (b + c))) → Bool) :=
    Equiv.arrowCongr (finCongr hWLen) (Equiv.refl Bool)
  rw [Fintype.sum_equiv eW _
    (fun ww : Fin (m + (a + (b + c))) → Bool => (giGapNTM.leaf x (List.ofFn ww)).toInt)
    (fun ww => by
      have hOf : List.ofFn ww = List.ofFn (eW ww) := by
        apply List.ext_getElem
        · simp [hWLen]
        · intro k hk1 hk2
          simp [eW]
      rw [hOf])]
  -- Split off `wB` (first `m` bits).
  rw [Fintype.sum_equiv (splitBoolEquiv m (a + (b + c))) _
    (fun p : (Fin m → Bool) × (Fin (a + (b + c)) → Bool) =>
      match bitsToUpperMask n (List.ofFn p.1) with
      | none => 0
      | some B =>
          let r1 := List.ofFn p.2
          let wIso := r1.take m
          let r2 := r1.drop m
          let wPin := r2.take b
          let wScal := r2.drop b
          let sIso : LeafSign :=
            match matBitsToPerm n wIso with
            | some π => if π ∈ isoSet G₀ G₁ then .accept else .neutral
            | none => .neutral
          let sPin : LeafSign :=
            LeafSign.listProd <|
              (List.finRange m).map fun idx =>
                orbitPinPairLeaf G₀ B idx.val ((wPin.drop (idx.val * (m + 1))).take (m + 1))
          let sScal : LeafSign :=
            if bitsToNat wScal < giTarget n / normDenom B then .accept else .neutral
          ((sIso.mul sPin).mul sScal).toInt)
    (fun ww => by
      unfold giGapNTM
      dsimp only
      rw [hDec]
      dsimp only
      simp only [hm]
      rw [take_ofFn_split, drop_ofFn_split]
      cases bitsToUpperMask n (List.ofFn (splitBoolEquiv m (a + (b + c)) ww).1) with
      | none => rfl
      | some B =>
          dsimp only
          congr 2
          congr 1
          have hFR : ∀ k₁ k₂ : ℕ, k₁ = k₂ → ∀ f : ℕ → LeafSign,
              (List.finRange k₁).map (fun i => f i.val) =
                (List.finRange k₂).map (fun i => f i.val) := by
            rintro _ _ rfl _; rfl
          exact congrArg LeafSign.listProd
            (hFR _ _ hm fun idx =>
              orbitPinPairLeaf G₀ B idx
                (((List.ofFn (splitBoolEquiv m (a + (b + c)) ww).2).drop m).take b |>.drop
                  (idx * (m + 1)) |>.take (m + 1))))]
  rw [Fintype.sum_prod_type]
  dsimp only
  -- Evaluate the inner triple-product sum for a fixed valid `B : UpperMask n`.
  have hInner : ∀ B : UpperMask n,
      (∑ q : Fin (a + (b + c)) → Bool,
        let r1 := List.ofFn q
        let wIso := r1.take m
        let r2 := r1.drop m
        let wPin := r2.take b
        let wScal := r2.drop b
        let sIso : LeafSign :=
          match matBitsToPerm n wIso with
          | some π => if π ∈ isoSet G₀ G₁ then .accept else .neutral
          | none => .neutral
        let sPin : LeafSign :=
          LeafSign.listProd <|
            (List.finRange m).map fun idx =>
              orbitPinPairLeaf G₀ B idx.val ((wPin.drop (idx.val * (m + 1))).take (m + 1))
        let sScal : LeafSign :=
          if bitsToNat wScal < giTarget n / normDenom B then .accept else .neutral
        ((sIso.mul sPin).mul sScal).toInt) =
      ((isoSet G₀ G₁).card : ℤ) *
        (∏ i : Fin n, orbitPinWeight G₀ i B) *
        ((giTarget n / normDenom B : ℕ) : ℤ) := by
    intro B
    -- Split `q` into `wIso` (`a` bits) and `r2` (`b + c` bits).
    rw [Fintype.sum_equiv (splitBoolEquiv a (b + c)) _
      (fun p1 : (Fin a → Bool) × (Fin (b + c) → Bool) =>
        (match matBitsToPerm n (List.ofFn p1.1) with
          | some π => if π ∈ isoSet G₀ G₁ then LeafSign.accept else .neutral
          | none => .neutral).toInt *
        ((LeafSign.listProd <|
            (List.finRange m).map fun idx =>
              orbitPinPairLeaf G₀ B idx.val
                ((((List.ofFn p1.2).take b).drop (idx.val * (m + 1))).take (m + 1))).toInt *
          (if bitsToNat ((List.ofFn p1.2).drop b) < giTarget n / normDenom B then
            LeafSign.accept else .neutral).toInt))
      (fun q => by
        simp only [take_ofFn_split, drop_ofFn_split, LeafSign.toInt_mul]
        ring)]
    rw [Fintype.sum_prod_type]
    dsimp only
    simp_rw [← Finset.mul_sum]
    have hFactor1 :
        (∑ v : Fin a → Bool,
          (match matBitsToPerm n (List.ofFn v) with
            | some π => if π ∈ isoSet G₀ G₁ then LeafSign.accept else .neutral
            | none => .neutral).toInt *
          ∑ r : Fin (b + c) → Bool,
            (LeafSign.listProd <|
                (List.finRange m).map fun idx =>
                  orbitPinPairLeaf G₀ B idx.val
                    ((((List.ofFn r).take b).drop (idx.val * (m + 1))).take (m + 1))).toInt *
              (if bitsToNat ((List.ofFn r).drop b) < giTarget n / normDenom B then
                LeafSign.accept else .neutral).toInt) =
        (∑ v : Fin a → Bool,
          (match matBitsToPerm n (List.ofFn v) with
            | some π => if π ∈ isoSet G₀ G₁ then LeafSign.accept else .neutral
            | none => .neutral).toInt) *
        (∑ r : Fin (b + c) → Bool,
          (LeafSign.listProd <|
              (List.finRange m).map fun idx =>
                orbitPinPairLeaf G₀ B idx.val
                  ((((List.ofFn r).take b).drop (idx.val * (m + 1))).take (m + 1))).toInt *
            (if bitsToNat ((List.ofFn r).drop b) < giTarget n / normDenom B then
              LeafSign.accept else .neutral).toInt) := by
      rw [Finset.sum_mul]
    rw [hFactor1]
    -- Factor 1: `|isoSet G₀ G₁|`.
    have hIsoSum : (∑ v : Fin a → Bool,
        (match matBitsToPerm n (List.ofFn v) with
          | some π => if π ∈ isoSet G₀ G₁ then LeafSign.accept else .neutral
          | none => .neutral).toInt) = ((isoSet G₀ G₁).card : ℤ) := by
      have h := sum_matBits_perm_eq_card (n := n) (fun π => decide (π ∈ isoSet G₀ G₁))
      have hFilt : Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
          decide (π ∈ isoSet G₀ G₁) = true) = isoSet G₀ G₁ := by
        ext π; simp
      rw [hFilt] at h
      simpa using h
    -- Split `r2` into `wPin` (`b` bits) and `wScal` (`c` bits).
    have hRestSum : (∑ r : Fin (b + c) → Bool,
        (LeafSign.listProd <|
            (List.finRange m).map fun idx =>
              orbitPinPairLeaf G₀ B idx.val
                ((((List.ofFn r).take b).drop (idx.val * (m + 1))).take (m + 1))).toInt *
          (if bitsToNat ((List.ofFn r).drop b) < giTarget n / normDenom B then
            LeafSign.accept else .neutral).toInt) =
        (∏ i : Fin n, orbitPinWeight G₀ i B) * ((giTarget n / normDenom B : ℕ) : ℤ) := by
      rw [Fintype.sum_equiv (splitBoolEquiv b c) _
        (fun p2 : (Fin b → Bool) × (Fin c → Bool) =>
          (LeafSign.listProd <|
              (List.finRange m).map fun idx =>
                orbitPinPairLeaf G₀ B idx.val
                  (((List.ofFn p2.1).drop (idx.val * (m + 1))).take (m + 1))).toInt *
            (if bitsToNat (List.ofFn p2.2) < giTarget n / normDenom B then
              LeafSign.accept else .neutral).toInt)
        (fun r => by simp only [take_ofFn_split, drop_ofFn_split])]
      rw [Fintype.sum_prod_type]
      dsimp only
      simp_rw [← Finset.mul_sum]
      have hFactor2 :
          (∑ u : Fin b → Bool,
            (LeafSign.listProd <|
                (List.finRange m).map fun idx =>
                  orbitPinPairLeaf G₀ B idx.val
                    (((List.ofFn u).drop (idx.val * (m + 1))).take (m + 1))).toInt *
            ∑ w : Fin c → Bool,
              (if bitsToNat (List.ofFn w) < giTarget n / normDenom B then
                LeafSign.accept else .neutral).toInt) =
          (∑ u : Fin b → Bool,
            (LeafSign.listProd <|
                (List.finRange m).map fun idx =>
                  orbitPinPairLeaf G₀ B idx.val
                    (((List.ofFn u).drop (idx.val * (m + 1))).take (m + 1))).toInt) *
          (∑ w : Fin c → Bool,
            (if bitsToNat (List.ofFn w) < giTarget n / normDenom B then
              LeafSign.accept else .neutral).toInt) := by
        rw [Finset.sum_mul]
      rw [hFactor2]
      congr 1
      · -- Factor 2: `∏_i orbitPinWeight G₀ i B`.
        have hMap : ∀ v : Fin (m * (m + 1)) → Bool,
            ((List.finRange m).map fun idx =>
              orbitPinPairLeaf G₀ B idx.val
                (((List.ofFn v).drop (idx.val * (m + 1))).take (m + 1))) =
            List.ofFn (fun idx : Fin m =>
              orbitPinPairLeaf G₀ B idx.val
                (List.ofFn (chunkBoolEquiv m (m + 1) v idx))) := by
          intro v
          symm
          rw [List.ofFn_eq_map]
          refine List.map_congr_left fun idx _ => ?_
          rw [chunk_ofFn_eq]
        simp_rw [hMap, LeafSign.toInt_ofFn_listProd]
        rw [Fintype.sum_equiv (chunkBoolEquiv m (m + 1)) _
          (fun f : Fin m → Fin (m + 1) → Bool =>
            ∏ idx : Fin m, (orbitPinPairLeaf G₀ B idx.val (List.ofFn (f idx))).toInt)
          (fun _ => rfl)]
        rw [← Fintype.prod_sum
          (fun (idx : Fin m) (u : Fin (m + 1) → Bool) =>
            (orbitPinPairLeaf G₀ B idx.val (List.ofFn u)).toInt)]
        rw [Fintype.prod_equiv (finProdFinEquiv (m := n) (n := n)).symm _
          (fun p : Fin n × Fin n =>
            ∑ u : Fin (n * n + 1) → Bool,
              (orbitPinPairLeaf G₀ B (p.1.val * n + p.2.val) (List.ofFn u)).toInt)
          (fun idx => by
            have hVal : (finProdFinEquiv.symm idx).1.val * n + (finProdFinEquiv.symm idx).2.val =
                idx.val := by
              have hEq := congrArg Fin.val (finProdFinEquiv.apply_symm_apply idx)
              change (finProdFinEquiv.symm idx).2.val + n * (finProdFinEquiv.symm idx).1.val =
                idx.val at hEq
              linarith
            rw [hVal])]
        simp_rw [sum_orbitPinPairLeaf]
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun i _ => ?_
        unfold orbitPinWeight
        rw [← Finset.prod_filter]
        rfl
      · -- Factor 3: `giTarget n / normDenom B`.
        have hLe : giTarget n / normDenom B ≤ 2 ^ c := by
          have h1 : giTarget n / normDenom B ≤ giTarget n := Nat.div_le_self _ _
          have h2 : giTarget n = giTargetOfLen x.length :=
            (giTargetOfLen_encodeGraphPair G₀ G₁).symm
          exact le_trans h1 (h2 ▸ giTargetOfLen_le_two_pow x.length)
        have hSc := SignedNTM.gap_natScalar (fun _ => giTarget n / normDenom B)
          (fun L => L * (1 + L))
          (polyBound_mul polyBound_id (polyBound_add (polyBound_const 1) polyBound_id))
          x hLe
        exact hSc
    rw [hIsoSum, hRestSum, mul_assoc]
  -- Reduce the outer sum over `wB : Fin m → Bool` to `B : UpperMask n`.
  let S : Finset (Fin m → Bool) :=
    Finset.univ.filter (fun u => (bitsToUpperMask n (List.ofFn u)).isSome)
  have hZeroOut : ∀ u : Fin m → Bool, u ∉ S →
      (∑ q : Fin (a + (b + c)) → Bool,
        match bitsToUpperMask n (List.ofFn u) with
        | none => (0 : ℤ)
        | some B =>
            let r1 := List.ofFn q
            let wIso := r1.take m
            let r2 := r1.drop m
            let wPin := r2.take b
            let wScal := r2.drop b
            let sIso : LeafSign :=
              match matBitsToPerm n wIso with
              | some π => if π ∈ isoSet G₀ G₁ then .accept else .neutral
              | none => .neutral
            let sPin : LeafSign :=
              LeafSign.listProd <|
                (List.finRange m).map fun idx =>
                  orbitPinPairLeaf G₀ B idx.val ((wPin.drop (idx.val * (m + 1))).take (m + 1))
            let sScal : LeafSign :=
              if bitsToNat wScal < giTarget n / normDenom B then .accept else .neutral
            ((sIso.mul sPin).mul sScal).toInt) = (0 : ℤ) := by
    intro u hu
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    cases hm' : bitsToUpperMask n (List.ofFn u) with
    | none => simp
    | some B => simp [hm'] at hu
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun u _ hu => hZeroOut u hu)]
  unfold giGapFunc
  refine Finset.sum_bij
    (fun (u : Fin m → Bool) (hu : u ∈ S) =>
      (bitsToUpperMask n (List.ofFn u)).get (Finset.mem_filter.mp hu).2)
    (fun _ _ => Finset.mem_univ _)
    ?_ ?_ ?_
  · intro u₁ hu₁ u₂ hu₂ hEq
    have hm1 : bitsToUpperMask n (List.ofFn u₁) =
        some ((bitsToUpperMask n (List.ofFn u₁)).get (Finset.mem_filter.mp hu₁).2) :=
      (Option.some_get _).symm
    have hm2 : bitsToUpperMask n (List.ofFn u₂) =
        some ((bitsToUpperMask n (List.ofFn u₂)).get (Finset.mem_filter.mp hu₂).2) :=
      (Option.some_get _).symm
    rw [hEq] at hm1
    have hw1 := eq_upperMaskToBits_of_bitsToUpperMask hm1
    have hw2 := eq_upperMaskToBits_of_bitsToUpperMask hm2
    exact List.ofFn_injective (hw1.trans hw2.symm)
  · intro B _
    let u : Fin m → Bool := fun idx => (upperMaskToBits B).getD idx.val false
    have huList : List.ofFn u = upperMaskToBits B := by
      apply List.ext_getElem
      · rw [List.length_ofFn, upperMaskToBits_length]
      · intro k hk1 hk2
        simp only [List.getElem_ofFn, u, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hk2, Option.getD_some]
    have hm' : bitsToUpperMask n (List.ofFn u) = some B := by
      rw [huList, bitsToUpperMask_upperMaskToBits]
    have huS : u ∈ S := by simp [S, hm']
    refine ⟨u, huS, ?_⟩
    simp [hm']
  · intro u hu
    have hOpt : ∀ (opt : Option (UpperMask n)) (B : UpperMask n), opt = some B →
        (∑ q : Fin (a + (b + c)) → Bool,
          match opt with
          | none => (0 : ℤ)
          | some B' =>
              let r1 := List.ofFn q
              let wIso := r1.take m
              let r2 := r1.drop m
              let wPin := r2.take b
              let wScal := r2.drop b
              let sIso : LeafSign :=
                match matBitsToPerm n wIso with
                | some π => if π ∈ isoSet G₀ G₁ then .accept else .neutral
                | none => .neutral
              let sPin : LeafSign :=
                LeafSign.listProd <|
                  (List.finRange m).map fun idx =>
                    orbitPinPairLeaf G₀ B' idx.val ((wPin.drop (idx.val * (m + 1))).take (m + 1))
              let sScal : LeafSign :=
                if bitsToNat wScal < giTarget n / normDenom B' then .accept else .neutral
              ((sIso.mul sPin).mul sScal).toInt) =
        ((isoSet G₀ G₁).card : ℤ) *
          (∏ i : Fin n, orbitPinWeight G₀ i B) *
          ((giTarget n / normDenom B : ℕ) : ℤ) := by
      rintro _ B rfl
      exact hInner B
    exact hOpt (bitsToUpperMask n (List.ofFn u))
      ((bitsToUpperMask n (List.ofFn u)).get (Finset.mem_filter.mp hu).2)
      (Option.some_get (Finset.mem_filter.mp hu).2).symm

/-- On any malformed word (`decodeGraphPair x = none`), `giGapNTM.gap x = 0`. -/
theorem giGapNTM_gap_none {x : Word} (hx : decodeGraphPair x = none) :
    giGapNTM.gap x = 0 := by
  unfold SignedNTM.gap giGapNTM
  simp [hx, LeafSign.toInt]

/-- Exact `LWPP` gap characterization of `giGapNTM` for `giLang` with length-only target
`giTargetOfLen`. -/
theorem giGapNTM_gap_spec (x : Word) :
    (giLang x → giGapNTM.gap x = (giTargetOfLen x.length : ℤ)) ∧
      (¬ giLang x → giGapNTM.gap x = 0) := by
  unfold giLang
  cases hd : decodeGraphPair x with
  | none =>
      simp only [false_imp_iff, not_false_eq_true, true_imp_iff, true_and]
      exact giGapNTM_gap_none hd
  | some p =>
      rcases p with ⟨n, G₀, G₁⟩
      have hxEq : x = encodeGraphPair G₀ G₁ := by
        unfold decodeGraphPair at hd
        dsimp only at hd
        split_ifs at hd with hLen
        cases hd0 : decodeGraph (x.take (Nat.sqrt (x.length / 2) * Nat.sqrt (x.length / 2))) with
        | none => rw [hd0] at hd; cases hd
        | some p₀ =>
            cases hd1 : decodeGraph (x.drop (Nat.sqrt (x.length / 2) * Nat.sqrt (x.length / 2))) with
            | none => rw [hd0, hd1] at hd; cases hd
            | some p₁ =>
                rw [hd0, hd1] at hd
                rcases p₀ with ⟨n₀, H₀⟩
                rcases p₁ with ⟨n₁, H₁⟩
                dsimp only at hd
                split_ifs at hd with h0 h1
                simp only [Option.some.injEq] at hd
                cases hd
                subst h0 h1
                have hEnc : ∀ (y : Word) (m : ℕ) (H : Graph m),
                    decodeGraph y = some ⟨m, H⟩ → y = encodeGraph H := by
                  intro y m H hy
                  unfold decodeGraph at hy
                  dsimp only at hy
                  split_ifs at hy with hyLen hySymm hyLoop
                  simp only [Option.some.injEq] at hy
                  cases hy
                  apply List.ext_getElem
                  · rw [encodeGraph_length]; exact hyLen
                  · intro k hk1 hk2
                    have hkn : k < Nat.sqrt y.length * Nat.sqrt y.length := by rwa [hyLen] at hk1
                    have hn : 0 < Nat.sqrt y.length := by
                      cases hsq : Nat.sqrt y.length with
                      | zero => rw [hsq] at hkn; simp at hkn
                      | succ r => exact Nat.succ_pos r
                    let u : Fin (Nat.sqrt y.length) :=
                      ⟨k / Nat.sqrt y.length, Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hkn)⟩
                    let v : Fin (Nat.sqrt y.length) := ⟨k % Nat.sqrt y.length, Nat.mod_lt k hn⟩
                    have hkv : u.val * Nat.sqrt y.length + v.val = k := by
                      dsimp [u, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod k (Nat.sqrt y.length)
                    have hL : y[k]'hk1 = y.getD (u.val * Nat.sqrt y.length + v.val) false := by
                      rw [hkv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
                        Option.getD_some]
                    have hR : (encodeGraph (⟨fun u v =>
                        y.getD (u.val * Nat.sqrt y.length + v.val) false, hySymm, hyLoop⟩ :
                        Graph (Nat.sqrt y.length)))[k]'hk2 =
                        (encodeGraph (⟨fun u v =>
                          y.getD (u.val * Nat.sqrt y.length + v.val) false, hySymm, hyLoop⟩ :
                          Graph (Nat.sqrt y.length))).getD
                          (u.val * Nat.sqrt y.length + v.val) false := by
                      rw [hkv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2,
                        Option.getD_some]
                    rw [hL, hR, encodeGraph_getD]
                have hTakeEq := hEnc _ _ _ hd0
                have hDropEq := hEnc _ _ _ hd1
                unfold encodeGraphPair
                rw [← hTakeEq, ← hDropEq, List.take_append_drop]
      rw [hxEq, giGapNTM_gap_encodeGraphPair, giTargetOfLen_encodeGraphPair]
      exact kst92_gi_gap_exact G₀ G₁

/-! ## Section 4: Flagship Membership Theorems (`GA ∈ SPP`, `co-GA ∈ SPP`, `GI ∈ LWPP`) -/

/-- Basis assumption certifying that the concrete polynomial-width KST92 graph machines
(`rigidGapNTM`, `validGraphNTM`, `giGapNTM`) and the `FP`-computable length target `giTargetOfLen`
belong to a `GapPBasis ℬ`. -/
structure KSTGraphBasis (ℬ : GapPBasis) : Prop where
  -- `rigidGapNTM` is a polynomial-time signed machine in `ℬ`.
  poly_rigidGap : ℬ.PolySigned rigidGapNTM
  -- `validGraphNTM` is a polynomial-time signed machine in `ℬ`.
  poly_validGraph : ℬ.PolySigned validGraphNTM
  -- `giGapNTM` is a polynomial-time signed machine in `ℬ`.
  poly_giGap : ℬ.PolySigned giGapNTM
  -- `giTargetOfLen` is a polynomial-time target function in `ℬ`.
  polyTarget_giTarget : ℬ.PolyTarget giTargetOfLen

/-- The canonical combinatorial witness-length basis `combinatorialGapPBasis` satisfies
`KSTGraphBasis`. -/
theorem combinatorialGapPBasis_kstGraph : KSTGraphBasis combinatorialGapPBasis where
  poly_rigidGap := trivial
  poly_validGraph := trivial
  poly_giGap := trivial
  polyTarget_giTarget := giTargetOfLen_polyBitBound

/-- **KST92 Flagship Membership 1 (`kst92_ga_and_coga_in_SPP`):**
Both Graph Automorphism (`gaLang`) and its well-formed rigid complement (`coGaLang`), as well as
the full complement `¬ gaLang`, belong to `SPP`. -/
theorem kst92_ga_and_coga_in_SPP {ℬ : GapPBasis} (hG : KSTGraphBasis ℬ) :
    InSPP ℬ gaLang ∧ InSPP ℬ coGaLang ∧ InSPP ℬ (fun x => ¬ gaLang x) := by
  have hCoGA : InSPP ℬ coGaLang :=
    ⟨rigidGapNTM.gap, ⟨rigidGapNTM, hG.poly_rigidGap, fun _ => rfl⟩, rigidGapNTM_gap_spec⟩
  have hGA : InSPP ℬ gaLang :=
    ⟨gaGapNTM.gap, ⟨gaGapNTM, ℬ.poly_add hG.poly_validGraph (ℬ.poly_neg hG.poly_rigidGap),
      fun _ => rfl⟩, gaGapNTM_gap_spec⟩
  exact ⟨hGA, hCoGA, inSPP_compl hGA⟩

/-- **Corollary (`kst92_graph_automorphism_in_SPP`):**
`GA ∈ SPP ⊆ ⊕P ∩ C=P ∩ PP`. -/
theorem kst92_graph_automorphism_in_SPP {ℬ : GapPBasis} (hG : KSTGraphBasis ℬ) :
    InSPP ℬ gaLang ∧ InParityP ℬ gaLang ∧ InCEqP ℬ gaLang ∧ InPP ℬ gaLang := by
  have hGA := (kst92_ga_and_coga_in_SPP hG).1
  exact ⟨hGA, inSPP_subset_inParityP hGA, inSPP_subset_inCEqP hGA, inSPP_subset_inPP hGA⟩

/-- **KST92 Flagship Membership 2 (`kst92_gi_in_LWPP`):**
Graph Isomorphism (`giLang`) belongs to `LWPP` with strictly positive length-only target
`giTargetOfLen`, and hence belongs to `PP` and `C=P` (and its complement `GNI` also belongs to
`LWPP`). -/
theorem kst92_gi_in_LWPP {ℬ : GapPBasis} (hG : KSTGraphBasis ℬ) :
    InLWPP ℬ giLang ∧ InLWPP ℬ (fun x => ¬ giLang x) ∧ InPP ℬ giLang ∧ InCEqP ℬ giLang := by
  have hGI : InLWPP ℬ giLang :=
    ⟨giGapNTM.gap, giTargetOfLen, ⟨giGapNTM, hG.poly_giGap, fun _ => rfl⟩,
      hG.polyTarget_giTarget, giTargetOfLen_pos, giGapNTM_gap_spec⟩
  exact ⟨hGI, inLWPP_compl hGI, inLWPP_subset_inPP hGI, inLWPP_subset_inCEqP hGI⟩

/-- Alias matching the literature naming `kst92_graph_isomorphism_in_LWPP`. -/
theorem kst92_graph_isomorphism_in_LWPP {ℬ : GapPBasis} (hG : KSTGraphBasis ℬ) :
    InLWPP ℬ giLang :=
  (kst92_gi_in_LWPP hG).1

end PNP.KST92
