/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HR23SymFormulaCore
import PNP.HR23ComplexityGameCore
import PNP.HR23NonAbelianSimpleCore
import PNP.HR23CyclicPrimeCore

/-!
# He–Rossman (2023) Prime-Power `C_q` Section 7, Unified `Theorem 3`, Repaired `Theorem 2`, & `Corollary 5`

This module completes the prime-power cyclic (`C_q`), unified simple-group, symmetric-group, and
transitive-group lower bounds of William He and Benjamin Rossman, *Symmetric Formulas for Products
of Permutations*, ITCS 2023 (LIPIcs vol. 251, pp. 68:1–68:23,
`https://doi.org/10.4230/LIPIcs.ITCS.2023.68`) and full 29-pp. version arXiv:2211.15520
(`https://doi.org/10.48550/arXiv.2211.15520`, Section 7):

1. **Section 1 (Prime-Power Cyclic `C_q` Lower Bounds — arXiv:2211.15520 Section 7):**
   - `p`-torsion embedding `embedFp : 𝔽_p^k →+ C_q^k` and subspace `V_H` (`Def 30`);
   - Direct coordinate-function proof of `Lemma 34` (`e_{j_0} ∈ ann (V_H) \ ann W ⇒
     muPair (V_H) W ≤ 1`), bypassing the garbled published proof;
   - Torsion-filtration proof of fixed `Lemma 35` (`|H| ≤ q^{finrank (V_H)}`, repairing the
     published `i = 1..t-1` product indexing typo);
   - Fixed `Theorem 36` (fixing reversed `size(Φ_i) ≥ size(Φ)` and depth shifts, with clean
     orbit-filter and sign-verified coset shifts) and `Theorem 4` (`q^{d(k^{1/d} - 1)}` and
     `q^{log_2 k}` for `C_q^{k-1}`-invariant `AC_d` / `AC` formulas).
2. **Section 2 (Unified `Theorem 3`, Repaired `Theorem 2`, `S_4` Simple Ceiling, & `Corollary 5`):**
   - Unified `Theorem 3` covering all finite simple groups `G ≤ S_n` (nonabelian via CFSG-free
     `Theorem 23`, abelian simple `G ≃ C_p` via `Theorem 29`);
   - Repaired `Theorem 2` for `S_n` (`n ∈ {2, 3} ∪ {n ≥ 5}`), explicit `n = 1` counterexample
     (`0 < 1`), `n = 4` `TC_d` (`3^{...}`) and `AC_d` (`4^{...}`) lower bounds, and the elementary
     proof `∀ H ≤ S_4, IsSimpleGroup H → Nat.card H ≤ 3`;
   - `Corollary 5` for arbitrary transitive subgroups `G ≤ S_n` containing any simple `H ≤ G`
     (`TC_d`/`TC`) or prime-power cyclic `C_q ≤ G` (`AC_d`/`AC`).

## References

- William He and Benjamin Rossman (2023), *Symmetric Formulas for Products of Permutations*,
  ITCS 2023, LIPIcs vol. 251, pp. 68:1–68:23, `https://doi.org/10.4230/LIPIcs.ITCS.2023.68`.
- William He and Benjamin Rossman (2022), *Symmetric Formulas for Products of Permutations*
  (full version with Section 7 prime-power `C_q` proof), arXiv:2211.15520,
  `https://doi.org/10.48550/arXiv.2211.15520`.
-/

set_option autoImplicit false

namespace PNP.HR23CyclicPrimePowerTheorem

open PNP.HR23SymFormulaCore
open PNP.HR23ComplexityGameCore
open PNP.HR23NonAbelianSimpleCore
open PNP.HR23CyclicPrimeCore

/-! ## Section 4: Prime-Power Cyclic `C_q` Lower Bounds (arXiv:2211.15520 Section 7) -/

section PrimePowerCq

/-- Single-coordinate `p`-torsion embedding `ZMod p →+ ZMod (p ^ t)` sending `a ↦ p^{t-1} * a.val`. -/
def embedFp1 (p t : Nat) [Fact (Nat.Prime p)] (ht : 1 ≤ t) : ZMod p →+ ZMod (p ^ t) where
  toFun a := ((p ^ (t - 1) * a.val : Nat) : ZMod (p ^ t))
  map_zero' := by simp
  map_add' a b := by
    have : NeZero (p ^ t) := ⟨pow_ne_zero t (Fact.out : Nat.Prime p).ne_zero⟩
    have hdiv : (a + b).val + p * ((a.val + b.val) / p) = a.val + b.val := by
      have hval : (a + b).val = (a.val + b.val) % p := ZMod.val_add a b
      rw [hval, Nat.mod_add_div]
    have hpow : p ^ (t - 1) * p = p ^ t := by
      rw [← pow_succ, Nat.sub_add_cancel ht]
    have hmul : p ^ (t - 1) * (a.val + b.val) =
        p ^ (t - 1) * (a + b).val + p ^ t * ((a.val + b.val) / p) := by
      calc p ^ (t - 1) * (a.val + b.val)
          = p ^ (t - 1) * ((a + b).val + p * ((a.val + b.val) / p)) := by rw [hdiv]
        _ = p ^ (t - 1) * (a + b).val + (p ^ (t - 1) * p) * ((a.val + b.val) / p) := by ring
        _ = p ^ (t - 1) * (a + b).val + p ^ t * ((a.val + b.val) / p) := by rw [hpow]
    calc ((p ^ (t - 1) * (a + b).val : Nat) : ZMod (p ^ t))
        = ((p ^ (t - 1) * (a + b).val : Nat) : ZMod (p ^ t)) +
            ((p ^ t : Nat) : ZMod (p ^ t)) * (((a.val + b.val) / p : Nat) : ZMod (p ^ t)) := by
          rw [ZMod.natCast_self, zero_mul, add_zero]
      _ = ((p ^ (t - 1) * (a + b).val + p ^ t * ((a.val + b.val) / p) : Nat) : ZMod (p ^ t)) := by
          simp only [Nat.cast_add, Nat.cast_mul]
      _ = ((p ^ (t - 1) * (a.val + b.val) : Nat) : ZMod (p ^ t)) := by rw [← hmul]
      _ = ((p ^ (t - 1) * a.val : Nat) : ZMod (p ^ t)) +
          ((p ^ (t - 1) * b.val : Nat) : ZMod (p ^ t)) := by
          rw [Nat.mul_add, Nat.cast_add]

/-- `embedFp1 p t ht` is injective. -/
theorem embedFp1_injective (p t : Nat) [Fact (Nat.Prime p)] (ht : 1 ≤ t) :
    Function.Injective (embedFp1 p t ht) := by
  have : NeZero (p ^ t) := ⟨pow_ne_zero t (Fact.out : Nat.Prime p).ne_zero⟩
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hpow : p ^ (t - 1) * p = p ^ t := by rw [← pow_succ, Nat.sub_add_cancel ht]
  intro a b hab
  have hval : (p ^ (t - 1) * a.val) % p ^ t = (p ^ (t - 1) * b.val) % p ^ t := by
    have h1 : ((p ^ (t - 1) * a.val : Nat) : ZMod (p ^ t)).val =
        ((p ^ (t - 1) * b.val : Nat) : ZMod (p ^ t)).val := congrArg ZMod.val hab
    rw [ZMod.val_natCast, ZMod.val_natCast] at h1
    exact h1
  have ha_lt : p ^ (t - 1) * a.val < p ^ t := by
    rw [← hpow]; exact Nat.mul_lt_mul_of_pos_left a.val_lt (pow_pos hp_pos _)
  have hb_lt : p ^ (t - 1) * b.val < p ^ t := by
    rw [← hpow]; exact Nat.mul_lt_mul_of_pos_left b.val_lt (pow_pos hp_pos _)
  rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hval
  exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left (pow_pos hp_pos _) hval)

/-- Image of `embedFp1 p t ht` is exactly the `p`-torsion `{z : ZMod (p ^ t) | p • z = 0}`. -/
theorem mem_range_embedFp1_iff (p t : Nat) [Fact (Nat.Prime p)] (ht : 1 ≤ t) (z : ZMod (p ^ t)) :
    z ∈ (embedFp1 p t ht).range ↔ p • z = 0 := by
  have : NeZero (p ^ t) := ⟨pow_ne_zero t (Fact.out : Nat.Prime p).ne_zero⟩
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hpow : p ^ (t - 1) * p = p ^ t := by rw [← pow_succ, Nat.sub_add_cancel ht]
  constructor
  · rintro ⟨a, rfl⟩
    rw [nsmul_eq_mul]
    change (p : ZMod (p ^ t)) * ((p ^ (t - 1) * a.val : Nat) : ZMod (p ^ t)) = 0
    have hnat : p * (p ^ (t - 1) * a.val) = p ^ t * a.val := by
      rw [← mul_assoc, mul_comm p, hpow]
    calc (p : ZMod (p ^ t)) * ((p ^ (t - 1) * a.val : Nat) : ZMod (p ^ t))
        = ((p * (p ^ (t - 1) * a.val) : Nat) : ZMod (p ^ t)) := (Nat.cast_mul _ _).symm
      _ = ((p ^ t * a.val : Nat) : ZMod (p ^ t)) := by rw [hnat]
      _ = ((p ^ t : Nat) : ZMod (p ^ t)) * (a.val : ZMod (p ^ t)) := Nat.cast_mul _ _
      _ = 0 := by rw [ZMod.natCast_self, zero_mul]
  · intro hz
    have hval0 : (p * z.val) % p ^ t = 0 := by
      have h1 : ((p * z.val : Nat) : ZMod (p ^ t)).val = (0 : ZMod (p ^ t)).val := by
        have hz' : ((p * z.val : Nat) : ZMod (p ^ t)) = 0 := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]; exact hz
        exact congrArg ZMod.val hz'
      rw [ZMod.val_natCast, ZMod.val_zero] at h1
      exact h1
    have hdvd : p ^ t ∣ p * z.val := Nat.dvd_of_mod_eq_zero hval0
    have hdvd1 : p * p ^ (t - 1) ∣ p * z.val := by
      have : p * p ^ (t - 1) = p ^ t := by rw [mul_comm, hpow]
      rwa [this]
    have hdvd' : p ^ (t - 1) ∣ z.val := (Nat.mul_dvd_mul_iff_left hp_pos).mp hdvd1
    rcases hdvd' with ⟨m, hm⟩
    have hm_lt : m < p := by
      have hzt := z.val_lt
      rw [hm, ← hpow] at hzt
      exact Nat.lt_of_mul_lt_mul_left hzt
    refine ⟨(m : ZMod p), ?_⟩
    have hmval : ((m : ZMod p)).val = m := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm_lt]
    show ((p ^ (t - 1) * ((m : ZMod p)).val : Nat) : ZMod (p ^ t)) = z
    rw [hmval, ← hm, ZMod.natCast_zmod_val]

/-- Coordinatewise `p`-torsion embedding `embedFp : (Fin k → ZMod p) →+ (Fin k → ZMod (p ^ t))`. -/
def embedFp (p t k : Nat) [Fact (Nat.Prime p)] (ht : 1 ≤ t) :
    (Fin k → ZMod p) →+ (Fin k → ZMod (p ^ t)) where
  toFun v j := embedFp1 p t ht (v j)
  map_zero' := funext fun _ => map_zero _
  map_add' u v := funext fun j => map_add _ (u j) (v j)

/-- `embedFp p t k ht` is injective. -/
theorem embedFp_injective (p t k : Nat) [Fact (Nat.Prime p)] (ht : 1 ≤ t) :
    Function.Injective (embedFp p t k ht) := by
  intro u v h
  funext j
  exact embedFp1_injective p t ht (congrFun h j)

/-- Image of `embedFp` is exactly `{x : Fin k → ZMod (p ^ t) | p • x = 0}`. -/
theorem mem_range_embedFp_iff (p t k : Nat) [Fact (Nat.Prime p)] (ht : 1 ≤ t)
    (x : Fin k → ZMod (p ^ t)) : x ∈ (embedFp p t k ht).range ↔ p • x = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    funext j
    exact (mem_range_embedFp1_iff p t ht _).mp ⟨v j, rfl⟩
  · intro hx
    have hcoord : ∀ j : Fin k, ∃ a : ZMod p, embedFp1 p t ht a = x j := fun j =>
      (mem_range_embedFp1_iff p t ht (x j)).mpr (congrFun hx j)
    exact ⟨fun j => (hcoord j).choose, funext fun j => (hcoord j).choose_spec⟩

/-- **He–Rossman (2023) Definition 30 (`subspaceVH`):**
For `H : AddSubgroup (Fin k → ZMod (p ^ t))`, `V_H := H ∩ C_p^k` viewed as an `𝔽_p`-subspace of
`Fin k → ZMod p`. -/
def subspaceVH {p t k : Nat} [Fact (Nat.Prime p)] (ht : 1 ≤ t)
    (H : AddSubgroup (Fin k → ZMod (p ^ t))) : Submodule (ZMod p) (Fin k → ZMod p) :=
  addSubgroupToFpSubmodule (H.comap (embedFp p t k ht))

/-- Membership in `subspaceVH ht H`. -/
@[simp] theorem mem_subspaceVH {p t k : Nat} [Fact (Nat.Prime p)] (ht : 1 ≤ t)
    (H : AddSubgroup (Fin k → ZMod (p ^ t))) (v : Fin k → ZMod p) :
    v ∈ subspaceVH ht H ↔ embedFp p t k ht v ∈ H :=
  Iff.rfl

/-- `subspaceVH` is monotone in `H`. -/
theorem subspaceVH_mono {p t k : Nat} [Fact (Nat.Prime p)] (ht : 1 ≤ t)
    {U H : AddSubgroup (Fin k → ZMod (p ^ t))} (hUH : U ≤ H) :
    subspaceVH ht U ≤ subspaceVH ht H :=
  fun _ hv => hUH hv

/-- For a prime power `q = p ^ t`, `cycAct ψ (embedFp1 p t ht 1) 0 ≠ 0` forces `Stab_{C_q}(0) = {0}`. -/
theorem cycAct_primePower_free_zero {p t n : Nat} [Fact (Nat.Prime p)] (ht : 1 ≤ t) [NeZero n]
    (ψ : Multiplicative (ZMod (p ^ t)) →* Equiv.Perm (Fin n))
    (hmove : cycAct ψ (embedFp1 p t ht 1) 0 ≠ 0) (z : ZMod (p ^ t)) :
    cycAct ψ z 0 = 0 ↔ z = 0 := by
  have : NeZero (p ^ t) := ⟨pow_ne_zero t (Fact.out : Nat.Prime p).ne_zero⟩
  have hp : Nat.Prime p := Fact.out
  constructor
  · intro hz
    by_contra hz0
    let S : AddSubgroup (ZMod (p ^ t)) :=
      { carrier := {w | cycAct ψ w 0 = 0}
        add_mem' := fun {a b} ha hb => by
          show cycAct ψ (a + b) 0 = 0
          rw [cycAct_add, Equiv.Perm.mul_apply, hb, ha]
        zero_mem' := by simp
        neg_mem' := fun {a} ha => by
          show cycAct ψ (-a) 0 = 0
          have h1 := congrArg (cycAct ψ (-a)) ha
          rw [← Equiv.Perm.mul_apply, ← cycAct_add, neg_add_cancel, cycAct_zero] at h1
          simpa using h1.symm }
    have hzS : z ∈ S := hz
    -- Extract the highest power of `p` dividing `z.val` (`0 < z.val < p ^ t`).
    have hz_pos : 0 < z.val := Nat.pos_of_ne_zero fun h0 =>
      hz0 (ZMod.val_injective (p ^ t) (by simpa using h0))
    have hfact : ∀ (m : Nat), 0 < m → ∃ e u : Nat, m = p ^ e * u ∧ ¬ p ∣ u := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro hm
        by_cases hd : p ∣ m
        · rcases hd with ⟨m', rfl⟩
          have hm'_pos : 0 < m' := Nat.pos_of_ne_zero fun h => by subst h; simp at hm
          have hm'_lt : m' < p * m' := by have := hp.two_le; nlinarith
          obtain ⟨e, u, heq, hu⟩ := ih m' hm'_lt hm'_pos
          refine ⟨e + 1, u, ?_, hu⟩
          rw [heq, pow_succ]; ring
        · exact ⟨0, m, by simp, hd⟩
    obtain ⟨e, u, hzu, hu_ndvd⟩ := hfact z.val hz_pos
    have he_lt : e < t := by
      by_contra hge
      have hle : t ≤ e := not_lt.mp hge
      have hpow_le : p ^ t ≤ p ^ e := Nat.pow_le_pow_right hp.pos hle
      have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hzu; omega
      have hzt := z.val_lt
      have : p ^ t ≤ z.val := by rw [hzu]; exact le_trans hpow_le (Nat.le_mul_of_pos_right _ hu_pos)
      omega
    have hu_ne0 : (u : ZMod p) ≠ 0 := by
      intro h0
      exact hu_ndvd ((ZMod.natCast_eq_zero_iff u p).mp h0)
    let c : Nat := ((u : ZMod p)⁻¹).val
    have hcu_mod : (c * u) % p = 1 := by
      have h1 : ((c * u : Nat) : ZMod p) = 1 := by
        rw [Nat.cast_mul]; simp [c, inv_mul_cancel₀ hu_ne0]
      have h2 := congrArg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_one] at h2
      exact h2
    have hmul_S : ((c * p ^ (t - 1 - e)) • z) ∈ S := S.nsmul_mem hzS (c * p ^ (t - 1 - e))
    have hval_eq : (c * p ^ (t - 1 - e)) • z = embedFp1 p t ht 1 := by
      have hpow1 : p ^ (t - 1 - e) * p ^ e = p ^ (t - 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hcu_eq : c * u = p * ((c * u) / p) + 1 := by
        have := Nat.div_add_mod (c * u) p
        rw [hcu_mod] at this; omega
      have hpowt : p ^ (t - 1) * p = p ^ t := by rw [← pow_succ, Nat.sub_add_cancel ht]
      have hnat : (c * p ^ (t - 1 - e)) * z.val =
          p ^ t * ((c * u) / p) + p ^ (t - 1) := by
        calc (c * p ^ (t - 1 - e)) * z.val
            = c * (p ^ (t - 1 - e) * p ^ e) * u := by rw [hzu]; ring
          _ = p ^ (t - 1) * (c * u) := by rw [hpow1]; ring
          _ = p ^ (t - 1) * (p * ((c * u) / p) + 1) := by conv_lhs => rw [hcu_eq]
          _ = (p ^ (t - 1) * p) * ((c * u) / p) + p ^ (t - 1) := by ring
          _ = p ^ t * ((c * u) / p) + p ^ (t - 1) := by rw [hpowt]
      calc (c * p ^ (t - 1 - e)) • z
          = (((c * p ^ (t - 1 - e)) * z.val : Nat) : ZMod (p ^ t)) := by
            rw [nsmul_eq_mul]
            conv_rhs => rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        _ = ((p ^ t * ((c * u) / p) + p ^ (t - 1) : Nat) : ZMod (p ^ t)) := by rw [hnat]
        _ = ((p ^ t : Nat) : ZMod (p ^ t)) * (((c * u) / p : Nat) : ZMod (p ^ t)) +
            ((p ^ (t - 1) : Nat) : ZMod (p ^ t)) := by rw [Nat.cast_add, Nat.cast_mul]
        _ = ((p ^ (t - 1) : Nat) : ZMod (p ^ t)) := by rw [ZMod.natCast_self, zero_mul, zero_add]
        _ = embedFp1 p t ht 1 := by
            change ((p ^ (t - 1) : Nat) : ZMod (p ^ t)) =
              ((p ^ (t - 1) * (1 : ZMod p).val : Nat) : ZMod (p ^ t))
            rw [ZMod.val_one, mul_one]
    rw [hval_eq] at hmul_S
    exact hmove hmul_S
  · rintro rfl; simp

/-- **Fixed He–Rossman (arXiv:2211.15520 Section 7) Lemma 35 (`hr23_lemma35_card_le_q_pow_finrank`):**
For every subgroup `H ≤ (ZMod (p ^ t))^k`, `|H| ≤ (p ^ t)^{finrank (V_H)}`. Proved via the
`p`-torsion filtration `H_s = {x ∈ H | p^s • x = 0}` (`s = 0..t`), avoiding the published
`i = 1..t-1` product indexing typo. -/
theorem hr23_lemma35_card_le_q_pow_finrank {p t k : Nat} [Fact (Nat.Prime p)] (ht : 1 ≤ t)
    (H : AddSubgroup (Fin k → ZMod (p ^ t))) :
    Nat.card H ≤ (p ^ t) ^ Module.finrank (ZMod p) (subspaceVH ht H) := by
  have : NeZero (p ^ t) := ⟨pow_ne_zero t (Fact.out : Nat.Prime p).ne_zero⟩
  let Hs : Nat → AddSubgroup (Fin k → ZMod (p ^ t)) := fun s =>
    { carrier := {x | x ∈ H ∧ (p ^ s) • x = 0}
      add_mem' := fun {a b} ha hb => ⟨H.add_mem ha.1 hb.1, by rw [smul_add, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨H.zero_mem, by simp⟩
      neg_mem' := fun {a} ha => ⟨H.neg_mem ha.1, by rw [smul_neg, ha.2, neg_zero]⟩ }
  have hH0 : Nat.card (Hs 0) = 1 := by
    have hsub : Subsingleton (Hs 0) := ⟨fun a b => Subtype.ext (by
      have ha : a.1 = 0 := by simpa [Hs] using a.2.2
      have hb : b.1 = 0 := by simpa [Hs] using b.2.2
      rw [ha, hb])⟩
    exact Nat.card_unique
  have hH1 : Nat.card (Hs 1) = p ^ Module.finrank (ZMod p) (subspaceVH ht H) := by
    let e : subspaceVH ht H ≃ Hs 1 :=
      { toFun := fun v => ⟨embedFp p t k ht v.1, v.2, by
          simpa using (mem_range_embedFp_iff p t k ht _).mp ⟨v.1, rfl⟩⟩
        invFun := fun x =>
          have hmem : x.1 ∈ (embedFp p t k ht).range :=
            (mem_range_embedFp_iff p t k ht x.1).mpr (by simpa using x.2.2)
          ⟨hmem.choose, by
            show embedFp p t k ht hmem.choose ∈ H
            rw [hmem.choose_spec]; exact x.2.1⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext <| embedFp_injective p t k ht (by
          exact ((mem_range_embedFp_iff p t k ht (embedFp p t k ht v)).mpr
            (by simpa using (mem_range_embedFp_iff p t k ht _).mp ⟨v, rfl⟩)).choose_spec)
        right_inv := fun ⟨x, hx⟩ => Subtype.ext (by
          exact ((mem_range_embedFp_iff p t k ht x).mpr (by simpa using hx.2)).choose_spec) }
    rw [← Nat.card_congr e, natCard_fpSubmodule]
  have hstep : ∀ s : Nat, Nat.card (Hs (s + 1)) ≤ Nat.card (Hs 1) * Nat.card (Hs s) := by
    intro s
    let mulP : Hs (s + 1) →+ Hs s :=
      { toFun := fun x => ⟨p • x.1, H.nsmul_mem x.2.1 p, by
          have h1 : (p ^ s) • (p • x.1) = (p ^ (s + 1)) • x.1 := by
            rw [← mul_nsmul, pow_succ']
          rw [h1]; exact x.2.2⟩
        map_zero' := Subtype.ext (by simp)
        map_add' := fun a b => Subtype.ext (smul_add p a.1 b.1) }
    have hker_le : Nat.card mulP.ker ≤ Nat.card (Hs 1) := by
      let f : mulP.ker → Hs 1 := fun x => ⟨x.1.1, x.1.2.1, by
        have hx : p • x.1.1 = 0 := congrArg Subtype.val x.2
        simpa using hx⟩
      have hf : Function.Injective f := fun a b hab =>
        Subtype.ext (Subtype.ext (congrArg (fun y : Hs 1 => y.1) hab))
      exact Nat.card_le_card_of_injective f hf
    have hrng_le : Nat.card mulP.range ≤ Nat.card (Hs s) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hcard_mul := AddSubgroup.card_mul_index mulP.ker
    have hidx_eq : mulP.ker.index = Nat.card mulP.range := by
      show Nat.card (Hs (s + 1) ⧸ mulP.ker) = Nat.card mulP.range
      exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange mulP).toEquiv
    rw [hidx_eq] at hcard_mul
    rw [← hcard_mul]
    exact Nat.mul_le_mul hker_le hrng_le
  have hpow_le : ∀ s : Nat, Nat.card (Hs s) ≤ (Nat.card (Hs 1)) ^ s := by
    intro s
    induction s with
    | zero => rw [hH0, pow_zero]
    | succ s ih =>
      rw [pow_succ']
      exact le_trans (hstep s) (Nat.mul_le_mul_left _ ih)
  have hHt : Nat.card H = Nat.card (Hs t) := by
    let e : H ≃ Hs t :=
      { toFun := fun x => ⟨x.1, x.2, by
          funext j
          simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply]
          have : ((p ^ t : Nat) : ZMod (p ^ t)) = 0 := ZMod.natCast_self (p ^ t)
          rw [this, zero_mul]⟩
        invFun := fun x => ⟨x.1, x.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr e
  rw [hHt]
  calc Nat.card (Hs t) ≤ (Nat.card (Hs 1)) ^ t := hpow_le t
    _ = (p ^ Module.finrank (ZMod p) (subspaceVH ht H)) ^ t := by rw [hH1]
    _ = (p ^ t) ^ Module.finrank (ZMod p) (subspaceVH ht H) := by rw [← pow_mul, mul_comm, pow_mul]

/-- Contrapositive form of `Lemma 35`: `(p ^ t) ^ m ≤ |H| → m ≤ finrank (V_H)`. -/
theorem hr23_lemma35_finrank_ge_of_card_ge {p t k m : Nat} [Fact (Nat.Prime p)] (ht : 1 ≤ t)
    (H : AddSubgroup (Fin k → ZMod (p ^ t)))
    (hcard : (p ^ t) ^ m ≤ Nat.card H) : m ≤ Module.finrank (ZMod p) (subspaceVH ht H) := by
  have hle := le_trans hcard (hr23_lemma35_card_le_q_pow_finrank ht H)
  have hqt : 1 < p ^ t := one_lt_pow₀ (Fact.out : Nat.Prime p).one_lt (by omega)
  exact (Nat.pow_le_pow_iff_right hqt).mp hle

/-- **Direct 4-Line Proof of He–Rossman (arXiv:2211.15520 Section 7) Lemma 34:**
If a depth-`0` `ACFormula` is `H`-invariant under `leftOnlyPerm ψ k` and nonconstant on
`embedFp '' W` (`V_H < W`), then `muPair (V_H) W = 1` and `1 ≤ Φ.leafSize`. -/
theorem hr23_lemma34_depth0_ac {p t n k : Nat} [Fact (Nat.Prime p)] (ht : 1 ≤ t) [NeZero n]
    (ψ : Multiplicative (ZMod (p ^ t)) →* Equiv.Perm (Fin n))
    {H : AddSubgroup (Fin k → ZMod (p ^ t))}
    {W : Submodule (ZMod p) (Fin k → ZMod p)} (hVW : subspaceVH ht H < W)
    (Φ : ACFormula (k * n * n)) (hdep0 : Φ.depth = 0)
    (hinv : ∀ h ∈ H, leftOnlyPerm ψ k h • Φ = Φ)
    (hnc : ∃ w₁ w₂ : Fin k → ZMod p, w₁ ∈ W ∧ w₂ ∈ W ∧
      Φ.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht w₁ j))) ≠
      Φ.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht w₂ j)))) :
    muPair (subspaceVH ht H) W = 1 ∧ 1 ≤ Φ.leafSize := by
  rcases hnc with ⟨w₁, w₂, hw₁W, hw₂W, hne⟩
  induction Φ using Quotient.inductionOn with
  | _ φ =>
    cases φ with
    | const b =>
      exfalso
      change (SymFormula.const b : ACFormula (k * n * n)).evalAC _ ≠
        (SymFormula.const b : ACFormula (k * n * n)).evalAC _ at hne
      simp at hne
    | gate op cs =>
      exfalso
      change RawSymFormula.depth (RawSymFormula.gate op cs) = 0 at hdep0
      simp only [RawSymFormula.depth] at hdep0
      omega
    | lit idx pol =>
      obtain ⟨⟨j₀, a₀, b₀⟩, rfl⟩ := (wordVarEquiv k n).surjective idx
      change (SymFormula.lit (wordVarEquiv k n (j₀, a₀, b₀)) pol : ACFormula (k * n * n)).evalAC _ ≠
        (SymFormula.lit (wordVarEquiv k n (j₀, a₀, b₀)) pol : ACFormula (k * n * n)).evalAC _ at hne
      -- Show `w₁ j₀ ≠ w₂ j₀`, since the literal only depends on coordinate `j₀`.
      have hw_ne : w₁ j₀ ≠ w₂ j₀ := by
        intro heq
        apply hne
        simp [SymFormula.evalAC_lit, wordInput_apply, embedFp, heq]
      -- Show `cycAct ψ (embedFp1 p t ht c) a₀ = a₀ → c = 0`.
      have hact_a₀_free : ∀ c : ZMod p, cycAct ψ (embedFp1 p t ht c) a₀ = a₀ → c = 0 := by
        intro c hc
        by_contra hc0
        have hfix_all : ∀ d : ZMod p, cycAct ψ (embedFp1 p t ht d) a₀ = a₀ := by
          intro d
          have hpow : ∀ m : Nat, cycAct ψ (embedFp1 p t ht ((m : ZMod p) * c)) a₀ = a₀ := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [Nat.cast_succ, add_mul, one_mul, map_add, cycAct_add, Equiv.Perm.mul_apply,
                hc, ih]
          have h1 := hpow (d * c⁻¹).val
          rwa [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hc0, mul_one] at h1
        have hconst : ∀ w : Fin k → ZMod p,
            decide (a₀ = cycAct ψ (embedFp p t k ht w j₀) b₀) = decide (a₀ = b₀) := fun w => by
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          have hneg := hfix_all (-w j₀)
          rw [map_neg, cycAct_neg] at hneg
          constructor
          · intro h
            have h1 := congrArg (⇑(cycAct ψ (embedFp1 p t ht (w j₀)))⁻¹) h
            simpa [hneg, embedFp] using h1
          · intro h
            have h1 := congrArg (cycAct ψ (embedFp1 p t ht (w j₀))) h
            have hpos := hfix_all (w j₀)
            simpa [hpos, embedFp] using h1
        apply hne
        simp only [SymFormula.evalAC_lit, wordInput_apply, hconst]
      -- From syntactic `H`-invariance, every `v ∈ V_H` has `v j₀ = 0`.
      have hv_zero : ∀ v ∈ subspaceVH ht H, v j₀ = 0 := by
        intro v hv
        have hfix := hinv (embedFp p t k ht v) hv
        change leftOnlyPerm ψ k (embedFp p t k ht v) •
            (SymFormula.lit (wordVarEquiv k n (j₀, a₀, b₀)) pol : ACFormula (k * n * n)) =
          SymFormula.lit (wordVarEquiv k n (j₀, a₀, b₀)) pol at hfix
        rw [SymFormula.smul_lit] at hfix
        have hidx : leftOnlyPerm ψ k (embedFp p t k ht v) (wordVarEquiv k n (j₀, a₀, b₀)) =
            wordVarEquiv k n (j₀, a₀, b₀) := (SymFormula.lit_inj hfix).1
        simp only [leftOnlyPerm_apply] at hidx
        have ha : cycAct ψ (embedFp1 p t ht (v j₀)) a₀ = a₀ :=
          (Prod.mk.inj (Prod.mk.inj ((wordVarEquiv k n).injective hidx)).2).1
        exact hact_a₀_free (v j₀) ha
      have he_in : Pi.single (M := fun _ => ZMod p) j₀ (1 : ZMod p) ∈ ann (subspaceVH ht H) := by
        intro v hv; simpa using hv_zero v hv
      have he_not : Pi.single (M := fun _ => ZMod p) j₀ (1 : ZMod p) ∉ ann W := by
        intro hW
        have hd := hW (w₁ - w₂) (W.sub_mem hw₁W hw₂W)
        simp only [dotProd_single_left, Pi.sub_apply] at hd
        exact hw_ne (sub_eq_zero.mp hd)
      refine ⟨le_antisymm ?_ (one_le_muPair hVW), ?_⟩
      · simpa using muPair_le_hw he_in he_not
      · change 1 ≤ (SymFormula.lit (wordVarEquiv k n (j₀, a₀, b₀)) pol : ACFormula (k * n * n)).leafSize
        simp

/-- Helper: any `ACFormula` taking two distinct values has `leafSize ≥ 1`. -/
theorem acFormula_leafSize_pos_of_nonconst {m : Nat} (Φ : ACFormula m)
    {x y : Fin m → Bool} (hxy : Φ.evalAC x ≠ Φ.evalAC y) : 1 ≤ Φ.leafSize := by
  have htc : Φ.toTCFormula.evalTC x ≠ Φ.toTCFormula.evalTC y := by simpa using hxy
  simpa [ACFormula.leafSize_toTCFormula] using tcFormula_leafSize_pos_of_nonconst Φ.toTCFormula htc

/-- Relabeling commutes with De Morgan negation `SymFormula.neg`. -/
theorem acFormula_smul_neg {m : Nat} (π : Equiv.Perm (Fin m)) (Φ : ACFormula m) :
    π • Φ.neg = (π • Φ).neg := by
  induction Φ using Quotient.inductionOn with
  | _ φ =>
    change Quotient.mk _ ((RawACFormula.neg φ).relab π) =
      Quotient.mk _ (RawACFormula.neg (φ.relab π))
    congr 1
    induction φ using RawSymFormula.ind with
    | const _ => simp [RawACFormula.neg, RawSymFormula.relab]
    | lit _ _ => simp [RawACFormula.neg, RawSymFormula.relab]
    | gate _ cs ih =>
      simp only [RawACFormula.neg, RawSymFormula.relab, List.map_map, RawSymFormula.gate.injEq,
        true_and]
      exact List.map_congr_left fun c hc => ih c hc

/-- Orbit-reduction step for `Theorem 36`: given a depth `≤ d + 1` `H`-invariant `ACFormula`
nonconstant on `embedFp '' W` (`V_H < W`, `dim W = dim V_H + 1`), produces a subgroup `U ≤ H`,
a codimension-1 extension `T > V_U` with `muPair V_H W ≤ (dim V_H - dim V_U + 1) * muPair V_U T`,
and a `U`-invariant formula `Ψ'` of `depth ≤ d` nonconstant on `embedFp '' T` with
`[H : U] * Ψ'.leafSize ≤ Φ.leafSize`. -/
private theorem hr23_theorem36_orbit_step {p t n k d : Nat} [Fact (Nat.Prime p)] (ht : 1 ≤ t)
    [NeZero n] (ψ : Multiplicative (ZMod (p ^ t)) →* Equiv.Perm (Fin n))
    {H : AddSubgroup (Fin k → ZMod (p ^ t))}
    {W : Submodule (ZMod p) (Fin k → ZMod p)} (hVW : subspaceVH ht H < W)
    (hWdim : Module.finrank (ZMod p) W = Module.finrank (ZMod p) (subspaceVH ht H) + 1)
    (Φ : ACFormula (k * n * n)) (hdep_pos : 1 ≤ Φ.depth) (hdep : Φ.depth ≤ d + 1)
    (hinv : ∀ h ∈ H, leftOnlyPerm ψ k h • Φ = Φ)
    (hnc : ∃ w₁ w₂ : Fin k → ZMod p, w₁ ∈ W ∧ w₂ ∈ W ∧
      Φ.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht w₁ j))) ≠
      Φ.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht w₂ j)))) :
    ∃ (U : AddSubgroup (Fin k → ZMod (p ^ t)))
      (T : Submodule (ZMod p) (Fin k → ZMod p))
      (Ψ' : ACFormula (k * n * n)),
      U ≤ H ∧ subspaceVH ht U < T ∧
      Module.finrank (ZMod p) T = Module.finrank (ZMod p) (subspaceVH ht U) + 1 ∧
      muPair (subspaceVH ht H) W ≤
        (Module.finrank (ZMod p) (subspaceVH ht H) -
          Module.finrank (ZMod p) (subspaceVH ht U) + 1) *
        muPair (subspaceVH ht U) T ∧
      Ψ'.depth ≤ d ∧
      (∀ u ∈ U, leftOnlyPerm ψ k u • Ψ' = Ψ') ∧
      (∃ t₁ t₂ : Fin k → ZMod p, t₁ ∈ T ∧ t₂ ∈ T ∧
        Ψ'.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht t₁ j))) ≠
        Ψ'.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht t₂ j)))) ∧
      Nat.card (H ⧸ U.addSubgroupOf H) * Ψ'.leafSize ≤ Φ.leafSize := by
  -- Helper proving the step specifically when the top gate is `ACGate.or`.
  have hOrCase : ∀ (Φ₀ : ACFormula (k * n * n)) (cs : Multiset (ACFormula (k * n * n))),
      Φ₀ = SymFormula.gate ACGate.or cs →
      Φ₀.depth ≤ d + 1 →
      (∀ h ∈ H, leftOnlyPerm ψ k h • Φ₀ = Φ₀) →
      (∃ w₁ w₂ : Fin k → ZMod p, w₁ ∈ W ∧ w₂ ∈ W ∧
        Φ₀.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht w₁ j))) ≠
        Φ₀.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht w₂ j)))) →
      ∃ (U : AddSubgroup (Fin k → ZMod (p ^ t)))
        (T : Submodule (ZMod p) (Fin k → ZMod p))
        (Ψ' : ACFormula (k * n * n)),
        U ≤ H ∧ subspaceVH ht U < T ∧
        Module.finrank (ZMod p) T = Module.finrank (ZMod p) (subspaceVH ht U) + 1 ∧
        muPair (subspaceVH ht H) W ≤
          (Module.finrank (ZMod p) (subspaceVH ht H) -
            Module.finrank (ZMod p) (subspaceVH ht U) + 1) *
          muPair (subspaceVH ht U) T ∧
        Ψ'.depth ≤ d ∧
        (∀ u ∈ U, leftOnlyPerm ψ k u • Ψ' = Ψ') ∧
        (∃ t₁ t₂ : Fin k → ZMod p, t₁ ∈ T ∧ t₂ ∈ T ∧
          Ψ'.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht t₁ j))) ≠
          Ψ'.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht t₂ j)))) ∧
        Nat.card (H ⧸ U.addSubgroupOf H) * Ψ'.leafSize ≤ Φ₀.leafSize := by
    intro Φ₀ cs hΦ₀ hdep₀ hinv₀ hnc₀
    have hcs_inv : ∀ h ∈ H, cs.map (leftOnlyPerm ψ k h • ·) = cs := fun h hh => by
      have h1 := hinv₀ h hh
      rw [hΦ₀, SymFormula.smul_gate] at h1
      exact (SymFormula.gate_inj h1).2
    have heval_or : ∀ x, Φ₀.evalAC x = true ↔ ∃ Ψ ∈ cs, Ψ.evalAC x = true := fun x => by
      rw [hΦ₀, ACFormula.eval_gate_or]
    have heval_shift : ∀ (h : Fin k → ZMod (p ^ t)) (Ψ : ACFormula (k * n * n))
        (x : Fin k → ZMod (p ^ t)),
        (leftOnlyPerm ψ k h • Ψ).evalAC (wordInput (fun j => cycAct ψ (x j))) =
          Ψ.evalAC (wordInput (fun j => cycAct ψ ((-h + x) j))) := by
      intro h Ψ x
      have hinv_p : (leftOnlyPerm ψ k h)⁻¹ = leftOnlyPerm ψ k (-h) := by
        show (leftOnlyHom ψ k (Multiplicative.ofAdd h))⁻¹ =
          leftOnlyHom ψ k (Multiplicative.ofAdd (-h))
        rw [← map_inv]; rfl
      rw [ACFormula.eval_smul_eq, hinv_p, permActInput_leftOnlyPerm]
    -- Pick `wTrue, wFalse ∈ W` where `Φ₀` is `true` and `false`.
    rcases hnc₀ with ⟨w₁, w₂, hw₁W, hw₂W, hne₀⟩
    have hex_TF : ∃ wT wF : Fin k → ZMod p, wT ∈ W ∧ wF ∈ W ∧
        Φ₀.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht wT j))) = true ∧
        Φ₀.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht wF j))) = false := by
      cases h1 : Φ₀.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht w₁ j)))
      · cases h2 : Φ₀.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht w₂ j)))
        · exact absurd (h1.trans h2.symm) hne₀
        · exact ⟨w₂, w₁, hw₂W, hw₁W, h2, h1⟩
      · cases h2 : Φ₀.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht w₂ j)))
        · exact ⟨w₁, w₂, hw₁W, hw₂W, h1, h2⟩
        · exact absurd (h1.trans h2.symm) hne₀
    rcases hex_TF with ⟨wT, wF, hwTW, hwFW, hΦT, hΦF⟩
    -- Pick a child `Ψ₀ ∈ cs` evaluating to `true` at `wT`.
    obtain ⟨Ψ₀, hΨ₀_mem, hΨ₀_true⟩ := (heval_or _).mp hΦT
    -- Orbit `O` of `Ψ₀` under `H`, as a `Finset` (so `O.val ≤ cs`).
    classical
    let O : Finset (ACFormula (k * n * n)) :=
      (Finset.univ : Finset H).image fun h => leftOnlyPerm ψ k h.1 • Ψ₀
    have hO_sub_cs : O.val ≤ cs := by
      rw [Multiset.le_iff_count]
      intro Ψ
      by_cases hΨO : Ψ ∈ O
      · rw [Multiset.count_eq_one_of_mem O.nodup hΨO]
        rcases Finset.mem_image.mp hΨO with ⟨h, _, rfl⟩
        have hmem_cs : leftOnlyPerm ψ k h.1 • Ψ₀ ∈ cs := by
          rw [← hcs_inv h.1 h.2]
          exact Multiset.mem_map_of_mem _ hΨ₀_mem
        exact Multiset.count_pos.mpr hmem_cs
      · rw [Multiset.count_eq_zero.mpr hΨO]; exact Nat.zero_le _
    let Φ_O : ACFormula (k * n * n) := SymFormula.gate ACGate.or O.val
    have hΦO_eval : ∀ x, Φ_O.evalAC x = true ↔ ∃ Ψ ∈ O, Ψ.evalAC x = true := fun x => by
      simpa [Φ_O] using ACFormula.eval_gate_or O.val x
    -- `Φ_O` is `H`-invariant.
    have hΦO_inv : ∀ h ∈ H, leftOnlyPerm ψ k h • Φ_O = Φ_O := fun h hh => by
      change leftOnlyPerm ψ k h • SymFormula.gate ACGate.or O.val = SymFormula.gate ACGate.or O.val
      rw [SymFormula.smul_gate]
      congr 1
      have hmap_nodup : (O.val.map (leftOnlyPerm ψ k h • ·)).Nodup :=
        O.nodup.map fun a b hab => by
          have := congrArg ((leftOnlyPerm ψ k h)⁻¹ • ·) hab
          simpa using this
      have hO_eq : O.val.map (leftOnlyPerm ψ k h • ·) = O.val := by
        have hmem_iff : ∀ Ψ, Ψ ∈ O.val.map (leftOnlyPerm ψ k h • ·) ↔ Ψ ∈ O.val := fun Ψ => by
          simp only [Multiset.mem_map, Finset.mem_val, O, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, ⟨h', rfl⟩, rfl⟩
            refine ⟨⟨h + h'.1, H.add_mem hh h'.2⟩, ?_⟩
            have hmul : leftOnlyPerm ψ k (h + h'.1) = leftOnlyPerm ψ k h * leftOnlyPerm ψ k h'.1 :=
              map_mul (leftOnlyHom ψ k) (Multiplicative.ofAdd h) (Multiplicative.ofAdd h'.1)
            change leftOnlyPerm ψ k (h + h'.1) • Ψ₀ = _
            rw [hmul, mul_smul]
          · rintro ⟨h', rfl⟩
            refine ⟨leftOnlyPerm ψ k (-h + h'.1) • Ψ₀,
              ⟨⟨-h + h'.1, H.add_mem (H.neg_mem hh) h'.2⟩, rfl⟩, ?_⟩
            rw [← mul_smul]
            have hmul : leftOnlyPerm ψ k h * leftOnlyPerm ψ k (-h + h'.1) =
                leftOnlyPerm ψ k h'.1 := by
              show leftOnlyHom ψ k (Multiplicative.ofAdd h) *
                  leftOnlyHom ψ k (Multiplicative.ofAdd (-h + h'.1)) =
                leftOnlyHom ψ k (Multiplicative.ofAdd h'.1)
              rw [← map_mul]
              exact congrArg (leftOnlyHom ψ k)
                (show Multiplicative.ofAdd (h + (-h + h'.1)) = Multiplicative.ofAdd h'.1 by simp)
            rw [hmul]
        exact Multiset.ext.mpr fun Ψ => by
          by_cases hΨ : Ψ ∈ O.val
          · rw [Multiset.count_eq_one_of_mem hmap_nodup ((hmem_iff Ψ).mpr hΨ),
              Multiset.count_eq_one_of_mem O.nodup hΨ]
          · rw [Multiset.count_eq_zero.mpr (fun hm => hΨ ((hmem_iff Ψ).mp hm)),
              Multiset.count_eq_zero.mpr hΨ]
      exact hO_eq
    -- `Φ_O` is `true` at `wT` and `false` at `wF`!
    have hΦO_T : Φ_O.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht wT j))) = true :=
      (hΦO_eval _).mpr ⟨Ψ₀, Finset.mem_image.mpr ⟨⟨0, H.zero_mem⟩, Finset.mem_univ _, by
        show leftOnlyPerm ψ k 0 • Ψ₀ = Ψ₀
        have : leftOnlyPerm ψ k 0 = 1 := map_one (leftOnlyHom ψ k)
        rw [this, one_smul]⟩, hΨ₀_true⟩
    have hΦO_F : Φ_O.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht wF j))) = false := by
      cases hval : Φ_O.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht wF j)))
      · rfl
      · exfalso
        obtain ⟨Ψ, hΨO, hΨt⟩ := (hΦO_eval _).mp hval
        have hΨcs : Ψ ∈ cs := Multiset.mem_of_le hO_sub_cs hΨO
        have hΦF' := (heval_or _).mpr ⟨Ψ, hΨcs, hΨt⟩
        rw [hΦF] at hΦF'; exact Bool.false_ne_true hΦF'
    -- Stabilizer `U ≤ H` of `Ψ₀` (and of every element in `O`, since `H` is abelian!).
    let U : AddSubgroup (Fin k → ZMod (p ^ t)) :=
      { carrier := {u | u ∈ H ∧ leftOnlyPerm ψ k u • Ψ₀ = Ψ₀}
        add_mem' := fun {a b} ha hb => ⟨H.add_mem ha.1 hb.1, by
          have hmul : leftOnlyPerm ψ k (a + b) = leftOnlyPerm ψ k a * leftOnlyPerm ψ k b :=
            map_mul (leftOnlyHom ψ k) (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
          rw [hmul, mul_smul, hb.2, ha.2]⟩
        zero_mem' := ⟨H.zero_mem, by
          have : leftOnlyPerm ψ k 0 = 1 := map_one (leftOnlyHom ψ k)
          rw [this, one_smul]⟩
        neg_mem' := fun {a} ha => ⟨H.neg_mem ha.1, by
          have hinv : leftOnlyPerm ψ k (-a) = (leftOnlyPerm ψ k a)⁻¹ :=
            map_inv (leftOnlyHom ψ k) (Multiplicative.ofAdd a)
          rw [hinv]; exact inv_smul_eq_iff.mpr ha.2.symm⟩ }
    have hUH : U ≤ H := fun _ hu => hu.1
    -- Every `Ψ ∈ O` is `U`-invariant, has `Ψ.leafSize = Ψ₀.leafSize`, and `Ψ.depth ≤ d`.
    have hO_props : ∀ Ψ ∈ O,
        (∀ u ∈ U, leftOnlyPerm ψ k u • Ψ = Ψ) ∧ Ψ.leafSize = Ψ₀.leafSize ∧ Ψ.depth ≤ d := by
      intro Ψ hΨO
      rcases Finset.mem_image.mp hΨO with ⟨h, _, rfl⟩
      refine ⟨fun u hu => ?_, SymFormula.leafSize_relab _ _, ?_⟩
      · have hcomm : leftOnlyPerm ψ k u * leftOnlyPerm ψ k h.1 =
            leftOnlyPerm ψ k h.1 * leftOnlyPerm ψ k u := by
          have h1 := map_mul (leftOnlyHom ψ k) (Multiplicative.ofAdd u) (Multiplicative.ofAdd h.1)
          have h2 := map_mul (leftOnlyHom ψ k) (Multiplicative.ofAdd h.1) (Multiplicative.ofAdd u)
          show leftOnlyHom ψ k (Multiplicative.ofAdd u) * leftOnlyHom ψ k (Multiplicative.ofAdd h.1) =
            leftOnlyHom ψ k (Multiplicative.ofAdd h.1) * leftOnlyHom ψ k (Multiplicative.ofAdd u)
          rw [← h1, ← h2]
          exact congrArg (leftOnlyHom ψ k) (mul_comm _ _)
        rw [← mul_smul, hcomm, mul_smul, hu.2]
      · rw [SymFormula.depth_relab]
        have hlt := SymFormula.depth_lt_depth_gate ACGate.or hΨ₀_mem
        rw [← hΦ₀] at hlt
        omega
    -- Orbit-stabilizer cardinality: `O.card = Nat.card (H ⧸ U.addSubgroupOf H)`.
    have hO_card : O.card = Nat.card (H ⧸ U.addSubgroupOf H) := by
      let f : (H ⧸ U.addSubgroupOf H) → O :=
        fun q => Quotient.liftOn' q (fun h => ⟨leftOnlyPerm ψ k h.1 • Ψ₀,
          Finset.mem_image.mpr ⟨h, Finset.mem_univ h, rfl⟩⟩)
          (fun h₁ h₂ hrel => Subtype.ext (by
            have hdiff : -h₁ + h₂ ∈ U.addSubgroupOf H := QuotientAddGroup.leftRel_apply.mp hrel
            have hmemU : -h₁.1 + h₂.1 ∈ U := hdiff
            have hmul : leftOnlyPerm ψ k h₁.1 * leftOnlyPerm ψ k (-h₁.1 + h₂.1) =
                leftOnlyPerm ψ k h₂.1 := by
              show leftOnlyHom ψ k (Multiplicative.ofAdd h₁.1) *
                  leftOnlyHom ψ k (Multiplicative.ofAdd (-h₁.1 + h₂.1)) =
                leftOnlyHom ψ k (Multiplicative.ofAdd h₂.1)
              rw [← map_mul]
              exact congrArg (leftOnlyHom ψ k)
                (show Multiplicative.ofAdd (h₁.1 + (-h₁.1 + h₂.1)) = Multiplicative.ofAdd h₂.1 by simp)
            calc leftOnlyPerm ψ k h₁.1 • Ψ₀
                = leftOnlyPerm ψ k h₁.1 • (leftOnlyPerm ψ k (-h₁.1 + h₂.1) • Ψ₀) := by rw [hmemU.2]
              _ = leftOnlyPerm ψ k h₂.1 • Ψ₀ := by rw [← mul_smul, hmul]))
      have hf_bij : Function.Bijective f := by
        constructor
        · intro q₁ q₂ h
          refine Quotient.inductionOn₂' q₁ q₂ (fun h₁ h₂ heq => ?_) h
          have hact : leftOnlyPerm ψ k h₁.1 • Ψ₀ = leftOnlyPerm ψ k h₂.1 • Ψ₀ :=
            congrArg Subtype.val heq
          refine QuotientAddGroup.eq.mpr ?_
          show -h₁.1 + h₂.1 ∈ U
          refine ⟨H.add_mem (H.neg_mem h₁.2) h₂.2, ?_⟩
          have hmul : leftOnlyPerm ψ k (-h₁.1 + h₂.1) =
              (leftOnlyPerm ψ k h₁.1)⁻¹ * leftOnlyPerm ψ k h₂.1 := by
            show leftOnlyHom ψ k (Multiplicative.ofAdd (-h₁.1 + h₂.1)) =
              (leftOnlyHom ψ k (Multiplicative.ofAdd h₁.1))⁻¹ *
                leftOnlyHom ψ k (Multiplicative.ofAdd h₂.1)
            rw [← map_inv, ← map_mul]; rfl
          rw [hmul, mul_smul, inv_smul_eq_iff, hact]
        · rintro ⟨Ψ, hΨO⟩
          rcases Finset.mem_image.mp hΨO with ⟨h, _, rfl⟩
          exact ⟨QuotientAddGroup.mk h, rfl⟩
      have hcard_eq : Nat.card (H ⧸ U.addSubgroupOf H) = Nat.card O :=
        Nat.card_congr (Equiv.ofBijective f hf_bij)
      rw [hcard_eq, Nat.card_eq_fintype_card, Fintype.card_coe]
    -- Size bound: `Nat.card (H ⧸ U.addSubgroupOf H) * Ψ₀.leafSize ≤ Φ₀.leafSize`.
    have hsize_le : Nat.card (H ⧸ U.addSubgroupOf H) * Ψ₀.leafSize ≤ Φ₀.leafSize := by
      have h1 : Φ_O.leafSize ≤ Φ₀.leafSize := by
        rw [hΦ₀, SymFormula.leafSize_gate, SymFormula.leafSize_gate]
        rcases Multiset.le_iff_exists_add.mp (Multiset.map_le_map hO_sub_cs) with ⟨rest, hrest⟩
        rw [hrest, Multiset.sum_add]
        exact Nat.le_add_right _ _
      have h2 : Φ_O.leafSize = O.card * Ψ₀.leafSize := by
        rw [SymFormula.leafSize_gate]
        have hmap : O.val.map SymFormula.leafSize = Multiset.replicate O.card Ψ₀.leafSize := by
          calc O.val.map SymFormula.leafSize
              = O.val.map (fun _ => Ψ₀.leafSize) :=
                Multiset.map_congr rfl fun Ψ hΨ => (hO_props Ψ hΨ).2.1
            _ = Multiset.replicate O.val.card Ψ₀.leafSize := Multiset.map_const' _ _
            _ = Multiset.replicate O.card Ψ₀.leafSize := rfl
        rw [hmap, Multiset.sum_replicate, smul_eq_mul]
      rw [← hO_card, ← h2]
      exact h1
    -- Apply greedy-basis `Lemma 27` to `V_U ≤ V_H < W`.
    obtain ⟨T, hUT, hTdim, hVHT_eq_W, hmu_bd⟩ :=
      hr23_lemma27_greedy_basis (subspaceVH_mono ht hUH) hVW hWdim
    -- Show `Φ_O` is constant on every `V_H`-coset `w + V_H`.
    have hΦO_coset : ∀ (w : Fin k → ZMod p) (v : Fin k → ZMod p), v ∈ subspaceVH ht H →
        Φ_O.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht (w + v) j))) =
        Φ_O.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht w j))) := by
      intro w v hv
      have hfix := hΦO_inv (-embedFp p t k ht v) (H.neg_mem hv)
      have h1 := congrArg (fun F => F.evalAC
        (wordInput (fun j => cycAct ψ (embedFp p t k ht w j)))) hfix
      rw [heval_shift, neg_neg] at h1
      have hadd : embedFp p t k ht v + embedFp p t k ht w = embedFp p t k ht (w + v) := by
        rw [add_comm, map_add]
      have hfun : (fun j => cycAct ψ ((embedFp p t k ht v + embedFp p t k ht w) j)) =
          (fun j => cycAct ψ (embedFp p t k ht (w + v) j)) := by rw [hadd]
      rw [hfun] at h1
      exact h1
    -- Split on `Φ_O(0)` to find `Ψ' ∈ O` (already shifted by `H`, so same `leafSize`, `depth`, `U`-inv)
    -- that is nonconstant on `embedFp '' T`.
    cases hΦO0 : Φ_O.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht 0 j)))
    · -- Case A: `Φ_O(0) = false`. Pick `Ψ₁ ∈ O` with `Ψ₁(wT) = true`, write `wT = v + t'`,
      -- and shift by `-embedFp v ∈ H`.
      obtain ⟨Ψ₁, hΨ₁_O, hΨ₁_T⟩ := (hΦO_eval _).mp hΦO_T
      have hwT_mem : wT ∈ subspaceVH ht H ⊔ T := hVHT_eq_W.symm ▸ hwTW
      rcases Submodule.mem_sup.mp hwT_mem with ⟨v, hvVH, t', ht'T, hv_add_t'⟩
      let Ψ' : ACFormula (k * n * n) := leftOnlyPerm ψ k (-embedFp p t k ht v) • Ψ₁
      have hΨ'_O : Ψ' ∈ O := by
        rcases Finset.mem_image.mp hΨ₁_O with ⟨h₁, _, rfl⟩
        refine Finset.mem_image.mpr ⟨⟨-embedFp p t k ht v + h₁.1,
          H.add_mem (H.neg_mem hvVH) h₁.2⟩, Finset.mem_univ _, ?_⟩
        have hmul : leftOnlyPerm ψ k (-embedFp p t k ht v + h₁.1) =
            leftOnlyPerm ψ k (-embedFp p t k ht v) * leftOnlyPerm ψ k h₁.1 :=
          map_mul (leftOnlyHom ψ k) (Multiplicative.ofAdd (-embedFp p t k ht v))
            (Multiplicative.ofAdd h₁.1)
        rw [hmul, mul_smul]
      have hΨ'_props := hO_props Ψ' hΨ'_O
      have hΨ'_0 : Ψ'.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht 0 j))) = false := by
        rw [heval_shift, neg_neg, map_zero, add_zero]
        cases hval : Ψ₁.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht v j)))
        · rfl
        · exfalso
          have hΦv : Φ_O.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht v j))) = true :=
            (hΦO_eval _).mpr ⟨Ψ₁, hΨ₁_O, hval⟩
          have hcos := hΦO_coset 0 v hvVH
          rw [zero_add, hΦO0] at hcos
          rw [hcos] at hΦv; exact Bool.false_ne_true hΦv
      have hΨ'_t' : Ψ'.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht t' j))) = true := by
        rw [heval_shift, neg_neg]
        have hsum : embedFp p t k ht v + embedFp p t k ht t' = embedFp p t k ht wT := by
          rw [← map_add, hv_add_t']
        have hfun : (fun j => cycAct ψ ((embedFp p t k ht v + embedFp p t k ht t') j)) =
            (fun j => cycAct ψ (embedFp p t k ht wT j)) := by rw [hsum]
        rw [hfun]; exact hΨ₁_T
      refine ⟨U, T, Ψ', hUH, hUT, hTdim, hmu_bd, hΨ'_props.2.2, hΨ'_props.1,
        ⟨0, t', T.zero_mem, ht'T, by rw [hΨ'_0, hΨ'_t']; decide⟩, ?_⟩
      rw [hΨ'_props.2.1]; exact hsize_le
    · -- Case B: `Φ_O(0) = true`. Pick `Ψ₁ ∈ O` with `Ψ₁(0) = true`, write `wF = v + t'`;
      -- then `t' = wF + (-v)` has `Φ_O(t') = Φ_O(wF) = false`, so `Ψ₁(t') = false` without shifting!
      obtain ⟨Ψ₁, hΨ₁_O, hΨ₁_0⟩ := (hΦO_eval _).mp hΦO0
      have hwF_mem : wF ∈ subspaceVH ht H ⊔ T := hVHT_eq_W.symm ▸ hwFW
      rcases Submodule.mem_sup.mp hwF_mem with ⟨v, hvVH, t', ht'T, hv_add_t'⟩
      have hΨ₁_props := hO_props Ψ₁ hΨ₁_O
      have hΨ₁_t' : Ψ₁.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht t' j))) = false := by
        cases hval : Ψ₁.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht t' j)))
        · rfl
        · exfalso
          have hΦt' : Φ_O.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht t' j))) = true :=
            (hΦO_eval _).mpr ⟨Ψ₁, hΨ₁_O, hval⟩
          have ht'_eq : t' = wF + (-v) := by rw [← hv_add_t']; abel
          have hcos := hΦO_coset wF (-v) ((subspaceVH ht H).neg_mem hvVH)
          rw [← ht'_eq, hΦO_F] at hcos
          rw [hcos] at hΦt'; exact Bool.false_ne_true hΦt'
      refine ⟨U, T, Ψ₁, hUH, hUT, hTdim, hmu_bd, hΨ₁_props.2.2, hΨ₁_props.1,
        ⟨0, t', T.zero_mem, ht'T, by rw [hΨ₁_0, hΨ₁_t']; decide⟩, ?_⟩
      rw [hΨ₁_props.2.1]; exact hsize_le
  -- Dispatch on the top gate of `Φ` (using `SymFormula.neg` to reduce `ACGate.and` to `ACGate.or`).
  rcases Quotient.exists_rep Φ with ⟨φ, hφ⟩
  cases φ with
  | const b =>
    exfalso
    have hΦ : Φ = SymFormula.const b := hφ.symm
    rw [hΦ, SymFormula.depth_const] at hdep_pos
    omega
  | lit idx pol =>
    exfalso
    have hΦ : Φ = SymFormula.lit idx pol := hφ.symm
    rw [hΦ, SymFormula.depth_lit] at hdep_pos
    omega
  | gate op cs =>
    cases op with
    | or =>
      have hgate : Φ = SymFormula.gate ACGate.or (Multiset.ofList (cs.map SymFormula.mk)) := by
        rw [← hφ, SymFormula.gate_ofList]; rfl
      exact hOrCase Φ (Multiset.ofList (cs.map SymFormula.mk)) hgate hdep hinv hnc
    | and =>
      let Φneg := Φ.neg
      have hgate_neg : Φneg =
          SymFormula.gate ACGate.or (Multiset.ofList ((cs.map RawACFormula.neg).map SymFormula.mk)) := by
        rw [SymFormula.gate_ofList]
        change Φ.neg = SymFormula.mk (RawSymFormula.gate ACGate.or (cs.map RawACFormula.neg))
        rw [← hφ]
        change SymFormula.mk (RawACFormula.neg (RawSymFormula.gate ACGate.and cs)) = _
        simp [RawACFormula.neg, ACGate.dual]
      have hdep_neg : Φneg.depth ≤ d + 1 := by
        rw [ACFormula.depth_neg]; exact hdep
      have hinv_neg : ∀ h ∈ H, leftOnlyPerm ψ k h • Φneg = Φneg := fun h hh => by
        change leftOnlyPerm ψ k h • Φ.neg = Φ.neg
        rw [acFormula_smul_neg, hinv h hh]
      have hnc_neg : ∃ w₁ w₂ : Fin k → ZMod p, w₁ ∈ W ∧ w₂ ∈ W ∧
          Φneg.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht w₁ j))) ≠
          Φneg.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht w₂ j))) := by
        rcases hnc with ⟨w₁, w₂, hw₁, hw₂, hne⟩
        refine ⟨w₁, w₂, hw₁, hw₂, ?_⟩
        simp only [Φneg, ACFormula.eval_neg]
        exact fun h => hne (Bool.not_inj h)
      obtain ⟨U, T, Ψ', hUH, hUT, hTdim, hmu_bd, hΨdep, hΨinv, hΨnc, hΨsize⟩ :=
        hOrCase Φneg (Multiset.ofList ((cs.map RawACFormula.neg).map SymFormula.mk))
          hgate_neg hdep_neg hinv_neg hnc_neg
      rw [ACFormula.leafSize_neg] at hΨsize
      exact ⟨U, T, Ψ', hUH, hUT, hTdim, hmu_bd, hΨdep, hΨinv, hΨnc, hΨsize⟩

/-- **Fixed He–Rossman (arXiv:2211.15520 Section 7) Theorem 36 (Depth-`d` `AC_d` Lower Bound):**
For every `d ≥ 1`, subgroup `H ≤ (ZMod (p ^ t))^k`, codimension-1 extension `W > V_H`, and
`H`-invariant `ACFormula` `Φ` of `depth ≤ d` nonconstant on `embedFp '' W`:
`|H| * q^{d * (muPair V_H W ^{1/d} - 1)} / q^{finrank V_H} ≤ Φ.leafSize` where `q = p ^ t`. -/
theorem hr23_theorem36_depth_lb {p t n k : Nat} [Fact (Nat.Prime p)] (ht : 1 ≤ t) [NeZero n]
    (ψ : Multiplicative (ZMod (p ^ t)) →* Equiv.Perm (Fin n)) :
    ∀ (d : Nat), 1 ≤ d →
      ∀ (H : AddSubgroup (Fin k → ZMod (p ^ t)))
        (W : Submodule (ZMod p) (Fin k → ZMod p)),
        subspaceVH ht H < W →
        Module.finrank (ZMod p) W = Module.finrank (ZMod p) (subspaceVH ht H) + 1 →
        ∀ (Φ : ACFormula (k * n * n)),
          Φ.depth ≤ d →
          (∀ h ∈ H, leftOnlyPerm ψ k h • Φ = Φ) →
          (∃ w₁ w₂ : Fin k → ZMod p, w₁ ∈ W ∧ w₂ ∈ W ∧
            Φ.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht w₁ j))) ≠
            Φ.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht w₂ j)))) →
          ((Nat.card H : ℝ) *
            ((p ^ t : Nat) : ℝ) ^ ((d : ℝ) * ((muPair (subspaceVH ht H) W : ℝ) ^ (1 / (d : ℝ)) - 1))) /
            ((p ^ t : Nat) : ℝ) ^ (Module.finrank (ZMod p) (subspaceVH ht H)) ≤
            (Φ.leafSize : ℝ) := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hq2 : 2 ≤ p ^ t := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ t := Nat.pow_le_pow_right (by omega) ht
  have hq_pos : (0 : ℝ) < ((p ^ t : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < p ^ t)
  have hq_ge1 : (1 : ℝ) ≤ ((p ^ t : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p ^ t)
  intro d
  induction d with
  | zero => intro hd; omega
  | succ d ih =>
    intro _ H W hVW hWdim Φ hdep hinv hnc
    -- Handle depth `0` directly via `Lemma 34` + `Lemma 35`.
    by_cases hdep0 : Φ.depth = 0
    · obtain ⟨hmu1, hleaf1⟩ := hr23_lemma34_depth0_ac ht ψ hVW Φ hdep0 hinv hnc
      have hcard_le : (Nat.card H : ℝ) ≤
          ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht H) := by
        exact_mod_cast hr23_lemma35_card_le_q_pow_finrank ht H
      have hden_pos : (0 : ℝ) < ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht H) :=
        pow_pos hq_pos _
      rw [hmu1]
      simp only [Nat.cast_one, Real.one_rpow, sub_self, mul_zero, Real.rpow_zero, mul_one]
      have hfrac_le1 : (Nat.card H : ℝ) /
          ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht H) ≤ 1 :=
        (div_le_one hden_pos).mpr hcard_le
      exact le_trans hfrac_le1 (by exact_mod_cast hleaf1)
    · have hdep_pos : 1 ≤ Φ.depth := by omega
      obtain ⟨U, T, Ψ', hUH, hUT, hTdim, hmu_bd, hΨdep, hΨinv, hΨnc, hΨsize⟩ :=
        hr23_theorem36_orbit_step ht ψ hVW hWdim Φ hdep_pos hdep hinv hnc
      -- Exact Lagrange identity `Nat.card H = Nat.card (H ⧸ U.addSubgroupOf H) * Nat.card U`.
      have hlag : Nat.card H = Nat.card (H ⧸ U.addSubgroupOf H) * Nat.card U := by
        have h1 := AddSubgroup.card_mul_index (U.addSubgroupOf H)
        have hcardU : Nat.card (U.addSubgroupOf H) = Nat.card U := by
          let e : U ≃ U.addSubgroupOf H :=
            { toFun := fun u => ⟨⟨u.1, hUH u.2⟩, u.2⟩
              invFun := fun u => ⟨u.1.1, u.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact (Nat.card_congr e).symm
        rw [hcardU, mul_comm] at h1
        exact h1.symm
      have hfr_le : Module.finrank (ZMod p) (subspaceVH ht U) ≤
          Module.finrank (ZMod p) (subspaceVH ht H) :=
        Submodule.finrank_mono (subspaceVH_mono ht hUH)
      let m : Nat := Module.finrank (ZMod p) (subspaceVH ht H) -
        Module.finrank (ZMod p) (subspaceVH ht U) + 1
      have hm1 : 1 ≤ m := Nat.succ_pos _
      have hmuH_pos : 1 ≤ muPair (subspaceVH ht H) W := one_le_muPair hVW
      have hmuU_pos : 1 ≤ muPair (subspaceVH ht U) T := one_le_muPair hUT
      have hdenH_pos : (0 : ℝ) < ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht H) :=
        pow_pos hq_pos _
      have hdenU_pos : (0 : ℝ) < ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht U) :=
        pow_pos hq_pos _
      have hpow_ratio :
          ((p ^ t : Nat) : ℝ) ^ (m - 1) /
            ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht H) =
          1 / ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht U) := by
        have hexp : Module.finrank (ZMod p) (subspaceVH ht U) + (m - 1) =
            Module.finrank (ZMod p) (subspaceVH ht H) := by simp only [m]; omega
        rw [← hexp, pow_add, div_eq_div_iff (by positivity) (by positivity)]
        ring
      cases d with
      | zero =>
        -- `d + 1 = 1`, so `Ψ'.depth = 0`, handled by `Lemma 34` + `Lemma 35`.
        have hΨdep0 : Ψ'.depth = 0 := by omega
        obtain ⟨hmuU1, hΨleaf1⟩ := hr23_lemma34_depth0_ac ht ψ hUT Ψ' hΨdep0 hΨinv hΨnc
        have hmu_le_m : muPair (subspaceVH ht H) W ≤ m := by
          simpa [hmuU1, m] using hmu_bd
        have hexp_le : ((muPair (subspaceVH ht H) W : ℝ) - 1) ≤ ((m - 1 : Nat) : ℝ) := by
          have : muPair (subspaceVH ht H) W - 1 ≤ m - 1 := by omega
          have hcast : ((muPair (subspaceVH ht H) W - 1 : Nat) : ℝ) ≤ ((m - 1 : Nat) : ℝ) := by
            exact_mod_cast this
          have hsub : ((muPair (subspaceVH ht H) W - 1 : Nat) : ℝ) =
              (muPair (subspaceVH ht H) W : ℝ) - 1 := by
            rw [Nat.cast_sub hmuH_pos, Nat.cast_one]
          linarith
        have hrpow_le :
            ((p ^ t : Nat) : ℝ) ^ (((0 + 1 : Nat) : ℝ) *
              ((muPair (subspaceVH ht H) W : ℝ) ^ (1 / ((0 + 1 : Nat) : ℝ)) - 1)) ≤
            ((p ^ t : Nat) : ℝ) ^ (m - 1) := by
          simp only [Nat.zero_add, Nat.cast_one, div_one, one_mul, Real.rpow_one]
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_le
        have hU_card : (Nat.card U : ℝ) ≤
            ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht U) := by
          exact_mod_cast hr23_lemma35_card_le_q_pow_finrank ht U
        have hidx_le : (Nat.card (H ⧸ U.addSubgroupOf H) : ℝ) ≤ (Φ.leafSize : ℝ) := by
          have : Nat.card (H ⧸ U.addSubgroupOf H) ≤ Φ.leafSize :=
            le_trans (Nat.le_mul_of_pos_right _ hΨleaf1) hΨsize
          exact_mod_cast this
        calc ((Nat.card H : ℝ) *
              ((p ^ t : Nat) : ℝ) ^ (((0 + 1 : Nat) : ℝ) *
                ((muPair (subspaceVH ht H) W : ℝ) ^ (1 / ((0 + 1 : Nat) : ℝ)) - 1))) /
              ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht H)
            ≤ ((Nat.card H : ℝ) * ((p ^ t : Nat) : ℝ) ^ (m - 1)) /
                ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht H) := by
              gcongr
          _ = (Nat.card H : ℝ) *
                (((p ^ t : Nat) : ℝ) ^ (m - 1) /
                  ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht H)) := by ring
          _ = (Nat.card H : ℝ) *
                (1 / ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht U)) := by
              rw [hpow_ratio]
          _ = (Nat.card (H ⧸ U.addSubgroupOf H) : ℝ) *
                ((Nat.card U : ℝ) /
                  ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht U)) := by
              rw [hlag, Nat.cast_mul]; ring
          _ ≤ (Nat.card (H ⧸ U.addSubgroupOf H) : ℝ) * 1 := by
              gcongr; exact (div_le_one hdenU_pos).mpr hU_card
          _ = (Nat.card (H ⧸ U.addSubgroupOf H) : ℝ) := mul_one _
          _ ≤ (Φ.leafSize : ℝ) := hidx_le
      | succ d' =>
        -- `d + 1 = d' + 2`, apply IH at `d' + 1 ≥ 1` and `hr23_am_gm_step`.
        have hih := ih (Nat.succ_pos d') U T hUT hTdim Ψ' hΨdep hΨinv hΨnc
        have hamgm := hr23_am_gm_step (d := d' + 1) (Nat.succ_pos d')
          (m := (m : ℝ)) (μ := (muPair (subspaceVH ht H) W : ℝ))
          (by exact_mod_cast hm1) (by exact_mod_cast hmuH_pos)
        have hmu_div_le :
            (muPair (subspaceVH ht H) W : ℝ) / (m : ℝ) ≤ (muPair (subspaceVH ht U) T : ℝ) := by
          rw [div_le_iff₀ (by exact_mod_cast hm1 : (0 : ℝ) < (m : ℝ))]
          have : (muPair (subspaceVH ht H) W : ℝ) ≤ (m : ℝ) * (muPair (subspaceVH ht U) T : ℝ) := by
            exact_mod_cast hmu_bd
          linarith
        have hrpow_mono :
            ((muPair (subspaceVH ht H) W : ℝ) / (m : ℝ)) ^ (1 / ((d' + 1 : Nat) : ℝ)) ≤
            (muPair (subspaceVH ht U) T : ℝ) ^ (1 / ((d' + 1 : Nat) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hmu_div_le (by positivity)
        have hexp_step :
            (((d' + 1 + 1 : Nat) : ℝ) *
              ((muPair (subspaceVH ht H) W : ℝ) ^ (1 / ((d' + 1 + 1 : Nat) : ℝ)) - 1)) ≤
            ((m - 1 : Nat) : ℝ) +
              ((d' + 1 : Nat) : ℝ) *
                ((muPair (subspaceVH ht U) T : ℝ) ^ (1 / ((d' + 1 : Nat) : ℝ)) - 1) := by
          have hm_sub : ((m - 1 : Nat) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub hm1, Nat.cast_one]
          rw [hm_sub]
          have hd_nn : (0 : ℝ) ≤ ((d' + 1 : Nat) : ℝ) := by positivity
          nlinarith
        have hrpow_step :
            ((p ^ t : Nat) : ℝ) ^ (((d' + 1 + 1 : Nat) : ℝ) *
              ((muPair (subspaceVH ht H) W : ℝ) ^ (1 / ((d' + 1 + 1 : Nat) : ℝ)) - 1)) ≤
            ((p ^ t : Nat) : ℝ) ^ (m - 1) *
              ((p ^ t : Nat) : ℝ) ^ (((d' + 1 : Nat) : ℝ) *
                ((muPair (subspaceVH ht U) T : ℝ) ^ (1 / ((d' + 1 : Nat) : ℝ)) - 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hq_pos]
          exact Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_step
        have hsize_real :
            (Nat.card (H ⧸ U.addSubgroupOf H) : ℝ) * (Ψ'.leafSize : ℝ) ≤ (Φ.leafSize : ℝ) := by
          exact_mod_cast hΨsize
        calc ((Nat.card H : ℝ) *
              ((p ^ t : Nat) : ℝ) ^ (((d' + 1 + 1 : Nat) : ℝ) *
                ((muPair (subspaceVH ht H) W : ℝ) ^ (1 / ((d' + 1 + 1 : Nat) : ℝ)) - 1))) /
              ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht H)
            ≤ ((Nat.card H : ℝ) * (((p ^ t : Nat) : ℝ) ^ (m - 1) *
                ((p ^ t : Nat) : ℝ) ^ (((d' + 1 : Nat) : ℝ) *
                  ((muPair (subspaceVH ht U) T : ℝ) ^ (1 / ((d' + 1 : Nat) : ℝ)) - 1)))) /
              ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht H) := by
              gcongr
          _ = (Nat.card H : ℝ) *
                (((p ^ t : Nat) : ℝ) ^ (m - 1) /
                  ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht H)) *
                ((p ^ t : Nat) : ℝ) ^ (((d' + 1 : Nat) : ℝ) *
                  ((muPair (subspaceVH ht U) T : ℝ) ^ (1 / ((d' + 1 : Nat) : ℝ)) - 1)) := by ring
          _ = (Nat.card (H ⧸ U.addSubgroupOf H) : ℝ) *
                (((Nat.card U : ℝ) *
                  ((p ^ t : Nat) : ℝ) ^ (((d' + 1 : Nat) : ℝ) *
                    ((muPair (subspaceVH ht U) T : ℝ) ^ (1 / ((d' + 1 : Nat) : ℝ)) - 1))) /
                  ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht U)) := by
              rw [hpow_ratio, hlag, Nat.cast_mul]; ring
          _ ≤ (Nat.card (H ⧸ U.addSubgroupOf H) : ℝ) * (Ψ'.leafSize : ℝ) := by
              gcongr
          _ ≤ (Φ.leafSize : ℝ) := hsize_real

/-- **Fixed He–Rossman (arXiv:2211.15520 Section 7) Theorem 36 (Unbounded-Depth `AC` Lower Bound):**
Direct induction on formula depth using `hr23_logb2_le_sub_one` (`log_2 m ≤ m - 1` for integer
`m ≥ 1`), proving `|H| * q^{log_2 (muPair V_H W)} / q^{finrank V_H} ≤ Φ.leafSize` at any depth. -/
theorem hr23_theorem36_unbounded_lb {p t n k : Nat} [Fact (Nat.Prime p)] (ht : 1 ≤ t) [NeZero n]
    (ψ : Multiplicative (ZMod (p ^ t)) →* Equiv.Perm (Fin n)) :
    ∀ (d : Nat) (H : AddSubgroup (Fin k → ZMod (p ^ t)))
      (W : Submodule (ZMod p) (Fin k → ZMod p)),
      subspaceVH ht H < W →
      Module.finrank (ZMod p) W = Module.finrank (ZMod p) (subspaceVH ht H) + 1 →
      ∀ (Φ : ACFormula (k * n * n)),
        Φ.depth ≤ d →
        (∀ h ∈ H, leftOnlyPerm ψ k h • Φ = Φ) →
        (∃ w₁ w₂ : Fin k → ZMod p, w₁ ∈ W ∧ w₂ ∈ W ∧
          Φ.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht w₁ j))) ≠
          Φ.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht w₂ j)))) →
        ((Nat.card H : ℝ) *
          ((p ^ t : Nat) : ℝ) ^ Real.logb 2 (muPair (subspaceVH ht H) W : ℝ)) /
          ((p ^ t : Nat) : ℝ) ^ (Module.finrank (ZMod p) (subspaceVH ht H)) ≤
          (Φ.leafSize : ℝ) := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hq2 : 2 ≤ p ^ t := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ t := Nat.pow_le_pow_right (by omega) ht
  have hq_pos : (0 : ℝ) < ((p ^ t : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < p ^ t)
  have hq_ge1 : (1 : ℝ) ≤ ((p ^ t : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p ^ t)
  intro d
  induction d with
  | zero =>
    intro H W hVW _ Φ hdep hinv hnc
    have hdep0 : Φ.depth = 0 := by omega
    obtain ⟨hmu1, hleaf1⟩ := hr23_lemma34_depth0_ac ht ψ hVW Φ hdep0 hinv hnc
    have hcard_le : (Nat.card H : ℝ) ≤
        ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht H) := by
      exact_mod_cast hr23_lemma35_card_le_q_pow_finrank ht H
    have hden_pos : (0 : ℝ) < ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht H) :=
      pow_pos hq_pos _
    rw [hmu1]
    simp only [Nat.cast_one, Real.logb_one, Real.rpow_zero, mul_one]
    exact le_trans ((div_le_one hden_pos).mpr hcard_le) (by exact_mod_cast hleaf1)
  | succ d ih =>
    intro H W hVW hWdim Φ hdep hinv hnc
    by_cases hdep0 : Φ.depth = 0
    · exact ih H W hVW hWdim Φ (by omega) hinv hnc
    · have hdep_pos : 1 ≤ Φ.depth := by omega
      obtain ⟨U, T, Ψ', hUH, hUT, hTdim, hmu_bd, hΨdep, hΨinv, hΨnc, hΨsize⟩ :=
        hr23_theorem36_orbit_step ht ψ hVW hWdim Φ hdep_pos hdep hinv hnc
      have hih := ih U T hUT hTdim Ψ' hΨdep hΨinv hΨnc
      have hlag : Nat.card H = Nat.card (H ⧸ U.addSubgroupOf H) * Nat.card U := by
        have h1 := AddSubgroup.card_mul_index (U.addSubgroupOf H)
        have hcardU : Nat.card (U.addSubgroupOf H) = Nat.card U := by
          let e : U ≃ U.addSubgroupOf H :=
            { toFun := fun u => ⟨⟨u.1, hUH u.2⟩, u.2⟩
              invFun := fun u => ⟨u.1.1, u.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact (Nat.card_congr e).symm
        rw [hcardU, mul_comm] at h1
        exact h1.symm
      have hfr_le : Module.finrank (ZMod p) (subspaceVH ht U) ≤
          Module.finrank (ZMod p) (subspaceVH ht H) :=
        Submodule.finrank_mono (subspaceVH_mono ht hUH)
      let m : Nat := Module.finrank (ZMod p) (subspaceVH ht H) -
        Module.finrank (ZMod p) (subspaceVH ht U) + 1
      have hm1 : 1 ≤ m := Nat.succ_pos _
      have hmuH_pos : 1 ≤ muPair (subspaceVH ht H) W := one_le_muPair hVW
      have hmuU_pos : 1 ≤ muPair (subspaceVH ht U) T := one_le_muPair hUT
      have hlog_step :
          Real.logb 2 (muPair (subspaceVH ht H) W : ℝ) ≤
          ((m - 1 : Nat) : ℝ) + Real.logb 2 (muPair (subspaceVH ht U) T : ℝ) := by
        have h1 : Real.logb 2 (muPair (subspaceVH ht H) W : ℝ) ≤
            Real.logb 2 ((m : ℝ) * (muPair (subspaceVH ht U) T : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hmuH_pos)
            (by exact_mod_cast hmu_bd)
        have h2 : Real.logb 2 ((m : ℝ) * (muPair (subspaceVH ht U) T : ℝ)) =
            Real.logb 2 (m : ℝ) + Real.logb 2 (muPair (subspaceVH ht U) T : ℝ) :=
          Real.logb_mul (by positivity) (by positivity)
        have h3 := hr23_logb2_le_sub_one hm1
        linarith
      have hrpow_step :
          ((p ^ t : Nat) : ℝ) ^ Real.logb 2 (muPair (subspaceVH ht H) W : ℝ) ≤
          ((p ^ t : Nat) : ℝ) ^ (m - 1) *
            ((p ^ t : Nat) : ℝ) ^ Real.logb 2 (muPair (subspaceVH ht U) T : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hq_pos]
        exact Real.rpow_le_rpow_of_exponent_le hq_ge1 hlog_step
      have hpow_ratio :
          ((p ^ t : Nat) : ℝ) ^ (m - 1) /
            ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht H) =
          1 / ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht U) := by
        have hexp : Module.finrank (ZMod p) (subspaceVH ht U) + (m - 1) =
            Module.finrank (ZMod p) (subspaceVH ht H) := by simp only [m]; omega
        rw [← hexp, pow_add, div_eq_div_iff (by positivity) (by positivity)]
        ring
      have hsize_real :
          (Nat.card (H ⧸ U.addSubgroupOf H) : ℝ) * (Ψ'.leafSize : ℝ) ≤ (Φ.leafSize : ℝ) := by
        exact_mod_cast hΨsize
      calc ((Nat.card H : ℝ) *
            ((p ^ t : Nat) : ℝ) ^ Real.logb 2 (muPair (subspaceVH ht H) W : ℝ)) /
            ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht H)
          ≤ ((Nat.card H : ℝ) * (((p ^ t : Nat) : ℝ) ^ (m - 1) *
              ((p ^ t : Nat) : ℝ) ^ Real.logb 2 (muPair (subspaceVH ht U) T : ℝ))) /
            ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht H) := by
            gcongr
        _ = (Nat.card (H ⧸ U.addSubgroupOf H) : ℝ) *
              (((Nat.card U : ℝ) *
                ((p ^ t : Nat) : ℝ) ^ Real.logb 2 (muPair (subspaceVH ht U) T : ℝ)) /
                ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht U)) := by
            have : ((Nat.card H : ℝ) * (((p ^ t : Nat) : ℝ) ^ (m - 1) *
                ((p ^ t : Nat) : ℝ) ^ Real.logb 2 (muPair (subspaceVH ht U) T : ℝ))) /
                ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht H) =
              (Nat.card H : ℝ) *
                (((p ^ t : Nat) : ℝ) ^ (m - 1) /
                  ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht H)) *
                ((p ^ t : Nat) : ℝ) ^ Real.logb 2 (muPair (subspaceVH ht U) T : ℝ) := by ring
            rw [this, hpow_ratio, hlag, Nat.cast_mul]; ring
        _ ≤ (Nat.card (H ⧸ U.addSubgroupOf H) : ℝ) * (Ψ'.leafSize : ℝ) := by gcongr
        _ ≤ (Φ.leafSize : ℝ) := hsize_real

/-- Zero-sum additive subgroup of `Fin k → ZMod q`. -/
def zeroSumAddSubgroup (q k : Nat) : AddSubgroup (Fin k → ZMod q) where
  carrier := {x | ∑ j : Fin k, x j = 0}
  add_mem' {a b} ha hb := by
    show ∑ j : Fin k, (a j + b j) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by simp
  neg_mem' {a} ha := by
    show ∑ j : Fin k, (-a j) = 0
    rw [Finset.sum_neg_distrib, ha, neg_zero]

/-- Cardinality of `zeroSumAddSubgroup q k` is `q ^ (k - 1)` for `k ≥ 1`. -/
theorem natCard_zeroSumAddSubgroup (q k : Nat) [NeZero q] (hk : 1 ≤ k) :
    Nat.card (zeroSumAddSubgroup q k) = q ^ (k - 1) := by
  let last : Fin k := ⟨k - 1, by omega⟩
  let e : zeroSumAddSubgroup q k ≃ (Fin (k - 1) → ZMod q) :=
    { toFun := fun x i => x.1 ⟨i.1, by omega⟩
      invFun := fun y =>
        ⟨fun j => if h : j.1 < k - 1 then y ⟨j.1, h⟩ else -∑ i : Fin (k - 1), y i, by
          show ∑ j : Fin k, (if h : j.1 < k - 1 then y ⟨j.1, h⟩ else -∑ i : Fin (k - 1), y i) = 0
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
          have hlast : ¬ last.1 < k - 1 := by simp [last]
          simp only [hlast, ↓reduceDIte]
          have herase : ∑ j ∈ Finset.univ.erase last,
              (if h : j.1 < k - 1 then y ⟨j.1, h⟩ else -∑ i : Fin (k - 1), y i) =
              ∑ i : Fin (k - 1), y i := by
            refine Finset.sum_bij (fun j hj => ⟨j.1, by
              have hne : j ≠ last := (Finset.mem_erase.mp hj).1
              have : j.1 ≠ k - 1 := fun h => hne (Fin.ext h)
              omega⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin (k - 1) → Nat) h)
            · intro i _
              refine ⟨⟨i.1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
              intro heq
              have hval := congrArg (Fin.val : Fin k → Nat) heq
              simp only [last] at hval
              omega
            · intro j hj
              have hlt : j.1 < k - 1 := by
                have hne : j ≠ last := (Finset.mem_erase.mp hj).1
                have : j.1 ≠ k - 1 := fun h => hne (Fin.ext h)
                omega
              simp [hlt]
          rw [herase, neg_add_cancel]⟩
      left_inv := fun ⟨x, hx⟩ => Subtype.ext <| funext fun j => by
        by_cases hj : j.1 < k - 1
        · simp [hj]
        · simp only [hj, ↓reduceDIte]
          have hjeq : j = last := Fin.ext (by simp [last]; omega)
          subst hjeq
          have hsum := Finset.add_sum_erase Finset.univ x (Finset.mem_univ last)
          have hzero : ∑ l : Fin k, x l = 0 := hx
          rw [hzero] at hsum
          have herase : ∑ l ∈ Finset.univ.erase last, x l =
              ∑ i : Fin (k - 1), x ⟨i.1, by omega⟩ := by
            refine Finset.sum_bij (fun l hl => ⟨l.1, by
              have hne : l ≠ last := (Finset.mem_erase.mp hl).1
              have : l.1 ≠ k - 1 := fun h => hne (Fin.ext h)
              omega⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin (k - 1) → Nat) h)
            · intro i _
              refine ⟨⟨i.1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
              intro heq
              have hval := congrArg (Fin.val : Fin k → Nat) heq
              simp only [last] at hval
              omega
            · intro _ _; rfl
          rw [herase] at hsum
          exact (eq_neg_of_add_eq_zero_left hsum).symm
      right_inv := fun y => funext fun i => by simp [i.is_lt] }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- `subspaceVH ht (zeroSumAddSubgroup (p ^ t) k) = zeroSumSub p k`. -/
theorem subspaceVH_zeroSumAddSubgroup (p t k : Nat) [Fact (Nat.Prime p)] (ht : 1 ≤ t) :
    subspaceVH ht (zeroSumAddSubgroup (p ^ t) k) = zeroSumSub p k := by
  ext v
  simp only [mem_subspaceVH, zeroSumAddSubgroup, zeroSumSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, AddSubgroup.mem_mk, Set.mem_ofPred_eq]
  change (∑ j : Fin k, embedFp1 p t ht (v j) = 0) ↔ (∑ j : Fin k, v j = 0)
  rw [← map_sum]
  exact ⟨fun h => embedFp1_injective p t ht (h.trans (map_zero _).symm),
    fun h => by rw [h, map_zero]⟩

/-- **He–Rossman (arXiv:2211.15520 Section 7) Theorem 4 (`hr23_theorem4_cq_ac_lb`):**
For every prime power `q = p ^ t` (`t ≥ 1`), every `k ≥ 1`, and every faithful permutation
representation `ψ : Multiplicative (ZMod (p ^ t)) →* Equiv.Perm (Fin n)` with
`cycAct ψ (embedFp1 p t ht 1) 0 ≠ 0`, every `C_q^{k-1}`-invariant `ACFormula` computing
`Word_{C_q, k}` on `ψ(C_q)^k` satisfies:
1. If `Φ.depth ≤ d` (`d ≥ 1`), then `q ^ (d * (k^{1/d} - 1)) ≤ Φ.leafSize`;
2. At any depth, `q ^ (log_2 k) ≤ Φ.leafSize`. -/
theorem hr23_theorem4_cq_ac_lb {p t n k : Nat} [Fact (Nat.Prime p)] (ht : 1 ≤ t) [NeZero n]
    (ψ : Multiplicative (ZMod (p ^ t)) →* Equiv.Perm (Fin n))
    (hmove : cycAct ψ (embedFp1 p t ht 1) 0 ≠ 0) (hk : 1 ≤ k)
    (Φ : ACFormula (k * n * n)) (hinv : Φ.IsInvariant (shiftedDiagGroup ψ.range k))
    (hcomp : ∀ x : Fin k → ZMod (p ^ t),
      Φ.evalAC (wordInput (fun j => cycAct ψ (x j))) = wordFn (fun j => cycAct ψ (x j))) :
    (∀ d : Nat, 1 ≤ d → Φ.depth ≤ d →
      ((p ^ t : Nat) : ℝ) ^ ((d : ℝ) * ((k : ℝ) ^ (1 / (d : ℝ)) - 1)) ≤ (Φ.leafSize : ℝ)) ∧
    (((p ^ t : Nat) : ℝ) ^ Real.logb 2 (k : ℝ) ≤ (Φ.leafSize : ℝ)) := by
  have : NeZero (p ^ t) := ⟨pow_ne_zero t (Fact.out : Nat.Prime p).ne_zero⟩
  have hbr := collapseOrbit_bridge acGateEval acGateEval_perm ψ Φ hinv
  let Φ' : ACFormula (k * n * n) := Φ.substLit (collapseOrbitLit ψ k)
  have hleaf_le : (Φ'.leafSize : ℝ) ≤ (Φ.leafSize : ℝ) := by exact_mod_cast hbr.1
  have hdep_le : Φ'.depth ≤ Φ.depth := hbr.2.1
  have heval' : ∀ x : Fin k → ZMod (p ^ t),
      Φ'.evalAC (wordInput (fun j => cycAct ψ (x j))) = wordFn (fun j => cycAct ψ (x j)) :=
    fun x => (hbr.2.2.1 x).trans (hcomp x)
  let H := zeroSumAddSubgroup (p ^ t) k
  have hVH : subspaceVH ht H = zeroSumSub p k := subspaceVH_zeroSumAddSubgroup p t k ht
  have hVW : subspaceVH ht H < ⊤ := by
    rw [hVH]
    refine lt_top_iff_ne_top.mpr fun htop => ?_
    have hfr := congrArg (fun M : Submodule (ZMod p) (Fin k → ZMod p) =>
      Module.finrank (ZMod p) M) htop
    rw [finrank_zeroSumSub p k hk, finrank_top, Module.finrank_pi] at hfr
    simp at hfr; omega
  have hWdim : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Fin k → ZMod p)) =
      Module.finrank (ZMod p) (subspaceVH ht H) + 1 := by
    rw [hVH, finrank_zeroSumSub p k hk, finrank_top, Module.finrank_pi]
    simp; omega
  have hmu_eq : muPair (subspaceVH ht H) ⊤ = k := by
    rw [hVH]; exact muPair_zeroSumSub_top p k hk
  have hcard_eq : (Nat.card H : ℝ) =
      ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht H) := by
    rw [natCard_zeroSumAddSubgroup (p ^ t) k hk, hVH, finrank_zeroSumSub p k hk]
    push_cast; rfl
  have hden_ne : ((p ^ t : Nat) : ℝ) ^ Module.finrank (ZMod p) (subspaceVH ht H) ≠ 0 := by
    have hq_pos : (0 : ℝ) < ((p ^ t : Nat) : ℝ) := by
      exact_mod_cast pow_pos (Fact.out : Nat.Prime p).pos t
    exact ne_of_gt (pow_pos hq_pos _)
  have hnc : ∃ w₁ w₂ : Fin k → ZMod p, w₁ ∈ (⊤ : Submodule (ZMod p) (Fin k → ZMod p)) ∧
      w₂ ∈ (⊤ : Submodule (ZMod p) (Fin k → ZMod p)) ∧
      Φ'.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht w₁ j))) ≠
      Φ'.evalAC (wordInput (fun j => cycAct ψ (embedFp p t k ht w₂ j))) := by
    let j0 : Fin k := ⟨0, by omega⟩
    refine ⟨0, Pi.single j0 1, trivial, trivial, ?_⟩
    rw [heval', heval']
    simp only [wordFn, wordFnEntry, wordPermProd_cycAct]
    have hsum0 : ∑ j : Fin k, embedFp p t k ht 0 j = 0 := by simp
    have hsum1 : ∑ j : Fin k, embedFp p t k ht (Pi.single j0 1) j = embedFp1 p t ht 1 := by
      rw [Finset.sum_eq_single j0]
      · simp [embedFp]
      · intro j _ hne; simp [embedFp, Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ j0) h
    rw [hsum0, hsum1, cycAct_zero]
    simp only [Equiv.Perm.coe_one, id_eq, decide_true, ne_eq]
    intro h
    exact hmove (decide_eq_true_eq.mp h.symm).symm
  have hinvH : ∀ h ∈ H, leftOnlyPerm ψ k h • Φ' = Φ' := fun h hh => hbr.2.2.2 h hh
  refine ⟨fun d hd hdep => ?_, ?_⟩
  · have h36 := hr23_theorem36_depth_lb ht ψ d hd H ⊤ hVW hWdim Φ'
      (le_trans hdep_le hdep) hinvH hnc
    rw [hmu_eq, hcard_eq, mul_div_cancel_left₀ _ hden_ne] at h36
    exact le_trans h36 hleaf_le
  · have h36 := hr23_theorem36_unbounded_lb ht ψ Φ'.depth H ⊤ hVW hWdim Φ' le_rfl hinvH hnc
    rw [hmu_eq, hcard_eq, mul_div_cancel_left₀ _ hden_ne] at h36
    exact le_trans h36 hleaf_le

end PrimePowerCq

/-! ## Section 5: Unified `Theorem 3`, Repaired `Theorem 2`, `S_4` Simple Ceiling, & `Corollary 5` -/

section UnifiedMainTheorems

/-- Every finite abelian simple group `G ≤ Equiv.Perm (Fin n)` with an element moving `0` has
prime order `p = Nat.card G` and admits a faithful embedding `ψ : Multiplicative (ZMod p) →*
Equiv.Perm (Fin n)` with `ψ.range = G` and `cycAct ψ 1 0 ≠ 0`. -/
theorem abelian_simple_cyclic_prime {n : Nat} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n))) [IsSimpleGroup G] (hab : ¬ NonAbelian G)
    (hmove : ∃ g : G, g.1 0 ≠ 0) :
    ∃ (p : Nat) (_ : Fact (Nat.Prime p)) (ψ : Multiplicative (ZMod p) →* Equiv.Perm (Fin n)),
      Nat.card G = p ∧ Function.Injective ψ ∧ ψ.range = G ∧ cycAct ψ 1 0 ≠ 0 := by
  have hcomm : ∀ a b : G, a * b = b * a := fun a b => by
    by_contra hne
    exact hab ⟨a, b, hne⟩
  have hnorm_all : ∀ H : Subgroup G, H.Normal := fun H =>
    { conj_mem := fun h hh g => by rw [hcomm g h, mul_assoc, mul_inv_cancel, mul_one]; exact hh }
  obtain ⟨g, hg_move⟩ := hmove
  have hg_ne1 : g ≠ 1 := fun h1 => hg_move (by rw [h1]; rfl)
  have hzpow_top : Subgroup.zpowers g = ⊤ := by
    have hnorm := hnorm_all (Subgroup.zpowers g)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.zpowers g) hnorm with hb | ht
    · exfalso
      have : g ∈ (⊥ : Subgroup G) := hb ▸ Subgroup.mem_zpowers g
      exact hg_ne1 (Subgroup.mem_bot.mp this)
    · exact ht
  let p : Nat := orderOf g
  have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
  have hp_pos : 0 < p := orderOf_pos_iff.mpr hfin
  have hp_ne1 : p ≠ 1 := fun h1 => hg_ne1 (orderOf_eq_one_iff.mp h1)
  have hp_prime : Nat.Prime p := by
    rw [Nat.prime_def_lt']
    refine ⟨by omega, fun m hm2 hmlt hdvd => ?_⟩
    let K := Subgroup.zpowers (g ^ m)
    have hnormK := hnorm_all K
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K hnormK with hb | ht
    · have hgm1 : g ^ m = 1 := Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_zpowers (g ^ m))
      have hdvd2 : p ∣ m := orderOf_dvd_of_pow_eq_one hgm1
      have hle : p ≤ m := Nat.le_of_dvd (by omega) hdvd2
      omega
    · have hmem : g ∈ K := ht ▸ Subgroup.mem_top g
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨r, hr⟩
      -- Write `p = m * q`; then `(g ^ m) ^ q = 1`, so `g ^ q = ((g ^ m) ^ r) ^ q = 1`.
      rcases hdvd with ⟨q, hq⟩
      have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hq; omega
      have hq_lt : q < p := by nlinarith
      have hgq1 : g ^ q = 1 := by
        calc g ^ q = ((g ^ m) ^ r) ^ q := by rw [hr]
          _ = (g ^ m) ^ (r * (q : Int)) := by rw [← zpow_natCast, ← zpow_mul]
          _ = ((g ^ m) ^ q) ^ r := by rw [mul_comm, zpow_mul, zpow_natCast]
          _ = (g ^ p) ^ r := by rw [← pow_mul, ← hq]
          _ = 1 ^ r := by rw [pow_orderOf_eq_one]
          _ = 1 := one_zpow r
      have hdvd2 : p ∣ q := orderOf_dvd_of_pow_eq_one hgq1
      have hle : p ≤ q := Nat.le_of_dvd hq_pos hdvd2
      omega
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  let φ : Multiplicative (ZMod p) →* G :=
    { toFun := fun z => g ^ (Multiplicative.toAdd z).val
      map_one' := by simp
      map_mul' := fun a b => by
        change g ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
          g ^ (Multiplicative.toAdd a).val * g ^ (Multiplicative.toAdd b).val
        rw [← pow_add, ZMod.val_add]
        have hdiv : ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) =
            p * (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) / p) +
            ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % p :=
          (Nat.div_add_mod _ _).symm
        conv_rhs => rw [hdiv, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul] }
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    apply Multiplicative.toAdd.injective
    apply ZMod.val_injective p
    let va := (Multiplicative.toAdd a).val
    let vb := (Multiplicative.toAdd b).val
    have hva : va < p := (Multiplicative.toAdd a).val_lt
    have hvb : vb < p := (Multiplicative.toAdd b).val_lt
    have heq : g ^ va = g ^ vb := hab
    by_cases hle : va ≤ vb
    · have hsub : g ^ (vb - va) = 1 := by
        have h1 : g ^ va * g ^ (vb - va) = g ^ va * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one, heq]
        exact mul_left_cancel h1
      have hdvd : p ∣ vb - va := orderOf_dvd_of_pow_eq_one hsub
      rcases hdvd with ⟨r, hr⟩
      have hr0 : r = 0 := by
        rcases r with _ | r
        · rfl
        · exfalso; have : p * (r + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos r); omega
      rw [hr0, mul_zero] at hr
      change va = vb; omega
    · have hsub : g ^ (va - vb) = 1 := by
        have h1 : g ^ vb * g ^ (va - vb) = g ^ vb * 1 := by
          rw [← pow_add, Nat.add_sub_of_le (by omega), mul_one, ← heq]
        exact mul_left_cancel h1
      have hdvd : p ∣ va - vb := orderOf_dvd_of_pow_eq_one hsub
      rcases hdvd with ⟨r, hr⟩
      have hr0 : r = 0 := by
        rcases r with _ | r
        · rfl
        · exfalso; have : p * (r + 1) ≥ p := Nat.le_mul_of_pos_right p (Nat.succ_pos r); omega
      rw [hr0, mul_zero] at hr
      change va = vb; omega
  have hφ_surj : Function.Surjective φ := by
    intro x
    have hx : x ∈ Subgroup.zpowers g := hzpow_top ▸ Subgroup.mem_top x
    rcases Subgroup.mem_zpowers_iff.mp hx with ⟨r, rfl⟩
    let z : ZMod p := (r : ZMod p)
    refine ⟨Multiplicative.ofAdd z, ?_⟩
    show g ^ z.val = g ^ r
    have hdvd : (p : Int) ∣ (r - (z.val : Int)) := by
      have h0 : ((r - (z.val : Int) : Int) : ZMod p) = 0 := by
        rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]; simp [z]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    rcases hdvd with ⟨q, hq⟩
    have hr_eq : r = (z.val : Int) + (p : Int) * q := by omega
    rw [hr_eq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, pow_orderOf_eq_one,
      one_zpow, mul_one]
  let ψ : Multiplicative (ZMod p) →* Equiv.Perm (Fin n) := G.subtype.comp φ
  have hcard : Nat.card G = p := by
    rw [← Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)]
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hψ_inj : Function.Injective ψ := Subtype.val_injective.comp hφ_inj
  have hψ_rng : ψ.range = G := by
    ext x
    simp only [ψ, MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.coe_subtype]
    constructor
    · rintro ⟨z, rfl⟩; exact (φ z).2
    · intro hx
      obtain ⟨z, hz⟩ := hφ_surj ⟨x, hx⟩
      exact ⟨z, congrArg Subtype.val hz⟩
  have hψ_move : cycAct ψ 1 0 ≠ 0 := by
    show (g ^ (1 : ZMod p).val).1 0 ≠ 0
    rw [ZMod.val_one, pow_one]
    exact hg_move
  exact ⟨p, ⟨hp_prime⟩, ψ, hcard, hψ_inj, hψ_rng, hψ_move⟩

/-- **He–Rossman (2023) Unified Theorem 3 (`hr23_theorem3_simple_group_tc_lb`):**
For ANY finite simple subgroup `G ≤ Equiv.Perm (Fin n)` (abelian OR nonabelian!) with
`∃ g : G, g.1 0 ≠ 0`, parameter `c ≥ 2` satisfying `∀ A < ⊤, c ≤ A.index` and (when `G` is
nonabelian) `c ^ 2 ≤ Nat.card G`, and every `k ≥ 1`, every `G^{k-1}`-invariant `TCFormula`
computing `Word_{G, k}` on `G^k` obeys:
1. If `Φ.depth ≤ d` (`d ≥ 1`), then `c ^ (d * (k^{1/d} - 1)) ≤ Φ.leafSize`;
2. At any depth, `c ^ (log_2 k) ≤ Φ.leafSize`. -/
theorem hr23_theorem3_simple_group_tc_lb {n k c : Nat} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n))) [IsSimpleGroup G]
    (hmove : ∃ g : G, g.1 0 ≠ 0) (hk : 1 ≤ k) (hc : 2 ≤ c)
    (hc_idx : ∀ A : Subgroup G, A < ⊤ → c ≤ A.index)
    (hc_na : NonAbelian G → c ^ 2 ≤ Nat.card G)
    (Φ : TCFormula (k * n * n)) (hinv : Φ.IsInvariant (shiftedDiagGroup G k))
    (hcomp : ∀ M : Fin k → G, Φ.evalTC (wordInput (fun j => (M j).1)) = wordFn (fun j => (M j).1)) :
    (∀ d : Nat, 1 ≤ d → Φ.depth ≤ d →
      (c : ℝ) ^ ((d : ℝ) * ((k : ℝ) ^ (1 / (d : ℝ)) - 1)) ≤ (Φ.leafSize : ℝ)) ∧
    ((c : ℝ) ^ Real.logb 2 (k : ℝ) ≤ (Φ.leafSize : ℝ)) := by
  by_cases hna : NonAbelian G
  · exact hr23_theorem23_nonabelian_simple_tc_lb G hna hmove hk hc (hc_na hna) hc_idx Φ hinv hcomp
  · obtain ⟨p, hpFact, ψ, hcard, hψ_inj, hψ_rng, hψ_move⟩ :=
      abelian_simple_cyclic_prime G hna hmove
    have := hpFact
    have hc_le_p : c ≤ p := by
      have hbot_lt : (⊥ : Subgroup G) < ⊤ := bot_lt_top
      have hidx := hc_idx ⊥ hbot_lt
      rw [Subgroup.index_bot, hcard] at hidx
      exact hidx
    have hinv' : Φ.IsInvariant (shiftedDiagGroup ψ.range k) := by rw [hψ_rng]; exact hinv
    have hcomp' : ∀ x : Fin k → ZMod p,
        Φ.evalTC (wordInput (fun j => cycAct ψ (x j))) = wordFn (fun j => cycAct ψ (x j)) := by
      intro x
      let M : Fin k → G := fun j => ⟨cycAct ψ (x j), hψ_rng ▸ ⟨Multiplicative.ofAdd (x j), rfl⟩⟩
      exact hcomp M
    have hcp := hr23_theorem29_cp_tc_lb ψ hψ_inj hψ_move hk Φ hinv' hcomp'
    have hc_le_p_real : (c : ℝ) ≤ (p : ℝ) := by exact_mod_cast hc_le_p
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := by positivity
    refine ⟨fun d hd hdep => ?_, ?_⟩
    · have hexp_nn : 0 ≤ (d : ℝ) * ((k : ℝ) ^ (1 / (d : ℝ)) - 1) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hr1 : (1 : ℝ) ≤ (k : ℝ) ^ (1 / (d : ℝ)) := Real.one_le_rpow hk1 (by positivity)
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
        nlinarith
      exact le_trans (Real.rpow_le_rpow hc_nn hc_le_p_real hexp_nn) (hcp.1 d hd hdep)
    · have hexp_nn : 0 ≤ Real.logb 2 (k : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hk)
      exact le_trans (Real.rpow_le_rpow hc_nn hc_le_p_real hexp_nn) hcp.2

/-- Explicit cyclic shift embedding `Multiplicative (ZMod m) →* Equiv.Perm (Fin n)` for `1 ≤ m ≤ n`,
rotating `{0, ..., m - 1}` modulo `m` and fixing `{m, ..., n - 1}`. -/
def cyclicShiftEmb {m n : Nat} [NeZero m] (hmn : m ≤ n) :
    Multiplicative (ZMod m) →* Equiv.Perm (Fin n) where
  toFun z :=
    let v := (Multiplicative.toAdd z).val
    let w := (-Multiplicative.toAdd z).val
    { toFun := fun i =>
        if h : i.1 < m then ⟨(i.1 + v) % m, lt_of_lt_of_le (Nat.mod_lt _ (NeZero.pos m)) hmn⟩
        else i
      invFun := fun i =>
        if h : i.1 < m then ⟨(i.1 + w) % m, lt_of_lt_of_le (Nat.mod_lt _ (NeZero.pos m)) hmn⟩
        else i
      left_inv := fun i => by
        by_cases hi : i.1 < m
        · have hlt : (i.1 + v) % m < m := Nat.mod_lt _ (NeZero.pos m)
          simp only [hi, hlt, ↓reduceDIte]
          apply Fin.ext
          have hadd : ((i.1 + v) % m + w) % m = (i.1 + (v + w)) % m := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          have hvw : (v + w) % m = 0 := by
            have h0 : ((v + w : Nat) : ZMod m) = 0 := by
              rw [Nat.cast_add]; simp [v, w]
            have h1 := congrArg ZMod.val h0
            rw [ZMod.val_natCast, ZMod.val_zero] at h1
            exact h1
          show ((i.1 + v) % m + w) % m = i.1
          rw [hadd, Nat.add_mod, hvw, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hi]
        · simp [hi]
      right_inv := fun i => by
        by_cases hi : i.1 < m
        · have hlt : (i.1 + w) % m < m := Nat.mod_lt _ (NeZero.pos m)
          simp only [hi, hlt, ↓reduceDIte]
          apply Fin.ext
          have hadd : ((i.1 + w) % m + v) % m = (i.1 + (w + v)) % m := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          have hwv : (w + v) % m = 0 := by
            have h0 : ((w + v : Nat) : ZMod m) = 0 := by
              rw [Nat.cast_add]; simp [v, w]
            have h1 := congrArg ZMod.val h0
            rw [ZMod.val_natCast, ZMod.val_zero] at h1
            exact h1
          show ((i.1 + w) % m + v) % m = i.1
          rw [hadd, Nat.add_mod, hwv, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hi]
        · simp [hi] }
  map_one' := by
    refine Equiv.ext fun i => ?_
    by_cases hi : i.1 < m
    · simp only [Equiv.coe_fn_mk, hi, ↓reduceDIte, toAdd_one, ZMod.val_zero, Nat.add_zero,
        Nat.mod_eq_of_lt hi]; rfl
    · simp [hi]
  map_mul' a b := by
    refine Equiv.ext fun i => ?_
    by_cases hi : i.1 < m
    · have hlt : (i.1 + (Multiplicative.toAdd b).val) % m < m := Nat.mod_lt _ (NeZero.pos m)
      simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk, hi, hlt, ↓reduceDIte, toAdd_mul]
      apply Fin.ext
      have h1 : ((i.1 + (Multiplicative.toAdd b).val) % m + (Multiplicative.toAdd a).val) % m =
          (i.1 + ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val)) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
          Nat.add_comm (Multiplicative.toAdd b).val]
      show (i.1 + (Multiplicative.toAdd a + Multiplicative.toAdd b).val) % m =
        ((i.1 + (Multiplicative.toAdd b).val) % m + (Multiplicative.toAdd a).val) % m
      rw [h1, ZMod.val_add, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    · simp [hi]

/-- `cyclicShiftEmb` is injective and maps `0` to `⟨z.val, _⟩`. -/
theorem cyclicShiftEmb_apply_zero {m n : Nat} [NeZero m] [NeZero n] (hmn : m ≤ n) (z : ZMod m) :
    (cycAct (cyclicShiftEmb hmn) z 0).1 = z.val := by
  have hm0 : 0 < m := NeZero.pos m
  simp only [cycAct, cyclicShiftEmb, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk,
    Fin.val_zero, hm0, ↓reduceDIte, toAdd_ofAdd, Nat.zero_add, Nat.mod_eq_of_lt z.val_lt]

/-- `cyclicShiftEmb hmn` is injective whenever `m ≤ n`. -/
theorem cyclicShiftEmb_injective {m n : Nat} [NeZero m] [NeZero n] (hmn : m ≤ n) :
    Function.Injective (cyclicShiftEmb hmn) := by
  intro a b hab
  apply Multiplicative.toAdd.injective
  apply ZMod.val_injective m
  have h0 := congrArg (fun π : Equiv.Perm (Fin n) => (π 0).1) hab
  have ha := cyclicShiftEmb_apply_zero hmn (Multiplicative.toAdd a)
  have hb := cyclicShiftEmb_apply_zero hmn (Multiplicative.toAdd b)
  change (cycAct (cyclicShiftEmb hmn) (Multiplicative.toAdd a) 0).1 =
    (cycAct (cyclicShiftEmb hmn) (Multiplicative.toAdd b) 0).1 at h0
  rw [ha, hb] at h0
  exact h0

/-- **Repaired He–Rossman (2023) Theorem 2 (`hr23_theorem2_sn_tc_lb`):**
For ALL `n ∈ {2, 3} ∪ {n ≥ 5}` and `k ≥ 1`, every `S_n^{k-1}`-invariant `TCFormula` computing
`Word_{S_n, k}` on `S_n^k` obeys:
1. If `Φ.depth ≤ d` (`d ≥ 1`), then `n ^ (d * (k^{1/d} - 1)) ≤ Φ.leafSize`;
2. At any depth, `n ^ (log_2 k) ≤ Φ.leafSize`.
Proved CFSG-free via `C_2` (`n = 2`), `C_3` (`n = 3`), and `A_n` (`n ≥ 5`). -/
theorem hr23_theorem2_sn_tc_lb {n k : Nat} (hn : n = 2 ∨ n = 3 ∨ 5 ≤ n) (hk : 1 ≤ k) :
    haveI : NeZero n := ⟨by omega⟩
    ∀ (Φ : TCFormula (k * n * n)),
      Φ.IsInvariant (shiftedDiagGroup (⊤ : Subgroup (Equiv.Perm (Fin n))) k) →
      (∀ M : Fin k → Equiv.Perm (Fin n), Φ.evalTC (wordInput M) = wordFn M) →
      (∀ d : Nat, 1 ≤ d → Φ.depth ≤ d →
        (n : ℝ) ^ ((d : ℝ) * ((k : ℝ) ^ (1 / (d : ℝ)) - 1)) ≤ (Φ.leafSize : ℝ)) ∧
      ((n : ℝ) ^ Real.logb 2 (k : ℝ) ≤ (Φ.leafSize : ℝ)) := by
  have : NeZero n := ⟨by omega⟩
  intro Φ hinv hcomp
  rcases hn with rfl | rfl | hn5
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let ψ := cyclicShiftEmb (m := 2) (n := 2) le_rfl
    have hmove : cycAct ψ 1 0 ≠ 0 := fun h => by
      have h1 := congrArg Fin.val h
      rw [cyclicShiftEmb_apply_zero le_rfl (1 : ZMod 2)] at h1
      simp at h1
    exact hr23_theorem29_cp_tc_lb ψ (cyclicShiftEmb_injective le_rfl) hmove hk Φ
      (fun π hπ => hinv π (shiftedDiagGroup_mono le_top k hπ))
      (fun x => hcomp (fun j => cycAct ψ (x j)))
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let ψ := cyclicShiftEmb (m := 3) (n := 3) le_rfl
    have hmove : cycAct ψ 1 0 ≠ 0 := fun h => by
      have h1 := congrArg Fin.val h
      rw [cyclicShiftEmb_apply_zero le_rfl (1 : ZMod 3)] at h1
      simp at h1
    exact hr23_theorem29_cp_tc_lb ψ (cyclicShiftEmb_injective le_rfl) hmove hk Φ
      (fun π hπ => hinv π (shiftedDiagGroup_mono le_top k hπ))
      (fun x => hcomp (fun j => cycAct ψ (x j)))
  · exact hr23_sn_ge5_tc_lb hn5 hk Φ hinv hcomp

/-- **Explicit `n = 1` Counterexample to Unqualified `Theorem 2` (`hr23_theorem2_n1_counterexample`):**
For every `k ≥ 1` and `d ≥ 1`, the constant formula `Φ := SymFormula.const true : TCFormula (k*1*1)`
is `S_1^{k-1}`-invariant, has `depth = 0 ≤ d`, computes `Word_{S_1, k}` identically on `S_1^k`, and
has `leafSize = 0 < 1 = 1^{d(k^{1/d} - 1)} = 1^{log_2 k}`. -/
theorem hr23_theorem2_n1_counterexample (k d : Nat) :
    let Φ : TCFormula (k * 1 * 1) := SymFormula.const true
    Φ.IsInvariant (shiftedDiagGroup (⊤ : Subgroup (Equiv.Perm (Fin 1))) k) ∧
    Φ.depth ≤ d ∧
    (∀ M : Fin k → Equiv.Perm (Fin 1), Φ.evalTC (wordInput M) = wordFn M) ∧
    (Φ.leafSize : ℝ) < (1 : ℝ) ^ ((d : ℝ) * ((k : ℝ) ^ (1 / (d : ℝ)) - 1)) ∧
    (Φ.leafSize : ℝ) < (1 : ℝ) ^ Real.logb 2 (k : ℝ) := by
  intro Φ
  refine ⟨fun π _ => SymFormula.smul_const π true, by simp [Φ], fun M => ?_, ?_, ?_⟩
  · have h0 : wordPermProd M (0 : Fin 1) = 0 := Subsingleton.elim _ _
    simp [Φ, SymFormula.evalTC_const, wordFn, wordFnEntry, h0]
  · simp [Φ]
  · simp [Φ]

/-- **Repaired `n = 4` Bounds (`hr23_theorem2_n4_tc_and_ac_lb`):**
For `S_4` and all `k ≥ 1`:
1. Every `S_4^{k-1}`-invariant `TCFormula` computing `Word_{S_4, k}` has leaf size
   `≥ 3^{d(k^{1/d} - 1)}` (at depth `≤ d`, `d ≥ 1`) and `≥ 3^{log_2 k}` (via `C_3 ≤ S_4`);
2. Every `S_4^{k-1}`-invariant `ACFormula` computing `Word_{S_4, k}` has leaf size
   `≥ 4^{d(k^{1/d} - 1)}` (at depth `≤ d`, `d ≥ 1`) and `≥ 4^{log_2 k}` (via `C_4 ≤ S_4` and
   `Theorem 4`). -/
theorem hr23_theorem2_n4_tc_and_ac_lb {k : Nat} (hk : 1 ≤ k) :
    (∀ (Φ : TCFormula (k * 4 * 4)),
      Φ.IsInvariant (shiftedDiagGroup (⊤ : Subgroup (Equiv.Perm (Fin 4))) k) →
      (∀ M : Fin k → Equiv.Perm (Fin 4), Φ.evalTC (wordInput M) = wordFn M) →
      (∀ d : Nat, 1 ≤ d → Φ.depth ≤ d →
        (3 : ℝ) ^ ((d : ℝ) * ((k : ℝ) ^ (1 / (d : ℝ)) - 1)) ≤ (Φ.leafSize : ℝ)) ∧
      ((3 : ℝ) ^ Real.logb 2 (k : ℝ) ≤ (Φ.leafSize : ℝ))) ∧
    (∀ (Φ : ACFormula (k * 4 * 4)),
      Φ.IsInvariant (shiftedDiagGroup (⊤ : Subgroup (Equiv.Perm (Fin 4))) k) →
      (∀ M : Fin k → Equiv.Perm (Fin 4), Φ.evalAC (wordInput M) = wordFn M) →
      (∀ d : Nat, 1 ≤ d → Φ.depth ≤ d →
        (4 : ℝ) ^ ((d : ℝ) * ((k : ℝ) ^ (1 / (d : ℝ)) - 1)) ≤ (Φ.leafSize : ℝ)) ∧
      ((4 : ℝ) ^ Real.logb 2 (k : ℝ) ≤ (Φ.leafSize : ℝ))) := by
  constructor
  · intro Φ hinv hcomp
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let ψ := cyclicShiftEmb (m := 3) (n := 4) (by decide)
    have hmove : cycAct ψ 1 0 ≠ 0 := fun h => by
      have h1 := congrArg Fin.val h
      rw [cyclicShiftEmb_apply_zero (by decide : 3 ≤ 4) (1 : ZMod 3)] at h1
      simp at h1
    exact hr23_theorem29_cp_tc_lb ψ (cyclicShiftEmb_injective (by decide)) hmove hk Φ
      (fun π hπ => hinv π (shiftedDiagGroup_mono le_top k hπ))
      (fun x => hcomp (fun j => cycAct ψ (x j)))
  · intro Φ hinv hcomp
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let ψ := cyclicShiftEmb (m := 4) (n := 4) le_rfl
    have hmove : cycAct ψ (embedFp1 2 2 (by omega) 1) 0 ≠ 0 := fun h => by
      have h1 := congrArg Fin.val h
      rw [cyclicShiftEmb_apply_zero le_rfl] at h1
      have hv : (embedFp1 2 2 (by omega) 1).val = 2 := by
        change ((2 ^ (2 - 1) * (1 : ZMod 2).val : Nat) : ZMod (2 ^ 2)).val = 2
        rw [ZMod.val_one, ZMod.val_natCast]; norm_num
      rw [hv] at h1; simp at h1
    have h4 := hr23_theorem4_cq_ac_lb (p := 2) (t := 2) (by omega) ψ hmove hk Φ
      (fun π hπ => hinv π (shiftedDiagGroup_mono le_top k hπ))
      (fun x => hcomp (fun j => cycAct ψ (x j)))
    have h4eq : ((2 ^ 2 : Nat) : ℝ) = (4 : ℝ) := by norm_num
    simpa only [h4eq] using h4

/-- **Why `Theorem 3` Cannot Reach Base `4` for `TC_d` on `S_4` (`hr23_s4_simple_subgroup_card_le_three`):**
Every simple subgroup `H ≤ S_4` has order `Nat.card H ≤ 3` (only `C_2` and `C_3` occur, since
`A_4` contains the normal Klein four-group `V_4`). -/
theorem hr23_s4_simple_subgroup_card_le_three (H : Subgroup (Equiv.Perm (Fin 4)))
    [IsSimpleGroup H] : Nat.card H ≤ 3 := by
  by_contra hgt
  have hge4 : 4 ≤ Nat.card H := by omega
  -- Step 1: `H ≤ A_4`, because `sign : H →* ℤˣ` has normal kernel and `|ℤˣ| = 2 < 4`.
  have hH_le_A4 : H ≤ alternatingGroup (Fin 4) := by
    let sgnH : H →* ℤˣ := Equiv.Perm.sign.comp H.subtype
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal sgnH.ker inferInstance with hb | ht
    · exfalso
      have hinj : Function.Injective sgnH := (MonoidHom.ker_eq_bot_iff sgnH).mp hb
      have hle2 : Nat.card H ≤ Nat.card ℤˣ := Nat.card_le_card_of_injective sgnH hinj
      have hcard_units : Nat.card ℤˣ ≤ 2 := by
        let surj : Bool → ℤˣ := fun b => if b then 1 else -1
        have hsurj : Function.Surjective surj := fun u => by
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact ⟨true, rfl⟩
          · exact ⟨false, rfl⟩
        calc Nat.card ℤˣ ≤ Nat.card Bool := Nat.card_le_card_of_surjective surj hsurj
          _ = 2 := by simp
      omega
    · intro g hg
      have hmem : (⟨g, hg⟩ : H) ∈ sgnH.ker := ht ▸ Subgroup.mem_top (⟨g, hg⟩ : H)
      exact Equiv.Perm.mem_alternatingGroup.mpr hmem
  -- Step 2: Explicit Klein four-group `V4 = {1} ∪ {fixed-point-free involutions in S_4}`.
  let v1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let v2 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let v3 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  have hv1_fpf : ∀ x : Fin 4, v1 (v1 x) = x ∧ v1 x ≠ x := fun x => by fin_cases x <;> decide
  have hv2_fpf : ∀ x : Fin 4, v2 (v2 x) = x ∧ v2 x ≠ x := fun x => by fin_cases x <;> decide
  have hv3_fpf : ∀ x : Fin 4, v3 (v3 x) = x ∧ v3 x ≠ x := fun x => by fin_cases x <;> decide
  have hv1_even : v1 ∈ alternatingGroup (Fin 4) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]; decide
  have hv2_even : v2 ∈ alternatingGroup (Fin 4) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]; decide
  have hv3_even : v3 ∈ alternatingGroup (Fin 4) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]; decide
  have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  have hv1_vals : v1 0 = 1 ∧ v1 1 = 0 ∧ v1 2 = 3 ∧ v1 3 = 2 := by decide
  have hv2_vals : v2 0 = 2 ∧ v2 1 = 3 ∧ v2 2 = 0 ∧ v2 3 = 1 := by decide
  have hv3_vals : v3 0 = 3 ∧ v3 1 = 2 ∧ v3 2 = 1 ∧ v3 3 = 0 := by decide
  have hfpf_class : ∀ g : Equiv.Perm (Fin 4),
      (∀ x : Fin 4, g (g x) = x ∧ g x ≠ x) → g = v1 ∨ g = v2 ∨ g = v3 := by
    intro g hg
    have h0ne : g 0 ≠ 0 := (hg 0).2
    have h1ne : g 1 ≠ 1 := (hg 1).2
    have h2ne : g 2 ≠ 2 := (hg 2).2
    have h3ne : g 3 ≠ 3 := (hg 3).2
    rcases hfin4 (g 0) with h0 | h0 | h0 | h0
    · exact absurd h0 h0ne
    · left
      have hg1 : g 1 = 0 := by rw [← h0]; exact (hg 0).1
      have hg2 : g 2 = 3 := by
        rcases hfin4 (g 2) with h2 | h2 | h2 | h2
        · exact absurd (g.injective (h2.trans hg1.symm)) (by decide)
        · exact absurd (g.injective (h2.trans h0.symm)) (by decide)
        · exact absurd h2 h2ne
        · exact h2
      have hg3 : g 3 = 2 := by rw [← hg2]; exact (hg 2).1
      exact Equiv.ext fun x => by
        rcases hfin4 x with rfl | rfl | rfl | rfl <;> simp [h0, hg1, hg2, hg3, hv1_vals]
    · right; left
      have hg2 : g 2 = 0 := by rw [← h0]; exact (hg 0).1
      have hg1 : g 1 = 3 := by
        rcases hfin4 (g 1) with h1 | h1 | h1 | h1
        · exact absurd (g.injective (h1.trans hg2.symm)) (by decide)
        · exact absurd h1 h1ne
        · exact absurd (g.injective (h1.trans h0.symm)) (by decide)
        · exact h1
      have hg3 : g 3 = 1 := by rw [← hg1]; exact (hg 1).1
      exact Equiv.ext fun x => by
        rcases hfin4 x with rfl | rfl | rfl | rfl <;> simp [h0, hg1, hg2, hg3, hv2_vals]
    · right; right
      have hg3 : g 3 = 0 := by rw [← h0]; exact (hg 0).1
      have hg1 : g 1 = 2 := by
        rcases hfin4 (g 1) with h1 | h1 | h1 | h1
        · exact absurd (g.injective (h1.trans hg3.symm)) (by decide)
        · exact absurd h1 h1ne
        · exact h1
        · exact absurd (g.injective (h1.trans h0.symm)) (by decide)
      have hg2 : g 2 = 1 := by rw [← hg1]; exact (hg 1).1
      exact Equiv.ext fun x => by
        rcases hfin4 x with rfl | rfl | rfl | rfl <;> simp [h0, hg1, hg2, hg3, hv3_vals]
  have hv11 : v1 * v1 = 1 := Equiv.ext fun x => by fin_cases x <;> decide
  have hv22 : v2 * v2 = 1 := Equiv.ext fun x => by fin_cases x <;> decide
  have hv33 : v3 * v3 = 1 := Equiv.ext fun x => by fin_cases x <;> decide
  have hv12 : v1 * v2 = v3 := Equiv.ext fun x => by fin_cases x <;> decide
  have hv21 : v2 * v1 = v3 := Equiv.ext fun x => by fin_cases x <;> decide
  have hv13 : v1 * v3 = v2 := Equiv.ext fun x => by fin_cases x <;> decide
  have hv31 : v3 * v1 = v2 := Equiv.ext fun x => by fin_cases x <;> decide
  have hv23 : v2 * v3 = v1 := Equiv.ext fun x => by fin_cases x <;> decide
  have hv32 : v3 * v2 = v1 := Equiv.ext fun x => by fin_cases x <;> decide
  let V4 : Subgroup (Equiv.Perm (Fin 4)) :=
    { carrier := {g | g = 1 ∨ g = v1 ∨ g = v2 ∨ g = v3}
      mul_mem' := by
        rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
          simp [hv11, hv22, hv33, hv12, hv21, hv13, hv31, hv23, hv32]
      one_mem' := Or.inl rfl
      inv_mem' := by
        rintro a (rfl | rfl | rfl | rfl)
        · left; simp
        · right; left; exact inv_eq_of_mul_eq_one_right hv11
        · right; right; left; exact inv_eq_of_mul_eq_one_right hv22
        · right; right; right; exact inv_eq_of_mul_eq_one_right hv33 }
  have hV4_normal : V4.Normal := by
    refine ⟨fun a ha g => ?_⟩
    have hinv_g : ∀ z : Fin 4, g⁻¹ (g z) = z := fun z => by
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    have hg_inv : ∀ z : Fin 4, g (g⁻¹ z) = z := fun z => by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    rcases ha with rfl | rfl | rfl | rfl
    · left; simp
    · right
      refine hfpf_class (g * v1 * g⁻¹) fun y => ?_
      have h1 := hv1_fpf (g⁻¹ y)
      refine ⟨?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, hinv_g, h1.1, hg_inv]
      · intro hfix
        have h2 := congrArg (⇑g⁻¹) hfix
        simp only [Equiv.Perm.mul_apply, hinv_g] at h2
        exact h1.2 h2
    · right
      refine hfpf_class (g * v2 * g⁻¹) fun y => ?_
      have h1 := hv2_fpf (g⁻¹ y)
      refine ⟨?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, hinv_g, h1.1, hg_inv]
      · intro hfix
        have h2 := congrArg (⇑g⁻¹) hfix
        simp only [Equiv.Perm.mul_apply, hinv_g] at h2
        exact h1.2 h2
    · right
      refine hfpf_class (g * v3 * g⁻¹) fun y => ?_
      have h1 := hv3_fpf (g⁻¹ y)
      refine ⟨?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, hinv_g, h1.1, hg_inv]
      · intro hfix
        have h2 := congrArg (⇑g⁻¹) hfix
        simp only [Equiv.Perm.mul_apply, hinv_g] at h2
        exact h1.2 h2
  -- Step 3: Consider the normal subgroup `K := V4.subgroupOf H` of `H`.
  let K : Subgroup H := V4.subgroupOf H
  have hK_norm : K.Normal :=
    { conj_mem := fun a ha g => hV4_normal.conj_mem a.1 ha g.1 }
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K hK_norm with hKbot | hKtop
  · -- `H ∩ V4 = ⊥`, so `H` injects into `A_4 ⧸ (V4.subgroupOf A_4)` of cardinality `12 / 4 = 3`.
    let V4A : Subgroup (alternatingGroup (Fin 4)) := V4.subgroupOf (alternatingGroup (Fin 4))
    have hV4A_norm : V4A.Normal := ⟨fun a ha g => hV4_normal.conj_mem a.1 ha g.1⟩
    let incl : H →* alternatingGroup (Fin 4) :=
      { toFun := fun h => ⟨h.1, hH_le_A4 h.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let qmap : H →* (alternatingGroup (Fin 4) ⧸ V4A) :=
      (QuotientGroup.mk' V4A).comp incl
    have hq_inj : Function.Injective qmap := by
      rw [← MonoidHom.ker_eq_bot_iff]
      rw [eq_bot_iff]
      intro h hh
      have hmemV4 : h.1 ∈ V4 := by
        have h1 : incl h ∈ V4A := (QuotientGroup.eq_one_iff _).mp hh
        exact h1
      have hmemK : h ∈ K := hmemV4
      rw [hKbot] at hmemK
      exact hmemK
    have hle_q : Nat.card H ≤ Nat.card (alternatingGroup (Fin 4) ⧸ V4A) :=
      Nat.card_le_card_of_injective qmap hq_inj
    have hcard_A4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      have h2 := two_mul_nat_card_alternatingGroup (α := Fin 4)
      rw [Nat.card_perm, Nat.card_fin] at h2
      have h24 : Nat.factorial 4 = 24 := rfl
      rw [h24] at h2
      omega
    have hcard_V4A : Nat.card V4A = 4 := by
      let f : Fin 4 → V4A :=
        ![⟨1, Or.inl rfl⟩,
          ⟨⟨v1, hv1_even⟩, Or.inr (Or.inl rfl)⟩,
          ⟨⟨v2, hv2_even⟩, Or.inr (Or.inr (Or.inl rfl))⟩,
          ⟨⟨v3, hv3_even⟩, Or.inr (Or.inr (Or.inr rfl))⟩]
      have hf_bij : Function.Bijective f := by
        constructor
        · intro a b hab
          have hval : (f a).1.1 0 = (f b).1.1 0 := congrArg (fun x : V4A => x.1.1 0) hab
          rcases hfin4 a with rfl | rfl | rfl | rfl <;>
            rcases hfin4 b with rfl | rfl | rfl | rfl <;>
            simp [f, hv1_vals, hv2_vals, hv3_vals] at hval ⊢
        · rintro ⟨⟨g, hgA⟩, hgV⟩
          rcases hgV with hg1 | hg1 | hg1 | hg1
          · exact ⟨0, Subtype.ext (Subtype.ext hg1.symm)⟩
          · exact ⟨1, Subtype.ext (Subtype.ext hg1.symm)⟩
          · exact ⟨2, Subtype.ext (Subtype.ext hg1.symm)⟩
          · exact ⟨3, Subtype.ext (Subtype.ext hg1.symm)⟩
      rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_fin]
    have hmul := Subgroup.card_mul_index V4A
    change Nat.card V4A * Nat.card (alternatingGroup (Fin 4) ⧸ V4A) =
      Nat.card (alternatingGroup (Fin 4)) at hmul
    rw [hcard_V4A, hcard_A4] at hmul
    omega
  · -- `H ≤ V4`: since `V4` is abelian and every element of `V4` has order `≤ 2`,
    -- `H` is abelian simple of prime order, contradicting `|H| ≥ 4` and `|H| ≤ |V4| = 4`.
    have hH_le_V4 : H ≤ V4 := fun g hg => by
      have hmemK : (⟨g, hg⟩ : H) ∈ K := hKtop ▸ Subgroup.mem_top (⟨g, hg⟩ : H)
      exact hmemK
    have hV4_comm : ∀ a b : Equiv.Perm (Fin 4), a ∈ V4 → b ∈ V4 → a * b = b * a := by
      rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
        simp [hv11, hv22, hv33, hv12, hv21, hv13, hv31, hv23, hv32]
    have hV4_sq : ∀ a : Equiv.Perm (Fin 4), a ∈ V4 → a * a = 1 := by
      rintro a (rfl | rfl | rfl | rfl) <;> simp [hv11, hv22, hv33]
    obtain ⟨h, hh_ne1⟩ := exists_ne (1 : H)
    let C : Subgroup H := Subgroup.zpowers h
    have hC_norm : C.Normal :=
      { conj_mem := fun a ha g => by
          have hc : g * a = a * g := Subtype.ext (hV4_comm g.1 a.1 (hH_le_V4 g.2) (hH_le_V4 a.2))
          rw [hc, mul_assoc, mul_inv_cancel, mul_one]; exact ha }
    have hC_card : Nat.card C ≤ 2 := by
      have hsq : h * h = 1 := Subtype.ext (hV4_sq h.1 (hH_le_V4 h.2))
      let gfun : Bool → C := fun b =>
        if b then ⟨h, Subgroup.mem_zpowers h⟩ else ⟨1, C.one_mem⟩
      have hsurj : Function.Surjective gfun := by
        rintro ⟨x, hx⟩
        rcases Subgroup.mem_zpowers_iff.mp hx with ⟨r, rfl⟩
        have hpow : ∀ n : Nat, h ^ n = 1 ∨ h ^ n = h := by
          intro n
          induction n with
          | zero => left; rfl
          | succ n ihn =>
            rcases ihn with h1 | hh
            · right; rw [pow_succ, h1, one_mul]
            · left; rw [pow_succ, hh, hsq]
        have hzpow : h ^ r = 1 ∨ h ^ r = h := by
          cases r with
          | ofNat n => simpa using hpow n
          | negSucc n =>
            have hinv : h⁻¹ = h := inv_eq_of_mul_eq_one_right hsq
            rw [zpow_negSucc, ← inv_pow, hinv]
            exact hpow (n + 1)
        rcases hzpow with h1 | hh
        · exact ⟨false, Subtype.ext h1.symm⟩
        · exact ⟨true, Subtype.ext hh.symm⟩
      calc Nat.card C ≤ Nat.card Bool := Nat.card_le_card_of_surjective gfun hsurj
        _ = 2 := by simp
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal C hC_norm with hCb | hCt
    · exact hh_ne1 (Subgroup.mem_bot.mp (hCb ▸ Subgroup.mem_zpowers h))
    · have hcardH : Nat.card H = Nat.card C := by
        rw [hCt]
        exact (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
      omega

/-- **He–Rossman (2023) Corollary 5 (`hr23_corollary5_transitive_subgroup_lb`):**
Let `G ≤ Equiv.Perm (Fin n)` act transitively on `Fin n` (`∀ a b, ∃ g : G, g.1 a = b`), and `k ≥ 1`.
1. *(Simple subgroups, `TC_d`/`TC`)*: For any simple subgroup `H ≤ G` and `c ≥ 2` with
   `∀ A < ⊤, c ≤ A.index` and `(NonAbelian H → c ^ 2 ≤ Nat.card H)`, every `G^{k-1}`-invariant
   `TCFormula` computing `Word_{G, k}` on `G^k` has leaf size `≥ c^{d(k^{1/d} - 1)}` (depth `≤ d`)
   and `≥ c^{log_2 k}` (unbounded depth).
2. *(Prime-power cyclic subgroups, `AC_d`/`AC`)*: For any prime power `q = p ^ t` (`t ≥ 1`) and
   injective `ψ : Multiplicative (ZMod q) →* Equiv.Perm (Fin n)` with `ψ.range ≤ G`, every
   `G^{k-1}`-invariant `ACFormula` computing `Word_{G, k}` on `G^k` has leaf size
   `≥ q^{d(k^{1/d} - 1)}` (depth `≤ d`) and `≥ q^{log_2 k}` (unbounded depth). -/
theorem hr23_corollary5_transitive_subgroup_lb {n k : Nat} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n))) (htrans : ∀ a b : Fin n, ∃ g : G, g.1 a = b) (hk : 1 ≤ k) :
    (∀ (H : Subgroup (Equiv.Perm (Fin n))) [IsSimpleGroup H] (c : Nat),
      H ≤ G → 2 ≤ c →
      (∀ A : Subgroup H, A < ⊤ → c ≤ A.index) →
      (NonAbelian H → c ^ 2 ≤ Nat.card H) →
      ∀ (Φ : TCFormula (k * n * n)),
        Φ.IsInvariant (shiftedDiagGroup G k) →
        (∀ M : Fin k → G, Φ.evalTC (wordInput (fun j => (M j).1)) = wordFn (fun j => (M j).1)) →
        (∀ d : Nat, 1 ≤ d → Φ.depth ≤ d →
          (c : ℝ) ^ ((d : ℝ) * ((k : ℝ) ^ (1 / (d : ℝ)) - 1)) ≤ (Φ.leafSize : ℝ)) ∧
        ((c : ℝ) ^ Real.logb 2 (k : ℝ) ≤ (Φ.leafSize : ℝ))) ∧
    (∀ (p t : Nat) [Fact (Nat.Prime p)] (_ : 1 ≤ t)
      (ψ : Multiplicative (ZMod (p ^ t)) →* Equiv.Perm (Fin n)),
      Function.Injective ψ → ψ.range ≤ G →
      ∀ (Φ : ACFormula (k * n * n)),
        Φ.IsInvariant (shiftedDiagGroup G k) →
        (∀ M : Fin k → G, Φ.evalAC (wordInput (fun j => (M j).1)) = wordFn (fun j => (M j).1)) →
        (∀ d : Nat, 1 ≤ d → Φ.depth ≤ d →
          ((p ^ t : Nat) : ℝ) ^ ((d : ℝ) * ((k : ℝ) ^ (1 / (d : ℝ)) - 1)) ≤ (Φ.leafSize : ℝ)) ∧
        (((p ^ t : Nat) : ℝ) ^ Real.logb 2 (k : ℝ) ≤ (Φ.leafSize : ℝ))) := by
  constructor
  · intro H hSimp c hHG hc hc_idx hc_na Φ hinv hcomp
    -- Find `h ∈ H` moving some `a : Fin n`, then conjugate `H` by `g ∈ G` with `g a = 0`.
    obtain ⟨h, hh_ne1⟩ := exists_ne (1 : H)
    have hex_a : ∃ a : Fin n, h.1 a ≠ a := by
      by_contra hall
      push Not at hall
      exact hh_ne1 (Subtype.ext (Equiv.ext hall))
    rcases hex_a with ⟨a, ha⟩
    obtain ⟨g, hga⟩ := htrans a 0
    let conjG : Equiv.Perm (Fin n) ≃* Equiv.Perm (Fin n) := MulAut.conj g.1
    let H' : Subgroup (Equiv.Perm (Fin n)) := H.map conjG.toMonoidHom
    have hH'_le_G : H' ≤ G := by
      rintro _ ⟨x, hxH, rfl⟩
      exact G.mul_mem (G.mul_mem g.2 (hHG hxH)) (G.inv_mem g.2)
    let eH : H ≃* H' :=
      { toFun := fun x => ⟨conjG x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨conjG.symm y.1, by
          rcases y.2 with ⟨x, hxH, hyx⟩
          have : conjG.symm y.1 = x := by rw [← hyx]; exact conjG.symm_apply_apply x
          rwa [this]⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (conjG.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (conjG.apply_symm_apply y)
        map_mul' := fun a b => Subtype.ext (map_mul conjG a.1 b.1) }
    have hNontriv' : Nontrivial H' :=
      ⟨⟨eH h, eH 1, fun heq => hh_ne1 (eH.injective heq)⟩⟩
    have hSimp' : IsSimpleGroup H' := by
      refine @IsSimpleGroup.mk H' _ hNontriv' (fun N hN => ?_)
      let N0 : Subgroup H := N.comap eH.toMonoidHom
      have hN0_norm : N0.Normal :=
        { conj_mem := fun a ha g => by
            show eH (g * a * g⁻¹) ∈ N
            rw [map_mul, map_mul, map_inv]
            exact hN.conj_mem (eH a) ha (eH g) }
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N0 hN0_norm with hb | ht
      · left
        rw [eq_bot_iff]
        intro y hy
        have hmem : eH.symm y ∈ N0 := by show eH (eH.symm y) ∈ N; simpa using hy
        have h1 : eH.symm y = 1 := Subgroup.mem_bot.mp (hb ▸ hmem)
        have h2 := congrArg eH h1
        simpa using h2
      · right
        rw [eq_top_iff]
        intro y _
        have hmem : eH.symm y ∈ N0 := ht ▸ Subgroup.mem_top _
        have : eH (eH.symm y) ∈ N := hmem
        simpa using this
    have hmove' : ∃ x : H', x.1 0 ≠ 0 := by
      refine ⟨eH h, ?_⟩
      show (g.1 * h.1 * g.1⁻¹) 0 ≠ 0
      intro h0
      have hinv0 : g.1⁻¹ 0 = a := by
        rw [← hga, ← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl
      simp only [Equiv.Perm.mul_apply, hinv0] at h0
      exact ha (g.1.injective (h0.trans hga.symm))
    have hc_idx' : ∀ A' : Subgroup H', A' < ⊤ → c ≤ A'.index := by
      intro A' hA'
      let A : Subgroup H := A'.comap eH.toMonoidHom
      have hA_lt : A < ⊤ := by
        refine lt_top_iff_ne_top.mpr fun htop => ne_of_lt hA' (eq_top_iff.mpr fun y _ => ?_)
        have hmem : eH.symm y ∈ A := htop ▸ Subgroup.mem_top _
        have : eH (eH.symm y) ∈ A' := hmem
        simpa using this
      have hidx_eq : A.index = A'.index := by
        show Nat.card (H ⧸ A) = Nat.card (H' ⧸ A')
        let qf : (H ⧸ A) → (H' ⧸ A') := fun q =>
          Quotient.liftOn' q (fun x => QuotientGroup.mk (s := A') (eH x))
            (fun x y hrel => QuotientGroup.eq.mpr (by
              have hxy : x⁻¹ * y ∈ A := QuotientGroup.leftRel_apply.mp hrel
              simpa [A, map_mul, map_inv] using hxy))
        have hqf_bij : Function.Bijective qf := by
          constructor
          · intro q₁ q₂ h
            refine Quotient.inductionOn₂' q₁ q₂ (fun x y hxy => ?_) h
            have h' : (eH x)⁻¹ * eH y ∈ A' := QuotientGroup.eq.mp hxy
            exact QuotientGroup.eq.mpr (show x⁻¹ * y ∈ A by simpa [A, map_mul, map_inv] using h')
          · intro q'
            refine Quotient.inductionOn' q' fun y => ⟨QuotientGroup.mk (eH.symm y), ?_⟩
            show QuotientGroup.mk (eH (eH.symm y)) = QuotientGroup.mk y
            simp
        exact Nat.card_congr (Equiv.ofBijective qf hqf_bij)
      rw [← hidx_eq]
      exact hc_idx A hA_lt
    have hc_na' : NonAbelian H' → c ^ 2 ≤ Nat.card H' := by
      rintro ⟨x, y, hxy⟩
      have hna : NonAbelian H := ⟨eH.symm x, eH.symm y, fun h => hxy (by
        have := congrArg eH h; simpa using this)⟩
      rw [← Nat.card_congr eH.toEquiv]
      exact hc_na hna
    have := hSimp'
    exact hr23_theorem3_simple_group_tc_lb H' hmove' hk hc hc_idx' hc_na' Φ
      (fun π hπ => hinv π (shiftedDiagGroup_mono hH'_le_G k hπ))
      (fun M => hcomp (fun j => ⟨(M j).1, hH'_le_G (M j).2⟩))
  · intro p t hpFact ht ψ hψ_inj hψ_le Φ hinv hcomp
    have := hpFact
    have : NeZero (p ^ t) := ⟨pow_ne_zero t (Fact.out : Nat.Prime p).ne_zero⟩
    let z0 : ZMod (p ^ t) := embedFp1 p t ht 1
    have hz0_ne : z0 ≠ 0 := fun h0 =>
      one_ne_zero (embedFp1_injective p t ht (h0.trans (map_zero _).symm))
    have hact_ne1 : cycAct ψ z0 ≠ 1 := fun h1 =>
      hz0_ne (Multiplicative.ofAdd.injective (hψ_inj (h1.trans (map_one ψ).symm)))
    have hex_a : ∃ a : Fin n, cycAct ψ z0 a ≠ a := by
      by_contra hall
      push Not at hall
      exact hact_ne1 (Equiv.ext hall)
    rcases hex_a with ⟨a, ha⟩
    obtain ⟨g, hga⟩ := htrans a 0
    let ψ' : Multiplicative (ZMod (p ^ t)) →* Equiv.Perm (Fin n) :=
      (MulAut.conj g.1).toMonoidHom.comp ψ
    have hψ'_le : ψ'.range ≤ G := by
      rintro _ ⟨z, rfl⟩
      exact G.mul_mem (G.mul_mem g.2 (hψ_le ⟨z, rfl⟩)) (G.inv_mem g.2)
    have hmove' : cycAct ψ' (embedFp1 p t ht 1) 0 ≠ 0 := by
      show (g.1 * cycAct ψ z0 * g.1⁻¹) 0 ≠ 0
      intro h0
      have hinv0 : g.1⁻¹ 0 = a := by
        rw [← hga, ← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl
      simp only [Equiv.Perm.mul_apply, hinv0] at h0
      exact ha (g.1.injective (h0.trans hga.symm))
    exact hr23_theorem4_cq_ac_lb ht ψ' hmove' hk Φ
      (fun π hπ => hinv π (shiftedDiagGroup_mono hψ'_le k hπ))
      (fun x => hcomp (fun j => ⟨cycAct ψ' (x j), hψ'_le ⟨Multiplicative.ofAdd (x j), rfl⟩⟩))

end UnifiedMainTheorems


end PNP.HR23CyclicPrimePowerTheorem
