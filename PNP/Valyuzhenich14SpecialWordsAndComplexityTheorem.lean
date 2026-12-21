/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Valyuzhenich14ConjugacyAndChiCore

/-!
# Valyuzhenich (2014) Module 3: Special Words, Main Theorem 3, Algorithm 1, and Thue-Morse Formula

This module formalizes Sections 7, 8, and 9 (pp. 112-126) of:
- Alexandr Valyuzhenich, *"On permutation complexity of fixed points of some uniform binary
  morphisms"*, *Discrete Mathematics & Theoretical Computer Science* (DMTCS), Vol. 16:3 (2014),
  pp. 95-128, `doi:10.46298/dmtcs.2096`.

## Main Components

1. **Inline Lemma 12 (Makarov 2006) and Global Counting Identity (Section 7):**
   - `lexLt_adj_iff` (`lexLt w m (m + 1) <-> w m = b0`), inline zero-black-box proof of
     **Lemma 12** (`lemma12_makarov_distinct_prefix`, `lemma12_same_init_of_permAt_eq`),
     special-word sets `Bw`, `Gv`, `gVal`, `alphaVal`, and the exact identity
     `lambdaVal (n + 1) + alphaVal n = chiVal (n + 1)` (`lambda_add_alpha_eq_chi`).
2. **Special-Word Partition Sets `K_v`, `T_v`, `R_v`, `beta(n)`, and Lemmas 13-18 (Section 7):**
   - Symmetric Lemma 5 (`lemma5_special_last_rel_symm`), unique special-word interpretation
     (`special_unique_interp`), `Kv`, `Tv`, `Rv`, `betaVal`, `gVal_eq_kVal_add_rVal`,
     `KTR_disjoint_and_conjFree`, **Lemma 13**, **Lemma 14**, **Lemma 15** (all three parts),
     **Lemma 16** (repaired to anchor both halves at `a' = firstBit v'` when `firstBit v != a'`),
     **Lemma 17**, and **Lemma 18**.
3. **Proposition 5, Lemmas 19-20, Theorem 2, and Main Theorem 3 (Sections 7-8):**
   - **Proposition 5** (`prop5_special_partition`), **Lemma 19** (`lemma19_alpha_beta_step`)
     for all `n >= l^2` (unconditionally giving `alphaVal (m * l ^ s) = alphaVal m` for all
     `m >= l`, closing the `n = l ^ (s + 1) + 1` case at `k(n) = l`), **Lemma 20**,
     **Theorem 2**, and **Main Theorem 3** (`theorem3_main_complexity`,
     `theorem3_main_complexity_decomp`).
4. **Proposition 7, Lemma 21, and Computable Algorithm 1 (Section 8):**
   - **Proposition 7** (`prop7_equal_mod_same_anc_perm`), **Lemma 21** (Parts 1, 3, and 4;
     Part 2 is in Module 1), fast prefix-backed computable procedures (`fastPermAt`, `isConjFast`,
     `alg1Fw`, `alg1Hu`, `alg1PermSet`, `alg1Chi`, `alg1MuVal`, `alg1Alpha`, `alg1Beta`,
     `alg1Lambda`), and exact soundness/completeness proofs for all `1 <= n <= l^2 + 1`.
5. **Thue-Morse Closed-Form Permutation Complexity (Section 9):**
   - Kernel-checked base values for `l = 2` via Algorithm 1, concrete factor witnesses for
     `010`, `01100`, `11001`, and `00110`, small values `lambda(1..5) = 1, 2, 6, 8, 14`, and
     the closed-form formula `lambda(2 ^ k + b) = 2 * (2 ^ (k + 1) + b - 2)` for all `k >= 2`
     and `1 <= b <= 2 ^ k` (`thueMorse_permutation_complexity`).
-/

set_option autoImplicit false

namespace PNP.Valyuzhenich14SpecialWordsAndComplexityTheorem

open PNP.Garg21UniformMorphicWordsCore
open PNP.Valyuzhenich14ClassQlAndLexCore
open PNP.Valyuzhenich14ConjugacyAndChiCore

/-! ## Section 1: Inline Lemma 12 (Makarov 2006) and `lambda(n + 1) + alpha(n) = chi(n + 1)` -/

private theorem succ_mul_eq (a l : Nat) : (a + 1) * l = a * l + l := by
  rw [Nat.add_mul, Nat.one_mul]

private theorem sq_ge_l {l : Nat} (hl : 2 <= l) : l <= l * l := by
  have := Nat.mul_le_mul_left l hl; omega

private theorem sq_ge_four {l : Nat} (hl : 2 <= l) : 4 <= l * l :=
  Nat.mul_le_mul hl hl

private theorem l_le_mul_pos {a l : Nat} (ha : 1 <= a) : l <= a * l := by
  have := Nat.mul_le_mul_right l ha; omega

private theorem l_le_of_sq_add {l n k i : Nat} (hl : 2 <= l) (hn : l * l <= n)
    (h : n + i = k * l) : l <= k := by
  have : l * l <= k * l := by omega
  exact Nat.le_of_mul_le_mul_right this (by omega)

private theorem sub_div_eq_of_mod_eq {m1 m2 t l : Nat} (hl : 0 < l) (hm : m1 % l = m2 % l) :
    (m1 + t) / l - m1 / l = (m2 + t) / l - m2 / l := by
  have hd1 := div_mul_add_mod m1 l
  have hd2 := div_mul_add_mod m2 l
  have ht1 := div_mul_add_mod (m1 + t) l
  have ht2 := div_mul_add_mod (m2 + t) l
  have hmt : (m1 + t) % l = (m2 + t) % l := by rw [Nat.add_mod, hm, <- Nat.add_mod]
  have hle1 : m1 / l <= (m1 + t) / l := Nat.div_le_div_right (by omega)
  have hle2 : m2 / l <= (m2 + t) / l := Nat.div_le_div_right (by omega)
  apply Nat.eq_of_mul_eq_mul_right hl
  rw [Nat.sub_mul, Nat.sub_mul]
  omega

private theorem mul_l_add_div (a i l : Nat) (hi : i < l) : (a * l + i) / l = a := by
  rw [Nat.mul_comm a l, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]

private theorem mul_l_add_mod (a i l : Nat) (hi : i < l) : (a * l + i) % l = i := by
  rw [Nat.mul_comm a l, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

/-- Minimal witness extraction for a decidable predicate on `Nat`. -/
private theorem exists_min_of_bound (P : Nat -> Bool) :
    forall n, P n = true -> Exists fun d => d <= n /\ P d = true /\ forall r, r < d -> P r = false := by
  suffices h : forall bound m, m <= bound -> P m = true ->
      Exists fun d => d <= m /\ P d = true /\ forall r, r < d -> P r = false from
    fun n hn => h n n (Nat.le_refl n) hn
  intro bound
  induction bound with
  | zero =>
    intro m hm hpm
    have hm0 : m = 0 := by omega
    subst hm0
    exact Exists.intro 0 (And.intro (Nat.le_refl 0) (And.intro hpm (fun r hr => by omega)))
  | succ k ih =>
    intro m hm hpm
    by_cases hex : Exists fun r => r <= k /\ P r = true
    . cases hex with
      | intro r hr =>
        cases ih r hr.1 hr.2 with
        | intro d hd =>
          by_cases hdm : d <= m
          . exact Exists.intro d (And.intro hdm hd.2)
          . exact False.elim (by
              have hml : m < d := by omega
              have := hd.2.2 m hml
              rw [hpm] at this; cases this)
    . have hmk : m = k + 1 := by
        apply Classical.byContradiction; intro hne
        exact hex (Exists.intro m (And.intro (by omega) hpm))
      subst hmk
      exact Exists.intro (k + 1) (And.intro (Nat.le_refl _) (And.intro hpm (fun r hr => by
        cases hpr : P r with
        | false => rfl
        | true => exact False.elim (hex (Exists.intro r (And.intro (by omega) hpr))))))

/-- Adjacent suffix comparison in `omegaOf phi hl` is uniquely determined by the current letter:
`lexLt w m (m + 1)` holds iff `w m = b0`. -/
theorem lexLt_adj_iff {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) (m : Nat) :
    lexLt (omegaOf phi hl) m (m + 1) <-> omegaOf phi hl m = b0 := by
  let w := omegaOf phi hl
  have hrun_b0 : w m = b0 -> lexLt w m (m + 1) := by
    intro hm0
    cases no_run_l_plus_one hql m b0 with
    | intro t ht =>
      have htb1 : w (m + t) = b1 := eq_flipBit_of_ne ht.2.symm
      have hmin := exists_min_of_bound (fun d => decide (w (m + d) = b1)) t (by simp [htb1])
      cases hmin with
      | intro d hd =>
        have hdb1 : w (m + d) = b1 := of_decide_eq_true hd.2.1
        have hd_pos : 1 <= d := by
          cases d with
          | zero => simp only [Nat.add_zero] at hdb1; exact absurd (hm0.symm.trans hdb1) b0_ne_b1
          | succ _ => omega
        have hlt_b0 : forall r, r < d -> w (m + r) = b0 := by
          intro r hr
          have hne1 : Ne (w (m + r)) b1 := by
            intro heq
            have := hd.2.2 r hr
            simp [heq] at this
          exact (eq_flipBit_of_ne hne1.symm).trans flipBit_b1
        refine Exists.intro (d - 1) (And.intro ?_ (And.intro ?_ ?_))
        . intro r hr
          have hr1 : w (m + r) = b0 := hlt_b0 r (by omega)
          have hr2 : w (m + 1 + r) = b0 := by
            have heq : m + 1 + r = m + (r + 1) := by omega
            rw [heq]; exact hlt_b0 (r + 1) (by omega)
          exact hr1.trans hr2.symm
        . exact hlt_b0 (d - 1) (by omega)
        . have heq : m + 1 + (d - 1) = m + d := by omega
          rw [heq]; exact hdb1
  have hrun_b1 : w m = b1 -> lexLt w (m + 1) m := by
    intro hm1
    cases no_run_l_plus_one hql m b1 with
    | intro t ht =>
      have htb0 : w (m + t) = b0 := (eq_flipBit_of_ne ht.2.symm).trans flipBit_b1
      have hmin := exists_min_of_bound (fun d => decide (w (m + d) = b0)) t (by simp [htb0])
      cases hmin with
      | intro d hd =>
        have hdb0 : w (m + d) = b0 := of_decide_eq_true hd.2.1
        have hd_pos : 1 <= d := by
          cases d with
          | zero => simp only [Nat.add_zero] at hdb0; exact absurd (hdb0.symm.trans hm1) b0_ne_b1
          | succ _ => omega
        have hlt_b1 : forall r, r < d -> w (m + r) = b1 := by
          intro r hr
          have hne0 : Ne (w (m + r)) b0 := by
            intro heq
            have := hd.2.2 r hr
            simp [heq] at this
          exact eq_flipBit_of_ne hne0.symm
        refine Exists.intro (d - 1) (And.intro ?_ (And.intro ?_ ?_))
        . intro r hr
          have hr1 : w (m + 1 + r) = b1 := by
            have heq : m + 1 + r = m + (r + 1) := by omega
            rw [heq]; exact hlt_b1 (r + 1) (by omega)
          have hr2 : w (m + r) = b1 := hlt_b1 r (by omega)
          exact hr1.trans hr2.symm
        . have heq : m + 1 + (d - 1) = m + d := by omega
          rw [heq]; exact hdb0
        . exact hlt_b1 (d - 1) (by omega)
  constructor
  . intro hlt
    cases fin2_cases (w m) with
    | inl h0 => exact h0
    | inr h1 => exact False.elim (lexLt_asymm w hlt (hrun_b1 h1))
  . exact hrun_b0

/-- **Lemma 12 (Makarov 2006, Lemma 1; Valyuzhenich 2014, p. 113):** If two length-`n` factors
of `omegaOf phi hl` differ at any non-final position `t < n - 1`, they generate distinct
permutations. -/
theorem lemma12_makarov_distinct_prefix {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {m1 m2 n t : Nat} (ht : t + 1 < n)
    (hdiff : Ne (omegaOf phi hl (m1 + t)) (omegaOf phi hl (m2 + t))) :
    Ne (permAt phi hl m1 n) (permAt phi hl m2 n) := by
  intro heq
  have hrel := ((permAt_eq_iff hql m1 m2 n).mp heq) t (t + 1) (by omega) ht
  have h1 : omegaOf phi hl (m1 + t) = b0 <-> omegaOf phi hl (m2 + t) = b0 := by
    have ha1 := lexLt_adj_iff hql (m1 + t)
    have ha2 := lexLt_adj_iff hql (m2 + t)
    have e1 : m1 + (t + 1) = m1 + t + 1 := by omega
    have e2 : m2 + (t + 1) = m2 + t + 1 := by omega
    rw [e1, e2] at hrel
    exact ha1.symm.trans (hrel.trans ha2)
  cases fin2_cases (omegaOf phi hl (m1 + t)) with
  | inl hb0 => exact hdiff (hb0.trans (h1.mp hb0).symm)
  | inr hb1 =>
    cases fin2_cases (omegaOf phi hl (m2 + t)) with
    | inl hb0' => exact b0_ne_b1 ((h1.mpr hb0').symm.trans hb1)
    | inr hb1' => exact hdiff (hb1.trans hb1'.symm)

/-- Corollary of Lemma 12: equal length-`(n + 1)` permutations force identical length-`n` prefix
factors. -/
theorem lemma12_same_init_of_permAt_eq {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {m1 m2 n : Nat}
    (heq : permAt phi hl m1 (n + 1) = permAt phi hl m2 (n + 1)) :
    factor (omegaOf phi hl) m1 n = factor (omegaOf phi hl) m2 n := by
  rw [factor_eq_iff]
  intro t ht
  apply Classical.byContradiction
  intro hdiff
  exact lemma12_makarov_distinct_prefix hql (by omega : t + 1 < n + 1) hdiff heq

/-- Helper: splitting `factor w m (n + 1) = v ++ [a]` into prefix `v` and final letter `a`. -/
theorem factor_snoc_iff {alpha : Type} (w : Nat -> alpha) (m : Nat) (v : List alpha) (a : alpha) :
    factor w m (v.length + 1) = v ++ [a] <-> factor w m v.length = v /\ w (m + v.length) = a := by
  have hsp : factor w m (v.length + 1) = factor w m v.length ++ [w (m + v.length)] := by
    have h := factor_append w m v.length 1
    simpa [factor] using h
  rw [hsp]
  constructor
  . intro h
    have hlen : (factor w m v.length).length = v.length := factor_length w m v.length
    have hpair := List.append_inj h hlen
    cases hpair.2
    exact And.intro hpair.1 rfl
  . intro h
    rw [h.1, h.2]

/-- A right-special word `v` of `omegaOf phi hl`: both `v ++ [b0]` and `v ++ [b1]` are factors. -/
def IsSpecialWord {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2)) : Prop :=
  IsFactorOf (v ++ [b0]) (omegaOf phi hl) /\ IsFactorOf (v ++ [b1]) (omegaOf phi hl)

/-- Duplicate-free list `B(n)` of all length-`n` right-special factors of `omegaOf phi hl`. -/
noncomputable def Bw {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (n : Nat) :
    List (List (Fin 2)) :=
  letI := Classical.propDecidable
  (allBinWords n).filter fun v => decide (IsSpecialWord phi hl v)

/-- `Bw phi hl n` is duplicate-free. -/
theorem Bw_nodup {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (n : Nat) :
    (Bw phi hl n).Nodup :=
  nodup_filter (allBinWords_nodup n) _

/-- Membership characterization for `Bw phi hl n`. -/
theorem mem_Bw_iff {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (n : Nat)
    (v : List (Fin 2)) :
    Membership.mem (Bw phi hl n) v <-> v.length = n /\ IsSpecialWord phi hl v := by
  classical
  simp only [Bw, List.mem_filter, mem_allBinWords_iff, decide_eq_true_eq]

/-- Duplicate-free intersection `G_v = H_{v0} cap H_{v1}`. -/
noncomputable def Gv {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2)) :
    List (List Nat) :=
  (Hu phi hl (v ++ [b0])).filter fun p => decide (Membership.mem (Hu phi hl (v ++ [b1])) p)

/-- `Gv phi hl v` is duplicate-free. -/
theorem Gv_nodup {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2)) :
    (Gv phi hl v).Nodup :=
  nodup_filter (Hu_nodup phi hl (v ++ [b0])) _

/-- Membership characterization for `Gv phi hl v`. -/
theorem mem_Gv_iff {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2))
    (p : List Nat) :
    Membership.mem (Gv phi hl v) p <->
      Membership.mem (Hu phi hl (v ++ [b0])) p /\ Membership.mem (Hu phi hl (v ++ [b1])) p := by
  simp only [Gv, List.mem_filter, decide_eq_true_eq]

/-- `g(v) = |G_v| = |H_{v0} cap H_{v1}|`. -/
noncomputable def gVal {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2)) :
    Nat := (Gv phi hl v).length

/-- `alpha(n) = sum_{v in B(n)} g(v)` (Valyuzhenich 2014, p. 112). -/
noncomputable def alphaVal {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (n : Nat) : Nat :=
  listSum (Bw phi hl n) (gVal phi hl)

-- Duplicate-free union `H_{v0} cup H_{v1}` for a prefix word `v`.
private noncomputable def Uv {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l)
    (v : List (Fin 2)) : List (List Nat) :=
  Hu phi hl (v ++ [b0]) ++
    (Hu phi hl (v ++ [b1])).filter fun p => !(decide (Membership.mem (Hu phi hl (v ++ [b0])) p))

private theorem Uv_nodup {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2)) :
    (Uv phi hl v).Nodup := by
  refine nodup_append_of_disjoint (Hu_nodup phi hl (v ++ [b0]))
    (nodup_filter (Hu_nodup phi hl (v ++ [b1])) _) ?_
  intro p hp hmem
  simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hmem
  exact hmem.2 hp

private theorem mem_Uv_iff {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2))
    (p : List Nat) :
    Membership.mem (Uv phi hl v) p <->
      Membership.mem (Hu phi hl (v ++ [b0])) p \/ Membership.mem (Hu phi hl (v ++ [b1])) p := by
  simp only [Uv, List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  . intro h
    cases h with
    | inl h0 => exact Or.inl h0
    | inr h1 => exact Or.inr h1.1
  . intro h
    cases h with
    | inl h0 => exact Or.inl h0
    | inr h1 =>
      by_cases h0 : Membership.mem (Hu phi hl (v ++ [b0])) p
      . exact Or.inl h0
      . exact Or.inr (And.intro h1 h0)

private theorem Uv_length_add_gVal {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l)
    (v : List (Fin 2)) :
    (Uv phi hl v).length + gVal phi hl v =
      fVal phi hl (v ++ [b0]) + fVal phi hl (v ++ [b1]) := by
  unfold Uv gVal fVal
  rw [List.length_append]
  have hpart := filter_length_add_not (Hu phi hl (v ++ [b1]))
    (fun p => decide (Membership.mem (Hu phi hl (v ++ [b0])) p))
  have hgv : (Gv phi hl v).length =
      ((Hu phi hl (v ++ [b1])).filter fun p =>
        decide (Membership.mem (Hu phi hl (v ++ [b0])) p)).length := by
    apply nodup_length_eq_of_mem_iff (Gv_nodup phi hl v)
      (nodup_filter (Hu_nodup phi hl (v ++ [b1])) _)
    intro p
    simp only [mem_Gv_iff, List.mem_filter, decide_eq_true_eq]
    exact Iff.intro (fun h => And.intro h.2 h.1) (fun h => And.intro h.2 h.1)
  omega

private theorem fVal_eq_zero_of_not_factor {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {u : List (Fin 2)} (hnot : Not (IsFactorOf u (omegaOf phi hl))) :
    fVal phi hl u = 0 := by
  unfold fVal
  cases hhu : Hu phi hl u with
  | nil => rfl
  | cons p ps =>
    have hp : Membership.mem (Hu phi hl u) p := by rw [hhu]; simp
    cases (mem_Hu_iff hql u p).mp hp with
    | intro m hm => exact False.elim (hnot (Exists.intro m hm.1))

private theorem gVal_eq_zero_of_not_special {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {v : List (Fin 2)} (hnot : Not (IsSpecialWord phi hl v)) :
    gVal phi hl v = 0 := by
  unfold gVal
  cases hgv : Gv phi hl v with
  | nil => rfl
  | cons p ps =>
    have hp : Membership.mem (Gv phi hl v) p := by rw [hgv]; simp
    have hmem := (mem_Gv_iff phi hl v p).mp hp
    cases (mem_Hu_iff hql (v ++ [b0]) p).mp hmem.1 with
    | intro m0 hm0 =>
      cases (mem_Hu_iff hql (v ++ [b1]) p).mp hmem.2 with
      | intro m1 hm1 =>
        exact False.elim (hnot (And.intro (Exists.intro m0 hm0.1) (Exists.intro m1 hm1.1)))

private theorem flatMap_length_eq_listSum {alpha beta : Type} (L : List alpha)
    (g : alpha -> List beta) : (L.flatMap g).length = listSum L (fun x => (g x).length) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, listSum, ih]

/-- Exact global counting identity (Valyuzhenich 2014, p. 120):
`lambda(n + 1) + alpha(n) = chi(n + 1)` for every `n : Nat`. -/
theorem lambda_add_alpha_eq_chi {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) (n : Nat) :
    lambdaVal phi hl (n + 1) + alphaVal phi hl n = chiVal phi hl (n + 1) := by
  -- Step 1: `lambdaVal (n + 1) = listSum (Fw n) (fun v => (Uv v).length)`.
  have hflat_nodup : ((Fw phi hl n).flatMap (Uv phi hl)).Nodup := by
    refine nodup_flatMap_of_disjoint (Fw_nodup phi hl n) (fun v _ => Uv_nodup phi hl v) ?_
    intro v1 v2 p hv1 hv2 hne hp1 hp2
    have hlen1 := ((mem_Fw_iff phi hl n v1).mp hv1).1
    have hlen2 := ((mem_Fw_iff phi hl n v2).mp hv2).1
    have hex1 : Exists fun m1 => factor (omegaOf phi hl) m1 n = v1 /\ permAt phi hl m1 (n + 1) = p := by
      cases (mem_Uv_iff phi hl v1 p).mp hp1 with
      | inl h0 =>
        cases (mem_Hu_iff hql (v1 ++ [b0]) p).mp h0 with
        | intro m hm =>
          simp only [List.length_append, List.length_singleton, hlen1] at hm
          have hsn := (factor_snoc_iff (omegaOf phi hl) m v1 b0).mp (by rw [hlen1]; exact hm.1)
          rw [hlen1] at hsn
          exact Exists.intro m (And.intro hsn.1 hm.2)
      | inr h1 =>
        cases (mem_Hu_iff hql (v1 ++ [b1]) p).mp h1 with
        | intro m hm =>
          simp only [List.length_append, List.length_singleton, hlen1] at hm
          have hsn := (factor_snoc_iff (omegaOf phi hl) m v1 b1).mp (by rw [hlen1]; exact hm.1)
          rw [hlen1] at hsn
          exact Exists.intro m (And.intro hsn.1 hm.2)
    have hex2 : Exists fun m2 => factor (omegaOf phi hl) m2 n = v2 /\ permAt phi hl m2 (n + 1) = p := by
      cases (mem_Uv_iff phi hl v2 p).mp hp2 with
      | inl h0 =>
        cases (mem_Hu_iff hql (v2 ++ [b0]) p).mp h0 with
        | intro m hm =>
          simp only [List.length_append, List.length_singleton, hlen2] at hm
          have hsn := (factor_snoc_iff (omegaOf phi hl) m v2 b0).mp (by rw [hlen2]; exact hm.1)
          rw [hlen2] at hsn
          exact Exists.intro m (And.intro hsn.1 hm.2)
      | inr h1 =>
        cases (mem_Hu_iff hql (v2 ++ [b1]) p).mp h1 with
        | intro m hm =>
          simp only [List.length_append, List.length_singleton, hlen2] at hm
          have hsn := (factor_snoc_iff (omegaOf phi hl) m v2 b1).mp (by rw [hlen2]; exact hm.1)
          rw [hlen2] at hsn
          exact Exists.intro m (And.intro hsn.1 hm.2)
    cases hex1 with
    | intro m1 hm1 =>
      cases hex2 with
      | intro m2 hm2 =>
        have hpeq : permAt phi hl m1 (n + 1) = permAt phi hl m2 (n + 1) := hm1.2.trans hm2.2.symm
        have hfeq := lemma12_same_init_of_permAt_eq hql hpeq
        exact hne (hm1.1.symm.trans (hfeq.trans hm2.1))
  have hlam : lambdaVal phi hl (n + 1) = listSum (Fw phi hl n) (fun v => (Uv phi hl v).length) := by
    rw [<- flatMap_length_eq_listSum]
    unfold lambdaVal
    apply nodup_length_eq_of_mem_iff (PermSet_nodup phi hl (n + 1)) hflat_nodup
    intro p
    rw [mem_PermSet_iff hql (n + 1) p, List.mem_flatMap]
    constructor
    . intro hp
      cases hp with
      | intro m hm =>
        let v := factor (omegaOf phi hl) m n
        have hv_len : v.length = n := factor_length _ m n
        have hv_mem : Membership.mem (Fw phi hl n) v := by
          rw [mem_Fw_iff]
          exact And.intro hv_len (Exists.intro m (by rw [hv_len]))
        refine Exists.intro v (And.intro hv_mem ?_)
        rw [mem_Uv_iff]
        cases fin2_cases (omegaOf phi hl (m + n)) with
        | inl h0 =>
          apply Or.inl
          rw [mem_Hu_iff hql]
          refine Exists.intro m (And.intro ?_ ?_)
          . simp only [List.length_append, List.length_singleton]
            exact (factor_snoc_iff (omegaOf phi hl) m v b0).mpr
              (And.intro (by rw [hv_len]) (by rw [hv_len]; exact h0))
          . simp only [List.length_append, List.length_singleton, hv_len]; exact hm
        | inr h1 =>
          apply Or.inr
          rw [mem_Hu_iff hql]
          refine Exists.intro m (And.intro ?_ ?_)
          . simp only [List.length_append, List.length_singleton]
            exact (factor_snoc_iff (omegaOf phi hl) m v b1).mpr
              (And.intro (by rw [hv_len]) (by rw [hv_len]; exact h1))
          . simp only [List.length_append, List.length_singleton, hv_len]; exact hm
    . intro hp
      cases hp with
      | intro v hv =>
        have hv_len := ((mem_Fw_iff phi hl n v).mp hv.1).1
        cases (mem_Uv_iff phi hl v p).mp hv.2 with
        | inl h0 =>
          cases (mem_Hu_iff hql (v ++ [b0]) p).mp h0 with
          | intro m hm =>
            simp only [List.length_append, List.length_singleton, hv_len] at hm
            exact Exists.intro m hm.2
        | inr h1 =>
          cases (mem_Hu_iff hql (v ++ [b1]) p).mp h1 with
          | intro m hm =>
            simp only [List.length_append, List.length_singleton, hv_len] at hm
            exact Exists.intro m hm.2
  -- Step 2: `alphaVal n = listSum (Fw n) gVal`.
  have halpha : alphaVal phi hl n = listSum (Fw phi hl n) (gVal phi hl) := by
    classical
    let nonSpec := (Fw phi hl n).filter fun v => !(decide (IsSpecialWord phi hl v))
    have hns_zero : listSum nonSpec (gVal phi hl) = 0 := by
      have h0 : listSum nonSpec (gVal phi hl) = listSum nonSpec (fun _ => 0) := by
        apply listSum_congr
        intro v hv
        simp only [nonSpec, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hv
        exact gVal_eq_zero_of_not_special hql hv.2
      rw [h0, listSum_const]; omega
    have hsplit : listSum (Fw phi hl n) (gVal phi hl) =
        listSum (Bw phi hl n) (gVal phi hl) + listSum nonSpec (gVal phi hl) := by
      apply listSum_union_disjoint (Bw_nodup phi hl n)
        (nodup_filter (Fw_nodup phi hl n) _) (Fw_nodup phi hl n)
      . intro v hv hns
        have hsp := ((mem_Bw_iff phi hl n v).mp hv).2
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hns
        exact hns.2 hsp
      . intro v
        simp only [mem_Fw_iff, mem_Bw_iff, List.mem_filter, Bool.not_eq_true',
          decide_eq_false_iff_not]
        constructor
        . intro hv
          by_cases hsp : IsSpecialWord phi hl v
          . exact Or.inl (And.intro hv.1 hsp)
          . exact Or.inr (And.intro (And.intro hv.1 hv.2) hsp)
        . intro h
          cases h with
          | inl hb =>
            cases hb.2.1 with
            | intro m hm =>
              simp only [List.length_append, List.length_singleton] at hm
              have hsn := (factor_snoc_iff (omegaOf phi hl) m v b0).mp hm
              exact And.intro hb.1 (Exists.intro m hsn.1)
          | inr hns => exact hns.1
    unfold alphaVal; omega
  -- Step 3: `chiVal (n + 1) = listSum (Fw n) (fun v => fVal (v ++ [b0]) + fVal (v ++ [b1]))`.
  have hchi : chiVal phi hl (n + 1) =
      listSum (Fw phi hl n) (fun v => fVal phi hl (v ++ [b0]) + fVal phi hl (v ++ [b1])) := by
    classical
    let ext0 := (Fw phi hl n).map (fun v => v ++ [b0])
    let ext1 := (Fw phi hl n).map (fun v => v ++ [b1])
    let extAll := ext0 ++ ext1
    have hext0_nd : ext0.Nodup :=
      nodup_map_of_inj_on (Fw_nodup phi hl n) (fun _ _ _ _ h => (List.append_inj_left' h rfl))
    have hext1_nd : ext1.Nodup :=
      nodup_map_of_inj_on (Fw_nodup phi hl n) (fun _ _ _ _ h => (List.append_inj_left' h rfl))
    have hext_nd : extAll.Nodup := by
      refine nodup_append_of_disjoint hext0_nd hext1_nd ?_
      intro u hu0 hu1
      simp only [ext0, ext1, List.mem_map] at hu0 hu1
      cases hu0 with
      | intro v1 hv1 =>
        cases hu1 with
        | intro v2 hv2 =>
          have heq : v1 ++ [b0] = v2 ++ [b1] := hv1.2.trans hv2.2.symm
          have hlast := List.append_inj_right' heq rfl
          cases hlast
    let nonFac := extAll.filter fun u => !(decide (IsFactorOf u (omegaOf phi hl)))
    have hnf_zero : listSum nonFac (fVal phi hl) = 0 := by
      have h0 : listSum nonFac (fVal phi hl) = listSum nonFac (fun _ => 0) := by
        apply listSum_congr
        intro u hu
        simp only [nonFac, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hu
        exact fVal_eq_zero_of_not_factor hql hu.2
      rw [h0, listSum_const]; omega
    have hsplit : listSum extAll (fVal phi hl) =
        listSum (Fw phi hl (n + 1)) (fVal phi hl) + listSum nonFac (fVal phi hl) := by
      apply listSum_union_disjoint (Fw_nodup phi hl (n + 1))
        (nodup_filter hext_nd _) hext_nd
      . intro u hu hnf
        have hfac := ((mem_Fw_iff phi hl (n + 1) u).mp hu).2
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hnf
        exact hnf.2 hfac
      . intro u
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
        constructor
        . intro hu
          by_cases hfac : IsFactorOf u (omegaOf phi hl)
          . apply Or.inl
            rw [mem_Fw_iff]
            have hulen : u.length = n + 1 := by
              simp only [extAll, ext0, ext1, List.mem_append, List.mem_map] at hu
              cases hu with
              | inl h0 =>
                cases h0 with
                | intro v hv =>
                  have hvl := ((mem_Fw_iff phi hl n v).mp hv.1).1
                  rw [<- hv.2]; simp [hvl]
              | inr h1 =>
                cases h1 with
                | intro v hv =>
                  have hvl := ((mem_Fw_iff phi hl n v).mp hv.1).1
                  rw [<- hv.2]; simp [hvl]
            exact And.intro hulen hfac
          . exact Or.inr (And.intro hu hfac)
        . intro h
          cases h with
          | inl hf =>
            have hfw := (mem_Fw_iff phi hl (n + 1) u).mp hf
            cases hfw.2 with
            | intro m hm =>
              rw [hfw.1] at hm
              let v := factor (omegaOf phi hl) m n
              have hv_len : v.length = n := factor_length _ m n
              have hv_fw : Membership.mem (Fw phi hl n) v := by
                rw [mem_Fw_iff]
                exact And.intro hv_len (Exists.intro m (by rw [hv_len]))
              have hsp : u = v ++ [omegaOf phi hl (m + n)] := by
                rw [<- hm]
                have := factor_append (omegaOf phi hl) m n 1
                simpa [factor, v] using this
              simp only [extAll, ext0, ext1, List.mem_append, List.mem_map]
              cases fin2_cases (omegaOf phi hl (m + n)) with
              | inl hb0 =>
                exact Or.inl (Exists.intro v (And.intro hv_fw (by rw [hsp, hb0])))
              | inr hb1 =>
                exact Or.inr (Exists.intro v (And.intro hv_fw (by rw [hsp, hb1])))
          | inr hnf => exact hnf.1
    unfold chiVal
    have hext_sum : listSum extAll (fVal phi hl) =
        listSum (Fw phi hl n) (fun v => fVal phi hl (v ++ [b0]) + fVal phi hl (v ++ [b1])) := by
      simp only [extAll, ext0, ext1, listSum_append, listSum_map, listSum_add]
    omega
  rw [hlam, halpha, hchi, <- listSum_add]
  exact listSum_congr (fun v _ => Uv_length_add_gVal phi hl v)

/-- Subtraction form of the global counting identity: `lambda(n + 1) = chi(n + 1) - alpha(n)`. -/
theorem lambdaVal_eq_chi_sub_alpha {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) (n : Nat) :
    lambdaVal phi hl (n + 1) = chiVal phi hl (n + 1) - alphaVal phi hl n := by
  have h := lambda_add_alpha_eq_chi hql n
  omega

/-! ## Section 2: Special-Word Sets `K_v`, `T_v`, `R_v`, `beta(n)`, and Lemmas 13-18 -/

/-- First letter of a word (defaulting to `b0` on the empty word). -/
def firstBit (v : List (Fin 2)) : Fin 2 := v.headD b0

/-- Bit opposite to `firstBit v`. -/
def otherBit (v : List (Fin 2)) : Fin 2 := flipBit (firstBit v)

/-- For any nonempty word `v`, `v[0] = firstBit v`. -/
theorem firstBit_eq_getElem_zero {v : List (Fin 2)} (hv : 1 <= v.length) :
    v[0]'(by omega) = firstBit v := by
  cases v with
  | nil => simp at hv
  | cons a as => rfl

/-- If `a != firstBit v` for nonempty `v`, then `v ++ [a]` generates no conjugate permutations. -/
theorem not_conjugate_in_Hu_otherBit {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {v : List (Fin 2)} (hv : 1 <= v.length)
    {a : Fin 2} (ha : Ne a (firstBit v)) {p q : List Nat}
    (hp : Membership.mem (Hu phi hl (v ++ [a])) p)
    (hq : Membership.mem (Hu phi hl (v ++ [a])) q) :
    Not (IsConjugate p q) := by
  cases (mem_Hu_iff hql (v ++ [a]) p).mp hp with
  | intro m1 hm1 =>
    cases (mem_Hu_iff hql (v ++ [a]) q).mp hq with
    | intro m2 hm2 =>
      rw [<- hm1.2, <- hm2.2]
      have hlen : (v ++ [a]).length = v.length + 1 := by simp
      have h1 : factor (omegaOf phi hl) m1 (v.length + 1) = v ++ [a] := by
        rw [<- hlen]; exact hm1.1
      have h2 : factor (omegaOf phi hl) m2 (v.length + 1) = v ++ [a] := by
        rw [<- hlen]; exact hm2.1
      have hsn := (factor_snoc_iff (omegaOf phi hl) m1 v a).mp h1
      have h0 : omegaOf phi hl m1 = firstBit v := by
        have hg : (factor (omegaOf phi hl) m1 v.length)[0]'(by rw [factor_length]; omega) =
            v[0]'(by omega) := list_getElem_of_eq hsn.1 0 _ _
        rw [factor_getElem, Nat.add_zero, firstBit_eq_getElem_zero hv] at hg
        exact hg
      have hdiff : Ne (omegaOf phi hl m1) (omegaOf phi hl (m1 + ((v ++ [a]).length - 1))) := by
        rw [h0, hlen]; simp only [Nat.add_sub_cancel]; rw [hsn.2]; exact ha.symm
      exact not_conjugate_of_distinct_ends hql (by omega) (hm1.1.trans hm2.1.symm) hdiff

/-- Non-conjugate permutations of `va` also generated by `vb`, where `a = firstBit v` (`K_v`). -/
noncomputable def Kv {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2)) :
    List (List Nat) :=
  (Mu phi hl (v ++ [firstBit v])).filter fun p =>
    decide (Membership.mem (Hu phi hl (v ++ [otherBit v])) p)

/-- Non-conjugate permutations of `va` having a conjugate in `H_{vb}` (`T_v`). -/
noncomputable def Tv {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2)) :
    List (List Nat) :=
  letI := Classical.propDecidable
  (Mu phi hl (v ++ [firstBit v])).filter fun p =>
    decide (HasConjIn (Hu phi hl (v ++ [otherBit v])) p)

/-- Conjugate-bearing permutations of `va` also generated by `vb` (`R_v`). -/
noncomputable def Rv {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2)) :
    List (List Nat) :=
  (Cu phi hl (v ++ [firstBit v])).filter fun p =>
    decide (Membership.mem (Hu phi hl (v ++ [otherBit v])) p)

/-- `k_v = |K_v|`. -/
noncomputable def kVal {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2)) :
    Nat := (Kv phi hl v).length

/-- `t_v = |T_v|`. -/
noncomputable def tVal {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2)) :
    Nat := (Tv phi hl v).length

/-- `r_v = |R_v|`. -/
noncomputable def rVal {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2)) :
    Nat := (Rv phi hl v).length

/-- `beta(n) = sum_{v in B(n)} (k_v + t_v + r_v)` (Valyuzhenich 2014, p. 112). -/
noncomputable def betaVal {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (n : Nat) : Nat :=
  listSum (Bw phi hl n) (fun v => kVal phi hl v + tVal phi hl v + rVal phi hl v)

/-- `Kv phi hl v` is duplicate-free. -/
theorem Kv_nodup {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2)) :
    (Kv phi hl v).Nodup := nodup_filter (Mu_nodup phi hl _) _

/-- `Tv phi hl v` is duplicate-free. -/
theorem Tv_nodup {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2)) :
    (Tv phi hl v).Nodup := nodup_filter (Mu_nodup phi hl _) _

/-- `Rv phi hl v` is duplicate-free. -/
theorem Rv_nodup {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2)) :
    (Rv phi hl v).Nodup := nodup_filter (Cu_nodup phi hl _) _

/-- Membership in `Kv phi hl v`. -/
theorem mem_Kv_iff {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2))
    (p : List Nat) :
    Membership.mem (Kv phi hl v) p <->
      Membership.mem (Mu phi hl (v ++ [firstBit v])) p /\
      Membership.mem (Hu phi hl (v ++ [otherBit v])) p := by
  simp only [Kv, List.mem_filter, decide_eq_true_eq]

/-- Membership in `Tv phi hl v`. -/
theorem mem_Tv_iff {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2))
    (p : List Nat) :
    Membership.mem (Tv phi hl v) p <->
      Membership.mem (Mu phi hl (v ++ [firstBit v])) p /\
      HasConjIn (Hu phi hl (v ++ [otherBit v])) p := by
  classical
  simp only [Tv, List.mem_filter, decide_eq_true_eq]

/-- Membership in `Rv phi hl v`. -/
theorem mem_Rv_iff {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2))
    (p : List Nat) :
    Membership.mem (Rv phi hl v) p <->
      Membership.mem (Cu phi hl (v ++ [firstBit v])) p /\
      Membership.mem (Hu phi hl (v ++ [otherBit v])) p := by
  simp only [Rv, List.mem_filter, decide_eq_true_eq]

/-- Order-independent characterization of `gVal`: for any bit `a`, `g(v) = |H_{va} cap H_{v(1-a)}|`. -/
theorem gVal_eq_inter_length {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l)
    (v : List (Fin 2)) (a : Fin 2) :
    gVal phi hl v =
      ((Hu phi hl (v ++ [a])).filter fun p =>
        decide (Membership.mem (Hu phi hl (v ++ [flipBit a])) p)).length := by
  unfold gVal
  apply nodup_length_eq_of_mem_iff (Gv_nodup phi hl v)
    (nodup_filter (Hu_nodup phi hl (v ++ [a])) _)
  intro p
  simp only [mem_Gv_iff, List.mem_filter, decide_eq_true_eq]
  cases fin2_cases a with
  | inl ha => rw [ha, flipBit_b0]
  | inr ha =>
    rw [ha, flipBit_b1]
    exact Iff.intro (fun h => And.intro h.2 h.1) (fun h => And.intro h.2 h.1)

/-- Partition identity `g(v) = k_v + r_v` for every word `v`. -/
theorem gVal_eq_kVal_add_rVal {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l)
    (v : List (Fin 2)) :
    gVal phi hl v = kVal phi hl v + rVal phi hl v := by
  rw [gVal_eq_inter_length phi hl v (firstBit v)]
  unfold kVal rVal
  apply nodup_length_union_disjoint (Kv_nodup phi hl v) (Rv_nodup phi hl v)
    (nodup_filter (Hu_nodup phi hl (v ++ [firstBit v])) _)
  . intro p hkv hrv
    have hm := ((mem_Mu_iff phi hl _ p).mp ((mem_Kv_iff phi hl v p).mp hkv).1).2
    have hc := ((mem_Cu_iff phi hl _ p).mp ((mem_Rv_iff phi hl v p).mp hrv).1).2
    exact hm hc
  . intro p
    simp only [List.mem_filter, decide_eq_true_eq, mem_Kv_iff, mem_Rv_iff,
      mem_Mu_iff, mem_Cu_iff, otherBit]
    constructor
    . intro h
      by_cases hc : HasConjIn (Hu phi hl (v ++ [firstBit v])) p
      . exact Or.inr (And.intro (And.intro h.1 hc) h.2)
      . exact Or.inl (And.intro (And.intro h.1 hc) h.2)
    . intro h
      cases h with
      | inl hk => exact And.intro hk.1.1 hk.2
      | inr hr => exact And.intro hr.1.1 hr.2

/-- Pairwise disjointness and conjugate-freeness of `K_v ++ T_v ++ R_v` for any nonempty `v`. -/
theorem KTR_disjoint_and_conjFree {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {v : List (Fin 2)} (hv : 1 <= v.length) :
    let KTR := Kv phi hl v ++ Tv phi hl v ++ Rv phi hl v
    KTR.Nodup /\
    KTR.length = kVal phi hl v + tVal phi hl v + rVal phi hl v /\
    (forall p, Membership.mem KTR p -> Membership.mem (Hu phi hl (v ++ [firstBit v])) p) /\
    (forall p q, Membership.mem KTR p -> Membership.mem KTR q -> Not (IsConjugate p q)) := by
  have hkt_disj : forall p, Membership.mem (Kv phi hl v) p -> Not (Membership.mem (Tv phi hl v) p) := by
    intro p hkv htv
    have hmem := ((mem_Kv_iff phi hl v p).mp hkv).2
    cases ((mem_Tv_iff phi hl v p).mp htv).2 with
    | intro q hq =>
      exact not_conjugate_in_Hu_otherBit hql hv (flipBit_ne (firstBit v)) hmem hq.1 hq.2
  have hkt_nd : (Kv phi hl v ++ Tv phi hl v).Nodup :=
    nodup_append_of_disjoint (Kv_nodup phi hl v) (Tv_nodup phi hl v) hkt_disj
  have hktr_nd : (Kv phi hl v ++ Tv phi hl v ++ Rv phi hl v).Nodup := by
    refine nodup_append_of_disjoint hkt_nd (Rv_nodup phi hl v) ?_
    intro p hkt hrv
    have hc := ((mem_Cu_iff phi hl _ p).mp ((mem_Rv_iff phi hl v p).mp hrv).1).2
    rw [List.mem_append] at hkt
    cases hkt with
    | inl hk => exact ((mem_Mu_iff phi hl _ p).mp ((mem_Kv_iff phi hl v p).mp hk).1).2 hc
    | inr ht => exact ((mem_Mu_iff phi hl _ p).mp ((mem_Tv_iff phi hl v p).mp ht).1).2 hc
  have hsub : forall p, Membership.mem (Kv phi hl v ++ Tv phi hl v ++ Rv phi hl v) p ->
      Membership.mem (Hu phi hl (v ++ [firstBit v])) p := by
    intro p hp
    simp only [List.mem_append] at hp
    cases hp with
    | inl hkt =>
      cases hkt with
      | inl hk => exact ((mem_Mu_iff phi hl _ p).mp ((mem_Kv_iff phi hl v p).mp hk).1).1
      | inr ht => exact ((mem_Mu_iff phi hl _ p).mp ((mem_Tv_iff phi hl v p).mp ht).1).1
    | inr hr => exact ((mem_Cu_iff phi hl _ p).mp ((mem_Rv_iff phi hl v p).mp hr).1).1
  refine And.intro hktr_nd (And.intro ?_ (And.intro hsub ?_))
  . simp only [List.length_append, kVal, tVal, rVal]
  . intro p q hp hq hc
    have hq_hu := hsub q hq
    have hp_hu := hsub p hp
    simp only [List.mem_append] at hp hq
    cases hp with
    | inl hkt =>
      cases hkt with
      | inl hk =>
        exact ((mem_Mu_iff phi hl _ p).mp ((mem_Kv_iff phi hl v p).mp hk).1).2
          (Exists.intro q (And.intro hq_hu hc))
      | inr ht =>
        exact ((mem_Mu_iff phi hl _ p).mp ((mem_Tv_iff phi hl v p).mp ht).1).2
          (Exists.intro q (And.intro hq_hu hc))
    | inr hrp =>
      cases hq with
      | inl hkt =>
        cases hkt with
        | inl hk =>
          exact ((mem_Mu_iff phi hl _ q).mp ((mem_Kv_iff phi hl v q).mp hk).1).2
            (Exists.intro p (And.intro hp_hu (isConjugate_symm hc)))
        | inr ht =>
          exact ((mem_Mu_iff phi hl _ q).mp ((mem_Tv_iff phi hl v q).mp ht).1).2
            (Exists.intro p (And.intro hp_hu (isConjugate_symm hc)))
      | inr hrq =>
        exact not_conjugate_in_Hu_otherBit hql hv (flipBit_ne (firstBit v))
          ((mem_Rv_iff phi hl v p).mp hrp).2 ((mem_Rv_iff phi hl v q).mp hrq).2 hc

/-- Extending a right-aligned block slice `sliceBlock phi v' i 0` by one bit `a` yields
`sliceBlock phi (v' ++ [a]) i (l - 1)` for any `phi in Q_l`. -/
theorem sliceBlock_snoc_right_zero {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) (v' : List (Fin 2)) (i : Nat) (hi : i < l) (hv' : 1 <= v'.length)
    (a : Fin 2) :
    sliceBlock phi v' i 0 ++ [a] = sliceBlock phi (v' ++ [a]) i (l - 1) := by
  have hv'l : l <= v'.length * l := l_le_mul_pos hv'
  have h1len : (sliceBlock phi v' i 0).length = v'.length * l - i := by
    have := sliceBlock_length phi v' i 0 (by omega)
    omega
  have h2len : (sliceBlock phi (v' ++ [a]) i (l - 1)).length = v'.length * l - i + 1 := by
    have hle : i + (l - 1) <= (v' ++ [a]).length * l := by
      simp only [List.length_append, List.length_singleton, succ_mul_eq]; omega
    have := sliceBlock_length phi (v' ++ [a]) i (l - 1) hle
    simp only [List.length_append, List.length_singleton, succ_mul_eq] at this
    omega
  apply List.ext_getElem
  . simp [h1len, h2len]
  . intro t ht1 ht2
    have hlt_app : t < (v'.length * l - i) + 1 := by simp [h1len] at ht1; omega
    have hget_rhs : (sliceBlock phi (v' ++ [a]) i (l - 1))[t]'ht2 =
        (applyWord phi (v' ++ [a]))[i + t]'(by
          rw [applyWord_length]; simp only [List.length_append, List.length_singleton, succ_mul_eq]; omega) := by
      simp only [sliceBlock, List.getElem_take, List.getElem_drop]
    rw [hget_rhs]
    by_cases htv : t < (sliceBlock phi v' i 0).length
    . rw [List.getElem_append_left htv]
      have hget_lhs : (sliceBlock phi v' i 0)[t]'htv =
          (applyWord phi v')[i + t]'(by rw [applyWord_length]; omega) := by
        simp only [sliceBlock, List.getElem_take, List.getElem_drop]
      rw [hget_lhs]
      have hap : applyWord phi (v' ++ [a]) = applyWord phi v' ++ block phi a := by
        rw [applyWord_append, applyWord_singleton]
      have hlt_v : i + t < (applyWord phi v').length := by rw [applyWord_length]; omega
      have heq := list_getElem_of_eq hap (i + t)
        (by rw [applyWord_length]; simp only [List.length_append, List.length_singleton, succ_mul_eq]; omega)
        (by rw [List.length_append, applyWord_length, block_length]; omega)
      rw [heq, List.getElem_append_left hlt_v]
    . have hteq : t = v'.length * l - i := by omega
      rw [List.getElem_append_right (by omega)]
      have hidx0 : t - (sliceBlock phi v' i 0).length = 0 := by omega
      simp only [hidx0, List.getElem_singleton]
      have hap : applyWord phi (v' ++ [a]) = applyWord phi v' ++ block phi a := by
        rw [applyWord_append, applyWord_singleton]
      have heq := list_getElem_of_eq hap (i + t)
        (by rw [applyWord_length]; simp only [List.length_append, List.length_singleton, succ_mul_eq]; omega)
        (by rw [List.length_append, applyWord_length, block_length]; omega)
      rw [heq, List.getElem_append_right (by rw [applyWord_length]; omega)]
      have hsub : i + t - (applyWord phi v').length = 0 := by rw [applyWord_length]; omega
      have hbl : (block phi a)[i + t - (applyWord phi v').length]'(by rw [block_length]; omega) =
          (block phi a)[0]'(by rw [block_length]; omega) := list_getElem_congr hsub _ _
      rw [hbl, block_getElem]
      exact (ql_starts_with hql a).symm

/-- Symmetric form of Lemma 5 for any opposing extension pair `(a, flipBit a)`. -/
theorem lemma5_special_last_rel_symm {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {m1 m2 n : Nat} (hn : l * l <= n)
    (heq : factor (omegaOf phi hl) m1 n = factor (omegaOf phi hl) m2 n)
    {a : Fin 2} (ha1 : omegaOf phi hl (m1 + n) = a)
    (ha2 : omegaOf phi hl (m2 + n) = flipBit a) :
    let w := omegaOf phi hl
    let m1' := ancStart l m1
    let m2' := ancStart l m2
    let k := ancLen l m1 n
    m1 % l = m2 % l /\ ancLen l m2 n = k /\ ancRight l m1 n = 0 /\ ancRight l m2 n = 0 /\
    ancLen l m1 (n + 1) = k + 1 /\ ancLen l m2 (n + 1) = k + 1 /\
    m1 + n = (m1' + k) * l /\ m2 + n = (m2' + k) * l /\
    w (m1' + k) = a /\ w (m2' + k) = flipBit a /\
    (forall t, t < n -> Ne ((m1 + t) % l) 0 ->
      (lexLt w (m1 + t) (m1 + n) <-> lexLt w (m2 + t) (m2 + n))) /\
    (forall t, t < n -> (m1 + t) % l = 0 ->
      let t' := (m1 + t) / l - m1'
      t' < k /\ m1 + t = (m1' + t') * l /\ m2 + t = (m2' + t') * l /\
      (lexLt w (m1 + t) (m1 + n) <-> lexLt w (m1' + t') (m1' + k)) /\
      (lexLt w (m2 + t) (m2 + n) <-> lexLt w (m2' + t') (m2' + k))) := by
  have hmod : m1 % l = m2 % l := prop3_strengthened_mod_eq hql hn heq
  have hsame := same_ancestor_of_mod_eq hql.marked hql.prol
    (Nat.le_trans (sq_ge_l hl) hn) hmod heq
  have hlen_eq : ancLen l m2 n = ancLen l m1 n := hsame.1.symm
  have hdiff : Ne (omegaOf phi hl (m1 + n)) (omegaOf phi hl (m2 + n)) := by
    rw [ha1, ha2]; exact (flipBit_ne a).symm
  have hral := special_right_aligned hql hn heq hdiff
  cases fin2_cases a with
  | inl ha0 =>
    rw [ha0] at ha1; rw [ha0, flipBit_b0] at ha2
    have h5 := lemma5_special_last_rel hql hn heq ha1 ha2
    have h1al : ancLen l m1 (n + 1) = ancLen l m1 n + 1 := by
      have hdiv : (m1 + n) / l = ancStart l m1 + ancLen l m1 n := by
        rw [h5.1, Nat.mul_div_cancel _ (by omega)]
      have hsub : m1 + (n + 1) - 1 = m1 + n := by omega
      unfold ancLen ancStart at *; rw [hsub, hdiv]; omega
    have h2al : ancLen l m2 (n + 1) = ancLen l m1 n + 1 := by
      have hdiv : (m2 + n) / l = ancStart l m2 + ancLen l m1 n := by
        rw [h5.2.1, Nat.mul_div_cancel _ (by omega)]
      have hsub : m2 + (n + 1) - 1 = m2 + n := by omega
      unfold ancLen ancStart at *; rw [hsub, hdiv]; omega
    rw [ha0, flipBit_b0]
    exact And.intro hmod (And.intro hlen_eq (And.intro hral.2.2.1 (And.intro hral.2.2.2
      (And.intro h1al (And.intro h2al h5)))))
  | inr ha1' =>
    rw [ha1'] at ha1; rw [ha1', flipBit_b1] at ha2
    have h5 := lemma5_special_last_rel hql hn heq.symm ha2 ha1
    have h1al : ancLen l m1 (n + 1) = ancLen l m1 n + 1 := by
      have he1 : m1 + n = (ancStart l m1 + ancLen l m1 n) * l := by
        rw [<- hlen_eq]; exact h5.2.1
      have hdiv : (m1 + n) / l = ancStart l m1 + ancLen l m1 n := by
        rw [he1, Nat.mul_div_cancel _ (by omega)]
      have hsub : m1 + (n + 1) - 1 = m1 + n := by omega
      unfold ancLen ancStart at *; rw [hsub, hdiv]; omega
    have h2al : ancLen l m2 (n + 1) = ancLen l m1 n + 1 := by
      have he2 : m2 + n = (ancStart l m2 + ancLen l m1 n) * l := by
        rw [<- hlen_eq]; exact h5.1
      have hdiv : (m2 + n) / l = ancStart l m2 + ancLen l m1 n := by
        rw [he2, Nat.mul_div_cancel _ (by omega)]
      have hsub : m2 + (n + 1) - 1 = m2 + n := by omega
      unfold ancLen ancStart at *; rw [hsub, hdiv]; omega
    rw [ha1', flipBit_b1]
    refine And.intro hmod (And.intro hlen_eq (And.intro hral.2.2.1 (And.intro hral.2.2.2
      (And.intro h1al (And.intro h2al (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
        (And.intro ?_ ?_))))))))))
    . rw [<- hlen_eq]; exact h5.2.1
    . rw [<- hlen_eq]; exact h5.1
    . rw [<- hlen_eq]; exact h5.2.2.2.1
    . rw [<- hlen_eq]; exact h5.2.2.1
    . intro t ht hne
      have hmodt : (m2 + t) % l = (m1 + t) % l := by
        rw [Nat.add_mod, <- hmod, <- Nat.add_mod]
      exact (h5.2.2.2.2.1 t ht (by rw [hmodt]; exact hne)).symm
    . intro t ht h0
      have hmodt : (m2 + t) % l = 0 := by
        rw [Nat.add_mod, <- hmod, <- Nat.add_mod]; exact h0
      have hr := h5.2.2.2.2.2 t ht hmodt
      have ht'eq : (m2 + t) / l - ancStart l m2 = (m1 + t) / l - ancStart l m1 :=
        sub_div_eq_of_mod_eq (by omega) hmod.symm
      dsimp only at hr |-
      rw [ht'eq, hlen_eq] at hr
      exact And.intro hr.1 (And.intro hr.2.2.1 (And.intro hr.2.1
        (And.intro hr.2.2.2.2 hr.2.2.2.1)))

/-- Unique interpretation theorem for right-special words of length `>= l^2`: `v` has unique
interpretation `<v', i, 0>` with `v'` special, `v ++ [a]` has interpretation `<v' ++ [a], i, l - 1>`,
and `i = 0` preserves the first letter. -/
theorem special_unique_interp {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {v : List (Fin 2)} (hn : l * l <= v.length)
    (hsp : IsSpecialWord phi hl v) :
    Exists fun v' => Exists fun i =>
      IsInterpOn phi hl v v' i 0 /\
      IsSpecialWord phi hl v' /\
      l <= v'.length /\
      (forall a : Fin 2, IsInterpOn phi hl (v ++ [a]) (v' ++ [a]) i (l - 1)) /\
      (i = 0 -> firstBit v = firstBit v') := by
  cases hsp.1 with
  | intro m1 hm1 =>
    cases hsp.2 with
    | intro m2 hm2 =>
      simp only [List.length_append, List.length_singleton] at hm1 hm2
      have hs1 := (factor_snoc_iff (omegaOf phi hl) m1 v b0).mp hm1
      have hs2 := (factor_snoc_iff (omegaOf phi hl) m2 v b1).mp hm2
      have hfeq : factor (omegaOf phi hl) m1 v.length = factor (omegaOf phi hl) m2 v.length :=
        hs1.1.trans hs2.1.symm
      have h5 := lemma5_special_last_rel_symm hql hn hfeq hs1.2 (by rw [flipBit_b0]; exact hs2.2)
      let i := ancOffset l m1
      let k := ancLen l m1 v.length
      let v' := factor (omegaOf phi hl) (ancStart l m1) k
      have hn_ge4 : 4 <= v.length := Nat.le_trans (sq_ge_four hl) hn
      have hint_v : IsInterpOn phi hl v v' i 0 := by
        have ho := occ_isInterpOn (hl := hl) hql.prol m1 v.length (by omega)
        rw [hs1.1, h5.2.2.1] at ho
        exact ho
      have hv'len : v'.length = k := factor_length _ _ _
      have hv'ge : l <= v'.length := l_le_of_sq_add hl hn (by have := hint_v.2.2.2.1; omega)
      have hsame := same_ancestor_of_mod_eq hql.marked hql.prol
        (Nat.le_trans (sq_ge_l hl) hn) h5.1 hfeq
      have hv'm2 : factor (omegaOf phi hl) (ancStart l m2) k = v' := by
        dsimp only [k]; rw [<- h5.2.1]; exact hsame.2.2.symm
      have hsp' : IsSpecialWord phi hl v' := by
        constructor
        . refine Exists.intro (ancStart l m1) ?_
          simp only [List.length_append, List.length_singleton]
          exact (factor_snoc_iff (omegaOf phi hl) (ancStart l m1) v' b0).mpr
            (And.intro (by rw [hv'len]) (by rw [hv'len]; exact h5.2.2.2.2.2.2.2.2.1))
        . refine Exists.intro (ancStart l m2) ?_
          simp only [List.length_append, List.length_singleton]
          exact (factor_snoc_iff (omegaOf phi hl) (ancStart l m2) v' b1).mpr
            (And.intro (by rw [hv'len]; exact hv'm2)
              (by rw [hv'len]; rw [flipBit_b0] at h5; exact h5.2.2.2.2.2.2.2.2.2.1))
      refine Exists.intro v' (Exists.intro i (And.intro hint_v (And.intro hsp' (And.intro hv'ge
        (And.intro ?_ ?_)))))
      . intro a
        have hfac_a : IsFactorOf (v' ++ [a]) (omegaOf phi hl) := by
          cases fin2_cases a with
          | inl ha0 => rw [ha0]; exact hsp'.1
          | inr ha1 => rw [ha1]; exact hsp'.2
        refine And.intro hfac_a (And.intro hint_v.2.1 (And.intro (by omega) (And.intro ?_ ?_)))
        . simp only [List.length_append, List.length_singleton, succ_mul_eq]
          have := hint_v.2.2.2.1; omega
        . rw [hint_v.2.2.2.2]
          exact sliceBlock_snoc_right_zero hql v' i hint_v.2.1 (by omega) a
      . intro hi0
        have hv_eq : v = applyWord phi v' := by
          have hs := hint_v.2.2.2.2
          rw [hi0] at hs
          unfold sliceBlock at hs
          simp only [List.drop_zero, Nat.sub_zero] at hs
          rw [<- applyWord_length phi v'] at hs
          simpa using hs
        have hv_pos : 1 <= v.length := by omega
        have h0v := firstBit_eq_getElem_zero hv_pos
        have h0v' := firstBit_eq_getElem_zero (by omega : 1 <= v'.length)
        rw [<- h0v, <- h0v']
        have hge : v[0]'(by omega) = (applyWord phi v')[0]'(by
            rw [applyWord_length]; have := l_le_mul_pos (l := l) (by omega : 1 <= v'.length); omega) :=
          list_getElem_of_eq hv_eq 0 _ _
        rw [hge, applyWord_getElem phi (by omega)]
        simp only [Nat.zero_div, Nat.zero_mod]
        exact ql_starts_with hql (v'[0]'(by omega))

/-- **Lemma 13 (Valyuzhenich 2014, p. 113; symmetric in `a, flipBit a`):** For special word `v`
with `|v| >= l^2`, equal ancestor permutations for `(v'a, m1')` and `(v'b, m2')` force equal child
permutations for `(va, m1)` and `(vb, m2)`. -/
theorem lemma13_special_eq {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {v : List (Fin 2)} (hn : l * l <= v.length)
    {a : Fin 2} {m1 m2 : Nat}
    (hm1 : factor (omegaOf phi hl) m1 (v.length + 1) = v ++ [a])
    (hm2 : factor (omegaOf phi hl) m2 (v.length + 1) = v ++ [flipBit a])
    (hanc_eq : permAt phi hl (ancStart l m1) (ancLen l m1 v.length + 1) =
               permAt phi hl (ancStart l m2) (ancLen l m1 v.length + 1)) :
    permAt phi hl m1 (v.length + 1) = permAt phi hl m2 (v.length + 1) := by
  have hs1 := (factor_snoc_iff (omegaOf phi hl) m1 v a).mp hm1
  have hs2 := (factor_snoc_iff (omegaOf phi hl) m2 v (flipBit a)).mp hm2
  have hfeq : factor (omegaOf phi hl) m1 v.length = factor (omegaOf phi hl) m2 v.length :=
    hs1.1.trans hs2.1.symm
  have h5 := lemma5_special_last_rel_symm hql hn hfeq hs1.2 hs2.2
  have hanc_rel := (permAt_eq_iff hql (ancStart l m1) (ancStart l m2) _).mp hanc_eq
  -- First show `permAt m1 v.length = permAt m2 v.length` via Lemma 7(1).
  have hpre_perm : permAt phi hl m1 v.length = permAt phi hl m2 v.length := by
    apply Classical.byContradiction
    intro hne
    have hanc_ne := lemma7_part1 hql hn hfeq hne
    apply hanc_ne
    rw [permAt_eq_iff hql]
    intro t' s' hts' hs'
    exact hanc_rel t' s' hts' (by omega)
  have hpre_rel := (permAt_eq_iff hql m1 m2 v.length).mp hpre_perm
  rw [permAt_eq_iff hql]
  intro t s hts hsn
  by_cases hlt : s < v.length
  . exact hpre_rel t s hts hlt
  . have hseq : s = v.length := by omega
    rw [hseq]
    by_cases hmod0 : (m1 + t) % l = 0
    . have hr := h5.2.2.2.2.2.2.2.2.2.2.2 t (by omega) hmod0
      dsimp only at hr
      exact hr.2.2.2.1.trans ((hanc_rel _ _ hr.1 (by omega)).trans hr.2.2.2.2.symm)
    . exact h5.2.2.2.2.2.2.2.2.2.2.1 t (by omega) hmod0

/-- **Lemma 14 (Valyuzhenich 2014, p. 113; symmetric in `a, flipBit a`):** If the ancestor
permutations of `(va, m1)` and `(vb, m2)` (`|v| >= l^2`) are neither equal nor conjugate, then
neither are the child permutations. -/
theorem lemma14_special_ne_nonconj {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {v : List (Fin 2)} (hn : l * l <= v.length)
    {a : Fin 2} {m1 m2 : Nat}
    (hm1 : factor (omegaOf phi hl) m1 (v.length + 1) = v ++ [a])
    (hm2 : factor (omegaOf phi hl) m2 (v.length + 1) = v ++ [flipBit a])
    (hne : Ne (permAt phi hl (ancStart l m1) (ancLen l m1 v.length + 1))
              (permAt phi hl (ancStart l m2) (ancLen l m1 v.length + 1)))
    (hnc : Not (IsConjugate (permAt phi hl (ancStart l m1) (ancLen l m1 v.length + 1))
                            (permAt phi hl (ancStart l m2) (ancLen l m1 v.length + 1)))) :
    Ne (permAt phi hl m1 (v.length + 1)) (permAt phi hl m2 (v.length + 1)) /\
    Not (IsConjugate (permAt phi hl m1 (v.length + 1)) (permAt phi hl m2 (v.length + 1))) := by
  let w := omegaOf phi hl
  let m1' := ancStart l m1
  let m2' := ancStart l m2
  let k := ancLen l m1 v.length
  have hs1 := (factor_snoc_iff w m1 v a).mp hm1
  have hs2 := (factor_snoc_iff w m2 v (flipBit a)).mp hm2
  have hfeq : factor w m1 v.length = factor w m2 v.length := hs1.1.trans hs2.1.symm
  have h5 := lemma5_special_last_rel_symm hql hn hfeq hs1.2 hs2.2
  have hk2 : 2 <= k := ancLen_ge_two_of_ge_sq hl m1 v.length hn
  -- Since ancestors are neither equal nor conjugate, some non-extreme pair `(t', s')` disagrees.
  have hnonext : Exists fun t' => Exists fun s' =>
      t' < s' /\ s' < k + 1 /\ Not (t' = 0 /\ s' = k) /\
      Not (lexLt w (m1' + t') (m1' + s') <-> lexLt w (m2' + t') (m2' + s')) := by
    apply Classical.byContradiction
    intro hall
    have hall' : forall t' s', t' < s' -> s' < k + 1 -> Not (t' = 0 /\ s' = k) ->
        (lexLt w (m1' + t') (m1' + s') <-> lexLt w (m2' + t') (m2' + s')) := by
      intro t' s' hts' hs' hne_ext
      apply Classical.byContradiction
      intro hnot
      exact hall (Exists.intro t' (Exists.intro s' (And.intro hts' (And.intro hs'
        (And.intro hne_ext hnot)))))
    by_cases hext : lexLt w (m1' + 0) (m1' + k) <-> lexLt w (m2' + 0) (m2' + k)
    . apply hne
      rw [permAt_eq_iff hql]
      intro t' s' hts' hs'
      by_cases h0k : t' = 0 /\ s' = k
      . rw [h0k.1, h0k.2]; exact hext
      . exact hall' t' s' hts' hs' h0k
    . apply hnc
      rw [permAt_isConjugate_iff hql m1' m2' (k + 1) (by omega)]
      simp only [Nat.add_sub_cancel]
      refine And.intro hall' ?_
      constructor
      . intro h1 h2; exact hext (Iff.intro (fun _ => h2) (fun _ => h1))
      . intro h2
        apply Classical.byContradiction
        intro h1
        exact hext (Iff.intro (fun x => absurd x h1) (fun x => absurd x h2))
  have hn_ge4 : 4 <= v.length := Nat.le_trans (sq_ge_four hl) hn
  -- From a disagreeing non-extreme child pair `(t, s)`, derive both `Ne` and `Not IsConjugate`.
  suffices hchild : Exists fun t => Exists fun s =>
      t < s /\ s < v.length + 1 /\ Not (t = 0 /\ s = v.length) /\
      Not (lexLt w (m1 + t) (m1 + s) <-> lexLt w (m2 + t) (m2 + s)) by
    cases hchild with
    | intro t ht =>
      cases ht with
      | intro s hs =>
        constructor
        . intro heq
          exact hs.2.2.2 (((permAt_eq_iff hql m1 m2 (v.length + 1)).mp heq) t s hs.1 hs.2.1)
        . intro hc
          have hci := (permAt_isConjugate_iff hql m1 m2 (v.length + 1) (by omega)).mp hc
          simp only [Nat.add_sub_cancel] at hci
          exact hs.2.2.2 (hci.1 t s hs.1 hs.2.1 hs.2.2.1)
  cases hnonext with
  | intro t' ht' =>
    cases ht' with
    | intro s' hs' =>
      by_cases hs_lt : s' < k
      . -- Case 1: `s' < k`, so `permAt m1' k != permAt m2' k`; Lemma 7(3/4/6) separates `v`.
        have hanc_k_ne : Ne (permAt phi hl m1' k) (permAt phi hl m2' k) := by
          intro heq_k
          exact hs'.2.2.2 (((permAt_eq_iff hql m1' m2' k).mp heq_k) t' s' hs'.1 hs_lt)
        have hv_ne : Ne (permAt phi hl m1 v.length) (permAt phi hl m2 v.length) := by
          by_cases hc_k : IsConjugate (permAt phi hl m1' k) (permAt phi hl m2' k)
          . have hmul := ancLen_mul_eq hl m1 v.length (by omega)
            have hge : (k - 1) * l + 1 <= v.length := by
              have hof : ancOffset l m1 < l := Nat.mod_lt m1 (by omega)
              have hr0 : ancRight l m1 v.length = 0 := h5.2.2.1
              have hkm : (k - 1) * l + l = k * l := by
                have h1 := succ_mul_eq (k - 1) l
                have hk1 : k - 1 + 1 = k := by omega
                rw [hk1] at h1; exact h1.symm
              dsimp only [k] at *
              omega
            by_cases hbe : v.length = (k - 1) * l + 1
            . exact isConjugate_ne (lemma7_part4 hql hn hfeq hbe hc_k)
            . exact lemma7_part6 hql hn hfeq (by dsimp only [k] at hge hbe; omega) hc_k
          . exact (lemma7_part3 hql hn hfeq hanc_k_ne hc_k).1
        apply Classical.byContradiction
        intro hno
        apply hv_ne
        rw [permAt_eq_iff hql]
        intro t s hts hsn
        apply Classical.byContradiction
        intro hnot
        exact hno (Exists.intro t (Exists.intro s (And.intro hts (And.intro (by omega)
          (And.intro (fun h => by omega) hnot)))))
      . -- Case 2: `s' = k` and `0 < t' < k`; lift via Lemma 5 to non-extreme `(t, v.length)`.
        have hsk : s' = k := by omega
        have ht'pos : 1 <= t' := by
          have := hs'.2.2.1; omega
        let t := (m1' + t') * l - m1
        have hm1_lt : m1 < (m1' + t') * l := by
          have hd := div_mul_add_mod m1 l
          have hmod_lt : m1 % l < l := Nat.mod_lt m1 (by omega)
          have ht'l : l <= t' * l := l_le_mul_pos ht'pos
          rw [Nat.add_mul]; unfold m1' ancStart; omega
        have hm1_le : m1 <= (m1' + t') * l := by omega
        have ht_pos : 1 <= t := by unfold t; omega
        have ht_lt : t < v.length := by
          have he1 : m1 + v.length = (m1' + k) * l := h5.2.2.2.2.2.2.1
          have ht_add : m1 + t = (m1' + t') * l := by omega
          have hltm : (m1' + t') * l < (m1' + k) * l :=
            Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          omega
        have hmod0 : (m1 + t) % l = 0 := by
          have ht_add : m1 + t = (m1' + t') * l := by omega
          rw [ht_add, Nat.mul_mod_left]
        have hr := h5.2.2.2.2.2.2.2.2.2.2.2 t ht_lt hmod0
        have ht'eq : (m1 + t) / l - m1' = t' := by
          have ht_add : m1 + t = (m1' + t') * l := by omega
          rw [ht_add, Nat.mul_div_cancel _ (by omega)]; omega
        dsimp only at hr
        rw [ht'eq] at hr
        refine Exists.intro t (Exists.intro v.length
          (And.intro ht_lt (And.intro (by omega) (And.intro (fun h => by omega) ?_))))
        intro hiff
        rw [hsk] at hs'
        exact hs'.2.2.2 (hr.2.2.2.1.symm.trans (hiff.trans hr.2.2.2.2))

/-- **Lemma 15 (Valyuzhenich 2014, p. 114; symmetric in `a, flipBit a`):** Complete conjugacy
transfer between ancestor occurrences `(v'a, m1')`, `(v'b, m2')` and child occurrences `(va, m1)`,
`(vb, m2)` for `|v| >= l^2`. -/
theorem lemma15_special_conj {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {v : List (Fin 2)} (hn : l * l <= v.length)
    {a : Fin 2} {m1 m2 : Nat}
    (hm1 : factor (omegaOf phi hl) m1 (v.length + 1) = v ++ [a])
    (hm2 : factor (omegaOf phi hl) m2 (v.length + 1) = v ++ [flipBit a]) :
    let m1' := ancStart l m1
    let m2' := ancStart l m2
    let k := ancLen l m1 v.length
    (IsConjugate (permAt phi hl m1' (k + 1)) (permAt phi hl m2' (k + 1)) ->
      v.length = k * l ->
      IsConjugate (permAt phi hl m1 (v.length + 1)) (permAt phi hl m2 (v.length + 1))) /\
    (IsConjugate (permAt phi hl m1 (v.length + 1)) (permAt phi hl m2 (v.length + 1)) ->
      IsConjugate (permAt phi hl m1' (k + 1)) (permAt phi hl m2' (k + 1)) /\
      v.length = k * l) /\
    (IsConjugate (permAt phi hl m1' (k + 1)) (permAt phi hl m2' (k + 1)) ->
      v.length < k * l ->
      permAt phi hl m1 (v.length + 1) = permAt phi hl m2 (v.length + 1)) := by
  let w := omegaOf phi hl
  let m1' := ancStart l m1
  let m2' := ancStart l m2
  let k := ancLen l m1 v.length
  have hs1 := (factor_snoc_iff w m1 v a).mp hm1
  have hs2 := (factor_snoc_iff w m2 v (flipBit a)).mp hm2
  have hfeq : factor w m1 v.length = factor w m2 v.length := hs1.1.trans hs2.1.symm
  have h5 := lemma5_special_last_rel_symm hql hn hfeq hs1.2 hs2.2
  have hn_ge4 : 4 <= v.length := Nat.le_trans (sq_ge_four hl) hn
  have hk2 : 2 <= k := ancLen_ge_two_of_ge_sq hl m1 v.length hn
  have hmul : k * l = v.length + m1 % l := by
    have := ancLen_mul_eq hl m1 v.length (by omega)
    have hr0 : ancRight l m1 v.length = 0 := h5.2.2.1
    dsimp only [k, ancOffset] at *
    omega
  -- Shared helper for Parts 1 and 3: given ancestor conjugacy, all non-extreme pairs agree.
  have hnonext_agree :
      IsConjugate (permAt phi hl m1' (k + 1)) (permAt phi hl m2' (k + 1)) ->
      forall t s, t < s -> s < v.length + 1 -> Not (t = 0 /\ s = v.length) ->
        (lexLt w (m1 + t) (m1 + s) <-> lexLt w (m2 + t) (m2 + s)) := by
    intro hc
    have hci := (permAt_isConjugate_iff hql m1' m2' (k + 1) (by omega)).mp hc
    simp only [Nat.add_sub_cancel] at hci
    have hpre_perm : permAt phi hl m1 v.length = permAt phi hl m2 v.length := by
      apply Classical.byContradiction
      intro hne
      apply lemma7_part1 hql hn hfeq hne
      rw [permAt_eq_iff hql]
      intro t' s' hts' hs'
      exact hci.1 t' s' hts' (by omega) (fun h => by omega)
    have hpre_rel := (permAt_eq_iff hql m1 m2 v.length).mp hpre_perm
    intro t s hts hsn hne_ext
    by_cases hlt : s < v.length
    . exact hpre_rel t s hts hlt
    . have hseq : s = v.length := by omega
      have ht_pos : 1 <= t := by omega
      rw [hseq]
      by_cases hmod0 : (m1 + t) % l = 0
      . have hr := h5.2.2.2.2.2.2.2.2.2.2.2 t (by omega) hmod0
        dsimp only at hr
        have ht'_pos : 1 <= (m1 + t) / l - m1' := by
          have hd := div_mul_add_mod m1 l
          have h1 := hr.2.1
          have hgt : m1' * l < (m1' + ((m1 + t) / l - m1')) * l := by
            unfold m1' ancStart at *; omega
          have hlt' : m1' < m1' + ((m1 + t) / l - m1') := Nat.lt_of_mul_lt_mul_right hgt
          omega
        exact hr.2.2.2.1.trans ((hci.1 _ k hr.1 (by omega) (fun h => by omega)).trans hr.2.2.2.2.symm)
      . exact h5.2.2.2.2.2.2.2.2.2.2.1 t (by omega) hmod0
  refine And.intro ?_ (And.intro ?_ ?_)
  . -- Part 1: ancestor conjugate + `v.length = k * l` -> child conjugate.
    intro hc heq_len
    have hci := (permAt_isConjugate_iff hql m1' m2' (k + 1) (by omega)).mp hc
    simp only [Nat.add_sub_cancel] at hci
    rw [permAt_isConjugate_iff hql m1 m2 (v.length + 1) (by omega)]
    simp only [Nat.add_sub_cancel]
    refine And.intro (hnonext_agree hc) ?_
    have hmod0 : (m1 + 0) % l = 0 := by
      rw [Nat.add_zero]; dsimp only [k] at heq_len hmul; omega
    have hr := h5.2.2.2.2.2.2.2.2.2.2.2 0 (by omega) hmod0
    dsimp only at hr
    have ht'0 : (m1 + 0) / l - m1' = 0 := by rw [Nat.add_zero]; unfold m1' ancStart; omega
    rw [ht'0] at hr
    exact hr.2.2.2.1.trans (hci.2.trans (not_congr hr.2.2.2.2.symm))
  . -- Part 2: child conjugate -> ancestor conjugate and `v.length = k * l`.
    intro hc
    have hci := (permAt_isConjugate_iff hql m1 m2 (v.length + 1) (by omega)).mp hc
    simp only [Nat.add_sub_cancel] at hci
    have hm1_mod0 : m1 % l = 0 := by
      apply Classical.byContradiction
      intro hne0
      have hsame := h5.2.2.2.2.2.2.2.2.2.2.1 0 (by omega) (by simpa using hne0)
      by_cases hlt : lexLt w (m1 + 0) (m1 + v.length)
      . exact (hci.2.mp hlt) (hsame.mp hlt)
      . exact hlt (hci.2.mpr (fun h2 => hlt (hsame.mpr h2)))
    have hlen_eq : v.length = k * l := by omega
    refine And.intro ?_ hlen_eq
    apply Classical.byContradiction
    intro hnc
    by_cases heq : permAt phi hl m1' (k + 1) = permAt phi hl m2' (k + 1)
    . exact isConjugate_ne hc (lemma13_special_eq hql hn hm1 hm2 heq)
    . exact (lemma14_special_ne_nonconj hql hn hm1 hm2 heq hnc).2 hc
  . -- Part 3: ancestor conjugate + `v.length < k * l` -> child equal.
    intro hc hlt_len
    rw [permAt_eq_iff hql]
    intro t s hts hsn
    by_cases hext : t = 0 /\ s = v.length
    . rw [hext.1, hext.2]
      have hne0 : Ne ((m1 + 0) % l) 0 := by
        rw [Nat.add_zero]; dsimp only [k] at hlt_len hmul; omega
      exact h5.2.2.2.2.2.2.2.2.2.2.1 0 (by omega) hne0
    . exact hnonext_agree hc t s hts hsn hext

/-- **Lemma 16 (Valyuzhenich 2014, p. 115, repaired for asymmetric first letters):** For a special
word `v` with `|v| >= l^2` and unique interpretation `<v', i, 0>` with `|v| < l * |v'|`, we have
`t_v = 0`, `r_v = 0`, and `g(v) = k_{v'} + t_{v'} + r_{v'}`. Both directions anchor at
`a' = firstBit v'` so the proof remains valid even when `firstBit v != firstBit v'`. -/
theorem lemma16_special_unaligned {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {v v' : List (Fin 2)} {i : Nat}
    (hn : l * l <= v.length) (_hsp : IsSpecialWord phi hl v)
    (hint : IsInterpOn phi hl v v' i 0) (hsp' : IsSpecialWord phi hl v')
    (hlt : v.length < v'.length * l) :
    tVal phi hl v = 0 /\ rVal phi hl v = 0 /\
    gVal phi hl v = kVal phi hl v' + tVal phi hl v' + rVal phi hl v' := by
  have hn_ge4 : 4 <= v.length := Nat.le_trans (sq_ge_four hl) hn
  have hv'_ge : l <= v'.length := l_le_of_sq_add hl hn (by have := hint.2.2.2.1; omega)
  have hint_ext : forall a : Fin 2, IsInterpOn phi hl (v ++ [a]) (v' ++ [a]) i (l - 1) := by
    intro a
    have hfa : IsFactorOf (v' ++ [a]) (omegaOf phi hl) := by
      cases fin2_cases a with | inl h0 => rw [h0]; exact hsp'.1 | inr h1 => rw [h1]; exact hsp'.2
    refine And.intro hfa (And.intro hint.2.1 (And.intro (by omega) (And.intro ?_ ?_)))
    . simp only [List.length_append, List.length_singleton, succ_mul_eq]
      have := hint.2.2.2.1; omega
    . rw [hint.2.2.2.2]; exact sliceBlock_snoc_right_zero hql v' i hint.2.1 (by omega) a
  -- Helper: any occurrence `m` of `v ++ [a]` has `ancLen l m v.length = v'.length`.
  have hanc_v : forall (a : Fin 2) (m : Nat),
      factor (omegaOf phi hl) m (v.length + 1) = v ++ [a] ->
      ancOffset l m = i /\ ancLen l m v.length = v'.length /\
      factor (omegaOf phi hl) (ancStart l m) v'.length = v' /\
      factor (omegaOf phi hl) (ancStart l m) (v'.length + 1) = v' ++ [a] := by
    intro a m hm
    have hsn := (factor_snoc_iff (omegaOf phi hl) m v a).mp hm
    have ho := occ_isInterpOn (hl := hl) hql.prol m v.length (by omega)
    rw [hsn.1] at ho
    have hu := unique_interp_of_ge_sq hql hn ho hint
    have hv'eq : factor (omegaOf phi hl) (ancStart l m) (ancLen l m v.length) = v' := hu.2.2
    have hlen_eq : ancLen l m v.length = v'.length := by
      rw [<- hv'eq, factor_length]
    have hfac_v' : factor (omegaOf phi hl) (ancStart l m) v'.length = v' := by
      rw [<- hlen_eq]; exact hv'eq
    have ha_ext : omegaOf phi hl (ancStart l m + v'.length) = a := by
      have hmul : m + v.length = (ancStart l m + v'.length) * l := by
        have hlm := ancLen_mul_eq hl m v.length (by omega)
        rw [hlen_eq, hu.2.1] at hlm
        have hd := div_mul_add_mod m l
        rw [Nat.add_mul]; unfold ancStart ancOffset at *; omega
      have hst := omegaOf_step hl hql.prol (ancStart l m + v'.length) 0 (by omega)
      simp only [Nat.add_zero] at hst
      rw [<- hmul, hsn.2, ql_starts_with hql] at hst
      exact hst.symm
    exact And.intro hu.1 (And.intro hlen_eq (And.intro hfac_v'
      ((factor_snoc_iff (omegaOf phi hl) (ancStart l m) v' a).mpr
        (And.intro hfac_v' ha_ext))))
  -- Part A: `tVal v = 0` and `rVal v = 0` via Lemma 15(2).
  have ht0 : tVal phi hl v = 0 := by
    unfold tVal
    cases htv : Tv phi hl v with
    | nil => rfl
    | cons p ps =>
      have hp := (mem_Tv_iff phi hl v p).mp (by rw [htv]; simp)
      cases hp.2 with
      | intro q hq =>
        cases (mem_Hu_iff hql _ p).mp ((mem_Mu_iff phi hl _ p).mp hp.1).1 with
        | intro m1 hm1 =>
          cases (mem_Hu_iff hql _ q).mp hq.1 with
          | intro m2 hm2 =>
            simp only [List.length_append, List.length_singleton] at hm1 hm2
            have ha1 := hanc_v (firstBit v) m1 hm1.1
            have h15 := (lemma15_special_conj hql hn hm1.1 hm2.1).2.1
              (by rw [hm1.2, hm2.2]; exact hq.2)
            rw [ha1.2.1] at h15
            omega
  have hr0 : rVal phi hl v = 0 := by
    unfold rVal
    cases hrv : Rv phi hl v with
    | nil => rfl
    | cons p ps =>
      have hp := (mem_Rv_iff phi hl v p).mp (by rw [hrv]; simp)
      cases ((mem_Cu_iff phi hl _ p).mp hp.1).2 with
      | intro q hq =>
        cases (mem_Hu_iff hql _ q).mp hq.1 with
        | intro m1 hm1 =>
          cases (mem_Hu_iff hql _ p).mp hp.2 with
          | intro m2 hm2 =>
            simp only [List.length_append, List.length_singleton] at hm1 hm2
            have ha1 := hanc_v (firstBit v) m1 hm1.1
            have h15 := (lemma15_special_conj hql hn hm1.1 hm2.1).2.1
              (by rw [hm1.2, hm2.2]; exact isConjugate_symm hq.2)
            rw [ha1.2.1] at h15
            omega
  -- Part B: anchor at `a' = firstBit v'`, `b' = otherBit v'` for both inequalities.
  let a' := firstBit v'
  let b' := otherBit v'
  let Ga' := (Hu phi hl (v ++ [a'])).filter fun p =>
    decide (Membership.mem (Hu phi hl (v ++ [b'])) p)
  have hGa'_nd : Ga'.Nodup := nodup_filter (Hu_nodup phi hl (v ++ [a'])) _
  have hGa'_len : gVal phi hl v = Ga'.length := gVal_eq_inter_length phi hl v a'
  have hua'_len : (v ++ [a']).length = v.length + 1 := by simp
  have hu'a'_len : (v' ++ [a']).length = v'.length + 1 := by simp
  -- Upper bound: `gVal v <= kVal v' + tVal v' + rVal v'` via `psiMap` + `nodup_involution_free_le`.
  have hle : gVal phi hl v <= kVal phi hl v' + tVal phi hl v' + rVal phi hl v' := by
    let f := psiMap phi hl (v ++ [a']) (v' ++ [a'])
    let S := Ga'.map f
    have hf_inj : forall p1 p2, Membership.mem Ga' p1 -> Membership.mem Ga' p2 ->
        f p1 = f p2 -> p1 = p2 := by
      intro p1 p2 hp1 hp2 heq
      simp only [Ga', List.mem_filter] at hp1 hp2
      exact psiMap_inj_on_Hu hql (by rw [hua'_len]; omega) (hint_ext a') hp1.1 hp2.1 heq
    have hS_nd : S.Nodup := nodup_map_of_inj_on hGa'_nd hf_inj
    have hS_len : S.length = gVal phi hl v := by rw [hGa'_len]; simp [S]
    -- `S` is conjugate-free by Lemma 7(5), since `|v a'| = v.length + 1 < v'.length * l + 1`.
    have hS_free : forall x y, Membership.mem S x -> Membership.mem S y -> Not (IsConjugate x y) := by
      intro x y hx hy hconj
      simp only [S, List.mem_map] at hx hy
      cases hx with
      | intro p1 hp1 =>
        cases hy with
        | intro p2 hp2 =>
          have h1 := psiMap_spec hql (by rw [hua'_len]; omega) (hint_ext a')
            (by simp only [Ga', List.mem_filter] at hp1; exact hp1.1.1)
          have h2 := psiMap_spec hql (by rw [hua'_len]; omega) (hint_ext a')
            (by simp only [Ga', List.mem_filter] at hp2; exact hp2.1.1)
          cases h1 with
          | intro m1 hm1 =>
            cases h2 with
            | intro m2 hm2 =>
              have hfeq : factor (omegaOf phi hl) m1 (v ++ [a']).length =
                  factor (omegaOf phi hl) m2 (v ++ [a']).length := hm1.1.trans hm2.1.symm
              have hal1 : ancLen l m1 (v ++ [a']).length = v'.length + 1 := by
                rw [hm1.2.2.2.2.1]; exact hu'a'_len
              have hlt_bnd : (v ++ [a']).length < (ancLen l m1 (v ++ [a']).length - 1) * l + 1 := by
                rw [hal1, hua'_len, Nat.add_sub_cancel]; omega
              have hconja : IsConjugate
                  (permAt phi hl (ancStart l m1) (ancLen l m1 (v ++ [a']).length))
                  (permAt phi hl (ancStart l m2) (ancLen l m1 (v ++ [a']).length)) := by
                dsimp only [f] at hp1 hp2
                rw [hm1.2.2.2.2.1, <- hm1.2.2.2.2.2.2.1, <- hm2.2.2.2.2.2.2.1, hp1.2, hp2.2]
                exact hconj
              have hpeq := lemma7_part5 hql (by rw [hua'_len]; omega) hfeq hlt_bnd hconja
              have hp12 : p1 = p2 := hm1.2.1.symm.trans (hpeq.trans hm2.2.1)
              rw [hp12] at hp1
              have hxy : x = y := hp1.2.symm.trans hp2.2
              rw [hxy] at hconj
              exact isConjugate_irrefl y hconj
    -- Classify every `tau' in S` into `Kv'`, `Tv'`, or `Rv' ++ Rv'.map swapEnds`.
    have hS_class : forall tau', Membership.mem S tau' ->
        Membership.mem (Kv phi hl v') tau' \/
        Membership.mem (Tv phi hl v') tau' \/
        Membership.mem (Rv phi hl v') tau' \/
        Membership.mem ((Rv phi hl v').map swapEnds) tau' := by
      intro tau' htau'
      simp only [S, List.mem_map] at htau'
      cases htau' with
      | intro p hp =>
        simp only [Ga', List.mem_filter, decide_eq_true_eq] at hp
        have h1 := psiMap_spec hql (by rw [hua'_len]; omega) (hint_ext a') hp.1.1
        cases h1 with
        | intro m1 hm1 =>
          cases (mem_Hu_iff hql (v ++ [b']) p).mp hp.1.2 with
          | intro m2 hm2 =>
            simp only [List.length_append, List.length_singleton] at hm2
            have hm1_f : factor (omegaOf phi hl) m1 (v.length + 1) = v ++ [a'] := by
              rw [<- hua'_len]; exact hm1.1
            have ha1 := hanc_v a' m1 hm1_f
            have ha2 := hanc_v b' m2 hm2.1
            have htau1 : tau' = permAt phi hl (ancStart l m1) (v'.length + 1) := by
              rw [<- hp.2]; simpa [hu'a'_len] using hm1.2.2.2.2.2.2.1
            have htau1_hu : Membership.mem (Hu phi hl (v' ++ [a'])) tau' := by
              rw [<- hp.2]; exact hm1.2.2.2.2.2.2.2
            have hq2_hu : Membership.mem (Hu phi hl (v' ++ [b']))
                (permAt phi hl (ancStart l m2) (v'.length + 1)) := by
              rw [mem_Hu_iff hql]
              exact Exists.intro (ancStart l m2)
                (And.intro (by simp [ha2.2.2.2]) (by simp))
            -- By Lemma 14 contrapositive, ancestors are equal or conjugate.
            have hor : tau' = permAt phi hl (ancStart l m2) (v'.length + 1) \/
                IsConjugate tau' (permAt phi hl (ancStart l m2) (v'.length + 1)) := by
              apply Classical.byContradiction
              intro hnot
              have hne' : Ne (permAt phi hl (ancStart l m1) (ancLen l m1 v.length + 1))
                  (permAt phi hl (ancStart l m2) (ancLen l m1 v.length + 1)) := by
                rw [ha1.2.1, <- htau1]; exact fun h => hnot (Or.inl h)
              have hnc' : Not (IsConjugate (permAt phi hl (ancStart l m1) (ancLen l m1 v.length + 1))
                  (permAt phi hl (ancStart l m2) (ancLen l m1 v.length + 1))) := by
                rw [ha1.2.1, <- htau1]; exact fun h => hnot (Or.inr h)
              have h14 := (lemma14_special_ne_nonconj hql hn hm1_f hm2.1 hne' hnc').1
              have hp1e : permAt phi hl m1 (v.length + 1) = p := by
                rw [<- hua'_len]; exact hm1.2.1
              exact h14 (hp1e.trans hm2.2.symm)
            by_cases hc_a : HasConjIn (Hu phi hl (v' ++ [a'])) tau'
            . have hcu : Membership.mem (Cu phi hl (v' ++ [a'])) tau' :=
                (mem_Cu_iff phi hl _ tau').mpr (And.intro htau1_hu hc_a)
              cases hor with
              | inl heq =>
                apply Or.inr; apply Or.inr; apply Or.inl
                rw [mem_Rv_iff]
                exact And.intro hcu (by rw [heq]; exact hq2_hu)
              | inr hcj =>
                apply Or.inr; apply Or.inr; apply Or.inr
                cases hc_a with
                | intro q1 hq1 =>
                  have hsw_c : IsConjugate tau' (swapEnds tau') := by
                    have hl6 := lemma6_conjugate_iff_abs_diff_one.mp hq1.2
                    cases hl6 with
                    | intro h2 hh => rw [<- hh.2.2]; exact hq1.2
                  have hq2eq : permAt phi hl (ancStart l m2) (v'.length + 1) = swapEnds tau' :=
                    isConjugate_unique hcj hsw_c
                  have hsw_rv : Membership.mem (Rv phi hl v') (swapEnds tau') := by
                    rw [mem_Rv_iff]
                    exact And.intro (Cu_swapEnds_mem phi hl _ hcu) (by rw [<- hq2eq]; exact hq2_hu)
                  rw [List.mem_map]
                  exact Exists.intro (swapEnds tau') (And.intro hsw_rv (swapEnds_invol tau'))
            . have hmu : Membership.mem (Mu phi hl (v' ++ [a'])) tau' :=
                (mem_Mu_iff phi hl _ tau').mpr (And.intro htau1_hu hc_a)
              cases hor with
              | inl heq =>
                apply Or.inl
                rw [mem_Kv_iff]
                exact And.intro hmu (by rw [heq]; exact hq2_hu)
              | inr hcj =>
                apply Or.inr; apply Or.inl
                rw [mem_Tv_iff]
                exact And.intro hmu (Exists.intro _ (And.intro hq2_hu hcj))
    -- Split `S` into `S1` (in `Mu (v' a')`) and `S2` (in `Cu (v' a')`), bound each half.
    classical
    let pMu : List Nat -> Bool := fun x => decide (Membership.mem (Mu phi hl (v' ++ [a'])) x)
    let S1 := S.filter pMu
    let S2 := S.filter (fun x => !(pMu x))
    have hS_split : S1.length + S2.length = gVal phi hl v := by
      rw [<- hS_len]; exact filter_length_add_not S pMu
    have hS1_le : S1.length <= kVal phi hl v' + tVal phi hl v' := by
      have hlen_kt : (Kv phi hl v' ++ Tv phi hl v').length = kVal phi hl v' + tVal phi hl v' := by
        simp [kVal, tVal]
      rw [<- hlen_kt]
      refine nodup_length_le_of_inj (nodup_filter hS_nd pMu) (f := id) ?_ (fun _ _ _ _ h => h)
      intro x hx
      simp only [S1, pMu, List.mem_filter, decide_eq_true_eq] at hx
      rw [List.mem_append]
      cases hS_class x hx.1 with
      | inl hk => exact Or.inl hk
      | inr hrest =>
        cases hrest with
        | inl ht => exact Or.inr ht
        | inr hr =>
          have hcu : Membership.mem (Cu phi hl (v' ++ [a'])) x := by
            cases hr with
            | inl hrv => exact ((mem_Rv_iff phi hl v' x).mp hrv).1
            | inr hsw =>
              rw [List.mem_map] at hsw
              cases hsw with
              | intro y hy =>
                rw [<- hy.2]
                exact Cu_swapEnds_mem phi hl _ ((mem_Rv_iff phi hl v' y).mp hy.1).1
          exact False.elim (((mem_Mu_iff phi hl _ x).mp hx.2).2
            ((mem_Cu_iff phi hl _ x).mp hcu).2)
    have hS2_le : S2.length <= rVal phi hl v' := by
      let RvSym := Rv phi hl v' ++ (Rv phi hl v').map swapEnds
      let sel : List Nat -> Bool := fun x => decide (Membership.mem (Rv phi hl v') x)
      have hrv_disj : forall y, Membership.mem (Rv phi hl v') y ->
          Not (Membership.mem (Rv phi hl v') (swapEnds y)) := by
        intro y hy hsy
        have hcu := ((mem_Rv_iff phi hl v' y).mp hy).1
        cases ((mem_Cu_iff phi hl _ y).mp hcu).2 with
        | intro q hq =>
          have hsw_c : IsConjugate y (swapEnds y) := by
            cases lemma6_conjugate_iff_abs_diff_one.mp hq.2 with
            | intro _ hh => rw [<- hh.2.2]; exact hq.2
          exact not_conjugate_in_Hu_otherBit hql (by omega) (flipBit_ne (firstBit v'))
            ((mem_Rv_iff phi hl v' y).mp hy).2 ((mem_Rv_iff phi hl v' _).mp hsy).2 hsw_c
      have hRvSym_nd : RvSym.Nodup := by
        refine nodup_append_of_disjoint (Rv_nodup phi hl v')
          (nodup_map_of_inj_on (Rv_nodup phi hl v') (fun x y _ _ h => by
            have := congrArg swapEnds h; rwa [swapEnds_invol, swapEnds_invol] at this)) ?_
        intro x hx hm
        rw [List.mem_map] at hm
        cases hm with
        | intro y hy =>
          rw [<- hy.2] at hx
          exact hrv_disj y hy.1 hx
      have hsel_len : (RvSym.filter sel).length = rVal phi hl v' := by
        unfold rVal
        apply nodup_length_eq_of_mem_iff (nodup_filter hRvSym_nd sel) (Rv_nodup phi hl v')
        intro x
        simp only [RvSym, sel, List.mem_filter, List.mem_append, decide_eq_true_eq]
        exact Iff.intro (fun h => h.2) (fun h => And.intro (Or.inl h) h)
      rw [<- hsel_len]
      refine nodup_involution_free_le (nodup_filter hS_nd _) swapEnds sel ?_ ?_ ?_ ?_ ?_
      . intro x hx
        simp only [pMu, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hx
        rw [List.mem_append]
        cases hS_class x hx.1 with
        | inl hk => exact False.elim (hx.2 ((mem_Kv_iff phi hl v' x).mp hk).1)
        | inr hrest =>
          cases hrest with
          | inl ht => exact False.elim (hx.2 ((mem_Tv_iff phi hl v' x).mp ht).1)
          | inr hr => exact hr
      . intro x hx
        simp only [RvSym, List.mem_append, List.mem_map] at hx |-
        cases hx with
        | inl hr => exact Or.inr (Exists.intro x (And.intro hr rfl))
        | inr hm =>
          cases hm with
          | intro y hy => rw [<- hy.2, swapEnds_invol]; exact Or.inl hy.1
      . intro x _; exact swapEnds_invol x
      . intro x hx
        simp only [RvSym, List.mem_append, List.mem_map] at hx
        cases hx with
        | inl hr =>
          have hnot : Not (Membership.mem (Rv phi hl v') (swapEnds x)) := hrv_disj x hr
          simp only [sel, hr, hnot, decide_true, decide_false]; rfl
        | inr hm =>
          cases hm with
          | intro y hy =>
            rw [<- hy.2, swapEnds_invol]
            have hnot : Not (Membership.mem (Rv phi hl v') (swapEnds y)) := hrv_disj y hy.1
            simp only [sel, hy.1, hnot, decide_true, decide_false]; rfl
      . intro x hx hsx
        simp only [pMu, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hx hsx
        have hcu : Membership.mem (Cu phi hl (v' ++ [a'])) x := by
          cases hS_class x hx.1 with
          | inl hk => exact False.elim (hx.2 ((mem_Kv_iff phi hl v' x).mp hk).1)
          | inr hrest =>
            cases hrest with
            | inl ht => exact False.elim (hx.2 ((mem_Tv_iff phi hl v' x).mp ht).1)
            | inr hr =>
              cases hr with
              | inl hrv => exact ((mem_Rv_iff phi hl v' x).mp hrv).1
              | inr hsw =>
                rw [List.mem_map] at hsw
                cases hsw with
                | intro y hy =>
                  rw [<- hy.2]
                  exact Cu_swapEnds_mem phi hl _ ((mem_Rv_iff phi hl v' y).mp hy.1).1
        cases ((mem_Cu_iff phi hl _ x).mp hcu).2 with
        | intro q hq =>
          have hsw_c : IsConjugate x (swapEnds x) := by
            cases lemma6_conjugate_iff_abs_diff_one.mp hq.2 with
            | intro _ hh => rw [<- hh.2.2]; exact hq.2
          exact hS_free x (swapEnds x) hx.1 hsx.1 hsw_c
    omega
  -- Lower bound: `kVal v' + tVal v' + rVal v' <= gVal v` via `lambdaMap` on `KTR(v')`.
  have hge : kVal phi hl v' + tVal phi hl v' + rVal phi hl v' <= gVal phi hl v := by
    have hktr := KTR_disjoint_and_conjFree hql (by omega : 1 <= v'.length)
    let KTR' := Kv phi hl v' ++ Tv phi hl v' ++ Rv phi hl v'
    let g := lambdaMap phi hl (v ++ [a']) (v' ++ [a']) i
    rw [hGa'_len, <- hktr.2.1]
    refine nodup_length_le_of_inj hktr.1 (f := g) ?_ ?_
    . intro tau' htau'
      have hsp_l := lambdaMap_spec hql (by rw [hua'_len]; omega) (hint_ext a') (hktr.2.2.1 tau' htau')
      cases hsp_l with
      | intro m1' hm1' =>
        simp only [Ga', List.mem_filter, decide_eq_true_eq]
        refine And.intro hm1'.2.2.2.2.2.2.2.2 ?_
        have hm1_f : factor (omegaOf phi hl) (m1' * l + i) (v.length + 1) = v ++ [a'] := by
          rw [<- hua'_len]; exact hm1'.2.2.1
        have ha1 := hanc_v a' (m1' * l + i) hm1_f
        have hstart1 : ancStart l (m1' * l + i) = m1' := hm1'.2.2.2.1
        have htau1 : permAt phi hl m1' (v'.length + 1) = tau' := by
          rw [<- hu'a'_len]; exact hm1'.2.1
        -- Either `tau' in Hu (v' b')` (via `Kv'` or `Rv'`) or `HasConjIn (Hu (v' b')) tau'` (`Tv'`).
        have hmem_b' : Membership.mem (Hu phi hl (v ++ [b'])) (g tau') := by
          simp only [List.mem_append] at htau'
          cases htau' with
          | inl hkt =>
            cases hkt with
            | inl hk =>
              cases (mem_Hu_iff hql (v' ++ [b']) tau').mp ((mem_Kv_iff phi hl v' tau').mp hk).2 with
              | intro m2' hm2' =>
                have hm2_f : factor (omegaOf phi hl) (m2' * l + i) (v.length + 1) = v ++ [b'] := by
                  have hib := hint_ext b'
                  have hf := factor_of_interp (hl := hl) hql.prol hib.2.2.2.1 hib.2.2.2.2 hm2'.1
                  simpa using hf
                have heq_p := lemma13_special_eq hql hn hm1_f hm2_f (by
                  rw [ha1.2.1, hstart1, ancStart, mul_l_add_div m2' i l hint.2.1, htau1]
                  simpa using hm2'.2.symm)
                rw [mem_Hu_iff hql]
                exact Exists.intro (m2' * l + i) (And.intro (by simpa using hm2_f) (by
                  simp only [List.length_append, List.length_singleton]
                  rw [<- heq_p, <- hua'_len]; exact hm1'.2.2.2.2.2.2.2.1.symm))
            | inr ht =>
              cases ((mem_Tv_iff phi hl v' tau').mp ht).2 with
              | intro q' hq' =>
                cases (mem_Hu_iff hql (v' ++ [b']) q').mp hq'.1 with
                | intro m2' hm2' =>
                  have hm2_f : factor (omegaOf phi hl) (m2' * l + i) (v.length + 1) = v ++ [b'] := by
                    have hib := hint_ext b'
                    have hf := factor_of_interp (hl := hl) hql.prol hib.2.2.2.1 hib.2.2.2.2 hm2'.1
                    simpa using hf
                  have h15 := (lemma15_special_conj hql hn hm1_f hm2_f).2.2
                    (by
                      rw [ha1.2.1, hstart1, ancStart, mul_l_add_div m2' i l hint.2.1, htau1]
                      have hq2e : permAt phi hl m2' (v'.length + 1) = q' := by
                        simpa using hm2'.2
                      rw [hq2e]; exact hq'.2)
                    (by rw [ha1.2.1]; exact hlt)
                  rw [mem_Hu_iff hql]
                  exact Exists.intro (m2' * l + i) (And.intro (by simpa using hm2_f) (by
                    simp only [List.length_append, List.length_singleton]
                    rw [<- h15, <- hua'_len]; exact hm1'.2.2.2.2.2.2.2.1.symm))
          | inr hr =>
            cases (mem_Hu_iff hql (v' ++ [b']) tau').mp ((mem_Rv_iff phi hl v' tau').mp hr).2 with
            | intro m2' hm2' =>
              have hm2_f : factor (omegaOf phi hl) (m2' * l + i) (v.length + 1) = v ++ [b'] := by
                have hib := hint_ext b'
                have hf := factor_of_interp (hl := hl) hql.prol hib.2.2.2.1 hib.2.2.2.2 hm2'.1
                simpa using hf
              have heq_p := lemma13_special_eq hql hn hm1_f hm2_f (by
                rw [ha1.2.1, hstart1, ancStart, mul_l_add_div m2' i l hint.2.1, htau1]
                simpa using hm2'.2.symm)
              rw [mem_Hu_iff hql]
              exact Exists.intro (m2' * l + i) (And.intro (by simpa using hm2_f) (by
                simp only [List.length_append, List.length_singleton]
                rw [<- heq_p, <- hua'_len]; exact hm1'.2.2.2.2.2.2.2.1.symm))
        exact hmem_b'
    . intro x y hx hy heq
      apply Classical.byContradiction
      intro hne
      have hnc := hktr.2.2.2 x y hx hy
      have h1 := lambdaMap_spec hql (by rw [hua'_len]; omega) (hint_ext a') (hktr.2.2.1 x hx)
      have h2 := lambdaMap_spec hql (by rw [hua'_len]; omega) (hint_ext a') (hktr.2.2.1 y hy)
      cases h1 with
      | intro m1' hm1' =>
        cases h2 with
        | intro m2' hm2' =>
          have hfeq := hm1'.2.2.1.trans hm2'.2.2.1.symm
          have h7 := (lemma7_part3 hql (by rw [hua'_len]; omega) hfeq
            (by rw [hm1'.2.2.2.1, hm2'.2.2.2.1, hm1'.2.2.2.2.2.2.1, hm1'.2.1, hm2'.2.1]; exact hne)
            (by rw [hm1'.2.2.2.1, hm2'.2.2.2.1, hm1'.2.2.2.2.2.2.1, hm1'.2.1, hm2'.2.1]; exact hnc)).1
          exact h7 (hm1'.2.2.2.2.2.2.2.1.symm.trans (heq.trans hm2'.2.2.2.2.2.2.2.1))
  exact And.intro ht0 (And.intro hr0 (by omega))

/-- **Lemma 17 (Valyuzhenich 2014, p. 116):** For a special word `v` with `|v| >= l^2` and aligned
ancestor interpretation `<v', 0, 0>` (`|v| = l * |v'|`), `g(v) = g(v')`. -/
theorem lemma17_special_aligned_gVal {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {v v' : List (Fin 2)}
    (hn : l * l <= v.length) (_hsp : IsSpecialWord phi hl v)
    (hint : IsInterpOn phi hl v v' 0 0) (hsp' : IsSpecialWord phi hl v') :
    gVal phi hl v = gVal phi hl v' := by
  have hn_ge4 : 4 <= v.length := Nat.le_trans (sq_ge_four hl) hn
  have hv'_ge : l <= v'.length := l_le_of_sq_add hl hn (by have := hint.2.2.2.1; omega)
  have hlen_eq : v.length = v'.length * l := by have := hint.2.2.2.1; omega
  have hint_ext : forall a : Fin 2, IsInterpOn phi hl (v ++ [a]) (v' ++ [a]) 0 (l - 1) := by
    intro a
    have hfa : IsFactorOf (v' ++ [a]) (omegaOf phi hl) := by
      cases fin2_cases a with | inl h0 => rw [h0]; exact hsp'.1 | inr h1 => rw [h1]; exact hsp'.2
    refine And.intro hfa (And.intro (by omega) (And.intro (by omega) (And.intro ?_ ?_)))
    . simp only [List.length_append, List.length_singleton, succ_mul_eq]; omega
    . rw [hint.2.2.2.2]; exact sliceBlock_snoc_right_zero hql v' 0 (by omega) (by omega) a
  have hanc_v : forall (a : Fin 2) (m : Nat),
      factor (omegaOf phi hl) m (v.length + 1) = v ++ [a] ->
      ancOffset l m = 0 /\ ancLen l m v.length = v'.length /\
      factor (omegaOf phi hl) (ancStart l m) (v'.length + 1) = v' ++ [a] := by
    intro a m hm
    have hsn := (factor_snoc_iff (omegaOf phi hl) m v a).mp hm
    have ho := occ_isInterpOn (hl := hl) hql.prol m v.length (by omega)
    rw [hsn.1] at ho
    have hu := unique_interp_of_ge_sq hql hn ho hint
    have hlen_e : ancLen l m v.length = v'.length := by rw [<- hu.2.2, factor_length]
    have hfac_v' : factor (omegaOf phi hl) (ancStart l m) v'.length = v' := by
      rw [<- hlen_e]; exact hu.2.2
    have ha_ext : omegaOf phi hl (ancStart l m + v'.length) = a := by
      have hmul : m + v.length = (ancStart l m + v'.length) * l := by
        have := ancLen_mul_eq hl m v.length (by omega)
        have hd := div_mul_add_mod m l
        rw [Nat.add_mul]; unfold ancStart ancOffset at *; omega
      have hst := omegaOf_step hl hql.prol (ancStart l m + v'.length) 0 (by omega)
      simp only [Nat.add_zero] at hst
      rw [<- hmul, hsn.2, ql_starts_with hql] at hst
      exact hst.symm
    exact And.intro hu.1 (And.intro hlen_e
      ((factor_snoc_iff (omegaOf phi hl) (ancStart l m) v' a).mpr (And.intro hfac_v' ha_ext)))
  let a := firstBit v'
  let b := otherBit v'
  let Ga := (Hu phi hl (v ++ [a])).filter fun p =>
    decide (Membership.mem (Hu phi hl (v ++ [b])) p)
  let Ga' := (Hu phi hl (v' ++ [a])).filter fun p =>
    decide (Membership.mem (Hu phi hl (v' ++ [b])) p)
  have hGa_len : gVal phi hl v = Ga.length := gVal_eq_inter_length phi hl v a
  have hGa'_len : gVal phi hl v' = Ga'.length := gVal_eq_inter_length phi hl v' a
  have hua_len : (v ++ [a]).length = v.length + 1 := by simp
  have hu'a_len : (v' ++ [a]).length = v'.length + 1 := by simp
  -- `g(v') <= g(v)` via `lambdaMap`.
  have hle1 : Ga'.length <= Ga.length := by
    let g := lambdaMap phi hl (v ++ [a]) (v' ++ [a]) 0
    refine nodup_length_le_of_inj (nodup_filter (Hu_nodup phi hl _) _) (f := g) ?_ ?_
    . intro tau' htau'
      simp only [Ga', List.mem_filter, decide_eq_true_eq] at htau'
      have h1 := lambdaMap_spec hql (by rw [hua_len]; omega) (hint_ext a) htau'.1
      cases h1 with
      | intro m1' hm1' =>
        cases (mem_Hu_iff hql (v' ++ [b]) tau').mp htau'.2 with
        | intro m2' hm2' =>
          have hm1_f : factor (omegaOf phi hl) (m1' * l + 0) (v.length + 1) = v ++ [a] := by
            rw [<- hua_len]; exact hm1'.2.2.1
          have hm2_f : factor (omegaOf phi hl) (m2' * l + 0) (v.length + 1) = v ++ [b] := by
            have hib := hint_ext b
            have hf := factor_of_interp (hl := hl) hql.prol hib.2.2.2.1 hib.2.2.2.2 hm2'.1
            simpa using hf
          have ha1 := hanc_v a (m1' * l + 0) hm1_f
          have heq_p := lemma13_special_eq hql hn hm1_f hm2_f (by
            rw [ha1.2.1, hm1'.2.2.2.1, ancStart, mul_l_add_div m2' 0 l (by omega)]
            have h1p : permAt phi hl m1' (v'.length + 1) = tau' := by simpa using hm1'.2.1
            have h2p : permAt phi hl m2' (v'.length + 1) = tau' := by simpa using hm2'.2
            exact h1p.trans h2p.symm)
          simp only [Ga, List.mem_filter, decide_eq_true_eq]
          refine And.intro hm1'.2.2.2.2.2.2.2.2 ?_
          rw [mem_Hu_iff hql]
          exact Exists.intro (m2' * l + 0) (And.intro (by simpa using hm2_f) (by
            simp only [List.length_append, List.length_singleton]
            rw [<- heq_p, <- hua_len]; exact hm1'.2.2.2.2.2.2.2.1.symm))
    . intro x y hx hy heq
      simp only [Ga', List.mem_filter, decide_eq_true_eq] at hx hy
      apply Classical.byContradiction
      intro hne
      have hnc : Not (IsConjugate x y) :=
        not_conjugate_in_Hu_otherBit hql (by omega) (flipBit_ne (firstBit v')) hx.2 hy.2
      have h1 := lambdaMap_spec hql (by rw [hua_len]; omega) (hint_ext a) hx.1
      have h2 := lambdaMap_spec hql (by rw [hua_len]; omega) (hint_ext a) hy.1
      cases h1 with
      | intro m1' hm1' =>
        cases h2 with
        | intro m2' hm2' =>
          have h7 := (lemma7_part3 hql (by rw [hua_len]; omega) (hm1'.2.2.1.trans hm2'.2.2.1.symm)
            (by rw [hm1'.2.2.2.1, hm2'.2.2.2.1, hm1'.2.2.2.2.2.2.1, hm1'.2.1, hm2'.2.1]; exact hne)
            (by rw [hm1'.2.2.2.1, hm2'.2.2.2.1, hm1'.2.2.2.2.2.2.1, hm1'.2.1, hm2'.2.1]; exact hnc)).1
          exact h7 (hm1'.2.2.2.2.2.2.2.1.symm.trans (heq.trans hm2'.2.2.2.2.2.2.2.1))
  -- `g(v) <= g(v')` via `psiMap`.
  have hle2 : Ga.length <= Ga'.length := by
    let f := psiMap phi hl (v ++ [a]) (v' ++ [a])
    refine nodup_length_le_of_inj (nodup_filter (Hu_nodup phi hl _) _) (f := f) ?_ ?_
    . intro tau htau
      simp only [Ga, List.mem_filter, decide_eq_true_eq] at htau
      have h1 := psiMap_spec hql (by rw [hua_len]; omega) (hint_ext a) htau.1
      cases h1 with
      | intro m1 hm1 =>
        cases (mem_Hu_iff hql (v ++ [b]) tau).mp htau.2 with
        | intro m2 hm2 =>
          simp only [List.length_append, List.length_singleton] at hm2
          have hm1_f : factor (omegaOf phi hl) m1 (v.length + 1) = v ++ [a] := by
            rw [<- hua_len]; exact hm1.1
          have ha1 := hanc_v a m1 hm1_f
          have ha2 := hanc_v b m2 hm2.1
          have htau1 : f tau = permAt phi hl (ancStart l m1) (v'.length + 1) := by
            simpa [hu'a_len] using hm1.2.2.2.2.2.2.1
          have hanc_eq : permAt phi hl (ancStart l m1) (v'.length + 1) =
              permAt phi hl (ancStart l m2) (v'.length + 1) := by
            apply Classical.byContradiction
            intro hne'
            by_cases hc' : IsConjugate (permAt phi hl (ancStart l m1) (v'.length + 1))
                (permAt phi hl (ancStart l m2) (v'.length + 1))
            . have h15 := (lemma15_special_conj hql hn hm1_f hm2.1).1
                (by rw [ha1.2.1]; exact hc') (by rw [ha1.2.1]; exact hlen_eq)
              have hp1e : permAt phi hl m1 (v.length + 1) = tau := by
                rw [<- hua_len]; exact hm1.2.1
              rw [hp1e, hm2.2] at h15
              exact isConjugate_irrefl tau h15
            . have h14 := (lemma14_special_ne_nonconj hql hn hm1_f hm2.1
                (by rw [ha1.2.1]; exact hne') (by rw [ha1.2.1]; exact hc')).1
              have hp1e : permAt phi hl m1 (v.length + 1) = tau := by
                rw [<- hua_len]; exact hm1.2.1
              exact h14 (hp1e.trans hm2.2.symm)
          simp only [Ga', List.mem_filter, decide_eq_true_eq]
          refine And.intro hm1.2.2.2.2.2.2.2 ?_
          rw [mem_Hu_iff hql]
          exact Exists.intro (ancStart l m2) (And.intro (by simpa using ha2.2.2) (by
            simp only [List.length_append, List.length_singleton]
            rw [<- hanc_eq, <- htau1]))
    . intro p1 p2 hp1 hp2 heq
      simp only [Ga, List.mem_filter] at hp1 hp2
      exact psiMap_inj_on_Hu hql (by rw [hua_len]; omega) (hint_ext a) hp1.1 hp2.1 heq
  omega

/-- **Lemma 18 (Valyuzhenich 2014, p. 116):** For a special word `v` with `|v| >= l^2` and aligned
ancestor interpretation `<v', 0, 0>` (`|v| = l * |v'|`), `t_v = t_{v'}` and hence
`k_v + t_v + r_v = k_{v'} + t_{v'} + r_{v'}`. -/
theorem lemma18_special_aligned_ktr {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {v v' : List (Fin 2)}
    (hn : l * l <= v.length) (hsp : IsSpecialWord phi hl v)
    (hint : IsInterpOn phi hl v v' 0 0) (hsp' : IsSpecialWord phi hl v') :
    tVal phi hl v = tVal phi hl v' /\
    kVal phi hl v + tVal phi hl v + rVal phi hl v =
      kVal phi hl v' + tVal phi hl v' + rVal phi hl v' := by
  have hn_ge4 : 4 <= v.length := Nat.le_trans (sq_ge_four hl) hn
  have hv'_ge : l <= v'.length := l_le_of_sq_add hl hn (by have := hint.2.2.2.1; omega)
  have hlen_eq : v.length = v'.length * l := by have := hint.2.2.2.1; omega
  -- Because `i = 0`, `firstBit v = firstBit v'` and `otherBit v = otherBit v'`.
  have hfb : firstBit v = firstBit v' := by
    have hv_eq : v = applyWord phi v' := by
      have hs := hint.2.2.2.2
      unfold sliceBlock at hs
      simp only [List.drop_zero, Nat.sub_zero] at hs
      rw [<- applyWord_length phi v'] at hs
      simpa using hs
    rw [<- firstBit_eq_getElem_zero (by omega : 1 <= v.length),
      <- firstBit_eq_getElem_zero (by omega : 1 <= v'.length)]
    have hge : v[0]'(by omega) = (applyWord phi v')[0]'(by
        rw [applyWord_length]; have := l_le_mul_pos (l := l) (by omega : 1 <= v'.length); omega) :=
      list_getElem_of_eq hv_eq 0 _ _
    rw [hge, applyWord_getElem phi (by omega)]
    simp only [Nat.zero_div, Nat.zero_mod]
    exact ql_starts_with hql (v'[0]'(by omega))
  have hob : otherBit v = otherBit v' := by unfold otherBit; rw [hfb]
  let a := firstBit v'
  let b := otherBit v'
  have hint_ext : forall c : Fin 2, IsInterpOn phi hl (v ++ [c]) (v' ++ [c]) 0 (l - 1) := by
    intro c
    have hfc : IsFactorOf (v' ++ [c]) (omegaOf phi hl) := by
      cases fin2_cases c with | inl h0 => rw [h0]; exact hsp'.1 | inr h1 => rw [h1]; exact hsp'.2
    refine And.intro hfc (And.intro (by omega) (And.intro (by omega) (And.intro ?_ ?_)))
    . simp only [List.length_append, List.length_singleton, succ_mul_eq]; omega
    . rw [hint.2.2.2.2]; exact sliceBlock_snoc_right_zero hql v' 0 (by omega) (by omega) c
  have hanc_v : forall (c : Fin 2) (m : Nat),
      factor (omegaOf phi hl) m (v.length + 1) = v ++ [c] ->
      ancOffset l m = 0 /\ ancLen l m v.length = v'.length /\
      ancLen l m (v.length + 1) = v'.length + 1 /\
      factor (omegaOf phi hl) (ancStart l m) (v'.length + 1) = v' ++ [c] := by
    intro c m hm
    have hsn := (factor_snoc_iff (omegaOf phi hl) m v c).mp hm
    have ho := occ_isInterpOn (hl := hl) hql.prol m v.length (by omega)
    rw [hsn.1] at ho
    have hu := unique_interp_of_ge_sq hql hn ho hint
    have hlen_e : ancLen l m v.length = v'.length := by rw [<- hu.2.2, factor_length]
    have hfac_v' : factor (omegaOf phi hl) (ancStart l m) v'.length = v' := by
      rw [<- hlen_e]; exact hu.2.2
    have hmul : m + v.length = (ancStart l m + v'.length) * l := by
      have hlm := ancLen_mul_eq hl m v.length (by omega)
      rw [hlen_e, hu.2.1] at hlm
      have hd := div_mul_add_mod m l
      rw [Nat.add_mul]; unfold ancStart ancOffset at *; omega
    have hal1 : ancLen l m (v.length + 1) = v'.length + 1 := by
      have hdiv : (m + v.length) / l = ancStart l m + v'.length := by
        rw [hmul, Nat.mul_div_cancel _ (by omega)]
      have hsub : m + (v.length + 1) - 1 = m + v.length := by omega
      unfold ancLen ancStart at *; rw [hsub, hdiv]; omega
    have ha_ext : omegaOf phi hl (ancStart l m + v'.length) = c := by
      have hst := omegaOf_step hl hql.prol (ancStart l m + v'.length) 0 (by omega)
      simp only [Nat.add_zero] at hst
      rw [<- hmul, hsn.2, ql_starts_with hql] at hst
      exact hst.symm
    exact And.intro hu.1 (And.intro hlen_e (And.intro hal1
      ((factor_snoc_iff (omegaOf phi hl) (ancStart l m) v' c).mpr (And.intro hfac_v' ha_ext))))
  have hua_len : (v ++ [a]).length = v.length + 1 := by simp
  have hu'a_len : (v' ++ [a]).length = v'.length + 1 := by simp
  -- `t_{v'} <= t_v` via `lambdaMap`.
  have hle1 : tVal phi hl v' <= tVal phi hl v := by
    unfold tVal
    let g := lambdaMap phi hl (v ++ [a]) (v' ++ [a]) 0
    refine nodup_length_le_of_inj (Tv_nodup phi hl v') (f := g) ?_ ?_
    . intro tau' htau'
      have ht' := (mem_Tv_iff phi hl v' tau').mp htau'
      have hmu' := (mem_Mu_iff phi hl (v' ++ [a]) tau').mp ht'.1
      have h1 := lambdaMap_spec hql (by rw [hua_len]; omega) (hint_ext a) hmu'.1
      cases h1 with
      | intro m1' hm1' =>
        cases ht'.2 with
        | intro q' hq' =>
          cases (mem_Hu_iff hql (v' ++ [b]) q').mp hq'.1 with
          | intro m2' hm2' =>
            have hm1_f : factor (omegaOf phi hl) (m1' * l + 0) (v.length + 1) = v ++ [a] := by
              rw [<- hua_len]; exact hm1'.2.2.1
            have hm2_f : factor (omegaOf phi hl) (m2' * l + 0) (v.length + 1) = v ++ [b] := by
              have hib := hint_ext b
              have hf := factor_of_interp (hl := hl) hql.prol hib.2.2.2.1 hib.2.2.2.2 hm2'.1
              simpa using hf
            have ha1 := hanc_v a (m1' * l + 0) hm1_f
            have hconj_child : IsConjugate (permAt phi hl (m1' * l + 0) (v.length + 1))
                (permAt phi hl (m2' * l + 0) (v.length + 1)) :=
              (lemma15_special_conj hql hn hm1_f hm2_f).1
                (by
                  rw [ha1.2.1, hm1'.2.2.2.1, ancStart, mul_l_add_div m2' 0 l (by omega)]
                  have h1p : permAt phi hl m1' (v'.length + 1) = tau' := by simpa using hm1'.2.1
                  have h2p : permAt phi hl m2' (v'.length + 1) = q' := by simpa using hm2'.2
                  rw [h1p, h2p]; exact hq'.2)
                (by rw [ha1.2.1]; exact hlen_eq)
            have hgtau : g tau' = permAt phi hl (m1' * l + 0) (v.length + 1) := by
              simpa [hua_len] using hm1'.2.2.2.2.2.2.2.1
            rw [mem_Tv_iff, hfb, hob, mem_Mu_iff]
            refine And.intro (And.intro hm1'.2.2.2.2.2.2.2.2 ?_) ?_
            . -- No conjugate in `Hu (v ++ [a])` (else Lemma 7(2) yields a conjugate in `Hu (v' ++ [a])`).
              intro hhas
              cases hhas with
              | intro r hr =>
                cases (mem_Hu_iff hql (v ++ [a]) r).mp hr.1 with
                | intro m3 hm3 =>
                  have hm3_f : factor (omegaOf phi hl) m3 (v.length + 1) = v ++ [a] := by
                    rw [<- hua_len]; exact hm3.1
                  have ha3 := hanc_v a m3 hm3_f
                  have h7 := (lemma7_part2 hql (by omega : l * l <= v.length + 1)
                    (hm1_f.trans hm3_f.symm)
                    (by
                      rw [<- hgtau]
                      have hr3 : permAt phi hl m3 (v.length + 1) = r := by simpa using hm3.2
                      rw [hr3]; exact hr.2)).1
                  rw [ha1.2.2.1, hm1'.2.2.2.1] at h7
                  have h1p : permAt phi hl m1' (v'.length + 1) = tau' := by simpa using hm1'.2.1
                  rw [h1p] at h7
                  exact hmu'.2 (Exists.intro _ (And.intro ((mem_Hu_iff hql _ _).mpr
                    (Exists.intro (ancStart l m3) (And.intro (by simpa using ha3.2.2.2) (by simp)))) h7))
            . refine Exists.intro (permAt phi hl (m2' * l + 0) (v.length + 1)) (And.intro ?_ ?_)
              . rw [mem_Hu_iff hql]
                exact Exists.intro (m2' * l + 0) (And.intro (by simpa using hm2_f) (by simp))
              . rw [hgtau]; exact hconj_child
    . intro x y hx hy heq
      apply Classical.byContradiction
      intro hne
      have hmx := (mem_Mu_iff phi hl (v' ++ [a]) x).mp ((mem_Tv_iff phi hl v' x).mp hx).1
      have hmy := (mem_Mu_iff phi hl (v' ++ [a]) y).mp ((mem_Tv_iff phi hl v' y).mp hy).1
      have hnc : Not (IsConjugate x y) := fun hc => hmx.2 (Exists.intro y (And.intro hmy.1 hc))
      have h1 := lambdaMap_spec hql (by rw [hua_len]; omega) (hint_ext a) hmx.1
      have h2 := lambdaMap_spec hql (by rw [hua_len]; omega) (hint_ext a) hmy.1
      cases h1 with
      | intro m1' hm1' =>
        cases h2 with
        | intro m2' hm2' =>
          have h7 := (lemma7_part3 hql (by rw [hua_len]; omega) (hm1'.2.2.1.trans hm2'.2.2.1.symm)
            (by rw [hm1'.2.2.2.1, hm2'.2.2.2.1, hm1'.2.2.2.2.2.2.1, hm1'.2.1, hm2'.2.1]; exact hne)
            (by rw [hm1'.2.2.2.1, hm2'.2.2.2.1, hm1'.2.2.2.2.2.2.1, hm1'.2.1, hm2'.2.1]; exact hnc)).1
          exact h7 (hm1'.2.2.2.2.2.2.2.1.symm.trans (heq.trans hm2'.2.2.2.2.2.2.2.1))
  -- `t_v <= t_{v'}` via `psiMap`.
  have hle2 : tVal phi hl v <= tVal phi hl v' := by
    unfold tVal
    let f := psiMap phi hl (v ++ [a]) (v' ++ [a])
    refine nodup_length_le_of_inj (Tv_nodup phi hl v) (f := f) ?_ ?_
    . intro tau htau
      have ht := (mem_Tv_iff phi hl v tau).mp htau
      rw [hfb, hob] at ht
      have hmu := (mem_Mu_iff phi hl (v ++ [a]) tau).mp ht.1
      have h1 := psiMap_spec hql (by rw [hua_len]; omega) (hint_ext a) hmu.1
      cases h1 with
      | intro m1 hm1 =>
        cases ht.2 with
        | intro q hq =>
          cases (mem_Hu_iff hql (v ++ [b]) q).mp hq.1 with
          | intro m2 hm2 =>
            simp only [List.length_append, List.length_singleton] at hm2
            have hm1_f : factor (omegaOf phi hl) m1 (v.length + 1) = v ++ [a] := by
              rw [<- hua_len]; exact hm1.1
            have ha1 := hanc_v a m1 hm1_f
            have ha2 := hanc_v b m2 hm2.1
            have hp1e : permAt phi hl m1 (v.length + 1) = tau := by
              rw [<- hua_len]; exact hm1.2.1
            have hftau : f tau = permAt phi hl (ancStart l m1) (v'.length + 1) := by
              simpa [hu'a_len] using hm1.2.2.2.2.2.2.1
            have h15 := (lemma15_special_conj hql hn hm1_f hm2.1).2.1
              (by rw [hp1e, hm2.2]; exact hq.2)
            rw [ha1.2.1] at h15
            rw [mem_Tv_iff, mem_Mu_iff]
            refine And.intro (And.intro hm1.2.2.2.2.2.2.2 ?_) ?_
            . -- No conjugate in `Hu (v' ++ [a])` (else Lemma 7(4) yields a conjugate in `Hu (v ++ [a])`).
              intro hhas
              cases hhas with
              | intro r' hr' =>
                cases (mem_Hu_iff hql (v' ++ [a]) r').mp hr'.1 with
                | intro m3' hm3' =>
                  have hm3_f : factor (omegaOf phi hl) (m3' * l + 0) (v.length + 1) = v ++ [a] := by
                    have hia := hint_ext a
                    have hf := factor_of_interp (hl := hl) hql.prol hia.2.2.2.1 hia.2.2.2.2 hm3'.1
                    simpa using hf
                  have h7 := lemma7_part4 hql (by omega : l * l <= v.length + 1)
                    (hm1_f.trans hm3_f.symm)
                    (by rw [ha1.2.2.1, Nat.add_sub_cancel, hlen_eq])
                    (by
                      rw [ha1.2.2.1, <- hftau, ancStart, mul_l_add_div m3' 0 l (by omega)]
                      have hr3' : permAt phi hl m3' (v'.length + 1) = r' := by simpa using hm3'.2
                      rw [hr3']; exact hr'.2)
                  rw [hp1e] at h7
                  exact hmu.2 (Exists.intro _ (And.intro ((mem_Hu_iff hql _ _).mpr
                    (Exists.intro (m3' * l + 0) (And.intro (by simpa using hm3_f) (by simp)))) h7))
            . refine Exists.intro (permAt phi hl (ancStart l m2) (v'.length + 1)) (And.intro ?_ ?_)
              . rw [mem_Hu_iff hql]
                exact Exists.intro (ancStart l m2) (And.intro (by simpa using ha2.2.2.2) (by simp))
              . rw [hftau]; exact h15.1
    . intro p1 p2 hp1 hp2 heq
      have h1 := ((mem_Mu_iff phi hl _ p1).mp ((mem_Tv_iff phi hl v p1).mp hp1).1).1
      have h2 := ((mem_Mu_iff phi hl _ p2).mp ((mem_Tv_iff phi hl v p2).mp hp2).1).1
      rw [hfb] at h1 h2
      exact psiMap_inj_on_Hu hql (by rw [hua_len]; omega) (hint_ext a) h1 h2 heq
  have ht_eq : tVal phi hl v = tVal phi hl v' := by omega
  have hg_eq := lemma17_special_aligned_gVal hql hn hsp hint hsp'
  have hgv := gVal_eq_kVal_add_rVal phi hl v
  have hgv' := gVal_eq_kVal_add_rVal phi hl v'
  exact And.intro ht_eq (by omega)

/-! ## Section 3: Proposition 5, Lemmas 19-20, Theorem 2, and Main Theorem 3 -/

/-- **Proposition 5 (Valyuzhenich 2014, p. 117):** For `n = x * l + r >= l^2` with `1 <= r <= l`,
the special-word map `v |-> sliceBlock phi v (l - r) 0` is a bijection from `B(x + 1)` onto
`B(x * l + r)`. -/
theorem prop5_special_partition {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {x r : Nat} (hn : l * l <= x * l + r) (hr1 : 1 <= r) (hrl : r <= l) :
    (forall v, Membership.mem (Bw phi hl (x + 1)) v ->
      Membership.mem (Bw phi hl (x * l + r)) (sliceBlock phi v (l - r) 0) /\
      IsInterpOn phi hl (sliceBlock phi v (l - r) 0) v (l - r) 0) /\
    (forall v1 v2, Membership.mem (Bw phi hl (x + 1)) v1 ->
      Membership.mem (Bw phi hl (x + 1)) v2 ->
      sliceBlock phi v1 (l - r) 0 = sliceBlock phi v2 (l - r) 0 -> v1 = v2) /\
    (forall u, Membership.mem (Bw phi hl (x * l + r)) u ->
      Exists fun v => Membership.mem (Bw phi hl (x + 1)) v /\ sliceBlock phi v (l - r) 0 = u) := by
  have hmap : forall v, Membership.mem (Bw phi hl (x + 1)) v ->
      Membership.mem (Bw phi hl (x * l + r)) (sliceBlock phi v (l - r) 0) /\
      IsInterpOn phi hl (sliceBlock phi v (l - r) 0) v (l - r) 0 := by
    intro v hv
    have hbw := (mem_Bw_iff phi hl (x + 1) v).mp hv
    have hvlen : v.length = x + 1 := hbw.1
    have hulen : (sliceBlock phi v (l - r) 0).length = x * l + r := by
      have := sliceBlock_length phi v (l - r) 0 (by rw [hvlen, succ_mul_eq]; omega)
      rw [hvlen, succ_mul_eq] at this; omega
    have hfac_v : IsFactorOf v (omegaOf phi hl) := by
      cases hbw.2.1 with
      | intro m hm =>
        simp only [List.length_append, List.length_singleton] at hm
        exact Exists.intro m ((factor_snoc_iff (omegaOf phi hl) m v b0).mp hm).1
    have hint : IsInterpOn phi hl (sliceBlock phi v (l - r) 0) v (l - r) 0 := by
      refine And.intro hfac_v (And.intro (by omega) (And.intro (by omega) (And.intro ?_ rfl)))
      rw [hulen, hvlen, succ_mul_eq]; omega
    have hsp_u : IsSpecialWord phi hl (sliceBlock phi v (l - r) 0) := by
      have hside : forall a : Fin 2, IsFactorOf (v ++ [a]) (omegaOf phi hl) ->
          IsFactorOf (sliceBlock phi v (l - r) 0 ++ [a]) (omegaOf phi hl) := by
        intro a hfa
        cases hfa with
        | intro m hm =>
          have hsn_sl := sliceBlock_snoc_right_zero hql v (l - r) (by omega) (by omega) a
          have hlen_a : (sliceBlock phi v (l - r) 0 ++ [a]).length + (l - r) + (l - 1) =
              (v ++ [a]).length * l := by
            simp only [List.length_append, List.length_singleton, hulen, hvlen, succ_mul_eq]; omega
          exact Exists.intro (m * l + (l - r))
            (factor_of_interp (hl := hl) hql.prol hlen_a hsn_sl hm)
      exact And.intro (hside b0 hbw.2.1) (hside b1 hbw.2.2)
    exact And.intro ((mem_Bw_iff phi hl (x * l + r) _).mpr (And.intro hulen hsp_u)) hint
  refine And.intro hmap (And.intro ?_ ?_)
  . intro v1 v2 hv1 hv2 heq
    have h1 := (hmap v1 hv1).2
    have h2 := (hmap v2 hv2).2
    have hulen : (sliceBlock phi v1 (l - r) 0).length = x * l + r := by
      have hv1l := ((mem_Bw_iff phi hl (x + 1) v1).mp hv1).1
      have := sliceBlock_length phi v1 (l - r) 0 (by rw [hv1l, succ_mul_eq]; omega)
      rw [hv1l, succ_mul_eq] at this; omega
    rw [<- heq] at h2
    exact (unique_interp_of_ge_sq hql (by omega) h1 h2).2.2
  . intro u hu
    have hbu := (mem_Bw_iff phi hl (x * l + r) u).mp hu
    cases special_unique_interp hql (by rw [hbu.1]; exact hn) hbu.2 with
    | intro v hv =>
      cases hv with
      | intro i hi =>
        have hsum : x * l + r + i = v.length * l := by
          have := hi.1.2.2.2.1; rw [hbu.1] at this; omega
        have hi_lt : i < l := hi.1.2.1
        have hv_eq : v.length = x + 1 /\ i = l - r := by
          have h1 : (x + 1) * l = x * l + l := succ_mul_eq x l
          have h2 : (x + 2) * l = (x + 1) * l + l := succ_mul_eq (x + 1) l
          have hlt1 : x * l < v.length * l := by omega
          have hlt2 : v.length * l < (x + 2) * l := by omega
          have hge_v : x < v.length := Nat.lt_of_mul_lt_mul_right hlt1
          have hle_v : v.length < x + 2 := Nat.lt_of_mul_lt_mul_right hlt2
          have hvx : v.length = x + 1 := by omega
          rw [hvx, h1] at hsum
          exact And.intro hvx (by omega)
        refine Exists.intro v (And.intro ((mem_Bw_iff phi hl (x + 1) v).mpr
          (And.intro hv_eq.1 hi.2.1)) ?_)
        rw [<- hv_eq.2]; exact hi.1.2.2.2.2.symm

/-- **Lemma 19 (Valyuzhenich 2014, p. 117, valid for all `n = x * l + r >= l^2`):** One-step
recurrences for `alpha` and `beta`. -/
theorem lemma19_alpha_beta_step {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {x r : Nat} (hn : l * l <= x * l + r) (hr1 : 1 <= r) (hrl : r <= l) :
    (r < l -> alphaVal phi hl (x * l + r) = betaVal phi hl (x + 1)) /\
    (r = l -> alphaVal phi hl ((x + 1) * l) = alphaVal phi hl (x + 1)) /\
    (r < l -> betaVal phi hl (x * l + r) = alphaVal phi hl (x * l + r)) /\
    (r = l -> betaVal phi hl ((x + 1) * l) = betaVal phi hl (x + 1)) := by
  have hp5 := prop5_special_partition hql hn hr1 hrl
  let g := fun v => sliceBlock phi v (l - r) 0
  have hbij_sum : forall f : List (Fin 2) -> Nat,
      listSum (Bw phi hl (x + 1)) (fun v => f (g v)) = listSum (Bw phi hl (x * l + r)) f := by
    intro f
    exact listSum_bij (Bw_nodup phi hl (x + 1)) (Bw_nodup phi hl (x * l + r))
      (fun v hv => (hp5.1 v hv).1) hp5.2.1 hp5.2.2 f
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro hlt
    unfold alphaVal betaVal
    rw [<- hbij_sum (gVal phi hl)]
    apply listSum_congr
    intro v hv
    have hv_info := hp5.1 v hv
    have hbu := (mem_Bw_iff phi hl (x * l + r) (g v)).mp hv_info.1
    have hbv := (mem_Bw_iff phi hl (x + 1) v).mp hv
    exact (lemma16_special_unaligned hql (by rw [hbu.1]; exact hn) hbu.2 hv_info.2 hbv.2
      (by rw [hbu.1, hbv.1, succ_mul_eq]; omega)).2.2
  . intro hrl_eq
    have heq_n : (x + 1) * l = x * l + r := by rw [hrl_eq, succ_mul_eq]
    rw [heq_n]
    unfold alphaVal
    rw [<- hbij_sum (gVal phi hl)]
    apply listSum_congr
    intro v hv
    have hv_info := hp5.1 v hv
    have hbu := (mem_Bw_iff phi hl (x * l + r) (g v)).mp hv_info.1
    have hbv := (mem_Bw_iff phi hl (x + 1) v).mp hv
    have hint0 : IsInterpOn phi hl (g v) v 0 0 := by
      have hlr0 : l - r = 0 := by omega
      dsimp only [g]; rw [hlr0] at hv_info |-; exact hv_info.2
    exact lemma17_special_aligned_gVal hql (by rw [hbu.1]; exact hn) hbu.2 hint0 hbv.2
  . intro hlt
    unfold alphaVal betaVal
    apply listSum_congr
    intro u hu
    cases hp5.2.2 u hu with
    | intro v hv =>
      have hv_info := hp5.1 v hv.1
      have hbu := (mem_Bw_iff phi hl (x * l + r) u).mp hu
      have hbv := (mem_Bw_iff phi hl (x + 1) v).mp hv.1
      have h16 := lemma16_special_unaligned hql (by rw [hbu.1]; exact hn) hbu.2
        (by rw [<- hv.2]; exact hv_info.2) hbv.2 (by rw [hbu.1, hbv.1, succ_mul_eq]; omega)
      have hgu := gVal_eq_kVal_add_rVal phi hl u
      omega
  . intro hrl_eq
    have heq_n : (x + 1) * l = x * l + r := by rw [hrl_eq, succ_mul_eq]
    rw [heq_n]
    unfold betaVal
    rw [<- hbij_sum (fun u => kVal phi hl u + tVal phi hl u + rVal phi hl u)]
    apply listSum_congr
    intro v hv
    have hv_info := hp5.1 v hv
    have hbu := (mem_Bw_iff phi hl (x * l + r) (g v)).mp hv_info.1
    have hbv := (mem_Bw_iff phi hl (x + 1) v).mp hv
    have hint0 : IsInterpOn phi hl (g v) v 0 0 := by
      have hlr0 : l - r = 0 := by omega
      dsimp only [g]; rw [hlr0] at hv_info |-; exact hv_info.2
    exact (lemma18_special_aligned_ktr hql (by rw [hbu.1]; exact hn) hbu.2 hint0 hbv.2).2

/-- Scaling invariance of `alpha` and `beta` by `l`: for every `m >= l`, `alpha(m * l) = alpha(m)`
and `beta(m * l) = beta(m)`. (At `m = l`, this gives `alpha(l^2) = alpha(l)` unconditionally!) -/
theorem alpha_beta_mul_l {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {m : Nat} (hm : l <= m) :
    alphaVal phi hl (m * l) = alphaVal phi hl m /\
    betaVal phi hl (m * l) = betaVal phi hl m := by
  have h19 := lemma19_alpha_beta_step hql (x := m - 1) (r := l)
    (by have : (m - 1) * l + l = m * l := by cases m with | zero => omega | succ k => simp [Nat.add_mul]
        rw [this]; exact Nat.mul_le_mul_right l hm) (by omega) (Nat.le_refl l)
  have heq : m - 1 + 1 = m := by omega
  rw [heq] at h19
  exact And.intro (h19.2.1 rfl) (h19.2.2.2 rfl)

/-- Power-of-`l` scaling invariance of `alpha` and `beta` for all `m >= l` and `s : Nat`:
`alpha(m * l ^ s) = alpha(m)` and `beta(m * l ^ s) = beta(m)`. In particular `alpha(l ^ (s + 1)) = alpha(l)`. -/
theorem alpha_beta_mul_pow {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {m : Nat} (hm : l <= m) :
    forall s, alphaVal phi hl (m * l ^ s) = alphaVal phi hl m /\
      betaVal phi hl (m * l ^ s) = betaVal phi hl m := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    have hpow_pos : 1 <= l ^ s := Nat.one_le_pow s l (by omega)
    have hge : l <= m * l ^ s := Nat.le_trans hm (Nat.le_mul_of_pos_right m (by omega))
    have heq : m * l ^ (s + 1) = (m * l ^ s) * l := by rw [Nat.pow_succ, Nat.mul_assoc]
    rw [heq]
    have hstep := alpha_beta_mul_l hql hge
    exact And.intro (hstep.1.trans ih.1) (hstep.2.trans ih.2)

/-- **Lemma 20 (Valyuzhenich 2014, p. 119):** For `n = k * l ^ s + r` (`s >= 1`, `l <= k < l^2`,
`1 <= r <= l^s`), `beta(n) = alpha(n)` when `r < l^s` and `beta(n) = beta(k + 1)` when `r = l^s`. -/
theorem lemma20_beta_recurrence {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) :
    forall s, 1 <= s -> forall k r, l <= k -> k < l * l -> 1 <= r -> r <= l ^ s ->
      (r < l ^ s -> betaVal phi hl (k * l ^ s + r) = alphaVal phi hl (k * l ^ s + r)) /\
      (r = l ^ s -> betaVal phi hl (k * l ^ s + l ^ s) = betaVal phi hl (k + 1)) := by
  intro s
  induction s with
  | zero => intro hs; omega
  | succ s ih =>
    intro _ k r hk1 hk2 hr1 hr2
    refine And.intro ?_ ?_
    . intro hlt
      cases s with
      | zero =>
        rw [Nat.pow_one] at hlt |-
        have hkl : l * l <= k * l := Nat.mul_le_mul_right l hk1
        exact (lemma19_alpha_beta_step hql (x := k) (r := r) (by omega) hr1 (by omega)).2.2.1 hlt
      | succ s' =>
        let q := (r - 1) / l
        let r0 := (r - 1) % l + 1
        have hr_eq : q * l + r0 = r := by
          have hd := div_mul_add_mod (r - 1) l; dsimp only [q, r0]; omega
        let x := k * l ^ (s' + 1) + q
        have hn_eq : k * l ^ (s' + 2) + r = x * l + r0 := by
          have hp : l ^ (s' + 2) = l ^ (s' + 1) * l := Nat.pow_succ l (s' + 1)
          dsimp only [x]; rw [hp, Nat.add_mul, Nat.mul_assoc]; omega
        have hpow_pos : 1 <= l ^ (s' + 1) := Nat.one_le_pow (s' + 1) l (by omega)
        have hge : l * l <= x * l + r0 := by
          have h1 : l <= k * l ^ (s' + 1) := Nat.le_trans hk1 (Nat.le_mul_of_pos_right k (by omega))
          have hx_ge : l <= x := Nat.le_trans h1 (Nat.le_add_right _ _)
          have h2 : l * l <= x * l := Nat.mul_le_mul_right l hx_ge
          omega
        have hr0_1 : 1 <= r0 := by omega
        have hr0_l : r0 <= l := by have := Nat.mod_lt (r - 1) (by omega : 0 < l); dsimp only [r0]; omega
        rw [hn_eq]
        have h19 := lemma19_alpha_beta_step hql hge hr0_1 hr0_l
        by_cases hlt0 : r0 < l
        . exact h19.2.2.1 hlt0
        . have hr0_eq : r0 = l := by omega
          have heq_mul : x * l + r0 = (x + 1) * l := by rw [hr0_eq, succ_mul_eq]
          rw [heq_mul, h19.2.2.2 hr0_eq, h19.2.1 hr0_eq]
          have hq_lt : q + 1 < l ^ (s' + 1) := by
            have hp : l ^ (s' + 2) = l ^ (s' + 1) * l := Nat.pow_succ l (s' + 1)
            have h1 : (q + 1) * l < l ^ (s' + 1) * l := by rw [succ_mul_eq]; rw [hp] at hlt; omega
            exact Nat.lt_of_mul_lt_mul_right h1
          have hx1 : x + 1 = k * l ^ (s' + 1) + (q + 1) := by dsimp only [x]; omega
          rw [hx1]
          exact (ih (Nat.succ_pos s') k (q + 1) hk1 hk2 (Nat.succ_pos q) (Nat.le_of_lt hq_lt)).1 hq_lt
    . intro _
      have heq : k * l ^ (s + 1) + l ^ (s + 1) = (k + 1) * l ^ (s + 1) := (succ_mul_eq k _).symm
      rw [heq]
      exact (alpha_beta_mul_pow hql (by omega : l <= k + 1) (s + 1)).2

/-- **Theorem 2 (Valyuzhenich 2014, p. 112/119):** For `n = k * l ^ s + r` (`s >= 1`,
`l <= k < l^2`, `1 <= r <= l^s`), `alpha(n) = beta(k + 1)` when `r < l^s` and
`alpha(n) = alpha(k + 1)` when `r = l^s`. -/
theorem theorem2_alpha_recurrence {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) :
    forall s, 1 <= s -> forall k r, l <= k -> k < l * l -> 1 <= r -> r <= l ^ s ->
      (r < l ^ s -> alphaVal phi hl (k * l ^ s + r) = betaVal phi hl (k + 1)) /\
      (r = l ^ s -> alphaVal phi hl (k * l ^ s + l ^ s) = alphaVal phi hl (k + 1)) := by
  intro s
  induction s with
  | zero => intro hs; omega
  | succ s ih =>
    intro _ k r hk1 hk2 hr1 hr2
    refine And.intro ?_ ?_
    . intro hlt
      cases s with
      | zero =>
        rw [Nat.pow_one] at hlt |-
        have hkl : l * l <= k * l := Nat.mul_le_mul_right l hk1
        exact (lemma19_alpha_beta_step hql (x := k) (r := r) (by omega) hr1 (by omega)).1 hlt
      | succ s' =>
        let q := (r - 1) / l
        let r0 := (r - 1) % l + 1
        have hr_eq : q * l + r0 = r := by
          have hd := div_mul_add_mod (r - 1) l; dsimp only [q, r0]; omega
        let x := k * l ^ (s' + 1) + q
        have hn_eq : k * l ^ (s' + 2) + r = x * l + r0 := by
          have hp : l ^ (s' + 2) = l ^ (s' + 1) * l := Nat.pow_succ l (s' + 1)
          dsimp only [x]; rw [hp, Nat.add_mul, Nat.mul_assoc]; omega
        have hpow_pos : 1 <= l ^ (s' + 1) := Nat.one_le_pow (s' + 1) l (by omega)
        have hge : l * l <= x * l + r0 := by
          have h1 : l <= k * l ^ (s' + 1) := Nat.le_trans hk1 (Nat.le_mul_of_pos_right k (by omega))
          have hx_ge : l <= x := Nat.le_trans h1 (Nat.le_add_right _ _)
          have h2 : l * l <= x * l := Nat.mul_le_mul_right l hx_ge
          omega
        have hr0_1 : 1 <= r0 := by omega
        have hr0_l : r0 <= l := by have := Nat.mod_lt (r - 1) (by omega : 0 < l); dsimp only [r0]; omega
        rw [hn_eq]
        have h19 := lemma19_alpha_beta_step hql hge hr0_1 hr0_l
        have hx1 : x + 1 = k * l ^ (s' + 1) + (q + 1) := by dsimp only [x]; omega
        by_cases hlt0 : r0 < l
        . rw [h19.1 hlt0, hx1]
          have hq_le : q + 1 <= l ^ (s' + 1) := by
            have hp : l ^ (s' + 2) = l ^ (s' + 1) * l := Nat.pow_succ l (s' + 1)
            have h1 : q * l < l ^ (s' + 1) * l := by rw [hp] at hlt; omega
            exact Nat.lt_of_mul_lt_mul_right h1
          have h20 := lemma20_beta_recurrence hql (s' + 1) (Nat.succ_pos s') k (q + 1)
            hk1 hk2 (Nat.succ_pos q) hq_le
          by_cases hq_lt : q + 1 < l ^ (s' + 1)
          . rw [h20.1 hq_lt]
            exact (ih (Nat.succ_pos s') k (q + 1) hk1 hk2 (Nat.succ_pos q) hq_le).1 hq_lt
          . have hq_eq : q + 1 = l ^ (s' + 1) := by omega
            rw [hq_eq]; exact h20.2 hq_eq
        . have hr0_eq : r0 = l := by omega
          have heq_mul : x * l + r0 = (x + 1) * l := by rw [hr0_eq, succ_mul_eq]
          rw [heq_mul, h19.2.1 hr0_eq, hx1]
          have hq_lt : q + 1 < l ^ (s' + 1) := by
            have hp : l ^ (s' + 2) = l ^ (s' + 1) * l := Nat.pow_succ l (s' + 1)
            have h1 : (q + 1) * l < l ^ (s' + 1) * l := by rw [succ_mul_eq]; rw [hp] at hlt; omega
            exact Nat.lt_of_mul_lt_mul_right h1
          exact (ih (Nat.succ_pos s') k (q + 1) hk1 hk2 (Nat.succ_pos q) (Nat.le_of_lt hq_lt)).1 hq_lt
    . intro _
      have heq : k * l ^ (s + 1) + l ^ (s + 1) = (k + 1) * l ^ (s + 1) := (succ_mul_eq k _).symm
      rw [heq]
      exact (alpha_beta_mul_pow hql (by omega : l <= k + 1) (s + 1)).1

/-- **Main Theorem 3 (Valyuzhenich 2014, p. 120; unconditionally closed at `k = l, r = 1`):**
Exact permutation complexity formula for every `n = k * l ^ s + r` (`s >= 1`, `l <= k < l^2`,
`1 <= r <= l^s`). -/
theorem theorem3_main_complexity {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) :
    forall s, 1 <= s -> forall k r, l <= k -> k < l * l -> 1 <= r -> r <= l ^ s ->
      (2 <= r ->
        lambdaVal phi hl (k * l ^ s + r) =
          (r - 1) * muVal phi hl (k + 2) +
          (l ^ s - r + 1) * chiVal phi hl (k + 1) -
          betaVal phi hl (k + 1)) /\
      (r = 1 ->
        lambdaVal phi hl (k * l ^ s + 1) =
          l ^ s * chiVal phi hl (k + 1) - alphaVal phi hl k) := by
  intro s hs k r hk1 hk2 hr1 hr2
  have hchi := theorem1_chi_recurrence hql s hs k r hk1 hk2 hr1 hr2
  refine And.intro ?_ ?_
  . intro hr_ge2
    have hn_eq : k * l ^ s + r = (k * l ^ s + (r - 1)) + 1 := by omega
    rw [hn_eq, lambdaVal_eq_chi_sub_alpha hql, <- hn_eq, hchi]
    have h2 := (theorem2_alpha_recurrence hql s hs k (r - 1) hk1 hk2 (by omega) (by omega)).1 (by omega)
    rw [h2]
  . intro hr_eq
    rw [lambdaVal_eq_chi_sub_alpha hql]
    have hchi1 := theorem1_chi_recurrence hql s hs k 1 hk1 hk2 (by omega)
      (Nat.one_le_pow s l (by omega))
    simp only [Nat.sub_self, Nat.zero_mul, Nat.zero_add] at hchi1
    have hls : l ^ s - 1 + 1 = l ^ s := by have := Nat.one_le_pow s l (by omega); omega
    rw [hls] at hchi1
    rw [hchi1, (alpha_beta_mul_pow hql hk1 s).1]

/-- Decomposition form of **Main Theorem 3** for every `n >= l * l + 1`, using the canonical
decomposition `(decompS hl n, decompK hl n, decompR hl n)`. -/
theorem theorem3_main_complexity_decomp {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {n : Nat} (hn : l * l + 1 <= n) :
    let s := decompS hl n
    let k := decompK hl n
    let r := decompR hl n
    (2 <= r ->
      lambdaVal phi hl n =
        (r - 1) * muVal phi hl (k + 2) +
        (l ^ s - r + 1) * chiVal phi hl (k + 1) -
        betaVal phi hl (k + 1)) /\
    (r = 1 ->
      lambdaVal phi hl n = l ^ s * chiVal phi hl (k + 1) - alphaVal phi hl k) := by
  have hd := decomp_spec hl hn
  dsimp only at hd |-
  have h3 := theorem3_main_complexity hql (decompS hl n) hd.1 (decompK hl n) (decompR hl n)
    hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
  refine And.intro ?_ ?_
  . intro hr2
    have h1 := h3.1 hr2
    rwa [<- hd.2.2.2.2.2] at h1
  . intro hr1
    have h2 := h3.2 hr1
    have heq : decompK hl n * l ^ decompS hl n + 1 = n := by rw [<- hr1]; exact hd.2.2.2.2.2.symm
    rwa [heq] at h2

/-! ## Section 4: Proposition 7, Lemma 21, and Computable Algorithm 1 (Section 8) -/

/-- **Proposition 7 (Valyuzhenich 2014, p. 122):** Two occurrences `(u, m1)` and `(u, m2)` with
`m1 % l = m2 % l`, identical ancestor factor `u'`, and equal ancestor permutations generate equal
permutations (covering both `t' < s'` and same-block `t' = s'`). -/
theorem prop7_equal_mod_same_anc_perm {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {m1 m2 n : Nat} (hn : 1 <= n)
    (hmod : m1 % l = m2 % l)
    (heq : factor (omegaOf phi hl) m1 n = factor (omegaOf phi hl) m2 n)
    (hanc_eq : factor (omegaOf phi hl) (ancStart l m1) (ancLen l m1 n) =
               factor (omegaOf phi hl) (ancStart l m2) (ancLen l m1 n))
    (hperm : permAt phi hl (ancStart l m1) (ancLen l m1 n) =
             permAt phi hl (ancStart l m2) (ancLen l m1 n)) :
    permAt phi hl m1 n = permAt phi hl m2 n := by
  have hanc_pt : forall t, t < n ->
      omegaOf phi hl ((m1 + t) / l) = omegaOf phi hl ((m2 + t) / l) := by
    intro t ht
    have hd1 := div_mul_add_mod m1 l
    have hd2 := div_mul_add_mod m2 l
    have ht1 := div_mul_add_mod (m1 + t) l
    have ht2 := div_mul_add_mod (m2 + t) l
    have hrm1 := Nat.mod_lt (m1 + t) (by omega : 0 < l)
    have hrm2 := Nat.mod_lt (m2 + t) (by omega : 0 < l)
    have hmod_t : (m1 + t) % l = (m2 + t) % l := by
      rw [Nat.add_mod, hmod, <- Nat.add_mod]
    have hdiff_eq : (m1 + t) / l - m1 / l = (m2 + t) / l - m2 / l :=
      sub_div_eq_of_mod_eq (by omega) hmod
    have hlt_k : (m1 + t) / l - m1 / l < ancLen l m1 n := by
      unfold ancLen
      have hle : (m1 + t) / l <= (m1 + n - 1) / l := Nat.div_le_div_right (by omega)
      have hge : m1 / l <= (m1 + t) / l := Nat.div_le_div_right (by omega)
      omega
    have hpt := ((factor_eq_iff (omegaOf phi hl) _ _ _).mp hanc_eq) ((m1 + t) / l - m1 / l) hlt_k
    have h1 : ancStart l m1 + ((m1 + t) / l - m1 / l) = (m1 + t) / l := by
      unfold ancStart; have := Nat.div_le_div_right (c := l) (a := m1) (b := m1 + t) (by omega); omega
    have h2 : ancStart l m2 + ((m1 + t) / l - m1 / l) = (m2 + t) / l := by
      rw [hdiff_eq]; unfold ancStart
      have := Nat.div_le_div_right (c := l) (a := m2) (b := m2 + t) (by omega); omega
    rw [h1, h2] at hpt; exact hpt
  have hperm_rel := (permAt_eq_iff hql (ancStart l m1) (ancStart l m2) (ancLen l m1 n)).mp hperm
  rw [permAt_eq_iff hql]
  intro t s hts hsn
  cases same_partition_rel_or_aligned hql heq hmod hanc_pt hts hsn with
  | inl hiff => exact hiff
  | inr hal =>
    cases hal with
    | intro t' ht' =>
      cases ht' with
      | intro s' hs' =>
        cases hs' with
        | intro r hr =>
          rw [hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1]
          rw [lemma4_lift_lexLt hql hr.2.2.2.2.2.2.2.1 hr.2.2.1,
              lemma4_lift_lexLt hql hr.2.2.2.2.2.2.2.2.1 hr.2.2.1]
          exact hperm_rel t' s' hr.1 hr.2.1

/-- **Lemma 21, Part 1 (Valyuzhenich 2014, p. 122):** Every factor of length `<= 2` generates a
unique permutation (independent of occurrence index). -/
theorem lemma21_part1 {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {m1 m2 n : Nat} (hn : n <= 2)
    (heq : factor (omegaOf phi hl) m1 n = factor (omegaOf phi hl) m2 n) :
    permAt phi hl m1 n = permAt phi hl m2 n := by
  rw [permAt_eq_iff hql]
  intro t s hts hsn
  have ht0 : t = 0 := by omega
  have hs1 : s = 1 := by omega
  rw [ht0, hs1]; simp only [Nat.add_zero]
  have h0 : omegaOf phi hl m1 = omegaOf phi hl m2 := by
    have := ((factor_eq_iff (omegaOf phi hl) m1 m2 n).mp heq) 0 (by omega)
    simpa using this
  rw [lexLt_adj_iff hql m1, lexLt_adj_iff hql m2, h0]

/-- **Lemma 21, Part 3 (Valyuzhenich 2014, p. 123):** Every permutation generated by a nonempty
factor `u` of length `<= l + 1` is realized by an occurrence of `u` inside `phi^4(0)`
(`m + |u| <= l^4`). -/
theorem lemma21_part3 {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {u : List (Fin 2)} (hu1 : 1 <= u.length) (hu : u.length <= l + 1)
    {p : List Nat} (hp : Membership.mem (Hu phi hl u) p) :
    Exists fun m => m + u.length <= l ^ 4 /\
      factor (omegaOf phi hl) m u.length = u /\
      permAt phi hl m u.length = p := by
  cases (mem_Hu_iff hql u p).mp hp with
  | intro m1 hm1 =>
    let m1' := ancStart l m1
    let k := ancLen l m1 u.length
    let i := ancOffset l m1
    let j := ancRight l m1 u.length
    have hmul : k * l = u.length + i + j := ancLen_mul_eq hl m1 u.length hu1
    have hi_lt : i < l := Nat.mod_lt m1 (by omega)
    have hj_lt : j < l := by unfold j ancRight; omega
    have hk1 : 1 <= k := by unfold k ancLen; omega
    have hk2 : k <= 2 := by
      have hlt : k * l < 3 * l := by omega
      have := Nat.lt_of_mul_lt_mul_right hlt; omega
    let v := factor (omegaOf phi hl) m1' k
    -- Locate an occurrence `m0` of `v` inside `phi^3(0) = factor w 0 (l^3)`.
    have hsub3 : Exists fun m0 => m0 + k <= l ^ 3 /\ factor (omegaOf phi hl) m0 k = v := by
      have hfac2 : IsFactorOf [omegaOf phi hl m1', omegaOf phi hl (m1' + 1)] (omegaOf phi hl) := by
        refine Exists.intro m1' ?_
        simp [factor]
      have hs3 := lemma21_part2 hql (omegaOf phi hl m1') (omegaOf phi hl (m1' + 1)) hfac2
      rw [iterApply_b0_eq_factor hl hql.prol 3] at hs3
      cases hs3 with
      | intro m0 hm0 =>
        simp only [List.length_cons, List.length_nil, factor_length] at hm0
        have hf2 := factor_drop_take (omegaOf phi hl) 0 (l ^ 3) m0 2 hm0.1
        rw [Nat.zero_add, hm0.2] at hf2
        refine Exists.intro m0 (And.intro (by omega) ?_)
        rw [factor_eq_iff]
        intro t ht
        have hpt := ((factor_eq_iff (omegaOf phi hl) m0 m1' 2).mp
          (by rw [<- hf2]; simp [factor])) t (by omega)
        exact hpt
    cases hsub3 with
    | intro m0 hm0 =>
      let m := m0 * l + i
      have ho := occ_isInterpOn (hl := hl) hql.prol m1 u.length hu1
      rw [hm1.1] at ho
      have hv_len : v.length = k := factor_length _ _ _
      have hf_m : factor (omegaOf phi hl) m u.length = u :=
        factor_of_interp (hl := hl) hql.prol ho.2.2.2.1 ho.2.2.2.2 (by rw [hv_len]; exact hm0.2)
      have hm_bnd : m + u.length <= l ^ 4 := by
        have hp4 : l ^ 4 = l ^ 3 * l := by rw [Nat.pow_succ]
        have hle_m : (m0 + k) * l <= l ^ 3 * l := Nat.mul_le_mul_right l hm0.1
        dsimp only [m]; rw [hp4]; rw [Nat.add_mul] at hle_m; omega
      have hmod : m % l = m1 % l := by
        dsimp only [m, i, ancOffset]; exact mul_l_add_mod m0 (m1 % l) l hi_lt
      have hst_m : ancStart l m = m0 := by
        unfold ancStart; dsimp only [m]; exact mul_l_add_div m0 i l hi_lt
      have hlen_m : ancLen l m u.length = k := by
        have hdm := ancLen_mul_eq hl m u.length hu1
        have hrm : ancRight l m u.length = j := by
          dsimp only [j]; unfold ancRight
          have hm_mod : (m + u.length - 1) % l = (m1 + u.length - 1) % l := by
            have he1 : m + u.length - 1 = m + (u.length - 1) := by omega
            have he2 : m1 + u.length - 1 = m1 + (u.length - 1) := by omega
            rw [he1, he2, Nat.add_mod, hmod, <- Nat.add_mod]
          rw [hm_mod]
        have hofm : ancOffset l m = i := hmod
        rw [hrm, hofm] at hdm
        exact Nat.eq_of_mul_eq_mul_right (by omega) (hdm.trans hmul.symm)
      have hanc_eq : factor (omegaOf phi hl) (ancStart l m) (ancLen l m u.length) =
          factor (omegaOf phi hl) (ancStart l m1) (ancLen l m u.length) := by
        rw [hst_m, hlen_m]; exact hm0.2
      have hperm_anc : permAt phi hl (ancStart l m) (ancLen l m u.length) =
          permAt phi hl (ancStart l m1) (ancLen l m u.length) := by
        rw [hst_m, hlen_m]
        exact lemma21_part1 hql hk2 hm0.2
      have hperm_m := prop7_equal_mod_same_anc_perm hql hu1 hmod (hf_m.trans hm1.1.symm)
        hanc_eq hperm_anc
      exact Exists.intro m (And.intro hm_bnd (And.intro hf_m (hperm_m.trans hm1.2)))

/-- **Lemma 21, Part 4 (Valyuzhenich 2014, p. 123):** Every permutation generated by a nonempty
factor `u` of length `<= l^2 + 1` is realized by an occurrence of `u` inside `phi^5(0)`
(`m + |u| <= l^5`). -/
theorem lemma21_part4 {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {u : List (Fin 2)} (hu1 : 1 <= u.length) (hu : u.length <= l * l + 1)
    {p : List Nat} (hp : Membership.mem (Hu phi hl u) p) :
    Exists fun m => m + u.length <= l ^ 5 /\
      factor (omegaOf phi hl) m u.length = u /\
      permAt phi hl m u.length = p := by
  cases (mem_Hu_iff hql u p).mp hp with
  | intro m1 hm1 =>
    let m1' := ancStart l m1
    let k := ancLen l m1 u.length
    let i := ancOffset l m1
    let j := ancRight l m1 u.length
    have hmul : k * l = u.length + i + j := ancLen_mul_eq hl m1 u.length hu1
    have hi_lt : i < l := Nat.mod_lt m1 (by omega)
    have hj_lt : j < l := by unfold j ancRight; omega
    have hk1 : 1 <= k := by unfold k ancLen; omega
    have hk_le : k <= l + 1 := by
      have hlt : k * l < (l + 2) * l := by
        rw [succ_mul_eq (l + 1) l, succ_mul_eq l l]; omega
      have := Nat.lt_of_mul_lt_mul_right hlt; omega
    let v := factor (omegaOf phi hl) m1' k
    have hv_len : v.length = k := factor_length _ _ _
    have hp'_mem : Membership.mem (Hu phi hl v) (permAt phi hl m1' k) := by
      rw [mem_Hu_iff hql]
      exact Exists.intro m1' (And.intro (by rw [hv_len]) (by rw [hv_len]))
    cases lemma21_part3 hql (by rw [hv_len]; exact hk1) (by rw [hv_len]; exact hk_le) hp'_mem with
    | intro m0 hm0 =>
      rw [hv_len] at hm0
      let m := m0 * l + i
      have ho := occ_isInterpOn (hl := hl) hql.prol m1 u.length hu1
      rw [hm1.1] at ho
      have hf_m : factor (omegaOf phi hl) m u.length = u :=
        factor_of_interp (hl := hl) hql.prol ho.2.2.2.1 ho.2.2.2.2 (by rw [hv_len]; exact hm0.2.1)
      have hm_bnd : m + u.length <= l ^ 5 := by
        have hp5 : l ^ 5 = l ^ 4 * l := by rw [Nat.pow_succ]
        have hle_m : (m0 + k) * l <= l ^ 4 * l := Nat.mul_le_mul_right l hm0.1
        dsimp only [m]; rw [hp5]; rw [Nat.add_mul] at hle_m; omega
      have hmod : m % l = m1 % l := by
        dsimp only [m, i, ancOffset]; exact mul_l_add_mod m0 (m1 % l) l hi_lt
      have hst_m : ancStart l m = m0 := by
        unfold ancStart; dsimp only [m]; exact mul_l_add_div m0 i l hi_lt
      have hlen_m : ancLen l m u.length = k := by
        have hdm := ancLen_mul_eq hl m u.length hu1
        have hrm : ancRight l m u.length = j := by
          dsimp only [j]; unfold ancRight
          have hm_mod : (m + u.length - 1) % l = (m1 + u.length - 1) % l := by
            have he1 : m + u.length - 1 = m + (u.length - 1) := by omega
            have he2 : m1 + u.length - 1 = m1 + (u.length - 1) := by omega
            rw [he1, he2, Nat.add_mod, hmod, <- Nat.add_mod]
          rw [hm_mod]
        have hofm : ancOffset l m = i := hmod
        rw [hrm, hofm] at hdm
        exact Nat.eq_of_mul_eq_mul_right (by omega) (hdm.trans hmul.symm)
      have hanc_eq : factor (omegaOf phi hl) (ancStart l m) (ancLen l m u.length) =
          factor (omegaOf phi hl) (ancStart l m1) (ancLen l m u.length) := by
        rw [hst_m, hlen_m]; exact hm0.2.1
      have hperm_anc : permAt phi hl (ancStart l m) (ancLen l m u.length) =
          permAt phi hl (ancStart l m1) (ancLen l m u.length) := by
        rw [hst_m, hlen_m]; exact hm0.2.2
      have hperm_m := prop7_equal_mod_same_anc_perm hql hu1 hmod (hf_m.trans hm1.1.symm)
        hanc_eq hperm_anc
      exact Exists.intro m (And.intro hm_bnd (And.intro hf_m (hperm_m.trans hm1.2)))

/-- Fast prefix-backed lexicographic comparison using precomputed `pref = phi^6(0)`. -/
def fastLexLt (pref : List (Fin 2)) (l i j : Nat) : Bool :=
  if i = j then false
  else
    let win := (if i < j then j - i else i - j) * (l * l)
    wordLtBool ((pref.drop i).take win) ((pref.drop j).take win)

/-- Fast prefix-backed permutation computation at occurrence `(m, n)` from `pref = phi^6(0)`. -/
def fastPermAt (pref : List (Fin 2)) (l m n : Nat) : List Nat :=
  (List.range n).map fun t =>
    1 + ((List.range n).filter fun s => fastLexLt pref l (m + s) (m + t)).length

/-- Fast computable conjugacy predicate matching `IsConjugate` on valid permutations (Lemma 6). -/
def isConjFast (p q : List Nat) : Bool :=
  if h : 2 <= p.length then
    decide (p[0]'(by omega) + 1 = p[p.length - 1]'(by omega) \/
            p[p.length - 1]'(by omega) + 1 = p[0]'(by omega)) &&
    decide (q = swapEnds p)
  else false

/-- Soundness and completeness of `isConjFast` on valid permutations. -/
theorem isConjFast_eq_true_iff {p q : List Nat} (hp : IsPerm p p.length) :
    isConjFast p q = true <-> IsConjugate p q := by
  unfold isConjFast
  by_cases h2 : 2 <= p.length
  . simp only [h2, dite_true, Bool.and_eq_true, decide_eq_true_eq]
    rw [lemma6_conjugate_iff_abs_diff_one]
    constructor
    . intro h; exact Exists.intro h2 (And.intro hp (And.intro h.1 h.2))
    . intro h; cases h with | intro _ hh => exact And.intro hh.2.1 hh.2.2
  . simp only [h2, dite_false, Bool.false_eq_true, false_iff]
    intro hc; exact h2 hc.len_ge

/-- Equivalence between `fastPermAt (iterApply phi 6 [b0])` and `permAt` on the Algorithm 1 range. -/
theorem fastPermAt_eq_permAt {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {m n : Nat} (hn : n <= l * l + 1) (hm : m + n <= l ^ 5) :
    fastPermAt (iterApply phi 6 [b0]) l m n = permAt phi hl m n := by
  have hpref : iterApply phi 6 [b0] = factor (omegaOf phi hl) 0 (l ^ 6) :=
    iterApply_b0_eq_factor hl hql.prol 6
  have hl45 : l ^ 5 + l ^ 4 <= l ^ 6 := by
    have h45 : l ^ 4 <= l ^ 5 := by
      rw [Nat.pow_succ l 4]; exact Nat.le_mul_of_pos_right _ (by omega)
    have h56 : l ^ 5 * 2 <= l ^ 6 := by
      rw [Nat.pow_succ l 5]; exact Nat.mul_le_mul_left (l ^ 5) hl
    omega
  unfold fastPermAt permAt
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range] at ht
  congr 2
  apply List.filter_congr
  intro s hs
  rw [List.mem_range] at hs
  unfold fastLexLt lexLtDec
  by_cases heq : m + s = m + t
  . simp [heq]
  . simp only [heq, ite_false]
    have hdiff_le : (if m + s < m + t then m + t - (m + s) else m + s - (m + t)) <= l * l := by
      by_cases hst : m + s < m + t <;> simp only [hst, ite_true, ite_false] <;> omega
    have hwin_le : (if m + s < m + t then m + t - (m + s) else m + s - (m + t)) * (l * l) <= l ^ 4 := by
      have h4 : l ^ 4 = (l * l) * (l * l) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
      rw [h4]; exact Nat.mul_le_mul_right (l * l) hdiff_le
    rw [hpref, factor_drop_take (omegaOf phi hl) 0 (l ^ 6) (m + s) _ (by omega),
        factor_drop_take (omegaOf phi hl) 0 (l ^ 6) (m + t) _ (by omega),
        Nat.zero_add, Nat.zero_add]

/-- **Algorithm 1 (Valyuzhenich 2014, p. 121):** Computable enumeration of `F_w(n)` from `phi^5(0)`. -/
def alg1Fw {l : Nat} (phi : UniformMorphism 2 l) (_hl : 2 <= l) (n : Nat) : List (List (Fin 2)) :=
  let pref := iterApply phi 6 [b0]
  dedup ((List.range (l ^ 5 - n + 1)).map fun m => (pref.drop m).take n)

/-- **Algorithm 1:** Computable enumeration of `H_u` from `phi^5(0)` and `phi^6(0)` windows. -/
def alg1Hu {l : Nat} (phi : UniformMorphism 2 l) (_hl : 2 <= l) (u : List (Fin 2)) :
    List (List Nat) :=
  let pref := iterApply phi 6 [b0]
  dedup (((List.range (l ^ 5 - u.length + 1)).filter fun m =>
    decide ((pref.drop m).take u.length = u)).map fun m => fastPermAt pref l m u.length)

/-- **Algorithm 1:** Computable enumeration of `Perm(n)` from `phi^5(0)`. -/
def alg1PermSet {l : Nat} (phi : UniformMorphism 2 l) (_hl : 2 <= l) (n : Nat) : List (List Nat) :=
  let pref := iterApply phi 6 [b0]
  dedup ((List.range (l ^ 5 - n + 1)).map fun m => fastPermAt pref l m n)

/-- Computable conjugacy-membership check against a list `S`. -/
def alg1HasConj (S : List (List Nat)) (p : List Nat) : Bool :=
  S.any (fun q => isConjFast p q)

/-- Computable `M_u` via Algorithm 1. -/
def alg1Mu {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (u : List (Fin 2)) : List (List Nat) :=
  let h := alg1Hu phi hl u
  h.filter fun p => !(alg1HasConj h p)

/-- Computable `C_u` via Algorithm 1. -/
def alg1Cu {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (u : List (Fin 2)) : List (List Nat) :=
  let h := alg1Hu phi hl u
  h.filter fun p => alg1HasConj h p

/-- Computable `N_u` lower representatives via Algorithm 1. -/
def alg1NuRep {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (u : List (Fin 2)) :
    List (List Nat) :=
  (alg1Cu phi hl u).filter isLowerConj

/-- Computable `chi(n)` via Algorithm 1. -/
def alg1Chi {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (n : Nat) : Nat :=
  listSum (alg1Fw phi hl n) (fun u => (alg1Hu phi hl u).length)

/-- Computable `mu(n)` via Algorithm 1. -/
def alg1MuVal {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (n : Nat) : Nat :=
  listSum (alg1Fw phi hl n) (fun u => (alg1Mu phi hl u).length + (alg1NuRep phi hl u).length)

/-- Computable `lambda(n)` via Algorithm 1. -/
def alg1Lambda {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (n : Nat) : Nat :=
  (alg1PermSet phi hl n).length

/-- Computable `B(n)` via Algorithm 1. -/
def alg1Bw {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (n : Nat) : List (List (Fin 2)) :=
  let f1 := alg1Fw phi hl (n + 1)
  (alg1Fw phi hl n).filter fun v =>
    decide (Membership.mem f1 (v ++ [b0])) && decide (Membership.mem f1 (v ++ [b1]))

/-- Computable `G_v` via Algorithm 1. -/
def alg1Gv {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2)) : List (List Nat) :=
  let h1 := alg1Hu phi hl (v ++ [b1])
  (alg1Hu phi hl (v ++ [b0])).filter fun p => decide (Membership.mem h1 p)

/-- Computable `K_v` via Algorithm 1. -/
def alg1Kv {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2)) : List (List Nat) :=
  let hb := alg1Hu phi hl (v ++ [otherBit v])
  (alg1Mu phi hl (v ++ [firstBit v])).filter fun p => decide (Membership.mem hb p)

/-- Computable `T_v` via Algorithm 1. -/
def alg1Tv {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2)) : List (List Nat) :=
  let hb := alg1Hu phi hl (v ++ [otherBit v])
  (alg1Mu phi hl (v ++ [firstBit v])).filter fun p => alg1HasConj hb p

/-- Computable `R_v` via Algorithm 1. -/
def alg1Rv {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (v : List (Fin 2)) : List (List Nat) :=
  let hb := alg1Hu phi hl (v ++ [otherBit v])
  (alg1Cu phi hl (v ++ [firstBit v])).filter fun p => decide (Membership.mem hb p)

/-- Computable `alpha(n)` via Algorithm 1. -/
def alg1Alpha {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (n : Nat) : Nat :=
  listSum (alg1Bw phi hl n) (fun v => (alg1Gv phi hl v).length)

/-- Computable `beta(n)` via Algorithm 1. -/
def alg1Beta {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (n : Nat) : Nat :=
  listSum (alg1Bw phi hl n) (fun v =>
    (alg1Kv phi hl v).length + (alg1Tv phi hl v).length + (alg1Rv phi hl v).length)

private theorem sq_add_one_le_pow5 {l : Nat} (hl : 2 <= l) : l * l + 1 <= l ^ 5 := by
  have h2 : l * l <= l ^ 2 := by simp [Nat.pow_succ]
  have h3 : l ^ 2 * 2 <= l ^ 3 := by rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ hl
  have h4 : l ^ 3 <= l ^ 4 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h5 : l ^ 4 <= l ^ 5 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hsq := sq_ge_four hl
  omega

private theorem pow5_le_pow6 {l : Nat} (hl : 2 <= l) : l ^ 5 <= l ^ 6 := by
  rw [Nat.pow_succ l 5]; exact Nat.le_mul_of_pos_right _ (by omega)

/-- Soundness and completeness of `alg1Fw` for all `1 <= n <= l^2 + 1`. -/
theorem alg1Fw_mem_iff {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {n : Nat} (hn1 : 1 <= n) (hn2 : n <= l * l + 1) (u : List (Fin 2)) :
    Membership.mem (alg1Fw phi hl n) u <-> Membership.mem (Fw phi hl n) u := by
  have hpref : iterApply phi 6 [b0] = factor (omegaOf phi hl) 0 (l ^ 6) :=
    iterApply_b0_eq_factor hl hql.prol 6
  have hn5 : n <= l ^ 5 := by have := sq_add_one_le_pow5 hl; omega
  have h56 := pow5_le_pow6 hl
  unfold alg1Fw
  rw [mem_dedup, List.mem_map, mem_Fw_iff]
  constructor
  . intro h
    cases h with
    | intro m hm =>
      rw [List.mem_range] at hm
      have hfac := factor_drop_take (omegaOf phi hl) 0 (l ^ 6) m n (by omega)
      rw [Nat.zero_add, <- hpref] at hfac
      rw [<- hm.2, hfac]
      exact And.intro (factor_length _ m n) (Exists.intro m (by rw [factor_length]))
  . intro h
    cases h.2 with
    | intro m1 hm1 =>
      have hp_mem : Membership.mem (Hu phi hl u) (permAt phi hl m1 u.length) :=
        (mem_Hu_iff hql u _).mpr (Exists.intro m1 (And.intro hm1 rfl))
      cases lemma21_part4 hql (by rw [h.1]; exact hn1) (by rw [h.1]; exact hn2) hp_mem with
      | intro m hm =>
        rw [h.1] at hm
        refine Exists.intro m (And.intro (by rw [List.mem_range]; omega) ?_)
        have hfac := factor_drop_take (omegaOf phi hl) 0 (l ^ 6) m n (by omega)
        rw [Nat.zero_add, <- hpref] at hfac
        rw [hfac]; exact hm.2.1

/-- Soundness and completeness of `alg1Hu` for all nonempty `u` with `|u| <= l^2 + 1`. -/
theorem alg1Hu_mem_iff {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {u : List (Fin 2)} (hu1 : 1 <= u.length) (hu2 : u.length <= l * l + 1)
    (p : List Nat) :
    Membership.mem (alg1Hu phi hl u) p <-> Membership.mem (Hu phi hl u) p := by
  have hpref : iterApply phi 6 [b0] = factor (omegaOf phi hl) 0 (l ^ 6) :=
    iterApply_b0_eq_factor hl hql.prol 6
  have hn5 : u.length <= l ^ 5 := by have := sq_add_one_le_pow5 hl; omega
  have h56 := pow5_le_pow6 hl
  unfold alg1Hu
  rw [mem_dedup, List.mem_map, mem_Hu_iff hql]
  constructor
  . intro h
    cases h with
    | intro m hm =>
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
      have hmb : m + u.length <= l ^ 5 := by omega
      have hfac := factor_drop_take (omegaOf phi hl) 0 (l ^ 6) m u.length (by omega)
      rw [Nat.zero_add, <- hpref] at hfac
      rw [hfac] at hm
      rw [fastPermAt_eq_permAt hql hu2 hmb] at hm
      exact Exists.intro m (And.intro hm.1.2 hm.2)
  . intro h
    cases lemma21_part4 hql hu1 hu2 ((mem_Hu_iff hql u p).mpr h) with
    | intro m hm =>
      refine Exists.intro m (And.intro ?_ ?_)
      . simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
        refine And.intro (by omega) ?_
        have hfac := factor_drop_take (omegaOf phi hl) 0 (l ^ 6) m u.length (by omega)
        rw [Nat.zero_add, <- hpref] at hfac
        rw [hfac]; exact hm.2.1
      . rw [fastPermAt_eq_permAt hql hu2 hm.1]; exact hm.2.2

/-- Soundness and completeness of `alg1PermSet` for all `1 <= n <= l^2 + 1`. -/
theorem alg1PermSet_mem_iff {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {n : Nat} (hn1 : 1 <= n) (hn2 : n <= l * l + 1) (p : List Nat) :
    Membership.mem (alg1PermSet phi hl n) p <-> Membership.mem (PermSet phi hl n) p := by
  have hn5 : n <= l ^ 5 := by have := sq_add_one_le_pow5 hl; omega
  unfold alg1PermSet
  rw [mem_dedup, List.mem_map, mem_PermSet_iff hql]
  constructor
  . intro h
    cases h with
    | intro m hm =>
      rw [List.mem_range] at hm
      rw [fastPermAt_eq_permAt hql hn2 (by omega)] at hm
      exact Exists.intro m hm.2
  . intro h
    cases h with
    | intro m1 hm1 =>
      let u := factor (omegaOf phi hl) m1 n
      have hulen : u.length = n := factor_length _ m1 n
      have hp_u : Membership.mem (Hu phi hl u) p :=
        (mem_Hu_iff hql u p).mpr (Exists.intro m1 (And.intro (by rw [hulen]) (by rw [hulen]; exact hm1)))
      cases lemma21_part4 hql (by rw [hulen]; exact hn1) (by rw [hulen]; exact hn2) hp_u with
      | intro m hm =>
        rw [hulen] at hm
        refine Exists.intro m (And.intro (by rw [List.mem_range]; omega) ?_)
        rw [fastPermAt_eq_permAt hql hn2 hm.1]; exact hm.2.2

private theorem alg1HasConj_iff {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {u : List (Fin 2)} (hu1 : 1 <= u.length) (hu2 : u.length <= l * l + 1)
    {p : List Nat} (hp : IsPerm p p.length) :
    alg1HasConj (alg1Hu phi hl u) p = true <-> HasConjIn (Hu phi hl u) p := by
  unfold alg1HasConj HasConjIn
  rw [List.any_eq_true]
  constructor
  . intro h
    cases h with
    | intro q hq =>
      exact Exists.intro q (And.intro ((alg1Hu_mem_iff hql hu1 hu2 q).mp hq.1)
        ((isConjFast_eq_true_iff hp).mp hq.2))
  . intro h
    cases h with
    | intro q hq =>
      exact Exists.intro q (And.intro ((alg1Hu_mem_iff hql hu1 hu2 q).mpr hq.1)
        ((isConjFast_eq_true_iff hp).mpr hq.2))

private theorem isPerm_of_mem_Hu {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {u : List (Fin 2)} {p : List Nat}
    (hp : Membership.mem (Hu phi hl u) p) : IsPerm p p.length := by
  cases (mem_Hu_iff hql u p).mp hp with
  | intro m hm =>
    rw [<- hm.2, permAt_length]
    exact permAt_isPerm hql m u.length

/-- Soundness and completeness of `alg1Mu`, `alg1Cu`, and `alg1NuRep` for `1 <= |u| <= l^2 + 1`. -/
theorem alg1_Mu_Cu_NuRep_mem_iff {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {u : List (Fin 2)} (hu1 : 1 <= u.length) (hu2 : u.length <= l * l + 1)
    (p : List Nat) :
    (Membership.mem (alg1Mu phi hl u) p <-> Membership.mem (Mu phi hl u) p) /\
    (Membership.mem (alg1Cu phi hl u) p <-> Membership.mem (Cu phi hl u) p) /\
    (Membership.mem (alg1NuRep phi hl u) p <-> Membership.mem (NuRep phi hl u) p) := by
  have hmu : Membership.mem (alg1Mu phi hl u) p <-> Membership.mem (Mu phi hl u) p := by
    unfold alg1Mu
    rw [List.mem_filter, mem_Mu_iff, Bool.not_eq_true', alg1Hu_mem_iff hql hu1 hu2 p]
    constructor
    . intro h
      have hpm := isPerm_of_mem_Hu hql h.1
      refine And.intro h.1 ?_
      intro hc
      have ht := (alg1HasConj_iff hql hu1 hu2 hpm).mpr hc
      rw [h.2] at ht; cases ht
    . intro h
      have hpm := isPerm_of_mem_Hu hql h.1
      refine And.intro h.1 ?_
      cases hc : alg1HasConj (alg1Hu phi hl u) p with
      | false => rfl
      | true => exact False.elim (h.2 ((alg1HasConj_iff hql hu1 hu2 hpm).mp hc))
  have hcu : Membership.mem (alg1Cu phi hl u) p <-> Membership.mem (Cu phi hl u) p := by
    unfold alg1Cu
    rw [List.mem_filter, mem_Cu_iff, alg1Hu_mem_iff hql hu1 hu2 p]
    constructor
    . intro h
      exact And.intro h.1 ((alg1HasConj_iff hql hu1 hu2 (isPerm_of_mem_Hu hql h.1)).mp h.2)
    . intro h
      exact And.intro h.1 ((alg1HasConj_iff hql hu1 hu2 (isPerm_of_mem_Hu hql h.1)).mpr h.2)
  have hnu : Membership.mem (alg1NuRep phi hl u) p <-> Membership.mem (NuRep phi hl u) p := by
    unfold alg1NuRep NuRep
    simp only [List.mem_filter, hcu]
  exact And.intro hmu (And.intro hcu hnu)

/-- **Algorithm 1 Correctness (Part 1):** Exact equality of `alg1Chi`, `alg1MuVal`, and `alg1Lambda`
with `chiVal`, `muVal`, and `lambdaVal` for all `1 <= n <= l^2 + 1`. -/
theorem alg1_chi_mu_lambda_eq {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {n : Nat} (hn1 : 1 <= n) (hn2 : n <= l * l + 1) :
    alg1Chi phi hl n = chiVal phi hl n /\
    alg1MuVal phi hl n = muVal phi hl n /\
    alg1Lambda phi hl n = lambdaVal phi hl n := by
  have hfw_nd : (alg1Fw phi hl n).Nodup := dedup_nodup _
  have hchi : alg1Chi phi hl n = chiVal phi hl n := by
    unfold alg1Chi chiVal
    rw [listSum_eq_of_mem_iff hfw_nd (Fw_nodup phi hl n) (alg1Fw_mem_iff hql hn1 hn2)]
    apply listSum_congr
    intro u hu
    have hulen := ((mem_Fw_iff phi hl n u).mp hu).1
    unfold fVal
    exact nodup_length_eq_of_mem_iff (dedup_nodup _) (Hu_nodup phi hl u)
      (alg1Hu_mem_iff hql (by omega) (by omega))
  have hmu : alg1MuVal phi hl n = muVal phi hl n := by
    unfold alg1MuVal muVal
    rw [listSum_eq_of_mem_iff hfw_nd (Fw_nodup phi hl n) (alg1Fw_mem_iff hql hn1 hn2)]
    apply listSum_congr
    intro u hu
    have hulen := ((mem_Fw_iff phi hl n u).mp hu).1
    have hiff := alg1_Mu_Cu_NuRep_mem_iff hql (u := u) (by omega) (by omega)
    have hm_eq : (alg1Mu phi hl u).length = mVal phi hl u :=
      nodup_length_eq_of_mem_iff (nodup_filter (dedup_nodup _) _) (Mu_nodup phi hl u)
        (fun p => (hiff p).1)
    have hn_eq : (alg1NuRep phi hl u).length = nVal phi hl u :=
      nodup_length_eq_of_mem_iff (nodup_filter (nodup_filter (dedup_nodup _) _) _)
        (NuRep_nodup phi hl u) (fun p => (hiff p).2.2)
    rw [hm_eq, hn_eq]
  have hlam : alg1Lambda phi hl n = lambdaVal phi hl n :=
    nodup_length_eq_of_mem_iff (dedup_nodup _) (PermSet_nodup phi hl n)
      (alg1PermSet_mem_iff hql hn1 hn2)
  exact And.intro hchi (And.intro hmu hlam)

/-- **Algorithm 1 Correctness (Part 2):** Exact equality of `alg1Alpha` and `alg1Beta` with
`alphaVal` and `betaVal` for all `1 <= n <= l^2`. -/
theorem alg1_alpha_beta_eq {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {n : Nat} (hn1 : 1 <= n) (hn2 : n <= l * l) :
    alg1Alpha phi hl n = alphaVal phi hl n /\
    alg1Beta phi hl n = betaVal phi hl n := by
  have hbw_nd : (alg1Bw phi hl n).Nodup := nodup_filter (dedup_nodup _) _
  have hbw_iff : forall v, Membership.mem (alg1Bw phi hl n) v <-> Membership.mem (Bw phi hl n) v := by
    intro v
    unfold alg1Bw
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    rw [alg1Fw_mem_iff hql hn1 (by omega), alg1Fw_mem_iff hql (by omega) (by omega),
      alg1Fw_mem_iff hql (by omega) (by omega), mem_Fw_iff, mem_Fw_iff, mem_Fw_iff, mem_Bw_iff]
    constructor
    . intro h; exact And.intro h.1.1 (And.intro h.2.1.2 h.2.2.2)
    . intro h
      have hfac_v : IsFactorOf v (omegaOf phi hl) := by
        cases h.2.1 with
        | intro m hm =>
          simp only [List.length_append, List.length_singleton] at hm
          exact Exists.intro m ((factor_snoc_iff (omegaOf phi hl) m v b0).mp hm).1
      refine And.intro (And.intro h.1 hfac_v) (And.intro ?_ ?_)
      . simp only [List.length_append, List.length_singleton]; exact And.intro (by omega) h.2.1
      . simp only [List.length_append, List.length_singleton]; exact And.intro (by omega) h.2.2
  have halpha : alg1Alpha phi hl n = alphaVal phi hl n := by
    unfold alg1Alpha alphaVal
    rw [listSum_eq_of_mem_iff hbw_nd (Bw_nodup phi hl n) hbw_iff]
    apply listSum_congr
    intro v hv
    have hvlen := ((mem_Bw_iff phi hl n v).mp hv).1
    have h0_iff := alg1Hu_mem_iff hql (u := v ++ [b0]) (by simp) (by simp [hvlen]; omega)
    have h1_iff := alg1Hu_mem_iff hql (u := v ++ [b1]) (by simp) (by simp [hvlen]; omega)
    have hgv_nd : (alg1Gv phi hl v).Nodup := nodup_filter (dedup_nodup _) _
    unfold gVal
    apply nodup_length_eq_of_mem_iff hgv_nd (Gv_nodup phi hl v)
    intro p
    unfold alg1Gv
    simp only [List.mem_filter, decide_eq_true_eq, mem_Gv_iff]
    rw [h0_iff p, h1_iff p]
  have hbeta : alg1Beta phi hl n = betaVal phi hl n := by
    unfold alg1Beta betaVal
    rw [listSum_eq_of_mem_iff hbw_nd (Bw_nodup phi hl n) hbw_iff]
    apply listSum_congr
    intro v hv
    have hvlen := ((mem_Bw_iff phi hl n v).mp hv).1
    have ha_iff := alg1_Mu_Cu_NuRep_mem_iff hql (u := v ++ [firstBit v])
      (by simp) (by simp [hvlen]; omega)
    have hb_iff := alg1Hu_mem_iff hql (u := v ++ [otherBit v])
      (by simp) (by simp [hvlen]; omega)
    have hk : (alg1Kv phi hl v).length = kVal phi hl v := by
      have hkv_nd : (alg1Kv phi hl v).Nodup := nodup_filter (nodup_filter (dedup_nodup _) _) _
      unfold kVal
      apply nodup_length_eq_of_mem_iff hkv_nd (Kv_nodup phi hl v)
      intro p
      unfold alg1Kv
      simp only [List.mem_filter, decide_eq_true_eq, mem_Kv_iff]
      rw [(ha_iff p).1, hb_iff p]
    have hr : (alg1Rv phi hl v).length = rVal phi hl v := by
      have hrv_nd : (alg1Rv phi hl v).Nodup := nodup_filter (nodup_filter (dedup_nodup _) _) _
      unfold rVal
      apply nodup_length_eq_of_mem_iff hrv_nd (Rv_nodup phi hl v)
      intro p
      unfold alg1Rv
      simp only [List.mem_filter, decide_eq_true_eq, mem_Rv_iff]
      rw [(ha_iff p).2.1, hb_iff p]
    have ht : (alg1Tv phi hl v).length = tVal phi hl v := by
      have htv_nd : (alg1Tv phi hl v).Nodup := nodup_filter (nodup_filter (dedup_nodup _) _) _
      unfold tVal
      apply nodup_length_eq_of_mem_iff htv_nd (Tv_nodup phi hl v)
      intro p
      unfold alg1Tv
      simp only [List.mem_filter, mem_Tv_iff]
      rw [(ha_iff p).1]
      constructor
      . intro h
        have hpm := isPerm_of_mem_Hu hql ((mem_Mu_iff phi hl _ p).mp h.1).1
        exact And.intro h.1 ((alg1HasConj_iff hql (u := v ++ [otherBit v])
          (by simp) (by simp [hvlen]; omega) hpm).mp h.2)
      . intro h
        have hpm := isPerm_of_mem_Hu hql ((mem_Mu_iff phi hl _ p).mp h.1).1
        exact And.intro h.1 ((alg1HasConj_iff hql (u := v ++ [otherBit v])
          (by simp) (by simp [hvlen]; omega) hpm).mpr h.2)
    rw [hk, ht, hr]
  exact And.intro halpha hbeta

/-! ## Section 5: Thue-Morse Base Values and Closed-Form Permutation Complexity (Section 9) -/

/-- Exact kernel-checked Algorithm 1 base values for the Thue-Morse morphism (`l = 2`),
matching Valyuzhenich (2014) Section 9 (pp. 124-126). -/
theorem thueMorse_base_values :
    let hl : 2 <= 2 := by decide
    chiVal thueMorseMorphism hl 3 = 8 /\
    alphaVal thueMorseMorphism hl 2 = 2 /\
    muVal thueMorseMorphism hl 4 = 10 /\
    chiVal thueMorseMorphism hl 4 = 10 /\
    alphaVal thueMorseMorphism hl 3 = 2 /\
    betaVal thueMorseMorphism hl 3 = 2 /\
    muVal thueMorseMorphism hl 5 = 12 /\
    betaVal thueMorseMorphism hl 4 = 2 := by
  have hq := thueMorse_isClassQl
  have h3 := alg1_chi_mu_lambda_eq hq (n := 3) (by decide) (by decide)
  have h4 := alg1_chi_mu_lambda_eq hq (n := 4) (by decide) (by decide)
  have h5 := alg1_chi_mu_lambda_eq hq (n := 5) (by decide) (by decide)
  have ha2 := alg1_alpha_beta_eq hq (n := 2) (by decide) (by decide)
  have ha3 := alg1_alpha_beta_eq hq (n := 3) (by decide) (by decide)
  have ha4 := alg1_alpha_beta_eq hq (n := 4) (by decide) (by decide)
  dsimp only
  rw [<- h3.1, <- ha2.1, <- h4.2.1, <- h4.1, <- ha3.1, <- ha3.2, <- h5.2.1, <- ha4.2]
  refine And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
    (And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
      (And.intro (by decide) (by decide)))))))

/-- Small Thue-Morse permutation complexity values `lambda(1..5) = 1, 2, 6, 8, 14`. -/
theorem thueMorse_small_lambda :
    let hl : 2 <= 2 := by decide
    lambdaVal thueMorseMorphism hl 1 = 1 /\
    lambdaVal thueMorseMorphism hl 2 = 2 /\
    lambdaVal thueMorseMorphism hl 3 = 6 /\
    lambdaVal thueMorseMorphism hl 4 = 8 /\
    lambdaVal thueMorseMorphism hl 5 = 14 := by
  have hq := thueMorse_isClassQl
  have h1 := (alg1_chi_mu_lambda_eq hq (n := 1) (by decide) (by decide)).2.2
  have h2 := (alg1_chi_mu_lambda_eq hq (n := 2) (by decide) (by decide)).2.2
  have h3 := (alg1_chi_mu_lambda_eq hq (n := 3) (by decide) (by decide)).2.2
  have h4 := (alg1_chi_mu_lambda_eq hq (n := 4) (by decide) (by decide)).2.2
  have h5 := (alg1_chi_mu_lambda_eq hq (n := 5) (by decide) (by decide)).2.2
  dsimp only
  rw [<- h1, <- h2, <- h3, <- h4, <- h5]
  refine And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
    (And.intro (by decide) (by decide))))

/-- Section 9 concrete factor witnesses for Thue-Morse (`pp. 124-126`): exact permutation counts
for `010` and `01100`, plus explicit confirmation that `11001` and `00110` also have `n_u = 1`
(completing the p. 126 list alongside `01100` and `10011`). -/
theorem thueMorse_sec9_factor_witnesses :
    let hl : 2 <= 2 := by decide
    fVal thueMorseMorphism hl [b0, b1, b0] = 2 /\
    fVal thueMorseMorphism hl [b0, b1, b1, b0, b0] = 2 /\
    nVal thueMorseMorphism hl [b0, b1, b1, b0, b0] = 1 /\
    nVal thueMorseMorphism hl [b1, b0, b0, b1, b1] = 1 /\
    nVal thueMorseMorphism hl [b1, b1, b0, b0, b1] = 1 /\
    nVal thueMorseMorphism hl [b0, b0, b1, b1, b0] = 1 := by
  have hq := thueMorse_isClassQl
  have hf_eq : forall u : List (Fin 2), 1 <= u.length -> u.length <= 5 ->
      fVal thueMorseMorphism (by decide) u = (alg1Hu thueMorseMorphism (by decide) u).length := by
    intro u h1 h2
    unfold fVal
    exact (nodup_length_eq_of_mem_iff (dedup_nodup _) (Hu_nodup thueMorseMorphism (by decide) u)
      (alg1Hu_mem_iff hq h1 h2)).symm
  have hn_eq : forall u : List (Fin 2), 1 <= u.length -> u.length <= 5 ->
      nVal thueMorseMorphism (by decide) u = (alg1NuRep thueMorseMorphism (by decide) u).length := by
    intro u h1 h2
    unfold nVal
    exact (nodup_length_eq_of_mem_iff (nodup_filter (nodup_filter (dedup_nodup _) _) _)
      (NuRep_nodup thueMorseMorphism (by decide) u)
      (fun p => (alg1_Mu_Cu_NuRep_mem_iff hq h1 h2 p).2.2)).symm
  dsimp only
  rw [hf_eq [b0, b1, b0] (by decide) (by decide),
      hf_eq [b0, b1, b1, b0, b0] (by decide) (by decide),
      hn_eq [b0, b1, b1, b0, b0] (by decide) (by decide),
      hn_eq [b1, b0, b0, b1, b1] (by decide) (by decide),
      hn_eq [b1, b1, b0, b0, b1] (by decide) (by decide),
      hn_eq [b0, b0, b1, b1, b0] (by decide) (by decide)]
  refine And.intro (by decide) (And.intro (by decide) (And.intro (by decide)
    (And.intro (by decide) (And.intro (by decide) (by decide)))))

/-- **Section 9 Thue-Morse Closed-Form Formula (Widmer 2011; Valyuzhenich 2014, p. 126):**
For every `k >= 2` and `1 <= b <= 2 ^ k` (covering every `n = 2 ^ k + b >= 5`),
`lambda_TM(2 ^ k + b) = 2 * (2 ^ (k + 1) + b - 2)`. -/
theorem thueMorse_permutation_complexity {k b : Nat} (hk : 2 <= k) (hb1 : 1 <= b) (hb2 : b <= 2 ^ k) :
    lambdaVal thueMorseMorphism (by decide) (2 ^ k + b) = 2 * (2 ^ (k + 1) + b - 2) := by
  have hbase := thueMorse_base_values
  dsimp only at hbase
  let s := k - 1
  have hs : 1 <= s := by omega
  have hks : k = s + 1 := by omega
  have h2k : 2 ^ k = 2 * 2 ^ s := by rw [hks, Nat.pow_succ]; omega
  have h2k1 : 2 ^ (k + 1) = 4 * 2 ^ s := by rw [hks, Nat.pow_succ, Nat.pow_succ]; omega
  have h2s_pos : 1 <= 2 ^ s := Nat.one_le_pow s 2 (by decide)
  by_cases hhalf : b <= 2 ^ s
  . -- First half: `n = 2 * 2^s + b` (`k(n) = 2`, `s(n) = s`, `r(n) = b`).
    have h3 := theorem3_main_complexity thueMorse_isClassQl s hs 2 b
      (by decide) (by decide) hb1 hhalf
    rw [h2k]
    by_cases hb_eq1 : b = 1
    . rw [hb_eq1] at h3 |-
      have hlam := h3.2 rfl
      rw [hbase.1, hbase.2.1] at hlam
      rw [hlam, h2k1]; omega
    . have hlam := h3.1 (by omega)
      rw [hbase.2.2.1, hbase.1, hbase.2.2.2.2.2.1] at hlam
      rw [hlam, h2k1]; omega
  . -- Second half: `n = 3 * 2^s + r` with `r = b - 2^s` (`k(n) = 3`, `s(n) = s`).
    let r := b - 2 ^ s
    have hr1 : 1 <= r := by omega
    have hr2 : r <= 2 ^ s := by omega
    have hn_eq : 2 ^ k + b = 3 * 2 ^ s + r := by rw [h2k]; omega
    have h3 := theorem3_main_complexity thueMorse_isClassQl s hs 3 r
      (by decide) (by decide) hr1 hr2
    rw [hn_eq]
    by_cases hr_eq1 : r = 1
    . rw [hr_eq1] at h3 |-
      have hlam := h3.2 rfl
      rw [hbase.2.2.2.1, hbase.2.2.2.2.1] at hlam
      rw [hlam, h2k1]; omega
    . have hlam := h3.1 (by omega)
      rw [hbase.2.2.2.2.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.2.2.2] at hlam
      rw [hlam, h2k1]; omega

end PNP.Valyuzhenich14SpecialWordsAndComplexityTheorem
