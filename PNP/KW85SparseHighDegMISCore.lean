/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KW85ParallelMISCore
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# Deterministic Pairwise-Independent Derandomization of Parallel `MIS` Rounds

Unconditional, fully computable pairwise-independent derandomization of constant-fraction
edge-elimination rounds for the Maximal Independent Set (`MIS`) problem, following Karp and
Wigderson (*Journal of the ACM* 32(4):762–773, 1985, `doi:10.1145/4221.4226`) together with
Luby's (*SIAM J. Comput.* 15(4):1036–1048, 1986) `2`-wise independent sample-space formulation:

1. **Computable Bertrand Prime & Explicit `𝔽_q` Pairwise-Independent Hash Family (`Section 1`):**
   - `kw85Prime n`: computable search backed by Bertrand's postulate yielding a prime `q` with
     `max (2 * n) 2 < q ≤ 2 * max (2 * n) 2` (`kw85Prime_prime`, `kw85Prime_gt_two_mul`,
     `kw85Prime_le`).
   - Affine hash family `kw85Hash q a b v = (a * v + b) % q` over all `q²` seeds `(a, b) ∈ Fin q × Fin q`
     (indexed linearly by `Fin (q * q)`).
   - Exact marginal uniformity (`kw85Hash_marginal_card`) and exact pairwise independence
     (`kw85Hash_pairwise_card`): for distinct `u, v : Fin n` and thresholds `t₁, t₂ ≤ q`,
     `|{(a, b) | h_{a,b}(u) < t₁ ∧ h_{a,b}(v) < t₂}| = t₁ * t₂`.

2. **Degree-Threshold Candidate Sampling & Conflict Resolution (`Section 2`):**
   - Active-degree threshold `kw85Threshold q d = if d = 0 then 0 else q / (2 * d)`, candidate set
     `kw85MarkedSet G U q s`, and conflict-resolved independent set `kw85IndepSet G U q s`
     (retaining marked vertices with no higher-`(deg, index)` marked neighbor).
   - Unconditional independence `kw85IndepSet_isIndepOn`.
   - Exact pairwise-independent survival lower bound `kw85IndepSet_survival_card_ge`:
     `q * t(u) ≤ 2 * |{s | u ∈ I(s)}|` for every active vertex `u` with `activeDeg G U u ≥ 1`.

3. **Good-Vertex Edge Potential & Bonferroni Pairwise Lower Bound (`Section 3`):**
   - Good vertices `IsGoodVertex G U v` (`3 * |{u ∈ N_U(v) | d(u) ≤ d(v)}| ≥ d(v)`).
   - Structural edge-potential theorem `sum_deg_goodVertices_ge`:
     `4 * ∑ v ∈ goodVertices G U, activeDeg G U v ≥ |dirEdgeFinset G U|`.
   - Second-order Bonferroni bound `goodVertex_closedNbhd_card_ge`:
     `36 * |{s | v ∈ closedNbhdOn G U (I(s))}| ≥ q²` for every good active vertex with `d(v) ≥ 1`.
   - Exact pairwise-independent expectation bound `kw85_det_edge_elimination_expectation`:
     `144 * ∑ s, |removedDirEdges G U (I(s))| ≥ q² * |dirEdgeFinset G U|` (and in `ℚ`:
     `(∑ s, |removedDirEdges|) / q² ≥ (1 / 144) * |dirEdgeFinset G U|`).

4. **Deterministic Parallel Seed Selection & `O(log n)` Round Convergence (`Section 4`):**
   - Computable canonical first maximizer `firstArgMax` and `kw85FindGoodSeed G U`.
   - Single-round deterministic elimination `kw85_det_edge_elimination_round`:
     `144 * |removedDirEdges G U (I(s*))| ≥ |dirEdgeFinset G U|` and
     `144 * |dirEdgeFinset G U'| ≤ 143 * |dirEdgeFinset G U|`.
   - Exact `O(log n)` round budget `kw85RoundBudget n = 286 * Nat.log2 n + 286` and convergence
     theorem `kw85_det_mis_rounds_le`: after `kw85RoundBudget n` deterministic rounds, ZERO active
     edges remain (`(dirEdgeFinset G U_R).card = 0`).

## References

- Richard M. Karp and Avi Wigderson (1985), *"A fast parallel algorithm for the maximal independent
  set problem"*, *Journal of the ACM* 32(4):762–773 (`doi:10.1145/4221.4226`; preliminary version:
  *STOC 1984*).
- Michael Luby (1986), *"A simple parallel algorithm for the maximal independent set problem"*,
  *SIAM Journal on Computing* 15(4):1036–1048 (`doi:10.1137/0215074`).
- Noga Alon, László Babai, and Alon Itai (1986), *"A fast and simple randomized parallel algorithm
  for the maximal independent set problem"*, *Journal of Algorithms* 7(4):567–583
  (`doi:10.1016/0196-6774(86)90019-2`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

namespace PNP.KW85SparseHighDegMISCore

open PNP.KW85ParallelMISCore

/-! ## Section 1: Computable Bertrand Prime & Explicit `𝔽_q` Pairwise-Independent Hash Family -/

/-- Computable Boolean primality check by testing all divisors in `[2, m)`. -/
def isPrimeCheck (m : Nat) : Bool :=
  decide (2 ≤ m ∧ ∀ d ∈ Finset.range m, 2 ≤ d → ¬(d ∣ m))

/-- `isPrimeCheck m = true` holds if and only if `Nat.Prime m`. -/
theorem isPrimeCheck_iff_prime (m : Nat) : isPrimeCheck m = true ↔ Nat.Prime m := by
  unfold isPrimeCheck
  rw [decide_eq_true_iff, Nat.prime_def_lt']
  constructor
  · rintro ⟨hm, hdiv⟩
    refine ⟨hm, fun d hd2 hdlm hdvd => ?_⟩
    exact hdiv d (Finset.mem_range.mpr hdlm) hd2 hdvd
  · rintro ⟨hm, hdiv⟩
    refine ⟨hm, fun d hd hd2 hdvd => ?_⟩
    exact hdiv d hd2 (Finset.mem_range.mp hd) hdvd

/-- Bounded linear scan returning the first prime in `[cur, cur + fuel]` if one exists. -/
def findPrimeAux (cur : Nat) : Nat → Nat
  | 0 => cur
  | fuel + 1 => if isPrimeCheck cur then cur else findPrimeAux (cur + 1) fuel

private theorem findPrimeAux_spec :
    ∀ (fuel cur : Nat),
      (∃ p, cur ≤ p ∧ p ≤ cur + fuel ∧ Nat.Prime p) →
      let q := findPrimeAux cur fuel
      cur ≤ q ∧ q ≤ cur + fuel ∧ Nat.Prime q := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur ⟨p, hle1, hle2, hp⟩
    have hEq : p = cur := by omega
    subst hEq
    dsimp only [findPrimeAux]
    exact ⟨le_refl _, by omega, hp⟩
  | succ fuel ih =>
    intro cur ⟨p, hle1, hle2, hp⟩
    dsimp only [findPrimeAux]
    by_cases hcur : isPrimeCheck cur = true
    · simp only [hcur, ↓reduceIte]
      exact ⟨le_refl _, by omega, (isPrimeCheck_iff_prime cur).mp hcur⟩
    · have hcurF : isPrimeCheck cur = false := Bool.eq_false_iff.mpr hcur
      simp only [hcurF, Bool.false_eq_true, ↓reduceIte]
      have hne : p ≠ cur := by
        intro hEq; subst hEq
        exact hcur ((isPrimeCheck_iff_prime p).mpr hp)
      have hrec := ih (cur + 1) ⟨p, by omega, by omega, hp⟩
      dsimp only at hrec
      exact ⟨by omega, by omega, hrec.2.2⟩

/-- Computable prime modulus `q` satisfying `max (2 * n) 2 < q ≤ 2 * max (2 * n) 2`. -/
def kw85Prime (n : Nat) : Nat :=
  let m := max (2 * n) 2
  findPrimeAux (m + 1) (m - 1)

/-- `kw85Prime n` is always prime. -/
theorem kw85Prime_prime (n : Nat) : Nat.Prime (kw85Prime n) := by
  dsimp only [kw85Prime]
  set m := max (2 * n) 2
  have hm0 : m ≠ 0 := by omega
  rcases Nat.exists_prime_lt_and_le_two_mul m hm0 with ⟨p, hp, hgt, hle⟩
  exact (findPrimeAux_spec (m - 1) (m + 1) ⟨p, by omega, by omega, hp⟩).2.2

/-- `kw85Prime n` is strictly greater than `2 * n`. -/
theorem kw85Prime_gt_two_mul (n : Nat) : 2 * n < kw85Prime n := by
  dsimp only [kw85Prime]
  set m := max (2 * n) 2
  have hm0 : m ≠ 0 := by omega
  rcases Nat.exists_prime_lt_and_le_two_mul m hm0 with ⟨p, hp, hgt, hle⟩
  have hspec := (findPrimeAux_spec (m - 1) (m + 1) ⟨p, by omega, by omega, hp⟩).1
  omega

/-- `kw85Prime n` is at least `3`. -/
theorem kw85Prime_ge_three (n : Nat) : 3 ≤ kw85Prime n := by
  dsimp only [kw85Prime]
  set m := max (2 * n) 2
  have hm0 : m ≠ 0 := by omega
  rcases Nat.exists_prime_lt_and_le_two_mul m hm0 with ⟨p, hp, hgt, hle⟩
  have hspec := (findPrimeAux_spec (m - 1) (m + 1) ⟨p, by omega, by omega, hp⟩).1
  omega

/-- Upper bound `kw85Prime n ≤ 4 * n + 4`. -/
theorem kw85Prime_le (n : Nat) : kw85Prime n ≤ 4 * n + 4 := by
  dsimp only [kw85Prime]
  set m := max (2 * n) 2
  have hm0 : m ≠ 0 := by omega
  rcases Nat.exists_prime_lt_and_le_two_mul m hm0 with ⟨p, hp, hgt, hle⟩
  have hspec := (findPrimeAux_spec (m - 1) (m + 1) ⟨p, by omega, by omega, hp⟩).2.1
  omega

/-- `Fact (Nat.Prime (kw85Prime n))` instance enabling field arithmetic in `ZMod (kw85Prime n)`. -/
instance instFactPrimeKW85Prime (n : Nat) : Fact (Nat.Prime (kw85Prime n)) :=
  ⟨kw85Prime_prime n⟩

/-- Linear affine hash value `(a * v + b) % q` used for pairwise-independent sampling. -/
def kw85Hash (q a b v : Nat) : Nat :=
  (a * v + b) % q

/-- Decode a linear seed index `s : Fin (q * q)` into its first component `a = s / q`. -/
def seedA (q : Nat) (s : Fin (q * q)) : Nat := s.val / q

/-- Decode a linear seed index `s : Fin (q * q)` into its second component `b = s % q`. -/
def seedB (q : Nat) (s : Fin (q * q)) : Nat := s.val % q

/-- Evaluate the pairwise-independent affine hash at linear seed `s : Fin (q * q)`. -/
def kw85SeedHash (q : Nat) (s : Fin (q * q)) (v : Nat) : Nat :=
  kw85Hash q (seedA q s) (seedB q s) v

/-- Equivalence between `Fin (q * q)` and `ZMod q × ZMod q` when `[NeZero q]`. -/
private def seedEquivZMod {q : Nat} [NeZero q] : Fin (q * q) ≃ ZMod q × ZMod q where
  toFun s := ((seedA q s : ZMod q), (seedB q s : ZMod q))
  invFun p :=
    ⟨q * p.1.val + p.2.val, by
      have h1 : p.1.val < q := ZMod.val_lt p.1
      have h2 : p.2.val < q := ZMod.val_lt p.2
      have hle : q * p.1.val + p.2.val < q * (p.1.val + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      exact Nat.lt_of_lt_of_le hle (Nat.mul_le_mul_left q (Nat.succ_le_of_lt h1))⟩
  left_inv s := by
    have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    apply Fin.ext
    have ha : seedA q s < q := Nat.div_lt_of_lt_mul s.isLt
    have hb : seedB q s < q := Nat.mod_lt s.val hq
    change q * ((seedA q s : ZMod q)).val + ((seedB q s : ZMod q)).val = s.val
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    exact Nat.div_add_mod s.val q
  right_inv p := by
    have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have h2 : p.2.val < q := ZMod.val_lt p.2
    apply Prod.ext
    · change (((q * p.1.val + p.2.val) / q : Nat) : ZMod q) = p.1
      rw [Nat.mul_add_div hq, Nat.div_eq_of_lt h2, Nat.add_zero, ZMod.natCast_zmod_val]
    · change (((q * p.1.val + p.2.val) % q : Nat) : ZMod q) = p.2
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2, ZMod.natCast_zmod_val]

/-- Exact link between `kw85SeedHash` and `ZMod q` affine evaluation. -/
private theorem kw85SeedHash_eq_zmod_val {q : Nat} [NeZero q] (s : Fin (q * q)) (v : Nat) :
    kw85SeedHash q s v =
      ((seedEquivZMod s).1 * (v : ZMod q) + (seedEquivZMod s).2).val := by
  simp only [kw85SeedHash, kw85Hash, seedEquivZMod, Equiv.coe_fn_mk]
  have hcast : ((seedA q s : ZMod q) * (v : ZMod q) + (seedB q s : ZMod q)) =
      ((seedA q s * v + seedB q s : Nat) : ZMod q) := by
    push_cast; rfl
  rw [hcast, ZMod.val_natCast]

/-- Cardinality of the threshold set `{y : ZMod q | y.val < t}` equals `t` whenever `t ≤ q`. -/
private theorem zmod_lt_card {q t : Nat} [NeZero q] (ht : t ≤ q) :
    (Finset.univ.filter (fun y : ZMod q => y.val < t)).card = t := by
  have hEq : (Finset.univ.filter (fun y : ZMod q => y.val < t)) =
      (Finset.range t).image (fun k : Nat => (k : ZMod q)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hlt
      exact ⟨y.val, hlt, ZMod.natCast_zmod_val y⟩
    · rintro ⟨k, hk, rfl⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hk ht)]
      exact hk
  rw [hEq, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hcast
  dsimp only at hcast
  simp only [Finset.mem_coe, Finset.mem_range] at ha hb
  have h1 : ((a : ZMod q)).val = a := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ha ht)]
  have h2 : ((b : ZMod q)).val = b := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hb ht)]
  rw [← h1, ← h2, hcast]

/-- Exact marginal uniformity of the affine hash family: for any `v` and threshold `t ≤ q`,
exactly `q * t` of the `q²` seeds satisfy `kw85SeedHash q s v < t`. -/
theorem kw85Hash_marginal_card {q : Nat} [Fact q.Prime] (v t : Nat) (ht : t ≤ q) :
    (Finset.univ.filter (fun s : Fin (q * q) => kw85SeedHash q s v < t)).card = q * t := by
  let A : Finset (ZMod q) := Finset.univ.filter (fun y : ZMod q => y.val < t)
  have hbij : (Finset.univ.filter (fun s : Fin (q * q) => kw85SeedHash q s v < t)).card =
      ((Finset.univ : Finset (ZMod q)) ×ˢ A).card := by
    refine Finset.card_bij
      (fun s _ => ((seedEquivZMod s).1, (seedEquivZMod s).1 * (v : ZMod q) +
        (seedEquivZMod s).2)) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rw [kw85SeedHash_eq_zmod_val s v] at hs
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
    · intro s₁ _ s₂ _ hEq
      simp only [Prod.mk.injEq] at hEq
      apply seedEquivZMod.injective
      apply Prod.ext hEq.1
      have h2 := hEq.2
      rw [hEq.1] at h2
      exact add_left_cancel h2
    · intro ⟨a, y⟩ hp
      rcases Finset.mem_product.mp hp with ⟨_, hy⟩
      have hyLt : y.val < t := (Finset.mem_filter.mp hy).2
      let b : ZMod q := y - a * (v : ZMod q)
      let s := seedEquivZMod.symm (a, b)
      refine ⟨s, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [kw85SeedHash_eq_zmod_val s v]
        simp only [s, Equiv.apply_symm_apply, b]
        have hab : a * (v : ZMod q) + (y - a * (v : ZMod q)) = y := by ring
        rw [hab]
        exact hyLt
      · simp only [s, Equiv.apply_symm_apply, b, Prod.mk.injEq, true_and]
        ring
  rw [hbij, Finset.card_product, Finset.card_univ, ZMod.card q, zmod_lt_card ht]

/-- Exact pairwise independence of the affine hash family over `𝔽_q`: for distinct `u, v < q`
and thresholds `t₁, t₂ ≤ q`, exactly `t₁ * t₂` of the `q²` seeds satisfy both
`kw85SeedHash q s u < t₁` and `kw85SeedHash q s v < t₂`. -/
theorem kw85Hash_pairwise_card {q : Nat} [Fact q.Prime] {u v : Nat}
    (hu : u < q) (hv : v < q) (hne : u ≠ v) (t₁ t₂ : Nat) (ht₁ : t₁ ≤ q) (ht₂ : t₂ ≤ q) :
    (Finset.univ.filter
      (fun s : Fin (q * q) => kw85SeedHash q s u < t₁ ∧ kw85SeedHash q s v < t₂)).card =
      t₁ * t₂ := by
  have hneZ : (u : ZMod q) ≠ (v : ZMod q) := by
    intro hEq
    have h1 : ((u : ZMod q)).val = u := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hu]
    have h2 : ((v : ZMod q)).val = v := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hv]
    exact hne (by rw [← h1, ← h2, hEq])
  have hdiff : (u : ZMod q) - (v : ZMod q) ≠ 0 := sub_ne_zero.mpr hneZ
  let A₁ : Finset (ZMod q) := Finset.univ.filter (fun y : ZMod q => y.val < t₁)
  let A₂ : Finset (ZMod q) := Finset.univ.filter (fun y : ZMod q => y.val < t₂)
  have hbij :
      (Finset.univ.filter
        (fun s : Fin (q * q) => kw85SeedHash q s u < t₁ ∧ kw85SeedHash q s v < t₂)).card =
      (A₁ ×ˢ A₂).card := by
    refine Finset.card_bij
      (fun s _ =>
        ((seedEquivZMod s).1 * (u : ZMod q) + (seedEquivZMod s).2,
         (seedEquivZMod s).1 * (v : ZMod q) + (seedEquivZMod s).2)) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rw [kw85SeedHash_eq_zmod_val s u, kw85SeedHash_eq_zmod_val s v] at hs
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2⟩⟩
    · intro s₁ _ s₂ _ hEq
      simp only [Prod.mk.injEq] at hEq
      apply seedEquivZMod.injective
      set a₁ := (seedEquivZMod s₁).1
      set b₁ := (seedEquivZMod s₁).2
      set a₂ := (seedEquivZMod s₂).1
      set b₂ := (seedEquivZMod s₂).2
      have hsub : (a₁ - a₂) * ((u : ZMod q) - (v : ZMod q)) = 0 := by
        have h1 : a₁ * (u : ZMod q) + b₁ - (a₁ * (v : ZMod q) + b₁) =
            a₂ * (u : ZMod q) + b₂ - (a₂ * (v : ZMod q) + b₂) := by
          rw [hEq.1, hEq.2]
        linear_combination h1
      have ha : a₁ = a₂ := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hdiff)
      have hb : b₁ = b₂ := by
        have h1 := hEq.1
        rw [ha] at h1
        exact add_left_cancel h1
      exact Prod.ext ha hb
    · intro ⟨y₁, y₂⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hy₁, hy₂⟩
      have hlt₁ : y₁.val < t₁ := (Finset.mem_filter.mp hy₁).2
      have hlt₂ : y₂.val < t₂ := (Finset.mem_filter.mp hy₂).2
      let a : ZMod q := (y₁ - y₂) * ((u : ZMod q) - (v : ZMod q))⁻¹
      let b : ZMod q := y₁ - a * (u : ZMod q)
      let s := seedEquivZMod.symm (a, b)
      have hev1 : a * (u : ZMod q) + b = y₁ := by simp only [b]; ring
      have hev2 : a * (v : ZMod q) + b = y₂ := by
        have hmul : a * ((u : ZMod q) - (v : ZMod q)) = y₁ - y₂ := by
          simp only [a, mul_assoc, inv_mul_cancel₀ hdiff, mul_one]
        simp only [b]
        linear_combination -hmul
      refine ⟨s, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [kw85SeedHash_eq_zmod_val s u, kw85SeedHash_eq_zmod_val s v]
        simp only [s, Equiv.apply_symm_apply, hev1, hev2]
        exact ⟨hlt₁, hlt₂⟩
      · simp only [s, Equiv.apply_symm_apply, hev1, hev2]
  rw [hbij, Finset.card_product, zmod_lt_card ht₁, zmod_lt_card ht₂]

/-! ## Section 2: Degree-Threshold Candidate Sampling & Conflict Resolution -/

/-- Degree-dependent sampling threshold `t(d) = ⌊q / (2 * d)⌋` for `d ≥ 1` (and `0` for `d = 0`). -/
def kw85Threshold (q d : Nat) : Nat :=
  if d = 0 then 0 else q / (2 * d)

/-- Upper bound `2 * d * kw85Threshold q d ≤ q`. -/
theorem two_mul_deg_mul_threshold_le (q d : Nat) :
    2 * d * kw85Threshold q d ≤ q := by
  unfold kw85Threshold
  split_ifs with hd
  · simp [hd]
  · rw [Nat.mul_comm (2 * d)]
    exact Nat.div_mul_le_self q (2 * d)

/-- Threshold is always strictly less than `q` when `q ≥ 1`. -/
theorem kw85Threshold_le (q d : Nat) : kw85Threshold q d ≤ q := by
  unfold kw85Threshold
  split_ifs with hd
  · exact Nat.zero_le q
  · exact Nat.div_le_self q (2 * d)

/-- Lower bound `q ≤ 4 * d * kw85Threshold q d` whenever `1 ≤ d` and `2 * d < q`. -/
theorem q_le_four_mul_deg_mul_threshold {q d : Nat} (hd : 1 ≤ d) (hq : 2 * d < q) :
    q ≤ 4 * d * kw85Threshold q d := by
  have hd0 : d ≠ 0 := by omega
  simp only [kw85Threshold, hd0, ↓reduceIte]
  have ht1 : 1 ≤ q / (2 * d) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hlt : q < 2 * d * (q / (2 * d) + 1) := Nat.lt_mul_div_succ q (by omega : 0 < 2 * d)
  have h2 : q / (2 * d) + 1 ≤ 2 * (q / (2 * d)) := by omega
  have hmul : 2 * d * (q / (2 * d) + 1) ≤ 2 * d * (2 * (q / (2 * d))) :=
    Nat.mul_le_mul_left (2 * d) h2
  have heq : 2 * d * (2 * (q / (2 * d))) = 4 * d * (q / (2 * d)) := by ring
  omega

/-- Candidate marked set `S(s) ⊆ U` for seed `s : Fin (q * q)`: active vertices `v` with
`activeDeg G U v ≥ 1` and `kw85SeedHash q s v < kw85Threshold q (activeDeg G U v)`. -/
def kw85MarkedSet {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (q : Nat) (s : Fin (q * q)) : Finset (Fin n) :=
  U.filter (fun v => 1 ≤ activeDeg G U v ∧ kw85SeedHash q s v.val < kw85Threshold q (activeDeg G U v))

/-- Strict tie-breaking priority `(d(v), v) < (d(w), w)` used during conflict resolution. -/
def degPriorityLt {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (v w : Fin n) : Prop :=
  activeDeg G U v < activeDeg G U w ∨ (activeDeg G U v = activeDeg G U w ∧ v.val < w.val)

/-- Decidability of `degPriorityLt`. -/
instance instDecidableDegPriorityLt {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (v w : Fin n) : Decidable (degPriorityLt G U v w) := by
  unfold degPriorityLt
  infer_instance

/-- Conflict-resolved independent set `I(s) ⊆ S(s)`: a marked vertex `v ∈ S(s)` survives iff
no neighbor `w ∈ activeNbhd G U v` of strictly higher `(deg, index)` priority is also marked. -/
def kw85IndepSet {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (q : Nat) (s : Fin (q * q)) : Finset (Fin n) :=
  (kw85MarkedSet G U q s).filter
    (fun v => ∀ w ∈ activeNbhd G U v, degPriorityLt G U v w → w ∉ kw85MarkedSet G U q s)

/-- `kw85IndepSet G U q s` is always a subset of `kw85MarkedSet G U q s`. -/
theorem kw85IndepSet_subset_marked {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (q : Nat) (s : Fin (q * q)) :
    kw85IndepSet G U q s ⊆ kw85MarkedSet G U q s :=
  Finset.filter_subset _ _

/-- `kw85MarkedSet G U q s` is always a subset of `U`. -/
theorem kw85MarkedSet_subset {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (q : Nat) (s : Fin (q * q)) :
    kw85MarkedSet G U q s ⊆ U :=
  Finset.filter_subset _ _

/-- For every seed `s`, `kw85IndepSet G U q s` is unconditionally an independent set inside `U`. -/
theorem kw85IndepSet_isIndepOn {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (q : Nat) (s : Fin (q * q)) :
    IsIndepOn G U (kw85IndepSet G U q s) := by
  refine ⟨(kw85IndepSet_subset_marked G U q s).trans (kw85MarkedSet_subset G U q s), ?_⟩
  intro u hu v hv hadj
  have huM : u ∈ kw85MarkedSet G U q s := (Finset.mem_filter.mp hu).1
  have huSurv := (Finset.mem_filter.mp hu).2
  have hvM : v ∈ kw85MarkedSet G U q s := (Finset.mem_filter.mp hv).1
  have hvSurv := (Finset.mem_filter.mp hv).2
  have huU : u ∈ U := kw85MarkedSet_subset G U q s huM
  have hvU : v ∈ U := kw85MarkedSet_subset G U q s hvM
  have hne : u.val ≠ v.val := fun h => G.ne_of_adj hadj (Fin.ext h)
  rcases lt_trichotomy (activeDeg G U u) (activeDeg G U v) with hlt | heq | hgt
  · exact huSurv v ((mem_activeNbhd G U u v).mpr ⟨hvU, hadj⟩) (Or.inl hlt) hvM
  · rcases lt_or_gt_of_ne hne with hvlt | hvgt
    · exact huSurv v ((mem_activeNbhd G U u v).mpr ⟨hvU, hadj⟩) (Or.inr ⟨heq, hvlt⟩) hvM
    · exact hvSurv u ((mem_activeNbhd G U v u).mpr ⟨huU, G.symm.symm _ _ hadj⟩)
        (Or.inr ⟨heq.symm, hvgt⟩) huM
  · exact hvSurv u ((mem_activeNbhd G U v u).mpr ⟨huU, G.symm.symm _ _ hadj⟩) (Or.inl hgt) huM

/-- Exact survival lower bound via pairwise independence: for every active vertex `u ∈ U`
with `activeDeg G U u ≥ 1`, at least `(q * t(u)) / 2` seeds place `u ∈ I(s)`. -/
theorem kw85IndepSet_survival_card_ge {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (u : Fin n) (huU : u ∈ U) (hdeg : 1 ≤ activeDeg G U u) :
    let q := kw85Prime n
    q * kw85Threshold q (activeDeg G U u) ≤
      2 * (Finset.univ.filter (fun s : Fin (q * q) => u ∈ kw85IndepSet G U q s)).card := by
  dsimp only
  set q := kw85Prime n
  have hqGt : 2 * n < q := kw85Prime_gt_two_mul n
  have hqGtN : n < q := by omega
  let H := (activeNbhd G U u).filter (fun w => activeDeg G U u ≤ activeDeg G U w)
  let S_u := Finset.univ.filter (fun s : Fin (q * q) => u ∈ kw85MarkedSet G U q s)
  let I_u := Finset.univ.filter (fun s : Fin (q * q) => u ∈ kw85IndepSet G U q s)
  let B_u : Fin n → Finset (Fin (q * q)) := fun w =>
    Finset.univ.filter (fun s : Fin (q * q) =>
      u ∈ kw85MarkedSet G U q s ∧ w ∈ kw85MarkedSet G U q s)
  have hcover : S_u ⊆ I_u ∪ H.biUnion B_u := by
    intro s hs
    simp only [Finset.mem_union, Finset.mem_biUnion]
    by_cases hI : s ∈ I_u
    · exact Or.inl hI
    · right
      have huM : u ∈ kw85MarkedSet G U q s := (Finset.mem_filter.mp hs).2
      have hnotI : u ∉ kw85IndepSet G U q s := by
        intro hin; exact hI (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hin⟩)
      simp only [kw85IndepSet, Finset.mem_filter, huM, true_and] at hnotI
      push Not at hnotI
      rcases hnotI with ⟨w, hwN, hprio, hwM⟩
      have hdw : activeDeg G U u ≤ activeDeg G U w := by
        rcases hprio with hlt | ⟨heq, _⟩ <;> omega
      exact ⟨w, Finset.mem_filter.mpr ⟨hwN, hdw⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ s, huM, hwM⟩⟩
  have hcard1 : S_u.card ≤ I_u.card + ∑ w ∈ H, (B_u w).card := by
    calc
      S_u.card ≤ (I_u ∪ H.biUnion B_u).card := Finset.card_le_card hcover
      _ ≤ I_u.card + (H.biUnion B_u).card := Finset.card_union_le _ _
      _ ≤ I_u.card + ∑ w ∈ H, (B_u w).card := Nat.add_le_add_left Finset.card_biUnion_le _
  have hSuCard : S_u.card = q * kw85Threshold q (activeDeg G U u) := by
    have hEq : S_u = Finset.univ.filter
        (fun s : Fin (q * q) => kw85SeedHash q s u.val < kw85Threshold q (activeDeg G U u)) := by
      ext s
      simp [S_u, kw85MarkedSet, huU, hdeg]
    rw [hEq]
    exact kw85Hash_marginal_card u.val (kw85Threshold q (activeDeg G U u)) (kw85Threshold_le q _)
  have hBuCard : ∀ w ∈ H, (B_u w).card =
      kw85Threshold q (activeDeg G U u) * kw85Threshold q (activeDeg G U w) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwN, hdw⟩
    rcases (mem_activeNbhd G U u w).mp hwN with ⟨hwU, hadj⟩
    have hdwPos : 1 ≤ activeDeg G U w := by omega
    have hne : u.val ≠ w.val := fun h => G.ne_of_adj hadj (Fin.ext h)
    have hEq : B_u w = Finset.univ.filter (fun s : Fin (q * q) =>
        kw85SeedHash q s u.val < kw85Threshold q (activeDeg G U u) ∧
        kw85SeedHash q s w.val < kw85Threshold q (activeDeg G U w)) := by
      ext s
      simp [B_u, kw85MarkedSet, huU, hdeg, hwU, hdwPos]
    rw [hEq]
    exact kw85Hash_pairwise_card (Nat.lt_trans u.isLt hqGtN) (Nat.lt_trans w.isLt hqGtN) hne
      _ _ (kw85Threshold_le q _) (kw85Threshold_le q _)
  have hsumBound :
      2 * activeDeg G U u * (∑ w ∈ H, (B_u w).card) ≤
        activeDeg G U u * q * kw85Threshold q (activeDeg G U u) := by
    calc
      2 * activeDeg G U u * (∑ w ∈ H, (B_u w).card)
          = ∑ w ∈ H, 2 * activeDeg G U u * (B_u w).card := Finset.mul_sum _ _ _
      _ = ∑ w ∈ H, (2 * activeDeg G U u * kw85Threshold q (activeDeg G U w)) *
            kw85Threshold q (activeDeg G U u) := by
            refine Finset.sum_congr rfl (fun w hw => ?_)
            rw [hBuCard w hw]; ring
      _ ≤ ∑ _w ∈ H, q * kw85Threshold q (activeDeg G U u) := by
            refine Finset.sum_le_sum (fun w hw => ?_)
            have hdw : activeDeg G U u ≤ activeDeg G U w := (Finset.mem_filter.mp hw).2
            have h1 : 2 * activeDeg G U u * kw85Threshold q (activeDeg G U w) ≤
                2 * activeDeg G U w * kw85Threshold q (activeDeg G U w) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hdw)
            have h2 := two_mul_deg_mul_threshold_le q (activeDeg G U w)
            exact Nat.mul_le_mul_right _ (Nat.le_trans h1 h2)
      _ = H.card * (q * kw85Threshold q (activeDeg G U u)) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ activeDeg G U u * (q * kw85Threshold q (activeDeg G U u)) := by
            have hHle : H.card ≤ activeDeg G U u := Finset.card_le_card (Finset.filter_subset _ _)
            exact Nat.mul_le_mul_right _ hHle
      _ = activeDeg G U u * q * kw85Threshold q (activeDeg G U u) := by ring
  have hmul := Nat.mul_le_mul_left (2 * activeDeg G U u) hcard1
  rw [hSuCard, Nat.mul_add] at hmul
  have hmain : activeDeg G U u * (q * kw85Threshold q (activeDeg G U u)) ≤
      activeDeg G U u * (2 * I_u.card) := by
    linarith
  exact Nat.le_of_mul_le_mul_left hmain (by omega : 0 < activeDeg G U u)

/-! ## Section 3: Good-Vertex Edge Potential & Bonferroni Pairwise Lower Bound -/

/-- Lower-or-equal-degree active neighbors of `v` inside `U`. -/
def lowDegNbhd {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (activeNbhd G U v).filter (fun u => activeDeg G U u ≤ activeDeg G U v)

/-- Strictly higher-degree active neighbors of `v` inside `U`. -/
def highDegNbhd {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (activeNbhd G U v).filter (fun u => activeDeg G U v < activeDeg G U u)

/-- A vertex `v` is good in `G[U]` iff at least `1/3` of its active neighbors have degree `≤ d(v)`. -/
def IsGoodVertex {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (v : Fin n) : Prop :=
  activeDeg G U v ≤ 3 * (lowDegNbhd G U v).card

/-- Decidability of `IsGoodVertex`. -/
instance instDecidableIsGoodVertex {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (v : Fin n) : Decidable (IsGoodVertex G U v) := by
  unfold IsGoodVertex
  infer_instance

/-- Active good vertices in `U`. -/
def goodVertices {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) : Finset (Fin n) :=
  U.filter (fun v => IsGoodVertex G U v)

/-- Active bad vertices in `U`. -/
def badVertices {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) : Finset (Fin n) :=
  U.filter (fun v => ¬IsGoodVertex G U v)

/-- Exact partition of `activeDeg G U v` into `lowDegNbhd` and `highDegNbhd`. -/
private theorem lowDegNbhd_add_highDegNbhd {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Finset (Fin n)) (v : Fin n) :
    (lowDegNbhd G U v).card + (highDegNbhd G U v).card = activeDeg G U v := by
  have hdisj : Disjoint (lowDegNbhd G U v) (highDegNbhd G U v) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [lowDegNbhd, highDegNbhd, Finset.mem_filter] at h1 h2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  unfold activeDeg
  congr 1
  ext u
  simp only [lowDegNbhd, highDegNbhd, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  · intro hu
    by_cases hle : activeDeg G U u ≤ activeDeg G U v
    · exact Or.inl ⟨hu, hle⟩
    · exact Or.inr ⟨hu, by omega⟩

/-- Structural degree-potential lemma: the sum of degrees of good vertices accounts for at least
`1/4` of all active directed edges (`4 * ∑_{v ∈ goodVertices} d(v) ≥ |dirEdgeFinset G U|`). -/
theorem sum_deg_goodVertices_ge {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) :
    (dirEdgeFinset G U).card ≤ 4 * ∑ v ∈ goodVertices G U, activeDeg G U v := by
  set Good := goodVertices G U
  set Bad := badVertices G U
  have hU_part : ∑ v ∈ U, activeDeg G U v =
      (∑ v ∈ Good, activeDeg G U v) + (∑ v ∈ Bad, activeDeg G U v) := by
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [Good, Bad, goodVertices, badVertices, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    have hunion : U = Good ∪ Bad := by
      ext v
      simp only [Good, Bad, goodVertices, badVertices, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [hunion, Finset.sum_union hdisj]
  let E_BB := (dirEdgeFinset G U).filter (fun e => e.1 ∈ Bad ∧ e.2 ∈ Bad)
  let E_BG := (dirEdgeFinset G U).filter (fun e => e.1 ∈ Bad ∧ e.2 ∈ Good)
  let E_GB := (dirEdgeFinset G U).filter (fun e => e.1 ∈ Good ∧ e.2 ∈ Bad)
  let E_BB_in := E_BB.filter (fun e => activeDeg G U e.2 ≤ activeDeg G U e.1)
  let E_BB_out := E_BB.filter (fun e => activeDeg G U e.1 < activeDeg G U e.2)
  let E_BG_out := E_BG.filter (fun e => activeDeg G U e.1 < activeDeg G U e.2)
  -- Step 1: `|E_BB_out| ≤ |E_BB_in|` by swapping endpoints `(v, u) ↦ (u, v)`.
  have hBB_orient : E_BB_out.card ≤ E_BB_in.card := by
    have hsub : (E_BB_out.image (fun e => (e.2, e.1))) ⊆ E_BB_in := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨⟨u, v⟩, huv, rfl⟩
      simp only [E_BB_out, E_BB_in, E_BB, Finset.mem_filter] at huv ⊢
      exact ⟨⟨swap_mem_dirEdgeFinset G U huv.1.1, huv.1.2.2, huv.1.2.1⟩, le_of_lt huv.2⟩
    have hinj : Function.Injective (fun e : Fin n × Fin n => (e.2, e.1)) := by
      intro a b h; cases a; cases b; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    calc
      E_BB_out.card = (E_BB_out.image (fun e => (e.2, e.1))).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ E_BB_in.card := Finset.card_le_card hsub
  -- Step 2: `|E_BB| = |E_BB_in| + |E_BB_out|`.
  have hBB_split : E_BB.card = E_BB_in.card + E_BB_out.card := by
    have hdisj : Disjoint E_BB_in E_BB_out := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [E_BB_in, E_BB_out, Finset.mem_filter] at h1 h2
      omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext e
    simp only [E_BB_in, E_BB_out, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      by_cases hle : activeDeg G U e.2 ≤ activeDeg G U e.1
      · exact Or.inl ⟨he, hle⟩
      · exact Or.inr ⟨he, by omega⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  -- Step 3: For every `v ∈ Bad`, `2 * |lowDegNbhd G U v| ≤ |highDegNbhd G U v|`,
  -- so summing over `v ∈ Bad` gives `2 * |E_BB_in| ≤ |E_BB_out| + |E_BG_out|`.
  have hBad_low_eq : ∑ v ∈ Bad, (lowDegNbhd G U v).card ≥ E_BB_in.card := by
    have hEq : E_BB_in.card = ∑ v ∈ Bad, ((lowDegNbhd G U v).filter (fun u => u ∈ Bad)).card := by
      have hmap : E_BB_in =
          (Bad.sigma (fun v => (lowDegNbhd G U v).filter (fun u => u ∈ Bad))).map
            ⟨fun p => (p.1, p.2), fun a b h => by
              cases a; cases b; simp only [Prod.mk.injEq] at h; simp [h]⟩ := by
        ext ⟨v, u⟩
        simp only [E_BB_in, E_BB, lowDegNbhd, activeNbhd, dirEdgeFinset, Finset.mem_filter,
          Finset.mem_product, Finset.mem_map, Finset.mem_sigma, Sigma.exists]
        constructor
        · rintro ⟨⟨⟨⟨hvU, huU⟩, hadj⟩, hvB, huB⟩, hle⟩
          exact ⟨v, u, ⟨hvB, ⟨⟨huU, hadj⟩, hle⟩, huB⟩, rfl⟩
        · rintro ⟨a, b, ⟨haB, ⟨⟨hbU, hadj⟩, hle⟩, hbB⟩, hEq⟩
          cases hEq
          have haU : a ∈ U := (Finset.mem_filter.mp haB).1
          exact ⟨⟨⟨⟨haU, hbU⟩, hadj⟩, haB, hbB⟩, hle⟩
      rw [hmap, Finset.card_map, Finset.card_sigma]
    rw [hEq]
    exact Finset.sum_le_sum (fun v _ => Finset.card_le_card (Finset.filter_subset _ _))
  have hBad_high_eq :
      ∑ v ∈ Bad, (highDegNbhd G U v).card = E_BB_out.card + E_BG_out.card := by
    have hEq1 : (E_BB_out ∪ E_BG_out).card = ∑ v ∈ Bad, (highDegNbhd G U v).card := by
      have hmap : E_BB_out ∪ E_BG_out =
          (Bad.sigma (fun v => highDegNbhd G U v)).map
            ⟨fun p => (p.1, p.2), fun a b h => by
              cases a; cases b; simp only [Prod.mk.injEq] at h; simp [h]⟩ := by
        ext ⟨v, u⟩
        simp only [E_BB_out, E_BG_out, E_BB, E_BG, highDegNbhd, activeNbhd, dirEdgeFinset,
          Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_map,
          Finset.mem_sigma, Sigma.exists]
        constructor
        · rintro (⟨⟨⟨⟨_, huU⟩, hadj⟩, hvB, _⟩, hlt⟩ | ⟨⟨⟨⟨_, huU⟩, hadj⟩, hvB, _⟩, hlt⟩)
          · exact ⟨v, u, ⟨hvB, ⟨huU, hadj⟩, hlt⟩, rfl⟩
          · exact ⟨v, u, ⟨hvB, ⟨huU, hadj⟩, hlt⟩, rfl⟩
        · rintro ⟨a, b, ⟨haB, ⟨hbU, hadj⟩, hlt⟩, hEq⟩
          cases hEq
          have haU : a ∈ U := (Finset.mem_filter.mp haB).1
          by_cases hbGood : IsGoodVertex G U b
          · exact Or.inr ⟨⟨⟨⟨haU, hbU⟩, hadj⟩, haB, Finset.mem_filter.mpr ⟨hbU, hbGood⟩⟩, hlt⟩
          · exact Or.inl ⟨⟨⟨⟨haU, hbU⟩, hadj⟩, haB, Finset.mem_filter.mpr ⟨hbU, hbGood⟩⟩, hlt⟩
      rw [hmap, Finset.card_map, Finset.card_sigma]
    have hdisj : Disjoint E_BB_out E_BG_out := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [E_BB_out, E_BG_out, E_BB, E_BG, Good, Bad, goodVertices, badVertices,
        Finset.mem_filter] at h1 h2
      exact h1.1.2.2.2 h2.1.2.2.2
    rw [← hEq1, Finset.card_union_of_disjoint hdisj]
  have hBad_ratio :
      2 * (∑ v ∈ Bad, (lowDegNbhd G U v).card) ≤ ∑ v ∈ Bad, (highDegNbhd G U v).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun v hv => ?_)
    have hnotGood : ¬IsGoodVertex G U v := (Finset.mem_filter.mp hv).2
    unfold IsGoodVertex at hnotGood
    have hpart := lowDegNbhd_add_highDegNbhd G U v
    omega
  -- Step 4: `|E_BG| = |E_GB| ≤ ∑_{v ∈ Good} activeDeg G U v` and `∑_{v ∈ Bad} d(v) = |E_BB| + |E_BG|`.
  have hBG_eq_GB : E_BG.card = E_GB.card := by
    refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ he
      simp only [E_BG, E_GB, Finset.mem_filter] at he ⊢
      exact ⟨swap_mem_dirEdgeFinset G U he.1, he.2.2, he.2.1⟩
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro ⟨u, v⟩ he
      refine ⟨(v, u), ?_, rfl⟩
      simp only [E_BG, E_GB, Finset.mem_filter] at he ⊢
      exact ⟨swap_mem_dirEdgeFinset G U he.1, he.2.2, he.2.1⟩
  have hGB_le_Good : E_GB.card ≤ ∑ v ∈ Good, activeDeg G U v := by
    have hEq : ∑ v ∈ Good, activeDeg G U v =
        ((dirEdgeFinset G U).filter (fun e => e.1 ∈ Good)).card := by
      have hmap : (dirEdgeFinset G U).filter (fun e => e.1 ∈ Good) =
          (Good.sigma (fun v => activeNbhd G U v)).map
            ⟨fun p => (p.1, p.2), fun a b h => by
              cases a; cases b; simp only [Prod.mk.injEq] at h; simp [h]⟩ := by
        ext ⟨v, u⟩
        simp only [dirEdgeFinset, activeNbhd, Finset.mem_filter, Finset.mem_product,
          Finset.mem_map, Finset.mem_sigma, Sigma.exists]
        constructor
        · rintro ⟨⟨⟨_, huU⟩, hadj⟩, hvG⟩
          exact ⟨v, u, ⟨hvG, huU, hadj⟩, rfl⟩
        · rintro ⟨a, b, ⟨haG, hbU, hadj⟩, hEq⟩
          cases hEq
          have haU : a ∈ U := (Finset.mem_filter.mp haG).1
          exact ⟨⟨⟨haU, hbU⟩, hadj⟩, haG⟩
      rw [hmap, Finset.card_map, Finset.card_sigma]
      rfl
    rw [hEq]
    refine Finset.card_le_card (fun e he => ?_)
    simp only [E_GB, Finset.mem_filter] at he ⊢
    exact ⟨he.1, he.2.1⟩
  have hBad_deg_eq : ∑ v ∈ Bad, activeDeg G U v = E_BB.card + E_BG.card := by
    have hdisj : Disjoint E_BB E_BG := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [E_BB, E_BG, Good, Bad, goodVertices, badVertices, Finset.mem_filter] at h1 h2
      exact h1.2.2.2 h2.2.2.2
    have hunion : E_BB ∪ E_BG = (dirEdgeFinset G U).filter (fun e => e.1 ∈ Bad) := by
      ext ⟨v, u⟩
      simp only [E_BB, E_BG, Good, Bad, goodVertices, badVertices, dirEdgeFinset, Finset.mem_union,
        Finset.mem_filter, Finset.mem_product]
      tauto
    have hcardBad : ((dirEdgeFinset G U).filter (fun e => e.1 ∈ Bad)).card =
        ∑ v ∈ Bad, activeDeg G U v := by
      have hmap : (dirEdgeFinset G U).filter (fun e => e.1 ∈ Bad) =
          (Bad.sigma (fun v => activeNbhd G U v)).map
            ⟨fun p => (p.1, p.2), fun a b h => by
              cases a; cases b; simp only [Prod.mk.injEq] at h; simp [h]⟩ := by
        ext ⟨v, u⟩
        simp only [dirEdgeFinset, activeNbhd, Finset.mem_filter, Finset.mem_product,
          Finset.mem_map, Finset.mem_sigma, Sigma.exists]
        constructor
        · rintro ⟨⟨⟨_, huU⟩, hadj⟩, hvB⟩
          exact ⟨v, u, ⟨hvB, huU, hadj⟩, rfl⟩
        · rintro ⟨a, b, ⟨haB, hbU, hadj⟩, hEq⟩
          cases hEq
          have haU : a ∈ U := (Finset.mem_filter.mp haB).1
          exact ⟨⟨⟨haU, hbU⟩, hadj⟩, haB⟩
      rw [hmap, Finset.card_map, Finset.card_sigma]
      rfl
    rw [← hcardBad, ← hunion, Finset.card_union_of_disjoint hdisj]
  have hBG_out_le : E_BG_out.card ≤ E_BG.card := Finset.card_le_card (Finset.filter_subset _ _)
  rw [dirEdgeFinset_card_eq_sum_deg, hU_part, hBad_deg_eq]
  omega

/-- Elementary natural-number second-order Bonferroni inequality:
for any `k : ℕ`, `2 * k ≤ 2 * (if 0 < k then 1 else 0) + k * (k - 1)`. -/
private theorem nat_bonferroni_two (k : Nat) :
    2 * k ≤ 2 * (if 0 < k then 1 else 0) + k * (k - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ r =>
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
      have hsq : 0 ≤ r * r := Nat.zero_le _
      nlinarith

/-- Pointwise Bonferroni inequality for any finite set of Boolean predicates:
`2 * ∑_{u ∈ K} 1[P u] ≤ 2 * 1[∃ u ∈ K, P u] + ∑_{u ∈ K} ∑_{w ∈ K \ {u}} 1[P u ∧ P w]`. -/
private theorem finset_bonferroni_pointwise {α : Type} [DecidableEq α]
    (K : Finset α) (P : α → Prop) [DecidablePred P] :
    2 * (K.filter P).card ≤
      2 * (if ∃ u ∈ K, P u then 1 else 0) +
        ∑ u ∈ K, ∑ w ∈ K.erase u, if P u ∧ P w then 1 else 0 := by
  let A := K.filter P
  have hEx : (if ∃ u ∈ K, P u then 1 else 0) = if 0 < A.card then 1 else 0 := by
    by_cases h : ∃ u ∈ K, P u
    · have hne : A.Nonempty := by
        rcases h with ⟨u, huK, hPu⟩
        exact ⟨u, Finset.mem_filter.mpr ⟨huK, hPu⟩⟩
      simp [h, Finset.card_pos.mpr hne]
    · have hemp : A = ∅ := by
        ext u; simp only [A, Finset.mem_filter, Finset.notMem_empty, iff_false]
        intro ⟨huK, hPu⟩; exact h ⟨u, huK, hPu⟩
      simp [h, hemp]
  have hpair : (∑ u ∈ K, ∑ w ∈ K.erase u, if P u ∧ P w then 1 else 0) =
      A.card * (A.card - 1) := by
    have hinner : ∀ u ∈ K,
        (∑ w ∈ K.erase u, if P u ∧ P w then 1 else 0) =
          if P u then (A.erase u).card else 0 := by
      intro u _
      by_cases hPu : P u
      · simp only [hPu, true_and, ↓reduceIte]
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext w
        simp [A, Finset.mem_filter, Finset.mem_erase, and_comm, and_left_comm]
      · simp [hPu]
    rw [Finset.sum_congr rfl hinner]
    have hsumA : (∑ u ∈ K, if P u then (A.erase u).card else 0) =
        ∑ u ∈ A, (A.erase u).card := by
      rw [← Finset.sum_filter]
    rw [hsumA]
    have hconst : ∀ u ∈ A, (A.erase u).card = A.card - 1 :=
      fun u hu => Finset.card_erase_of_mem hu
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  rw [hEx, hpair]
  exact nat_bonferroni_two A.card

/-- Minimal prefix selection lemma: given a finite set `S` with `∑_{u ∈ S} f u ≥ B` and every
element satisfying `f u < M`, there exists a subset `K ⊆ S` with `B ≤ ∑_{u ∈ K} f u < B + M`. -/
private theorem exists_subset_sum_in_window {α : Type} [DecidableEq α]
    (S : Finset α) (f : α → Nat) (B M : Nat)
    (hB : B ≤ ∑ u ∈ S, f u) (hM : 0 < M) (hsmall : ∀ u ∈ S, f u < M) :
    ∃ K ⊆ S, B ≤ (∑ u ∈ K, f u) ∧ (∑ u ∈ K, f u) < B + M := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty] at hB
    have hB0 : B = 0 := by omega
    subst hB0
    exact ⟨∅, Finset.Subset.rfl, by simp, by simp [hM]⟩
  | @insert a S' ha ih =>
    by_cases hS' : B ≤ ∑ u ∈ S', f u
    · rcases ih hS' (fun u hu => hsmall u (Finset.mem_insert_of_mem hu)) with ⟨K, hKS', hlo, hhi⟩
      exact ⟨K, hKS'.trans (Finset.subset_insert a S'), hlo, hhi⟩
    · refine ⟨insert a S', Finset.Subset.rfl, hB, ?_⟩
      rw [Finset.sum_insert ha]
      have haLt : f a < M := hsmall a (Finset.mem_insert_self a S')
      omega

/-- Exact pairwise-independent closed-neighborhood lower bound for every good active vertex `v`
with `activeDeg G U v ≥ 1`: at least `q² / 36` seeds place `v ∈ closedNbhdOn G U (I(s))`. -/
theorem goodVertex_closedNbhd_card_ge {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (v : Fin n) (hvU : v ∈ U)
    (hgood : IsGoodVertex G U v) (hdeg : 1 ≤ activeDeg G U v) :
    let q := kw85Prime n
    q * q ≤ 36 * (Finset.univ.filter
      (fun s : Fin (q * q) => v ∈ closedNbhdOn G U (kw85IndepSet G U q s))).card := by
  dsimp only
  set q := kw85Prime n
  have hqGt : 2 * n < q := kw85Prime_gt_two_mul n
  have hqGtN : n < q := by omega
  have hqPos : 0 < q := (kw85Prime_prime n).pos
  let L := lowDegNbhd G U v
  let t : Fin n → Nat := fun u => kw85Threshold q (activeDeg G U u)
  let Nv := Finset.univ.filter (fun s : Fin (q * q) => v ∈ closedNbhdOn G U (kw85IndepSet G U q s))
  -- Any `u ∈ L` that lands in `I(s)` puts `v ∈ closedNbhdOn G U (I(s))`.
  have hU_dom : ∀ u ∈ L, ∀ s : Fin (q * q), u ∈ kw85IndepSet G U q s → s ∈ Nv := by
    intro u hu s huI
    have huN : u ∈ activeNbhd G U v := (Finset.mem_filter.mp hu).1
    have hadj : G.Adj u v := G.symm.symm _ _ ((mem_activeNbhd G U v u).mp huN).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, (mem_closedNbhdOn G U _ v).mpr ?_⟩
    exact Or.inr ⟨hvU, u, huI, hadj⟩
  -- Every `u ∈ L` is in `U` and has `1 ≤ d(u) ≤ d(v) < n`.
  have hL_props : ∀ u ∈ L, u ∈ U ∧ 1 ≤ activeDeg G U u ∧ activeDeg G U u ≤ activeDeg G U v := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huN, hle⟩
    rcases (mem_activeNbhd G U v u).mp huN with ⟨huU, hadj⟩
    have hvNu : v ∈ activeNbhd G U u := (mem_activeNbhd G U u v).mpr ⟨hvU, G.symm.symm _ _ hadj⟩
    have hpos : 1 ≤ activeDeg G U u := Finset.card_pos.mpr ⟨v, hvNu⟩
    exact ⟨huU, hpos, hle⟩
  by_cases hbig : ∃ u₀ ∈ L, q ≤ 4 * t u₀
  · -- Case 1: Some neighbor `u₀ ∈ L` alone has threshold `t(u₀) ≥ q / 4`.
    rcases hbig with ⟨u₀, hu₀L, hbig₀⟩
    rcases hL_props u₀ hu₀L with ⟨hu₀U, hdu₀Pos, _⟩
    have hsurv := kw85IndepSet_survival_card_ge G U u₀ hu₀U hdu₀Pos
    dsimp only at hsurv
    have hsub : Finset.univ.filter (fun s : Fin (q * q) => u₀ ∈ kw85IndepSet G U q s) ⊆ Nv :=
      fun s hs => hU_dom u₀ hu₀L s (Finset.mem_filter.mp hs).2
    have hleCard := Finset.card_le_card hsub
    have h1 : q * q ≤ 4 * (q * t u₀) := by
      have hm := Nat.mul_le_mul_left q hbig₀
      linarith
    have h2 : q * t u₀ ≤ 2 * Nv.card := by
      have hsurv' : q * t u₀ ≤
          2 * (Finset.univ.filter (fun s : Fin (q * q) => u₀ ∈ kw85IndepSet G U q s)).card :=
        hsurv
      omega
    change q * q ≤ 36 * Nv.card
    omega
  · -- Case 2: Every `u ∈ L` has `4 * t u < q`; extract a truncated subset `K ⊆ L`
    -- with `q ≤ 12 * ∑_{u ∈ K} t u < 4 * q`.
    push Not at hbig
    have hsumL : q ≤ 12 * ∑ u ∈ L, t u := by
      have h1 : activeDeg G U v * q ≤ activeDeg G U v * (12 * ∑ u ∈ L, t u) := by
        calc
          activeDeg G U v * q ≤ (3 * L.card) * q := Nat.mul_le_mul_right q hgood
          _ = 3 * ∑ _u ∈ L, q := by rw [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ 3 * ∑ u ∈ L, 4 * activeDeg G U v * t u := by
                refine Nat.mul_le_mul_left 3 (Finset.sum_le_sum (fun u hu => ?_))
                rcases hL_props u hu with ⟨_, hduPos, hduLe⟩
                have hduLt : activeDeg G U u < n := activeDeg_lt_n G U u
                have hqle := q_le_four_mul_deg_mul_threshold hduPos (by omega : 2 * activeDeg G U u < q)
                have hstep : 4 * activeDeg G U u * t u ≤ 4 * activeDeg G U v * t u :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hduLe)
                exact Nat.le_trans hqle hstep
          _ = activeDeg G U v * (12 * ∑ u ∈ L, t u) := by
                rw [← Finset.mul_sum]; ring
      exact Nat.le_of_mul_le_mul_left h1 (by omega : 0 < activeDeg G U v)
    have hwin := exists_subset_sum_in_window L (fun u => 12 * t u) q (3 * q)
      (by rw [← Finset.mul_sum]; exact hsumL) (by omega)
      (fun u hu => by have := hbig u hu; omega)
    rcases hwin with ⟨K, hKL, hKlo, hKhi⟩
    set T := ∑ u ∈ K, t u
    have h12T : (∑ u ∈ K, 12 * t u) = 12 * T := by rw [← Finset.mul_sum]
    rw [h12T] at hKlo hKhi
    -- Sum the pointwise Bonferroni inequality over all `q²` seeds `s : Fin (q * q)`.
    have hbonf :
        2 * ∑ u ∈ K, (Finset.univ.filter (fun s : Fin (q * q) => u ∈ kw85IndepSet G U q s)).card ≤
        2 * Nv.card +
          ∑ u ∈ K, ∑ w ∈ K.erase u,
            (Finset.univ.filter (fun s : Fin (q * q) =>
              u ∈ kw85IndepSet G U q s ∧ w ∈ kw85IndepSet G U q s)).card := by
      have hpt : ∀ s : Fin (q * q),
          2 * (K.filter (fun u => u ∈ kw85IndepSet G U q s)).card ≤
          2 * (if s ∈ Nv then 1 else 0) +
            ∑ u ∈ K, ∑ w ∈ K.erase u,
              if u ∈ kw85IndepSet G U q s ∧ w ∈ kw85IndepSet G U q s then 1 else 0 := by
        intro s
        have hb := finset_bonferroni_pointwise K (fun u => u ∈ kw85IndepSet G U q s)
        have hExLe : (if ∃ u ∈ K, u ∈ kw85IndepSet G U q s then 1 else 0) ≤
            if s ∈ Nv then 1 else 0 := by
          split_ifs with h1 h2
          · exact le_refl 1
          · rcases h1 with ⟨u, huK, huI⟩
            exact False.elim (h2 (hU_dom u (hKL huK) s huI))
          · exact Nat.zero_le 1
          · exact le_refl 0
        have hb' :
            2 * (K.filter (fun u => u ∈ kw85IndepSet G U q s)).card ≤
            2 * (if ∃ u ∈ K, u ∈ kw85IndepSet G U q s then 1 else 0) +
              ∑ u ∈ K, ∑ w ∈ K.erase u,
                if u ∈ kw85IndepSet G U q s ∧ w ∈ kw85IndepSet G U q s then 1 else 0 := by
          convert hb using 2
          congr 1
          split_ifs <;> rfl
        exact Nat.le_trans hb' (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hExLe) _)
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (q * q))))
        (fun s _ => hpt s)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      have hLHS : (∑ s : Fin (q * q), (K.filter (fun u => u ∈ kw85IndepSet G U q s)).card) =
          ∑ u ∈ K, (Finset.univ.filter (fun s : Fin (q * q) => u ∈ kw85IndepSet G U q s)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      have hNvSum : (∑ s : Fin (q * q), if s ∈ Nv then 1 else 0) = Nv.card := by
        rw [Finset.sum_boole, Nat.cast_id]
        simp
      have hPairSum :
          (∑ s : Fin (q * q), ∑ u ∈ K, ∑ w ∈ K.erase u,
              if u ∈ kw85IndepSet G U q s ∧ w ∈ kw85IndepSet G U q s then 1 else 0) =
          ∑ u ∈ K, ∑ w ∈ K.erase u,
            (Finset.univ.filter (fun s : Fin (q * q) =>
              u ∈ kw85IndepSet G U q s ∧ w ∈ kw85IndepSet G U q s)).card := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        simp only [Finset.card_filter]
      rw [hLHS, hNvSum, hPairSum] at hsum
      exact hsum
    -- Lower bound the LHS using `kw85IndepSet_survival_card_ge`.
    have hLHS_ge : q * T ≤
        2 * ∑ u ∈ K,
          (Finset.univ.filter (fun s : Fin (q * q) => u ∈ kw85IndepSet G U q s)).card := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun u hu => ?_)
      rcases hL_props u (hKL hu) with ⟨huU, hduPos, _⟩
      exact kw85IndepSet_survival_card_ge G U u huU hduPos
    -- Upper bound the pairwise term by `T * T` via `I(s) ⊆ S(s)` and exact pairwise independence.
    have hPair_le :
        (∑ u ∈ K, ∑ w ∈ K.erase u,
          (Finset.univ.filter (fun s : Fin (q * q) =>
            u ∈ kw85IndepSet G U q s ∧ w ∈ kw85IndepSet G U q s)).card) ≤ T * T := by
      calc
        (∑ u ∈ K, ∑ w ∈ K.erase u,
          (Finset.univ.filter (fun s : Fin (q * q) =>
            u ∈ kw85IndepSet G U q s ∧ w ∈ kw85IndepSet G U q s)).card)
            ≤ ∑ u ∈ K, ∑ w ∈ K.erase u, t u * t w := by
              refine Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (fun w hw => ?_))
              rcases Finset.mem_erase.mp hw with ⟨hne, hwK⟩
              have hneVal : u.val ≠ w.val := fun h => hne (Fin.ext h.symm)
              have hsub :
                  Finset.univ.filter (fun s : Fin (q * q) =>
                    u ∈ kw85IndepSet G U q s ∧ w ∈ kw85IndepSet G U q s) ⊆
                  Finset.univ.filter (fun s : Fin (q * q) =>
                    kw85SeedHash q s u.val < t u ∧ kw85SeedHash q s w.val < t w) := by
                intro s hs
                rcases (Finset.mem_filter.mp hs).2 with ⟨huI, hwI⟩
                have huM := kw85IndepSet_subset_marked G U q s huI
                have hwM := kw85IndepSet_subset_marked G U q s hwI
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ s, (Finset.mem_filter.mp huM).2.2, (Finset.mem_filter.mp hwM).2.2⟩
              calc
                (Finset.univ.filter (fun s : Fin (q * q) =>
                    u ∈ kw85IndepSet G U q s ∧ w ∈ kw85IndepSet G U q s)).card
                    ≤ (Finset.univ.filter (fun s : Fin (q * q) =>
                        kw85SeedHash q s u.val < t u ∧ kw85SeedHash q s w.val < t w)).card :=
                      Finset.card_le_card hsub
                _ = t u * t w :=
                    kw85Hash_pairwise_card (Nat.lt_trans u.isLt hqGtN) (Nat.lt_trans w.isLt hqGtN)
                      hneVal (t u) (t w) (kw85Threshold_le q _) (kw85Threshold_le q _)
        _ ≤ ∑ u ∈ K, ∑ w ∈ K, t u * t w := by
              refine Finset.sum_le_sum (fun u _ => ?_)
              exact Finset.sum_le_sum_of_subset (Finset.erase_subset u K)
        _ = T * T := by
              simp only [← Finset.mul_sum, ← Finset.sum_mul]
              rfl
    -- Combine: `q * T ≤ 2 * Nv.card + T * T`, `q ≤ 12 * T`, and `3 * T ≤ q` (since `12 * T < 4 * q`).
    have h3T : 3 * T ≤ q := by omega
    have hTsq : 3 * (T * T) ≤ q * T := by
      have hm := Nat.mul_le_mul_right T h3T
      linarith
    have h6N : 2 * (q * T) ≤ 6 * Nv.card := by nlinarith
    have h3N : q * T ≤ 3 * Nv.card := by omega
    have hq12 := Nat.mul_le_mul_left q hKlo
    nlinarith

/-- Total pairwise-independent expectation lower bound over all `q²` seeds (exact integer form):
`q² * |dirEdgeFinset G U| ≤ 144 * ∑_{s : Fin (q * q)} |removedDirEdges G U (I(s))|`. -/
theorem kw85_det_edge_elimination_sum_ge {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) :
    let q := kw85Prime n
    (q * q) * (dirEdgeFinset G U).card ≤
      144 * ∑ s : Fin (q * q), (removedDirEdges G U (kw85IndepSet G U q s)).card := by
  dsimp only
  set q := kw85Prime n
  -- Step 1: For every seed `s`, `∑_{v ∈ goodVertices G U, v ∈ closedNbhd(I(s))} d(v) ≤ |removedDirEdges|`.
  have hseed : ∀ s : Fin (q * q),
      (∑ v ∈ goodVertices G U,
          if v ∈ closedNbhdOn G U (kw85IndepSet G U q s) then activeDeg G U v else 0) ≤
        (removedDirEdges G U (kw85IndepSet G U q s)).card := by
    intro s
    let C := closedNbhdOn G U (kw85IndepSet G U q s)
    let sub := (dirEdgeFinset G U).filter (fun e => e.1 ∈ goodVertices G U ∧ e.1 ∈ C)
    have hsubEq : sub.card = ∑ v ∈ goodVertices G U, if v ∈ C then activeDeg G U v else 0 := by
      have hmap : sub =
          (((goodVertices G U).filter (fun v => v ∈ C)).sigma (fun v => activeNbhd G U v)).map
            ⟨fun p => (p.1, p.2), fun a b h => by
              cases a; cases b; simp only [Prod.mk.injEq] at h; simp [h]⟩ := by
        ext ⟨v, u⟩
        simp only [sub, dirEdgeFinset, activeNbhd, Finset.mem_filter, Finset.mem_product,
          Finset.mem_map, Finset.mem_sigma, Sigma.exists]
        constructor
        · rintro ⟨⟨⟨_, huU⟩, hadj⟩, hvG, hvC⟩
          exact ⟨v, u, ⟨⟨hvG, hvC⟩, huU, hadj⟩, rfl⟩
        · rintro ⟨a, b, ⟨⟨haG, haC⟩, hbU, hadj⟩, hEq⟩
          cases hEq
          have haU : a ∈ U := (Finset.mem_filter.mp haG).1
          exact ⟨⟨⟨haU, hbU⟩, hadj⟩, haG, haC⟩
      rw [hmap, Finset.card_map, Finset.card_sigma, Finset.sum_filter]
      rfl
    rw [← hsubEq]
    refine Finset.card_le_card (fun e he => ?_)
    simp only [sub, removedDirEdges, Finset.mem_filter] at he ⊢
    exact ⟨he.1, Or.inl he.2.2⟩
  -- Step 2: Sum over all `s : Fin (q * q)`, swap sums, and apply `goodVertex_closedNbhd_card_ge`.
  have hsumSeeds :
      (q * q) * (∑ v ∈ goodVertices G U, activeDeg G U v) ≤
        36 * ∑ s : Fin (q * q), (removedDirEdges G U (kw85IndepSet G U q s)).card := by
    calc
      (q * q) * (∑ v ∈ goodVertices G U, activeDeg G U v)
          = ∑ v ∈ goodVertices G U, activeDeg G U v * (q * q) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun v _ => by ring)
      _ ≤ ∑ v ∈ goodVertices G U, activeDeg G U v *
            (36 * (Finset.univ.filter
              (fun s : Fin (q * q) => v ∈ closedNbhdOn G U (kw85IndepSet G U q s))).card) := by
            refine Finset.sum_le_sum (fun v hv => ?_)
            rcases Finset.mem_filter.mp hv with ⟨hvU, hvGood⟩
            by_cases hd0 : activeDeg G U v = 0
            · simp [hd0]
            · exact Nat.mul_le_mul_left _
                (goodVertex_closedNbhd_card_ge G U v hvU hvGood (by omega))
      _ = 36 * ∑ v ∈ goodVertices G U,
            ∑ s : Fin (q * q),
              if v ∈ closedNbhdOn G U (kw85IndepSet G U q s) then activeDeg G U v else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun v _ => ?_)
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
            ring
      _ = 36 * ∑ s : Fin (q * q),
            ∑ v ∈ goodVertices G U,
              if v ∈ closedNbhdOn G U (kw85IndepSet G U q s) then activeDeg G U v else 0 := by
            rw [Finset.sum_comm]
      _ ≤ 36 * ∑ s : Fin (q * q), (removedDirEdges G U (kw85IndepSet G U q s)).card :=
            Nat.mul_le_mul_left 36 (Finset.sum_le_sum (fun s _ => hseed s))
  -- Step 3: Multiply by `4` and apply `sum_deg_goodVertices_ge`.
  have hgoodDeg := sum_deg_goodVertices_ge G U
  have h4 := Nat.mul_le_mul_left (q * q) hgoodDeg
  nlinarith

/-- Rational expectation form of `kw85_det_edge_elimination_sum_ge`:
under the uniform distribution over all `q²` pairwise-independent seeds, the expected number
of removed directed edges is at least `(1 / 144) * |dirEdgeFinset G U|`. -/
theorem kw85_det_edge_elimination_expectation_rat {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (U : Finset (Fin n)) :
    let q := kw85Prime n
    ((1 : ℚ) / 144) * ((dirEdgeFinset G U).card : ℚ) ≤
      (∑ s : Fin (q * q), ((removedDirEdges G U (kw85IndepSet G U q s)).card : ℚ)) /
        ((q * q : Nat) : ℚ) := by
  dsimp only
  set q := kw85Prime n
  have hqPos : (0 : ℚ) < ((q * q : Nat) : ℚ) := by
    have hp := (kw85Prime_prime n).pos
    exact_mod_cast Nat.mul_pos hp hp
  have hnat := kw85_det_edge_elimination_sum_ge G U
  dsimp only at hnat
  have hqrat : (((q * q) * (dirEdgeFinset G U).card : Nat) : ℚ) ≤
      ((144 * ∑ s : Fin (q * q), (removedDirEdges G U (kw85IndepSet G U q s)).card : Nat) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hqrat hqPos ⊢
  rw [le_div_iff₀ hqPos]
  linarith

/-! ## Section 4: Deterministic Parallel Seed Selection & `O(log n)` Round Convergence -/

/-- Canonical first maximizer over `Fin m` (`m > 0`): returns the smallest index `s*` achieving
the maximum value of `score : Fin m → Nat`. -/
def firstArgMaxAux {m : Nat} (score : Fin m → Nat) :
    (k : Nat) → 0 < k → k ≤ m → Fin m
  | 0, hk, _ => False.elim (Nat.lt_irrefl 0 hk)
  | 1, _, hk => ⟨0, by omega⟩
  | k + 2, _, hk =>
    let best := firstArgMaxAux score (k + 1) (Nat.succ_pos k) (by omega)
    let cur : Fin m := ⟨k + 1, by omega⟩
    if score best < score cur then cur else best

/-- Predicate characterizing the unique first maximizer of `score : Fin m → Nat`. -/
def IsFirstMax {m : Nat} (score : Fin m → Nat) (s : Fin m) : Prop :=
  (∀ t : Fin m, t.val < s.val → score t < score s) ∧
    (∀ t : Fin m, score t ≤ score s)

private theorem firstArgMaxAux_spec {m : Nat} (score : Fin m → Nat) :
    ∀ (k : Nat) (hkPos : 0 < k) (hkLe : k ≤ m),
      let r := firstArgMaxAux score k hkPos hkLe
      r.val < k ∧
        (∀ t : Fin m, t.val < r.val → score t < score r) ∧
        (∀ t : Fin m, t.val < k → score t ≤ score r) := by
  intro k
  induction k with
  | zero => intro hk; exact False.elim (Nat.lt_irrefl 0 hk)
  | succ j ih =>
    cases j with
    | zero =>
      intro _ hkLe
      dsimp only [firstArgMaxAux]
      refine ⟨Nat.zero_lt_one, fun t ht => by omega, fun t ht => ?_⟩
      have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [ht0]
    | succ k =>
      intro _ hkLe
      have hprev := ih (Nat.succ_pos k) (by omega)
      dsimp only at hprev
      dsimp only [firstArgMaxAux]
      set best := firstArgMaxAux score (k + 1) (Nat.succ_pos k) (by omega)
      let cur : Fin m := ⟨k + 1, by omega⟩
      change let r := if score best < score cur then cur else best
        r.val < k + 2 ∧
          (∀ t : Fin m, t.val < r.val → score t < score r) ∧
          (∀ t : Fin m, t.val < k + 2 → score t ≤ score r)
      dsimp only
      split_ifs with hlt
      · refine ⟨Nat.lt_succ_self (k + 1), fun t ht => ?_, fun t ht => ?_⟩
        · exact Nat.lt_of_le_of_lt (hprev.2.2 t ht) hlt
        · by_cases htk : t.val < k + 1
          · exact le_of_lt (Nat.lt_of_le_of_lt (hprev.2.2 t htk) hlt)
          · have htEq : t = cur := Fin.ext (by dsimp only [cur]; omega)
            rw [htEq]
      · refine ⟨by omega, hprev.2.1, fun t ht => ?_⟩
        by_cases htk : t.val < k + 1
        · exact hprev.2.2 t htk
        · have htEq : t = cur := Fin.ext (by dsimp only [cur]; omega)
          rw [htEq]; omega

/-- Canonical first maximizer of `score : Fin m → Nat` for `0 < m`. -/
def firstArgMax {m : Nat} (hm : 0 < m) (score : Fin m → Nat) : Fin m :=
  firstArgMaxAux score m hm (le_refl m)

/-- `firstArgMax hm score` satisfies `IsFirstMax score`. -/
theorem firstArgMax_isFirstMax {m : Nat} (hm : 0 < m) (score : Fin m → Nat) :
    IsFirstMax score (firstArgMax hm score) := by
  have h := firstArgMaxAux_spec score m hm (le_refl m)
  dsimp only at h
  exact ⟨h.2.1, fun t => h.2.2 t t.isLt⟩

/-- Uniqueness of the first maximizer: any `s` satisfying `IsFirstMax score s` equals `firstArgMax`. -/
theorem eq_firstArgMax_of_isFirstMax {m : Nat} (hm : 0 < m) (score : Fin m → Nat)
    {s : Fin m} (hs : IsFirstMax score s) :
    s = firstArgMax hm score := by
  have hfm := firstArgMax_isFirstMax hm score
  rcases lt_trichotomy s.val (firstArgMax hm score).val with hlt | heq | hgt
  · have h1 := hfm.1 s hlt
    have h2 := hs.2 (firstArgMax hm score)
    omega
  · exact Fin.ext heq
  · have h1 := hs.1 (firstArgMax hm score) hgt
    have h2 := hfm.2 s
    omega

/-- Edge-removal score of seed `s : Fin (q * q)` on active subgraph `G[U]`. -/
def kw85SeedScore {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) (q : Nat) (s : Fin (q * q)) : Nat :=
  (removedDirEdges G U (kw85IndepSet G U q s)).card

/-- Deterministic parallel seed selection: evaluates all `q²` seeds in parallel and returns the
canonical first maximizer of `kw85SeedScore G U (kw85Prime n)`. -/
def kw85FindGoodSeed {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) : Fin (kw85Prime n * kw85Prime n) :=
  firstArgMax (Nat.mul_pos (kw85Prime_prime n).pos (kw85Prime_prime n).pos)
    (kw85SeedScore G U (kw85Prime n))

/-- Independent set selected in a single deterministic Karp–Wigderson / Luby round on `G[U]`. -/
def kw85RoundIndepSet {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) : Finset (Fin n) :=
  kw85IndepSet G U (kw85Prime n) (kw85FindGoodSeed G U)

/-- Residual active vertex set after one deterministic round on `G[U]`. -/
def kw85RoundNextActive {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) : Finset (Fin n) :=
  removeClosedNbhd G U (kw85RoundIndepSet G U)

/-- `kw85RoundIndepSet G U` is always an independent set inside `U`. -/
theorem kw85RoundIndepSet_isIndepOn {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) :
    IsIndepOn G U (kw85RoundIndepSet G U) :=
  kw85IndepSet_isIndepOn G U (kw85Prime n) (kw85FindGoodSeed G U)

/-- Single-round deterministic edge-elimination guarantee: `kw85FindGoodSeed G U` removes at least
a `1 / 144` fraction of all active directed edges. -/
theorem kw85_det_edge_elimination_round {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) :
    (dirEdgeFinset G U).card ≤ 144 * (removedDirEdges G U (kw85RoundIndepSet G U)).card := by
  set q := kw85Prime n
  have hq2Pos : 0 < q * q := Nat.mul_pos (kw85Prime_prime n).pos (kw85Prime_prime n).pos
  have hmax := (firstArgMax_isFirstMax hq2Pos (kw85SeedScore G U q)).2
  have hsumLe :
      (∑ s : Fin (q * q), kw85SeedScore G U q s) ≤
        (q * q) * kw85SeedScore G U q (kw85FindGoodSeed G U) := by
    calc
      (∑ s : Fin (q * q), kw85SeedScore G U q s)
          ≤ ∑ _s : Fin (q * q), kw85SeedScore G U q (kw85FindGoodSeed G U) :=
            Finset.sum_le_sum (fun s _ => hmax s)
      _ = (q * q) * kw85SeedScore G U q (kw85FindGoodSeed G U) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hexp := kw85_det_edge_elimination_sum_ge G U
  dsimp only at hexp
  have h1 : (q * q) * (dirEdgeFinset G U).card ≤
      (q * q) * (144 * kw85SeedScore G U q (kw85FindGoodSeed G U)) := by
    have hmul := Nat.mul_le_mul_left 144 hsumLe
    have heq : 144 * ((q * q) * kw85SeedScore G U q (kw85FindGoodSeed G U)) =
        (q * q) * (144 * kw85SeedScore G U q (kw85FindGoodSeed G U)) := by ring
    exact Nat.le_trans hexp (heq ▸ hmul)
  exact Nat.le_of_mul_le_mul_left h1 hq2Pos

/-- Exact geometric edge decay per deterministic round: `144 * |E'| ≤ 143 * |E|`. -/
theorem kw85_det_edge_decay_step {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) :
    144 * (dirEdgeFinset G (kw85RoundNextActive G U)).card ≤ 143 * (dirEdgeFinset G U).card := by
  have hcons := dirEdgeFinset_removeClosedNbhd_card G U (kw85RoundIndepSet G U)
  have helim := kw85_det_edge_elimination_round G U
  unfold kw85RoundNextActive
  omega

/-- State after `r` deterministic parallel rounds starting from active set `U`:
returns `(accumulated MIS, remaining active vertices)`. -/
def kw85IterateRounds {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Nat → Finset (Fin n) → Finset (Fin n) × Finset (Fin n)
  | 0, U => (∅, U)
  | r + 1, U =>
    let I₀ := kw85RoundIndepSet G U
    let U' := removeClosedNbhd G U I₀
    let res := kw85IterateRounds G r U'
    (I₀ ∪ res.1, res.2)

/-- After `r` rounds, directed edge count satisfies `144 ^ r * |E_r| ≤ 143 ^ r * |E_0|`. -/
theorem kw85IterateRounds_edges_decay {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ (r : Nat) (U : Finset (Fin n)),
      144 ^ r * (dirEdgeFinset G (kw85IterateRounds G r U).2).card ≤
        143 ^ r * (dirEdgeFinset G U).card := by
  intro r
  induction r with
  | zero => intro U; simp [kw85IterateRounds]
  | succ r ih =>
    intro U
    dsimp only [kw85IterateRounds]
    have hstep := kw85_det_edge_decay_step G U
    have hrec := ih (kw85RoundNextActive G U)
    calc
      144 ^ (r + 1) * (dirEdgeFinset G (kw85IterateRounds G r (kw85RoundNextActive G U)).2).card
          = 144 * (144 ^ r *
              (dirEdgeFinset G (kw85IterateRounds G r (kw85RoundNextActive G U)).2).card) := by
              rw [Nat.pow_succ]; ring
      _ ≤ 144 * (143 ^ r * (dirEdgeFinset G (kw85RoundNextActive G U)).card) :=
            Nat.mul_le_mul_left 144 hrec
      _ = 143 ^ r * (144 * (dirEdgeFinset G (kw85RoundNextActive G U)).card) := by ring
      _ ≤ 143 ^ r * (143 * (dirEdgeFinset G U).card) := Nat.mul_le_mul_left _ hstep
      _ = 143 ^ (r + 1) * (dirEdgeFinset G U).card := by rw [Nat.pow_succ]; ring

/-- Elementary Bernoulli inequality in `ℕ`: `a ^ k + k * a ^ (k - 1) ≤ (a + 1) ^ k` for `k ≥ 1`. -/
private theorem nat_bernoulli_succ (a : Nat) :
    ∀ k : Nat, a ^ (k + 1) + (k + 1) * a ^ k ≤ (a + 1) ^ (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      a ^ (k + 2) + (k + 2) * a ^ (k + 1)
          ≤ (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) := by
              rw [Nat.pow_succ a (k + 1), Nat.pow_succ a k]
              nlinarith [Nat.zero_le (a ^ k)]
      _ ≤ (a + 1) ^ (k + 1) * (a + 1) := Nat.mul_le_mul_right (a + 1) ih
      _ = (a + 1) ^ (k + 2) := (Nat.pow_succ (a + 1) (k + 1)).symm

/-- Every `143` rounds at least halves the edge count (`2 * 143 ^ 143 ≤ 144 ^ 143`). -/
theorem two_mul_pow_143_le_pow_144 : 2 * 143 ^ 143 ≤ 144 ^ 143 := by
  have hb := nat_bernoulli_succ 143 142
  have hEq : 143 ^ 143 + 143 * 143 ^ 142 = 2 * 143 ^ 143 := by
    rw [Nat.pow_succ 143 142]; ring
  linarith

/-- Elementary power-of-two upper bound `n < 2 ^ (Nat.log2 n + 1)` for all `n : Nat`. -/
theorem lt_two_pow_log2_succ (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : n < 2
    · have h0 : Nat.log2 n = 0 := by rw [Nat.log2_def]; simp [Nat.not_le.mpr h2]
      rw [h0]; omega
    · have hge : 2 ≤ n := by omega
      have hlog : Nat.log2 n = Nat.log2 (n / 2) + 1 := by rw [Nat.log2_def]; simp [hge]
      have hrec := ih (n / 2) (by omega)
      rw [hlog, Nat.pow_succ]
      omega

/-- Explicit `O(log n)` deterministic parallel round budget: `286 * Nat.log2 n + 286`. -/
def kw85RoundBudget (n : Nat) : Nat :=
  143 * (2 * Nat.log2 n + 2)

/-- Guaranteed `O(log n)` round convergence: after `kw85RoundBudget n` deterministic rounds,
ZERO active edges remain in `G`. -/
theorem kw85_det_mis_rounds_le {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U : Finset (Fin n)) :
    (dirEdgeFinset G (kw85IterateRounds G (kw85RoundBudget n) U).2).card = 0 := by
  set B := 2 * Nat.log2 n + 2
  set E_fin := (dirEdgeFinset G (kw85IterateRounds G (143 * B) U).2).card
  have hdec := kw85IterateRounds_edges_decay G (143 * B) U
  have hpow : 2 ^ B * (143 ^ 143) ^ B ≤ (144 ^ 143) ^ B := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left two_mul_pow_143_le_pow_144 B
  have hpow143 : (143 ^ 143) ^ B = 143 ^ (143 * B) := (Nat.pow_mul 143 143 B).symm
  have hpow144 : (144 ^ 143) ^ B = 144 ^ (143 * B) := (Nat.pow_mul 144 143 B).symm
  rw [hpow143, hpow144] at hpow
  have h1 : 143 ^ (143 * B) * (2 ^ B * E_fin) ≤ 143 ^ (143 * B) * (dirEdgeFinset G U).card := by
    calc
      143 ^ (143 * B) * (2 ^ B * E_fin) = (2 ^ B * 143 ^ (143 * B)) * E_fin := by
        rw [← Nat.mul_assoc, Nat.mul_comm (143 ^ (143 * B)) (2 ^ B)]
      _ ≤ 144 ^ (143 * B) * E_fin := Nat.mul_le_mul_right E_fin hpow
      _ ≤ 143 ^ (143 * B) * (dirEdgeFinset G U).card := hdec
  have hpos : 0 < 143 ^ (143 * B) := Nat.pow_pos (by omega)
  have h2 : 2 ^ B * E_fin ≤ (dirEdgeFinset G U).card := Nat.le_of_mul_le_mul_left h1 hpos
  have hE0 : (dirEdgeFinset G U).card ≤ n * n := dirEdgeFinset_card_le_sq G U
  have hltN := lt_two_pow_log2_succ n
  have hsqLt : n * n < 2 ^ B := by
    have hsq : n * n < 2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1) :=
      Nat.mul_lt_mul'' hltN hltN
    have hpowEq : 2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1) = 2 ^ B := by
      rw [← Nat.pow_add]
      congr 1; omega
    omega
  by_contra hne
  have hge1 : 1 ≤ E_fin := Nat.pos_of_ne_zero hne
  have hmulGe : 2 ^ B ≤ 2 ^ B * E_fin := Nat.le_mul_of_pos_right _ hge1
  omega

/-- Round-induction invariant for `kw85IterateRounds`: if `I_rem` is an `MIS` of the final residual
active set `res.2`, then `res.1 ∪ I_rem` is an `MIS` of `G[U]`. -/
theorem kw85IterateRounds_isMISOn {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ (r : Nat) (U I_rem : Finset (Fin n)),
      IsMISOn G (kw85IterateRounds G r U).2 I_rem →
      IsMISOn G U ((kw85IterateRounds G r U).1 ∪ I_rem) := by
  intro r
  induction r with
  | zero =>
    intro U I_rem hI
    simpa [kw85IterateRounds] using hI
  | succ r ih =>
    intro U I_rem hI
    dsimp only [kw85IterateRounds] at hI ⊢
    rw [Finset.union_assoc]
    exact isMISOn_union_of_removeClosedNbhd G U (kw85RoundIndepSet G U)
      ((kw85IterateRounds G r (removeClosedNbhd G U (kw85RoundIndepSet G U))).1 ∪ I_rem)
      (kw85RoundIndepSet_isIndepOn G U)
      (ih (removeClosedNbhd G U (kw85RoundIndepSet G U)) I_rem hI)

/-- Equivalent tail-recursive state update `(I_acc, U)` matching the circuit state transition
layer-by-layer (`kw85StepState G (I, U) = (I ∪ I₀, U \ (I₀ ∪ N_U(I₀)))`). -/
def kw85StepState {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (st : Finset (Fin n) × Finset (Fin n)) : Finset (Fin n) × Finset (Fin n) :=
  let I₀ := kw85RoundIndepSet G st.2
  (st.1 ∪ I₀, removeClosedNbhd G st.2 I₀)

/-- `r`-round tail-recursive iteration of `kw85StepState`. -/
def kw85IterState {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Nat → Finset (Fin n) × Finset (Fin n) → Finset (Fin n) × Finset (Fin n)
  | 0, st => st
  | r + 1, st => kw85StepState G (kw85IterState G r st)

/-- Equivalence between `kw85IterState` and `kw85IterateRounds` (used to align M3's `NC²`
circuit iteration directly with the correctness proof). -/
theorem kw85IterState_eq_iterateRounds {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ (r : Nat) (I₀ U : Finset (Fin n)),
      kw85IterState G r (I₀, U) =
        (I₀ ∪ (kw85IterateRounds G r U).1, (kw85IterateRounds G r U).2) := by
  intro r
  induction r with
  | zero =>
    intro I₀ U
    simp [kw85IterState, kw85IterateRounds]
  | succ r ih =>
    -- Prove by shifting one step from the front via a helper lemma.
    have hshift : ∀ k (st : Finset (Fin n) × Finset (Fin n)),
        kw85IterState G (k + 1) st = kw85IterState G k (kw85StepState G st) := by
      intro k
      induction k with
      | zero => intro st; rfl
      | succ k ihk =>
        intro st
        change kw85StepState G (kw85IterState G (k + 1) st) =
          kw85StepState G (kw85IterState G k (kw85StepState G st))
        rw [ihk st]
    intro I₀ U
    rw [hshift r (I₀, U)]
    dsimp only [kw85StepState, kw85IterateRounds]
    rw [ih (I₀ ∪ kw85RoundIndepSet G U) (removeClosedNbhd G U (kw85RoundIndepSet G U))]
    simp only [Finset.union_assoc]

end PNP.KW85SparseHighDegMISCore
