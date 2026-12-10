/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KPSY23DegreeAndNonnegReductionCore
import PNP.GPWQueryToCommClassLiftingCore

/-!
# KPSY '23 Balanced `DISJ` Reduction, Repaired `Max-Pos-CSP^{g_k}` (`k ≥ 2`), & `Max-CSP_n^f` Lower Bound

This module formalizes Section 4 (repaired Lemma 9, the `k = 1` `O(log m)` counterexample,
repaired Lemma 8 for all `k ≥ 1`, and Theorem 7) of Gillat Kol, Dmitry Paramonov, Raghuvansh R.
Saxena, and Huacheng Yu, *Characterizing the Multi-Pass Streaming Complexity for Solving Boolean
CSPs Exactly*, *ITCS 2023*, LIPIcs Vol. 251, pp. 80:1–80:15,
`https://doi.org/10.4230/LIPIcs.ITCS.2023.80`:

1. **Zero-Communication Weight-Balancing `DISJ` Reduction (`Section 2.3`, `Lemma 3` Bridge):**
   - Defines `hammingWeight`, `BalancedVec u m`, and `balancedDisj u m`.
   - Embeds unconstrained `disjFn u'` (`PNP.GPWQueryToCommClassLiftingCore`) into `balancedDisj u u'`
     for every `u ≥ 3 * u'` via `balanceAlice` (`(y, ¬y, 0^{u'})`), `balanceBob` (`(z, 0^{u'}, ¬z)`),
     and `padBalancedVec`, deriving `kpsy23_lemma3_balancedDisj_bpp_lb` directly from `disj_bpp_lb`
     with zero communication overhead.
2. **`[KPSY23-E1]` `k = 1` Falsification Witness & `O(log m)` Protocol for `Max-Pos-CSP_n^{g_1}`:**
   - Proves `gPred 1 w = w 0`, establishes `MaxPosCSPVal (gPred 1) Ψ = Ψ(1^n)`, and constructs an
     explicit `(⌈log₂(mA + 1)⌉ + 1)`-bit deterministic protocol (`kpsy23_lemma9_k1_det_log_ub`)
     refuting `Ω(n^1)` at `k = 1` (`kpsy23_lemma9_false_at_k1_counterexample`).
3. **Repaired `Lemma 9` (`k ≥ 2`) & Parity-Exact Equal-Size Split (`[KPSY23-E1, E3]`):**
   - Proves the `g_k` 3-clause OR-gadget identity (Equation 3, `gPred_triple_gadget_eq`) and the
     `k ≥ 2` unary negation identity `g_k(1^{k-1}, b) = ¬b` (`gPred_ones_neg`), handles both even
     and odd `n` with exact equal clause counts `|Ψ_y| = |Ψ_z|` via `(n % 2)` zero-valued `0^k`
     padding, proves Equation (4) (`lemma9_assignVal_identity`), and establishes
     `kpsy23_lemma9_repaired_maxposcsp_bpp_lb` (`CC(Max-Pos-CSP_n^{g_k}) = Ω(C(n, k))` for `k ≥ 2`).
4. **Repaired `Lemma 8` (All `k ≥ 1`) & `Theorem 7` (`CC(Max-CSP_n^f) = Ω(n^{deg(f)})`):**
   - Proves the `k = 1` base case directly in `Max-AND_n^1` using negated literals
     (`kpsy23_lemma8_k1_maxand_bpp_lb`), combines with computable disjoint-DNF expansion for `k ≥ 2`
     to establish `kpsy23_lemma8_maxand_bpp_lb` for all `k ≥ 1`, proves the combinatorial injection
     `(n / d) ^ d ≤ C(n, d)` (`div_pow_le_choose`), and derives `Theorem 7`
     (`kpsy23_theorem7_maxcsp_bpp_lb`, `kpsy23_theorem7_maxcsp_pow_bpp_lb`).

## References

- Gillat Kol, Dmitry Paramonov, Raghuvansh R. Saxena, and Huacheng Yu (2023), *Characterizing the
  Multi-Pass Streaming Complexity for Solving Boolean CSPs Exactly*, *ITCS 2023*, LIPIcs Vol. 251,
  Art. 80, pp. 80:1–80:15 (`https://doi.org/10.4230/LIPIcs.ITCS.2023.80`).
- Alexander A. Razborov (1990), *On the distributional complexity of disjointness*, *ICALP 1990*,
  LNCS Vol. 443, pp. 249–253 (`https://doi.org/10.1007/BFb0032036`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KPSY23DisjToMaxCSPLowerBoundCore

open Finset
open scoped BigOperators
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost)
open PNP.CommunicationComplexityClassesCore (PubRandProtocol countFin HasBPPCost)
open PNP.GPWQueryToCommClassLiftingCore (disjFn disj_bpp_lb)
open PNP.KPSY23DegreeAndNonnegReductionCore

private theorem ite_true {α : Sort*} {c : Prop} [Decidable c] (hc : c) {t e : α} :
    (if c then t else e) = t := by
  split_ifs; rfl

private theorem ite_false {α : Sort*} {c : Prop} [Decidable c] (hc : ¬c) {t e : α} :
    (if c then t else e) = e := by
  split_ifs; rfl

/-! ## Section 1: Balanced Set Disjointness & Zero-Communication Weight-Balancing Embedding -/

/-- Hamming weight `‖v‖ = |{i : Fin u | v i = true}|` of a Boolean vector `v : Fin u → Bool`. -/
def hammingWeight {u : ℕ} (v : Fin u → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin u => v i = true).card

/-- Express `hammingWeight v` as a sum of `0/1` coordinate indicators. -/
theorem hammingWeight_eq_sum {u : ℕ} (v : Fin u → Bool) :
    hammingWeight v = ∑ i : Fin u, if v i = true then 1 else 0 := by
  unfold hammingWeight
  rw [Finset.card_filter]

/-- Subtype of Boolean vectors in `{0, 1}^u` of exact Hamming weight `m`. -/
abbrev BalancedVec (u m : ℕ) := {v : Fin u → Bool // hammingWeight v = m}

/-- Fixed-weight Set Disjointness `DISJ_{u, m}` on `BalancedVec u m × BalancedVec u m`. -/
def balancedDisj (u m : ℕ) (y z : BalancedVec u m) : Bool :=
  disjFn u y.1 z.1

/-- `balancedDisj u m y z = true` iff no coordinate `i : Fin u` has `y i = true ∧ z i = true`. -/
theorem balancedDisj_eq_true_iff {u m : ℕ} {y z : BalancedVec u m} :
    balancedDisj u m y z = true ↔ ∀ i : Fin u, !(y.1 i && z.1 i) = true := by
  simp [balancedDisj, disjFn, List.all_eq_true, List.mem_finRange]

/-- `balancedDisj u m y z = false` iff some coordinate `i : Fin u` has `y i = true ∧ z i = true`. -/
theorem balancedDisj_eq_false_iff {u m : ℕ} {y z : BalancedVec u m} :
    balancedDisj u m y z = false ↔ ∃ i : Fin u, y.1 i = true ∧ z.1 i = true := by
  constructor
  · intro hf
    by_contra hnone
    push Not at hnone
    have ht : balancedDisj u m y z = true := by
      rw [balancedDisj_eq_true_iff]
      intro i
      cases hy : y.1 i <;> cases hz : z.1 i <;> simp
      exact hnone i hy hz
    rw [hf] at ht
    exact Bool.false_ne_true ht
  · rintro ⟨i, hy, hz⟩
    apply Bool.eq_false_iff.mpr
    intro ht
    have hi := balancedDisj_eq_true_iff.mp ht i
    simp [hy, hz] at hi

private def threeBlockEquiv (u' : ℕ) (hu' : 0 < u') : Fin 3 × Fin u' ≃ Fin (3 * u') where
  toFun p := ⟨p.1.1 * u' + p.2.1, by
    have h1 := p.1.2
    have h2 := p.2.2
    nlinarith⟩
  invFun i := (⟨i.1 / u', by
    rw [Nat.div_lt_iff_lt_mul hu']
    exact i.2⟩, ⟨i.1 % u', Nat.mod_lt _ hu'⟩)
  left_inv p := by
    ext
    · dsimp
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hu', Nat.div_eq_of_lt p.2.2, zero_add]
    · dsimp
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2]
  right_inv i := by
    apply Fin.ext
    dsimp
    have := Nat.div_add_mod i.1 u'
    linarith

/-- Alice's zero-communication weight-balancing map `y ↦ (y, ¬y, 0^{u'}) ∈ BalancedVec (3u') u'`. -/
def balanceAlice {u' : ℕ} (y : Fin u' → Bool) : BalancedVec (3 * u') u' :=
  ⟨fun i =>
    if h1 : i.1 < u' then y ⟨i.1, h1⟩
    else if h2 : i.1 < 2 * u' then !(y ⟨i.1 - u', by omega⟩)
    else false, by
    by_cases hu0 : u' = 0
    · subst hu0
      simp [hammingWeight]
    · have hu' : 0 < u' := Nat.pos_of_ne_zero hu0
      let raw : Fin (3 * u') → Bool := fun i =>
        if h1 : i.1 < u' then y ⟨i.1, h1⟩
        else if h2 : i.1 < 2 * u' then !(y ⟨i.1 - u', by omega⟩)
        else false
      change hammingWeight raw = u'
      rw [hammingWeight_eq_sum,
        ← Fintype.sum_equiv (threeBlockEquiv u' hu')
          (fun p => if raw (threeBlockEquiv u' hu' p) = true then 1 else 0)
          (fun i => if raw i = true then 1 else 0) (fun _ => rfl),
        Fintype.sum_prod_type_right]
      have hcol : ∀ j : Fin u',
          (∑ t : Fin 3, if raw (threeBlockEquiv u' hu' (t, j)) = true then 1 else 0) = 1 := by
        intro j
        rw [Fin.sum_univ_three]
        dsimp [raw]
        have h0 : (threeBlockEquiv u' hu' (0, j)).1 = j.1 := by simp [threeBlockEquiv]
        have h1 : (threeBlockEquiv u' hu' (1, j)).1 = u' + j.1 := by simp [threeBlockEquiv]
        have h2 : (threeBlockEquiv u' hu' (2, j)).1 = 2 * u' + j.1 := by simp [threeBlockEquiv]
        have hc0 : (threeBlockEquiv u' hu' (0, j)).1 < u' := by rw [h0]; exact j.2
        have hc1a : ¬((threeBlockEquiv u' hu' (1, j)).1 < u') := by rw [h1]; omega
        have hc1b : (threeBlockEquiv u' hu' (1, j)).1 < 2 * u' := by rw [h1]; have := j.2; omega
        have hc2a : ¬((threeBlockEquiv u' hu' (2, j)).1 < u') := by rw [h2]; omega
        have hc2b : ¬((threeBlockEquiv u' hu' (2, j)).1 < 2 * u') := by rw [h2]; omega
        simp only [hc0, hc1a, hc1b, hc2a, hc2b, ↓reduceDIte]
        have hj0 : (⟨(threeBlockEquiv u' hu' (0, j)).1, hc0⟩ : Fin u') = j := Fin.ext h0
        have hj1 : (⟨(threeBlockEquiv u' hu' (1, j)).1 - u', by omega⟩ : Fin u') = j := by
          apply Fin.ext; dsimp; rw [h1]; omega
        rw [hj0, hj1]
        cases y j <;> decide
      simp_rw [hcol]
      simp⟩

/-- Bob's zero-communication weight-balancing map `z ↦ (z, 0^{u'}, ¬z) ∈ BalancedVec (3u') u'`. -/
def balanceBob {u' : ℕ} (z : Fin u' → Bool) : BalancedVec (3 * u') u' :=
  ⟨fun i =>
    if h1 : i.1 < u' then z ⟨i.1, h1⟩
    else if _h2 : i.1 < 2 * u' then false
    else !(z ⟨i.1 - 2 * u', by omega⟩), by
    by_cases hu0 : u' = 0
    · subst hu0
      simp [hammingWeight]
    · have hu' : 0 < u' := Nat.pos_of_ne_zero hu0
      let raw : Fin (3 * u') → Bool := fun i =>
        if h1 : i.1 < u' then z ⟨i.1, h1⟩
        else if _h2 : i.1 < 2 * u' then false
        else !(z ⟨i.1 - 2 * u', by omega⟩)
      change hammingWeight raw = u'
      rw [hammingWeight_eq_sum,
        ← Fintype.sum_equiv (threeBlockEquiv u' hu')
          (fun p => if raw (threeBlockEquiv u' hu' p) = true then 1 else 0)
          (fun i => if raw i = true then 1 else 0) (fun _ => rfl),
        Fintype.sum_prod_type_right]
      have hcol : ∀ j : Fin u',
          (∑ t : Fin 3, if raw (threeBlockEquiv u' hu' (t, j)) = true then 1 else 0) = 1 := by
        intro j
        rw [Fin.sum_univ_three]
        dsimp [raw]
        have h0 : (threeBlockEquiv u' hu' (0, j)).1 = j.1 := by simp [threeBlockEquiv]
        have h1 : (threeBlockEquiv u' hu' (1, j)).1 = u' + j.1 := by simp [threeBlockEquiv]
        have h2 : (threeBlockEquiv u' hu' (2, j)).1 = 2 * u' + j.1 := by simp [threeBlockEquiv]
        have hc0 : (threeBlockEquiv u' hu' (0, j)).1 < u' := by rw [h0]; exact j.2
        have hc1a : ¬((threeBlockEquiv u' hu' (1, j)).1 < u') := by rw [h1]; omega
        have hc1b : (threeBlockEquiv u' hu' (1, j)).1 < 2 * u' := by rw [h1]; have := j.2; omega
        have hc2a : ¬((threeBlockEquiv u' hu' (2, j)).1 < u') := by rw [h2]; omega
        have hc2b : ¬((threeBlockEquiv u' hu' (2, j)).1 < 2 * u') := by rw [h2]; omega
        simp only [hc0, hc1a, hc1b, hc2a, hc2b, ↓reduceDIte]
        have hj0 : (⟨(threeBlockEquiv u' hu' (0, j)).1, hc0⟩ : Fin u') = j := Fin.ext h0
        have hj2 : (⟨(threeBlockEquiv u' hu' (2, j)).1 - 2 * u', by omega⟩ : Fin u') = j := by
          apply Fin.ext; dsimp; rw [h2]; omega
        rw [hj0, hj2]
        cases z j <;> decide
      simp_rw [hcol]
      simp⟩

/-- Pointwise disjointness equivalence `balancedDisj (3u') u' (balanceAlice y) (balanceBob z) = disjFn u' y z`. -/
theorem balancedDisj_balance_eq {u' : ℕ} (y z : Fin u' → Bool) :
    balancedDisj (3 * u') u' (balanceAlice y) (balanceBob z) = disjFn u' y z := by
  by_cases hd : disjFn u' y z = true
  · rw [hd]
    rw [balancedDisj_eq_true_iff]
    intro i
    simp only [disjFn, List.all_eq_true, List.mem_finRange] at hd
    dsimp [balanceAlice, balanceBob]
    by_cases h1 : i.1 < u'
    · simp only [h1, ↓reduceDIte]
      simpa using hd ⟨i.1, h1⟩ trivial
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : i.1 < 2 * u' <;> simp [h2]
  · have hdf : disjFn u' y z = false := Bool.eq_false_iff.mpr hd
    rw [hdf]
    rw [balancedDisj_eq_false_iff]
    have hex : ∃ j : Fin u', y j = true ∧ z j = true := by
      by_contra hnone
      push Not at hnone
      apply hd
      simp only [disjFn, List.all_eq_true, List.mem_finRange]
      intro j _
      cases hy : y j <;> cases hz : z j <;> simp
      exact hnone j hy hz
    obtain ⟨j, hy, hz⟩ := hex
    have hlt3 : j.1 < 3 * u' := by have := j.2; omega
    refine ⟨⟨j.1, hlt3⟩, ?_, ?_⟩
    · dsimp [balanceAlice]; simp [j.2, hy]
    · dsimp [balanceBob]; simp [j.2, hz]

/-- Pad a balanced vector `v : BalancedVec u₀ m` with trailing zeros into `BalancedVec u m` (`u₀ ≤ u`). -/
def padBalancedVec {u₀ u m : ℕ} (hle : u₀ ≤ u) (v : BalancedVec u₀ m) : BalancedVec u m :=
  ⟨fun i => if h : i.1 < u₀ then v.1 ⟨i.1, h⟩ else false, by
    rw [hammingWeight_eq_sum]
    have hsub : ∑ i : Fin u, (if (if h : i.1 < u₀ then v.1 ⟨i.1, h⟩ else false) = true then 1 else 0) =
        ∑ i ∈ (Finset.univ : Finset (Fin u)).filter (fun i => i.1 < u₀),
          (if (if h : i.1 < u₀ then v.1 ⟨i.1, h⟩ else false) = true then 1 else 0) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hnot
      have hge : ¬(i.1 < u₀) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      simp [hge]
    rw [hsub]
    refine Eq.trans ?_ v.2
    rw [hammingWeight_eq_sum]
    symm
    refine Finset.sum_bij (fun j _ => ⟨j.1, lt_of_lt_of_le j.2 hle⟩) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
    · intro j₁ _ j₂ _ heq
      exact Fin.ext (Fin.mk.injEq .. ▸ heq)
    · intro i hi
      have hlt := (Finset.mem_filter.mp hi).2
      exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, rfl⟩
    · intro j _
      simp [j.2]⟩

/-- Zero-padding preserves `balancedDisj` identically. -/
theorem balancedDisj_pad_eq {u₀ u m : ℕ} (hle : u₀ ≤ u) (y z : BalancedVec u₀ m) :
    balancedDisj u m (padBalancedVec hle y) (padBalancedVec hle z) = balancedDisj u₀ m y z := by
  by_cases hd : balancedDisj u₀ m y z = true
  · rw [hd, balancedDisj_eq_true_iff]
    intro i
    dsimp [padBalancedVec]
    by_cases hi : i.1 < u₀
    · simp only [hi, ↓reduceDIte]
      exact balancedDisj_eq_true_iff.mp hd ⟨i.1, hi⟩
    · simp [hi]
  · have hdf : balancedDisj u₀ m y z = false := Bool.eq_false_iff.mpr hd
    rw [hdf, balancedDisj_eq_false_iff]
    obtain ⟨j, hy, hz⟩ := balancedDisj_eq_false_iff.mp hdf
    refine ⟨⟨j.1, lt_of_lt_of_le j.2 hle⟩, ?_, ?_⟩
    · dsimp [padBalancedVec]; simp [j.2, hy]
    · dsimp [padBalancedVec]; simp [j.2, hz]

/-- **`Lemma 3` (`kpsy23_lemma3_balancedDisj_bpp_lb`, Razborov '90 Fixed-Weight `DISJ` Lower Bound):**
For every `r ≥ 1` and universe size `u ≥ 3 * (192 * r - 1)`, solving `balancedDisj u (192 * r - 1)`
within `BPP` communication cost `c` satisfies `r ≤ 120 * c + 6`. -/
theorem kpsy23_lemma3_balancedDisj_bpp_lb {r u c : ℕ} (hr : 1 ≤ r)
    (hu : 3 * (192 * r - 1) ≤ u)
    (h : HasBPPCost (balancedDisj u (192 * r - 1)) c) :
    r ≤ 120 * c + 6 := by
  let u' := 192 * r - 1
  have hdisj : HasBPPCost (disjFn u') c := by
    apply hasBPPCost_of_pullback
      (fun y => padBalancedVec hu (balanceAlice y))
      (fun z => padBalancedVec hu (balanceBob z))
      ?_ h
    intro y z
    rw [balancedDisj_pad_eq, balancedDisj_balance_eq]
  exact disj_bpp_lb hr hdisj

/-! ## Section 2: Protocol Combinators, `[KPSY23-E1]` `k = 1` Counterexample, & `g_k` Gadget -/

/-- Map the output of a `DetCommProtocol` through a pure function `h : α → β`. -/
def mapDetProto {X Y α β : Type} (h : α → β) :
    DetCommProtocol X Y α → DetCommProtocol X Y β
  | .leaf out => .leaf (h out)
  | .alice f l r => .alice f (mapDetProto h l) (mapDetProto h r)
  | .bob g l r => .bob g (mapDetProto h l) (mapDetProto h r)

/-- Evaluating `mapDetProto h π` applies `h` to `π.eval x y`. -/
@[simp]
theorem mapDetProto_eval {X Y α β : Type} (h : α → β) (π : DetCommProtocol X Y α)
    (x : X) (y : Y) :
    (mapDetProto h π).eval x y = h (π.eval x y) := by
  induction π with
  | leaf _ => rfl
  | alice f l r ihL ihR =>
      dsimp [mapDetProto, DetCommProtocol.eval]
      rw [ihL, ihR]
      split_ifs <;> rfl
  | bob g l r ihL ihR =>
      dsimp [mapDetProto, DetCommProtocol.eval]
      rw [ihL, ihR]
      split_ifs <;> rfl

/-- Mapping outputs of `DetCommProtocol` leaves worst-case communication cost unchanged. -/
@[simp]
theorem mapDetProto_ccCost {X Y α β : Type} (h : α → β) (π : DetCommProtocol X Y α) :
    (mapDetProto h π).ccCost = π.ccCost := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihL ihR => simp [mapDetProto, DetCommProtocol.ccCost, ihL, ihR]
  | bob _ _ _ ihL ihR => simp [mapDetProto, DetCommProtocol.ccCost, ihL, ihR]

/-- Output negation preserves `HasBPPCost` identically. -/
theorem hasBPPCost_of_neg_pullback {X Y X' Y' : Type} {f : X → Y → Bool} {g : X' → Y' → Bool}
    {c : ℕ} (fA : X → X') (fB : Y → Y') (heq : ∀ x y, f x y = !(g (fA x) (fB y)))
    (hg : HasBPPCost g c) : HasBPPCost f c := by
  rcases hg with ⟨π, hcost, herr⟩
  refine ⟨{
    R := π.R
    hR := π.hR
    prot := fun r => mapDetProto Bool.not (pullbackDetProto (π.prot r) fA fB)
    cost := π.cost
    cost_le := fun r => by simpa using π.cost_le r
  }, hcost, fun x y => ?_⟩
  have hsame : (fun r : Fin π.R =>
      (mapDetProto Bool.not (pullbackDetProto (π.prot r) fA fB)).eval x y != f x y) =
      (fun r : Fin π.R => (π.prot r).eval (fA x) (fB y) != g (fA x) (fB y)) := by
    funext r
    simp only [mapDetProto_eval, pullbackDetProto_eval, heq x y]
    cases (π.prot r).eval (fA x) (fB y) <;> cases g (fA x) (fB y) <;> rfl
  rw [hsame]
  exact herr (fA x) (fB y)

/-- Deterministic protocol combinator: Alice transmits a `b`-bit state `encA x : Fin (2 ^ b)` to
continue with continuation protocol `k (encA x)`. -/
def aliceSendFin {X Y α : Type} :
    ∀ (b : ℕ), (X → Fin (2 ^ b)) → (Fin (2 ^ b) → DetCommProtocol X Y α) →
      DetCommProtocol X Y α
  | 0, _, k => k ⟨0, Nat.one_pos⟩
  | b + 1, encA, k =>
      .alice (fun x => (encA x).1 % 2 == 1)
        (aliceSendFin b
          (fun x => ⟨(encA x).1 / 2, by
            rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
            exact lt_of_lt_of_eq (encA x).2 (Nat.pow_succ 2 b)⟩)
          (fun q => k ⟨2 * q.1, by
            have hq : q.1 < 2 ^ b := q.2
            have hp : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
            omega⟩))
        (aliceSendFin b
          (fun x => ⟨(encA x).1 / 2, by
            rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
            exact lt_of_lt_of_eq (encA x).2 (Nat.pow_succ 2 b)⟩)
          (fun q => k ⟨2 * q.1 + 1, by
            have hq : q.1 < 2 ^ b := q.2
            have hp : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
            omega⟩))

/-- `aliceSendFin b encA k` evaluates `k (encA x)` on `(x, y)` identically. -/
theorem aliceSendFin_eval {X Y α : Type} :
    ∀ (b : ℕ) (encA : X → Fin (2 ^ b)) (k : Fin (2 ^ b) → DetCommProtocol X Y α)
      (x : X) (y : Y),
      (aliceSendFin b encA k).eval x y = (k (encA x)).eval x y
  | 0, encA, k, x, y => by
      have h0 : encA x = ⟨0, Nat.one_pos⟩ := by
        apply Fin.ext
        have : (encA x).1 < 1 := (encA x).2
        omega
      rw [h0]
      rfl
  | b + 1, encA, k, x, y => by
      dsimp [aliceSendFin, DetCommProtocol.eval]
      have hlt : (encA x).1 < 2 ^ b * 2 := lt_of_lt_of_eq (encA x).2 (Nat.pow_succ 2 b)
      have hp : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
      have hmod := Nat.mod_two_eq_zero_or_one (encA x).1
      rcases hmod with hm0 | hm1
      · have hnot : ¬(((encA x).1 % 2 == 1) = true) := by simp [hm0]
        rw [ite_false hnot, aliceSendFin_eval b]
        have hfin : (⟨2 * ((encA x).1 / 2), by omega⟩ : Fin (2 ^ (b + 1))) = encA x := by
          apply Fin.ext
          dsimp
          have hdiv := Nat.div_add_mod (encA x).1 2
          omega
        rw [hfin]
      · have hcond : ((encA x).1 % 2 == 1) = true := by simp [hm1]
        rw [ite_true hcond, aliceSendFin_eval b]
        have hfin : (⟨2 * ((encA x).1 / 2) + 1, by omega⟩ : Fin (2 ^ (b + 1))) = encA x := by
          apply Fin.ext
          dsimp
          have hdiv := Nat.div_add_mod (encA x).1 2
          omega
        rw [hfin]

/-- If every continuation `k q` costs at most `c`, `aliceSendFin b encA k` costs at most `b + c`. -/
theorem aliceSendFin_ccCost_le {X Y α : Type} :
    ∀ (b c : ℕ) (encA : X → Fin (2 ^ b)) (k : Fin (2 ^ b) → DetCommProtocol X Y α),
      (∀ q, (k q).ccCost ≤ c) → (aliceSendFin b encA k).ccCost ≤ b + c
  | 0, c, _, k, hk => by
      simpa [aliceSendFin] using hk ⟨0, Nat.one_pos⟩
  | b + 1, c, encA, k, hk => by
      dsimp [aliceSendFin, DetCommProtocol.ccCost]
      have hp : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
      have hL := aliceSendFin_ccCost_le b c
        (fun x => ⟨(encA x).1 / 2, by
          rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
          exact lt_of_lt_of_eq (encA x).2 hp⟩)
        (fun q => k ⟨2 * q.1, by have := q.2; omega⟩)
        (fun q => hk ⟨2 * q.1, by have := q.2; omega⟩)
      have hR := aliceSendFin_ccCost_le b c
        (fun x => ⟨(encA x).1 / 2, by
          rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
          exact lt_of_lt_of_eq (encA x).2 hp⟩)
        (fun q => k ⟨2 * q.1 + 1, by have := q.2; omega⟩)
        (fun q => hk ⟨2 * q.1 + 1, by have := q.2; omega⟩)
      omega

/-- Deterministic protocol combinator: Bob transmits a `b`-bit state `encB y : Fin (2 ^ b)` to
continue with continuation protocol `k (encB y)`. -/
def bobSendFin {X Y α : Type} :
    ∀ (b : ℕ), (Y → Fin (2 ^ b)) → (Fin (2 ^ b) → DetCommProtocol X Y α) →
      DetCommProtocol X Y α
  | 0, _, k => k ⟨0, Nat.one_pos⟩
  | b + 1, encB, k =>
      .bob (fun y => (encB y).1 % 2 == 1)
        (bobSendFin b
          (fun y => ⟨(encB y).1 / 2, by
            rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
            exact lt_of_lt_of_eq (encB y).2 (Nat.pow_succ 2 b)⟩)
          (fun q => k ⟨2 * q.1, by
            have hq : q.1 < 2 ^ b := q.2
            have hp : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
            omega⟩))
        (bobSendFin b
          (fun y => ⟨(encB y).1 / 2, by
            rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
            exact lt_of_lt_of_eq (encB y).2 (Nat.pow_succ 2 b)⟩)
          (fun q => k ⟨2 * q.1 + 1, by
            have hq : q.1 < 2 ^ b := q.2
            have hp : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
            omega⟩))

/-- `bobSendFin b encB k` evaluates `k (encB y)` on `(x, y)` identically. -/
theorem bobSendFin_eval {X Y α : Type} :
    ∀ (b : ℕ) (encB : Y → Fin (2 ^ b)) (k : Fin (2 ^ b) → DetCommProtocol X Y α)
      (x : X) (y : Y),
      (bobSendFin b encB k).eval x y = (k (encB y)).eval x y
  | 0, encB, k, x, y => by
      have h0 : encB y = ⟨0, Nat.one_pos⟩ := by
        apply Fin.ext
        have : (encB y).1 < 1 := (encB y).2
        omega
      rw [h0]
      rfl
  | b + 1, encB, k, x, y => by
      dsimp [bobSendFin, DetCommProtocol.eval]
      have hlt : (encB y).1 < 2 ^ b * 2 := lt_of_lt_of_eq (encB y).2 (Nat.pow_succ 2 b)
      have hp : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
      have hmod := Nat.mod_two_eq_zero_or_one (encB y).1
      rcases hmod with hm0 | hm1
      · have hnot : ¬(((encB y).1 % 2 == 1) = true) := by simp [hm0]
        rw [ite_false hnot, bobSendFin_eval b]
        have hfin : (⟨2 * ((encB y).1 / 2), by omega⟩ : Fin (2 ^ (b + 1))) = encB y := by
          apply Fin.ext
          dsimp
          have hdiv := Nat.div_add_mod (encB y).1 2
          omega
        rw [hfin]
      · have hcond : ((encB y).1 % 2 == 1) = true := by simp [hm1]
        rw [ite_true hcond, bobSendFin_eval b]
        have hfin : (⟨2 * ((encB y).1 / 2) + 1, by omega⟩ : Fin (2 ^ (b + 1))) = encB y := by
          apply Fin.ext
          dsimp
          have hdiv := Nat.div_add_mod (encB y).1 2
          omega
        rw [hfin]

/-- If every continuation `k q` costs at most `c`, `bobSendFin b encB k` costs at most `b + c`. -/
theorem bobSendFin_ccCost_le {X Y α : Type} :
    ∀ (b c : ℕ) (encB : Y → Fin (2 ^ b)) (k : Fin (2 ^ b) → DetCommProtocol X Y α),
      (∀ q, (k q).ccCost ≤ c) → (bobSendFin b encB k).ccCost ≤ b + c
  | 0, c, _, k, hk => by
      simpa [bobSendFin] using hk ⟨0, Nat.one_pos⟩
  | b + 1, c, encB, k, hk => by
      dsimp [bobSendFin, DetCommProtocol.ccCost]
      have hp : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
      have hL := bobSendFin_ccCost_le b c
        (fun y => ⟨(encB y).1 / 2, by
          rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
          exact lt_of_lt_of_eq (encB y).2 hp⟩)
        (fun q => k ⟨2 * q.1, by have := q.2; omega⟩)
        (fun q => hk ⟨2 * q.1, by have := q.2; omega⟩)
      have hR := bobSendFin_ccCost_le b c
        (fun y => ⟨(encB y).1 / 2, by
          rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
          exact lt_of_lt_of_eq (encB y).2 hp⟩)
        (fun q => k ⟨2 * q.1 + 1, by have := q.2; omega⟩)
        (fun q => hk ⟨2 * q.1 + 1, by have := q.2; omega⟩)
      omega

/-- The KPSY '23 Section 4 gadget predicate `g_k(x_0, ..., x_{k-1}) = x_{k-1} ⊕ (⋁_{j < k-1} x_j)`. -/
def gPred : (k : ℕ) → (Fin k → Bool) → Bool
  | 0, _ => false
  | m + 1, w =>
      (w ⟨m, Nat.lt_succ_self m⟩) !=
        ((List.finRange m).any fun j => w ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self m)⟩)

/-- At `k = 1`, `[k - 1] = ∅`, so `g_1(w_0) = w_0 ⊕ false = w_0` is the monotone identity. -/
@[simp]
theorem gPred_one (w : Fin 1 → Bool) : gPred 1 w = w 0 := by
  simp [gPred]

/-- Every positive `g_1`-clause is simultaneously maximized by the all-ones assignment `1^n`. -/
theorem MaxPosCSPVal_gPred_one {n : ℕ} (Ψ : List (PosCSPClause n 1)) :
    MaxPosCSPVal (gPred 1) Ψ = posCspAssignVal (gPred 1) Ψ (fun _ => true) := by
  apply le_antisymm
  · unfold MaxPosCSPVal
    rw [MaxCSPVal_le_iff]
    intro x
    change posCspAssignVal (gPred 1) Ψ x ≤ posCspAssignVal (gPred 1) Ψ (fun _ => true)
    induction Ψ with
    | nil => simp [posCspAssignVal]
    | cons C Ψ ih =>
        simp only [posCspAssignVal, List.map_cons, cspAssignVal_cons] at ih ⊢
        have hle : C.toCSPClause.satVal (gPred 1) x ≤
            C.toCSPClause.satVal (gPred 1) (fun _ => true) := by
          unfold CSPClause.satVal CSPClause.evalPred PosCSPClause.toCSPClause
          rw [gPred_one, gPred_one]
          cases hC0 : C 0 with
          | const b =>
              simp only [hC0, PosCSPLiteral.toCSPLiteral, CSPLiteral.eval]
              exact le_refl _
          | var i =>
              simp only [hC0, PosCSPLiteral.toCSPLiteral, CSPLiteral.eval]
              by_cases hxi : x i = true <;> simp [hxi]
        exact Nat.add_le_add hle ih
  · exact cspAssignVal_le_MaxCSPVal (gPred 1) (Ψ.map PosCSPClause.toCSPClause) (fun _ => true)

/-- **`[KPSY23-E1]` Deterministic `O(log m)` Protocol for `Max-Pos-CSP_n^{g_1}`
(`kpsy23_lemma9_k1_det_log_ub`):**
For every `n, mA, mB, v`, `Max-Pos-CSP_n^{g_1}` is solved deterministically (and in `BPP`) using at
most `⌈log₂(mA + 1)⌉ + 1` bits of communication—completely independent of `n`—refuting the published
`Lemma 9` claim `CC(Max-Pos-CSP_n^{g_k}) ≥ Ω(n^k)` at `k = 1`. -/
theorem kpsy23_lemma9_k1_det_log_ub (n mA mB v : ℕ) :
    HasCCCost (maxPosCSPCommFn (gPred 1) n mA mB v) (Nat.clog 2 (mA + 1) + 1) ∧
    HasBPPCost (maxPosCSPCommFn (gPred 1) n mA mB v) (Nat.clog 2 (mA + 1) + 1) := by
  let b := Nat.clog 2 (mA + 1)
  let encA (ΨA : SizedPosCSPList n 1 mA) : Fin (2 ^ b) :=
    ⟨posCspAssignVal (gPred 1) ΨA.1 (fun _ => true), by
      have h1 : posCspAssignVal (gPred 1) ΨA.1 (fun _ => true) ≤ mA := by
        have := cspAssignVal_le_length (gPred 1) (ΨA.1.map PosCSPClause.toCSPClause) (fun _ => true)
        simpa [posCspAssignVal, ΨA.2] using this
      have h2 : mA + 1 ≤ 2 ^ b := Nat.le_pow_clog (by decide : 1 < 2) (mA + 1)
      omega⟩
  let proto : DetCommProtocol (SizedPosCSPList n 1 mA) (SizedPosCSPList n 1 mB) Bool :=
    aliceSendFin b encA fun qA =>
      .bob (fun ΨB => decide (v ≤ qA.1 + posCspAssignVal (gPred 1) ΨB.1 (fun _ => true)))
        (.leaf false) (.leaf true)
  have hcost : proto.ccCost ≤ b + 1 := by
    apply aliceSendFin_ccCost_le b 1 encA
    intro qA
    simp [DetCommProtocol.ccCost]
  have heval : ∀ ΨA ΨB, proto.eval ΨA ΨB = maxPosCSPCommFn (gPred 1) n mA mB v ΨA ΨB := by
    intro ΨA ΨB
    dsimp [proto]
    rw [aliceSendFin_eval]
    dsimp [DetCommProtocol.eval, encA, maxPosCSPCommFn, MaxPosCSPDecide]
    rw [MaxPosCSPVal_gPred_one]
    have happ : posCspAssignVal (gPred 1) (ΨA.1 ++ ΨB.1) (fun _ => true) =
        posCspAssignVal (gPred 1) ΨA.1 (fun _ => true) +
          posCspAssignVal (gPred 1) ΨB.1 (fun _ => true) := by
      simp [posCspAssignVal, List.map_append]
    rw [happ]
    by_cases hv : v ≤ posCspAssignVal (gPred 1) ΨA.1 (fun _ => true) +
        posCspAssignVal (gPred 1) ΨB.1 (fun _ => true) <;> simp [hv]
  refine ⟨⟨proto, hcost, heval⟩, ?_⟩
  refine ⟨{
    R := 1
    hR := Nat.zero_lt_one
    prot := fun _ => proto
    cost := b + 1
    cost_le := fun _ => hcost
  }, le_refl _, fun ΨA ΨB => ?_⟩
  have hz : countFin (fun _ : Fin 1 =>
      proto.eval ΨA ΨB != maxPosCSPCommFn (gPred 1) n mA mB v ΨA ΨB) = 0 := by
    simp [countFin, heval ΨA ΨB]
  simp [hz]

/-- **`[KPSY23-E1]` Asymptotic Refutation of Published `Lemma 9` at `k = 1`
(`kpsy23_lemma9_false_at_k1_counterexample`):**
For every growth target `N : ℕ` and clause count `mHalf : ℕ`, `Max-Pos-CSP_N^{g_1}` on equal half
sizes `mHalf` is solved in `⌈log₂(mHalf + 1)⌉ + 1` bits (e.g., `2` bits at `mHalf = 1` for all `N`). -/
theorem kpsy23_lemma9_false_at_k1_counterexample (N v : ℕ) :
    HasCCCost (maxPosCSPCommFn (gPred 1) N 1 1 v) 2 ∧
    HasBPPCost (maxPosCSPCommFn (gPred 1) N 1 1 v) 2 := by
  have hc : Nat.clog 2 (1 + 1) + 1 = 2 := by decide
  simpa [hc] using kpsy23_lemma9_k1_det_log_ub N 1 1 v

/-! ## Section 3: Repaired `Lemma 9` (`k ≥ 2`) — `CC(Max-Pos-CSP_n^{g_k}) = Ω(n^k)` -/

/-- Replace the last coordinate `k - 1` of `w : Fin k → Bool` with `false` (`(w_0, ..., w_{k-2}, 0)`). -/
def dropLastZero {k : ℕ} (w : Fin k → Bool) (j : Fin k) : Bool :=
  if j.1 + 1 = k then false else w j

/-- Zero out the first `k - 1` coordinates of `w : Fin k → Bool` (`(0^{k-1}, w_{k-1})`). -/
def onlyLast {k : ℕ} (w : Fin k → Bool) (j : Fin k) : Bool :=
  if j.1 + 1 = k then w j else false

/-- Tuple `(1^{k-1}, b) : Fin k → Bool` with ones in the first `k - 1` slots and `b` in the last. -/
def onesThen (k : ℕ) (b : Bool) (j : Fin k) : Bool :=
  if j.1 + 1 = k then b else true

private theorem gPred_succ (m : ℕ) (w : Fin (m + 1) → Bool) :
    gPred (m + 1) w =
      ((w ⟨m, Nat.lt_succ_self m⟩) !=
        ((List.finRange m).any fun j => w ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self m)⟩)) :=
  rfl

/-- `gPred k` evaluates to `false` on the all-zeros vector `0^k` for every `k : ℕ`. -/
@[simp]
theorem gPred_allZero (k : ℕ) : gPred k (fun _ => false) = false := by
  cases k <;> simp [gPred]

/-- **Equation (3) (`gPred_triple_gadget_eq`):**
For every `k ≥ 1` and `w : Fin k → Bool`,
`g_k(w) + g_k(w_0, ..., w_{k-2}, 0) + g_k(0^{k-1}, w_{k-1}) = 2 · (⋁_{j < k} w_j)`. -/
theorem gPred_triple_gadget_eq {k : ℕ} (hk : 1 ≤ k) (w : Fin k → Bool) :
    (if gPred k w then 1 else 0) +
      (if gPred k (dropLastZero w) then 1 else 0) +
      (if gPred k (onlyLast w) then 1 else 0) =
      2 * (if (List.finRange k).any w then 1 else 0) := by
  cases k with
  | zero => omega
  | succ m =>
      let b : Bool := (List.finRange m).any fun j => w ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self m)⟩
      let c : Bool := w ⟨m, Nat.lt_succ_self m⟩
      have hg1 : gPred (m + 1) w = (c != b) := rfl
      have hg2 : gPred (m + 1) (dropLastZero w) = (false != b) := by
        rw [gPred_succ]
        have hlast : dropLastZero w ⟨m, Nat.lt_succ_self m⟩ = false := by
          simp [dropLastZero]
        have hpref : ((List.finRange m).any fun j =>
            dropLastZero w ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self m)⟩) = b := by
          dsimp [b]
          congr 1
          funext j
          have hne : j.1 ≠ m := Nat.ne_of_lt j.2
          simp [dropLastZero, hne]
        rw [hlast, hpref]
      have hg3 : gPred (m + 1) (onlyLast w) = (c != false) := by
        rw [gPred_succ]
        have hlast : onlyLast w ⟨m, Nat.lt_succ_self m⟩ = c := by
          simp [onlyLast, c]
        have hpref : ((List.finRange m).any fun j =>
            onlyLast w ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self m)⟩) = false := by
          rw [Bool.eq_false_iff]
          intro hany
          rw [List.any_eq_true] at hany
          obtain ⟨j, _, hj⟩ := hany
          have hne : j.1 ≠ m := Nat.ne_of_lt j.2
          simp [onlyLast, hne] at hj
        rw [hlast, hpref]
      have hor : (List.finRange (m + 1)).any w = (b || c) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.or_eq_true, b, c]
        constructor
        · rintro ⟨j, hj⟩
          by_cases hjm : j.1 < m
          · left; exact ⟨⟨j.1, hjm⟩, by simpa using hj⟩
          · right
            have heq : j = ⟨m, Nat.lt_succ_self m⟩ := by
              apply Fin.ext; dsimp; have := j.2; omega
            simpa [heq] using hj
        · rintro (⟨j, hj⟩ | hc)
          · exact ⟨⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self m)⟩, hj⟩
          · exact ⟨⟨m, Nat.lt_succ_self m⟩, hc⟩
      rw [hg1, hg2, hg3, hor]
      cases b <;> cases c <;> decide

/-- **Crucial `k ≥ 2` Unary Negation Identity (`gPred_ones_neg`):**
Whenever `k ≥ 2`, `[k - 1]` is nonempty (`1^{k-1}` has OR `= true`), so `g_k(1^{k-1}, b) = ¬b`
(the exact step that fails at `k = 1`, where `g_1(b) = b`). -/
theorem gPred_ones_neg {k : ℕ} (hk : 2 ≤ k) (b : Bool) :
    gPred k (onesThen k b) = !b := by
  rcases k with _ | _ | m
  · omega
  · omega
  · rw [gPred_succ (m + 1)]
    have hlast : onesThen (m + 2) b ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = b := by
      simp [onesThen]
    have hpref : ((List.finRange (m + 1)).any fun j =>
        onesThen (m + 2) b ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self (m + 1))⟩) = true := by
      rw [List.any_eq_true]
      refine ⟨⟨0, Nat.succ_pos m⟩, List.mem_finRange _, ?_⟩
      simp [onesThen]
    rw [hlast, hpref]
    cases b <;> rfl

/-- Subtype `U_{n, k} = {S ⊆ [n] : |S| = k}` of `k`-element variable subsets. -/
abbrev KSubsets (n k : ℕ) := {S : Finset (Fin n) // S.card = k}

/-- Exact equivalence between `KSubsets n k` and `Finset.powersetCard k Finset.univ`. -/
def kSubsetsEquivPowersetCard (n k : ℕ) :
    KSubsets n k ≃ (Finset.powersetCard k (Finset.univ : Finset (Fin n))) where
  toFun S := ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S.1, S.2⟩⟩
  invFun S := ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact cardinality `|KSubsets n k| = C(n, k)`. -/
theorem card_kSubsets (n k : ℕ) : Fintype.card (KSubsets n k) = Nat.choose n k := by
  rw [Fintype.card_congr (kSubsetsEquivPowersetCard n k), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private noncomputable def enumKSubset {n k : ℕ} (S : KSubsets n k) : Fin k ≃ S.1 :=
  (Fintype.equivFinOfCardEq (by simp [S.2])).symm

/-- Triple of positive `g_k`-clauses `(x_S, (x_{S_{-k}}, 0), (0^{k-1}, x_{s_k}))` encoding `2 · ⋁_{i ∈ S} x_i`. -/
noncomputable def subsetOrTripleClauses {n k : ℕ} (S : KSubsets n k) :
    List (PosCSPClause n k) :=
  let e := enumKSubset S
  let c1 : PosCSPClause n k := fun j => .var (e j).1
  let c2 : PosCSPClause n k := fun j => if j.1 + 1 = k then .const false else .var (e j).1
  let c3 : PosCSPClause n k := fun j => if j.1 + 1 = k then .var (e j).1 else .const false
  [c1, c2, c3]

/-- Evaluating `subsetOrTripleClauses S` at `x` under `g_k` (`k ≥ 1`) yields `2` if `x` sets at least
one variable in `S` to `true`, and `0` otherwise. -/
theorem subsetOrTripleClauses_val {n k : ℕ} (hk : 1 ≤ k) (S : KSubsets n k)
    (x : Fin n → Bool) :
    posCspAssignVal (gPred k) (subsetOrTripleClauses S) x =
      2 * (if ∃ i ∈ S.1, x i = true then 1 else 0) := by
  let e := enumKSubset S
  let w : Fin k → Bool := fun j => x (e j).1
  dsimp [subsetOrTripleClauses, posCspAssignVal]
  simp only [List.map_cons, List.map_nil, cspAssignVal_cons, cspAssignVal_nil, add_zero]
  unfold CSPClause.satVal CSPClause.evalPred PosCSPClause.toCSPClause
  have hw1 : (fun j : Fin k => (PosCSPLiteral.var (e j).1).toCSPLiteral.eval x) = w := rfl
  have hw2 : (fun j : Fin k =>
      (if j.1 + 1 = k then PosCSPLiteral.const false else .var (e j).1).toCSPLiteral.eval x) =
      dropLastZero w := by
    funext j
    by_cases hj : j.1 + 1 = k <;> simp [dropLastZero, hj, PosCSPLiteral.toCSPLiteral, CSPLiteral.eval, w]
  have hw3 : (fun j : Fin k =>
      (if j.1 + 1 = k then PosCSPLiteral.var (e j).1 else .const false).toCSPLiteral.eval x) =
      onlyLast w := by
    funext j
    by_cases hj : j.1 + 1 = k <;> simp [onlyLast, hj, PosCSPLiteral.toCSPLiteral, CSPLiteral.eval, w]
  rw [hw1, hw2, hw3, ← Nat.add_assoc, gPred_triple_gadget_eq hk w]
  congr 1
  have hiff : ((List.finRange k).any w = true) ↔ (∃ i ∈ S.1, x i = true) := by
    simp only [List.any_eq_true, List.mem_finRange, true_and, w]
    exact ⟨fun ⟨j, hj⟩ => ⟨(e j).1, (e j).2, hj⟩,
      fun ⟨i, hiS, hxi⟩ => ⟨e.symm ⟨i, hiS⟩, by simpa using hxi⟩⟩
  by_cases hex : ∃ i ∈ S.1, x i = true
  · rw [ite_true hex, ite_true (hiff.mpr hex)]
  · have hnot : ¬((List.finRange k).any w = true) := fun h => hex (hiff.mp h)
    rw [ite_false hex, ite_false hnot]

/-- Positive unary negation clause `(1^{k-1}, x_i)` evaluating under `g_k` (`k ≥ 2`) to `1 - x_i`. -/
def posOnesVarClause {n : ℕ} (k : ℕ) (i : Fin n) : PosCSPClause n k :=
  fun j => if j.1 + 1 = k then .var i else .const true

/-- All-zeros dummy positive clause `0^k` evaluating under `g_k` to `0` on every assignment. -/
def posZeroClause (n k : ℕ) : PosCSPClause n k :=
  fun _ => .const false

private theorem posOnesVarClause_val {n k : ℕ} (hk : 2 ≤ k) (i : Fin n) (x : Fin n → Bool) :
    (posOnesVarClause k i).toCSPClause.satVal (gPred k) x = if x i = true then 0 else 1 := by
  unfold CSPClause.satVal CSPClause.evalPred PosCSPClause.toCSPClause posOnesVarClause
  have hfe : (fun j : Fin k =>
      (if j.1 + 1 = k then PosCSPLiteral.var i else .const true).toCSPLiteral.eval x) =
      onesThen k (x i) := by
    funext j
    by_cases hj : j.1 + 1 = k <;> simp [onesThen, hj, PosCSPLiteral.toCSPLiteral, CSPLiteral.eval]
  rw [hfe, gPred_ones_neg hk (x i)]
  cases x i <;> rfl

private theorem posZeroClause_val {n k : ℕ} (x : Fin n → Bool) :
    (posZeroClause n k).toCSPClause.satVal (gPred k) x = 0 := by
  unfold CSPClause.satVal CSPClause.evalPred PosCSPClause.toCSPClause posZeroClause
  have hfe : (fun _ : Fin k => (PosCSPLiteral.const false : PosCSPLiteral n).toCSPLiteral.eval x) =
      fun _ => false := rfl
  rw [hfe, gPred_allZero]
  rfl

private noncomputable def kSubsetsEquivFin (n k : ℕ) : KSubsets n k ≃ Fin (Nat.choose n k) :=
  Fintype.equivFinOfCardEq (card_kSubsets n k)

-- Ordered list of all `k`-element subsets of `Fin n` indexed via `kSubsetsEquivFin n k`.
private noncomputable def allKSubsetsList (n k : ℕ) : List (KSubsets n k) :=
  (List.finRange (Nat.choose n k)).map (kSubsetsEquivFin n k).symm

/-- Half-instance clause count `3 * (C(n, k) - m) + (n + 1) / 2` in repaired Lemma 9 (exact equal
size for Alice and Bob across both even and odd `n`). -/
def lemma9HalfLen (n k m : ℕ) : ℕ :=
  3 * (Nat.choose n k - m) + (n + 1) / 2

private theorem flatMap_subsetOrTriple_length {n k m : ℕ} (hm : m ≤ Nat.choose n k)
    (v : BalancedVec (Nat.choose n k) m) :
    (((allKSubsetsList n k).filter fun S => !(v.1 (kSubsetsEquivFin n k S))).flatMap
      subsetOrTripleClauses).length = 3 * (Nat.choose n k - m) := by
  have hlen3 : ∀ l : List (KSubsets n k),
      (l.flatMap subsetOrTripleClauses).length = 3 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons S l ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
        dsimp [subsetOrTripleClauses]
        omega
  rw [hlen3]
  congr 1
  dsimp [allKSubsetsList]
  rw [List.filter_map, List.length_map]
  have hfn : ((fun S => !(v.1 (kSubsetsEquivFin n k S))) ∘ (kSubsetsEquivFin n k).symm) =
      fun idx => !(v.1 idx) := by
    funext idx; simp
  rw [hfn]
  have hpart : ((List.finRange (Nat.choose n k)).filter fun idx => !(v.1 idx)).length +
      ((List.finRange (Nat.choose n k)).filter fun idx => v.1 idx).length = Nat.choose n k := by
    have := List.length_eq_length_filter_add (fun idx : Fin (Nat.choose n k) => v.1 idx)
      (l := List.finRange (Nat.choose n k))
    rw [List.length_finRange] at this
    omega
  have htrue : ((List.finRange (Nat.choose n k)).filter fun idx => v.1 idx).length = m := by
    refine Eq.trans ?_ v.2
    rw [hammingWeight]
    have hfeq : ((List.finRange (Nat.choose n k)).filter fun idx => v.1 idx).toFinset =
        Finset.univ.filter (fun idx => v.1 idx = true) := by
      ext idx; simp [List.mem_finRange]
    rw [← hfeq, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  omega

/-- Alice's positive `g_k`-clause list `Ψ_y` of exact length `lemma9HalfLen n k m` (`Section 4.1.1`,
repaired for odd `n` via `(n % 2)` zero-valued `0^k` padding). -/
noncomputable def lemma9AliceClauses {n k m : ℕ} (hm : m ≤ Nat.choose n k)
    (y : BalancedVec (Nat.choose n k) m) : SizedPosCSPList n k (lemma9HalfLen n k m) :=
  ⟨(((allKSubsetsList n k).filter fun S => !(y.1 (kSubsetsEquivFin n k S))).flatMap
      subsetOrTripleClauses) ++
    (((List.finRange n).filter fun i => decide (i.1 < n / 2)).map (posOnesVarClause k)) ++
    List.replicate (n % 2) (posZeroClause n k), by
    simp only [List.length_append, flatMap_subsetOrTriple_length hm y, List.length_map,
      List.length_replicate, lemma9HalfLen]
    have hhalf : ((List.finRange n).filter fun i : Fin n => decide (i.1 < n / 2)).length = n / 2 := by
      have hfeq : ((List.finRange n).filter fun i : Fin n => decide (i.1 < n / 2)).toFinset =
          Finset.univ.filter (fun i : Fin n => i.1 < n / 2) := by
        ext i; simp [List.mem_finRange]
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), hfeq]
      have hbij : (Finset.univ.filter fun i : Fin n => i.1 < n / 2).card =
          (Finset.univ : Finset (Fin (n / 2))).card := by
        symm
        refine Finset.card_bij (fun j _ => ⟨j.1, by have := j.2; omega⟩) ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
        · intro j₁ _ j₂ _ heq; exact Fin.ext (Fin.mk.injEq .. ▸ heq)
        · intro i hi
          have hlt := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, rfl⟩
      simpa using hbij
    rw [hhalf]
    omega⟩

/-- Bob's positive `g_k`-clause list `Ψ_z` of exact length `lemma9HalfLen n k m`. -/
noncomputable def lemma9BobClauses {n k m : ℕ} (hm : m ≤ Nat.choose n k)
    (z : BalancedVec (Nat.choose n k) m) : SizedPosCSPList n k (lemma9HalfLen n k m) :=
  ⟨(((allKSubsetsList n k).filter fun S => !(z.1 (kSubsetsEquivFin n k S))).flatMap
      subsetOrTripleClauses) ++
    (((List.finRange n).filter fun i => decide (n / 2 ≤ i.1)).map (posOnesVarClause k)), by
    simp only [List.length_append, flatMap_subsetOrTriple_length hm z, List.length_map,
      lemma9HalfLen]
    have hpart := List.length_eq_length_filter_add (fun i : Fin n => decide (i.1 < n / 2))
      (l := List.finRange n)
    rw [List.length_finRange] at hpart
    have hhalf : ((List.finRange n).filter fun i : Fin n => decide (i.1 < n / 2)).length = n / 2 := by
      have hfeq : ((List.finRange n).filter fun i : Fin n => decide (i.1 < n / 2)).toFinset =
          Finset.univ.filter (fun i : Fin n => i.1 < n / 2) := by
        ext i; simp [List.mem_finRange]
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), hfeq]
      have hbij : (Finset.univ.filter fun i : Fin n => i.1 < n / 2).card =
          (Finset.univ : Finset (Fin (n / 2))).card := by
        symm
        refine Finset.card_bij (fun j _ => ⟨j.1, by have := j.2; omega⟩) ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
        · intro j₁ _ j₂ _ heq; exact Fin.ext (Fin.mk.injEq .. ▸ heq)
        · intro i hi
          have hlt := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, rfl⟩
      simpa using hbij
    have hcomp : ((List.finRange n).filter fun i : Fin n => decide (n / 2 ≤ i.1)) =
        (List.finRange n).filter fun i : Fin n => !decide (i.1 < n / 2) := by
      congr 1; funext i
      by_cases h : i.1 < n / 2
      · have hnot : ¬(n / 2 ≤ i.1) := by omega
        simp [h, hnot]
      · have hge : n / 2 ≤ i.1 := by omega
        simp [h, hge]
    rw [hcomp]
    omega⟩

/-- Set `U_0(x) = {S ∈ KSubsets n k : ∀ i ∈ S, x i = false}` of all-zero `k`-subsets under `x`. -/
def zeroKSubsets {n : ℕ} (k : ℕ) (x : Fin n → Bool) : Finset (KSubsets n k) :=
  Finset.univ.filter fun S => ∀ i ∈ S.1, x i = false

/-- Cardinality `|U_0(x)| = C(n - ‖x‖, k)` of all-zero `k`-subsets under `x : Fin n → Bool`. -/
theorem card_zeroKSubsets {n : ℕ} (k : ℕ) (x : Fin n → Bool) :
    (zeroKSubsets k x).card = Nat.choose (n - hammingWeight x) k := by
  let Z : Finset (Fin n) := Finset.univ.filter fun i => x i = false
  have hZcard : Z.card = n - hammingWeight x := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => x i = true)
    have hZeq : Z = Finset.univ.filter (fun i : Fin n => ¬(x i = true)) := by
      ext i; cases x i <;> simp [Z]
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    rw [hZeq, hammingWeight]
    omega
  rw [← hZcard, ← Finset.card_powersetCard k Z]
  refine Finset.card_bij (fun S _ => S.1) ?_ ?_ ?_
  · intro S hS
    exact Finset.mem_powersetCard.mpr
      ⟨fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hS).2 i hi⟩,
       S.2⟩
  · intro S₁ _ S₂ _ heq; exact Subtype.ext heq
  · intro T hT
    obtain ⟨hTZ, hTc⟩ := Finset.mem_powersetCard.mp hT
    exact ⟨⟨T, hTc⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun i hi => (Finset.mem_filter.mp (hTZ hi)).2⟩, rfl⟩

-- Per-subset non-membership multiplicity `(1 - y_S) + (1 - z_S) ∈ {0, 1, 2}`.
private noncomputable def pairZeroMult {n k m : ℕ} (y z : BalancedVec (Nat.choose n k) m)
    (S : KSubsets n k) : ℕ :=
  (if y.1 (kSubsetsEquivFin n k S) = false then 1 else 0) +
  (if z.1 (kSubsetsEquivFin n k S) = false then 1 else 0)

/-- **Equation (4) (`lemma9_assignVal_identity`):**
For every `k ≥ 2`, `m ≤ u = C(n, k)`, balanced pair `(y, z)`, and assignment `x : Fin n → Bool`,
`Ψ(x) + 2 · ∑_{S ∈ U_0(x)} ((1 - y_S) + (1 - z_S)) + ‖x‖ = 4(u - m) + n`. -/
theorem lemma9_assignVal_identity {n k m : ℕ} (hk : 2 ≤ k) (hm : m ≤ Nat.choose n k)
    (y z : BalancedVec (Nat.choose n k) m) (x : Fin n → Bool) :
    posCspAssignVal (gPred k) ((lemma9AliceClauses hm y).1 ++ (lemma9BobClauses hm z).1) x +
      2 * (∑ S ∈ zeroKSubsets k x, pairZeroMult y z S) + hammingWeight x =
      4 * (Nat.choose n k - m) + n := by
  have hk1 : 1 ≤ k := by omega
  have htriple_sum : ∀ v : BalancedVec (Nat.choose n k) m,
      posCspAssignVal (gPred k)
        (((allKSubsetsList n k).filter fun S => !(v.1 (kSubsetsEquivFin n k S))).flatMap
          subsetOrTripleClauses) x =
        2 * ∑ S : KSubsets n k,
          (if v.1 (kSubsetsEquivFin n k S) = false then 1 else 0) *
            (if ∃ i ∈ S.1, x i = true then 1 else 0) := by
    intro v
    have hflat : ∀ l : List (KSubsets n k),
        posCspAssignVal (gPred k) (l.flatMap subsetOrTripleClauses) x =
          (l.map fun S => 2 * (if ∃ i ∈ S.1, x i = true then 1 else 0)).sum := by
      intro l
      induction l with
      | nil => simp [posCspAssignVal]
      | cons S l ih =>
          simp only [List.flatMap_cons, posCspAssignVal, List.map_append, cspAssignVal_append,
            List.map_cons, List.sum_cons] at ih ⊢
          rw [ih, ← subsetOrTripleClauses_val hk1 S x]
          rfl
    rw [hflat]
    have hfilt : ∀ l : List (KSubsets n k),
        ((l.filter fun S => !(v.1 (kSubsetsEquivFin n k S))).map fun S =>
          2 * (if ∃ i ∈ S.1, x i = true then 1 else 0)).sum =
          (l.map fun S => 2 * ((if v.1 (kSubsetsEquivFin n k S) = false then 1 else 0) *
            (if ∃ i ∈ S.1, x i = true then 1 else 0))).sum := by
      intro l
      induction l with
      | nil => simp
      | cons S l ih =>
          cases hv : v.1 (kSubsetsEquivFin n k S)
          · rw [List.filter_cons]
            simp only [hv, Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons, one_mul]
            rw [ih]
          · rw [List.filter_cons]
            have htf : ¬(true = false) := Bool.noConfusion
            simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons,
              List.sum_cons, ite_false htf, zero_mul, mul_zero, zero_add]
            rw [ih]
    rw [hfilt, Finset.mul_sum]
    have hnodup : (allKSubsetsList n k).Nodup :=
      (List.nodup_finRange _).map (kSubsetsEquivFin n k).symm.injective
    have hfeq : (allKSubsetsList n k).toFinset = (Finset.univ : Finset (KSubsets n k)) := by
      ext S
      simp only [allKSubsetsList, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and,
        Finset.mem_univ, iff_true]
      exact ⟨kSubsetsEquivFin n k S, (kSubsetsEquivFin n k).symm_apply_apply S⟩
    rw [← hfeq, List.sum_toFinset _ hnodup]
  have hunary_A : posCspAssignVal (gPred k)
      (((List.finRange n).filter fun i => decide (i.1 < n / 2)).map (posOnesVarClause k)) x +
      posCspAssignVal (gPred k)
        (((List.finRange n).filter fun i => decide (n / 2 ≤ i.1)).map (posOnesVarClause k)) x =
      ∑ i : Fin n, if x i = true then 0 else 1 := by
    have hmap : ∀ l : List (Fin n),
        posCspAssignVal (gPred k) (l.map (posOnesVarClause k)) x =
          (l.map fun i => if x i = true then 0 else 1).sum := by
      intro l
      induction l with
      | nil => simp [posCspAssignVal]
      | cons i l ih =>
          simp only [posCspAssignVal, List.map_cons, cspAssignVal_cons, List.sum_cons] at ih ⊢
          rw [ih, posOnesVarClause_val hk i x]
    rw [hmap, hmap]
    have hsplit : ∀ l : List (Fin n),
        ((l.filter fun i : Fin n => decide (i.1 < n / 2)).map
          fun i => if x i = true then 0 else 1).sum +
        ((l.filter fun i : Fin n => decide (n / 2 ≤ i.1)).map
          fun i => if x i = true then 0 else 1).sum =
        (l.map fun i => if x i = true then 0 else 1).sum := by
      intro l
      induction l with
      | nil => simp
      | cons i l ih =>
          by_cases hi : i.1 < n / 2
          · have hnot : ¬(n / 2 ≤ i.1) := by omega
            simp [List.filter_cons, hi, hnot, ← ih]
            omega
          · have hge : n / 2 ≤ i.1 := by omega
            simp [List.filter_cons, hi, hge, ← ih]
            omega
    rw [hsplit]
    have hfeq : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
      ext i; simp [List.mem_finRange]
    rw [← hfeq, List.sum_toFinset _ (List.nodup_finRange n)]
  have hdummy : posCspAssignVal (gPred k) (List.replicate (n % 2) (posZeroClause n k)) x = 0 := by
    have : ∀ t : ℕ, posCspAssignVal (gPred k) (List.replicate t (posZeroClause n k)) x = 0 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
          simp only [List.replicate_succ, posCspAssignVal, List.map_cons, cspAssignVal_cons] at ih ⊢
          rw [posZeroClause_val, ih, zero_add]
    exact this (n % 2)
  have hval_split : posCspAssignVal (gPred k)
      ((lemma9AliceClauses hm y).1 ++ (lemma9BobClauses hm z).1) x =
      2 * (∑ S : KSubsets n k, pairZeroMult y z S * (if ∃ i ∈ S.1, x i = true then 1 else 0)) +
        ∑ i : Fin n, (if x i = true then 0 else 1) := by
    dsimp [lemma9AliceClauses, lemma9BobClauses]
    simp only [posCspAssignVal, List.map_append, cspAssignVal_append] at htriple_sum hunary_A hdummy ⊢
    rw [htriple_sum y, htriple_sum z, hdummy]
    have hu := hunary_A
    have hpz : (∑ S : KSubsets n k, pairZeroMult y z S * (if ∃ i ∈ S.1, x i = true then 1 else 0)) =
        (∑ S : KSubsets n k,
          (if y.1 (kSubsetsEquivFin n k S) = false then 1 else 0) *
            (if ∃ i ∈ S.1, x i = true then 1 else 0)) +
        (∑ S : KSubsets n k,
          (if z.1 (kSubsetsEquivFin n k S) = false then 1 else 0) *
            (if ∃ i ∈ S.1, x i = true then 1 else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => by dsimp [pairZeroMult]; ring
    rw [hpz]
    linarith
  rw [hval_split]
  have hS_total : (∑ S : KSubsets n k, pairZeroMult y z S * (if ∃ i ∈ S.1, x i = true then 1 else 0)) +
      (∑ S ∈ zeroKSubsets k x, pairZeroMult y z S) =
      ∑ S : KSubsets n k, pairZeroMult y z S := by
    unfold zeroKSubsets
    rw [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hex : ∃ i ∈ S.1, x i = true
    · have hnot : ¬(∀ i ∈ S.1, x i = false) := by
        rintro hall
        obtain ⟨i, hi, hxi⟩ := hex
        rw [hall i hi] at hxi
        exact Bool.false_ne_true hxi
      rw [ite_true hex, ite_false hnot]
      omega
    · have hall : ∀ i ∈ S.1, x i = false := by
        intro i hi
        cases hxi : x i
        · rfl
        · exact False.elim (hex ⟨i, hi, hxi⟩)
      rw [ite_false hex, ite_true hall]
      omega
  have hpz_sum : ∑ S : KSubsets n k, pairZeroMult y z S = 2 * (Nat.choose n k - m) := by
    have hsingle : ∀ v : BalancedVec (Nat.choose n k) m,
        (∑ S : KSubsets n k, if v.1 (kSubsetsEquivFin n k S) = false then 1 else 0) =
          Nat.choose n k - m := by
      intro v
      rw [Fintype.sum_equiv (kSubsetsEquivFin n k) _
        (fun idx => if v.1 idx = false then 1 else 0) (fun _ => rfl)]
      have htot : (∑ idx : Fin (Nat.choose n k), if v.1 idx = false then 1 else 0) +
          (∑ idx : Fin (Nat.choose n k), if v.1 idx = true then 1 else 0) =
          Nat.choose n k := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ idx : Fin (Nat.choose n k),
            (if v.1 idx = false then 1 else 0) + (if v.1 idx = true then 1 else 0) = 1 := by
          intro idx; cases v.1 idx <;> rfl
        simp [h1]
      have hhw : (∑ idx : Fin (Nat.choose n k), if v.1 idx = true then 1 else 0) = m := by
        rw [← hammingWeight_eq_sum, v.2]
      omega
    unfold pairZeroMult
    rw [Finset.sum_add_distrib, hsingle y, hsingle z]
    omega
  have hx_sum : (∑ i : Fin n, if x i = true then 0 else 1) + hammingWeight x = n := by
    rw [hammingWeight_eq_sum, ← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin n, (if x i = true then 0 else 1) + (if x i = true then 1 else 0) = 1 := by
      intro i; cases x i <;> rfl
    simp [h1]
  linarith

private theorem choose_ge_sub_add_one {ℓ k : ℕ} (hk : 1 ≤ k) (hℓ : k ≤ ℓ) :
    ℓ - k + 1 ≤ Nat.choose ℓ k := by
  induction ℓ with
  | zero => omega
  | succ ℓ ih =>
      by_cases hkeq : k = ℓ + 1
      · subst hkeq; simp
      · have hkℓ : k ≤ ℓ := by omega
        have hih := ih hkℓ
        cases k with
        | zero => omega
        | succ k' =>
            have hcs : Nat.choose (ℓ + 1) (k' + 1) =
                Nat.choose ℓ k' + Nat.choose ℓ (k' + 1) := Nat.choose_succ_succ ℓ k'
            have hpos : 1 ≤ Nat.choose ℓ k' := Nat.choose_pos (by omega)
            omega

/-- **Exact `Lemma 9` Threshold Equivalence (`lemma9_opt_lt_iff_disj`, `Section 4.1.2`):**
For `k ≥ 2`, `m ≤ u = C(n, k)`, and threshold `C = 4(u - m) + k`,
`MaxPosCSPVal (gPred k) (Ψ_y ++ Ψ_z) < C ↔ balancedDisj u m y z = true`. -/
theorem lemma9_opt_lt_iff_disj {n k m : ℕ} (hk : 2 ≤ k) (hm : m ≤ Nat.choose n k)
    (y z : BalancedVec (Nat.choose n k) m) :
    let C := 4 * (Nat.choose n k - m) + k
    MaxPosCSPVal (gPred k) ((lemma9AliceClauses hm y).1 ++ (lemma9BobClauses hm z).1) < C ↔
      balancedDisj (Nat.choose n k) m y z = true := by
  intro C
  constructor
  · intro hlt
    by_contra hnot
    have hdf : balancedDisj (Nat.choose n k) m y z = false := Bool.eq_false_iff.mpr hnot
    obtain ⟨idx, hy, hz⟩ := balancedDisj_eq_false_iff.mp hdf
    let SStar : KSubsets n k := (kSubsetsEquivFin n k).symm idx
    have hSidx : kSubsetsEquivFin n k SStar = idx := (kSubsetsEquivFin n k).apply_symm_apply idx
    let xStar : Fin n → Bool := fun i => !decide (i ∈ SStar.1)
    have hhw : hammingWeight xStar = n - k := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i => xStar i = true)
      have hcomp : Finset.univ.filter (fun i : Fin n => ¬(xStar i = true)) = SStar.1 := by
        ext i; simp [xStar]
      rw [Finset.card_univ, Fintype.card_fin, hcomp, SStar.2] at hpart
      rw [hammingWeight]
      omega
    have hU0 : zeroKSubsets k xStar = {SStar} := by
      ext S
      simp only [zeroKSubsets, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, xStar]
      constructor
      · intro hsub
        apply Subtype.ext
        apply Finset.eq_of_subset_of_card_le
        · intro i hi
          have h := hsub i hi
          simpa using h
        · rw [SStar.2, S.2]
      · rintro rfl i hi; simp [hi]
    have hpz0 : pairZeroMult y z SStar = 0 := by
      unfold pairZeroMult
      rw [hSidx, hy, hz]
      rfl
    have heq4 := lemma9_assignVal_identity hk hm y z xStar
    rw [hU0, Finset.sum_singleton, hpz0, mul_zero, add_zero, hhw] at heq4
    have hkn : k ≤ n := by
      rw [← SStar.2]
      exact (Finset.card_le_univ SStar.1).trans (by simp)
    have hval_eq : posCspAssignVal (gPred k)
        ((lemma9AliceClauses hm y).1 ++ (lemma9BobClauses hm z).1) xStar = C := by
      dsimp [C]; omega
    have hge : C ≤ MaxPosCSPVal (gPred k)
        ((lemma9AliceClauses hm y).1 ++ (lemma9BobClauses hm z).1) := by
      rw [← hval_eq]
      exact cspAssignVal_le_MaxCSPVal (gPred k) _ xStar
    omega
  · intro hdisj
    rw [Nat.lt_iff_le_pred (by dsimp [C]; omega)]
    unfold MaxPosCSPVal
    rw [MaxCSPVal_le_iff]
    intro x
    change posCspAssignVal (gPred k)
      ((lemma9AliceClauses hm y).1 ++ (lemma9BobClauses hm z).1) x ≤ C - 1
    have heq4 := lemma9_assignVal_identity hk hm y z x
    have hhw_le : hammingWeight x ≤ n := by
      unfold hammingWeight
      exact (Finset.card_le_univ _).trans (by simp)
    have hpz_ge1 : ∀ S ∈ zeroKSubsets k x, 1 ≤ pairZeroMult y z S := by
      intro S _
      have hd := balancedDisj_eq_true_iff.mp hdisj (kSubsetsEquivFin n k S)
      unfold pairZeroMult
      cases hy : y.1 (kSubsetsEquivFin n k S) <;>
        cases hz : z.1 (kSubsetsEquivFin n k S) <;> simp [hy, hz] at hd ⊢
    have hsum_ge : (zeroKSubsets k x).card ≤ ∑ S ∈ zeroKSubsets k x, pairZeroMult y z S := by
      calc (zeroKSubsets k x).card
          = ∑ _S ∈ zeroKSubsets k x, 1 := by simp
        _ ≤ ∑ S ∈ zeroKSubsets k x, pairZeroMult y z S := Finset.sum_le_sum hpz_ge1
    rw [card_zeroKSubsets] at hsum_ge
    let ℓ := n - hammingWeight x
    by_cases hℓ : k ≤ ℓ
    · have hc1 : ℓ - k + 1 ≤ Nat.choose ℓ k := choose_ge_sub_add_one (by omega) hℓ
      have hc2 : 1 ≤ Nat.choose ℓ k := Nat.choose_pos hℓ
      have h2sum : ℓ - k + 2 ≤ 2 * ∑ S ∈ zeroKSubsets k x, pairZeroMult y z S := by
        dsimp [ℓ] at hc1 hc2 ⊢
        omega
      dsimp [C, ℓ] at h2sum ⊢
      omega
    · dsimp [C, ℓ] at hℓ ⊢
      omega

/-- **Repaired `Lemma 9` (`kpsy23_lemma9_repaired_maxposcsp_bpp_lb`, `[KPSY23-E1]`):**
For every `k ≥ 2`, `r ≥ 1`, and `n` satisfying `3 * (192 * r - 1) ≤ C(n, k)`, there exist an equal
half-size `mHalf` and threshold `C` such that solving `Max-Pos-CSP_n^{g_k}` within `BPP`
communication cost `c` implies `r ≤ 120 * c + 6`. -/
theorem kpsy23_lemma9_repaired_maxposcsp_bpp_lb {k n r c : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r)
    (hu : 3 * (192 * r - 1) ≤ Nat.choose n k) :
    let u' := 192 * r - 1
    let mHalf := lemma9HalfLen n k u'
    let C := 4 * (Nat.choose n k - u') + k
    HasBPPCost (maxPosCSPCommFn (gPred k) n mHalf mHalf C) c →
      r ≤ 120 * c + 6 := by
  intro u' mHalf C hCSP
  have hm : u' ≤ Nat.choose n k := by dsimp [u']; omega
  have hdisj : HasBPPCost (balancedDisj (Nat.choose n k) u') c := by
    apply hasBPPCost_of_neg_pullback
      (lemma9AliceClauses hm)
      (lemma9BobClauses hm)
      ?_ hCSP
    intro y z
    unfold maxPosCSPCommFn MaxPosCSPDecide
    have hiff := lemma9_opt_lt_iff_disj hk hm y z
    dsimp only at hiff
    by_cases hd : balancedDisj (Nat.choose n k) u' y z = true
    · have hlt : MaxPosCSPVal (gPred k)
          ((lemma9AliceClauses hm y).1 ++ (lemma9BobClauses hm z).1) < C := hiff.mpr hd
      have hnot : ¬(C ≤ MaxPosCSPVal (gPred k)
          ((lemma9AliceClauses hm y).1 ++ (lemma9BobClauses hm z).1)) := by omega
      simp [hd, hnot]
    · have hdf : balancedDisj (Nat.choose n k) u' y z = false := Bool.eq_false_iff.mpr hd
      have hge : C ≤ MaxPosCSPVal (gPred k)
          ((lemma9AliceClauses hm y).1 ++ (lemma9BobClauses hm z).1) := by
        by_contra hnot
        exact hd (hiff.mp (by omega))
      simp [hdf, hge]
  exact kpsy23_lemma3_balancedDisj_bpp_lb hr hu hdisj

/-! ## Section 4: Repaired `Lemma 8` (All `k ≥ 1`) & `Theorem 7` (`CC(Max-CSP_n^f) = Ω(n^{deg(f)})`) -/

/-- Alice's `m` positive 1-clauses `(x_i)` (`y_i = 1`) for the `k = 1` `Max-AND_n^1` base case. -/
def maxAnd1Alice {n m : ℕ} (y : BalancedVec n m) : SizedCSPList n 1 m :=
  ⟨((List.finRange n).filter fun i => y.1 i).map (fun i _ => .var i), by
    rw [List.length_map]
    refine Eq.trans ?_ y.2
    rw [hammingWeight]
    have hfeq : ((List.finRange n).filter fun i => y.1 i).toFinset =
        Finset.univ.filter (fun i => y.1 i = true) := by
      ext i; simp [List.mem_finRange]
    rw [← hfeq, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]⟩

/-- Bob's `m` negated 1-clauses `(¬x_i)` (`z_i = 1`) for the `k = 1` `Max-AND_n^1` base case. -/
def maxAnd1Bob {n m : ℕ} (z : BalancedVec n m) : SizedCSPList n 1 m :=
  ⟨((List.finRange n).filter fun i => z.1 i).map (fun i _ => .negVar i), by
    rw [List.length_map]
    refine Eq.trans ?_ z.2
    rw [hammingWeight]
    have hfeq : ((List.finRange n).filter fun i => z.1 i).toFinset =
        Finset.univ.filter (fun i => z.1 i = true) := by
      ext i; simp [List.mem_finRange]
    rw [← hfeq, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]⟩

/-- Exact `Max-AND_n^1` value `2m - |y ∩ z|` on the negated-literal reduction (`[KPSY23-E1]`). -/
theorem maxAnd1_val_eq {n m : ℕ} (y z : BalancedVec n m) :
    MaxANDVal n 1 ((maxAnd1Alice y).1 ++ (maxAnd1Bob z).1) +
      (Finset.univ.filter fun i : Fin n => y.1 i && z.1 i).card = 2 * m := by
  have hassign : ∀ x : Fin n → Bool,
      cspAssignVal (andPred 1) ((maxAnd1Alice y).1 ++ (maxAnd1Bob z).1) x =
        ∑ i : Fin n,
          ((if y.1 i = true ∧ x i = true then 1 else 0) +
           (if z.1 i = true ∧ x i = false then 1 else 0)) := by
    intro x
    rw [cspAssignVal_append, Finset.sum_add_distrib]
    have hA : cspAssignVal (andPred 1) (maxAnd1Alice y).1 x =
        ∑ i : Fin n, if y.1 i = true ∧ x i = true then 1 else 0 := by
      dsimp [maxAnd1Alice]
      have hmap : ∀ l : List (Fin n),
          cspAssignVal (andPred 1) ((l.filter fun i => y.1 i).map (fun i _ => .var i)) x =
            (l.map fun i => if y.1 i = true ∧ x i = true then 1 else 0).sum := by
        intro l
        induction l with
        | nil => rfl
        | cons i l ih =>
            cases hy : y.1 i <;> cases hx : x i <;>
              simp [List.filter_cons, hy, hx, cspAssignVal_cons, CSPClause.satVal,
                CSPClause.evalPred, andPred, CSPLiteral.eval, ih]
      rw [hmap]
      have hfeq : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
        ext i; simp [List.mem_finRange]
      rw [← hfeq, List.sum_toFinset _ (List.nodup_finRange n)]
    have hB : cspAssignVal (andPred 1) (maxAnd1Bob z).1 x =
        ∑ i : Fin n, if z.1 i = true ∧ x i = false then 1 else 0 := by
      dsimp [maxAnd1Bob]
      have hmap : ∀ l : List (Fin n),
          cspAssignVal (andPred 1) ((l.filter fun i => z.1 i).map (fun i _ => .negVar i)) x =
            (l.map fun i => if z.1 i = true ∧ x i = false then 1 else 0).sum := by
        intro l
        induction l with
        | nil => rfl
        | cons i l ih =>
            cases hz : z.1 i <;> cases hx : x i <;>
              simp [List.filter_cons, hz, hx, cspAssignVal_cons, CSPClause.satVal,
                CSPClause.evalPred, andPred, CSPLiteral.eval, ih]
      rw [hmap]
      have hfeq : (List.finRange n).toFinset = (Finset.univ : Finset (Fin n)) := by
        ext i; simp [List.mem_finRange]
      rw [← hfeq, List.sum_toFinset _ (List.nodup_finRange n)]
    rw [hA, hB]
  have hinter : (Finset.univ.filter fun i : Fin n => y.1 i && z.1 i).card =
      ∑ i : Fin n, if y.1 i = true ∧ z.1 i = true then 1 else 0 := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => by cases y.1 i <;> cases z.1 i <;> rfl
  have h2m : 2 * m =
      (∑ i : Fin n, if y.1 i = true then 1 else 0) +
        (∑ i : Fin n, if z.1 i = true then 1 else 0) := by
    rw [← hammingWeight_eq_sum, ← hammingWeight_eq_sum, y.2, z.2]
    ring
  have hub : ∀ x : Fin n → Bool,
      cspAssignVal (andPred 1) ((maxAnd1Alice y).1 ++ (maxAnd1Bob z).1) x +
        (Finset.univ.filter fun i : Fin n => y.1 i && z.1 i).card ≤ 2 * m := by
    intro x
    rw [hassign x, hinter, h2m, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    cases y.1 i <;> cases z.1 i <;> cases x i <;> decide
  have hlb : cspAssignVal (andPred 1) ((maxAnd1Alice y).1 ++ (maxAnd1Bob z).1) y.1 +
      (Finset.univ.filter fun i : Fin n => y.1 i && z.1 i).card = 2 * m := by
    rw [hassign y.1, hinter, h2m, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases y.1 i <;> cases z.1 i <;> decide
  apply le_antisymm
  · obtain ⟨x, hx⟩ := exists_assign_eq_MaxCSPVal (andPred 1) ((maxAnd1Alice y).1 ++ (maxAnd1Bob z).1)
    rw [MaxANDVal, ← hx]
    exact hub x
  · rw [← hlb]
    exact Nat.add_le_add_right
      (cspAssignVal_le_MaxCSPVal (andPred 1) ((maxAnd1Alice y).1 ++ (maxAnd1Bob z).1) y.1) _

/-- **`[KPSY23-E1]` Repaired `Lemma 8` Base Case at `k = 1` (`kpsy23_lemma8_k1_maxand_bpp_lb`):**
For every `r ≥ 1` and `n ≥ 3 * (192 * r - 1)`, solving `Max-AND_n^1` on equal half-sizes
`u' = 192 * r - 1` and threshold `2 * u'` within `BPP` cost `c` implies `r ≤ 120 * c + 6`. -/
theorem kpsy23_lemma8_k1_maxand_bpp_lb {n r c : ℕ} (hr : 1 ≤ r)
    (hn : 3 * (192 * r - 1) ≤ n) :
    let u' := 192 * r - 1
    HasBPPCost (maxANDCommFn n 1 u' u' (2 * u')) c →
      r ≤ 120 * c + 6 := by
  intro u' hAND
  have hdisj : HasBPPCost (balancedDisj n u') c := by
    apply hasBPPCost_of_pullback
      maxAnd1Alice
      maxAnd1Bob
      ?_ hAND
    intro y z
    unfold maxANDCommFn MaxANDDecide
    have hval := maxAnd1_val_eq y z
    by_cases hd : balancedDisj n u' y z = true
    · have hemp : (Finset.univ.filter fun i : Fin n => y.1 i && z.1 i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _
        have hi := balancedDisj_eq_true_iff.mp hd i
        cases hy : y.1 i <;> cases hz : z.1 i <;> simp [hy, hz] at hi ⊢
      rw [hemp, Finset.card_empty, add_zero] at hval
      simp [hd, hval]
    · have hdf : balancedDisj n u' y z = false := Bool.eq_false_iff.mpr hd
      obtain ⟨i, hy, hz⟩ := balancedDisj_eq_false_iff.mp hdf
      have hpos : 0 < (Finset.univ.filter fun j : Fin n => y.1 j && z.1 j).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hy, hz]⟩⟩
      have hlt : MaxANDVal n 1 ((maxAnd1Alice y).1 ++ (maxAnd1Bob z).1) < 2 * u' := by omega
      have hnot : ¬(2 * u' ≤ MaxANDVal n 1 ((maxAnd1Alice y).1 ++ (maxAnd1Bob z).1)) := by omega
      simp [hdf, hnot]
  exact kpsy23_lemma3_balancedDisj_bpp_lb hr hn hdisj

/-- Computable duplicate-free list of all Boolean vectors `Fin k → Bool`. -/
def allBoolVecs : (k : ℕ) → List (Fin k → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 =>
      (allBoolVecs k).map (fun u => Fin.cons (α := fun _ => Bool) false u) ++
        (allBoolVecs k).map (fun u => Fin.cons (α := fun _ => Bool) true u)

private theorem allBoolVecs_nodup : ∀ k : ℕ, (allBoolVecs k).Nodup
  | 0 => List.nodup_singleton _
  | k + 1 => by
      dsimp [allBoolVecs]
      rw [List.nodup_append]
      have hinj : ∀ b : Bool,
          Function.Injective (fun u : Fin k → Bool => Fin.cons (α := fun _ => Bool) b u) := by
        intro b u v heq
        funext i
        have := congrFun heq i.succ
        simpa using this
      refine ⟨(allBoolVecs_nodup k).map (hinj false), (allBoolVecs_nodup k).map (hinj true), ?_⟩
      intro v₁ h₁ v₂ h₂ heq
      obtain ⟨u₁, _, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨u₂, _, rfl⟩ := List.mem_map.mp h₂
      have h0 := congrFun heq 0
      simp at h0

private theorem mem_allBoolVecs : ∀ (k : ℕ) (a : Fin k → Bool), a ∈ allBoolVecs k
  | 0, a => by
      have : a = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
      rw [this]; exact List.mem_singleton_self _
  | k + 1, a => by
      dsimp [allBoolVecs]
      rw [List.mem_append]
      let tail : Fin k → Bool := fun i => a i.succ
      have hcons : Fin.cons (α := fun _ => Bool) (a 0) tail = a := by
        funext j; refine Fin.cases rfl (fun _ => rfl) j
      cases ha0 : a 0
      · left
        rw [← hcons, ha0]
        exact List.mem_map_of_mem (f := fun u => Fin.cons (α := fun _ => Bool) false u)
          (mem_allBoolVecs k tail)
      · right
        rw [← hcons, ha0]
        exact List.mem_map_of_mem (f := fun u => Fin.cons (α := fun _ => Bool) true u)
          (mem_allBoolVecs k tail)

/-- Expand a positive `g`-clause `C : PosCSPClause n k` into disjoint `AND_k`-clauses over `{a : g a = true}`. -/
def dnfExpandPosClause {n k : ℕ} (g : (Fin k → Bool) → Bool) (C : PosCSPClause n k) :
    List (CSPClause n k) :=
  ((allBoolVecs k).filter g).map fun a j =>
    if a j then (C j).toCSPLiteral else (C j).toCSPLiteral.neg

/-- Disjoint-DNF expansion preserves exact clause satisfaction pointwise (`Section 4`, L644–650). -/
theorem dnfExpandPosClause_assignVal {n k : ℕ} (g : (Fin k → Bool) → Bool)
    (C : PosCSPClause n k) (x : Fin n → Bool) :
    cspAssignVal (andPred k) (dnfExpandPosClause g C) x =
      C.toCSPClause.satVal g x := by
  let target : Fin k → Bool := fun j => (C j).toCSPLiteral.eval x
  have hterm : ∀ a : Fin k → Bool,
      CSPClause.satVal (andPred k)
        (fun j => if a j then (C j).toCSPLiteral else (C j).toCSPLiteral.neg) x =
        if a = target then 1 else 0 := by
    intro a
    unfold CSPClause.satVal CSPClause.evalPred
    have hiff : andPred k (fun j =>
        (if a j then (C j).toCSPLiteral else (C j).toCSPLiteral.neg).eval x) = true ↔
        a = target := by
      rw [andPred_eq_true_iff]
      constructor
      · intro hall
        funext j
        have hj := hall j
        cases ha : a j <;> cases ht : target j <;>
          simp [ha, target, ht] at hj <;> rfl
      · rintro rfl j
        cases ht : target j <;> simp [target, ht]
    by_cases heq : a = target
    · rw [ite_true heq, ite_true (hiff.mpr heq)]
    · have hnot : ¬(andPred k (fun j =>
          (if a j then (C j).toCSPLiteral else (C j).toCSPLiteral.neg).eval x) = true) :=
        fun h => heq (hiff.mp h)
      rw [ite_false heq, ite_false hnot]
  dsimp [dnfExpandPosClause, cspAssignVal]
  rw [List.map_map]
  have hfn : ((fun C' => CSPClause.satVal (andPred k) C' x) ∘
      fun (a : Fin k → Bool) (j : Fin k) =>
        if a j then (C j).toCSPLiteral else (C j).toCSPLiteral.neg) =
      fun a => if a = target then 1 else 0 := funext hterm
  rw [hfn]
  have hnodup : ((allBoolVecs k).filter g).Nodup := (allBoolVecs_nodup k).filter g
  rw [← List.sum_toFinset _ hnodup]
  unfold CSPClause.satVal CSPClause.evalPred PosCSPClause.toCSPClause
  change ∑ a ∈ ((allBoolVecs k).filter g).toFinset, (if a = target then 1 else 0) =
    if g target then 1 else 0
  by_cases hg : g target = true
  · have hmem : target ∈ ((allBoolVecs k).filter g).toFinset := by
      simp [List.mem_filter, mem_allBoolVecs k target, hg]
    rw [ite_true hg, Finset.sum_eq_single target]
    · simp
    · intro a _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot hmem)
  · rw [ite_false hg]
    apply Finset.sum_eq_zero
    intro a ha
    have hga : g a = true := (List.mem_filter.mp (List.mem_toFinset.mp ha)).2
    have hne : a ≠ target := fun he => hg (he ▸ hga)
    simp [hne]

/-- Expand a list of positive `g`-clauses into an `AND_k`-clause list of length
`|(allBoolVecs k).filter g| * |Ψ|`. -/
def dnfExpandPosStream {n k : ℕ} (g : (Fin k → Bool) → Bool)
    (Ψ : List (PosCSPClause n k)) : List (CSPClause n k) :=
  Ψ.flatMap (dnfExpandPosClause g)

/-- Disjoint-DNF stream expansion preserves `MaxPosCSPVal g Ψ = MaxANDVal n k (dnfExpandPosStream g Ψ)`. -/
theorem dnfExpandPosStream_MaxANDVal_eq {n k : ℕ} (g : (Fin k → Bool) → Bool)
    (Ψ : List (PosCSPClause n k)) :
    MaxANDVal n k (dnfExpandPosStream g Ψ) = MaxPosCSPVal g Ψ := by
  have hpt : ∀ x : Fin n → Bool,
      cspAssignVal (andPred k) (dnfExpandPosStream g Ψ) x = posCspAssignVal g Ψ x := by
    intro x
    induction Ψ with
    | nil => rfl
    | cons C Ψ ih =>
        simp only [dnfExpandPosStream, List.flatMap_cons, cspAssignVal_append,
          posCspAssignVal, List.map_cons, cspAssignVal_cons] at ih ⊢
        rw [dnfExpandPosClause_assignVal, ih]
  unfold MaxANDVal MaxPosCSPVal MaxCSPVal
  congr 1
  funext x
  exact hpt x

/-- `dnfExpandPosStream` scales stream length deterministically by `((allBoolVecs k).filter g).length`. -/
theorem dnfExpandPosStream_length {n k : ℕ} (g : (Fin k → Bool) → Bool)
    (Ψ : List (PosCSPClause n k)) :
    (dnfExpandPosStream g Ψ).length = Ψ.length * ((allBoolVecs k).filter g).length := by
  induction Ψ with
  | nil => simp [dnfExpandPosStream]
  | cons C Ψ ih =>
      simp only [dnfExpandPosStream, List.flatMap_cons, List.length_append, List.length_cons,
        dnfExpandPosClause, List.length_map] at ih ⊢
      rw [ih]
      ring

/-- **Repaired `Lemma 8` (`kpsy23_lemma8_maxand_bpp_lb`, All `k ≥ 1`, `[KPSY23-E1]`):**
For every `k ≥ 1`, `r ≥ 1`, and `n` satisfying `3 * (192 * r - 1) ≤ C(n, k)`, there exist an equal
half-size `mHalf` and threshold `v` such that solving `Max-AND_n^k` within `BPP` communication cost
`c` implies `r ≤ 120 * c + 6`. -/
theorem kpsy23_lemma8_maxand_bpp_lb {k n r c : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hu : 3 * (192 * r - 1) ≤ Nat.choose n k) :
    ∃ mHalf v : ℕ,
      HasBPPCost (maxANDCommFn n k mHalf mHalf v) c →
        r ≤ 120 * c + 6 := by
  by_cases hk1 : k = 1
  · subst hk1
    rw [Nat.choose_one_right] at hu
    refine ⟨192 * r - 1, 2 * (192 * r - 1), ?_⟩
    exact kpsy23_lemma8_k1_maxand_bpp_lb hr hu
  · have hk2 : 2 ≤ k := by omega
    let u' := 192 * r - 1
    let mPos := lemma9HalfLen n k u'
    let D := ((allBoolVecs k).filter (gPred k)).length
    let C := 4 * (Nat.choose n k - u') + k
    refine ⟨mPos * D, C, fun hAND => ?_⟩
    apply kpsy23_lemma9_repaired_maxposcsp_bpp_lb hk2 hr hu
    apply hasBPPCost_of_pullback
      (fun ΨA : SizedPosCSPList n k mPos =>
        ⟨dnfExpandPosStream (gPred k) ΨA.1, by
          rw [dnfExpandPosStream_length, ΨA.2]⟩)
      (fun ΨB : SizedPosCSPList n k mPos =>
        ⟨dnfExpandPosStream (gPred k) ΨB.1, by
          rw [dnfExpandPosStream_length, ΨB.2]⟩)
      ?_ hAND
    intro ΨA ΨB
    unfold maxPosCSPCommFn maxANDCommFn MaxPosCSPDecide MaxANDDecide
    dsimp only
    have happ : dnfExpandPosStream (gPred k) ΨA.1 ++ dnfExpandPosStream (gPred k) ΨB.1 =
        dnfExpandPosStream (gPred k) (ΨA.1 ++ ΨB.1) := by
      simp [dnfExpandPosStream, List.flatMap_append]
    rw [happ, dnfExpandPosStream_MaxANDVal_eq]

/-- **`Theorem 7` (`kpsy23_theorem7_maxcsp_bpp_lb` — `CC(Max-CSP_n^f) = Ω(C(n, deg(f)))`):**
For every Boolean predicate `f : {0, 1}^k → {0, 1}` with `1 ≤ predicateDegree f`, every `r ≥ 1`,
and every `n` satisfying `3 * (192 * r - 1) ≤ C(n, predicateDegree f)`, there exist an equal
half-size `mHalf` and threshold `u` such that solving `Max-CSP_n^f` within `BPP` communication cost
`c` implies `r ≤ 120 * c + 6`. -/
theorem kpsy23_theorem7_maxcsp_bpp_lb {k n r c : ℕ} (f : (Fin k → Bool) → Bool)
    (hdeg : 1 ≤ predicateDegree f) (hr : 1 ≤ r)
    (hu : 3 * (192 * r - 1) ≤ Nat.choose n (predicateDegree f)) :
    ∃ mHalf : ℕ,
      (∀ u : ℕ, HasBPPCost (maxCSPCommFn f n mHalf mHalf u) c) →
        r ≤ 120 * c + 6 := by
  obtain ⟨L, hCor5⟩ := kpsy23_corollary5_maxand_to_maxcsp_bpp f
  obtain ⟨mAnd, v, hLem8⟩ := kpsy23_lemma8_maxand_bpp_lb hdeg hr hu
  refine ⟨mAnd * L, fun hCSP => ?_⟩
  exact hLem8 (hCor5 n mAnd mAnd v c hCSP)

/-- Combinatorial block-selection lower bound `(n / d) ^ d ≤ C(n, d)` valid for all `n, d : ℕ`. -/
theorem div_pow_le_choose (n d : ℕ) : (n / d) ^ d ≤ Nat.choose n d := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  · by_cases hq0 : n / d = 0
    · rw [hq0, zero_pow hd0]; exact Nat.zero_le _
    · let q := n / d
      have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
      have hdq : d * q ≤ n := by
        rw [Nat.mul_comm]
        exact Nat.div_mul_le_self n d
      let embElem (a : Fin d → Fin q) (j : Fin d) : Fin n :=
        ⟨j.1 * q + (a j).1, by
          have hj : j.1 + 1 ≤ d := j.2
          have ha : (a j).1 < q := (a j).2
          have h1 : j.1 * q + (a j).1 < (j.1 + 1) * q := by
            calc j.1 * q + (a j).1 < j.1 * q + q := Nat.add_lt_add_left ha _
              _ = (j.1 + 1) * q := by ring
          exact lt_of_lt_of_le h1 (le_trans (Nat.mul_le_mul_right q hj) hdq)⟩
      have hemb_inj : ∀ a : Fin d → Fin q, Function.Injective (embElem a) := by
        intro a j₁ j₂ heq
        have hval := Fin.mk.injEq .. ▸ heq
        have hd1 : (j₁.1 * q + (a j₁).1) / q = j₁.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq_pos, Nat.div_eq_of_lt (a j₁).2, zero_add]
        have hd2 : (j₂.1 * q + (a j₂).1) / q = j₂.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq_pos, Nat.div_eq_of_lt (a j₂).2, zero_add]
        apply Fin.ext
        rw [← hd1, ← hd2, hval]
      let toSub (a : Fin d → Fin q) : KSubsets n d :=
        ⟨(Finset.univ : Finset (Fin d)).image (embElem a), by
          rw [Finset.card_image_of_injective _ (hemb_inj a), Finset.card_univ, Fintype.card_fin]⟩
      have htoSub_inj : Function.Injective toSub := by
        intro a₁ a₂ heq
        have hset : (Finset.univ : Finset (Fin d)).image (embElem a₁) =
            (Finset.univ : Finset (Fin d)).image (embElem a₂) := Subtype.mk.injEq .. ▸ heq
        funext j
        have hmem : embElem a₁ j ∈ (Finset.univ : Finset (Fin d)).image (embElem a₂) := by
          rw [← hset]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
        obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hmem
        have hv := Fin.mk.injEq .. ▸ hj'
        have hd1 : (j'.1 * q + (a₂ j').1) / q = j'.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq_pos, Nat.div_eq_of_lt (a₂ j').2, zero_add]
        have hd2 : (j.1 * q + (a₁ j).1) / q = j.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq_pos, Nat.div_eq_of_lt (a₁ j).2, zero_add]
        have hjeq : j' = j := Fin.ext (by rw [← hd1, ← hd2, hv])
        subst hjeq
        apply Fin.ext
        omega
      have hcard := Fintype.card_le_of_injective toSub htoSub_inj
      simpa [card_kSubsets, Fintype.card_fun, Fintype.card_fin, q] using hcard

/-- **`Theorem 7` Explicit Polynomial Form (`kpsy23_theorem7_maxcsp_pow_bpp_lb`,
`CC(Max-CSP_n^f) = Ω((n / deg(f))^{deg(f)})`):**
For every Boolean predicate `f : {0, 1}^k → {0, 1}` with `d = predicateDegree f ≥ 1` and `n`
satisfying `576 ≤ (n / d) ^ d`, there exists an equal half-size `mHalf` such that solving
`Max-CSP_n^f` within `BPP` communication cost `c` implies `(n / d) ^ d < 576 * (120 * c + 7)`. -/
theorem kpsy23_theorem7_maxcsp_pow_bpp_lb {k n c : ℕ} (f : (Fin k → Bool) → Bool)
    (hdeg : 1 ≤ predicateDegree f)
    (hn : 576 ≤ (n / predicateDegree f) ^ predicateDegree f) :
    ∃ mHalf : ℕ,
      (∀ u : ℕ, HasBPPCost (maxCSPCommFn f n mHalf mHalf u) c) →
        (n / predicateDegree f) ^ predicateDegree f < 576 * (120 * c + 7) := by
  let d := predicateDegree f
  let P := (n / d) ^ d
  let r := P / 576
  have hr : 1 ≤ r := Nat.div_pos hn (by decide)
  have h3u : 3 * (192 * r - 1) ≤ Nat.choose n d := by
    have h1 : 576 * r ≤ P := Nat.mul_div_le P 576
    have h2 : P ≤ Nat.choose n d := div_pow_le_choose n d
    omega
  obtain ⟨mHalf, hthm7⟩ := kpsy23_theorem7_maxcsp_bpp_lb f hdeg hr h3u
  refine ⟨mHalf, fun hCSP => ?_⟩
  have hrc := hthm7 hCSP
  have hdiv : P < 576 * (r + 1) := by
    dsimp [r]
    have hmod := Nat.mod_lt P (by decide : 0 < 576)
    have hdm := Nat.div_add_mod P 576
    omega
  dsimp [P, d] at hdiv ⊢
  omega

end PNP.KPSY23DisjToMaxCSPLowerBoundCore

