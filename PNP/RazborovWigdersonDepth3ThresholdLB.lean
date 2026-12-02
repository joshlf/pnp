/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NOFThresholdSimulationCore

/-!
# The Razborov–Wigderson Lower Bound for Depth-3 Threshold Circuits with Unbounded Bottom Fan-In

Razborov and Wigderson (1993) removed the bottom fan-in restriction from the Håstad–Goldmann
lower bound: they exhibited an explicit function in `ACC⁰` that requires size `n^{Ω(log n)}` for
depth-3 `MAJ ∘ SYM ∘ AND` circuits, i.e. majority on top, arbitrary symmetric gates in the
middle, and `AND` gates of **unbounded** fan-in at the bottom. The idea is a restriction
argument: a suitable random restriction turns the hard function into `GIP` while making every
bottom `AND` gate depend on at most `k - 1` of the `k` parties, after which the small-fan-in
bound applies.

This module carries out that strategy for the block-composed function
`rwFn k M w (x) = GIP_{M,k}(⨁_{l < w} x_{j,i,l})` of `Depth3ThresholdCircuitCore`.

1. **Block restrictions (`Section 1`):** a restriction chooses, for every block `(j, i)`, one
   surviving position `σ` and values `β` for the block. Substituting party `j`'s bit `y_j(i)`
   (corrected by the parity of the fixed values) at the survivor makes the block's XOR equal
   `y_j(i)`, so `rwFn ∘ restrictEmbed r = GIP_{M,k}` (`rwFn_restrictEmbed`).
2. **Bad blocks and blindness (`Section 2`):** a block `(j, i)` is *bad* for a bottom gate `A`
   when `A` reads the survivor and every literal of `A` on the other positions of the block is
   satisfied. If, for some party `j`, no block of party `j` is bad, then the restricted gate is
   blind to party `j` (`blindTo_of_not_gateBad`).
3. **Counting (`Section 3`):** for a fixed gate, at most a `1/w` fraction of block choices are
   bad (`card_blockBad_le`, using that a block with `t` literals has a bad choice for at most
   `t · 2^{w - t + 1} ≤ 2^w` of the `w · 2^w` choices). Independence across blocks and parties
   bounds the bad restrictions of a gate by a `(M / w)^k` fraction (`card_gateBad_mul_le`), so if
   the number of bottom gates times `M^k` is below `w^k`, some restriction is good for every gate
   simultaneously (`exists_good_restriction`).
4. **Main theorems (`Section 4`):** every depth-3 circuit computing `rwFn (m+1) M w` satisfies
   `w^{m+1} ≤ S · M^{m+1}` or the `GIP` bound `2^{⌊M / 2^m⌋} ≤ (W · 2^{(m+1)(log₂ S + 1)})^{2^m}`
   (`rw_depth3_lb`). With `M = 2^{4m}` and `w = 2^{8m}` this yields size at least
   `2^{4m(m+1)}` (`rw_quasipoly_lb`), which is `2^{(log₂ N)² / 43} = N^{Ω(log N)}` in the number
   `N` of input variables (`rw_quasipoly_lb_log`), for every `m ≥ 5`.

The hard function here composes `GIP` with inner `XOR` blocks; the inner `XOR` makes the
restriction analysis symmetric in positive and negated literals.

## References

- Alexander A. Razborov and Avi Wigderson, *`n^{Ω(log n)}` lower bounds on the size of depth-3
  threshold circuits with AND gates at the bottom*, Inform. Process. Lett. 45(6):303–307, 1993.
- Johan Håstad and Mikael Goldmann, *On the power of small-depth threshold circuits*,
  Comput. Complexity 1(2):113–129, 1991.
- László Babai, Noam Nisan, and Márió Szegedy, *Multiparty protocols, pseudorandom generators
  for logspace, and time-space trade-offs*, J. Comput. System Sci. 45(2):204–232, 1992.
-/

namespace PNP.RazborovWigdersonDepth3ThresholdLB

open scoped BigOperators
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.Depth3ThresholdCircuitCore
open PNP.NOFThresholdSimulationCore

/-! ## Section 1: Block Restrictions -/

/-- The choice made for one block: a surviving position and values for the whole block (the
value at the survivor is ignored). -/
abbrev BlockChoice (w : Nat) := Fin w × (Fin w → Bool)

/-- A restriction chooses a `BlockChoice` for every block `(j, i)`. -/
abbrev Restriction (k M w : Nat) := Fin k → Fin M → BlockChoice w

/-- Parity of the fixed values of a block, excluding the survivor. -/
def blockCorr {w : Nat} (p : BlockChoice w) : Bool :=
  xorFinset (Finset.univ.erase p.1) p.2

/-- Embed a `k`-party input `y` through the restriction `r`: at the survivor of block `(j, i)`
place `y_j(i)` XOR the parity of the fixed values; elsewhere place the fixed values. -/
def restrictEmbed {k M w : Nat} (r : Restriction k M w) (y : Fin k → Fin M → Bool) :
    Fin k × Fin M × Fin w → Bool :=
  fun v => if v.2.2 = (r v.1 v.2.1).1 then xor (y v.1 v.2.1) (blockCorr (r v.1 v.2.1))
    else (r v.1 v.2.1).2 v.2.2

/-- Away from the survivor, `restrictEmbed` returns the fixed value. -/
theorem restrictEmbed_of_ne {k M w : Nat} (r : Restriction k M w) (y : Fin k → Fin M → Bool)
    (v : Fin k × Fin M × Fin w) (h : v.2.2 ≠ (r v.1 v.2.1).1) :
    restrictEmbed r y v = (r v.1 v.2.1).2 v.2.2 := by
  simp [restrictEmbed, h]

/-- The sign encoding is injective. -/
theorem sgn_injective {a b : Bool} (h : sgn a = sgn b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The XOR of each restricted block equals the corresponding bit of `y`. -/
theorem xor_block_restrictEmbed {k M w : Nat} (r : Restriction k M w) (y : Fin k → Fin M → Bool)
    (j : Fin k) (i : Fin M) :
    xorFinset (Finset.univ : Finset (Fin w)) (fun l => restrictEmbed r y (j, i, l)) = y j i := by
  apply sgn_injective
  rw [sgn_xorFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (r j i).1)]
  have h1 : restrictEmbed r y (j, i, (r j i).1) = xor (y j i) (blockCorr (r j i)) := by
    simp [restrictEmbed]
  have h2 : ∏ l ∈ Finset.univ.erase (r j i).1, sgn (restrictEmbed r y (j, i, l)) =
      ∏ l ∈ Finset.univ.erase (r j i).1, sgn ((r j i).2 l) :=
    Finset.prod_congr rfl fun l hl => by
      rw [restrictEmbed_of_ne r y (j, i, l) (Finset.ne_of_mem_erase hl)]
  rw [h1, h2, sgn_xor, blockCorr, sgn_xorFinset]
  rcases prod_sgn_eq_one_or_neg_one (Finset.univ.erase (r j i).1) (r j i).2 with h | h <;>
    rw [h] <;> ring

/-- Restricting `rwFn` by any restriction yields `GIP_{M,k}` on the surviving bits. -/
theorem rwFn_restrictEmbed {k M w : Nat} (r : Restriction k M w) (y : Fin k → Fin M → Bool) :
    rwFn k M w (restrictEmbed r y) = gip k M y := by
  unfold rwFn
  congr 1
  funext j i
  exact xor_block_restrictEmbed r y j i

/-! ## Section 2: Bad Blocks and Blindness of Restricted Gates -/

/-- Block `(j, i)` with choice `p` is bad for the bottom gate `A` if `A` reads the survivor of
the block and every literal of `A` on another position of the block is satisfied by the fixed
values. -/
def blockBad {k M w : Nat} (A : AndGate (Fin k × Fin M × Fin w)) (j : Fin k) (i : Fin M)
    (p : BlockChoice w) : Prop :=
  (∃ l ∈ A, l.var = (j, i, p.1)) ∧
    ∀ l ∈ A, l.var.1 = j → l.var.2.1 = i → l.var.2.2 ≠ p.1 → p.2 l.var.2.2 = l.pol

/-- `blockBad` is decidable. -/
instance blockBad.decidable {k M w : Nat} (A : AndGate (Fin k × Fin M × Fin w)) (j : Fin k)
    (i : Fin M) (p : BlockChoice w) : Decidable (blockBad A j i p) := by
  unfold blockBad
  infer_instance

/-- A restriction is bad for `A` if every party has a bad block. -/
def gateBad {k M w : Nat} (A : AndGate (Fin k × Fin M × Fin w)) (r : Restriction k M w) : Prop :=
  ∀ j, ∃ i, blockBad A j i (r j i)

/-- Membership of a restriction in the bad set of a gate is decidable. -/
instance gateBad.decidable {k M w : Nat} (A : AndGate (Fin k × Fin M × Fin w))
    (r : Restriction k M w) : Decidable (gateBad A r) := by
  unfold gateBad
  infer_instance

/-- If the restriction is not bad for `A`, the restricted gate `y ↦ A(restrictEmbed r y)` is blind
to some party: either some fixed literal is falsified (the gate is constantly false), or the gate
reads no survivor of that party. -/
theorem blindTo_of_not_gateBad {k M w : Nat} (A : AndGate (Fin k × Fin M × Fin w))
    (r : Restriction k M w) (hr : ¬ gateBad A r) :
    ∃ j0, BlindTo (X := fun _ => Fin M → Bool) j0 (fun y => A.eval (restrictEmbed r y)) := by
  unfold gateBad at hr
  push Not at hr
  obtain ⟨j0, hj0⟩ := hr
  refine ⟨j0, ?_⟩
  by_cases hdead : ∃ l ∈ A, l.var.1 = j0 ∧ l.var.2.2 ≠ (r l.var.1 l.var.2.1).1 ∧
      (r l.var.1 l.var.2.1).2 l.var.2.2 ≠ l.pol
  · obtain ⟨l, hl, _, hne, hval⟩ := hdead
    have hfalse : ∀ y, A.eval (restrictEmbed r y) = false := by
      intro y
      cases hA : A.eval (restrictEmbed r y) with
      | false => rfl
      | true =>
          rw [AndGate.eval_eq_true_iff] at hA
          have := hA l hl
          rw [restrictEmbed_of_ne r y l.var hne] at this
          exact absurd this hval
    intro y y' _
    show A.eval (restrictEmbed r y) = A.eval (restrictEmbed r y')
    rw [hfalse y, hfalse y']
  · push Not at hdead
    have hsurv : ∀ l ∈ A, l.var.1 = j0 → l.var.2.2 ≠ (r l.var.1 l.var.2.1).1 := by
      intro l hl h1 heq
      apply hj0 l.var.2.1
      refine ⟨⟨l, hl, ?_⟩, ?_⟩
      · rw [h1] at heq
        exact Prod.ext h1 (Prod.ext rfl heq)
      · intro l' hl' h1' h2' h3'
        have h3'' : l'.var.2.2 ≠ (r l'.var.1 l'.var.2.1).1 := by rw [h1', h2']; exact h3'
        have := hdead l' hl' h1' h3''
        rw [h1', h2'] at this
        exact this
    intro y y' hyy
    apply AndGate.eval_congr
    intro l hl
    by_cases h1 : l.var.1 = j0
    · rw [restrictEmbed_of_ne r y l.var (hsurv l hl h1),
        restrictEmbed_of_ne r y' l.var (hsurv l hl h1)]
    · simp [restrictEmbed, hyy l.var.1 h1]

/-! ## Section 3: Counting Bad Restrictions -/

/-- Counting assignments with constrained coordinates: if on each coordinate of `U` at most one
value is allowed, at most `2^{w - |U|}` functions `Fin w → Bool` satisfy all constraints. -/
theorem card_filter_constrained_le {w : Nat} (U : Finset (Fin w)) (P : Fin w → Bool → Prop)
    [∀ l, DecidablePred (P l)] (hU : ∀ l ∈ U, ∀ b b', P l b → P l b' → b = b') :
    (Finset.univ.filter fun β : Fin w → Bool => ∀ l, P l (β l)).card ≤ 2 ^ (w - U.card) := by
  classical
  have hsub : (Finset.univ.filter fun β : Fin w → Bool => ∀ l, P l (β l)) ⊆
      Fintype.piFinset fun l => Finset.univ.filter (P l) := by
    intro β hβ
    rw [Finset.mem_filter] at hβ
    rw [Fintype.mem_piFinset]
    intro l
    simpa using hβ.2 l
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  have hle : ∀ l ∈ (Finset.univ : Finset (Fin w)),
      (Finset.univ.filter (P l)).card ≤ if l ∈ U then 1 else 2 := by
    intro l _
    split_ifs with hl
    · exact Finset.card_le_one.mpr fun a ha b hb =>
        hU l hl a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    · exact (Finset.card_filter_le _ _).trans (by simp)
  refine (Finset.prod_le_prod hle).trans ?_
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hU' : Finset.univ.filter (fun l => l ∈ U) = U := by
    ext l
    simp
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin w))) (fun l => l ∈ U)
  rw [hU', Finset.card_univ, Fintype.card_fin] at hsplit
  apply Nat.pow_le_pow_right (by decide)
  omega

/-- Elementary inequality: `t ≤ 2^{t-1}` for every `t`. -/
theorem le_two_pow_pred (t : Nat) : t ≤ 2 ^ (t - 1) := by
  rcases t with _ | t
  · simp
  · have := Nat.lt_two_pow_self (n := t)
    simp
    omega

/-- **One block (`card_blockBad_le`):** for every bottom gate, at most `2^w` of the `w · 2^w`
choices for a block are bad. -/
theorem card_blockBad_le {k M w : Nat} (A : AndGate (Fin k × Fin M × Fin w)) (j : Fin k)
    (i : Fin M) : (Finset.univ.filter fun p : BlockChoice w => blockBad A j i p).card ≤ 2 ^ w := by
  classical
  set V : Finset (Fin w) := Finset.univ.filter fun idx => ∃ l ∈ A, l.var = (j, i, idx) with hV
  have hVw : V.card ≤ w := (Finset.card_le_univ V).trans (by simp)
  -- Bad choices with survivor `σ`.
  have hfib : ∀ σ : Fin w,
      (Finset.univ.filter fun β : Fin w → Bool => blockBad A j i (σ, β)).card ≤
        if σ ∈ V then 2 ^ (w - (V.card - 1)) else 0 := by
    intro σ
    split_ifs with hσ
    · let P : Fin w → Bool → Prop := fun l b =>
        ∀ q ∈ A, q.var = (j, i, l) → l ≠ σ → b = q.pol
      have hsub : (Finset.univ.filter fun β : Fin w → Bool => blockBad A j i (σ, β)) ⊆
          Finset.univ.filter fun β : Fin w → Bool => ∀ l, P l (β l) := by
        intro β hβ
        rw [Finset.mem_filter] at hβ ⊢
        refine ⟨Finset.mem_univ _, fun l q hq hvar hne => ?_⟩
        have := hβ.2.2 q hq (by rw [hvar]) (by rw [hvar]) (by rw [hvar]; exact hne)
        rw [hvar] at this
        exact this
      refine (Finset.card_le_card hsub).trans ?_
      have hU : ∀ l ∈ V.erase σ, ∀ b b', P l b → P l b' → b = b' := by
        intro l hl b b' hb hb'
        have hl' := Finset.mem_erase.mp hl
        obtain ⟨q, hq, hvar⟩ := (Finset.mem_filter.mp hl'.2).2
        rw [hb q hq hvar hl'.1, hb' q hq hvar hl'.1]
      have h := card_filter_constrained_le (V.erase σ) P hU
      rw [Finset.card_erase_of_mem hσ] at h
      exact h
    · apply Nat.le_zero.mpr
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_false_of_mem
      intro β _ hβ
      apply hσ
      obtain ⟨l, hl, hvar⟩ := hβ.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl, hvar⟩
  have hcard : (Finset.univ.filter fun p : BlockChoice w => blockBad A j i p).card =
      ∑ σ : Fin w, (Finset.univ.filter fun β : Fin w → Bool => blockBad A j i (σ, β)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.card_filter]
  rw [hcard]
  refine (Finset.sum_le_sum fun σ _ => hfib σ).trans ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  calc V.card * 2 ^ (w - (V.card - 1)) ≤ 2 ^ (V.card - 1) * 2 ^ (w - (V.card - 1)) :=
        Nat.mul_le_mul_right _ (le_two_pow_pred _)
    _ = 2 ^ w := by
        rw [← Nat.pow_add]
        congr 1
        omega

/-- Restrictions of one row of blocks satisfying a condition on a single block: at most
`(#good choices) · |Y|^{M-1}` of them. -/
theorem card_filter_coord_le {M : Nat} {Y : Type} [Fintype Y] [DecidableEq Y] (i : Fin M)
    (P : Y → Prop) [DecidablePred P] :
    (Finset.univ.filter fun u : Fin M → Y => P (u i)).card ≤
      (Finset.univ.filter P).card * Fintype.card Y ^ (M - 1) := by
  classical
  let t : Fin M → Finset Y := fun i' => if i' = i then Finset.univ.filter P else Finset.univ
  have hsub : (Finset.univ.filter fun u : Fin M → Y => P (u i)) ⊆ Fintype.piFinset t := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Fintype.mem_piFinset]
    intro i'
    by_cases h : i' = i
    · subst h
      simp [t, hu.2]
    · simp [t, h]
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∏ i' ∈ Finset.univ.erase i, (t i').card = Fintype.card Y ^ (M - 1) := by
    have ht : ∀ i' ∈ Finset.univ.erase i, (t i').card = Fintype.card Y := by
      intro i' hi'
      simp [t, Finset.ne_of_mem_erase hi']
    rw [Finset.prod_congr rfl ht, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp only [Finset.card_univ, Fintype.card_fin]
  rw [hrest]
  simp [t]

/-- **One party (`card_partyBad_le`):** the number of row choices `u : Fin M → BlockChoice w`
with some bad block is at most `M · 2^w · (w 2^w)^{M-1}`. -/
theorem card_partyBad_le {k M w : Nat} (A : AndGate (Fin k × Fin M × Fin w)) (j : Fin k) :
    (Finset.univ.filter fun u : Fin M → BlockChoice w => ∃ i, blockBad A j i (u i)).card ≤
      M * (2 ^ w * (w * 2 ^ w) ^ (M - 1)) := by
  classical
  have hsub : (Finset.univ.filter fun u : Fin M → BlockChoice w => ∃ i, blockBad A j i (u i)) ⊆
      Finset.univ.biUnion fun i =>
        Finset.univ.filter fun u : Fin M → BlockChoice w => blockBad A j i (u i) := by
    intro u hu
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hY : Fintype.card (BlockChoice w) = w * 2 ^ w := by
    simp [Fintype.card_prod]
  calc ∑ i, (Finset.univ.filter fun u : Fin M → BlockChoice w => blockBad A j i (u i)).card
      ≤ ∑ _i : Fin M, 2 ^ w * (w * 2 ^ w) ^ (M - 1) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (card_filter_coord_le i (fun p => blockBad A j i p)).trans ?_
        rw [hY]
        exact Nat.mul_le_mul_right _ (card_blockBad_le A j i)
    _ = M * (2 ^ w * (w * 2 ^ w) ^ (M - 1)) := by simp

/-- **One gate (`card_gateBad_le`):** the number of restrictions bad for a fixed bottom gate is at
most `(M · 2^w · (w 2^w)^{M-1})^k`. -/
theorem card_gateBad_le {k M w : Nat} (A : AndGate (Fin k × Fin M × Fin w)) :
    (Finset.univ.filter fun r : Restriction k M w => gateBad A r).card ≤
      (M * (2 ^ w * (w * 2 ^ w) ^ (M - 1))) ^ k := by
  classical
  have heq : (Finset.univ.filter fun r : Restriction k M w => gateBad A r) =
      Fintype.piFinset fun j =>
        Finset.univ.filter fun u : Fin M → BlockChoice w => ∃ i, blockBad A j i (u i) := by
    ext r
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and, Finset.mem_filter]
    exact Iff.rfl
  rw [heq, Fintype.card_piFinset]
  calc ∏ j, (Finset.univ.filter fun u : Fin M → BlockChoice w => ∃ i, blockBad A j i (u i)).card
      ≤ ∏ _j : Fin k, M * (2 ^ w * (w * 2 ^ w) ^ (M - 1)) :=
        Finset.prod_le_prod fun j _ => card_partyBad_le A j
    _ = (M * (2 ^ w * (w * 2 ^ w) ^ (M - 1))) ^ k := by simp

/-- The number of restrictions is `((w 2^w)^M)^k`. -/
theorem card_restriction (k M w : Nat) :
    Fintype.card (Restriction k M w) = ((w * 2 ^ w) ^ M) ^ k := by
  simp [Restriction, Fintype.card_prod]

/-- **Bad fraction (`card_gateBad_mul_le`):** for `M ≥ 1`, the restrictions bad for a fixed gate
form at most an `(M / w)^k` fraction: `#bad · w^k ≤ M^k · #restrictions`. -/
theorem card_gateBad_mul_le {k M w : Nat} (hM : 1 ≤ M) (A : AndGate (Fin k × Fin M × Fin w)) :
    (Finset.univ.filter fun r : Restriction k M w => gateBad A r).card * w ^ k ≤
      M ^ k * Fintype.card (Restriction k M w) := by
  have h := Nat.mul_le_mul_right (w ^ k) (card_gateBad_le (k := k) (M := M) (w := w) A)
  refine h.trans (le_of_eq ?_)
  rw [card_restriction, ← Nat.mul_pow, ← Nat.mul_pow]
  congr 1
  have hY : (w * 2 ^ w) ^ M = w * 2 ^ w * (w * 2 ^ w) ^ (M - 1) := by
    rw [← Nat.pow_succ']
    congr 1
    omega
  rw [hY]
  ring

/-- **Good restriction (`exists_good_restriction`):** for any family of `G` bottom gates with
`G · M^k < w^k` (and `M, w ≥ 1`), some restriction is good for every gate simultaneously. -/
theorem exists_good_restriction {k M w : Nat} (hM : 1 ≤ M) (hw : 1 ≤ w) {ι : Type} [Fintype ι]
    (A : ι → AndGate (Fin k × Fin M × Fin w)) (hG : Fintype.card ι * M ^ k < w ^ k) :
    ∃ r : Restriction k M w, ∀ g, ¬ gateBad (A g) r := by
  classical
  by_contra hcon
  push Not at hcon
  have hcover : (Finset.univ : Finset (Restriction k M w)) ⊆
      Finset.univ.biUnion fun g => Finset.univ.filter fun r => gateBad (A g) r := by
    intro r _
    obtain ⟨g, hg⟩ := hcon r
    exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩
  have hle := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  rw [Finset.card_univ] at hle
  have hpos : 0 < Fintype.card (Restriction k M w) :=
    Fintype.card_pos_iff.mpr ⟨fun _ _ => (⟨0, hw⟩, fun _ => false)⟩
  have hmul : Fintype.card (Restriction k M w) * w ^ k ≤
      Fintype.card (Restriction k M w) * (Fintype.card ι * M ^ k) := by
    calc Fintype.card (Restriction k M w) * w ^ k
        ≤ (∑ g, (Finset.univ.filter fun r => gateBad (A g) r).card) * w ^ k :=
          Nat.mul_le_mul_right _ hle
      _ = ∑ g, (Finset.univ.filter fun r => gateBad (A g) r).card * w ^ k := by
          rw [Finset.sum_mul]
      _ ≤ ∑ _g : ι, M ^ k * Fintype.card (Restriction k M w) :=
          Finset.sum_le_sum fun g _ => card_gateBad_mul_le hM (A g)
      _ = Fintype.card (Restriction k M w) * (Fintype.card ι * M ^ k) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          ring
  have := Nat.le_of_mul_le_mul_left hmul hpos
  omega

/-! ## Section 4: The Main Lower Bounds -/

/-- **Razborov–Wigderson restriction theorem (`rw_depth3_lb`):** let `C` be a depth-3 circuit of
size `S` and top weight `W`, with symmetric middle gates and `AND` gates of **arbitrary** fan-in
at the bottom, computing `rwFn (m+1) M w` with `m, M, w ≥ 1`. Then either the restriction
argument fails, `w^{m+1} ≤ S · M^{m+1}`, or `2^{⌊M / 2^m⌋} ≤ (W · 2^{(m+1)(log₂ S + 1)})^{2^m}`. -/
theorem rw_depth3_lb {m M w : Nat} (hm : 1 ≤ m) (hM : 1 ≤ M) (hw : 1 ≤ w)
    (C : Depth3Circuit (Fin (m + 1) × Fin M × Fin w)) (hC : C.Computes (rwFn (m + 1) M w)) :
    w ^ (m + 1) ≤ C.size * M ^ (m + 1) ∨
      2 ^ (M / 2 ^ m) ≤ (C.topWeight * 2 ^ ((m + 1) * (Nat.log 2 C.size + 1))) ^ (2 ^ m) := by
  by_cases hG : (∑ j, (C.mid j).fanin) * M ^ (m + 1) < w ^ (m + 1)
  · right
    have hcardι : Fintype.card (Σ j : Fin C.s, Fin (C.mid j).fanin) = ∑ j, (C.mid j).fanin := by
      simp [Fintype.card_sigma]
    obtain ⟨r, hr⟩ := exists_good_restriction hM hw
      (fun g : Σ j : Fin C.s, Fin (C.mid j).fanin => (C.mid g.1).ands g.2)
      (by rw [hcardι]; exact hG)
    have hS : C.size < 2 ^ (Nat.log 2 C.size + 1) := Nat.lt_pow_succ_log_self (by decide) _
    refine thr_sym_blind_gip_lb hm (fun j => (C.mid j).fanin)
      (fun j a y => ((C.mid j).ands a).eval (restrictEmbed r y)) ?_ (fun j => (C.mid j).φ)
      C.wt C.θ (fun j => lt_of_le_of_lt (C.fanin_le_size j) hS) ?_
    · intro j a
      exact blindTo_of_not_gateBad _ r (hr ⟨j, a⟩)
    · intro y
      rw [← rwFn_restrictEmbed r y, ← hC (restrictEmbed r y)]
      rfl
  · left
    push Not at hG
    exact hG.trans (Nat.mul_le_mul_right _ C.sum_fanin_le_size)

/-- Elementary growth bound: `(m + 2) · 4m(m + 1) + 2 < 4^m` for every `m ≥ 5`. -/
theorem poly_lt_four_pow {m : Nat} (hm : 5 ≤ m) : (m + 2) * (4 * m * (m + 1)) + 2 < 2 ^ (2 * m) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      have h4 : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
        rw [Nat.mul_succ, Nat.pow_add]
        ring
      rw [h4]
      have hcube : (m + 1) * (m + 2) * (m + 3) ≤ (m + 1) * (m + 2) * (4 * m) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith

/-- **`n^{Ω(log n)}` lower bound (`rw_quasipoly_lb`):** for every `m ≥ 5`, with `k = m + 1`
parties, `M = 2^{4m}` and `w = 2^{8m}`, every depth-3 circuit with symmetric middle gates,
unbounded-fan-in bottom `AND` gates, and top weight at most `4 S + 1` (in particular unweighted
majority on top) that computes `rwFn (m+1) M w` has size `S ≥ 2^{4m(m+1)}`. -/
theorem rw_quasipoly_lb {m : Nat} (hm : 5 ≤ m)
    (C : Depth3Circuit (Fin (m + 1) × Fin (2 ^ (4 * m)) × Fin (2 ^ (8 * m))))
    (hW : C.topWeight ≤ 4 * C.size + 1) (hC : C.Computes (rwFn (m + 1) (2 ^ (4 * m)) (2 ^ (8 * m)))) :
    2 ^ (4 * m * (m + 1)) ≤ C.size := by
  by_contra hlt
  push Not at hlt
  rcases rw_depth3_lb (by omega) Nat.one_le_two_pow Nat.one_le_two_pow C hC with h | h
  · -- The restriction branch: `w^k ≤ S · M^k` forces `S ≥ M^k`.
    have hw : (2 ^ (8 * m)) ^ (m + 1) = 2 ^ (4 * m * (m + 1)) * 2 ^ (4 * m * (m + 1)) := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      ring
    have hMk : (2 ^ (4 * m)) ^ (m + 1) = 2 ^ (4 * m * (m + 1)) := by rw [← Nat.pow_mul]
    rw [hw, hMk] at h
    have := Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide : 0 < 2) :
      0 < 2 ^ (4 * m * (m + 1)))
    omega
  · -- The `GIP` branch contradicts the growth bound.
    set b := Nat.log 2 C.size + 1 with hbdef
    have hS : C.size < 2 ^ b := Nat.lt_pow_succ_log_self (by decide) _
    have hWb : C.topWeight ≤ 2 ^ (b + 2) := by
      rw [Nat.pow_add]
      omega
    have h3 := exponent_le_of_two_pow_le hWb h
    have hdiv : 2 ^ (4 * m) / 2 ^ m = 2 ^ m * 2 ^ (2 * m) := by
      rw [Nat.pow_div (by omega) (by decide), ← Nat.pow_add]
      congr 1
      omega
    rw [hdiv] at h3
    have h4 : 2 ^ (2 * m) ≤ b + 2 + (m + 1) * b :=
      Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos (by decide))
    have hb : b ≤ 4 * m * (m + 1) := by
      have : Nat.log 2 C.size < 4 * m * (m + 1) := by
        rcases Nat.eq_zero_or_pos C.size with h0 | hpos
        · rw [h0]
          simp
          positivity
        · exact Nat.log_lt_of_lt_pow (by omega) hlt
      omega
    have h5 := poly_lt_four_pow hm
    have h6 : b + 2 + (m + 1) * b ≤ (m + 2) * (4 * m * (m + 1)) + 2 := by nlinarith
    omega

/-- With unweighted majority on top (threshold `0 ≤ θ ≤ s + 1`), the top weight is at most
`4 S + 1`, so `rw_quasipoly_lb` applies to every `MAJ ∘ SYM ∘ AND` circuit, in particular to every
`MAJ ∘ MAJ ∘ AND` circuit. -/
theorem rw_quasipoly_lb_majTop {m : Nat} (hm : 5 ≤ m)
    (C : Depth3Circuit (Fin (m + 1) × Fin (2 ^ (4 * m)) × Fin (2 ^ (8 * m))))
    (hmaj : C.IsMajTop) (hθ0 : 0 ≤ C.θ) (hθ1 : C.θ ≤ C.s + 1)
    (hC : C.Computes (rwFn (m + 1) (2 ^ (4 * m)) (2 ^ (8 * m)))) :
    2 ^ (4 * m * (m + 1)) ≤ C.size := by
  refine rw_quasipoly_lb hm C ?_ hC
  have h1 := C.topWeight_le_of_majTop hmaj hθ0 hθ1
  have h2 := C.s_le_size
  omega

/-- Number of input variables of `rwFn (m+1) (2^{4m}) (2^{8m})`. -/
def rwInputLen (m : Nat) : Nat :=
  (m + 1) * 2 ^ (4 * m) * 2 ^ (8 * m)

/-- `log₂` of the input length is at most `13 m`. -/
theorem log_rwInputLen_le {m : Nat} (hm : 1 ≤ m) : Nat.log 2 (rwInputLen m) ≤ 13 * m := by
  have hm1 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have hle : rwInputLen m ≤ 2 ^ (13 * m) := by
    unfold rwInputLen
    calc (m + 1) * 2 ^ (4 * m) * 2 ^ (8 * m) ≤ 2 ^ m * 2 ^ (4 * m) * 2 ^ (8 * m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm1)
      _ = 2 ^ (13 * m) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
          congr 1
          ring
  have hpos : rwInputLen m ≠ 0 := by
    unfold rwInputLen
    positivity
  have := Nat.log_lt_of_lt_pow hpos (lt_of_le_of_lt hle
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self (13 * m))))
  omega

/-- **Explicit `N^{Ω(log N)}` form (`rw_quasipoly_lb_log`):** in terms of the number
`N = (m + 1) · 2^{12m}` of input variables, every circuit as in `rw_quasipoly_lb` has size at
least `2^{(log₂ N)² / 43}`, which is `N^{Ω(log N)}`. -/
theorem rw_quasipoly_lb_log {m : Nat} (hm : 5 ≤ m)
    (C : Depth3Circuit (Fin (m + 1) × Fin (2 ^ (4 * m)) × Fin (2 ^ (8 * m))))
    (hW : C.topWeight ≤ 4 * C.size + 1) (hC : C.Computes (rwFn (m + 1) (2 ^ (4 * m)) (2 ^ (8 * m)))) :
    2 ^ (Nat.log 2 (rwInputLen m) ^ 2 / 43) ≤ C.size := by
  refine le_trans ?_ (rw_quasipoly_lb hm C hW hC)
  apply Nat.pow_le_pow_right (by decide)
  have hlog := log_rwInputLen_le (m := m) (by omega)
  have hsq : Nat.log 2 (rwInputLen m) ^ 2 ≤ (13 * m) ^ 2 := Nat.pow_le_pow_left hlog 2
  apply Nat.div_le_of_le_mul
  nlinarith

end PNP.RazborovWigdersonDepth3ThresholdLB
