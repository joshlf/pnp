/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RelativizedAPC1VsAPC2

/-!
# Relativized Weak-Pigeonhole Birthday Separation: `APC₁(α) ⊊ APC₂(α)`

This module completes the unconditional relativized separation `APC₁(α) ⊊ APC₂(α)`
building on `PNP.RelativizedAPC1VsAPC2`:

1. **`rtree_peel_asks`:** Exact `Nat` averaging over `Fin (2 * N + 1) → Fin N` that eliminates
   `d` rounds of `dWPHP` (`RTree.ask`) non-image queries at a multiplicative factor of `2^d`,
   reducing any winning `RelAPC1Proof` game tree to a `0`-round `q`-query decision tree.
2. **`birthday_tree_bound`:** Exact partial-injective-oracle (`ExtSet N S assign`) birthday
   bound showing any `q`-query deterministic tree finds a collision in `[0, 2N] → [0, N)` on
   at most `((q + 1)^2 / N) * N^(2N + 1)` functions.
3. **`relAPC1_unprovable_wphp` & `apc1Alpha_strictly_below_apc2Alpha`:** Combines
   `relAPC2_proves_wphp` (`APC₂(α) ⊢ WPHP(α)`) with `compileAPC1_wins` and `2^D * (q + 1)^2 < N`
   for `N = 2^m` to establish `¬ Nonempty (RelAPC1Proof (ctx := 1) [] [wphpForm] [])`, proving
   strict containment `RelAPC1Proof ⊊ RelAPC2Proof`.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RelativizedAPC1VsAPC2Separation

open PNP.PV1BoundedArithmetic
open PNP.KPTStudentTeacherAndT12PLS
open PNP.BussS12Witnessing
open PNP.BoundedArithmeticCollapseCore
open PNP.RelativizedBoundedArithmetic
open PNP.RelativizedAPC2Core
open PNP.RelativizedAPC1VsAPC2
open Classical

/-- Total padded oracle `Oracle` induced by a finite table `f : Fin (2 * N + 1) → Fin N`. -/
def toOracle (N : Nat) (f : Fin (2 * N + 1) → Fin N) : Oracle := fun x =>
  if hx : x ≤ 2 * N then (f ⟨x, Nat.lt_succ_of_le hx⟩).val else 0

private theorem toOracle_lt (N : Nat) (hN : 0 < N) (f : Fin (2 * N + 1) → Fin N) (x : Nat) :
    toOracle N f x < N := by
  simp only [toOracle]
  split_ifs with hx
  · exact (f ⟨x, Nat.lt_succ_of_le hx⟩).isLt
  · exact hN

/-- Pure oracle-independent slot `0` decoded from WPHP witness `p` at parameter `N`. -/
def wphpSlot0 (N p : Nat) : Nat :=
  evalRelTerm (fun _ => 0) (consEnv p (fun (_ : Fin 1) => N))
    (maxRowGet0 (relS0Term (.var 1)) (.var 0))

/-- Pure oracle-independent slot `1` decoded from WPHP witness `p` at parameter `N`. -/
def wphpSlot1 (N p : Nat) : Nat :=
  evalRelTerm (fun _ => 0) (consEnv p (fun (_ : Fin 1) => N))
    (maxRowGet1 (relS0Term (.var 1)) (.var 0))

private theorem evalRelTerm_liftPure_const (α β : Oracle) {k : Nat} (g : PV1Func false k)
    (xs : Fin k → Nat) :
    evalRelPV1 α (liftPureToRel g) xs = evalRelPV1 β (liftPureToRel g) xs := by
  simp only [evalRelPV1, evalRelPV1WithQueries_liftPure]

private theorem evalRelTerm_maxRowGet0_eq (α : Oracle) (N p : Nat) :
    evalRelTerm α (consEnv p (fun (_ : Fin 1) => N))
        (maxRowGet0 (.app .s0 (fun _ => .var 1)) (.var 0)) =
      wphpSlot0 N p := by
  simp only [wphpSlot0, maxRowGet0, relSeqGetTerm, relPairTerm, relS0Term,
    relZeroTerm, relOneTerm, evalRelTerm]
  rw [evalRelTerm_liftPure_const α (fun _ => 0)]
  congr 1; funext j; fin_cases j <;> simp only [relVec2, vec2, ↓reduceIte, evalRelTerm]
  · rw [evalRelTerm_liftPure_const α (fun _ => 0)]
    congr 1; funext j'; fin_cases j' <;> simp only [relVec2, vec2, ↓reduceIte, evalRelTerm]
    · rw [evalRelTerm_liftPure_const α (fun _ => 0)]
      rfl
    · rfl
  · rfl

private theorem evalRelTerm_maxRowGet1_eq (α : Oracle) (N p : Nat) :
    evalRelTerm α (consEnv p (fun (_ : Fin 1) => N))
        (maxRowGet1 (.app .s0 (fun _ => .var 1)) (.var 0)) =
      wphpSlot1 N p := by
  simp only [wphpSlot1, maxRowGet1, relSeqGetTerm, relPairTerm, relS0Term,
    relZeroTerm, relOneTerm, evalRelTerm]
  rw [evalRelTerm_liftPure_const α (fun _ => 0)]
  congr 1; funext j; fin_cases j <;> simp only [relVec2, vec2, ↓reduceIte, evalRelTerm]
  · rw [evalRelTerm_liftPure_const α (fun _ => 0)]
    congr 1; funext j'; fin_cases j' <;> simp only [relVec2, vec2, ↓reduceIte, evalRelTerm]
    · rw [evalRelTerm_liftPure_const α (fun _ => 0)]
      rfl
    · rfl
  · rfl

/-- Explicit finite-table collision predicate implied by any `wphpForm` witness under
`toOracle N f` when `0 < N`. -/
def WPHPLeafHit (N : Nat) (f : Fin (2 * N + 1) → Fin N) (w : Nat) : Prop :=
  let p := BussS12Witnessing.fstNat (BussS12Witnessing.fstNat w)
  let i := wphpSlot0 N p
  let j := wphpSlot1 N p
  ∃ (hi : i ≤ 2 * N) (hj : j ≤ 2 * N),
    i ≠ j ∧ f ⟨i, Nat.lt_succ_of_le hi⟩ = f ⟨j, Nat.lt_succ_of_le hj⟩

private theorem wphpBody_isRelSigma0b : IsRelSigma0b wphpBody = true := by
  simp [wphpBody, IsRelSigma0b]

private theorem wphpLeafHit_of_witness (N : Nat) (hN : 0 < N)
    (f : Fin (2 * N + 1) → Fin N) (w : Nat)
    (hw : RelWitnessAny (toOracle N f) (fun _ => N) [wphpForm] w) :
    WPHPLeafHit N f w := by
  have hw' : RelWitnessSat (toOracle N f) (fun (_ : Fin 1) => N) wphpForm
      (BussS12Witnessing.fstNat w) := by
    simpa only [RelWitnessAny, or_false] using hw
  simp only [RelWitnessSat, wphpForm, IsRelSigma0b, Bool.false_eq_true, ↓reduceIte,
    RelWitnessSatStrict] at hw'
  have hsat : RelSat (toOracle N f)
      (consEnv (BussS12Witnessing.fstNat (BussS12Witnessing.fstNat w)) (fun (_ : Fin 1) => N))
      wphpBody :=
    relWitnessSat_sound (toOracle N f) _ (isRelSigma1b_of_isRelSigma0b wphpBody_isRelSigma0b) hw'.2
  have hv1 : consEnv (BussS12Witnessing.fstNat (BussS12Witnessing.fstNat w))
      (fun (_ : Fin 1) => N) 1 = N := rfl
  simp only [wphpBody, relS0Term, relZeroTerm, relOracleTerm, RelSat, evalRelTerm,
    evalRelTerm_s0, evalRelTerm_zero, evalRelPV1_zero, evalRelPV1_s0,
    evalRelPV1_oracle, relVec2, vec2, Fin.val_zero, Fin.val_one, Nat.one_ne_zero,
    ↓reduceIte, evalRelPV1_proj, consEnv_zero, hv1] at hsat
  rw [evalRelTerm_maxRowGet0_eq, evalRelTerm_maxRowGet1_eq] at hsat
  rcases hsat with hN0 | hOver | hCol
  · omega
  · have hlt := toOracle_lt N hN f (wphpSlot0 N (BussS12Witnessing.fstNat (BussS12Witnessing.fstNat w)))
    simp only [Nat.min_def, Nat.le_of_lt hlt, ↓reduceIte] at hOver
    omega
  · rcases hCol with ⟨hi, hj, hne, hmin⟩
    have hlt0 := toOracle_lt N hN f (wphpSlot0 N (BussS12Witnessing.fstNat (BussS12Witnessing.fstNat w)))
    have hlt1 := toOracle_lt N hN f (wphpSlot1 N (BussS12Witnessing.fstNat (BussS12Witnessing.fstNat w)))
    simp only [Nat.min_def, Nat.le_of_lt hlt0, Nat.le_of_lt hlt1, ↓reduceIte] at hmin
    have heq : toOracle N f (wphpSlot0 N (BussS12Witnessing.fstNat (BussS12Witnessing.fstNat w))) =
        toOracle N f (wphpSlot1 N (BussS12Witnessing.fstNat (BussS12Witnessing.fstNat w))) := hmin
    simp only [toOracle, hi, hj, ↓reduceDIte] at heq
    exact ⟨hi, hj, hne, Fin.ext heq⟩

private theorem card_filter_partition_fin (N : Nat)
    (S : Finset (Fin (2 * N + 1) → Fin N)) (ix : Fin (2 * N + 1)) :
    S.card = ∑ v : Fin N, (S.filter fun f => f ix = v).card := by
  have hunion : S = (Finset.univ : Finset (Fin N)).biUnion (fun v => S.filter fun f => f ix = v) := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun hf => ⟨f ix, hf, rfl⟩, fun ⟨_, hf, _⟩ => hf⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N))
      (fun v => S.filter fun f => f ix = v) := by
    intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    rw [Finset.mem_filter] at hf₁ hf₂
    exact hne (hf₁.2.symm.trans hf₂.2)
  conv_lhs => rw [hunion]
  exact Finset.card_biUnion hdisj

/-- **Round-Peeling Averaging Lemma (`rtree_peel_asks`):**
For any `RTree Nat d q`, finite subset `S` of tables `Fin (2 * N + 1) → Fin N`, and predicate `P`,
there exists a `0`-round query tree `t₀ : RTree Nat 0 q` retaining at least `1 / 2^d` of `t`'s
winning inputs in `S`. -/
theorem rtree_peel_asks (N : Nat) (hN : 0 < N) (P : Oracle → Nat → Prop) :
    ∀ {d q : Nat} (t : RTree Nat d q) (S : Finset (Fin (2 * N + 1) → Fin N)),
      ∃ t₀ : RTree Nat 0 q,
        (S.filter fun f => t.Wins P (toOracle N f)).card ≤
          2 ^ d * (S.filter fun f => t₀.Wins P (toOracle N f)).card
  | _, _, .leaf out, _ =>
      ⟨.leaf out, by simp⟩
  | d + 1, _, .skipD next, S => by
      obtain ⟨t₀, ht₀⟩ := rtree_peel_asks N hN P next S
      refine ⟨t₀, Nat.le_trans ht₀ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))⟩
  | _, q + 1, .skipQ next, S => by
      obtain ⟨t₀, ht₀⟩ := rtree_peel_asks N hN P next S
      exact ⟨.skipQ t₀, ht₀⟩
  | d, q + 1, .query x cont, S => by
      by_cases hx : x ≤ 2 * N
      · let ix : Fin (2 * N + 1) := ⟨x, Nat.lt_succ_of_le hx⟩
        let ih := fun v : Fin N =>
          rtree_peel_asks N hN P (cont v.val) (S.filter fun f => f ix = v)
        let cont₀ : Nat → RTree Nat 0 q := fun v =>
          if hv : v < N then Classical.choose (ih ⟨v, hv⟩)
          else (RTree.leaf 0).weakenLeQ (Nat.zero_le _)
        refine ⟨.query x cont₀, ?_⟩
        have hLHS := card_filter_partition_fin N (S.filter fun f => (RTree.query x cont).Wins P (toOracle N f)) ix
        have hRHS := card_filter_partition_fin N (S.filter fun f => (RTree.query x cont₀).Wins P (toOracle N f)) ix
        rw [hLHS, hRHS, Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ => ?_
        have hSpec := Classical.choose_spec (ih v)
        have hvL : ((S.filter fun f => (RTree.query x cont).Wins P (toOracle N f)).filter
            fun f => f ix = v) =
            (S.filter fun f => f ix = v).filter fun f => (cont v.val).Wins P (toOracle N f) := by
          ext f
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
          simp only [RTree.Wins]
          constructor
          · rintro ⟨⟨hfS, hW⟩, hfx⟩
            have hor : toOracle N f x = v.val := by simp [toOracle, hx, ix, hfx]
            rw [hor] at hW; exact ⟨⟨hfS, hfx⟩, hW⟩
          · rintro ⟨⟨hfS, hfx⟩, hW⟩
            have hor : toOracle N f x = v.val := by simp [toOracle, hx, ix, hfx]
            exact ⟨⟨hfS, by rw [hor]; exact hW⟩, hfx⟩
        have hvR : ((S.filter fun f => (RTree.query x cont₀).Wins P (toOracle N f)).filter
            fun f => f ix = v) =
            (S.filter fun f => f ix = v).filter
              fun f => (Classical.choose (ih v)).Wins P (toOracle N f) := by
          ext f
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
          simp only [RTree.Wins]
          constructor
          · rintro ⟨⟨hfS, hW⟩, hfx⟩
            have hor : toOracle N f x = v.val := by simp [toOracle, hx, ix, hfx]
            rw [hor] at hW
            simp only [cont₀, v.isLt, ↓reduceDIte] at hW
            exact ⟨⟨hfS, hfx⟩, hW⟩
          · rintro ⟨⟨hfS, hfx⟩, hW⟩
            have hor : toOracle N f x = v.val := by simp [toOracle, hx, ix, hfx]
            refine ⟨⟨hfS, ?_⟩, hfx⟩
            rw [hor]; simp only [cont₀, v.isLt, ↓reduceDIte]; exact hW
        rw [hvL, hvR]
        exact hSpec
      · obtain ⟨t₀, ht₀⟩ := rtree_peel_asks N hN P (cont 0) S
        refine ⟨.query x (fun _ => t₀), ?_⟩
        have hor0 : ∀ f, toOracle N f x = 0 := fun f => by simp [toOracle, hx]
        have hEqL : (S.filter fun f => (RTree.query x cont).Wins P (toOracle N f)) =
            S.filter fun f => (cont 0).Wins P (toOracle N f) := by
          ext f; rw [Finset.mem_filter, Finset.mem_filter]; simp only [RTree.Wins, hor0]
        have hEqR : (S.filter fun f => (RTree.query x fun _ => t₀).Wins P (toOracle N f)) =
            S.filter fun f => t₀.Wins P (toOracle N f) := by
          ext f; rw [Finset.mem_filter, Finset.mem_filter]; simp only [RTree.Wins, hor0]
        rw [hEqL, hEqR]
        exact ht₀
  | d + 1, q, .ask A hA g cont, S => by
      let W := S.filter fun f => (RTree.ask A hA g cont).Wins P (toOracle N f)
      by_cases hW0 : W.card = 0
      · obtain ⟨t₀, _⟩ := rtree_peel_asks N hN P (cont 0) S
        exact ⟨t₀, by change W.card ≤ _; rw [hW0]; exact Nat.zero_le _⟩
      · have hWPos : 0 < W.card := Nat.pos_of_ne_zero hW0
        have hGood : ∀ f ∈ W,
            A ≤ ((Finset.range (2 * A)).filter fun y => (cont y).Wins P (toOracle N f)).card := by
          intro f hf
          rw [Finset.mem_filter] at hf
          let rng := Finset.range (2 * A)
          let img := (Finset.range A).image (fun x => g (toOracle N f) x)
          let good := rng.filter fun y => (cont y).Wins P (toOracle N f)
          have hsub : rng \ img ⊆ good := by
            intro y hy
            rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_image] at hy
            rw [Finset.mem_filter, Finset.mem_range]
            refine ⟨hy.1, hf.2 y hy.1 fun x hx heq => hy.2 ⟨x, Finset.mem_range.mpr hx, heq⟩⟩
          have h1 : rng.card ≤ (rng \ img).card + img.card := Finset.card_le_card_sdiff_add_card
          have h2 : img.card ≤ A := Nat.le_trans Finset.card_image_le (by simp)
          have h3 : (rng \ img).card ≤ good.card := Finset.card_le_card hsub
          have h4 : rng.card = 2 * A := Finset.card_range _
          dsimp only [good, rng] at h1 h3 h4
          omega
        have hSum : A * W.card ≤
            ∑ y ∈ Finset.range (2 * A), (S.filter fun f => (cont y).Wins P (toOracle N f)).card := by
          have h1 : W.card * A ≤
              ∑ f ∈ W, ((Finset.range (2 * A)).filter fun y => (cont y).Wins P (toOracle N f)).card := by
            simpa [Finset.sum_const, smul_eq_mul] using
              Finset.sum_le_sum (s := W) (fun f hf => hGood f hf)
          have hswap :
              (∑ f ∈ W, ((Finset.range (2 * A)).filter fun y => (cont y).Wins P (toOracle N f)).card) =
              ∑ y ∈ Finset.range (2 * A), (W.filter fun f => (cont y).Wins P (toOracle N f)).card := by
            simp only [Finset.card_filter]
            rw [Finset.sum_comm]
          have hle : (∑ y ∈ Finset.range (2 * A),
                (W.filter fun f => (cont y).Wins P (toOracle N f)).card) ≤
              ∑ y ∈ Finset.range (2 * A), (S.filter fun f => (cont y).Wins P (toOracle N f)).card := by
            refine Finset.sum_le_sum fun y _ => Finset.card_le_card ?_
            intro f hf; rw [Finset.mem_filter] at hf ⊢
            exact ⟨(Finset.mem_filter.mp hf.1).1, hf.2⟩
          rw [Nat.mul_comm] at h1
          exact Nat.le_trans h1 (hswap ▸ hle)
        have hExistsY : ∃ y ∈ Finset.range (2 * A),
            W.card ≤ 2 * (S.filter fun f => (cont y).Wins P (toOracle N f)).card := by
          by_contra hAll
          push Not at hAll
          have hRngNe : (Finset.range (2 * A)).Nonempty :=
            ⟨0, Finset.mem_range.mpr (by omega)⟩
          have hLt :
              (∑ y ∈ Finset.range (2 * A), 2 * (S.filter fun f => (cont y).Wins P (toOracle N f)).card) <
              ∑ _ ∈ Finset.range (2 * A), W.card :=
            Finset.sum_lt_sum_of_nonempty hRngNe fun y hy => hAll y hy
          simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hLt
          rw [← Finset.mul_sum, Nat.mul_assoc] at hLt
          omega
        obtain ⟨y₀, _, hy₀⟩ := hExistsY
        obtain ⟨t₀, ht₀⟩ := rtree_peel_asks N hN P (cont y₀) S
        refine ⟨t₀, ?_⟩
        change W.card ≤ 2 ^ (d + 1) * _
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc]
        exact Nat.le_trans hy₀ (Nat.mul_le_mul_left 2 ht₀)

private def ExtSet (N : Nat) (S : Finset (Fin (2 * N + 1))) (assign : Fin (2 * N + 1) → Fin N) :
    Finset (Fin (2 * N + 1) → Fin N) :=
  (Finset.univ : Finset (Fin (2 * N + 1) → Fin N)).filter fun f => ∀ x ∈ S, f x = assign x

private theorem mem_extSet {N : Nat} {S : Finset (Fin (2 * N + 1))}
    {assign f : Fin (2 * N + 1) → Fin N} :
    f ∈ ExtSet N S assign ↔ ∀ x ∈ S, f x = assign x := by
  simp [ExtSet]

private theorem extSet_partition (N : Nat) (S : Finset (Fin (2 * N + 1)))
    (assign : Fin (2 * N + 1) → Fin N) {x : Fin (2 * N + 1)} (hx : x ∉ S) :
    ExtSet N S assign =
      (Finset.univ : Finset (Fin N)).biUnion
        (fun v => ExtSet N (insert x S) (Function.update assign x v)) := by
  ext f
  simp only [ExtSet, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
    Finset.mem_insert]
  constructor
  · intro hf
    refine ⟨f x, fun y hy => ?_⟩
    rcases hy with rfl | hyS
    · simp [Function.update]
    · have hne : y ≠ x := fun h => hx (h ▸ hyS)
      simp only [Function.update, hne, ↓reduceDIte]
      exact hf y hyS
  · rintro ⟨v, hv⟩ y hyS
    have hne : y ≠ x := fun h => hx (h ▸ hyS)
    have h := hv y (Or.inr hyS)
    simp only [Function.update, hne, ↓reduceDIte] at h
    exact h

private theorem extSet_partition_disjoint (N : Nat) (S : Finset (Fin (2 * N + 1)))
    (assign : Fin (2 * N + 1) → Fin N) (x : Fin (2 * N + 1)) :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin N))
      (fun v => ExtSet N (insert x S) (Function.update assign x v)) := by
  intro v₁ _ v₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro f hf₁ hf₂
  have h1 := mem_extSet.mp hf₁ x (Finset.mem_insert_self x S)
  have h2 := mem_extSet.mp hf₂ x (Finset.mem_insert_self x S)
  simp only [Function.update, ↓reduceDIte] at h1 h2
  exact hne (h1.symm.trans h2)

private theorem extSet_card (N : Nat) :
    ∀ (k : Nat) (S : Finset (Fin (2 * N + 1))) (assign : Fin (2 * N + 1) → Fin N),
      (Finset.univ \ S).card = k →
      (ExtSet N S assign).card = N ^ k
  | 0, S, assign, hk => by
      have hSub : Finset.univ ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)
      have hEq : ExtSet N S assign = {assign} := by
        ext f
        simp only [ExtSet, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
        exact ⟨fun h => funext fun x => h x (hSub (Finset.mem_univ x)), fun h x _ => by rw [h]⟩
      rw [hEq, Finset.card_singleton, Nat.pow_zero]
  | k + 1, S, assign, hk => by
      have hNe : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hNe
      have hxN : x ∉ S := (Finset.mem_sdiff.mp hx).2
      have hk' : (Finset.univ \ insert x S).card = k := by
        have hEq : Finset.univ \ insert x S = (Finset.univ \ S).erase x := by
          ext y; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        rw [hEq, Finset.card_erase_of_mem hx, hk]
        omega
      rw [extSet_partition N S assign hxN, Finset.card_biUnion (extSet_partition_disjoint N S assign x)]
      have hConst : ∑ v : Fin N, (ExtSet N (insert x S) (Function.update assign x v)).card =
          ∑ _ : Fin N, N ^ k :=
        Finset.sum_congr rfl fun v _ => extSet_card N k (insert x S) _ hk'
      rw [hConst, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.pow_succ, Nat.mul_comm]

private theorem extSet_step_card (N : Nat) (S : Finset (Fin (2 * N + 1)))
    (assign : Fin (2 * N + 1) → Fin N) {x : Fin (2 * N + 1)} (hx : x ∉ S) (v : Fin N) :
    (ExtSet N (insert x S) (Function.update assign x v)).card * N = (ExtSet N S assign).card := by
  have hk1 : (Finset.univ \ insert x S).card + 1 = (Finset.univ \ S).card := by
    have hEq : Finset.univ \ insert x S = (Finset.univ \ S).erase x := by
      ext y; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    have hxD : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    rw [hEq, Finset.card_erase_add_one hxD]
  rw [extSet_card N _ _ _ rfl, extSet_card N _ _ _ hk1.symm, Nat.pow_succ]

private theorem leaf_hit_bound (N : Nat) (w : Nat)
    (S : Finset (Fin (2 * N + 1))) (assign : Fin (2 * N + 1) → Fin N)
    (hInj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → assign x ≠ assign y) :
    ((ExtSet N S assign).filter fun f => WPHPLeafHit N f w).card * N ≤
      (ExtSet N S assign).card := by
  let p := BussS12Witnessing.fstNat (BussS12Witnessing.fstNat w)
  let i₀ := wphpSlot0 N p
  let j₀ := wphpSlot1 N p
  by_cases hvalid : ∃ (hi : i₀ ≤ 2 * N) (hj : j₀ ≤ 2 * N), i₀ ≠ j₀
  · obtain ⟨hi, hj, hne⟩ := hvalid
    let i : Fin (2 * N + 1) := ⟨i₀, Nat.lt_succ_of_le hi⟩
    let j : Fin (2 * N + 1) := ⟨j₀, Nat.lt_succ_of_le hj⟩
    have hij : i ≠ j := fun h => hne (congrArg Fin.val h)
    have hHitEq : ∀ f, WPHPLeafHit N f w ↔ f i = f j := fun f => by
      constructor
      · rintro ⟨hi', hj', _, heq⟩; exact heq
      · intro heq; exact ⟨hi, hj, hne, heq⟩
    simp only [hHitEq]
    by_cases hiS : i ∈ S
    · by_cases hjS : j ∈ S
      · have hEmpty : (ExtSet N S assign).filter (fun f => f i = f j) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro f hf heq
          have h1 := mem_extSet.mp hf i hiS
          have h2 := mem_extSet.mp hf j hjS
          exact hInj i hiS j hjS hij (h1.symm.trans (heq.trans h2))
        rw [hEmpty, Finset.card_empty, Nat.zero_mul]; exact Nat.zero_le _
      · have hSub : (ExtSet N S assign).filter (fun f => f i = f j) ⊆
            ExtSet N (insert j S) (Function.update assign j (assign i)) := by
          intro f hf
          rw [Finset.mem_filter] at hf
          rw [mem_extSet]
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyS
          · simp only [Function.update, ↓reduceDIte]
            exact hf.2.symm.trans (mem_extSet.mp hf.1 i hiS)
          · have hyne : y ≠ j := fun h => hjS (h ▸ hyS)
            simp only [Function.update, hyne, ↓reduceDIte]
            exact mem_extSet.mp hf.1 y hyS
        exact Nat.le_trans (Nat.mul_le_mul_right N (Finset.card_le_card hSub))
          (le_of_eq (extSet_step_card N S assign hjS (assign i)))
    · by_cases hjS : j ∈ S
      · have hSub : (ExtSet N S assign).filter (fun f => f i = f j) ⊆
            ExtSet N (insert i S) (Function.update assign i (assign j)) := by
          intro f hf
          rw [Finset.mem_filter] at hf
          rw [mem_extSet]
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyS
          · simp only [Function.update, ↓reduceDIte]
            exact hf.2.trans (mem_extSet.mp hf.1 j hjS)
          · have hyne : y ≠ i := fun h => hiS (h ▸ hyS)
            simp only [Function.update, hyne, ↓reduceDIte]
            exact mem_extSet.mp hf.1 y hyS
        exact Nat.le_trans (Nat.mul_le_mul_right N (Finset.card_le_card hSub))
          (le_of_eq (extSet_step_card N S assign hiS (assign j)))
      · have hjS' : j ∉ insert i S := by
          rw [Finset.mem_insert]; rintro (hji | hj'); exact hij hji.symm; exact hjS hj'
        let T := (ExtSet N S assign).filter (fun f => f i = f j)
        have hPart := card_filter_partition_fin N T i
        rw [hPart, Finset.sum_mul]
        have hCardStep : ∀ v : Fin N,
            (T.filter fun f => f i = v).card * N ≤
              (ExtSet N (insert i S) (Function.update assign i v)).card := fun v => by
          have hSub : (T.filter fun f => f i = v) ⊆
              ExtSet N (insert j (insert i S))
                (Function.update (Function.update assign i v) j v) := by
            intro f hf
            rw [Finset.mem_filter] at hf
            have hfT := Finset.mem_filter.mp hf.1
            rw [mem_extSet]
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy1
            · simp only [Function.update, ↓reduceDIte]
              exact hfT.2.symm.trans hf.2
            · have hyne : y ≠ j := fun h => hjS' (h ▸ hy1)
              simp only [Function.update, hyne, ↓reduceDIte]
              rcases Finset.mem_insert.mp hy1 with rfl | hyS
              · simp only [Function.update, ↓reduceDIte]; exact hf.2
              · have hyne' : y ≠ i := fun h => hiS (h ▸ hyS)
                simp only [Function.update, hyne', ↓reduceDIte]
                exact mem_extSet.mp hfT.1 y hyS
          exact Nat.le_trans (Nat.mul_le_mul_right N (Finset.card_le_card hSub))
            (le_of_eq (extSet_step_card N (insert i S) (Function.update assign i v) hjS' v))
        refine Nat.le_trans (Finset.sum_le_sum fun v _ => hCardStep v) ?_
        rw [extSet_partition N S assign hiS,
          Finset.card_biUnion (extSet_partition_disjoint N S assign i)]
  · have hEmpty : (ExtSet N S assign).filter (fun f => WPHPLeafHit N f w) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro f _ ⟨hi, hj, hne, _⟩
      exact hvalid ⟨hi, hj, hne⟩
    rw [hEmpty, Finset.card_empty, Nat.zero_mul]; exact Nat.zero_le _

/-- **Birthday Collision Bound for `0`-Round Query Trees (`birthday_tree_bound`):**
For every `0`-round query tree `t : RTree Nat 0 q`, every partial injective oracle `S, assign`,
the fraction of extensions hitting `WPHPLeafHit` is bounded by `(q + 1) * (S.card + q + 1) / N`. -/
theorem birthday_tree_bound (N : Nat) (hN : 0 < N) :
    ∀ {q : Nat} (t : RTree Nat 0 q) (S : Finset (Fin (2 * N + 1)))
      (assign : Fin (2 * N + 1) → Fin N),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → assign x ≠ assign y) →
      ((ExtSet N S assign).filter fun f => WPHPLeafHit N f (t.eval0 (toOracle N f))).card * N ≤
        (q + 1) * (S.card + q + 1) * (ExtSet N S assign).card
  | _, .leaf out, S, assign, hInj => by
      have h1 := leaf_hit_bound N out S assign hInj
      have h2 : 1 ≤ S.card + 0 + 1 := by omega
      exact Nat.le_trans h1 (by simpa using Nat.mul_le_mul_right (ExtSet N S assign).card h2)
  | q + 1, .skipQ next, S, assign, hInj => by
      have ih := birthday_tree_bound N hN next S assign hInj
      have hmono : (q + 1) * (S.card + q + 1) ≤ (q + 2) * (S.card + (q + 1) + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      exact Nat.le_trans ih (Nat.mul_le_mul_right _ hmono)
  | q + 1, .query x cont, S, assign, hInj => by
      by_cases hx : x ≤ 2 * N
      · let ix : Fin (2 * N + 1) := ⟨x, Nat.lt_succ_of_le hx⟩
        by_cases hix : ix ∈ S
        · have heq : ∀ f ∈ ExtSet N S assign, toOracle N f x = (assign ix).val := fun f hf => by
            simp only [toOracle, hx, ↓reduceDIte]
            exact congrArg Fin.val (mem_extSet.mp hf ix hix)
          have hflt : ((ExtSet N S assign).filter fun f =>
                WPHPLeafHit N f ((RTree.query x cont).eval0 (toOracle N f))) =
              ((ExtSet N S assign).filter fun f =>
                WPHPLeafHit N f ((cont (assign ix).val).eval0 (toOracle N f))) := by
            ext f
            rw [Finset.mem_filter, Finset.mem_filter]
            simp only [RTree.eval0]
            exact ⟨fun ⟨hf, h⟩ => ⟨hf, by rwa [heq f hf] at h⟩,
              fun ⟨hf, h⟩ => ⟨hf, by rwa [heq f hf]⟩⟩
          rw [hflt]
          have ih := birthday_tree_bound N hN (cont (assign ix).val) S assign hInj
          exact Nat.le_trans ih (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega)))
        · let T := (ExtSet N S assign).filter fun f =>
            WPHPLeafHit N f ((RTree.query x cont).eval0 (toOracle N f))
          rw [card_filter_partition_fin N T ix, Finset.sum_mul]
          have hFiber : ∀ v : Fin N,
              (T.filter fun f => f ix = v).card * N ≤
                (if v ∈ S.image assign then (ExtSet N S assign).card else 0) +
                  (q + 1) * (S.card + q + 2) *
                    (ExtSet N (insert ix S) (Function.update assign ix v)).card := by
            intro v
            let F := ExtSet N (insert ix S) (Function.update assign ix v)
            have hEqF : (T.filter fun f => f ix = v) =
                F.filter fun f => WPHPLeafHit N f ((cont v.val).eval0 (toOracle N f)) := by
              ext f
              dsimp only [T, F]
              rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, mem_extSet, mem_extSet]
              simp only [RTree.eval0]
              constructor
              · rintro ⟨⟨hfS, hHit⟩, hfx⟩
                have hor : toOracle N f x = v.val := by simp [toOracle, hx, ix, hfx]
                rw [hor] at hHit
                refine ⟨fun y hy => ?_, hHit⟩
                rcases Finset.mem_insert.mp hy with rfl | hyS
                · simp only [Function.update, ↓reduceDIte]; exact hfx
                · have hne : y ≠ ix := fun h => hix (h ▸ hyS)
                  simp only [Function.update, hne, ↓reduceDIte]
                  exact hfS y hyS
              · rintro ⟨hfF, hHit⟩
                have hfx : f ix = v := by
                  have h1 := hfF ix (Finset.mem_insert_self ix S)
                  simp only [Function.update, ↓reduceDIte] at h1
                  exact h1
                have hor : toOracle N f x = v.val := by simp [toOracle, hx, ix, hfx]
                refine ⟨⟨fun y hyS => ?_, by rw [hor]; exact hHit⟩, hfx⟩
                have hne : y ≠ ix := fun h => hix (h ▸ hyS)
                have h1 := hfF y (Finset.mem_insert_of_mem hyS)
                simp only [Function.update, hne, ↓reduceDIte] at h1
                exact h1
            rw [hEqF]
            by_cases hv : v ∈ S.image assign
            · simp only [hv, ↓reduceIte]
              have h1 := Nat.mul_le_mul_right N
                (Finset.card_filter_le F (fun f => WPHPLeafHit N f ((cont v.val).eval0 (toOracle N f))))
              rw [extSet_step_card N S assign hix v] at h1
              omega
            · simp only [hv, ↓reduceIte, Nat.zero_add]
              have hInj' : ∀ a ∈ insert ix S, ∀ b ∈ insert ix S, a ≠ b →
                  Function.update assign ix v a ≠ Function.update assign ix v b := by
                intro a ha b hb hab heq
                rcases Finset.mem_insert.mp ha with rfl | haS <;>
                  rcases Finset.mem_insert.mp hb with rfl | hbS
                · exact hab rfl
                · have hnb : b ≠ ix := fun h => hix (h ▸ hbS)
                  simp only [Function.update, ↓reduceDIte, hnb] at heq
                  exact hv (Finset.mem_image.mpr ⟨b, hbS, heq.symm⟩)
                · have hna : a ≠ ix := fun h => hix (h ▸ haS)
                  simp only [Function.update, ↓reduceDIte, hna] at heq
                  exact hv (Finset.mem_image.mpr ⟨a, haS, heq⟩)
                · have hna : a ≠ ix := fun h => hix (h ▸ haS)
                  have hnb : b ≠ ix := fun h => hix (h ▸ hbS)
                  simp only [Function.update, hna, hnb, ↓reduceDIte] at heq
                  exact hInj a haS b hbS hab heq
              have ih := birthday_tree_bound N hN (cont v.val) (insert ix S)
                (Function.update assign ix v) hInj'
              have hCardIns : (insert ix S).card + q + 1 = S.card + q + 2 := by
                rw [Finset.card_insert_of_notMem hix]; omega
              rw [hCardIns] at ih
              exact ih
          have hSum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hFiber v
          rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hSum
          have hSum1 : (∑ v : Fin N,
              if v ∈ S.image assign then (ExtSet N S assign).card else 0) ≤
              S.card * (ExtSet N S assign).card := by
            have hFilter : (∑ v : Fin N,
                if v ∈ S.image assign then (ExtSet N S assign).card else 0) =
                (S.image assign).card * (ExtSet N S assign).card := by
              rw [← Finset.sum_filter]
              have hFeq : (Finset.univ.filter fun v : Fin N => v ∈ S.image assign) =
                  S.image assign := by ext v; simp
              rw [hFeq, Finset.sum_const, smul_eq_mul]
            rw [hFilter]
            exact Nat.mul_le_mul_right _ Finset.card_image_le
          have hSum2 : (∑ v : Fin N,
              (ExtSet N (insert ix S) (Function.update assign ix v)).card) =
              (ExtSet N S assign).card := by
            rw [extSet_partition N S assign hix,
              Finset.card_biUnion (extSet_partition_disjoint N S assign ix)]
          rw [hSum2] at hSum
          have hMul : S.card * (ExtSet N S assign).card +
              (q + 1) * (S.card + q + 2) * (ExtSet N S assign).card ≤
              (q + 2) * (S.card + (q + 1) + 1) * (ExtSet N S assign).card := by
            rw [← Nat.add_mul]
            refine Nat.mul_le_mul_right _ ?_
            have h1 : S.card ≤ S.card + q + 2 := by omega
            have h2 : (q + 2) * (S.card + q + 2) =
                (S.card + q + 2) + (q + 1) * (S.card + q + 2) := by
              rw [Nat.add_comm q 2, show 2 + q = 1 + (q + 1) by omega, Nat.add_mul, Nat.one_mul]
            have h3 : S.card + (q + 1) + 1 = S.card + q + 2 := by omega
            rw [h3, h2]
            exact Nat.add_le_add_right h1 _
          exact Nat.le_trans hSum (Nat.le_trans (Nat.add_le_add_right hSum1 _) hMul)
      · have hor0 : ∀ f, toOracle N f x = 0 := fun f => by simp [toOracle, hx]
        simp only [RTree.eval0, hor0]
        have ih := birthday_tree_bound N hN (cont 0) S assign hInj
        exact Nat.le_trans ih (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega)))

/-- **Unprovability of `WPHP(α)` in `APC₁(α)` (`relAPC1_unprovable_wphp`):**
No relativized `RelAPC1Proof (ctx := 1) [] [wphpForm] []` derivation exists. -/
theorem relAPC1_unprovable_wphp :
    ¬ Nonempty (RelAPC1Proof (ctx := 1) [] [wphpForm] []) := by
  rintro ⟨π⟩
  let D := apc1D π
  let Q := apc1QPoly π
  let QPlus : PolyBound := (Q.comp PolyBound.id).add (PolyBound.const 0)
  let B : PolyBound := (PolyBound.const (2 ^ D)).mul (QPlus.mul QPlus)
  obtain ⟨m, hm2, hmBd⟩ := exists_poly_lt_two_pow B 2
  let N := 2 ^ m
  have hN : 0 < N := Nat.pow_pos (by omega)
  let L := m + 1
  have hBitN : bitLen N ≤ L :=
    bitLen_le_iff_lt_two_pow.mpr (Nat.pow_lt_pow_right (by omega) (by omega))
  let ρ : Fin 1 → Nat := fun _ => N
  have hL : maxBitLen (consEnv 0 ρ) ≤ L := by
    rw [maxBitLen_consEnv]
    exact Nat.max_le.mpr ⟨by rw [bitLen_zero]; exact Nat.zero_le _,
      maxBitLen_le fun _ => hBitN⟩
  let t := compileAPC1 π L ρ 0
  have hWins : ∀ f : Fin (2 * N + 1) → Fin N,
      t.Wins (fun α w => RelWitnessAny α ρ [wphpForm] w) (toOracle N f) := fun f =>
    RTree.mono_wins_at (toOracle N f) (fun _ h => h.1) t
      (compileAPC1_wins (toOracle N f) π L ρ 0 hL trivial (fun _ hm => nomatch hm))
  obtain ⟨t₀, ht₀⟩ := rtree_peel_asks N hN (fun α w => RelWitnessAny α ρ [wphpForm] w) t Finset.univ
  have hAll : (Finset.univ : Finset (Fin (2 * N + 1) → Fin N)).card = N ^ (2 * N + 1) := by
    simp [Fintype.card_fun, Fintype.card_fin]
  have hFilterAll : (Finset.univ.filter fun f : Fin (2 * N + 1) → Fin N =>
      t.Wins (fun α w => RelWitnessAny α ρ [wphpForm] w) (toOracle N f)).card = N ^ (2 * N + 1) := by
    rw [Finset.filter_true_of_mem (fun f _ => hWins f), hAll]
  rw [hFilterAll] at ht₀
  have hToHit : (Finset.univ.filter fun f : Fin (2 * N + 1) → Fin N =>
        t₀.Wins (fun α w => RelWitnessAny α ρ [wphpForm] w) (toOracle N f)).card ≤
      ((ExtSet N ∅ fun _ => ⟨0, hN⟩).filter fun f =>
        WPHPLeafHit N f (t₀.eval0 (toOracle N f))).card := by
    refine Finset.card_le_card fun f hf => ?_
    rw [Finset.mem_filter] at hf ⊢
    rw [RTree.eval0_wins_iff] at hf
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hx => absurd hx (Finset.notMem_empty _)⟩,
      wphpLeafHit_of_witness N hN f _ hf.2⟩
  have hBd := birthday_tree_bound N hN t₀ ∅ (fun _ => ⟨0, hN⟩)
    (fun _ hx => absurd hx (Finset.notMem_empty _))
  have hExtCard : (ExtSet N ∅ fun _ => ⟨0, hN⟩).card = N ^ (2 * N + 1) := by
    have hEq : ExtSet N ∅ (fun _ => ⟨0, hN⟩) = Finset.univ := by ext f; simp [ExtSet]
    rw [hEq, hAll]
  rw [Finset.card_empty, Nat.zero_add, hExtCard] at hBd
  have hProd : N * N ^ (2 * N + 1) ≤
      (2 ^ D * ((Q.eval L + 1) * (Q.eval L + 1))) * N ^ (2 * N + 1) := by
    have h1 := Nat.mul_le_mul_right N ht₀
    have h2 : 2 ^ D *
          (Finset.univ.filter fun f : Fin (2 * N + 1) → Fin N =>
            t₀.Wins (fun α w => RelWitnessAny α ρ [wphpForm] w) (toOracle N f)).card * N ≤
        2 ^ D * (((ExtSet N ∅ fun _ => ⟨0, hN⟩).filter fun f =>
          WPHPLeafHit N f (t₀.eval0 (toOracle N f))).card * N) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right N hToHit)
    have h3 : 2 ^ D * (((ExtSet N ∅ fun _ => ⟨0, hN⟩).filter fun f =>
          WPHPLeafHit N f (t₀.eval0 (toOracle N f))).card * N) ≤
        2 ^ D * ((Q.eval L + 1) * (Q.eval L + 1) * N ^ (2 * N + 1)) :=
      Nat.mul_le_mul_left _ hBd
    rw [Nat.mul_comm N (N ^ (2 * N + 1))]
    have h4 := Nat.le_trans h1 (Nat.le_trans h2 h3)
    simpa only [Nat.mul_assoc] using h4
  have hPowPos : 0 < N ^ (2 * N + 1) := Nat.pow_pos hN
  have hNSmall : N ≤ 2 ^ D * ((Q.eval L + 1) * (Q.eval L + 1)) :=
    Nat.le_of_mul_le_mul_right hProd hPowPos
  have hQLe : Q.eval L + 1 ≤ QPlus.eval m := by
    have hIdEq : PolyBound.id.eval m = L := PolyBound.eval_id m
    have hc1 := PolyBound.le_eval_comp Q PolyBound.id m
    have hc2 := PolyBound.le_eval_add (Q.comp PolyBound.id) (PolyBound.const 0) m
    have hcon : (PolyBound.const 0).eval m = 1 := PolyBound.eval_const 0 m
    rw [hIdEq] at hc1
    change Q.eval L + 1 ≤ ((Q.comp PolyBound.id).add (PolyBound.const 0)).eval m
    omega
  have hBLe : 2 ^ D * ((Q.eval L + 1) * (Q.eval L + 1)) ≤ B.eval m := by
    have hm2' : (Q.eval L + 1) * (Q.eval L + 1) ≤ (QPlus.mul QPlus).eval m := by
      rw [PolyBound.eval_mul]; exact Nat.mul_le_mul hQLe hQLe
    have hC : 2 ^ D ≤ (PolyBound.const (2 ^ D)).eval m := by
      rw [PolyBound.eval_const]; omega
    change 2 ^ D * ((Q.eval L + 1) * (Q.eval L + 1)) ≤
      ((PolyBound.const (2 ^ D)).mul (QPlus.mul QPlus)).eval m
    rw [PolyBound.eval_mul]
    exact Nat.mul_le_mul hC hm2'
  omega

/-- **Unconditional Relativized Strictness (`apc1Alpha_strictly_below_apc2Alpha`):**
1. Every `RelAPC1Proof Γ Δ hyps` embeds faithfully into `RelAPC2Proof` (`APC₁(α) ⊆ APC₂(α)`).
2. `APC₂(α)` derives `wphpForm` (`relAPC2_proves_wphp`).
3. `APC₁(α)` cannot derive `wphpForm` (`relAPC1_unprovable_wphp`), establishing
   `APC₁(α) ⊊ APC₂(α)` unconditionally without any unproved assumptions. -/
theorem apc1Alpha_strictly_below_apc2Alpha :
    (∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} {hyps : List (RelDWPHPHyp ctx)},
      RelAPC1Proof Γ Δ hyps →
      Nonempty (RelAPC2Proof
        (Γ.map RelAPC2Form.ofRelBuss ++ hyps.map RelDWPHPHyp.toAPC2Matrix)
        (Δ.map RelAPC2Form.ofRelBuss))) ∧
    Nonempty (RelAPC2Proof (ctx := 1) [] [.ofRelBuss wphpForm]) ∧
    ¬ Nonempty (RelAPC1Proof (ctx := 1) [] [wphpForm] []) :=
  ⟨fun π => ⟨relAPC1_to_relAPC2 π⟩, relAPC2_proves_wphp, relAPC1_unprovable_wphp⟩

end PNP.RelativizedAPC1VsAPC2Separation