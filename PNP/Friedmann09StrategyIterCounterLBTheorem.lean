/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Friedmann09StrategyIterCounterLBCore

/-!
# Friedmann (2009 / 2011) Strategy-Iteration Exponential Lower Bound Theorem

This module proves the unconditional `Ω(2^n)` exponential lower bound for Vöge–Jurdziński
(*CAV* 2000, `doi:10.1007/10722167_18`) discrete strategy improvement on Friedmann's binary-counter
parity game family `friedmann09Game n` (*LICS* 2009, `doi:10.1109/LICS.2009.27`; *LMCS* 2011,
`doi:10.2168/LMCS-7(3:23)2011`), building on the game arena, valuation order, and prefix-cut
validity core in `PNP.Friedmann09StrategyIterCounterLBCore`:

1. **Prefix-Cut Strict Optimality Across All Seven Counter Phase Edges (`f09_nextTag_cut_spec`):**
   Proves that at every symbolic transition `F09NextTag n t₁ t₂`, both the simultaneous-switch
   (`cut₀ = 0`) and every ascending-priority single-vertex switch cut (`cut₀ = f09EvenIdx n x`)
   uniquely maximize the Vöge–Jurdziński discrete valuation against every adjacent vertex.
2. **Switch-All & Single-Switch Trajectories (`f09_nextTag_switchAllStep`, `f09FlattenTags_spec`):**
   Lifts the `9 * 2^n - 7` tag sequence to a valid `IsSwitchAllStep` trajectory of exact length
   `N = 9 * 2^n - 8` (`10, 28, 64, 136` for `n = 1..4`) and an `IsSingleSwitchStep` refinement of
   length `M ≥ 9 * 2^n - 8`, both terminating at the certified joint fixed point
   `f09_done_isJointFixedPoint` (`friedmann09_strategy_improvement_exp_lb`).

## References

- J. Vöge and M. Jurdziński, *A discrete strategy improvement algorithm for solving parity games*,
  *CAV* 2000, LNCS 1855, pp. 202–215, `doi:10.1007/10722167_18`.
- O. Friedmann, *An exponential lower bound for the parity game strategy improvement algorithm as
  we know it*, *LICS* 2009, pp. 145–156, `doi:10.1109/LICS.2009.27`; extended version *LMCS*
  7(3:23) (2011), `doi:10.2168/LMCS-7(3:23)2011`.
-/

namespace PNP.Friedmann09StrategyIterCounterLBTheorem

open PNP.ParityGameUPCoUPAndWitnessing
open PNP.VJ00DiscreteStrategyImprovementCore
open PNP.Friedmann09StrategyIterCounterLBCore

/-- Two-branch `if` collapse when both branches equal `v`. -/
private theorem f09_ite_same {α : Type _} {c : Prop} [Decidable c] {a b v : α} (ha : a = v) (hb : b = v) :
    (if c then a else b) = v := by by_cases h : c <;> simp [h, ha, hb]

/-- `dTarget` of a prefix configuration below the cut index `2 * j`. -/
private theorem f09PD_lo {n cut : Nat} {c₁ c₂ cfgC : F09Cfg n} (hC : cfgC = f09PrefixCfg c₁ c₂ cut) (j : Fin n)
    (h : ¬ 2 * j.val < cut) : cfgC.dTarget j = c₁.dTarget j := by subst hC; exact f09_ite_neg h _ _

/-- `dTarget` of a prefix configuration above the cut index `2 * j`. -/
private theorem f09PD_hi {n cut : Nat} {c₁ c₂ cfgC : F09Cfg n} (hC : cfgC = f09PrefixCfg c₁ c₂ cut) (j : Fin n)
    (h : 2 * j.val < cut) : cfgC.dTarget j = c₂.dTarget j := by subst hC; exact f09_ite_pos h _ _

/-- `bTarget` of a prefix configuration below the cut index `2 * n + i`. -/
private theorem f09PB_lo {n cut : Nat} {c₁ c₂ cfgC : F09Cfg n} (hC : cfgC = f09PrefixCfg c₁ c₂ cut)
    (i : Fin (2 * n)) (h : ¬ 2 * n + i.val < cut) : cfgC.bTarget i = c₁.bTarget i := by
  subst hC; exact f09_ite_neg h _ _

/-- `bTarget` of a prefix configuration above the cut index `2 * n + i`. -/
private theorem f09PB_hi {n cut : Nat} {c₁ c₂ cfgC : F09Cfg n} (hC : cfgC = f09PrefixCfg c₁ c₂ cut)
    (i : Fin (2 * n)) (h : 2 * n + i.val < cut) : cfgC.bTarget i = c₂.bTarget i := by
  subst hC; exact f09_ite_pos h _ _

/-- `kNext` of a prefix configuration below the cut index `4 * n + 3 + j`. -/
private theorem f09PK_lo {n cut : Nat} {c₁ c₂ cfgC : F09Cfg n} (hC : cfgC = f09PrefixCfg c₁ c₂ cut) (j : Fin n)
    (h : ¬ 4 * n + 3 + j.val < cut) : cfgC.kNext j = c₁.kNext j := by subst hC; exact f09_ite_neg h _ _

/-- A `d`-target equal to `.r` or some `.a t` makes `j` inactive. -/
private theorem f09EActive_of_ra {n : Nat} {cfg : F09Cfg n} {j : Fin n}
    (h : cfg.dTarget j = .r ∨ ∃ t, cfg.dTarget j = .a t) : f09EActive cfg j = false := by
  rcases h with h | ⟨t, h⟩ <;> (dsimp only [f09EActive]; rw [h])

/-- `walk B k` d-target of a `0`-bit outside the carry slot, for `k ∉ {0, 1}`. -/
private theorem f09_walk_d_a {n B k : Nat} (j : Fin n) (hb : f09Bit B j.val = false)
    (hne : ¬ (j.val = f09TrailingOnes B ∧ k = 2 * f09TrailingOnes B + 4)) (hk0 : ¬ k = 0) (hk1 : ¬ k = 1)
    (h : k - 2 < 2 * n) : (f09CfgOfTag n (.walk B k)).dTarget j = .a ⟨k - 2, h⟩ :=
  show (if f09Bit B j.val then (.e j : F09Node n) else if j.val = f09TrailingOnes B ∧ k = 2 * f09TrailingOnes B + 4
      then .e j else if k = 0 then .r else if k = 1 then .a ⟨2 * j.val + 1, by have := j.isLt; omega⟩
      else if h' : k - 2 < 2 * n then .a ⟨k - 2, h'⟩ else .r) = _ by
    rw [f09_bool_ite_false hb, f09_ite_neg hne, f09_ite_neg hk0, f09_ite_neg hk1, dite_eq_left_of_eq_true (eq_true h)]

/-- `walk B 1` d-target of a `0`-bit outside the carry slot. -/
private theorem f09_walk_d_one {n B k : Nat} (j : Fin n) (hb : f09Bit B j.val = false)
    (hne : ¬ (j.val = f09TrailingOnes B ∧ k = 2 * f09TrailingOnes B + 4)) (hk1 : k = 1) :
    (f09CfgOfTag n (.walk B k)).dTarget j = .a ⟨2 * j.val + 1, by have := j.isLt; omega⟩ :=
  show (if f09Bit B j.val then (.e j : F09Node n) else if j.val = f09TrailingOnes B ∧ k = 2 * f09TrailingOnes B + 4
      then .e j else if k = 0 then .r else if k = 1 then .a ⟨2 * j.val + 1, by have := j.isLt; omega⟩
      else if h' : k - 2 < 2 * n then .a ⟨k - 2, h'⟩ else .r) = _ by
    rw [f09_bool_ite_false hb, f09_ite_neg hne, f09_ite_neg (by omega), f09_ite_pos hk1]

/-- `walk B k` d-target at the carry slot when `k = 2 * m + 4`. -/
private theorem f09_walk_d_e_m {n B k : Nat} (j : Fin n) (hb : f09Bit B j.val = false)
    (he : j.val = f09TrailingOnes B ∧ k = 2 * f09TrailingOnes B + 4) :
    (f09CfgOfTag n (.walk B k)).dTarget j = .e j :=
  show (if f09Bit B j.val then (.e j : F09Node n) else if j.val = f09TrailingOnes B ∧ k = 2 * f09TrailingOnes B + 4
      then .e j else _) = _ by
    rw [f09_bool_ite_false hb, f09_ite_pos he]

/-- `walk B k` d-targets of `0`-bits outside the carry slot are `.r` or some `.a t`. -/
private theorem f09_walk_d_ra {n B k : Nat} (j : Fin n) (hb : f09Bit B j.val = false)
    (hne : ¬ (j.val = f09TrailingOnes B ∧ k = 2 * f09TrailingOnes B + 4)) :
    (f09CfgOfTag n (.walk B k)).dTarget j = .r ∨ ∃ t, (f09CfgOfTag n (.walk B k)).dTarget j = .a t := by
  by_cases hk0 : k = 0
  · left
    exact show (if f09Bit B j.val then (.e j : F09Node n) else if j.val = f09TrailingOnes B ∧
        k = 2 * f09TrailingOnes B + 4 then .e j else if k = 0 then .r else _) = _ by
      rw [f09_bool_ite_false hb, f09_ite_neg hne, f09_ite_pos hk0]
  by_cases hk1 : k = 1
  · exact Or.inr ⟨_, f09_walk_d_one j hb hne hk1⟩
  by_cases h : k - 2 < 2 * n
  · exact Or.inr ⟨_, f09_walk_d_a j hb hne hk0 hk1 h⟩
  · left
    exact show (if f09Bit B j.val then (.e j : F09Node n) else if j.val = f09TrailingOnes B ∧
        k = 2 * f09TrailingOnes B + 4 then .e j else if k = 0 then .r else if k = 1 then _
        else if h' : k - 2 < 2 * n then .a ⟨k - 2, h'⟩ else .r) = _ by
      rw [f09_bool_ite_false hb, f09_ite_neg hne, f09_ite_neg hk0, f09_ite_neg hk1,
        dite_eq_right_of_eq_false (eq_false h)]

/-- `walk B 0` d-targets: `.e j` on `1`-bits and `.r` elsewhere. -/
private theorem f09_walk0_d {n B : Nat} (j : Fin n) :
    (f09CfgOfTag n (.walk B 0)).dTarget j = if f09Bit B j.val then .e j else .r := by
  show (if f09Bit B j.val then (.e j : F09Node n) else if j.val = f09TrailingOnes B ∧ 0 = 2 * f09TrailingOnes B + 4
    then .e j else if 0 = 0 then .r else _) = _
  by_cases hb : f09Bit B j.val = true
  · rw [f09_bool_ite_true hb, f09_bool_ite_true hb]
  · have hb' := Bool.eq_false_iff.mpr hb
    rw [f09_bool_ite_false hb', f09_bool_ite_false hb', f09_ite_neg (fun h => by have := h.2; omega), f09_ite_pos rfl]

/-- `collectS B` d-target of a bit (or carry slot) `j`. -/
private theorem f09_collect_d_e {n B : Nat} (j : Fin n)
    (hb : (f09Bit B j.val || decide (j.val = f09TrailingOnes B)) = true) :
    (f09CfgOfTag n (.collectS B)).dTarget j = .e j := f09_bool_ite_true hb _ _

/-- `collectS B` d-target of a `0`-bit `j` outside the carry slot. -/
private theorem f09_collect_d_a {n B : Nat} (j : Fin n)
    (hb : (f09Bit B j.val || decide (j.val = f09TrailingOnes B)) = false) (h : 2 * f09TrailingOnes B + 3 < 2 * n) :
    (f09CfgOfTag n (.collectS B)).dTarget j = .a ⟨2 * f09TrailingOnes B + 3, h⟩ :=
  (f09_bool_ite_false hb _ _).trans (dite_eq_left_of_eq_true (eq_true h))

/-- `collectS B` d-targets of `0`-bits outside the carry slot are `.r` or some `.a t`. -/
private theorem f09_collect_d_ra {n B : Nat} (j : Fin n)
    (hb : (f09Bit B j.val || decide (j.val = f09TrailingOnes B)) = false) :
    (f09CfgOfTag n (.collectS B)).dTarget j = .r ∨ ∃ t, (f09CfgOfTag n (.collectS B)).dTarget j = .a t := by
  by_cases h : 2 * f09TrailingOnes B + 3 < 2 * n
  · exact Or.inr ⟨_, f09_collect_d_a j hb h⟩
  · exact Or.inl ((f09_bool_ite_false hb _ _).trans (dite_eq_right_of_eq_false (eq_false h)))

/-- Strict-optimality leaf helper abstracting `f09Val cfg a` cleanly without unfolding `evalPair`. -/
private theorem f09_strict_leaf {n : Nat} {cfg : F09Cfg n} (y a : F09Node n)
    (h : y ≠ a → vjLt (f09Val cfg a) (f09Val cfg y)) :
    vjLe (f09Val cfg a) (f09Val cfg y) ∧ (f09Encode a ≠ f09Encode y → vjLt (f09Val cfg a) (f09Val cfg y)) := by
  by_cases hy : y = a
  · subst hy; exact ⟨vjLe_refl _, fun hne => False.elim (hne rfl)⟩
  · have hlt := h hy; exact ⟨vjLe_iff_lt_or_eq.mpr (Or.inl hlt), fun _ => hlt⟩

/-- Strict neighbor-optimality dispatcher: `y` beats every distinct neighbor (`vjLt`) and ties `y`. -/
private theorem f09_strict_opt_adj {n : Nat} (cfg : F09Cfg n) (x y : F09Node n) (hx : f09NodeOwner x = false)
    (hc : x = .c → (y ≠ .s → vjLt (f09Val cfg .s) (f09Val cfg y)) ∧ (y ≠ .r → vjLt (f09Val cfg .r) (f09Val cfg y)))
    (hs : x = .s → (y ≠ .p → vjLt (f09Val cfg .p) (f09Val cfg y)) ∧
      ∀ u : Fin n, y ≠ .f u → vjLt (f09Val cfg (.f u)) (f09Val cfg y))
    (hr : x = .r → (y ≠ .p → vjLt (f09Val cfg .p) (f09Val cfg y)) ∧
      ∀ u : Fin n, y ≠ .g u → vjLt (f09Val cfg (.g u)) (f09Val cfg y))
    (hb : ∀ i : Fin (2 * n), x = .b i → (y ≠ .r → vjLt (f09Val cfg .r) (f09Val cfg y)) ∧
      (y ≠ .s → vjLt (f09Val cfg .s) (f09Val cfg y)) ∧
      (y ≠ f09BPred i → vjLt (f09Val cfg (f09BPred i)) (f09Val cfg y)))
    (hd : ∀ j : Fin n, x = .d j → (y ≠ .s → vjLt (f09Val cfg .s) (f09Val cfg y)) ∧
      (y ≠ .r → vjLt (f09Val cfg .r) (f09Val cfg y)) ∧ (y ≠ .e j → vjLt (f09Val cfg (.e j)) (f09Val cfg y)) ∧
      ∀ t : Fin (2 * n), t.val < 2 * j.val + 2 → y ≠ .a t → vjLt (f09Val cfg (.a t)) (f09Val cfg y))
    (hg : ∀ j : Fin n, x = .g j →
      (y ≠ .f j → vjLt (f09Val cfg (.f j)) (f09Val cfg y)) ∧ (y ≠ .k j → vjLt (f09Val cfg (.k j)) (f09Val cfg y)))
    (hk : ∀ j : Fin n, x = .k j → (y ≠ .p → vjLt (f09Val cfg .p) (f09Val cfg y)) ∧
      ∀ u : Fin n, j.val < u.val → y ≠ .g u → vjLt (f09Val cfg (.g u)) (f09Val cfg y)) :
    ∀ u : Fin (10 * n + 5), (friedmann09Game n).adj (f09Encode x) u = true →
      vjLe (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) u) (f09Val cfg y) ∧
        (u ≠ f09Encode y →
          vjLt (evalPair (friedmann09Game n) (f09CfgToStrat cfg) (f09BestOdd cfg) u) (f09Val cfg y)) := by
  intro u hadj; rw [← f09Encode_decode u] at hadj ⊢; rw [f09_encode_adj] at hadj
  cases x with
  | q | p | a _ | e _ | f _ | h _ => cases hx
  | c => obtain ⟨h1, h2⟩ := hc rfl; cases hu : f09Decode u with
      | s => exact f09_strict_leaf y .s h1 | r => exact f09_strict_leaf y .r h2
      | _ => rw [hu] at hadj; cases hadj
  | s => obtain ⟨h1, h2⟩ := hs rfl; cases hu : f09Decode u with
      | p => exact f09_strict_leaf y .p h1 | f v => exact f09_strict_leaf y (.f v) (h2 v)
      | _ => rw [hu] at hadj; cases hadj
  | r => obtain ⟨h1, h2⟩ := hr rfl; cases hu : f09Decode u with
      | p => exact f09_strict_leaf y .p h1 | g v => exact f09_strict_leaf y (.g v) (h2 v)
      | _ => rw [hu] at hadj; cases hadj
  | b i => obtain ⟨h1, h2, h3⟩ := hb i rfl; cases hu : f09Decode u with
      | s => exact f09_strict_leaf y .s h2 | r => exact f09_strict_leaf y .r h1
      | c => rw [hu] at hadj; dsimp [f09NodeAdj] at hadj
             exact f09_strict_leaf y .c (by rwa [← f09BPred_zero i (decide_eq_true_eq.mp hadj)])
      | b i' => rw [hu] at hadj; dsimp [f09NodeAdj] at hadj
                have hi0 : i.val ≠ 0 := by have := decide_eq_true_eq.mp hadj; omega
                have hi' : (⟨i.val - 1, by omega⟩ : Fin (2 * n)) = i' :=
                  Fin.ext (by have := decide_eq_true_eq.mp hadj; dsimp; omega)
                exact f09_strict_leaf y (.b i') (by rwa [← hi', ← f09BPred_succ i hi0])
      | _ => rw [hu] at hadj; cases hadj
  | d j => obtain ⟨h1, h2, h3, h4⟩ := hd j rfl; cases hu : f09Decode u with
      | s => exact f09_strict_leaf y .s h1 | r => exact f09_strict_leaf y .r h2
      | a t => rw [hu] at hadj; exact f09_strict_leaf y (.a t) (h4 t (decide_eq_true_eq.mp hadj))
      | e j' => rw [hu] at hadj; have := decide_eq_true_eq.mp hadj; subst this; exact f09_strict_leaf y (.e j) h3
      | _ => rw [hu] at hadj; cases hadj
  | g j => obtain ⟨h1, h2⟩ := hg j rfl; cases hu : f09Decode u with
      | f j' => rw [hu] at hadj; have := decide_eq_true_eq.mp hadj; subst this; exact f09_strict_leaf y (.f j) h1
      | k j' => rw [hu] at hadj; have := decide_eq_true_eq.mp hadj; subst this; exact f09_strict_leaf y (.k j) h2
      | _ => rw [hu] at hadj; cases hadj
  | k j => obtain ⟨h1, h2⟩ := hk j rfl; cases hu : f09Decode u with
      | p => exact f09_strict_leaf y .p h1
      | g v => rw [hu] at hadj; exact f09_strict_leaf y (.g v) (h2 v (decide_eq_true_eq.mp hadj))
      | _ => rw [hu] at hadj; cases hadj

/-- Canonical cut node evaluation at `.c` (`4 * n`). -/
private theorem f09CutNode_c {n : Nat} (hn : 1 ≤ n) : f09CutNode n (4 * n) = .c := by
  dsimp [f09CutNode]
  rw [dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_right_of_eq_false (eq_false (by omega)),
      dite_eq_left_of_eq_true (eq_true rfl)]

/-- Canonical cut node evaluation at `.b i` (`2 * n + i`). -/
private theorem f09CutNode_b {n : Nat} (i : Fin (2 * n)) : f09CutNode n (2 * n + i.val) = .b i := by
  have := i.isLt; dsimp [f09CutNode]
  rw [dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true (by omega))]
  exact congrArg F09Node.b (Fin.ext (by dsimp; omega))

/-- Canonical cut node evaluation at `.d j` (`2 * j`). -/
private theorem f09CutNode_d {n : Nat} (j : Fin n) : f09CutNode n (2 * j.val) = .d j := by
  have := j.isLt; dsimp [f09CutNode]
  rw [dite_eq_left_of_eq_true (eq_true (by omega)), f09_ite_pos (by omega)]
  exact congrArg F09Node.d (Fin.ext (by dsimp; omega))

/-- Canonical cut node evaluation at `.g j` (`2 * j + 1`). -/
private theorem f09CutNode_g {n : Nat} (j : Fin n) : f09CutNode n (2 * j.val + 1) = .g j := by
  have := j.isLt; dsimp [f09CutNode]
  rw [dite_eq_left_of_eq_true (eq_true (by omega)), f09_ite_neg (by omega)]
  exact congrArg F09Node.g (Fin.ext (by dsimp; omega))

/-- Strict optimality at `.g j` parameterized by boolean target `b`. -/
private theorem f09_g_strict_opt {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (j : Fin n) (b : Bool)
    (hbT : b = true → f09EActive cfg j = true) (hbF : b = false → f09EActive cfg j = false) :
    let y : F09Node n := if b then .f j else .k j
    (y ≠ .f j → vjLt (f09Val cfg (.f j)) (f09Val cfg y)) ∧
    (y ≠ .k j → vjLt (f09Val cfg (.k j)) (f09Val cfg y)) := by
  intro y; by_cases hb : b = true
  · have hy : y = .f j := f09_bool_ite_true hb _ _; rw [hy]
    exact ⟨fun h => False.elim (h rfl), fun _ => f09_g_f_gt_k hv j (hbT hb)⟩
  · have hb0 := Bool.eq_false_iff.mpr hb; have hy : y = .k j := f09_bool_ite_false hb0 _ _; rw [hy]
    exact ⟨fun _ => f09_g_k_gt_f hv j (hbF hb0), fun h => False.elim (h rfl)⟩

/-- Shared upper-hit skip lemma for bits `u < m` using `kNext` on `[u, m]`. -/
private theorem f09_upperHit_skip_m {n : Nat} {cfg : F09Cfg n}
    (hkUp : ∀ a b : Fin n, cfg.kNext a = some b → a.val < b.val) (B : Nat) (m : Fin n)
    (hmF : f09Bit B m.val = false) (hlo : ∀ w : Fin n, w.val < m.val → f09Bit B w.val = true) (u : Fin n)
    (hum : u.val < m.val) (hkUM : ∀ w : Fin n, u.val ≤ w.val → w.val ≤ m.val → cfg.kNext w = f09NextOne n B w) :
    f09UpperHit cfg (cfg.kNext u) (8 * n + 4 * m.val + 12) = false ∧
    ∀ r : Nat, 8 * n + 4 * m.val + 12 < r →
      f09UpperHit cfg (cfg.kNext u) r = f09UpperHit cfg (cfg.kNext m) r := by
  have hmLt := m.isLt
  have hrun : ∀ r : Nat, 8 * n + 4 * m.val + 12 ≤ r →
      f09UpperHit cfg (cfg.kNext u) r = f09UpperHit cfg (f09NextOne n B m) r := fun r hr => by
    rw [hkUM u (Nat.le_refl _) (Nat.le_of_lt hum)]
    exact f09UpperHit_run_to_m hkUp B (u.val + 1) m hmF (fun w _ hw => hlo ⟨w, by omega⟩ hw)
      (fun w hwu hwm => hkUM w (by omega) (Nat.le_of_lt hwm)) r (by omega)
      (m.val - (u.val + 1)) (u.val + 1) rfl (Nat.le_refl _) hum
  have hf := f09UpperHit_lt_false hkUp (m.val + 1) (by omega) (f09NextOne n B m) (8 * n + 4 * m.val + 12)
    (fun v hv => by have := (f09NextOne_spec hv).1; omega) (by omega)
  exact ⟨by rw [hrun _ (Nat.le_refl _)]; exact hf,
    fun r hr => by rw [hrun r (by omega), hkUM m (Nat.le_of_lt hum) (Nat.le_refl _)]⟩

/-- At trailing-zeros index `m`, active `.e m` strictly beats `.s`, `.r`, and every `.a t` even when
`rTarget = f09FirstOne n B` (and `sTarget = some m ∨ sTarget = f09FirstOne n B`). -/
private theorem f09_active_e_m_beats_sra_fo {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (B : Nat) (m : Fin n)
    (hmA : f09EActive cfg m = true) (hmF : f09Bit B m.val = false)
    (hlo : ∀ w : Fin n, w.val < m.val → f09Bit B w.val = true)
    (hkLeM : ∀ w : Fin n, w.val ≤ m.val → cfg.kNext w = f09NextOne n B w)
    (hcR : cfg.cToS = false) (hbNoS : ∀ t : Fin (2 * n), cfg.bTarget t ≠ .s) (hrB : cfg.rTarget = f09FirstOne n B)
    (hsOpt : cfg.sTarget = some m ∨ cfg.sTarget = f09FirstOne n B) :
    vjLt (f09Val cfg .s) (f09Val cfg (.e m)) ∧ vjLt (f09Val cfg .r) (f09Val cfg (.e m)) ∧
    ∀ t : Fin (2 * n), vjLt (f09Val cfg (.a t)) (f09Val cfg (.e m)) := by
  have hmLt := m.isLt; obtain ⟨_, hkGt, _, hhUp, _, hsUp, hrUp⟩ := f09_upperBand_spec hv
  have hkUp : ∀ a b : Fin n, cfg.kNext a = some b → a.val < b.val := fun a b h => (hv.kUp a b h).1
  let r₁ : Fin (12 * n + 11) := ⟨8 * n + 4 * m.val + 12, by omega⟩
  have heStep : ∀ r : Fin (12 * n + 11), 4 * m.val + 5 ≤ r.val →
      (f09Val cfg (.e m)).pathSet r = (f09Val cfg (.h m)).pathSet r := fun r hr => by
    dsimp only [f09Val]
    rw [f09_step_odd_val hv (x := .e m) (by intro h; cases h) rfl (by dsimp [f09NodePrioVal]; omega)]
    dsimp only [f09CfgOddNode]; rw [f09_bool_ite_true hmA]
  have hrun : ∀ r : Nat, r₁.val ≤ r → f09UpperHit cfg (f09FirstOne n B) r = f09UpperHit cfg (f09NextOne n B m) r :=
    fun r hr => f09UpperHit_run_to_m hkUp B 0 m hmF (fun u _ hu => hlo ⟨u, by omega⟩ hu)
      (fun u _ hum => hkLeM u (Nat.le_of_lt hum)) r (by dsimp [r₁] at hr; omega) m.val 0 rfl
      (Nat.le_refl _) (Nat.zero_le _)
  have heqFO : ∀ x : F09Node n, (∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val →
      (f09Val cfg x).pathSet r = f09UpperHit cfg (f09FirstOne n B) r.val) →
      vjLt (f09Val cfg x) (f09Val cfg (.e m)) := fun x hx =>
    f09_vjLt_even_diff hv x (.e m) r₁ (fun r' hr' => by
        dsimp [r₁] at hr'; rw [hx r' (by omega), heStep r' (by omega), hhUp m r' (by omega),
          decide_eq_false (by omega), Bool.false_or, hkGt m r' hr', hkLeM m (Nat.le_refl _),
          hrun r'.val (by dsimp [r₁]; omega)])
      (by dsimp [r₁]; omega)
      (by rw [hx r₁ (by dsimp [r₁]; omega), hrun r₁.val (Nat.le_refl _)]
          exact f09UpperHit_lt_false hkUp (m.val + 1) (by omega) (f09NextOne n B m) _
            (fun v hv => by have := (f09NextOne_spec hv).1; omega) (by dsimp [r₁]; omega))
      (by rw [heStep r₁ (by dsimp [r₁]; omega), hhUp m r₁ (by dsimp [r₁]; omega), decide_eq_true rfl, Bool.true_or])
  refine ⟨?_, heqFO .r (fun r hr => hrB ▸ hrUp r hr),
    fun t => heqFO (.a t) (fun r hr => hrB ▸ (f09_bca_exitR_spec hv hcR hbNoS).2.2.2 t r hr)⟩
  rcases hsOpt with hsM | hsFO
  · exact f09_active_e_gt_upper hv m hmA (some m) .s (fun r hr => by rw [hsUp r hr, hsM])
      (by dsimp [f09UpperHit, upperFromAux]; simp) (by dsimp [f09UpperHit, upperFromAux]; simp)
      (fun r hr => f09UpperHit_step_above hv m r hr)
  · exact heqFO .s (fun r hr => hsFO ▸ hsUp r hr)

/-- Mixed-`r` / exit-`s` dominance helper for `init_walk` (`cToS = true`, `s = r = none`). -/
private theorem f09_init_b_lt_r {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (hcS : cfg.cToS = true)
    (hsN : cfg.sTarget = none) (hrN : cfg.rTarget = none)
    (hbR : ∀ t : Fin (2 * n), cfg.bTarget t = .r ∨ cfg.bTarget t = f09BPred t) :
    vjLt (f09Val cfg .s) (f09Val cfg .r) ∧ vjLt (f09Val cfg .c) (f09Val cfg .r) ∧
    (∀ i : Fin (2 * n), vjLt (f09Val cfg (.b i)) (f09Val cfg .r)) ∧
    (∀ i : Fin (2 * n), vjLt (f09Val cfg (f09BPred i)) (f09Val cfg .r)) := by
  obtain ⟨_, _, _, _, _, hsUp, hrUp⟩ := f09_upperBand_spec hv
  obtain ⟨_, _, _, hsMid, hrMid⟩ := f09_midBand_upperReach_false hv
  have heqSR : ∀ r : Nat, 8 * n + 8 < r → f09UpperHit cfg cfg.sTarget r = f09UpperHit cfg cfg.rTarget r :=
    fun _ _ => by rw [hsN, hrN]
  have hcEqS : ∀ r : Fin (12 * n + 11), 8 * n + 5 ≤ r.val → (f09Val cfg .c).pathSet r = (f09Val cfg .s).pathSet r :=
    fun r _ => by dsimp only [f09Val]; rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]
                  dsimp only [f09CfgEvenNode]; rw [f09_bool_ite_true hcS]
  have hcLt : vjLt (f09Val cfg .c) (f09Val cfg .r) := f09_vjLt_even_diff hv .c .r ⟨8 * n + 8, by omega⟩
    (fun r' hr' => by dsimp at hr'; rw [hcEqS r' (by omega), hsUp r' (by omega), hrUp r' (by omega), heqSR r'.val hr'])
    (by dsimp; omega)
    (by rw [hcEqS _ (by dsimp; omega), hsMid _ (by dsimp; omega) (by dsimp; omega)]
        exact decide_eq_false (by dsimp; omega))
    (by rw [hrMid _ (by dsimp; omega) (by dsimp; omega)]; exact decide_eq_true rfl)
  let P := fun (i : Fin (2 * n)) =>
    (∀ r' : Fin (12 * n + 11), 4 * n + 2 * i.val + 3 < r'.val →
      (f09Val cfg (.b i)).pathSet r' = (f09Val cfg .r).pathSet r') ∨
    ((f09Val cfg (.b i)).pathSet ⟨8 * n + 8, by omega⟩ = false ∧
      ∀ r' : Fin (12 * n + 11), 8 * n + 8 < r'.val → (f09Val cfg (.b i)).pathSet r' = (f09Val cfg .r).pathSet r')
  have hStepB : ∀ (i : Fin (2 * n)), (i.val ≠ 0 → P ⟨i.val - 1, by omega⟩) → P i := fun i hPrev => by
    have := i.isLt; have hs' : ∀ r' : Fin (12 * n + 11), 4 * n + 2 * i.val + 3 < r'.val →
        (f09Val cfg (.b i)).pathSet r' = (f09Val cfg (cfg.bTarget i)).pathSet r' := fun r' hr' => by
      dsimp only [f09Val]; rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]; rfl
    rcases hbR i with h | h; · exact Or.inl (fun r' hr' => (hs' r' hr').trans (by rw [h]))
    · by_cases hi0 : i.val = 0
      · rw [h, f09BPred_zero i hi0] at hs'
        have hF : (f09Val cfg (.b i)).pathSet ⟨8 * n + 8, by omega⟩ = false := by
          rw [hs' _ (by dsimp; omega), hcEqS _ (by dsimp; omega), hsMid _ (by dsimp; omega) (by dsimp; omega)]
          exact decide_eq_false (by dsimp; omega)
        exact Or.inr ⟨hF, fun r' hr' => (hs' r' (by omega)).trans
          (by rw [hcEqS r' (by omega), hsUp r' (by omega), hrUp r' (by omega), heqSR r'.val hr'])⟩
      · let i' : Fin (2 * n) := ⟨i.val - 1, by omega⟩; rw [h, f09BPred_succ i hi0] at hs'
        rcases hPrev hi0 with h1 | h2
        · exact Or.inl (fun r' hr' => (hs' r' hr').trans (h1 r' (by dsimp [i']; omega)))
        · exact Or.inr ⟨(hs' _ (by dsimp; omega)).trans h2.1,
            fun r' hr' => (hs' r' (by omega)).trans (h2.2 r' hr')⟩
  have hbAux : ∀ (k : Nat) (i : Fin (2 * n)), i.val ≤ k → P i := fun k => by
    induction k with
    | zero => intro i _; exact hStepB i (fun h0 => False.elim (h0 (by omega)))
    | succ _ ih => intro i _; exact hStepB i (fun _ => ih ⟨i.val - 1, by omega⟩ (by dsimp; omega))
  have hbLt : ∀ i : Fin (2 * n), vjLt (f09Val cfg (.b i)) (f09Val cfg .r) := fun i => by
    have := i.isLt; rcases hbAux (2 * n) i (Nat.le_of_lt i.isLt) with h1 | ⟨h8, hup⟩
    · exact f09_vjLt_odd_diff hv (.b i) .r ⟨4 * n + 2 * i.val + 3, by omega⟩ h1 (by dsimp; omega)
        (f09_decide_hit hv (by intro h; cases h) rfl)
        (by rw [hrMid _ (by dsimp; omega) (by dsimp; omega)]; exact decide_eq_false (by dsimp; omega))
    · exact f09_vjLt_even_diff hv (.b i) .r ⟨8 * n + 8, by omega⟩ hup (by dsimp; omega) h8
        (by rw [hrMid _ (by dsimp; omega) (by dsimp; omega)]; exact decide_eq_true rfl)
  refine ⟨f09_r_gt_s_of_upper_eq hv heqSR, hcLt, hbLt, fun i => ?_⟩
  by_cases hi0 : i.val = 0; · rw [f09BPred_zero i hi0]; exact hcLt
  · rw [f09BPred_succ i hi0]; exact hbLt _

/-- When `cfg.dTarget j = .a t₀` maximizes `.a t` (`t < 2*j + 2`), `.e j` strictly beats `.a t₀` and all `.a t`. -/
private theorem f09_e_lt_of_d_a {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (j : Fin n) (t₀ : Fin (2 * n))
    (hdj : cfg.dTarget j = .a t₀)
    (hMax : ∀ t : Fin (2 * n), t.val < 2 * j.val + 2 → t ≠ t₀ → vjLt (f09Val cfg (.a t)) (f09Val cfg (.a t₀))) :
    vjLt (f09Val cfg (.a t₀)) (f09Val cfg (.e j)) ∧
    ∀ t : Fin (2 * n), t.val < 2 * j.val + 2 → vjLt (f09Val cfg (.a t)) (f09Val cfg (.e j)) := by
  obtain ⟨hcR, hbNoS⟩ := hv.aExitR j t₀ hdj; have := j.isLt
  have heAF : f09EActive cfg j = false := by dsimp [f09EActive]; rw [hdj]
  have hlt := f09_vjLt_even_diff hv (.a t₀) (.e j) ⟨4 * j.val + 4, by omega⟩ (fun r' hr' => by
      dsimp at hr'
      rw [f09_step_odd_val hv (x := .e j) (by intro h; cases h) rfl (by dsimp [f09NodePrioVal]; omega)]
      dsimp only [f09CfgOddNode]; rw [f09_bool_ite_false heAF,
        f09_step_even_val hv (x := .d j) rfl (by dsimp [f09NodePrioVal]; omega)]; dsimp only [f09CfgEvenNode]; rw [hdj])
    (by dsimp; omega) (f09_bca_misses_e hv hcR hbNoS j heAF t₀) (f09_decide_hit hv (by intro h; cases h) rfl)
  exact ⟨hlt, fun t ht => by by_cases he : t = t₀; exact he ▸ hlt; exact vjLt_trans (hMax t ht he) hlt⟩

/-- Strict optimality of `findBitFromAux n B (n - lo₀) lo₀` against `.p` and `.g u` (`u ≥ lo₀`). -/
private theorem f09_upper_B_opt_g {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (B lo₀ : Nat)
    (hkB : ∀ u : Fin n, lo₀ ≤ u.val → cfg.kNext u = f09NextOne n B u)
    (hAct : ∀ u : Fin n, lo₀ ≤ u.val → f09Bit B u.val = true → cfg.gOn u = true ∧ f09EActive cfg u = true)
    (hIn : ∀ u : Fin n, lo₀ ≤ u.val → f09Bit B u.val = false → f09EActive cfg u = false ∨ cfg.gOn u = false) :
    let node : F09Node n := match findBitFromAux n B (n - lo₀) lo₀ with | none => .p | some w => .g w
    (node ≠ .p → vjLt (f09Val cfg .p) (f09Val cfg node)) ∧
    ∀ u : Fin n, lo₀ ≤ u.val → node ≠ .g u → vjLt (f09Val cfg (.g u)) (f09Val cfg node) := by
  have hgMiss : ∀ (u : Fin n) (y : F09Node n), lo₀ ≤ u.val → f09Bit B u.val = false →
      (∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val →
        (f09Val cfg y).pathSet r = f09UpperHit cfg (findBitFromAux n B (n - lo₀) lo₀) r.val) →
      vjLt (f09Val cfg (.g u)) (f09Val cfg y) := fun u y hu hbu hy => by
    rcases hIn u hu hbu with huAF | huGF
    · exact (f09_inactive_lt_start_fg hv B lo₀ hkB y hy u hu hbu huAF).2
    · exact f09_g_off_lt_start hv B lo₀ hkB y hy u hu hbu huGF
  cases hfind : findBitFromAux n B (n - lo₀) lo₀ with
  | none => have hnone := findBitFromAux_none n B (n - lo₀) lo₀ (Nat.le_refl _) hfind
            exact ⟨fun h => False.elim (h rfl), fun u hu _ => hgMiss u .p hu (hnone u.val hu u.isLt)
              (fun r hr => by rw [(f09_upperBand_spec hv).1 r hr, hfind])⟩
  | some w =>
      obtain ⟨hwLo, hwBit, hwZero⟩ := findBitFromAux_some n B (n - lo₀) lo₀ w hfind; have hwA := hAct w hwLo hwBit
      have hwUp : ∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val →
          (f09Val cfg (.g w)).pathSet r = f09UpperHit cfg (findBitFromAux n B (n - lo₀) lo₀) r.val := fun r hr => by
        rw [(f09_upperBand_spec hv).2.2.2.2.1 w r hwA.2 hr, f09_bool_ite_true hwA.1, hfind]
      have hB := f09_upperBest_gt hv B w hwA.2 (hkB w hwLo) (fun v hv' _ => hkB v (by omega))
      refine ⟨fun _ => hB.2.1 hwA.1, fun u hu hne => ?_⟩; have huw : u ≠ w := fun h => hne (by subst h; rfl)
      by_cases hbu : f09Bit B u.val = true
      · have hlt : w.val < u.val := Nat.lt_of_le_of_ne
          (Nat.not_lt.mp (fun h => by rw [hwZero u.val hu h] at hbu; cases hbu)) (fun h => huw (Fin.ext h.symm))
        exact (hB.2.2.2 u hlt hbu (hAct u hu hbu).2 (hkB u hu)).2 hwA.1 (hAct u hu hbu).1
      · exact hgMiss u (.g w) hu (Bool.eq_false_iff.mpr hbu) hwUp

/-- Specialization of `f09_upper_B_opt_g` to `lo₀ = 0`, phrased via `f09FirstOne n B`. -/
private theorem f09_upper_B_opt_g0 {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (B : Nat)
    (hkB : ∀ u : Fin n, cfg.kNext u = f09NextOne n B u)
    (hAct : ∀ u : Fin n, f09Bit B u.val = true → cfg.gOn u = true ∧ f09EActive cfg u = true)
    (hIn : ∀ u : Fin n, f09Bit B u.val = false → f09EActive cfg u = false ∨ cfg.gOn u = false) :
    let node : F09Node n := match f09FirstOne n B with | none => .p | some w => .g w
    (node ≠ .p → vjLt (f09Val cfg .p) (f09Val cfg node)) ∧
    ∀ u : Fin n, node ≠ .g u → vjLt (f09Val cfg (.g u)) (f09Val cfg node) := by
  have h := f09_upper_B_opt_g hv B 0 (fun u _ => hkB u) (fun u _ => hAct u) (fun u _ => hIn u)
  exact ⟨h.1, fun u => h.2 u (Nat.zero_le _)⟩

/-- Strict optimality of `f09FirstOne n B` against `.p` and `.f u` when every `0`-bit has `eActive = false`. -/
private theorem f09_upper_B_opt_s {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (B : Nat)
    (hkB : ∀ u : Fin n, cfg.kNext u = f09NextOne n B u)
    (hAct : ∀ u : Fin n, f09Bit B u.val = true → cfg.gOn u = true ∧ f09EActive cfg u = true)
    (hAF : ∀ u : Fin n, f09Bit B u.val = false → f09EActive cfg u = false) :
    let node : F09Node n := match f09FirstOne n B with | none => .p | some w => .f w
    (node ≠ .p → vjLt (f09Val cfg .p) (f09Val cfg node)) ∧
    ∀ u : Fin n, node ≠ .f u → vjLt (f09Val cfg (.f u)) (f09Val cfg node) := by
  have hfMiss : ∀ (u : Fin n) (y : F09Node n), f09Bit B u.val = false →
      (∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val →
        (f09Val cfg y).pathSet r = f09UpperHit cfg (f09FirstOne n B) r.val) →
      vjLt (f09Val cfg (.f u)) (f09Val cfg y) := fun u y hbu hy =>
    (f09_inactive_lt_start_fg hv B 0 (fun w _ => hkB w) y hy u (Nat.zero_le _) hbu (hAF u hbu)).1
  cases hfind : f09FirstOne n B with
  | none => have hnone := findBitFromAux_none n B n 0 (Nat.le_refl _) hfind
            exact ⟨fun h => False.elim (h rfl), fun u _ => hfMiss u .p (hnone u.val (Nat.zero_le _) u.isLt)
              (fun r hr => by rw [(f09_upperBand_spec hv).1 r hr, hfind])⟩
  | some w =>
      obtain ⟨_, hwBit, hwZero⟩ := findBitFromAux_some n B n 0 w hfind; have hwA := hAct w hwBit
      have hwUp : ∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val →
          (f09Val cfg (.f w)).pathSet r = f09UpperHit cfg (f09FirstOne n B) r.val := fun r hr => by
        rw [f09_f_upperBand_spec hv w hwA.2 r hr, hfind]
      have hB := f09_upperBest_gt hv B w hwA.2 (hkB w) (fun v _ _ => hkB v)
      refine ⟨fun _ => hB.1, fun u hne => ?_⟩; have huw : u ≠ w := fun h => hne (by subst h; rfl)
      by_cases hbu : f09Bit B u.val = true
      · have hlt : w.val < u.val := Nat.lt_of_le_of_ne
          (Nat.not_lt.mp (fun h => by rw [hwZero u.val (Nat.zero_le _) h] at hbu; cases hbu))
          (fun h => huw (Fin.ext h.symm))
        exact (hB.2.2.2 u hlt hbu (hAct u hbu).2 (hkB u)).1
      · exact hfMiss u (.f w) (Bool.eq_false_iff.mpr hbu) hwUp

/-- `collect_reset` `c` / `b i` (`< .s`) helper valid both at `cut₀ = 0` and `cut₀ = 2*n + i`. -/
private theorem f09_collect_reset_cb_lt_s {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (B : Nat) (m : Fin n)
    (hsT : cfg.sTarget = some m) (hmF : f09Bit B m.val = false)
    (hlo : ∀ u : Fin n, u.val < m.val → f09Bit B u.val = true) (hkB : ∀ u : Fin n, cfg.kNext u = f09NextOne n B u)
    (hrB : cfg.rTarget = f09FirstOne n B) (hcR : cfg.cToS = false) :
    vjLt (f09Val cfg .r) (f09Val cfg .s) ∧ vjLt (f09Val cfg .c) (f09Val cfg .s) ∧
    ∀ i : Fin (2 * n), ((∀ t : Fin (2 * n), cfg.bTarget t ≠ .s) ∨
      (i.val ≠ 0 → cfg.bTarget ⟨i.val - 1, by omega⟩ = .s)) →
      vjLt (f09Val cfg (f09BPred i)) (f09Val cfg .s) := by
  have hmLt := m.isLt; obtain ⟨_, _, _, _, _, hsUp, hrUp⟩ := f09_upperBand_spec hv
  obtain ⟨_, _, _, hsMid, _⟩ := f09_midBand_upperReach_false hv
  have hkUp : ∀ a b : Fin n, cfg.kNext a = some b → a.val < b.val := fun a b h => (hv.kUp a b h).1
  have hrun : ∀ r : Nat, 8 * n + 4 * m.val + 12 ≤ r →
      f09UpperHit cfg (f09FirstOne n B) r = f09UpperHit cfg (f09NextOne n B m) r := fun r hr =>
    f09UpperHit_run_to_m hkUp B 0 m hmF (fun u _ hu => hlo ⟨u, by omega⟩ hu) (fun u _ _ => hkB u) r
      (by omega) m.val 0 rfl (Nat.le_refl _) (Nat.zero_le _)
  have heq : ∀ r : Nat, 8 * n + 4 * m.val + 12 < r → f09UpperHit cfg cfg.sTarget r = f09UpperHit cfg cfg.rTarget r :=
    fun r hr => by rw [hsT, hrB, f09UpperHit_step_above hv m r hr, hkB m, hrun r (by omega)]
  have hsAt : f09UpperHit cfg cfg.sTarget (8 * n + 4 * m.val + 12) = true := by
    rw [hsT]; dsimp [f09UpperHit, upperFromAux]; simp
  have hrF : f09UpperHit cfg cfg.rTarget (8 * n + 4 * m.val + 12) = false := by
    rw [hrB, hrun _ (Nat.le_refl _)]
    exact f09UpperHit_lt_false hkUp (m.val + 1) (by omega) (f09NextOne n B m) _
      (fun v hv => by have := (f09NextOne_spec hv).1; omega) (by omega)
  have hLtS : ∀ x : F09Node n, (∀ r' : Fin (12 * n + 11), 8 * n + 4 * m.val + 12 ≤ r'.val →
      (f09Val cfg x).pathSet r' = f09UpperHit cfg cfg.rTarget r'.val) → vjLt (f09Val cfg x) (f09Val cfg .s) :=
    fun x hx => f09_vjLt_even_diff hv x .s ⟨8 * n + 4 * m.val + 12, by omega⟩
      (fun r' hr' => by dsimp at hr'; rw [hx r' (by omega), hsUp r' (by omega), ← heq r'.val hr'])
      (by dsimp; omega) (by rw [hx _ (by dsimp; omega), hrF]) (by rw [hsUp _ (by dsimp; omega)]; exact hsAt)
  have hcEqR : ∀ r : Fin (12 * n + 11), 8 * n + 9 ≤ r.val →
      (f09Val cfg .c).pathSet r = f09UpperHit cfg cfg.rTarget r.val := fun r hr => by
    dsimp only [f09Val]; rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]
    dsimp only [f09CfgEvenNode]; rw [f09_bool_ite_false hcR]; exact hrUp r hr
  refine ⟨hLtS .r (fun r hr => hrUp r (by omega)), hLtS .c (fun r hr => hcEqR r (by omega)), fun i hBi => ?_⟩
  by_cases hi0 : i.val = 0; · rw [f09BPred_zero i hi0]; exact hLtS .c (fun r hr => hcEqR r (by omega))
  rw [f09BPred_succ i hi0]; let i' : Fin (2 * n) := ⟨i.val - 1, by omega⟩; have := i'.isLt
  rcases hBi with hno | hprev
  · exact hLtS (.b i') (fun r hr => by
      rw [(f09_bca_exitR_spec hv hcR hno).2.1 i' r (by omega)]; exact hrUp r (by omega))
  · exact f09_vjLt_odd_diff hv (.b i') .s ⟨4 * n + 2 * i'.val + 3, by omega⟩
      (fun r' hr' => by
        dsimp at hr'
        rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]; dsimp only [f09CfgEvenNode]; rw [hprev hi0])
      (by dsimp; omega) (f09_decide_hit hv (by intro h; cases h) rfl)
      (by rw [hsMid _ (by dsimp; omega) (by dsimp; omega)]; exact decide_eq_false (by dsimp; omega))

/-- `reset_walk` / `reset_final` `c` / `b i` (`< .r`) helper valid both at `cut₀ = 0` and `cut₀ = 2*n + i`. -/
private theorem f09_reset_cb_lt_r {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (hcS : cfg.cToS = true)
    (hsr : ∀ r : Nat, 8 * n + 8 < r → f09UpperHit cfg cfg.sTarget r = f09UpperHit cfg cfg.rTarget r) :
    vjLt (f09Val cfg .s) (f09Val cfg .r) ∧ vjLt (f09Val cfg .c) (f09Val cfg .r) ∧
    ∀ i : Fin (2 * n), ((∀ t : Fin (2 * n), cfg.bTarget t = .s) ∨
      (i.val ≠ 0 → cfg.bTarget ⟨i.val - 1, by omega⟩ = .r)) →
      vjLt (f09Val cfg (f09BPred i)) (f09Val cfg .r) := by
  obtain ⟨_, _, _, _, _, hsUp, hrUp⟩ := f09_upperBand_spec hv
  obtain ⟨_, _, _, hsMid, hrMid⟩ := f09_midBand_upperReach_false hv
  have hLtR : ∀ x : F09Node n, (∀ r : Fin (12 * n + 11), 8 * n + 7 ≤ r.val →
      (f09Val cfg x).pathSet r = (f09Val cfg .s).pathSet r) → vjLt (f09Val cfg x) (f09Val cfg .r) :=
    fun x hx => f09_vjLt_even_diff hv x .r ⟨8 * n + 8, by omega⟩
      (fun r' hr' => by dsimp at hr'; rw [hx r' (by omega), hsUp r' (by omega), hrUp r' (by omega), hsr r'.val hr'])
      (by dsimp; omega)
      (by rw [hx _ (by dsimp; omega), hsMid _ (by dsimp; omega) (by dsimp; omega)]
          exact decide_eq_false (by dsimp; omega))
      (by rw [hrMid _ (by dsimp; omega) (by dsimp; omega)]; exact decide_eq_true rfl)
  have hcEqS : ∀ r : Fin (12 * n + 11), 8 * n + 7 ≤ r.val →
      (f09Val cfg .c).pathSet r = (f09Val cfg .s).pathSet r := fun r _ => by
    dsimp only [f09Val]; rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]
    dsimp only [f09CfgEvenNode]; rw [f09_bool_ite_true hcS]
  refine ⟨f09_r_gt_s_of_upper_eq hv hsr, hLtR .c hcEqS, fun i hBi => ?_⟩
  by_cases hi0 : i.val = 0; · rw [f09BPred_zero i hi0]; exact hLtR .c hcEqS
  rw [f09BPred_succ i hi0]; let i' : Fin (2 * n) := ⟨i.val - 1, by omega⟩; have := i'.isLt
  rcases hBi with hS | hR
  · exact hLtR (.b i') ((f09_bca_exitS_spec hv hcS (fun t => Or.inl (hS t))).2.1 i')
  · exact f09_vjLt_odd_diff hv (.b i') .r ⟨4 * n + 2 * i'.val + 3, by omega⟩
      (fun r' hr' => by
        dsimp at hr'
        rw [f09_step_even_val hv rfl (by dsimp [f09NodePrioVal]; omega)]; dsimp only [f09CfgEvenNode]; rw [hR hi0])
      (by dsimp; omega) (f09_decide_hit hv (by intro h; cases h) rfl)
      (by rw [hrMid _ (by dsimp; omega) (by dsimp; omega)]; exact decide_eq_false (by dsimp; omega))

/-- Strict `walkB` optimality for `.b i` and `.d j` maximizer `.a t₀` (`K = 0, t₀ = 2j+1` or `1 ≤ K, t₀ = K-1`). -/
private theorem f09_walkB_bd_opt {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (hcR : cfg.cToS = false) (K : Nat)
    (hbLt : ∀ i : Fin (2 * n), i.val < K → cfg.bTarget i = f09BPred i)
    (hbGe : ∀ i : Fin (2 * n), K ≤ i.val → cfg.bTarget i = .r)
    (hsr : ∀ r : Nat, 8 * n + 8 < r → f09UpperHit cfg cfg.sTarget r = f09UpperHit cfg cfg.rTarget r) :
    (∀ i : Fin (2 * n), i.val ≤ K →
      vjLt (f09Val cfg .r) (f09Val cfg (f09BPred i)) ∧ vjLt (f09Val cfg .s) (f09Val cfg (f09BPred i))) ∧
    (∀ i : Fin (2 * n), K < i.val →
      vjLt (f09Val cfg .s) (f09Val cfg .r) ∧ vjLt (f09Val cfg (f09BPred i)) (f09Val cfg .r)) ∧
    (∀ (j : Fin n) (t₀ : Fin (2 * n)), t₀.val < 2 * j.val + 2 →
      (K = 0 ∧ t₀.val = 2 * j.val + 1) ∨ (1 ≤ K ∧ t₀.val = K - 1) →
      (∀ t : Fin (2 * n), t.val < 2 * j.val + 2 → t ≠ t₀ → vjLt (f09Val cfg (.a t)) (f09Val cfg (.a t₀))) ∧
      vjLt (f09Val cfg .r) (f09Val cfg (.a t₀)) ∧ vjLt (f09Val cfg .s) (f09Val cfg (.a t₀))) := by
  have hsLtR := f09_r_gt_s_of_upper_eq hv hsr; have hO := f09_walkB_order hv hcR K hbLt hbGe
  refine ⟨fun i hi => ⟨hO.1 i hi, vjLt_trans hsLtR (hO.1 i hi)⟩, fun i hi => ⟨hsLtR, hO.2.1 i hi⟩,
    fun j t₀ _ hKind => ⟨fun t _ hne => ?_, hO.2.2.1 t₀, vjLt_trans hsLtR (hO.2.2.1 t₀)⟩⟩
  have hne' : t.val ≠ t₀.val := fun h => hne (Fin.ext h)
  rcases hKind with ⟨rfl, ht₀⟩ | ⟨_, ht₀⟩
  · exact hO.2.2.2.1 t t₀ (Nat.zero_le _) (by omega)
  · by_cases hlt : t.val < t₀.val; · exact hO.2.2.2.2.1 t t₀ hlt (by omega)
    · exact hO.2.2.2.2.2.1 t₀ t (by omega) (by omega)

/-- Least `1`-bit witness existence when `f09Bit B j.val = true` (`j : Fin n`). -/
private theorem f09FirstOne_of_bit_true {n B : Nat} (j : Fin n) (hb : f09Bit B j.val = true) :
    ∃ m₀ : Fin n, f09FirstOne n B = some m₀ ∧ m₀.val ≤ j.val := by
  cases hfo : f09FirstOne n B with
  | none => exact False.elim (by
      have := findBitFromAux_none n B n 0 (Nat.le_refl _) hfo j.val (Nat.zero_le _) j.isLt; rw [hb] at this; cases this)
  | some m₀ => exact ⟨m₀, rfl, Nat.not_lt.mp (fun hlt => by
      have := (f09FirstOne_spec hfo).2 j.val hlt; rw [hb] at this; cases this)⟩

/-- Shared upper-band helper for active `m` (`walk_collect` & `collect_reset`) where `[lo₀, m)` are `1`-bits. -/
private theorem f09_collect_upper_m_opt {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (B lo₀ : Nat) (m : Fin n)
    (hlm : lo₀ ≤ m.val) (hmA : f09EActive cfg m = true) (hmF : f09Bit B m.val = false)
    (hlo : ∀ w : Fin n, w.val < m.val → f09Bit B w.val = true)
    (hkOk : ∀ w : Fin n, lo₀ ≤ w.val → cfg.kNext w = f09NextOne n B w)
    (hActLo : ∀ u : Fin n, lo₀ ≤ u.val → u.val < m.val → cfg.gOn u = true ∧ f09EActive cfg u = true)
    (hHiAct : ∀ u : Fin n, m.val < u.val → f09Bit B u.val = true → cfg.gOn u = true ∧ f09EActive cfg u = true)
    (hHiIn : ∀ u : Fin n, m.val < u.val → f09Bit B u.val = false → f09EActive cfg u = false ∧ cfg.gOn u = false) :
    ((vjLt (f09Val cfg .p) (f09Val cfg (.f m)) ∧
      ∀ u : Fin n, lo₀ ≤ u.val → (F09Node.f m ≠ F09Node.f u) → vjLt (f09Val cfg (.f u)) (f09Val cfg (.f m)))) ∧
    (cfg.gOn m = true → vjLt (f09Val cfg .p) (f09Val cfg (.g m)) ∧
      ∀ u : Fin n, lo₀ ≤ u.val → (F09Node.g m ≠ F09Node.g u) → vjLt (f09Val cfg (.g u)) (f09Val cfg (.g m))) := by
  have hso := f09_upper_some_opt hv B lo₀ m hlm hmA (hkOk m hlm) (fun u hmu _ => hkOk u (by omega))
    (fun u hu hum => by
      have hs := f09_upperHit_skip_m (fun a b h => (hv.kUp a b h).1) B m hmF hlo u hum
        (fun w hwu _ => hkOk w (by omega))
      exact Or.inr ⟨hlo u hum, (hActLo u hu hum).2, hs.1, hs.2, fun _ => (hActLo u hu hum).1⟩)
    (fun u hmu hb => ⟨(hHiAct u hmu hb).2, (hHiAct u hmu hb).1⟩)
    (fun u hmu hbuF => ⟨(hHiIn u hmu hbuF).1, hkOk u (by omega), (hHiIn u hmu hbuF).2⟩)
  refine ⟨⟨hso.1, fun u hu hne => (hso.2.2 u hu (fun h => hne (by subst h; rfl))).1⟩,
    fun hmG => ⟨hso.2.1 hmG, fun u hu hne => (hso.2.2 u hu (fun h => hne (by subst h; rfl))).2 hmG⟩⟩

/-- Shared active `.e j` helper when `rTarget = f09FirstOne n B` and `bit B j = true`. -/
private theorem f09_active_e_B_beats_sra {n : Nat} {cfg : F09Cfg n} (hv : F09CfgValid cfg) (B : Nat) (j : Fin n)
    (hdE : cfg.dTarget j = .e j) (hbj : f09Bit B j.val = true)
    (hkAll : ∀ w : Fin n, cfg.kNext w = f09NextOne n B w) (hrB : cfg.rTarget = f09FirstOne n B)
    (hsOpt : (∃ m : Fin n, m.val ≤ j.val ∧ cfg.sTarget = some m ∧ cfg.kNext m = f09NextOne n B m) ∨
      cfg.sTarget = f09FirstOne n B)
    (hcR : cfg.cToS = false) (hbNoS : ∀ t : Fin (2 * n), cfg.bTarget t ≠ .s) :
    vjLt (f09Val cfg .s) (f09Val cfg (.e j)) ∧ vjLt (f09Val cfg .r) (f09Val cfg (.e j)) ∧
    ∀ t : Fin (2 * n), vjLt (f09Val cfg (.a t)) (f09Val cfg (.e j)) := by
  obtain ⟨m₀, hm₀, hm₀Le⟩ := f09FirstOne_of_bit_true j hbj
  have hreachR := f09_upperHit_reach_bit (fun a b h => (hv.kUp a b h).1) B m₀ j hm₀Le
    (hkAll m₀) (fun u _ _ => hkAll u) (Or.inr hbj) (hkAll j)
  have hreachS : f09UpperHit cfg cfg.sTarget (8 * n + 4 * j.val + 11) = true ∧
      f09UpperHit cfg cfg.sTarget (8 * n + 4 * j.val + 12) = true ∧
      ∀ r : Nat, 8 * n + 4 * j.val + 12 < r →
        f09UpperHit cfg cfg.sTarget r = f09UpperHit cfg (cfg.kNext j) r := by
    rcases hsOpt with ⟨m, hmj, hsM, hmK⟩ | hsFO
    · rw [hsM]; exact f09_upperHit_reach_bit (fun a b h => (hv.kUp a b h).1) B m j hmj hmK
        (fun u _ _ => hkAll u) (Or.inr hbj) (hkAll j)
    · rw [hsFO, hm₀]; exact hreachR
  exact f09_active_e_beats_sra hv j hdE hreachS (by rw [hrB, hm₀]; exact hreachR) (Or.inl ⟨hcR, hbNoS⟩)

/-- Shared `switch_all` / cut optimality core for `reset_walk` and `reset_final`. -/
private theorem f09_reset_to_walk_core {n B B₁ : Nat} (hn : 1 ≤ n) (hB : B < 2 ^ n - 1) (hB1 : B₁ = B + 1)
    {cfg₂ : F09Cfg n} (hg2 : ∀ u : Fin n, cfg₂.gOn u = f09Bit B₁ u.val)
    (hk2 : ∀ u : Fin n, cfg₂.kNext u = f09NextOne n B₁ u)
    (hs2 : cfg₂.sTarget = some ⟨f09TrailingOnes B, f09TrailingOnes_lt_of_lt_pow_sub_one B n hB⟩)
    (hr2 : cfg₂.rTarget = some ⟨f09TrailingOnes B, f09TrailingOnes_lt_of_lt_pow_sub_one B n hB⟩)
    (hc2 : cfg₂.cToS = false) (hb2 : ∀ i : Fin (2 * n), cfg₂.bTarget i = .r)
    (hd2 : ∀ j : Fin n, cfg₂.dTarget j = if f09Bit B₁ j.val then .e j else .r)
    (hvAll : ∀ cut : Nat, F09CfgValid (f09PrefixCfg (f09CfgOfTag n (.resetR B)) cfg₂ cut)) :
    let cfg₁ := f09CfgOfTag n (.resetR B)
    (∀ (cut₀ : Nat) (x : F09Node n), f09NodeOwner x = false →
      (cut₀ = 0 ∨ (cut₀ = f09EvenIdx n x ∧ f09CfgEvenNode cfg₁ x ≠ f09CfgEvenNode cfg₂ x)) →
      ∀ u : Fin (10 * n + 5), (friedmann09Game n).adj (f09Encode x) u = true →
        let cfgC := f09PrefixCfg cfg₁ cfg₂ cut₀
        vjLe (evalPair (friedmann09Game n) (f09CfgToStrat cfgC) (f09BestOdd cfgC) u)
          (f09Val cfgC (f09CfgEvenNode cfg₂ x)) ∧
        (u ≠ f09Encode (f09CfgEvenNode cfg₂ x) →
          vjLt (evalPair (friedmann09Game n) (f09CfgToStrat cfgC) (f09BestOdd cfgC) u)
            (f09Val cfgC (f09CfgEvenNode cfg₂ x)))) ∧
    (∃ cut : Nat, cut < 5 * n + 3 ∧
      f09CfgEvenNode cfg₁ (f09CutNode n cut) ≠ f09CfgEvenNode cfg₂ (f09CutNode n cut)) := by
  intro cfg₁; have hmLt := f09TrailingOnes_lt_of_lt_pow_sub_one B n hB; let m : Fin n := ⟨f09TrailingOnes B, hmLt⟩
  refine ⟨fun cut₀ x hx hcut => ?_,
    ⟨4 * n, by omega, by rw [f09CutNode_c hn]; dsimp [f09CfgEvenNode, cfg₁, f09CfgOfTag]; rw [hc2]; simp⟩⟩
  have hvC := hvAll cut₀; let cfgC := f09PrefixCfg cfg₁ cfg₂ cut₀
  have hkC : ∀ u : Fin n, cfgC.kNext u = f09NextOne n B₁ u := fun u => by
    dsimp [cfgC, f09PrefixCfg, cfg₁, f09CfgOfTag]; split; exact hk2 u; rw [hB1]
  have hsC : cfgC.sTarget = some m := by
    dsimp [cfgC, f09PrefixCfg, cfg₁, f09CfgOfTag, m]; split; exact hs2; rfl
  have hrC : cfgC.rTarget = some m := by
    dsimp [cfgC, f09PrefixCfg, cfg₁, f09CfgOfTag, m]; split; exact hr2; rfl
  have hsr : ∀ r : Nat, 8 * n + 8 < r → f09UpperHit cfgC cfgC.sTarget r = f09UpperHit cfgC cfgC.rTarget r :=
    fun _ _ => by rw [hsC, hrC]
  have hfo : f09FirstOne n B₁ = some m := by rw [hB1]; exact f09FirstOne_succ n B hB
  have hBitAct : ∀ u : Fin n, f09Bit B₁ u.val = true → cfgC.gOn u = true ∧ f09EActive cfgC u = true := fun u hbu => by
    have hmu : m.val ≤ u.val := by
      by_cases hlt : u.val < m.val; rw [hB1, (f09Bit_succ_spec B u.val).1 hlt] at hbu; cases hbu; omega
    refine ⟨by dsimp [cfgC, f09PrefixCfg, cfg₁, f09CfgOfTag]; split; exact (hg2 u).trans hbu
               by_cases heq : u.val = m.val; rw [heq, decide_eq_true rfl, Bool.or_true]
               dsimp [m] at hmu heq
               rw [((f09Bit_succ_spec B u.val).2.2 (by omega)).symm.trans (hB1 ▸ hbu)]; rfl, by
      dsimp [f09EActive]
      rw [show cfgC.dTarget u = .e u by
        dsimp [cfgC, f09PrefixCfg, cfg₁, f09CfgOfTag]; split
        · rw [hd2 u, f09_bool_ite_true hbu]
        · rw [← hB1, f09_bool_ite_true hbu]]
      exact decide_eq_true rfl⟩
  have hBitIn : ∀ u : Fin n, f09Bit B₁ u.val = false → f09EActive cfgC u = false := fun u hbuF => by
    have hdOr : cfgC.dTarget u = .s ∨ cfgC.dTarget u = .r := by
      dsimp [cfgC, f09PrefixCfg, cfg₁, f09CfgOfTag]; split
      · rw [hd2 u, f09_bool_ite_false hbuF]; exact Or.inr rfl
      · rw [← hB1, f09_bool_ite_false hbuF]; exact Or.inl rfl
    rcases hdOr with hds | hdr
    · dsimp [f09EActive]; rw [hds, hsC]; by_cases hum : u.val < m.val
      · rw [hkC u, hB1, f09NextOne_succ_of_lt n B hB u hum]; simp [m]
      · simp [decide_eq_false hum]
    · dsimp [f09EActive]; rw [hdr]
  exact f09_strict_opt_adj cfgC x (f09CfgEvenNode cfg₂ x) hx
    (fun hc => by subst hc; dsimp [f09CfgEvenNode]; rw [hc2]
                  exact ⟨fun _ => f09_r_gt_s_of_upper_eq hvC hsr, fun h => False.elim (h rfl)⟩)
    (fun hs => by subst hs; dsimp [f09CfgEvenNode]; rw [hs2, ← hfo]; exact f09_upper_B_opt_s hvC B₁ hkC hBitAct hBitIn)
    (fun hr => by
      subst hr; dsimp [f09CfgEvenNode]; rw [hr2, ← hfo]
      exact f09_upper_B_opt_g0 hvC B₁ hkC hBitAct (fun u hu => Or.inl (hBitIn u hu)))
    (fun i hi => by
      subst hi
      have hlt4 : cut₀ < 4 * n := by
        have := i.isLt; rcases hcut with h0 | ⟨h, _⟩ <;> first | omega | (dsimp [f09EvenIdx] at h; omega)
      have hcS : cfgC.cToS = true := by dsimp [cfgC, f09PrefixCfg, cfg₁, f09CfgOfTag]; rw [f09_ite_neg (by omega)]
      have hcb := f09_reset_cb_lt_r hvC hcS hsr
      have hBi : (∀ t : Fin (2 * n), cfgC.bTarget t = .s) ∨
          (i.val ≠ 0 → cfgC.bTarget ⟨i.val - 1, by omega⟩ = .r) := by
        rcases hcut with h0 | ⟨h, _⟩
        · exact Or.inl (fun t' => by
            show (if 2 * n + t'.val < cut₀ then cfg₂.bTarget t' else cfg₁.bTarget t') = .s
            rw [f09_ite_neg (by omega)]; rfl)
        · exact Or.inr (fun ht0 => by
            dsimp [f09EvenIdx] at h
            show (if 2 * n + (i.val - 1) < cut₀ then cfg₂.bTarget _ else cfg₁.bTarget _) = .r
            rw [f09_ite_pos (by omega)]; exact hb2 _)
      dsimp [f09CfgEvenNode]; rw [hb2 i]
      exact ⟨fun h => False.elim (h rfl), fun _ => hcb.1, fun _ => hcb.2.2 i hBi⟩)
    (fun j hd => by
      subst hd
      have hc2j : cut₀ ≤ 2 * j.val := by
        rcases hcut with h0 | ⟨h, _⟩ <;> first | omega | (dsimp [f09EvenIdx] at h; omega)
      have hlt2n : cut₀ < 2 * n := by have := j.isLt; omega
      have hcS : cfgC.cToS = true := by dsimp [cfgC, f09PrefixCfg, cfg₁, f09CfgOfTag]; rw [f09_ite_neg (by omega)]
      have hbS : ∀ t : Fin (2 * n), cfgC.bTarget t = .s := fun t => by
        dsimp [cfgC, f09PrefixCfg, cfg₁, f09CfgOfTag]; rw [f09_ite_neg (by omega)]
      dsimp [f09CfgEvenNode]; rw [hd2 j]; by_cases hbj : f09Bit B₁ j.val = true
      · rw [f09_bool_ite_true hbj]
        have heqD : cfgC.dTarget j = .e j := by
          dsimp [cfgC, f09PrefixCfg, cfg₁, f09CfgOfTag]; rw [f09_ite_neg (by omega), ← hB1, f09_bool_ite_true hbj]
        have hreach := f09_upperHit_reach_bit (fun a b h => (hvC.kUp a b h).1) B₁ m j
          (by by_cases h : j.val < m.val; rw [hB1, (f09Bit_succ_spec B j.val).1 h] at hbj; cases hbj; omega)
          (hkC m) (fun u _ _ => hkC u) (Or.inr hbj) (hkC j)
        have ha := f09_active_e_beats_sra hvC j heqD (by rw [hsC]; exact hreach) (by rw [hrC]; exact hreach)
          (Or.inr ⟨hcS, fun t => Or.inl (hbS t)⟩)
        exact ⟨fun _ => ha.1, fun _ => ha.2.1, fun h => False.elim (h rfl), fun t _ _ => ha.2.2 t⟩
      · have hbjF := Bool.eq_false_iff.mpr hbj; rw [f09_bool_ite_false hbjF]
        have hS := f09_bca_exitS_lt_r hvC hcS (fun t => Or.inl (hbS t)) hsr
        refine ⟨fun _ => hS.1, fun h => False.elim (h rfl),
          fun _ => hS.2.2.2.2 j (hBitIn j hbjF) (Or.inl ?_), fun t _ _ => hS.2.2.2.1 t⟩
        dsimp [cfgC, f09PrefixCfg, cfg₁, f09CfgOfTag]; rw [f09_ite_neg (by omega), ← hB1, f09_bool_ite_false hbjF])
    (fun j hg => by
      subst hg; dsimp [f09CfgEvenNode]
      exact f09_g_strict_opt hvC j (cfg₂.gOn j) (fun h => (hBitAct j ((hg2 j).symm.trans h)).2)
        (fun h => hBitIn j ((hg2 j).symm.trans h)))
    (fun j hk => by
      subst hk; dsimp [f09CfgEvenNode]; rw [hk2 j]
      exact f09_upper_B_opt_g hvC B₁ (j.val + 1) (fun u _ => hkC u) (fun u _ => hBitAct u)
        (fun u _ hu => Or.inl (hBitIn u hu)))

/-- Unified prefix-cut optimality and witness theorem across all `7` `F09NextTag` edges. -/
theorem f09_nextTag_cut_spec {n : Nat} {t₁ t₂ : F09StepTag n} (hnext : F09NextTag n t₁ t₂) :
    let cfg₁ := f09CfgOfTag n t₁; let cfg₂ := f09CfgOfTag n t₂
    (∀ (cut₀ : Nat) (x : F09Node n), f09NodeOwner x = false →
      (cut₀ = 0 ∨ (cut₀ = f09EvenIdx n x ∧ f09CfgEvenNode cfg₁ x ≠ f09CfgEvenNode cfg₂ x)) →
      ∀ u : Fin (10 * n + 5), (friedmann09Game n).adj (f09Encode x) u = true →
        let cfgC := f09PrefixCfg cfg₁ cfg₂ cut₀
        vjLe (evalPair (friedmann09Game n) (f09CfgToStrat cfgC) (f09BestOdd cfgC) u)
          (f09Val cfgC (f09CfgEvenNode cfg₂ x)) ∧
        (u ≠ f09Encode (f09CfgEvenNode cfg₂ x) →
          vjLt (evalPair (friedmann09Game n) (f09CfgToStrat cfgC) (f09BestOdd cfgC) u)
            (f09Val cfgC (f09CfgEvenNode cfg₂ x)))) ∧
    (∃ cut : Nat, cut < 5 * n + 3 ∧
      f09CfgEvenNode cfg₁ (f09CutNode n cut) ≠ f09CfgEvenNode cfg₂ (f09CutNode n cut)) := by
  intro cfg₁ cfg₂; cases hnext with
  | init_walk hn =>
      refine ⟨fun cut₀ x hx hcut => ?_,
        ⟨4 * n, by omega, by rw [f09CutNode_c hn]; simp [f09CfgEvenNode, cfg₁, cfg₂, f09CfgOfTag]⟩⟩
      have hvC := f09_nextTag_prefixValid (.init_walk hn) cut₀; let cfgC := f09PrefixCfg cfg₁ cfg₂ cut₀
      have hsN : cfgC.sTarget = none := by
        dsimp [cfgC, f09PrefixCfg, cfg₁, cfg₂, f09CfgOfTag]; split; exact f09FirstOne_zero n; rfl
      have hrN : cfgC.rTarget = none := by
        dsimp [cfgC, f09PrefixCfg, cfg₁, cfg₂, f09CfgOfTag]; split; exact f09FirstOne_zero n; rfl
      have heqSR : ∀ r : Nat, 8 * n + 8 < r → f09UpperHit cfgC cfgC.sTarget r = f09UpperHit cfgC cfgC.rTarget r :=
        fun _ _ => by rw [hsN, hrN]
      have hkN : ∀ u, cfgC.kNext u = none := fun u => by
        dsimp [cfgC, f09PrefixCfg, cfg₁, cfg₂, f09CfgOfTag]; split; exact f09NextOne_zero n u; rfl
      have heAF : ∀ j : Fin n, f09EActive cfgC j = false := fun j => by
        have hdRS : cfgC.dTarget j = .r ∨ cfgC.dTarget j = .s := by
          by_cases hc : 2 * j.val < cut₀
          · rw [f09PD_hi (rfl : cfgC = f09PrefixCfg cfg₁ cfg₂ cut₀) j hc]; left
            show (if f09Bit 0 j.val then _ else _) = _
            rw [f09_bool_ite_false (f09Bit_zero _)]; exact f09_ite_neg (fun h => by have := h.2; omega) _ _
          · rw [f09PD_lo (rfl : cfgC = f09PrefixCfg cfg₁ cfg₂ cut₀) j hc]; exact Or.inr rfl
        rcases hdRS with h | h <;> simp [f09EActive, h, hsN]
      have hs2N : cfg₂.sTarget = none := f09FirstOne_zero n
      have hr2N : cfg₂.rTarget = none := f09FirstOne_zero n
      have hk2N : ∀ j, cfg₂.kNext j = none := fun j => f09NextOne_zero n j
      have hNone := f09_upper_none_opt hvC 0 0 (fun w _ => by rw [hkN w, f09NextOne_zero])
        (fun w _ => ⟨f09Bit_zero _, heAF w⟩)
      exact f09_strict_opt_adj cfgC x (f09CfgEvenNode cfg₂ x) hx
        (fun hc => by subst hc; exact ⟨fun _ => f09_r_gt_s_of_upper_eq hvC heqSR, fun h => False.elim (h rfl)⟩)
        (fun hs => by subst hs; dsimp only [f09CfgEvenNode]; rw [hs2N]
                      exact ⟨fun h => False.elim (h rfl), fun u _ => (hNone u (Nat.zero_le _)).1⟩)
        (fun hr => by subst hr; dsimp only [f09CfgEvenNode]; rw [hr2N]
                      exact ⟨fun h => False.elim (h rfl), fun u _ => (hNone u (Nat.zero_le _)).2⟩)
        (fun i hi => by
          subst hi; have hc' : cut₀ ≤ 4 * n := by
            have := i.isLt; rcases hcut with h0 | ⟨h, _⟩ <;> first | omega | (dsimp [f09EvenIdx] at h; omega)
          have hcS : cfgC.cToS = true := by
            dsimp [cfgC, f09PrefixCfg, cfg₁, cfg₂, f09CfgOfTag]; rw [f09_ite_neg (by omega)]
          have hlt := f09_init_b_lt_r hvC hcS hsN hrN (fun t => by
            dsimp [cfgC, f09PrefixCfg, cfg₁, cfg₂, f09CfgOfTag]; split; exact Or.inl rfl; exact Or.inr rfl)
          exact ⟨fun h => False.elim (h rfl), fun _ => hlt.1, fun _ => hlt.2.2.2 i⟩)
        (fun j hd => by
          subst hd
          have hc2j : cut₀ ≤ 2 * j.val := by
            rcases hcut with h0 | ⟨h, _⟩ <;> first | omega | (dsimp [f09EvenIdx] at h; omega)
          have hlt2n : cut₀ < 2 * n := by have := j.isLt; omega
          have hcS : cfgC.cToS = true := by
            dsimp [cfgC, f09PrefixCfg, cfg₁, cfg₂, f09CfgOfTag]; rw [f09_ite_neg (by omega)]
          have hS := f09_bca_exitS_lt_r hvC hcS (fun t => by
            dsimp [cfgC, f09PrefixCfg, cfg₁, cfg₂, f09CfgOfTag]; rw [f09_ite_neg (by omega)]; exact Or.inr rfl) heqSR
          have hd2j : f09CfgEvenNode cfg₂ (.d j) = .r := by
            show (if f09Bit 0 j.val then _ else _) = _
            rw [f09_bool_ite_false (f09Bit_zero _)]; exact f09_ite_neg (fun h => by have := h.2; omega) _ _
          rw [hd2j]; refine ⟨fun _ => hS.1, fun h => False.elim (h rfl),
            fun _ => hS.2.2.2.2 j (heAF j) (Or.inl ?_), fun t _ _ => hS.2.2.2.1 t⟩
          dsimp [cfgC, f09PrefixCfg, cfg₁, cfg₂, f09CfgOfTag]; rw [f09_ite_neg (by omega)])
        (fun j hg => by
          subst hg; dsimp [f09CfgEvenNode, cfg₂, f09CfgOfTag]; rw [f09_bool_ite_false (f09Bit_zero _)]
          exact ⟨fun _ => f09_g_k_gt_f hvC j (heAF j), fun h => False.elim (h rfl)⟩)
        (fun j hk => by subst hk; dsimp only [f09CfgEvenNode]; rw [hk2N j]
                        exact ⟨fun h => False.elim (h rfl), fun u _ _ => (hNone u (Nat.zero_le _)).2⟩)
  | walk_step hn B k hB hk =>
      let mVal := f09TrailingOnes B; have hmLt := f09TrailingOnes_lt_of_lt_pow_sub_one B n hB
      let m : Fin n := ⟨mVal, hmLt⟩; have hmF := (f09Bit_lt_trailingOnes B B mVal (Nat.le_refl _)).2 rfl
      have hmLt' : mVal < n := hmLt; have hk' : k < 2 * mVal + 4 := hk
      have hWit : ∃ cut : Nat, cut < 5 * n + 3 ∧
          f09CfgEvenNode cfg₁ (f09CutNode n cut) ≠ f09CfgEvenNode cfg₂ (f09CutNode n cut) := by
        by_cases hk2n : k < 2 * n
        · refine ⟨2 * n + k, by omega, ?_⟩; rw [f09CutNode_b ⟨k, hk2n⟩]
          show (if k < k then f09BPred ⟨k, hk2n⟩ else .r) ≠ (if k < k + 1 then f09BPred ⟨k, hk2n⟩ else .r)
          rw [f09_ite_neg (Nat.lt_irrefl k), f09_ite_pos (Nat.lt_succ_self k)]
          rcases f09BPred_valid ⟨k, hk2n⟩ with ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> intro h0 <;> cases h0
        · refine ⟨2 * mVal, by omega, ?_⟩; rw [f09CutNode_d m]
          show cfg₁.dTarget m ≠ cfg₂.dTarget m
          have h2 : k - 2 < 2 * n := by omega
          rw [show cfg₁.dTarget m = .a ⟨k - 2, h2⟩ from
            f09_walk_d_a (B := B) (k := k) m hmF (fun h => by have := h.2; omega) (by omega) (by omega) h2]
          by_cases he : k + 1 = 2 * mVal + 4
          · rw [show cfg₂.dTarget m = .e m from f09_walk_d_e_m (B := B) (k := k + 1) m hmF ⟨rfl, he⟩]
            intro h; cases h
          · have h3 : k + 1 - 2 < 2 * n := by omega
            rw [show cfg₂.dTarget m = .a ⟨k + 1 - 2, h3⟩ from
              f09_walk_d_a (B := B) (k := k + 1) m hmF (fun h => he h.2) (by omega) (by omega) h3]
            intro h; exact absurd (congrArg Fin.val (F09Node.a.inj h)) (by show ¬ (k - 2 = k + 1 - 2); omega)
      refine ⟨fun cut₀ x hx hcut => ?_, hWit⟩
      have hvC := f09_nextTag_prefixValid (.walk_step hn B k hB hk) cut₀; let cfgC := f09PrefixCfg cfg₁ cfg₂ cut₀
      have hC : cfgC = f09PrefixCfg cfg₁ cfg₂ cut₀ := rfl
      have hcR : cfgC.cToS = false := f09_ite_same rfl rfl
      have hsEq : cfgC.sTarget = f09FirstOne n B := f09_ite_same rfl rfl
      have hrEq : cfgC.rTarget = f09FirstOne n B := f09_ite_same rfl rfl
      have hsr : ∀ r : Nat, 8 * n + 8 < r → f09UpperHit cfgC cfgC.sTarget r = f09UpperHit cfgC cfgC.rTarget r :=
        fun _ _ => by rw [hsEq, hrEq]
      have hkB : ∀ u : Fin n, cfgC.kNext u = f09NextOne n B u := fun _ => f09_ite_same rfl rfl
      have hgB : ∀ u : Fin n, cfgC.gOn u = f09Bit B u.val := fun _ => f09_ite_same rfl rfl
      have hdE : ∀ u : Fin n, f09Bit B u.val = true → cfgC.dTarget u = .e u := fun u hbu =>
        f09_ite_same (f09_bool_ite_true hbu _ _) (f09_bool_ite_true hbu _ _)
      have hAct : ∀ u : Fin n, f09Bit B u.val = true → cfgC.gOn u = true ∧ f09EActive cfgC u = true :=
        fun u hbu => ⟨(hgB u).trans hbu, by dsimp only [f09EActive]; rw [hdE u hbu]; try exact decide_eq_true rfl⟩
      have hIn0 : cut₀ = 0 → ∀ u : Fin n, f09Bit B u.val = false → f09EActive cfgC u = false :=
        fun hc0 u hbuF => f09EActive_of_ra (by
          rw [f09PD_lo hC u (by omega)]
          exact f09_walk_d_ra (B := B) (k := k) u hbuF (fun h => by have := h.2; omega))
      have hbNoS : ∀ t : Fin (2 * n), cfgC.bTarget t ≠ .s := fun t =>
        f09Prefix_b_ne_s_of_ite (K₁ := k) (K₂ := k + 1) (cut := cut₀) t
      have hbDom : cut₀ ≤ 2 * n + k → (∀ i : Fin (2 * n), i.val < k → cfgC.bTarget i = f09BPred i) ∧
          (∀ i : Fin (2 * n), k ≤ i.val → cfgC.bTarget i = .r) := fun hcLe =>
        ⟨fun i hi => f09_ite_same (f09_ite_pos (by omega) _ _) (f09_ite_pos hi _ _),
         fun i hi => by rw [f09PB_lo hC i (by omega)]; exact f09_ite_neg (by omega) _ _⟩
      exact f09_strict_opt_adj cfgC x (f09CfgEvenNode cfg₂ x) hx
        (fun hc => by
          subst hc; exact ⟨fun _ => f09_r_gt_s_of_upper_eq hvC hsr, fun h => False.elim (h rfl)⟩)
        (fun hs => by
          subst hs; rcases hcut with h0 | ⟨_, hne⟩
          · exact f09_upper_B_opt_s hvC B hkB hAct (hIn0 h0)
          · exact False.elim (hne rfl))
        (fun hr => by
          subst hr; rcases hcut with h0 | ⟨_, hne⟩
          · exact f09_upper_B_opt_g0 hvC B hkB hAct (fun u hu => Or.inl (hIn0 h0 u hu))
          · exact False.elim (hne rfl))
        (fun i hi => by
          subst hi
          have hcLe : cut₀ ≤ 2 * n + k := by
            rcases hcut with h0 | ⟨h, hne⟩
            · omega
            · dsimp only [f09EvenIdx] at h
              by_cases hik : i.val = k
              · omega
              · exfalso; apply hne
                show (if i.val < k then f09BPred i else .r) = (if i.val < k + 1 then f09BPred i else .r)
                by_cases hlt : i.val < k
                · rw [f09_ite_pos hlt, f09_ite_pos (by omega)]
                · rw [f09_ite_neg hlt, f09_ite_neg (by omega)]
          have hBD := f09_walkB_bd_opt hvC hcR k (hbDom hcLe).1 (hbDom hcLe).2 hsr
          have hy : f09CfgEvenNode cfg₂ (.b i) = if i.val < k + 1 then f09BPred i else .r := rfl
          rw [hy]; by_cases hi' : i.val < k + 1
          · rw [f09_ite_pos hi']; have hiLe : i.val ≤ k := by omega
            exact ⟨fun _ => (hBD.1 i hiLe).1, fun _ => (hBD.1 i hiLe).2, fun h => False.elim (h rfl)⟩
          · rw [f09_ite_neg hi']; have hiGt : k < i.val := by omega
            exact ⟨fun h => False.elim (h rfl), fun _ => (hBD.2.1 i hiGt).1, fun _ => (hBD.2.1 i hiGt).2⟩)
        (fun j hd => by
          subst hd; have hjLt := j.isLt
          have hc2j : cut₀ ≤ 2 * j.val := by
            rcases hcut with h0 | ⟨h, _⟩ <;> first | omega | (dsimp only [f09EvenIdx] at h; omega)
          have hdC : cfgC.dTarget j = cfg₁.dTarget j := f09PD_lo hC j (by omega)
          by_cases hbj : f09Bit B j.val = true
          · have ha := f09_active_e_B_beats_sra hvC B j (hdE j hbj) hbj hkB hrEq (Or.inr hsEq) hcR hbNoS
            have hy : f09CfgEvenNode cfg₂ (.d j) = .e j := f09_bool_ite_true hbj _ _
            rw [hy]; exact ⟨fun _ => ha.1, fun _ => ha.2.1, fun h => False.elim (h rfl), fun t _ _ => ha.2.2 t⟩
          · have hbjF := Bool.eq_false_iff.mpr hbj
            have hcLe : cut₀ ≤ 2 * n + k := by omega
            have hbL := (hbDom hcLe).1; have hbG := (hbDom hcLe).2
            have hO := f09_walkB_order hvC hcR k hbL hbG; have hBD := f09_walkB_bd_opt hvC hcR k hbL hbG hsr
            have hmLeJ : mVal ≤ j.val := Nat.not_lt.mp (fun hlt => by
              have := (f09Bit_lt_trailingOnes B B j.val (Nat.le_refl _)).1 hlt; rw [this] at hbjF; cases hbjF)
            have heAF : f09EActive cfgC j = false := f09EActive_of_ra (by
              rw [hdC]; exact f09_walk_d_ra (B := B) (k := k) j hbjF (fun h => by have := h.2; omega))
            have hsLtR := f09_r_gt_s_of_upper_eq hvC hsr
            by_cases hme : j.val = mVal ∧ k + 1 = 2 * mVal + 4
            · have hy : f09CfgEvenNode cfg₂ (.d j) = .e j := f09_walk_d_e_m (B := B) (k := k + 1) j hbjF hme
              rw [hy]; have h2m1 : 2 * mVal + 1 < 2 * n := by omega
              have hk2 := hme.2; have hjm := hme.1
              have hdA : cfgC.dTarget j = .a ⟨2 * mVal + 1, h2m1⟩ := by
                rw [hdC]
                exact (f09_walk_d_a (B := B) (k := k) j hbjF (fun h => by have := h.2; omega) (by omega)
                  (by omega) (by omega)).trans (congrArg F09Node.a (Fin.ext (by show k - 2 = 2 * mVal + 1; omega)))
              have heA := f09_e_lt_of_d_a hvC j ⟨2 * mVal + 1, h2m1⟩ hdA (fun t ht hne => by
                have hne' : t.val ≠ 2 * mVal + 1 := fun h => hne (Fin.ext h)
                exact hO.2.2.2.2.1 t ⟨2 * mVal + 1, h2m1⟩ (by show t.val < 2 * mVal + 1; omega)
                  (by show 2 * mVal + 1 < k; omega))
              exact ⟨fun _ => vjLt_trans hsLtR (vjLt_trans (hO.2.2.1 _) heA.1),
                fun _ => vjLt_trans (hO.2.2.1 _) heA.1, fun h => False.elim (h rfl), fun t ht _ => heA.2 t ht⟩
            · have hkm : k - 1 < 2 * j.val + 2 := by
                by_cases hk24 : k + 1 = 2 * mVal + 4
                · have hmj : mVal < j.val := Nat.lt_of_le_of_ne hmLeJ (fun h => hme ⟨h.symm, hk24⟩); omega
                · omega
              obtain ⟨t₀, ht₀, hy⟩ : ∃ t₀ : Fin (2 * n),
                  ((k = 0 ∧ t₀.val = 2 * j.val + 1) ∨ (1 ≤ k ∧ t₀.val = k - 1)) ∧
                  f09CfgEvenNode cfg₂ (.d j) = .a t₀ := by
                by_cases hk0 : k = 0
                · exact ⟨⟨2 * j.val + 1, by omega⟩, Or.inl ⟨hk0, rfl⟩,
                    f09_walk_d_one (B := B) (k := k + 1) j hbjF hme (by omega)⟩
                · have hk1 : k - 1 < 2 * n := by omega
                  exact ⟨⟨k - 1, hk1⟩, Or.inr ⟨by omega, rfl⟩,
                    (f09_walk_d_a (B := B) (k := k + 1) j hbjF hme (by omega) (by omega) (by omega)).trans
                      (congrArg F09Node.a (Fin.ext (by show k + 1 - 2 = k - 1; omega)))⟩
              rw [hy]
              have ht₀Lt : t₀.val < 2 * j.val + 2 := by omega
              have hbdT := hBD.2.2 j t₀ ht₀Lt ht₀
              have heLtA : vjLt (f09Val cfgC (.e j)) (f09Val cfgC (.a t₀)) := by
                apply hO.2.2.2.2.2.2 j t₀ (by omega) heAF
                rw [hdC]
                by_cases hk0 : k = 0
                · left
                  exact show (if f09Bit B j.val then (.e j : F09Node n) else if j.val = f09TrailingOnes B ∧
                      k = 2 * f09TrailingOnes B + 4 then .e j else if k = 0 then .r else _) = _ by
                    rw [f09_bool_ite_false hbjF, f09_ite_neg (fun h => by have := h.2; omega), f09_ite_pos hk0]
                · by_cases hk1 : k = 1
                  · right
                    exact ⟨_, f09_walk_d_one (B := B) (k := k) j hbjF (fun h => by have := h.2; omega) hk1,
                      Or.inr ⟨by omega, by show k ≤ 2 * j.val + 1; omega⟩⟩
                  · right
                    exact ⟨_, f09_walk_d_a (B := B) (k := k) j hbjF (fun h => by have := h.2; omega) hk0 hk1
                      (by omega), Or.inl (by show k - 2 < t₀.val; omega)⟩
              exact ⟨fun _ => hbdT.2.2, fun _ => hbdT.2.1, fun _ => heLtA,
                fun t ht hne => hbdT.1 t ht (fun h => hne (congrArg F09Node.a h.symm))⟩)
        (fun j hg => by
          subst hg; rcases hcut with h0 | ⟨_, hne⟩
          · exact f09_g_strict_opt hvC j _ (fun h => (hAct j h).2) (fun h => hIn0 h0 j h)
          · exact False.elim (hne rfl))
        (fun j hk' => by
          subst hk'; rcases hcut with h0 | ⟨_, hne⟩
          · exact f09_upper_B_opt_g hvC B (j.val + 1) (fun u _ => hkB u) (fun u _ => hAct u)
              (fun u _ hu => Or.inl (hIn0 h0 u hu))
          · exact False.elim (hne rfl))
  | walk_collect hn B hB =>
      let mVal := f09TrailingOnes B; have hmLt := f09TrailingOnes_lt_of_lt_pow_sub_one B n hB
      let m : Fin n := ⟨mVal, hmLt⟩; have hmF := (f09Bit_lt_trailingOnes B B mVal (Nat.le_refl _)).2 rfl
      have hmV : mVal = f09TrailingOnes B := rfl; have hmLt' : mVal < n := hmLt
      have hlo : ∀ w : Fin n, w.val < mVal → f09Bit B w.val = true := fun w hw =>
        (f09Bit_lt_trailingOnes B B w.val (Nat.le_refl _)).1 hw
      have hmOr : (f09Bit B m.val || decide (m.val = f09TrailingOnes B)) = true := by
        rw [Bool.or_eq_true]; exact Or.inr (decide_eq_true rfl)
      have hWit : ∃ cut : Nat, cut < 5 * n + 3 ∧
          f09CfgEvenNode cfg₁ (f09CutNode n cut) ≠ f09CfgEvenNode cfg₂ (f09CutNode n cut) := by
        refine ⟨2 * mVal + 1, by omega, ?_⟩; rw [f09CutNode_g m]
        show (if f09Bit B m.val then F09Node.f m else .k m) ≠
          (if (f09Bit B m.val || decide (m.val = f09TrailingOnes B)) then F09Node.f m else .k m)
        rw [f09_bool_ite_false hmF, f09_bool_ite_true hmOr]; intro h; cases h
      refine ⟨fun cut₀ x hx hcut => ?_, hWit⟩
      have hvC := f09_nextTag_prefixValid (.walk_collect hn B hB) cut₀; let cfgC := f09PrefixCfg cfg₁ cfg₂ cut₀
      have hC : cfgC = f09PrefixCfg cfg₁ cfg₂ cut₀ := rfl
      have hcR : cfgC.cToS = false := f09_ite_same rfl rfl
      have hrEq : cfgC.rTarget = f09FirstOne n B := f09_ite_same rfl rfl
      have hkB : ∀ u : Fin n, cfgC.kNext u = f09NextOne n B u := fun _ => f09_ite_same rfl rfl
      have hsM : cfg₂.sTarget = some m := dite_eq_left_of_eq_true (eq_true hmLt)
      have hdm : cfgC.dTarget m = .e m :=
        f09_ite_same (f09_collect_d_e m hmOr)
          (f09_walk_d_e_m (B := B) (k := 2 * f09TrailingOnes B + 4) m hmF ⟨rfl, rfl⟩)
      have hmAct : f09EActive cfgC m = true := by
        dsimp only [f09EActive]; rw [hdm]; try exact decide_eq_true rfl
      have hBitAct : ∀ u : Fin n, f09Bit B u.val = true → cfgC.gOn u = true ∧ f09EActive cfgC u = true :=
        fun u hbu => ⟨f09_ite_same (show (f09Bit B u.val || decide (u.val = f09TrailingOnes B)) = true by
          simp [hbu]) hbu, by
          have hd : cfgC.dTarget u = .e u :=
            f09_ite_same (f09_collect_d_e u (by simp [hbu])) (f09_bool_ite_true hbu _ _)
          dsimp only [f09EActive]; rw [hd]; try exact decide_eq_true rfl⟩
      have hGtIn : ∀ u : Fin n, mVal < u.val → f09Bit B u.val = false →
          f09EActive cfgC u = false ∧ cfgC.gOn u = false := fun u hmu hbuF => by
        have hb' : (f09Bit B u.val || decide (u.val = f09TrailingOnes B)) = false := by
          rw [hbuF]; exact decide_eq_false (by omega)
        refine ⟨f09EActive_of_ra ?_, f09_ite_same hb' hbuF⟩
        by_cases hc : 2 * u.val < cut₀
        · rw [f09PD_hi hC u hc]; exact f09_collect_d_ra u hb'
        · rw [f09PD_lo hC u hc]
          exact f09_walk_d_ra (B := B) (k := 2 * f09TrailingOnes B + 4) u hbuF (fun h => by have := h.1; omega)
      have hbNoS : ∀ t : Fin (2 * n), cfgC.bTarget t ≠ .s := fun t =>
        f09Prefix_b_ne_s_of_ite (K₁ := 2 * mVal + 4) (K₂ := 2 * mVal + 5) (cut := cut₀) t
      have hbSpec : cut₀ < 4 * n → cut₀ ≤ 2 * n + (2 * mVal + 4) →
          (∀ i : Fin (2 * n), i.val < 2 * mVal + 4 → cfgC.bTarget i = f09BPred i) ∧
          (∀ i : Fin (2 * n), 2 * mVal + 4 ≤ i.val → cfgC.bTarget i = .r) ∧ cfgC.sTarget = f09FirstOne n B :=
        fun hc4 hcLe => ⟨fun i hi => f09_ite_same (f09_ite_pos (by omega) _ _) (f09_ite_pos hi _ _),
          fun i hi => by rw [f09PB_lo hC i (by omega)]; exact f09_ite_neg (by omega) _ _,
          f09_ite_neg (by omega) _ _⟩
      exact f09_strict_opt_adj cfgC x (f09CfgEvenNode cfg₂ x) hx
        (fun hc => by
          subst hc; rcases hcut with h0 | ⟨_, hne⟩
          · have hs0 : cfgC.sTarget = f09FirstOne n B := f09_ite_neg (by omega) _ _
            exact ⟨fun _ => f09_r_gt_s_of_upper_eq hvC (fun _ _ => by rw [hs0, hrEq]), fun h => False.elim (h rfl)⟩
          · exact False.elim (hne rfl))
        (fun hs => by
          subst hs
          have hy : f09CfgEvenNode cfg₂ .s = .f m := by simp only [f09CfgEvenNode, hsM]
          rw [hy]
          have h := (f09_collect_upper_m_opt hvC B 0 m (Nat.zero_le _) hmAct hmF hlo (fun w _ => hkB w)
            (fun u _ hum => hBitAct u (hlo u hum)) (fun u _ => hBitAct u) hGtIn).1
          exact ⟨fun _ => h.1, fun u hne => h.2 u (Nat.zero_le _) hne⟩)
        (fun hr => by
          subst hr; rcases hcut with h0 | ⟨_, hne⟩
          · exact f09_upper_B_opt_g0 hvC B hkB hBitAct (fun u hbuF => by
              by_cases hum : u.val = mVal
              · exact Or.inr ((f09_ite_neg (by omega) _ _).trans hbuF)
              · exact Or.inl (hGtIn u (Nat.lt_of_le_of_ne (Nat.not_lt.mp (fun hlt => by
                  rw [hlo u hlt] at hbuF; cases hbuF)) (fun h => hum h.symm)) hbuF).1)
          · exact False.elim (hne rfl))
        (fun i hi => by
          subst hi
          have hcP : cut₀ < 4 * n ∧ cut₀ ≤ 2 * n + (2 * mVal + 4) := by
            have := i.isLt
            rcases hcut with h0 | ⟨h, hne⟩
            · exact ⟨by omega, by omega⟩
            · dsimp only [f09EvenIdx] at h
              by_cases hik : i.val = 2 * mVal + 4
              · exact ⟨by omega, by omega⟩
              · exfalso; apply hne
                show (if i.val < 2 * mVal + 4 then f09BPred i else .r) =
                  (if i.val < 2 * mVal + 5 then f09BPred i else .r)
                by_cases hlt : i.val < 2 * mVal + 4
                · rw [f09_ite_pos hlt, f09_ite_pos (by omega)]
                · rw [f09_ite_neg hlt, f09_ite_neg (by omega)]
          obtain ⟨hbL, hbG, hsFO⟩ := hbSpec hcP.1 hcP.2
          have hBD := f09_walkB_bd_opt hvC hcR (2 * mVal + 4) hbL hbG (fun _ _ => by rw [hsFO, hrEq])
          have hy : f09CfgEvenNode cfg₂ (.b i) = if i.val < 2 * mVal + 5 then f09BPred i else .r := rfl
          rw [hy]; by_cases hi' : i.val < 2 * mVal + 5
          · rw [f09_ite_pos hi']; have hiLe : i.val ≤ 2 * mVal + 4 := by omega
            exact ⟨fun _ => (hBD.1 i hiLe).1, fun _ => (hBD.1 i hiLe).2, fun h => False.elim (h rfl)⟩
          · rw [f09_ite_neg hi']; have hiGt : 2 * mVal + 4 < i.val := by omega
            exact ⟨fun h => False.elim (h rfl), fun _ => (hBD.2.1 i hiGt).1, fun _ => (hBD.2.1 i hiGt).2⟩)
        (fun j hd => by
          subst hd; have hjLt := j.isLt
          have hc2j : cut₀ ≤ 2 * j.val := by
            rcases hcut with h0 | ⟨h, _⟩ <;> first | omega | (dsimp only [f09EvenIdx] at h; omega)
          have hdC : cfgC.dTarget j = cfg₁.dTarget j := f09PD_lo hC j (by omega)
          have hsFO : cfgC.sTarget = f09FirstOne n B := f09_ite_neg (by omega) _ _
          by_cases hbj : f09Bit B j.val = true
          · have hdE : cfgC.dTarget j = .e j := hdC.trans (f09_bool_ite_true hbj _ _)
            have ha := f09_active_e_B_beats_sra hvC B j hdE hbj hkB hrEq (Or.inr hsFO) hcR hbNoS
            have hy : f09CfgEvenNode cfg₂ (.d j) = .e j := f09_collect_d_e j (by simp [hbj])
            rw [hy]; exact ⟨fun _ => ha.1, fun _ => ha.2.1, fun h => False.elim (h rfl), fun t _ _ => ha.2.2 t⟩
          · have hbjF := Bool.eq_false_iff.mpr hbj
            by_cases hjm : j.val = mVal
            · have hmEqJ : m = j := Fin.ext hjm.symm
              subst hmEqJ
              have ha := f09_active_e_m_beats_sra_fo hvC B m hmAct hbjF hlo (fun w _ => hkB w) hcR hbNoS hrEq
                (Or.inr hsFO)
              have hy : f09CfgEvenNode cfg₂ (.d m) = .e m := f09_collect_d_e m hmOr
              rw [hy]; exact ⟨fun _ => ha.1, fun _ => ha.2.1, fun h => False.elim (h rfl), fun t _ _ => ha.2.2 t⟩
            · have hmLtJ : mVal < j.val := Nat.lt_of_le_of_ne
                (Nat.not_lt.mp (fun h => by rw [hlo j h] at hbjF; cases hbjF)) (fun h => hjm h.symm)
              obtain ⟨hbL, hbG, _⟩ := hbSpec (by omega) (by omega)
              have hsr : ∀ r : Nat, 8 * n + 8 < r → f09UpperHit cfgC cfgC.sTarget r = f09UpperHit cfgC cfgC.rTarget r :=
                fun _ _ => by rw [hsFO, hrEq]
              have hO := f09_walkB_order hvC hcR (2 * mVal + 4) hbL hbG
              have hBD := f09_walkB_bd_opt hvC hcR (2 * mVal + 4) hbL hbG hsr
              have h2m3 : 2 * mVal + 3 < 2 * n := by omega
              let t₀ : Fin (2 * n) := ⟨2 * mVal + 3, h2m3⟩
              have hb' : (f09Bit B j.val || decide (j.val = f09TrailingOnes B)) = false := by
                rw [hbjF]; exact decide_eq_false (by omega)
              have hy : f09CfgEvenNode cfg₂ (.d j) = .a t₀ := f09_collect_d_a j hb' h2m3
              have hbdT := hBD.2.2 j t₀ (by show 2 * mVal + 3 < 2 * j.val + 2; omega)
                (Or.inr ⟨by omega, by show 2 * mVal + 3 = 2 * mVal + 4 - 1; omega⟩)
              have hdC' : cfgC.dTarget j = .a ⟨2 * mVal + 2, by omega⟩ := hdC.trans
                ((f09_walk_d_a (B := B) (k := 2 * f09TrailingOnes B + 4) j hbjF (fun h => by have := h.1; omega)
                  (by omega) (by omega) (by omega)).trans
                  (congrArg F09Node.a (Fin.ext (by show 2 * f09TrailingOnes B + 4 - 2 = 2 * mVal + 2; omega))))
              have heLtA : vjLt (f09Val cfgC (.e j)) (f09Val cfgC (.a t₀)) :=
                hO.2.2.2.2.2.2 j t₀ (Or.inr (by show 2 * mVal + 3 < 2 * mVal + 4; omega))
                  (f09EActive_of_ra (Or.inr ⟨_, hdC'⟩))
                  (Or.inr ⟨⟨2 * mVal + 2, by omega⟩, hdC', Or.inl (by show 2 * mVal + 2 < 2 * mVal + 3; omega)⟩)
              rw [hy]
              exact ⟨fun _ => hbdT.2.2, fun _ => hbdT.2.1, fun _ => heLtA,
                fun t ht hne => hbdT.1 t ht (fun h => hne (congrArg F09Node.a h.symm))⟩)
        (fun j hg => by
          subst hg
          by_cases hjm : j.val = mVal
          · have hmEqJ : m = j := Fin.ext hjm.symm
            subst hmEqJ
            have hy : f09CfgEvenNode cfg₂ (.g m) = .f m := f09_bool_ite_true hmOr _ _
            rw [hy]; exact f09_g_strict_opt hvC m true (fun _ => hmAct) (fun h => by cases h)
          · have hgj : cfg₂.gOn j = f09Bit B j.val := by
              show (f09Bit B j.val || decide (j.val = f09TrailingOnes B)) = _
              rw [decide_eq_false (by omega : ¬ j.val = f09TrailingOnes B), Bool.or_false]
            exact f09_g_strict_opt hvC j (cfg₂.gOn j) (fun h => (hBitAct j (hgj.symm.trans h)).2)
              (fun h => (hGtIn j (Nat.lt_of_le_of_ne (Nat.not_lt.mp (fun hlt => by
                have h1 := hlo j hlt; rw [hgj, h1] at h; cases h)) (fun heq => hjm heq.symm))
                (hgj.symm.trans h)).1))
        (fun j hk' => by
          subst hk'; rcases hcut with h0 | ⟨_, hne⟩
          · exact f09_upper_B_opt_g hvC B (j.val + 1) (fun u _ => hkB u) (fun u _ => hBitAct u)
              (fun u _ hbuF => by
                by_cases hum : u.val = mVal
                · exact Or.inr ((f09_ite_neg (by omega) _ _).trans hbuF)
                · exact Or.inl (hGtIn u (Nat.lt_of_le_of_ne (Nat.not_lt.mp (fun hlt => by
                    rw [hlo u hlt] at hbuF; cases hbuF)) (fun h => hum h.symm)) hbuF).1)
          · exact False.elim (hne rfl))
  | collect_reset hn B hB =>
      let mVal := f09TrailingOnes B; have hmLt := f09TrailingOnes_lt_of_lt_pow_sub_one B n hB
      let m : Fin n := ⟨mVal, hmLt⟩; have hmF := (f09Bit_lt_trailingOnes B B mVal (Nat.le_refl _)).2 rfl
      have hmV : mVal = f09TrailingOnes B := rfl; have hmLt' : mVal < n := hmLt; have hmv2 : m.val = mVal := rfl
      have hlo : ∀ w : Fin n, w.val < mVal → f09Bit B w.val = true := fun w hw =>
        (f09Bit_lt_trailingOnes B B w.val (Nat.le_refl _)).1 hw
      have hmOr : (f09Bit B m.val || decide (m.val = f09TrailingOnes B)) = true := by
        rw [Bool.or_eq_true]; exact Or.inr (decide_eq_true rfl)
      have hWit : ∃ cut : Nat, cut < 5 * n + 3 ∧
          f09CfgEvenNode cfg₁ (f09CutNode n cut) ≠ f09CfgEvenNode cfg₂ (f09CutNode n cut) := by
        refine ⟨4 * n, by omega, ?_⟩; rw [f09CutNode_c hn]
        show (if false = true then F09Node.s else F09Node.r) ≠ (if true = true then F09Node.s else F09Node.r)
        intro h; cases h
      refine ⟨fun cut₀ x hx hcut => ?_, hWit⟩
      have hvC := f09_nextTag_prefixValid (.collect_reset hn B hB) cut₀; let cfgC := f09PrefixCfg cfg₁ cfg₂ cut₀
      have hC : cfgC = f09PrefixCfg cfg₁ cfg₂ cut₀ := rfl
      have hsM1 : cfg₁.sTarget = some m := dite_eq_left_of_eq_true (eq_true hmLt)
      have hsM2 : cfg₂.sTarget = some m := dite_eq_left_of_eq_true (eq_true hmLt)
      have hrM2 : cfg₂.rTarget = some m := dite_eq_left_of_eq_true (eq_true hmLt)
      have hsEq : cfgC.sTarget = some m := f09_ite_same hsM2 hsM1
      have hgEq : ∀ u : Fin n, cfgC.gOn u = (f09Bit B u.val || decide (u.val = f09TrailingOnes B)) :=
        fun _ => f09_ite_same rfl rfl
      have hkNotM : ∀ u : Fin n, u.val < mVal → f09NextOne n B u ≠ some m := fun u _ h =>
        Bool.noConfusion ((f09NextOne_spec h).2.1.symm.trans hmF)
      have hdm : cfgC.dTarget m = .e m :=
        f09_ite_same (f09_bool_ite_true ((f09Bit_succ_spec B m.val).2.1 rfl) _ _) (f09_collect_d_e m hmOr)
      have hmAct : f09EActive cfgC m = true := by
        dsimp only [f09EActive]; rw [hdm]; try exact decide_eq_true rfl
      have hBitActHi : ∀ u : Fin n, mVal < u.val → f09Bit B u.val = true →
          cfgC.gOn u = true ∧ f09EActive cfgC u = true := fun u hmu hbu => by
        have hd : cfgC.dTarget u = .e u :=
          f09_ite_same (f09_bool_ite_true (((f09Bit_succ_spec B u.val).2.2 hmu).trans hbu) _ _)
            (f09_collect_d_e u (by simp [hbu]))
        refine ⟨(hgEq u).trans (by simp [hbu]), ?_⟩
        dsimp only [f09EActive]; rw [hd]; try exact decide_eq_true rfl
      have hGtIn : ∀ u : Fin n, mVal < u.val → f09Bit B u.val = false →
          f09EActive cfgC u = false ∧ cfgC.gOn u = false := fun u hmu hbuF => by
        have hb' : (f09Bit B u.val || decide (u.val = f09TrailingOnes B)) = false := by
          rw [hbuF]; exact decide_eq_false (by omega)
        refine ⟨?_, (hgEq u).trans hb'⟩
        by_cases hcu : 2 * u.val < cut₀
        · have hdS : cfgC.dTarget u = .s := (f09PD_hi hC u hcu).trans
            (f09_bool_ite_false (((f09Bit_succ_spec B u.val).2.2 hmu).trans hbuF) _ _)
          have hlt : ¬ u.val < m.val := by omega
          dsimp only [f09EActive]; rw [hdS, hsEq]; simp [hlt]
        · exact f09EActive_of_ra (by rw [f09PD_lo hC u hcu]; exact f09_collect_d_ra u hb')
      have hActLo : ∀ u : Fin n, u.val < mVal → ¬ (4 * n + 3 + u.val < cut₀) →
          cfgC.gOn u = true ∧ f09EActive cfgC u = true := fun u hum hcu => by
        refine ⟨(hgEq u).trans (by simp [hlo u hum]), ?_⟩
        by_cases hcU : 2 * u.val < cut₀
        · have hdS : cfgC.dTarget u = .s :=
            (f09PD_hi hC u hcU).trans (f09_bool_ite_false ((f09Bit_succ_spec B u.val).1 hum) _ _)
          have hkU : cfgC.kNext u = f09NextOne n B u := f09PK_lo hC u hcu
          have hlt : u.val < m.val := by omega
          dsimp only [f09EActive]; rw [hdS, hsEq, hkU]; simp [hlt, hkNotM u hum]
        · have hdE : cfgC.dTarget u = .e u := (f09PD_lo hC u hcU).trans (f09_collect_d_e u (by simp [hlo u hum]))
          dsimp only [f09EActive]; rw [hdE]; try exact decide_eq_true rfl
      have hkC4 : cut₀ ≤ 4 * n + 2 → ∀ u : Fin n, cfgC.kNext u = f09NextOne n B u := fun hc u =>
        f09PK_lo hC u (by omega)
      have hbNoS0 : cut₀ ≤ 2 * n → ∀ t : Fin (2 * n), cfgC.bTarget t ≠ .s := fun hc t => by
        rw [f09PB_lo hC t (by omega)]
        show (if t.val < 2 * f09TrailingOnes B + 5 then f09BPred t else .r) ≠ .s
        split
        · exact f09BPred_ne_s t
        · intro h; cases h
      have hCB_s := fun (hcLe : cut₀ ≤ 4 * n) =>
        f09_collect_reset_cb_lt_s hvC B m hsEq hmF hlo (hkC4 (by omega))
          (f09_ite_neg (by omega) _ _ : cfgC.rTarget = f09FirstOne n B)
          (f09_ite_neg (by omega) _ _ : cfgC.cToS = false)
      exact f09_strict_opt_adj cfgC x (f09CfgEvenNode cfg₂ x) hx
        (fun hc => by
          subst hc
          have hcLe : cut₀ ≤ 4 * n := by
            rcases hcut with h0 | ⟨h, _⟩ <;> first | omega | (dsimp only [f09EvenIdx] at h; omega)
          exact ⟨fun h => False.elim (h rfl), fun _ => (hCB_s hcLe).1⟩)
        (fun hs => by
          subst hs; rcases hcut with h0 | ⟨_, hne⟩
          · have hy : f09CfgEvenNode cfg₂ .s = .f m := by
              show (match cfg₂.sTarget with | none => F09Node.p | some u => .f u) = _; rw [hsM2]
            rw [hy]
            have h := (f09_collect_upper_m_opt hvC B 0 m (Nat.zero_le _) hmAct hmF hlo
              (fun w _ => hkC4 (by omega) w) (fun u _ hum => hActLo u hum (by omega)) hBitActHi hGtIn).1
            exact ⟨fun _ => h.1, fun u hne => h.2 u (Nat.zero_le _) hne⟩
          · exact False.elim (hne (by
              show (match cfg₁.sTarget with | none => F09Node.p | some u => .f u) =
                (match cfg₂.sTarget with | none => F09Node.p | some u => .f u)
              rw [hsM1, hsM2])))
        (fun hr => by
          subst hr
          have hcLe : cut₀ ≤ 4 * n + 2 := by
            rcases hcut with h0 | ⟨h, _⟩ <;> first | omega | (dsimp only [f09EvenIdx] at h; omega)
          have hy : f09CfgEvenNode cfg₂ .r = .g m := by
            show (match cfg₂.rTarget with | none => F09Node.p | some u => .g u) = _; rw [hrM2]
          rw [hy]
          have h := (f09_collect_upper_m_opt hvC B 0 m (Nat.zero_le _) hmAct hmF hlo
            (fun w _ => hkC4 hcLe w) (fun u _ hum => hActLo u hum (by omega)) hBitActHi hGtIn).2
            ((hgEq m).trans hmOr)
          exact ⟨fun _ => h.1, fun u hne => h.2 u (Nat.zero_le _) hne⟩)
        (fun i hi => by
          subst hi
          have hcLe : cut₀ ≤ 4 * n := by
            have := i.isLt
            rcases hcut with h0 | ⟨h, _⟩ <;> first | omega | (dsimp only [f09EvenIdx] at h; omega)
          have hcb := hCB_s hcLe
          have hBi : (∀ t : Fin (2 * n), cfgC.bTarget t ≠ .s) ∨
              (i.val ≠ 0 → cfgC.bTarget ⟨i.val - 1, by omega⟩ = .s) := by
            rcases hcut with h0 | ⟨h, _⟩
            · exact Or.inl (hbNoS0 (by omega))
            · dsimp only [f09EvenIdx] at h
              exact Or.inr (fun hi0 => by
                rw [f09PB_hi hC ⟨i.val - 1, by omega⟩ (by show 2 * n + (i.val - 1) < cut₀; omega)]; rfl)
          have hy : f09CfgEvenNode cfg₂ (.b i) = .s := rfl
          rw [hy]; exact ⟨fun _ => hcb.1, fun h => False.elim (h rfl), fun _ => hcb.2.2 i hBi⟩)
        (fun j hd => by
          subst hd; have hjLt := j.isLt
          have hc2j : cut₀ ≤ 2 * j.val := by
            rcases hcut with h0 | ⟨h, _⟩ <;> first | omega | (dsimp only [f09EvenIdx] at h; omega)
          have hdC : cfgC.dTarget j = cfg₁.dTarget j := f09PD_lo hC j (by omega)
          have hkAll := hkC4 (by omega)
          have hrFO : cfgC.rTarget = f09FirstOne n B := f09_ite_neg (by omega) _ _
          have hcR : cfgC.cToS = false := f09_ite_neg (by omega) _ _
          have hbNoS := hbNoS0 (by omega)
          by_cases hjm : j.val = mVal
          · have hmEqJ : m = j := Fin.ext hjm.symm
            subst hmEqJ
            have ha := f09_active_e_m_beats_sra_fo hvC B m hmAct hmF hlo (fun w _ => hkAll w) hcR hbNoS hrFO
              (Or.inl hsEq)
            have hy : f09CfgEvenNode cfg₂ (.d m) = .e m := f09_bool_ite_true ((f09Bit_succ_spec B m.val).2.1 rfl) _ _
            rw [hy]; exact ⟨fun _ => ha.1, fun _ => ha.2.1, fun h => False.elim (h rfl), fun t _ _ => ha.2.2 t⟩
          · by_cases hb1 : f09Bit (B + 1) j.val = true
            · have hmj : mVal < j.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp (fun hlt => by
                rw [(f09Bit_succ_spec B j.val).1 hlt] at hb1; cases hb1)) (fun h => hjm h.symm)
              have hbj : f09Bit B j.val = true := ((f09Bit_succ_spec B j.val).2.2 hmj).symm.trans hb1
              have hdE : cfgC.dTarget j = .e j := hdC.trans (f09_collect_d_e j (by simp [hbj]))
              have ha := f09_active_e_B_beats_sra hvC B j hdE hbj hkAll hrFO
                (Or.inl ⟨m, Nat.le_of_lt hmj, hsEq, hkAll m⟩) hcR hbNoS
              have hy : f09CfgEvenNode cfg₂ (.d j) = .e j := f09_bool_ite_true hb1 _ _
              rw [hy]; exact ⟨fun _ => ha.1, fun _ => ha.2.1, fun h => False.elim (h rfl), fun t _ _ => ha.2.2 t⟩
            · have hb1F := Bool.eq_false_iff.mpr hb1
              have hCS := f09_collect_s_lt hvC B m hsEq hmF hlo hkAll hrFO hcR hbNoS
              have hy : f09CfgEvenNode cfg₂ (.d j) = .s := f09_bool_ite_false hb1F _ _
              rw [hy]
              refine ⟨fun h => False.elim (h rfl), fun _ => hCS.1, fun _ => ?_, fun t _ _ => hCS.2.2.1 t⟩
              by_cases hjmLt : j.val < mVal
              · exact hCS.2.2.2.1 j hjmLt (hActLo j hjmLt (by omega)).2
              · have hmj : mVal < j.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp hjmLt) (fun h => hjm h.symm)
                have hbjF : f09Bit B j.val = false := ((f09Bit_succ_spec B j.val).2.2 hmj).symm.trans hb1F
                have hb' : (f09Bit B j.val || decide (j.val = f09TrailingOnes B)) = false := by
                  rw [hbjF]; exact decide_eq_false (by omega)
                exact hCS.2.2.2.2 j (hGtIn j hmj hbjF).1 (by rw [hdC]; exact f09_collect_d_ra j hb'))
        (fun j hg => by
          subst hg
          have hcLe : cut₀ ≤ 2 * j.val + 1 := by
            rcases hcut with h0 | ⟨h, _⟩ <;> first | omega | (dsimp only [f09EvenIdx] at h; omega)
          have hjLt := j.isLt
          exact f09_g_strict_opt hvC j (cfg₂.gOn j)
            (fun h => by
              rcases Nat.lt_trichotomy j.val mVal with h1 | h2 | h3
              · exact (hActLo j h1 (by omega)).2
              · have hmEqJ : m = j := Fin.ext h2.symm
                subst hmEqJ; exact hmAct
              · have h' : (f09Bit B j.val || decide (j.val = f09TrailingOnes B)) = true := h
                have hbj : f09Bit B j.val = true := by
                  cases hb : f09Bit B j.val
                  · rw [hb] at h'; exact absurd (of_decide_eq_true h') (by omega)
                  · rfl
                exact (hBitActHi j h3 hbj).2)
            (fun h => by
              have h' : (f09Bit B j.val || decide (j.val = f09TrailingOnes B)) = false := h
              have hb0 : f09Bit B j.val = false := by
                cases hb : f09Bit B j.val
                · rfl
                · rw [hb] at h'; cases h'
              have hd0 : decide (j.val = f09TrailingOnes B) = false := by rw [hb0] at h'; exact h'
              have hjne : ¬ j.val = f09TrailingOnes B := of_decide_eq_false hd0
              exact (hGtIn j (Nat.lt_of_le_of_ne (Nat.not_lt.mp (fun h1 => by rw [hlo j h1] at hb0; cases hb0))
                (fun he => hjne (he.symm.trans hmV))) hb0).1))
        (fun j hk' => by
          subst hk'
          have hcK : cut₀ ≤ 4 * n + 3 + j.val := by
            rcases hcut with h0 | ⟨h, _⟩ <;> first | omega | (dsimp only [f09EvenIdx] at h; omega)
          by_cases hjm : j.val < mVal
          · have hkOk : ∀ w : Fin n, j.val + 1 ≤ w.val → cfgC.kNext w = f09NextOne n B w := fun w hw => by
              by_cases hwm : mVal ≤ w.val
              · exact f09_ite_same (f09NextOne_succ_of_ge n B w hwm) rfl
              · rw [f09PK_lo hC w (by omega)]; rfl
            have hk2 : cfg₂.kNext j = some m := f09NextOne_succ_of_lt n B hB j hjm
            have hy : f09CfgEvenNode cfg₂ (.k j) = .g m := by
              show (match cfg₂.kNext j with | none => F09Node.p | some u => .g u) = _; rw [hk2]
            rw [hy]
            have h := (f09_collect_upper_m_opt hvC B (j.val + 1) m hjm hmAct hmF hlo hkOk
              (fun u hu hum => hActLo u hum (by omega)) hBitActHi hGtIn).2 ((hgEq m).trans hmOr)
            exact ⟨fun _ => h.1, fun u hu hne => h.2 u hu hne⟩
          · have hmj : mVal ≤ j.val := Nat.not_lt.mp hjm
            have hyEq : f09CfgEvenNode cfg₂ (.k j) = f09CfgEvenNode cfg₁ (.k j) := by
              show (match f09NextOne n (B + 1) j with | none => F09Node.p | some u => .g u) =
                (match f09NextOne n B j with | none => F09Node.p | some u => .g u)
              rw [f09NextOne_succ_of_ge n B j hmj]
            rcases hcut with h0 | ⟨_, hne⟩
            · rw [hyEq]
              exact f09_upper_B_opt_g hvC B (j.val + 1) (fun u _ => hkC4 (by omega) u)
                (fun u hu hbu => hBitActHi u (by omega) hbu) (fun u hu hbuF => Or.inl (hGtIn u (by omega) hbuF).1)
            · exact False.elim (hne hyEq.symm))
  | reset_walk hn B hB =>
      exact f09_reset_to_walk_core (B := B) (B₁ := B + 1) (cfg₂ := f09CfgOfTag n (.walk (B + 1) 0)) hn (by omega)
        rfl (fun _ => rfl) (fun _ => rfl)
        (f09FirstOne_succ n B (by omega)) (f09FirstOne_succ n B (by omega)) rfl
        (fun i => f09_ite_neg (Nat.not_lt_zero i.val) (f09BPred i) .r) (fun j => f09_walk0_d j)
        (fun cut => f09_nextTag_prefixValid (.reset_walk hn B hB) cut)
  | reset_final hn =>
      have hpow : 2 ≤ 2 ^ n := by induction hn with | refl => decide | step _ ih => rw [Nat.pow_succ]; omega
      have h21 : 2 ^ n - 2 + 1 = 2 ^ n - 1 := by omega
      have hAll1 : ∀ u : Fin n, f09Bit (2 ^ n - 1) u.val = true := fun u => by
        have := (f09Bit_lt_trailingOnes (2 ^ n - 1) (2 ^ n - 1) u.val (Nat.le_refl _)).1
        rw [f09TrailingOnes_pow_sub_one] at this; exact this u.isLt
      have hfo : f09FirstOne n (2 ^ n - 1) =
          some ⟨f09TrailingOnes (2 ^ n - 2), f09TrailingOnes_lt_of_lt_pow_sub_one (2 ^ n - 2) n (by omega)⟩ := by
        have := f09FirstOne_succ n (2 ^ n - 2) (by omega); rwa [h21] at this
      exact f09_reset_to_walk_core (B := 2 ^ n - 2) (B₁ := 2 ^ n - 1) (cfg₂ := f09CfgOfTag n (.finalWalk 0)) hn
        (by omega) h21.symm
        (fun u => (hAll1 u).symm) (fun _ => rfl) hfo hfo rfl
        (fun i => f09_ite_neg (Nat.not_lt_zero i.val) (f09BPred i) .r)
        (fun u => (f09_bool_ite_true (hAll1 u) _ _).symm)
        (fun cut => f09_nextTag_prefixValid (.reset_final hn) cut)
  | final_step hn k hk =>
      let B := 2 ^ n - 1
      have hAll1 : ∀ u : Fin n, f09Bit B u.val = true := fun u => by
        have := (f09Bit_lt_trailingOnes B B u.val (Nat.le_refl _)).1
        rw [f09TrailingOnes_pow_sub_one] at this; exact this u.isLt
      have hfo : f09FirstOne n B = some ⟨0, hn⟩ := f09FirstOne_all_ones n hn
      have hWit : ∃ cut : Nat, cut < 5 * n + 3 ∧
          f09CfgEvenNode cfg₁ (f09CutNode n cut) ≠ f09CfgEvenNode cfg₂ (f09CutNode n cut) := by
        refine ⟨2 * n + k, by omega, ?_⟩; rw [f09CutNode_b ⟨k, hk⟩]
        dsimp [f09CfgEvenNode, cfg₁, cfg₂, f09CfgOfTag]; rw [f09_ite_neg (by omega), f09_ite_pos (by omega)]
        rcases f09BPred_valid ⟨k, hk⟩ with ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> intro h0 <;> cases h0
      refine ⟨fun cut₀ x hx hcut => ?_, hWit⟩
      have hvC := f09_nextTag_prefixValid (.final_step hn k hk) cut₀; let cfgC := f09PrefixCfg cfg₁ cfg₂ cut₀
      have hAct : ∀ u : Fin n, f09EActive cfgC u = true ∧ cfgC.gOn u = true := fun u =>
        ⟨by dsimp [f09EActive]
            rw [show cfgC.dTarget u = .e u by dsimp [cfgC, f09PrefixCfg, cfg₁, cfg₂, f09CfgOfTag]; split <;> rfl]
            exact decide_eq_true rfl, by dsimp [cfgC, f09PrefixCfg, cfg₁, cfg₂, f09CfgOfTag]; split <;> rfl⟩
      have hkB : ∀ u : Fin n, cfgC.kNext u = f09NextOne n B u := fun u => by
        dsimp [cfgC, f09PrefixCfg, cfg₁, cfg₂, f09CfgOfTag]; split <;> rfl
      have hsEq : cfgC.sTarget = f09FirstOne n B := f09_ite_same rfl rfl
      have hrEq : cfgC.rTarget = f09FirstOne n B := f09_ite_same rfl rfl
      have hcR : cfgC.cToS = false := by dsimp [cfgC, f09PrefixCfg, cfg₁, cfg₂, f09CfgOfTag]; split <;> rfl
      have hsr : ∀ r : Nat, 8 * n + 8 < r → f09UpperHit cfgC cfgC.sTarget r = f09UpperHit cfgC cfgC.rTarget r :=
        fun _ _ => by rw [hsEq, hrEq]
      exact f09_strict_opt_adj cfgC x (f09CfgEvenNode cfg₂ x) hx
        (fun hc => by subst hc; exact ⟨fun _ => f09_r_gt_s_of_upper_eq hvC hsr, fun h => False.elim (h rfl)⟩)
        (fun hs => by subst hs; dsimp [f09CfgEvenNode, cfg₂, f09CfgOfTag]
                      exact f09_upper_B_opt_s hvC B hkB (fun u _ => ⟨(hAct u).2, (hAct u).1⟩)
                        (fun u hbuF => by rw [hAll1 u] at hbuF; cases hbuF))
        (fun hr => by subst hr; dsimp [f09CfgEvenNode, cfg₂, f09CfgOfTag]
                      exact f09_upper_B_opt_g0 hvC B hkB (fun u _ => ⟨(hAct u).2, (hAct u).1⟩)
                        (fun u hbuF => by rw [hAll1 u] at hbuF; cases hbuF))
        (fun i hi => by
          subst hi; have hcLe : cut₀ ≤ 2 * n + k := by
            rcases hcut with rfl | ⟨rfl, hne⟩; exact Nat.zero_le _
            by_cases hik : i.val = k; dsimp [f09EvenIdx]; omega
            exfalso; apply hne; dsimp [f09CfgEvenNode, cfg₁, cfg₂, f09CfgOfTag]
            by_cases hlt : i.val < k
            · rw [f09_ite_pos hlt, f09_ite_pos (by omega)]
            · rw [f09_ite_neg hlt, f09_ite_neg (by omega)]
          have hBD := f09_walkB_bd_opt hvC hcR k
            (fun t ht => f09_ite_same (f09_ite_pos (by omega) _ _) (f09_ite_pos ht _ _))
            (fun t ht => by
              dsimp [cfgC, f09PrefixCfg, cfg₁, cfg₂, f09CfgOfTag]
              rw [f09_ite_neg (by omega), f09_ite_neg (by omega)]) hsr
          dsimp only [f09CfgEvenNode, cfg₂, f09CfgOfTag]; by_cases hi' : i.val < k + 1
          · rw [f09_ite_pos hi']; have hiLe : i.val ≤ k := by omega
            exact ⟨fun _ => (hBD.1 i hiLe).1, fun _ => (hBD.1 i hiLe).2, fun h => False.elim (h rfl)⟩
          · rw [f09_ite_neg hi']; have hiGt : k < i.val := by omega
            exact ⟨fun h => False.elim (h rfl), fun _ => (hBD.2.1 i hiGt).1, fun _ => (hBD.2.1 i hiGt).2⟩)
        (fun j hd => by
          subst hd
          have hdE : cfgC.dTarget j = .e j := by dsimp [cfgC, f09PrefixCfg, cfg₁, cfg₂, f09CfgOfTag]; split <;> rfl
          have ha := f09_active_e_B_beats_sra hvC B j hdE (hAll1 j) hkB hrEq (Or.inr hsEq) hcR
            (fun t => f09Prefix_b_ne_s_of_ite t)
          exact ⟨fun _ => ha.1, fun _ => ha.2.1, fun h => False.elim (h rfl), fun t _ _ => ha.2.2 t⟩)
        (fun j hg => by subst hg; exact f09_g_strict_opt hvC j true (fun _ => (hAct j).1) (fun h => by cases h))
        (fun j hk' => by subst hk'; dsimp [f09CfgEvenNode, cfg₂, f09CfgOfTag]
                         exact f09_upper_B_opt_g hvC B (j.val + 1) (fun u _ => hkB u)
                           (fun u _ _ => ⟨(hAct u).2, (hAct u).1⟩)
                           (fun u _ hbuF => by rw [hAll1 u] at hbuF; cases hbuF))

/-- Every `F09NextTag n t₁ t₂` transition induces a valid `IsSwitchAllStep` step. -/
theorem f09_nextTag_switchAllStep {n : Nat} {t₁ t₂ : F09StepTag n} (hnext : F09NextTag n t₁ t₂) :
    IsSwitchAllStep (friedmann09Game n) (f09CfgToStrat (f09CfgOfTag n t₁)) (f09CfgToStrat (f09CfgOfTag n t₂)) := by
  obtain ⟨hOpt, cut, hcut, hdiff⟩ := f09_nextTag_cut_spec hnext
  have hv₁ := f09_nextTag_prefixValid hnext 0; rw [f09PrefixCfg_zero] at hv₁
  have hv₂ := f09_nextTag_prefixValid hnext (5 * n + 3); rw [f09PrefixCfg_full] at hv₂
  refine ⟨f09Cfg_even_valid hv₂, f09BestOdd (f09CfgOfTag n t₁), f09_cfg_bestOddResponse hv₁, fun v hown => ?_, ?_⟩
  · have hxOwn : f09NodeOwner (f09Decode v) = false := by rw [← f09_encode_owner, f09Encode_decode]; exact hown
    have hCutV := hOpt 0 (f09Decode v) hxOwn (Or.inl rfl)
    simp only [f09PrefixCfg_zero] at hCutV
    have hV₂ : f09CfgToStrat (f09CfgOfTag n t₂) v = f09Encode (f09CfgEvenNode (f09CfgOfTag n t₂) (f09Decode v)) := rfl
    refine ⟨fun u hadj => ?_, fun hle => ?_⟩
    · rw [hV₂]; exact (hCutV u (by rw [f09Encode_decode]; exact hadj)).1
    · by_cases heq : f09CfgToStrat (f09CfgOfTag n t₂) v = f09CfgToStrat (f09CfgOfTag n t₁) v; exact heq
      exfalso; have hadj₁ := f09Cfg_even_valid hv₁ v hown
      have hlt := (hCutV (f09CfgToStrat (f09CfgOfTag n t₁) v) (by rw [f09Encode_decode]; exact hadj₁)).2
        (fun h => heq (by rw [hV₂]; exact h.symm))
      exact hle (vjCmp_gt_iff.mpr (by rw [hV₂]; exact hlt))
  · refine ⟨f09Encode (f09CutNode n cut), (f09_encode_owner _).trans (f09CutNode_owner hcut), ?_⟩
    have hadj₁ := f09Cfg_even_valid hv₁ (f09Encode (f09CutNode n cut))
      ((f09_encode_owner _).trans (f09CutNode_owner hcut))
    have hCutV := hOpt 0 (f09CutNode n cut) (f09CutNode_owner hcut) (Or.inl rfl)
    simp only [f09PrefixCfg_zero] at hCutV
    have hV₁ : f09CfgToStrat (f09CfgOfTag n t₁) (f09Encode (f09CutNode n cut)) =
        f09Encode (f09CfgEvenNode (f09CfgOfTag n t₁) (f09CutNode n cut)) := by
      dsimp only [f09CfgToStrat]; rw [f09Decode_encode]
    have hV₂ : f09CfgToStrat (f09CfgOfTag n t₂) (f09Encode (f09CutNode n cut)) =
        f09Encode (f09CfgEvenNode (f09CfgOfTag n t₂) (f09CutNode n cut)) := by
      dsimp only [f09CfgToStrat]; rw [f09Decode_encode]
    rw [hV₁, hV₂]; exact (hCutV _ (by rw [← hV₁]; exact hadj₁)).2 (fun h => hdiff (f09Encode_inj h))

/-- The terminal configuration `.finalWalk (2 * n)` is a `IsJointFixedPoint` of `friedmann09Game n`. -/
theorem f09_done_isJointFixedPoint (n : Nat) (hn : 1 ≤ n) :
    let cfgDone := f09CfgOfTag n (.finalWalk (2 * n))
    IsJointFixedPoint (friedmann09Game n) (f09CfgToStrat cfgDone) (f09BestOdd cfgDone) := by
  intro cfgDone; have hstep : F09NextTag n (.finalWalk (2 * n - 1)) (.finalWalk (2 * n)) := by
    have := F09NextTag.final_step hn (2 * n - 1) (by omega); rwa [show 2 * n - 1 + 1 = 2 * n by omega] at this
  have hvDone : F09CfgValid cfgDone := by
    have := f09_nextTag_prefixValid hstep (5 * n + 3); rwa [f09PrefixCfg_full] at this
  refine ⟨f09Cfg_even_valid hvDone, f09_cfg_bestOddResponse hvDone, fun v hown u hadj => ?_⟩
  let B := 2 ^ n - 1
  have hAll1 : ∀ w : Fin n, f09Bit B w.val = true := fun w => by
    have := (f09Bit_lt_trailingOnes B B w.val (Nat.le_refl _)).1
    rw [f09TrailingOnes_pow_sub_one] at this; exact this w.isLt
  have hfo : f09FirstOne n B = some ⟨0, hn⟩ := f09FirstOne_all_ones n hn
  have hsDone : cfgDone.sTarget = f09FirstOne n B := rfl
  have hrDone : cfgDone.rTarget = f09FirstOne n B := rfl
  have hkDone : ∀ w : Fin n, cfgDone.kNext w = f09NextOne n B w := fun _ => rfl
  have hgDone : ∀ w : Fin n, cfgDone.gOn w = true := fun _ => rfl
  have hdDone : ∀ j : Fin n, cfgDone.dTarget j = .e j := fun _ => rfl
  have hcDone : cfgDone.cToS = false := rfl
  have hbDone : ∀ i : Fin (2 * n), cfgDone.bTarget i = f09BPred i := fun i => f09_ite_pos i.isLt _ _
  have hAct : ∀ w : Fin n, f09EActive cfgDone w = true ∧ cfgDone.gOn w = true := fun w =>
    ⟨by dsimp [f09EActive]; rw [hdDone w]; exact decide_eq_true rfl, hgDone w⟩
  have hsr : ∀ r : Nat, 8 * n + 8 < r → f09UpperHit cfgDone cfgDone.sTarget r = f09UpperHit cfgDone cfgDone.rTarget r :=
    fun _ _ => by rw [hsDone, hrDone]
  have hown' : f09NodeOwner (f09Decode v) = false := by rw [← f09_encode_owner, f09Encode_decode]; exact hown
  have hadj' : (friedmann09Game n).adj (f09Encode (f09Decode v)) u = true := by rw [f09Encode_decode]; exact hadj
  have hσ : f09CfgToStrat cfgDone v = f09Encode (f09CfgEvenNode cfgDone (f09Decode v)) := rfl
  rw [hσ]; generalize f09Decode v = x at hown' hadj' ⊢
  exact (f09_strict_opt_adj cfgDone x (f09CfgEvenNode cfgDone x) hown'
    (fun hc => by subst hc; dsimp only [f09CfgEvenNode]; rw [hcDone]
                  exact ⟨fun _ => f09_r_gt_s_of_upper_eq hvDone hsr, fun h => False.elim (h rfl)⟩)
    (fun hs => by subst hs; dsimp only [f09CfgEvenNode]; rw [hsDone]
                  exact f09_upper_B_opt_s hvDone B hkDone (fun w _ => ⟨(hAct w).2, (hAct w).1⟩)
                    (fun w hw => by rw [hAll1 w] at hw; cases hw))
    (fun hr => by subst hr; dsimp only [f09CfgEvenNode]; rw [hrDone]
                  exact f09_upper_B_opt_g0 hvDone B hkDone (fun w _ => ⟨(hAct w).2, (hAct w).1⟩)
                    (fun w hw => by rw [hAll1 w] at hw; cases hw))
    (fun i hi => by
      subst hi; have hBD := f09_walkB_bd_opt hvDone hcDone (2 * n) (fun t _ => hbDone t) (fun t ht => by omega) hsr
      dsimp only [f09CfgEvenNode]; rw [hbDone i]
      exact ⟨fun _ => (hBD.1 i (Nat.le_of_lt i.isLt)).1,
        fun _ => (hBD.1 i (Nat.le_of_lt i.isLt)).2, fun h => False.elim (h rfl)⟩)
    (fun j hd => by
      subst hd
      have ha := f09_active_e_B_beats_sra hvDone B j (hdDone j) (hAll1 j) hkDone hrDone
        (Or.inl ⟨⟨0, hn⟩, Nat.zero_le _, by rw [hsDone, hfo], hkDone ⟨0, hn⟩⟩)
        hcDone (fun t => by rw [hbDone t]; exact f09BPred_ne_s t)
      dsimp only [f09CfgEvenNode]; rw [hdDone j]
      exact ⟨fun _ => ha.1, fun _ => ha.2.1, fun h => False.elim (h rfl), fun t _ _ => ha.2.2 t⟩)
    (fun j hg => by
      subst hg; dsimp only [f09CfgEvenNode]; rw [hgDone j]
      exact f09_g_strict_opt hvDone j true (fun _ => (hAct j).1) (fun h => by cases h))
    (fun j hk => by
      subst hk; dsimp only [f09CfgEvenNode]; rw [hkDone j]
      exact f09_upper_B_opt_g hvDone B (j.val + 1) (fun w _ => hkDone w)
        (fun w _ _ => ⟨(hAct w).2, (hAct w).1⟩) (fun w _ hw => by rw [hAll1 w] at hw; cases hw))
    u hadj').1

/-- Incremental prefix-cut single-switch suffix expanding one `F09NextTag` edge across `cut = 0 .. m - 1`. -/
def f09EdgeStratsAux {n : Nat} (cfg₁ cfg₂ : F09Cfg n) : Nat → List (EvenPosStrat (10 * n + 5))
  | 0 => []
  | m + 1 =>
      if f09CfgEvenNode cfg₁ (f09CutNode n m) = f09CfgEvenNode cfg₂ (f09CutNode n m) then
        f09EdgeStratsAux cfg₁ cfg₂ m
      else
        f09EdgeStratsAux cfg₁ cfg₂ m ++ [f09CfgToStrat (f09PrefixCfg cfg₁ cfg₂ (m + 1))]

/-- Helper showing `f09ListLast` on a non-empty list is independent of default `d`. -/
private theorem f09ListLast_cons_eq {α : Type _} (d₁ d₂ : α) :
    ∀ (xs : List α), xs ≠ [] → f09ListLast d₁ xs = f09ListLast d₂ xs
  | [], h => False.elim (h rfl)
  | [_], _ => rfl
  | _ :: y :: xs, _ => f09ListLast_cons_eq d₁ d₂ (y :: xs) (List.cons_ne_nil _ _)

/-- Single-switch chain invariant along `f09EdgeStratsAux` across a valid `F09NextTag n t₁ t₂` edge. -/
private theorem f09EdgeStratsAux_spec {n : Nat} {t₁ t₂ : F09StepTag n} (hnext : F09NextTag n t₁ t₂) :
    let cfg₁ := f09CfgOfTag n t₁; let cfg₂ := f09CfgOfTag n t₂
    ∀ m : Nat, m ≤ 5 * n + 3 →
      let seg := f09EdgeStratsAux cfg₁ cfg₂ m
      (f09ListLast (f09CfgToStrat cfg₁) seg = f09CfgToStrat (f09PrefixCfg cfg₁ cfg₂ m)) ∧
      (∀ σ ∈ seg, ValidEvenStrat (friedmann09Game n) σ) ∧
      F09ListChain (IsSingleSwitchStep (friedmann09Game n)) (f09CfgToStrat cfg₁ :: seg) ∧
      (∀ cut : Nat, cut < m →
        f09CfgEvenNode cfg₁ (f09CutNode n cut) ≠ f09CfgEvenNode cfg₂ (f09CutNode n cut) → 1 ≤ seg.length) := by
  intro cfg₁ cfg₂ m hm; induction m with
  | zero => exact ⟨rfl, (fun _ h => by cases h), trivial, (fun _ hc => by omega)⟩
  | succ m ih =>
      obtain ⟨ihLast, ihVal, ihCh, ihLen⟩ := ih (by omega); have hmLt : m < 5 * n + 3 := by omega
      dsimp only [f09EdgeStratsAux]
      by_cases heq : f09CfgEvenNode cfg₁ (f09CutNode n m) = f09CfgEvenNode cfg₂ (f09CutNode n m)
      · rw [f09_ite_pos heq]; refine ⟨?_, ihVal, ihCh, fun cut hc hne => ?_⟩
        · rw [ihLast, f09PrefixCfg_step_noop cfg₁ cfg₂ hmLt heq]
        · exact ihLen cut (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) (fun h => hne (h ▸ heq))) hne
      · rw [f09_ite_neg heq]; let cfgM := f09PrefixCfg cfg₁ cfg₂ m; let cfgM1 := f09PrefixCfg cfg₁ cfg₂ (m + 1)
        have hvM := f09_nextTag_prefixValid hnext m; have hvM1 := f09_nextTag_prefixValid hnext (m + 1)
        have hSingle : IsSingleSwitchStep (friedmann09Game n) (f09CfgToStrat cfgM) (f09CfgToStrat cfgM1) := by
          obtain ⟨hOut, hAt1, hAt2⟩ := f09PrefixCfg_step_at cfg₁ cfg₂ hmLt
          have hOpt := (f09_nextTag_cut_spec hnext).1 m (f09CutNode n m) (f09CutNode_owner hmLt)
            (Or.inr ⟨(f09CutNode_props hmLt).2.symm, heq⟩)
          have hAdj1 := f09Cfg_even_valid hvM (f09Encode (f09CutNode n m))
            ((f09_encode_owner _).trans (f09CutNode_owner hmLt))
          refine ⟨f09Cfg_even_valid hvM1, f09BestOdd cfgM, f09Encode (f09CutNode n m), f09_cfg_bestOddResponse hvM,
            (f09_encode_owner _).trans (f09CutNode_owner hmLt), ?_, hOut⟩
          rw [hAt1, hAt2]; exact (hOpt _ (by rw [← hAt1]; exact hAdj1)).2 (fun h => heq (f09Encode_inj h))
        have hLastWrap : f09ListLast (f09CfgToStrat cfg₁) (f09CfgToStrat cfg₁ :: f09EdgeStratsAux cfg₁ cfg₂ m) =
            f09ListLast (f09CfgToStrat cfg₁) (f09EdgeStratsAux cfg₁ cfg₂ m) := by
          cases f09EdgeStratsAux cfg₁ cfg₂ m <;> rfl
        have hCh' : F09ListChain (IsSingleSwitchStep (friedmann09Game n))
            ((f09CfgToStrat cfg₁ :: f09EdgeStratsAux cfg₁ cfg₂ m) ++ [f09CfgToStrat cfgM1]) :=
          f09ListChain_append (f09CfgToStrat cfg₁) (f09CfgToStrat cfg₁ :: f09EdgeStratsAux cfg₁ cfg₂ m)
            [f09CfgToStrat cfgM1] (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) ihCh trivial
            (by rw [hLastWrap, ihLast]; exact hSingle)
        refine ⟨f09ListLast_append_nonempty (f09CfgToStrat cfg₁) _ _ (List.cons_ne_nil _ _), fun σ hmem => ?_, hCh',
          fun _ _ _ => by rw [List.length_append, List.length_singleton]; omega⟩
        rcases List.mem_append.mp hmem with h | h; exact ihVal σ h
        rcases List.mem_singleton.mp h with rfl; exact f09Cfg_even_valid hvM1

/-- Flattens a `F09NextTag` tag list tail into an `IsSingleSwitchStep`-valid strategy tail. -/
def f09FlattenTags {n : Nat} : F09StepTag n → List (F09StepTag n) → List (EvenPosStrat (10 * n + 5))
  | _, [] => []
  | t₁, t₂ :: rest => f09EdgeStratsAux (f09CfgOfTag n t₁) (f09CfgOfTag n t₂) (5 * n + 3) ++ f09FlattenTags t₂ rest

/-- Complete single-switch strategy trajectory starting at `.init` and finishing at `.finalWalk (2 * n)`. -/
def f09SingleSwitchList (n : Nat) : List (EvenPosStrat (10 * n + 5)) :=
  match f09TagList n with
  | [] => [f09CfgToStrat (f09CfgOfTag n .init)]
  | t₀ :: rest => f09CfgToStrat (f09CfgOfTag n t₀) :: f09FlattenTags t₀ rest

/-- Invariant proving validity, `IsSingleSwitchStep` chaining, endpoint, and length lower bound of `f09FlattenTags`. -/
private theorem f09FlattenTags_spec {n : Nat} :
    ∀ (t₀ : F09StepTag n) (rest : List (F09StepTag n)),
      F09ListChain (F09NextTag n) (t₀ :: rest) →
      ValidEvenStrat (friedmann09Game n) (f09CfgToStrat (f09CfgOfTag n t₀)) →
      let tl := f09FlattenTags t₀ rest
      f09ListLast (f09CfgToStrat (f09CfgOfTag n t₀)) tl = f09CfgToStrat (f09CfgOfTag n (f09ListLast t₀ rest)) ∧
      (∀ σ ∈ tl, ValidEvenStrat (friedmann09Game n) σ) ∧
      F09ListChain (IsSingleSwitchStep (friedmann09Game n)) (f09CfgToStrat (f09CfgOfTag n t₀) :: tl) ∧
      rest.length ≤ tl.length
  | _, [], _, _ => ⟨rfl, (fun _ h => by cases h), trivial, Nat.le_refl _⟩
  | t₁, t₂ :: rest, ⟨hnext, hch⟩, _ => by
      obtain ⟨hLast, hVal, hCh, hWitLen⟩ := f09EdgeStratsAux_spec hnext (5 * n + 3) (Nat.le_refl _)
      obtain ⟨_, cut, hcLt, hcDiff⟩ := f09_nextTag_cut_spec hnext
      have hSegLen : 1 ≤ (f09EdgeStratsAux (f09CfgOfTag n t₁) (f09CfgOfTag n t₂) (5 * n + 3)).length :=
        hWitLen cut hcLt hcDiff
      have hv2 : ValidEvenStrat (friedmann09Game n) (f09CfgToStrat (f09CfgOfTag n t₂)) := by
        have := f09_nextTag_prefixValid hnext (5 * n + 3); rw [f09PrefixCfg_full] at this; exact f09Cfg_even_valid this
      obtain ⟨ihLast, ihVal, ihCh, ihLen⟩ := f09FlattenTags_spec t₂ rest hch hv2
      let c1 := f09CfgToStrat (f09CfgOfTag n t₁); let c2 := f09CfgToStrat (f09CfgOfTag n t₂)
      have hLastPrefix : f09ListLast c1 (f09EdgeStratsAux (f09CfgOfTag n t₁) (f09CfgOfTag n t₂) (5 * n + 3)) = c2 := by
        rw [hLast, f09PrefixCfg_full]
      have hSegNe : f09EdgeStratsAux (f09CfgOfTag n t₁) (f09CfgOfTag n t₂) (5 * n + 3) ≠ [] :=
        fun h => by rw [h] at hSegLen; cases hSegLen
      have hLastEq : f09ListLast c1 (f09EdgeStratsAux (f09CfgOfTag n t₁) (f09CfgOfTag n t₂) (5 * n + 3) ++
          f09FlattenTags t₂ rest) = f09ListLast c2 (f09FlattenTags t₂ rest) := by
        cases htl : f09FlattenTags t₂ rest with
        | nil => rw [List.append_nil]; exact hLastPrefix
        | cons u us => rw [f09ListLast_append_nonempty c1 _ (u :: us) (List.cons_ne_nil _ _)]
                       exact f09ListLast_cons_eq c1 c2 (u :: us) (List.cons_ne_nil _ _)
      have hChJoin : F09ListChain (IsSingleSwitchStep (friedmann09Game n))
          (c1 :: (f09EdgeStratsAux (f09CfgOfTag n t₁) (f09CfgOfTag n t₂) (5 * n + 3) ++ f09FlattenTags t₂ rest)) := by
        cases hseg : f09EdgeStratsAux (f09CfgOfTag n t₁) (f09CfgOfTag n t₂) (5 * n + 3) with
        | nil => exact False.elim (hSegNe hseg)
        | cons s₀ ss =>
            rw [hseg] at hCh hLastPrefix; obtain ⟨hc1s, hChSeg⟩ := hCh
            cases htl : f09FlattenTags t₂ rest with
            | nil => rw [List.append_nil]; exact ⟨hc1s, hChSeg⟩
            | cons u₀ us =>
                rw [htl] at ihCh; obtain ⟨hc2u, hChTl⟩ := ihCh
                exact ⟨hc1s, f09ListChain_append c1 (s₀ :: ss) (u₀ :: us) (List.cons_ne_nil _ _)
                  (List.cons_ne_nil _ _) hChSeg hChTl (by rw [hLastPrefix]; exact hc2u)⟩
      have hL : f09ListLast c1 (f09FlattenTags t₁ (t₂ :: rest)) =
          f09CfgToStrat (f09CfgOfTag n (f09ListLast t₁ (t₂ :: rest))) := by
        dsimp only [f09FlattenTags]; rw [hLastEq, ihLast]
        cases rest with
        | nil => rfl
        | cons r rs =>
          exact congrArg (fun t => f09CfgToStrat (f09CfgOfTag n t))
            (f09ListLast_cons_eq t₂ t₁ (r :: rs) (List.cons_ne_nil _ _))
      exact ⟨hL,
        fun σ hmem => by rcases List.mem_append.mp hmem with h | h; exact hVal σ h; exact ihVal σ h,
        hChJoin, by dsimp only [f09FlattenTags]; rw [List.length_append, List.length_cons]; omega⟩

/-- Helper extracting `listGetD d xs i ∈ xs` for `i < xs.length`. -/
private theorem listGetD_mem {α : Type _} (d : α) : ∀ (xs : List α) (i : Nat), i < xs.length → listGetD d xs i ∈ xs
  | [], _, h => by cases h
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: xs, i + 1, hi => List.mem_cons_of_mem _ (listGetD_mem d xs i (by dsimp [List.length] at hi; omega))

/-- Helper extracting last element via `listGetD`: `listGetD d xs (xs.length - 1) = f09ListLast d xs`. -/
private theorem listGetD_last {α : Type _} (d : α) :
    ∀ (xs : List α), xs ≠ [] → listGetD d xs (xs.length - 1) = f09ListLast d xs
  | [], h => False.elim (h rfl) | [_], _ => rfl | _ :: y :: xs, _ => listGetD_last d (y :: xs) (List.cons_ne_nil _ _)

/-- Concrete `switch_all` step-count verification for `n = 1, 2, 3, 4` (`10, 28, 64, 136`). -/
theorem friedmann09_concrete_step_counts :
    (f09TagList 1).length - 1 = 10 ∧ (f09TagList 2).length - 1 = 28 ∧
    (f09TagList 3).length - 1 = 64 ∧ (f09TagList 4).length - 1 = 136 := by
  rw [f09TagList_length 1 (by omega), f09TagList_length 2 (by omega),
      f09TagList_length 3 (by omega), f09TagList_length 4 (by omega)]; decide

/-- **Unconditional Strategy-Iteration Exponential Lower Bound (`Friedmann 2009 / 2011`):**
For every `n ≥ 1`, `friedmann09Game n` (`10 * n + 5` vertices, distinct priorities) admits:
1. a valid `IsSwitchAllStep` sequence of exact length `N = 9 * 2^n - 8` (`9 * 2^n - 7` strategies)
   from `f09CfgOfTag n .init` to a joint fixed point `(σ*, τ*)` certified by
   `vj_fixedPoint_winning_regions` and bounded by `vj_switchAll_terminates`, and
2. a valid `IsSingleSwitchStep` sequence of length `M ≥ 9 * 2^n - 8` bounded by
   `vj_singleSwitch_terminates`. -/
theorem friedmann09_strategy_improvement_exp_lb (n : Nat) (hn : 1 ≤ n) :
    let G := friedmann09Game n
    ∃ (seqAll seqSingle : Nat → EvenPosStrat (10 * n + 5)) (M : Nat)
      (W₀ W₁ : Fin (10 * n + 5) → Bool),
      let N := 9 * 2 ^ n - 8
      (seqAll 0 = f09CfgToStrat (f09CfgOfTag n .init)) ∧
      (∀ i : Nat, i ≤ N → ValidEvenStrat G (seqAll i)) ∧
      (∀ i : Nat, i < N → IsSwitchAllStep G (seqAll i) (seqAll (i + 1))) ∧
      IsJointFixedPoint G (seqAll N) (f09BestOdd (f09CfgOfTag n (.finalWalk (2 * n)))) ∧
      (N + 1 ≤ (allFinFuns (10 * n + 5) (10 * n + 5)).length) ∧
      (N ≤ M ∧ seqSingle 0 = f09CfgToStrat (f09CfgOfTag n .init) ∧ seqSingle M = seqAll N ∧
        (∀ i : Nat, i ≤ M → ValidEvenStrat G (seqSingle i)) ∧
        (∀ i : Nat, i < M → IsSingleSwitchStep G (seqSingle i) (seqSingle (i + 1))) ∧
        M + 1 ≤ (allFinFuns (10 * n + 5) (10 * n + 5)).length) ∧
      ((∀ v : Fin (10 * n + 5), W₀ v = true ↔ EvenWinsFrom G v) ∧
        (∀ v : Fin (10 * n + 5), W₁ v = true ↔ OddWinsFrom G v) ∧
        (∀ v : Fin (10 * n + 5), W₀ v = true ↔ W₁ v = false)) := by
  intro G; obtain ⟨hNe, hHd, hLast, hCh⟩ := f09TagList_chain n hn; have hLen := f09TagList_length n hn
  have hpow : 2 ≤ 2 ^ n := by
    have hn1 : n = (n - 1) + 1 := by omega
    rw [hn1, Nat.pow_succ]; have := Nat.one_le_pow (n - 1) 2 (by omega); omega
  let N := 9 * 2 ^ n - 8; let d0 := f09CfgToStrat (f09CfgOfTag n .init)
  let seqAll : Nat → EvenPosStrat (10 * n + 5) :=
    fun i => f09CfgToStrat (f09CfgOfTag n (listGetD .init (f09TagList n) i))
  have hAll0 : seqAll 0 = d0 := by cases htl : f09TagList n with
    | nil => exact False.elim (hNe htl) | cons t ts => rw [htl] at hHd; dsimp [f09ListHeadD] at hHd; subst hHd; rfl
  have hAllN : seqAll N = f09CfgToStrat (f09CfgOfTag n (.finalWalk (2 * n))) := by
    dsimp only [seqAll]
    rw [show N = (f09TagList n).length - 1 by dsimp [N]; omega, listGetD_last .init (f09TagList n) hNe, hLast]
  have hAllStep : ∀ i : Nat, i < N → IsSwitchAllStep G (seqAll i) (seqAll (i + 1)) := fun i hi =>
    f09_nextTag_switchAllStep (f09ListChain_getD .init (f09TagList n) hCh i (by dsimp [N] at hi; omega))
  have hvInit : ValidEvenStrat G d0 := by
    have := f09_nextTag_prefixValid (F09NextTag.init_walk hn) 0
    rw [f09PrefixCfg_zero] at this; exact f09Cfg_even_valid this
  have hFP := f09_done_isJointFixedPoint n hn
  have hAllValid : ∀ i : Nat, i ≤ N → ValidEvenStrat G (seqAll i) := fun i hi => by
    by_cases h0 : i = 0; · subst h0; rw [hAll0]; exact hvInit
    · have hst := hAllStep (i - 1) (by omega); rw [show i - 1 + 1 = i by omega] at hst; exact hst.1
  have hTermAll := vj_switchAll_terminates (friedmann09Game_hasDistinctPrios n) hAllValid hAllStep
  cases htl : f09TagList n with
  | nil => exact False.elim (hNe htl)
  | cons t₀ rest =>
      rw [htl] at hHd hLast hCh hLen; dsimp only [f09ListHeadD] at hHd; subst hHd
      obtain ⟨hFLast, hFVal, hFCh, hFLen⟩ := f09FlattenTags_spec .init rest hCh hvInit
      let fl := f09CfgToStrat (f09CfgOfTag n .init) :: f09FlattenTags .init rest
      let M := fl.length - 1; let seqSingle : Nat → EvenPosStrat (10 * n + 5) := fun i => listGetD d0 fl i
      have hSingle0 : seqSingle 0 = d0 := rfl
      have hLastRest : f09ListLast .init rest = .finalWalk (2 * n) := by
        cases hrest : rest with
        | nil => rw [hrest] at hLen; dsimp [List.length] at hLen; omega
        | cons r₀ rs => rw [← hLast, hrest]; exact f09ListLast_cons_eq .init .init (r₀ :: rs) (List.cons_ne_nil _ _)
      have hSingleM : seqSingle M = seqAll N := by
        dsimp only [seqSingle, M, fl]; rw [listGetD_last d0 (d0 :: f09FlattenTags .init rest) (List.cons_ne_nil _ _)]
        rw [show f09ListLast d0 (d0 :: f09FlattenTags .init rest) = f09ListLast d0 (f09FlattenTags .init rest) by
          cases f09FlattenTags .init rest <;> rfl, hFLast, hLastRest, hAllN]
      have hFlLen : 9 * 2 ^ n - 7 ≤ fl.length := by dsimp [fl, List.length] at hLen ⊢; omega
      have hSingleValid : ∀ i : Nat, i ≤ M → ValidEvenStrat G (seqSingle i) := fun i hi => by
        have hmem := listGetD_mem d0 fl i (by dsimp [M] at hi; omega)
        rcases List.mem_cons.mp hmem with h0 | hmem'; · dsimp only [seqSingle]; rw [h0]; exact hvInit
        · exact hFVal _ hmem'
      have hSingleStep : ∀ i : Nat, i < M → IsSingleSwitchStep G (seqSingle i) (seqSingle (i + 1)) := fun i hi =>
        f09ListChain_getD d0 fl hFCh i (by dsimp [M] at hi; omega)
      have hTermSingle := vj_singleSwitch_terminates (friedmann09Game_hasDistinctPrios n) hSingleValid hSingleStep
      let τDone := f09BestOdd (f09CfgOfTag n (.finalWalk (2 * n)))
      let W₀ : Fin (10 * n + 5) → Bool := fun v => decide ((evalPair G (seqAll N) τDone v).omega % 2 = 0)
      let W₁ : Fin (10 * n + 5) → Bool := fun v => decide ((evalPair G (seqAll N) τDone v).omega % 2 = 1)
      have hFP' : IsJointFixedPoint G (seqAll N) τDone := by rw [hAllN]; exact hFP
      have hReg := fun v => vj_fixedPoint_winning_regions (friedmann09Game_hasDistinctPrios n) hFP' v
      refine ⟨seqAll, seqSingle, M, W₀, W₁, hAll0, hAllValid, hAllStep, hFP', hTermAll,
        ⟨by dsimp [N, M]; omega, hSingle0, hSingleM, hSingleValid, hSingleStep, hTermSingle⟩,
        ⟨fun v => by dsimp [W₀]; rw [decide_eq_true_eq, (hReg v).1],
         fun v => by dsimp [W₁]; rw [decide_eq_true_eq, (hReg v).2],
         fun v => by simp only [W₀, W₁, decide_eq_true_eq, decide_eq_false_iff_not]; omega⟩⟩

end PNP.Friedmann09StrategyIterCounterLBTheorem
