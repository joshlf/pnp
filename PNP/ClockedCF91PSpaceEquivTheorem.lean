/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ClockedCF91BF99AndKV87SpaceRepair
import PNP.ClockedCF91BottleneckToPSpaceCore
import PNP.ClockedCF91BarringtonCompilerCore
import PNP.CF91QBFBase4TreeCompilerCore
import PNP.CF91SolvableObstructionsAndSharpnessTheorem

/-!
# Clocked Cai–Furst (1991) Flagship Equivalence: `InClockedPSPACE = InClockedUniformBottleneck(5)`

This module completes the clean-room clocked soundness repair of Jin-Yi Cai and Merrick Furst,
*"PSPACE Survives Constant-Width Bottlenecks"*, *Internat. J. Found. Comput. Sci.*
**2**(1):67-76 (1991), `doi:10.1142/s0129054191000054`, proving Direction 2
(`InClockedPSPACE ⊆ InClockedUniformPermBottleneck 5`) over genuine `Type 0`, `Countable`,
non-collapsed clocked machines backed by physical `BinaryMachine.Program` pass transducers, and
assembling the full constant-width equivalence, `TQBF` membership, and `S₄` sharpness bridge.

## Main Results

1. **Direction 2 (`clocked_cf91_pspace_subset_width5_perm_bottleneck`):**
   Encodes any canonical deterministic polynomial-space `CKS.TapeATM` (`CanonicalDetSpaceTM`) via
   fixed-width one-hot configurations (`DetCfg`), proves exact halting within `2 ^ B(n)` steps by
   finite pigeonhole, compiles its Savitch midpoint-splitting tree in `CorePolyTimeFn`, and derives
   `InClockedPSPACE L → InClockedUniformPermBottleneck 5 L`.
2. **Full Constant-Width Equivalence, `TQBF`, and `S₄` Sharpness:**
   - `clocked_cf91_pspace_eq_three_bit_bottleneck`: `InClockedPSPACE L ↔ InClockedUniformBottleneck 5 L`.
   - `clocked_cf91_pspace_eq_width5_perm_bottleneck`: `InClockedPSPACE L ↔ InClockedUniformPermBottleneck 5 L`.
   - `clocked_cf91_pspace_eq_widthW_bottleneck` and `clocked_cf91_pspace_eq_widthW_perm_bottleneck`
     for every constant width `W ≥ 5`.
   - `clocked_cf91_tqbf_in_width5_perm_bottleneck` and `clocked_cf91_tqbf_in_pspace`.
   - `clocked_cf91_three_bit_width5_sharpness`: re-anchors the `S₃`/`S₄` solvability versus `A₅`
     universality threshold directly onto the non-collapsed clocked classes.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.ClockedCF91PSpaceEquivTheorem

open scoped BigOperators
open PNP.HeytingRefutationLattice (Word pairWord unpairWord fstWord sndWord pairWord_length
  fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (BMPolyTimeFn BMTransducerWitness evalTransducer CorePolyTimeFn CorePolyWitness
    corePolyTimeFn_iff_bmPolyTimeFn core_id core_const core_consBit core_headBit core_tailW
    core_isNil core_fst core_snd core_comp core_consBit_of core_tailW_of core_isNil_of
    core_fst_of core_snd_of core_pair core_append core_eq core_ite core_iteBool
    core_loopBits_bounded core_unaryLenMul core_polyBudget)
open PNP.CKSAlternatingTMCore
open PNP.CF91A5CommutatorAndSafeStorageCore
open PNP.CF91QBFBase4TreeCompilerCore
open PNP.CF91SolvableObstructionsAndSharpnessTheorem
open PNP.ClockedCF91BF99AndKV87SpaceRepair
open PNP.ClockedCF91BottleneckToPSpaceCore
open PNP.ClockedCF91BarringtonCompilerCore

/-! ## Section 1: Direction 2 (`InClockedPSPACE ⊆ InClockedUniformPermBottleneck 5`) -/

section Direction2Savitch

/-- Fixed-width one-hot configuration of a deterministic `CanonicalDetSpaceTM` on length-`n` input
and work-tape space bound `S`: tracks a rejecting `dead` sink flag, control state, saturating input
head `≤ n`, work head `< S`, and `S` work-tape cells. -/
private structure DetCfg (q g S n : ℕ) where
  -- Absorbing out-of-space or stuck-existential rejection sink.
  dead : Bool
  -- Control state in `Fin (q + 1)`.
  state : Fin (q + 1)
  -- Input head position in `0 .. n` (`n` = endmarker `none`).
  ihead : Fin (n + 1)
  -- Work-tape head position in `0 .. S - 1`.
  whead : Fin S
  -- Contents of the `S` work-tape cells.
  tape : Fin S → Fin (g + 1)
  deriving DecidableEq

private def detCfgEquiv (q g S n : ℕ) :
    DetCfg q g S n ≃ Bool × Fin (q + 1) × Fin (n + 1) × Fin S × (Fin S → Fin (g + 1)) where
  toFun c := (c.dead, c.state, c.ihead, c.whead, c.tape)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv _ := rfl

private instance instFintypeDetCfg (q g S n : ℕ) : Fintype (DetCfg q g S n) :=
  Fintype.ofEquiv _ (detCfgEquiv q g S n).symm

/-- Exact one-hot bit width of `DetCfg q g S n`:
`1 + (q + 1) + (n + 1) + S + S * (g + 1)`. -/
private def detSpaceWidth (q g S n : ℕ) : ℕ :=
  1 + (q + 1) + (n + 1) + S + S * (g + 1)

private theorem card_detCfg_lt_two_pow (q g S n : ℕ) :
    Fintype.card (DetCfg q g S n) < 2 ^ detSpaceWidth q g S n := by
  rw [Fintype.card_congr (detCfgEquiv q g S n)]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ]
  have hq : q + 1 < 2 ^ (q + 1) := Nat.lt_two_pow_self
  have hn : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
  have hS : S < 2 ^ S := Nat.lt_two_pow_self
  have hg : (g + 1) ^ S ≤ 2 ^ (S * (g + 1)) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) S
  have hpos1 : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
  have hpos2 : 0 < 2 ^ S := Nat.two_pow_pos _
  have hpos3 : 0 < 2 ^ (S * (g + 1)) := Nat.two_pow_pos _
  have h1 : (q + 1) * ((n + 1) * (S * (g + 1) ^ S)) <
      2 ^ (q + 1) * (2 ^ (n + 1) * (2 ^ S * 2 ^ (S * (g + 1)))) := by
    have ha : S * (g + 1) ^ S < 2 ^ S * 2 ^ (S * (g + 1)) :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hS (Nat.pow_pos (Nat.succ_pos g)))
        (Nat.mul_le_mul_left _ hg)
    have hb : (n + 1) * (S * (g + 1) ^ S) < 2 ^ (n + 1) * (2 ^ S * 2 ^ (S * (g + 1))) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_of_lt hn))
        (Nat.mul_lt_mul_of_pos_left ha hpos1)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_of_lt hq))
      (Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos _))
  have h2 : 2 * ((q + 1) * ((n + 1) * (S * (g + 1) ^ S))) <
      2 * (2 ^ (q + 1) * (2 ^ (n + 1) * (2 ^ S * 2 ^ (S * (g + 1))))) :=
    Nat.mul_lt_mul_of_pos_left h1 (by decide)
  refine lt_of_lt_of_le h2 ?_
  unfold detSpaceWidth
  simp only [pow_add, pow_one]
  exact le_of_eq (by ring)

/-- Universal finite-orbit pigeonhole halting theorem: if `f : α → α` on a finite type `α` reaches
a fixed point at step `t`, then it already reaches that same fixed point within `Fintype.card α`
steps (and at every step `N ≥ Fintype.card α`). -/
private theorem iterate_fixed_of_exists_fixed {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (c₀ : α) (t : ℕ) (hfix : f (f^[t] c₀) = f^[t] c₀)
    (N : ℕ) (hN : Fintype.card α ≤ N) :
    f^[N] c₀ = f^[t] c₀ := by
  classical
  have hex : ∃ k : ℕ, f (f^[k] c₀) = f^[k] c₀ := ⟨t, hfix⟩
  let m := Nat.find hex
  have hm_fix : f (f^[m] c₀) = f^[m] c₀ := Nat.find_spec hex
  have hm_min : ∀ k < m, f (f^[k] c₀) ≠ f^[k] c₀ := fun k hk => Nat.find_min hex hk
  have hstay : ∀ r : ℕ, f^[m + r] c₀ = f^[m] c₀ := by
    intro r; induction r with
    | zero => rfl
    | succ r ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hm_fix]
  have hge_eq : ∀ n : ℕ, m ≤ n → f^[n] c₀ = f^[m] c₀ := fun n hn => by
    rw [show n = m + (n - m) by omega]; exact hstay (n - m)
  have hm_lt : m < Fintype.card α := by
    by_contra hge
    have hcard_le : Fintype.card α ≤ m := by omega
    let g : Fin (Fintype.card α + 1) → α := fun i => f^[i.val] c₀
    obtain ⟨i, j, hne, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt g (by simp : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)))
    have horder : ∃ a b : ℕ, a < b ∧ b ≤ m ∧ f^[a] c₀ = f^[b] c₀ := by
      by_cases hij : i.val < j.val
      · exact ⟨i.val, j.val, hij, by have := j.isLt; omega, heq⟩
      · have hji : j.val < i.val := by have : i.val ≠ j.val := fun h => hne (Fin.ext h); omega
        exact ⟨j.val, i.val, hji, by have := i.isLt; omega, heq.symm⟩
    obtain ⟨a, b, hab, hbm, hper0⟩ := horder
    let d := b - a
    have hd_pos : 0 < d := by omega
    have hstep_d : ∀ r : ℕ, f^[a + r + d] c₀ = f^[a + r] c₀ := by
      intro r
      rw [show a + r + d = r + (a + d) by omega, Function.iterate_add_apply,
          show a + d = b by omega, ← hper0, ← Function.iterate_add_apply, Nat.add_comm]
    have hmod : ∀ n : ℕ, a ≤ n → f^[n] c₀ = f^[a + (n - a) % d] c₀ := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro han
        by_cases hlt : n - a < d
        · rw [Nat.mod_eq_of_lt hlt, show a + (n - a) = n by omega]
        · have hnd : a ≤ n - d := by omega
          have hlt_n : n - d < n := by omega
          have h1 : f^[n] c₀ = f^[n - d] c₀ := by
            conv_lhs => rw [show n = a + (n - d - a) + d by omega]
            rw [hstep_d, show a + (n - d - a) = n - d by omega]
          rw [h1, ih (n - d) hlt_n hnd]
          congr 2
          have hsub : n - a = (n - d - a) + d := by omega
          rw [hsub, Nat.add_mod_right]
    have hma : a ≤ m := by omega
    let k := a + (m - a) % d
    have hk_lt : k < m := by
      have : (m - a) % d < d := Nat.mod_lt _ hd_pos
      omega
    have hk_eq : f^[k] c₀ = f^[m] c₀ := (hmod m hma).symm
    exact hm_min k hk_lt (by rw [hk_eq, hm_fix])
  have hm_le_t : m ≤ t := Nat.find_min' hex hfix
  rw [hge_eq N (by omega), hge_eq t hm_le_t]

private def detInit (M : CanonicalDetSpaceTM) (x : Word) :
    DetCfg M.numQ M.numG ((x.length + 2) ^ M.deg) x.length :=
  ⟨false, M.tm.start, ⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.pow_pos (by omega)⟩, fun _ => M.tm.blank⟩

private def detAccept (M : CanonicalDetSpaceTM) {n : ℕ}
    (c : DetCfg M.numQ M.numG ((n + 2) ^ M.deg) n) : Bool :=
  !c.dead && decide (M.tm.mode c.state = .acc)

private def detStep (M : CanonicalDetSpaceTM) (x : Word)
    (c : DetCfg M.numQ M.numG ((x.length + 2) ^ M.deg) x.length) :
    DetCfg M.numQ M.numG ((x.length + 2) ^ M.deg) x.length :=
  if c.dead then c
  else
    match M.tm.mode c.state with
    | .acc => c
    | .rej => c
    | .univ => { c with dead := true }
    | .exist =>
      match M.tm.delta c.state x[c.ihead.val]? (c.tape c.whead) with
      | [] => { c with dead := true }
      | (q', a, di, dw) :: _ =>
        let i' := min x.length (di.move c.ihead.val)
        let w' := dw.move c.whead.val
        if hw' : w' < (x.length + 2) ^ M.deg then
          ⟨false, q', ⟨i', Nat.lt_succ_of_le (min_le_left _ _)⟩, ⟨w', hw'⟩,
            Function.update c.tape c.whead a⟩
        else { c with dead := true }

private theorem detStep_fixed_of_dead (M : CanonicalDetSpaceTM) (x : Word)
    (c : DetCfg M.numQ M.numG ((x.length + 2) ^ M.deg) x.length) (hd : c.dead = true) :
    detStep M x c = c := by
  simp [detStep, hd]

private theorem detStep_fixed_of_halting (M : CanonicalDetSpaceTM) (x : Word)
    (c : DetCfg M.numQ M.numG ((x.length + 2) ^ M.deg) x.length)
    (hm : M.tm.mode c.state = .acc ∨ M.tm.mode c.state = .rej) :
    detStep M x c = c := by
  unfold detStep
  cases hd : c.dead with
  | true => simp
  | false => rcases hm with h | h <;> simp [h]

private def toDetCfg (M : CanonicalDetSpaceTM) (x : Word)
    (c : TCfg (Fin (M.numQ + 1)) (Fin (M.numG + 1)))
    (hi : c.ihead ≤ x.length) (hs : c.size ≤ (x.length + 2) ^ M.deg) :
    DetCfg M.numQ M.numG ((x.length + 2) ^ M.deg) x.length :=
  ⟨false, c.state, ⟨c.ihead, Nat.lt_succ_of_le hi⟩,
   ⟨c.whead, by unfold TCfg.size at hs; omega⟩,
   fun j => c.tape.getD j.val M.tm.blank⟩

private theorem getD_writeAt_eq {Γ : Type} (blank : Γ) (l : List Γ) (i j : ℕ) (a : Γ) :
    (writeAt blank l i a).getD j blank = if j = i then a else l.getD j blank := by
  unfold writeAt
  set pad := l ++ List.replicate (i + 1 - l.length) blank
  have hplen : pad.length = max l.length (i + 1) := by simp [pad]; omega
  have hi_lt : i < pad.length := by omega
  simp only [List.getD_eq_getElem?_getD]
  by_cases hji : j = i
  · subst hji; simp [List.getElem?_set_self hi_lt]
  · rw [List.getElem?_set_ne (Ne.symm hji)]
    simp only [hji, ↓reduceIte, pad]
    by_cases hjl : j < l.length
    · rw [List.getElem?_append_left hjl]
    · have hlnone : l[j]? = none := List.getElem?_eq_none (by omega)
      rw [List.getElem?_append_right (by omega), hlnone, Option.getD_none]
      by_cases hjr : j - l.length < i + 1 - l.length
      · simp [hjr]
      · rw [List.getElem?_eq_none (by simp; omega)]; rfl

private theorem atm_reach_trans {Cfg : Type} {A : ATM Cfg} :
    ∀ {r₁ r₂ : ℕ} {a b c : Cfg}, A.Reach r₁ a b → A.Reach r₂ b c → A.Reach (r₁ + r₂) a c
  | 0, _, _, _, _, .refl _, h2 => by simpa using h2
  | _ + 1, _, _, _, _, .step ha hmem hrest, h2 => by
    rw [Nat.succ_add]
    exact .step ha hmem (atm_reach_trans hrest h2)

private theorem detStep_simulates_haltsIn (M : CanonicalDetSpaceTM) (hDet : M.tm.IsDet)
    (x : Word) (hSB : (M.tm.toATM x).SpaceBound TCfg.size ((x.length + 2) ^ M.deg) M.tm.init) :
    ∀ (t : ℕ) (c : TCfg (Fin (M.numQ + 1)) (Fin (M.numG + 1)))
      (r : ℕ) (_hreach : (M.tm.toATM x).Reach r M.tm.init c)
      (hi : c.ihead ≤ x.length) (hs : c.size ≤ (x.length + 2) ^ M.deg),
      (M.tm.toATM x).HaltsIn t c →
      let cEnd := (detStep M x)^[t] (toDetCfg M x c hi hs)
      detStep M x cEnd = cEnd ∧ detAccept M cEnd = (M.tm.toATM x).eval t c := by
  intro t; induction t with
  | zero =>
    intro c r _ hi hs hH
    rcases hH with hacc | hrej
    · exact ⟨detStep_fixed_of_halting M x _ (Or.inl hacc),
        by simp [detAccept, toDetCfg, ATM.eval, TapeATM.toATM, hacc]⟩
    · exact ⟨detStep_fixed_of_halting M x _ (Or.inr hrej),
        by simp [detAccept, toDetCfg, ATM.eval, TapeATM.toATM, hrej]⟩
  | succ t ih =>
    intro c r hreach hi hs hH
    cases hm : M.tm.mode c.state with
    | acc =>
      have hfix := detStep_fixed_of_halting M x (toDetCfg M x c hi hs) (Or.inl hm)
      have hstay : ∀ k, (detStep M x)^[k] (toDetCfg M x c hi hs) = toDetCfg M x c hi hs := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply', ihk, hfix]
      refine ⟨by rw [hstay]; exact hfix, by rw [hstay]; simp [detAccept, toDetCfg, ATM.eval, TapeATM.toATM, hm]⟩
    | rej =>
      have hfix := detStep_fixed_of_halting M x (toDetCfg M x c hi hs) (Or.inr hm)
      have hstay : ∀ k, (detStep M x)^[k] (toDetCfg M x c hi hs) = toDetCfg M x c hi hs := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply', ihk, hfix]
      refine ⟨by rw [hstay]; exact hfix, by rw [hstay]; simp [detAccept, toDetCfg, ATM.eval, TapeATM.toATM, hm]⟩
    | univ => exact absurd hm (hDet.1 c.state)
    | exist =>
      have hnextH : ∀ d ∈ (M.tm.toATM x).next c, (M.tm.toATM x).HaltsIn t d := by
        rcases hH with h | h | h
        · simp [TapeATM.toATM, hm] at h
        · simp [TapeATM.toATM, hm] at h
        · exact h
      have hdel_le := hDet.2 c.state x[c.ihead]? (c.tape.getD c.whead M.tm.blank)
      cases hdel : M.tm.delta c.state x[c.ihead]? (c.tape.getD c.whead M.tm.blank) with
      | nil =>
        have hstep1 : detStep M x (toDetCfg M x c hi hs) = { toDetCfg M x c hi hs with dead := true } := by
          unfold detStep toDetCfg
          simp only [Bool.false_eq_true, ↓reduceIte, hm, hdel]
        have hfix : detStep M x { toDetCfg M x c hi hs with dead := true } =
            { toDetCfg M x c hi hs with dead := true } :=
          detStep_fixed_of_dead M x _ rfl
        have hstay : ∀ k, (detStep M x)^[k] { toDetCfg M x c hi hs with dead := true } =
            { toDetCfg M x c hi hs with dead := true } := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk => rw [Function.iterate_succ_apply', ihk, hfix]
        simp only [Function.iterate_succ_apply, hstep1, hstay]
        refine ⟨hfix, ?_⟩
        unfold detAccept ATM.eval TapeATM.toATM
        simp only [Bool.not_true, Bool.false_and, hm, hdel, List.map_nil, List.any_nil]
      | cons tr rest =>
        have hrest_nil : rest = [] := by
          rw [hdel] at hdel_le; cases rest with | nil => rfl | cons _ _ => simp at hdel_le
        subst hrest_nil
        rcases tr with ⟨q', a, di, dw⟩
        let d := M.tm.applyTr x.length c (q', a, di, dw)
        have hd_mem : d ∈ (M.tm.toATM x).next c := by
          dsimp only [d, TapeATM.toATM]
          rw [hdel]; simp
        have hreach_d : (M.tm.toATM x).Reach (r + 1) M.tm.init d :=
          atm_reach_trans hreach (.step (Or.inl (by simp [TapeATM.toATM, hm])) hd_mem (.refl d))
        have hd_size : d.size ≤ (x.length + 2) ^ M.deg := hSB (r + 1) d hreach_d
        have hd_ihead : d.ihead ≤ x.length := M.tm.ihead_succ_le x hd_mem
        have hw'_lt : dw.move c.whead < (x.length + 2) ^ M.deg := by
          dsimp only [d, TapeATM.applyTr, TCfg.size] at hd_size; omega
        have hstep1 : detStep M x (toDetCfg M x c hi hs) = toDetCfg M x d hd_ihead hd_size := by
          unfold detStep toDetCfg
          simp only [Bool.false_eq_true, ↓reduceIte, hm, hdel, hw'_lt, ↓reduceDIte]
          congr 1
          funext j
          simp only [d, TapeATM.applyTr, getD_writeAt_eq]
          by_cases hje : j.val = c.whead
          · have hfin : j = ⟨c.whead, by unfold TCfg.size at hs; omega⟩ := Fin.ext hje
            simp [hje, hfin]
          · have hfin : j ≠ ⟨c.whead, by unfold TCfg.size at hs; omega⟩ := fun h => hje (congrArg Fin.val h)
            simp [hje, hfin]
        have heval_eq : (M.tm.toATM x).eval (t + 1) c = (M.tm.toATM x).eval t d := by
          dsimp only [ATM.eval, TapeATM.toATM]
          rw [hm, hdel]
          simp [d]
        simp only [Function.iterate_succ_apply, hstep1, heval_eq]
        exact ih d (r + 1) hreach_d hd_ihead hd_size (hnextH d hd_mem)

/-- Exact fixed-width one-hot encoding of `k < m` (`m` bits with a single `true` at index `k`). -/
private def encOneHot (m k : ℕ) : Word :=
  List.replicate k false ++ [true] ++ List.replicate (m - 1 - k) false

private theorem encOneHot_length {m k : ℕ} (hk : k < m) : (encOneHot m k).length = m := by
  simp [encOneHot]; omega

private theorem encOneHot_getD {m k j : ℕ} (hk : k < m) :
    (encOneHot m k).getD j false = decide (j = k) := by
  simp only [encOneHot, List.getD_eq_getElem?_getD, List.append_assoc]
  by_cases h1 : j < k
  · rw [List.getElem?_append_left (by simp [h1]), List.getElem?_replicate]
    simp [h1, show j ≠ k by omega]
  · rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
    by_cases h2 : j = k
    · subst h2; simp
    · have hgt : 1 ≤ j - k := by omega
      rw [show [true] ++ List.replicate (m - 1 - k) false = true :: List.replicate (m - 1 - k) false from rfl,
          show j - k = (j - k - 1) + 1 by omega, List.getElem?_cons_succ]
      by_cases h3 : j - k - 1 < m - 1 - k
      · simp [h2, h3]
      · rw [List.getElem?_eq_none (by simp; omega)]; simp [h2]

private theorem encOneHot_injective {m k₁ k₂ : ℕ} (h1 : k₁ < m) (h2 : k₂ < m)
    (heq : encOneHot m k₁ = encOneHot m k₂) : k₁ = k₂ := by
  have h := congrArg (fun w => w.getD k₁ false) heq
  rw [encOneHot_getD h1, encOneHot_getD h2] at h
  exact of_decide_eq_true (by simpa using h.symm)

private def decOneHot (m : ℕ) (w : Word) : Option (Fin m) :=
  let k := (w.takeWhile (· == false)).length
  if h : k < m ∧ w = encOneHot m k then some ⟨k, h.1⟩ else none

private theorem decOneHot_encOneHot {m : ℕ} (k : Fin m) :
    decOneHot m (encOneHot m k.val) = some k := by
  have htw : (encOneHot m k.val).takeWhile (· == false) = List.replicate k.val false := by
    unfold encOneHot
    rw [List.append_assoc]
    induction k.val with
    | zero => simp
    | succ r ih => simp [List.replicate_succ, ih]
  unfold decOneHot
  simp only [htw, List.length_replicate, k.isLt, and_self, ↓reduceDIte]

private theorem decOneHot_eq_some_iff (m : ℕ) (w : Word) (k : Fin m) :
    decOneHot m w = some k ↔ w = encOneHot m k.val := by
  constructor
  · intro h
    unfold decOneHot at h
    dsimp only at h
    split_ifs at h with hc
    · injection h with hk; subst hk; exact hc.2
  · rintro rfl; exact decOneHot_encOneHot k

private def encDetCfg {q g S n : ℕ} (c : DetCfg q g S n) : Word :=
  [c.dead] ++
    encOneHot (q + 1) c.state.val ++
    encOneHot (n + 1) c.ihead.val ++
    encOneHot S c.whead.val ++
    (List.finRange S).flatMap (fun j => encOneHot (g + 1) (c.tape j).val)

private theorem flatMap_encOneHot_length {g S : ℕ} (tape : Fin S → Fin (g + 1)) :
    ((List.finRange S).flatMap (fun j => encOneHot (g + 1) (tape j).val)).length = S * (g + 1) := by
  rw [List.length_flatMap]
  have hmap : ((List.finRange S).map (fun j => (encOneHot (g + 1) (tape j).val).length)) =
      List.replicate S (g + 1) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_replicate]
      exact encOneHot_length (tape _).isLt
  rw [hmap, List.sum_replicate, smul_eq_mul]

private theorem encDetCfg_length {q g S n : ℕ} (c : DetCfg q g S n) :
    (encDetCfg c).length = detSpaceWidth q g S n := by
  simp only [encDetCfg, detSpaceWidth, List.length_append, List.length_singleton,
    encOneHot_length c.state.isLt, encOneHot_length c.ihead.isLt, encOneHot_length c.whead.isLt,
    flatMap_encOneHot_length]

private def decDetCfg (q g S n : ℕ) (w : Word) : Option (DetCfg q g S n) :=
  if w.length = detSpaceWidth q g S n then
    let dead := w.headD false
    let r1 := w.drop 1
    let stW := r1.take (q + 1)
    let r2 := r1.drop (q + 1)
    let ihW := r2.take (n + 1)
    let r3 := r2.drop (n + 1)
    let whW := r3.take S
    let tpW := r3.drop S
    match decOneHot (q + 1) stW, decOneHot (n + 1) ihW, decOneHot S whW with
    | some st, some ih, some wh =>
      if htp : ∀ j : Fin S, (decOneHot (g + 1) ((tpW.drop (j.val * (g + 1))).take (g + 1))).isSome then
        some ⟨dead, st, ih, wh, fun j =>
          (decOneHot (g + 1) ((tpW.drop (j.val * (g + 1))).take (g + 1))).get (htp j)⟩
      else none
    | _, _, _ => none
  else none

private theorem flatMap_encOneHot_slice {g S : ℕ} (tape : Fin S → Fin (g + 1)) (j : Fin S) :
    (((List.finRange S).flatMap (fun i => encOneHot (g + 1) (tape i).val)).drop
      (j.val * (g + 1))).take (g + 1) = encOneHot (g + 1) (tape j).val := by
  have haux : ∀ (l : List (Fin S)) (idx : ℕ) (hidx : idx < l.length),
      ((l.flatMap (fun i => encOneHot (g + 1) (tape i).val)).drop (idx * (g + 1))).take (g + 1) =
        encOneHot (g + 1) (tape (l[idx]'hidx)).val := by
    intro l; induction l with
    | nil => intro _ h; simp at h
    | cons a as ih =>
      intro idx hidx
      cases idx with
      | zero =>
        simp only [Nat.zero_mul, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
        exact List.take_left' (encOneHot_length (tape a).isLt)
      | succ idx =>
        simp only [List.flatMap_cons, Nat.succ_mul, Nat.add_comm (idx * (g + 1)),
          ← List.drop_drop, List.drop_left' (encOneHot_length (tape a).isLt),
          List.getElem_cons_succ]
        exact ih idx (by simp at hidx; omega)
  have hlt : j.val < (List.finRange S).length := by simp [j.isLt]
  simpa using haux (List.finRange S) j.val hlt

private theorem decDetCfg_encDetCfg {q g S n : ℕ} (c : DetCfg q g S n) :
    decDetCfg q g S n (encDetCfg c) = some c := by
  unfold decDetCfg
  simp only [encDetCfg_length c, ↓reduceIte]
  have h1 : (encDetCfg c).headD false = c.dead := rfl
  have hr1 : (encDetCfg c).drop 1 =
      encOneHot (q + 1) c.state.val ++
      (encOneHot (n + 1) c.ihead.val ++
       (encOneHot S c.whead.val ++
        (List.finRange S).flatMap (fun j => encOneHot (g + 1) (c.tape j).val))) := by
    simp [encDetCfg, List.append_assoc]
  have hst : ((encDetCfg c).drop 1).take (q + 1) = encOneHot (q + 1) c.state.val := by
    rw [hr1]; exact List.take_left' (encOneHot_length c.state.isLt)
  have hr2 : ((encDetCfg c).drop 1).drop (q + 1) =
      encOneHot (n + 1) c.ihead.val ++
      (encOneHot S c.whead.val ++
       (List.finRange S).flatMap (fun j => encOneHot (g + 1) (c.tape j).val)) := by
    rw [hr1]; exact List.drop_left' (encOneHot_length c.state.isLt)
  have hih : (((encDetCfg c).drop 1).drop (q + 1)).take (n + 1) = encOneHot (n + 1) c.ihead.val := by
    rw [hr2]; exact List.take_left' (encOneHot_length c.ihead.isLt)
  have hr3 : (((encDetCfg c).drop 1).drop (q + 1)).drop (n + 1) =
      encOneHot S c.whead.val ++
      (List.finRange S).flatMap (fun j => encOneHot (g + 1) (c.tape j).val) := by
    rw [hr2]; exact List.drop_left' (encOneHot_length c.ihead.isLt)
  have hwh : ((((encDetCfg c).drop 1).drop (q + 1)).drop (n + 1)).take S = encOneHot S c.whead.val := by
    rw [hr3]; exact List.take_left' (encOneHot_length c.whead.isLt)
  have htpW : ((((encDetCfg c).drop 1).drop (q + 1)).drop (n + 1)).drop S =
      (List.finRange S).flatMap (fun j => encOneHot (g + 1) (c.tape j).val) := by
    rw [hr3]; exact List.drop_left' (encOneHot_length c.whead.isLt)
  rw [h1, hst, hih, hwh, htpW, decOneHot_encOneHot, decOneHot_encOneHot, decOneHot_encOneHot]
  have htp : ∀ j : Fin S,
      (decOneHot (g + 1)
        ((((List.finRange S).flatMap (fun i => encOneHot (g + 1) (c.tape i).val)).drop
          (j.val * (g + 1))).take (g + 1))).isSome := fun j => by
    rw [flatMap_encOneHot_slice c.tape j, decOneHot_encOneHot]; rfl
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true htp)]
  congr 1; cases c; congr 1
  funext j
  simp [flatMap_encOneHot_slice, decOneHot_encOneHot]

private theorem decDetCfg_sound {q g S n : ℕ} {v : Word} {c : DetCfg q g S n}
    (hdec : decDetCfg q g S n v = some c) : v = encDetCfg c := by
  unfold decDetCfg at hdec
  by_cases hlen : v.length = detSpaceWidth q g S n
  · simp only [hlen, ↓reduceIte] at hdec
    cases h1 : decOneHot (q + 1) ((v.drop 1).take (q + 1)) with
    | none => simp only [h1] at hdec; cases hdec
    | some st =>
      cases h2 : decOneHot (n + 1) (((v.drop 1).drop (q + 1)).take (n + 1)) with
      | none => simp only [h1, h2] at hdec; cases hdec
      | some ih =>
        cases h3 : decOneHot S ((((v.drop 1).drop (q + 1)).drop (n + 1)).take S) with
        | none => simp only [h1, h2, h3] at hdec; cases hdec
        | some wh =>
          simp only [h1, h2, h3] at hdec
          by_cases htp : ∀ j : Fin S,
              (decOneHot (g + 1)
                ((((((v.drop 1).drop (q + 1)).drop (n + 1)).drop S).drop (j.val * (g + 1))).take (g + 1))).isSome
          · simp only [htp, implies_true, ↓reduceDIte, Option.some.injEq] at hdec
            subst hdec
            have hv0 : v = [v.headD false] ++ v.drop 1 := by
              cases v with
              | nil => simp [detSpaceWidth] at hlen; omega
              | cons _ _ => rfl
            have hstE := (decOneHot_eq_some_iff _ _ _).mp h1
            have hihE := (decOneHot_eq_some_iff _ _ _).mp h2
            have hwhE := (decOneHot_eq_some_iff _ _ _).mp h3
            set tp := (((v.drop 1).drop (q + 1)).drop (n + 1)).drop S
            set tapeFn : Fin S → Fin (g + 1) := fun j =>
              (decOneHot (g + 1) ((tp.drop (j.val * (g + 1))).take (g + 1))).get (htp j)
            have htp_eq : tp = (List.finRange S).flatMap (fun j => encOneHot (g + 1) (tapeFn j).val) := by
              have htplen : tp.length = S * (g + 1) := by
                simp only [tp, List.length_drop, hlen, detSpaceWidth]; omega
              apply List.ext_getElem
              · rw [htplen, flatMap_encOneHot_length]
              · intro idx hlt1 hlt2
                set jv := idx / (g + 1)
                set rv := idx % (g + 1)
                have hjlt : jv < S := by
                  rw [htplen] at hlt1; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
                have hrlt : rv < g + 1 := Nat.mod_lt _ (Nat.succ_pos _)
                let j : Fin S := ⟨jv, hjlt⟩
                have hsl := flatMap_encOneHot_slice tapeFn j
                have hchunk : (tp.drop (jv * (g + 1))).take (g + 1) = encOneHot (g + 1) (tapeFn j).val := by
                  have hsome : decOneHot (g + 1) ((tp.drop (jv * (g + 1))).take (g + 1)) = some (tapeFn j) :=
                    (Option.some_get (htp j)).symm
                  exact (decOneHot_eq_some_iff _ _ _).mp hsome
                have hidx : idx = jv * (g + 1) + rv := by
                  rw [Nat.mul_comm]; exact (Nat.div_add_mod idx (g + 1)).symm
                let chL := (tp.drop (jv * (g + 1))).take (g + 1)
                have hL : tp[idx]'hlt1 = chL[rv]'(by rw [show chL = encOneHot (g + 1) (tapeFn j).val from hchunk,
                    encOneHot_length (tapeFn j).isLt]; exact hrlt) := by
                  simp [chL, List.getElem_take, List.getElem_drop, ← hidx]
                let fm := (List.finRange S).flatMap (fun i => encOneHot (g + 1) (tapeFn i).val)
                let chR := (fm.drop (jv * (g + 1))).take (g + 1)
                have hR : fm[idx]'hlt2 = chR[rv]'(by rw [show chR = encOneHot (g + 1) (tapeFn j).val from hsl,
                    encOneHot_length (tapeFn j).isLt]; exact hrlt) := by
                  simp [chR, fm, List.getElem_take, List.getElem_drop, ← hidx]
                have hchEq : chL = chR := hchunk.trans hsl.symm
                rw [hL]; change chL[rv]'_ = fm[idx]'hlt2; rw [hR]
                simp only [hchEq]
            have hsplit3 : ((v.drop 1).drop (q + 1)).drop (n + 1) =
                ((((v.drop 1).drop (q + 1)).drop (n + 1)).take S) ++ tp :=
              (List.take_append_drop S (((v.drop 1).drop (q + 1)).drop (n + 1))).symm
            have hsplit2 : (v.drop 1).drop (q + 1) =
                (((v.drop 1).drop (q + 1)).take (n + 1)) ++
                  ((((v.drop 1).drop (q + 1)).drop (n + 1)).take S ++ tp) := by
              rw [← hsplit3]; exact (List.take_append_drop (n + 1) _).symm
            have hsplit1 : v.drop 1 =
                ((v.drop 1).take (q + 1)) ++
                  ((((v.drop 1).drop (q + 1)).take (n + 1)) ++
                    ((((v.drop 1).drop (q + 1)).drop (n + 1)).take S ++ tp)) := by
              rw [← hsplit2]; exact (List.take_append_drop (q + 1) _).symm
            unfold encDetCfg; dsimp only
            rw [← hstE, ← hihE, ← hwhE, ← htp_eq]
            conv_lhs => rw [hv0, hsplit1]
            simp only [List.append_assoc]
          · simp only [htp, ↓reduceDIte] at hdec; cases hdec
  · simp only [hlen, ↓reduceIte] at hdec; cases hdec

/-- Packages a `CanonicalDetSpaceTM` as a `CF91A5CommutatorAndSafeStorageCore.ClockedSpaceMachine`
with one-hot space width `B(n) = detSpaceWidth M.numQ M.numG ((n + 2) ^ M.deg) n` and step
exponent `E(n) = B(n)`. -/
private def detSpaceMachine (M : CanonicalDetSpaceTM) : ClockedSpaceMachine where
  spaceBound n := detSpaceWidth M.numQ M.numG ((n + 2) ^ M.deg) n
  spaceBound_poly := by
    unfold detSpaceWidth
    have hS : PolyBounded (fun n => (n + 2) ^ M.deg) :=
      polyBounded_pow (polyBounded_add_const polyBounded_id 2) M.deg
    exact polyBounded_add
      (polyBounded_add
        (polyBounded_add (polyBounded_add (polyBounded_const 1) (polyBounded_const (M.numQ + 1)))
          (polyBounded_add_const polyBounded_id 1))
        hS)
      (polyBounded_mul hS (polyBounded_const (M.numG + 1)))
  expBound n := detSpaceWidth M.numQ M.numG ((n + 2) ^ M.deg) n
  expBound_poly := by
    unfold detSpaceWidth
    have hS : PolyBounded (fun n => (n + 2) ^ M.deg) :=
      polyBounded_pow (polyBounded_add_const polyBounded_id 2) M.deg
    exact polyBounded_add
      (polyBounded_add
        (polyBounded_add (polyBounded_add (polyBounded_const 1) (polyBounded_const (M.numQ + 1)))
          (polyBounded_add_const polyBounded_id 1))
        hS)
      (polyBounded_mul hS (polyBounded_const (M.numG + 1)))
  Cfg x := DetCfg M.numQ M.numG ((x.length + 2) ^ M.deg) x.length
  init x := detInit M x
  step x := detStep M x
  accept _ := detAccept M
  encode _ := encDetCfg
  decode x := decDetCfg M.numQ M.numG ((x.length + 2) ^ M.deg) x.length
  encode_length _ := encDetCfg_length
  decode_encode _ := decDetCfg_encDetCfg

private theorem detSpaceMachine_run_eq (M : CanonicalDetSpaceTM) (hDet : M.tm.IsDet)
    {L : List Bool → Bool} (hDec : M.tm.DecidesInSpace (fun n => (n + 2) ^ M.deg) L)
    (x : Word) :
    (detSpaceMachine M).run x = L x := by
  obtain ⟨⟨t, hH⟩, hSB, hAcc⟩ := hDec x
  have hinit_i : M.tm.init.ihead ≤ x.length := Nat.zero_le _
  have hinit_s : M.tm.init.size ≤ (x.length + 2) ^ M.deg := by
    rw [TapeATM.init_size]; exact Nat.one_le_pow _ _ (by omega)
  have hsim := detStep_simulates_haltsIn M hDet x hSB t M.tm.init 0 (.refl _) hinit_i hinit_s hH
  have htoInit : toDetCfg M x M.tm.init hinit_i hinit_s = detInit M x := by
    simp [toDetCfg, detInit, TapeATM.init]
  rw [htoInit] at hsim
  have hcard : Fintype.card (DetCfg M.numQ M.numG ((x.length + 2) ^ M.deg) x.length) ≤
      2 ^ detSpaceWidth M.numQ M.numG ((x.length + 2) ^ M.deg) x.length :=
    le_of_lt (card_detCfg_lt_two_pow _ _ _ _)
  have hiter := iterate_fixed_of_exists_fixed (detStep M x) (detInit M x) t hsim.1 _ hcard
  change detAccept M ((detStep M x)^[2 ^ detSpaceWidth M.numQ M.numG ((x.length + 2) ^ M.deg) x.length]
    (detInit M x)) = L x
  rw [hiter, hsim.2]
  have hiff : (M.tm.toATM x).eval t M.tm.init = true ↔ L x = true := by
    rw [← (M.tm.toATM x).accepts_iff_eval_of_haltsIn hH]; exact hAcc
  cases h1 : (M.tm.toATM x).eval t M.tm.init <;> cases h2 : L x <;> simp_all

/-! ### `CorePolyTimeFn` One-Hot Operations and Savitch Step Evaluator -/

private def isOneHotStep (b : Bool) (st : Word) : Word :=
  if b then
    if st == [false, false] then [false, true]
    else [true, false]
  else st

private def isOneHotW (w : Word) : Bool :=
  w.foldl (fun st b => isOneHotStep b st) [false, false] == [false, true]

private theorem isOneHotW_fold_spec (w : Word) :
    (w.foldl (fun st b => isOneHotStep b st) [false, false] = [false, false] ↔
      w = List.replicate w.length false) ∧
    (w.foldl (fun st b => isOneHotStep b st) [false, false] = [false, true] ↔
      ∃ k < w.length, w = encOneHot w.length k) := by
  have hgen : ∀ (xs : Word) (st : Word),
      (st = [false, false] →
        (xs.foldl (fun s b => isOneHotStep b s) st = [false, false] ↔ xs = List.replicate xs.length false) ∧
        (xs.foldl (fun s b => isOneHotStep b s) st = [false, true] ↔ ∃ k < xs.length, xs = encOneHot xs.length k)) ∧
      (st = [false, true] →
        xs.foldl (fun s b => isOneHotStep b s) st ≠ [false, false] ∧
        (xs.foldl (fun s b => isOneHotStep b s) st = [false, true] ↔ xs = List.replicate xs.length false)) ∧
      (st = [true, false] →
        xs.foldl (fun s b => isOneHotStep b s) st = [true, false]) := by
    intro xs; induction xs with
    | nil =>
      intro st
      refine ⟨fun h => by subst h; simp, fun h => by subst h; simp, fun h => by subst h; rfl⟩
    | cons b bs ih =>
      intro st
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · subst h
        cases b with
        | false =>
          have hstep : isOneHotStep false [false, false] = [false, false] := rfl
          simp only [List.foldl_cons, hstep]
          have hrec := (ih [false, false]).1 rfl
          refine ⟨by
            rw [hrec.1]
            exact ⟨fun he => by rw [List.length_cons, List.replicate_succ, ← he],
              fun he => by rw [List.length_cons, List.replicate_succ] at he; exact (List.cons.inj he).2⟩, ?_⟩
          rw [hrec.2]
          constructor
          · rintro ⟨k, hk, he⟩
            refine ⟨k + 1, by simp; omega, ?_⟩
            conv_lhs => rw [he]
            simp only [encOneHot, List.length_cons, List.replicate_succ, List.cons_append,
              show bs.length + 1 - 1 - (k + 1) = bs.length - 1 - k by omega]
          · rintro ⟨k, hk, he⟩
            cases k with
            | zero => simp [encOneHot] at he
            | succ k' =>
              simp only [List.length_cons, encOneHot, List.replicate_succ, List.cons_append,
                List.cons.injEq, true_and] at hk he
              exact ⟨k', by omega, by
                rw [encOneHot, show bs.length - 1 - k' = bs.length + 1 - 1 - (k' + 1) by omega]
                exact he⟩
        | true =>
          have hstep : isOneHotStep true [false, false] = [false, true] := rfl
          simp only [List.foldl_cons, hstep]
          have hrec := (ih [false, true]).2.1 rfl
          refine ⟨⟨fun h0 => absurd h0 hrec.1, fun h0 => by simp [List.replicate_succ] at h0⟩, ?_⟩
          rw [hrec.2]
          constructor
          · intro he
            exact ⟨0, Nat.zero_lt_succ _, by rw [he]; simp [encOneHot]⟩
          · rintro ⟨k, hk, he⟩
            cases k with
            | zero => simpa [encOneHot] using he
            | succ k' => simp [encOneHot, List.replicate_succ] at he
      · subst h
        cases b with
        | false =>
          have hstep : isOneHotStep false [false, true] = [false, true] := rfl
          simp only [List.foldl_cons, hstep]
          have hrec := (ih [false, true]).2.1 rfl
          exact ⟨hrec.1, by
            rw [hrec.2]
            exact ⟨fun he => by rw [List.length_cons, List.replicate_succ, ← he],
              fun he => by rw [List.length_cons, List.replicate_succ] at he; exact (List.cons.inj he).2⟩⟩
        | true =>
          have hstep : isOneHotStep true [false, true] = [true, false] := rfl
          simp only [List.foldl_cons, hstep, (ih [true, false]).2.2 rfl]
          refine ⟨by decide, ⟨(fun h => by cases h), fun h => ?_⟩⟩
          rw [List.length_cons, List.replicate_succ] at h; cases h
      · subst h
        have hstep : isOneHotStep b [true, false] = [true, false] := by cases b <;> rfl
        simp only [List.foldl_cons, hstep, (ih [true, false]).2.2 rfl]
  exact (hgen w [false, false]).1 rfl

private theorem isOneHotW_eq_true_iff (w : Word) :
    isOneHotW w = true ↔ ∃ k < w.length, w = encOneHot w.length k := by
  unfold isOneHotW
  rw [beq_iff_eq]
  exact (isOneHotW_fold_spec w).2

private theorem core_isOneHotW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [isOneHotW (f u)]) := by
  let step : Bool → Word → Word → Word := fun b st _ => isOneHotStep b st
  have hb : CorePolyTimeFn (fun p => [(fstWord p).headD false]) := core_headD_of core_fst
  have hst : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hb
      (core_iteBool (core_eq hst (core_const [false, false]))
        (core_const [false, true]) (core_const [true, false]))
      hst).of_eq fun _ => rfl
  have hloop := core_loopBits_bounded hf (core_const [false, false]) hstep
    (fun _ acc => acc.length = 2) 2 0 (fun _ => rfl)
    (fun _ b acc hl => by
      refine ⟨by simp [hl], ?_⟩
      dsimp only [step]; unfold isOneHotStep; split_ifs <;> simp [hl])
  exact (core_eq hloop (core_const [false, true])).of_eq fun _ => rfl

private def validTapeOHW (g : ℕ) (sU tapeOH : Word) : Bool :=
  (tapeOH.length == sU.length * (g + 1)) &&
    (fstWord (sU.foldl (fun acc _ =>
      let ok := (fstWord acc).headD false
      let rem := sndWord acc
      pairWord [ok && isOneHotW (rem.take (g + 1))] (rem.drop (g + 1)))
      (pairWord [true] tapeOH))).headD false

private theorem validTapeOHW_eq_true_iff (g : ℕ) (sU tapeOH : Word) :
    validTapeOHW g sU tapeOH = true ↔
      tapeOH.length = sU.length * (g + 1) ∧
      ∀ j : Fin sU.length, (decOneHot (g + 1) ((tapeOH.drop (j.val * (g + 1))).take (g + 1))).isSome := by
  let stepF : Word → Bool → Word := fun acc _ =>
    let ok := (fstWord acc).headD false
    let rem := sndWord acc
    pairWord [ok && isOneHotW (rem.take (g + 1))] (rem.drop (g + 1))
  have hfold : ∀ (ys : Word) (ok : Bool) (rem : Word), rem.length = ys.length * (g + 1) →
      ((fstWord (ys.foldl stepF (pairWord [ok] rem))).headD false = true ↔
        ok = true ∧ ∀ j : Fin ys.length,
          (decOneHot (g + 1) ((rem.drop (j.val * (g + 1))).take (g + 1))).isSome) := by
    intro ys; induction ys with
    | nil =>
      intro ok rem _
      simp only [List.foldl_nil, fstWord_pairWord, List.headD_cons, List.length_nil]
      exact ⟨fun h => ⟨h, fun j => Fin.elim0 j⟩, fun h => h.1⟩
    | cons _ ys ih =>
      intro ok rem hlen
      simp only [List.foldl_cons, stepF, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
      have hrem_len : (rem.drop (g + 1)).length = ys.length * (g + 1) := by
        simp only [List.length_drop, List.length_cons, Nat.succ_mul] at hlen ⊢; omega
      rw [ih _ _ hrem_len, Bool.and_eq_true]
      have htake_len : (rem.take (g + 1)).length = g + 1 := by
        simp only [List.length_take, List.length_cons, Nat.succ_mul] at hlen ⊢; omega
      have h0 : isOneHotW (rem.take (g + 1)) = true ↔
          (decOneHot (g + 1) (rem.take (g + 1))).isSome := by
        rw [isOneHotW_eq_true_iff, htake_len]
        constructor
        · rintro ⟨k, hk, he⟩
          have : decOneHot (g + 1) (rem.take (g + 1)) = some ⟨k, hk⟩ :=
            (decOneHot_eq_some_iff _ _ _).mpr he
          rw [this]; rfl
        · intro hs
          cases hd : decOneHot (g + 1) (rem.take (g + 1)) with
          | none => simp [hd] at hs
          | some k => exact ⟨k.val, k.isLt, (decOneHot_eq_some_iff _ _ _).mp hd⟩
      rw [h0]
      constructor
      · rintro ⟨⟨hok, hhead⟩, htail⟩
        refine ⟨hok, fun j => ?_⟩
        cases j using Fin.cases with
        | zero => simpa using hhead
        | succ j' =>
          have hj := htail j'
          simpa [Nat.succ_mul, Nat.add_comm (j'.val * (g + 1)), List.drop_drop] using hj
      · rintro ⟨hok, hall⟩
        refine ⟨⟨hok, by simpa using hall ⟨0, Nat.zero_lt_succ _⟩⟩, fun j' => ?_⟩
        have hj := hall j'.succ
        simpa [Nat.succ_mul, Nat.add_comm (j'.val * (g + 1)), List.drop_drop] using hj
  unfold validTapeOHW
  rw [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hl, hf⟩
    exact ⟨hl, ((hfold sU true tapeOH hl).mp hf).2⟩
  · rintro ⟨hl, hall⟩
    exact ⟨hl, (hfold sU true tapeOH hl).mpr ⟨rfl, hall⟩⟩

private theorem core_validTapeOHW (g : ℕ) {sFn tFn : Word → Word}
    (hs : CorePolyTimeFn sFn) (ht : CorePolyTimeFn tFn) :
    CorePolyTimeFn (fun u => [validTapeOHW g (sFn u) (tFn u)]) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    pairWord [(fstWord acc).headD false && isOneHotW ((sndWord acc).take (g + 1))]
      ((sndWord acc).drop (g + 1))
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hok := core_headD_of (core_fst_of hacc)
  have hrem := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pair (core_andB_of hok (core_isOneHotW (core_take_const hrem (g + 1))))
      (core_drop_const hrem (g + 1))).of_eq fun _ => rfl
  rcases ht with ⟨wt⟩
  have hloop := core_loopBits_bounded hs (core_pair (core_const [true]) ⟨wt⟩) hstep
    (fun u acc => ∃ b rem, acc = pairWord [b] rem ∧ rem.length ≤ (tFn u).length)
    (wt.coeff + 4) wt.deg (fun u => ⟨true, tFn u, rfl, le_rfl⟩)
    (fun u _ acc ⟨b, rem, hacc, hl⟩ => by
      subst hacc
      have htl := wt.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wt.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      refine ⟨by rw [pairWord_length, Nat.add_mul]; simp; omega,
        ⟨b && isOneHotW (rem.take (g + 1)), rem.drop (g + 1),
          by simp [step, fstWord_pairWord, sndWord_pairWord], by simp; omega⟩⟩)
  have hlenEq : CorePolyTimeFn (fun u => [(tFn u).length == (sFn u).length * (g + 1)]) :=
    (core_eq (core_repTrue_of ⟨wt⟩) (core_unaryLenMul hs (core_const (List.replicate (g + 1) true)))).of_eq
      fun u => by
        simp only [List.length_replicate]
        by_cases h : (tFn u).length = (sFn u).length * (g + 1)
        · simp [h]
        · have hne : List.replicate (tFn u).length true ≠ List.replicate ((sFn u).length * (g + 1)) true := by
            intro heq; exact h (by simpa using congrArg List.length heq)
          rw [beq_false_of_ne hne, beq_false_of_ne h]
  exact (core_andB_of hlenEq (core_headD_of (core_fst_of hloop))).of_eq fun u => by
    unfold validTapeOHW; simp [step]

private def readInputOHW (x iheadOH : Word) : Word :=
  fstWord (x.foldl (fun acc _ =>
    let code := fstWord acc
    let r := sndWord acc
    let remX := fstWord r
    let remI := sndWord r
    let code' := if remI.headD false then (if remX.headD false then [true, true] else [true, false]) else code
    pairWord code' (pairWord remX.tail remI.tail))
    (pairWord [false, false] (pairWord x iheadOH)))

private theorem readInputOHW_eq (x : Word) (i : Fin (x.length + 1)) :
    readInputOHW x (encOneHot (x.length + 1) i.val) =
      match x[i.val]? with
      | none => [false, false]
      | some false => [true, false]
      | some true => [true, true] := by
  let stepF : Word → Bool → Word := fun acc _ =>
    let code := fstWord acc
    let r := sndWord acc
    let remX := fstWord r
    let remI := sndWord r
    let code' := if remI.headD false then (if remX.headD false then [true, true] else [true, false]) else code
    pairWord code' (pairWord remX.tail remI.tail)
  have hfold : ∀ (xs : Word) (code : Word) (k : ℕ) (hk : k ≤ xs.length),
      fstWord (xs.foldl stepF (pairWord code (pairWord xs (encOneHot (xs.length + 1) k)))) =
        match xs[k]? with
        | none => code
        | some false => [true, false]
        | some true => [true, true] := by
    intro xs; induction xs with
    | nil =>
      intro code k hk; simp only [List.length_nil] at hk; have : k = 0 := by omega
      subst this; simp [encOneHot]
    | cons b bs ih =>
      intro code k hk
      simp only [List.foldl_cons, stepF, fstWord_pairWord, sndWord_pairWord, List.tail_cons,
        List.headD_cons]
      cases k with
      | zero =>
        have hhd : (encOneHot ((b :: bs).length + 1) 0).headD false = true := rfl
        have htl : (encOneHot ((b :: bs).length + 1) 0).tail = List.replicate (bs.length + 1) false := by
          simp [encOneHot]
        rw [hhd, htl]
        have hstay : ∀ (zs : Word) (c0 : Word) (rZ : Word) (m : ℕ),
            fstWord (zs.foldl stepF (pairWord c0 (pairWord rZ (List.replicate m false)))) = c0 := by
          intro zs; induction zs with
          | nil => intro c0 _ _; simp [fstWord_pairWord]
          | cons _ zs ihz =>
            intro c0 rZ m
            cases m with
            | zero =>
              simp only [List.foldl_cons, stepF, fstWord_pairWord, sndWord_pairWord,
                List.replicate_zero, List.headD_nil, List.tail_nil, Bool.false_eq_true, ↓reduceIte]
              exact ihz c0 rZ.tail 0
            | succ m =>
              simp only [List.foldl_cons, stepF, fstWord_pairWord, sndWord_pairWord,
                List.replicate_succ, List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte]
              exact ihz c0 rZ.tail m
        simp only [↓reduceIte]
        change fstWord (bs.foldl stepF _) = _
        rw [hstay]
        cases b <;> rfl
      | succ k' =>
        have hhd : (encOneHot ((b :: bs).length + 1) (k' + 1)).headD false = false := by
          simp [encOneHot, List.replicate_succ]
        have htl : (encOneHot ((b :: bs).length + 1) (k' + 1)).tail = encOneHot (bs.length + 1) k' := by
          simp [encOneHot, List.replicate_succ]
        rw [hhd, htl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih code k' (by simp at hk; omega)
  exact hfold x [false, false] i.val (Nat.lt_succ_iff.mp i.isLt)

private theorem core_readInputOHW {xFn iFn : Word → Word}
    (hx : CorePolyTimeFn xFn) (hi : CorePolyTimeFn iFn) :
    CorePolyTimeFn (fun u => readInputOHW (xFn u) (iFn u)) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let code := fstWord acc
    let r := sndWord acc
    let remX := fstWord r
    let remI := sndWord r
    let code' := if remI.headD false then (if remX.headD false then [true, true] else [true, false]) else code
    pairWord code' (pairWord remX.tail remI.tail)
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hcode := core_fst_of hacc
  have hr := core_snd_of hacc
  have hrx := core_fst_of hr
  have hri := core_snd_of hr
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pair
      (core_iteBool (core_headD_of hri)
        (core_iteBool (core_headD_of hrx) (core_const [true, true]) (core_const [true, false]))
        hcode)
      (core_pair (core_tailW_of hrx) (core_tailW_of hri))).of_eq fun _ => rfl
  rcases hx with ⟨wx⟩; rcases hi with ⟨wi⟩
  have hloop := core_loopBits_bounded ⟨wx⟩
    (core_pair (core_const [false, false]) (core_pair ⟨wx⟩ ⟨wi⟩)) hstep
    (fun u acc => ∃ c rx ri, acc = pairWord c (pairWord rx ri) ∧
      c.length = 2 ∧ rx.length ≤ (xFn u).length ∧ ri.length ≤ (iFn u).length)
    (2 * wx.coeff + wi.coeff + 10) (max wx.deg wi.deg)
    (fun u => ⟨[false, false], xFn u, iFn u, rfl, rfl, le_rfl, le_rfl⟩)
    (fun u _ acc ⟨c, rx, ri, hacc, hc, hrx, hri⟩ => by
      subst hacc
      have hxl := wx.len_le u; have hil := wi.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ max wx.deg wi.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hpx : (u.length + 1) ^ wx.deg ≤ (u.length + 1) ^ max wx.deg wi.deg :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      have hpi : (u.length + 1) ^ wi.deg ≤ (u.length + 1) ^ max wx.deg wi.deg :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
      have hxm : wx.coeff * (u.length + 1) ^ wx.deg ≤ wx.coeff * (u.length + 1) ^ max wx.deg wi.deg :=
        Nat.mul_le_mul_left _ hpx
      have him : wi.coeff * (u.length + 1) ^ wi.deg ≤ wi.coeff * (u.length + 1) ^ max wx.deg wi.deg :=
        Nat.mul_le_mul_left _ hpi
      refine ⟨by rw [pairWord_length, pairWord_length, hc, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega, ?_⟩
      refine ⟨if ri.headD false then (if rx.headD false then [true, true] else [true, false]) else c,
        rx.tail, ri.tail, by simp [step, fstWord_pairWord, sndWord_pairWord], ?_,
        by simp; omega, by simp; omega⟩
      split_ifs <;> simp [hc])
  exact (core_fst_of hloop).of_eq fun _ => rfl

private def readTapeOHW (g : ℕ) (sU wheadOH tapeOH : Word) : Word :=
  fstWord (sU.foldl (fun acc _ =>
    let cell := fstWord acc
    let r := sndWord acc
    let remW := fstWord r
    let remT := sndWord r
    let cell' := if remW.headD false then remT.take (g + 1) else cell
    pairWord cell' (pairWord remW.tail (remT.drop (g + 1))))
    (pairWord (List.replicate (g + 1) false) (pairWord wheadOH tapeOH)))

private theorem readTapeOHW_eq {g S : ℕ} (sU : Word) (hsU : sU.length = S)
    (w : Fin S) (tape : Fin S → Fin (g + 1)) :
    readTapeOHW g sU (encOneHot S w.val)
      ((List.finRange S).flatMap (fun j => encOneHot (g + 1) (tape j).val)) =
      encOneHot (g + 1) (tape w).val := by
  let stepF : Word → Bool → Word := fun acc _ =>
    let cell := fstWord acc
    let r := sndWord acc
    let remW := fstWord r
    let remT := sndWord r
    let cell' := if remW.headD false then remT.take (g + 1) else cell
    pairWord cell' (pairWord remW.tail (remT.drop (g + 1)))
  have hstay : ∀ (zs c0 rT : Word) (m : ℕ),
      fstWord (zs.foldl stepF (pairWord c0 (pairWord (List.replicate m false) rT))) = c0 := by
    intro zs; induction zs with
    | nil => intro c0 _ _; simp [fstWord_pairWord]
    | cons _ zs ihz =>
      intro c0 rT m
      cases m with
      | zero =>
        simp only [List.foldl_cons, stepF, fstWord_pairWord, sndWord_pairWord,
          List.replicate_zero, List.headD_nil, List.tail_nil, Bool.false_eq_true, ↓reduceIte]
        exact ihz c0 (rT.drop (g + 1)) 0
      | succ m =>
        simp only [List.foldl_cons, stepF, fstWord_pairWord, sndWord_pairWord,
          List.replicate_succ, List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte]
        exact ihz c0 (rT.drop (g + 1)) m
  have hfold : ∀ (ys : Word) (l : List (Fin S)) (hyl : ys.length = l.length)
      (k : ℕ) (hk : k < l.length) (c0 : Word),
      fstWord (ys.foldl stepF (pairWord c0 (pairWord (encOneHot l.length k)
        (l.flatMap (fun j => encOneHot (g + 1) (tape j).val))))) =
        encOneHot (g + 1) (tape (l[k]'hk)).val := by
    intro ys; induction ys with
    | nil => intro l hyl _ hk _; simp at hyl; omega
    | cons _ ys ih =>
      intro l hyl k hk c0
      cases l with
      | nil => simp at hyl
      | cons a as =>
        simp only [List.foldl_cons, stepF, fstWord_pairWord, sndWord_pairWord, List.flatMap_cons,
          List.length_cons] at hyl ⊢
        cases k with
        | zero =>
          have hhd : (encOneHot (as.length + 1) 0).headD false = true := rfl
          have htl : (encOneHot (as.length + 1) 0).tail = List.replicate as.length false := by
            simp [encOneHot]
          rw [hhd, htl]
          simp only [↓reduceIte, List.take_left' (encOneHot_length (tape a).isLt)]
          change fstWord (ys.foldl stepF _) = _
          rw [hstay]
          rfl
        | succ k' =>
          have hhd : (encOneHot (as.length + 1) (k' + 1)).headD false = false := by
            simp [encOneHot, List.replicate_succ]
          have htl : (encOneHot (as.length + 1) (k' + 1)).tail = encOneHot as.length k' := by
            simp only [encOneHot, List.replicate_succ, List.cons_append, List.tail_cons,
              show as.length + 1 - 1 - (k' + 1) = as.length - 1 - k' by omega]
          rw [hhd, htl]
          simp only [Bool.false_eq_true, ↓reduceIte, List.drop_left' (encOneHot_length (tape a).isLt)]
          exact ih as (by omega) k' (by simp at hk; omega) c0
  have hlt : w.val < (List.finRange S).length := by simp [w.isLt]
  have hres := hfold sU (List.finRange S) (by simp [hsU]) w.val hlt (List.replicate (g + 1) false)
  simp only [List.length_finRange, List.getElem_finRange] at hres
  exact hres

private theorem core_readTapeOHW (g : ℕ) {sFn wFn tFn : Word → Word}
    (hs : CorePolyTimeFn sFn) (hw : CorePolyTimeFn wFn) (ht : CorePolyTimeFn tFn) :
    CorePolyTimeFn (fun u => readTapeOHW g (sFn u) (wFn u) (tFn u)) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let cell := fstWord acc
    let r := sndWord acc
    let remW := fstWord r
    let remT := sndWord r
    let cell' := if remW.headD false then remT.take (g + 1) else cell
    pairWord cell' (pairWord remW.tail (remT.drop (g + 1)))
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hcell := core_fst_of hacc
  have hr := core_snd_of hacc
  have hrw := core_fst_of hr
  have hrt := core_snd_of hr
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pair
      (core_iteBool (core_headD_of hrw) (core_take_const hrt (g + 1)) hcell)
      (core_pair (core_tailW_of hrw) (core_drop_const hrt (g + 1)))).of_eq fun _ => rfl
  rcases hw with ⟨ww⟩; rcases ht with ⟨wt⟩
  have hloop := core_loopBits_bounded hs
    (core_pair (core_const (List.replicate (g + 1) false)) (core_pair ⟨ww⟩ ⟨wt⟩)) hstep
    (fun u acc => ∃ c rw rt, acc = pairWord c (pairWord rw rt) ∧
      c.length ≤ g + 1 ∧ rw.length ≤ (wFn u).length ∧ rt.length ≤ (tFn u).length)
    (2 * ww.coeff + wt.coeff + 2 * g + 10) (max ww.deg wt.deg)
    (fun u => ⟨List.replicate (g + 1) false, wFn u, tFn u, rfl, by simp, le_rfl, le_rfl⟩)
    (fun u _ acc ⟨c, rw0, rt, hacc, hc, hrw, hrt⟩ => by
      subst hacc
      set P := (u.length + 1) ^ max ww.deg wt.deg
      have hwl := ww.len_le u; have htl := wt.len_le u
      have h1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hwm : (wFn u).length ≤ ww.coeff * P :=
        le_trans hwl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      have htm : (tFn u).length ≤ wt.coeff * P :=
        le_trans htl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
      have hgP : g ≤ g * P := Nat.le_mul_of_pos_right g h1
      have hlen_bound : (pairWord c (pairWord rw0 rt)).length ≤ (2 * ww.coeff + wt.coeff + 2 * g + 10) * P := by
        rw [pairWord_length, pairWord_length]
        have hrhs : (2 * ww.coeff + wt.coeff + 2 * g + 10) * P =
            2 * (ww.coeff * P) + wt.coeff * P + 2 * (g * P) + 10 * P := by ring
        omega
      refine ⟨hlen_bound, ?_⟩
      refine ⟨if rw0.headD false then rt.take (g + 1) else c, rw0.tail, rt.drop (g + 1),
        by simp [step, fstWord_pairWord, sndWord_pairWord], ?_, by simp; omega, by simp; omega⟩
      split_ifs <;> simp [hc])
  exact (core_fst_of hloop).of_eq fun _ => rfl

private def writeTapeOHW (g : ℕ) (sU wheadOH tapeOH newCell : Word) : Word :=
  (fstWord (sU.foldl (fun acc _ =>
    let outRev := fstWord acc
    let r := sndWord acc
    let remW := fstWord r
    let remT := sndWord r
    let cell := if remW.headD false then newCell else remT.take (g + 1)
    pairWord (cell.reverse ++ outRev) (pairWord remW.tail (remT.drop (g + 1))))
    (pairWord [] (pairWord wheadOH tapeOH)))).reverse

private theorem writeTapeOHW_eq {g S : ℕ} (sU : Word) (hsU : sU.length = S)
    (w : Fin S) (tape : Fin S → Fin (g + 1)) (a : Fin (g + 1)) :
    writeTapeOHW g sU (encOneHot S w.val)
      ((List.finRange S).flatMap (fun j => encOneHot (g + 1) (tape j).val))
      (encOneHot (g + 1) a.val) =
      (List.finRange S).flatMap (fun j => encOneHot (g + 1) (Function.update tape w a j).val) := by
  let newC := encOneHot (g + 1) a.val
  let stepF : Word → Bool → Word := fun acc _ =>
    let outRev := fstWord acc
    let r := sndWord acc
    let remW := fstWord r
    let remT := sndWord r
    let cell := if remW.headD false then newC else remT.take (g + 1)
    pairWord (cell.reverse ++ outRev) (pairWord remW.tail (remT.drop (g + 1)))
  have hzeros : ∀ (ys : Word) (l : List (Fin S)) (hyl : ys.length = l.length) (outR : Word),
      fstWord (ys.foldl stepF (pairWord outR (pairWord (List.replicate l.length false)
        (l.flatMap (fun j => encOneHot (g + 1) (tape j).val))))) =
        (l.flatMap (fun j => encOneHot (g + 1) (tape j).val)).reverse ++ outR := by
    intro ys; induction ys with
    | nil =>
      intro l hyl outR; cases l with
      | nil => simp [fstWord_pairWord]
      | cons _ _ => simp at hyl
    | cons _ ys ih =>
      intro l hyl outR; cases l with
      | nil => simp at hyl
      | cons b bs =>
        simp only [List.foldl_cons, stepF, fstWord_pairWord, sndWord_pairWord, List.length_cons,
          List.replicate_succ, List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte,
          List.flatMap_cons, List.take_left' (encOneHot_length (tape b).isLt),
          List.drop_left' (encOneHot_length (tape b).isLt)]
        rw [ih bs (by simp at hyl; omega) _]
        simp [List.reverse_append, List.append_assoc]
  have hfold : ∀ (ys : Word) (l : List (Fin S)) (hyl : ys.length = l.length)
      (k : ℕ) (hk : k < l.length) (outR : Word)
      (hnd : l.Nodup) (hw_eq : l[k]'hk = w),
      fstWord (ys.foldl stepF (pairWord outR (pairWord (encOneHot l.length k)
        (l.flatMap (fun j => encOneHot (g + 1) (tape j).val))))) =
        (l.flatMap (fun j => encOneHot (g + 1) (Function.update tape w a j).val)).reverse ++ outR := by
    intro ys; induction ys with
    | nil => intro l hyl _ hk _ _ _; simp at hyl; omega
    | cons _ ys ih =>
      intro l hyl k hk outR hnd hw_eq
      cases l with
      | nil => simp at hyl
      | cons b bs =>
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons, stepF, fstWord_pairWord, sndWord_pairWord, List.length_cons,
          List.flatMap_cons]
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero] at hw_eq
          subst hw_eq
          have hhd : (encOneHot (bs.length + 1) 0).headD false = true := rfl
          have htl : (encOneHot (bs.length + 1) 0).tail = List.replicate bs.length false := by
            simp [encOneHot]
          rw [hhd, htl]
          simp only [↓reduceIte, List.drop_left' (encOneHot_length (tape b).isLt)]
          rw [hzeros ys bs (by simp at hyl; omega) _]
          have hmap : bs.flatMap (fun j => encOneHot (g + 1) (Function.update tape b a j).val) =
              bs.flatMap (fun j => encOneHot (g + 1) (tape j).val) := by
            apply List.flatMap_congr
            intro j hj
            have hne : j ≠ b := fun h => hnd.1 (h ▸ hj)
            simp [Function.update, hne]
          rw [hmap]
          simp [newC, Function.update, List.reverse_append, List.append_assoc]
        | succ k' =>
          simp only [List.getElem_cons_succ] at hw_eq
          have hne : b ≠ w := by
            intro h; subst h; exact hnd.1 (hw_eq ▸ List.getElem_mem _)
          have hhd : (encOneHot (bs.length + 1) (k' + 1)).headD false = false := by
            simp [encOneHot, List.replicate_succ]
          have htl : (encOneHot (bs.length + 1) (k' + 1)).tail = encOneHot bs.length k' := by
            simp only [encOneHot, List.replicate_succ, List.cons_append, List.tail_cons,
              show bs.length + 1 - 1 - (k' + 1) = bs.length - 1 - k' by omega]
          rw [hhd, htl]
          simp only [Bool.false_eq_true, ↓reduceIte,
            List.take_left' (encOneHot_length (tape b).isLt),
            List.drop_left' (encOneHot_length (tape b).isLt)]
          rw [ih bs (by simp at hyl; omega) k' (by simp at hk; omega) _ hnd.2 hw_eq]
          simp [Function.update, hne, List.reverse_append, List.append_assoc]
  unfold writeTapeOHW
  have hlt : w.val < (List.finRange S).length := by simp [w.isLt]
  have hres := hfold sU (List.finRange S) (by simp [hsU]) w.val hlt [] (List.nodup_finRange S) (by simp)
  simp only [List.length_finRange, List.append_nil] at hres
  change (fstWord (sU.foldl stepF _)).reverse = _
  rw [hres, List.reverse_reverse]

private theorem core_writeTapeOHW (g : ℕ) {sFn wFn tFn cFn : Word → Word}
    (hs : CorePolyTimeFn sFn) (hw : CorePolyTimeFn wFn) (ht : CorePolyTimeFn tFn)
    (hc : CorePolyTimeFn cFn) (hcLen : ∀ u, (cFn u).length = g + 1) :
    CorePolyTimeFn (fun u => writeTapeOHW g (sFn u) (wFn u) (tFn u) (cFn u)) := by
  let step : Bool → Word → Word → Word := fun _ acc u =>
    let remS := fstWord acc
    let body := sndWord acc
    if remS.isEmpty then acc
    else
      let outRev := fstWord body
      let r := sndWord body
      let remW := fstWord r
      let remT := sndWord r
      let cell := if remW.headD false then cFn u else remT.take (g + 1)
      pairWord remS.tail (pairWord (cell.reverse ++ outRev) (pairWord remW.tail (remT.drop (g + 1))))
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hu : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hremS := core_fst_of hacc
  have hbody := core_snd_of hacc
  have hout := core_fst_of hbody
  have hr := core_snd_of hbody
  have hrw := core_fst_of hr
  have hrt := core_snd_of hr
  have hcell := core_iteBool (core_headD_of hrw) (core_comp hc hu) (core_take_const hrt (g + 1))
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hremS) hacc
      (core_pair (core_tailW_of hremS)
        (core_pair (core_append (core_reverse_of hcell) hout)
          (core_pair (core_tailW_of hrw) (core_drop_const hrt (g + 1)))))).of_eq fun p => by
      dsimp only [step]; cases fstWord (fstWord (sndWord p)) <;> rfl
  rcases hs with ⟨ws⟩; rcases hw with ⟨ww⟩; rcases ht with ⟨wt⟩
  have hloop := core_loopBits_bounded ⟨ws⟩
    (core_pair ⟨ws⟩ (core_pair (core_const []) (core_pair ⟨ww⟩ ⟨wt⟩))) hstep
    (fun u acc => ∃ remS outR rw rt, acc = pairWord remS (pairWord outR (pairWord rw rt)) ∧
      remS.length ≤ (sFn u).length ∧
      outR.length ≤ ((sFn u).length - remS.length) * (g + 1) ∧
      rw.length ≤ (wFn u).length ∧ rt.length ≤ (tFn u).length)
    (2 * ws.coeff + 2 * (ws.coeff * (g + 1)) + 2 * ww.coeff + wt.coeff + 14)
    (max ws.deg (max ww.deg wt.deg))
    (fun u => ⟨sFn u, [], wFn u, tFn u, rfl, le_rfl, Nat.zero_le _, le_rfl, le_rfl⟩)
    (fun u _ acc ⟨remS, outR, rw0, rt, hacc, hremSL, houtL, hrw, hrt⟩ => by
      subst hacc
      set D := max ws.deg (max ww.deg wt.deg)
      set P := (u.length + 1) ^ D
      have h1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hsm : (sFn u).length ≤ ws.coeff * P :=
        le_trans (ws.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      have hwm : (wFn u).length ≤ ww.coeff * P :=
        le_trans (ww.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _)
          (le_trans (le_max_left _ _) (le_max_right _ _))))
      have htm : (tFn u).length ≤ wt.coeff * P :=
        le_trans (wt.len_le u) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))
      have hsMul : (sFn u).length * (g + 1) ≤ (ws.coeff * (g + 1)) * P := by
        calc (sFn u).length * (g + 1) ≤ (ws.coeff * P) * (g + 1) := Nat.mul_le_mul_right _ hsm
          _ = (ws.coeff * (g + 1)) * P := by ring
      have houtP : outR.length ≤ (ws.coeff * (g + 1)) * P :=
        le_trans houtL (le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hsMul)
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, pairWord_length, pairWord_length]
        have hrhs : (2 * ws.coeff + 2 * (ws.coeff * (g + 1)) + 2 * ww.coeff + wt.coeff + 14) * P =
            2 * (ws.coeff * P) + 2 * ((ws.coeff * (g + 1)) * P) + 2 * (ww.coeff * P) + wt.coeff * P + 14 * P := by ring
        omega
      · cases remS with
        | nil =>
          exact ⟨[], outR, rw0, rt, by simp [step, fstWord_pairWord], hremSL, houtL, hrw, hrt⟩
        | cons _ rs =>
          refine ⟨rs, (if rw0.headD false then cFn u else rt.take (g + 1)).reverse ++ outR,
            rw0.tail, rt.drop (g + 1), by simp [step, fstWord_pairWord, sndWord_pairWord],
            by simp at hremSL; omega, ?_, by simp; omega, by simp; omega⟩
          have hsub : (sFn u).length - rs.length = ((sFn u).length - (rs.length + 1)) + 1 := by
            simp at hremSL; omega
          simp only [List.length_cons] at houtL
          rw [hsub, Nat.add_mul, Nat.one_mul, List.length_append, List.length_reverse]
          split_ifs
          · rw [hcLen u]; omega
          · simp only [List.length_take]; omega)
  have hfold : ∀ (ys remS outR rw0 rt u : Word), remS.length = ys.length →
      ys.foldl (fun a b => step b a u) (pairWord remS (pairWord outR (pairWord rw0 rt))) =
        pairWord [] (ys.foldl (fun acc _ =>
          let outRev := fstWord acc
          let r := sndWord acc
          let remW := fstWord r
          let remT := sndWord r
          let cell := if remW.headD false then cFn u else remT.take (g + 1)
          pairWord (cell.reverse ++ outRev) (pairWord remW.tail (remT.drop (g + 1))))
          (pairWord outR (pairWord rw0 rt))) := by
    intro ys; induction ys with
    | nil =>
      intro remS _ _ _ _ h; cases remS with
      | nil => rfl | cons _ _ => simp at h
    | cons _ ys ih =>
      intro remS outR rw0 rt u h; cases remS with
      | nil => simp at h
      | cons _ rs =>
        simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        exact ih rs _ rw0.tail (rt.drop (g + 1)) u (Nat.succ.inj h)
  exact (core_reverse_of (core_fst_of (core_snd_of hloop))).of_eq fun u => by
    unfold writeTapeOHW
    rw [hfold (sFn u) (sFn u) [] (wFn u) (tFn u) u rfl, sndWord_pairWord]

private def moveOHLeftW (w : Word) : Word :=
  if w.headD false then w else w.tail ++ [false]

private def moveOHRightSatW (w : Word) : Word :=
  if w.reverse.headD false then w else false :: w.reverse.tail.reverse

private theorem moveOHLeftW_eq {m : ℕ} (_hm : 0 < m) (k : Fin m) :
    moveOHLeftW (encOneHot m k.val) = encOneHot m (Dir.left.move k.val) := by
  unfold moveOHLeftW Dir.move
  cases hk : k.val with
  | zero => simp [encOneHot]
  | succ k' =>
    have hlt := k.isLt; rw [hk] at hlt
    have hsub : m - 1 - k' = (m - 1 - (k' + 1)) + 1 := by omega
    simp only [encOneHot, List.replicate_succ, List.cons_append, List.headD_cons,
      Bool.false_eq_true, ↓reduceIte, List.tail_cons, Nat.add_sub_cancel, hsub, List.append_assoc,
      ← List.replicate_succ', List.nil_append]

private theorem moveOHRightSatW_eq {m : ℕ} (hm : 0 < m) (k : Fin m) :
    moveOHRightSatW (encOneHot m k.val) = encOneHot m (min (m - 1) (Dir.right.move k.val)) := by
  unfold moveOHRightSatW Dir.move
  have hlt := k.isLt
  have hrev : (encOneHot m k.val).reverse =
      List.replicate (m - 1 - k.val) false ++ [true] ++ List.replicate k.val false := by
    simp [encOneHot, List.reverse_append, List.append_assoc]
  rw [hrev]
  by_cases hlast : k.val = m - 1
  · have h0 : m - 1 - k.val = 0 := by omega
    simp [h0, hlast, show min (m - 1) (m - 1 + 1) = m - 1 by omega]
  · have hpos : 1 ≤ m - 1 - k.val := by omega
    have hsub : m - 1 - k.val = (m - 1 - (k.val + 1)) + 1 := by omega
    rw [hsub, List.replicate_succ, List.cons_append, List.cons_append, List.headD_cons]
    simp only [Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.reverse_append]
    simp [encOneHot, List.replicate_succ, List.append_assoc,
      show min (m - 1) (k.val + 1) = k.val + 1 by omega]

private theorem encOneHot_isLast_iff {m : ℕ} (k : Fin m) :
    (encOneHot m k.val).reverse.headD false = decide (m ≤ k.val + 1) := by
  have hlt := k.isLt
  have hrev : (encOneHot m k.val).reverse =
      List.replicate (m - 1 - k.val) false ++ [true] ++ List.replicate k.val false := by
    simp [encOneHot, List.reverse_append, List.append_assoc]
  rw [hrev]
  by_cases hlast : k.val = m - 1
  · have h0 : m - 1 - k.val = 0 := by omega
    simp [h0, show m ≤ k.val + 1 by omega]
  · have hsub : m - 1 - k.val = (m - 1 - (k.val + 1)) + 1 := by omega
    rw [hsub, List.replicate_succ, List.cons_append, List.cons_append, List.headD_cons]
    simp [show ¬ m ≤ k.val + 1 by omega]

private theorem core_moveOHLeftW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => moveOHLeftW (f u)) :=
  core_iteBool (core_headD_of hf) hf (core_append (core_tailW_of hf) (core_const [false]))

private theorem core_moveOHRightSatW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => moveOHRightSatW (f u)) :=
  core_iteBool (core_headD_of (core_reverse_of hf)) hf
    (core_consBit_of (core_reverse_of (core_tailW_of (core_reverse_of hf))) false)

private def detSUnary (M : CanonicalDetSpaceTM) (x : Word) : Word :=
  List.replicate ((x.length + 2) ^ M.deg) true

private theorem core_detSUnary (M : CanonicalDetSpaceTM) : CorePolyTimeFn (detSUnary M) :=
  (core_comp (core_polyBudget 1 M.deg) (core_consBit true)).of_eq fun x => by
    simp [detSUnary]

private def detBUnary (M : CanonicalDetSpaceTM) (x : Word) : Word :=
  List.replicate (detSpaceWidth M.numQ M.numG ((x.length + 2) ^ M.deg) x.length) true

private theorem core_detBUnary (M : CanonicalDetSpaceTM) : CorePolyTimeFn (detBUnary M) := by
  have h1 : CorePolyTimeFn (fun _ : Word => List.replicate (M.numQ + 3) true) := core_const _
  have h2 : CorePolyTimeFn (fun x : Word => List.replicate x.length true) := core_repTrue_of core_id
  have h3 : CorePolyTimeFn (fun x : Word => List.replicate ((M.numG + 2) * (x.length + 2) ^ M.deg) true) :=
    (core_unaryLenMul (core_const (List.replicate (M.numG + 2) true)) (core_detSUnary M)).of_eq fun x => by
      simp [detSUnary]
  refine (core_append h1 (core_append h2 h3)).of_eq fun x => ?_
  simp only [← List.replicate_add, detBUnary, detSpaceWidth]
  congr 1; ring

private def detValidCfgW (M : CanonicalDetSpaceTM) (x v : Word) : Bool :=
  let S := (x.length + 2) ^ M.deg
  let r1 := v.drop 1
  let stW := r1.take (M.numQ + 1)
  let r2 := r1.drop (M.numQ + 1)
  let ihW := r2.take (x.length + 1)
  let r3 := r2.drop (x.length + 1)
  let whW := r3.take S
  let tpW := r3.drop S
  (v.length == detSpaceWidth M.numQ M.numG S x.length) &&
    isOneHotW stW && isOneHotW ihW && isOneHotW whW && validTapeOHW M.numG (detSUnary M x) tpW

private theorem detValidCfgW_iff (M : CanonicalDetSpaceTM) (x v : Word) :
    detValidCfgW M x v = true ↔ (decDetCfg M.numQ M.numG ((x.length + 2) ^ M.deg) x.length v).isSome := by
  let S := (x.length + 2) ^ M.deg
  change detValidCfgW M x v = true ↔ (decDetCfg M.numQ M.numG S x.length v).isSome
  unfold detValidCfgW decDetCfg
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨hlen, hst⟩, hih⟩, hwh⟩, htp⟩
    have hlen' : v.length = detSpaceWidth M.numQ M.numG S x.length := hlen
    simp only [hlen', ↓reduceIte]
    have hstL : ((v.drop 1).take (M.numQ + 1)).length = M.numQ + 1 := by
      simp [detSpaceWidth] at hlen' ⊢; omega
    have hihL : (((v.drop 1).drop (M.numQ + 1)).take (x.length + 1)).length = x.length + 1 := by
      simp [detSpaceWidth] at hlen' ⊢; omega
    have hwhL : ((((v.drop 1).drop (M.numQ + 1)).drop (x.length + 1)).take S).length = S := by
      simp [detSpaceWidth] at hlen' ⊢; omega
    obtain ⟨qs, hqs, hstEq⟩ := (isOneHotW_eq_true_iff _).mp hst
    obtain ⟨ih, hihLt, hihEq⟩ := (isOneHotW_eq_true_iff _).mp hih
    obtain ⟨wh, hwhLt, hwhEq⟩ := (isOneHotW_eq_true_iff _).mp hwh
    rw [hstL] at hqs hstEq; rw [hihL] at hihLt hihEq; rw [hwhL] at hwhLt hwhEq
    rw [(decOneHot_eq_some_iff _ _ ⟨qs, hqs⟩).mpr hstEq,
        (decOneHot_eq_some_iff _ _ ⟨ih, hihLt⟩).mpr hihEq,
        (decOneHot_eq_some_iff _ _ ⟨wh, hwhLt⟩).mpr hwhEq]
    have htp' := ((validTapeOHW_eq_true_iff M.numG (detSUnary M x) _).mp htp).2
    have htpS : ∀ j : Fin S,
        (decOneHot (M.numG + 1)
          ((((((v.drop 1).drop (M.numQ + 1)).drop (x.length + 1)).drop S).drop
            (j.val * (M.numG + 1))).take (M.numG + 1))).isSome := fun j =>
      htp' ⟨j.val, by simp only [detSUnary, List.length_replicate]; exact j.isLt⟩
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true htpS)]
    rfl
  · intro hsome
    by_cases hlen : v.length = detSpaceWidth M.numQ M.numG S x.length
    · simp only [hlen, ↓reduceIte] at hsome
      cases h1 : decOneHot (M.numQ + 1) ((v.drop 1).take (M.numQ + 1)) with
      | none => simp only [h1] at hsome; cases hsome
      | some st =>
        cases h2 : decOneHot (x.length + 1) (((v.drop 1).drop (M.numQ + 1)).take (x.length + 1)) with
        | none => simp only [h1, h2] at hsome; cases hsome
        | some ih =>
          cases h3 : decOneHot S ((((v.drop 1).drop (M.numQ + 1)).drop (x.length + 1)).take S) with
          | none => simp only [h1, h2, h3] at hsome; cases hsome
          | some wh =>
            simp only [h1, h2, h3] at hsome
            by_cases htp : ∀ j : Fin S,
                (decOneHot (M.numG + 1)
                  ((((((v.drop 1).drop (M.numQ + 1)).drop (x.length + 1)).drop S).drop
                    (j.val * (M.numG + 1))).take (M.numG + 1))).isSome
            · have hstEq := (decOneHot_eq_some_iff _ _ _).mp h1
              have hihEq := (decOneHot_eq_some_iff _ _ _).mp h2
              have hwhEq := (decOneHot_eq_some_iff _ _ _).mp h3
              refine ⟨⟨⟨⟨hlen, (isOneHotW_eq_true_iff _).mpr
                ⟨st.val, by rw [hstEq, encOneHot_length st.isLt]; exact st.isLt,
                  by rw [hstEq, encOneHot_length st.isLt]⟩⟩,
                (isOneHotW_eq_true_iff _).mpr ⟨ih.val, by rw [hihEq, encOneHot_length ih.isLt]; exact ih.isLt,
                  by rw [hihEq, encOneHot_length ih.isLt]⟩⟩,
                (isOneHotW_eq_true_iff _).mpr ⟨wh.val, by rw [hwhEq, encOneHot_length wh.isLt]; exact wh.isLt,
                  by rw [hwhEq, encOneHot_length wh.isLt]⟩⟩, ?_⟩
              rw [validTapeOHW_eq_true_iff]
              have hlen_tp : ((((v.drop 1).drop (M.numQ + 1)).drop (x.length + 1)).drop S).length =
                  (detSUnary M x).length * (M.numG + 1) := by
                simp only [List.length_drop, hlen, detSpaceWidth, detSUnary, List.length_replicate, S]; omega
              exact ⟨hlen_tp, fun j => htp ⟨j.val, by simpa [detSUnary, S] using j.isLt⟩⟩
            · simp only [htp, ↓reduceDIte, Option.isSome_none] at hsome; cases hsome
    · simp only [hlen, ↓reduceIte] at hsome; cases hsome

private theorem core_detValidCfgW (M : CanonicalDetSpaceTM) {xFn vFn : Word → Word}
    (hx : CorePolyTimeFn xFn) (hv : CorePolyTimeFn vFn) :
    CorePolyTimeFn (fun u => [detValidCfgW M (xFn u) (vFn u)]) := by
  have hS := core_comp (core_detSUnary M) hx
  have hB := core_comp (core_detBUnary M) hx
  have hlen : CorePolyTimeFn (fun u =>
      [(vFn u).length == detSpaceWidth M.numQ M.numG (((xFn u).length + 2) ^ M.deg) (xFn u).length]) :=
    (core_eq (core_repTrue_of hv) hB).of_eq fun u => by
      simp only [detBUnary]
      by_cases h : (vFn u).length = detSpaceWidth M.numQ M.numG (((xFn u).length + 2) ^ M.deg) (xFn u).length
      · rw [h, beq_self_eq_true, beq_self_eq_true]
      · have hne : List.replicate (vFn u).length true ≠
            List.replicate (detSpaceWidth M.numQ M.numG (((xFn u).length + 2) ^ M.deg) (xFn u).length) true := by
          intro heq; exact h (by simpa using congrArg List.length heq)
        rw [beq_false_of_ne hne, beq_false_of_ne h]
  have hr1 := core_drop_const hv 1
  have hst := core_take_const hr1 (M.numQ + 1)
  have hr2 := core_drop_const hr1 (M.numQ + 1)
  have hih := core_take_unary hr2 (core_consBit_of hx true)
  have hr3 := core_drop_unary hr2 (core_consBit_of hx true)
  have hwh := core_take_unary hr3 hS
  have htp := core_drop_unary hr3 hS
  refine (core_andB_of (core_andB_of (core_andB_of (core_andB_of hlen (core_isOneHotW hst))
    (core_isOneHotW hih)) (core_isOneHotW hwh)) (core_validTapeOHW M.numG hS htp)).of_eq fun u => by
      simp [detValidCfgW, detSUnary]

private def detAcceptBitW (M : CanonicalDetSpaceTM) (x v : Word) : Bool :=
  let stW := (v.drop 1).take (M.numQ + 1)
  let accStates : List Word :=
    (List.finRange (M.numQ + 1)).filterMap fun q =>
      if M.tm.mode q = .acc then some (encOneHot (M.numQ + 1) q.val) else none
  detValidCfgW M x v && !v.headD false && accStates.any (fun w => w == stW)

private theorem detAcceptBitW_eq (M : CanonicalDetSpaceTM) (x v : Word) :
    detAcceptBitW M x v = clockedAcceptBit (detSpaceMachine M) x v := by
  unfold detAcceptBitW clockedAcceptBit
  dsimp only [detSpaceMachine]
  cases hdec : decDetCfg M.numQ M.numG ((x.length + 2) ^ M.deg) x.length v with
  | none =>
    have hinv : detValidCfgW M x v = false := by
      cases hv : detValidCfgW M x v with
      | false => rfl
      | true =>
        have hs := (detValidCfgW_iff M x v).mp hv
        rw [hdec] at hs; cases hs
    simp [hinv]
  | some c =>
    have hval : detValidCfgW M x v = true := (detValidCfgW_iff M x v).mpr (by rw [hdec]; rfl)
    have hveq : v = encDetCfg c := decDetCfg_sound hdec
    rw [hval, hveq]
    have hhd : (encDetCfg c).headD false = c.dead := rfl
    have hst : ((encDetCfg c).drop 1).take (M.numQ + 1) = encOneHot (M.numQ + 1) c.state.val := by
      simp only [encDetCfg, List.append_assoc, List.drop_succ_cons, List.drop_zero]
      exact List.take_left' (encOneHot_length c.state.isLt)
    rw [hhd, hst]
    simp only [Bool.true_and, detAccept]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_filterMap, List.mem_finRange, true_and, beq_iff_eq,
      decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨q, hq⟩, heq⟩
      split_ifs at hq with hm
      injection hq with hw; subst hw
      have hqc : q = c.state := Fin.ext (encOneHot_injective q.isLt c.state.isLt heq)
      exact hqc ▸ hm
    · intro hm
      exact ⟨encOneHot (M.numQ + 1) c.state.val, ⟨c.state, by simp [hm]⟩, rfl⟩

private theorem core_any_eq_const {f : Word → Word} (hf : CorePolyTimeFn f) :
    ∀ ws : List Word, CorePolyTimeFn (fun u => [ws.any (fun w => w == f u)])
  | [] => core_const [false]
  | w :: ws =>
    (core_orB_of (core_eq (core_const w) hf) (core_any_eq_const hf ws)).of_eq fun _ => rfl

private theorem core_detAcceptBitW (M : CanonicalDetSpaceTM) {xFn vFn : Word → Word}
    (hx : CorePolyTimeFn xFn) (hv : CorePolyTimeFn vFn) :
    CorePolyTimeFn (fun u => [detAcceptBitW M (xFn u) (vFn u)]) :=
  core_andB_of (core_andB_of (core_detValidCfgW M hx hv) (core_notB_of (core_headD_of hv)))
    (core_any_eq_const (core_take_const (core_drop_const hv 1) (M.numQ + 1)) _)

private def detStepTable (M : CanonicalDetSpaceTM) : List (Word × Word) :=
  (List.finRange (M.numQ + 1)).flatMap fun q =>
    ([(none, [false, false]), (some false, [true, false]), (some true, [true, true])]).flatMap fun ic =>
      (List.finRange (M.numG + 1)).map fun sym =>
        let key := pairWord (encOneHot (M.numQ + 1) q.val) (pairWord ic.2 (encOneHot (M.numG + 1) sym.val))
        let val :=
          match M.tm.mode q with
          | .acc => [false, false]
          | .rej => [false, false]
          | .univ => [false, true]
          | .exist =>
            match M.tm.delta q ic.1 sym with
            | [] => [false, true]
            | (q', a, di, dw) :: _ =>
              let diC := match di with | .left => [false, false] | .stay => [false, true] | .right => [true, false]
              let dwC := match dw with | .left => [false, false] | .stay => [false, true] | .right => [true, false]
              pairWord [true] (pairWord (encOneHot (M.numQ + 1) q'.val)
                (pairWord (encOneHot (M.numG + 1) a.val) (pairWord diC dwC)))
        (key, val)

private def detStepEncW (M : CanonicalDetSpaceTM) (x u : Word) : Word :=
  let dead := u.headD false
  let r1 := u.drop 1
  let stW := r1.take (M.numQ + 1)
  let r2 := r1.drop (M.numQ + 1)
  let ihW := r2.take (x.length + 1)
  let r3 := r2.drop (x.length + 1)
  let whW := r3.take ((x.length + 2) ^ M.deg)
  let tpW := r3.drop ((x.length + 2) ^ M.deg)
  if dead then u
  else
    let inCode := readInputOHW x ihW
    let symW := readTapeOHW M.numG (detSUnary M x) whW tpW
    let act := match (detStepTable M).find? (fun p => p.1 == pairWord stW (pairWord inCode symW)) with
      | some p => p.2
      | none => [false, true]
    if act == [false, false] then u
    else if act == [false, true] then true :: r1
    else
      let payload := sndWord act
      let st' := fstWord payload
      let p2 := sndWord payload
      let aW := fstWord p2
      let dirs := sndWord p2
      let diC := fstWord dirs
      let dwC := sndWord dirs
      let ih' :=
        if diC == [false, false] then moveOHLeftW ihW
        else if diC == [false, true] then ihW
        else moveOHRightSatW ihW
      if dwC == [true, false] && whW.reverse.headD false then
        true :: r1
      else
        let wh' :=
          if dwC == [false, false] then moveOHLeftW whW
          else if dwC == [false, true] then whW
          else moveOHRightSatW whW
        let tp' := writeTapeOHW M.numG (detSUnary M x) whW tpW aW
        [false] ++ st' ++ ih' ++ wh' ++ tp'

private theorem pairWord_true_ne_ff (w : Word) : (pairWord [true] w == [false, false]) = false := by
  apply beq_false_of_ne; intro h
  have := congrArg List.head? h; simp [pairWord, SATCertificate.unary] at this

private theorem pairWord_true_ne_ft (w : Word) : (pairWord [true] w == [false, true]) = false := by
  apply beq_false_of_ne; intro h
  have := congrArg List.head? h; simp [pairWord, SATCertificate.unary] at this

private theorem detStepEncW_eq (M : CanonicalDetSpaceTM) (x : Word)
    (c : DetCfg M.numQ M.numG ((x.length + 2) ^ M.deg) x.length) :
    detStepEncW M x (encDetCfg c) = encDetCfg (detStep M x c) := by
  let S := (x.length + 2) ^ M.deg
  have hSpos : 0 < S := Nat.pow_pos (by omega)
  have hr1 : (encDetCfg c).drop 1 =
      encOneHot (M.numQ + 1) c.state.val ++
      (encOneHot (x.length + 1) c.ihead.val ++
       (encOneHot S c.whead.val ++
        (List.finRange S).flatMap (fun j => encOneHot (M.numG + 1) (c.tape j).val))) := by
    simp [encDetCfg, S, List.append_assoc]
  have hst : ((encDetCfg c).drop 1).take (M.numQ + 1) = encOneHot (M.numQ + 1) c.state.val := by
    rw [hr1]; exact List.take_left' (encOneHot_length c.state.isLt)
  have hr2 : ((encDetCfg c).drop 1).drop (M.numQ + 1) =
      encOneHot (x.length + 1) c.ihead.val ++
      (encOneHot S c.whead.val ++
       (List.finRange S).flatMap (fun j => encOneHot (M.numG + 1) (c.tape j).val)) := by
    rw [hr1]; exact List.drop_left' (encOneHot_length c.state.isLt)
  have hih : (((encDetCfg c).drop 1).drop (M.numQ + 1)).take (x.length + 1) =
      encOneHot (x.length + 1) c.ihead.val := by
    rw [hr2]; exact List.take_left' (encOneHot_length c.ihead.isLt)
  have hr3 : (((encDetCfg c).drop 1).drop (M.numQ + 1)).drop (x.length + 1) =
      encOneHot S c.whead.val ++
      (List.finRange S).flatMap (fun j => encOneHot (M.numG + 1) (c.tape j).val) := by
    rw [hr2]; exact List.drop_left' (encOneHot_length c.ihead.isLt)
  have hwh : ((((encDetCfg c).drop 1).drop (M.numQ + 1)).drop (x.length + 1)).take S =
      encOneHot S c.whead.val := by
    rw [hr3]; exact List.take_left' (encOneHot_length c.whead.isLt)
  have htp : ((((encDetCfg c).drop 1).drop (M.numQ + 1)).drop (x.length + 1)).drop S =
      (List.finRange S).flatMap (fun j => encOneHot (M.numG + 1) (c.tape j).val) := by
    rw [hr3]; exact List.drop_left' (encOneHot_length c.whead.isLt)
  unfold detStepEncW detStep
  have hhd : (encDetCfg c).headD false = c.dead := rfl
  simp only [hhd]
  cases hcdead : c.dead with
  | true => simp only [↓reduceIte]
  | false =>
    dsimp only [S] at hwh htp
    simp only [Bool.false_eq_true, ↓reduceIte, hst, hih, hwh, htp, readInputOHW_eq,
      readTapeOHW_eq (detSUnary M x) (by simp [detSUnary]) c.whead c.tape]
    set ic0 : Option Bool × Word :=
      (x[c.ihead.val]?, match x[c.ihead.val]? with
        | none => [false, false] | some false => [true, false] | some true => [true, true])
    have hic_mem : ic0 ∈ [(none, [false, false]), (some false, [true, false]), (some true, [true, true])] := by
      cases hx : x[c.ihead.val]? with
      | none => simp [ic0, hx]
      | some b => cases b <;> simp [ic0, hx]
    set key0 := pairWord (encOneHot (M.numQ + 1) c.state.val)
      (pairWord ic0.2 (encOneHot (M.numG + 1) (c.tape c.whead).val))
    set mkVal : Fin (M.numQ + 1) → Option Bool → Fin (M.numG + 1) → Word := fun q inp sym =>
      match M.tm.mode q with
      | .acc => [false, false]
      | .rej => [false, false]
      | .univ => [false, true]
      | .exist =>
        match M.tm.delta q inp sym with
        | [] => [false, true]
        | (q', a, di, dw) :: _ =>
          let diC := match di with | .left => [false, false] | .stay => [false, true] | .right => [true, false]
          let dwC := match dw with | .left => [false, false] | .stay => [false, true] | .right => [true, false]
          pairWord [true] (pairWord (encOneHot (M.numQ + 1) q'.val)
            (pairWord (encOneHot (M.numG + 1) a.val) (pairWord diC dwC)))
    have hfind :
        (match (detStepTable M).find? (fun p => p.1 == key0) with
        | some p => p.2 | none => [false, true]) = mkVal c.state ic0.1 (c.tape c.whead) := by
      cases hf : (detStepTable M).find? (fun p : Word × Word => p.1 == key0) with
      | none =>
        have hmem : (key0, mkVal c.state ic0.1 (c.tape c.whead)) ∈ detStepTable M := by
          unfold detStepTable
          simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
          exact ⟨c.state, ic0, hic_mem, c.tape c.whead, rfl⟩
        have hne := List.find?_eq_none.mp hf _ hmem
        simp at hne
      | some p =>
        have hmem := List.mem_of_find?_eq_some hf
        have hpred0 : (p.1 == key0) = true := @List.find?_some _ (fun q : Word × Word => q.1 == key0) _ _ hf
        have hpred : p.1 = key0 := beq_iff_eq.mp hpred0
        unfold detStepTable at hmem
        simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hmem
        obtain ⟨q', ic', hic', sym', hp⟩ := hmem
        subst hp
        dsimp only at hpred
        have h1 : encOneHot (M.numQ + 1) q'.val = encOneHot (M.numQ + 1) c.state.val := by
          have := congrArg fstWord hpred; simpa [key0, fstWord_pairWord] using this
        have h23 : pairWord ic'.2 (encOneHot (M.numG + 1) sym'.val) =
            pairWord ic0.2 (encOneHot (M.numG + 1) (c.tape c.whead).val) := by
          have := congrArg sndWord hpred; simpa [key0, sndWord_pairWord] using this
        have h2 : ic'.2 = ic0.2 := by
          have := congrArg fstWord h23; simpa [fstWord_pairWord] using this
        have h3 : encOneHot (M.numG + 1) sym'.val = encOneHot (M.numG + 1) (c.tape c.whead).val := by
          have := congrArg sndWord h23; simpa [sndWord_pairWord] using this
        have hqeq : q' = c.state := Fin.ext (encOneHot_injective q'.isLt c.state.isLt h1)
        have hsymeq : sym' = c.tape c.whead :=
          Fin.ext (encOneHot_injective sym'.isLt (c.tape c.whead).isLt h3)
        have hiceq : ic'.1 = ic0.1 := by
          rcases List.mem_cons.mp hic' with rfl | h'
          · rcases List.mem_cons.mp hic_mem with h'' | h''
            · rw [h'']
            · rcases List.mem_cons.mp h'' with h''' | h'''
              · rw [h'''] at h2; cases h2
              · rw [List.mem_singleton.mp h'''] at h2; cases h2
          · rcases List.mem_cons.mp h' with rfl | h''
            · rcases List.mem_cons.mp hic_mem with h''' | h'''
              · rw [h'''] at h2; cases h2
              · rcases List.mem_cons.mp h''' with h4 | h4
                · rw [h4]
                · rw [List.mem_singleton.mp h4] at h2; cases h2
            · rcases List.mem_singleton.mp h'' with rfl
              rcases List.mem_cons.mp hic_mem with h''' | h'''
              · rw [h'''] at h2; cases h2
              · rcases List.mem_cons.mp h''' with h4 | h4
                · rw [h4] at h2; cases h2
                · rw [List.mem_singleton.mp h4]
        rw [hqeq, hiceq, hsymeq]
    have hdead_enc : true :: (encDetCfg c).drop 1 = encDetCfg { c with dead := true } := by
      rw [hr1]; simp [encDetCfg, S, List.append_assoc]
    have hfind' : (match (detStepTable M).find? (fun p => p.1 ==
        pairWord (encOneHot (M.numQ + 1) c.state.val)
          (pairWord (match x[c.ihead.val]? with
              | none => [false, false] | some false => [true, false] | some true => [true, true])
            (encOneHot (M.numG + 1) (c.tape c.whead).val))) with
        | some p => p.2 | none => [false, true]) = mkVal c.state ic0.1 (c.tape c.whead) := hfind
    rw [hfind']
    have hmode : M.tm.mode c.state = .acc ∨ M.tm.mode c.state = .rej ∨
        M.tm.mode c.state = .univ ∨ M.tm.mode c.state = .exist := by
      cases M.tm.mode c.state <;> simp
    rcases hmode with hm | hm | hm | hm
    · simp only [mkVal, hm]; simp
    · simp only [mkVal, hm]; simp
    · simp only [mkVal, hm]
      simp only [show ([false, true] == [false, false]) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, beq_self_eq_true]
      exact hdead_enc
    · simp only [mkVal, hm, ic0]
      have hdel_or : M.tm.delta c.state x[c.ihead.val]? (c.tape c.whead) = [] ∨
          ∃ tr tl, M.tm.delta c.state x[c.ihead.val]? (c.tape c.whead) = tr :: tl := by
        cases M.tm.delta c.state x[c.ihead.val]? (c.tape c.whead) with
        | nil => exact Or.inl rfl
        | cons tr tl => exact Or.inr ⟨tr, tl, rfl⟩
      rcases hdel_or with hdel | ⟨⟨q', a, di, dw⟩, tl, hdel⟩
      · simp only [hdel]
        simp only [show ([false, true] == [false, false]) = false from rfl, Bool.false_eq_true,
          ↓reduceIte, beq_self_eq_true]
        exact hdead_enc
      · simp only [hdel]
        clear hdel
        simp only [pairWord_true_ne_ff, pairWord_true_ne_ft, Bool.false_eq_true, ↓reduceIte,
          fstWord_pairWord, sndWord_pairWord]
        have hih' :
            let dCode := match di with
              | .left => [false, false] | .stay => [false, true] | .right => [true, false]
            (if dCode == [false, false] then moveOHLeftW (encOneHot (x.length + 1) c.ihead.val)
             else if dCode == [false, true] then encOneHot (x.length + 1) c.ihead.val
             else moveOHRightSatW (encOneHot (x.length + 1) c.ihead.val)) =
            encOneHot (x.length + 1) (min x.length (di.move c.ihead.val)) := by
          cases di with
          | left =>
            simp only [beq_self_eq_true, ↓reduceIte, moveOHLeftW_eq (Nat.succ_pos _) c.ihead]
            congr 1; simp [Dir.move]
          | stay =>
            simp only [show ([false, true] == [false, false]) = false from rfl, Bool.false_eq_true,
              beq_self_eq_true, ↓reduceIte]
            congr 1; simp [Dir.move]; have := c.ihead.isLt; omega
          | right =>
            simp only [show ([true, false] == [false, false]) = false from rfl,
              show ([true, false] == [false, true]) = false from rfl, Bool.false_eq_true, ↓reduceIte,
              moveOHRightSatW_eq (Nat.succ_pos _) c.ihead]
            simp [Dir.move]
        rw [hih']
        dsimp only [S] at hSpos
        cases dw with
        | left =>
          have hwlt : Dir.left.move c.whead.val < (x.length + 2) ^ M.deg := by
            simp [Dir.move]; have := c.whead.isLt; omega
          simp only [show ([false, false] == [true, false]) = false from rfl, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hwlt, ↓reduceDIte,
            moveOHLeftW_eq hSpos c.whead, writeTapeOHW_eq (detSUnary M x) (by simp [detSUnary]) c.whead c.tape a]
          rfl
        | stay =>
          have hwlt : Dir.stay.move c.whead.val < (x.length + 2) ^ M.deg := c.whead.isLt
          simp only [show ([false, true] == [true, false]) = false from rfl, Bool.false_and,
            show ([false, true] == [false, false]) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, hwlt, ↓reduceDIte,
            writeTapeOHW_eq (detSUnary M x) (by simp [detSUnary]) c.whead c.tape a]
          rfl
        | right =>
          rw [encOneHot_isLast_iff c.whead]
          by_cases hlt : c.whead.val + 1 < (x.length + 2) ^ M.deg
          · have hnot : ¬ (x.length + 2) ^ M.deg ≤ c.whead.val + 1 := by omega
            simp only [beq_self_eq_true, Bool.true_and, hnot, decide_false, Bool.false_eq_true, ↓reduceIte,
              show ([true, false] == [false, false]) = false from rfl,
              show ([true, false] == [false, true]) = false from rfl,
              Dir.move, hlt, ↓reduceDIte, moveOHRightSatW_eq hSpos c.whead,
              show min ((x.length + 2) ^ M.deg - 1) (c.whead.val + 1) = c.whead.val + 1 by omega,
              writeTapeOHW_eq (detSUnary M x) (by simp [detSUnary]) c.whead c.tape a]
            rfl
          · have hge : (x.length + 2) ^ M.deg ≤ c.whead.val + 1 := by omega
            simp only [beq_self_eq_true, Bool.true_and, hge, decide_true, ↓reduceIte,
              Dir.move, hlt, ↓reduceDIte, hdead_enc]

private theorem core_detStepEncW (M : CanonicalDetSpaceTM) {xFn uFn : Word → Word}
    (hx : CorePolyTimeFn xFn) (hu : CorePolyTimeFn uFn) :
    CorePolyTimeFn (fun p => detStepEncW M (xFn p) (uFn p)) := by
  have hS := core_comp (core_detSUnary M) hx
  have hr1 := core_drop_const hu 1
  have hst := core_take_const hr1 (M.numQ + 1)
  have hr2 := core_drop_const hr1 (M.numQ + 1)
  have hih := core_take_unary hr2 (core_consBit_of hx true)
  have hr3 := core_drop_unary hr2 (core_consBit_of hx true)
  have hwh := core_take_unary hr3 hS
  have htp := core_drop_unary hr3 hS
  have hin := core_readInputOHW hx hih
  have hsym := core_readTapeOHW M.numG hS hwh htp
  have hkey := core_pair hst (core_pair hin hsym)
  let actFn : Word → Word := fun p =>
    match (detStepTable M).find? (fun q => q.1 == pairWord (((uFn p).drop 1).take (M.numQ + 1))
      (pairWord (readInputOHW (xFn p) ((((uFn p).drop 1).drop (M.numQ + 1)).take ((xFn p).length + 1)))
        (readTapeOHW M.numG (detSUnary M (xFn p))
          (((((uFn p).drop 1).drop (M.numQ + 1)).drop ((xFn p).length + 1)).take (detSUnary M (xFn p)).length)
          (((((uFn p).drop 1).drop (M.numQ + 1)).drop ((xFn p).length + 1)).drop (detSUnary M (xFn p)).length)))) with
    | some q => q.2
    | none => [false, true]
  have hact : CorePolyTimeFn actFn :=
    (core_lookup_list hkey (core_const [false, true]) (detStepTable M)).of_eq fun _ => rfl
  have hpay := core_snd_of hact
  have hst' := core_fst_of hpay
  have hp2 := core_snd_of hpay
  have haW := core_fst_of hp2
  have hdirs := core_snd_of hp2
  have hdiC := core_fst_of hdirs
  have hdwC := core_snd_of hdirs
  have hih' := core_iteBool (core_eq hdiC (core_const [false, false])) (core_moveOHLeftW hih)
    (core_iteBool (core_eq hdiC (core_const [false, true])) hih (core_moveOHRightSatW hih))
  have hwh' := core_iteBool (core_eq hdwC (core_const [false, false])) (core_moveOHLeftW hwh)
    (core_iteBool (core_eq hdwC (core_const [false, true])) hwh (core_moveOHRightSatW hwh))
  have haWC : CorePolyTimeFn (fun p =>
      if (fstWord (sndWord (sndWord (actFn p)))).length = M.numG + 1
      then fstWord (sndWord (sndWord (actFn p)))
      else List.replicate (M.numG + 1) false) := by
    have hlenA : CorePolyTimeFn (fun p => [decide ((fstWord (sndWord (sndWord (actFn p)))).length = M.numG + 1)]) :=
      (core_eq (core_repTrue_of haW) (core_const (List.replicate (M.numG + 1) true))).of_eq fun p => by
        by_cases h : (fstWord (sndWord (sndWord (actFn p)))).length = M.numG + 1
        · simp [h]
        · have hne : List.replicate (fstWord (sndWord (sndWord (actFn p)))).length true ≠
              List.replicate (M.numG + 1) true := fun heq => h (by simpa using congrArg List.length heq)
          rw [beq_false_of_ne hne, decide_eq_false h]
    exact (core_iteBool hlenA haW (core_const (List.replicate (M.numG + 1) false))).of_eq fun p => by
      split_ifs <;> simp_all
  have htp' := core_writeTapeOHW M.numG hS hwh htp haWC (fun p => by split_ifs with h <;> simp [h])
  have hbody := core_iteBool (core_andB_of (core_eq hdwC (core_const [true, false]))
      (core_headD_of (core_reverse_of hwh)))
    (core_consBit_of hr1 true)
    (core_append (core_append (core_append (core_append (core_const [false]) hst') hih') hwh') htp')
  refine (core_iteBool (core_headD_of hu) hu
    (core_iteBool (core_eq hact (core_const [false, false])) hu
      (core_iteBool (core_eq hact (core_const [false, true])) (core_consBit_of hr1 true) hbody))).of_eq fun p => ?_
  unfold detStepEncW
  have hlenS : (detSUnary M (xFn p)).length = ((xFn p).length + 2) ^ M.deg := by simp [detSUnary]
  dsimp only [actFn]
  simp only [hlenS, List.length_cons]
  by_cases h1 : (uFn p).headD false = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    set actV := match (detStepTable M).find? (fun q => q.1 == pairWord (((uFn p).drop 1).take (M.numQ + 1))
        (pairWord (readInputOHW (xFn p) ((((uFn p).drop 1).drop (M.numQ + 1)).take ((xFn p).length + 1)))
          (readTapeOHW M.numG (detSUnary M (xFn p))
            (((((uFn p).drop 1).drop (M.numQ + 1)).drop ((xFn p).length + 1)).take (((xFn p).length + 2) ^ M.deg))
            (((((uFn p).drop 1).drop (M.numQ + 1)).drop ((xFn p).length + 1)).drop
              (((xFn p).length + 2) ^ M.deg))))) with
      | some q => q.2
      | none => [false, true]
    by_cases h2 : (actV == [false, false]) = true
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : (actV == [false, true]) = true
      · simp only [h3, ↓reduceIte]
      · simp only [h3, ↓reduceIte]
        have haLen : (fstWord (sndWord (sndWord actV))).length = M.numG + 1 := by
          dsimp only [actV]
          cases hf : (detStepTable M).find? _ with
          | none =>
            have : actV = [false, true] := by dsimp only [actV]; rw [hf]
            simp [this] at h3
          | some pr =>
            have hmem := List.mem_of_find?_eq_some hf
            unfold detStepTable at hmem
            simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hmem
            obtain ⟨q', ic', _, sym', hpr⟩ := hmem
            have hactEq : actV = pr.2 := by dsimp only [actV]; rw [hf]
            rw [← hpr] at hactEq
            dsimp only at hactEq
            cases hm : M.tm.mode q' with
            | acc =>
              have : actV = [false, false] := by simp [hactEq, hm]
              simp [this] at h2
            | rej =>
              have : actV = [false, false] := by simp [hactEq, hm]
              simp [this] at h2
            | univ =>
              have : actV = [false, true] := by simp [hactEq, hm]
              simp [this] at h3
            | exist =>
              cases hdel : M.tm.delta q' ic'.1 sym' with
              | nil =>
                have : actV = [false, true] := by simp [hactEq, hm, hdel]
                simp [this] at h3
              | cons tr _ =>
                rcases tr with ⟨_, a, _, _⟩
                rw [← hpr]
                simp [hm, hdel, fstWord_pairWord, sndWord_pairWord, encOneHot_length a.isLt]
        simp only [haLen, ↓reduceIte]

private def detStepBitW (M : CanonicalDetSpaceTM) (x u v : Word) : Bool :=
  detValidCfgW M x u && (detStepEncW M x u == v)

private theorem detStepBitW_eq (M : CanonicalDetSpaceTM) (x u v : Word) :
    detStepBitW M x u v = clockedStepBit (detSpaceMachine M) x u v := by
  unfold detStepBitW clockedStepBit
  dsimp only [detSpaceMachine]
  cases hdec : decDetCfg M.numQ M.numG ((x.length + 2) ^ M.deg) x.length u with
  | none =>
    have hinv : detValidCfgW M x u = false := by
      cases hv : detValidCfgW M x u with
      | false => rfl
      | true => have := (detValidCfgW_iff M x u).mp hv; rw [hdec] at this; cases this
    simp [hinv]
  | some c =>
    have hval : detValidCfgW M x u = true := (detValidCfgW_iff M x u).mpr (by rw [hdec]; rfl)
    have hueq : u = encDetCfg c := decDetCfg_sound hdec
    rw [hval, hueq, detStepEncW_eq]
    simp only [Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    exact beq_iff_eq.trans decide_eq_true_iff.symm

private theorem core_detStepBitW (M : CanonicalDetSpaceTM) {xFn uFn vFn : Word → Word}
    (hx : CorePolyTimeFn xFn) (hu : CorePolyTimeFn uFn) (hv : CorePolyTimeFn vFn) :
    CorePolyTimeFn (fun p => [detStepBitW M (xFn p) (uFn p) (vFn p)]) :=
  core_andB_of (core_detValidCfgW M hx hu) (core_eq (core_detStepEncW M hx hu) hv)

private def detInitEncW (M : CanonicalDetSpaceTM) (x : Word) : Word :=
  let S := (x.length + 2) ^ M.deg
  let blankCell := encOneHot (M.numG + 1) M.tm.blank.val
  let tape0 := (detSUnary M x).foldl (fun acc _ => blankCell ++ acc) []
  [false] ++ encOneHot (M.numQ + 1) M.tm.start.val ++
    (true :: List.replicate x.length false) ++
    (true :: List.replicate (S - 1) false) ++ tape0

private theorem detInitEncW_eq (M : CanonicalDetSpaceTM) (x : Word) :
    detInitEncW M x = encDetCfg (detInit M x) := by
  have hSpos : 0 < (x.length + 2) ^ M.deg := Nat.pow_pos (by omega)
  have htape : (detSUnary M x).foldl (fun acc _ => encOneHot (M.numG + 1) M.tm.blank.val ++ acc) [] =
      (List.finRange ((x.length + 2) ^ M.deg)).flatMap
        (fun _ => encOneHot (M.numG + 1) M.tm.blank.val) := by
    have haux : ∀ (n : ℕ) (acc : Word),
        (List.replicate n true).foldl (fun a _ => encOneHot (M.numG + 1) M.tm.blank.val ++ a) acc =
          (List.finRange n).flatMap (fun _ => encOneHot (M.numG + 1) M.tm.blank.val) ++ acc := by
      intro n; induction n with
      | zero => intro acc; simp
      | succ n ih =>
        intro acc
        simp only [List.replicate_succ, List.foldl_cons, ih, List.finRange_succ,
          List.flatMap_cons, List.flatMap_map, Function.comp_def, List.append_assoc]
        have hconst : ∀ (m : ℕ) (w : Word),
            (List.finRange m).flatMap (fun _ => w) ++ w = w ++ (List.finRange m).flatMap (fun _ => w) := by
          intro m w; induction m with
          | zero => simp
          | succ m ihm =>
            simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map,
              Function.comp_def, List.append_assoc] at ihm ⊢
            rw [ihm]
        rw [← List.append_assoc, hconst n, List.append_assoc]
    simpa [detSUnary] using haux ((x.length + 2) ^ M.deg) []
  unfold detInitEncW encDetCfg detInit
  dsimp only
  rw [htape]
  simp [encOneHot]

private theorem core_detInitEncW (M : CanonicalDetSpaceTM) : CorePolyTimeFn (detInitEncW M) := by
  let blankCell := encOneHot (M.numG + 1) M.tm.blank.val
  have hS := core_detSUnary M
  rcases hS with ⟨ws⟩
  have htape' : CorePolyTimeFn (fun x => (detSUnary M x).foldl (fun acc _ => blankCell ++ acc) []) := by
    let step : Bool → Word → Word → Word := fun _ acc _ =>
      let rem := fstWord acc
      if rem.isEmpty then acc else pairWord rem.tail (blankCell ++ sndWord acc)
    have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
    have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
      (core_ite (core_isNil_of (core_fst_of hacc)) hacc
        (core_pair (core_tailW_of (core_fst_of hacc)) (core_append (core_const blankCell) (core_snd_of hacc)))).of_eq
        fun p => by dsimp only [step]; cases fstWord (fstWord (sndWord p)) <;> rfl
    have hloop := core_loopBits_bounded ⟨ws⟩ (core_pair ⟨ws⟩ (core_const [])) hstep
      (fun u acc => ∃ rem out, rem.length ≤ (detSUnary M u).length ∧ acc = pairWord rem out ∧
        out.length ≤ ((detSUnary M u).length - rem.length) * (M.numG + 1))
      (2 * ws.coeff + ws.coeff * (M.numG + 1) + 4) ws.deg
      (fun u => ⟨detSUnary M u, [], le_rfl, rfl, Nat.zero_le _⟩)
      (fun u _ acc ⟨rem, out, hrl, hacc, ho⟩ => by
        subst hacc
        have hsl := ws.len_le u
        have h1 : 1 ≤ (u.length + 1) ^ ws.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hmul : ((detSUnary M u).length - rem.length) * (M.numG + 1) ≤
            (ws.coeff * (M.numG + 1)) * (u.length + 1) ^ ws.deg := by
          calc ((detSUnary M u).length - rem.length) * (M.numG + 1)
              ≤ (detSUnary M u).length * (M.numG + 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
            _ ≤ (ws.coeff * (u.length + 1) ^ ws.deg) * (M.numG + 1) := Nat.mul_le_mul_right _ hsl
            _ = (ws.coeff * (M.numG + 1)) * (u.length + 1) ^ ws.deg := by ring
        refine ⟨by rw [pairWord_length, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega, ?_⟩
        cases rem with
        | nil => exact ⟨[], out, Nat.zero_le _, by simp [step, fstWord_pairWord], ho⟩
        | cons _ rs =>
          refine ⟨rs, blankCell ++ out, by simp at hrl; omega,
            by simp [step, fstWord_pairWord, sndWord_pairWord], ?_⟩
          have hsub : (detSUnary M u).length - rs.length = ((detSUnary M u).length - (rs.length + 1)) + 1 := by
            simp at hrl; omega
          simp only [List.length_cons] at ho
          rw [List.length_append, encOneHot_length M.tm.blank.isLt, hsub, Nat.add_mul, Nat.one_mul]; omega)
    have hfold : ∀ (ys rem out u : Word), rem.length = ys.length →
        ys.foldl (fun a b => step b a u) (pairWord rem out) =
          pairWord [] (ys.foldl (fun a _ => blankCell ++ a) out) := by
      intro ys; induction ys with
      | nil =>
        intro rem out _ h; cases rem with
        | nil => rfl | cons _ _ => simp at h
      | cons _ ys ih =>
        intro rem out u h; cases rem with
        | nil => simp at h
        | cons _ rs =>
          simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          exact ih rs (blankCell ++ out) u (Nat.succ.inj h)
    exact (core_snd_of hloop).of_eq fun x => by
      simpa [sndWord_pairWord] using congrArg sndWord (hfold (detSUnary M x) (detSUnary M x) [] x rfl)
  exact (core_append
    (core_append
      (core_append
        (core_append (core_const [false]) (core_const (encOneHot (M.numQ + 1) M.tm.start.val)))
        (core_consBit_of (core_repFalse_of core_id) true))
      (core_consBit_of (core_tailW_of (core_repFalse_of (core_detSUnary M))) true))
    htape').of_eq fun x => by
      have hSpos : 0 < (x.length + 2) ^ M.deg := Nat.pow_pos (by omega)
      have htl : (List.replicate (detSUnary M x).length false).tail =
          List.replicate ((x.length + 2) ^ M.deg - 1) false := by
        simp only [detSUnary, List.length_replicate]
        conv_lhs => rw [show (x.length + 2) ^ M.deg = ((x.length + 2) ^ M.deg - 1) + 1 by omega]
        rw [List.replicate_succ, List.tail_cons]
      simp [detInitEncW, blankCell, htl, Nat.add_sub_cancel]

private def encSavitchUnary {S E : ℕ} : SavitchNode S E → Word
  | .guessV acc => pairWord [false, false] acc.1
  | .checkAcc v => pairWord [false, true] v.1
  | .reach k u v w =>
    pairWord [true, false]
      (pairWord (List.replicate k.val true) (pairWord u.1 (pairWord v.1 w.1)))

private theorem encSavitchUnary_length_le {S E : ℕ} (v : SavitchNode S E) :
    (encSavitchUnary v).length ≤ 2 * E + 5 * S + 10 := by
  cases v with
  | guessV acc => simp [encSavitchUnary, pairWord_length]; have := acc.2; omega
  | checkAcc w => simp [encSavitchUnary, pairWord_length, w.2]; omega
  | reach k u w m =>
    simp [encSavitchUnary, pairWord_length, u.2, w.2]
    have := k.isLt; have := m.2; omega

private def savitchStepW (M : CanonicalDetSpaceTM) (x nW : Word) : Word :=
  let tag := fstWord nW
  let body := sndWord nW
  let B := detSpaceWidth M.numQ M.numG ((x.length + 2) ^ M.deg) x.length
  if tag == [false, false] then
    if body.length < B then
      pairWord [true, true, true]
        (pairWord (pairWord [false, false] (false :: body))
          (pairWord [false, false] (true :: body)))
    else
      let v := body.reverse
      let u0 := detInitEncW M x
      pairWord [true, true, false]
        (pairWord
          (pairWord [true, false] (pairWord (detBUnary M x) (pairWord u0 (pairWord v []))))
          (pairWord [false, true] v))
  else if tag == [false, true] then
    pairWord [false, false] [detAcceptBitW M x body]
  else
    let kU := fstWord body
    let p1 := sndWord body
    let u := fstWord p1
    let p2 := sndWord p1
    let v := fstWord p2
    let w := sndWord p2
    if kU.isEmpty then
      pairWord [false, false] [detStepBitW M x u v]
    else if w.length < B then
      pairWord [true, true, true]
        (pairWord
          (pairWord [true, false] (pairWord kU (pairWord u (pairWord v (false :: w)))))
          (pairWord [true, false] (pairWord kU (pairWord u (pairWord v (true :: w))))))
    else
      let mid := w.reverse
      let kPrev := kU.tail
      pairWord [true, true, false]
        (pairWord
          (pairWord [true, false] (pairWord kPrev (pairWord u (pairWord mid []))))
          (pairWord [true, false] (pairWord kPrev (pairWord mid (pairWord v [])))))

private theorem savitchStepW_eq (M : CanonicalDetSpaceTM) (x : Word)
    (v : SavitchNode ((detSpaceMachine M).spaceBound x.length) ((detSpaceMachine M).expBound x.length)) :
    savitchStepW M x (encSavitchUnary v) =
      encNodeKind encSavitchUnary (savitchTreeStep (detSpaceMachine M) x v) := by
  cases v with
  | guessV acc =>
    unfold savitchStepW savitchTreeStep
    simp only [encSavitchUnary, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, ↓reduceIte,
      detSpaceMachine]
    by_cases hlt : acc.1.length < detSpaceWidth M.numQ M.numG ((x.length + 2) ^ M.deg) x.length
    · simp only [hlt, ↓reduceIte, ↓reduceDIte, encNodeKind, encSavitchUnary]
    · simp only [hlt, ↓reduceIte, ↓reduceDIte, encNodeKind, encSavitchUnary, detInitEncW_eq, detBUnary]
  | checkAcc w =>
    unfold savitchStepW savitchTreeStep
    simp only [encSavitchUnary, fstWord_pairWord, sndWord_pairWord,
      show ([false, true] == [false, false]) = false from rfl, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte, detAcceptBitW_eq, encNodeKind]
  | reach k u w m =>
    unfold savitchStepW savitchTreeStep
    simp only [encSavitchUnary, fstWord_pairWord, sndWord_pairWord,
      show ([true, false] == [false, false]) = false from rfl,
      show ([true, false] == [false, true]) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero =>
      simp [detStepBitW_eq, encNodeKind]
    | succ k' =>
      simp only [List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.tail_cons, detSpaceMachine]
      by_cases hlt : m.1.length < detSpaceWidth M.numQ M.numG ((x.length + 2) ^ M.deg) x.length
      · simp only [hlt, ↓reduceIte, ↓reduceDIte, encNodeKind, encSavitchUnary, List.replicate_succ]
      · simp only [hlt, ↓reduceIte, ↓reduceDIte, encNodeKind, encSavitchUnary]

private theorem core_savitchStepW (M : CanonicalDetSpaceTM) :
    CorePolyTimeFn (fun p => savitchStepW M (fstWord p) (sndWord p)) := by
  have hx : CorePolyTimeFn (fun p => fstWord p) := core_fst
  have hn : CorePolyTimeFn (fun p => sndWord p) := core_snd
  have htag := core_fst_of hn
  have hbody := core_snd_of hn
  have hB := core_comp (core_detBUnary M) hx
  have hltBody : CorePolyTimeFn (fun p => [decide ((sndWord (sndWord p)).length < (detBUnary M (fstWord p)).length)]) :=
    core_unaryLt_of hbody hB
  have hguessBranch := core_iteBool hltBody
    (core_pair (core_const [true, true, true])
      (core_pair (core_pair (core_const [false, false]) (core_consBit_of hbody false))
        (core_pair (core_const [false, false]) (core_consBit_of hbody true))))
    (core_pair (core_const [true, true, false])
      (core_pair
        (core_pair (core_const [true, false])
          (core_pair hB (core_pair (core_comp (core_detInitEncW M) hx)
            (core_pair (core_reverse_of hbody) (core_const [])))))
        (core_pair (core_const [false, true]) (core_reverse_of hbody))))
  have haccBranch := core_pair (core_const [false, false]) (core_detAcceptBitW M hx hbody)
  have hkU := core_fst_of hbody
  have hp1 := core_snd_of hbody
  have hu := core_fst_of hp1
  have hp2 := core_snd_of hp1
  have hv := core_fst_of hp2
  have hw := core_snd_of hp2
  have hltW := core_unaryLt_of hw hB
  have hreachBranch := core_ite (core_isNil_of hkU)
    (core_pair (core_const [false, false]) (core_detStepBitW M hx hu hv))
    (core_iteBool hltW
      (core_pair (core_const [true, true, true])
        (core_pair
          (core_pair (core_const [true, false])
            (core_pair hkU (core_pair hu (core_pair hv (core_consBit_of hw false)))))
          (core_pair (core_const [true, false])
            (core_pair hkU (core_pair hu (core_pair hv (core_consBit_of hw true)))))))
      (core_pair (core_const [true, true, false])
        (core_pair
          (core_pair (core_const [true, false])
            (core_pair (core_tailW_of hkU) (core_pair hu (core_pair (core_reverse_of hw) (core_const [])))))
          (core_pair (core_const [true, false])
            (core_pair (core_tailW_of hkU) (core_pair (core_reverse_of hw) (core_pair hv (core_const []))))))))
  refine (core_iteBool (core_eq htag (core_const [false, false])) hguessBranch
    (core_iteBool (core_eq htag (core_const [false, true])) haccBranch hreachBranch)).of_eq fun p => ?_
  unfold savitchStepW
  simp only [detBUnary, List.length_replicate]
  by_cases h1 : fstWord (sndWord p) = [false, false]
  · simp [h1]
  · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : fstWord (sndWord p) = [false, true]
    · simp [h2]
    · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
      cases hk : fstWord (sndWord (sndWord p)) with
      | nil => simp [hk]
      | cons _ _ => simp [hk]

private theorem savitchTree_terminates (M : ClockedSpaceMachine) (x : Word) :
    TreeTerminates (savitchTreeStep M x)
      ((M.expBound x.length + 1) * (M.spaceBound x.length + 1)) (.guessV ⟨[], Nat.zero_le _⟩) := by
  have hreach : ∀ (k : ℕ) (hk : k < M.expBound x.length + 1)
      (u v : { l : List Bool // l.length = M.spaceBound x.length }),
      TreeTerminates (savitchTreeStep M x) (k * (M.spaceBound x.length + 1))
        (.reach ⟨k, hk⟩ u v ⟨[], Nat.zero_le _⟩) := by
    intro k; induction k with
    | zero =>
      intro hk u v
      rw [Nat.zero_mul]
      exact ⟨clockedStepBit M x u.1 v.1, by simp [savitchTreeStep]⟩
    | succ k' ih =>
      intro hk u v
      have hguess : ∀ (rem : ℕ) (w : { l : List Bool // l.length ≤ M.spaceBound x.length }),
          w.1.length + rem = M.spaceBound x.length →
          TreeTerminates (savitchTreeStep M x) (rem + 1 + k' * (M.spaceBound x.length + 1))
            (.reach ⟨k' + 1, hk⟩ u v w) := by
        intro rem; induction rem with
        | zero =>
          intro w hw
          have hnot : ¬ w.1.length < M.spaceBound x.length := by omega
          rw [show 0 + 1 + k' * (M.spaceBound x.length + 1) = k' * (M.spaceBound x.length + 1) + 1 by omega]
          unfold TreeTerminates
          simp only [savitchTreeStep, hnot, ↓reduceDIte]
          exact ⟨ih (by omega) u _, ih (by omega) _ v⟩
        | succ rem ihr =>
          intro w hw
          have hlt : w.1.length < M.spaceBound x.length := by omega
          rw [show rem + 1 + 1 + k' * (M.spaceBound x.length + 1) =
            (rem + 1 + k' * (M.spaceBound x.length + 1)) + 1 by omega]
          unfold TreeTerminates
          simp only [savitchTreeStep, hlt, ↓reduceDIte]
          exact ⟨ihr ⟨false :: w.1, hlt⟩ (by simp; omega), ihr ⟨true :: w.1, hlt⟩ (by simp; omega)⟩
      rw [show (k' + 1) * (M.spaceBound x.length + 1) =
        M.spaceBound x.length + 1 + k' * (M.spaceBound x.length + 1) by ring]
      exact hguess (M.spaceBound x.length) ⟨[], Nat.zero_le _⟩ (by simp)
  have htop : ∀ (rem : ℕ) (acc : { l : List Bool // l.length ≤ M.spaceBound x.length }),
      acc.1.length + rem = M.spaceBound x.length →
      TreeTerminates (savitchTreeStep M x)
        (rem + 1 + M.expBound x.length * (M.spaceBound x.length + 1)) (.guessV acc) := by
    intro rem; induction rem with
    | zero =>
      intro acc hacc
      have hnot : ¬ acc.1.length < M.spaceBound x.length := by omega
      rw [show 0 + 1 + M.expBound x.length * (M.spaceBound x.length + 1) =
        M.expBound x.length * (M.spaceBound x.length + 1) + 1 by omega]
      unfold TreeTerminates
      simp only [savitchTreeStep, hnot, ↓reduceDIte]
      refine ⟨hreach (M.expBound x.length) (Nat.lt_succ_self _) _ _, ?_⟩
      cases hE : M.expBound x.length * (M.spaceBound x.length + 1) with
      | zero => exact ⟨clockedAcceptBit M x _, rfl⟩
      | succ _ => simp [TreeTerminates, savitchTreeStep]
    | succ rem ihr =>
      intro acc hacc
      have hlt : acc.1.length < M.spaceBound x.length := by omega
      rw [show rem + 1 + 1 + M.expBound x.length * (M.spaceBound x.length + 1) =
        (rem + 1 + M.expBound x.length * (M.spaceBound x.length + 1)) + 1 by omega]
      unfold TreeTerminates
      simp only [savitchTreeStep, hlt, ↓reduceDIte]
      exact ⟨ihr ⟨false :: acc.1, hlt⟩ (by simp; omega), ihr ⟨true :: acc.1, hlt⟩ (by simp; omega)⟩
  rw [show (M.expBound x.length + 1) * (M.spaceBound x.length + 1) =
    M.spaceBound x.length + 1 + M.expBound x.length * (M.spaceBound x.length + 1) by ring]
  exact htop (M.spaceBound x.length) ⟨[], Nat.zero_le _⟩ (by simp)

/-- **Clocked Cai–Furst (1991) Direction 2 (`InClockedPSPACE ⊆ InClockedUniformPermBottleneck 5`):**
Every language in `InClockedPSPACE` is decided by a genuine `Type 0`, `Countable` clocked
`5`-state (`3`-bit) uniform permutation safe-storage bottleneck machine backed by a physical
`BinaryMachine.Program` pass transducer. -/
theorem clocked_cf91_pspace_subset_width5_perm_bottleneck {L : List Bool → Bool}
    (h : InClockedPSPACE L) : InClockedUniformPermBottleneck 5 L := by
  obtain ⟨M, hDet, hDec⟩ := (inClockedPSPACE_iff_canonical L).mp h
  let Cspace := M.numQ + M.numG + 6
  let Ddeg := max M.deg 1
  have hB_le : ∀ n : ℕ, detSpaceWidth M.numQ M.numG ((n + 2) ^ M.deg) n + 1 ≤
      Cspace * (n + 2) ^ Ddeg := by
    intro n
    have h1 : 1 ≤ (n + 2) ^ Ddeg := Nat.one_le_pow _ _ (by omega)
    have hS : (n + 2) ^ M.deg ≤ (n + 2) ^ Ddeg :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hn : n + 2 ≤ (n + 2) ^ Ddeg := by
      calc n + 2 = (n + 2) ^ 1 := (pow_one _).symm
        _ ≤ (n + 2) ^ Ddeg := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    unfold detSpaceWidth
    have hmul : (n + 2) ^ M.deg * (M.numG + 1) ≤ (M.numG + 1) * (n + 2) ^ Ddeg := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hS
    have hconst : M.numQ + 3 ≤ (M.numQ + 3) * (n + 2) ^ Ddeg := Nat.le_mul_of_pos_right _ h1
    change _ ≤ (M.numQ + M.numG + 6) * (n + 2) ^ Ddeg
    have : (M.numQ + M.numG + 6) * (n + 2) ^ Ddeg =
        (M.numQ + 3) * (n + 2) ^ Ddeg + (M.numG + 1) * (n + 2) ^ Ddeg +
          (n + 2) ^ Ddeg + (n + 2) ^ Ddeg := by ring
    omega
  let dC := Cspace * Cspace
  let dD := 2 * Ddeg
  have hdepth_le : ∀ n : ℕ,
      ((detSpaceMachine M).expBound n + 1) * ((detSpaceMachine M).spaceBound n + 1) ≤
        dC * (n + 2) ^ dD := fun n => by
    have hb := hB_le n
    change (detSpaceWidth M.numQ M.numG ((n + 2) ^ M.deg) n + 1) *
        (detSpaceWidth M.numQ M.numG ((n + 2) ^ M.deg) n + 1) ≤ dC * (n + 2) ^ dD
    calc _ ≤ (Cspace * (n + 2) ^ Ddeg) * (Cspace * (n + 2) ^ Ddeg) := Nat.mul_le_mul hb hb
      _ = dC * ((n + 2) ^ Ddeg * (n + 2) ^ Ddeg) := by dsimp [dC]; ring
      _ = dC * (n + 2) ^ dD := by rw [← pow_add, show Ddeg + Ddeg = dD by dsimp [dD]; omega]
  let nodeBoundFn : Word → Word := fun x =>
    List.replicate (7 * detSpaceWidth M.numQ M.numG ((x.length + 2) ^ M.deg) x.length + 10) true
  have hnodeBound : CorePolyTimeFn nodeBoundFn :=
    (core_append (core_unaryLenMul (core_const (List.replicate 7 true)) (core_detBUnary M))
      (core_const (List.replicate 10 true))).of_eq fun x => by
      simp only [nodeBoundFn, detBUnary, List.length_replicate, ← List.replicate_add]
  refine inClockedUniformPermBottleneck5_of_coreTree dC dD
    (fun x => SavitchNode ((detSpaceMachine M).spaceBound x.length) ((detSpaceMachine M).expBound x.length))
    (fun _ => encSavitchUnary) nodeBoundFn hnodeBound
    (fun x v => by
      have h := encSavitchUnary_length_le v
      simp only [nodeBoundFn, List.length_replicate, detSpaceMachine] at h ⊢; omega)
    (fun _ => .guessV ⟨[], Nat.zero_le _⟩)
    (core_const (pairWord [false, false] []))
    (fun x => savitchTreeStep (detSpaceMachine M) x)
    (savitchStepW M) (core_savitchStepW M) (savitchStepW_eq M)
    (fun x => by
      rw [evalNode_eq_of_terminates _ (savitchTree_terminates (detSpaceMachine M) x) _ (hdepth_le x.length),
          evalNode_savitch_root, detSpaceMachine_run_eq M hDet hDec x])

/-- **Clocked Cai–Furst (1991) Direction 2 (Unrestricted Width-`5`):**
`InClockedPSPACE L → InClockedUniformBottleneck 5 L`. -/
theorem clocked_cf91_pspace_subset_width5_bottleneck {L : List Bool → Bool}
    (h : InClockedPSPACE L) : InClockedUniformBottleneck 5 L :=
  inClockedUniformPermBottleneck_subset_inClockedUniformBottleneck
    (clocked_cf91_pspace_subset_width5_perm_bottleneck h)

end Direction2Savitch

/-! ## Section 2: Flagship Constant-Width Equivalences, Clocked `TQBF`, and `S₄` Sharpness -/

section FlagshipAndTQBF

open PNP.SelfReduciblePSPACE (qbfWord decodeQBF encodeQBF)
open PNP.FiniteSearch (Formula)

/-- **Clocked Cai–Furst (1991) Flagship Theorem (`InClockedPSPACE = InClockedUniformBottleneck 5`):**
A language `L` belongs to `InClockedPSPACE` (genuine deterministic polynomial-space `CKS.TapeATM`)
if and only if it is decided by a `5`-state (`3`-bit) clocked uniform safe-storage bottleneck
machine backed by a physical `BinaryMachine.Program` pass transducer. -/
theorem clocked_cf91_pspace_eq_three_bit_bottleneck (L : List Bool → Bool) :
    InClockedPSPACE L ↔ InClockedUniformBottleneck 5 L :=
  ⟨clocked_cf91_pspace_subset_width5_bottleneck, clocked_cf91_bottleneck_subset_pspace⟩

/-- **Clocked Cai–Furst (1991) Permutation Characterization
(`InClockedPSPACE = InClockedUniformPermBottleneck 5`):**
A language `L` belongs to `InClockedPSPACE` if and only if it is decided by a `5`-state (`3`-bit)
clocked uniform permutation safe-storage bottleneck machine. -/
theorem clocked_cf91_pspace_eq_width5_perm_bottleneck (L : List Bool → Bool) :
    InClockedPSPACE L ↔ InClockedUniformPermBottleneck 5 L :=
  ⟨clocked_cf91_pspace_subset_width5_perm_bottleneck,
    fun h => clocked_cf91_bottleneck_subset_pspace
      (inClockedUniformPermBottleneck_subset_inClockedUniformBottleneck h)⟩

/-- **Clocked Constant-Width Universality (`InClockedPSPACE = InClockedUniformBottleneck W` for
every `W ≥ 5`):** Every constant bottleneck width `W ≥ 5` captures `InClockedPSPACE` exactly. -/
theorem clocked_cf91_pspace_eq_widthW_bottleneck {W : ℕ} (hW : 5 ≤ W) (L : List Bool → Bool) :
    InClockedPSPACE L ↔ InClockedUniformBottleneck W L :=
  ⟨fun h => inClockedUniformBottleneck_mono hW (clocked_cf91_pspace_subset_width5_bottleneck h),
    clocked_cf91_bottleneck_subset_pspace⟩

/-- **Clocked Constant-Width Permutation Universality
(`InClockedPSPACE = InClockedUniformPermBottleneck W` for every `W ≥ 5`):**
Every constant permutation bottleneck width `W ≥ 5` captures `InClockedPSPACE` exactly. -/
theorem clocked_cf91_pspace_eq_widthW_perm_bottleneck {W : ℕ} (hW : 5 ≤ W) (L : List Bool → Bool) :
    InClockedPSPACE L ↔ InClockedUniformPermBottleneck W L :=
  ⟨fun h => inClockedUniformPermBottleneck_mono hW
      (clocked_cf91_pspace_subset_width5_perm_bottleneck h),
    fun h => clocked_cf91_bottleneck_subset_pspace
      (inClockedUniformPermBottleneck_subset_inClockedUniformBottleneck h)⟩

/-- **Clocked Three-Bit (`5`-State) Bottleneck Minimality & Sharpness
(`clocked_cf91_three_bit_width5_sharpness`):** Re-anchors the `S₃`/`S₄` solvability versus `A₅`
non-solvability threshold directly onto the non-collapsed clocked `PSPACE` and constant-width
bottleneck classes (`InClockedPSPACE`, `InClockedUniformBottleneck W`,
`InClockedUniformPermBottleneck W`), alongside the explicit countable anti-collapse witnesses. -/
theorem clocked_cf91_three_bit_width5_sharpness :
    (Nat.clog 2 5 = 3 ∧ 2 ^ 2 = 4 ∧ 4 < 5 ∧ 5 ≤ 2 ^ 3) ∧
    (Group.IsSolvable (Equiv.Perm (Fin 3)) ∧ Group.IsSolvable (Equiv.Perm (Fin 4)) ∧
      ¬ Group.IsSolvable (Equiv.Perm (Fin 5))) ∧
    (∀ P : PermBranchingProg 2 2, ∃ x : Fin 2 → Bool, P.eval x ≠ and2 x) ∧
    (∀ W : ℕ, 5 ≤ W → ∀ L : List Bool → Bool,
      InClockedPSPACE L ↔ InClockedUniformBottleneck W L) ∧
    (∀ W : ℕ, 5 ≤ W → ∀ L : List Bool → Bool,
      InClockedPSPACE L ↔ InClockedUniformPermBottleneck W L) ∧
    (∃ L : List Bool → Bool, ¬ InClockedPSPACE L) :=
  ⟨by decide,
   ⟨s3_isSolvable, s4_isSolvable, s5_not_isSolvable⟩,
   cf91_width2_perm_cannot_compute_and2,
   fun _ hW L => clocked_cf91_pspace_eq_widthW_bottleneck hW L,
   fun _ hW L => clocked_cf91_pspace_eq_widthW_perm_bottleneck hW L,
   clocked_cf91_pspace_not_all⟩

private def parseUnaryRawStep (b : Bool) (s : Word) : Word :=
  let done := (fstWord s).headD false
  let r := sndWord s
  let nU := fstWord r
  let tailRev := sndWord r
  if done then pairWord [true] (pairWord nU (b :: tailRev))
  else if b then pairWord [false] (pairWord (true :: nU) tailRev)
  else pairWord [true] (pairWord nU tailRev)

private def parseUnaryStep (b : Bool) (acc : Word) : Word :=
  let rem := fstWord acc
  if rem.isEmpty then acc else pairWord rem.tail (parseUnaryRawStep b (sndWord acc))

private def parseUnaryW (x : Word) : Word :=
  let res := sndWord (x.foldl (fun a b => parseUnaryStep b a)
    (pairWord x (pairWord [false] (pairWord [] []))))
  pairWord (fstWord res) (pairWord (fstWord (sndWord res)) (sndWord (sndWord res)).reverse)

private theorem parseUnary_fold_rem (xs : Word) :
    ∀ (rem s : Word), rem.length = xs.length →
      sndWord (xs.foldl (fun a b => parseUnaryStep b a) (pairWord rem s)) =
        xs.foldl (fun s b => parseUnaryRawStep b s) s := by
  induction xs with
  | nil =>
    intro rem s _; simp [sndWord_pairWord]
  | cons b xs ih =>
    intro rem s hlen
    cases rem with
    | nil => simp at hlen
    | cons _ rs =>
      simp only [List.foldl_cons, parseUnaryStep, fstWord_pairWord, sndWord_pairWord,
        List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
      exact ih rs (parseUnaryRawStep b s) (Nat.succ.inj hlen)

private theorem parseUnaryRaw_done (xs : Word) :
    ∀ nU tailRev,
      xs.foldl (fun s b => parseUnaryRawStep b s) (pairWord [true] (pairWord nU tailRev)) =
        pairWord [true] (pairWord nU (xs.reverse ++ tailRev)) := by
  induction xs with
  | nil => intro nU tailRev; simp
  | cons b xs ih =>
    intro nU tailRev
    rw [List.foldl_cons]
    have hstep : parseUnaryRawStep b (pairWord [true] (pairWord nU tailRev)) =
        pairWord [true] (pairWord nU (b :: tailRev)) := by
      simp [parseUnaryRawStep, fstWord_pairWord, sndWord_pairWord]
    rw [hstep, ih]
    simp [List.reverse_cons, List.append_assoc]

private theorem parseUnaryRaw_init (xs : Word) :
    ∀ nU,
      (SATCertificate.parseUnary xs = none →
        fstWord (xs.foldl (fun s b => parseUnaryRawStep b s)
          (pairWord [false] (pairWord nU []))) = [false]) ∧
      (∀ n tail, SATCertificate.parseUnary xs = some (n, tail) →
        xs.foldl (fun s b => parseUnaryRawStep b s) (pairWord [false] (pairWord nU [])) =
          pairWord [true] (pairWord (List.replicate n true ++ nU) tail.reverse)) := by
  induction xs with
  | nil =>
    intro nU
    exact ⟨fun _ => by simp [fstWord_pairWord], fun _ _ h => by simp [SATCertificate.parseUnary] at h⟩
  | cons b xs ih =>
    intro nU
    cases b with
    | false =>
      have hstep : parseUnaryRawStep false (pairWord [false] (pairWord nU [])) =
          pairWord [true] (pairWord nU []) := by
        simp [parseUnaryRawStep, fstWord_pairWord, sndWord_pairWord]
      constructor
      · intro h; simp [SATCertificate.parseUnary] at h
      · intro n tail h
        simp only [SATCertificate.parseUnary, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [List.foldl_cons, hstep, parseUnaryRaw_done]
        simp
    | true =>
      have hstep : parseUnaryRawStep true (pairWord [false] (pairWord nU [])) =
          pairWord [false] (pairWord (true :: nU) []) := by
        simp [parseUnaryRawStep, fstWord_pairWord, sndWord_pairWord]
      have hsub := ih (true :: nU)
      constructor
      · intro h
        simp only [SATCertificate.parseUnary, Option.map_eq_none_iff] at h
        rw [List.foldl_cons, hstep]
        exact hsub.1 h
      · intro n tail h
        simp only [SATCertificate.parseUnary, Option.map_eq_some_iff] at h
        obtain ⟨⟨m, t⟩, hm, hpair⟩ := h
        rcases hpair with ⟨rfl, rfl⟩
        rw [List.foldl_cons, hstep, hsub.2 m t hm]
        simp [List.replicate_succ', List.append_assoc]

private theorem parseUnaryW_none {x : Word} (h : SATCertificate.parseUnary x = none) :
    fstWord (parseUnaryW x) = [false] := by
  unfold parseUnaryW
  rw [parseUnary_fold_rem x x _ rfl, fstWord_pairWord]
  exact (parseUnaryRaw_init x []).1 h

private theorem parseUnaryW_some {x : Word} {n : ℕ} {tail : Word}
    (h : SATCertificate.parseUnary x = some (n, tail)) :
    parseUnaryW x = pairWord [true] (pairWord (List.replicate n true) tail) := by
  unfold parseUnaryW
  rw [parseUnary_fold_rem x x _ rfl, (parseUnaryRaw_init x []).2 n tail h]
  simp [fstWord_pairWord, sndWord_pairWord]

private theorem core_parseUnaryW {xFn : Word → Word} (hx : CorePolyTimeFn xFn) :
    CorePolyTimeFn (fun u => parseUnaryW (xFn u)) := by
  rcases hx with ⟨wx⟩
  let step : Bool → Word → Word → Word := fun b acc _ => parseUnaryStep b acc
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hb : CorePolyTimeFn (fun p => [(fstWord p).headD false]) := core_headD_of core_fst
  have hrem := core_fst_of hacc
  have hs := core_snd_of hacc
  have hdone := core_headD_of (core_fst_of hs)
  have hr := core_snd_of hs
  have hnU := core_fst_of hr
  have htr := core_snd_of hr
  have hraw : CorePolyTimeFn (fun p =>
      parseUnaryRawStep ((fstWord p).headD false) (sndWord (fstWord (sndWord p)))) := by
    have hconsTR := core_iteBool hb (core_consBit_of htr true) (core_consBit_of htr false)
    refine (core_iteBool hdone
      (core_pair (core_const [true]) (core_pair hnU hconsTR))
      (core_iteBool hb
        (core_pair (core_const [false]) (core_pair (core_consBit_of hnU true) htr))
        (core_pair (core_const [true]) (core_pair hnU htr)))).of_eq fun p => ?_
    unfold parseUnaryRawStep
    cases (fstWord p).headD false <;> cases (fstWord (sndWord (fstWord (sndWord p)))).headD false <;> rfl
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p))
      (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) hraw)).of_eq fun p => by
      dsimp only [step, parseUnaryStep]; cases fstWord (fstWord (sndWord p)) <;> rfl
  have hloop := core_loopBits_bounded ⟨wx⟩
    (core_pair ⟨wx⟩ (core_const (pairWord [false] (pairWord [] [])))) hstep
    (fun u acc => ∃ rem done nU tailRev,
      acc = pairWord rem (pairWord [done] (pairWord nU tailRev)) ∧
      rem.length + nU.length + tailRev.length ≤ (xFn u).length)
    (2 * wx.coeff + 10) wx.deg
    (fun u => ⟨xFn u, false, [], [], rfl, by simp⟩)
    (fun u b acc ⟨rem, done, nU, tailRev, haccEq, hlen⟩ => by
      subst haccEq
      have hxl := wx.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wx.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hsz : (pairWord rem (pairWord [done] (pairWord nU tailRev))).length ≤
          (2 * wx.coeff + 10) * (u.length + 1) ^ wx.deg := by
        rw [pairWord_length, pairWord_length, pairWord_length, Nat.add_mul, Nat.mul_assoc]
        simp only [List.length_singleton]; omega
      refine ⟨hsz, ?_⟩
      cases rem with
      | nil => exact ⟨[], done, nU, tailRev, by simp [step, parseUnaryStep, fstWord_pairWord], hlen⟩
      | cons _ rs =>
        simp only [step, parseUnaryStep, parseUnaryRawStep, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
        cases done with
        | true =>
          exact ⟨rs, true, nU, b :: tailRev, by simp, by simp at hlen ⊢; omega⟩
        | false =>
          cases b with
          | true => exact ⟨rs, false, true :: nU, tailRev, by simp, by simp at hlen ⊢; omega⟩
          | false => exact ⟨rs, true, nU, tailRev, by simp, by simp at hlen ⊢; omega⟩)
  have hres := core_snd_of hloop
  exact (core_pair (core_fst_of hres)
    (core_pair (core_fst_of (core_snd_of hres)) (core_reverse_of (core_snd_of (core_snd_of hres))))).of_eq
    fun _ => rfl

private def wordMask : Word → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * wordMask bs

private theorem wordMask_testBit (env : Word) :
    ∀ k : ℕ, (wordMask env).testBit k = env.getD k false := by
  induction env with
  | nil => intro k; simp [wordMask]
  | cons b bs ih =>
    intro k
    cases k with
    | zero =>
      cases b <;> simp [wordMask, Nat.testBit_zero]
    | succ k =>
      cases b with
      | false =>
        simp only [wordMask, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
          Nat.testBit_succ, List.getD_cons_succ]
        rw [Nat.mul_div_right _ (by decide), ih k]
      | true =>
        simp only [wordMask, ↓reduceIte, Nat.testBit_succ, List.getD_cons_succ]
        rw [show (1 + 2 * wordMask bs) / 2 = wordMask bs by omega, ih k]

private def encPh : ℕ → Word
  | 0 => [false, false, false] | 1 => [false, false, true] | 2 => [false, true, false]
  | 3 => [false, true, true] | 4 => [true, false, false] | 5 => [true, false, true]
  | _ => [true, true, false]

private def tokEnc (env : Word) : ℕ → Word
  | 0 => [false, false] | 1 => [true, false] | 2 => [true, true]
  | k + 3 => [false, env.getD k false]

private def tokEnvRawStep (env : Word) (b : Bool) (s : Word) : Word :=
  let ph := fstWord s
  let r1 := sndWord s
  let nU := fstWord r1
  let r2 := sndWord r1
  let curU := fstWord r2
  let revB := sndWord r2
  let mk (p : Word) (n c rb : Word) := pairWord p (pairWord n (pairWord c rb))
  if ph == [false, false, false] then
    if b then mk [false, false, false] (true :: nU) [] []
    else mk [false, false, true] nU [] []
  else if ph == [false, false, true] then
    if b then mk [false, true, true] nU [] revB
    else mk [false, true, false] nU [] revB
  else if ph == [false, true, false] then
    if b then mk [false, false, true] nU [] (true :: false :: revB)
    else mk [false, false, true] nU [] (false :: false :: revB)
  else if ph == [false, true, true] then
    if b then mk [true, false, false] nU [] revB
    else mk [false, false, true] nU [] (true :: true :: revB)
  else if ph == [true, false, false] then
    if b then mk [true, false, true] nU [] revB
    else mk [true, true, false] [] [] []
  else if ph == [true, false, true] then
    if b then mk [true, false, true] nU (true :: curU) revB
    else if curU.length < nU.length then
      mk [false, false, true] nU [] (false :: env.getD curU.length false :: revB)
    else mk [true, true, false] [] [] []
  else mk [true, true, false] [] [] []

private def tokEnvStep (env : Word) (b : Bool) (acc : Word) : Word :=
  let rem := fstWord acc
  if rem.isEmpty then acc else pairWord rem.tail (tokEnvRawStep env b (sndWord acc))

private def tokEnvW (xs env : Word) : Word :=
  let s := sndWord (xs.foldl (fun a b => tokEnvStep env b a)
    (pairWord xs (pairWord [false, false, false] (pairWord [] (pairWord [] [])))))
  pairWord (fstWord s) (sndWord (sndWord (sndWord s)))

private theorem tokEnv_fold_rem (env xs : Word) :
    ∀ (rem s : Word), rem.length = xs.length →
      sndWord (xs.foldl (fun a b => tokEnvStep env b a) (pairWord rem s)) =
        xs.foldl (fun s b => tokEnvRawStep env b s) s := by
  induction xs with
  | nil => intro rem s _; simp [sndWord_pairWord]
  | cons b xs ih =>
    intro rem s hlen
    cases rem with
    | nil => simp at hlen
    | cons _ rs =>
      simp only [List.foldl_cons, tokEnvStep, fstWord_pairWord, sndWord_pairWord,
        List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
      exact ih rs (tokEnvRawStep env b s) (Nat.succ.inj hlen)

private theorem tokEnvRaw_step_eq (env : Word) (st : SATCertificate.TokState) (b : Bool)
    (hph : st.1 ≤ 6) :
    (SATCertificate.tokStep st b).1 ≤ 6 ∧
    tokEnvRawStep env b
      (pairWord (encPh st.1) (pairWord (List.replicate st.2.1 true)
        (pairWord (List.replicate st.2.2.1 true) (st.2.2.2.flatMap (tokEnc env))))) =
      pairWord (encPh (SATCertificate.tokStep st b).1)
        (pairWord (List.replicate (SATCertificate.tokStep st b).2.1 true)
          (pairWord (List.replicate (SATCertificate.tokStep st b).2.2.1 true)
            ((SATCertificate.tokStep st b).2.2.2.flatMap (tokEnc env)))) := by
  rcases st with ⟨p, n, cur, rev⟩
  rcases p with _ | _ | _ | _ | _ | _ | _ | p'
  · cases b <;> simp [SATCertificate.tokStep, tokEnvRawStep, encPh, fstWord_pairWord,
      sndWord_pairWord, List.replicate_succ]
  · cases b <;> simp [SATCertificate.tokStep, tokEnvRawStep, encPh, fstWord_pairWord,
      sndWord_pairWord]
  · cases b <;> simp [SATCertificate.tokStep, tokEnvRawStep, encPh, tokEnc, fstWord_pairWord,
      sndWord_pairWord]
  · cases b <;> simp [SATCertificate.tokStep, tokEnvRawStep, encPh, tokEnc, fstWord_pairWord,
      sndWord_pairWord]
  · cases b <;> simp [SATCertificate.tokStep, tokEnvRawStep, encPh, fstWord_pairWord,
      sndWord_pairWord]
  · cases b with
    | true =>
      simp [SATCertificate.tokStep, tokEnvRawStep, encPh, fstWord_pairWord,
        sndWord_pairWord, List.replicate_succ]
    | false =>
      by_cases hlt : cur < n
      · simp [SATCertificate.tokStep, tokEnvRawStep, encPh, tokEnc, fstWord_pairWord,
          sndWord_pairWord, hlt]
      · simp [SATCertificate.tokStep, tokEnvRawStep, encPh, fstWord_pairWord,
          sndWord_pairWord, hlt]
  · simp [SATCertificate.tokStep, tokEnvRawStep, encPh, fstWord_pairWord, sndWord_pairWord]
  · simp at hph; omega

private theorem tokEnvW_eq (xs env : Word) :
    let st := SATCertificate.tokenize xs
    tokEnvW xs env = pairWord (encPh st.1) (st.2.2.2.flatMap (tokEnc env)) := by
  have hfold : ∀ (ys : Word) (st : SATCertificate.TokState), st.1 ≤ 6 →
      ys.foldl (fun s b => tokEnvRawStep env b s)
        (pairWord (encPh st.1) (pairWord (List.replicate st.2.1 true)
          (pairWord (List.replicate st.2.2.1 true) (st.2.2.2.flatMap (tokEnc env))))) =
        let fin := ys.foldl SATCertificate.tokStep st
        pairWord (encPh fin.1) (pairWord (List.replicate fin.2.1 true)
          (pairWord (List.replicate fin.2.2.1 true) (fin.2.2.2.flatMap (tokEnc env)))) := by
    intro ys; induction ys with
    | nil => intro st _; rfl
    | cons b ys ih =>
      intro st hph
      have hst := tokEnvRaw_step_eq env st b hph
      simp only [List.foldl_cons, hst.2]
      exact ih (SATCertificate.tokStep st b) hst.1
  unfold tokEnvW SATCertificate.tokenize
  rw [tokEnv_fold_rem env xs xs _ rfl]
  have h0 : xs.foldl (fun s b => tokEnvRawStep env b s)
      (pairWord [false, false, false] (pairWord [] (pairWord [] []))) =
      let fin := xs.foldl SATCertificate.tokStep (0, (0, (0, [])))
      pairWord (encPh fin.1) (pairWord (List.replicate fin.2.1 true)
        (pairWord (List.replicate fin.2.2.1 true) (fin.2.2.2.flatMap (tokEnc env)))) :=
    hfold xs (0, (0, (0, []))) (by omega)
  rw [h0]; simp [fstWord_pairWord, sndWord_pairWord]

private theorem tokEnvRawStep_inv (env : Word) (b : Bool) (ph nU curU rb : Word) :
    ∃ ph' nU' curU' rb',
      tokEnvRawStep env b (pairWord ph (pairWord nU (pairWord curU rb))) =
        pairWord ph' (pairWord nU' (pairWord curU' rb')) ∧
      ph'.length = 3 ∧ nU'.length ≤ nU.length + 1 ∧ curU'.length ≤ curU.length + 1 ∧
      rb'.length ≤ rb.length + 2 := by
  unfold tokEnvRawStep; simp only [fstWord_pairWord, sndWord_pairWord]
  by_cases h0 : (ph == [false, false, false]) = true
  · simp only [h0, ↓reduceIte]; cases b <;> exact ⟨_, _, _, _, rfl, rfl, by simp, by simp, by simp⟩
  simp only [h0, ↓reduceIte]
  by_cases h1 : (ph == [false, false, true]) = true
  · simp only [h1, ↓reduceIte]; cases b <;> exact ⟨_, _, _, _, rfl, rfl, by simp, by simp, by simp⟩
  simp only [h1, ↓reduceIte]
  by_cases h2 : (ph == [false, true, false]) = true
  · simp only [h2, ↓reduceIte]; cases b <;> exact ⟨_, _, _, _, rfl, rfl, by simp, by simp, by simp⟩
  simp only [h2, ↓reduceIte]
  by_cases h3 : (ph == [false, true, true]) = true
  · simp only [h3, ↓reduceIte]; cases b <;> exact ⟨_, _, _, _, rfl, rfl, by simp, by simp, by simp⟩
  simp only [h3, ↓reduceIte]
  by_cases h4 : (ph == [true, false, false]) = true
  · simp only [h4, ↓reduceIte]; cases b <;> exact ⟨_, _, _, _, rfl, rfl, by simp, by simp, by simp⟩
  simp only [h4, ↓reduceIte]
  by_cases h5 : (ph == [true, false, true]) = true
  · simp only [h5, ↓reduceIte]
    cases b
    · by_cases hlt : curU.length < nU.length <;>
        (simp only [hlt, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, _, _, _, rfl, rfl, by simp, by simp, by simp⟩)
    · exact ⟨_, _, _, _, rfl, rfl, by simp, by simp, by simp⟩
  simp only [h5, ↓reduceIte]; exact ⟨_, _, _, _, rfl, rfl, by simp, by simp, by simp⟩

private theorem core_tokEnvW {xsFn envFn : Word → Word}
    (hxs : CorePolyTimeFn xsFn) (henv : CorePolyTimeFn envFn) :
    CorePolyTimeFn (fun u => tokEnvW (xsFn u) (envFn u)) := by
  rcases hxs with ⟨wxs⟩
  let step : Bool → Word → Word → Word := fun b acc u => tokEnvStep (envFn u) b acc
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hu : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hb : CorePolyTimeFn (fun p => [(fstWord p).headD false]) := core_headD_of core_fst
  have hrem := core_fst_of hacc
  have hs := core_snd_of hacc
  have hph := core_fst_of hs
  have hr1 := core_snd_of hs
  have hnU := core_fst_of hr1
  have hr2 := core_snd_of hr1
  have hcurU := core_fst_of hr2
  have hrb := core_snd_of hr2
  let mkC (p n c rb : Word → Word) (hp : CorePolyTimeFn p) (hn : CorePolyTimeFn n)
      (hc : CorePolyTimeFn c) (hrb' : CorePolyTimeFn rb) :=
    core_pair hp (core_pair hn (core_pair hc hrb'))
  have hbitV : CorePolyTimeFn (fun p =>
      [(envFn (sndWord (sndWord p))).getD
        (fstWord (sndWord (sndWord (sndWord (fstWord (sndWord p)))))).length false]) :=
    core_getD_unary (core_comp henv hu) hcurU
  have hvarRB := core_consBit_of
    (core_iteBool hbitV (core_consBit_of hrb true) (core_consBit_of hrb false)) false
  have hmkDead := core_const (pairWord [true, true, false] (pairWord [] (pairWord [] [])))
  have hrbFT := core_consBit_of (core_consBit_of hrb false) true
  have hrbFF := core_consBit_of (core_consBit_of hrb false) false
  have hrbTT := core_consBit_of (core_consBit_of hrb true) true
  have hraw : CorePolyTimeFn (fun p =>
      tokEnvRawStep (envFn (sndWord (sndWord p))) ((fstWord p).headD false)
        (sndWord (fstWord (sndWord p)))) := by
    refine (core_iteBool (core_eq hph (core_const [false, false, false]))
      (core_iteBool hb
        (mkC _ _ _ _ (core_const [false, false, false]) (core_consBit_of hnU true) (core_const []) (core_const []))
        (mkC _ _ _ _ (core_const [false, false, true]) hnU (core_const []) (core_const [])))
      (core_iteBool (core_eq hph (core_const [false, false, true]))
        (core_iteBool hb
          (mkC _ _ _ _ (core_const [false, true, true]) hnU (core_const []) hrb)
          (mkC _ _ _ _ (core_const [false, true, false]) hnU (core_const []) hrb))
        (core_iteBool (core_eq hph (core_const [false, true, false]))
          (core_iteBool hb
            (mkC _ _ _ _ (core_const [false, false, true]) hnU (core_const []) hrbFT)
            (mkC _ _ _ _ (core_const [false, false, true]) hnU (core_const []) hrbFF))
          (core_iteBool (core_eq hph (core_const [false, true, true]))
            (core_iteBool hb
              (mkC _ _ _ _ (core_const [true, false, false]) hnU (core_const []) hrb)
              (mkC _ _ _ _ (core_const [false, false, true]) hnU (core_const []) hrbTT))
            (core_iteBool (core_eq hph (core_const [true, false, false]))
              (core_iteBool hb
                (mkC _ _ _ _ (core_const [true, false, true]) hnU (core_const []) hrb)
                hmkDead)
              (core_iteBool (core_eq hph (core_const [true, false, true]))
                (core_iteBool hb
                  (mkC _ _ _ _ (core_const [true, false, true]) hnU (core_consBit_of hcurU true) hrb)
                  (core_iteBool (core_unaryLt_of hcurU hnU)
                    (mkC _ _ _ _ (core_const [false, false, true]) hnU (core_const []) hvarRB)
                    hmkDead))
                hmkDead)))))).of_eq fun p => by
      unfold tokEnvRawStep
      dsimp only
      by_cases h0 : (fstWord (sndWord (fstWord (sndWord p))) == [false, false, false]) = true
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        by_cases h1 : (fstWord (sndWord (fstWord (sndWord p))) == [false, false, true]) = true
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : (fstWord (sndWord (fstWord (sndWord p))) == [false, true, false]) = true
          · simp [h2]
          · simp only [h2, ↓reduceIte]
            by_cases h3 : (fstWord (sndWord (fstWord (sndWord p))) == [false, true, true]) = true
            · simp [h3]
            · simp only [h3, ↓reduceIte]
              by_cases h4 : (fstWord (sndWord (fstWord (sndWord p))) == [true, false, false]) = true
              · simp [h4]
              · simp only [h4, ↓reduceIte]
                by_cases h5 : (fstWord (sndWord (fstWord (sndWord p))) == [true, false, true]) = true
                · simp only [h5, ↓reduceIte]
                  cases (fstWord p).headD false <;> simp only [Bool.false_eq_true, ↓reduceIte]
                  · by_cases hlt : (fstWord (sndWord (sndWord (sndWord (fstWord (sndWord p)))))).length <
                        (fstWord (sndWord (sndWord (fstWord (sndWord p))))).length
                    · simp only [hlt, decide_true, ↓reduceIte]
                      cases (envFn (sndWord (sndWord p))).getD
                          (fstWord (sndWord (sndWord (sndWord (fstWord (sndWord p)))))).length false <;> rfl
                    · simp [hlt]
                · simp [h5]
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p))
      (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) hraw)).of_eq fun p => by
      dsimp only [step, tokEnvStep]; cases fstWord (fstWord (sndWord p)) <;> rfl
  have hloop := core_loopBits_bounded ⟨wxs⟩
    (core_pair ⟨wxs⟩ (core_const (pairWord [false, false, false] (pairWord [] (pairWord [] [])))))
    hstep
    (fun u acc => ∃ rem ph nU curU rb,
      acc = pairWord rem (pairWord ph (pairWord nU (pairWord curU rb))) ∧
      rem.length ≤ (xsFn u).length ∧ ph.length = 3 ∧
      nU.length ≤ (xsFn u).length - rem.length ∧
      curU.length ≤ (xsFn u).length - rem.length ∧
      rb.length ≤ 2 * ((xsFn u).length - rem.length))
    (8 * wxs.coeff + 20) wxs.deg
    (fun u => ⟨xsFn u, [false, false, false], [], [], [], rfl, le_rfl, rfl, by simp, by simp, by simp⟩)
    (fun u b acc ⟨rem, ph, nU, curU, rb, haccEq, hrl, hphL, hnL, hcurL, hrbL⟩ => by
      subst haccEq
      have hxl := wxs.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wxs.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hsz : (pairWord rem (pairWord ph (pairWord nU (pairWord curU rb)))).length ≤
          (8 * wxs.coeff + 20) * (u.length + 1) ^ wxs.deg := by
        rw [pairWord_length, pairWord_length, pairWord_length, pairWord_length, hphL,
          Nat.add_mul, Nat.mul_assoc]
        omega
      refine ⟨hsz, ?_⟩
      cases rem with
      | nil =>
        exact ⟨[], ph, nU, curU, rb, by simp [step, tokEnvStep, fstWord_pairWord],
          hrl, hphL, hnL, hcurL, hrbL⟩
      | cons _ rs =>
        have hstepSub : (xsFn u).length - rs.length = ((xsFn u).length - (rs.length + 1)) + 1 := by
          simp at hrl; omega
        simp only [List.length_cons] at hrl hnL hcurL hrbL
        simp only [step, tokEnvStep, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        obtain ⟨ph', nU', curU', rb', hEq, hph', hn', hc', hrb'⟩ :=
          tokEnvRawStep_inv (envFn u) b ph nU curU rb
        exact ⟨rs, ph', nU', curU', rb', by rw [hEq], by omega, hph',
          by omega, by omega, by omega⟩)
  have hsOut := core_snd_of hloop
  exact (core_pair (core_fst_of hsOut) (core_snd_of (core_snd_of (core_snd_of hsOut)))).of_eq
    fun _ => rfl

private def rpnBitRawStep (b : Bool) (s : Word) : Word :=
  let half := (fstWord s).headD false
  let r1 := sndWord s
  let b0 := (fstWord r1).headD false
  let r2 := sndWord r1
  let ok := (fstWord r2).headD false
  let stk := sndWord r2
  let mk (h x o : Bool) (st : Word) := pairWord [h] (pairWord [x] (pairWord [o] st))
  if !half then mk true b ok stk
  else if !ok then mk false false false []
  else if !b0 then mk false false true (b :: stk)
  else if !b then
    if stk.isEmpty then mk false false false []
    else mk false false true ((!stk.headD false) :: stk.tail)
  else
    if stk.isEmpty || stk.tail.isEmpty then mk false false false []
    else mk false false true ((stk.headD false && stk.tail.headD false) :: stk.tail.tail)

private def rpnBitStep (b : Bool) (acc : Word) : Word :=
  let rem := fstWord acc
  if rem.isEmpty then acc else pairWord rem.tail (rpnBitRawStep b (sndWord acc))

private def rpnBitW (revBits : Word) : Word :=
  let s := sndWord (revBits.foldl (fun a b => rpnBitStep b a)
    (pairWord revBits (pairWord [false] (pairWord [false] (pairWord [true] [])))))
  sndWord (sndWord s)

private theorem rpnBit_fold_rem (bs : Word) :
    ∀ (rem s : Word), rem.length = bs.length →
      sndWord (bs.foldl (fun a b => rpnBitStep b a) (pairWord rem s)) =
        bs.foldl (fun s b => rpnBitRawStep b s) s := by
  induction bs with
  | nil => intro rem s _; simp [sndWord_pairWord]
  | cons b bs ih =>
    intro rem s hlen
    cases rem with
    | nil => simp at hlen
    | cons _ rs =>
      simp only [List.foldl_cons, rpnBitStep, fstWord_pairWord, sndWord_pairWord,
        List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
      exact ih rs (rpnBitRawStep b s) (Nat.succ.inj hlen)

private theorem rpnBitRaw_fold_eq (env : Word) (rev : List ℕ) :
    ∀ (ok : Bool) (stk : Word),
      (rev.flatMap (tokEnc env)).foldl (fun s b => rpnBitRawStep b s)
        (pairWord [false] (pairWord [false] (pairWord [ok] stk))) =
      let r := rev.foldl (SATCertificate.rpnStep (wordMask env)) (ok, stk)
      pairWord [false] (pairWord [false] (pairWord [r.1] r.2)) := by
  induction rev with
  | nil => intro ok stk; rfl
  | cons tok rev ih =>
    intro ok stk
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons]
    have hstep : (tokEnc env tok).foldl (fun s b => rpnBitRawStep b s)
        (pairWord [false] (pairWord [false] (pairWord [ok] stk))) =
        let r := SATCertificate.rpnStep (wordMask env) (ok, stk) tok
        pairWord [false] (pairWord [false] (pairWord [r.1] r.2)) := by
      cases ok with
      | false =>
        rcases tok with _ | _ | _ | k <;>
          simp [tokEnc, rpnBitRawStep, SATCertificate.rpnStep, fstWord_pairWord, sndWord_pairWord]
      | true =>
        rcases tok with _ | _ | _ | k
        · simp [tokEnc, rpnBitRawStep, SATCertificate.rpnStep, fstWord_pairWord, sndWord_pairWord]
        · cases stk with
          | nil =>
            simp [tokEnc, rpnBitRawStep, SATCertificate.rpnStep, fstWord_pairWord, sndWord_pairWord]
          | cons b tl =>
            simp [tokEnc, rpnBitRawStep, SATCertificate.rpnStep, fstWord_pairWord, sndWord_pairWord]
        · rcases stk with _ | ⟨b1, _ | ⟨b2, tl⟩⟩ <;>
            simp [tokEnc, rpnBitRawStep, SATCertificate.rpnStep, fstWord_pairWord, sndWord_pairWord]
        · simp [tokEnc, rpnBitRawStep, SATCertificate.rpnStep, fstWord_pairWord, sndWord_pairWord,
            wordMask_testBit]
    rw [hstep]
    exact ih _ _

private theorem rpnBitRawStep_inv (b half b0 ok : Bool) (stk : Word) :
    ∃ half' b0' ok' stk',
      rpnBitRawStep b (pairWord [half] (pairWord [b0] (pairWord [ok] stk))) =
        pairWord [half'] (pairWord [b0'] (pairWord [ok'] stk')) ∧
      stk'.length ≤ stk.length + 1 := by
  unfold rpnBitRawStep
  simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons]
  cases half with
  | false => exact ⟨true, b, ok, stk, by simp, by omega⟩
  | true =>
    cases ok with
    | false => exact ⟨false, false, false, [], by simp, by simp⟩
    | true =>
      cases b0 with
      | false => exact ⟨false, false, true, b :: stk, by simp, by simp⟩
      | true =>
        cases b with
        | false =>
          cases stk with
          | nil => exact ⟨false, false, false, [], by simp, by simp⟩
          | cons b1 tl => exact ⟨false, false, true, (!b1) :: tl, by simp, by simp⟩
        | true =>
          rcases stk with _ | ⟨b1, _ | ⟨b2, tl⟩⟩
          · exact ⟨false, false, false, [], by simp, by simp⟩
          · exact ⟨false, false, false, [], by simp, by simp⟩
          · exact ⟨false, false, true, (b1 && b2) :: tl, by simp, by simp⟩

private theorem core_rpnBitW {rbFn : Word → Word} (hrb : CorePolyTimeFn rbFn) :
    CorePolyTimeFn (fun u => rpnBitW (rbFn u)) := by
  rcases hrb with ⟨wrb⟩
  let step : Bool → Word → Word → Word := fun b acc _ => rpnBitStep b acc
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hb : CorePolyTimeFn (fun p => [(fstWord p).headD false]) := core_headD_of core_fst
  have hrem := core_fst_of hacc
  have hs := core_snd_of hacc
  have hhalf := core_headD_of (core_fst_of hs)
  have hr1 := core_snd_of hs
  have hb0 := core_headD_of (core_fst_of hr1)
  have hr2 := core_snd_of hr1
  have hok := core_headD_of (core_fst_of hr2)
  have hstk := core_snd_of hr2
  have hdead := core_const (pairWord [false] (pairWord [false] (pairWord [false] [])))
  have hpushB := core_iteBool hb (core_consBit_of hstk true) (core_consBit_of hstk false)
  have hnegStk := core_iteBool (core_headD_of hstk)
    (core_consBit_of (core_tailW_of hstk) false)
    (core_consBit_of (core_tailW_of hstk) true)
  have handStk := core_iteBool (core_andB_of (core_headD_of hstk) (core_headD_of (core_tailW_of hstk)))
    (core_consBit_of (core_tailW_of (core_tailW_of hstk)) true)
    (core_consBit_of (core_tailW_of (core_tailW_of hstk)) false)
  have hokPair (st : Word → Word) (hst : CorePolyTimeFn st) :=
    core_pair (core_const [false]) (core_pair (core_const [false]) (core_pair (core_const [true]) hst))
  have hraw : CorePolyTimeFn (fun p =>
      rpnBitRawStep ((fstWord p).headD false) (sndWord (fstWord (sndWord p)))) := by
    refine (core_iteBool (core_notB_of hhalf)
      (core_pair (core_const [true]) (core_pair hb (core_pair hok hstk)))
      (core_iteBool (core_notB_of hok) hdead
        (core_iteBool (core_notB_of hb0) (hokPair _ hpushB)
          (core_iteBool (core_notB_of hb)
            (core_ite (core_isNil_of hstk) hdead (hokPair _ hnegStk))
            (core_ite (core_isNil_of hstk) hdead
              (core_ite (core_isNil_of (core_tailW_of hstk)) hdead (hokPair _ handStk))))))).of_eq
      fun p => by
        unfold rpnBitRawStep
        cases (fstWord (sndWord (fstWord (sndWord p)))).headD false with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases (fstWord (sndWord (sndWord (sndWord (fstWord (sndWord p)))))).headD false with
          | false => simp only [Bool.not_false, ↓reduceIte]
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases (fstWord (sndWord (sndWord (fstWord (sndWord p))))).headD false with
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              cases (fstWord p).headD false <;> rfl
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases (fstWord p).headD false with
              | false =>
                simp only [Bool.not_false, ↓reduceIte]
                cases sndWord (sndWord (sndWord (sndWord (fstWord (sndWord p))))) with
                | nil => rfl
                | cons b1 _ => cases b1 <;> rfl
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rcases sndWord (sndWord (sndWord (sndWord (fstWord (sndWord p))))) with _ | ⟨b1, _ | ⟨b2, _⟩⟩
                · rfl
                · rfl
                · cases b1 <;> cases b2 <;> rfl
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p))
      (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) hraw)).of_eq fun p => by
      dsimp only [step, rpnBitStep]; cases fstWord (fstWord (sndWord p)) <;> rfl
  have hloop := core_loopBits_bounded ⟨wrb⟩
    (core_pair ⟨wrb⟩ (core_const (pairWord [false] (pairWord [false] (pairWord [true] []))))) hstep
    (fun u acc => ∃ rem half b0 ok stk,
      acc = pairWord rem (pairWord [half] (pairWord [b0] (pairWord [ok] stk))) ∧
      rem.length + stk.length ≤ (rbFn u).length)
    (2 * wrb.coeff + 20) wrb.deg
    (fun u => ⟨rbFn u, false, false, true, [], rfl, by simp⟩)
    (fun u b acc ⟨rem, half, b0, ok, stk, haccEq, hlen⟩ => by
      subst haccEq
      have hrl := wrb.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wrb.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hsz : (pairWord rem (pairWord [half] (pairWord [b0] (pairWord [ok] stk)))).length ≤
          (2 * wrb.coeff + 20) * (u.length + 1) ^ wrb.deg := by
        rw [pairWord_length, pairWord_length, pairWord_length, pairWord_length, Nat.add_mul,
          Nat.mul_assoc]
        simp only [List.length_singleton]; omega
      refine ⟨hsz, ?_⟩
      cases rem with
      | nil =>
        exact ⟨[], half, b0, ok, stk, by simp [step, rpnBitStep, fstWord_pairWord], hlen⟩
      | cons _ rs =>
        simp only [List.length_cons] at hlen
        simp only [step, rpnBitStep, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        obtain ⟨half', b0', ok', stk', hEq, hst'⟩ := rpnBitRawStep_inv b half b0 ok stk
        exact ⟨rs, half', b0', ok', stk', by rw [hEq], by omega⟩)
  exact (core_snd_of (core_snd_of (core_snd_of hloop))).of_eq fun _ => rfl

private def evalFormulaEnvW (xs env : Word) : Word :=
  let t := tokEnvW xs env
  let ph := fstWord t
  let r := rpnBitW (sndWord t)
  let ok := (fstWord r).headD false
  let stk := sndWord r
  if (ph == [false, false, true]) && ok && !stk.isEmpty && stk.tail.isEmpty then
    [true, stk.headD false]
  else [false, false]

private theorem evalFormulaEnvW_eq (xs env : Word) :
    evalFormulaEnvW xs env =
      match SATCertificate.decodeFormula xs with
      | none => [false, false]
      | some ⟨_, f⟩ => [true, f.eval (fun i => env.getD i.val false)] := by
  have heval := SATCertificate.evalFormulaNat_eq xs (wordMask env)
  unfold evalFormulaEnvW
  rw [tokEnvW_eq xs env]
  simp only [fstWord_pairWord, sndWord_pairWord]
  unfold rpnBitW
  rw [rpnBit_fold_rem _ _ _ rfl, rpnBitRaw_fold_eq env _ true []]
  simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons]
  have hph1 : (encPh (SATCertificate.tokenize xs).1 == [false, false, true]) =
      decide ((SATCertificate.tokenize xs).1 = 1) := by
    rcases h : (SATCertificate.tokenize xs).1 with _ | _ | _ | _ | _ | _ | _ <;> rfl
  rw [hph1]
  unfold SATCertificate.evalFormulaNat at heval
  dsimp only at heval
  cases hd : SATCertificate.decodeFormula xs with
  | none =>
    rw [hd] at heval
    split_ifs at heval with hp hok
    · cases hr : (SATCertificate.tokenize xs).2.2.2.foldl
        (SATCertificate.rpnStep (wordMask env)) (true, []) with
      | mk ok' stk' =>
        rw [hr] at heval hok
        rcases stk' with _ | ⟨b, _ | ⟨_, _⟩⟩ <;> simp_all
    · simp_all
    · simp_all
  | some p =>
    rcases p with ⟨n, f⟩
    have henv_fn : (fun i : Fin n => (wordMask env).testBit i.val) =
        (fun i : Fin n => env.getD i.val false) := by
      funext i; exact wordMask_testBit env i.val
    rw [hd] at heval
    split_ifs at heval with hp hok
    · cases hr : (SATCertificate.tokenize xs).2.2.2.foldl
        (SATCertificate.rpnStep (wordMask env)) (true, []) with
      | mk ok' stk' =>
        rw [hr] at heval hok
        dsimp only at hok
        rcases stk' with _ | ⟨b, _ | ⟨_, _⟩⟩
        · simp at heval
        · simp only [Option.some.injEq] at heval
          simp [hp, hok, heval, henv_fn]
        · simp at heval

private theorem core_evalFormulaEnvW {xsFn envFn : Word → Word}
    (hxs : CorePolyTimeFn xsFn) (henv : CorePolyTimeFn envFn) :
    CorePolyTimeFn (fun u => evalFormulaEnvW (xsFn u) (envFn u)) := by
  have ht := core_tokEnvW hxs henv
  have hph := core_fst_of ht
  have hr := core_rpnBitW (core_snd_of ht)
  have hok := core_headD_of (core_fst_of hr)
  have hstk := core_snd_of hr
  have hcond := core_andB_of
    (core_andB_of (core_andB_of (core_eq hph (core_const [false, false, true])) hok)
      (core_notB_of (core_isNil_of hstk)))
    (core_isNil_of (core_tailW_of hstk))
  exact (core_iteBool hcond
    (core_consBit_of (core_headD_of hstk) true) (core_const [false, false])).of_eq fun _ => rfl

private def qbfStepW (x v : Word) : Word :=
  let pu := parseUnaryW x
  let done := (fstWord pu).headD false
  let nU := fstWord (sndWord pu)
  let tail := sndWord (sndWord pu)
  let qs := tail.take nU.length
  let body := tail.drop nU.length
  let ev := evalFormulaEnvW (nU ++ [false] ++ body) v.reverse
  if done && decide (nU.length ≤ tail.length) && ev.headD false then
    if v.length < nU.length then
      if qs.getD v.length false then encNodeKind id (.orNode (false :: v) (true :: v))
      else encNodeKind id (.andNode (false :: v) (true :: v))
    else encNodeKind id (.leaf (ev.tail.headD false))
  else encNodeKind id (.leaf false)

private theorem restrictQBFByRev_quantifiers (v : List Bool) (qs : List Bool)
    (f : Formula qs.length) :
    (restrictQBFByRev v ⟨qs, f⟩).1 = qs.drop v.length := by
  induction v with
  | nil => simp [restrictQBFByRev]
  | cons b acc ih =>
    simp only [restrictQBFByRev, List.length_cons]
    cases hr : restrictQBFByRev acc ⟨qs, f⟩ with
    | mk qs' f' =>
      rw [hr] at ih
      cases qs' with
      | nil =>
        have hge : qs.length ≤ acc.length := by
          have := congrArg List.length ih; simp at this; omega
        rw [List.drop_eq_nil_of_le (by omega)]
      | cons q qs'' =>
        have hlt : acc.length < qs.length := by
          have := congrArg List.length ih; simp at this; omega
        have hcons : qs.drop acc.length = qs[acc.length]'hlt :: qs.drop (acc.length + 1) :=
          List.drop_eq_getElem_cons hlt
        rw [hcons] at ih
        exact (List.cons.inj ih).2

private def restrictQBFOne (b : Bool) : QBFNode → QBFNode
  | ⟨[], f⟩ => ⟨[], f⟩
  | ⟨_ :: qs, f⟩ => ⟨qs, f.restrict b⟩

private theorem restrictQBFOne_eval (b : Bool) :
    ∀ (q : QBFNode) (ρ : Fin (restrictQBFOne b q).1.length → Bool),
      (restrictQBFOne b q).2.eval ρ =
        q.2.eval (fun j =>
          if hj : j.val = 0 then b
          else ρ ⟨j.val - 1, by
            rcases q with ⟨_ | ⟨_, qs'⟩, _⟩
            · exact absurd j.isLt (Nat.not_lt_zero _)
            · have := j.isLt; simp [restrictQBFOne] at this ⊢; omega⟩) := by
  rintro ⟨_ | ⟨_, qs'⟩, f⟩ ρ
  · congr 1; funext j; exact absurd j.isLt (Nat.not_lt_zero _)
  · dsimp only [restrictQBFOne] at ρ ⊢
    rw [Formula.eval_restrict]
    congr 1; funext j; cases j using Fin.cases <;> simp [FiniteSearch.extend]

private theorem restrictQBFByRev_eval (v : List Bool) :
    ∀ (p : QBFNode) (ρ : Fin (restrictQBFByRev v p).1.length → Bool),
      (restrictQBFByRev v p).2.eval ρ =
        p.2.eval (fun i =>
          if _ : i.val < v.length then v.reverse.getD i.val false
          else ρ ⟨i.val - v.length, by
            rw [restrictQBFByRev_length]; omega⟩) := by
  induction v with
  | nil =>
    intro p ρ
    simp only [restrictQBFByRev, List.length_nil, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
    rfl
  | cons b acc ih =>
    intro p ρ
    have hev1 := restrictQBFOne_eval b (restrictQBFByRev acc p) ρ
    change (restrictQBFOne b (restrictQBFByRev acc p)).2.eval ρ = _
    rw [hev1, ih p]
    congr 1; funext i
    by_cases hi1 : i.val < acc.length
    · have hi2 : i.val < (b :: acc).length := by simp; omega
      simp only [hi1, hi2, ↓reduceDIte, List.reverse_cons]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [hi1])]
    · by_cases hiEq : i.val = acc.length
      · have hi2 : i.val < (b :: acc).length := by simp; omega
        simp only [hi1, hi2, ↓reduceDIte]
        simp only [hiEq, Nat.sub_self, ↓reduceDIte, List.reverse_cons]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
          List.length_reverse, Nat.sub_self]
        rfl
      · have hi2 : ¬ i.val < (b :: acc).length := by simp; omega
        have hnz : i.val - acc.length ≠ 0 := by omega
        simp only [hi1, hi2, ↓reduceDIte, hnz]
        exact congrArg ρ (Fin.ext (by simp; omega))

private theorem encodeBody_cast {m n : ℕ} (h : m = n) (f : Formula m) :
    SATCertificate.encodeBody (h ▸ f) = SATCertificate.encodeBody f := by
  subst h; rfl

private theorem decodeQBF_of_formula {x tail : Word} {n : ℕ}
    (hpu : SATCertificate.parseUnary x = some (n, tail)) (hle : n ≤ tail.length) :
    (∀ f : Formula n,
      SATCertificate.decodeFormula (List.replicate n true ++ [false] ++ tail.drop n) = some ⟨n, f⟩ →
        decodeQBF x = some ⟨tail.take n, (by simp [hle] : (tail.take n).length = n).symm ▸ f⟩) ∧
    (SATCertificate.decodeFormula (List.replicate n true ++ [false] ++ tail.drop n) = none →
        decodeQBF x = none) := by
  have hqsLen : (tail.take n).length = n := by simp [hle]
  have hx : x = SATCertificate.unary n ++ tail := SATCertificate.parseUnary_sound hpu
  constructor
  · intro f hf
    have hfs := SATCertificate.decodeFormula_sound hf
    have hbody : tail.drop n = SATCertificate.encodeBody f := by
      unfold SATCertificate.encodeFormula SATCertificate.unary at hfs
      exact @List.append_cancel_left Bool (List.replicate n true ++ [false]) _ _
        (by simpa [List.append_assoc] using hfs)
    have hxEq : x = encodeQBF (tail.take n) (hqsLen.symm ▸ f) := by
      unfold encodeQBF
      rw [encodeBody_cast hqsLen.symm f, ← hbody, hx, List.append_assoc, List.take_append_drop]
      simp [hqsLen]
    rw [hxEq, SelfReduciblePSPACE.decodeQBF_encodeQBF]
  · intro hnone
    cases hd : decodeQBF x with
    | none => rfl
    | some qf =>
      rcases qf with ⟨qs, f⟩
      have hxs := SelfReduciblePSPACE.decodeQBF_sound hd
      have hp2 : SATCertificate.parseUnary x = some (qs.length, qs ++ SATCertificate.encodeBody f) := by
        rw [hxs]; unfold encodeQBF; rw [List.append_assoc, SATCertificate.parseUnary_append]
      rw [hpu] at hp2
      simp only [Option.some.injEq, Prod.mk.injEq] at hp2
      rcases hp2 with ⟨hneq, hteq⟩
      subst hneq; subst hteq
      have hdrop : (qs ++ SATCertificate.encodeBody f).drop qs.length = SATCertificate.encodeBody f :=
        List.drop_left
      have hform : List.replicate qs.length true ++ [false] ++
          (qs ++ SATCertificate.encodeBody f).drop qs.length = SATCertificate.encodeFormula f := by
        rw [hdrop]; rfl
      rw [hform, SATCertificate.decodeFormula_encodeFormula] at hnone
      cases hnone

private theorem qbfWordTreeStep_none' {x : Word} (hdec : decodeQBF x = none)
    (node : { bs : List Bool // bs.length ≤ x.length }) :
    qbfWordTreeStep x node = .leaf false := by
  unfold qbfWordTreeStep; split
  · rfl
  · next _ hp => rw [hdec] at hp; cases hp

private theorem qbfWordTreeStep_nil' {x : Word} {p : QBFNode} (hdec : decodeQBF x = some p)
    (node : { bs : List Bool // bs.length ≤ x.length }) {f : Formula 0}
    (hcur : restrictQBFByRev node.1 p = ⟨[], f⟩) :
    qbfWordTreeStep x node = .leaf (f.eval Fin.elim0) := by
  unfold qbfWordTreeStep; split
  · next h => rw [hdec] at h; cases h
  · next _ hp =>
    rw [hdec] at hp; cases hp; split
    · next _ hf => rw [hcur] at hf; cases hf; rfl
    · next _ _ _ hf => rw [hcur] at hf; cases hf

private theorem qbfWordTreeStep_cons' {x : Word} {p : QBFNode} (hdec : decodeQBF x = some p)
    (node : { bs : List Bool // bs.length ≤ x.length }) {q : Bool} {qs' : List Bool}
    {f : Formula (q :: qs').length} (hcur : restrictQBFByRev node.1 p = ⟨q :: qs', f⟩)
    (hsucc : node.1.length + 1 ≤ x.length) :
    qbfWordTreeStep x node =
      if q then .orNode ⟨false :: node.1, hsucc⟩ ⟨true :: node.1, hsucc⟩
      else .andNode ⟨false :: node.1, hsucc⟩ ⟨true :: node.1, hsucc⟩ := by
  unfold qbfWordTreeStep; split
  · next h => rw [hdec] at h; cases h
  · next _ hp =>
    rw [hdec] at hp; cases hp; split
    · next _ hf => rw [hcur] at hf; cases hf
    · next _ _ _ hf => rw [hcur] at hf; cases hf; rfl

private theorem qbfNode_eval_of_eq {q : QBFNode} {f' : Formula 0} (h : q = ⟨[], f'⟩) :
    q.2.eval (by rw [h]; exact Fin.elim0) = f'.eval Fin.elim0 := by
  subst h; rfl

private theorem formula_eval_cast {m n : ℕ} (h : m = n) (f : Formula m) (g : ℕ → Bool) :
    (h ▸ f).eval (fun i => g i.val) = f.eval (fun i => g i.val) := by
  subst h; rfl

private theorem qbfStepW_eq (x : Word) (node : { bs : List Bool // bs.length ≤ x.length }) :
    qbfStepW x node.1 = encNodeKind (fun z : { bs : List Bool // bs.length ≤ x.length } => z.1)
      (qbfWordTreeStep x node) := by
  unfold qbfStepW
  cases hpu : SATCertificate.parseUnary x with
  | none =>
    have hdec : decodeQBF x = none := by simp [decodeQBF, hpu]
    dsimp only
    rw [qbfWordTreeStep_none' hdec, parseUnaryW_none hpu]; rfl
  | some p =>
    rcases p with ⟨n, tail⟩
    rw [parseUnaryW_some hpu]
    simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, List.length_replicate,
      Bool.true_and]
    by_cases hle : n ≤ tail.length
    · simp only [hle, decide_true, Bool.true_and]
      have hqsLen : (tail.take n).length = n := by simp [hle]
      rw [evalFormulaEnvW_eq]
      cases hf : SATCertificate.decodeFormula (List.replicate n true ++ [false] ++ tail.drop n) with
      | none =>
        rw [qbfWordTreeStep_none' ((decodeQBF_of_formula hpu hle).2 hf)]; rfl
      | some nf =>
        rcases nf with ⟨n', f⟩
        have hnEq : n = n' := by
          have hfs := SATCertificate.decodeFormula_sound hf
          have hp1 : SATCertificate.parseUnary (SATCertificate.unary n ++ tail.drop n) =
              some (n, tail.drop n) := SATCertificate.parseUnary_append n (tail.drop n)
          have hp2 : SATCertificate.parseUnary (SATCertificate.encodeFormula f) =
              some (n', SATCertificate.encodeBody f) := SATCertificate.parseUnary_append n' _
          rw [show SATCertificate.unary n ++ tail.drop n =
              List.replicate n true ++ [false] ++ tail.drop n by rfl, hfs, hp2] at hp1
          exact (Prod.mk.inj (Option.some.inj hp1)).1.symm
        rcases hnEq with rfl
        have hdec := (decodeQBF_of_formula hpu hle).1 f hf
        simp only [List.headD_cons, ↓reduceIte]
        have hqDrop := restrictQBFByRev_quantifiers node.1 (tail.take n) (hqsLen.symm ▸ f)
        cases hcur : restrictQBFByRev node.1 ⟨tail.take n, hqsLen.symm ▸ f⟩ with
        | mk qs' f' =>
          rw [hcur] at hqDrop
          cases qs' with
          | nil =>
            rw [qbfWordTreeStep_nil' hdec node hcur]
            have hge : ¬ node.1.length < n := by
              have := congrArg List.length hqDrop; simp [hqsLen] at this; omega
            simp only [hge, ↓reduceIte, List.tail_cons, List.headD_cons]
            have hev := restrictQBFByRev_eval node.1 ⟨tail.take n, hqsLen.symm ▸ f⟩
              (by rw [hcur]; exact Fin.elim0)
            have hval1 : f'.eval Fin.elim0 =
                (hqsLen.symm ▸ f).eval (fun i => node.1.reverse.getD i.val false) := by
              rw [← qbfNode_eval_of_eq hcur, hev]; congr 1; funext i
              have hilt : i.val < node.1.length := by have := i.isLt; dsimp only at this; omega
              simp [hilt]
            rw [hval1, formula_eval_cast hqsLen.symm f (fun k => node.1.reverse.getD k false)]; rfl
          | cons q qs'' =>
            have hlt : node.1.length < n := by
              have := congrArg List.length hqDrop; simp [hqsLen] at this; omega
            have hlen_p : (tail.take n).length ≤ x.length := decodeQBF_quantifiers_le_length hdec
            have hsucc : node.1.length + 1 ≤ x.length := by omega
            rw [qbfWordTreeStep_cons' hdec node hcur hsucc]
            have hqEq : (tail.take n).getD node.1.length false = q := by
              have hlt' : node.1.length < (tail.take n).length := by omega
              have hcons := List.drop_eq_getElem_cons hlt'
              rw [hcons] at hqDrop
              have hq0 := (List.cons.inj hqDrop).1
              rw [List.getD_eq_getElem _ _ hlt', hq0]
            simp only [hlt, ↓reduceIte, hqEq]
            cases q <;> rfl
    · have hdec : decodeQBF x = none := by simp [decodeQBF, hpu, hle]
      rw [qbfWordTreeStep_none' hdec]; simp [hle]; rfl

private theorem core_qbfStepW :
    CorePolyTimeFn (fun p => qbfStepW (fstWord p) (sndWord p)) := by
  have hx := core_fst
  have hv := core_snd
  have hpu := core_parseUnaryW hx
  have hdone := core_headD_of (core_fst_of hpu)
  have hnU := core_fst_of (core_snd_of hpu)
  have htail := core_snd_of (core_snd_of hpu)
  have hqs := core_take_unary htail hnU
  have hbody := core_drop_unary htail hnU
  have hfW := core_append (core_append hnU (core_const [false])) hbody
  have hev := core_evalFormulaEnvW hfW (core_reverse_of hv)
  have hvalid := core_andB_of (core_andB_of hdone (core_unaryLe_of hnU htail)) (core_headD_of hev)
  have hlt := core_unaryLt_of hv hnU
  have hq := core_getD_unary hqs hv
  have hor := core_pair (core_const [true, true, true])
    (core_pair (core_consBit_of hv false) (core_consBit_of hv true))
  have hand := core_pair (core_const [true, true, false])
    (core_pair (core_consBit_of hv false) (core_consBit_of hv true))
  have hleafEv := core_pair (core_const [false, false]) (core_headD_of (core_tailW_of hev))
  have hleafF := core_const (pairWord [false, false] [false])
  exact (core_iteBool hvalid
    (core_iteBool hlt (core_iteBool hq hor hand) hleafEv) hleafF).of_eq fun p => by
      unfold qbfStepW encNodeKind
      dsimp only
      simp only [decide_eq_true_eq]
      split_ifs <;> rfl

private theorem treeTerminates_leaf {Node : Type} {step : Node → NodeKind Node} {v : Node} {b : Bool}
    (h : step v = .leaf b) : ∀ d, TreeTerminates step d v
  | 0 => by simp [TreeTerminates, h]
  | _ + 1 => by simp [TreeTerminates, h]

private theorem qbfWordTreeStep_terminates (x : Word) :
    TreeTerminates (qbfWordTreeStep x) x.length ⟨[], Nat.zero_le _⟩ := by
  cases hdec : decodeQBF x with
  | none => exact treeTerminates_leaf (qbfWordTreeStep_none' hdec _) x.length
  | some p =>
    have haux : ∀ (d : ℕ) (node : { bs : List Bool // bs.length ≤ x.length }),
        (restrictQBFByRev node.1 p).1.length ≤ d →
        TreeTerminates (qbfWordTreeStep x) d node := by
      intro d; induction d with
      | zero =>
        intro node hd
        cases hcur : restrictQBFByRev node.1 p with
        | mk qs f =>
          rw [hcur] at hd
          cases qs with
          | nil => exact treeTerminates_leaf (qbfWordTreeStep_nil' hdec node hcur) 0
          | cons _ _ => simp at hd
      | succ d ih =>
        intro node hd
        cases hcur : restrictQBFByRev node.1 p with
        | mk qs f =>
          rw [hcur] at hd
          cases qs with
          | nil => exact treeTerminates_leaf (qbfWordTreeStep_nil' hdec node hcur) (d + 1)
          | cons q qs' =>
            have hlen_p : p.1.length ≤ x.length := decodeQBF_quantifiers_le_length hdec
            have hlen_cur : (q :: qs').length = p.1.length - node.1.length := by
              simpa [hcur] using restrictQBFByRev_length node.1 p
            have hsucc : node.1.length + 1 ≤ x.length := by simp at hlen_cur; omega
            let cF : { bs : List Bool // bs.length ≤ x.length } := ⟨false :: node.1, hsucc⟩
            let cT : { bs : List Bool // bs.length ≤ x.length } := ⟨true :: node.1, hsucc⟩
            have hF : TreeTerminates (qbfWordTreeStep x) d cF :=
              ih cF (by simp [cF, restrictQBFByRev, hcur]; simp at hd; omega)
            have hT : TreeTerminates (qbfWordTreeStep x) d cT :=
              ih cT (by simp [cT, restrictQBFByRev, hcur]; simp at hd; omega)
            simp only [TreeTerminates, qbfWordTreeStep_cons' hdec node hcur hsucc]
            cases q <;> exact ⟨hF, hT⟩
    exact haux x.length ⟨[], Nat.zero_le _⟩ (by
      simpa [restrictQBFByRev] using decodeQBF_quantifiers_le_length hdec)

/-- **`TQBF ∈ InClockedUniformPermBottleneck 5` (`clocked_cf91_tqbf_in_width5_perm_bottleneck`):**
Raw-word prenex `TQBF` (`PNP.SelfReduciblePSPACE.qbfWord`) is decided by a genuine `Type 0`,
`Countable` clocked `5`-state (`3`-bit) permutation safe-storage bottleneck machine. -/
theorem clocked_cf91_tqbf_in_width5_perm_bottleneck :
    InClockedUniformPermBottleneck 5 qbfWord :=
  inClockedUniformPermBottleneck5_of_coreTree 1 1
    (fun x => { bs : List Bool // bs.length ≤ x.length })
    (fun _ node => node.1) id core_id (fun _ node => node.2)
    (fun _ => ⟨[], Nat.zero_le _⟩) (core_const [])
    qbfWordTreeStep qbfStepW core_qbfStepW qbfStepW_eq
    (fun x => by
      have hterm := qbfWordTreeStep_terminates x
      rw [evalNode_eq_of_terminates _ hterm (1 * (x.length + 2) ^ 1) (by simp)]
      exact qbfWordTreeFamily_eval x)

/-- **`TQBF ∈ InClockedPSPACE` (`clocked_cf91_tqbf_in_pspace`):**
Raw-word prenex `TQBF` belongs to the genuine clocked deterministic polynomial-space class
`InClockedPSPACE`. -/
theorem clocked_cf91_tqbf_in_pspace : InClockedPSPACE qbfWord :=
  (clocked_cf91_pspace_eq_width5_perm_bottleneck qbfWord).mpr
    clocked_cf91_tqbf_in_width5_perm_bottleneck

end FlagshipAndTQBF

end PNP.ClockedCF91PSpaceEquivTheorem
