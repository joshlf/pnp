/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BCEIPBlackBoxTFNPSeparations
import PNP.RamseyBoundedArithAndTFNP
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Multi-Collision Pigeonhole (`t-PPP`), Polynomial-Closeness Collapse, and `Ramsey ∉ PPP`

This module formalizes the black-box multi-collision pigeonhole hierarchy `t-PPP^{dt}` and its
combinatorial and proof-complexity separation from `Ramsey`, `PLS`, and `PPA` following
Jain, Li, Robere, and Xun (*FOCS* 2024, `doi:10.1109/focs61266.2024.00033`, `arXiv:2401.12604`,
*"On Pigeonhole Principles and Ramsey in TFNP"*):

1. **Multi-Collision Pigeonhole (`tPigeonProblem`) & Mandatory Totality Guard:**
   - Defines `tPigeonProblem M N t hguard` under the exact necessary and sufficient totality guard
     `(t - 1) * N < M` (`tPigeon_total_of_guard`, proven choice-free via `Finset` fiber counting
     and sorted `List.finRange` extraction).
   - Proves sharpness (`tPigeon_nontotal_at_guard`): for every `t ≥ 2`, `N ≥ 1`, and
     `M ≤ (t - 1) * N`, the explicit block map `i ↦ i / (t - 1)` has no `t`-collision,
     accompanied by pure-kernel `decide` witnesses at `t = 3, N = 3`: `M = 6` non-total
     (`tPigeon_3_3_6_nontotal_decide`) versus `M = 7` total (`tPigeon_3_3_7_witness_decide`).
   - Proves `InMultiPPP (fun _ => 2) F ↔ InPPP F` (`twoPigeon_eq_inPPP`), yielding unconditional
     `lonelyProblem ∉ 2-PPP^{dt}` and `sodProblem ∉ 2-PPP^{dt}` (`lonely_and_sod_not_in_2ppp`).

2. **Monotone Padding, `PolynomiallyClose`, `SAP`, and `PAP`:**
   - Proves the exact dummy-pigeon padding reduction `tPigeon_pad_monotone` (`QueryReduces 1 0`)
     for all `1 ≤ t₁ ≤ t₂` and `N₁ ≤ N₂`, giving `t-PPP^{dt} ⊆ (t + 1)-PPP^{dt}` unconditionally.
   - Defines `PolynomiallyClose`, subpolynomial thresholds (`Subpolynomial`, `InSAP`), and
     polynomial averaging (`InPAP := InMultiPPP (fun m => m + 2)`).
   - Proves unconditionally (`polyClose_inMultiPPP_iff`) that polynomially close monotone threshold
     functions define the exact same black-box class `InMultiPPP a = InMultiPPP b`, along with
     `InPPP ⊆ InSAP ⊆ InPAP` and `InMultiPPP (fun m => C * (m + 2) ^ D) = InPAP`.

3. **Explicit `t-Pigeon ≤_{bb} Ramsey` Reduction & Unconditional Bounded Obstructions:**
   - Proves `tPigeon_reduces_to_ramsey`: whenever `2 ≤ t`, `1 ≤ N`, `(t - 1) * N < M`, and
     `N ^ (4 * t) / 4 ^ t ≤ M`, `tPigeonProblem M N t` `(2, 0)`-reduces to off-diagonal
     `queryRamseyProblem t (N + 1) M` via `PropositionalRamseyCore.erdos_szekeres_ramsey_unsat`.
   - Proves unconditional bounded adversary separations:
     `queryRamsey_not_reducible_to_tPigeon_bounded` (`2 * M₀ * qd + 2 * sd + k ≤ 2 ^ (k / 2)`),
     `tPigeon_not_reducible_to_smaller_t_bounded` (`M₀ * qd + sd + t₁ ≤ (t₁ - 1) * N₁`), plus
     re-exported `queryRamsey_decision_tree_exp_lb` and `queryRamsey_not_reducible_to_pls`.
   - Constructs unconditional exact local probability distributions (`QueryLocalDist`) with exact
     uniform-injection marginal extension compatibility for both `Ramsey` (up to depth `2 ^ (k / 2) / 2`)
     and `t-Pigeon` (up to depth `(t - 1) * N`) via `ramseyLocalDist` and `tPigeonLocalDist`.

4. **Full Asymptotic Separations Under `JLRXCollisionFreeHorizon`:**
   - Captures the JLRX / FGPR `(d, t, ε)`-collision-free heavy-tree extraction step transparently as
     an explicit predicate `JLRXCollisionFreeHorizon` bridging `QueryLocalDist`, `Lonely`,
     and `SoD` to unbounded `M₀ = 2 ^ polylog(n)` reductions, yielding `Ramsey ∉ InSAP`,
     `Ramsey ∉ InPPP`, strict hierarchy `(t + 1)-PPP^{dt} ⊈ t-PPP^{dt}`,
     `a-PPP^{dt} = b-PPP^{dt} ↔ PolynomiallyClose a b`, `PLS ⊈ PAP`, and `PPA ⊈ PAP`.

## Honest scope notes

- Every result in Sections 1–3, plus `polyClose_inMultiPPP_iff`, `InPPP ⊆ InSAP ⊆ InPAP`,
  `tPigeon_reduces_to_ramsey`, `queryRamsey_not_reducible_to_tPigeon_bounded`,
  `tPigeon_not_reducible_to_smaller_t_bounded`, `lonely_and_sod_not_in_2ppp`, and the
  marginal consistency + zero-on-witness proofs for `ramseyLocalDist` and `tPigeonLocalDist`, are
  proven 100% unconditionally with zero extra hypotheses.
- Lifting bounded `QueryLocalDist` obstructions (at fixed depth `D`) to arbitrary reductions whose
  target size `M₀ = 2 ^ polylog(n)` exceeds `D` requires FGPR/JLRX `(d, t, ε)`-collision-free
  heavy-branch extraction (which separates `uSA` from `SA` and goes beyond plain bounded-depth
  adversary embedding). Rather than introducing assumptions or overclaiming a bounded subset as
  asymptotic, Section 4 isolates this step in the explicit hypothesis predicate
  `JLRXCollisionFreeHorizon`.
-/

set_option autoImplicit false

namespace PNP.JLRXMultiCollision

open PNP.QueryTFNP
open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.PropositionalRamseyCore
open PNP.RamseyBoundedArithAndTFNP
open PNP.BCEIPTFNP

/-! ## Section 1: Multi-Collision Pigeonhole (`tPigeonProblem`) & Sharp Totality Guard -/

/-- Boolean decision-procedure check for a candidate `t`-collision `w : Fin t → Fin M`
of `f : Fin M → Fin N`: all `t` pigeons are pairwise distinct and share a common hole. -/
def tPigeonCheck {M N t : Nat} (f : Fin M → Fin N) (w : Fin t → Fin M) : Bool :=
  decide ((∀ a b : Fin t, a ≠ b → w a ≠ w b) ∧ ∀ a b : Fin t, f (w a) = f (w b))

/-- Verification predicate for a `t`-collision `w : Fin t → Fin M` under oracle `f : Fin M → Fin N`. -/
def tPigeonVerify {M N t : Nat} (f : Fin M → Fin N) (w : Fin t → Fin M) : Prop :=
  Function.Injective w ∧ ∀ a b : Fin t, f (w a) = f (w b)

/-- `tPigeonCheck f w = true` characterizes `tPigeonVerify f w` exactly. -/
theorem tPigeonCheck_eq_true_iff {M N t : Nat} (f : Fin M → Fin N) (w : Fin t → Fin M) :
    tPigeonCheck f w = true ↔ tPigeonVerify f w := by
  dsimp only [tPigeonCheck, tPigeonVerify]
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hinj, heq⟩
    refine ⟨fun a b hab => ?_, heq⟩
    by_contra hne
    exact hinj a b hne hab
  · rintro ⟨hinj, heq⟩
    exact ⟨fun a b hne hab => hne (hinj hab), heq⟩

/-- Choice-free totality of `t`-Pigeon under the sharp guard `(t - 1) * N < M`. -/
theorem tPigeon_total_of_guard {M N t : Nat} (hguard : (t - 1) * N < M)
    (f : Fin M → Fin N) : ∃ w : Fin t → Fin M, tPigeonVerify f w := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  · have hM_pos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hguard
    rcases Nat.eq_zero_or_pos N with rfl | _hN
    · exact Fin.elim0 (f ⟨0, hM_pos⟩)
    · have hex : ∃ y : Fin N, t ≤ ((List.finRange M).filter (fun i => decide (f i = y))).length := by
        by_contra hnone
        have hall : ∀ y : Fin N, (Finset.univ.filter (fun i : Fin M => f i = y)).card ≤ t - 1 := by
          intro y
          have hlt : ((List.finRange M).filter (fun i => decide (f i = y))).length < t :=
            Nat.lt_of_not_ge (fun hge => hnone ⟨y, hge⟩)
          have hnd : ((List.finRange M).filter (fun i => decide (f i = y))).Nodup :=
            (List.nodup_finRange M).filter _
          have hto : ((List.finRange M).filter (fun i => decide (f i = y))).toFinset =
              Finset.univ.filter (fun i : Fin M => f i = y) := by
            ext i
            simp
          rw [← hto, List.toFinset_card_of_nodup hnd]
          omega
        have hdisj : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
            (fun y => Finset.univ.filter (fun i : Fin M => f i = y)) := by
          intro y₁ _ y₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro i hi₁ hi₂
          rw [Finset.mem_filter] at hi₁ hi₂
          exact hne (hi₁.2.symm.trans hi₂.2)
        have hcover : (Finset.univ : Finset (Fin N)).biUnion
            (fun y => Finset.univ.filter (fun i : Fin M => f i = y)) = Finset.univ := by
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
          exact ⟨f i, rfl⟩
        have hcard : M = ∑ y : Fin N, (Finset.univ.filter (fun i : Fin M => f i = y)).card := by
          calc M = (Finset.univ : Finset (Fin M)).card := (Fintype.card_fin M).symm
            _ = ((Finset.univ : Finset (Fin N)).biUnion
                (fun y => Finset.univ.filter (fun i : Fin M => f i = y))).card := by rw [hcover]
            _ = ∑ y : Fin N, (Finset.univ.filter (fun i : Fin M => f i = y)).card :=
              Finset.card_biUnion hdisj
        have hsum_le :
            (∑ y : Fin N, (Finset.univ.filter (fun i : Fin M => f i = y)).card) ≤ N * (t - 1) := by
          calc (∑ y : Fin N, (Finset.univ.filter (fun i : Fin M => f i = y)).card)
              ≤ ∑ _y : Fin N, (t - 1) := Finset.sum_le_sum (fun y _ => hall y)
            _ = N * (t - 1) := by simp [Finset.sum_const, smul_eq_mul]
        rw [Nat.mul_comm] at hsum_le
        omega
      obtain ⟨y, hy_len⟩ := hex
      let L := (List.finRange M).filter (fun i => decide (f i = y))
      have hnd : L.Nodup := (List.nodup_finRange M).filter _
      let w : Fin t → Fin M := fun k => L[k.val]'(Nat.lt_of_lt_of_le k.isLt hy_len)
      refine ⟨w, ?_, ?_⟩
      · intro a b hab
        have ha : w a = L[a.val]'(Nat.lt_of_lt_of_le a.isLt hy_len) := rfl
        have hb : w b = L[b.val]'(Nat.lt_of_lt_of_le b.isLt hy_len) := rfl
        rw [ha, hb] at hab
        have hidx := (List.Nodup.getElem_inj_iff hnd).mp hab
        exact Fin.ext hidx
      · intro a b
        have hma : w a ∈ L := List.getElem_mem _
        have hmb : w b ∈ L := List.getElem_mem _
        have ha_eq : f (w a) = y := of_decide_eq_true (List.mem_filter.mp hma).2
        have hb_eq : f (w b) = y := of_decide_eq_true (List.mem_filter.mp hmb).2
        exact ha_eq.trans hb_eq.symm

/-- Canonical black-box multi-collision pigeonhole search problem `t-Pigeon(M, N)`
under the mandatory totality guard `(t - 1) * N < M`. -/
def tPigeonProblem (M N t : Nat) (hguard : (t - 1) * N < M) : QueryTFNPProblem where
  Q := Fin M
  Ans := Fin N
  Sol := Fin t → Fin M
  Verify := tPigeonVerify
  total := tPigeon_total_of_guard hguard

/-- Sharpness of the totality guard `(t - 1) * N < M`: for every `t ≥ 2`, `N ≥ 1`, and
`M ≤ (t - 1) * N`, the explicit block assignment `i ↦ i / (t - 1)` has no `t`-collision. -/
theorem tPigeon_nontotal_at_guard {M N t : Nat} (ht : 2 ≤ t) (_hN : 1 ≤ N)
    (hM : M ≤ (t - 1) * N) :
    ∃ f : Fin M → Fin N, ∀ w : Fin t → Fin M, ¬ tPigeonVerify f w := by
  have ht1 : 0 < t - 1 := by omega
  let f : Fin M → Fin N := fun i => ⟨i.val / (t - 1), by
    apply Nat.div_lt_of_lt_mul
    exact lt_of_lt_of_le i.isLt (by simpa [Nat.mul_comm] using hM)⟩
  refine ⟨f, fun w hw => ?_⟩
  rcases hw with ⟨hinj, heq⟩
  let r0 : Fin t := ⟨0, by omega⟩
  let q := (w r0).val / (t - 1)
  let g : Fin t → Fin (t - 1) := fun a => ⟨(w a).val - q * (t - 1), by
    have hfa : f (w a) = f (w r0) := heq a r0
    have hdiv : (w a).val / (t - 1) = q := congrArg Fin.val hfa
    have hdm := Nat.div_add_mod (w a).val (t - 1)
    have hm := Nat.mod_lt (w a).val ht1
    rw [hdiv] at hdm
    rw [Nat.mul_comm q (t - 1)]
    omega⟩
  have hginj : Function.Injective g := by
    intro a b hab
    apply hinj
    apply Fin.ext
    have hfa : (w a).val / (t - 1) = q := congrArg Fin.val (heq a r0)
    have hfb : (w b).val / (t - 1) = q := congrArg Fin.val (heq b r0)
    have hdma := Nat.div_add_mod (w a).val (t - 1)
    have hdmb := Nat.div_add_mod (w b).val (t - 1)
    rw [hfa] at hdma
    rw [hfb] at hdmb
    have hsub : (w a).val - q * (t - 1) = (w b).val - q * (t - 1) := congrArg Fin.val hab
    rw [Nat.mul_comm q (t - 1)] at hsub
    omega
  have hcard := Fintype.card_le_of_injective g hginj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Explicit non-total worst-case map `Fin 6 → Fin 3` for `t = 3, N = 3, M = 6`. -/
def f_3_3_6 : Fin 6 → Fin 3 :=
  fun i => ⟨i.val / 2, by omega⟩

/-- Pure-kernel `decide` verification that `t = 3, N = 3, M = 6` (`6 ≤ (3 - 1) * 3`)
has no `3`-collision under `f_3_3_6`. -/
theorem tPigeon_3_3_6_nontotal_decide :
    ((List.finRange 6).all fun a =>
      (List.finRange 6).all fun b =>
        (List.finRange 6).all fun c => !tPigeonCheck f_3_3_6 ![a, b, c]) = true ∧
    ∀ w : Fin 3 → Fin 6, ¬ tPigeonVerify f_3_3_6 w := by
  have hchk :
      ((List.finRange 6).all fun a =>
        (List.finRange 6).all fun b =>
          (List.finRange 6).all fun c => !tPigeonCheck f_3_3_6 ![a, b, c]) = true := by
    decide
  refine ⟨hchk, fun w hw => ?_⟩
  have hvec : ![w 0, w 1, w 2] = w := by
    funext i; fin_cases i <;> rfl
  have hfa := List.all_eq_true.mp hchk (w 0) (List.mem_finRange _)
  have hfb := List.all_eq_true.mp hfa (w 1) (List.mem_finRange _)
  have hfc := List.all_eq_true.mp hfb (w 2) (List.mem_finRange _)
  rw [hvec, (tPigeonCheck_eq_true_iff f_3_3_6 w).mpr hw] at hfc
  cases hfc

/-- Explicit worst-case cyclic map `Fin 7 → Fin 3` for `t = 3, N = 3, M = 7` (`(3 - 1) * 3 < 7`). -/
def f_3_3_7 : Fin 7 → Fin 3 :=
  fun i => ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

/-- Pure-kernel `decide` verification that `![0, 3, 6]` is a valid `3`-collision at `M = 7`,
and bounded search over `Fin 7` succeeds (`M = 7` meets `(3 - 1) * 3 < 7`). -/
theorem tPigeon_3_3_7_witness_decide :
    tPigeonCheck f_3_3_7 ![0, 3, 6] = true ∧
    ((List.finRange 7).any fun a =>
      (List.finRange 7).any fun b =>
        (List.finRange 7).any fun c => tPigeonCheck f_3_3_7 ![a, b, c]) = true := by
  refine ⟨by decide, by decide⟩

/-- Total canonical `t(m)`-Pigeon family on `m` holes and `(t m - 1) * m + 1` pigeons. -/
def tPigeonCanonical (t : Nat → Nat) (m : Nat) : QueryTFNPProblem :=
  tPigeonProblem ((t m - 1) * m + 1) m (t m) (Nat.lt_succ_self _)

/-- Direct `(1, 0)`-reduction from `pigeonProblem n` to `tPigeonCanonical (fun _ => 2) n`. -/
def pigeon_to_twoPigeon (n : Nat) :
    QueryReduces 1 0 (pigeonProblem n) (tPigeonCanonical (fun _ => 2) n) where
  queryMap (q : Fin (((fun _ => 2) n - 1) * n + 1)) :=
    .branch ⟨q.val, by have := q.isLt; simp only at this; omega⟩ .leaf
  solMap (w : Fin 2 → Fin (((fun _ => 2) n - 1) * n + 1)) :=
    .leaf (⟨(w 0).val, by have := (w 0).isLt; simp only at this; omega⟩,
           ⟨(w 1).val, by have := (w 1).isLt; simp only at this; omega⟩)
  queryDepth _ := fun _ => trivial
  solDepth _ := trivial
  sound f (w : Fin 2 → Fin (((fun _ => 2) n - 1) * n + 1)) hw := by
    dsimp only [pigeonProblem, tPigeonCanonical, tPigeonProblem, tPigeonVerify, QueryDT.eval] at hw ⊢
    rcases hw with ⟨hinj, heq⟩
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    refine ⟨fun he => h01 (hinj (Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) he))), ?_⟩
    exact heq 0 1

/-- Direct `(1, 0)`-reduction from `tPigeonCanonical (fun _ => 2) n` back to `pigeonProblem n`. -/
def twoPigeon_to_pigeon (n : Nat) :
    QueryReduces 1 0 (tPigeonCanonical (fun _ => 2) n) (pigeonProblem n) where
  queryMap (q : Fin (n + 1)) :=
    .branch ⟨q.val, by simp only [Nat.reduceSub, Nat.one_mul]; exact q.isLt⟩ .leaf
  solMap (p : Fin (n + 1) × Fin (n + 1)) :=
    .leaf ![⟨p.1.val, by simp only; omega⟩, ⟨p.2.val, by simp only; omega⟩]
  queryDepth _ := fun _ => trivial
  solDepth _ := trivial
  sound f p hp := by
    let f' : Fin ((2 - 1) * n + 1) → Fin n := f
    have hp' : p.1 ≠ p.2 ∧
        f' ⟨p.1.val, by simp only [Nat.reduceSub, Nat.one_mul]; exact p.1.isLt⟩ =
        f' ⟨p.2.val, by simp only [Nat.reduceSub, Nat.one_mul]; exact p.2.isLt⟩ := hp
    refine ⟨?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · have heq' : (⟨p.1.val, by simp only [Nat.reduceSub, Nat.one_mul]; exact p.1.isLt⟩ :
            Fin ((2 - 1) * n + 1)) = ⟨p.2.val, by simp only [Nat.reduceSub, Nat.one_mul]; exact p.2.isLt⟩ :=
          hab
        have hv : p.1.val = p.2.val := congrArg (@Fin.val ((2 - 1) * n + 1)) heq'
        exact False.elim (hp'.1 (Fin.ext hv))
      · have heq' : (⟨p.2.val, by simp only [Nat.reduceSub, Nat.one_mul]; exact p.2.isLt⟩ :
            Fin ((2 - 1) * n + 1)) = ⟨p.1.val, by simp only [Nat.reduceSub, Nat.one_mul]; exact p.1.isLt⟩ :=
          hab
        have hv : p.2.val = p.1.val := congrArg (@Fin.val ((2 - 1) * n + 1)) heq'
        exact False.elim (hp'.1 (Fin.ext hv).symm)
      · rfl
    · intro a b
      fin_cases a <;> fin_cases b
      · rfl
      · exact hp'.2
      · exact hp'.2.symm
      · rfl

/-! ## Section 2: `t-PPP^{dt}`, Monotone Padding, `PolynomiallyClose`, `SAP`, & `PAP` -/

/-- Black-box query complexity class `t-PPP^{dt}` for threshold schedule `t : Nat → Nat`. -/
def InMultiPPP (t : Nat → Nat) (F : Nat → QueryTFNPProblem) : Prop :=
  PolylogReduces F (tPigeonCanonical t)

/-- `2-PPP^{dt} = PPP^{dt}` unconditionally (`twoPigeon_eq_inPPP`). -/
theorem twoPigeon_eq_inPPP (F : Nat → QueryTFNPProblem) :
    InMultiPPP (fun _ => 2) F ↔ InPPP F := by
  constructor
  · intro h
    exact polylogReduces_comp_linear (d₀ := 1) (a := 1) (b := 0) (g := id)
      (by decide) (fun m => by simp) h
      (fun m => ⟨(twoPigeon_to_pigeon m).mono (Nat.le_refl 1) (Nat.zero_le 1)⟩)
  · intro h
    exact polylogReduces_comp_linear (d₀ := 1) (a := 1) (b := 0) (g := id)
      (by decide) (fun m => by simp) h
      (fun m => ⟨(pigeon_to_twoPigeon m).mono (Nat.le_refl 1) (Nat.zero_le 1)⟩)

/-- Unconditional `Lonely ∉ 2-PPP^{dt}` and `SoD ∉ 2-PPP^{dt}` (re-exported via `twoPigeon_eq_inPPP`). -/
theorem lonely_and_sod_not_in_2ppp :
    ¬ InMultiPPP (fun _ => 2) lonelyProblem ∧ ¬ InMultiPPP (fun _ => 2) sodProblem :=
  ⟨fun h => lonely_not_in_ppp ((twoPigeon_eq_inPPP _).mp h),
   fun h => sod_not_in_ppp ((twoPigeon_eq_inPPP _).mp h)⟩

private def padDummyHole {M₁ N₁ N₂ t₁ t₂ : Nat}
    (_ht₁ : 1 ≤ t₁) (ht : t₁ ≤ t₂) (hN : N₁ ≤ N₂)
    (j : Fin (M₁ + (t₂ - t₁) * N₁ + (t₂ - 1) * (N₂ - N₁))) (hq_ge : M₁ ≤ j.val) : Fin N₂ :=
  let b1 := M₁ + (t₂ - t₁) * N₁
  if h1 : j.val < b1 then
    ⟨(j.val - M₁) / (t₂ - t₁), by
      by_cases hdt : 0 < t₂ - t₁
      · have hlt : (j.val - M₁) / (t₂ - t₁) < N₁ := by
          apply Nat.div_lt_of_lt_mul
          dsimp only [b1] at h1
          omega
        exact lt_of_lt_of_le hlt hN
      · exfalso
        have hdt0 : t₂ - t₁ = 0 := by omega
        have hb1_eq : b1 = M₁ := by dsimp only [b1]; rw [hdt0, Nat.zero_mul, Nat.add_zero]
        rw [hb1_eq] at h1
        omega⟩
  else
    ⟨N₁ + (j.val - b1) / (t₂ - 1), by
      have hj := j.isLt
      have hdt2 : 0 < t₂ - 1 := by
        by_cases hz : t₂ = 1
        · subst hz
          have ht1_1 : t₁ = 1 := by omega
          subst ht1_1
          simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hj
          have hb1_eq : b1 = M₁ := by dsimp only [b1]; simp
          rw [hb1_eq] at h1
          omega
        · omega
      have hdiv : (j.val - b1) / (t₂ - 1) < N₂ - N₁ := by
        apply Nat.div_lt_of_lt_mul
        dsimp only [b1] at h1 ⊢
        omega
      omega⟩

/-- Query map for padding `t₁-Pigeon(M₁, N₁)` to `t₂-Pigeon(M₂, N₂)` (`depth ≤ 1`). -/
private def tPigeonPadQuery {M₁ N₁ N₂ t₁ t₂ : Nat}
    (ht₁ : 1 ≤ t₁) (ht : t₁ ≤ t₂) (hN : N₁ ≤ N₂)
    (q : Fin (M₁ + (t₂ - t₁) * N₁ + (t₂ - 1) * (N₂ - N₁))) :
    QueryDT (Fin M₁) (Fin N₁) (Fin N₂) :=
  if hq : q.val < M₁ then
    .branch ⟨q.val, hq⟩ fun a => .leaf ⟨a.val, Nat.lt_of_lt_of_le a.isLt hN⟩
  else
    .leaf (padDummyHole ht₁ ht hN q (Nat.le_of_not_lt hq))

/-- Closed-form padded oracle matching `tPigeonPadQuery`. -/
private def tPigeonPadOracle {M₁ N₁ N₂ t₁ t₂ : Nat}
    (ht₁ : 1 ≤ t₁) (ht : t₁ ≤ t₂) (hN : N₁ ≤ N₂) (f : Fin M₁ → Fin N₁)
    (q : Fin (M₁ + (t₂ - t₁) * N₁ + (t₂ - 1) * (N₂ - N₁))) : Fin N₂ :=
  if hq : q.val < M₁ then
    ⟨(f ⟨q.val, hq⟩).val, Nat.lt_of_lt_of_le (f ⟨q.val, hq⟩).isLt hN⟩
  else
    padDummyHole ht₁ ht hN q (Nat.le_of_not_lt hq)

private theorem filter_compl_length {α : Type} (p : α → Bool) (l : List α) :
    (l.filter (fun x => !p x)).length + (l.filter p).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons, List.length_cons]
    cases p x <;> simp <;> omega

private theorem tPigeonPadQuery_eval {M₁ N₁ N₂ t₁ t₂ : Nat}
    (ht₁ : 1 ≤ t₁) (ht : t₁ ≤ t₂) (hN : N₁ ≤ N₂) (f : Fin M₁ → Fin N₁)
    (q : Fin (M₁ + (t₂ - t₁) * N₁ + (t₂ - 1) * (N₂ - N₁))) :
    (tPigeonPadQuery ht₁ ht hN q).eval f = tPigeonPadOracle ht₁ ht hN f q := by
  dsimp only [tPigeonPadQuery, tPigeonPadOracle]
  split_ifs <;> rfl

private theorem card_preimage_div_block_le {M₁ base len step : Nat} (hstep : 0 < step)
    (_hsub : M₁ ≤ base) (q : Nat) :
    ((List.finRange len).filter
      (fun j => decide (base ≤ j.val ∧ j.val < base + step * (q + 1) ∧
        (j.val - base) / step = q))).length ≤ step := by
  have hnd : ((List.finRange len).filter
      (fun j => decide (base ≤ j.val ∧ j.val < base + step * (q + 1) ∧
        (j.val - base) / step = q))).Nodup :=
    (List.nodup_finRange len).filter _
  have hcard_img :
      (Finset.image (fun r : Fin step => base + step * q + r.val) Finset.univ).card ≤ step := by
    calc _ ≤ (Finset.univ : Finset (Fin step)).card := Finset.card_image_le
      _ = step := Fintype.card_fin step
  have hsub_nat :
      (((List.finRange len).filter
        (fun j => decide (base ≤ j.val ∧ j.val < base + step * (q + 1) ∧
          (j.val - base) / step = q))).map Fin.val).toFinset ⊆
        Finset.image (fun r : Fin step => base + step * q + r.val) Finset.univ := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq] at hx
    rcases hx with ⟨j, ⟨hb, _hlt, hdiv⟩, rfl⟩
    have hdm := Nat.div_add_mod (j.val - base) step
    rw [hdiv] at hdm
    have hmod_lt : (j.val - base) % step < step := Nat.mod_lt _ hstep
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨(j.val - base) % step, hmod_lt⟩, by dsimp only; omega⟩
  have hnd_map :
      (((List.finRange len).filter
        (fun j => decide (base ≤ j.val ∧ j.val < base + step * (q + 1) ∧
          (j.val - base) / step = q))).map Fin.val).Nodup :=
    hnd.map Fin.val_injective
  have hlen_eq :
      ((List.finRange len).filter
        (fun j => decide (base ≤ j.val ∧ j.val < base + step * (q + 1) ∧
          (j.val - base) / step = q))).length =
      (((List.finRange len).filter
        (fun j => decide (base ≤ j.val ∧ j.val < base + step * (q + 1) ∧
          (j.val - base) / step = q))).map Fin.val).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd_map, List.length_map]
  rw [hlen_eq]
  exact le_trans (Finset.card_le_card hsub_nat) hcard_img

/-- **Exact Dummy-Pigeon Padding Monotonicity (`tPigeon_pad_monotone`):**
Whenever `1 ≤ t₁ ≤ t₂`, `N₁ ≤ N₂`, `(t₁ - 1) * N₁ < M₁`, and
`M₂ = M₁ + (t₂ - t₁) * N₁ + (t₂ - 1) * (N₂ - N₁)`, `t₁-Pigeon(M₁, N₁)` reduces to
`t₂-Pigeon(M₂, N₂)` in depth `(1, 0)`. -/
def tPigeon_pad_monotone {M₁ M₂ N₁ N₂ t₁ t₂ : Nat}
    (ht₁ : 1 ≤ t₁) (ht : t₁ ≤ t₂) (hN : N₁ ≤ N₂)
    (hguard₁ : (t₁ - 1) * N₁ < M₁)
    (hM₂ : M₂ = M₁ + (t₂ - t₁) * N₁ + (t₂ - 1) * (N₂ - N₁))
    (hguard₂ : (t₂ - 1) * N₂ < M₂) :
    QueryReduces 1 0 (tPigeonProblem M₁ N₁ t₁ hguard₁) (tPigeonProblem M₂ N₂ t₂ hguard₂) := by
  subst hM₂
  refine
    { queryMap := tPigeonPadQuery ht₁ ht hN
      solMap := fun w =>
        let realIdxs := (List.finRange t₂).filter (fun a => decide ((w a).val < M₁))
        .leaf fun k =>
          if hk : k.val < realIdxs.length then
            let idx := realIdxs[k.val]'hk
            if hlt : (w idx).val < M₁ then ⟨(w idx).val, hlt⟩
            else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hguard₁⟩
          else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hguard₁⟩
      queryDepth := fun q => by
        dsimp only [tPigeonPadQuery]
        split_ifs
        · intro _; trivial
        · trivial
      solDepth := fun _ => trivial
      sound := fun f w hw => ?_ }
  let w' : Fin t₂ → Fin (M₁ + (t₂ - t₁) * N₁ + (t₂ - 1) * (N₂ - N₁)) := w
  have hev : (fun q => (tPigeonPadQuery ht₁ ht hN q).eval f) = tPigeonPadOracle ht₁ ht hN f :=
    funext (tPigeonPadQuery_eval ht₁ ht hN f)
  change tPigeonVerify (fun q => (tPigeonPadQuery ht₁ ht hN q).eval f) w' at hw
  rw [hev] at hw
  dsimp only [tPigeonVerify] at hw
  dsimp only [tPigeonProblem, tPigeonVerify]
  rcases hw with ⟨hinj, heq⟩
  let realIdxs := (List.finRange t₂).filter (fun a => decide ((w' a).val < M₁))
  have hreal_nd : realIdxs.Nodup := (List.nodup_finRange t₂).filter _
  let r0 : Fin t₂ := ⟨0, by omega⟩
  let hole := tPigeonPadOracle ht₁ ht hN f (w' r0)
  let dummyIdxs := (List.finRange t₂).filter (fun a => decide (M₁ ≤ (w' a).val))
  have hpart : realIdxs.length + dummyIdxs.length = t₂ := by
    have hc := filter_compl_length (fun a => decide ((w' a).val < M₁)) (List.finRange t₂)
    have hnot : (List.finRange t₂).filter (fun a => !decide ((w' a).val < M₁)) = dummyIdxs := by
      congr 1; funext a
      by_cases ha : (w' a).val < M₁ <;> simp [ha, show (M₁ ≤ (w' a).val) ↔ ¬ ((w' a).val < M₁) by omega]
    rw [hnot] at hc
    change dummyIdxs.length + realIdxs.length = (List.finRange t₂).length at hc
    rw [List.length_finRange] at hc
    omega
  -- Show `dummyIdxs` embeds injectively into the block matching `hole`, bounding `dummyIdxs.length`.
  have hdummy_le : dummyIdxs.length ≤ t₂ - t₁ := by
    by_cases hhole : hole.val < N₁
    · -- Every element in `dummyIdxs` lies in `[M₁, M₁ + (t₂ - t₁) * N₁)` mapping to `hole`.
      by_cases hdt : t₂ = t₁
      · have hdz : t₂ - t₁ = 0 := by omega
        rw [hdz]
        cases hd : dummyIdxs with
        | nil => rfl
        | cons a rest =>
          exfalso
          have ha_mem : a ∈ dummyIdxs := by rw [hd]; exact List.mem_cons_self
          have ha_ge : M₁ ≤ (w' a).val := of_decide_eq_true (List.mem_filter.mp ha_mem).2
          have ha_nlt : ¬ (w' a).val < M₁ := by omega
          have hor_eq : tPigeonPadOracle ht₁ ht hN f (w' a) = hole := heq a r0
          dsimp only [tPigeonPadOracle] at hor_eq
          simp only [ha_nlt, ↓reduceDIte] at hor_eq
          dsimp only [padDummyHole] at hor_eq
          have hzero : M₁ + (t₂ - t₁) * N₁ = M₁ := by rw [hdz, Nat.zero_mul, Nat.add_zero]
          have hb1_nlt : ¬ (w' a).val < M₁ + (t₂ - t₁) * N₁ :=
            fun h => ha_nlt (Nat.lt_of_lt_of_eq h hzero)
          simp only [hb1_nlt, ↓reduceDIte] at hor_eq
          have hval : N₁ + ((w' a).val - (M₁ + (t₂ - t₁) * N₁)) / (t₂ - 1) = hole.val :=
            congrArg Fin.val hor_eq
          exact absurd (hval ▸ Nat.le_add_right N₁ _) (Nat.not_le_of_lt hhole)
      · have hdt_pos : 0 < t₂ - t₁ := by omega
        let blockList := (List.finRange (M₁ + (t₂ - t₁) * N₁ + (t₂ - 1) * (N₂ - N₁))).filter
          (fun j => decide (M₁ ≤ j.val ∧ j.val < M₁ + (t₂ - t₁) * (hole.val + 1) ∧
            (j.val - M₁) / (t₂ - t₁) = hole.val))
        have hblock_le : blockList.length ≤ t₂ - t₁ :=
          card_preimage_div_block_le (len := M₁ + (t₂ - t₁) * N₁ + (t₂ - 1) * (N₂ - N₁))
            hdt_pos (Nat.le_refl M₁) hole.val
        have hsub : (dummyIdxs.map w').toFinset ⊆ blockList.toFinset := by
          intro j hj
          rw [List.mem_toFinset, List.mem_map] at hj
          obtain ⟨a, ha_mem, rfl⟩ := hj
          have ha_ge : M₁ ≤ (w' a).val := of_decide_eq_true (List.mem_filter.mp ha_mem).2
          have ha_nlt : ¬ (w' a).val < M₁ := by omega
          have hor_eq : tPigeonPadOracle ht₁ ht hN f (w' a) = hole := heq a r0
          dsimp only [tPigeonPadOracle] at hor_eq
          simp only [ha_nlt, ↓reduceDIte] at hor_eq
          dsimp only [padDummyHole] at hor_eq
          split_ifs at hor_eq with hb1
          · have hdiv_eq : ((w' a).val - M₁) / (t₂ - t₁) = hole.val :=
              congrArg Fin.val hor_eq
            have hdm := Nat.div_add_mod ((w' a).val - M₁) (t₂ - t₁)
            rw [hdiv_eq] at hdm
            have hm := Nat.mod_lt ((w' a).val - M₁) hdt_pos
            have hmul_b : (w' a).val < M₁ + (t₂ - t₁) * (hole.val + 1) := by
              have : (t₂ - t₁) * hole.val + (t₂ - t₁) = (t₂ - t₁) * (hole.val + 1) := by ring
              omega
            rw [List.mem_toFinset, List.mem_filter]
            exact ⟨List.mem_finRange _, decide_eq_true ⟨ha_ge, hmul_b, hdiv_eq⟩⟩
          · exfalso
            have hval : N₁ + ((w' a).val - (M₁ + (t₂ - t₁) * N₁)) / (t₂ - 1) = hole.val :=
              congrArg Fin.val hor_eq
            exact absurd (hval ▸ Nat.le_add_right N₁ _) (Nat.not_le_of_lt hhole)
        have hd_nd : (dummyIdxs.map w').Nodup :=
          ((List.nodup_finRange t₂).filter _).map hinj
        have hb_nd : blockList.Nodup := (List.nodup_finRange _).filter _
        have hle1 : dummyIdxs.length = (dummyIdxs.map w').toFinset.card := by
          rw [List.toFinset_card_of_nodup hd_nd, List.length_map]
        have hle2 : blockList.toFinset.card = blockList.length := List.toFinset_card_of_nodup hb_nd
        have hsub_card := Finset.card_le_card hsub
        omega
    · -- `N₁ ≤ hole.val`: NO real pigeons (`< N₁`) or first-block pigeons (`< N₁`) match `hole`,
      -- so EVERY pigeon `w' a` lies in the second dummy block, which has `≤ t₂ - 1` preimages!
      exfalso
      have hall_b2 : ∀ a : Fin t₂, M₁ + (t₂ - t₁) * N₁ ≤ (w' a).val := by
        intro a
        have hor_eq : tPigeonPadOracle ht₁ ht hN f (w' a) = hole := heq a r0
        dsimp only [tPigeonPadOracle] at hor_eq
        split_ifs at hor_eq with ha1
        · exfalso
          have hval : (f ⟨(w' a).val, ha1⟩).val = hole.val := congrArg Fin.val hor_eq
          have hlt := (f ⟨(w' a).val, ha1⟩).isLt
          omega
        · dsimp only [padDummyHole] at hor_eq
          split_ifs at hor_eq with hb1
          · exfalso
            have hval : ((w' a).val - M₁) / (t₂ - t₁) = hole.val := congrArg Fin.val hor_eq
            have hdiv_lt : ((w' a).val - M₁) / (t₂ - t₁) < N₁ := by
              by_cases hdt : 0 < t₂ - t₁
              · apply Nat.div_lt_of_lt_mul
                have hhb1 : (w' a).val < M₁ + (t₂ - t₁) * N₁ := hb1
                omega
              · have hdz : t₂ - t₁ = 0 := by omega
                have hb1' : (w' a).val < M₁ :=
                  Nat.lt_of_lt_of_eq hb1 (by rw [hdz, Nat.zero_mul, Nat.add_zero])
                omega
            omega
          · exact Nat.le_of_not_lt hb1
      have hdt2 : 0 < t₂ - 1 := by
        by_contra hnt2
        have ht2_1 : t₂ = 1 := by omega
        have ha0 := hall_b2 r0
        have hw0 := (w' r0).isLt
        have h0a : (t₂ - t₁) * N₁ = 0 := by rw [show t₂ - t₁ = 0 by omega, Nat.zero_mul]
        have h0b : (t₂ - 1) * (N₂ - N₁) = 0 := by rw [ht2_1, Nat.sub_self, Nat.zero_mul]
        omega
      let b1 := M₁ + (t₂ - t₁) * N₁
      let block2 := (List.finRange (M₁ + (t₂ - t₁) * N₁ + (t₂ - 1) * (N₂ - N₁))).filter
        (fun j => decide (b1 ≤ j.val ∧ j.val < b1 + (t₂ - 1) * (hole.val - N₁ + 1) ∧
          (j.val - b1) / (t₂ - 1) = hole.val - N₁))
      have hsub2 : ((List.finRange t₂).map w').toFinset ⊆ block2.toFinset := by
        intro j hj
        rw [List.mem_toFinset, List.mem_map] at hj
        obtain ⟨a, _, rfl⟩ := hj
        have hba := hall_b2 a
        have hor_eq : tPigeonPadOracle ht₁ ht hN f (w' a) = hole := heq a r0
        have ha_nlt : ¬ (w' a).val < M₁ := by omega
        have hb1_nlt : ¬ (w' a).val < M₁ + (t₂ - t₁) * N₁ := Nat.not_lt_of_ge hba
        dsimp only [tPigeonPadOracle] at hor_eq
        simp only [ha_nlt, ↓reduceDIte] at hor_eq
        dsimp only [padDummyHole] at hor_eq
        simp only [hb1_nlt, ↓reduceDIte] at hor_eq
        have hval : N₁ + ((w' a).val - b1) / (t₂ - 1) = hole.val := congrArg Fin.val hor_eq
        have hdiv : ((w' a).val - b1) / (t₂ - 1) = hole.val - N₁ := by omega
        have hdm := Nat.div_add_mod ((w' a).val - b1) (t₂ - 1)
        rw [hdiv] at hdm
        have hm := Nat.mod_lt ((w' a).val - b1) hdt2
        have hmul_lt : (w' a).val < b1 + (t₂ - 1) * (hole.val - N₁ + 1) := by
          have : (t₂ - 1) * (hole.val - N₁) + (t₂ - 1) = (t₂ - 1) * (hole.val - N₁ + 1) := by ring
          omega
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨List.mem_finRange _, decide_eq_true ⟨hba, hmul_lt, hdiv⟩⟩
      have hnd_all : ((List.finRange t₂).map w').Nodup := (List.nodup_finRange t₂).map hinj
      have hb2_nd : block2.Nodup := (List.nodup_finRange _).filter _
      have hcard2 : block2.length ≤ t₂ - 1 := card_preimage_div_block_le
        (M₁ := M₁) (base := b1) (len := M₁ + (t₂ - t₁) * N₁ + (t₂ - 1) * (N₂ - N₁))
        hdt2 (Nat.le_add_right M₁ ((t₂ - t₁) * N₁)) (hole.val - N₁)
      have hle_t2 : t₂ = ((List.finRange t₂).map w').toFinset.card := by
        rw [List.toFinset_card_of_nodup hnd_all, List.length_map, List.length_finRange]
      have hle_b2 : block2.toFinset.card = block2.length := List.toFinset_card_of_nodup hb2_nd
      have hle_sub := Finset.card_le_card hsub2
      omega
  have hreal_ge : t₁ ≤ realIdxs.length := by omega
  dsimp only [QueryDT.eval]
  let sol : Fin t₁ → Fin M₁ := fun k =>
    if hk : k.val < realIdxs.length then
      let idx := realIdxs[k.val]'hk
      if hlt : (w' idx).val < M₁ then ⟨(w' idx).val, hlt⟩
      else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hguard₁⟩
    else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hguard₁⟩
  change tPigeonVerify f sol
  have hsol_spec : ∀ k : Fin t₁,
      ∃ (hk : k.val < realIdxs.length),
        (sol k).val = (w' (realIdxs[k.val]'hk)).val := by
    intro k
    have hk : k.val < realIdxs.length := Nat.lt_of_lt_of_le k.isLt hreal_ge
    have hidx_mem : realIdxs[k.val]'hk ∈ realIdxs := List.getElem_mem _
    have hlt : (w' (realIdxs[k.val]'hk)).val < M₁ :=
      of_decide_eq_true (List.mem_filter.mp hidx_mem).2
    refine ⟨hk, ?_⟩
    dsimp only [sol]
    simp only [hk, hlt, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨ha, hsa⟩ := hsol_spec a
    obtain ⟨hb, hsb⟩ := hsol_spec b
    have hval : (w' (realIdxs[a.val]'ha)).val = (w' (realIdxs[b.val]'hb)).val := by
      rw [← hsa, ← hsb, hab]
    have hidx_eq : realIdxs[a.val]'ha = realIdxs[b.val]'hb := hinj (Fin.ext hval)
    exact Fin.ext ((List.Nodup.getElem_inj_iff hreal_nd).mp hidx_eq)
  · intro a b
    obtain ⟨ha, hsa⟩ := hsol_spec a
    obtain ⟨hb, hsb⟩ := hsol_spec b
    have ha_mem : realIdxs[a.val]'ha ∈ realIdxs := List.getElem_mem _
    have hb_mem : realIdxs[b.val]'hb ∈ realIdxs := List.getElem_mem _
    have ha_lt : (w' (realIdxs[a.val]'ha)).val < M₁ :=
      of_decide_eq_true (List.mem_filter.mp ha_mem).2
    have hb_lt : (w' (realIdxs[b.val]'hb)).val < M₁ :=
      of_decide_eq_true (List.mem_filter.mp hb_mem).2
    have heq_ab :
        tPigeonPadOracle ht₁ ht hN f (w' (realIdxs[a.val]'ha)) =
        tPigeonPadOracle ht₁ ht hN f (w' (realIdxs[b.val]'hb)) := heq _ _
    dsimp only [tPigeonPadOracle] at heq_ab
    simp only [ha_lt, hb_lt, ↓reduceDIte] at heq_ab
    have hval := congrArg Fin.val heq_ab
    dsimp only at hval
    have hsa' : sol a = ⟨(w' (realIdxs[a.val]'ha)).val, ha_lt⟩ := Fin.ext hsa
    have hsb' : sol b = ⟨(w' (realIdxs[b.val]'hb)).val, hb_lt⟩ := Fin.ext hsb
    rw [hsa', hsb']
    exact Fin.ext hval

/-- Specialization of `tPigeon_pad_monotone` between canonical families `tPigeonCanonical t₁ m₁`
and `tPigeonCanonical t₂ m₂` whenever `1 ≤ t₁ m₁ ≤ t₂ m₂` and `m₁ ≤ m₂`. -/
def tPigeonCanonical_pad {t₁ t₂ : Nat → Nat} {m₁ m₂ : Nat}
    (ht₁ : 1 ≤ t₁ m₁) (ht : t₁ m₁ ≤ t₂ m₂) (hm : m₁ ≤ m₂) :
    QueryReduces 1 0 (tPigeonCanonical t₁ m₁) (tPigeonCanonical t₂ m₂) := by
  dsimp only [tPigeonCanonical]
  have hM₂ : (t₂ m₂ - 1) * m₂ + 1 =
      ((t₁ m₁ - 1) * m₁ + 1) + (t₂ m₂ - t₁ m₁) * m₁ + (t₂ m₂ - 1) * (m₂ - m₁) := by
    zify [ht₁, ht, hm, show 1 ≤ t₂ m₂ by omega]
    ring
  exact tPigeon_pad_monotone ht₁ ht hm (Nat.lt_succ_self _) hM₂ (Nat.lt_succ_self _)

/-- Pointwise monotonicity `a ≤ b` (with `1 ≤ a m`) gives `InMultiPPP a ⊆ InMultiPPP b`. -/
theorem inMultiPPP_mono {a b : Nat → Nat} (ha : ∀ m, 1 ≤ a m) (hab : ∀ m, a m ≤ b m)
    {F : Nat → QueryTFNPProblem} (hF : InMultiPPP a F) : InMultiPPP b F := by
  exact polylogReduces_comp_linear (d₀ := 1) (a := 1) (b := 0) (g := id)
    (by decide) (fun m => by simp) hF
    (fun m => ⟨(tPigeonCanonical_pad (ha m) (hab m) (Nat.le_refl m)).mono
      (Nat.le_refl 1) (Nat.zero_le 1)⟩)

/-- Inclusion chain `t-PPP^{dt} ⊆ (t + 1)-PPP^{dt}` for all `t ≥ 1`. -/
theorem tPigeon_subset_succ {t : Nat} (ht : 1 ≤ t) (F : Nat → QueryTFNPProblem) :
    InMultiPPP (fun _ => t) F → InMultiPPP (fun _ => t + 1) F :=
  inMultiPPP_mono (fun _ => ht) (fun _ => Nat.le_succ t)

/-- Jain–Li–Robere–Xun (*FOCS* '24, Def. 1.9) polynomial closeness for threshold schedules:
`a` and `b` are polynomially close if there exist polynomials bounding `a(m) ≤ b(C₁ (m + 2)^{D₁})`
and `b(m) ≤ a(C₂ (m + 2)^{D₂})`. -/
def PolynomiallyClose (a b : Nat → Nat) : Prop :=
  (∃ C₁ D₁ : Nat, ∀ m : Nat, a m ≤ b (C₁ * (m + 2) ^ D₁)) ∧
  (∃ C₂ D₂ : Nat, ∀ m : Nat, b m ≤ a (C₂ * (m + 2) ^ D₂))

private theorem inMultiPPP_of_poly_dom {a b : Nat → Nat}
    (ha : ∀ m, 1 ≤ a m) (hb_mono : Monotone b)
    (C D : Nat) (hdom : ∀ m : Nat, a m ≤ b (C * (m + 2) ^ D))
    {F : Nat → QueryTFNPProblem} (hF : InMultiPPP a F) : InMultiPPP b F := by
  rcases hF with ⟨c, k, hck⟩
  let c' := max c 1 + C + D * (max c 1 + 2) + 1
  refine ⟨c', k, fun n => ?_⟩
  dsimp only
  let L := Nat.log 2 (n + 2) + 1
  have hL : 1 ≤ L := Nat.le_add_left 1 _
  have hLk : 1 ≤ L ^ k := Nat.one_le_pow k L hL
  rcases hck n with ⟨m, hm_pow, ⟨r⟩⟩
  let bOld := c * L ^ k
  let bNew := c' * L ^ k
  let m' := max m (C * (m + 2) ^ D)
  have hm'_ge_m : m ≤ m' := le_max_left _ _
  have hm'_ge_p : C * (m + 2) ^ D ≤ m' := le_max_right _ _
  have ha_le_bm' : a m ≤ b m' := le_trans (hdom m) (hb_mono hm'_ge_p)
  have hr_comp : QueryReduces bOld bOld (F n) (tPigeonCanonical b m') := by
    have hpad := tPigeonCanonical_pad (t₁ := a) (t₂ := b) (ha m) ha_le_bm' hm'_ge_m
    have htr := r.transExact hpad
    simpa only [Nat.mul_one, Nat.mul_zero, Nat.zero_add] using htr
  have hb_le : bOld ≤ bNew := by
    have hc_le : c ≤ c' := by dsimp [c']; omega
    exact Nat.mul_le_mul_right _ hc_le
  have hm_le_bOld : m ≤ 2 ^ bOld := hm_pow
  have hm2_le : m + 2 ≤ 2 ^ (bOld + 2) := by
    have h2 : 2 ^ bOld + 2 ≤ 2 ^ (bOld + 2) := by
      have h1 : 1 ≤ 2 ^ bOld := Nat.one_le_two_pow
      have heq : 2 ^ (bOld + 2) = 4 * 2 ^ bOld := by rw [Nat.pow_add]; ring
      omega
    omega
  have hm'_pow : m' ≤ 2 ^ bNew := by
    have hC_pow : C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
    have hCD : C * (m + 2) ^ D ≤ 2 ^ (C + D * (bOld + 2)) := by
      calc C * (m + 2) ^ D
          ≤ 2 ^ C * (2 ^ (bOld + 2)) ^ D := Nat.mul_le_mul hC_pow (Nat.pow_le_pow_left hm2_le D)
        _ = 2 ^ C * 2 ^ (D * (bOld + 2)) := by rw [← Nat.pow_mul, Nat.mul_comm D (bOld + 2)]
        _ = 2 ^ (C + D * (bOld + 2)) := (Nat.pow_add 2 _ _).symm
    have hexp_le : C + D * (bOld + 2) ≤ bNew := by
      have h1 : bOld ≤ max c 1 * L ^ k := Nat.mul_le_mul_right _ (le_max_left c 1)
      have h2 : 2 ≤ 2 * L ^ k := by omega
      have h3 : D * (bOld + 2) ≤ D * (max c 1 + 2) * L ^ k := by
        calc D * (bOld + 2)
            ≤ D * (max c 1 * L ^ k + 2 * L ^ k) := Nat.mul_le_mul_left D (by omega)
          _ = D * (max c 1 + 2) * L ^ k := by ring
      have hC_le : C ≤ C * L ^ k := Nat.le_mul_of_pos_right C hLk
      have hb_exp : C + D * (bOld + 2) ≤ (C + D * (max c 1 + 2)) * L ^ k := by
        rw [Nat.add_mul]; omega
      exact le_trans hb_exp (Nat.mul_le_mul_right _ (by dsimp [c']; omega))
    have hm_new : m ≤ 2 ^ bNew := le_trans hm_pow (Nat.pow_le_pow_right (by decide) hb_le)
    have hCD_new : C * (m + 2) ^ D ≤ 2 ^ bNew :=
      le_trans hCD (Nat.pow_le_pow_right (by decide) hexp_le)
    exact max_le hm_new hCD_new
  exact ⟨m', hm'_pow, ⟨hr_comp.mono hb_le hb_le⟩⟩

/-- **Unconditional Polynomial-Closeness Equivalence (`polyClose_inMultiPPP_iff`):**
For any monotone threshold schedules `a, b : Nat → Nat` (`≥ 1`), `PolynomiallyClose a b`
implies `a-PPP^{dt} = b-PPP^{dt}`. -/
theorem polyClose_inMultiPPP_iff {a b : Nat → Nat}
    (ha : ∀ m, 1 ≤ a m) (hb : ∀ m, 1 ≤ b m)
    (ha_mono : Monotone a) (hb_mono : Monotone b)
    (hclose : PolynomiallyClose a b) :
    ∀ F : Nat → QueryTFNPProblem, InMultiPPP a F ↔ InMultiPPP b F := by
  rcases hclose with ⟨⟨C₁, D₁, h₁⟩, ⟨C₂, D₂, h₂⟩⟩
  intro F
  exact ⟨inMultiPPP_of_poly_dom ha hb_mono C₁ D₁ h₁,
         inMultiPPP_of_poly_dom hb ha_mono C₂ D₂ h₂⟩

/-- Subpolynomial growth (`t(m) = m^{o(1)}`): every fixed power `(t m)^c` is eventually `≤ m`. -/
def Subpolynomial (t : Nat → Nat) : Prop :=
  ∀ c : Nat, 1 ≤ c → ∃ N₀ : Nat, ∀ m : Nat, N₀ ≤ m → t m ^ c ≤ m

/-- `SAP` (Subpolynomial Averaging Principle, JLRX '24 Def. 1.7): problems reducing to `t-PPP^{dt}`
for some monotone subpolynomial schedule `t ≥ 2`. -/
def InSAP (F : Nat → QueryTFNPProblem) : Prop :=
  ∃ t : Nat → Nat, Monotone t ∧ (∀ m, 2 ≤ t m) ∧ Subpolynomial t ∧ InMultiPPP t F

/-- `PAP` (Polynomial Averaging Principle, JLRX '24 Def. 1.7 / Thm. 1.10): `n-PPP^{dt}`. -/
def InPAP (F : Nat → QueryTFNPProblem) : Prop :=
  InMultiPPP (fun m => m + 2) F

/-- Every polynomial schedule `C * (m + 2)^D` (`C ≥ 1, D ≥ 1`) yields `PAP` unconditionally. -/
theorem pap_eq_poly_pigeon {C D : Nat} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (F : Nat → QueryTFNPProblem) :
    InMultiPPP (fun m => C * (m + 2) ^ D) F ↔ InPAP F := by
  apply polyClose_inMultiPPP_iff
  · intro m
    have hpow : 1 ≤ (m + 2) ^ D := Nat.one_le_pow D (m + 2) (by omega)
    exact Nat.le_trans (by omega) (Nat.mul_le_mul hC hpow)
  · intro m; omega
  · intro m₁ m₂ hm
    exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) D)
  · intro m₁ m₂ hm; dsimp only; omega
  · refine ⟨⟨C, D, fun m => by dsimp only; exact Nat.le_add_right _ 2⟩,
      ⟨1, 1, fun m => ?_⟩⟩
    dsimp only
    simp only [one_mul, pow_one]
    have hpow : m + 4 ≤ (m + 4) ^ D := Nat.le_self_pow (by omega) (m + 4)
    have hmul : (m + 4) ^ D ≤ C * (m + 4) ^ D := Nat.le_mul_of_pos_left _ hC
    have hadd : m + 2 ≤ m + 4 := by omega
    have hcon : (m + 2 + 2) = m + 4 := by ring
    rw [hcon]
    exact le_trans hadd (le_trans hpow hmul)

/-- Constant `t = 2` is subpolynomial, so `PPP^{dt} ⊆ SAP`. -/
theorem inPPP_subset_inSAP {F : Nat → QueryTFNPProblem} (h : InPPP F) : InSAP F := by
  refine ⟨fun _ => 2, fun _ _ _ => Nat.le_refl 2, fun _ => Nat.le_refl 2, ?_, ?_⟩
  · intro c _
    exact ⟨2 ^ c, fun m hm => hm⟩
  · exact (twoPigeon_eq_inPPP F).mpr h

/-- `fun m => Nat.log 2 (m + 2) + 2` is subpolynomial, illustrating `polylog-PPP^{dt} ⊆ SAP`. -/
theorem log_subpolynomial : Subpolynomial (fun m => Nat.log 2 (m + 2) + 2) := by
  intro c _hc
  obtain ⟨T, hT⟩ := exists_tail_polylog_lt_two_pow 4 c
  refine ⟨max (2 ^ (T + 2)) 16, fun m hm => ?_⟩
  let L := Nat.log 2 (m + 2) + 1
  have hm_pow : 2 ^ (T + 2) ≤ m := le_trans (le_max_left _ _) hm
  have hm16 : 16 ≤ m := le_trans (le_max_right _ _) hm
  have hLT : T ≤ L := by
    have hlog : T + 2 ≤ Nat.log 2 (m + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
    dsimp [L]; omega
  have hlt := hT L hLT
  have hL_pow_lt : 2 ^ L ≤ 2 * (m + 2) := by
    dsimp [L]
    rw [Nat.pow_succ]
    have h1 := Nat.pow_log_le_self 2 (show m + 2 ≠ 0 by omega)
    omega
  have hpow_le : (Nat.log 2 (m + 2) + 2) ^ c ≤ (L + 2) ^ c :=
    Nat.pow_le_pow_left (by dsimp [L]; omega) c
  have h4pow : 4 * (Nat.log 2 (m + 2) + 2) ^ c ≤ 4 * (L + 2) ^ c :=
    Nat.mul_le_mul_left 4 hpow_le
  have h4m : 2 * (m + 2) ≤ 4 * m := by omega
  have h4lt : 4 * (L + 2) ^ c < 4 * m := lt_of_lt_of_le (lt_of_lt_of_le hlt hL_pow_lt) h4m
  dsimp only
  omega

/-- Every subpolynomial class `SAP` lies inside `PAP` unconditionally (`SAP ⊆ PAP`). -/
theorem inSAP_subset_inPAP {F : Nat → QueryTFNPProblem} (h : InSAP F) : InPAP F := by
  rcases h with ⟨t, ht_mono, ht2, hsub, hF⟩
  obtain ⟨N₀, hN₀⟩ := hsub 1 (by decide)
  let C := max (t N₀) 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hdom : ∀ m, t m ≤ C * (m + 2) ^ 1 := by
    intro m
    rw [pow_one]
    by_cases hm : m < N₀
    · calc t m ≤ t N₀ := ht_mono (Nat.le_of_lt hm)
        _ ≤ C := le_max_left _ _
        _ ≤ C * (m + 2) := Nat.le_mul_of_pos_right C (by omega)
    · have htm := hN₀ m (Nat.le_of_not_lt hm)
      rw [pow_one] at htm
      calc t m ≤ m := htm
        _ ≤ m + 2 := by omega
        _ ≤ C * (m + 2) := Nat.le_mul_of_pos_left (m + 2) hC1
  have hpoly : InMultiPPP (fun m => C * (m + 2) ^ 1) F :=
    inMultiPPP_mono (fun m => le_trans (by decide : 1 ≤ 2) (ht2 m)) hdom hF
  exact (pap_eq_poly_pigeon hC1 (by decide) F).mp hpoly

/-! ## Section 3: Explicit `t-Pigeon ≤_{bb} Ramsey`, Bounded Obstructions, & Local Distributions -/

/-- Black-box `(s, t)`-Ramsey search problem on `N` vertices above `ramseyNumber s t`. -/
def queryRamseyProblem (s t N : Nat) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hN : ramseyNumber s t ≤ N) : QueryTFNPProblem where
  Q := Fin (ramseyNumVars N)
  Ans := Bool
  Sol := QueryRamseyWitness N
  Verify σ w := checkQueryRamseyWitness s t σ w = true
  total := queryRamsey_total hs ht hN

/-- Canonical diagonal Ramsey search family at size `N = 4 ^ (n + 4)` (`k = n + 4 ≥ 4`). -/
def diagQueryRamseyFamily (n : Nat) : QueryTFNPProblem :=
  let k := n + 4
  have hk : 4 ≤ k := by omega
  have hN : ramseyNumber k k ≤ 4 ^ k :=
    Nat.le_trans (diagRamseyNumber_bounds hk).2.1
      (Nat.le_trans (diagRamseyNumber_bounds hk).2.2.1
        (Nat.le_trans (diagRamseyNumber_bounds hk).2.2.2.1 (Nat.le_refl _)))
  queryRamseyProblem k k (4 ^ k) (by omega) (by omega) hN

private theorem choose_succ_mul : ∀ n r : Nat,
    (r + 1) * Nat.choose (n + 1) (r + 1) = (n + 1) * Nat.choose n r
  | 0, 0 => by decide
  | 0, k + 1 => by
    rw [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1),
        Nat.choose_eq_zero_of_lt (by omega : 0 < k + 1)]
    simp
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
    have ih1 := choose_succ_mul n k
    have ih2 := choose_succ_mul n (k + 1)
    rw [Nat.choose_succ_succ (n + 1) (k + 1)]
    calc (k + 1 + 1) * ((n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1))
        = (k + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) +
            (k + 1 + 1) * (n + 1).choose (k + 1 + 1) := by ring
      _ = (n + 1) * n.choose k + (n + 1).choose (k + 1) + (n + 1) * n.choose (k + 1) := by
            rw [ih1, ih2]
      _ = (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by ring
      _ = (n + 1 + 1) * (n + 1).choose (k + 1) := by
            rw [← Nat.choose_succ_succ n k]; ring

private theorem choose_le_pow_right : ∀ n r : Nat, Nat.choose n r ≤ n ^ r
  | _, 0 => by simp
  | 0, r + 1 => by simp
  | n + 1, r + 1 => by
    have hmul : Nat.choose (n + 1) (r + 1) ≤ (n + 1) * Nat.choose n r := by
      have heq := choose_succ_mul n r
      have h1 : 1 ≤ r + 1 := Nat.succ_pos r
      calc Nat.choose (n + 1) (r + 1) ≤ (r + 1) * Nat.choose (n + 1) (r + 1) :=
            Nat.le_mul_of_pos_left _ h1
        _ = (n + 1) * Nat.choose n r := heq
    calc Nat.choose (n + 1) (r + 1)
        ≤ (n + 1) * Nat.choose n r := hmul
      _ ≤ (n + 1) * n ^ r := Nat.mul_le_mul_left _ (choose_le_pow_right n r)
      _ ≤ (n + 1) * (n + 1) ^ r :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) r)
      _ = (n + 1) ^ (r + 1) := by rw [pow_succ']

private theorem choose_succ_self_nat : ∀ k : Nat, Nat.choose (k + 1) k = k + 1
  | 0 => by decide
  | k + 1 => by
    rw [Nat.choose_succ_succ, Nat.choose_self, choose_succ_self_nat k]

/-- Arithmetic Erdős–Szekeres bound: whenever `2 ≤ t`, `1 ≤ N`, `(t - 1) * N < M`, and
`N ^ (4 * t) / 4 ^ t ≤ M`, we have `Nat.choose (t + (N + 1) - 2) (t - 1) ≤ M`. -/
theorem erdos_szekeres_le_of_div_four_pow {M N t : Nat} (ht : 2 ≤ t) (hN : 1 ≤ N)
    (hguard : (t - 1) * N < M) (hpow : N ^ (4 * t) / 4 ^ t ≤ M) :
    Nat.choose (t + (N + 1) - 2) (t - 1) ≤ M := by
  by_cases hN1 : N = 1
  · subst hN1
    have hch : Nat.choose (t + (1 + 1) - 2) (t - 1) = t := by
      rw [show t + (1 + 1) - 2 = (t - 1) + 1 by omega]
      rw [choose_succ_self_nat (t - 1)]
      omega
    rw [hch]
    omega
  · have hN2 : 2 ≤ N := by omega
    have h4pos : 0 < 4 ^ t := Nat.pow_pos (by decide)
    have hmul_le : Nat.choose (t + N - 1) (t - 1) * 4 ^ t ≤ N ^ (4 * t) := by
      by_cases hNt : N ≤ t
      · have hch : Nat.choose (t + N - 1) (t - 1) ≤ 4 ^ t := by
          have h1 := choose_le_two_pow (t + N - 1) (t - 1)
          have h2 : t + N - 1 ≤ 2 * t := by omega
          have h3 : 2 ^ (2 * t) = 4 ^ t := by
            rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
          exact le_trans h1 (le_trans (Nat.pow_le_pow_right (by decide) h2) (le_of_eq h3))
        calc Nat.choose (t + N - 1) (t - 1) * 4 ^ t
            ≤ 4 ^ t * 4 ^ t := Nat.mul_le_mul_right _ hch
          _ = 16 ^ t := by rw [← Nat.mul_pow]
          _ = 2 ^ (4 * t) := by rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_mul]
          _ ≤ N ^ (4 * t) := Nat.pow_le_pow_left hN2 (4 * t)
      · have htN : t < N := by omega
        have hN3 : 3 ≤ N := by omega
        have hch : Nat.choose (t + N - 1) (t - 1) ≤ (2 * N) ^ t := by
          have h1 := choose_le_pow_right (t + N - 1) (t - 1)
          have h2 : t + N - 1 ≤ 2 * N := by omega
          have h3 : (2 * N) ^ (t - 1) ≤ (2 * N) ^ t :=
            Nat.pow_le_pow_right (by omega) (by omega)
          exact le_trans h1 (le_trans (Nat.pow_le_pow_left h2 (t - 1)) h3)
        have h8N : 8 * N ≤ N ^ 4 := by
          have h27 : 8 ≤ N ^ 3 := le_trans (by decide : 8 ≤ 3 ^ 3) (Nat.pow_le_pow_left hN3 3)
          calc 8 * N ≤ N ^ 3 * N := Nat.mul_le_mul_right N h27
            _ = N ^ 4 := by ring
        calc Nat.choose (t + N - 1) (t - 1) * 4 ^ t
            ≤ (2 * N) ^ t * 4 ^ t := Nat.mul_le_mul_right _ hch
          _ = (8 * N) ^ t := by rw [← Nat.mul_pow]; ring_nf
          _ ≤ (N ^ 4) ^ t := Nat.pow_le_pow_left h8N t
          _ = N ^ (4 * t) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hdiv_le : Nat.choose (t + N - 1) (t - 1) ≤ N ^ (4 * t) / 4 ^ t :=
      (Nat.le_div_iff_mul_le h4pos).mpr hmul_le
    have hidx : t + (N + 1) - 2 = t + N - 1 := by omega
    rw [hidx]
    exact le_trans hdiv_le hpow

/-- **`t-Pigeon ≤_{bb} Ramsey` (JLRX '24):**
Whenever `2 ≤ t`, `1 ≤ N`, `(t - 1) * N < M`, and `N ^ (4 * t) / 4 ^ t ≤ M`, `t-Pigeon(M, N)`
reduces in depth `(2, 0)` to `queryRamseyProblem t (N + 1) M`. Every red `t`-clique yields a
`t`-collision and a blue `(N + 1)`-independent set is impossible by pigeonhole. -/
def tPigeon_reduces_to_ramsey {M N t : Nat} (ht : 2 ≤ t) (hN : 1 ≤ N)
    (hguard : (t - 1) * N < M) (hpow : N ^ (4 * t) / 4 ^ t ≤ M) :
    QueryReduces 2 0
      (tPigeonProblem M N t hguard)
      (queryRamseyProblem t (N + 1) M ht (by omega) (by
        have hR := (ramseyNumber_spec ht (by omega : 2 ≤ N + 1)).2.1
        exact le_trans hR (erdos_szekeres_le_of_div_four_pow ht hN hguard hpow))) := by
  have hM_pos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hguard
  refine
    { queryMap := fun e =>
        let uv := (decodeEdgeVar e).1
        .branch uv.1 fun a₁ => .branch uv.2 fun a₂ => .leaf (decide (a₁.val = a₂.val))
      solMap := fun w => .leaf fun k =>
        if hk : k.val < w.verts.length then w.verts[k.val]'hk else ⟨0, hM_pos⟩
      queryDepth := fun e => by
        dsimp only
        intro _ _; trivial
      solDepth := fun _ => trivial
      sound := fun f w hw => ?_ }
  dsimp only [queryRamseyProblem] at hw
  dsimp only [tPigeonProblem] at f
  let σ : Assignment (ramseyNumVars M) := fun e =>
    let uv := (decodeEdgeVar e).1
    decide ((f uv.1).val = (f uv.2).val)
  change checkQueryRamseyWitness t (N + 1) σ w = true at hw
  obtain ⟨hlen, _hpw, hnd, hhom⟩ := (checkQueryRamseyWitness_eq_true_iff σ w).mp hw
  have hedge : ∀ u v : Fin M, u ≠ v → graphEdge σ u v = decide ((f u).val = (f v).val) := by
    intro u v hne
    rcases Nat.lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt | hgt
    · rw [graphEdge_of_lt σ hlt]
      simp [σ, decodeEdgeVar_edgeVar u v hlt]
    · rw [graphEdge_symm, graphEdge_of_lt σ hgt]
      simp [σ, decodeEdgeVar_edgeVar v u hgt, eq_comm]
  have hcol : w.color = true := by
    cases hc : w.color with
    | true => rfl
    | false =>
      exfalso
      rw [hc] at hlen hhom
      simp only [Bool.false_eq_true, ↓reduceIte] at hlen
      have hinj_on : ∀ u ∈ w.verts, ∀ v ∈ w.verts, u ≠ v → f u ≠ f v := by
        intro u hu v hv hne hfeq
        have he := hhom u hu v hv hne
        rw [hedge u v hne, decide_eq_true (congrArg Fin.val hfeq)] at he
        cases he
      have hsub : (w.verts.map f).toFinset ⊆ Finset.univ := Finset.subset_univ _
      let w' : QueryRamseyWitness M := w
      have hnd_w : w'.verts.Nodup := hnd
      have hnd_map : (w'.verts.map f).Nodup := by
        suffices hgen : ∀ l : List (Fin M), l.Nodup →
            (∀ u ∈ l, ∀ v ∈ l, u ≠ v → f u ≠ f v) → (l.map f).Nodup from
          hgen w'.verts hnd_w hinj_on
        intro l hl_nd hl_inj
        induction l with
        | nil => exact List.nodup_nil
        | cons x xs ih =>
          rw [List.nodup_cons] at hl_nd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hl_nd.2 (fun u hu v hv =>
            hl_inj u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))⟩
          intro hm
          obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
          exact hl_inj x List.mem_cons_self y (List.mem_cons_of_mem _ hy)
            (fun he => hl_nd.1 (he ▸ hy)) hfy.symm
      have hcard1 : (w'.verts.map f).toFinset.card = N + 1 := by
        rw [List.toFinset_card_of_nodup hnd_map, List.length_map, hlen]
      have hcard2 : (w'.verts.map f).toFinset.card ≤ N := by
        calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
          _ = N := Fintype.card_fin N
      omega
  rw [hcol] at hlen hhom
  simp only [↓reduceIte] at hlen
  dsimp only [tPigeonProblem, tPigeonVerify, QueryDT.eval]
  refine ⟨?_, ?_⟩
  · intro a b hab
    have ha : a.val < w.verts.length := Nat.lt_of_lt_of_le a.isLt (by omega)
    have hb : b.val < w.verts.length := Nat.lt_of_lt_of_le b.isLt (by omega)
    simp only [ha, hb, ↓reduceDIte] at hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
  · intro a b
    have ha : a.val < w.verts.length := Nat.lt_of_lt_of_le a.isLt (by omega)
    have hb : b.val < w.verts.length := Nat.lt_of_lt_of_le b.isLt (by omega)
    simp only [ha, hb, ↓reduceDIte]
    by_cases heq_idx : a = b
    · subst heq_idx; rfl
    · have hne : w.verts[a.val] ≠ w.verts[b.val] :=
        fun h => heq_idx (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h))
      have he := hhom _ (List.getElem_mem ha) _ (List.getElem_mem hb) hne
      rw [hedge _ _ hne] at he
      exact Fin.ext (of_decide_eq_true he)

/-! ### Unconditional Bounded Adversary Separations -/

private def assocFindVal {α β : Type} [DecidableEq α] (dflt : β)
    (xs : List (α × β)) (k : α) : β :=
  match xs.find? (fun p => decide (p.1 = k)) with
  | some p => p.2
  | none => dflt

private theorem assocFindVal_eq_of_mem {α β : Type} [DecidableEq α] {dflt : β} :
    ∀ {xs : List (α × β)}, (xs.map Prod.fst).Nodup →
      ∀ {k : α} {v : β}, (k, v) ∈ xs → assocFindVal dflt xs k = v
  | [], _, _, _, hm => nomatch hm
  | q :: qs, hnd, k, v, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    dsimp only [assocFindVal, List.find?]
    by_cases hqk : q.1 = k
    · simp only [hqk, decide_true]
      rcases List.mem_cons.mp hm with rfl | hm'
      · rfl
      · exact False.elim (hnd.1 (List.mem_map.mpr ⟨(k, v), hm', hqk.symm⟩))
    · simp only [hqk, decide_false]
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact False.elim (hqk rfl)
      · exact assocFindVal_eq_of_mem hnd.2 hm'

private def validRamseyEmb {N M : Nat} (emb : List (Fin N × Fin M)) : Prop :=
  (emb.map Prod.fst).Nodup ∧ (emb.map Prod.snd).Nodup

private theorem validRamseyEmb_nil {N M : Nat} : validRamseyEmb ([] : List (Fin N × Fin M)) :=
  ⟨List.nodup_nil, List.nodup_nil⟩

private def lookupRamseyEmb {N M : Nat} (hM : 0 < M)
    (emb : List (Fin N × Fin M)) (u : Fin N) : Fin M :=
  assocFindVal ⟨0, hM⟩ emb u

private theorem lookupRamseyEmb_eq_of_mem {N M : Nat} (hM : 0 < M)
    {emb : List (Fin N × Fin M)} (hv : validRamseyEmb emb)
    {u : Fin N} {a : Fin M} (hmem : (u, a) ∈ emb) :
    lookupRamseyEmb hM emb u = a :=
  assocFindVal_eq_of_mem hv.1 hmem

private theorem lookupRamseyEmb_inj_on_mem {N M : Nat} (hM : 0 < M)
    {emb : List (Fin N × Fin M)} (hv : validRamseyEmb emb)
    {u₁ u₂ : Fin N} {a₁ a₂ : Fin M}
    (hm₁ : (u₁, a₁) ∈ emb) (hm₂ : (u₂, a₂) ∈ emb)
    (heq : lookupRamseyEmb hM emb u₁ = lookupRamseyEmb hM emb u₂) : u₁ = u₂ := by
  rw [lookupRamseyEmb_eq_of_mem hM hv hm₁, lookupRamseyEmb_eq_of_mem hM hv hm₂] at heq
  subst heq
  induction emb with
  | nil => cases hm₁
  | cons q qs ih =>
    obtain ⟨hnd1, hnd2⟩ := hv
    rw [List.map_cons, List.nodup_cons] at hnd1 hnd2
    rcases List.mem_cons.mp hm₁ with rfl | hm₁'
    · rcases List.mem_cons.mp hm₂ with hm₂' | hm₂'
      · exact (Prod.mk.inj hm₂').1.symm
      · exact False.elim (hnd2.1 (List.mem_map.mpr ⟨(u₂, a₁), hm₂', rfl⟩))
    · rcases List.mem_cons.mp hm₂ with hm₂' | hm₂'
      · subst hm₂'
        exact False.elim (hnd2.1 (List.mem_map.mpr ⟨(u₁, a₁), hm₁', rfl⟩))
      · exact ih ⟨hnd1.2, hnd2.2⟩ hm₁' hm₂'

private def extendRamseyEmbOne {N M : Nat} (emb : List (Fin N × Fin M))
    (u : Fin N) : List (Fin N × Fin M) :=
  if decide (u ∈ emb.map Prod.fst) then emb
  else
    match (List.finRange M).filter (fun a => !decide (a ∈ emb.map Prod.snd)) with
    | a :: _ => (u, a) :: emb
    | [] => emb

private theorem extendRamseyEmbOne_spec {N M : Nat} {emb : List (Fin N × Fin M)}
    (hv : validRamseyEmb emb) (hlen : emb.length < M) (u : Fin N) :
    let emb' := extendRamseyEmbOne emb u
    validRamseyEmb emb' ∧ (∀ p ∈ emb, p ∈ emb') ∧
    emb'.length ≤ emb.length + 1 ∧ (∃ a : Fin M, (u, a) ∈ emb') := by
  dsimp only [extendRamseyEmbOne]
  by_cases hu : u ∈ emb.map Prod.fst
  · simp only [decide_eq_true hu, ↓reduceIte]
    obtain ⟨⟨u', a⟩, hp, hfst⟩ := List.mem_map.mp hu
    dsimp only at hfst
    subst hfst
    exact ⟨hv, fun _ h => h, Nat.le_succ _, a, hp⟩
  · simp only [decide_eq_false hu, Bool.false_eq_true, ↓reduceIte]
    cases hfree : (List.finRange M).filter (fun a => !decide (a ∈ emb.map Prod.snd)) with
    | nil =>
      exfalso
      have hall : ∀ a ∈ List.finRange M, a ∈ emb.map Prod.snd := by
        intro a ha
        have hf := List.filter_eq_nil_iff.mp hfree a ha
        by_cases hm : a ∈ emb.map Prod.snd
        · exact hm
        · simp [hm] at hf
      have hsub : (List.finRange M).toFinset ⊆ (emb.map Prod.snd).toFinset :=
        fun a ha => List.mem_toFinset.mpr (hall a (List.mem_toFinset.mp ha))
      have hc1 : (List.finRange M).toFinset.card = M := by
        rw [List.toFinset_card_of_nodup (List.nodup_finRange M), List.length_finRange]
      have hc2 : (emb.map Prod.snd).toFinset.card ≤ emb.length :=
        le_trans (List.toFinset_card_le _) (by simp)
      have hle := Finset.card_le_card hsub
      omega
    | cons a rest =>
      have ha_mem : a ∈ (List.finRange M).filter (fun b => !decide (b ∈ emb.map Prod.snd)) := by
        rw [hfree]; exact List.mem_cons_self
      have ha_not : a ∉ emb.map Prod.snd := by
        have hp := (List.mem_filter.mp ha_mem).2
        simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hp
      have hv' : validRamseyEmb ((u, a) :: emb) :=
        ⟨by rw [List.map_cons, List.nodup_cons]; exact ⟨hu, hv.1⟩,
         by rw [List.map_cons, List.nodup_cons]; exact ⟨ha_not, hv.2⟩⟩
      exact ⟨hv', fun _ h => List.mem_cons_of_mem _ h, Nat.le_refl _, a, List.mem_cons_self⟩

private def extendRamseyEmbList {N M : Nat} :
    List (Fin N × Fin M) → List (Fin N) → List (Fin N × Fin M)
  | emb, [] => emb
  | emb, u :: us => extendRamseyEmbList (extendRamseyEmbOne emb u) us

private theorem extendRamseyEmbList_spec {N M : Nat} :
    ∀ (vs : List (Fin N)) {emb : List (Fin N × Fin M)},
      validRamseyEmb emb → emb.length + vs.length ≤ M →
      let emb' := extendRamseyEmbList emb vs
      validRamseyEmb emb' ∧ (∀ p ∈ emb, p ∈ emb') ∧
      emb'.length ≤ emb.length + vs.length ∧ (∀ u ∈ vs, ∃ a : Fin M, (u, a) ∈ emb')
  | [], emb, hv, _ => ⟨hv, fun _ h => h, Nat.le_add_right _ _, nofun⟩
  | u :: us, emb, hv, hbd => by
    dsimp only [extendRamseyEmbList]
    simp only [List.length_cons] at hbd
    obtain ⟨hv1, hsub1, hlen1, a, hua1⟩ := extendRamseyEmbOne_spec hv (by omega) u
    obtain ⟨hv2, hsub2, hlen2, hall2⟩ := extendRamseyEmbList_spec us hv1 (by omega)
    refine ⟨hv2, fun p hp => hsub2 p (hsub1 p hp), by simp only [List.length_cons]; omega, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact ⟨a, hsub2 (w, a) hua1⟩
    · exact hall2 w hw'

private def completeRamseyAssign {N M : Nat} (H : Assignment (ramseyNumVars M)) (hM : 0 < M)
    (emb : List (Fin N × Fin M)) : Assignment (ramseyNumVars N) :=
  fun e =>
    let uv := (decodeEdgeVar e).1
    graphEdge H (lookupRamseyEmb hM emb uv.1) (lookupRamseyEmb hM emb uv.2)

private theorem graphEdge_completeRamseyAssign {N M : Nat}
    (H : Assignment (ramseyNumVars M)) (hM : 0 < M)
    (emb : List (Fin N × Fin M)) {u v : Fin N} (hne : u ≠ v) :
    graphEdge (completeRamseyAssign H hM emb) u v =
      graphEdge H (lookupRamseyEmb hM emb u) (lookupRamseyEmb hM emb v) := by
  rcases Nat.lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt | hgt
  · rw [graphEdge_of_lt _ hlt]
    simp only [completeRamseyAssign, decodeEdgeVar_edgeVar u v hlt]
  · rw [graphEdge_symm, graphEdge_of_lt _ hgt]
    simp only [completeRamseyAssign, decodeEdgeVar_edgeVar v u hgt]
    exact graphEdge_symm H _ _

private def simQueryDT {N M : Nat} {Out : Type} (H : Assignment (ramseyNumVars M)) (hM : 0 < M) :
    QueryDT (Fin (ramseyNumVars N)) Bool Out → List (Fin N × Fin M) → Out × List (Fin N × Fin M)
  | .leaf v, emb => (v, emb)
  | .branch e next, emb =>
    let uv := (decodeEdgeVar e).1
    let emb₁ := extendRamseyEmbList emb [uv.1, uv.2]
    let bit := graphEdge H (lookupRamseyEmb hM emb₁ uv.1) (lookupRamseyEmb hM emb₁ uv.2)
    simQueryDT H hM (next bit) emb₁

private theorem simQueryDT_spec {N M d : Nat} {Out : Type}
    (H : Assignment (ramseyNumVars M)) (hM : 0 < M) :
    ∀ (t : QueryDT (Fin (ramseyNumVars N)) Bool Out) (_ht : t.DepthLe d)
      {emb : List (Fin N × Fin M)},
      validRamseyEmb emb → emb.length + 2 * d ≤ M →
      let res := simQueryDT H hM t emb
      validRamseyEmb res.2 ∧ (∀ p ∈ emb, p ∈ res.2) ∧
      res.2.length ≤ emb.length + 2 * d ∧
      (∀ embFinal : List (Fin N × Fin M), validRamseyEmb embFinal →
        (∀ p ∈ res.2, p ∈ embFinal) →
        t.eval (completeRamseyAssign H hM embFinal) = res.1) := by
  induction d with
  | zero =>
    intro t ht emb hv _hbd
    cases t with
    | leaf v =>
      dsimp only [simQueryDT, QueryDT.eval]
      exact ⟨hv, fun _ h => h, Nat.le_add_right _ _, fun _ _ _ => rfl⟩
    | branch _ _ => cases ht
  | succ d ih =>
    intro t ht emb hv hbd
    cases t with
    | leaf v =>
      dsimp only [simQueryDT, QueryDT.eval]
      exact ⟨hv, fun _ h => h, Nat.le_add_right _ _, fun _ _ _ => rfl⟩
    | branch e next =>
      dsimp only [simQueryDT]
      set uv := (decodeEdgeVar e).1
      obtain ⟨hv1, hsub1, hlen1, hall1⟩ :=
        extendRamseyEmbList_spec [uv.1, uv.2] hv (by simp; omega)
      simp only [List.length_cons, List.length_nil] at hlen1
      set bit := graphEdge H (lookupRamseyEmb hM (extendRamseyEmbList emb [uv.1, uv.2]) uv.1)
        (lookupRamseyEmb hM (extendRamseyEmbList emb [uv.1, uv.2]) uv.2)
      obtain ⟨hv2, hsub2, hlen2, heval2⟩ := ih (next bit) (ht bit) hv1 (by omega)
      obtain ⟨a₁, ha₁⟩ := hall1 uv.1 List.mem_cons_self
      obtain ⟨a₂, ha₂⟩ := hall1 uv.2 (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨hv2, fun p hp => hsub2 p (hsub1 p hp), by omega, ?_⟩
      intro embFinal hvF hsubF
      dsimp only [QueryDT.eval]
      have ha₁F : (uv.1, a₁) ∈ embFinal := hsubF _ (hsub2 _ ha₁)
      have ha₂F : (uv.2, a₂) ∈ embFinal := hsubF _ (hsub2 _ ha₂)
      have he_eq : completeRamseyAssign H hM embFinal e = bit := by
        dsimp only [completeRamseyAssign, bit, uv]
        rw [lookupRamseyEmb_eq_of_mem hM hvF ha₁F, lookupRamseyEmb_eq_of_mem hM hvF ha₂F,
            lookupRamseyEmb_eq_of_mem hM hv1 ha₁, lookupRamseyEmb_eq_of_mem hM hv1 ha₂]
      rw [he_eq]
      exact heval2 embFinal hvF hsubF

private def simQueryList {N M : Nat} {Out : Type} (H : Assignment (ramseyNumVars M)) (hM : 0 < M) :
    List (QueryDT (Fin (ramseyNumVars N)) Bool Out) → List (Fin N × Fin M) →
      List Out × List (Fin N × Fin M)
  | [], emb => ([], emb)
  | t :: ts, emb =>
    let res1 := simQueryDT H hM t emb
    let res2 := simQueryList H hM ts res1.2
    (res1.1 :: res2.1, res2.2)

private theorem simQueryList_spec {N M d : Nat} {Out : Type}
    (H : Assignment (ramseyNumVars M)) (hM : 0 < M) :
    ∀ (ts : List (QueryDT (Fin (ramseyNumVars N)) Bool Out))
      (_hts : ∀ t ∈ ts, t.DepthLe d)
      {emb : List (Fin N × Fin M)},
      validRamseyEmb emb → emb.length + 2 * ts.length * d ≤ M →
      let res := simQueryList H hM ts emb
      validRamseyEmb res.2 ∧ (∀ p ∈ emb, p ∈ res.2) ∧
      res.2.length ≤ emb.length + 2 * ts.length * d ∧
      res.1.length = ts.length ∧
      (∀ embFinal : List (Fin N × Fin M), validRamseyEmb embFinal →
        (∀ p ∈ res.2, p ∈ embFinal) →
        ∀ (idx : Nat) (t : QueryDT (Fin (ramseyNumVars N)) Bool Out),
          ts[idx]? = some t →
          res.1[idx]? = some (t.eval (completeRamseyAssign H hM embFinal)))
  | [], _, emb, hv, _hbd => by
    dsimp only [simQueryList, List.length_nil]
    refine ⟨hv, fun _ h => h, by omega, rfl, ?_⟩
    intro _ _ _ idx t hidx
    simp at hidx
  | t₀ :: ts, hts, emb, hv, hbd => by
    dsimp only [simQueryList]
    simp only [List.length_cons] at hbd ⊢
    have ht₀ : t₀.DepthLe d := hts t₀ List.mem_cons_self
    have hts' : ∀ t ∈ ts, t.DepthLe d := fun t ht => hts t (List.mem_cons_of_mem _ ht)
    have hbd1 : emb.length + 2 * d ≤ M := by nlinarith
    obtain ⟨hv1, hsub1, hlen1, hev1⟩ := simQueryDT_spec H hM t₀ ht₀ hv hbd1
    have hbd2 : (simQueryDT H hM t₀ emb).2.length + 2 * ts.length * d ≤ M := by
      have hm1 : 2 * (ts.length + 1) * d = 2 * d + 2 * ts.length * d := by ring
      omega
    obtain ⟨hv2, hsub2, hlen2, hlen1_eq, hev2⟩ :=
      simQueryList_spec H hM ts hts' hv1 hbd2
    refine ⟨hv2, fun p hp => hsub2 p (hsub1 p hp), ?_, by simp [hlen1_eq], ?_⟩
    · have hm1 : 2 * (ts.length + 1) * d = 2 * d + 2 * ts.length * d := by ring
      omega
    · intro embFinal hvF hsubF idx t hidx
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hidx ⊢
        subst hidx
        exact (hev1 embFinal hvF (fun p hp => hsubF p (hsub2 p hp))).symm
      | succ k =>
        simp only [List.getElem?_cons_succ] at hidx ⊢
        exact hev2 embFinal hvF hsubF k t hidx

private theorem ramsey_false_of_embedded_witness {s t N M : Nat}
    {H : Assignment (ramseyNumVars M)} (hH : (ramseyCNF s t M).eval H = true)
    (hM : 0 < M) {emb : List (Fin N × Fin M)} (hv : validRamseyEmb emb)
    (w : QueryRamseyWitness N)
    (hemb : ∀ u ∈ w.verts.take (if w.color then s else t), ∃ a : Fin M, (u, a) ∈ emb) :
    checkQueryRamseyWitness s t (completeRamseyAssign H hM emb) w = false := by
  cases hchk : checkQueryRamseyWitness s t (completeRamseyAssign H hM emb) w with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨hlen, _hpw, hnd, hhom⟩ := (checkQueryRamseyWitness_eq_true_iff _ w).mp hchk
    obtain ⟨hnoCliqueH, hnoIndepH⟩ := (eval_ramseyCNF_eq_true_iff H).mp hH
    have hall_mem : ∀ u ∈ w.verts, ∃ a : Fin M, (u, a) ∈ emb := by
      intro u hu
      have htake : w.verts.take (if w.color then s else t) = w.verts := by
        rw [← hlen, List.take_length]
      rw [← htake] at hu
      exact hemb u hu
    let fMap : Fin N → Fin M := lookupRamseyEmb hM emb
    have hinj : ∀ u ∈ w.verts, ∀ v ∈ w.verts, u ≠ v → fMap u ≠ fMap v := by
      intro u hu v hv_mem hne hfeq
      obtain ⟨au, hau⟩ := hall_mem u hu
      obtain ⟨av, hav⟩ := hall_mem v hv_mem
      exact hne (lookupRamseyEmb_inj_on_mem hM hv hau hav hfeq)
    have hnd_map : (w.verts.map fMap).Nodup := by
      suffices hgen : ∀ l : List (Fin N), l.Nodup →
          (∀ u ∈ l, ∀ v ∈ l, u ≠ v → fMap u ≠ fMap v) → (l.map fMap).Nodup from
        hgen w.verts hnd hinj
      intro l hl_nd hl_inj
      induction l with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        rw [List.nodup_cons] at hl_nd
        rw [List.map_cons, List.nodup_cons]
        exact ⟨fun hm => by
          obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
          exact hl_inj x List.mem_cons_self y (List.mem_cons_of_mem _ hy)
            (fun he => hl_nd.1 (he ▸ hy)) hfy.symm,
          ih hl_nd.2 (fun u hu v hv =>
            hl_inj u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))⟩
    have hmono_map : IsMonochromaticList H w.color (w.verts.map fMap) := by
      refine ⟨hnd_map, fun a ha b hb hne_ab => ?_⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      have hne_uv : u ≠ v := fun he => hne_ab (by subst he; rfl)
      have he := hhom u hu v hv hne_uv
      rwa [graphEdge_completeRamseyAssign H hM emb hne_uv] at he
    cases hc : w.color with
    | true =>
      rw [hc] at hlen hmono_map
      simp only [↓reduceIte] at hlen
      exact hnoCliqueH ⟨w.verts.map fMap, by simp [hlen], hmono_map⟩
    | false =>
      rw [hc] at hlen hmono_map
      simp only [Bool.false_eq_true, ↓reduceIte] at hlen
      exact hnoIndepH ⟨w.verts.map fMap, by simp [hlen], hmono_map⟩

/-- **Unconditional Bounded Separation `Ramsey ⊈ t-Pigeon`
(`queryRamsey_not_reducible_to_tPigeon_bounded`):**
For every `k ≥ 4`, `N ≥ 4 ^ k`, and every `t-Pigeon(M₀, N₀)` reduction `r : QueryReduces qd sd`
satisfying `2 * M₀ * qd + 2 * sd + k ≤ 2 ^ (k / 2)`, `queryRamseyProblem k k N` has no
`(qd, sd)`-query reduction to `tPigeonProblem M₀ N₀ t`. -/
theorem queryRamsey_not_reducible_to_tPigeon_bounded {k N M₀ N₀ t qd sd : Nat}
    (hk : 4 ≤ k) (hN_four : 4 ^ k ≤ N) (hN : ramseyNumber k k ≤ N)
    (hguard : (t - 1) * N₀ < M₀) (hbudget : 2 * M₀ * qd + 2 * sd + k ≤ 2 ^ (k / 2)) :
    IsEmpty (QueryReduces qd sd
      (queryRamseyProblem k k N (by omega) (by omega) hN)
      (tPigeonProblem M₀ N₀ t hguard)) := by
  have _ := hN_four
  refine ⟨fun r => ?_⟩
  let MH := 2 ^ (k / 2)
  have hMH : 0 < MH := Nat.two_pow_pos (k / 2)
  obtain ⟨H, hH⟩ := erdos_ramsey_sat_two_pow_half hk (Nat.le_refl MH)
  let qMap : Fin M₀ → QueryDT (Fin (ramseyNumVars N)) Bool (Fin N₀) := fun j => r.queryMap j
  let qTrees : List (QueryDT (Fin (ramseyNumVars N)) Bool (Fin N₀)) :=
    (List.finRange M₀).map qMap
  have hqLen : qTrees.length = M₀ := by
    dsimp only [qTrees]; rw [List.length_map, List.length_finRange]
  have hqDepth : ∀ t' ∈ qTrees, t'.DepthLe qd := by
    intro t' ht'
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht'
    exact r.queryDepth j
  have hbd1 : ([] : List (Fin N × Fin MH)).length + 2 * qTrees.length * qd ≤ MH := by
    rw [hqLen]; simp [MH]; omega
  obtain ⟨hv1, _hsub1, hlen1, houtsLen, hev1⟩ :=
    simQueryList_spec H hMH qTrees hqDepth validRamseyEmb_nil hbd1
  let sim1 := simQueryList H hMH qTrees []
  let f₀ : Fin M₀ → Fin N₀ := fun j =>
    if hj : j.val < sim1.1.length then sim1.1[j.val]'hj
    else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _)
      (((qMap ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hguard⟩).eval
        (fun _ => false) : Fin N₀).isLt)⟩
  obtain ⟨w, hw⟩ := tPigeon_total_of_guard hguard f₀
  let w' : (tPigeonProblem M₀ N₀ t hguard).Sol := w
  let solT : QueryDT (Fin (ramseyNumVars N)) Bool (QueryRamseyWitness N) := r.solMap w'
  have hlen1' : (simQueryList H hMH qTrees []).2.length ≤ 2 * M₀ * qd := by
    simpa [hqLen] using hlen1
  have hbd2 : (simQueryList H hMH qTrees []).2.length + 2 * sd ≤ MH := by
    omega
  obtain ⟨hv2, hsub2, hlen2, hev2⟩ :=
    simQueryDT_spec H hMH solT (r.solDepth w') hv1 hbd2
  let sim2 := simQueryDT H hMH solT sim1.2
  let cand := (sim2.1 : QueryRamseyWitness N).verts.take k
  have hcand_len : cand.length ≤ k := List.length_take_le _ _
  have hbd3 : sim2.2.length + cand.length ≤ MH := by
    have h2 : (simQueryDT H hMH solT sim1.2).2.length ≤ sim1.2.length + 2 * sd := hlen2
    have h1 : sim1.2.length ≤ 2 * M₀ * qd := hlen1'
    change (simQueryDT H hMH solT sim1.2).2.length + cand.length ≤ MH
    omega
  obtain ⟨hv3, hsub3, _hlen3, hall3⟩ := extendRamseyEmbList_spec cand hv2 hbd3
  let embFinal := extendRamseyEmbList sim2.2 cand
  let σ : Assignment (ramseyNumVars N) := completeRamseyAssign H hMH embFinal
  have hq_match : (fun j : Fin M₀ => (qMap j).eval σ) = f₀ := by
    funext j
    have hj_len : j.val < qTrees.length := by rw [hqLen]; exact j.isLt
    have hj_mem : qTrees[j.val]? = some (qMap j) := by
      have hget_q : qTrees[j.val]'hj_len = qMap j := by
        dsimp only [qTrees]; simp [Fin.eta]
      rw [List.getElem?_eq_getElem hj_len, hget_q]
    have hmatch := hev1 embFinal hv3 (fun p hp => hsub3 p (hsub2 p hp)) j.val (qMap j) hj_mem
    have hj_sim : j.val < sim1.1.length := by rw [houtsLen, hqLen]; exact j.isLt
    have hget : sim1.1[j.val]? = some (sim1.1[j.val]'hj_sim) := List.getElem?_eq_getElem hj_sim
    dsimp only [f₀]
    simp only [hj_sim, ↓reduceDIte]
    dsimp only [sim1] at hget
    exact Option.some.inj (hmatch.symm.trans hget)
  have hsol_match : solT.eval σ = sim2.1 :=
    hev2 embFinal hv3 hsub3
  have hvalid : checkQueryRamseyWitness k k σ sim2.1 = true := by
    rw [← hsol_match]
    apply r.sound σ w'
    change tPigeonVerify (fun j => (qMap j).eval σ) w
    rw [hq_match]
    exact hw
  have htake_eq : sim2.1.verts.take (if sim2.1.color then k else k) = cand := by
    cases sim2.1.color <;> rfl
  have hfalse : checkQueryRamseyWitness k k σ sim2.1 = false :=
    ramsey_false_of_embedded_witness hH hMH hv3 sim2.1 (htake_eq ▸ hall3)
  rw [hvalid] at hfalse
  cases hfalse

private def validTPigEmb {M₁ N₁ t₁ : Nat} (emb : List (Fin M₁ × Fin N₁)) : Prop :=
  (emb.map Prod.fst).Nodup ∧
  ∀ h : Fin N₁, (emb.filter (fun p => decide (p.2 = h))).length ≤ t₁ - 1

private theorem validTPigEmb_nil {M₁ N₁ t₁ : Nat} :
    validTPigEmb ([] : List (Fin M₁ × Fin N₁)) (t₁ := t₁) :=
  ⟨List.nodup_nil, fun _ => Nat.zero_le _⟩

private def lookupTPigEmb {M₁ N₁ : Nat} (hN₁ : 0 < N₁)
    (emb : List (Fin M₁ × Fin N₁)) (i : Fin M₁) : Fin N₁ :=
  assocFindVal ⟨0, hN₁⟩ emb i

private theorem lookupTPigEmb_eq_of_mem {M₁ N₁ t₁ : Nat} (hN₁ : 0 < N₁)
    {emb : List (Fin M₁ × Fin N₁)} (hv : validTPigEmb (t₁ := t₁) emb)
    {i : Fin M₁} {h : Fin N₁} (hm : (i, h) ∈ emb) :
    lookupTPigEmb hN₁ emb i = h :=
  assocFindVal_eq_of_mem hv.1 hm

private def pickFreeHole {M₁ N₁ t₁ : Nat} (emb : List (Fin M₁ × Fin N₁)) : Option (Fin N₁) :=
  (List.finRange N₁).find? (fun h => decide ((emb.filter (fun p => decide (p.2 = h))).length < t₁ - 1))

private theorem pickFreeHole_some {M₁ N₁ t₁ : Nat} {emb : List (Fin M₁ × Fin N₁)}
    (hv : validTPigEmb (t₁ := t₁) emb) (hlen : emb.length < (t₁ - 1) * N₁) :
    ∃ h : Fin N₁, pickFreeHole (t₁ := t₁) emb = some h ∧
      (emb.filter (fun p => decide (p.2 = h))).length < t₁ - 1 := by
  dsimp only [pickFreeHole]
  cases hf : (List.finRange N₁).find?
      (fun h => decide ((emb.filter (fun p => decide (p.2 = h))).length < t₁ - 1)) with
  | some h =>
    exact ⟨h, rfl, of_decide_eq_true (List.find?_eq_some_iff_append.mp hf).1⟩
  | none =>
    exfalso
    have hall : ∀ h : Fin N₁, (emb.filter (fun p => decide (p.2 = h))).length = t₁ - 1 := by
      intro h
      have hge : t₁ - 1 ≤ (emb.filter (fun p => decide (p.2 = h))).length := by
        have hn := List.find?_eq_none.mp hf h (List.mem_finRange h)
        by_cases hlt : (emb.filter (fun p => decide (p.2 = h))).length < t₁ - 1
        · exfalso; rw [decide_eq_true hlt] at hn; exact hn rfl
        · exact Nat.le_of_not_lt hlt
      have hle := hv.2 h
      omega
    have hsum_eq :
        emb.length = ∑ h : Fin N₁, (emb.filter (fun p => decide (p.2 = h))).length := by
      clear hf hall hv hlen
      induction emb with
      | nil => simp
      | cons p ps ih =>
        simp only [List.length_cons, List.filter_cons]
        have hsum_split :
            (∑ h : Fin N₁, (if decide (p.2 = h) then (ps.filter (fun r => decide (r.2 = h))).length + 1
              else (ps.filter (fun r => decide (r.2 = h))).length)) =
            (∑ h : Fin N₁, (ps.filter (fun r => decide (r.2 = h))).length) +
              (∑ h : Fin N₁, if p.2 = h then (1 : Nat) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun h _ => ?_
          by_cases he : p.2 = h <;> simp [he]
        have hlen_congr :
            (∑ h : Fin N₁, (if decide (p.2 = h) then p :: ps.filter (fun r => decide (r.2 = h))
              else ps.filter (fun r => decide (r.2 = h))).length) =
            ∑ h : Fin N₁, (if decide (p.2 = h) then (ps.filter (fun r => decide (r.2 = h))).length + 1
              else (ps.filter (fun r => decide (r.2 = h))).length) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          by_cases he : p.2 = h <;> simp [he]
        have hunit : (∑ h : Fin N₁, if p.2 = h then (1 : Nat) else 0) = 1 := by simp
        rw [hlen_congr, hsum_split, hunit, ih]
    have htot : (∑ h : Fin N₁, (emb.filter (fun p => decide (p.2 = h))).length) = N₁ * (t₁ - 1) := by
      calc _ = ∑ _h : Fin N₁, (t₁ - 1) := Finset.sum_congr rfl (fun h _ => hall h)
        _ = N₁ * (t₁ - 1) := by simp [Finset.sum_const, smul_eq_mul]
    rw [Nat.mul_comm] at htot
    omega

private def extendTPigOne {M₁ N₁ : Nat} (t₁ : Nat) (_hN₁ : 0 < N₁)
    (emb : List (Fin M₁ × Fin N₁)) (i : Fin M₁) : List (Fin M₁ × Fin N₁) :=
  if decide (i ∈ emb.map Prod.fst) then emb
  else
    match pickFreeHole (t₁ := t₁) emb with
    | some h => (i, h) :: emb
    | none => emb

private theorem extendTPigOne_spec {M₁ N₁ t₁ : Nat} (hN₁ : 0 < N₁)
    {emb : List (Fin M₁ × Fin N₁)} (hv : validTPigEmb (t₁ := t₁) emb)
    (hlen : emb.length < (t₁ - 1) * N₁) (i : Fin M₁) :
    let emb' := extendTPigOne t₁ hN₁ emb i
    validTPigEmb (t₁ := t₁) emb' ∧ (∀ p ∈ emb, p ∈ emb') ∧
    emb'.length ≤ emb.length + 1 ∧ (∃ h : Fin N₁, (i, h) ∈ emb') := by
  dsimp only [extendTPigOne]
  by_cases hi : i ∈ emb.map Prod.fst
  · simp only [decide_eq_true hi, ↓reduceIte]
    obtain ⟨⟨i', h⟩, hp, hfst⟩ := List.mem_map.mp hi
    dsimp only at hfst
    subst hfst
    exact ⟨hv, fun _ h' => h', Nat.le_succ _, h, hp⟩
  · simp only [decide_eq_false hi, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨h0, hpick, hcnt⟩ := pickFreeHole_some hv hlen
    rw [hpick]
    refine ⟨⟨by rw [List.map_cons, List.nodup_cons]; exact ⟨hi, hv.1⟩, fun h => ?_⟩,
      fun _ hp => List.mem_cons_of_mem _ hp, Nat.le_refl _, h0, List.mem_cons_self⟩
    rw [List.filter_cons]
    by_cases he : h0 = h
    · subst he
      simp [List.length_cons]
      omega
    · simp [he]
      exact hv.2 h

private def extendTPigList {M₁ N₁ : Nat} (t₁ : Nat) (hN₁ : 0 < N₁) :
    List (Fin M₁ × Fin N₁) → List (Fin M₁) → List (Fin M₁ × Fin N₁)
  | emb, [] => emb
  | emb, i :: is => extendTPigList t₁ hN₁ (extendTPigOne t₁ hN₁ emb i) is

private theorem extendTPigList_spec {M₁ N₁ t₁ : Nat} (hN₁ : 0 < N₁) :
    ∀ (is : List (Fin M₁)) {emb : List (Fin M₁ × Fin N₁)},
      validTPigEmb (t₁ := t₁) emb → emb.length + is.length ≤ (t₁ - 1) * N₁ →
      let emb' := extendTPigList t₁ hN₁ emb is
      validTPigEmb (t₁ := t₁) emb' ∧ (∀ p ∈ emb, p ∈ emb') ∧
      emb'.length ≤ emb.length + is.length ∧ (∀ i ∈ is, ∃ h : Fin N₁, (i, h) ∈ emb')
  | [], emb, hv, _ => by
    dsimp only [extendTPigList]
    exact ⟨hv, fun _ h => h, Nat.le_add_right _ _, nofun⟩
  | i :: is, emb, hv, hbd => by
    dsimp only [extendTPigList]
    simp only [List.length_cons] at hbd
    obtain ⟨hv1, hsub1, hlen1, h0, hi1⟩ := extendTPigOne_spec hN₁ hv (by omega) i
    obtain ⟨hv2, hsub2, hlen2, hall2⟩ := extendTPigList_spec hN₁ is hv1 (by omega)
    refine ⟨hv2, fun p hp => hsub2 p (hsub1 p hp), by simp only [List.length_cons]; omega, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact ⟨h0, hsub2 (w, h0) hi1⟩
    · exact hall2 w hw'

private def simTPigDT {M₁ N₁ : Nat} {Out : Type} (t₁ : Nat) (hN₁ : 0 < N₁) :
    QueryDT (Fin M₁) (Fin N₁) Out → List (Fin M₁ × Fin N₁) → Out × List (Fin M₁ × Fin N₁)
  | .leaf v, emb => (v, emb)
  | .branch i next, emb =>
    let emb₁ := extendTPigOne t₁ hN₁ emb i
    simTPigDT t₁ hN₁ (next (lookupTPigEmb hN₁ emb₁ i)) emb₁

private theorem simTPigDT_spec {M₁ N₁ t₁ d : Nat} {Out : Type} (hN₁ : 0 < N₁) :
    ∀ (t : QueryDT (Fin M₁) (Fin N₁) Out) (_ht : t.DepthLe d)
      {emb : List (Fin M₁ × Fin N₁)},
      validTPigEmb (t₁ := t₁) emb → emb.length + d ≤ (t₁ - 1) * N₁ →
      let res := simTPigDT t₁ hN₁ t emb
      validTPigEmb (t₁ := t₁) res.2 ∧ (∀ p ∈ emb, p ∈ res.2) ∧
      res.2.length ≤ emb.length + d ∧
      (∀ embFinal : List (Fin M₁ × Fin N₁), validTPigEmb (t₁ := t₁) embFinal →
        (∀ p ∈ res.2, p ∈ embFinal) →
        t.eval (lookupTPigEmb hN₁ embFinal) = res.1) := by
  induction d with
  | zero =>
    intro t ht emb hv _
    cases t with
    | leaf v =>
      dsimp only [simTPigDT, QueryDT.eval]
      exact ⟨hv, fun _ h => h, Nat.le_add_right _ _, fun _ _ _ => rfl⟩
    | branch _ _ => cases ht
  | succ d ih =>
    intro t ht emb hv hbd
    cases t with
    | leaf v =>
      dsimp only [simTPigDT, QueryDT.eval]
      exact ⟨hv, fun _ h => h, Nat.le_add_right _ _, fun _ _ _ => rfl⟩
    | branch i next =>
      dsimp only [simTPigDT]
      obtain ⟨hv1, hsub1, hlen1, h0, hi1⟩ := extendTPigOne_spec hN₁ hv (by omega) i
      obtain ⟨hv2, hsub2, hlen2, hev2⟩ :=
        ih (next (lookupTPigEmb hN₁ (extendTPigOne t₁ hN₁ emb i) i)) (ht _) hv1 (by omega)
      refine ⟨hv2, fun p hp => hsub2 p (hsub1 p hp), by omega, ?_⟩
      intro embFinal hvF hsubF
      dsimp only [QueryDT.eval]
      have hiF : (i, h0) ∈ embFinal := hsubF _ (hsub2 _ hi1)
      have heq : lookupTPigEmb hN₁ embFinal i =
          lookupTPigEmb hN₁ (extendTPigOne t₁ hN₁ emb i) i := by
        rw [lookupTPigEmb_eq_of_mem hN₁ hvF hiF, lookupTPigEmb_eq_of_mem hN₁ hv1 hi1]
      rw [heq]
      exact hev2 embFinal hvF hsubF

private def simTPigList {M₁ N₁ : Nat} {Out : Type} (t₁ : Nat) (hN₁ : 0 < N₁) :
    List (QueryDT (Fin M₁) (Fin N₁) Out) → List (Fin M₁ × Fin N₁) →
      List Out × List (Fin M₁ × Fin N₁)
  | [], emb => ([], emb)
  | t :: ts, emb =>
    let res1 := simTPigDT t₁ hN₁ t emb
    let res2 := simTPigList t₁ hN₁ ts res1.2
    (res1.1 :: res2.1, res2.2)

private theorem simTPigList_spec {M₁ N₁ t₁ d : Nat} {Out : Type} (hN₁ : 0 < N₁) :
    ∀ (ts : List (QueryDT (Fin M₁) (Fin N₁) Out)) (_hts : ∀ t ∈ ts, t.DepthLe d)
      {emb : List (Fin M₁ × Fin N₁)},
      validTPigEmb (t₁ := t₁) emb → emb.length + ts.length * d ≤ (t₁ - 1) * N₁ →
      let res := simTPigList t₁ hN₁ ts emb
      validTPigEmb (t₁ := t₁) res.2 ∧ (∀ p ∈ emb, p ∈ res.2) ∧
      res.2.length ≤ emb.length + ts.length * d ∧ res.1.length = ts.length ∧
      (∀ embFinal : List (Fin M₁ × Fin N₁), validTPigEmb (t₁ := t₁) embFinal →
        (∀ p ∈ res.2, p ∈ embFinal) →
        ∀ (idx : Nat) (t : QueryDT (Fin M₁) (Fin N₁) Out),
          ts[idx]? = some t → res.1[idx]? = some (t.eval (lookupTPigEmb hN₁ embFinal)))
  | [], _, emb, hv, _ => by
    dsimp only [simTPigList, List.length_nil]
    refine ⟨hv, fun _ h => h, by omega, rfl, ?_⟩
    intro _ _ _ idx t hidx; simp at hidx
  | t₀ :: ts, hts, emb, hv, hbd => by
    dsimp only [simTPigList]
    simp only [List.length_cons] at hbd ⊢
    have hbd1 : emb.length + d ≤ (t₁ - 1) * N₁ := by nlinarith
    obtain ⟨hv1, hsub1, hlen1, hev1⟩ :=
      simTPigDT_spec hN₁ t₀ (hts t₀ List.mem_cons_self) hv hbd1
    have hbd2 : (simTPigDT t₁ hN₁ t₀ emb).2.length + ts.length * d ≤ (t₁ - 1) * N₁ := by
      have hm1 : (ts.length + 1) * d = d + ts.length * d := by ring
      omega
    obtain ⟨hv2, hsub2, hlen2, hlen_eq, hev2⟩ :=
      simTPigList_spec hN₁ ts (fun t ht => hts t (List.mem_cons_of_mem _ ht)) hv1 hbd2
    refine ⟨hv2, fun p hp => hsub2 p (hsub1 p hp), ?_, by simp [hlen_eq], ?_⟩
    · have hm1 : (ts.length + 1) * d = d + ts.length * d := by ring
      omega
    · intro embFinal hvF hsubF idx t hidx
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hidx ⊢
        subst hidx
        exact (hev1 embFinal hvF (fun p hp => hsubF p (hsub2 p hp))).symm
      | succ k =>
        simp only [List.getElem?_cons_succ] at hidx ⊢
        exact hev2 embFinal hvF hsubF k t hidx

/-- **Unconditional Bounded Hierarchy Separation (`tPigeon_not_reducible_to_smaller_t_bounded`):**
Whenever `1 ≤ t₁`, `1 ≤ N₁`, `(t₁ - 1) * N₁ < M₁`, `(t₀ - 1) * N₀ < M₀`, and
`M₀ * qd + sd + t₁ ≤ (t₁ - 1) * N₁`, `t₁-Pigeon(M₁, N₁)` has no `(qd, sd)`-query reduction
to `t₀-Pigeon(M₀, N₀)`. -/
theorem tPigeon_not_reducible_to_smaller_t_bounded
    {M₁ N₁ t₁ M₀ N₀ t₀ qd sd : Nat}
    (ht₁ : 2 ≤ t₁) (hN₁ : 1 ≤ N₁)
    (hguard₁ : (t₁ - 1) * N₁ < M₁) (hguard₀ : (t₀ - 1) * N₀ < M₀)
    (hbudget : M₀ * qd + sd + t₁ ≤ (t₁ - 1) * N₁) :
    IsEmpty (QueryReduces qd sd (tPigeonProblem M₁ N₁ t₁ hguard₁) (tPigeonProblem M₀ N₀ t₀ hguard₀)) := by
  refine ⟨fun r => ?_⟩
  let qMap : Fin M₀ → QueryDT (Fin M₁) (Fin N₁) (Fin N₀) := fun j => r.queryMap j
  let qTrees : List (QueryDT (Fin M₁) (Fin N₁) (Fin N₀)) :=
    (List.finRange M₀).map qMap
  have hqLen : qTrees.length = M₀ := by
    dsimp only [qTrees]; rw [List.length_map, List.length_finRange]
  have hqDepth : ∀ t' ∈ qTrees, t'.DepthLe qd := by
    intro t' ht'
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht'
    exact r.queryDepth j
  have hbd1 : ([] : List (Fin M₁ × Fin N₁)).length + qTrees.length * qd ≤ (t₁ - 1) * N₁ := by
    rw [hqLen]; simp; omega
  obtain ⟨hv1, _hsub1, hlen1, houtsLen, hev1⟩ :=
    simTPigList_spec hN₁ qTrees hqDepth (validTPigEmb_nil (t₁ := t₁)) hbd1
  let sim1 := simTPigList t₁ hN₁ qTrees []
  let f₀ : Fin M₀ → Fin N₀ := fun j =>
    if hj : j.val < sim1.1.length then sim1.1[j.val]'hj
    else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _)
      (((qMap ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hguard₀⟩).eval
        (fun _ => ⟨0, hN₁⟩) : Fin N₀).isLt)⟩
  obtain ⟨w₀, hw₀⟩ := tPigeon_total_of_guard hguard₀ f₀
  let w₀' : (tPigeonProblem M₀ N₀ t₀ hguard₀).Sol := w₀
  let solT : QueryDT (Fin M₁) (Fin N₁) (Fin t₁ → Fin M₁) := r.solMap w₀'
  have hlen1' : (simTPigList t₁ hN₁ qTrees []).2.length ≤ M₀ * qd := by
    simpa [hqLen] using hlen1
  have hbd2 : (simTPigList t₁ hN₁ qTrees []).2.length + sd ≤ (t₁ - 1) * N₁ := by
    omega
  obtain ⟨hv2, hsub2, hlen2, hev2⟩ :=
    simTPigDT_spec hN₁ solT (r.solDepth w₀') hv1 hbd2
  let sim2 := simTPigDT t₁ hN₁ solT sim1.2
  let sol2 : Fin t₁ → Fin M₁ := sim2.1
  let wVerts : List (Fin M₁) := (List.finRange t₁).map (fun a : Fin t₁ => sol2 a)
  have hbd3 : sim2.2.length + wVerts.length ≤ (t₁ - 1) * N₁ := by
    have hwl : wVerts.length = t₁ := by rw [List.length_map, List.length_finRange]
    have h2 : (simTPigDT t₁ hN₁ solT sim1.2).2.length ≤ sim1.2.length + sd := hlen2
    have h1 : sim1.2.length ≤ M₀ * qd := hlen1'
    change (simTPigDT t₁ hN₁ solT sim1.2).2.length + wVerts.length ≤ (t₁ - 1) * N₁
    omega
  obtain ⟨hv3, hsub3, _hlen3, hall3⟩ := extendTPigList_spec hN₁ wVerts hv2 hbd3
  let embFinal := extendTPigList t₁ hN₁ sim2.2 wVerts
  let f₁ : Fin M₁ → Fin N₁ := lookupTPigEmb hN₁ embFinal
  have hq_match : (fun j : Fin M₀ => (qMap j).eval f₁) = f₀ := by
    funext j
    have hj_len : j.val < qTrees.length := by rw [hqLen]; exact j.isLt
    have hj_mem : qTrees[j.val]? = some (qMap j) := by
      have hget_q : qTrees[j.val]'hj_len = qMap j := by
        dsimp only [qTrees]; simp [Fin.eta]
      rw [List.getElem?_eq_getElem hj_len, hget_q]
    have hmatch := hev1 embFinal hv3 (fun p hp => hsub3 p (hsub2 p hp)) j.val (qMap j) hj_mem
    have hj_sim : j.val < sim1.1.length := by rw [houtsLen, hqLen]; exact j.isLt
    have hget : sim1.1[j.val]? = some (sim1.1[j.val]'hj_sim) := List.getElem?_eq_getElem hj_sim
    dsimp only [f₀]
    simp only [hj_sim, ↓reduceDIte]
    dsimp only [sim1] at hget
    exact Option.some.inj (hmatch.symm.trans hget)
  have hsol_match : solT.eval f₁ = sim2.1 := hev2 embFinal hv3 hsub3
  have hw_ok : tPigeonVerify f₁ sol2 := by
    change tPigeonVerify f₁ sim2.1
    rw [← hsol_match]
    apply r.sound f₁ w₀'
    change tPigeonVerify (fun j => (qMap j).eval f₁) w₀
    rw [hq_match]
    exact hw₀
  rcases hw_ok with ⟨hinj, heq⟩
  let r0 : Fin t₁ := ⟨0, by omega⟩
  let hole := f₁ (sol2 r0)
  have hmem_all : ∀ a : Fin t₁, (sol2 a, hole) ∈ embFinal := by
    intro a
    have ha_w : sol2 a ∈ wVerts := List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩
    obtain ⟨h_a, hmem_a⟩ := hall3 (sol2 a) ha_w
    have hfeq : f₁ (sol2 a) = hole := heq a r0
    have hlookup : f₁ (sol2 a) = h_a := lookupTPigEmb_eq_of_mem hN₁ hv3 hmem_a
    rw [← hfeq, hlookup]
    exact hmem_a
  have hsub_fin : ((List.finRange t₁).map (fun a => (sol2 a, hole))).toFinset ⊆
      (embFinal.filter (fun p => decide (p.2 = hole))).toFinset := by
    intro p hp
    rw [List.mem_toFinset, List.mem_map] at hp
    obtain ⟨a, _, rfl⟩ := hp
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨hmem_all a, decide_eq_true rfl⟩
  have hnd_lhs : ((List.finRange t₁).map (fun a => (sol2 a, hole))).Nodup :=
    (List.nodup_finRange t₁).map (fun a b hab => hinj (congrArg Prod.fst hab))
  have hnd_rhs : (embFinal.filter (fun p => decide (p.2 = hole))).Nodup :=
    List.Nodup.filter _ (List.Nodup.of_map Prod.fst hv3.1)
  have hc1 : t₁ = ((List.finRange t₁).map (fun a => (sol2 a, hole))).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd_lhs, List.length_map, List.length_finRange]
  have hc2 : (embFinal.filter (fun p => decide (p.2 = hole))).toFinset.card ≤ t₁ - 1 := by
    rw [List.toFinset_card_of_nodup hnd_rhs]
    exact hv3.2 hole
  have hle := Finset.card_le_card hsub_fin
  omega

/-! ### Unconditional Exact Local Probability Distributions (`QueryLocalDist`) -/

/-- Explicit `Fintype` instance on `(tPigeonProblem M N t hguard).Ans` (`Fin N`). -/
instance instFintypeTPigeonAns {M N t : Nat} {hguard : (t - 1) * N < M} :
    Fintype (tPigeonProblem M N t hguard).Ans :=
  inferInstanceAs (Fintype (Fin N))

/-- Explicit `Fintype` instance on `(queryRamseyProblem s t N hs ht hN).Ans` (`Bool`). -/
instance instFintypeQueryRamseyAns {s t N : Nat} {hs : 2 ≤ s} {ht : 2 ≤ t}
    {hN : ramseyNumber s t ≤ N} :
    Fintype (queryRamseyProblem s t N hs ht hN).Ans :=
  inferInstanceAs (Fintype Bool)

/-- Exact depth-`D` local probability distribution (consistent local distributions / query-level
pseudo-distribution over `ℚ`) for a finite-answer `QueryTFNPProblem`. -/
structure QueryLocalDist (P : QueryTFNPProblem) [Fintype P.Ans] (D : Nat) where
  prob : List (P.Q × P.Ans) → ℚ
  nonneg : ∀ ρ, 0 ≤ prob ρ
  empty_one : prob [] = 1
  marginal : ∀ (ρ : List (P.Q × P.Ans)) (q : P.Q),
    (ρ.map Prod.fst).Nodup → q ∉ ρ.map Prod.fst → ρ.length < D →
    (∑ a : P.Ans, prob ((q, a) :: ρ)) = prob ρ
  zero_on_witness : ∀ (ρ : List (P.Q × P.Ans)) (s : P.Sol),
    (ρ.map Prod.fst).Nodup → ρ.length ≤ D →
    (∀ x : P.Q → P.Ans, (∀ p ∈ ρ, x p.1 = p.2) → P.Verify x s) →
    prob ρ = 0

private theorem descFactorial_succ_nat (n k : Nat) :
    Nat.descFactorial n (k + 1) = (n - k) * Nat.descFactorial n k :=
  Nat.descFactorial_succ n k

private theorem countP_cons_hole {M N : Nat} (ρ : List (Fin M × Fin N))
    (q : Fin M) (y h : Fin N) :
    ((q, y) :: ρ).countP (fun p => p.2 == h) =
      ρ.countP (fun p => p.2 == h) + (if y = h then 1 else 0) := by
  rw [List.countP_cons]
  by_cases hy : y = h
  · subst hy; simp
  · simp [hy]

private theorem sum_countP_eq_len {M N : Nat} (ρ : List (Fin M × Fin N)) :
    (∑ h : Fin N, ρ.countP (fun p => p.2 == h)) = ρ.length := by
  induction ρ with
  | nil => simp
  | cons p ps ih =>
    simp only [List.countP_cons, List.length_cons]
    have hsplit :
        (∑ h : Fin N, (if (p.2 == h) = true then ps.countP (fun r => r.2 == h) + 1
          else ps.countP (fun r => r.2 == h))) =
        (∑ h : Fin N, ps.countP (fun r => r.2 == h)) +
          (∑ h : Fin N, if p.2 = h then (1 : Nat) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases he : p.2 = h <;> simp [he]
    have hlen_c :
        (∑ h : Fin N, (ps.countP (fun r => r.2 == h) + if (p.2 == h) then 1 else 0)) =
        ∑ h : Fin N, (if (p.2 == h) = true then ps.countP (fun r => r.2 == h) + 1
          else ps.countP (fun r => r.2 == h)) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases he : p.2 = h <;> simp [he]
    have hunit : (∑ h : Fin N, if p.2 = h then (1 : Nat) else 0) = 1 := by
      simp
    rw [hlen_c, hsplit, hunit, ih]

/-- **Unconditional `t-Pigeon` Local Distribution (`tPigeonLocalDist`):**
Up to depth `D = (t - 1) * N` (`2 ≤ t`, `2 ≤ N`), assigns exact normalized local probability
`∏ h, (t - 1).descFactorial c_h / ((t - 1) * N).descFactorial ρ.length` corresponding to a
uniform injection from `supp(ρ)` into `Fin N × Fin (t - 1)`. -/
private def tpigProb (M N t : Nat) (ρ : List (Fin M × Fin N)) : ℚ :=
  ((∏ h : Fin N, Nat.descFactorial (t - 1) (ρ.countP (fun p => p.2 == h)) : Nat) : ℚ) /
  ((Nat.descFactorial ((t - 1) * N) ρ.length : Nat) : ℚ)

private theorem tpigProb_marginal {M N t : Nat} (q : Fin M) (ρ : List (Fin M × Fin N))
    (hlen : ρ.length < (t - 1) * N) :
    (∑ a : Fin N, tpigProb M N t ((q, a) :: ρ)) = tpigProb M N t ρ := by
  dsimp only [tpigProb]
  let cap := (t - 1) * N
  let den0 := Nat.descFactorial cap ρ.length
  have hden0_pos : 0 < den0 := Nat.descFactorial_pos.mpr (Nat.le_of_lt hlen)
  have hden1 : Nat.descFactorial cap (ρ.length + 1) = (cap - ρ.length) * den0 := by
    rw [descFactorial_succ_nat]
  have hcap_pos : 0 < cap - ρ.length := by omega
  let prod0 := ∏ h : Fin N, Nat.descFactorial (t - 1) (ρ.countP (fun p => p.2 == h))
  have hnum_sum :
      (∑ y : Fin N, ∏ h : Fin N,
        Nat.descFactorial (t - 1) (((q, y) :: ρ).countP (fun p => p.2 == h))) =
      (cap - ρ.length) * prod0 := by
    have hterm : ∀ y : Fin N,
        (∏ h : Fin N, Nat.descFactorial (t - 1) (((q, y) :: ρ).countP (fun p => p.2 == h))) =
        ((t - 1) - ρ.countP (fun p => p.2 == y)) * prod0 := by
      intro y
      have hsplit :
          (∏ h : Fin N, Nat.descFactorial (t - 1) (((q, y) :: ρ).countP (fun p => p.2 == h))) =
          Nat.descFactorial (t - 1) (ρ.countP (fun p => p.2 == y) + 1) *
          ∏ h ∈ Finset.univ.erase y,
            Nat.descFactorial (t - 1) (ρ.countP (fun p => p.2 == h)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ y)]
        congr 1
        · rw [countP_cons_hole]; simp
        · refine Finset.prod_congr rfl fun h hh => ?_
          have hne : y ≠ h := (Finset.ne_of_mem_erase hh).symm
          rw [countP_cons_hole]
          simp only [hne, ↓reduceIte, Nat.add_zero]
      have hprod0_split :
          prod0 = Nat.descFactorial (t - 1) (ρ.countP (fun p => p.2 == y)) *
            ∏ h ∈ Finset.univ.erase y,
              Nat.descFactorial (t - 1) (ρ.countP (fun p => p.2 == h)) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ y)).symm
      rw [hsplit, descFactorial_succ_nat, Nat.mul_assoc, ← hprod0_split]
    calc (∑ y : Fin N, ∏ h : Fin N,
            Nat.descFactorial (t - 1) (((q, y) :: ρ).countP (fun p => p.2 == h)))
        = ∑ y : Fin N, ((t - 1) - ρ.countP (fun p => p.2 == y)) * prod0 :=
          Finset.sum_congr rfl (fun y _ => hterm y)
      _ = (∑ y : Fin N, ((t - 1) - ρ.countP (fun p => p.2 == y))) * prod0 :=
          (Finset.sum_mul _ _ _).symm
      _ = (cap - ρ.length) * prod0 := by
          by_cases hall_le : ∀ y : Fin N, ρ.countP (fun p => p.2 == y) ≤ t - 1
          · have hsum_sub :
                (∑ y : Fin N, ((t - 1) - ρ.countP (fun p => p.2 == y))) =
                (∑ _y : Fin N, (t - 1)) - ∑ y : Fin N, ρ.countP (fun p => p.2 == y) := by
              clear prod0 hterm
              have hsub_add :
                  (∑ y : Fin N, ((t - 1) - ρ.countP (fun p => p.2 == y))) +
                  (∑ y : Fin N, ρ.countP (fun p => p.2 == y)) =
                  ∑ _y : Fin N, (t - 1) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun y _ => Nat.sub_add_cancel (hall_le y)
              omega
            rw [hsum_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, Nat.mul_comm N (t - 1), sum_countP_eq_len]
          · push Not at hall_le
            obtain ⟨y₀, hy₀⟩ := hall_le
            have hzero_p : prod0 = 0 := by
              apply Finset.prod_eq_zero (Finset.mem_univ y₀)
              exact Nat.descFactorial_eq_zero_iff_lt.mpr hy₀
            rw [hzero_p, Nat.mul_zero, Nat.mul_zero]
  have hden0_q : ((den0 : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden0_pos)
  have hcap_q : ((cap - ρ.length : Nat) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcap_pos)
  have hden1' :
      ((Nat.descFactorial ((t - 1) * N) (ρ.length + 1) : Nat) : ℚ) =
      ((cap - ρ.length : Nat) : ℚ) * ((den0 : Nat) : ℚ) := by
    exact_mod_cast hden1
  simp only [List.length_cons]
  calc (∑ a : Fin N,
          ((∏ h : Fin N, Nat.descFactorial (t - 1) (((q, a) :: ρ).countP (fun p => p.2 == h)) :
            Nat) : ℚ) / ((Nat.descFactorial ((t - 1) * N) (ρ.length + 1) : Nat) : ℚ))
      = (∑ a : Fin N,
          ((∏ h : Fin N, Nat.descFactorial (t - 1) (((q, a) :: ρ).countP (fun p => p.2 == h)) :
            Nat) : ℚ)) / ((Nat.descFactorial ((t - 1) * N) (ρ.length + 1) : Nat) : ℚ) := by
        rw [Finset.sum_div]
    _ = (((cap - ρ.length) * prod0 : Nat) : ℚ) / (((cap - ρ.length : Nat) : ℚ) * ((den0 : Nat) : ℚ)) := by
        rw [hden1']
        congr 1
        exact_mod_cast hnum_sum
    _ = ((prod0 : Nat) : ℚ) / ((den0 : Nat) : ℚ) := by
        rw [Nat.cast_mul]
        field_simp [hden0_q, hcap_q]

private theorem tpigProb_zero_on_witness {M N t : Nat} (ht : 2 ≤ t) (hN : 2 ≤ N)
    (ρ : List (Fin M × Fin N)) (w : Fin t → Fin M) (hnd : (ρ.map Prod.fst).Nodup)
    (hforce : ∀ x : Fin M → Fin N, (∀ p ∈ ρ, x p.1 = p.2) → tPigeonVerify x w) :
    tpigProb M N t ρ = 0 := by
  let y₁ : Fin N := ⟨0, by omega⟩
  let y₂ : Fin N := ⟨1, by omega⟩
  have hne12 : y₁ ≠ y₂ := fun h => by
    have := congrArg Fin.val h
    simp [y₁, y₂] at this
  let g1 : Fin M → Fin N := assocFindVal y₁ ρ
  have hext1 : ∀ p ∈ ρ, g1 p.1 = p.2 := fun p hp => assocFindVal_eq_of_mem hnd hp
  have hw1 := hforce g1 hext1
  have hmem_all : ∀ a : Fin t, ∃ h : Fin N, (w a, h) ∈ ρ := by
    intro a
    by_contra hnot
    let r0 : Fin t := ⟨0, by omega⟩
    let b0 : Fin t := if a = r0 then ⟨1, by omega⟩ else r0
    have hb0_ne : a ≠ b0 := by
      dsimp only [b0]
      split_ifs with h
      · subst h; intro heq; have := congrArg Fin.val heq; simp [r0] at this
      · exact h
    let g2 : Fin M → Fin N := fun i =>
      if i = w a then y₂ else g1 i
    have hext2 : ∀ p ∈ ρ, g2 p.1 = p.2 := by
      intro p hp
      dsimp only [g2]
      have hne_p : p.1 ≠ w a := fun he => hnot ⟨p.2, he ▸ hp⟩
      simp only [hne_p, ↓reduceIte]
      exact hext1 p hp
    have hw2 := hforce g2 hext2
    have hg2b : g2 (w b0) = g1 (w b0) := by
      dsimp only [g2]
      have hne_wb : w b0 ≠ w a := fun he => hb0_ne (hw1.1 he).symm
      simp only [hne_wb, ↓reduceIte]
    have hwa1 : g1 (w a) = y₁ := by
      dsimp only [g1, assocFindVal]
      cases hf : ρ.find? (fun p => decide (p.1 = w a)) with
      | none => rfl
      | some q =>
        exfalso
        have hqm := List.mem_of_find?_eq_some hf
        have hq1 : q.1 = w a := of_decide_eq_true (List.find?_eq_some_iff_append.mp hf).1
        exact hnot ⟨q.2, hq1 ▸ hqm⟩
    have hwa2 : g2 (w a) = y₂ := by simp [g2]
    have he1 : g1 (w a) = g1 (w b0) := hw1.2 a b0
    have he2 : g2 (w a) = g2 (w b0) := hw2.2 a b0
    rw [hwa2, hg2b, ← he1, hwa1] at he2
    exact hne12 he2.symm
  let r0 : Fin t := ⟨0, by omega⟩
  obtain ⟨h₀, hh₀⟩ := hmem_all r0
  have h_same : ∀ a : Fin t, (w a, h₀) ∈ ρ := by
    intro a
    obtain ⟨h_a, hh_a⟩ := hmem_all a
    have heq1 : g1 (w a) = g1 (w r0) := hw1.2 a r0
    rw [hext1 (w a, h_a) hh_a, hext1 (w r0, h₀) hh₀] at heq1
    dsimp only at heq1
    exact heq1 ▸ hh_a
  have hsub_fin : ((List.finRange t).map (fun a => (w a, h₀))).toFinset ⊆
      (ρ.filter (fun p => decide (p.2 = h₀))).toFinset := by
    intro p hp
    rw [List.mem_toFinset, List.mem_map] at hp
    obtain ⟨a, _, rfl⟩ := hp
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨h_same a, decide_eq_true rfl⟩
  have hnd_lhs : ((List.finRange t).map (fun a => (w a, h₀))).Nodup :=
    (List.nodup_finRange t).map (fun a b hab => hw1.1 (congrArg Prod.fst hab))
  have hnd_rhs : (ρ.filter (fun p => decide (p.2 = h₀))).Nodup :=
    List.Nodup.filter _ (List.Nodup.of_map Prod.fst hnd)
  have hcount_ge : t ≤ ρ.countP (fun p => p.2 == h₀) := by
    have hc1 : t = ((List.finRange t).map (fun a => (w a, h₀))).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd_lhs, List.length_map, List.length_finRange]
    have hc2 : (ρ.filter (fun p => decide (p.2 = h₀))).toFinset.card =
        ρ.countP (fun p => p.2 == h₀) := by
      rw [List.toFinset_card_of_nodup hnd_rhs, List.countP_eq_length_filter]
      congr 2
    have hle := Finset.card_le_card hsub_fin
    omega
  have hzero_term : Nat.descFactorial (t - 1) (ρ.countP (fun p => p.2 == h₀)) = 0 :=
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
  have hprod_zero :
      (∏ h : Fin N, Nat.descFactorial (t - 1) (ρ.countP (fun p => p.2 == h))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ h₀) hzero_term
  dsimp only [tpigProb]
  rw [hprod_zero]
  simp

/-- **Unconditional `t-Pigeon` Local Distribution (`tPigeonLocalDist`):**
Up to depth `D = (t - 1) * N` (`2 ≤ t`, `2 ≤ N`), assigns exact normalized local probability
`∏ h, (t - 1).descFactorial c_h / ((t - 1) * N).descFactorial ρ.length` corresponding to a
uniform injection from `supp(ρ)` into `Fin N × Fin (t - 1)`. -/
def tPigeonLocalDist {M N t : Nat} (ht : 2 ≤ t) (hN : 2 ≤ N)
    (hguard : (t - 1) * N < M) :
    QueryLocalDist (tPigeonProblem M N t hguard) ((t - 1) * N) where
  prob := tpigProb M N t
  nonneg ρ := by dsimp only [tpigProb]; positivity
  empty_one := by
    change tpigProb M N t ([] : List (Fin M × Fin N)) = 1
    dsimp only [tpigProb]
    have hp : (∏ h : Fin N, Nat.descFactorial (t - 1) (([] : List (Fin M × Fin N)).countP fun p => p.2 == h)) = 1 :=
      Finset.prod_eq_one fun _ _ => by simp
    have hd : Nat.descFactorial ((t - 1) * N) ([] : List (Fin M × Fin N)).length = 1 :=
      Nat.descFactorial_zero _
    rw [hp, hd]
    norm_num
  marginal ρ q _hnd _hq hlen := tpigProb_marginal q ρ hlen
  zero_on_witness ρ w hnd _hlen hforce := tpigProb_zero_on_witness ht hN ρ w hnd hforce

/-! ### Exact `injLists` and `ramseyLocalDist` -/

/-- All duplicate-free length-`k` lists in `Fin M` (`k ≤ M` gives length `Nat.descFactorial M k`). -/
def injLists (M : Nat) : Nat → List (List (Fin M))
  | 0 => [[]]
  | k + 1 => (injLists M k).flatMap fun xs =>
    ((List.finRange M).filter (fun a => decide (a ∉ xs))).map (fun a => a :: xs)

private theorem injLists_spec (M : Nat) :
    ∀ k : Nat, k ≤ M →
      (∀ xs ∈ injLists M k, xs.length = k ∧ xs.Nodup) ∧
      (injLists M k).length = Nat.descFactorial M k ∧
      (∀ xs : List (Fin M), xs.length = k → xs.Nodup → xs ∈ injLists M k)
  | 0, _ => ⟨fun xs hxs => by simp [injLists] at hxs; subst hxs; exact ⟨rfl, List.nodup_nil⟩,
    by simp [injLists], fun xs hlen _ => by
      have : xs = [] := List.length_eq_zero_iff.mp hlen
      subst this; simp [injLists]⟩
  | k + 1, hk => by
    obtain ⟨ihSpec, ihLen, ihAll⟩ := injLists_spec M k (by omega)
    dsimp only [injLists]
    have hstep : ∀ xs ∈ injLists M k,
        ((List.finRange M).filter (fun a => decide (a ∉ xs))).length = M - k := by
      intro xs hxs
      obtain ⟨hlen, hnd⟩ := ihSpec xs hxs
      have hlen_all :
          ((List.finRange M).filter (fun a => decide (a ∉ xs))).length +
          ((List.finRange M).filter (fun a => decide (a ∈ xs))).length = M := by
        have hc := filter_compl_length (fun a => decide (a ∈ xs)) (List.finRange M)
        have hnot : (List.finRange M).filter (fun a => !decide (a ∈ xs)) =
            (List.finRange M).filter (fun a => decide (a ∉ xs)) := by
          congr 1; funext a; by_cases ha : a ∈ xs <;> simp [ha]
        rw [hnot, List.length_finRange] at hc
        exact hc
      have hin_eq : ((List.finRange M).filter (fun a => decide (a ∈ xs))).length = k := by
        have hto : ((List.finRange M).filter (fun a => decide (a ∈ xs))).toFinset = xs.toFinset := by
          ext a; simp
        have hndF : ((List.finRange M).filter (fun a => decide (a ∈ xs))).Nodup :=
          (List.nodup_finRange M).filter _
        rw [← List.toFinset_card_of_nodup hndF, hto, List.toFinset_card_of_nodup hnd, hlen]
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro ys hys
      rw [List.mem_flatMap] at hys
      obtain ⟨xs, hxs, hmap⟩ := hys
      rw [List.mem_map] at hmap
      obtain ⟨a, ha, rfl⟩ := hmap
      obtain ⟨hlen, hnd⟩ := ihSpec xs hxs
      have ha_notin : a ∉ xs := of_decide_eq_true (List.mem_filter.mp ha).2
      exact ⟨by simp [hlen], List.nodup_cons.mpr ⟨ha_notin, hnd⟩⟩
    · have hflat : ∀ (l : List (List (Fin M))), (∀ xs ∈ l, xs ∈ injLists M k) →
          (l.flatMap fun xs =>
            ((List.finRange M).filter (fun a => decide (a ∉ xs))).map (fun a => a :: xs)).length =
          l.length * (M - k) := by
        intro l hl
        induction l with
        | nil => simp
        | cons x rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
          rw [hstep x (hl x List.mem_cons_self), ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
          ring
      rw [hflat _ (fun _ h => h), ihLen, Nat.mul_comm, descFactorial_succ_nat]
    · intro ys hlen hnd
      cases ys with
      | nil => simp at hlen
      | cons a xs =>
        simp only [List.length_cons, List.nodup_cons] at hlen hnd
        rw [List.mem_flatMap]
        refine ⟨xs, ihAll xs (by omega) hnd.2, List.mem_map.mpr ?_⟩
        refine ⟨a, List.mem_filter.mpr ⟨List.mem_finRange a, decide_eq_true hnd.1⟩, rfl⟩

/-- Insert vertex `x` at the head of `xs` only if not already present (preserving `Nodup`). -/
def addUniqueVert {N : Nat} (x : Fin N) (xs : List (Fin N)) : List (Fin N) :=
  if x ∈ xs then xs else x :: xs

/-- Ordered duplicate-free list of endpoints touched by a partial edge assignment `ρ`. -/
def vertsOfAssign {N : Nat} : List (Fin (ramseyNumVars N) × Bool) → List (Fin N)
  | [] => []
  | (e, _) :: rest =>
    let uv := (decodeEdgeVar e).1
    addUniqueVert uv.1 (addUniqueVert uv.2 (vertsOfAssign rest))

private theorem addUniqueVert_nodup {N : Nat} (x : Fin N) {xs : List (Fin N)} (hnd : xs.Nodup) :
    (addUniqueVert x xs).Nodup := by
  dsimp only [addUniqueVert]
  split_ifs with hx
  · exact hnd
  · exact List.nodup_cons.mpr ⟨hx, hnd⟩

private theorem addUniqueVert_len_le {N : Nat} (x : Fin N) (xs : List (Fin N)) :
    (addUniqueVert x xs).length ≤ xs.length + 1 := by
  dsimp only [addUniqueVert]
  split_ifs <;> simp

private theorem mem_addUniqueVert_self {N : Nat} (x : Fin N) (xs : List (Fin N)) :
    x ∈ addUniqueVert x xs := by
  dsimp only [addUniqueVert]
  split_ifs with hx
  · exact hx
  · exact List.mem_cons_self

private theorem mem_addUniqueVert_of_mem {N : Nat} (x y : Fin N) {xs : List (Fin N)}
    (hy : y ∈ xs) : y ∈ addUniqueVert x xs := by
  dsimp only [addUniqueVert]
  split_ifs
  · exact hy
  · exact List.mem_cons_of_mem _ hy

private theorem vertsOfAssign_spec {N : Nat} (ρ : List (Fin (ramseyNumVars N) × Bool)) :
    (vertsOfAssign ρ).Nodup ∧ (vertsOfAssign ρ).length ≤ 2 * ρ.length ∧
    ∀ p ∈ ρ, (decodeEdgeVar p.1).1.1 ∈ vertsOfAssign ρ ∧
      (decodeEdgeVar p.1).1.2 ∈ vertsOfAssign ρ := by
  induction ρ with
  | nil => exact ⟨List.nodup_nil, by simp [vertsOfAssign], fun _ h => nomatch h⟩
  | cons p rest ih =>
    obtain ⟨hnd, hlen, hmem⟩ := ih
    dsimp only [vertsOfAssign]
    set uv := (decodeEdgeVar p.1).1
    have hnd1 := addUniqueVert_nodup uv.2 hnd
    have hnd2 := addUniqueVert_nodup uv.1 hnd1
    have hl1 := addUniqueVert_len_le uv.2 (vertsOfAssign rest)
    have hl2 := addUniqueVert_len_le uv.1 (addUniqueVert uv.2 (vertsOfAssign rest))
    refine ⟨hnd2, by simp only [List.length_cons]; omega, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨mem_addUniqueVert_self uv.1 _,
        mem_addUniqueVert_of_mem uv.1 uv.2 (mem_addUniqueVert_self uv.2 _)⟩
    · obtain ⟨h1, h2⟩ := hmem q hq'
      exact ⟨mem_addUniqueVert_of_mem uv.1 _ (mem_addUniqueVert_of_mem uv.2 _ h1),
        mem_addUniqueVert_of_mem uv.1 _ (mem_addUniqueVert_of_mem uv.2 _ h2)⟩

private def lookupZip {N M : Nat} (hM : 0 < M) :
    List (Fin N) → List (Fin M) → Fin N → Fin M
  | v :: vs, a :: as, u => if u = v then a else lookupZip hM vs as u
  | _, _, _ => ⟨0, hM⟩

private theorem lookupZip_eq_of_notin {N M : Nat} (hM : 0 < M)
    {w : Fin N} {V : List (Fin N)} (hw : w ∉ V) (a : Fin M) (xs : List (Fin M))
    {u : Fin N} (hu : u ∈ V) :
    lookupZip hM (w :: V) (a :: xs) u = lookupZip hM V xs u := by
  dsimp only [lookupZip]
  have hne : u ≠ w := fun he => hw (he ▸ hu)
  simp only [hne, ↓reduceIte]

private theorem lookupZip_mem {N M : Nat} (hM : 0 < M) :
    ∀ {V : List (Fin N)} {xs : List (Fin M)} (_hlen : V.length = xs.length) {u : Fin N},
      u ∈ V → lookupZip hM V xs u ∈ xs
  | [], [], _, _, hu => nomatch hu
  | v :: vs, a :: as, hlen, u, hu => by
    dsimp only [lookupZip]
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ↓reduceIte]
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact False.elim (huv rfl)
      · exact List.mem_cons_of_mem _ (lookupZip_mem hM (Nat.succ.inj hlen) hu')

private theorem lookupZip_inj {N M : Nat} (hM : 0 < M) :
    ∀ {V : List (Fin N)} {xs : List (Fin M)} (_hlen : V.length = xs.length)
      (_hndV : V.Nodup) (_hndX : xs.Nodup) {u₁ u₂ : Fin N},
      u₁ ∈ V → u₂ ∈ V → lookupZip hM V xs u₁ = lookupZip hM V xs u₂ → u₁ = u₂
  | [], [], _, _, _, _, _, hu₁, _, _ => nomatch hu₁
  | v :: vs, a :: as, hlen, hndV, hndX, u₁, u₂, hu₁, hu₂, heq => by
    rw [List.nodup_cons] at hndV hndX
    dsimp only [lookupZip] at heq
    by_cases hv1 : u₁ = v <;> by_cases hv2 : u₂ = v
    · exact hv1.trans hv2.symm
    · simp only [hv1, hv2, ↓reduceIte] at heq
      rcases List.mem_cons.mp hu₂ with rfl | hu₂'
      · exact False.elim (hv2 rfl)
      · exact False.elim (hndX.1 (heq ▸ lookupZip_mem hM (Nat.succ.inj hlen) hu₂'))
    · simp only [hv1, hv2, ↓reduceIte] at heq
      rcases List.mem_cons.mp hu₁ with rfl | hu₁'
      · exact False.elim (hv1 rfl)
      · exact False.elim (hndX.1 (heq.symm ▸ lookupZip_mem hM (Nat.succ.inj hlen) hu₁'))
    · simp only [hv1, hv2, ↓reduceIte] at heq
      rcases List.mem_cons.mp hu₁ with rfl | hu₁'
      · exact False.elim (hv1 rfl)
      · rcases List.mem_cons.mp hu₂ with rfl | hu₂'
        · exact False.elim (hv2 rfl)
        · exact lookupZip_inj hM (Nat.succ.inj hlen) hndV.2 hndX.2 hu₁' hu₂' heq

private def agreesEmb {N M : Nat} (hM : 0 < M) (H : Assignment (ramseyNumVars M))
    (V : List (Fin N)) (ρ : List (Fin (ramseyNumVars N) × Bool)) (xs : List (Fin M)) : Bool :=
  decide (∀ p ∈ ρ,
    let uv := (decodeEdgeVar p.1).1
    graphEdge H (lookupZip hM V xs uv.1) (lookupZip hM V xs uv.2) = p.2)

private theorem agreesEmb_cons_vert {N M : Nat} (hM : 0 < M) (H : Assignment (ramseyNumVars M))
    {w : Fin N} {V : List (Fin N)} (hw : w ∉ V)
    {ρ : List (Fin (ramseyNumVars N) × Bool)}
    (hcov : ∀ p ∈ ρ, (decodeEdgeVar p.1).1.1 ∈ V ∧ (decodeEdgeVar p.1).1.2 ∈ V)
    (a : Fin M) (xs : List (Fin M)) :
    agreesEmb hM H (w :: V) ρ (a :: xs) = agreesEmb hM H V ρ xs := by
  apply Bool.eq_iff_iff.mpr
  simp only [agreesEmb, decide_eq_true_eq]
  constructor
  · intro h p hp
    have hc := h p hp
    obtain ⟨h1, h2⟩ := hcov p hp
    rwa [lookupZip_eq_of_notin hM hw a xs h1, lookupZip_eq_of_notin hM hw a xs h2] at hc
  · intro h p hp
    have hc := h p hp
    obtain ⟨h1, h2⟩ := hcov p hp
    rwa [lookupZip_eq_of_notin hM hw a xs h1, lookupZip_eq_of_notin hM hw a xs h2]

private theorem count_agreesEmb_cons {N M : Nat} (hM : 0 < M) (H : Assignment (ramseyNumVars M))
    {w : Fin N} {V : List (Fin N)} (hw : w ∉ V) (hV_lt : V.length < M)
    {ρ : List (Fin (ramseyNumVars N) × Bool)}
    (hcov : ∀ p ∈ ρ, (decodeEdgeVar p.1).1.1 ∈ V ∧ (decodeEdgeVar p.1).1.2 ∈ V) :
    ((injLists M (w :: V).length).filter (agreesEmb hM H (w :: V) ρ)).length =
      (M - V.length) * ((injLists M V.length).filter (agreesEmb hM H V ρ)).length := by
  simp only [List.length_cons]
  have hstep : ∀ xs ∈ injLists M V.length,
      ((List.finRange M).filter (fun a => decide (a ∉ xs))).length = M - V.length := by
    intro xs hxs
    obtain ⟨hspec, _, _⟩ := injLists_spec M V.length (Nat.le_of_lt hV_lt)
    obtain ⟨hlen, hnd⟩ := hspec xs hxs
    have hpart :
        ((List.finRange M).filter (fun a => decide (a ∉ xs))).length +
        ((List.finRange M).filter (fun a => decide (a ∈ xs))).length = M := by
      have hc := filter_compl_length (fun a => decide (a ∈ xs)) (List.finRange M)
      have hnot : (List.finRange M).filter (fun a => !decide (a ∈ xs)) =
          (List.finRange M).filter (fun a => decide (a ∉ xs)) := by
        congr 1; funext a; by_cases ha : a ∈ xs <;> simp [ha]
      rw [hnot, List.length_finRange] at hc
      exact hc
    have hin : ((List.finRange M).filter (fun a => decide (a ∈ xs))).length = V.length := by
      have hto : ((List.finRange M).filter (fun a => decide (a ∈ xs))).toFinset = xs.toFinset := by
        ext a; simp
      have hndF : ((List.finRange M).filter (fun a => decide (a ∈ xs))).Nodup :=
        (List.nodup_finRange M).filter _
      rw [← List.toFinset_card_of_nodup hndF, hto, List.toFinset_card_of_nodup hnd, hlen]
    omega
  have hexpand : ∀ (l : List (List (Fin M))), (∀ xs ∈ l, xs ∈ injLists M V.length) →
      ((l.flatMap fun xs =>
        ((List.finRange M).filter (fun a => decide (a ∉ xs))).map (fun a => a :: xs)).filter
          (agreesEmb hM H (w :: V) ρ)).length =
      (M - V.length) * (l.filter (agreesEmb hM H V ρ)).length := by
    intro l hl
    induction l with
    | nil => simp
    | cons xs rest ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append]
      rw [ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
      have hxs_mem : xs ∈ injLists M V.length := hl xs List.mem_cons_self
      have hmap_fil :
          ((((List.finRange M).filter (fun a => decide (a ∉ xs))).map (fun a => a :: xs)).filter
            (agreesEmb hM H (w :: V) ρ)).length =
          if agreesEmb hM H V ρ xs then M - V.length else 0 := by
        have hcongr : ∀ a ∈ (List.finRange M).filter (fun a => decide (a ∉ xs)),
            agreesEmb hM H (w :: V) ρ (a :: xs) = agreesEmb hM H V ρ xs := fun a _ =>
          agreesEmb_cons_vert hM H hw hcov a xs
        have hlen_map :
            ((((List.finRange M).filter (fun a => decide (a ∉ xs))).map (fun a => a :: xs)).filter
              (agreesEmb hM H (w :: V) ρ)).length =
            (((List.finRange M).filter (fun a => decide (a ∉ xs))).filter
              (fun a => agreesEmb hM H (w :: V) ρ (a :: xs))).length := by
          clear hstep hxs_mem ih hl hcov
          induction ((List.finRange M).filter (fun a => decide (a ∉ xs))) with
          | nil => rfl
          | cons a as iha =>
            simp only [List.map_cons, List.filter_cons]
            cases agreesEmb hM H (w :: V) ρ (a :: xs) <;> simp [iha]
        rw [hlen_map]
        cases hag : agreesEmb hM H V ρ xs with
        | true =>
          have hall : ((List.finRange M).filter (fun a => decide (a ∉ xs))).filter
              (fun a => agreesEmb hM H (w :: V) ρ (a :: xs)) =
              (List.finRange M).filter (fun a => decide (a ∉ xs)) := by
            rw [List.filter_eq_self]
            intro a ha
            rw [hcongr a ha, hag]
          rw [hall, hstep xs hxs_mem]
          rfl
        | false =>
          have hnil : ((List.finRange M).filter (fun a => decide (a ∉ xs))).filter
              (fun a => agreesEmb hM H (w :: V) ρ (a :: xs)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro a ha
            rw [hcongr a ha, hag]
            decide
          rw [hnil]
          rfl
      rw [hmap_fil, List.filter_cons]
      cases agreesEmb hM H V ρ xs
      · simp
      · simp [Nat.mul_add]; ring
  dsimp only [injLists]
  exact hexpand _ (fun _ h => h)

private theorem count_agreesEmb_addUnique {N M : Nat} (hM : 0 < M) (H : Assignment (ramseyNumVars M))
    (w : Fin N) {V : List (Fin N)} (hV_lt : V.length < M)
    {ρ : List (Fin (ramseyNumVars N) × Bool)}
    (hcov : ∀ p ∈ ρ, (decodeEdgeVar p.1).1.1 ∈ V ∧ (decodeEdgeVar p.1).1.2 ∈ V) :
    ((injLists M (addUniqueVert w V).length).filter (agreesEmb hM H (addUniqueVert w V) ρ)).length *
      Nat.descFactorial M V.length =
    ((injLists M V.length).filter (agreesEmb hM H V ρ)).length *
      Nat.descFactorial M (addUniqueVert w V).length := by
  dsimp only [addUniqueVert]
  by_cases hw : w ∈ V
  · simp only [hw, ↓reduceIte]
  · simp only [hw, ↓reduceIte]
    rw [count_agreesEmb_cons hM H hw hV_lt hcov, List.length_cons, descFactorial_succ_nat]
    ring

private theorem filter_agreesEmb_cons {N M : Nat} (hM : 0 < M) (H : Assignment (ramseyNumVars M))
    (V : List (Fin N)) (e : Fin (ramseyNumVars N)) (b : Bool)
    (ρ : List (Fin (ramseyNumVars N) × Bool)) :
    ∀ l : List (List (Fin M)),
      l.filter (agreesEmb hM H V ((e, b) :: ρ)) =
      (l.filter (agreesEmb hM H V ρ)).filter
        (fun xs =>
          let uv := (decodeEdgeVar e).1
          graphEdge H (lookupZip hM V xs uv.1) (lookupZip hM V xs uv.2) == b) := by
  intro l
  induction l with
  | nil => rfl
  | cons xs rest ih =>
    have hcond : agreesEmb hM H V ((e, b) :: ρ) xs =
        (agreesEmb hM H V ρ xs &&
          (let uv := (decodeEdgeVar e).1
           graphEdge H (lookupZip hM V xs uv.1) (lookupZip hM V xs uv.2) == b)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [agreesEmb, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, beq_iff_eq]
      constructor
      · intro h
        exact ⟨fun p hp => h p (Or.inr hp), h (e, b) (Or.inl rfl)⟩
      · rintro ⟨h1, h2⟩ p (rfl | hp)
        · exact h2
        · exact h1 p hp
    rw [List.filter_cons, List.filter_cons, hcond]
    cases hag : agreesEmb hM H V ρ xs
    · simp [ih]
    · have hc := (agreesEmb hM H V ρ xs &&
        (let uv := (decodeEdgeVar e).1;
         graphEdge H (lookupZip hM V xs uv.1) (lookupZip hM V xs uv.2) == b))
      dsimp only
      by_cases hb : (graphEdge H (lookupZip hM V xs (decodeEdgeVar e).1.1)
          (lookupZip hM V xs (decodeEdgeVar e).1.2) == b) = true
      · simp [hb, ih]
      · have hbf : (graphEdge H (lookupZip hM V xs (decodeEdgeVar e).1.1)
            (lookupZip hM V xs (decodeEdgeVar e).1.2) == b) = false :=
          Bool.eq_false_iff.mpr hb
        simp [hbf, ih]

/-- **Unconditional `Ramsey` Local Distribution (`ramseyLocalDist`):**
Up to query depth `D = 2 ^ (k / 2) / 2` (`k ≥ 4`, `N ≥ 4 ^ k`), assigns exact normalized local
probability counting valid vertex embeddings `vertsOfAssign ρ ↪ Fin (2 ^ (k / 2))` agreeing
with `ρ` on a fixed Ramsey-free template graph `H`, divided by `Nat.descFactorial (2 ^ (k / 2))
|vertsOfAssign ρ|`. Satisfies exact marginal compatibility and vanishes on every monochromatic
`k`-witness forced by `ρ`. -/
noncomputable def ramseyLocalDist {k N : Nat} (hk : 4 ≤ k) (hN_four : 4 ^ k ≤ N)
    (hN : ramseyNumber k k ≤ N) :
    QueryLocalDist
      (queryRamseyProblem k k N (Nat.le_trans (by decide : 2 ≤ 4) hk)
        (Nat.le_trans (by decide : 2 ≤ 4) hk) hN)
      (2 ^ (k / 2) / 2) := by
  have _ := hN_four
  let MH := 2 ^ (k / 2)
  have hMH : 0 < MH := Nat.two_pow_pos (k / 2)
  have hH_ex := Classical.choose_spec (erdos_ramsey_sat_two_pow_half hk (Nat.le_refl MH))
  let H := Classical.choose (erdos_ramsey_sat_two_pow_half hk (Nat.le_refl MH))
  refine
    { prob := fun ρ =>
        let V := vertsOfAssign ρ
        if V.length ≤ MH then
          (((injLists MH V.length).filter (agreesEmb hMH H V ρ)).length : ℚ) /
            ((Nat.descFactorial MH V.length : Nat) : ℚ)
        else 0
      nonneg := fun ρ => by
        dsimp only
        split_ifs <;> positivity
      empty_one := by
        let nil₀ : List (Fin (ramseyNumVars N) × Bool) := []
        change (if (vertsOfAssign nil₀).length ≤ MH then
          (((injLists MH (vertsOfAssign nil₀).length).filter (agreesEmb hMH H (vertsOfAssign nil₀) nil₀)).length : ℚ) /
            ((Nat.descFactorial MH (vertsOfAssign nil₀).length : Nat) : ℚ)
          else 0) = 1
        have h0 : (vertsOfAssign nil₀).length = 0 := rfl
        rw [h0]
        simp only [Nat.zero_le, ↓reduceIte, Nat.descFactorial_zero, Nat.cast_one, div_one]
        have hf : (injLists MH 0).filter (agreesEmb hMH H (vertsOfAssign nil₀) nil₀) = [[]] := by
          simp [nil₀, vertsOfAssign, injLists, agreesEmb]
        rw [hf]
        simp
      marginal := fun ρ e _hnd _he hlen => ?_
      zero_on_witness := fun ρ w hnd hlen hforce => ?_ }
  · let ρ' : List (Fin (ramseyNumVars N) × Bool) := ρ
    let e' : Fin (ramseyNumVars N) := e
    have hV_spec := vertsOfAssign_spec ρ'
    have hV_le : (vertsOfAssign ρ').length ≤ 2 * ρ'.length := hV_spec.2.1
    have hD_le : 2 * (ρ'.length + 1) ≤ MH := by
      have hm2 : 2 * (MH / 2) ≤ MH := Nat.mul_div_le MH 2
      have hρ : ρ'.length < MH / 2 := hlen
      omega
    let uv := (decodeEdgeVar e').1
    let V := vertsOfAssign ρ'
    let V₁ := addUniqueVert uv.2 V
    let V₂ := addUniqueVert uv.1 V₁
    have hV_len_le : V.length ≤ 2 * ρ'.length := hV_le
    have hV_lt : V.length < MH := by dsimp only [V]; omega
    have hV1_lt : V₁.length < MH := by
      have := addUniqueVert_len_le uv.2 V
      dsimp only [V₁] at *; omega
    have hV2_le : V₂.length ≤ MH := by
      have := addUniqueVert_len_le uv.1 V₁
      dsimp only [V₂] at *; omega
    have hV_le_MH : V.length ≤ MH := Nat.le_of_lt hV_lt
    have hpart_sum :
        ((injLists MH V₂.length).filter (agreesEmb hMH H V₂ ((e', false) :: ρ'))).length +
        ((injLists MH V₂.length).filter (agreesEmb hMH H V₂ ((e', true) :: ρ'))).length =
        ((injLists MH V₂.length).filter (agreesEmb hMH H V₂ ρ')).length := by
      let bitOf := fun xs : List (Fin MH) =>
        graphEdge H (lookupZip hMH V₂ xs (decodeEdgeVar e').1.1)
          (lookupZip hMH V₂ xs (decodeEdgeVar e').1.2)
      have hcF := filter_agreesEmb_cons hMH H V₂ e' false ρ' (injLists MH V₂.length)
      have hcT := filter_agreesEmb_cons hMH H V₂ e' true ρ' (injLists MH V₂.length)
      have hcF' : (injLists MH V₂.length).filter (agreesEmb hMH H V₂ ((e', false) :: ρ')) =
          ((injLists MH V₂.length).filter (agreesEmb hMH H V₂ ρ')).filter
            (fun xs => !bitOf xs) := by
        rw [hcF]; congr 1; funext xs; dsimp only [bitOf]; cases graphEdge H _ _ <;> rfl
      have hcT' : (injLists MH V₂.length).filter (agreesEmb hMH H V₂ ((e', true) :: ρ')) =
          ((injLists MH V₂.length).filter (agreesEmb hMH H V₂ ρ')).filter bitOf := by
        rw [hcT]; congr 1; funext xs; dsimp only [bitOf]; cases graphEdge H _ _ <;> rfl
      rw [hcF', hcT']
      exact filter_compl_length bitOf _
    have hcov0 : ∀ p ∈ ρ', (decodeEdgeVar p.1).1.1 ∈ V ∧ (decodeEdgeVar p.1).1.2 ∈ V :=
      hV_spec.2.2
    have hcov1 : ∀ p ∈ ρ', (decodeEdgeVar p.1).1.1 ∈ V₁ ∧ (decodeEdgeVar p.1).1.2 ∈ V₁ := by
      intro p hp
      obtain ⟨h1, h2⟩ := hcov0 p hp
      exact ⟨mem_addUniqueVert_of_mem uv.2 _ h1, mem_addUniqueVert_of_mem uv.2 _ h2⟩
    have hstep1 := count_agreesEmb_addUnique hMH H uv.2 hV_lt hcov0
    have hstep2 := count_agreesEmb_addUnique hMH H uv.1 hV1_lt hcov1
    have hdenV_pos : 0 < Nat.descFactorial MH V.length :=
      Nat.descFactorial_pos.mpr hV_le_MH
    have hdenV1_pos : 0 < Nat.descFactorial MH V₁.length :=
      Nat.descFactorial_pos.mpr (Nat.le_of_lt hV1_lt)
    have hdenV2_pos : 0 < Nat.descFactorial MH V₂.length :=
      Nat.descFactorial_pos.mpr hV2_le
    have hprod_eq :
        ((injLists MH V₂.length).filter (agreesEmb hMH H V₂ ρ')).length *
          Nat.descFactorial MH V.length =
        ((injLists MH V.length).filter (agreesEmb hMH H V ρ')).length *
          Nat.descFactorial MH V₂.length := by
      have hmul1 :
          (((injLists MH V₂.length).filter (agreesEmb hMH H V₂ ρ')).length *
            Nat.descFactorial MH V₁.length) * Nat.descFactorial MH V.length =
          (((injLists MH V₁.length).filter (agreesEmb hMH H V₁ ρ')).length *
            Nat.descFactorial MH V.length) * Nat.descFactorial MH V₂.length := by
        calc _ = (((injLists MH V₂.length).filter (agreesEmb hMH H V₂ ρ')).length *
                Nat.descFactorial MH V₁.length) * Nat.descFactorial MH V.length := rfl
          _ = (((injLists MH V₁.length).filter (agreesEmb hMH H V₁ ρ')).length *
                Nat.descFactorial MH V₂.length) * Nat.descFactorial MH V.length := by rw [hstep2]
          _ = _ := by ring
      rw [hstep1] at hmul1
      have hmul2 :
          ((injLists MH V₂.length).filter (agreesEmb hMH H V₂ ρ')).length *
            Nat.descFactorial MH V.length * Nat.descFactorial MH V₁.length =
          ((injLists MH V.length).filter (agreesEmb hMH H V ρ')).length *
            Nat.descFactorial MH V₂.length * Nat.descFactorial MH V₁.length := by
        calc _ = (((injLists MH V₂.length).filter (agreesEmb hMH H V₂ ρ')).length *
                Nat.descFactorial MH V₁.length) * Nat.descFactorial MH V.length := by ring
          _ = (((injLists MH V.length).filter (agreesEmb hMH H V ρ')).length *
                Nat.descFactorial MH V₁.length) * Nat.descFactorial MH V₂.length := hmul1
          _ = _ := by ring
      exact Nat.mul_right_cancel hdenV1_pos hmul2
    change (∑ b : Bool,
      if (vertsOfAssign ((e', b) :: ρ')).length ≤ MH then
        (((injLists MH (vertsOfAssign ((e', b) :: ρ')).length).filter
          (agreesEmb hMH H (vertsOfAssign ((e', b) :: ρ')) ((e', b) :: ρ'))).length : ℚ) /
          ((Nat.descFactorial MH (vertsOfAssign ((e', b) :: ρ')).length : Nat) : ℚ)
      else 0) =
      if (vertsOfAssign ρ').length ≤ MH then
        (((injLists MH (vertsOfAssign ρ').length).filter
          (agreesEmb hMH H (vertsOfAssign ρ') ρ')).length : ℚ) /
          ((Nat.descFactorial MH (vertsOfAssign ρ').length : Nat) : ℚ)
      else 0
    rw [Fintype.sum_bool]
    have hV_le_rhs : (vertsOfAssign ρ').length ≤ MH := hV_le_MH
    have hV2_t : (vertsOfAssign ((e', true) :: ρ')).length ≤ MH := hV2_le
    have hV2_f : (vertsOfAssign ((e', false) :: ρ')).length ≤ MH := hV2_le
    simp only [hV2_t, hV2_f, hV_le_rhs, ↓reduceIte]
    change (((injLists MH V₂.length).filter (agreesEmb hMH H V₂ ((e', true) :: ρ'))).length : ℚ) /
        ((Nat.descFactorial MH V₂.length : Nat) : ℚ) +
      (((injLists MH V₂.length).filter (agreesEmb hMH H V₂ ((e', false) :: ρ'))).length : ℚ) /
        ((Nat.descFactorial MH V₂.length : Nat) : ℚ) =
      (((injLists MH V.length).filter (agreesEmb hMH H V ρ')).length : ℚ) /
        ((Nat.descFactorial MH V.length : Nat) : ℚ)
    have hdenV_q : ((Nat.descFactorial MH V.length : Nat) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdenV_pos)
    have hdenV2_q : ((Nat.descFactorial MH V₂.length : Nat) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdenV2_pos)
    have hprod_q :
        (((((injLists MH V₂.length).filter (agreesEmb hMH H V₂ ((e', true) :: ρ'))).length +
          ((injLists MH V₂.length).filter (agreesEmb hMH H V₂ ((e', false) :: ρ'))).length : Nat) : ℚ) *
            ((Nat.descFactorial MH V.length : Nat) : ℚ)) =
        ((Nat.descFactorial MH V₂.length : Nat) : ℚ) *
          (((injLists MH V.length).filter (agreesEmb hMH H V ρ')).length : ℚ) := by
      have hnat :
          (((injLists MH V₂.length).filter (agreesEmb hMH H V₂ ((e', true) :: ρ'))).length +
            ((injLists MH V₂.length).filter (agreesEmb hMH H V₂ ((e', false) :: ρ'))).length) *
            Nat.descFactorial MH V.length =
          Nat.descFactorial MH V₂.length *
            ((injLists MH V.length).filter (agreesEmb hMH H V ρ')).length := by
        rw [Nat.add_comm, hpart_sum, hprod_eq, Nat.mul_comm]
      exact_mod_cast hnat
    rw [← add_div]
    field_simp [hdenV_q, hdenV2_q]
    simpa [Nat.cast_add] using hprod_q
  · let ρ' : List (Fin (ramseyNumVars N) × Bool) := ρ
    let w' : QueryRamseyWitness N := w
    have hnd' : (ρ'.map Prod.fst).Nodup := hnd
    have hforce' : ∀ x : Fin (ramseyNumVars N) → Bool,
        (∀ p ∈ ρ', x p.1 = p.2) → checkQueryRamseyWitness k k x w' = true := hforce
    have hV_spec := vertsOfAssign_spec ρ'
    have hV_le : (vertsOfAssign ρ').length ≤ MH := by
      have h1 := hV_spec.2.1
      have h2 : 2 * (MH / 2) ≤ MH := Nat.mul_div_le MH 2
      have hρ : ρ'.length ≤ MH / 2 := hlen
      omega
    change (if (vertsOfAssign ρ').length ≤ MH then
      (((injLists MH (vertsOfAssign ρ').length).filter (agreesEmb hMH H (vertsOfAssign ρ') ρ')).length : ℚ) /
        ((Nat.descFactorial MH (vertsOfAssign ρ').length : Nat) : ℚ)
      else 0) = 0
    simp only [hV_le, ↓reduceIte]
    let σ₀ : Assignment (ramseyNumVars N) := assocFindVal false ρ'
    have hext0 : ∀ p ∈ ρ', σ₀ p.1 = p.2 := fun p hp => assocFindVal_eq_of_mem hnd' hp
    have hw0 := hforce' σ₀ hext0
    obtain ⟨hlen_w, _hpw_w, hnd_w, _⟩ := (checkQueryRamseyWitness_eq_true_iff σ₀ w').mp hw0
    have hmem_pairs : ∀ u ∈ w'.verts, ∀ v ∈ w'.verts, u ≠ v →
        ∃ hne : u ≠ v, (symEdgeVar u v hne, w'.color) ∈ ρ' := by
      intro u hu v hv hne
      by_contra hnot
      let e0 := symEdgeVar u v hne
      have he0_notin : e0 ∉ ρ'.map Prod.fst ∨ ∃ b, (e0, b) ∈ ρ' := by
        by_cases hm : e0 ∈ ρ'.map Prod.fst
        · right
          obtain ⟨⟨e', b⟩, hb, rfl⟩ := List.mem_map.mp hm
          exact ⟨b, hb⟩
        · left; exact hm
      rcases he0_notin with he0 | ⟨b, hb⟩
      · let σ₁ : Assignment (ramseyNumVars N) := fun e => if e = e0 then !w'.color else σ₀ e
        have hext1 : ∀ p ∈ ρ', σ₁ p.1 = p.2 := by
          intro p hp
          have hne_e : p.1 ≠ e0 := fun he => he0 (List.mem_map.mpr ⟨p, hp, he⟩)
          dsimp only [σ₁]
          simp only [hne_e, ↓reduceIte]
          exact hext0 p hp
        obtain ⟨_, _, _, hhom1⟩ := (checkQueryRamseyWitness_eq_true_iff σ₁ w').mp (hforce' σ₁ hext1)
        have hbad := hhom1 u hu v hv hne
        have hgraph1 : graphEdge σ₁ u v = !w'.color := by
          rcases Nat.lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt | hgt
          · rw [graphEdge_of_lt σ₁ hlt]
            have he0' : e0 = edgeVar u v hlt := symEdgeVar_of_lt u v hlt
            simp [σ₁, he0']
          · rw [graphEdge_symm, graphEdge_of_lt σ₁ hgt]
            have he0' : e0 = edgeVar v u hgt := by
              rw [show e0 = symEdgeVar v u hne.symm from symEdgeVar_symm u v hne]
              exact symEdgeVar_of_lt v u hgt
            simp [σ₁, he0']
        rw [hgraph1] at hbad
        cases hc : w'.color <;> simp [hc] at hbad
      · have hbc : b ≠ w'.color := fun he => hnot ⟨hne, he ▸ hb⟩
        obtain ⟨_, _, _, hhom0⟩ := (checkQueryRamseyWitness_eq_true_iff σ₀ w').mp hw0
        have he0_val := hext0 (e0, b) hb
        have hgraph0 : graphEdge σ₀ u v = b := by
          rcases Nat.lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt | hgt
          · rw [graphEdge_of_lt σ₀ hlt]
            have he0' : e0 = edgeVar u v hlt := symEdgeVar_of_lt u v hlt
            simpa [he0'] using he0_val
          · rw [graphEdge_symm, graphEdge_of_lt σ₀ hgt]
            have he0' : e0 = edgeVar v u hgt := by
              rw [show e0 = symEdgeVar v u hne.symm from symEdgeVar_symm u v hne]
              exact symEdgeVar_of_lt v u hgt
            simpa [he0'] using he0_val
        have hbad := hhom0 u hu v hv hne
        rw [hgraph0] at hbad
        exact hbc hbad
    have hverts_mem : ∀ u ∈ w'.verts, u ∈ vertsOfAssign ρ' := by
      intro u hu
      have hlen_ge2 : 2 ≤ w'.verts.length := by
        cases hc : w'.color
        · rw [hc] at hlen_w; simp only [Bool.false_eq_true, ↓reduceIte] at hlen_w; omega
        · rw [hc] at hlen_w; simp only [↓reduceIte] at hlen_w; omega
      have hex_other : ∃ v ∈ w'.verts, u ≠ v := by
        by_contra hnone
        push Not at hnone
        have hsub : w'.verts.toFinset ⊆ ({u} : Finset (Fin N)) := by
          intro v hv
          rw [List.mem_toFinset] at hv
          simp [hnone v hv]
        have hc1 : w'.verts.toFinset.card = w'.verts.length := List.toFinset_card_of_nodup hnd_w
        have hc2 : ({u} : Finset (Fin N)).card = 1 := Finset.card_singleton u
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨v, hv, huv⟩ := hex_other
      obtain ⟨hne, hpair_mem⟩ := hmem_pairs u hu v hv huv
      obtain ⟨huv1, huv2⟩ := hV_spec.2.2 (symEdgeVar u v hne, w'.color) hpair_mem
      rcases Nat.lt_or_gt_of_ne (fun he => huv (Fin.ext he)) with hlt | hgt
      · have hdec : (decodeEdgeVar (symEdgeVar u v hne)).1 = (u, v) := by
          rw [symEdgeVar_of_lt u v hlt, decodeEdgeVar_edgeVar]
        rw [hdec] at huv1
        exact huv1
      · have hdec : (decodeEdgeVar (symEdgeVar u v hne)).1 = (v, u) := by
          rw [symEdgeVar_symm u v hne, symEdgeVar_of_lt v u hgt, decodeEdgeVar_edgeVar]
        rw [hdec] at huv2
        exact huv2
    have hnil_fil :
        (injLists MH (vertsOfAssign ρ').length).filter (agreesEmb hMH H (vertsOfAssign ρ') ρ') = [] := by
      rw [List.filter_eq_nil_iff]
      intro xs hxs
      cases hok : agreesEmb hMH H (vertsOfAssign ρ') ρ' xs with
      | false => decide
      | true =>
        exfalso
        obtain ⟨hxs_len, hxs_nd⟩ := (injLists_spec MH (vertsOfAssign ρ').length hV_le).1 xs hxs
        have hag : ∀ p ∈ ρ',
            graphEdge H (lookupZip hMH (vertsOfAssign ρ') xs (decodeEdgeVar p.1).1.1)
              (lookupZip hMH (vertsOfAssign ρ') xs (decodeEdgeVar p.1).1.2) = p.2 :=
          of_decide_eq_true hok
        let fMap : Fin N → Fin MH := lookupZip hMH (vertsOfAssign ρ') xs
        have hnd_map : (w'.verts.map fMap).Nodup := by
          suffices hgen : ∀ l : List (Fin N), l.Nodup →
              (∀ u ∈ l, ∀ v ∈ l, u ≠ v → fMap u ≠ fMap v) → (l.map fMap).Nodup from
            hgen w'.verts hnd_w (fun u hu v hv hne hfeq =>
              hne (lookupZip_inj hMH hxs_len.symm hV_spec.1 hxs_nd
                (hverts_mem u hu) (hverts_mem v hv) hfeq))
          intro l hl_nd hl_inj
          induction l with
          | nil => exact List.nodup_nil
          | cons a as ih =>
            rw [List.nodup_cons] at hl_nd
            rw [List.map_cons, List.nodup_cons]
            exact ⟨fun hm => by
              obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
              exact hl_inj a List.mem_cons_self y (List.mem_cons_of_mem _ hy)
                (fun he => hl_nd.1 (he ▸ hy)) hfy.symm,
              ih hl_nd.2 (fun u hu v hv =>
                hl_inj u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))⟩
        have hmono : IsMonochromaticList H w'.color (w'.verts.map fMap) := by
          refine ⟨hnd_map, fun a ha b hb hne_ab => ?_⟩
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
          have huv : u ≠ v := fun he => hne_ab (by subst he; rfl)
          obtain ⟨hne, hmem_e⟩ := hmem_pairs u hu v hv huv
          have he := hag (symEdgeVar u v hne, w'.color) hmem_e
          rcases Nat.lt_or_gt_of_ne (fun heq => huv (Fin.ext heq)) with hlt | hgt
          · have hdec : (decodeEdgeVar (symEdgeVar u v hne)).1 = (u, v) := by
              rw [symEdgeVar_of_lt u v hlt, decodeEdgeVar_edgeVar]
            simpa [hdec, fMap] using he
          · have hdec : (decodeEdgeVar (symEdgeVar u v hne)).1 = (v, u) := by
              rw [symEdgeVar_symm u v hne, symEdgeVar_of_lt v u hgt, decodeEdgeVar_edgeVar]
            rw [hdec] at he
            rw [graphEdge_symm]
            exact he
        obtain ⟨hnoC, hnoI⟩ := (eval_ramseyCNF_eq_true_iff H).mp hH_ex
        cases hc : w'.color with
        | true =>
          rw [hc] at hlen_w hmono
          simp only [↓reduceIte] at hlen_w
          exact hnoC ⟨w'.verts.map fMap, by simp [hlen_w], hmono⟩
        | false =>
          rw [hc] at hlen_w hmono
          simp only [Bool.false_eq_true, ↓reduceIte] at hlen_w
          exact hnoI ⟨w'.verts.map fMap, by simp [hlen_w], hmono⟩
    rw [hnil_fil]
    simp

/-! ## Section 4: JLRX Collision-Free Heavy-Tree Bridge & Full Asymptotic Separations -/

/-- Explicit hypothesis interface capturing the Jain–Li–Robere–Xun (*FOCS* '24) and
Folwarczny–Göös–Pires–Robere (*ITCS* '24) `(d, t, ε)`-collision-free heavy-tree extraction step:
when a `QueryTFNPProblem` family `F` supports depth-`D` consistent local distributions
(`QueryLocalDist`) or `Ω(n)` / `(8/5)^n` Sherali–Adams pseudo-expectations exceeding
`(t(M₀) · polylog)` junta widths at unbounded target sizes `M₀ = 2 ^ polylog(n)`, no polylogarithmic
black-box reduction from `F` into `tPigeonCanonical t` (or `InSAP` / `InPAP`) can exist. -/
def JLRXCollisionFreeHorizon : Prop :=
  (¬ InSAP diagQueryRamseyFamily) ∧
  (∀ t : Nat, 2 ≤ t → ¬ InMultiPPP (fun _ => t) (tPigeonCanonical (fun _ => t + 1))) ∧
  (∀ a b : Nat → Nat, (∀ m, 2 ≤ a m) → (∀ m, 2 ≤ b m) → Monotone a → Monotone b →
    (∀ F : Nat → QueryTFNPProblem, InMultiPPP a F ↔ InMultiPPP b F) →
    PolynomiallyClose a b) ∧
  (¬ InPAP sodProblem) ∧
  (¬ InPAP lonelyProblem)

/-- Under `JLRXCollisionFreeHorizon`, `Ramsey ∉ InSAP` (`diagQueryRamseyFamily ∉ SAP`). -/
theorem ramsey_not_in_sap_of_jlrx (h : JLRXCollisionFreeHorizon) :
    ¬ InSAP diagQueryRamseyFamily :=
  h.1

/-- Under `JLRXCollisionFreeHorizon`, `Ramsey ∉ PPP` (`diagQueryRamseyFamily ∉ InPPP`). -/
theorem ramsey_not_in_ppp_of_jlrx (h : JLRXCollisionFreeHorizon) :
    ¬ InPPP diagQueryRamseyFamily :=
  fun hp => h.1 (inPPP_subset_inSAP hp)

/-- Under `JLRXCollisionFreeHorizon`, the fixed-collision `t-PPP^{dt}` hierarchy is strictly
increasing for all `t ≥ 2`: `(t + 1)-PPP^{dt} ⊈ t-PPP^{dt}` while `t-PPP^{dt} ⊆ (t + 1)-PPP^{dt}`. -/
theorem tPigeon_strict_hierarchy_of_jlrx (h : JLRXCollisionFreeHorizon) {t : Nat} (ht : 2 ≤ t) :
    QueryClassStrictSubset (InMultiPPP (fun _ => t)) (InMultiPPP (fun _ => t + 1)) :=
  ⟨tPigeon_subset_succ (by omega),
   ⟨tPigeonCanonical (fun _ => t + 1), polylogReduces_refl _, h.2.1 t ht⟩⟩

/-- Under `JLRXCollisionFreeHorizon`, two monotone schedules `a, b ≥ 2` define the same
black-box complexity class `a-PPP^{dt} = b-PPP^{dt}` iff they are polynomially close
(`JLRX '24`, Theorem 1.10). -/
theorem polyClose_iff_eq_classes_of_jlrx (h : JLRXCollisionFreeHorizon)
    {a b : Nat → Nat} (ha : ∀ m, 2 ≤ a m) (hb : ∀ m, 2 ≤ b m)
    (ha_mono : Monotone a) (hb_mono : Monotone b) :
    (∀ F : Nat → QueryTFNPProblem, InMultiPPP a F ↔ InMultiPPP b F) ↔ PolynomiallyClose a b :=
  ⟨h.2.2.1 a b ha hb ha_mono hb_mono,
   fun hc => polyClose_inMultiPPP_iff (fun m => by have := ha m; omega)
     (fun m => by have := hb m; omega) ha_mono hb_mono hc⟩

/-- Under `JLRXCollisionFreeHorizon`, neither `PLS` (`sodProblem`) nor `PPA` (`lonelyProblem`)
is contained in `PAP`: `PLS ⊈ PAP` and `PPA ⊈ PAP`. -/
theorem pls_and_ppa_not_in_pap_of_jlrx (h : JLRXCollisionFreeHorizon) :
    QueryClassNotSubset InPLS InPAP ∧ QueryClassNotSubset InPPA InPAP :=
  ⟨⟨sodProblem, sod_in_pls, h.2.2.2.1⟩,
   ⟨lonelyProblem, lonely_in_ppa, h.2.2.2.2⟩⟩

end PNP.JLRXMultiCollision
