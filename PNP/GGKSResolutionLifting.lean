/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/
import PNP.RectangleDAGCore
import PNP.TreeCPVsDAGCP

/-!
# GGKS DAG-Like Communication Lifting: Resolution Width to Rectangle-DAG Size

Formalizes the DAG-like communication lifting theorem of Garg, Göös, Kamath, and Sokolov
(*STOC 2018* / *JACM* 67(6), 2020: *Monotone Circuit Lower Bounds from Resolution*) in a
completely finite, choice-free (`[propext, Quot.sound]`, zero `MeasureTheory`) framework built
directly over `PNP.RectangleDAGCore`, `PNP.TreeCPDensityCore`, and `PNP.TreeCPVsDAGCP`:

1. **`Index_m` Gadget & Lifted CNF Search Problem (`indexGadget`, `indAssign`, `liftedSearchCNF`):**
   - Defines `indexGadget m x y := y x`, the lifted assignment `indAssign x y v := y v (x v)`, and
     the two-party search relation `liftedSearchCNF F m x y c ↔ c ∈ F ∧ c.eval (indAssign x y) = false`.
2. **Blockwise Density-Restoring Partition & Bob Fiber Cleanup:**
   - Constructs computable canonical `(I, α, ρ)` enumeration `canonicalTriples` of cardinality
     `≤ (2 * (N + 1) * m) ^ d`, greedy `M`-density Alice carving `aliceCarve` producing pieces with
     `|I| < d` and residual error `|X_err| * M ^ d ≤ m ^ N`, and Bob fiber cleanup `bobCleanup`
     removing thin fibers (`|B_u ∩ Y ∩ yFiber| * 2 ^ (2 * t) < |yFiber|`) with bounded error.
   - Executes a reverse-topological sweep `sweepSuffix` across all `S = D.size` nodes of a
     `RectDAG` solving `liftedSearchCNF F (M ^ 5)`, maintaining monotone shrinking universes
     `X_in(u) ⊆ X_out(v)`, `Y_in(u) ⊆ Y_out(v)` for every descendant `v > u`, and certifying that
     the root piece `(∅, X_in(0))` is `M`-dense and active whenever `4 * D.size ≤ M ^ d`.
3. **Width-Bounded `DAGRes` Simulation & GGKS Master Lifting Theorem:**
   - Combines `realProtocol_projection_lemma` (`PNP.TreeCPVsDAGCP`) with a constructive
     width-bounded binary-resolution tree builder `widthTreeBuild` to derive every active node
     clause `assignClause P.I ρ` in reverse topological order with every clause having width
     `≤ 3 * d` (`ggks_rectDAG_width_simulation`).
   - Deduces `ggks_rectDAG_size_lb_from_res_width` and `ggks_rectDAG_size_lb_from_res_width_div3`:
     any CNF `F` requiring `DAGRes` refutation width `> w` forces every `RectDAG` solving
     `liftedSearchCNF F (M ^ 5)` to have size `> M ^ (w / 3) / 4`.

## References

- Ankit Garg, Mika Göös, Pritish Kamath, and Dmitry Sokolov (2018 / 2020), *Monotone circuit
  lower bounds from resolution*, STOC 2018 / JACM 67(6), Article 34.
- Dmitry Sokolov (2017), *Dag-like communication and its applications*, CSR 2017, LNCS 10304,
  294–307.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GGKSResolutionLifting

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.RectangleDAGCore
open PNP.TreeCPDensityCore
open PNP.TreeCPVsDAGCP

/-! ## Section 1: The `Index_m` Gadget & Lifted CNF Search Relation -/

/-- The `m`-pointer indexing gadget `Index_m : Fin m → (Fin m → Bool) → Bool`, evaluating Bob's
truth table `y` at Alice's pointer `x`. -/
def indexGadget (m : Nat) (x : Fin m) (y : Fin m → Bool) : Bool :=
  y x

/-- Coordinatewise `Index_m`-lifted Boolean assignment `indAssign x y : Assignment N` defined by
`(indAssign x y) v = indexGadget m (x v) (y v) = y v (x v)`. -/
def indAssign {N m : Nat} (x : XDom N m) (y : YDom N m) : Assignment N :=
  fun v => indexGadget m (x v) (y v)

/-- The `Index_m`-lifted CNF search problem `liftedSearchCNF F m`: given Alice's pointer tuple
`x : XDom N m` and Bob's truth-table tuple `y : YDom N m`, output a clause `c ∈ F` falsified by
the lifted assignment `indAssign x y`. -/
def liftedSearchCNF {N : Nat} (F : CNF N) (m : Nat) :
    XDom N m → YDom N m → Clause N → Prop :=
  fun x y c => c ∈ F ∧ c.eval (indAssign x y) = false

/-- Totality of `liftedSearchCNF F m` whenever `F` is unsatisfiable. -/
theorem liftedSearchCNF_total {N m : Nat} {F : CNF N} (hU : F.Unsatisfiable)
    (x : XDom N m) (y : YDom N m) :
    ∃ c : Clause N, liftedSearchCNF F m x y c := by
  have hev : F.eval (indAssign x y) = false := hU (indAssign x y)
  have hnot : ¬ (∀ c ∈ F, c.eval (indAssign x y) = true) := by
    intro hall
    have htrue : F.eval (indAssign x y) = true := (CNF.eval_eq_true_iff F _).mpr hall
    rw [htrue] at hev
    cases hev
  have hfind : ∃ c ∈ F, c.eval (indAssign x y) = false := by
    cases h : F.find? (fun c => !(c.eval (indAssign x y))) with
    | none =>
        exfalso
        apply hnot
        intro c hc
        have hf := List.find?_eq_none.mp h c hc
        cases hce : c.eval (indAssign x y) with
        | true => rfl
        | false => simp [hce] at hf
    | some c =>
        have hmem := List.mem_of_find?_eq_some h
        have hp := List.find?_some h
        cases hce : c.eval (indAssign x y) with
        | false => exact ⟨c, hmem, hce⟩
        | true => simp [hce] at hp
  obtain ⟨c, hcF, hce⟩ := hfind
  exact ⟨c, hcF, hce⟩

/-! ## Section 2: Elementary Parameter Arithmetic, List Dedup, & Canonical `(I, α, ρ)` Enumeration -/

private theorem sq_succ_le_two_pow : ∀ k : Nat, 6 ≤ k → (k + 1) ^ 2 ≤ 2 ^ k
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, h => by omega
  | 6, _ => by decide
  | k + 7, _ => by
      have ih := sq_succ_le_two_pow (k + 6) (by omega)
      have hsq : (k + 8) ^ 2 ≤ 2 * (k + 7) ^ 2 := by
        have h1 : (k + 8) ^ 2 = (k + 7) ^ 2 + 2 * (k + 7) + 1 := by
          simp only [Nat.pow_two]; ring
        have h2 : 2 * (k + 7) + 1 ≤ (k + 7) ^ 2 := by
          have : (k + 7) ^ 2 = (k + 7) * (k + 7) := Nat.pow_two _
          have : 3 * (k + 7) ≤ (k + 7) * (k + 7) := Nat.mul_le_mul_right (k + 7) (by omega)
          omega
        omega
      have hpow : 2 ^ (k + 7) = 2 * 2 ^ (k + 6) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      exact Nat.le_trans hsq (Nat.mul_le_mul_left 2 ih)

private theorem log2_succ_sq_le {M : Nat} (hM : 64 ≤ M) :
    (Nat.log 2 M + 1) ^ 2 ≤ M := by
  have hlog6 : 6 ≤ Nat.log 2 M := Nat.le_log_of_pow_le (by decide) (by omega)
  have h1 : (Nat.log 2 M + 1) ^ 2 ≤ 2 ^ Nat.log 2 M := sq_succ_le_two_pow (Nat.log 2 M) hlog6
  have h2 : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 (by omega)
  exact Nat.le_trans h1 h2

/-- Parameter inequality certifying the moment bound `hMbound` of `realProtocol_projection_lemma`
under `1 ≤ N`, `d ≤ N`, `512 * N ≤ M`, and `t = 4 * d * (Nat.log 2 M + 1)`. -/
theorem ggks_hMbound {N d M : Nat} (hN : 1 ≤ N) (hdN : d ≤ N) (hM : 512 * N ≤ M) :
    let t := 4 * d * (Nat.log 2 M + 1)
    let r := 2 * (2 * t + 4)
    2 * r * 16 * (r * N) * 2048 ≤ M ^ 4 := by
  intro t r
  let L := Nat.log 2 M + 1
  have hL1 : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  have hLsq : L ^ 2 ≤ M := log2_succ_sq_le (by omega)
  have ht_le : t ≤ 4 * N * L := by
    dsimp only [t, L]
    exact Nat.mul_le_mul_right L (Nat.mul_le_mul_left 4 hdN)
  have hNL1 : 1 ≤ N * L := Nat.mul_pos hN hL1
  have hr_le : r ≤ 24 * (N * L) := by
    have h1 : r = 4 * t + 8 := by dsimp only [r]; omega
    have h2 : 4 * t ≤ 16 * (N * L) := by
      calc 4 * t ≤ 4 * (4 * N * L) := Nat.mul_le_mul_left 4 ht_le
        _ = 16 * (N * L) := by ring
    omega
  have hr_sq : r ^ 2 ≤ 576 * N ^ 2 * L ^ 2 := by
    have h1 : r ^ 2 ≤ (24 * (N * L)) ^ 2 := Nat.pow_le_pow_left hr_le 2
    have h2 : (24 * (N * L)) ^ 2 = 576 * N ^ 2 * L ^ 2 := by
      simp only [Nat.pow_two]; ring
    exact h2 ▸ h1
  have hcoeff : 2 * r * 16 * (r * N) * 2048 = 65536 * (r ^ 2 * N) := by
    simp only [Nat.pow_two]; ring
  rw [hcoeff]
  have hleft : 65536 * (r ^ 2 * N) ≤ 37748736 * (N ^ 3 * L ^ 2) := by
    have h1 : r ^ 2 * N ≤ 576 * N ^ 2 * L ^ 2 * N := Nat.mul_le_mul_right N hr_sq
    have h2 : 65536 * (r ^ 2 * N) ≤ 65536 * (576 * N ^ 2 * L ^ 2 * N) :=
      Nat.mul_le_mul_left 65536 h1
    have h3 : 65536 * (576 * N ^ 2 * L ^ 2 * N) = 37748736 * (N ^ 3 * L ^ 2) := by
      simp only [Nat.pow_succ, Nat.pow_zero]; ring
    exact h3 ▸ h2
  have hright : 134217728 * (N ^ 3 * L ^ 2) ≤ M ^ 4 := by
    have hM3 : (512 * N) ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hM 3
    have hM4 : (512 * N) ^ 3 * L ^ 2 ≤ M ^ 3 * M := Nat.mul_le_mul hM3 hLsq
    have h1 : (512 * N) ^ 3 * L ^ 2 = 134217728 * (N ^ 3 * L ^ 2) := by
      simp only [Nat.pow_succ, Nat.pow_zero]; ring
    have h2 : M ^ 3 * M = M ^ 4 := by ring
    rw [h1, h2] at hM4
    exact hM4
  have hconst : 37748736 * (N ^ 3 * L ^ 2) ≤ 134217728 * (N ^ 3 * L ^ 2) :=
    Nat.mul_le_mul_right _ (by decide)
  exact Nat.le_trans hleft (Nat.le_trans hconst hright)

/-- Parameter inequality certifying that the cumulative Bob fiber cleanup loss over `S` DAG nodes
is at most half of `YDom N (M ^ 5)` whenever `4 * S ≤ M ^ d`. -/
theorem ggks_bob_budget {N d M S : Nat} (hN : 1 ≤ N) (hM : 512 * N ≤ M)
    (hS : 4 * S ≤ M ^ d) :
    let m := M ^ 5
    let t := 4 * d * (Nat.log 2 M + 1)
    2 * S * (2 * (N + 1) * m) ^ d ≤ 2 ^ (2 * t) := by
  intro m t
  have h2N : 2 * (N + 1) ≤ M := by omega
  have hbase : 2 * (N + 1) * m ≤ M ^ 6 := by
    have h1 : 2 * (N + 1) * m ≤ M * M ^ 5 := Nat.mul_le_mul_right (M ^ 5) h2N
    have h2 : M * M ^ 5 = M ^ 6 := by rw [Nat.mul_comm, ← Nat.pow_succ]
    exact h2 ▸ h1
  have hpow : (2 * (N + 1) * m) ^ d ≤ M ^ (6 * d) := by
    have h1 := Nat.pow_le_pow_left hbase d
    rwa [← Nat.pow_mul] at h1
  have h2S : 2 * S ≤ M ^ d := by omega
  have hprod : 2 * S * (2 * (N + 1) * m) ^ d ≤ M ^ (7 * d) := by
    have h1 := Nat.mul_le_mul h2S hpow
    have h2 : M ^ d * M ^ (6 * d) = M ^ (7 * d) := by
      rw [← Nat.pow_add]; congr 1; omega
    exact h2 ▸ h1
  have hMlog : M ≤ 2 ^ (Nat.log 2 M + 1) :=
    Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) M)
  have hM7 : M ^ (7 * d) ≤ 2 ^ ((Nat.log 2 M + 1) * (7 * d)) := by
    have h1 := Nat.pow_le_pow_left hMlog (7 * d)
    rwa [← Nat.pow_mul] at h1
  have hexp : (Nat.log 2 M + 1) * (7 * d) ≤ 2 * t := by
    have h1 : (Nat.log 2 M + 1) * (7 * d) = 7 * d * (Nat.log 2 M + 1) := by ring
    have h2 : 2 * t = 8 * d * (Nat.log 2 M + 1) := by dsimp only [t]; ring
    rw [h1, h2]
    exact Nat.mul_le_mul_right (Nat.log 2 M + 1) (by omega)
  exact Nat.le_trans hprod (Nat.le_trans hM7 (Nat.pow_le_pow_right (by decide) hexp))

/-- Constructive duplicate removal preserving list membership and never increasing length. -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
      let r := dedupList xs
      if x ∈ r then r else x :: r

/-- Membership preservation for `dedupList`. -/
theorem mem_dedupList {α : Type} [DecidableEq α] :
    ∀ (l : List α) (a : α), a ∈ dedupList l ↔ a ∈ l
  | [], _ => Iff.rfl
  | x :: xs, a => by
      dsimp only [dedupList]
      by_cases hx : x ∈ dedupList xs
      · simp only [hx, ↓reduceIte, mem_dedupList xs]
        constructor
        · intro ha; exact List.mem_cons_of_mem x ha
        · intro ha
          rcases List.mem_cons.mp ha with rfl | hxs
          · exact (mem_dedupList xs a).mp hx
          · exact hxs
      · simp only [hx, ↓reduceIte, List.mem_cons, mem_dedupList xs]

/-- Duplicate-freeness of `dedupList`. -/
theorem dedupList_nodup {α : Type} [DecidableEq α] :
    ∀ (l : List α), (dedupList l).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
      dsimp only [dedupList]
      by_cases hx : x ∈ dedupList xs
      · simp only [hx, ↓reduceIte]; exact dedupList_nodup xs
      · simp only [hx, ↓reduceIte]
        exact List.nodup_cons.mpr ⟨hx, dedupList_nodup xs⟩

/-- Length bound `(dedupList l).length ≤ l.length`. -/
theorem dedupList_length_le {α : Type} [DecidableEq α] :
    ∀ (l : List α), (dedupList l).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      dsimp only [dedupList]
      have ih := dedupList_length_le xs
      by_cases hx : x ∈ dedupList xs
      · simp only [hx, ↓reduceIte, List.length_cons]; omega
      · simp only [hx, ↓reduceIte, List.length_cons]; omega

/-- Computable enumeration of all sublists of `l` having length at most `k`. -/
def sublistsLe {α : Type} : Nat → List α → List (List α)
  | _, [] => [[]]
  | 0, _ :: _ => [[]]
  | k + 1, x :: xs => sublistsLe (k + 1) xs ++ (sublistsLe k xs).map (x :: ·)

private theorem pow_add_pow_le_succ_pow (n : Nat) :
    ∀ k : Nat, (n + 1) ^ (k + 1) + (n + 1) ^ k ≤ (n + 2) ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
      have ih := pow_add_pow_le_succ_pow n k
      calc (n + 1) ^ (k + 2) + (n + 1) ^ (k + 1)
          = (n + 1) * ((n + 1) ^ (k + 1) + (n + 1) ^ k) := by
              rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm _ (n + 1),
                Nat.mul_comm _ (n + 1), ← Nat.mul_add]
        _ ≤ (n + 1) * (n + 2) ^ (k + 1) := Nat.mul_le_mul_left (n + 1) ih
        _ ≤ (n + 2) * (n + 2) ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = (n + 2) ^ (k + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]

/-- Cardinality bound `(sublistsLe k l).length ≤ (l.length + 1) ^ k`. -/
theorem sublistsLe_length_le {α : Type} :
    ∀ (l : List α) (k : Nat), (sublistsLe k l).length ≤ (l.length + 1) ^ k
  | [], k => by
      dsimp only [sublistsLe]
      simp [Nat.one_pow]
  | _ :: _, 0 => by
      dsimp only [sublistsLe]; simp
  | x :: xs, k + 1 => by
      dsimp only [sublistsLe]
      rw [List.length_append, List.length_map, List.length_cons]
      have h1 := sublistsLe_length_le xs (k + 1)
      have h2 := sublistsLe_length_le xs k
      have h3 := pow_add_pow_le_succ_pow xs.length k
      have h4 : xs.length + 1 + 1 = xs.length + 2 := by omega
      rw [h4]
      omega

/-- Every list in `sublistsLe k l` (when `l.Nodup`) is `Nodup`, a subset of `l`, and has length
at most `k`. -/
theorem sublistsLe_spec {α : Type} :
    ∀ (l : List α) (k : Nat), l.Nodup →
      ∀ I ∈ sublistsLe k l, I.Nodup ∧ (∀ v ∈ I, v ∈ l) ∧ I.length ≤ k
  | [], k, _, I, hI => by
      dsimp only [sublistsLe] at hI
      obtain rfl := List.mem_singleton.mp hI
      exact ⟨List.nodup_nil, fun _ h => False.elim (by cases h), Nat.zero_le k⟩
  | _ :: _, 0, _, I, hI => by
      dsimp only [sublistsLe] at hI
      obtain rfl := List.mem_singleton.mp hI
      exact ⟨List.nodup_nil, fun _ h => False.elim (by cases h), Nat.le_refl 0⟩
  | x :: xs, k + 1, hnd, I, hI => by
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [sublistsLe] at hI
      rcases List.mem_append.mp hI with h1 | h2
      · obtain ⟨hInd, hIsub, hIlen⟩ := sublistsLe_spec xs (k + 1) hxs_nd I h1
        exact ⟨hInd, fun v hv => List.mem_cons_of_mem x (hIsub v hv), hIlen⟩
      · obtain ⟨I0, hI0, rfl⟩ := List.mem_map.mp h2
        obtain ⟨hInd, hIsub, hIlen⟩ := sublistsLe_spec xs k hxs_nd I0 hI0
        refine ⟨List.nodup_cons.mpr ⟨fun hx => hx_not (hIsub x hx), hInd⟩, fun v hv => ?_, by
          simp only [List.length_cons]; omega⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (hIsub v hv')

/-- Completeness of `sublistsLe`: every `Nodup` subset `I ⊆ l` with `I.length ≤ k` has a
permutation inside `sublistsLe k l`. -/
theorem mem_sublistsLe_of_sub_nodup {α : Type} [DecidableEq α] :
    ∀ (l : List α) (k : Nat), l.Nodup →
      ∀ (I : List α), I.Nodup → (∀ v ∈ I, v ∈ l) → I.length ≤ k →
        ∃ I' ∈ sublistsLe k l, I'.Perm I
  | [], k, _, I, _, hsub, _ => by
      cases I with
      | nil => exact ⟨[], by simp [sublistsLe], List.Perm.refl []⟩
      | cons v _ => exact False.elim (by cases hsub v List.mem_cons_self)
  | _ :: _, 0, _, I, _, _, hlen => by
      cases I with
      | nil => exact ⟨[], by simp [sublistsLe], List.Perm.refl []⟩
      | cons _ _ => simp at hlen
  | x :: xs, k + 1, hlnd, I, hInd, hsub, hlen => by
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hlnd
      by_cases hxI : x ∈ I
      · let I1 := I.erase x
        have hI1nd : I1.Nodup := hInd.erase x
        have hI1len : I1.length ≤ k := by
          dsimp only [I1]
          have h1 := List.length_erase_of_mem hxI
          have h2 : 0 < I.length := List.length_pos_of_mem hxI
          omega
        have hI1sub : ∀ v ∈ I1, v ∈ xs := by
          intro v hv
          have hne : v ≠ x := fun h => by
            subst h
            have h1 := (List.nodup_iff_count_le_one.mp hInd) v
            have h2 : I.count v ≥ 1 := List.count_pos_iff.mpr hxI
            have h3 := List.count_erase_self (a := v) (l := I)
            have h4 : I1.count v ≥ 1 := List.count_pos_iff.mpr hv
            dsimp only [I1] at h4; omega
          have hvI : v ∈ I := List.mem_of_mem_erase hv
          rcases List.mem_cons.mp (hsub v hvI) with rfl | hxs
          · exact False.elim (hne rfl)
          · exact hxs
        obtain ⟨I1', hI1'mem, hI1'perm⟩ :=
          mem_sublistsLe_of_sub_nodup xs k hxs_nd I1 hI1nd hI1sub hI1len
        refine ⟨x :: I1', ?_, (hI1'perm.cons x).trans (List.perm_cons_erase hxI).symm⟩
        dsimp only [sublistsLe]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨I1', hI1'mem, rfl⟩)
      · have hIsub : ∀ v ∈ I, v ∈ xs := by
          intro v hv
          rcases List.mem_cons.mp (hsub v hv) with rfl | hxs
          · exact False.elim (hxI hv)
          · exact hxs
        obtain ⟨I', hI'mem, hI'perm⟩ :=
          mem_sublistsLe_of_sub_nodup xs (k + 1) hxs_nd I hInd hIsub hlen
        exact ⟨I', List.mem_append_left _ hI'mem, hI'perm⟩

private theorem flatMap_length_le_mul {α β : Type} :
    ∀ (l : List α) (f : α → List β) (c : Nat),
      (∀ x ∈ l, (f x).length ≤ c) → (l.flatMap f).length ≤ l.length * c
  | [], _, _, _ => by simp
  | x :: xs, f, c, h => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := h x List.mem_cons_self
      have h2 := flatMap_length_le_mul xs f c (fun y hy => h y (List.mem_cons_of_mem x hy))
      omega

/-- Computable enumeration of all Alice pointer assignments supported on coordinate list `I`. -/
def allXOn {N m : Nat} (hm : 0 < m) : List (Fin N) → List (XDom N m)
  | [] => [fun _ => ⟨0, hm⟩]
  | v :: vs =>
      (List.finRange m).flatMap fun a =>
        (allXOn hm vs).map fun α => fun w => if w = v then a else α w

/-- Exact length bound `(allXOn hm I).length ≤ m ^ I.length`. -/
theorem allXOn_length_le {N m : Nat} (hm : 0 < m) :
    ∀ (I : List (Fin N)), (allXOn hm I).length ≤ m ^ I.length
  | [] => by simp [allXOn]
  | v :: vs => by
      dsimp only [allXOn]
      have ih := allXOn_length_le hm vs
      have hfl := flatMap_length_le_mul (List.finRange m)
        (fun a => (allXOn hm vs).map fun α => fun w => if w = v then a else α w)
        (m ^ vs.length) (fun _ _ => by rw [List.length_map]; exact ih)
      rw [List.length_finRange] at hfl
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
      exact hfl

/-- Completeness of `allXOn`: for any `I.Nodup` and `α : XDom N m`, some `α' ∈ allXOn hm I`
agrees with `α` on every `v ∈ I`. -/
theorem exists_mem_allXOn_agree {N m : Nat} (hm : 0 < m) :
    ∀ (I : List (Fin N)), I.Nodup →
      ∀ (α : XDom N m), ∃ α' ∈ allXOn hm I, ∀ v ∈ I, α' v = α v
  | [], _, _ => ⟨fun _ => ⟨0, hm⟩, by simp [allXOn], fun _ h => by cases h⟩
  | v :: vs, hnd, α => by
      obtain ⟨hv_not, hvs_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨α', hα'mem, hα'ag⟩ := exists_mem_allXOn_agree hm vs hvs_nd α
      refine ⟨fun w => if w = v then α v else α' w, ?_, fun w hw => ?_⟩
      · dsimp only [allXOn]
        exact List.mem_flatMap.mpr ⟨α v, List.mem_finRange _, List.mem_map.mpr ⟨α', hα'mem, rfl⟩⟩
      · rcases List.mem_cons.mp hw with rfl | hws
        · simp
        · have hne : w ≠ v := fun h => hv_not (h ▸ hws)
          simp only [hne, ↓reduceIte]
          exact hα'ag w hws

/-- Computable enumeration of all Boolean assignments supported on coordinate list `I`. -/
def allBoolOn {N : Nat} : List (Fin N) → List (Fin N → Bool)
  | [] => [fun _ => false]
  | v :: vs =>
      [false, true].flatMap fun b =>
        (allBoolOn vs).map fun ρ => fun w => if w = v then b else ρ w

/-- Length bound `(allBoolOn I).length ≤ 2 ^ I.length`. -/
theorem allBoolOn_length_le {N : Nat} :
    ∀ (I : List (Fin N)), (allBoolOn I).length ≤ 2 ^ I.length
  | [] => by simp [allBoolOn]
  | v :: vs => by
      dsimp only [allBoolOn]
      have ih := allBoolOn_length_le vs
      have hfl := flatMap_length_le_mul [false, true]
        (fun b => (allBoolOn vs).map fun ρ => fun w => if w = v then b else ρ w)
        (2 ^ vs.length) (fun _ _ => by rw [List.length_map]; exact ih)
      simp only [List.length_cons, List.length_nil] at hfl ⊢
      rw [Nat.pow_succ, Nat.mul_comm]
      exact hfl

/-- Completeness of `allBoolOn`: for any `I.Nodup` and `ρ : Fin N → Bool`, some `ρ' ∈ allBoolOn I`
agrees with `ρ` on every `v ∈ I`. -/
theorem exists_mem_allBoolOn_agree {N : Nat} :
    ∀ (I : List (Fin N)), I.Nodup →
      ∀ (ρ : Fin N → Bool), ∃ ρ' ∈ allBoolOn I, ∀ v ∈ I, ρ' v = ρ v
  | [], _, _ => ⟨fun _ => false, by simp [allBoolOn], fun _ h => by cases h⟩
  | v :: vs, hnd, ρ => by
      obtain ⟨hv_not, hvs_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨ρ', hρ'mem, hρ'ag⟩ := exists_mem_allBoolOn_agree vs hvs_nd ρ
      refine ⟨fun w => if w = v then ρ v else ρ' w, ?_, fun w hw => ?_⟩
      · dsimp only [allBoolOn]
        exact List.mem_flatMap.mpr ⟨ρ v, by cases ρ v <;> simp,
          List.mem_map.mpr ⟨ρ', hρ'mem, rfl⟩⟩
      · rcases List.mem_cons.mp hw with rfl | hws
        · simp
        · have hne : w ≠ v := fun h => hv_not (h ▸ hws)
          simp only [hne, ↓reduceIte]
          exact hρ'ag w hws

/-- Canonical enumeration of all `(I, α, ρ)` triples with `I ⊆ Fin N`, `|I| ≤ d`, supporting exact
deduplicated Bob fiber cleanup. -/
def canonicalTriples (N m d : Nat) (hm : 0 < m) :
    List (List (Fin N) × XDom N m × (Fin N → Bool)) :=
  (sublistsLe d (List.finRange N)).flatMap fun I =>
    (allXOn hm I).flatMap fun α =>
      (allBoolOn I).map fun ρ => (I, α, ρ)

/-- Cardinality bound `(canonicalTriples N m d hm).length ≤ (2 * (N + 1) * m) ^ d`. -/
theorem canonicalTriples_length_le (N m d : Nat) (hm : 0 < m) :
    (canonicalTriples N m d hm).length ≤ (2 * (N + 1) * m) ^ d := by
  dsimp only [canonicalTriples]
  have hinner : ∀ I ∈ sublistsLe d (List.finRange N),
      ((allXOn hm I).flatMap fun α => (allBoolOn I).map fun ρ => (I, α, ρ)).length ≤ (2 * m) ^ d := by
    intro I hI
    obtain ⟨_, _, hIlen⟩ := sublistsLe_spec (List.finRange N) d (List.nodup_finRange N) I hI
    have hfl := flatMap_length_le_mul (allXOn hm I)
      (fun α => (allBoolOn I).map fun ρ => (I, α, ρ))
      (2 ^ I.length) (fun _ _ => by rw [List.length_map]; exact allBoolOn_length_le I)
    have h1 : (allXOn hm I).length * 2 ^ I.length ≤ m ^ I.length * 2 ^ I.length :=
      Nat.mul_le_mul_right _ (allXOn_length_le hm I)
    have h2 : m ^ I.length * 2 ^ I.length = (2 * m) ^ I.length := by
      rw [Nat.mul_comm, ← Nat.mul_pow]
    have h3 : (2 * m) ^ I.length ≤ (2 * m) ^ d :=
      Nat.pow_le_pow_right (by omega) hIlen
    exact Nat.le_trans hfl (Nat.le_trans h1 (h2 ▸ h3))
  have houter := flatMap_length_le_mul (sublistsLe d (List.finRange N)) _ ((2 * m) ^ d) hinner
  have hsub := sublistsLe_length_le (List.finRange N) d
  rw [List.length_finRange] at hsub
  have hmul : (sublistsLe d (List.finRange N)).length * (2 * m) ^ d ≤ (N + 1) ^ d * (2 * m) ^ d :=
    Nat.mul_le_mul_right _ hsub
  have hcomb : (N + 1) ^ d * (2 * m) ^ d = (2 * (N + 1) * m) ^ d := by
    rw [← Nat.mul_pow]
    congr 1; ring
  exact Nat.le_trans houter (hcomb ▸ hmul)

/-- Predicate equivalence for Bob fibers under permutations and coordinatewise agreement on `I`. -/
theorem yFiber_pred_eq {N m : Nat} {I₁ I₂ : List (Fin N)} (hp : I₁.Perm I₂)
    {α₁ α₂ : XDom N m} {ρ₁ ρ₂ : Fin N → Bool}
    (hα : ∀ v ∈ I₁, α₁ v = α₂ v) (hρ : ∀ v ∈ I₁, ρ₁ v = ρ₂ v) (y : YDom N m) :
    (I₁.all fun v => y v (α₁ v) == ρ₁ v) = (I₂.all fun v => y v (α₂ v) == ρ₂ v) := by
  cases h1 : I₁.all (fun v => y v (α₁ v) == ρ₁ v) with
  | true =>
      symm
      rw [List.all_eq_true] at h1 ⊢
      intro v hv
      have hv1 : v ∈ I₁ := hp.mem_iff.mpr hv
      rw [← hα v hv1, ← hρ v hv1]
      exact h1 v hv1
  | false =>
      cases h2 : I₂.all (fun v => y v (α₂ v) == ρ₂ v) with
      | false => rfl
      | true =>
          have ht : I₁.all (fun v => y v (α₁ v) == ρ₁ v) = true := by
            rw [List.all_eq_true] at h2 ⊢
            intro v hv1
            rw [hα v hv1, hρ v hv1]
            exact h2 v (hp.mem_iff.mp hv1)
          rw [ht] at h1; cases h1

/-- Every Bob fiber `yFiber I α ρ` with `I.Nodup` and `I.length ≤ d` is realized identically by
some canonical triple `(I', α', ρ') ∈ canonicalTriples N m d hm`. -/
theorem exists_canonicalTriple_eq {N m d : Nat} (hm : 0 < m)
    (I : List (Fin N)) (hInd : I.Nodup) (hIlen : I.length ≤ d)
    (α : XDom N m) (ρ : Fin N → Bool) :
    ∃ tr ∈ canonicalTriples N m d hm,
      (∀ y : YDom N m,
        (tr.1.all fun v => y v (tr.2.1 v) == tr.2.2 v) =
        (I.all fun v => y v (α v) == ρ v)) ∧
      yFiber tr.1 tr.2.1 tr.2.2 = yFiber I α ρ := by
  obtain ⟨I', hI'mem, hI'perm⟩ :=
    mem_sublistsLe_of_sub_nodup (List.finRange N) d (List.nodup_finRange N)
      I hInd (fun v _ => List.mem_finRange v) hIlen
  obtain ⟨hI'nd, _, _⟩ := sublistsLe_spec (List.finRange N) d (List.nodup_finRange N) I' hI'mem
  obtain ⟨α', hα'mem, hα'ag⟩ := exists_mem_allXOn_agree hm I' hI'nd α
  obtain ⟨ρ', hρ'mem, hρ'ag⟩ := exists_mem_allBoolOn_agree I' hI'nd ρ
  have htr_mem : (I', α', ρ') ∈ canonicalTriples N m d hm := by
    dsimp only [canonicalTriples]
    exact List.mem_flatMap.mpr ⟨I', hI'mem,
      List.mem_flatMap.mpr ⟨α', hα'mem, List.mem_map.mpr ⟨ρ', hρ'mem, rfl⟩⟩⟩
  have hpred : ∀ y : YDom N m,
      (I'.all fun v => y v (α' v) == ρ' v) = (I.all fun v => y v (α v) == ρ v) :=
    fun y => yFiber_pred_eq hI'perm hα'ag hρ'ag y
  refine ⟨(I', α', ρ'), htr_mem, hpred, ?_⟩
  dsimp only [yFiber]
  congr 1; funext y; exact hpred y

/-! ## Section 3: Alice Density Carving, Bob Fiber Cleanup, & Reverse-Topological Sweep -/

/-- A density-restored Alice piece `(I, α, elems)` where every `x ∈ elems` is fixed to `α` on `I`
and `elems` is `M`-dense on `Fin N \ I`. -/
structure DensePiece (N m : Nat) where
  I : List (Fin N)
  α : XDom N m
  elems : List (XDom N m)

/-- Greedy density-restoring Alice partition loop: carves maximal density violations until either
`R.length * M ^ d ≤ m ^ N` (discarded into `xErr`) or `R` is already `M`-dense on all of `Fin N`. -/
def aliceCarveAux {N m : Nat} (d M : Nat) (hm : 0 < m) :
    Nat → List (XDom N m) → List (XDom N m) × List (DensePiece N m)
  | 0, R => (R, [])
  | fuel + 1, R =>
      if R.length * M ^ d ≤ m ^ N then (R, [])
      else
        match findMaxViolation R (List.finRange N) M with
        | none => ([], [⟨[], fun _ => ⟨0, hm⟩, R⟩])
        | some (K, β) =>
            let P := R.filter (xAgree K β)
            let R' := R.filter fun x => !xAgree K β x
            let (Rerr, rest) := aliceCarveAux d M hm fuel R'
            (Rerr, ⟨K, β, P⟩ :: rest)

/-- Top-level density-restoring Alice partition `aliceCarve d M hm R`. -/
def aliceCarve {N m : Nat} (d M : Nat) (hm : 0 < m) (R : List (XDom N m)) :
    List (XDom N m) × List (DensePiece N m) :=
  aliceCarveAux d M hm (R.length + 1) R

private theorem list_filter_compl_len {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p x <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.length_cons] <;> omega

private theorem aliceCarveAux_spec {N d M : Nat} (hd1 : 1 ≤ d) (hM2 : 2 ≤ M) :
    let m := M ^ 5
    let hm : 0 < m := Nat.pow_pos (by omega)
    ∀ (fuel : Nat) (R : List (XDom N m)),
      R.Nodup → R.length < fuel →
      let res := aliceCarveAux d M hm fuel R
      res.1.Nodup ∧
      (∀ x ∈ res.1, x ∈ R) ∧
      res.1.length * M ^ d ≤ m ^ N ∧
      (∀ x ∈ R, x ∈ res.1 ∨ ∃ p ∈ res.2, x ∈ p.elems) ∧
      ∀ p ∈ res.2,
        p.I.Nodup ∧ p.I.length < d ∧ p.elems.Nodup ∧ p.elems ≠ [] ∧
        (∀ x ∈ p.elems, x ∈ R) ∧
        (∀ x ∈ p.elems, ∀ v ∈ p.I, x v = p.α v) ∧
        MDense p.elems ((List.finRange N).filter fun v => decide (v ∉ p.I)) M := by
  intro m hm fuel
  induction fuel with
  | zero => intro R _ hlt; omega
  | succ fuel ih =>
      intro R hRnd hRlt
      dsimp only [aliceCarveAux]
      split
      · rename_i hsmall
        exact ⟨hRnd, fun _ hx => hx, hsmall, fun _ hx => Or.inl hx,
          fun _ hp => False.elim (by cases hp)⟩
      · rename_i hsmall
        have hspec := findMaxViolation_spec R (List.finRange N) M (List.nodup_finRange N)
        cases hfind : findMaxViolation R (List.finRange N) M with
        | none =>
            rw [hfind] at hspec
            dsimp only
            have hRne : R ≠ [] := by
              intro hnil
              subst hnil
              simp only [List.length_nil, Nat.zero_mul] at hsmall
              exact hsmall (Nat.zero_le _)
            refine ⟨List.nodup_nil, fun _ hx => False.elim (by cases hx), by simp,
              fun x hx => Or.inr ⟨⟨[], fun _ => ⟨0, hm⟩, R⟩, List.mem_cons_self, hx⟩,
              fun p hp => ?_⟩
            obtain rfl := List.mem_singleton.mp hp
            refine ⟨List.nodup_nil, by simp; omega, hRnd, hRne, fun _ hx => hx,
              fun _ _ _ hv => False.elim (by cases hv), ?_⟩
            have hfilt : (List.finRange N).filter (fun v => decide (v ∉ ([] : List (Fin N)))) =
                List.finRange N := by simp
            rw [hfilt]; exact hspec
        | some kv =>
            obtain ⟨K, β⟩ := kv
            rw [hfind] at hspec
            dsimp only
            obtain ⟨hKne, hKnd, hKin, hviol, hPmd⟩ := hspec
            let P := R.filter (xAgree K β)
            let R' := R.filter fun x => !xAgree K β x
            have hPpos : 0 < P.length := by
              by_contra h0
              have heq0 : P.length = 0 := by omega
              dsimp only [P] at heq0
              rw [heq0, Nat.zero_mul] at hviol; omega
            have hPne : P ≠ [] := List.ne_nil_of_length_pos hPpos
            have hPnd : P.Nodup := hRnd.filter _
            have hR'nd : R'.Nodup := hRnd.filter _
            have hsum := list_filter_compl_len R (xAgree K β)
            have hR'lt : R'.length < fuel := by
              dsimp only [P, R'] at hPpos hsum ⊢; omega
            have hKlen_leN : K.length ≤ N := by
              have h := list_nodup_len_le_of_sub K (List.finRange N) hKnd hKin
              rwa [List.length_finRange] at h
            have hKlt : K.length < d := by
              have hcard := card_xFixed_le P K β hPnd hKnd fun x hx v hv =>
                eq_of_beq (List.all_eq_true.mp (List.mem_filter.mp hx).2 v hv)
              have hPow1 : P.length * M ^ (5 * K.length) ≤ m ^ N := by
                have h1 : P.length * M ^ (5 * K.length) ≤
                    m ^ (N - K.length) * M ^ (5 * K.length) :=
                  Nat.mul_le_mul_right _ hcard
                have h2 : m ^ (N - K.length) * M ^ (5 * K.length) = m ^ N := by
                  dsimp only [m]
                  rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul]
                  congr 1; omega
                exact h2 ▸ h1
              have hPow2 : m ^ N < P.length * M ^ (4 * K.length + d) := by
                have hMdpos : 0 < M ^ d := Nat.pow_pos (by omega)
                have h1 : R.length * M ^ d < P.length * M ^ (4 * K.length) * M ^ d :=
                  Nat.mul_lt_mul_of_pos_right hviol hMdpos
                have h2 : P.length * M ^ (4 * K.length) * M ^ d =
                    P.length * M ^ (4 * K.length + d) := by
                  rw [Nat.mul_assoc, ← Nat.pow_add]
                rw [h2] at h1
                omega
              have hstrict : P.length * M ^ (5 * K.length) < P.length * M ^ (4 * K.length + d) :=
                Nat.lt_of_le_of_lt hPow1 hPow2
              have hpow_lt : M ^ (5 * K.length) < M ^ (4 * K.length + d) :=
                Nat.lt_of_mul_lt_mul_left hstrict
              by_contra hge
              have hle : 4 * K.length + d ≤ 5 * K.length := by omega
              have hpow_ge : M ^ (4 * K.length + d) ≤ M ^ (5 * K.length) :=
                Nat.pow_le_pow_right (by omega) hle
              omega
            obtain ⟨hErr_nd, hErr_sub, hErr_sz, hCov, hRest⟩ := ih R' hR'nd hR'lt
            refine ⟨hErr_nd, fun x hx => (List.mem_filter.mp (hErr_sub x hx)).1, hErr_sz, ?_, ?_⟩
            · intro x hx
              by_cases hag : xAgree K β x = true
              · exact Or.inr ⟨⟨K, β, P⟩, List.mem_cons_self, List.mem_filter.mpr ⟨hx, hag⟩⟩
              · have hnot : (!xAgree K β x) = true := by
                  cases h : xAgree K β x with
                  | false => rfl
                  | true => exact False.elim (hag h)
                rcases hCov x (List.mem_filter.mpr ⟨hx, hnot⟩) with hE | ⟨p, hp, hxp⟩
                · exact Or.inl hE
                · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hxp⟩
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · refine ⟨hKnd, hKlt, hPnd, hPne, fun x hx => (List.mem_filter.mp hx).1,
                  fun x hx v hv => eq_of_beq (List.all_eq_true.mp (List.mem_filter.mp hx).2 v hv),
                  hPmd⟩
              · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hRest p hp'
                exact ⟨h1, h2, h3, h4, fun x hx => (List.mem_filter.mp (h5 x hx)).1, h6, h7⟩

/-- Complete specification of `aliceCarve`: every carved piece has `|I| < d`, is nonempty,
`Nodup`, fixed on `I`, and `M`-dense outside `I`; the uncarved remainder `xErr` has
`xErr.length * M ^ d ≤ m ^ N`. -/
theorem aliceCarve_spec {N d M : Nat} (hd1 : 1 ≤ d) (hM2 : 2 ≤ M)
    (R : List (XDom N (M ^ 5))) (hRnd : R.Nodup) :
    let m := M ^ 5
    let hm : 0 < m := Nat.pow_pos (by omega)
    let res := aliceCarve d M hm R
    res.1.Nodup ∧
    (∀ x ∈ res.1, x ∈ R) ∧
    res.1.length * M ^ d ≤ m ^ N ∧
    (∀ x ∈ R, x ∈ res.1 ∨ ∃ p ∈ res.2, x ∈ p.elems) ∧
    ∀ p ∈ res.2,
      p.I.Nodup ∧ p.I.length < d ∧ p.elems.Nodup ∧ p.elems ≠ [] ∧
      (∀ x ∈ p.elems, x ∈ R) ∧
      (∀ x ∈ p.elems, ∀ v ∈ p.I, x v = p.α v) ∧
      MDense p.elems ((List.finRange N).filter fun v => decide (v ∉ p.I)) M :=
  aliceCarveAux_spec hd1 hM2 (R.length + 1) R hRnd (Nat.lt_succ_self _)

/-- Any subset `X ⊆ XDom N (M ^ 5)` containing at least `3/4` of the domain (`3 * m ^ N ≤ 4 * |X|`)
is automatically `M`-dense on all of `Fin N` whenever `2 ≤ M`. -/
theorem root_alice_mdense {N M : Nat} (hM2 : 2 ≤ M)
    (X : List (XDom N (M ^ 5))) (hXnd : X.Nodup)
    (hXbig : 3 * (M ^ 5) ^ N ≤ 4 * X.length) :
    MDense X (List.finRange N) M := by
  intro K hKne hKnd hKin β
  let m := M ^ 5
  have hKlen_le : K.length ≤ N := by
    have h := list_nodup_len_le_of_sub K (List.finRange N) hKnd hKin
    rwa [List.length_finRange] at h
  have hKpos : 1 ≤ K.length := List.length_pos_of_ne_nil hKne
  have hcard := card_xFixed_le (X.filter (xAgree K β)) K β (hXnd.filter _) hKnd
    fun x hx v hv => eq_of_beq (List.all_eq_true.mp (List.mem_filter.mp hx).2 v hv)
  have hpow : (X.filter (xAgree K β)).length * M ^ (4 * K.length) * M ≤ m ^ N := by
    have h1 : (X.filter (xAgree K β)).length * (M ^ (4 * K.length) * M) ≤
        m ^ (N - K.length) * (M ^ (4 * K.length) * M) :=
      Nat.mul_le_mul_right _ hcard
    have h2 : m ^ (N - K.length) * (M ^ (4 * K.length) * M) ≤ m ^ N := by
      dsimp only [m]
      rw [← Nat.pow_mul, ← Nat.pow_succ, ← Nat.pow_add, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.mul_assoc]
    exact Nat.le_trans h1 h2
  have h2mul : 2 * ((X.filter (xAgree K β)).length * M ^ (4 * K.length)) ≤ (M ^ 5) ^ N := by
    have h1 : ((X.filter (xAgree K β)).length * M ^ (4 * K.length)) * 2 ≤
        ((X.filter (xAgree K β)).length * M ^ (4 * K.length)) * M :=
      Nat.mul_le_mul_left _ hM2
    rw [Nat.mul_comm] at h1
    exact Nat.le_trans h1 hpow
  omega

/-- Root Alice carving theorem: whenever `3 * (M ^ 5) ^ N ≤ 4 * X.length`, `1 ≤ d`, and `2 ≤ M`,
`aliceCarve` emits the single unfixed dense piece `⟨[], defaultX, X⟩` with empty error. -/
theorem root_aliceCarve_single {N d M : Nat} (hd1 : 1 ≤ d) (hM2 : 2 ≤ M)
    (X : List (XDom N (M ^ 5))) (hXnd : X.Nodup)
    (hXbig : 3 * (M ^ 5) ^ N ≤ 4 * X.length) :
    let m := M ^ 5
    let hm : 0 < m := Nat.pow_pos (by omega)
    aliceCarve d M hm X = ([], [⟨[], fun _ => ⟨0, hm⟩, X⟩]) := by
  intro m hm
  have hMd : MDense X (List.finRange N) M := root_alice_mdense hM2 X hXnd hXbig
  have hMd_pow : 2 ≤ M ^ d := by
    calc 2 ≤ M := hM2
      _ = M ^ 1 := (Nat.pow_one M).symm
      _ ≤ M ^ d := Nat.pow_le_pow_right (by omega) hd1
  have hmN_pos : 1 ≤ m ^ N := Nat.pow_pos hm
  have hgt : ¬ (X.length * M ^ d ≤ m ^ N) := by
    have h1 : 4 * (X.length * M ^ d) ≥ 6 * m ^ N := by
      have ha : 4 * X.length * 2 ≤ 4 * X.length * M ^ d := Nat.mul_le_mul_left _ hMd_pow
      have hb : 3 * m ^ N * 2 ≤ 4 * X.length * 2 := Nat.mul_le_mul_right 2 hXbig
      have hc : 4 * (X.length * M ^ d) = 4 * X.length * M ^ d := by ring
      have hd : 3 * m ^ N * 2 = 6 * m ^ N := by ring
      omega
    omega
  have hnone : findMaxViolation X (List.finRange N) M = none := by
    have hsp := findMaxViolation_spec X (List.finRange N) M (List.nodup_finRange N)
    cases hf : findMaxViolation X (List.finRange N) M with
    | none => rfl
    | some kv =>
        obtain ⟨K, β⟩ := kv
        rw [hf] at hsp
        obtain ⟨hKne, hKnd, hKin, hviol, _⟩ := hsp
        have hle := hMd K hKne hKnd hKin β
        omega
  dsimp only [aliceCarve, aliceCarveAux]
  simp only [hgt, ↓reduceIte, hnone]

/-- Test whether a canonical fiber `(I, α, ρ)` is thin inside `B ∩ Y_cur` relative to threshold
`2 ^ (2 * t)`. -/
def isThinTriple {N m : Nat} (B : YDom N m → Bool) (Y_cur : List (YDom N m)) (t : Nat)
    (tr : List (Fin N) × XDom N m × (Fin N → Bool)) : Bool :=
  let F := yFiber tr.1 tr.2.1 tr.2.2
  let BY := Y_cur.filter fun y => B y && tr.1.all fun v => y v (tr.2.1 v) == tr.2.2 v
  decide (BY.length * 2 ^ (2 * t) < F.length)

/-- Bob fiber cleanup at a single node: splits `Y_cur` into `(yErr, yOut)` by discarding every
`y ∈ B ∩ Y_cur` lying in some canonical thin fiber `(I, α, ρ)` with `|I| ≤ d`. -/
def bobCleanup {N m : Nat} (d t : Nat) (hm : 0 < m)
    (B : YDom N m → Bool) (Y_cur : List (YDom N m)) :
    List (YDom N m) × List (YDom N m) :=
  let badTrs := (canonicalTriples N m d hm).filter (isThinTriple B Y_cur t)
  let isBad : YDom N m → Bool := fun y =>
    B y && badTrs.any fun tr => tr.1.all fun v => y v (tr.2.1 v) == tr.2.2 v
  (Y_cur.filter isBad, Y_cur.filter fun y => !isBad y)

private theorem list_nodup_union_bound {α β : Type} [DecidableEq α] :
    ∀ (T : List β) (L : List α) (f : β → List α),
      L.Nodup → (∀ x ∈ L, ∃ tr ∈ T, x ∈ f tr) →
      L.length ≤ (T.map fun tr => (f tr).length).sum
  | [], L, _, _, hcov => by
      cases L with
      | nil => simp
      | cons x _ =>
          obtain ⟨_, hmem, _⟩ := hcov x List.mem_cons_self
          cases hmem
  | hd :: tl, L, f, hLnd, hcov => by
      let L1 := L.filter fun x => decide (x ∈ f hd)
      let L2 := L.filter fun x => !decide (x ∈ f hd)
      have hsplit : L1.length + L2.length = L.length := list_filter_compl_len L _
      have h1 : L1.length ≤ (f hd).length :=
        list_nodup_len_le_of_sub L1 (f hd) (hLnd.filter _)
          fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
      have h2 : L2.length ≤ (tl.map fun tr => (f tr).length).sum := by
        refine list_nodup_union_bound tl L2 f (hLnd.filter _) fun x hx => ?_
        obtain ⟨hxL, hnot⟩ := List.mem_filter.mp hx
        have hnot_hd : x ∉ f hd := by
          intro hm
          have : decide (x ∈ f hd) = true := decide_eq_true hm
          rw [this] at hnot; cases hnot
        obtain ⟨tr, htr, hxtr⟩ := hcov x hxL
        rcases List.mem_cons.mp htr with rfl | htl
        · exact False.elim (hnot_hd hxtr)
        · exact ⟨tr, htl, hxtr⟩
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem sum_map_mul_le {α : Type} :
    ∀ (l : List α) (g : α → Nat) (c bound : Nat),
      (∀ x ∈ l, g x * c ≤ bound) → (l.map g).sum * c ≤ l.length * bound
  | [], _, _, _, _ => by simp
  | x :: xs, g, c, bound, h => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := h x List.mem_cons_self
      have h2 := sum_map_mul_le xs g c bound (fun y hy => h y (List.mem_cons_of_mem x hy))
      omega

/-- Complete specification of `bobCleanup`: preserves `Nodup` and cardinality partition, bounds
discarded `yErr` by `(2 * (N + 1) * m) ^ d * |Y| / 2 ^ (2 * t)`, and guarantees that any surviving
`y ∈ B ∩ yOut ∩ yFiber I α ρ` (`|I| ≤ d`) certifies thickness of `(I, α, ρ)` inside `B ∩ Y_cur`. -/
theorem bobCleanup_spec {N m : Nat} (d t : Nat) (hm : 0 < m)
    (B : YDom N m → Bool) (Y_cur : List (YDom N m)) (hYnd : Y_cur.Nodup) :
    let res := bobCleanup d t hm B Y_cur
    res.1.Nodup ∧ res.2.Nodup ∧
    (∀ y ∈ res.2, y ∈ Y_cur) ∧
    res.2.length + res.1.length = Y_cur.length ∧
    res.1.length * 2 ^ (2 * t) ≤ (2 * (N + 1) * m) ^ d * (allYDom N m).length ∧
    ∀ (I : List (Fin N)), I.Nodup → I.length ≤ d →
      ∀ (α : XDom N m) (ρ : Fin N → Bool) (y : YDom N m),
      y ∈ res.2 → B y = true → (I.all fun v => y v (α v) == ρ v) = true →
      (yFiber I α ρ).length ≤
        (Y_cur.filter fun y' => B y' && I.all fun v => y' v (α v) == ρ v).length * 2 ^ (2 * t) := by
  dsimp only [bobCleanup]
  set badTrs := (canonicalTriples N m d hm).filter (isThinTriple B Y_cur t)
  set isBad : YDom N m → Bool := fun y =>
    B y && badTrs.any fun tr => tr.1.all fun v => y v (tr.2.1 v) == tr.2.2 v
  have hsum : (Y_cur.filter isBad).length + (Y_cur.filter fun y => !isBad y).length =
      Y_cur.length := list_filter_compl_len Y_cur isBad
  refine ⟨hYnd.filter _, hYnd.filter _, fun y hy => (List.mem_filter.mp hy).1, ?_, ?_, ?_⟩
  · change (Y_cur.filter fun y => !isBad y).length + (Y_cur.filter isBad).length = Y_cur.length
    omega
  · let f : (List (Fin N) × XDom N m × (Fin N → Bool)) → List (YDom N m) := fun tr =>
      Y_cur.filter fun y => B y && tr.1.all fun v => y v (tr.2.1 v) == tr.2.2 v
    have hcov : ∀ y ∈ Y_cur.filter isBad, ∃ tr ∈ badTrs, y ∈ f tr := by
      intro y hy
      obtain ⟨hyY, hyBad⟩ := List.mem_filter.mp hy
      obtain ⟨hBy, hany⟩ := Bool.and_eq_true_iff.mp hyBad
      obtain ⟨tr, htr, htr_y⟩ := List.any_eq_true.mp hany
      exact ⟨tr, htr, List.mem_filter.mpr ⟨hyY, Bool.and_eq_true_iff.mpr ⟨hBy, htr_y⟩⟩⟩
    have hunion := list_nodup_union_bound badTrs (Y_cur.filter isBad) f (hYnd.filter _) hcov
    have hmul1 : (Y_cur.filter isBad).length * 2 ^ (2 * t) ≤
        (badTrs.map fun tr => (f tr).length).sum * 2 ^ (2 * t) :=
      Nat.mul_le_mul_right _ hunion
    have htr_le : ∀ tr ∈ badTrs, (f tr).length * 2 ^ (2 * t) ≤ (allYDom N m).length := by
      intro tr htr
      have hthin : isThinTriple B Y_cur t tr = true := (List.mem_filter.mp htr).2
      have hlt : (f tr).length * 2 ^ (2 * t) < (yFiber tr.1 tr.2.1 tr.2.2).length :=
        of_decide_eq_true hthin
      have hfle : (yFiber tr.1 tr.2.1 tr.2.2).length ≤ (allYDom N m).length :=
        List.length_filter_le _ _
      omega
    have hmul2 := sum_map_mul_le badTrs (fun tr => (f tr).length) (2 ^ (2 * t))
      (allYDom N m).length htr_le
    have hbad_le : badTrs.length ≤ (2 * (N + 1) * m) ^ d :=
      Nat.le_trans (List.length_filter_le _ _) (canonicalTriples_length_le N m d hm)
    have hmul3 : badTrs.length * (allYDom N m).length ≤
        (2 * (N + 1) * m) ^ d * (allYDom N m).length :=
      Nat.mul_le_mul_right _ hbad_le
    exact Nat.le_trans hmul1 (Nat.le_trans hmul2 hmul3)
  · intro I hInd hIlen α ρ y hy_out hBy hy_ag
    obtain ⟨tr, htr_mem, hpred, hfib⟩ := exists_canonicalTriple_eq hm I hInd hIlen α ρ
    have hnot_bad : isBad y = false := by
      have h : (!isBad y) = true := (List.mem_filter.mp hy_out).2
      cases hb : isBad y with
      | false => rfl
      | true => rw [hb] at h; cases h
    have hnot_thin : isThinTriple B Y_cur t tr = false := by
      cases ht : isThinTriple B Y_cur t tr with
      | false => rfl
      | true =>
          exfalso
          have htr_bad : tr ∈ badTrs := List.mem_filter.mpr ⟨htr_mem, ht⟩
          have htr_ag : (tr.1.all fun v => y v (tr.2.1 v) == tr.2.2 v) = true := by
            rw [hpred y]; exact hy_ag
          have hbad_true : isBad y = true := by
            dsimp only [isBad]
            exact Bool.and_eq_true_iff.mpr ⟨hBy, List.any_eq_true.mpr ⟨tr, htr_bad, htr_ag⟩⟩
          rw [hbad_true] at hnot_bad; cases hnot_bad
    have hge : ¬ ((Y_cur.filter fun y' =>
        B y' && tr.1.all fun v => y' v (tr.2.1 v) == tr.2.2 v).length * 2 ^ (2 * t) <
        (yFiber tr.1 tr.2.1 tr.2.2).length) := by
      dsimp only [isThinTriple] at hnot_thin
      exact of_decide_eq_false hnot_thin
    have hfilt_eq : (Y_cur.filter fun y' => B y' && tr.1.all fun v => y' v (tr.2.1 v) == tr.2.2 v) =
        (Y_cur.filter fun y' => B y' && I.all fun v => y' v (α v) == ρ v) := by
      congr 1; funext y'; rw [hpred y']
    rw [hfilt_eq, hfib] at hge
    omega

/-- Cleanup record attached to a single node `u` of the `RectDAG`. -/
structure NodeCleanup (N m : Nat) where
  xIn : List (XDom N m)
  yIn : List (YDom N m)
  xErr : List (XDom N m)
  yErr : List (YDom N m)
  xOut : List (XDom N m)
  yOut : List (YDom N m)
  pieces : List (DensePiece N m)

/-- Compute the Alice density carving and Bob fiber cleanup at a single `RectDAGNode`. -/
def cleanupAt {N m : Nat} (d M t : Nat) (hm : 0 < m)
    (nd : RectDAGNode (XDom N m) (YDom N m) (Clause N))
    (xIn : List (XDom N m)) (yIn : List (YDom N m)) : NodeCleanup N m :=
  let R := nd.rect
  let ax := xIn.filter R.A
  let (xErr, pieces) := aliceCarve d M hm ax
  let xOut := xIn.filter fun x => decide (x ∉ xErr)
  let (yErr, yOut) := bobCleanup d t hm R.B yIn
  { xIn := xIn, yIn := yIn, xErr := xErr, yErr := yErr,
    xOut := xOut, yOut := yOut, pieces := pieces }

private theorem xOut_add_xErr_len {N m : Nat}
    (xIn xErr : List (XDom N m)) (hInNd : xIn.Nodup) (hErrNd : xErr.Nodup)
    (hsub : ∀ x ∈ xErr, x ∈ xIn) :
    (xIn.filter fun x => decide (x ∉ xErr)).length + xErr.length = xIn.length := by
  have hperm : (xIn.filter fun x => decide (x ∈ xErr)).Perm xErr := by
    refine (List.perm_ext_iff_of_nodup (hInNd.filter _) hErrNd).mpr fun x => ?_
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub x h, h⟩⟩
  have hcomp : (xIn.filter fun x => decide (x ∈ xErr)).length +
      (xIn.filter fun x => !decide (x ∈ xErr)).length = xIn.length :=
    list_filter_compl_len xIn _
  have hnot_eq : (xIn.filter fun x => !decide (x ∈ xErr)) =
      (xIn.filter fun x => decide (x ∉ xErr)) := by
    congr 1; funext x
    by_cases hx : x ∈ xErr <;> simp [hx]
  rw [hperm.length_eq, hnot_eq] at hcomp
  omega

/-- Reverse-topological suffix sweep over the last `k` nodes of `nodes` (indices
`nodes.length - k, ..., nodes.length - 1`), returning the current remaining `(xCur, yCur)`
together with the `NodeCleanup` list of length `k` aligned with those indices. -/
def sweepSuffix {N m : Nat} (d M t : Nat) (hm : 0 < m)
    (nodes : List (RectDAGNode (XDom N m) (YDom N m) (Clause N))) :
    (k : Nat) → k ≤ nodes.length →
    (List (XDom N m) × List (YDom N m)) × List (NodeCleanup N m)
  | 0, _ => ((allXDom N m, allYDom N m), [])
  | k + 1, hk =>
      let ((xCur, yCur), rest) := sweepSuffix d M t hm nodes k (Nat.le_of_succ_le hk)
      let idx := nodes.length - (k + 1)
      let cl := cleanupAt d M t hm (nodes[idx]'(by omega)) xCur yCur
      ((cl.xOut, cl.yOut), cl :: rest)

private theorem sweepSuffix_length {N m : Nat} (d M t : Nat) (hm : 0 < m)
    (nodes : List (RectDAGNode (XDom N m) (YDom N m) (Clause N))) :
    ∀ (k : Nat) (hk : k ≤ nodes.length), (sweepSuffix d M t hm nodes k hk).2.length = k
  | 0, _ => rfl
  | k + 1, hk => by
      dsimp only [sweepSuffix]
      simp only [List.length_cons, sweepSuffix_length d M t hm nodes k (Nat.le_of_succ_le hk)]

private theorem sweepSuffix_spec {N d M : Nat} (hd1 : 1 ≤ d) (hM2 : 2 ≤ M) :
    let m := M ^ 5
    let hm : 0 < m := Nat.pow_pos (by omega)
    let t := 4 * d * (Nat.log 2 M + 1)
    ∀ (nodes : List (RectDAGNode (XDom N m) (YDom N m) (Clause N)))
      (k : Nat) (hk : k ≤ nodes.length),
      let st := sweepSuffix d M t hm nodes k hk
      let xCur := st.1.1
      let yCur := st.1.2
      let cls := st.2
      xCur.Nodup ∧ yCur.Nodup ∧
      m ^ N * M ^ d ≤ xCur.length * M ^ d + k * m ^ N ∧
      (allYDom N m).length * 2 ^ (2 * t) ≤
        yCur.length * 2 ^ (2 * t) + k * ((2 * (N + 1) * m) ^ d * (allYDom N m).length) ∧
      (∀ (j : Nat) (hj : j < cls.length),
        (∀ x ∈ xCur, x ∈ (cls[j]'hj).xOut) ∧
        (∀ y ∈ yCur, y ∈ (cls[j]'hj).yOut)) ∧
      (∀ (j : Nat) (hj : j < cls.length),
        let cl := cls[j]'hj
        let u := nodes.length - k + j
        let hu : u < nodes.length := by
          have hclen : cls.length = k := sweepSuffix_length d M t hm nodes k hk
          omega
        cl = cleanupAt d M t hm (nodes[u]'hu) cl.xIn cl.yIn ∧
        cl.xIn.Nodup ∧ cl.yIn.Nodup ∧ cl.xOut.Nodup ∧ cl.yOut.Nodup ∧
        (∀ x ∈ cl.xOut, x ∈ cl.xIn) ∧ (∀ y ∈ cl.yOut, y ∈ cl.yIn) ∧
        (∀ (j2 : Nat) (hj2 : j2 < cls.length), j < j2 →
          (∀ x ∈ cl.xIn, x ∈ (cls[j2]'hj2).xOut) ∧
          (∀ y ∈ cl.yIn, y ∈ (cls[j2]'hj2).yOut))) := by
  intro m hm t nodes k
  induction k with
  | zero =>
      intro hk
      refine ⟨allXDom_nodup N m, allYDom_nodup N m, ?_, ?_,
        fun _ hj => by simp [sweepSuffix] at hj,
        fun _ hj => by simp [sweepSuffix] at hj⟩
      · dsimp only [sweepSuffix]; rw [allXDom_length]; simp
      · dsimp only [sweepSuffix]; simp
  | succ k ih =>
      intro hk
      have hk' : k ≤ nodes.length := Nat.le_of_succ_le hk
      obtain ⟨hxNd, hyNd, hxErr_acc, hyErr_acc, hsub_cur, hnode_prev⟩ := ih hk'
      let prev := sweepSuffix d M t hm nodes k hk'
      let xPrev := prev.1.1
      let yPrev := prev.1.2
      let rest := prev.2
      have hrest_len : rest.length = k := sweepSuffix_length d M t hm nodes k hk'
      let idx := nodes.length - (k + 1)
      have hidx_lt : idx < nodes.length := by omega
      let nd := nodes[idx]'hidx_lt
      let cl := cleanupAt d M t hm nd xPrev yPrev
      have haxNd : (xPrev.filter nd.rect.A).Nodup := hxNd.filter _
      have hcarve := aliceCarve_spec (N := N) hd1 hM2 (xPrev.filter nd.rect.A) haxNd
      obtain ⟨hxErr_nd, hxErr_sub_ax, hxErr_sz, _, _⟩ := hcarve
      have hxErr_sub : ∀ x ∈ cl.xErr, x ∈ xPrev := fun x hx =>
        (List.mem_filter.mp (hxErr_sub_ax x hx)).1
      have hxSplit : cl.xOut.length + cl.xErr.length = xPrev.length :=
        xOut_add_xErr_len xPrev cl.xErr hxNd hxErr_nd hxErr_sub
      have hxErr_sz' : cl.xErr.length * M ^ d ≤ m ^ N := hxErr_sz
      have hbob := bobCleanup_spec d t hm nd.rect.B yPrev hyNd
      obtain ⟨hyErr_nd, hyOut_nd, hyOut_sub, hySplit, hyErr_sz, _⟩ := hbob
      have hySplit' : cl.yOut.length + cl.yErr.length = yPrev.length := hySplit
      have hyErr_sz' : cl.yErr.length * 2 ^ (2 * t) ≤ (2 * (N + 1) * m) ^ d * (allYDom N m).length :=
        hyErr_sz
      have hxOut_nd : cl.xOut.Nodup := hxNd.filter _
      have hxOut_sub : ∀ x ∈ cl.xOut, x ∈ xPrev := fun x hx => (List.mem_filter.mp hx).1
      have hxAcc_new : m ^ N * M ^ d ≤ cl.xOut.length * M ^ d + (k + 1) * m ^ N := by
        have hprev : m ^ N * M ^ d ≤ xPrev.length * M ^ d + k * m ^ N := hxErr_acc
        have hstep : xPrev.length * M ^ d ≤ cl.xOut.length * M ^ d + m ^ N := by
          have h1 : xPrev.length * M ^ d = cl.xOut.length * M ^ d + cl.xErr.length * M ^ d := by
            rw [← hxSplit, Nat.add_mul]
          omega
        have hk1 : (k + 1) * m ^ N = k * m ^ N + m ^ N := by rw [Nat.add_mul, Nat.one_mul]
        omega
      have hyAcc_new : (allYDom N m).length * 2 ^ (2 * t) ≤
          cl.yOut.length * 2 ^ (2 * t) + (k + 1) * ((2 * (N + 1) * m) ^ d * (allYDom N m).length) := by
        have hprev : (allYDom N m).length * 2 ^ (2 * t) ≤
            yPrev.length * 2 ^ (2 * t) + k * ((2 * (N + 1) * m) ^ d * (allYDom N m).length) :=
          hyErr_acc
        have hstep : yPrev.length * 2 ^ (2 * t) ≤
            cl.yOut.length * 2 ^ (2 * t) + (2 * (N + 1) * m) ^ d * (allYDom N m).length := by
          have h1 : yPrev.length * 2 ^ (2 * t) =
              cl.yOut.length * 2 ^ (2 * t) + cl.yErr.length * 2 ^ (2 * t) := by
            rw [← hySplit', Nat.add_mul]
          omega
        have hk1 : (k + 1) * ((2 * (N + 1) * m) ^ d * (allYDom N m).length) =
            k * ((2 * (N + 1) * m) ^ d * (allYDom N m).length) +
              (2 * (N + 1) * m) ^ d * (allYDom N m).length := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      change cl.xOut.Nodup ∧ cl.yOut.Nodup ∧ _ ∧ _ ∧ _ ∧ _
      refine ⟨hxOut_nd, hyOut_nd, hxAcc_new, hyAcc_new, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => exact ⟨fun _ hx => hx, fun _ hy => hy⟩
        | succ j' =>
            have hj' : j' < rest.length := by simpa [sweepSuffix] using hj
            obtain ⟨hsx, hsy⟩ := hsub_cur j' hj'
            exact ⟨fun x hx => hsx x (hxOut_sub x hx), fun y hy => hsy y (hyOut_sub y hy)⟩
      · intro j hj
        cases j with
        | zero =>
            have hu_eq : nodes.length - (k + 1) + 0 = idx := by omega
            refine ⟨?_, hxNd, hyNd, hxOut_nd, hyOut_nd, hxOut_sub, hyOut_sub, ?_⟩
            · change cl = cleanupAt d M t hm (nodes[nodes.length - (k + 1) + 0]'_) xPrev yPrev
              dsimp only [cl, nd]; congr 2
            · intro j2 hj2 hlt
              cases j2 with
              | zero => omega
              | succ j2' =>
                  have hj2' : j2' < rest.length := by simpa [sweepSuffix] using hj2
                  exact hsub_cur j2' hj2'
        | succ j' =>
            have hj' : j' < rest.length := by simpa [sweepSuffix] using hj
            obtain ⟨heq, h1, h2, h3, h4, h5, h6, hmono⟩ := hnode_prev j' hj'
            have hu_eq : nodes.length - (k + 1) + (j' + 1) = nodes.length - k + j' := by omega
            refine ⟨?_, h1, h2, h3, h4, h5, h6, ?_⟩
            · change rest[j']'hj' = cleanupAt d M t hm
                (nodes[nodes.length - (k + 1) + (j' + 1)]'_) (rest[j']'hj').xIn (rest[j']'hj').yIn
              convert heq using 2; congr 1
            · intro j2 hj2 hlt
              cases j2 with
              | zero => omega
              | succ j2' =>
                  have hj2' : j2' < rest.length := by simpa [sweepSuffix] using hj2
                  exact hmono j2' hj2' (by omega)

/-! ## Section 4: Width-Bounded `DAGResBuilder` Combinators (`assignClause`, `widthTreeBuild`) -/

/-- Push a weakening step `weaken idx c` onto a `DAGResBuilder`. -/
def pushWeaken {n : Nat} {cnf : CNF n} (b : DAGResBuilder cnf)
    (idx : Nat) (c₀ c : Clause n)
    (hget : b.clauses[idx]? = some c₀) (hsub : ∀ l ∈ c₀, l ∈ c) :
    { p : DAGResBuilder cnf × Nat //
      p.1.steps = b.steps ++ [.weaken idx c] ∧
      (∀ (i : Nat) (cl : Clause n), b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
      p.1.clauses[p.2]? = some c } := by
  have hval : (DAGResStep.weaken idx c).isValid cnf b.clauses = true := by
    dsimp only [DAGResStep.isValid]
    rw [hget]
    exact List.all_eq_true.mpr fun l hl => decide_eq_true (hsub l hl)
  obtain ⟨⟨b', idx'⟩, heq, _, hmono, hg⟩ := b.push (.weaken idx c) hval
  exact ⟨(b', idx'), heq, hmono, hg⟩

/-- The clause falsified precisely by assignments agreeing with `ρ` on every coordinate in `I`:
`assignClause I ρ = { ⟨v, !(ρ v)⟩ | v ∈ I }`. -/
def assignClause {N : Nat} (I : List (Fin N)) (ρ : Fin N → Bool) : Clause N :=
  I.map fun v => ⟨v, !(ρ v)⟩

/-- Width of any clause is at most its list length. -/
theorem clauseWidth_le_length {N : Nat} (c : Clause N) : clauseWidth c ≤ c.length :=
  list_nodup_len_le_of_sub (dedupLits c) c (nodup_dedupLits c) fun _ hl => mem_dedupLits.mp hl

/-- Width of `assignClause I ρ` is at most `I.length`. -/
theorem clauseWidth_assignClause_le {N : Nat} (I : List (Fin N)) (ρ : Fin N → Bool) :
    clauseWidth (assignClause I ρ) ≤ I.length := by
  have h := clauseWidth_le_length (assignClause I ρ)
  simpa [assignClause, List.length_map] using h

private theorem assignClause_congr {N : Nat} :
    ∀ (I : List (Fin N)) {ρ₁ ρ₂ : Fin N → Bool},
      (∀ v ∈ I, ρ₁ v = ρ₂ v) → assignClause I ρ₁ = assignClause I ρ₂
  | [], _, _, _ => rfl
  | v :: vs, _, _, h => by
      dsimp only [assignClause]
      rw [List.map_cons, List.map_cons, h v List.mem_cons_self]
      congr 1
      exact assignClause_congr vs fun w hw => h w (List.mem_cons_of_mem v hw)

private def findSubClauseIdxAux {N : Nat} (target : Clause N) :
    Nat → List (Clause N) → Option Nat
  | _, [] => none
  | off, c :: cs =>
      if c.all fun l => decide (l ∈ target) then some off
      else findSubClauseIdxAux target (off + 1) cs

private theorem findSubClauseIdxAux_some {N : Nat} (target : Clause N) :
    ∀ (off : Nat) (cs : List (Clause N)) (idx : Nat),
      findSubClauseIdxAux target off cs = some idx →
      off ≤ idx ∧ ∃ c, cs[idx - off]? = some c ∧ ∀ l ∈ c, l ∈ target
  | _, [], _, h => by cases h
  | off, c :: cs, idx, h => by
      dsimp only [findSubClauseIdxAux] at h
      by_cases hall : c.all (fun l => decide (l ∈ target)) = true
      · simp only [hall, ↓reduceIte] at h
        obtain rfl := Option.some.inj h
        refine ⟨Nat.le_refl _, c, by simp, fun l hl =>
          of_decide_eq_true (List.all_eq_true.mp hall l hl)⟩
      · simp only [hall, ↓reduceIte] at h
        obtain ⟨hle, c', hget, hsub⟩ := findSubClauseIdxAux_some target (off + 1) cs idx h
        refine ⟨by omega, c', ?_, hsub⟩
        have hpos : idx - off = (idx - (off + 1)) + 1 := by omega
        rw [hpos]
        exact hget

private theorem findSubClauseIdxAux_ne_none {N : Nat} (target : Clause N) :
    ∀ (off : Nat) (cs : List (Clause N)),
      (∃ c ∈ cs, ∀ l ∈ c, l ∈ target) →
      findSubClauseIdxAux target off cs ≠ none
  | _, [], ⟨_, hc, _⟩ => by cases hc
  | off, c :: cs, ⟨c₀, hc₀, hsub⟩ => by
      dsimp only [findSubClauseIdxAux]
      by_cases hall : c.all (fun l => decide (l ∈ target)) = true
      · simp [hall]
      · simp only [hall, ↓reduceIte]
        rcases List.mem_cons.mp hc₀ with rfl | hmem
        · exfalso
          exact hall (List.all_eq_true.mpr fun l hl => decide_eq_true (hsub l hl))
        · exact findSubClauseIdxAux_ne_none target (off + 1) cs ⟨c₀, hmem, hsub⟩

private def findSubClauseIdx {N : Nat} (cs : List (Clause N)) (target : Clause N) : Option Nat :=
  findSubClauseIdxAux target 0 cs

private theorem findSubClauseIdx_spec {N : Nat} (cs : List (Clause N)) (target : Clause N)
    (hex : ∃ c ∈ cs, ∀ l ∈ c, l ∈ target) :
    ∃ (idx : Nat) (c : Clause N),
      findSubClauseIdx cs target = some idx ∧ cs[idx]? = some c ∧ ∀ l ∈ c, l ∈ target := by
  have hne := findSubClauseIdxAux_ne_none target 0 cs hex
  cases hf : findSubClauseIdx cs target with
  | none => exact False.elim (hne hf)
  | some idx =>
      obtain ⟨_, c, hget, hsub⟩ := findSubClauseIdxAux_some target 0 cs idx hf
      exact ⟨idx, c, rfl, by simpa using hget, hsub⟩

private theorem clauses_mem_of_monotone {N : Nat} {F : CNF N} {b b' : DAGResBuilder F}
    (hmono : ∀ (i : Nat) (cl : Clause N), b.clauses[i]? = some cl → b'.clauses[i]? = some cl)
    {c : Clause N} (hc : c ∈ b.clauses) : c ∈ b'.clauses := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have h1 : b.clauses[i]? = some (b.clauses[i]'hi) := List.getElem?_eq_getElem hi
  have h2 := hmono i _ h1
  exact List.mem_of_getElem? h2

private theorem width_push_step {N : Nat} {F : CNF N} {b b' : DAGResBuilder F}
    {s : DAGResStep N} {wMax : Nat}
    (heq : b'.steps = b.steps ++ [s])
    (hb : ∀ st ∈ b.steps, clauseWidth st.clause ≤ wMax)
    (hs : clauseWidth s.clause ≤ wMax) :
    ∀ st ∈ b'.steps, clauseWidth st.clause ≤ wMax := by
  intro st hst
  rw [heq] at hst
  rcases List.mem_append.mp hst with h1 | h2
  · exact hb st h1
  · obtain rfl := List.mem_singleton.mp h2; exact hs

/-- Constructive width-bounded binary resolution tree over variable list `rem`: given `acc`,
`rem` (`acc ∩ rem = ∅`, `acc.length + rem.length ≤ wMax`), and a base proof that every Boolean
extension `σ` matching `ρ` on `baseI ⊆ acc` has some sub-clause of `assignClause (acc ++ rem) σ`
already in `b`, derives `assignClause acc σ` using only steps of width `≤ wMax`. -/
private def widthTreeBuild {N : Nat} {F : CNF N} (wMax : Nat)
    (baseI : List (Fin N)) (ρ : Fin N → Bool) :
    ∀ (rem acc : List (Fin N)),
      rem.Nodup → (∀ v ∈ rem, v ∉ acc) → (∀ v ∈ baseI, v ∈ acc) →
      acc.length + rem.length ≤ wMax →
      (σ : Fin N → Bool) → (∀ v ∈ baseI, σ v = ρ v) →
      (b : DAGResBuilder F) → (∀ st ∈ b.steps, clauseWidth st.clause ≤ wMax) →
      (∀ τ : Fin N → Bool, (∀ v ∈ acc, τ v = σ v) →
        ∃ c ∈ b.clauses, ∀ l ∈ c, l ∈ assignClause (acc ++ rem) τ) →
      { p : DAGResBuilder F × Nat //
        (∀ st ∈ p.1.steps, clauseWidth st.clause ≤ wMax) ∧
        (∀ (i : Nat) (cl : Clause N), b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
        p.1.clauses[p.2]? = some (assignClause acc σ) }
  | [], acc, _, _, _, hlen, σ, _, b, hbw, hbase => by
      have hex : ∃ c ∈ b.clauses, ∀ l ∈ c, l ∈ assignClause acc σ := by
        simpa using hbase σ (fun _ _ => rfl)
      have hne := findSubClauseIdxAux_ne_none (assignClause acc σ) 0 b.clauses hex
      cases hf : findSubClauseIdx b.clauses (assignClause acc σ) with
      | none => exact False.elim (hne hf)
      | some idx =>
          have hsp := findSubClauseIdxAux_some (assignClause acc σ) 0 b.clauses idx hf
          have hget : ∃ c, b.clauses[idx]? = some c ∧ ∀ l ∈ c, l ∈ assignClause acc σ := by
            simpa using hsp.2
          cases hg : b.clauses[idx]? with
          | none =>
              exfalso; obtain ⟨c, hc, _⟩ := hget; rw [hg] at hc; cases hc
          | some c₀ =>
              have hsub : ∀ l ∈ c₀, l ∈ assignClause acc σ := by
                obtain ⟨c, hc, hs⟩ := hget
                rw [hg] at hc; cases Option.some.inj hc; exact hs
              obtain ⟨⟨b', outIdx⟩, heq, hmono, hout⟩ :=
                pushWeaken b idx c₀ (assignClause acc σ) hg hsub
              have hbw' : ∀ st ∈ b'.steps, clauseWidth st.clause ≤ wMax :=
                width_push_step heq hbw (Nat.le_trans (clauseWidth_assignClause_le acc σ) (by
                  simp at hlen; omega))
              exact ⟨(b', outIdx), hbw', hmono, hout⟩
  | v :: vs, acc, hrem_nd, hdisj, hbaseSub, hlen, σ, hσ_ag, b, hbw, hbase => by
      obtain ⟨hv_not_vs, hvs_nd⟩ := List.nodup_cons.mp hrem_nd
      have hv_not_acc : v ∉ acc := hdisj v List.mem_cons_self
      have hdisj' : ∀ w ∈ vs, w ∉ v :: acc := by
        intro w hw hmem
        rcases List.mem_cons.mp hmem with rfl | hacc
        · exact hv_not_vs hw
        · exact hdisj w (List.mem_cons_of_mem v hw) hacc
      have hbaseSub' : ∀ w ∈ baseI, w ∈ v :: acc := fun w hw =>
        List.mem_cons_of_mem v (hbaseSub w hw)
      have hlen' : (v :: acc).length + vs.length ≤ wMax := by
        simp only [List.length_cons] at hlen ⊢; omega
      have hmem_perm : ∀ (τ : Fin N → Bool) (l : Lit N),
          l ∈ assignClause (acc ++ v :: vs) τ → l ∈ assignClause ((v :: acc) ++ vs) τ := by
        intro τ l hl
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hl
        refine List.mem_map.mpr ⟨w, ?_, rfl⟩
        rcases List.mem_append.mp hw with h1 | h2
        · exact List.mem_append_left vs (List.mem_cons_of_mem v h1)
        · rcases List.mem_cons.mp h2 with rfl | hvs
          · exact List.mem_append_left vs List.mem_cons_self
          · exact List.mem_append_right (v :: acc) hvs
      let σF : Fin N → Bool := fun w => if w = v then false else σ w
      let σT : Fin N → Bool := fun w => if w = v then true else σ w
      have hσF_base : ∀ w ∈ baseI, σF w = ρ w := fun w hw => by
        have hne : w ≠ v := fun h => hv_not_acc (h ▸ hbaseSub w hw)
        dsimp only [σF]; simp only [hne, ↓reduceIte]; exact hσ_ag w hw
      have hσT_base : ∀ w ∈ baseI, σT w = ρ w := fun w hw => by
        have hne : w ≠ v := fun h => hv_not_acc (h ▸ hbaseSub w hw)
        dsimp only [σT]; simp only [hne, ↓reduceIte]; exact hσ_ag w hw
      have hbaseF : ∀ τ : Fin N → Bool, (∀ w ∈ v :: acc, τ w = σF w) →
          ∃ c ∈ b.clauses, ∀ l ∈ c, l ∈ assignClause ((v :: acc) ++ vs) τ := by
        intro τ hτ
        have hτacc : ∀ w ∈ acc, τ w = σ w := fun w hw => by
          have hne : w ≠ v := fun h => hv_not_acc (h ▸ hw)
          have h1 := hτ w (List.mem_cons_of_mem v hw)
          dsimp only [σF] at h1; simpa [hne] using h1
        obtain ⟨c, hc, hsub⟩ := hbase τ hτacc
        exact ⟨c, hc, fun l hl => hmem_perm τ l (hsub l hl)⟩
      obtain ⟨⟨b1, iL⟩, hbw1, hmono1, hgL⟩ :=
        widthTreeBuild wMax baseI ρ vs (v :: acc) hvs_nd hdisj' hbaseSub' hlen'
          σF hσF_base b hbw hbaseF
      have hbaseT : ∀ τ : Fin N → Bool, (∀ w ∈ v :: acc, τ w = σT w) →
          ∃ c ∈ b1.clauses, ∀ l ∈ c, l ∈ assignClause ((v :: acc) ++ vs) τ := by
        intro τ hτ
        have hτacc : ∀ w ∈ acc, τ w = σ w := fun w hw => by
          have hne : w ≠ v := fun h => hv_not_acc (h ▸ hw)
          have h1 := hτ w (List.mem_cons_of_mem v hw)
          dsimp only [σT] at h1; simpa [hne] using h1
        obtain ⟨c, hc, hsub⟩ := hbase τ hτacc
        exact ⟨c, clauses_mem_of_monotone hmono1 hc, fun l hl => hmem_perm τ l (hsub l hl)⟩
      obtain ⟨⟨b2, iR⟩, hbw2, hmono2, hgR⟩ :=
        widthTreeBuild wMax baseI ρ vs (v :: acc) hvs_nd hdisj' hbaseSub' hlen'
          σT hσT_base b1 hbw1 hbaseT
      have hgL2 : b2.clauses[iL]? = some (assignClause (v :: acc) σF) := hmono2 iL _ hgL
      have hcL_eq : assignClause (v :: acc) σF = ⟨v, true⟩ :: assignClause acc σ := by
        dsimp only [assignClause]
        rw [List.map_cons]
        have hhd : (⟨v, !(σF v)⟩ : Lit N) = ⟨v, true⟩ := by simp [σF]
        rw [hhd]
        congr 1
        exact assignClause_congr acc fun w hw => by
          have hne : w ≠ v := fun h => hv_not_acc (h ▸ hw)
          simp [σF, hne]
      have hcR_eq : assignClause (v :: acc) σT = ⟨v, false⟩ :: assignClause acc σ := by
        dsimp only [assignClause]
        rw [List.map_cons]
        have hhd : (⟨v, !(σT v)⟩ : Lit N) = ⟨v, false⟩ := by simp [σT]
        rw [hhd]
        congr 1
        exact assignClause_congr acc fun w hw => by
          have hne : w ≠ v := fun h => hv_not_acc (h ▸ hw)
          simp [σT, hne]
      rw [hcL_eq] at hgL2
      rw [hcR_eq] at hgR
      have hval : (DAGResStep.resolve v iL iR (assignClause acc σ)).isValid F b2.clauses = true := by
        dsimp only [DAGResStep.isValid]
        rw [hgL2, hgR]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨List.mem_cons_self, List.mem_cons_self⟩, fun l hl => ?_⟩, fun l hl => ?_⟩
        · rcases List.mem_cons.mp hl with rfl | htail
          · exact Or.inl rfl
          · exact Or.inr htail
        · rcases List.mem_cons.mp hl with rfl | htail
          · exact Or.inl rfl
          · exact Or.inr htail
      obtain ⟨⟨b3, outIdx⟩, heq3, _, hmono3, hg3⟩ :=
        b2.push (.resolve v iL iR (assignClause acc σ)) hval
      have hbw3 : ∀ st ∈ b3.steps, clauseWidth st.clause ≤ wMax :=
        width_push_step heq3 hbw2 (Nat.le_trans (clauseWidth_assignClause_le acc σ) (by
          simp at hlen; omega))
      exact ⟨(b3, outIdx), hbw3,
        fun i cl hi => hmono3 i cl (hmono2 i cl (hmono1 i cl hi)), hg3⟩

/-! ## Section 5: GGKS Width Simulation & Master Lifting Theorem -/

/-- Active Bob subset `B_u ∩ Y_in(u) ∩ yFiber P.I P.α ρ` associated with piece `P` and partial
truth assignment `ρ`. -/
def activeBobSet {N m : Nat} (B : YDom N m → Bool) (yIn : List (YDom N m))
    (P : DensePiece N m) (ρ : Fin N → Bool) : List (YDom N m) :=
  yIn.filter fun y => B y && P.I.all fun v => y v (P.α v) == ρ v

/-- Boolean test checking whether `(P, ρ)` is active at node `u` (`|yFiber P.I P.α ρ| ≤ |B1| * 2^(2t)`). -/
def isActivePair {N m : Nat} (t : Nat) (B : YDom N m → Bool) (yIn : List (YDom N m))
    (P : DensePiece N m) (ρ : Fin N → Bool) : Bool :=
  decide ((yFiber P.I P.α ρ).length ≤ (activeBobSet B yIn P ρ).length * 2 ^ (2 * t))

/-- Leaf clause containment lemma: for any active `(P, ρ)` at a leaf node carrying clause `c_u`,
every literal of `c_u` belongs to `assignClause P.I ρ`, and `c_u ∈ F`. -/
private theorem ggks_leaf_clause_subset {N d M : Nat} {F : CNF N}
    (hN : 1 ≤ N) (hdN : d ≤ N) (hM : 512 * N ≤ M)
    (R : Rect (XDom N (M ^ 5)) (YDom N (M ^ 5))) (c_u : Clause N)
    (hleaf : ∀ x y, R.mem x y = true → liftedSearchCNF F (M ^ 5) x y c_u)
    (yIn : List (YDom N (M ^ 5))) (hyIn_nd : yIn.Nodup)
    (P : DensePiece N (M ^ 5)) (ρ : Fin N → Bool)
    (hP_Ind : P.I.Nodup) (hP_end : P.elems.Nodup) (hP_ne : P.elems ≠ [])
    (hP_A : ∀ x ∈ P.elems, R.A x = true)
    (hP_fix : ∀ x ∈ P.elems, ∀ v ∈ P.I, x v = P.α v)
    (hP_md : MDense P.elems ((List.finRange N).filter fun v => decide (v ∉ P.I)) M)
    (hact : isActivePair (4 * d * (Nat.log 2 M + 1)) R.B yIn P ρ = true) :
    c_u ∈ F ∧ ∀ l ∈ c_u, l ∈ assignClause P.I ρ := by
  let m := M ^ 5
  let t := 4 * d * (Nat.log 2 M + 1)
  let B1 := activeBobSet R.B yIn P ρ
  have hB1_big0 : (yFiber P.I P.α ρ).length ≤ B1.length * 2 ^ (2 * t) := of_decide_eq_true hact
  have hB1_big : (yFiber P.I P.α ρ).length ≤ B1.length * 2 ^ (2 * t + 1) := by
    have hle : 2 ^ (2 * t) ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.le_trans hB1_big0 (Nat.mul_le_mul_left _ hle)
  have hB1_pos : 0 < B1.length := by
    have hfpos := yFiber_length_pos P.I hP_Ind P.α ρ
    by_contra h0
    have heq : B1.length = 0 := by omega
    rw [heq, Nat.zero_mul] at hB1_big0; omega
  obtain ⟨x0, hx0⟩ := List.exists_mem_of_length_pos (List.length_pos_of_ne_nil hP_ne)
  obtain ⟨y0, hy0⟩ := List.exists_mem_of_length_pos hB1_pos
  have hmem_leaf : ∀ x ∈ P.elems, ∀ y ∈ B1, c_u ∈ F ∧ c_u.eval (indAssign x y) = false := by
    intro x hx y hy
    have hBy : R.B y = true := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hy).2).1
    exact hleaf x y ((Rect.mem_eq_true_iff R x y).mpr ⟨hP_A x hx, hBy⟩)
  have hcF : c_u ∈ F := (hmem_leaf x0 hx0 y0 hy0).1
  refine ⟨hcF, fun l hl => ?_⟩
  let J := (List.finRange N).filter fun v => decide (v ∉ P.I)
  have hvar_in : l.var ∈ P.I := by
    by_contra hv_not
    have hvJ : l.var ∈ J := List.mem_filter.mpr ⟨List.mem_finRange l.var, decide_eq_true hv_not⟩
    let U : List (TaggedX N m) := P.elems.map fun x => ⟨x, [l.var], fun _ => l.sign⟩
    have hUx_eq : U.map TaggedX.x = P.elems := by
      dsimp only [U]; rw [List.map_map]; exact List.map_id P.elems
    have hUlen : U.length = P.elems.length := List.length_map _
    have hB1sub : ∀ y ∈ B1, y ∈ yFiber P.I P.α ρ := fun y hy =>
      List.mem_filter.mpr ⟨mem_allYDom y, (Bool.and_eq_true_iff.mp (List.mem_filter.mp hy).2).2⟩
    have hproj := realProtocol_projection_lemma P.I J M t P.α ρ P.elems B1 U
      hP_Ind (fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2) (by omega)
      hP_md hP_ne (hyIn_nd.filter _) hB1sub hB1_big
      (by rw [hUx_eq]; exact hP_end)
      (fun u hu => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu; exact hx)
      (by omega)
      (fun u hu => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu
        exact ⟨by simp, List.nodup_singleton _, fun w hw => by
          obtain rfl := List.mem_singleton.mp hw; exact hvJ⟩)
      (ggks_hMbound hN hdN hM)
    obtain ⟨u, huU, hgood⟩ := hproj
    obtain ⟨x, hxP, rfl⟩ := List.mem_map.mp huU
    have hfpos : 0 < (B1.filter fun y => [l.var].all fun v => y v (x v) == l.sign).length := by
      by_contra h0
      have heq : (B1.filter fun y => [l.var].all fun v => y v (x v) == l.sign).length = 0 := by omega
      rw [heq, Nat.mul_zero] at hgood; omega
    obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos hfpos
    obtain ⟨hyB1, hyag⟩ := List.mem_filter.mp hy
    have hl_true : l.eval (indAssign x y) = true := by
      dsimp only [Lit.eval, indAssign, indexGadget]
      simpa using hyag
    have hc_true : c_u.eval (indAssign x y) = true :=
      (Clause.eval_eq_true_iff c_u _).mpr ⟨l, hl, hl_true⟩
    have hc_false := (hmem_leaf x hxP y hyB1).2
    rw [hc_true] at hc_false; cases hc_false
  have hsign : l.sign = !(ρ l.var) := by
    have hxf : x0 l.var = P.α l.var := hP_fix x0 hx0 l.var hvar_in
    have hyag : y0 l.var (P.α l.var) = ρ l.var :=
      eq_of_beq (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hy0).2).2
        l.var hvar_in)
    have hc_false := (hmem_leaf x0 hx0 y0 hy0).2
    have hl_false : l.eval (indAssign x0 y0) = false := by
      cases hle : l.eval (indAssign x0 y0) with
      | false => rfl
      | true =>
          have hct := (Clause.eval_eq_true_iff c_u _).mpr ⟨l, hl, hle⟩
          rw [hct] at hc_false; cases hc_false
    dsimp only [Lit.eval, indAssign, indexGadget] at hl_false
    rw [hxf, hyag] at hl_false
    cases hρv : ρ l.var <;> cases hs : l.sign <;> simp [hρv, hs] at hl_false ⊢
  refine List.mem_map.mpr ⟨l.var, hvar_in, ?_⟩
  cases l with
  | mk v s =>
      dsimp only at hsign ⊢
      rw [hsign]

/-- Search `allBoolOn K` for a partial truth assignment unrealized by any `y ∈ B1` on `K` at `x`. -/
def findMissingAssign {N m : Nat} (B1 : List (YDom N m)) (K : List (Fin N)) (x : XDom N m) :
    Option (Fin N → Bool) :=
  (allBoolOn K).find? fun z => B1.all fun y => !(K.all fun v => y v (x v) == z v)

/-- Search `P` for an Alice input `x₀` whose Bob fiber `B1` realizes every truth assignment on
`Kfn x₀`. -/
def findGoodX {N m : Nat} (B1 : List (YDom N m)) (Kfn : XDom N m → List (Fin N))
    (P : List (XDom N m)) : Option (XDom N m) :=
  P.find? fun x => (findMissingAssign B1 (Kfn x) x).isNone

/-- Choice-free existence of a full-projection Alice input `x₀ ∈ P.elems` via
`realProtocol_projection_lemma`: `findGoodX B1 Kfn P.elems` always succeeds. -/
private theorem ggks_findGoodX_some {N d M : Nat}
    (hN : 1 ≤ N) (hdN : d ≤ N) (hM : 512 * N ≤ M)
    (P : DensePiece N (M ^ 5)) (ρ : Fin N → Bool)
    (B1 : List (YDom N (M ^ 5)))
    (hP_Ind : P.I.Nodup) (hP_end : P.elems.Nodup) (hP_ne : P.elems ≠ [])
    (hP_md : MDense P.elems ((List.finRange N).filter fun v => decide (v ∉ P.I)) M)
    (hB1_nd : B1.Nodup) (hB1_sub : ∀ y ∈ B1, y ∈ yFiber P.I P.α ρ)
    (hB1_big0 : (yFiber P.I P.α ρ).length ≤ B1.length * 2 ^ (2 * (4 * d * (Nat.log 2 M + 1))))
    (Kfn : XDom N (M ^ 5) → List (Fin N))
    (hK_spec : ∀ x ∈ P.elems, (Kfn x).Nodup ∧ ∀ v ∈ Kfn x, v ∉ P.I) :
    ∃ x₀ ∈ P.elems,
      findGoodX B1 Kfn P.elems = some x₀ ∧
      ∀ z : Fin N → Bool, ∃ y ∈ B1, ∀ v ∈ Kfn x₀, y v (x₀ v) = z v := by
  let m := M ^ 5
  let t := 4 * d * (Nat.log 2 M + 1)
  have hB1_pos : 0 < B1.length := by
    have hfpos := yFiber_length_pos P.I hP_Ind P.α ρ
    by_contra h0
    have heq : B1.length = 0 := by omega
    rw [heq, Nat.zero_mul] at hB1_big0; omega
  have hB1_big : (yFiber P.I P.α ρ).length ≤ B1.length * 2 ^ (2 * t + 1) := by
    have hle : 2 ^ (2 * t) ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.le_trans hB1_big0 (Nat.mul_le_mul_left _ hle)
  cases hfg : findGoodX B1 Kfn P.elems with
  | some x₀ =>
      have hx₀P : x₀ ∈ P.elems := List.mem_of_find?_eq_some hfg
      have hnone_b : (findMissingAssign B1 (Kfn x₀) x₀).isNone = true :=
        List.find?_some (p := fun x => (findMissingAssign B1 (Kfn x) x).isNone) hfg
      have hnone : findMissingAssign B1 (Kfn x₀) x₀ = none := by
        cases h : findMissingAssign B1 (Kfn x₀) x₀ with
        | none => rfl
        | some _ => rw [h] at hnone_b; cases hnone_b
      refine ⟨x₀, hx₀P, rfl, fun z => ?_⟩
      obtain ⟨z', hz'mem, hz'ag⟩ := exists_mem_allBoolOn_agree (Kfn x₀) (hK_spec x₀ hx₀P).1 z
      have hnot_all : ¬ ((B1.all fun y => !((Kfn x₀).all fun v => y v (x₀ v) == z' v)) = true) :=
        List.find?_eq_none.mp hnone z' hz'mem
      cases hf : B1.find? (fun y => (Kfn x₀).all fun v => y v (x₀ v) == z' v) with
      | none =>
          exfalso
          have htrue : (B1.all fun y => !((Kfn x₀).all fun v => y v (x₀ v) == z' v)) = true := by
            rw [List.all_eq_true]
            intro y hy
            have hyf := List.find?_eq_none.mp hf y hy
            cases hka : (Kfn x₀).all (fun v => y v (x₀ v) == z' v) with
            | false => rfl
            | true => simp [hka] at hyf
          exact hnot_all htrue
      | some y =>
          refine ⟨y, List.mem_of_find?_eq_some hf, fun v hv => ?_⟩
          have hall_y : ((Kfn x₀).all fun v => y v (x₀ v) == z' v) = true :=
            List.find?_some (p := fun (y : YDom N m) => (Kfn x₀).all fun v => y v (x₀ v) == z' v) hf
          have hag := eq_of_beq (List.all_eq_true.mp hall_y v hv)
          rw [hag, hz'ag v hv]
  | none =>
      exfalso
      let badZ : XDom N m → (Fin N → Bool) := fun x =>
        match findMissingAssign B1 (Kfn x) x with
        | some z => z
        | none => fun _ => false
      have hall_some : ∀ x ∈ P.elems,
          findMissingAssign B1 (Kfn x) x = some (badZ x) ∧
          (B1.filter fun y => (Kfn x).all fun v => y v (x v) == badZ x v).length = 0 := by
        intro x hx
        have hnot_none := List.find?_eq_none.mp hfg x hx
        cases hfm : findMissingAssign B1 (Kfn x) x with
        | none => simp [hfm] at hnot_none
        | some z =>
            have hbad_eq : badZ x = z := by dsimp only [badZ]; rw [hfm]
            rw [hbad_eq]
            refine ⟨rfl, ?_⟩
            have hall_f := List.find?_some hfm
            have hfilt_nil : (B1.filter fun y => (Kfn x).all fun v => y v (x v) == z v) = [] := by
              rw [List.filter_eq_nil_iff]
              intro y hy
              have hyf := List.all_eq_true.mp hall_f y hy
              cases hka : (Kfn x).all (fun v => y v (x v) == z v) with
              | false => simp
              | true => simp [hka] at hyf
            rw [hfilt_nil]; rfl
      have hall_Kne : ∀ x ∈ P.elems, Kfn x ≠ [] := by
        intro x hx hnil
        have hlen0 := (hall_some x hx).2
        have hfilt_all : (B1.filter fun y => (Kfn x).all fun v => y v (x v) == badZ x v) = B1 := by
          simp [hnil]
        rw [hfilt_all] at hlen0
        omega
      let J := (List.finRange N).filter fun v => decide (v ∉ P.I)
      let U : List (TaggedX N m) := P.elems.map fun x => ⟨x, Kfn x, badZ x⟩
      have hUx_eq : U.map TaggedX.x = P.elems := by
        dsimp only [U]; rw [List.map_map]; exact List.map_id P.elems
      have hUlen : U.length = P.elems.length := List.length_map _
      have hproj := realProtocol_projection_lemma P.I J M t P.α ρ P.elems B1 U
        hP_Ind (fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2) (by omega)
        hP_md hP_ne hB1_nd hB1_sub hB1_big
        (by rw [hUx_eq]; exact hP_end)
        (fun u hu => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu; exact hx)
        (by omega)
        (fun u hu => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
          exact ⟨hall_Kne x hx, (hK_spec x hx).1, fun v hv =>
            List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true ((hK_spec x hx).2 v hv)⟩⟩)
        (ggks_hMbound hN hdN hM)
      obtain ⟨u, huU, hgood⟩ := hproj
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp huU
      have hlen0 := (hall_some x hx).2
      dsimp only at hgood
      rw [hlen0, Nat.mul_zero] at hgood
      omega

/-- Find the carved piece at child node cleanup `cl` containing Alice input `x`. -/
def childPieceOf {N m : Nat} (cl : NodeCleanup N m) (x : XDom N m) : Option (DensePiece N m) :=
  cl.pieces.find? fun q => decide (x ∈ q.elems)

/-- Extra coordinates fixed by children `clL, clR` for Alice input `x` outside parent set `baseI`. -/
def extraChildCoords {N m : Nat} (clL clR : NodeCleanup N m) (baseI : List (Fin N))
    (x : XDom N m) : List (Fin N) :=
  let iL := match childPieceOf clL x with | some q => q.I | none => []
  let iR := match childPieceOf clR x with | some q => q.I | none => []
  (dedupList (iL ++ iR)).filter fun v => decide (v ∉ baseI)

private theorem extraChildCoords_spec {N m d : Nat} (clL clR : NodeCleanup N m)
    (baseI : List (Fin N)) (x : XDom N m)
    (hL : ∀ q ∈ clL.pieces, q.I.length < d) (hR : ∀ q ∈ clR.pieces, q.I.length < d) :
    (extraChildCoords clL clR baseI x).Nodup ∧
    (∀ v ∈ extraChildCoords clL clR baseI x, v ∉ baseI) ∧
    (extraChildCoords clL clR baseI x).length ≤ 2 * d ∧
    (∀ q, childPieceOf clL x = some q →
      ∀ v ∈ q.I, v ∈ baseI ++ extraChildCoords clL clR baseI x) ∧
    (∀ q, childPieceOf clR x = some q →
      ∀ v ∈ q.I, v ∈ baseI ++ extraChildCoords clL clR baseI x) := by
  dsimp only [extraChildCoords]
  set iL := match childPieceOf clL x with | some q => q.I | none => []
  set iR := match childPieceOf clR x with | some q => q.I | none => []
  have hiL : iL.length ≤ d := by
    dsimp only [iL]
    cases hf : childPieceOf clL x with
    | none => exact Nat.zero_le d
    | some q => exact Nat.le_of_lt (hL q (List.mem_of_find?_eq_some hf))
  have hiR : iR.length ≤ d := by
    dsimp only [iR]
    cases hf : childPieceOf clR x with
    | none => exact Nat.zero_le d
    | some q => exact Nat.le_of_lt (hR q (List.mem_of_find?_eq_some hf))
  refine ⟨(dedupList_nodup _).filter _,
    fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2,
    ?_, ?_, ?_⟩
  · have h1 := List.length_filter_le (fun v => decide (v ∉ baseI)) (dedupList (iL ++ iR))
    have h2 := dedupList_length_le (iL ++ iR)
    rw [List.length_append] at h2
    omega
  · intro q hq v hv
    by_cases hvb : v ∈ baseI
    · exact List.mem_append_left _ hvb
    · refine List.mem_append_right _ (List.mem_filter.mpr ⟨(mem_dedupList _ v).mpr ?_,
        decide_eq_true hvb⟩)
      apply List.mem_append_left
      dsimp only [iL]; rw [hq]; exact hv
  · intro q hq v hv
    by_cases hvb : v ∈ baseI
    · exact List.mem_append_left _ hvb
    · refine List.mem_append_right _ (List.mem_filter.mpr ⟨(mem_dedupList _ v).mpr ?_,
        decide_eq_true hvb⟩)
      apply List.mem_append_right
      dsimp only [iR]; rw [hq]; exact hv

/-- Compute the finite list of all active `(P, ρ)` pairs at a node cleanup `cl` (`ρ ∈ allBoolOn P.I`). -/
def activePairsAt {N m : Nat} (t : Nat) (B : YDom N m → Bool) (cl : NodeCleanup N m) :
    List (DensePiece N m × (Fin N → Bool)) :=
  cl.pieces.flatMap fun P =>
    (allBoolOn P.I).filterMap fun ρ =>
      if isActivePair t B cl.yIn P ρ then some (P, ρ) else none

private theorem mem_activePairsAt_of_active {N m : Nat} (t : Nat) (B : YDom N m → Bool)
    (cl : NodeCleanup N m) (P : DensePiece N m) (hP : P ∈ cl.pieces) (hInd : P.I.Nodup)
    (ρ : Fin N → Bool) (hact : isActivePair t B cl.yIn P ρ = true) :
    ∃ ρ' : Fin N → Bool,
      (P, ρ') ∈ activePairsAt t B cl ∧
      (∀ v ∈ P.I, ρ' v = ρ v) ∧
      assignClause P.I ρ' = assignClause P.I ρ := by
  obtain ⟨ρ', hρ'mem, hρ'ag⟩ := exists_mem_allBoolOn_agree P.I hInd ρ
  have hpred : ∀ y : YDom N m,
      (P.I.all fun v => y v (P.α v) == ρ' v) = (P.I.all fun v => y v (P.α v) == ρ v) :=
    fun y => yFiber_pred_eq (List.Perm.refl _) (fun _ _ => rfl) hρ'ag y
  have hact' : isActivePair t B cl.yIn P ρ' = true := by
    have hact_le := of_decide_eq_true hact
    apply decide_eq_true
    have hf1 : yFiber P.I P.α ρ' = yFiber P.I P.α ρ := by
      dsimp only [yFiber]; congr 1; funext y; exact hpred y
    have hf2 : activeBobSet B cl.yIn P ρ' = activeBobSet B cl.yIn P ρ := by
      dsimp only [activeBobSet]; congr 1; funext y; rw [hpred y]
    rw [hf1, hf2]; exact hact_le
  refine ⟨ρ', ?_, hρ'ag, assignClause_congr P.I hρ'ag⟩
  dsimp only [activePairsAt]
  refine List.mem_flatMap.mpr ⟨P, hP, List.mem_filterMap.mpr ⟨ρ', hρ'mem, ?_⟩⟩
  simp [hact']

private theorem activePairsAt_mem_spec {N m : Nat} (t : Nat) (B : YDom N m → Bool)
    (cl : NodeCleanup N m) {P : DensePiece N m} {ρ : Fin N → Bool}
    (hmem : (P, ρ) ∈ activePairsAt t B cl) :
    P ∈ cl.pieces ∧ isActivePair t B cl.yIn P ρ = true := by
  dsimp only [activePairsAt] at hmem
  obtain ⟨P0, hP0, hfm⟩ := List.mem_flatMap.mp hmem
  obtain ⟨ρ0, _, hif⟩ := List.mem_filterMap.mp hfm
  by_cases ha : isActivePair t B cl.yIn P0 ρ0 = true
  · simp only [ha, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hif
    obtain ⟨rfl, rfl⟩ := hif
    exact ⟨hP0, ha⟩
  · simp only [ha, ↓reduceIte] at hif; cases hif

/-- Derive `assignClause P.I ρ` for a single active pair `(P, ρ)` at node `u`, maintaining step
width `≤ 3 * d` and monotonicity of previously derived clauses. -/
private def processOneActive {N d M : Nat} {F : CNF N}
    (hN : 1 ≤ N) (hd1 : 1 ≤ d) (hdN : d ≤ N) (hM : 512 * N ≤ M)
    (D : RectDAG (XDom N (M ^ 5)) (YDom N (M ^ 5)) (Clause N) (liftedSearchCNF F (M ^ 5)))
    (cls : List (NodeCleanup N (M ^ 5)))
    (hcls_len : cls.length = D.nodes.length)
    (hcls_eq : ∀ (v : Nat) (hv : v < D.nodes.length),
      let cl := cls[v]'(by omega)
      cl = cleanupAt d M (4 * d * (Nat.log 2 M + 1)) (Nat.pow_pos (by omega))
        (D.nodes[v]'hv) cl.xIn cl.yIn ∧
      cl.xIn.Nodup ∧ cl.yIn.Nodup ∧ cl.xOut.Nodup ∧ cl.yOut.Nodup ∧
      (∀ x ∈ cl.xOut, x ∈ cl.xIn) ∧ (∀ y ∈ cl.yOut, y ∈ cl.yIn) ∧
      (∀ (w : Nat) (hw : w < D.nodes.length), v < w →
        (∀ x ∈ cl.xIn, x ∈ (cls[w]'(by omega)).xOut) ∧
        (∀ y ∈ cl.yIn, y ∈ (cls[w]'(by omega)).yOut)))
    (u : Nat) (hu : u < D.nodes.length)
    (P : DensePiece N (M ^ 5)) (ρ : Fin N → Bool)
    (hP : P ∈ (cls[u]'(by omega)).pieces)
    (hact : isActivePair (4 * d * (Nat.log 2 M + 1)) (D.nodes[u]'hu).rect.B
      (cls[u]'(by omega)).yIn P ρ = true)
    (b : DAGResBuilder F)
    (hbw : ∀ st ∈ b.steps, clauseWidth st.clause ≤ 3 * d)
    (hchildren : ∀ (w : Nat) (hw : w < D.nodes.length), u < w →
      ∀ q ∈ (cls[w]'(by omega)).pieces, ∀ σ : Fin N → Bool,
        isActivePair (4 * d * (Nat.log 2 M + 1)) (D.nodes[w]'hw).rect.B
          (cls[w]'(by omega)).yIn q σ = true →
        assignClause q.I σ ∈ b.clauses) :
    { b' : DAGResBuilder F //
      (∀ st ∈ b'.steps, clauseWidth st.clause ≤ 3 * d) ∧
      (∀ (i : Nat) (cl : Clause N), b.clauses[i]? = some cl → b'.clauses[i]? = some cl) ∧
      assignClause P.I ρ ∈ b'.clauses } := by
  let m := M ^ 5
  let hm : 0 < m := Nat.pow_pos (by omega)
  let t := 4 * d * (Nat.log 2 M + 1)
  have hM2 : 2 ≤ M := by omega
  let clu := cls[u]'(by omega)
  obtain ⟨hclu_eq, hclu_xIn, hclu_yIn, _, _, _, _, hclu_mono⟩ := hcls_eq u hu
  have hcarve_u := aliceCarve_spec (N := N) hd1 hM2
    (clu.xIn.filter (D.nodes[u]'hu).rect.A) (hclu_xIn.filter _)
  have hP_in_carve : P ∈ (aliceCarve d M hm (clu.xIn.filter (D.nodes[u]'hu).rect.A)).2 := by
    have hp_eq : clu.pieces = (aliceCarve d M hm (clu.xIn.filter (D.nodes[u]'hu).rect.A)).2 :=
      congrArg NodeCleanup.pieces hclu_eq
    rwa [← hp_eq]
  obtain ⟨hP_Ind, hP_Ilt, hP_end, hP_ne, hP_subAx, hP_fix, hP_md⟩ := hcarve_u.2.2.2.2 P hP_in_carve
  have hP_A : ∀ x ∈ P.elems, (D.nodes[u]'hu).rect.A x = true := fun x hx =>
    (List.mem_filter.mp (hP_subAx x hx)).2
  have hP_xIn : ∀ x ∈ P.elems, x ∈ clu.xIn := fun x hx =>
    (List.mem_filter.mp (hP_subAx x hx)).1
  have hdag_u := D.dag_valid u hu
  cases hnd : D.nodes[u]'hu with
  | leaf R_u c_u =>
      have hleaf : ∀ x y, R_u.mem x y = true → liftedSearchCNF F m x y c_u := by
        simpa [hnd] using hdag_u
      have hP_A' : ∀ x ∈ P.elems, R_u.A x = true := by simpa [hnd, RectDAGNode.rect] using hP_A
      have hact' : isActivePair t R_u.B clu.yIn P ρ = true := by
        simpa [hnd, RectDAGNode.rect] using hact
      obtain ⟨hcF, hcSub⟩ := ggks_leaf_clause_subset hN hdN hM R_u c_u hleaf
        clu.yIn hclu_yIn P ρ hP_Ind hP_end hP_ne hP_A' hP_fix hP_md hact'
      obtain ⟨⟨b1, iAx⟩, heq1, _, hmono1, hgAx⟩ :=
        b.push (.axiomClause c_u) (by dsimp only [DAGResStep.isValid]; exact decide_eq_true hcF)
      have hcw_cu : clauseWidth c_u ≤ 3 * d := by
        have h1 : clauseWidth c_u ≤ clauseWidth (assignClause P.I ρ) := clauseWidth_subset_le hcSub
        have h2 := clauseWidth_assignClause_le P.I ρ
        omega
      have hbw1 : ∀ st ∈ b1.steps, clauseWidth st.clause ≤ 3 * d :=
        width_push_step heq1 hbw hcw_cu
      obtain ⟨⟨b2, iWk⟩, heq2, hmono2, hgWk⟩ :=
        pushWeaken b1 iAx c_u (assignClause P.I ρ) hgAx hcSub
      have hbw2 : ∀ st ∈ b2.steps, clauseWidth st.clause ≤ 3 * d :=
        width_push_step heq2 hbw1 (Nat.le_trans (clauseWidth_assignClause_le P.I ρ) (by omega))
      exact ⟨b2, hbw2, fun i cl hi => hmono2 i cl (hmono1 i cl hi), List.mem_of_getElem? hgWk⟩
  | internal R_u l r =>
      have hcov_ex : ∃ (hl : u < l ∧ l < D.nodes.length) (hr : u < r ∧ r < D.nodes.length),
          ∀ x y, R_u.mem x y = true →
            (D.nodes[l]'hl.2).rect.mem x y = true ∨ (D.nodes[r]'hr.2).rect.mem x y = true := by
        simpa [hnd] using hdag_u
      have hl : u < l ∧ l < D.nodes.length := by obtain ⟨hl, _, _⟩ := hcov_ex; exact hl
      have hr : u < r ∧ r < D.nodes.length := by obtain ⟨_, hr, _⟩ := hcov_ex; exact hr
      have hcov : ∀ x y, R_u.mem x y = true →
          (D.nodes[l]'hl.2).rect.mem x y = true ∨ (D.nodes[r]'hr.2).rect.mem x y = true := by
        obtain ⟨_, _, hc⟩ := hcov_ex; exact hc
      let clL := cls[l]'(by omega)
      let clR := cls[r]'(by omega)
      obtain ⟨hclL_eq, hclL_xIn, hclL_yIn, _, _, _, _, _⟩ := hcls_eq l hl.2
      obtain ⟨hclR_eq, hclR_xIn, hclR_yIn, _, _, _, _, _⟩ := hcls_eq r hr.2
      have hcarve_L := aliceCarve_spec (N := N) hd1 hM2
        (clL.xIn.filter (D.nodes[l]'hl.2).rect.A) (hclL_xIn.filter _)
      have hcarve_R := aliceCarve_spec (N := N) hd1 hM2
        (clR.xIn.filter (D.nodes[r]'hr.2).rect.A) (hclR_xIn.filter _)
      have hbob_L := bobCleanup_spec d t hm (D.nodes[l]'hl.2).rect.B clL.yIn hclL_yIn
      have hbob_R := bobCleanup_spec d t hm (D.nodes[r]'hr.2).rect.B clR.yIn hclR_yIn
      have hL_lt : ∀ q ∈ clL.pieces, q.I.length < d := fun q hq => by
        have hp_eq : clL.pieces =
            (aliceCarve d M hm (clL.xIn.filter (D.nodes[l]'hl.2).rect.A)).2 :=
          congrArg NodeCleanup.pieces hclL_eq
        exact (hcarve_L.2.2.2.2 q (hp_eq ▸ hq)).2.1
      have hR_lt : ∀ q ∈ clR.pieces, q.I.length < d := fun q hq => by
        have hp_eq : clR.pieces =
            (aliceCarve d M hm (clR.xIn.filter (D.nodes[r]'hr.2).rect.A)).2 :=
          congrArg NodeCleanup.pieces hclR_eq
        exact (hcarve_R.2.2.2.2 q (hp_eq ▸ hq)).2.1
      let B1 := activeBobSet R_u.B clu.yIn P ρ
      have hact' : isActivePair t R_u.B clu.yIn P ρ = true := by
        simpa [hnd, RectDAGNode.rect] using hact
      have hB1_big0 : (yFiber P.I P.α ρ).length ≤ B1.length * 2 ^ (2 * t) := of_decide_eq_true hact'
      have hB1_sub : ∀ y ∈ B1, y ∈ yFiber P.I P.α ρ := fun y hy =>
        List.mem_filter.mpr ⟨mem_allYDom y, (Bool.and_eq_true_iff.mp (List.mem_filter.mp hy).2).2⟩
      let Kfn : XDom N m → List (Fin N) := extraChildCoords clL clR P.I
      have hgood_ex := ggks_findGoodX_some hN hdN hM P ρ B1 hP_Ind hP_end hP_ne hP_md
        (hclu_yIn.filter _) hB1_sub hB1_big0 Kfn fun x _ =>
          ⟨(extraChildCoords_spec clL clR P.I x hL_lt hR_lt).1,
           (extraChildCoords_spec clL clR P.I x hL_lt hR_lt).2.1⟩
      cases hfg : findGoodX B1 Kfn P.elems with
      | none =>
          exfalso; obtain ⟨_, _, hsome, _⟩ := hgood_ex; rw [hfg] at hsome; cases hsome
      | some x₀ =>
          have hx₀_spec : x₀ ∈ P.elems ∧
              ∀ z : Fin N → Bool, ∃ y ∈ B1, ∀ v ∈ Kfn x₀, y v (x₀ v) = z v := by
            obtain ⟨x₁, hx₁P, hsome, hgood⟩ := hgood_ex
            rw [hfg] at hsome
            obtain rfl := Option.some.inj hsome
            exact ⟨hx₁P, hgood⟩
          obtain ⟨hx₀P, hx₀_good⟩ := hx₀_spec
          obtain ⟨hK_nd, hK_disj, hK_len, hK_covL, hK_covR⟩ :=
            extraChildCoords_spec clL clR P.I x₀ hL_lt hR_lt
          have hbase : ∀ τ : Fin N → Bool, (∀ v ∈ P.I, τ v = ρ v) →
              ∃ c ∈ b.clauses, ∀ lt ∈ c, lt ∈ assignClause (P.I ++ Kfn x₀) τ := by
            intro τ hτ
            obtain ⟨y, hyB1, hyK⟩ := hx₀_good τ
            have hy_yIn : y ∈ clu.yIn := (List.mem_filter.mp hyB1).1
            have hy_B : R_u.B y = true := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hyB1).2).1
            have hy_agI : ∀ v ∈ P.I, y v (P.α v) = ρ v := fun v hv =>
              eq_of_beq (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hyB1).2).2 v hv)
            have hx₀A : R_u.A x₀ = true := by
              have h := hP_A x₀ hx₀P; simpa [hnd, RectDAGNode.rect] using h
            have hz_eq : ∀ v ∈ P.I ++ Kfn x₀, indAssign x₀ y v = τ v := by
              intro v hv
              dsimp only [indAssign, indexGadget]
              rcases List.mem_append.mp hv with hvI | hvK
              · rw [hP_fix x₀ hx₀P v hvI, hy_agI v hvI, hτ v hvI]
              · exact hyK v hvK
            have hstepChild : ∀ (w : Nat) (hw : w < D.nodes.length), u < w →
                (D.nodes[w]'hw).rect.mem x₀ y = true →
                (∀ q, childPieceOf (cls[w]'(by omega)) x₀ = some q →
                  ∀ v ∈ q.I, v ∈ P.I ++ Kfn x₀) →
                ∃ c ∈ b.clauses, ∀ lt ∈ c, lt ∈ assignClause (P.I ++ Kfn x₀) τ := by
              intro w hw huw hmem_w hsub_w
              let clw := cls[w]'(by omega)
              obtain ⟨hclw_eq, hclw_xIn, hclw_yIn, _, _, hclw_xOut_sub, _, _⟩ := hcls_eq w hw
              obtain ⟨hx_mono, hy_mono⟩ := hclu_mono w hw huw
              have hx₀_xOut : x₀ ∈ clw.xOut := hx_mono x₀ (hP_xIn x₀ hx₀P)
              have hy_yOut : y ∈ clw.yOut := hy_mono y hy_yIn
              have hmem_w' := (Rect.mem_eq_true_iff _ x₀ y).mp hmem_w
              have hx₀_xIn_w : x₀ ∈ clw.xIn := hclw_xOut_sub x₀ hx₀_xOut
              have hx₀_ax : x₀ ∈ clw.xIn.filter (D.nodes[w]'hw).rect.A :=
                List.mem_filter.mpr ⟨hx₀_xIn_w, hmem_w'.1⟩
              have hx₀_notErr : x₀ ∉ clw.xErr := by
                have hxErr_eq0 : clw.xErr =
                    (aliceCarve d M hm (clw.xIn.filter (D.nodes[w]'hw).rect.A)).1 :=
                  congrArg NodeCleanup.xErr hclw_eq
                have hxOut_eq : clw.xOut =
                    clw.xIn.filter fun x => decide (x ∉ clw.xErr) := by
                  rw [hxErr_eq0]
                  exact congrArg NodeCleanup.xOut hclw_eq
                rw [hxOut_eq] at hx₀_xOut
                exact of_decide_eq_true (List.mem_filter.mp hx₀_xOut).2
              have hcarve_w := aliceCarve_spec (N := N) hd1 hM2
                (clw.xIn.filter (D.nodes[w]'hw).rect.A) (hclw_xIn.filter _)
              have hxErr_eq : clw.xErr =
                  (aliceCarve d M hm (clw.xIn.filter (D.nodes[w]'hw).rect.A)).1 :=
                congrArg NodeCleanup.xErr hclw_eq
              have hpieces_eq : clw.pieces =
                  (aliceCarve d M hm (clw.xIn.filter (D.nodes[w]'hw).rect.A)).2 :=
                congrArg NodeCleanup.pieces hclw_eq
              have hex_q : ∃ q ∈ clw.pieces, x₀ ∈ q.elems := by
                rcases hcarve_w.2.2.2.1 x₀ hx₀_ax with hE | ⟨q, hq, hx₀q⟩
                · rw [← hxErr_eq] at hE; exact False.elim (hx₀_notErr hE)
                · exact ⟨q, hpieces_eq ▸ hq, hx₀q⟩
              cases hcp : childPieceOf clw x₀ with
              | none =>
                  exfalso
                  obtain ⟨q, hq, hx₀q⟩ := hex_q
                  have hnf := List.find?_eq_none.mp hcp q hq
                  simp [hx₀q] at hnf
              | some q =>
                  have hq_mem : q ∈ clw.pieces := List.mem_of_find?_eq_some hcp
                  have hx₀_q : x₀ ∈ q.elems :=
                    of_decide_eq_true (List.find?_some
                      (p := fun (q : DensePiece N m) => decide (x₀ ∈ q.elems)) hcp)
                  have hq_sp := hcarve_w.2.2.2.2 q (hpieces_eq ▸ hq_mem)
                  obtain ⟨hq_Ind, hq_Ilt, _, _, _, hq_fix, _⟩ := hq_sp
                  let z := indAssign x₀ y
                  have hy_ag_q : (q.I.all fun v => y v (q.α v) == z v) = true := by
                    rw [List.all_eq_true]
                    intro v hv
                    dsimp only [z, indAssign, indexGadget]
                    rw [← hq_fix x₀ hx₀_q v hv]
                    exact beq_self_eq_true _
                  have hbob_w := bobCleanup_spec d t hm (D.nodes[w]'hw).rect.B clw.yIn hclw_yIn
                  have hyOut_eq : clw.yOut = (bobCleanup d t hm (D.nodes[w]'hw).rect.B clw.yIn).2 :=
                    congrArg NodeCleanup.yOut hclw_eq
                  have hthick := hbob_w.2.2.2.2.2 q.I hq_Ind (Nat.le_of_lt hq_Ilt) q.α z y
                    (hyOut_eq ▸ hy_yOut) hmem_w'.2 hy_ag_q
                  have hq_act : isActivePair t (D.nodes[w]'hw).rect.B clw.yIn q z = true :=
                    decide_eq_true hthick
                  have hcl_in : assignClause q.I z ∈ b.clauses :=
                    hchildren w hw huw q hq_mem z hq_act
                  refine ⟨assignClause q.I z, hcl_in, fun lt hlt => ?_⟩
                  obtain ⟨v, hvq, rfl⟩ := List.mem_map.mp hlt
                  have hv_in : v ∈ P.I ++ Kfn x₀ := hsub_w q hcp v hvq
                  refine List.mem_map.mpr ⟨v, hv_in, ?_⟩
                  dsimp only [z]; rw [hz_eq v hv_in]
            rcases hcov x₀ y ((Rect.mem_eq_true_iff R_u x₀ y).mpr ⟨hx₀A, hy_B⟩) with hLmem | hRmem
            · exact hstepChild l hl.2 hl.1 hLmem hK_covL
            · exact hstepChild r hr.2 hr.1 hRmem hK_covR
          obtain ⟨⟨b', outIdx⟩, hbw', hmono', hgOut⟩ :=
            widthTreeBuild (3 * d) P.I ρ (Kfn x₀) P.I hK_nd hK_disj (fun _ h => h)
              (by dsimp only [Kfn]; omega) ρ (fun _ _ => rfl) b hbw hbase
          exact ⟨b', hbw', hmono', List.mem_of_getElem? hgOut⟩

/-- Fold `processOneActive` over a list of active `(P, ρ)` pairs at node `u`. -/
private def processActiveList {N d M : Nat} {F : CNF N}
    (hN : 1 ≤ N) (hd1 : 1 ≤ d) (hdN : d ≤ N) (hM : 512 * N ≤ M)
    (D : RectDAG (XDom N (M ^ 5)) (YDom N (M ^ 5)) (Clause N) (liftedSearchCNF F (M ^ 5)))
    (cls : List (NodeCleanup N (M ^ 5)))
    (hcls_len : cls.length = D.nodes.length)
    (hcls_eq : ∀ (v : Nat) (hv : v < D.nodes.length),
      let cl := cls[v]'(by omega)
      cl = cleanupAt d M (4 * d * (Nat.log 2 M + 1)) (Nat.pow_pos (by omega))
        (D.nodes[v]'hv) cl.xIn cl.yIn ∧
      cl.xIn.Nodup ∧ cl.yIn.Nodup ∧ cl.xOut.Nodup ∧ cl.yOut.Nodup ∧
      (∀ x ∈ cl.xOut, x ∈ cl.xIn) ∧ (∀ y ∈ cl.yOut, y ∈ cl.yIn) ∧
      (∀ (w : Nat) (hw : w < D.nodes.length), v < w →
        (∀ x ∈ cl.xIn, x ∈ (cls[w]'(by omega)).xOut) ∧
        (∀ y ∈ cl.yIn, y ∈ (cls[w]'(by omega)).yOut)))
    (u : Nat) (hu : u < D.nodes.length) :
    ∀ (pairs : List (DensePiece N (M ^ 5) × (Fin N → Bool))),
      (∀ pr ∈ pairs, pr.1 ∈ (cls[u]'(by omega)).pieces ∧
        isActivePair (4 * d * (Nat.log 2 M + 1)) (D.nodes[u]'hu).rect.B
          (cls[u]'(by omega)).yIn pr.1 pr.2 = true) →
      (b : DAGResBuilder F) →
      (∀ st ∈ b.steps, clauseWidth st.clause ≤ 3 * d) →
      (∀ (w : Nat) (hw : w < D.nodes.length), u < w →
        ∀ q ∈ (cls[w]'(by omega)).pieces, ∀ σ : Fin N → Bool,
          isActivePair (4 * d * (Nat.log 2 M + 1)) (D.nodes[w]'hw).rect.B
            (cls[w]'(by omega)).yIn q σ = true →
          assignClause q.I σ ∈ b.clauses) →
      { b' : DAGResBuilder F //
        (∀ st ∈ b'.steps, clauseWidth st.clause ≤ 3 * d) ∧
        (∀ (i : Nat) (cl : Clause N), b.clauses[i]? = some cl → b'.clauses[i]? = some cl) ∧
        ∀ pr ∈ pairs, assignClause pr.1.I pr.2 ∈ b'.clauses }
  | [], _, b, hbw, _ =>
      ⟨b, hbw, fun _ _ h => h, fun _ h => by cases h⟩
  | pr :: prs, hpairs, b, hbw, hchildren => by
      have hpr := hpairs pr List.mem_cons_self
      obtain ⟨b1, hbw1, hmono1, hmem1⟩ :=
        processOneActive hN hd1 hdN hM D cls hcls_len hcls_eq u hu pr.1 pr.2 hpr.1 hpr.2
          b hbw hchildren
      obtain ⟨b2, hbw2, hmono2, hmem2⟩ :=
        processActiveList hN hd1 hdN hM D cls hcls_len hcls_eq u hu prs
          (fun p hp => hpairs p (List.mem_cons_of_mem pr hp))
          b1 hbw1 (fun w hw huw q hq σ hact =>
            clauses_mem_of_monotone hmono1 (hchildren w hw huw q hq σ hact))
      refine ⟨b2, hbw2, fun i cl hi => hmono2 i cl (hmono1 i cl hi), fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact clauses_mem_of_monotone hmono2 hmem1
      · exact hmem2 p hrest

/-- Reverse-topological build across the last `k` nodes of `D`, deriving every active clause at
nodes `D.nodes.length - k, ..., D.nodes.length - 1` with width `≤ 3 * d`. -/
private def ggksBuildSuffix {N d M : Nat} {F : CNF N}
    (hN : 1 ≤ N) (hd1 : 1 ≤ d) (hdN : d ≤ N) (hM : 512 * N ≤ M)
    (D : RectDAG (XDom N (M ^ 5)) (YDom N (M ^ 5)) (Clause N) (liftedSearchCNF F (M ^ 5)))
    (cls : List (NodeCleanup N (M ^ 5)))
    (hcls_len : cls.length = D.nodes.length)
    (hcls_eq : ∀ (v : Nat) (hv : v < D.nodes.length),
      let cl := cls[v]'(by omega)
      cl = cleanupAt d M (4 * d * (Nat.log 2 M + 1)) (Nat.pow_pos (by omega))
        (D.nodes[v]'hv) cl.xIn cl.yIn ∧
      cl.xIn.Nodup ∧ cl.yIn.Nodup ∧ cl.xOut.Nodup ∧ cl.yOut.Nodup ∧
      (∀ x ∈ cl.xOut, x ∈ cl.xIn) ∧ (∀ y ∈ cl.yOut, y ∈ cl.yIn) ∧
      (∀ (w : Nat) (hw : w < D.nodes.length), v < w →
        (∀ x ∈ cl.xIn, x ∈ (cls[w]'(by omega)).xOut) ∧
        (∀ y ∈ cl.yIn, y ∈ (cls[w]'(by omega)).yOut))) :
    ∀ (k : Nat), k ≤ D.nodes.length →
    { b : DAGResBuilder F //
      (∀ st ∈ b.steps, clauseWidth st.clause ≤ 3 * d) ∧
      ∀ (w : Nat) (hw : w < D.nodes.length), D.nodes.length - k ≤ w →
        ∀ q ∈ (cls[w]'(by omega)).pieces, ∀ σ : Fin N → Bool,
          isActivePair (4 * d * (Nat.log 2 M + 1)) (D.nodes[w]'hw).rect.B
            (cls[w]'(by omega)).yIn q σ = true →
          assignClause q.I σ ∈ b.clauses }
  | 0, _ =>
      ⟨DAGResBuilder.empty F, ⟨fun _ h => False.elim (by cases h), fun w hw hge => by omega⟩⟩
  | k + 1, hk => by
      obtain ⟨bPrev, hbwPrev, hcovPrev⟩ :=
        ggksBuildSuffix hN hd1 hdN hM D cls hcls_len hcls_eq k (Nat.le_of_succ_le hk)
      let u := D.nodes.length - (k + 1)
      have hu : u < D.nodes.length := by omega
      let t := 4 * d * (Nat.log 2 M + 1)
      let pairs := activePairsAt t (D.nodes[u]'hu).rect.B (cls[u]'(by omega))
      have hpairs : ∀ pr ∈ pairs, pr.1 ∈ (cls[u]'(by omega)).pieces ∧
          isActivePair t (D.nodes[u]'hu).rect.B (cls[u]'(by omega)).yIn pr.1 pr.2 = true :=
        fun pr hpr => activePairsAt_mem_spec t _ _ hpr
      have hchildren : ∀ (w : Nat) (hw : w < D.nodes.length), u < w →
          ∀ q ∈ (cls[w]'(by omega)).pieces, ∀ σ : Fin N → Bool,
            isActivePair t (D.nodes[w]'hw).rect.B (cls[w]'(by omega)).yIn q σ = true →
            assignClause q.I σ ∈ bPrev.clauses :=
        fun w hw huw => hcovPrev w hw (by dsimp only [u] at huw; omega)
      obtain ⟨bNext, hbwNext, hmonoNext, hcovU⟩ :=
        processActiveList hN hd1 hdN hM D cls hcls_len hcls_eq u hu pairs hpairs
          bPrev hbwPrev hchildren
      refine ⟨bNext, hbwNext, fun w hw hge q hq σ hact => ?_⟩
      by_cases hwu : w = u
      · subst hwu
        have hclu := hcls_eq u hu
        have hcarve := aliceCarve_spec (N := N) hd1 (by omega : 2 ≤ M)
          ((cls[u]'(by omega)).xIn.filter (D.nodes[u]'hu).rect.A) (hclu.2.1.filter _)
        have hq_carve : q ∈ (aliceCarve d M (Nat.pow_pos (by omega))
            ((cls[u]'(by omega)).xIn.filter (D.nodes[u]'hu).rect.A)).2 := by
          have hp_eq : (cls[u]'(by omega)).pieces =
              (aliceCarve d M (Nat.pow_pos (by omega))
                ((cls[u]'(by omega)).xIn.filter (D.nodes[u]'hu).rect.A)).2 :=
            congrArg NodeCleanup.pieces hclu.1
          rwa [← hp_eq]
        have hq_Ind : q.I.Nodup := (hcarve.2.2.2.2 q hq_carve).1
        obtain ⟨ρ', hmem', _, hclEq⟩ :=
          mem_activePairsAt_of_active t (D.nodes[u]'hu).rect.B (cls[u]'(by omega))
            q hq hq_Ind σ hact
        rw [← hclEq]
        exact hcovU (q, ρ') hmem'
      · have hu_eq : u = D.nodes.length - (k + 1) := rfl
        exact clauses_mem_of_monotone hmonoNext
          (hcovPrev w hw (by omega) q hq σ hact)

private theorem sweepSuffix_head_in {N m : Nat} (d M t : Nat) (hm : 0 < m)
    (nodes : List (RectDAGNode (XDom N m) (YDom N m) (Clause N)))
    (k : Nat) (hk : k + 1 ≤ nodes.length)
    (h0 : 0 < (sweepSuffix d M t hm nodes (k + 1) hk).2.length) :
    ((sweepSuffix d M t hm nodes (k + 1) hk).2[0]'h0).xIn =
      (sweepSuffix d M t hm nodes k (Nat.le_of_succ_le hk)).1.1 ∧
    ((sweepSuffix d M t hm nodes (k + 1) hk).2[0]'h0).yIn =
      (sweepSuffix d M t hm nodes k (Nat.le_of_succ_le hk)).1.2 :=
  ⟨rfl, rfl⟩

/-- **GGKS DAG-Like Communication Width Simulation Theorem (`[propext, Quot.sound]`):**
Let `1 ≤ N`, `1 ≤ d ≤ N`, `512 * N ≤ M`, and `m := M ^ 5`. Every `RectDAG` `D` of size
`4 * D.size ≤ M ^ d` solving `liftedSearchCNF F m` simulates into a valid general `DAGResProof F`
of clause width at most `3 * d`. -/
theorem ggks_rectDAG_width_simulation {N d M : Nat} {F : CNF N}
    (hN : 1 ≤ N) (hd1 : 1 ≤ d) (hdN : d ≤ N) (hM : 512 * N ≤ M)
    (D : RectDAG (XDom N (M ^ 5)) (YDom N (M ^ 5)) (Clause N) (liftedSearchCNF F (M ^ 5)))
    (hsz : 4 * D.size ≤ M ^ d) :
    ∃ π : DAGResProof F, π.width ≤ 3 * d := by
  let m := M ^ 5
  have hM2 : 2 ≤ M := by omega
  let hm : 0 < m := Nat.pow_pos (by omega)
  let t := 4 * d * (Nat.log 2 M + 1)
  have hSpos : 0 < D.nodes.length := List.length_pos_of_ne_nil D.nonempty
  let sw := sweepSuffix d M t hm D.nodes D.nodes.length (Nat.le_refl _)
  let cls := sw.2
  have hcls_len : cls.length = D.nodes.length :=
    sweepSuffix_length d M t hm D.nodes D.nodes.length (Nat.le_refl _)
  have hsw_spec := sweepSuffix_spec (N := N) hd1 hM2 D.nodes D.nodes.length (Nat.le_refl _)
  have hcls_eq : ∀ (v : Nat) (hv : v < D.nodes.length),
      let cl := cls[v]'(by omega)
      cl = cleanupAt d M t hm (D.nodes[v]'hv) cl.xIn cl.yIn ∧
      cl.xIn.Nodup ∧ cl.yIn.Nodup ∧ cl.xOut.Nodup ∧ cl.yOut.Nodup ∧
      (∀ x ∈ cl.xOut, x ∈ cl.xIn) ∧ (∀ y ∈ cl.yOut, y ∈ cl.yIn) ∧
      (∀ (w : Nat) (hw : w < D.nodes.length), v < w →
        (∀ x ∈ cl.xIn, x ∈ (cls[w]'(by omega)).xOut) ∧
        (∀ y ∈ cl.yIn, y ∈ (cls[w]'(by omega)).yOut)) := by
    intro v hv
    have hv' : v < cls.length := by omega
    obtain ⟨heq, h1, h2, h3, h4, h5, h6, hmono⟩ := hsw_spec.2.2.2.2.2 v hv'
    have hsub : D.nodes.length - D.nodes.length + v = v := by omega
    refine ⟨?_, h1, h2, h3, h4, h5, h6, fun w hw hvw => hmono w (by rw [← hcls_len] at hw; exact hw) hvw⟩
    convert heq using 2
    congr 1; omega
  obtain ⟨bAll, hbwAll, hcovAll⟩ :=
    ggksBuildSuffix hN hd1 hdN hM D cls hcls_len hcls_eq D.nodes.length (Nat.le_refl _)
  -- Certify that root `u = 0` has the single unfixed piece `P₀ = ⟨[], defaultX, xIn(0)⟩` active!
  let swPrev := sweepSuffix d M t hm D.nodes (D.nodes.length - 1) (by omega)
  have hswPrev_spec := sweepSuffix_spec (N := N) hd1 hM2 D.nodes (D.nodes.length - 1) (by omega)
  have hcl0_in : (cls[0]'(by omega)).xIn = swPrev.1.1 ∧ (cls[0]'(by omega)).yIn = swPrev.1.2 := by
    have hlen_eq : D.nodes.length = (D.nodes.length - 1) + 1 := by omega
    have hsw_eq : sw = sweepSuffix d M t hm D.nodes ((D.nodes.length - 1) + 1) (by omega) := by
      dsimp only [sw]
      congr 1
    have h0' : 0 < (sweepSuffix d M t hm D.nodes ((D.nodes.length - 1) + 1) (by omega)).2.length := by
      rw [sweepSuffix_length]; omega
    have hhd := sweepSuffix_head_in d M t hm D.nodes (D.nodes.length - 1) (by omega) h0'
    have hcls_eq' : cls = (sweepSuffix d M t hm D.nodes ((D.nodes.length - 1) + 1) (by omega)).2 :=
      congrArg Prod.snd hsw_eq
    have hidx0 : cls[0]'(by omega) =
        (sweepSuffix d M t hm D.nodes ((D.nodes.length - 1) + 1) (by omega)).2[0]'h0' := by
      congr 1
    rw [hidx0]
    exact hhd
  have hcl0_xIn : (cls[0]'(by omega)).xIn = swPrev.1.1 := hcl0_in.1
  have hcl0_yIn : (cls[0]'(by omega)).yIn = swPrev.1.2 := hcl0_in.2
  have hx0_big : 3 * m ^ N ≤ 4 * (cls[0]'(by omega)).xIn.length := by
    rw [hcl0_xIn]
    have hacc := hswPrev_spec.2.2.1
    have h1 : (D.nodes.length - 1) * m ^ N ≤ D.size * m ^ N :=
      Nat.mul_le_mul_right _ (by dsimp only [RectDAG.size]; omega)
    have h2 : 4 * (m ^ N * M ^ d) ≤ 4 * (swPrev.1.1.length * M ^ d) + (4 * D.size) * m ^ N := by
      have ha : 4 * (m ^ N * M ^ d) ≤ 4 * (swPrev.1.1.length * M ^ d + D.size * m ^ N) :=
        Nat.mul_le_mul_left 4 (Nat.le_trans hacc (Nat.add_le_add_left h1 _))
      have hb : 4 * (swPrev.1.1.length * M ^ d + D.size * m ^ N) =
          4 * (swPrev.1.1.length * M ^ d) + (4 * D.size) * m ^ N := by ring
      omega
    have h3 : (4 * D.size) * m ^ N ≤ M ^ d * m ^ N := Nat.mul_le_mul_right _ hsz
    have h4 : (3 * m ^ N) * M ^ d ≤ (4 * swPrev.1.1.length) * M ^ d := by
      have ha : 4 * (m ^ N * M ^ d) = (3 * m ^ N) * M ^ d + M ^ d * m ^ N := by ring
      have hb : 4 * (swPrev.1.1.length * M ^ d) = (4 * swPrev.1.1.length) * M ^ d := by ring
      omega
    exact Nat.le_of_mul_le_mul_right h4 (Nat.pow_pos (by omega : 0 < M))
  have hy0_big : (allYDom N m).length ≤ 2 * (cls[0]'(by omega)).yIn.length := by
    rw [hcl0_yIn]
    have hacc : (allYDom N m).length * 2 ^ (2 * t) ≤
        swPrev.1.2.length * 2 ^ (2 * t) +
        (D.nodes.length - 1) * ((2 * (N + 1) * m) ^ d * (allYDom N m).length) :=
      hswPrev_spec.2.2.2.1
    have h1 : (D.nodes.length - 1) * ((2 * (N + 1) * m) ^ d * (allYDom N m).length) ≤
        D.size * ((2 * (N + 1) * m) ^ d * (allYDom N m).length) :=
      Nat.mul_le_mul_right _ (by dsimp only [RectDAG.size]; omega)
    have hbud : 2 * D.size * (2 * (N + 1) * m) ^ d ≤ 2 ^ (2 * t) := ggks_bob_budget hN hM hsz
    have h2 : 2 * ((allYDom N m).length * 2 ^ (2 * t)) ≤
        2 * (swPrev.1.2.length * 2 ^ (2 * t)) +
        (2 * D.size * (2 * (N + 1) * m) ^ d) * (allYDom N m).length := by
      have ha := Nat.mul_le_mul_left 2 (Nat.le_trans hacc (Nat.add_le_add_left h1 _))
      have hb : 2 * (swPrev.1.2.length * 2 ^ (2 * t) +
          D.size * ((2 * (N + 1) * m) ^ d * (allYDom N m).length)) =
          2 * (swPrev.1.2.length * 2 ^ (2 * t)) +
          (2 * D.size * (2 * (N + 1) * m) ^ d) * (allYDom N m).length := by ring
      omega
    have h3 : (2 * D.size * (2 * (N + 1) * m) ^ d) * (allYDom N m).length ≤
        2 ^ (2 * t) * (allYDom N m).length := Nat.mul_le_mul_right _ hbud
    have h4 : (allYDom N m).length * 2 ^ (2 * t) ≤ (2 * swPrev.1.2.length) * 2 ^ (2 * t) := by
      have ha : 2 * ((allYDom N m).length * 2 ^ (2 * t)) =
          (allYDom N m).length * 2 ^ (2 * t) + 2 ^ (2 * t) * (allYDom N m).length := by ring
      have hb : 2 * (swPrev.1.2.length * 2 ^ (2 * t)) =
          (2 * swPrev.1.2.length) * 2 ^ (2 * t) := by ring
      omega
    exact Nat.le_of_mul_le_mul_right h4 (Nat.pow_pos (by decide : 0 < 2))
  have hrootA : ∀ x : XDom N m, (D.nodes[0]'hSpos).rect.A x = true := fun x =>
    ((Rect.mem_eq_true_iff _ x (fun _ _ => false)).mp (D.root_univ x (fun _ _ => false))).1
  have hrootB : ∀ y : YDom N m, (D.nodes[0]'hSpos).rect.B y = true := fun y =>
    ((Rect.mem_eq_true_iff _ (fun _ => ⟨0, hm⟩) y).mp (D.root_univ (fun _ => ⟨0, hm⟩) y)).2
  have hfilt0 : (cls[0]'(by omega)).xIn.filter (D.nodes[0]'hSpos).rect.A =
      (cls[0]'(by omega)).xIn := by
    have hfun : (D.nodes[0]'hSpos).rect.A = fun _ => true := funext hrootA
    rw [hfun]; simp
  let P0 : DensePiece N m := ⟨[], fun _ => ⟨0, hm⟩, (cls[0]'(by omega)).xIn⟩
  have hP0_mem : P0 ∈ (cls[0]'(by omega)).pieces := by
    have h0 := (hcls_eq 0 hSpos).1
    have h0nd := (hcls_eq 0 hSpos).2.1
    have hp_eq : (cls[0]'(by omega)).pieces =
        (aliceCarve d M hm ((cls[0]'(by omega)).xIn.filter (D.nodes[0]'hSpos).rect.A)).2 :=
      congrArg NodeCleanup.pieces h0
    rw [hp_eq, hfilt0, root_aliceCarve_single hd1 hM2 _ h0nd hx0_big]
    exact List.mem_cons_self
  have hP0_act : isActivePair t (D.nodes[0]'hSpos).rect.B (cls[0]'(by omega)).yIn
      P0 (fun _ => false) = true := by
    apply decide_eq_true
    have hYeq : yFiber P0.I P0.α (fun _ => false) = allYDom N m := by
      simp [yFiber, P0]
    have hBeq : activeBobSet (D.nodes[0]'hSpos).rect.B (cls[0]'(by omega)).yIn
        P0 (fun _ => false) = (cls[0]'(by omega)).yIn := by
      dsimp only [activeBobSet, P0]
      have hBfun : (fun y => (D.nodes[0]'hSpos).rect.B y &&
          ([] : List (Fin N)).all fun v => y v ⟨0, hm⟩ == false) = fun _ => true := by
        funext y; simp [hrootB y]
      rw [hBfun]; simp
    rw [hYeq, hBeq]
    have h2t : 2 ≤ 2 ^ (2 * t) := by
      have ht1 : 1 ≤ t := Nat.mul_pos (Nat.mul_pos (by decide) hd1) (Nat.succ_pos _)
      have htpos : 1 ≤ 2 * t := by omega
      calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
        _ ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by decide) htpos
    calc (allYDom N m).length ≤ 2 * (cls[0]'(by omega)).yIn.length := hy0_big
      _ = (cls[0]'(by omega)).yIn.length * 2 := Nat.mul_comm _ _
      _ ≤ (cls[0]'(by omega)).yIn.length * 2 ^ (2 * t) := Nat.mul_le_mul_left _ h2t
  have hnil_mem : ([] : Clause N) ∈ bAll.clauses := by
    have h := hcovAll 0 hSpos (by simp) P0 hP0_mem (fun _ => false) hP0_act
    simpa [P0, assignClause] using h
  -- Emit one final weakening step from `[]` to `[]` so the last step is guaranteed to be `[]`.
  obtain ⟨nilIdx, _, hnil_find, hnil_get, hnil_sub⟩ :=
    findSubClauseIdx_spec bAll.clauses [] ⟨[], hnil_mem, fun _ h => by cases h⟩
  cases hget_nil : bAll.clauses[nilIdx]? with
  | none => exfalso; rw [hget_nil] at hnil_get; cases hnil_get
  | some cNil =>
      have hsub_nil : ∀ l ∈ cNil, l ∈ ([] : Clause N) := by
        rw [hget_nil] at hnil_get; cases Option.some.inj hnil_get; exact hnil_sub
      obtain ⟨⟨bFin, finIdx⟩, heqFin, _, hgFin⟩ :=
        pushWeaken bAll nilIdx cNil [] hget_nil hsub_nil
      have hlenFin : bFin.steps.length = bAll.steps.length + 1 := by
        rw [heqFin, List.length_append, List.length_singleton]
      have hneFin : bFin.steps ≠ [] := by
        intro h; rw [h, List.length_nil] at hlenFin; omega
      have hlastFin : bFin.clauses[bFin.steps.length - 1]? = some [] := by
        have hidx_eq : bFin.steps.length - 1 = bAll.steps.length := by omega
        rw [hidx_eq]
        dsimp only [DAGResBuilder.clauses]
        rw [heqFin, List.map_append, List.map_singleton,
          List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
        rfl
      let π : DAGResProof F :=
        { steps := bFin.steps
          valid := bFin.valid
          nonempty := hneFin
          last_nil := by
            have hpos : 0 < bFin.steps.length := List.length_pos_of_ne_nil hneFin
            have hlt : bFin.steps.length - 1 < bFin.steps.length := Nat.sub_lt hpos Nat.one_pos
            dsimp only [DAGResBuilder.clauses] at hlastFin
            rw [List.getElem?_map, List.getElem?_eq_getElem hlt] at hlastFin
            rw [List.getLast_eq_getElem hneFin]
            exact Option.some.inj hlastFin }
      refine ⟨π, dagStepsWidth_le_of_all ?_⟩
      exact width_push_step heqFin hbwAll
        (by dsimp only [DAGResStep.clause]; rw [clauseWidth_nil]; exact Nat.zero_le _)

/-- **GGKS Master Lifting Theorem (Sharp Form, `[propext, Quot.sound]`):**
If every general `DAGResProof` of `F` requires width strictly greater than `3 * d` (with `1 ≤ N`,
`1 ≤ d ≤ N`, `512 * N ≤ M`), then every `RectDAG` solving `liftedSearchCNF F (M ^ 5)` has size
strictly exceeding `M ^ d / 4` (i.e., `M ^ d < 4 * D.size`). -/
theorem ggks_rectDAG_size_lb_from_res_width {N d M : Nat} {F : CNF N}
    (hN : 1 ≤ N) (hd1 : 1 ≤ d) (hdN : d ≤ N) (hM : 512 * N ≤ M)
    (hwidth : ∀ π : DAGResProof F, 3 * d < π.width)
    (D : RectDAG (XDom N (M ^ 5)) (YDom N (M ^ 5)) (Clause N) (liftedSearchCNF F (M ^ 5))) :
    M ^ d < 4 * D.size := by
  by_contra hle
  have hsz : 4 * D.size ≤ M ^ d := by omega
  obtain ⟨π, hπw⟩ := ggks_rectDAG_width_simulation hN hd1 hdN hM D hsz
  have hgt := hwidth π
  omega

/-- **GGKS Master Lifting Theorem (Width-`w` Corollary, `[propext, Quot.sound]`):**
If every general `DAGResProof` of `F` has width `≥ w` (with `4 ≤ w`, `(w - 1) / 3 ≤ N`,
`1 ≤ N`, `512 * N ≤ M`), then every `RectDAG` solving `liftedSearchCNF F (M ^ 5)` satisfies
`M ^ ((w - 1) / 3) < 4 * D.size`. -/
theorem ggks_rectDAG_size_lb_from_res_width_ge {N w M : Nat} {F : CNF N}
    (hN : 1 ≤ N) (hw : 4 ≤ w) (hwN : (w - 1) / 3 ≤ N) (hM : 512 * N ≤ M)
    (hwidth : ∀ π : DAGResProof F, w ≤ π.width)
    (D : RectDAG (XDom N (M ^ 5)) (YDom N (M ^ 5)) (Clause N) (liftedSearchCNF F (M ^ 5))) :
    M ^ ((w - 1) / 3) < 4 * D.size :=
  ggks_rectDAG_size_lb_from_res_width hN (by omega) hwN hM
    (fun π => by have := hwidth π; omega) D

end PNP.GGKSResolutionLifting
