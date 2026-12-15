/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import PNP.Bryant86OBDDCore
import PNP.Bryant86CanonicityAndApplyCore
import PNP.ZhiR24CFLOBDDCore

/-!
# CFLOBDD Canonicity, Quasi-Reduced OBDDs, and Structural Simulation (`u ⊲ g`)

This module proves:
1. Constructive canonicity of CFLOBDDs (`Theorem 2.5`) directly from Definition A.1 invariants
   (`IsProtoCFLOBDD`, `IsCFLOBDD`) via lexicographic assignment indexing `vecToNat` and
   `FirstSeenBefore`, together with constructive folding (`foldCFLOBDD`), the exact level-1
   `15/15 = Bell(4)` partition bijection, and concrete structural negative controls.
2. Quasi-reduced OBDD theory (`IsQuasiReduced`), level-rank injectivity (`quasi_evalNode_inj`),
   depth-profile decomposition (`depthCount`), and a constructive `fillSkips` pass eliminating
   skip-level edges with size bound `(fillSkips π G).size ≤ (n + 1) * G.size`.
3. The simulation relation `SimRel` (`u ⊲ g`, Definition 4.2), `Theorem 4.3`, BDD patches
   (`BDDpatchLeaves`, Definition 4.4), two-sided equivalence (`Lemma 4.5`), uniqueness
   (`Lemma 4.6`), exit count (`Lemma 4.7`), node stratification (`InNS`, `nsLevel`, Def 4.8),
   `phi` (Def 4.9), `Theorem 4.10`, and level-locality (`Corollary 4.11`).
-/

namespace PNP
namespace ZhiR24CanonicityAndQuasiOBDD

open PNP.Bryant86OBDDCore
open PNP.Bryant86CanonicityAndApplyCore
open PNP.ZhiR24CFLOBDDCore

/-! ## Section 1: Assignment Indexing, First-Visit Order, and CFLOBDD Canonicity -/

/-- Encodes a Boolean assignment `x : Fin n → Bool` as a natural number `< 2 ^ n`
with index `0` as the most significant bit and index `n - 1` as the least significant bit. -/
def vecToNat : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, x =>
    2 * vecToNat (fun i : Fin n => x ⟨i.val, by omega⟩) +
      if x ⟨n, Nat.lt_succ_self n⟩ then 1 else 0

/-- Decodes a natural number `v` into an assignment `Fin n → Bool` matching `vecToNat`. -/
def natToVec : (n : Nat) → Nat → Fin n → Bool
  | 0, _, i => Fin.elim0 i
  | n + 1, v, i =>
    if h : i.val < n then natToVec n (v / 2) ⟨i.val, h⟩
    else decide (v % 2 = 1)

/-- `vecToNat x` is always strictly less than `2 ^ n`. -/
theorem vecToNat_lt : ∀ {n : Nat} (x : Fin n → Bool), vecToNat x < 2 ^ n
  | 0, _ => by simp [vecToNat]
  | n + 1, x => by
    have ih := vecToNat_lt (fun i : Fin n => x ⟨i.val, by omega⟩)
    unfold vecToNat
    rw [Nat.pow_succ']
    cases x ⟨n, Nat.lt_succ_self n⟩ <;> simp <;> omega

/-- `vecToNat` is injective on `Fin n → Bool`. -/
theorem vecToNat_inj : ∀ {n : Nat} {x₁ x₂ : Fin n → Bool}, vecToNat x₁ = vecToNat x₂ → x₁ = x₂
  | 0, x₁, x₂, _ => by funext i; exact Fin.elim0 i
  | n + 1, x₁, x₂, heq => by
    unfold vecToNat at heq
    set p₁ : Fin n → Bool := fun i => x₁ ⟨i.val, by omega⟩
    set p₂ : Fin n → Bool := fun i => x₂ ⟨i.val, by omega⟩
    have hbit : x₁ ⟨n, Nat.lt_succ_self n⟩ = x₂ ⟨n, Nat.lt_succ_self n⟩ := by
      cases hx₁ : x₁ ⟨n, Nat.lt_succ_self n⟩ <;>
        cases hx₂ : x₂ ⟨n, Nat.lt_succ_self n⟩
      · rfl
      · exfalso; rw [hx₁, hx₂] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq; omega
      · exfalso; rw [hx₁, hx₂] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq; omega
      · rfl
    have hpre_val : vecToNat p₁ = vecToNat p₂ := by
      cases hx₁ : x₁ ⟨n, Nat.lt_succ_self n⟩ <;>
        cases hx₂ : x₂ ⟨n, Nat.lt_succ_self n⟩ <;>
        (rw [hx₁, hx₂] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq; omega)
    have hpre := vecToNat_inj hpre_val
    funext i
    by_cases hi : i.val < n
    · have hi' : p₁ ⟨i.val, hi⟩ = p₂ ⟨i.val, hi⟩ := congrFun hpre ⟨i.val, hi⟩
      exact hi'
    · have hin : i = ⟨n, Nat.lt_succ_self n⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.le_of_not_lt hi))
      rw [hin]
      exact hbit

/-- `vecToNat (natToVec n v) = v` for all `v < 2 ^ n`. -/
theorem vecToNat_natToVec :
    ∀ (n v : Nat), v < 2 ^ n → vecToNat (natToVec n v) = v
  | 0, v, hv => by simp [vecToNat] at hv ⊢; omega
  | n + 1, v, hv => by
    rw [Nat.pow_succ'] at hv
    unfold vecToNat
    have hpre : (fun i : Fin n => natToVec (n + 1) v ⟨i.val, by omega⟩) = natToVec n (v / 2) := by
      funext i
      simp [natToVec, i.isLt]
    have hlast : natToVec (n + 1) v ⟨n, Nat.lt_succ_self n⟩ = decide (v % 2 = 1) := by
      simp [natToVec]
    rw [hpre, hlast, vecToNat_natToVec n (v / 2) (by omega)]
    by_cases hmod : v % 2 = 1
    · simp [hmod]; omega
    · simp [hmod]; omega

/-- `natToVec n (vecToNat x) = x` for every assignment `x : Fin n → Bool`. -/
theorem natToVec_vecToNat {n : Nat} (x : Fin n → Bool) : natToVec n (vecToNat x) = x :=
  vecToNat_inj (vecToNat_natToVec n (vecToNat x) (vecToNat_lt x))

/-- Decomposition of `vecToNat` across a split `a + m`. -/
theorem vecToNat_split :
    ∀ (a m : Nat) (x : Fin (a + m) → Bool),
      vecToNat x =
        vecToNat (fun i : Fin a => x ⟨i.val, by omega⟩) * 2 ^ m +
          vecToNat (fun j : Fin m => x ⟨a + j.val, by omega⟩)
  | a, 0, x => by
    have hx : (fun i : Fin a => x ⟨i.val, by omega⟩) = x := by funext i; rfl
    simp [vecToNat]
  | a, m + 1, x => by
    have ih := vecToNat_split a m (fun i : Fin (a + m) => x ⟨i.val, by omega⟩)
    have hL : (fun i : Fin a => x ⟨i.val, by omega⟩) =
        (fun i : Fin a => (fun k : Fin (a + m) => x ⟨k.val, by omega⟩) ⟨i.val, by omega⟩) := rfl
    have hR : (fun j : Fin m => x ⟨a + j.val, by omega⟩) =
        (fun j : Fin m => (fun k : Fin (a + m) => x ⟨k.val, by omega⟩) ⟨a + j.val, by omega⟩) := rfl
    change 2 * vecToNat (fun i : Fin (a + m) => x ⟨i.val, by omega⟩) +
        (if x ⟨a + m, Nat.lt_succ_self (a + m)⟩ then 1 else 0) = _
    rw [ih]
    have hR_unfold : vecToNat (fun j : Fin (m + 1) => x ⟨a + j.val, by omega⟩) =
        2 * vecToNat (fun j : Fin m => x ⟨a + j.val, by omega⟩) +
          if x ⟨a + m, Nat.lt_succ_self (a + m)⟩ then 1 else 0 := rfl
    rw [hR_unfold, ← hL, ← hR, Nat.pow_succ']
    ring

/-- Splitting `vecToNat x` at level `l + 1` into `leftHalf x` and `rightHalf x`. -/
theorem vecToNat_halves {l : Nat} (x : Fin (2 ^ (l + 1)) → Bool) :
    vecToNat x = vecToNat (leftHalf x) * 2 ^ (2 ^ l) + vecToNat (rightHalf x) := by
  have hlen : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by rw [Nat.pow_succ]; omega
  have hcast : ∀ (n₁ n₂ : Nat) (h : n₁ = n₂) (f : Fin n₁ → Bool),
      vecToNat f = vecToNat (fun i : Fin n₂ => f ⟨i.val, Nat.lt_of_lt_of_eq i.isLt h.symm⟩) := by
    intro n₁ n₂ h f; subst h; rfl
  rw [hcast (2 ^ (l + 1)) (2 ^ l + 2 ^ l) hlen x]
  rw [vecToNat_split (2 ^ l) (2 ^ l) _]
  rfl

/-- `vecToNat (joinHalves y z)` equals `vecToNat y * 2 ^ (2 ^ l) + vecToNat z`. -/
theorem vecToNat_joinHalves {l : Nat} (y z : Fin (2 ^ l) → Bool) :
    vecToNat (joinHalves y z) = vecToNat y * 2 ^ (2 ^ l) + vecToNat z := by
  rw [vecToNat_halves (joinHalves y z), leftHalf_joinHalves, rightHalf_joinHalves]

/-- First-visit exit ordering on a level-`l` `MockProto`: every exit `< evalProto l g x₂`
was already produced by some lexicographically smaller assignment `x₁`. -/
def FirstSeenBefore (l : Nat) (g : MockProto) : Prop :=
  ∀ x₂ : Fin (2 ^ l) → Bool, ∀ e₁ < evalProto l g x₂,
    ∃ x₁ : Fin (2 ^ l) → Bool, vecToNat x₁ < vecToNat x₂ ∧ evalProto l g x₁ = e₁

/-- `List.range' a m` is strictly increasing (`List.Pairwise (· < ·)`). -/
theorem pairwise_lt_range' : ∀ (a m : Nat), List.Pairwise (· < ·) (List.range' a m)
  | _, 0 => List.Pairwise.nil
  | a, m + 1 => by
    rw [List.range'_succ]
    refine List.pairwise_cons.mpr ⟨?_, pairwise_lt_range' (a + 1) m⟩
    intro x hx
    rw [List.mem_range'] at hx
    rcases hx with ⟨i, _, rfl⟩
    omega

/-- If `L.filter p` is strictly increasing under `<`, then smaller passing elements appear at
strictly smaller indices in `L`. -/
theorem index_lt_of_pairwise_filter :
    ∀ {L : List Nat} {p : Nat → Bool},
      List.Pairwise (· < ·) (L.filter p) →
      ∀ {i₁ i₂ : Nat} (hi₁ : i₁ < L.length) (hi₂ : i₂ < L.length),
        p L[i₁] = true → p L[i₂] = true → L[i₁] < L[i₂] → i₁ < i₂
  | [], _, _, _, _, hi₁, _, _, _, _ => by cases hi₁
  | x :: xs, p, hpw, 0, 0, _, _, _, _, hlt => by exact absurd hlt (Nat.lt_irrefl _)
  | x :: xs, p, hpw, 0, j₂ + 1, _, _, _, _, _ => Nat.zero_lt_succ j₂
  | x :: xs, p, hpw, j₁ + 1, 0, hi₁, _, hp₁, hp₂, hlt => by
    simp only [List.getElem_cons_zero] at hp₂ hlt
    simp only [List.getElem_cons_succ] at hp₁ hlt
    simp only [List.filter_cons, hp₂, ↓reduceIte, List.pairwise_cons] at hpw
    have hi1' : j₁ < xs.length := Nat.lt_of_succ_lt_succ hi₁
    have hmem : xs[j₁]'hi1' ∈ xs.filter p :=
      List.mem_filter.mpr ⟨List.getElem_mem hi1', hp₁⟩
    have hxlt := hpw.1 (xs[j₁]'hi1') hmem
    omega
  | x :: xs, p, hpw, j₁ + 1, j₂ + 1, hi₁, hi₂, hp₁, hp₂, hlt => by
    have hpw_xs : List.Pairwise (· < ·) (xs.filter p) := by
      rw [List.filter_cons] at hpw
      by_cases hx : p x = true
      · simp only [hx, ↓reduceIte, List.pairwise_cons] at hpw
        exact hpw.2
      · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hpw
        exact hpw
    exact Nat.succ_lt_succ
      (index_lt_of_pairwise_filter hpw_xs
        (Nat.lt_of_succ_lt_succ hi₁) (Nat.lt_of_succ_lt_succ hi₂) hp₁ hp₂ hlt)

/-- Every valid `IsProtoCFLOBDD l g` satisfies `FirstSeenBefore l g` via Definition A.1
Invariant (2b) / (4). -/
theorem IsProtoCFLOBDD.firstSeenBefore :
    ∀ {l : Nat} {g : MockProto}, IsProtoCFLOBDD l g → FirstSeenBefore l g
  | 0, .dc, _, x₂, e₁, he₁ => by
    simp [evalProto] at he₁
  | 0, .fork, _, x₂, e₁, he₁ => by
    unfold evalProto at he₁
    cases hx : x₂ ⟨0, by decide⟩
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at he₁
      omega
    · simp only [hx, ↓reduceIte] at he₁
      have he0 : e₁ = 0 := by omega
      subst he0
      refine ⟨fun _ => false, ?_, ?_⟩
      · have hv0 : vecToNat (fun _ : Fin (2 ^ 0) => false) = 0 := by decide
        have hv2 : vecToNat x₂ = 1 := by
          change 2 * vecToNat (fun i : Fin 0 => x₂ ⟨i.val, by omega⟩) +
            (if x₂ ⟨0, by decide⟩ then 1 else 0) = 1
          have hz : vecToNat (fun i : Fin 0 => x₂ ⟨i.val, by omega⟩) = 0 := rfl
          rw [hz, hx]
          rfl
        omega
      · simp [evalProto]
  | 0, .node _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _ + 1, .dc, hp, _, _, _ => False.elim hp
  | _ + 1, .fork, hp, _, _, _ => False.elim hp
  | l + 1, .node m e aCallee aReturn bConns, hp, x₂, e₁, he₁ => by
    rcases hp with ⟨ha, hb, hpos, hmid, haRet, hlen, hscan, hnodup⟩
    set mid := evalProto l aCallee (leftHalf x₂)
    have hmid_lt : mid < bConns.length := by rw [hlen, hmid]; exact evalProto_lt ha _
    have hsf := scanPrefixFrontier_spec bConns 0 e hscan mid hmid_lt
    set n_mid := scanPrefixFrontier 0 bConns mid
    set n_next := scanPrefixFrontier 0 bConns (mid + 1)
    set bCallee := bConns[mid].1
    set rt := bConns[mid].2
    have hb_valid : IsProtoCFLOBDD l bCallee := hb bConns[mid] (List.getElem_mem hmid_lt)
    set bExit := evalProto l bCallee (rightHalf x₂)
    have hbExit_lt : bExit < rt.length := by
      rw [hsf.2.2.2.1]; exact evalProto_lt hb_valid _
    have heval_eq : evalProto (l + 1) (.node m e aCallee aReturn bConns) x₂ = rt[bExit] := by
      unfold evalProto
      dsimp only
      rw [List.getElem?_eq_getElem hmid_lt]
      simp only [List.getElem?_eq_getElem hbExit_lt, Option.getD_some, mid, bCallee, bExit, rt]
    rw [heval_eq] at he₁
    by_cases hlt_mid : e₁ < n_mid
    · obtain ⟨mid', hmid'lt, hmem⟩ := hsf.2.2.2.2.2.2.2.1 e₁ (Nat.zero_le _) hlt_mid
      have hmid'_len : mid' < bConns.length := Nat.lt_trans hmid'lt hmid_lt
      have hsf' := scanPrefixFrontier_spec bConns 0 e hscan mid' hmid'_len
      have hb'_valid : IsProtoCFLOBDD l bConns[mid'].1 := hb bConns[mid'] (List.getElem_mem hmid'_len)
      obtain ⟨idx', hidx'_lt, hidx'_eq⟩ := List.getElem_of_mem hmem
      have hidx'_exits : idx' < bConns[mid'].1.numExits := by rw [← hsf'.2.2.2.1]; exact hidx'_lt
      obtain ⟨z₁, hz₁⟩ := evalProto_surjective hb'_valid idx' hidx'_exits
      obtain ⟨y₁, hy₁_vec, hy₁_eval⟩ :=
        IsProtoCFLOBDD.firstSeenBefore ha (leftHalf x₂) mid' hmid'lt
      refine ⟨joinHalves y₁ z₁, ?_, ?_⟩
      · rw [vecToNat_joinHalves, vecToNat_halves x₂]
        have hz₁_lt := vecToNat_lt z₁
        have hy₁_le : (vecToNat y₁ + 1) * 2 ^ (2 ^ l) ≤ vecToNat (leftHalf x₂) * 2 ^ (2 ^ l) :=
          Nat.mul_le_mul_right _ hy₁_vec
        rw [Nat.add_mul, Nat.one_mul] at hy₁_le
        omega
      · unfold evalProto
        dsimp only
        rw [leftHalf_joinHalves, rightHalf_joinHalves, hy₁_eval, List.getElem?_eq_getElem hmid'_len]
        dsimp only
        rw [hz₁, List.getElem?_eq_getElem hidx'_lt]
        exact hidx'_eq
    · have hle_mid : n_mid ≤ e₁ := Nat.le_of_not_lt hlt_mid
      have he_lt_next : rt[bExit] < n_next := hsf.2.2.2.2.2.2.1 rt[bExit] (List.getElem_mem hbExit_lt)
      have he₁_lt_next : e₁ < n_next := Nat.lt_trans he₁ he_lt_next
      have he₁_mem : e₁ ∈ rt := hsf.2.2.2.2.2.2.2.2 e₁ hle_mid he₁_lt_next
      obtain ⟨bExit₁, hbExit₁_lt, hbExit₁_eq⟩ := List.getElem_of_mem he₁_mem
      have hpw : List.Pairwise (· < ·) (rt.filter (fun t => decide (n_mid ≤ t))) := by
        rw [hsf.2.2.2.2.2.1]
        exact pairwise_lt_range' n_mid (n_next - n_mid)
      have hre : rt[bExit] < n_next := he_lt_next
      have hle_e : n_mid ≤ rt[bExit] := Nat.le_trans hle_mid (Nat.le_of_lt he₁)
      have hbExit₁_lt_bExit : bExit₁ < bExit := by
        apply index_lt_of_pairwise_filter hpw hbExit₁_lt hbExit_lt
        · rw [hbExit₁_eq, decide_eq_true_eq]; exact hle_mid
        · rw [decide_eq_true_eq]; exact hle_e
        · rw [hbExit₁_eq]; exact he₁
      obtain ⟨z₁, hz₁_vec, hz₁_eval⟩ :=
        IsProtoCFLOBDD.firstSeenBefore hb_valid (rightHalf x₂) bExit₁ hbExit₁_lt_bExit
      refine ⟨joinHalves (leftHalf x₂) z₁, ?_, ?_⟩
      · rw [vecToNat_joinHalves, vecToNat_halves x₂]
        omega
      · unfold evalProto
        dsimp only
        rw [leftHalf_joinHalves, rightHalf_joinHalves]
        change (match bConns[mid]? with
          | some (bC, bR) => bR[evalProto l bC z₁]?.getD 0
          | none => 0) = e₁
        rw [List.getElem?_eq_getElem hmid_lt]
        dsimp only
        change rt[evalProto l bCallee z₁]?.getD 0 = e₁
        rw [hz₁_eval, List.getElem?_eq_getElem hbExit₁_lt]
        exact hbExit₁_eq

/-- If two level-`l` prototypes share the same input partition and both satisfy `FirstSeenBefore`,
their `evalProto` functions are pointwise identical. -/
theorem evalProto_eq_of_same_partition_and_firstSeenBefore {l : Nat} {g₁ g₂ : MockProto}
    (hf₁ : FirstSeenBefore l g₁) (hf₂ : FirstSeenBefore l g₂)
    (hpart : ∀ x₁ x₂ : Fin (2 ^ l) → Bool,
      evalProto l g₁ x₁ = evalProto l g₁ x₂ ↔ evalProto l g₂ x₁ = evalProto l g₂ x₂) :
    ∀ x : Fin (2 ^ l) → Bool, evalProto l g₁ x = evalProto l g₂ x := by
  have hstrong : ∀ (t : Nat) (x : Fin (2 ^ l) → Bool), vecToNat x ≤ t →
      evalProto l g₁ x = evalProto l g₂ x := by
    intro t
    induction t with
    | zero =>
      intro x hx
      by_cases hlt1 : 0 < evalProto l g₁ x
      · obtain ⟨x₁, hx₁, _⟩ := hf₁ x 0 hlt1
        omega
      · by_cases hlt2 : 0 < evalProto l g₂ x
        · obtain ⟨x₁, hx₁, _⟩ := hf₂ x 0 hlt2
          omega
        · omega
    | succ t ih =>
      intro x hx
      by_cases hex : ∃ x₀ : Fin (2 ^ l) → Bool, vecToNat x₀ < vecToNat x ∧
          evalProto l g₁ x₀ = evalProto l g₁ x
      · obtain ⟨x₀, hx₀_lt, hx₀_eq⟩ := hex
        have hx₀_eq₂ : evalProto l g₂ x₀ = evalProto l g₂ x := (hpart x₀ x).mp hx₀_eq
        have hih := ih x₀ (by omega)
        omega
      · have hex₂ : ¬ ∃ x₀ : Fin (2 ^ l) → Bool, vecToNat x₀ < vecToNat x ∧
            evalProto l g₂ x₀ = evalProto l g₂ x := by
          rintro ⟨x₀, hx₀_lt, hx₀_eq⟩
          exact hex ⟨x₀, hx₀_lt, (hpart x₀ x).mpr hx₀_eq⟩
        by_cases h12 : evalProto l g₁ x < evalProto l g₂ x
        · obtain ⟨x', hx'_lt, hx'_eq⟩ := hf₂ x (evalProto l g₁ x) h12
          have hih := ih x' (by omega)
          exact absurd ⟨x', hx'_lt, by rw [hih, hx'_eq]⟩ hex
        · by_cases h21 : evalProto l g₂ x < evalProto l g₁ x
          · obtain ⟨x', hx'_lt, hx'_eq⟩ := hf₁ x (evalProto l g₂ x) h21
            have hih := ih x' (by omega)
            exact absurd ⟨x', hx'_lt, by rw [← hih, hx'_eq]⟩ hex₂
          · omega
  intro x
  exact hstrong (vecToNat x) x (Nat.le_refl _)

/-- Theorem 2.5 (proto-level canonicity): valid level-`l` proto-CFLOBDDs inducing the same
partition on `Fin (2 ^ l) → Bool` have identical `evalProto` and are structurally equal. -/
theorem proto_canonicity :
    ∀ {l : Nat} {g₁ g₂ : MockProto},
      IsProtoCFLOBDD l g₁ → IsProtoCFLOBDD l g₂ →
      (∀ x₁ x₂ : Fin (2 ^ l) → Bool,
        evalProto l g₁ x₁ = evalProto l g₁ x₂ ↔ evalProto l g₂ x₁ = evalProto l g₂ x₂) →
      evalProto l g₁ = evalProto l g₂ ∧ g₁ = g₂
  | 0, g₁, g₂, hg₁, hg₂, hpart => by
    have hev : ∀ x, evalProto 0 g₁ x = evalProto 0 g₂ x :=
      evalProto_eq_of_same_partition_and_firstSeenBefore
        (IsProtoCFLOBDD.firstSeenBefore hg₁) (IsProtoCFLOBDD.firstSeenBefore hg₂) hpart
    refine ⟨funext hev, ?_⟩
    cases g₁ <;> cases g₂ <;> first
      | exact False.elim hg₁
      | exact False.elim hg₂
      | rfl
      | (have h := hev (fun _ => true); simp [evalProto] at h)
  | l + 1, g₁, g₂, hg₁, hg₂, hpart => by
    have hev : ∀ x, evalProto (l + 1) g₁ x = evalProto (l + 1) g₂ x :=
      evalProto_eq_of_same_partition_and_firstSeenBefore
        (IsProtoCFLOBDD.firstSeenBefore hg₁) (IsProtoCFLOBDD.firstSeenBefore hg₂) hpart
    refine ⟨funext hev, ?_⟩
    cases g₁ with
    | dc => exact False.elim hg₁
    | fork => exact False.elim hg₁
    | node m₁ e₁ a₁ aRet₁ bConns₁ =>
      cases g₂ with
      | dc => exact False.elim hg₂
      | fork => exact False.elim hg₂
      | node m₂ e₂ a₂ aRet₂ bConns₂ =>
        have hp₁ : IsProtoCFLOBDD (l + 1) (.node m₁ e₁ a₁ aRet₁ bConns₁) := hg₁
        have hp₂ : IsProtoCFLOBDD (l + 1) (.node m₂ e₂ a₂ aRet₂ bConns₂) := hg₂
        rcases hg₁ with ⟨ha₁, hb₁, hpos₁, hmid₁, haRet₁, hlen₁, hscan₁, hnodup₁⟩
        rcases hg₂ with ⟨ha₂, hb₂, hpos₂, hmid₂, haRet₂, hlen₂, hscan₂, hnodup₂⟩
        have he_eq : e₁ = e₂ := by
          apply Nat.le_antisymm
          · by_contra hgt
            have hlt : e₂ < e₁ := Nat.lt_of_not_ge hgt
            obtain ⟨x, hx⟩ := evalProto_surjective hp₁ e₂ hlt
            have h2 := evalProto_lt hp₂ x
            rw [← hev x, hx] at h2
            exact Nat.lt_irrefl _ h2
          · by_contra hgt
            have hlt : e₁ < e₂ := Nat.lt_of_not_ge hgt
            obtain ⟨x, hx⟩ := evalProto_surjective hp₂ e₁ hlt
            have h1 := evalProto_lt hp₁ x
            rw [hev x, hx] at h1
            exact Nat.lt_irrefl _ h1
        have ha_part : ∀ y₁ y₂ : Fin (2 ^ l) → Bool,
            evalProto l a₁ y₁ = evalProto l a₁ y₂ ↔ evalProto l a₂ y₁ = evalProto l a₂ y₂ := by
          have dir : ∀ (mA mB eA eB : Nat) (aA aB : MockProto) (aRA aRB : List Nat)
              (bCA bCB : List (MockProto × List Nat)),
              IsProtoCFLOBDD (l + 1) (.node mA eA aA aRA bCA) →
              IsProtoCFLOBDD (l + 1) (.node mB eB aB aRB bCB) →
              (∀ x, evalProto (l + 1) (.node mA eA aA aRA bCA) x =
                evalProto (l + 1) (.node mB eB aB aRB bCB) x) →
              ∀ y₁ y₂, evalProto l aA y₁ ≠ evalProto l aA y₂ →
                evalProto l aB y₁ ≠ evalProto l aB y₂ := by
            intro mA mB eA eB aA aB aRA aRB bCA bCB hpA hpB heqAB y₁ y₂ hneA heqB
            have haA := hpA.1
            have hmidA := hpA.2.2.2.1
            have hm₁ : evalProto l aA y₁ < mA := hmidA ▸ evalProto_lt haA y₁
            have hm₂ : evalProto l aA y₂ < mA := hmidA ▸ evalProto_lt haA y₂
            obtain ⟨xR, hxR⟩ := evalProto_middle_distinguish hpA
              (fun {q₁ q₂} hq₁ hq₂ hp => proto_canonicity hq₁ hq₂ hp) hm₁ hm₂ hneA
            have hA := heqAB (joinHalves y₁ xR)
            have hB := heqAB (joinHalves y₂ xR)
            have hlenA := hpA.2.2.2.2.2.1
            have hm₁' : evalProto l aA y₁ < bCA.length := hlenA ▸ hm₁
            have hm₂' : evalProto l aA y₂ < bCA.length := hlenA ▸ hm₂
            have hs1 : evalProto (l + 1) (.node mA eA aA aRA bCA) (joinHalves y₁ xR) =
                bCA[evalProto l aA y₁].2[evalProto l bCA[evalProto l aA y₁].1 xR]?.getD 0 := by
              conv_lhs => unfold evalProto
              dsimp only
              rw [leftHalf_joinHalves, rightHalf_joinHalves, List.getElem?_eq_getElem hm₁']
            have hs2 : evalProto (l + 1) (.node mA eA aA aRA bCA) (joinHalves y₂ xR) =
                bCA[evalProto l aA y₂].2[evalProto l bCA[evalProto l aA y₂].1 xR]?.getD 0 := by
              conv_lhs => unfold evalProto
              dsimp only
              rw [leftHalf_joinHalves, rightHalf_joinHalves, List.getElem?_eq_getElem hm₂']
            have hB_eq : evalProto (l + 1) (.node mB eB aB aRB bCB) (joinHalves y₁ xR) =
                evalProto (l + 1) (.node mB eB aB aRB bCB) (joinHalves y₂ xR) := by
              conv_lhs => unfold evalProto
              conv_rhs => unfold evalProto
              dsimp only
              simp only [leftHalf_joinHalves, rightHalf_joinHalves, heqB]
            rw [hs1] at hA
            rw [hs2] at hB
            exact hxR (hA.trans (hB_eq.trans hB.symm))
          intro y₁ y₂
          constructor
          · intro h
            by_contra hne
            exact dir m₂ m₁ e₂ e₁ a₂ a₁ aRet₂ aRet₁ bConns₂ bConns₁
              hp₂ hp₁
              (fun x => (hev x).symm) y₁ y₂ hne h
          · intro h
            by_contra hne
            exact dir m₁ m₂ e₁ e₂ a₁ a₂ aRet₁ aRet₂ bConns₁ bConns₂
              hp₁ hp₂
              hev y₁ y₂ hne h
        obtain ⟨_, ha_eq⟩ := proto_canonicity ha₁ ha₂ ha_part
        have hm_eq : m₁ = m₂ := by rw [hmid₁, hmid₂, ha_eq]
        have haRet_eq : aRet₁ = aRet₂ := by rw [haRet₁, haRet₂, hm_eq]
        have hbConns_eq : bConns₁ = bConns₂ := by
          apply List.ext_getElem
          · rw [hlen₁, hlen₂, hm_eq]
          · intro mid hm1 hm2
            have hm1' : mid < a₁.numExits := by rw [← hmid₁, ← hlen₁]; exact hm1
            obtain ⟨y, hy⟩ := evalProto_surjective ha₁ mid hm1'
            have hy₂ : evalProto l a₂ y = mid := by rw [← ha_eq, hy]
            set c₁ := bConns₁[mid]
            set c₂ := bConns₂[mid]
            have hc₁_valid : IsProtoCFLOBDD l c₁.1 := hb₁ c₁ (List.getElem_mem hm1)
            have hc₂_valid : IsProtoCFLOBDD l c₂.1 := hb₂ c₂ (List.getElem_mem hm2)
            have hsc₁ := (scanBConns_spec bConns₁ 0 e₁ hscan₁).2.1 mid hm1
            have hsc₂ := (scanBConns_spec bConns₂ 0 e₂ hscan₂).2.1 mid hm2
            have hrow_eq : ∀ z : Fin (2 ^ l) → Bool,
                c₁.2[evalProto l c₁.1 z]'(hsc₁.1.symm ▸ evalProto_lt hc₁_valid z) =
                  c₂.2[evalProto l c₂.1 z]'(hsc₂.1.symm ▸ evalProto_lt hc₂_valid z) := by
              intro z
              have hz := hev (joinHalves y z)
              have hs1 : evalProto (l + 1) (.node m₁ e₁ a₁ aRet₁ bConns₁) (joinHalves y z) =
                  c₁.2[evalProto l c₁.1 z]'(hsc₁.1.symm ▸ evalProto_lt hc₁_valid z) := by
                conv_lhs => unfold evalProto
                dsimp only
                rw [leftHalf_joinHalves, rightHalf_joinHalves, hy, List.getElem?_eq_getElem hm1]
                dsimp only
                rw [List.getElem?_eq_getElem (hsc₁.1.symm ▸ evalProto_lt hc₁_valid z)]
                rfl
              have hs2 : evalProto (l + 1) (.node m₂ e₂ a₂ aRet₂ bConns₂) (joinHalves y z) =
                  c₂.2[evalProto l c₂.1 z]'(hsc₂.1.symm ▸ evalProto_lt hc₂_valid z) := by
                conv_lhs => unfold evalProto
                dsimp only
                rw [leftHalf_joinHalves, rightHalf_joinHalves, hy₂, List.getElem?_eq_getElem hm2]
                dsimp only
                rw [List.getElem?_eq_getElem (hsc₂.1.symm ▸ evalProto_lt hc₂_valid z)]
                rfl
              rw [← hs1, ← hs2]
              exact hz
            have hb_part : ∀ z₁ z₂ : Fin (2 ^ l) → Bool,
                evalProto l c₁.1 z₁ = evalProto l c₁.1 z₂ ↔
                  evalProto l c₂.1 z₁ = evalProto l c₂.1 z₂ := by
              have hinj₁ := List.nodup_iff_injective_getElem.mp hsc₁.2.1
              have hinj₂ := List.nodup_iff_injective_getElem.mp hsc₂.2.1
              intro z₁ z₂
              constructor
              · intro hz
                have hr : c₂.2[evalProto l c₂.1 z₁]'(hsc₂.1.symm ▸ evalProto_lt hc₂_valid z₁) =
                    c₂.2[evalProto l c₂.1 z₂]'(hsc₂.1.symm ▸ evalProto_lt hc₂_valid z₂) := by
                  rw [← hrow_eq z₁, ← hrow_eq z₂]; simp only [hz]
                exact congrArg Fin.val (@hinj₂ ⟨_, hsc₂.1.symm ▸ evalProto_lt hc₂_valid z₁⟩
                  ⟨_, hsc₂.1.symm ▸ evalProto_lt hc₂_valid z₂⟩ hr)
              · intro hz
                have hr : c₁.2[evalProto l c₁.1 z₁]'(hsc₁.1.symm ▸ evalProto_lt hc₁_valid z₁) =
                    c₁.2[evalProto l c₁.1 z₂]'(hsc₁.1.symm ▸ evalProto_lt hc₁_valid z₂) := by
                  rw [hrow_eq z₁, hrow_eq z₂]; simp only [hz]
                exact congrArg Fin.val (@hinj₁ ⟨_, hsc₁.1.symm ▸ evalProto_lt hc₁_valid z₁⟩
                  ⟨_, hsc₁.1.symm ▸ evalProto_lt hc₁_valid z₂⟩ hr)
            obtain ⟨hb_ev, hb_eq⟩ := proto_canonicity hc₁_valid hc₂_valid hb_part
            have hrt_eq : c₁.2 = c₂.2 := by
              apply List.ext_getElem
              · rw [hsc₁.1, hsc₂.1, hb_eq]
              · intro idx hidx₁ _
                have hidx' : idx < c₁.1.numExits := hsc₁.1 ▸ hidx₁
                obtain ⟨z, hz⟩ := evalProto_surjective hc₁_valid idx hidx'
                have hz₂ : evalProto l c₂.1 z = idx := by rw [← hb_ev, hz]
                have hr := hrow_eq z
                simp only [hz, hz₂] at hr
                exact hr
            exact Prod.ext hb_eq hrt_eq
        subst hm_eq
        subst he_eq
        subst ha_eq
        subst haRet_eq
        subst hbConns_eq
        rfl

/-- Unconditional instantiation of `evalProto_distinguish_reachProtoAt` using `proto_canonicity`. -/
theorem evalProto_distinguish {k : Nat} {p : MockProto} (hp : IsProtoCFLOBDD k p) {l j : Nat}
    (hlk : l ≤ k) (hj : j < 2 ^ k) (hdvd : 2 ^ l ∣ j)
    {x₁ x₂ : Fin (2 ^ k) → Bool} {g : MockProto}
    (hreach : reachProtoAt k p l j x₁ = some g)
    (hpre : ∀ i : Fin (2 ^ k), i.val < j → x₁ i = x₂ i)
    (hjw : j + 2 ^ l ≤ 2 ^ k) :
    evalProto l g (sliceAssign hjw x₁) ≠ evalProto l g (sliceAssign hjw x₂) →
    ∃ β : Fin (2 ^ k - (j + 2 ^ l)) → Bool,
      let z₁ : Fin (2 ^ k) → Bool := fun i =>
        if h : i.val < j + 2 ^ l then x₁ i else β ⟨i.val - (j + 2 ^ l), by omega⟩
      let z₂ : Fin (2 ^ k) → Bool := fun i =>
        if h : i.val < j + 2 ^ l then x₂ i else β ⟨i.val - (j + 2 ^ l), by omega⟩
      evalProto k p z₁ ≠ evalProto k p z₂ :=
  evalProto_distinguish_reachProtoAt (fun h1 h2 hp => proto_canonicity h1 h2 hp)
    hp hlk hj hdvd hreach hpre hjw

/-- Theorem 2.5 (full CFLOBDD canonicity): valid `CFLOBDD k α` representations evaluating to the
same function are structurally identical. -/
theorem cflobdd_canonicity {k : Nat} {α : Type} [Inhabited α] {C₁ C₂ : CFLOBDD k α}
    (hC₁ : IsCFLOBDD C₁) (hC₂ : IsCFLOBDD C₂)
    (heq : ∀ x : Fin (2 ^ k) → Bool, evalCFLOBDD C₁ x = evalCFLOBDD C₂ x) :
    C₁ = C₂ := by
  rcases hC₁ with ⟨hp₁, hlen₁, hnd₁⟩
  rcases hC₂ with ⟨hp₂, hlen₂, hnd₂⟩
  have hpart : ∀ x₁ x₂ : Fin (2 ^ k) → Bool,
      evalProto k C₁.proto x₁ = evalProto k C₁.proto x₂ ↔
        evalProto k C₂.proto x₁ = evalProto k C₂.proto x₂ := by
    have hinj₁ := List.nodup_iff_injective_getElem.mp hnd₁
    have hinj₂ := List.nodup_iff_injective_getElem.mp hnd₂
    intro x₁ x₂
    have he₁ : ∀ x, evalCFLOBDD C₁ x =
        C₁.valTuple[evalProto k C₁.proto x]'(hlen₁.symm ▸ evalProto_lt hp₁ x) := by
      intro x
      unfold evalCFLOBDD
      rw [List.getElem?_eq_getElem (hlen₁.symm ▸ evalProto_lt hp₁ x)]
      rfl
    have he₂ : ∀ x, evalCFLOBDD C₂ x =
        C₂.valTuple[evalProto k C₂.proto x]'(hlen₂.symm ▸ evalProto_lt hp₂ x) := by
      intro x
      unfold evalCFLOBDD
      rw [List.getElem?_eq_getElem (hlen₂.symm ▸ evalProto_lt hp₂ x)]
      rfl
    constructor
    · intro h
      have hevC : evalCFLOBDD C₂ x₁ = evalCFLOBDD C₂ x₂ := by
        rw [← heq x₁, ← heq x₂]
        unfold evalCFLOBDD
        simp only [h]
      have hv : C₂.valTuple[evalProto k C₂.proto x₁]'(hlen₂.symm ▸ evalProto_lt hp₂ x₁) =
          C₂.valTuple[evalProto k C₂.proto x₂]'(hlen₂.symm ▸ evalProto_lt hp₂ x₂) := by
        rw [← he₂ x₁, ← he₂ x₂, hevC]
      exact congrArg Fin.val (@hinj₂ ⟨_, hlen₂.symm ▸ evalProto_lt hp₂ x₁⟩
        ⟨_, hlen₂.symm ▸ evalProto_lt hp₂ x₂⟩ hv)
    · intro h
      have hevC : evalCFLOBDD C₁ x₁ = evalCFLOBDD C₁ x₂ := by
        rw [heq x₁, heq x₂]
        unfold evalCFLOBDD
        simp only [h]
      have hv : C₁.valTuple[evalProto k C₁.proto x₁]'(hlen₁.symm ▸ evalProto_lt hp₁ x₁) =
          C₁.valTuple[evalProto k C₁.proto x₂]'(hlen₁.symm ▸ evalProto_lt hp₁ x₂) := by
        rw [← he₁ x₁, ← he₁ x₂, hevC]
      exact congrArg Fin.val (@hinj₁ ⟨_, hlen₁.symm ▸ evalProto_lt hp₁ x₁⟩
        ⟨_, hlen₁.symm ▸ evalProto_lt hp₁ x₂⟩ hv)
  obtain ⟨hev, hproto⟩ := proto_canonicity hp₁ hp₂ hpart
  have hval : C₁.valTuple = C₂.valTuple := by
    apply List.ext_getElem
    · rw [hlen₁, hlen₂, hproto]
    · intro idx hi1 hi2
      have hi' : idx < C₁.proto.numExits := hlen₁ ▸ hi1
      obtain ⟨x, hx⟩ := evalProto_surjective hp₁ idx hi'
      have hx₂ : evalProto k C₂.proto x = idx := by rw [← hev, hx]
      have he := heq x
      unfold evalCFLOBDD at he
      rw [hx, hx₂, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at he
      exact he
  cases C₁
  cases C₂
  dsimp only at hproto hval
  subst hproto
  subst hval
  rfl

/-! ## Section 2: Constructive `foldCFLOBDD`, Exact `l = 1` `Bell(4) = 15` Bijection, and Negative Controls -/

/-- Assigns global exit indices sequentially to a list of distinct target values `vs`, extending
`seen` with any previously unseen values. -/
def stepAssign {β : Type} [DecidableEq β] (seen : List β) : List β → List Nat × List β
  | [] => ([], seen)
  | v :: vs =>
    let p := match seen.findIdx? (· == v) with
      | some i => (i, seen)
      | none => (seen.length, seen ++ [v])
    let res := stepAssign p.2 vs
    (p.1 :: res.1, res.2)

/-- `stepAssign` preserves `seen` as a prefix, builds a duplicate-free compact return tuple, and
satisfies `bReturnCompactStep`. -/
theorem stepAssign_spec {β : Type} [DecidableEq β] :
    ∀ (vs seen : List β),
      seen.Nodup →
      vs.Nodup →
      let res := stepAssign seen vs
      res.1.length = vs.length ∧
      res.2.Nodup ∧
      (∃ ext : List β, res.2 = seen ++ ext) ∧
      (∀ k (hk : k < vs.length), ∃ idx, res.1[k]? = some idx ∧ res.2[idx]? = some vs[k]) ∧
      bReturnCompactStep seen.length vs.length res.1 = some res.2.length := by
  intro vs
  induction vs with
  | nil =>
    intro seen hnd_seen _
    unfold stepAssign
    refine ⟨rfl, hnd_seen, ⟨[], by simp⟩, fun k hk => by simp at hk, ?_⟩
    simp [bReturnCompactStep]
  | cons v vs ih =>
    intro seen hnd_seen hnd_vs
    have hnd_tail : vs.Nodup := (List.nodup_cons.mp hnd_vs).2
    have hv_notin : v ∉ vs := (List.nodup_cons.mp hnd_vs).1
    unfold stepAssign
    cases hfind : seen.findIdx? (· == v) with
    | some idx =>
      have hidx_lt : idx < seen.length := (List.findIdx?_eq_some_iff_getElem.mp hfind).1
      have hidx_val : seen[idx] = v := by
        have hv := (List.findIdx?_eq_some_iff_getElem.mp hfind).2.1
        simpa using hv
      obtain ⟨hlen, hnd2, ⟨ext, hext⟩, hlookup, hcomp⟩ := ih seen hnd_seen hnd_tail
      refine ⟨by simp [hlen], hnd2, ⟨ext, hext⟩, ?_, ?_⟩
      · intro k hk
        cases k with
        | zero =>
          refine ⟨idx, rfl, ?_⟩
          have hlt2 : idx < (seen ++ ext).length := by simp; omega
          simp only [List.getElem_cons_zero]
          rw [hext, List.getElem?_eq_getElem hlt2, List.getElem_append_left hidx_lt, hidx_val]
        | succ k' =>
          exact hlookup k' (Nat.lt_of_succ_lt_succ hk)
      · unfold bReturnCompactStep at hcomp ⊢
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcomp ⊢
        split_ifs at hcomp with h1 h2
        · have hidx_not_ge : ¬ seen.length ≤ idx := by omega
          have hfilt : (idx :: (stepAssign seen vs).1).filter (fun x => decide (seen.length ≤ x)) =
              (stepAssign seen vs).1.filter (fun x => decide (seen.length ≤ x)) := by
            simp only [List.filter_cons, decide_eq_false hidx_not_ge, Bool.false_eq_true, ↓reduceIte]
          have hnodup_new : (idx :: (stepAssign seen vs).1).Nodup := by
            refine List.nodup_cons.mpr ⟨?_, h1.2⟩
            intro hmem
            obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmem
            have hk_lt_vs : k < vs.length := by rw [← hlen]; exact hk_lt
            obtain ⟨idx', hidx'_get, hval'_get⟩ := hlookup k hk_lt_vs
            rw [List.getElem?_eq_getElem hk_lt, hk_eq, Option.some.injEq] at hidx'_get
            subst hidx'_get
            rw [hext, List.getElem?_eq_getElem (by simp; omega),
              List.getElem_append_left hidx_lt, hidx_val] at hval'_get
            simp only [Option.some.injEq] at hval'_get
            exact hv_notin (hval'_get ▸ List.getElem_mem hk_lt_vs)
          split_ifs with h1' h2'
          · rw [hfilt]; exact hcomp
          · rw [hfilt] at h2'; exact absurd h2 h2'
          · exact absurd ⟨by simp [hlen], hnodup_new⟩ h1'
    | none =>
      have hv_notin_seen : v ∉ seen := by
        intro hmem
        have hnone := List.findIdx?_eq_none_iff.mp hfind v hmem
        simp at hnone
      have hnd_seen1 : (seen ++ [v]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd_seen, List.nodup_singleton v, fun a ha b hb => by
          simp only [List.mem_singleton] at hb
          subst hb
          intro hab
          subst hab
          exact hv_notin_seen ha⟩
      obtain ⟨hlen, hnd2, ⟨ext, hext⟩, hlookup, hcomp⟩ :=
        ih (seen ++ [v]) hnd_seen1 hnd_tail
      refine ⟨by simp [hlen], hnd2, ⟨v :: ext, by rw [hext, List.append_assoc]; rfl⟩, ?_, ?_⟩
      · intro k hk
        cases k with
        | zero =>
          refine ⟨seen.length, rfl, ?_⟩
          have hlt2 : seen.length < ((seen ++ [v]) ++ ext).length := by simp
          rw [hext, List.getElem?_eq_getElem hlt2, List.getElem_append_left (by simp),
            List.getElem_append_right (Nat.le_refl _)]
          simp
        | succ k' =>
          exact hlookup k' (Nat.lt_of_succ_lt_succ hk)
      · unfold bReturnCompactStep at hcomp ⊢
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcomp ⊢
        split_ifs at hcomp with h1 h2
        · have hnodup_new : (seen.length :: (stepAssign (seen ++ [v]) vs).1).Nodup := by
            refine List.nodup_cons.mpr ⟨?_, h1.2⟩
            intro hmem
            obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmem
            have hk_lt_vs : k < vs.length := by rw [← hlen]; exact hk_lt
            obtain ⟨idx', hidx'_get, hval'_get⟩ := hlookup k hk_lt_vs
            rw [List.getElem?_eq_getElem hk_lt, hk_eq, Option.some.injEq] at hidx'_get
            subst hidx'_get
            have hlt_ext : seen.length < ((seen ++ [v]) ++ ext).length := by simp
            rw [hext, List.getElem?_eq_getElem hlt_ext, List.getElem_append_left (by simp),
              List.getElem_append_right (Nat.le_refl _)] at hval'_get
            simp only [Nat.sub_self, List.getElem_cons_zero, Option.some.injEq] at hval'_get
            exact hv_notin (hval'_get ▸ List.getElem_mem hk_lt_vs)
          have hfilt_tail : (stepAssign (seen ++ [v]) vs).1.filter (fun x => decide (seen.length ≤ x)) =
              (stepAssign (seen ++ [v]) vs).1.filter (fun x => decide (seen.length + 1 ≤ x)) := by
            apply List.filter_congr
            intro x hx
            obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hx
            have hk_lt_vs : k < vs.length := by rw [← hlen]; exact hk_lt
            obtain ⟨idx', hidx'_get, hval'_get⟩ := hlookup k hk_lt_vs
            rw [List.getElem?_eq_getElem hk_lt, hk_eq, Option.some.injEq] at hidx'_get
            subst hidx'_get
            by_cases hx_eq : x = seen.length
            · exfalso
              have hlt_ext : seen.length < ((seen ++ [v]) ++ ext).length := by simp
              rw [hx_eq, hext, List.getElem?_eq_getElem hlt_ext,
                List.getElem_append_left (by simp),
                List.getElem_append_right (Nat.le_refl _)] at hval'_get
              simp only [Nat.sub_self, List.getElem_cons_zero, Option.some.injEq] at hval'_get
              exact hv_notin (hval'_get ▸ List.getElem_mem hk_lt_vs)
            · by_cases hle : seen.length ≤ x
              · have hle1 : seen.length + 1 ≤ x := by omega
                simp [hle, hle1]
              · have hnot1 : ¬ seen.length + 1 ≤ x := by omega
                simp [hle, hnot1]
          have hlen_ext : (seen ++ [v]).length = seen.length + 1 := by simp
          rw [hlen_ext] at h2
          set tailF := (stepAssign (seen ++ [v]) vs).1.filter (fun x => decide (seen.length + 1 ≤ x))
          have hfilt_eq : (seen.length :: (stepAssign (seen ++ [v]) vs).1).filter
              (fun x => decide (seen.length ≤ x)) =
              List.range' seen.length (tailF.length + 1) := by
            rw [List.filter_cons]
            have hle_self : decide (seen.length ≤ seen.length) = true := decide_eq_true (Nat.le_refl _)
            rw [hle_self, hfilt_tail, h2, List.range'_succ]
            simp only [↓reduceIte, List.length_range']
          split_ifs with h1' h2'
          · rw [hfilt_eq]
            simp only [List.length_range', Option.some.injEq] at hcomp ⊢
            rw [hlen_ext] at hcomp
            change (seen.length + 1) + tailF.length = (stepAssign (seen ++ [v]) vs).2.length at hcomp
            omega
          · exfalso
            apply h2'
            rw [hfilt_eq]
            simp [List.length_range']
          · exact absurd ⟨by simp [hlen], hnodup_new⟩ h1'

/-- Auxiliary row builder used by `foldProtoAndValues` at level `l + 1`: processes each
middle vertex `mid ∈ mids` and constructs `(bConns, seenFinal)`. -/
def foldBuildBConns {β : Type} [DecidableEq β]
    (bOf : Nat → MockProto) (valsOf : Nat → List β)
    (seen : List β) : List Nat → List (MockProto × List Nat) × List β
  | [] => ([], seen)
  | mid :: mids =>
    let b := bOf mid
    let step := stepAssign seen (valsOf mid)
    let rest := foldBuildBConns bOf valsOf step.2 mids
    ((b, step.1) :: rest.1, rest.2)

/-- Specification for `foldBuildBConns`: validity, `scanBConns`, `seen` prefix invariant, and
value lookup across all built B-connections. -/
theorem foldBuildBConns_spec {β : Type} [DecidableEq β]
    (l : Nat) (bOf : Nat → MockProto) (valsOf : Nat → List β)
    (hb_valid : ∀ mid, IsProtoCFLOBDD l (bOf mid))
    (hvals_len : ∀ mid, (valsOf mid).length = (bOf mid).numExits)
    (hvals_nd : ∀ mid, (valsOf mid).Nodup) :
    ∀ (mids : List Nat) (seen : List β),
      seen.Nodup →
      let res := foldBuildBConns bOf valsOf seen mids
      res.1.length = mids.length ∧
      res.2.Nodup ∧
      (∀ c ∈ res.1, IsProtoCFLOBDD l c.1) ∧
      (∃ ext : List β, res.2 = seen ++ ext) ∧
      scanBConns seen.length res.1 = some res.2.length ∧
      (∀ (i : Nat) (hi : i < mids.length) (k : Nat) (hk : k < (valsOf mids[i]).length),
        ∃ c rt, res.1[i]? = some c ∧ c.1 = bOf mids[i] ∧
          c.2.length = (bOf mids[i]).numExits ∧
          c.2[k]? = some rt ∧ res.2[rt]? = some (valsOf mids[i])[k]) := by
  intro mids
  induction mids with
  | nil =>
    intro seen hnd
    unfold foldBuildBConns
    refine ⟨rfl, hnd, fun _ h => by simp at h, ⟨[], by simp⟩, rfl, fun _ hi => by simp at hi⟩
  | cons mid mids ih =>
    intro seen hnd
    unfold foldBuildBConns
    have hs := stepAssign_spec (valsOf mid) seen hnd (hvals_nd mid)
    obtain ⟨hlen, hnd2, hval_cb, ⟨ext2, hext2⟩, hscan2, hlu2⟩ := ih _ hs.2.1
    obtain ⟨ext1, hext1⟩ := hs.2.2.1
    refine ⟨by simp [hlen], hnd2, ?_, ⟨ext1 ++ ext2, by rw [hext2, hext1, List.append_assoc]⟩, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc'
      · exact hb_valid mid
      · exact hval_cb c hc'
    · unfold scanBConns
      dsimp only
      rw [← hvals_len mid, hs.2.2.2.2]
      exact hscan2
    · intro i hi k hk
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hk ⊢
        obtain ⟨rt, hrt_get, hval_get⟩ := hs.2.2.2.1 k hk
        have hlt1 : rt < (stepAssign seen (valsOf mid)).2.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hval_get
          cases hval_get
        refine ⟨(bOf mid, (stepAssign seen (valsOf mid)).1), rt, rfl, rfl,
          by rw [hs.1, hvals_len mid], hrt_get, ?_⟩
        rw [hext2, List.getElem?_eq_getElem (by simp; omega), List.getElem_append_left hlt1]
        rw [List.getElem?_eq_getElem hlt1] at hval_get
        exact hval_get
      | succ i' =>
        exact hlu2 i' (Nat.lt_of_succ_lt_succ hi) k hk

/-- Combined constructive fold producing both the canonical level-`l` `MockProto` and its
ordered `seen : List β` exit-value table for any function `f : (Fin (2 ^ l) → Bool) → β`. -/
def foldProtoAndValues : (l : Nat) → ∀ {β : Type} [DecidableEq β],
    ((Fin (2 ^ l) → Bool) → β) → MockProto × List β
  | 0, _, _, f =>
    let v0 := f (fun _ => false)
    let v1 := f (fun _ => true)
    if v0 = v1 then (.dc, [v0]) else (.fork, [v0, v1])
  | l + 1, β, _, f =>
    let row : (Fin (2 ^ l) → Bool) → List β := fun y =>
      (List.range (2 ^ (2 ^ l))).map (fun t => f (joinHalves y (natToVec (2 ^ l) t)))
    let aRes := foldProtoAndValues l row
    let aCallee := aRes.1
    let m := aCallee.numExits
    let yRep : Nat → Fin (2 ^ l) → Bool := fun mid =>
      natToVec (2 ^ l)
        (((List.range (2 ^ (2 ^ l))).find?
          (fun t => evalProto l aCallee (natToVec (2 ^ l) t) == mid)).getD 0)
    let bOf : Nat → MockProto := fun mid =>
      (foldProtoAndValues l (fun z => f (joinHalves (yRep mid) z))).1
    let valsOf : Nat → List β := fun mid =>
      (foldProtoAndValues l (fun z => f (joinHalves (yRep mid) z))).2
    let built := foldBuildBConns bOf valsOf [] (List.range m)
    (.node m built.2.length aCallee (List.range m) built.1, built.2)

/-- Correctness invariant of `foldProtoAndValues`: produces a valid `MockProto`, duplicate-free
value table matching `numExits`, and exact function recovery through `valTuple`. -/
theorem foldProtoAndValues_spec :
    ∀ (l : Nat) {β : Type} [DecidableEq β] (f : (Fin (2 ^ l) → Bool) → β),
      let res := foldProtoAndValues l f
      IsProtoCFLOBDD l res.1 ∧
      res.2.length = res.1.numExits ∧
      res.2.Nodup ∧
      (∀ x : Fin (2 ^ l) → Bool,
        res.2[evalProto l res.1 x]?.getD (f x) = f x) := by
  intro l
  induction l with
  | zero =>
    intro β _ f
    unfold foldProtoAndValues
    dsimp only
    split_ifs with h01
    · refine ⟨trivial, rfl, List.nodup_singleton _, fun x => ?_⟩
      simp only [evalProto, List.getElem?_cons_zero, Option.getD_some]
      cases hxb : x ⟨0, by decide⟩
      · congr 1; funext i; have hi0 : i = ⟨0, by decide⟩ := by have := i.isLt; ext; omega
        rw [hi0, hxb]
      · rw [h01]; congr 1; funext i; have hi0 : i = ⟨0, by decide⟩ := by have := i.isLt; ext; omega
        rw [hi0, hxb]
    · refine ⟨trivial, rfl, ?_, fun x => ?_⟩
      · exact List.nodup_cons.mpr ⟨fun h => by simp only [List.mem_singleton] at h; exact h01 h,
          List.nodup_singleton _⟩
      · unfold evalProto
        dsimp only
        cases hxb : x ⟨0, by decide⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, Option.getD_some]
          congr 1; funext i; have hi0 : i = ⟨0, by decide⟩ := by have := i.isLt; ext; omega
          rw [hi0, hxb]
        · simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          congr 1; funext i; have hi0 : i = ⟨0, by decide⟩ := by have := i.isLt; ext; omega
          rw [hi0, hxb]
  | succ l ih =>
    intro β _ f
    unfold foldProtoAndValues
    dsimp only
    set row : (Fin (2 ^ l) → Bool) → List β := fun y =>
      (List.range (2 ^ (2 ^ l))).map (fun t => f (joinHalves y (natToVec (2 ^ l) t)))
    have ha := ih row
    set aRes := foldProtoAndValues l row
    set aCallee := aRes.1
    set m := aCallee.numExits
    set yRep : Nat → Fin (2 ^ l) → Bool := fun mid =>
      natToVec (2 ^ l)
        (((List.range (2 ^ (2 ^ l))).find?
          (fun t => evalProto l aCallee (natToVec (2 ^ l) t) == mid)).getD 0)
    have ha_valid : IsProtoCFLOBDD l aCallee := ha.1
    have hyRep_eval : ∀ mid < m, evalProto l aCallee (yRep mid) = mid := by
      intro mid hmid
      obtain ⟨y, hy⟩ := evalProto_surjective ha_valid mid hmid
      have hfind_some : ∃ t, (List.range (2 ^ (2 ^ l))).find?
          (fun t => evalProto l aCallee (natToVec (2 ^ l) t) == mid) = some t := by
        have hmem : vecToNat y ∈ List.range (2 ^ (2 ^ l)) :=
          List.mem_range.mpr (vecToNat_lt y)
        have hpred : (evalProto l aCallee (natToVec (2 ^ l) (vecToNat y)) == mid) = true := by
          rw [natToVec_vecToNat, hy, beq_iff_eq]
        have his : ((List.range (2 ^ (2 ^ l))).find?
            (fun t => evalProto l aCallee (natToVec (2 ^ l) t) == mid)).isSome = true :=
          List.find?_isSome.mpr ⟨vecToNat y, hmem, hpred⟩
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp his
        exact ⟨t, ht⟩
      obtain ⟨t, ht⟩ := hfind_some
      have ht_pred := List.find?_some ht
      simp only [beq_iff_eq] at ht_pred
      change evalProto l aCallee (natToVec (2 ^ l)
        (((List.range (2 ^ (2 ^ l))).find? _).getD 0)) = mid
      rw [ht]
      exact ht_pred
    have ha_inj_row : ∀ y₁ y₂ : Fin (2 ^ l) → Bool,
        evalProto l aCallee y₁ = evalProto l aCallee y₂ → row y₁ = row y₂ := by
      intro y₁ y₂ heq
      have h1 := ha.2.2.2 y₁
      have h2 := ha.2.2.2 y₂
      rw [← h1, ← h2, heq]
      have hlt : evalProto l aCallee y₂ < aRes.2.length := by
        rw [ha.2.1]; exact evalProto_lt ha_valid y₂
      rw [List.getElem?_eq_getElem hlt]
      simp only [Option.getD_some]
    have ha_inj_f : ∀ y₁ y₂ : Fin (2 ^ l) → Bool,
        evalProto l aCallee y₁ = evalProto l aCallee y₂ →
        ∀ z : Fin (2 ^ l) → Bool, f (joinHalves y₁ z) = f (joinHalves y₂ z) := by
      intro y₁ y₂ heq z
      have hrow := ha_inj_row y₁ y₂ heq
      have ht_lt : vecToNat z < (List.range (2 ^ (2 ^ l))).length := by
        rw [List.length_range]; exact vecToNat_lt z
      have hith := congrArg (fun L : List β => L[vecToNat z]?) hrow
      simp only [row, List.getElem?_map, List.getElem?_eq_getElem ht_lt, List.getElem_range,
        Option.map_some, Option.some.injEq, natToVec_vecToNat] at hith
      exact hith
    set bOf : Nat → MockProto := fun mid =>
      (foldProtoAndValues l (fun z => f (joinHalves (yRep mid) z))).1
    set valsOf : Nat → List β := fun mid =>
      (foldProtoAndValues l (fun z => f (joinHalves (yRep mid) z))).2
    have hb_spec : ∀ mid, IsProtoCFLOBDD l (bOf mid) ∧
        (valsOf mid).length = (bOf mid).numExits ∧
        (valsOf mid).Nodup ∧
        ∀ z, (valsOf mid)[evalProto l (bOf mid) z]?.getD (f (joinHalves (yRep mid) z)) =
          f (joinHalves (yRep mid) z) := fun mid => ih (fun z => f (joinHalves (yRep mid) z))
    have hbuilt := foldBuildBConns_spec l bOf valsOf
      (fun mid => (hb_spec mid).1) (fun mid => (hb_spec mid).2.1) (fun mid => (hb_spec mid).2.2.1)
      (List.range m) [] List.nodup_nil
    set built := foldBuildBConns bOf valsOf [] (List.range m)
    have hpos_built : 1 ≤ built.2.length := by
      have hm_pos : 1 ≤ m := IsProtoCFLOBDD.numExits_pos ha_valid
      have h0_lt : 0 < (List.range m).length := by rw [List.length_range]; exact hm_pos
      obtain ⟨c0, rt0, _, _, _, _, hval0⟩ := hbuilt.2.2.2.2.2 0 h0_lt 0 (by
        rw [List.getElem_range, (hb_spec 0).2.1]
        exact IsProtoCFLOBDD.numExits_pos (hb_spec 0).1)
      by_contra hle
      have hz : built.2.length ≤ rt0 := by omega
      rw [List.getElem?_eq_none hz] at hval0
      cases hval0
    have hconns_nodup : built.1.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq_pair
      have hi1_m : i₁ < m := by
        have := hbuilt.1; rw [List.length_range] at this; omega
      have hi2_m : i₂ < m := by
        have := hbuilt.1; rw [List.length_range] at this; omega
      have hy_part : ∀ z : Fin (2 ^ l) → Bool,
          f (joinHalves (yRep i₁) z) = f (joinHalves (yRep i₂) z) := by
        intro z
        have he₁ : evalProto l (bOf i₁) z < (valsOf i₁).length := by
          rw [(hb_spec i₁).2.1]; exact evalProto_lt (hb_spec i₁).1 z
        have he₂ : evalProto l (bOf i₂) z < (valsOf i₂).length := by
          rw [(hb_spec i₂).2.1]; exact evalProto_lt (hb_spec i₂).1 z
        obtain ⟨c₁, rt₁, hc1_get, hc1_fst, _, hrt1_get, hval1_get⟩ :=
          hbuilt.2.2.2.2.2 i₁ (by rw [List.length_range]; exact hi1_m)
            (evalProto l (bOf i₁) z) (by rw [List.getElem_range]; exact he₁)
        obtain ⟨c₂, rt₂, hc2_get, hc2_fst, _, hrt2_get, hval2_get⟩ :=
          hbuilt.2.2.2.2.2 i₂ (by rw [List.length_range]; exact hi2_m)
            (evalProto l (bOf i₂) z) (by rw [List.getElem_range]; exact he₂)
        simp only [List.getElem_range] at hc1_fst hc2_fst hval1_get hval2_get
        have hc1_eq : c₁ = built.1[i₁]'hi₁ := by
          rw [List.getElem?_eq_getElem hi₁, Option.some.injEq] at hc1_get; exact hc1_get.symm
        have hc2_eq : c₂ = built.1[i₂]'hi₂ := by
          rw [List.getElem?_eq_getElem hi₂, Option.some.injEq] at hc2_get; exact hc2_get.symm
        have hpair' : c₁ = c₂ := hc1_eq.trans (heq_pair.trans hc2_eq.symm)
        have hbfst : bOf i₁ = bOf i₂ := hc1_fst.symm.trans ((congrArg Prod.fst hpair').trans hc2_fst)
        have hrt_eq : rt₁ = rt₂ := by
          have hget_rt : c₁.2[evalProto l (bOf i₁) z]? = c₂.2[evalProto l (bOf i₂) z]? := by
            congr 1
            · exact congrArg Prod.snd hpair'
            · simp [hbfst]
          rw [hrt1_get, hrt2_get] at hget_rt
          exact Option.some.inj hget_rt
        rw [hrt_eq, hval2_get] at hval1_get
        have hs1 := (hb_spec i₁).2.2.2 z
        have hs2 := (hb_spec i₂).2.2.2 z
        rw [List.getElem?_eq_getElem he₁] at hs1
        rw [List.getElem?_eq_getElem he₂] at hs2
        have hs1' : (valsOf i₁)[evalProto l (bOf i₁) z]'he₁ = f (joinHalves (yRep i₁) z) := hs1
        have hs2' : (valsOf i₂)[evalProto l (bOf i₂) z]'he₂ = f (joinHalves (yRep i₂) z) := hs2
        rw [← hs1', ← hs2']
        exact Option.some.inj hval1_get.symm
      have hrow_eq : row (yRep i₁) = row (yRep i₂) := by
        apply List.ext_getElem
        · simp [row]
        · intro idx hidx _
          simp only [row] at hidx
          simp only [row, List.getElem_map, List.getElem_range]
          exact hy_part (natToVec (2 ^ l) idx)
      have ha_eq : evalProto l aCallee (yRep i₁) = evalProto l aCallee (yRep i₂) := by
        by_contra hne_mid
        have hv1 := ha.2.2.2 (yRep i₁)
        have hv2 := ha.2.2.2 (yRep i₂)
        have hlt1 : evalProto l aCallee (yRep i₁) < aRes.2.length := by
          rw [ha.2.1]; exact evalProto_lt ha_valid (yRep i₁)
        have hlt2 : evalProto l aCallee (yRep i₂) < aRes.2.length := by
          rw [ha.2.1]; exact evalProto_lt ha_valid (yRep i₂)
        rw [List.getElem?_eq_getElem hlt1] at hv1
        rw [List.getElem?_eq_getElem hlt2] at hv2
        have hv1' : aRes.2[evalProto l aCallee (yRep i₁)]'hlt1 = row (yRep i₁) := hv1
        have hv2' : aRes.2[evalProto l aCallee (yRep i₂)]'hlt2 = row (yRep i₂) := hv2
        have hinj_a := List.nodup_iff_injective_getElem.mp ha.2.2.1
        have heq_m := congrArg Fin.val (hinj_a (a₁ := ⟨_, hlt1⟩) (a₂ := ⟨_, hlt2⟩)
          (hv1'.trans (hrow_eq.trans hv2'.symm)))
        exact hne_mid heq_m
      have hi12 : i₁ = i₂ := by rw [← hyRep_eval i₁ hi1_m, ← hyRep_eval i₂ hi2_m, ha_eq]
      exact Fin.ext hi12
    have hvalid_node : IsProtoCFLOBDD (l + 1)
        (.node m built.2.length aCallee (List.range m) built.1) := by
      refine ⟨ha_valid, hbuilt.2.2.1, hpos_built, rfl, rfl,
        by rw [hbuilt.1, List.length_range], ?_, hconns_nodup⟩
      have hsc := hbuilt.2.2.2.2.1
      simp only [List.length_nil] at hsc
      exact hsc
    refine ⟨hvalid_node, rfl, hbuilt.2.1, fun x => ?_⟩
    set mid := evalProto l aCallee (leftHalf x)
    have hmid_lt : mid < m := evalProto_lt ha_valid (leftHalf x)
    set bExit := evalProto l (bOf mid) (rightHalf x)
    have hbExit_lt : bExit < (valsOf mid).length := by
      rw [(hb_spec mid).2.1]; exact evalProto_lt (hb_spec mid).1 (rightHalf x)
    obtain ⟨cm, rtm, hcm_get, hcm_fst, _, hrtm_get, hvalm_get⟩ :=
      hbuilt.2.2.2.2.2 mid (by rw [List.length_range]; exact hmid_lt)
        bExit (by rw [List.getElem_range]; exact hbExit_lt)
    simp only [List.getElem_range] at hcm_fst hvalm_get
    have hval_b := (hb_spec mid).2.2.2 (rightHalf x)
    rw [List.getElem?_eq_getElem hbExit_lt] at hval_b
    have hval_b' : (valsOf mid)[bExit]'hbExit_lt = f (joinHalves (yRep mid) (rightHalf x)) := hval_b
    have heval_eq : evalProto (l + 1) (.node m built.2.length aCallee (List.range m) built.1) x = rtm := by
      conv_lhs => unfold evalProto
      dsimp only
      rw [hcm_get]
      dsimp only
      rw [hcm_fst]
      change cm.2[bExit]?.getD 0 = rtm
      rw [hrtm_get]
      rfl
    rw [heval_eq, hvalm_get, Option.getD_some, hval_b']
    have ha_same : evalProto l aCallee (yRep mid) = evalProto l aCallee (leftHalf x) :=
      hyRep_eval mid hmid_lt
    have hf_match := ha_inj_f (yRep mid) (leftHalf x) ha_same (rightHalf x)
    rw [hf_match, joinHalves_left_right]

/-- Constructive fold producing the canonical `MockProto` for a partition/function `f`. -/
def foldProto (l : Nat) {β : Type} [DecidableEq β] (f : (Fin (2 ^ l) → Bool) → β) : MockProto :=
  (foldProtoAndValues l f).1

/-- `foldProto l f` satisfies `IsProtoCFLOBDD l` and preserves the equivalence partition of `f`. -/
theorem foldProto_spec (l : Nat) {β : Type} [DecidableEq β] (f : (Fin (2 ^ l) → Bool) → β) :
    IsProtoCFLOBDD l (foldProto l f) ∧
    (∀ x₁ x₂ : Fin (2 ^ l) → Bool,
      evalProto l (foldProto l f) x₁ = evalProto l (foldProto l f) x₂ ↔ f x₁ = f x₂) := by
  have hs := foldProtoAndValues_spec l f
  refine ⟨hs.1, fun x₁ x₂ => ?_⟩
  have hinj := List.nodup_iff_injective_getElem.mp hs.2.2.1
  have hlt1 : evalProto l (foldProtoAndValues l f).1 x₁ < (foldProtoAndValues l f).2.length := by
    rw [hs.2.1]; exact evalProto_lt hs.1 x₁
  have hlt2 : evalProto l (foldProtoAndValues l f).1 x₂ < (foldProtoAndValues l f).2.length := by
    rw [hs.2.1]; exact evalProto_lt hs.1 x₂
  have h1 := hs.2.2.2 x₁
  have h2 := hs.2.2.2 x₂
  rw [List.getElem?_eq_getElem hlt1] at h1
  rw [List.getElem?_eq_getElem hlt2] at h2
  have hv1 : (foldProtoAndValues l f).2[evalProto l (foldProtoAndValues l f).1 x₁]'hlt1 = f x₁ := by
    exact h1
  have hv2 : (foldProtoAndValues l f).2[evalProto l (foldProtoAndValues l f).1 x₂]'hlt2 = f x₂ := by
    exact h2
  constructor
  · intro heq
    change evalProto l (foldProtoAndValues l f).1 x₁ =
      evalProto l (foldProtoAndValues l f).1 x₂ at heq
    have h1' : (foldProtoAndValues l f).2[evalProto l (foldProtoAndValues l f).1 x₁]? = some (f x₁) := by
      rw [List.getElem?_eq_getElem hlt1]; exact congrArg some hv1
    have h2' : (foldProtoAndValues l f).2[evalProto l (foldProtoAndValues l f).1 x₂]? = some (f x₂) := by
      rw [List.getElem?_eq_getElem hlt2]; exact congrArg some hv2
    rw [heq, h2'] at h1'
    exact Option.some.inj h1'.symm
  · intro heq
    have hget : (foldProtoAndValues l f).2[evalProto l (foldProtoAndValues l f).1 x₁]'hlt1 =
        (foldProtoAndValues l f).2[evalProto l (foldProtoAndValues l f).1 x₂]'hlt2 :=
      hv1.trans (heq.trans hv2.symm)
    exact congrArg Fin.val (@hinj ⟨_, hlt1⟩ ⟨_, hlt2⟩ hget)

/-- Constructive fold producing the unique canonical `CFLOBDD k α` for any finite-domain
function `f : (Fin (2 ^ k) → Bool) → α`. -/
def foldCFLOBDD {k : Nat} {α : Type} [DecidableEq α] (f : (Fin (2 ^ k) → Bool) → α) :
    CFLOBDD k α :=
  let res := foldProtoAndValues k f
  ⟨res.1, res.2⟩

/-- `foldCFLOBDD f` is a valid `IsCFLOBDD` and evaluates pointwise to `f`. -/
theorem foldCFLOBDD_spec {k : Nat} {α : Type} [DecidableEq α] [Inhabited α]
    (f : (Fin (2 ^ k) → Bool) → α) :
    IsCFLOBDD (foldCFLOBDD f) ∧ ∀ x : Fin (2 ^ k) → Bool, evalCFLOBDD (foldCFLOBDD f) x = f x := by
  have hs := foldProtoAndValues_spec k f
  refine ⟨⟨hs.1, hs.2.1, hs.2.2.1⟩, fun x => ?_⟩
  unfold evalCFLOBDD foldCFLOBDD
  dsimp only
  have hlt : evalProto k (foldProtoAndValues k f).1 x < (foldProtoAndValues k f).2.length := by
    rw [hs.2.1]; exact evalProto_lt hs.1 x
  have hx := hs.2.2.2 x
  rw [List.getElem?_eq_getElem hlt] at hx ⊢
  exact hx

/-- Checks whether a 4-element list represents a canonical first-seen partition numbering of
4 elements (`Bell(4) = 15`). -/
def isCanon4List (L : List Nat) : Bool :=
  decide (L.length = 4) &&
  (List.range 4).all (fun i =>
    let v := L[i]?.getD 99
    decide (v < 4) &&
    (List.range v).all (fun e => (List.range i).any (fun j => L[j]?.getD 99 == e)))

/-- Enumerates all 15 canonical first-seen partition tuples of size 4. -/
def allCanon4Lists : List (List Nat) :=
  ((List.range 2).flatMap fun a₁ =>
    (List.range 3).flatMap fun a₂ =>
      (List.range 4).map fun a₃ => [0, a₁, a₂, a₃]).filter isCanon4List

/-- `allCanon4Lists` has exact cardinality `Bell(4) = 15`. -/
theorem allCanon4Lists_length : allCanon4Lists.length = 15 := by decide

/-- Helper lemma: if `L.length = 4`, entries are `< 4`, and strictly smaller values appear
earlier, then `L ∈ allCanon4Lists`. -/
theorem mem_allCanon4Lists_of_firstSeen :
    ∀ (L : List Nat),
      L.length = 4 →
      (∀ i < 4, L[i]?.getD 99 < 4) →
      (∀ i < 4, ∀ e < L[i]?.getD 99, ∃ j < i, L[j]?.getD 99 = e) →
      L ∈ allCanon4Lists := by
  intro L hlen hlt hseen
  rcases L with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨_, _⟩⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  case cons.cons.cons.cons.nil =>
    have ha₀ : a₀ = 0 := by
      have h0 := hlt 0 (by decide)
      by_contra hne
      obtain ⟨j, hj, _⟩ := hseen 0 (by decide) 0 (by simp at h0 ⊢; omega)
      omega
    have ha₁ : a₁ < 2 := by
      by_contra hge
      have h1 := hlt 1 (by decide)
      obtain ⟨j, hj, hj_eq⟩ := hseen 1 (by decide) 1 (by simp at h1 ⊢; omega)
      have hj0 : j = 0 := by omega
      subst hj0
      simp [ha₀] at hj_eq
    have ha₂ : a₂ < 3 := by
      by_contra hge
      have h2 := hlt 2 (by decide)
      obtain ⟨j, hj, hj_eq⟩ := hseen 2 (by decide) 2 (by simp at h2 ⊢; omega)
      have hcases : j = 0 ∨ j = 1 := by omega
      rcases hcases with rfl | rfl <;> simp at hj_eq <;> omega
    have ha₃ : a₃ < 4 := hlt 3 (by decide)
    subst ha₀
    rw [allCanon4Lists, List.mem_filter]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, rfl⟩
    · unfold isCanon4List
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        List.any_eq_true, beq_iff_eq]
      exact ⟨rfl, fun i hi => ⟨hlt i hi, fun e he => hseen i hi e he⟩⟩
  · simp at hlen

/-- Canonical level-1 `MockProto` corresponding to each element of `allCanon4Lists`. -/
def proto1FromCanon (c : List Nat) : MockProto :=
  foldProto 1 (fun x => c[vecToNat x]?.getD 0)

/-- The finite list of all 15 canonical level-1 proto-CFLOBDDs. -/
def allLevel1Protos : List MockProto :=
  allCanon4Lists.map proto1FromCanon

/-- All 15 constructed level-1 proto-CFLOBDDs are valid and pairwise distinct. -/
theorem allLevel1Protos_valid_nodup :
    allLevel1Protos.length = 15 ∧
    allLevel1Protos.Nodup ∧
    allLevel1Protos.all (isProtoCFLOBDDBool 1) = true := by decide

/-- Helper: every valid level-1 `MockProto` maps to an element of `allCanon4Lists`. -/
theorem level1_canonList_mem {g : MockProto} (hg : IsProtoCFLOBDD 1 g) :
    (List.range 4).map (fun t => evalProto 1 g (natToVec 2 t)) ∈ allCanon4Lists := by
  let c : List Nat := (List.range 4).map (fun t => evalProto 1 g (natToVec 2 t))
  refine mem_allCanon4Lists_of_firstSeen c (by simp [c]) ?_ ?_
  · intro i hi
    have hi_val : c[i]?.getD 99 = evalProto 1 g (natToVec 2 i) := by
      simp only [c, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    rw [hi_val]
    have hinj : Function.Injective (fun e : Fin g.numExits =>
        ⟨vecToNat (Classical.choose (evalProto_surjective hg e.val e.isLt)),
          vecToNat_lt _⟩ : Fin g.numExits → Fin 4) := by
      intro e₁ e₂ heq
      have hch₁ := Classical.choose_spec (evalProto_surjective hg e₁.val e₁.isLt)
      have hch₂ := Classical.choose_spec (evalProto_surjective hg e₂.val e₂.isLt)
      ext
      rw [← hch₁, ← hch₂, vecToNat_inj (congrArg Fin.val heq)]
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard
    exact Nat.lt_of_lt_of_le (evalProto_lt hg _) hcard
  · intro i hi e he
    have hi_val : c[i]?.getD 99 = evalProto 1 g (natToVec 2 i) := by
      simp only [c, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    rw [hi_val] at he
    have hi4 : i < 2 ^ 2 := by omega
    obtain ⟨x₁, hx₁_lt, hx₁_eval⟩ := IsProtoCFLOBDD.firstSeenBefore hg (natToVec 2 i) e he
    rw [vecToNat_natToVec 2 i hi4] at hx₁_lt
    refine ⟨vecToNat x₁, hx₁_lt, ?_⟩
    have hj_lt : vecToNat x₁ < 4 := by omega
    simp only [c, List.getElem?_map, List.getElem?_range hj_lt,
      Option.map_some, Option.getD_some, natToVec_vecToNat]
    exact hx₁_eval

/-- Exhaustiveness: every valid level-1 `MockProto` appears in `allLevel1Protos`. -/
theorem mem_allLevel1Protos {g : MockProto} (hg : IsProtoCFLOBDD 1 g) :
    g ∈ allLevel1Protos := by
  let c : List Nat := (List.range 4).map (fun t => evalProto 1 g (natToVec 2 t))
  have hc_mem : c ∈ allCanon4Lists := level1_canonList_mem hg
  have hfold_eq : proto1FromCanon c = g := by
    have hf := foldProto_spec 1 (fun x => c[vecToNat x]?.getD 0)
    refine (proto_canonicity hf.1 hg ?_).2
    intro x₁ x₂
    rw [hf.2]
    have hx₁ : c[vecToNat x₁]?.getD 0 = evalProto 1 g x₁ := by
      have hlt1 : vecToNat x₁ < 4 := vecToNat_lt x₁
      simp only [c, List.getElem?_map, List.getElem?_range hlt1,
        Option.map_some, Option.getD_some, natToVec_vecToNat]
    have hx₂ : c[vecToNat x₂]?.getD 0 = evalProto 1 g x₂ := by
      have hlt2 : vecToNat x₂ < 4 := vecToNat_lt x₂
      simp only [c, List.getElem?_map, List.getElem?_range hlt2,
        Option.map_some, Option.getD_some, natToVec_vecToNat]
    rw [hx₁, hx₂]
  rw [← hfold_eq]
  exact List.mem_map.mpr ⟨c, hc_mem, rfl⟩

/-- Exact `Bell(4) = 15` bijection (`Equiv`) between canonical partitions of 4 inputs and
valid level-1 proto-CFLOBDDs. -/
noncomputable def level1ProtoEquivCanon4 :
    { g : MockProto // IsProtoCFLOBDD 1 g } ≃ { c : List Nat // c ∈ allCanon4Lists } where
  toFun := fun ⟨g, hg⟩ =>
    ⟨(List.range 4).map (fun t => evalProto 1 g (natToVec 2 t)), level1_canonList_mem hg⟩
  invFun := fun ⟨c, hc⟩ =>
    ⟨proto1FromCanon c, by
      have ha := allLevel1Protos_valid_nodup.2.2
      rw [List.all_eq_true] at ha
      exact (isProtoCFLOBDDBool_iff 1 (proto1FromCanon c)).mp
        (ha (proto1FromCanon c) (List.mem_map.mpr ⟨c, hc, rfl⟩))⟩
  left_inv := fun ⟨g, hg⟩ => by
    ext
    dsimp only
    set c := (List.range 4).map (fun t => evalProto 1 g (natToVec 2 t))
    have hf := foldProto_spec 1 (fun x => c[vecToNat x]?.getD 0)
    refine (proto_canonicity hf.1 hg ?_).2
    intro x₁ x₂
    rw [hf.2]
    have hx₁ : c[vecToNat x₁]?.getD 0 = evalProto 1 g x₁ := by
      have hlt1 : vecToNat x₁ < 4 := vecToNat_lt x₁
      simp only [c, List.getElem?_map, List.getElem?_range hlt1,
        Option.map_some, Option.getD_some, natToVec_vecToNat]
    have hx₂ : c[vecToNat x₂]?.getD 0 = evalProto 1 g x₂ := by
      have hlt2 : vecToNat x₂ < 4 := vecToNat_lt x₂
      simp only [c, List.getElem?_map, List.getElem?_range hlt2,
        Option.map_some, Option.getD_some, natToVec_vecToNat]
    rw [hx₁, hx₂]
  right_inv := fun ⟨c, hc⟩ => by
    ext i
    dsimp only
    have hc_len : c.length = 4 := by
      have h4 : c ∈ allCanon4Lists := hc
      rw [allCanon4Lists, List.mem_filter] at h4
      have hlen := h4.2
      simp only [isCanon4List, Bool.and_eq_true, decide_eq_true_eq] at hlen
      exact hlen.1
    have hf := foldProto_spec 1 (fun x => c[vecToNat x]?.getD 0)
    have hfirst_c : ∀ x₂ : Fin (2 ^ 1) → Bool, ∀ e₁ < c[vecToNat x₂]?.getD 0,
        ∃ x₁ : Fin (2 ^ 1) → Bool, vecToNat x₁ < vecToNat x₂ ∧ c[vecToNat x₁]?.getD 0 = e₁ := by
      intro x₂ e₁ he₁
      have hx₂ : vecToNat x₂ < 4 := vecToNat_lt x₂
      have h4 : c ∈ allCanon4Lists := hc
      rw [allCanon4Lists, List.mem_filter] at h4
      have hcan := h4.2
      simp only [isCanon4List, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range, List.any_eq_true, beq_iff_eq] at hcan
      have he' : e₁ < c[vecToNat x₂]?.getD 99 := by
        rw [List.getElem?_eq_getElem (by omega : vecToNat x₂ < c.length), Option.getD_some] at he₁ ⊢
        exact he₁
      obtain ⟨j, hj_lt, hj_eq⟩ := (hcan.2 (vecToNat x₂) hx₂).2 e₁ he'
      have hj_4 : j < 2 ^ 2 := by omega
      refine ⟨natToVec 2 j, ?_, ?_⟩
      · rw [vecToNat_natToVec 2 j hj_4]; exact hj_lt
      · rw [vecToNat_natToVec 2 j hj_4,
          List.getElem?_eq_getElem (by omega : j < c.length), Option.getD_some]
        rw [List.getElem?_eq_getElem (by omega : j < c.length), Option.getD_some] at hj_eq
        exact hj_eq
    have hstrong : ∀ (t : Nat) (x : Fin (2 ^ 1) → Bool), vecToNat x ≤ t →
        evalProto 1 (proto1FromCanon c) x = c[vecToNat x]?.getD 0 := by
      intro t
      induction t with
      | zero =>
        intro x hx
        by_contra hne
        have hlt_or : evalProto 1 (proto1FromCanon c) x < c[vecToNat x]?.getD 0 ∨
            c[vecToNat x]?.getD 0 < evalProto 1 (proto1FromCanon c) x := Nat.lt_or_gt.mp hne
        rcases hlt_or with hlt | hgt
        · obtain ⟨x₁, hx₁_lt, _⟩ := hfirst_c x _ hlt
          omega
        · obtain ⟨x₁, hx₁_lt, _⟩ := IsProtoCFLOBDD.firstSeenBefore hf.1 x _ hgt
          omega
      | succ t ih =>
        intro x hx
        by_contra hne
        have hlt_or : evalProto 1 (proto1FromCanon c) x < c[vecToNat x]?.getD 0 ∨
            c[vecToNat x]?.getD 0 < evalProto 1 (proto1FromCanon c) x := Nat.lt_or_gt.mp hne
        rcases hlt_or with hlt | hgt
        · obtain ⟨x₁, hx₁_lt, hx₁_eq⟩ := hfirst_c x _ hlt
          have ih1 := ih x₁ (by omega)
          have hpart := (hf.2 x x₁).mp (Eq.symm (ih1.trans hx₁_eq))
          rw [← hx₁_eq, ← hpart] at hlt
          exact Nat.lt_irrefl _ hlt
        · obtain ⟨x₁, hx₁_lt, hx₁_eq⟩ := IsProtoCFLOBDD.firstSeenBefore hf.1 x _ hgt
          have ih1 := ih x₁ (by omega)
          have hpart := (hf.2 x x₁).mpr (hx₁_eq.symm.trans ih1)
          change evalProto 1 (proto1FromCanon c) x = evalProto 1 (proto1FromCanon c) x₁ at hpart
          change evalProto 1 (proto1FromCanon c) x₁ = c[vecToNat x]?.getD 0 at hx₁_eq
          rw [hpart, hx₁_eq] at hgt
          exact Nat.lt_irrefl _ hgt
    have hsame : evalProto 1 (proto1FromCanon c) =
        fun x => c[vecToNat x]?.getD 0 := funext (fun x => hstrong (vecToNat x) x (Nat.le_refl _))
    by_cases hi : i < 4
    · have hi4 : i < 2 ^ 2 := by omega
      simp only [List.getElem?_map, List.getElem?_range hi,
        Option.map_some, hsame, vecToNat_natToVec 2 i hi4,
        List.getElem?_eq_getElem (by omega : i < c.length), Option.getD_some]
    · simp only [List.getElem?_map,
        List.getElem?_eq_none (by simp; omega : (List.range 4).length ≤ i), Option.map_none,
        List.getElem?_eq_none (by omega : c.length ≤ i)]

/-- Negative control violating Invariant (1) (`aReturn ≠ List.range numMiddle`). -/
def nc_inv1_aReturn : MockProto :=
  .node 1 1 .dc [1] [(.dc, [0])]

/-- `nc_inv1_aReturn` is rejected by `IsProtoCFLOBDD`. -/
theorem nc_inv1_rejected : ¬ IsProtoCFLOBDD 1 nc_inv1_aReturn := by
  intro h; have hb := (isProtoCFLOBDDBool_iff 1 nc_inv1_aReturn).mpr h; revert hb; decide

/-- Negative control violating Invariant (2a) (duplicate entry in `bRet`). -/
def nc_inv2a_dupBRet : MockProto :=
  .node 1 1 .dc [0] [(.fork, [0, 0])]

/-- `nc_inv2a_dupBRet` is rejected by `IsProtoCFLOBDD`. -/
theorem nc_inv2a_rejected : ¬ IsProtoCFLOBDD 1 nc_inv2a_dupBRet := by
  intro h; have hb := (isProtoCFLOBDDBool_iff 1 nc_inv2a_dupBRet).mpr h; revert hb; decide

/-- Negative control violating Invariant (2b) / (4) (out-of-order / non-compact return tuple). -/
def nc_inv2b_nonCompact : MockProto :=
  .node 1 2 .dc [0] [(.fork, [1, 0])]

/-- `nc_inv2b_nonCompact` is rejected by `IsProtoCFLOBDD`. -/
theorem nc_inv2b_rejected : ¬ IsProtoCFLOBDD 1 nc_inv2b_nonCompact := by
  intro h; have hb := (isProtoCFLOBDDBool_iff 1 nc_inv2b_nonCompact).mpr h; revert hb; decide

/-- Negative control violating Invariant (3) (duplicate `(bCallee, bRet)` pair in `bConns`). -/
def nc_inv3_dupBConn : MockProto :=
  .node 2 1 .fork [0, 1] [(.dc, [0]), (.dc, [0])]

/-- `nc_inv3_dupBConn` is rejected by `IsProtoCFLOBDD`. -/
theorem nc_inv3_rejected : ¬ IsProtoCFLOBDD 1 nc_inv3_dupBConn := by
  intro h; have hb := (isProtoCFLOBDDBool_iff 1 nc_inv3_dupBConn).mpr h; revert hb; decide

/-- Negative control violating structural equality `numMiddle = aCallee.numExits`. -/
def nc_inv4_badNumMiddle : MockProto :=
  .node 1 2 .fork [0] [(.fork, [0, 1])]

/-- `nc_inv4_badNumMiddle` is rejected by `IsProtoCFLOBDD`. -/
theorem nc_inv4_rejected : ¬ IsProtoCFLOBDD 1 nc_inv4_badNumMiddle := by
  intro h; have hb := (isProtoCFLOBDDBool_iff 1 nc_inv4_badNumMiddle).mpr h; revert hb; decide

/-! ## Section 3: Quasi-Reduced OBDDs & Constructive `fillSkips` -/

/-- Level-by-level step invariant: every branch node of rank `r` points to children of exact
rank `r + 1`. -/
def StepByOne {n : Nat} (π : Equiv.Perm (Fin n)) (nodes : List (BDDNode n)) : Prop :=
  ∀ (u : Nat) (hu : u < nodes.length) (v : Fin n) (lo hi : Nat),
    nodes[u] = BDDNode.branch v lo hi →
      idxRank π nodes lo = (π.symm v).val + 1 ∧
      idxRank π nodes hi = (π.symm v).val + 1

/-- Quasi-reduced OBDD invariant: well-ordered, all-reachable, duplicate-free, root at rank `0`,
and every branch step advances rank by exact `+ 1` (`StepByOne`). -/
structure IsQuasiReduced {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) : Prop where
  -- Standard OBDD strict rank increase and index bounds.
  wellOrdered : WellOrdered π G
  -- Every node in `G.nodes` is reachable from `G.root`.
  allReachable : AllReachable G
  -- No two distinct indices store the same `BDDNode`.
  noDuplicate : NoDuplicate G.nodes
  -- The root node lies at rank `0`.
  rootRankZero : idxRank π G.nodes G.root = 0
  -- Every branch transitions directly from rank `r` to rank `r + 1`.
  stepByOne : StepByOne π G.nodes

/-- In a quasi-reduced OBDD, a single `Step` increments `idxRank` by exactly `1`. -/
theorem quasi_step_rank {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hs : StepByOne π nodes) {u w : Nat} (hstep : Step nodes u w) :
    idxRank π nodes w = idxRank π nodes u + 1 := by
  cases hstep with
  | lo hget =>
    rename_i v hi
    have hu_lt : u < nodes.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
      cases hget
    have heq : nodes[u] = BDDNode.branch v w hi := by
      rw [List.getElem?_eq_getElem hu_lt] at hget; exact Option.some.inj hget
    have hsb := (hs u hu_lt v w hi heq).1
    have hrank_u : idxRank π nodes u = (π.symm v).val := by
      simp [idxRank, hget, nodeRank]
    rw [hsb, hrank_u]
  | hi hget =>
    rename_i v lo
    have hu_lt : u < nodes.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
      cases hget
    have heq : nodes[u] = BDDNode.branch v lo w := by
      rw [List.getElem?_eq_getElem hu_lt] at hget; exact Option.some.inj hget
    have hsb := (hs u hu_lt v lo w heq).2
    have hrank_u : idxRank π nodes u = (π.symm v).val := by
      simp [idxRank, hget, nodeRank]
    rw [hsb, hrank_u]

/-- Same-rank nodes in a quasi-reduced OBDD are equal whenever they compute the same semantic
Boolean function. -/
theorem quasi_evalNode_inj {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrderedNodes π G.nodes) (hnd : NoDuplicate G.nodes)
    (hs : StepByOne π G.nodes) :
    ∀ (d : Nat) (u w : Nat),
      u < G.nodes.length → w < G.nodes.length →
      n - idxRank π G.nodes u ≤ d →
      idxRank π G.nodes u = idxRank π G.nodes w →
      evalNode G.nodes u = evalNode G.nodes w →
      u = w
  | 0, u, w, hu, hw, hd, hrank, heval => by
    have hrank_n : idxRank π G.nodes u = n := by
      cases hu_nd : G.nodes[u] with
      | sink b => simp [idxRank, List.getElem?_eq_getElem hu, hu_nd, nodeRank]
      | branch v lo hi =>
        have hlt : (π.symm v).val < n := (π.symm v).isLt
        have hru : idxRank π G.nodes u = (π.symm v).val := by
          simp [idxRank, List.getElem?_eq_getElem hu, hu_nd, nodeRank]
        omega
    have hrank_w : idxRank π G.nodes w = n := by rw [← hrank, hrank_n]
    cases hu_nd : G.nodes[u] with
    | branch v lo hi =>
      have hlt : (π.symm v).val < n := (π.symm v).isLt
      have hru : idxRank π G.nodes u = (π.symm v).val := by
        simp [idxRank, List.getElem?_eq_getElem hu, hu_nd, nodeRank]
      omega
    | sink bu =>
      cases hw_nd : G.nodes[w] with
      | branch v lo hi =>
        have hlt : (π.symm v).val < n := (π.symm v).isLt
        have hrw : idxRank π G.nodes w = (π.symm v).val := by
          simp [idxRank, List.getElem?_eq_getElem hw, hw_nd, nodeRank]
        omega
      | sink bw =>
        have hbu : evalNode G.nodes u (fun _ => false) = bu :=
          evalNode_sink G.nodes u bu (by simp [List.getElem?_eq_getElem hu, hu_nd]) _
        have hbw : evalNode G.nodes w (fun _ => false) = bw :=
          evalNode_sink G.nodes w bw (by simp [List.getElem?_eq_getElem hw, hw_nd]) _
        have hbb : bu = bw := by rw [← hbu, ← hbw, heval]
        subst hbb
        exact hnd u w hu hw (by rw [hu_nd, hw_nd])
  | d + 1, u, w, hu, hw, hd, hrank, heval => by
    cases hu_nd : G.nodes[u] with
    | sink bu =>
      have hru : idxRank π G.nodes u = n := by
        simp [idxRank, List.getElem?_eq_getElem hu, hu_nd, nodeRank]
      have hzero : n - idxRank π G.nodes u ≤ 0 := by omega
      exact quasi_evalNode_inj hwo hnd hs 0 u w hu hw hzero hrank heval
    | branch vu lou hiu =>
      have hru : idxRank π G.nodes u = (π.symm vu).val := by
        simp [idxRank, List.getElem?_eq_getElem hu, hu_nd, nodeRank]
      cases hw_nd : G.nodes[w] with
      | sink bw =>
        have hrw : idxRank π G.nodes w = n := by
          simp [idxRank, List.getElem?_eq_getElem hw, hw_nd, nodeRank]
        have hlt : (π.symm vu).val < n := (π.symm vu).isLt
        omega
      | branch vw low hiw =>
        have hrw : idxRank π G.nodes w = (π.symm vw).val := by
          simp [idxRank, List.getElem?_eq_getElem hw, hw_nd, nodeRank]
        have hv_eq : vu = vw := by
          apply π.symm.injective
          ext
          omega
        subst hv_eq
        have hwo_u := hwo u hu vu lou hiu hu_nd
        have hwo_w := hwo w hw vu low hiw hw_nd
        have hs_u := hs u hu vu lou hiu hu_nd
        have hs_w := hs w hw vu low hiw hw_nd
        have hlo_eval : evalNode G.nodes lou = evalNode G.nodes low := by
          funext x
          let x₀ : Fin n → Bool := fun j => if j = vu then false else x j
          have h1 : evalNode G.nodes u x₀ = evalNode G.nodes lou x₀ := by
            rw [evalNode_branch hwo (by rw [List.getElem?_eq_getElem hu, hu_nd])]
            simp [x₀]
          have h2 : evalNode G.nodes w x₀ = evalNode G.nodes low x₀ := by
            rw [evalNode_branch hwo (by rw [List.getElem?_eq_getElem hw, hw_nd])]
            simp [x₀]
          have hagree : ∀ (j : Fin n),
              (π.symm vu).val + 1 ≤ (π.symm j).val → x₀ j = x j := by
            intro j hj
            have hne : j ≠ vu := by
              intro h; subst h; omega
            simp [x₀, hne]
          have hg1 : evalNode G.nodes lou x₀ = evalNode G.nodes lou x :=
            evalNode_eq_of_agree_ge_rank hwo n lou hwo_u.1 x₀ x (Nat.sub_le _ _)
              (fun j hj => hagree j (hs_u.1 ▸ hj))
          have hg2 : evalNode G.nodes low x₀ = evalNode G.nodes low x :=
            evalNode_eq_of_agree_ge_rank hwo n low hwo_w.1 x₀ x (Nat.sub_le _ _)
              (fun j hj => hagree j (hs_w.1 ▸ hj))
          rw [← hg1, ← hg2, ← h1, ← h2, heval]
        have hhi_eval : evalNode G.nodes hiu = evalNode G.nodes hiw := by
          funext x
          let x₁ : Fin n → Bool := fun j => if j = vu then true else x j
          have h1 : evalNode G.nodes u x₁ = evalNode G.nodes hiu x₁ := by
            rw [evalNode_branch hwo (by rw [List.getElem?_eq_getElem hu, hu_nd])]
            simp [x₁]
          have h2 : evalNode G.nodes w x₁ = evalNode G.nodes hiw x₁ := by
            rw [evalNode_branch hwo (by rw [List.getElem?_eq_getElem hw, hw_nd])]
            simp [x₁]
          have hagree : ∀ (j : Fin n),
              (π.symm vu).val + 1 ≤ (π.symm j).val → x₁ j = x j := by
            intro j hj
            have hne : j ≠ vu := by
              intro h; subst h; omega
            simp [x₁, hne]
          have hg1 : evalNode G.nodes hiu x₁ = evalNode G.nodes hiu x :=
            evalNode_eq_of_agree_ge_rank hwo n hiu hwo_u.2.1 x₁ x (Nat.sub_le _ _)
              (fun j hj => hagree j (hs_u.2 ▸ hj))
          have hg2 : evalNode G.nodes hiw x₁ = evalNode G.nodes hiw x :=
            evalNode_eq_of_agree_ge_rank hwo n hiw hwo_w.2.1 x₁ x (Nat.sub_le _ _)
              (fun j hj => hagree j (hs_w.2 ▸ hj))
          rw [← hg1, ← hg2, ← h1, ← h2, heval]
        have hlo_eq : lou = low :=
          quasi_evalNode_inj hwo hnd hs d lou low hwo_u.1 hwo_w.1
            (by rw [hs_u.1]; omega) (by rw [hs_u.1, hs_w.1]) hlo_eval
        have hhi_eq : hiu = hiw :=
          quasi_evalNode_inj hwo hnd hs d hiu hiw hwo_u.2.1 hwo_w.2.1
            (by rw [hs_u.2]; omega) (by rw [hs_u.2, hs_w.2]) hhi_eval
        subst hlo_eq
        subst hhi_eq
        exact hnd u w hu hw (by rw [hu_nd, hw_nd])

/-- Structural `walkQ G r α`: descends `r` levels from `G.root` along prefix bits `α`. -/
def walkQ {n : Nat} (G : OBDD n) : (r : Nat) → (Fin r → Bool) → Nat
  | 0, _ => G.root
  | r + 1, α =>
    let u := walkQ G r (fun i : Fin r => α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    match G.nodes[u]? with
    | some (.branch _ lo hi) =>
      if α ⟨r, Nat.lt_succ_self r⟩ then hi else lo
    | _ => u

/-- Multi-step walk from an arbitrary starting node `u` along `m : Fin steps → Bool`. -/
def walkStepsAux {n : Nat} (nodes : List (BDDNode n)) (steps : Nat)
    (m : Fin steps → Bool) (pos : Nat) (u : Nat) : Nat :=
  if hpos : pos < steps then
    match nodes[u]? with
    | some (.branch _ lo hi) =>
      walkStepsAux nodes steps m (pos + 1) (if m ⟨pos, hpos⟩ then hi else lo)
    | _ => u
  else u
termination_by steps - pos

/-- Multi-step walk starting from node `u` along `steps` Boolean choices `m`. -/
def walkSteps {n : Nat} (nodes : List (BDDNode n)) (u : Nat) (steps : Nat)
    (m : Fin steps → Bool) : Nat :=
  walkStepsAux nodes steps m 0 u

/-- `walkQ` specification on a quasi-reduced OBDD for all `r ≤ n`: index bounds, exact rank `r`,
reachability from `G.root`, and exact cofactor node semantics. -/
theorem walkQ_spec {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n} (hG : IsQuasiReduced π G) :
    ∀ (r : Nat) (_ : r ≤ n) (α : Fin r → Bool),
      let w := walkQ G r α
      w < G.nodes.length ∧
      idxRank π G.nodes w = r ∧
      Reachable G.nodes G.root w ∧
      evalNode G.nodes w = cofactor π (evalOBDD G) r α
  | 0, _, α => by
    refine ⟨hG.wellOrdered.root_lt, hG.rootRankZero, Relation.ReflTransGen.refl, ?_⟩
    funext x
    unfold evalOBDD cofactor patchPrefix walkQ
    rfl
  | r + 1, hr, α => by
    have hr' : r ≤ n := by omega
    let α' : Fin r → Bool := fun i => α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    obtain ⟨hu_lt, hu_rank, hu_reach, hu_eval⟩ := walkQ_spec hG r hr' α'
    set u := walkQ G r α'
    cases hu_nd : G.nodes[u] with
    | sink b =>
      have hru_n : idxRank π G.nodes u = n := by
        simp [idxRank, List.getElem?_eq_getElem hu_lt, hu_nd, nodeRank]
      omega
    | branch v lo hi =>
      have hru_v : idxRank π G.nodes u = (π.symm v).val := by
        simp [idxRank, List.getElem?_eq_getElem hu_lt, hu_nd, nodeRank]
      have hwo_u := hG.wellOrdered.nodes_wo u hu_lt v lo hi hu_nd
      have hs_u := hG.stepByOne u hu_lt v lo hi hu_nd
      have hu_get : G.nodes[u]? = some (.branch v lo hi) := by
        rw [List.getElem?_eq_getElem hu_lt, hu_nd]
      have hw_unfold : walkQ G (r + 1) α = if α ⟨r, Nat.lt_succ_self r⟩ then hi else lo := by
        change (match G.nodes[u]? with
          | some (.branch _ lo' hi') => if α ⟨r, Nat.lt_succ_self r⟩ then hi' else lo'
          | _ => u) = _
        rw [hu_get]
      rw [hw_unfold]
      cases hb : α ⟨r, Nat.lt_succ_self r⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨hwo_u.1, by rw [hs_u.1]; omega,
          Relation.ReflTransGen.tail hu_reach (Step.lo hu_get), ?_⟩
        funext x
        have heq_px : evalNode G.nodes u (patchPrefix π (r + 1) α x) =
            evalOBDD G (patchPrefix π (r + 1) α x) := by
          rw [hu_eval]
          unfold cofactor
          congr 1
          funext j
          unfold patchPrefix
          by_cases hjr : (π.symm j).val < r
          · simp [hjr, α', Nat.lt_succ_of_lt hjr]
          · simp [hjr]
        have hbr := evalNode_branch hG.wellOrdered.nodes_wo hu_get (patchPrefix π (r + 1) α x)
        have hv_bit : patchPrefix π (r + 1) α x v = false := by
          unfold patchPrefix
          have hveq : (π.symm v).val = r := by omega
          simp [hveq, hb]
        rw [hv_bit] at hbr
        simp only [Bool.false_eq_true, ↓reduceIte] at hbr
        have hagree : ∀ (j : Fin n),
            idxRank π G.nodes lo ≤ (π.symm j).val →
            patchPrefix π (r + 1) α x j = x j := by
          intro j hj
          rw [hs_u.1] at hj
          have hru_v' : idxRank π G.nodes u = (π.symm v).val := hru_v
          have hj_not : ¬ (π.symm j).val < r + 1 := by omega
          simp [patchPrefix, hj_not]
        have hag := evalNode_eq_of_agree_ge_rank hG.wellOrdered.nodes_wo n lo hwo_u.1
          (patchPrefix π (r + 1) α x) x (Nat.sub_le _ _) hagree
        rw [← hag, ← hbr, heq_px]
        rfl
      · simp only [↓reduceIte]
        refine ⟨hwo_u.2.1, by rw [hs_u.2]; omega,
          Relation.ReflTransGen.tail hu_reach (Step.hi hu_get), ?_⟩
        funext x
        have heq_px : evalNode G.nodes u (patchPrefix π (r + 1) α x) =
            evalOBDD G (patchPrefix π (r + 1) α x) := by
          rw [hu_eval]
          unfold cofactor
          congr 1
          funext j
          unfold patchPrefix
          by_cases hjr : (π.symm j).val < r
          · simp [hjr, α', Nat.lt_succ_of_lt hjr]
          · simp [hjr]
        have hbr := evalNode_branch hG.wellOrdered.nodes_wo hu_get (patchPrefix π (r + 1) α x)
        have hv_bit : patchPrefix π (r + 1) α x v = true := by
          unfold patchPrefix
          have hveq : (π.symm v).val = r := by omega
          simp [hveq, hb]
        rw [hv_bit] at hbr
        simp only [↓reduceIte] at hbr
        have hagree : ∀ (j : Fin n),
            idxRank π G.nodes hi ≤ (π.symm j).val →
            patchPrefix π (r + 1) α x j = x j := by
          intro j hj
          rw [hs_u.2] at hj
          have hru_v' : idxRank π G.nodes u = (π.symm v).val := hru_v
          have hj_not : ¬ (π.symm j).val < r + 1 := by omega
          simp [patchPrefix, hj_not]
        have hag := evalNode_eq_of_agree_ge_rank hG.wellOrdered.nodes_wo n hi hwo_u.2.1
          (patchPrefix π (r + 1) α x) x (Nat.sub_le _ _) hagree
        rw [← hag, ← hbr, heq_px]
        rfl

/-- `walkSteps` starting at `walkQ G j α` over `s` steps equals `walkQ G (j + s)` on the
concatenated prefix. -/
theorem walkSteps_walkQ {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hG : IsQuasiReduced π G) {j : Nat} (α : Fin j → Bool) (s : Nat) (hjs : j + s ≤ n)
    (m : Fin s → Bool) :
    walkSteps G.nodes (walkQ G j α) s m =
      walkQ G (j + s) (fun i : Fin (j + s) =>
        if h : i.val < j then α ⟨i.val, h⟩ else m ⟨i.val - j, by have := i.isLt; omega⟩) := by
  have haux : ∀ (pos : Nat) (hpos : pos ≤ s),
      walkStepsAux G.nodes s m pos
        (walkQ G (j + pos) (fun i : Fin (j + pos) =>
          if h : i.val < j then α ⟨i.val, h⟩ else m ⟨i.val - j, by have := i.isLt; omega⟩)) =
        walkQ G (j + s) (fun i : Fin (j + s) =>
          if h : i.val < j then α ⟨i.val, h⟩ else m ⟨i.val - j, by have := i.isLt; omega⟩) := by
    have hrec : ∀ (rem pos : Nat) (_ : rem = s - pos) (hpos : pos ≤ s),
        walkStepsAux G.nodes s m pos
          (walkQ G (j + pos) (fun i : Fin (j + pos) =>
            if h : i.val < j then α ⟨i.val, h⟩ else m ⟨i.val - j, by have := i.isLt; omega⟩)) =
          walkQ G (j + s) (fun i : Fin (j + s) =>
            if h : i.val < j then α ⟨i.val, h⟩ else m ⟨i.val - j, by have := i.isLt; omega⟩) := by
      intro rem
      induction rem with
      | zero =>
        intro pos hrem hpos
        have hps : pos = s := by omega
        subst hps
        rw [walkStepsAux.eq_def]
        simp
      | succ rem ih =>
        intro pos hrem hpos
        have hlt : pos < s := by omega
        rw [walkStepsAux.eq_def]
        simp only [hlt, ↓reduceDIte]
        let u := walkQ G (j + pos) (fun i : Fin (j + pos) =>
          if h : i.val < j then α ⟨i.val, h⟩ else m ⟨i.val - j, by have := i.isLt; omega⟩)
        have hus := walkQ_spec hG (j + pos) (by omega) (fun i : Fin (j + pos) =>
          if h : i.val < j then α ⟨i.val, h⟩ else m ⟨i.val - j, by have := i.isLt; omega⟩)
        have hu_lt : u < G.nodes.length := hus.1
        have hr_u : idxRank π G.nodes u = j + pos := hus.2.1
        cases hu_nd : G.nodes[u] with
        | sink b =>
          have hru : idxRank π G.nodes u = n := by
            rw [idxRank, List.getElem?_eq_getElem hu_lt, hu_nd]; rfl
          omega
        | branch v lo hi =>
          rw [List.getElem?_eq_getElem hu_lt, hu_nd]
          dsimp only
          have hstep : walkQ G (j + pos + 1) (fun i : Fin (j + pos + 1) =>
              if h : i.val < j then α ⟨i.val, h⟩ else m ⟨i.val - j, by have := i.isLt; omega⟩) =
              if m ⟨pos, hlt⟩ then hi else lo := by
            have hlast : ¬ j + pos < j := by omega
            change (match G.nodes[u]? with
              | some (.branch _ lo' hi') =>
                if (if h : j + pos < j then α ⟨j + pos, h⟩ else m ⟨j + pos - j, by omega⟩)
                then hi' else lo'
              | _ => u) = _
            rw [List.getElem?_eq_getElem hu_lt, hu_nd]
            simp only [hlast, ↓reduceDIte]
            have hsub : (⟨j + pos - j, by omega⟩ : Fin s) = ⟨pos, hlt⟩ := by ext; simp
            rw [hsub]
          change walkStepsAux G.nodes s m (pos + 1) (if m ⟨pos, hlt⟩ then hi else lo) = _
          rw [← hstep]
          exact ih (pos + 1) (by omega) (by omega)
    intro pos hpos
    exact hrec (s - pos) pos rfl hpos
  have h0 := haux 0 (Nat.zero_le s)
  have harg : (fun i : Fin (j + 0) =>
      if h : i.val < j then α ⟨i.val, h⟩ else m ⟨i.val - j, by have := i.isLt; omega⟩) = α := by
    funext i; simp
  change walkStepsAux G.nodes s m 0 (walkQ G j α) = _
  conv_lhs =>
    arg 5
    rw [← harg]
  exact h0

/-- Every reachable vertex `u` in a quasi-reduced OBDD is reached by `walkQ G r α` at exact
rank `r = idxRank π G.nodes u`. -/
theorem quasi_exists_prefix_of_reachable {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hG : IsQuasiReduced π G) {u : Nat} (hu : u < G.nodes.length) :
    ∃ α : Fin (idxRank π G.nodes u) → Bool, u = walkQ G (idxRank π G.nodes u) α := by
  have hreach := hG.allReachable u hu
  have hgen : ∀ w, Reachable G.nodes G.root w →
      w < G.nodes.length ∧ idxRank π G.nodes w ≤ n ∧
      ∃ α : Fin (idxRank π G.nodes w) → Bool, w = walkQ G (idxRank π G.nodes w) α := by
    intro w hr
    induction hr with
    | refl =>
      refine ⟨hG.wellOrdered.root_lt, by rw [hG.rootRankZero]; exact Nat.zero_le _, ?_⟩
      have h0 := hG.rootRankZero
      set r := idxRank π G.nodes G.root
      have hcast : ∀ (r' : Nat) (hr0 : r' = 0), ∃ α : Fin r' → Bool, G.root = walkQ G r' α := by
        intro r' hr0; subst hr0; exact ⟨Fin.elim0, rfl⟩
      exact hcast r h0
    | @tail a b hab hstep ih =>
      obtain ⟨ha_lt, ha_le, ⟨α, ha_eq⟩⟩ := ih
      have hrb : idxRank π G.nodes b = idxRank π G.nodes a + 1 :=
        quasi_step_rank hG.stepByOne hstep
      have hwo_s := step_lt_and_rank hG.wellOrdered.nodes_wo hstep
      have hrb_le : idxRank π G.nodes b ≤ n := by
        have hb_lt := hwo_s.2.1
        cases hb_nd : G.nodes[b] with
        | sink _ => simp [idxRank, List.getElem?_eq_getElem hb_lt, hb_nd, nodeRank]
        | branch v' _ _ =>
          simp only [idxRank, List.getElem?_eq_getElem hb_lt, hb_nd, nodeRank]
          exact Nat.le_of_lt (π.symm v').isLt
      let r := idxRank π G.nodes a
      have hstep_b : ∀ (bit : Bool) (hget : ∃ v lo hi, G.nodes[a]? = some (.branch v lo hi) ∧
          (if bit then hi else lo) = b),
          let α' : Fin (r + 1) → Bool := fun i =>
            if h : i.val < r then α ⟨i.val, h⟩ else bit
          b = walkQ G (r + 1) α' := by
        intro bit ⟨v, lo, hi, hget, hb_eq⟩ α'
        have hpre : (fun i : Fin r => α' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = α := by
          funext i; simp [α', i.isLt]
        have hlast : α' ⟨r, Nat.lt_succ_self r⟩ = bit := by simp [α']
        conv_rhs => unfold walkQ
        dsimp only
        have ha_r : walkQ G r (fun i : Fin r => α' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = a := by
          rw [hpre]
          dsimp only [r]
          exact ha_eq.symm
        rw [ha_r, hget, hlast]
        exact hb_eq.symm
      have hb_ex : ∃ α' : Fin (r + 1) → Bool, b = walkQ G (r + 1) α' := by
        cases hstep with
        | lo hget => exact ⟨_, hstep_b false ⟨_, _, _, hget, rfl⟩⟩
        | hi hget => exact ⟨_, hstep_b true ⟨_, _, _, hget, rfl⟩⟩
      obtain ⟨α', hα'⟩ := hb_ex
      have hcast : ∀ r' (hr' : r' = r + 1),
          ∃ α'' : Fin r' → Bool, b = walkQ G r' α'' := by
        intro r' hr'; subst hr'; exact ⟨α', hα'⟩
      exact ⟨hwo_s.2.1, hrb_le, hcast (idxRank π G.nodes b) hrb⟩
  exact (hgen u hreach).2.2

/-- Set of vertices of `G` at rank `i`. -/
def nodesAtRank {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) (i : Nat) : Finset (Fin G.size) :=
  (Finset.univ : Finset (Fin G.size)).filter (fun u => decide (idxRank π G.nodes u.val = i))

/-- Number of vertices `D(i)` at depth/rank `i` in `G`. -/
def depthCount {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) (i : Nat) : Nat :=
  (nodesAtRank π G i).card

/-- Every vertex `< G.size` has `idxRank ≤ n`, so `G.size` decomposes as `∑ i ≤ n, D(i)`. -/
theorem quasi_size_eq_sum_depthCount {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) :
    G.size = ∑ i ∈ Finset.range (n + 1), depthCount π G i := by
  have hmem : ∀ u ∈ (Finset.univ : Finset (Fin G.size)),
      idxRank π G.nodes u.val ∈ Finset.range (n + 1) := by
    intro u _
    rw [Finset.mem_range]
    have hle : idxRank π G.nodes u.val ≤ n := by
      unfold idxRank
      cases G.nodes[u.val]? with
      | none => exact Nat.le_refl n
      | some nd =>
        cases nd with
        | sink _ => exact Nat.le_refl n
        | branch v _ _ => exact Nat.le_of_lt (π.symm v).isLt
    omega
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun u : Fin G.size => idxRank π G.nodes u.val)
    (s := Finset.univ) (t := Finset.range (n + 1)) hmem
  simp only [Finset.card_univ, Fintype.card_fin] at hpart
  rw [hpart]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [depthCount, nodesAtRank]

/-- Every depth `i ≤ n` in a quasi-reduced OBDD has at least one vertex (`1 ≤ depthCount π G i`). -/
theorem quasi_depthCount_pos {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hG : IsQuasiReduced π G) {i : Nat} (hi : i ≤ n) :
    1 ≤ depthCount π G i := by
  obtain ⟨hw, hr, _, _⟩ := walkQ_spec hG i hi (fun _ => false)
  have hmem : (⟨walkQ G i (fun _ => false), hw⟩ : Fin G.size) ∈ nodesAtRank π G i := by
    simp [nodesAtRank, hr]
  exact Finset.card_pos.mpr ⟨_, hmem⟩

/-- Hash-consing node allocator preserving redundant skip nodes (`lo = hi`). -/
def mkQuasiNode {n : Nat} (table : List (BDDNode n)) (nd : BDDNode n) :
    List (BDDNode n) × Nat :=
  match findNode table nd with
  | some idx => (table, idx)
  | none => (table ++ [nd], table.length)

/-- Helper step for `fillSkips`: processes one level `r < n` across all nodes `u ∈ us`,
accumulating deduplicated nodes via `mkQuasiNode`. -/
def fillSkipPassAux {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) (r : Nat) (hr : r < n)
    (nextMap : List Nat) (table : List (BDDNode n)) : List Nat → List (BDDNode n) × List Nat
  | [] => (table, [])
  | u :: us =>
    let rest := fillSkipPassAux π G r hr nextMap table us
    let table₁ := rest.1
    match G.nodes[u]? with
    | none => (table₁, 0 :: rest.2)
    | some nd =>
      let uRank := nodeRank π nd
      if r < uRank then
        let c := nextMap[u]?.getD 0
        let mk := mkQuasiNode table₁ (.branch (π ⟨r, hr⟩) c c)
        (mk.1, mk.2 :: rest.2)
      else if r = uRank then
        match nd with
        | .branch v lo hi =>
          let lo' := nextMap[lo]?.getD 0
          let hi' := nextMap[hi]?.getD 0
          let mk := mkQuasiNode table₁ (.branch v lo' hi')
          (mk.1, mk.2 :: rest.2)
        | .sink _ => (table₁, 0 :: rest.2)
      else
        (table₁, 0 :: rest.2)

/-- Initializes rank `n` of `fillSkips` by allocating canonical sink nodes for original sink
vertices via `mkQuasiNode`. -/
def fillSkipInit {n : Nat} (G : OBDD n) (table : List (BDDNode n)) :
    List Nat → List (BDDNode n) × List Nat
  | [] => (table, [])
  | u :: us =>
    let rest := fillSkipInit G table us
    match G.nodes[u]? with
    | some (.sink b) =>
      let mk := mkQuasiNode rest.1 (.sink b)
      (mk.1, mk.2 :: rest.2)
    | _ => (rest.1, 0 :: rest.2)

/-- Recursive level builder for `fillSkips`: builds rank `n - k` after recursively building rank
`n - (k - 1)`. -/
def fillSkipsLevels {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) :
    (k : Nat) → k ≤ n → List (BDDNode n) × List Nat
  | 0, _ => fillSkipInit G [] (List.range G.nodes.length)
  | k + 1, hk =>
    let prev := fillSkipsLevels π G k (by omega)
    let r := n - (k + 1)
    fillSkipPassAux π G r (by omega) prev.2 prev.1 (List.range G.nodes.length)

/-- Constructive skip-filling pass (`[26, Thm 3.2.3]` elimination): transforms any well-ordered
OBDD `G` into a semantically equivalent quasi-reduced OBDD of size `≤ (n + 1) * G.size`. -/
def fillSkips {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) : OBDD n :=
  let built := fillSkipsLevels π G n (Nat.le_refl n)
  let root' := built.2[G.root]?.getD 0
  pruneUnreachable ⟨built.1, root'⟩

/-- `mkQuasiNode` adds at most 1 node, preserves prefix nodes, `NoDuplicate`, `WellOrderedNodes`,
`StepByOne`, and semantics (`evalNode`). -/
theorem mkQuasiNode_props {n : Nat} {π : Equiv.Perm (Fin n)} (table : List (BDDNode n))
    (nd : BDDNode n)
    (hwo : WellOrderedNodes π table) (hnd : NoDuplicate table) (hs : StepByOne π table)
    (hnd_wo : match nd with
      | .sink _ => True
      | .branch v lo hi =>
        lo < table.length ∧ hi < table.length ∧
        idxRank π table lo = (π.symm v).val + 1 ∧
        idxRank π table hi = (π.symm v).val + 1) :
    let res := mkQuasiNode table nd
    res.1.length ≤ table.length + 1 ∧
    table.length ≤ res.1.length ∧
    res.2 < res.1.length ∧
    res.1[res.2]? = some nd ∧
    (∀ i < table.length, res.1[i]? = table[i]?) ∧
    (∀ i < table.length, idxRank π res.1 i = idxRank π table i) ∧
    (∀ i < table.length, evalNode res.1 i = evalNode table i) ∧
    WellOrderedNodes π res.1 ∧
    NoDuplicate res.1 ∧
    StepByOne π res.1 := by
  unfold mkQuasiNode
  cases hfind : findNode table nd with
  | some idx =>
    dsimp only
    obtain ⟨hidx_lt, hidx_get⟩ := findNode_some hfind
    refine ⟨Nat.le_succ _, Nat.le_refl _, hidx_lt, hidx_get, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, hwo, hnd, hs⟩
  | none =>
    dsimp only
    have hnotmem := findNode_none hfind
    have hget_lt : ∀ i < table.length, (table ++ [nd])[i]? = table[i]? := by
      intro i hi
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem hi,
        List.getElem_append_left hi]
    have hrank_lt : ∀ i < table.length, idxRank π (table ++ [nd]) i = idxRank π table i := by
      intro i hi
      simp [idxRank, hget_lt i hi]
    have hwo_app : WellOrderedNodes π (table ++ [nd]) := by
      intro u hu v lo hi heq
      by_cases hu_lt : u < table.length
      · rw [List.getElem_append_left hu_lt] at heq
        obtain ⟨hlo, hhi, hrl, hrh⟩ := hwo u hu_lt v lo hi heq
        refine ⟨by simp; omega, by simp; omega, ?_, ?_⟩
        · rw [hrank_lt lo hlo]; exact hrl
        · rw [hrank_lt hi hhi]; exact hrh
      · have hu_last : u = table.length := by simp at hu; omega
        subst hu_last
        rw [List.getElem_append_right (Nat.le_refl _)] at heq
        simp only [Nat.sub_self, List.getElem_cons_zero] at heq
        rw [heq] at hnd_wo
        rcases hnd_wo with ⟨hlo, hhi, hrl, hrh⟩
        refine ⟨by simp; omega, by simp; omega, ?_, ?_⟩
        · rw [hrank_lt lo hlo, hrl]; omega
        · rw [hrank_lt hi hhi, hrh]; omega
    have hnd_app : NoDuplicate (table ++ [nd]) := by
      intro u w hu hw heq
      by_cases hu_lt : u < table.length <;> by_cases hw_lt : w < table.length
      · rw [List.getElem_append_left hu_lt, List.getElem_append_left hw_lt] at heq
        exact hnd u w hu_lt hw_lt heq
      · have hw_last : w = table.length := by simp at hw; omega
        subst hw_last
        rw [List.getElem_append_left hu_lt, List.getElem_append_right (Nat.le_refl _)] at heq
        simp only [Nat.sub_self, List.getElem_cons_zero] at heq
        exact absurd (heq ▸ List.getElem_mem hu_lt) hnotmem
      · have hu_last : u = table.length := by simp at hu; omega
        subst hu_last
        rw [List.getElem_append_right (Nat.le_refl _), List.getElem_append_left hw_lt] at heq
        simp only [Nat.sub_self, List.getElem_cons_zero] at heq
        exact absurd (heq.symm ▸ List.getElem_mem hw_lt) hnotmem
      · have hu_last : u = table.length := by simp at hu; omega
        have hw_last : w = table.length := by simp at hw; omega
        omega
    have hs_app : StepByOne π (table ++ [nd]) := by
      intro u hu v lo hi heq
      by_cases hu_lt : u < table.length
      · rw [List.getElem_append_left hu_lt] at heq
        obtain ⟨hrl, hrh⟩ := hs u hu_lt v lo hi heq
        obtain ⟨hlo, hhi, _, _⟩ := hwo u hu_lt v lo hi heq
        exact ⟨by rw [hrank_lt lo hlo]; exact hrl, by rw [hrank_lt hi hhi]; exact hrh⟩
      · have hu_last : u = table.length := by simp at hu; omega
        subst hu_last
        rw [List.getElem_append_right (Nat.le_refl _)] at heq
        simp only [Nat.sub_self, List.getElem_cons_zero] at heq
        rw [heq] at hnd_wo
        rcases hnd_wo with ⟨hlo, hhi, hrl, hrh⟩
        exact ⟨by rw [hrank_lt lo hlo]; exact hrl, by rw [hrank_lt hi hhi]; exact hrh⟩
    have heval_app : ∀ i < table.length, evalNode (table ++ [nd]) i = evalNode table i := by
      intro i hi
      funext x
      exact evalNode_append [nd] hwo hi x
    refine ⟨by simp, by simp, by simp, by simp, hget_lt, hrank_lt, heval_app,
      hwo_app, hnd_app, hs_app⟩

/-- Auxiliary invariant for `fillSkipInit`: preserves table invariants and allocates a sink node
of rank `n` matching `evalNode` for every original sink in `us`. -/
theorem fillSkipInit_spec {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (us : List Nat) (table : List (BDDNode n))
    (hwo : WellOrderedNodes π table) (hnd : NoDuplicate table) (hs : StepByOne π table) :
    let res := fillSkipInit G table us
    res.1.length ≤ table.length + us.length ∧
    table.length ≤ res.1.length ∧
    res.2.length = us.length ∧
    (∀ i < table.length, idxRank π res.1 i = idxRank π table i) ∧
    (∀ i < table.length, evalNode res.1 i = evalNode table i) ∧
    WellOrderedNodes π res.1 ∧
    NoDuplicate res.1 ∧
    StepByOne π res.1 ∧
    ∀ (k : Nat) (hk : k < us.length) (b : Bool),
      G.nodes[us[k]]? = some (.sink b) →
      let w := res.2[k]?.getD 0
      w < res.1.length ∧ idxRank π res.1 w = n ∧ evalNode res.1 w = fun _ => b := by
  induction us with
  | nil =>
    intro
    refine ⟨Nat.le_refl _, Nat.le_refl _, rfl, fun _ _ => rfl, fun _ _ => rfl,
      hwo, hnd, hs, fun _ hk => by cases hk⟩
  | cons u us ih =>
    unfold fillSkipInit
    dsimp only
    obtain ⟨hlen_le, hlen_ge, hmap_len, hrank_old, heval_old, hwo1, hnd1, hs1, hlu1⟩ := ih
    set t1 := (fillSkipInit G table us).1
    cases hu : G.nodes[u]? with
    | none =>
      refine ⟨by simp only [List.length_cons]; omega, hlen_ge, by simp [hmap_len],
        hrank_old, heval_old, hwo1, hnd1, hs1, fun k hk b hb => ?_⟩
      cases k with
      | zero => simp only [List.getElem_cons_zero] at hb; rw [hu] at hb; cases hb
      | succ k' =>
        simp only [List.getElem?_cons_succ]
        exact hlu1 k' (Nat.lt_of_succ_lt_succ hk) b hb
    | some nd =>
      cases nd with
      | branch _ _ _ =>
        refine ⟨by simp only [List.length_cons]; omega, hlen_ge, by simp [hmap_len],
          hrank_old, heval_old, hwo1, hnd1, hs1, fun k hk b hb => ?_⟩
        cases k with
        | zero => simp only [List.getElem_cons_zero] at hb; rw [hu] at hb; cases hb
        | succ k' =>
          simp only [List.getElem?_cons_succ]
          exact hlu1 k' (Nat.lt_of_succ_lt_succ hk) b hb
      | sink b =>
        have hmk := mkQuasiNode_props (π := π) t1 (.sink b) hwo1 hnd1 hs1 trivial
        set t2 := (mkQuasiNode t1 (.sink b)).1
        have hmk_le : t2.length ≤ t1.length + 1 := hmk.1
        refine ⟨by simp only [List.length_cons]; omega, Nat.le_trans hlen_ge hmk.2.1,
          by simp [hmap_len], ?_, ?_, hmk.2.2.2.2.2.2.2.1, hmk.2.2.2.2.2.2.2.2.1,
          hmk.2.2.2.2.2.2.2.2.2, ?_⟩
        · intro i hi
          rw [hmk.2.2.2.2.2.1 i (Nat.lt_of_lt_of_le hi hlen_ge), hrank_old i hi]
        · intro i hi
          rw [hmk.2.2.2.2.2.2.1 i (Nat.lt_of_lt_of_le hi hlen_ge), heval_old i hi]
        · intro k hk b' hb'
          cases k with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem?_cons_zero, Option.getD_some] at hb' ⊢
            rw [hu] at hb'
            have hbb : b = b' := by cases hb'; rfl
            subst hbb
            refine ⟨hmk.2.2.1, ?_, ?_⟩
            · rw [idxRank, hmk.2.2.2.1]; rfl
            · funext x; exact evalNode_sink t2 _ b hmk.2.2.2.1 x
          | succ k' =>
            simp only [List.getElem?_cons_succ]
            obtain ⟨hw', hr', hev'⟩ := hlu1 k' (Nat.lt_of_succ_lt_succ hk) b' hb'
            exact ⟨Nat.lt_of_lt_of_le hw' hmk.2.1,
              by rw [hmk.2.2.2.2.2.1 _ hw', hr'],
              by rw [hmk.2.2.2.2.2.2.1 _ hw', hev']⟩

/-- Auxiliary invariant for `fillSkipPassAux`: preserves table invariants and populates level `r`
for every `u ∈ us` with `r ≤ idxRank π G.nodes u`. -/
theorem fillSkipPassAux_spec {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwoG : WellOrderedNodes π G.nodes) (r : Nat) (hr : r < n) (nextMap : List Nat)
    (us : List Nat) (table : List (BDDNode n))
    (hwo : WellOrderedNodes π table) (hnd : NoDuplicate table) (hs : StepByOne π table)
    (hnext_ok : ∀ u < G.nodes.length, r + 1 ≤ idxRank π G.nodes u →
      let w := nextMap[u]?.getD 0
      w < table.length ∧ idxRank π table w = r + 1 ∧ evalNode table w = evalNode G.nodes u) :
    let res := fillSkipPassAux π G r hr nextMap table us
    res.1.length ≤ table.length + us.length ∧
    table.length ≤ res.1.length ∧
    res.2.length = us.length ∧
    (∀ i < table.length, idxRank π res.1 i = idxRank π table i) ∧
    (∀ i < table.length, evalNode res.1 i = evalNode table i) ∧
    WellOrderedNodes π res.1 ∧
    NoDuplicate res.1 ∧
    StepByOne π res.1 ∧
    ∀ (k : Nat) (hk : k < us.length),
      us[k] < G.nodes.length →
      r ≤ idxRank π G.nodes us[k] →
      let w := res.2[k]?.getD 0
      w < res.1.length ∧ idxRank π res.1 w = r ∧ evalNode res.1 w = evalNode G.nodes us[k] := by
  induction us with
  | nil =>
    intro
    refine ⟨Nat.le_refl _, Nat.le_refl _, rfl, fun _ _ => rfl, fun _ _ => rfl,
      hwo, hnd, hs, fun _ hk => by cases hk⟩
  | cons u us ih =>
    unfold fillSkipPassAux
    dsimp only
    obtain ⟨hlen_le, hlen_ge, hmap_len, hrank_old, heval_old, hwo1, hnd1, hs1, hlu1⟩ := ih
    set t1 := (fillSkipPassAux π G r hr nextMap table us).1
    have hnext_t1 : ∀ x < G.nodes.length, r + 1 ≤ idxRank π G.nodes x →
        let w := nextMap[x]?.getD 0
        w < t1.length ∧ idxRank π t1 w = r + 1 ∧ evalNode t1 w = evalNode G.nodes x := by
      intro x hx hrx
      obtain ⟨hw, hrw, hew⟩ := hnext_ok x hx hrx
      exact ⟨Nat.lt_of_lt_of_le hw hlen_ge,
        by rw [hrank_old _ hw, hrw],
        by rw [heval_old _ hw, hew]⟩
    cases hu : G.nodes[u]? with
    | none =>
      refine ⟨by simp only [List.length_cons]; omega, hlen_ge, by simp [hmap_len],
        hrank_old, heval_old, hwo1, hnd1, hs1, fun k hk hk_lt hrk => ?_⟩
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero] at hk_lt
        rw [List.getElem?_eq_getElem hk_lt] at hu
        cases hu
      | succ k' =>
        simp only [List.getElem?_cons_succ]
        exact hlu1 k' (Nat.lt_of_succ_lt_succ hk) hk_lt hrk
    | some nd =>
      have hu_lt : u < G.nodes.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hu
        cases hu
      have hu_rank : idxRank π G.nodes u = nodeRank π nd := by simp [idxRank, hu]
      dsimp only
      split_ifs with hlt heq
      · obtain ⟨hc_lt, hc_rank, hc_eval⟩ := hnext_t1 u hu_lt (by omega)
        set c := nextMap[u]?.getD 0
        set ndNew := BDDNode.branch (π ⟨r, hr⟩) c c
        have hnd_ok : c < t1.length ∧ c < t1.length ∧
            idxRank π t1 c = (π.symm (π ⟨r, hr⟩)).val + 1 ∧
            idxRank π t1 c = (π.symm (π ⟨r, hr⟩)).val + 1 := by
          simp only [Equiv.symm_apply_apply]
          exact ⟨hc_lt, hc_lt, hc_rank, hc_rank⟩
        have hmk := mkQuasiNode_props (π := π) t1 ndNew hwo1 hnd1 hs1 hnd_ok
        set t2 := (mkQuasiNode t1 ndNew).1
        have hmk_le : t2.length ≤ t1.length + 1 := hmk.1
        refine ⟨by simp only [List.length_cons]; omega, Nat.le_trans hlen_ge hmk.2.1,
          by simp [hmap_len],
          fun i hi => by rw [hmk.2.2.2.2.2.1 i (Nat.lt_of_lt_of_le hi hlen_ge), hrank_old i hi],
          fun i hi => by rw [hmk.2.2.2.2.2.2.1 i (Nat.lt_of_lt_of_le hi hlen_ge), heval_old i hi],
          hmk.2.2.2.2.2.2.2.1, hmk.2.2.2.2.2.2.2.2.1, hmk.2.2.2.2.2.2.2.2.2, ?_⟩
        intro k hk hk_lt hrk
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem?_cons_zero, Option.getD_some] at hk_lt hrk ⊢
          refine ⟨hmk.2.2.1, ?_, ?_⟩
          · rw [idxRank, hmk.2.2.2.1]; simp [nodeRank, ndNew]
          · funext x
            rw [evalNode_branch hmk.2.2.2.2.2.2.2.1 hmk.2.2.2.1 x]
            rw [hmk.2.2.2.2.2.2.1 c hc_lt, hc_eval]
            split_ifs <;> rfl
        | succ k' =>
          simp only [List.getElem?_cons_succ, List.getElem_cons_succ] at hk_lt hrk ⊢
          obtain ⟨hw', hr', hev'⟩ := hlu1 k' (Nat.lt_of_succ_lt_succ hk) hk_lt hrk
          exact ⟨Nat.lt_of_lt_of_le hw' hmk.2.1,
            by rw [hmk.2.2.2.2.2.1 _ hw', hr'],
            by rw [hmk.2.2.2.2.2.2.1 _ hw', hev']⟩
      · cases nd with
        | sink b =>
          have hnr : nodeRank π (.sink b) = n := rfl
          omega
        | branch v lo hi =>
          have hnr : nodeRank π (.branch v lo hi) = (π.symm v).val := rfl
          have hnd_eq : G.nodes[u] = .branch v lo hi := by
            rw [List.getElem?_eq_getElem hu_lt] at hu
            exact Option.some.inj hu
          have hwo_u := hwoG u hu_lt v lo hi hnd_eq
          obtain ⟨hlo_lt, hlo_rank, hlo_eval⟩ := hnext_t1 lo hwo_u.1 (by omega)
          obtain ⟨hhi_lt, hhi_rank, hhi_eval⟩ := hnext_t1 hi hwo_u.2.1 (by omega)
          set lo' := nextMap[lo]?.getD 0
          set hi' := nextMap[hi]?.getD 0
          set ndNew := BDDNode.branch v lo' hi'
          have hnd_ok : lo' < t1.length ∧ hi' < t1.length ∧
              idxRank π t1 lo' = (π.symm v).val + 1 ∧
              idxRank π t1 hi' = (π.symm v).val + 1 :=
            ⟨hlo_lt, hhi_lt, by rw [hlo_rank]; omega, by rw [hhi_rank]; omega⟩
          have hmk := mkQuasiNode_props (π := π) t1 ndNew hwo1 hnd1 hs1 hnd_ok
          set t2 := (mkQuasiNode t1 ndNew).1
          have hmk_le : t2.length ≤ t1.length + 1 := hmk.1
          refine ⟨by simp only [List.length_cons]; omega, Nat.le_trans hlen_ge hmk.2.1,
            by simp [hmap_len],
            fun i hi => by rw [hmk.2.2.2.2.2.1 i (Nat.lt_of_lt_of_le hi hlen_ge), hrank_old i hi],
            fun i hi => by rw [hmk.2.2.2.2.2.2.1 i (Nat.lt_of_lt_of_le hi hlen_ge), heval_old i hi],
            hmk.2.2.2.2.2.2.2.1, hmk.2.2.2.2.2.2.2.2.1, hmk.2.2.2.2.2.2.2.2.2, ?_⟩
          intro k hk hk_lt hrk
          cases k with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem?_cons_zero, Option.getD_some] at hk_lt hrk ⊢
            refine ⟨hmk.2.2.1, ?_, ?_⟩
            · rw [idxRank, hmk.2.2.2.1]; simp only [nodeRank, ndNew]; omega
            · funext x
              rw [evalNode_branch hmk.2.2.2.2.2.2.2.1 hmk.2.2.2.1 x,
                evalNode_branch hwoG hu x]
              rw [hmk.2.2.2.2.2.2.1 lo' hlo_lt, hmk.2.2.2.2.2.2.1 hi' hhi_lt, hlo_eval, hhi_eval]
          | succ k' =>
            simp only [List.getElem?_cons_succ, List.getElem_cons_succ] at hk_lt hrk ⊢
            obtain ⟨hw', hr', hev'⟩ := hlu1 k' (Nat.lt_of_succ_lt_succ hk) hk_lt hrk
            exact ⟨Nat.lt_of_lt_of_le hw' hmk.2.1,
              by rw [hmk.2.2.2.2.2.1 _ hw', hr'],
              by rw [hmk.2.2.2.2.2.2.1 _ hw', hev']⟩
      · refine ⟨by simp only [List.length_cons]; omega, hlen_ge, by simp [hmap_len],
          hrank_old, heval_old, hwo1, hnd1, hs1, fun k hk hk_lt hrk => ?_⟩
        cases k with
        | zero => simp only [List.getElem_cons_zero] at hrk; omega
        | succ k' =>
          simp only [List.getElem?_cons_succ, List.getElem_cons_succ] at hk_lt hrk ⊢
          exact hlu1 k' (Nat.lt_of_succ_lt_succ hk) hk_lt hrk

/-- Invariant of `fillSkipsLevels π G k hk` at step `k`: builds a table of size
`≤ (k + 1) * G.size` realizing every `u < G.size` with `n - k ≤ idxRank π G.nodes u`. -/
theorem fillSkipsLevels_spec {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwoG : WellOrderedNodes π G.nodes) :
    ∀ (k : Nat) (hk : k ≤ n),
      let res := fillSkipsLevels π G k hk
      res.1.length ≤ (k + 1) * G.size ∧
      res.2.length = G.size ∧
      WellOrderedNodes π res.1 ∧
      NoDuplicate res.1 ∧
      StepByOne π res.1 ∧
      ∀ u < G.size, n - k ≤ idxRank π G.nodes u →
        let w := res.2[u]?.getD 0
        w < res.1.length ∧ idxRank π res.1 w = n - k ∧ evalNode res.1 w = evalNode G.nodes u
  | 0, _ => by
    have hs := fillSkipInit_spec (π := π) (G := G) (List.range G.nodes.length) []
      (fun _ hu => by cases hu) (fun _ _ hu => by cases hu) (fun _ hu => by cases hu)
    dsimp only at hs
    simp only [List.length_nil, Nat.zero_add, List.length_range, Nat.zero_le,
      Nat.one_mul, Nat.sub_zero] at hs ⊢
    unfold fillSkipsLevels
    refine ⟨hs.1, hs.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, ?_⟩
    intro u hu hrank
    have hu_range : u < (List.range G.nodes.length).length := by rw [List.length_range]; exact hu
    have hnd_sink : ∃ b, G.nodes[u]? = some (.sink b) := by
      rw [List.getElem?_eq_getElem hu]
      cases hnd : G.nodes[u] with
      | sink b => exact ⟨b, rfl⟩
      | branch v _ _ =>
        have hlt : (π.symm v).val < n := (π.symm v).isLt
        have hr_v : idxRank π G.nodes u = (π.symm v).val := by
          simp [idxRank, List.getElem?_eq_getElem hu, hnd, nodeRank]
        omega
    obtain ⟨b, hb⟩ := hnd_sink
    have hget_u : (List.range G.nodes.length)[u] = u := List.getElem_range hu_range
    have hb' : G.nodes[(List.range G.nodes.length)[u]]? = some (.sink b) := by rw [hget_u]; exact hb
    obtain ⟨hw, hrw, hev⟩ := hs.2.2.2.2.2.2.2.2 u hu b hb'
    refine ⟨hw, hrw, ?_⟩
    funext x
    rw [hev]
    exact (evalNode_sink G.nodes u b hb x).symm
  | k + 1, hk => by
    have ih := fillSkipsLevels_spec hwoG k (by omega)
    set prev := fillSkipsLevels π G k (by omega)
    set r := n - (k + 1)
    have hprev_ok : ∀ u < G.nodes.length, r + 1 ≤ idxRank π G.nodes u →
        let w := prev.2[u]?.getD 0
        w < prev.1.length ∧ idxRank π prev.1 w = r + 1 ∧ evalNode prev.1 w = evalNode G.nodes u := by
      intro u hu hru
      have hru' : n - k ≤ idxRank π G.nodes u := by omega
      obtain ⟨hw, hrw, hev⟩ := ih.2.2.2.2.2 u hu hru'
      exact ⟨hw, by rw [hrw]; omega, hev⟩
    have hp := fillSkipPassAux_spec hwoG r (by omega) prev.2 (List.range G.nodes.length) prev.1
      ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2.1 hprev_ok
    unfold fillSkipsLevels
    dsimp only
    refine ⟨?_, ?_, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, ?_⟩
    · have hp_len : (fillSkipPassAux π G r (by omega) prev.2 prev.1 (List.range G.nodes.length)).1.length ≤
          prev.1.length + G.size := by
        have h1 := hp.1
        rw [List.length_range] at h1
        exact h1
      have ih_len : prev.1.length ≤ (k + 1) * G.size := ih.1
      change prev.1.length ≤ (k + 1) * G.size at ih_len
      have hmul : (k + 1 + 1) * G.size = (k + 1) * G.size + G.size := by ring
      change (fillSkipPassAux π G r (by omega) prev.2 prev.1 (List.range G.nodes.length)).1.length ≤
        (k + 1 + 1) * G.size
      omega
    · rw [hp.2.2.1, List.length_range]; rfl
    · intro u hu hru
      have hu_range : u < (List.range G.nodes.length).length := by rw [List.length_range]; exact hu
      have hget_u : (List.range G.nodes.length)[u] = u := List.getElem_range hu_range
      have hru' : r ≤ idxRank π G.nodes (List.range G.nodes.length)[u] := by rw [hget_u]; exact hru
      obtain ⟨hw, hrw, hev⟩ := hp.2.2.2.2.2.2.2.2 u hu_range (by rw [hget_u]; exact hu) hru'
      refine ⟨hw, hrw, ?_⟩
      rw [hev, hget_u]

/-- Constructive `[26, Thm 3.2.3]` elimination: `fillSkips π G` produces a valid quasi-reduced
OBDD evaluating identically to `G`, with size at most `(n + 1) * G.size`. -/
theorem fillSkips_spec {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hG : WellOrdered π G) :
    let G' := fillSkips π G
    IsQuasiReduced π G' ∧
    G'.size ≤ (n + 1) * G.size ∧
    (∀ x : Fin n → Bool, evalOBDD G' x = evalOBDD G x) := by
  have hlev := fillSkipsLevels_spec hG.nodes_wo n (Nat.le_refl n)
  set built := fillSkipsLevels π G n (Nat.le_refl n)
  set root' := built.2[G.root]?.getD 0
  set Graw : OBDD n := ⟨built.1, root'⟩
  have hroot_spec := hlev.2.2.2.2.2 G.root hG.root_lt (by omega)
  have hwo_raw : WellOrdered π Graw := ⟨hroot_spec.1, hlev.2.2.1⟩
  have hwo' := pruneUnreachable_wellOrdered hwo_raw
  have hall' := pruneUnreachable_allReachable hwo_raw
  have hnd' := pruneUnreachable_noDuplicate hwo_raw hlev.2.2.2.1
  have hroot_mem : Graw.root ∈ reachableList Graw := by
    by_contra hnotin
    have hidx : List.idxOf Graw.root (reachableList Graw) = (reachableList Graw).length :=
      List.idxOf_eq_length hnotin
    have hlen : (pruneUnreachable Graw).nodes.length = (reachableList Graw).length := by
      simp [pruneUnreachable]
    have hr_lt := hwo'.root_lt
    change List.idxOf Graw.root (reachableList Graw) < (pruneUnreachable Graw).nodes.length at hr_lt
    omega
  have hroot_rank' : idxRank π (pruneUnreachable Graw).nodes (pruneUnreachable Graw).root = 0 := by
    obtain ⟨hpr_lt, hr_eq⟩ := pruneUnreachable_idxRank π Graw (pruneUnreachable Graw).root hwo'.root_lt
    rw [hr_eq]
    have hget : (reachableList Graw)[(pruneUnreachable Graw).root]'hpr_lt = Graw.root :=
      List.getElem_idxOf (List.idxOf_lt_length_of_mem hroot_mem)
    rw [hget]
    simpa [Graw] using hroot_spec.2.1
  have hs_prime : StepByOne π (pruneUnreachable Graw).nodes := by
    intro u hu v lo' hi' heq
    obtain ⟨hiR, hu_orig, hget_u⟩ := pruneUnreachable_getElem Graw u hu
    rw [heq] at hget_u
    set orig := Graw.nodes[(reachableList Graw)[u]]'hu_orig
    cases horig : orig with
    | sink _ => simp [horig, remapNode] at hget_u
    | branch vo lo hi =>
      simp only [horig, remapNode, BDDNode.branch.injEq] at hget_u
      rcases hget_u with ⟨rfl, hlo_eq, hhi_eq⟩
      have hs_orig := hlev.2.2.2.2.1 _ hu_orig v lo hi horig
      have hwo_u := hwo'.nodes_wo u hu v lo' hi' heq
      have hlo_mem : lo ∈ reachableList Graw := by
        by_contra hnotin
        have hlen : (pruneUnreachable Graw).nodes.length = (reachableList Graw).length := by
          simp [pruneUnreachable]
        have hidx : lo' = (reachableList Graw).length := by
          rw [hlo_eq]; exact List.idxOf_eq_length hnotin
        omega
      have hhi_mem : hi ∈ reachableList Graw := by
        by_contra hnotin
        have hlen : (pruneUnreachable Graw).nodes.length = (reachableList Graw).length := by
          simp [pruneUnreachable]
        have hidx : hi' = (reachableList Graw).length := by
          rw [hhi_eq]; exact List.idxOf_eq_length hnotin
        omega
      obtain ⟨hl_lt, hrl_lo⟩ := pruneUnreachable_idxRank π Graw lo' hwo_u.1
      obtain ⟨hh_lt, hrl_hi⟩ := pruneUnreachable_idxRank π Graw hi' hwo_u.2.1
      have hget_lo : (reachableList Graw)[lo']'hl_lt = lo := by
        simp only [hlo_eq]; exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hlo_mem)
      have hget_hi : (reachableList Graw)[hi']'hh_lt = hi := by
        simp only [hhi_eq]; exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hhi_mem)
      rw [hrl_lo, hget_lo]
      rw [hrl_hi, hget_hi]
      exact hs_orig
  refine ⟨⟨hwo', hall', hnd', hroot_rank', hs_prime⟩, ?_, ?_⟩
  · have hps := pruneUnreachable_size_le Graw
    exact Nat.le_trans hps hlev.1
  · intro x
    have hpe := pruneUnreachable_eval hwo_raw x
    unfold fillSkips
    dsimp only
    rw [hpe]
    exact congrFun hroot_spec.2.2 x

/-! ## Section 4: Simulation (`u ⊲ g`), `BDDpatch`, Lemmas 4.5–4.7, `NS(B)`, `Φ`, and Theorem 4.10 -/

/-- Every vertex index has `idxRank π nodes u ≤ n`. -/
theorem idxRank_le {n : Nat} (π : Equiv.Perm (Fin n)) (nodes : List (BDDNode n)) (u : Nat) :
    idxRank π nodes u ≤ n := by
  unfold idxRank
  cases nodes[u]? with
  | none => exact Nat.le_refl n
  | some nd =>
    cases nd with
    | sink _ => exact Nat.le_refl n
    | branch v _ _ => exact Nat.le_of_lt (π.symm v).isLt

/-- Simulation relation `u ⊲ g` (Definition 4.2): OBDD vertex `u` at rank `j < 2 ^ k` (a
multiple of `2 ^ l`) simulates level-`l` proto-CFLOBDD `g` when some input prefix reaches both
`u` in `B` and `g` in `C`. -/
def SimRel {k : Nat} (π : Equiv.Perm (Fin (2 ^ k))) (B : OBDD (2 ^ k))
    (C : CFLOBDD k Bool) (l : Nat) (g : MockProto) (u : Nat) : Prop :=
  l ≤ k ∧
  u < B.size ∧
  idxRank π B.nodes u < 2 ^ k ∧
  2 ^ l ∣ idxRank π B.nodes u ∧
  ∃ x : Fin (2 ^ k) → Bool,
    let j := idxRank π B.nodes u
    u = walkQ B j (fun i : Fin j => x ⟨i.val, by
      have hi := i.isLt
      have hj := idxRank_le π B.nodes u
      omega⟩) ∧
    reachProtoAt k C.proto l j x = some g

/-- Helper: if `reachProtoAt k p l j x = some g`, then necessarily `l ≤ k`. -/
theorem reachProtoAt_le :
    ∀ (k : Nat) (p : MockProto) (l j : Nat) (x : Fin (2 ^ k) → Bool) (g : MockProto),
      reachProtoAt k p l j x = some g → l ≤ k
  | 0, p, l, j, x, g, hr => by
    rw [reachProtoAt.eq_def] at hr
    dsimp only at hr
    split_ifs at hr with hkl
    · omega
  | k + 1, p, l, j, x, g, hr => by
    by_cases hkl : l = k + 1
    · omega
    · rw [reachProtoAt.eq_def] at hr
      dsimp only at hr
      have hne : ¬ k + 1 = l := Ne.symm hkl
      simp only [hne, ↓reduceIte] at hr
      cases hp : p with
      | dc => rw [hp] at hr; cases hr
      | fork => rw [hp] at hr; cases hr
      | node m e aCallee aReturn bConns =>
        rw [hp] at hr
        dsimp only at hr
        split_ifs at hr with hhalf
        · exact Nat.le_succ_of_le (reachProtoAt_le k aCallee l j (leftHalf x) g hr)
        · cases hget : bConns[evalProto k aCallee (leftHalf x)]? with
          | none => rw [hget] at hr; cases hr
          | some c =>
            rw [hget] at hr
            dsimp only at hr
            exact Nat.le_succ_of_le (reachProtoAt_le k c.1 l (j - 2 ^ k) (rightHalf x) g hr)

/-- Helper: every `MockProto` reached via `reachProtoAt` belongs to `collectSubProtos`. -/
theorem mem_collectSubProtos_of_reachProtoAt :
    ∀ (k : Nat) (p : MockProto) (l j : Nat) (x : Fin (2 ^ k) → Bool) (g : MockProto),
      reachProtoAt k p l j x = some g →
      g ∈ collectSubProtos k p l
  | 0, p, 0, j, x, g, hr => by
    rw [reachProtoAt.eq_def] at hr
    dsimp only at hr
    simp only [↓reduceIte] at hr
    split_ifs at hr with hj
    · simp only [Option.some.injEq] at hr
      subst hr
      exact mem_collectSubProtos_self 0 p
  | 0, _, l + 1, _, _, _, hr => by
    rw [reachProtoAt.eq_def] at hr
    dsimp only at hr
    have h0l : ¬ (0 : Nat) = l + 1 := Nat.zero_ne_add_one l
    simp only [h0l, ↓reduceIte] at hr
    cases hr
  | k + 1, p, l, j, x, g, hr => by
    by_cases hkl : l = k + 1
    · subst hkl
      rw [reachProtoAt.eq_def] at hr
      dsimp only at hr
      simp only [↓reduceIte] at hr
      split_ifs at hr with hj
      · simp only [Option.some.injEq] at hr
        subst hr
        exact mem_collectSubProtos_self (k + 1) p
    · rw [reachProtoAt.eq_def] at hr
      dsimp only at hr
      have hne : ¬ k + 1 = l := Ne.symm hkl
      simp only [hne, ↓reduceIte] at hr
      cases hp : p with
      | dc => rw [hp] at hr; cases hr
      | fork => rw [hp] at hr; cases hr
      | node m e aCallee aReturn bConns =>
        rw [hp] at hr
        dsimp only at hr
        split_ifs at hr with hhalf
        · have hlk := reachProtoAt_le k aCallee l j (leftHalf x) g hr
          have hm := mem_collectSubProtos_of_reachProtoAt k aCallee l j (leftHalf x) g hr
          exact mem_collectSubProtos_aCallee hlk hm
        · cases hget : bConns[evalProto k aCallee (leftHalf x)]? with
          | none => rw [hget] at hr; cases hr
          | some c =>
            rw [hget] at hr
            dsimp only at hr
            have hc_mem : c ∈ bConns := List.mem_of_getElem? hget
            have hlk := reachProtoAt_le k c.1 l (j - 2 ^ k) (rightHalf x) g hr
            have hm := mem_collectSubProtos_of_reachProtoAt k c.1 l (j - 2 ^ k) (rightHalf x) g hr
            exact mem_collectSubProtos_bCallee hc_mem hlk hm

/-- Helper: whenever `2 ^ l ∣ j` and `l ≤ k` and `j < 2 ^ k`, we have `j + 2 ^ l ≤ 2 ^ k`. -/
theorem add_pow_le_of_dvd {l k j : Nat} (hlk : l ≤ k) (hj : j < 2 ^ k) (hdvd : 2 ^ l ∣ j) :
    j + 2 ^ l ≤ 2 ^ k := by
  obtain ⟨q, hq⟩ := hdvd
  obtain ⟨Q, hQ⟩ := Nat.pow_dvd_pow 2 hlk
  rw [hq, hQ] at hj ⊢
  have hqQ : q < Q := Nat.lt_of_mul_lt_mul_left hj
  have := Nat.mul_le_mul_left (2 ^ l) hqQ
  rw [Nat.mul_succ] at this
  exact this

/-- Bridge linking `evalOBDD B (y ∘ π.symm)` directly to `evalCFLOBDD C y` when
`evalOBDD B = evalWithOrder π C`. -/
theorem evalOBDD_symm_eq_evalCFLOBDD {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} {C : CFLOBDD k Bool}
    (heq : ∀ x, evalOBDD B x = evalWithOrder π C x) (y : Fin (2 ^ k) → Bool) :
    evalOBDD B (y ∘ π.symm) = evalCFLOBDD C y := by
  rw [heq (y ∘ π.symm), evalWithOrder]
  congr 1
  funext i
  simp

/-- Helper: `evalNode` after `walkQ B j prefix` evaluated at `β ∘ π.symm` computes
`evalCFLOBDD C` with `[0, j)` fixed to `prefix` and `[j, 2^k)` set to `β`. -/
theorem evalNode_walkQ_eq_evalCFLOBDD {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} {C : CFLOBDD k Bool}
    (hB : IsQuasiReduced π B) (heq : ∀ x, evalOBDD B x = evalWithOrder π C x)
    {j : Nat} (hj : j ≤ 2 ^ k) (x β : Fin (2 ^ k) → Bool) :
    evalNode B.nodes (walkQ B j (fun i : Fin j => x ⟨i.val, by omega⟩)) (β ∘ π.symm) =
      evalCFLOBDD C (fun i : Fin (2 ^ k) => if i.val < j then x i else β i) := by
  have hw := walkQ_spec hB j hj (fun i : Fin j => x ⟨i.val, by omega⟩)
  rw [hw.2.2.2, cofactor, heq, evalWithOrder]
  congr 1
  funext i
  unfold patchPrefix
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  split_ifs with h
  · rfl
  · simp

/-- `walkSteps` at level `l` on a simulating vertex `u = walkQ B j x` computes the exact
patched CFLOBDD evaluation on `[0, j) ∪ [j, j + 2^l) ∪ [j + 2^l, 2^k)`. -/
theorem evalNode_walkSteps_eq_evalCFLOBDD {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} {C : CFLOBDD k Bool}
    (hB : IsQuasiReduced π B) (heq : ∀ x, evalOBDD B x = evalWithOrder π C x)
    {l j : Nat} (hjw : j + 2 ^ l ≤ 2 ^ k) (x : Fin (2 ^ k) → Bool) (m : Fin (2 ^ l) → Bool)
    (tail : Fin (2 ^ k - (j + 2 ^ l)) → Bool) :
    let u := walkQ B j (fun i : Fin j =>
      x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.le_add_right j (2 ^ l)) hjw)⟩)
    let β : Fin (2 ^ k) → Bool := fun i =>
      if h : i.val < j + 2 ^ l then false else tail ⟨i.val - (j + 2 ^ l), by have := i.isLt; omega⟩
    let z : Fin (2 ^ k) → Bool := fun i =>
      if h1 : i.val < j then x i
      else if h2 : i.val < j + 2 ^ l then m ⟨i.val - j, by omega⟩
      else tail ⟨i.val - (j + 2 ^ l), by have := i.isLt; omega⟩
    evalNode B.nodes (walkSteps B.nodes u (2 ^ l) m) (β ∘ π.symm) = evalCFLOBDD C z := by
  dsimp only
  rw [walkSteps_walkQ hB _ (2 ^ l) hjw m]
  have hw := walkQ_spec hB (j + 2 ^ l) hjw (fun i : Fin (j + 2 ^ l) =>
    if h : i.val < j then
      x ⟨i.val, Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right j (2 ^ l)) hjw)⟩
    else m ⟨i.val - j, by have := i.isLt; omega⟩)
  rw [hw.2.2.2, cofactor, heq, evalWithOrder]
  congr 1
  funext i
  unfold patchPrefix
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  by_cases h1 : i.val < j
  · have h2 : i.val < j + 2 ^ l := Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
    simp [h1, h2]
  · by_cases h2 : i.val < j + 2 ^ l
    · simp [h1, h2]
    · simp [h1, h2]

/-- Core two-sided indistinguishability equivalence between a BDD vertex `u = walkQ B j x` and
a level-`l` proto-CFLOBDD `g` reached at `(l, j, x)`. -/
theorem simRel_partition_equiv {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} {C : CFLOBDD k Bool}
    (hB : IsQuasiReduced π B) (hC : IsCFLOBDD C)
    (heq : ∀ x, evalOBDD B x = evalWithOrder π C x)
    {l j : Nat} (hlk : l ≤ k) (hj : j < 2 ^ k) (hdvd : 2 ^ l ∣ j)
    {g : MockProto} (x : Fin (2 ^ k) → Bool)
    (hreach : reachProtoAt k C.proto l j x = some g) :
    let u := walkQ B j (fun i : Fin j => x ⟨i.val, by omega⟩)
    ∀ m₁ m₂ : Fin (2 ^ l) → Bool,
      walkSteps B.nodes u (2 ^ l) m₁ = walkSteps B.nodes u (2 ^ l) m₂ ↔
      evalProto l g m₁ = evalProto l g m₂ := by
  have hjw : j + 2 ^ l ≤ 2 ^ k := add_pow_le_of_dvd hlk hj hdvd
  rcases hC with ⟨hpC, hlenC, hndC⟩
  have hinjC := List.nodup_iff_injective_getElem.mp hndC
  intro u m₁ m₂
  let x₁ : Fin (2 ^ k) → Bool := fun i =>
    if h1 : i.val < j then x i
    else if h2 : i.val < j + 2 ^ l then m₁ ⟨i.val - j, by omega⟩
    else false
  let x₂ : Fin (2 ^ k) → Bool := fun i =>
    if h1 : i.val < j then x i
    else if h2 : i.val < j + 2 ^ l then m₂ ⟨i.val - j, by omega⟩
    else false
  have hpre₁ : ∀ i : Fin (2 ^ k), i.val < j → x i = x₁ i := fun i hi => by simp [x₁, hi]
  have hpre₂ : ∀ i : Fin (2 ^ k), i.val < j → x i = x₂ i := fun i hi => by simp [x₂, hi]
  have hpre₁₂ : ∀ i : Fin (2 ^ k), i.val < j → x₁ i = x₂ i := fun i hi => by simp [x₁, x₂, hi]
  have hr₁ : reachProtoAt k C.proto l j x₁ = some g := by
    rw [reachProtoAt_eq_of_agree_lt k C.proto l j x x₁ hpre₁] at hreach; exact hreach
  have hs₁ : sliceAssign hjw x₁ = m₁ := by
    funext i
    have h1 : ¬ (j + i.val < j) := by omega
    have h2 : j + i.val < j + 2 ^ l := by omega
    simp [sliceAssign, x₁, h1, h2]
  have hs₂ : sliceAssign hjw x₂ = m₂ := by
    funext i
    have h1 : ¬ (j + i.val < j) := by omega
    have h2 : j + i.val < j + 2 ^ l := by omega
    simp [sliceAssign, x₂, h1, h2]
  constructor
  · intro hwalk
    by_contra hne_eval
    have hne_slice : evalProto l g (sliceAssign hjw x₁) ≠ evalProto l g (sliceAssign hjw x₂) := by
      rw [hs₁, hs₂]; exact hne_eval
    obtain ⟨tail, htail⟩ := evalProto_distinguish hpC hlk hj hdvd hr₁ hpre₁₂ hjw hne_slice
    dsimp only at htail
    let z₁ : Fin (2 ^ k) → Bool := fun i =>
      if h : i.val < j + 2 ^ l then x₁ i else tail ⟨i.val - (j + 2 ^ l), by omega⟩
    let z₂ : Fin (2 ^ k) → Bool := fun i =>
      if h : i.val < j + 2 ^ l then x₂ i else tail ⟨i.val - (j + 2 ^ l), by omega⟩
    have hlt1 : evalProto k C.proto z₁ < C.valTuple.length := hlenC.symm ▸ evalProto_lt hpC z₁
    have hlt2 : evalProto k C.proto z₂ < C.valTuple.length := hlenC.symm ▸ evalProto_lt hpC z₂
    have hev_ne : evalCFLOBDD C z₁ ≠ evalCFLOBDD C z₂ := by
      unfold evalCFLOBDD
      rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2]
      simp only [Option.getD_some]
      intro heqv
      exact htail (congrArg Fin.val (@hinjC ⟨_, hlt1⟩ ⟨_, hlt2⟩ heqv))
    let β : Fin (2 ^ k) → Bool := fun i =>
      if h : i.val < j + 2 ^ l then false else tail ⟨i.val - (j + 2 ^ l), by omega⟩
    have he₁ := evalNode_walkSteps_eq_evalCFLOBDD hB heq hjw x m₁ tail
    have he₂ := evalNode_walkSteps_eq_evalCFLOBDD hB heq hjw x m₂ tail
    have hz₁_eq : (fun i : Fin (2 ^ k) =>
        if h1 : i.val < j then x i
        else if h2 : i.val < j + 2 ^ l then m₁ ⟨i.val - j, by omega⟩
        else tail ⟨i.val - (j + 2 ^ l), by omega⟩) = z₁ := by
      funext i; dsimp only [z₁, x₁]; split_ifs <;> all_goals first | rfl | omega
    have hz₂_eq : (fun i : Fin (2 ^ k) =>
        if h1 : i.val < j then x i
        else if h2 : i.val < j + 2 ^ l then m₂ ⟨i.val - j, by omega⟩
        else tail ⟨i.val - (j + 2 ^ l), by omega⟩) = z₂ := by
      funext i; dsimp only [z₂, x₂]; split_ifs <;> all_goals first | rfl | omega
    rw [hz₁_eq] at he₁
    rw [hz₂_eq] at he₂
    dsimp only at he₁ he₂
    change evalNode B.nodes (walkSteps B.nodes u (2 ^ l) m₁) (β ∘ π.symm) = evalCFLOBDD C z₁ at he₁
    change evalNode B.nodes (walkSteps B.nodes u (2 ^ l) m₂) (β ∘ π.symm) = evalCFLOBDD C z₂ at he₂
    rw [hwalk, he₂] at he₁
    exact hev_ne he₁.symm
  · intro heval_eq
    have hw₁_eq : walkSteps B.nodes u (2 ^ l) m₁ =
        walkQ B (j + 2 ^ l) (fun i : Fin (j + 2 ^ l) =>
          if h : i.val < j then x ⟨i.val, by omega⟩ else m₁ ⟨i.val - j, by omega⟩) :=
      walkSteps_walkQ hB _ (2 ^ l) hjw m₁
    have hw₂_eq : walkSteps B.nodes u (2 ^ l) m₂ =
        walkQ B (j + 2 ^ l) (fun i : Fin (j + 2 ^ l) =>
          if h : i.val < j then x ⟨i.val, by omega⟩ else m₂ ⟨i.val - j, by omega⟩) :=
      walkSteps_walkQ hB _ (2 ^ l) hjw m₂
    have hw₁ := walkQ_spec hB (j + 2 ^ l) hjw (fun i : Fin (j + 2 ^ l) =>
      if h : i.val < j then x ⟨i.val, by omega⟩ else m₁ ⟨i.val - j, by omega⟩)
    have hw₂ := walkQ_spec hB (j + 2 ^ l) hjw (fun i : Fin (j + 2 ^ l) =>
      if h : i.val < j then x ⟨i.val, by omega⟩ else m₂ ⟨i.val - j, by omega⟩)
    rw [← hw₁_eq] at hw₁
    rw [← hw₂_eq] at hw₂
    refine quasi_evalNode_inj hB.wellOrdered.nodes_wo hB.noDuplicate hB.stepByOne
      (2 ^ k - (j + 2 ^ l)) _ _ hw₁.1 hw₂.1 (by rw [hw₁.2.1]) (by rw [hw₁.2.1, hw₂.2.1]) ?_
    funext β_b
    let β_c : Fin (2 ^ k) → Bool := β_b ∘ π
    let tail : Fin (2 ^ k - (j + 2 ^ l)) → Bool := fun i => β_c ⟨j + 2 ^ l + i.val, by omega⟩
    let z₁ : Fin (2 ^ k) → Bool := fun i =>
      if h1 : i.val < j then x i
      else if h2 : i.val < j + 2 ^ l then m₁ ⟨i.val - j, by omega⟩
      else tail ⟨i.val - (j + 2 ^ l), by omega⟩
    let z₂ : Fin (2 ^ k) → Bool := fun i =>
      if h1 : i.val < j then x i
      else if h2 : i.val < j + 2 ^ l then m₂ ⟨i.val - j, by omega⟩
      else tail ⟨i.val - (j + 2 ^ l), by omega⟩
    have hr_z₁ : reachProtoAt k C.proto l j z₁ = some g := by
      have hag : ∀ i : Fin (2 ^ k), i.val < j → x i = z₁ i := fun i hi => by simp [z₁, hi]
      rw [reachProtoAt_eq_of_agree_lt k C.proto l j x z₁ hag] at hreach; exact hreach
    have hpre_z : ∀ i : Fin (2 ^ k), i.val < j → z₁ i = z₂ i := fun i hi => by simp [z₁, z₂, hi]
    have hpost_z : ∀ i : Fin (2 ^ k), j + 2 ^ l ≤ i.val → z₁ i = z₂ i := by
      intro i hi
      have h1 : ¬ i.val < j := by omega
      have h2 : ¬ i.val < j + 2 ^ l := by omega
      simp [z₁, z₂, h1, h2]
    have hslice_z₁ : sliceAssign hjw z₁ = m₁ := by
      funext i
      have h1 : ¬ (j + i.val < j) := by omega
      have h2 : j + i.val < j + 2 ^ l := by omega
      simp [sliceAssign, z₁, h1, h2]
    have hslice_z₂ : sliceAssign hjw z₂ = m₂ := by
      funext i
      have h1 : ¬ (j + i.val < j) := by omega
      have h2 : j + i.val < j + 2 ^ l := by omega
      simp [sliceAssign, z₂, h1, h2]
    have hcongr := evalProto_congr_reachProtoAt hpC hlk hj hdvd hr_z₁
      hpre_z hpost_z (fun hjw' => by
        have hm1 : sliceAssign hjw' z₁ = m₁ := by
          funext i
          have h1 : ¬ (j + i.val < j) := by omega
          have h2 : j + i.val < j + 2 ^ l := by omega
          simp [sliceAssign, z₁, h1, h2]
        have hm2 : sliceAssign hjw' z₂ = m₂ := by
          funext i
          have h1 : ¬ (j + i.val < j) := by omega
          have h2 : j + i.val < j + 2 ^ l := by omega
          simp [sliceAssign, z₂, h1, h2]
        rw [hm1, hm2]; exact heval_eq)
    have hcev : evalCFLOBDD C z₁ = evalCFLOBDD C z₂ := by
      unfold evalCFLOBDD; rw [hcongr]
    have he₁ := evalNode_walkSteps_eq_evalCFLOBDD hB heq hjw x m₁ tail
    have he₂ := evalNode_walkSteps_eq_evalCFLOBDD hB heq hjw x m₂ tail
    have hagree₁ : ∀ (i : Fin (2 ^ k)),
        idxRank π B.nodes (walkSteps B.nodes u (2 ^ l) m₁) ≤ (π.symm i).val →
        ((fun i' => if h : i'.val < j + 2 ^ l then false
          else tail ⟨i'.val - (j + 2 ^ l), by have := i'.isLt; omega⟩) ∘ π.symm) i = β_b i := by
      intro i hi
      rw [hw₁.2.1] at hi
      have hnot : ¬ (π.symm i).val < j + 2 ^ l := by omega
      simp only [Function.comp_apply, hnot, ↓reduceDIte, tail, β_c]
      have hidx : (⟨j + 2 ^ l + ((π.symm i).val - (j + 2 ^ l)), by omega⟩ : Fin (2 ^ k)) =
          π.symm i := by
        ext; dsimp only; omega
      rw [hidx, Equiv.apply_symm_apply]
    have hagree₂ : ∀ (i : Fin (2 ^ k)),
        idxRank π B.nodes (walkSteps B.nodes u (2 ^ l) m₂) ≤ (π.symm i).val →
        ((fun i' => if h : i'.val < j + 2 ^ l then false
          else tail ⟨i'.val - (j + 2 ^ l), by have := i'.isLt; omega⟩) ∘ π.symm) i = β_b i := by
      intro i hi
      rw [hw₂.2.1] at hi
      have hnot : ¬ (π.symm i).val < j + 2 ^ l := by omega
      simp only [Function.comp_apply, hnot, ↓reduceDIte, tail, β_c]
      have hidx : (⟨j + 2 ^ l + ((π.symm i).val - (j + 2 ^ l)), by omega⟩ : Fin (2 ^ k)) =
          π.symm i := by
        ext; dsimp only; omega
      rw [hidx, Equiv.apply_symm_apply]
    have hag₁ := evalNode_eq_of_agree_ge_rank hB.wellOrdered.nodes_wo (2 ^ k)
      (walkSteps B.nodes u (2 ^ l) m₁) hw₁.1 _ β_b (Nat.sub_le _ _) hagree₁
    have hag₂ := evalNode_eq_of_agree_ge_rank hB.wellOrdered.nodes_wo (2 ^ k)
      (walkSteps B.nodes u (2 ^ l) m₂) hw₂.1 _ β_b (Nat.sub_le _ _) hagree₂
    rw [← hag₁, ← hag₂]
    dsimp only at he₁ he₂
    rw [he₁, he₂, hcev]

/-- Theorem 4.3(a): every level-`l` grouping `g` of `C` simulates at least one non-leaf vertex
`u` of `B`. -/
theorem thm43a_surj {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} {C : CFLOBDD k Bool}
    (hB : IsQuasiReduced π B) (hC : IsCFLOBDD C)
    {l : Nat} (hlk : l ≤ k) {g : MockProto} (hg : g ∈ collectSubProtos k C.proto l) :
    ∃ u : Nat, SimRel π B C l g u := by
  obtain ⟨j, x, hj, hdvd, hreach⟩ := exists_reachProtoAt_of_mem_collectSubProtos hC.1 hg
  set α : Fin j → Bool := fun i => x ⟨i.val, by omega⟩
  set u := walkQ B j α
  have hw := walkQ_spec hB j (Nat.le_of_lt hj) α
  refine ⟨u, hlk, hw.1, hw.2.1 ▸ hj, hw.2.1 ▸ hdvd, x, ?_, ?_⟩
  · have hcast : ∀ (r : Nat) (hr : r = j), u = walkQ B r (fun i : Fin r => x ⟨i.val, by omega⟩) := by
      intro r hr; subst hr; rfl
    exact hcast (idxRank π B.nodes u) hw.2.1
  · rw [hw.2.1]; exact hreach

/-- Theorem 4.3(b): every non-leaf OBDD vertex `u` whose rank is a multiple of `2 ^ l` simulates
some level-`l` grouping `g` of `C`. -/
theorem thm43b_surj {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} {C : CFLOBDD k Bool}
    (hB : IsQuasiReduced π B) (hC : IsCFLOBDD C)
    {u l : Nat} (hlk : l ≤ k) (hu : u < B.size) (hr_lt : idxRank π B.nodes u < 2 ^ k)
    (hdvd : 2 ^ l ∣ idxRank π B.nodes u) :
    ∃ g ∈ collectSubProtos k C.proto l, SimRel π B C l g u := by
  obtain ⟨α, hα⟩ := quasi_exists_prefix_of_reachable hB hu
  let j := idxRank π B.nodes u
  let x : Fin (2 ^ k) → Bool := fun i => if h : i.val < j then α ⟨i.val, h⟩ else false
  obtain ⟨g, hreach, hg_mem⟩ := reachProtoAt_isSome hC.1 hlk hr_lt hdvd x
  refine ⟨g, hg_mem, hlk, hu, hr_lt, hdvd, x, ?_, hreach⟩
  have hpre : (fun i : Fin j => x ⟨i.val, by omega⟩) = α := by
    funext i; simp [x, i.isLt]
  rw [hpre]
  exact hα

/-- Definition 4.4: the set of leaf vertices of the level-`l` BDD patch rooted at vertex `u`. -/
noncomputable def BDDpatchLeaves {k : Nat} (B : OBDD (2 ^ k)) (l u : Nat) : Finset Nat :=
  (Finset.univ : Finset (Fin (2 ^ l) → Bool)).image (fun m => walkSteps B.nodes u (2 ^ l) m)

/-- Lemma 4.5: when `u ⊲ g`, the level-`l` BDD patch rooted at `u` induces the exact same
partition of `Fin (2 ^ l) → Bool` as `evalProto l g`. -/
theorem lemma45_equiv {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} {C : CFLOBDD k Bool}
    (hB : IsQuasiReduced π B) (hC : IsCFLOBDD C)
    (heq : ∀ x, evalOBDD B x = evalWithOrder π C x)
    {l : Nat} {g : MockProto} {u : Nat} (hsim : SimRel π B C l g u) :
    ∀ m₁ m₂ : Fin (2 ^ l) → Bool,
      walkSteps B.nodes u (2 ^ l) m₁ = walkSteps B.nodes u (2 ^ l) m₂ ↔
      evalProto l g m₁ = evalProto l g m₂ := by
  rcases hsim with ⟨hlk, hu, hr_lt, hdvd, x, hu_eq, hreach⟩
  have hpart := simRel_partition_equiv hB hC heq hlk hr_lt hdvd x hreach
  intro m₁ m₂
  dsimp only at hpart
  rw [← hu_eq] at hpart
  exact hpart m₁ m₂

/-- Lemma 4.6: the level-`l` grouping simulated by an OBDD vertex `u` is unique. -/
theorem lemma46_unique {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} {C : CFLOBDD k Bool}
    (hB : IsQuasiReduced π B) (hC : IsCFLOBDD C)
    (heq : ∀ x, evalOBDD B x = evalWithOrder π C x)
    {l : Nat} {g₁ g₂ : MockProto} {u : Nat}
    (hs₁ : SimRel π B C l g₁ u) (hs₂ : SimRel π B C l g₂ u) :
    g₁ = g₂ := by
  have hpart : ∀ m₁ m₂ : Fin (2 ^ l) → Bool,
      evalProto l g₁ m₁ = evalProto l g₁ m₂ ↔ evalProto l g₂ m₁ = evalProto l g₂ m₂ := by
    intro m₁ m₂
    rw [← lemma45_equiv hB hC heq hs₁ m₁ m₂, lemma45_equiv hB hC heq hs₂ m₁ m₂]
  rcases hs₁ with ⟨hlk, _, hr_lt, hdvd, x₁, _, hreach₁⟩
  rcases hs₂ with ⟨_, _, _, _, x₂, _, hreach₂⟩
  have hv₁ := (valid_of_reachProtoAt hC.1 x₁ hreach₁).1
  have hv₂ := (valid_of_reachProtoAt hC.1 x₂ hreach₂).1
  exact (proto_canonicity hv₁ hv₂ hpart).2

/-- Helper cardinality identity: two functions out of a `Fintype` with identical equivalence
kernels have images of identical cardinality. -/
theorem card_image_eq_of_kernel_eq {A B C : Type} [Fintype A] [DecidableEq B] [DecidableEq C]
    (f : A → B) (g : A → C) (hk : ∀ a₁ a₂, f a₁ = f a₂ ↔ g a₁ = g a₂) :
    ((Finset.univ : Finset A).image f).card = ((Finset.univ : Finset A).image g).card := by
  let invF : (Finset.univ : Finset A).image f → (Finset.univ : Finset A).image g := fun ⟨b, hb⟩ =>
    let a := Classical.choose (Finset.mem_image.mp hb)
    ⟨g a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
  have hinv_inj : Function.Injective invF := by
    intro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ heq
    dsimp only [invF] at heq
    have hc1 := Classical.choose_spec (Finset.mem_image.mp hb₁)
    have hc2 := Classical.choose_spec (Finset.mem_image.mp hb₂)
    have hga : g (Classical.choose (Finset.mem_image.mp hb₁)) =
        g (Classical.choose (Finset.mem_image.mp hb₂)) := Subtype.ext_iff.mp heq
    have hfa := (hk _ _).mpr hga
    exact Subtype.ext (hc1.2.symm.trans (hfa.trans hc2.2))
  have hle1 : ((Finset.univ : Finset A).image f).card ≤
      ((Finset.univ : Finset A).image g).card := by
    simpa using Fintype.card_le_of_injective invF hinv_inj
  let invG : (Finset.univ : Finset A).image g → (Finset.univ : Finset A).image f := fun ⟨c, hc⟩ =>
    let a := Classical.choose (Finset.mem_image.mp hc)
    ⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
  have hinvG_inj : Function.Injective invG := by
    intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
    dsimp only [invG] at heq
    have hc1 := Classical.choose_spec (Finset.mem_image.mp hc₁)
    have hc2 := Classical.choose_spec (Finset.mem_image.mp hc₂)
    have hfa : f (Classical.choose (Finset.mem_image.mp hc₁)) =
        f (Classical.choose (Finset.mem_image.mp hc₂)) := Subtype.ext_iff.mp heq
    have hga := (hk _ _).mp hfa
    exact Subtype.ext (hc1.2.symm.trans (hga.trans hc2.2))
  have hle2 : ((Finset.univ : Finset A).image g).card ≤
      ((Finset.univ : Finset A).image f).card := by
    simpa using Fintype.card_le_of_injective invG hinvG_inj
  exact Nat.le_antisymm hle1 hle2

/-- Lemma 4.7: when `u ⊲ g`, the number of exit vertices of `g` equals the number of exit leaves
of `BDDpatchLeaves π B l u`. -/
theorem lemma47_vertex_eq {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} {C : CFLOBDD k Bool}
    (hB : IsQuasiReduced π B) (hC : IsCFLOBDD C)
    (heq : ∀ x, evalOBDD B x = evalWithOrder π C x)
    {l : Nat} {g : MockProto} {u : Nat} (hsim : SimRel π B C l g u) :
    (BDDpatchLeaves B l u).card = g.numExits := by
  have hker := lemma45_equiv hB hC heq hsim
  have hcard := card_image_eq_of_kernel_eq
    (fun m : Fin (2 ^ l) → Bool => walkSteps B.nodes u (2 ^ l) m)
    (fun m : Fin (2 ^ l) → Bool => evalProto l g m) hker
  change (BDDpatchLeaves B l u).card = ((Finset.univ : Finset (Fin (2 ^ l) → Bool)).image
    (evalProto l g)).card at hcard
  rw [hcard]
  rcases hsim with ⟨hlk, _, hr_lt, hdvd, x, _, hreach⟩
  have hv := (valid_of_reachProtoAt hC.1 x hreach).1
  have himg : (Finset.univ : Finset (Fin (2 ^ l) → Bool)).image (evalProto l g) =
      Finset.range g.numExits := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨m, rfl⟩; exact evalProto_lt hv m
    · intro he; exact evalProto_surjective hv e he
  rw [himg, Finset.card_range]

/-- Definition 4.8 (Node Stratification `NS(B)`): `(u, l)` belongs to `NS(B)` iff `u` is a
non-leaf vertex `< B.size` whose depth is a multiple of `2 ^ l` (`l ≤ k`). -/
def InNS {k : Nat} (π : Equiv.Perm (Fin (2 ^ k))) (B : OBDD (2 ^ k)) (u l : Nat) : Prop :=
  u < B.size ∧ l ≤ k ∧ idxRank π B.nodes u < 2 ^ k ∧ 2 ^ l ∣ idxRank π B.nodes u

/-- Level-`l` slice `NS_l(B)` as a finite set of vertex indices `< B.size`. -/
def nsLevel {k : Nat} (π : Equiv.Perm (Fin (2 ^ k))) (B : OBDD (2 ^ k)) (l : Nat) :
    Finset (Fin B.size) :=
  (Finset.univ : Finset (Fin B.size)).filter
    (fun u => decide (idxRank π B.nodes u.val < 2 ^ k ∧ 2 ^ l ∣ idxRank π B.nodes u.val))

/-- Definition 4.9: the canonical simulation mapping `Φ : NS(B) → G(C)` sending `(u, l)` to the
unique level-`l` grouping `g` with `u ⊲ g`. -/
noncomputable def phi {k : Nat} (π : Equiv.Perm (Fin (2 ^ k))) (B : OBDD (2 ^ k))
    (C : CFLOBDD k Bool) (u l : Nat) : MockProto :=
  open Classical in
  if h : ∃ g : MockProto, SimRel π B C l g u then Classical.choose h else .dc

/-- If `SimRel π B C l g u`, then `phi π B C u l = g`. -/
theorem phi_eq_of_simRel {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} {C : CFLOBDD k Bool}
    (hB : IsQuasiReduced π B) (hC : IsCFLOBDD C)
    (heq : ∀ x, evalOBDD B x = evalWithOrder π C x)
    {u l : Nat} {g : MockProto} (hsim : SimRel π B C l g u) :
    phi π B C u l = g := by
  unfold phi
  have hex : ∃ g' : MockProto, SimRel π B C l g' u := ⟨g, hsim⟩
  simp only [hex, ↓reduceDIte]
  exact lemma46_unique hB hC heq (Classical.choose_spec hex) hsim

/-- For any `(u, l) ∈ NS(B)`, `phi π B C u l` simulates `u` and belongs to `collectSubProtos k C.proto l`. -/
theorem phi_spec {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} {C : CFLOBDD k Bool}
    (hB : IsQuasiReduced π B) (hC : IsCFLOBDD C)
    {u l : Nat} (hns : InNS π B u l) :
    SimRel π B C l (phi π B C u l) u ∧ phi π B C u l ∈ collectSubProtos k C.proto l := by
  rcases hns with ⟨hu, hlk, hr_lt, hdvd⟩
  obtain ⟨g, hg_mem, hsim⟩ := thm43b_surj hB hC hlk hu hr_lt hdvd
  have hex : ∃ g' : MockProto, SimRel π B C l g' u := ⟨g, hsim⟩
  unfold phi
  simp only [hex, ↓reduceDIte]
  have hch := Classical.choose_spec hex
  have hch_mem : Classical.choose hex ∈ collectSubProtos k C.proto l := by
    rcases hch with ⟨_, _, _, _, x, _, hreach⟩
    exact mem_collectSubProtos_of_reachProtoAt k C.proto l _ x _ hreach
  exact ⟨hch, hch_mem⟩

/-- Theorem 4.10: `Φ` maps `NS(B)` surjectively onto every level-`l` grouping of `C`. -/
theorem thm410_phi_onto {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} {C : CFLOBDD k Bool}
    (hB : IsQuasiReduced π B) (hC : IsCFLOBDD C)
    (heq : ∀ x, evalOBDD B x = evalWithOrder π C x)
    {l : Nat} (hlk : l ≤ k) {g : MockProto} (hg : g ∈ collectSubProtos k C.proto l) :
    ∃ u : Nat, InNS π B u l ∧ phi π B C u l = g := by
  obtain ⟨u, hsim⟩ := thm43a_surj hB hC hlk hg
  refine ⟨u, ⟨hsim.2.1, hsim.1, hsim.2.2.1, hsim.2.2.2.1⟩, phi_eq_of_simRel hB hC heq hsim⟩

/-- Corollary 4.11 (level locality): for every level `l ≤ k`, the number of unique level-`l`
groupings in `C` is at most `(nsLevel π B l).card ≤ B.size`. -/
theorem cor411_level_locality {k : Nat} {π : Equiv.Perm (Fin (2 ^ k))}
    {B : OBDD (2 ^ k)} {C : CFLOBDD k Bool}
    (hB : IsQuasiReduced π B) (hC : IsCFLOBDD C)
    (heq : ∀ x, evalOBDD B x = evalWithOrder π C x)
    {l : Nat} (hlk : l ≤ k) :
    (collectSubProtos k C.proto l).length ≤ (nsLevel π B l).card ∧
    (nsLevel π B l).card ≤ B.size := by
  have hle_ns : (collectSubProtos k C.proto l).length ≤ (nsLevel π B l).card := by
    have hnd := collectSubProtos_nodup k C.proto l
    rw [← List.toFinset_card_of_nodup hnd]
    have hsub : (collectSubProtos k C.proto l).toFinset ⊆
        (nsLevel π B l).image (fun u : Fin B.size => phi π B C u.val l) := by
      intro g hg
      rw [List.mem_toFinset] at hg
      obtain ⟨u, ⟨hu, _, hr_lt, hdvd⟩, hphi⟩ := thm410_phi_onto hB hC heq hlk hg
      refine Finset.mem_image.mpr ⟨⟨u, hu⟩, ?_, hphi⟩
      simp [nsLevel, hr_lt, hdvd]
    exact Nat.le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hle_size : (nsLevel π B l).card ≤ B.size := by
    calc (nsLevel π B l).card
        ≤ (Finset.univ : Finset (Fin B.size)).card := Finset.card_filter_le _ _
      _ = B.size := Fintype.card_fin B.size
  exact ⟨hle_ns, hle_size⟩

end ZhiR24CanonicityAndQuasiOBDD
end PNP
