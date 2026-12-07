/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LeivantMarionTieredPSpaceBridge
import PNP.LeivantTieredWordRecFPEquiv
import PNP.SATTimeSpaceTradeoff

/-!
# Tier-1 `RProg 12` Compiler Infrastructure (`PNP.LeivantMarionTieredPSpaceTier1`)

This module provides the 12-register `RProg 12` stack/frame compiler `compileTier1` for
predicative `TieredWordProg Γ r` terms together with shared register/frame primitives
(`popPushN`, `fetchFrameR`, `pushArgsList`) consumed by `PNP.LeivantMarionTieredPSpace`.
-/

set_option autoImplicit false

namespace PNP.LeivantMarionTieredPSpaceTier1

open PNP.BellantoniCookSafeRecCore (Word)
open PNP.BinaryMachine hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.LeivantTieredWordRecCore
open PNP.LeivantTieredWordRecFPEquiv
open PNP.SATTimeSpaceTradeoff hiding Word

/-- Monotonicity of `c * (x + 1) ^ d` in degree `d`. -/
theorem pspace_poly_mono_deg {c d1 d2 x : Nat} (hd : d1 ≤ d2) :
    c * (x + 1) ^ d1 ≤ c * (x + 1) ^ d2 :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos x) hd)

/-- Additive word-length sum `∑_{i < m} (v i).length` across `v : Fin m → Word`. -/
def sumWordVec : ∀ {m : Nat}, (Fin m → Word) → Nat
  | 0, _ => 0
  | _ + 1, v => (v 0).length + sumWordVec (fun i => v i.succ)

/-- Maximum bit-length across a finite vector of words (`0` when `n = 0`). -/
def maxWordVec : ∀ {n : Nat}, (Fin n → Word) → Nat
  | 0, _ => 0
  | _ + 1, v => max (v 0).length (maxWordVec (fun i => v i.succ))

/-- Left-fold additive shift identity for natural-valued list maps. -/
theorem pspace_foldl_add_eq {α : Type} (l : List α) (g : α → Nat) (a : Nat) :
    l.foldl (fun acc x => acc + g x) a = a + l.foldl (fun acc x => acc + g x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (a + g x), ih (g x)]
      omega

/-- `finRange (m + 1)` sum split isolating index `0`. -/
theorem pspace_foldl_finRange_succ_add (m : Nat) (f : Fin (m + 1) → Nat) :
    (List.finRange (m + 1)).foldl (fun acc i => acc + f i) 0 =
      f 0 + (List.finRange m).foldl (fun acc i => acc + f i.succ) 0 := by
  rw [List.finRange_succ, List.foldl_cons, Nat.zero_add, List.foldl_map]
  exact pspace_foldl_add_eq (List.finRange m) (fun i => f i.succ) (f 0)

/-- Uniform bound on `maxWordVec` from coordinatewise bounds. -/
theorem pspace_maxWordVec_le : ∀ {n : Nat} {t0 : Fin n → Word} {B : Nat},
    (∀ j : Fin n, (t0 j).length ≤ B) → maxWordVec t0 ≤ B
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, _, _, h => Nat.max_le.mpr ⟨h 0, pspace_maxWordVec_le (fun i => h i.succ)⟩

/-- Canonical `Fin 12` register wrapper opaque to `Fin.mk_zero`/`Fin.mk_one` simp rules. -/
def srIdx (n : Fin 12) : Fin 12 := n

/-- Decidable syntactic equality reduction on `srIdx` register names. -/
@[simp] theorem srIdx_eq_iff (a b : Fin 12) : srIdx a = srIdx b ↔ a.val = b.val := by
  simp [srIdx, Fin.ext_iff]

/-- Register alias for the 12-register `RProg 12` DFS/tier-1 stack machine. -/
abbrev sr0 : Fin 12 := srIdx 0
/-- Register alias for the 12-register `RProg 12` DFS/tier-1 stack machine. -/
abbrev sr1 : Fin 12 := srIdx 1
/-- Register alias for the 12-register `RProg 12` DFS/tier-1 stack machine. -/
abbrev sr2 : Fin 12 := srIdx 2
/-- Register alias for the 12-register `RProg 12` DFS/tier-1 stack machine. -/
abbrev sr3 : Fin 12 := srIdx 3
/-- Register alias for the 12-register `RProg 12` DFS/tier-1 stack machine. -/
abbrev sr4 : Fin 12 := srIdx 4
/-- Register alias for the 12-register `RProg 12` DFS/tier-1 stack machine. -/
abbrev sr5 : Fin 12 := srIdx 5
/-- Register alias for the 12-register `RProg 12` DFS/tier-1 stack machine. -/
abbrev sr6 : Fin 12 := srIdx 6
/-- Register alias for the 12-register `RProg 12` DFS/tier-1 stack machine. -/
abbrev sr7 : Fin 12 := srIdx 7
/-- Register alias for the 12-register `RProg 12` DFS/tier-1 stack machine. -/
abbrev sr8 : Fin 12 := srIdx 8
/-- Register alias for the 12-register `RProg 12` DFS/tier-1 stack machine. -/
abbrev sr9 : Fin 12 := srIdx 9
/-- Register alias for the 12-register `RProg 12` DFS/tier-1 stack machine. -/
abbrev sr10 : Fin 12 := srIdx 10
/-- Register alias for the 12-register `RProg 12` DFS/tier-1 stack machine. -/
abbrev sr11 : Fin 12 := srIdx 11

/-- Updating register `j` sets its value to `v`. -/
theorem supd_self12 (s : RState 12) (j : Fin 12) (v : Word) : supd s j v j = v := by
  simp [supd]

/-- Updating register `j` preserves every distinct register `i ≠ j`. -/
theorem supd_ne12 (s : RState 12) {i j : Fin 12} (h : i ≠ j) (v : Word) :
    supd s j v i = s i := by
  simp [supd, h]

/-- Successive updates to the same register `j` overwrite the earlier value. -/
theorem supd_idem12 (s : RState 12) (j : Fin 12) (u v : Word) :
    supd (supd s j u) j v = supd s j v := by
  funext i; by_cases h : i = j <;> simp [supd, h]

/-- Updating register `j` to its existing value leaves the state unchanged. -/
theorem supd_eq_self12 (s : RState 12) {j : Fin 12} {v : Word} (h : s j = v) :
    supd s j v = s := by
  funext i; by_cases hi : i = j <;> simp [supd, hi, h]

/-- Updates to distinct registers `i ≠ j` commute. -/
theorem supd_comm12 (s : RState 12) {i j : Fin 12} (h : i ≠ j) (u v : Word) :
    supd (supd s i u) j v = supd (supd s j v) i u := by
  funext k; by_cases ki : k = i <;> by_cases kj : k = j <;> simp [supd, ki, kj, h, h.symm]

/-- Any single register's word length is at most the total register length. -/
theorem len_le_rtotalLen12 (s : RState 12) (j : Fin 12) :
    (s j).length ≤ rtotalLen s := by
  have h := totalLen_supd s j []
  simp only [List.length_nil, Nat.add_zero] at h
  unfold rtotalLen
  omega

/-- Exact length accounting under single-register update `supd s j w`. -/
theorem rtotalLen_supd_eq (s : RState 12) (j : Fin 12) (w : Word) :
    rtotalLen (supd s j w) + (s j).length = rtotalLen s + w.length :=
  totalLen_supd s j w

/-- Upper bound on `rtotalLen (supd s j w)` after a single-register update. -/
theorem rtotalLen_supd_le (s : RState 12) (j : Fin 12) (w : Word) :
    rtotalLen (supd s j w) ≤ rtotalLen s + w.length := by
  have h := totalLen_supd s j w
  unfold rtotalLen
  omega

/-- Clearing register `j` never increases total register length. -/
theorem rtotalLen_supd_clear (s : RState 12) (j : Fin 12) :
    rtotalLen (supd s j []) ≤ rtotalLen s := by
  have h := totalLen_supd s j []
  simp only [List.length_nil, Nat.add_zero] at h
  unfold rtotalLen
  omega

/-- Concatenates prefix-free `encWord` frames across a list of words. -/
def encWordList : List Word → Word
  | [] => []
  | w :: ws => encWord w ++ encWordList ws

/-- Maximum bit-length among words in a list (`0` when empty). -/
def maxWordList : List Word → Nat
  | [] => 0
  | w :: ws => max w.length (maxWordList ws)

/-- Frame encoding of `[]` is `[]`. -/
theorem encWordList_nil : encWordList [] = [] := rfl

/-- Frame encoding of `w :: ws` prepends `encWord w`. -/
theorem encWordList_cons (w : Word) (ws : List Word) :
    encWordList (w :: ws) = encWord w ++ encWordList ws := rfl

/-- `encWordList` distributes over list concatenation. -/
theorem encWordList_append (xs ys : List Word) :
    encWordList (xs ++ ys) = encWordList xs ++ encWordList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, encWordList_cons, ih, List.append_assoc]

/-- `maxWordList` of `xs ++ ys` is the maximum of the two halves. -/
theorem maxWordList_append (xs ys : List Word) :
    maxWordList (xs ++ ys) = max (maxWordList xs) (maxWordList ys) := by
  induction xs with
  | nil => simp [maxWordList]
  | cons x xs ih => simp only [List.cons_append, maxWordList, ih, Nat.max_assoc]

/-- List reversal preserves `maxWordList`. -/
theorem maxWordList_reverse (xs : List Word) :
    maxWordList xs.reverse = maxWordList xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.reverse_cons, maxWordList_append, maxWordList, ih, Nat.max_comm]
      omega

/-- Length of `encWordList xs` in terms of `maxWordList xs` and `xs.length`. -/
theorem encWordList_length_le :
    ∀ xs : List Word, (encWordList xs).length ≤ xs.length * (2 * maxWordList xs + 1)
  | [] => Nat.zero_le _
  | x :: xs => by
      have ih := encWordList_length_le xs
      simp only [encWordList_cons, List.length_append, encWord_len, List.length_cons, maxWordList]
      have hx : x.length ≤ max x.length (maxWordList xs) := Nat.le_max_left _ _
      have hxs : maxWordList xs ≤ max x.length (maxWordList xs) := Nat.le_max_right _ _
      have hm : xs.length * (2 * maxWordList xs + 1) ≤
          xs.length * (2 * max x.length (maxWordList xs) + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hmul : (xs.length + 1) * (2 * max x.length (maxWordList xs) + 1) =
          xs.length * (2 * max x.length (maxWordList xs) + 1) +
            (2 * max x.length (maxWordList xs) + 1) := by ring
      omega

/-- Every indexed entry of `xs` has bit-length at most `maxWordList xs`. -/
theorem getElem_le_maxWordList :
    ∀ (xs : List Word) (j : Nat) (hj : j < xs.length), xs[j].length ≤ maxWordList xs
  | _ :: _, 0, _ => Nat.le_max_left _ _
  | _ :: xs, j + 1, hj =>
      le_trans (getElem_le_maxWordList xs j (Nat.lt_of_succ_lt_succ hj)) (Nat.le_max_right _ _)

/-- Concatenates prefix-free `encWord` frames across a finite vector `Fin k → Word`. -/
def encWordVec {k : Nat} (v : Fin k → Word) : Word :=
  encWordList (List.ofFn v)

/-- Frame encoding of the empty vector `Fin.elim0` is `[]`. -/
theorem encWordVec_elim0 : encWordVec Fin.elim0 = [] := by
  simp [encWordVec, encWordList]

/-- Frame encoding of `Fin.cons w v` prepends `encWord w`. -/
theorem encWordVec_cons {k : Nat} (w : Word) (v : Fin k → Word) :
    encWordVec (Fin.cons w v) = encWord w ++ encWordVec v := by
  simp only [encWordVec, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, encWordList_cons]

/-- `maxWordList (List.ofFn v)` matches `maxWordVec v`. -/
theorem maxWordList_ofFn :
    ∀ {k : Nat} (v : Fin k → Word), maxWordList (List.ofFn v) = maxWordVec v
  | 0, _ => rfl
  | _ + 1, v => by
      simp only [List.ofFn_succ, maxWordList, maxWordVec]
      rw [maxWordList_ofFn (fun i => v i.succ)]

/-- Element lookup on `List.ofFn v` recovers `v j`. -/
theorem list_ofFn_getElem {k : Nat} (v : Fin k → Word) (j : Fin k) :
    let l := List.ofFn v
    l[j.val]'(by simp [l]) = v j := by
  simp

/-- Output state obtained by writing `w` into register `sr0`. -/
def outState12 (s : RState 12) (w : Word) : RState 12 := supd s sr0 w

/-- Scratch registers `sr0, sr1, sr2, sr3, sr4, sr11` are all empty. -/
def CleanScratch12 (s : RState 12) : Prop :=
  s sr0 = [] ∧ s sr1 = [] ∧ s sr2 = [] ∧ s sr3 = [] ∧ s sr4 = [] ∧ s sr11 = []

private def CleanTier1State (s : RState 12) : Prop := CleanScratch12 s

/-- Clean scratch registers plus empty tier-1 scratch register `sr5`. -/
def CleanSubstState (s : RState 12) : Prop := CleanScratch12 s ∧ s sr5 = []

/-- Cleaning `sr0` on `outState12 s w` recovers `CleanScratch12`. -/
theorem cleanScratch12_out (s : RState 12) (h : CleanScratch12 s) :
    CleanScratch12 (supd s sr0 []) := by
  rw [supd_eq_self12 s h.1]; exact h

/-- Total register length of `outState12 s w` when `s sr0 = []`. -/
theorem rtotalLen_outState12 (s : RState 12) (h0 : s sr0 = []) (w : Word) :
    rtotalLen (outState12 s w) = rtotalLen s + w.length := by
  have h := rtotalLen_supd_eq s sr0 w
  rw [h0, List.length_nil, Nat.add_zero] at h
  exact h

/-- Moves `k` encoded frames from `src` onto `dst` using scratch `tmp`. -/
def popPushN (src dst tmp : Fin 12) : Nat → RProg 12
  | 0 => .nop
  | k + 1 => .seq (.popFrame src tmp .nop (.pushFrame tmp dst)) (popPushN src dst tmp k)

/-- Exact operational and energy specification of `popPushN`. -/
theorem popPushN_run {src dst tmp : Fin 12} (hsd : src ≠ dst) (hst : src ≠ tmp)
    (hdt : dst ≠ tmp) :
    ∀ (xs : List Word) (remSrc : Word) (ys : List Word) (remDst : Word) (s : RState 12),
      s src = encWordList xs ++ remSrc →
      s dst = encWordList ys ++ remDst →
      ∃ tmpW : Word, tmpW.length ≤ max (s tmp).length (maxWordList xs) ∧
        RRun (popPushN src dst tmp xs.length) s
          (supd (supd (supd s src remSrc) dst (encWordList (xs.reverse ++ ys) ++ remDst)) tmp tmpW)
          (2 * xs.length)
          (rtotalLen (supd s tmp []) + 4 * max (s tmp).length (maxWordList xs) + 1) := by
  intro xs
  induction xs with
  | nil =>
      intro remSrc ys remDst s hsrc hdst
      refine ⟨s tmp, Nat.le_max_left _ _, ?_⟩
      simp only [encWordList_nil, List.nil_append] at hsrc
      simp only [popPushN, List.length_nil, List.reverse_nil, List.nil_append, Nat.mul_zero]
      rw [supd_eq_self12 _ hsrc, supd_eq_self12 _ hdst, supd_eq_self12 _ rfl]
      have hlen := rtotalLen_supd_eq s tmp []
      simp only [List.length_nil, Nat.add_zero] at hlen
      have hmon : rtotalLen s ≤
          rtotalLen (supd s tmp []) + 4 * max (s tmp).length (maxWordList []) + 1 := by
        unfold rtotalLen at hlen ⊢
        omega
      exact (RRun.nop s).mono le_rfl hmon
  | cons x xs ih =>
      intro remSrc ys remDst s hsrc hdst
      have hsrc' : s src = encWord x ++ (encWordList xs ++ remSrc) := by
        simpa only [encWordList_cons, List.append_assoc] using hsrc
      let s1 := supd (supd s src (encWordList xs ++ remSrc)) tmp x
      have hs1_tmp : s1 tmp = x := supd_self12 _ _ _
      have hpf : RRun (.popFrame src tmp .nop (.pushFrame tmp dst)) s
          (supd s1 dst (encWord x ++ s1 dst)) 2
          (max (rtotalLen s) (rtotalLen s1 + 2 * x.length + 1)) := by
        refine RRun.popFrameOk hst hsrc' ?_
        have hpush := RRun.pushFrame hdt.symm s1
        rw [hs1_tmp] at hpush
        exact hpush
      have hs1_dst : s1 dst = encWordList ys ++ remDst := by
        have h0 : s1 dst = s dst := by
          dsimp only [s1]
          rw [supd_ne12 _ hdt, supd_ne12 _ hsd.symm]
        rw [h0, hdst]
      have hs1_dst' : supd s1 dst (encWord x ++ s1 dst) =
          supd (supd (supd s src (encWordList xs ++ remSrc)) dst
            (encWordList (x :: ys) ++ remDst)) tmp x := by
        dsimp only [s1]
        have hd0 : (supd (supd s src (encWordList xs ++ remSrc)) tmp x) dst = s dst := by
          rw [supd_ne12 _ hdt, supd_ne12 _ hsd.symm]
        rw [hd0, hdst]
        have heq : encWord x ++ (encWordList ys ++ remDst) = encWordList (x :: ys) ++ remDst := by
          simp only [encWordList_cons, List.append_assoc]
        rw [heq, supd_comm12 _ hdt.symm]
      let s0 := supd s src (encWordList xs ++ remSrc)
      let sMid := supd (supd s0 dst (encWordList (x :: ys) ++ remDst)) tmp x
      have hMid_src : sMid src = encWordList xs ++ remSrc := by
        dsimp only [sMid, s0]
        rw [supd_ne12 _ hst, supd_ne12 _ hsd, supd_self12]
      have hMid_dst : sMid dst = encWordList (x :: ys) ++ remDst := by
        dsimp only [sMid]
        rw [supd_ne12 _ hdt, supd_self12]
      have hMid_tmp : sMid tmp = x := supd_self12 _ _ _
      obtain ⟨tmpW, htmpW, hrest⟩ := ih remSrc (x :: ys) remDst sMid hMid_src hMid_dst
      have hs0_len : rtotalLen s0 + (2 * x.length + 1) = rtotalLen s := by
        have ha := rtotalLen_supd_eq s src (encWordList xs ++ remSrc)
        change rtotalLen s0 + (s src).length = rtotalLen s + (encWordList xs ++ remSrc).length at ha
        rw [hsrc'] at ha
        simp only [List.length_append, encWord_len] at ha
        unfold rtotalLen at *; omega
      have hs_base : rtotalLen s = rtotalLen (supd s tmp []) + (s tmp).length := by
        have h := rtotalLen_supd_eq s tmp []
        simp only [List.length_nil, Nat.add_zero] at h
        exact h.symm
      have hst_len : rtotalLen s1 ≤ rtotalLen (supd s tmp []) + x.length := by
        have hb := rtotalLen_supd_eq s0 tmp x
        change rtotalLen s1 + (s0 tmp).length = rtotalLen s0 + x.length at hb
        have h0tmp : s0 tmp = s tmp := by
          dsimp only [s0]; exact supd_ne12 s hst.symm _
        rw [h0tmp] at hb
        unfold rtotalLen at *; omega
      have hMid_base : rtotalLen (supd sMid tmp []) = rtotalLen (supd s tmp []) := by
        let s01 := supd s0 dst (encWordList (x :: ys) ++ remDst)
        have hs01_len : totalLen s01 = totalLen s0 + 2 * x.length + 1 := by
          have h := rtotalLen_supd_eq s0 dst (encWordList (x :: ys) ++ remDst)
          change totalLen s01 + (s0 dst).length = totalLen s0 + (encWordList (x :: ys) ++ remDst).length at h
          have h0dst : s0 dst = s dst := by dsimp only [s0]; exact supd_ne12 s hsd.symm _
          rw [h0dst, hdst] at h
          simp only [encWordList_cons, List.length_append, encWord_len] at h
          omega
        have hsMid_eq : totalLen sMid + (s tmp).length = totalLen s01 + x.length := by
          have h := rtotalLen_supd_eq s01 tmp x
          change totalLen sMid + (s01 tmp).length = totalLen s01 + x.length at h
          have h1tmp : s01 tmp = s tmp := by
            dsimp only [s01]; rw [supd_ne12 _ hdt.symm]; dsimp only [s0]; exact supd_ne12 s hst.symm _
          rw [h1tmp] at h
          exact h
        have hmb := rtotalLen_supd_eq sMid tmp []
        rw [hMid_tmp, List.length_nil, Nat.add_zero] at hmb
        unfold rtotalLen at *
        omega
      have hstate : supd (supd (supd sMid src remSrc) dst
          (encWordList (xs.reverse ++ (x :: ys)) ++ remDst)) tmp tmpW =
          supd (supd (supd s src remSrc) dst
            (encWordList ((x :: xs).reverse ++ ys) ++ remDst)) tmp tmpW := by
        have hrev : xs.reverse ++ (x :: ys) = (x :: xs).reverse ++ ys := by
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        rw [hrev]
        funext i
        by_cases hit : i = tmp
        · subst hit; simp [supd]
        · by_cases hid : i = dst
          · subst hid; simp [supd, hit]
          · by_cases his : i = src
            · subst his; simp [supd, hit, hid]
            · simp [supd, hit, hid, his, sMid, s0]
      rw [hMid_tmp] at hrest
      rw [hstate] at hrest
      have hmid_eq : sMid = supd s1 dst (encWord x ++ s1 dst) := hs1_dst'.symm
      rw [hmid_eq] at hrest
      refine ⟨tmpW, ?_, ?_⟩
      · rw [hMid_tmp] at htmpW
        simp only [maxWordList]
        omega
      · simp only [popPushN, List.length_cons]
        have hx1 : x.length ≤ max (s tmp).length (max x.length (maxWordList xs)) :=
          le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have hst1 : (s tmp).length ≤ max (s tmp).length (max x.length (maxWordList xs)) :=
          Nat.le_max_left _ _
        have hm1 : max x.length (maxWordList xs) ≤
            max (s tmp).length (max x.length (maxWordList xs)) := Nat.le_max_right _ _
        have hM1 : rtotalLen s ≤
            rtotalLen (supd s tmp []) + 4 * max (s tmp).length (max x.length (maxWordList xs)) + 1 := by
          unfold rtotalLen at hs_base ⊢; omega
        have hM2 : rtotalLen s1 + 2 * x.length + 1 ≤
            rtotalLen (supd s tmp []) + 4 * max (s tmp).length (max x.length (maxWordList xs)) + 1 := by
          unfold rtotalLen at hst_len ⊢; omega
        have hM3 : rtotalLen (supd sMid tmp []) + 4 * max x.length (maxWordList xs) + 1 ≤
            rtotalLen (supd s tmp []) + 4 * max (s tmp).length (max x.length (maxWordList xs)) + 1 := by
          unfold rtotalLen at hMid_base ⊢; omega
        rw [hmid_eq] at hM3
        refine (hpf.seq hrest).mono (by omega) ?_
        simp only [Nat.max_le, maxWordList]
        exact ⟨⟨hM1, hM2⟩, hM3⟩

/-- Reads the `j`-th encoded frame from `rEnv` into `sr0`, restoring `rEnv`. -/
def fetchFrameR (rEnv : Fin 12) (j : Nat) : RProg 12 :=
  (popPushN rEnv sr1 sr2 j).seq
    (.seq (.popFrame rEnv sr0 .nop (.seq (.copyTo sr0 sr2) (.pushFrame sr2 rEnv)))
      (.seq (popPushN sr1 rEnv sr2 j) (.seq (.clear sr1) (.clear sr2))))

private theorem list_split_at {α : Type} :
    ∀ (xs : List α) (j : Nat) (hj : j < xs.length),
      xs = xs.take j ++ xs[j] :: xs.drop (j + 1)
  | x :: xs, 0, _ => rfl
  | x :: xs, j + 1, hj => by
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
      exact congrArg (x :: ·) (list_split_at xs j (Nat.lt_of_succ_lt_succ hj))

private theorem encWordList_rev_length (xs : List Word) :
    (encWordList xs.reverse).length = (encWordList xs).length := by
  have h : ∀ l : List Word, (encWordList l).length =
      (l.map fun z => 2 * z.length + 1).sum := by
    intro l; induction l with
    | nil => rfl
    | cons z zs ih => simp [encWordList_cons, encWord_len, ih]
  rw [h, h, List.map_reverse, List.sum_reverse]

/-- Exact operational and energy specification of `fetchFrameR`. -/
theorem fetchFrameR_run {rEnv : Fin 12} (h50 : rEnv ≠ sr0) (h51 : rEnv ≠ sr1)
    (h52 : rEnv ≠ sr2) (xs : List Word) (remEnv : Word) (j : Nat) (hj : j < xs.length)
    (s : RState 12) (hsEnv : s rEnv = encWordList xs ++ remEnv)
    (h0 : s sr0 = []) (h1 : s sr1 = []) (h2 : s sr2 = []) :
    RRun (fetchFrameR rEnv j) s (outState12 s xs[j]) (4 * j + 5)
      (rtotalLen s + 5 * maxWordList xs + 6) := by
  let pre := xs.take j
  let w := xs[j]
  let suf := xs.drop (j + 1)
  have hpre_len : pre.length = j := List.length_take_of_le (Nat.le_of_lt hj)
  have hsplit : xs = pre ++ w :: suf := list_split_at xs j hj
  have hpre_max : maxWordList pre ≤ maxWordList xs := by
    have heq := congrArg maxWordList hsplit
    rw [maxWordList_append] at heq
    omega
  have hw_len : w.length ≤ maxWordList xs := getElem_le_maxWordList xs j hj
  have hsrc1 : s rEnv = encWordList pre ++ (encWord w ++ (encWordList suf ++ remEnv)) := by
    rw [hsEnv, hsplit, encWordList_append, encWordList_cons, List.append_assoc, List.append_assoc]
  have hdst1 : s sr1 = encWordList [] ++ [] := by rw [h1]; rfl
  obtain ⟨tmpW1, htmp1, hp1⟩ := popPushN_run h51 h52 (by decide) pre
    (encWord w ++ (encWordList suf ++ remEnv)) [] [] s hsrc1 hdst1
  rw [hpre_len, h2, List.length_nil, Nat.zero_max] at hp1
  have hp1_base : rtotalLen (supd s sr2 []) = rtotalLen s := by
    have h := rtotalLen_supd_eq s sr2 []; rw [h2, List.length_nil, Nat.add_zero] at h; exact h
  rw [hp1_base] at hp1
  rw [h2, List.length_nil, Nat.zero_max] at htmp1
  let s1a := supd s rEnv (encWord w ++ (encWordList suf ++ remEnv))
  let s1b := supd s1a sr1 (encWordList (pre.reverse ++ []))
  let s1 := supd s1b sr2 tmpW1
  have hs1_eq : rtotalLen s1 = rtotalLen s + tmpW1.length := by
    have h1a := rtotalLen_supd_eq s rEnv (encWord w ++ (encWordList suf ++ remEnv))
    have h1b := rtotalLen_supd_eq s1a sr1 (encWordList (pre.reverse ++ []))
    have h1c := rtotalLen_supd_eq s1b sr2 tmpW1
    change rtotalLen s1a + (s rEnv).length = rtotalLen s + (encWord w ++ (encWordList suf ++ remEnv)).length at h1a
    change rtotalLen s1b + (s1a sr1).length = rtotalLen s1a + (encWordList (pre.reverse ++ [])).length at h1b
    change rtotalLen s1 + (s1b sr2).length = rtotalLen s1b + tmpW1.length at h1c
    have h1a_1 : s1a sr1 = [] := by dsimp only [s1a]; rw [supd_ne12 _ h51.symm, h1]
    have h1b_2 : s1b sr2 = [] := by
      dsimp only [s1b, s1a]; rw [supd_ne12 _ (by decide), supd_ne12 _ h52.symm, h2]
    have hs_len_eq : (s rEnv).length = (encWordList pre).length +
        (encWord w ++ (encWordList suf ++ remEnv)).length := by
      rw [hsEnv, hsplit, encWordList_append, encWordList_cons, List.append_assoc, List.append_assoc,
        List.length_append]
    have hrev_len : (encWordList (pre.reverse ++ [])).length = (encWordList pre).length := by
      rw [List.append_nil]
      exact encWordList_rev_length pre
    rw [h1a_1, List.length_nil, Nat.add_zero, hrev_len] at h1b
    rw [h1b_2, List.length_nil, Nat.add_zero] at h1c
    rw [hs_len_eq] at h1a
    unfold rtotalLen at *
    omega
  have hs1_len : rtotalLen s1 ≤ rtotalLen s + maxWordList xs := by
    rw [hs1_eq]; exact Nat.add_le_add_left (by omega) _
  have hs1_env : s1 rEnv = encWord w ++ (encWordList suf ++ remEnv) := by
    dsimp only [s1, s1b, s1a]
    rw [supd_ne12 _ h52, supd_ne12 _ h51, supd_self12]
  have hs1_0 : s1 sr0 = [] := by
    dsimp only [s1, s1b, s1a]
    rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ h50.symm, h0]
  let s2 := supd (supd s1 rEnv (encWordList suf ++ remEnv)) sr0 w
  let s3 := supd s2 sr2 w
  let s4 := supd s3 rEnv (encWord w ++ s3 rEnv)
  have hmid : RRun (.popFrame rEnv sr0 .nop (.seq (.copyTo sr0 sr2) (.pushFrame sr2 rEnv)))
      s1 s4 3 (rtotalLen s1 + 2 * maxWordList xs + 1) := by
    have hc := RRun.copyTo (by decide : sr0 ≠ sr2) s2
    have hs2_0 : s2 sr0 = w := supd_self12 _ _ _
    rw [hs2_0] at hc
    have hp := RRun.pushFrame h52.symm s3
    have hs3_2 : s3 sr2 = w := supd_self12 _ _ _
    rw [hs3_2] at hp
    have hstep := RRun.popFrameOk (pE := .nop) h50 hs1_env (hc.seq hp)
    refine hstep.mono le_rfl ?_
    have hs2_len : rtotalLen s2 + w.length + 1 = rtotalLen s1 := by
      let s2a := supd s1 rEnv (encWordList suf ++ remEnv)
      have ha := rtotalLen_supd_eq s1 rEnv (encWordList suf ++ remEnv)
      have hb := rtotalLen_supd_eq s2a sr0 w
      change rtotalLen s2a + (s1 rEnv).length = rtotalLen s1 + (encWordList suf ++ remEnv).length at ha
      change rtotalLen s2 + (s2a sr0).length = rtotalLen s2a + w.length at hb
      have h2a0 : s2a sr0 = [] := by dsimp only [s2a]; rw [supd_ne12 _ h50.symm, hs1_0]
      rw [h2a0, List.length_nil, Nat.add_zero] at hb
      rw [hs1_env] at ha
      simp only [List.length_append, encWord_len] at ha
      unfold rtotalLen at *; omega
    have hs3_len : rtotalLen s3 ≤ rtotalLen s2 + w.length := by
      have ha := rtotalLen_supd_eq s2 sr2 w
      change rtotalLen s3 + (s2 sr2).length = rtotalLen s2 + w.length at ha
      unfold rtotalLen at *; omega
    simp only [Nat.max_le]
    unfold rtotalLen at hs2_len hs3_len ⊢
    omega
  have hs4_sr2 : s4 sr2 = w := by
    dsimp only [s4, s3]; rw [supd_ne12 _ h52.symm, supd_self12]
  have hs4_sr1 : s4 sr1 = encWordList pre.reverse ++ [] := by
    dsimp only [s4, s3, s2, s1, s1b]
    rw [supd_ne12 _ h51.symm, supd_ne12 _ (by decide), supd_ne12 _ (by decide),
      supd_ne12 _ h51.symm, supd_ne12 _ (by decide), supd_self12]
    exact congrArg encWordList (List.append_nil _) |>.trans (List.append_nil _).symm
  have hs4_rEnv : s4 rEnv = encWordList [] ++ (encWord w ++ (encWordList suf ++ remEnv)) := by
    have h3env : s3 rEnv = encWordList suf ++ remEnv := by
      dsimp only [s3, s2]; rw [supd_ne12 _ h52, supd_ne12 _ h50, supd_self12]
    change (supd s3 rEnv (encWord w ++ s3 rEnv)) rEnv = _
    rw [supd_self12, h3env]
    rfl
  obtain ⟨tmpW2, htmp2, hp2⟩ := popPushN_run h51.symm (by decide) h52 pre.reverse [] []
    (encWord w ++ (encWordList suf ++ remEnv)) s4 hs4_sr1 hs4_rEnv
  rw [List.length_reverse, hpre_len, maxWordList_reverse, hs4_sr2, List.reverse_reverse,
    List.append_nil] at hp2
  have hs4_eq : rtotalLen s4 = rtotalLen s + 2 * w.length := by
    let s2a := supd s1 rEnv (encWordList suf ++ remEnv)
    have h1a := rtotalLen_supd_eq s1 rEnv (encWordList suf ++ remEnv)
    have h1b := rtotalLen_supd_eq s2a sr0 w
    have hb := rtotalLen_supd_eq s2 sr2 w
    have ha := rtotalLen_supd_eq s3 rEnv (encWord w ++ s3 rEnv)
    have h2a0 : s2a sr0 = [] := by dsimp only [s2a]; rw [supd_ne12 _ h50.symm, hs1_0]
    have hs2_2 : s2 sr2 = tmpW1 := by
      change (supd s2a sr0 w) sr2 = _
      rw [supd_ne12 _ (by decide)]
      dsimp only [s2a]
      rw [supd_ne12 _ h52.symm]
      exact supd_self12 _ _ _
    have h3env : s3 rEnv = encWordList suf ++ remEnv := by
      dsimp only [s3, s2, s2a]; rw [supd_ne12 _ h52, supd_ne12 _ h50, supd_self12]
    change totalLen s2a + (s1 rEnv).length = totalLen s1 + (encWordList suf ++ remEnv).length at h1a
    change totalLen s2 + (s2a sr0).length = totalLen s2a + w.length at h1b
    change totalLen s3 + (s2 sr2).length = totalLen s2 + w.length at hb
    change totalLen s4 + (s3 rEnv).length = totalLen s3 + (encWord w ++ s3 rEnv).length at ha
    rw [hs1_env] at h1a
    simp only [List.length_append, encWord_len] at h1a
    rw [h2a0, List.length_nil, Nat.add_zero] at h1b
    rw [hs2_2] at hb
    rw [h3env] at ha
    simp only [List.length_append, encWord_len] at ha
    unfold rtotalLen at *
    omega
  have hp2_base : rtotalLen (supd s4 sr2 []) ≤ rtotalLen s + maxWordList xs := by
    have h4a := rtotalLen_supd_eq s4 sr2 []
    rw [hs4_sr2, List.length_nil, Nat.add_zero] at h4a
    unfold rtotalLen at *
    omega
  rw [maxWordList_reverse, hs4_sr2] at htmp2
  let s5 := supd (supd (supd s4 sr1 []) rEnv
    (encWordList pre ++ (encWord w ++ (encWordList suf ++ remEnv)))) sr2 tmpW2
  have hs4_len : rtotalLen s4 ≤ rtotalLen s + 2 * maxWordList xs := by
    unfold rtotalLen at hs4_eq ⊢; omega
  have hs5_len : rtotalLen s5 ≤ rtotalLen s + 2 * maxWordList xs := by
    have h5e : (supd s4 sr1 []) rEnv = encWord w ++ (encWordList suf ++ remEnv) := by
      rw [supd_ne12 _ h51, hs4_rEnv]; rfl
    let s5a := supd s4 sr1 []
    let s5b := supd s5a rEnv (encWordList xs ++ remEnv)
    have hc2 := rtotalLen_supd_eq s5a rEnv (encWordList xs ++ remEnv)
    have hc3 := rtotalLen_supd_eq s5b sr2 tmpW2
    change totalLen s5b + (s5a rEnv).length = totalLen s5a + (encWordList xs ++ remEnv).length at hc2
    have hs5b_2 : s5b sr2 = w := by
      dsimp only [s5b, s5a]; rw [supd_ne12 _ h52.symm, supd_ne12 _ (by decide : sr2 ≠ sr1), hs4_sr2]
    rw [hs5b_2] at hc3
    have hpre_eq : encWordList pre ++ (encWord w ++ (encWordList suf ++ remEnv)) =
        encWordList xs ++ remEnv := by
      rw [hsplit, encWordList_append, encWordList_cons, List.append_assoc, List.append_assoc]
    have hlen_xs : (encWordList xs ++ remEnv).length =
        (encWordList pre).length + (encWord w ++ (encWordList suf ++ remEnv)).length := by
      rw [← hpre_eq, List.length_append]
    have heq_len : (encWordList pre.reverse).length = (encWordList pre).length :=
      encWordList_rev_length pre
    have ha := rtotalLen_supd_eq s4 sr1 []
    change totalLen s5a + (s4 sr1).length = totalLen s4 + [].length at ha
    rw [hs4_sr1, List.append_nil, List.length_nil, Nat.add_zero] at ha
    change s5a rEnv = _ at h5e
    rw [h5e] at hc2
    have hs5_eq : s5 = supd s5b sr2 tmpW2 := by
      dsimp only [s5, s5b, s5a]; rw [hpre_eq]
    rw [hs5_eq]
    unfold rtotalLen at *
    omega
  have hcl : RRun (.seq (.clear sr1) (.clear sr2)) s5 (outState12 s w) 2 (rtotalLen s5) := by
    have hc1 := RRun.clear sr1 s5
    have hc2 := RRun.clear sr2 (supd s5 sr1 [])
    have hcl_le := rtotalLen_supd_clear s5 sr1
    have hfin : supd (supd s5 sr1 []) sr2 [] = outState12 s w := by
      have h01 : sr0 ≠ sr1 := by decide
      have h02 : sr0 ≠ sr2 := by decide
      funext i
      by_cases hi2 : i = sr2
      · subst hi2; simp [outState12, supd, h2]
      · by_cases hi1 : i = sr1
        · subst hi1; simp [outState12, supd, h1]
        · by_cases hir : i = rEnv
          · subst hir
            simp only [supd, hi2, ↓reduceIte, hi1, s5, hsEnv, hsplit, encWordList_append,
              encWordList_cons, List.append_assoc, outState12, h50]
          · by_cases hi0 : i = sr0
            · subst hi0
              simp only [supd, hi2, ↓reduceIte, hi1, s5, hir, s4, s3, s2, outState12]
            · simp [supd, hi2, hi1, hir, hi0, s5, s4, s3, s2, s1, s1b, s1a, outState12]
    rw [hfin] at hc2
    exact (hc1.seq hc2).mono le_rfl (by simp only [Nat.max_le]; exact ⟨le_rfl, hcl_le⟩)
  have hmax_p : max w.length (maxWordList pre) ≤ maxWordList xs := max_le hw_len hpre_max
  rw [List.append_nil] at hp1
  have hall := hp1.seq (hmid.seq (hp2.seq hcl))
  dsimp only [fetchFrameR]
  refine hall.mono (by omega) ?_
  simp only [Nat.max_le]
  unfold rtotalLen at hs1_len hp2_base hs4_len hs5_len ⊢
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem foldl_add_le_of_mem {α : Type} (l : List α) (g : α → Nat) :
    ∀ (init : Nat) {x : α}, x ∈ l → g x ≤ l.foldl (fun acc y => acc + g y) init := by
  induction l with
  | nil => intro _ _ hx; cases hx
  | cons y ys ih =>
      intro init x hx
      simp only [List.foldl_cons, List.mem_cons] at hx ⊢
      rcases hx with rfl | hmem
      · have hge := pspace_foldl_add_eq ys g (init + g x)
        omega
      · exact ih (init + g y) hmem

private theorem le_sumTierAll {Γ : List Nat} (ρ : TierEnv Γ) (i : Fin Γ.length) :
    (ρ i).length ≤ sumTierAll ρ := by
  unfold sumTierAll
  exact foldl_add_le_of_mem (List.finRange Γ.length) (fun x => (ρ x).length) 0 (List.mem_finRange i)

/-- Upper bound on `maxWordList (List.ofFn v)` from coordinatewise word-length bounds. -/
theorem maxWordList_ofFn_le {k : Nat} (v : Fin k → Word) {B : Nat}
    (h : ∀ j : Fin k, (v j).length ≤ B) :
    maxWordList (List.ofFn v) ≤ B := by
  rw [maxWordList_ofFn]
  exact pspace_maxWordVec_le h

/-- Evaluates a list of subprograms, pushing their outputs onto `sr10` in reverse. -/
def pushArgsList : List (RProg 12) → RProg 12
  | [] => .nop
  | p :: ps => .seq p (.seq (.pushFrame sr0 sr10) (.seq (.clear sr0) (pushArgsList ps)))

private def revSuffixes : Word → List Word
  | [] => []
  | _ :: ws => revSuffixes ws ++ [ws]

private theorem revSuffixes_length : ∀ w : Word, (revSuffixes w).length = w.length
  | [] => rfl
  | _ :: ws => by simp [revSuffixes, revSuffixes_length ws]

private theorem revSuffixes_maxWordList : ∀ w : Word, maxWordList (revSuffixes w) ≤ w.length
  | [] => Nat.zero_le _
  | _ :: ws => by
      have ih := revSuffixes_maxWordList ws
      simp only [revSuffixes, maxWordList_append, maxWordList, List.length_cons, Nat.max_le]
      omega

/-- Compiles a predicative `TieredWordProg Γ r` into an `RProg 12` program. -/
def compileTier1 : ∀ {Γ : List Nat} {r : Nat}, TieredWordProg Γ r → RProg 12
  | _, _, .nil _ _ => .nop
  | _, _, .var i _ _ => fetchFrameR sr5 i.val
  | _, _, .cons0 e => .seq (compileTier1 e) (.pushBit sr0 false)
  | _, _, .cons1 e => .seq (compileTier1 e) (.pushBit sr0 true)
  | _, _, .tail e => .seq (compileTier1 e) (.popBit sr0 .nop .nop .nop)
  | _, _, .cases scrut bNil b0 b1 =>
      .seq (compileTier1 scrut)
        (.popBit sr0 (compileTier1 bNil)
          (.seq (.clear sr0) (compileTier1 b0))
          (.seq (.clear sr0) (compileTier1 b1)))
  | _, _, .comp (Δ := Δ) h args =>
      let evalArgs := pushArgsList ((List.finRange Δ.length).map fun i => compileTier1 (args i))
      .seq (.pushFrame sr5 sr10)
        (.seq evalArgs
          (.seq (.clear sr5)
            (.seq (popPushN sr10 sr5 sr1 Δ.length)
              (.seq (.clear sr1)
                (.seq (.clear sr2)
                  (.seq (compileTier1 h)
                    (.seq (.clear sr5) (.popFrame sr10 sr5 .nop .nop))))))))
  | _, _, .lift _ e =>
      .seq (.popFrame sr5 sr1 .nop (.pushFrame sr1 sr10))
        (.seq (.clear sr1)
          (.seq (compileTier1 e)
            (.seq (.popFrame sr10 sr1 .nop (.pushFrame sr1 sr5)) (.clear sr1))))
  | _, _, .wordRec _ _ _ drv base step0 step1 =>
      let pushB (b : Bool) : RProg 12 :=
        .seq (.pushFrame sr1 sr9)
          (.seq (.pushBit sr2 b)
            (.seq (.pushFrame sr2 sr8) (.clear sr2)))
      let stepBit (b : Bool) : RProg 12 :=
        .seq (.popFrame sr9 sr3 .nop .nop)
          (.seq (.popFrame sr10 sr1 .nop .nop)
            (.seq (.pushFrame sr3 sr5)
              (.seq (.pushFrame sr1 sr5)
                (.seq (.clear sr1)
                  (.seq (.clear sr3)
                    (.seq (if b then compileTier1 step1 else compileTier1 step0)
                      (.seq (.popFrame sr5 sr1 .nop .nop)
                        (.seq (.popFrame sr5 sr1 .nop .nop)
                          (.seq (.clear sr1)
                            (.seq (.pushFrame sr0 sr10)
                              (.seq (.clear sr0) (.pushBit sr4 false))))))))))))
      let loop2Body : RProg 12 :=
        .popFrame sr8 sr2 .nop
          (.popBit sr2
            (.seq (.popFrame sr9 sr3 .nop (.clear sr3))
              (.popFrame sr10 sr0 .nop .nop))
            (stepBit false)
            (stepBit true))
      .seq (compileTier1 drv)
        (.seq (.copyTo sr0 sr1)
          (.seq (.clear sr0)
            (.seq (.pushFrame sr2 sr8)
              (.seq (.pushFrame sr2 sr9)
                (.seq (.whilePop sr1 (pushB false) (pushB true))
                  (.seq (compileTier1 base)
                    (.seq (.pushFrame sr0 sr10)
                      (.seq (.clear sr0)
                        (.seq (.pushBit sr4 false)
                          (.whilePop sr4 loop2Body loop2Body))))))))))

private theorem list_poly_bound {α : Type} {f : α → Nat}
    (hf : ∀ a : α, ∃ C D : Nat, 1 ≤ C ∧ ∀ (ρ_sum : Nat), f a ≤ C * (ρ_sum + 1) ^ D) :
    ∀ xs : List α, ∃ C D : Nat, 1 ≤ C ∧ ∀ a ∈ xs, ∀ (ρ_sum : Nat),
      f a ≤ C * (ρ_sum + 1) ^ D := by
  intro xs
  induction xs with
  | nil => exact ⟨1, 0, le_rfl, fun _ h => by cases h⟩
  | cons a as ih =>
      obtain ⟨ca, da, hca, ha⟩ := hf a
      obtain ⟨cr, dr, hcr, hr⟩ := ih
      refine ⟨ca + cr, max da dr, by omega, fun x hx ρ_sum => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · have h1 := ha ρ_sum
        have m1 : ca * (ρ_sum + 1) ^ da ≤ (ca + cr) * (ρ_sum + 1) ^ max da dr :=
          le_trans (pspace_poly_mono_deg (Nat.le_max_left _ _)) (Nat.mul_le_mul_right _ (by omega))
        omega
      · have h1 := hr x hmem ρ_sum
        have m1 : cr * (ρ_sum + 1) ^ dr ≤ (ca + cr) * (ρ_sum + 1) ^ max da dr :=
          le_trans (pspace_poly_mono_deg (Nat.le_max_right _ _)) (Nat.mul_le_mul_right _ (by omega))
        omega


/-- Exact operational and energy specification of `pushArgsList`. -/
theorem pushArgsList_run (M : Nat) (hM : 1 ≤ M) :
    ∀ (ps : List (RProg 12 × Word × Nat × Nat)) (s : RState 12),
      CleanScratch12 s →
      (∀ q ∈ ps, ∀ (t : RState 12), CleanScratch12 t →
        t sr5 = s sr5 → t sr6 = s sr6 → t sr7 = s sr7 →
        RRun q.1 t (outState12 t q.2.1) q.2.2.1 (M * rtotalLen t + q.2.2.2)) →
      RRun (pushArgsList (ps.map Prod.fst)) s
        (supd s sr10 (encWordList (ps.map fun q => q.2.1).reverse ++ s sr10))
        ((ps.map fun q => q.2.2.1 + 2).sum)
        (M * rtotalLen s + M * (ps.map fun q => 2 * q.2.1.length + 1).sum +
          (ps.map fun q => max q.2.2.2 (3 * q.2.1.length + 1)).foldl max 0) := by
  intro ps
  induction ps with
  | nil =>
      intro s _ _
      simp only [List.map_nil, pushArgsList, List.reverse_nil, encWordList_nil, List.nil_append,
        List.sum_nil, List.foldl_nil, Nat.mul_zero, Nat.add_zero]
      rw [supd_eq_self12 s rfl]
      have hlen : rtotalLen s ≤ M * rtotalLen s := Nat.le_mul_of_pos_left _ hM
      exact (RRun.nop s).mono le_rfl hlen
  | cons q ps ih =>
      intro s hclean hrun
      have hq := hrun q (by simp) s hclean rfl rfl rfl
      have hpf := RRun.pushFrame (by decide : sr0 ≠ sr10) (outState12 s q.2.1)
      have hpf0 : outState12 s q.2.1 sr0 = q.2.1 := supd_self12 _ _ _
      have hpf10 : outState12 s q.2.1 sr10 = s sr10 := supd_ne12 _ (by decide) _
      rw [hpf0, hpf10, rtotalLen_outState12 _ hclean.1] at hpf
      have hcl := RRun.clear sr0 (supd (outState12 s q.2.1) sr10 (encWord q.2.1 ++ s sr10))
      let s1 := supd s sr10 (encWord q.2.1 ++ s sr10)
      have hs1_eq : supd (supd (outState12 s q.2.1) sr10 (encWord q.2.1 ++ s sr10)) sr0 [] = s1 := by
        have h10_0 : (supd s sr10 (encWord q.2.1 ++ s sr10)) sr0 = [] := by
          rw [supd_ne12 _ (by decide), hclean.1]
        dsimp only [s1, outState12]
        rw [supd_comm12 _ (by decide : sr0 ≠ sr10), supd_idem12, supd_eq_self12 _ h10_0]
      rw [hs1_eq] at hcl
      have hs1_clean : CleanScratch12 s1 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [s1]; rw [supd_ne12 _ (by decide), hclean.1]
        · dsimp only [s1]; rw [supd_ne12 _ (by decide), hclean.2.1]
        · dsimp only [s1]; rw [supd_ne12 _ (by decide), hclean.2.2.1]
        · dsimp only [s1]; rw [supd_ne12 _ (by decide), hclean.2.2.2.1]
        · dsimp only [s1]; rw [supd_ne12 _ (by decide), hclean.2.2.2.2.1]
        · dsimp only [s1]; rw [supd_ne12 _ (by decide), hclean.2.2.2.2.2]
      have hs1_5 : s1 sr5 = s sr5 := supd_ne12 _ (by decide) _
      have hs1_6 : s1 sr6 = s sr6 := supd_ne12 _ (by decide) _
      have hs1_7 : s1 sr7 = s sr7 := supd_ne12 _ (by decide) _
      have hs1_len : rtotalLen s1 = rtotalLen s + (2 * q.2.1.length + 1) := by
        have h := rtotalLen_supd_eq s sr10 (encWord q.2.1 ++ s sr10)
        change totalLen s1 + (s sr10).length = totalLen s + (encWord q.2.1 ++ s sr10).length at h
        simp only [List.length_append, encWord_len] at h
        unfold rtotalLen at *
        omega
      have hrest := ih s1 hs1_clean (fun q' hq' t ht h5 h6 h7 =>
        hrun q' (List.mem_cons_of_mem _ hq') t ht (h5.trans hs1_5) (h6.trans hs1_6) (h7.trans hs1_7))
      have h10 : supd s1 sr10 (encWordList (ps.map (fun x => x.2.1)).reverse ++ s1 sr10) =
          supd s sr10 (encWordList ((q.2.1 :: ps.map (fun x => x.2.1)).reverse) ++ s sr10) := by
        dsimp only [s1]
        rw [supd_self12, supd_idem12, List.reverse_cons, encWordList_append, encWordList_cons,
          encWordList_nil, List.append_nil, List.append_assoc]
      rw [h10, hs1_len] at hrest
      have hcl_len : rtotalLen (supd (outState12 s q.2.1) sr10 (encWord q.2.1 ++ s sr10)) =
          rtotalLen s + 3 * q.2.1.length + 1 := by
        have h := rtotalLen_supd_eq (outState12 s q.2.1) sr10 (encWord q.2.1 ++ s sr10)
        rw [hpf10, rtotalLen_outState12 _ hclean.1] at h
        simp only [List.length_append, encWord_len] at h
        unfold rtotalLen at *
        omega
      rw [hcl_len] at hcl
      have hfold_ge : ∀ (xs : List Nat) (a b : Nat), a ≤ b →
          xs.foldl max a ≤ xs.foldl max b := by
        intro xs; induction xs with
        | nil => intro a b h; exact h
        | cons z zs ihf =>
            intro a b h; simp only [List.foldl_cons]
            exact ihf _ _ (max_le_max h le_rfl)
      have hfold_base : ∀ (xs : List Nat) (a : Nat), a ≤ xs.foldl max a := by
        intro xs; induction xs with
        | nil => intro a; exact le_rfl
        | cons z zs ihf =>
            intro a; simp only [List.foldl_cons]
            exact le_trans (Nat.le_max_left _ _) (ihf _)
      have hmax1 : max q.2.2.2 (3 * q.2.1.length + 1) ≤
          ((ps.map fun q' => max q'.2.2.2 (3 * q'.2.1.length + 1))).foldl max
            (max q.2.2.2 (3 * q.2.1.length + 1)) := hfold_base _ _
      have hmax2 : ((ps.map fun q' => max q'.2.2.2 (3 * q'.2.1.length + 1))).foldl max 0 ≤
          ((ps.map fun q' => max q'.2.2.2 (3 * q'.2.1.length + 1))).foldl max
            (max q.2.2.2 (3 * q.2.1.length + 1)) :=
        hfold_ge _ 0 _ (Nat.zero_le _)
      have hs_le_ms : rtotalLen s ≤ M * rtotalLen s := Nat.le_mul_of_pos_left _ hM
      have hmul_s1 : M * (rtotalLen s + (2 * q.2.1.length + 1)) +
          M * (ps.map fun q' => 2 * q'.2.1.length + 1).sum =
          M * rtotalLen s + M * ((2 * q.2.1.length + 1) +
            (ps.map fun q' => 2 * q'.2.1.length + 1).sum) := by
        ring
      simp only [List.map_cons, pushArgsList, List.sum_cons, List.foldl_cons, Nat.zero_max]
      refine (hq.seq (hpf.seq (hcl.seq hrest))).mono (by omega) ?_
      simp only [Nat.max_le]
      unfold rtotalLen at hs1_len hcl_len hs_le_ms hmul_s1 ⊢
      refine ⟨by omega, by omega, by omega, by omega⟩

private theorem compileTier1_loop1_run :
    ∀ (w : Word) (bitsAcc tlsAcc : List Word) (rem8 rem9 : Word) (s : RState 12),
      CleanScratch12 (supd s sr1 []) →
      s sr1 = w →
      s sr8 = encWordList bitsAcc ++ encWord [] ++ rem8 →
      s sr9 = encWordList tlsAcc ++ encWord [] ++ rem9 →
      let pushB (b : Bool) : RProg 12 :=
        .seq (.pushFrame sr1 sr9) (.seq (.pushBit sr2 b) (.seq (.pushFrame sr2 sr8) (.clear sr2)))
      let bitsFin := w.reverse.map (fun b => [b]) ++ bitsAcc
      let tlsFin := revSuffixes w ++ tlsAcc
      RRun (.whilePop sr1 (pushB false) (pushB true)) s
        (supd (supd (supd s sr1 []) sr8 (encWordList bitsFin ++ encWord [] ++ rem8))
          sr9 (encWordList tlsFin ++ encWord [] ++ rem9))
        (5 * w.length + 1)
        (rtotalLen s + 2 * (w.length + 1) * (w.length + 3)) := by
  intro w
  induction w with
  | nil =>
      intro bitsAcc tlsAcc rem8 rem9 s _ hw h8 h9
      simp only [List.reverse_nil, List.map_nil, List.nil_append, revSuffixes, List.length_nil,
        Nat.mul_zero, Nat.zero_add]
      rw [supd_eq_self12 s hw, supd_eq_self12 s h8, supd_eq_self12 s h9]
      exact (RRun.whileNil hw).mono le_rfl (by omega)
  | cons b bs ih =>
      intro bitsAcc tlsAcc rem8 rem9 s hclean hw h8 h9
      have hc0 : s sr0 = [] := by have := hclean.1; rw [supd_ne12 _ (by decide)] at this; exact this
      have hc2 : s sr2 = [] := by have := hclean.2.2.1; rw [supd_ne12 _ (by decide)] at this; exact this
      let s1 := supd s sr1 bs
      have hp9 := RRun.pushFrame (by decide : sr1 ≠ sr9) s1
      have hs1_1 : s1 sr1 = bs := supd_self12 _ _ _
      have hs1_9 : s1 sr9 = s sr9 := by dsimp only [s1]; exact supd_ne12 _ (by decide) _
      have hs1_2 : s1 sr2 = [] := by dsimp only [s1]; rw [supd_ne12 _ (by decide : sr2 ≠ sr1), hc2]
      have hs1_8 : s1 sr8 = s sr8 := by dsimp only [s1]; exact supd_ne12 _ (by decide) _
      rw [hs1_1, hs1_9] at hp9
      let s2 := supd s1 sr9 (encWord bs ++ s sr9)
      have hpb := RRun.pushBit sr2 b s2
      have hs2_2 : s2 sr2 = [] := by dsimp only [s2]; rw [supd_ne12 _ (by decide : sr2 ≠ sr9), hs1_2]
      rw [hs2_2] at hpb
      let s3 := supd s2 sr2 [b]
      have hp8 := RRun.pushFrame (by decide : sr2 ≠ sr8) s3
      have hs3_2 : s3 sr2 = [b] := supd_self12 _ _ _
      have hs3_8 : s3 sr8 = s sr8 := by
        dsimp only [s3, s2]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), hs1_8]
      rw [hs3_2, hs3_8] at hp8
      let s4 := supd s3 sr8 (encWord [b] ++ s sr8)
      have hcl := RRun.clear sr2 s4
      let sNext := supd s4 sr2 []
      have hbody : RRun (if b then
          (.seq (.pushFrame sr1 sr9) (.seq (.pushBit sr2 true) (.seq (.pushFrame sr2 sr8) (.clear sr2))))
        else (.seq (.pushFrame sr1 sr9) (.seq (.pushBit sr2 false) (.seq (.pushFrame sr2 sr8) (.clear sr2)))))
          s1 sNext 4 (rtotalLen s + 2 * bs.length + 5) := by
        have hs1_len : rtotalLen s1 ≤ rtotalLen s := by
          have h := rtotalLen_supd_eq s sr1 bs
          change totalLen s1 + (s sr1).length = totalLen s + bs.length at h
          rw [hw, List.length_cons] at h
          unfold rtotalLen at *; omega
        have hs2_len : rtotalLen s2 ≤ rtotalLen s + 2 * bs.length + 1 := by
          have h := rtotalLen_supd_eq s1 sr9 (encWord bs ++ s sr9)
          change totalLen s2 + (s1 sr9).length = totalLen s1 + (encWord bs ++ s sr9).length at h
          rw [hs1_9] at h; simp only [List.length_append, encWord_len] at h
          unfold rtotalLen at *; omega
        have hs3_len : rtotalLen s3 ≤ rtotalLen s + 2 * bs.length + 2 := by
          have h := rtotalLen_supd_eq s2 sr2 [b]
          change totalLen s3 + (s2 sr2).length = totalLen s2 + [b].length at h
          rw [hs2_2, List.length_nil, List.length_singleton] at h
          unfold rtotalLen at *; omega
        have hs4_len : rtotalLen s4 ≤ rtotalLen s + 2 * bs.length + 5 := by
          have h := rtotalLen_supd_eq s3 sr8 (encWord [b] ++ s sr8)
          change totalLen s4 + (s3 sr8).length = totalLen s3 + (encWord [b] ++ s sr8).length at h
          rw [hs3_8] at h; simp only [List.length_append, encWord_len, List.length_singleton] at h
          unfold rtotalLen at *; omega
        have hstep : RRun (.seq (.pushFrame sr1 sr9) (.seq (.pushBit sr2 b)
            (.seq (.pushFrame sr2 sr8) (.clear sr2))))
            s1 sNext 4 (rtotalLen s + 2 * bs.length + 5) := by
          refine (hp9.seq (hpb.seq (hp8.seq hcl))).mono (by omega) ?_
          have hblen : ([b] : Word).length = 1 := rfl
          simp only [Nat.max_le, hblen]
          unfold rtotalLen at *
          omega
        cases b <;> exact hstep
      have hNext_clean : CleanScratch12 (supd sNext sr1 []) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [sNext, s4, s3, s2, s1]
          rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
            supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hc0]
        · exact supd_self12 _ _ _
        · dsimp only [sNext]
          rw [supd_ne12 _ (by decide), supd_self12]
        · have := hclean.2.2.2.1; rw [supd_ne12 _ (by decide)] at this
          dsimp only [sNext, s4, s3, s2, s1]
          rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
            supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), this]
        · have := hclean.2.2.2.2.1; rw [supd_ne12 _ (by decide)] at this
          dsimp only [sNext, s4, s3, s2, s1]
          rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
            supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), this]
        · have := hclean.2.2.2.2.2; rw [supd_ne12 _ (by decide)] at this
          dsimp only [sNext, s4, s3, s2, s1]
          rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
            supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), this]
      have hNext_1 : sNext sr1 = bs := by
        dsimp only [sNext, s4, s3, s2, s1]
        rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
          supd_ne12 _ (by decide), supd_self12]
      have hNext_8 : sNext sr8 = encWordList ([b] :: bitsAcc) ++ encWord [] ++ rem8 := by
        dsimp only [sNext, s4]
        rw [supd_ne12 _ (by decide), supd_self12, h8]
        simp only [encWordList_cons, List.append_assoc]
      have hNext_9 : sNext sr9 = encWordList (bs :: tlsAcc) ++ encWord [] ++ rem9 := by
        dsimp only [sNext, s4, s3, s2]
        rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
          supd_self12, h9]
        simp only [encWordList_cons, List.append_assoc]
      have hrest := ih ([b] :: bitsAcc) (bs :: tlsAcc) rem8 rem9 sNext hNext_clean hNext_1
        hNext_8 hNext_9
      dsimp only at hrest
      have hNext_len : rtotalLen sNext ≤ rtotalLen s + 2 * bs.length + 3 := by
        have h1 := rtotalLen_supd_eq s sr1 bs
        have h2 := rtotalLen_supd_eq s1 sr9 (encWord bs ++ s sr9)
        have h3 := rtotalLen_supd_eq s2 sr2 [b]
        have h4 := rtotalLen_supd_eq s3 sr8 (encWord [b] ++ s sr8)
        have h5 := rtotalLen_supd_eq s4 sr2 []
        change totalLen s1 + (s sr1).length = totalLen s + bs.length at h1
        change totalLen s2 + (s1 sr9).length = totalLen s1 + (encWord bs ++ s sr9).length at h2
        change totalLen s3 + (s2 sr2).length = totalLen s2 + [b].length at h3
        change totalLen s4 + (s3 sr8).length = totalLen s3 + (encWord [b] ++ s sr8).length at h4
        change totalLen sNext + (s4 sr2).length = totalLen s4 + [].length at h5
        rw [hw, List.length_cons] at h1
        rw [hs1_9] at h2; rw [hs2_2] at h3; rw [hs3_8] at h4
        have hs4_2 : s4 sr2 = [b] := by
          dsimp only [s4]; rw [supd_ne12 _ (by decide : sr2 ≠ sr8), hs3_2]
        rw [hs4_2] at h5
        simp only [List.length_append, List.length_singleton, List.length_nil,
          Nat.add_zero] at h1 h2 h3 h4 h5
        rw [encWord_len] at h2 h4
        simp only [List.length_singleton] at h4
        unfold rtotalLen at *
        omega
      have hwfin : supd (supd (supd sNext sr1 []) sr8
            (encWordList (bs.reverse.map (fun c => [c]) ++ [b] :: bitsAcc) ++ encWord [] ++ rem8))
            sr9 (encWordList (revSuffixes bs ++ bs :: tlsAcc) ++ encWord [] ++ rem9) =
          supd (supd (supd s sr1 []) sr8
            (encWordList ((b :: bs).reverse.map (fun c => [c]) ++ bitsAcc) ++ encWord [] ++ rem8))
            sr9 (encWordList (revSuffixes (b :: bs) ++ tlsAcc) ++ encWord [] ++ rem9) := by
        have hb1 : bs.reverse.map (fun c => [c]) ++ [b] :: bitsAcc =
            (b :: bs).reverse.map (fun c => [c]) ++ bitsAcc := by
          simp [List.reverse_cons, List.map_append, List.append_assoc]
        have ht1 : revSuffixes bs ++ bs :: tlsAcc = revSuffixes (b :: bs) ++ tlsAcc := by
          simp [revSuffixes, List.append_assoc]
        rw [hb1, ht1]
        funext i
        by_cases hi9 : i = sr9
        · subst hi9; simp [supd]
        · by_cases hi8 : i = sr8
          · subst hi8; simp [supd, hi9]
          · by_cases hi1 : i = sr1
            · subst hi1; simp [supd, hi9, hi8]
            · by_cases hi2 : i = sr2
              · subst hi2; simp [supd, hi9, hi8, hi1, sNext, hc2]
              · simp [supd, hi9, hi8, hi1, hi2, sNext, s4, s3, s2, s1]
      rw [hwfin] at hrest
      have hwc := RRun.whileCons hw hbody hrest
      refine hwc.mono (by simp only [List.length_cons]; omega) ?_
      have hmul : 2 * ((b :: bs).length + 1) * ((b :: bs).length + 3) =
          2 * (bs.length + 1) * (bs.length + 3) + 4 * bs.length + 10 := by
        simp only [List.length_cons]; ring
      simp only [Nat.max_le]
      omega

private def evalWordRecStack {Γ : List Nat} {r0 r1 : Nat}
    (step0 step1 : TieredWordProg (r0 :: r1 :: Γ) r0)
    (ρ : TierEnv Γ) (prev : Word) : List Bool → List Word → Word
  | [], _ => prev
  | b :: bs, tl :: tls =>
      let prev' := evalTiered (if b then step1 else step0) (consTierEnv prev (consTierEnv tl ρ))
      evalWordRecStack step0 step1 ρ prev' bs tls
  | _ :: _, [] => prev

private theorem evalWordRecStack_rev {Γ : List Nat} {j r : Nat}
    (step0 step1 : TieredWordProg (r :: (j + 1) :: Γ) r)
    (ρ : TierEnv Γ) (w : Word) :
    ∀ (prev : Word) (bs : List Bool) (tls : List Word),
      bs.length = tls.length →
      evalWordRecStack step0 step1 ρ prev (w.reverse ++ bs) (revSuffixes w ++ tls) =
        evalWordRecStack step0 step1 ρ
          (PNP.BellantoniCookFPCharacterization.evalWordRec prev
            (fun tl p => evalTiered step0 (consTierEnv p (consTierEnv tl ρ)))
            (fun tl p => evalTiered step1 (consTierEnv p (consTierEnv tl ρ))) w)
          bs tls := by
  induction w with
  | nil => intro prev bs tls _; rfl
  | cons b ws ih =>
      intro prev bs tls hlen
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, revSuffixes]
      rw [ih prev (b :: bs) (ws :: tls) (by simp [hlen])]
      cases b <;> rfl

private theorem foldl_finRange_cast_eq {α : Type} {a b : Nat} (h : a = b) (f : Fin b → α) :
    (List.finRange a).map (fun i => f (Fin.cast h i)) = (List.finRange b).map f := by
  subst h; rfl

private theorem encWordList_ofFn_succ {n : Nat} (v : Fin (n + 1) → Word) :
    encWordList (List.ofFn v) = encWord (v 0) ++ encWordList (List.ofFn fun i => v i.succ) := by
  rw [List.ofFn_succ, encWordList_cons]

/-- Frame encoding of `consTierEnv w ρ` prepends `encWord w`. -/
theorem encWordVec_cons_tier {Γ : List Nat} {t : Nat} (w : Word) (ρ : TierEnv Γ) :
    encWordVec (consTierEnv (t := t) w ρ) = encWord w ++ encWordVec ρ := by
  unfold encWordVec
  have hcast : (List.ofFn (consTierEnv (t := t) w ρ)) =
      w :: List.ofFn (fun i : Fin Γ.length => ρ i) := by
    change List.ofFn (consTierEnv (t := t) w ρ) = w :: List.ofFn ρ
    rw [List.ofFn_succ]
    simp [consTierEnv]
  rw [hcast, encWordList_cons]

/-- Splitting the first frame from `encWordVec ρ` on a non-empty context `t :: Γ`. -/
theorem encWordVec_tail_tier {Γ : List Nat} {t : Nat} (ρ : TierEnv (t :: Γ)) :
    encWordVec ρ = encWord (ρ 0) ++ encWordVec (fun i : Fin Γ.length => ρ i.succ) := by
  unfold encWordVec
  exact encWordList_ofFn_succ ρ

private theorem finRange_sum_cons {t : Nat} {Γ : List Nat} (f : Fin (t :: Γ).length → Nat) :
    (List.finRange (t :: Γ).length).foldl (fun acc i => acc + f i) 0 =
      f 0 + (List.finRange Γ.length).foldl (fun acc (i : Fin Γ.length) => acc + f i.succ) 0 :=
  pspace_foldl_finRange_succ_add Γ.length (fun i : Fin (Γ.length + 1) => f i)

/-- Prepending a word adds its bit-length to `sumTierAll`. -/
theorem sumTierAll_cons_tier {Γ : List Nat} {t : Nat} (w : Word) (ρ : TierEnv Γ) :
    sumTierAll (consTierEnv (t := t) w ρ) = w.length + sumTierAll ρ := by
  unfold sumTierAll
  exact finRange_sum_cons (fun i => (consTierEnv (t := t) w ρ i).length)

/-- Dropping the head entry of a context never increases `sumTierAll`. -/
theorem sumTierAll_tail_tier {Γ : List Nat} {t : Nat} (ρ : TierEnv (t :: Γ)) :
    sumTierAll (fun i : Fin Γ.length => ρ i.succ) ≤ sumTierAll ρ := by
  unfold sumTierAll
  have h := finRange_sum_cons (fun i => (ρ i).length)
  dsimp only at h ⊢
  omega

/-- Exact bit-length formula `(encWordVec ρ).length = 2 * sumTierAll ρ + Γ.length`. -/
theorem encWordVec_length_eq :
    ∀ {Γ : List Nat} (ρ : TierEnv Γ),
      (encWordVec ρ).length = 2 * sumTierAll ρ + Γ.length
  | [], ρ => by simp [encWordVec, encWordList, sumTierAll]
  | _ :: _, ρ => by
      rw [encWordVec_tail_tier]
      have ih := encWordVec_length_eq (fun i => ρ i.succ)
      have hsum : sumTierAll ρ = (ρ 0).length + sumTierAll (fun i => ρ i.succ) := by
        unfold sumTierAll
        exact finRange_sum_cons (fun i => (ρ i).length)
      simp only [List.length_append, encWord_len, List.length_cons] at *
      omega

private theorem encWordList_length_le_mul_max (xs : List Word) :
    (encWordList xs).length ≤ (2 * maxWordList xs + 1) * xs.length := by
  induction xs with
  | nil => simp [encWordList]
  | cons x xs ih =>
      simp only [encWordList_cons, List.length_append, encWord_len, List.length_cons, maxWordList]
      have hx : x.length ≤ max x.length (maxWordList xs) := Nat.le_max_left _ _
      have hm : maxWordList xs ≤ max x.length (maxWordList xs) := Nat.le_max_right _ _
      have hm1 : (2 * maxWordList xs + 1) * xs.length ≤
          (2 * max x.length (maxWordList xs) + 1) * xs.length :=
        Nat.mul_le_mul_right _ (by omega)
      have hexp : (2 * max x.length (maxWordList xs) + 1) * (xs.length + 1) =
          (2 * max x.length (maxWordList xs) + 1) * xs.length +
            (2 * max x.length (maxWordList xs) + 1) := by ring
      omega

private theorem sumTierAll_cons2_tier {Γ : List Nat} {t0 t1 : Nat}
    (w0 w1 : Word) (ρ : TierEnv Γ) :
    sumTierAll (consTierEnv (t := t0) w0 (consTierEnv (t := t1) w1 ρ)) =
      w0.length + w1.length + sumTierAll ρ := by
  rw [sumTierAll_cons_tier, sumTierAll_cons_tier]
  omega

private theorem encWordVec_cons2_tier {Γ : List Nat} {t0 t1 : Nat}
    (w0 w1 : Word) (ρ : TierEnv Γ) :
    encWordVec (consTierEnv (t := t0) w0 (consTierEnv (t := t1) w1 ρ)) =
      encWord w0 ++ encWord w1 ++ encWordVec ρ := by
  rw [encWordVec_cons_tier, encWordVec_cons_tier, List.append_assoc]

/-- Polynomial envelope composition bound `c1 * (c2 * (n + 1) ^ d2 + 1) ^ d1 ≤ C * (n + 1) ^ D`. -/
theorem pspace_poly_comp_bound {c1 : Nat} (hc1 : 1 ≤ c1) (d1 c2 d2 : Nat) :
    ∃ C D : Nat, 1 ≤ C ∧ ∀ n : Nat,
      c1 * (c2 * (n + 1) ^ d2 + 1) ^ d1 ≤ C * (n + 1) ^ D := by
  refine ⟨c1 * (c2 + 1) ^ d1, d2 * d1,
    Nat.mul_pos hc1 (Nat.pow_pos (Nat.succ_pos c2)), fun n => ?_⟩
  have h1 : 1 ≤ (n + 1) ^ d2 := Nat.pow_pos (Nat.succ_pos n)
  have h2 : c2 * (n + 1) ^ d2 + 1 ≤ (c2 + 1) * (n + 1) ^ d2 := by
    calc c2 * (n + 1) ^ d2 + 1 ≤ c2 * (n + 1) ^ d2 + (n + 1) ^ d2 := Nat.add_le_add_left h1 _
      _ = (c2 + 1) * (n + 1) ^ d2 := by ring
  have h3 : (c2 * (n + 1) ^ d2 + 1) ^ d1 ≤ ((c2 + 1) * (n + 1) ^ d2) ^ d1 :=
    Nat.pow_le_pow_left h2 d1
  rw [Nat.mul_pow, ← Nat.pow_mul] at h3
  calc c1 * (c2 * (n + 1) ^ d2 + 1) ^ d1
      ≤ c1 * ((c2 + 1) ^ d1 * (n + 1) ^ (d2 * d1)) := Nat.mul_le_mul_left c1 h3
    _ = (c1 * (c2 + 1) ^ d1) * (n + 1) ^ (d2 * d1) := by ring

private theorem foldl_if_add_shift {α : Type} (xs : List α)
    (p : α → Prop) [DecidablePred p] (f : α → Nat) (a : Nat) :
    xs.foldl (fun acc x => if p x then acc + f x else acc) a =
      a + xs.foldl (fun acc x => if p x then acc + f x else acc) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      by_cases hx : p x
      · simp only [hx, ↓reduceIte]
        rw [ih (a + f x), ih (f x)]
        omega
      · simp only [hx, ↓reduceIte]
        exact ih a

private theorem foldl_if_max_shift {α : Type} (xs : List α)
    (p : α → Prop) [DecidablePred p] (f : α → Nat) (a : Nat) :
    xs.foldl (fun acc x => if p x then max acc (f x) else acc) a =
      max a (xs.foldl (fun acc x => if p x then max acc (f x) else acc) 0) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons]
      by_cases hx : p x
      · simp only [hx, ↓reduceIte]
        rw [ih (max a (f x)), ih (max 0 (f x)), Nat.zero_max, Nat.max_assoc]
      · simp only [hx, ↓reduceIte]
        exact ih a

private theorem foldl_if_add_le_sum {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    ∀ a b : Nat, a ≤ b →
      xs.foldl (fun acc x => if p x then acc + f x else acc) a ≤
        xs.foldl (fun acc x => acc + f x) b := by
  induction xs with
  | nil => intro a b h; exact h
  | cons x xs ih =>
      intro a b h
      simp only [List.foldl_cons]
      cases p x
      · exact ih a (b + f x) (by omega)
      · exact ih (a + f x) (b + f x) (by omega)

private theorem foldl_if_max_le_sum {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    ∀ a b : Nat, a ≤ b →
      xs.foldl (fun acc x => if p x then max acc (f x) else acc) a ≤
        xs.foldl (fun acc x => acc + f x) b := by
  induction xs with
  | nil => intro a b h; exact h
  | cons x xs ih =>
      intro a b h
      simp only [List.foldl_cons]
      cases p x
      · exact ih a (b + f x) (by omega)
      · exact ih (max a (f x)) (b + f x) (by omega)

private theorem sumTierGt_le_sumAll {Γ : List Nat} (r : Nat) (ρ : TierEnv Γ) :
    sumTierGt r ρ ≤ sumTierAll ρ := by
  unfold sumTierGt sumTierAll
  simpa using foldl_if_add_le_sum (List.finRange Γ.length) (fun i => decide (r < Γ[i]))
    (fun i => (ρ i).length) 0 0 le_rfl

private theorem maxTierEq_le_sumAll {Γ : List Nat} (r : Nat) (ρ : TierEnv Γ) :
    maxTierEq r ρ ≤ sumTierAll ρ := by
  unfold maxTierEq sumTierAll
  simpa using foldl_if_max_le_sum (List.finRange Γ.length) (fun i => decide (Γ[i] = r))
    (fun i => (ρ i).length) 0 0 le_rfl

private theorem finRange_if_add_cons {t : Nat} {Γ : List Nat}
    (p : Fin (t :: Γ).length → Prop) [DecidablePred p] (f : Fin (t :: Γ).length → Nat) :
    (List.finRange (t :: Γ).length).foldl (fun acc i => if p i then acc + f i else acc) 0 =
      (if p 0 then f 0 else 0) +
        (List.finRange Γ.length).foldl
          (fun acc (i : Fin Γ.length) => if p i.succ then acc + f i.succ else acc) 0 := by
  change (List.finRange (Γ.length + 1)).foldl
      (fun acc (i : Fin (Γ.length + 1)) => if p i then acc + f i else acc) 0 = _
  rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
  by_cases h0 : p 0
  · simp only [h0, ↓reduceIte, Nat.zero_add]
    exact foldl_if_add_shift (List.finRange Γ.length) (fun i => p i.succ)
      (fun i => f i.succ) (f 0)
  · simp only [h0, ↓reduceIte, Nat.zero_add]

private theorem finRange_if_max_cons {t : Nat} {Γ : List Nat}
    (p : Fin (t :: Γ).length → Prop) [DecidablePred p] (f : Fin (t :: Γ).length → Nat) :
    (List.finRange (t :: Γ).length).foldl (fun acc i => if p i then max acc (f i) else acc) 0 =
      max (if p 0 then f 0 else 0)
        ((List.finRange Γ.length).foldl
          (fun acc (i : Fin Γ.length) => if p i.succ then max acc (f i.succ) else acc) 0) := by
  change (List.finRange (Γ.length + 1)).foldl
      (fun acc (i : Fin (Γ.length + 1)) => if p i then max acc (f i) else acc) 0 = _
  rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
  by_cases h0 : p 0
  · simp only [h0, ↓reduceIte, Nat.zero_max]
    exact foldl_if_max_shift (List.finRange Γ.length) (fun i => p i.succ)
      (fun i => f i.succ) (f 0)
  · simp only [h0, ↓reduceIte, Nat.zero_max]

private theorem sumTierGt_cons_eq' {Γ : List Nat} (r : Nat) (w : Word) (ρ : TierEnv Γ) :
    sumTierGt r (consTierEnv (t := r) w ρ) = sumTierGt r ρ := by
  unfold sumTierGt
  rw [finRange_if_add_cons]
  simp [consTierEnv]

private theorem sumTierGt_cons_gt' {Γ : List Nat} {t r : Nat} (ht : r < t) (w : Word)
    (ρ : TierEnv Γ) :
    sumTierGt r (consTierEnv (t := t) w ρ) = w.length + sumTierGt r ρ := by
  unfold sumTierGt
  rw [finRange_if_add_cons]
  simp [consTierEnv, ht]

private theorem maxTierEq_cons_eq' {Γ : List Nat} (r : Nat) (w : Word) (ρ : TierEnv Γ) :
    maxTierEq r (consTierEnv (t := r) w ρ) = max w.length (maxTierEq r ρ) := by
  unfold maxTierEq
  rw [finRange_if_max_cons]
  simp [consTierEnv]

private theorem maxTierEq_cons_ne' {Γ : List Nat} {t r : Nat} (ht : t ≠ r) (w : Word)
    (ρ : TierEnv Γ) :
    maxTierEq r (consTierEnv (t := t) w ρ) = maxTierEq r ρ := by
  unfold maxTierEq
  rw [finRange_if_max_cons]
  simp [consTierEnv, ht]

/-- Exact sum decomposition of `rtotalLen s` across the 12 registers `sr0..sr11`. -/
theorem rtotalLen_eq_sum12 (s : RState 12) :
    rtotalLen s = (s sr0).length + (s sr1).length + (s sr2).length + (s sr3).length +
      (s sr4).length + (s sr5).length + (s sr6).length + (s sr7).length +
      (s sr8).length + (s sr9).length + (s sr10).length + (s sr11).length := by
  unfold rtotalLen totalLen stoList
  have hfr : (List.finRange 12 : List (Fin 12)) =
      [sr0, sr1, sr2, sr3, sr4, sr5, sr6, sr7, sr8, sr9, sr10, sr11] := by decide
  rw [hfr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

/-- Bounds `rtotalLen t ≤ rtotalLen s0 + B` when `sr6, sr7, sr11` match `s0`, `CleanScratch12 s0`,
and active registers add at most `B` extra bits. -/
theorem rtotalLen_le_of_regs12 (t s0 : RState 12) (B : Nat)
    (h6 : t sr6 = s0 sr6) (h7 : t sr7 = s0 sr7) (h11 : t sr11 = s0 sr11)
    (hclean : CleanScratch12 s0)
    (hdiff : (t sr0).length + (t sr1).length + (t sr2).length + (t sr3).length + (t sr4).length +
      (t sr5).length + (t sr8).length + (t sr9).length + (t sr10).length ≤
      (s0 sr5).length + (s0 sr8).length + (s0 sr9).length + (s0 sr10).length + B) :
    rtotalLen t ≤ rtotalLen s0 + B := by
  rw [rtotalLen_eq_sum12 t, rtotalLen_eq_sum12 s0, h6, h7, h11, hclean.1, hclean.2.1, hclean.2.2.1,
    hclean.2.2.2.1, hclean.2.2.2.2.1]
  omega

private theorem mem_le_maxWordList :
    ∀ {xs : List Word} {w : Word}, w ∈ xs → w.length ≤ maxWordList xs
  | _ :: xs, w, h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact le_trans (mem_le_maxWordList hmem) (Nat.le_max_right _ _)

private theorem encWordList_singleton_len :
    ∀ bs : List Bool, (encWordList (bs.map fun b => [b])).length = 3 * bs.length
  | [] => rfl
  | b :: bs => by
      simp [List.map_cons, encWordList_cons, encWordList_singleton_len bs]
      ring

private theorem compileTier1_loop2_run {Γ : List Nat} {j r : Nat}
    (step0 step1 : TieredWordProg (r :: (j + 1) :: Γ) r)
    (ρ : TierEnv Γ) (rem5 rem8 rem9 rem10 : Word)
    (B_tl S_step B_prev T_step E_step M_step : Nat) (hM : 1 ≤ M_step)
    (s0 : RState 12) (hs0_clean : CleanScratch12 s0)
    (_hs0_5 : s0 sr5 = encWordVec ρ ++ rem5)
    (hs0_8 : s0 sr8 = rem8) (hs0_9 : s0 sr9 = rem9) (hs0_10 : s0 sr10 = rem10)
    (hs_0 : ∀ (t : RState 12) (prev tl : Word),
      CleanScratch12 t →
      t sr5 = encWordVec (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ)) ++ rem5 →
      prev.length ≤ B_prev → tl.length ≤ B_tl →
      RRun (compileTier1 step0) t
        (outState12 t (evalTiered step0 (consTierEnv prev (consTierEnv tl ρ))))
        T_step (M_step * rtotalLen t + E_step))
    (hs_1 : ∀ (t : RState 12) (prev tl : Word),
      CleanScratch12 t →
      t sr5 = encWordVec (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ)) ++ rem5 →
      prev.length ≤ B_prev → tl.length ≤ B_tl →
      RRun (compileTier1 step1) t
        (outState12 t (evalTiered step1 (consTierEnv prev (consTierEnv tl ρ))))
        T_step (M_step * rtotalLen t + E_step))
    (hl_0 : ∀ prev tl : Word, tl.length ≤ B_tl →
      (evalTiered step0 (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ))).length ≤
        S_step + max prev.length (sumTierAll ρ))
    (hl_1 : ∀ prev tl : Word, tl.length ≤ B_tl →
      (evalTiered step1 (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ))).length ≤
        S_step + max prev.length (sumTierAll ρ)) :
    ∀ (bs : List Bool) (tls : List Word) (prev : Word) (s : RState 12),
      CleanScratch12 (supd s sr4 []) →
      s sr4 = [false] →
      s sr5 = encWordVec ρ ++ rem5 →
      s sr8 = encWordList (bs.map fun b => [b]) ++ encWord [] ++ rem8 →
      s sr9 = encWordList tls ++ encWord [] ++ rem9 →
      s sr10 = encWord prev ++ rem10 →
      supd (supd (supd (supd s sr4 []) sr8 rem8) sr9 rem9) sr10 rem10 = s0 →
      bs.length = tls.length →
      (∀ tl ∈ tls, tl.length ≤ B_tl) →
      max prev.length (sumTierAll ρ) + bs.length * S_step ≤ B_prev →
      let stepBit (b : Bool) : RProg 12 :=
        .seq (.popFrame sr9 sr3 .nop .nop)
          (.seq (.popFrame sr10 sr1 .nop .nop)
            (.seq (.pushFrame sr3 sr5)
              (.seq (.pushFrame sr1 sr5)
                (.seq (.clear sr1)
                  (.seq (.clear sr3)
                    (.seq (if b then compileTier1 step1 else compileTier1 step0)
                      (.seq (.popFrame sr5 sr1 .nop .nop)
                        (.seq (.popFrame sr5 sr1 .nop .nop)
                          (.seq (.clear sr1)
                            (.seq (.pushFrame sr0 sr10)
                              (.seq (.clear sr0) (.pushBit sr4 false))))))))))))
      let loop2Body : RProg 12 :=
        .popFrame sr8 sr2 .nop
          (.popBit sr2
            (.seq (.popFrame sr9 sr3 .nop (.clear sr3))
              (.popFrame sr10 sr0 .nop .nop))
            (stepBit false)
            (stepBit true))
      RRun (.whilePop sr4 loop2Body loop2Body) s
        (outState12 s0 (evalWordRecStack step0 step1 ρ prev bs tls))
        (bs.length * (T_step + 15) + 7)
        (M_step * (rtotalLen s0 + (3 * bs.length + 1) + (encWordList tls).length +
          4 * B_prev + 4 * B_tl + 12) + E_step) := by
  intro bs
  induction bs with
  | nil =>
      intro tls prev s hcl4 h4 h5 h8 h9 h10 hsbase hlen _ hprev stepBit loop2Body
      cases tls with
      | cons _ _ => simp at hlen
      | nil =>
          simp only [List.map_nil, encWordList_nil, List.nil_append, List.length_nil,
            Nat.zero_mul, Nat.zero_add] at h8 h9 ⊢
          have hc0 : s sr0 = [] := by have := hcl4.1; rw [supd_ne12 _ (by decide)] at this; exact this
          have hc2 : s sr2 = [] := by have := hcl4.2.2.1; rw [supd_ne12 _ (by decide)] at this; exact this
          have hc3 : s sr3 = [] := by have := hcl4.2.2.2.1; rw [supd_ne12 _ (by decide)] at this; exact this
          let s1 := supd s sr4 []
          have hs1_8 : s1 sr8 = encWord [] ++ rem8 := by
            dsimp only [s1]; rw [supd_ne12 _ (by decide), h8]
          have hs1_2 : s1 sr2 = [] := by dsimp only [s1]; rw [supd_ne12 _ (by decide), hc2]
          have hs1_9 : s1 sr9 = encWord [] ++ rem9 := by
            dsimp only [s1]; rw [supd_ne12 _ (by decide), h9]
          have hs1_3 : s1 sr3 = [] := by dsimp only [s1]; rw [supd_ne12 _ (by decide), hc3]
          have hs1_10 : s1 sr10 = encWord prev ++ rem10 := by
            dsimp only [s1]; rw [supd_ne12 _ (by decide), h10]
          have hs1_0 : s1 sr0 = [] := by dsimp only [s1]; rw [supd_ne12 _ (by decide), hc0]
          let s2 := supd (supd s1 sr8 rem8) sr2 []
          have hs2_9 : s2 sr9 = encWord [] ++ rem9 := by
            dsimp only [s2]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), hs1_9]
          have hs2_3 : s2 sr3 = [] := by
            dsimp only [s2]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), hs1_3]
          let s3 := supd s2 sr9 rem9
          have hcl3 := RRun.clear sr3 (supd s3 sr3 [])
          have hs3_eq : supd (supd s3 sr3 []) sr3 [] = s3 := by
            rw [supd_idem12, supd_eq_self12]
            dsimp only [s3]; rw [supd_ne12 _ (by decide), hs2_3]
          rw [hs3_eq] at hcl3
          have hpf9 := RRun.popFrameOk (pE := .nop) (by decide : sr9 ≠ sr3) hs2_9 hcl3
          have hs3_10 : s3 sr10 = encWord prev ++ rem10 := by
            dsimp only [s3, s2]
            rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hs1_10]
          have hs3_0 : s3 sr0 = [] := by
            dsimp only [s3, s2]
            rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hs1_0]
          have hpf10 := RRun.popFrameOk (pE := .nop) (by decide : sr10 ≠ sr0) hs3_10 (RRun.nop _)
          let sFin := supd (supd s3 sr10 rem10) sr0 prev
          have hsFin_eq : sFin = outState12 s0 prev := by
            rw [← hsbase]
            funext i
            by_cases hi0 : i = sr0
            · subst hi0; simp [sFin, outState12, supd]
            · by_cases hi10 : i = sr10
              · subst hi10; simp [sFin, outState12, supd, hi0]
              · by_cases hi9 : i = sr9
                · subst hi9; simp [sFin, s3, outState12, supd, hi0, hi10]
                · by_cases hi2 : i = sr2
                  · subst hi2; simp [sFin, s3, s2, s1, outState12, supd, hc2]
                  · by_cases hi8 : i = sr8
                    · subst hi8; simp [sFin, s3, s2, s1, outState12, supd]
                    · simp [sFin, s3, s2, s1, outState12, supd, hi0, hi10, hi9, hi2, hi8]
          have hs3_3 : s3 sr3 = [] := by
            dsimp only [s3]; rw [supd_ne12 _ (by decide), hs2_3]
          have hs2_def : supd (supd s1 sr8 rem8) sr2 [] = s2 := rfl
          have hsFin_def : supd (supd s3 sr10 rem10) sr0 prev = sFin := rfl
          have hsFin_4 : sFin sr4 = [] := by rw [hsFin_eq]; simp [outState12, supd, hs0_clean.2.2.2.2.1]
          have hnil := RRun.popBitNil (p0 := stepBit false) (p1 := stepBit true)
            (supd_self12 _ sr2 [] : s2 sr2 = []) (hpf9.seq hpf10)
          have hpf8 := RRun.popFrameOk (pE := .nop) (by decide : sr8 ≠ sr2) hs1_8 hnil
          rw [hs2_def, hsFin_def] at hpf8
          have hbody : RRun loop2Body s1 sFin 5 (rtotalLen s0 + 2 * prev.length + 3) := by
            have hs1_len : rtotalLen s1 = rtotalLen s0 + 2 * prev.length + 3 := by
              rw [rtotalLen_eq_sum12 s1, rtotalLen_eq_sum12 s0, ← hsbase]
              simp [s1, supd, h8, h9, h10, encWord_len]; omega
            have hs3_len' : rtotalLen s3 = rtotalLen s0 + 2 * prev.length + 1 := by
              rw [rtotalLen_eq_sum12 s3, rtotalLen_eq_sum12 s0, ← hsbase]
              simp [s3, s2, s1, supd, hc2, h10, encWord_len]; omega
            have hs2_len' : rtotalLen s2 = rtotalLen s0 + 2 * prev.length + 2 := by
              rw [rtotalLen_eq_sum12 s2, rtotalLen_eq_sum12 s0, ← hsbase]
              simp [s2, s1, supd, hc2, h9, h10, encWord_len]; omega
            have hs3cl_eq : rtotalLen (supd s3 sr3 []) = rtotalLen s3 := by
              rw [supd_eq_self12 s3 hs3_3]
            have hsFin_len' : rtotalLen sFin = rtotalLen s0 + prev.length := by
              rw [hsFin_eq, rtotalLen_outState12 _ hs0_clean.1]
            refine hpf8.mono le_rfl ?_
            simp only [Nat.max_le]
            rw [hs3cl_eq]
            unfold rtotalLen at hs1_len hs2_len' hs3_len' hsFin_len' ⊢
            omega
          have hfin_len : rtotalLen sFin ≤ rtotalLen s0 + B_prev := by
            rw [hsFin_eq, rtotalLen_outState12 _ hs0_clean.1]; omega
          have hs_len : rtotalLen s ≤ rtotalLen s0 + 2 * B_prev + 4 := by
            rw [rtotalLen_eq_sum12 s, rtotalLen_eq_sum12 s0, ← hsbase]
            simp [supd, h4, h8, h9, h10, encWord_len]; omega
          have hw := RRun.whileCons (p0 := loop2Body) (p1 := loop2Body) h4 hbody
            (RRun.whileNil (p0 := loop2Body) (p1 := loop2Body) hsFin_4)
          have hs0_le : rtotalLen s0 + (3 * 0 + 1) + 0 + 4 * B_prev + 4 * B_tl + 12 ≤
              M_step * (rtotalLen s0 + (3 * 0 + 1) + 0 + 4 * B_prev + 4 * B_tl + 12) + E_step := by
            have hm := Nat.le_mul_of_pos_left (rtotalLen s0 + (3 * 0 + 1) + 0 + 4 * B_prev + 4 * B_tl + 12) hM
            omega
          rw [hsFin_eq] at hw hfin_len
          refine hw.mono (by omega) ?_
          simp only [Nat.max_le]
          unfold rtotalLen at hs_len hfin_len hs0_le ⊢
          omega
  | cons b bs ih =>
      intro tls prev s hcl4 h4 h5 h8 h9 h10 hsbase hlen htls hprev stepBit loop2Body
      cases tls with
      | nil => simp at hlen
      | cons tl tls =>
          simp only [List.map_cons, encWordList_cons, List.append_assoc] at h8 h9
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have htl_len : tl.length ≤ B_tl := htls tl (by simp)
          have htls_mem : ∀ tl' ∈ tls, tl'.length ≤ B_tl := fun tl' h => htls tl' (by simp [h])
          have hprev_len : prev.length ≤ B_prev := by omega
          have hc0 : s sr0 = [] := by have := hcl4.1; rw [supd_ne12 _ (by decide)] at this; exact this
          have hc1 : s sr1 = [] := by have := hcl4.2.1; rw [supd_ne12 _ (by decide)] at this; exact this
          have hc2 : s sr2 = [] := by have := hcl4.2.2.1; rw [supd_ne12 _ (by decide)] at this; exact this
          have hc3 : s sr3 = [] := by have := hcl4.2.2.2.1; rw [supd_ne12 _ (by decide)] at this; exact this
          have hc11 : s sr11 = [] := by have := hcl4.2.2.2.2.2; rw [supd_ne12 _ (by decide)] at this; exact this
          let s1 := supd s sr4 []
          let s2 := supd (supd s1 sr8 (encWordList (bs.map fun b => [b]) ++ encWord [] ++ rem8)) sr2 [b]
          let s3 := supd s2 sr2 []
          let s4 := supd (supd s3 sr9 (encWordList tls ++ encWord [] ++ rem9)) sr3 tl
          let s5 := supd (supd s4 sr10 rem10) sr1 prev
          let s6 := supd s5 sr5 (encWord tl ++ s1 sr5)
          let s7 := supd s6 sr5 (encWord prev ++ encWord tl ++ s1 sr5)
          let s8 := supd (supd s7 sr1 []) sr3 []
          have hs8_clean : CleanScratch12 s8 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [s8, s7, s6, s5, s4, s3, s2, s1, supd, hc0, hc11]
          have hs8_5 : s8 sr5 =
              encWordVec (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ)) ++ rem5 := by
            rw [encWordVec_cons2_tier, List.append_assoc, List.append_assoc, ← h5]
            simp [s8, s7, s1, supd]
          let prev' := evalTiered (if b then step1 else step0)
            (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ))
          have hprev'_len : max prev'.length (sumTierAll ρ) + bs.length * S_step ≤ B_prev := by
            have hle : prev'.length ≤ S_step + max prev.length (sumTierAll ρ) := by
              cases b
              · exact hl_0 prev tl htl_len
              · exact hl_1 prev tl htl_len
            simp only [List.length_cons, Nat.succ_mul] at hprev
            dsimp only [prev'] at *
            omega
          have hprev'_bnd : prev'.length ≤ B_prev := by omega
          have hstep_run : RRun (if b then compileTier1 step1 else compileTier1 step0) s8
              (outState12 s8 prev') T_step (M_step * rtotalLen s8 + E_step) := by
            cases b
            · exact hs_0 s8 prev tl hs8_clean hs8_5 hprev_len htl_len
            · exact hs_1 s8 prev tl hs8_clean hs8_5 hprev_len htl_len
          let s9 := outState12 s8 prev'
          let s10 := supd (supd s9 sr5 (encWord tl ++ s1 sr5)) sr1 prev
          let s11 := supd (supd s10 sr5 (s1 sr5)) sr1 tl
          let s12 := supd s11 sr1 []
          let s13 := supd s12 sr10 (encWord prev' ++ rem10)
          let s14 := supd s13 sr0 []
          let sNext := supd s14 sr4 [false]
          have hs9_5 : s9 sr5 = encWord prev ++ (encWord tl ++ s1 sr5) := by
            dsimp only [s9, outState12]
            rw [supd_ne12 _ (by decide)]
            have : s8 sr5 = encWord prev ++ encWord tl ++ s1 sr5 := by simp [s8, s7, supd]
            simpa only [List.append_assoc] using this
          have hs10_5 : s10 sr5 = encWord tl ++ s1 sr5 := supd_ne12 _ (by decide) _
          have hs12_0 : s12 sr0 = prev' := by
            simp [s12, s11, s10, s9, outState12, supd]
          have hs12_10 : s12 sr10 = rem10 := by
            simp [s12, s11, s10, s9, outState12, s8, s7, s6, s5, supd]
          have h18 : s1 sr8 = encWord [b] ++ (encWordList (bs.map fun b => [b]) ++ encWord [] ++ rem8) := by
            dsimp only [s1]
            rw [supd_ne12 _ (by decide), h8]
            simp only [List.append_assoc]
          have hpf8 : RRun (.popFrame sr8 sr2 .nop .nop) s1 s2 1 (rtotalLen s1) := by
            have hpf8' := RRun.popFrameOk (pE := .nop) (by decide : sr8 ≠ sr2) h18 (RRun.nop _)
            have h21 : rtotalLen s2 ≤ rtotalLen s1 := by
              let s1a := supd s1 sr8 (encWordList (bs.map fun b => [b]) ++ encWord [] ++ rem8)
              have h := rtotalLen_supd_eq s1 sr8 (encWordList (bs.map fun b => [b]) ++ encWord [] ++ rem8)
              have ha := rtotalLen_supd_eq s1a sr2 [b]
              have h18' : (s1 sr8).length = 3 + (encWordList (bs.map fun b => [b]) ++ encWord [] ++ rem8).length := by
                rw [h18, List.length_append, encWord_len]; simp
              have h12' : s1a sr2 = [] := by
                dsimp only [s1a, s1]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), hc2]
              change rtotalLen s1a + (s1 sr8).length = rtotalLen s1 + _ at h
              change rtotalLen s2 + (s1a sr2).length = rtotalLen s1a + [b].length at ha
              rw [h18'] at h
              rw [h12', List.length_nil, List.length_singleton, Nat.add_zero] at ha
              omega
            exact hpf8'.mono le_rfl (by simp only [Nat.max_le]; exact ⟨le_rfl, h21⟩)
          let B_loc := (3 * (bs.length + 1) + 1) + (encWordList (tl :: tls)).length +
            4 * B_prev + 4 * B_tl + 12
          have he3 : (encWordList (bs.map fun b => [b])).length = 3 * bs.length :=
            encWordList_singleton_len bs
          have hrem8 : rem8 = s0 sr8 := hs0_8.symm
          have hrem9 : rem9 = s0 sr9 := hs0_9.symm
          have hrem10 : rem10 = s0 sr10 := hs0_10.symm
          have hs0_5eq : s0 sr5 = s sr5 := by rw [← hsbase]; simp [supd]
          have hs0_6eq : s0 sr6 = s sr6 := by rw [← hsbase]; simp [supd]
          have hs0_7eq : s0 sr7 = s sr7 := by rw [← hsbase]; simp [supd]
          have hs0_11eq : s0 sr11 = s sr11 := by rw [← hsbase]; simp [supd]
          have htl_len_enc : (encWordList (tl :: tls)).length =
              2 * tl.length + 1 + (encWordList tls).length := by
            rw [encWordList_cons, List.length_append, encWord_len]
          have hMle : ∀ (t : RState 12), rtotalLen t ≤ rtotalLen s0 + B_loc →
              rtotalLen t ≤ M_step * (rtotalLen s0 + B_loc) + E_step := fun t ht =>
            le_trans ht (Nat.le_add_right_of_le (Nat.le_mul_of_pos_left _ hM))
          have hpb2 : RRun (.popBit sr2
              (.seq (.popFrame sr9 sr3 .nop (.clear sr3)) (.popFrame sr10 sr0 .nop .nop))
              (stepBit false) (stepBit true)) s2 sNext (T_step + 13)
              (M_step * (rtotalLen s0 + B_loc) + E_step) := by
            have hs2_2 : s2 sr2 = [b] := supd_self12 _ _ _
            have hs3_9 : s3 sr9 = encWord tl ++ (encWordList tls ++ encWord [] ++ rem9) := by
              simp [s3, s2, s1, supd, h9]
            have hs4_def : supd (supd s3 sr9 (encWordList tls ++ encWord [] ++ rem9)) sr3 tl = s4 := rfl
            have hs5_def : supd (supd s4 sr10 rem10) sr1 prev = s5 := rfl
            have hs6_def : supd s5 sr5 (encWord tl ++ s1 sr5) = s6 := rfl
            have hs7_def : supd s6 sr5 (encWord prev ++ encWord tl ++ s1 sr5) = s7 := rfl
            have hs8_def : supd (supd s7 sr1 []) sr3 [] = s8 := rfl
            have hs10_def : supd (supd s9 sr5 (encWord tl ++ s1 sr5)) sr1 prev = s10 := rfl
            have hs11_def : supd (supd s10 sr5 (s1 sr5)) sr1 tl = s11 := rfl
            have hs12_def : supd s11 sr1 [] = s12 := rfl
            have hs13_def : supd s12 sr10 (encWord prev' ++ rem10) = s13 := rfl
            have hs14_def : supd s13 sr0 [] = s14 := rfl
            have hsNext_def : supd s14 sr4 [false] = sNext := rfl
            have hpf9 := RRun.popFrameOk (pE := .nop) (by decide : sr9 ≠ sr3) hs3_9 (RRun.nop _)
            rw [hs4_def] at hpf9
            have hs4_10 : s4 sr10 = encWord prev ++ rem10 := by
              simp [s4, s3, s2, s1, supd, h10]
            have hpf10 := RRun.popFrameOk (pE := .nop) (by decide : sr10 ≠ sr1) hs4_10 (RRun.nop _)
            rw [hs5_def] at hpf10
            have hpu3 := RRun.pushFrame (by decide : sr3 ≠ sr5) s5
            have hs5_3 : s5 sr3 = tl := by simp [s5, s4, supd]
            have hs5_5 : s5 sr5 = s1 sr5 := by simp [s5, s4, s3, s2, supd]
            rw [hs5_3, hs5_5, hs6_def] at hpu3
            have hpu1 := RRun.pushFrame (by decide : sr1 ≠ sr5) s6
            have hs6_1 : s6 sr1 = prev := by simp [s6, s5, supd]
            have hs6_5 : s6 sr5 = encWord tl ++ s1 sr5 := supd_self12 _ _ _
            rw [hs6_1, hs6_5, ← List.append_assoc, hs7_def] at hpu1
            have hcl1 := RRun.clear sr1 s7
            have hcl3 := RRun.clear sr3 (supd s7 sr1 [])
            rw [hs8_def] at hcl3
            have hpf5a := RRun.popFrameOk (pE := .nop) (by decide : sr5 ≠ sr1) hs9_5 (RRun.nop _)
            rw [hs10_def] at hpf5a
            have hpf5b := RRun.popFrameOk (pE := .nop) (by decide : sr5 ≠ sr1) hs10_5 (RRun.nop _)
            rw [hs11_def] at hpf5b
            have hcl1b := RRun.clear sr1 s11
            rw [hs12_def] at hcl1b
            have hpu0 := RRun.pushFrame (by decide : sr0 ≠ sr10) s12
            rw [hs12_0, hs12_10, hs13_def] at hpu0
            have hcl0 := RRun.clear sr0 s13
            rw [hs14_def] at hcl0
            have hpb4 := RRun.pushBit sr4 false s14
            have hs14_4 : s14 sr4 = [] := by
              dsimp only [s14, s13, s12, s11, s10, s9, outState12]
              rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                supd_ne12 _ (by decide), supd_ne12 _ (by decide), hs8_clean.2.2.2.2.1]
            rw [hs14_4, hsNext_def] at hpb4
            have hcomp := hpf9.seq (hpf10.seq (hpu3.seq (hpu1.seq (hcl1.seq (hcl3.seq (hstep_run.seq
              (hpf5a.seq (hpf5b.seq (hcl1b.seq (hpu0.seq (hcl0.seq hpb4)))))))))))
            have hs_len0 : rtotalLen s = rtotalLen s0 + (3 * (bs.length + 1) + 1) +
                ((encWordList (tl :: tls)).length + 1) + (2 * prev.length + 1) + 1 := by
              rw [rtotalLen_eq_sum12 s, rtotalLen_eq_sum12 s0, ← hsbase]
              simp [supd, h4, h8, h9, h10, encWord_len, he3, htl_len_enc]
              omega
            have hl_s1 : rtotalLen s1 + 1 = rtotalLen s := by
              have h := rtotalLen_supd_eq s sr4 []
              rw [h4, List.length_singleton, List.length_nil, Nat.add_zero] at h
              unfold rtotalLen at *; omega
            have hl_s2 : rtotalLen s2 + 2 = rtotalLen s1 := by
              let s1a := supd s1 sr8 (encWordList (bs.map fun b => [b]) ++ encWord [] ++ rem8)
              have ha := rtotalLen_supd_eq s1 sr8 (encWordList (bs.map fun b => [b]) ++ encWord [] ++ rem8)
              have hb := rtotalLen_supd_eq s1a sr2 [b]
              have h18 : s1 sr8 = encWord [b] ++ (encWordList (bs.map fun b => [b]) ++ encWord [] ++ rem8) := by
                dsimp only [s1]; rw [supd_ne12 _ (by decide), h8]; simp only [List.append_assoc]
              have h1a2 : s1a sr2 = [] := by
                dsimp only [s1a, s1]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), hc2]
              change totalLen s1a + (s1 sr8).length = totalLen s1 + _ at ha
              change totalLen s2 + (s1a sr2).length = totalLen s1a + _ at hb
              rw [h18, List.length_append, encWord_len] at ha
              rw [h1a2, List.length_nil, Nat.add_zero, List.length_singleton] at hb
              simp only [List.length_singleton] at ha
              unfold rtotalLen at *; omega
            have hl_s3 : rtotalLen s3 + 1 = rtotalLen s2 := by
              have h := rtotalLen_supd_eq s2 sr2 []
              have h22 : s2 sr2 = [b] := supd_self12 _ _ _
              rw [h22, List.length_singleton, List.length_nil, Nat.add_zero] at h
              unfold rtotalLen at *; omega
            have hl_s4 : rtotalLen s4 + tl.length + 1 = rtotalLen s3 := by
              let s3a := supd s3 sr9 (encWordList tls ++ encWord [] ++ rem9)
              have ha := rtotalLen_supd_eq s3 sr9 (encWordList tls ++ encWord [] ++ rem9)
              have hb := rtotalLen_supd_eq s3a sr3 tl
              have h39 : s3 sr9 = encWord tl ++ (encWordList tls ++ encWord [] ++ rem9) := by
                simp [s3, s2, s1, supd, h9]
              have h3a3 : s3a sr3 = [] := by simp [s3a, s3, s2, s1, supd, hc3]
              change totalLen s3a + (s3 sr9).length = totalLen s3 + _ at ha
              change totalLen s4 + (s3a sr3).length = totalLen s3a + tl.length at hb
              rw [h39, List.length_append, encWord_len] at ha
              rw [h3a3, List.length_nil, Nat.add_zero] at hb
              unfold rtotalLen at *; omega
            have hl_s5 : rtotalLen s5 + prev.length + 1 = rtotalLen s4 := by
              let s4a := supd s4 sr10 rem10
              have ha := rtotalLen_supd_eq s4 sr10 rem10
              have hb := rtotalLen_supd_eq s4a sr1 prev
              have h410 : s4 sr10 = encWord prev ++ rem10 := by simp [s4, s3, s2, s1, supd, h10]
              have h4a1 : s4a sr1 = [] := by simp [s4a, s4, s3, s2, s1, supd, hc1]
              change totalLen s4a + (s4 sr10).length = totalLen s4 + rem10.length at ha
              change totalLen s5 + (s4a sr1).length = totalLen s4a + prev.length at hb
              rw [h410, List.length_append, encWord_len] at ha
              rw [h4a1, List.length_nil, Nat.add_zero] at hb
              unfold rtotalLen at *; omega
            have hl_s6 : rtotalLen s6 = rtotalLen s5 + 2 * tl.length + 1 := by
              have h := rtotalLen_supd_eq s5 sr5 (encWord tl ++ s1 sr5)
              have h55 : s5 sr5 = s1 sr5 := by simp [s5, s4, s3, s2, supd]
              change totalLen s6 + (s5 sr5).length = totalLen s5 + _ at h
              rw [h55, List.length_append, encWord_len] at h
              unfold rtotalLen at *; omega
            have hl_s7 : rtotalLen s7 = rtotalLen s6 + 2 * prev.length + 1 := by
              have h := rtotalLen_supd_eq s6 sr5 (encWord prev ++ encWord tl ++ s1 sr5)
              have h65 : s6 sr5 = encWord tl ++ s1 sr5 := supd_self12 _ _ _
              change totalLen s7 + (s6 sr5).length = totalLen s6 + _ at h
              rw [h65, List.append_assoc] at h
              simp only [List.length_append, encWord_len] at h
              unfold rtotalLen at *; omega
            have hl_s8 : rtotalLen s8 + prev.length + tl.length = rtotalLen s7 := by
              let s7a := supd s7 sr1 []
              have ha := rtotalLen_supd_eq s7 sr1 []
              have hb := rtotalLen_supd_eq s7a sr3 []
              have h71 : s7 sr1 = prev := by simp [s7, s6, s5, supd]
              have h7a3 : s7a sr3 = tl := by simp [s7a, s7, s6, s5, s4, supd]
              change totalLen s7a + (s7 sr1).length = totalLen s7 + [].length at ha
              change totalLen s8 + (s7a sr3).length = totalLen s7a + [].length at hb
              rw [h71, List.length_nil, Nat.add_zero] at ha
              rw [h7a3, List.length_nil, Nat.add_zero] at hb
              unfold rtotalLen at *; omega
            have hl_s9 : rtotalLen s9 = rtotalLen s8 + prev'.length :=
              rtotalLen_outState12 s8 hs8_clean.1 prev'
            have hl_s10 : rtotalLen s10 + prev.length + 1 = rtotalLen s9 := by
              let s9a := supd s9 sr5 (encWord tl ++ s1 sr5)
              have ha := rtotalLen_supd_eq s9 sr5 (encWord tl ++ s1 sr5)
              have hb := rtotalLen_supd_eq s9a sr1 prev
              have h9a1 : s9a sr1 = [] := by
                dsimp only [s9a, s9, outState12]
                rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), hs8_clean.2.1]
              change totalLen s9a + (s9 sr5).length = totalLen s9 + _ at ha
              change totalLen s10 + (s9a sr1).length = totalLen s9a + prev.length at hb
              rw [hs9_5, List.length_append, encWord_len] at ha
              rw [h9a1, List.length_nil, Nat.add_zero] at hb
              unfold rtotalLen at *; omega
            have hl_s11 : rtotalLen s11 + tl.length + 1 + prev.length = rtotalLen s10 := by
              let s10a := supd s10 sr5 (s1 sr5)
              have ha := rtotalLen_supd_eq s10 sr5 (s1 sr5)
              have hb := rtotalLen_supd_eq s10a sr1 tl
              have h10a1 : s10a sr1 = prev := by dsimp only [s10a, s10]; rw [supd_ne12 _ (by decide), supd_self12]
              change totalLen s10a + (s10 sr5).length = totalLen s10 + _ at ha
              change totalLen s11 + (s10a sr1).length = totalLen s10a + tl.length at hb
              rw [hs10_5, List.length_append, encWord_len] at ha
              rw [h10a1] at hb
              unfold rtotalLen at *; omega
            have hl_s12 : rtotalLen s12 + tl.length = rtotalLen s11 := by
              have h := rtotalLen_supd_eq s11 sr1 []
              have h111 : s11 sr1 = tl := supd_self12 _ _ _
              rw [h111, List.length_nil, Nat.add_zero] at h
              unfold rtotalLen at *; omega
            have hl_s13 : rtotalLen s13 = rtotalLen s12 + 2 * prev'.length + 1 := by
              have h := rtotalLen_supd_eq s12 sr10 (encWord prev' ++ rem10)
              change totalLen s13 + (s12 sr10).length = totalLen s12 + _ at h
              rw [hs12_10, List.length_append, encWord_len] at h
              unfold rtotalLen at *; omega
            have hl_s14 : rtotalLen s14 + prev'.length = rtotalLen s13 := by
              have h := rtotalLen_supd_eq s13 sr0 []
              have h130 : s13 sr0 = prev' := by dsimp only [s13]; rw [supd_ne12 _ (by decide), hs12_0]
              rw [h130, List.length_nil, Nat.add_zero] at h
              unfold rtotalLen at *; omega
            have hl_sNext : rtotalLen sNext = rtotalLen s14 + 1 := by
              have h := rtotalLen_supd_eq s14 sr4 [false]
              have h144 : s14 sr4 = [] := by
                dsimp only [s14, s13, s12, s11, s10, s9, outState12]
                rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                  supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                  supd_ne12 _ (by decide), supd_ne12 _ (by decide), hs8_clean.2.2.2.2.1]
              rw [h144, List.length_nil, List.length_singleton] at h
              unfold rtotalLen at *; omega
            have hs3_eq : rtotalLen s3 + 4 = rtotalLen s := by
              clear * - hl_s1 hl_s2 hl_s3; omega
            have hs5_eq : rtotalLen s5 + tl.length + prev.length + 6 = rtotalLen s := by
              clear * - hs3_eq hl_s4 hl_s5; omega
            have hs6_eq : rtotalLen s6 + prev.length + 5 = rtotalLen s + tl.length := by
              clear * - hs5_eq hl_s6; omega
            have hs7_eq : rtotalLen s7 + 4 = rtotalLen s + tl.length + prev.length := by
              clear * - hs6_eq hl_s7; omega
            have hs8_eq : rtotalLen s8 + 4 = rtotalLen s := by
              clear * - hs7_eq hl_s8; omega
            have hs9_eq : rtotalLen s9 + 4 = rtotalLen s + prev'.length := by
              clear * - hs8_eq hl_s9; omega
            have hs10_eq : rtotalLen s10 + prev.length + 5 = rtotalLen s + prev'.length := by
              clear * - hs9_eq hl_s10; omega
            have hs11_eq : rtotalLen s11 + tl.length + 2 * prev.length + 6 = rtotalLen s + prev'.length := by
              clear * - hs10_eq hl_s11; omega
            have hs12_eq : rtotalLen s12 + 2 * tl.length + 2 * prev.length + 6 = rtotalLen s + prev'.length := by
              clear * - hs11_eq hl_s12; omega
            have hs13_eq : rtotalLen s13 + 2 * tl.length + 2 * prev.length + 5 = rtotalLen s + 3 * prev'.length := by
              clear * - hs12_eq hl_s13; omega
            have hs14_eq : rtotalLen s14 + 2 * tl.length + 2 * prev.length + 5 = rtotalLen s + 2 * prev'.length := by
              clear * - hs13_eq hl_s14; omega
            have hsNext_eq :
                rtotalLen sNext + 2 * tl.length + 2 * prev.length + 4 = rtotalLen s + 2 * prev'.length := by
              clear * - hs14_eq hl_sNext; omega
            have hs_base_B : rtotalLen s ≤ rtotalLen s0 + B_loc := by
              have hs_len1 := hs_len0
              dsimp only [B_loc]
              clear * - hs_len1 hprev_len he3 htl_len_enc htl_len
              omega
            have hs3_B : rtotalLen s3 ≤ rtotalLen s0 + B_loc := by
              clear * - hs_base_B hs3_eq; omega
            have hs4_B : rtotalLen s4 ≤ rtotalLen s0 + B_loc := by
              clear * - hs3_B hl_s4; omega
            have hs5_B : rtotalLen s5 ≤ rtotalLen s0 + B_loc := by
              clear * - hs4_B hl_s5; omega
            have hs6_B : rtotalLen s6 ≤ rtotalLen s0 + B_loc := by
              dsimp only [B_loc]
              clear * - hs_len0 hs6_eq hprev_len htl_len he3 htl_len_enc; omega
            have hs7_B : rtotalLen s7 ≤ rtotalLen s0 + B_loc := by
              dsimp only [B_loc]
              clear * - hs_len0 hs7_eq hprev_len htl_len he3 htl_len_enc; omega
            have hs8_B : rtotalLen s8 ≤ rtotalLen s0 + B_loc := by
              clear * - hs_base_B hs8_eq; omega
            have hs9_B : rtotalLen s9 ≤ rtotalLen s0 + B_loc := by
              dsimp only [B_loc]
              clear * - hs_len0 hs9_eq hprev_len hprev'_bnd he3 htl_len_enc; omega
            have hs10_B : rtotalLen s10 ≤ rtotalLen s0 + B_loc := by
              clear * - hs9_B hl_s10; omega
            have hs11_B : rtotalLen s11 ≤ rtotalLen s0 + B_loc := by
              clear * - hs10_B hl_s11; omega
            have hs12_B : rtotalLen s12 ≤ rtotalLen s0 + B_loc := by
              clear * - hs11_B hl_s12; omega
            have hs13_B : rtotalLen s13 ≤ rtotalLen s0 + B_loc := by
              dsimp only [B_loc]
              clear * - hs_len0 hs13_eq hprev_len hprev'_bnd he3 htl_len_enc; omega
            have hs14_B : rtotalLen s14 ≤ rtotalLen s0 + B_loc := by
              clear * - hs13_B hl_s14; omega
            have hsNext_B : rtotalLen sNext ≤ rtotalLen s0 + B_loc := by
              dsimp only [B_loc]
              clear * - hs_len0 hsNext_eq hprev_len hprev'_bnd he3 htl_len_enc; omega
            have hm_s0 : rtotalLen s0 ≤ M_step * (rtotalLen s0 + B_loc) + E_step :=
              hMle s0 (Nat.le_add_right _ _)
            have hE_s7cl : rtotalLen (supd s7 sr1 []) ≤ M_step * (rtotalLen s0 + B_loc) + E_step :=
              hMle _ (le_trans (rtotalLen_supd_clear s7 sr1) hs7_B)
            have hs2_B : rtotalLen s2 ≤ rtotalLen s0 + B_loc := by
              clear * - hs_base_B hs3_eq hl_s3; omega
            have hstep_bd : RRun (if b then stepBit true else stepBit false) (supd s2 sr2 []) sNext
                (T_step + 12) (M_step * (rtotalLen s0 + B_loc) + E_step) := by
              have hE_s8 : M_step * rtotalLen s8 + E_step ≤ M_step * (rtotalLen s0 + B_loc) + E_step :=
                Nat.add_le_add_right (Nat.mul_le_mul_left M_step hs8_B) _
              have h6_B : rtotalLen s5 + 2 * tl.length + 1 ≤ M_step * (rtotalLen s0 + B_loc) + E_step := by
                rw [← hl_s6]; exact hMle s6 hs6_B
              have h7_B : rtotalLen s6 + 2 * prev.length + 1 ≤ M_step * (rtotalLen s0 + B_loc) + E_step := by
                rw [← hl_s7]; exact hMle s7 hs7_B
              have h13_B : rtotalLen s12 + 2 * prev'.length + 1 ≤ M_step * (rtotalLen s0 + B_loc) + E_step := by
                rw [← hl_s13]; exact hMle s13 hs13_B
              have hNext_B : rtotalLen s14 + 1 ≤ M_step * (rtotalLen s0 + B_loc) + E_step := by
                rw [← hl_sNext]; exact hMle sNext hsNext_B
              have hcomp' : RRun (stepBit b) s3 sNext (T_step + 12)
                  (M_step * (rtotalLen s0 + B_loc) + E_step) := by
                refine hcomp.mono (by clear * -; omega) ?_
                simp only [Nat.max_le]
                exact ⟨⟨hMle s3 hs3_B, hMle s4 hs4_B⟩, ⟨hMle s4 hs4_B, hMle s5 hs5_B⟩,
                  h6_B, h7_B, hMle s7 hs7_B, hE_s7cl, hE_s8,
                  ⟨hMle s9 hs9_B, hMle s10 hs10_B⟩, ⟨hMle s10 hs10_B, hMle s11 hs11_B⟩,
                  hMle s11 hs11_B, h13_B, hMle s13 hs13_B, hNext_B⟩
              have hcomp'' : RRun (stepBit b) (supd s2 sr2 []) sNext (T_step + 12)
                  (M_step * (rtotalLen s0 + B_loc) + E_step) := hcomp'
              cases b
              · have h_if : (if false = true then stepBit true else stepBit false) = stepBit false := by
                  simp only [Bool.false_eq_true, ↓reduceIte]
                rw [h_if]; exact hcomp''
              · have h_if : (if true = true then stepBit true else stepBit false) = stepBit true := rfl
                rw [h_if]; exact hcomp''
            exact (RRun.popBitCons
              (pN := .seq (.popFrame sr9 sr3 .nop (.clear sr3)) (.popFrame sr10 sr0 .nop .nop))
              (p0 := stepBit false) (p1 := stepBit true) hs2_2 hstep_bd).mono
              (by clear * -; omega) (max_le (hMle s2 hs2_B) le_rfl)
          have hNext_cl : CleanScratch12 (supd sNext sr4 []) := by
            have hn0 : (supd sNext sr4 []) sr0 = [] := by
              dsimp only [sNext, s14]
              rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_self12]
            have hn1 : (supd sNext sr4 []) sr1 = [] := by
              dsimp only [sNext, s14, s13, s12]
              rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                supd_ne12 _ (by decide), supd_self12]
            have hn2 : (supd sNext sr4 []) sr2 = [] := by
              dsimp only [sNext, s14, s13, s12, s11, s10, s9, outState12]
              rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                supd_ne12 _ (by decide), hs8_clean.2.2.1]
            have hn3 : (supd sNext sr4 []) sr3 = [] := by
              dsimp only [sNext, s14, s13, s12, s11, s10, s9, outState12]
              rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                supd_ne12 _ (by decide), hs8_clean.2.2.2.1]
            have hn4 : (supd sNext sr4 []) sr4 = [] := supd_self12 _ _ _
            have hn11 : (supd sNext sr4 []) sr11 = [] := by
              dsimp only [sNext, s14, s13, s12, s11, s10, s9, outState12]
              rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                supd_ne12 _ (by decide), hs8_clean.2.2.2.2.2]
            exact ⟨hn0, hn1, hn2, hn3, hn4, hn11⟩
          have hNext_4 : sNext sr4 = [false] := supd_self12 _ _ _
          have hNext_5 : sNext sr5 = encWordVec ρ ++ rem5 := by
            dsimp only [sNext, s14, s13, s12, s11]
            rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
              supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_self12]
            dsimp only [s1]
            rw [supd_ne12 _ (by decide), h5]
          have hNext_8 : sNext sr8 = encWordList (bs.map fun b => [b]) ++ encWord [] ++ rem8 := by
            have hs3_8 : s3 sr8 = encWordList (bs.map fun b => [b]) ++ encWord [] ++ rem8 := by
              dsimp only [s3, s2]
              rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_self12]
            have hs8_8 : s8 sr8 = encWordList (bs.map fun b => [b]) ++ encWord [] ++ rem8 := by
              dsimp only [s8, s7, s6, s5, s4]
              rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                supd_ne12 _ (by decide), supd_ne12 _ (by decide), hs3_8]
            dsimp only [sNext, s14, s13, s12, s11, s10, s9, outState12]
            rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
              supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
              supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hs8_8]
          have hNext_9 : sNext sr9 = encWordList tls ++ encWord [] ++ rem9 := by
            have hs4_9 : s4 sr9 = encWordList tls ++ encWord [] ++ rem9 := by
              dsimp only [s4]
              rw [supd_ne12 _ (by decide), supd_self12]
            have hs8_9 : s8 sr9 = encWordList tls ++ encWord [] ++ rem9 := by
              dsimp only [s8, s7, s6, s5]
              rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hs4_9]
            dsimp only [sNext, s14, s13, s12, s11, s10, s9, outState12]
            rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
              supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
              supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), hs8_9]
          have hNext_10 : sNext sr10 = encWord prev' ++ rem10 := by
            dsimp only [sNext, s14, s13]
            rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_self12]
          have hNext_base : supd (supd (supd (supd sNext sr4 []) sr8 rem8) sr9 rem9) sr10 rem10 = s0 := by
            rw [← hsbase]
            funext i
            by_cases hi10 : i = sr10
            · subst hi10; simp [supd]
            · by_cases hi9 : i = sr9
              · subst hi9; simp [supd, hi10]
              · by_cases hi8 : i = sr8
                · subst hi8; simp [supd, hi10, hi9]
                · by_cases hi4 : i = sr4
                  · subst hi4; simp [supd, hi10, hi9, hi8]
                  · have hL : (supd (supd (supd (supd sNext sr4 []) sr8 rem8) sr9 rem9) sr10 rem10) i = sNext i := by
                      simp [supd, hi10, hi9, hi8, hi4]
                    have hR : (supd (supd (supd (supd s sr4 []) sr8 rem8) sr9 rem9) sr10 rem10) i = s i := by
                      simp [supd, hi10, hi9, hi8, hi4]
                    rw [hL, hR]
                    by_cases hi0 : i = sr0
                    · subst hi0; rw [hc0]; dsimp only [sNext, s14]; rw [supd_ne12 _ (by decide), supd_self12]
                    · by_cases hi1 : i = sr1
                      · subst hi1; rw [hc1]; dsimp only [sNext, s14, s13, s12]
                        rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_self12]
                      · by_cases hi2 : i = sr2
                        · subst hi2; rw [hc2]; dsimp only [sNext, s14, s13, s12, s11, s10, s9, outState12]
                          rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                            supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                            supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                            hs8_clean.2.2.1]
                        · by_cases hi3 : i = sr3
                          · subst hi3; rw [hc3]; dsimp only [sNext, s14, s13, s12, s11, s10, s9, outState12]
                            rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                              supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                              supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                              hs8_clean.2.2.2.1]
                          · by_cases hi5 : i = sr5
                            · subst hi5
                              rw [hNext_5, h5]
                            · have hs8_other : s8 i = s i := by
                                dsimp only [s8, s7, s6, s5, s4, s3, s2, s1]
                                rw [supd_ne12 _ hi3, supd_ne12 _ hi1, supd_ne12 _ hi5, supd_ne12 _ hi5,
                                  supd_ne12 _ hi1, supd_ne12 _ hi10, supd_ne12 _ hi3, supd_ne12 _ hi9,
                                  supd_ne12 _ hi2, supd_ne12 _ hi2, supd_ne12 _ hi8, supd_ne12 _ hi4]
                              dsimp only [sNext, s14, s13, s12, s11, s10, s9, outState12]
                              rw [supd_ne12 _ hi4, supd_ne12 _ hi0, supd_ne12 _ hi10, supd_ne12 _ hi1,
                                supd_ne12 _ hi1, supd_ne12 _ hi5, supd_ne12 _ hi1, supd_ne12 _ hi5,
                                supd_ne12 _ hi0, hs8_other]
          have hrest := ih tls prev' sNext hNext_cl hNext_4 hNext_5 hNext_8 hNext_9 hNext_10
            hNext_base hlen htls_mem hprev'_len
          have hE_s1 : rtotalLen s1 ≤ M_step * (rtotalLen s0 + B_loc) + E_step := by
            have h0 := hMle s0 (Nat.le_add_right _ _)
            have hs_b : rtotalLen s ≤ rtotalLen s0 + B_loc := by
              rw [rtotalLen_eq_sum12 s, rtotalLen_eq_sum12 s0, ← hsbase]
              simp [supd, h4, h8, h9, h10, encWord_len, he3]
              dsimp only [B_loc]; omega
            have hl1 : rtotalLen s1 + 1 = rtotalLen s := by
              have h := rtotalLen_supd_eq s sr4 []
              rw [h4, List.length_singleton, List.length_nil, Nat.add_zero] at h
              unfold rtotalLen at *; omega
            exact hMle s1 (by unfold rtotalLen at *; omega)
          have hE_s : rtotalLen s ≤ M_step * (rtotalLen s0 + B_loc) + E_step := by
            refine hMle s ?_
            rw [rtotalLen_eq_sum12 s, rtotalLen_eq_sum12 s0, ← hsbase]
            simp [supd, h4, h8, h9, h10, encWord_len, he3]
            dsimp only [B_loc]; omega
          have hbody_step : RRun loop2Body s1 sNext (T_step + 14)
              (M_step * (rtotalLen s0 + B_loc) + E_step) := by
            have hraw := RRun.popFrameOk (pE := .nop) (by decide : sr8 ≠ sr2) h18 hpb2
            exact hraw.mono (by clear * -; omega) (by simp only [Nat.max_le]; exact ⟨hE_s1, le_rfl⟩)
          have hw := RRun.whileCons (p0 := loop2Body) (p1 := loop2Body) h4 hbody_step hrest
          have heval_eq : evalWordRecStack step0 step1 ρ prev (b :: bs) (tl :: tls) =
              evalWordRecStack step0 step1 ρ prev' bs tls := by
            cases b <;> rfl
          rw [← heval_eq] at hw
          have hrest_le : M_step * (rtotalLen s0 + (3 * bs.length + 1) + (encWordList tls).length +
              4 * B_prev + 4 * B_tl + 12) + E_step ≤
              M_step * (rtotalLen s0 + B_loc) + E_step := by
            apply Nat.add_le_add_right
            apply Nat.mul_le_mul_left
            dsimp only [B_loc]
            omega
          have hmul : (bs.length + 1) * (T_step + 15) =
              bs.length * (T_step + 15) + (T_step + 15) := by ring
          have hbody_eq : rtotalLen s0 + B_loc =
              rtotalLen s0 + (3 * (b :: bs).length + 1) + (encWordList (tl :: tls)).length +
                4 * B_prev + 4 * B_tl + 12 := by
            dsimp only [B_loc]; simp only [List.length_cons]; ring
          have hE_s' : rtotalLen s ≤ M_step * (rtotalLen s0 + (3 * (b :: bs).length + 1) +
              (encWordList (tl :: tls)).length + 4 * B_prev + 4 * B_tl + 12) + E_step := by
            rw [← hbody_eq]; exact hE_s
          have hbody_le : M_step * (rtotalLen s0 + B_loc) + E_step ≤
              M_step * (rtotalLen s0 + (3 * (b :: bs).length + 1) +
                (encWordList (tl :: tls)).length + 4 * B_prev + 4 * B_tl + 12) + E_step := by
            rw [hbody_eq]
          refine hw.mono (by simp only [List.length_cons, hmul]; clear * -; omega) ?_
          simp only [Nat.max_le]
          exact ⟨hE_s', hbody_le, by rw [← hbody_eq]; exact hrest_le⟩

/-- Uniform maximum over a `Fin k`-indexed family of `(M, C, D)` triples. -/
theorem pspace_finRange_poly_bound {α : Type} (k : Nat) (f : Fin k → α)
    (mFn cFn dFn : α → Nat) (hm : ∀ a, 1 ≤ mFn a) (hc : ∀ a, 1 ≤ cFn a) :
    ∃ M C D : Nat, 1 ≤ M ∧ 1 ≤ C ∧
      ∀ i : Fin k, mFn (f i) ≤ M ∧ cFn (f i) ≤ C ∧ dFn (f i) ≤ D := by
  induction k with
  | zero => exact ⟨1, 1, 0, le_rfl, le_rfl, fun i => Fin.elim0 i⟩
  | succ k ih =>
      obtain ⟨Mr, Cr, Dr, hMr, hCr, hr⟩ := ih (fun i => f i.succ)
      refine ⟨max (mFn (f 0)) Mr, max (cFn (f 0)) Cr, max (dFn (f 0)) Dr,
        le_trans (hm _) (Nat.le_max_left _ _), le_trans (hc _) (Nat.le_max_left _ _), ?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _⟩
      | succ j =>
          have hj := hr j
          exact ⟨le_trans hj.1 (Nat.le_max_right _ _),
            le_trans hj.2.1 (Nat.le_max_right _ _),
            le_trans hj.2.2 (Nat.le_max_right _ _)⟩

/-- `(List.finRange k).map f = List.ofFn f`. -/
theorem pspace_map_finRange_eq_ofFn {α : Type} {k : Nat} (f : Fin k → α) :
    (List.finRange k).map f = List.ofFn f := by
  simp [List.ofFn_eq_map]

/-- Uniform elementwise bound on `(xs.map f).sum`. -/
theorem tier1_sum_map_le_const {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (hf : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := hf x (by simp)
      have hr := ih (fun y hy => hf y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have : (xs.length + 1) * B = B + xs.length * B := by ring
      omega

/-- Equivalence `(xs.map f).sum = xs.foldl (fun acc x => acc + f x) 0`. -/
theorem tier1_map_sum_eq_foldl {α : Type} (xs : List α) (f : α → Nat) :
    (xs.map f).sum = xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.foldl_cons, Nat.zero_add]
      rw [pspace_foldl_add_eq xs f (f x), ih]

/-- Uniform elementwise bound on `xs.foldl (fun acc x => max acc (f x)) a`. -/
theorem tier1_foldl_max_le_const {α : Type} (xs : List α) (f : α → Nat) (a B : Nat)
    (ha : a ≤ B) (hf : ∀ x ∈ xs, f x ≤ B) :
    xs.foldl (fun acc x => max acc (f x)) a ≤ B := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
      simp only [List.foldl_cons]
      exact ih _ (max_le ha (hf x (by simp))) (fun y hy => hf y (by simp [hy]))

/-- Polynomial time and space compilation correctness for `.comp` nodes. -/
private theorem compileTier1_comp_run {Γ Δ : List Nat} {r : Nat}
    (h : TieredWordProg Δ r) (args : ∀ i : Fin Δ.length, TieredWordProg Γ Δ[i])
    (hh_run : ∃ M C D : Nat, 1 ≤ M ∧ 1 ≤ C ∧ ∀ (ρ : TierEnv Δ) (s : RState 12) (rem5 : Word),
      CleanScratch12 s → s sr5 = encWordVec ρ ++ rem5 →
      RRun (compileTier1 h) s (outState12 s (evalTiered h ρ))
        (C * (sumTierAll ρ + 1) ^ D) (M * rtotalLen s + C * (sumTierAll ρ + 1) ^ D))
    (ihA_run : ∀ i : Fin Δ.length, ∃ M C D : Nat, 1 ≤ M ∧ 1 ≤ C ∧
      ∀ (ρ : TierEnv Γ) (s : RState 12) (rem5 : Word),
        CleanScratch12 s → s sr5 = encWordVec ρ ++ rem5 →
        RRun (compileTier1 (args i)) s (outState12 s (evalTiered (args i) ρ))
          (C * (sumTierAll ρ + 1) ^ D) (M * rtotalLen s + C * (sumTierAll ρ + 1) ^ D)) :
    ∃ M C D : Nat, 1 ≤ M ∧ 1 ≤ C ∧ ∀ (ρ : TierEnv Γ) (s : RState 12) (rem5 : Word),
      CleanScratch12 s → s sr5 = encWordVec ρ ++ rem5 →
      RRun (compileTier1 (.comp h args)) s (outState12 s (evalTiered (.comp h args) ρ))
        (C * (sumTierAll ρ + 1) ^ D) (M * rtotalLen s + C * (sumTierAll ρ + 1) ^ D) := by
  obtain ⟨Mh, ch, dh, hMh, hch, hh⟩ := hh_run
  obtain ⟨chL, dhL, hchL, hhL⟩ := tieredWordProg_poly_bound h
  have ihA := ihA_run
  choose mArg cArg dArg hmArg hcArg hArg using ihA
  obtain ⟨Ma, Ca, Da, hMa, hCa, hA_mem⟩ :=
    pspace_finRange_poly_bound Δ.length (fun i => i) mArg cArg dArg hmArg hcArg
  have ihL := fun i : Fin Δ.length => tieredWordProg_poly_bound (args i)
  choose cOut dOut hcOut hOut using ihL
  obtain ⟨_, Cout, Dout, _, hCout, hOut_mem⟩ :=
    pspace_finRange_poly_bound Δ.length (fun i => i) (fun _ => 1) cOut dOut (fun _ => le_rfl) hcOut
  obtain ⟨Chc, Dhc, hChc, hhc⟩ := pspace_poly_comp_bound hch dh (Δ.length * Cout) Dout
  obtain ⟨ChcL, DhcL, hChcL, hhcL⟩ := pspace_poly_comp_bound hchL dhL (Δ.length * Cout) Dout
  let M := max (3 * Ma) (max (2 * Mh) 3)
  let D := max Da (max Dout (max Dhc DhcL))
  let C := Δ.length * (Ca + 4) + Chc + ChcL + Ma * (2 * Δ.length * Cout + Δ.length + 3) +
    Mh * (2 * Δ.length * Cout + Δ.length + 2) + (3 * Ma + 2 * Mh + 4) *
    (2 * Δ.length * Cout + Δ.length + 1) + Ca + 8 * Cout + 12
  refine ⟨M, C, D, le_trans hMa (le_trans (by omega : Ma ≤ 3 * Ma) (Nat.le_max_left _ _)),
    by omega, fun ρ s rem5 hclean hs5 => ?_⟩
  simp only [compileTier1, evalTiered_comp]
  set L := sumTierAll ρ
  set newEnv : TierEnv Δ := fun i => evalTiered (args i) ρ
  have hOut_le : ∀ i : Fin Δ.length, (newEnv i).length ≤ Cout * (L + 1) ^ Dout := fun i => by
    have h1 := (hOut i ρ).1
    have hm := hOut_mem i
    exact le_trans h1 (le_trans (pspace_poly_mono_deg hm.2.2) (Nat.mul_le_mul_right _ hm.2.1))
  have hNewSum : sumTierAll newEnv ≤ Δ.length * (Cout * (L + 1) ^ Dout) := by
    unfold sumTierAll
    rw [← tier1_map_sum_eq_foldl]
    simpa [List.length_finRange] using
      tier1_sum_map_le_const (List.finRange Δ.length) (fun i => (newEnv i).length)
        (Cout * (L + 1) ^ Dout) fun i _ => hOut_le i
  have hOutH : (evalTiered h newEnv).length ≤ ChcL * (L + 1) ^ DhcL := by
    have h1 := (hhL newEnv).1
    have h2 := Nat.mul_le_mul_left chL (Nat.pow_le_pow_left (Nat.add_le_add_right hNewSum 1) dhL)
    have h3 := hhcL L
    have hmul : Δ.length * (Cout * (L + 1) ^ Dout) = (Δ.length * Cout) * (L + 1) ^ Dout := by ring
    rw [hmul] at h2
    omega
  let s1 := supd s sr10 (encWord (s sr5) ++ s sr10)
  have hs1_clean : CleanScratch12 s1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [s1, supd, hclean.1, hclean.2.1, hclean.2.2.1, hclean.2.2.2.1,
        hclean.2.2.2.2.1, hclean.2.2.2.2.2]
  have hp5 := RRun.pushFrame (by decide : sr5 ≠ sr10) s
  let Tp := Ca * (L + 1) ^ Da
  let ps : List (RProg 12 × Word × Nat × Nat) :=
    (List.finRange Δ.length).map fun i => (compileTier1 (args i), newEnv i, Tp, Tp)
  have hps_fst : ps.map Prod.fst = (List.finRange Δ.length).map fun i => compileTier1 (args i) := by
    simp [ps]
  have hps_val : ps.map (fun q => q.2.1) = List.ofFn newEnv := by
    simp only [ps, List.map_map, Function.comp_def]
    exact pspace_map_finRange_eq_ofFn newEnv
  have hps_run : ∀ q ∈ ps, ∀ (t : RState 12), CleanScratch12 t →
      t sr5 = s1 sr5 → t sr6 = s1 sr6 → t sr7 = s1 sr7 →
      RRun q.1 t (outState12 t q.2.1) q.2.2.1 (Ma * rtotalLen t + q.2.2.2) := by
    intro q hq t ht h5 _ _
    simp only [ps, List.mem_map] at hq
    rcases hq with ⟨i, _, rfl⟩
    have h5' : t sr5 = encWordVec ρ ++ rem5 := by
      rw [h5]; simp [s1, supd, hs5]
    have hr := hArg i ρ t rem5 ht h5'
    have hm := hA_mem i
    have hC_le : cArg i * (L + 1) ^ dArg i ≤ Tp :=
      le_trans (pspace_poly_mono_deg hm.2.2) (Nat.mul_le_mul_right _ hm.2.1)
    exact hr.mono hC_le (Nat.add_le_add (Nat.mul_le_mul_right _ hm.1) hC_le)
  have hevalArgs := pushArgsList_run Ma hMa ps s1 hs1_clean hps_run
  rw [hps_fst, hps_val] at hevalArgs
  let s2 := supd s1 sr10 (encWordList (List.ofFn newEnv).reverse ++ s1 sr10)
  let s3 := supd s2 sr5 []
  have hcl5 := RRun.clear sr5 s2
  have hs3_10 : s3 sr10 = encWordList (List.ofFn newEnv).reverse ++ (encWord (s sr5) ++ s sr10) := by
    simp [s3, s2, s1, supd]
  have hs3_5 : s3 sr5 = encWordList [] ++ [] := by simp [s3, supd, encWordList_nil]
  obtain ⟨tmpW, htmpW, hpp⟩ := popPushN_run (by decide : sr10 ≠ sr5) (by decide : sr10 ≠ sr1)
    (by decide : sr5 ≠ sr1) (List.ofFn newEnv).reverse (encWord (s sr5) ++ s sr10) [] [] s3
    hs3_10 hs3_5
  have hrev_len : (List.ofFn newEnv).reverse.length = Δ.length := by simp
  have hrev_rev : (List.ofFn newEnv).reverse.reverse = List.ofFn newEnv := List.reverse_reverse _
  rw [hrev_len] at hpp
  rw [hrev_rev] at hpp
  rw [maxWordList_reverse, maxWordList_ofFn] at hpp htmpW
  simp only [List.append_nil] at hpp
  let s4 :=
    supd (supd (supd s3 sr10 (encWord (s sr5) ++ s sr10))
      sr5 (encWordList (List.ofFn newEnv))) sr1 tmpW
  have hs3_1 : s3 sr1 = [] := by simp [s3, s2, s1, supd, hclean.2.1]
  rw [hs3_1, List.length_nil, Nat.zero_max] at hpp htmpW
  have hcl1 := RRun.clear sr1 s4
  have hcl2 := RRun.clear sr2 (supd s4 sr1 [])
  let s5 := supd (supd s4 sr1 []) sr2 []
  have hs5_clean : CleanScratch12 s5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [s5, s4, s3, s2, s1, supd, hclean.1, hclean.2.2.2.1, hclean.2.2.2.2.1, hclean.2.2.2.2.2]
  have hs5_5 : s5 sr5 = encWordVec newEnv ++ [] := by
    simp [s5, s4, supd, encWordVec]
  have hsub := hh newEnv s5 [] hs5_clean hs5_5
  let s6 := outState12 s5 (evalTiered h newEnv)
  let s7 := supd s6 sr5 []
  have hcl5b := RRun.clear sr5 s6
  have hs7_10 : s7 sr10 = encWord (s sr5) ++ s sr10 := by
    simp [s7, s6, outState12, s5, s4, supd]
  have hpf5 := RRun.popFrameOk (pE := .nop) (by decide : sr10 ≠ sr5) hs7_10 (RRun.nop _)
  have hsFin_eq : supd (supd s7 sr10 (s sr10)) sr5 (s sr5) = outState12 s (evalTiered h newEnv) := by
    funext i
    by_cases hi5 : i = sr5
    · subst hi5; simp [outState12, supd]
    · by_cases hi10 : i = sr10
      · subst hi10; simp [outState12, supd, hi5]
      · by_cases hi0 : i = sr0
        · subst hi0; simp [s7, s6, outState12, s5, s4, s3, s2, s1, supd]
        · by_cases hi1 : i = sr1
          · subst hi1; simp [s7, s6, outState12, s5, supd, hclean.2.1]
          · by_cases hi2 : i = sr2
            · subst hi2; simp [s7, s6, outState12, s5, supd, hclean.2.2.1]
            · simp [s7, s6, outState12, s5, s4, s3, s2, s1, supd, hi5, hi10, hi0, hi1, hi2]
  rw [hsFin_eq] at hpf5
  have hall := hp5.seq (hevalArgs.seq (hcl5.seq (hpp.seq (hcl1.seq (hcl2.seq (hsub.seq (hcl5b.seq hpf5)))))))
  have hsr5_le : (s sr5).length ≤ rtotalLen s := len_le_rtotalLen12 s sr5
  have hvec_len : (encWordVec newEnv).length ≤ 2 * Δ.length * (Cout * (L + 1) ^ Dout) + Δ.length := by
    have hmul : 2 * (Δ.length * (Cout * (L + 1) ^ Dout)) = 2 * Δ.length * (Cout * (L + 1) ^ Dout) := by ring
    rw [encWordVec_length_eq]; omega
  have hs1_len : rtotalLen s1 ≤ 3 * rtotalLen s + 1 := by
    rw [rtotalLen_eq_sum12 s1, rtotalLen_eq_sum12 s]
    simp [s1, supd, encWord_len]; omega
  have hrev_vec : (encWordList (List.ofFn newEnv).reverse).length = (encWordVec newEnv).length := by
    simpa [encWordVec] using encWordList_rev_length (List.ofFn newEnv)
  have hmax_vec : maxWordVec newEnv ≤ Cout * (L + 1) ^ Dout := pspace_maxWordVec_le hOut_le
  have hs2_len : rtotalLen s2 ≤ 3 * rtotalLen s + 1 + (encWordVec newEnv).length := by
    rw [rtotalLen_eq_sum12 s2, rtotalLen_eq_sum12 s]
    simp [s2, s1, supd, encWord_len, hrev_vec]; omega
  have hs3_len : rtotalLen s3 ≤ 2 * rtotalLen s + 1 + (encWordVec newEnv).length := by
    rw [rtotalLen_eq_sum12 s3, rtotalLen_eq_sum12 s]
    simp [s3, s2, s1, supd, encWord_len, hrev_vec]; omega
  have hs4_len : rtotalLen s4 ≤ 2 * rtotalLen s + 1 + (encWordVec newEnv).length + tmpW.length := by
    rw [rtotalLen_eq_sum12 s4, rtotalLen_eq_sum12 s]
    simp [s4, s3, s2, s1, supd, encWord_len, hclean.2.1, encWordVec]; omega
  have hs5_len : rtotalLen s5 ≤ 2 * rtotalLen s + 1 + (encWordVec newEnv).length := by
    rw [rtotalLen_eq_sum12 s5, rtotalLen_eq_sum12 s]
    simp [s5, s4, s3, s2, s1, supd, encWord_len, hclean.2.1, hclean.2.2.1, encWordVec]; omega
  have hs6_len : rtotalLen s6 ≤ 2 * rtotalLen s + 1 + (encWordVec newEnv).length +
      (evalTiered h newEnv).length := by
    rw [rtotalLen_outState12 _ hs5_clean.1]; omega
  have hs7_len : rtotalLen s7 ≤ 2 * rtotalLen s + 1 + (encWordVec newEnv).length +
      (evalTiered h newEnv).length :=
    le_trans (rtotalLen_supd_clear s6 sr5) hs6_len
  have hs8_len : rtotalLen (outState12 s (evalTiered h newEnv)) ≤ rtotalLen s + (evalTiered h newEnv).length := by
    rw [rtotalLen_outState12 _ hclean.1]
  have hps_len : ps.length = Δ.length := by simp [ps]
  have hT_args : (ps.map fun q => q.2.2.1 + 2).sum ≤ Δ.length * (Tp + 2) := by
    calc (ps.map fun q => q.2.2.1 + 2).sum ≤ ps.length * (Tp + 2) :=
        tier1_sum_map_le_const ps _ _ (fun q hq => by
          simp [ps] at hq; rcases hq with ⟨_, _, rfl⟩; dsimp only; omega)
      _ = Δ.length * (Tp + 2) := by rw [hps_len]
  have hV_args : (ps.map fun q => 2 * q.2.1.length + 1).sum ≤
      2 * Δ.length * (Cout * (L + 1) ^ Dout) + Δ.length := by
    calc (ps.map fun q => 2 * q.2.1.length + 1).sum ≤ ps.length * (2 * (Cout * (L + 1) ^ Dout) + 1) :=
        tier1_sum_map_le_const ps _ _ (fun q hq => by
          simp [ps] at hq; rcases hq with ⟨i, _, rfl⟩; dsimp only; have := hOut_le i; omega)
      _ = 2 * Δ.length * (Cout * (L + 1) ^ Dout) + Δ.length := by rw [hps_len]; ring
  have hE_args : (ps.map fun q => max q.2.2.2 (3 * q.2.1.length + 1)).foldl max 0 ≤
      max Tp (3 * (Cout * (L + 1) ^ Dout) + 1) := by
    apply tier1_foldl_max_le_const
    · exact Nat.zero_le _
    · intro x hx
      simp only [List.mem_map] at hx
      rcases hx with ⟨q, hq, rfl⟩
      simp only [ps, List.mem_map] at hq
      rcases hq with ⟨i, _, rfl⟩
      dsimp only
      have := hOut_le i
      exact max_le (Nat.le_max_left _ _) (le_trans (by omega) (Nat.le_max_right _ _))
  have hT_sub : ch * (sumTierAll newEnv + 1) ^ dh ≤ Chc * (L + 1) ^ Dhc := by
    have h1 := Nat.mul_le_mul_left ch (Nat.pow_le_pow_left (Nat.add_le_add_right hNewSum 1) dh)
    have hmul : Δ.length * (Cout * (L + 1) ^ Dout) = (Δ.length * Cout) * (L + 1) ^ Dout := by ring
    rw [hmul] at h1
    exact le_trans h1 (hhc L)
  have mTa : Tp ≤ Ca * (L + 1) ^ D := pspace_poly_mono_deg (Nat.le_max_left _ _)
  have mCo : Cout * (L + 1) ^ Dout ≤ Cout * (L + 1) ^ D :=
    pspace_poly_mono_deg (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have mHc : Chc * (L + 1) ^ Dhc ≤ Chc * (L + 1) ^ D :=
    pspace_poly_mono_deg (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _)
      (Nat.le_max_right _ _)))
  have mHcL : ChcL * (L + 1) ^ DhcL ≤ ChcL * (L + 1) ^ D :=
    pspace_poly_mono_deg (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _)
      (Nat.le_max_right _ _)))
  have hpow : 1 ≤ (L + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos L)
  have hM_3Ma : 3 * Ma * rtotalLen s ≤ M * rtotalLen s :=
    Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
  have hM_2Mh : 2 * Mh * rtotalLen s ≤ M * rtotalLen s :=
    Nat.mul_le_mul_right _ (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hM_3 : 3 * rtotalLen s ≤ M * rtotalLen s :=
    Nat.mul_le_mul_right _ (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hM_2 : 2 * rtotalLen s ≤ M * rtotalLen s := by omega
  have hM_1 : rtotalLen s ≤ M * rtotalLen s := by omega
  have hs3_tmp_eq : rtotalLen (supd s3 sr1 []) = rtotalLen s3 := by rw [supd_eq_self12 s3 hs3_1]
  rw [hs3_tmp_eq] at hpp
  have hMa_1 : Ma * rtotalLen s1 ≤ M * rtotalLen s + Ma := by
    have := Nat.mul_le_mul_left Ma hs1_len
    have : Ma * (3 * rtotalLen s + 1) = 3 * Ma * rtotalLen s + Ma := by ring
    omega
  have hMa_V : Ma * (ps.map fun q => 2 * q.2.1.length + 1).sum ≤
      Ma * (2 * Δ.length * Cout + Δ.length) * (L + 1) ^ D := by
    have hV_D : 2 * Δ.length * (Cout * (L + 1) ^ Dout) + Δ.length ≤
        (2 * Δ.length * Cout + Δ.length) * (L + 1) ^ D := by
      have hexp : (2 * Δ.length * Cout + Δ.length) * (L + 1) ^ D =
          2 * Δ.length * (Cout * (L + 1) ^ D) + Δ.length * (L + 1) ^ D := by ring
      have hmD : Δ.length * 1 ≤ Δ.length * (L + 1) ^ D := Nat.mul_le_mul_left _ hpow
      have hmC : 2 * Δ.length * (Cout * (L + 1) ^ Dout) ≤ 2 * Δ.length * (Cout * (L + 1) ^ D) :=
        Nat.mul_le_mul_left _ mCo
      omega
    have h1 : Ma * (ps.map fun q => 2 * q.2.1.length + 1).sum ≤
        Ma * ((2 * Δ.length * Cout + Δ.length) * (L + 1) ^ D) :=
      Nat.mul_le_mul_left Ma (le_trans hV_args hV_D)
    exact le_trans h1 (le_of_eq (by ring))
  have hMh_5 : Mh * rtotalLen s5 ≤ M * rtotalLen s +
      Mh * (2 * Δ.length * Cout + Δ.length + 1) * (L + 1) ^ D := by
    have h1 := Nat.mul_le_mul_left Mh hs5_len
    have h2 : Mh * (2 * rtotalLen s + 1 + (encWordVec newEnv).length) =
        2 * Mh * rtotalLen s + Mh * (1 + (encWordVec newEnv).length) := by ring
    have h3 : 1 + (encWordVec newEnv).length ≤ (2 * Δ.length * Cout + Δ.length + 1) * (L + 1) ^ D := by
      have hexp : (2 * Δ.length * Cout + Δ.length + 1) * (L + 1) ^ D =
          2 * Δ.length * (Cout * (L + 1) ^ D) + (Δ.length + 1) * (L + 1) ^ D := by ring
      have hmD : (Δ.length + 1) * 1 ≤ (Δ.length + 1) * (L + 1) ^ D := Nat.mul_le_mul_left _ hpow
      have hmC : 2 * Δ.length * (Cout * (L + 1) ^ Dout) ≤ 2 * Δ.length * (Cout * (L + 1) ^ D) :=
        Nat.mul_le_mul_left _ mCo
      omega
    have h4 := Nat.mul_le_mul_left Mh h3
    have h5 : Mh * ((2 * Δ.length * Cout + Δ.length + 1) * (L + 1) ^ D) =
        Mh * (2 * Δ.length * Cout + Δ.length + 1) * (L + 1) ^ D := by ring
    omega
  have hC_time : 1 + (ps.map fun q => q.2.2.1 + 2).sum + 1 + 2 * Δ.length + 2 +
      ch * (sumTierAll newEnv + 1) ^ dh + 2 ≤ C * (L + 1) ^ D := by
    have h1 : Δ.length * (Tp + 2) ≤ Δ.length * (Ca * (L + 1) ^ D + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have h_d2 : Δ.length * (Ca * (L + 1) ^ D + 2) + 2 * Δ.length ≤
        Δ.length * (Ca + 4) * (L + 1) ^ D := by
      have hexp : Δ.length * (Ca + 4) * (L + 1) ^ D =
          Δ.length * (Ca * (L + 1) ^ D) + 4 * Δ.length * (L + 1) ^ D := by ring
      have hmD : 4 * Δ.length * 1 ≤ 4 * Δ.length * (L + 1) ^ D := Nat.mul_le_mul_left _ hpow
      have h_dm : Δ.length * (Ca * (L + 1) ^ D + 2) =
          Δ.length * (Ca * (L + 1) ^ D) + 2 * Δ.length := by ring
      omega
    have h2 : Δ.length * (Ca + 4) * (L + 1) ^ D + Chc * (L + 1) ^ D + 8 * (L + 1) ^ D ≤
        C * (L + 1) ^ D := by
      have hm := Nat.mul_le_mul_right ((L + 1) ^ D)
        (show Δ.length * (Ca + 4) + Chc + 8 ≤ C by dsimp only [C]; omega)
      have hexp : (Δ.length * (Ca + 4) + Chc + 8) * (L + 1) ^ D =
          Δ.length * (Ca + 4) * (L + 1) ^ D + Chc * (L + 1) ^ D + 8 * (L + 1) ^ D := by ring
      omega
    omega
  have hC_en : (Ma * (2 * Δ.length * Cout + Δ.length + 3) +
      Mh * (2 * Δ.length * Cout + Δ.length + 2) +
      (3 * Ma + 2 * Mh + 4) * (2 * Δ.length * Cout + Δ.length + 1) +
      Chc + ChcL + Ca + 8 * Cout + 12) * (L + 1) ^ D ≤ C * (L + 1) ^ D :=
    Nat.mul_le_mul_right ((L + 1) ^ D)
      (show Ma * (2 * Δ.length * Cout + Δ.length + 3) +
        Mh * (2 * Δ.length * Cout + Δ.length + 2) +
        (3 * Ma + 2 * Mh + 4) * (2 * Δ.length * Cout + Δ.length + 1) +
        Chc + ChcL + Ca + 8 * Cout + 12 ≤ C by dsimp only [C]; omega)
  have hvec_D : (encWordVec newEnv).length ≤ (2 * Δ.length * Cout + Δ.length) * (L + 1) ^ D := by
    have hexp : (2 * Δ.length * Cout + Δ.length) * (L + 1) ^ D =
        2 * Δ.length * (Cout * (L + 1) ^ D) + Δ.length * (L + 1) ^ D := by ring
    have hmD : Δ.length * 1 ≤ Δ.length * (L + 1) ^ D := Nat.mul_le_mul_left _ hpow
    have hmC : 2 * Δ.length * (Cout * (L + 1) ^ Dout) ≤ 2 * Δ.length * (Cout * (L + 1) ^ D) :=
      Nat.mul_le_mul_left _ mCo
    omega
  have hmul_3Ma : (2 * Δ.length * Cout + Δ.length + 1) * (L + 1) ^ D ≤
      (3 * Ma + 2 * Mh + 4) * (2 * Δ.length * Cout + Δ.length + 1) * (L + 1) ^ D := by
    have h1 : 1 * ((2 * Δ.length * Cout + Δ.length + 1) * (L + 1) ^ D) ≤
        (3 * Ma + 2 * Mh + 4) * ((2 * Δ.length * Cout + Δ.length + 1) * (L + 1) ^ D) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (3 * Ma + 2 * Mh + 4) * ((2 * Δ.length * Cout + Δ.length + 1) * (L + 1) ^ D) =
        (3 * Ma + 2 * Mh + 4) * (2 * Δ.length * Cout + Δ.length + 1) * (L + 1) ^ D := by ring
    omega
  have hMa_1_pow : Ma ≤ Ma * (L + 1) ^ D := by
    have := Nat.mul_le_mul_left Ma hpow; omega
  have hMa_bnd : Ma * (2 * Δ.length * Cout + Δ.length) * (L + 1) ^ D + 3 * Ma * (L + 1) ^ D =
      Ma * (2 * Δ.length * Cout + Δ.length + 3) * (L + 1) ^ D := by ring
  have hV_add_1 : (2 * Δ.length * Cout + Δ.length) * (L + 1) ^ D + (L + 1) ^ D =
      (2 * Δ.length * Cout + Δ.length + 1) * (L + 1) ^ D := by ring
  have htmpW_D : tmpW.length ≤ Cout * (L + 1) ^ D := by omega
  have h_big_exp : (Ma * (2 * Δ.length * Cout + Δ.length + 3) +
      Mh * (2 * Δ.length * Cout + Δ.length + 2) +
      (3 * Ma + 2 * Mh + 4) * (2 * Δ.length * Cout + Δ.length + 1) +
      Chc + ChcL + Ca + 8 * Cout + 12) * (L + 1) ^ D =
      Ma * (2 * Δ.length * Cout + Δ.length + 3) * (L + 1) ^ D +
      Mh * (2 * Δ.length * Cout + Δ.length + 2) * (L + 1) ^ D +
      (3 * Ma + 2 * Mh + 4) * (2 * Δ.length * Cout + Δ.length + 1) * (L + 1) ^ D +
      Chc * (L + 1) ^ D + ChcL * (L + 1) ^ D + Ca * (L + 1) ^ D +
      8 * (Cout * (L + 1) ^ D) + 12 * (L + 1) ^ D := by ring
  have h_all_sum :
      Ma * (2 * Δ.length * Cout + Δ.length + 3) * (L + 1) ^ D +
        Mh * (2 * Δ.length * Cout + Δ.length + 2) * (L + 1) ^ D +
        (3 * Ma + 2 * Mh + 4) * (2 * Δ.length * Cout + Δ.length + 1) * (L + 1) ^ D +
        Chc * (L + 1) ^ D + ChcL * (L + 1) ^ D + Ca * (L + 1) ^ D +
        8 * (Cout * (L + 1) ^ D) + 12 * (L + 1) ^ D ≤ C * (L + 1) ^ D := by
    rw [← h_big_exp]; exact hC_en
  have hMa_1_3 : Ma ≤ 3 * Ma * (L + 1) ^ D := by
    have h1 : 1 * (Ma * (L + 1) ^ D) ≤ 3 * (Ma * (L + 1) ^ D) :=
      Nat.mul_le_mul_right _ (by decide)
    have h2 : 3 * (Ma * (L + 1) ^ D) = 3 * Ma * (L + 1) ^ D := by ring
    clear * - hMa_1_pow h1 h2; omega
  have hMh_bnd : Mh * (2 * Δ.length * Cout + Δ.length + 1) * (L + 1) ^ D ≤
      Mh * (2 * Δ.length * Cout + Δ.length + 2) * (L + 1) ^ D := by
    have h1 := Nat.mul_le_mul_left Mh
      (by clear * -; omega : 2 * Δ.length * Cout + Δ.length + 1 ≤ 2 * Δ.length * Cout + Δ.length + 2)
    exact Nat.mul_le_mul_right ((L + 1) ^ D) h1
  have hs4a_len : rtotalLen (supd s4 sr1 []) ≤ 2 * rtotalLen s + 1 + (encWordVec newEnv).length + tmpW.length :=
    le_trans (rtotalLen_supd_clear s4 sr1) hs4_len
  have hC_time' : 1 + ((ps.map fun q => q.2.2.1 + 2).sum +
      (1 + (2 * Δ.length + (1 + (1 + (ch * (sumTierAll newEnv + 1) ^ dh + (1 + (0 + 1)))))))) ≤
      C * (L + 1) ^ D := by
    clear * - hC_time; omega
  change RRun (compileTier1 (.comp h args)) s (outState12 s (evalTiered h newEnv))
    (C * (L + 1) ^ D) (M * rtotalLen s + C * (L + 1) ^ D)
  refine hall.mono hC_time' ?_
  simp only [Nat.max_le]
  repeat (first | apply And.intro | omega)

/-- Polynomial time and space compilation correctness for `.wordRec` nodes. -/
private theorem compileTier1_wordRec_run {Γ : List Nat} (j r : Nat) (hr : r ≤ j)
    (drv : TieredWordProg Γ (j + 1)) (base : TieredWordProg Γ r)
    (step0 step1 : TieredWordProg (r :: (j + 1) :: Γ) r)
    (hdrv_run : ∃ M C D : Nat, 1 ≤ M ∧ 1 ≤ C ∧ ∀ (ρ : TierEnv Γ) (s : RState 12) (rem5 : Word),
      CleanScratch12 s → s sr5 = encWordVec ρ ++ rem5 →
      RRun (compileTier1 drv) s (outState12 s (evalTiered drv ρ))
        (C * (sumTierAll ρ + 1) ^ D) (M * rtotalLen s + C * (sumTierAll ρ + 1) ^ D))
    (hbase_run : ∃ M C D : Nat, 1 ≤ M ∧ 1 ≤ C ∧ ∀ (ρ : TierEnv Γ) (s : RState 12) (rem5 : Word),
      CleanScratch12 s → s sr5 = encWordVec ρ ++ rem5 →
      RRun (compileTier1 base) s (outState12 s (evalTiered base ρ))
        (C * (sumTierAll ρ + 1) ^ D) (M * rtotalLen s + C * (sumTierAll ρ + 1) ^ D))
    (hs0_run : ∃ M C D : Nat, 1 ≤ M ∧ 1 ≤ C ∧
      ∀ (ρ : TierEnv (r :: (j + 1) :: Γ)) (s : RState 12) (rem5 : Word),
        CleanScratch12 s → s sr5 = encWordVec ρ ++ rem5 →
        RRun (compileTier1 step0) s (outState12 s (evalTiered step0 ρ))
          (C * (sumTierAll ρ + 1) ^ D) (M * rtotalLen s + C * (sumTierAll ρ + 1) ^ D))
    (hs1_run : ∃ M C D : Nat, 1 ≤ M ∧ 1 ≤ C ∧
      ∀ (ρ : TierEnv (r :: (j + 1) :: Γ)) (s : RState 12) (rem5 : Word),
        CleanScratch12 s → s sr5 = encWordVec ρ ++ rem5 →
        RRun (compileTier1 step1) s (outState12 s (evalTiered step1 ρ))
          (C * (sumTierAll ρ + 1) ^ D) (M * rtotalLen s + C * (sumTierAll ρ + 1) ^ D)) :
    ∃ M C D : Nat, 1 ≤ M ∧ 1 ≤ C ∧ ∀ (ρ : TierEnv Γ) (s : RState 12) (rem5 : Word),
      CleanScratch12 s → s sr5 = encWordVec ρ ++ rem5 →
      RRun (compileTier1 (.wordRec j r hr drv base step0 step1)) s
        (outState12 s (evalTiered (.wordRec j r hr drv base step0 step1) ρ))
        (C * (sumTierAll ρ + 1) ^ D) (M * rtotalLen s + C * (sumTierAll ρ + 1) ^ D) := by
  obtain ⟨Md, cd, dd, hMd, _, hdrv⟩ := hdrv_run
  obtain ⟨Mb, cb, db, hMb, _, hbase⟩ := hbase_run
  obtain ⟨Ms0, cs0, ds0, hMs0, hcs0, hs0⟩ := hs0_run
  obtain ⟨Ms1, cs1, ds1, hMs1, _, hs1⟩ := hs1_run
  obtain ⟨cdL, ddL, _, hdrvL⟩ := tieredWordProg_poly_bound drv
  obtain ⟨cbL, dbL, _, hbaseL⟩ := tieredWordProg_poly_bound base
  let ddL' := max ddL 1
  let cSt := (polyEnvTiered step0).coeff + (polyEnvTiered step1).coeff + 1
  let dSt := max (polyEnvTiered step0).deg (polyEnvTiered step1).deg
  obtain ⟨Cs, Ds, _, hS⟩ := pspace_poly_comp_bound (by dsimp only [cSt]; omega : 1 ≤ cSt) dSt (cdL + 1) ddL'
  let C_prev := cbL + 1 + cdL * Cs
  let D_prev := max dbL (max 1 (ddL' + Ds))
  let C_rho := C_prev + cdL + 1
  let D_rho := max D_prev ddL'
  let c_s := max cs0 cs1
  let d_s := max ds0 ds1
  let M_s := max Ms0 Ms1
  obtain ⟨Cstep, Dstep, _, hStepB⟩ := pspace_poly_comp_bound (by omega : 1 ≤ c_s) d_s C_rho D_rho
  let M := max Md (max Mb (max M_s 1))
  let D := max dd (max (2 * ddL') (max db (max Dstep (max D_prev (ddL' + Dstep)))))
  let C := cd + cb + cdL * Cstep + 15 * cdL + 5 * cdL +
    (Mb + M_s + 2) * (6 * (cdL + 1) ^ 2 + 4 * C_prev + 4 * cdL + 22) + Cstep + 22
  refine ⟨M, C, D, le_trans hMd (Nat.le_max_left _ _), by omega, fun ρ s rem5 hclean hs5 => ?_⟩
  simp only [compileTier1, evalTiered_wordRec]
  set L := sumTierAll ρ
  let w := evalTiered drv ρ
  let wB := cdL * (L + 1) ^ ddL'
  have hw_le : w.length ≤ wB :=
    le_trans (hdrvL ρ).1 (pspace_poly_mono_deg (Nat.le_max_left ddL 1))
  have hL_dd : L ≤ (L + 1) ^ ddL' := by
    have hd1 : 1 ≤ ddL' := Nat.le_max_right ddL 1
    have hp := Nat.pow_le_pow_right (by omega : 0 < L + 1) hd1
    simp only [Nat.pow_one] at hp
    omega
  let S_step := cSt * (wB + L + 1) ^ dSt
  have hS_le : S_step ≤ Cs * (L + 1) ^ Ds := by
    have h1 : wB + L ≤ (cdL + 1) * (L + 1) ^ ddL' := by dsimp only [wB]; nlinarith
    exact le_trans (Nat.mul_le_mul_left cSt (Nat.pow_le_pow_left (Nat.add_le_add_right h1 1) dSt)) (hS L)
  let B_prev := C_prev * (L + 1) ^ D_prev
  let prev0 := evalTiered base ρ
  have hprev0_le : prev0.length ≤ cbL * (L + 1) ^ dbL := (hbaseL ρ).1
  have hprev_base : max prev0.length L + w.reverse.length * S_step ≤ B_prev := by
    have m1 : cbL * (L + 1) ^ dbL ≤ cbL * (L + 1) ^ D_prev :=
      pspace_poly_mono_deg (Nat.le_max_left _ _)
    have m2 : L ≤ (L + 1) ^ D_prev := by
      have hd1 : 1 ≤ D_prev := le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hp := Nat.pow_le_pow_right (by omega : 0 < L + 1) hd1
      simp only [Nat.pow_one] at hp
      omega
    have m3 : w.reverse.length * S_step ≤ (cdL * Cs) * (L + 1) ^ D_prev := by
      rw [List.length_reverse]
      have hmul : cdL * (L + 1) ^ ddL' * (Cs * (L + 1) ^ Ds) =
          (cdL * Cs) * (L + 1) ^ (ddL' + Ds) := by rw [Nat.pow_add]; ring
      have m3a : w.length * S_step ≤ cdL * (L + 1) ^ ddL' * (Cs * (L + 1) ^ Ds) :=
        Nat.mul_le_mul hw_le hS_le
      have m3b : (cdL * Cs) * (L + 1) ^ (ddL' + Ds) ≤ (cdL * Cs) * (L + 1) ^ D_prev :=
        pspace_poly_mono_deg (le_trans (Nat.le_max_right 1 (ddL' + Ds))
          (Nat.le_max_right dbL (max 1 (ddL' + Ds))))
      omega
    have hC_exp : B_prev = cbL * (L + 1) ^ D_prev + (L + 1) ^ D_prev + (cdL * Cs) * (L + 1) ^ D_prev := by
      dsimp only [B_prev, C_prev]; ring
    omega
  have hrj : r < j + 1 := Nat.lt_succ_of_le hr
  have hne : j + 1 ≠ r := by omega
  have hStepLen : ∀ (step : TieredWordProg (r :: (j + 1) :: Γ) r) (prev tl : Word),
      tl.length ≤ wB →
      (polyEnvTiered step).coeff ≤ cSt → (polyEnvTiered step).deg ≤ dSt →
      (evalTiered step (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ))).length ≤
        S_step + max prev.length L := by
    intro step prev tl htl hc_le hd_le
    have hbnd := tieredWordProg_poly_len_bound step
      (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ))
    rw [sumTierGt_cons_eq', sumTierGt_cons_gt' hrj, maxTierEq_cons_eq', maxTierEq_cons_ne' hne] at hbnd
    have hg := sumTierGt_le_sumAll r ρ
    have hm := maxTierEq_le_sumAll r ρ
    have hev : (polyEnvTiered step).eval (tl.length + sumTierGt r ρ) ≤ S_step := by
      unfold PNP.PV1BoundedArithmetic.PolyBound.eval S_step
      exact le_trans (pspace_poly_mono_deg hd_le)
        (le_trans (Nat.mul_le_mul_right _ hc_le)
          (Nat.mul_le_mul_left cSt (Nat.pow_le_pow_left (by omega) dSt)))
    omega
  have hl0 : ∀ prev tl : Word, tl.length ≤ wB →
      (evalTiered step0 (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ))).length ≤
        S_step + max prev.length L := fun prev tl htl =>
    hStepLen step0 prev tl htl
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_max_left _ _)
  have hl1 : ∀ prev tl : Word, tl.length ≤ wB →
      (evalTiered step1 (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ))).length ≤
        S_step + max prev.length L := fun prev tl htl =>
    hStepLen step1 prev tl htl
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) (Nat.le_max_right _ _)
  have hStepRun : ∀ (step : TieredWordProg (r :: (j + 1) :: Γ) r)
      {M_i c_i d_i : Nat} (hMi : M_i ≤ M_s) (hci : c_i ≤ c_s) (hdi : d_i ≤ d_s)
      (hs_i : ∀ (ρ' : TierEnv (r :: (j + 1) :: Γ)) (t : RState 12) (rm : Word),
        CleanScratch12 t → t sr5 = encWordVec ρ' ++ rm →
        RRun (compileTier1 step) t (outState12 t (evalTiered step ρ'))
          (c_i * (sumTierAll ρ' + 1) ^ d_i) (M_i * rtotalLen t + c_i * (sumTierAll ρ' + 1) ^ d_i)),
      ∀ (t : RState 12) (prev tl : Word),
        CleanScratch12 t →
        t sr5 = encWordVec (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ)) ++ rem5 →
        prev.length ≤ B_prev → tl.length ≤ wB →
        RRun (compileTier1 step) t
          (outState12 t (evalTiered step (consTierEnv prev (consTierEnv tl ρ))))
          (Cstep * (L + 1) ^ Dstep) (M_s * rtotalLen t + Cstep * (L + 1) ^ Dstep) := by
    intro step M_i c_i d_i hMi hci hdi hs_i t prev tl ht ht5 hpr htl
    have hrun := hs_i (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ)) t rem5 ht ht5
    have hsum_rho : sumTierAll (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ)) ≤
        C_rho * (L + 1) ^ D_rho := by
      rw [sumTierAll_cons2_tier]
      have m1 : B_prev ≤ C_prev * (L + 1) ^ D_rho := pspace_poly_mono_deg (Nat.le_max_left _ _)
      have m2 : wB ≤ cdL * (L + 1) ^ D_rho := pspace_poly_mono_deg (Nat.le_max_right _ _)
      have m3 : L ≤ (L + 1) ^ D_rho :=
        le_trans hL_dd (Nat.pow_le_pow_right (by omega : 0 < L + 1) (Nat.le_max_right _ _))
      have hC_exp : C_rho * (L + 1) ^ D_rho =
          C_prev * (L + 1) ^ D_rho + cdL * (L + 1) ^ D_rho + (L + 1) ^ D_rho := by
        dsimp only [C_rho]; ring
      omega
    have hC_le : c_i * (sumTierAll (consTierEnv (t := r) prev (consTierEnv (t := j + 1) tl ρ)) + 1) ^ d_i ≤
        Cstep * (L + 1) ^ Dstep :=
      le_trans (pspace_poly_mono_deg hdi)
        (le_trans (Nat.mul_le_mul_right _ hci)
          (le_trans (Nat.mul_le_mul_left c_s (Nat.pow_le_pow_left (Nat.add_le_add_right hsum_rho 1) d_s))
            (hStepB L)))
    exact hrun.mono hC_le (Nat.add_le_add (Nat.mul_le_mul_right _ hMi) hC_le)
  have hS0 := hStepRun step0 (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) hs0
  have hS1 := hStepRun step1 (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _) hs1
  have hdr_run := hdrv ρ s rem5 hclean hs5
  change RRun _ _ _ (cd * (L + 1) ^ dd) (Md * rtotalLen s + cd * (L + 1) ^ dd) at hdr_run
  let s1 := outState12 s w
  have hcp := RRun.copyTo (by decide : sr0 ≠ sr1) s1
  have hs1_0 : s1 sr0 = w := supd_self12 _ _ _
  rw [hs1_0] at hcp
  let s1a := supd s1 sr1 w
  have hcl0 := RRun.clear sr0 s1a
  let s1b := supd s1a sr0 []
  have hpu8 := RRun.pushFrame (by decide : sr2 ≠ sr8) s1b
  have hs1b_2 : s1b sr2 = [] := by simp [s1b, s1a, s1, outState12, supd, hclean.2.2.1]
  have hs1b_8 : s1b sr8 = s sr8 := by simp [s1b, s1a, s1, outState12, supd]
  rw [hs1b_2, hs1b_8] at hpu8
  let s1c := supd s1b sr8 (encWord [] ++ s sr8)
  have hpu9 := RRun.pushFrame (by decide : sr2 ≠ sr9) s1c
  have hs1c_2 : s1c sr2 = [] := by simp [s1c, supd, hs1b_2]
  have hs1c_9 : s1c sr9 = s sr9 := by simp [s1c, s1b, s1a, s1, outState12, supd]
  rw [hs1c_2, hs1c_9] at hpu9
  let s2 := supd s1c sr9 (encWord [] ++ s sr9)
  have hs2_clean1 : CleanScratch12 (supd s2 sr1 []) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [s2, s1c, s1b, s1a, s1, outState12, supd, hclean.2.2.1, hclean.2.2.2.1,
        hclean.2.2.2.2.1, hclean.2.2.2.2.2]
  have hs2_1 : s2 sr1 = w := by simp [s2, s1c, s1b, s1a, s1, outState12, supd]
  have hs2_8 : s2 sr8 = encWordList [] ++ encWord [] ++ s sr8 := by simp [s2, s1c, supd, encWordList_nil]
  have hs2_9 : s2 sr9 = encWordList [] ++ encWord [] ++ s sr9 := by simp [s2, supd, encWordList_nil]
  have hloop1 := compileTier1_loop1_run w [] [] (s sr8) (s sr9) s2 hs2_clean1 hs2_1 hs2_8 hs2_9
  dsimp only at hloop1
  rw [List.append_nil, List.append_nil] at hloop1
  let s3 := supd (supd (supd s2 sr1 []) sr8 (encWordList (w.reverse.map fun b => [b]) ++ encWord [] ++ s sr8))
    sr9 (encWordList (revSuffixes w) ++ encWord [] ++ s sr9)
  have hs3_clean : CleanScratch12 s3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [s3, s2, s1c, s1b, s1a, s1, outState12, supd, hclean.2.2.1, hclean.2.2.2.1,
        hclean.2.2.2.2.1, hclean.2.2.2.2.2]
  have hs3_5 : s3 sr5 = encWordVec ρ ++ rem5 := by
    simp [s3, s2, s1c, s1b, s1a, s1, outState12, supd, hs5]
  have hbase_run := hbase ρ s3 rem5 hs3_clean hs3_5
  change RRun _ _ _ (cb * (L + 1) ^ db) (Mb * rtotalLen s3 + cb * (L + 1) ^ db) at hbase_run
  let s4 := outState12 s3 prev0
  have hpu10 := RRun.pushFrame (by decide : sr0 ≠ sr10) s4
  have hs4_0 : s4 sr0 = prev0 := supd_self12 _ _ _
  have hs4_10 : s4 sr10 = s sr10 := by
    simp [s4, outState12, s3, s2, s1c, s1b, s1a, s1, supd]
  rw [hs4_0, hs4_10] at hpu10
  let s4a := supd s4 sr10 (encWord prev0 ++ s sr10)
  have hcl0b := RRun.clear sr0 s4a
  let s4b := supd s4a sr0 []
  have hpb4 := RRun.pushBit sr4 false s4b
  have hs4b_4 : s4b sr4 = [] := by simp [s4b, s4a, s4, outState12, supd, hs3_clean.2.2.2.2.1]
  rw [hs4b_4] at hpb4
  let s5 := supd s4b sr4 [false]
  have hs5_clean4 : CleanScratch12 (supd s5 sr4 []) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [s5, s4b, s4a, s4, outState12, supd, hs3_clean.2.1, hs3_clean.2.2.1,
        hs3_clean.2.2.2.1, hs3_clean.2.2.2.2.2]
  have hs5_4 : s5 sr4 = [false] := supd_self12 _ _ _
  have hs5_5 : s5 sr5 = encWordVec ρ ++ rem5 := by simp [s5, s4b, s4a, s4, outState12, supd, hs3_5]
  have hs5_8 : s5 sr8 = encWordList (w.reverse.map fun b => [b]) ++ encWord [] ++ s sr8 := by
    simp [s5, s4b, s4a, s4, outState12, s3, supd]
  have hs5_9 : s5 sr9 = encWordList (revSuffixes w) ++ encWord [] ++ s sr9 := by
    simp [s5, s4b, s4a, s4, s3, outState12, supd]
  have hs5_10 : s5 sr10 = encWord prev0 ++ s sr10 := by simp [s5, s4b, s4a, supd]
  have hs5_base : supd (supd (supd (supd s5 sr4 []) sr8 (s sr8)) sr9 (s sr9)) sr10 (s sr10) = s := by
    funext i
    by_cases hi10 : i = sr10
    · subst hi10; simp [supd]
    · by_cases hi9 : i = sr9
      · subst hi9; simp [supd, hi10]
      · by_cases hi8 : i = sr8
        · subst hi8; simp [supd, hi10, hi9]
        · by_cases hi4 : i = sr4
          · subst hi4; simp [supd, hi10, hi9, hi8, hclean.2.2.2.2.1]
          · by_cases hi0 : i = sr0
            · subst hi0; simp [supd, s5, s4b, hclean.1]
            · by_cases hi1 : i = sr1
              · subst hi1; simp [supd, s5, s4b, s4a, s4, outState12, hs3_clean.2.1, hclean.2.1]
              · simp [supd, hi10, hi9, hi8, hi4, hi0, hi1, s5, s4b, s4a, s4, outState12,
                  s3, s2, s1c, s1b, s1a, s1]
  have hrev_rev_len : w.reverse.length = (revSuffixes w).length := by
    rw [List.length_reverse, revSuffixes_length]
  have hrev_mem : ∀ tl ∈ revSuffixes w, tl.length ≤ wB := fun tl htl =>
    le_trans (mem_le_maxWordList htl) (le_trans (revSuffixes_maxWordList w) hw_le)
  have hloop2 := compileTier1_loop2_run step0 step1 ρ rem5 (s sr8) (s sr9) (s sr10)
    wB S_step B_prev (Cstep * (L + 1) ^ Dstep) (Cstep * (L + 1) ^ Dstep) M_s
    (le_trans hMs0 (Nat.le_max_left _ _))
    s hclean hs5 rfl rfl rfl hS0 hS1 hl0 hl1
    w.reverse (revSuffixes w) prev0 s5 hs5_clean4 hs5_4 hs5_5 hs5_8 hs5_9 hs5_10 hs5_base
    hrev_rev_len hrev_mem hprev_base
  dsimp only at hloop2
  have hstack_eq : evalWordRecStack step0 step1 ρ prev0 w.reverse (revSuffixes w) =
      PNP.BellantoniCookFPCharacterization.evalWordRec prev0
        (fun tl p => evalTiered step0 (consTierEnv p (consTierEnv tl ρ)))
        (fun tl p => evalTiered step1 (consTierEnv p (consTierEnv tl ρ))) w := by
    have h := evalWordRecStack_rev step0 step1 ρ w prev0 [] [] rfl
    simpa [evalWordRecStack] using h
  rw [hstack_eq] at hloop2
  have hall := hdr_run.seq (hcp.seq (hcl0.seq (hpu8.seq (hpu9.seq (hloop1.seq
    (hbase_run.seq (hpu10.seq (hcl0b.seq (hpb4.seq hloop2)))))))))
  have enc_bits_len : (encWordList (w.reverse.map fun b => [b])).length = 3 * w.length := by
    have h1 : ∀ bs : List Bool, (encWordList (bs.map fun b => [b])).length = 3 * bs.length := by
      intro bs; induction bs with
      | nil => rfl
      | cons _ _ ihb => simp [encWordList_cons, ihb]; ring
    rw [h1, List.length_reverse]
  have enc_suf_len : (encWordList (revSuffixes w)).length ≤ 3 * (wB + 1) ^ 2 := by
    have h1 := encWordList_length_le_mul_max (revSuffixes w)
    have h2 := revSuffixes_maxWordList w
    have h3 := revSuffixes_length w
    have h4 : (2 * maxWordList (revSuffixes w) + 1) * (revSuffixes w).length ≤
        (2 * wB + 1) * wB := Nat.mul_le_mul (by omega) (by omega)
    have h5 : (2 * wB + 1) * wB ≤ (3 * (wB + 1)) * (wB + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h6 : (3 * (wB + 1)) * (wB + 1) = 3 * (wB + 1) ^ 2 := by ring
    omega
  have hs1_len : rtotalLen s1 = rtotalLen s + w.length := rtotalLen_outState12 s hclean.1 w
  have hs1a_len : rtotalLen s1a = rtotalLen s + 2 * w.length := by
    have h := rtotalLen_supd_eq s1 sr1 w
    have h11 : s1 sr1 = [] := by dsimp only [s1, outState12]; rw [supd_ne12 _ (by decide), hclean.2.1]
    change rtotalLen s1a + (s1 sr1).length = rtotalLen s1 + w.length at h
    rw [h11, List.length_nil, Nat.add_zero] at h
    unfold rtotalLen at *; omega
  have hs1b_len : rtotalLen s1b = rtotalLen s + w.length := by
    have h := rtotalLen_supd_eq s1a sr0 []
    have ha0 : s1a sr0 = w := by dsimp only [s1a]; rw [supd_ne12 _ (by decide), hs1_0]
    change rtotalLen s1b + (s1a sr0).length = rtotalLen s1a + [].length at h
    rw [ha0, List.length_nil, Nat.add_zero] at h
    unfold rtotalLen at *; omega
  have hs1c_len : rtotalLen s1c = rtotalLen s + w.length + 1 := by
    have h := rtotalLen_supd_eq s1b sr8 (encWord [] ++ s sr8)
    change rtotalLen s1c + (s1b sr8).length = rtotalLen s1b + (encWord [] ++ s sr8).length at h
    rw [hs1b_8, List.length_append, encWord_len, List.length_nil] at h
    unfold rtotalLen at *; omega
  have hs2_len : rtotalLen s2 = rtotalLen s + w.length + 2 := by
    have h := rtotalLen_supd_eq s1c sr9 (encWord [] ++ s sr9)
    change rtotalLen s2 + (s1c sr9).length = rtotalLen s1c + (encWord [] ++ s sr9).length at h
    rw [hs1c_9, List.length_append, encWord_len, List.length_nil] at h
    unfold rtotalLen at *; omega
  have hs3_len :
      rtotalLen s3 = rtotalLen s + 3 * w.length + 1 + (encWordList (revSuffixes w)).length + 1 := by
    let s2a := supd s2 sr1 []
    let s2b := supd s2a sr8 (encWordList (w.reverse.map fun b => [b]) ++ encWord [] ++ s sr8)
    have ha := rtotalLen_supd_eq s2 sr1 []
    have hb := rtotalLen_supd_eq s2a sr8 (encWordList (w.reverse.map fun b => [b]) ++ encWord [] ++ s sr8)
    have hc := rtotalLen_supd_eq s2b sr9 (encWordList (revSuffixes w) ++ encWord [] ++ s sr9)
    have h2a8 : s2a sr8 = encWord [] ++ s sr8 := by
      dsimp only [s2a, s2]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide)]; simp [s1c, supd]
    have h2b9 : s2b sr9 = encWord [] ++ s sr9 := by
      dsimp only [s2b, s2a, s2]; rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_self12]
    change rtotalLen s2a + (s2 sr1).length = rtotalLen s2 + [].length at ha
    change rtotalLen s2b + (s2a sr8).length = rtotalLen s2a + _ at hb
    change rtotalLen s3 + (s2b sr9).length = rtotalLen s2b + _ at hc
    rw [hs2_1, List.length_nil, Nat.add_zero] at ha
    simp only [List.length_append] at hb hc
    rw [h2a8, List.length_append, enc_bits_len, encWord_len, List.length_nil] at hb
    rw [h2b9, List.length_append, encWord_len, List.length_nil] at hc
    unfold rtotalLen at *; omega
  have hs4_len : rtotalLen s4 = rtotalLen s3 + prev0.length := rtotalLen_outState12 s3 hs3_clean.1 prev0
  have hs4a_len : rtotalLen s4a = rtotalLen s3 + 3 * prev0.length + 1 := by
    have h := rtotalLen_supd_eq s4 sr10 (encWord prev0 ++ s sr10)
    change rtotalLen s4a + (s4 sr10).length = rtotalLen s4 + _ at h
    rw [hs4_10, List.length_append, encWord_len] at h
    unfold rtotalLen at *; omega
  have hs4b_len : rtotalLen s4b = rtotalLen s3 + 2 * prev0.length + 1 := by
    have h := rtotalLen_supd_eq s4a sr0 []
    have ha0 : s4a sr0 = prev0 := by dsimp only [s4a]; rw [supd_ne12 _ (by decide), hs4_0]
    change rtotalLen s4b + (s4a sr0).length = rtotalLen s4a + [].length at h
    rw [ha0, List.length_nil, Nat.add_zero] at h
    unfold rtotalLen at *; omega
  have hs5_len : rtotalLen s5 = rtotalLen s3 + 2 * prev0.length + 2 := by
    have h := rtotalLen_supd_eq s4b sr4 [false]
    change rtotalLen s5 + (s4b sr4).length = rtotalLen s4b + [false].length at h
    rw [hs4b_4, List.length_nil, List.length_singleton] at h
    unfold rtotalLen at *; omega
  have hpow_D : 1 ≤ (L + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos L)
  have mwB : wB ≤ cdL * (L + 1) ^ D := by
    have h1 : cdL * (L + 1) ^ ddL' ≤ cdL * (L + 1) ^ D :=
      pspace_poly_mono_deg (le_trans (by clear * -; omega : ddL' ≤ 2 * ddL')
        (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    dsimp only [wB]; exact h1
  have mwB2 : (wB + 1) ^ 2 ≤ (cdL + 1) ^ 2 * (L + 1) ^ D := by
    have hpow_dd : 1 ≤ (L + 1) ^ ddL' := Nat.one_le_pow _ _ (Nat.succ_pos L)
    have h1 : wB + 1 ≤ (cdL + 1) * (L + 1) ^ ddL' := by
      dsimp only [wB]
      calc cdL * (L + 1) ^ ddL' + 1 ≤ cdL * (L + 1) ^ ddL' + (L + 1) ^ ddL' :=
            Nat.add_le_add_left hpow_dd _
        _ = (cdL + 1) * (L + 1) ^ ddL' := by ring
    have h2 := Nat.pow_le_pow_left h1 2
    rw [Nat.mul_pow, ← Nat.pow_mul] at h2
    have h3 : (cdL + 1) ^ 2 * (L + 1) ^ (ddL' * 2) ≤ (cdL + 1) ^ 2 * (L + 1) ^ D :=
      pspace_poly_mono_deg (le_trans (by clear * -; omega : ddL' * 2 ≤ 2 * ddL')
        (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    exact le_trans h2 h3
  have mPrev : B_prev ≤ C_prev * (L + 1) ^ D :=
    pspace_poly_mono_deg (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _)
      (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
  have mStep : Cstep * (L + 1) ^ Dstep ≤ Cstep * (L + 1) ^ D :=
    pspace_poly_mono_deg (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _)
      (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
  have md_t : cd * (L + 1) ^ dd ≤ cd * (L + 1) ^ D := pspace_poly_mono_deg (Nat.le_max_left _ _)
  have mb_t : cb * (L + 1) ^ db ≤ cb * (L + 1) ^ D :=
    pspace_poly_mono_deg (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _)
      (Nat.le_max_right _ _)))
  have mLoop2T : w.reverse.length * (Cstep * (L + 1) ^ Dstep + 15) ≤
      (cdL * Cstep + 15 * cdL) * (L + 1) ^ D := by
    rw [List.length_reverse]
    have h1 : w.length * (Cstep * (L + 1) ^ Dstep + 15) ≤
        cdL * (L + 1) ^ ddL' * (Cstep * (L + 1) ^ Dstep + 15) := Nat.mul_le_mul hw_le le_rfl
    have h2 : cdL * (L + 1) ^ ddL' * (Cstep * (L + 1) ^ Dstep + 15) =
        (cdL * Cstep) * (L + 1) ^ (ddL' + Dstep) + 15 * cdL * (L + 1) ^ ddL' := by
      rw [Nat.pow_add]; ring
    have h3 : (cdL * Cstep) * (L + 1) ^ (ddL' + Dstep) ≤ (cdL * Cstep) * (L + 1) ^ D :=
      pspace_poly_mono_deg (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _)
        (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
    have h4 : (15 * cdL) * (L + 1) ^ ddL' ≤ (15 * cdL) * (L + 1) ^ D :=
      pspace_poly_mono_deg (le_trans (by clear * -; omega : ddL' ≤ 2 * ddL')
        (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    have h5 : (cdL * Cstep) * (L + 1) ^ D + (15 * cdL) * (L + 1) ^ D =
        (cdL * Cstep + 15 * cdL) * (L + 1) ^ D := by ring
    clear * - h1 h2 h3 h4 h5; omega
  have mPrev0 : prev0.length ≤ B_prev :=
    le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_add_right _ _) hprev_base)
  have mM_d : Md ≤ M := Nat.le_max_left _ _
  have mM_b : Mb ≤ M := le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have mM_s : M_s ≤ M := le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have mM_1 : 1 ≤ M := le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hMd_s : Md * rtotalLen s ≤ M * rtotalLen s := Nat.mul_le_mul_right _ mM_d
  have hMb_s : Mb * rtotalLen s ≤ M * rtotalLen s := Nat.mul_le_mul_right _ mM_b
  have hMs_s : M_s * rtotalLen s ≤ M * rtotalLen s := Nat.mul_le_mul_right _ mM_s
  have h1_s : rtotalLen s ≤ M * rtotalLen s := Nat.le_mul_of_pos_left (rtotalLen s) mM_1
  have hC_sum :
      (cd + cb + cdL * Cstep + 15 * cdL + 5 * cdL + 15) * (L + 1) ^ D ≤ C * (L + 1) ^ D :=
    Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
  have hCt : cd * (L + 1) ^ dd + (1 + (1 + (1 + (1 + (5 * w.length + 1 +
      (cb * (L + 1) ^ db + (1 + (1 + (1 + (w.reverse.length * (Cstep * (L + 1) ^ Dstep + 15) + 7)))))))))) ≤
      C * (L + 1) ^ D := by
    have hlen_w : 5 * w.length ≤ 5 * cdL * (L + 1) ^ D := by
      calc 5 * w.length ≤ 5 * (cdL * (L + 1) ^ D) := by exact Nat.mul_le_mul_left 5 (le_trans hw_le mwB)
        _ = 5 * cdL * (L + 1) ^ D := by ring
    have h_exp : (cd + cb + cdL * Cstep + 15 * cdL + 5 * cdL + 15) * (L + 1) ^ D =
        cd * (L + 1) ^ D + cb * (L + 1) ^ D + (cdL * Cstep + 15 * cdL) * (L + 1) ^ D +
          5 * cdL * (L + 1) ^ D + 15 * (L + 1) ^ D := by ring
    have h_sum15 : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 7))))))) ≤ 15 * (L + 1) ^ D := by
      have h15 := Nat.mul_le_mul_left 15 hpow_D; exact le_trans (by decide) h15
    calc cd * (L + 1) ^ dd + (1 + (1 + (1 + (1 + (5 * w.length + 1 +
          (cb * (L + 1) ^ db + (1 + (1 + (1 + (w.reverse.length * (Cstep * (L + 1) ^ Dstep + 15) + 7))))))))))
        = cd * (L + 1) ^ dd + cb * (L + 1) ^ db +
            w.reverse.length * (Cstep * (L + 1) ^ Dstep + 15) + 5 * w.length +
            (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 7)))))))) := by ring
      _ ≤ cd * (L + 1) ^ D + cb * (L + 1) ^ D +
            (cdL * Cstep + 15 * cdL) * (L + 1) ^ D + 5 * cdL * (L + 1) ^ D + 15 * (L + 1) ^ D :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add md_t mb_t) mLoop2T) hlen_w) h_sum15
      _ = (cd + cb + cdL * Cstep + 15 * cdL + 5 * cdL + 15) * (L + 1) ^ D := h_exp.symm
      _ ≤ C * (L + 1) ^ D := hC_sum
  change RRun _ s (outState12 s (PNP.BellantoniCookFPCharacterization.evalWordRec prev0
      (fun tl p => evalTiered step0 (consTierEnv p (consTierEnv tl ρ)))
      (fun tl p => evalTiered step1 (consTierEnv p (consTierEnv tl ρ))) w))
    (C * (L + 1) ^ D) (M * rtotalLen s + C * (L + 1) ^ D)
  have hMb_mul : Mb * rtotalLen s3 ≤ M * rtotalLen s +
      Mb * (3 * (cdL + 1) ^ 2 + 3 * cdL + 2) * (L + 1) ^ D := by
    have hs3_bnd : rtotalLen s3 ≤ rtotalLen s + (3 * (cdL + 1) ^ 2 + 3 * cdL + 2) * (L + 1) ^ D := by
      have hexp : (3 * (cdL + 1) ^ 2 + 3 * cdL + 2) * (L + 1) ^ D =
          3 * ((cdL + 1) ^ 2 * (L + 1) ^ D) + 3 * (cdL * (L + 1) ^ D) + 2 * (L + 1) ^ D := by ring
      have hm1 := Nat.mul_le_mul_left 3 mwB2
      have hm2 := Nat.mul_le_mul_left 3 (le_trans hw_le mwB)
      have hm3 := Nat.mul_le_mul_left 2 hpow_D
      clear * - hs3_len enc_suf_len hexp hm1 hm2 hm3; omega
    have h1 := Nat.mul_le_mul_left Mb hs3_bnd
    have h1a : Mb * (rtotalLen s + (3 * (cdL + 1) ^ 2 + 3 * cdL + 2) * (L + 1) ^ D) =
        Mb * rtotalLen s + Mb * ((3 * (cdL + 1) ^ 2 + 3 * cdL + 2) * (L + 1) ^ D) :=
      Nat.mul_add Mb (rtotalLen s) ((3 * (cdL + 1) ^ 2 + 3 * cdL + 2) * (L + 1) ^ D)
    have h2 : Mb * ((3 * (cdL + 1) ^ 2 + 3 * cdL + 2) * (L + 1) ^ D) =
        Mb * (3 * (cdL + 1) ^ 2 + 3 * cdL + 2) * (L + 1) ^ D := by ring
    clear * - h1 h1a h2 hMb_s; omega
  have hMs_mul : M_s * (rtotalLen s + (3 * w.reverse.length + 1) + (encWordList (revSuffixes w)).length +
      4 * B_prev + 4 * wB + 12) ≤ M * rtotalLen s +
      M_s * (3 * (cdL + 1) ^ 2 + 4 * C_prev + 7 * cdL + 13) * (L + 1) ^ D := by
    rw [List.length_reverse]
    let rest := (3 * w.length + 1) + (encWordList (revSuffixes w)).length + 4 * B_prev + 4 * wB + 12
    have h1 : rtotalLen s + rest ≤
        rtotalLen s + (3 * (cdL + 1) ^ 2 + 4 * C_prev + 7 * cdL + 13) * (L + 1) ^ D := by
      have hexp : (3 * (cdL + 1) ^ 2 + 4 * C_prev + 7 * cdL + 13) * (L + 1) ^ D =
          3 * ((cdL + 1) ^ 2 * (L + 1) ^ D) + 4 * (C_prev * (L + 1) ^ D) +
            7 * (cdL * (L + 1) ^ D) + 13 * (L + 1) ^ D := by ring
      dsimp only [rest]
      omega
    have h2 := Nat.mul_le_mul_left M_s h1
    simp only [Nat.mul_add] at h2
    have h_assoc : rtotalLen s + (3 * w.length + 1) + (encWordList (revSuffixes w)).length +
        4 * B_prev + 4 * wB + 12 = rtotalLen s + rest := by dsimp only [rest]; ring
    have h3 : M_s * ((3 * (cdL + 1) ^ 2 + 4 * C_prev + 7 * cdL + 13) * (L + 1) ^ D) =
        M_s * (3 * (cdL + 1) ^ 2 + 4 * C_prev + 7 * cdL + 13) * (L + 1) ^ D := by ring
    rw [h_assoc, Nat.mul_add]
    clear * - h2 h3 hMs_s
    omega
  have h2w2 : 2 * (w.length + 1) * (w.length + 3) ≤ 6 * (cdL + 1) ^ 2 * (L + 1) ^ D := by
    have h3 : wB + 3 ≤ 3 * (wB + 1) := by clear * -; omega
    have hmul1 : 2 * (w.length + 1) ≤ 2 * (wB + 1) := by clear * - hw_le; omega
    have hmul2 : w.length + 3 ≤ 3 * (wB + 1) := by clear * - hw_le; omega
    have hmul := Nat.mul_le_mul hmul1 hmul2
    calc 2 * (w.length + 1) * (w.length + 3) ≤ 2 * (wB + 1) * (3 * (wB + 1)) := hmul
      _ = 6 * (wB + 1) ^ 2 := by ring
      _ ≤ 6 * ((cdL + 1) ^ 2 * (L + 1) ^ D) := Nat.mul_le_mul_left 6 mwB2
      _ = 6 * (cdL + 1) ^ 2 * (L + 1) ^ D := by ring
  have hC_en_big : (Mb + M_s + 2) * (6 * (cdL + 1) ^ 2 + 4 * C_prev + 4 * cdL + 22) * (L + 1) ^ D +
      (cd + cb + Cstep + 22) * (L + 1) ^ D ≤ C * (L + 1) ^ D := by
    have hm := Nat.mul_le_mul_right ((L + 1) ^ D)
      (show (Mb + M_s + 2) * (6 * (cdL + 1) ^ 2 + 4 * C_prev + 4 * cdL + 22) +
        (cd + cb + Cstep + 22) ≤ C by clear * -; dsimp only [C]; omega)
    rw [Nat.add_mul] at hm
    exact hm
  have hpoly_mb : Mb * (3 * (cdL + 1) ^ 2 + 3 * cdL + 2) ≤
      (Mb + M_s + 2) * (6 * (cdL + 1) ^ 2 + 4 * C_prev + 4 * cdL + 22) :=
    Nat.mul_le_mul (by clear * -; omega) (by clear * -; omega)
  have hpoly_ms : M_s * (3 * (cdL + 1) ^ 2 + 4 * C_prev + 7 * cdL + 13) ≤
      (Mb + M_s + 2) * (6 * (cdL + 1) ^ 2 + 4 * C_prev + 4 * cdL + 22) := by
    have hsq : cdL ≤ (cdL + 1) ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.le_trans (Nat.le_add_right cdL 1) (Nat.le_mul_of_pos_right (cdL + 1) (Nat.succ_pos cdL))
    have h1 : 3 * (cdL + 1) ^ 2 + 4 * C_prev + 7 * cdL + 13 ≤
        6 * (cdL + 1) ^ 2 + 4 * C_prev + 4 * cdL + 22 := by
      clear * - hsq; omega
    exact Nat.mul_le_mul (by clear * -; omega) h1
  have hcoef_mb := Nat.mul_le_mul_right ((L + 1) ^ D) hpoly_mb
  have hcoef_ms := Nat.mul_le_mul_right ((L + 1) ^ D) hpoly_ms
  have hcoef_3_2 : 3 * (cdL + 1) ^ 2 ≤
      (Mb + M_s + 2) * (6 * (cdL + 1) ^ 2 + 4 * C_prev + 4 * cdL + 22) := by
    have h_0 : 3 * (cdL + 1) ^ 2 ≤ 6 * (cdL + 1) ^ 2 :=
      Nat.mul_le_mul_right ((cdL + 1) ^ 2) (by decide : 3 ≤ 6)
    have h_1 : 1 * (3 * (cdL + 1) ^ 2) ≤
        (Mb + M_s + 2) * (6 * (cdL + 1) ^ 2 + 4 * C_prev + 4 * cdL + 22) :=
      Nat.mul_le_mul (by clear * -; omega) (by clear * - h_0; omega)
    clear * - h_1; omega
  have hcoef_6_2 : 6 * (cdL + 1) ^ 2 ≤
      (Mb + M_s + 2) * (6 * (cdL + 1) ^ 2 + 4 * C_prev + 4 * cdL + 22) := by
    have h_1 : 1 * (6 * (cdL + 1) ^ 2) ≤
        (Mb + M_s + 2) * (6 * (cdL + 1) ^ 2 + 4 * C_prev + 4 * cdL + 22) :=
      Nat.mul_le_mul (by clear * -; omega) (by clear * -; omega)
    clear * - h_1; omega
  have hcoef_3d := Nat.mul_le_mul_right ((L + 1) ^ D) hcoef_3_2
  have hcoef_6d := Nat.mul_le_mul_right ((L + 1) ^ D) hcoef_6_2
  have hbig_cd : cd * (L + 1) ^ dd ≤ (cd + cb + Cstep + 22) * (L + 1) ^ D := by
    have hm := Nat.mul_le_mul_right ((L + 1) ^ D) (by clear * -; omega : cd ≤ cd + cb + Cstep + 22)
    clear * - hm md_t; omega
  have hbig_cb : cb * (L + 1) ^ db ≤ (cd + cb + Cstep + 22) * (L + 1) ^ D := by
    have hm := Nat.mul_le_mul_right ((L + 1) ^ D) (by clear * -; omega : cb ≤ cd + cb + Cstep + 22)
    clear * - hm mb_t; omega
  have hbig_cs : Cstep * (L + 1) ^ Dstep ≤ (cd + cb + Cstep + 22) * (L + 1) ^ D := by
    have hm := Nat.mul_le_mul_right ((L + 1) ^ D) (by clear * -; omega : Cstep ≤ cd + cb + Cstep + 22)
    clear * - hm mStep; omega
  have hbig_w1 : 2 * w.length + 2 ≤ 4 * (L + 1) ^ D + 2 * (cdL * (L + 1) ^ D) := by
    clear * - hw_le mwB hpow_D; omega
  have hbig_p : 3 * prev0.length + 2 ≤ 4 * (C_prev * (L + 1) ^ D) + 2 * (L + 1) ^ D := by
    clear * - mPrev0 mPrev hpow_D; omega
  have hlin_s3 : (encWordList (revSuffixes w)).length + 3 * w.length + 2 ≤
      3 * ((cdL + 1) ^ 2 * (L + 1) ^ D) + 4 * cdL * (L + 1) ^ D + 2 * (L + 1) ^ D := by
    have h_1 : 3 * (cdL * (L + 1) ^ D) ≤ 4 * cdL * (L + 1) ^ D := by
      have hm := Nat.mul_le_mul_right ((L + 1) ^ D) (by clear * -; omega : 3 * cdL ≤ 4 * cdL)
      have hr : 3 * (cdL * (L + 1) ^ D) = 3 * cdL * (L + 1) ^ D := by ring
      clear * - hm hr; omega
    have h_2 : 3 * (wB + 1) ^ 2 ≤ 3 * ((cdL + 1) ^ 2 * (L + 1) ^ D) := Nat.mul_le_mul_left 3 mwB2
    clear * - enc_suf_len h_2 hw_le mwB hpow_D h_1; omega
  have hlin_p5 : 6 * ((cdL + 1) ^ 2 * (L + 1) ^ D) + 4 * cdL * (L + 1) ^ D +
      4 * (C_prev * (L + 1) ^ D) + 4 * (L + 1) ^ D ≤
      (Mb + M_s + 2) * (6 * (cdL + 1) ^ 2 + 4 * C_prev + 4 * cdL + 22) * (L + 1) ^ D := by
    have h_exp : 1 * (6 * (cdL + 1) ^ 2 + 4 * C_prev + 4 * cdL + 22) ≤
        (Mb + M_s + 2) * (6 * (cdL + 1) ^ 2 + 4 * C_prev + 4 * cdL + 22) :=
      Nat.mul_le_mul_right _ (by clear * -; omega)
    have h_expD := Nat.mul_le_mul_right ((L + 1) ^ D) h_exp
    have h_lhs : 1 * (6 * (cdL + 1) ^ 2 + 4 * C_prev + 4 * cdL + 22) * (L + 1) ^ D =
        6 * ((cdL + 1) ^ 2 * (L + 1) ^ D) + 4 * (C_prev * (L + 1) ^ D) +
          4 * cdL * (L + 1) ^ D + 22 * (L + 1) ^ D := by ring
    clear * - h_expD h_lhs; omega
  have h_a6 : 6 * ((cdL + 1) ^ 2 * (L + 1) ^ D) = 6 * (cdL + 1) ^ 2 * (L + 1) ^ D := by ring
  have h_a2cd : 2 * (cdL * (L + 1) ^ D) ≤ 4 * cdL * (L + 1) ^ D := by
    have h_1 := Nat.mul_le_mul_right ((L + 1) ^ D) (by clear * -; omega : 2 * cdL ≤ 4 * cdL)
    have h_2 : 2 * (cdL * (L + 1) ^ D) = 2 * cdL * (L + 1) ^ D := by ring
    clear * - h_1 h_2; omega
  have h_big_w1_4 : 2 * w.length + 2 ≤ 4 * (L + 1) ^ D + 4 * cdL * (L + 1) ^ D := by
    clear * - hbig_w1 h_a2cd; omega
  refine hall.mono hCt ?_
  simp only [Nat.max_le, List.length_nil]
  clear * - hMd_s hMb_s hMs_s h1_s hpow_D hw_le mwB mPrev0 mPrev md_t mb_t mStep
    enc_bits_len enc_suf_len hs1_len hs1a_len hs1b_len hs1c_len hs2_len hs3_len hs4_len hs4a_len hs4b_len hs5_len
    hMb_mul hMs_mul h2w2 hC_en_big hcoef_mb hcoef_ms hcoef_3d hcoef_6d hbig_cd hbig_cb hbig_cs
    hbig_w1 hbig_p hlin_s3 hlin_p5 h_a6 h_a2cd h_big_w1_4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **Polynomial Time & Space Correctness of `compileTier1` (`compileTier1_run`):**
Every predicative tiered word program `e : TieredWordProg Γ r` compiles to `compileTier1 e`,
evaluating `evalTiered e ρ` in register `sr0` while preserving `sr5..sr10` and scratch cleanliness,
with polynomial step count and linear-in-`rtotalLen` + polynomial energy bound. -/
theorem compileTier1_run :
    ∀ {Γ : List Nat} {r : Nat} (e : TieredWordProg Γ r),
      ∃ M C D : Nat, 1 ≤ M ∧ 1 ≤ C ∧ ∀ (ρ : TierEnv Γ) (s : RState 12) (rem5 : Word),
        CleanScratch12 s → s sr5 = encWordVec ρ ++ rem5 →
        RRun (compileTier1 e) s (outState12 s (evalTiered e ρ))
          (C * (sumTierAll ρ + 1) ^ D) (M * rtotalLen s + C * (sumTierAll ρ + 1) ^ D)
  | Γ, r, .nil _ _ => ⟨1, 1, 0, le_rfl, le_rfl, fun ρ s _ hclean _ => by
      simp only [compileTier1, evalTiered_nil, Nat.pow_zero, Nat.mul_one]
      have h0 : outState12 s [] = s := supd_eq_self12 s hclean.1
      rw [h0]
      exact (RRun.nop s).mono (Nat.zero_le _) (by omega)⟩
  | Γ, r, .var i _ _ => ⟨1, 4 * Γ.length + 7, 1, le_rfl, by omega, fun ρ s rem5 hclean hs5 => by
      simp only [compileTier1, evalTiered_var, Nat.pow_one]
      let xs := List.ofFn ρ
      have hs5' : s sr5 = encWordList xs ++ rem5 := hs5
      have hi : i.val < xs.length := by simp [xs]
      have hrun := fetchFrameR_run (by decide) (by decide) (by decide) xs rem5 i.val hi
        s hs5' hclean.1 hclean.2.1 hclean.2.2.1
      have hget : xs[i.val]'hi = ρ i := by simp [xs]
      have hmax : maxWordList xs ≤ sumTierAll ρ := by
        dsimp only [xs]
        rw [maxWordList_ofFn]
        exact pspace_maxWordVec_le (le_sumTierAll ρ)
      rw [hget] at hrun
      refine hrun.mono ?_ ?_
      · have : 1 ≤ sumTierAll ρ + 1 := Nat.succ_pos _
        nlinarith [i.isLt]
      · nlinarith⟩
  | Γ, r, .cons0 e => by
      obtain ⟨M, C, D, hM, _, he⟩ := compileTier1_run e
      obtain ⟨cL, dL, _, hL⟩ := tieredWordProg_poly_bound e
      refine ⟨M, C + cL + 1, max D dL, hM, by omega, fun ρ s rem5 hclean hs5 => ?_⟩
      simp only [compileTier1, evalTiered_cons0]
      set L := sumTierAll ρ
      have hr : RRun (compileTier1 e) s (outState12 s (evalTiered e ρ))
          (C * (L + 1) ^ D) (M * rtotalLen s + C * (L + 1) ^ D) := he ρ s rem5 hclean hs5
      have hl : (evalTiered e ρ).length ≤ cL * (L + 1) ^ dL := (hL ρ).1
      have hpb := RRun.pushBit sr0 false (outState12 s (evalTiered e ρ))
      have h0 : outState12 s (evalTiered e ρ) sr0 = evalTiered e ρ := supd_self12 _ _ _
      have h1 : supd (outState12 s (evalTiered e ρ)) sr0 (false :: evalTiered e ρ) =
          outState12 s (false :: evalTiered e ρ) := supd_idem12 _ _ _ _
      rw [h0, h1, rtotalLen_outState12 _ hclean.1] at hpb
      have hm1 := pspace_poly_mono_deg (c := C) (x := L) (Nat.le_max_left D dL)
      have hm2 := pspace_poly_mono_deg (c := cL) (x := L) (Nat.le_max_right D dL)
      have hpow : 1 ≤ (L + 1) ^ max D dL := Nat.one_le_pow _ _ (Nat.succ_pos L)
      have hadd : (C + cL + 1) * (L + 1) ^ max D dL =
          C * (L + 1) ^ max D dL + cL * (L + 1) ^ max D dL + (L + 1) ^ max D dL := by ring
      have hml := Nat.le_mul_of_pos_left (rtotalLen s) hM
      change RRun _ s (outState12 s (false :: evalTiered e ρ))
        ((C + cL + 1) * (L + 1) ^ max D dL) (M * rtotalLen s + (C + cL + 1) * (L + 1) ^ max D dL)
      refine (hr.seq hpb).mono (by rw [hadd]; omega) ?_
      simp only [Nat.max_le]
      refine ⟨by omega, ?_⟩
      rw [hadd]
      omega
  | Γ, r, .cons1 e => by
      obtain ⟨M, C, D, hM, _, he⟩ := compileTier1_run e
      obtain ⟨cL, dL, _, hL⟩ := tieredWordProg_poly_bound e
      refine ⟨M, C + cL + 1, max D dL, hM, by omega, fun ρ s rem5 hclean hs5 => ?_⟩
      simp only [compileTier1, evalTiered_cons1]
      set L := sumTierAll ρ
      have hr : RRun (compileTier1 e) s (outState12 s (evalTiered e ρ))
          (C * (L + 1) ^ D) (M * rtotalLen s + C * (L + 1) ^ D) := he ρ s rem5 hclean hs5
      have hl : (evalTiered e ρ).length ≤ cL * (L + 1) ^ dL := (hL ρ).1
      have hpb := RRun.pushBit sr0 true (outState12 s (evalTiered e ρ))
      have h0 : outState12 s (evalTiered e ρ) sr0 = evalTiered e ρ := supd_self12 _ _ _
      have h1 : supd (outState12 s (evalTiered e ρ)) sr0 (true :: evalTiered e ρ) =
          outState12 s (true :: evalTiered e ρ) := supd_idem12 _ _ _ _
      rw [h0, h1, rtotalLen_outState12 _ hclean.1] at hpb
      have hm1 := pspace_poly_mono_deg (c := C) (x := L) (Nat.le_max_left D dL)
      have hm2 := pspace_poly_mono_deg (c := cL) (x := L) (Nat.le_max_right D dL)
      have hpow : 1 ≤ (L + 1) ^ max D dL := Nat.one_le_pow _ _ (Nat.succ_pos L)
      have hadd : (C + cL + 1) * (L + 1) ^ max D dL =
          C * (L + 1) ^ max D dL + cL * (L + 1) ^ max D dL + (L + 1) ^ max D dL := by ring
      have hml := Nat.le_mul_of_pos_left (rtotalLen s) hM
      change RRun _ s (outState12 s (true :: evalTiered e ρ))
        ((C + cL + 1) * (L + 1) ^ max D dL) (M * rtotalLen s + (C + cL + 1) * (L + 1) ^ max D dL)
      refine (hr.seq hpb).mono (by rw [hadd]; omega) ?_
      simp only [Nat.max_le]
      refine ⟨by omega, ?_⟩
      rw [hadd]
      omega
  | Γ, r, .tail e => by
      obtain ⟨M, C, D, hM, _, he⟩ := compileTier1_run e
      obtain ⟨cL, dL, _, hL⟩ := tieredWordProg_poly_bound e
      refine ⟨M, C + cL + 1, max D dL, hM, by omega, fun ρ s rem5 hclean hs5 => ?_⟩
      simp only [compileTier1, evalTiered_tail]
      set L := sumTierAll ρ
      have hr : RRun (compileTier1 e) s (outState12 s (evalTiered e ρ))
          (C * (L + 1) ^ D) (M * rtotalLen s + C * (L + 1) ^ D) := he ρ s rem5 hclean hs5
      have hl : (evalTiered e ρ).length ≤ cL * (L + 1) ^ dL := (hL ρ).1
      have h0 : outState12 s (evalTiered e ρ) sr0 = evalTiered e ρ := supd_self12 _ _ _
      have hm1 := pspace_poly_mono_deg (c := C) (x := L) (Nat.le_max_left D dL)
      have hm2 := pspace_poly_mono_deg (c := cL) (x := L) (Nat.le_max_right D dL)
      have hpow : 1 ≤ (L + 1) ^ max D dL := Nat.one_le_pow _ _ (Nat.succ_pos L)
      have hadd : (C + cL + 1) * (L + 1) ^ max D dL =
          C * (L + 1) ^ max D dL + cL * (L + 1) ^ max D dL + (L + 1) ^ max D dL := by ring
      have hml := Nat.le_mul_of_pos_left (rtotalLen s) hM
      change RRun _ s (outState12 s (evalTiered e ρ).tail)
        ((C + cL + 1) * (L + 1) ^ max D dL) (M * rtotalLen s + (C + cL + 1) * (L + 1) ^ max D dL)
      cases hw : evalTiered e ρ with
      | nil =>
          rw [hw] at h0 hr hl
          have hpb := RRun.popBitNil (p0 := .nop) (p1 := .nop) h0 (RRun.nop _)
          rw [List.tail_nil]
          refine (hr.seq hpb).mono (by rw [hadd]; omega) ?_
          simp only [Nat.max_le, rtotalLen_outState12 _ hclean.1, List.length_nil]
          rw [hadd]
          omega
      | cons b ws =>
          rw [hw] at h0 hr hl
          cases b
          · have hpb := RRun.popBitCons (pN := .nop) (p0 := .nop) (p1 := .nop) h0 (RRun.nop _)
            rw [outState12, supd_idem12] at hpb
            have h1 := rtotalLen_outState12 s hclean.1 (false :: ws)
            have h2 := rtotalLen_outState12 s hclean.1 ws
            unfold outState12 at h1 h2
            rw [h1, h2] at hpb
            simp only [List.length_cons] at hl
            refine (hr.seq hpb).mono (by rw [hadd]; omega) ?_
            simp only [Nat.max_le, List.length_cons]
            rw [hadd]
            omega
          · have hpb := RRun.popBitCons (pN := .nop) (p0 := .nop) (p1 := .nop) h0 (RRun.nop _)
            rw [outState12, supd_idem12] at hpb
            have h1 := rtotalLen_outState12 s hclean.1 (true :: ws)
            have h2 := rtotalLen_outState12 s hclean.1 ws
            unfold outState12 at h1 h2
            rw [h1, h2] at hpb
            simp only [List.length_cons] at hl
            refine (hr.seq hpb).mono (by rw [hadd]; omega) ?_
            simp only [Nat.max_le, List.length_cons]
            rw [hadd]
            omega
  | Γ, r, .cases scrut bNil b0 b1 => by
      obtain ⟨Ms, Cs, Ds, hMs, _, hs⟩ := compileTier1_run scrut
      obtain ⟨MN, CN, DN, hMN, _, hN⟩ := compileTier1_run bNil
      obtain ⟨M0, C0, D0, hM0, _, h0⟩ := compileTier1_run b0
      obtain ⟨M1, C1, D1, hM1, _, h1⟩ := compileTier1_run b1
      obtain ⟨cL, dL, _, hL⟩ := tieredWordProg_poly_bound scrut
      let M := max Ms (max MN (max M0 M1))
      let C := Cs + CN + C0 + C1 + cL + 2
      let D := max Ds (max DN (max D0 (max D1 dL)))
      refine ⟨M, C, D, le_trans hMs (Nat.le_max_left _ _), by omega, fun ρ s rem5 hclean hs5 => ?_⟩
      simp only [compileTier1, evalTiered_cases]
      set L := sumTierAll ρ
      have hrs := hs ρ s rem5 hclean hs5
      change RRun _ _ _ (Cs * (L + 1) ^ Ds) (Ms * rtotalLen s + Cs * (L + 1) ^ Ds) at hrs
      have hl : (evalTiered scrut ρ).length ≤ cL * (L + 1) ^ dL := (hL ρ).1
      have hsc_0 : outState12 s (evalTiered scrut ρ) sr0 = evalTiered scrut ρ := supd_self12 _ _ _
      have ms : Cs * (L + 1) ^ Ds ≤ C * (L + 1) ^ D :=
        le_trans (pspace_poly_mono_deg (Nat.le_max_left _ _)) (Nat.mul_le_mul_right _ (by omega))
      have mN : CN * (L + 1) ^ DN ≤ C * (L + 1) ^ D :=
        le_trans (pspace_poly_mono_deg (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
          (Nat.mul_le_mul_right _ (by omega))
      have m0 : C0 * (L + 1) ^ D0 ≤ C * (L + 1) ^ D :=
        le_trans (pspace_poly_mono_deg (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _)
          (Nat.le_max_right _ _)))) (Nat.mul_le_mul_right _ (by omega))
      have m1 : C1 * (L + 1) ^ D1 ≤ C * (L + 1) ^ D :=
        le_trans (pspace_poly_mono_deg (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _)
          (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
          (Nat.mul_le_mul_right _ (by omega))
      have mL : cL * (L + 1) ^ dL ≤ C * (L + 1) ^ D :=
        le_trans (pspace_poly_mono_deg (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _)
          (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
          (Nat.mul_le_mul_right _ (by omega))
      have hpow : 2 ≤ 2 * (L + 1) ^ D := by
        have := Nat.one_le_pow D (L + 1) (Nat.succ_pos L); omega
      have hM_s : Ms * rtotalLen s ≤ M * rtotalLen s :=
        Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
      have hM_N : MN * rtotalLen s ≤ M * rtotalLen s :=
        Nat.mul_le_mul_right _ (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      have hM_0 : M0 * rtotalLen s ≤ M * rtotalLen s :=
        Nat.mul_le_mul_right _ (le_trans (Nat.le_max_left _ _)
          (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      have hM_1 : M1 * rtotalLen s ≤ M * rtotalLen s :=
        Nat.mul_le_mul_right _ (le_trans (Nat.le_max_right _ _)
          (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      have hC_add : Cs * (L + 1) ^ Ds + (CN * (L + 1) ^ DN + C0 * (L + 1) ^ D0 +
          C1 * (L + 1) ^ D1) + cL * (L + 1) ^ dL + 2 * (L + 1) ^ D ≤ C * (L + 1) ^ D := by
        have mCs : Cs * (L + 1) ^ Ds ≤ Cs * (L + 1) ^ D :=
          pspace_poly_mono_deg (Nat.le_max_left _ _)
        have mCN : CN * (L + 1) ^ DN ≤ CN * (L + 1) ^ D :=
          pspace_poly_mono_deg (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        have mC0 : C0 * (L + 1) ^ D0 ≤ C0 * (L + 1) ^ D :=
          pspace_poly_mono_deg (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _)
            (Nat.le_max_right _ _)))
        have mC1 : C1 * (L + 1) ^ D1 ≤ C1 * (L + 1) ^ D :=
          pspace_poly_mono_deg (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _)
            (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
        have mcL : cL * (L + 1) ^ dL ≤ cL * (L + 1) ^ D :=
          pspace_poly_mono_deg (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _)
            (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
        have hm := Nat.mul_le_mul_right ((L + 1) ^ D) (by dsimp only [C]; omega :
          Cs + CN + C0 + C1 + cL + 2 ≤ C)
        have hsum : (Cs + CN + C0 + C1 + cL + 2) * (L + 1) ^ D =
            Cs * (L + 1) ^ D + (CN * (L + 1) ^ D + C0 * (L + 1) ^ D +
              C1 * (L + 1) ^ D) + cL * (L + 1) ^ D + 2 * (L + 1) ^ D := by ring
        omega
      cases hw : evalTiered scrut ρ with
      | nil =>
          rw [hw] at hsc_0 hrs
          have hout : outState12 s [] = s := supd_eq_self12 s hclean.1
          rw [hout] at hrs hsc_0
          have hrN := hN ρ s rem5 hclean hs5
          change RRun _ _ _ (CN * (L + 1) ^ DN) (MN * rtotalLen s + CN * (L + 1) ^ DN) at hrN
          have hpb := RRun.popBitNil
            (p0 := .seq (.clear sr0) (compileTier1 b0))
            (p1 := .seq (.clear sr0) (compileTier1 b1)) hsc_0 hrN
          have h_rs := Nat.le_mul_of_pos_left (rtotalLen s) hMs
          refine (hrs.seq hpb).mono (by clear * - mN ms mL hpow hC_add; omega) ?_
          simp only [Nat.max_le]; clear * - h_rs hM_s hM_N ms mN; omega
      | cons b ws =>
          rw [hw] at hsc_0 hrs hl
          have hcl_eq : supd (outState12 s (b :: ws)) sr0 ws = outState12 s ws := by
            simp [outState12, supd_idem12]
          have hcl_s := RRun.clear sr0 (outState12 s ws)
          have hcl_fin : supd (outState12 s ws) sr0 [] = s := by
            simp [outState12, supd_idem12, supd_eq_self12 s hclean.1]
          rw [hcl_fin] at hcl_s
          rw [← hcl_eq] at hcl_s
          have hbr_len : rtotalLen (outState12 s (b :: ws)) ≤ M * rtotalLen s + cL * (L + 1) ^ dL := by
            rw [rtotalLen_outState12 _ hclean.1]
            have h1 := Nat.le_mul_of_pos_left (rtotalLen s) (le_trans hMs (Nat.le_max_left _ _) : 1 ≤ M)
            omega
          have hws_len : rtotalLen (outState12 s ws) ≤ M * rtotalLen s + cL * (L + 1) ^ dL := by
            rw [rtotalLen_outState12 _ hclean.1]
            have h1 := Nat.le_mul_of_pos_left (rtotalLen s) (le_trans hMs (Nat.le_max_left _ _) : 1 ≤ M)
            simp only [List.length_cons] at hl
            omega
          cases b
          · have hr0 := h0 ρ s rem5 hclean hs5
            change RRun _ _ _ (C0 * (L + 1) ^ D0) (M0 * rtotalLen s + C0 * (L + 1) ^ D0) at hr0
            have hpb := RRun.popBitCons (pN := compileTier1 bNil)
              (p0 := .seq (.clear sr0) (compileTier1 b0))
              (p1 := .seq (.clear sr0) (compileTier1 b1)) hsc_0 (hcl_s.seq hr0)
            refine (hrs.seq hpb).mono (by clear * - m0 ms mL hpow hC_add; omega) ?_
            rw [hcl_eq]
            simp only [Nat.max_le]
            clear * - hM_s hM_0 hbr_len hws_len ms m0 mL; omega
          · have hr1 := h1 ρ s rem5 hclean hs5
            change RRun _ _ _ (C1 * (L + 1) ^ D1) (M1 * rtotalLen s + C1 * (L + 1) ^ D1) at hr1
            have hpb := RRun.popBitCons (pN := compileTier1 bNil)
              (p0 := .seq (.clear sr0) (compileTier1 b0))
              (p1 := .seq (.clear sr0) (compileTier1 b1)) hsc_0 (hcl_s.seq hr1)
            refine (hrs.seq hpb).mono (by clear * - m1 ms mL hpow hC_add; omega) ?_
            rw [hcl_eq]
            simp only [Nat.max_le]
            clear * - hM_s hM_1 hbr_len hws_len ms m1 mL; omega
  | _, r, .lift (Γ := Γ') t e => by
      obtain ⟨M, C, D, hM, _, he⟩ := compileTier1_run e
      obtain ⟨cL, dL, _, hL⟩ := tieredWordProg_poly_bound e
      let D' := max D (max dL 1)
      refine ⟨M, C + cL + 6, D', hM, by omega, fun ρ s rem5 hclean hs5 => ?_⟩
      simp only [compileTier1, evalTiered_lift]
      set ρ' : TierEnv Γ' := fun i => ρ i.succ
      set L := sumTierAll ρ
      set L' := sumTierAll ρ'
      have hL_le : L' ≤ L := sumTierAll_tail_tier ρ
      have hs5' : s sr5 = encWord (ρ 0) ++ (encWordVec ρ' ++ rem5) := by
        rw [hs5, encWordVec_tail_tier, List.append_assoc]
      let s1 := supd (supd s sr5 (encWordVec ρ' ++ rem5)) sr1 (ρ 0)
      let s2 := supd s1 sr10 (encWord (ρ 0) ++ s sr10)
      let s3 := supd s2 sr1 []
      have hs3_clean : CleanScratch12 s3 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [s3, s2, s1, supd, hclean.1, hclean.2.2.1, hclean.2.2.2.1, hclean.2.2.2.2.1,
            hclean.2.2.2.2.2]
      have hs3_5 : s3 sr5 = encWordVec ρ' ++ rem5 := by simp [s3, s2, s1, supd]
      have hs3_len : rtotalLen s3 = rtotalLen s := by
        rw [rtotalLen_eq_sum12 s3, rtotalLen_eq_sum12 s]
        simp [s3, s2, s1, supd, hs5', hclean.2.1, encWord_len]
        omega
      have hp_s1 : RRun (.pushFrame sr1 sr10) s1 s2 1 (rtotalLen s1 + 2 * (ρ 0).length + 1) := by
        have hp := RRun.pushFrame (by decide : sr1 ≠ sr10) s1
        have h11 : s1 sr1 = ρ 0 := supd_self12 _ _ _
        have h10 : s1 sr10 = s sr10 := by simp [s1, supd]
        rw [h11, h10] at hp
        exact hp
      have hpf1 := RRun.popFrameOk (pE := .nop) (by decide : sr5 ≠ sr1) hs5' hp_s1
      have hcl1 := RRun.clear sr1 s2
      have hsub : RRun (compileTier1 e) s3 (outState12 s3 (evalTiered e ρ'))
          (C * (L' + 1) ^ D) (M * rtotalLen s3 + C * (L' + 1) ^ D) := he ρ' s3 rem5 hs3_clean hs3_5
      let s4 := outState12 s3 (evalTiered e ρ')
      let s5 := supd (supd s4 sr10 (s sr10)) sr1 (ρ 0)
      let s6 := supd s5 sr5 (encWord (ρ 0) ++ (encWordVec ρ' ++ rem5))
      let s7 := supd s6 sr1 []
      have hs4_10 : s4 sr10 = encWord (ρ 0) ++ s sr10 := by simp [s4, outState12, s3, s2, supd]
      have hp_s5 : RRun (.pushFrame sr1 sr5) s5 s6 1 (rtotalLen s5 + 2 * (ρ 0).length + 1) := by
        have hp := RRun.pushFrame (by decide : sr1 ≠ sr5) s5
        have hs5_1 : s5 sr1 = ρ 0 := by simp [s5, supd]
        have hs5_5 : s5 sr5 = encWordVec ρ' ++ rem5 := by
          simp [s5, s4, outState12, s3, s2, s1, supd]
        rw [hs5_1, hs5_5] at hp
        exact hp
      have hpf2 := RRun.popFrameOk (pE := .nop) (by decide : sr10 ≠ sr1) hs4_10 hp_s5
      have hcl2 := RRun.clear sr1 s6
      have hs7_eq : s7 = outState12 s (evalTiered e ρ') := by
        funext i
        by_cases hi5 : i = sr5
        · subst hi5
          dsimp only [s7, s6]
          rw [supd_ne12 _ (by decide), supd_self12, outState12, supd_ne12 _ (by decide), hs5']
        · by_cases hi1 : i = sr1
          · subst hi1
            dsimp only [s7]
            rw [supd_self12, outState12, supd_ne12 _ (by decide), hclean.2.1]
          · by_cases hi0 : i = sr0
            · subst hi0
              dsimp only [s7, s6, s5, s4, outState12]
              rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                supd_ne12 _ (by decide), supd_self12, supd_self12]
            · by_cases hi10 : i = sr10
              · subst hi10
                dsimp only [s7, s6, s5]
                rw [supd_ne12 _ (by decide), supd_ne12 _ (by decide), supd_ne12 _ (by decide),
                  supd_self12, outState12, supd_ne12 _ (by decide)]
              · dsimp only [s7, s6, s5, s4, outState12, s3, s2, s1]
                rw [supd_ne12 _ hi1, supd_ne12 _ hi5, supd_ne12 _ hi1, supd_ne12 _ hi10,
                  supd_ne12 _ hi0, supd_ne12 _ hi1, supd_ne12 _ hi10, supd_ne12 _ hi1,
                  supd_ne12 _ hi5, supd_ne12 _ hi0]
      change RRun (.clear sr1) s6 s7 1 (rtotalLen s6) at hcl2
      rw [hs7_eq] at hcl2
      have hlen_w : (evalTiered e ρ').length ≤ cL * (L' + 1) ^ dL := (hL ρ').1
      have hm1 : C * (L' + 1) ^ D ≤ C * (L + 1) ^ D' := Nat.le_trans
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right hL_le 1) D))
        (pspace_poly_mono_deg (Nat.le_max_left D (max dL 1)))
      have hm2 : cL * (L' + 1) ^ dL ≤ cL * (L + 1) ^ D' := Nat.le_trans
        (Nat.mul_le_mul_left cL (Nat.pow_le_pow_left (Nat.add_le_add_right hL_le 1) dL))
        (pspace_poly_mono_deg (le_trans (Nat.le_max_left dL 1) (Nat.le_max_right D (max dL 1))))
      have hr0_le : (ρ 0).length ≤ L := by
        unfold L sumTierAll
        have hs := finRange_sum_cons (fun i => (ρ i).length)
        clear * - hs; omega
      have hpow1 : L + 1 ≤ (L + 1) ^ D' := by
        have hd1 : 1 ≤ D' := le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by clear * -; omega : 0 < L + 1) hd1
      have hpow0 : 1 ≤ (L + 1) ^ D' := Nat.one_le_pow _ _ (Nat.succ_pos L)
      have hMle := Nat.le_mul_of_pos_left (rtotalLen s) hM
      have hs1_len_l : rtotalLen s1 ≤ rtotalLen s := by
        let s0a := supd s sr5 (encWordVec ρ' ++ rem5)
        have ha := rtotalLen_supd_eq s sr5 (encWordVec ρ' ++ rem5)
        have hb := rtotalLen_supd_eq s0a sr1 (ρ 0)
        have h0a1 : s0a sr1 = [] := by dsimp only [s0a]; rw [supd_ne12 _ (by decide), hclean.2.1]
        change rtotalLen s0a + (s sr5).length = rtotalLen s + (encWordVec ρ' ++ rem5).length at ha
        change rtotalLen s1 + (s0a sr1).length = rtotalLen s0a + (ρ 0).length at hb
        rw [hs5', List.length_append, encWord_len] at ha
        rw [h0a1, List.length_nil, Nat.add_zero] at hb
        unfold rtotalLen at *; clear * - ha hb; omega
      have hs4_len_l : rtotalLen s4 = rtotalLen s + (evalTiered e ρ').length := by
        rw [rtotalLen_outState12 s3 hs3_clean.1 (evalTiered e ρ'), hs3_len]
      have hs2_len : rtotalLen s2 = rtotalLen s + (ρ 0).length := by
        rw [rtotalLen_eq_sum12 s2, rtotalLen_eq_sum12 s]
        simp [s2, s1, supd, hs5', hclean.2.1, encWord_len]; clear * -; omega
      have hs6_len : rtotalLen s6 = rtotalLen s + (evalTiered e ρ').length + (ρ 0).length := by
        rw [rtotalLen_eq_sum12 s6, rtotalLen_eq_sum12 s]
        simp [s6, s5, s4, outState12, s3, s2, s1, supd, hs5', hclean.1, hclean.2.1, encWord_len]
        clear * -; omega
      have hs5_len : rtotalLen s5 ≤ rtotalLen s + (evalTiered e ρ').length := by
        rw [rtotalLen_eq_sum12 s5, rtotalLen_eq_sum12 s]
        simp [s5, s4, outState12, s3, s2, s1, supd, hs5', hclean.1, hclean.2.1, encWord_len]
        clear * -; omega
      have hs7_len : rtotalLen s7 = rtotalLen s + (evalTiered e ρ').length := by
        rw [hs7_eq, rtotalLen_outState12 _ hclean.1]
      have hCadd : (C + cL + 6) * (L + 1) ^ D' =
          C * (L + 1) ^ D' + cL * (L + 1) ^ D' + 6 * (L + 1) ^ D' := by ring
      have hr0_2 : 2 * (ρ 0).length + 1 ≤ 2 * (L + 1) ^ D' := by
        clear * - hr0_le hpow1; omega
      change RRun (compileTier1 (.lift t e)) s (outState12 s (evalTiered e ρ'))
        ((C + cL + 6) * (L + 1) ^ D') (M * rtotalLen s + (C + cL + 6) * (L + 1) ^ D')
      refine (hpf1.seq (hcl1.seq (hsub.seq (hpf2.seq hcl2)))).mono
        (by clear * - hm1 hpow0 hCadd; omega) ?_
      simp only [Nat.max_le]
      rw [hs3_len, hCadd]
      clear * - hMle hpow0 hpow1 hr0_2 hr0_le hs1_len_l hs2_len hs4_len_l hs5_len hs6_len hm1 hm2 hlen_w
      omega
  | _, _, .comp h args =>
      compileTier1_comp_run h args (compileTier1_run h) (fun i => compileTier1_run (args i))
  | _, _, .wordRec j r hr drv base step0 step1 =>
      compileTier1_wordRec_run j r hr drv base step0 step1
        (compileTier1_run drv) (compileTier1_run base)
        (compileTier1_run step0) (compileTier1_run step1)

end PNP.LeivantMarionTieredPSpaceTier1
