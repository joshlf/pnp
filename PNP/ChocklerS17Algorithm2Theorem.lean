/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.ChenWei16RegisterModelCore
import PNP.IRT22AnonElectionModelCore
import PNP.AspnesHT18AbortableLockCore
import PNP.EGWZ19SignalDetectionCore
import PNP.ChocklerS17FaultProneModelCore
import PNP.ChocklerS17CoveringLowerBounds
import PNP.ChocklerS17UpperBoundsAndSeparation

/-!
# Repaired `0`-Indexed `Algorithm 2`, `[ChocklerS17-E2, E7, P2-1]`, `Theorem 3`, and `Theorem 8`

Complete Lean 4 formalization of Section 4 (`Algorithm 2`, `Observation 3`, `Lemmas 6–8`,
`Corollaries 3–4`, `Theorem 3`), `Theorem 8` instantiation (`n = 2f + 1` constructive family),
`Table 1` tightness and `143/108` gap separation, and mechanized refutations of `[ChocklerS17-E2]`
(`1`-indexed out-of-bounds writer indexing) and `[ChocklerS17-E7, P2-1]` (unguarded response
handler / torn write payload) for:
- Gregory Chockler and Alexander Spiegelman, *Space Complexity of Fault Tolerant Register
  Emulations* (*PODC 2017*, `https://doi.org/10.1145/3087801.3087824`, `arXiv:1705.07212`).
-/

set_option autoImplicit false

namespace PNP.ChocklerS17Algorithm2Theorem

open PNP.ChenWei16RegisterModelCore
open PNP.IRT22AnonElectionModelCore
open PNP.AspnesHT18AbortableLockCore
open PNP.EGWZ19SignalDetectionCore
open PNP.ChocklerS17FaultProneModelCore
open PNP.ChocklerS17CoveringLowerBounds
open PNP.ChocklerS17UpperBoundsAndSeparation

/-! ## Section 1: `0`-Indexed Writer-Bucket Partition & `[ChocklerS17-E2]` -/

/-- Writers per full bucket in `Algorithm 2`: `z = ⌊(n - (f + 1)) / f⌋`. -/
def alg2Z (f n : ℕ) : ℕ := (n - (f + 1)) / f

/-- Number of writer buckets in `Algorithm 2`: `m = ⌈k / z⌉`. -/
def alg2M (k f n : ℕ) : ℕ := ceilDiv k (alg2Z f n)

/-- Positivity of `alg2Z f n` whenever `1 ≤ f` and `2 * f + 1 ≤ n`. -/
theorem alg2Z_pos {f n : ℕ} (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n) : 1 ≤ alg2Z f n :=
  Nat.div_pos (by omega) hf

/-- Upper bound `alg2Z f n * f ≤ n - (f + 1)`. -/
theorem alg2Z_mul_le (f n : ℕ) : alg2Z f n * f ≤ n - (f + 1) := by
  simpa [alg2Z, Nat.mul_comm] using Nat.mul_div_le (n - (f + 1)) f

/-- Positivity of `alg2M k f n` whenever `1 ≤ k`, `1 ≤ f`, and `2 * f + 1 ≤ n`. -/
theorem alg2M_pos {k f n : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n) : 1 ≤ alg2M k f n :=
  one_le_ceilDiv hk (alg2Z_pos hf hn)

/-- `0`-indexed bucket assignment `[ChocklerS17-E2]` for writer `i : Fin k`. -/
def alg2BucketOf {k f n : ℕ} (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n) (i : Fin k) : Fin (alg2M k f n) :=
  ⟨i.val / alg2Z f n, by
    have hz : 1 ≤ alg2Z f n := alg2Z_pos hf hn
    have hmul : k ≤ alg2Z f n * alg2M k f n := le_mul_ceilDiv k hz
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le i.isLt (by simpa [Nat.mul_comm] using hmul))⟩

/-- **`[ChocklerS17-E2]` Refutation (`1`-Indexed Out-of-Bounds Bucketing):** At `n = 2f + 1`,
`alg2Z = 1` and `alg2M = k`, so `1`-indexed writer `k` (`⌈k/z⌉`) is out of bounds (`¬ k < k`),
whereas `0`-indexed `i.val / alg2Z f n` is strictly below `alg2M k f n`. -/
theorem chocklerS17_E2_one_indexed_oob {k f : ℕ} (_hk : 1 ≤ k) (hf : 1 ≤ f) :
    alg2Z f (2 * f + 1) = 1 ∧ alg2M k f (2 * f + 1) = k ∧
    ¬ (k < alg2M k f (2 * f + 1)) ∧
    ∀ i : Fin k, (alg2BucketOf hf (le_refl (2 * f + 1)) i).val < alg2M k f (2 * f + 1) := by
  have hz : alg2Z f (2 * f + 1) = 1 := by
    unfold alg2Z; rw [show 2 * f + 1 - (f + 1) = f by omega]; exact Nat.div_self hf
  have hm : alg2M k f (2 * f + 1) = k := by unfold alg2M; rw [hz, ceilDiv_one]
  exact ⟨hz, hm, by rw [hm]; omega, fun i => (alg2BucketOf hf (le_refl _) i).isLt⟩

/-- Number of writers assigned to bucket `j`: `min z (k - j * z)`. -/
def alg2BucketWriters (k f n j : ℕ) : ℕ := min (alg2Z f n) (k - j * alg2Z f n)

/-- Every bucket `j < alg2M k f n` is nonempty whenever `1 ≤ k`, `1 ≤ f`, and `2f + 1 ≤ n`. -/
theorem alg2BucketWriters_pos {k f n : ℕ} (_hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    (j : Fin (alg2M k f n)) : 1 ≤ alg2BucketWriters k f n j.val := by
  have hz : 1 ≤ alg2Z f n := alg2Z_pos hf hn
  have hlt : j.val * alg2Z f n < k := by
    by_contra hge
    have hle : k ≤ j.val * alg2Z f n := Nat.le_of_not_lt hge
    have hce : ceilDiv k (alg2Z f n) ≤ j.val := by
      rw [ceilDiv_le_iff hz]; simpa [Nat.mul_comm] using hle
    exact Nat.not_lt_of_le hce j.isLt
  unfold alg2BucketWriters; exact le_min hz (by omega)

/-- Upper bound `alg2BucketWriters k f n j ≤ alg2Z f n`. -/
theorem alg2BucketWriters_le_z (k f n j : ℕ) : alg2BucketWriters k f n j ≤ alg2Z f n :=
  min_le_left _ _

/-- Each `alg2BucketWriters k f n j.val` equals the cardinality of the writer fiber over `j`. -/
theorem alg2BucketWriters_eq_fiber_card {k f n : ℕ} (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    (j : Fin (alg2M k f n)) :
    (Finset.univ.filter (fun i : Fin k => alg2BucketOf hf hn i = j)).card =
      alg2BucketWriters k f n j.val := by
  have hz : 1 ≤ alg2Z f n := alg2Z_pos hf hn
  let fMap : Fin (alg2BucketWriters k f n j.val) → Fin k := fun idx =>
    ⟨j.val * alg2Z f n + idx.val, by have hlt := (Nat.lt_min.1 idx.isLt).2; omega⟩
  have hinj : Function.Injective fMap := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp only [fMap] at this; omega)
  have himg : Finset.univ.image fMap = Finset.univ.filter (fun i : Fin k => alg2BucketOf hf hn i = j) := by
    ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]; constructor
    · rintro ⟨idx, rfl⟩; apply Fin.ext; dsimp only [alg2BucketOf, fMap]
      rw [Nat.mul_comm j.val _, Nat.mul_add_div hz, Nat.div_eq_of_lt (Nat.lt_min.1 idx.isLt).1, add_zero]
    · intro heq
      have hdiv : i.val / alg2Z f n = j.val := congrArg Fin.val heq
      have hsum : alg2Z f n * j.val + i.val % alg2Z f n = i.val := hdiv ▸ Nat.div_add_mod i.val (alg2Z f n)
      have hlt : i.val % alg2Z f n < alg2BucketWriters k f n j.val := Nat.lt_min.2
        ⟨Nat.mod_lt _ hz, by have := i.isLt; rw [Nat.mul_comm] at hsum; omega⟩
      exact ⟨⟨i.val % alg2Z f n, hlt⟩, Fin.ext (by dsimp only [fMap]; rw [Nat.mul_comm] at hsum; exact hsum)⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Sum of `alg2BucketWriters` across all `alg2M k f n` buckets equals `k`. -/
theorem sum_alg2BucketWriters_eq_k {k f n : ℕ} (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n) :
    (∑ j : Fin (alg2M k f n), alg2BucketWriters k f n j.val) = k := by
  have hpart : (Finset.univ : Finset (Fin k)) = (Finset.univ : Finset (Fin (alg2M k f n))).biUnion
      (fun j => Finset.univ.filter (fun i : Fin k => alg2BucketOf hf hn i = j)) := by ext i; simp
  have hdisj : ∀ j₁ ∈ (Finset.univ : Finset (Fin (alg2M k f n))), ∀ j₂ ∈ (Finset.univ : Finset _),
      j₁ ≠ j₂ → Disjoint (Finset.univ.filter (fun i : Fin k => alg2BucketOf hf hn i = j₁))
        (Finset.univ.filter (fun i : Fin k => alg2BucketOf hf hn i = j₂)) := fun _ _ _ _ hne =>
    Finset.disjoint_left.2 fun _ h1 h2 => hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  have hsum :=
    Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (alg2M k f n)))) rfl
      (fun j _ => (alg2BucketWriters_eq_fiber_card (k := k) hf hn j).symm)
  rw [hsum, ← Finset.card_biUnion hdisj, ← hpart, Finset.card_univ, Fintype.card_fin]

/-- Number of MWMR atomic base registers in bucket `j`: `b_j * f + (f + 1)`. -/
def alg2BucketSize (k f n j : ℕ) : ℕ := alg2BucketWriters k f n j * f + (f + 1)

/-- Each bucket uses at most `n` servers, so every register maps to a distinct server in `Fin n`. -/
theorem alg2BucketSize_le_n {k f n : ℕ} (_hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n) (j : ℕ) :
    alg2BucketSize k f n j ≤ n := by
  have h1 := Nat.mul_le_mul_right f (alg2BucketWriters_le_z k f n j)
  have h2 := alg2Z_mul_le f n; unfold alg2BucketSize; omega

/-- Each bucket has strictly more than `f` registers (`f + 1 ≤ alg2BucketSize - f`). -/
theorem alg2BucketSize_sub_f_ge {k f n : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    (j : Fin (alg2M k f n)) : f + 1 ≤ alg2BucketSize k f n j.val - f := by
  have hmul : 1 * f ≤ alg2BucketWriters k f n j.val * f := Nat.mul_le_mul_right f (alg2BucketWriters_pos hk hf hn j)
  unfold alg2BucketSize; omega

/-- Base MWMR register type for `Algorithm 2`: `(bucket j, slot r)` with `r < b_j * f + (f + 1)`. -/
abbrev Alg2Reg (k f n : ℕ) : Type :=
  Sigma (fun j : Fin (alg2M k f n) => Fin (alg2BucketSize k f n j.val))

/-- Exact total base register count of `Alg2Reg k f n` equals `rwUpperBound k f n`. -/
theorem card_alg2Reg {k f n : ℕ} (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n) :
    Fintype.card (Alg2Reg k f n) = rwUpperBound k f n := by
  rw [Fintype.card_sigma]; simp_rw [Fintype.card_fin]
  simp only [alg2BucketSize, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.sum_mul, sum_alg2BucketWriters_eq_k hf hn]
  unfold rwUpperBound alg2M alg2Z; ring

/-- Server placement `δ : Alg2Reg k f n → Fin n`: injective on every bucket `j`. -/
def alg2Delta {k f n : ℕ} (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n) : Alg2Reg k f n → Fin n
  | ⟨_, r⟩ => ⟨r.val, lt_of_lt_of_le r.isLt (alg2BucketSize_le_n hf hn _)⟩

/-- `alg2Delta` is injective on each bucket `j`. -/
theorem alg2Delta_inj_on_bucket {k f n : ℕ} (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    {b₁ b₂ : Alg2Reg k f n} (hbk : b₁.1 = b₂.1) (hdel : alg2Delta hf hn b₁ = alg2Delta hf hn b₂) :
    b₁ = b₂ := by
  rcases b₁ with ⟨j₁, r₁⟩; rcases b₂ with ⟨j₂, r₂⟩
  dsimp only at hbk; subst hbk
  congr 1; exact Fin.ext (by simpa [alg2Delta] using congrArg Fin.val hdel)

/-- The finite set of all base registers belonging to bucket `j`. -/
def alg2BucketRegs {k f n : ℕ} (j : Fin (alg2M k f n)) : Finset (Alg2Reg k f n) :=
  Finset.univ.filter (fun b => b.1 = j)

/-- Membership characterization for `alg2BucketRegs`. -/
@[simp] theorem mem_alg2BucketRegs {k f n : ℕ} {j : Fin (alg2M k f n)} {b : Alg2Reg k f n} :
    b ∈ alg2BucketRegs j ↔ b.1 = j := by
  simp [alg2BucketRegs]

/-- Cardinality of `alg2BucketRegs j` is `alg2BucketSize k f n j.val`. -/
theorem card_alg2BucketRegs {k f n : ℕ} (j : Fin (alg2M k f n)) :
    (alg2BucketRegs (k := k) (f := f) (n := n) j).card = alg2BucketSize k f n j.val := by
  let g : Fin (alg2BucketSize k f n j.val) → Alg2Reg k f n := fun r => ⟨j, r⟩
  have himg : Finset.univ.image g = alg2BucketRegs (k := k) (f := f) (n := n) j := by
    ext ⟨j', r'⟩; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_alg2BucketRegs, g]
    exact ⟨fun ⟨_, h⟩ => by cases h; rfl, fun h => h ▸ ⟨r', rfl⟩⟩
  rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
    Finset.card_univ, Fintype.card_fin]

/-- Any subset `Q ⊆ alg2BucketRegs j` maps bijectively under `alg2Delta` into `Fin n`. -/
theorem card_image_alg2Delta_of_subset {k f n : ℕ} (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    {j : Fin (alg2M k f n)} {Q : Finset (Alg2Reg k f n)} (hsub : Q ⊆ alg2BucketRegs j) :
    (Q.image (alg2Delta hf hn)).card = Q.card :=
  Finset.card_image_of_injOn (fun _b₁ h₁ _b₂ h₂ hdel =>
    alg2Delta_inj_on_bucket hf hn ((mem_alg2BucketRegs.1 (hsub h₁)).trans
      (mem_alg2BucketRegs.1 (hsub h₂)).symm) hdel)

/-- Pigeonhole intersection: any `(n - f)`-server set and `(f + 1)`-server set in `Fin n` intersect. -/
theorem quorum_inter_nf {n f : ℕ} {A B : Finset (Fin n)}
    (hA : n - f ≤ A.card) (hB : f + 1 ≤ B.card) (hf : f < n) : (A ∩ B).Nonempty := by
  by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
  have hu := Finset.card_union_add_card_inter A B; rw [hem, Finset.card_empty, add_zero] at hu
  have hle : (A ∪ B).card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ (A ∪ B)
  omega

/-- Computable list enumerating all `Alg2Reg k f n` base registers. -/
def alg2AllRegs (k f n : ℕ) : List (Alg2Reg k f n) :=
  (List.finRange (alg2M k f n)).flatMap fun j =>
    (List.finRange (alg2BucketSize k f n j.val)).map (Sigma.mk j)

/-- Every register `b : Alg2Reg k f n` appears in `alg2AllRegs k f n`. -/
theorem mem_alg2AllRegs {k f n : ℕ} (b : Alg2Reg k f n) : b ∈ alg2AllRegs k f n := by
  rcases b with ⟨j, r⟩
  simp only [alg2AllRegs, List.mem_flatMap, List.mem_map]
  exact ⟨j, List.mem_finRange j, r, List.mem_finRange r, rfl⟩

/-- Computable list enumerating all registers in bucket `j`. -/
def alg2BucketRegList (k f n : ℕ) (j : Fin (alg2M k f n)) : List (Alg2Reg k f n) :=
  (List.finRange (alg2BucketSize k f n j.val)).map (Sigma.mk j)

/-- Every register `b` with `b.1 = j` appears in `alg2BucketRegList k f n j`. -/
theorem mem_alg2BucketRegList_iff {k f n : ℕ} {j : Fin (alg2M k f n)} {b : Alg2Reg k f n} :
    b ∈ alg2BucketRegList k f n j ↔ b.1 = j := by
  rcases b with ⟨j', r'⟩
  simp only [alg2BucketRegList, List.mem_map]
  constructor
  · rintro ⟨r, _, h⟩; cases h; rfl
  · intro h; subst h; exact ⟨r', List.mem_finRange r', rfl⟩

/-! ## Section 2: Repaired `0`-Indexed `Algorithm 2` & `[ChocklerS17-E7, P2-1]` Refutation -/

/-- Phase of a client executing repaired `0`-indexed `Algorithm 2`. -/
inductive Alg2Phase (k : ℕ) where
  | idle | readCollect | writeCollect (v : Fin (k + 1)) | writing (ts : ℕ) (v : Fin (k + 1))
  | readyRead (v : Fin (k + 1)) | readyWrite
  deriving DecidableEq

/-- Local client state for repaired `0`-indexed `Algorithm 2`, explicitly tracking
`oldReadInFlight` and `oldWriteInFlight` across phase resets (`[ChocklerS17-E7, P2-1]`). -/
structure Alg2State (k f n : ℕ) where
  phase : Alg2Phase k
  oldReadInFlight : Finset (Alg2Reg k f n)
  scanSent : Finset (Alg2Reg k f n)
  scanAcked : Finset (Alg2Reg k f n)
  bestTs : ℕ
  bestVal : Fin (k + 1)
  oldWriteInFlight : Finset (Alg2Reg k f n)
  writeSent : Finset (Alg2Reg k f n)
  writeAcked : Finset (Alg2Reg k f n)

/-- Initial local state for every client in `Algorithm 2`. -/
def alg2InitState (k f n : ℕ) (_ : Client k) : Alg2State k f n :=
  ⟨.idle, ∅, ∅, ∅, 0, 0, ∅, ∅, ∅⟩

/-- Servers `s : Fin n` all of whose hosted `Alg2Reg k f n` registers appear in `scanAcked`. -/
def readAckedServers {k f n : ℕ} (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    (scanAcked : Finset (Alg2Reg k f n)) : Finset (Fin n) :=
  Finset.univ.filter (fun s : Fin n => ∀ b : Alg2Reg k f n, alg2Delta hf hn b = s → b ∈ scanAcked)

/-- At `scanAcked = ∅`, fewer than `n - f` servers are acked whenever `1 ≤ k`, `1 ≤ f`, `2f + 1 ≤ n`. -/
theorem card_readAckedServers_empty_lt {k f n : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n) :
    (readAckedServers (k := k) hf hn ∅).card < n - f := by
  let j0 : Fin (alg2M k f n) := ⟨0, alg2M_pos hk hf hn⟩
  let S0 : Finset (Fin n) := (alg2BucketRegs j0).image (alg2Delta hf hn)
  have hS0Card : f + 1 < S0.card := by
    rw [card_image_alg2Delta_of_subset hf hn Finset.Subset.rfl, card_alg2BucketRegs]
    have hw := alg2BucketWriters_pos hk hf hn j0; unfold alg2BucketSize; nlinarith
  have hdisj : Disjoint (readAckedServers (k := k) hf hn ∅) S0 := Finset.disjoint_left.2 fun _ h1 h2 => by
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 h2; exact absurd ((Finset.mem_filter.1 h1).2 b rfl) (by simp)
  have hu : (readAckedServers (k := k) hf hn ∅).card + S0.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa [Fintype.card_fin] using Finset.card_le_univ (readAckedServers (k := k) hf hn ∅ ∪ S0)
  omega

/-- Client response handler for repaired `Algorithm 2` (`[ChocklerS17-E7, P2-1]`).
Responses on `oldReadInFlight` / `oldWriteInFlight` only clear their in-flight bit and
never update `scanAcked` / `writeAcked` / `bestTs` / `phase` or trigger new writes. -/
def alg2OnRespond {k f n : ℕ} (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    (c : Client k) (st : Alg2State k f n) (b : Alg2Reg k f n)
    (out : RWOutcome (ℕ × Fin (k + 1))) : Alg2State k f n :=
  match out with
  | .readVal (ts, v) =>
      if b ∈ st.oldReadInFlight then
        { st with oldReadInFlight := st.oldReadInFlight.erase b }
      else
        let ack' := insert b st.scanAcked
        let bestTs' := if st.bestTs < ts then ts else st.bestTs
        let bestVal' := if st.bestTs < ts then v else st.bestVal
        let done := decide (n - f ≤ (readAckedServers hf hn ack').card)
        match st.phase with
        | .readCollect =>
            if done then
              { st with
                phase := .readyRead bestVal',
                oldReadInFlight := st.oldReadInFlight ∪ (st.scanSent \ ack'),
                scanSent := ∅, scanAcked := ∅, bestTs := bestTs', bestVal := bestVal' }
            else { st with scanAcked := ack', bestTs := bestTs', bestVal := bestVal' }
        | .writeCollect w =>
            if done then
              { st with
                phase := .writing (bestTs' + 1) w,
                oldReadInFlight := st.oldReadInFlight ∪ (st.scanSent \ ack'),
                scanSent := ∅, scanAcked := ∅, bestTs := bestTs', bestVal := bestVal',
                writeSent := ∅, writeAcked := ∅ }
            else { st with scanAcked := ack', bestTs := bestTs', bestVal := bestVal' }
        | _ => st
  | .writeAck =>
      if b ∈ st.oldWriteInFlight then
        { st with oldWriteInFlight := st.oldWriteInFlight.erase b }
      else
        match c, st.phase with
        | .writer i, .writing _ _ =>
            let j := alg2BucketOf hf hn i
            let ack' := insert b st.writeAcked
            if alg2BucketSize k f n j.val - f ≤ ack'.card then
              { st with
                phase := .readyWrite,
                oldWriteInFlight := st.oldWriteInFlight ∪ (st.writeSent \ ack'),
                writeSent := ∅, writeAcked := ∅ }
            else { st with writeAcked := ack' }
        | _, _ => st

/-- Next-action selector for repaired `Algorithm 2`. Low-level writes are ONLY emitted in
`.writing ts v` and only for registers `b ∉ st.oldWriteInFlight ∧ b ∉ st.writeSent`. -/
def alg2NextAction {k f n : ℕ} (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    (c : Client k) (st : Alg2State k f n) :
    ClientAct (Alg2Reg k f n) (ℕ × Fin (k + 1)) (Fin (k + 1)) (Alg2State k f n) :=
  match st.phase with
  | .idle => .idle
  | .readyRead v => .returnRead v { st with phase := .idle, scanSent := ∅, scanAcked := ∅ }
  | .readyWrite => .returnWrite { st with phase := .idle, writeSent := ∅, writeAcked := ∅ }
  | .readCollect | .writeCollect _ =>
      match (alg2AllRegs k f n).find?
          (fun b => decide (b ∉ st.oldReadInFlight ∧ b ∉ st.scanSent)) with
      | some b => .trigger b .read { st with scanSent := insert b st.scanSent }
      | none => .idle
  | .writing ts v =>
      match c with
      | .reader _ => .idle
      | .writer i =>
          let j := alg2BucketOf hf hn i
          match (alg2BucketRegList k f n j).find?
              (fun b => decide (b ∉ st.oldWriteInFlight ∧ b ∉ st.writeSent)) with
          | some b => .trigger b (.write (ts, v)) { st with writeSent := insert b st.writeSent }
          | none => .idle

/-- Repaired `0`-indexed `Algorithm 2` packaged as a `FaultProneAlg` over `Fin n` servers and
`Alg2Reg k f n` (`rwUpperBound k f n`) atomic MWMR registers (`0`-BB). -/
def alg2Alg {k f n : ℕ} (_hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n) :
    FaultProneAlg k (Fin n) (Alg2Reg k f n) (Fin (k + 1)) (ℕ × Fin (k + 1)) (Alg2State k f n) where
  δ := alg2Delta hf hn
  initVal := 0
  initReg := fun _ => (0, 0)
  initState := alg2InitState k f n
  onInvokeWrite := fun _ st v =>
    { st with phase := .writeCollect v, scanSent := ∅, scanAcked := ∅,
              bestTs := 0, bestVal := 0, writeSent := ∅, writeAcked := ∅ }
  onInvokeRead := fun _ st =>
    { st with phase := .readCollect, scanSent := ∅, scanAcked := ∅,
              bestTs := 0, bestVal := 0, writeSent := ∅, writeAcked := ∅ }
  onRespond := alg2OnRespond hf hn
  nextAction := alg2NextAction hf hn

/-- Every client starts idle in `alg2Alg`. -/
theorem alg2Alg_initIdle {k f n : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    (c : Client k) : (alg2Alg hk hf hn).nextAction c ((alg2Alg hk hf hn).initState c) = .idle :=
  rfl

/-- Model of the paper's unguarded response handler (`[ChocklerS17-E7, P2-1]`): without checking
`b ∉ oldWriteInFlight` and active `.writing ts v` phase, a delayed `.writeAck` directly emits a
write using the currently staged `(ts, val)` fields. -/
def unguardedAlg2WriteHandler {k f n : ℕ} (bTarget : Alg2Reg k f n)
    (curTs : ℕ) (curVal : Fin (k + 1)) (st : Alg2State k f n) :
    ClientAct (Alg2Reg k f n) (ℕ × Fin (k + 1)) (Fin (k + 1)) (Alg2State k f n) :=
  .trigger bTarget (.write (curTs, curVal)) st

/-- **`[ChocklerS17-E7, P2-1]` Refutation (Unguarded Response Handler & Torn Payload):**
For `k = 2, f = 1, n = 3` (or `k = 1` with `Fin 3`):
1. (`[E7]`) After a write completes (`phase = .idle`), a delayed `.writeAck` on `b₀ ∈ oldWriteInFlight`
   leaves repaired `alg2Alg` idle (`nextAction = .idle`), while the paper's unguarded lines 29–34
   handler emits an extraneous `.write (1, 1)` when `curTs = 1` was still cached.
2. (`[P2-1]`) If a subsequent `write(2)` updates `val ← 2` before `ts` advances from `1` to `2`,
   the unguarded handler emits torn `(1, 2)` (`ts = 1 < 2`), whereas repaired `alg2Alg` ignores
   `oldWriteInFlight` responses and only emits `(ts, v)` atomically inside `.writing ts v`. -/
theorem chocklerS17_E7_P2_1_unguarded_handler_refutation :
    let hf : 1 ≤ 1 := le_refl 1
    let hn : 2 * 1 + 1 ≤ 3 := le_refl 3
    let hk : 1 ≤ 2 := by omega
    let b0 : Alg2Reg 2 1 3 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
    let stIdle : Alg2State 2 1 3 :=
      { phase := .idle, oldReadInFlight := ∅, scanSent := ∅, scanAcked := ∅,
        bestTs := 1, bestVal := 1, oldWriteInFlight := {b0}, writeSent := ∅, writeAcked := ∅ }
    let stAfter : Alg2State 2 1 3 :=
      (alg2Alg hk hf hn).onRespond (.writer 0) stIdle b0 .writeAck
    (alg2Alg hk hf hn).nextAction (.writer 0) stAfter = .idle ∧
    unguardedAlg2WriteHandler b0 1 ⟨1, by decide⟩ stIdle =
      .trigger b0 (.write (1, ⟨1, by decide⟩)) stIdle ∧
    unguardedAlg2WriteHandler b0 1 ⟨2, by decide⟩ stIdle =
      .trigger b0 (.write (1, ⟨2, by decide⟩)) stIdle := by
  exact ⟨rfl, rfl, rfl⟩


/-! ## Section 3: Structural Invariant, `Observation 3`, and Wait-Freedom (`alg2_waitFree`) -/

/-- Phase-to-active-operation consistency predicate for `alg2Alg`. -/
abbrev Alg2PhaseAct {k : ℕ} (c : Client k) (ph : Alg2Phase k)
    (act : Option (ActiveOp (Fin (k + 1)))) : Prop :=
  (ph = .idle ↔ act = none) ∧
  ((ph = .readCollect ∨ ∃ v, ph = .readyRead v) ↔ act = some .read) ∧
  (∀ v, ph = .writeCollect v → ∃ i, c = .writer i ∧ act = some (.write v)) ∧
  (∀ ts v, ph = .writing ts v → ∃ i, c = .writer i ∧ act = some (.write v)) ∧
  (ph = .readyWrite → ∃ i v, c = .writer i ∧ act = some (.write v))

/-- Structural client invariant for `alg2Alg` holding on EVERY valid run (without `WriteSequential`).
Captures `Observation 3` (`oldWriteInFlight.card ≤ f`), disjoint in-flight sets, and pending ops. -/
structure Alg2ClientInv {k f n : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    (cfg : Cfg (alg2Alg hk hf hn)) (c : Client k) : Prop where
  hphaseAct : Alg2PhaseAct c (cfg.clientState c).phase (cfg.activeOp c)
  hreadSub : (cfg.clientState c).scanAcked ⊆ (cfg.clientState c).scanSent
  hreadDisj : Disjoint (cfg.clientState c).oldReadInFlight (cfg.clientState c).scanSent
  hreadQuorum : ((cfg.clientState c).phase = .readCollect ∨
      ∃ v, (cfg.clientState c).phase = .writeCollect v) →
    (readAckedServers hf hn (cfg.clientState c).scanAcked).card < n - f
  hreadCleared : ((cfg.clientState c).phase ≠ .readCollect ∧
      ∀ v, (cfg.clientState c).phase ≠ .writeCollect v) →
    (cfg.clientState c).scanSent = ∅ ∧ (cfg.clientState c).scanAcked = ∅
  hwriteWriter : ∀ i : Fin k, c = .writer i →
    (cfg.clientState c).oldWriteInFlight ⊆ alg2BucketRegs (alg2BucketOf hf hn i) ∧
    (cfg.clientState c).oldWriteInFlight.card ≤ f ∧
    (cfg.clientState c).writeSent ⊆ alg2BucketRegs (alg2BucketOf hf hn i) ∧
    (cfg.clientState c).writeAcked ⊆ (cfg.clientState c).writeSent ∧
    Disjoint (cfg.clientState c).oldWriteInFlight (cfg.clientState c).writeSent ∧
    (∀ ts v, (cfg.clientState c).phase = .writing ts v →
      (cfg.clientState c).writeAcked.card <
        alg2BucketSize k f n (alg2BucketOf hf hn i).val - f) ∧
    ((∀ ts v, (cfg.clientState c).phase ≠ .writing ts v) →
      (cfg.clientState c).writeSent = ∅ ∧ (cfg.clientState c).writeAcked = ∅)
  hwriteReader : (∀ i : Fin k, c ≠ .writer i) →
    (cfg.clientState c).oldWriteInFlight = ∅ ∧
    (cfg.clientState c).writeSent = ∅ ∧ (cfg.clientState c).writeAcked = ∅
  hpendReadMem : ∀ p ∈ cfg.pending, p.id.1 = c → p.op = .read →
    p.reg ∈ (cfg.clientState c).oldReadInFlight ∪
      ((cfg.clientState c).scanSent \ (cfg.clientState c).scanAcked)
  hpendReadCov : ∀ b ∈ (cfg.clientState c).oldReadInFlight ∪
      ((cfg.clientState c).scanSent \ (cfg.clientState c).scanAcked),
    ∃ p ∈ cfg.pending, p.id.1 = c ∧ p.reg = b ∧ p.op = .read
  hpendReadUniq : ∀ p₁ ∈ cfg.pending, ∀ p₂ ∈ cfg.pending,
    p₁.id.1 = c → p₂.id.1 = c → p₁.reg = p₂.reg → p₁.op = .read → p₂.op = .read → p₁ = p₂
  hpendWriteMem : ∀ p ∈ cfg.pending, p.id.1 = c → isWriteOp p.op = true →
    p.reg ∈ (cfg.clientState c).oldWriteInFlight ∪
      ((cfg.clientState c).writeSent \ (cfg.clientState c).writeAcked)
  hpendWriteCov : ∀ b ∈ (cfg.clientState c).oldWriteInFlight ∪
      ((cfg.clientState c).writeSent \ (cfg.clientState c).writeAcked),
    ∃ p ∈ cfg.pending, p.id.1 = c ∧ p.reg = b ∧ isWriteOp p.op = true
  hpendWriteUniq : ∀ p₁ ∈ cfg.pending, ∀ p₂ ∈ cfg.pending,
    p₁.id.1 = c → p₂.id.1 = c → p₁.reg = p₂.reg →
    isWriteOp p₁.op = true → isWriteOp p₂.op = true → p₁ = p₂

/-- Helper: updating only `mem`, `nextSeq`, `crashedServers`, `crashedClients`, or another
client's state preserves `Alg2ClientInv c`. -/
private theorem alg2ClientInv_frame {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f} {hn : 2 * f + 1 ≤ n}
    {cfg cfg' : Cfg (alg2Alg hk hf hn)} {c : Client k}
    (hinv : Alg2ClientInv hk hf hn cfg c)
    (hst : cfg'.clientState c = cfg.clientState c)
    (hact : cfg'.activeOp c = cfg.activeOp c)
    (hp : ∀ q, (q ∈ cfg'.pending ∧ q.id.1 = c) ↔ (q ∈ cfg.pending ∧ q.id.1 = c)) :
    Alg2ClientInv hk hf hn cfg' c := by
  have h1 : ∀ q ∈ cfg'.pending, q.id.1 = c → q ∈ cfg.pending := fun q hq hqc => ((hp q).1 ⟨hq, hqc⟩).1
  have h2 : ∀ q ∈ cfg.pending, q.id.1 = c → q ∈ cfg'.pending := fun q hq hqc => ((hp q).2 ⟨hq, hqc⟩).1
  exact ⟨hst ▸ hact ▸ hinv.hphaseAct, hst ▸ hinv.hreadSub, hst ▸ hinv.hreadDisj,
    hst ▸ hinv.hreadQuorum, hst ▸ hinv.hreadCleared, fun i hi => hst ▸ hinv.hwriteWriter i hi,
    fun hi => hst ▸ hinv.hwriteReader hi, fun q hq hqc => hst ▸ hinv.hpendReadMem q (h1 q hq hqc) hqc,
    fun b hb => let ⟨q, hq, h⟩ := hinv.hpendReadCov b (hst ▸ hb); ⟨q, h2 q hq h.1, h⟩,
    fun p₁ h₁ p₂ h₂ h1c h2c => hinv.hpendReadUniq p₁ (h1 p₁ h₁ h1c) p₂ (h1 p₂ h₂ h2c) h1c h2c,
    fun q hq hqc => hst ▸ hinv.hpendWriteMem q (h1 q hq hqc) hqc,
    fun b hb => let ⟨q, hq, h⟩ := hinv.hpendWriteCov b (hst ▸ hb); ⟨q, h2 q hq h.1, h⟩,
    fun p₁ h₁ p₂ h₂ h1c h2c => hinv.hpendWriteUniq p₁ (h1 p₁ h₁ h1c) p₂ (h1 p₂ h₂ h2c) h1c h2c⟩

/-- Helper: `Observation 3` single-bucket cardinality bound when completing a write phase. -/
private theorem alg2_obs3_card_le {k f n : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f)
    (hn : 2 * f + 1 ≤ n) (j : Fin (alg2M k f n))
    {old sent acked : Finset (Alg2Reg k f n)} {b : Alg2Reg k f n}
    (holdSub : old ⊆ alg2BucketRegs j) (hsentSub : sent ⊆ alg2BucketRegs j)
    (hackSub : acked ⊆ sent) (hdisj : Disjoint old sent) (hb : b ∈ sent)
    (hge : alg2BucketSize k f n j.val - f ≤ (insert b acked).card) :
    (old ∪ (sent \ insert b acked)).card ≤ f := by
  have hsubF := alg2BucketSize_sub_f_ge hk hf hn j; let ack' := insert b acked
  have hack'Sub : ack' ⊆ alg2BucketRegs j := fun x hx =>
    (Finset.mem_insert.1 hx).elim (fun h => h ▸ hsentSub hb) (fun hx => hsentSub (hackSub hx))
  have hsubDiff : old ∪ (sent \ ack') ⊆ alg2BucketRegs j \ ack' := fun x hx => Finset.mem_sdiff.2 <|
    (Finset.mem_union.1 hx).elim
      (fun h => ⟨holdSub h, fun ha => Finset.disjoint_left.1 hdisj h
        ((Finset.mem_insert.1 ha).elim (· ▸ hb) (hackSub ·))⟩)
      (fun h => ⟨hsentSub (Finset.mem_sdiff.1 h).1, (Finset.mem_sdiff.1 h).2⟩)
  have h1 := Finset.card_le_card hsubDiff
  have h2 := Finset.card_sdiff_add_card_inter (alg2BucketRegs (k := k) (f := f) (n := n) j) ack'
  rw [Finset.inter_eq_right.2 hack'Sub, card_alg2BucketRegs] at h2
  have hleSz : ack'.card ≤ alg2BucketSize k f n j.val :=
    (Finset.card_le_card hack'Sub).trans_eq (card_alg2BucketRegs j)
  dsimp only [ack'] at h1 h2 hleSz; omega

/-- Helper: two elements of a list with `Nodup` IDs and equal IDs are equal. -/
private theorem eq_of_mem_nodup_id {k : ℕ} {B RegVal : Type}
    {ps : List (PendingOp k B RegVal)} (hnodup : (ps.map PendingOp.id).Nodup)
    {p₁ p₂ : PendingOp k B RegVal} (h₁ : p₁ ∈ ps) (h₂ : p₂ ∈ ps) (hid : p₁.id = p₂.id) :
    p₁ = p₂ := by
  have h1 := find?_pending_eq_some_of_mem hnodup h₁
  have h2 := find?_pending_eq_some_of_mem hnodup h₂
  rw [hid] at h1; exact Option.some.inj (h1.symm.trans h2)

/-- Combined global structural invariant for `alg2Alg`: `PendingWellFormed`, pending-outcome
kind consistency, and per-client `Alg2ClientInv`. -/
structure Alg2StructInv {k f n : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    (cfg : Cfg (alg2Alg hk hf hn)) : Prop where
  hpwf : PendingWellFormed cfg
  hkind : ∀ p ∈ cfg.pending, ∀ out, p.linOutcome = some out →
    (∃ u, p.op = .read ∧ out = .readVal u) ∨ (isWriteOp p.op = true ∧ out = .writeAck)
  hclient : ∀ c, Alg2ClientInv hk hf hn cfg c

/-- Helper characterizing `alg2NextAction ... = .trigger b op st'`. -/
private theorem alg2NextAction_trigger_spec {k f n : ℕ} (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    {c : Client k} {st st' : Alg2State k f n} {b : Alg2Reg k f n} {op : RWOp (ℕ × Fin (k + 1))}
    (htrig : alg2NextAction hf hn c st = .trigger b op st') :
    ((st.phase = .readCollect ∨ ∃ v, st.phase = .writeCollect v) ∧
      op = .read ∧ b ∉ st.oldReadInFlight ∧ b ∉ st.scanSent ∧
      st' = { st with scanSent := insert b st.scanSent }) ∨
    (∃ i ts v, c = .writer i ∧ st.phase = .writing ts v ∧ op = .write (ts, v) ∧
      b ∈ alg2BucketRegs (alg2BucketOf hf hn i) ∧
      b ∉ st.oldWriteInFlight ∧ b ∉ st.writeSent ∧
      st' = { st with writeSent := insert b st.writeSent }) := by
  cases hph : st.phase with
  | idle | readyRead _ | readyWrite => simp [alg2NextAction, hph] at htrig
  | readCollect | writeCollect v =>
    simp only [alg2NextAction, hph] at htrig
    cases hf1 : (alg2AllRegs k f n).find? (fun b => decide (b ∉ st.oldReadInFlight ∧ b ∉ st.scanSent)) with
    | none => simp only [hf1] at htrig; cases htrig
    | some b0 =>
      simp only [hf1, ClientAct.trigger.injEq] at htrig; rcases htrig with ⟨rfl, rfl, rfl⟩
      have hs := List.find?_some hf1; simp only [decide_eq_true_eq] at hs
      first
      | exact Or.inl ⟨Or.inl rfl, rfl, hs.1, hs.2, rfl⟩
      | exact Or.inl ⟨Or.inr ⟨_, rfl⟩, rfl, hs.1, hs.2, rfl⟩
  | writing ts v =>
    cases hc : c with
    | reader _ => simp [alg2NextAction, hph, hc] at htrig
    | writer i =>
      simp only [alg2NextAction, hph, hc] at htrig
      cases hf1 : (alg2BucketRegList k f n (alg2BucketOf hf hn i)).find?
          (fun b => decide (b ∉ st.oldWriteInFlight ∧ b ∉ st.writeSent)) with
      | none => simp only [hf1] at htrig; cases htrig
      | some b0 =>
        simp only [hf1, ClientAct.trigger.injEq] at htrig; rcases htrig with ⟨rfl, rfl, rfl⟩
        have hs := List.find?_some hf1; simp only [decide_eq_true_eq] at hs
        have hmem := mem_alg2BucketRegList_iff.1 (List.mem_of_find?_eq_some hf1)
        exact Or.inr ⟨i, ts, v, rfl, rfl, rfl, mem_alg2BucketRegs.2 hmem, hs.1, hs.2, rfl⟩

private theorem mem_erase_union_iff {α : Type} [DecidableEq α] {o s a : Finset α} {x y : α}
    (hns : x ∉ s) : y ∈ o.erase x ∪ (s \ a) ↔ y ∈ o ∪ (s \ a) ∧ y ≠ x := by
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
  exact ⟨fun h => h.elim (fun ⟨hne, ho⟩ => ⟨Or.inl ho, hne⟩) (fun h => ⟨Or.inr h, fun e => hns (e ▸ h.1)⟩),
    fun ⟨h, hne⟩ => h.elim (fun ho => Or.inl ⟨hne, ho⟩) Or.inr⟩

private theorem mem_union_sdiff_insert_iff {α : Type} [DecidableEq α] {o s a : Finset α} {x y : α}
    (hno : x ∉ o) : y ∈ o ∪ (s \ insert x a) ↔ y ∈ o ∪ (s \ a) ∧ y ≠ x := by
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
  exact ⟨fun h => h.elim (fun ho => ⟨Or.inl ho, fun e => hno (e ▸ ho)⟩)
      (fun ⟨hs, hna⟩ => ⟨Or.inr ⟨hs, fun ha => hna (Or.inr ha)⟩, fun hx => hna (Or.inl hx)⟩),
    fun ⟨h, hne⟩ => h.elim Or.inl (fun ⟨hs, ha⟩ => Or.inr ⟨hs, fun h => h.elim hne ha⟩)⟩

private theorem erasePending_same_inv {k : ℕ} {B Val : Type} [DecidableEq B]
    {old sent ack old' sent' ack' : Finset B} {opId : OpId k}
    {p : PendingOp k B Val} {pending : List (PendingOp k B Val)} {isKind : RWOp Val → Prop}
    (hpwf : (pending.map PendingOp.id).Nodup) (hpMem : p ∈ pending) (hpId : p.id = opId) (hk : isKind p.op)
    (hmem : ∀ q ∈ pending, q.id.1 = p.id.1 → isKind q.op → q.reg ∈ old ∪ (sent \ ack))
    (hcov : ∀ b ∈ old ∪ (sent \ ack), ∃ q ∈ pending, q.id.1 = p.id.1 ∧ q.reg = b ∧ isKind q.op)
    (huniq : ∀ p₁ ∈ pending, ∀ p₂ ∈ pending, p₁.id.1 = p.id.1 → p₂.id.1 = p.id.1 →
      p₁.reg = p₂.reg → isKind p₁.op → isKind p₂.op → p₁ = p₂)
    (hdiff : ∀ b, b ∈ old' ∪ (sent' \ ack') ↔ b ∈ old ∪ (sent \ ack) ∧ b ≠ p.reg) :
    (∀ q ∈ erasePending opId pending, q.id.1 = p.id.1 → isKind q.op → q.reg ∈ old' ∪ (sent' \ ack')) ∧
    (∀ b ∈ old' ∪ (sent' \ ack'), ∃ q ∈ erasePending opId pending,
      q.id.1 = p.id.1 ∧ q.reg = b ∧ isKind q.op) ∧
    (∀ p₁ ∈ erasePending opId pending, ∀ p₂ ∈ erasePending opId pending,
      p₁.id.1 = p.id.1 → p₂.id.1 = p.id.1 → p₁.reg = p₂.reg →
      isKind p₁.op → isKind p₂.op → p₁ = p₂) := by
  have hmemEr := mem_erasePending_iff (opId := opId) hpwf
  refine ⟨fun q hq hqc hqk => ?_, fun b0 hb0 => ?_,
    fun p₁ h₁ p₂ h₂ => huniq p₁ ((hmemEr p₁).1 h₁).1 p₂ ((hmemEr p₂).1 h₂).1⟩
  · rcases (hmemEr q).1 hq with ⟨hq0, hqne⟩
    exact (hdiff q.reg).2 ⟨hmem q hq0 hqc hqk, fun hqr =>
      hqne (hpId ▸ congrArg PendingOp.id (huniq q hq0 p hpMem hqc rfl hqr hqk hk))⟩
  · obtain ⟨hbOld, hne⟩ := (hdiff b0).1 hb0; obtain ⟨q, hq0, hqc, hreg, hop⟩ := hcov b0 hbOld
    exact ⟨q, (hmemEr q).2 ⟨hq0, fun hid => hne
      (by have := eq_of_mem_nodup_id hpwf hq0 hpMem (hid.trans hpId.symm); rw [← hreg, this])⟩,
      hqc, hreg, hop⟩

private theorem erasePending_other_inv {k : ℕ} {B Val : Type}
    {s s' : Finset B} {opId : OpId k} {p : PendingOp k B Val}
    {pending : List (PendingOp k B Val)} {isKind : RWOp Val → Prop}
    (hpwf : (pending.map PendingOp.id).Nodup) (hpMem : p ∈ pending) (hpId : p.id = opId) (hnk : ¬ isKind p.op)
    (hmem : ∀ q ∈ pending, q.id.1 = p.id.1 → isKind q.op → q.reg ∈ s)
    (hcov : ∀ b ∈ s, ∃ q ∈ pending, q.id.1 = p.id.1 ∧ q.reg = b ∧ isKind q.op)
    (huniq : ∀ p₁ ∈ pending, ∀ p₂ ∈ pending, p₁.id.1 = p.id.1 → p₂.id.1 = p.id.1 →
      p₁.reg = p₂.reg → isKind p₁.op → isKind p₂.op → p₁ = p₂) (hsEq : s' = s) :
    (∀ q ∈ erasePending opId pending, q.id.1 = p.id.1 → isKind q.op → q.reg ∈ s') ∧
    (∀ b ∈ s', ∃ q ∈ erasePending opId pending, q.id.1 = p.id.1 ∧ q.reg = b ∧ isKind q.op) ∧
    (∀ p₁ ∈ erasePending opId pending, ∀ p₂ ∈ erasePending opId pending,
      p₁.id.1 = p.id.1 → p₂.id.1 = p.id.1 → p₁.reg = p₂.reg →
      isKind p₁.op → isKind p₂.op → p₁ = p₂) := by
  have hmemEr := mem_erasePending_iff (opId := opId) hpwf; subst hsEq
  refine ⟨fun q hq => hmem q ((hmemEr q).1 hq).1, fun b0 hb0 => ?_,
    fun p₁ h₁ p₂ h₂ => huniq p₁ ((hmemEr p₁).1 h₁).1 p₂ ((hmemEr p₂).1 h₂).1⟩
  obtain ⟨q, hq0, hqc, hreg, hop⟩ := hcov b0 hb0
  exact ⟨q, (hmemEr q).2 ⟨hq0, fun hid => hnk
    (eq_of_mem_nodup_id hpwf hq0 hpMem (hid.trans hpId.symm) ▸ hop)⟩, hqc, hreg, hop⟩

private theorem alg2ClientInv_respond_read_tail {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f}
    {hn : 2 * f + 1 ≤ n} {cfg cfg' : Cfg (alg2Alg hk hf hn)} {opId : OpId k}
    {p : PendingOp k (Alg2Reg k f n) (ℕ × Fin (k + 1))} {st' : Alg2State k f n}
    (hpwf : PendingWellFormed cfg) (hpMem : p ∈ cfg.pending) (hpId : p.id = opId)
    (hpOp : p.op = .read) (hi : Alg2ClientInv hk hf hn cfg p.id.1)
    (hcs : cfg'.clientState p.id.1 = st') (hact : cfg'.activeOp p.id.1 = cfg.activeOp p.id.1)
    (hpend : cfg'.pending = erasePending opId cfg.pending)
    (hpa : Alg2PhaseAct p.id.1 st'.phase (cfg.activeOp p.id.1))
    (hrs : st'.scanAcked ⊆ st'.scanSent) (hrd : Disjoint st'.oldReadInFlight st'.scanSent)
    (hrq : (st'.phase = .readCollect ∨ ∃ v, st'.phase = .writeCollect v) →
      (readAckedServers hf hn st'.scanAcked).card < n - f)
    (hrc : (st'.phase ≠ .readCollect ∧ ∀ v, st'.phase ≠ .writeCollect v) →
      st'.scanSent = ∅ ∧ st'.scanAcked = ∅)
    (hww : ∀ i, p.id.1 = .writer i → st'.oldWriteInFlight ⊆ alg2BucketRegs (alg2BucketOf hf hn i) ∧
      st'.oldWriteInFlight.card ≤ f ∧ st'.writeSent ⊆ alg2BucketRegs (alg2BucketOf hf hn i) ∧
      st'.writeAcked ⊆ st'.writeSent ∧ Disjoint st'.oldWriteInFlight st'.writeSent ∧
      (∀ ts v, st'.phase = .writing ts v →
        st'.writeAcked.card < alg2BucketSize k f n (alg2BucketOf hf hn i).val - f) ∧
      ((∀ ts v, st'.phase ≠ .writing ts v) → st'.writeSent = ∅ ∧ st'.writeAcked = ∅))
    (hwr : (∀ i, p.id.1 ≠ .writer i) →
      st'.oldWriteInFlight = ∅ ∧ st'.writeSent = ∅ ∧ st'.writeAcked = ∅)
    (hwrUnch : st'.oldWriteInFlight = (cfg.clientState p.id.1).oldWriteInFlight ∧
      st'.writeSent = (cfg.clientState p.id.1).writeSent ∧
      st'.writeAcked = (cfg.clientState p.id.1).writeAcked)
    (hrr : ∀ b, b ∈ st'.oldReadInFlight ∪ (st'.scanSent \ st'.scanAcked) ↔
      b ∈ (cfg.clientState p.id.1).oldReadInFlight ∪
        ((cfg.clientState p.id.1).scanSent \ (cfg.clientState p.id.1).scanAcked) ∧ b ≠ p.reg) :
    Alg2ClientInv hk hf hn cfg' p.id.1 := by
  have hpr := erasePending_same_inv (isKind := fun o => o = .read) hpwf.1 hpMem hpId hpOp
    hi.hpendReadMem hi.hpendReadCov hi.hpendReadUniq hrr
  have hpw := erasePending_other_inv (isKind := fun o => isWriteOp o = true)
    (s' := st'.oldWriteInFlight ∪ (st'.writeSent \ st'.writeAcked))
    hpwf.1 hpMem hpId (by simp [hpOp, isWriteOp]) hi.hpendWriteMem hi.hpendWriteCov hi.hpendWriteUniq
    (by rw [hwrUnch.1, hwrUnch.2.1, hwrUnch.2.2])
  exact ⟨by rw [hcs, hact]; exact hpa, by rw [hcs]; exact hrs, by rw [hcs]; exact hrd,
    by rw [hcs]; exact hrq, by rw [hcs]; exact hrc, fun i hiEq => by rw [hcs]; exact hww i hiEq,
    fun hne => by rw [hcs]; exact hwr hne, fun q hq => by rw [hcs]; exact hpr.1 q (hpend ▸ hq),
    fun b0 hb0 => by rw [hcs] at hb0; obtain ⟨q, hq, h⟩ := hpr.2.1 b0 hb0; exact ⟨q, hpend ▸ hq, h⟩,
    fun p₁ h₁ p₂ h₂ => hpr.2.2 p₁ (hpend ▸ h₁) p₂ (hpend ▸ h₂),
    fun q hq => by rw [hcs]; exact hpw.1 q (hpend ▸ hq),
    fun b0 hb0 => by rw [hcs] at hb0; obtain ⟨q, hq, h⟩ := hpw.2.1 b0 hb0; exact ⟨q, hpend ▸ hq, h⟩,
    fun p₁ h₁ p₂ h₂ => hpw.2.2 p₁ (hpend ▸ h₁) p₂ (hpend ▸ h₂)⟩

private theorem alg2ClientInv_respond_write_tail {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f}
    {hn : 2 * f + 1 ≤ n} {cfg cfg' : Cfg (alg2Alg hk hf hn)} {opId : OpId k}
    {p : PendingOp k (Alg2Reg k f n) (ℕ × Fin (k + 1))} {st' : Alg2State k f n}
    (hpwf : PendingWellFormed cfg) (hpMem : p ∈ cfg.pending) (hpId : p.id = opId)
    (hpWr : isWriteOp p.op = true) (hi : Alg2ClientInv hk hf hn cfg p.id.1)
    (hcs : cfg'.clientState p.id.1 = st') (hact : cfg'.activeOp p.id.1 = cfg.activeOp p.id.1)
    (hpend : cfg'.pending = erasePending opId cfg.pending)
    (hpa : Alg2PhaseAct p.id.1 st'.phase (cfg.activeOp p.id.1))
    (hrs : st'.scanAcked ⊆ st'.scanSent) (hrd : Disjoint st'.oldReadInFlight st'.scanSent)
    (hrq : (st'.phase = .readCollect ∨ ∃ v, st'.phase = .writeCollect v) →
      (readAckedServers hf hn st'.scanAcked).card < n - f)
    (hrc : (st'.phase ≠ .readCollect ∧ ∀ v, st'.phase ≠ .writeCollect v) →
      st'.scanSent = ∅ ∧ st'.scanAcked = ∅)
    (hww : ∀ i, p.id.1 = .writer i → st'.oldWriteInFlight ⊆ alg2BucketRegs (alg2BucketOf hf hn i) ∧
      st'.oldWriteInFlight.card ≤ f ∧ st'.writeSent ⊆ alg2BucketRegs (alg2BucketOf hf hn i) ∧
      st'.writeAcked ⊆ st'.writeSent ∧ Disjoint st'.oldWriteInFlight st'.writeSent ∧
      (∀ ts v, st'.phase = .writing ts v →
        st'.writeAcked.card < alg2BucketSize k f n (alg2BucketOf hf hn i).val - f) ∧
      ((∀ ts v, st'.phase ≠ .writing ts v) → st'.writeSent = ∅ ∧ st'.writeAcked = ∅))
    (hwr : (∀ i, p.id.1 ≠ .writer i) →
      st'.oldWriteInFlight = ∅ ∧ st'.writeSent = ∅ ∧ st'.writeAcked = ∅)
    (hrUnch : st'.oldReadInFlight = (cfg.clientState p.id.1).oldReadInFlight ∧
      st'.scanSent = (cfg.clientState p.id.1).scanSent ∧
      st'.scanAcked = (cfg.clientState p.id.1).scanAcked)
    (hwwr : ∀ b, b ∈ st'.oldWriteInFlight ∪ (st'.writeSent \ st'.writeAcked) ↔
      b ∈ (cfg.clientState p.id.1).oldWriteInFlight ∪
        ((cfg.clientState p.id.1).writeSent \ (cfg.clientState p.id.1).writeAcked) ∧ b ≠ p.reg) :
    Alg2ClientInv hk hf hn cfg' p.id.1 := by
  have hpr := erasePending_other_inv (isKind := fun o => o = .read)
    (s' := st'.oldReadInFlight ∪ (st'.scanSent \ st'.scanAcked))
    hpwf.1 hpMem hpId (fun h => by rw [h] at hpWr; cases hpWr)
    hi.hpendReadMem hi.hpendReadCov hi.hpendReadUniq (by rw [hrUnch.1, hrUnch.2.1, hrUnch.2.2])
  have hpw := erasePending_same_inv (isKind := fun o => isWriteOp o = true) hpwf.1 hpMem hpId hpWr
    hi.hpendWriteMem hi.hpendWriteCov hi.hpendWriteUniq hwwr
  exact ⟨by rw [hcs, hact]; exact hpa, by rw [hcs]; exact hrs, by rw [hcs]; exact hrd,
    by rw [hcs]; exact hrq, by rw [hcs]; exact hrc, fun i hiEq => by rw [hcs]; exact hww i hiEq,
    fun hne => by rw [hcs]; exact hwr hne, fun q hq => by rw [hcs]; exact hpr.1 q (hpend ▸ hq),
    fun b0 hb0 => by rw [hcs] at hb0; obtain ⟨q, hq, h⟩ := hpr.2.1 b0 hb0; exact ⟨q, hpend ▸ hq, h⟩,
    fun p₁ h₁ p₂ h₂ => hpr.2.2 p₁ (hpend ▸ h₁) p₂ (hpend ▸ h₂),
    fun q hq => by rw [hcs]; exact hpw.1 q (hpend ▸ hq),
    fun b0 hb0 => by rw [hcs] at hb0; obtain ⟨q, hq, h⟩ := hpw.2.1 b0 hb0; exact ⟨q, hpend ▸ hq, h⟩,
    fun p₁ h₁ p₂ h₂ => hpw.2.2 p₁ (hpend ▸ h₁) p₂ (hpend ▸ h₂)⟩

private theorem phase_eq_readyWrite_of_nextAction {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f}
    {hn : 2 * f + 1 ≤ n} {i : Fin k} {st st' : Alg2State k f n}
    (hna : (alg2Alg hk hf hn).nextAction (.writer i) st = .returnWrite st') :
    st.phase = .readyWrite ∧ st' = { st with phase := .idle, writeSent := ∅, writeAcked := ∅ } := by
  cases hp0 : st.phase with
  | idle | readyRead _ => simp [alg2Alg, alg2NextAction, hp0] at hna
  | readCollect | writeCollect _ | writing _ _ =>
    simp only [alg2Alg, alg2NextAction, hp0] at hna; split at hna <;> cases hna
  | readyWrite => simp [alg2Alg, alg2NextAction, hp0] at hna; exact ⟨rfl, hna.symm⟩

private theorem phase_eq_readyRead_of_nextAction {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f}
    {hn : 2 * f + 1 ≤ n} {c : Client k} {st st' : Alg2State k f n} {v : Fin (k + 1)}
    (hna : (alg2Alg hk hf hn).nextAction c st = .returnRead v st') :
    st.phase = .readyRead v ∧ st' = { st with phase := .idle, scanSent := ∅, scanAcked := ∅ } := by
  cases hp0 : st.phase with
  | idle | readyWrite => simp [alg2Alg, alg2NextAction, hp0] at hna
  | readCollect | writeCollect _ =>
    simp only [alg2Alg, alg2NextAction, hp0] at hna; split at hna <;> cases hna
  | writing _ _ =>
    simp only [alg2Alg, alg2NextAction, hp0] at hna
    cases hc : c with
    | reader _ => simp [hc] at hna
    | writer _ => simp only [hc] at hna; split at hna <;> cases hna
  | readyRead v0 =>
    simp [alg2Alg, alg2NextAction, hp0] at hna
    exact ⟨congrArg Alg2Phase.readyRead hna.1, hna.2.symm⟩

private theorem mem_union_sdiff_of_empty {α : Type} [DecidableEq α] {o s a : Finset α}
    (hs : s = ∅) (ha : a = ∅) (x : α) : x ∈ o ∪ (s \ a) ↔ x ∈ o := by simp [hs, ha]

private theorem pending_insert_sent_inv {k : ℕ} {B Val : Type} [DecidableEq B]
    {old sent ack : Finset B} {b : B} {op : RWOp Val} {c0 : Client k} {nextSeq : ℕ}
    {pending : List (PendingOp k B Val)} {isKind : RWOp Val → Prop}
    (hmem : ∀ q ∈ pending, q.id.1 = c0 → isKind q.op → q.reg ∈ old ∪ (sent \ ack))
    (hcov : ∀ r ∈ old ∪ (sent \ ack), ∃ q ∈ pending, q.id.1 = c0 ∧ q.reg = r ∧ isKind q.op)
    (huniq : ∀ p₁ ∈ pending, ∀ p₂ ∈ pending, p₁.id.1 = c0 → p₂.id.1 = c0 →
      p₁.reg = p₂.reg → isKind p₁.op → isKind p₂.op → p₁ = p₂)
    (hbKind : isKind op) (hnotOld : b ∉ old) (hnotSent : b ∉ sent) (hnotAck : b ∉ ack) :
    let pending' := pending ++ [⟨(c0, nextSeq), b, op, none⟩]
    let sent' := insert b sent
    (∀ q ∈ pending', q.id.1 = c0 → isKind q.op → q.reg ∈ old ∪ (sent' \ ack)) ∧
    (∀ r ∈ old ∪ (sent' \ ack), ∃ q ∈ pending', q.id.1 = c0 ∧ q.reg = r ∧ isKind q.op) ∧
    (∀ p₁ ∈ pending', ∀ p₂ ∈ pending', p₁.id.1 = c0 → p₂.id.1 = c0 →
      p₁.reg = p₂.reg → isKind p₁.op → isKind p₂.op → p₁ = p₂) := by
  refine ⟨fun q hq hqc hqk => ?_, fun r hr => ?_, fun p₁ h₁ p₂ h₂ h1c h2c hreg ho1 ho2 => ?_⟩
  · rcases List.mem_append.1 hq with hq | hq
    · rcases Finset.mem_union.1 (hmem q hq hqc hqk) with hm | hm
      · exact Finset.mem_union_left _ hm
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2
          ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.1 hm).1, (Finset.mem_sdiff.1 hm).2⟩)
    · simp only [List.mem_singleton] at hq; subst hq
      exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_insert_self _ _, hnotAck⟩)
  · by_cases hbb : r = b
    · rw [hbb]; exact ⟨⟨(c0, nextSeq), b, op, none⟩,
        List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl, hbKind⟩
    · have hbOld : r ∈ old ∪ (sent \ ack) := (Finset.mem_union.1 hr).elim
        (Finset.mem_union_left _) (fun h => let ⟨h1, h2⟩ := Finset.mem_sdiff.1 h
          Finset.mem_union_right _ (Finset.mem_sdiff.2
            ⟨(Finset.mem_insert.1 h1).elim (fun e => False.elim (hbb e)) id, h2⟩))
      obtain ⟨q, hq, hqc, hreg, hop⟩ := hcov r hbOld
      exact ⟨q, List.mem_append_left _ hq, hqc, hreg, hop⟩
  · rcases List.mem_append.1 h₁ with h₁ | h₁ <;> rcases List.mem_append.1 h₂ with h₂ | h₂
    · exact huniq p₁ h₁ p₂ h₂ h1c h2c hreg ho1 ho2
    · simp only [List.mem_singleton] at h₂; subst h₂
      have hm := hmem p₁ h₁ h1c ho1; rw [hreg] at hm
      exact False.elim ((Finset.mem_union.1 hm).elim hnotOld (fun h => hnotSent (Finset.mem_sdiff.1 h).1))
    · simp only [List.mem_singleton] at h₁; subst h₁
      have hm := hmem p₂ h₂ h2c ho2; rw [← hreg] at hm
      exact False.elim ((Finset.mem_union.1 hm).elim hnotOld (fun h => hnotSent (Finset.mem_sdiff.1 h).1))
    · simp only [List.mem_singleton] at h₁ h₂; rw [h₁, h₂]

private theorem pending_append_other_inv {k : ℕ} {B Val : Type}
    {s : Finset B} {b : B} {op : RWOp Val} {c0 : Client k} {nextSeq : ℕ}
    {pending : List (PendingOp k B Val)} {isKind : RWOp Val → Prop}
    (hmem : ∀ q ∈ pending, q.id.1 = c0 → isKind q.op → q.reg ∈ s)
    (hcov : ∀ r ∈ s, ∃ q ∈ pending, q.id.1 = c0 ∧ q.reg = r ∧ isKind q.op)
    (huniq : ∀ p₁ ∈ pending, ∀ p₂ ∈ pending, p₁.id.1 = c0 → p₂.id.1 = c0 →
      p₁.reg = p₂.reg → isKind p₁.op → isKind p₂.op → p₁ = p₂)
    (hnotKind : ¬ isKind op) :
    let pending' := pending ++ [⟨(c0, nextSeq), b, op, none⟩]
    (∀ q ∈ pending', q.id.1 = c0 → isKind q.op → q.reg ∈ s) ∧
    (∀ r ∈ s, ∃ q ∈ pending', q.id.1 = c0 ∧ q.reg = r ∧ isKind q.op) ∧
    (∀ p₁ ∈ pending', ∀ p₂ ∈ pending', p₁.id.1 = c0 → p₂.id.1 = c0 →
      p₁.reg = p₂.reg → isKind p₁.op → isKind p₂.op → p₁ = p₂) := by
  refine ⟨fun q hq hqc hqk => (List.mem_append.1 hq).elim (fun h => hmem q h hqc hqk)
      (fun h => by simp only [List.mem_singleton] at h; subst h; exact False.elim (hnotKind hqk)),
    fun r hr => let ⟨q, hq, h1, h2, h3⟩ := hcov r hr; ⟨q, List.mem_append_left _ hq, h1, h2, h3⟩,
    fun p₁ h₁ p₂ h₂ h1c h2c hreg ho1 ho2 => ?_⟩
  rcases List.mem_append.1 h₁ with h₁ | h₁ <;> rcases List.mem_append.1 h₂ with h₂ | h₂
  · exact huniq p₁ h₁ p₂ h₂ h1c h2c hreg ho1 ho2
  · simp only [List.mem_singleton] at h₂; subst h₂; exact False.elim (hnotKind ho2)
  · simp only [List.mem_singleton] at h₁; subst h₁; exact False.elim (hnotKind ho1)
  · simp only [List.mem_singleton] at h₁ h₂; rw [h₁, h₂]

private theorem alg2ClientInv_noPending_step {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f}
    {hn : 2 * f + 1 ≤ n} {cfg cfg' : Cfg (alg2Alg hk hf hn)}
    (hinv : Alg2StructInv hk hf hn cfg) {c0 : Client k} {st' : Alg2State k f n}
    {act' : Option (ActiveOp (Fin (k + 1)))}
    (hpwf' : PendingWellFormed cfg')
    (hcs : cfg'.clientState c0 = st') (hact : cfg'.activeOp c0 = act') (hpend : cfg'.pending = cfg.pending)
    (hcNe : ∀ c, c ≠ c0 → cfg'.clientState c = cfg.clientState c ∧ cfg'.activeOp c = cfg.activeOp c)
    (hpa : Alg2PhaseAct c0 st'.phase act')
    (hrs : st'.scanAcked ⊆ st'.scanSent) (hrd : Disjoint st'.oldReadInFlight st'.scanSent)
    (hrq : (st'.phase = .readCollect ∨ ∃ v, st'.phase = .writeCollect v) →
      (readAckedServers hf hn st'.scanAcked).card < n - f)
    (hrc : (st'.phase ≠ .readCollect ∧ ∀ v, st'.phase ≠ .writeCollect v) →
      st'.scanSent = ∅ ∧ st'.scanAcked = ∅)
    (hww : ∀ i, c0 = .writer i → st'.oldWriteInFlight ⊆ alg2BucketRegs (alg2BucketOf hf hn i) ∧
      st'.oldWriteInFlight.card ≤ f ∧ st'.writeSent ⊆ alg2BucketRegs (alg2BucketOf hf hn i) ∧
      st'.writeAcked ⊆ st'.writeSent ∧ Disjoint st'.oldWriteInFlight st'.writeSent ∧
      (∀ ts v, st'.phase = .writing ts v →
        st'.writeAcked.card < alg2BucketSize k f n (alg2BucketOf hf hn i).val - f) ∧
      ((∀ ts v, st'.phase ≠ .writing ts v) → st'.writeSent = ∅ ∧ st'.writeAcked = ∅))
    (hwr : (∀ i, c0 ≠ .writer i) → st'.oldWriteInFlight = ∅ ∧ st'.writeSent = ∅ ∧ st'.writeAcked = ∅)
    (hreadEq : st'.oldReadInFlight ∪ (st'.scanSent \ st'.scanAcked) =
      (cfg.clientState c0).oldReadInFlight ∪
        ((cfg.clientState c0).scanSent \ (cfg.clientState c0).scanAcked))
    (hwriteEq : st'.oldWriteInFlight ∪ (st'.writeSent \ st'.writeAcked) =
      (cfg.clientState c0).oldWriteInFlight ∪
        ((cfg.clientState c0).writeSent \ (cfg.clientState c0).writeAcked)) :
    Alg2StructInv hk hf hn cfg' := by
  refine ⟨hpwf', hpend ▸ hinv.hkind, fun c => ?_⟩
  by_cases hc : c = c0
  · subst hc; have hi := hinv.hclient c
    exact ⟨by rw [hcs, hact]; exact hpa, by rw [hcs]; exact hrs, by rw [hcs]; exact hrd,
      by rw [hcs]; exact hrq, by rw [hcs]; exact hrc, fun i hiEq => by rw [hcs]; exact hww i hiEq,
      fun hne => by rw [hcs]; exact hwr hne,
      fun q hq => by rw [hcs, hreadEq]; exact hi.hpendReadMem q (hpend ▸ hq),
      fun b hb => by rw [hcs, hreadEq] at hb; obtain ⟨q, hq, h⟩ := hi.hpendReadCov b hb; exact ⟨q, hpend ▸ hq, h⟩,
      fun p₁ h₁ p₂ h₂ => hi.hpendReadUniq p₁ (hpend ▸ h₁) p₂ (hpend ▸ h₂),
      fun q hq => by rw [hcs, hwriteEq]; exact hi.hpendWriteMem q (hpend ▸ hq),
      fun b hb => by rw [hcs, hwriteEq] at hb; obtain ⟨q, hq, h⟩ := hi.hpendWriteCov b hb; exact ⟨q, hpend ▸ hq, h⟩,
      fun p₁ h₁ p₂ h₂ => hi.hpendWriteUniq p₁ (hpend ▸ h₁) p₂ (hpend ▸ h₂)⟩
  · exact alg2ClientInv_frame (hinv.hclient c) (hcNe c hc).1 (hcNe c hc).2 (by simp [hpend])

/-- Helper: `stepCfg` preserves `Alg2StructInv` on `alg2Alg`. -/
private theorem stepCfg_preserves_alg2StructInv {k f n : ℕ}
    (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    {cfg cfg' : Cfg (alg2Alg hk hf hn)} {a : StepAct k (Fin n) (Fin (k + 1))}
    (hinv : Alg2StructInv hk hf hn cfg) (hstep : stepCfg (alg2Alg hk hf hn) cfg a = some cfg') :
    Alg2StructInv hk hf hn cfg' := by
  have hpwf' := stepCfg_preserves_pendingWellFormed hinv.hpwf hstep
  cases a with
  | crashServer _ | crashClient _ =>
    simp only [stepCfg, Option.some.injEq] at hstep; subst hstep
    exact ⟨hpwf', hinv.hkind, fun c => alg2ClientInv_frame (hinv.hclient c) rfl rfl (fun _ => Iff.rfl)⟩
  | invokeWrite i v =>
    simp only [stepCfg] at hstep; split_ifs at hstep with hcnd
    cases hna : (alg2Alg hk hf hn).nextAction (.writer i) (cfg.clientState (.writer i)) <;> simp [hna] at hstep
    subst hstep; have hi := hinv.hclient (.writer i)
    have hidle : (cfg.clientState (.writer i)).phase = .idle := hi.hphaseAct.1.2 hcnd.2
    have hsc := hi.hreadCleared ⟨(by rw [hidle]; intro h; cases h), (fun _ h => by rw [hidle] at h; cases h)⟩
    have hwr := (hi.hwriteWriter i rfl).2.2.2.2.2.2 (fun _ _ h => by rw [hidle] at h; cases h)
    exact alg2ClientInv_noPending_step hinv hpwf'
      (st' := (alg2Alg hk hf hn).onInvokeWrite i (cfg.clientState (.writer i)) v) (act' := some (.write v))
      (Function.update_self _ _ _) (Function.update_self _ _ _) rfl
      (fun _ hc => ⟨Function.update_of_ne hc _ _, Function.update_of_ne hc _ _⟩)
      (by simp [alg2Alg]; exact ⟨(by simp), (by simp), (fun _ h => by cases h; exact ⟨i, rfl, rfl⟩),
        (fun _ _ h => (by cases h)), (fun h => (by cases h))⟩)
      (by simp [alg2Alg]) (by simp [alg2Alg])
      (fun _ => by dsimp only [alg2Alg]; exact card_readAckedServers_empty_lt hk hf hn)
      (fun hne => by simp only [alg2Alg] at hne; exact False.elim (hne.2 v rfl))
      (fun i' hi' => by
        have heq : i' = i := by cases hi'; rfl
        subst heq; have hww := hi.hwriteWriter i' rfl; dsimp only [alg2Alg]
        exact ⟨hww.1, hww.2.1, Finset.empty_subset _, Finset.empty_subset _,
          Disjoint.symm (Finset.disjoint_empty_left _), (fun _ _ h => (by cases h)), (fun _ => ⟨rfl, rfl⟩)⟩)
      (fun hne => False.elim (hne i rfl)) (by simp [alg2Alg, hsc.1, hsc.2]) (by simp [alg2Alg, hwr.1, hwr.2])
  | invokeRead c0 =>
    simp only [stepCfg] at hstep; split_ifs at hstep with hcnd
    cases hna : (alg2Alg hk hf hn).nextAction c0 (cfg.clientState c0) <;> simp [hna] at hstep
    subst hstep; have hi := hinv.hclient c0
    have hidle : (cfg.clientState c0).phase = .idle := hi.hphaseAct.1.2 hcnd.2
    have hsc := hi.hreadCleared ⟨(by rw [hidle]; intro h; cases h), (fun _ h => by rw [hidle] at h; cases h)⟩
    have hws : (cfg.clientState c0).writeSent = ∅ ∧ (cfg.clientState c0).writeAcked = ∅ := by
      cases hc' : c0 with
      | writer i => subst hc'; exact (hi.hwriteWriter i rfl).2.2.2.2.2.2 (fun _ _ h => by rw [hidle] at h; cases h)
      | reader _ => subst hc'; have hr := hi.hwriteReader (by simp); exact ⟨hr.2.1, hr.2.2⟩
    exact alg2ClientInv_noPending_step hinv hpwf'
      (st' := (alg2Alg hk hf hn).onInvokeRead c0 (cfg.clientState c0)) (act' := some .read)
      (Function.update_self _ _ _) (Function.update_self _ _ _) rfl
      (fun _ hc => ⟨Function.update_of_ne hc _ _, Function.update_of_ne hc _ _⟩)
      (by dsimp only [alg2Alg]; exact ⟨(by simp), (by simp), (fun _ h => (by cases h)),
        (fun _ _ h => (by cases h)), (fun h => (by cases h))⟩)
      (by simp [alg2Alg]) (by simp [alg2Alg])
      (fun _ => by dsimp only [alg2Alg]; exact card_readAckedServers_empty_lt hk hf hn)
      (fun hne => by simp only [alg2Alg] at hne; exact False.elim (hne.1 rfl))
      (fun i hiEq => by
        have hww := hi.hwriteWriter i hiEq
        have _ := hww.2.2.2.2.2.2 (fun _ _ h => by rw [hidle] at h; cases h)
        dsimp only [alg2Alg]
        exact ⟨hww.1, hww.2.1, Finset.empty_subset _, Finset.empty_subset _,
          Disjoint.symm (Finset.disjoint_empty_left _), (fun _ _ h => (by cases h)), (fun _ => ⟨rfl, rfl⟩)⟩)
      (fun hne => by have hwr := hi.hwriteReader hne; dsimp only [alg2Alg]; exact ⟨hwr.1, rfl, rfl⟩)
      (by simp [alg2Alg, hsc.1, hsc.2]) (by simp [alg2Alg, hws.1, hws.2])
  | trigger c0 =>
    simp only [stepCfg] at hstep; split_ifs at hstep
    cases hna : (alg2Alg hk hf hn).nextAction c0 (cfg.clientState c0) <;> simp [hna] at hstep
    rename_i b op st'; subst hstep
    have hspec := alg2NextAction_trigger_spec hf hn hna
    let pNew : PendingOp k (Alg2Reg k f n) (ℕ × Fin (k + 1)) := ⟨(c0, cfg.nextSeq c0), b, op, none⟩
    have hpNewId : pNew ∉ cfg.pending := fun h =>
      Nat.lt_irrefl _ (hinv.hpwf.2 pNew h)
    refine ⟨hpwf', fun p hp out hout => ?_, fun c => ?_⟩
    · rcases List.mem_append.1 hp with hp | hp
      · exact hinv.hkind p hp out hout
      · simp only [List.mem_singleton] at hp; subst hp; cases hout
    · by_cases hc : c = c0
      · subst hc; have hi := hinv.hclient c
        rcases hspec with ⟨hph, rfl, hnotOld, hnotSent, rfl⟩ |
            ⟨i, ts, v, rfl, hph, rfl, hbReg, hnotOld, hnotSent, rfl⟩
        · have hdisj' : Disjoint (cfg.clientState c).oldReadInFlight (insert b (cfg.clientState c).scanSent) :=
            Finset.disjoint_insert_right.2 ⟨hnotOld, hi.hreadDisj⟩
          have hsub' : (cfg.clientState c).scanAcked ⊆ insert b (cfg.clientState c).scanSent :=
            Finset.Subset.trans hi.hreadSub (Finset.subset_insert _ _)
          have hnotAck : b ∉ (cfg.clientState c).scanAcked := fun h => hnotSent (hi.hreadSub h)
          have hpr := pending_insert_sent_inv (isKind := fun o => o = .read) (op := .read)
            hi.hpendReadMem hi.hpendReadCov hi.hpendReadUniq rfl hnotOld hnotSent hnotAck
            (nextSeq := cfg.nextSeq c)
          have hpw := pending_append_other_inv (isKind := fun o => isWriteOp o = true) (op := .read)
            hi.hpendWriteMem hi.hpendWriteCov hi.hpendWriteUniq (by simp [isWriteOp])
            (nextSeq := cfg.nextSeq c) (b := b)
          refine ⟨by dsimp only; rw [Function.update_self]; rcases hph with h | ⟨v, h⟩ <;> simpa [h] using hi.hphaseAct,
            by dsimp only; rw [Function.update_self]; exact hsub',
            by dsimp only; rw [Function.update_self]; exact hdisj',
            fun _ => by dsimp only; rw [Function.update_self]; exact hi.hreadQuorum hph,
            fun hne => by
              simp only [Function.update_self] at hne
              exact False.elim (by rcases hph with h | ⟨v, h⟩; exact hne.1 h; exact hne.2 v h),
            fun i hiEq => by dsimp only; rw [Function.update_self]; exact hi.hwriteWriter i hiEq,
            fun hne => by dsimp only; rw [Function.update_self]; exact hi.hwriteReader hne,
            fun q hq => by dsimp only; rw [Function.update_self]; exact hpr.1 q hq,
            fun b0 hb0 => by dsimp only at hb0; rw [Function.update_self] at hb0; exact hpr.2.1 b0 hb0, hpr.2.2,
            fun q hq => by dsimp only; rw [Function.update_self]; exact hpw.1 q hq,
            fun b0 hb0 => by dsimp only at hb0; rw [Function.update_self] at hb0; exact hpw.2.1 b0 hb0, hpw.2.2⟩
        · have hww := hi.hwriteWriter i rfl
          have hdisj' := Finset.disjoint_insert_right.2 ⟨hnotOld, hww.2.2.2.2.1⟩
          have hsub' := Finset.Subset.trans hww.2.2.2.1 (Finset.subset_insert b _)
          have hsentSub' := Finset.insert_subset_iff.2 ⟨hbReg, hww.2.2.1⟩
          have hnotAck : b ∉ (cfg.clientState (.writer i)).writeAcked := fun h => hnotSent (hww.2.2.2.1 h)
          have hpr := pending_append_other_inv (isKind := fun o => o = .read) (op := .write (ts, v))
            hi.hpendReadMem hi.hpendReadCov hi.hpendReadUniq (by simp)
            (nextSeq := cfg.nextSeq (.writer i)) (b := b)
          have hpw := pending_insert_sent_inv (isKind := fun o => isWriteOp o = true)
            (op := .write (ts, v)) hi.hpendWriteMem hi.hpendWriteCov hi.hpendWriteUniq
            rfl hnotOld hnotSent hnotAck (nextSeq := cfg.nextSeq (.writer i))
          refine ⟨by dsimp only; rw [Function.update_self]; simpa [hph] using hi.hphaseAct,
            by dsimp only; rw [Function.update_self]; exact hi.hreadSub,
            by dsimp only; rw [Function.update_self]; exact hi.hreadDisj,
            by dsimp only; rw [Function.update_self]; exact hi.hreadQuorum,
            by dsimp only; rw [Function.update_self]; exact hi.hreadCleared,
            fun i' hi' => by
              have heq : i' = i := by cases hi'; rfl
              subst heq; dsimp only; rw [Function.update_self]
              exact ⟨hww.1, hww.2.1, hsentSub', hsub', hdisj', hww.2.2.2.2.2.1, fun hne => False.elim (hne ts v hph)⟩,
            fun hne => False.elim (hne i rfl),
            fun q hq => by dsimp only; rw [Function.update_self]; exact hpr.1 q hq,
            fun b0 hb0 => by dsimp only at hb0; rw [Function.update_self] at hb0; exact hpr.2.1 b0 hb0, hpr.2.2,
            fun q hq => by dsimp only; rw [Function.update_self]; exact hpw.1 q hq,
            fun b0 hb0 => by dsimp only at hb0; rw [Function.update_self] at hb0; exact hpw.2.1 b0 hb0, hpw.2.2⟩
      · exact alg2ClientInv_frame (hinv.hclient c) (by simp [Function.update_of_ne hc]) rfl
          (fun q => ⟨fun ⟨hq, hqc⟩ => ⟨(List.mem_append.1 hq).elim id (fun h => by
            simp only [List.mem_singleton] at h; rw [h] at hqc; exact False.elim (hc hqc.symm)), hqc⟩,
            fun ⟨hq, hqc⟩ => ⟨List.mem_append_left _ hq, hqc⟩⟩)
  | linOp opId =>
    simp only [stepCfg] at hstep; cases hfM : cfg.pending.find? (fun p => decide (p.id = opId)) with
    | none => simp [hfM] at hstep
    | some p =>
      simp only [hfM] at hstep; split_ifs at hstep with hcM; cases hstep
      have hkind' : ∀ q ∈ setPendingLin opId (baseAtomicStep (cfg.mem p.reg) p.op).2 cfg.pending,
          ∀ out, q.linOutcome = some out →
            (∃ u, q.op = .read ∧ out = .readVal u) ∨ (isWriteOp q.op = true ∧ out = .writeAck) := by
        intro q hq out hout
        rcases (mem_setPendingLin_iff hinv.hpwf.1 q).1 hq with ⟨hq0, _⟩ | ⟨r, hr, hrid, rfl⟩
        · exact hinv.hkind q hq0 out hout
        · have hpId : p.id = opId := by simpa using List.find?_some hfM
          have hrp : r = p :=
            eq_of_mem_nodup_id hinv.hpwf.1 hr (List.mem_of_find?_eq_some hfM) (hrid.trans hpId.symm)
          rw [hrp] at *; simp only [Option.some.injEq] at hout; subst hout
          cases hop : p.op with
          | read => exact Or.inl ⟨cfg.mem p.reg, rfl, rfl⟩
          | write _ => exact Or.inr ⟨rfl, rfl⟩
      have hmem0 : ∀ q ∈ setPendingLin opId (baseAtomicStep (cfg.mem p.reg) p.op).2 cfg.pending,
          ∃ r ∈ cfg.pending, q.id = r.id ∧ q.reg = r.reg ∧ q.op = r.op := fun q hq =>
        (mem_setPendingLin_iff hinv.hpwf.1 q).1 hq |>.elim
          (fun h => ⟨q, h.1, rfl, rfl, rfl⟩) (fun ⟨r, hr, _, h⟩ => ⟨r, hr, h ▸ rfl, h ▸ rfl, h ▸ rfl⟩)
      refine ⟨hpwf', hkind', fun c => ?_⟩
      have hsetInv : ∀ {s : Finset (Alg2Reg k f n)} {isK : RWOp (ℕ × Fin (k + 1)) → Prop},
          (∀ q ∈ cfg.pending, q.id.1 = c → isK q.op → q.reg ∈ s) →
          (∀ b ∈ s, ∃ q ∈ cfg.pending, q.id.1 = c ∧ q.reg = b ∧ isK q.op) →
          (∀ p₁ ∈ cfg.pending, ∀ p₂ ∈ cfg.pending, p₁.id.1 = c → p₂.id.1 = c →
            p₁.reg = p₂.reg → isK p₁.op → isK p₂.op → p₁ = p₂) →
          (∀ q ∈ setPendingLin opId (baseAtomicStep (cfg.mem p.reg) p.op).2 cfg.pending,
            q.id.1 = c → isK q.op → q.reg ∈ s) ∧
          (∀ b ∈ s, ∃ q ∈ setPendingLin opId (baseAtomicStep (cfg.mem p.reg) p.op).2 cfg.pending,
            q.id.1 = c ∧ q.reg = b ∧ isK q.op) ∧
          (∀ p₁ ∈ setPendingLin opId (baseAtomicStep (cfg.mem p.reg) p.op).2 cfg.pending,
            ∀ p₂ ∈ setPendingLin opId (baseAtomicStep (cfg.mem p.reg) p.op).2 cfg.pending,
            p₁.id.1 = c → p₂.id.1 = c → p₁.reg = p₂.reg → isK p₁.op → isK p₂.op → p₁ = p₂) := by
        intro s isK hm hc hu; refine ⟨fun q hq hqc hop => ?_, fun b hb => ?_, fun p₁ h₁ p₂ h₂ h1c h2c hg o1 o2 => ?_⟩
        · rcases hmem0 q hq with ⟨r, hr, hid, hrg, hop0⟩; exact hrg ▸ hm r hr (hid ▸ hqc) (hop0 ▸ hop)
        · obtain ⟨r, hr, hrc, hreg, hop⟩ := hc b hb
          by_cases hid : r.id = opId
          · exact ⟨{ r with linOutcome := some (baseAtomicStep (cfg.mem p.reg) p.op).2 },
              (mem_setPendingLin_iff hinv.hpwf.1 _).2 (Or.inr ⟨r, hr, hid, rfl⟩), hrc, hreg, hop⟩
          · exact ⟨r, (mem_setPendingLin_iff hinv.hpwf.1 r).2 (Or.inl ⟨hr, hid⟩), hrc, hreg, hop⟩
        · obtain ⟨r₁, hr₁, hi1, hg1, ho1'⟩ := hmem0 p₁ h₁
          obtain ⟨r₂, hr₂, hi2, hg2, ho2'⟩ := hmem0 p₂ h₂
          have hrEq := hu r₁ hr₁ r₂ hr₂ (hi1 ▸ h1c) (hi2 ▸ h2c) (hg1.symm.trans (hg.trans hg2)) (ho1' ▸ o1) (ho2' ▸ o2)
          exact eq_of_mem_nodup_id hpwf'.1 h₁ h₂ (hi1.trans ((congrArg PendingOp.id hrEq).trans hi2.symm))
      have hi := hinv.hclient c
      have hpr := hsetInv (isK := fun o => o = .read) hi.hpendReadMem hi.hpendReadCov hi.hpendReadUniq
      have hpw := hsetInv (isK := fun o => isWriteOp o = true) hi.hpendWriteMem hi.hpendWriteCov hi.hpendWriteUniq
      exact ⟨hi.hphaseAct, hi.hreadSub, hi.hreadDisj, hi.hreadQuorum, hi.hreadCleared,
        hi.hwriteWriter, hi.hwriteReader, hpr.1, hpr.2.1, hpr.2.2, hpw.1, hpw.2.1, hpw.2.2⟩

  | respond opId =>
    simp only [stepCfg] at hstep; cases hfM : cfg.pending.find? (fun p => decide (p.id = opId)) with
    | none => simp [hfM] at hstep
    | some p =>
      simp only [hfM] at hstep; cases hout : p.linOutcome with
      | none => simp [hout] at hstep
      | some out =>
        simp only [hout] at hstep; split_ifs at hstep; cases hstep
        have hpMem := List.mem_of_find?_eq_some hfM
        have hpId : p.id = opId := by simpa using List.find?_some hfM
        have hkind' : ∀ q ∈ erasePending opId cfg.pending, ∀ o, q.linOutcome = some o →
            (∃ u, q.op = .read ∧ o = .readVal u) ∨ (isWriteOp q.op = true ∧ o = .writeAck) := fun q hq =>
          hinv.hkind q ((mem_erasePending_iff hinv.hpwf.1 q).1 hq).1
        refine ⟨hpwf', hkind', fun c => ?_⟩
        by_cases hc : c = p.id.1
        · subst hc; have hi := hinv.hclient p.id.1
          have mkHcs : ∀ {out} {st' : Alg2State k f n},
              (alg2Alg hk hf hn).onRespond p.id.1 (cfg.clientState p.id.1) p.reg out = st' →
              Function.update cfg.clientState p.id.1
                ((alg2Alg hk hf hn).onRespond p.id.1 (cfg.clientState p.id.1) p.reg out) p.id.1 = st' :=
            fun h => by rw [Function.update_self]; exact h
          rcases hinv.hkind p hpMem out hout with ⟨⟨ts, v⟩, hpOp, rfl⟩ | ⟨hpWr, rfl⟩
          · have hpRead := hi.hpendReadMem p hpMem rfl hpOp
            by_cases hold : p.reg ∈ (cfg.clientState p.id.1).oldReadInFlight
            · have hnotSent : p.reg ∉ (cfg.clientState p.id.1).scanSent :=
                Finset.disjoint_left.1 hi.hreadDisj hold
              let st' : Alg2State k f n := { cfg.clientState p.id.1 with
                oldReadInFlight := (cfg.clientState p.id.1).oldReadInFlight.erase p.reg }
              have hst : (alg2Alg hk hf hn).onRespond p.id.1 (cfg.clientState p.id.1) p.reg
                  (.readVal (ts, v)) = st' := by
                simp [alg2Alg, alg2OnRespond, hold, st']
              exact alg2ClientInv_respond_read_tail (st' := st') hinv.hpwf hpMem hpId hpOp hi
                (mkHcs hst) rfl rfl hi.hphaseAct hi.hreadSub
                (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hi.hreadDisj)
                hi.hreadQuorum hi.hreadCleared hi.hwriteWriter hi.hwriteReader
                ⟨rfl, rfl, rfl⟩ (fun _ => mem_erase_union_iff hnotSent)
            · have hbDiff := (Finset.mem_union.1 hpRead).resolve_left hold
              have hbSent := (Finset.mem_sdiff.1 hbDiff).1
              have hph : (cfg.clientState p.id.1).phase = .readCollect ∨
                  ∃ w, (cfg.clientState p.id.1).phase = .writeCollect w := by
                by_contra hnot; push Not at hnot
                have hc0 := hi.hreadCleared hnot; rw [hc0.1] at hbSent; simp at hbSent
              let ack' := insert p.reg (cfg.clientState p.id.1).scanAcked
              by_cases hdone : n - f ≤ (readAckedServers hf hn ack').card
              · rcases hph with hphR | ⟨w, hphW⟩
                · let st' : Alg2State k f n := { cfg.clientState p.id.1 with
                    phase := .readyRead (if (cfg.clientState p.id.1).bestTs < ts
                      then v else (cfg.clientState p.id.1).bestVal),
                    oldReadInFlight := (cfg.clientState p.id.1).oldReadInFlight ∪
                      ((cfg.clientState p.id.1).scanSent \ ack'),
                    scanSent := ∅, scanAcked := ∅,
                    bestTs := if (cfg.clientState p.id.1).bestTs < ts
                      then ts else (cfg.clientState p.id.1).bestTs,
                    bestVal := if (cfg.clientState p.id.1).bestTs < ts
                      then v else (cfg.clientState p.id.1).bestVal }
                  have hst : (alg2Alg hk hf hn).onRespond p.id.1 (cfg.clientState p.id.1) p.reg
                      (.readVal (ts, v)) = st' := by
                    simp [alg2Alg, alg2OnRespond, hold, hphR, ack', hdone, st']
                  have hactR := hi.hphaseAct.2.1.1 (Or.inl hphR)
                  exact alg2ClientInv_respond_read_tail (st' := st') hinv.hpwf hpMem hpId hpOp hi
                    (mkHcs hst) rfl rfl
                    ⟨⟨(fun h => by cases h), (fun h => absurd h (by rw [hactR]; simp))⟩,
                      by simp [st', hactR], (fun _ h => by cases h), (fun _ _ h => by cases h), (fun h => by cases h)⟩
                    Finset.Subset.rfl (Finset.disjoint_empty_right _)
                    (fun h => by dsimp only [st'] at h; rcases h with h | ⟨_, h⟩ <;> cases h)
                    (fun _ => ⟨rfl, rfl⟩)
                    (fun i h => by
                      have hww := hi.hwriteWriter i h
                      have hwr := hww.2.2.2.2.2.2 (fun _ _ h0 => by rw [hphR] at h0; cases h0)
                      exact ⟨hww.1, hww.2.1, hww.2.2.1, hww.2.2.2.1, hww.2.2.2.2.1,
                        (fun _ _ h0 => by cases h0), (fun _ => hwr)⟩)
                    hi.hwriteReader ⟨rfl, rfl, rfl⟩
                    (fun b => by
                      dsimp only [st']; simp only [Finset.sdiff_empty, Finset.union_empty]
                      exact mem_union_sdiff_insert_iff hold)
                · let st' : Alg2State k f n := { cfg.clientState p.id.1 with
                    phase := .writing ((if (cfg.clientState p.id.1).bestTs < ts
                      then ts else (cfg.clientState p.id.1).bestTs) + 1) w,
                    oldReadInFlight := (cfg.clientState p.id.1).oldReadInFlight ∪
                      ((cfg.clientState p.id.1).scanSent \ ack'),
                    scanSent := ∅, scanAcked := ∅,
                    bestTs := if (cfg.clientState p.id.1).bestTs < ts
                      then ts else (cfg.clientState p.id.1).bestTs,
                    bestVal := if (cfg.clientState p.id.1).bestTs < ts
                      then v else (cfg.clientState p.id.1).bestVal,
                    writeSent := ∅, writeAcked := ∅ }
                  have hst : (alg2Alg hk hf hn).onRespond p.id.1 (cfg.clientState p.id.1) p.reg
                      (.readVal (ts, v)) = st' := by
                    simp [alg2Alg, alg2OnRespond, hold, hphW, ack', hdone, st']
                  obtain ⟨i0, hiEq, hact0⟩ := hi.hphaseAct.2.2.1 w hphW
                  have hwr0 := (hi.hwriteWriter i0 hiEq).2.2.2.2.2.2 (fun _ _ h => by rw [hphW] at h; cases h)
                  exact alg2ClientInv_respond_read_tail (st' := st') hinv.hpwf hpMem hpId hpOp hi
                    (mkHcs hst) rfl rfl
                    ⟨⟨(fun h => nomatch h), (fun h => absurd h (by rw [hact0]; simp))⟩,
                      ⟨(fun h => by rcases h with h | ⟨_, h⟩ <;> cases h), (fun h => by rw [hact0] at h; cases h)⟩,
                      (fun _ h => nomatch h), (fun _ _ h => by cases h; exact ⟨i0, hiEq, hact0⟩), (fun h => nomatch h)⟩
                    Finset.Subset.rfl (Finset.disjoint_empty_right _)
                    (fun h => by dsimp only [st'] at h; rcases h with h | ⟨_, h⟩ <;> cases h)
                    (fun _ => ⟨rfl, rfl⟩)
                    (fun i' hi' => by
                      have hii : i' = i0 := by cases (hiEq.symm.trans hi'); rfl
                      subst hii; have hww := hi.hwriteWriter i' hi'
                      have hge := alg2BucketSize_sub_f_ge hk hf hn (alg2BucketOf hf hn i')
                      exact ⟨hww.1, hww.2.1, Finset.empty_subset _, Finset.empty_subset _,
                        Disjoint.symm (Finset.disjoint_empty_left _),
                        (fun _ _ _ => by dsimp only [st']; simp only [Finset.card_empty]; omega),
                        (fun h => False.elim (h _ _ rfl))⟩)
                    (fun h => False.elim (h i0 hiEq)) ⟨rfl, hwr0.1.symm, hwr0.2.symm⟩
                    (fun b => by
                      dsimp only [st']; simp only [Finset.sdiff_empty, Finset.union_empty]
                      exact mem_union_sdiff_insert_iff hold)
              · let st' : Alg2State k f n := { cfg.clientState p.id.1 with
                  scanAcked := ack',
                  bestTs := if (cfg.clientState p.id.1).bestTs < ts
                    then ts else (cfg.clientState p.id.1).bestTs,
                  bestVal := if (cfg.clientState p.id.1).bestTs < ts
                    then v else (cfg.clientState p.id.1).bestVal }
                have hst : (alg2Alg hk hf hn).onRespond p.id.1 (cfg.clientState p.id.1) p.reg
                    (.readVal (ts, v)) = st' := by
                  dsimp only [ack'] at hdone
                  rcases hph with hphR | ⟨w, hphW⟩
                  · simp [alg2Alg, alg2OnRespond, hold, hphR, ack', st']; omega
                  · simp [alg2Alg, alg2OnRespond, hold, hphW, ack', st']; omega
                exact alg2ClientInv_respond_read_tail (st' := st') hinv.hpwf hpMem hpId hpOp hi
                  (mkHcs hst) rfl rfl hi.hphaseAct (Finset.insert_subset_iff.2 ⟨hbSent, hi.hreadSub⟩)
                  hi.hreadDisj (fun _ => by dsimp only [st']; omega)
                  (fun hne => False.elim (by
                    dsimp only [st'] at hne; rcases hph with h | ⟨w, h⟩; exact hne.1 h; exact hne.2 w h))
                  hi.hwriteWriter hi.hwriteReader ⟨rfl, rfl, rfl⟩
                  (fun _ => mem_union_sdiff_insert_iff hold)
          · have hpWrite := hi.hpendWriteMem p hpMem rfl hpWr
            by_cases hold : p.reg ∈ (cfg.clientState p.id.1).oldWriteInFlight
            · have hnotSent : p.reg ∉ (cfg.clientState p.id.1).writeSent := by
                cases hc' : p.id.1 with
                | writer i => simpa [hc'] using Finset.disjoint_left.1 (hi.hwriteWriter i hc').2.2.2.2.1 hold
                | reader _ => have hwr := hi.hwriteReader (by simp [hc']); rw [hwr.1] at hold; simp at hold
              let st' : Alg2State k f n := { cfg.clientState p.id.1 with
                oldWriteInFlight := (cfg.clientState p.id.1).oldWriteInFlight.erase p.reg }
              have hst : (alg2Alg hk hf hn).onRespond p.id.1 (cfg.clientState p.id.1) p.reg .writeAck = st' := by
                simp [alg2Alg, alg2OnRespond, hold, st']
              exact alg2ClientInv_respond_write_tail (st' := st') hinv.hpwf hpMem hpId hpWr hi
                (mkHcs hst) rfl rfl hi.hphaseAct hi.hreadSub hi.hreadDisj hi.hreadQuorum hi.hreadCleared
                (fun i hiEq => by
                  have hww := hi.hwriteWriter i hiEq
                  exact ⟨Finset.Subset.trans (Finset.erase_subset _ _) hww.1,
                    le_trans Finset.card_erase_le hww.2.1, hww.2.2.1, hww.2.2.2.1,
                    Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hww.2.2.2.2.1,
                    hww.2.2.2.2.2.1, hww.2.2.2.2.2.2⟩)
                (fun hne => by
                  have hwr := hi.hwriteReader hne; dsimp only [st']
                  rw [hwr.1, hwr.2.1, hwr.2.2]; exact ⟨Finset.erase_empty _, rfl, rfl⟩)
                ⟨rfl, rfl, rfl⟩ (fun _ => mem_erase_union_iff hnotSent)
            · have hbDiff := (Finset.mem_union.1 hpWrite).resolve_left hold
              have hbSent := (Finset.mem_sdiff.1 hbDiff).1
              have hwEx : ∃ i, p.id.1 = .writer i := by
                by_contra hnot; push Not at hnot
                have hwr := hi.hwriteReader hnot; rw [hwr.2.1] at hbSent; simp at hbSent
              obtain ⟨i0, hiEq⟩ := hwEx
              have hww := hi.hwriteWriter i0 hiEq
              have hphW : ∃ ts w, (cfg.clientState p.id.1).phase = .writing ts w := by
                by_contra hnot; push Not at hnot
                have hc0 := hww.2.2.2.2.2.2 hnot; rw [hc0.1] at hbSent; simp at hbSent
              obtain ⟨ts, w, hphW⟩ := hphW
              let j := alg2BucketOf hf hn i0; let ack' := insert p.reg (cfg.clientState p.id.1).writeAcked
              have hphW' : (cfg.clientState (.writer i0)).phase = .writing ts w := hiEq ▸ hphW
              by_cases hdone : alg2BucketSize k f n j.val - f ≤ ack'.card
              · have hdone' : alg2BucketSize k f n (alg2BucketOf hf hn i0).val - f ≤
                    (insert p.reg (cfg.clientState (.writer i0)).writeAcked).card := by
                  dsimp only [j, ack'] at hdone; rw [← hiEq]; exact hdone
                let st' : Alg2State k f n := { cfg.clientState p.id.1 with
                  phase := .readyWrite,
                  oldWriteInFlight := (cfg.clientState p.id.1).oldWriteInFlight ∪
                    ((cfg.clientState p.id.1).writeSent \ ack'),
                  writeSent := ∅, writeAcked := ∅ }
                have hst : (alg2Alg hk hf hn).onRespond p.id.1 (cfg.clientState p.id.1) p.reg .writeAck = st' := by
                  rw [show (alg2Alg hk hf hn).onRespond = alg2OnRespond hf hn from rfl]; dsimp only [alg2OnRespond]
                  rw [ite_eq_right_iff.2 (fun h => absurd h hold), hiEq, hphW']; dsimp only
                  rw [ite_eq_left_iff.2 (fun h => absurd hdone' h)]; dsimp only [ack', st']; rw [hiEq]
                have hobs := alg2_obs3_card_le hk hf hn j hww.1 hww.2.2.1 hww.2.2.2.1 hww.2.2.2.2.1 hbSent hdone
                have holdSub' : (cfg.clientState p.id.1).oldWriteInFlight ∪
                    ((cfg.clientState p.id.1).writeSent \ ack') ⊆ alg2BucketRegs j := fun x hx =>
                  (Finset.mem_union.1 hx).elim (fun h => hww.1 h) (fun h => hww.2.2.1 (Finset.mem_sdiff.1 h).1)
                obtain ⟨i1, hi1, hact1⟩ := hi.hphaseAct.2.2.2.1 ts w hphW
                have hi10 : i1 = i0 := by cases (hiEq.symm.trans hi1); rfl
                subst hi10
                have hcl : (cfg.clientState p.id.1).phase ≠ .readCollect ∧
                    ∀ v, (cfg.clientState p.id.1).phase ≠ .writeCollect v :=
                  ⟨(by rw [hphW]; intro h; cases h), (fun _ h => by rw [hphW] at h; cases h)⟩
                exact alg2ClientInv_respond_write_tail (st' := st') hinv.hpwf hpMem hpId hpWr hi
                  (mkHcs hst) rfl rfl
                  ⟨⟨(fun h => nomatch h), (fun h => absurd h (by rw [hact1]; simp))⟩,
                    ⟨(fun h => by rcases h with h | ⟨_, h⟩ <;> cases h), (fun h => by rw [hact1] at h; cases h)⟩,
                    (fun _ h => nomatch h), (fun _ _ h => nomatch h), fun _ => ⟨i1, w, hiEq, hact1⟩⟩
                  hi.hreadSub hi.hreadDisj
                  (fun h => by dsimp only [st'] at h; rcases h with h | ⟨_, h⟩ <;> cases h)
                  (fun _ => hi.hreadCleared hcl)
                  (fun i' hi' => by
                    have hii : i' = i1 := by cases (hiEq.symm.trans hi'); rfl
                    subst hii
                    exact ⟨holdSub', hobs, Finset.empty_subset _, Finset.empty_subset _,
                      Disjoint.symm (Finset.disjoint_empty_left _), (fun _ _ h => by cases h),
                      (fun _ => ⟨rfl, rfl⟩)⟩)
                  (fun hne => False.elim (hne i1 hiEq)) ⟨rfl, rfl, rfl⟩
                  (fun b => by
                    dsimp only [st']; simp only [Finset.sdiff_empty, Finset.union_empty]
                    exact mem_union_sdiff_insert_iff hold)
              · have hdone' : ¬ alg2BucketSize k f n (alg2BucketOf hf hn i0).val - f ≤
                    (insert p.reg (cfg.clientState (.writer i0)).writeAcked).card := by
                  dsimp only [j, ack'] at hdone; rw [← hiEq]; exact hdone
                let st' : Alg2State k f n := { cfg.clientState p.id.1 with writeAcked := ack' }
                have hold' : p.reg ∉ (cfg.clientState (.writer i0)).oldWriteInFlight := hiEq ▸ hold
                have hst : (alg2Alg hk hf hn).onRespond p.id.1 (cfg.clientState p.id.1) p.reg .writeAck = st' := by
                  simp [alg2Alg, alg2OnRespond, hold', hiEq, hphW', hdone', ack', st']
                exact alg2ClientInv_respond_write_tail (st' := st') hinv.hpwf hpMem hpId hpWr hi
                  (mkHcs hst) rfl rfl hi.hphaseAct hi.hreadSub hi.hreadDisj hi.hreadQuorum hi.hreadCleared
                  (fun i' hi' => by
                    have hii : i' = i0 := by cases (hiEq.symm.trans hi'); rfl
                    subst hii; exact ⟨hww.1, hww.2.1, hww.2.2.1,
                      Finset.insert_subset_iff.2 ⟨hbSent, hww.2.2.2.1⟩, hww.2.2.2.2.1,
                      (fun _ _ _ => by dsimp only [st', ack', j] at hdone ⊢; omega),
                      (fun hne => False.elim (hne ts w hphW))⟩)
                  (fun hne => False.elim (hne i0 hiEq)) ⟨rfl, rfl, rfl⟩
                  (fun _ => mem_union_sdiff_insert_iff hold)
        · exact alg2ClientInv_frame (hinv.hclient c) (by simp [Function.update_of_ne hc]) rfl
            (fun q => ⟨fun ⟨hq, hqc⟩ => ⟨((mem_erasePending_iff hinv.hpwf.1 q).1 hq).1, hqc⟩,
              fun ⟨hq, hqc⟩ => ⟨(mem_erasePending_iff hinv.hpwf.1 q).2
                ⟨hq, fun hid => hc (by rw [← hqc, hid, hpId])⟩, hqc⟩⟩)
  | returnWrite i =>
    simp only [stepCfg] at hstep; split_ifs at hstep
    cases hop : cfg.activeOp (.writer i) with
    | none => simp [hop] at hstep
    | some ao =>
      cases ao <;> cases hna : (alg2Alg hk hf hn).nextAction (.writer i) (cfg.clientState (.writer i)) <;>
        simp [hop, hna] at hstep
      rename_i st'; subst hstep; have hi := hinv.hclient (.writer i)
      obtain ⟨hph, hst⟩ := phase_eq_readyWrite_of_nextAction hna
      have hsc := hi.hreadCleared ⟨(by rw [hph]; intro h; cases h), (fun _ h => by rw [hph] at h; cases h)⟩
      have hwr := (hi.hwriteWriter i rfl).2.2.2.2.2.2 (fun _ _ h => by rw [hph] at h; cases h)
      exact alg2ClientInv_noPending_step hinv hpwf' (st' := st') (act' := none)
        (Function.update_self _ _ _) (Function.update_self _ _ _) rfl
        (fun _ hc => ⟨Function.update_of_ne hc _ _, Function.update_of_ne hc _ _⟩)
        (by simp [hst, Alg2PhaseAct]) (by rw [hst]; exact hi.hreadSub) (by rw [hst]; exact hi.hreadDisj)
        (fun h => by simp [hst] at h) (fun _ => by rw [hst]; exact hsc)
        (fun i' hi' => by
          have heq : i' = i := by cases hi'; rfl
          subst heq; have hww := hi.hwriteWriter i' rfl; rw [hst]
          exact ⟨hww.1, hww.2.1, Finset.empty_subset _, Finset.empty_subset _,
            Disjoint.symm (Finset.disjoint_empty_left _), (fun _ _ h => (by cases h)), (fun _ => ⟨rfl, rfl⟩)⟩)
        (fun hne => False.elim (hne i rfl)) (by rw [hst]) (by rw [hst]; simp [hwr.1, hwr.2])
  | returnRead c0 =>
    simp only [stepCfg] at hstep; split_ifs at hstep
    cases hop : cfg.activeOp c0 with
    | none => simp [hop] at hstep
    | some ao =>
      cases ao <;> cases hna : (alg2Alg hk hf hn).nextAction c0 (cfg.clientState c0) <;> simp [hop, hna] at hstep
      rename_i v st'; subst hstep; have hi := hinv.hclient c0
      obtain ⟨hph, hst⟩ := phase_eq_readyRead_of_nextAction hna
      have hsc := hi.hreadCleared ⟨(by rw [hph]; intro h; cases h), (fun _ h => by rw [hph] at h; cases h)⟩
      exact alg2ClientInv_noPending_step hinv hpwf' (st' := st') (act' := none)
        (Function.update_self _ _ _) (Function.update_self _ _ _) rfl
        (fun _ hc => ⟨Function.update_of_ne hc _ _, Function.update_of_ne hc _ _⟩)
        (by simp [hst, Alg2PhaseAct]) (by simp [hst]) (by simp [hst])
        (fun h => by simp [hst] at h) (fun _ => by simp [hst])
        (fun i hiEq => by
          have hww := hi.hwriteWriter i hiEq
          have hwr' := hww.2.2.2.2.2.2 (fun _ _ h => by rw [hph] at h; cases h)
          rw [hst]; exact ⟨hww.1, hww.2.1, hww.2.2.1, hww.2.2.2.1, hww.2.2.2.2.1,
            (fun _ _ h => (by cases h)), (fun _ => hwr')⟩)
        (fun hne => by rw [hst]; exact hi.hwriteReader hne) (by rw [hst]; simp [hsc.1, hsc.2]) (by rw [hst])

/-- Every valid run of `alg2Alg` satisfies `Alg2StructInv`. -/
theorem validRun_alg2StructInv {k f n : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    {tr : List (StepAct k (Fin n) (Fin (k + 1)))} {cfg : Cfg (alg2Alg hk hf hn)}
    (hrun : ValidRun (alg2Alg hk hf hn) tr cfg) : Alg2StructInv hk hf hn cfg := by
  have hgen : ∀ c0 c1 t, Alg2StructInv hk hf hn c0 → execTrace (alg2Alg hk hf hn) c0 t = some c1 →
      Alg2StructInv hk hf hn c1 := by
    intro c0 c1 t; induction t generalizing c0 with
    | nil => intro h0 hex; simp only [execTrace, Option.some.injEq] at hex; subst hex; exact h0
    | cons a rest ih =>
      intro h0 hex; simp only [execTrace] at hex; cases hs : stepCfg (alg2Alg hk hf hn) c0 a with
      | none => simp [hs] at hex
      | some cm => simp only [hs] at hex; exact ih cm (stepCfg_preserves_alg2StructInv hk hf hn h0 hs) hex
  exact hgen _ _ _ ⟨(initCfg_pendingWellFormed _).1, (fun _ h => nomatch h), fun _ =>
    ⟨(by simp [initCfg, alg2Alg, alg2InitState, Alg2PhaseAct]), Finset.Subset.rfl, Finset.disjoint_empty_left _,
     (fun h => by simp [initCfg, alg2Alg, alg2InitState] at h), (fun _ => ⟨rfl, rfl⟩),
     (fun _ _ => ⟨Finset.empty_subset _, Nat.zero_le _, Finset.empty_subset _, Finset.Subset.rfl,
       Finset.disjoint_empty_left _, (fun _ _ h => by simp [initCfg, alg2Alg, alg2InitState] at h),
       (fun _ => ⟨rfl, rfl⟩)⟩),
     (fun _ => ⟨rfl, rfl, rfl⟩), (fun _ h => nomatch h), (fun _ h => by simp [initCfg, alg2Alg, alg2InitState] at h),
     (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => by simp [initCfg, alg2Alg, alg2InitState] at h),
     (fun _ h => nomatch h)⟩⟩ hrun

/-- **`Observation 3` (`Algorithm 2` In-Flight Write Bound):** Across every valid run of `alg2Alg`,
every writer `i` has all `oldWriteInFlight` registers confined to its bucket `alg2BucketOf i` and
`(cfg.clientState (.writer i)).oldWriteInFlight.card ≤ f`. -/
theorem alg2_observation3 {k f n : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    {tr : List (StepAct k (Fin n) (Fin (k + 1)))} {cfg : Cfg (alg2Alg hk hf hn)}
    (hrun : ValidRun (alg2Alg hk hf hn) tr cfg) (i : Fin k) :
    (cfg.clientState (.writer i)).oldWriteInFlight ⊆ alg2BucketRegs (alg2BucketOf hf hn i) ∧
    (cfg.clientState (.writer i)).oldWriteInFlight.card ≤ f :=
  let h := (validRun_alg2StructInv hk hf hn hrun).hclient (.writer i)
  ⟨(h.hwriteWriter i rfl).1, (h.hwriteWriter i rfl).2.1⟩

/-- Phase rank for `alg2_waitFree` scalar termination measure. -/
private def alg2PhaseRank {k : ℕ} : Alg2Phase k → ℕ
  | .idle | .readyRead _ | .readyWrite => 0
  | .writing _ _ => 1
  | .readCollect | .writeCollect _ => 2

/-- Scalar wait-freedom termination measure for `alg2Alg` given non-crashed servers `H`. -/
private def alg2Measure {k f n : ℕ} (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    (H : Finset (Fin n)) (st : Alg2State k f n) : ℕ :=
  let M := Fintype.card (Alg2Reg k f n)
  alg2PhaseRank st.phase * (6 * M + 6) +
    (st.oldReadInFlight.filter (fun b => alg2Delta hf hn b ∈ H)).card +
    (M - st.scanSent.card) + (M - st.scanAcked.card) +
    (st.oldWriteInFlight.filter (fun b => alg2Delta hf hn b ∈ H)).card +
    (M - st.writeSent.card) + (M - st.writeAcked.card)

/-- Bound showing the six cardinality terms of `alg2Measure` always sum to `< 6 * M + 6`. -/
private theorem alg2Measure_tail_lt {k f n : ℕ} (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    (H : Finset (Fin n)) (st : Alg2State k f n) :
    (st.oldReadInFlight.filter (fun b => alg2Delta hf hn b ∈ H)).card +
      (Fintype.card (Alg2Reg k f n) - st.scanSent.card) + (Fintype.card (Alg2Reg k f n) - st.scanAcked.card) +
      (st.oldWriteInFlight.filter (fun b => alg2Delta hf hn b ∈ H)).card +
      (Fintype.card (Alg2Reg k f n) - st.writeSent.card) + (Fintype.card (Alg2Reg k f n) - st.writeAcked.card) <
    6 * Fintype.card (Alg2Reg k f n) + 6 := by
  have h1 := Finset.card_le_univ (st.oldReadInFlight.filter (fun b => alg2Delta hf hn b ∈ H))
  have h2 := Finset.card_le_univ (st.oldWriteInFlight.filter (fun b => alg2Delta hf hn b ∈ H))
  omega

/-- Strict drop in `alg2PhaseRank` implies strict drop in `alg2Measure`. -/
private theorem alg2Measure_lt_of_rank {k f n : ℕ} (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    (H : Finset (Fin n)) {st1 st2 : Alg2State k f n}
    (hrank : alg2PhaseRank st1.phase < alg2PhaseRank st2.phase) :
    alg2Measure hf hn H st1 < alg2Measure hf hn H st2 := by
  have htail := alg2Measure_tail_lt hf hn H st1
  have hmul := Nat.mul_le_mul_right (6 * Fintype.card (Alg2Reg k f n) + 6) hrank
  rw [Nat.succ_mul] at hmul; dsimp only [alg2Measure] at htail ⊢; omega

private theorem card_erase_filter_lt {α : Type} [DecidableEq α] {s : Finset α}
    {p : α → Prop} [DecidablePred p] {b : α} (hb : b ∈ s) (hp : p b) :
    ((s.erase b).filter p).card < (s.filter p).card := by
  have hfe : (s.erase b).filter p = (s.filter p).erase b := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase, and_assoc]
  have hcd := Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hb, hp⟩); rw [← hfe] at hcd; omega

/-- Helper: execute `linOp` + `respond` on a pending operation `p` on a live server `p.reg ∈ H`. -/
private theorem alg2_wf_complete_op {k f n : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    {cfg : Cfg (alg2Alg hk hf hn)} {H : Finset (Fin n)} {c : Client k}
    {p : PendingOp k (Alg2Reg k f n) (ℕ × Fin (k + 1))}
    (hinv : Alg2StructInv hk hf hn cfg) (hH : Finset.univ \ cfg.crashedServers = H)
    (hunlin : PendingOpsUnlin cfg) (hnc : c ∉ cfg.crashedClients)
    (hpMem : p ∈ cfg.pending) (hpc : p.id.1 = c) (hpH : alg2Delta hf hn p.reg ∈ H) :
    ∃ cfgNext : Cfg (alg2Alg hk hf hn),
      execTrace (alg2Alg hk hf hn) cfg
        (soloBlocksToTrace [(.completeOp p.id.2 : SoloBlock k (Fin n) (Fin (k + 1)) c)]) = some cfgNext ∧
      Alg2StructInv hk hf hn cfgNext ∧ Finset.univ \ cfgNext.crashedServers = H ∧
      PendingOpsUnlin cfgNext ∧ c ∉ cfgNext.crashedClients ∧
      cfgNext.clientState c =
        alg2OnRespond hf hn c (cfg.clientState c) p.reg (baseAtomicStep (cfg.mem p.reg) p.op).2 := by
  let A := alg2Alg hk hf hn; have hfp := find?_pending_eq_some_of_mem hinv.hpwf.1 hpMem
  have hnotCr : A.δ p.reg ∉ cfg.crashedServers := (Finset.mem_sdiff.1 (hH ▸ hpH)).2
  let res := baseAtomicStep (cfg.mem p.reg) p.op
  let cfgLin : Cfg A := { cfg with
    mem := Function.update cfg.mem p.reg res.1, pending := setPendingLin p.id res.2 cfg.pending }
  have hstep1 : stepCfg A cfg (.linOp p.id) = some cfgLin := by simp [stepCfg, hfp, hunlin p hpMem, hnotCr, res, cfgLin]
  have hpwfL := stepCfg_preserves_pendingWellFormed hinv.hpwf hstep1
  have hpLin : { p with linOutcome := some res.2 } ∈ cfgLin.pending :=
    (mem_setPendingLin_iff hinv.hpwf.1 _).2 (Or.inr ⟨p, hpMem, rfl, rfl⟩)
  have hfLin := find?_pending_eq_some_of_mem hpwfL.1 hpLin; dsimp only at hfLin
  let cfgNext : Cfg A := { cfgLin with
    clientState := Function.update cfgLin.clientState p.id.1
      (A.onRespond p.id.1 (cfgLin.clientState p.id.1) p.reg res.2),
    pending := erasePending p.id cfgLin.pending }
  have hstep2 : stepCfg A cfgLin (.respond p.id) = some cfgNext := by
    simp [stepCfg, hfLin, cfgLin, cfgNext, hnotCr, hpc, hnc]
  have hunlin1 : PendingOpsUnlin cfgNext := fun q hq => by
    rcases (mem_erasePending_iff hpwfL.1 q).1 hq with ⟨hqL, hqne⟩
    rcases (mem_setPendingLin_iff hinv.hpwf.1 q).1 hqL with ⟨hq0, _⟩ | ⟨_, _, hrid, rfl⟩
    · exact hunlin q hq0
    · exact False.elim (hqne hrid)
  have hinv2 :=
    stepCfg_preserves_alg2StructInv hk hf hn (stepCfg_preserves_alg2StructInv hk hf hn hinv hstep1) hstep2
  refine ⟨cfgNext, ?_, hinv2, hH, hunlin1, hnc,
    by dsimp only [cfgNext, cfgLin]; rw [hpc, Function.update_self]; rfl⟩
  simp [A, soloBlocksToTrace, SoloBlock.toActs, execTrace,
    show (c, p.id.2) = p.id from Prod.ext hpc.symm rfl, hstep1, hstep2]

private theorem alg2_wf_trigger_step {k f n : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    {cfg : Cfg (alg2Alg hk hf hn)} {c : Client k} {b : Alg2Reg k f n}
    {op : RWOp (ℕ × Fin (k + 1))} {st' : Alg2State k f n}
    (hinv : Alg2StructInv hk hf hn cfg) (hunlin : PendingOpsUnlin cfg) (hnc : c ∉ cfg.crashedClients)
    (hna : (alg2Alg hk hf hn).nextAction c (cfg.clientState c) = .trigger b op st') :
    let cfgNext : Cfg (alg2Alg hk hf hn) := { cfg with
      clientState := Function.update cfg.clientState c st',
      nextSeq := Function.update cfg.nextSeq c (cfg.nextSeq c + 1),
      pending := cfg.pending ++ [⟨(c, cfg.nextSeq c), b, op, none⟩] }
    execTrace (alg2Alg hk hf hn) cfg
        (soloBlocksToTrace [(.trigger : SoloBlock k (Fin n) (Fin (k + 1)) c)]) = some cfgNext ∧
      Alg2StructInv hk hf hn cfgNext ∧ PendingOpsUnlin cfgNext ∧ cfgNext.clientState c = st' := by
  intro cfgNext
  have hstep : stepCfg (alg2Alg hk hf hn) cfg (.trigger c) = some cfgNext := by
    simp [stepCfg, hnc, hna, cfgNext]
  exact ⟨by simp [soloBlocksToTrace, SoloBlock.toActs, execTrace, hstep],
    stepCfg_preserves_alg2StructInv hk hf hn hinv hstep,
    fun q hq => (List.mem_append.1 hq).elim (hunlin q)
      (fun h => by simp only [List.mem_singleton] at h; subst h; rfl),
    by simp [cfgNext, Function.update_self]⟩

/-- **Wait-Freedom of `alg2Alg` (`[ChocklerS17-E7, P2-1]`):** Every uncrashed active client `c`
of `alg2Alg` completes its operation in a finite solo suffix whenever `≤ f` servers crash. -/
theorem alg2_waitFree {k f n : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n) :
    IsWaitFree (alg2Alg hk hf hn) f := by
  intro tr0 cfg0 c hrun0 hcr0 hunlin0 hnc0 hact0
  let A := alg2Alg hk hf hn
  let H : Finset (Fin n) := Finset.univ \ cfg0.crashedServers
  have hHcard : n - f ≤ H.card := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) cfg0.crashedServers
    rw [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at h1; dsimp only [H]; omega
  have hgen : ∀ (N : ℕ) (cfg : Cfg A),
      Alg2StructInv hk hf hn cfg → Finset.univ \ cfg.crashedServers = H →
      PendingOpsUnlin cfg → c ∉ cfg.crashedClients → cfg.activeOp c ≠ none →
      alg2Measure hf hn H (cfg.clientState c) ≤ N →
      ∃ (bs : List (SoloBlock k (Fin n) (Fin (k + 1)) c)) (cfg' : Cfg A),
        execTrace A cfg (soloBlocksToTrace bs) = some cfg' ∧ cfg'.activeOp c = none := by
    intro N; induction N using Nat.strong_induction_on with
    | h N ih =>
      intro cfg hinv hH hunlin hnc hact hmeas
      have hi := hinv.hclient c; let st := cfg.clientState c
      have hdop : ∀ {cfg' : Cfg A} {bs1 : List (SoloBlock k (Fin n) (Fin (k + 1)) c)},
          execTrace A cfg (soloBlocksToTrace bs1) = some cfg' →
          Alg2StructInv hk hf hn cfg' → Finset.univ \ cfg'.crashedServers = H →
          PendingOpsUnlin cfg' → c ∉ cfg'.crashedClients →
          alg2Measure hf hn H (cfg'.clientState c) < alg2Measure hf hn H st →
          ∃ (bs : List (SoloBlock k (Fin n) (Fin (k + 1)) c)) (cfg'' : Cfg A),
            execTrace A cfg (soloBlocksToTrace bs) = some cfg'' ∧ cfg''.activeOp c = none := by
        intro cfg' bs1 hex1 hinv1 hH1 hunlin1 hnc1 hlt
        by_cases hact1 : cfg'.activeOp c = none
        · exact ⟨bs1, cfg', hex1, hact1⟩
        · obtain ⟨bs2, cfg'', hex2, hd2⟩ :=
            ih (alg2Measure hf hn H (cfg'.clientState c)) (lt_of_lt_of_le hlt hmeas)
              cfg' hinv1 hH1 hunlin1 hnc1 hact1 (le_refl _)
          exact ⟨bs1 ++ bs2, cfg'', by
            dsimp only [soloBlocksToTrace] at hex1 hex2 ⊢
            rw [List.map_append, List.flatten_append, execTrace_append, hex1]; exact hex2, hd2⟩
      have hcollect : (st.phase = .readCollect ∨ ∃ w, st.phase = .writeCollect w) →
          ∃ (bs : List (SoloBlock k (Fin n) (Fin (k + 1)) c)) (cfg'' : Cfg A),
            execTrace A cfg (soloBlocksToTrace bs) = some cfg'' ∧ cfg''.activeOp c = none := by
        intro hcol
        by_cases hold : ∃ b ∈ st.oldReadInFlight, alg2Delta hf hn b ∈ H
        · obtain ⟨b, hbOld, hbH⟩ := hold
          obtain ⟨p, hpMem, hpc, hreg, hop⟩ := hi.hpendReadCov b (Finset.mem_union_left _ hbOld)
          obtain ⟨cfgNext, hex, hinv2, hH2, hunlin2, hnc2, hst⟩ :=
            alg2_wf_complete_op hk hf hn hinv hH hunlin hnc hpMem hpc (hreg ▸ hbH)
          have hstEq : cfgNext.clientState c = { st with oldReadInFlight := st.oldReadInFlight.erase b } := by
            rw [hst, show (baseAtomicStep (cfg.mem p.reg) p.op).2 = .readVal (cfg.mem p.reg) from hop ▸ rfl, hreg]
            dsimp only [alg2OnRespond]; rw [ite_eq_left_iff.2 (fun h => absurd hbOld h)]
          have hcd := card_erase_filter_lt (p := fun x => alg2Delta hf hn x ∈ H) hbOld hbH
          exact hdop hex hinv2 hH2 hunlin2 hnc2 (by rw [hstEq]; dsimp only [alg2Measure, st] at hcd ⊢; omega)
        · by_cases hsent : ∃ b ∈ st.scanSent \ st.scanAcked, alg2Delta hf hn b ∈ H
          · obtain ⟨b, hbDiff, hbH⟩ := hsent
            obtain ⟨p, hpMem, hpc, hreg, hop⟩ := hi.hpendReadCov b (Finset.mem_union_right _ hbDiff)
            obtain ⟨cfgNext, hex, hinv2, hH2, hunlin2, hnc2, hst⟩ :=
              alg2_wf_complete_op hk hf hn hinv hH hunlin hnc hpMem hpc (hreg ▸ hbH)
            have hnotOld : b ∉ st.oldReadInFlight := Finset.disjoint_right.1 hi.hreadDisj (Finset.mem_sdiff.1 hbDiff).1
            rw [show (baseAtomicStep (cfg.mem p.reg) p.op).2 = .readVal (cfg.mem p.reg) from hop ▸ rfl, hreg] at hst
            have hlt : alg2Measure hf hn H (cfgNext.clientState c) < alg2Measure hf hn H st := by
              rw [hst]; dsimp only [alg2OnRespond]; rw [ite_eq_right_iff.2 (fun h => absurd h hnotOld)]
              rcases hcol with hph | ⟨w, hph⟩ <;>
                (rw [show st.phase = _ from hph]; dsimp only
                 by_cases hdone : n - f ≤ (readAckedServers hf hn (insert b st.scanAcked)).card
                 · rw [ite_eq_left_iff.2 (fun h => absurd (decide_eq_true hdone) h)]
                   exact alg2Measure_lt_of_rank hf hn H (by rw [hph]; simp only [alg2PhaseRank]; decide)
                 · rw [ite_eq_right_iff.2 (fun h => absurd (of_decide_eq_true h) hdone)]
                   have hleU : (insert b st.scanAcked).card ≤ Fintype.card (Alg2Reg k f n) := Finset.card_le_univ _
                   have hins := Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hbDiff).2
                   rw [hins] at hleU; dsimp only [alg2Measure, st] at hins hleU ⊢; rw [hins, hph]; omega)
            exact hdop hex hinv2 hH2 hunlin2 hnc2 hlt
          · have hfind : ∃ b, (alg2AllRegs k f n).find?
                (fun x => decide (x ∉ st.oldReadInFlight ∧ x ∉ st.scanSent)) = some b := by
              cases hfn : (alg2AllRegs k f n).find?
                  (fun x => decide (x ∉ st.oldReadInFlight ∧ x ∉ st.scanSent)) with
              | some b => exact ⟨b, rfl⟩
              | none =>
                exfalso; have hsub : H ⊆ readAckedServers hf hn st.scanAcked := fun s hs =>
                  Finset.mem_filter.2 ⟨Finset.mem_univ s, fun b hbDel => by
                    have hall := List.find?_eq_none.1 hfn b (mem_alg2AllRegs b)
                    simp only [decide_eq_true_eq, not_and, not_not] at hall
                    by_contra hna; by_cases ho : b ∈ st.oldReadInFlight
                    · exact hold ⟨b, ho, hbDel ▸ hs⟩
                    · exact hsent ⟨b, Finset.mem_sdiff.2 ⟨hall ho, hna⟩, hbDel ▸ hs⟩⟩
                exact Nat.not_lt_of_le (le_trans hHcard (Finset.card_le_card hsub)) (hi.hreadQuorum hcol)
            obtain ⟨b, hfb⟩ := hfind; have hs := List.find?_some hfb; simp only [decide_eq_true_eq] at hs
            have hna : A.nextAction c (cfg.clientState c) =
                .trigger b .read { st with scanSent := insert b st.scanSent } := by
              rcases hcol with hph | ⟨w, hph⟩ <;>
                (dsimp only [A, alg2Alg, alg2NextAction]; rw [hph]; dsimp only; rw [hfb])
            obtain ⟨hex, hinv1, hunlin1, hstEq⟩ := alg2_wf_trigger_step hk hf hn hinv hunlin hnc hna
            have hleU : (insert b st.scanSent).card ≤ Fintype.card (Alg2Reg k f n) := Finset.card_le_univ _
            have hins := Finset.card_insert_of_notMem hs.2; rw [hins] at hleU
            exact hdop hex hinv1 hH hunlin1 hnc (by rw [hstEq]; dsimp only [alg2Measure]; rw [hins]; omega)
      cases hph : st.phase with
      | idle => exact False.elim (hact (hi.hphaseAct.1.1 hph))
      | readyRead v =>
        have hactR : cfg.activeOp c = some .read := hi.hphaseAct.2.1.1 (Or.inr ⟨v, hph⟩)
        let st' := { st with phase := .idle, scanSent := ∅, scanAcked := ∅ }
        have hna : A.nextAction c (cfg.clientState c) = .returnRead v st' := by
          simp [A, alg2Alg, alg2NextAction, hph, st, st']
        exact ⟨[.returnRead],
          { cfg with clientState := Function.update cfg.clientState c st',
                     activeOp := Function.update cfg.activeOp c none },
          by simp [soloBlocksToTrace, SoloBlock.toActs, execTrace, stepCfg, hnc, hactR, hna],
          by simp [Function.update_self]⟩
      | readyWrite =>
        obtain ⟨i, v, rfl, hactW⟩ := hi.hphaseAct.2.2.2.2 hph
        let st' := { st with phase := .idle, writeSent := ∅, writeAcked := ∅ }
        have hna : A.nextAction (.writer i) (cfg.clientState (.writer i)) = .returnWrite st' := by
          simp [A, alg2Alg, alg2NextAction, hph, st, st']
        exact ⟨[.returnWrite i rfl],
          { cfg with clientState := Function.update cfg.clientState (.writer i) st',
                     activeOp := Function.update cfg.activeOp (.writer i) none },
          by simp [soloBlocksToTrace, SoloBlock.toActs, execTrace, stepCfg, hnc, hactW, hna],
          by simp [Function.update_self]⟩
      | readCollect => exact hcollect (Or.inl hph)
      | writeCollect w => exact hcollect (Or.inr ⟨w, hph⟩)
      | writing ts w =>
        obtain ⟨i, rfl, _⟩ := hi.hphaseAct.2.2.2.1 ts w hph
        have hww := hi.hwriteWriter i rfl; let j := alg2BucketOf hf hn i
        by_cases hold : ∃ b ∈ st.oldWriteInFlight, alg2Delta hf hn b ∈ H
        · obtain ⟨b, hbOld, hbH⟩ := hold
          obtain ⟨p, hpMem, hpc, hreg, hop⟩ := hi.hpendWriteCov b (Finset.mem_union_left _ hbOld)
          obtain ⟨cfgNext, hex, hinv2, hH2, hunlin2, hnc2, hst⟩ :=
            alg2_wf_complete_op hk hf hn hinv hH hunlin hnc hpMem hpc (hreg ▸ hbH)
          have hresEq : (baseAtomicStep (cfg.mem p.reg) p.op).2 = .writeAck := by
            cases hop' : p.op with | read => rw [hop'] at hop; cases hop | write _ => rfl
          have hstEq : cfgNext.clientState (.writer i) =
              { st with oldWriteInFlight := st.oldWriteInFlight.erase b } := by
            rw [hst, hresEq, hreg]; dsimp only [alg2OnRespond]; rw [ite_eq_left_iff.2 (fun h => absurd hbOld h)]
          have hcd := card_erase_filter_lt (p := fun x => alg2Delta hf hn x ∈ H) hbOld hbH
          exact hdop hex hinv2 hH2 hunlin2 hnc2 (by rw [hstEq]; dsimp only [alg2Measure, st] at hcd ⊢; omega)
        · by_cases hsent : ∃ b ∈ st.writeSent \ st.writeAcked, alg2Delta hf hn b ∈ H
          · obtain ⟨b, hbDiff, hbH⟩ := hsent
            obtain ⟨p, hpMem, hpc, hreg, hop⟩ := hi.hpendWriteCov b (Finset.mem_union_right _ hbDiff)
            obtain ⟨cfgNext, hex, hinv2, hH2, hunlin2, hnc2, hst⟩ :=
              alg2_wf_complete_op hk hf hn hinv hH hunlin hnc hpMem hpc (hreg ▸ hbH)
            have hnotOld : b ∉ st.oldWriteInFlight :=
              Finset.disjoint_right.1 hww.2.2.2.2.1 (Finset.mem_sdiff.1 hbDiff).1
            have hresEq : (baseAtomicStep (cfg.mem p.reg) p.op).2 = .writeAck := by
              cases hop' : p.op with | read => rw [hop'] at hop; cases hop | write _ => rfl
            rw [hresEq, hreg] at hst
            have hlt : alg2Measure hf hn H (cfgNext.clientState (.writer i)) < alg2Measure hf hn H st := by
              rw [hst]; dsimp only [alg2OnRespond]; rw [ite_eq_right_iff.2 (fun h => absurd h hnotOld), hph]; dsimp only
              by_cases hdone : alg2BucketSize k f n (alg2BucketOf hf hn i).val - f ≤ (insert b st.writeAcked).card
              · rw [ite_eq_left_iff.2 (fun h => absurd hdone h)]
                exact alg2Measure_lt_of_rank hf hn H (by rw [hph]; simp only [alg2PhaseRank]; decide)
              · rw [ite_eq_right_iff.2 (fun h => absurd h hdone)]
                have hleU : (insert b st.writeAcked).card ≤ Fintype.card (Alg2Reg k f n) := Finset.card_le_univ _
                have hins := Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hbDiff).2
                rw [hins] at hleU; dsimp only [alg2Measure, st] at hins hleU ⊢; rw [hins, hph]; omega
            exact hdop hex hinv2 hH2 hunlin2 hnc2 hlt
          · have hfind : ∃ b, (alg2BucketRegList k f n j).find?
                (fun x => decide (x ∉ st.oldWriteInFlight ∧ x ∉ st.writeSent)) = some b := by
              cases hfn : (alg2BucketRegList k f n j).find?
                  (fun x => decide (x ∉ st.oldWriteInFlight ∧ x ∉ st.writeSent)) with
              | some b => exact ⟨b, rfl⟩
              | none =>
                exfalso
                let BH := (alg2BucketRegs (k := k) (f := f) (n := n) j).filter (fun x => alg2Delta hf hn x ∈ H)
                have hsubAck : BH ⊆ st.writeAcked := fun x hx => by
                  rcases Finset.mem_filter.1 hx with ⟨hxj, hxH⟩
                  have hall := List.find?_eq_none.1 hfn x (mem_alg2BucketRegList_iff.2 (mem_alg2BucketRegs.1 hxj))
                  simp only [decide_eq_true_eq, not_and, not_not] at hall
                  by_contra hna; by_cases ho : x ∈ st.oldWriteInFlight
                  · exact hold ⟨x, ho, hxH⟩
                  · exact hsent ⟨x, Finset.mem_sdiff.2 ⟨hall ho, hna⟩, hxH⟩
                let BC := (alg2BucketRegs (k := k) (f := f) (n := n) j).filter (fun x => alg2Delta hf hn x ∉ H)
                have hsplit : BH.card + BC.card = alg2BucketSize k f n j.val := by
                  have := Finset.card_filter_add_card_filter_not
                    (s := alg2BucketRegs (k := k) (f := f) (n := n) j) (p := fun x => alg2Delta hf hn x ∈ H)
                  rwa [card_alg2BucketRegs] at this
                have hBCle : BC.card ≤ cfg.crashedServers.card := by
                  have himg : BC.image (alg2Delta hf hn) ⊆ cfg.crashedServers := fun s hs => by
                    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hs
                    have hxnH := (Finset.mem_filter.1 hx).2; rw [← hH] at hxnH; simpa using hxnH
                  have hci := card_image_alg2Delta_of_subset hf hn
                    (Finset.filter_subset (fun x => alg2Delta hf hn x ∉ H)
                      (alg2BucketRegs (k := k) (f := f) (n := n) j))
                  rw [← hci]; exact Finset.card_le_card himg
                have hcrLe : cfg.crashedServers.card ≤ f := by
                  have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) cfg.crashedServers
                  rw [Finset.card_univ, Fintype.card_fin, Finset.univ_inter, hH] at h1; omega
                exact Nat.not_lt_of_le (Nat.le_trans (by omega : alg2BucketSize k f n j.val - f ≤ BH.card)
                  (Finset.card_le_card hsubAck)) (hww.2.2.2.2.2.1 ts w hph)
            obtain ⟨b, hfb⟩ := hfind; have hs := List.find?_some hfb; simp only [decide_eq_true_eq] at hs
            have hna : A.nextAction (.writer i) (cfg.clientState (.writer i)) =
                .trigger b (.write (ts, w)) { st with writeSent := insert b st.writeSent } := by
              dsimp only [A, alg2Alg, alg2NextAction]; rw [hph]; dsimp only; rw [hfb]
            obtain ⟨hex, hinv1, hunlin1, hstEq⟩ := alg2_wf_trigger_step hk hf hn hinv hunlin hnc hna
            have hleU : (insert b st.writeSent).card ≤ Fintype.card (Alg2Reg k f n) := Finset.card_le_univ _
            have hins := Finset.card_insert_of_notMem hs.2; rw [hins] at hleU
            exact hdop hex hinv1 hH hunlin1 hnc (by rw [hstEq]; dsimp only [alg2Measure]; rw [hins]; omega)
  exact hgen (alg2Measure hf hn H (cfg0.clientState c)) cfg0
    (validRun_alg2StructInv hk hf hn hrun0) rfl hunlin0 hnc0 hact0 (le_refl _)


/-! ## Section 4: Register Locking, `Lemmas 6–8`, `Corollaries 3–4`, `Theorem 3`, and `Table 1` -/

/-- A base register `b` is **locked at timestamp `ts`** in configuration `cfg` when its stored
timestamp is at least `ts` and every currently pending write targeting `b` carries timestamp `≥ ts`. -/
def LockedAt {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f} {hn : 2 * f + 1 ≤ n}
    (cfg : Cfg (alg2Alg hk hf hn)) (b : Alg2Reg k f n) (ts : ℕ) : Prop :=
  ts ≤ (cfg.mem b).1 ∧ ∀ p ∈ cfg.pending, p.reg = b → ∀ u, p.op = .write u → ts ≤ u.1

/-- Monotonicity of `LockedAt` downward in timestamp. -/
private theorem lockedAt_mono {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f} {hn : 2 * f + 1 ≤ n}
    {cfg : Cfg (alg2Alg hk hf hn)} {b : Alg2Reg k f n} {ts₁ ts₂ : ℕ}
    (hle : ts₁ ≤ ts₂) (hl : LockedAt cfg b ts₂) : LockedAt cfg b ts₁ :=
  ⟨le_trans hle hl.1, fun p hp hr u hu => le_trans hle (hl.2 p hp hr u hu)⟩

/-- Helper preserving `LockedAt` under `erasePending` / pending shrinking with unchanged memory. -/
private theorem lockedAt_of_mem_pending_sub {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f} {hn : 2 * f + 1 ≤ n}
    {cfg cfg' : Cfg (alg2Alg hk hf hn)} {b : Alg2Reg k f n} {ts : ℕ}
    (hmem : cfg'.mem b = cfg.mem b)
    (hpend : ∀ q ∈ cfg'.pending, q.reg = b → ∀ u, q.op = .write u → q ∈ cfg.pending)
    (hl : LockedAt cfg b ts) : LockedAt cfg' b ts :=
  ⟨by rw [hmem]; exact hl.1, fun q hq hr u hu => hl.2 q (hpend q hq hr u hu) hr u hu⟩

/-- Set of registers in writer `i`'s bucket that still have `oldWriteInFlight` ops from other
writers `i' ≠ i` sharing the same bucket (`Lemma 7` dirty set). -/
def alg2DirtyRegs {k f n : ℕ} {hk : 1 ≤ k} (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    (cfg : Cfg (alg2Alg hk hf hn)) (i : Fin k) : Finset (Alg2Reg k f n) :=
  let j := alg2BucketOf hf hn i
  (Finset.univ.filter (fun i' : Fin k => i' ≠ i ∧ alg2BucketOf hf hn i' = j)).biUnion
    (fun i' => (cfg.clientState (.writer i')).oldWriteInFlight)

/-- Every register in `alg2DirtyRegs cfg i` lies in writer `i`'s bucket `alg2BucketRegs j`. -/
theorem alg2DirtyRegs_subset_bucket {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f} {hn : 2 * f + 1 ≤ n}
    {cfg : Cfg (alg2Alg hk hf hn)} (hinv : Alg2StructInv hk hf hn cfg) (i : Fin k) :
    alg2DirtyRegs hf hn cfg i ⊆ alg2BucketRegs (alg2BucketOf hf hn i) := by
  intro b hb
  simp only [alg2DirtyRegs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  rcases hb with ⟨i', ⟨_, hj⟩, hbOld⟩
  rw [← hj]
  exact ((hinv.hclient (.writer i')).hwriteWriter i' rfl).1 hbOld

/-- **`Lemma 7` (Dirty-Register Cardinality Bound):** `(alg2DirtyRegs cfg i).card ≤ (b_j - 1) * f`
across every valid run of `alg2Alg`. -/
theorem alg2_lemma7_dirty_card_le {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f} {hn : 2 * f + 1 ≤ n}
    {cfg : Cfg (alg2Alg hk hf hn)} (hinv : Alg2StructInv hk hf hn cfg) (i : Fin k) :
    (alg2DirtyRegs hf hn cfg i).card ≤ (alg2BucketWriters k f n (alg2BucketOf hf hn i).val - 1) * f := by
  let j := alg2BucketOf hf hn i
  let S := Finset.univ.filter (fun i' : Fin k => i' ≠ i ∧ alg2BucketOf hf hn i' = j)
  have himg : insert i S = Finset.univ.filter (fun i' : Fin k => alg2BucketOf hf hn i' = j) := by
    ext i'; simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.elim (· ▸ rfl) (·.2), fun h => by by_cases he : i' = i; exact Or.inl he; exact Or.inr ⟨he, h⟩⟩
  have hcardS : S.card + 1 = alg2BucketWriters k f n j.val := by
    rw [← Finset.card_insert_of_notMem (a := i) (s := S) (by simp [S]), himg, alg2BucketWriters_eq_fiber_card]
  have hbu := Finset.card_biUnion_le (s := S) (t := fun i' => (cfg.clientState (.writer i')).oldWriteInFlight)
  have hsum := Finset.sum_le_sum (s := S) (fun i' _ => ((hinv.hclient (.writer i')).hwriteWriter i' rfl).2.1)
  rw [Finset.sum_const, smul_eq_mul, show S.card = alg2BucketWriters k f n j.val - 1 by omega] at hsum
  exact le_trans hbu hsum

/-- Arithmetic core of `Lemma 8` / `Corollaries 3–4`: if `ack' ⊆ R_j` achieves `|R_j| - f ≤ |ack'|`
and `bad` has cardinality `≤ (b_j - 1) * f`, then `f + 1 ≤ (ack' \ bad).card`. -/
private theorem alg2_clean_quorum_card_ge {k f n : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    (j : Fin (alg2M k f n)) {ack' bad : Finset (Alg2Reg k f n)}
    (hdone : alg2BucketSize k f n j.val - f ≤ ack'.card)
    (hbad : bad.card ≤ (alg2BucketWriters k f n j.val - 1) * f) :
    f + 1 ≤ (ack' \ bad).card := by
  have hbpos := alg2BucketWriters_pos hk hf hn j
  have hmul : (alg2BucketWriters k f n j.val - 1 + 1) * f = alg2BucketWriters k f n j.val * f := by
    rw [Nat.sub_add_cancel hbpos]
  rw [Nat.add_mul, one_mul] at hmul
  have hsd := Finset.card_sdiff_add_card_inter ack' bad
  have hin : (ack' ∩ bad).card ≤ bad.card := Finset.card_le_card Finset.inter_subset_right
  unfold alg2BucketSize at hdone; omega

/-- Any incomplete write in a write-sequential log sits at the final index `ws.length - 1`. -/
private theorem isWriteSequentialLog_last_incomplete {k : ℕ} {Val : Type}
    {ws : List (HLWriteOp k Val)} (hws : IsWriteSequentialLog ws)
    {idx : Fin ws.length} (hnone : (ws[idx]).iv.endCfg = none) : idx.val + 1 = ws.length := by
  by_contra hne; rcases hws idx.val (idx.val + 1) (Nat.lt_succ_self _) (by omega) with ⟨_, he, _⟩
  simp only [Fin.getElem_fin] at hnone; rw [hnone] at he; cases he

/-- A write-sequential log has at most one incomplete write. -/
private theorem isWriteSequentialLog_unique_incomplete {k : ℕ} {Val : Type}
    {ws : List (HLWriteOp k Val)} (hws : IsWriteSequentialLog ws)
    {idx₁ idx₂ : Fin ws.length} (h1 : (ws[idx₁]).iv.endCfg = none) (h2 : (ws[idx₂]).iv.endCfg = none) :
    idx₁ = idx₂ :=
  Fin.ext (by have := isWriteSequentialLog_last_incomplete hws h1
              have := isWriteSequentialLog_last_incomplete hws h2; omega)

/-- Prefix inheritance of `WriteSequential` across any single valid `stepCfg` transition. -/
private theorem writeSequential_snoc_inv {k : ℕ} {S B Val RegVal LState : Type}
    [DecidableEq S] [DecidableEq B] {A : FaultProneAlg k S B Val RegVal LState}
    {tr : List (StepAct k S Val)} {cfg cfg' : Cfg A} {a : StepAct k S Val}
    (hrun : ValidRun A tr cfg) (hstep : stepCfg A cfg a = some cfg')
    (hws' : WriteSequential A (tr ++ [a])) :
    WriteSequential A tr ∧
    (∀ i v, a = .invokeWrite i v → ∀ w ∈ (extractHLLog A tr).writes, w.iv.endCfg.isSome) := by
  unfold WriteSequential at hws' ⊢
  rw [extractHLLog_snoc A hrun hstep] at hws'
  cases a with
  | trigger _ | linOp _ | respond _ | crashServer _ | crashClient _ | invokeRead _ =>
    exact ⟨hws', fun _ _ h => by cases h⟩
  | returnRead c =>
    refine ⟨?_, fun _ _ h => by cases h⟩
    cases hna : A.nextAction c (cfg.clientState c) <;> simp only [stepHLLog, hna] at hws' <;> exact hws'
  | invokeWrite i v =>
    simp only [stepHLLog] at hws'
    refine ⟨fun i₁ i₂ hij hj => ?_, fun _ _ _ w hw => ?_⟩
    · have h1 := hws' i₁ i₂ hij (by simp; omega)
      simpa [List.getElem_append_left (Nat.lt_trans hij hj), List.getElem_append_left hj] using h1
    · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hw
      rcases hws' m (extractHLLog A tr).writes.length hm (by simp) with ⟨e, he, _⟩
      rw [List.getElem_append_left hm] at he; exact Option.isSome_iff_exists.2 ⟨e, he⟩
  | returnWrite i =>
    refine ⟨?_, fun _ _ h => by cases h⟩
    have hwf := validRun_hlLogWellFormed hrun
    simp only [stepCfg] at hstep; split_ifs at hstep
    cases hop : cfg.activeOp (.writer i) with
    | none => simp [hop] at hstep
    | some ao => cases ao with
      | read => simp [hop] at hstep
      | write v =>
        cases hna : A.nextAction (.writer i) (cfg.clientState (.writer i)) <;> simp [hop, hna] at hstep
        simp only [stepHLLog] at hws'
        obtain ⟨idx, hidxW, _, hidxN, hidxU⟩ := (hwf.hwriteActive i).1 v hop
        have hbd := hwf.hwriteBounds (extractHLLog A tr).writes[idx] (List.getElem_mem idx.isLt)
        obtain ⟨hlen, hget⟩ := finishLastWrite_eq_set (t := (extractHLLog A tr).stepIdx + 1)
          hidxW hidxN (by omega) hidxU
        have hlast : idx.val + 1 = (extractHLLog A tr).writes.length := by
          by_contra hne; have hlt : idx.val + 1 < (extractHLLog A tr).writes.length := by omega
          have hprec := hws' idx.val (idx.val + 1) (Nat.lt_succ_self _) (by rw [hlen]; exact hlt)
          have g1 := hget idx; have g2 := hget ⟨idx.val + 1, hlt⟩
          have hne2 : (⟨idx.val + 1, hlt⟩ : Fin (extractHLLog A tr).writes.length) ≠ idx := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          simp only [Fin.getElem_fin, ↓reduceIte, hne2] at g1 g2; rw [g1, g2] at hprec
          rcases hprec with ⟨e, he, _⟩; cases he
          have hbd2 := (hwf.hwriteBounds _ (List.getElem_mem hlt)).2.1; omega
        intro i₁ i₂ hij hj
        have hne1 : (⟨i₁, Nat.lt_trans hij hj⟩ : Fin (extractHLLog A tr).writes.length) ≠ idx := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have hprec := hws' i₁ i₂ hij (by rw [hlen]; exact hj)
        have g1 := hget ⟨i₁, Nat.lt_trans hij hj⟩; simp only [Fin.getElem_fin, hne1, ↓reduceIte] at g1
        rw [g1] at hprec; have g2 := hget ⟨i₂, hj⟩
        by_cases heq2 : (⟨i₂, hj⟩ : Fin (extractHLLog A tr).writes.length) = idx
        · simp only [Fin.getElem_fin, heq2, ↓reduceIte] at g2; rw [g2] at hprec
          rcases hprec with ⟨e, he, hltS⟩; exact ⟨e, he, by simpa [(congrArg Fin.val heq2).symm] using hltS⟩
        · simp only [Fin.getElem_fin, heq2, ↓reduceIte] at g2; rw [g2] at hprec; exact hprec

/-- **`Lemma 6` (Sole Active Writer Outside Dirty Set):** In any valid write-sequential run
where write `idx` (`writer i`) is incomplete, no client other than `.writer i` can hold a
pending write operation on any register `b ∈ alg2BucketRegs (alg2BucketOf i) \ alg2DirtyRegs cfg i`. -/
theorem alg2_lemma6_no_other_pending_writes {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f}
    {hn : 2 * f + 1 ≤ n} {tr : List (StepAct k (Fin n) (Fin (k + 1)))}
    {cfg : Cfg (alg2Alg hk hf hn)} (hrun : ValidRun (alg2Alg hk hf hn) tr cfg)
    (hws : WriteSequential (alg2Alg hk hf hn) tr)
    {idx : Fin (extractHLLog (alg2Alg hk hf hn) tr).writes.length}
    (hnone : ((extractHLLog (alg2Alg hk hf hn) tr).writes[idx]).iv.endCfg = none)
    {b : Alg2Reg k f n}
    (hb : b ∈ alg2BucketRegs (alg2BucketOf hf hn ((extractHLLog (alg2Alg hk hf hn) tr).writes[idx]).writer))
    (hnd : b ∉ alg2DirtyRegs hf hn cfg ((extractHLLog (alg2Alg hk hf hn) tr).writes[idx]).writer) :
    ∀ p ∈ cfg.pending, p.reg = b → isWriteOp p.op = true →
      p.id.1 = .writer ((extractHLLog (alg2Alg hk hf hn) tr).writes[idx]).writer := by
  let A := alg2Alg hk hf hn; let i := ((extractHLLog A tr).writes[idx]).writer
  have hinv := validRun_alg2StructInv hk hf hn hrun; have hwf := validRun_hlLogWellFormed hrun
  intro p hp hreg hwr; cases hpc : p.id.1 with
  | reader r =>
    have hmem := (hinv.hclient (.reader r)).hpendWriteMem p hp hpc hwr
    have hr := (hinv.hclient (.reader r)).hwriteReader (by simp); rw [hr.1, hr.2.1, hr.2.2] at hmem; simp at hmem
  | writer i' =>
    by_contra hne; have hne' : i' ≠ i := fun h => hne (by rw [h])
    have hnoAct : ∀ v', cfg.activeOp (.writer i') ≠ some (.write v') := fun v' hact => by
      obtain ⟨idx', hidx'W, _, hidx'N, _⟩ := (hwf.hwriteActive i').1 v' hact
      cases isWriteSequentialLog_unique_incomplete hws hidx'N hnone; exact hne' hidx'W.symm
    have hph : ∀ ts v', (cfg.clientState (.writer i')).phase ≠ .writing ts v' := fun ts v' hp0 => by
      obtain ⟨i1, hi1, hact1⟩ := (hinv.hclient (.writer i')).hphaseAct.2.2.2.1 ts v' hp0
      have heq : i1 = i' := by cases hi1; rfl
      subst heq; exact hnoAct v' hact1
    have hww := (hinv.hclient (.writer i')).hwriteWriter i' rfl; have hcl := hww.2.2.2.2.2.2 hph
    have hmem := (hinv.hclient (.writer i')).hpendWriteMem p hp hpc hwr
    rw [hcl.1, hcl.2, Finset.sdiff_empty, Finset.union_empty] at hmem
    have hsub := hww.1 (hreg ▸ hmem); rw [mem_alg2BucketRegs] at hb hsub
    exact hnd (Finset.mem_biUnion.2 ⟨i', Finset.mem_filter.2 ⟨Finset.mem_univ _, hne', hsub.symm.trans hb⟩,
      hreg ▸ hmem⟩)

/-- Pure append helper extending `f : Fin m → α` to `Fin (m + 1) → α`. -/
private def snocFn {α : Type} {m : ℕ} (f : Fin m → α) (x : α) : Fin (m + 1) → α :=
  fun i => if h : i.val < m then f ⟨i.val, h⟩ else x

/-- Every `(ts, v)` value either is `(0, 0)` (initial register value) or comes from some write
with positive timestamp `0 < wTs idx` and value `v`. -/
private def ValSource {k : ℕ} (ws : List (HLWriteOp k (Fin (k + 1))))
    (wTs : Fin ws.length → ℕ) (ts : ℕ) (v : Fin (k + 1)) : Prop :=
  (ts = 0 ∧ v = 0) ∨ ∃ idx : Fin ws.length, 0 < wTs idx ∧ wTs idx = ts ∧ (ws[idx]).val = v

/-- Scan dominance invariant at start configuration `tStart` for client `c` against locked quorums
`wLock`. -/
private def ScanDomAt {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f} {hn : 2 * f + 1 ≤ n}
    (cfg : Cfg (alg2Alg hk hf hn)) (writes : List (HLWriteOp k (Fin (k + 1))))
    (wTs : Fin writes.length → ℕ) (wLock : Fin writes.length → Finset (Alg2Reg k f n))
    (c : Client k) (tStart : ℕ) : Prop :=
  ∀ idx : Fin writes.length, ∀ e, (writes[idx]).iv.endCfg = some e → e < tStart →
    (∀ b ∈ (cfg.clientState c).scanAcked, b ∈ wLock idx → wTs idx ≤ (cfg.clientState c).bestTs) ∧
    (∀ p ∈ cfg.pending, p.id.1 = c →
      p.reg ∈ (cfg.clientState c).scanSent \ (cfg.clientState c).scanAcked →
      ∀ u v, p.linOutcome = some (.readVal (u, v)) → p.reg ∈ wLock idx → wTs idx ≤ u)

/-- Active-write invariant for an incomplete write `w` with assigned timestamp `tsIdx` and lock
set `lockIdx`. -/
private def ActiveWriteInv {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f} {hn : 2 * f + 1 ≤ n}
    (cfg : Cfg (alg2Alg hk hf hn)) (w : HLWriteOp k (Fin (k + 1))) (tsIdx : ℕ)
    (lockIdx : Finset (Alg2Reg k f n)) : Prop :=
  let i := w.writer
  match (cfg.clientState (.writer i)).phase with
  | .writeCollect v' => v' = w.val ∧ tsIdx = 0
  | .writing ts v' => v' = w.val ∧ tsIdx = ts ∧ 0 < ts ∧
      let j := alg2BucketOf hf hn i
      ∃ bad ⊆ alg2BucketRegs j, bad.card ≤ (alg2BucketWriters k f n j.val - 1) * f ∧
        alg2DirtyRegs hf hn cfg i ⊆ bad ∧
        (∀ p ∈ cfg.pending, p.id.1 = .writer i → isWriteOp p.op = true →
          p.reg ∈ (cfg.clientState (.writer i)).writeSent \ (cfg.clientState (.writer i)).writeAcked →
          ∃ u, p.op = .write u ∧ u.1 = ts ∧ (p.reg ∉ bad → p.linOutcome.isSome → ts ≤ (cfg.mem p.reg).1)) ∧
        (∀ b ∈ (cfg.clientState (.writer i)).writeAcked \ bad, LockedAt cfg b ts)
  | .readyWrite => 0 < tsIdx ∧
      lockIdx ⊆ alg2BucketRegs (alg2BucketOf hf hn i) ∧
      f + 1 ≤ lockIdx.card ∧ ∀ b ∈ lockIdx, LockedAt cfg b tsIdx
  | _ => False

/-- Full inductive safety invariant for `alg2Alg` on write-sequential runs (`Lemmas 6–8`,
`Corollaries 3–4`, and timestamp monotonicity). Holds without needing any server crash bound. -/
private structure Alg2SafetyInv {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f} {hn : 2 * f + 1 ≤ n}
    (cfg : Cfg (alg2Alg hk hf hn)) (log : HLLog k (Fin (k + 1)))
    (wTs : Fin log.writes.length → ℕ) (wLock : Fin log.writes.length → Finset (Alg2Reg k f n)) :
    Prop where
  hwActivePhase : ∀ idx : Fin log.writes.length, (log.writes[idx]).iv.endCfg = none →
    ActiveWriteInv cfg log.writes[idx] (wTs idx) (wLock idx)
  hwCompPos : ∀ idx : Fin log.writes.length, (log.writes[idx]).iv.endCfg.isSome → 0 < wTs idx
  hwMono : ∀ idx₁ idx₂ : Fin log.writes.length, idx₁.val < idx₂.val → 0 < wTs idx₂ →
    0 < wTs idx₁ ∧ wTs idx₁ < wTs idx₂
  hwCompLock : ∀ idx : Fin log.writes.length, (log.writes[idx]).iv.endCfg.isSome →
    wLock idx ⊆ alg2BucketRegs (alg2BucketOf hf hn (log.writes[idx]).writer) ∧
      f + 1 ≤ (wLock idx).card ∧ ∀ b ∈ wLock idx, LockedAt cfg b (wTs idx)
  hreadyVal : ∀ c v, (cfg.clientState c).phase = .readyRead v → v = (cfg.clientState c).bestVal
  hreadScanDom : ∀ c (rIdx : Fin log.reads.length),
    (log.reads[rIdx]).client = c → (log.reads[rIdx]).iv.endCfg = none →
    (cfg.clientState c).phase = .readCollect →
    ScanDomAt cfg log.writes wTs wLock c (log.reads[rIdx]).iv.startCfg
  hwriteScanDom : ∀ (wIdx : Fin log.writes.length) v,
    (log.writes[wIdx]).iv.endCfg = none →
    (cfg.clientState (.writer (log.writes[wIdx]).writer)).phase = .writeCollect v →
    ScanDomAt cfg log.writes wTs wLock (.writer (log.writes[wIdx]).writer)
      (log.writes[wIdx]).iv.startCfg
  hreadyDom : ∀ c v, (cfg.clientState c).phase = .readyRead v →
    ∃ rIdx : Fin log.reads.length, (log.reads[rIdx]).client = c ∧ (log.reads[rIdx]).iv.endCfg = none ∧
      ∀ idx : Fin log.writes.length, ∀ e, (log.writes[idx]).iv.endCfg = some e →
        e < (log.reads[rIdx]).iv.startCfg → wTs idx ≤ (cfg.clientState c).bestTs
  hmemSrc : ∀ b, ValSource log.writes wTs (cfg.mem b).1 (cfg.mem b).2
  hpendWriteSrc : ∀ p ∈ cfg.pending, ∀ u, p.op = .write u → ValSource log.writes wTs u.1 u.2
  hpendReadSrc : ∀ p ∈ cfg.pending, ∀ u, p.linOutcome = some (.readVal u) → ValSource log.writes wTs u.1 u.2
  hbestSrc : ∀ c, ValSource log.writes wTs (cfg.clientState c).bestTs (cfg.clientState c).bestVal
  hreadsSpec : ∀ rd ∈ log.reads, ∀ v e, rd.retVal = some v → rd.iv.endCfg = some e →
    ∃ rTs, (∀ idx : Fin log.writes.length, (log.writes[idx]).iv.precedes rd.iv → wTs idx ≤ rTs) ∧
      ((rTs = 0 ∧ v = 0) ∨ ∃ idx₀ : Fin log.writes.length, 0 < wTs idx₀ ∧ wTs idx₀ = rTs ∧
        (log.writes[idx₀]).val = v ∧ ¬ rd.iv.precedes (log.writes[idx₀]).iv)

/-- Helper: when a scan achieves `n - f` acked servers upon responding on `p`, every completed
write strictly preceding `tStart` is dominated by `bestTs'`. -/
private theorem scan_quorum_dominates {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f} {hn : 2 * f + 1 ≤ n}
    {cfg : Cfg (alg2Alg hk hf hn)} {writes : List (HLWriteOp k (Fin (k + 1)))}
    {wTs : Fin writes.length → ℕ} {wLock : Fin writes.length → Finset (Alg2Reg k f n)}
    {c : Client k} {tStart ts : ℕ} {v : Fin (k + 1)}
    (hscan : ScanDomAt cfg writes wTs wLock c tStart)
    (hlock : ∀ idx : Fin writes.length, (writes[idx]).iv.endCfg.isSome →
      wLock idx ⊆ alg2BucketRegs (alg2BucketOf hf hn (writes[idx]).writer) ∧
        f + 1 ≤ (wLock idx).card ∧ ∀ b ∈ wLock idx, LockedAt cfg b (wTs idx))
    {p : PendingOp k (Alg2Reg k f n) (ℕ × Fin (k + 1))} (hp : p ∈ cfg.pending) (hpc : p.id.1 = c)
    (hpSent : p.reg ∈ (cfg.clientState c).scanSent \ (cfg.clientState c).scanAcked)
    (hpOut : p.linOutcome = some (.readVal (ts, v)))
    (hdone : n - f ≤ (readAckedServers hf hn (insert p.reg (cfg.clientState c).scanAcked)).card) :
    ∀ idx : Fin writes.length, ∀ e, (writes[idx]).iv.endCfg = some e → e < tStart →
      wTs idx ≤ (if (cfg.clientState c).bestTs < ts then ts else (cfg.clientState c).bestTs) := by
  intro idx e he hlt
  obtain ⟨hQsub, hQcard, _⟩ := hlock idx (Option.isSome_iff_exists.2 ⟨e, he⟩)
  have hQimg : f + 1 ≤ ((wLock idx).image (alg2Delta hf hn)).card := by
    rw [card_image_alg2Delta_of_subset hf hn hQsub]; exact hQcard
  obtain ⟨s, hs⟩ := quorum_inter_nf hdone hQimg (by omega : f < n)
  obtain ⟨b, hbQ, rfl⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hs).2
  have hbAck := (Finset.mem_filter.1 (Finset.mem_inter.1 hs).1).2 b rfl
  have hsd := hscan idx e he hlt
  rcases Finset.mem_insert.1 hbAck with rfl | hbOld
  · have hle := hsd.2 p hp hpc hpSent ts v hpOut hbQ; split_ifs <;> omega
  · have hle := hsd.1 b hbOld hbQ; split_ifs <;> omega

/-- Helper: preserving `ValSource` when updating `wTs` at a unique `0`-timestamped active index. -/
private theorem valSource_update_active {k : ℕ} {ws : List (HLWriteOp k (Fin (k + 1)))}
    {wTs : Fin ws.length → ℕ} {idxA : Fin ws.length} {tsNew : ℕ} (hzero : wTs idxA = 0)
    {ts : ℕ} {v : Fin (k + 1)} (hvs : ValSource ws wTs ts v) :
    ValSource ws (Function.update wTs idxA tsNew) ts v := by
  rcases hvs with h0 | ⟨idx, hpos, hts, hv⟩
  · exact Or.inl h0
  · have hne : idx ≠ idxA := fun h => by rw [h, hzero] at hpos; omega
    exact Or.inr ⟨idx, by rw [Function.update_of_ne hne]; exact hpos,
      by rw [Function.update_of_ne hne]; exact hts, hv⟩

/-- Helper: if write `idx` is incomplete, no other writer `i' ≠ writer` can have an active write. -/
private theorem other_writers_no_write {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f} {hn : 2 * f + 1 ≤ n}
    {tr : List (StepAct k (Fin n) (Fin (k + 1)))} {cfg : Cfg (alg2Alg hk hf hn)}
    (hrun : ValidRun (alg2Alg hk hf hn) tr cfg) (hws : WriteSequential (alg2Alg hk hf hn) tr)
    {idx : Fin (extractHLLog (alg2Alg hk hf hn) tr).writes.length}
    (hnone : ((extractHLLog (alg2Alg hk hf hn) tr).writes[idx]).iv.endCfg = none)
    {i' : Fin k} (hne : i' ≠ ((extractHLLog (alg2Alg hk hf hn) tr).writes[idx]).writer) :
    (∀ v', cfg.activeOp (.writer i') ≠ some (.write v')) ∧
    (∀ ts v', (cfg.clientState (.writer i')).phase ≠ .writing ts v') := by
  have hinv := validRun_alg2StructInv hk hf hn hrun; have hwf := validRun_hlLogWellFormed hrun
  have hna : ∀ v', cfg.activeOp (.writer i') ≠ some (.write v') := fun v' ha => by
    obtain ⟨idx', hw', _, hn', _⟩ := (hwf.hwriteActive i').1 v' ha
    cases isWriteSequentialLog_unique_incomplete hws hn' hnone; exact hne hw'.symm
  exact ⟨hna, fun ts v' hp => by
    obtain ⟨i1, hi1, ha1⟩ := (hinv.hclient (.writer i')).hphaseAct.2.2.2.1 ts v' hp
    have : i1 = i' := by cases hi1; rfl
    subst this; exact hna v' ha1⟩

/-- Helper: `alg2DirtyRegs` shrinks whenever `oldWriteInFlight` only shrinks across writers. -/
private theorem dirty_subset_of_oldWrite_sub {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f}
    {hn : 2 * f + 1 ≤ n} {cfg cfg' : Cfg (alg2Alg hk hf hn)} {i : Fin k}
    (hsub : ∀ i', (cfg'.clientState (.writer i')).oldWriteInFlight ⊆
      (cfg.clientState (.writer i')).oldWriteInFlight) :
    alg2DirtyRegs hf hn cfg' i ⊆ alg2DirtyRegs hf hn cfg i := by
  intro b hb
  simp only [alg2DirtyRegs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  rcases hb with ⟨i', hcond, hbOld⟩; exact ⟨i', hcond, hsub i' hbOld⟩

private theorem dirty_subset_update_sub {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f} {hn : 2 * f + 1 ≤ n}
    {cfg : Cfg (alg2Alg hk hf hn)} {c0 : Client k} {st' : Alg2State k f n}
    {pending' : List (PendingOp k (Alg2Reg k f n) (ℕ × Fin (k + 1)))}
    {act' : Client k → Option (ActiveOp (Fin (k + 1)))} {ns' : Client k → ℕ} {i : Fin k}
    (how : st'.oldWriteInFlight ⊆ (cfg.clientState c0).oldWriteInFlight) :
    alg2DirtyRegs hf hn ({ cfg with
      clientState := Function.update cfg.clientState c0 st',
      activeOp := act', nextSeq := ns', pending := pending' } : Cfg (alg2Alg hk hf hn)) i ⊆
      alg2DirtyRegs hf hn cfg i :=
  dirty_subset_of_oldWrite_sub fun i' => by
    dsimp only; by_cases hc' : Client.writer i' = c0
    · rw [hc', Function.update_self]; exact how
    · rw [Function.update_of_ne hc']

private theorem dirty_subset_update_cs {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f} {hn : 2 * f + 1 ≤ n}
    {cfg : Cfg (alg2Alg hk hf hn)} {c0 : Client k} {st' : Alg2State k f n}
    {pending' : List (PendingOp k (Alg2Reg k f n) (ℕ × Fin (k + 1)))} {i : Fin k}
    (how : st'.oldWriteInFlight ⊆ (cfg.clientState c0).oldWriteInFlight) :
    alg2DirtyRegs hf hn ({ cfg with
      clientState := Function.update cfg.clientState c0 st',
      pending := pending' } : Cfg (alg2Alg hk hf hn)) i ⊆
      alg2DirtyRegs hf hn cfg i :=
  dirty_subset_of_oldWrite_sub fun i' => by
    dsimp only; by_cases hc' : Client.writer i' = c0
    · rw [hc', Function.update_self]; exact how
    · rw [Function.update_of_ne hc']

/-- Frame helper preserving `ActiveWriteInv` when phase, write sets, memory, and dirty regs hold. -/
private theorem activeWriteInv_frame {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f} {hn : 2 * f + 1 ≤ n}
    {cfg cfg' : Cfg (alg2Alg hk hf hn)} {w : HLWriteOp k (Fin (k + 1))} {tsIdx : ℕ}
    {lockIdx : Finset (Alg2Reg k f n)}
    (hact : ActiveWriteInv cfg w tsIdx lockIdx)
    (hph : (cfg'.clientState (.writer w.writer)).phase = (cfg.clientState (.writer w.writer)).phase)
    (hws : (cfg'.clientState (.writer w.writer)).writeSent = (cfg.clientState (.writer w.writer)).writeSent)
    (hwa : (cfg'.clientState (.writer w.writer)).writeAcked = (cfg.clientState (.writer w.writer)).writeAcked)
    (hmem : ∀ b, cfg'.mem b = cfg.mem b)
    (hd : alg2DirtyRegs hf hn cfg' w.writer ⊆ alg2DirtyRegs hf hn cfg w.writer)
    (hp : ∀ q ∈ cfg'.pending, q.id.1 = .writer w.writer → q ∈ cfg.pending)
    (hl : ∀ b ts, LockedAt cfg b ts → LockedAt cfg' b ts) :
    ActiveWriteInv cfg' w tsIdx lockIdx := by
  unfold ActiveWriteInv at hact ⊢; dsimp only at hact ⊢
  rw [hph, hws, hwa]
  cases hpc : (cfg.clientState (.writer w.writer)).phase with
  | idle | readCollect | readyRead _ => rw [hpc] at hact; exact False.elim hact
  | writeCollect _ => rw [hpc] at hact; exact hact
  | writing ts' v' =>
    rw [hpc] at hact; obtain ⟨hv, hts, hp0, bad, hbsub, hbc, hdsub, hpw, hla⟩ := hact
    refine ⟨hv, hts, hp0, bad, hbsub, hbc, Finset.Subset.trans hd hdsub, fun q hq hqc hwr hqs => ?_,
      fun b hb => hl b ts' (hla b hb)⟩
    obtain ⟨u, hu, hu1, hm⟩ := hpw q (hp q hq hqc) hqc hwr hqs
    exact ⟨u, hu, hu1, fun hnb hlin => by rw [hmem]; exact hm hnb hlin⟩
  | readyWrite =>
    rw [hpc] at hact; exact ⟨hact.1, hact.2.1, hact.2.2.1, fun b hb => hl b tsIdx (hact.2.2.2 b hb)⟩

/-- Frame helper preserving `ScanDomAt` across write-log, timestamp, lock, or pending updates. -/
private theorem scanDomAt_frame {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f} {hn : 2 * f + 1 ≤ n}
    {cfg cfg' : Cfg (alg2Alg hk hf hn)} {writes writes' : List (HLWriteOp k (Fin (k + 1)))}
    {wTs : Fin writes.length → ℕ} {wTs' : Fin writes'.length → ℕ}
    {wLock : Fin writes.length → Finset (Alg2Reg k f n)}
    {wLock' : Fin writes'.length → Finset (Alg2Reg k f n)} {c : Client k} {tStart : ℕ}
    (hsd : ScanDomAt cfg writes wTs wLock c tStart)
    (hsA : (cfg'.clientState c).scanAcked = (cfg.clientState c).scanAcked)
    (hsS : (cfg'.clientState c).scanSent = (cfg.clientState c).scanSent)
    (hbTs : (cfg'.clientState c).bestTs = (cfg.clientState c).bestTs)
    (hp : ∀ q ∈ cfg'.pending, q.id.1 = c → q ∈ cfg.pending)
    (hw : ∀ idx' : Fin writes'.length, ∀ e, (writes'[idx']).iv.endCfg = some e → e < tStart →
      ∃ idx : Fin writes.length, (writes[idx]).iv.endCfg = some e ∧ wTs' idx' = wTs idx ∧ wLock' idx' = wLock idx) :
    ScanDomAt cfg' writes' wTs' wLock' c tStart := by
  intro idx' e he hlt
  obtain ⟨idx, he', hts, hlk⟩ := hw idx' e he hlt
  have hbase := hsd idx e he' hlt
  rw [hsA, hsS, hbTs, hts, hlk]
  exact ⟨hbase.1, fun q hq hqc hqs => hbase.2 q (hp q hq hqc) hqc hqs⟩

/-- Frame specialization of `activeWriteInv_frame` updating only `clientState c0 ≠ .writer w.writer`. -/
private theorem activeWriteInv_update_ne {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f} {hn : 2 * f + 1 ≤ n}
    {cfg cfg' : Cfg (alg2Alg hk hf hn)} {w : HLWriteOp k (Fin (k + 1))} {tsIdx : ℕ}
    {lockIdx : Finset (Alg2Reg k f n)} {c0 : Client k} {st' : Alg2State k f n}
    (hact : ActiveWriteInv cfg w tsIdx lockIdx) (hne : Client.writer w.writer ≠ c0)
    (hcs : cfg'.clientState = Function.update cfg.clientState c0 st')
    (hmem : ∀ b, cfg'.mem b = cfg.mem b) (how : st'.oldWriteInFlight ⊆ (cfg.clientState c0).oldWriteInFlight)
    (hp : ∀ q ∈ cfg'.pending, q.id.1 = .writer w.writer → q ∈ cfg.pending)
    (hl : ∀ b ts, LockedAt cfg b ts → LockedAt cfg' b ts) :
    ActiveWriteInv cfg' w tsIdx lockIdx :=
  activeWriteInv_frame hact (by rw [hcs, Function.update_of_ne hne])
    (by rw [hcs, Function.update_of_ne hne]) (by rw [hcs, Function.update_of_ne hne]) hmem
    (dirty_subset_of_oldWrite_sub fun i' => by
      rw [hcs]; by_cases hc' : Client.writer i' = c0
      · rw [hc', Function.update_self]; exact how
      · rw [Function.update_of_ne hc'])
    hp hl

/-- Frame specialization of `scanDomAt_frame` updating only `clientState c0 ≠ c`. -/
private theorem scanDomAt_update_ne {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f} {hn : 2 * f + 1 ≤ n}
    {cfg cfg' : Cfg (alg2Alg hk hf hn)} {c c0 : Client k} {st' : Alg2State k f n}
    {writes writes' : List (HLWriteOp k (Fin (k + 1)))} {wTs : Fin writes.length → ℕ}
    {wTs' : Fin writes'.length → ℕ} {wLock : Fin writes.length → Finset (Alg2Reg k f n)}
    {wLock' : Fin writes'.length → Finset (Alg2Reg k f n)} {tStart : ℕ}
    (hscan : ScanDomAt cfg writes wTs wLock c tStart) (hne : c ≠ c0)
    (hcs : cfg'.clientState = Function.update cfg.clientState c0 st')
    (hp : ∀ q ∈ cfg'.pending, q.id.1 = c → q ∈ cfg.pending)
    (hw : ∀ idx' : Fin writes'.length, ∀ e, (writes'[idx']).iv.endCfg = some e → e < tStart →
      ∃ idx : Fin writes.length, (writes[idx]).iv.endCfg = some e ∧ wTs' idx' = wTs idx ∧
        wLock' idx' = wLock idx) :
    ScanDomAt cfg' writes' wTs' wLock' c tStart :=
  scanDomAt_frame hscan (by rw [hcs, Function.update_of_ne hne])
    (by rw [hcs, Function.update_of_ne hne]) (by rw [hcs, Function.update_of_ne hne]) hp hw

/-- Same-log specialization of `scanDomAt_update_ne`. -/
private theorem scanDomAt_update_ne_same {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f} {hn : 2 * f + 1 ≤ n}
    {cfg cfg' : Cfg (alg2Alg hk hf hn)} {c c0 : Client k} {st' : Alg2State k f n}
    {writes : List (HLWriteOp k (Fin (k + 1)))} {wTs : Fin writes.length → ℕ}
    {wLock : Fin writes.length → Finset (Alg2Reg k f n)} {tStart : ℕ}
    (hscan : ScanDomAt cfg writes wTs wLock c tStart) (hne : c ≠ c0)
    (hcs : cfg'.clientState = Function.update cfg.clientState c0 st')
    (hp : ∀ q ∈ cfg'.pending, q.id.1 = c → q ∈ cfg.pending) :
    ScanDomAt cfg' writes wTs wLock c tStart :=
  scanDomAt_update_ne hscan hne hcs hp (fun idx _ he _ => ⟨idx, he, rfl, rfl⟩)

/-- Helper: `Alg2SafetyInv` preservation across `invokeWrite` steps. -/
private theorem step_invokeWrite_alg2SafetyInv {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f}
    {hn : 2 * f + 1 ≤ n} {tr : List (StepAct k (Fin n) (Fin (k + 1)))}
    {cfg cfg' : Cfg (alg2Alg hk hf hn)} {i : Fin k} {v : Fin (k + 1)}
    {wTs : Fin (extractHLLog (alg2Alg hk hf hn) tr).writes.length → ℕ}
    {wLock : Fin (extractHLLog (alg2Alg hk hf hn) tr).writes.length → Finset (Alg2Reg k f n)}
    (_hrun : ValidRun (alg2Alg hk hf hn) tr cfg)
    (hstep : stepCfg (alg2Alg hk hf hn) cfg (.invokeWrite i v) = some cfg')
    (hcompAll : ∀ w ∈ (extractHLLog (alg2Alg hk hf hn) tr).writes, w.iv.endCfg.isSome)
    (hsaf : Alg2SafetyInv cfg (extractHLLog (alg2Alg hk hf hn) tr) wTs wLock) :
    ∃ (wTs' : Fin (stepHLLog (alg2Alg hk hf hn) cfg (extractHLLog (alg2Alg hk hf hn) tr)
        (.invokeWrite i v)).writes.length → ℕ)
      (wLock' : Fin (stepHLLog (alg2Alg hk hf hn) cfg (extractHLLog (alg2Alg hk hf hn) tr)
        (.invokeWrite i v)).writes.length → Finset (Alg2Reg k f n)),
      Alg2SafetyInv cfg' (stepHLLog (alg2Alg hk hf hn) cfg (extractHLLog (alg2Alg hk hf hn) tr)
        (.invokeWrite i v)) wTs' wLock' := by
  simp only [stepCfg] at hstep; split_ifs at hstep
  cases hna : (alg2Alg hk hf hn).nextAction (.writer i) (cfg.clientState (.writer i)) <;>
    simp [hna] at hstep
  cases hstep; dsimp only [stepHLLog]
  let ws := (extractHLLog (alg2Alg hk hf hn) tr).writes
  let wNew : HLWriteOp k (Fin (k + 1)) :=
    ⟨i, v, ⟨(extractHLLog (alg2Alg hk hf hn) tr).stepIdx + 1, none, fun _ h => by cases h⟩⟩
  let wTs' : Fin (ws ++ [wNew]).length → ℕ :=
    fun idx => if h : idx.val < ws.length then wTs ⟨idx.val, h⟩ else 0
  let wLock' : Fin (ws ++ [wNew]).length → Finset (Alg2Reg k f n) :=
    fun idx => if h : idx.val < ws.length then wLock ⟨idx.val, h⟩ else ∅
  have hlenW : (ws ++ [wNew]).length = ws.length + 1 := by simp
  have hgetL : ∀ idx : Fin ws.length,
      (ws ++ [wNew])[idx.val]'(by rw [hlenW]; exact Nat.lt_succ_of_lt idx.isLt) = ws[idx] :=
    fun idx => List.getElem_append_left idx.isLt
  have hgetR : ∀ m (hm : m = ws.length) hlt, (ws ++ [wNew])[m]'hlt = wNew := by rintro _ rfl _; simp
  have hgetTs : ∀ idx : Fin ws.length, wTs' ⟨idx.val, by rw [hlenW]; exact Nat.lt_succ_of_lt idx.isLt⟩ = wTs idx :=
    fun idx => by simp only [wTs']; split_ifs with hlt; rfl; exact False.elim (hlt idx.isLt)
  have hgetLk : ∀ idx : Fin ws.length, wLock' ⟨idx.val, by rw [hlenW]; exact Nat.lt_succ_of_lt idx.isLt⟩ = wLock idx :=
    fun idx => by simp only [wLock']; split_ifs with hlt; rfl; exact False.elim (hlt idx.isLt)
  have hsplit : ∀ {m : Fin (ws ++ [wNew]).length}, m.val < ws.length ∨ m.val = ws.length := fun {m} =>
    Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by have hm : m.val < ws.length + 1 := hlenW ▸ m.isLt; exact hm))
  have hvsLift : ∀ {ts u}, ValSource ws wTs ts u → ValSource (ws ++ [wNew]) wTs' ts u := fun h => by
    rcases h with h0 | ⟨idx, hpos, hts, hv⟩
    · exact Or.inl h0
    · exact Or.inr ⟨⟨idx.val, by rw [hlenW]; exact Nat.lt_succ_of_lt idx.isLt⟩,
        by simpa [hgetTs idx] using hpos, by simpa [hgetTs idx] using hts, by simpa [hgetL idx] using hv⟩
  have hlockLift : ∀ {b ts}, LockedAt cfg b ts → LockedAt ({ cfg with
      clientState := Function.update cfg.clientState (.writer i)
        ((alg2Alg hk hf hn).onInvokeWrite i (cfg.clientState (.writer i)) v),
      activeOp := Function.update cfg.activeOp (.writer i) (some (.write v)) } : Cfg (alg2Alg hk hf hn)) b ts :=
    fun hl => lockedAt_of_mem_pending_sub (cfg := cfg) rfl (fun q hq _ _ _ => by dsimp only at hq; exact hq) hl
  refine ⟨wTs', wLock', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    (fun b => hvsLift (hsaf.hmemSrc b)), (fun p hp u hu => hvsLift (hsaf.hpendWriteSrc p hp u hu)),
    (fun p hp u hu => hvsLift (hsaf.hpendReadSrc p hp u hu)), ?_, ?_⟩
  · intro idx hn0; rcases hsplit (m := idx) with hlt | heq
    · have hc0 := hcompAll _ (List.getElem_mem hlt)
      simp only [Fin.getElem_fin] at hn0; rw [hgetL ⟨idx.val, hlt⟩] at hn0
      simp only [Fin.getElem_fin] at hn0; rw [hn0] at hc0; simp at hc0
    · simp only [Fin.getElem_fin]; rw [hgetR idx.val heq idx.isLt]
      unfold ActiveWriteInv; dsimp only [wNew]; rw [Function.update_self]; exact ⟨rfl, by simp [wTs', heq]⟩
  · intro idx hcomp; rcases hsplit (m := idx) with hlt | heq
    · simp only [Fin.getElem_fin] at hcomp ⊢
      rw [hgetL ⟨idx.val, hlt⟩] at hcomp; rw [hgetTs ⟨idx.val, hlt⟩]; exact hsaf.hwCompPos ⟨idx.val, hlt⟩ hcomp
    · simp only [Fin.getElem_fin] at hcomp; rw [hgetR idx.val heq idx.isLt] at hcomp; simp [wNew] at hcomp
  · intro idx₁ idx₂ hlt12 hpos2
    have hlt2 : idx₂.val < ws.length := (hsplit (m := idx₂)).elim id fun heq => by
      have hz : wTs' idx₂ = 0 := by simp [wTs', heq]
      omega
    have hlt1 : idx₁.val < ws.length := Nat.lt_trans hlt12 hlt2
    simp only [wTs', hlt1, hlt2, ↓reduceDIte] at hpos2 ⊢
    exact hsaf.hwMono ⟨idx₁.val, hlt1⟩ ⟨idx₂.val, hlt2⟩ hlt12 hpos2
  · intro idx hcomp; rcases hsplit (m := idx) with hlt | heq
    · simp only [Fin.getElem_fin] at hcomp ⊢
      rw [hgetL ⟨idx.val, hlt⟩] at hcomp ⊢; rw [hgetTs ⟨idx.val, hlt⟩, hgetLk ⟨idx.val, hlt⟩]
      obtain ⟨h1, h2, h3⟩ := hsaf.hwCompLock ⟨idx.val, hlt⟩ hcomp; exact ⟨h1, h2, fun b hb => hlockLift (h3 b hb)⟩
    · simp only [Fin.getElem_fin] at hcomp; rw [hgetR idx.val heq idx.isLt] at hcomp; simp [wNew] at hcomp
  · intro c v0 hph; dsimp only at hph ⊢; by_cases hc : c = .writer i
    · rw [hc, Function.update_self] at hph; dsimp only [alg2Alg] at hph; cases hph
    · rw [Function.update_of_ne hc] at hph ⊢; exact hsaf.hreadyVal c v0 hph
  · intro c rIdx hrc hrn hph; dsimp only at hph; by_cases hc : c = .writer i
    · rw [hc, Function.update_self] at hph; dsimp only [alg2Alg] at hph; cases hph
    · rw [Function.update_of_ne hc] at hph
      refine scanDomAt_update_ne (hsaf.hreadScanDom c rIdx hrc hrn hph) hc rfl (fun _ h _ => h) (fun idx e he _ => ?_)
      rcases hsplit (m := idx) with hlt | heq
      · simp only [Fin.getElem_fin] at he; rw [hgetL ⟨idx.val, hlt⟩] at he
        exact ⟨⟨idx.val, hlt⟩, he, hgetTs ⟨idx.val, hlt⟩, hgetLk ⟨idx.val, hlt⟩⟩
      · simp only [Fin.getElem_fin] at he; rw [hgetR idx.val heq idx.isLt] at he; simp [wNew] at he
  · intro wIdx v0 hwn hph; rcases hsplit (m := wIdx) with hlt | heq
    · have hc0 := hcompAll _ (List.getElem_mem hlt)
      simp only [Fin.getElem_fin] at hwn; rw [hgetL ⟨wIdx.val, hlt⟩] at hwn
      simp only [Fin.getElem_fin] at hwn; rw [hwn] at hc0; simp at hc0
    · simp only [Fin.getElem_fin]; rw [hgetR wIdx.val heq wIdx.isLt]; dsimp only [wNew]
      intro idx e he hltS; dsimp only [ScanDomAt]; rw [Function.update_self]
      exact ⟨fun b hb => by simp [alg2Alg] at hb, fun _ _ _ hreg => by simp [alg2Alg] at hreg⟩
  · intro c v0 hph; dsimp only at hph ⊢; by_cases hc : c = .writer i
    · rw [hc, Function.update_self] at hph; dsimp only [alg2Alg] at hph; cases hph
    · rw [Function.update_of_ne hc] at hph ⊢
      obtain ⟨rIdx, h1, h2, hdom⟩ := hsaf.hreadyDom c v0 hph; refine ⟨rIdx, h1, h2, fun idx e he hltS => ?_⟩
      rcases hsplit (m := idx) with hlt | heq
      · simp only [Fin.getElem_fin] at he; rw [hgetL ⟨idx.val, hlt⟩] at he
        rw [hgetTs ⟨idx.val, hlt⟩]; exact hdom ⟨idx.val, hlt⟩ e he hltS
      · simp only [Fin.getElem_fin] at he; rw [hgetR idx.val heq idx.isLt] at he; simp [wNew] at he
  · intro c; dsimp only; by_cases hc : c = .writer i
    · rw [hc, Function.update_self]; exact Or.inl ⟨rfl, rfl⟩
    · rw [Function.update_of_ne hc]; exact hvsLift (hsaf.hbestSrc c)
  · intro rd hrd v0 e hv he; obtain ⟨rTs, hpre, hsrc⟩ := hsaf.hreadsSpec rd hrd v0 e hv he
    refine ⟨rTs, fun idx hp => ?_, ?_⟩
    · rcases hsplit (m := idx) with hlt | heq
      · simp only [Fin.getElem_fin] at hp; rw [hgetL ⟨idx.val, hlt⟩] at hp
        rw [hgetTs ⟨idx.val, hlt⟩]; exact hpre ⟨idx.val, hlt⟩ hp
      · simp only [Fin.getElem_fin] at hp; rw [hgetR idx.val heq idx.isLt] at hp
        rcases hp with ⟨e', he', _⟩; simp [wNew] at he'
    · rcases hsrc with ⟨rfl, rfl⟩ | ⟨idx₀, hpos, hts, hv0, hnp⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨⟨idx₀.val, by rw [hlenW]; exact Nat.lt_succ_of_lt idx₀.isLt⟩,
          by simpa [hgetTs idx₀] using hpos, by simpa [hgetTs idx₀] using hts,
          by simpa [hgetL idx₀] using hv0, by simpa [hgetL idx₀] using hnp⟩

/-- Helper: `Alg2SafetyInv` preservation across `invokeRead` steps. -/
private theorem step_invokeRead_alg2SafetyInv {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f}
    {hn : 2 * f + 1 ≤ n} {tr : List (StepAct k (Fin n) (Fin (k + 1)))}
    {cfg cfg' : Cfg (alg2Alg hk hf hn)} {c0 : Client k}
    {wTs : Fin (extractHLLog (alg2Alg hk hf hn) tr).writes.length → ℕ}
    {wLock : Fin (extractHLLog (alg2Alg hk hf hn) tr).writes.length → Finset (Alg2Reg k f n)}
    (hrun : ValidRun (alg2Alg hk hf hn) tr cfg)
    (hstep : stepCfg (alg2Alg hk hf hn) cfg (.invokeRead c0) = some cfg')
    (hsaf : Alg2SafetyInv cfg (extractHLLog (alg2Alg hk hf hn) tr) wTs wLock) :
    Alg2SafetyInv cfg' (stepHLLog (alg2Alg hk hf hn) cfg (extractHLLog (alg2Alg hk hf hn) tr)
      (.invokeRead c0)) wTs wLock := by
  have hinv := validRun_alg2StructInv hk hf hn hrun; have hwf := validRun_hlLogWellFormed hrun
  simp only [stepCfg] at hstep; split_ifs at hstep with hcnd
  cases hna : (alg2Alg hk hf hn).nextAction c0 (cfg.clientState c0) <;> simp [hna] at hstep
  cases hstep; dsimp only [stepHLLog]
  let rs := (extractHLLog (alg2Alg hk hf hn) tr).reads
  let rNew : HLReadOp k (Fin (k + 1)) :=
    ⟨c0, none, ⟨(extractHLLog (alg2Alg hk hf hn) tr).stepIdx + 1, none, fun _ h => by cases h⟩⟩
  have hc0Idle : (cfg.clientState c0).phase = .idle := ((hinv.hclient c0).hphaseAct.1).2 hcnd.2
  have hlenR : (rs ++ [rNew]).length = rs.length + 1 := by simp
  have hgetL : ∀ idx : Fin rs.length,
      (rs ++ [rNew])[idx.val]'(by rw [hlenR]; exact Nat.lt_succ_of_lt idx.isLt) = rs[idx] :=
    fun idx => List.getElem_append_left idx.isLt
  have hgetR : ∀ m (hm : m = rs.length) hlt, (rs ++ [rNew])[m]'hlt = rNew := by rintro _ rfl _; simp
  have hlockLift : ∀ {b ts}, LockedAt cfg b ts → LockedAt ({ cfg with
      clientState := Function.update cfg.clientState c0 ((alg2Alg hk hf hn).onInvokeRead c0 (cfg.clientState c0)),
      activeOp := Function.update cfg.activeOp c0 (some .read) } : Cfg (alg2Alg hk hf hn)) b ts :=
    fun hl => lockedAt_of_mem_pending_sub (cfg := cfg) rfl (fun q hq _ _ _ => by dsimp only at hq; exact hq) hl
  refine ⟨?_, hsaf.hwCompPos, hsaf.hwMono, ?_, ?_, ?_, ?_, ?_,
    hsaf.hmemSrc, hsaf.hpendWriteSrc, hsaf.hpendReadSrc, ?_, ?_⟩
  · intro idx hn0
    by_cases hc : Client.writer (extractHLLog (alg2Alg hk hf hn) tr).writes[idx].writer = c0
    · have hact := hsaf.hwActivePhase idx hn0; unfold ActiveWriteInv at hact; dsimp only at hact
      rw [hc, hc0Idle] at hact; exact False.elim hact
    · exact activeWriteInv_update_ne (hsaf.hwActivePhase idx hn0) hc rfl (fun _ => rfl)
        Finset.Subset.rfl (fun _ h _ => h) (fun _ _ => hlockLift)
  · intro idx hcomp; obtain ⟨h1, h2, h3⟩ := hsaf.hwCompLock idx hcomp
    exact ⟨h1, h2, fun b hb => hlockLift (h3 b hb)⟩
  · intro c v0 hph; dsimp only at hph ⊢; by_cases hc : c = c0
    · rw [hc, Function.update_self] at hph; dsimp only [alg2Alg] at hph; cases hph
    · rw [Function.update_of_ne hc] at hph ⊢; exact hsaf.hreadyVal c v0 hph
  · intro c rIdx hrc hrn hph
    have hrm : rIdx.val < rs.length + 1 := hlenR ▸ rIdx.isLt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hrm) with hlt | heq
    · have h0 := hgetL ⟨rIdx.val, hlt⟩; simp only [Fin.getElem_fin] at hrc hrn ⊢; rw [h0] at hrc hrn ⊢
      by_cases hc : c = c0
      · exfalso; have hnoR := (hwf.hreadActive c0).2 (by rw [hcnd.2]; simp) _ (List.getElem_mem hlt) (hc ▸ hrc)
        simp only [Fin.getElem_fin] at hrn hnoR; rw [hrn] at hnoR; simp at hnoR
      · dsimp only at hph; rw [Function.update_of_ne hc] at hph
        exact scanDomAt_update_ne_same (hsaf.hreadScanDom c ⟨rIdx.val, hlt⟩ hrc hrn hph) hc rfl (fun _ h _ => h)
    · simp only [Fin.getElem_fin] at hrc; rw [hgetR rIdx.val heq rIdx.isLt] at hrc; subst hrc
      intro idx e he hltS; dsimp only [ScanDomAt, rNew]; rw [Function.update_self]; dsimp only [alg2Alg]
      exact ⟨fun b hb => by simp at hb, fun p _ _ hreg => by simp at hreg⟩
  · intro wIdx v0 hwn hph; dsimp only at hph
    by_cases hc : Client.writer (extractHLLog (alg2Alg hk hf hn) tr).writes[wIdx].writer = c0
    · rw [hc, Function.update_self] at hph; dsimp only [alg2Alg] at hph; cases hph
    · rw [Function.update_of_ne hc] at hph
      exact scanDomAt_update_ne_same (hsaf.hwriteScanDom wIdx v0 hwn hph) hc rfl (fun _ h _ => h)
  · intro c v0 hph; dsimp only at hph ⊢; by_cases hc : c = c0
    · rw [hc, Function.update_self] at hph; dsimp only [alg2Alg] at hph; cases hph
    · rw [Function.update_of_ne hc] at hph ⊢
      obtain ⟨rIdx, h1, h2, hdom⟩ := hsaf.hreadyDom c v0 hph
      exact ⟨⟨rIdx.val, by rw [hlenR]; exact Nat.lt_succ_of_lt rIdx.isLt⟩,
        by simpa [hgetL rIdx] using h1, by simpa [hgetL rIdx] using h2, fun idx e he hltS => by
        have h0 := hgetL rIdx; simp only [Fin.getElem_fin] at h0 hltS ⊢; rw [h0] at hltS; exact hdom idx e he hltS⟩
  · intro c; dsimp only; by_cases hc : c = c0
    · rw [hc, Function.update_self]; exact Or.inl ⟨rfl, rfl⟩
    · rw [Function.update_of_ne hc]; exact hsaf.hbestSrc c
  · intro rd hrd v0 e hv he; rcases List.mem_append.1 hrd with hrd0 | hrds
    · exact hsaf.hreadsSpec rd hrd0 v0 e hv he
    · simp only [List.mem_singleton] at hrds; subst hrds; simp at hv

/-- Helper: `ScanDomAt` preservation when `trigger` appends a read op and inserts `b0` into `scanSent`. -/
private theorem scanDomAt_trigger_collect {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f} {hn : 2 * f + 1 ≤ n}
    {cfg : Cfg (alg2Alg hk hf hn)} {c0 : Client k} {b0 : Alg2Reg k f n}
    {st' : Alg2State k f n} {writes : List (HLWriteOp k (Fin (k + 1)))} {wTs : Fin writes.length → ℕ}
    {wLock : Fin writes.length → Finset (Alg2Reg k f n)} {tStart : ℕ}
    (hinv : Alg2StructInv hk hf hn cfg) (hbase : ScanDomAt cfg writes wTs wLock c0 tStart)
    (hnotO : b0 ∉ (cfg.clientState c0).oldReadInFlight) (hnotS : b0 ∉ (cfg.clientState c0).scanSent)
    (hsa : st'.scanAcked = (cfg.clientState c0).scanAcked) (hbt : st'.bestTs = (cfg.clientState c0).bestTs)
    (hss : st'.scanSent = insert b0 (cfg.clientState c0).scanSent) :
    ScanDomAt ({ cfg with
      clientState := Function.update cfg.clientState c0 st',
      nextSeq := Function.update cfg.nextSeq c0 (cfg.nextSeq c0 + 1),
      pending := cfg.pending ++ [⟨(c0, cfg.nextSeq c0), b0, .read, none⟩] } : Cfg (alg2Alg hk hf hn))
      writes wTs wLock c0 tStart := by
  intro idx e he hltS; have hs := hbase idx e he hltS
  dsimp only [ScanDomAt]; rw [Function.update_self, hsa, hss, hbt]
  refine ⟨hs.1, fun q hq hqc hqs u0 v0 ho hl => ?_⟩
  rcases List.mem_append.1 hq with hq0 | hqs'
  · rcases Finset.mem_sdiff.1 hqs with ⟨hins, hna⟩; rcases Finset.mem_insert.1 hins with hqr | hqOld
    · exfalso
      have hopq : q.op = .read := by
        rcases hinv.hkind q hq0 _ ho with ⟨_, h, _⟩ | ⟨_, h⟩
        · exact h
        · cases h
      have hm := (hinv.hclient c0).hpendReadMem q hq0 hqc hopq; rw [hqr] at hm; simp [hnotO, hnotS] at hm
    · exact hs.2 q hq0 hqc (Finset.mem_sdiff.2 ⟨hqOld, hna⟩) u0 v0 ho hl
  · simp only [List.mem_singleton] at hqs'; subst hqs'; simp at ho

/-- Helper: `Alg2SafetyInv` preservation across `trigger` steps. -/
private theorem step_trigger_alg2SafetyInv {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f}
    {hn : 2 * f + 1 ≤ n} {tr : List (StepAct k (Fin n) (Fin (k + 1)))}
    {cfg cfg' : Cfg (alg2Alg hk hf hn)} {c0 : Client k}
    {wTs : Fin (extractHLLog (alg2Alg hk hf hn) tr).writes.length → ℕ}
    {wLock : Fin (extractHLLog (alg2Alg hk hf hn) tr).writes.length → Finset (Alg2Reg k f n)}
    (hrun : ValidRun (alg2Alg hk hf hn) tr cfg)
    (hws : WriteSequential (alg2Alg hk hf hn) tr)
    (hstep : stepCfg (alg2Alg hk hf hn) cfg (.trigger c0) = some cfg')
    (hsaf : Alg2SafetyInv cfg (extractHLLog (alg2Alg hk hf hn) tr) wTs wLock) :
    Alg2SafetyInv cfg' (stepHLLog (alg2Alg hk hf hn) cfg (extractHLLog (alg2Alg hk hf hn) tr)
      (.trigger c0)) wTs wLock := by
  have hinv := validRun_alg2StructInv hk hf hn hrun; have hwf := validRun_hlLogWellFormed hrun
  simp only [stepCfg] at hstep; split_ifs at hstep
  cases hna : (alg2Alg hk hf hn).nextAction c0 (cfg.clientState c0) <;> simp [hna] at hstep
  rename_i b0 op0 st'; cases hstep
  have hactTr := alg2NextAction_trigger_spec hf hn hna
  have hcompLtTs : ∀ {i0 ts w}, c0 = .writer i0 → (cfg.clientState c0).phase = .writing ts w →
      ∀ idx : Fin (extractHLLog (alg2Alg hk hf hn) tr).writes.length,
        ((extractHLLog (alg2Alg hk hf hn) tr).writes[idx]).iv.endCfg.isSome → wTs idx < ts := by
    intro i0 ts w hci hph idx hcomp; subst hci
    obtain ⟨i1, hi1, hact1⟩ := (hinv.hclient (.writer i0)).hphaseAct.2.2.2.1 ts w hph
    have hiEq : i1 = i0 := (by cases hi1; rfl); subst hiEq
    obtain ⟨idxA, hwA, _, hnA, _⟩ := (hwf.hwriteActive i1).1 w hact1
    have hactA := hsaf.hwActivePhase idxA hnA; unfold ActiveWriteInv at hactA
    dsimp only at hactA; rw [hwA, hph] at hactA
    have hlastA := isWriteSequentialLog_last_incomplete hws hnA
    have hneA : idx ≠ idxA := fun h => by rw [h, hnA] at hcomp; cases hcomp
    exact (hactA.2.1 ▸ (hsaf.hwMono idx idxA (by omega) (hactA.2.1 ▸ hactA.2.2.1)).2)
  have hlockTr : ∀ {b ts'},
      (∀ i0 ts w, c0 = .writer i0 → (cfg.clientState c0).phase = .writing ts w → ts' ≤ ts) →
      LockedAt cfg b ts' → LockedAt ({ cfg with
        clientState := Function.update cfg.clientState c0 st',
        nextSeq := Function.update cfg.nextSeq c0 (cfg.nextSeq c0 + 1),
        pending := cfg.pending ++ [⟨(c0, cfg.nextSeq c0), b0, op0, none⟩] } : Cfg (alg2Alg hk hf hn)) b ts' := by
    intro b ts' hle hl; refine ⟨hl.1, fun q hq hr u hu => ?_⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact hl.2 q hq hr u hu
    · simp only [List.mem_singleton] at hq; subst hq; rcases hactTr with ⟨_, rfl, _⟩ | ⟨i0, ts, w, hci, hph, rfl, _⟩
      · cases hu
      · cases hu; exact hle i0 ts w hci hph
  have hpendNe : ∀ {c'}, c' ≠ c0 →
      ∀ q ∈ cfg.pending ++ [⟨(c0, cfg.nextSeq c0), b0, op0, none⟩], q.id.1 = c' → q ∈ cfg.pending :=
    fun hc' q hq hqc => (List.mem_append.1 hq).elim id fun h => by
      simp only [List.mem_singleton] at h; subst h; exact False.elim (hc' hqc.symm)
  dsimp only [stepHLLog]
  refine ⟨?_, hsaf.hwCompPos, hsaf.hwMono, ?_, ?_, ?_, ?_, ?_, hsaf.hmemSrc, ?_, ?_, ?_, hsaf.hreadsSpec⟩
  · intro idx hn0; have hact := hsaf.hwActivePhase idx hn0
    by_cases hc : Client.writer (extractHLLog (alg2Alg hk hf hn) tr).writes[idx].writer = c0
    · unfold ActiveWriteInv at hact ⊢; dsimp only at hact ⊢
      rcases hactTr with ⟨hp | ⟨w, hp⟩, rfl, _, _, rfl⟩ | ⟨i0, ts, w, hci, hph, rfl, _, hnotO, hnotW, rfl⟩
      · rw [hc, hp] at hact; exact False.elim hact
      · rw [hc, Function.update_self, hp]; rw [hc, hp] at hact; exact hact
      · rw [hc, Function.update_self, hph]; rw [hc, hph] at hact; dsimp only at hact ⊢
        obtain ⟨hv, hts, hp0, bad, hbsub, hbc, hdsub, hpw, hla⟩ := hact
        refine ⟨hv, hts, hp0, bad, hbsub, hbc,
          Finset.Subset.trans (dirty_subset_update_sub Finset.Subset.rfl) hdsub,
          fun q hq hqc hwr hqs => ?_, fun b hb => hlockTr (fun _ _ _ heq hph1 => by
            cases heq; rw [hph] at hph1; cases hph1; exact le_refl _) (hla b hb)⟩
        rcases List.mem_append.1 hq with hq0 | hqs'
        · rcases Finset.mem_sdiff.1 hqs with ⟨hins, hna⟩; rcases Finset.mem_insert.1 hins with hqr | hqOld
          · have hm := (hinv.hclient (.writer (extractHLLog (alg2Alg hk hf hn) tr).writes[idx].writer)).hpendWriteMem
              q hq0 (hqc.trans hc.symm) hwr; rw [hc, hqr] at hm; simp [hnotO, hnotW] at hm
          · exact hpw q hq0 hqc hwr (Finset.mem_sdiff.2 ⟨hqOld, hna⟩)
        · simp only [List.mem_singleton] at hqs'; subst hqs'; exact ⟨(ts, w), rfl, rfl, fun _ hlin => by simp at hlin⟩
    · exact activeWriteInv_update_ne hact hc rfl (fun _ => rfl)
        (by rcases hactTr with ⟨_, rfl, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl, _, _, _, rfl⟩ <;> exact Finset.Subset.rfl)
        (hpendNe hc) (fun _ _ => hlockTr (fun i0 ts0 w0 hci hph0 => False.elim ((other_writers_no_write hrun hws hn0
          (i' := i0) (fun h => hc ((congrArg Client.writer h.symm).trans hci.symm))).2 ts0 w0 (hci ▸ hph0))))
  · intro idx hcomp; obtain ⟨h1, h2, h3⟩ := hsaf.hwCompLock idx hcomp
    exact ⟨h1, h2, fun b hb => hlockTr (fun _ _ _ hci hph0 => Nat.le_of_lt (hcompLtTs hci hph0 idx hcomp)) (h3 b hb)⟩
  · intro c v0 hph; dsimp only at hph ⊢; by_cases hc : c = c0
    · rw [hc, Function.update_self] at hph
      rcases hactTr with ⟨hp | ⟨w, hp⟩, rfl, _, _, rfl⟩ | ⟨_, _, _, _, hp, rfl, _, _, _, rfl⟩ <;> simp [hp] at hph
    · rw [Function.update_of_ne hc] at hph ⊢; exact hsaf.hreadyVal c v0 hph
  · intro c rIdx hrc hrn hph; by_cases hc : c = c0
    · subst hc; have hph0 : (cfg.clientState c).phase = .readCollect := by
        dsimp only at hph; rw [Function.update_self] at hph
        rcases hactTr with ⟨hp | ⟨w, hp⟩, rfl, _, _, rfl⟩ | ⟨_, _, _, _, hp, rfl, _, _, _, rfl⟩ <;>
          (simp [hp] at hph; try exact hp)
      have hbase := hsaf.hreadScanDom c rIdx hrc hrn hph0
      rcases hactTr with ⟨_, rfl, hnoO, hnoS, rfl⟩ | ⟨_, _, _, _, hp, rfl, _, _, _, rfl⟩
      · exact scanDomAt_trigger_collect hinv hbase hnoO hnoS rfl rfl rfl
      · rw [hph0] at hp; cases hp
    · dsimp only at hph; rw [Function.update_of_ne hc] at hph
      exact scanDomAt_update_ne_same (hsaf.hreadScanDom c rIdx hrc hrn hph) hc rfl (hpendNe hc)
  · intro wIdx v0 hwn hph; by_cases hc : Client.writer (extractHLLog (alg2Alg hk hf hn) tr).writes[wIdx].writer = c0
    · have hph0 : (cfg.clientState c0).phase = .writeCollect v0 := by
        dsimp only at hph; rw [hc, Function.update_self] at hph
        rcases hactTr with ⟨hp | ⟨w, hp⟩, rfl, _, _, rfl⟩ | ⟨_, _, _, _, hp, rfl, _, _, _, rfl⟩ <;>
          (simp [hp] at hph; try exact hph ▸ hp)
      have hbase := hsaf.hwriteScanDom wIdx v0 hwn (hc ▸ hph0)
      rcases hactTr with ⟨_, rfl, hnoO, hnoS, rfl⟩ | ⟨_, _, _, _, hp, rfl, _, _, _, rfl⟩
      · exact hc ▸ scanDomAt_trigger_collect (c0 := c0) (b0 := b0)
          (st' := { cfg.clientState c0 with scanSent := insert b0 (cfg.clientState c0).scanSent })
          hinv (hc ▸ hbase) hnoO hnoS rfl rfl rfl
      · rw [hph0] at hp; cases hp
    · dsimp only at hph; rw [Function.update_of_ne hc] at hph
      exact scanDomAt_update_ne_same (hsaf.hwriteScanDom wIdx v0 hwn hph) hc rfl (hpendNe hc)
  · intro c v0 hph; dsimp only at hph ⊢; by_cases hc : c = c0
    · rw [hc, Function.update_self] at hph
      rcases hactTr with ⟨hp | ⟨w, hp⟩, rfl, _, _, rfl⟩ | ⟨_, _, _, _, hp, rfl, _, _, _, rfl⟩ <;> simp [hp] at hph
    · rw [Function.update_of_ne hc] at hph ⊢; exact hsaf.hreadyDom c v0 hph
  · intro p hp u hu; rcases List.mem_append.1 hp with hp0 | hps
    · exact hsaf.hpendWriteSrc p hp0 u hu
    · simp only [List.mem_singleton] at hps; subst hps
      rcases hactTr with ⟨_, rfl, _⟩ | ⟨i0, ts0, w0, hci, hph, rfl, _, _, _, rfl⟩
      · cases hu
      · cases hu; obtain ⟨i1, hi1, hact1⟩ := (hinv.hclient c0).hphaseAct.2.2.2.1 ts0 w0 hph
        have hii : i1 = i0 := (by cases (hi1.symm.trans hci); rfl); subst hii
        obtain ⟨idxA, hwA, hvA, hnA, _⟩ := (hwf.hwriteActive i1).1 w0 (hci ▸ hact1)
        have ha := hsaf.hwActivePhase idxA hnA; unfold ActiveWriteInv at ha; dsimp only at ha
        rw [hwA, ← hci, hph] at ha; exact Or.inr ⟨idxA, ha.2.1 ▸ ha.2.2.1, ha.2.1, hvA⟩
  · intro p hp u hu; rcases List.mem_append.1 hp with hp0 | hps
    · exact hsaf.hpendReadSrc p hp0 u hu
    · simp only [List.mem_singleton] at hps; subst hps; simp at hu
  · intro c; dsimp only; by_cases hc : c = c0
    · rw [hc, Function.update_self]
      rcases hactTr with ⟨_, rfl, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl, _, _, _, rfl⟩ <;> exact hsaf.hbestSrc c0
    · rw [Function.update_of_ne hc]; exact hsaf.hbestSrc c

/-- Helper: `ScanDomAt` preservation across a `linOp` step on `p`. -/
private theorem scanDomAt_linOp {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f} {hn : 2 * f + 1 ≤ n}
    {cfg : Cfg (alg2Alg hk hf hn)} {opId : OpId k} {p : PendingOp k (Alg2Reg k f n) (ℕ × Fin (k + 1))}
    {writes : List (HLWriteOp k (Fin (k + 1)))} {wTs : Fin writes.length → ℕ}
    {wLock : Fin writes.length → Finset (Alg2Reg k f n)} {c : Client k} {tStart : ℕ}
    (hsaf : ∀ idx : Fin writes.length, (writes[idx]).iv.endCfg.isSome →
      wLock idx ⊆ alg2BucketRegs (alg2BucketOf hf hn (writes[idx]).writer) ∧
      f + 1 ≤ (wLock idx).card ∧ ∀ b ∈ wLock idx, LockedAt cfg b (wTs idx))
    (hbase : ScanDomAt cfg writes wTs wLock c tStart)
    (hpendMem : ∀ q ∈ setPendingLin opId (baseAtomicStep (cfg.mem p.reg) p.op).2 cfg.pending,
      ∃ r ∈ cfg.pending, q.id = r.id ∧ q.reg = r.reg ∧ q.op = r.op ∧
        (q = r ∨ (r = p ∧ q = { p with linOutcome := some (baseAtomicStep (cfg.mem p.reg) p.op).2 }))) :
    ScanDomAt ({ cfg with
      mem := Function.update cfg.mem p.reg (baseAtomicStep (cfg.mem p.reg) p.op).1,
      pending := setPendingLin opId (baseAtomicStep (cfg.mem p.reg) p.op).2 cfg.pending } :
      Cfg (alg2Alg hk hf hn)) writes wTs wLock c tStart := by
  intro idx e he hltS; have hb := hbase idx e he hltS
  refine ⟨hb.1, fun q hq hqc hqs u0 v0 ho hlk => ?_⟩
  obtain ⟨r, hr0, hid, hrg, _, hor⟩ := hpendMem q hq
  rcases hor with hqr | ⟨_, hqp⟩
  · subst hqr; exact hb.2 q hr0 (hid ▸ hqc) (hrg ▸ hqs) u0 v0 ho hlk
  · rw [hqp] at ho; dsimp only at ho
    cases hopp : p.op with
    | write _ => simp [hopp, baseAtomicStep, applyRW] at ho
    | read =>
      simp only [hopp, baseAtomicStep, applyRW, Option.some.injEq, RWOutcome.readVal.injEq] at ho
      have hl := (hsaf idx (Option.isSome_iff_exists.2 ⟨e, he⟩)).2.2 p.reg (congrArg PendingOp.reg hqp ▸ hlk)
      have hl1 := hl.1; rw [ho] at hl1; exact hl1

/-- Helper: `Alg2SafetyInv` preservation across `linOp` steps. -/
private theorem step_linOp_alg2SafetyInv {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f}
    {hn : 2 * f + 1 ≤ n} {tr : List (StepAct k (Fin n) (Fin (k + 1)))}
    {cfg cfg' : Cfg (alg2Alg hk hf hn)} {opId : OpId k}
    {wTs : Fin (extractHLLog (alg2Alg hk hf hn) tr).writes.length → ℕ}
    {wLock : Fin (extractHLLog (alg2Alg hk hf hn) tr).writes.length → Finset (Alg2Reg k f n)}
    (hrun : ValidRun (alg2Alg hk hf hn) tr cfg)
    (hws : WriteSequential (alg2Alg hk hf hn) tr)
    (hstep : stepCfg (alg2Alg hk hf hn) cfg (.linOp opId) = some cfg')
    (hsaf : Alg2SafetyInv cfg (extractHLLog (alg2Alg hk hf hn) tr) wTs wLock) :
    Alg2SafetyInv cfg' (stepHLLog (alg2Alg hk hf hn) cfg (extractHLLog (alg2Alg hk hf hn) tr)
      (.linOp opId)) wTs wLock := by
  have hinv := validRun_alg2StructInv hk hf hn hrun
  simp only [stepCfg] at hstep; cases hfM : cfg.pending.find? (fun p => decide (p.id = opId)) with
  | none => simp [hfM] at hstep
  | some p =>
    simp only [hfM] at hstep; split_ifs at hstep with hcond; cases hstep
    have hpMem : p ∈ cfg.pending := List.mem_of_find?_eq_some hfM
    have hpId : p.id = opId := by simpa using List.find?_some hfM
    have hpendMem : ∀ q ∈ setPendingLin opId (baseAtomicStep (cfg.mem p.reg) p.op).2 cfg.pending,
        ∃ r ∈ cfg.pending, q.id = r.id ∧ q.reg = r.reg ∧ q.op = r.op ∧
          (q = r ∨ (r = p ∧
            q = { p with linOutcome := some (baseAtomicStep (cfg.mem p.reg) p.op).2 })) := by
      intro q hq
      rcases (mem_setPendingLin_iff hinv.hpwf.1 q).1 hq with ⟨hq0, _⟩ | ⟨r, hr, hrid, rfl⟩
      · exact ⟨q, hq0, rfl, rfl, rfl, Or.inl rfl⟩
      · have hrp : r = p := eq_of_mem_nodup_id hinv.hpwf.1 hr hpMem (hrid.trans hpId.symm)
        rw [hrp]; exact ⟨p, hpMem, rfl, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
    have hlockLin : ∀ {b ts'}, LockedAt cfg b ts' →
        LockedAt ({ cfg with
          mem := Function.update cfg.mem p.reg (baseAtomicStep (cfg.mem p.reg) p.op).1,
          pending := setPendingLin opId
            (baseAtomicStep (cfg.mem p.reg) p.op).2 cfg.pending } :
          Cfg (alg2Alg hk hf hn)) b ts' := by
      intro b ts' hl; refine ⟨?_, fun q hq hr u hu => ?_⟩
      · dsimp only; by_cases hb : b = p.reg
        · rw [hb, Function.update_self]; cases hop : p.op with
          | read => exact hb ▸ hl.1
          | write u => exact hl.2 p hpMem hb.symm u hop
        · rw [Function.update_of_ne hb]; exact hl.1
      · obtain ⟨r, hr0, _, hrg, hqo, _⟩ := hpendMem q hq
        exact hl.2 r hr0 (hrg.symm.trans hr) u (hqo.symm.trans hu)
    dsimp only [stepHLLog]
    refine ⟨?_, hsaf.hwCompPos, hsaf.hwMono,
      (fun idx hcomp => let ⟨h1, h2, h3⟩ := hsaf.hwCompLock idx hcomp; ⟨h1, h2, fun b hb => hlockLin (h3 b hb)⟩),
      hsaf.hreadyVal,
      (fun c rIdx hrc hrn hph => scanDomAt_linOp hsaf.hwCompLock (hsaf.hreadScanDom c rIdx hrc hrn hph) hpendMem),
      (fun wIdx v0 hwn hph => scanDomAt_linOp hsaf.hwCompLock (hsaf.hwriteScanDom wIdx v0 hwn hph) hpendMem),
      hsaf.hreadyDom, ?_,
      (fun q hq u hu => let ⟨r, hr0, _, _, hop, _⟩ := hpendMem q hq; hsaf.hpendWriteSrc r hr0 u (hop.symm.trans hu)),
      (fun q hq u hu => by
        obtain ⟨r, hr0, _, _, _, hor⟩ := hpendMem q hq; rcases hor with hqr | ⟨_, hqp⟩
        · subst hqr; exact hsaf.hpendReadSrc q hr0 u hu
        · rw [hqp] at hu; dsimp only at hu; cases hopp : p.op with
          | write _ => simp [hopp, baseAtomicStep, applyRW] at hu
          | read =>
            simp only [hopp, baseAtomicStep, applyRW, Option.some.injEq, RWOutcome.readVal.injEq] at hu
            rw [← hu]; exact hsaf.hmemSrc p.reg),
      hsaf.hbestSrc, hsaf.hreadsSpec⟩
    · intro idx hn0; have hact := hsaf.hwActivePhase idx hn0; unfold ActiveWriteInv at hact ⊢; dsimp only at hact ⊢
      let iw := (extractHLLog (alg2Alg hk hf hn) tr).writes[idx].writer
      cases hph : (cfg.clientState (.writer iw)).phase with
      | idle | readCollect | readyRead _ => rw [hph] at hact; exact False.elim hact
      | writeCollect _ => rw [hph] at hact; exact hact
      | readyWrite => rw [hph] at hact; exact ⟨hact.1, hact.2.1, hact.2.2.1, fun b hb => hlockLin (hact.2.2.2 b hb)⟩
      | writing ts' v' =>
        rw [hph] at hact; obtain ⟨hv, hts, hp0, bad, hbsub, hbc, hdsub, hpw, hla⟩ := hact
        refine ⟨hv, hts, hp0, bad, hbsub, hbc, hdsub, fun q hq hqc hwr hqs => ?_, fun b hb => ?_⟩
        · obtain ⟨r, hr0, hid, hrg, hop, hor⟩ := hpendMem q hq
          have hrqc : r.id.1 = .writer iw := by rw [← hid, hqc]
          have hrwr : isWriteOp r.op = true := by rw [← hop]; exact hwr
          obtain ⟨u, hru, hu1, hmemU⟩ := hpw r hr0 hrqc hrwr (hrg ▸ hqs)
          refine ⟨u, hop.trans hru, hu1, fun hnotB hlin => ?_⟩
          rcases hor with hqr | ⟨hrp, hqp⟩
          · subst hqr; by_cases hregEq : q.reg = p.reg
            · by_cases hpo : isWriteOp p.op = true
              · exfalso; have hnotD : p.reg ∉ alg2DirtyRegs hf hn cfg iw := fun hd => hnotB (hregEq ▸ hdsub hd)
                have hpc := alg2_lemma6_no_other_pending_writes hrun hws hn0
                  (hregEq ▸ ((hinv.hclient (.writer iw)).hwriteWriter iw rfl).2.2.1 (Finset.mem_sdiff.1 hqs).1)
                  hnotD p hpMem rfl hpo
                have hpr := (hinv.hclient (.writer iw)).hpendWriteUniq p hpMem q hr0 hpc hrqc hregEq.symm hpo hrwr
                rcases (mem_setPendingLin_iff hinv.hpwf.1 q).1 hq with ⟨_, hneOp⟩ | ⟨r', hr', hrid, _⟩
                · exact hneOp (by rw [← hpr, hpId])
                · have hsame : r' = p := eq_of_mem_nodup_id hinv.hpwf.1 hr' hpMem (hrid.trans hpId.symm); subst hsame
                  have hlin0 : q.linOutcome = none := by
                    rw [← hpr]; cases ho' : r'.linOutcome with
                    | none => rfl | some _ => simp [ho'] at hcond
                  simp [hlin0] at hlin
              · cases hopp : p.op with
                | read => rw [baseAtomicStep_read, Function.update_eq_self]; exact hmemU hnotB hlin
                | write _ => exact False.elim (hpo (by rw [hopp]; rfl))
            · rw [Function.update_of_ne hregEq]; exact hmemU hnotB hlin
          · rw [hqp]; dsimp only; cases hopp : p.op with
            | read => rw [hrp, hopp] at hrwr; cases hrwr
            | write up =>
              rw [Function.update_self]; simp only [baseAtomicStep, applyRW]
              rw [hrp, hopp] at hru; cases hru; exact le_of_eq hu1.symm
        · rcases Finset.mem_sdiff.1 hb with ⟨hbAck, hbNot⟩; have hl0 := hla b hb
          refine ⟨?_, fun q hq hrg u hu => ?_⟩
          · dsimp only; by_cases hregEq : b = p.reg
            · cases hopp : p.op with
              | read => rw [baseAtomicStep_read, Function.update_eq_self]; exact hl0.1
              | write _ =>
                exfalso; have hnotD : b ∉ alg2DirtyRegs hf hn cfg iw := fun h => hbNot (hdsub h)
                have hww := (hinv.hclient (.writer iw)).hwriteWriter iw rfl
                have hpc := alg2_lemma6_no_other_pending_writes hrun hws hn0
                  (hww.2.2.1 (hww.2.2.2.1 hbAck)) hnotD p hpMem hregEq.symm (by rw [hopp]; rfl)
                have hm := (hinv.hclient (.writer iw)).hpendWriteMem p hpMem hpc (by rw [hopp]; rfl)
                rcases Finset.mem_union.1 hm with ho | hs
                · rw [← hregEq] at ho; exact Finset.disjoint_left.1 hww.2.2.2.2.1 ho (hww.2.2.2.1 hbAck)
                · rw [← hregEq] at hs; exact (Finset.mem_sdiff.1 hs).2 hbAck
            · rw [Function.update_of_ne hregEq]; exact hl0.1
          · obtain ⟨r, hr0, _, hrg', hqo, _⟩ := hpendMem q hq
            exact hl0.2 r hr0 (hrg'.symm.trans hrg) u (hqo.symm.trans hu)
    · intro b; dsimp only; by_cases hb : b = p.reg
      · rw [hb, Function.update_self]; cases hopp : p.op with
        | read => exact hsaf.hmemSrc p.reg
        | write u => exact hsaf.hpendWriteSrc p hpMem u hopp
      · rw [Function.update_of_ne hb]; exact hsaf.hmemSrc b

/-- Helper: `Alg2SafetyInv` preservation across `returnWrite` and `returnRead` steps. -/
private theorem step_return_alg2SafetyInv {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f}
    {hn : 2 * f + 1 ≤ n} {tr : List (StepAct k (Fin n) (Fin (k + 1)))}
    {cfg cfg' : Cfg (alg2Alg hk hf hn)} {a : StepAct k (Fin n) (Fin (k + 1))}
    (ha : (∃ i, a = .returnWrite i) ∨ ∃ c, a = .returnRead c)
    {wTs : Fin (extractHLLog (alg2Alg hk hf hn) tr).writes.length → ℕ}
    {wLock : Fin (extractHLLog (alg2Alg hk hf hn) tr).writes.length → Finset (Alg2Reg k f n)}
    (hrun : ValidRun (alg2Alg hk hf hn) tr cfg)
    (hws : WriteSequential (alg2Alg hk hf hn) tr)
    (hstep : stepCfg (alg2Alg hk hf hn) cfg a = some cfg')
    (hws' : WriteSequential (alg2Alg hk hf hn) (tr ++ [a]))
    (hsaf : Alg2SafetyInv cfg (extractHLLog (alg2Alg hk hf hn) tr) wTs wLock) :
    ∃ (wTs' : Fin (stepHLLog (alg2Alg hk hf hn) cfg (extractHLLog (alg2Alg hk hf hn) tr) a).writes.length → ℕ)
      (wLock' : Fin (stepHLLog (alg2Alg hk hf hn) cfg (extractHLLog (alg2Alg hk hf hn) tr) a).writes.length →
        Finset (Alg2Reg k f n)),
      Alg2SafetyInv cfg' (stepHLLog (alg2Alg hk hf hn) cfg (extractHLLog (alg2Alg hk hf hn) tr) a) wTs' wLock' := by
  have hwf := validRun_hlLogWellFormed hrun
  rcases ha with ⟨i, rfl⟩ | ⟨c0, rfl⟩
  · simp only [stepCfg] at hstep; split_ifs at hstep
    cases hop : cfg.activeOp (.writer i) with
    | none => simp [hop] at hstep
    | some ao => cases ao with
      | read => simp [hop] at hstep
      | write v =>
        cases hna : (alg2Alg hk hf hn).nextAction (.writer i) (cfg.clientState (.writer i)) <;>
          simp [hop, hna] at hstep
        rename_i st'; cases hstep
        obtain ⟨hph, hst⟩ := phase_eq_readyWrite_of_nextAction hna
        let ws := (extractHLLog (alg2Alg hk hf hn) tr).writes
        let t1 := (extractHLLog (alg2Alg hk hf hn) tr).stepIdx + 1
        obtain ⟨idx, hidxW, _, hidxN, hidxU⟩ := (hwf.hwriteActive i).1 v hop
        have hbd := hwf.hwriteBounds _ (List.getElem_mem idx.isLt)
        obtain ⟨hlen, hget⟩ := finishLastWrite_eq_set (t := t1) hidxW hidxN
          (by simp only [Fin.getElem_fin]; omega) hidxU
        let mc := (stepHLLog (alg2Alg hk hf hn) cfg (extractHLLog (alg2Alg hk hf hn) tr)
          (.returnWrite i)).maxContention
        have hlogEq : stepHLLog (alg2Alg hk hf hn) cfg (extractHLLog (alg2Alg hk hf hn) tr) (.returnWrite i) =
            ⟨t1, finishLastWrite i t1 ws, (extractHLLog (alg2Alg hk hf hn) tr).reads, mc⟩ := by
          dsimp only [ws, t1]; simp [mc, stepHLLog]
        rw [hlogEq]
        let idxOf : Fin (finishLastWrite i t1 ws).length → Fin ws.length := fun m => ⟨m.val, hlen ▸ m.isLt⟩
        let wTs' : Fin (finishLastWrite i t1 ws).length → ℕ := fun m => wTs (idxOf m)
        let wLock' : Fin (finishLastWrite i t1 ws).length → Finset (Alg2Reg k f n) := fun m => wLock (idxOf m)
        have hvsLift : ∀ {ts u}, ValSource ws wTs ts u → ValSource (finishLastWrite i t1 ws) wTs' ts u := by
          rintro ts u (h0 | ⟨idx0, hpos, hts, hv⟩)
          · exact Or.inl h0
          · refine Or.inr ⟨⟨idx0.val, by rw [hlen]; exact idx0.isLt⟩, hpos, hts, ?_⟩
            have g0 := hget idx0; simp only [Fin.getElem_fin] at g0 hv ⊢
            rw [g0]; split_ifs with h0
            · rw [h0] at hv; exact hv
            · exact hv
        have hactIdx := hsaf.hwActivePhase idx hidxN; unfold ActiveWriteInv at hactIdx
        dsimp only at hactIdx; rw [hidxW, hph] at hactIdx
        have hlockLift : ∀ {b ts}, LockedAt cfg b ts → LockedAt ({ cfg with
            clientState := Function.update cfg.clientState (.writer i) st',
            activeOp := Function.update cfg.activeOp (.writer i) none } : Cfg (alg2Alg hk hf hn)) b ts :=
          fun hl => lockedAt_of_mem_pending_sub (cfg := cfg) rfl (fun q hq _ _ _ => by dsimp only at hq; exact hq) hl
        have hmw : ∀ {m : Fin (finishLastWrite i t1 ws).length} {e},
            ((finishLastWrite i t1 ws)[m]).iv.endCfg = some e →
            ∀ {tS}, tS ≤ (extractHLLog (alg2Alg hk hf hn) tr).stepIdx → e < tS →
            ∃ idx0 : Fin ws.length, (ws[idx0]).iv.endCfg = some e ∧ wTs' m = wTs idx0 ∧ wLock' m = wLock idx0 := by
          intro m e he tS htS hltS
          have gm := hget (idxOf m); simp only [Fin.getElem_fin] at gm he
          rw [gm] at he; split_ifs at he
          · exfalso; cases he; omega
          · exact ⟨idxOf m, he, rfl, rfl⟩
        refine ⟨wTs', wLock', ?_, ?_, fun m₁ m₂ h₁₂ hp2 => hsaf.hwMono (idxOf m₁) (idxOf m₂) h₁₂ hp2,
          ?_, ?_, ?_, ?_, ?_, fun b => hvsLift (hsaf.hmemSrc b),
          fun q hq u hu => hvsLift (hsaf.hpendWriteSrc q hq u hu),
          fun q hq u hu => hvsLift (hsaf.hpendReadSrc q hq u hu), ?_, ?_⟩
        · intro m hn0; have gm := hget (idxOf m); simp only [Fin.getElem_fin] at gm hn0; rw [gm] at hn0
          by_cases hme : idxOf m = idx
          · simp [hme] at hn0
          · simp only [hme, ↓reduceIte] at hn0
            exact False.elim (hme (isWriteSequentialLog_unique_incomplete hws hn0 hidxN))
        · intro m hcomp; have gm := hget (idxOf m); simp only [Fin.getElem_fin] at gm hcomp; rw [gm] at hcomp
          split_ifs at hcomp with hme
          · subst hme; exact hactIdx.1
          · exact hsaf.hwCompPos (idxOf m) hcomp
        · intro m hcomp; have gm := hget (idxOf m); simp only [Fin.getElem_fin] at gm hcomp ⊢; rw [gm] at hcomp ⊢
          by_cases hme : idxOf m = idx
          · simp only [hme, ↓reduceIte]; dsimp only [wTs', wLock']; rw [hme]
            rw [show ws[idx.val].writer = i from by simpa [Fin.getElem_fin] using hidxW]
            exact ⟨hactIdx.2.1, hactIdx.2.2.1, fun b hb => hlockLift (hactIdx.2.2.2 b hb)⟩
          · simp only [hme, ↓reduceIte] at hcomp ⊢
            obtain ⟨h1, h2, h3⟩ := hsaf.hwCompLock (idxOf m) hcomp; exact ⟨h1, h2, fun b hb => hlockLift (h3 b hb)⟩
        · intro c v0 hph0; dsimp only at hph0 ⊢; by_cases hc : c = .writer i
          · rw [hc, Function.update_self, hst] at hph0; cases hph0
          · rw [Function.update_of_ne hc] at hph0 ⊢; exact hsaf.hreadyVal c v0 hph0
        · intro c rIdx hrc hrn hph0; dsimp only at hph0; by_cases hc : c = .writer i
          · rw [hc, Function.update_self, hst] at hph0; cases hph0
          · rw [Function.update_of_ne hc] at hph0
            exact scanDomAt_update_ne (hsaf.hreadScanDom c rIdx hrc hrn hph0) hc rfl (fun _ h _ => h)
              (fun _ _ he hltS => hmw he (hwf.hreadBounds _ (List.getElem_mem rIdx.isLt)).2.1 hltS)
        · intro wIdx v0 hwn hph0; have gm := hget (idxOf wIdx); simp only [Fin.getElem_fin] at gm hwn hph0 ⊢
          rw [gm] at hwn hph0 ⊢; by_cases hme : idxOf wIdx = idx
          · simp [hme] at hwn
          · simp only [hme, ↓reduceIte] at hwn hph0 ⊢
            have hne : Client.writer (ws[wIdx.val]'(hlen ▸ wIdx.isLt)).writer ≠ .writer i := fun h =>
              hme (hidxU (idxOf wIdx) (by simpa [Fin.getElem_fin] using Client.writer.inj h) hwn)
            rw [Function.update_of_ne hne] at hph0
            exact scanDomAt_update_ne (hsaf.hwriteScanDom (idxOf wIdx) v0 hwn hph0) hne rfl (fun _ h _ => h)
              (fun _ _ he hltS => hmw he (hwf.hwriteBounds _ (List.getElem_mem (idxOf wIdx).isLt)).2.1 hltS)
        · intro c v0 hph0; dsimp only at hph0 ⊢; by_cases hc : c = .writer i
          · rw [hc, Function.update_self, hst] at hph0; cases hph0
          · rw [Function.update_of_ne hc] at hph0 ⊢; obtain ⟨rIdx, h1, h2, hdom⟩ := hsaf.hreadyDom c v0 hph0
            exact ⟨rIdx, h1, h2, fun _ e he hltS => by
              obtain ⟨idx0, he0, hts0, _⟩ := hmw he (hwf.hreadBounds _ (List.getElem_mem rIdx.isLt)).2.1 hltS
              exact hts0 ▸ hdom idx0 e he0 hltS⟩
        · intro c; dsimp only; by_cases hc : c = .writer i
          · rw [hc, Function.update_self, hst]; exact hvsLift (hsaf.hbestSrc (.writer i))
          · rw [Function.update_of_ne hc]; exact hvsLift (hsaf.hbestSrc c)
        · intro rd hrd v0 e hv he; obtain ⟨rTs, hpre, hsrc⟩ := hsaf.hreadsSpec rd hrd v0 e hv he
          refine ⟨rTs, fun m hp => ?_, ?_⟩
          · have gm := hget (idxOf m); simp only [Fin.getElem_fin] at gm hp; rw [gm] at hp; split_ifs at hp with hme
            · rcases hp with ⟨e', he', _⟩; cases he'; have hrbd := (hwf.hreadBounds rd hrd).2.1; omega
            · exact hpre (idxOf m) hp
          · rcases hsrc with ⟨rfl, rfl⟩ | ⟨idx₀, hpos, hts, hv0, hnp⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · have g0 := hget idx₀; simp only [Fin.getElem_fin] at g0
              refine Or.inr ⟨⟨idx₀.val, by rw [hlen]; exact idx₀.isLt⟩, hpos, hts,
                (by simp only [Fin.getElem_fin] at hv0 ⊢; rw [g0]; split_ifs with h0
                    · rw [h0] at hv0; exact hv0
                    · exact hv0),
                (by simp only [Fin.getElem_fin]; rw [g0]; split_ifs with he0
                    · intro hpr; exact hnp (by rcases hpr with ⟨e', he', hlt⟩; rw [he0]; exact ⟨e', he', hlt⟩)
                    · exact hnp)⟩
  · simp only [stepCfg] at hstep; split_ifs at hstep
    cases hop : cfg.activeOp c0 with
    | none => simp [hop] at hstep
    | some ao => cases ao with
      | write _ => simp [hop] at hstep
      | read =>
        cases hna : (alg2Alg hk hf hn).nextAction c0 (cfg.clientState c0) <;> simp [hop, hna] at hstep
        rename_i v st'; cases hstep
        obtain ⟨hph, hst⟩ := phase_eq_readyRead_of_nextAction hna
        have hvBest : v = (cfg.clientState c0).bestVal := hsaf.hreadyVal c0 v hph
        obtain ⟨rIdx, hrC, hrN, hrU⟩ := (hwf.hreadActive c0).1 hop
        have hbdR := hwf.hreadBounds _ (List.getElem_mem rIdx.isLt)
        obtain ⟨hlen, hget⟩ := finishLastRead_eq_set (t := (extractHLLog (alg2Alg hk hf hn) tr).stepIdx + 1)
          (v := v) hrC hrN (by simp only [Fin.getElem_fin]; omega) hrU
        obtain ⟨rIdxD, hrDC, hrDN, hdomD⟩ := hsaf.hreadyDom c0 v hph
        have hrIdxEq : rIdxD = rIdx := hrU rIdxD hrDC hrDN; subst hrIdxEq
        have hlockLift : ∀ {b ts}, LockedAt cfg b ts → LockedAt ({ cfg with
            clientState := Function.update cfg.clientState c0 st',
            activeOp := Function.update cfg.activeOp c0 none } : Cfg (alg2Alg hk hf hn)) b ts :=
          fun hl => lockedAt_of_mem_pending_sub (cfg := cfg) rfl (fun q hq _ _ _ => by dsimp only at hq; exact hq) hl
        let mc := (stepHLLog (alg2Alg hk hf hn) cfg (extractHLLog (alg2Alg hk hf hn) tr)
          (.returnRead c0)).maxContention
        rw [show stepHLLog (alg2Alg hk hf hn) cfg (extractHLLog (alg2Alg hk hf hn) tr) (.returnRead c0) =
            ⟨(extractHLLog (alg2Alg hk hf hn) tr).stepIdx + 1,
              (extractHLLog (alg2Alg hk hf hn) tr).writes,
              finishLastRead c0 v ((extractHLLog (alg2Alg hk hf hn) tr).stepIdx + 1)
                (extractHLLog (alg2Alg hk hf hn) tr).reads, mc⟩ by simp [mc, stepHLLog, hna]]
        refine ⟨wTs, wLock, ?_, hsaf.hwCompPos, hsaf.hwMono,
          (fun idx hcomp => let ⟨h1, h2, h3⟩ := hsaf.hwCompLock idx hcomp; ⟨h1, h2, fun b hb => hlockLift (h3 b hb)⟩),
          ?_, ?_, ?_, ?_, hsaf.hmemSrc, hsaf.hpendWriteSrc, hsaf.hpendReadSrc, ?_, ?_⟩
        · intro idx hn0; by_cases hc : Client.writer (extractHLLog (alg2Alg hk hf hn) tr).writes[idx].writer = c0
          · have hact := hsaf.hwActivePhase idx hn0; unfold ActiveWriteInv at hact; dsimp only at hact
            rw [hc, hph] at hact; exact False.elim hact
          · exact activeWriteInv_update_ne (hsaf.hwActivePhase idx hn0) hc rfl (fun _ => rfl)
              (hst ▸ Finset.Subset.rfl) (fun _ h _ => h) (fun _ _ => hlockLift)
        · intro c v' hph0; dsimp only at hph0 ⊢; by_cases hc : c = c0
          · rw [hc, Function.update_self, hst] at hph0; cases hph0
          · rw [Function.update_of_ne hc] at hph0 ⊢; exact hsaf.hreadyVal c v' hph0
        · intro c rI hrc hrn hph0; dsimp only at hph0; by_cases hc : c = c0
          · rw [hc, Function.update_self, hst] at hph0; cases hph0
          · rw [Function.update_of_ne hc] at hph0
            have hm' : rI.val < (extractHLLog (alg2Alg hk hf hn) tr).reads.length := by rw [← hlen]; exact rI.isLt
            have gm := hget ⟨rI.val, hm'⟩; simp only [Fin.getElem_fin] at gm hrc hrn ⊢; rw [gm] at hrc hrn ⊢
            by_cases hme : (⟨rI.val, hm'⟩ : Fin _) = rIdxD
            · simp [hme] at hrn
            · simp only [hme, ↓reduceIte] at hrc hrn ⊢
              exact scanDomAt_update_ne_same (hsaf.hreadScanDom c ⟨rI.val, hm'⟩ hrc hrn hph0) hc rfl (fun _ h _ => h)
        · intro wIdx v' hwn hph0; dsimp only at hph0
          by_cases hc : Client.writer (extractHLLog (alg2Alg hk hf hn) tr).writes[wIdx].writer = c0
          · rw [hc, Function.update_self, hst] at hph0; cases hph0
          · rw [Function.update_of_ne hc] at hph0
            exact scanDomAt_update_ne_same (hsaf.hwriteScanDom wIdx v' hwn hph0) hc rfl (fun _ h _ => h)
        · intro c v' hph0; dsimp only at hph0 ⊢; by_cases hc : c = c0
          · rw [hc, Function.update_self, hst] at hph0; cases hph0
          · rw [Function.update_of_ne hc] at hph0 ⊢; obtain ⟨rI, h1, h2, hdom⟩ := hsaf.hreadyDom c v' hph0
            have hne : rI ≠ rIdxD := fun h => hc (by rw [← h1, h, hrC])
            refine ⟨⟨rI.val, by rw [hlen]; exact rI.isLt⟩, ?_, ?_, ?_⟩ <;>
              (simp only [Fin.getElem_fin]; rw [hget rI]; simp only [hne, ↓reduceIte]) <;>
              first | exact h1 | exact h2 | exact hdom
        · intro c; dsimp only; by_cases hc : c = c0
          · rw [hc, Function.update_self, hst]; exact hsaf.hbestSrc c0
          · rw [Function.update_of_ne hc]; exact hsaf.hbestSrc c
        · intro rd hrd v1 e hv1 he1; obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hrd
          have hm' : m < (extractHLLog (alg2Alg hk hf hn) tr).reads.length := by rw [← hlen]; exact hm
          have gm := hget ⟨m, hm'⟩; simp only [Fin.getElem_fin] at gm hv1 he1 ⊢
          rw [gm] at hv1 he1 ⊢; split_ifs at hv1 he1 ⊢ with hme
          · simp only [Option.some.injEq] at hv1 he1; subst hv1; subst he1
            refine ⟨(cfg.clientState c0).bestTs, fun idx ⟨e', he', hltS⟩ => hdomD idx e' he' hltS, ?_⟩
            rcases hsaf.hbestSrc c0 with ⟨hts0, hv0⟩ | ⟨idx₀, hpos, hts, hvW⟩
            · exact Or.inl ⟨hts0, hvBest.trans hv0⟩
            · refine Or.inr ⟨idx₀, hpos, hts, hvW.trans hvBest.symm, fun hpr => ?_⟩
              rcases hpr with ⟨e', he', _⟩; simp only [Option.some.injEq] at he'; subst he'
              have hbdW := (hwf.hwriteBounds _ (List.getElem_mem idx₀.isLt)).2.1
              simp only [Fin.getElem_fin] at *; omega
          · exact hsaf.hreadsSpec _ (List.getElem_mem hm') v1 e hv1 he1


/-- Frame helper preserving `ActiveWriteInv` across respond steps leaving client write state unchanged. -/
private theorem activeWriteInv_respond_unchanged {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f}
    {hn : 2 * f + 1 ≤ n} {cfg : Cfg (alg2Alg hk hf hn)} {opId : OpId k}
    {c0 : Client k} {st' : Alg2State k f n}
    {w : HLWriteOp k (Fin (k + 1))} {tsIdx : ℕ} {lockIdx : Finset (Alg2Reg k f n)}
    (hact : ActiveWriteInv cfg w tsIdx lockIdx)
    (hph : st'.phase = (cfg.clientState c0).phase)
    (hws : st'.writeSent = (cfg.clientState c0).writeSent)
    (hwa : st'.writeAcked = (cfg.clientState c0).writeAcked)
    (how : st'.oldWriteInFlight ⊆ (cfg.clientState c0).oldWriteInFlight)
    (hpSub : ∀ q ∈ erasePending opId cfg.pending, q ∈ cfg.pending) :
    ActiveWriteInv ({ cfg with
      clientState := Function.update cfg.clientState c0 st',
      pending := erasePending opId cfg.pending } : Cfg (alg2Alg hk hf hn)) w tsIdx lockIdx := by
  by_cases hc : Client.writer w.writer = c0
  · exact activeWriteInv_frame hact (by dsimp only; rw [hc, Function.update_self, hph])
      (by dsimp only; rw [hc, Function.update_self, hws])
      (by dsimp only; rw [hc, Function.update_self, hwa]) (fun _ => rfl)
      (dirty_subset_update_cs how) (fun q hq _ => hpSub q hq)
      (fun _ _ hl => lockedAt_of_mem_pending_sub (cfg := cfg) rfl (fun q hq _ _ _ => hpSub q hq) hl)
  · exact activeWriteInv_update_ne hact hc rfl (fun _ => rfl) how (fun q hq _ => hpSub q hq)
      (fun _ _ hl => lockedAt_of_mem_pending_sub (cfg := cfg) rfl (fun q hq _ _ _ => hpSub q hq) hl)

/-- Generalized frame lemma for `respond` steps preserving `(writes, reads)` and optional `(wTs', wLock')`. -/
private theorem alg2SafetyInv_respond_gen {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f}
    {hn : 2 * f + 1 ≤ n} {cfg : Cfg (alg2Alg hk hf hn)} {opId : OpId k}
    {c0 : Client k} {st' : Alg2State k f n}
    {log : HLLog k (Fin (k + 1))} {mc : ℕ}
    {wTs wTs' : Fin log.writes.length → ℕ}
    {wLock wLock' : Fin log.writes.length → Finset (Alg2Reg k f n)}
    (hsaf : Alg2SafetyInv cfg log wTs wLock)
    (hpSub : ∀ q ∈ erasePending opId cfg.pending, q ∈ cfg.pending)
    (hwAct : ∀ idx : Fin log.writes.length, (log.writes[idx]).iv.endCfg = none →
      ActiveWriteInv ({ cfg with
        clientState := Function.update cfg.clientState c0 st',
        pending := erasePending opId cfg.pending } : Cfg (alg2Alg hk hf hn))
        log.writes[idx] (wTs' idx) (wLock' idx))
    (hwMn : ∀ idx₁ idx₂ : Fin log.writes.length, idx₁.val < idx₂.val → 0 < wTs' idx₂ →
      0 < wTs' idx₁ ∧ wTs' idx₁ < wTs' idx₂)
    (hwCompEq : ∀ idx : Fin log.writes.length, (log.writes[idx]).iv.endCfg.isSome →
      wTs' idx = wTs idx ∧ wLock' idx = wLock idx)
    (hwZero : ∀ idx : Fin log.writes.length, wTs' idx ≠ wTs idx → wTs idx = 0)
    (hreadyV : ∀ v0, st'.phase = .readyRead v0 → v0 = st'.bestVal)
    (hreadDomP : ∀ rIdx : Fin log.reads.length,
      (log.reads[rIdx]).client = c0 → (log.reads[rIdx]).iv.endCfg = none → st'.phase = .readCollect →
      ScanDomAt ({ cfg with
        clientState := Function.update cfg.clientState c0 st',
        pending := erasePending opId cfg.pending } : Cfg (alg2Alg hk hf hn))
        log.writes wTs' wLock' c0 (log.reads[rIdx]).iv.startCfg)
    (hwriteDomP : ∀ (wIdx : Fin log.writes.length) (v0 : Fin (k + 1)),
      Client.writer (log.writes[wIdx]).writer = c0 → (log.writes[wIdx]).iv.endCfg = none →
      st'.phase = .writeCollect v0 →
      ScanDomAt ({ cfg with
        clientState := Function.update cfg.clientState c0 st',
        pending := erasePending opId cfg.pending } : Cfg (alg2Alg hk hf hn))
        log.writes wTs' wLock' c0 (log.writes[wIdx]).iv.startCfg)
    (hreadyD : ∀ v0, st'.phase = .readyRead v0 → ∃ rIdx : Fin log.reads.length,
      (log.reads[rIdx]).client = c0 ∧ (log.reads[rIdx]).iv.endCfg = none ∧
      ∀ idx : Fin log.writes.length, ∀ e, (log.writes[idx]).iv.endCfg = some e →
        e < (log.reads[rIdx]).iv.startCfg → wTs' idx ≤ st'.bestTs)
    (hbestP : ValSource log.writes wTs' st'.bestTs st'.bestVal)
    (hvsLift : ∀ {ts v}, ValSource log.writes wTs ts v → ValSource log.writes wTs' ts v) :
    Alg2SafetyInv ({ cfg with
      clientState := Function.update cfg.clientState c0 st',
      pending := erasePending opId cfg.pending } : Cfg (alg2Alg hk hf hn))
      { stepIdx := log.stepIdx + 1, writes := log.writes, reads := log.reads, maxContention := mc }
      wTs' wLock' := by
  let cfg' : Cfg (alg2Alg hk hf hn) := { cfg with
    clientState := Function.update cfg.clientState c0 st',
    pending := erasePending opId cfg.pending }
  have hlockEr : ∀ {b ts'}, LockedAt cfg b ts' → LockedAt cfg' b ts' :=
    fun hl => lockedAt_of_mem_pending_sub (cfg := cfg) rfl (fun q hq _ _ _ => hpSub q hq) hl
  refine ⟨hwAct,
    (fun idx hcomp => (hwCompEq idx hcomp).1 ▸ hsaf.hwCompPos idx hcomp),
    hwMn,
    (fun idx hcomp =>
      let ⟨h1, h2, h3⟩ := hsaf.hwCompLock idx hcomp
      let hEq := hwCompEq idx hcomp
      ⟨hEq.2 ▸ h1, hEq.2 ▸ h2, fun b hb => hEq.1 ▸ hlockEr (h3 b (hEq.2 ▸ hb))⟩),
    ?_, ?_, ?_, ?_,
    (fun b => hvsLift (hsaf.hmemSrc b)),
    (fun q hq u hu => hvsLift (hsaf.hpendWriteSrc q (hpSub q hq) u hu)),
    (fun q hq u hu => hvsLift (hsaf.hpendReadSrc q (hpSub q hq) u hu)),
    ?_, ?_⟩
  · intro c v0 hph0; dsimp only [cfg'] at hph0 ⊢; by_cases hc : c = c0
    · rw [hc, Function.update_self] at hph0 ⊢; exact hreadyV v0 hph0
    · rw [Function.update_of_ne hc] at hph0 ⊢; exact hsaf.hreadyVal c v0 hph0
  · intro c rIdx hrc hrn hph0; dsimp only [cfg'] at hph0; by_cases hc : c = c0
    · rw [hc, Function.update_self] at hph0; exact hc ▸ hreadDomP rIdx (hc ▸ hrc) hrn hph0
    · rw [Function.update_of_ne hc] at hph0
      exact scanDomAt_update_ne (hsaf.hreadScanDom c rIdx hrc hrn hph0) hc rfl
        (fun q hq _ => hpSub q hq) (fun idx _ he _ =>
          let hEq := hwCompEq idx (Option.isSome_iff_exists.2 ⟨_, he⟩); ⟨idx, he, hEq.1, hEq.2⟩)
  · intro wIdx v0 hwn hph0; dsimp only [cfg'] at hph0
    by_cases hc : Client.writer (log.writes[wIdx]).writer = c0
    · rw [hc, Function.update_self] at hph0; exact hc ▸ hwriteDomP wIdx v0 hc hwn hph0
    · rw [Function.update_of_ne hc] at hph0
      exact scanDomAt_update_ne (hsaf.hwriteScanDom wIdx v0 hwn hph0) hc rfl
        (fun q hq _ => hpSub q hq) (fun idx _ he _ =>
          let hEq := hwCompEq idx (Option.isSome_iff_exists.2 ⟨_, he⟩); ⟨idx, he, hEq.1, hEq.2⟩)
  · intro c v0 hph0; dsimp only [cfg'] at hph0 ⊢; by_cases hc : c = c0
    · rw [hc, Function.update_self] at hph0 ⊢; exact hreadyD v0 hph0
    · rw [Function.update_of_ne hc] at hph0 ⊢
      obtain ⟨rIdx, h1, h2, hdom⟩ := hsaf.hreadyDom c v0 hph0
      exact ⟨rIdx, h1, h2, fun idx e he hltS =>
        (hwCompEq idx (Option.isSome_iff_exists.2 ⟨e, he⟩)).1 ▸ hdom idx e he hltS⟩
  · intro c; dsimp only [cfg']; by_cases hc : c = c0
    · rw [hc, Function.update_self]; exact hbestP
    · rw [Function.update_of_ne hc]; exact hvsLift (hsaf.hbestSrc c)
  · intro rd hrd v0 e hv he; obtain ⟨rTs, hpre, hsrc⟩ := hsaf.hreadsSpec rd hrd v0 e hv he
    refine ⟨rTs, fun idx hp => ?_, ?_⟩
    · have hcomp : (log.writes[idx]).iv.endCfg.isSome := by
        rcases hp with ⟨e', he', _⟩; exact Option.isSome_iff_exists.2 ⟨e', he'⟩
      exact (hwCompEq idx hcomp).1 ▸ hpre idx hp
    · rcases hsrc with ⟨rfl, rfl⟩ | ⟨idx₀, hpos, hts, hv0, hnp⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · by_cases hEq : wTs' idx₀ = wTs idx₀
        · exact Or.inr ⟨idx₀, hEq ▸ hpos, hEq ▸ hts, hv0, hnp⟩
        · exact absurd (hwZero idx₀ hEq) (Nat.ne_of_gt hpos)

/-- Frame helper for `respond` steps preserving `(writes, reads, wTs, wLock)`. -/
private theorem alg2SafetyInv_respond_sameLog {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f}
    {hn : 2 * f + 1 ≤ n} {cfg : Cfg (alg2Alg hk hf hn)} {opId : OpId k} {c0 : Client k}
    {st' : Alg2State k f n} {log : HLLog k (Fin (k + 1))} {mc : ℕ}
    {wTs : Fin log.writes.length → ℕ} {wLock : Fin log.writes.length → Finset (Alg2Reg k f n)}
    (hsaf : Alg2SafetyInv cfg log wTs wLock) (hpSub : ∀ q ∈ erasePending opId cfg.pending, q ∈ cfg.pending)
    (hwAct : ∀ idx : Fin log.writes.length, (log.writes[idx]).iv.endCfg = none →
      ActiveWriteInv ({ cfg with
        clientState := Function.update cfg.clientState c0 st',
        pending := erasePending opId cfg.pending } : Cfg (alg2Alg hk hf hn)) log.writes[idx] (wTs idx) (wLock idx))
    (hreadyV : ∀ v0, st'.phase = .readyRead v0 → v0 = st'.bestVal)
    (hreadDomP : ∀ rIdx : Fin log.reads.length, (log.reads[rIdx]).client = c0 →
      (log.reads[rIdx]).iv.endCfg = none → st'.phase = .readCollect → ScanDomAt ({ cfg with
        clientState := Function.update cfg.clientState c0 st',
        pending := erasePending opId cfg.pending } : Cfg (alg2Alg hk hf hn))
        log.writes wTs wLock c0 (log.reads[rIdx]).iv.startCfg)
    (hwriteDomP : ∀ (wIdx : Fin log.writes.length) (v0 : Fin (k + 1)),
      Client.writer (log.writes[wIdx]).writer = c0 → (log.writes[wIdx]).iv.endCfg = none →
      st'.phase = .writeCollect v0 → ScanDomAt ({ cfg with
        clientState := Function.update cfg.clientState c0 st',
        pending := erasePending opId cfg.pending } : Cfg (alg2Alg hk hf hn))
        log.writes wTs wLock c0 (log.writes[wIdx]).iv.startCfg)
    (hreadyD : ∀ v0, st'.phase = .readyRead v0 → ∃ rIdx : Fin log.reads.length,
      (log.reads[rIdx]).client = c0 ∧ (log.reads[rIdx]).iv.endCfg = none ∧
      ∀ idx : Fin log.writes.length, ∀ e, (log.writes[idx]).iv.endCfg = some e →
        e < (log.reads[rIdx]).iv.startCfg → wTs idx ≤ st'.bestTs)
    (hbestP : ValSource log.writes wTs st'.bestTs st'.bestVal) :
    Alg2SafetyInv ({ cfg with
      clientState := Function.update cfg.clientState c0 st', pending := erasePending opId cfg.pending } :
      Cfg (alg2Alg hk hf hn))
      { stepIdx := log.stepIdx + 1, writes := log.writes, reads := log.reads, maxContention := mc } wTs wLock :=
  alg2SafetyInv_respond_gen hsaf hpSub hwAct hsaf.hwMono (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ h => False.elim (h rfl)) hreadyV hreadDomP hwriteDomP hreadyD hbestP id

/-- Helper: `ScanDomAt` step on non-quorum read-response recording `scanAcked := insert p.reg ...`. -/
private theorem scanDomAt_respond_ack {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f} {hn : 2 * f + 1 ≤ n}
    {cfg : Cfg (alg2Alg hk hf hn)} {opId : OpId k} {p : PendingOp k (Alg2Reg k f n) (ℕ × Fin (k + 1))}
    {st' : Alg2State k f n} {writes : List (HLWriteOp k (Fin (k + 1)))} {wTs : Fin writes.length → ℕ}
    {wLock : Fin writes.length → Finset (Alg2Reg k f n)} {tStart ts : ℕ} {v : Fin (k + 1)}
    (hbase : ScanDomAt cfg writes wTs wLock p.id.1 tStart) (hpMem : p ∈ cfg.pending)
    (hpSub : ∀ q ∈ erasePending opId cfg.pending, q ∈ cfg.pending)
    (hpDiff : p.reg ∈ (cfg.clientState p.id.1).scanSent \ (cfg.clientState p.id.1).scanAcked)
    (hout : p.linOutcome = some (.readVal (ts, v)))
    (hsa : st'.scanAcked = insert p.reg (cfg.clientState p.id.1).scanAcked)
    (hss : st'.scanSent = (cfg.clientState p.id.1).scanSent)
    (hbTs : (cfg.clientState p.id.1).bestTs ≤ st'.bestTs ∧ ts ≤ st'.bestTs) :
    ScanDomAt ({ cfg with
      clientState := Function.update cfg.clientState p.id.1 st', pending := erasePending opId cfg.pending } :
      Cfg (alg2Alg hk hf hn)) writes wTs wLock p.id.1 tStart := by
  intro idx e he hltS; have hs := hbase idx e he hltS
  dsimp only [ScanDomAt]; rw [Function.update_self, hsa, hss]
  refine ⟨fun b hb hlk => ?_, fun q hq hqc hqs u0 v0 ho hlk => ?_⟩
  · rcases Finset.mem_insert.1 hb with rfl | hbOld
    · exact le_trans (hs.2 p hpMem rfl hpDiff ts v hout hlk) hbTs.2
    · exact le_trans (hs.1 b hbOld hlk) hbTs.1
  · rcases Finset.mem_sdiff.1 hqs with ⟨hsq, hna⟩; exact hs.2 q (hpSub q hq) hqc
      (Finset.mem_sdiff.2 ⟨hsq, fun h => hna (Finset.mem_insert_of_mem h)⟩) u0 v0 ho hlk

/-- Helper: `Alg2SafetyInv` frame when a `respond` step erases `opId` from `pending`, leaves
`writes`/`reads`/`mem`/`scan*`/`best*`/`write*` untouched, and only shrinks `oldWriteInFlight`. -/
private theorem alg2SafetyInv_respond_frame {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f}
    {hn : 2 * f + 1 ≤ n} {cfg : Cfg (alg2Alg hk hf hn)} {opId : OpId k}
    {c0 : Client k} {st' : Alg2State k f n} {log : HLLog k (Fin (k + 1))} {mc : ℕ}
    {wTs : Fin log.writes.length → ℕ} {wLock : Fin log.writes.length → Finset (Alg2Reg k f n)}
    (hsaf : Alg2SafetyInv cfg log wTs wLock) (hph : st'.phase = (cfg.clientState c0).phase)
    (hss : st'.scanSent = (cfg.clientState c0).scanSent) (hsa : st'.scanAcked = (cfg.clientState c0).scanAcked)
    (hbt : st'.bestTs = (cfg.clientState c0).bestTs) (hbv : st'.bestVal = (cfg.clientState c0).bestVal)
    (how : st'.oldWriteInFlight ⊆ (cfg.clientState c0).oldWriteInFlight)
    (hwsf : st'.writeSent = (cfg.clientState c0).writeSent) (hwaf : st'.writeAcked = (cfg.clientState c0).writeAcked)
    (hpSub : ∀ q ∈ erasePending opId cfg.pending, q ∈ cfg.pending) :
    Alg2SafetyInv ({ cfg with
      clientState := Function.update cfg.clientState c0 st',
      pending := erasePending opId cfg.pending } : Cfg (alg2Alg hk hf hn))
      { stepIdx := log.stepIdx + 1, writes := log.writes, reads := log.reads, maxContention := mc } wTs wLock := by
  refine alg2SafetyInv_respond_sameLog hsaf hpSub
    (fun idx hn0 => activeWriteInv_respond_unchanged (hsaf.hwActivePhase idx hn0) hph hwsf hwaf how hpSub)
    (fun v0 h => hbv ▸ hsaf.hreadyVal c0 v0 (hph ▸ h))
    (fun rIdx hrc hrn hph0 => scanDomAt_frame (hsaf.hreadScanDom c0 rIdx hrc hrn (hph ▸ hph0))
      (by dsimp only; rw [Function.update_self, hsa]) (by dsimp only; rw [Function.update_self, hss])
      (by dsimp only; rw [Function.update_self, hbt]) (fun q hq _ => hpSub q hq)
      (fun idx _ he _ => ⟨idx, he, rfl, rfl⟩))
    (fun wIdx v0 hwc hwn hph0 => hwc ▸ scanDomAt_frame (hsaf.hwriteScanDom wIdx v0 hwn (hwc ▸ hph ▸ hph0))
      (by dsimp only; rw [hwc, Function.update_self, hsa]) (by dsimp only; rw [hwc, Function.update_self, hss])
      (by dsimp only; rw [hwc, Function.update_self, hbt])
      (fun q hq _ => hpSub q hq) (fun idx _ he _ => ⟨idx, he, rfl, rfl⟩))
    (fun v0 h => hbt ▸ hsaf.hreadyDom c0 v0 (hph ▸ h)) (hbt ▸ hbv ▸ hsaf.hbestSrc c0)

/-- Helper: `Alg2SafetyInv` preservation across `respond` steps. -/
private theorem step_respond_alg2SafetyInv {k f n : ℕ} {hk : 1 ≤ k} {hf : 1 ≤ f}
    {hn : 2 * f + 1 ≤ n} {tr : List (StepAct k (Fin n) (Fin (k + 1)))}
    {cfg cfg' : Cfg (alg2Alg hk hf hn)} {opId : OpId k}
    {wTs : Fin (extractHLLog (alg2Alg hk hf hn) tr).writes.length → ℕ}
    {wLock : Fin (extractHLLog (alg2Alg hk hf hn) tr).writes.length → Finset (Alg2Reg k f n)}
    (hrun : ValidRun (alg2Alg hk hf hn) tr cfg)
    (hws : WriteSequential (alg2Alg hk hf hn) tr)
    (hstep : stepCfg (alg2Alg hk hf hn) cfg (.respond opId) = some cfg')
    (hsaf : Alg2SafetyInv cfg (extractHLLog (alg2Alg hk hf hn) tr) wTs wLock) :
    ∃ (wTs' : Fin (stepHLLog (alg2Alg hk hf hn) cfg (extractHLLog (alg2Alg hk hf hn) tr)
        (.respond opId)).writes.length → ℕ)
      (wLock' : Fin (stepHLLog (alg2Alg hk hf hn) cfg (extractHLLog (alg2Alg hk hf hn) tr)
        (.respond opId)).writes.length → Finset (Alg2Reg k f n)),
      Alg2SafetyInv cfg' (stepHLLog (alg2Alg hk hf hn) cfg (extractHLLog (alg2Alg hk hf hn) tr)
        (.respond opId)) wTs' wLock' := by
  have hinv := validRun_alg2StructInv hk hf hn hrun; have hwf := validRun_hlLogWellFormed hrun
  simp only [stepCfg] at hstep; cases hfM : cfg.pending.find? (fun p => decide (p.id = opId)) with
  | none => simp [hfM] at hstep
  | some p =>
    simp only [hfM] at hstep; cases hout : p.linOutcome with
    | none => simp [hout] at hstep
    | some out =>
      simp only [hout] at hstep; split_ifs at hstep; cases hstep
      dsimp only [stepHLLog]
      have hpMem := List.mem_of_find?_eq_some hfM; have hpId : p.id = opId := by simpa using List.find?_some hfM
      have hmemEr := fun q => mem_erasePending_iff (opId := opId) hinv.hpwf.1 q
      have hpSub : ∀ q ∈ erasePending opId cfg.pending, q ∈ cfg.pending := fun q hq => ((hmemEr q).1 hq).1
      have hpSubC : ∀ {c'}, ∀ q ∈ erasePending opId cfg.pending, q.id.1 = c' → q ∈ cfg.pending :=
        fun q hq _ => hpSub q hq
      have hlockEr : ∀ {st' : Alg2State k f n} {b ts'}, LockedAt cfg b ts' →
          LockedAt ({ cfg with
            clientState := Function.update cfg.clientState p.id.1 st',
            pending := erasePending opId cfg.pending } : Cfg (alg2Alg hk hf hn)) b ts' :=
        fun hl => lockedAt_of_mem_pending_sub (cfg := cfg) rfl (fun q hq _ _ _ => hpSub q hq) hl
      have hi := hinv.hclient p.id.1
      rcases hinv.hkind p hpMem out hout with ⟨⟨ts, v⟩, hpOp, rfl⟩ | ⟨hpWr, rfl⟩
      · have hpRead := hi.hpendReadMem p hpMem rfl hpOp
        by_cases hold : p.reg ∈ (cfg.clientState p.id.1).oldReadInFlight
        · have hst : (alg2Alg hk hf hn).onRespond p.id.1 (cfg.clientState p.id.1) p.reg (.readVal (ts, v)) =
              { cfg.clientState p.id.1 with
                oldReadInFlight := (cfg.clientState p.id.1).oldReadInFlight.erase p.reg } := by
            rw [show (alg2Alg hk hf hn).onRespond = alg2OnRespond hf hn from rfl]; dsimp only [alg2OnRespond]
            exact ite_eq_left_iff.2 (fun h => absurd hold h)
          rw [hst]; exact ⟨wTs, wLock, alg2SafetyInv_respond_frame hsaf rfl rfl rfl rfl rfl
            Finset.Subset.rfl rfl rfl hpSub⟩
        · have hbDiff := (Finset.mem_union.1 hpRead).resolve_left hold
          have hph : (cfg.clientState p.id.1).phase = .readCollect ∨
              ∃ w, (cfg.clientState p.id.1).phase = .writeCollect w := by
            by_contra hnot; push Not at hnot; have hcl := hi.hreadCleared hnot; rw [hcl.1] at hbDiff; simp at hbDiff
          let ack' := insert p.reg (cfg.clientState p.id.1).scanAcked
          let bestTs' := if (cfg.clientState p.id.1).bestTs < ts then ts else (cfg.clientState p.id.1).bestTs
          let bestVal' := if (cfg.clientState p.id.1).bestTs < ts then v else (cfg.clientState p.id.1).bestVal
          have hbest'Src : ValSource (extractHLLog (alg2Alg hk hf hn) tr).writes wTs bestTs' bestVal' := by
            dsimp only [bestTs', bestVal']; split_ifs
            · exact hsaf.hpendReadSrc p hpMem (ts, v) hout
            · exact hsaf.hbestSrc p.id.1
          by_cases hdone : n - f ≤ (readAckedServers hf hn ack').card
          · rcases hph with hphR | ⟨w, hphW⟩
            · have hst : (alg2Alg hk hf hn).onRespond p.id.1 (cfg.clientState p.id.1) p.reg (.readVal (ts, v)) =
                  { cfg.clientState p.id.1 with
                    phase := .readyRead bestVal',
                    oldReadInFlight := (cfg.clientState p.id.1).oldReadInFlight ∪
                      ((cfg.clientState p.id.1).scanSent \ ack'),
                    scanSent := ∅, scanAcked := ∅, bestTs := bestTs', bestVal := bestVal' } := by
                rw [show (alg2Alg hk hf hn).onRespond = alg2OnRespond hf hn from rfl, alg2OnRespond,
                  ite_eq_right_iff.2 (fun h => absurd h hold), hphR]
                exact ite_eq_left_iff.2 (fun h => absurd (decide_eq_true hdone) h)
              have hactR : cfg.activeOp p.id.1 = some .read := hi.hphaseAct.2.1.1 (Or.inl hphR)
              obtain ⟨rIdxP, hrPC, hrPN, _⟩ := (hwf.hreadActive p.id.1).1 hactR
              have hdomP := scan_quorum_dominates (hsaf.hreadScanDom p.id.1 rIdxP hrPC hrPN hphR)
                hsaf.hwCompLock hpMem rfl hbDiff hout hdone
              rw [hst]
              refine ⟨wTs, wLock, alg2SafetyInv_respond_sameLog hsaf hpSub (fun idx hn0 => ?_)
                (fun _ h => by cases h; rfl) (fun _ _ _ h => by cases h)
                (fun _ _ _ _ h => by cases h) (fun _ _ => ⟨rIdxP, hrPC, hrPN, hdomP⟩) hbest'Src⟩
              by_cases hc : Client.writer (extractHLLog (alg2Alg hk hf hn) tr).writes[idx].writer = p.id.1
              · have hact := hsaf.hwActivePhase idx hn0; unfold ActiveWriteInv at hact; dsimp only at hact
                rw [hc, hphR] at hact; exact False.elim hact
              · exact activeWriteInv_update_ne (hsaf.hwActivePhase idx hn0) hc rfl (fun _ => rfl)
                  Finset.Subset.rfl hpSubC (fun _ _ => hlockEr)
            · let st' : Alg2State k f n :=
                { cfg.clientState p.id.1 with
                  phase := .writing (bestTs' + 1) w,
                  oldReadInFlight := (cfg.clientState p.id.1).oldReadInFlight ∪
                    ((cfg.clientState p.id.1).scanSent \ ack'),
                  scanSent := ∅, scanAcked := ∅, bestTs := bestTs', bestVal := bestVal',
                  writeSent := ∅, writeAcked := ∅ }
              have hst : (alg2Alg hk hf hn).onRespond p.id.1 (cfg.clientState p.id.1) p.reg
                  (.readVal (ts, v)) = st' := by
                rw [show (alg2Alg hk hf hn).onRespond = alg2OnRespond hf hn from rfl]; dsimp only [alg2OnRespond]
                rw [ite_eq_right_iff.2 (fun h => absurd h hold), hphW]; dsimp only
                rw [ite_eq_left_iff.2 (fun h => absurd (decide_eq_true hdone) h)]
              obtain ⟨i0, hiEq, hact0⟩ := hi.hphaseAct.2.2.1 w hphW
              obtain ⟨idxA, hwA, hvA, hnA, _⟩ := (hwf.hwriteActive i0).1 w (hiEq ▸ hact0)
              have hactA := hsaf.hwActivePhase idxA hnA; unfold ActiveWriteInv at hactA
              dsimp only at hactA; rw [hwA, ← hiEq, hphW] at hactA
              have hdomA := scan_quorum_dominates (hsaf.hwriteScanDom idxA w hnA (by rw [hwA, ← hiEq]; exact hphW))
                hsaf.hwCompLock hpMem (by rw [hwA, ← hiEq]) (by rw [hwA, ← hiEq]; exact hbDiff) hout
                (by rw [hwA, ← hiEq]; exact hdone)
              let wTs' := Function.update wTs idxA (bestTs' + 1)
              have hvsUpd : ∀ {ts' v'}, ValSource (extractHLLog (alg2Alg hk hf hn) tr).writes wTs ts' v' →
                  ValSource (extractHLLog (alg2Alg hk hf hn) tr).writes wTs' ts' v' :=
                fun h => valSource_update_active hactA.2 h
              rw [hst]
              refine ⟨wTs', wLock, alg2SafetyInv_respond_gen (st' := st') hsaf hpSub (fun idx hn0 => by
                  have hidxEq : idx = idxA := isWriteSequentialLog_unique_incomplete hws hn0 hnA
                  subst hidxEq; unfold ActiveWriteInv; dsimp only [wTs']
                  rw [hwA, ← hiEq, Function.update_self, Function.update_self]
                  exact ⟨hactA.1, rfl, Nat.succ_pos _, alg2DirtyRegs hf hn cfg i0,
                    alg2DirtyRegs_subset_bucket hinv i0, alg2_lemma7_dirty_card_le hinv i0,
                    dirty_subset_update_cs Finset.Subset.rfl,
                    fun q _ _ _ hqs => by simp [st'] at hqs, fun b hb => by simp [st'] at hb⟩)
                (fun idx₁ idx₂ hlt12 hpos2 => by
                  by_cases h2 : idx₂ = idxA
                  · have h1ne : idx₁ ≠ idx₂ := fun h => by rw [h] at hlt12; exact Nat.lt_irrefl _ hlt12
                    dsimp only [wTs']; rw [Function.update_of_ne (h2 ▸ h1ne), h2, Function.update_self]
                    rcases hws idx₁.val idxA.val (h2 ▸ hlt12) idxA.isLt with ⟨e, he, hltS⟩
                    have hltD := hdomA idx₁ e he (by simpa [hwA, ← hiEq] using hltS); rw [hwA, ← hiEq] at hltD
                    exact ⟨hsaf.hwCompPos idx₁ (Option.isSome_iff_exists.2 ⟨e, he⟩), by omega⟩
                  · have h1ne : idx₁ ≠ idxA := fun h => by
                      subst h; have hlt2 := idx₂.isLt; have := isWriteSequentialLog_last_incomplete hws hnA; omega
                    dsimp only [wTs'] at hpos2 ⊢; rw [Function.update_of_ne h1ne, Function.update_of_ne h2]
                    exact hsaf.hwMono idx₁ idx₂ hlt12 (by rw [Function.update_of_ne h2] at hpos2; exact hpos2))
                (fun idx hcomp => ⟨Function.update_of_ne (fun h => by rw [h, hnA] at hcomp; cases hcomp) _ wTs, rfl⟩)
                (fun idx hne => (by by_contra h; exact hne (Function.update_of_ne h _ wTs) : idx = idxA) ▸ hactA.2)
                (fun _ h => by cases h) (fun _ _ _ h => by cases h)
                (fun _ _ _ _ h => by cases h) (fun _ h => by cases h) (hvsUpd hbest'Src) hvsUpd⟩
          · have hst : (alg2Alg hk hf hn).onRespond p.id.1 (cfg.clientState p.id.1) p.reg (.readVal (ts, v)) =
                { cfg.clientState p.id.1 with scanAcked := ack', bestTs := bestTs', bestVal := bestVal' } := by
              rw [show (alg2Alg hk hf hn).onRespond = alg2OnRespond hf hn from rfl]; dsimp only [alg2OnRespond]
              rw [ite_eq_right_iff.2 (fun h => absurd h hold)]
              rcases hph with hphR | ⟨w, hphW⟩
              · rw [hphR]; dsimp only; exact ite_eq_right_iff.2 (fun h => absurd (of_decide_eq_true h) hdone)
              · rw [hphW]; dsimp only; exact ite_eq_right_iff.2 (fun h => absurd (of_decide_eq_true h) hdone)
            rw [hst]
            have hnotReady : ∀ v0, (cfg.clientState p.id.1).phase ≠ .readyRead v0 := fun _ h => by
              rcases hph with h0 | ⟨_, h0⟩ <;> simp [h0] at h
            have htsLe : (cfg.clientState p.id.1).bestTs ≤ bestTs' ∧ ts ≤ bestTs' := by
              dsimp only [bestTs']; split_ifs <;> omega
            refine ⟨wTs, wLock, alg2SafetyInv_respond_sameLog hsaf hpSub
              (fun idx hn0 => activeWriteInv_respond_unchanged (hsaf.hwActivePhase idx hn0)
                rfl rfl rfl Finset.Subset.rfl hpSub)
              (fun _ h => False.elim (hnotReady _ h))
              (fun rIdx hrc hrn hph0 => scanDomAt_respond_ack (hsaf.hreadScanDom p.id.1 rIdx hrc hrn hph0)
                hpMem hpSub hbDiff hout rfl rfl htsLe)
              (fun wIdx v0 hwc hwn hph0 => scanDomAt_respond_ack
                (hwc ▸ hsaf.hwriteScanDom wIdx v0 hwn (hwc ▸ hph0)) hpMem hpSub hbDiff hout rfl rfl htsLe)
              (fun _ h => False.elim (hnotReady _ h)) hbest'Src⟩
      · have hpWrite := hi.hpendWriteMem p hpMem rfl hpWr
        by_cases hold : p.reg ∈ (cfg.clientState p.id.1).oldWriteInFlight
        · have hst : (alg2Alg hk hf hn).onRespond p.id.1 (cfg.clientState p.id.1) p.reg .writeAck =
              { cfg.clientState p.id.1 with
                oldWriteInFlight := (cfg.clientState p.id.1).oldWriteInFlight.erase p.reg } := by
            rw [show (alg2Alg hk hf hn).onRespond = alg2OnRespond hf hn from rfl]
            dsimp only [alg2OnRespond]; exact ite_eq_left_iff.2 (fun h => absurd hold h)
          rw [hst]; exact ⟨wTs, wLock, alg2SafetyInv_respond_frame hsaf rfl rfl rfl rfl rfl
            (Finset.erase_subset _ _) rfl rfl hpSub⟩
        · have hbDiff := (Finset.mem_union.1 hpWrite).resolve_left hold
          have hbSent := (Finset.mem_sdiff.1 hbDiff).1
          have hwEx : ∃ i, p.id.1 = .writer i := by
            by_contra hnot; push Not at hnot
            have hwr := hi.hwriteReader hnot; rw [hwr.2.1] at hbSent; simp at hbSent
          obtain ⟨i0, hiEq⟩ := hwEx; have hww := hi.hwriteWriter i0 hiEq
          have hphW : ∃ ts w, (cfg.clientState p.id.1).phase = .writing ts w := by
            by_contra hnot; push Not at hnot
            have hc0 := hww.2.2.2.2.2.2 hnot; rw [hc0.1] at hbSent; simp at hbSent
          obtain ⟨ts, w, hphW⟩ := hphW; obtain ⟨i1, hi1, hact1⟩ := hi.hphaseAct.2.2.2.1 ts w hphW
          have hi10 : i1 = i0 := by cases (hiEq.symm.trans hi1); rfl
          subst hi10; obtain ⟨idxA, hwA, hvA, hnA, _⟩ := (hwf.hwriteActive i1).1 w (hiEq ▸ hact1)
          have hactA := hsaf.hwActivePhase idxA hnA; unfold ActiveWriteInv at hactA
          dsimp only at hactA; rw [hwA, ← hiEq, hphW] at hactA
          obtain ⟨hwEq', htsA, hposA, bad, hbsub, hbc, hdsub, hpwrA, hlaA⟩ := hactA
          let j := alg2BucketOf hf hn i1; let ack' := insert p.reg (cfg.clientState p.id.1).writeAcked
          have hpregLock : ∀ st', p.reg ∉ bad → LockedAt ({ cfg with
              clientState := Function.update cfg.clientState p.id.1 st',
              pending := erasePending opId cfg.pending } : Cfg (alg2Alg hk hf hn)) p.reg ts := by
            intro st' hnb; obtain ⟨u, _, hu1, hmemU⟩ := hpwrA p hpMem rfl hpWr hbDiff
            have hnotD : p.reg ∉ alg2DirtyRegs hf hn cfg i1 := fun hd => hnb (hdsub hd)
            refine ⟨hu1 ▸ hmemU hnb (by rw [hout]; rfl), fun q hq hrg u' hu' => ?_⟩
            have hq0 := hpSub q hq; have hqne := ((hmemEr q).1 hq).2
            have hqc := alg2_lemma6_no_other_pending_writes hrun hws hnA
              (by rw [hwA]; exact hww.2.2.1 hbSent) (by rw [hwA]; exact hnotD) q hq0 hrg (by rw [hu']; rfl)
            have hqp := hi.hpendWriteUniq q hq0 p hpMem
              (hqc.trans (by rw [hwA, ← hiEq])) rfl hrg (by rw [hu']; rfl) hpWr
            exact False.elim (hqne (by rw [hqp, hpId]))
          have hold' : p.reg ∉ (cfg.clientState (.writer i1)).oldWriteInFlight := hiEq ▸ hold
          have hphW' : (cfg.clientState (.writer i1)).phase = .writing ts w := hiEq ▸ hphW
          by_cases hdone : alg2BucketSize k f n j.val - f ≤ ack'.card
          · have hdone' : alg2BucketSize k f n (alg2BucketOf hf hn i1).val - f ≤
                (insert p.reg (cfg.clientState (.writer i1)).writeAcked).card := by
              dsimp only [j, ack'] at hdone; rw [← hiEq]; exact hdone
            let st' : Alg2State k f n :=
              { cfg.clientState p.id.1 with
                phase := .readyWrite,
                oldWriteInFlight := (cfg.clientState p.id.1).oldWriteInFlight ∪
                  ((cfg.clientState p.id.1).writeSent \ ack'),
                writeSent := ∅, writeAcked := ∅ }
            have hst : (alg2Alg hk hf hn).onRespond p.id.1 (cfg.clientState p.id.1) p.reg .writeAck = st' := by
              simp [alg2Alg, alg2OnRespond, hold', hiEq, hphW', hdone', ack', st']
            let Q := ack' \ bad; let wLock' := Function.update wLock idxA Q
            have hQsub : Q ⊆ alg2BucketRegs j := fun x hx => Finset.mem_insert.1
              (Finset.mem_sdiff.1 hx).1 |>.elim (fun h => h ▸ hww.2.2.1 hbSent) (fun h => hww.2.2.1 (hww.2.2.2.1 h))
            have hQcard : f + 1 ≤ Q.card := alg2_clean_quorum_card_ge hk hf hn j hdone hbc
            have hQlock : ∀ b ∈ Q, LockedAt ({ cfg with
                clientState := Function.update cfg.clientState p.id.1 st',
                pending := erasePending opId cfg.pending } : Cfg (alg2Alg hk hf hn)) b ts := by
              intro b hbQ; rcases Finset.mem_sdiff.1 hbQ with ⟨hbA, hnb⟩
              rcases Finset.mem_insert.1 hbA with rfl | hbOld
              · exact hpregLock _ hnb
              · exact hlockEr (hlaA b (Finset.mem_sdiff.2 ⟨hbOld, hnb⟩))
            rw [hst]
            refine ⟨wTs, wLock', alg2SafetyInv_respond_gen (st' := st') hsaf hpSub (fun idx hn0 => by
                have heq := isWriteSequentialLog_unique_incomplete hws hn0 hnA; subst heq
                unfold ActiveWriteInv; dsimp only [wLock']
                rw [hwA, ← hiEq, Function.update_self, Function.update_self]
                exact ⟨htsA ▸ hposA, hQsub, hQcard, htsA ▸ hQlock⟩)
              hsaf.hwMono (fun idx hcomp => ⟨rfl, Function.update_of_ne
                (fun h => by rw [h, hnA] at hcomp; cases hcomp) _ wLock⟩)
              (fun _ h => False.elim (h rfl)) (fun _ h => by cases h) (fun _ _ _ h => by cases h)
              (fun _ _ _ _ h => by cases h) (fun _ h => by cases h) (hsaf.hbestSrc p.id.1) id⟩
          · have hdone' : ¬ alg2BucketSize k f n (alg2BucketOf hf hn i1).val - f ≤
                (insert p.reg (cfg.clientState (.writer i1)).writeAcked).card := by
              dsimp only [j, ack'] at hdone; rw [← hiEq]; exact hdone
            let st' : Alg2State k f n := { cfg.clientState p.id.1 with writeAcked := ack' }
            have hst : (alg2Alg hk hf hn).onRespond p.id.1 (cfg.clientState p.id.1) p.reg .writeAck = st' := by
              simp [alg2Alg, alg2OnRespond, hold', hiEq, hphW', hdone', ack', st']
            rw [hst]
            refine ⟨wTs, wLock, alg2SafetyInv_respond_sameLog (st' := st') hsaf hpSub (fun idx hn0 => ?_)
              (fun _ h => by rw [hphW] at h; cases h) (fun _ _ _ h => by rw [hphW] at h; cases h)
              (fun _ _ _ _ hph0 => by rw [hphW] at hph0; cases hph0)
              (fun _ h => by rw [hphW] at h; cases h) (hsaf.hbestSrc p.id.1)⟩
            have heq := isWriteSequentialLog_unique_incomplete hws hn0 hnA; subst heq
            unfold ActiveWriteInv; dsimp only; rw [hwA, ← hiEq, Function.update_self]; dsimp only [st']; rw [hphW]
            refine ⟨hwEq', htsA, hposA, bad, hbsub, hbc,
              Finset.Subset.trans (dirty_subset_update_cs Finset.Subset.rfl) hdsub,
              fun q hq hqc hwr hqs => let ⟨hqS, hqNA⟩ := Finset.mem_sdiff.1 hqs
                hpwrA q (hpSub q hq) (hiEq ▸ hqc) hwr
                  (Finset.mem_sdiff.2 ⟨hqS, fun h => hqNA (Finset.mem_insert_of_mem h)⟩),
              fun b hb => let ⟨hbA, hnb⟩ := Finset.mem_sdiff.1 hb; (Finset.mem_insert.1 hbA).elim
                (fun h => h ▸ hpregLock _ (h ▸ hnb)) (fun hbOld => hlockEr (hlaA b (Finset.mem_sdiff.2 ⟨hbOld, hnb⟩)))⟩

/-- Every valid write-sequential run of `alg2Alg` satisfies `Alg2SafetyInv`. -/
private theorem validRun_alg2SafetyInv {k f n : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    {tr : List (StepAct k (Fin n) (Fin (k + 1)))} {cfg : Cfg (alg2Alg hk hf hn)}
    (hrun : ValidRun (alg2Alg hk hf hn) tr cfg) (hws : WriteSequential (alg2Alg hk hf hn) tr) :
    ∃ (wTs : Fin (extractHLLog (alg2Alg hk hf hn) tr).writes.length → ℕ)
      (wLock : Fin (extractHLLog (alg2Alg hk hf hn) tr).writes.length → Finset (Alg2Reg k f n)),
      Alg2SafetyInv cfg (extractHLLog (alg2Alg hk hf hn) tr) wTs wLock := by
  let A := alg2Alg hk hf hn
  induction tr using List.reverseRecOn generalizing cfg with
  | nil =>
    simp only [ValidRun, execTrace, Option.some.injEq] at hrun; subst hrun
    refine ⟨Fin.elim0, Fin.elim0, ⟨(fun i => Fin.elim0 i), (fun i => Fin.elim0 i),
      (fun i => Fin.elim0 i), (fun i => Fin.elim0 i),
      (fun _ _ h => (by simp [initCfg, alg2Alg, alg2InitState] at h)), (fun _ r => Fin.elim0 r),
      (fun w => Fin.elim0 w), (fun _ _ h => (by simp [initCfg, alg2Alg, alg2InitState] at h)),
      (fun _ => Or.inl ⟨rfl, rfl⟩), (fun _ h => (by cases h)), (fun _ h => (by cases h)),
      (fun _ => Or.inl ⟨rfl, rfl⟩), (fun _ h => (by cases h))⟩⟩
  | append_singleton tr' a ih =>
    obtain ⟨cfg', hrun', hstep⟩ : ∃ cfg', ValidRun A tr' cfg' ∧ stepCfg A cfg' a = some cfg := by
      unfold ValidRun at hrun; rw [execTrace_append] at hrun
      cases hex : execTrace (alg2Alg hk hf hn) (initCfg (alg2Alg hk hf hn)) tr' with
      | none => simp [hex] at hrun
      | some c0 =>
        simp only [hex] at hrun
        cases hs : stepCfg (alg2Alg hk hf hn) c0 a with
        | none => simp only [execTrace, hs] at hrun; cases hrun
        | some c1 => simp only [execTrace, hs, Option.some.injEq] at hrun; subst hrun; exact ⟨c0, hex, hs⟩
    obtain ⟨hws', hinvWrite⟩ := writeSequential_snoc_inv hrun' hstep hws
    obtain ⟨wTs', wLock', hsaf'⟩ := ih hrun' hws'
    rw [extractHLLog_snoc A hrun' hstep]
    cases a with
    | crashServer _ | crashClient _ =>
      simp only [stepCfg, Option.some.injEq] at hstep; cases hstep
      exact ⟨wTs', wLock', hsaf'.hwActivePhase, hsaf'.hwCompPos, hsaf'.hwMono, hsaf'.hwCompLock, hsaf'.hreadyVal,
        hsaf'.hreadScanDom, hsaf'.hwriteScanDom, hsaf'.hreadyDom, hsaf'.hmemSrc, hsaf'.hpendWriteSrc,
        hsaf'.hpendReadSrc, hsaf'.hbestSrc, hsaf'.hreadsSpec⟩
    | invokeWrite i v => exact step_invokeWrite_alg2SafetyInv hrun' hstep (hinvWrite i v rfl) hsaf'
    | invokeRead c0 => exact ⟨wTs', wLock', step_invokeRead_alg2SafetyInv hrun' hstep hsaf'⟩
    | trigger c0 => exact ⟨wTs', wLock', step_trigger_alg2SafetyInv hrun' hws' hstep hsaf'⟩
    | linOp opId => exact ⟨wTs', wLock', step_linOp_alg2SafetyInv hrun' hws' hstep hsaf'⟩
    | respond opId => exact step_respond_alg2SafetyInv hrun' hws' hstep hsaf'
    | returnWrite i => exact step_return_alg2SafetyInv (Or.inl ⟨i, rfl⟩) hrun' hws' hstep hws hsaf'
    | returnRead c0 => exact step_return_alg2SafetyInv (Or.inr ⟨c0, rfl⟩) hrun' hws' hstep hws hsaf'

/-- **`Lemma 8` & `Corollaries 3–4` (Bucket Quorum Locking):** In every valid write-sequential
run of `alg2Alg`, every completed write `idx` locks a clean quorum `Q ⊆ alg2BucketRegs (alg2BucketOf w.writer)`
of cardinality `≥ f + 1` at its timestamp `wTs idx`, strictly monotonic across completed writes. -/
theorem alg2_lemma8_and_corollaries3_4 {k f n : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n)
    {tr : List (StepAct k (Fin n) (Fin (k + 1)))} {cfg : Cfg (alg2Alg hk hf hn)}
    (hrun : ValidRun (alg2Alg hk hf hn) tr cfg) (hws : WriteSequential (alg2Alg hk hf hn) tr) :
    ∃ wTs : Fin (extractHLLog (alg2Alg hk hf hn) tr).writes.length → ℕ,
      (∀ idx₁ idx₂ : Fin (extractHLLog (alg2Alg hk hf hn) tr).writes.length,
        idx₁.val < idx₂.val → 0 < wTs idx₂ → 0 < wTs idx₁ ∧ wTs idx₁ < wTs idx₂) ∧
      ∀ idx : Fin (extractHLLog (alg2Alg hk hf hn) tr).writes.length,
        ((extractHLLog (alg2Alg hk hf hn) tr).writes[idx]).iv.endCfg.isSome →
        0 < wTs idx ∧ ∃ Q ⊆ alg2BucketRegs (alg2BucketOf hf hn
          ((extractHLLog (alg2Alg hk hf hn) tr).writes[idx]).writer),
          f + 1 ≤ Q.card ∧ ∀ b ∈ Q, LockedAt cfg b (wTs idx) := by
  obtain ⟨wTs, wLock, hsaf⟩ := validRun_alg2SafetyInv hk hf hn hrun hws
  exact ⟨wTs, hsaf.hwMono, fun idx hcomp => ⟨hsaf.hwCompPos idx hcomp, wLock idx, hsaf.hwCompLock idx hcomp⟩⟩

/-- **`WS-Regular` Safety of `alg2Alg` (`[ChocklerS17-E2, E7, P2-1]`):** Every complete read in
every valid write-sequential run of `alg2Alg` with `≤ f` server crashes admits a linearizable
ordering with the high-level writes. -/
theorem alg2_wsRegular {k f n : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n) :
    IsWSRegular (alg2Alg hk hf hn) f := by
  intro tr cfg hrun _ hws; dsimp only; intro rd hrd v e hv he
  obtain ⟨wTs, _, hsaf⟩ := validRun_alg2SafetyInv hk hf hn hrun hws
  obtain ⟨rTs, hpre, hsrc⟩ := hsaf.hreadsSpec rd hrd v e hv he
  exact hasReadLinearization_of_ts_spec hws wTs rTs hsaf.hwCompPos hsaf.hwMono hpre hsrc

/-- Bundled `f`-tolerant wait-free `WS-Regular` correctness of repaired `0`-indexed `Algorithm 2`. -/
theorem alg2_correct {k f n : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n) :
    IsFTolerantWSRegWF (alg2Alg hk hf hn) f :=
  ⟨alg2_wsRegular hk hf hn, alg2_waitFree hk hf hn⟩

/-- **`Theorem 3` (`Algorithm 2` Upper Bound):** For `k ≥ 1`, `f ≥ 1`, `n ≥ 2f + 1`, repaired
`0`-indexed `Algorithm 2` (`alg2Alg`) implements an `f`-tolerant wait-free `WS-Regular`
`k`-writer register using `rwUpperBound k f n = ⌈k / ⌊(n-(f+1))/f⌋⌉ * (f + 1) + k * f` atomic
MWMR base registers (`0`-BB). -/
theorem theorem3_alg2_upper_bound {k f n : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n) :
    Fintype.card (Alg2Reg k f n) = rwUpperBound k f n ∧
    (alg2Alg hk hf hn).initVal = 0 ∧
    (∀ c, (alg2Alg hk hf hn).nextAction c ((alg2Alg hk hf hn).initState c) = .idle) ∧
    IsFTolerantWSRegWF (alg2Alg hk hf hn) f :=
  ⟨card_alg2Reg hf hn, rfl, alg2Alg_initIdle hk hf hn, alg2_correct hk hf hn⟩

/-- Canonical `SafeOFInstance k f` witness built directly from `alg2Alg` at `n = 2 * f + 1`
(showing constructibility of `theorem8_non_adaptive_point_contention`'s hypothesis family). -/
def alg2_safeOFInstance {k f : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) : SafeOFInstance k f where
  S := Fin (2 * f + 1); B := Alg2Reg k f (2 * f + 1); Val := Fin (k + 1)
  RegVal := ℕ × Fin (k + 1); LState := Alg2State k f (2 * f + 1)
  instFintypeS := inferInstance; instDecEqS := inferInstance; instDecEqB := inferInstance
  alg := alg2Alg hk hf (le_refl (2 * f + 1))
  hSafe := isFTolerantWSRegWF_implies_WSSafeOF (alg2_correct hk hf (le_refl (2 * f + 1)))
  hIdle := alg2Alg_initIdle hk hf (le_refl (2 * f + 1)); vals := id; hval0 := rfl; hvalInj := Function.injective_id

/-- **Unconditional `Theorem 8` Non-Adaptive Point-Contention Impossibility (`alg2` family):**
For every `f ≥ 1`, `alg2_safeOFInstance` provides an explicit family of `(2f + 1) * k`-register
`f`-tolerant wait-free `WS-Regular` emulations (`k ≥ 1`), and NO function `M : ℕ → ℕ` can
upper-bound `allocateOnUseSpace` by `M (pointContention tr)` across all `k ≥ 1` and all runs. -/
theorem theorem8_unconditional_with_alg2 {f : ℕ} (hf : 1 ≤ f) :
    (∀ (k : ℕ) (_hk : 1 ≤ k), Fintype.card (Alg2Reg k f (2 * f + 1)) = (2 * f + 1) * k) ∧
    ¬ ∃ M : ℕ → ℕ, ∀ (k : ℕ) (hk : 1 ≤ k), let pkg := alg2_safeOFInstance hk hf
      ∀ tr cfg, @ValidRun k pkg.S pkg.B pkg.Val pkg.RegVal pkg.LState pkg.instDecEqS pkg.instDecEqB pkg.alg tr cfg →
        @allocateOnUseSpace (Client k) pkg.B pkg.instDecEqB (@runToSharedSteps k pkg.S pkg.B pkg.Val
          pkg.RegVal pkg.LState pkg.instDecEqS pkg.instDecEqB pkg.alg (initCfg pkg.alg) tr) ≤
          M (@pointContention k pkg.S pkg.B pkg.Val pkg.RegVal pkg.LState pkg.instDecEqS pkg.instDecEqB pkg.alg tr) :=
  ⟨fun k hk => by rw [card_alg2Reg hf (le_refl _), (rwBounds_tight_at_2f_plus_one k f hf).2],
   theorem8_non_adaptive_point_contention hf (fun _ hk => alg2_safeOFInstance hk hf)⟩

/-- **Chockler–Spiegelman (PODC 2017) `Table 1` Complete Tightness & `143/108` Separation:**
1. (`Theorem 1`) Every `f`-tolerant `WSSafeOF` emulation uses `≥ rwLowerBound k f n` base registers.
2. (`Theorem 3`) `alg2Alg` achieves `IsFTolerantWSRegWF` using `rwUpperBound k f n` registers, with
   `rwLowerBound k f n ≤ rwUpperBound k f n`.
3. (`Table 1` tight regimes) Equality holds at `n = 2f + 1` (`(2f+1)*k`), at `n ≥ kf + f + 1`
   (`kf + f + 1`), and whenever `f ∣ n - (f + 1)`, with universal floor `kf + f + 1`.
4. (`Table 1` non-tight gap) At `(k = 11, f = 6, n = 18)`, `108 = rwLowerBound < rwUpperBound = 143`.
5. (`Theorem 2` & `NC-16`) Wait-free `k`-writer atomic max-register lower bound `k ≤ ℓ` and `< k`
   impossibility. -/
theorem chocklerS17_table1_separation {k f n : ℕ} (hk : 1 ≤ k) (hf : 1 ≤ f) (hn : 2 * f + 1 ≤ n) :
    (∀ {S B Val RegVal LState : Type} [Fintype S] [Fintype B] [DecidableEq S] [DecidableEq B]
        (A : FaultProneAlg k S B Val RegVal LState), 2 * f + 1 ≤ Fintype.card S →
        IsFTolerantWSSafeOF A f → (∀ c, A.nextAction c (A.initState c) = .idle) →
        ∀ (vals : Fin (k + 1) → Val), vals 0 = A.initVal → Function.Injective vals →
        rwLowerBound k f (Fintype.card S) ≤ (usedRegs A).card ∧
          rwLowerBound k f (Fintype.card S) ≤ Fintype.card B) ∧
    (Fintype.card (Alg2Reg k f n) = rwUpperBound k f n ∧ IsFTolerantWSRegWF (alg2Alg hk hf hn) f) ∧
    (rwLowerBound k f n ≤ rwUpperBound k f n ∧ k * f + f + 1 ≤ rwLowerBound k f n) ∧
    (rwLowerBound k f (2 * f + 1) = (2 * f + 1) * k ∧ rwUpperBound k f (2 * f + 1) = (2 * f + 1) * k) ∧
    (k * f + f + 1 ≤ n → rwLowerBound k f n = k * f + f + 1 ∧ rwUpperBound k f n = k * f + f + 1) ∧
    (f ∣ (n - (f + 1)) → rwLowerBound k f n = rwUpperBound k f n) ∧
    (rwLowerBound 11 6 18 = 108 ∧ rwUpperBound 11 6 18 = 143 ∧ 108 < 143) ∧
    (∀ {ℓ : ℕ}, MaxRegImpl k ℓ → k ≤ ℓ) :=
  ⟨fun A hS hSafe hIdle vals h0 hinj => theorem1_rw_space_lower_bound (A := A) hk hf hS hSafe hIdle vals h0 hinj,
   ⟨card_alg2Reg hf hn, alg2_correct hk hf hn⟩,
   ⟨rwLowerBound_le_rwUpperBound k f n hk hf hn, rwLowerBound_ge_universal_floor k f n hk hf hn⟩,
   rwBounds_tight_at_2f_plus_one k f hf, fun hkf => rwBounds_tight_at_kf_plus_f_plus_one k f n hk hf hkf,
   fun hd => rwBounds_tight_when_f_dvd k f n hf hn hd, chocklerS17_gap_witness_143_108,
   fun M => theorem2_maxReg_rw_space_lower_bound hk M⟩

end PNP.ChocklerS17Algorithm2Theorem
