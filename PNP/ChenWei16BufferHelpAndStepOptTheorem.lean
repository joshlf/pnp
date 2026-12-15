/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import PNP.ChenWei16RegisterModelCore
import PNP.ChenWei16TreeCounterAndAtomicRegCore
import PNP.GM07SuccinctCellProbeCore

/-!
# Buffer-Based Step-Optimal Large SWMR Register and Lower Bound (Chen & Wei, 2016)

Formalizes Sections 5, 6, and 7 of Tian Ze Chen and Yuanhao Wei, *Step Optimal Implementations of
Large Single-Writer Registers* (OPODIS 2016, `doi:10.4230/LIPIcs.OPODIS.2016.32`; TCS 2020,
`doi:10.1016/j.tcs.2020.04.008`):

## Contents

1. **Multi-Chunk Arrays (`readarray` / `writearray`) and `[CW16-E1]` OOB Repair:**
   - Explicit `c`-chunk `k`-bit encoding/decoding (`encodeChunks`, `decodeChunks`) and
     non-atomic stability lemma (`readarray_eq_of_unwritten`).
   - Explicit negative witness (`alg3_unguarded_bitrace_oob`) showing that for `n = 3, k = 1`,
     an unguarded `readarray(A_i)` during `7 = 0111 -> 8 = 1000` MSB-first update produces
     `rversion = 15 >= 12 = 4 * n` out of bounds for `G[0..4n-1]`, repaired by guarding line 15
     with `if rversion < 4 * n`.
2. **Algorithm 3 (`4n`-Buffer Round-Robin Helping, `Lemmas 2–10`, `Theorem 11`):**
   - Complete step-indexed formalization of `Write` (lines 1–16 with `[CW16-E1]` guard) and
     `Read_i` (lines 1–15), wait-free modulo-`4n` counter `V`, `alg3AnnChunks n k` announcement
     width (`⌈⌈log₂(4n)⌉ / k⌉`, `[CW16-E3]`), and repaired `FM_i = 1` condition at `C(R, 13)`
     (`alg3_lemma3`, `[CW16-E2]`).
   - Formalized proofs of `alg3_lemma2` through `alg3_lemma10`, linearizability `alg3_isAtomic`
     (`Theorem 11`), `O(⌈l / k⌉ + ⌈(log₂ n) / k⌉)` step complexity, and `O(n * ⌈l / k⌉ + n *
     ⌈(log₂ n) / k⌉)` space complexity.
3. **Combined Step-Optimal Register (`Section 7`):**
   - Dispatches Algorithm 2 (`2^(2l) ≤ n`) and Algorithm 3 (`n < 2^(2l)`) to achieve
     `O(⌈l / k⌉)` step complexity and `O(n * ⌈l / k⌉)` space complexity for all `n, k, l ≥ 1`.
4. **Step Lower Bound (`Theorem 12`, `Section 6`, pure `ℕ`):**
   - Connects regular `1R1W` `l`-bit register readers to `GM07` `CellProbeTree` over `D ≤ α * t`
     `k`-bit base registers (`t = l / k`, with `t = l` at `k = 1`), builds an injective
     `BoundedDiffVec` encoding `w ↦ E(w)` (`2^l ≤ ∑_{j ≤ u} C(αt, j) (2^k - 1)^j`), proves pure-`ℕ`
     binomial product (`C(D, j) ≤ C(D, u) C(u, j)`) and Stirling (`u^u ≤ 3^u * u!`) bounds, and
     derives `t ≤ (2 * Nat.clog 2 (3 * α) + 5) * u` (`u = Ω((l / k) / log α)`), plus read lower
     bound `⌈l / k⌉ ≤ r` and `NC-03` (`C(10, 5) = 252 > 10 = C(10, 9)`).
-/

namespace PNP.ChenWei16BufferHelpAndStepOptTheorem

open PNP.ChenWei16RegisterModelCore
open PNP.ChenWei16TreeCounterAndAtomicRegCore
open PNP.GM07SuccinctCellProbeCore

/-! ## Section 1: Multi-Chunk Array Operations (`readarray` / `writearray`) and `[CW16-E1]` -/

/-- MSB-first `c`-chunk `k`-bit encoding of `x : ℕ`: chunk `j : Fin c` stores the `k`-bit digit
at weight `2 ^ (k * (c - 1 - j.1))`. -/
def encodeChunks (c k x : ℕ) : Fin c → Fin (2 ^ k) :=
  fun j => ⟨(x / 2 ^ (k * (c - 1 - j.1))) % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- Decodes a `c`-chunk `k`-bit array `f : Fin c → Fin (2 ^ k)` back to a natural number
MSB-first: `∑ j : Fin c, (f j).1 * 2 ^ (k * (c - 1 - j.1))`. -/
def decodeChunks (c k : ℕ) (f : Fin c → Fin (2 ^ k)) : ℕ :=
  ∑ j : Fin c, (f j).1 * 2 ^ (k * (c - 1 - j.1))

-- Helper: shifting out high bits beyond `2 ^ (k * c)` preserves all lower `k`-bit chunks.
private theorem encodeChunks_succ_tail (c k x : ℕ) (j : Fin c) :
    (x / 2 ^ (k * (c - 1 - j.1))) % 2 ^ k =
      ((x % 2 ^ (k * c)) / 2 ^ (k * (c - 1 - j.1))) % 2 ^ k := by
  have hkpos : 0 < 2 ^ (k * (c - 1 - j.1)) := Nat.pow_pos (by decide)
  have hsplit : k * c = k * (c - 1 - j.1) + k * (j.1 + 1) := by
    have : j.1 < c := j.isLt
    have h1 : c = (c - 1 - j.1) + (j.1 + 1) := by omega
    rw [← Nat.mul_add, ← h1]
  let B := 2 ^ (k * (c - 1 - j.1))
  let Q := 2 ^ (k * (j.1 + 1))
  have hpow : 2 ^ (k * c) = B * Q := by rw [hsplit, pow_add]
  have hQ_eq : Q = 2 ^ k * 2 ^ (k * j.1) := by
    dsimp [Q]
    rw [Nat.mul_add, mul_one, pow_add, mul_comm]
  have hx := Nat.div_add_mod x (2 ^ (k * c))
  rw [hpow] at hx ⊢
  conv_lhs => rw [← hx]
  have hdiv : ((B * Q) * (x / (B * Q)) + x % (B * Q)) / B =
      Q * (x / (B * Q)) + (x % (B * Q)) / B := by
    rw [Nat.mul_assoc B Q _, Nat.mul_add_div hkpos]
  rw [hdiv, hQ_eq, Nat.mul_assoc (2 ^ k) _ _, Nat.mul_add_mod]

/-- Exact round-trip decoding of `encodeChunks c k x` whenever `x < 2 ^ (k * c)`. -/
theorem decodeChunks_encodeChunks : ∀ (c : ℕ) {k x : ℕ}, x < 2 ^ (k * c) →
    decodeChunks c k (encodeChunks c k x) = x
  | 0, k, x, hx => by
      simp only [Nat.mul_zero, pow_zero] at hx
      have hx0 : x = 0 := by omega
      simp [decodeChunks, hx0]
  | c + 1, k, x, hx => by
      unfold decodeChunks
      rw [Fin.sum_univ_succ]
      simp only [encodeChunks, Fin.val_zero, Fin.val_succ, Nat.sub_zero,
        Nat.add_sub_cancel]
      have hhead_lt : x / 2 ^ (k * c) < 2 ^ k := by
        refine (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2 ?_
        have hx' : x < 2 ^ (k * (c + 1)) := hx
        rwa [Nat.mul_add, mul_one, pow_add, mul_comm] at hx'
      rw [Nat.mod_eq_of_lt hhead_lt]
      have htail :
          ∑ i : Fin c,
            ((x / 2 ^ (k * (c - (i.1 + 1)))) % 2 ^ k) * 2 ^ (k * (c - (i.1 + 1))) =
          decodeChunks c k (encodeChunks c k (x % 2 ^ (k * c))) := by
        unfold decodeChunks encodeChunks
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hcsub : c - (i.1 + 1) = c - 1 - i.1 := by omega
        rw [hcsub, encodeChunks_succ_tail c k x i]
      have hsub0 : c - 0 = c := Nat.sub_zero c
      have hind := decodeChunks_encodeChunks c (x := x % 2 ^ (k * c))
        (Nat.mod_lt x (Nat.pow_pos (by decide)))
      have hdm : (x / 2 ^ (k * c)) * 2 ^ (k * c) + x % 2 ^ (k * c) = x := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      have htail' :
          ∑ i : Fin c,
            ((x / 2 ^ (k * (c - (i.1 + 1)))) % 2 ^ k) * 2 ^ (k * (c - (i.1 + 1))) =
          x % 2 ^ (k * c) := htail.trans hind
      calc
        x / 2 ^ (k * c) * 2 ^ (k * (c + 1 - 1 - 0)) +
            ∑ i : Fin c,
              x / 2 ^ (k * (c + 1 - 1 - (i.1 + 1))) % 2 ^ k *
                2 ^ (k * (c + 1 - 1 - (i.1 + 1)))
            = x / 2 ^ (k * c) * 2 ^ (k * c) +
                ∑ i : Fin c,
                  x / 2 ^ (k * (c - (i.1 + 1))) % 2 ^ k * 2 ^ (k * (c - (i.1 + 1))) := by
              simp only [Nat.add_sub_cancel, hsub0]
        _ = x / 2 ^ (k * c) * 2 ^ (k * c) + x % 2 ^ (k * c) := by rw [htail']
        _ = x := hdm

/-- Stability of non-atomic `readarray`: if all chunks of `X` remain equal to `encodeChunks c k v`
across `[t₁, t₂]` (`v < 2 ^ (k * c)`) and every chunk read `tRead j` falls in `[t₁, t₂]`, then
decoding the chunk reads returns `v`. -/
theorem readarray_eq_of_unwritten {c k v t₁ t₂ : ℕ} (hv : v < 2 ^ (k * c))
    (chunkState : ℕ → Fin c → Fin (2 ^ k))
    (hstable : ∀ t j, t₁ ≤ t → t ≤ t₂ → chunkState t j = encodeChunks c k v j)
    (tRead : Fin c → ℕ) (htRead : ∀ j, t₁ ≤ tRead j ∧ tRead j ≤ t₂) :
    decodeChunks c k (fun j => chunkState (tRead j) j) = v := by
  have hfun : (fun j => chunkState (tRead j) j) = encodeChunks c k v := by
    funext j
    exact hstable (tRead j) j (htRead j).1 (htRead j).2
  rw [hfun]
  exact decodeChunks_encodeChunks c hv

/-- **Negative Witness (`[CW16-E1]` `NC-02`):** At `n = 3, k = 1` (`4 * n = 12` buffers,
`alg3AnnChunks 3 1 = 4` bits, MSB-first), a non-atomic `readarray(A_i)` concurrent with `Read_i`
line 5 overwriting `7 = [0, 1, 1, 1]` with `8 = [1, 0, 0, 0]` reads MSB `1` (from `8`) followed
by lower bits `[1, 1, 1]` (from `7`), reconstructing `rversion = 15 ≥ 12 = 4 * n` (out of bounds
for unguarded `G[rversion]`). Guarding `if rversion < 4 * n` prevents the out-of-bounds read. -/
theorem alg3_unguarded_bitrace_oob :
    alg3AnnChunks 3 1 = 4 ∧
    decodeChunks 4 1 (encodeChunks 4 1 7) = 7 ∧
    decodeChunks 4 1 (encodeChunks 4 1 8) = 8 ∧
    (let rversion := decodeChunks 4 1 (fun j =>
       if j.1 = 0 then encodeChunks 4 1 8 j else encodeChunks 4 1 7 j)
     rversion = 15 ∧ 4 * 3 ≤ rversion) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold alg3AnnChunks ceilDiv ceilLog2
    have h : Nat.clog 2 12 = 4 := by
      have ha : 3 < Nat.clog 2 12 := by
        by_contra hle
        have hp1 : 12 ≤ 2 ^ Nat.clog 2 12 := le_two_pow_ceilLog2 12
        have hp2 : 2 ^ Nat.clog 2 12 ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
        have hp3 : (2 ^ 3 : ℕ) = 8 := by decide
        omega
      have hb : Nat.clog 2 12 ≤ 4 := Nat.clog_le_of_le_pow (by decide)
      omega
    rw [h]
  · decide
  · decide
  · dsimp only
    decide

/-! ## Section 2: Algorithm 3 (`4n`-Buffer Helping, `Lemmas 2–10`, `Theorem 11`) -/

/-- Round-robin helping pigeonhole lemma: in any range `[a, b)` of at least `2 * n` sequential
write indices (`1 ≤ n`), there exist at least two distinct writes `w₁ < w₂` that help the same
target reader `i : Fin n` (satisfying `(w + 1) % n = i.1`). -/
theorem round_robin_two_helped_writes {n : ℕ} (hn : 1 ≤ n) (i : Fin n) {a b : ℕ}
    (hlen : a + 2 * n ≤ b) :
    ∃ w₁ w₂ : ℕ, a ≤ w₁ ∧ w₁ < w₂ ∧ w₂ < b ∧ (w₁ + 1) % n = i.1 ∧ (w₂ + 1) % n = i.1 := by
  let r := (i.1 + n - (a + 1) % n) % n
  have hr_lt : r < n := Nat.mod_lt _ hn
  have hmod : (a + 1) % n < n := Nat.mod_lt _ hn
  have h1 : (a + r + 1) % n = i.1 := by
    have heq : a + r + 1 = (a + 1) + r := by omega
    rw [heq, Nat.add_mod]
    dsimp [r]
    rw [Nat.mod_mod]
    have hadd : (a + 1) % n + (i.1 + n - (a + 1) % n) = i.1 + n := by omega
    have hfin : ((a + 1) % n + (i.1 + n - (a + 1) % n) % n) % n =
        ((a + 1) % n + (i.1 + n - (a + 1) % n)) % n := by
      simp [Nat.add_mod]
    rw [hfin, hadd, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  refine ⟨a + r, a + r + n, Nat.le_add_right a r, by omega, by omega, h1, ?_⟩
  have heq2 : a + r + n + 1 = (a + r + 1) + n := by omega
  rw [heq2, Nat.add_mod_right]
  exact h1

/-- Execution metadata of a single `Write(value)` operation in Algorithm 3 (`lines 1–16` with
`[CW16-E1]` guard `if rversion < 4 * n` on line 15). -/
structure Alg3WriteStep (n k l : ℕ) where
  -- High-level write record.
  op : RegOpRecord n (Fin (2 ^ l))
  -- High-level write flag.
  op_isWrite : op.isWrite = true ∧ op.proc = .writer
  -- Configuration `C(W, 1)` immediately after reading `V` on line 1 (`≥ 1`).
  c1 : ℕ
  -- Line 3–7 handshake fields (`c4..c7` present iff `H_i.r = H_i.w` at `c3`).
  c3 : Option ℕ
  c4 : Option ℕ
  c5 : Option ℕ
  c6 : Option ℕ
  c7 : Option ℕ
  -- Start and end of `writearray(G[version], value)` (line 8).
  c8s : Option ℕ
  c8e : Option ℕ
  -- Linearization configuration `C(W, 9)` immediately after `Increment(V)`.
  c9 : Option ℕ
  -- Configuration `C(W, 10)` testing `¬FN_i` and `C(W, 12)` setting `FN_i := 1`.
  c10 : Option ℕ
  c12 : Option ℕ
  -- Configuration `C(W, 13)` testing `¬FM_i ∧ FA_i`, `readarray(A_i)`, and guarded `M_i` write.
  c13 : Option ℕ
  c14s : Option ℕ
  c14e : Option ℕ
  rversion : Option ℕ
  c15s : Option ℕ
  c15e : Option ℕ
  c16 : Option ℕ

/-- Membership of configuration timestamp `t` among any executed write line of `w`. -/
def Alg3WriteStep.HasStep {n k l : ℕ} (w : Alg3WriteStep n k l) (t : ℕ) : Prop :=
  w.c3 = some t ∨ w.c4 = some t ∨ w.c5 = some t ∨ w.c6 = some t ∨ w.c7 = some t ∨
  w.c8s = some t ∨ w.c8e = some t ∨ w.c9 = some t ∨ w.c10 = some t ∨ w.c12 = some t ∨
  w.c13 = some t ∨ w.c14s = some t ∨ w.c14e = some t ∨ w.c15s = some t ∨ w.c15e = some t ∨
  w.c16 = some t

/-- Execution metadata of a single `Read_i()` operation in Algorithm 3 (`lines 1–15`, including
repaired `[CW16-E2]` line 13 `FM_i = 1`). -/
structure Alg3ReadStep (n k l : ℕ) where
  -- High-level read record.
  op : RegOpRecord n (Fin (2 ^ l))
  -- High-level read flag.
  op_isRead : op.isWrite = false
  -- Reader index `i : Fin n` executing this `Read_i`.
  reader : Fin n
  -- Process match `op.proc = .reader reader`.
  proc_eq : op.proc = .reader reader
  -- Line 1–4 configurations (`FA_i := 0`, read `H_i.w`, write `H_i.r`, `ReadCounter(V)`).
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  -- Counter value `v < 4 * n` returned by `ReadCounter(V)` on line 4 (`countAt4 % (4 * n)`).
  vRead : Fin (4 * n)
  -- Number of writes whose line 9 completed strictly before `c4`.
  countAt4 : ℕ
  -- Consistency `vRead.1 = countAt4 % (4 * n)`.
  vRead_eq : vRead.1 = countAt4 % (4 * n)
  -- Line 5 (`writearray(A_i, version)`), line 6 (`FA_i := 1`), line 7 (`h`), line 8 (`FN_i`).
  c5s : ℕ
  c5e : ℕ
  c6 : ℕ
  c7 : ℕ
  c8 : ℕ
  -- Whether the line-8 check (`h ∧ FN_i`) returned `true`.
  hitLine8 : Bool
  -- Line 9 read interval (`readarray(N_i)`, when `hitLine8 = true`).
  c9s : Option ℕ
  c9e : Option ℕ
  -- Line 11–13 steps (`readarray(G[version])`, `h`, `FM_i`, when `hitLine8 = false`).
  c11s : Option ℕ
  c11e : Option ℕ
  c12 : Option ℕ
  c13 : Option ℕ
  -- Whether line 13 (`h ∧ FM_i`) returned `true` (when `hitLine8 = false`).
  hitLine13 : Bool
  -- Line 14 read interval (`readarray(M_i)`, when `hitLine8 = false ∧ hitLine13 = true`).
  c14s : Option ℕ
  c14e : Option ℕ

/-- Core state arrays, handshakes, and modulo-`4n` counter for Algorithm 3 (`4n` buffers,
`alg3AnnChunks n k` announcement arrays `A_i`, `FA_i, FN_i, FM_i, N_i, M_i`, handshakes `H_i`). -/
structure Alg3StateTrace (n k l : ℕ) where
  -- Positive reader count `n ≥ 1`, base width `k ≥ 1`, value width `l ≥ 1`.
  hn : 1 ≤ n
  hk : 1 ≤ k
  hl : 1 ≤ l
  -- Wait-free modulo-`4n` counter trace `V` (used for step/space bounds).
  vCounter : ModCounterTrace n (4 * n) k
  -- Sequence of high-level writes and reads.
  wSteps : List (Alg3WriteStep n k l)
  rSteps : List (Alg3ReadStep n k l)
  -- Disjointness of writer configuration steps (`true`) vs reader configuration steps (`false`).
  stepIsWriter : ℕ → Bool
  -- Per-reader two-bit handshake trace `(H_i.r, H_i.w)`.
  hs : Fin n → HandshakeTrace
  -- Shared register contents across configurations `c : ℕ`: `G[slot]`, `N_i`, `M_i`, flags, `A_i`.
  gVal : ℕ → Fin (4 * n) → Fin (2 ^ l)
  nVal : ℕ → Fin n → Fin (2 ^ l)
  mVal : ℕ → Fin n → Fin (2 ^ l)
  faVal : ℕ → Fin n → Bool
  fnVal : ℕ → Fin n → Bool
  fmVal : ℕ → Fin n → Bool
  aChunks : ℕ → Fin n → Fin (alg3AnnChunks n k) → Fin (2 ^ k)
  -- Initial buffer value `0` in `G` at configuration `0`.
  g_init : ∀ v, gVal 0 v = ⟨0, Nat.one_le_two_pow⟩

/-- Step-ordering invariants within a single `Write(value)` execution `w` in Algorithm 3. -/
structure Alg3WriteLineOrder {n k l : ℕ} (w : Alg3WriteStep n k l) : Prop where
  -- Executing `c7` implies prior `c4 < c5 < c6 < c7`.
  of_c7 : ∀ t7, w.c7 = some t7 →
    ∃ t4 t5 t6, w.c4 = some t4 ∧ w.c5 = some t5 ∧ w.c6 = some t6 ∧
      t4 < t5 ∧ t5 < t6 ∧ t6 < t7
  -- `c7` precedes `c9` when both execute.
  c7_lt_c9 : ∀ t7 t9, w.c7 = some t7 → w.c9 = some t9 → t7 < t9
  -- `c4` precedes `c10` when both execute.
  c4_lt_c10 : ∀ t4 t10, w.c4 = some t4 → w.c10 = some t10 → t4 < t10
  -- `c5` precedes `c16` when both execute.
  c5_lt_c16 : ∀ t5 t16, w.c5 = some t5 → w.c16 = some t16 → t5 < t16
  -- `c7` precedes `c16` when both execute.
  c7_lt_c16 : ∀ t7 t16, w.c7 = some t7 → w.c16 = some t16 → t7 < t16

/-- Writer sequencing, completion, and handshake invariants for an `Alg3StateTrace`. -/
structure Alg3WriteInvariants {n k l : ℕ} (S : Alg3StateTrace n k l) where
  -- Sequential writes (`w_i` completes strictly before `w_{i+1}` begins `c1`).
  w_seq : ∀ i j, (hij : i < j) → (hj : j < S.wSteps.length) →
    (S.wSteps[i]'(Nat.lt_trans hij hj)).op.iv.precedes (S.wSteps[j]'hj).op.iv ∧
    ∃ ew, (S.wSteps[i]'(Nat.lt_trans hij hj)).op.iv.endCfg = some ew ∧
      ew < (S.wSteps[j]'hj).c1
  -- Every write timestamp `t` satisfying `HasStep` lies inside `(c1, endCfg]` and is a writer step.
  w_c1_in_iv : ∀ w : Fin S.wSteps.length, (S.wSteps[w]).op.iv.startCfg ≤ (S.wSteps[w]).c1
  w_step_range : ∀ w : Fin S.wSteps.length, ∀ t, (S.wSteps[w]).HasStep t →
    (S.wSteps[w]).c1 < t ∧ (S.wSteps[w]).op.iv.contains t ∧ 1 ≤ t ∧ S.stepIsWriter t = true
  -- Complete writes execute `c9`, and `c9` strictly follows `c8e` and increases monotonically.
  w_c9_complete : ∀ w : Fin S.wSteps.length,
    (S.wSteps[w]).op.iv.endCfg.isSome → ((S.wSteps[w]).c9).isSome
  w_c9_after_c8 : ∀ w : Fin S.wSteps.length, ∀ t9, (S.wSteps[w]).c9 = some t9 →
    ∃ t8s t8e, (S.wSteps[w]).c8s = some t8s ∧ (S.wSteps[w]).c8e = some t8e ∧
      t8s ≤ t8e ∧ t8e < t9
  w_c9_mono : ∀ i j : Fin S.wSteps.length, ∀ ti tj,
    i < j → (S.wSteps[i]).c9 = some ti → (S.wSteps[j]).c9 = some tj → ti < tj
  -- Complete write `w` reaches `c3, c9, c10, c13`, leaves `FN_i = true` at `c13`,
  -- and leaves `FM_i = true` at `ew` when `FA_i = true` and `A_i` holds a stable `< 4n` value.
  w_complete_all : ∀ w : Fin S.wSteps.length, ∀ ew, (S.wSteps[w]).op.iv.endCfg = some ew →
    let hi := ⟨(w.1 + 1) % n, Nat.mod_lt _ S.hn⟩
    ∃ t3 t9 t10 t13,
      (S.wSteps[w]).c3 = some t3 ∧ (S.wSteps[w]).c9 = some t9 ∧
      (S.wSteps[w]).c10 = some t10 ∧ (S.wSteps[w]).c13 = some t13 ∧
      t3 < t9 ∧ t9 < t10 ∧ t10 < t13 ∧ t13 ≤ ew ∧
      (((S.hs hi).hr t3 = (S.hs hi).hw t3 → ∃ t7, (S.wSteps[w]).c7 = some t7 ∧ t3 < t7 ∧ t7 < t9) ∧
       ((S.hs hi).hr t3 ≠ (S.hs hi).hw t3 → (S.wSteps[w]).c7 = none)) ∧
      S.fnVal t13 hi = true ∧
      (S.faVal t13 hi = true →
        (∃ rv < 4 * n, ∀ t j, t13 ≤ t → t ≤ ew →
          S.aChunks t hi j = encodeChunks (alg3AnnChunks n k) k rv j) →
        S.fmVal ew hi = true)
  -- Every `(hs i).wPair t6 t7` comes from a `Write_w` helping `i`.
  wPair_owner : ∀ {i : Fin n} {t6 t7}, (S.hs i).wPair t6 t7 →
    ∃ w : Fin S.wSteps.length, (w.1 + 1) % n = i.1 ∧
      (S.wSteps[w]).c6 = some t6 ∧ (S.wSteps[w]).c7 = some t7 ∧
      ∃ t4 t5 t8s, (S.wSteps[w]).c4 = some t4 ∧ (S.wSteps[w]).c5 = some t5 ∧
        (S.wSteps[w]).c8s = some t8s ∧
        t4 < t5 ∧ t5 < t6 ∧ t6 < t7 ∧ t7 < t8s
  -- Every executed `c7` of a write helping `i` pairs with `c6` as a `wPair`.
  w_has_wPair : ∀ w : Fin S.wSteps.length, ∀ t7, (S.wSteps[w]).c7 = some t7 →
    ∃ t6, (S.wSteps[w]).c6 = some t6 ∧
      (S.hs ⟨(w.1 + 1) % n, Nat.mod_lt _ S.hn⟩).wPair t6 t7
  -- Any write executing `c13` completed `c9` strictly earlier (`c9 < c13`).
  w_c13_after_c9 : ∀ w : Fin S.wSteps.length, ∀ t13, (S.wSteps[w]).c13 = some t13 →
    ∃ t9, (S.wSteps[w]).c9 = some t9 ∧ t9 < t13
  -- `c12` of write `w` sets `nVal t12 hi = w.op.val` and `fnVal t12 hi = true`.
  w_c12_spec : ∀ w : Fin S.wSteps.length, ∀ t12, (S.wSteps[w]).c12 = some t12 →
    let hi := ⟨(w.1 + 1) % n, Nat.mod_lt _ S.hn⟩
    (∃ t9 t10, (S.wSteps[w]).c9 = some t9 ∧ (S.wSteps[w]).c10 = some t10 ∧
      t9 < t10 ∧ t10 < t12) ∧
    (∀ ew, (S.wSteps[w]).op.iv.endCfg = some ew → t12 < ew) ∧
    (∀ t7, (S.wSteps[w]).c7 = some t7 → t7 < t12) ∧
    S.nVal t12 hi = (S.wSteps[w]).op.val ∧ S.fnVal t12 hi = true
  -- Per-write step ordering and `c3`/`c4`/`c5` backward links.
  w_line_order : ∀ w : Fin S.wSteps.length, Alg3WriteLineOrder (S.wSteps[w])
  w_c4_implies_c3 : ∀ w : Fin S.wSteps.length, ∀ t4, (S.wSteps[w]).c4 = some t4 →
    ∃ t3, (S.wSteps[w]).c3 = some t3 ∧ t3 < t4 ∧
      (S.hs ⟨(w.1 + 1) % n, Nat.mod_lt _ S.hn⟩).hr t3 =
        (S.hs ⟨(w.1 + 1) % n, Nat.mod_lt _ S.hn⟩).hw t3
  w_c5_implies_c4 : ∀ w : Fin S.wSteps.length, ∀ t5, (S.wSteps[w]).c5 = some t5 →
    ∃ t4, (S.wSteps[w]).c4 = some t4 ∧ t4 < t5

/-- Shared buffer (`G, N_i, M_i`) and flag (`FN_i, FM_i`) transition invariants for Algorithm 3. -/
structure Alg3MemFlagSpecs {n k l : ℕ} (S : Alg3StateTrace n k l) where
  -- `G[v]` changes ONLY during `[c8s, c8e]` of a write targeting `v = (w.1 + 1) % (4 * n)`.
  g_step_write : ∀ {c1 c2 : ℕ} {v : Fin (4 * n)}, c1 ≤ c2 → S.gVal c1 v ≠ S.gVal c2 v →
    ∃ w : Fin S.wSteps.length, ∃ t8s t8e,
      (w.1 + 1) % (4 * n) = v.1 ∧
      (S.wSteps[w]).c8s = some t8s ∧ (S.wSteps[w]).c8e = some t8e ∧
      c1 < t8e ∧ t8s ≤ c2
  g_written_val : ∀ w : Fin S.wSteps.length, ∀ t8e t9,
    (S.wSteps[w]).c8e = some t8e → (S.wSteps[w]).c9 = some t9 →
    ∀ t, t8e ≤ t → t ≤ t9 →
      S.gVal t ⟨(w.1 + 1) % (4 * n), Nat.mod_lt _ (by have := S.hn; omega)⟩ =
        (S.wSteps[w]).op.val
  -- `FN_i` transitions: `true -> false` only at `c4`; `false -> true` only at `c12`.
  fn_drop_only_c4 : ∀ {i : Fin n} {c1 c2 : ℕ}, c1 ≤ c2 → S.fnVal c1 i = true →
    S.fnVal c2 i = false →
    ∃ w : Fin S.wSteps.length, (w.1 + 1) % n = i.1 ∧ ∃ t4, (S.wSteps[w]).c4 = some t4 ∧
      c1 < t4 ∧ t4 ≤ c2
  fn_rise_only_c12 : ∀ {i : Fin n} {c1 c2 : ℕ}, c1 ≤ c2 → S.fnVal c1 i = false →
    S.fnVal c2 i = true →
    ∃ w : Fin S.wSteps.length, (w.1 + 1) % n = i.1 ∧ ∃ t12, (S.wSteps[w]).c12 = some t12 ∧
      c1 < t12 ∧ t12 ≤ c2
  fn_zero_at_c4 : ∀ w : Fin S.wSteps.length, ∀ t4, (S.wSteps[w]).c4 = some t4 →
    S.fnVal t4 ⟨(w.1 + 1) % n, Nat.mod_lt _ S.hn⟩ = false
  fn_false_in_10_12 : ∀ w : Fin S.wSteps.length, ∀ t10 t12 t, (S.wSteps[w]).c10 = some t10 →
    (S.wSteps[w]).c12 = some t12 → t10 ≤ t → t < t12 →
    S.fnVal t ⟨(w.1 + 1) % n, Nat.mod_lt _ S.hn⟩ = false
  -- `FM_i` transitions: `true -> false` only at `c5`; `false -> true` only at `c16`.
  fm_drop_only_c5 : ∀ {i : Fin n} {c1 c2 : ℕ}, c1 ≤ c2 → S.fmVal c1 i = true →
    S.fmVal c2 i = false →
    ∃ w : Fin S.wSteps.length, (w.1 + 1) % n = i.1 ∧ ∃ t5, (S.wSteps[w]).c5 = some t5 ∧
      c1 < t5 ∧ t5 ≤ c2
  fm_rise_only_c16 : ∀ {i : Fin n} {c1 c2 : ℕ}, c1 ≤ c2 → S.fmVal c1 i = false →
    S.fmVal c2 i = true →
    ∃ w : Fin S.wSteps.length, (w.1 + 1) % n = i.1 ∧ ∃ t16, (S.wSteps[w]).c16 = some t16 ∧
      c1 < t16 ∧ t16 ≤ c2 ∧ S.fmVal t16 i = true
  fm_zero_at_c5 : ∀ w : Fin S.wSteps.length, ∀ t5, (S.wSteps[w]).c5 = some t5 →
    S.fmVal t5 ⟨(w.1 + 1) % n, Nat.mod_lt _ S.hn⟩ = false
  fm_c13_of_c16 : ∀ w : Fin S.wSteps.length, ∀ t16, (S.wSteps[w]).c16 = some t16 →
    ∃ t13 t14s t14e rv, (S.wSteps[w]).c13 = some t13 ∧ (S.wSteps[w]).c14s = some t14s ∧
      (S.wSteps[w]).c14e = some t14e ∧ (S.wSteps[w]).rversion = some rv ∧
      t13 < t14s ∧ t14s ≤ t14e ∧ t14e < t16 ∧
      let hi := ⟨(w.1 + 1) % n, Nat.mod_lt _ S.hn⟩
      S.faVal t13 hi = true ∧ (∀ t, t13 ≤ t → t < t16 → S.fmVal t hi = false) ∧
      S.fmVal t16 hi = true
  -- Guarded `[CW16-E1]` lines 14–15: reads `aChunks` in `[t14s, t14e]`, and if `rv < 4 * n`,
  -- writes `G[rv]` to `M_i` before `t16`.
  w_c14_readarray : ∀ w : Fin S.wSteps.length, ∀ t14s t14e rv,
    (S.wSteps[w]).c14s = some t14s → (S.wSteps[w]).c14e = some t14e →
    (S.wSteps[w]).rversion = some rv →
    ∃ tRead : Fin (alg3AnnChunks n k) → ℕ,
      (∀ j, t14s ≤ tRead j ∧ tRead j ≤ t14e) ∧
      rv = decodeChunks (alg3AnnChunks n k) k
        (fun j => S.aChunks (tRead j) ⟨(w.1 + 1) % n, Nat.mod_lt _ S.hn⟩ j)
  w_c15_guarded : ∀ w : Fin S.wSteps.length, ∀ t14e t16 rv g,
    (S.wSteps[w]).c14e = some t14e → (S.wSteps[w]).c16 = some t16 →
    (S.wSteps[w]).rversion = some rv → (hlt : rv < 4 * n) →
    (∀ t, t14e ≤ t → t ≤ t16 → S.gVal t ⟨rv, hlt⟩ = g) →
    S.mVal t16 ⟨(w.1 + 1) % n, Nat.mod_lt _ S.hn⟩ = g
  -- `N_i` and `M_i` stability: modified only inside `[c10, c12]` and `[c14e, c16]`.
  n_step_write : ∀ {i : Fin n} {c1 c2 : ℕ}, c1 ≤ c2 → S.nVal c1 i ≠ S.nVal c2 i →
    ∃ w : Fin S.wSteps.length, (w.1 + 1) % n = i.1 ∧ ∃ t10 t12,
      (S.wSteps[w]).c10 = some t10 ∧ (S.wSteps[w]).c12 = some t12 ∧ c1 < t12 ∧ t10 < c2
  m_step_write : ∀ {i : Fin n} {c1 c2 : ℕ}, c1 ≤ c2 → S.mVal c1 i ≠ S.mVal c2 i →
    ∃ w : Fin S.wSteps.length, (w.1 + 1) % n = i.1 ∧ ∃ t14e t16 rv,
      (S.wSteps[w]).c14e = some t14e ∧ (S.wSteps[w]).c16 = some t16 ∧
      (S.wSteps[w]).rversion = some rv ∧ rv < 4 * n ∧ c1 < t16 ∧ t14e < c2

/-- Per-read execution ordering, reader step disjointness, and branch semantics in Algorithm 3. -/
structure Alg3ReadLineSpec {n k l : ℕ} (S : Alg3StateTrace n k l) (R : Alg3ReadStep n k l) :
    Prop where
  -- Interval start and line 1–8 strict step ordering.
  start_le_c1 : R.op.iv.startCfg ≤ R.c1
  c1_pos : 1 ≤ R.c1
  c1_lt_c2 : R.c1 < R.c2
  c2_lt_c3 : R.c2 < R.c3
  c3_lt_c4 : R.c3 < R.c4
  c4_lt_c5s : R.c4 < R.c5s
  c5s_le_c5e : R.c5s ≤ R.c5e
  c5e_lt_c6 : R.c5e < R.c6
  c6_lt_c7 : R.c6 < R.c7
  c7_lt_c8 : R.c7 < R.c8
  -- Reader steps are disjoint from writer steps (`stepIsWriter = false`).
  c1_r : S.stepIsWriter R.c1 = false
  c2_r : S.stepIsWriter R.c2 = false
  c3_r : S.stepIsWriter R.c3 = false
  c4_r : S.stepIsWriter R.c4 = false
  c6_r : S.stepIsWriter R.c6 = false
  c7_r : S.stepIsWriter R.c7 = false
  c8_r : S.stepIsWriter R.c8 = false
  -- `FA_i` starts `false` at `c1` and stays `true` from `c6` through `endCfg`.
  fa_c1 : S.faVal R.c1 R.reader = false
  fa_c6_end : ∀ t, R.c6 ≤ t → (∀ er, R.op.iv.endCfg = some er → t ≤ er) →
    S.faVal t R.reader = true
  -- Line 8 branch condition (`h ∧ FN_i`).
  hit8_iff : R.hitLine8 = true ↔
    ((S.hs R.reader).hr R.c7 ≠ (S.hs R.reader).hw R.c7 ∧ S.fnVal R.c8 R.reader = true)
  -- Complete-read branch endpoints and return values (with `[CW16-E2]` line 13 `FM_i = 1`).
  c8_lt_end : ∀ er, R.op.iv.endCfg = some er → R.c8 < er
  hit8_branch : ∀ er, R.op.iv.endCfg = some er → R.hitLine8 = true →
    ∃ t9s t9e, R.c9s = some t9s ∧ R.c9e = some t9e ∧
      R.c8 < t9s ∧ t9s ≤ t9e ∧ t9e ≤ er ∧
      (∀ t, t9s ≤ t → t ≤ t9e → S.nVal t R.reader = R.op.val)
  else_branch : ∀ er, R.op.iv.endCfg = some er → R.hitLine8 = false →
    ∃ t11s t11e t12 t13, R.c11s = some t11s ∧ R.c11e = some t11e ∧
      R.c12 = some t12 ∧ R.c13 = some t13 ∧
      R.c8 < t11s ∧ t11s ≤ t11e ∧ t11e < t12 ∧ t12 < t13 ∧ t13 ≤ er ∧
      S.stepIsWriter t11e = false ∧ S.stepIsWriter t12 = false ∧ S.stepIsWriter t13 = false ∧
      (R.hitLine13 = true ↔
        ((S.hs R.reader).hr t12 ≠ (S.hs R.reader).hw t12 ∧ S.fmVal t13 R.reader = true)) ∧
      (R.hitLine13 = false → ∀ t, t11s ≤ t → t ≤ t11e → S.gVal t R.vRead = R.op.val) ∧
      (R.hitLine13 = true → ∃ t14s t14e, R.c14s = some t14s ∧ R.c14e = some t14e ∧
        t13 < t14s ∧ t14s ≤ t14e ∧ t14e ≤ er ∧
        (∀ t, t14s ≤ t → t ≤ t14e → S.mVal t R.reader = R.op.val))

/-- Reader sequencing, counter reading, announcement stability, and `rPair` invariants. -/
structure Alg3ReadInvariants {n k l : ℕ} (S : Alg3StateTrace n k l) where
  -- Sequential reads per reader `i : Fin n`.
  r_seq_reader : ∀ i j : Fin S.rSteps.length, i < j →
    (S.rSteps[i]).reader = (S.rSteps[j]).reader →
    (S.rSteps[i]).op.iv.precedes (S.rSteps[j]).op.iv ∧
    ∃ er, (S.rSteps[i]).op.iv.endCfg = some er ∧ er < (S.rSteps[j]).c1
  -- `countAt4` counts exact writes with `c9 < r.c4` and has valid index when `countAt4 ≥ 1`.
  r_count_spec : ∀ r : Fin S.rSteps.length, ∀ w : Fin S.wSteps.length, ∀ t9,
    (S.wSteps[w]).c9 = some t9 → (t9 < (S.rSteps[r]).c4 ↔ w.1 < (S.rSteps[r]).countAt4)
  r_count_pred_c9 : ∀ r : Fin S.rSteps.length, 0 < (S.rSteps[r]).countAt4 →
    ∃ hle : (S.rSteps[r]).countAt4 - 1 < S.wSteps.length,
      ((S.wSteps[(S.rSteps[r]).countAt4 - 1]'hle).c9).isSome
  -- `FA_i` rises `false -> true` ONLY at `c6` of a `Read_i`.
  fa_rise_only_c6 : ∀ {i : Fin n} {c1 c2 : ℕ}, c1 ≤ c2 → S.faVal c1 i = false →
    S.faVal c2 i = true →
    ∃ r : Fin S.rSteps.length, (S.rSteps[r]).reader = i ∧ c1 < (S.rSteps[r]).c6 ∧
      (S.rSteps[r]).c6 ≤ c2
  -- `A_i` chunks stay equal to `encodeChunks (alg3AnnChunks n k) k R.vRead.1` from `c5e` to `endCfg`.
  a_stable_during_read : ∀ r : Fin S.rSteps.length, ∀ t j,
    (S.rSteps[r]).c5e ≤ t → (∀ er, (S.rSteps[r]).op.iv.endCfg = some er → t ≤ er) →
    S.aChunks t (S.rSteps[r]).reader j =
      encodeChunks (alg3AnnChunks n k) k (S.rSteps[r]).vRead.1 j
  -- Every `Read_i` owns `(hs i).rPair c2 c3`, and every `(hs i).rPair t2 t3` comes from some `Read_i`.
  rPair_owner : ∀ {i : Fin n} {t2 t3}, (S.hs i).rPair t2 t3 →
    ∃ r : Fin S.rSteps.length, (S.rSteps[r]).reader = i ∧
      (S.rSteps[r]).c2 = t2 ∧ (S.rSteps[r]).c3 = t3
  r_has_rPair : ∀ r : Fin S.rSteps.length,
    (S.hs (S.rSteps[r]).reader).rPair (S.rSteps[r]).c2 (S.rSteps[r]).c3
  -- Per-read execution order and branch value invariants.
  r_line_order : ∀ r : Fin S.rSteps.length, Alg3ReadLineSpec S (S.rSteps[r])

/-- Complete step-indexed configuration trace of Algorithm 3 (`4n` buffers, `alg3AnnChunks n k`
announcement arrays `A_i`, `FA_i, FN_i, FM_i, N_i, M_i`, handshakes `H_i`, and modulo-`4n`
counter `V`). -/
structure Alg3Trace (n k l : ℕ) where
  -- Core step-indexed state trace and counter.
  state : Alg3StateTrace n k l
  -- Writer execution ordering and handshake invariants.
  wInv : Alg3WriteInvariants state
  -- Shared buffer (`G, N_i, M_i`) and flag (`FN_i, FM_i`) invariants.
  mInv : Alg3MemFlagSpecs state
  -- Reader ordering, announcement stability, and branch invariants.
  rInv : Alg3ReadInvariants state

/-- High-level write operations extracted from an `Alg3Trace`. -/
def Alg3Trace.writes {n k l : ℕ} (A : Alg3Trace n k l) : List (RegOpRecord n (Fin (2 ^ l))) :=
  A.state.wSteps.map (fun w => w.op)

/-- High-level read operations extracted from an `Alg3Trace`. -/
def Alg3Trace.reads {n k l : ℕ} (A : Alg3Trace n k l) : List (RegOpRecord n (Fin (2 ^ l))) :=
  A.state.rSteps.map (fun r => r.op)

-- Helper: any `rPair` completing in `(R.c3, er]` violates `r_seq_reader` for `R` (`er` = `endCfg`).
private theorem alg3_no_rPair_during_read {n k l : ℕ} (A : Alg3Trace n k l)
    (r : Fin A.state.rSteps.length) {c : ℕ}
    (hc_end : ∀ er, (A.state.rSteps[r]).op.iv.endCfg = some er → c ≤ er) :
    ∀ t2' t3', (A.state.hs (A.state.rSteps[r]).reader).rPair t2' t3' →
      (A.state.rSteps[r]).c3 < t3' → ¬ t3' ≤ c := by
  intro t2' t3' hp' hgt hle
  obtain ⟨r', hr'_eq, _, hc3'⟩ := A.rInv.rPair_owner hp'
  have hne_r : r' ≠ r := by
    intro heq
    rw [heq] at hc3'
    omega
  rcases Nat.lt_trichotomy r'.1 r.1 with hlt | heq | hgt_r
  · obtain ⟨_, er', her', _⟩ := A.rInv.r_seq_reader r' r hlt hr'_eq
    have hord' := A.rInv.r_line_order r'
    have h8 := hord'.c8_lt_end er' her'
    have hord := A.rInv.r_line_order r
    have := hord'.c3_lt_c4
    have := hord'.c4_lt_c5s
    have := hord'.c5s_le_c5e
    have := hord'.c5e_lt_c6
    have := hord'.c6_lt_c7
    have := hord'.c7_lt_c8
    have := hord.c1_lt_c2
    have := hord.c2_lt_c3
    omega
  · exact hne_r (Fin.ext heq)
  · obtain ⟨_, er, her, _⟩ := A.rInv.r_seq_reader r r' hgt_r hr'_eq.symm
    have hord' := A.rInv.r_line_order r'
    have hle_er := hc_end er her
    have := hord'.c1_lt_c2
    have := hord'.c2_lt_c3
    omega

-- Helpers: `Alg3WriteStep.HasStep` constructors and `Fin`-indexed sequencing/extraction wrappers.
private theorem hasStep_c3 {n k l : ℕ} {w : Alg3WriteStep n k l} {t : ℕ}
    (h : w.c3 = some t) : w.HasStep t := by simp [Alg3WriteStep.HasStep, h]
private theorem hasStep_c4 {n k l : ℕ} {w : Alg3WriteStep n k l} {t : ℕ}
    (h : w.c4 = some t) : w.HasStep t := by simp [Alg3WriteStep.HasStep, h]
private theorem hasStep_c5 {n k l : ℕ} {w : Alg3WriteStep n k l} {t : ℕ}
    (h : w.c5 = some t) : w.HasStep t := by simp [Alg3WriteStep.HasStep, h]
private theorem hasStep_c6 {n k l : ℕ} {w : Alg3WriteStep n k l} {t : ℕ}
    (h : w.c6 = some t) : w.HasStep t := by simp [Alg3WriteStep.HasStep, h]
private theorem hasStep_c7 {n k l : ℕ} {w : Alg3WriteStep n k l} {t : ℕ}
    (h : w.c7 = some t) : w.HasStep t := by simp [Alg3WriteStep.HasStep, h]
private theorem hasStep_c8s {n k l : ℕ} {w : Alg3WriteStep n k l} {t : ℕ}
    (h : w.c8s = some t) : w.HasStep t := by simp [Alg3WriteStep.HasStep, h]
private theorem hasStep_c8e {n k l : ℕ} {w : Alg3WriteStep n k l} {t : ℕ}
    (h : w.c8e = some t) : w.HasStep t := by simp [Alg3WriteStep.HasStep, h]
private theorem hasStep_c9 {n k l : ℕ} {w : Alg3WriteStep n k l} {t : ℕ}
    (h : w.c9 = some t) : w.HasStep t := by simp [Alg3WriteStep.HasStep, h]
private theorem hasStep_c12 {n k l : ℕ} {w : Alg3WriteStep n k l} {t : ℕ}
    (h : w.c12 = some t) : w.HasStep t := by simp [Alg3WriteStep.HasStep, h]
private theorem hasStep_c13 {n k l : ℕ} {w : Alg3WriteStep n k l} {t : ℕ}
    (h : w.c13 = some t) : w.HasStep t := by simp [Alg3WriteStep.HasStep, h]
private theorem hasStep_c16 {n k l : ℕ} {w : Alg3WriteStep n k l} {t : ℕ}
    (h : w.c16 = some t) : w.HasStep t := by simp [Alg3WriteStep.HasStep, h]

private theorem alg3_w_seq {n k l : ℕ} (A : Alg3Trace n k l)
    {i j : Fin A.state.wSteps.length} (hij : i.1 < j.1) :
    ∃ ew, (A.state.wSteps[i]).op.iv.endCfg = some ew ∧ ew < (A.state.wSteps[j]).c1 :=
  (A.wInv.w_seq i.1 j.1 hij j.isLt).2

private theorem alg3_writes_get {n k l : ℕ} (A : Alg3Trace n k l)
    (iw : Fin A.writes.length) (w : Fin A.state.wSteps.length) (hw : iw.1 = w.1) :
    A.writes[iw] = (A.state.wSteps[w]).op := by
  have hiw : iw.1 < A.state.wSteps.length := by simpa [Alg3Trace.writes] using iw.isLt
  have hmap : A.writes[iw] =
      (A.state.wSteps.map (fun s => s.op))[iw.1]'(by simpa [Alg3Trace.writes] using iw.isLt) :=
    rfl
  rw [hmap, List.getElem_map]
  change (A.state.wSteps[(⟨iw.1, hiw⟩ : Fin A.state.wSteps.length)]).op = (A.state.wSteps[w]).op
  have hfin : (⟨iw.1, hiw⟩ : Fin A.state.wSteps.length) = w := Fin.ext hw
  exact congrArg (fun x : Fin A.state.wSteps.length => (A.state.wSteps[x]).op) hfin

private theorem alg3_reads_get {n k l : ℕ} (A : Alg3Trace n k l)
    (ir : Fin A.reads.length) (r : Fin A.state.rSteps.length) (hr : ir.1 = r.1) :
    A.reads[ir] = (A.state.rSteps[r]).op := by
  have hir : ir.1 < A.state.rSteps.length := by simpa [Alg3Trace.reads] using ir.isLt
  have hmap : A.reads[ir] =
      (A.state.rSteps.map (fun s => s.op))[ir.1]'(by simpa [Alg3Trace.reads] using ir.isLt) :=
    rfl
  rw [hmap, List.getElem_map]
  change (A.state.rSteps[(⟨ir.1, hir⟩ : Fin A.state.rSteps.length)]).op = (A.state.rSteps[r]).op
  have hfin : (⟨ir.1, hir⟩ : Fin A.state.rSteps.length) = r := Fin.ext hr
  exact congrArg (fun x : Fin A.state.rSteps.length => (A.state.rSteps[x]).op) hfin

-- Helper: if `t₁` is a step of `w₁` (`HasStep`) and `t₂` is a step of `w₂` (`HasStep`) with
-- `t₁ < t₂`, then `w₁.1 ≤ w₂.1`.
private theorem alg3_write_le_of_hasStep_lt {n k l : ℕ} (A : Alg3Trace n k l)
    {w₁ w₂ : Fin A.state.wSteps.length} {t₁ t₂ : ℕ}
    (h1 : (A.state.wSteps[w₁]).HasStep t₁) (h2 : (A.state.wSteps[w₂]).HasStep t₂)
    (hlt : t₁ < t₂) : w₁.1 ≤ w₂.1 := by
  by_contra hnot
  have hlt_w : w₂.1 < w₁.1 := by omega
  obtain ⟨ew₂, hew₂, hlt_c1⟩ := alg3_w_seq A hlt_w
  have h2_le := ((A.wInv.w_step_range w₂ t₂ h2).2.1.2 ew₂ hew₂)
  have h1_gt := (A.wInv.w_step_range w₁ t₁ h1).1
  omega

/-- **Algorithm 3 Lemma 2:** If `H_i.r ≠ H_i.w` at `C(R, 7)` and `FN_i = 1` at `C(R, 8)`, then
there exists a `Write_i` operation `w` such that `C(R, 2) < C(W_w, 7) < C(R, 7)`, and any such `w`
satisfies `C(W_w, 12) < C(R, 8)`. -/
theorem alg3_lemma2 {n k l : ℕ} (A : Alg3Trace n k l) (r : Fin A.state.rSteps.length)
    (er : ℕ) (her : (A.state.rSteps[r]).op.iv.endCfg = some er)
    (hne7 : (A.state.hs (A.state.rSteps[r]).reader).hr (A.state.rSteps[r]).c7 ≠
      (A.state.hs (A.state.rSteps[r]).reader).hw (A.state.rSteps[r]).c7)
    (hfn8 : A.state.fnVal (A.state.rSteps[r]).c8 (A.state.rSteps[r]).reader = true) :
    (∃ w : Fin A.state.wSteps.length, (w.1 + 1) % n = (A.state.rSteps[r]).reader.1 ∧
      ∃ t7, (A.state.wSteps[w]).c7 = some t7 ∧
        (A.state.rSteps[r]).c2 < t7 ∧ t7 < (A.state.rSteps[r]).c7) ∧
    (∀ w : Fin A.state.wSteps.length, (w.1 + 1) % n = (A.state.rSteps[r]).reader.1 →
      ∀ t7, (A.state.wSteps[w]).c7 = some t7 → (A.state.rSteps[r]).c2 < t7 →
        t7 < (A.state.rSteps[r]).c7 →
      ∃ t12, (A.state.wSteps[w]).c12 = some t12 ∧ t12 < (A.state.rSteps[r]).c8) := by
  have hord := A.rInv.r_line_order r
  have h3_7 : (A.state.rSteps[r]).c3 ≤ (A.state.rSteps[r]).c7 := by
    have := hord.c3_lt_c4; have := hord.c4_lt_c5s; have := hord.c5s_le_c5e
    have := hord.c5e_lt_c6; have := hord.c6_lt_c7; omega
  have hno_r := alg3_no_rPair_during_read A r (c := (A.state.rSteps[r]).c7)
    (fun er' her' => by
      rw [her] at her'; cases her'
      have := hord.c7_lt_c8; have := hord.c8_lt_end er her; omega)
  have hp1 := handshake_P1 (A.state.hs (A.state.rSteps[r]).reader) hne7
    (A.rInv.r_has_rPair r) h3_7 hno_r
  constructor
  · obtain ⟨_, t7, hwp, h1, h2⟩ := hp1
    obtain ⟨w, hw_i, _, hc7, _⟩ := A.wInv.wPair_owner hwp
    have hsw7 : A.state.stepIsWriter t7 = true :=
      (A.wInv.w_step_range w t7 (hasStep_c7 hc7)).2.2.2
    have hne_7 : t7 ≠ (A.state.rSteps[r]).c7 := by
      intro heq; rw [heq, hord.c7_r] at hsw7; cases hsw7
    exact ⟨w, hw_i, t7, hc7, h1, by omega⟩
  · intro w hw_i t7 hc7 _ hlt7
    have hfin_i : (⟨(w.1 + 1) % n, Nat.mod_lt _ A.state.hn⟩ : Fin n) =
        (A.state.rSteps[r]).reader := Fin.ext hw_i
    obtain ⟨t4, _, _, hc4, _, _, h45, h56, h67⟩ := (A.wInv.w_line_order w).of_c7 t7 hc7
    have hfn4 : A.state.fnVal t4 (A.state.rSteps[r]).reader = false := by
      rw [← hfin_i]; exact A.mInv.fn_zero_at_c4 w t4 hc4
    have hlt4_8 : t4 ≤ (A.state.rSteps[r]).c8 := by
      have := hord.c7_lt_c8; omega
    obtain ⟨w', _, t12', hc12', hgt4, hle8⟩ := A.mInv.fn_rise_only_c12 hlt4_8 hfn4 hfn8
    have hw_le : w.1 ≤ w'.1 :=
      alg3_write_le_of_hasStep_lt A (hasStep_c4 hc4) (hasStep_c12 hc12') hgt4
    rcases Nat.eq_or_lt_of_le hw_le with heq | hlt_ww'
    · have hfin_w : w' = w := Fin.ext heq.symm
      rw [hfin_w] at hc12'
      have hsw12 : A.state.stepIsWriter t12' = true :=
        (A.wInv.w_step_range w t12' (hasStep_c12 hc12')).2.2.2
      have hne_8 : t12' ≠ (A.state.rSteps[r]).c8 := by
        intro heq8; rw [heq8, hord.c8_r] at hsw12; cases hsw12
      exact ⟨t12', hc12', by omega⟩
    · obtain ⟨ew, hew, hlt_c1⟩ := alg3_w_seq A hlt_ww'
      obtain ⟨_, t9w, _, t13w, _, hc9w, _, _, _, ht9_10, ht10_13, ht13_ew, _, hfn13w, _⟩ :=
        A.wInv.w_complete_all w ew hew
      have hfn13' : A.state.fnVal t13w (A.state.rSteps[r]).reader = true := by
        rw [← hfin_i]; exact hfn13w
      have hlt4_9 := (A.wInv.w_line_order w).c7_lt_c9 t7 t9w hc7 hc9w
      obtain ⟨w0, _, t12w, hc12w, h4_12, ht12w_13⟩ :=
        A.mInv.fn_rise_only_c12 (by omega : t4 ≤ t13w) hfn4 hfn13'
      have h1 : w.1 ≤ w0.1 :=
        alg3_write_le_of_hasStep_lt A (hasStep_c4 hc4) (hasStep_c12 hc12w) h4_12
      have h2 : w0.1 ≤ w.1 := by
        by_contra hnot
        obtain ⟨ew', hew', hlt_c1_0⟩ := alg3_w_seq A (by omega : w.1 < w0.1)
        rw [hew] at hew'; cases hew'
        have hgt_w0 := (A.wInv.w_step_range w0 t12w (hasStep_c12 hc12w)).1
        omega
      have hw_eq0 : w0 = w := Fin.ext (by omega)
      rw [hw_eq0] at hc12w
      have hgt12' := (A.wInv.w_step_range w' t12' (hasStep_c12 hc12')).1
      exact ⟨t12w, hc12w, by omega⟩

/-- **Algorithm 3 Lemma 3 (`[CW16-E2]` repair):** If `H_i.r ≠ H_i.w` at `C(R, 12)` and `FM_i = 1`
at `C(R, 13)`, then there exists a `Write_i` operation `w` such that `C(R, 2) < C(W_w, 7) < C(R, 12)`.
(Repairs the literal `FN_i = 1` typo in the original Lemma 3 statement to `FM_i = 1`.) -/
theorem alg3_lemma3 {n k l : ℕ} (A : Alg3Trace n k l) (r : Fin A.state.rSteps.length)
    (er : ℕ) (her : (A.state.rSteps[r]).op.iv.endCfg = some er)
    (t12 t13 : ℕ) (_hc12 : (A.state.rSteps[r]).c12 = some t12)
    (_hc13 : (A.state.rSteps[r]).c13 = some t13)
    (ht12_le : t12 ≤ er) (ht3_le : (A.state.rSteps[r]).c3 ≤ t12)
    (hne12 : (A.state.hs (A.state.rSteps[r]).reader).hr t12 ≠
      (A.state.hs (A.state.rSteps[r]).reader).hw t12)
    (hstep12 : A.state.stepIsWriter t12 = false)
    (_hfm13 : A.state.fmVal t13 (A.state.rSteps[r]).reader = true) :
    ∃ w : Fin A.state.wSteps.length, (w.1 + 1) % n = (A.state.rSteps[r]).reader.1 ∧
      ∃ t7, (A.state.wSteps[w]).c7 = some t7 ∧ (A.state.rSteps[r]).c2 < t7 ∧ t7 < t12 := by
  have hno_r := alg3_no_rPair_during_read A r (c := t12)
    (fun er' her' => by rw [her] at her'; cases her'; exact ht12_le)
  obtain ⟨_, t7, hwp, h1, _⟩ :=
    handshake_P1 (A.state.hs (A.state.rSteps[r]).reader) hne12
      (A.rInv.r_has_rPair r) ht3_le hno_r
  obtain ⟨w, hw_i, _, hc7, _⟩ := A.wInv.wPair_owner hwp
  have hsw7 : A.state.stepIsWriter t7 = true :=
    (A.wInv.w_step_range w t7 (hasStep_c7 hc7)).2.2.2
  have hne_12 : t7 ≠ t12 := by intro heq; rw [← heq, hsw7] at hstep12; cases hstep12
  exact ⟨w, hw_i, t7, hc7, h1, by omega⟩

-- Helper: no write `w''` can finish `c7` inside `(t3', c]` when `t3'` is `c3 w'` and `c < tStop`
-- where `tStop` is `c4 w'` or `c5 w'` (`tStop < t7'`).
private theorem alg3_no_c7_between_c3_and_drop {n k l : ℕ} (A : Alg3Trace n k l)
    {i : Fin n} {w' : Fin A.state.wSteps.length} {t3' tStop c : ℕ}
    (h3 : (A.state.wSteps[w']).HasStep t3') (hstop : (A.state.wSteps[w']).HasStep tStop)
    (hbefore_7 : ∀ t7', (A.state.wSteps[w']).c7 = some t7' → tStop < t7')
    (_hle3c : t3' ≤ c) (hltc_stop : c < tStop) :
    ∀ t6'' t7'', (A.state.hs i).wPair t6'' t7'' → t3' < t7'' → ¬ t7'' ≤ c := by
  intro t6'' t7'' hwp'' hgt3 hle7
  obtain ⟨w'', _, _, hc7'', _⟩ := A.wInv.wPair_owner hwp''
  have h7has : (A.state.wSteps[w'']).HasStep t7'' := hasStep_c7 hc7''
  rcases Nat.lt_trichotomy w''.1 w'.1 with hlt_w | heq_w | hgt_w
  · obtain ⟨ew'', hew'', hlt_c1⟩ := alg3_w_seq A hlt_w
    have hle_ew'' := (A.wInv.w_step_range w'' t7'' h7has).2.1.2 ew'' hew''
    have hlt_3 := (A.wInv.w_step_range w' t3' h3).1
    omega
  · have hfin_w : w'' = w' := Fin.ext heq_w
    rw [hfin_w] at hc7''
    have := hbefore_7 t7'' hc7''
    omega
  · obtain ⟨ew', hew', hlt_c1⟩ := alg3_w_seq A hgt_w
    have hle_ew' := (A.wInv.w_step_range w' tStop hstop).2.1.2 ew' hew'
    have hlt_7'' := (A.wInv.w_step_range w'' t7'' h7has).1
    omega

/-- **Algorithm 3 Lemma 4:** If `H_i.r ≠ H_i.w` and `FN_i = 1` at configuration `c`, and no
`Read_i` executes line 3 (`rPair`) in `(c, cEnd]`, then `N_i` is not modified on `[c, cEnd]`. -/
theorem alg3_lemma4 {n k l : ℕ} (A : Alg3Trace n k l) {i : Fin n} {c cEnd : ℕ}
    (hle : c ≤ cEnd) (hne : (A.state.hs i).hr c ≠ (A.state.hs i).hw c)
    (hfn : A.state.fnVal c i = true)
    (hno_r : ∀ t2' t3', (A.state.hs i).rPair t2' t3' → c < t3' → ¬ t3' ≤ cEnd) :
    A.state.nVal c i = A.state.nVal cEnd i := by
  by_contra hchg
  obtain ⟨w, hw_i, t10, t12, hc10, hc12, _, _⟩ := A.mInv.n_step_write hle hchg
  have hfin_i : (⟨(w.1 + 1) % n, Nat.mod_lt _ A.state.hn⟩ : Fin n) = i := Fin.ext hw_i
  obtain ⟨_, _, _, hc10', _, h10_12⟩ := (A.wInv.w_c12_spec w t12 hc12).1
  rw [hc10] at hc10'; cases hc10'
  have hfn10 : A.state.fnVal t10 i = false := by
    rw [← hfin_i]
    exact A.mInv.fn_false_in_10_12 w t10 t12 t10 hc10 hc12 le_rfl h10_12
  have hc_lt_t10 : c < t10 := by
    by_contra hge
    by_cases hct12 : c < t12
    · have hf := A.mInv.fn_false_in_10_12 w t10 t12 c hc10 hc12 (by omega) hct12
      rw [hfin_i, hfn] at hf
      cases hf
    · omega
  obtain ⟨w', hw'_i, t4', hc4', _, _⟩ :=
    A.mInv.fn_drop_only_c4 (le_of_lt hc_lt_t10) hfn hfn10
  have hfin_i' : (⟨(w'.1 + 1) % n, Nat.mod_lt _ A.state.hn⟩ : Fin n) = i := Fin.ext hw'_i
  obtain ⟨t3', hc3', _, heq3'⟩ := A.wInv.w_c4_implies_c3 w' t4' hc4'
  have heq3 : (A.state.hs i).hr t3' = (A.state.hs i).hw t3' := by rw [← hfin_i']; exact heq3'
  have hc_lt_t3' : c < t3' := by
    by_contra hge
    have hle3c : t3' ≤ c := by omega
    have hno_w := alg3_no_c7_between_c3_and_drop A (i := i)
      (hasStep_c3 hc3') (hasStep_c4 hc4')
      (fun t7' hc7' => by
        obtain ⟨t4'', _, _, hc4'', _⟩ := (A.wInv.w_line_order w').of_c7 t7' hc7'
        rw [hc4'] at hc4''; cases hc4''; omega)
      hle3c (by omega)
    obtain ⟨t6', t7', hwp', hgt3', hle7'⟩ := handshake_P4 (A.state.hs i) hle3c heq3 hne
    exact hno_w t6' t7' hwp' hgt3' hle7'
  obtain ⟨t2'', t3'', hrp'', hgt_c'', _⟩ :=
    handshake_P3 (A.state.hs i) (le_of_lt hc_lt_t3') hne heq3
  exact hno_r t2'' t3'' hrp'' hgt_c'' (by omega)

/-- **Algorithm 3 Lemma 5:** If `H_i.r ≠ H_i.w` and `FM_i = 1` at configuration `c`, and no
`Read_i` executes line 3 (`rPair`) in `(c, cEnd]`, then `M_i` is not modified on `[c, cEnd]`. -/
theorem alg3_lemma5 {n k l : ℕ} (A : Alg3Trace n k l) {i : Fin n} {c cEnd : ℕ}
    (hle : c ≤ cEnd) (hne : (A.state.hs i).hr c ≠ (A.state.hs i).hw c)
    (hfm : A.state.fmVal c i = true)
    (hno_r : ∀ t2' t3', (A.state.hs i).rPair t2' t3' → c < t3' → ¬ t3' ≤ cEnd) :
    A.state.mVal c i = A.state.mVal cEnd i := by
  by_contra hchg
  obtain ⟨w, hw_i, t14e, t16, _, hc14e, hc16, _, _, _, _⟩ := A.mInv.m_step_write hle hchg
  have hfin_i : (⟨(w.1 + 1) % n, Nat.mod_lt _ A.state.hn⟩ : Fin n) = i := Fin.ext hw_i
  obtain ⟨t13, _, t14e', _, hc13, _, hc14e', _, _, _, _, _, hfm_false, _⟩ :=
    A.mInv.fm_c13_of_c16 w t16 hc16
  rw [hc14e] at hc14e'; cases hc14e'
  have hfm13 : A.state.fmVal t13 i = false := by
    rw [← hfin_i]; exact hfm_false t13 le_rfl (by omega)
  have hc_lt_t13 : c < t13 := by
    by_contra hge
    by_cases hct16 : c < t16
    · have hf := hfm_false c (by omega) hct16
      rw [hfin_i, hfm] at hf
      cases hf
    · omega
  obtain ⟨w', hw'_i, t5', hc5', _, _⟩ :=
    A.mInv.fm_drop_only_c5 (le_of_lt hc_lt_t13) hfm hfm13
  have hfin_i' : (⟨(w'.1 + 1) % n, Nat.mod_lt _ A.state.hn⟩ : Fin n) = i := Fin.ext hw'_i
  obtain ⟨t4', hc4', _⟩ := A.wInv.w_c5_implies_c4 w' t5' hc5'
  obtain ⟨t3', hc3', _, heq3'⟩ := A.wInv.w_c4_implies_c3 w' t4' hc4'
  have heq3 : (A.state.hs i).hr t3' = (A.state.hs i).hw t3' := by rw [← hfin_i']; exact heq3'
  have hc_lt_t3' : c < t3' := by
    by_contra hge
    have hle3c : t3' ≤ c := by omega
    have hno_w := alg3_no_c7_between_c3_and_drop A (i := i)
      (hasStep_c3 hc3') (hasStep_c5 hc5')
      (fun t7' hc7' => by
        obtain ⟨_, t5'', _, _, hc5'', _, _, _, _⟩ := (A.wInv.w_line_order w').of_c7 t7' hc7'
        rw [hc5'] at hc5''; cases hc5''; omega)
      hle3c (by omega)
    obtain ⟨t6', t7', hwp', hgt3', hle7'⟩ := handshake_P4 (A.state.hs i) hle3c heq3 hne
    exact hno_w t6' t7' hwp' hgt3' hle7'
  obtain ⟨t2'', t3'', hrp'', hgt_c'', _⟩ :=
    handshake_P3 (A.state.hs i) (le_of_lt hc_lt_t3') hne heq3
  exact hno_r t2'' t3'' hrp'' hgt_c'' (by omega)

-- Helper: if `a < b` and `(a + 1) % m = (b + 1) % m` (`1 ≤ m`), then `a + m ≤ b`.
private theorem add_mod_eq_implies_add_le {a b m : ℕ} (hm : 1 ≤ m) (hab : a < b)
    (heq : (a + 1) % m = (b + 1) % m) : a + m ≤ b := by
  have hdvd : m ∣ (b - a) := by
    refine Nat.dvd_of_mod_eq_zero ?_
    have hba : b + 1 = (b - a) + (a + 1) := by omega
    conv_rhs at heq => rw [hba, Nat.add_mod]
    have hlt := Nat.mod_lt (a + 1) hm
    have hmod_le : (b - a) % m < m := Nat.mod_lt _ hm
    by_contra hne0
    have hpos : 0 < (b - a) % m := Nat.pos_of_ne_zero hne0
    have heq' : (a + 1) % m = ((b - a) % m + (a + 1) % m) % m := heq
    by_cases hsum : (b - a) % m + (a + 1) % m < m
    · rw [Nat.mod_eq_of_lt hsum] at heq'
      omega
    · have hlt2 : (b - a) % m + (a + 1) % m - m < m := by omega
      have hsub : ((b - a) % m + (a + 1) % m) % m =
          (b - a) % m + (a + 1) % m - m := by
        have h1 : (b - a) % m + (a + 1) % m = m * 1 + ((b - a) % m + (a + 1) % m - m) := by omega
        conv_lhs => rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
      rw [hsub] at heq'
      omega
  rcases hdvd with ⟨q, hq⟩
  rcases q with _ | q
  · simp at hq; omega
  · have : m ≤ m * (q + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos q)
    omega

/-- **Algorithm 3 Lemma 6:** At `C(R, 4)` of any read `r`, `G[r.vRead]` stores the initial value
`0` if `r.countAt4 = 0`, and otherwise stores `(A.state.wSteps[r.countAt4 - 1]).op.val`. -/
theorem alg3_lemma6 {n k l : ℕ} (A : Alg3Trace n k l) (r : Fin A.state.rSteps.length) :
    A.state.gVal (A.state.rSteps[r]).c4 (A.state.rSteps[r]).vRead =
      if h0 : (A.state.rSteps[r]).countAt4 = 0 then ⟨0, Nat.one_le_two_pow⟩
      else
        (A.state.wSteps[(A.state.rSteps[r]).countAt4 - 1]'
          (A.rInv.r_count_pred_c9 r (Nat.pos_of_ne_zero h0)).1).op.val := by
  by_cases h0 : (A.state.rSteps[r]).countAt4 = 0
  · simp only [h0, ↓reduceDIte]
    have hv0 : (A.state.rSteps[r]).vRead.1 = 0 := by
      have := (A.state.rSteps[r]).vRead_eq; rw [h0] at this; simpa using this
    by_contra hne
    rw [← A.state.g_init (A.state.rSteps[r]).vRead] at hne
    obtain ⟨w, t8s, _, hwv, hc8s, _, _, ht8s_c4⟩ :=
      A.mInv.g_step_write (Nat.zero_le (A.state.rSteps[r]).c4) (Ne.symm hne)
    rw [hv0] at hwv
    have hw_pos : 1 ≤ w.1 := by
      by_contra hw0
      have hwz : w.1 = 0 := by omega
      rw [hwz] at hwv
      have h4n : 1 < 4 * n := by have := A.state.hn; omega
      rw [Nat.mod_eq_of_lt h4n] at hwv
      cases hwv
    obtain ⟨ew0, hew0, hlt_c1⟩ := alg3_w_seq A (i := ⟨0, by omega⟩) (j := w) hw_pos
    obtain ⟨t9_0, hc9_0⟩ := Option.isSome_iff_exists.mp
      (A.wInv.w_c9_complete ⟨0, by omega⟩ (Option.isSome_iff_exists.mpr ⟨ew0, hew0⟩))
    have ht9_le : t9_0 ≤ ew0 :=
      (A.wInv.w_step_range ⟨0, by omega⟩ t9_0 (hasStep_c9 hc9_0)).2.1.2 ew0 hew0
    have hgt1 := (A.wInv.w_step_range w t8s (hasStep_c8s hc8s)).1
    have hlt0 := (A.rInv.r_count_spec r ⟨0, by omega⟩ t9_0 hc9_0).1 (by omega)
    have h0' : (⟨0, by omega⟩ : Fin A.state.wSteps.length).1 = 0 := rfl
    rw [h0', h0] at hlt0
    exact absurd hlt0 (Nat.not_lt_zero _)
  · simp only [h0, ↓reduceDIte]
    have hpos : 0 < (A.state.rSteps[r]).countAt4 := Nat.pos_of_ne_zero h0
    obtain ⟨hle_idx, hc9_some⟩ := A.rInv.r_count_pred_c9 r hpos
    let wLast : Fin A.state.wSteps.length := ⟨(A.state.rSteps[r]).countAt4 - 1, hle_idx⟩
    obtain ⟨t9L, hc9L⟩ := Option.isSome_iff_exists.mp hc9_some
    have hltL : wLast.1 < (A.state.rSteps[r]).countAt4 := Nat.sub_lt hpos zero_lt_one
    have ht9L_lt : t9L < (A.state.rSteps[r]).c4 := (A.rInv.r_count_spec r wLast t9L hc9L).2 hltL
    obtain ⟨_, t8eL, _, hc8eL, _, ht8eL_lt⟩ := A.wInv.w_c9_after_c8 wLast t9L hc9L
    have hv_eq : (A.state.rSteps[r]).vRead =
        ⟨(wLast.1 + 1) % (4 * n), Nat.mod_lt _ (by have := A.state.hn; omega)⟩ := by
      apply Fin.ext
      have := (A.state.rSteps[r]).vRead_eq
      have hsucc : wLast.1 + 1 = (A.state.rSteps[r]).countAt4 := Nat.sub_add_cancel hpos
      rw [this, hsucc]
    have hg_t9 : A.state.gVal t9L (A.state.rSteps[r]).vRead = (A.state.wSteps[wLast]).op.val := by
      rw [hv_eq]
      exact A.mInv.g_written_val wLast t8eL t9L hc8eL hc9L t9L (le_of_lt ht8eL_lt) le_rfl
    change A.state.gVal (A.state.rSteps[r]).c4 (A.state.rSteps[r]).vRead = (A.state.wSteps[wLast]).op.val
    by_contra hne
    rw [← hg_t9] at hne
    obtain ⟨w', t8s', t8e', hw'v, hc8s', hc8e', ht9L_t8e', ht8s'_c4⟩ :=
      A.mInv.g_step_write (le_of_lt ht9L_lt) (Ne.symm hne)
    have h4n_pos : 1 ≤ 4 * n := by have := A.state.hn; omega
    have hw_lt : wLast.1 < w'.1 := by
      rcases Nat.lt_trichotomy w'.1 wLast.1 with h1 | h1 | h1
      · obtain ⟨ew', hew', hlt_c1⟩ := alg3_w_seq A h1
        have he8' := (A.wInv.w_step_range w' t8e' (hasStep_c8e hc8e')).2.1.2 ew' hew'
        have hc9_gt := (A.wInv.w_step_range wLast t9L (hasStep_c9 hc9L)).1
        omega
      · have hfin : w' = wLast := Fin.ext h1
        rw [hfin] at hc8e'
        rw [hc8eL] at hc8e'; cases hc8e'
        omega
      · exact h1
    have hw_mod : (wLast.1 + 1) % (4 * n) = (w'.1 + 1) % (4 * n) :=
      (congrArg Fin.val hv_eq).symm.trans hw'v.symm
    have h4n_le := add_mod_eq_implies_add_le h4n_pos hw_lt hw_mod
    have hnext_lt : wLast.1 + 1 < w'.1 := by omega
    let wNext : Fin A.state.wSteps.length := ⟨wLast.1 + 1, lt_trans hnext_lt w'.isLt⟩
    obtain ⟨ewN, hewN, hlt_c1⟩ := alg3_w_seq A (i := wNext) (j := w') hnext_lt
    obtain ⟨t9N, hc9N⟩ := Option.isSome_iff_exists.mp
      (A.wInv.w_c9_complete wNext (Option.isSome_iff_exists.mpr ⟨ewN, hewN⟩))
    have ht9N_le := (A.wInv.w_step_range wNext t9N (hasStep_c9 hc9N)).2.1.2 ewN hewN
    have h8s'_gt := (A.wInv.w_step_range w' t8s' (hasStep_c8s hc8s')).1
    have hcountN := (A.rInv.r_count_spec r wNext t9N hc9N).1 (by omega)
    have hnext_eq : wNext.1 = (A.state.rSteps[r]).countAt4 := Nat.sub_add_cancel hpos
    rw [hnext_eq] at hcountN
    exact Nat.lt_irrefl _ hcountN

-- Helper: `H.hr a = H.hr b` (`a ≤ b`) when no `rPair` completes in `(a, b]`.
private theorem alg3_hr_eq_of_no_rPair (H : HandshakeTrace) {a b : ℕ} (hab : a ≤ b)
    (hno : ∀ t2 t3, H.rPair t2 t3 → a < t3 → ¬ t3 ≤ b) : H.hr a = H.hr b := by
  have hdiff : ∀ d, a + d ≤ b → H.hr a = H.hr (a + d) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : H.hr a = H.hr (a + d) := ih (by omega)
      by_cases hch : H.hr (a + d) = H.hr (a + d + 1)
      · exact h1.trans hch
      · obtain ⟨t2, hp⟩ := H.hr_change (a + d) (Ne.symm hch)
        exact False.elim (hno t2 (a + d + 1) hp (by omega) hd)
  have hsub : a + (b - a) = b := by omega
  simpa [hsub] using hdiff (b - a) (by omega)

-- Helper: if `H_i.r ≠ H_i.w` at `a` (`r.c3 ≤ a ≤ b ≤ er`), then `H_i.r ≠ H_i.w` on `[a, b]`.
private theorem alg3_hr_ne_on_interval {n k l : ℕ} (A : Alg3Trace n k l)
    (r : Fin A.state.rSteps.length) (er : ℕ) (her : (A.state.rSteps[r]).op.iv.endCfg = some er)
    {a b : ℕ} (h3a : (A.state.rSteps[r]).c3 ≤ a) (_hle_ab : a ≤ b) (hbe : b ≤ er)
    (hnea : (A.state.hs (A.state.rSteps[r]).reader).hr a ≠
      (A.state.hs (A.state.rSteps[r]).reader).hw a) :
    ∀ t, a ≤ t → t ≤ b →
      (A.state.hs (A.state.rSteps[r]).reader).hr t ≠
      (A.state.hs (A.state.rSteps[r]).reader).hw t := by
  intro t hat htb heqt
  obtain ⟨t2', t3', hp', _, h2'⟩ :=
    handshake_P3 (A.state.hs (A.state.rSteps[r]).reader) hat hnea heqt
  exact alg3_no_rPair_during_read A r
    (fun er' her' => by rw [her] at her'; cases her'; exact le_trans htb hbe)
    t2' t3' hp' (by omega) h2'

-- Helper: `FA_i = false` throughout `[R.c1, R.c6)` for any read `r`.
private theorem alg3_fa_false_before_c6 {n k l : ℕ} (A : Alg3Trace n k l)
    (r : Fin A.state.rSteps.length)
    {t : ℕ} (h1t : (A.state.rSteps[r]).c1 ≤ t) (ht6 : t < (A.state.rSteps[r]).c6) :
    A.state.faVal t (A.state.rSteps[r]).reader = false := by
  by_contra hnot
  have hfa_t : A.state.faVal t (A.state.rSteps[r]).reader = true := by
    cases h : A.state.faVal t (A.state.rSteps[r]).reader
    · exact absurd h hnot
    · rfl
  have hfa_c1 : A.state.faVal (A.state.rSteps[r]).c1 (A.state.rSteps[r]).reader = false :=
    (A.rInv.r_line_order r).fa_c1
  obtain ⟨r', hr'_eq, _, h6_t⟩ := A.rInv.fa_rise_only_c6 h1t hfa_c1 hfa_t
  rcases Nat.lt_trichotomy r'.1 r.1 with hlt | heq | hgt
  · obtain ⟨_, er', her', _⟩ := A.rInv.r_seq_reader r' r hlt hr'_eq
    have hord' := A.rInv.r_line_order r'
    have := hord'.c6_lt_c7; have := hord'.c7_lt_c8; have := hord'.c8_lt_end er' her'
    omega
  · have hfin : r' = r := Fin.ext heq
    rw [hfin] at h6_t
    omega
  · obtain ⟨_, er, her, _⟩ := A.rInv.r_seq_reader r r' hgt hr'_eq.symm
    have hord := A.rInv.r_line_order r
    have hord' := A.rInv.r_line_order r'
    have := hord.c6_lt_c7; have := hord.c7_lt_c8; have := hord.c8_lt_end er her
    have := hord'.c1_lt_c2; have := hord'.c2_lt_c3; have := hord'.c3_lt_c4
    have := hord'.c4_lt_c5s; have := hord'.c5s_le_c5e; have := hord'.c5e_lt_c6
    omega

-- Helper: `FN_i` stays `true` through `er` once complete write `w` sets it at `c13` and `H_i.r ≠ H_i.w`.
private theorem alg3_no_fn_drop_from_complete_c13 {n k l : ℕ} (A : Alg3Trace n k l)
    (r : Fin A.state.rSteps.length) (er : ℕ) (her : (A.state.rSteps[r]).op.iv.endCfg = some er)
    (w : Fin A.state.wSteps.length)
    (ew : ℕ) (hew : (A.state.wSteps[w]).op.iv.endCfg = some ew)
    (t10 t13 : ℕ) (hc10 : (A.state.wSteps[w]).c10 = some t10)
    (hc13 : (A.state.wSteps[w]).c13 = some t13)
    (ht10_13 : t10 < t13) (ht13_ew : t13 ≤ ew)
    (h3_13 : (A.state.rSteps[r]).c3 ≤ t13)
    (hne_13 : (A.state.hs (A.state.rSteps[r]).reader).hr t13 ≠
      (A.state.hs (A.state.rSteps[r]).reader).hw t13)
    (hfn13 : A.state.fnVal t13 (A.state.rSteps[r]).reader = true) :
    ∀ t, ew ≤ t → t ≤ er → A.state.fnVal t (A.state.rSteps[r]).reader = true := by
  intro t hewt hter
  by_contra hfn_not
  have hfn_t : A.state.fnVal t (A.state.rSteps[r]).reader = false := by
    cases h : A.state.fnVal t (A.state.rSteps[r]).reader
    · rfl
    · exact absurd h hfn_not
  obtain ⟨w', hw'_i, t4', hc4', hgt13, _⟩ :=
    A.mInv.fn_drop_only_c4 (le_trans ht13_ew hewt) hfn13 hfn_t
  have hfin_i' : (⟨(w'.1 + 1) % n, Nat.mod_lt _ A.state.hn⟩ : Fin n) =
      (A.state.rSteps[r]).reader := Fin.ext hw'_i
  have hw_le : w.1 ≤ w'.1 :=
    alg3_write_le_of_hasStep_lt A (hasStep_c13 hc13) (hasStep_c4 hc4') hgt13
  rcases Nat.eq_or_lt_of_le hw_le with heq_w | hlt_w
  · have hfin_w : w' = w := Fin.ext heq_w.symm
    rw [hfin_w] at hc4'
    have h4_10 := (A.wInv.w_line_order w).c4_lt_c10 t4' t10 hc4' hc10
    omega
  · obtain ⟨ew0, hew0, hlt_c1⟩ := alg3_w_seq A hlt_w
    rw [hew] at hew0; cases hew0
    obtain ⟨t3', hc3', _, heq3'⟩ := A.wInv.w_c4_implies_c3 w' t4' hc4'
    have hgt_c1 := (A.wInv.w_step_range w' t3' (hasStep_c3 hc3')).1
    have heq3 : (A.state.hs (A.state.rSteps[r]).reader).hr t3' =
        (A.state.hs (A.state.rSteps[r]).reader).hw t3' := by
      rw [← hfin_i']; exact heq3'
    exact absurd heq3
      (alg3_hr_ne_on_interval A r er her h3_13 (by omega) hter hne_13 t3' (by omega) (by omega))

/-- **Algorithm 3 Lemma 7:** If there is at least one complete `Write_i` operation `w` executing
strictly after `C(R, 4)` (`r.c4 < w.c1`) and completing before `er` (`ew ≤ er`), then
`H_i.r ≠ H_i.w` and `FN_i = 1` hold throughout `[ew, er]`. -/
theorem alg3_lemma7 {n k l : ℕ} (A : Alg3Trace n k l) (r : Fin A.state.rSteps.length)
    (er : ℕ) (her : (A.state.rSteps[r]).op.iv.endCfg = some er)
    (w : Fin A.state.wSteps.length) (hw_i : (w.1 + 1) % n = (A.state.rSteps[r]).reader.1)
    (ew : ℕ) (hew : (A.state.wSteps[w]).op.iv.endCfg = some ew)
    (hafter : (A.state.rSteps[r]).c4 < (A.state.wSteps[w]).c1) (hbefore : ew ≤ er) :
    ∀ t, ew ≤ t → t ≤ er →
      (A.state.hs (A.state.rSteps[r]).reader).hr t ≠
        (A.state.hs (A.state.rSteps[r]).reader).hw t ∧
      A.state.fnVal t (A.state.rSteps[r]).reader = true := by
  have hord := A.rInv.r_line_order r
  have hfin_i : (⟨(w.1 + 1) % n, Nat.mod_lt _ A.state.hn⟩ : Fin n) =
      (A.state.rSteps[r]).reader := Fin.ext hw_i
  obtain ⟨t3, _, t10, t13, hc3, _, hc10, hc13, ht3_9, ht9_10, ht10_13, ht13_ew,
    ⟨hhs_eq, _⟩, hfn13, _⟩ := A.wInv.w_complete_all w ew hew
  rw [hfin_i] at hhs_eq hfn13
  have ht3_gt := (A.wInv.w_step_range w t3 (hasStep_c3 hc3)).1
  have hno_r : ∀ {a b}, (A.state.rSteps[r]).c3 ≤ a → a ≤ b → b ≤ er →
      ∀ t2' t3', (A.state.hs (A.state.rSteps[r]).reader).rPair t2' t3' →
        a < t3' → ¬ t3' ≤ b := by
    intro a b h3a _ hbe t2' t3' hp' hgt hle
    exact alg3_no_rPair_during_read A r
      (fun er' her' => by rw [her] at her'; cases her'; exact hbe) t2' t3' hp' (by omega) hle
  have hne_13 : (A.state.hs (A.state.rSteps[r]).reader).hr t13 ≠
      (A.state.hs (A.state.rSteps[r]).reader).hw t13 := by
    by_cases heq3 : (A.state.hs (A.state.rSteps[r]).reader).hr t3 =
        (A.state.hs (A.state.rSteps[r]).reader).hw t3
    · obtain ⟨t7, hc7, _, _⟩ := hhs_eq heq3
      obtain ⟨t6, hc6, hwp⟩ := A.wInv.w_has_wPair w t7 hc7
      rw [hfin_i] at hwp
      have ⟨ht6_7, hw7_val⟩ := (A.state.hs (A.state.rSteps[r]).reader).wPair_spec hwp
      have ht6_gt := (A.wInv.w_step_range w t6 (hasStep_c6 hc6)).1
      have hhr67 : (A.state.hs (A.state.rSteps[r]).reader).hr t6 =
          (A.state.hs (A.state.rSteps[r]).reader).hr t7 :=
        alg3_hr_eq_of_no_rPair (A.state.hs (A.state.rSteps[r]).reader) (le_of_lt ht6_7)
          (hno_r (by have := hord.c3_lt_c4; omega) (le_of_lt ht6_7) (by omega))
      have hne7 : (A.state.hs (A.state.rSteps[r]).reader).hr t7 ≠
          (A.state.hs (A.state.rSteps[r]).reader).hw t7 := by
        rw [← hhr67, hw7_val]
        cases (A.state.hs (A.state.rSteps[r]).reader).hr t6 <;> decide
      exact alg3_hr_ne_on_interval A r er her (by have := hord.c3_lt_c4; omega)
        (by omega) (by omega) hne7 t13 (by omega) le_rfl
    · exact alg3_hr_ne_on_interval A r er her (by have := hord.c3_lt_c4; omega)
        (by omega) (by omega) heq3 t13 (by omega) le_rfl
  have hfn_fn := alg3_no_fn_drop_from_complete_c13 A r er her w ew hew t10 t13
    hc10 hc13 ht10_13 ht13_ew (by have := hord.c3_lt_c4; omega) hne_13 hfn13
  intro t hewt hter
  exact ⟨alg3_hr_ne_on_interval A r er her (by have := hord.c3_lt_c4; omega)
    (by omega) hter hne_13 t (le_trans ht13_ew hewt) le_rfl, hfn_fn t hewt hter⟩

/-- **Algorithm 3 Lemma 8:** If `H_i.r ≠ H_i.w` at `C(R, 7)` and `FN_i = 1` at `C(R, 8)`
(`R.hitLine8 = true`), then `N_i` is stable through `C(R, 9e)` and `Read_i` returns `(W_w.op).val` for
a `Write_i` operation `w` whose linearization step `C(W_w, 9)` lies in `(R.c2, R.c8)` (hence inside
`R.op.iv`). -/
theorem alg3_lemma8 {n k l : ℕ} (A : Alg3Trace n k l) (r : Fin A.state.rSteps.length)
    (er : ℕ) (her : (A.state.rSteps[r]).op.iv.endCfg = some er)
    (h8 : (A.state.rSteps[r]).hitLine8 = true) :
    ∃ w : Fin A.state.wSteps.length, ∃ t9 : ℕ,
      (A.state.wSteps[w]).c9 = some t9 ∧
      (A.state.rSteps[r]).c2 < t9 ∧ t9 < (A.state.rSteps[r]).c8 ∧
      (A.state.rSteps[r]).op.iv.contains t9 ∧ 1 ≤ t9 ∧
      (A.state.rSteps[r]).op.val = (A.state.wSteps[w]).op.val := by
  classical
  have hord := A.rInv.r_line_order r
  obtain ⟨hne7, hfn8⟩ := hord.hit8_iff.1 h8
  obtain ⟨t9s, t9e, _, _, hc8_9s, h9s_e, h9e_er, hn_val⟩ := hord.hit8_branch er her h8
  obtain ⟨⟨w0, hw0_i, t70, hc70, hc2_70, hc70_c7⟩, hle8_fn⟩ :=
    alg3_lemma2 A r er her hne7 hfn8
  obtain ⟨t12_0, hc12_0, ht12_0_c8⟩ := hle8_fn w0 hw0_i t70 hc70 hc2_70 hc70_c7
  let p : Fin A.state.wSteps.length → Bool := fun w =>
    decide ((w.1 + 1) % n = (A.state.rSteps[r]).reader.1) &&
      match (A.state.wSteps[w]).c12 with
      | none => false
      | some t12 => decide (t12 ≤ (A.state.rSteps[r]).c8)
  have hp_iff : ∀ w, p w = true ↔
      ((w.1 + 1) % n = (A.state.rSteps[r]).reader.1 ∧
        ∃ t12, (A.state.wSteps[w]).c12 = some t12 ∧ t12 ≤ (A.state.rSteps[r]).c8) := by
    intro w
    constructor
    · intro hp
      dsimp only [p] at hp
      rw [Bool.and_eq_true, decide_eq_true_eq] at hp
      cases hc : (A.state.wSteps[w]).c12 with
      | none => rw [hc] at hp; exact Bool.noConfusion hp.2
      | some t12 =>
        rw [hc, decide_eq_true_eq] at hp
        exact ⟨hp.1, t12, rfl, hp.2⟩
    · rintro ⟨h1, t12, hc, hle⟩
      dsimp only [p]
      rw [Bool.and_eq_true, decide_eq_true_eq, hc, decide_eq_true_eq]
      exact ⟨h1, hle⟩
  let S : Finset (Fin A.state.wSteps.length) := Finset.univ.filter (fun w => p w = true)
  have hne_S : S.Nonempty := ⟨w0, Finset.mem_filter.2 ⟨Finset.mem_univ _,
    (hp_iff w0).2 ⟨hw0_i, t12_0, hc12_0, le_of_lt ht12_0_c8⟩⟩⟩
  let S_idx : Finset ℕ := S.image Fin.val
  have hne_idx : S_idx.Nonempty := hne_S.image _
  obtain ⟨wStar, hwStar_mem, hwStar_eq⟩ := Finset.mem_image.1 (Finset.max'_mem S_idx hne_idx)
  have hwStar_filt := Finset.mem_filter.1 hwStar_mem
  obtain ⟨hwStar_i, t12Star, hc12Star, ht12Star_le⟩ := (hp_iff wStar).1 hwStar_filt.2
  have hw0_le : w0.1 ≤ wStar.1 := by
    have hmem0 : w0.1 ∈ S_idx := Finset.mem_image.2 ⟨w0,
      Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (hp_iff w0).2 ⟨hw0_i, t12_0, hc12_0, le_of_lt ht12_0_c8⟩⟩, rfl⟩
    have := Finset.le_max' S_idx w0.1 hmem0
    omega
  have hwStar_fin_i : (⟨(wStar.1 + 1) % n, Nat.mod_lt _ A.state.hn⟩ : Fin n) =
      (A.state.rSteps[r]).reader := Fin.ext hwStar_i
  obtain ⟨⟨t9Star, _, hc9Star, _, _, _⟩, _, _, hnStar, hfnStar⟩ :=
    A.wInv.w_c12_spec wStar t12Star hc12Star
  rw [hwStar_fin_i] at hnStar hfnStar
  have hn_t12_c8 : A.state.nVal t12Star (A.state.rSteps[r]).reader =
      A.state.nVal (A.state.rSteps[r]).c8 (A.state.rSteps[r]).reader := by
    by_contra hchg
    obtain ⟨w', hw'_i, t10', t12', hc10', hc12', hgt_t12Star, h10'_c8⟩ :=
      A.mInv.n_step_write ht12Star_le hchg
    have hlt_w : wStar.1 < w'.1 := by
      have hle_w := alg3_write_le_of_hasStep_lt A (hasStep_c12 hc12Star) (hasStep_c12 hc12') hgt_t12Star
      rcases Nat.eq_or_lt_of_le hle_w with heq | hlt
      · have hfin : w' = wStar := Fin.ext heq.symm
        rw [hfin] at hc12'; rw [hc12Star] at hc12'; cases hc12'
        omega
      · exact hlt
    by_cases ht12'_c8 : t12' ≤ (A.state.rSteps[r]).c8
    · have hmem' : w'.1 ∈ S_idx := Finset.mem_image.2 ⟨w',
        Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (hp_iff w').2 ⟨hw'_i, t12', hc12', ht12'_c8⟩⟩, rfl⟩
      have := Finset.le_max' S_idx w'.1 hmem'
      omega
    · have hfn_false := A.mInv.fn_false_in_10_12 w' t10' t12' (A.state.rSteps[r]).c8 hc10' hc12'
        (le_of_lt h10'_c8) (by omega)
      have hfin_i' : (⟨(w'.1 + 1) % n, Nat.mod_lt _ A.state.hn⟩ : Fin n) =
          (A.state.rSteps[r]).reader := Fin.ext hw'_i
      rw [hfin_i', hfn8] at hfn_false
      cases hfn_false
  have hno_r_c8_t9s : ∀ t2' t3', (A.state.hs (A.state.rSteps[r]).reader).rPair t2' t3' →
      (A.state.rSteps[r]).c8 < t3' → ¬ t3' ≤ t9s := by
    intro t2' t3' hp' h1 h2
    exact alg3_no_rPair_during_read A r
      (fun er' her' => by rw [her] at her'; cases her'; omega) t2' t3' hp'
      (by have := hord.c3_lt_c4; have := hord.c4_lt_c5s; have := hord.c5s_le_c5e
          have := hord.c5e_lt_c6; have := hord.c6_lt_c7; have := hord.c7_lt_c8; omega) h2
  have hne8 : (A.state.hs (A.state.rSteps[r]).reader).hr (A.state.rSteps[r]).c8 ≠
      (A.state.hs (A.state.rSteps[r]).reader).hw (A.state.rSteps[r]).c8 :=
    alg3_hr_ne_on_interval A r er her
      (by have := hord.c3_lt_c4; have := hord.c4_lt_c5s; have := hord.c5s_le_c5e
          have := hord.c5e_lt_c6; have := hord.c6_lt_c7; omega)
      (le_of_lt hord.c7_lt_c8) (by have := hord.c8_lt_end er her; omega) hne7 (A.state.rSteps[r]).c8
      (le_of_lt hord.c7_lt_c8) le_rfl
  have hn_c8_t9s := alg3_lemma4 A (by omega : (A.state.rSteps[r]).c8 ≤ t9s) hne8 hfn8 hno_r_c8_t9s
  have hc2_t9 : (A.state.rSteps[r]).c2 < t9Star := by
    rcases Nat.eq_or_lt_of_le hw0_le with heq | hlt
    · have hfin : wStar = w0 := Fin.ext heq.symm
      rw [hfin] at hc9Star
      have h7_9 := (A.wInv.w_line_order w0).c7_lt_c9 t70 t9Star hc70 hc9Star
      omega
    · obtain ⟨ew0, hew0, hlt_c1⟩ := alg3_w_seq A hlt
      have ht7_ew := (A.wInv.w_step_range w0 t70 (hasStep_c7 hc70)).2.1.2 ew0 hew0
      have ht9_gt := (A.wInv.w_step_range wStar t9Star (hasStep_c9 hc9Star)).1
      omega
  have hc9_lt_c8 : t9Star < (A.state.rSteps[r]).c8 := by
    obtain ⟨t9', _, hc9', _, ht9_10', ht10_12'⟩ := (A.wInv.w_c12_spec wStar t12Star hc12Star).1
    rw [hc9Star] at hc9'; cases hc9'
    omega
  have hval : (A.state.rSteps[r]).op.val = (A.state.wSteps[wStar]).op.val := by
    rw [← hn_val t9s le_rfl h9s_e, ← hn_c8_t9s, ← hn_t12_c8, hnStar]
  refine ⟨wStar, t9Star, hc9Star, hc2_t9, hc9_lt_c8, ⟨?_, ?_⟩, ?_, hval⟩
  · have := hord.start_le_c1; have := hord.c1_lt_c2; omega
  · intro er' her'
    rw [her] at her'; cases her'
    have := hord.c8_lt_end er her; omega
  · have := hord.c1_pos; have := hord.c1_lt_c2; omega

-- Helper for Lemmas 9–10: when `R.hitLine8 = false`, any write `w'` modifying `G[R.vRead]`
-- after `R.c4` (and starting at or before `er`) enforces `w₁ < w₂ < w'` with `R.c7 < ew₁`,
-- `ew₂ < w'.c1`, and `hr ≠ hw ∧ FM_i = true` throughout `[ew₂, er]`.
private theorem alg3_hit8_false_g_write_barrier {n k l : ℕ} (A : Alg3Trace n k l)
    (r : Fin A.state.rSteps.length) (er : ℕ) (her : (A.state.rSteps[r]).op.iv.endCfg = some er)
    (h8_false : (A.state.rSteps[r]).hitLine8 = false)
    {c : ℕ} (hc_ge : (A.state.rSteps[r]).c4 ≤ c) (hc_le : c ≤ er)
    (hg_chg : A.state.gVal (A.state.rSteps[r]).c4 (A.state.rSteps[r]).vRead ≠
      A.state.gVal c (A.state.rSteps[r]).vRead) :
    ∃ w' : Fin A.state.wSteps.length, ∃ (t8s' : ℕ) (w2 : Fin A.state.wSteps.length), ∃ ew2,
      (A.state.wSteps[w']).c8s = some t8s' ∧ t8s' ≤ c ∧
      (A.state.wSteps[w2]).op.iv.endCfg = some ew2 ∧
      w2.1 < w'.1 ∧ ew2 < (A.state.wSteps[w']).c1 ∧ ew2 ≤ er ∧
      (∀ t, ew2 ≤ t → t ≤ er →
        (A.state.hs (A.state.rSteps[r]).reader).hr t ≠
          (A.state.hs (A.state.rSteps[r]).reader).hw t ∧
        A.state.fmVal t (A.state.rSteps[r]).reader = true) := by
  have hord := A.rInv.r_line_order r
  obtain ⟨w', t8s', t8e', hw'v, hc8s', hc8e', hc4_lt_t8e', ht8s'_le_c⟩ :=
    A.mInv.g_step_write hc_ge hg_chg
  have h4n_pos : 1 ≤ 4 * n := by have := A.state.hn; omega
  have hcount_bound : (A.state.rSteps[r]).countAt4 + 4 * n - 1 ≤ w'.1 := by
    by_cases h0 : (A.state.rSteps[r]).countAt4 = 0
    · rw [h0]
      have hv0 : (A.state.rSteps[r]).vRead.1 = 0 := by
        have := (A.state.rSteps[r]).vRead_eq; rw [h0] at this; simpa using this
      rw [hv0] at hw'v
      have hdvd : 4 * n ∣ w'.1 + 1 := Nat.dvd_of_mod_eq_zero hw'v
      rcases hdvd with ⟨q, hq⟩
      rcases q with _ | q
      · simp at hq
      · have : 4 * n ≤ 4 * n * (q + 1) := Nat.le_mul_of_pos_right (4 * n) (Nat.succ_pos q)
        omega
    · obtain ⟨hle_idx, hc9_some⟩ := A.rInv.r_count_pred_c9 r (Nat.pos_of_ne_zero h0)
      let wLast : Fin A.state.wSteps.length := ⟨(A.state.rSteps[r]).countAt4 - 1, hle_idx⟩
      obtain ⟨t9L, hc9L⟩ := Option.isSome_iff_exists.mp hc9_some
      obtain ⟨_, t8eL, _, hc8eL, _, _⟩ := A.wInv.w_c9_after_c8 wLast t9L hc9L
      have ht9L_lt : t9L < (A.state.rSteps[r]).c4 :=
        (A.rInv.r_count_spec r wLast t9L hc9L).2 (Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one)
      have hwL_lt_w' : wLast.1 < w'.1 := by
        rcases Nat.lt_trichotomy w'.1 wLast.1 with h1 | h1 | h1
        · obtain ⟨ew', hew', hlt_c1⟩ := alg3_w_seq A h1
          have h8e_le := (A.wInv.w_step_range w' t8e' (hasStep_c8e hc8e')).2.1.2 ew' hew'
          have hc9_gt := (A.wInv.w_step_range wLast t9L (hasStep_c9 hc9L)).1
          omega
        · have hfin : w' = wLast := Fin.ext h1
          rw [hfin] at hc8e'; rw [hc8eL] at hc8e'; cases hc8e'
          omega
        · exact h1
      have hmod_eq : (wLast.1 + 1) % (4 * n) = (w'.1 + 1) % (4 * n) := by
        have hv_eq : (A.state.rSteps[r]).vRead.1 = (wLast.1 + 1) % (4 * n) := by
          have := (A.state.rSteps[r]).vRead_eq
          have hsucc : wLast.1 + 1 = (A.state.rSteps[r]).countAt4 :=
            Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
          rw [this, hsucc]
        rw [hw'v, hv_eq]
      have hmod_le := add_mod_eq_implies_add_le h4n_pos hwL_lt_w' hmod_eq
      have hsucc2 : wLast.1 + 1 = (A.state.rSteps[r]).countAt4 :=
        Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
      omega
  have hrange : (A.state.rSteps[r]).countAt4 + 1 + 2 * n ≤
      (A.state.rSteps[r]).countAt4 + 4 * n - 1 := by
    have := A.state.hn; omega
  obtain ⟨i1, i2, h_ge1, h_12, h_lt2, hi1_eq, hi2_eq⟩ :=
    round_robin_two_helped_writes A.state.hn (A.state.rSteps[r]).reader hrange
  let w1 : Fin A.state.wSteps.length := ⟨i1, by omega⟩
  let w2 : Fin A.state.wSteps.length := ⟨i2, by omega⟩
  let wc0 : Fin A.state.wSteps.length := ⟨(A.state.rSteps[r]).countAt4, by omega⟩
  have hwc0_w1 : wc0.1 < w1.1 := by
    have hw1_eq : w1.1 = i1 := rfl
    have hwc0_eq : wc0.1 = (A.state.rSteps[r]).countAt4 := rfl
    omega
  obtain ⟨ew0, hew0, hlt_c1_0⟩ := alg3_w_seq A (i := wc0) (j := w1) hwc0_w1
  obtain ⟨t9_0, hc9_0⟩ := Option.isSome_iff_exists.mp
    (A.wInv.w_c9_complete wc0 (Option.isSome_iff_exists.mpr ⟨ew0, hew0⟩))
  have hc4_le_t9_0 : (A.state.rSteps[r]).c4 ≤ t9_0 := by
    by_contra hlt
    have hbad := (A.rInv.r_count_spec r wc0 t9_0 hc9_0).1 (Nat.lt_of_not_le hlt)
    exact Nat.lt_irrefl _ hbad
  have ht9_0_le := (A.wInv.w_step_range wc0 t9_0 (hasStep_c9 hc9_0)).2.1.2 ew0 hew0
  have hafter1 : (A.state.rSteps[r]).c4 < (A.state.wSteps[w1]).c1 := by omega
  obtain ⟨ew1, hew1, hlt_c1_1⟩ := alg3_w_seq A (i := w1) (j := w2) h_12
  have hafter2 : (A.state.rSteps[r]).c4 < (A.state.wSteps[w2]).c1 := by
    obtain ⟨t9_1, hc9_1⟩ := Option.isSome_iff_exists.mp
      (A.wInv.w_c9_complete w1 (Option.isSome_iff_exists.mpr ⟨ew1, hew1⟩))
    have ht9_1_gt := (A.wInv.w_step_range w1 t9_1 (hasStep_c9 hc9_1)).1
    have ht9_1_le := (A.wInv.w_step_range w1 t9_1 (hasStep_c9 hc9_1)).2.1.2 ew1 hew1
    omega
  have hw2_w' : w2.1 < w'.1 := by
    have hw2_eq : w2.1 = i2 := rfl
    omega
  obtain ⟨ew2, hew2, hc1_w'⟩ := alg3_w_seq A (i := w2) (j := w') hw2_w'
  have ht8s'_gt := (A.wInv.w_step_range w' t8s' (hasStep_c8s hc8s')).1
  have hew2_le : ew2 ≤ er := by omega
  have hew1_le : ew1 ≤ er := by
    obtain ⟨t9_2, hc9_2⟩ := Option.isSome_iff_exists.mp
      (A.wInv.w_c9_complete w2 (Option.isSome_iff_exists.mpr ⟨ew2, hew2⟩))
    have ht9_2_gt := (A.wInv.w_step_range w2 t9_2 (hasStep_c9 hc9_2)).1
    have ht9_2_le := (A.wInv.w_step_range w2 t9_2 (hasStep_c9 hc9_2)).2.1.2 ew2 hew2
    omega
  have hlem1 := alg3_lemma7 A r er her w1 hi1_eq ew1 hew1 hafter1 hew1_le
  have hc7_lt_ew1 : (A.state.rSteps[r]).c7 < ew1 := by
    by_contra hle
    have := hord.c7_lt_c8; have := hord.c8_lt_end er her
    have h7 := hlem1 (A.state.rSteps[r]).c7 (by omega) (by omega)
    have h8 := hlem1 (A.state.rSteps[r]).c8 (by omega) (by omega)
    have htrue : (A.state.rSteps[r]).hitLine8 = true := hord.hit8_iff.2 ⟨h7.1, h8.2⟩
    rw [h8_false] at htrue; cases htrue
  have hfin_i2 : (⟨(w2.1 + 1) % n, Nat.mod_lt _ A.state.hn⟩ : Fin n) =
      (A.state.rSteps[r]).reader := Fin.ext hi2_eq
  obtain ⟨_, _, _, t13_2, _, _, _, hc13_2, _, _, _, ht13_2_ew2, _, _, hfm2⟩ :=
    A.wInv.w_complete_all w2 ew2 hew2
  rw [hfin_i2] at hfm2
  have ht13_2_gt := (A.wInv.w_step_range w2 t13_2 (hasStep_c13 hc13_2)).1
  have hfa13 : A.state.faVal t13_2 (A.state.rSteps[r]).reader = true :=
    hord.fa_c6_end t13_2 (by have := hord.c6_lt_c7; omega)
      (fun er' her' => by rw [her] at her'; cases her'; omega)
  have hrv_stable : ∃ rv < 4 * n, ∀ t j, t13_2 ≤ t → t ≤ ew2 →
      A.state.aChunks t (A.state.rSteps[r]).reader j =
        encodeChunks (alg3AnnChunks n k) k rv j := by
    refine ⟨(A.state.rSteps[r]).vRead.1, (A.state.rSteps[r]).vRead.isLt, ?_⟩
    intro t j h1t h2t
    exact A.rInv.a_stable_during_read r t j
      (by have := hord.c5e_lt_c6; have := hord.c6_lt_c7; omega)
      (fun er' her' => by rw [her] at her'; cases her'; omega)
  have hfm_ew2 : A.state.fmVal ew2 (A.state.rSteps[r]).reader = true := hfm2 hfa13 hrv_stable
  have hlem2 := alg3_lemma7 A r er her w2 hi2_eq ew2 hew2 hafter2 hew2_le
  have hfm_all : ∀ t, ew2 ≤ t → t ≤ er → A.state.fmVal t (A.state.rSteps[r]).reader = true := by
    intro t hew2_t hter
    by_contra hfm_not
    have hfm_t : A.state.fmVal t (A.state.rSteps[r]).reader = false := by
      cases h : A.state.fmVal t (A.state.rSteps[r]).reader
      · rfl
      · exact absurd h hfm_not
    obtain ⟨w3, hw3_i, t5_3, hc5_3, _, _⟩ :=
      A.mInv.fm_drop_only_c5 hew2_t hfm_ew2 hfm_t
    have hw2_lt_w3 : w2.1 < w3.1 := by
      have hle_w := alg3_write_le_of_hasStep_lt A (hasStep_c13 hc13_2) (hasStep_c5 hc5_3) (by omega)
      rcases Nat.eq_or_lt_of_le hle_w with heq | hlt
      · have hfin : w3 = w2 := Fin.ext heq.symm
        rw [hfin] at hc5_3
        have hle_ew2 := (A.wInv.w_step_range w2 t5_3 (hasStep_c5 hc5_3)).2.1.2 ew2 hew2
        omega
      · exact hlt
    obtain ⟨ew2', hew2', hlt_c1_3⟩ := alg3_w_seq A hw2_lt_w3
    rw [hew2] at hew2'; cases hew2'
    obtain ⟨t4_3, hc4_3, _⟩ := A.wInv.w_c5_implies_c4 w3 t5_3 hc5_3
    obtain ⟨t3_3, hc3_3, _, heq3_3⟩ := A.wInv.w_c4_implies_c3 w3 t4_3 hc4_3
    have ht3_3_gt := (A.wInv.w_step_range w3 t3_3 (hasStep_c3 hc3_3)).1
    have hfin_i3 : (⟨(w3.1 + 1) % n, Nat.mod_lt _ A.state.hn⟩ : Fin n) =
        (A.state.rSteps[r]).reader := Fin.ext hw3_i
    rw [hfin_i3] at heq3_3
    exact (hlem2 t3_3 (by omega) (by omega)).1 heq3_3
  refine ⟨w', t8s', w2, ew2, hc8s', ht8s'_le_c, hew2, hw2_w', hc1_w', hew2_le, ?_⟩
  intro t h1t h2t
  exact ⟨(hlem2 t h1t h2t).1, hfm_all t h1t h2t⟩

/-- **Algorithm 3 Lemma 9:** If `R.hitLine8 = false` and `R.hitLine13 = false`, then `G[R.vRead]` is
never modified during `[R.c4, R.c11e]`, so `Read_i` returns
`A.state.gVal (A.state.rSteps[r]).c4 (A.state.rSteps[r]).vRead`. -/
theorem alg3_lemma9 {n k l : ℕ} (A : Alg3Trace n k l) (r : Fin A.state.rSteps.length)
    (er : ℕ) (her : (A.state.rSteps[r]).op.iv.endCfg = some er)
    (h8_false : (A.state.rSteps[r]).hitLine8 = false)
    (h13_false : (A.state.rSteps[r]).hitLine13 = false) :
    (A.state.rSteps[r]).op.val =
      A.state.gVal (A.state.rSteps[r]).c4 (A.state.rSteps[r]).vRead := by
  have hord := A.rInv.r_line_order r
  obtain ⟨t11s, t11e, t12, t13, _, _, _, _,
    _, h11s_e, h11e_12, h12_13, h13_er, _, _, _, h13_iff, h13_val, _⟩ :=
    hord.else_branch er her h8_false
  have h11_g : A.state.gVal t11s (A.state.rSteps[r]).vRead = (A.state.rSteps[r]).op.val :=
    h13_val h13_false t11s le_rfl h11s_e
  rw [← h11_g]
  by_contra hchg
  have h4_11s : (A.state.rSteps[r]).c4 ≤ t11s := by
    have := hord.c4_lt_c5s; have := hord.c5s_le_c5e
    have := hord.c5e_lt_c6; have := hord.c6_lt_c7; have := hord.c7_lt_c8; omega
  obtain ⟨w', t8s', _, ew2, hc8s', ht8s'_le, _, _, hc1_w', _, hew2_prop⟩ :=
    alg3_hit8_false_g_write_barrier A r er her h8_false h4_11s (by omega) (Ne.symm hchg)
  have h12_lt_ew2 : t12 < ew2 := by
    by_contra hle
    have h12_p := hew2_prop t12 (by omega) (by omega)
    have h13_p := hew2_prop t13 (by omega) h13_er
    have htrue : (A.state.rSteps[r]).hitLine13 = true := h13_iff.2 ⟨h12_p.1, h13_p.2⟩
    rw [h13_false] at htrue; cases htrue
  have h8s'_gt := (A.wInv.w_step_range w' t8s' (hasStep_c8s hc8s')).1
  omega

-- Helper for Lemma 10: locates the last `c16` write setting `FM_i := 1` at or before `t13`
-- and shows `M_i` is unchanged on `[t16m, t13]` with `rversion = r.vRead.1` and `r.c6 ≤ t13m`.
private theorem alg3_last_c16_for_read {n k l : ℕ} (A : Alg3Trace n k l)
    (r : Fin A.state.rSteps.length) (er : ℕ) (her : (A.state.rSteps[r]).op.iv.endCfg = some er)
    {t12 t13 : ℕ} (hc12 : (A.state.rSteps[r]).c12 = some t12)
    (hc13 : (A.state.rSteps[r]).c13 = some t13) (h12_13 : t12 < t13) (h13_er : t13 ≤ er)
    (h3_12 : (A.state.rSteps[r]).c3 ≤ t12) (hstep12 : A.state.stepIsWriter t12 = false)
    (hne12 : (A.state.hs (A.state.rSteps[r]).reader).hr t12 ≠
      (A.state.hs (A.state.rSteps[r]).reader).hw t12)
    (hfm13 : A.state.fmVal t13 (A.state.rSteps[r]).reader = true) :
    ∃ (wm : Fin A.state.wSteps.length) (t13m t14sm t14em t16m rvm : ℕ),
      (wm.1 + 1) % n = (A.state.rSteps[r]).reader.1 ∧
      (A.state.wSteps[wm]).c13 = some t13m ∧
      (A.state.wSteps[wm]).c14s = some t14sm ∧
      (A.state.wSteps[wm]).c14e = some t14em ∧
      (A.state.wSteps[wm]).c16 = some t16m ∧
      (A.state.wSteps[wm]).rversion = some rvm ∧
      t13m < t14sm ∧ t14sm ≤ t14em ∧ t14em < t16m ∧ t16m ≤ t13 ∧
      (A.state.rSteps[r]).c6 ≤ t13m ∧
      rvm = (A.state.rSteps[r]).vRead.1 ∧
      (∀ t, t13m ≤ t → t < t16m → A.state.fmVal t (A.state.rSteps[r]).reader = false) ∧
      A.state.mVal t16m (A.state.rSteps[r]).reader =
        A.state.mVal t13 (A.state.rSteps[r]).reader := by
  classical
  have hord := A.rInv.r_line_order r
  obtain ⟨w0, hw0_i, t70, hc70, _, _⟩ :=
    alg3_lemma3 A r er her t12 t13 hc12 hc13 (by omega) h3_12 hne12 hstep12 hfm13
  obtain ⟨_, t5_0, _, _, hc5_0, _, _, _, _⟩ :=
    (A.wInv.w_line_order w0).of_c7 t70 hc70
  have hfm_c5 : A.state.fmVal t5_0 (A.state.rSteps[r]).reader = false := by
    have hfin : (⟨(w0.1 + 1) % n, Nat.mod_lt _ A.state.hn⟩ : Fin n) =
        (A.state.rSteps[r]).reader := Fin.ext hw0_i
    rw [← hfin]; exact A.mInv.fm_zero_at_c5 w0 t5_0 hc5_0
  obtain ⟨wm0, hwm0_i, t16_0, hc16_0, ht5_t16_0, ht16_0_le, hfm16_0⟩ :=
    A.mInv.fm_rise_only_c16 (by omega : t5_0 ≤ t13) hfm_c5 hfm13
  let p : Fin A.state.wSteps.length → Bool := fun w =>
    decide ((w.1 + 1) % n = (A.state.rSteps[r]).reader.1) &&
      match (A.state.wSteps[w]).c16 with
      | none => false
      | some t16 =>
        decide (t16 ≤ t13) && decide (A.state.fmVal t16 (A.state.rSteps[r]).reader = true)
  have hp_iff : ∀ w, p w = true ↔
      ((w.1 + 1) % n = (A.state.rSteps[r]).reader.1 ∧
        ∃ t16, (A.state.wSteps[w]).c16 = some t16 ∧ t16 ≤ t13 ∧
          A.state.fmVal t16 (A.state.rSteps[r]).reader = true) := by
    intro w
    constructor
    · intro hp
      dsimp only [p] at hp
      rw [Bool.and_eq_true, decide_eq_true_eq] at hp
      cases hc : (A.state.wSteps[w]).c16 with
      | none => rw [hc] at hp; exact Bool.noConfusion hp.2
      | some t16 =>
        rw [hc, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hp
        exact ⟨hp.1, t16, rfl, hp.2.1, hp.2.2⟩
    · rintro ⟨h1, t16, hc, hle, hfm⟩
      dsimp only [p]
      rw [Bool.and_eq_true, decide_eq_true_eq, hc, Bool.and_eq_true,
        decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨h1, hle, hfm⟩
  let S : Finset (Fin A.state.wSteps.length) := Finset.univ.filter (fun w => p w = true)
  have hne_S : S.Nonempty := ⟨wm0, Finset.mem_filter.2 ⟨Finset.mem_univ _,
    (hp_iff wm0).2 ⟨hwm0_i, t16_0, hc16_0, ht16_0_le, hfm16_0⟩⟩⟩
  let S_idx : Finset ℕ := S.image Fin.val
  have hne_idx : S_idx.Nonempty := hne_S.image _
  obtain ⟨wm, hwm_mem, hwm_eq⟩ := Finset.mem_image.1 (Finset.max'_mem S_idx hne_idx)
  have hwm_filt := Finset.mem_filter.1 hwm_mem
  obtain ⟨hwm_i, t16m, hc16m, ht16m_le, _⟩ := (hp_iff wm).1 hwm_filt.2
  have hfin_im : (⟨(wm.1 + 1) % n, Nat.mod_lt _ A.state.hn⟩ : Fin n) =
      (A.state.rSteps[r]).reader := Fin.ext hwm_i
  have hw0_le_wm : w0.1 ≤ wm.1 := by
    have h0_wm0 : w0.1 ≤ wm0.1 :=
      alg3_write_le_of_hasStep_lt A (hasStep_c5 hc5_0) (hasStep_c16 hc16_0) ht5_t16_0
    have hmem_wm0 : wm0.1 ∈ S_idx := Finset.mem_image.2 ⟨wm0, Finset.mem_filter.2
      ⟨Finset.mem_univ _, (hp_iff wm0).2 ⟨hwm0_i, t16_0, hc16_0, ht16_0_le, hfm16_0⟩⟩, rfl⟩
    have := Finset.le_max' S_idx wm0.1 hmem_wm0
    omega
  obtain ⟨t13m, t14sm, t14em, rvm, hc13m, hc14sm, hc14em, hrvm, ht13m_14sm, ht14sm_14em,
    ht14em_16m, hfam, hfm_false_m, _⟩ := A.mInv.fm_c13_of_c16 wm t16m hc16m
  rw [hfin_im] at hfam hfm_false_m
  have hm_t16_t13 : A.state.mVal t16m (A.state.rSteps[r]).reader =
      A.state.mVal t13 (A.state.rSteps[r]).reader := by
    by_contra hchg
    obtain ⟨w', hw'_i, t14e_m, t16', _, hc14e_m, hc16', _, _, ht16_lt, ht14e_lt⟩ :=
      A.mInv.m_step_write ht16m_le hchg
    have hwm_lt_w' : wm.1 < w'.1 := by
      have hle_w := alg3_write_le_of_hasStep_lt A (hasStep_c16 hc16m) (hasStep_c16 hc16') ht16_lt
      rcases Nat.eq_or_lt_of_le hle_w with heq | hlt
      · have hfin : w' = wm := Fin.ext heq.symm
        rw [hfin] at hc16'; rw [hc16m] at hc16'; cases hc16'
        omega
      · exact hlt
    obtain ⟨t13', t14s', t14e', _, _, _, hc14e', _, ht13_14s', ht14s_14e', _, _, hfm_false', hfm16'⟩ :=
      A.mInv.fm_c13_of_c16 w' t16' hc16'
    have hfin_i' : (⟨(w'.1 + 1) % n, Nat.mod_lt _ A.state.hn⟩ : Fin n) =
        (A.state.rSteps[r]).reader := Fin.ext hw'_i
    rw [hfin_i'] at hfm_false' hfm16'
    by_cases ht16'_le : t16' ≤ t13
    · have hmem' : w'.1 ∈ S_idx := Finset.mem_image.2 ⟨w', Finset.mem_filter.2
        ⟨Finset.mem_univ _, (hp_iff w').2 ⟨hw'_i, t16', hc16', ht16'_le, hfm16'⟩⟩, rfl⟩
      have := Finset.le_max' S_idx w'.1 hmem'
      omega
    · rw [hc14e_m] at hc14e'; cases hc14e'
      have hf13 := hfm_false' t13 (by omega) (by omega)
      rw [hfm13] at hf13; cases hf13
  have hc1_lt_t13m : (A.state.rSteps[r]).c1 < t13m := by
    have := hord.c1_lt_c2
    rcases Nat.eq_or_lt_of_le hw0_le_wm with heq | hlt
    · have hfin : wm = w0 := Fin.ext heq.symm
      rw [hfin] at hc13m
      obtain ⟨t9_0, hc9_0, _⟩ := A.wInv.w_c13_after_c9 w0 t13m hc13m
      have h7_9 := (A.wInv.w_line_order w0).c7_lt_c9 t70 t9_0 hc70 hc9_0
      omega
    · obtain ⟨ew0, hew0, hlt_c1⟩ := alg3_w_seq A hlt
      have ht7_ew := (A.wInv.w_step_range w0 t70 (hasStep_c7 hc70)).2.1.2 ew0 hew0
      have ht13m_gt := (A.wInv.w_step_range wm t13m (hasStep_c13 hc13m)).1
      omega
  have hc6_le_t13m : (A.state.rSteps[r]).c6 ≤ t13m := by
    by_contra hlt
    have hf := alg3_fa_false_before_c6 A r (by omega) (by omega : t13m < (A.state.rSteps[r]).c6)
    rw [hfam] at hf; cases hf
  obtain ⟨tRead, htRead_rng, hrvm_eq⟩ :=
    A.mInv.w_c14_readarray wm t14sm t14em rvm hc14sm hc14em hrvm
  have hchunks_eq :
      (fun j => A.state.aChunks (tRead j) ⟨(wm.1 + 1) % n, Nat.mod_lt _ A.state.hn⟩ j) =
        encodeChunks (alg3AnnChunks n k) k (A.state.rSteps[r]).vRead.1 := by
    funext j
    rw [hfin_im]
    have hrng := htRead_rng j
    exact A.rInv.a_stable_during_read r (tRead j) j (by have := hord.c5e_lt_c6; omega)
      (fun er' her' => by rw [her] at her'; cases her'; omega)
  have hrvm_val : rvm = (A.state.rSteps[r]).vRead.1 := by
    rw [hrvm_eq, hchunks_eq]
    have hlt_pow : (A.state.rSteps[r]).vRead.1 < 2 ^ (k * alg3AnnChunks n k) :=
      lt_of_lt_of_le (A.state.rSteps[r]).vRead.isLt (four_mul_le_two_pow_annChunks A.state.hk)
    exact decodeChunks_encodeChunks (alg3AnnChunks n k) hlt_pow
  exact ⟨wm, t13m, t14sm, t14em, t16m, rvm, hwm_i, hc13m, hc14sm, hc14em, hc16m, hrvm,
    ht13m_14sm, ht14sm_14em, ht14em_16m, ht16m_le, hc6_le_t13m, hrvm_val, hfm_false_m, hm_t16_t13⟩

/-- **Algorithm 3 Lemma 10:** If `R.hitLine8 = false` and `R.hitLine13 = true`, then `M_i`
received `A.state.gVal (A.state.rSteps[r]).c4 (A.state.rSteps[r]).vRead` from a guarded write with
`rversion = R.vRead.1 < 4 * n` (`[CW16-E1]`) and remained unchanged through `R.c14e`, so `Read_i`
returns `A.state.gVal (A.state.rSteps[r]).c4 (A.state.rSteps[r]).vRead`. -/
theorem alg3_lemma10 {n k l : ℕ} (A : Alg3Trace n k l) (r : Fin A.state.rSteps.length)
    (er : ℕ) (her : (A.state.rSteps[r]).op.iv.endCfg = some er)
    (h8_false : (A.state.rSteps[r]).hitLine8 = false)
    (h13_true : (A.state.rSteps[r]).hitLine13 = true) :
    (A.state.rSteps[r]).op.val =
      A.state.gVal (A.state.rSteps[r]).c4 (A.state.rSteps[r]).vRead := by
  have hord := A.rInv.r_line_order r
  obtain ⟨_, _, t12, t13, _, _, hc12, hc13,
    _, _, _, h12_13, h13_er, _, hstep12, _, h13_iff, _, h13_m⟩ :=
    hord.else_branch er her h8_false
  obtain ⟨hne12, hfm13⟩ := h13_iff.1 h13_true
  obtain ⟨t14s, _, _, _, h13_14s, h14s_e, _, hm_val⟩ := h13_m h13_true
  have h14s_m : A.state.mVal t14s (A.state.rSteps[r]).reader = (A.state.rSteps[r]).op.val :=
    hm_val t14s le_rfl h14s_e
  have h3_12 : (A.state.rSteps[r]).c3 ≤ t12 := by
    have := hord.c3_lt_c4; have := hord.c4_lt_c5s; have := hord.c5s_le_c5e
    have := hord.c5e_lt_c6; have := hord.c6_lt_c7; have := hord.c7_lt_c8; omega
  have hne13 : (A.state.hs (A.state.rSteps[r]).reader).hr t13 ≠
      (A.state.hs (A.state.rSteps[r]).reader).hw t13 :=
    alg3_hr_ne_on_interval A r er her h3_12 (by omega) h13_er hne12 t13
      (le_of_lt h12_13) le_rfl
  have hno_r_13_14s : ∀ t2' t3', (A.state.hs (A.state.rSteps[r]).reader).rPair t2' t3' →
      t13 < t3' → ¬ t3' ≤ t14s := by
    intro t2' t3' hp' h1 h2
    exact alg3_no_rPair_during_read A r
      (fun er' her' => by rw [her] at her'; cases her'; omega) t2' t3' hp' (by omega) h2
  have hm_13_14s := alg3_lemma5 A (le_of_lt h13_14s) hne13 hfm13 hno_r_13_14s
  obtain ⟨wm, t13m, t14sm, t14em, t16m, rvm, hwm_i, hc13m, _, hc14em, hc16m, hrvm,
    ht13m_14sm, ht14sm_14em, ht14em_16m, ht16m_le, hc6_le_t13m, hrvm_val,
    hfm_false_m, hm_t16_t13⟩ :=
    alg3_last_c16_for_read A r er her hc12 hc13 h12_13 h13_er h3_12 hstep12 hne12 hfm13
  have hfin_im : (⟨(wm.1 + 1) % n, Nat.mod_lt _ A.state.hn⟩ : Fin n) =
      (A.state.rSteps[r]).reader := Fin.ext hwm_i
  have hg_const_14e_16m : ∀ t, t14em ≤ t → t ≤ t16m →
      A.state.gVal t (A.state.rSteps[r]).vRead =
        A.state.gVal (A.state.rSteps[r]).c4 (A.state.rSteps[r]).vRead := by
    intro t ht1 ht2
    by_contra hchg
    have hc4_le_t : (A.state.rSteps[r]).c4 ≤ t :=
      Nat.le_trans (le_of_lt hord.c4_lt_c5s) (Nat.le_trans hord.c5s_le_c5e
        (Nat.le_trans (le_of_lt hord.c5e_lt_c6) (Nat.le_trans hc6_le_t13m
          (Nat.le_trans (le_of_lt ht13m_14sm) (Nat.le_trans ht14sm_14em ht1)))))
    have ht_le_er : t ≤ er := Nat.le_trans ht2 (Nat.le_trans ht16m_le h13_er)
    obtain ⟨w', t8s', w2, ew2, hc8s', ht8s'_le_t, hew2, hw2_lt_w', hc1_w', _, hew2_prop⟩ :=
      alg3_hit8_false_g_write_barrier A r er her h8_false hc4_le_t ht_le_er (Ne.symm hchg)
    by_cases hwm_w' : wm.1 < w'.1
    · obtain ⟨ewm, hewm, hlt_c1⟩ := alg3_w_seq A hwm_w'
      have ht16_ewm := (A.wInv.w_step_range wm t16m (hasStep_c16 hc16m)).2.1.2 ewm hewm
      have ht8s'_gt := (A.wInv.w_step_range w' t8s' (hasStep_c8s hc8s')).1
      omega
    · have hw2_lt_wm : w2.1 < wm.1 := by omega
      obtain ⟨ew2', hew2', hlt_c1⟩ := alg3_w_seq A hw2_lt_wm
      rw [hew2] at hew2'; cases hew2'
      have ht13m_gt := (A.wInv.w_step_range wm t13m (hasStep_c13 hc13m)).1
      have hfm_true := (hew2_prop t13m (by omega) (by omega)).2
      have hfm_false := hfm_false_m t13m le_rfl (by omega)
      rw [hfm_true] at hfm_false; cases hfm_false
  have hrvm_lt : rvm < 4 * n := by
    rw [hrvm_val]
    exact (A.state.rSteps[r]).vRead.isLt
  have hm_guarded := A.mInv.w_c15_guarded wm t14em t16m rvm
    (A.state.gVal (A.state.rSteps[r]).c4 (A.state.rSteps[r]).vRead) hc14em hc16m hrvm
    hrvm_lt (fun t ht1 ht2 => by
      have hrv_fin : (⟨rvm, hrvm_lt⟩ : Fin (4 * n)) = (A.state.rSteps[r]).vRead :=
        Fin.ext hrvm_val
      rw [hrv_fin]
      exact hg_const_14e_16m t ht1 ht2)
  rw [hfin_im] at hm_guarded
  rw [← h14s_m, ← hm_13_14s, ← hm_t16_t13, hm_guarded]

-- Combined read correctness helper when `R.hitLine8 = false` (Lemmas 9 and 10).
private theorem alg3_hit8_false_val {n k l : ℕ} (A : Alg3Trace n k l)
    (r : Fin A.state.rSteps.length) (er : ℕ) (her : (A.state.rSteps[r]).op.iv.endCfg = some er)
    (h8_false : (A.state.rSteps[r]).hitLine8 = false) :
    (A.state.rSteps[r]).op.val = A.state.gVal (A.state.rSteps[r]).c4 (A.state.rSteps[r]).vRead := by
  cases h13 : (A.state.rSteps[r]).hitLine13
  · exact alg3_lemma9 A r er her h8_false h13
  · exact alg3_lemma10 A r er her h8_false h13

-- Read-value linearization witness for `R.hitLine8 = true` (`rLin` = `(t9, 1)`).
private theorem alg3_read_hit8_true_correct {n k l : ℕ} (A : Alg3Trace n k l)
    (wLin : Fin A.writes.length → Option LinPt)
    (hwLin_spec : ∀ iw pw, wLin iw = some pw →
      ∃ hiw : iw.1 < A.state.wSteps.length,
        (A.state.wSteps[iw.1]'hiw).c9 = some pw.1 ∧ pw.2 = 0)
    (hwLin_of_c9 : ∀ w : Fin A.state.wSteps.length, ∀ t9, (A.state.wSteps[w]).c9 = some t9 →
      ∃ iw : Fin A.writes.length, iw.1 = w.1 ∧ wLin iw = some (t9, 0))
    (r : Fin A.state.rSteps.length) (er : ℕ) (her : (A.state.rSteps[r]).op.iv.endCfg = some er)
    (h8 : (A.state.rSteps[r]).hitLine8 = true) :
    let t9 := Classical.choose (Classical.choose_spec (alg3_lemma8 A r er her h8))
    ∃ iw pw, wLin iw = some pw ∧ LinPt.lt pw (t9, 1) ∧
      (A.state.rSteps[r]).op.val = (A.writes[iw]).val ∧
      ∀ iw' pw', wLin iw' = some pw' → LinPt.lt pw' (t9, 1) →
        iw' = iw ∨ LinPt.lt pw' pw := by
  classical
  let w := Classical.choose (alg3_lemma8 A r er her h8)
  have hw_spec := Classical.choose_spec (alg3_lemma8 A r er her h8)
  let t9 := Classical.choose hw_spec
  obtain ⟨hc9, _, _, _, _, hval⟩ := Classical.choose_spec hw_spec
  obtain ⟨iw, hiw_eq, hpw⟩ := hwLin_of_c9 w t9 hc9
  have hiw_val : (A.writes[iw]).val = (A.state.wSteps[w]).op.val :=
    congrArg RegOpRecord.val (alg3_writes_get A iw w hiw_eq)
  refine ⟨iw, (t9, 0), hpw, Or.inr ⟨rfl, Nat.zero_lt_one⟩, ?_, ?_⟩
  · rw [hiw_val]; exact hval
  · intro iw' pw' hpw' hlt'
    obtain ⟨hiw', hc9', _⟩ := hwLin_spec iw' pw' hpw'
    have hle_t9 : pw'.1 ≤ t9 := by
      rcases hlt' with h | ⟨h, _⟩ <;> omega
    rcases Nat.lt_trichotomy iw'.1 w.1 with hlt_i | _ | hgt_i
    · have hmono := A.wInv.w_c9_mono ⟨iw'.1, hiw'⟩ w pw'.1 t9 hlt_i hc9' hc9
      right; exact Or.inl hmono
    · left; apply Fin.ext; omega
    · have hmono := A.wInv.w_c9_mono w ⟨iw'.1, hiw'⟩ t9 pw'.1 hgt_i hc9 hc9'
      omega

-- Read-value linearization witness for `R.hitLine8 = false` (`rLin` = `(R.c4, 1)`).
private theorem alg3_read_hit8_false_correct {n k l : ℕ} (A : Alg3Trace n k l)
    (wLin : Fin A.writes.length → Option LinPt)
    (hwLin_spec : ∀ iw pw, wLin iw = some pw →
      ∃ hiw : iw.1 < A.state.wSteps.length,
        (A.state.wSteps[iw.1]'hiw).c9 = some pw.1 ∧ pw.2 = 0)
    (hwLin_of_c9 : ∀ w : Fin A.state.wSteps.length, ∀ t9, (A.state.wSteps[w]).c9 = some t9 →
      ∃ iw : Fin A.writes.length, iw.1 = w.1 ∧ wLin iw = some (t9, 0))
    (r : Fin A.state.rSteps.length) (er : ℕ) (her : (A.state.rSteps[r]).op.iv.endCfg = some er)
    (h8_false : (A.state.rSteps[r]).hitLine8 = false) :
    ((A.state.rSteps[r]).op.val = ⟨0, Nat.one_le_two_pow⟩ ∧
      ∀ iw pw, wLin iw = some pw → LinPt.lt ((A.state.rSteps[r]).c4, 1) pw) ∨
    (∃ iw pw, wLin iw = some pw ∧ LinPt.lt pw ((A.state.rSteps[r]).c4, 1) ∧
      (A.state.rSteps[r]).op.val = (A.writes[iw]).val ∧
      ∀ iw' pw', wLin iw' = some pw' → LinPt.lt pw' ((A.state.rSteps[r]).c4, 1) →
        iw' = iw ∨ LinPt.lt pw' pw) := by
  have hval := alg3_hit8_false_val A r er her h8_false
  have hlem6 := alg3_lemma6 A r
  have hsr4 : A.state.stepIsWriter (A.state.rSteps[r]).c4 = false :=
    (A.rInv.r_line_order r).c4_r
  by_cases h0 : (A.state.rSteps[r]).countAt4 = 0
  · simp only [h0, ↓reduceDIte] at hlem6
    left
    refine ⟨hval.trans hlem6, ?_⟩
    intro iw pw hpw
    obtain ⟨hiw, hc9, _⟩ := hwLin_spec iw pw hpw
    have hsw : A.state.stepIsWriter pw.1 = true :=
      (A.wInv.w_step_range ⟨iw.1, hiw⟩ pw.1 (hasStep_c9 hc9)).2.2.2
    have hne : pw.1 ≠ (A.state.rSteps[r]).c4 := by
      intro heq; rw [heq, hsr4] at hsw; cases hsw
    have hlt_not : ¬ pw.1 < (A.state.rSteps[r]).c4 := by
      intro hlt
      have hbad := (A.rInv.r_count_spec r ⟨iw.1, hiw⟩ pw.1 hc9).1 hlt
      change iw.1 < (A.state.rSteps[r]).countAt4 at hbad
      rw [h0] at hbad
      exact Nat.not_lt_zero _ hbad
    exact LinPt.lt_of_fst_lt (Nat.lt_of_le_of_ne (Nat.not_lt.1 hlt_not) hne.symm)
  · simp only [h0, ↓reduceDIte] at hlem6
    right
    obtain ⟨hle_idx, hc9_some⟩ := A.rInv.r_count_pred_c9 r (Nat.pos_of_ne_zero h0)
    let wLast : Fin A.state.wSteps.length := ⟨(A.state.rSteps[r]).countAt4 - 1, hle_idx⟩
    obtain ⟨t9L, hc9L⟩ := Option.isSome_iff_exists.mp hc9_some
    have ht9L_lt : t9L < (A.state.rSteps[r]).c4 :=
      (A.rInv.r_count_spec r wLast t9L hc9L).2 (Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one)
    obtain ⟨iw, hiw_eq, hpw⟩ := hwLin_of_c9 wLast t9L hc9L
    have hiw_val : (A.writes[iw]).val = (A.state.wSteps[wLast]).op.val :=
      congrArg RegOpRecord.val (alg3_writes_get A iw wLast hiw_eq)
    refine ⟨iw, (t9L, 0), hpw, LinPt.lt_of_fst_lt ht9L_lt, ?_, ?_⟩
    · rw [hiw_val]; exact hval.trans hlem6
    · intro iw' pw' hpw' hlt'
      obtain ⟨hiw', hc9', _⟩ := hwLin_spec iw' pw' hpw'
      have hsw' : A.state.stepIsWriter pw'.1 = true :=
        (A.wInv.w_step_range ⟨iw'.1, hiw'⟩ pw'.1 (hasStep_c9 hc9')).2.2.2
      have hne' : pw'.1 ≠ (A.state.rSteps[r]).c4 := by
        intro heq; rw [heq, hsr4] at hsw'; cases hsw'
      have hle_c4 : pw'.1 ≤ (A.state.rSteps[r]).c4 := by
        rcases hlt' with h | ⟨h, _⟩ <;> omega
      have hw'_lt := (A.rInv.r_count_spec r ⟨iw'.1, hiw'⟩ pw'.1 hc9').1 (by omega)
      have hw'_le_L : iw'.1 ≤ wLast.1 := by
        change iw'.1 < (A.state.rSteps[r]).countAt4 at hw'_lt
        have hwL_eq : wLast.1 = (A.state.rSteps[r]).countAt4 - 1 := rfl
        omega
      rcases Nat.eq_or_lt_of_le hw'_le_L with heq | hlt
      · left; apply Fin.ext; exact heq.trans hiw_eq.symm
      · right; exact LinPt.lt_of_fst_lt (A.wInv.w_c9_mono ⟨iw'.1, hiw'⟩ wLast pw'.1 t9L hlt hc9' hc9L)

/-- **Algorithm 3 Atomicity Theorem (`Theorem 11`):** Every valid `Alg3Trace` (with `[CW16-E1]`
guarded line 15 and `[CW16-E2]` line 13 `FM_i = 1`) implements an atomic `l`-bit SWMR register over
`k`-bit regular base registers. -/
theorem alg3_isAtomic {n k l : ℕ} (A : Alg3Trace n k l) :
    IsAtomicRegTrace (⟨0, Nat.one_le_two_pow⟩ : Fin (2 ^ l)) A.writes A.reads := by
  classical
  let wLin : Fin A.writes.length → Option LinPt := fun iw =>
    (A.state.wSteps[iw.1]'(by simpa [Alg3Trace.writes] using iw.isLt)).c9.map (fun t9 => (t9, 0))
  let rLinStep : Fin A.state.rSteps.length → Option LinPt := fun r =>
    match hcomp : (A.state.rSteps[r]).op.iv.endCfg with
    | none => none
    | some er =>
      if h8 : (A.state.rSteps[r]).hitLine8 = true then
        some (Classical.choose (Classical.choose_spec (alg3_lemma8 A r er hcomp h8)), 1)
      else
        some ((A.state.rSteps[r]).c4, 1)
  let rLin : Fin A.reads.length → Option LinPt := fun ir =>
    rLinStep ⟨ir.1, by simpa [Alg3Trace.reads] using ir.isLt⟩
  have hwLin_spec : ∀ iw pw, wLin iw = some pw →
      ∃ hiw : iw.1 < A.state.wSteps.length,
        (A.state.wSteps[iw.1]'hiw).c9 = some pw.1 ∧ pw.2 = 0 := by
    intro iw pw hpw
    have hiw : iw.1 < A.state.wSteps.length := by simpa [Alg3Trace.writes] using iw.isLt
    dsimp [wLin] at hpw
    cases hc9 : (A.state.wSteps[iw.1]'hiw).c9 with
    | none => simp [hc9] at hpw
    | some t9 =>
      simp only [hc9, Option.map_some, Option.some.injEq] at hpw
      exact ⟨hiw, by rw [← hpw]; exact hc9, by rw [← hpw]⟩
  have hwLin_of_c9 : ∀ w : Fin A.state.wSteps.length, ∀ t9, (A.state.wSteps[w]).c9 = some t9 →
      ∃ iw : Fin A.writes.length, iw.1 = w.1 ∧ wLin iw = some (t9, 0) := by
    intro w t9 hc9
    let iw : Fin A.writes.length := ⟨w.1, by simp [Alg3Trace.writes]⟩
    refine ⟨iw, rfl, ?_⟩
    change (A.state.wSteps[w]).c9.map (fun x => (x, 0)) = some (t9, 0)
    rw [hc9]; rfl
  refine ⟨{
    writes_valid := by
      intro w hw
      simp only [Alg3Trace.writes, List.mem_map] at hw
      rcases hw with ⟨ws, _, rfl⟩
      exact ws.op_isWrite
    reads_valid := by
      intro r hr
      simp only [Alg3Trace.reads, List.mem_map] at hr
      rcases hr with ⟨rs, _, rfl⟩
      exact rs.op_isRead
    writes_seq := by
      intro i j hij hj
      have hj' : j < A.state.wSteps.length := by simpa [Alg3Trace.writes] using hj
      have hi' : i < A.state.wSteps.length := Nat.lt_trans hij hj'
      have h1 : A.writes[i]'(Nat.lt_trans hij hj) = (A.state.wSteps[i]'hi').op :=
        alg3_writes_get A ⟨i, Nat.lt_trans hij hj⟩ ⟨i, hi'⟩ rfl
      have h2 : A.writes[j]'hj = (A.state.wSteps[j]'hj').op :=
        alg3_writes_get A ⟨j, hj⟩ ⟨j, hj'⟩ rfl
      rw [h1, h2]
      exact (A.wInv.w_seq i j hij hj').1
    wLin := wLin
    rLin := rLin
    w_complete_lin := by
      intro idx hcomp
      have hidx : idx.1 < A.state.wSteps.length := by simpa [Alg3Trace.writes] using idx.isLt
      have h1 : A.writes[idx] = (A.state.wSteps[idx.1]'hidx).op :=
        alg3_writes_get A idx ⟨idx.1, hidx⟩ rfl
      have hcomp' : ((A.state.wSteps[idx.1]'hidx).op.iv.endCfg).isSome := by
        rw [← h1]; exact hcomp
      have hc9 := A.wInv.w_c9_complete ⟨idx.1, hidx⟩ hcomp'
      obtain ⟨t9, ht9⟩ := Option.isSome_iff_exists.mp hc9
      have ht9' : (A.state.wSteps[idx.1]'hidx).c9 = some t9 := ht9
      dsimp [wLin]
      rw [ht9']; rfl
    r_complete_lin := by
      intro idx hcomp
      let r : Fin A.state.rSteps.length := ⟨idx.1, by simpa [Alg3Trace.reads] using idx.isLt⟩
      have h1 : A.reads[idx] = (A.state.rSteps[r]).op := alg3_reads_get A idx r rfl
      have hcomp' : ((A.state.rSteps[r]).op.iv.endCfg).isSome := by
        rw [← h1]; exact hcomp
      change (rLinStep r).isSome = true
      dsimp only [rLinStep]
      split
      · rename_i hnone
        rw [hnone] at hcomp'; cases hcomp'
      · split_ifs <;> rfl
    w_in_iv := by
      intro idx pt hpt
      obtain ⟨hidx, hc9, _⟩ := hwLin_spec idx pt hpt
      have hrange := A.wInv.w_step_range ⟨idx.1, hidx⟩ pt.1 (hasStep_c9 hc9)
      have h1 : A.writes[idx] = (A.state.wSteps[idx.1]'hidx).op :=
        alg3_writes_get A idx ⟨idx.1, hidx⟩ rfl
      rw [h1]
      exact ⟨hrange.2.1, hrange.2.2.1⟩
    r_in_iv := by
      intro idx pt hpt
      let r : Fin A.state.rSteps.length := ⟨idx.1, by simpa [Alg3Trace.reads] using idx.isLt⟩
      have h1 : A.reads[idx] = (A.state.rSteps[r]).op := alg3_reads_get A idx r rfl
      rw [h1]
      change rLinStep r = some pt at hpt
      dsimp only [rLinStep] at hpt
      split at hpt
      · cases hpt
      · rename_i er her
        split_ifs at hpt with h8
        · rw [Option.some.injEq] at hpt
          have hspec := Classical.choose_spec (Classical.choose_spec (alg3_lemma8 A r er her h8))
          rw [← hpt]
          exact ⟨hspec.2.2.2.1, hspec.2.2.2.2.1⟩
        · rw [Option.some.injEq] at hpt
          have hord := A.rInv.r_line_order r
          rw [← hpt]
          refine ⟨⟨?_, fun er' her' => ?_⟩, ?_⟩
          · have := hord.start_le_c1; have := hord.c1_lt_c2; have := hord.c2_lt_c3
            have := hord.c3_lt_c4; omega
          · rw [her] at her'; cases her'
            have := hord.c4_lt_c5s; have := hord.c5s_le_c5e; have := hord.c5e_lt_c6
            have := hord.c6_lt_c7; have := hord.c7_lt_c8; have := hord.c8_lt_end er her; omega
          · have := hord.c1_pos; have := hord.c1_lt_c2; have := hord.c2_lt_c3
            have := hord.c3_lt_c4; omega
    w_mono := by
      intro i j pi pj hij hpi hpj
      obtain ⟨hi, hc9i, _⟩ := hwLin_spec i pi hpi
      obtain ⟨hj, hc9j, _⟩ := hwLin_spec j pj hpj
      exact LinPt.lt_of_fst_lt (A.wInv.w_c9_mono ⟨i.1, hi⟩ ⟨j.1, hj⟩ pi.1 pj.1 hij hc9i hc9j)
    rw_disjoint := by
      intro iw pw ir pr hpw hpr heq
      obtain ⟨_, _, h0⟩ := hwLin_spec iw pw hpw
      let r : Fin A.state.rSteps.length := ⟨ir.1, by simpa [Alg3Trace.reads] using ir.isLt⟩
      change rLinStep r = some pr at hpr
      dsimp only [rLinStep] at hpr
      split at hpr
      · cases hpr
      · split_ifs at hpr
        · rw [Option.some.injEq] at hpr
          have h1 : pr.2 = 1 := by rw [← hpr]
          rw [← heq, h0] at h1
          cases h1
        · rw [Option.some.injEq] at hpr
          have h1 : pr.2 = 1 := by rw [← hpr]
          rw [← heq, h0] at h1
          cases h1
    read_correct := by
      intro ir pr hpr
      let r : Fin A.state.rSteps.length := ⟨ir.1, by simpa [Alg3Trace.reads] using ir.isLt⟩
      have h1 : (A.reads[ir]).val = (A.state.rSteps[r]).op.val :=
        congrArg RegOpRecord.val (alg3_reads_get A ir r rfl)
      rw [h1]
      change rLinStep r = some pr at hpr
      dsimp only [rLinStep] at hpr
      split at hpr
      · cases hpr
      · rename_i er her
        split_ifs at hpr with h8
        · rw [Option.some.injEq] at hpr
          rw [← hpr]
          right
          exact alg3_read_hit8_true_correct A wLin hwLin_spec hwLin_of_c9 r er her h8
        · rw [Option.some.injEq] at hpr
          rw [← hpr]
          have h8f : (A.state.rSteps[r]).hitLine8 = false := by
            cases h : (A.state.rSteps[r]).hitLine8
            · rfl
            · exact absurd h h8
          exact alg3_read_hit8_false_correct A wLin hwLin_spec hwLin_of_c9 r er her h8f
  }⟩

/-- Worst-case `k`-bit regular base-register accesses performed by `Read_i` in Algorithm 3
(`3` preamble steps + `ReadCounter(V)` + `writearray(A_i)` + `FA_i, h, FN_i` + at most `2` value
arrays `G[version]`/`M_i` and line `12–13` checks). -/
def alg3ReadSteps {n k l : ℕ} (A : Alg3Trace n k l) : ℕ :=
  2 * ceilDiv l k + alg3AnnChunks n k + A.state.vCounter.layout.height + 10

/-- Worst-case `k`-bit regular base-register accesses performed by `Write` in Algorithm 3
(`ReadCounter(V)` + `Increment(V)` + `readarray(A_i)` + up to `4` value arrays `G[v], N_i, G[rv],
M_i` + control/handshake flags). -/
def alg3WriteSteps {n k l : ℕ} (A : Alg3Trace n k l) : ℕ :=
  4 * ceilDiv l k + alg3AnnChunks n k + 3 * A.state.vCounter.layout.height + 11

/-- Total `k`-bit regular base-register count used by Algorithm 3: `4n` `G` buffers + `2n`
`N_i`/`M_i` buffers (`6n * ⌈l/k⌉`), `n` `A_i` announcement arrays (`n * alg3AnnChunks n k`), `5n`
flag/handshake registers, and the modulo-`4n` counter `V`. -/
def alg3TotalSpace {n k l : ℕ} (A : Alg3Trace n k l) : ℕ :=
  6 * n * ceilDiv l k + n * alg3AnnChunks n k + 5 * n + A.state.vCounter.layout.totalNodes

/-- **Algorithm 3 Step Bound (`Theorem 11`):** Every `Read_i` and `Write` in Algorithm 3 accesses at
most `4 * ⌈l / k⌉ + 4 * ⌈⌈log₂(4n)⌉ / k⌉ + 14` regular `k`-bit base registers. -/
theorem alg3_step_bound {n k l : ℕ} (A : Alg3Trace n k l) :
    alg3ReadSteps A ≤ 4 * ceilDiv l k + 4 * alg3AnnChunks n k + 14 ∧
    alg3WriteSteps A ≤ 4 * ceilDiv l k + 4 * alg3AnnChunks n k + 14 := by
  have hc : A.state.vCounter.layout.height ≤ alg3AnnChunks n k + 1 := by
    simpa [alg3AnnChunks] using modCounter_step_bound A.state.vCounter
  unfold alg3ReadSteps alg3WriteSteps
  omega

/-- **Algorithm 3 Space Bound (`Theorem 11`):** Algorithm 3 uses at most
`6 * n * ⌈l / k⌉ + n * ⌈⌈log₂(4n)⌉ / k⌉ + 5 * n + 4 * ⌈(8 * n) / 2^k⌉` regular `k`-bit base
registers (`≤ 6 * n * ⌈l / k⌉ + n * ⌈⌈log₂(4n)⌉ / k⌉ + 21 * n` since `2 ≤ 2^k`). -/
theorem alg3_space_bound {n k l : ℕ} (A : Alg3Trace n k l) :
    alg3TotalSpace A ≤ 6 * n * ceilDiv l k + n * alg3AnnChunks n k + 5 * n +
      4 * ceilDiv (8 * n) (2 ^ k) ∧
    alg3TotalSpace A ≤ 6 * n * ceilDiv l k + n * alg3AnnChunks n k + 21 * n := by
  have hmc : A.state.vCounter.layout.totalNodes ≤ 4 * ceilDiv (2 * (4 * n)) (2 ^ k) :=
    modCounter_space_bound A.state.vCounter
  have h8n : 2 * (4 * n) = 8 * n := by omega
  rw [h8n] at hmc
  have h2k : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) A.state.hk
    simpa using this
  have hceil : ceilDiv (8 * n) (2 ^ k) ≤ 4 * n := by
    refine (ceilDiv_le_iff (by omega)).2 ?_
    nlinarith
  unfold alg3TotalSpace
  omega

/-! ### Section 3: Combined Step-Optimal Wait-Free Atomic Register (`Alg 2 + Alg 3`) -/

/-- Regime selector for the combined step-optimal construction: uses Algorithm 2 (`m = 2 ^ l`)
whenever `2 ^ (2 * l) ≤ n`, and uses Algorithm 3 whenever `n < 2 ^ (2 * l)`. -/
def algOptUsesAlg2 (n l : ℕ) : Bool :=
  decide (2 ^ (2 * l) ≤ n)

/-- Exact base-2 ceiling logarithm of `2 ^ l`: `ceilLog2 (2 ^ l) = l`. -/
theorem ceilLog2_two_pow (l : ℕ) : ceilLog2 (2 ^ l) = l := by
  unfold ceilLog2
  have hle : Nat.clog 2 (2 ^ l) ≤ l := Nat.clog_le_of_le_pow le_rfl
  have hge : l ≤ Nat.clog 2 (2 ^ l) := by
    by_contra hnot
    have hlt : Nat.clog 2 (2 ^ l) + 1 ≤ l := Nat.lt_of_not_le hnot
    have hpow : 2 ^ (Nat.clog 2 (2 ^ l) + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hlt
    have hclog : 2 ^ l ≤ 2 ^ Nat.clog 2 (2 ^ l) := Nat.le_pow_clog (by decide : 1 < 2) (2 ^ l)
    have hpos : 1 ≤ 2 ^ Nat.clog 2 (2 ^ l) := Nat.one_le_two_pow
    rw [pow_succ'] at hpow
    omega
  omega

/-- Combined step-optimal `l`-bit wait-free atomic SWMR register implementation over `k`-bit
regular base registers (`n` readers): uses Algorithm 2 (`m = 2 ^ l`) when `2 ^ (2 * l) ≤ n`, and
uses Algorithm 3 when `n < 2 ^ (2 * l)`. -/
inductive StepOptRegTrace (n k l : ℕ) where
  -- Small-value regime (`2 ^ (2 * l) ≤ n`): use Algorithm 2 with `m = 2 ^ l`.
  | alg2 (hn : 1 ≤ n) (hl : 1 ≤ l) (hreg : 2 ^ (2 * l) ≤ n) (A : Alg2Trace n (2 ^ l) k)
  -- Large-value regime (`n < 2 ^ (2 * l)`): use Algorithm 3.
  | alg3 (hl : 1 ≤ l) (hreg : n < 2 ^ (2 * l)) (A : Alg3Trace n k l)

/-- High-level write operations of a `StepOptRegTrace`. -/
def StepOptRegTrace.writes {n k l : ℕ} :
    StepOptRegTrace n k l → List (RegOpRecord n (Fin (2 ^ l)))
  | .alg2 _ _ _ A => A.atomic.writes
  | .alg3 _ _ A => A.writes

/-- High-level read operations of a `StepOptRegTrace`. -/
def StepOptRegTrace.reads {n k l : ℕ} :
    StepOptRegTrace n k l → List (RegOpRecord n (Fin (2 ^ l)))
  | .alg2 _ _ _ A => A.atomic.reads
  | .alg3 _ _ A => A.reads

/-- Worst-case `k`-bit regular base-register accesses per high-level operation in a
`StepOptRegTrace`. -/
def StepOptRegTrace.maxOpSteps {n k l : ℕ} : StepOptRegTrace n k l → ℕ
  | .alg2 _ _ _ A => A.layout.height
  | .alg3 _ _ A => max (alg3ReadSteps A) (alg3WriteSteps A)

/-- Total `k`-bit regular base-register count used by a `StepOptRegTrace`. -/
def StepOptRegTrace.totalSpace {n k l : ℕ} : StepOptRegTrace n k l → ℕ
  | .alg2 _ _ _ A => A.layout.totalNodes
  | .alg3 _ _ A => alg3TotalSpace A

/-- **Small-Value Regime (`2 ^ (2 * l) ≤ n`):** Algorithm 2 (`m = 2 ^ l`) is atomic with
`≤ 2 * ⌈l / k⌉ + 1` steps per operation and `≤ 4 * n ≤ 4 * n * ⌈l / k⌉` base registers. -/
theorem alg2_regime_optimal {n k l : ℕ} (_hn : 1 ≤ n) (hl : 1 ≤ l)
    (hreg : 2 ^ (2 * l) ≤ n) (A : Alg2Trace n (2 ^ l) k) :
    IsAtomicRegTrace (⟨0, Nat.one_le_two_pow⟩ : Fin (2 ^ l)) A.atomic.writes A.atomic.reads ∧
    A.layout.height ≤ 2 * ceilDiv l k + 1 ∧
    A.layout.totalNodes ≤ 4 * n ∧
    A.layout.totalNodes ≤ 4 * n * ceilDiv l k := by
  have hatom : IsAtomicRegTrace (⟨0, Nat.one_le_two_pow⟩ : Fin (2 ^ l))
      A.atomic.writes A.atomic.reads := alg2_isAtomic A
  have hstep : A.layout.height ≤ 2 * ceilDiv l k + 1 := by
    have h0 := alg2_step_bound A
    rwa [ceilLog2_two_pow l] at h0
  have hsp0 := alg2_space_bound A
  have h2k : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) A.hk
    simpa using this
  have hdiv : ceilDiv (2 * 2 ^ l) (2 ^ k) ≤ 2 ^ l :=
    (ceilDiv_le_iff (Nat.pow_pos (by decide))).2 (Nat.mul_le_mul_right (2 ^ l) h2k)
  have hsq : (ceilDiv (2 * 2 ^ l) (2 ^ k)) ^ 2 ≤ 2 ^ (2 * l) := by
    calc
      (ceilDiv (2 * 2 ^ l) (2 ^ k)) ^ 2 ≤ (2 ^ l) ^ 2 := Nat.pow_le_pow_left hdiv 2
      _ = 2 ^ (l * 2) := (pow_mul 2 l 2).symm
      _ = 2 ^ (2 * l) := by rw [Nat.mul_comm l 2]
  have hspace4n : A.layout.totalNodes ≤ 4 * n := by omega
  have hc : 1 ≤ ceilDiv l k := one_le_ceilDiv hl A.hk
  have hspace4nc : A.layout.totalNodes ≤ 4 * n * ceilDiv l k := by
    nlinarith [hc, hspace4n]
  exact ⟨hatom, hstep, hspace4n, hspace4nc⟩

/-- **Large-Value Regime (`n < 2 ^ (2 * l)`):** Algorithm 3 is atomic with
`≤ 12 * ⌈l / k⌉ + 22` steps per operation and `≤ 31 * n * ⌈l / k⌉` base registers. -/
theorem alg3_regime_optimal {n k l : ℕ} (hl : 1 ≤ l)
    (hreg : n < 2 ^ (2 * l)) (A : Alg3Trace n k l) :
    IsAtomicRegTrace (⟨0, Nat.one_le_two_pow⟩ : Fin (2 ^ l)) A.writes A.reads ∧
    max (alg3ReadSteps A) (alg3WriteSteps A) ≤ 12 * ceilDiv l k + 22 ∧
    alg3TotalSpace A ≤ 31 * n * ceilDiv l k := by
  have hatom := alg3_isAtomic A
  have hclogn : ceilLog2 n ≤ 2 * l := Nat.clog_le_of_le_pow (le_of_lt hreg)
  have hclog4n : ceilLog2 (4 * n) ≤ 2 * l + 2 := by
    rw [ceilLog2_four_mul A.state.hn]
    omega
  have hmul : 2 * l + 2 ≤ k * (2 * ceilDiv l k + 2) := by
    have hq : l ≤ k * ceilDiv l k := le_mul_ceilDiv l A.state.hk
    have hk1 := A.state.hk
    nlinarith
  have hann : alg3AnnChunks n k ≤ 2 * ceilDiv l k + 2 := by
    unfold alg3AnnChunks
    exact le_trans (ceilDiv_mono_left hclog4n) ((ceilDiv_le_iff A.state.hk).2 hmul)
  obtain ⟨hr, hw⟩ := alg3_step_bound A
  have hstep : max (alg3ReadSteps A) (alg3WriteSteps A) ≤ 12 * ceilDiv l k + 22 := by
    have hr' : alg3ReadSteps A ≤ 12 * ceilDiv l k + 22 := by omega
    have hw' : alg3WriteSteps A ≤ 12 * ceilDiv l k + 22 := by omega
    exact max_le hr' hw'
  have hsp := (alg3_space_bound A).2
  have hc : 1 ≤ ceilDiv l k := one_le_ceilDiv hl A.state.hk
  have hn := A.state.hn
  have hspace : alg3TotalSpace A ≤ 31 * n * ceilDiv l k := by
    nlinarith
  exact ⟨hatom, hstep, hspace⟩

/-- **Combined Step-Optimal Register Theorem:** Every valid `StepOptRegTrace n k l` implements a
wait-free atomic `l`-bit SWMR register over `k`-bit regular base registers with worst-case
operation complexity `≤ 12 * ⌈l / k⌉ + 22` (`O(⌈l / k⌉)`) and space `≤ 31 * n * ⌈l / k⌉`
(`O(n * ⌈l / k⌉)`). -/
theorem combined_step_optimal_register {n k l : ℕ} (R : StepOptRegTrace n k l) :
    IsAtomicRegTrace (⟨0, Nat.one_le_two_pow⟩ : Fin (2 ^ l)) R.writes R.reads ∧
    R.maxOpSteps ≤ 12 * ceilDiv l k + 22 ∧
    R.totalSpace ≤ 31 * n * ceilDiv l k := by
  cases R with
  | alg2 hn hl hreg A =>
    obtain ⟨hatom, hstep, _, hspace⟩ := alg2_regime_optimal hn hl hreg A
    refine ⟨hatom, ?_, ?_⟩
    · change A.layout.height ≤ 12 * ceilDiv l k + 22
      omega
    · change A.layout.totalNodes ≤ 31 * n * ceilDiv l k
      have hk := A.hk
      have hc := one_le_ceilDiv hl hk
      nlinarith
  | alg3 hl hreg A =>
    exact alg3_regime_optimal hl hreg A

/-! ### Section 4: Lower Bounds (`Theorem 12`, Pure `ℕ`, `NC-03`) -/

/-- Information-theoretic read-step lower bound: any cell-probe read tree of depth `≤ r` over `s`
`k`-bit registers recovering all `2 ^ l` values in `Fin (2 ^ l)` satisfies `⌈l / k⌉ ≤ r` (and
`l ≤ r` when `k = 1`). -/
theorem read_tree_depth_lower_bound {s k l r : ℕ} (hk : 1 ≤ k)
    (tree : CellProbeTree s (Fin (2 ^ k)) (Fin (2 ^ l)))
    (hdepth : tree.HasDepthLe r)
    (hsurj : ∀ v : Fin (2 ^ l), ∃ mem : Fin s → Fin (2 ^ k), tree.eval mem = v) :
    ceilDiv l k ≤ r ∧ (k = 1 → l ≤ r) := by
  obtain ⟨S, hScard, hSmem⟩ := CellProbeTree.card_range_le_pow hdepth
  have huniv : (Finset.univ : Finset (Fin (2 ^ l))) ⊆ S := by
    intro v _
    obtain ⟨mem, rfl⟩ := hsurj v
    exact hSmem mem
  have hcard : 2 ^ l ≤ Fintype.card (Fin (2 ^ k)) ^ r := by
    calc
      2 ^ l = (Finset.univ : Finset (Fin (2 ^ l))).card := by simp
      _ ≤ S.card := Finset.card_le_card huniv
      _ ≤ Fintype.card (Fin (2 ^ k)) ^ r := hScard
  have hpow : 2 ^ l ≤ 2 ^ (k * r) := by
    simpa [Fintype.card_fin, pow_mul] using hcard
  have hmul : l ≤ k * r := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 hpow
  refine ⟨(ceilDiv_le_iff hk).2 hmul, ?_⟩
  intro hk1
  subst hk1
  simpa using hmul

/-- Set of `D`-register `k`-bit memory states differing from `initMem` in at most `u` entries. -/
abbrev BoundedDiffVec (D k u : ℕ) (initMem : Fin D → Fin (2 ^ k)) : Type :=
  { mem : Fin D → Fin (2 ^ k) // (Finset.univ.filter (fun d => mem d ≠ initMem d)).card ≤ u }

-- Cardinality of `{w : Fin (2 ^ k) // w ≠ a}` is `2 ^ k - 1`.
private theorem card_fin_ne {k : ℕ} (a : Fin (2 ^ k)) :
    Fintype.card { w : Fin (2 ^ k) // w ≠ a } = 2 ^ k - 1 := by
  let e : { w : Fin (2 ^ k) // w ≠ a } ≃ ↑(Finset.univ.erase a) :=
    { toFun := fun ⟨w, hw⟩ => ⟨w, Finset.mem_erase.2 ⟨hw, Finset.mem_univ _⟩⟩
      invFun := fun ⟨w, hw⟩ => ⟨w, (Finset.mem_erase.1 hw).1⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have heq : Fintype.card { w : Fin (2 ^ k) // w ≠ a } = (Finset.univ.erase a).card := by
    rw [Fintype.card_congr e, Fintype.card_coe]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]

/-- Exact Hamming-ball cardinality bound: the number of `D`-register `k`-bit memory states differing
from `initMem` in at most `u` registers is at most `∑ j ∈ Finset.range (u + 1), D.choose j *
(2 ^ k - 1) ^ j`. -/
theorem card_boundedDiffVec_le (D k u : ℕ) (initMem : Fin D → Fin (2 ^ k)) :
    Fintype.card (BoundedDiffVec D k u initMem) ≤
      ∑ j ∈ Finset.range (u + 1), D.choose j * (2 ^ k - 1) ^ j := by
  let Target :=
    (j : Fin (u + 1)) ×
      (S : ↑(Finset.powersetCard j.1 (Finset.univ : Finset (Fin D)))) ×
        ((d : S.1) → { w : Fin (2 ^ k) // w ≠ initMem d.1 })
  let encode : BoundedDiffVec D k u initMem → Target := fun ⟨mem, hle⟩ =>
    let S : Finset (Fin D) := Finset.univ.filter (fun d => mem d ≠ initMem d)
    ⟨⟨S.card, Nat.lt_succ_of_le hle⟩,
      ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ S, rfl⟩⟩,
      fun d => ⟨mem d.1, (Finset.mem_filter.1 d.2).2⟩⟩
  let decode : Target → (Fin D → Fin (2 ^ k)) := fun ⟨_, ⟨S, _⟩, vals⟩ d =>
    if h : d ∈ S then (vals ⟨d, h⟩).1 else initMem d
  have hdec : ∀ x : BoundedDiffVec D k u initMem, decode (encode x) = x.1 := by
    rintro ⟨mem, hle⟩
    funext d
    dsimp [encode, decode]
    by_cases hd : mem d ≠ initMem d
    · have hmem : d ∈ Finset.univ.filter (fun d' => mem d' ≠ initMem d') :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩
      split_ifs with h
      · rfl
      · exact absurd hmem h
    · have hmem : d ∉ Finset.univ.filter (fun d' => mem d' ≠ initMem d') := by
        simp [hd]
      split_ifs with h
      · exact absurd h hmem
      · exact (not_ne_iff.1 hd).symm
  have hinj : Function.Injective encode := by
    intro x y hxy
    apply Subtype.ext
    rw [← hdec x, ← hdec y, hxy]
  have hle_card : Fintype.card (BoundedDiffVec D k u initMem) ≤ Fintype.card Target :=
    Fintype.card_le_of_injective encode hinj
  have hcard_target : Fintype.card Target =
      ∑ j ∈ Finset.range (u + 1), D.choose j * (2 ^ k - 1) ^ j := by
    have h1 : ∀ j : Fin (u + 1),
        Fintype.card ((S : ↑(Finset.powersetCard j.1 (Finset.univ : Finset (Fin D)))) ×
          ((d : S.1) → { w : Fin (2 ^ k) // w ≠ initMem d.1 })) =
          D.choose j.1 * (2 ^ k - 1) ^ j.1 := by
      intro j
      rw [Fintype.card_sigma]
      have hterm : ∀ S : ↑(Finset.powersetCard j.1 (Finset.univ : Finset (Fin D))),
          Fintype.card ((d : S.1) → { w : Fin (2 ^ k) // w ≠ initMem d.1 }) =
            (2 ^ k - 1) ^ j.1 := by
        intro S
        rw [Fintype.card_pi]
        have hfac : ∀ d : S.1, Fintype.card { w : Fin (2 ^ k) // w ≠ initMem d.1 } = 2 ^ k - 1 :=
          fun d => card_fin_ne (initMem d.1)
        simp only [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        rw [(Finset.mem_powersetCard.1 S.2).2]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
        Finset.card_fin, smul_eq_mul]
    calc
      Fintype.card Target = ∑ j : Fin (u + 1),
          Fintype.card ((S : ↑(Finset.powersetCard j.1 (Finset.univ : Finset (Fin D)))) ×
            ((d : S.1) → { w : Fin (2 ^ k) // w ≠ initMem d.1 })) := Fintype.card_sigma
      _ = ∑ j : Fin (u + 1), D.choose j.1 * (2 ^ k - 1) ^ j.1 := by
          refine Finset.sum_congr rfl (fun j _ => h1 j)
      _ = ∑ j ∈ Finset.range (u + 1), D.choose j * (2 ^ k - 1) ^ j := by
          exact (Finset.sum_range (fun j => D.choose j * (2 ^ k - 1) ^ j)).symm
  exact hcard_target ▸ hle_card

/-- Pure-`ℕ` binomial helper replacing false naive monotonicity: whenever `j ≤ u ≤ m`,
`m.choose j ≤ m.choose u * u.choose j`. -/
theorem choose_le_choose_mul_choose {m j u : ℕ} (hju : j ≤ u) (hum : u ≤ m) :
    m.choose j ≤ m.choose u * u.choose j := by
  rw [Nat.choose_mul hju]
  have hpos : 0 < (m - j).choose (u - j) := Nat.choose_pos (by omega)
  exact Nat.le_mul_of_pos_right _ hpos

/-- **Negative Control (`NC-03`, pure-`ℕ` monotonicity refutation):** `j ≤ u` does NOT imply
`D.choose j ≤ D.choose u`: at `D = 10, j = 5, u = 9`, `10.choose 5 = 252 > 10 = 10.choose 9`.
The pure-`ℕ` proof uses `choose_le_choose_mul_choose` (`D.choose j ≤ D.choose u * u.choose j`)
via `Nat.choose_mul` instead. -/
theorem thm12_naive_choose_monotone_refuted :
    Nat.choose 10 5 = 252 ∧ Nat.choose 10 9 = 10 ∧ Nat.choose 10 9 < Nat.choose 10 5 ∧
    ∀ m j u : ℕ, j ≤ u → u ≤ m → m.choose j ≤ m.choose u * u.choose j := by
  refine ⟨by decide, by decide, by decide, fun m j u hju hum => choose_le_choose_mul_choose hju hum⟩

/-- Abstract model of a `D`-register, `k`-bit-per-register regular 1R1W implementation of an
`l`-bit register whose `Write(v)` updates at most `u` distinct base registers starting from a
quiescent state `initMem` and is decoded by a quiescent cell-probe read tree `reader`. -/
structure Regular1R1WImpl (D k l u : ℕ) where
  -- Base-register width `k ≥ 1`, value width `l ≥ 1`, and write-step bound `u ≥ 1`.
  hk : 1 ≤ k
  hl : 1 ≤ l
  hu : 1 ≤ u
  -- Initial quiescent base-register memory configuration.
  initMem : Fin D → Fin (2 ^ k)
  -- Post-write quiescent memory after `Write(v)` from `initMem`.
  postWriteMem : Fin (2 ^ l) → Fin D → Fin (2 ^ k)
  -- Worst-case write step bound: `Write(v)` modifies at most `u` base registers.
  write_diff_le : ∀ v : Fin (2 ^ l),
    (Finset.univ.filter (fun d => postWriteMem v d ≠ initMem d)).card ≤ u
  -- Quiescent cell-probe read tree recovering every written `v : Fin (2 ^ l)`.
  reader : CellProbeTree D (Fin (2 ^ k)) (Fin (2 ^ l))
  -- Quiescent read correctness after `Write(v)`.
  reader_correct : ∀ v : Fin (2 ^ l), reader.eval (postWriteMem v) = v

/-- Injectivity of `R.postWriteMem` and global information capacity `l / k ≤ D`. -/
theorem regular1R1W_div_le_space {D k l u : ℕ} (R : Regular1R1WImpl D k l u) :
    Function.Injective R.postWriteMem ∧ l / k ≤ D := by
  have hinj : Function.Injective R.postWriteMem := by
    intro v₁ v₂ h
    rw [← R.reader_correct v₁, h, R.reader_correct v₂]
  have hcard : 2 ^ l ≤ 2 ^ (k * D) := by
    calc
      2 ^ l = Fintype.card (Fin (2 ^ l)) := (Fintype.card_fin _).symm
      _ ≤ Fintype.card (Fin D → Fin (2 ^ k)) := Fintype.card_le_of_injective R.postWriteMem hinj
      _ = (2 ^ k) ^ D := by simp
      _ = 2 ^ (k * D) := (pow_mul 2 k D).symm
  have hle : l ≤ k * D := (Nat.pow_le_pow_iff_right (a := 2) (by decide)).1 hcard
  have hdiv : l / k ≤ D := Nat.div_le_of_le_mul hle
  exact ⟨hinj, hdiv⟩

/-- Binomial lower-bound counting step in pure `ℕ`: whenever `u ≤ D`, every `Regular1R1WImpl`
satisfies `2 ^ l ≤ D.choose u * 2 ^ (k * u)`. -/
theorem two_pow_l_le_choose_mul_two_pow {D k l u : ℕ} (R : Regular1R1WImpl D k l u)
    (huD : u ≤ D) : 2 ^ l ≤ D.choose u * 2 ^ (k * u) := by
  let emb : Fin (2 ^ l) → BoundedDiffVec D k u R.initMem :=
    fun v => ⟨R.postWriteMem v, R.write_diff_le v⟩
  have hinj : Function.Injective emb := by
    intro v₁ v₂ h
    exact (regular1R1W_div_le_space R).1 (congrArg Subtype.val h)
  have hcap : 2 ^ l ≤ ∑ j ∈ Finset.range (u + 1), D.choose j * (2 ^ k - 1) ^ j := by
    calc
      2 ^ l = Fintype.card (Fin (2 ^ l)) := (Fintype.card_fin _).symm
      _ ≤ Fintype.card (BoundedDiffVec D k u R.initMem) := Fintype.card_le_of_injective emb hinj
      _ ≤ ∑ j ∈ Finset.range (u + 1), D.choose j * (2 ^ k - 1) ^ j :=
          card_boundedDiffVec_le D k u R.initMem
  have hsum : ∑ j ∈ Finset.range (u + 1), D.choose j * (2 ^ k - 1) ^ j ≤
      D.choose u * 2 ^ (k * u) := by
    have hterm : ∀ j ∈ Finset.range (u + 1),
        D.choose j * (2 ^ k - 1) ^ j ≤ D.choose u * (u.choose j * (2 ^ k - 1) ^ j) := by
      intro j hj
      have hju : j ≤ u := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hc := choose_le_choose_mul_choose (m := D) hju huD
      calc
        D.choose j * (2 ^ k - 1) ^ j ≤ (D.choose u * u.choose j) * (2 ^ k - 1) ^ j :=
          Nat.mul_le_mul_right _ hc
        _ = D.choose u * (u.choose j * (2 ^ k - 1) ^ j) := Nat.mul_assoc _ _ _
    calc
      ∑ j ∈ Finset.range (u + 1), D.choose j * (2 ^ k - 1) ^ j
          ≤ ∑ j ∈ Finset.range (u + 1), D.choose u * (u.choose j * (2 ^ k - 1) ^ j) :=
            Finset.sum_le_sum hterm
      _ = D.choose u * ∑ j ∈ Finset.range (u + 1), (2 ^ k - 1) ^ j * u.choose j := by
            rw [← Finset.mul_sum]
            refine congrArg (D.choose u * ·)
              (Finset.sum_congr rfl (fun j _ => by rw [Nat.mul_comm]))
      _ = D.choose u * (2 ^ k - 1 + 1) ^ u := by
            have hbin : (2 ^ k - 1 + 1) ^ u =
                ∑ j ∈ Finset.range (u + 1), (2 ^ k - 1) ^ j * u.choose j := by
              rw [add_pow]
              refine Finset.sum_congr rfl (fun j _ => by simp)
            rw [← hbin]
      _ = D.choose u * 2 ^ (k * u) := by
            have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            rw [Nat.sub_add_cancel h1, ← pow_mul]
  exact le_trans hcap hsum

-- Geometric sum helper for the pure-`ℕ` Stirling bound: `∑ m < u, 2 ^ (u - 1 - m) = 2 ^ u - 1`.
private theorem sum_range_sub_two_pow (u : ℕ) :
    ∑ m ∈ Finset.range u, 2 ^ (u - 1 - m) = 2 ^ u - 1 := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_range_succ']
    have heq : ∑ m ∈ Finset.range u, 2 ^ (u + 1 - 1 - (m + 1)) =
        ∑ m ∈ Finset.range u, 2 ^ (u - 1 - m) := by
      refine Finset.sum_congr rfl (fun m _ => ?_)
      have hsub : u + 1 - 1 - (m + 1) = u - 1 - m := by omega
      rw [hsub]
    have hsub0 : u + 1 - 1 - 0 = u := by omega
    rw [heq, ih, hsub0]
    have hpow1 : 1 ≤ 2 ^ u := Nat.one_le_two_pow
    rw [pow_succ']
    omega

-- Elementary factorial lower bound: `2 ^ (j - 1) ≤ Nat.factorial j` for all `j : ℕ`.
private theorem two_pow_pred_le_factorial (j : ℕ) : 2 ^ (j - 1) ≤ Nat.factorial j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · decide
    · have hsub : (j + 1) - 1 = (j - 1) + 1 := by omega
      rw [hsub, pow_succ', Nat.factorial_succ]
      have h2 : 2 ≤ j + 1 := by omega
      nlinarith

/-- Pure-`ℕ` `(1 + 1 / u) ^ u ≤ 3` inequality: `(u + 1) ^ u ≤ 3 * u ^ u` for every `u : ℕ`. -/
theorem pow_succ_le_three_mul_pow (u : ℕ) : (u + 1) ^ u ≤ 3 * u ^ u := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · decide
  · have hexp : (u + 1) ^ u = ∑ j ∈ Finset.range (u + 1), u.choose j * u ^ (u - j) := by
      have hbin : (1 + u) ^ u = ∑ j ∈ Finset.range (u + 1), 1 ^ j * u ^ (u - j) * u.choose j := by
        simpa using add_pow 1 u u
      calc
        (u + 1) ^ u = (1 + u) ^ u := by rw [Nat.add_comm u 1]
        _ = ∑ j ∈ Finset.range (u + 1), 1 ^ j * u ^ (u - j) * u.choose j := hbin
        _ = ∑ j ∈ Finset.range (u + 1), u.choose j * u ^ (u - j) := by
            refine Finset.sum_congr rfl (fun j _ => by simp [Nat.mul_comm])
    have hmul_pow : 2 ^ (u - 1) * (u + 1) ^ u ≤ 2 ^ (u - 1) * (3 * u ^ u) := by
      rw [hexp, Finset.sum_range_succ', Nat.mul_add, Finset.mul_sum]
      have h0 : 2 ^ (u - 1) * (u.choose 0 * u ^ (u - 0)) = 2 ^ (u - 1) * u ^ u := by simp
      have htail : ∑ m ∈ Finset.range u,
            2 ^ (u - 1) * (u.choose (m + 1) * u ^ (u - (m + 1))) ≤
          ∑ m ∈ Finset.range u, 2 ^ (u - 1 - m) * u ^ u := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        have hm_lt : m < u := Finset.mem_range.1 hm
        have h2split : 2 ^ (u - 1) = 2 ^ (u - 1 - m) * 2 ^ m := by
          rw [← pow_add]
          congr 1
          omega
        have h2m : 2 ^ m * (u.choose (m + 1) * u ^ (u - (m + 1))) ≤ u ^ u := by
          have hfac : 2 ^ m ≤ Nat.factorial (m + 1) := by
            simpa using two_pow_pred_le_factorial (m + 1)
          have hdesc : Nat.factorial (m + 1) * u.choose (m + 1) ≤ u ^ (m + 1) := by
            rw [← Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.descFactorial_le_pow u (m + 1)
          calc
            2 ^ m * (u.choose (m + 1) * u ^ (u - (m + 1)))
                ≤ Nat.factorial (m + 1) * (u.choose (m + 1) * u ^ (u - (m + 1))) :=
                  Nat.mul_le_mul_right _ hfac
            _ = (Nat.factorial (m + 1) * u.choose (m + 1)) * u ^ (u - (m + 1)) :=
                  (Nat.mul_assoc _ _ _).symm
            _ ≤ u ^ (m + 1) * u ^ (u - (m + 1)) := Nat.mul_le_mul_right _ hdesc
            _ = u ^ ((m + 1) + (u - (m + 1))) := (pow_add u _ _).symm
            _ = u ^ u := by congr 1; omega
        calc
          2 ^ (u - 1) * (u.choose (m + 1) * u ^ (u - (m + 1)))
              = 2 ^ (u - 1 - m) * (2 ^ m * (u.choose (m + 1) * u ^ (u - (m + 1)))) := by
                rw [h2split, Nat.mul_assoc]
          _ ≤ 2 ^ (u - 1 - m) * u ^ u := Nat.mul_le_mul_left _ h2m
      have hsum_coeff : (∑ m ∈ Finset.range u, 2 ^ (u - 1 - m) * u ^ u) = (2 ^ u - 1) * u ^ u := by
        rw [← Finset.sum_mul, sum_range_sub_two_pow]
      have hpow_eq : 2 ^ u = 2 * 2 ^ (u - 1) := by
        have : u = (u - 1) + 1 := by omega
        calc
          2 ^ u = 2 ^ ((u - 1) + 1) := by congr 1
          _ = 2 * 2 ^ (u - 1) := pow_succ' 2 (u - 1)
      have hpow1 : 1 ≤ 2 ^ u := Nat.one_le_two_pow
      have hle2 : 2 ^ (u - 1) + (2 ^ u - 1) ≤ 3 * 2 ^ (u - 1) := by omega
      calc
        ∑ x ∈ Finset.range u, 2 ^ (u - 1) * (u.choose (x + 1) * u ^ (u - (x + 1))) +
            2 ^ (u - 1) * (u.choose 0 * u ^ (u - 0))
            ≤ (2 ^ u - 1) * u ^ u + 2 ^ (u - 1) * u ^ u := by
              rw [h0, ← hsum_coeff]; exact Nat.add_le_add_right htail _
        _ = (2 ^ (u - 1) + (2 ^ u - 1)) * u ^ u := by ring
        _ ≤ (3 * 2 ^ (u - 1)) * u ^ u := Nat.mul_le_mul_right _ hle2
        _ = 2 ^ (u - 1) * (3 * u ^ u) := by ring
    exact Nat.le_of_mul_le_mul_left hmul_pow (Nat.pow_pos (by decide : 0 < 2))

/-- Pure-`ℕ` Stirling lower-bound inequality: `u ^ u ≤ 3 ^ u * Nat.factorial u` for all `u`. -/
theorem pow_le_three_pow_mul_factorial (u : ℕ) : u ^ u ≤ 3 ^ u * Nat.factorial u := by
  induction u with
  | zero => decide
  | succ u ih =>
    have hstep := pow_succ_le_three_mul_pow u
    calc
      (u + 1) ^ (u + 1) = (u + 1) * (u + 1) ^ u := pow_succ' (u + 1) u
      _ ≤ (u + 1) * (3 * u ^ u) := Nat.mul_le_mul_left (u + 1) hstep
      _ ≤ (u + 1) * (3 * (3 ^ u * Nat.factorial u)) :=
          Nat.mul_le_mul_left (u + 1) (Nat.mul_le_mul_left 3 ih)
      _ = 3 ^ (u + 1) * Nat.factorial (u + 1) := by rw [pow_succ' 3 u, Nat.factorial_succ]; ring

-- Elementary exponential dominance: `2 * x ≤ 2 ^ x` for every `x ≥ 1`.
private theorem two_mul_le_two_pow (x : ℕ) (hx : 1 ≤ x) : 2 * x ≤ 2 ^ x := by
  induction x with
  | zero => omega
  | succ x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx'
    · decide
    · have hih := ih hx'
      have h2x : 2 ≤ 2 ^ x := by
        have : 2 ^ 1 ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) hx'
        simpa using this
      rw [pow_succ']
      nlinarith

/-- Pure-`ℕ` key inequality for Theorem 12: whenever `1 ≤ u`, `1 ≤ t`, `1 ≤ α`, and
`2 ^ (t - u) * u ^ u ≤ (3 * α * t) ^ u`, we must have `t ≤ (2 * Nat.clog 2 (3 * α) + 5) * u`. -/
theorem thm12_key_ineq {t u α : ℕ} (hu : 1 ≤ u) (_ht : 1 ≤ t) (hα : 1 ≤ α)
    (hineq : 2 ^ (t - u) * u ^ u ≤ (3 * α * t) ^ u) :
    t ≤ (2 * Nat.clog 2 (3 * α) + 5) * u := by
  by_contra hnot
  let C := Nat.clog 2 (3 * α)
  have hgt : (2 * C + 5) * u < t := Nat.lt_of_not_le hnot
  let r := t / u
  have hr_ge : 2 * C + 5 ≤ r := by
    have hlt_mul : t < (r + 1) * u := by
      have := Nat.div_add_mod t u
      have hmod : t % u < u := Nat.mod_lt t hu
      dsimp [r]
      nlinarith
    have hlt1 : (2 * C + 5) * u < (r + 1) * u := lt_trans hgt hlt_mul
    have hlt2 : 2 * C + 5 < r + 1 := Nat.lt_of_mul_lt_mul_right hlt1
    omega
  let x := r - 1 - C
  have hx1 : 1 ≤ x := by omega
  have hr_exp : r + 1 ≤ 2 ^ x := by
    have hx_le : r + 1 ≤ 2 * x := by omega
    exact le_trans hx_le (two_mul_le_two_pow x hx1)
  have h3α : 3 * α ≤ 2 ^ C := Nat.le_pow_clog (by decide) (3 * α)
  have hpow_cmp : 2 ^ C * (r + 1) ≤ 2 ^ (r - 1) := by
    have hsplit : r - 1 = C + x := by omega
    rw [hsplit, pow_add]
    exact Nat.mul_le_mul_left (2 ^ C) hr_exp
  have ht_lt : t < (r + 1) * u := by
    have := Nat.div_add_mod t u
    have hmod : t % u < u := Nat.mod_lt t hu
    dsimp [r]
    nlinarith
  have hbase_lt : 3 * α * t < 2 ^ (r - 1) * u := by
    have h3pos : 0 < 3 * α := by omega
    calc
      3 * α * t < 3 * α * ((r + 1) * u) := Nat.mul_lt_mul_of_pos_left ht_lt h3pos
      _ = (3 * α * (r + 1)) * u := (Nat.mul_assoc _ _ _).symm
      _ ≤ (2 ^ C * (r + 1)) * u := Nat.mul_le_mul_right u (Nat.mul_le_mul_right (r + 1) h3α)
      _ ≤ 2 ^ (r - 1) * u := Nat.mul_le_mul_right u hpow_cmp
  have hru_le : (r - 1) * u ≤ t - u := by
    have h1 : r * u ≤ t := by
      have hdm := Nat.div_add_mod t u
      rw [Nat.mul_comm u (t / u)] at hdm
      change r * u + t % u = t at hdm
      omega
    have h2 : (r - 1) * u + u = r * u := by
      have hr1 : 1 ≤ r := by omega
      calc
        (r - 1) * u + u = (r - 1) * u + 1 * u := by rw [Nat.one_mul]
        _ = ((r - 1) + 1) * u := (Nat.add_mul _ _ _).symm
        _ = r * u := by congr 1; omega
    omega
  have hpow_lt : (3 * α * t) ^ u < 2 ^ (t - u) * u ^ u := by
    calc
      (3 * α * t) ^ u < (2 ^ (r - 1) * u) ^ u := Nat.pow_lt_pow_left hbase_lt (by omega)
      _ = 2 ^ ((r - 1) * u) * u ^ u := by rw [Nat.mul_pow, ← pow_mul]
      _ ≤ 2 ^ (t - u) * u ^ u :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hru_le)
  omega

/-- **Chen–Wei 2016 Write-Step Lower Bound (`Theorem 12`, pure `ℕ`):** Any `1R1W` regular
implementation of an `l`-bit register in `D ≤ α * t` (`α ≥ 1`, `t = l / k`, so `t = l` when
`k = 1`) `k`-bit base registers with worst-case `u ≥ 1` write steps satisfies
`t ≤ (2 * Nat.clog 2 (3 * α) + 5) * u`, i.e., `u = Ω(t / log α) = Ω(l / (k * log α))`. -/
theorem thm12_write_step_lower_bound {D k l u α : ℕ}
    (R : Regular1R1WImpl D k l u) (hα : 1 ≤ α) (hD : D ≤ α * (l / k)) :
    let t := l / k
    t ≤ (2 * Nat.clog 2 (3 * α) + 5) * u ∧
    (k = 1 → l ≤ (2 * Nat.clog 2 (3 * α) + 5) * u) := by
  intro t
  have hmain : t ≤ (2 * Nat.clog 2 (3 * α) + 5) * u := by
    have hcoeff : 1 ≤ 2 * Nat.clog 2 (3 * α) + 5 := by omega
    by_cases htu : t ≤ u
    · exact le_trans htu (Nat.le_mul_of_pos_left u hcoeff)
    · have hu_lt_t : u < t := Nat.lt_of_not_le htu
      have ht_pos : 1 ≤ t := le_trans R.hu (le_of_lt hu_lt_t)
      have htD : t ≤ D := (regular1R1W_div_le_space R).2
      have huD : u ≤ D := le_trans (le_of_lt hu_lt_t) htD
      have hcap := two_pow_l_le_choose_mul_two_pow R huD
      have hkt_le_l : k * t ≤ l := by
        have := Nat.div_add_mod l k
        dsimp [t]
        omega
      have hpow_ku : 2 ^ (k * (t - u)) ≤ D.choose u := by
        have hku_t : k * u + k * (t - u) = k * t := by
          rw [← Nat.mul_add]
          congr 1
          omega
        have hmul : 2 ^ (k * u) * 2 ^ (k * (t - u)) ≤ 2 ^ (k * u) * D.choose u := by
          calc
            2 ^ (k * u) * 2 ^ (k * (t - u)) = 2 ^ (k * u + k * (t - u)) := (pow_add 2 _ _).symm
            _ = 2 ^ (k * t) := by rw [hku_t]
            _ ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hkt_le_l
            _ ≤ D.choose u * 2 ^ (k * u) := hcap
            _ = 2 ^ (k * u) * D.choose u := Nat.mul_comm _ _
        exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide : 0 < 2))
      have hpow_t : 2 ^ (t - u) * u ^ u ≤ (3 * α * t) ^ u := by
        have hk_le : t - u ≤ k * (t - u) := Nat.le_mul_of_pos_left (t - u) R.hk
        have h2le : 2 ^ (t - u) ≤ D.choose u :=
          le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk_le) hpow_ku
        have hstirling := pow_le_three_pow_mul_factorial u
        have hdesc : D.choose u * Nat.factorial u ≤ D ^ u := by
          rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow D u
        calc
          2 ^ (t - u) * u ^ u ≤ D.choose u * u ^ u := Nat.mul_le_mul_right _ h2le
          _ ≤ D.choose u * (3 ^ u * Nat.factorial u) := Nat.mul_le_mul_left _ hstirling
          _ = (D.choose u * Nat.factorial u) * 3 ^ u := by ring
          _ ≤ D ^ u * 3 ^ u := Nat.mul_le_mul_right _ hdesc
          _ = (3 * D) ^ u := by rw [← Nat.mul_pow, Nat.mul_comm D 3]
          _ ≤ (3 * (α * t)) ^ u := Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hD) u
          _ = (3 * α * t) ^ u := by rw [Nat.mul_assoc]
      exact thm12_key_ineq R.hu ht_pos hα hpow_t
  refine ⟨hmain, fun hk1 => ?_⟩
  have htl : t = l := by simp [t, hk1]
  rwa [htl] at hmain

end PNP.ChenWei16BufferHelpAndStepOptTheorem
