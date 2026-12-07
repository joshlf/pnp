/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GameInductionAndKTurnSearchCore
import PNP.QuantifiedFregeGEquiv
import PNP.RelativizedT12VsT22Separation

/-!
# Skelley–Thapen `GI_k` Propositional `G_k` / `G_{k+1}^*` Upper Bounds & Oracle Hierarchy

This module formalizes the propositional proof-complexity upper bounds and unconditional black-box
query hierarchy of the `k`-turn Game Induction principles `GI_k` established by Alan Skelley and
Neil Thapen (*Proc. London Math. Soc.* 103(1):106–138, 2011) and Arnold Beckmann and Samuel R. Buss
(*J. Math. Logic* 9(1):103–138, 2009; *ACM Trans. Comput. Logic* 15(1):Article 2, 2014):

1. **Section 1 — Propositional `GI_k` Contradictions (`giKCNF k n`) & Unsatisfiability:**
   - Encodes general Boolean-move `k`-turn game-induction instances over levels `0, ..., n + 1` as
     explicit CNFs `giKCNF k n : CNF (giKVarCount k n)` comprising root White winning clauses,
     adjacent `k`-turn game-reduction clauses, and terminal Black counter-strategy clauses.
   - Proves choice-free unsatisfiability (`giKCNF_unsat`) directly from `giK_total`.
2. **Section 2 — Polynomial-Size `G_k^*`, `G_k`, `G_{k+1}^*`, & `G` Refutations and `Π^q_k-IND`:**
   - Defines the `Σ^q_k` `k`-turn Zermelo game-value formula `giKWinQForm k n i` and constructs
     explicit polynomial-size refutations of `giKCNF k n` in tree-like `G_k^*` (`giKCNF_poly_gStar`),
     DAG `G_k` (`giKCNF_poly_gDag`), tree-like `G_{k+1}^*` (`giKCNF_poly_next_gStar`), and full `G`
     (`giKCNF_poly_fullG`).
   - Proves general rank-`k` binary-doubling `Π^q_k` induction (`gk_piKq_binary_ind` and
     `gkSuccStar_piKq_binary_ind`), compiling exponential-horizon `2^n` `T^k_2` / `GI_k` step
     principles into `O(n)`-step `G_k` proofs and `O(n^4)`-size `G_{k+1}^*` proofs.
3. **Section 3 — Relativized `PV₁(α)` Chain & Unconditional All-`k` Black-Box Separations:**
   - Bridges `GI_1 ≡_m PLS` and `CPLS ≤_m GI_2` to the syntactic `PV₁(α)` / `T¹₂(α) ⊊ T²₂(α)`
     separation `FP^O ⊊ PLS^O ≡_m GI_1^O ⊊ CPLS^O ≤_m GI_2^O`.
   - Defines the adaptive `GI_m`-subgame oracle model `GIMOracleAlg` and proves unconditional query
     separations `gi1_strictly_below_gi2_query`, `giK_strictly_below_succ_oracle`
     (`∀ k ≥ 1, GI_k^O ⊊ GI_{k+1}^O`), `giK_exponential_query_separation`, and
     `giK_strictly_below_pspace_oracle` (`∀ k ≥ 1, GI_k^O ⊊ PSPACE^O`).
4. **Section 4 — Unified Skelley–Thapen Hierarchy Bounds Synthesis:**
   - Packages all propositional upper bounds and black-box hierarchy separations in
     `skelley_thapen_gi_hierarchy_bounds_synthesis`.

## Scope Note

In Section 1–2, for each fixed alternation depth `k`, `giKCNF k n` has `O_k(n + 2)` propositional
variables and `O_k(n + 2)` clauses, and its `G_k^*` / `G_k` / `G` refutations have size
`≤ giKRefuteBound k * (n + 2) ^ 2` (with `O_k((n + 2) ^ 8)` in `G_{k+1}^*` via `gDagToNextGStar`),
while `gk_piKq_binary_ind` handles exponential `2^n` binary-doubling horizons in `O(n)` DAG `G_k`
steps.

## References

- A. Skelley and N. Thapen, *The provably total search problems of bounded arithmetic*, Proc.
  London Math. Soc. 103(1), 106–138 (2011).
- A. Beckmann and S. R. Buss, *Polynomial local search in the polynomial hierarchy and witnessing
  in fragments of bounded arithmetic*, J. Math. Logic 9(1), 103–138 (2009).
- A. Beckmann and S. R. Buss, *Improved witnessing and local improvement principles for
  second-order bounded arithmetic*, ACM Trans. Comput. Logic 15(1), Article 2 (2014).
- J. Krajíček and P. Pudlák, *Quantified propositional calculi and fragments of bounded
  arithmetic*, Z. Math. Logik Grundlag. Math. 36(1), 29–46 (1990).
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace PNP.SkelleyThapenGIHierarchyBounds

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.QuantifiedFregeG
open PNP.GameInductionAndKTurnSearchCore

/-! ## Section 1: Propositional `GI_k` Contradictions (`giKCNF k n`) & Unsatisfiability -/

private theorem st_ite_pos {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by
  cases ‹Decidable c› with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem st_ite_neg {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by
  cases ‹Decidable c› with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

private theorem st_dite_pos {α : Sort _} {c : Prop} [Decidable c] (h : c)
    (a : c → α) (b : ¬ c → α) : (if hc : c then a hc else b hc) = a h := by
  cases ‹Decidable c› with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem st_dite_neg {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c)
    (a : c → α) (b : ¬ c → α) : (if hc : c then a hc else b hc) = b h := by
  cases ‹Decidable c› with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

/-- Enumerate all `2 ^ m` Boolean bit-lists of exact length `m`. -/
def allBitLists : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 =>
      (allBitLists m).map (false :: ·) ++ (allBitLists m).map (true :: ·)

/-- `allBitLists m` contains `2 ^ m` bit-lists. -/
theorem length_allBitLists : ∀ m : Nat, (allBitLists m).length = 2 ^ m
  | 0 => rfl
  | m + 1 => by
      simp only [allBitLists, List.length_append, List.length_map, length_allBitLists m,
        Nat.pow_succ]
      omega

/-- Every bit-list in `allBitLists m` has length `m`. -/
theorem length_of_mem_allBitLists :
    ∀ {m : Nat} {bs : List Bool}, bs ∈ allBitLists m → bs.length = m
  | 0, bs, h => by
      simp only [allBitLists, List.mem_singleton] at h
      rw [h]; rfl
  | m + 1, bs, h => by
      simp only [allBitLists, List.mem_append, List.mem_map] at h
      rcases h with ⟨xs, hxs, rfl⟩ | ⟨xs, hxs, rfl⟩
      · exact congrArg Nat.succ (length_of_mem_allBitLists hxs)
      · exact congrArg Nat.succ (length_of_mem_allBitLists hxs)

/-- Every Boolean list of length `m` belongs to `allBitLists m`. -/
theorem mem_allBitLists_of_length :
    ∀ {m : Nat} (bs : List Bool), bs.length = m → bs ∈ allBitLists m
  | 0, [], _ => List.mem_singleton.mpr rfl
  | 0, _ :: _, h => by cases h
  | m + 1, [], h => by cases h
  | m + 1, false :: xs, h => by
      simp only [allBitLists, List.mem_append, List.mem_map]
      exact Or.inl ⟨xs, mem_allBitLists_of_length xs (Nat.succ.inj h), rfl⟩
  | m + 1, true :: xs, h => by
      simp only [allBitLists, List.mem_append, List.mem_map]
      exact Or.inr ⟨xs, mem_allBitLists_of_length xs (Nat.succ.inj h), rfl⟩

/-- Binary accumulator folding a list of bits MSB-first (`acc ↦ 2 * acc + bit`). -/
def accBits (acc : Nat) : List Bool → Nat
  | [] => acc
  | b :: bs => accBits (2 * acc + if b then 1 else 0) bs

/-- `accBits` distributes over list append. -/
theorem accBits_append (acc : Nat) :
    ∀ (xs ys : List Bool), accBits acc (xs ++ ys) = accBits (accBits acc xs) ys
  | [], _ => rfl
  | b :: xs, ys => accBits_append (2 * acc + if b then 1 else 0) xs ys

/-- Strict upper bound `accBits acc bs < A * 2 ^ bs.length` whenever `acc < A`. -/
theorem accBits_lt :
    ∀ {A acc : Nat} (bs : List Bool), acc < A → accBits acc bs < A * 2 ^ bs.length
  | _, _, [], hacc => by simpa only [accBits, List.length_nil, Nat.pow_zero, Nat.mul_one] using hacc
  | A, acc, b :: bs, hacc => by
      have hnext : 2 * acc + (if b then 1 else 0) < 2 * A := by
        cases b <;> [ (have : (if false = true then 1 else 0) = 0 := rfl; omega);
                      (have : (if true = true then 1 else 0) = 1 := rfl; omega) ]
      have ih := accBits_lt bs hnext
      have heq : (2 * A) * 2 ^ bs.length = A * 2 ^ (bs.length + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm 2 A, Nat.mul_assoc,
          congrArg (A * ·) (Nat.mul_comm 2 (2 ^ bs.length))]
      dsimp only [accBits, List.length_cons]
      rwa [heq] at ih

/-- Causal `k`-bit prefix mask on a bit-list: keeps the first `len` bits and pads to length `k`
with `false`. -/
def maskBits (k len : Nat) (bs : List Bool) : List Bool :=
  bs.take (min len k) ++ List.replicate (k - min len k) false

/-- `maskBits k len bs` has length `k` whenever `min len k ≤ bs.length`. -/
theorem length_maskBits {k len : Nat} {bs : List Bool} (hbs : min len k ≤ bs.length) :
    (maskBits k len bs).length = k := by
  simp only [maskBits, List.length_append, List.length_take, List.length_replicate,
    Nat.min_eq_left hbs]
  have hle : min len k ≤ k := Nat.min_le_right len k
  omega

/-- Appending extra bits past `len ≤ bs.length` leaves `maskBits k len` unchanged. -/
theorem maskBits_append_of_le {k len : Nat} (bs extra : List Bool) (hle : len ≤ bs.length) :
    maskBits k len (bs ++ extra) = maskBits k len bs := by
  have hmin : min len k ≤ bs.length := Nat.le_trans (Nat.min_le_left len k) hle
  simp only [maskBits, List.take_append_of_le_length hmin]

/-- Reading `getD j` below `bs.length` ignores any appended suffix `extra`. -/
theorem getD_append_of_lt {j : Nat} (bs extra : List Bool) (hj : j < bs.length) :
    (bs ++ extra).getD j false = bs.getD j false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

/-- Reading `getD bs.length` of `bs ++ [b]` returns `b`. -/
theorem getD_snoc_self (bs : List Bool) (b : Bool) :
    (bs ++ [b]).getD bs.length false = b := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Binary index `< 2 ^ k` of a bit-list (truncating/reading at most `k` bits). -/
def codeOfBits (k : Nat) (bs : List Bool) : Nat :=
  accBits 0 (bs.take k)

/-- `codeOfBits k bs` is strictly below `2 ^ k`. -/
theorem codeOfBits_lt (k : Nat) (bs : List Bool) : codeOfBits k bs < 2 ^ k := by
  have h1 := accBits_lt (A := 1) (acc := 0) (bs.take k) Nat.zero_lt_one
  rw [Nat.one_mul] at h1
  have hlen : (bs.take k).length ≤ k := List.length_take_le k bs
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hlen)

/-- When `bs.length = k`, `codeOfBits k bs = accBits 0 bs`. -/
theorem codeOfBits_of_length {k : Nat} {bs : List Bool} (h : bs.length = k) :
    codeOfBits k bs = accBits 0 bs := by
  dsimp only [codeOfBits]
  rw [← h, List.take_length]

/-- Convert a `Nat`-valued `k`-turn play `u : Fin k → Nat` into its Boolean bit-list (`≠ 0`). -/
def natPlayToBits {k : Nat} (u : Fin k → Nat) : List Bool :=
  List.ofFn (fun r : Fin k => decide (u r ≠ 0))

/-- `natPlayToBits u` has length `k`. -/
@[simp] theorem length_natPlayToBits {k : Nat} (u : Fin k → Nat) :
    (natPlayToBits u).length = k :=
  List.length_ofFn

/-- `natPlayToBits` commutes with `prefixMask`: masking a `Nat` play at `len` equals `maskBits`. -/
theorem natPlayToBits_prefixMask {k : Nat} (len : Nat) (u : Fin k → Nat) :
    natPlayToBits (prefixMask len u) = maskBits k len (natPlayToBits u) := by
  have hle : min len k ≤ (natPlayToBits u).length := by
    rw [length_natPlayToBits]; exact Nat.min_le_right len k
  apply List.ext_getElem
  · rw [length_natPlayToBits, length_maskBits hle]
  · intro j hj1 hj2
    rw [length_natPlayToBits] at hj1
    simp only [natPlayToBits, List.getElem_ofFn, maskBits]
    have htl : ((List.ofFn (fun r : Fin k => decide (u r ≠ 0))).take (min len k)).length =
        min len k := by simp [Nat.min_le_right]
    by_cases hjl : j < len
    · have hjm : j < min len k := Nat.lt_min.mpr ⟨hjl, hj1⟩
      have hpm : prefixMask len u ⟨j, hj1⟩ = u ⟨j, hj1⟩ := by
        dsimp only [prefixMask]; exact st_ite_pos hjl _ _
      rw [congrArg (fun x => decide (x ≠ 0)) hpm, List.getElem_append_left (by omega)]
      simp [List.getElem_take]
    · have hjm : min len k ≤ j := by
        by_contra hlt
        exact hjl (Nat.lt_of_lt_of_le (Nat.not_le.mp hlt) (Nat.min_le_left len k))
      have hpm : prefixMask len u ⟨j, hj1⟩ = 0 := by
        dsimp only [prefixMask]; exact st_ite_neg hjl _ _
      rw [congrArg (fun x => decide (x ≠ 0)) hpm, List.getElem_append_right (by omega)]
      simp

/-- Number of `2 ^ k`-sized variable blocks in `giKCNF k n` across games `0 .. n + 1`:
`n + 2` payoff blocks, `k` root White strategy blocks, `k` terminal Black strategy blocks,
and `(n + 1) * k` step-reduction blocks. -/
def giKBlockCount (k n : Nat) : Nat :=
  (n + 2) + 2 * k + (n + 1) * k

/-- Total number of propositional variables in `giKCNF k n`. -/
def giKVarCount (k n : Nat) : Nat :=
  giKBlockCount k n * 2 ^ k

private theorem blockVar_lt {k n blk code : Nat}
    (hblk : blk < giKBlockCount k n) (hcode : code < 2 ^ k) :
    blk * 2 ^ k + code < giKVarCount k n := by
  dsimp only [giKVarCount]
  have h1 : (blk + 1) * 2 ^ k ≤ giKBlockCount k n * 2 ^ k :=
    Nat.mul_le_mul_right (2 ^ k) (Nat.succ_le_of_lt hblk)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Propositional variable `P_{i, code}` encoding White's payoff at game `i ≤ n + 1` on `code`. -/
def payVar (k n i : Nat) (hi : i ≤ n + 1) (code : Nat) (hc : code < 2 ^ k) :
    Fin (giKVarCount k n) :=
  ⟨i * 2 ^ k + code, blockVar_lt (by dsimp only [giKBlockCount]; omega) hc⟩

/-- Non-dependent bit-list wrapper for `payVar`. -/
def payVarBits (k n i : Nat) (hi : i ≤ n + 1) (bs : List Bool) : Fin (giKVarCount k n) :=
  payVar k n i hi (codeOfBits k bs) (codeOfBits_lt k bs)

/-- Propositional variable `S^0_{r, bs}` encoding White's root strategy bit at round `r`. -/
def rootStratVarBits (k n : Nat) (r : Fin k) (bs : List Bool) : Fin (giKVarCount k n) :=
  ⟨((n + 2) + r.val) * 2 ^ k + codeOfBits k bs,
    blockVar_lt (by have := r.isLt; dsimp only [giKBlockCount]; omega) (codeOfBits_lt k bs)⟩

/-- Propositional variable `T^{n+1}_{r, bs}` encoding Black's terminal strategy bit at round `r`. -/
def termStratVarBits (k n : Nat) (r : Fin k) (bs : List Bool) : Fin (giKVarCount k n) :=
  ⟨((n + 2) + k + r.val) * 2 ^ k + codeOfBits k bs,
    blockVar_lt (by have := r.isLt; dsimp only [giKBlockCount]; omega) (codeOfBits_lt k bs)⟩

/-- Propositional variable `R_{i, r, bs}` encoding the step-`i` (`i ≤ n`) reduction bit at `r`. -/
def stepRedVarBits (k n i : Nat) (hi : i ≤ n) (r : Fin k) (bs : List Bool) :
    Fin (giKVarCount k n) :=
  ⟨((n + 2) + 2 * k + i * k + r.val) * 2 ^ k + codeOfBits k bs, by
    apply blockVar_lt _ (codeOfBits_lt k bs)
    have hr := r.isLt
    have hmul : i * k + k ≤ (n + 1) * k := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_right k hi) k
    dsimp only [giKBlockCount]
    omega⟩

/-- Root White winning clause for play `bs`: if every even round matches `rootStratVarBits`, White
wins at level `0`. -/
def rootClause (k n : Nat) (bs : List Bool) : Clause (giKVarCount k n) :=
  (List.finRange k).filterMap (fun r =>
    if r.val % 2 = 0 then
      some ⟨rootStratVarBits k n r (maskBits k r.val bs), !(bs.getD r.val false)⟩
    else none) ++
  [⟨payVarBits k n 0 (Nat.zero_le _) bs, true⟩]

/-- Terminal Black winning clause for play `bs`: if every odd round matches `termStratVarBits`,
Black wins (`payVarBits = false`) at level `n + 1`. -/
def termClause (k n : Nat) (bs : List Bool) : Clause (giKVarCount k n) :=
  (List.finRange k).filterMap (fun r =>
    if r.val % 2 = 0 then none
    else some ⟨termStratVarBits k n r (maskBits k r.val bs), !(bs.getD r.val false)⟩) ++
  [⟨payVarBits k n (n + 1) (Nat.le_refl _) bs, false⟩]

/-- Top-level (`M_i`) Boolean play merged from master vector `ms` (even rounds) and reduction
vector `zs` (odd rounds). -/
def mergeTopBits (k : Nat) (ms zs : List Bool) : List Bool :=
  (List.finRange k).map (fun r => if r.val % 2 = 0 then ms.getD r.val false else zs.getD r.val false)

/-- Bottom-level (`M_{i+1}`) Boolean play merged from reduction vector `zs` (even rounds) and
master vector `ms` (odd rounds). -/
def mergeBotBits (k : Nat) (ms zs : List Bool) : List Bool :=
  (List.finRange k).map (fun r => if r.val % 2 = 0 then zs.getD r.val false else ms.getD r.val false)

/-- Step-`i` (`i ≤ n`) reduction clause for master bits `ms` and reduction bits `zs`. -/
def stepClause (k n i : Nat) (hi : i ≤ n) (ms zs : List Bool) : Clause (giKVarCount k n) :=
  (List.finRange k).map (fun r =>
    ⟨stepRedVarBits k n i hi r (maskBits k (r.val + 1) ms), !(zs.getD r.val false)⟩) ++
  [⟨payVarBits k n i (Nat.le_succ_of_le hi) (mergeTopBits k ms zs), false⟩,
   ⟨payVarBits k n (i + 1) (Nat.succ_le_succ hi) (mergeBotBits k ms zs), true⟩]

/-- All `4 ^ k` step clauses at level `i ≤ n`. -/
def stepClausesAt (k n i : Nat) (hi : i ≤ n) : CNF (giKVarCount k n) :=
  (allBitLists k).flatMap (fun ms =>
    (allBitLists k).map (fun zs => stepClause k n i hi ms zs))

/-- Auxiliary enumeration of step clauses across `0 .. m` (`m ≤ n`). -/
def allStepClausesAux (k n : Nat) : (m : Nat) → m ≤ n → CNF (giKVarCount k n)
  | 0, hm => stepClausesAt k n 0 hm
  | m + 1, hm => allStepClausesAux k n m (Nat.le_of_succ_le hm) ++ stepClausesAt k n (m + 1) hm

/-- Propositional Skelley–Thapen `k`-turn game-induction contradiction `giKCNF k n` over horizon
`n + 1` (`0 .. n + 1`). -/
def giKCNF (k n : Nat) : CNF (giKVarCount k n) :=
  (allBitLists k).map (rootClause k n) ++
  allStepClausesAux k n n (Nat.le_refl n) ++
  (allBitLists k).map (termClause k n)

private theorem mem_stepClausesAt {k n i : Nat} (hi : i ≤ n) {ms zs : List Bool}
    (hms : ms ∈ allBitLists k) (hzs : zs ∈ allBitLists k) :
    stepClause k n i hi ms zs ∈ stepClausesAt k n i hi := by
  simp only [stepClausesAt, List.mem_flatMap, List.mem_map]
  exact ⟨ms, hms, zs, hzs, rfl⟩

private theorem mem_allStepClausesAux {k n : Nat} :
    ∀ (m : Nat) (hm : m ≤ n) (i : Nat) (hi : i ≤ m) {c : Clause (giKVarCount k n)},
      c ∈ stepClausesAt k n i (Nat.le_trans hi hm) → c ∈ allStepClausesAux k n m hm
  | 0, hm, i, hi, _, hc => by
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0
      exact hc
  | m + 1, hm, i, hi, _, hc => by
      dsimp only [allStepClausesAux]
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact List.mem_append_right _ hc
      · exact List.mem_append_left _
          (mem_allStepClausesAux m (Nat.le_of_succ_le hm) i (Nat.le_of_lt_succ hlt) hc)

private theorem rootClause_mem_giKCNF {k n : Nat} {bs : List Bool} (hbs : bs ∈ allBitLists k) :
    rootClause k n bs ∈ giKCNF k n := by
  dsimp only [giKCNF]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hbs))

private theorem stepClause_mem_giKCNF {k n i : Nat} (hi : i ≤ n) {ms zs : List Bool}
    (hms : ms ∈ allBitLists k) (hzs : zs ∈ allBitLists k) :
    stepClause k n i hi ms zs ∈ giKCNF k n := by
  dsimp only [giKCNF]
  exact List.mem_append_left _ (List.mem_append_right _
    (mem_allStepClausesAux n (Nat.le_refl n) i hi (mem_stepClausesAt hi hms hzs)))

private theorem termClause_mem_giKCNF {k n : Nat} {bs : List Bool} (hbs : bs ∈ allBitLists k) :
    termClause k n bs ∈ giKCNF k n := by
  dsimp only [giKCNF]
  exact List.mem_append_right _ (List.mem_map_of_mem hbs)

/-- Construct the concrete Boolean-move (`b = 1`, `a = n + 1`) `GIKInstance k` induced by any
truth assignment `a` to `giKCNF k n`. -/
def instOfAssign (k n : Nat) (a : Assignment (giKVarCount k n)) : GIKInstance k where
  a := n + 1
  b := 1
  payoff i u :=
    if hi : i ≤ n + 1 then a (payVarBits k n i hi (natPlayToBits u))
    else false
  rootWhite r u :=
    if a (rootStratVarBits k n r (natPlayToBits u)) then 1 else 0
  stepRed i r u :=
    if hi : i ≤ n then
      if a (stepRedVarBits k n i hi r (natPlayToBits u)) then 1 else 0
    else 0
  termBlack r u :=
    if a (termStratVarBits k n r (natPlayToBits u)) then 1 else 0
  rootWhite_le _ _ := by split <;> omega
  stepRed_le _ _ _ := by split <;> [ (split <;> omega); omega ]
  termBlack_le _ _ := by split <;> omega

private theorem clause_false_lits_force_last {N : Nat} {a : Assignment N}
    {lits : List (Lit N)} {last : Lit N}
    (hcl : Clause.eval (lits ++ [last]) a = true)
    (hfalse : ∀ l ∈ lits, l.eval a = false) :
    last.eval a = true := by
  obtain ⟨l, hmem, hl⟩ := (Clause.eval_eq_true_iff _ a).mp hcl
  rcases List.mem_append.mp hmem with h1 | h2
  · rw [hfalse l h1] at hl; cases hl
  · simp only [List.mem_singleton] at h2
    rwa [← h2]

private theorem clause_false_lits_force_last2 {N : Nat} {a : Assignment N}
    {lits : List (Lit N)} {l₁ l₂ : Lit N}
    (hcl : Clause.eval (lits ++ [l₁, l₂]) a = true)
    (hfalse : ∀ l ∈ lits, l.eval a = false)
    (hl₁ : l₁.eval a = false) :
    l₂.eval a = true := by
  obtain ⟨l, hmem, hl⟩ := (Clause.eval_eq_true_iff _ a).mp hcl
  rcases List.mem_append.mp hmem with h1 | h2
  · rw [hfalse l h1] at hl; cases hl
  · rcases List.mem_cons.mp h2 with rfl | h3
    · rw [hl₁] at hl; cases hl
    · rcases List.mem_singleton.mp h3 with rfl
      exact hl

private theorem getD_natPlayToBits {k : Nat} (u : Fin k → Nat) (r : Fin k) :
    (natPlayToBits u).getD r.val false = decide (u r ≠ 0) := by
  simp [natPlayToBits, List.getD_eq_getElem?_getD, r.isLt]

private theorem decide_ne_zero_congr {x y : Nat} (h : x = y) :
    decide (x ≠ 0) = decide (y ≠ 0) := by
  subst h; rfl

private theorem decide_bool_ite_ne_zero (b : Bool) :
    decide ((if b = true then (1 : Nat) else 0) ≠ 0) = b := by
  cases b <;> rfl

/-- **Choice-Free Unsatisfiability of `giKCNF k n` (`giKCNF_unsat`):**
Every assignment `a` to `giKCNF k n` induces a finite `GIKInstance k` (`instOfAssign k n a`), whose
constructive `giK_total` violation falsifies the corresponding root, step, or terminal clause. -/
theorem giKCNF_unsat (k n : Nat) : (giKCNF k n).Unsatisfiable := by
  intro a
  cases hev : (giKCNF k n).eval a with
  | false => rfl
  | true =>
      have hall := (CNF.eval_eq_true_iff (giKCNF k n) a).mp hev
      let I := instOfAssign k n a
      cases hTot : giK_total I with
      | rootFail m hm hpay =>
          let p := I.rootPlay m
          let bs := natPlayToBits p
          have hbs : bs ∈ allBitLists k := mem_allBitLists_of_length bs (length_natPlayToBits p)
          have hcl := hall _ (rootClause_mem_giKCNF hbs)
          have hlast := clause_false_lits_force_last hcl (fun l hl => by
            simp only [List.mem_filterMap, List.mem_finRange, true_and] at hl
            obtain ⟨r, hr⟩ := hl
            by_cases heven : r.val % 2 = 0
            · rw [st_ite_pos heven] at hr
              injection hr with hEq; subst hEq
              have hpEven : p r = I.rootWhite r (prefixMask r.val p) := by
                dsimp only [p, GIKInstance.rootPlay]
                rw [playStrategies_at]
                exact st_ite_pos heven _ _
              have hbit : bs.getD r.val false =
                  a (rootStratVarBits k n r (maskBits k r.val bs)) := by
                refine (getD_natPlayToBits p r).trans ?_
                refine (decide_ne_zero_congr hpEven).trans ?_
                have hrw : decide (I.rootWhite r (prefixMask r.val p) ≠ 0) =
                    a (rootStratVarBits k n r (natPlayToBits (prefixMask r.val p))) :=
                  decide_bool_ite_ne_zero _
                rw [natPlayToBits_prefixMask r.val p] at hrw
                exact hrw
              simp only [Lit.eval, hbit]
              cases a (rootStratVarBits k n r (maskBits k r.val bs)) <;> rfl
            · rw [st_ite_neg heven] at hr; cases hr)
          simp only [Lit.eval, beq_true] at hlast
          have hp0 : I.payoff 0 p = a (payVarBits k n 0 (Nat.zero_le _) bs) := by
            change (if hi : 0 ≤ n + 1 then a (payVarBits k n 0 hi bs) else false) = _
            exact st_dite_pos (Nat.zero_le (n + 1)) _ _
          have hpay' : I.payoff 0 p = false := hpay
          rw [hp0, hlast] at hpay'; cases hpay'
      | termFail m hm hpay =>
          let p := I.termPlay m
          let bs := natPlayToBits p
          have hbs : bs ∈ allBitLists k := mem_allBitLists_of_length bs (length_natPlayToBits p)
          have hcl := hall _ (termClause_mem_giKCNF hbs)
          have hlast := clause_false_lits_force_last hcl (fun l hl => by
            simp only [List.mem_filterMap, List.mem_finRange, true_and] at hl
            obtain ⟨r, hr⟩ := hl
            by_cases heven : r.val % 2 = 0
            · rw [st_ite_pos heven] at hr; cases hr
            · rw [st_ite_neg heven] at hr
              injection hr with hEq; subst hEq
              have hpOdd : p r = I.termBlack r (prefixMask r.val p) := by
                dsimp only [p, GIKInstance.termPlay]
                rw [playStrategies_at]
                exact st_ite_neg heven _ _
              have hbit : bs.getD r.val false =
                  a (termStratVarBits k n r (maskBits k r.val bs)) := by
                refine (getD_natPlayToBits p r).trans ?_
                refine (decide_ne_zero_congr hpOdd).trans ?_
                have hrw : decide (I.termBlack r (prefixMask r.val p) ≠ 0) =
                    a (termStratVarBits k n r (natPlayToBits (prefixMask r.val p))) :=
                  decide_bool_ite_ne_zero _
                rw [natPlayToBits_prefixMask r.val p] at hrw
                exact hrw
              simp only [Lit.eval, hbit]
              cases a (termStratVarBits k n r (maskBits k r.val bs)) <;> rfl)
          simp only [Lit.eval, beq_false, Bool.not_eq_true'] at hlast
          have hpN : I.payoff (n + 1) p = a (payVarBits k n (n + 1) (Nat.le_refl _) bs) := by
            change (if hi : n + 1 ≤ n + 1 then a (payVarBits k n (n + 1) hi bs) else false) = _
            exact st_dite_pos (Nat.le_refl (n + 1)) _ _
          have hpay' : I.payoff (n + 1) p = true := hpay
          rw [hpN, hlast] at hpay'; cases hpay'
      | stepFail i m hi hm htop hbot =>
          have hiLe : i ≤ n := Nat.le_of_succ_le_succ hi
          let ms := natPlayToBits m
          let zs : List Bool := List.ofFn (fun r : Fin k =>
            a (stepRedVarBits k n i hiLe r (maskBits k (r.val + 1) ms)))
          have hms : ms ∈ allBitLists k := mem_allBitLists_of_length ms (length_natPlayToBits m)
          have hzs : zs ∈ allBitLists k := mem_allBitLists_of_length zs List.length_ofFn
          have hcl := hall _ (stepClause_mem_giKCNF hiLe hms hzs)
          have hRedEq : ∀ r : Fin k,
              decide (I.stepRed i r (prefixMask (r.val + 1) m) ≠ 0) = zs.getD r.val false := by
            intro r
            have hsr : I.stepRed i r (prefixMask (r.val + 1) m) =
                if a (stepRedVarBits k n i hiLe r (natPlayToBits (prefixMask (r.val + 1) m)))
                then 1 else 0 := by
              change (if h : i ≤ n then
                  if a (stepRedVarBits k n i h r (natPlayToBits (prefixMask (r.val + 1) m)))
                  then 1 else 0 else 0) = _
              exact st_dite_pos hiLe _ _
            have hrw : decide (I.stepRed i r (prefixMask (r.val + 1) m) ≠ 0) =
                a (stepRedVarBits k n i hiLe r (natPlayToBits (prefixMask (r.val + 1) m))) :=
              (decide_ne_zero_congr hsr).trans (decide_bool_ite_ne_zero _)
            rw [natPlayToBits_prefixMask (r.val + 1) m] at hrw
            refine hrw.trans ?_
            simp only [zs, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, ↓reduceDIte,
              Option.getD_some]
            rfl
          have hTopEq : natPlayToBits (I.topPlay i m) = mergeTopBits k ms zs := by
            apply List.ext_getElem
            · simp [natPlayToBits, mergeTopBits]
            · intro j hj1 hj2
              rw [length_natPlayToBits] at hj1
              let r : Fin k := ⟨j, hj1⟩
              simp only [natPlayToBits, mergeTopBits, List.getElem_ofFn, List.getElem_map,
                List.getElem_finRange]
              by_cases hevR : r.val % 2 = 0
              · have ht : I.topPlay i m r = m r := by
                  dsimp only [GIKInstance.topPlay]; exact st_ite_pos hevR _ _
                have h1 : decide (I.topPlay i m ⟨j, hj1⟩ ≠ 0) = ms.getD j false :=
                  (decide_ne_zero_congr ht).trans (getD_natPlayToBits m r).symm
                exact h1.trans (st_ite_pos hevR (ms.getD j false) (zs.getD j false)).symm
              · have ht : I.topPlay i m r = I.stepRed i r (prefixMask (r.val + 1) m) := by
                  dsimp only [GIKInstance.topPlay]; exact st_ite_neg hevR _ _
                have h1 : decide (I.topPlay i m ⟨j, hj1⟩ ≠ 0) = zs.getD j false :=
                  (decide_ne_zero_congr ht).trans (hRedEq r)
                exact h1.trans (st_ite_neg hevR (ms.getD j false) (zs.getD j false)).symm
          have hBotEq : natPlayToBits (I.botPlay i m) = mergeBotBits k ms zs := by
            apply List.ext_getElem
            · simp [natPlayToBits, mergeBotBits]
            · intro j hj1 hj2
              rw [length_natPlayToBits] at hj1
              let r : Fin k := ⟨j, hj1⟩
              simp only [natPlayToBits, mergeBotBits, List.getElem_ofFn, List.getElem_map,
                List.getElem_finRange]
              by_cases hevR : r.val % 2 = 0
              · have hb : I.botPlay i m r = I.stepRed i r (prefixMask (r.val + 1) m) := by
                  dsimp only [GIKInstance.botPlay]; exact st_ite_pos hevR _ _
                have h1 : decide (I.botPlay i m ⟨j, hj1⟩ ≠ 0) = zs.getD j false :=
                  (decide_ne_zero_congr hb).trans (hRedEq r)
                exact h1.trans (st_ite_pos hevR (zs.getD j false) (ms.getD j false)).symm
              · have hb : I.botPlay i m r = m r := by
                  dsimp only [GIKInstance.botPlay]; exact st_ite_neg hevR _ _
                have h1 : decide (I.botPlay i m ⟨j, hj1⟩ ≠ 0) = ms.getD j false :=
                  (decide_ne_zero_congr hb).trans (getD_natPlayToBits m r).symm
                exact h1.trans (st_ite_neg hevR (zs.getD j false) (ms.getD j false)).symm
          have htopPay : a (payVarBits k n i (Nat.le_succ_of_le hiLe) (mergeTopBits k ms zs)) =
              true := by
            have hp : I.payoff i (I.topPlay i m) =
                a (payVarBits k n i (Nat.le_succ_of_le hiLe) (natPlayToBits (I.topPlay i m))) := by
              change (if h : i ≤ n + 1 then
                  a (payVarBits k n i h (natPlayToBits (I.topPlay i m))) else false) = _
              exact st_dite_pos (Nat.le_succ_of_le hiLe) _ _
            rw [hp, hTopEq] at htop
            exact htop
          have htopLit : (⟨payVarBits k n i (Nat.le_succ_of_le hiLe) (mergeTopBits k ms zs),
              false⟩ : Lit (giKVarCount k n)).eval a = false := by
            simp only [Lit.eval, htopPay]; rfl
          have hlast := clause_false_lits_force_last2 hcl (fun l hl => by
            simp only [List.mem_map, List.mem_finRange, true_and] at hl
            obtain ⟨r, rfl⟩ := hl
            have hzr : zs.getD r.val false =
                a (stepRedVarBits k n i hiLe r (maskBits k (r.val + 1) ms)) := by
              simp [zs, List.getD_eq_getElem?_getD, r.isLt]
            simp only [Lit.eval, hzr]
            cases a (stepRedVarBits k n i hiLe r (maskBits k (r.val + 1) ms)) <;> rfl) htopLit
          simp only [Lit.eval, beq_true] at hlast
          have hbotPay : a (payVarBits k n (i + 1) (Nat.succ_le_succ hiLe)
              (mergeBotBits k ms zs)) = false := by
            have hp : I.payoff (i + 1) (I.botPlay i m) =
                a (payVarBits k n (i + 1) (Nat.succ_le_succ hiLe)
                    (natPlayToBits (I.botPlay i m))) := by
              change (if h : i + 1 ≤ n + 1 then
                  a (payVarBits k n (i + 1) h (natPlayToBits (I.botPlay i m))) else false) = _
              exact st_dite_pos (Nat.succ_le_succ hiLe) _ _
            rw [hp, hBotEq] at hbot
            exact hbot
          rw [hlast] at hbotPay; cases hbotPay

/-! ## Section 2: Polynomial-Size `G_k^*`, `G_k`, `G_{k+1}^*`, & `G` Refutations and `Π^q_k-IND` -/

/-- Closed de Bruijn binary decision tree over `.bvar (rem - 1) .. .bvar 0` ending at `leaf acc`. -/
def muxClosed (leaf : Nat → QForm) : Nat → Nat → QForm
  | 0, acc => leaf acc
  | m + 1, acc =>
      .and (.imp (.neg (.bvar m)) (muxClosed leaf m (2 * acc)))
           (.imp (.bvar m) (muxClosed leaf m (2 * acc + 1)))

/-- Partially opened decision tree whose outer `ts.length` layers branch on `ts` and whose inner
`rem` layers remain bound by `.bvar (rem - 1) .. .bvar 0`. -/
def muxPartial (leaf : Nat → QForm) (rem : Nat) : List QForm → Nat → QForm
  | [], acc => muxClosed leaf rem acc
  | t :: ts, acc =>
      .and (.imp (.neg t) (muxPartial leaf rem ts (2 * acc)))
           (.imp t (muxPartial leaf rem ts (2 * acc + 1)))

/-- Wrap `rem` alternating quantifiers (`wt = true` starts with `∃`, `false` starts with `∀`). -/
def wrapQuant : Nat → Bool → QForm → QForm
  | 0, _, M => M
  | m + 1, true, M => .ex (wrapQuant m false M)
  | m + 1, false, M => .all (wrapQuant m true M)

/-- Payoff leaf formula `P_{i, acc}` (defaulting to `.bot` out of range). -/
def payLeaf (k n i acc : Nat) : QForm :=
  if hi : i ≤ n + 1 then
    if hc : acc < 2 ^ k then .fvar (payVar k n i hi acc hc).val else .bot
  else .bot

/-- The `Σ^q_k` formula `Φ_k(i)` asserting that White wins game `M_i` (`0 ≤ i ≤ n + 1`). -/
def giKWinQForm (k n i : Nat) : QForm :=
  wrapQuant k true (muxClosed (payLeaf k n i) k 0)

/-- `payLeaf k n i acc` is quantifier-free and locally closed (`IsQFree = true`). -/
theorem isQFree_payLeaf (k n i acc : Nat) : IsQFree (payLeaf k n i acc) = true := by
  dsimp only [payLeaf]
  split
  · split <;> rfl
  · rfl

/-- `payLeaf k n i acc` has unit syntax-tree size `1`. -/
theorem qSize_payLeaf (k n i acc : Nat) : qSize (payLeaf k n i acc) = 1 := by
  dsimp only [payLeaf]
  split
  · split <;> rfl
  · rfl

/-- Every free variable in `payLeaf k n i acc` is strictly below `giKVarCount k n`. -/
theorem qVarsLt_payLeaf (k n i acc : Nat) :
    qVarsLt (giKVarCount k n) (payLeaf k n i acc) = true := by
  dsimp only [payLeaf]
  split
  · split
    · next hi hc => exact decide_eq_true (payVar k n i hi acc hc).isLt
    · rfl
  · rfl

/-- When `i ≤ n + 1` and `bs.length = k`, `payLeaf k n i (accBits 0 bs)` equals `.fvar` of
`payVarBits k n i hi bs`. -/
theorem payLeaf_eq_payVarBits {k n i : Nat} (hi : i ≤ n + 1) {bs : List Bool}
    (hbs : bs.length = k) :
    payLeaf k n i (accBits 0 bs) = .fvar (payVarBits k n i hi bs).val := by
  have hc : accBits 0 bs < 2 ^ k := by
    rw [← codeOfBits_of_length hbs]; exact codeOfBits_lt k bs
  dsimp only [payLeaf, payVarBits]
  rw [st_dite_pos hi, st_dite_pos hc]
  congr 1
  dsimp only [payVar]
  congr 1
  exact (codeOfBits_of_length hbs).symm

private theorem noQuant_muxClosed {leaf : Nat → QForm} (hL : ∀ a, noQuant (leaf a) = true) :
    ∀ (m acc : Nat), noQuant (muxClosed leaf m acc) = true
  | 0, acc => hL acc
  | m + 1, acc => by
      simp only [muxClosed, noQuant, noQuant_muxClosed hL m (2 * acc),
        noQuant_muxClosed hL m (2 * acc + 1), Bool.and_self]

private theorem lcQ_muxClosed {leaf : Nat → QForm} (hL : ∀ a, lcQ 0 (leaf a) = true) :
    ∀ (m d acc : Nat), m ≤ d → lcQ d (muxClosed leaf m acc) = true
  | 0, d, acc, _ => lcQ_mono (Nat.zero_le d) (leaf acc) (hL acc)
  | m + 1, d, acc, hmd => by
      have hm : m < d := Nat.lt_of_succ_le hmd
      simp only [muxClosed, lcQ, decide_eq_true hm,
        lcQ_muxClosed hL m d (2 * acc) (Nat.le_of_lt hm),
        lcQ_muxClosed hL m d (2 * acc + 1) (Nat.le_of_lt hm), Bool.and_self]

private theorem lcQ_wrapQuant :
    ∀ (m d : Nat) (wt : Bool) (M : QForm),
      lcQ (d + m) M = true → lcQ d (wrapQuant m wt M) = true
  | 0, _, _, _, h => h
  | m + 1, d, true, M, h => by
      dsimp only [wrapQuant, lcQ]
      exact lcQ_wrapQuant m (d + 1) false M
        (by simpa only [Nat.add_right_comm, Nat.add_assoc] using h)
  | m + 1, d, false, M, h => by
      dsimp only [wrapQuant, lcQ]
      exact lcQ_wrapQuant m (d + 1) true M
        (by simpa only [Nat.add_right_comm, Nat.add_assoc] using h)

private theorem hasRank1_of_noQuant :
    ∀ φ : QForm, noQuant φ = true → hasSigmaRank 1 φ = true ∧ hasPiRank 1 φ = true
  | .bot, _ | .top, _ | .fvar _, _ | .bvar _, _ => ⟨rfl, rfl⟩
  | .neg φ, h =>
      let ih := hasRank1_of_noQuant φ h
      ⟨ih.2, ih.1⟩
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [noQuant, Bool.and_eq_true] at h
      obtain ⟨s1, p1⟩ := hasRank1_of_noQuant φ h.1
      obtain ⟨s2, p2⟩ := hasRank1_of_noQuant ψ h.2
      exact ⟨Bool.and_eq_true _ _ |>.mpr ⟨s1, s2⟩, Bool.and_eq_true _ _ |>.mpr ⟨p1, p2⟩⟩
  | .imp φ ψ, h => by
      simp only [noQuant, Bool.and_eq_true] at h
      obtain ⟨s1, p1⟩ := hasRank1_of_noQuant φ h.1
      obtain ⟨s2, p2⟩ := hasRank1_of_noQuant ψ h.2
      exact ⟨Bool.and_eq_true _ _ |>.mpr ⟨p1, s2⟩, Bool.and_eq_true _ _ |>.mpr ⟨s1, p2⟩⟩
  | .ex _, h | .all _, h => Bool.noConfusion h

private theorem hasRank_wrapQuant {M : QForm} (hM : noQuant M = true) :
    ∀ m : Nat,
      hasSigmaRank m (wrapQuant m true M) = true ∧
      hasPiRank m (wrapQuant m false M) = true
  | 0 => ⟨hM, hM⟩
  | 1 => hasRank1_of_noQuant M hM
  | m + 2 =>
      let ih := hasRank_wrapQuant hM (m + 1)
      ⟨ih.2, ih.1⟩

/-- Every game-value formula `giKWinQForm k n i` belongs to `Σ^q_k` (`IsSigmaQ k = true`). -/
theorem isSigmaQ_giKWinQForm (k n i : Nat) :
    IsSigmaQ k (giKWinQForm k n i) = true := by
  have hnq : noQuant (muxClosed (payLeaf k n i) k 0) = true :=
    noQuant_muxClosed (fun a => ((Bool.and_eq_true _ _).mp (isQFree_payLeaf k n i a)).1) k 0
  have hlc : lcQ (0 + k) (muxClosed (payLeaf k n i) k 0) = true :=
    lcQ_muxClosed (fun a => ((Bool.and_eq_true _ _).mp (isQFree_payLeaf k n i a)).2)
      k (0 + k) 0 (by omega)
  simp only [IsSigmaQ, giKWinQForm, Bool.and_eq_true]
  exact ⟨(hasRank_wrapQuant hnq k).1, lcQ_wrapQuant k 0 true _ hlc⟩

private theorem qSize_muxClosed_add {leaf : Nat → QForm} (hL : ∀ a, qSize (leaf a) = 1) :
    ∀ (m acc : Nat), qSize (muxClosed leaf m acc) + 6 ≤ 7 * 2 ^ m
  | 0, acc => by rw [muxClosed, hL acc]; omega
  | m + 1, acc => by
      have ih0 := qSize_muxClosed_add hL m (2 * acc)
      have ih1 := qSize_muxClosed_add hL m (2 * acc + 1)
      dsimp only [muxClosed, qSize]
      rw [Nat.pow_succ]
      omega

private theorem qSize_muxClosed {leaf : Nat → QForm} (hL : ∀ a, qSize (leaf a) = 1)
    (m acc : Nat) : qSize (muxClosed leaf m acc) ≤ 7 * 2 ^ m :=
  Nat.le_trans (Nat.le_add_right _ 6) (qSize_muxClosed_add hL m acc)

private theorem qSize_muxPartial_add {leaf : Nat → QForm} (hL : ∀ a, qSize (leaf a) = 1)
    (rem : Nat) :
    ∀ (ts : List QForm) (acc : Nat),
      (∀ t ∈ ts, qSize t = 1) →
      qSize (muxPartial leaf rem ts acc) + 6 ≤ 7 * 2 ^ (ts.length + rem)
  | [], acc, _ => by
      simpa only [muxPartial, List.length_nil, Nat.zero_add] using
        qSize_muxClosed_add hL rem acc
  | t :: ts, acc, hts => by
      have ht : qSize t = 1 := hts t List.mem_cons_self
      have hrest : ∀ x ∈ ts, qSize x = 1 := fun x hx => hts x (List.mem_cons_of_mem _ hx)
      have ih0 := qSize_muxPartial_add hL rem ts (2 * acc) hrest
      have ih1 := qSize_muxPartial_add hL rem ts (2 * acc + 1) hrest
      dsimp only [muxPartial, qSize, List.length_cons]
      have hpow : 2 ^ (ts.length + 1 + rem) = 2 * 2 ^ (ts.length + rem) := by
        rw [Nat.add_right_comm ts.length 1 rem, Nat.pow_succ, Nat.mul_comm]
      rw [ht, hpow]
      omega

private theorem qSize_muxPartial {leaf : Nat → QForm} (hL : ∀ a, qSize (leaf a) = 1)
    (rem : Nat) (ts : List QForm) (acc : Nat) (hts : ∀ t ∈ ts, qSize t = 1) :
    qSize (muxPartial leaf rem ts acc) ≤ 7 * 2 ^ (ts.length + rem) :=
  Nat.le_trans (Nat.le_add_right _ 6) (qSize_muxPartial_add hL rem ts acc hts)

private theorem qSize_wrapQuant :
    ∀ (m : Nat) (wt : Bool) (M : QForm), qSize (wrapQuant m wt M) = qSize M + m
  | 0, _, M => by simp [wrapQuant]
  | m + 1, true, M => by
      dsimp only [wrapQuant, qSize]; rw [qSize_wrapQuant m false M]; omega
  | m + 1, false, M => by
      dsimp only [wrapQuant, qSize]; rw [qSize_wrapQuant m true M]; omega

/-- Size bound `qSize (giKWinQForm k n i) ≤ 7 * 2 ^ k + k` independent of `n` and `i`. -/
theorem qSize_giKWinQForm_le (k n i : Nat) :
    qSize (giKWinQForm k n i) ≤ 7 * 2 ^ k + k := by
  dsimp only [giKWinQForm]
  rw [qSize_wrapQuant]
  exact Nat.add_le_add_right (qSize_muxClosed (qSize_payLeaf k n i) k 0) k

private theorem openQ_muxClosed {leaf : Nat → QForm} (hL : ∀ a, lcQ 0 (leaf a) = true)
    (m acc : Nat) (B : QForm) :
    openQ m B (muxClosed leaf (m + 1) acc) = muxPartial leaf m [B] acc := by
  have hc0 := openQ_id_of_lcQ (Nat.le_refl m) B (muxClosed leaf m (2 * acc))
    (lcQ_muxClosed hL m m (2 * acc) (Nat.le_refl m))
  have hc1 := openQ_id_of_lcQ (Nat.le_refl m) B (muxClosed leaf m (2 * acc + 1))
    (lcQ_muxClosed hL m m (2 * acc + 1) (Nat.le_refl m))
  dsimp only [muxClosed, muxPartial, openQ]
  simp only [↓reduceIte, hc0, hc1]

private theorem openQ_muxPartial {leaf : Nat → QForm} (hL : ∀ a, lcQ 0 (leaf a) = true)
    (m : Nat) :
    ∀ (ts : List QForm) (acc : Nat) (B : QForm),
      (∀ t ∈ ts, lcQ 0 t = true) →
      openQ m B (muxPartial leaf (m + 1) ts acc) = muxPartial leaf m (ts ++ [B]) acc
  | [], acc, B, _ => openQ_muxClosed hL m acc B
  | t :: ts, acc, B, hts => by
      have ht := openQ_id_of_lcQ (Nat.zero_le m) B t (hts t List.mem_cons_self)
      have hrest : ∀ x ∈ ts, lcQ 0 x = true := fun x hx => hts x (List.mem_cons_of_mem _ hx)
      dsimp only [muxPartial, openQ, List.cons_append]
      rw [ht, openQ_muxPartial hL m ts (2 * acc) B hrest,
        openQ_muxPartial hL m ts (2 * acc + 1) B hrest]

private theorem openQ_wrapQuant :
    ∀ (m d : Nat) (wt : Bool) (B M : QForm),
      openQ d B (wrapQuant m wt M) = wrapQuant m wt (openQ (d + m) B M)
  | 0, d, _, _, _ => by rw [Nat.add_zero]; rfl
  | m + 1, d, true, B, M => by
      dsimp only [wrapQuant, openQ]
      rw [openQ_wrapQuant m (d + 1) false B M]
      have heq : d + 1 + m = d + (m + 1) := by omega
      rw [heq]
  | m + 1, d, false, B, M => by
      dsimp only [wrapQuant, openQ]
      rw [openQ_wrapQuant m (d + 1) true B M]
      have heq : d + 1 + m = d + (m + 1) := by omega
      rw [heq]

private theorem openQ_zero_wrapQuant_muxPartial {leaf : Nat → QForm}
    (hL : ∀ a, lcQ 0 (leaf a) = true) (m : Nat) (wt : Bool)
    (ts : List QForm) (hts : ∀ t ∈ ts, lcQ 0 t = true) (acc : Nat) (B : QForm) :
    openQ 0 B (wrapQuant m wt (muxPartial leaf (m + 1) ts acc)) =
      wrapQuant m wt (muxPartial leaf m (ts ++ [B]) acc) := by
  rw [openQ_wrapQuant, Nat.zero_add, openQ_muxPartial hL m ts acc B hts]

private theorem qVarsLt_mono {a b : Nat} (hab : a ≤ b) :
    ∀ φ : QForm, qVarsLt a φ = true → qVarsLt b φ = true
  | .bot, _ | .top, _ | .bvar _, _ => rfl
  | .fvar v, h => decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) hab)
  | .neg φ, h | .ex φ, h | .all φ, h => qVarsLt_mono hab φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      simp only [qVarsLt, Bool.and_eq_true] at h ⊢
      exact ⟨qVarsLt_mono hab φ h.1, qVarsLt_mono hab ψ h.2⟩

private theorem usesVarQ_eq_false_of_qVarsLt {B q : Nat} (hle : B ≤ q) :
    ∀ φ : QForm, qVarsLt B φ = true → usesVarQ q φ = false
  | .bot, _ | .top, _ | .bvar _, _ => rfl
  | .fvar v, h => by
      have hv : v < B := of_decide_eq_true h
      exact decide_eq_false (by omega)
  | .neg φ, h | .ex φ, h | .all φ, h => usesVarQ_eq_false_of_qVarsLt hle φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      simp only [qVarsLt, Bool.and_eq_true] at h
      simp only [usesVarQ, usesVarQ_eq_false_of_qVarsLt hle φ h.1,
        usesVarQ_eq_false_of_qVarsLt hle ψ h.2, Bool.or_self]

private theorem freshForSeq_of_qVarsLt {q : Nat} {Γ Δ : List QForm} {A : QForm}
    (hΓ : ∀ γ ∈ Γ, qVarsLt q γ = true) (hΔ : ∀ δ ∈ Δ, qVarsLt q δ = true)
    (hA : qVarsLt q A = true) : freshForSeq q Γ Δ A = true := by
  have h1 : Γ.any (usesVarQ q) = false := by
    cases h : Γ.any (usesVarQ q) with
    | false => rfl
    | true =>
        obtain ⟨x, hx, hux⟩ := List.any_eq_true.mp h
        rw [usesVarQ_eq_false_of_qVarsLt (Nat.le_refl q) x (hΓ x hx)] at hux
        cases hux
  have h2 : Δ.any (usesVarQ q) = false := by
    cases h : Δ.any (usesVarQ q) with
    | false => rfl
    | true =>
        obtain ⟨x, hx, hux⟩ := List.any_eq_true.mp h
        rw [usesVarQ_eq_false_of_qVarsLt (Nat.le_refl q) x (hΔ x hx)] at hux
        cases hux
  have h3 := usesVarQ_eq_false_of_qVarsLt (Nat.le_refl q) A hA
  simp only [freshForSeq, h1, h2, h3]; rfl

private theorem qVarsLt_muxClosed {B : Nat} {leaf : Nat → QForm}
    (hL : ∀ a, qVarsLt B (leaf a) = true) :
    ∀ (m acc : Nat), qVarsLt B (muxClosed leaf m acc) = true
  | 0, acc => hL acc
  | m + 1, acc => by
      simp only [muxClosed, qVarsLt, qVarsLt_muxClosed hL m (2 * acc),
        qVarsLt_muxClosed hL m (2 * acc + 1), Bool.and_self, Bool.true_and]

private theorem qVarsLt_muxPartial {B : Nat} {leaf : Nat → QForm}
    (hL : ∀ a, qVarsLt B (leaf a) = true) (rem : Nat) :
    ∀ (ts : List QForm) (acc : Nat),
      (∀ t ∈ ts, qVarsLt B t = true) →
      qVarsLt B (muxPartial leaf rem ts acc) = true
  | [], acc, _ => qVarsLt_muxClosed hL rem acc
  | t :: ts, acc, hts => by
      have ht := hts t List.mem_cons_self
      have hr : ∀ x ∈ ts, qVarsLt B x = true := fun x hx => hts x (List.mem_cons_of_mem _ hx)
      simp only [muxPartial, qVarsLt, ht, qVarsLt_muxPartial hL rem ts (2 * acc) hr,
        qVarsLt_muxPartial hL rem ts (2 * acc + 1) hr, Bool.and_self]

private theorem qVarsLt_wrapQuant {B : Nat} :
    ∀ (m : Nat) (wt : Bool) (M : QForm),
      qVarsLt B M = true → qVarsLt B (wrapQuant m wt M) = true
  | 0, _, _, h => h
  | m + 1, true, M, h => qVarsLt_wrapQuant m false M h
  | m + 1, false, M, h => qVarsLt_wrapQuant m true M h

/-! ### `GStarProof 0` Combinators & Step/Width Factorization -/

/-- Maximum `seqSize` occurring at any node of a `GStarProof`. -/
def maxNodeSeqSize {i : Nat} {Γ Δ : List QForm} (d : GStarProof i Γ Δ) : Nat :=
  max (seqSize Γ Δ) <| match d with
    | .ax _ _ _ | .botL _ | .topR _ => 0
    | .weakenL _ d | .weakenR _ d | .contractL _ d | .contractR _ d
    | .exchangeL _ _ d | .exchangeR _ _ d | .negL _ d | .negR _ d
    | .andL _ _ d | .orR _ _ d | .impR _ _ d
    | .exR _ _ _ d | .exL _ _ _ d | .allL _ _ _ d | .allR _ _ _ d => maxNodeSeqSize d
    | .andR _ _ d₁ d₂ | .orL _ _ d₁ d₂ | .impL _ _ d₁ d₂
    | .cut _ _ d₁ d₂ => max (maxNodeSeqSize d₁) (maxNodeSeqSize d₂)

/-- `gStarSize d` is bounded by `gStarStepCount d * W` whenever `maxNodeSeqSize d ≤ W`. -/
theorem gStarSize_le_steps_mul {i : Nat} {Γ Δ : List QForm}
    (d : GStarProof i Γ Δ) {W : Nat} (hW : maxNodeSeqSize d ≤ W) :
    gStarSize d ≤ gStarStepCount d * W := by
  induction d with
  | ax _ _ _ | botL _ | topR _ =>
      dsimp only [maxNodeSeqSize] at hW
      simp only [gStarSize, gStarStepCount, Nat.one_mul, Nat.add_zero]
      omega
  | weakenL _ d ih | weakenR _ d ih | contractL _ d ih | contractR _ d ih
  | exchangeL _ _ d ih | exchangeR _ _ d ih | negL _ d ih | negR _ d ih
  | andL _ _ d ih | orR _ _ d ih | impR _ _ d ih
  | exR _ _ _ d ih | exL _ _ _ d ih | allL _ _ _ d ih | allR _ _ _ d ih =>
      dsimp only [maxNodeSeqSize] at hW
      have h1 : seqSize _ _ ≤ W := Nat.le_trans (Nat.le_max_left _ _) hW
      have h2 := ih (Nat.le_trans (Nat.le_max_right _ _) hW)
      simp only [gStarSize, gStarStepCount, Nat.add_mul, Nat.one_mul]
      omega
  | andR _ _ d₁ d₂ ih₁ ih₂ | orL _ _ d₁ d₂ ih₁ ih₂ | impL _ _ d₁ d₂ ih₁ ih₂
  | cut _ _ d₁ d₂ ih₁ ih₂ =>
      dsimp only [maxNodeSeqSize] at hW
      have h1 : seqSize _ _ ≤ W := Nat.le_trans (Nat.le_max_left _ _) hW
      have hm := Nat.le_trans (Nat.le_max_right _ _) hW
      have h2 := ih₁ (Nat.le_trans (Nat.le_max_left _ _) hm)
      have h3 := ih₂ (Nat.le_trans (Nat.le_max_right _ _) hm)
      simp only [gStarSize, gStarStepCount, Nat.add_mul, Nat.one_mul]
      omega

/-- Signed literal `.fvar v` (`b = true`) or `.neg (.fvar v)` (`b = false`) in `QForm`. -/
def varLitQ (v : Nat) (b : Bool) : QForm :=
  if b then .fvar v else .neg (.fvar v)

/-- Boolean constant `.top` (`b = true`) or `.bot` (`b = false`) in `QForm`. -/
def constQ (b : Bool) : QForm :=
  if b then .top else .bot

private theorem isQFree_constQ (b : Bool) : IsQFree (constQ b) = true := by
  cases b <;> rfl

private theorem qSize_constQ (b : Bool) : qSize (constQ b) = 1 := by
  cases b <;> rfl

private theorem qVarsLt_constQ (B : Nat) (b : Bool) : qVarsLt B (constQ b) = true := by
  cases b <;> rfl

private theorem qSize_varLitQ_le (v : Nat) (b : Bool) : qSize (varLitQ v b) ≤ 2 := by
  cases b
  · dsimp only [varLitQ, qSize]; simp only [Bool.false_eq_true, ↓reduceIte, qSize]; omega
  · dsimp only [varLitQ, qSize]; simp only [↓reduceIte, qSize]; omega

private theorem qVarsLt_varLitQ {B v : Nat} (hv : v < B) (b : Bool) :
    qVarsLt B (varLitQ v b) = true := by
  cases b <;> exact decide_eq_true hv

/-- Propositional case-split on `.fvar v` in `GStarProof i` (`5` inference steps). -/
def gStarSplitVar {i : Nat} {Γ Δ : List QForm} (v : Nat)
    (dTrue : GStarProof i (varLitQ v true :: Γ) Δ)
    (dFalse : GStarProof i (varLitQ v false :: Γ) Δ) :
    GStarProof i Γ Δ :=
  .cut (.fvar v) (isSigmaQ_of_isQFree i (φ := .fvar v) rfl)
    (.cut (.neg (.fvar v)) (isSigmaQ_of_isQFree i (φ := .neg (.fvar v)) rfl)
      (.negR (.fvar v) (.ax (.fvar v) List.mem_cons_self List.mem_cons_self))
      (.weakenR (.fvar v) dFalse))
    dTrue

private theorem gStarSplitVar_steps {i : Nat} {Γ Δ : List QForm} (v : Nat)
    (dT : GStarProof i (varLitQ v true :: Γ) Δ)
    (dF : GStarProof i (varLitQ v false :: Γ) Δ) :
    gStarStepCount (gStarSplitVar v dT dF) = gStarStepCount dT + gStarStepCount dF + 5 := by
  dsimp only [gStarSplitVar, gStarStepCount]
  have h1 : @gStarStepCount i (.fvar v :: Γ) Δ dT = gStarStepCount dT := rfl
  have h2 : @gStarStepCount i (.neg (.fvar v) :: Γ) Δ dF = gStarStepCount dF := rfl
  rw [h1, h2]
  omega

private theorem gStarSplitVar_maxSeq {i : Nat} {Γ Δ : List QForm} (v : Nat)
    (dT : GStarProof i (varLitQ v true :: Γ) Δ)
    (dF : GStarProof i (varLitQ v false :: Γ) Δ) :
    maxNodeSeqSize (gStarSplitVar v dT dF) ≤
      max (seqSize Γ Δ + 4) (max (maxNodeSeqSize dT) (maxNodeSeqSize dF)) := by
  dsimp only [gStarSplitVar, maxNodeSeqSize]
  have h1 : @maxNodeSeqSize i (.fvar v :: Γ) Δ dT = maxNodeSeqSize dT := rfl
  have h2 : @maxNodeSeqSize i (.neg (.fvar v) :: Γ) Δ dF = maxNodeSeqSize dF := rfl
  rw [h1, h2]
  simp only [seqSize, qListSize, qSize]
  omega

/-- Certificate that quantifier-free term `t` has Boolean value `b` in context `Γ`. -/
inductive TermCert (Γ : List QForm) : QForm → Bool → Type
  | isConst (b : Bool) : TermCert Γ (constQ b) b
  | inCtx (v : Nat) (b : Bool) (h : varLitQ v b ∈ Γ) : TermCert Γ (.fvar v) b

/-- Weaken a `TermCert` across an added antecedent formula `A`. -/
def TermCert.weakenL {Γ : List QForm} {t : QForm} {b : Bool} (A : QForm) :
    TermCert Γ t b → TermCert (A :: Γ) t b
  | .isConst b => .isConst b
  | .inCtx v b h => .inCtx v b (List.mem_cons_of_mem A h)

private theorem TermCert.qSize_eq_one {Γ : List QForm} {t : QForm} {b : Bool} :
    TermCert Γ t b → qSize t = 1
  | .isConst b => qSize_constQ b
  | .inCtx _ _ _ => rfl

/-- Indexed list of certified quantifier-free bit terms matching `bs : List Bool`. -/
inductive CertList (Γ : List QForm) : List QForm → List Bool → Type
  | nil : CertList Γ [] []
  | cons {t : QForm} {b : Bool} {ts : List QForm} {bs : List Bool}
      (hd : TermCert Γ t b) (tl : CertList Γ ts bs) : CertList Γ (t :: ts) (b :: bs)

/-- Append a certified term `(t, b)` at the end of a `CertList`. -/
def CertList.snoc {Γ : List QForm} {ts : List QForm} {bs : List Bool}
    (cl : CertList Γ ts bs) {t : QForm} {b : Bool} (c : TermCert Γ t b) :
    CertList Γ (ts ++ [t]) (bs ++ [b]) :=
  match cl with
  | .nil => .cons c .nil
  | .cons hd tl => .cons hd (tl.snoc c)

/-- Weaken every entry in a `CertList` across `A :: Γ`. -/
def CertList.weakenL {Γ : List QForm} {ts : List QForm} {bs : List Bool}
    (A : QForm) : CertList Γ ts bs → CertList (A :: Γ) ts bs
  | .nil => .nil
  | .cons hd tl => .cons (hd.weakenL A) (tl.weakenL A)

private theorem CertList.lengths_eq {Γ : List QForm} {ts : List QForm} {bs : List Bool} :
    CertList Γ ts bs → ts.length = bs.length
  | .nil => rfl
  | .cons _ tl => congrArg Nat.succ tl.lengths_eq

private theorem CertList.all_qSize_one {Γ : List QForm} {ts : List QForm} {bs : List Bool}
    (cl : CertList Γ ts bs) : ∀ t ∈ ts, qSize t = 1 := by
  induction cl with
  | nil => intro _ h; exact False.elim (List.not_mem_nil h)
  | cons hd _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact hd.qSize_eq_one
      · exact ih x hrest

private def proveTrueR {i : Nat} {Γ Δ : List QForm} {t : QForm} :
    TermCert Γ t true → GStarProof i Γ (t :: Δ)
  | .isConst true => .topR List.mem_cons_self
  | .inCtx v true h => .ax (.fvar v) h List.mem_cons_self

private def refuteFalseL {i : Nat} {Γ Δ : List QForm} {t : QForm} :
    TermCert Γ t false → GStarProof i (t :: Γ) Δ
  | .isConst false => .botL List.mem_cons_self
  | .inCtx v false h =>
      .cut (.neg (.fvar v)) (isSigmaQ_of_isQFree i (φ := .neg (.fvar v)) rfl)
        (.ax (.neg (.fvar v)) (List.mem_cons_of_mem _ h) List.mem_cons_self)
        (.negL (.fvar v) (.ax (.fvar v) List.mem_cons_self List.mem_cons_self))

/-- Right-sequent evaluator reducing `muxPartial leaf 0 ts acc` along `CertList Γ ts bs` to
`leaf (accBits acc bs)` with zero tree duplication. -/
def evalMuxR {i : Nat} {Γ Δ : List QForm} (leaf : Nat → QForm) {ts : List QForm}
    {bs : List Bool} (cl : CertList Γ ts bs) (acc : Nat)
    (dLeaf : GStarProof i Γ (leaf (accBits acc bs) :: Δ)) :
    GStarProof i Γ (muxPartial leaf 0 ts acc :: Δ) :=
  match cl with
  | .nil => dLeaf
  | .cons (t := t) (b := false) (ts := restT) hd tl =>
      let R₀ := muxPartial leaf 0 restT (2 * acc)
      let R₁ := muxPartial leaf 0 restT (2 * acc + 1)
      .andR (.imp (.neg t) R₀) (.imp t R₁)
        (.impR (.neg t) R₀ (.weakenL (.neg t) (evalMuxR leaf tl (2 * acc) dLeaf)))
        (.impR t R₁ (refuteFalseL hd))
  | .cons (t := t) (b := true) (ts := restT) hd tl =>
      let R₀ := muxPartial leaf 0 restT (2 * acc)
      let R₁ := muxPartial leaf 0 restT (2 * acc + 1)
      .andR (.imp (.neg t) R₀) (.imp t R₁)
        (.impR (.neg t) R₀ (.negL t (proveTrueR hd)))
        (.impR t R₁ (.weakenL t (evalMuxR leaf tl (2 * acc + 1) dLeaf)))

/-- Left-sequent evaluator reducing `muxPartial leaf 0 ts acc` along `CertList Γ ts bs` to
`leaf (accBits acc bs)` with zero tree duplication. -/
def evalMuxL {i : Nat} {Γ Δ : List QForm} (leaf : Nat → QForm) {ts : List QForm}
    {bs : List Bool} (cl : CertList Γ ts bs) (acc : Nat)
    (dLeaf : GStarProof i (leaf (accBits acc bs) :: Γ) Δ) :
    GStarProof i (muxPartial leaf 0 ts acc :: Γ) Δ :=
  match cl with
  | .nil => dLeaf
  | .cons (t := t) (b := false) (ts := restT) hd tl =>
      let R₀ := muxPartial leaf 0 restT (2 * acc)
      let R₁ := muxPartial leaf 0 restT (2 * acc + 1)
      .andL (.imp (.neg t) R₀) (.imp t R₁)
        (.impL (.neg t) R₀
          (.weakenL (.imp t R₁) (.negR t (refuteFalseL hd)))
          (.exchangeL (Γ₁ := []) (.imp t R₁) R₀ (.weakenL (.imp t R₁) (evalMuxL leaf tl (2 * acc) dLeaf))))
  | .cons (t := t) (b := true) (ts := restT) hd tl =>
      let R₀ := muxPartial leaf 0 restT (2 * acc)
      let R₁ := muxPartial leaf 0 restT (2 * acc + 1)
      .andL (.imp (.neg t) R₀) (.imp t R₁)
        (.weakenL (.imp (.neg t) R₀)
          (.impL t R₁ (proveTrueR hd) (evalMuxL leaf tl (2 * acc + 1) dLeaf)))

private theorem proveTrueR_steps {i : Nat} {Γ Δ : List QForm} {t : QForm}
    (c : TermCert Γ t true) : gStarStepCount (proveTrueR (i := i) (Δ := Δ) c) = 1 := by
  cases c <;> rfl

private theorem refuteFalseL_steps {i : Nat} {Γ Δ : List QForm} {t : QForm}
    (c : TermCert Γ t false) : gStarStepCount (refuteFalseL (i := i) (Δ := Δ) c) ≤ 4 := by
  cases c <;> [ (dsimp only [refuteFalseL, gStarStepCount]; omega);
                (dsimp only [refuteFalseL, gStarStepCount]; omega) ]

private theorem evalMuxR_steps {i : Nat} {Γ Δ : List QForm} (leaf : Nat → QForm) :
    ∀ {ts : List QForm} {bs : List Bool} (cl : CertList Γ ts bs) (acc : Nat)
      (dLeaf : GStarProof i Γ (leaf (accBits acc bs) :: Δ)),
      gStarStepCount (evalMuxR leaf cl acc dLeaf) ≤ gStarStepCount dLeaf + 8 * bs.length
  | _, _, .nil, _, _ => by
      dsimp only [evalMuxR, gStarStepCount]
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
      exact Nat.le_refl _
  | _, _, @CertList.cons _ t false restT restB hd tl, acc, dLeaf => by
      have hsub := evalMuxR_steps leaf tl (2 * acc) dLeaf
      have hdEq : @gStarStepCount i Γ (leaf (accBits (2 * acc) restB) :: Δ) dLeaf =
          gStarStepCount dLeaf := rfl
      rw [hdEq] at hsub
      have href := refuteFalseL_steps (i := i) (Γ := Γ)
        (Δ := [muxPartial leaf 0 restT (2 * acc + 1)] ++ Δ) hd
      dsimp only [evalMuxR, gStarStepCount, List.length_cons]
      omega
  | _, _, @CertList.cons _ t true restT restB hd tl, acc, dLeaf => by
      have hsub := evalMuxR_steps leaf tl (2 * acc + 1) dLeaf
      have hdEq : @gStarStepCount i Γ (leaf (accBits (2 * acc + 1) restB) :: Δ) dLeaf =
          gStarStepCount dLeaf := rfl
      rw [hdEq] at hsub
      have hpr := proveTrueR_steps (i := i) (Γ := Γ)
        (Δ := [muxPartial leaf 0 restT (2 * acc)] ++ Δ) hd
      dsimp only [evalMuxR, gStarStepCount, List.length_cons]
      omega

private theorem evalMuxL_steps {i : Nat} {Γ Δ : List QForm} (leaf : Nat → QForm) :
    ∀ {ts : List QForm} {bs : List Bool} (cl : CertList Γ ts bs) (acc : Nat)
      (dLeaf : GStarProof i (leaf (accBits acc bs) :: Γ) Δ),
      gStarStepCount (evalMuxL leaf cl acc dLeaf) ≤ gStarStepCount dLeaf + 10 * bs.length
  | _, _, .nil, _, _ => by
      dsimp only [evalMuxL, gStarStepCount]
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
      exact Nat.le_refl _
  | _, _, @CertList.cons _ t false restT restB hd tl, acc, dLeaf => by
      have hsub := evalMuxL_steps leaf tl (2 * acc) dLeaf
      have hdEq : @gStarStepCount i (leaf (accBits (2 * acc) restB) :: Γ) Δ dLeaf =
          gStarStepCount dLeaf := rfl
      rw [hdEq] at hsub
      have href := refuteFalseL_steps (i := i) (Γ := Γ) (Δ := Δ) hd
      dsimp only [evalMuxL, gStarStepCount, List.length_cons]
      omega
  | _, _, @CertList.cons _ t true restT restB hd tl, acc, dLeaf => by
      have hsub := evalMuxL_steps leaf tl (2 * acc + 1) dLeaf
      have hdEq : @gStarStepCount i (leaf (accBits (2 * acc + 1) restB) :: Γ) Δ dLeaf =
          gStarStepCount dLeaf := rfl
      rw [hdEq] at hsub
      have hpr := proveTrueR_steps (i := i) (Γ := Γ) (Δ := Δ) hd
      dsimp only [evalMuxL, gStarStepCount, List.length_cons]
      omega

private theorem refuteFalseL_maxSeq {i : Nat} {Γ Δ : List QForm} {t : QForm}
    (c : TermCert Γ t false) :
    maxNodeSeqSize (refuteFalseL (i := i) (Δ := Δ) c) ≤ seqSize Γ Δ + 6 := by
  cases c with
  | isConst =>
      dsimp only [refuteFalseL, maxNodeSeqSize]
      simp only [constQ, Bool.false_eq_true, ↓reduceIte, seqSize, qListSize, qSize]; omega
  | inCtx v _ _ =>
      dsimp only [refuteFalseL, maxNodeSeqSize, seqSize, qListSize, qSize]; omega

private theorem proveTrueR_maxSeq {i : Nat} {Γ Δ : List QForm} {t : QForm}
    (c : TermCert Γ t true) :
    maxNodeSeqSize (proveTrueR (i := i) (Δ := Δ) c) ≤ seqSize Γ Δ + 1 := by
  cases c with
  | isConst =>
      dsimp only [proveTrueR, maxNodeSeqSize]
      simp only [constQ, ↓reduceIte, seqSize, qListSize, qSize]; omega
  | inCtx v _ _ =>
      dsimp only [proveTrueR, maxNodeSeqSize, seqSize, qListSize, qSize]; omega

private theorem evalMuxR_maxSeq {i : Nat} {Γ Δ : List QForm} (leaf : Nat → QForm)
    (hL : ∀ a, qSize (leaf a) = 1) :
    ∀ {ts : List QForm} {bs : List Bool} (cl : CertList Γ ts bs) (acc : Nat)
      (dLeaf : GStarProof i Γ (leaf (accBits acc bs) :: Δ)),
      maxNodeSeqSize (evalMuxR leaf cl acc dLeaf) ≤
        max (maxNodeSeqSize dLeaf) (seqSize Γ Δ + 7 * 2 ^ bs.length + 6)
  | _, _, .nil, _, _ => by
      dsimp only [evalMuxR]; exact Nat.le_max_left _ _
  | _, _, @CertList.cons _ t false restT restB hd tl, acc, dLeaf => by
      have hts := (CertList.cons hd tl).all_qSize_one
      have hrest : ∀ x ∈ restT, qSize x = 1 := fun x hx => hts x (List.mem_cons_of_mem _ hx)
      have ht1 : qSize t = 1 := hts t List.mem_cons_self
      have hlen := tl.lengths_eq
      have hR0 : qSize (muxPartial leaf 0 restT (2 * acc)) + 6 ≤ 7 * 2 ^ restB.length := by
        simpa only [hlen, Nat.add_zero] using qSize_muxPartial_add hL 0 restT (2 * acc) hrest
      have hR1 : qSize (muxPartial leaf 0 restT (2 * acc + 1)) + 6 ≤ 7 * 2 ^ restB.length := by
        simpa only [hlen, Nat.add_zero] using qSize_muxPartial_add hL 0 restT (2 * acc + 1) hrest
      have hNode : qSize (muxPartial leaf 0 (t :: restT) acc) + 6 ≤
          7 * 2 ^ (false :: restB).length := by
        dsimp only [muxPartial, qSize, List.length_cons]
        rw [ht1, Nat.pow_succ]; omega
      have ih := evalMuxR_maxSeq leaf hL tl (2 * acc) dLeaf
      have hdEq : @maxNodeSeqSize i Γ (leaf (accBits (2 * acc) restB) :: Δ) dLeaf =
          maxNodeSeqSize dLeaf := rfl
      rw [hdEq] at ih
      have href := refuteFalseL_maxSeq (i := i) (Γ := Γ)
        (Δ := [muxPartial leaf 0 restT (2 * acc + 1)] ++ Δ) hd
      dsimp only [evalMuxR, maxNodeSeqSize]
      simp only [seqSize, qListSize, qSize, List.nil_append, List.cons_append,
        List.length_cons, Nat.pow_succ] at ih href hR0 hR1 hNode ⊢
      omega
  | _, _, @CertList.cons _ t true restT restB hd tl, acc, dLeaf => by
      have hts := (CertList.cons hd tl).all_qSize_one
      have hrest : ∀ x ∈ restT, qSize x = 1 := fun x hx => hts x (List.mem_cons_of_mem _ hx)
      have ht1 : qSize t = 1 := hts t List.mem_cons_self
      have hlen := tl.lengths_eq
      have hR0 : qSize (muxPartial leaf 0 restT (2 * acc)) + 6 ≤ 7 * 2 ^ restB.length := by
        simpa only [hlen, Nat.add_zero] using qSize_muxPartial_add hL 0 restT (2 * acc) hrest
      have hR1 : qSize (muxPartial leaf 0 restT (2 * acc + 1)) + 6 ≤ 7 * 2 ^ restB.length := by
        simpa only [hlen, Nat.add_zero] using qSize_muxPartial_add hL 0 restT (2 * acc + 1) hrest
      have hNode : qSize (muxPartial leaf 0 (t :: restT) acc) + 6 ≤
          7 * 2 ^ (true :: restB).length := by
        dsimp only [muxPartial, qSize, List.length_cons]
        rw [ht1, Nat.pow_succ]; omega
      have ih := evalMuxR_maxSeq leaf hL tl (2 * acc + 1) dLeaf
      have hdEq : @maxNodeSeqSize i Γ (leaf (accBits (2 * acc + 1) restB) :: Δ) dLeaf =
          maxNodeSeqSize dLeaf := rfl
      rw [hdEq] at ih
      have hpr := proveTrueR_maxSeq (i := i) (Γ := Γ)
        (Δ := [muxPartial leaf 0 restT (2 * acc)] ++ Δ) hd
      dsimp only [evalMuxR, maxNodeSeqSize]
      simp only [seqSize, qListSize, qSize, List.nil_append, List.cons_append,
        List.length_cons, Nat.pow_succ] at ih hpr hR0 hR1 hNode ⊢
      omega

private theorem evalMuxL_maxSeq {i : Nat} {Γ Δ : List QForm} (leaf : Nat → QForm)
    (hL : ∀ a, qSize (leaf a) = 1) :
    ∀ {ts : List QForm} {bs : List Bool} (cl : CertList Γ ts bs) (acc : Nat)
      (dLeaf : GStarProof i (leaf (accBits acc bs) :: Γ) Δ),
      maxNodeSeqSize (evalMuxL leaf cl acc dLeaf) ≤
        max (maxNodeSeqSize dLeaf) (seqSize Γ Δ + 14 * 2 ^ bs.length + 10)
  | _, _, .nil, _, _ => by
      dsimp only [evalMuxL]; exact Nat.le_max_left _ _
  | _, _, @CertList.cons _ t false restT restB hd tl, acc, dLeaf => by
      have hts := (CertList.cons hd tl).all_qSize_one
      have hrest : ∀ x ∈ restT, qSize x = 1 := fun x hx => hts x (List.mem_cons_of_mem _ hx)
      have ht1 : qSize t = 1 := hts t List.mem_cons_self
      have hlen := tl.lengths_eq
      have hR0 : qSize (muxPartial leaf 0 restT (2 * acc)) + 6 ≤ 7 * 2 ^ restB.length := by
        simpa only [hlen, Nat.add_zero] using qSize_muxPartial_add hL 0 restT (2 * acc) hrest
      have hR1 : qSize (muxPartial leaf 0 restT (2 * acc + 1)) + 6 ≤ 7 * 2 ^ restB.length := by
        simpa only [hlen, Nat.add_zero] using qSize_muxPartial_add hL 0 restT (2 * acc + 1) hrest
      have hNode : qSize (muxPartial leaf 0 (t :: restT) acc) + 6 ≤
          7 * 2 ^ (false :: restB).length := by
        dsimp only [muxPartial, qSize, List.length_cons]
        rw [ht1, Nat.pow_succ]; omega
      have ih := evalMuxL_maxSeq leaf hL tl (2 * acc) dLeaf
      have hdEq : @maxNodeSeqSize i (leaf (accBits (2 * acc) restB) :: Γ) Δ dLeaf =
          maxNodeSeqSize dLeaf := rfl
      rw [hdEq] at ih
      have href := refuteFalseL_maxSeq (i := i) (Γ := Γ) (Δ := Δ) hd
      dsimp only [evalMuxL, maxNodeSeqSize]
      simp only [seqSize, qListSize, qSize, List.nil_append, List.cons_append,
        List.length_cons, Nat.pow_succ] at ih href hR0 hR1 hNode ⊢
      omega
  | _, _, @CertList.cons _ t true restT restB hd tl, acc, dLeaf => by
      have hts := (CertList.cons hd tl).all_qSize_one
      have hrest : ∀ x ∈ restT, qSize x = 1 := fun x hx => hts x (List.mem_cons_of_mem _ hx)
      have ht1 : qSize t = 1 := hts t List.mem_cons_self
      have hlen := tl.lengths_eq
      have hR0 : qSize (muxPartial leaf 0 restT (2 * acc)) + 6 ≤ 7 * 2 ^ restB.length := by
        simpa only [hlen, Nat.add_zero] using qSize_muxPartial_add hL 0 restT (2 * acc) hrest
      have hR1 : qSize (muxPartial leaf 0 restT (2 * acc + 1)) + 6 ≤ 7 * 2 ^ restB.length := by
        simpa only [hlen, Nat.add_zero] using qSize_muxPartial_add hL 0 restT (2 * acc + 1) hrest
      have hNode : qSize (muxPartial leaf 0 (t :: restT) acc) + 6 ≤
          7 * 2 ^ (true :: restB).length := by
        dsimp only [muxPartial, qSize, List.length_cons]
        rw [ht1, Nat.pow_succ]; omega
      have ih := evalMuxL_maxSeq leaf hL tl (2 * acc + 1) dLeaf
      have hdEq : @maxNodeSeqSize i (leaf (accBits (2 * acc + 1) restB) :: Γ) Δ dLeaf =
          maxNodeSeqSize dLeaf := rfl
      rw [hdEq] at ih
      have hpr := proveTrueR_maxSeq (i := i) (Γ := Γ) (Δ := Δ) hd
      dsimp only [evalMuxL, maxNodeSeqSize]
      simp only [seqSize, qListSize, qSize, List.nil_append, List.cons_append,
        List.length_cons, Nat.pow_succ] at ih hpr hR0 hR1 hNode ⊢
      omega

/-! ### Section 2C: CNF Clause Discharge & Polynomial-Size `G_k^*` / `G_k` / `G_{k+1}^*` / `G` Refutations -/

/-- Canonical `QForm` translation of `giKCNF k n` (`cnf.map (fun c => fregeToQForm (clauseToFrege c))`). -/
def giKCNFQ (k n : Nat) : List QForm :=
  (giKCNF k n).map (fun c => fregeToQForm (clauseToFrege c))

private theorem fregeToQForm_clauseToFrege_nil {N : Nat} :
    fregeToQForm (clauseToFrege ([] : Clause N)) = .bot := rfl

private theorem fregeToQForm_clauseToFrege_cons {N : Nat} (l : Lit N) (ls : Clause N) :
    fregeToQForm (clauseToFrege (l :: ls)) =
      .imp (fregeToQForm (litToFrege l).neg) (fregeToQForm (clauseToFrege ls)) := rfl

private theorem qSize_fregeToQForm_lit_neg {N : Nat} (l : Lit N) :
    qSize (fregeToQForm (litToFrege l).neg) ≤ 5 := by
  rcases l with ⟨v, (_ | _)⟩ <;>
    simp [litToFrege, FregeFormula.neg, fregeToQForm, qSize]

private theorem qSize_fregeToQForm_clause {N : Nat} :
    ∀ c : Clause N, qSize (fregeToQForm (clauseToFrege c)) ≤ 6 * c.length + 1
  | [] => by dsimp only [clauseToFrege, fregeToQForm, qSize, List.length_nil]; omega
  | l :: ls => by
      have ih := qSize_fregeToQForm_clause ls
      have hl := qSize_fregeToQForm_lit_neg l
      dsimp only [clauseToFrege, fregeToQForm, qSize, List.length_cons]
      omega

private theorem isQFree_fregeToQForm_clause {N : Nat} (c : Clause N) :
    IsQFree (fregeToQForm (clauseToFrege c)) = true :=
  isQFree_fregeToQForm (clauseToFrege c)

private theorem qVarsLt_giKCNF {k n : Nat} (c : Clause (giKVarCount k n)) :
    qVarsLt (giKVarCount k n) (fregeToQForm (clauseToFrege c)) = true :=
  qVarsLt_fregeToQForm (clauseToFrege c)

private theorem length_filterMap_le {α β : Type _} (f : α → Option β) :
    ∀ l : List α, (l.filterMap f).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      have ih := length_filterMap_le f xs
      dsimp only [List.filterMap]
      cases f x <;> simp only [List.length_cons] <;> omega

private theorem rootClause_length_le (k n : Nat) (bs : List Bool) :
    (rootClause k n bs).length ≤ k + 1 := by
  dsimp only [rootClause]
  have h1 := length_filterMap_le (fun r : Fin k =>
    if r.val % 2 = 0 then
      some (⟨rootStratVarBits k n r (maskBits k r.val bs), !(bs.getD r.val false)⟩ :
        Lit (giKVarCount k n))
    else none) (List.finRange k)
  simp only [List.length_append, List.length_singleton, List.length_finRange] at h1 ⊢
  exact Nat.add_le_add_right h1 1

private theorem termClause_length_le (k n : Nat) (bs : List Bool) :
    (termClause k n bs).length ≤ k + 1 := by
  dsimp only [termClause]
  have h1 := length_filterMap_le (fun r : Fin k =>
    if r.val % 2 = 0 then none
    else some (⟨termStratVarBits k n r (maskBits k r.val bs), !(bs.getD r.val false)⟩ :
      Lit (giKVarCount k n))) (List.finRange k)
  simp only [List.length_append, List.length_singleton, List.length_finRange] at h1 ⊢
  exact Nat.add_le_add_right h1 1

private theorem stepClause_length_le (k n i : Nat) (hi : i ≤ n) (ms zs : List Bool) :
    (stepClause k n i hi ms zs).length = k + 2 := by
  simp [stepClause]

private theorem qListSize_map_cnf_le {N : Nat} {L : Nat}
    (cnf : CNF N) (hlen : ∀ c ∈ cnf, c.length ≤ L) :
    qListSize (cnf.map (fun c => fregeToQForm (clauseToFrege c))) ≤
      cnf.length * (6 * L + 1) := by
  induction cnf with
  | nil => simp [qListSize]
  | cons c rest ih =>
      have hc := hlen c List.mem_cons_self
      have hsz : qSize (fregeToQForm (clauseToFrege c)) ≤ 6 * L + 1 :=
        Nat.le_trans (qSize_fregeToQForm_clause c) (by omega)
      have hrest := ih (fun x hx => hlen x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, qListSize, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem allStepClausesAux_len_and_clLen (k n : Nat) :
    ∀ (m : Nat) (hm : m ≤ n),
      (allStepClausesAux k n m hm).length ≤ (m + 1) * 4 ^ k ∧
      ∀ c ∈ allStepClausesAux k n m hm, c.length ≤ k + 2 := by
  have hStep : ∀ (i : Nat) (hi : i ≤ n),
      (stepClausesAt k n i hi).length ≤ 4 ^ k ∧
      ∀ c ∈ stepClausesAt k n i hi, c.length ≤ k + 2 := by
    intro i hi
    refine ⟨?_, fun c hc => ?_⟩
    · dsimp only [stepClausesAt]
      have hflat : ∀ (xs : List (List Bool)),
          (xs.flatMap (fun ms => (allBitLists k).map (fun zs => stepClause k n i hi ms zs))).length =
            xs.length * 2 ^ k := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_map,
              length_allBitLists, ih, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      rw [hflat, length_allBitLists, show 4 ^ k = 2 ^ k * 2 ^ k by
        rw [show (4 : Nat) = 2 * 2 by rfl, Nat.mul_pow]]
    · simp only [stepClausesAt, List.mem_flatMap, List.mem_map] at hc
      rcases hc with ⟨ms, _, zs, _, rfl⟩; exact Nat.le_of_eq (stepClause_length_le k n i hi ms zs)
  intro m; induction m with
  | zero => intro hm; simpa only [allStepClausesAux, Nat.zero_add, Nat.one_mul] using hStep 0 hm
  | succ m ih =>
      intro hm
      have ⟨ihL, ihC⟩ := ih (Nat.le_of_succ_le hm)
      have ⟨hsL, hsC⟩ := hStep (m + 1) hm
      refine ⟨?_, fun c hc => ?_⟩
      · simp only [allStepClausesAux, List.length_append]
        have := Nat.add_mul (m + 1) 1 (4 ^ k)
        rw [Nat.one_mul] at this; omega
      · rcases List.mem_append.mp hc with h1 | h2
        · exact ihC c h1
        · exact hsC c h2

private theorem giKCNFQ_allSigOrPi (k n : Nat) : allSigOrPi k (giKCNFQ k n) = true := by
  dsimp only [giKCNFQ]; rw [allSigOrPi, List.all_eq_true]
  intro φ hφ; simp only [List.mem_map] at hφ; rcases hφ with ⟨c, _, rfl⟩
  exact isSigOrPi_mono (Nat.zero_le k)
    (by simpa only [isSigOrPi_zero] using isQFree_fregeToQForm_clause c)

private theorem seqSize_giKCNFQ_le (k n : Nat) :
    seqSize (giKCNFQ k n) [] ≤ (n + 2) * (24 * k * 4 ^ k + 52 * 4 ^ k) + 1 := by
  have hpow : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide : 2 ≤ 4) k
  have hStep := allStepClausesAux_len_and_clLen k n n (Nat.le_refl n)
  have hLen : (giKCNF k n).length ≤ (n + 3) * 4 ^ k := by
    simp only [giKCNF, List.length_append, List.length_map, length_allBitLists]
    have h1 := hStep.1; rw [Nat.add_mul, Nat.one_mul] at h1; rw [Nat.add_mul]; omega
  have hLen2 : (giKCNF k n).length ≤ 2 * (n + 2) * 4 ^ k :=
    Nat.le_trans hLen (Nat.mul_le_mul_right _ (by omega))
  have hC : ∀ c ∈ giKCNF k n, c.length ≤ k + 2 := by
    intro c hc; simp only [giKCNF, List.mem_append, List.mem_map] at hc
    rcases hc with (⟨bs, _, rfl⟩ | h2) | ⟨bs, _, rfl⟩
    · exact Nat.le_trans (rootClause_length_le k n bs) (Nat.le_succ _)
    · exact hStep.2 c h2
    · exact Nat.le_trans (termClause_length_le k n bs) (Nat.le_succ _)
  have hq := qListSize_map_cnf_le (giKCNF k n) hC
  have hmul : (giKCNF k n).length * (6 * (k + 2) + 1) ≤ (2 * (n + 2) * 4 ^ k) * (6 * k + 13) := by
    rw [show 6 * (k + 2) + 1 = 6 * k + 13 by omega]
    exact Nat.mul_le_mul_right (6 * k + 13) hLen2
  have hprod : (2 * (n + 2) * 4 ^ k) * (6 * k + 13) =
      (n + 2) * (12 * k * 4 ^ k + 26 * 4 ^ k) := by
    rw [Nat.mul_comm 2 (n + 2), Nat.mul_assoc (n + 2) 2 (4 ^ k), Nat.mul_assoc (n + 2),
      Nat.mul_assoc 2 (4 ^ k) (6 * k + 13), Nat.mul_comm (4 ^ k) (6 * k + 13),
      ← Nat.mul_assoc 2 (6 * k + 13) (4 ^ k),
      show 2 * (6 * k + 13) = 12 * k + 26 by omega, Nat.add_mul (12 * k) 26 (4 ^ k)]
  have hpos : 12 * k * 4 ^ k + 26 * 4 ^ k ≤ 24 * k * 4 ^ k + 52 * 4 ^ k :=
    Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
  have hmul2 := Nat.mul_le_mul_left (n + 2) hpos
  dsimp only [seqSize, giKCNFQ, qListSize]; omega

private def proveLitFalseR {N : Nat} {Γ Δ : List QForm} (l : Lit N)
    (h : varLitQ l.var.val (!l.sign) ∈ Γ) :
    GStarProof 0 Γ (fregeToQForm (litToFrege l).neg :: Δ) :=
  match l with
  | ⟨v, true⟩ =>
      .impR (.fvar v.val) .bot
        (.cut (.neg (.fvar v.val)) rfl
          (.ax (.neg (.fvar v.val)) (List.mem_cons_of_mem _ h) List.mem_cons_self)
          (.negL (.fvar v.val) (.ax (.fvar v.val) List.mem_cons_self List.mem_cons_self)))
  | ⟨v, false⟩ =>
      .impR (.imp (.fvar v.val) .bot) .bot
        (.impL (.fvar v.val) .bot
          (.ax (.fvar v.val) h List.mem_cons_self)
          (.botL List.mem_cons_self))

private theorem proveLitFalseR_steps {N : Nat} {Γ Δ : List QForm} (l : Lit N)
    (h : varLitQ l.var.val (!l.sign) ∈ Γ) :
    gStarStepCount (proveLitFalseR (Δ := Δ) l h) ≤ 5 := by
  rcases l with ⟨v, (_ | _)⟩ <;> simp [proveLitFalseR, gStarStepCount]

private theorem proveLitFalseR_maxSeq {N : Nat} {Γ Δ : List QForm} (l : Lit N)
    (h : varLitQ l.var.val (!l.sign) ∈ Γ) :
    maxNodeSeqSize (proveLitFalseR (Δ := Δ) l h) ≤ seqSize Γ Δ + 7 := by
  rcases l with ⟨v, (_ | _)⟩ <;>
    (simp [proveLitFalseR, litToFrege, FregeFormula.neg, fregeToQForm,
      maxNodeSeqSize, seqSize, qListSize, qSize]; omega)

private def peelClauseLits {N : Nat} {Γ Δ : List QForm} :
    (lits : List (Lit N)) → (tail : Clause N) →
    (∀ l ∈ lits, varLitQ l.var.val (!l.sign) ∈ Γ) →
    GStarProof 0 (fregeToQForm (clauseToFrege tail) :: Γ) Δ →
    GStarProof 0 (fregeToQForm (clauseToFrege (lits ++ tail)) :: Γ) Δ
  | [], _, _, dTail => dTail
  | l :: ls, tail, hF, dTail =>
      let hHead := hF l List.mem_cons_self
      let hRest : ∀ x ∈ ls, varLitQ x.var.val (!x.sign) ∈ Γ :=
        fun x hx => hF x (List.mem_cons_of_mem _ hx)
      .impL (fregeToQForm (litToFrege l).neg) (fregeToQForm (clauseToFrege (ls ++ tail)))
        (proveLitFalseR l hHead)
        (peelClauseLits ls tail hRest dTail)

private theorem peelClauseLits_steps {N : Nat} {Γ Δ : List QForm} :
    ∀ (lits : List (Lit N)) (tail : Clause N)
      (hF : ∀ l ∈ lits, varLitQ l.var.val (!l.sign) ∈ Γ)
      (dTail : GStarProof 0 (fregeToQForm (clauseToFrege tail) :: Γ) Δ),
      gStarStepCount (peelClauseLits lits tail hF dTail) ≤
        gStarStepCount dTail + 6 * lits.length
  | [], _, _, dTail => by simp [peelClauseLits]
  | l :: ls, tail, hF, dTail => by
      have ih := peelClauseLits_steps ls tail (fun x hx => hF x (List.mem_cons_of_mem _ hx)) dTail
      have hp := proveLitFalseR_steps (Δ := Δ) l (hF l List.mem_cons_self)
      dsimp only [peelClauseLits, gStarStepCount, List.length_cons]
      omega

private theorem peelClauseLits_maxSeq {N : Nat} {Γ Δ : List QForm} :
    ∀ (lits : List (Lit N)) (tail : Clause N)
      (hF : ∀ l ∈ lits, varLitQ l.var.val (!l.sign) ∈ Γ)
      (dTail : GStarProof 0 (fregeToQForm (clauseToFrege tail) :: Γ) Δ),
      maxNodeSeqSize (peelClauseLits lits tail hF dTail) ≤
        max (maxNodeSeqSize dTail) (seqSize Γ Δ + 6 * (lits.length + tail.length) + 12)
  | [], _, _, dTail => by dsimp only [peelClauseLits]; exact Nat.le_max_left _ _
  | l :: ls, tail, hF, dTail => by
      have ih := peelClauseLits_maxSeq ls tail (fun x hx => hF x (List.mem_cons_of_mem _ hx)) dTail
      have hp := proveLitFalseR_maxSeq (Δ := Δ) l (hF l List.mem_cons_self)
      have hlen : ((l :: ls) ++ tail).length = (l :: ls).length + tail.length := by
        simp only [List.length_append]
      have hsz : qSize (fregeToQForm (clauseToFrege ((l :: ls) ++ tail))) ≤
          6 * ((l :: ls).length + tail.length) + 1 := by
        rw [← hlen]
        exact qSize_fregeToQForm_clause _
      dsimp only [peelClauseLits, maxNodeSeqSize]
      rw [Nat.max_le, Nat.max_le]
      refine ⟨?_, ?_, ?_⟩
      · refine Nat.le_trans ?_ (Nat.le_max_right _ _)
        simp only [seqSize, qListSize, List.length_cons] at hsz ⊢
        rw [Nat.mul_add] at hsz ⊢
        omega
      · refine Nat.le_trans ?_ (Nat.le_max_right _ _)
        omega
      · refine Nat.le_trans ih (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ?_ (Nat.le_max_right _ _)⟩)
        simp only [List.length_cons]
        omega

private def dischargePosTail {N : Nat} {Γ Δ : List QForm} (v : Fin N) :
    GStarProof 0 (fregeToQForm (clauseToFrege [⟨v, true⟩]) :: Γ) (.fvar v.val :: Δ) :=
  .impL (.imp (.fvar v.val) .bot) .bot
    (.impR (.fvar v.val) .bot
      (.ax (.fvar v.val) List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)))
    (.botL List.mem_cons_self)

private def dischargeNegTail {N : Nat} {Γ Δ : List QForm} (v : Fin N) :
    GStarProof 0 (fregeToQForm (clauseToFrege [⟨v, false⟩]) :: .fvar v.val :: Γ) Δ :=
  .impL (.imp (.imp (.fvar v.val) .bot) .bot) .bot
    (proveLitFalseR ⟨v, false⟩ List.mem_cons_self)
    (.botL List.mem_cons_self)

private def dischargeStepTail {N : Nat} {Γ Δ : List QForm} (vTop vBot : Fin N) :
    GStarProof 0 (fregeToQForm (clauseToFrege [⟨vTop, false⟩, ⟨vBot, true⟩]) :: .fvar vTop.val :: Γ)
      (.fvar vBot.val :: Δ) :=
  .impL (.imp (.imp (.fvar vTop.val) .bot) .bot) (fregeToQForm (clauseToFrege [⟨vBot, true⟩]))
    (proveLitFalseR ⟨vTop, false⟩ List.mem_cons_self)
    (dischargePosTail vBot)

private theorem dischargePosTail_bounds {N : Nat} {Γ Δ : List QForm} (v : Fin N) :
    gStarStepCount (dischargePosTail (Γ := Γ) (Δ := Δ) v) = 4 ∧
    maxNodeSeqSize (dischargePosTail (Γ := Γ) (Δ := Δ) v) ≤ seqSize Γ Δ + 10 := by
  refine ⟨rfl, ?_⟩
  simp [dischargePosTail, maxNodeSeqSize, clauseToFrege, litToFrege, FregeFormula.neg,
    fregeToQForm, seqSize, qListSize, qSize]
  omega

private theorem dischargeNegTail_bounds {N : Nat} {Γ Δ : List QForm} (v : Fin N) :
    gStarStepCount (dischargeNegTail (Γ := Γ) (Δ := Δ) v) ≤ 6 ∧
    maxNodeSeqSize (dischargeNegTail (Γ := Γ) (Δ := Δ) v) ≤ seqSize Γ Δ + 10 := by
  refine ⟨by simp [dischargeNegTail, proveLitFalseR, gStarStepCount], ?_⟩
  simp [dischargeNegTail, proveLitFalseR, maxNodeSeqSize, clauseToFrege, litToFrege,
    FregeFormula.neg, fregeToQForm, seqSize, qListSize, qSize]
  omega

private theorem dischargeStepTail_bounds {N : Nat} {Γ Δ : List QForm} (vTop vBot : Fin N) :
    gStarStepCount (dischargeStepTail (Γ := Γ) (Δ := Δ) vTop vBot) ≤ 10 ∧
    maxNodeSeqSize (dischargeStepTail (Γ := Γ) (Δ := Δ) vTop vBot) ≤ seqSize Γ Δ + 16 := by
  refine ⟨by simp [dischargeStepTail, dischargePosTail, proveLitFalseR, gStarStepCount], ?_⟩
  simp [dischargeStepTail, dischargePosTail, proveLitFalseR, maxNodeSeqSize, clauseToFrege,
    litToFrege, FregeFormula.neg, fregeToQForm, seqSize, qListSize, qSize]
  omega

private def cutClauseR {N : Nat} {Γ Δ : List QForm} (c : Clause N) (hc : fregeToQForm (clauseToFrege c) ∈ Γ)
    (d : GStarProof 0 (fregeToQForm (clauseToFrege c) :: Γ) Δ) : GStarProof 0 Γ Δ :=
  .cut (fregeToQForm (clauseToFrege c)) (isQFree_fregeToQForm_clause c)
    (.ax (fregeToQForm (clauseToFrege c)) hc List.mem_cons_self) d

private theorem cutClauseR_steps {N : Nat} {Γ Δ : List QForm} (c : Clause N) (hc)
    (d : GStarProof 0 (fregeToQForm (clauseToFrege c) :: Γ) Δ) :
    gStarStepCount (cutClauseR c hc d) = gStarStepCount d + 2 := by
  simp only [cutClauseR, gStarStepCount]
  omega

private theorem cutClauseR_maxSeq {N : Nat} {Γ Δ : List QForm} (c : Clause N) (hc)
    (d : GStarProof 0 (fregeToQForm (clauseToFrege c) :: Γ) Δ) :
    maxNodeSeqSize (cutClauseR c hc d) ≤
      max (maxNodeSeqSize d) (seqSize Γ Δ + 6 * c.length + 1) := by
  have hsz := qSize_fregeToQForm_clause c
  dsimp only [cutClauseR, maxNodeSeqSize]
  simp only [seqSize, qListSize] at hsz ⊢
  omega

private def giKCastR {i : Nat} {Γ : List QForm} {A B : QForm} {Δ : List QForm}
    (h : A = B) (d : GStarProof i Γ (A :: Δ)) : GStarProof i Γ (B :: Δ) :=
  h ▸ d

private def giKCastL {i : Nat} {A B : QForm} {Γ Δ : List QForm}
    (h : A = B) (d : GStarProof i (A :: Γ) Δ) : GStarProof i (B :: Γ) Δ :=
  h ▸ d

private theorem giKCastR_bounds {i : Nat} {Γ : List QForm} {A B : QForm} {Δ : List QForm}
    (h : A = B) (d : GStarProof i Γ (A :: Δ)) :
    gStarStepCount (giKCastR h d) = gStarStepCount d ∧
    maxNodeSeqSize (giKCastR h d) = maxNodeSeqSize d := by
  subst h; exact ⟨rfl, rfl⟩

private theorem giKCastL_bounds {i : Nat} {A B : QForm} {Γ Δ : List QForm}
    (h : A = B) (d : GStarProof i (A :: Γ) Δ) :
    gStarStepCount (giKCastL h d) = gStarStepCount d ∧
    maxNodeSeqSize (giKCastL h d) = maxNodeSeqSize d := by
  subst h; exact ⟨rfl, rfl⟩

private theorem decide_succ_mod_two (len : Nat) :
    (!decide (len % 2 = 0)) = decide ((len + 1) % 2 = 0) := by
  rcases Nat.mod_two_eq_zero_or_one len with h | h <;> simp [h, Nat.add_mod]

private theorem maskBits_eq_prefix_of_ge {k : Nat} (bs extra : List Bool) {r : Nat}
    (hr : r ≤ bs.length) : maskBits k r (bs ++ extra) = maskBits k r bs :=
  maskBits_append_of_le bs extra hr

private theorem rootLits_false {k n : Nat} {Γ : List QForm} {bs : List Bool}
    (hRoot : ∀ r : Fin k, r.val % 2 = 0 →
      varLitQ (rootStratVarBits k n r (maskBits k r.val bs)).val (bs.getD r.val false) ∈ Γ) :
    ∀ l ∈ (List.finRange k).filterMap (fun r : Fin k =>
      if r.val % 2 = 0 then
        some (⟨rootStratVarBits k n r (maskBits k r.val bs), !(bs.getD r.val false)⟩ :
          Lit (giKVarCount k n))
      else none),
      varLitQ l.var.val (!l.sign) ∈ Γ := by
  intro l hl
  simp only [List.mem_filterMap, List.mem_finRange, true_and] at hl
  rcases hl with ⟨r, hr⟩
  by_cases he : r.val % 2 = 0
  · rw [st_ite_pos he] at hr
    injection hr with hEq; subst hEq
    simpa only [Bool.not_not] using hRoot r he
  · rw [st_ite_neg he] at hr; cases hr

private theorem termLits_false {k n : Nat} {Γ : List QForm} {bs : List Bool}
    (hTerm : ∀ r : Fin k, r.val % 2 ≠ 0 →
      varLitQ (termStratVarBits k n r (maskBits k r.val bs)).val (bs.getD r.val false) ∈ Γ) :
    ∀ l ∈ (List.finRange k).filterMap (fun r : Fin k =>
      if r.val % 2 = 0 then none
      else some (⟨termStratVarBits k n r (maskBits k r.val bs), !(bs.getD r.val false)⟩ :
        Lit (giKVarCount k n))),
      varLitQ l.var.val (!l.sign) ∈ Γ := by
  intro l hl
  simp only [List.mem_filterMap, List.mem_finRange, true_and] at hl
  rcases hl with ⟨r, hr⟩
  by_cases he : r.val % 2 = 0
  · rw [st_ite_pos he] at hr; cases hr
  · rw [st_ite_neg he] at hr
    injection hr with hEq; subst hEq
    simpa only [Bool.not_not] using hTerm r he

private theorem stepLits_false {k n i : Nat} (hi : i ≤ n) {Γ : List QForm} {ms zs : List Bool}
    (hStep : ∀ r : Fin k,
      varLitQ (stepRedVarBits k n i hi r (maskBits k (r.val + 1) ms)).val (zs.getD r.val false) ∈ Γ) :
    ∀ l ∈ (List.finRange k).map (fun r : Fin k =>
      (⟨stepRedVarBits k n i hi r (maskBits k (r.val + 1) ms), !(zs.getD r.val false)⟩ :
        Lit (giKVarCount k n))),
      varLitQ l.var.val (!l.sign) ∈ Γ := by
  intro l hl
  simp only [List.mem_map, List.mem_finRange, true_and] at hl
  rcases hl with ⟨r, rfl⟩
  simpa only [Bool.not_not] using hStep r

private structure BoundedG0 (Γ Δ : List QForm) (stepCap maxSeqCap : Nat) where
  proof : GStarProof 0 Γ Δ
  steps_le : gStarStepCount proof ≤ stepCap
  maxSeq_le : maxNodeSeqSize proof ≤ maxSeqCap

private def BoundedG0.weaken {Γ Δ : List QForm} {s₁ m₁ s₂ m₂ : Nat}
    (d : BoundedG0 Γ Δ s₁ m₁) (hs : s₁ ≤ s₂) (hm : m₁ ≤ m₂) : BoundedG0 Γ Δ s₂ m₂ where
  proof := d.proof
  steps_le := Nat.le_trans d.steps_le hs
  maxSeq_le := Nat.le_trans d.maxSeq_le hm

private def BoundedG0.castL {A B : QForm} {Γ Δ : List QForm} {s m : Nat}
    (d : BoundedG0 (A :: Γ) Δ s m) (h : A = B) : BoundedG0 (B :: Γ) Δ s m where
  proof := giKCastL h d.proof
  steps_le := by rw [(giKCastL_bounds h d.proof).1]; exact d.steps_le
  maxSeq_le := by rw [(giKCastL_bounds h d.proof).2]; exact d.maxSeq_le

private def BoundedG0.castR {Γ : List QForm} {A B : QForm} {Δ : List QForm} {s m : Nat}
    (d : BoundedG0 Γ (A :: Δ) s m) (h : A = B) : BoundedG0 Γ (B :: Δ) s m where
  proof := giKCastR h d.proof
  steps_le := by rw [(giKCastR_bounds h d.proof).1]; exact d.steps_le
  maxSeq_le := by rw [(giKCastR_bounds h d.proof).2]; exact d.maxSeq_le

private def BoundedG0.exchangeL0 {A B : QForm} {Γ Δ : List QForm} {s m : Nat}
    (d : BoundedG0 (A :: B :: Γ) Δ s m) (hm : seqSize (B :: A :: Γ) Δ ≤ m) :
    BoundedG0 (B :: A :: Γ) Δ (s + 1) m where
  proof := .exchangeL (Γ₁ := []) A B d.proof
  steps_le := by
    have h1 := d.steps_le
    dsimp only [gStarStepCount]
    omega
  maxSeq_le := Nat.max_le.mpr ⟨hm, d.maxSeq_le⟩

private def BoundedG0.exR {Γ Δ : List QForm} {s m : Nat} (A t : QForm) (ht : IsQFree t = true)
    (d : BoundedG0 Γ (openQ 0 t A :: Δ) s m) (hm : seqSize Γ (.ex A :: Δ) ≤ m) :
    BoundedG0 Γ (.ex A :: Δ) (s + 1) m where
  proof := .exR A t ht d.proof
  steps_le := by
    have h1 := d.steps_le
    dsimp only [gStarStepCount]
    omega
  maxSeq_le := Nat.max_le.mpr ⟨hm, d.maxSeq_le⟩

private def BoundedG0.allR {Γ Δ : List QForm} {s m : Nat} (A : QForm) (q : Nat)
    (hFresh : freshForSeq q Γ Δ A = true)
    (d : BoundedG0 Γ (openQ 0 (.fvar q) A :: Δ) s m) (hm : seqSize Γ (.all A :: Δ) ≤ m) :
    BoundedG0 Γ (.all A :: Δ) (s + 1) m where
  proof := .allR A q hFresh d.proof
  steps_le := by
    have h1 := d.steps_le
    dsimp only [gStarStepCount]
    omega
  maxSeq_le := Nat.max_le.mpr ⟨hm, d.maxSeq_le⟩

private def BoundedG0.exL {Γ Δ : List QForm} {s m : Nat} (A : QForm) (q : Nat)
    (hFresh : freshForSeq q Γ Δ A = true)
    (d : BoundedG0 (openQ 0 (.fvar q) A :: Γ) Δ s m) (hm : seqSize (.ex A :: Γ) Δ ≤ m) :
    BoundedG0 (.ex A :: Γ) Δ (s + 1) m where
  proof := .exL A q hFresh d.proof
  steps_le := by
    have h1 := d.steps_le
    dsimp only [gStarStepCount]
    omega
  maxSeq_le := Nat.max_le.mpr ⟨hm, d.maxSeq_le⟩

private def BoundedG0.allL {Γ Δ : List QForm} {s m : Nat} (A t : QForm) (ht : IsQFree t = true)
    (d : BoundedG0 (openQ 0 t A :: Γ) Δ s m) (hm : seqSize (.all A :: Γ) Δ ≤ m) :
    BoundedG0 (.all A :: Γ) Δ (s + 1) m where
  proof := .allL A t ht d.proof
  steps_le := by
    have h1 := d.steps_le
    dsimp only [gStarStepCount]
    omega
  maxSeq_le := Nat.max_le.mpr ⟨hm, d.maxSeq_le⟩

private def BoundedG0.splitVar (v : Nat) {Γ Δ : List QForm} {s₁ s₂ m : Nat}
    (hm : seqSize Γ Δ + 4 ≤ m)
    (dT : BoundedG0 (varLitQ v true :: Γ) Δ s₁ m)
    (dF : BoundedG0 (varLitQ v false :: Γ) Δ s₂ m) :
    BoundedG0 Γ Δ (s₁ + s₂ + 5) m where
  proof := gStarSplitVar v dT.proof dF.proof
  steps_le := by
    rw [gStarSplitVar_steps]
    have h1 := dT.steps_le; have h2 := dF.steps_le
    omega
  maxSeq_le := Nat.le_trans (gStarSplitVar_maxSeq v dT.proof dF.proof)
    (Nat.max_le.mpr ⟨hm, Nat.max_le.mpr ⟨dT.maxSeq_le, dF.maxSeq_le⟩⟩)

private def baseStepCap (k m : Nat) : Nat := 2 ^ m * (18 * k + 32) - 12
private def termStepCap (k m : Nat) : Nat := 2 ^ m * (20 * k + 34) - 12
private def stepStepCap (k m : Nat) : Nat := 4 ^ m * (26 * k + 100) - 10

private theorem baseStepCap_succ (k m : Nat) :
    2 * baseStepCap k m + 7 ≤ baseStepCap k (m + 1) := by
  dsimp only [baseStepCap]
  have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hlo : 12 ≤ 2 ^ m * (18 * k + 32) := by
    calc
      12 ≤ 1 * (18 * k + 32) := by omega
      _ ≤ 2 ^ m * (18 * k + 32) := Nat.mul_le_mul_right _ hp
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
  omega

private theorem termStepCap_succ (k m : Nat) :
    2 * termStepCap k m + 9 ≤ termStepCap k (m + 1) := by
  dsimp only [termStepCap]
  have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hlo : 12 ≤ 2 ^ m * (20 * k + 34) := by
    calc
      12 ≤ 1 * (20 * k + 34) := by omega
      _ ≤ 2 ^ m * (20 * k + 34) := Nat.mul_le_mul_right _ hp
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
  omega

private theorem stepStepCap_succ (k m : Nat) :
    4 * stepStepCap k m + 26 ≤ stepStepCap k (m + 1) := by
  dsimp only [stepStepCap]
  have hp : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
  have hlo : 10 ≤ 4 ^ m * (26 * k + 100) := by
    calc
      10 ≤ 1 * (26 * k + 100) := by omega
      _ ≤ 4 ^ m * (26 * k + 100) := Nat.mul_le_mul_right _ hp
  rw [Nat.pow_succ, Nat.mul_comm (4 ^ m) 4, Nat.mul_assoc]
  omega

private theorem qSize_varLitQ_seq_add {v : Nat} (b : Bool) (Γ Δ : List QForm) :
    seqSize (varLitQ v b :: Γ) Δ ≤ seqSize Γ Δ + 2 := by
  have hv := qSize_varLitQ_le v b
  simp only [seqSize, qListSize]
  omega

private def giKBaseLeaf (k n : Nat) (len : Nat) (hlen : len + 0 = k) (Γ : List QForm)
    (ts : List QForm) (bs : List Bool) (cl : CertList Γ ts bs) (hbsLen : bs.length = len)
    (hCNF : ∀ c ∈ giKCNF k n, fregeToQForm (clauseToFrege c) ∈ Γ)
    (hRoot : ∀ r : Fin k, r.val < len → r.val % 2 = 0 →
      varLitQ (rootStratVarBits k n r (maskBits k r.val bs)).val (bs.getD r.val false) ∈ Γ) :
    BoundedG0 Γ [muxPartial (payLeaf k n 0) 0 ts 0]
      (baseStepCap k 0) (seqSize Γ [] + 2 * (k - len) + 14 * 2 ^ k + 12 * k + 32) :=
  have hk : bs.length = k := by omega
  have hbsMem : bs ∈ allBitLists k := mem_allBitLists_of_length bs hk
  let vPay := payVarBits k n 0 (Nat.zero_le _) bs
  let prefixLits := (List.finRange k).filterMap (fun r : Fin k =>
    if r.val % 2 = 0 then
      some (⟨rootStratVarBits k n r (maskBits k r.val bs), !(bs.getD r.val false)⟩ :
        Lit (giKVarCount k n))
    else none)
  have hPre : ∀ l ∈ prefixLits, varLitQ l.var.val (!l.sign) ∈ Γ :=
    rootLits_false (fun r he => hRoot r (by omega) he)
  let dTail := dischargePosTail (Γ := Γ) (Δ := ([] : List QForm)) vPay
  let dPeel := peelClauseLits prefixLits [⟨vPay, true⟩] hPre dTail
  have hClEq : fregeToQForm (clauseToFrege (prefixLits ++ [⟨vPay, true⟩])) =
      fregeToQForm (clauseToFrege (rootClause k n bs)) := rfl
  let dPeelC := giKCastL hClEq dPeel
  let dLeafRoot : GStarProof 0 Γ [.fvar vPay.val] :=
    cutClauseR (rootClause k n bs) (hCNF _ (rootClause_mem_giKCNF hbsMem)) dPeelC
  have hLeafEq : .fvar vPay.val = payLeaf k n 0 (accBits 0 bs) :=
    (payLeaf_eq_payVarBits (Nat.zero_le (n + 1)) hk).symm
  let dCast := giKCastR hLeafEq dLeafRoot
  let dFinal := evalMuxR (payLeaf k n 0) cl 0 dCast
  { proof := dFinal
    steps_le := by
      have hdt := (dischargePosTail_bounds (Γ := Γ) (Δ := ([] : List QForm)) vPay).1
      have hpl := peelClauseLits_steps prefixLits [⟨vPay, true⟩] hPre dTail
      have hflen : prefixLits.length ≤ k := by
        simpa only [prefixLits, List.length_finRange] using length_filterMap_le _ (List.finRange k)
      have hcc := (giKCastL_bounds hClEq dPeel).1
      have hcutS := cutClauseR_steps (rootClause k n bs) (hCNF _ (rootClause_mem_giKCNF hbsMem)) dPeelC
      have hcast := (giKCastR_bounds hLeafEq dLeafRoot).1
      have hevS := evalMuxR_steps (payLeaf k n 0) cl 0 dCast
      dsimp only [dFinal, dCast, dLeafRoot, dPeelC, dPeel, dTail] at hdt hpl hcc hcutS hcast hevS ⊢
      dsimp only [baseStepCap]
      rw [Nat.pow_zero, Nat.one_mul]
      omega
    maxSeq_le := by
      have hclLen := rootClause_length_le k n bs
      have hdt := (dischargePosTail_bounds (Γ := Γ) (Δ := ([] : List QForm)) vPay).2
      have hpl := peelClauseLits_maxSeq prefixLits [⟨vPay, true⟩] hPre dTail
      dsimp only [List.length_singleton] at hpl
      have hflen : prefixLits.length ≤ k := by
        simpa only [prefixLits, List.length_finRange] using length_filterMap_le _ (List.finRange k)
      have hcc := (giKCastL_bounds hClEq dPeel).2
      have hcutM := cutClauseR_maxSeq (rootClause k n bs) (hCNF _ (rootClause_mem_giKCNF hbsMem)) dPeelC
      have hcast := (giKCastR_bounds hLeafEq dLeafRoot).2
      have hevM := evalMuxR_maxSeq (payLeaf k n 0) (qSize_payLeaf k n 0) cl 0 dCast
      have hSeqF : seqSize Γ [.fvar vPay.val] = seqSize Γ [] + 1 := by
        simp only [seqSize, qListSize, qSize]
      have hpow : 2 ^ bs.length ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp only [dFinal, dCast, dLeafRoot, dPeelC, dPeel, dTail] at hdt hpl hcc hcutM hcast hevM ⊢
      omega }

private def giKBaseAux (k n : Nat) :
    ∀ (rem len : Nat) (hlen : len + rem = k) (Γ : List QForm)
      (ts : List QForm) (bs : List Bool) (cl : CertList Γ ts bs)
      (hbsLen : bs.length = len)
      (hVars : ∀ γ ∈ Γ, qVarsLt (giKVarCount k n + len) γ = true)
      (hTsVars : ∀ t ∈ ts, qVarsLt (giKVarCount k n + len) t = true)
      (hTsLc : ∀ t ∈ ts, lcQ 0 t = true)
      (hCNF : ∀ c ∈ giKCNF k n, fregeToQForm (clauseToFrege c) ∈ Γ)
      (hRoot : ∀ r : Fin k, r.val < len → r.val % 2 = 0 →
        varLitQ (rootStratVarBits k n r (maskBits k r.val bs)).val (bs.getD r.val false) ∈ Γ),
      BoundedG0 Γ [wrapQuant rem (decide (len % 2 = 0)) (muxPartial (payLeaf k n 0) rem ts 0)]
        (baseStepCap k rem) (seqSize Γ [] + 2 * (k - len) + 14 * 2 ^ k + 12 * k + 32)
  | 0, len, hlen, Γ, ts, bs, cl, hbsLen, _, _, _, hCNF, hRoot =>
      giKBaseLeaf k n len hlen Γ ts bs cl hbsLen hCNF hRoot
  | m + 1, len, hlen, Γ, ts, bs, cl, hbsLen, hVars, hTsVars, hTsLc, hCNF, hRoot =>
      let r : Fin k := ⟨len, by omega⟩
      let M := muxPartial (payLeaf k n 0) (m + 1) ts 0
      let MMax := seqSize Γ [] + 2 * (k - len) + 14 * 2 ^ k + 12 * k + 32
      have hTopQ : qSize (wrapQuant (m + 1) (decide (len % 2 = 0)) M) ≤ 7 * 2 ^ k + k := by
        dsimp only [M]; rw [qSize_wrapQuant]
        have h1 := qSize_muxPartial (qSize_payLeaf k n 0) (m + 1) ts 0 cl.all_qSize_one
        have hl : ts.length + (m + 1) = k := by rw [cl.lengths_eq, hbsLen]; exact hlen
        rw [hl] at h1; omega
      if heven : len % 2 = 0 then
        let wtEq : decide (len % 2 = 0) = true := decide_eq_true heven
        let wtNext : (!true) = decide ((len + 1) % 2 = 0) := by rw [← wtEq, decide_succ_mod_two]
        let vS := (rootStratVarBits k n r (maskBits k r.val bs)).val
        have hExQ : qSize (.ex (wrapQuant m false M)) ≤ 7 * 2 ^ k + k := by
          have heq : wrapQuant (m + 1) (decide (len % 2 = 0)) M = .ex (wrapQuant m false M) := by
            rw [wtEq]; rfl
          rw [← heq]; exact hTopQ
        let branchFn (b : Bool) : BoundedG0 (varLitQ vS b :: Γ) [.ex (wrapQuant m false M)]
            (baseStepCap k m + 1) MMax :=
          let Γ' := varLitQ vS b :: Γ
          let cl' := (cl.weakenL (varLitQ vS b)).snoc (.isConst b)
          have hVars' : ∀ γ ∈ Γ', qVarsLt (giKVarCount k n + (len + 1)) γ = true := by
            intro γ hγ; rcases List.mem_cons.mp hγ with rfl | hrest
            · exact qVarsLt_varLitQ (Nat.lt_of_lt_of_le (rootStratVarBits k n r _).isLt (by omega)) b
            · exact qVarsLt_mono (by omega) γ (hVars γ hrest)
          have hTsVars' : ∀ t ∈ ts ++ [constQ b], qVarsLt (giKVarCount k n + (len + 1)) t = true := by
            intro t ht; rcases List.mem_append.mp ht with h1 | h2
            · exact qVarsLt_mono (by omega) t (hTsVars t h1)
            · simp only [List.mem_singleton] at h2; subst h2; exact qVarsLt_constQ _ b
          have hTsLc' : ∀ t ∈ ts ++ [constQ b], lcQ 0 t = true := by
            intro t ht; rcases List.mem_append.mp ht with h1 | h2
            · exact hTsLc t h1
            · simp only [List.mem_singleton] at h2; subst h2
              exact ((Bool.and_eq_true _ _).mp (isQFree_constQ b)).2
          have hCNF' : ∀ c ∈ giKCNF k n, fregeToQForm (clauseToFrege c) ∈ Γ' :=
            fun c hc => List.mem_cons_of_mem _ (hCNF c hc)
          have hRoot' : ∀ r' : Fin k, r'.val < len + 1 → r'.val % 2 = 0 →
              varLitQ (rootStratVarBits k n r' (maskBits k r'.val (bs ++ [b]))).val
                ((bs ++ [b]).getD r'.val false) ∈ Γ' := by
            intro r' hr' he'
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr') with hEq | hLt
            · have hrEq : r' = r := Fin.ext hEq
              subst hrEq
              have hmb := maskBits_eq_prefix_of_ge (k := k) bs [b] (r := r.val) (by omega)
              have hgb : (bs ++ [b]).getD r.val false = b := by
                change (bs ++ [b]).getD len false = b
                rw [← hbsLen]; exact getD_snoc_self bs b
              rw [hmb, hgb]; exact List.mem_cons_self
            · have hmb := maskBits_eq_prefix_of_ge (k := k) bs [b] (r := r'.val) (by omega)
              have hgb := getD_append_of_lt (j := r'.val) bs [b] (by omega)
              rw [hmb, hgb]; exact List.mem_cons_of_mem _ (hRoot r' hLt he')
          let dSub := giKBaseAux k n m (len + 1) (by omega) Γ' (ts ++ [constQ b]) (bs ++ [b]) cl'
            (by simp [hbsLen]) hVars' hTsVars' hTsLc' hCNF' hRoot'
          have hOpen : wrapQuant m (decide ((len + 1) % 2 = 0))
              (muxPartial (payLeaf k n 0) m (ts ++ [constQ b]) 0) =
              openQ 0 (constQ b) (wrapQuant m false M) := by
            rw [← wtNext]
            exact (openQ_zero_wrapQuant_muxPartial
              (fun a => ((Bool.and_eq_true _ _).mp (isQFree_payLeaf k n 0 a)).2)
              m false ts hTsLc 0 (constQ b)).symm
          have hG' : seqSize Γ' [] ≤ seqSize Γ [] + 2 := qSize_varLitQ_seq_add (v := vS) b Γ []
          have hSubM : seqSize Γ' [] + 2 * (k - (len + 1)) + 14 * 2 ^ k + 12 * k + 32 ≤ MMax := by
            dsimp only [MMax]; omega
          have hExRM : seqSize Γ' [.ex (wrapQuant m false M)] ≤ MMax := by
            dsimp only [MMax]; simp only [seqSize, qListSize] at hG' hExQ ⊢; omega
          ((dSub.castR hOpen).weaken (Nat.le_refl _) hSubM).exR
            (wrapQuant m false M) (constQ b) (isQFree_constQ b) hExRM
        have hNode : seqSize Γ [.ex (wrapQuant m false M)] + 4 ≤ MMax := by
          dsimp only [MMax]; simp only [seqSize, qListSize] at hExQ ⊢; omega
        have hWrap : wrapQuant (m + 1) (decide (len % 2 = 0)) M = .ex (wrapQuant m false M) := by
          rw [wtEq]; rfl
        ((BoundedG0.splitVar vS hNode (branchFn true) (branchFn false)).weaken
          (by have := baseStepCap_succ k m; omega) (Nat.le_refl _)).castR hWrap.symm
      else
        let wtEq : decide (len % 2 = 0) = false := decide_eq_false heven
        let wtNext : (!false) = decide ((len + 1) % 2 = 0) := by rw [← wtEq, decide_succ_mod_two]
        let q := giKVarCount k n + len
        have hFresh : freshForSeq q Γ [] (wrapQuant m true M) = true := by
          apply freshForSeq_of_qVarsLt (fun γ hγ => hVars γ hγ)
            (fun _ h => False.elim (List.not_mem_nil h))
          apply qVarsLt_wrapQuant m true
          apply qVarsLt_muxPartial (fun a => qVarsLt_mono (by omega) _ (qVarsLt_payLeaf k n 0 a))
            (m + 1) ts 0 hTsVars
        have hAllQ : qSize (.all (wrapQuant m true M)) ≤ 7 * 2 ^ k + k := by
          have heq : wrapQuant (m + 1) (decide (len % 2 = 0)) M = .all (wrapQuant m true M) := by
            rw [wtEq]; rfl
          rw [← heq]; exact hTopQ
        have hOpenQ : qSize (openQ 0 (QForm.fvar q) (wrapQuant m true M)) ≤ 7 * 2 ^ k + k := by
          have hOpen0 : wrapQuant m (decide ((len + 1) % 2 = 0))
              (muxPartial (payLeaf k n 0) m (ts ++ [QForm.fvar q]) 0) =
              openQ 0 (QForm.fvar q) (wrapQuant m true M) := by
            rw [← wtNext]
            exact (openQ_zero_wrapQuant_muxPartial
              (fun a => ((Bool.and_eq_true _ _).mp (isQFree_payLeaf k n 0 a)).2)
              m true ts hTsLc 0 (QForm.fvar q)).symm
          rw [← hOpen0, qSize_wrapQuant]
          have h1 := qSize_muxPartial (qSize_payLeaf k n 0) m (ts ++ [QForm.fvar q]) 0 (fun t ht => by
            rcases List.mem_append.mp ht with h1 | h2
            · exact cl.all_qSize_one t h1
            · simp only [List.mem_singleton] at h2; subst h2; rfl)
          have hl : (ts ++ [QForm.fvar q]).length + m = k := by
            rw [List.length_append, List.length_singleton, cl.lengths_eq, hbsLen]; omega
          rw [hl] at h1; omega
        let branchFn (b : Bool) : BoundedG0 (varLitQ q b :: Γ) [openQ 0 (QForm.fvar q) (wrapQuant m true M)]
            (baseStepCap k m) MMax :=
          let Γ' := varLitQ q b :: Γ
          let cl' := (cl.weakenL (varLitQ q b)).snoc (.inCtx q b List.mem_cons_self)
          have hVars' : ∀ γ ∈ Γ', qVarsLt (giKVarCount k n + (len + 1)) γ = true := by
            intro γ hγ; rcases List.mem_cons.mp hγ with rfl | hrest
            · exact qVarsLt_varLitQ (by omega) b
            · exact qVarsLt_mono (by omega) γ (hVars γ hrest)
          have hTsVars' : ∀ t ∈ ts ++ [QForm.fvar q], qVarsLt (giKVarCount k n + (len + 1)) t = true := by
            intro t ht; rcases List.mem_append.mp ht with h1 | h2
            · exact qVarsLt_mono (by omega) t (hTsVars t h1)
            · simp only [List.mem_singleton] at h2; subst h2; exact decide_eq_true (by omega)
          have hTsLc' : ∀ t ∈ ts ++ [QForm.fvar q], lcQ 0 t = true := by
            intro t ht; rcases List.mem_append.mp ht with h1 | h2
            · exact hTsLc t h1
            · simp only [List.mem_singleton] at h2; subst h2; rfl
          have hCNF' : ∀ c ∈ giKCNF k n, fregeToQForm (clauseToFrege c) ∈ Γ' :=
            fun c hc => List.mem_cons_of_mem _ (hCNF c hc)
          have hRoot' : ∀ r' : Fin k, r'.val < len + 1 → r'.val % 2 = 0 →
              varLitQ (rootStratVarBits k n r' (maskBits k r'.val (bs ++ [b]))).val
                ((bs ++ [b]).getD r'.val false) ∈ Γ' := by
            intro r' hr' he'
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr') with hEq | hLt
            · rw [hEq] at he'; exact absurd he' heven
            · have hmb := maskBits_eq_prefix_of_ge (k := k) bs [b] (r := r'.val) (by omega)
              have hgb := getD_append_of_lt (j := r'.val) bs [b] (by omega)
              rw [hmb, hgb]; exact List.mem_cons_of_mem _ (hRoot r' hLt he')
          let dSub := giKBaseAux k n m (len + 1) (by omega) Γ' (ts ++ [QForm.fvar q]) (bs ++ [b]) cl'
            (by simp [hbsLen]) hVars' hTsVars' hTsLc' hCNF' hRoot'
          have hOpen : wrapQuant m (decide ((len + 1) % 2 = 0))
              (muxPartial (payLeaf k n 0) m (ts ++ [QForm.fvar q]) 0) =
              openQ 0 (QForm.fvar q) (wrapQuant m true M) := by
            rw [← wtNext]
            exact (openQ_zero_wrapQuant_muxPartial
              (fun a => ((Bool.and_eq_true _ _).mp (isQFree_payLeaf k n 0 a)).2)
              m true ts hTsLc 0 (QForm.fvar q)).symm
          have hG' : seqSize Γ' [] ≤ seqSize Γ [] + 2 := qSize_varLitQ_seq_add (v := q) b Γ []
          have hSubM : seqSize Γ' [] + 2 * (k - (len + 1)) + 14 * 2 ^ k + 12 * k + 32 ≤ MMax := by
            dsimp only [MMax]; omega
          (dSub.castR hOpen).weaken (Nat.le_refl _) hSubM
        have hNode : seqSize Γ [openQ 0 (QForm.fvar q) (wrapQuant m true M)] + 4 ≤ MMax := by
          dsimp only [MMax]; simp only [seqSize, qListSize] at hOpenQ ⊢; omega
        have hAllM : seqSize Γ [.all (wrapQuant m true M)] ≤ MMax := by
          dsimp only [MMax]; simp only [seqSize, qListSize] at hAllQ ⊢; omega
        have hWrap : wrapQuant (m + 1) (decide (len % 2 = 0)) M = .all (wrapQuant m true M) := by
          rw [wtEq]; rfl
        (((BoundedG0.splitVar q hNode (branchFn true) (branchFn false)).allR
          (wrapQuant m true M) q hFresh hAllM).weaken
          (by have := baseStepCap_succ k m; omega) (Nat.le_refl _)).castR hWrap.symm

private def giKTermLeaf (k n : Nat) (len : Nat) (hlen : len + 0 = k) (Γ : List QForm)
    (ts : List QForm) (bs : List Bool) (cl : CertList Γ ts bs) (hbsLen : bs.length = len)
    (hCNF : ∀ c ∈ giKCNF k n, fregeToQForm (clauseToFrege c) ∈ Γ)
    (hTerm : ∀ r : Fin k, r.val < len → r.val % 2 ≠ 0 →
      varLitQ (termStratVarBits k n r (maskBits k r.val bs)).val (bs.getD r.val false) ∈ Γ) :
    BoundedG0 (muxPartial (payLeaf k n (n + 1)) 0 ts 0 :: Γ) []
      (termStepCap k 0) (seqSize Γ [] + 2 * (k - len) + 14 * 2 ^ k + 12 * k + 40) :=
  have hk : bs.length = k := by omega
  have hbsMem : bs ∈ allBitLists k := mem_allBitLists_of_length bs hk
  let vPay := payVarBits k n (n + 1) (Nat.le_refl _) bs
  let prefixLits := (List.finRange k).filterMap (fun r : Fin k =>
    if r.val % 2 = 0 then none
    else some (⟨termStratVarBits k n r (maskBits k r.val bs), !(bs.getD r.val false)⟩ :
      Lit (giKVarCount k n)))
  have hPre : ∀ l ∈ prefixLits, varLitQ l.var.val (!l.sign) ∈ .fvar vPay.val :: Γ :=
    fun l hl => List.mem_cons_of_mem _ (termLits_false (fun r ho => hTerm r (by omega) ho) l hl)
  let dTail := dischargeNegTail (Γ := Γ) (Δ := ([] : List QForm)) vPay
  let dPeel := peelClauseLits prefixLits [⟨vPay, false⟩] hPre dTail
  have hClEq : fregeToQForm (clauseToFrege (prefixLits ++ [⟨vPay, false⟩])) =
      fregeToQForm (clauseToFrege (termClause k n bs)) := rfl
  let dPeelC := giKCastL hClEq dPeel
  let dLeafTerm : GStarProof 0 (.fvar vPay.val :: Γ) [] :=
    cutClauseR (termClause k n bs) (List.mem_cons_of_mem _ (hCNF _ (termClause_mem_giKCNF hbsMem))) dPeelC
  have hLeafEq : .fvar vPay.val = payLeaf k n (n + 1) (accBits 0 bs) :=
    (payLeaf_eq_payVarBits (Nat.le_refl (n + 1)) hk).symm
  let dCast := giKCastL hLeafEq dLeafTerm
  let dFinal := evalMuxL (payLeaf k n (n + 1)) cl 0 dCast
  { proof := dFinal
    steps_le := by
      have hdt := (dischargeNegTail_bounds (Γ := Γ) (Δ := ([] : List QForm)) vPay).1
      have hpl := peelClauseLits_steps prefixLits [⟨vPay, false⟩] hPre dTail
      have hflen : prefixLits.length ≤ k := by
        simpa only [prefixLits, List.length_finRange] using length_filterMap_le _ (List.finRange k)
      have hcc := (giKCastL_bounds hClEq dPeel).1
      have hcutS := cutClauseR_steps (termClause k n bs)
        (List.mem_cons_of_mem _ (hCNF _ (termClause_mem_giKCNF hbsMem))) dPeelC
      have hcast := (giKCastL_bounds hLeafEq dLeafTerm).1
      have hevS := evalMuxL_steps (payLeaf k n (n + 1)) cl 0 dCast
      dsimp only [dFinal, dCast, dLeafTerm, dPeelC, dPeel, dTail] at hdt hpl hcc hcutS hcast hevS ⊢
      dsimp only [termStepCap]
      rw [Nat.pow_zero, Nat.one_mul]
      omega
    maxSeq_le := by
      have hclLen := termClause_length_le k n bs
      have hdt := (dischargeNegTail_bounds (Γ := Γ) (Δ := ([] : List QForm)) vPay).2
      have hpl := peelClauseLits_maxSeq prefixLits [⟨vPay, false⟩] hPre dTail
      dsimp only [List.length_singleton] at hpl
      have hflen : prefixLits.length ≤ k := by
        simpa only [prefixLits, List.length_finRange] using length_filterMap_le _ (List.finRange k)
      have hcc := (giKCastL_bounds hClEq dPeel).2
      have hcutM := cutClauseR_maxSeq (termClause k n bs)
        (List.mem_cons_of_mem _ (hCNF _ (termClause_mem_giKCNF hbsMem))) dPeelC
      have hcast := (giKCastL_bounds hLeafEq dLeafTerm).2
      have hevM := evalMuxL_maxSeq (payLeaf k n (n + 1)) (qSize_payLeaf k n (n + 1)) cl 0 dCast
      have hSeqF : seqSize (.fvar vPay.val :: Γ) [] = seqSize Γ [] + 1 := by
        simp only [seqSize, qListSize, qSize]; try omega
      have hpow : 2 ^ bs.length ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp only [dFinal, dCast, dLeafTerm, dPeelC, dPeel, dTail] at hdt hpl hcc hcutM hcast hevM ⊢
      omega }

private def giKTermAux (k n : Nat) :
    ∀ (rem len : Nat) (hlen : len + rem = k) (Γ : List QForm)
      (ts : List QForm) (bs : List Bool) (cl : CertList Γ ts bs)
      (hbsLen : bs.length = len)
      (hVars : ∀ γ ∈ Γ, qVarsLt (giKVarCount k n + len) γ = true)
      (hTsVars : ∀ t ∈ ts, qVarsLt (giKVarCount k n + len) t = true)
      (hTsLc : ∀ t ∈ ts, lcQ 0 t = true)
      (hCNF : ∀ c ∈ giKCNF k n, fregeToQForm (clauseToFrege c) ∈ Γ)
      (hTerm : ∀ r : Fin k, r.val < len → r.val % 2 ≠ 0 →
        varLitQ (termStratVarBits k n r (maskBits k r.val bs)).val (bs.getD r.val false) ∈ Γ),
      BoundedG0 (wrapQuant rem (decide (len % 2 = 0)) (muxPartial (payLeaf k n (n + 1)) rem ts 0) :: Γ) []
        (termStepCap k rem) (seqSize Γ [] + 2 * (k - len) + 14 * 2 ^ k + 12 * k + 40)
  | 0, len, hlen, Γ, ts, bs, cl, hbsLen, _, _, _, hCNF, hTerm =>
      giKTermLeaf k n len hlen Γ ts bs cl hbsLen hCNF hTerm
  | m + 1, len, hlen, Γ, ts, bs, cl, hbsLen, hVars, hTsVars, hTsLc, hCNF, hTerm =>
      let r : Fin k := ⟨len, by omega⟩
      let M := muxPartial (payLeaf k n (n + 1)) (m + 1) ts 0
      let MMax := seqSize Γ [] + 2 * (k - len) + 14 * 2 ^ k + 12 * k + 40
      have hTopQ : qSize (wrapQuant (m + 1) (decide (len % 2 = 0)) M) ≤ 7 * 2 ^ k + k := by
        dsimp only [M]; rw [qSize_wrapQuant]
        have h1 := qSize_muxPartial (qSize_payLeaf k n (n + 1)) (m + 1) ts 0 cl.all_qSize_one
        have hl : ts.length + (m + 1) = k := by rw [cl.lengths_eq, hbsLen]; exact hlen
        rw [hl] at h1; omega
      if heven : len % 2 = 0 then
        let wtEq : decide (len % 2 = 0) = true := decide_eq_true heven
        let wtNext : (!true) = decide ((len + 1) % 2 = 0) := by rw [← wtEq, decide_succ_mod_two]
        let q := giKVarCount k n + len
        let B := openQ 0 (.fvar q) (wrapQuant m false M)
        have hBSize : qSize B ≤ 7 * 2 ^ k + k := by
          dsimp only [B, M]
          have ho := openQ_zero_wrapQuant_muxPartial
            (fun a => ((Bool.and_eq_true _ _).mp (isQFree_payLeaf k n (n + 1) a)).2)
            m false ts hTsLc 0 (.fvar q)
          rw [ho, qSize_wrapQuant]
          have h1 := qSize_muxPartial (leaf := payLeaf k n (n + 1)) (qSize_payLeaf k n (n + 1))
            m (ts ++ [QForm.fvar q]) 0 (fun t ht => by
            rcases List.mem_append.mp ht with h1 | h2
            · exact cl.all_qSize_one t h1
            · simp only [List.mem_singleton] at h2; subst h2; rfl)
          have hl : (ts ++ [QForm.fvar q]).length + m = k := by
            rw [List.length_append, List.length_singleton, cl.lengths_eq, hbsLen]; omega
          have hleaf : (fun a => payLeaf k n (n + 1) a) = payLeaf k n (n + 1) := rfl
          rw [hl] at h1
          rw [hleaf]
          omega
        have hFresh : freshForSeq q Γ [] (wrapQuant m false M) = true := by
          apply freshForSeq_of_qVarsLt (fun γ hγ => hVars γ hγ) (fun _ h => False.elim (List.not_mem_nil h))
          apply qVarsLt_wrapQuant m false
          apply qVarsLt_muxPartial (fun a => qVarsLt_mono (by omega) _ (qVarsLt_payLeaf k n (n + 1) a))
            (m + 1) ts 0 hTsVars
        have hExQ : qSize (.ex (wrapQuant m false M)) ≤ 7 * 2 ^ k + k := by
          have heq : wrapQuant (m + 1) (decide (len % 2 = 0)) M = .ex (wrapQuant m false M) := by
            rw [wtEq]; rfl
          rw [← heq]; exact hTopQ
        let branchFn (b : Bool) : BoundedG0 (varLitQ q b :: B :: Γ) []
            (termStepCap k m + 1) MMax :=
          let Γ' := varLitQ q b :: Γ
          let cl' := (cl.weakenL (varLitQ q b)).snoc (.inCtx q b List.mem_cons_self)
          have hVars' : ∀ γ ∈ Γ', qVarsLt (giKVarCount k n + (len + 1)) γ = true := by
            intro γ hγ; rcases List.mem_cons.mp hγ with rfl | hrest
            · exact qVarsLt_varLitQ (by omega) b
            · exact qVarsLt_mono (by omega) γ (hVars γ hrest)
          have hTsVars' : ∀ t ∈ ts ++ [QForm.fvar q], qVarsLt (giKVarCount k n + (len + 1)) t = true := by
            intro t ht; rcases List.mem_append.mp ht with h1 | h2
            · exact qVarsLt_mono (by omega) t (hTsVars t h1)
            · simp only [List.mem_singleton] at h2; subst h2; exact decide_eq_true (by omega)
          have hTsLc' : ∀ t ∈ ts ++ [QForm.fvar q], lcQ 0 t = true := by
            intro t ht; rcases List.mem_append.mp ht with h1 | h2
            · exact hTsLc t h1
            · simp only [List.mem_singleton] at h2; subst h2; rfl
          have hCNF' : ∀ c ∈ giKCNF k n, fregeToQForm (clauseToFrege c) ∈ Γ' :=
            fun c hc => List.mem_cons_of_mem _ (hCNF c hc)
          have hTerm' : ∀ r' : Fin k, r'.val < len + 1 → r'.val % 2 ≠ 0 →
              varLitQ (termStratVarBits k n r' (maskBits k r'.val (bs ++ [b]))).val
                ((bs ++ [b]).getD r'.val false) ∈ Γ' := by
            intro r' hr' ho'
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr') with hEq | hLt
            · rw [hEq] at ho'; exact absurd heven ho'
            · have hmb := maskBits_eq_prefix_of_ge (k := k) bs [b] (r := r'.val) (by omega)
              have hgb := getD_append_of_lt (j := r'.val) bs [b] (by omega)
              rw [hmb, hgb]; exact List.mem_cons_of_mem _ (hTerm r' hLt ho')
          let dSub := giKTermAux k n m (len + 1) (by omega) Γ' (ts ++ [QForm.fvar q]) (bs ++ [b]) cl'
            (by simp [hbsLen]) hVars' hTsVars' hTsLc' hCNF' hTerm'
          have hOpen : wrapQuant m (decide ((len + 1) % 2 = 0))
              (muxPartial (payLeaf k n (n + 1)) m (ts ++ [QForm.fvar q]) 0) = B := by
            rw [← wtNext]
            exact (openQ_zero_wrapQuant_muxPartial
              (fun a => ((Bool.and_eq_true _ _).mp (isQFree_payLeaf k n (n + 1) a)).2)
              m false ts hTsLc 0 (.fvar q)).symm
          have hG' : seqSize Γ' [] ≤ seqSize Γ [] + 2 := qSize_varLitQ_seq_add (v := q) b Γ []
          have hSubM : seqSize Γ' [] + 2 * (k - (len + 1)) + 14 * 2 ^ k + 12 * k + 40 ≤ MMax := by
            dsimp only [MMax]; omega
          have hExchM : seqSize (varLitQ q b :: B :: Γ) [] ≤ MMax := by
            have hvq := qSize_varLitQ_le q b
            dsimp only [MMax]; simp only [seqSize, qListSize] at hBSize ⊢; omega
          ((dSub.castL hOpen).weaken (Nat.le_refl _) hSubM).exchangeL0 hExchM
        have hNode : seqSize (B :: Γ) [] + 4 ≤ MMax := by
          dsimp only [MMax]; simp only [seqSize, qListSize] at hBSize ⊢; omega
        have hExM : seqSize (.ex (wrapQuant m false M) :: Γ) [] ≤ MMax := by
          dsimp only [MMax]; simp only [seqSize, qListSize] at hExQ ⊢; omega
        have hWrap : wrapQuant (m + 1) (decide (len % 2 = 0)) M = .ex (wrapQuant m false M) := by
          rw [wtEq]; rfl
        (((BoundedG0.splitVar q hNode (branchFn true) (branchFn false)).exL
          (wrapQuant m false M) q hFresh hExM).weaken
          (by have := termStepCap_succ k m; omega) (Nat.le_refl _)).castL hWrap.symm
      else
        let wtEq : decide (len % 2 = 0) = false := decide_eq_false heven
        let wtNext : (!false) = decide ((len + 1) % 2 = 0) := by rw [← wtEq, decide_succ_mod_two]
        let vT := (termStratVarBits k n r (maskBits k r.val bs)).val
        have hAllQ : qSize (.all (wrapQuant m true M)) ≤ 7 * 2 ^ k + k := by
          have heq : wrapQuant (m + 1) (decide (len % 2 = 0)) M = .all (wrapQuant m true M) := by
            rw [wtEq]; rfl
          rw [← heq]; exact hTopQ
        let branchFn (b : Bool) : BoundedG0 (varLitQ vT b :: .all (wrapQuant m true M) :: Γ) []
            (termStepCap k m + 2) MMax :=
          let Γ' := varLitQ vT b :: Γ
          let cl' := (cl.weakenL (varLitQ vT b)).snoc (.isConst b)
          have hVars' : ∀ γ ∈ Γ', qVarsLt (giKVarCount k n + (len + 1)) γ = true := by
            intro γ hγ; rcases List.mem_cons.mp hγ with rfl | hrest
            · exact qVarsLt_varLitQ (Nat.lt_of_lt_of_le (termStratVarBits k n r _).isLt (by omega)) b
            · exact qVarsLt_mono (by omega) γ (hVars γ hrest)
          have hTsVars' : ∀ t ∈ ts ++ [constQ b], qVarsLt (giKVarCount k n + (len + 1)) t = true := by
            intro t ht; rcases List.mem_append.mp ht with h1 | h2
            · exact qVarsLt_mono (by omega) t (hTsVars t h1)
            · simp only [List.mem_singleton] at h2; subst h2; exact qVarsLt_constQ _ b
          have hTsLc' : ∀ t ∈ ts ++ [constQ b], lcQ 0 t = true := by
            intro t ht; rcases List.mem_append.mp ht with h1 | h2
            · exact hTsLc t h1
            · simp only [List.mem_singleton] at h2; subst h2
              exact ((Bool.and_eq_true _ _).mp (isQFree_constQ b)).2
          have hCNF' : ∀ c ∈ giKCNF k n, fregeToQForm (clauseToFrege c) ∈ Γ' :=
            fun c hc => List.mem_cons_of_mem _ (hCNF c hc)
          have hTerm' : ∀ r' : Fin k, r'.val < len + 1 → r'.val % 2 ≠ 0 →
              varLitQ (termStratVarBits k n r' (maskBits k r'.val (bs ++ [b]))).val
                ((bs ++ [b]).getD r'.val false) ∈ Γ' := by
            intro r' hr' ho'
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr') with hEq | hLt
            · have hrEq : r' = r := Fin.ext hEq
              subst hrEq
              have hmb := maskBits_eq_prefix_of_ge (k := k) bs [b] (r := r.val) (by omega)
              have hgb : (bs ++ [b]).getD r.val false = b := by
                change (bs ++ [b]).getD len false = b
                rw [← hbsLen]; exact getD_snoc_self bs b
              rw [hmb, hgb]; exact List.mem_cons_self
            · have hmb := maskBits_eq_prefix_of_ge (k := k) bs [b] (r := r'.val) (by omega)
              have hgb := getD_append_of_lt (j := r'.val) bs [b] (by omega)
              rw [hmb, hgb]; exact List.mem_cons_of_mem _ (hTerm r' hLt ho')
          let dSub := giKTermAux k n m (len + 1) (by omega) Γ' (ts ++ [constQ b]) (bs ++ [b]) cl'
            (by simp [hbsLen]) hVars' hTsVars' hTsLc' hCNF' hTerm'
          have hOpen : wrapQuant m (decide ((len + 1) % 2 = 0))
              (muxPartial (payLeaf k n (n + 1)) m (ts ++ [constQ b]) 0) =
              openQ 0 (constQ b) (wrapQuant m true M) := by
            rw [← wtNext]
            exact (openQ_zero_wrapQuant_muxPartial
              (fun a => ((Bool.and_eq_true _ _).mp (isQFree_payLeaf k n (n + 1) a)).2)
              m true ts hTsLc 0 (constQ b)).symm
          have hG' : seqSize Γ' [] ≤ seqSize Γ [] + 2 := qSize_varLitQ_seq_add (v := vT) b Γ []
          have hSubM : seqSize Γ' [] + 2 * (k - (len + 1)) + 14 * 2 ^ k + 12 * k + 40 ≤ MMax := by
            dsimp only [MMax]; omega
          have hAllM : seqSize (.all (wrapQuant m true M) :: Γ') [] ≤ MMax := by
            have hvT := qSize_varLitQ_le vT b
            dsimp only [MMax, Γ']; simp only [seqSize, qListSize] at hAllQ ⊢; omega
          have hExchM : seqSize (varLitQ vT b :: .all (wrapQuant m true M) :: Γ) [] ≤ MMax := by
            have hvT := qSize_varLitQ_le vT b
            dsimp only [MMax]; simp only [seqSize, qListSize] at hAllQ ⊢; omega
          (((dSub.castL hOpen).weaken (Nat.le_refl _) hSubM).allL
            (wrapQuant m true M) (constQ b) (isQFree_constQ b) hAllM).exchangeL0 hExchM
        have hNode : seqSize (.all (wrapQuant m true M) :: Γ) [] + 4 ≤ MMax := by
          dsimp only [MMax]; simp only [seqSize, qListSize] at hAllQ ⊢; omega
        have hWrap : wrapQuant (m + 1) (decide (len % 2 = 0)) M = .all (wrapQuant m true M) := by
          rw [wtEq]; rfl
        ((BoundedG0.splitVar vT hNode (branchFn true) (branchFn false)).weaken
          (by have := termStepCap_succ k m; omega) (Nat.le_refl _)).castL hWrap.symm

private def mergePrefixEven (ms zs : List Bool) : List Bool :=
  (List.range (min ms.length zs.length)).map
    (fun j => if j % 2 = 0 then ms.getD j false else zs.getD j false)

private def mergePrefixOdd (ms zs : List Bool) : List Bool :=
  (List.range (min ms.length zs.length)).map
    (fun j => if j % 2 = 0 then zs.getD j false else ms.getD j false)

private theorem length_mergePrefixEven (ms zs : List Bool) :
    (mergePrefixEven ms zs).length = min ms.length zs.length := by
  simp [mergePrefixEven]

private theorem length_mergePrefixOdd (ms zs : List Bool) :
    (mergePrefixOdd ms zs).length = min ms.length zs.length := by
  simp [mergePrefixOdd]

private theorem mergePrefixEven_snoc (ms zs : List Bool) (hlen : ms.length = zs.length) (m z : Bool) :
    mergePrefixEven (ms ++ [m]) (zs ++ [z]) =
      mergePrefixEven ms zs ++ [if ms.length % 2 = 0 then m else z] := by
  have hl1 : (ms ++ [m]).length = ms.length + 1 := by simp
  have hl2 : (zs ++ [z]).length = ms.length + 1 := by simp [hlen]
  dsimp only [mergePrefixEven]
  rw [hl1, hl2, Nat.min_self, Nat.min_eq_left (Nat.le_of_eq hlen), List.range_succ, List.map_append,
    List.map_singleton]
  congr 1
  · apply List.map_congr_left
    intro j hj
    have hlt : j < ms.length := List.mem_range.mp hj
    rw [getD_append_of_lt ms [m] hlt, getD_append_of_lt zs [z] (by omega)]
  · rw [List.singleton_inj, show ms.length = zs.length from hlen, getD_snoc_self]
    rw [← hlen, getD_snoc_self]

private theorem mergePrefixOdd_snoc (ms zs : List Bool) (hlen : ms.length = zs.length) (m z : Bool) :
    mergePrefixOdd (ms ++ [m]) (zs ++ [z]) =
      mergePrefixOdd ms zs ++ [if ms.length % 2 = 0 then z else m] := by
  have hl1 : (ms ++ [m]).length = ms.length + 1 := by simp
  have hl2 : (zs ++ [z]).length = ms.length + 1 := by simp [hlen]
  dsimp only [mergePrefixOdd]
  rw [hl1, hl2, Nat.min_self, Nat.min_eq_left (Nat.le_of_eq hlen), List.range_succ, List.map_append,
    List.map_singleton]
  congr 1
  · apply List.map_congr_left
    intro j hj
    have hlt : j < ms.length := List.mem_range.mp hj
    rw [getD_append_of_lt ms [m] hlt, getD_append_of_lt zs [z] (by omega)]
  · rw [List.singleton_inj, show ms.length = zs.length from hlen, getD_snoc_self]
    rw [← hlen, getD_snoc_self]

private theorem mergePrefixEven_eq_mergeTopBits {k : Nat} (ms zs : List Bool)
    (hm : ms.length = k) (hz : zs.length = k) :
    mergePrefixEven ms zs = mergeTopBits k ms zs := by
  apply List.ext_getElem
  · simp [mergePrefixEven, mergeTopBits, hm, hz]
  · intro j hj1 hj2
    have hlt : j < k := by simp [mergePrefixEven, hm, hz] at hj1; exact hj1
    have hjm : j < ms.length := by omega
    have hjz : j < zs.length := by omega
    simp [mergePrefixEven, mergeTopBits, List.getElem_finRange,
      List.getElem?_eq_getElem hjm, List.getElem?_eq_getElem hjz]

private theorem mergePrefixOdd_eq_mergeBotBits {k : Nat} (ms zs : List Bool)
    (hm : ms.length = k) (hz : zs.length = k) :
    mergePrefixOdd ms zs = mergeBotBits k ms zs := by
  apply List.ext_getElem
  · simp [mergePrefixOdd, mergeBotBits, hm, hz]
  · intro j hj1 hj2
    have hlt : j < k := by simp [mergePrefixOdd, hm, hz] at hj1; exact hj1
    have hjm : j < ms.length := by omega
    have hjz : j < zs.length := by omega
    simp [mergePrefixOdd, mergeBotBits, List.getElem_finRange,
      List.getElem?_eq_getElem hjm, List.getElem?_eq_getElem hjz]

private def giKStepLeaf (k n i : Nat) (hi : i ≤ n) (len : Nat) (hlen : len + 0 = k) (Γ : List QForm)
    (tsTop tsBot : List QForm) (ms zs : List Bool)
    (clTop : CertList Γ tsTop (mergePrefixEven ms zs))
    (clBot : CertList Γ tsBot (mergePrefixOdd ms zs))
    (hmsLen : ms.length = len) (hzsLen : zs.length = len)
    (hCNF : ∀ c ∈ giKCNF k n, fregeToQForm (clauseToFrege c) ∈ Γ)
    (hStep : ∀ r : Fin k, r.val < len →
      varLitQ (stepRedVarBits k n i hi r (maskBits k (r.val + 1) ms)).val (zs.getD r.val false) ∈ Γ) :
    BoundedG0 (muxPartial (payLeaf k n i) 0 tsTop 0 :: Γ)
      [muxPartial (payLeaf k n (i + 1)) 0 tsBot 0]
      (stepStepCap k 0) (seqSize Γ [] + 4 * (k - len) + 28 * 2 ^ k + 24 * k + 60) :=
  have hmK : ms.length = k := by omega
  have hzK : zs.length = k := by omega
  have hmsMem : ms ∈ allBitLists k := mem_allBitLists_of_length ms hmK
  have hzsMem : zs ∈ allBitLists k := mem_allBitLists_of_length zs hzK
  let vTop := payVarBits k n i (Nat.le_succ_of_le hi) (mergeTopBits k ms zs)
  let vBot := payVarBits k n (i + 1) (Nat.succ_le_succ hi) (mergeBotBits k ms zs)
  let stepLits := (List.finRange k).map (fun r : Fin k =>
    (⟨stepRedVarBits k n i hi r (maskBits k (r.val + 1) ms), !(zs.getD r.val false)⟩ :
      Lit (giKVarCount k n)))
  have hPre : ∀ l ∈ stepLits, varLitQ l.var.val (!l.sign) ∈ .fvar vTop.val :: Γ :=
    fun l hl => List.mem_cons_of_mem _ (stepLits_false hi (fun r => hStep r (by omega)) l hl)
  let dTail := dischargeStepTail (Γ := Γ) (Δ := ([] : List QForm)) vTop vBot
  let dPeel := peelClauseLits stepLits [⟨vTop, false⟩, ⟨vBot, true⟩] hPre dTail
  have hClEq : fregeToQForm (clauseToFrege (stepLits ++ [⟨vTop, false⟩, ⟨vBot, true⟩])) =
      fregeToQForm (clauseToFrege (stepClause k n i hi ms zs)) := rfl
  let dPeelC := giKCastL hClEq dPeel
  let dLeafStep : GStarProof 0 (.fvar vTop.val :: Γ) [.fvar vBot.val] :=
    cutClauseR (stepClause k n i hi ms zs)
      (List.mem_cons_of_mem _ (hCNF _ (stepClause_mem_giKCNF hi hmsMem hzsMem))) dPeelC
  have hTopEq : accBits 0 (mergePrefixEven ms zs) = accBits 0 (mergeTopBits k ms zs) := by
    rw [mergePrefixEven_eq_mergeTopBits ms zs hmK hzK]
  have hBotEq : accBits 0 (mergePrefixOdd ms zs) = accBits 0 (mergeBotBits k ms zs) := by
    rw [mergePrefixOdd_eq_mergeBotBits ms zs hmK hzK]
  have hTopLeaf : .fvar vTop.val = payLeaf k n i (accBits 0 (mergePrefixEven ms zs)) := by
    rw [hTopEq]; refine (payLeaf_eq_payVarBits (Nat.le_succ_of_le hi) ?_).symm; simp [mergeTopBits]
  have hBotLeaf : .fvar vBot.val = payLeaf k n (i + 1) (accBits 0 (mergePrefixOdd ms zs)) := by
    rw [hBotEq]; refine (payLeaf_eq_payVarBits (Nat.succ_le_succ hi) ?_).symm; simp [mergeBotBits]
  let dBotR := giKCastR hBotLeaf dLeafStep
  let dBotCast := giKCastL hTopLeaf dBotR
  let dMid : GStarProof 0 (payLeaf k n i (accBits 0 (mergePrefixEven ms zs)) :: Γ)
      [muxPartial (payLeaf k n (i + 1)) 0 tsBot 0] :=
    evalMuxR (payLeaf k n (i + 1)) (clBot.weakenL _) 0 dBotCast
  let dFinal := evalMuxL (payLeaf k n i) clTop 0 dMid
  { proof := dFinal
    steps_le := by
      have hdt := (dischargeStepTail_bounds (Γ := Γ) (Δ := ([] : List QForm)) vTop vBot).1
      have hpl := peelClauseLits_steps stepLits [⟨vTop, false⟩, ⟨vBot, true⟩] hPre dTail
      have hcc := (giKCastL_bounds hClEq dPeel).1
      have hcutS := cutClauseR_steps (stepClause k n i hi ms zs)
        (List.mem_cons_of_mem _ (hCNF _ (stepClause_mem_giKCNF hi hmsMem hzsMem))) dPeelC
      have hcb1 := (giKCastR_bounds hBotLeaf dLeafStep).1
      have hcb2 := (giKCastL_bounds hTopLeaf dBotR).1
      have hevR := evalMuxR_steps (payLeaf k n (i + 1)) (clBot.weakenL _) 0 dBotCast
      have hevL := evalMuxL_steps (payLeaf k n i) clTop 0 dMid
      have hEvLen : (mergePrefixEven ms zs).length = k := by
        rw [length_mergePrefixEven, hmK, hzK, Nat.min_self]
      have hOdLen : (mergePrefixOdd ms zs).length = k := by
        rw [length_mergePrefixOdd, hmK, hzK, Nat.min_self]
      have hsLen : stepLits.length = k := by simp [stepLits]
      rw [hEvLen] at hevL; rw [hOdLen] at hevR; rw [hsLen] at hpl
      dsimp only [dFinal, dMid, dBotCast, dBotR, dLeafStep, dPeelC, dPeel, dTail] at hdt hpl
      dsimp only [dFinal, dMid, dBotCast, dBotR, dLeafStep, dPeelC, dPeel, dTail] at hcc hcutS
      dsimp only [dFinal, dMid, dBotCast, dBotR, dLeafStep, dPeelC, dPeel, dTail] at hcb1 hcb2
      dsimp only [dFinal, dMid, dBotCast, dBotR, dLeafStep, dPeelC, dPeel, dTail] at hevR hevL ⊢
      dsimp only [stepStepCap]
      rw [Nat.pow_zero, Nat.one_mul]
      omega
    maxSeq_le := by
      have hclLen := stepClause_length_le k n i hi ms zs
      have hdt := (dischargeStepTail_bounds (Γ := Γ) (Δ := ([] : List QForm)) vTop vBot).2
      have hpl : maxNodeSeqSize dPeel ≤ max (maxNodeSeqSize dTail)
          (seqSize (.fvar vTop.val :: Γ) [.fvar vBot.val] + 6 * (stepLits.length + 2) + 12) :=
        peelClauseLits_maxSeq stepLits [⟨vTop, false⟩, ⟨vBot, true⟩] hPre dTail
      have hcc := (giKCastL_bounds hClEq dPeel).2
      have hcutM := cutClauseR_maxSeq (stepClause k n i hi ms zs)
        (List.mem_cons_of_mem _ (hCNF _ (stepClause_mem_giKCNF hi hmsMem hzsMem))) dPeelC
      have hcb1 := (giKCastR_bounds hBotLeaf dLeafStep).2
      have hcb2 := (giKCastL_bounds hTopLeaf dBotR).2
      have hevRM := evalMuxR_maxSeq (payLeaf k n (i + 1)) (qSize_payLeaf k n (i + 1))
        (clBot.weakenL _) 0 dBotCast
      have hevLM := evalMuxL_maxSeq (payLeaf k n i) (qSize_payLeaf k n i) clTop 0 dMid
      have hEvLen : (mergePrefixEven ms zs).length = k := by
        rw [length_mergePrefixEven, hmK, hzK, Nat.min_self]
      have hOdLen : (mergePrefixOdd ms zs).length = k := by
        rw [length_mergePrefixOdd, hmK, hzK, Nat.min_self]
      have hsLen : stepLits.length = k := by simp [stepLits]
      have hTSz : qSize (muxPartial (payLeaf k n (i + 1)) 0 tsBot 0) ≤ 7 * 2 ^ k := by
        have h1 := qSize_muxPartial (qSize_payLeaf k n (i + 1)) 0 tsBot 0 clBot.all_qSize_one
        have hl : tsBot.length + 0 = k := by rw [clBot.lengths_eq, hOdLen, Nat.add_zero]
        rwa [hl] at h1
      have hSeq1 : seqSize (.fvar vTop.val :: Γ) [.fvar vBot.val] = seqSize Γ [] + 2 := by
        simp only [seqSize, qListSize, qSize]; try omega
      have hSeq2 : seqSize (payLeaf k n i (accBits 0 (mergePrefixEven ms zs)) :: Γ) [] =
          seqSize Γ [] + 1 := by
        have hqp := qSize_payLeaf k n i (accBits 0 (mergePrefixEven ms zs))
        simp only [seqSize, qListSize] at hqp ⊢; try omega
      have hSeq3 : seqSize Γ [muxPartial (payLeaf k n (i + 1)) 0 tsBot 0] ≤ seqSize Γ [] + 7 * 2 ^ k := by
        simp only [seqSize, qListSize] at hTSz ⊢; try omega
      rw [hEvLen] at hevLM; rw [hOdLen] at hevRM; rw [hsLen] at hpl
      dsimp only [dFinal, dMid, dBotCast, dBotR, dLeafStep, dPeelC, dPeel, dTail] at hdt hpl
      dsimp only [dFinal, dMid, dBotCast, dBotR, dLeafStep, dPeelC, dPeel, dTail] at hcc hcutM
      dsimp only [dFinal, dMid, dBotCast, dBotR, dLeafStep, dPeelC, dPeel, dTail] at hcb1 hcb2
      dsimp only [dFinal, dMid, dBotCast, dBotR, dLeafStep, dPeelC, dPeel, dTail] at hevRM hevLM ⊢
      omega }

private def giKStepAux (k n i : Nat) (hi : i ≤ n) :
    ∀ (rem len : Nat) (hlen : len + rem = k) (Γ : List QForm)
      (tsTop tsBot : List QForm) (ms zs : List Bool)
      (clTop : CertList Γ tsTop (mergePrefixEven ms zs))
      (clBot : CertList Γ tsBot (mergePrefixOdd ms zs))
      (hmsLen : ms.length = len) (hzsLen : zs.length = len)
      (hVars : ∀ γ ∈ Γ, qVarsLt (giKVarCount k n + len) γ = true)
      (hTopVars : ∀ t ∈ tsTop, qVarsLt (giKVarCount k n + len) t = true)
      (hBotVars : ∀ t ∈ tsBot, qVarsLt (giKVarCount k n + len) t = true)
      (hTopLc : ∀ t ∈ tsTop, lcQ 0 t = true)
      (hBotLc : ∀ t ∈ tsBot, lcQ 0 t = true)
      (hCNF : ∀ c ∈ giKCNF k n, fregeToQForm (clauseToFrege c) ∈ Γ)
      (hStep : ∀ r : Fin k, r.val < len →
        varLitQ (stepRedVarBits k n i hi r (maskBits k (r.val + 1) ms)).val (zs.getD r.val false) ∈ Γ),
      BoundedG0 (wrapQuant rem (decide (len % 2 = 0)) (muxPartial (payLeaf k n i) rem tsTop 0) :: Γ)
        [wrapQuant rem (decide (len % 2 = 0)) (muxPartial (payLeaf k n (i + 1)) rem tsBot 0)]
        (stepStepCap k rem) (seqSize Γ [] + 4 * (k - len) + 28 * 2 ^ k + 24 * k + 60)
  | 0, len, hlen, Γ, tsTop, tsBot, ms, zs, clTop, clBot, hmsLen, hzsLen,
      _, _, _, _, _, hCNF, hStep =>
      giKStepLeaf k n i hi len hlen Γ tsTop tsBot ms zs clTop clBot hmsLen hzsLen hCNF hStep
  | m + 1, len, hlen, Γ, tsTop, tsBot, ms, zs, clTop, clBot, hmsLen, hzsLen,
      hVars, hTopVars, hBotVars, hTopLc, hBotLc, hCNF, hStep =>
      let r : Fin k := ⟨len, by omega⟩
      let MTop := muxPartial (payLeaf k n i) (m + 1) tsTop 0
      let MBot := muxPartial (payLeaf k n (i + 1)) (m + 1) tsBot 0
      let MMax := seqSize Γ [] + 4 * (k - len) + 28 * 2 ^ k + 24 * k + 60
      have hTopQ : qSize (wrapQuant (m + 1) (decide (len % 2 = 0)) MTop) ≤ 7 * 2 ^ k + k := by
        dsimp only [MTop]; rw [qSize_wrapQuant]
        have h1 := qSize_muxPartial (qSize_payLeaf k n i) (m + 1) tsTop 0 clTop.all_qSize_one
        have hl : tsTop.length + (m + 1) = k := by
          rw [clTop.lengths_eq, length_mergePrefixEven, hmsLen, hzsLen, Nat.min_self]; exact hlen
        rw [hl] at h1; omega
      have hBotQ : qSize (wrapQuant (m + 1) (decide (len % 2 = 0)) MBot) ≤ 7 * 2 ^ k + k := by
        dsimp only [MBot]; rw [qSize_wrapQuant]
        have h1 := qSize_muxPartial (qSize_payLeaf k n (i + 1)) (m + 1) tsBot 0 clBot.all_qSize_one
        have hl : tsBot.length + (m + 1) = k := by
          rw [clBot.lengths_eq, length_mergePrefixOdd, hmsLen, hzsLen, Nat.min_self]; exact hlen
        rw [hl] at h1; omega
      if heven : len % 2 = 0 then
        let wtEq : decide (len % 2 = 0) = true := decide_eq_true heven
        let wtNext : (!true) = decide ((len + 1) % 2 = 0) := by rw [← wtEq, decide_succ_mod_two]
        let q := giKVarCount k n + len
        let BTop := openQ 0 (.fvar q) (wrapQuant m false MTop)
        have hBTopQ : qSize BTop ≤ 7 * 2 ^ k + k := by
          dsimp only [BTop, MTop]
          have ho := openQ_zero_wrapQuant_muxPartial
            (fun a => ((Bool.and_eq_true _ _).mp (isQFree_payLeaf k n i a)).2)
            m false tsTop hTopLc 0 (.fvar q)
          rw [ho, qSize_wrapQuant]
          have h1 := qSize_muxPartial (leaf := payLeaf k n i) (qSize_payLeaf k n i)
            m (tsTop ++ [QForm.fvar q]) 0 (fun t ht => by
            rcases List.mem_append.mp ht with h1 | h2
            · exact clTop.all_qSize_one t h1
            · simp only [List.mem_singleton] at h2; subst h2; rfl)
          have hl : (tsTop ++ [QForm.fvar q]).length + m = k := by
            rw [List.length_append, List.length_singleton, clTop.lengths_eq,
              length_mergePrefixEven, hmsLen, hzsLen, Nat.min_self]; omega
          rw [hl] at h1; omega
        have hFresh : freshForSeq q Γ [.ex (wrapQuant m false MBot)] (wrapQuant m false MTop) = true := by
          apply freshForSeq_of_qVarsLt (fun γ hγ => hVars γ hγ)
          · intro δ hδ; simp only [List.mem_singleton] at hδ; subst hδ
            apply qVarsLt_wrapQuant m false
            apply qVarsLt_muxPartial (fun a => qVarsLt_mono (by omega) _ (qVarsLt_payLeaf k n (i + 1) a))
              (m + 1) tsBot 0 hBotVars
          · apply qVarsLt_wrapQuant m false
            apply qVarsLt_muxPartial (fun a => qVarsLt_mono (by omega) _ (qVarsLt_payLeaf k n i a))
              (m + 1) tsTop 0 hTopVars
        have hExBotQ : qSize (.ex (wrapQuant m false MBot)) ≤ 7 * 2 ^ k + k := by
          have heq : wrapQuant (m + 1) (decide (len % 2 = 0)) MBot = .ex (wrapQuant m false MBot) := by
            rw [wtEq]; rfl
          rw [← heq]; exact hBotQ
        have hExTopQ : qSize (.ex (wrapQuant m false MTop)) ≤ 7 * 2 ^ k + k := by
          have heq : wrapQuant (m + 1) (decide (len % 2 = 0)) MTop = .ex (wrapQuant m false MTop) := by
            rw [wtEq]; rfl
          rw [← heq]; exact hTopQ
        let innerFn (mb : Bool) : BoundedG0 (varLitQ q mb :: BTop :: Γ) [.ex (wrapQuant m false MBot)]
            ((stepStepCap k m + 2) + (stepStepCap k m + 2) + 5 + 1) MMax :=
          let Γ₁ := varLitQ q mb :: Γ
          let vRed := (stepRedVarBits k n i hi r (maskBits k (r.val + 1) (ms ++ [mb]))).val
          have hG1 : seqSize Γ₁ [] ≤ seqSize Γ [] + 2 := qSize_varLitQ_seq_add (v := q) mb Γ []
          have hInNode : seqSize (BTop :: Γ₁) [.ex (wrapQuant m false MBot)] + 4 ≤ MMax := by
            have hvq := qSize_varLitQ_le q mb
            dsimp only [MMax, Γ₁]; simp only [seqSize, qListSize] at hBTopQ hExBotQ ⊢; omega
          have hInExch : seqSize (varLitQ q mb :: BTop :: Γ) [.ex (wrapQuant m false MBot)] ≤ MMax := by
            have hvq := qSize_varLitQ_le q mb
            dsimp only [MMax]; simp only [seqSize, qListSize] at hBTopQ hExBotQ ⊢; omega
          let leafFn (zb : Bool) : BoundedG0 (varLitQ vRed zb :: BTop :: Γ₁) [.ex (wrapQuant m false MBot)]
              (stepStepCap k m + 2) MMax :=
            let Γ₂ := varLitQ vRed zb :: Γ₁
            let clTop' := ((clTop.weakenL (varLitQ q mb)).weakenL (varLitQ vRed zb)).snoc
              (.inCtx q mb (List.mem_cons_of_mem _ List.mem_cons_self))
            let clBot' := ((clBot.weakenL (varLitQ q mb)).weakenL (varLitQ vRed zb)).snoc
              (.isConst zb)
            have hEvenEq : mergePrefixEven (ms ++ [mb]) (zs ++ [zb]) = mergePrefixEven ms zs ++ [mb] := by
              rw [mergePrefixEven_snoc ms zs (by omega) mb zb, st_ite_pos (by omega)]
            have hOddEq : mergePrefixOdd (ms ++ [mb]) (zs ++ [zb]) = mergePrefixOdd ms zs ++ [zb] := by
              rw [mergePrefixOdd_snoc ms zs (by omega) mb zb, st_ite_pos (by omega)]
            have hVars' : ∀ γ ∈ Γ₂, qVarsLt (giKVarCount k n + (len + 1)) γ = true := by
              intro γ hγ; rcases List.mem_cons.mp hγ with rfl | h1
              · exact qVarsLt_varLitQ (Nat.lt_of_lt_of_le (stepRedVarBits k n i hi r _).isLt (by omega)) zb
              · rcases List.mem_cons.mp h1 with rfl | h2
                · exact qVarsLt_varLitQ (by omega) mb
                · exact qVarsLt_mono (by omega) γ (hVars γ h2)
            have hTopVars' : ∀ t ∈ tsTop ++ [.fvar q], qVarsLt (giKVarCount k n + (len + 1)) t = true := by
              intro t ht; rcases List.mem_append.mp ht with h1 | h2
              · exact qVarsLt_mono (by omega) t (hTopVars t h1)
              · simp only [List.mem_singleton] at h2; subst h2; exact decide_eq_true (by omega)
            have hBotVars' : ∀ t ∈ tsBot ++ [constQ zb], qVarsLt (giKVarCount k n + (len + 1)) t = true := by
              intro t ht; rcases List.mem_append.mp ht with h1 | h2
              · exact qVarsLt_mono (by omega) t (hBotVars t h1)
              · simp only [List.mem_singleton] at h2; subst h2; exact qVarsLt_constQ _ zb
            have hTopLc' : ∀ t ∈ tsTop ++ [.fvar q], lcQ 0 t = true := by
              intro t ht; rcases List.mem_append.mp ht with h1 | h2
              · exact hTopLc t h1
              · simp only [List.mem_singleton] at h2; subst h2; rfl
            have hBotLc' : ∀ t ∈ tsBot ++ [constQ zb], lcQ 0 t = true := by
              intro t ht; rcases List.mem_append.mp ht with h1 | h2
              · exact hBotLc t h1
              · simp only [List.mem_singleton] at h2; subst h2; exact ((Bool.and_eq_true _ _).mp (isQFree_constQ zb)).2
            have hCNF' : ∀ c ∈ giKCNF k n, fregeToQForm (clauseToFrege c) ∈ Γ₂ :=
              fun c hc => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hCNF c hc))
            have hStep' : ∀ r' : Fin k, r'.val < len + 1 →
                varLitQ (stepRedVarBits k n i hi r' (maskBits k (r'.val + 1) (ms ++ [mb]))).val
                  ((zs ++ [zb]).getD r'.val false) ∈ Γ₂ := by
              intro r' hr'
              rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr') with hEq | hLt
              · have hrEq : r' = r := Fin.ext hEq; subst hrEq
                have hgb : (zs ++ [zb]).getD r.val false = zb := by
                  change (zs ++ [zb]).getD len false = zb; rw [← hzsLen]; exact getD_snoc_self zs zb
                rw [hgb]; exact List.mem_cons_self
              · have hmb := maskBits_eq_prefix_of_ge (k := k) ms [mb] (r := r'.val + 1) (by omega)
                have hgb := getD_append_of_lt (j := r'.val) zs [zb] (by omega)
                rw [hmb, hgb]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hStep r' hLt))
            let dSub := giKStepAux k n i hi m (len + 1) (by omega) Γ₂
              (tsTop ++ [.fvar q]) (tsBot ++ [constQ zb]) (ms ++ [mb]) (zs ++ [zb])
              (hEvenEq ▸ clTop') (hOddEq ▸ clBot') (by simp [hmsLen]) (by simp [hzsLen])
              hVars' hTopVars' hBotVars' hTopLc' hBotLc' hCNF' hStep'
            have hOpenL : wrapQuant m (decide ((len + 1) % 2 = 0))
                (muxPartial (payLeaf k n i) m (tsTop ++ [.fvar q]) 0) = BTop := by
              rw [← wtNext]
              exact (openQ_zero_wrapQuant_muxPartial
                (fun a => ((Bool.and_eq_true _ _).mp (isQFree_payLeaf k n i a)).2)
                m false tsTop hTopLc 0 (.fvar q)).symm
            have hOpenR : wrapQuant m (decide ((len + 1) % 2 = 0))
                (muxPartial (payLeaf k n (i + 1)) m (tsBot ++ [constQ zb]) 0) =
                openQ 0 (constQ zb) (wrapQuant m false MBot) := by
              rw [← wtNext]
              exact (openQ_zero_wrapQuant_muxPartial
                (fun a => ((Bool.and_eq_true _ _).mp (isQFree_payLeaf k n (i + 1) a)).2)
                m false tsBot hBotLc 0 (constQ zb)).symm
            have hG2 : seqSize Γ₂ [] ≤ seqSize Γ [] + 4 := by
              have h2 := qSize_varLitQ_seq_add (v := vRed) zb Γ₁ []
              dsimp only [Γ₂]; omega
            have hSubM : seqSize Γ₂ [] + 4 * (k - (len + 1)) + 28 * 2 ^ k + 24 * k + 60 ≤ MMax := by
              dsimp only [MMax]; omega
            have hExRM : seqSize (BTop :: Γ₂) [.ex (wrapQuant m false MBot)] ≤ MMax := by
              have hvq := qSize_varLitQ_le q mb
              have hvr := qSize_varLitQ_le vRed zb
              dsimp only [MMax, Γ₂, Γ₁]; simp only [seqSize, qListSize] at hBTopQ hExBotQ ⊢; omega
            have hExchM : seqSize (varLitQ vRed zb :: BTop :: Γ₁) [.ex (wrapQuant m false MBot)] ≤ MMax := by
              have hvr := qSize_varLitQ_le vRed zb
              have hvq := qSize_varLitQ_le q mb
              dsimp only [MMax, Γ₁]; simp only [seqSize, qListSize] at hBTopQ hExBotQ ⊢; omega
            (((dSub.castL hOpenL).castR hOpenR).weaken (Nat.le_refl _) hSubM).exR
              (wrapQuant m false MBot) (constQ zb) (isQFree_constQ zb) hExRM |>.exchangeL0 hExchM
          (BoundedG0.splitVar vRed hInNode (leafFn true) (leafFn false)).exchangeL0 hInExch
        have hOutNode : seqSize (BTop :: Γ) [.ex (wrapQuant m false MBot)] + 4 ≤ MMax := by
          dsimp only [MMax]; simp only [seqSize, qListSize] at hBTopQ hExBotQ ⊢; omega
        have hOutExL : seqSize (.ex (wrapQuant m false MTop) :: Γ) [.ex (wrapQuant m false MBot)] ≤ MMax := by
          dsimp only [MMax]; simp only [seqSize, qListSize] at hExTopQ hExBotQ ⊢; omega
        have hWrapL : wrapQuant (m + 1) (decide (len % 2 = 0)) MTop = .ex (wrapQuant m false MTop) := by
          rw [wtEq]; rfl
        have hWrapR : wrapQuant (m + 1) (decide (len % 2 = 0)) MBot = .ex (wrapQuant m false MBot) := by
          rw [wtEq]; rfl
        ((((BoundedG0.splitVar q hOutNode (innerFn true) (innerFn false)).exL
          (wrapQuant m false MTop) q hFresh hOutExL).weaken
          (by have := stepStepCap_succ k m; omega) (Nat.le_refl _)).castL hWrapL.symm).castR hWrapR.symm
      else
        let wtEq : decide (len % 2 = 0) = false := decide_eq_false heven
        let wtNext : (!false) = decide ((len + 1) % 2 = 0) := by rw [← wtEq, decide_succ_mod_two]
        let q := giKVarCount k n + len
        let BBot := openQ 0 (.fvar q) (wrapQuant m true MBot)
        have hBBotQ : qSize BBot ≤ 7 * 2 ^ k + k := by
          dsimp only [BBot, MBot]
          have ho := openQ_zero_wrapQuant_muxPartial
            (fun a => ((Bool.and_eq_true _ _).mp (isQFree_payLeaf k n (i + 1) a)).2)
            m true tsBot hBotLc 0 (.fvar q)
          rw [ho, qSize_wrapQuant]
          have h1 := qSize_muxPartial (leaf := payLeaf k n (i + 1)) (qSize_payLeaf k n (i + 1))
            m (tsBot ++ [QForm.fvar q]) 0 (fun t ht => by
            rcases List.mem_append.mp ht with h1 | h2
            · exact clBot.all_qSize_one t h1
            · simp only [List.mem_singleton] at h2; subst h2; rfl)
          have hl : (tsBot ++ [QForm.fvar q]).length + m = k := by
            rw [List.length_append, List.length_singleton, clBot.lengths_eq,
              length_mergePrefixOdd, hmsLen, hzsLen, Nat.min_self]; omega
          have hleaf : (fun a => payLeaf k n (i + 1) a) = payLeaf k n (i + 1) := rfl
          rw [hl] at h1
          rw [hleaf]
          omega
        have hFresh : freshForSeq q (.all (wrapQuant m true MTop) :: Γ) [] (wrapQuant m true MBot) = true := by
          apply freshForSeq_of_qVarsLt
          · intro γ hγ; rcases List.mem_cons.mp hγ with rfl | hrest
            · apply qVarsLt_wrapQuant m true
              apply qVarsLt_muxPartial (fun a => qVarsLt_mono (by omega) _ (qVarsLt_payLeaf k n i a))
                (m + 1) tsTop 0 hTopVars
            · exact hVars γ hrest
          · intro _ h; exact False.elim (List.not_mem_nil h)
          · apply qVarsLt_wrapQuant m true
            apply qVarsLt_muxPartial (fun a => qVarsLt_mono (by omega) _ (qVarsLt_payLeaf k n (i + 1) a))
              (m + 1) tsBot 0 hBotVars
        have hAllTopQ : qSize (.all (wrapQuant m true MTop)) ≤ 7 * 2 ^ k + k := by
          have heq : wrapQuant (m + 1) (decide (len % 2 = 0)) MTop = .all (wrapQuant m true MTop) := by
            rw [wtEq]; rfl
          rw [← heq]; exact hTopQ
        have hAllBotQ : qSize (.all (wrapQuant m true MBot)) ≤ 7 * 2 ^ k + k := by
          have heq : wrapQuant (m + 1) (decide (len % 2 = 0)) MBot = .all (wrapQuant m true MBot) := by
            rw [wtEq]; rfl
          rw [← heq]; exact hBotQ
        let innerFn (mb : Bool) : BoundedG0 (varLitQ q mb :: .all (wrapQuant m true MTop) :: Γ) [BBot]
            ((stepStepCap k m + 2) + (stepStepCap k m + 2) + 5 + 1) MMax :=
          let Γ₁ := varLitQ q mb :: Γ
          let vRed := (stepRedVarBits k n i hi r (maskBits k (r.val + 1) (ms ++ [mb]))).val
          have hG1 : seqSize Γ₁ [] ≤ seqSize Γ [] + 2 := qSize_varLitQ_seq_add (v := q) mb Γ []
          have hInNode : seqSize (.all (wrapQuant m true MTop) :: Γ₁) [BBot] + 4 ≤ MMax := by
            have hvq := qSize_varLitQ_le q mb
            dsimp only [MMax, Γ₁]; simp only [seqSize, qListSize] at hAllTopQ hBBotQ ⊢; omega
          have hInExch : seqSize (varLitQ q mb :: .all (wrapQuant m true MTop) :: Γ) [BBot] ≤ MMax := by
            have hvq := qSize_varLitQ_le q mb
            dsimp only [MMax]; simp only [seqSize, qListSize] at hAllTopQ hBBotQ ⊢; omega
          let leafFn (zb : Bool) : BoundedG0 (varLitQ vRed zb :: .all (wrapQuant m true MTop) :: Γ₁) [BBot]
              (stepStepCap k m + 2) MMax :=
            let Γ₂ := varLitQ vRed zb :: Γ₁
            let clTop' := ((clTop.weakenL (varLitQ q mb)).weakenL (varLitQ vRed zb)).snoc
              (.isConst zb)
            let clBot' := ((clBot.weakenL (varLitQ q mb)).weakenL (varLitQ vRed zb)).snoc
              (.inCtx q mb (List.mem_cons_of_mem _ List.mem_cons_self))
            have hEvenEq : mergePrefixEven (ms ++ [mb]) (zs ++ [zb]) = mergePrefixEven ms zs ++ [zb] := by
              rw [mergePrefixEven_snoc ms zs (by omega) mb zb, hmsLen, st_ite_neg heven]
            have hOddEq : mergePrefixOdd (ms ++ [mb]) (zs ++ [zb]) = mergePrefixOdd ms zs ++ [mb] := by
              rw [mergePrefixOdd_snoc ms zs (by omega) mb zb, hmsLen, st_ite_neg heven]
            have hVars' : ∀ γ ∈ Γ₂, qVarsLt (giKVarCount k n + (len + 1)) γ = true := by
              intro γ hγ; rcases List.mem_cons.mp hγ with rfl | h1
              · exact qVarsLt_varLitQ (Nat.lt_of_lt_of_le (stepRedVarBits k n i hi r _).isLt (by omega)) zb
              · rcases List.mem_cons.mp h1 with rfl | h2
                · exact qVarsLt_varLitQ (by omega) mb
                · exact qVarsLt_mono (by omega) γ (hVars γ h2)
            have hTopVars' : ∀ t ∈ tsTop ++ [constQ zb], qVarsLt (giKVarCount k n + (len + 1)) t = true := by
              intro t ht; rcases List.mem_append.mp ht with h1 | h2
              · exact qVarsLt_mono (by omega) t (hTopVars t h1)
              · simp only [List.mem_singleton] at h2; subst h2; exact qVarsLt_constQ _ zb
            have hBotVars' : ∀ t ∈ tsBot ++ [.fvar q], qVarsLt (giKVarCount k n + (len + 1)) t = true := by
              intro t ht; rcases List.mem_append.mp ht with h1 | h2
              · exact qVarsLt_mono (by omega) t (hBotVars t h1)
              · simp only [List.mem_singleton] at h2; subst h2; exact decide_eq_true (by omega)
            have hTopLc' : ∀ t ∈ tsTop ++ [constQ zb], lcQ 0 t = true := by
              intro t ht; rcases List.mem_append.mp ht with h1 | h2
              · exact hTopLc t h1
              · simp only [List.mem_singleton] at h2; subst h2; exact ((Bool.and_eq_true _ _).mp (isQFree_constQ zb)).2
            have hBotLc' : ∀ t ∈ tsBot ++ [.fvar q], lcQ 0 t = true := by
              intro t ht; rcases List.mem_append.mp ht with h1 | h2
              · exact hBotLc t h1
              · simp only [List.mem_singleton] at h2; subst h2; rfl
            have hCNF' : ∀ c ∈ giKCNF k n, fregeToQForm (clauseToFrege c) ∈ Γ₂ :=
              fun c hc => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hCNF c hc))
            have hStep' : ∀ r' : Fin k, r'.val < len + 1 →
                varLitQ (stepRedVarBits k n i hi r' (maskBits k (r'.val + 1) (ms ++ [mb]))).val
                  ((zs ++ [zb]).getD r'.val false) ∈ Γ₂ := by
              intro r' hr'
              rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr') with hEq | hLt
              · have hrEq : r' = r := Fin.ext hEq; subst hrEq
                have hgb : (zs ++ [zb]).getD r.val false = zb := by
                  change (zs ++ [zb]).getD len false = zb; rw [← hzsLen]; exact getD_snoc_self zs zb
                rw [hgb]; exact List.mem_cons_self
              · have hmb := maskBits_eq_prefix_of_ge (k := k) ms [mb] (r := r'.val + 1) (by omega)
                have hgb := getD_append_of_lt (j := r'.val) zs [zb] (by omega)
                rw [hmb, hgb]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hStep r' hLt))
            let dSub := giKStepAux k n i hi m (len + 1) (by omega) Γ₂
              (tsTop ++ [constQ zb]) (tsBot ++ [.fvar q]) (ms ++ [mb]) (zs ++ [zb])
              (hEvenEq ▸ clTop') (hOddEq ▸ clBot') (by simp [hmsLen]) (by simp [hzsLen])
              hVars' hTopVars' hBotVars' hTopLc' hBotLc' hCNF' hStep'
            have hOpenL : wrapQuant m (decide ((len + 1) % 2 = 0))
                (muxPartial (payLeaf k n i) m (tsTop ++ [constQ zb]) 0) =
                openQ 0 (constQ zb) (wrapQuant m true MTop) := by
              rw [← wtNext]
              exact (openQ_zero_wrapQuant_muxPartial
                (fun a => ((Bool.and_eq_true _ _).mp (isQFree_payLeaf k n i a)).2)
                m true tsTop hTopLc 0 (constQ zb)).symm
            have hOpenR : wrapQuant m (decide ((len + 1) % 2 = 0))
                (muxPartial (payLeaf k n (i + 1)) m (tsBot ++ [.fvar q]) 0) = BBot := by
              rw [← wtNext]
              exact (openQ_zero_wrapQuant_muxPartial
                (fun a => ((Bool.and_eq_true _ _).mp (isQFree_payLeaf k n (i + 1) a)).2)
                m true tsBot hBotLc 0 (.fvar q)).symm
            have hG2 : seqSize Γ₂ [] ≤ seqSize Γ [] + 4 := by
              have h2 := qSize_varLitQ_seq_add (v := vRed) zb Γ₁ []
              dsimp only [Γ₂]; omega
            have hSubM : seqSize Γ₂ [] + 4 * (k - (len + 1)) + 28 * 2 ^ k + 24 * k + 60 ≤ MMax := by
              dsimp only [MMax]; omega
            have hAllLM : seqSize (.all (wrapQuant m true MTop) :: Γ₂) [BBot] ≤ MMax := by
              have hvq := qSize_varLitQ_le q mb
              have hvr := qSize_varLitQ_le vRed zb
              dsimp only [MMax, Γ₂, Γ₁]; simp only [seqSize, qListSize] at hAllTopQ hBBotQ ⊢; omega
            have hExchM : seqSize (varLitQ vRed zb :: .all (wrapQuant m true MTop) :: Γ₁) [BBot] ≤ MMax := by
              have hvr := qSize_varLitQ_le vRed zb
              have hvq := qSize_varLitQ_le q mb
              dsimp only [MMax, Γ₁]; simp only [seqSize, qListSize] at hAllTopQ hBBotQ ⊢; omega
            (((dSub.castL hOpenL).castR hOpenR).weaken (Nat.le_refl _) hSubM).allL
              (wrapQuant m true MTop) (constQ zb) (isQFree_constQ zb) hAllLM |>.exchangeL0 hExchM
          (BoundedG0.splitVar vRed hInNode (leafFn true) (leafFn false)).exchangeL0 hInExch
        have hOutNode : seqSize (.all (wrapQuant m true MTop) :: Γ) [BBot] + 4 ≤ MMax := by
          dsimp only [MMax]; simp only [seqSize, qListSize] at hAllTopQ hBBotQ ⊢; omega
        have hOutAllR : seqSize (.all (wrapQuant m true MTop) :: Γ) [.all (wrapQuant m true MBot)] ≤ MMax := by
          dsimp only [MMax]; simp only [seqSize, qListSize] at hAllTopQ hAllBotQ ⊢; omega
        have hWrapL : wrapQuant (m + 1) (decide (len % 2 = 0)) MTop = .all (wrapQuant m true MTop) := by
          rw [wtEq]; rfl
        have hWrapR : wrapQuant (m + 1) (decide (len % 2 = 0)) MBot = .all (wrapQuant m true MBot) := by
          rw [wtEq]; rfl
        ((((BoundedG0.splitVar q hOutNode (innerFn true) (innerFn false)).allR
          (wrapQuant m true MBot) q hFresh hOutAllR).weaken
          (by have := stepStepCap_succ k m; omega) (Nat.le_refl _)).castL hWrapL.symm).castR hWrapR.symm

private theorem mem_giKCNFQ {k n : Nat} (c : Clause (giKVarCount k n)) (hc : c ∈ giKCNF k n) :
    fregeToQForm (clauseToFrege c) ∈ giKCNFQ k n :=
  List.mem_map_of_mem hc

private theorem qVarsLt_giKCNFQ (k n : Nat) :
    ∀ γ ∈ giKCNFQ k n, qVarsLt (giKVarCount k n + 0) γ = true := by
  intro γ hγ
  simp only [giKCNFQ, List.mem_map] at hγ
  rcases hγ with ⟨c, _, rfl⟩
  rw [Nat.add_zero]
  exact qVarsLt_giKCNF c

/-- Explicit polynomial-in-`n` coefficient `giKRefuteCoeff k` (depending only on alternation depth
`k`) bounding the `G_k^*`, `G_k`, and `G` refutation size of `giKCNF k n`. -/
def giKRefuteCoeff (k : Nat) : Nat :=
  2 * (4 ^ k * (26 * k + 100) + 12) * (24 * k * 4 ^ k + 52 * 4 ^ k + 28 * 2 ^ k + 30 * k + 65) +
  4 * (24 * k * 4 ^ k + 52 * 4 ^ k + 7 * 2 ^ k + k + 2)

private theorem wrapQuant_giKWinQForm (k n i : Nat) :
    wrapQuant k (decide (0 % 2 = 0)) (muxPartial (payLeaf k n i) k [] 0) = giKWinQForm k n i := by
  have h1 : decide (0 % 2 = 0) = true := rfl
  have h2 : muxPartial (payLeaf k n i) k [] 0 = muxClosed (payLeaf k n i) k 0 := rfl
  rw [h1, h2]
  rfl

private def giKBaseBounded (k n : Nat) :=
  (giKBaseAux k n k 0 (Nat.zero_add k) (giKCNFQ k n) [] [] .nil rfl (qVarsLt_giKCNFQ k n)
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun c hc => mem_giKCNFQ c hc)
    (fun _ h => False.elim (Nat.not_lt_zero _ h))).castR (wrapQuant_giKWinQForm k n 0)

private def giKTermBounded (k n : Nat) :=
  (giKTermAux k n k 0 (Nat.zero_add k) (giKCNFQ k n) [] [] .nil rfl (qVarsLt_giKCNFQ k n)
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun c hc => mem_giKCNFQ c hc)
    (fun _ h => False.elim (Nat.not_lt_zero _ h))).castL (wrapQuant_giKWinQForm k n (n + 1))

private def giKStepBounded (k n i : Nat) (hi : i ≤ n) :=
  ((giKStepAux k n i hi k 0 (Nat.zero_add k) (giKCNFQ k n) [] [] [] [] .nil .nil rfl rfl
    (qVarsLt_giKCNFQ k n)
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun c hc => mem_giKCNFQ c hc)
    (fun _ h => False.elim (Nat.not_lt_zero _ h))).castL
      (wrapQuant_giKWinQForm k n i)).castR (wrapQuant_giKWinQForm k n (i + 1))

/-- Tree-like `G_k^*` base proof of `giKWinQForm k n 0` from `giKCNFQ k n`. -/
def giKBaseProof (k n : Nat) : GStarProof k (giKCNFQ k n) [giKWinQForm k n 0] :=
  gStarMonoRank (Nat.zero_le k) (giKBaseBounded k n).proof

/-- Tree-like `G_k^*` terminal refutation of `giKWinQForm k n (n + 1)` under `giKCNFQ k n`. -/
def giKTermProof (k n : Nat) : GStarProof k (giKWinQForm k n (n + 1) :: giKCNFQ k n) [] :=
  gStarMonoRank (Nat.zero_le k) (giKTermBounded k n).proof

/-- Tree-like `G_k^*` step proof transporting `giKWinQForm k n i` to `giKWinQForm k n (i + 1)`. -/
def giKStepProof (k n i : Nat) (hi : i ≤ n) :
    GStarProof k (giKWinQForm k n i :: giKCNFQ k n) [giKWinQForm k n (i + 1)] :=
  gStarMonoRank (Nat.zero_le k) (giKStepBounded k n i hi).proof

/-- Explicit size bound on `giKBaseProof`, `giKTermProof`, and `giKStepProof` (linear in `n + 2`). -/
theorem giKPieces_size_le (k n : Nat) :
    let B := (4 ^ k * (26 * k + 100) + 12) *
      (24 * k * 4 ^ k + 52 * 4 ^ k + 28 * 2 ^ k + 30 * k + 65) * (n + 2)
    gStarSize (giKBaseProof k n) ≤ B ∧
    gStarSize (giKTermProof k n) ≤ B ∧
    ∀ (i : Nat) (hi : i ≤ n), gStarSize (giKStepProof k n i hi) ≤ B := by
  have hSeq := seqSize_giKCNFQ_le k n
  let W := (24 * k * 4 ^ k + 52 * 4 ^ k + 28 * 2 ^ k + 30 * k + 65) * (n + 2)
  have hWSeq : seqSize (giKCNFQ k n) [] + 4 * k + 28 * 2 ^ k + 24 * k + 60 ≤ W := by
    have hmul := Nat.mul_le_mul_right (28 * 2 ^ k + 30 * k + 65) (by omega : 1 ≤ n + 2)
    rw [Nat.one_mul] at hmul
    have h1 : seqSize (giKCNFQ k n) [] + 4 * k + 28 * 2 ^ k + 24 * k + 60 ≤
        (n + 2) * (24 * k * 4 ^ k + 52 * 4 ^ k) + (n + 2) * (28 * 2 ^ k + 30 * k + 65) := by omega
    have hcoeff : (24 * k * 4 ^ k + 52 * 4 ^ k) + (28 * 2 ^ k + 30 * k + 65) =
        24 * k * 4 ^ k + 52 * 4 ^ k + 28 * 2 ^ k + 30 * k + 65 := by omega
    dsimp only [W]
    rw [Nat.mul_comm (n + 2) _, Nat.mul_comm (n + 2) _, ← Nat.add_mul, hcoeff] at h1
    exact h1
  have h2to4 : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide : 2 ≤ 4) k
  have hBaseSz : gStarSize (giKBaseProof k n) ≤ (4 ^ k * (26 * k + 100) + 12) * W := by
    dsimp only [giKBaseProof]; rw [gStar_mono_rank]
    let hB := giKBaseBounded k n
    have := Nat.mul_le_mul h2to4 (by omega : 18 * k + 32 ≤ 26 * k + 100)
    have hst0 := hB.steps_le; dsimp only [baseStepCap] at hst0
    have hst : gStarStepCount hB.proof ≤ 4 ^ k * (26 * k + 100) + 12 := by omega
    exact Nat.le_trans (gStarSize_le_steps_mul hB.proof (by have := hB.maxSeq_le; omega))
      (Nat.mul_le_mul_right W hst)
  have hTermSz : gStarSize (giKTermProof k n) ≤ (4 ^ k * (26 * k + 100) + 12) * W := by
    dsimp only [giKTermProof]; rw [gStar_mono_rank]
    let hT := giKTermBounded k n
    have := Nat.mul_le_mul h2to4 (by omega : 20 * k + 34 ≤ 26 * k + 100)
    have hst0 := hT.steps_le; dsimp only [termStepCap] at hst0
    have hst : gStarStepCount hT.proof ≤ 4 ^ k * (26 * k + 100) + 12 := by omega
    exact Nat.le_trans (gStarSize_le_steps_mul hT.proof (by have := hT.maxSeq_le; omega))
      (Nat.mul_le_mul_right W hst)
  have hStepSz : ∀ (i : Nat) (hi : i ≤ n),
      gStarSize (giKStepProof k n i hi) ≤ (4 ^ k * (26 * k + 100) + 12) * W := by
    intro i hi; dsimp only [giKStepProof]; rw [gStar_mono_rank]
    let hS := giKStepBounded k n i hi
    have hst0 := hS.steps_le; dsimp only [stepStepCap] at hst0
    have hst : gStarStepCount hS.proof ≤ 4 ^ k * (26 * k + 100) + 12 := by omega
    exact Nat.le_trans (gStarSize_le_steps_mul hS.proof (by have := hS.maxSeq_le; omega))
      (Nat.mul_le_mul_right W hst)
  have hAssoc : (4 ^ k * (26 * k + 100) + 12) * W = (4 ^ k * (26 * k + 100) + 12) *
      (24 * k * 4 ^ k + 52 * 4 ^ k + 28 * 2 ^ k + 30 * k + 65) * (n + 2) :=
    (Nat.mul_assoc _ _ (n + 2)).symm
  rw [← hAssoc]; exact ⟨hBaseSz, hTermSz, hStepSz⟩

private theorem giKCNF_size_arith (k n szP szChain szCNF szBase szTerm : Nat)
    (hSeq : szCNF ≤ (n + 2) * (24 * k * 4 ^ k + 52 * 4 ^ k) + 1)
    (hBase : szBase ≤ (4 ^ k * (26 * k + 100) + 12) *
      (24 * k * 4 ^ k + 52 * 4 ^ k + 28 * 2 ^ k + 30 * k + 65) * (n + 2))
    (hTerm : szTerm ≤ (4 ^ k * (26 * k + 100) + 12) *
      (24 * k * 4 ^ k + 52 * 4 ^ k + 28 * 2 ^ k + 30 * k + 65) * (n + 2))
    (hChainSz : szChain ≤ szBase + (n + 1) * ((4 ^ k * (26 * k + 100) + 12) *
      (24 * k * 4 ^ k + 52 * 4 ^ k + 28 * 2 ^ k + 30 * k + 65) * (n + 2) +
      3 * szCNF + 5 * (7 * 2 ^ k + k)))
    (hSzP : szP ≤ szCNF + szChain + szTerm) :
    szP ≤ giKRefuteCoeff k * (n + 2) ^ 2 := by
  let C1 := (4 ^ k * (26 * k + 100) + 12) *
    (24 * k * 4 ^ k + 52 * 4 ^ k + 28 * 2 ^ k + 30 * k + 65)
  let StepB := C1 * (n + 2)
  let Extra := 24 * k * 4 ^ k + 52 * 4 ^ k + 7 * 2 ^ k + k + 2
  have hhn : 1 ≤ n + 2 := by omega
  have hCoeff : 2 * C1 + 4 * Extra = giKRefuteCoeff k := by
    dsimp only [C1, Extra, giKRefuteCoeff]; rw [Nat.mul_assoc 2]
  have hExtraLe : 3 * szCNF + 5 * (7 * 2 ^ k + k) ≤ 4 * Extra * (n + 2) := by
    have hmul := Nat.mul_le_mul_right (5 * (7 * 2 ^ k + k)) hhn; rw [Nat.one_mul] at hmul
    have hk4 : k ≤ k * 4 ^ k := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (Nat.one_le_pow k 4 (by decide))
    have hkm : k ≤ 24 * k * 4 ^ k := by
      have := Nat.mul_le_mul_right (k * 4 ^ k) (by decide : 1 ≤ 24)
      rw [Nat.one_mul, ← Nat.mul_assoc] at this; exact Nat.le_trans hk4 this
    have h7 : 7 * 2 ^ k ≤ 52 * 4 ^ k :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide : 2 ≤ 4) k)
    have hcoeff : 3 * (24 * k * 4 ^ k + 52 * 4 ^ k) + 5 * (7 * 2 ^ k + k) + 3 ≤ 4 * Extra := by
      dsimp only [Extra]
      rw [show 5 * (7 * 2 ^ k + k) = 35 * 2 ^ k + 5 * k by rw [Nat.mul_add, ← Nat.mul_assoc],
        Nat.mul_add 3, Nat.mul_add 4, Nat.mul_add 4, Nat.mul_add 4, Nat.mul_add 4]; omega
    have hs : (n + 2) * (3 * (24 * k * 4 ^ k + 52 * 4 ^ k)) + 3 + (n + 2) * (5 * (7 * 2 ^ k + k)) ≤
        (n + 2) * (3 * (24 * k * 4 ^ k + 52 * 4 ^ k) + 5 * (7 * 2 ^ k + k) + 3) := by
      rw [Nat.mul_add (n + 2), Nat.mul_add (n + 2)]; omega
    have hsum := Nat.le_trans hs (Nat.mul_le_mul_left (n + 2) hcoeff)
    have ha1 : 3 * ((n + 2) * (24 * k * 4 ^ k + 52 * 4 ^ k) + 1) =
        (n + 2) * (3 * (24 * k * 4 ^ k + 52 * 4 ^ k)) + 3 := by
      rw [Nat.mul_add 3 _ 1, Nat.mul_one, Nat.mul_left_comm 3 (n + 2)]
    rw [Nat.mul_comm (n + 2) (4 * Extra), ← ha1] at hsum
    exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 3 hSeq) hmul) hsum
  have hStepB2 : (n + 2) * StepB = C1 * (n + 2) ^ 2 := by
    dsimp only [StepB]; rw [Nat.pow_two, Nat.mul_left_comm]
  have hL1 : szCNF ≤ Extra * (n + 2) := by
    have ha := Nat.le_trans hSeq (Nat.add_le_add_left hhn _)
    rw [Nat.mul_comm (n + 2), ← Nat.succ_mul] at ha
    dsimp only [Extra]; exact Nat.le_trans ha (Nat.mul_le_mul_right (n + 2) (by omega))
  have hStepPart : StepB + (n + 1) * StepB + StepB ≤ 2 * C1 * (n + 2) ^ 2 := by
    rw [Nat.add_comm StepB ((n + 1) * StepB), ← Nat.succ_mul, ← Nat.succ_mul]
    calc (n + 3) * StepB ≤ 2 * (n + 2) * StepB := Nat.mul_le_mul_right StepB (by omega)
      _ = 2 * (C1 * (n + 2) ^ 2) := by rw [Nat.mul_assoc 2, hStepB2]
      _ = 2 * C1 * (n + 2) ^ 2 := (Nat.mul_assoc 2 C1 _).symm
  have hExtraPart : szCNF + (n + 1) * (4 * Extra * (n + 2)) ≤ 4 * Extra * (n + 2) ^ 2 := by
    rw [show (n + 1) * (4 * Extra * (n + 2)) = 4 * (n + 1) * (Extra * (n + 2)) by
      rw [Nat.mul_assoc 4 Extra, ← Nat.mul_assoc (n + 1) 4, Nat.mul_comm (n + 1) 4]]
    have h1 := Nat.add_le_add_right hL1 (4 * (n + 1) * (Extra * (n + 2)))
    have h2 : Extra * (n + 2) + 4 * (n + 1) * (Extra * (n + 2)) =
        (1 + 4 * (n + 1)) * (Extra * (n + 2)) := by
      rw [Nat.add_mul 1 (4 * (n + 1)) (Extra * (n + 2)), Nat.one_mul]
    rw [h2] at h1
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 1 + 4 * (n + 1) ≤ 4 * (n + 2)))
      (Nat.le_of_eq (by
        rw [Nat.pow_two, Nat.mul_assoc 4 (n + 2), Nat.mul_left_comm (n + 2) Extra, ← Nat.mul_assoc 4 Extra])))
  have hmn := Nat.mul_le_mul_left (n + 1) (Nat.add_le_add_left hExtraLe StepB)
  rw [← Nat.add_assoc StepB (3 * szCNF) _] at hmn
  have hp1 := Nat.le_trans hSzP (Nat.add_le_add (Nat.add_le_add_left
    (Nat.le_trans hChainSz (Nat.add_le_add hBase hmn)) szCNF) hTerm)
  have hDist : szCNF + (StepB + (n + 1) * (StepB + 4 * Extra * (n + 2))) + StepB =
      (StepB + (n + 1) * StepB + StepB) + (szCNF + (n + 1) * (4 * Extra * (n + 2))) := by
    rw [Nat.mul_add (n + 1) StepB]; omega
  rw [hDist] at hp1; rw [← hCoeff, Nat.add_mul]
  exact Nat.le_trans hp1 (Nat.add_le_add hStepPart hExtraPart)

/-- **Polynomial-Size Tree-Like `G_k^*` Refutations of `giKCNF k n` (`giKCNF_poly_gStar`):**
For every fixed alternation depth `k : Nat` and horizon `n : Nat`, `giKCNFQ k n` admits a
tree-like `GStarProof k` refutation of quadratic size `≤ giKRefuteCoeff k * (n + 2) ^ 2`. -/
theorem giKCNF_poly_gStar (k n : Nat) :
    ∃ p : GStarProof k (giKCNFQ k n) [],
      gStarSize p ≤ giKRefuteCoeff k * (n + 2) ^ 2 := by
  let hChain := gStarCutChain (i := k) (Γ := giKCNFQ k n) (Δ := ([] : List QForm))
    (fun j => giKWinQForm k n j) (n + 1)
    (fun j _ => isSigmaQ_giKWinQForm k n j)
    (giKBaseProof k n)
    (fun j hj => giKStepProof k n j (Nat.le_of_lt_succ hj))
  let p : GStarProof k (giKCNFQ k n) [] :=
    .cut (giKWinQForm k n (n + 1)) (isSigmaQ_giKWinQForm k n (n + 1)) hChain (giKTermProof k n)
  refine ⟨p, ?_⟩
  have hP := giKPieces_size_le k n
  have hChainSz := gStarCutChain_size (i := k) (Γ := giKCNFQ k n) (Δ := ([] : List QForm))
    (fun j => giKWinQForm k n j) (n + 1)
    ((4 ^ k * (26 * k + 100) + 12) *
      (24 * k * 4 ^ k + 52 * 4 ^ k + 28 * 2 ^ k + 30 * k + 65) * (n + 2))
    (7 * 2 ^ k + k)
    (fun j _ => isSigmaQ_giKWinQForm k n j)
    (fun j _ => qSize_giKWinQForm_le k n j)
    (giKBaseProof k n)
    (fun j hj => giKStepProof k n j (Nat.le_of_lt_succ hj))
    (fun j hj => hP.2.2 j (Nat.le_of_lt_succ hj))
  have hSeq := seqSize_giKCNFQ_le k n
  have hSzP : gStarSize p ≤ seqSize (giKCNFQ k n) [] + gStarSize hChain + gStarSize (giKTermProof k n) := by
    dsimp only [p, gStarSize]
    exact Nat.le_of_eq (Nat.add_assoc _ _ _).symm
  exact giKCNF_size_arith k n (gStarSize p) (gStarSize hChain) (seqSize (giKCNFQ k n) [])
    (gStarSize (giKBaseProof k n)) (gStarSize (giKTermProof k n))
    hSeq hP.1 hP.2.1 hChainSz hSzP

/-! ### Section 2D: DAG `G_k`, Tree-Like `G_{k+1}^*`, Full `G`, and Rank-`k` Binary-Doubling `Π^q_k-IND` -/

private theorem isSigOrPi_of_sig_k {k : Nat} {φ : QForm} (h : IsSigmaQ k φ = true) :
    isSigOrPi k φ = true := by simp only [isSigOrPi, h, Bool.true_or]

private theorem isSigOrPi_of_pi_k {k : Nat} {φ : QForm} (h : IsPiQ k φ = true) :
    isSigOrPi k φ = true := by simp only [isSigOrPi, h, Bool.or_true]

private theorem isPiQ_to_isSigmaQ_neg {k : Nat} {D : QForm} (hD : IsPiQ k D = true) :
    IsSigmaQ k (.neg D) = true := by rw [isSigmaQ_neg]; exact hD

private theorem allSigOrPi_singleton_k {k : Nat} {A : QForm} (hA : isSigOrPi k A = true) :
    allSigOrPi k [A] = true := by simp only [allSigOrPi_cons, hA]; rfl

private theorem allSigOrPi_pair_k {k : Nat} {A B : QForm}
    (hA : isSigOrPi k A = true) (hB : isSigOrPi k B = true) :
    allSigOrPi k [A, B] = true := by simp only [allSigOrPi_cons, hA, hB]; rfl

/-- **Polynomial-Size DAG `G_k` Refutations of `giKCNF k n` (`giKCNF_poly_gDag`):**
Compiles `giKCNF_poly_gStar` into a DAG `G_k` refutation of exact size
`≤ giKRefuteCoeff k * (n + 2) ^ 2`. -/
theorem giKCNF_poly_gDag (k n : Nat) :
    ∃ p : GDAGProof k (giKCNFQ k n) [], gDagSize p ≤ giKRefuteCoeff k * (n + 2) ^ 2 := by
  obtain ⟨s, hs⟩ := giKCNF_poly_gStar k n
  exact ⟨gStarToGDag s (giKCNFQ_allSigOrPi k n) rfl,
    by rw [(gStar_to_gDag_size s (giKCNFQ_allSigOrPi k n) rfl).1]; exact hs⟩

/-- **Polynomial-Size Tree-Like `G_{k+1}^*` Refutations of `giKCNF k n` (`giKCNF_poly_next_gStar`):**
Lifts `giKCNF_poly_gDag` via `gDagToNextGStar` (`G_k ≤_p G_{k+1}^*`) into a polynomial-size
tree-like `GStarProof (k + 1)` refutation. -/
theorem giKCNF_poly_next_gStar (k n : Nat) :
    ∃ p : GStarProof (k + 1) (giKCNFQ k n) [],
      gStarSize p ≤ 17300 * (giKRefuteCoeff k * (n + 2) ^ 2 + 1) ^ 4 := by
  obtain ⟨d, hd⟩ := giKCNF_poly_gDag k n
  exact ⟨gDagToNextGStar d, Nat.le_trans (gDag_to_next_gStar_size d)
    (Nat.mul_le_mul_left 17300 (Nat.pow_le_pow_left (Nat.add_le_add_right hd 1) 4))⟩

/-- **Polynomial-Size Full `G` Refutations of `giKCNF k n` (`giKCNF_poly_fullG`):**
Lifts `giKCNF_poly_gDag` via `gDagToFullG` (`G_k ≤_p G`) into full quantified Frege `G`. -/
theorem giKCNF_poly_fullG (k n : Nat) :
    ∃ p : FullGProof (giKCNFQ k n) [], gDagSize p ≤ giKRefuteCoeff k * (n + 2) ^ 2 := by
  obtain ⟨d, hd⟩ := giKCNF_poly_gDag k n
  exact ⟨gDagToFullG d, by simpa only [gDag_to_fullG] using hd⟩

private theorem allSigOrPi_nil_k (k : Nat) : allSigOrPi k [] = true := rfl

/-- Derived `Π^q_k`-cut in DAG `GDAGProof k`: cuts any `Π^q_k` formula `D` in 4 DAG lines by
negating to `Σ^q_k` (`¬D`), preserving DAG sharing with zero subproof duplication. -/
def gDagPiKCut {k : Nat} {D E : QForm} (hD : IsPiQ k D = true) (hE : isSigOrPi k E = true)
    (p₁ : GDAGProof k [] [D]) (p₂ : GDAGProof k [D] [E]) :
    GDAGProof k [] [E] := by
  have hNegD := isPiQ_to_isSigmaQ_neg hD
  have h1 := allSigOrPi_singleton_k (isSigOrPi_of_sig_k hNegD)
  have h2 := allSigOrPi_singleton_k hE
  have h12 := allSigOrPi_pair_k (isSigOrPi_of_sig_k hNegD) hE
  let p₁a : GDAGProof k [.neg D] [] :=
    gDagAppendUnary [.neg D] [] h1 (allSigOrPi_nil_k k) p₁ (fun idx => .negL idx D) fun _ hlt hs => by
      simp only [GDAGLine.isValid, lineFormulasAllowed, h1, allSigOrPi_nil_k, List.length_map, hlt,
        hs, decide_true, Bool.and_self]
  let p₁b : GDAGProof k [.neg D] [E] :=
    gDagAppendUnary [.neg D] [E] h1 h2 p₁a (fun idx => .weakenR idx E) fun _ hlt hs => by
      simp only [GDAGLine.isValid, lineFormulasAllowed, h1, h2, List.length_map, hlt, hs,
        decide_true, Bool.and_self]
  let p₂a : GDAGProof k [] [.neg D, E] :=
    gDagAppendUnary [] [.neg D, E] (allSigOrPi_nil_k k) h12 p₂ (fun idx => .negR idx D)
      fun _ hlt hs => by
        simp only [GDAGLine.isValid, lineFormulasAllowed, allSigOrPi_nil_k, h12, List.length_map,
          hlt, hs, decide_true, Bool.and_self]
  exact gDagAppendBinary [] [E] (allSigOrPi_nil_k k) h2 p₂a p₁b (fun i1 i2 => .cut i1 i2 (.neg D))
    fun i1 i2 hlt1 hlt2 hs1 hs2 => by
      have hlen1 : i1 < (p₂a.lines.map (fun x => (x.lhs, x.rhs)) ++
          (p₁b.lines.map (shiftLineIndices p₂a.lines.length)).map
            (fun x => (x.lhs, x.rhs))).length := by
        simp only [List.length_append, List.length_map]; omega
      have hlen2 : p₂a.lines.length + i2 < (p₂a.lines.map (fun x => (x.lhs, x.rhs)) ++
          (p₁b.lines.map (shiftLineIndices p₂a.lines.length)).map
            (fun x => (x.lhs, x.rhs))).length := by
        simp only [List.length_append, List.length_map]; omega
      simp only [GDAGLine.isValid, lineFormulasAllowed, cutFormulaAllowed, allSigOrPi_nil_k, h2,
        hlen1, hlen2, hs1, hs2, hNegD, decide_true, Bool.and_self]

/-- Exact linear `gDagSize` bound for `gDagPiKCut` (zero duplication of `p₁` or `p₂`). -/
theorem gDagPiKCut_size {k : Nat} {D E : QForm} (hD : IsPiQ k D = true) (hE : isSigOrPi k E = true)
    (p₁ : GDAGProof k [] [D]) (p₂ : GDAGProof k [D] [E]) :
    gDagSize (gDagPiKCut hD hE p₁ p₂) =
      gDagSize p₁ + gDagSize p₂ + 3 * qSize D + 3 * qSize E + 7 := by
  dsimp only [gDagPiKCut]
  rw [(gDagAppendBinary_size ..).1, (gDagAppendUnary_size ..).1,
    (gDagAppendUnary_size ..).1, (gDagAppendUnary_size ..).1]
  simp only [seqSize, qListSize, qSize]; omega

/-- **Rank-`k` Binary-Doubling `Π^q_k-IND` in DAG `G_k` (`gk_piKq_binary_ind`, `[propext, Quot.sound]`):**
Compiles `n` binary-doubling steps `D j ⊢ D (j + 1)` of `Π^q_k` formulas (representing `∀x, Φ(x) → Φ(x + 2^j)`
over `k`-turn games up to horizon `2^n`) into a DAG `G_k` proof of `⊢ D n` in linear `O(n · (B + M))` size. -/
def gk_piKq_binary_ind (k : Nat) (D : Nat → QForm) (n : Nat)
    (hPi : ∀ j ≤ n, IsPiQ k (D j) = true)
    (dBase : GDAGProof k [] [D 0])
    (dDoub : ∀ j < n, GDAGProof k [D j] [D (j + 1)]) :
    GDAGProof k [] [D n] :=
  match n with
  | 0 => dBase
  | j + 1 =>
      let prev := gk_piKq_binary_ind k D j (fun m hm => hPi m (by omega)) dBase
        (fun m hm => dDoub m (by omega))
      gDagPiKCut (hPi j (by omega)) (isSigOrPi_of_pi_k (hPi (j + 1) (Nat.le_refl _)))
        prev (dDoub j (Nat.lt_succ_self j))

/-- Linear `gDagSize` bound for `gk_piKq_binary_ind`. -/
theorem gk_piKq_binary_ind_size (k : Nat) (D : Nat → QForm) (n B M : Nat)
    (hPi : ∀ j ≤ n, IsPiQ k (D j) = true) (hM : ∀ j ≤ n, qSize (D j) ≤ M)
    (dBase : GDAGProof k [] [D 0]) (dDoub : ∀ j < n, GDAGProof k [D j] [D (j + 1)])
    (hB : ∀ j (hj : j < n), gDagSize (dDoub j hj) ≤ B) :
    gDagSize (gk_piKq_binary_ind k D n hPi dBase dDoub) ≤
      gDagSize dBase + n * (B + 6 * M + 7) := by
  induction n with
  | zero => simp only [gk_piKq_binary_ind, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
  | succ j ih =>
      have hih := ih (fun m hm => hPi m (by omega)) (fun m hm => hM m (by omega))
        (fun m hm => dDoub m (by omega)) (fun m hm => hB m (by omega))
      have hbj := hB j (Nat.lt_succ_self j)
      have hMj := hM j (by omega); have hMj1 := hM (j + 1) (Nat.le_refl _)
      simp only [gk_piKq_binary_ind, gDagPiKCut_size, Nat.add_mul, Nat.one_mul]; omega

/-- **Rank-`k` Binary-Doubling `Π^q_k-IND` in Tree-Like `G_{k+1}^*` (`gkSuccStar_piKq_binary_ind`):**
Lifts `gk_piKq_binary_ind` via `gDagToNextGStar` into a polynomial-size tree-like `GStarProof (k + 1)`
derivation of `⊢ D n` (`≤ 17300 * (|base| + n · (B + 6M + 7) + 1)^4`). -/
theorem gkSuccStar_piKq_binary_ind (k : Nat) (D : Nat → QForm) (n B M : Nat)
    (hPi : ∀ j ≤ n, IsPiQ k (D j) = true) (hM : ∀ j ≤ n, qSize (D j) ≤ M)
    (dBase : GDAGProof k [] [D 0]) (dDoub : ∀ j < n, GDAGProof k [D j] [D (j + 1)])
    (hB : ∀ j (hj : j < n), gDagSize (dDoub j hj) ≤ B) :
    ∃ p : GStarProof (k + 1) [] [D n],
      gStarSize p ≤ 17300 * (gDagSize dBase + n * (B + 6 * M + 7) + 1) ^ 4 := by
  let gk := gk_piKq_binary_ind k D n hPi dBase dDoub
  have h1 := gk_piKq_binary_ind_size k D n B M hPi hM dBase dDoub hB
  exact ⟨gDagToNextGStar gk, Nat.le_trans (gDag_to_next_gStar_size gk)
    (Nat.mul_le_mul_left 17300 (Nat.pow_le_pow_left (Nat.add_le_add_right h1 1) 4))⟩

/-! ## Section 3: Relativized `PV₁(α)` Chain & Unconditional All-`k` Black-Box Separations -/

/-- **Relativized Bounded-Arithmetic & `GI_1 ≡ PLS ≤ CPLS ≤ GI_2` Bridge
(`relativized_pv1_fp_pls_gi1_cpls_gi2_bridge`):**
Unites the polynomial-time many-one equivalences `GI_1 ≡_m PLS` (`gi1_manyOneEquiv_pls`) and
`CPLS ≤_m GI_2` (`cpls_reduces_to_gi2`) with the relativized separations
`FP^O ⊊ PLS^O ⊊ CPLS^O`, `T¹₂(α) ⊊ T²₂(α)`, and the KST collapse bridge. -/
theorem relativized_pv1_fp_pls_gi1_cpls_gi2_bridge :
    (∀ {ctx : Nat},
      (∀ I : PV1GIKInstance 1 ctx,
        Nonempty (PNP.TFNPBoundedArithLattice.ManyOneReduces I.toSearchProblem
          (PNP.TFNPBoundedArithLattice.plsToSearchProblem (gi1ToPLS I)))) ∧
      (∀ P : PNP.KPTStudentTeacherAndT12PLS.PV1PLSInstance ctx,
        Nonempty (PNP.TFNPBoundedArithLattice.ManyOneReduces
          (PNP.TFNPBoundedArithLattice.plsToSearchProblem P)
          (plsToGI1 P).toSearchProblem))) ∧
    (∀ {ctx : Nat} (C : PNP.ColoredPLSAndT22Core.PV1CPLSInstance ctx),
      Nonempty (PNP.TFNPBoundedArithLattice.ManyOneReduces C.toSearchProblem
        (cplsToGI2 C).toSearchProblem)) ∧
    ((∃ P : PNP.RelativizedT12PLSWitnessing.RelPV1PLSInstance 1,
        ∀ (α : PNP.RelativizedBoundedArithmetic.Oracle) (N s : Nat),
          P.IsLocalOpt α (fun _ => N) s →
          PNP.RelativizedT12VsT22Separation.RelIterSolution α N
            (P.evalProj α (fun _ => N) s)) ∧
      (∀ w : PNP.RelativizedBoundedArithmetic.RelPV1Func 1,
        ∃ (α : PNP.RelativizedBoundedArithmetic.Oracle) (N : Nat),
          ¬ PNP.RelativizedT12VsT22Separation.RelIterSolution α N
            (PNP.RelativizedBoundedArithmetic.evalRelPV1 α w (fun _ => N)))) ∧
    (Nonempty (PNP.RelativizedS22AndT22Calculi.RelT22AlphaProof 1 []
        [PNP.RelativizedS22AndT22Calculi.relCplsForm]) ∧
      (∀ P : PNP.RelativizedT12PLSWitnessing.RelPV1PLSInstance 1,
        ∃ (α : PNP.RelativizedBoundedArithmetic.Oracle) (N s : Nat),
          P.IsLocalOpt α (fun _ => N) s ∧
          ¬ PNP.RelativizedS22AndT22Calculi.RelCplsSolution α N
            (P.evalProj α (fun _ => N) s)) ∧
      ¬ Nonempty (PNP.RelativizedBoundedArithmetic.T12AlphaProof 1 []
        [PNP.RelativizedS22AndT22Calculi.relCplsForm])) :=
  ⟨fun {ctx} =>
     ⟨fun I => ⟨(gi1_manyOneEquiv_pls (ctx := ctx)).1 I⟩,
      fun P => ⟨(gi1_manyOneEquiv_pls (ctx := ctx)).2 P⟩⟩,
   fun C => ⟨cpls_reduces_to_gi2 C⟩,
   PNP.RelativizedT12VsT22Separation.relativized_tfnp_fp_pls_cpls_strict_chain.2.1,
   PNP.RelativizedT12VsT22Separation.relativized_tfnp_fp_pls_cpls_strict_chain.2.2⟩

/-- Adaptive `k`-turn subgame-slice oracle decision tree `GIMOracleAlg D N q`: at each of at
most `q` adaptive steps, queries an arbitrary `1`-coordinate-pinned `(D - 1)`-dimensional slice
`u r = v` of the `D`-turn payoff table `O : (Fin D → Fin N) → Bool`. -/
inductive GIMOracleAlg (D N : Nat) : Nat → Type
  | done (out : Bool) (q : Nat) : GIMOracleAlg D N q
  | querySlice (r : Fin D) (v : Fin N) {q : Nat}
      (cont : ((Fin D → Fin N) → Bool) → GIMOracleAlg D N q) : GIMOracleAlg D N (q + 1)

/-- Execute a `GIMOracleAlg D N q` tree against leaf oracle `O : (Fin D → Fin N) → Bool`. -/
def GIMOracleAlg.run {D N : Nat} (O : (Fin D → Fin N) → Bool) :
    {q : Nat} → GIMOracleAlg D N q → Bool
  | _, .done out _ => out
  | _, .querySlice r v cont =>
      (cont (fun u => if decide (u r = v) then O u else false)).run O

/-- Lift a finite `(Fin D → Fin N)` payoff oracle to a `KTurnGame D` payoff over `Fin D → Nat`. -/
def liftFinOracle {D N : Nat} (hN : 0 < N) (O : (Fin D → Fin N) → Bool) (u : Fin D → Nat) : Bool :=
  O (fun i => ⟨u i % N, Nat.mod_lt _ hN⟩)

/-- Canonical `D`-turn alternating `N`-branching game `altGame D N hN O : KTurnGame D`. -/
def altGame (D N : Nat) (hN : 0 < N) (O : (Fin D → Fin N) → Bool) : KTurnGame D where
  b := N - 1
  payoff := liftFinOracle hN O

private def firstHit {D N : Nat} (hist : List (Fin D × Fin N)) (u : Fin D → Fin N) :
    Option (Fin D) :=
  (hist.find? (fun p => decide (u p.1 = p.2))).map Prod.fst

private def histOracle {D N : Nat} (defaultVal : Bool) (hist : List (Fin D × Fin N))
    (u : Fin D → Fin N) : Bool :=
  match firstHit hist u with
  | some r => decide (r.val % 2 ≠ 0)
  | none => defaultVal

private def GIMOracleAlg.traceHist {D N : Nat} :
    {q : Nat} → GIMOracleAlg D N q → List (Fin D × Fin N) → Bool × List (Fin D × Fin N)
  | _, .done out _, hist => (out, hist)
  | _, .querySlice r v cont, hist =>
      let hist' := hist ++ [(r, v)]
      (cont (fun u => if decide (u r = v) then histOracle false hist' u else false)).traceHist hist'

private theorem firstHit_append_of_isSome {D N : Nat} :
    ∀ (h₁ h₂ : List (Fin D × Fin N)) (u : Fin D → Fin N),
      (firstHit h₁ u).isSome = true → firstHit (h₁ ++ h₂) u = firstHit h₁ u
  | [], _, _, hs => by simp [firstHit] at hs
  | (r, v) :: rest, h₂, u, hs => by
      by_cases h : u r = v
      · simp only [firstHit, List.cons_append, List.find?, decide_eq_true h]
      · dsimp only [firstHit, List.cons_append, List.find?] at hs ⊢
        rw [decide_eq_false h] at hs ⊢
        exact firstHit_append_of_isSome rest h₂ u hs

private theorem firstHit_mem_isSome {D N : Nat} :
    ∀ (h : List (Fin D × Fin N)) (u : Fin D → Fin N) {r : Fin D} {v : Fin N},
      (r, v) ∈ h → u r = v → (firstHit h u).isSome = true
  | [], _, _, _, hm, _ => False.elim (List.not_mem_nil hm)
  | (r', v') :: rest, u, r, v, hm, heq => by
      dsimp only [firstHit, List.find?]
      cases h : decide (u r' = v') with
      | true => rfl
      | false =>
          rcases List.mem_cons.mp hm with h1 | h2
          · injection h1 with hr hv; subst hr; subst hv
            rw [decide_eq_true heq] at h; cases h
          · exact firstHit_mem_isSome rest u h2 heq

private theorem firstHit_some_mem {D N : Nat} :
    ∀ (h : List (Fin D × Fin N)) (u : Fin D → Fin N) {r : Fin D},
      firstHit h u = some r → ∃ v : Fin N, (r, v) ∈ h ∧ u r = v
  | [], _, _, hs => by simp [firstHit] at hs
  | (r', v') :: rest, u, r, hs => by
      dsimp only [firstHit, List.find?] at hs
      cases h : decide (u r' = v') with
      | true =>
          simp only [h, Option.map_some, Option.some.injEq] at hs; subst hs
          exact ⟨v', List.mem_cons_self, of_decide_eq_true h⟩
      | false =>
          simp only [h] at hs
          obtain ⟨v, hm, heq⟩ := firstHit_some_mem rest u hs
          exact ⟨v, List.mem_cons_of_mem _ hm, heq⟩

private theorem traceHist_spec {D N : Nat} :
    ∀ (q : Nat) (a : GIMOracleAlg D N q) (hist : List (Fin D × Fin N)),
      (∃ extra, (GIMOracleAlg.traceHist a hist).2 = hist ++ extra ∧ extra.length ≤ q) ∧
      ∀ (dVal : Bool) (extra2 : List (Fin D × Fin N)),
        a.run (histOracle dVal ((GIMOracleAlg.traceHist a hist).2 ++ extra2)) =
          (GIMOracleAlg.traceHist a hist).1
  | _, .done out _, hist => ⟨⟨[], by simp [GIMOracleAlg.traceHist]⟩, fun _ _ => rfl⟩
  | q' + 1, .querySlice r v cont, hist => by
      let hist' := hist ++ [(r, v)]
      let sliceFn : (Fin D → Fin N) → Bool :=
        fun u => if decide (u r = v) then histOracle false hist' u else false
      let ih := traceHist_spec q' (cont sliceFn) hist'
      rcases ih.1 with ⟨extra1, hEq1, hLen1⟩
      refine ⟨⟨(r, v) :: extra1, by simp only [GIMOracleAlg.traceHist]; rw [hEq1]; simp [hist'],
        by simp; omega⟩, fun dVal extra2 => ?_⟩
      simp only [GIMOracleAlg.traceHist, GIMOracleAlg.run]
      have hSlice :
          (fun u => if decide (u r = v) then
            histOracle dVal ((GIMOracleAlg.traceHist (cont sliceFn) hist').2 ++ extra2) u
            else false) = sliceFn := by
        funext u
        cases h : decide (u r = v) with
        | true =>
            have hmem : (r, v) ∈ hist' := List.mem_append_right _ List.mem_cons_self
            have hsome := firstHit_mem_isSome hist' u hmem (of_decide_eq_true h)
            have hfh := firstHit_append_of_isSome hist' (extra1 ++ extra2) u hsome
            rw [hEq1, List.append_assoc]
            dsimp only [sliceFn, histOracle]
            simp only [h, ite_true]; rw [hfh]
            cases h1 : firstHit hist' u with
            | none => rw [h1] at hsome; cases hsome
            | some _ => rfl
        | false => simp [sliceFn, h]
      rw [hSlice]; exact ih.2 dVal extra2

private theorem exists_unvisited_fin {D N : Nat} (hist : List (Fin D × Fin N))
    (hLen : hist.length < N) : ∃ c : Fin N, ∀ p ∈ hist, p.2 ≠ c :=
  let rec noSub : ∀ (xs ys : List (Fin N)), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
    | [], _, _, _ => Nat.zero_le _
    | x :: xs, ys, hnd, hsub => by
        have hnd' := List.nodup_cons.mp hnd
        have hx : x ∈ ys := hsub x List.mem_cons_self
        have hih := noSub xs (ys.erase x) hnd'.2 fun y hy =>
          (List.mem_erase_of_ne (by intro he; subst he; exact hnd'.1 hy)).mpr
            (hsub y (List.mem_cons_of_mem _ hy))
        rw [List.length_erase_of_mem hx] at hih
        have hp : 0 < ys.length := List.length_pos_of_mem hx
        simp only [List.length_cons]; omega
  by
    by_contra hAll
    have hsub : ∀ c ∈ List.finRange N, c ∈ hist.map Prod.snd := by
      intro c _; by_contra hnc; exact hAll ⟨c, fun p hp heq => hnc (heq ▸ List.mem_map_of_mem hp)⟩
    have hle := noSub (List.finRange N) (hist.map Prod.snd) (List.nodup_finRange N) hsub
    simp only [List.length_finRange, List.length_map] at hle; omega

private theorem zermeloValAux_eq_of_c {N : Nat} (hN : 0 < N) (c : Fin N) (target : Bool) :
    ∀ {d : Nat} (wt : Bool) (pay : (Fin d → Nat) → Bool),
      (∀ u : Fin d → Nat,
        (∀ i : Fin d, (decide (i.val % 2 = 0) == (wt == target)) = true → u i % N = c.val) →
        pay u = target) →
      zermeloValAux wt (N - 1) pay = target
  | 0, _, pay, hp => hp Fin.elim0 (fun i => False.elim (Nat.not_lt_zero _ i.isLt))
  | d + 1, wt, pay, hp => by
      have hstep := fun (x : Nat) (hx : (wt == target) = true → x % N = c.val) =>
        zermeloValAux_eq_of_c hN c target (!wt) (fun rest => pay (Fin.cases x rest))
          fun rest hrest => hp (Fin.cases x rest) fun i hi => by
            cases i using Fin.cases with
            | zero => exact hx (by simpa using hi)
            | succ j =>
                apply hrest j
                rcases Nat.mod_two_eq_zero_or_one j.val with hm | hm <;>
                  cases wt <;> cases target <;> simp [hm, Nat.add_mod] at hi ⊢
      have hmem : c.val ∈ List.range (N - 1 + 1) := List.mem_range.mpr (by omega)
      cases wt <;> cases target <;> dsimp only [zermeloValAux]
      · cases h : (List.range (N - 1 + 1)).all
            (fun x => zermeloValAux true (N - 1) (fun rest => pay (Fin.cases x rest))) with
        | false => rfl
        | true =>
            have hall := List.all_eq_true.mp h c.val hmem
            have hs := hstep c.val (fun _ => Nat.mod_eq_of_lt c.isLt)
            rw [Bool.not_false] at hs; rw [hs] at hall; cases hall
      · exact List.all_eq_true.mpr fun x _ => hstep x (fun h => by cases h)
      · exact List.any_eq_false.mpr fun x _ ht => by
          have hs := hstep x (fun h => by cases h)
          rw [Bool.not_true] at hs; rw [hs] at ht; cases ht
      · exact List.any_eq_true.mpr ⟨c.val, hmem, hstep c.val (fun _ => Nat.mod_eq_of_lt c.isLt)⟩

/-- **Unconditional All-`k` Black-Box Hierarchy `GI_k^O ⊊ GI_{k+1}^O` (`giK_strictly_below_succ_oracle`):**
For every `k : Nat`, `N > 0`, and slice-query budget `q < N`:
1. **(Upper Bound in `GI_{k+1}^O`):** Every `(k + 1)`-turn oracle game `altGame (k + 1) N hN O` admits
   an explicit deterministic Zermelo winning strategy via `kTurnGame_zermelo_determinacy`.
2. **(Query Lower Bound against `GIMOracleAlg`):** No `GIMOracleAlg (k + 1) N q` making `q < N`
   adaptive `k`-dimensional slice queries can decide `(altGame (k + 1) N hN O).zermeloValue`: there
   exist `O_true, O_false` agreeing on every queried slice with opposite Zermelo winners. -/
theorem giK_strictly_below_succ_oracle (k N q : Nat) (hN : 0 < N) (hq : q < N) :
    (∀ O : (Fin (k + 1) → Fin N) → Bool,
      let G := altGame (k + 1) N hN O
      (G.zermeloValue = true →
        ∃ σ : CausalStrat (k + 1), StratBounded G.b σ ∧
          ∀ τ, StratBounded G.b τ → G.payoff (playStrategies σ τ) = true) ∧
      (G.zermeloValue = false →
        ∃ τ : CausalStrat (k + 1), StratBounded G.b τ ∧
          ∀ σ, StratBounded G.b σ → G.payoff (playStrategies σ τ) = false)) ∧
    (∀ 𝒜 : GIMOracleAlg (k + 1) N q,
      ∃ O_true O_false : (Fin (k + 1) → Fin N) → Bool,
        (altGame (k + 1) N hN O_true).zermeloValue = true ∧
        (altGame (k + 1) N hN O_false).zermeloValue = false ∧
        𝒜.run O_true = 𝒜.run O_false) := by
  refine ⟨fun O => let G := altGame (k + 1) N hN O; let hd := kTurnGame_zermelo_determinacy G
    ⟨fun h => ⟨G.optWhiteStrat, G.optWhiteStrat_bounded, hd.1 h⟩,
     fun h => ⟨G.optBlackStrat, G.optBlackStrat_bounded, hd.2.1 h⟩⟩, fun 𝒜 => ?_⟩
  have htr := traceHist_spec q 𝒜 []
  rcases htr.1 with ⟨histF, hEq, hLen⟩
  simp only [List.nil_append] at hEq hLen
  obtain ⟨c, hc⟩ := exists_unvisited_fin histF (Nat.lt_of_le_of_lt hLen hq)
  have hAlt : ∀ target : Bool, (altGame (k + 1) N hN (histOracle target histF)).zermeloValue = target := by
    intro target
    refine zermeloValAux_eq_of_c hN c target true _ fun u hu => ?_
    dsimp only [altGame, liftFinOracle, histOracle]
    cases hfh : firstHit histF (fun i => ⟨u i % N, Nat.mod_lt _ hN⟩) with
    | none => rfl
    | some r =>
        obtain ⟨v, hm, heqv⟩ := firstHit_some_mem histF _ hfh
        have hne : u r % N ≠ c.val := fun he =>
          hc (r, v) hm (Fin.ext ((congrArg Fin.val heqv).symm.trans he))
        cases target <;> by_cases h0 : r.val % 2 = 0
        · simp [h0]
        · exact False.elim (hne (hu r (by simp [h0])))
        · exact False.elim (hne (hu r (by simp [h0])))
        · simp [h0]
  have hrunT := htr.2 true []; have hrunF := htr.2 false []
  rw [hEq, List.append_nil] at hrunT hrunF
  exact ⟨histOracle true histF, histOracle false histF, hAlt true, hAlt false, by rw [hrunT, hrunF]⟩

/-- **Base Oracle Separation `GI_1^O ⊊ GI_2^O` (`gi1_strictly_below_gi2_query`):**
Unites the syntactic `PV₁(α)` separation (`CPLS ≤ GI_2` cannot be reduced to `PLS ≡ GI_1`)
with the `k = 1` alternating-slice query lower bound against `2`-turn `altGame 2 N`. -/
theorem gi1_strictly_below_gi2_query (N q : Nat) (hN : 0 < N) (hq : q < N) :
    (∀ P : PNP.RelativizedT12PLSWitnessing.RelPV1PLSInstance 1,
      ∃ (α : PNP.RelativizedBoundedArithmetic.Oracle) (N' s : Nat),
        P.IsLocalOpt α (fun _ => N') s ∧
        ¬ PNP.RelativizedS22AndT22Calculi.RelCplsSolution α N'
          (P.evalProj α (fun _ => N') s)) ∧
    (∀ 𝒜 : GIMOracleAlg 2 N q,
      ∃ O_true O_false : (Fin 2 → Fin N) → Bool,
        (altGame 2 N hN O_true).zermeloValue = true ∧
        (altGame 2 N hN O_false).zermeloValue = false ∧
        𝒜.run O_true = 𝒜.run O_false) :=
  ⟨PNP.RelativizedT12VsT22Separation.pls_cannot_reduce_cpls_blackbox,
   (giK_strictly_below_succ_oracle 1 N q hN hq).2⟩

/-- **Exponential `2^n` Query Separation (`giK_exponential_query_separation`):**
At input bit-width `n` (`N = 2^n`), every `GIMOracleAlg (k + 1) (2 ^ n) q` with `q < 2 ^ n` fails
on `altGame (k + 1) (2 ^ n)`, yielding an unconditional `2^n` black-box separation. -/
theorem giK_exponential_query_separation (k n q : Nat) (hq : q < 2 ^ n) :
    ∀ 𝒜 : GIMOracleAlg (k + 1) (2 ^ n) q,
      ∃ O_true O_false : (Fin (k + 1) → Fin (2 ^ n)) → Bool,
        (altGame (k + 1) (2 ^ n) (Nat.pow_pos (by decide)) O_true).zermeloValue = true ∧
        (altGame (k + 1) (2 ^ n) (Nat.pow_pos (by decide)) O_false).zermeloValue = false ∧
        𝒜.run O_true = 𝒜.run O_false :=
  (giK_strictly_below_succ_oracle k (2 ^ n) q (Nat.pow_pos (by decide)) hq).2

/-- **All-`k` Sub-`PSPACE` Separation `GI_k^O ⊊ PSPACE^O` (`giK_strictly_below_pspace_oracle`):**
Combines `giK_in_bm_fpspace` (`∀ k, GI_k ⊆ FPSPACE` / `InBM_PSPACE`) with the exponential
`2^n` lower bound against `k`-slice algorithms deciding `PSPACE`-computable `(k+1)`-turn games. -/
theorem giK_strictly_below_pspace_oracle :
    (∀ (k : Nat) {ctx : Nat} (I : PV1GIKInstance k ctx), InBM_FPSPACE_Search I.toSearchProblem) ∧
    (∀ (k : Nat) {ctx : Nat} (I : PV1GIKInstance k ctx),
      ∃ L : List Bool → Bool, InBM_PSPACE L ∧
        ∀ x : List Bool, ∃ sol : Nat,
          I.toSearchProblem.IsSolution (PNP.KPTStudentTeacherAndT12PLS.decodeNatVec x) sol ∧
          (PNP.WindowCollapseAndMetaComplexity.natToBits sol).headD false = L x) ∧
    (∀ (k n q : Nat), q < 2 ^ n →
      ∀ 𝒜 : GIMOracleAlg (k + 1) (2 ^ n) q,
        ∃ O_true O_false : (Fin (k + 1) → Fin (2 ^ n)) → Bool,
          (altGame (k + 1) (2 ^ n) (Nat.pow_pos (by decide)) O_true).zermeloValue = true ∧
          (altGame (k + 1) (2 ^ n) (Nat.pow_pos (by decide)) O_false).zermeloValue = false ∧
          𝒜.run O_true = 𝒜.run O_false) :=
  ⟨fun k {ctx} I => giK_in_bm_fpspace k I,
   fun k {ctx} I => giK_solutionBit_in_bm_pspace k I,
   fun k n q hq 𝒜 => giK_exponential_query_separation k n q hq 𝒜⟩

/-! ## Section 4: Unified Skelley–Thapen Hierarchy Bounds Synthesis -/

/-- **Unified Skelley–Thapen `GI_k` Propositional & Black-Box Synthesis
(`skelley_thapen_gi_hierarchy_bounds_synthesis`):**
Packages:
1. Unsatisfiability of `giKCNF k n` (`giKCNF_unsat`);
2. Polynomial-size refutations of `giKCNF k n` in `G_k^*`, `G_k`, `G_{k+1}^*`, and `G`;
3. General rank-`k` binary-doubling `Π^q_k-IND` in `G_k` and `G_{k+1}^*`;
4. Unconditional all-`k` black-box separations `GI_k^O ⊊ GI_{k+1}^O` and `GI_k^O ⊊ PSPACE^O`. -/
theorem skelley_thapen_gi_hierarchy_bounds_synthesis :
    (∀ (k n : Nat), (giKCNF k n).Unsatisfiable) ∧
    (∀ (k n : Nat),
      (∃ p : GStarProof k (giKCNFQ k n) [], gStarSize p ≤ giKRefuteCoeff k * (n + 2) ^ 2) ∧
      (∃ p : GDAGProof k (giKCNFQ k n) [], gDagSize p ≤ giKRefuteCoeff k * (n + 2) ^ 2) ∧
      (∃ p : GStarProof (k + 1) (giKCNFQ k n) [],
        gStarSize p ≤ 17300 * (giKRefuteCoeff k * (n + 2) ^ 2 + 1) ^ 4) ∧
      (∃ p : FullGProof (giKCNFQ k n) [], gDagSize p ≤ giKRefuteCoeff k * (n + 2) ^ 2)) ∧
    (∀ (k : Nat) (D : Nat → QForm) (n B M : Nat),
      (∀ j ≤ n, IsPiQ k (D j) = true) → (∀ j ≤ n, qSize (D j) ≤ M) →
      ∀ (dBase : GDAGProof k [] [D 0]) (dDoub : ∀ j < n, GDAGProof k [D j] [D (j + 1)]),
        (∀ j (hj : j < n), gDagSize (dDoub j hj) ≤ B) →
        ∃ (pK : GDAGProof k [] [D n]) (pNext : GStarProof (k + 1) [] [D n]),
          gDagSize pK ≤ gDagSize dBase + n * (B + 6 * M + 7) ∧
          gStarSize pNext ≤ 17300 * (gDagSize pK + 1) ^ 4) ∧
    (∀ (k n q : Nat), q < 2 ^ n →
      ∀ 𝒜 : GIMOracleAlg (k + 1) (2 ^ n) q,
        ∃ O_true O_false : (Fin (k + 1) → Fin (2 ^ n)) → Bool,
          (altGame (k + 1) (2 ^ n) (Nat.pow_pos (by decide)) O_true).zermeloValue = true ∧
          (altGame (k + 1) (2 ^ n) (Nat.pow_pos (by decide)) O_false).zermeloValue = false ∧
          𝒜.run O_true = 𝒜.run O_false) ∧
    (∀ (k : Nat) {ctx : Nat} (I : PV1GIKInstance k ctx), InBM_FPSPACE_Search I.toSearchProblem) :=
  ⟨fun k n => giKCNF_unsat k n,
   fun k n => ⟨giKCNF_poly_gStar k n, giKCNF_poly_gDag k n,
     giKCNF_poly_next_gStar k n, giKCNF_poly_fullG k n⟩,
   fun k D n B M hPi hM dBase dDoub hB =>
     ⟨gk_piKq_binary_ind k D n hPi dBase dDoub,
      gDagToNextGStar (gk_piKq_binary_ind k D n hPi dBase dDoub),
      gk_piKq_binary_ind_size k D n B M hPi hM dBase dDoub hB,
      gDag_to_next_gStar_size (gk_piKq_binary_ind k D n hPi dBase dDoub)⟩,
   fun k n q hq 𝒜 => giK_exponential_query_separation k n q hq 𝒜,
   fun k {ctx} I => giK_in_bm_fpspace k I⟩

end PNP.SkelleyThapenGIHierarchyBounds



