/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.OracleCircuit
import PNP.OracleComplexityClasses
import PNP.ConstructiveKarpLipton
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Sparse-Table Oracle Machines and Concrete Relativized Polynomial Hierarchy (LS86 Core)

This module builds the concrete computational infrastructure for Timothy J. Long and Alan L.
Selman, *"Relativizing complexity classes with sparse oracles"*, *Journal of the ACM*
**33**(3):618–627 (July 1986), `doi:10.1145/5925.5938`:

1. **Monotone Polynomial Bounds (`PolyBound`):** Explicit `(coeff, deg)` polynomials
   `coeff * (n + 1) ^ deg`, closed under constants, addition, multiplication, maximum, and
   composition, together with an elementary proof that `2 ^ n` eventually dominates every
   polynomial (`PolyBound.exists_lt_two_pow`).
2. **Sparse Sets, Tally Sets, and Finite Oracle Tables:** Defines per-length census `census A n`,
   polynomial sparsity (`IsSparse`), tally sets (`IsTally`), exact finite lookup tables
   `oracleTable A m`, table soundness (`tableSound`), table completeness (`tableComplete`), and
   `tableExact`, plus polynomial-size table bounds for sparse oracles and deterministic `tallyTable`
   reconstruction for tally oracles.
3. **Self-Delimiting Word-List Codec (`encodeWordList` / `decodeWordList`):** Prefix-free binary
   encoding of finite word lists with exact round-trip soundness (`decodeWordList_sound`), linear
   per-entry length overhead, and polynomial encoded length for sparse oracle tables.
4. **Concrete Uniform Clocked Polynomial-Time Oracle Programs (`OracleWordProg`,
   `OracleBoolProg`):** A concrete countable inductive AST with executable evaluation, exact step
   counters (`stepsW`/`stepsB`), explicit query traces (`queriesW`/`queriesB`), automatic syntactic
   polynomial bounds on output length, runtime, query count, and query length (`prog_poly_bounds`),
   query-trace agreement locality (`eval_congr_of_agree_on_queries`), and the purely syntactic
   query-free lookup-table compiler `substTableW`/`substTableB` proving `evalB_substTable_eq`.
5. **Concrete Relativized Polynomial Hierarchy (`InP`, `InSigmaP`, `InPiP`, `InPH`):** Built over
   `OracleBoolProg` via alternating polynomial-length bounded quantifiers, establishing complement
   duality, oracle-free embedding (`emptyOracle → A`), closure under `OracleWordProg`
   precomposition, conjunction, disjunction, level monotonicity, and same-quantifier merging for
   `k ≥ 1`.
-/

set_option autoImplicit false

namespace PNP.LS86SparseTableOraclePHCore

open PNP.OracleCircuit (unary parseUnary unary_length parseUnary_append parseUnary_sound)
open PNP.OracleComplexityClasses (pairWord unpairWord pairWord_length unpairWord_pairWord
  unpairWord_sound unpairWord_eq_some_iff pairWord_injective)
open PNP.ConstructiveKarpLipton (emptyOracle wordsOfLen wordsOfLen_length mem_wordsOfLen_iff
  wordsOfLen_nodup wordsUpTo mem_wordsUpTo_iff wordsUpTo_length_succ)

/-- Binary word type `List Bool`, aliased from `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-- Boolean oracle predicate on binary words. -/
abbrev Oracle := Word → Bool

/-- Pointwise Boolean complement of a language. -/
def compLang (L : Word → Bool) : Word → Bool := fun x => !L x

/-- Double complement recovers the original language. -/
@[simp] theorem compLang_compLang (L : Word → Bool) : compLang (compLang L) = L := by
  funext x
  simp [compLang]

/-! ## Section 1: Monotone Polynomial Bounds -/

/-- Explicit monotone polynomial bound `n ↦ coeff * (n + 1) ^ deg`. -/
structure PolyBound where
  -- Leading multiplicative coefficient.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Repr

namespace PolyBound

/-- Evaluates a `PolyBound` at input size `n`. -/
def eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg

/-- Constant polynomial `n ↦ k`. -/
def const (k : Nat) : PolyBound := ⟨k, 0⟩

/-- Linear polynomial `n ↦ (a + b) * (n + 1)` dominating `a * n + b`. -/
def linear (a b : Nat) : PolyBound := ⟨a + b, 1⟩

/-- Pointwise dominating sum of two polynomial bounds. -/
def add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Exact product of two polynomial bounds. -/
def mul (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * q.coeff, p.deg + q.deg⟩

/-- Pointwise dominating maximum of two polynomial bounds. -/
def maxB (p q : PolyBound) : PolyBound :=
  ⟨max p.coeff q.coeff, max p.deg q.deg⟩

/-- Dominating composition `p ∘ q` satisfying `p.eval (q.eval n) ≤ (p.comp q).eval n`. -/
def comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, p.deg * q.deg⟩

/-- `PolyBound.eval` is monotone in `n`. -/
theorem mono (p : PolyBound) {m n : Nat} (h : m ≤ n) : p.eval m ≤ p.eval n :=
  Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) p.deg)

/-- Evaluation of a constant polynomial equals `k`. -/
@[simp] theorem eval_const (k n : Nat) : (const k).eval n = k := by
  simp [const, eval]

/-- Evaluation of `linear a b` dominates `a * n + b`. -/
theorem linear_ge (a b n : Nat) : a * n + b ≤ (linear a b).eval n := by
  simp only [linear, eval, pow_one]
  nlinarith

/-- Evaluation of `add p q` dominates `p.eval n + q.eval n`. -/
theorem eval_add_ge (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  simp only [add, eval, Nat.add_mul]
  have hp : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
  have hq : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hq)

/-- Evaluation of `mul p q` equals `p.eval n * q.eval n`. -/
theorem eval_mul_eq (p q : PolyBound) (n : Nat) :
    (p.mul q).eval n = p.eval n * q.eval n := by
  simp only [mul, eval, pow_add]
  ring

/-- Evaluation of `maxB p q` dominates `p.eval n`. -/
theorem eval_maxB_left (p q : PolyBound) (n : Nat) : p.eval n ≤ (p.maxB q).eval n :=
  Nat.mul_le_mul (Nat.le_max_left _ _)
    (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _))

/-- Evaluation of `maxB p q` dominates `q.eval n`. -/
theorem eval_maxB_right (p q : PolyBound) (n : Nat) : q.eval n ≤ (p.maxB q).eval n :=
  Nat.mul_le_mul (Nat.le_max_right _ _)
    (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _))

/-- Evaluation of `comp p q` dominates `p.eval (q.eval n)`. -/
theorem eval_comp_ge (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  simp only [comp, eval]
  have h1 : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hbase : q.coeff * (n + 1) ^ q.deg + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    calc q.coeff * (n + 1) ^ q.deg + 1
        ≤ q.coeff * (n + 1) ^ q.deg + (n + 1) ^ q.deg := Nat.add_le_add_left h1 _
      _ = (q.coeff + 1) * (n + 1) ^ q.deg := by ring
  have hpow : (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg ≤
      ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
    Nat.pow_le_pow_left hbase p.deg
  calc p.coeff * (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg
      ≤ p.coeff * ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg := Nat.mul_le_mul_left _ hpow
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (p.deg * q.deg) := by
        rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm q.deg p.deg, Nat.mul_assoc]

private theorem sq_lt_two_pow : ∀ k : Nat, 5 ≤ k → k * k < 2 ^ k
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by decide
  | k + 6, _ => by
      have ih := sq_lt_two_pow (k + 5) (by omega)
      have h2 : (k + 6) * (k + 6) < 2 * ((k + 5) * (k + 5)) := by nlinarith
      calc (k + 6) * (k + 6) < 2 * ((k + 5) * (k + 5)) := h2
        _ < 2 * 2 ^ (k + 5) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2 ^ (k + 6) := by rw [Nat.mul_comm, ← pow_succ]

/-- Exponential `2 ^ n` exceeds every polynomial `p.eval n` at some `n ≥ m`. -/
theorem exists_lt_two_pow (p : PolyBound) (m : Nat) :
    ∃ n : Nat, m ≤ n ∧ p.eval n < 2 ^ n := by
  let k := max (max (max p.coeff (p.deg + 2)) m) 5
  have hk5 : 5 ≤ k := le_max_right _ _
  have hkm : m ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hkc : p.coeff ≤ k :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hkd : p.deg + 2 ≤ k :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hsq : k * k < 2 ^ k := sq_lt_two_pow k hk5
  have hc_lt : p.coeff < 2 ^ k := by nlinarith
  have hbase : (p.deg + 1) * k + 1 ≤ 2 ^ k := by nlinarith
  refine ⟨(p.deg + 1) * k, by nlinarith, ?_⟩
  simp only [eval]
  have hpow : ((p.deg + 1) * k + 1) ^ p.deg ≤ (2 ^ k) ^ p.deg :=
    Nat.pow_le_pow_left hbase p.deg
  have hpos : 0 < (2 ^ k) ^ p.deg := Nat.pow_pos (Nat.pow_pos (by decide))
  calc p.coeff * ((p.deg + 1) * k + 1) ^ p.deg
      ≤ p.coeff * (2 ^ k) ^ p.deg := Nat.mul_le_mul_left _ hpow
    _ < 2 ^ k * (2 ^ k) ^ p.deg := Nat.mul_lt_mul_of_pos_right hc_lt hpos
    _ = (2 ^ k) ^ (p.deg + 1) := by rw [pow_succ, Nat.mul_comm]
    _ = 2 ^ ((p.deg + 1) * k) := by rw [← pow_mul, Nat.mul_comm]

end PolyBound

/-! ## Section 2: Sparse Oracles, Tally Oracles, and Finite Oracle Tables -/

/-- The list of all binary words of exact length `n` accepted by oracle `A`. -/
def sliceWords (A : Oracle) (n : Nat) : List Word :=
  (wordsOfLen n).filter A

/-- Per-length census `|A ∩ {0,1}^n|` of oracle `A`. -/
def census (A : Oracle) (n : Nat) : Nat :=
  (sliceWords A n).length

/-- Complete finite lookup table of all words of length `≤ m` accepted by oracle `A`. -/
def oracleTable (A : Oracle) (m : Nat) : List Word :=
  (wordsUpTo m).filter A

/-- A language `S` is **sparse** iff its per-length census is bounded by a polynomial. -/
def IsSparse (S : Oracle) : Prop :=
  ∃ p : PolyBound, ∀ n : Nat, census S n ≤ p.eval n

/-- Equivalence between `IsSparse` and the textbook `c * n ^ d + c` polynomial census bound. -/
theorem isSparse_iff_classic (S : Oracle) :
    IsSparse S ↔ ∃ c d : Nat, ∀ n : Nat, census S n ≤ c * n ^ d + c := by
  constructor
  · rintro ⟨⟨c, d⟩, h⟩
    refine ⟨c * 2 ^ d, d, fun n => ?_⟩
    have hn := h n
    simp only [PolyBound.eval] at hn
    cases n with
    | zero =>
        simp only [Nat.zero_add, one_pow, Nat.mul_one] at hn
        have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
        have hcm : c ≤ c * 2 ^ d := Nat.le_mul_of_pos_right c hpos
        omega
    | succ k =>
        have h2 : k + 1 + 1 ≤ 2 * (k + 1) := by omega
        have hpow : (k + 1 + 1) ^ d ≤ (2 * (k + 1)) ^ d := Nat.pow_le_pow_left h2 d
        rw [Nat.mul_pow] at hpow
        have hmul : c * (k + 1 + 1) ^ d ≤ c * 2 ^ d * (k + 1) ^ d := by
          calc c * (k + 1 + 1) ^ d ≤ c * (2 ^ d * (k + 1) ^ d) := Nat.mul_le_mul_left c hpow
            _ = c * 2 ^ d * (k + 1) ^ d := by ring
        omega
  · rintro ⟨c, d, h⟩
    refine ⟨⟨2 * c, d⟩, fun n => ?_⟩
    have hn := h n
    simp only [PolyBound.eval]
    have hpow : n ^ d ≤ (n + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ n) d
    have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
    nlinarith

/-- A language `T` is **tally** iff every accepted word belongs to `{true}^*`. -/
def IsTally (T : Oracle) : Prop :=
  ∀ w : Word, T w = true → w.all (· == true) = true

/-- A candidate table `T` is **sound** for oracle `A` iff every word in `T` is accepted by `A`. -/
def tableSound (A : Oracle) (T : List Word) : Prop :=
  ∀ w ∈ T, A w = true

/-- A candidate table `T` is **complete** up to length `m` for oracle `A` iff every accepted
word of length `≤ m` belongs to `T`. -/
def tableComplete (A : Oracle) (m : Nat) (T : List Word) : Prop :=
  ∀ w : Word, w.length ≤ m → A w = true → w ∈ T

/-- A candidate table `T` is **exact** up to length `m` for oracle `A` iff it is both sound and
complete up to length `m`. -/
def tableExact (A : Oracle) (m : Nat) (T : List Word) : Prop :=
  tableSound A T ∧ tableComplete A m T

/-- `wordsUpTo m` contains no duplicate words. -/
theorem wordsUpTo_nodup (m : Nat) : (wordsUpTo m).Nodup := by
  induction m with
  | zero => decide
  | succ m ih =>
      simp only [wordsUpTo, List.nodup_append]
      refine ⟨ih, wordsOfLen_nodup (m + 1), ?_⟩
      intro u hu v hv heq
      subst heq
      have h1 := (mem_wordsUpTo_iff m u).mp hu
      have h2 := (mem_wordsOfLen_iff (m + 1) u).mp hv
      omega

/-- Exact membership characterization of `sliceWords A n`. -/
theorem mem_sliceWords_iff (A : Oracle) (n : Nat) (w : Word) :
    w ∈ sliceWords A n ↔ w.length = n ∧ A w = true := by
  simp [sliceWords, mem_wordsOfLen_iff]

/-- Exact membership characterization of `oracleTable A m`. -/
theorem mem_oracleTable_iff (A : Oracle) (m : Nat) (w : Word) :
    w ∈ oracleTable A m ↔ w.length ≤ m ∧ A w = true := by
  simp [oracleTable, mem_wordsUpTo_iff]

/-- `oracleTable A m` is duplicate-free. -/
theorem oracleTable_nodup (A : Oracle) (m : Nat) : (oracleTable A m).Nodup :=
  (wordsUpTo_nodup m).filter _

/-- `oracleTable A m` is sound and complete up to length `m`. -/
theorem tableExact_oracleTable (A : Oracle) (m : Nat) : tableExact A m (oracleTable A m) :=
  ⟨fun w hw => ((mem_oracleTable_iff A m w).mp hw).2,
   fun w hlen hA => (mem_oracleTable_iff A m w).mpr ⟨hlen, hA⟩⟩

/-- An exact table up to `m` agrees with oracle `A` on all words of length `≤ m`. -/
theorem tableExact_mem_iff {A : Oracle} {m : Nat} {T : List Word}
    (h : tableExact A m T) {w : Word} (hw : w.length ≤ m) :
    w ∈ T ↔ A w = true :=
  ⟨fun hmem => h.1 w hmem, fun hA => h.2 w hw hA⟩

/-- Exactness up to `m₂` implies exactness up to any smaller cutoff `m₁ ≤ m₂`. -/
theorem tableExact_of_le {A : Oracle} {m₁ m₂ : Nat} {T : List Word}
    (hle : m₁ ≤ m₂) (h : tableExact A m₂ T) : tableExact A m₁ T :=
  ⟨h.1, fun w hw hA => h.2 w (le_trans hw hle) hA⟩

/-- When all entries of `T` have length `≤ m`, `tableExact A m T` is equivalent to set equality
`T.toFinset = (oracleTable A m).toFinset`. -/
theorem tableExact_iff_toFinset_eq {A : Oracle} {m : Nat} {T : List Word}
    (hlen : ∀ w ∈ T, w.length ≤ m) :
    tableExact A m T ↔ T.toFinset = (oracleTable A m).toFinset := by
  constructor
  · intro h
    ext w
    simp only [List.mem_toFinset, mem_oracleTable_iff]
    exact ⟨fun hw => ⟨hlen w hw, h.1 w hw⟩, fun ⟨hl, hA⟩ => h.2 w hl hA⟩
  · intro h
    refine ⟨fun w hw => ?_, fun w hl hA => ?_⟩
    · have hm : w ∈ oracleTable A m :=
        List.mem_toFinset.mp (h ▸ List.mem_toFinset.mpr hw)
      exact ((mem_oracleTable_iff A m w).mp hm).2
    · have hm : w ∈ oracleTable A m := (mem_oracleTable_iff A m w).mpr ⟨hl, hA⟩
      exact List.mem_toFinset.mp (h.symm ▸ List.mem_toFinset.mpr hm)

/-- The empty oracle has census `0` at every length. -/
@[simp] theorem census_emptyOracle (n : Nat) : census emptyOracle n = 0 := by
  simp [census, sliceWords, emptyOracle]

/-- The empty oracle is sparse. -/
theorem isSparse_emptyOracle : IsSparse emptyOracle :=
  ⟨PolyBound.const 0, fun n => by simp⟩

/-- The empty oracle is tally. -/
theorem isTally_emptyOracle : IsTally emptyOracle := by
  intro w h
  simp [emptyOracle] at h

/-- Every word whose bits are all `true` equals `List.replicate w.length true`. -/
theorem eq_replicate_true_of_all_true :
    ∀ {w : Word}, w.all (· == true) = true → w = List.replicate w.length true
  | [], _ => rfl
  | b :: bs, h => by
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hbs⟩
      simp only [List.length_cons, List.replicate_succ]
      exact congrArg (List.cons true) (eq_replicate_true_of_all_true hbs)

/-- Every bit of `List.replicate n true` is `true`. -/
@[simp] theorem all_true_replicate (n : Nat) :
    (List.replicate n true).all (· == true) = true := by
  induction n with
  | zero => rfl
  | succ _ _ => simp [List.replicate_succ]

/-- Every tally oracle has per-length census at most `1`. -/
theorem census_le_one_of_isTally {T : Oracle} (hT : IsTally T) (n : Nat) :
    census T n ≤ 1 := by
  have hsub : ∀ w ∈ sliceWords T n, w = List.replicate n true := by
    intro w hw
    rcases (mem_sliceWords_iff T n w).mp hw with ⟨rfl, hTw⟩
    exact eq_replicate_true_of_all_true (hT w hTw)
  have hnd : (sliceWords T n).Nodup := (wordsOfLen_nodup n).filter _
  cases h : sliceWords T n with
  | nil => simp [census, h]
  | cons a rest =>
      cases rest with
      | nil => simp [census, h]
      | cons b rest' =>
          exfalso
          have ha := hsub a (by simp [h])
          have hb := hsub b (by simp [h])
          rw [h] at hnd
          have hab : a ≠ b := (List.nodup_cons.mp hnd).1 ∘ (by intro heq; simp [heq])
          exact hab (ha.trans hb.symm)

/-- Every tally oracle is sparse (with constant census bound `1`). -/
theorem isTally_isSparse {T : Oracle} (hT : IsTally T) : IsSparse T :=
  ⟨PolyBound.const 1, fun n => by simp [census_le_one_of_isTally hT n]⟩

/-- Cumulative table length equals the sum of per-length censuses up to `m`. -/
theorem oracleTable_length_succ (A : Oracle) (m : Nat) :
    (oracleTable A (m + 1)).length = (oracleTable A m).length + census A (m + 1) := by
  simp [oracleTable, wordsUpTo, List.filter_append, census, sliceWords]

/-- For a sparse oracle `S`, the cumulative table `oracleTable S m` has polynomial length. -/
theorem oracleTable_length_poly_of_sparse {S : Oracle} (hS : IsSparse S) :
    ∃ p : PolyBound, ∀ m : Nat, (oracleTable S m).length ≤ p.eval m := by
  rcases hS with ⟨q, hq⟩
  refine ⟨⟨q.coeff, q.deg + 1⟩, fun m => ?_⟩
  induction m with
  | zero =>
      have h0 : (oracleTable S 0).length = census S 0 := by
        simp [oracleTable, wordsUpTo, wordsOfLen, census, sliceWords]
      rw [h0]
      have hq0 := hq 0
      simpa [PolyBound.eval] using hq0
  | succ m ih =>
      rw [oracleTable_length_succ]
      have hsm := hq (m + 1)
      have h1 : (oracleTable S m).length ≤ q.coeff * (m + 1) * (m + 1) ^ q.deg := by
        simpa [PolyBound.eval, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using ih
      have hpow : (m + 1) ^ q.deg ≤ (m + 2) ^ q.deg :=
        Nat.pow_le_pow_left (Nat.le_succ _) q.deg
      have h2 : q.coeff * (m + 1) * (m + 1) ^ q.deg ≤ q.coeff * (m + 1) * (m + 2) ^ q.deg :=
        Nat.mul_le_mul_left _ hpow
      have h3 : (oracleTable S m).length + census S (m + 1) ≤
          q.coeff * (m + 1) * (m + 2) ^ q.deg + q.coeff * (m + 2) ^ q.deg :=
        Nat.add_le_add (le_trans h1 h2) (by simpa [PolyBound.eval] using hsm)
      have h4 : q.coeff * (m + 1) * (m + 2) ^ q.deg + q.coeff * (m + 2) ^ q.deg =
          q.coeff * (m + 2) ^ (q.deg + 1) := by
        rw [pow_succ]
        ring
      simpa [PolyBound.eval, h4] using h3

/-- Deterministic tally table enumerating all accepted unary strings `1^0, ..., 1^m`. -/
def tallyTable (T : Oracle) (m : Nat) : List Word :=
  (List.range (m + 1)).filterMap fun i =>
    if T (List.replicate i true) then some (List.replicate i true) else none

/-- Membership characterization for `tallyTable T m`. -/
theorem mem_tallyTable_iff (T : Oracle) (m : Nat) (w : Word) :
    w ∈ tallyTable T m ↔
      w.length ≤ m ∧ w.all (· == true) = true ∧ T w = true := by
  simp only [tallyTable, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hite⟩
    split_ifs at hite with hTi
    injection hite with hw
    subst hw
    exact ⟨by rw [List.length_replicate]; exact Nat.lt_succ_iff.mp hi, all_true_replicate i, hTi⟩
  · rintro ⟨hlen, hall, hTw⟩
    refine ⟨w.length, Nat.lt_succ_of_le hlen, ?_⟩
    have hw : List.replicate w.length true = w := (eq_replicate_true_of_all_true hall).symm
    simp [hw, hTw]

/-- For any tally oracle `T`, `tallyTable T m` is exact up to length `m`. -/
theorem tableExact_tallyTable {T : Oracle} (hT : IsTally T) (m : Nat) :
    tableExact T m (tallyTable T m) := by
  refine ⟨fun w hw => ((mem_tallyTable_iff T m w).mp hw).2.2, fun w hlen hTw => ?_⟩
  exact (mem_tallyTable_iff T m w).mpr ⟨hlen, hT w hTw, hTw⟩

/-- Length of `tallyTable T m` is at most `m + 1`. -/
theorem tallyTable_length_le (T : Oracle) (m : Nat) : (tallyTable T m).length ≤ m + 1 := by
  have h := List.length_filterMap_le
    (fun i => if T (List.replicate i true) then some (List.replicate i true) else none)
    (List.range (m + 1))
  simpa [tallyTable] using h

/-- Every entry in `tallyTable T m` has length at most `m`. -/
theorem tallyTable_entries_len_le (T : Oracle) (m : Nat) {w : Word} (hw : w ∈ tallyTable T m) :
    w.length ≤ m :=
  ((mem_tallyTable_iff T m w).mp hw).1

/-! ## Section 3: Self-Delimiting Word-List Codec -/

/-- Prefix-free binary encoding of a finite list of words. -/
def encodeWordList : List Word → Word
  | [] => [false]
  | w :: ws => true :: pairWord w (encodeWordList ws)

/-- Fuel-bounded structural parser for `encodeWordList`. -/
def decodeWordListGo : Nat → Word → Option (List Word)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, [false] => some []
  | _ + 1, false :: _ :: _ => none
  | fuel + 1, true :: rest =>
      match unpairWord rest with
      | none => none
      | some (w, tail) => (decodeWordListGo fuel tail).map (w :: ·)

/-- Exact inverse parser for `encodeWordList`; rejects truncated or malformed encodings. -/
def decodeWordList (xs : Word) : Option (List Word) :=
  decodeWordListGo xs.length xs

private theorem decodeWordListGo_encodeWordList :
    ∀ (ws : List Word) (fuel : Nat),
      (encodeWordList ws).length ≤ fuel → decodeWordListGo fuel (encodeWordList ws) = some ws
  | [], 0, h => by simp [encodeWordList] at h
  | [], _ + 1, _ => rfl
  | w :: ws, 0, h => by simp [encodeWordList] at h
  | w :: ws, fuel + 1, h => by
      simp only [encodeWordList, List.length_cons, pairWord_length] at h
      simp only [encodeWordList, decodeWordListGo, unpairWord_pairWord]
      rw [decodeWordListGo_encodeWordList ws fuel (by omega)]
      rfl

/-- `decodeWordList` is a left inverse to `encodeWordList`. -/
@[simp] theorem decodeWordList_encodeWordList (ws : List Word) :
    decodeWordList (encodeWordList ws) = some ws :=
  decodeWordListGo_encodeWordList ws (encodeWordList ws).length (Nat.le_refl _)

private theorem decodeWordListGo_sound :
    ∀ (fuel : Nat) (xs : Word) (ws : List Word),
      decodeWordListGo fuel xs = some ws → xs = encodeWordList ws
  | 0, _, _, h => by simp [decodeWordListGo] at h
  | _ + 1, [], _, h => by simp [decodeWordListGo] at h
  | _ + 1, [false], ws, h => by
      simp only [decodeWordListGo, Option.some.injEq] at h
      subst h
      rfl
  | _ + 1, false :: _ :: _, _, h => by simp [decodeWordListGo] at h
  | fuel + 1, true :: rest, ws, h => by
      simp only [decodeWordListGo] at h
      cases hu : unpairWord rest with
      | none => simp [hu] at h
      | some p =>
          rcases p with ⟨w, tail⟩
          simp only [hu, Option.map_eq_some_iff] at h
          rcases h with ⟨ws', htail, rfl⟩
          rw [unpairWord_sound hu, decodeWordListGo_sound fuel tail ws' htail]
          rfl

/-- Soundness of `decodeWordList`: every word decoding to `some ws` is identically
`encodeWordList ws`. -/
theorem decodeWordList_sound (xs : Word) (ws : List Word) (h : decodeWordList xs = some ws) :
    xs = encodeWordList ws :=
  decodeWordListGo_sound xs.length xs ws h

/-- Characterization of `decodeWordList`: `decodeWordList xs = some ws ↔ xs = encodeWordList ws`. -/
theorem decodeWordList_eq_some_iff (xs : Word) (ws : List Word) :
    decodeWordList xs = some ws ↔ xs = encodeWordList ws :=
  ⟨decodeWordList_sound xs ws, fun h => h ▸ decodeWordList_encodeWordList ws⟩

/-- Length of `encodeWordList ws` when all entries have length at most `m`. -/
theorem encodeWordList_length_le (m : Nat) :
    ∀ (ws : List Word), (∀ w ∈ ws, w.length ≤ m) →
      (encodeWordList ws).length ≤ ws.length * (2 * m + 2) + 1
  | [], _ => by simp [encodeWordList]
  | w :: ws, h => by
      have hw : w.length ≤ m := h w (List.mem_cons_self ..)
      have ih := encodeWordList_length_le m ws (fun u hu => h u (List.mem_cons_of_mem _ hu))
      simp only [encodeWordList, List.length_cons, pairWord_length]
      nlinarith

/-- Any decoded list `ws` has length and all entry lengths bounded by the encoding length `|xs|`. -/
theorem decodeWordList_entries_bound {xs : Word} {ws : List Word}
    (h : decodeWordList xs = some ws) :
    ws.length ≤ xs.length ∧ ∀ w ∈ ws, w.length ≤ xs.length := by
  have heq := decodeWordList_sound xs ws h
  subst heq
  clear h
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
      simp only [encodeWordList, List.length_cons, pairWord_length]
      refine ⟨by omega, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · omega
      · have hle := ih.2 u hu'
        omega

/-- For any sparse oracle `S`, `encodeWordList (oracleTable S m)` has polynomial length in `m`. -/
theorem encodeWordList_oracleTable_poly_of_sparse {S : Oracle} (hS : IsSparse S) :
    ∃ p : PolyBound, ∀ m : Nat, (encodeWordList (oracleTable S m)).length ≤ p.eval m := by
  rcases oracleTable_length_poly_of_sparse hS with ⟨q, hq⟩
  refine ⟨⟨2 * q.coeff + 1, q.deg + 1⟩, fun m => ?_⟩
  have hlen : (encodeWordList (oracleTable S m)).length ≤
      (oracleTable S m).length * (2 * m + 2) + 1 :=
    encodeWordList_length_le m (oracleTable S m) (fun w hw => ((mem_oracleTable_iff S m w).mp hw).1)
  have hqm := hq m
  have hpow1 : 1 ≤ (m + 1) ^ (q.deg + 1) := Nat.one_le_pow _ _ (Nat.succ_pos m)
  simp only [PolyBound.eval] at hqm ⊢
  calc (encodeWordList (oracleTable S m)).length
      ≤ (oracleTable S m).length * (2 * m + 2) + 1 := hlen
    _ ≤ (q.coeff * (m + 1) ^ q.deg) * (2 * (m + 1)) + 1 := by
        have h2 : 2 * m + 2 = 2 * (m + 1) := by ring
        rw [h2]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hqm) 1
    _ = 2 * q.coeff * (m + 1) ^ (q.deg + 1) + 1 := by rw [pow_succ]; ring
    _ ≤ 2 * q.coeff * (m + 1) ^ (q.deg + 1) + (m + 1) ^ (q.deg + 1) :=
        Nat.add_le_add_left hpow1 _
    _ = (2 * q.coeff + 1) * (m + 1) ^ (q.deg + 1) := by ring

/-- Boolean table-membership lookup in an encoded word list `t`. -/
def memTableFn (t w : Word) : Bool :=
  match decodeWordList t with
  | some ws => decide (w ∈ ws)
  | none => false

/-- `memTableFn (encodeWordList T) w = true ↔ w ∈ T`. -/
@[simp] theorem memTableFn_encodeWordList (T : List Word) (w : Word) :
    memTableFn (encodeWordList T) w = decide (w ∈ T) := by
  simp [memTableFn]

/-! ## Section 4: Concrete Uniform Clocked Polynomial-Time Oracle Programs -/

mutual
  /-- Concrete uniform polynomial-time word-valued oracle program syntax. -/
  inductive OracleWordProg where
    | id
    | const (w : Word)
    | fst (f : OracleWordProg)
    | snd (f : OracleWordProg)
    | pair (f g : OracleWordProg)
    | comp (f g : OracleWordProg)
    | ite (b : OracleBoolProg) (t e : OracleWordProg)
    | polyPad (p : PolyBound) (f : OracleWordProg)
    | scanTally (f : OracleWordProg)
    | scanTallyFromTable (f t : OracleWordProg)
    deriving DecidableEq, Repr

  /-- Concrete uniform polynomial-time Boolean-valued oracle program syntax. -/
  inductive OracleBoolProg where
    | bConst (b : Bool)
    | bNot (p : OracleBoolProg)
    | bAnd (p q : OracleBoolProg)
    | bOr (p q : OracleBoolProg)
    | bEq (f g : OracleWordProg)
    | bIsPair (f : OracleWordProg)
    | bLenLe (f : OracleWordProg) (p : PolyBound) (g : OracleWordProg)
    | bLenEq (f g : OracleWordProg)
    | bAllTrue (f : OracleWordProg)
    | bQuery (f : OracleWordProg)
    | bMemTable (w t : OracleWordProg)
    | bTableSound (t : OracleWordProg)
    | bTableSubset (t₁ t₂ : OracleWordProg)
    | bComp (p : OracleBoolProg) (f : OracleWordProg)
    deriving DecidableEq, Repr
end

mutual
  /-- Executable evaluation of a word-valued oracle program on input `x` with oracle `A`. -/
  def evalW : OracleWordProg → Oracle → Word → Word
    | .id, _, x => x
    | .const w, _, _ => w
    | .fst f, A, x => ((unpairWord (evalW f A x)).map Prod.fst).getD []
    | .snd f, A, x => ((unpairWord (evalW f A x)).map Prod.snd).getD []
    | .pair f g, A, x => pairWord (evalW f A x) (evalW g A x)
    | .comp f g, A, x => evalW f A (evalW g A x)
    | .ite b t e, A, x => if evalB b A x then evalW t A x else evalW e A x
    | .polyPad p f, A, x => List.replicate (p.eval (evalW f A x).length) true
    | .scanTally f, A, x => encodeWordList (tallyTable A (evalW f A x).length)
    | .scanTallyFromTable f t, A, x =>
        encodeWordList (tallyTable (memTableFn (evalW t A x)) (evalW f A x).length)

  /-- Executable evaluation of a Boolean-valued oracle program on input `x` with oracle `A`. -/
  def evalB : OracleBoolProg → Oracle → Word → Bool
    | .bConst b, _, _ => b
    | .bNot p, A, x => !(evalB p A x)
    | .bAnd p q, A, x => evalB p A x && evalB q A x
    | .bOr p q, A, x => evalB p A x || evalB q A x
    | .bEq f g, A, x => evalW f A x == evalW g A x
    | .bIsPair f, A, x => (unpairWord (evalW f A x)).isSome
    | .bLenLe f p g, A, x => decide ((evalW f A x).length ≤ p.eval (evalW g A x).length)
    | .bLenEq f g, A, x => (evalW f A x).length == (evalW g A x).length
    | .bAllTrue f, A, x => (evalW f A x).all (· == true)
    | .bQuery f, A, x => A (evalW f A x)
    | .bMemTable w t, A, x => memTableFn (evalW t A x) (evalW w A x)
    | .bTableSound t, A, x =>
        match decodeWordList (evalW t A x) with
        | some ws => ws.all A
        | none => false
    | .bTableSubset t₁ t₂, A, x =>
        match decodeWordList (evalW t₁ A x), decodeWordList (evalW t₂ A x) with
        | some ws₁, some ws₂ => ws₁.all (fun w => decide (w ∈ ws₂))
        | _, _ => false
    | .bComp p f, A, x => evalB p A (evalW f A x)
end

mutual
  /-- Exact list of oracle queries issued during execution of `f` on `x` with oracle `A`. -/
  def queriesW : OracleWordProg → Oracle → Word → List Word
    | .id, _, _ => []
    | .const _, _, _ => []
    | .fst f, A, x => queriesW f A x
    | .snd f, A, x => queriesW f A x
    | .pair f g, A, x => queriesW f A x ++ queriesW g A x
    | .comp f g, A, x => queriesW g A x ++ queriesW f A (evalW g A x)
    | .ite b t e, A, x =>
        queriesB b A x ++ if evalB b A x then queriesW t A x else queriesW e A x
    | .polyPad _ f, A, x => queriesW f A x
    | .scanTally f, A, x =>
        queriesW f A x ++ (List.range ((evalW f A x).length + 1)).map (fun i => List.replicate i true)
    | .scanTallyFromTable f t, A, x => queriesW f A x ++ queriesW t A x

  /-- Exact list of oracle queries issued during execution of `p` on `x` with oracle `A`. -/
  def queriesB : OracleBoolProg → Oracle → Word → List Word
    | .bConst _, _, _ => []
    | .bNot p, A, x => queriesB p A x
    | .bAnd p q, A, x => queriesB p A x ++ queriesB q A x
    | .bOr p q, A, x => queriesB p A x ++ queriesB q A x
    | .bEq f g, A, x => queriesW f A x ++ queriesW g A x
    | .bIsPair f, A, x => queriesW f A x
    | .bLenLe f _ g, A, x => queriesW f A x ++ queriesW g A x
    | .bLenEq f g, A, x => queriesW f A x ++ queriesW g A x
    | .bAllTrue f, A, x => queriesW f A x
    | .bQuery f, A, x => queriesW f A x ++ [evalW f A x]
    | .bMemTable w t, A, x => queriesW w A x ++ queriesW t A x
    | .bTableSound t, A, x =>
        queriesW t A x ++
          match decodeWordList (evalW t A x) with
          | some ws => ws
          | none => []
    | .bTableSubset t₁ t₂, A, x => queriesW t₁ A x ++ queriesW t₂ A x
    | .bComp p f, A, x => queriesW f A x ++ queriesB p A (evalW f A x)
end

mutual
  /-- Explicit step count for executing `f` on `x` with oracle `A`. -/
  def stepsW : OracleWordProg → Oracle → Word → Nat
    | .id, _, _ => 1
    | .const w, _, _ => w.length + 1
    | .fst f, A, x => stepsW f A x + (evalW f A x).length + 1
    | .snd f, A, x => stepsW f A x + (evalW f A x).length + 1
    | .pair f g, A, x => stepsW f A x + stepsW g A x + 2 * (evalW f A x).length +
        (evalW g A x).length + 1
    | .comp f g, A, x => stepsW g A x + stepsW f A (evalW g A x) + 1
    | .ite b t e, A, x =>
        stepsB b A x + (if evalB b A x then stepsW t A x else stepsW e A x) + 1
    | .polyPad p f, A, x => stepsW f A x + p.eval (evalW f A x).length + 1
    | .scanTally f, A, x => stepsW f A x + (evalW f A x).length + 2
    | .scanTallyFromTable f t, A, x =>
        stepsW f A x + stepsW t A x + ((evalW f A x).length + 1) * ((evalW t A x).length + 1) + 1

  /-- Explicit step count for executing `p` on `x` with oracle `A`. -/
  def stepsB : OracleBoolProg → Oracle → Word → Nat
    | .bConst _, _, _ => 1
    | .bNot p, A, x => stepsB p A x + 1
    | .bAnd p q, A, x => stepsB p A x + stepsB q A x + 1
    | .bOr p q, A, x => stepsB p A x + stepsB q A x + 1
    | .bEq f g, A, x => stepsW f A x + stepsW g A x + (evalW f A x).length + 1
    | .bIsPair f, A, x => stepsW f A x + (evalW f A x).length + 1
    | .bLenLe f _ g, A, x => stepsW f A x + stepsW g A x + 1
    | .bLenEq f g, A, x => stepsW f A x + stepsW g A x + 1
    | .bAllTrue f, A, x => stepsW f A x + (evalW f A x).length + 1
    | .bQuery f, A, x => stepsW f A x + 1
    | .bMemTable w t, A, x => stepsW w A x + stepsW t A x + (evalW t A x).length + 1
    | .bTableSound t, A, x => stepsW t A x + (evalW t A x).length + 1
    | .bTableSubset t₁ t₂, A, x =>
        stepsW t₁ A x + stepsW t₂ A x + (evalW t₁ A x).length * (evalW t₂ A x).length + 1
    | .bComp p f, A, x => stepsW f A x + stepsB p A (evalW f A x) + 1
end

/-- Syntactic polynomial upper bound on output length of a word-valued program. -/
def outLenBound : OracleWordProg → PolyBound
  | .id => PolyBound.linear 1 0
  | .const w => PolyBound.const w.length
  | .fst f => outLenBound f
  | .snd f => outLenBound f
  | .pair f g =>
      ((PolyBound.const 2).mul (outLenBound f)).add ((outLenBound g).add (PolyBound.const 1))
  | .comp f g => (outLenBound f).comp (outLenBound g)
  | .ite _ t e => (outLenBound t).maxB (outLenBound e)
  | .polyPad p f => p.comp (outLenBound f)
  | .scanTally f => (⟨3, 2⟩ : PolyBound).comp (outLenBound f)
  | .scanTallyFromTable f _ => (⟨3, 2⟩ : PolyBound).comp (outLenBound f)

mutual
  /-- Syntactic polynomial upper bound on step count of a word-valued program. -/
  def stepBoundW : OracleWordProg → PolyBound
    | .id => PolyBound.const 1
    | .const w => PolyBound.const (w.length + 1)
    | .fst f => (stepBoundW f).add ((outLenBound f).add (PolyBound.const 1))
    | .snd f => (stepBoundW f).add ((outLenBound f).add (PolyBound.const 1))
    | .pair f g =>
        ((stepBoundW f).add (stepBoundW g)).add
          (((PolyBound.const 2).mul (outLenBound f)).add
            ((outLenBound g).add (PolyBound.const 1)))
    | .comp f g =>
        (stepBoundW g).add (((stepBoundW f).comp (outLenBound g)).add (PolyBound.const 1))
    | .ite b t e =>
        (stepBoundB b).add (((stepBoundW t).maxB (stepBoundW e)).add (PolyBound.const 1))
    | .polyPad p f =>
        (stepBoundW f).add ((p.comp (outLenBound f)).add (PolyBound.const 1))
    | .scanTally f => (stepBoundW f).add ((outLenBound f).add (PolyBound.const 2))
    | .scanTallyFromTable f t =>
        ((stepBoundW f).add (stepBoundW t)).add
          ((((outLenBound f).add (PolyBound.const 1)).mul
            ((outLenBound t).add (PolyBound.const 1))).add (PolyBound.const 1))

  /-- Syntactic polynomial upper bound on step count of a Boolean-valued program. -/
  def stepBoundB : OracleBoolProg → PolyBound
    | .bConst _ => PolyBound.const 1
    | .bNot p => (stepBoundB p).add (PolyBound.const 1)
    | .bAnd p q => ((stepBoundB p).add (stepBoundB q)).add (PolyBound.const 1)
    | .bOr p q => ((stepBoundB p).add (stepBoundB q)).add (PolyBound.const 1)
    | .bEq f g => ((stepBoundW f).add (stepBoundW g)).add ((outLenBound f).add (PolyBound.const 1))
    | .bIsPair f => (stepBoundW f).add ((outLenBound f).add (PolyBound.const 1))
    | .bLenLe f _ g => ((stepBoundW f).add (stepBoundW g)).add (PolyBound.const 1)
    | .bLenEq f g => ((stepBoundW f).add (stepBoundW g)).add (PolyBound.const 1)
    | .bAllTrue f => (stepBoundW f).add ((outLenBound f).add (PolyBound.const 1))
    | .bQuery f => (stepBoundW f).add (PolyBound.const 1)
    | .bMemTable w t =>
        ((stepBoundW w).add (stepBoundW t)).add ((outLenBound t).add (PolyBound.const 1))
    | .bTableSound t => (stepBoundW t).add ((outLenBound t).add (PolyBound.const 1))
    | .bTableSubset t₁ t₂ =>
        ((stepBoundW t₁).add (stepBoundW t₂)).add
          (((outLenBound t₁).mul (outLenBound t₂)).add (PolyBound.const 1))
    | .bComp p f =>
        (stepBoundW f).add (((stepBoundB p).comp (outLenBound f)).add (PolyBound.const 1))
end

mutual
  /-- Syntactic polynomial upper bound on every oracle query length of a word-valued program. -/
  def qBoundW : OracleWordProg → PolyBound
    | .id => PolyBound.const 0
    | .const _ => PolyBound.const 0
    | .fst f => qBoundW f
    | .snd f => qBoundW f
    | .pair f g => (qBoundW f).maxB (qBoundW g)
    | .comp f g => (qBoundW g).maxB ((qBoundW f).comp (outLenBound g))
    | .ite b t e => (qBoundB b).maxB ((qBoundW t).maxB (qBoundW e))
    | .polyPad _ f => qBoundW f
    | .scanTally f => (qBoundW f).maxB (outLenBound f)
    | .scanTallyFromTable f t => (qBoundW f).maxB (qBoundW t)

  /-- Syntactic polynomial upper bound on every oracle query length of a Boolean-valued program. -/
  def qBoundB : OracleBoolProg → PolyBound
    | .bConst _ => PolyBound.const 0
    | .bNot p => qBoundB p
    | .bAnd p q => (qBoundB p).maxB (qBoundB q)
    | .bOr p q => (qBoundB p).maxB (qBoundB q)
    | .bEq f g => (qBoundW f).maxB (qBoundW g)
    | .bIsPair f => qBoundW f
    | .bLenLe f _ g => (qBoundW f).maxB (qBoundW g)
    | .bLenEq f g => (qBoundW f).maxB (qBoundW g)
    | .bAllTrue f => qBoundW f
    | .bQuery f => (qBoundW f).maxB (outLenBound f)
    | .bMemTable w t => (qBoundW w).maxB (qBoundW t)
    | .bTableSound t => (qBoundW t).maxB (outLenBound t)
    | .bTableSubset t₁ t₂ => (qBoundW t₁).maxB (qBoundW t₂)
    | .bComp p f => (qBoundW f).maxB ((qBoundB p).comp (outLenBound f))
end

private theorem unpair_fst_len_le (xs : Word) :
    (((unpairWord xs).map Prod.fst).getD []).length ≤ xs.length := by
  cases h : unpairWord xs with
  | none => simp
  | some p =>
      have heq := unpairWord_sound h
      have hlen := congrArg List.length heq
      simp only [pairWord_length] at hlen
      simp only [Option.map_some, Option.getD_some]
      omega

private theorem unpair_snd_len_le (xs : Word) :
    (((unpairWord xs).map Prod.snd).getD []).length ≤ xs.length := by
  cases h : unpairWord xs with
  | none => simp
  | some p =>
      have heq := unpairWord_sound h
      have hlen := congrArg List.length heq
      simp only [pairWord_length] at hlen
      simp only [Option.map_some, Option.getD_some]
      omega

private theorem tallyTable_encode_len_le (A : Oracle) (m : Nat) :
    (encodeWordList (tallyTable A m)).length ≤ (⟨3, 2⟩ : PolyBound).eval m := by
  have h1 := encodeWordList_length_le m (tallyTable A m)
    (fun w hw => tallyTable_entries_len_le A m hw)
  have h2 := tallyTable_length_le A m
  simp only [PolyBound.eval]
  nlinarith

mutual
  /-- Joint syntactic polynomial bounds on output length, step count, query count, and query
  lengths for every word-valued oracle program. -/
  theorem prog_poly_bounds_W (f : OracleWordProg) (A : Oracle) (x : Word) :
      (evalW f A x).length ≤ (outLenBound f).eval x.length ∧
      stepsW f A x ≤ (stepBoundW f).eval x.length ∧
      (queriesW f A x).length ≤ stepsW f A x ∧
      ∀ q ∈ queriesW f A x, q.length ≤ (qBoundW f).eval x.length := by
    cases f with
    | id =>
        refine ⟨?_, by simp [stepsW, stepBoundW], by simp [queriesW, stepsW], fun q hq => by
          simp [queriesW] at hq⟩
        have h := PolyBound.linear_ge 1 0 x.length
        simpa [evalW, outLenBound] using h
    | const w =>
        refine ⟨by simp [evalW, outLenBound], by simp [stepsW, stepBoundW],
          by simp [queriesW, stepsW], fun q hq => by simp [queriesW] at hq⟩
    | fst f =>
        rcases prog_poly_bounds_W f A x with ⟨ho, hs, hqs, hq⟩
        refine ⟨le_trans (unpair_fst_len_le _) ho, ?_, ?_, hq⟩
        · have h1 := PolyBound.eval_add_ge (stepBoundW f) ((outLenBound f).add (PolyBound.const 1))
            x.length
          have h2 := PolyBound.eval_add_ge (outLenBound f) (PolyBound.const 1) x.length
          simp only [stepsW, stepBoundW, PolyBound.eval_const] at h1 h2 ⊢
          omega
        · simp only [queriesW, stepsW]; omega
    | snd f =>
        rcases prog_poly_bounds_W f A x with ⟨ho, hs, hqs, hq⟩
        refine ⟨le_trans (unpair_snd_len_le _) ho, ?_, ?_, hq⟩
        · have h1 := PolyBound.eval_add_ge (stepBoundW f) ((outLenBound f).add (PolyBound.const 1))
            x.length
          have h2 := PolyBound.eval_add_ge (outLenBound f) (PolyBound.const 1) x.length
          simp only [stepsW, stepBoundW, PolyBound.eval_const] at h1 h2 ⊢
          omega
        · simp only [queriesW, stepsW]; omega
    | pair f g =>
        rcases prog_poly_bounds_W f A x with ⟨hof, hsf, hqsf, hqf⟩
        rcases prog_poly_bounds_W g A x with ⟨hog, hsg, hqsg, hqg⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h1 := PolyBound.eval_add_ge ((PolyBound.const 2).mul (outLenBound f))
            ((outLenBound g).add (PolyBound.const 1)) x.length
          have h2 := PolyBound.eval_add_ge (outLenBound g) (PolyBound.const 1) x.length
          have h3 := PolyBound.eval_mul_eq (PolyBound.const 2) (outLenBound f) x.length
          simp only [evalW, pairWord_length, outLenBound, PolyBound.eval_const] at h1 h2 h3 ⊢
          omega
        · have h1 := PolyBound.eval_add_ge ((stepBoundW f).add (stepBoundW g))
            (((PolyBound.const 2).mul (outLenBound f)).add
              ((outLenBound g).add (PolyBound.const 1))) x.length
          have h2 := PolyBound.eval_add_ge (stepBoundW f) (stepBoundW g) x.length
          have h3 := PolyBound.eval_add_ge ((PolyBound.const 2).mul (outLenBound f))
            ((outLenBound g).add (PolyBound.const 1)) x.length
          have h4 := PolyBound.eval_add_ge (outLenBound g) (PolyBound.const 1) x.length
          have h5 := PolyBound.eval_mul_eq (PolyBound.const 2) (outLenBound f) x.length
          simp only [stepsW, stepBoundW, PolyBound.eval_const] at h1 h2 h3 h4 h5 ⊢
          omega
        · simp only [queriesW, List.length_append, stepsW]; omega
        · intro q hq
          simp only [queriesW, List.mem_append] at hq
          rcases hq with hq | hq
          · exact le_trans (hqf q hq) (PolyBound.eval_maxB_left _ _ _)
          · exact le_trans (hqg q hq) (PolyBound.eval_maxB_right _ _ _)
    | comp f g =>
        rcases prog_poly_bounds_W g A x with ⟨hog, hsg, hqsg, hqg⟩
        rcases prog_poly_bounds_W f A (evalW g A x) with ⟨hof, hsf, hqsf, hqf⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact le_trans hof (le_trans ((outLenBound f).mono hog)
            (PolyBound.eval_comp_ge (outLenBound f) (outLenBound g) x.length))
        · have h1 := PolyBound.eval_add_ge (stepBoundW g)
            (((stepBoundW f).comp (outLenBound g)).add (PolyBound.const 1)) x.length
          have h2 := PolyBound.eval_add_ge ((stepBoundW f).comp (outLenBound g))
            (PolyBound.const 1) x.length
          have h3 := le_trans hsf (le_trans ((stepBoundW f).mono hog)
            (PolyBound.eval_comp_ge (stepBoundW f) (outLenBound g) x.length))
          simp only [stepsW, stepBoundW, PolyBound.eval_const] at h1 h2 ⊢
          omega
        · simp only [queriesW, List.length_append, stepsW]; omega
        · intro q hq
          simp only [queriesW, List.mem_append] at hq
          rcases hq with hq | hq
          · exact le_trans (hqg q hq) (PolyBound.eval_maxB_left _ _ _)
          · exact le_trans (hqf q hq)
              (le_trans ((qBoundW f).mono hog)
                (le_trans (PolyBound.eval_comp_ge _ _ _) (PolyBound.eval_maxB_right _ _ _)))
    | ite b t e =>
        rcases prog_poly_bounds_B b A x with ⟨hsb, hqsb, hqb⟩
        rcases prog_poly_bounds_W t A x with ⟨hot, hst, hqst, hqt⟩
        rcases prog_poly_bounds_W e A x with ⟨hoe, hse, hqse, hqe⟩
        have h1 := PolyBound.eval_add_ge (stepBoundB b)
          (((stepBoundW t).maxB (stepBoundW e)).add (PolyBound.const 1)) x.length
        have h2 := PolyBound.eval_add_ge ((stepBoundW t).maxB (stepBoundW e))
          (PolyBound.const 1) x.length
        have ht_max := PolyBound.eval_maxB_left (stepBoundW t) (stepBoundW e) x.length
        have he_max := PolyBound.eval_maxB_right (stepBoundW t) (stepBoundW e) x.length
        cases hb : evalB b A x with
        | true =>
            refine ⟨le_trans (by simpa [evalW, hb] using hot) (PolyBound.eval_maxB_left _ _ _),
              ?_, ?_, ?_⟩
            · simp only [stepsW, hb, ↓reduceIte, stepBoundW, PolyBound.eval_const] at h1 h2 ⊢
              omega
            · simp only [queriesW, hb, ↓reduceIte, List.length_append, stepsW]; omega
            · intro q hq
              simp only [queriesW, hb, ↓reduceIte, List.mem_append] at hq
              rcases hq with hq | hq
              · exact le_trans (hqb q hq) (PolyBound.eval_maxB_left _ _ _)
              · exact le_trans (hqt q hq)
                  (le_trans (PolyBound.eval_maxB_left _ _ _) (PolyBound.eval_maxB_right _ _ _))
        | false =>
            refine ⟨le_trans (by simpa [evalW, hb] using hoe) (PolyBound.eval_maxB_right _ _ _),
              ?_, ?_, ?_⟩
            · simp only [stepsW, hb, Bool.false_eq_true, ↓reduceIte, stepBoundW,
                PolyBound.eval_const] at h1 h2 ⊢
              omega
            · simp only [queriesW, hb, Bool.false_eq_true, ↓reduceIte, List.length_append,
                stepsW]
              omega
            · intro q hq
              simp only [queriesW, hb, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hq
              rcases hq with hq | hq
              · exact le_trans (hqb q hq) (PolyBound.eval_maxB_left _ _ _)
              · exact le_trans (hqe q hq)
                  (le_trans (PolyBound.eval_maxB_right _ _ _) (PolyBound.eval_maxB_right _ _ _))
    | polyPad p f =>
        rcases prog_poly_bounds_W f A x with ⟨hof, hsf, hqsf, hqf⟩
        have hp : p.eval (evalW f A x).length ≤ (p.comp (outLenBound f)).eval x.length :=
          le_trans (p.mono hof) (PolyBound.eval_comp_ge p (outLenBound f) x.length)
        refine ⟨by simpa [evalW, outLenBound] using hp, ?_, by simp only [queriesW, stepsW]; omega,
          hqf⟩
        have h1 := PolyBound.eval_add_ge (stepBoundW f)
          ((p.comp (outLenBound f)).add (PolyBound.const 1)) x.length
        have h2 := PolyBound.eval_add_ge (p.comp (outLenBound f)) (PolyBound.const 1) x.length
        simp only [stepsW, stepBoundW, PolyBound.eval_const] at h1 h2 ⊢
        omega
    | scanTally f =>
        rcases prog_poly_bounds_W f A x with ⟨hof, hsf, hqsf, hqf⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact le_trans (tallyTable_encode_len_le A (evalW f A x).length)
            (le_trans ((⟨3, 2⟩ : PolyBound).mono hof) (PolyBound.eval_comp_ge _ _ _))
        · have h1 := PolyBound.eval_add_ge (stepBoundW f)
            ((outLenBound f).add (PolyBound.const 2)) x.length
          have h2 := PolyBound.eval_add_ge (outLenBound f) (PolyBound.const 2) x.length
          simp only [stepsW, stepBoundW, PolyBound.eval_const] at h1 h2 ⊢
          omega
        · simp only [queriesW, List.length_append, List.length_map, List.length_range, stepsW]
          omega
        · intro q hq
          simp only [queriesW, List.mem_append, List.mem_map, List.mem_range] at hq
          rcases hq with hq | ⟨i, hi, rfl⟩
          · exact le_trans (hqf q hq) (PolyBound.eval_maxB_left _ _ _)
          · simp only [List.length_replicate]
            exact le_trans (Nat.lt_succ_iff.mp hi) (le_trans hof (PolyBound.eval_maxB_right _ _ _))
    | scanTallyFromTable f t =>
        rcases prog_poly_bounds_W f A x with ⟨hof, hsf, hqsf, hqf⟩
        rcases prog_poly_bounds_W t A x with ⟨hot, hst, hqst, hqt⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact le_trans (tallyTable_encode_len_le _ (evalW f A x).length)
            (le_trans ((⟨3, 2⟩ : PolyBound).mono hof) (PolyBound.eval_comp_ge _ _ _))
        · have h1 := PolyBound.eval_add_ge ((stepBoundW f).add (stepBoundW t))
            ((((outLenBound f).add (PolyBound.const 1)).mul
              ((outLenBound t).add (PolyBound.const 1))).add (PolyBound.const 1)) x.length
          have h2 := PolyBound.eval_add_ge (stepBoundW f) (stepBoundW t) x.length
          have h3 := PolyBound.eval_add_ge
            (((outLenBound f).add (PolyBound.const 1)).mul
              ((outLenBound t).add (PolyBound.const 1))) (PolyBound.const 1) x.length
          have h4 := PolyBound.eval_mul_eq ((outLenBound f).add (PolyBound.const 1))
            ((outLenBound t).add (PolyBound.const 1)) x.length
          have h5 := PolyBound.eval_add_ge (outLenBound f) (PolyBound.const 1) x.length
          have h6 := PolyBound.eval_add_ge (outLenBound t) (PolyBound.const 1) x.length
          have hmul : ((evalW f A x).length + 1) * ((evalW t A x).length + 1) ≤
              ((outLenBound f).eval x.length + 1) * ((outLenBound t).eval x.length + 1) :=
            Nat.mul_le_mul (Nat.add_le_add_right hof 1) (Nat.add_le_add_right hot 1)
          simp only [stepsW, stepBoundW, PolyBound.eval_const] at h1 h2 h3 h4 h5 h6 ⊢
          nlinarith
        · simp only [queriesW, List.length_append, stepsW]; omega
        · intro q hq
          simp only [queriesW, List.mem_append] at hq
          rcases hq with hq | hq
          · exact le_trans (hqf q hq) (PolyBound.eval_maxB_left _ _ _)
          · exact le_trans (hqt q hq) (PolyBound.eval_maxB_right _ _ _)

  /-- Joint syntactic polynomial bounds on step count, query count, and query lengths for every
  Boolean-valued oracle program. -/
  theorem prog_poly_bounds_B (p : OracleBoolProg) (A : Oracle) (x : Word) :
      stepsB p A x ≤ (stepBoundB p).eval x.length ∧
      (queriesB p A x).length ≤ stepsB p A x ∧
      ∀ q ∈ queriesB p A x, q.length ≤ (qBoundB p).eval x.length := by
    cases p with
    | bConst b =>
        exact ⟨by simp [stepsB, stepBoundB], by simp [queriesB, stepsB],
          fun q hq => by simp [queriesB] at hq⟩
    | bNot p =>
        rcases prog_poly_bounds_B p A x with ⟨hs, hqs, hq⟩
        have h1 := PolyBound.eval_add_ge (stepBoundB p) (PolyBound.const 1) x.length
        simp only [stepsB, stepBoundB, queriesB, PolyBound.eval_const] at h1 ⊢
        exact ⟨by omega, by omega, hq⟩
    | bAnd p q =>
        rcases prog_poly_bounds_B p A x with ⟨hsp, hqsp, hqp⟩
        rcases prog_poly_bounds_B q A x with ⟨hsq, hqsq, hqq⟩
        have h1 := PolyBound.eval_add_ge ((stepBoundB p).add (stepBoundB q))
          (PolyBound.const 1) x.length
        have h2 := PolyBound.eval_add_ge (stepBoundB p) (stepBoundB q) x.length
        refine ⟨by simp only [stepsB, stepBoundB, PolyBound.eval_const] at h1 h2 ⊢; omega,
          by simp only [queriesB, List.length_append, stepsB]; omega, fun u hu => ?_⟩
        simp only [queriesB, List.mem_append] at hu
        rcases hu with hu | hu
        · exact le_trans (hqp u hu) (PolyBound.eval_maxB_left _ _ _)
        · exact le_trans (hqq u hu) (PolyBound.eval_maxB_right _ _ _)
    | bOr p q =>
        rcases prog_poly_bounds_B p A x with ⟨hsp, hqsp, hqp⟩
        rcases prog_poly_bounds_B q A x with ⟨hsq, hqsq, hqq⟩
        have h1 := PolyBound.eval_add_ge ((stepBoundB p).add (stepBoundB q))
          (PolyBound.const 1) x.length
        have h2 := PolyBound.eval_add_ge (stepBoundB p) (stepBoundB q) x.length
        refine ⟨by simp only [stepsB, stepBoundB, PolyBound.eval_const] at h1 h2 ⊢; omega,
          by simp only [queriesB, List.length_append, stepsB]; omega, fun u hu => ?_⟩
        simp only [queriesB, List.mem_append] at hu
        rcases hu with hu | hu
        · exact le_trans (hqp u hu) (PolyBound.eval_maxB_left _ _ _)
        · exact le_trans (hqq u hu) (PolyBound.eval_maxB_right _ _ _)
    | bEq f g =>
        rcases prog_poly_bounds_W f A x with ⟨hof, hsf, hqsf, hqf⟩
        rcases prog_poly_bounds_W g A x with ⟨_, hsg, hqsg, hqg⟩
        have h1 := PolyBound.eval_add_ge ((stepBoundW f).add (stepBoundW g))
          ((outLenBound f).add (PolyBound.const 1)) x.length
        have h2 := PolyBound.eval_add_ge (stepBoundW f) (stepBoundW g) x.length
        have h3 := PolyBound.eval_add_ge (outLenBound f) (PolyBound.const 1) x.length
        refine ⟨by simp only [stepsB, stepBoundB, PolyBound.eval_const] at h1 h2 h3 ⊢; omega,
          by simp only [queriesB, List.length_append, stepsB]; omega, fun u hu => ?_⟩
        simp only [queriesB, List.mem_append] at hu
        rcases hu with hu | hu
        · exact le_trans (hqf u hu) (PolyBound.eval_maxB_left _ _ _)
        · exact le_trans (hqg u hu) (PolyBound.eval_maxB_right _ _ _)
    | bIsPair f =>
        rcases prog_poly_bounds_W f A x with ⟨hof, hsf, hqsf, hqf⟩
        have h1 := PolyBound.eval_add_ge (stepBoundW f)
          ((outLenBound f).add (PolyBound.const 1)) x.length
        have h2 := PolyBound.eval_add_ge (outLenBound f) (PolyBound.const 1) x.length
        exact ⟨by simp only [stepsB, stepBoundB, PolyBound.eval_const] at h1 h2 ⊢; omega,
          by simp only [queriesB, stepsB]; omega, hqf⟩
    | bLenLe f _ g =>
        rcases prog_poly_bounds_W f A x with ⟨_, hsf, hqsf, hqf⟩
        rcases prog_poly_bounds_W g A x with ⟨_, hsg, hqsg, hqg⟩
        have h1 := PolyBound.eval_add_ge ((stepBoundW f).add (stepBoundW g))
          (PolyBound.const 1) x.length
        have h2 := PolyBound.eval_add_ge (stepBoundW f) (stepBoundW g) x.length
        refine ⟨by simp only [stepsB, stepBoundB, PolyBound.eval_const] at h1 h2 ⊢; omega,
          by simp only [queriesB, List.length_append, stepsB]; omega, fun u hu => ?_⟩
        simp only [queriesB, List.mem_append] at hu
        rcases hu with hu | hu
        · exact le_trans (hqf u hu) (PolyBound.eval_maxB_left _ _ _)
        · exact le_trans (hqg u hu) (PolyBound.eval_maxB_right _ _ _)
    | bLenEq f g =>
        rcases prog_poly_bounds_W f A x with ⟨_, hsf, hqsf, hqf⟩
        rcases prog_poly_bounds_W g A x with ⟨_, hsg, hqsg, hqg⟩
        have h1 := PolyBound.eval_add_ge ((stepBoundW f).add (stepBoundW g))
          (PolyBound.const 1) x.length
        have h2 := PolyBound.eval_add_ge (stepBoundW f) (stepBoundW g) x.length
        refine ⟨by simp only [stepsB, stepBoundB, PolyBound.eval_const] at h1 h2 ⊢; omega,
          by simp only [queriesB, List.length_append, stepsB]; omega, fun u hu => ?_⟩
        simp only [queriesB, List.mem_append] at hu
        rcases hu with hu | hu
        · exact le_trans (hqf u hu) (PolyBound.eval_maxB_left _ _ _)
        · exact le_trans (hqg u hu) (PolyBound.eval_maxB_right _ _ _)
    | bAllTrue f =>
        rcases prog_poly_bounds_W f A x with ⟨hof, hsf, hqsf, hqf⟩
        have h1 := PolyBound.eval_add_ge (stepBoundW f)
          ((outLenBound f).add (PolyBound.const 1)) x.length
        have h2 := PolyBound.eval_add_ge (outLenBound f) (PolyBound.const 1) x.length
        exact ⟨by simp only [stepsB, stepBoundB, PolyBound.eval_const] at h1 h2 ⊢; omega,
          by simp only [queriesB, stepsB]; omega, hqf⟩
    | bQuery f =>
        rcases prog_poly_bounds_W f A x with ⟨hof, hsf, hqsf, hqf⟩
        have h1 := PolyBound.eval_add_ge (stepBoundW f) (PolyBound.const 1) x.length
        refine ⟨by simp only [stepsB, stepBoundB, PolyBound.eval_const] at h1 ⊢; omega,
          by simp only [queriesB, List.length_append, List.length_singleton, stepsB]; omega,
          fun u hu => ?_⟩
        simp only [queriesB, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact le_trans (hqf u hu) (PolyBound.eval_maxB_left _ _ _)
        · exact le_trans hof (PolyBound.eval_maxB_right _ _ _)
    | bMemTable w t =>
        rcases prog_poly_bounds_W w A x with ⟨_, hsw, hqsw, hqw⟩
        rcases prog_poly_bounds_W t A x with ⟨hot, hst, hqst, hqt⟩
        have h1 := PolyBound.eval_add_ge ((stepBoundW w).add (stepBoundW t))
          ((outLenBound t).add (PolyBound.const 1)) x.length
        have h2 := PolyBound.eval_add_ge (stepBoundW w) (stepBoundW t) x.length
        have h3 := PolyBound.eval_add_ge (outLenBound t) (PolyBound.const 1) x.length
        refine ⟨by simp only [stepsB, stepBoundB, PolyBound.eval_const] at h1 h2 h3 ⊢; omega,
          by simp only [queriesB, List.length_append, stepsB]; omega, fun u hu => ?_⟩
        simp only [queriesB, List.mem_append] at hu
        rcases hu with hu | hu
        · exact le_trans (hqw u hu) (PolyBound.eval_maxB_left _ _ _)
        · exact le_trans (hqt u hu) (PolyBound.eval_maxB_right _ _ _)
    | bTableSound t =>
        rcases prog_poly_bounds_W t A x with ⟨hot, hst, hqst, hqt⟩
        have h1 := PolyBound.eval_add_ge (stepBoundW t)
          ((outLenBound t).add (PolyBound.const 1)) x.length
        have h2 := PolyBound.eval_add_ge (outLenBound t) (PolyBound.const 1) x.length
        refine ⟨by simp only [stepsB, stepBoundB, PolyBound.eval_const] at h1 h2 ⊢; omega, ?_, ?_⟩
        · cases hdec : decodeWordList (evalW t A x) with
          | none => simp only [queriesB, hdec, List.append_nil, stepsB]; omega
          | some ws =>
              have hwb := (decodeWordList_entries_bound hdec).1
              simp only [queriesB, hdec, List.length_append, stepsB]
              omega
        · intro u hu
          simp only [queriesB, List.mem_append] at hu
          rcases hu with hu | hu
          · exact le_trans (hqt u hu) (PolyBound.eval_maxB_left _ _ _)
          · cases hdec : decodeWordList (evalW t A x) with
            | none => simp [hdec] at hu
            | some ws =>
                rw [hdec] at hu
                have hwb := (decodeWordList_entries_bound hdec).2 u hu
                exact le_trans hwb (le_trans hot (PolyBound.eval_maxB_right _ _ _))
    | bTableSubset t₁ t₂ =>
        rcases prog_poly_bounds_W t₁ A x with ⟨ho1, hs1, hqs1, hq1⟩
        rcases prog_poly_bounds_W t₂ A x with ⟨ho2, hs2, hqs2, hq2⟩
        have h1 := PolyBound.eval_add_ge ((stepBoundW t₁).add (stepBoundW t₂))
          (((outLenBound t₁).mul (outLenBound t₂)).add (PolyBound.const 1)) x.length
        have h2 := PolyBound.eval_add_ge (stepBoundW t₁) (stepBoundW t₂) x.length
        have h3 := PolyBound.eval_add_ge ((outLenBound t₁).mul (outLenBound t₂))
          (PolyBound.const 1) x.length
        have h4 := PolyBound.eval_mul_eq (outLenBound t₁) (outLenBound t₂) x.length
        have hmul := Nat.mul_le_mul ho1 ho2
        refine ⟨by simp only [stepsB, stepBoundB, PolyBound.eval_const] at h1 h2 h3 h4 ⊢; nlinarith,
          by simp only [queriesB, List.length_append, stepsB]; omega, fun u hu => ?_⟩
        simp only [queriesB, List.mem_append] at hu
        rcases hu with hu | hu
        · exact le_trans (hq1 u hu) (PolyBound.eval_maxB_left _ _ _)
        · exact le_trans (hq2 u hu) (PolyBound.eval_maxB_right _ _ _)
    | bComp p f =>
        rcases prog_poly_bounds_W f A x with ⟨hof, hsf, hqsf, hqf⟩
        rcases prog_poly_bounds_B p A (evalW f A x) with ⟨hsp, hqsp, hqp⟩
        have h1 := PolyBound.eval_add_ge (stepBoundW f)
          (((stepBoundB p).comp (outLenBound f)).add (PolyBound.const 1)) x.length
        have h2 := PolyBound.eval_add_ge ((stepBoundB p).comp (outLenBound f))
          (PolyBound.const 1) x.length
        have h3 := le_trans hsp (le_trans ((stepBoundB p).mono hof)
          (PolyBound.eval_comp_ge (stepBoundB p) (outLenBound f) x.length))
        refine ⟨by simp only [stepsB, stepBoundB, PolyBound.eval_const] at h1 h2 ⊢; omega,
          by simp only [queriesB, List.length_append, stepsB]; omega, fun u hu => ?_⟩
        simp only [queriesB, List.mem_append] at hu
        rcases hu with hu | hu
        · exact le_trans (hqf u hu) (PolyBound.eval_maxB_left _ _ _)
        · exact le_trans (hqp u hu)
            (le_trans ((qBoundB p).mono hof)
              (le_trans (PolyBound.eval_comp_ge _ _ _) (PolyBound.eval_maxB_right _ _ _)))
end

private theorem tallyTable_congr {A B : Oracle} {m : Nat}
    (h : ∀ i, i < m + 1 → A (List.replicate i true) = B (List.replicate i true)) :
    tallyTable A m = tallyTable B m := by
  unfold tallyTable
  apply List.filterMap_congr
  intro i hi
  rw [h i (List.mem_range.mp hi)]

mutual
  /-- Query-trace agreement locality for word-valued oracle programs: if two oracles agree on all
  queries made by `f` under `A`, then `f` produces the exact same output and query trace under
  `B`. -/
  theorem evalW_congr_of_agree_on_queries (f : OracleWordProg) (A B : Oracle) (x : Word)
      (h : ∀ q ∈ queriesW f A x, A q = B q) :
      evalW f A x = evalW f B x ∧ queriesW f A x = queriesW f B x := by
    cases f with
    | id => exact ⟨rfl, rfl⟩
    | const w => exact ⟨rfl, rfl⟩
    | fst f =>
        rcases evalW_congr_of_agree_on_queries f A B x h with ⟨he, hq⟩
        exact ⟨by simp [evalW, he], hq⟩
    | snd f =>
        rcases evalW_congr_of_agree_on_queries f A B x h with ⟨he, hq⟩
        exact ⟨by simp [evalW, he], hq⟩
    | pair f g =>
        rcases evalW_congr_of_agree_on_queries f A B x
          (fun q hq => h q (List.mem_append_left _ hq)) with ⟨hef, hqf⟩
        rcases evalW_congr_of_agree_on_queries g A B x
          (fun q hq => h q (List.mem_append_right _ hq)) with ⟨heg, hqg⟩
        exact ⟨by simp [evalW, hef, heg], by simp [queriesW, hqf, hqg]⟩
    | comp f g =>
        rcases evalW_congr_of_agree_on_queries g A B x
          (fun q hq => h q (List.mem_append_left _ hq)) with ⟨heg, hqg⟩
        rcases evalW_congr_of_agree_on_queries f A B (evalW g A x)
          (fun q hq => h q (List.mem_append_right _ hq)) with ⟨hef, hqf⟩
        exact ⟨by simp only [evalW, ← heg, hef], by simp only [queriesW, ← heg, hqg, hqf]⟩
    | ite b t e =>
        rcases evalB_congr_of_agree_on_queries b A B x
          (fun q hq => h q (List.mem_append_left _ hq)) with ⟨heb, hqb⟩
        cases hb : evalB b A x with
        | true =>
            have hbt : evalB b B x = true := heb.symm.trans hb
            rcases evalW_congr_of_agree_on_queries t A B x (fun q hq =>
              h q (by simp [queriesW, hb, hq])) with ⟨het, hqt⟩
            exact ⟨by simp [evalW, hb, hbt, het], by simp [queriesW, hb, hbt, hqb, hqt]⟩
        | false =>
            have hbf : evalB b B x = false := heb.symm.trans hb
            rcases evalW_congr_of_agree_on_queries e A B x (fun q hq =>
              h q (by simp [queriesW, hb, hq])) with ⟨hee, hqe⟩
            exact ⟨by simp [evalW, hb, hbf, hee], by simp [queriesW, hb, hbf, hqb, hqe]⟩
    | polyPad p f =>
        rcases evalW_congr_of_agree_on_queries f A B x h with ⟨he, hq⟩
        exact ⟨by simp [evalW, he], hq⟩
    | scanTally f =>
        rcases evalW_congr_of_agree_on_queries f A B x
          (fun q hq => h q (List.mem_append_left _ hq)) with ⟨hef, hqf⟩
        have htab : tallyTable A (evalW f A x).length = tallyTable B (evalW f A x).length :=
          tallyTable_congr fun i hi =>
            h (List.replicate i true)
              (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
        exact ⟨by simp only [evalW, ← hef, htab], by simp only [queriesW, ← hef, hqf]⟩
    | scanTallyFromTable f t =>
        rcases evalW_congr_of_agree_on_queries f A B x
          (fun q hq => h q (List.mem_append_left _ hq)) with ⟨hef, hqf⟩
        rcases evalW_congr_of_agree_on_queries t A B x
          (fun q hq => h q (List.mem_append_right _ hq)) with ⟨het, hqt⟩
        exact ⟨by simp [evalW, hef, het], by simp [queriesW, hqf, hqt]⟩

  /-- Query-trace agreement locality for Boolean-valued oracle programs. -/
  theorem evalB_congr_of_agree_on_queries (p : OracleBoolProg) (A B : Oracle) (x : Word)
      (h : ∀ q ∈ queriesB p A x, A q = B q) :
      evalB p A x = evalB p B x ∧ queriesB p A x = queriesB p B x := by
    cases p with
    | bConst b => exact ⟨rfl, rfl⟩
    | bNot p =>
        rcases evalB_congr_of_agree_on_queries p A B x h with ⟨he, hq⟩
        exact ⟨by simp [evalB, he], hq⟩
    | bAnd p q =>
        rcases evalB_congr_of_agree_on_queries p A B x
          (fun u hu => h u (List.mem_append_left _ hu)) with ⟨hep, hqp⟩
        rcases evalB_congr_of_agree_on_queries q A B x
          (fun u hu => h u (List.mem_append_right _ hu)) with ⟨heq, hqq⟩
        exact ⟨by simp [evalB, hep, heq], by simp [queriesB, hqp, hqq]⟩
    | bOr p q =>
        rcases evalB_congr_of_agree_on_queries p A B x
          (fun u hu => h u (List.mem_append_left _ hu)) with ⟨hep, hqp⟩
        rcases evalB_congr_of_agree_on_queries q A B x
          (fun u hu => h u (List.mem_append_right _ hu)) with ⟨heq, hqq⟩
        exact ⟨by simp [evalB, hep, heq], by simp [queriesB, hqp, hqq]⟩
    | bEq f g =>
        rcases evalW_congr_of_agree_on_queries f A B x
          (fun u hu => h u (List.mem_append_left _ hu)) with ⟨hef, hqf⟩
        rcases evalW_congr_of_agree_on_queries g A B x
          (fun u hu => h u (List.mem_append_right _ hu)) with ⟨heg, hqg⟩
        exact ⟨by simp [evalB, hef, heg], by simp [queriesB, hqf, hqg]⟩
    | bIsPair f =>
        rcases evalW_congr_of_agree_on_queries f A B x h with ⟨he, hq⟩
        exact ⟨by simp [evalB, he], hq⟩
    | bLenLe f pb g =>
        rcases evalW_congr_of_agree_on_queries f A B x
          (fun u hu => h u (List.mem_append_left _ hu)) with ⟨hef, hqf⟩
        rcases evalW_congr_of_agree_on_queries g A B x
          (fun u hu => h u (List.mem_append_right _ hu)) with ⟨heg, hqg⟩
        exact ⟨by simp [evalB, hef, heg], by simp [queriesB, hqf, hqg]⟩
    | bLenEq f g =>
        rcases evalW_congr_of_agree_on_queries f A B x
          (fun u hu => h u (List.mem_append_left _ hu)) with ⟨hef, hqf⟩
        rcases evalW_congr_of_agree_on_queries g A B x
          (fun u hu => h u (List.mem_append_right _ hu)) with ⟨heg, hqg⟩
        exact ⟨by simp [evalB, hef, heg], by simp [queriesB, hqf, hqg]⟩
    | bAllTrue f =>
        rcases evalW_congr_of_agree_on_queries f A B x h with ⟨he, hq⟩
        exact ⟨by simp [evalB, he], hq⟩
    | bQuery f =>
        rcases evalW_congr_of_agree_on_queries f A B x
          (fun u hu => h u (List.mem_append_left _ hu)) with ⟨hef, hqf⟩
        have hq0 : A (evalW f A x) = B (evalW f A x) :=
          h (evalW f A x) (List.mem_append_right _ (List.mem_singleton_self _))
        exact ⟨by simp [evalB, ← hef, hq0], by simp [queriesB, hef, hqf]⟩
    | bMemTable w t =>
        rcases evalW_congr_of_agree_on_queries w A B x
          (fun u hu => h u (List.mem_append_left _ hu)) with ⟨hew, hqw⟩
        rcases evalW_congr_of_agree_on_queries t A B x
          (fun u hu => h u (List.mem_append_right _ hu)) with ⟨het, hqt⟩
        exact ⟨by simp [evalB, hew, het], by simp [queriesB, hqw, hqt]⟩
    | bTableSound t =>
        rcases evalW_congr_of_agree_on_queries t A B x
          (fun u hu => h u (List.mem_append_left _ hu)) with ⟨het, hqt⟩
        cases hdec : decodeWordList (evalW t A x) with
        | none =>
            exact ⟨by simp [evalB, ← het, hdec], by simp [queriesB, ← het, hdec, hqt]⟩
        | some ws =>
            have hsub : ∀ v ∈ ws, A v = B v := fun v hv =>
              h v (by simp [queriesB, hdec, hv])
            have hall : ws.all A = ws.all B := by
              clear hdec h
              induction ws with
              | nil => rfl
              | cons u us ih =>
                  simp [hsub u (List.mem_cons_self ..),
                    ih (fun v hv => hsub v (List.mem_cons_of_mem _ hv))]
            exact ⟨by simp [evalB, ← het, hdec, hall], by simp [queriesB, ← het, hdec, hqt]⟩
    | bTableSubset t₁ t₂ =>
        rcases evalW_congr_of_agree_on_queries t₁ A B x
          (fun u hu => h u (List.mem_append_left _ hu)) with ⟨he1, hq1⟩
        rcases evalW_congr_of_agree_on_queries t₂ A B x
          (fun u hu => h u (List.mem_append_right _ hu)) with ⟨he2, hq2⟩
        exact ⟨by simp [evalB, he1, he2], by simp [queriesB, hq1, hq2]⟩
    | bComp p f =>
        rcases evalW_congr_of_agree_on_queries f A B x
          (fun u hu => h u (List.mem_append_left _ hu)) with ⟨hef, hqf⟩
        rcases evalB_congr_of_agree_on_queries p A B (evalW f A x)
          (fun u hu => h u (List.mem_append_right _ hu)) with ⟨hep, hqp⟩
        exact ⟨by simp only [evalB, ← hef, hep], by simp only [queriesB, ← hef, hqf, hqp]⟩
end

/-- If oracles `A` and `B` agree on all strings of length `≤ (qBoundB p).eval x.length`, then
`evalB p A x = evalB p B x`. -/
theorem evalB_congr_of_agree_upto (p : OracleBoolProg) (A B : Oracle) (x : Word)
    (h : ∀ q : Word, q.length ≤ (qBoundB p).eval x.length → A q = B q) :
    evalB p A x = evalB p B x :=
  (evalB_congr_of_agree_on_queries p A B x fun q hq =>
    h q ((prog_poly_bounds_B p A x).2.2 q hq)).1

mutual
  /-- Purely syntactic compiler eliminating all oracle queries in a word-valued program `f` by
  reading answers from the second component of `pairWord x (encodeWordList T)`. -/
  def substTableW : OracleWordProg → OracleWordProg
    | .id => .fst .id
    | .const w => .const w
    | .fst f => .fst (substTableW f)
    | .snd f => .snd (substTableW f)
    | .pair f g => .pair (substTableW f) (substTableW g)
    | .comp f g => .comp (substTableW f) (.pair (substTableW g) (.snd .id))
    | .ite b t e => .ite (substTableB b) (substTableW t) (substTableW e)
    | .polyPad p f => .polyPad p (substTableW f)
    | .scanTally f => .scanTallyFromTable (substTableW f) (.snd .id)
    | .scanTallyFromTable f t => .scanTallyFromTable (substTableW f) (substTableW t)

  /-- Purely syntactic compiler eliminating all oracle queries in a Boolean-valued program `p` by
  reading answers from the second component of `pairWord x (encodeWordList T)`. -/
  def substTableB : OracleBoolProg → OracleBoolProg
    | .bConst b => .bConst b
    | .bNot p => .bNot (substTableB p)
    | .bAnd p q => .bAnd (substTableB p) (substTableB q)
    | .bOr p q => .bOr (substTableB p) (substTableB q)
    | .bEq f g => .bEq (substTableW f) (substTableW g)
    | .bIsPair f => .bIsPair (substTableW f)
    | .bLenLe f p g => .bLenLe (substTableW f) p (substTableW g)
    | .bLenEq f g => .bLenEq (substTableW f) (substTableW g)
    | .bAllTrue f => .bAllTrue (substTableW f)
    | .bQuery f => .bMemTable (substTableW f) (.snd .id)
    | .bMemTable w t => .bMemTable (substTableW w) (substTableW t)
    | .bTableSound t => .bTableSubset (substTableW t) (.snd .id)
    | .bTableSubset t₁ t₂ => .bTableSubset (substTableW t₁) (substTableW t₂)
    | .bComp p f => .bComp (substTableB p) (.pair (substTableW f) (.snd .id))
end

mutual
  /-- `substTableW f` makes literally zero oracle queries under every oracle and input. -/
  theorem substTableW_queries_nil (f : OracleWordProg) (A' : Oracle) (u : Word) :
      queriesW (substTableW f) A' u = [] := by
    cases f with
    | id => rfl
    | const _ => rfl
    | fst f => exact substTableW_queries_nil f A' u
    | snd f => exact substTableW_queries_nil f A' u
    | pair f g =>
        simp [substTableW, queriesW, substTableW_queries_nil f, substTableW_queries_nil g]
    | comp f g =>
        simp [substTableW, queriesW, substTableW_queries_nil f, substTableW_queries_nil g]
    | ite b t e =>
        simp only [substTableW, queriesW, substTableB_queries_nil b, List.nil_append]
        split_ifs
        · exact substTableW_queries_nil t A' u
        · exact substTableW_queries_nil e A' u
    | polyPad _ f => exact substTableW_queries_nil f A' u
    | scanTally f => simp [substTableW, queriesW, substTableW_queries_nil f]
    | scanTallyFromTable f t =>
        simp [substTableW, queriesW, substTableW_queries_nil f, substTableW_queries_nil t]

  /-- `substTableB p` makes literally zero oracle queries under every oracle and input. -/
  theorem substTableB_queries_nil (p : OracleBoolProg) (A' : Oracle) (u : Word) :
      queriesB (substTableB p) A' u = [] := by
    cases p with
    | bConst _ => rfl
    | bNot p => exact substTableB_queries_nil p A' u
    | bAnd p q =>
        simp [substTableB, queriesB, substTableB_queries_nil p, substTableB_queries_nil q]
    | bOr p q =>
        simp [substTableB, queriesB, substTableB_queries_nil p, substTableB_queries_nil q]
    | bEq f g =>
        simp [substTableB, queriesB, substTableW_queries_nil f, substTableW_queries_nil g]
    | bIsPair f => exact substTableW_queries_nil f A' u
    | bLenLe f _ g =>
        simp [substTableB, queriesB, substTableW_queries_nil f, substTableW_queries_nil g]
    | bLenEq f g =>
        simp [substTableB, queriesB, substTableW_queries_nil f, substTableW_queries_nil g]
    | bAllTrue f => exact substTableW_queries_nil f A' u
    | bQuery f => simp [substTableB, queriesB, queriesW, substTableW_queries_nil f]
    | bMemTable w t =>
        simp [substTableB, queriesB, substTableW_queries_nil w, substTableW_queries_nil t]
    | bTableSound t => simp [substTableB, queriesB, queriesW, substTableW_queries_nil t]
    | bTableSubset t₁ t₂ =>
        simp [substTableB, queriesB, substTableW_queries_nil t₁, substTableW_queries_nil t₂]
    | bComp p f =>
        simp [substTableB, queriesB, queriesW, substTableW_queries_nil f,
          substTableB_queries_nil p]
end

mutual
  /-- Exact table-substitution soundness for word-valued oracle programs: whenever `T` agrees
  with `A` on every query in `queriesW f A x`, running `substTableW f` under ANY oracle `A'` on
  `pairWord x (encodeWordList T)` returns `evalW f A x`. -/
  theorem evalW_substTable_of_agree (f : OracleWordProg) (A A' : Oracle) (x : Word)
      (T : List Word) (h : ∀ q ∈ queriesW f A x, decide (q ∈ T) = A q) :
      evalW (substTableW f) A' (pairWord x (encodeWordList T)) = evalW f A x := by
    cases f with
    | id => simp [substTableW, evalW, unpairWord_pairWord]
    | const w => rfl
    | fst f =>
        simp [substTableW, evalW, evalW_substTable_of_agree f A A' x T h]
    | snd f =>
        simp [substTableW, evalW, evalW_substTable_of_agree f A A' x T h]
    | pair f g =>
        have hf := evalW_substTable_of_agree f A A' x T
          (fun q hq => h q (List.mem_append_left _ hq))
        have hg := evalW_substTable_of_agree g A A' x T
          (fun q hq => h q (List.mem_append_right _ hq))
        simp [substTableW, evalW, hf, hg]
    | comp f g =>
        have hg := evalW_substTable_of_agree g A A' x T
          (fun q hq => h q (List.mem_append_left _ hq))
        have hf := evalW_substTable_of_agree f A A' (evalW g A x) T
          (fun q hq => h q (List.mem_append_right _ hq))
        simp [substTableW, evalW, unpairWord_pairWord, hg, hf]
    | ite b t e =>
        have hb := evalB_substTable_of_agree b A A' x T
          (fun q hq => h q (List.mem_append_left _ hq))
        simp only [substTableW, evalW, hb]
        cases hbv : evalB b A x with
        | true =>
            exact evalW_substTable_of_agree t A A' x T
              (fun q hq => h q (by simp [queriesW, hbv, hq]))
        | false =>
            exact evalW_substTable_of_agree e A A' x T
              (fun q hq => h q (by simp [queriesW, hbv, hq]))
    | polyPad p f =>
        simp [substTableW, evalW, evalW_substTable_of_agree f A A' x T h]
    | scanTally f =>
        have hf := evalW_substTable_of_agree f A A' x T
          (fun q hq => h q (List.mem_append_left _ hq))
        have htab : tallyTable (memTableFn (encodeWordList T)) (evalW f A x).length =
            tallyTable A (evalW f A x).length :=
          tallyTable_congr fun i hi => by
            rw [memTableFn_encodeWordList]
            exact h (List.replicate i true)
              (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
        simp [substTableW, evalW, unpairWord_pairWord, hf, htab]
    | scanTallyFromTable f t =>
        have hf := evalW_substTable_of_agree f A A' x T
          (fun q hq => h q (List.mem_append_left _ hq))
        have ht := evalW_substTable_of_agree t A A' x T
          (fun q hq => h q (List.mem_append_right _ hq))
        simp [substTableW, evalW, hf, ht]

  /-- Exact table-substitution soundness for Boolean-valued oracle programs. -/
  theorem evalB_substTable_of_agree (p : OracleBoolProg) (A A' : Oracle) (x : Word)
      (T : List Word) (h : ∀ q ∈ queriesB p A x, decide (q ∈ T) = A q) :
      evalB (substTableB p) A' (pairWord x (encodeWordList T)) = evalB p A x := by
    cases p with
    | bConst b => rfl
    | bNot p =>
        simp [substTableB, evalB, evalB_substTable_of_agree p A A' x T h]
    | bAnd p q =>
        have hp := evalB_substTable_of_agree p A A' x T
          (fun u hu => h u (List.mem_append_left _ hu))
        have hq := evalB_substTable_of_agree q A A' x T
          (fun u hu => h u (List.mem_append_right _ hu))
        simp [substTableB, evalB, hp, hq]
    | bOr p q =>
        have hp := evalB_substTable_of_agree p A A' x T
          (fun u hu => h u (List.mem_append_left _ hu))
        have hq := evalB_substTable_of_agree q A A' x T
          (fun u hu => h u (List.mem_append_right _ hu))
        simp [substTableB, evalB, hp, hq]
    | bEq f g =>
        have hf := evalW_substTable_of_agree f A A' x T
          (fun u hu => h u (List.mem_append_left _ hu))
        have hg := evalW_substTable_of_agree g A A' x T
          (fun u hu => h u (List.mem_append_right _ hu))
        simp [substTableB, evalB, hf, hg]
    | bIsPair f =>
        simp [substTableB, evalB, evalW_substTable_of_agree f A A' x T h]
    | bLenLe f pb g =>
        have hf := evalW_substTable_of_agree f A A' x T
          (fun u hu => h u (List.mem_append_left _ hu))
        have hg := evalW_substTable_of_agree g A A' x T
          (fun u hu => h u (List.mem_append_right _ hu))
        simp [substTableB, evalB, hf, hg]
    | bLenEq f g =>
        have hf := evalW_substTable_of_agree f A A' x T
          (fun u hu => h u (List.mem_append_left _ hu))
        have hg := evalW_substTable_of_agree g A A' x T
          (fun u hu => h u (List.mem_append_right _ hu))
        simp [substTableB, evalB, hf, hg]
    | bAllTrue f =>
        simp [substTableB, evalB, evalW_substTable_of_agree f A A' x T h]
    | bQuery f =>
        have hf := evalW_substTable_of_agree f A A' x T
          (fun u hu => h u (List.mem_append_left _ hu))
        have hq := h (evalW f A x) (List.mem_append_right _ (List.mem_singleton_self _))
        simp [substTableB, evalB, evalW, unpairWord_pairWord, hf, hq]
    | bMemTable w t =>
        have hw := evalW_substTable_of_agree w A A' x T
          (fun u hu => h u (List.mem_append_left _ hu))
        have ht := evalW_substTable_of_agree t A A' x T
          (fun u hu => h u (List.mem_append_right _ hu))
        simp [substTableB, evalB, hw, ht]
    | bTableSound t =>
        have ht := evalW_substTable_of_agree t A A' x T
          (fun u hu => h u (List.mem_append_left _ hu))
        simp only [substTableB, evalB, evalW, unpairWord_pairWord, Option.map_some,
          Option.getD_some, decodeWordList_encodeWordList, ht]
        cases hdec : decodeWordList (evalW t A x) with
        | none => rfl
        | some ws =>
            have hsub : ∀ u ∈ ws, decide (u ∈ T) = A u := fun u hu =>
              h u (by simp [queriesB, hdec, hu])
            clear ht h hdec
            induction ws with
            | nil => rfl
            | cons u us ih =>
                simp [hsub u (List.mem_cons_self ..),
                  ih (fun v hv => hsub v (List.mem_cons_of_mem _ hv))]
    | bTableSubset t₁ t₂ =>
        have h1 := evalW_substTable_of_agree t₁ A A' x T
          (fun u hu => h u (List.mem_append_left _ hu))
        have h2 := evalW_substTable_of_agree t₂ A A' x T
          (fun u hu => h u (List.mem_append_right _ hu))
        simp [substTableB, evalB, h1, h2]
    | bComp p f =>
        have hf := evalW_substTable_of_agree f A A' x T
          (fun u hu => h u (List.mem_append_left _ hu))
        have hp := evalB_substTable_of_agree p A A' (evalW f A x) T
          (fun u hu => h u (List.mem_append_right _ hu))
        simp [substTableB, evalB, evalW, unpairWord_pairWord, hf, hp]
end

/-- Flagship table-substitution theorem: whenever `T` is exact for oracle `A` up to
`(qBoundB p).eval x.length`, the query-free program `substTableB p` evaluated under `emptyOracle`
on `pairWord x (encodeWordList T)` agrees identically with `evalB p A x`. -/
theorem eval_substTable_eq (p : OracleBoolProg) (A : Oracle) (x : Word) (T : List Word)
    (hT : tableExact A ((qBoundB p).eval x.length) T) :
    evalB (substTableB p) emptyOracle (pairWord x (encodeWordList T)) = evalB p A x := by
  apply evalB_substTable_of_agree p A emptyOracle x T
  intro q hq
  have hlen : q.length ≤ (qBoundB p).eval x.length := (prog_poly_bounds_B p A x).2.2 q hq
  cases hAq : A q with
  | true =>
      have hm : q ∈ T := (tableExact_mem_iff hT hlen).mpr hAq
      simp [hm]
  | false =>
      have hm : q ∉ T := fun hm => by
        have ht := (tableExact_mem_iff hT hlen).mp hm
        rw [hAq] at ht
        cases ht
      simp [hm]

/-- Compiles any `emptyOracle` Boolean program into an oracle-independent program producing the
exact same output under every oracle `S`. -/
def stripOraclesB (p : OracleBoolProg) : OracleBoolProg :=
  .bComp (substTableB p) (.pair .id (.const (encodeWordList [])))

/-- `stripOraclesB p` under any oracle `S` agrees identically with `p` under `emptyOracle`. -/
theorem evalB_stripOraclesB (p : OracleBoolProg) (S : Oracle) (x : Word) :
    evalB (stripOraclesB p) S x = evalB p emptyOracle x := by
  simp only [stripOraclesB, evalB, evalW]
  exact evalB_substTable_of_agree p emptyOracle S x [] (fun _ _ => rfl)

/-! ## Section 5: Concrete Relativized Polynomial Hierarchy (`InP`, `InSigmaP`, `InPiP`, `InPH`) -/

/-- Relativized deterministic polynomial time `P^A`: decided by a uniform `OracleBoolProg`. -/
def InP (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ p : OracleBoolProg, ∀ x : Word, evalB p A x = L x

mutual
  /-- Relativized `Σ_k^P(A)` via `k` alternating polynomial-length bounded quantifiers over `InP`. -/
  def InSigmaP : Nat → Oracle → (Word → Bool) → Prop
    | 0, A, L => InP A L
    | k + 1, A, L =>
        ∃ (pb : PolyBound) (M : Word → Bool),
          InPiP k A M ∧
          ∀ x : Word, L x = true ↔
            ∃ y : Word, y.length ≤ pb.eval x.length ∧ M (pairWord x y) = true

  /-- Relativized `Π_k^P(A)` via `k` alternating polynomial-length bounded quantifiers over `InP`. -/
  def InPiP : Nat → Oracle → (Word → Bool) → Prop
    | 0, A, L => InP A L
    | k + 1, A, L =>
        ∃ (pb : PolyBound) (M : Word → Bool),
          InSigmaP k A M ∧
          ∀ x : Word, L x = true ↔
            ∀ y : Word, y.length ≤ pb.eval x.length → M (pairWord x y) = true
end

/-- Relativized nondeterministic polynomial time `NP^A = Σ_1^P(A)`. -/
abbrev InNP (A : Oracle) (L : Word → Bool) : Prop := InSigmaP 1 A L

/-- Relativized co-nondeterministic polynomial time `co-NP^A = Π_1^P(A)`. -/
abbrev InCoNP (A : Oracle) (L : Word → Bool) : Prop := InPiP 1 A L

/-- Relativized Polynomial Hierarchy `PH(A) = ⋃_k Σ_k^P(A)`. -/
def InPH (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ k : Nat, InSigmaP k A L

/-- `InP A` is closed under Boolean complement. -/
theorem inP_compLang {A : Oracle} {L : Word → Bool} (h : InP A L) :
    InP A (compLang L) := by
  rcases h with ⟨p, hp⟩
  exact ⟨.bNot p, fun x => by simp [evalB, hp, compLang]⟩

/-- `InP A` is closed under conjunction. -/
theorem inP_and {A : Oracle} {L₁ L₂ : Word → Bool} (h₁ : InP A L₁) (h₂ : InP A L₂) :
    InP A (fun x => L₁ x && L₂ x) := by
  rcases h₁ with ⟨p₁, hp₁⟩
  rcases h₂ with ⟨p₂, hp₂⟩
  exact ⟨.bAnd p₁ p₂, fun x => by simp [evalB, hp₁, hp₂]⟩

/-- `InP A` is closed under disjunction. -/
theorem inP_or {A : Oracle} {L₁ L₂ : Word → Bool} (h₁ : InP A L₁) (h₂ : InP A L₂) :
    InP A (fun x => L₁ x || L₂ x) := by
  rcases h₁ with ⟨p₁, hp₁⟩
  rcases h₂ with ⟨p₂, hp₂⟩
  exact ⟨.bOr p₁ p₂, fun x => by simp [evalB, hp₁, hp₂]⟩

/-- `InP A` is closed under precomposition by any `OracleWordProg`. -/
theorem inP_precomp {A : Oracle} {L : Word → Bool} (h : InP A L) (f : OracleWordProg) :
    InP A (fun x => L (evalW f A x)) := by
  rcases h with ⟨p, hp⟩
  exact ⟨.bComp p f, fun x => by simp [evalB, hp]⟩

/-- Every unrelativized `InP emptyOracle` language belongs to `InP S` for every oracle `S`. -/
theorem inP_empty_to_oracle {L : Word → Bool} (h : InP emptyOracle L) (S : Oracle) :
    InP S L := by
  rcases h with ⟨p, hp⟩
  exact ⟨stripOraclesB p, fun x => (evalB_stripOraclesB p S x).trans (hp x)⟩

/-- Complement duality: `L ∈ Π_k^P(A) ↔ compLang L ∈ Σ_k^P(A)`. -/
theorem inPiP_iff_compLang_inSigmaP :
    ∀ (k : Nat) (A : Oracle) (L : Word → Bool),
      InPiP k A L ↔ InSigmaP k A (compLang L)
  | 0, A, L =>
      ⟨fun h => inP_compLang h, fun h => by
        change InP A L
        simpa [compLang_compLang] using inP_compLang h⟩
  | k + 1, A, L => by
      constructor
      · rintro ⟨pb, M, hM, hspec⟩
        refine ⟨pb, compLang M, ?_, fun x => ?_⟩
        · exact (inPiP_iff_compLang_inSigmaP k A (compLang M)).mpr (by simpa using hM)
        · simp only [compLang, Bool.not_eq_true', Bool.eq_false_iff]
          rw [ne_eq, hspec x]
          constructor
          · intro hnot
            by_contra hno
            apply hnot
            intro y hy
            cases hMval : M (pairWord x y) with
            | true => rfl
            | false =>
                exfalso
                exact hno ⟨y, hy, by simp [hMval]⟩
          · rintro ⟨y, hy, hMy⟩ hall
            have ht := hall y hy
            simp [ht] at hMy
      · rintro ⟨pb, M, hM, hspec⟩
        refine ⟨pb, compLang M, ?_, fun x => ?_⟩
        · exact (inPiP_iff_compLang_inSigmaP k A M).mp hM
        · have hx := hspec x
          simp only [compLang, Bool.not_eq_true', Bool.eq_false_iff] at hx
          constructor
          · intro hL y hy
            cases hMval : M (pairWord x y) with
            | false => simp [compLang, hMval]
            | true =>
                exfalso
                have hne : L x ≠ true := hx.mpr ⟨y, hy, hMval⟩
                exact hne hL
          · intro hall
            by_contra hne
            rcases hx.mp hne with ⟨y, hy, hMy⟩
            have hc := hall y hy
            simp [compLang, hMy] at hc

/-- Dual form of complement duality: `L ∈ Σ_k^P(A) ↔ compLang L ∈ Π_k^P(A)`. -/
theorem inSigmaP_iff_compLang_inPiP (k : Nat) (A : Oracle) (L : Word → Bool) :
    InSigmaP k A L ↔ InPiP k A (compLang L) := by
  simpa [compLang_compLang] using (inPiP_iff_compLang_inSigmaP k A (compLang L)).symm

/-- Unrelativized `Σ_k^P(∅)` and `Π_k^P(∅)` embed into `Σ_k^P(S)` and `Π_k^P(S)` for every
oracle `S`. -/
theorem inSigmaP_and_inPiP_empty_to_oracle :
    ∀ (k : Nat) (S : Oracle),
      (∀ L, InSigmaP k emptyOracle L → InSigmaP k S L) ∧
      (∀ L, InPiP k emptyOracle L → InPiP k S L)
  | 0, S => ⟨fun _ h => inP_empty_to_oracle h S, fun _ h => inP_empty_to_oracle h S⟩
  | k + 1, S => by
      rcases inSigmaP_and_inPiP_empty_to_oracle k S with ⟨ihS, ihP⟩
      refine ⟨fun L ⟨pb, M, hM, hspec⟩ => ⟨pb, M, ihP M hM, hspec⟩,
        fun L ⟨pb, M, hM, hspec⟩ => ⟨pb, M, ihS M hM, hspec⟩⟩

/-- Unrelativized `Σ_k^P(∅)` embeds into `Σ_k^P(S)` for every oracle `S`. -/
theorem inSigmaP_empty_to_oracle {k : Nat} {L : Word → Bool}
    (h : InSigmaP k emptyOracle L) (S : Oracle) : InSigmaP k S L :=
  (inSigmaP_and_inPiP_empty_to_oracle k S).1 L h

/-- Unrelativized `Π_k^P(∅)` embeds into `Π_k^P(S)` for every oracle `S`. -/
theorem inPiP_empty_to_oracle {k : Nat} {L : Word → Bool}
    (h : InPiP k emptyOracle L) (S : Oracle) : InPiP k S L :=
  (inSigmaP_and_inPiP_empty_to_oracle k S).2 L h

/-- Pointwise closure of `InSigmaP k A` and `InPiP k A` under `OracleWordProg` precomposition,
Boolean conjunction, and Boolean disjunction, proved by joint induction on `k`. -/
theorem inHierarchy_closures :
    ∀ (k : Nat) (A : Oracle),
      (∀ L (f : OracleWordProg), InSigmaP k A L → InSigmaP k A (fun x => L (evalW f A x))) ∧
      (∀ L (f : OracleWordProg), InPiP k A L → InPiP k A (fun x => L (evalW f A x))) ∧
      (∀ L₁ L₂, InSigmaP k A L₁ → InSigmaP k A L₂ → InSigmaP k A (fun x => L₁ x && L₂ x)) ∧
      (∀ L₁ L₂, InPiP k A L₁ → InPiP k A L₂ → InPiP k A (fun x => L₁ x && L₂ x)) ∧
      (∀ L₁ L₂, InSigmaP k A L₁ → InSigmaP k A L₂ → InSigmaP k A (fun x => L₁ x || L₂ x)) ∧
      (∀ L₁ L₂, InPiP k A L₁ → InPiP k A L₂ → InPiP k A (fun x => L₁ x || L₂ x)) ∧
      (∀ L, InP A L → InSigmaP k A L) ∧
      (∀ L, InP A L → InPiP k A L)
  | 0, A =>
      ⟨fun _ f h => inP_precomp h f, fun _ f h => inP_precomp h f,
       fun _ _ h₁ h₂ => inP_and h₁ h₂, fun _ _ h₁ h₂ => inP_and h₁ h₂,
       fun _ _ h₁ h₂ => inP_or h₁ h₂, fun _ _ h₁ h₂ => inP_or h₁ h₂,
       fun _ h => h, fun _ h => h⟩
  | k + 1, A => by
      rcases inHierarchy_closures k A with
        ⟨ihPreS, ihPreP, ihAndS, ihAndP, ihOrS, ihOrP, ihPS, ihPP⟩
      have hPreS : ∀ L (f : OracleWordProg),
          InSigmaP (k + 1) A L → InSigmaP (k + 1) A (fun x => L (evalW f A x)) := by
        intro L f ⟨pb, M, hM, hspec⟩
        let pb' := pb.comp (outLenBound f)
        let gLen : OracleBoolProg := .bLenLe (.snd .id) pb (.comp f (.fst .id))
        let gArg : OracleWordProg := .pair (.comp f (.fst .id)) (.snd .id)
        let M' : Word → Bool := fun z => evalB gLen A z && M (evalW gArg A z)
        have hM' : InPiP k A M' :=
          ihAndP _ _ (ihPP _ ⟨gLen, fun _ => rfl⟩) (ihPreP M gArg hM)
        refine ⟨pb', M', hM', fun x => ?_⟩
        rw [hspec (evalW f A x)]
        constructor
        · rintro ⟨y, hy, hMy⟩
          have hfx := (prog_poly_bounds_W f A x).1
          have hy' : y.length ≤ pb'.eval x.length :=
            le_trans hy (le_trans (pb.mono hfx) (PolyBound.eval_comp_ge pb (outLenBound f) x.length))
          refine ⟨y, hy', ?_⟩
          simp [M', gLen, gArg, evalB, evalW, unpairWord_pairWord, hy, hMy]
        · rintro ⟨y, _, hMy'⟩
          simp only [M', gLen, gArg, evalB, evalW, unpairWord_pairWord, Option.map_some,
            Option.getD_some, Bool.and_eq_true, decide_eq_true_eq] at hMy'
          exact ⟨y, hMy'.1, hMy'.2⟩
      have hPreP : ∀ L (f : OracleWordProg),
          InPiP (k + 1) A L → InPiP (k + 1) A (fun x => L (evalW f A x)) := by
        intro L f hL
        have hc := hPreS (compLang L) f ((inPiP_iff_compLang_inSigmaP (k + 1) A L).mp hL)
        exact (inPiP_iff_compLang_inSigmaP (k + 1) A (fun x => L (evalW f A x))).mpr hc
      have hAndS : ∀ L₁ L₂,
          InSigmaP (k + 1) A L₁ → InSigmaP (k + 1) A L₂ →
            InSigmaP (k + 1) A (fun x => L₁ x && L₂ x) := by
        intro L₁ L₂ ⟨pb₁, M₁, hM₁, hs₁⟩ ⟨pb₂, M₂, hM₂, hs₂⟩
        let pb := ((PolyBound.const 2).mul pb₁).add (pb₂.add (PolyBound.const 1))
        let gPair : OracleBoolProg :=
          .bAnd (.bIsPair (.snd .id))
            (.bAnd (.bLenLe (.fst (.snd .id)) pb₁ (.fst .id))
              (.bLenLe (.snd (.snd .id)) pb₂ (.fst .id)))
        let arg₁ : OracleWordProg := .pair (.fst .id) (.fst (.snd .id))
        let arg₂ : OracleWordProg := .pair (.fst .id) (.snd (.snd .id))
        let M : Word → Bool := fun z =>
          evalB gPair A z && (M₁ (evalW arg₁ A z) && M₂ (evalW arg₂ A z))
        have hM : InPiP k A M :=
          ihAndP _ _ (ihPP _ ⟨gPair, fun _ => rfl⟩)
            (ihAndP _ _ (ihPreP M₁ arg₁ hM₁) (ihPreP M₂ arg₂ hM₂))
        refine ⟨pb, M, hM, fun x => ?_⟩
        simp only [Bool.and_eq_true, hs₁ x, hs₂ x]
        constructor
        · rintro ⟨⟨y₁, hy₁, h1⟩, ⟨y₂, hy₂, h2⟩⟩
          refine ⟨pairWord y₁ y₂, ?_, ?_⟩
          · have ha := PolyBound.eval_add_ge ((PolyBound.const 2).mul pb₁)
              (pb₂.add (PolyBound.const 1)) x.length
            have hb := PolyBound.eval_add_ge pb₂ (PolyBound.const 1) x.length
            have hc := PolyBound.eval_mul_eq (PolyBound.const 2) pb₁ x.length
            simp only [pairWord_length, pb, PolyBound.eval_const] at ha hb hc ⊢
            omega
          · simp [M, gPair, arg₁, arg₂, evalB, evalW, unpairWord_pairWord, hy₁, hy₂, h1, h2]
        · rintro ⟨y, _, hMy⟩
          simp only [M, gPair, arg₁, arg₂, evalB, evalW, unpairWord_pairWord, Option.map_some,
            Option.getD_some, Bool.and_eq_true, decide_eq_true_eq] at hMy
          rcases hMy with ⟨⟨hp, hy₁, hy₂⟩, h1, h2⟩
          cases hu : unpairWord y with
          | none => simp [hu] at hp
          | some p =>
              rcases p with ⟨y₁, y₂⟩
              simp only [hu, Option.map_some, Option.getD_some] at hy₁ hy₂ h1 h2
              exact ⟨⟨y₁, hy₁, h1⟩, ⟨y₂, hy₂, h2⟩⟩
      have hOrS : ∀ L₁ L₂,
          InSigmaP (k + 1) A L₁ → InSigmaP (k + 1) A L₂ →
            InSigmaP (k + 1) A (fun x => L₁ x || L₂ x) := by
        intro L₁ L₂ ⟨pb₁, M₁, hM₁, hs₁⟩ ⟨pb₂, M₂, hM₂, hs₂⟩
        let pb := pb₁.maxB pb₂
        let g₁ : OracleBoolProg := .bLenLe (.snd .id) pb₁ (.fst .id)
        let g₂ : OracleBoolProg := .bLenLe (.snd .id) pb₂ (.fst .id)
        let M : Word → Bool := fun z =>
          (evalB g₁ A z && M₁ z) || (evalB g₂ A z && M₂ z)
        have hM : InPiP k A M :=
          ihOrP _ _ (ihAndP _ _ (ihPP _ ⟨g₁, fun _ => rfl⟩) hM₁)
            (ihAndP _ _ (ihPP _ ⟨g₂, fun _ => rfl⟩) hM₂)
        refine ⟨pb, M, hM, fun x => ?_⟩
        simp only [Bool.or_eq_true, hs₁ x, hs₂ x]
        constructor
        · rintro (⟨y, hy, h1⟩ | ⟨y, hy, h2⟩)
          · refine ⟨y, le_trans hy (PolyBound.eval_maxB_left pb₁ pb₂ x.length), ?_⟩
            simp [M, g₁, evalB, evalW, unpairWord_pairWord, hy, h1]
          · refine ⟨y, le_trans hy (PolyBound.eval_maxB_right pb₁ pb₂ x.length), ?_⟩
            simp [M, g₂, evalB, evalW, unpairWord_pairWord, hy, h2]
        · rintro ⟨y, _, hMy⟩
          simp only [M, g₁, g₂, evalB, evalW, unpairWord_pairWord, Option.map_some,
            Option.getD_some, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hMy
          rcases hMy with ⟨hy, h1⟩ | ⟨hy, h2⟩
          · exact Or.inl ⟨y, hy, h1⟩
          · exact Or.inr ⟨y, hy, h2⟩
      have hAndP : ∀ L₁ L₂,
          InPiP (k + 1) A L₁ → InPiP (k + 1) A L₂ →
            InPiP (k + 1) A (fun x => L₁ x && L₂ x) := by
        intro L₁ L₂ h₁ h₂
        have hc₁ := (inPiP_iff_compLang_inSigmaP (k + 1) A L₁).mp h₁
        have hc₂ := (inPiP_iff_compLang_inSigmaP (k + 1) A L₂).mp h₂
        have hor := hOrS (compLang L₁) (compLang L₂) hc₁ hc₂
        have heq : compLang (fun x => L₁ x && L₂ x) =
            (fun x => compLang L₁ x || compLang L₂ x) := by
          funext x; simp [compLang]
        exact (inPiP_iff_compLang_inSigmaP (k + 1) A _).mpr (heq ▸ hor)
      have hOrP : ∀ L₁ L₂,
          InPiP (k + 1) A L₁ → InPiP (k + 1) A L₂ →
            InPiP (k + 1) A (fun x => L₁ x || L₂ x) := by
        intro L₁ L₂ h₁ h₂
        have hc₁ := (inPiP_iff_compLang_inSigmaP (k + 1) A L₁).mp h₁
        have hc₂ := (inPiP_iff_compLang_inSigmaP (k + 1) A L₂).mp h₂
        have hand := hAndS (compLang L₁) (compLang L₂) hc₁ hc₂
        have heq : compLang (fun x => L₁ x || L₂ x) =
            (fun x => compLang L₁ x && compLang L₂ x) := by
          funext x; simp [compLang]
        exact (inPiP_iff_compLang_inSigmaP (k + 1) A _).mpr (heq ▸ hand)
      have hPS : ∀ L, InP A L → InSigmaP (k + 1) A L := by
        intro L hL
        refine ⟨PolyBound.const 0, fun z => L (evalW (.fst .id) A z),
          ihPP _ (inP_precomp hL (.fst .id)), fun x => ?_⟩
        constructor
        · intro hLx
          exact ⟨[], Nat.zero_le _, by simpa [evalW, unpairWord_pairWord] using hLx⟩
        · rintro ⟨_, _, h⟩
          simpa [evalW, unpairWord_pairWord] using h
      have hPP : ∀ L, InP A L → InPiP (k + 1) A L := by
        intro L hL
        exact (inPiP_iff_compLang_inSigmaP (k + 1) A L).mpr (hPS (compLang L) (inP_compLang hL))
      exact ⟨hPreS, hPreP, hAndS, hAndP, hOrS, hOrP, hPS, hPP⟩

/-- `InSigmaP k A` is closed under precomposition by any `OracleWordProg`. -/
theorem inSigmaP_precomp {k : Nat} {A : Oracle} {L : Word → Bool}
    (h : InSigmaP k A L) (f : OracleWordProg) :
    InSigmaP k A (fun x => L (evalW f A x)) :=
  (inHierarchy_closures k A).1 L f h

/-- `InPiP k A` is closed under precomposition by any `OracleWordProg`. -/
theorem inPiP_precomp {k : Nat} {A : Oracle} {L : Word → Bool}
    (h : InPiP k A L) (f : OracleWordProg) :
    InPiP k A (fun x => L (evalW f A x)) :=
  (inHierarchy_closures k A).2.1 L f h

/-- `InSigmaP k A` is closed under Boolean conjunction. -/
theorem inSigmaP_and {k : Nat} {A : Oracle} {L₁ L₂ : Word → Bool}
    (h₁ : InSigmaP k A L₁) (h₂ : InSigmaP k A L₂) :
    InSigmaP k A (fun x => L₁ x && L₂ x) :=
  (inHierarchy_closures k A).2.2.1 L₁ L₂ h₁ h₂

/-- `InPiP k A` is closed under Boolean conjunction. -/
theorem inPiP_and {k : Nat} {A : Oracle} {L₁ L₂ : Word → Bool}
    (h₁ : InPiP k A L₁) (h₂ : InPiP k A L₂) :
    InPiP k A (fun x => L₁ x && L₂ x) :=
  (inHierarchy_closures k A).2.2.2.1 L₁ L₂ h₁ h₂

/-- `InSigmaP k A` is closed under Boolean disjunction. -/
theorem inSigmaP_or {k : Nat} {A : Oracle} {L₁ L₂ : Word → Bool}
    (h₁ : InSigmaP k A L₁) (h₂ : InSigmaP k A L₂) :
    InSigmaP k A (fun x => L₁ x || L₂ x) :=
  (inHierarchy_closures k A).2.2.2.2.1 L₁ L₂ h₁ h₂

/-- `InPiP k A` is closed under Boolean disjunction. -/
theorem inPiP_or {k : Nat} {A : Oracle} {L₁ L₂ : Word → Bool}
    (h₁ : InPiP k A L₁) (h₂ : InPiP k A L₂) :
    InPiP k A (fun x => L₁ x || L₂ x) :=
  (inHierarchy_closures k A).2.2.2.2.2.1 L₁ L₂ h₁ h₂

/-- Every `InP A` language lies in `InSigmaP k A` for all `k`. -/
theorem inP_subset_inSigmaP {k : Nat} {A : Oracle} {L : Word → Bool} (h : InP A L) :
    InSigmaP k A L :=
  (inHierarchy_closures k A).2.2.2.2.2.2.1 L h

/-- Every `InP A` language lies in `InPiP k A` for all `k`. -/
theorem inP_subset_inPiP {k : Nat} {A : Oracle} {L : Word → Bool} (h : InP A L) :
    InPiP k A L :=
  (inHierarchy_closures k A).2.2.2.2.2.2.2 L h

/-- `Π_k^P(A) ⊆ Σ_{k+1}^P(A)` by adding a dummy existential quantifier. -/
theorem inPiP_subset_inSigmaP_succ {k : Nat} {A : Oracle} {L : Word → Bool}
    (h : InPiP k A L) : InSigmaP (k + 1) A L := by
  refine ⟨PolyBound.const 0, fun z => L (evalW (.fst .id) A z), inPiP_precomp h (.fst .id),
    fun x => ?_⟩
  constructor
  · intro hL
    exact ⟨[], Nat.zero_le _, by simpa [evalW, unpairWord_pairWord] using hL⟩
  · rintro ⟨_, _, hM⟩
    simpa [evalW, unpairWord_pairWord] using hM

/-- `Σ_k^P(A) ⊆ Π_{k+1}^P(A)` by adding a dummy universal quantifier. -/
theorem inSigmaP_subset_inPiP_succ {k : Nat} {A : Oracle} {L : Word → Bool}
    (h : InSigmaP k A L) : InPiP (k + 1) A L := by
  exact (inPiP_iff_compLang_inSigmaP (k + 1) A L).mpr
    (inPiP_subset_inSigmaP_succ ((inSigmaP_iff_compLang_inPiP k A L).mp h))

/-- Level monotonicity of `Σ_k^P(A)` and `Π_k^P(A)`: one step upward preserves both classes. -/
theorem inSigmaP_and_inPiP_succ :
    ∀ (k : Nat) (A : Oracle),
      (∀ L, InSigmaP k A L → InSigmaP (k + 1) A L) ∧
      (∀ L, InPiP k A L → InPiP (k + 1) A L)
  | 0, A => ⟨fun _ h => inPiP_subset_inSigmaP_succ h, fun _ h => inSigmaP_subset_inPiP_succ h⟩
  | k + 1, A => by
      rcases inSigmaP_and_inPiP_succ k A with ⟨ihS, ihP⟩
      refine ⟨fun L ⟨pb, M, hM, hspec⟩ => ⟨pb, M, ihP M hM, hspec⟩,
        fun L ⟨pb, M, hM, hspec⟩ => ⟨pb, M, ihS M hM, hspec⟩⟩

/-- Monotonicity of `Σ_k^P(A)` in the alternation level `k`. -/
theorem inSigmaP_mono {j k : Nat} (hle : j ≤ k) {A : Oracle} {L : Word → Bool}
    (h : InSigmaP j A L) : InSigmaP k A L := by
  induction hle with
  | refl => exact h
  | step _ ih => exact (inSigmaP_and_inPiP_succ _ A).1 L ih

/-- Monotonicity of `Π_k^P(A)` in the alternation level `k`. -/
theorem inPiP_mono {j k : Nat} (hle : j ≤ k) {A : Oracle} {L : Word → Bool}
    (h : InPiP j A L) : InPiP k A L := by
  induction hle with
  | refl => exact h
  | step _ ih => exact (inSigmaP_and_inPiP_succ _ A).2 L ih

/-- Strict level inclusion `Π_j^P(A) ⊆ Σ_k^P(A)` whenever `j < k`. -/
theorem inPiP_subset_inSigmaP_of_lt {j k : Nat} (hlt : j < k) {A : Oracle} {L : Word → Bool}
    (h : InPiP j A L) : InSigmaP k A L :=
  inSigmaP_mono hlt (inPiP_subset_inSigmaP_succ h)

/-- Quantifier merging for `Σ_{k+1}^P(A)`: prepending an outer polynomial-length existential
quantifier to a `Σ_{k+1}^P(A)` language stays in `Σ_{k+1}^P(A)`. -/
theorem inSigmaP_exists_merge {k : Nat} {A : Oracle} {L M : Word → Bool} (pb₁ : PolyBound)
    (hM : InSigmaP (k + 1) A M)
    (hspec : ∀ x : Word, L x = true ↔
      ∃ y₁ : Word, y₁.length ≤ pb₁.eval x.length ∧ M (pairWord x y₁) = true) :
    InSigmaP (k + 1) A L := by
  rcases hM with ⟨pb₂, N, hN, hNspec⟩
  let pairBound : PolyBound :=
    ((PolyBound.const 2).mul (PolyBound.linear 1 0)).add (pb₁.add (PolyBound.const 1))
  let pb₂' : PolyBound := pb₂.comp pairBound
  let pb : PolyBound := ((PolyBound.const 2).mul pb₁).add (pb₂'.add (PolyBound.const 1))
  let gCheck : OracleBoolProg :=
    .bAnd (.bIsPair (.snd .id))
      (.bAnd (.bLenLe (.fst (.snd .id)) pb₁ (.fst .id))
        (.bLenLe (.snd (.snd .id)) pb₂ (.pair (.fst .id) (.fst (.snd .id)))))
  let gArg : OracleWordProg :=
    .pair (.pair (.fst .id) (.fst (.snd .id))) (.snd (.snd .id))
  let N' : Word → Bool := fun z => evalB gCheck A z && N (evalW gArg A z)
  have hN' : InPiP k A N' :=
    inPiP_and (inP_subset_inPiP ⟨gCheck, fun _ => rfl⟩) (inPiP_precomp hN gArg)
  refine ⟨pb, N', hN', fun x => ?_⟩
  rw [hspec x]
  constructor
  · rintro ⟨y₁, hy₁, hM1⟩
    rcases (hNspec (pairWord x y₁)).mp hM1 with ⟨y₂, hy₂, hN12⟩
    have hplen : (pairWord x y₁).length ≤ pairBound.eval x.length := by
      have ha := PolyBound.eval_add_ge ((PolyBound.const 2).mul (PolyBound.linear 1 0))
        (pb₁.add (PolyBound.const 1)) x.length
      have hb := PolyBound.eval_add_ge pb₁ (PolyBound.const 1) x.length
      have hc := PolyBound.eval_mul_eq (PolyBound.const 2) (PolyBound.linear 1 0) x.length
      have hd := PolyBound.linear_ge 1 0 x.length
      simp only [pairWord_length, pairBound, PolyBound.eval_const] at ha hb hc hd ⊢
      omega
    have hy₂' : y₂.length ≤ pb₂'.eval x.length :=
      le_trans hy₂ (le_trans (pb₂.mono hplen) (PolyBound.eval_comp_ge pb₂ pairBound x.length))
    refine ⟨pairWord y₁ y₂, ?_, ?_⟩
    · have ha := PolyBound.eval_add_ge ((PolyBound.const 2).mul pb₁)
        (pb₂'.add (PolyBound.const 1)) x.length
      have hb := PolyBound.eval_add_ge pb₂' (PolyBound.const 1) x.length
      have hc := PolyBound.eval_mul_eq (PolyBound.const 2) pb₁ x.length
      simp only [pairWord_length, pb, PolyBound.eval_const] at ha hb hc ⊢
      omega
    · simp only [pairWord_length] at hy₂
      simp [N', gCheck, gArg, evalB, evalW, unpairWord_pairWord, hy₁, hy₂, hN12]
  · rintro ⟨y, _, hNy⟩
    simp only [N', gCheck, gArg, evalB, evalW, unpairWord_pairWord, Option.map_some,
      Option.getD_some, Bool.and_eq_true, decide_eq_true_eq] at hNy
    rcases hNy with ⟨⟨hp, hy₁, hy₂⟩, hN12⟩
    cases hu : unpairWord y with
    | none => simp [hu] at hp
    | some p =>
        rcases p with ⟨y₁, y₂⟩
        simp only [hu, Option.map_some, Option.getD_some] at hy₁ hy₂ hN12
        exact ⟨y₁, hy₁, (hNspec (pairWord x y₁)).mpr ⟨y₂, hy₂, hN12⟩⟩

end PNP.LS86SparseTableOraclePHCore
