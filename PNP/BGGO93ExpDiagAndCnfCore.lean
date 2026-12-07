/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BGGO93TerseSuperterseEnumCore

/-!
# Unconditional `p`-Superterse Set in `E` and Concrete `CNF-SAT` Compression Core

This module establishes the exponential-time diagonalization construction and the combinatorial
`CNF-SAT` encoding and OR-compression layer supporting the flagship theorems of Richard Beigel,
William I. Gasarch, John Gill, and James C. Owings Jr., *Terse, Superterse, and Verbose Sets*
(*Information and Computation* 103(1):68–85, 1993, doi:10.1006/inco.1993.1014):

1. **Vector Codes, Pigeonhole Selection, and Shared `OracleProg` Combinators:**
   Computable binary encoding `vecToNat`/`natToVec`, pigeonhole missing-vector finder
   `firstMissing`/`firstMissingProg`, and oracle-free combinators `vecToNatProg`, `pow2Prog`,
   `mapVecToNatProg`, and `firstMissingProg` with explicit polynomial step bounds.
2. **Unconditional `p`-Superterse Language in `E` (`bggo93_exists_pSuperterse_in_E`):**
   Stage-by-stage diagonalization over all Gödel-encoded `(n, E)` enumerator pairs with unbounded
   padding at every input length `m` constructs an explicit language `superterseE ∈ InE` defeating
   every polynomial-time `(n, 2 ^ n - 1)`-enumerator, hence unconditionally `IsPSuperterse` (and
   therefore `IsPTerse`, not in `P`, and not `p`-selective).
3. **Concrete `CNF-SAT`, Bit-Indexed OR-Compression, and 2-Bit Token Encoding:**
   Defines `Lit`, `Clause`, `CNF`, `CNF.sat`, `CNF.substVar`, `CNF.disj2`, `CNF.orDisjBit`, the
   exact frontier-erasure theorem `bggo93_frontier_erase_sat_iff`, the exact round-trip binary
   encoding `CNF.encode`/`CNF.decode`, the language `CNF_SAT`, and `decodeCnfProg`.
-/

namespace PNP.BGGO93ExpDiagAndCnfCore

open PNP.BGGO93TerseSuperterseEnumCore

/-! ## Section 1: Vector Codes, Pigeonhole Selection, and Shared `OracleProg` Combinators -/

/-- Exact binary bit-length of a natural number matching `natToVal`. -/
def natBitLen (n : Nat) : Nat :=
  if _h : n = 0 then 0 else 1 + natBitLen (n / 2)
termination_by n
decreasing_by omega

/-- Exact structural size of `natToVal n` in terms of `natBitLen n`. -/
theorem size_natToVal_eq (n : Nat) : (natToVal n).size = 2 * natBitLen n + 1 := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    by_cases h0 : k = 0
    · subst h0; simp [natBitLen, Val.size]
    · rw [natToVal_of_ne_zero h0]
      conv_rhs => unfold natBitLen
      simp only [h0, ↓reduceDIte, Val.size, ih (k / 2) (by omega)]
      omega

/-- Every natural number `n` is strictly smaller than `2 ^ natBitLen n`. -/
theorem lt_two_pow_natBitLen (n : Nat) : n < 2 ^ natBitLen n := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    by_cases h0 : k = 0
    · subst h0; simp [natBitLen]
    · conv_rhs => unfold natBitLen
      simp only [h0, ↓reduceDIte]
      have hdiv := ih (k / 2) (by omega)
      rw [Nat.pow_add, Nat.pow_one]; omega

/-- If `n < 2 ^ k`, then `natBitLen n ≤ k`. -/
theorem natBitLen_le_of_lt_pow : ∀ (k n : Nat), n < 2 ^ k → natBitLen n ≤ k
  | 0, n, h => by
      have : n = 0 := by simp at h; omega
      subst this; simp [natBitLen]
  | k + 1, n, h => by
      by_cases h0 : n = 0
      · subst h0; simp [natBitLen]
      · unfold natBitLen; simp only [h0, ↓reduceDIte]
        have hdiv : n / 2 < 2 ^ k := by rw [Nat.pow_succ] at h; omega
        have := natBitLen_le_of_lt_pow k (n / 2) hdiv; omega

/-- Tight additive bound on `(natToVal (a + b)).size`: at most `+ 2` over the larger operand. -/
theorem size_natToVal_add_le (a b : Nat) :
    (natToVal (a + b)).size ≤ max (natToVal a).size (natToVal b).size + 2 := by
  rw [size_natToVal_eq, size_natToVal_eq, size_natToVal_eq]
  have ha := lt_two_pow_natBitLen a
  have hb := lt_two_pow_natBitLen b
  let k := max (natBitLen a) (natBitLen b)
  have ha' : a < 2 ^ k := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hb' : b < 2 ^ k := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hab : a + b < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have hle := natBitLen_le_of_lt_pow (k + 1) (a + b) hab
  omega

/-- Monotonicity of `(natToVal n).size` in `n`. -/
theorem size_natToVal_mono {a b : Nat} (h : a ≤ b) :
    (natToVal a).size ≤ (natToVal b).size := by
  rw [size_natToVal_eq, size_natToVal_eq]
  have hlt : a < 2 ^ natBitLen b := lt_of_le_of_lt h (lt_two_pow_natBitLen b)
  have := natBitLen_le_of_lt_pow (natBitLen b) a hlt; omega

/-- Size bound for `natToVal (2 ^ k)`. -/
theorem size_natToVal_two_pow (k : Nat) : (natToVal (2 ^ k)).size ≤ 2 * k + 3 := by
  have hlt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  exact size_natToVal_le_of_lt_pow (k + 1) (2 ^ k) hlt

/-- `valToNat (wordToVal w)` coincides identically with `natOfBits w`. -/
theorem valToNat_wordToVal (w : Word) : valToNat (wordToVal w) = natOfBits w := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [wordToVal, valToNat, natOfBits, ih]

/-- Bijective encoding of an `n`-bit vector `Fin n → Bool` into `{0, …, 2 ^ n - 1}`. -/
def vecToNat (n : Nat) (v : Fin n → Bool) : Nat :=
  natOfBits ((List.finRange n).map v)

/-- Bijective decoding of a natural number `u` into an `n`-bit vector `Fin n → Bool`. -/
def natToVec (n u : Nat) : Fin n → Bool :=
  fun i => u.testBit i.val

/-- Every `vecToNat n v` is strictly less than `2 ^ n`. -/
theorem vecToNat_lt (n : Nat) (v : Fin n → Bool) : vecToNat n v < 2 ^ n := by
  have h := natOfBits_lt ((List.finRange n).map v)
  simpa [vecToNat] using h

/-- `natToVec n` is a left inverse to `vecToNat n`. -/
@[simp] theorem natToVec_vecToNat (n : Nat) (v : Fin n → Bool) :
    natToVec n (vecToNat n v) = v := by
  funext i
  simp [natToVec, vecToNat, testBit_natOfBits, List.getD_eq_getElem?_getD, i.isLt]

/-- `vecToNat n` is a left inverse to `natToVec n` on `{0, …, 2 ^ n - 1}`. -/
theorem vecToNat_natToVec {n u : Nat} (hu : u < 2 ^ n) :
    vecToNat n (natToVec n u) = u := by
  have hbits : ((List.finRange n).map (natToVec n u)) = bitsOfNat n u := by
    apply List.ext_getElem; · simp [bitsOfNat]
    · intro i h1 h2; simp [natToVec, bitsOfNat]
  rw [vecToNat, hbits]
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_natOfBits]
  by_cases hk : k < n
  · simp [bitsOfNat, List.getD_eq_getElem?_getD, hk]
  · have hge : n ≤ k := by omega
    have hlt : u < 2 ^ k := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) hge)
    have hbit : u.testBit k = false := Nat.testBit_lt_two_pow hlt
    simp [bitsOfNat, List.getD_eq_getElem?_getD, hk, hbit]

/-- `natOfBits (bitsOfNat m j) = j` whenever `j < 2 ^ m`. -/
theorem natOfBits_bitsOfNat {m j : Nat} (hj : j < 2 ^ m) :
    natOfBits (bitsOfNat m j) = j := by
  have h := vecToNat_natToVec hj
  have hbits : ((List.finRange m).map (natToVec m j)) = bitsOfNat m j := by
    apply List.ext_getElem; · simp [bitsOfNat]
    · intro i _ _; simp [natToVec, bitsOfNat]
  simpa [vecToNat, hbits] using h

/-- `vecToNat n` is injective on `Fin n → Bool`. -/
theorem vecToNat_injective (n : Nat) {v₁ v₂ : Fin n → Bool}
    (h : vecToNat n v₁ = vecToNat n v₂) : v₁ = v₂ := by
  have := congrArg (natToVec n) h
  simpa using this

/-- Elementary list pigeonhole principle: a list `xs` shorter than a duplicate-free list `ys`
misses at least one element of `ys`. -/
theorem exists_mem_not_mem_of_length_lt {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, ys.Nodup → xs.length < ys.length → ∃ u ∈ ys, u ∉ xs
  | [], ys, _, hlen => by
      cases ys with
      | nil => simp at hlen
      | cons y _ => exact ⟨y, by simp, by simp⟩
  | a :: as, ys, hnd, hlen => by
      have hnd' : (ys.erase a).Nodup := hnd.erase a
      have herLen : ys.length ≤ (ys.erase a).length + 1 := by
        by_cases ha : a ∈ ys
        · rw [List.length_erase_of_mem ha]; omega
        · rw [List.erase_of_not_mem ha]; omega
      have hlt' : as.length < (ys.erase a).length := by simp at hlen; omega
      obtain ⟨u, huMem, huNot⟩ := exists_mem_not_mem_of_length_lt hnd' hlt'
      have hne : u ≠ a := by
        intro heq; subst heq
        exact (List.Nodup.not_mem_erase hnd) huMem
      exact ⟨u, List.mem_of_mem_erase huMem, by simp [hne, huNot]⟩

/-- Pigeonhole on `{0, …, N - 1}`: any list of fewer than `N` naturals misses some `u < N`. -/
theorem exists_lt_not_mem {N : Nat} {xs : List Nat} (h : xs.length < N) :
    ∃ u, u < N ∧ u ∉ xs := by
  have hnd : (List.range N).Nodup := List.nodup_range
  have hlen : xs.length < (List.range N).length := by simpa using h
  obtain ⟨u, huMem, huNot⟩ := exists_mem_not_mem_of_length_lt hnd hlen
  exact ⟨u, List.mem_range.mp huMem, huNot⟩

/-- Single step of scanning `{0, …, N - 1}` for the least natural not present in `xs`. -/
def firstMissingStep (xs : List Nat) (st : Bool × Nat) (u : Nat) : Bool × Nat :=
  if st.1 then st else if decide (u ∈ xs) then st else (true, u)

/-- Iterated scan over `k, k + 1, …, k + count - 1` for the least natural missing from `xs`. -/
def firstMissingLoop (xs : List Nat) (k : Nat) : Nat → Bool × Nat → Bool × Nat
  | 0, st => st
  | count + 1, st => firstMissingLoop xs (k + 1) count (firstMissingStep xs st k)

/-- Least natural number `< N` not appearing in `xs` (returns `0` if every `u < N` is in `xs`). -/
def firstMissing (N : Nat) (xs : List Nat) : Nat :=
  (firstMissingLoop xs 0 N (false, 0)).2

private theorem firstMissingLoop_true (xs : List Nat) (k count u : Nat) :
    firstMissingLoop xs k count (true, u) = (true, u) := by
  induction count generalizing k with
  | zero => rfl
  | succ c ih => simpa [firstMissingLoop, firstMissingStep] using ih (k + 1)

private theorem firstMissingLoop_spec (xs : List Nat) :
    ∀ (count k : Nat),
      (∃ u, k ≤ u ∧ u < k + count ∧ u ∉ xs) →
      let res := firstMissingLoop xs k count (false, 0)
      res.1 = true ∧ k ≤ res.2 ∧ res.2 < k + count ∧ res.2 ∉ xs
  | 0, k, ⟨u, h1, h2, _⟩ => by omega
  | count + 1, k, ⟨u, h1, h2, hnot⟩ => by
      simp only [firstMissingLoop, firstMissingStep, Bool.false_eq_true, ↓reduceIte]
      by_cases hk : k ∈ xs
      · simp only [hk, decide_true, ↓reduceIte]
        have hne : u ≠ k := fun heq => hnot (heq ▸ hk)
        have hih := firstMissingLoop_spec xs count (k + 1) ⟨u, by omega, by omega, hnot⟩
        exact ⟨hih.1, by omega, by omega, hih.2.2.2⟩
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [firstMissingLoop_true]
        exact ⟨rfl, le_refl k, by omega, hk⟩

/-- Whenever `xs.length < N`, `firstMissing N xs` is strictly below `N` and absent from `xs`. -/
theorem firstMissing_spec {N : Nat} {xs : List Nat} (h : xs.length < N) :
    firstMissing N xs < N ∧ firstMissing N xs ∉ xs := by
  obtain ⟨u, huLt, huNot⟩ := exists_lt_not_mem h
  have hres := firstMissingLoop_spec xs N 0 ⟨u, Nat.zero_le _, by omega, huNot⟩
  exact ⟨by simpa [firstMissing] using hres.2.2.1, hres.2.2.2⟩

/-- Exact iterative computation of `vecToNat n (valToVec n v)` matching `vecToNatProg`. -/
def vecToNatLoop : Nat → Val → Nat → Nat → Val × Nat × Nat
  | 0, rem, p2, acc => (rem, p2, acc)
  | c + 1, rem, p2, acc =>
      match rem with
      | .pair (.bit true) rest => vecToNatLoop c rest (p2 + p2) (acc + p2)
      | .pair (.bit false) rest => vecToNatLoop c rest (p2 + p2) acc
      | _ => vecToNatLoop c .nil (p2 + p2) acc

private theorem vecToNatLoop_spec :
    ∀ (c : Nat) (rem : Val) (p2 acc : Nat),
      (vecToNatLoop c rem p2 acc).2.2 =
        acc + p2 * natOfBits ((valToWord rem).take c)
  | 0, rem, p2, acc => by simp [vecToNatLoop, natOfBits]
  | c + 1, rem, p2, acc => by
      cases rem with
      | nil => simp [vecToNatLoop, valToWord, natOfBits, vecToNatLoop_spec]
      | bit b => simp [vecToNatLoop, valToWord, natOfBits, vecToNatLoop_spec]
      | pair a rest =>
        cases a with
        | nil => simp [vecToNatLoop, valToWord, natOfBits, vecToNatLoop_spec]
        | pair _ _ => simp [vecToNatLoop, valToWord, natOfBits, vecToNatLoop_spec]
        | bit b =>
          cases b with
          | true =>
            simp only [vecToNatLoop, valToWord, List.take_succ_cons, natOfBits, ↓reduceIte,
              vecToNatLoop_spec]
            ring
          | false =>
            simp only [vecToNatLoop, valToWord, List.take_succ_cons, natOfBits,
              Bool.false_eq_true, ↓reduceIte, vecToNatLoop_spec]
            ring

/-- `natOfBits` of a padded `n`-bit prefix equals `natOfBits ((valToWord v).take n)`. -/
theorem vecToNat_valToVec_eq_take (n : Nat) (v : Val) :
    vecToNat n (valToVec n v) = natOfBits ((valToWord v).take n) := by
  unfold vecToNat valToVec
  have hgen : ∀ (k : Nat) (w : Word),
      natOfBits ((List.finRange k).map (fun i => w.getD i.val false)) = natOfBits (w.take k) := by
    intro k; induction k with
    | zero => intro w; simp [natOfBits]
    | succ k ih =>
      intro w
      cases w with
      | nil =>
        simp only [List.finRange_succ, List.map_cons, List.map_map, Function.comp_def,
          List.getD_nil, List.take_nil, natOfBits, Bool.false_eq_true, ↓reduceIte]
        have hzero : natOfBits ((List.finRange k).map (fun _ => false)) = 0 := by
          have := ih []; simpa [List.getD_nil, natOfBits] using this
        simp [hzero]
      | cons b bs =>
        simp only [List.finRange_succ, List.map_cons, List.map_map, Function.comp_def,
          Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ,
          List.take_succ_cons, natOfBits]
        rw [ih bs]
  exact hgen n (valToWord v)

/-- `vecToNatLoop n v 1 0` computes `vecToNat n (valToVec n v)` exactly. -/
theorem vecToNatLoop_eq (n : Nat) (v : Val) :
    (vecToNatLoop n v 1 0).2.2 = vecToNat n (valToVec n v) := by
  rw [vecToNatLoop_spec, vecToNat_valToVec_eq_take]; omega

/-- Oracle-free program computing `natToVal (vecToNat n (valToVec n e))` where `var nIdx` holds
`natToVal n` and `var eIdx` holds `e`. -/
def vecToNatProg (nIdx eIdx : Nat) : OracleProg :=
  .snd (.snd (.foldNat (.var nIdx) (.pair (.var eIdx) (.pair (OracleProg.constNat 1) .nil))
    (.letIn (.fst (.var 1))
      (.letIn (.fst (.snd (.var 2)))
        (.letIn (.snd (.snd (.var 3)))
          (.cond (.isPair (.var 2))
            (.cond (.eqVal (.fst (.var 2)) (.bit true))
              (.pair (.snd (.var 2)) (.pair (.natAdd (.var 1) (.var 1)) (.natAdd (.var 0) (.var 1))))
              (.cond (.eqVal (.fst (.var 2)) (.bit false))
                (.pair (.snd (.var 2)) (.pair (.natAdd (.var 1) (.var 1)) (.var 0)))
                (.pair .nil (.pair (.natAdd (.var 1) (.var 1)) (.var 0)))))
            (.pair .nil (.pair (.natAdd (.var 1) (.var 1)) (.var 0)))))))))

/-- `vecToNatProg` is syntactically oracle-free. -/
theorem vecToNatProg_oracleFree (nIdx eIdx : Nat) : (vecToNatProg nIdx eIdx).OracleFree := by
  simp [vecToNatProg, OracleProg.OracleFree, OracleProg.constNat_oracleFree]

/-- Exact evaluation and step bound for `vecToNatProg`. -/
theorem evalTo_vecToNatProg {X ans env} (nIdx eIdx n : Nat) (e : Val)
    (hn : env.getD nIdx .nil = natToVal n) (he : env.getD eIdx .nil = e) :
    ∃ s : Nat, s ≤ (n + 1) * (20 * e.size + 60 * n + 140) ∧
      EvalTo X ans env (vecToNatProg nIdx eIdx) (natToVal (vecToNat n (valToVec n e))) s 0 ans := by
  let step : OracleProg :=
    .letIn (.fst (.var 1))
      (.letIn (.fst (.snd (.var 2)))
        (.letIn (.snd (.snd (.var 3)))
          (.cond (.isPair (.var 2))
            (.cond (.eqVal (.fst (.var 2)) (.bit true))
              (.pair (.snd (.var 2)) (.pair (.natAdd (.var 1) (.var 1)) (.natAdd (.var 0) (.var 1))))
              (.cond (.eqVal (.fst (.var 2)) (.bit false))
                (.pair (.snd (.var 2)) (.pair (.natAdd (.var 1) (.var 1)) (.var 0)))
                (.pair .nil (.pair (.natAdd (.var 1) (.var 1)) (.var 0)))))
            (.pair .nil (.pair (.natAdd (.var 1) (.var 1)) (.var 0))))))
  have hloop : ∀ (c k : Nat) (rem : Val) (p2 acc : Nat),
      k + c = n → rem.size ≤ e.size → p2 = 2 ^ k → acc < 2 ^ k →
      ∃ s : Nat, s ≤ c * (16 * e.size + 50 * n + 120) ∧
        FoldNatTo X ans env step k c
          (Val.pair rem (Val.pair (natToVal p2) (natToVal acc)))
          (Val.pair (vecToNatLoop c rem p2 acc).1
            (Val.pair (natToVal (vecToNatLoop c rem p2 acc).2.1)
              (natToVal (vecToNatLoop c rem p2 acc).2.2))) s 0 ans := by
    intro c; induction c with
    | zero => intro k rem p2 acc _ _ _ _; exact ⟨0, by simp, FoldNatTo.zero⟩
    | succ c ih =>
      intro k rem p2 acc hkc hremSz hp2 hacc
      have hp2Sz : (natToVal p2).size ≤ 2 * n + 1 := by
        rw [hp2]; exact size_natToVal_le_of_lt_pow n (2 ^ k) (Nat.pow_lt_pow_right (by omega) (by omega))
      have hp22Sz : (natToVal (p2 + p2)).size ≤ 2 * n + 3 := by
        have : p2 + p2 = 2 ^ (k + 1) := by rw [hp2, Nat.pow_succ]; omega
        rw [this]; exact size_natToVal_le_of_lt_pow (n + 1) (2 ^ (k + 1))
          (Nat.pow_lt_pow_right (by omega) (by omega))
      have haccSz : (natToVal acc).size ≤ 2 * n + 1 :=
        size_natToVal_le_of_lt_pow n acc (lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by omega) (by omega)))
      have hacc2Sz : (natToVal (acc + p2)).size ≤ 2 * n + 3 :=
        size_natToVal_le_of_lt_pow (n + 1) (acc + p2) (by
          have : 2 ^ (k + 1) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.pow_succ] at this; omega)
      have h2k1 : p2 + p2 = 2 ^ (k + 1) := by rw [hp2, Nat.pow_succ]; omega
      let stVal := Val.pair rem (Val.pair (natToVal p2) (natToVal acc))
      let env0 := natToVal k :: stVal :: env
      have hf1 := EvalTo.unOp (op := .fst) (EvalTo.var (X := X) (ans := ans) (env := env0) (idx := 1))
      simp only [env0, stVal, List.getD_cons_succ, List.getD_cons_zero, UnOp.apply] at hf1
      let env1 := rem :: env0
      have hp2e := EvalTo.unOp (op := .fst) (EvalTo.unOp (op := .snd)
        (EvalTo.var (X := X) (ans := ans) (env := env1) (idx := 2)))
      simp only [env1, env0, stVal, List.getD_cons_succ, List.getD_cons_zero, UnOp.apply] at hp2e
      let env2 := natToVal p2 :: env1
      have hacce := EvalTo.unOp (op := .snd) (EvalTo.unOp (op := .snd)
        (EvalTo.var (X := X) (ans := ans) (env := env2) (idx := 3)))
      simp only [env2, env1, env0, stVal, List.getD_cons_succ, List.getD_cons_zero, UnOp.apply] at hacce
      let env3 := natToVal acc :: env2
      have hisP := EvalTo.unOp (op := .isPair)
        (EvalTo.var (X := X) (ans := ans) (env := env3) (idx := 2))
      simp only [env3, env2, env1, List.getD_cons_succ, List.getD_cons_zero] at hisP
      have haddP2 := EvalTo.binOp (op := .natAdd)
        (EvalTo.var (X := X) (ans := ans) (env := env3) (idx := 1))
        (EvalTo.var (X := X) (ans := ans) (env := env3) (idx := 1))
      simp only [env3, env2, List.getD_cons_succ, List.getD_cons_zero, BinOp.apply,
        valToNat_natToVal, Nat.add_zero] at haddP2
      have haddAcc := EvalTo.binOp (op := .natAdd)
        (EvalTo.var (X := X) (ans := ans) (env := env3) (idx := 0))
        (EvalTo.var (X := X) (ans := ans) (env := env3) (idx := 1))
      simp only [env3, env2, List.getD_cons_succ, List.getD_cons_zero, BinOp.apply,
        valToNat_natToVal, Nat.add_zero] at haddAcc
      have hNilBr := EvalTo.binOp (op := .pair)
        (EvalTo.nil (X := X) (ans := ans) (env := env3))
        (EvalTo.binOp (op := .pair) haddP2
          (EvalTo.var (X := X) (ans := ans) (env := env3) (idx := 0)))
      simp only [env3, List.getD_cons_zero, BinOp.apply, Nat.add_zero] at hNilBr
      have hdist : (c + 1) * (16 * e.size + 50 * n + 120) =
          c * (16 * e.size + 50 * n + 120) + (16 * e.size + 50 * n + 120) := by ring
      have hePos := e.size_pos
      cases rem with
      | nil =>
        obtain ⟨sc, hsc, hcev⟩ := ih (k + 1) .nil (p2 + p2) acc (by omega) hePos h2k1 (by omega)
        have hcond := EvalTo.cond (t := .cond (.eqVal (.fst (.var 2)) (.bit true))
            (.pair (.snd (.var 2)) (.pair (.natAdd (.var 1) (.var 1)) (.natAdd (.var 0) (.var 1))))
            (.cond (.eqVal (.fst (.var 2)) (.bit false))
              (.pair (.snd (.var 2)) (.pair (.natAdd (.var 1) (.var 1)) (.var 0)))
              (.pair .nil (.pair (.natAdd (.var 1) (.var 1)) (.var 0)))))
          hisP (by simpa [UnOp.apply, Val.isTrue] using hNilBr)
        have hst := EvalTo.letIn hf1 (EvalTo.letIn hp2e (EvalTo.letIn hacce hcond))
        simp only [Nat.add_zero] at hst
        refine ⟨_, ?_, FoldNatTo.succ hst hcev⟩
        simp only [Val.size, UnOp.apply] at hremSz ⊢; omega
      | bit b =>
        obtain ⟨sc, hsc, hcev⟩ := ih (k + 1) .nil (p2 + p2) acc (by omega) hePos h2k1 (by omega)
        have hcond := EvalTo.cond (t := .cond (.eqVal (.fst (.var 2)) (.bit true))
            (.pair (.snd (.var 2)) (.pair (.natAdd (.var 1) (.var 1)) (.natAdd (.var 0) (.var 1))))
            (.cond (.eqVal (.fst (.var 2)) (.bit false))
              (.pair (.snd (.var 2)) (.pair (.natAdd (.var 1) (.var 1)) (.var 0)))
              (.pair .nil (.pair (.natAdd (.var 1) (.var 1)) (.var 0)))))
          hisP (by simpa [UnOp.apply, Val.isTrue] using hNilBr)
        have hst := EvalTo.letIn hf1 (EvalTo.letIn hp2e (EvalTo.letIn hacce hcond))
        simp only [Nat.add_zero] at hst
        refine ⟨_, ?_, FoldNatTo.succ hst hcev⟩
        simp only [Val.size, UnOp.apply] at hremSz ⊢; omega
      | pair a rest =>
        have hrestSz : rest.size ≤ e.size := by simp [Val.size] at hremSz; omega
        have haSz : a.size ≤ e.size := by simp [Val.size] at hremSz; omega
        have hf2 := EvalTo.unOp (op := .fst) (EvalTo.var (X := X) (ans := ans) (env := env3) (idx := 2))
        simp only [env3, env2, env1, List.getD_cons_succ, List.getD_cons_zero, UnOp.apply] at hf2
        have hs2 := EvalTo.unOp (op := .snd) (EvalTo.var (X := X) (ans := ans) (env := env3) (idx := 2))
        simp only [env3, env2, env1, List.getD_cons_succ, List.getD_cons_zero, UnOp.apply] at hs2
        have heqT := EvalTo.binOp (op := .eqVal) hf2 (EvalTo.bit (b := true))
        simp only [BinOp.apply, Nat.add_zero] at heqT
        have heqF := EvalTo.binOp (op := .eqVal) hf2 (EvalTo.bit (b := false))
        simp only [BinOp.apply, Nat.add_zero] at heqF
        cases a with
        | bit b =>
          cases b with
          | true =>
            obtain ⟨sc, hsc, hcev⟩ :=
              ih (k + 1) rest (p2 + p2) (acc + p2) (by omega) hrestSz h2k1 (by omega)
            have hTBr := EvalTo.binOp (op := .pair) hs2 (EvalTo.binOp (op := .pair) haddP2 haddAcc)
            simp only [BinOp.apply, Nat.add_zero] at hTBr
            have hc2 := EvalTo.cond (fBr := .cond (.eqVal (.fst (.var 2)) (.bit false))
                (.pair (.snd (.var 2)) (.pair (.natAdd (.var 1) (.var 1)) (.var 0)))
                (.pair .nil (.pair (.natAdd (.var 1) (.var 1)) (.var 0))))
              heqT (by simpa [Val.isTrue] using hTBr)
            have hc1 := EvalTo.cond (fBr := .pair .nil (.pair (.natAdd (.var 1) (.var 1)) (.var 0)))
              hisP (by simpa [UnOp.apply, Val.isTrue] using hc2)
            have hst := EvalTo.letIn hf1 (EvalTo.letIn hp2e (EvalTo.letIn hacce hc1))
            simp only [Nat.add_zero] at hst
            refine ⟨_, ?_, FoldNatTo.succ hst hcev⟩
            simp only [Val.size, UnOp.apply] at hremSz ⊢; omega
          | false =>
            obtain ⟨sc, hsc, hcev⟩ :=
              ih (k + 1) rest (p2 + p2) acc (by omega) hrestSz h2k1 (by omega)
            have hFBr := EvalTo.binOp (op := .pair) hs2
              (EvalTo.binOp (op := .pair) haddP2
                (EvalTo.var (X := X) (ans := ans) (env := env3) (idx := 0)))
            simp only [env3, List.getD_cons_zero, BinOp.apply, Nat.add_zero] at hFBr
            have hc3 := EvalTo.cond (fBr := .pair .nil (.pair (.natAdd (.var 1) (.var 1)) (.var 0)))
              heqF (by simpa [Val.isTrue] using hFBr)
            have hc2 := EvalTo.cond
              (t := .pair (.snd (.var 2)) (.pair (.natAdd (.var 1) (.var 1)) (.natAdd (.var 0) (.var 1))))
              heqT (by simpa [Val.isTrue] using hc3)
            have hc1 := EvalTo.cond (fBr := .pair .nil (.pair (.natAdd (.var 1) (.var 1)) (.var 0)))
              hisP (by simpa [UnOp.apply, Val.isTrue] using hc2)
            have hst := EvalTo.letIn hf1 (EvalTo.letIn hp2e (EvalTo.letIn hacce hc1))
            simp only [Nat.add_zero] at hst
            refine ⟨_, ?_, FoldNatTo.succ hst hcev⟩
            simp only [Val.size, UnOp.apply] at hremSz ⊢; omega
        | nil =>
          obtain ⟨sc, hsc, hcev⟩ := ih (k + 1) .nil (p2 + p2) acc (by omega) hePos h2k1 (by omega)
          have hc3 := EvalTo.cond
            (t := .pair (.snd (.var 2)) (.pair (.natAdd (.var 1) (.var 1)) (.var 0)))
            heqF (by simpa [Val.isTrue] using hNilBr)
          have hc2 := EvalTo.cond
            (t := .pair (.snd (.var 2)) (.pair (.natAdd (.var 1) (.var 1)) (.natAdd (.var 0) (.var 1))))
            heqT (by simpa [Val.isTrue] using hc3)
          have hc1 := EvalTo.cond (fBr := .pair .nil (.pair (.natAdd (.var 1) (.var 1)) (.var 0)))
            hisP (by simpa [UnOp.apply, Val.isTrue] using hc2)
          have hst := EvalTo.letIn hf1 (EvalTo.letIn hp2e (EvalTo.letIn hacce hc1))
          simp only [Nat.add_zero] at hst
          refine ⟨_, ?_, FoldNatTo.succ hst hcev⟩
          simp only [Val.size, UnOp.apply] at hremSz ⊢; omega
        | pair p q =>
          obtain ⟨sc, hsc, hcev⟩ := ih (k + 1) .nil (p2 + p2) acc (by omega) hePos h2k1 (by omega)
          have hc3 := EvalTo.cond
            (t := .pair (.snd (.var 2)) (.pair (.natAdd (.var 1) (.var 1)) (.var 0)))
            heqF (by simpa [Val.isTrue] using hNilBr)
          have hc2 := EvalTo.cond
            (t := .pair (.snd (.var 2)) (.pair (.natAdd (.var 1) (.var 1)) (.natAdd (.var 0) (.var 1))))
            heqT (by simpa [Val.isTrue] using hc3)
          have hc1 := EvalTo.cond (fBr := .pair .nil (.pair (.natAdd (.var 1) (.var 1)) (.var 0)))
            hisP (by simpa [UnOp.apply, Val.isTrue] using hc2)
          have hst := EvalTo.letIn hf1 (EvalTo.letIn hp2e (EvalTo.letIn hacce hc1))
          simp only [Nat.add_zero] at hst
          refine ⟨_, ?_, FoldNatTo.succ hst hcev⟩
          simp only [Val.size, UnOp.apply] at hremSz ⊢; omega
  obtain ⟨sl, hsl, hlev⟩ := hloop n 0 e 1 0 (by omega) (le_refl _) rfl (by simp)
  have hvarN := EvalTo.var (X := X) (ans := ans) (env := env) (idx := nIdx)
  rw [hn] at hvarN
  have hvarE := EvalTo.var (X := X) (ans := ans) (env := env) (idx := eIdx)
  rw [he] at hvarE
  have hinit := EvalTo.binOp (op := .pair) hvarE
    (EvalTo.binOp (op := .pair) (EvalTo.constNat 1) EvalTo.nil)
  simp only [BinOp.apply, Nat.add_zero] at hinit
  have hfold := EvalTo.foldNat hvarN hinit
    (by simpa [valToNat_natToVal, natToVal_zero] using hlev)
  have hout := EvalTo.unOp (op := .snd) (EvalTo.unOp (op := .snd) hfold)
  simp only [UnOp.apply, Nat.add_zero, vecToNatLoop_eq] at hout
  have hnSz : (natToVal n).size ≤ 2 * n + 1 := size_natToVal_le_linear n
  have hresSz : (natToVal (vecToNat n (valToVec n e))).size ≤ 2 * n + 1 :=
    size_natToVal_le_of_lt_pow n _ (vecToNat_lt n _)
  have hp2End : (vecToNatLoop n e 1 0).2.1 = 2 ^ n := by
    have hgen : ∀ c r p a, (vecToNatLoop c r p a).2.1 = p * 2 ^ c := by
      intro c; induction c with
      | zero => intro r p a; simp [vecToNatLoop]
      | succ c ih =>
        intro r p a; cases r with
        | nil => simp [vecToNatLoop, ih, Nat.pow_succ]; ring
        | bit _ => simp [vecToNatLoop, ih, Nat.pow_succ]; ring
        | pair u v => cases u with
          | nil => simp [vecToNatLoop, ih, Nat.pow_succ]; ring
          | pair _ _ => simp [vecToNatLoop, ih, Nat.pow_succ]; ring
          | bit b => cases b <;> (simp [vecToNatLoop, ih, Nat.pow_succ]; ring)
    simpa using hgen n e 1 0
  have hp2EndSz : (natToVal (vecToNatLoop n e 1 0).2.1).size ≤ 2 * n + 3 := by
    rw [hp2End]; exact size_natToVal_two_pow n
  have h1 : n * (16 * e.size + 50 * n + 120) ≤ n * (20 * e.size + 60 * n + 140) :=
    Nat.mul_le_mul_left n (by omega)
  have h2 : (n + 1) * (20 * e.size + 60 * n + 140) =
      n * (20 * e.size + 60 * n + 140) + (20 * e.size + 60 * n + 140) := by ring
  refine ⟨_, ?_, hout⟩
  have h1Sz : (natToVal 1).size ≤ 3 := size_natToVal_le_linear 1
  have hc1 : constValSteps (natToVal 1) ≤ 9 := by
    have := constValSteps_le (natToVal 1); nlinarith
  simp only [Val.size]; omega

/-- Oracle-free program computing `natToVal (2 ^ k)` from `var kIdx` holding `natToVal k`. -/
def pow2Prog (kIdx : Nat) : OracleProg :=
  .foldNat (.var kIdx) (OracleProg.constNat 1) (.natAdd (.var 1) (.var 1))

/-- `pow2Prog` is syntactically oracle-free. -/
theorem pow2Prog_oracleFree (kIdx : Nat) : (pow2Prog kIdx).OracleFree := by
  simp [pow2Prog, OracleProg.OracleFree, OracleProg.constNat_oracleFree]

/-- Exact evaluation and step bound for `pow2Prog`. -/
theorem evalTo_pow2Prog {X ans env} (kIdx k : Nat)
    (hk : env.getD kIdx .nil = natToVal k) :
    ∃ s : Nat, s ≤ (k + 1) * (10 * k + 30) ∧
      EvalTo X ans env (pow2Prog kIdx) (natToVal (2 ^ k)) s 0 ans := by
  have hloop : ∀ c j, j + c = k →
      ∃ s : Nat, s ≤ c * (8 * k + 20) ∧
        FoldNatTo X ans env (.natAdd (.var 1) (.var 1)) j c
          (natToVal (2 ^ j)) (natToVal (2 ^ k)) s 0 ans := by
    intro c; induction c with
    | zero =>
      intro j hj; have hjk : j = k := by omega
      subst hjk; exact ⟨0, by simp, FoldNatTo.zero⟩
    | succ c ih =>
      intro j hj
      obtain ⟨sc, hsc, hcev⟩ := ih (j + 1) (by omega)
      let env0 := natToVal j :: natToVal (2 ^ j) :: env
      have hadd := EvalTo.binOp (op := .natAdd)
        (EvalTo.var (X := X) (ans := ans) (env := env0) (idx := 1))
        (EvalTo.var (X := X) (ans := ans) (env := env0) (idx := 1))
      simp only [env0, List.getD_cons_succ, List.getD_cons_zero, BinOp.apply,
        valToNat_natToVal, Nat.add_zero] at hadd
      have hpow : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
      rw [hpow] at hadd
      have hsz1 : (natToVal (2 ^ j)).size ≤ 2 * k + 3 :=
        le_trans (size_natToVal_two_pow j) (by omega)
      have hsz2 : (natToVal (2 ^ (j + 1))).size ≤ 2 * k + 3 :=
        le_trans (size_natToVal_two_pow (j + 1)) (by omega)
      have hdist : (c + 1) * (8 * k + 20) = c * (8 * k + 20) + (8 * k + 20) := by ring
      exact ⟨_, by omega, FoldNatTo.succ hadd hcev⟩
  obtain ⟨sl, hsl, hlev⟩ := hloop k 0 (by omega)
  have hvarK := EvalTo.var (X := X) (ans := ans) (env := env) (idx := kIdx)
  rw [hk] at hvarK
  have hfold := EvalTo.foldNat hvarK (EvalTo.constNat 1)
    (by simpa [valToNat_natToVal] using hlev)
  have hkSz : (natToVal k).size ≤ 2 * k + 1 := size_natToVal_le_linear k
  have h1Sz : (natToVal 1).size ≤ 3 := size_natToVal_le_linear 1
  have hc1 : constValSteps (natToVal 1) ≤ 9 := by
    have := constValSteps_le (natToVal 1); nlinarith
  have h1 : k * (8 * k + 20) ≤ k * (10 * k + 30) := Nat.mul_le_mul_left k (by omega)
  have h2 : (k + 1) * (10 * k + 30) = k * (10 * k + 30) + (10 * k + 30) := by ring
  exact ⟨_, by omega, hfold⟩

/-- Oracle-free program mapping every element `e` of list `var listIdx` to
`natToVal (vecToNat n (valToVec n e))` (in reversed order). -/
def mapVecToNatProg (nIdx listIdx : Nat) : OracleProg :=
  .foldList (.var listIdx) .nil (.pair (vecToNatProg (nIdx + 2) 0) (.var 1))

/-- `mapVecToNatProg` is syntactically oracle-free. -/
theorem mapVecToNatProg_oracleFree (nIdx listIdx : Nat) :
    (mapVecToNatProg nIdx listIdx).OracleFree := by
  simp [mapVecToNatProg, OracleProg.OracleFree, vecToNatProg_oracleFree]

/-- Reversed list of `n`-bit vector codes extracted from `valToList v`. -/
def mapVecCodes (n : Nat) (v : Val) : List Nat :=
  (valToList v).reverse.map (fun e => vecToNat n (valToVec n e))

/-- Membership characterization of `mapVecCodes n v`. -/
theorem mem_mapVecCodes_iff (n : Nat) (v : Val) (u : Nat) :
    u ∈ mapVecCodes n v ↔ ∃ w ∈ valToVecList n v, vecToNat n w = u := by
  simp only [mapVecCodes, valToVecList, List.mem_map, List.mem_reverse]
  constructor
  · rintro ⟨e, he, rfl⟩; exact ⟨valToVec n e, ⟨e, he, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨e, he, rfl⟩, rfl⟩; exact ⟨e, he, rfl⟩

/-- Length of `mapVecCodes n v` equals `(valToVecList n v).length`. -/
@[simp] theorem length_mapVecCodes (n : Nat) (v : Val) :
    (mapVecCodes n v).length = (valToVecList n v).length := by
  simp [mapVecCodes, valToVecList]

/-- Every code in `mapVecCodes n v` is strictly below `2 ^ n`. -/
theorem lt_two_pow_of_mem_mapVecCodes {n : Nat} {v : Val} {c : Nat}
    (hc : c ∈ mapVecCodes n v) : c < 2 ^ n := by
  obtain ⟨w, _, rfl⟩ := (mem_mapVecCodes_iff n v c).mp hc
  exact vecToNat_lt n w

/-- Structural size bound for a list of encoded naturals each `< 2 ^ n`. -/
theorem size_listToVal_natCodes {n : Nat} {cs : List Nat} (hcs : ∀ c ∈ cs, c < 2 ^ n) :
    (listToVal (cs.map natToVal)).size ≤ cs.length * (2 * n + 3) + 1 := by
  induction cs with
  | nil => simp [listToVal, Val.size]
  | cons c rest ih =>
    simp only [List.map_cons, listToVal, Val.size, List.length_cons]
    have hc := size_natToVal_le_of_lt_pow n c (hcs c (by simp))
    have hr := ih (fun x hx => hcs x (by simp [hx]))
    have : (rest.length + 1) * (2 * n + 3) = rest.length * (2 * n + 3) + (2 * n + 3) := by ring
    omega

private theorem mem_valToList_size_le : ∀ {v e : Val}, e ∈ valToList v → e.size ≤ v.size
  | .nil, _, h => by simp [valToList] at h
  | .bit _, _, h => by simp [valToList] at h
  | .pair a b, e, h => by
      simp only [valToList, List.mem_cons] at h
      rcases h with rfl | htl
      · simp [Val.size]; omega
      · have := mem_valToList_size_le htl; simp [Val.size]; omega

/-- Exact evaluation and step bound for `mapVecToNatProg`. -/
theorem evalTo_mapVecToNatProg {X ans env} (nIdx listIdx n : Nat) (v : Val)
    (hn : env.getD nIdx .nil = natToVal n) (hv : env.getD listIdx .nil = v) :
    ∃ s : Nat,
      s ≤ ((valToList v).length + 1) * ((n + 1) * (30 * v.size + 70 * n + 160)) ∧
      EvalTo X ans env (mapVecToNatProg nIdx listIdx)
        (listToVal ((mapVecCodes n v).map natToVal)) s 0 ans := by
  let L := (valToList v).length
  have hLle : L ≤ v.size := length_valToList_le v
  have hmemSz : ∀ e ∈ valToList v, e.size ≤ v.size := fun _ he => mem_valToList_size_le he
  have hloop : ∀ (es : List Val) (acc : List Nat),
      es.length + acc.length = L →
      (∀ e ∈ es, e.size ≤ v.size) →
      (∀ a ∈ acc, a < 2 ^ n) →
      ∃ s : Nat,
        s ≤ es.length * ((n + 1) * (30 * v.size + 70 * n + 160)) ∧
        FoldListTo X ans env (.pair (vecToNatProg (nIdx + 2) 0) (.var 1)) es
          (listToVal (acc.map natToVal))
          (listToVal ((es.reverse.map (fun e => vecToNat n (valToVec n e)) ++ acc).map natToVal))
          s 0 ans := by
    intro es; induction es with
    | nil => intro acc _ _ _; exact ⟨0, by simp, FoldListTo.nil⟩
    | cons hd tl ih =>
      intro acc hlen hes hacc
      have hhdSz : hd.size ≤ v.size := hes hd (by simp)
      let c := vecToNat n (valToVec n hd)
      have hcLt : c < 2 ^ n := vecToNat_lt n _
      obtain ⟨stl, hstl, htlev⟩ := ih (c :: acc) (by simp at hlen ⊢; omega)
        (fun e he => hes e (by simp [he]))
        (fun a ha => by simp at ha; rcases ha with rfl | ha; exact hcLt; exact hacc a ha)
      let env0 := hd :: listToVal (acc.map natToVal) :: env
      obtain ⟨sv, hsv, hvev⟩ := evalTo_vecToNatProg (X := X) (ans := ans) (env := env0)
        (nIdx := nIdx + 2) (eIdx := 0) n hd
        (by simp only [env0, List.getD_cons_succ]; exact hn) (by simp [env0])
      have hpr := EvalTo.binOp (op := .pair) hvev
        (EvalTo.var (X := X) (ans := ans) (env := env0) (idx := 1))
      simp only [env0, List.getD_cons_succ, List.getD_cons_zero, BinOp.apply, Nat.add_zero] at hpr
      have haccSz : (listToVal (acc.map natToVal)).size ≤ L * (2 * n + 3) + 1 := by
        have h1 := size_listToVal_natCodes hacc
        have h2 : acc.length * (2 * n + 3) ≤ L * (2 * n + 3) :=
          Nat.mul_le_mul_right _ (by simp at hlen; omega)
        omega
      have hcSz : (natToVal c).size ≤ 2 * n + 1 := size_natToVal_le_of_lt_pow n c hcLt
      have hLmul : L * (2 * n + 3) ≤ (n + 1) * (3 * v.size) := by
        have h1 := Nat.mul_le_mul hLle (by omega : 2 * n + 3 ≤ 3 * (n + 1))
        have : v.size * (3 * (n + 1)) = (n + 1) * (3 * v.size) := by ring
        omega
      have hsv' : sv ≤ (n + 1) * (20 * v.size + 60 * n + 140) :=
        le_trans hsv (Nat.mul_le_mul_left (n + 1) (by omega))
      have hdist : (tl.length + 1) * ((n + 1) * (30 * v.size + 70 * n + 160)) =
          tl.length * ((n + 1) * (30 * v.size + 70 * n + 160)) +
          (n + 1) * (30 * v.size + 70 * n + 160) := by ring
      have hsub : (n + 1) * (30 * v.size + 70 * n + 160) =
          (n + 1) * (20 * v.size + 60 * n + 140) + (n + 1) * (10 * v.size + 10 * n + 20) := by ring
      have hmul6 : 2 * ((n + 1) * (3 * v.size)) = (n + 1) * (6 * v.size) := by ring
      have hmuln : 2 * n + 12 ≤ (n + 1) * (10 * n + 20) := by
        have : (n + 1) * (10 * n + 20) = 10 * n * n + 30 * n + 20 := by ring
        omega
      have hmul10 : (n + 1) * (6 * v.size) + (n + 1) * (10 * n + 20) ≤
          (n + 1) * (10 * v.size + 10 * n + 20) := by
        have : (n + 1) * (10 * v.size + 10 * n + 20) =
            (n + 1) * (6 * v.size) + (n + 1) * (4 * v.size) + (n + 1) * (10 * n + 20) := by ring
        omega
      refine ⟨_, ?_, by
        simpa [List.reverse_cons, List.map_append, List.append_assoc, c, listToVal]
          using FoldListTo.cons hpr htlev⟩
      dsimp only [c] at hcSz
      simp only [List.length_cons, Val.size] at hdist ⊢; omega
  obtain ⟨sl, hsl, hlev⟩ := hloop (valToList v) [] (by simp [L]) hmemSz (by simp)
  rw [List.append_nil] at hlev
  have hvarL := EvalTo.var (X := X) (ans := ans) (env := env) (idx := listIdx)
  rw [hv] at hvarL
  have hfold := EvalTo.foldList hvarL EvalTo.nil hlev
  have hdist : (L + 1) * ((n + 1) * (30 * v.size + 70 * n + 160)) =
      L * ((n + 1) * (30 * v.size + 70 * n + 160)) + (n + 1) * (30 * v.size + 70 * n + 160) := by
    ring
  have hv1 : v.size + 10 ≤ (n + 1) * (30 * v.size + 70 * n + 160) := by
    have : 1 * (30 * v.size + 70 * n + 160) ≤ (n + 1) * (30 * v.size + 70 * n + 160) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨_, ?_, by simpa [mapVecToNatProg, mapVecCodes, Nat.add_zero] using hfold⟩
  dsimp only [L] at hdist hsl; omega

/-- Oracle-free program computing `natToVal (firstMissing N cs)` where `var powIdx` holds
`natToVal N` and `var codesIdx` holds `listToVal (cs.map natToVal)`. -/
def firstMissingProg (powIdx codesIdx : Nat) : OracleProg :=
  .snd (.foldNat (.var powIdx) (.pair (.bit false) .nil)
    (.cond (.fst (.var 1)) (.var 1)
      (.cond
        (.foldList (.var (codesIdx + 2)) (.bit false)
          (.cond (.var 1) (.bit true) (.eqVal (.var 0) (.var 2))))
        (.var 1)
        (.pair (.bit true) (.var 0)))))

/-- `firstMissingProg` is syntactically oracle-free. -/
theorem firstMissingProg_oracleFree (powIdx codesIdx : Nat) :
    (firstMissingProg powIdx codesIdx).OracleFree := by
  simp [firstMissingProg, OracleProg.OracleFree]

/-- Exact evaluation and step bound for `firstMissingProg`. -/
theorem evalTo_firstMissingProg {X ans env} (powIdx codesIdx n N : Nat) (cs : List Nat)
    (hNle : N ≤ 2 ^ n)
    (hcs : ∀ c ∈ cs, c < 2 ^ n)
    (hpow : env.getD powIdx .nil = natToVal N)
    (hcodes : env.getD codesIdx .nil = listToVal (cs.map natToVal)) :
    ∃ s : Nat,
      s ≤ (N + 1) * ((cs.length + 1) * (12 * n + 40) + 40) ∧
      EvalTo X ans env (firstMissingProg powIdx codesIdx)
        (natToVal (firstMissing N cs)) s 0 ans := by
  let codesVal := listToVal (cs.map natToVal)
  have hcodesSz : codesVal.size ≤ cs.length * (2 * n + 3) + 1 := size_listToVal_natCodes hcs
  let memStep : OracleProg := .cond (.var 1) (.bit true) (.eqVal (.var 0) (.var 2))
  have hmemLoop : ∀ (u : Nat) (stVal : Val) (ls : List Nat) (acc : Bool),
      u < 2 ^ n → (∀ c ∈ ls, c < 2 ^ n) →
      ∃ s : Nat, s ≤ ls.length * (6 * n + 20) ∧
        FoldListTo X ans (natToVal u :: stVal :: env) memStep (ls.map natToVal)
          (.bit acc) (.bit (acc || decide (u ∈ ls))) s 0 ans := by
    intro u stVal ls; induction ls with
    | nil => intro acc _ _; exact ⟨0, by simp, by simpa using FoldListTo.nil⟩
    | cons a as ih =>
      intro acc hu hla
      have haLt : a < 2 ^ n := hla a (by simp)
      have haSz : (natToVal a).size ≤ 2 * n + 1 := size_natToVal_le_of_lt_pow n a haLt
      have huSz : (natToVal u).size ≤ 2 * n + 1 := size_natToVal_le_of_lt_pow n u hu
      let acc' : Bool := if acc then true else decide (a = u)
      obtain ⟨stl, hstl, htlev⟩ := ih acc' hu (fun c hc => hla c (by simp [hc]))
      let envM := natToVal a :: Val.bit acc :: natToVal u :: stVal :: env
      have hv1 := EvalTo.var (X := X) (ans := ans) (env := envM) (idx := 1)
      simp only [envM, List.getD_cons_succ, List.getD_cons_zero] at hv1
      have hboolEq : (acc' || decide (u ∈ as)) = (acc || decide (u ∈ a :: as)) := by
        cases acc <;> simp only [acc', Bool.true_or, Bool.false_or, ↓reduceIte,
          Bool.false_eq_true, List.mem_cons]
        by_cases h : a = u
        · subst h; simp
        · have h' : u ≠ a := fun heq => h heq.symm
          simp [h, h']
      have hdist : (as.length + 1) * (6 * n + 20) = as.length * (6 * n + 20) + (6 * n + 20) := by
        ring
      cases acc with
      | true =>
        have hcond := EvalTo.cond (fBr := .eqVal (.var 0) (.var 2)) hv1
          (by simpa [Val.isTrue] using EvalTo.bit (X := X) (ans := ans) (env := envM) (b := true))
        simp only [Nat.add_zero] at hcond
        refine ⟨_, ?_, by
          simpa [List.map_cons, acc', hboolEq] using FoldListTo.cons hcond htlev⟩
        simp only [List.length_cons, Val.size] at hdist ⊢; omega
      | false =>
        have heq := EvalTo.binOp (op := .eqVal)
          (EvalTo.var (X := X) (ans := ans) (env := envM) (idx := 0))
          (EvalTo.var (X := X) (ans := ans) (env := envM) (idx := 2))
        simp only [envM, List.getD_cons_succ, List.getD_cons_zero, BinOp.apply, Nat.add_zero] at heq
        have heqNat : decide (natToVal a = natToVal u) = decide (u = a) := by
          by_cases h : u = a
          · subst h; simp
          · have hne : natToVal a ≠ natToVal u := fun heqV =>
              h (by have := congrArg valToNat heqV; simpa using this.symm)
            simp [h, hne]
        rw [heqNat] at heq
        have hcond := EvalTo.cond (t := .bit true) hv1 (by simpa [Val.isTrue] using heq)
        simp only [Nat.add_zero] at hcond
        have hboolEqF : (decide (u = a) || decide (u ∈ as)) = decide (u ∈ a :: as) := by
          simp [List.mem_cons]
        have haccEq : acc' = decide (u = a) := by
          dsimp only [acc']; by_cases h : u = a
          · subst h; simp
          · have h' : a ≠ u := Ne.symm h; simp [h, h']
        rw [haccEq] at htlev
        have hcons := FoldListTo.cons hcond htlev
        rw [hboolEqF] at hcons
        refine ⟨_, ?_, by simpa [List.map_cons, memStep] using hcons⟩
        simp only [List.length_cons, Val.size] at hdist ⊢; omega
  let outerStep : OracleProg :=
    .cond (.fst (.var 1)) (.var 1)
      (.cond (.foldList (.var (codesIdx + 2)) (.bit false) memStep)
        (.var 1) (.pair (.bit true) (.var 0)))
  have houter : ∀ (c k : Nat) (st : Bool × Nat),
      k + c = N → st.2 < 2 ^ n →
      ∃ s : Nat,
        s ≤ c * ((cs.length + 1) * (12 * n + 40) + 40) ∧
        FoldNatTo X ans env outerStep k c
          (Val.pair (.bit st.1) (natToVal st.2))
          (Val.pair (.bit (firstMissingLoop cs k c st).1)
            (natToVal (firstMissingLoop cs k c st).2)) s 0 ans := by
    intro c; induction c with
    | zero => intro k st _ _; exact ⟨0, by simp, FoldNatTo.zero⟩
    | succ c ih =>
      intro k st hkc hstLt
      have hkLt : k < 2 ^ n := by omega
      have hkSz : (natToVal k).size ≤ 2 * n + 1 := size_natToVal_le_of_lt_pow n k hkLt
      have hst2Sz : (natToVal st.2).size ≤ 2 * n + 1 := size_natToVal_le_of_lt_pow n st.2 hstLt
      let stVal := Val.pair (.bit st.1) (natToVal st.2)
      let st' := firstMissingStep cs st k
      have hst'Lt : st'.2 < 2 ^ n := by
        dsimp only [st', firstMissingStep]; split; · exact hstLt
        · split; · exact hstLt
          · exact hkLt
      obtain ⟨sc, hsc, hcev⟩ := ih (k + 1) st' (by omega) hst'Lt
      let envO := natToVal k :: stVal :: env
      have hf1 := EvalTo.unOp (op := .fst) (EvalTo.var (X := X) (ans := ans) (env := envO) (idx := 1))
      simp only [envO, stVal, List.getD_cons_succ, List.getD_cons_zero, UnOp.apply] at hf1
      have hdist : (c + 1) * ((cs.length + 1) * (12 * n + 40) + 40) =
          c * ((cs.length + 1) * (12 * n + 40) + 40) + ((cs.length + 1) * (12 * n + 40) + 40) := by
        ring
      have hge1 : 12 * n + 40 ≤ (cs.length + 1) * (12 * n + 40) :=
        Nat.le_mul_of_pos_left _ (by omega)
      dsimp only [codesVal] at hcodesSz
      cases hst1 : st.1 with
      | true =>
        have hstEq : st' = st := by simp [st', firstMissingStep, hst1]
        have hisT : (Val.bit st.1).isTrue = true := by simp [hst1, Val.isTrue]
        have hkeep := EvalTo.var (X := X) (ans := ans) (env := envO) (idx := 1)
        simp only [envO, List.getD_cons_succ, List.getD_cons_zero] at hkeep
        have hcond := EvalTo.cond
          (fBr := .cond (.foldList (.var (codesIdx + 2)) (.bit false) memStep)
            (.var 1) (.pair (.bit true) (.var 0)))
          hf1 (by simpa [hisT] using hkeep)
        simp only [Nat.add_zero] at hcond
        have hst1' : st'.1 = st.1 := congrArg Prod.fst hstEq
        have hst2' : st'.2 = st.2 := congrArg Prod.snd hstEq
        rw [hst1', hst2'] at hcev
        have hsucc := FoldNatTo.succ (step := outerStep) hcond hcev
        refine ⟨_, ?_, by
          simpa [firstMissingLoop, show firstMissingStep cs st k = st from hstEq, hstEq, stVal, hst1]
            using hsucc⟩
        simp only [Val.size] at hdist ⊢; omega
      | false =>
        have hisF : (Val.bit st.1).isTrue = false := by simp [hst1, Val.isTrue]
        obtain ⟨sm, hsm, hmev⟩ := hmemLoop k stVal cs false hkLt hcs
        have hvarC := EvalTo.var (X := X) (ans := ans) (env := envO) (idx := codesIdx + 2)
        simp only [envO, List.getD_cons_succ, hcodes] at hvarC
        have hfl := EvalTo.foldList hvarC (EvalTo.bit (b := false))
          (by simpa [valToList_listToVal, Bool.false_or] using hmev)
        simp only [Nat.add_zero] at hfl
        have hmulMem : cs.length * (6 * n + 20) + cs.length * (2 * n + 3) + (12 * n + 40) ≤
            (cs.length + 1) * (12 * n + 40) := by
          have h1 : cs.length * (6 * n + 20) + cs.length * (2 * n + 3) =
              cs.length * (8 * n + 23) := by ring
          have h2 : cs.length * (8 * n + 23) ≤ cs.length * (12 * n + 40) :=
            Nat.mul_le_mul_left _ (by omega)
          have h3 : (cs.length + 1) * (12 * n + 40) =
              cs.length * (12 * n + 40) + (12 * n + 40) := by ring
          omega
        by_cases hmem : k ∈ cs
        · have hstEq : st' = st := by simp [st', firstMissingStep, hst1, hmem]
          have hkeep := EvalTo.var (X := X) (ans := ans) (env := envO) (idx := 1)
          simp only [envO, List.getD_cons_succ, List.getD_cons_zero] at hkeep
          have hc2 := EvalTo.cond (fBr := .pair (.bit true) (.var 0)) hfl
            (by simpa [hmem, Val.isTrue] using hkeep)
          have hc1 := EvalTo.cond (t := .var 1) hf1 (by simpa [hisF] using hc2)
          simp only [Nat.add_zero] at hc1
          have hst1' : st'.1 = st.1 := congrArg Prod.fst hstEq
          have hst2' : st'.2 = st.2 := congrArg Prod.snd hstEq
          rw [hst1', hst2'] at hcev
          have hsucc := FoldNatTo.succ (step := outerStep) hc1 hcev
          refine ⟨_, ?_, by
            simpa [firstMissingLoop, show firstMissingStep cs st k = st from hstEq, hstEq, stVal, hst1]
              using hsucc⟩
          simp only [Val.size] at hdist hcodesSz ⊢; omega
        · have hstEq : st' = (true, k) := by simp [st', firstMissingStep, hst1, hmem]
          have hpair := EvalTo.binOp (op := .pair)
            (EvalTo.bit (X := X) (ans := ans) (env := envO) (b := true))
            (EvalTo.var (X := X) (ans := ans) (env := envO) (idx := 0))
          simp only [envO, List.getD_cons_zero, BinOp.apply, Nat.add_zero] at hpair
          have hc2 := EvalTo.cond (t := .var 1) hfl (by simpa [hmem, Val.isTrue] using hpair)
          have hc1 := EvalTo.cond (t := .var 1) hf1 (by simpa [hisF] using hc2)
          simp only [Nat.add_zero] at hc1
          have hst1' : st'.1 = true := congrArg Prod.fst hstEq
          have hst2' : st'.2 = k := congrArg Prod.snd hstEq
          rw [hst1', hst2'] at hcev
          have hsucc := FoldNatTo.succ (step := outerStep) hc1 hcev
          refine ⟨_, ?_, by
            simpa [firstMissingLoop, show firstMissingStep cs st k = (true, k) from hstEq, hstEq,
              stVal, hst1] using hsucc⟩
          simp only [Val.size] at hdist hcodesSz ⊢; omega
  have h0lt : 0 < 2 ^ n := Nat.pow_pos (by omega)
  obtain ⟨so, hso, hoev⟩ := houter N 0 (false, 0) (by omega) h0lt
  have hvarP := EvalTo.var (X := X) (ans := ans) (env := env) (idx := powIdx)
  rw [hpow] at hvarP
  have hinit := EvalTo.binOp (op := .pair) (EvalTo.bit (X := X) (ans := ans) (env := env) (b := false))
    EvalTo.nil
  simp only [BinOp.apply, Nat.add_zero] at hinit
  have hfold := EvalTo.foldNat hvarP hinit (by simpa [valToNat_natToVal, natToVal_zero] using hoev)
  have hsnd := EvalTo.unOp (op := .snd) hfold
  simp only [UnOp.apply, Nat.add_zero] at hsnd
  have hNSz : (natToVal N).size ≤ 2 * n + 3 := by
    have hlt : N < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
    exact size_natToVal_le_of_lt_pow (n + 1) N hlt
  have hresLt : firstMissing N cs < 2 ^ n := by
    have hgen : ∀ (c k : Nat) (st : Bool × Nat), k + c ≤ N → st.2 < 2 ^ n →
        (firstMissingLoop cs k c st).2 < 2 ^ n := by
      intro c; induction c with
      | zero => intro k st _ h; exact h
      | succ c ih =>
        intro k st hkc h
        apply ih (k + 1) _ (by omega)
        dsimp only [firstMissingStep]; split; · exact h
        · split; · exact h
          · omega
    exact hgen N 0 (false, 0) (by omega) h0lt
  have hresSz : (natToVal (firstMissing N cs)).size ≤ 2 * n + 1 :=
    size_natToVal_le_of_lt_pow n _ hresLt
  have hdist : (N + 1) * ((cs.length + 1) * (12 * n + 40) + 40) =
      N * ((cs.length + 1) * (12 * n + 40) + 40) + ((cs.length + 1) * (12 * n + 40) + 40) := by
    ring
  refine ⟨_, ?_, by simpa [firstMissing, firstMissingProg, outerStep, memStep] using hsnd⟩
  have h1 : 12 * n + 40 ≤ (cs.length + 1) * (12 * n + 40) :=
    Nat.le_mul_of_pos_left _ (by omega)
  simp only [Val.size, firstMissing] at hresSz ⊢; omega

/-! ## Section 2: Unconditional `p`-Superterse Language in `E` -/

/-- Elementary quadratic-vs-exponential domination: `r ^ 2 ≤ 2 ^ r` for all `r ≥ 4`. -/
theorem sq_le_two_pow {r : Nat} (hr : 4 ≤ r) : r * r ≤ 2 ^ r := by
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 4
    · have hk3 : k = 3 := by omega
      subst hk3; decide
    · have hih := ih (by omega)
      have hlin : 2 * k + 1 ≤ k * k := by nlinarith
      rw [Nat.pow_succ]
      nlinarith

/-- Linear-vs-exponential domination: for any constant `C`, `C * r + C ≤ 2 ^ r` once `r ≥ max 4 (2 * C)`. -/
theorem linear_le_two_pow (C : Nat) {r : Nat} (hr4 : 4 ≤ r) (hrC : 2 * C ≤ r) :
    C * r + C ≤ 2 ^ r := by
  have hsq := sq_le_two_pow hr4
  have h1 : C * r + C ≤ 2 * C * r := by nlinarith
  have h2 : 2 * C * r ≤ r * r := Nat.mul_le_mul_right r hrC
  omega

/-- Every polynomial bound `B.eval (n * m)` is dominated by `2 ^ m` for all sufficiently large `m`. -/
theorem polyBound_mul_le_two_pow (B : PolyBound) (n : Nat) :
    ∃ M₀ : Nat, ∀ m : Nat, M₀ ≤ m → B.eval (n * m) ≤ 2 ^ m := by
  let D := B.deg + 1
  let C := n * D + 1
  let R₀ := max 4 (max (2 * B.coeff) (2 * C))
  refine ⟨D * R₀, fun m hm => ?_⟩
  let r := m / D
  have hDpos : 0 < D := by dsimp only [D]; omega
  have hrR0 : R₀ ≤ r := (Nat.le_div_iff_mul_le hDpos).mpr (by rw [Nat.mul_comm]; exact hm)
  have hr4 : 4 ≤ r := le_trans (le_max_left _ _) hrR0
  have hrA : 2 * B.coeff ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hrR0
  have hrC : 2 * C ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hrR0
  have hmLt : m < D * (r + 1) := by
    have := Nat.lt_div_mul_add hDpos (a := m)
    dsimp only [r]; nlinarith
  have hbase : n * m + 1 ≤ 2 ^ r := by
    have h1 : n * m + 1 ≤ C * r + C := by dsimp only [C]; nlinarith
    exact le_trans h1 (linear_le_two_pow C hr4 hrC)
  have hcoeff : 2 * B.coeff ≤ 2 ^ r :=
    le_trans hrA (Nat.le_of_lt Nat.lt_two_pow_self)
  have hpow1 : (n * m + 1) ^ B.deg ≤ (2 ^ r) ^ B.deg := Nat.pow_le_pow_left hbase B.deg
  have hpos : 1 ≤ (n * m + 1) ^ B.deg := Nat.one_le_pow _ _ (by omega)
  have heval : B.eval (n * m) ≤ (2 * B.coeff) * (n * m + 1) ^ B.deg := by
    unfold PolyBound.eval; nlinarith
  have hprod : (2 * B.coeff) * (n * m + 1) ^ B.deg ≤ 2 ^ r * (2 ^ r) ^ B.deg :=
    Nat.mul_le_mul hcoeff hpow1
  have hpowEq : 2 ^ r * (2 ^ r) ^ B.deg = 2 ^ (D * r) := by
    dsimp only [D]; rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
  have hDr : D * r ≤ m := Nat.mul_div_le m D
  have hmono : 2 ^ (D * r) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hDr
  omega

/-- Oracle-free program computing `wordToVal (bitsOfNat m u)` where `var mIdx` holds `natToVal m`
and `var uIdx` holds `natToVal u`. -/
def buildDynBitsProg (mIdx uIdx : Nat) : OracleProg :=
  .foldNat (.var mIdx) .nil
    (.pair
      (.natTestBit (.var (uIdx + 2))
        (.natSub (.natSub (.var (mIdx + 2)) (OracleProg.constNat 1)) (.var 0)))
      (.var 1))

/-- `buildDynBitsProg` is syntactically oracle-free. -/
theorem buildDynBitsProg_oracleFree (mIdx uIdx : Nat) :
    (buildDynBitsProg mIdx uIdx).OracleFree := by
  simp [buildDynBitsProg, OracleProg.OracleFree, OracleProg.constNat_oracleFree]

private def dynTailBits (m u t : Nat) : Word :=
  (List.range t).map (fun i => u.testBit (m - t + i))

private theorem dynTailBits_succ {m u t : Nat} (ht : t < m) :
    u.testBit (m - 1 - t) :: dynTailBits m u t = dynTailBits m u (t + 1) := by
  apply List.ext_getElem; · simp [dynTailBits]
  · intro i h1 h2; cases i with
    | zero =>
      simp only [List.getElem_cons_zero, dynTailBits, List.getElem_map, List.getElem_range]
      congr 1; omega
    | succ j =>
      simp only [List.getElem_cons_succ, dynTailBits, List.getElem_map, List.getElem_range]
      congr 1; omega

/-- Exact evaluation and step bound for `buildDynBitsProg`. -/
theorem evalTo_buildDynBitsProg {X ans env} (mIdx uIdx m u : Nat)
    (hu : u ≤ m)
    (hm : env.getD mIdx .nil = natToVal m) (huEnv : env.getD uIdx .nil = natToVal u) :
    ∃ s : Nat, s ≤ (m + 1) * (16 * m + 60) ∧
      EvalTo X ans env (buildDynBitsProg mIdx uIdx) (wordToVal (bitsOfNat m u)) s 0 ans := by
  let step : OracleProg :=
    .pair
      (.natTestBit (.var (uIdx + 2))
        (.natSub (.natSub (.var (mIdx + 2)) (OracleProg.constNat 1)) (.var 0)))
      (.var 1)
  have hmSz : (natToVal m).size ≤ 2 * m + 1 := size_natToVal_le_linear m
  have huSz : (natToVal u).size ≤ 2 * m + 1 := le_trans (size_natToVal_le_linear u) (by omega)
  have h1Sz : (natToVal 1).size ≤ 3 := size_natToVal_le_linear 1
  have hc1 : constValSteps (natToVal 1) ≤ 9 := by
    have := constValSteps_le (natToVal 1); nlinarith
  have hloop : ∀ c k, k + c = m →
      ∃ s : Nat, s ≤ c * (14 * m + 50) ∧
        FoldNatTo X ans env step k c
          (wordToVal (dynTailBits m u k)) (wordToVal (dynTailBits m u m)) s 0 ans := by
    intro c; induction c with
    | zero =>
      intro k hk; have hkm : k = m := by omega
      subst hkm; exact ⟨0, by simp, FoldNatTo.zero⟩
    | succ c ih =>
      intro k hk
      obtain ⟨sc, hsc, hcev⟩ := ih (k + 1) (by omega)
      let env0 := natToVal k :: wordToVal (dynTailBits m u k) :: env
      have hsub1 := EvalTo.binOp (op := .natSub)
        (EvalTo.var (X := X) (ans := ans) (env := env0) (idx := mIdx + 2))
        (EvalTo.constNat 1)
      simp only [env0, List.getD_cons_succ, hm, BinOp.apply, valToNat_natToVal, Nat.add_zero] at hsub1
      have hsub2 := EvalTo.binOp (op := .natSub) hsub1
        (EvalTo.var (X := X) (ans := ans) (env := env0) (idx := 0))
      simp only [env0, List.getD_cons_zero, BinOp.apply, valToNat_natToVal, Nat.add_zero] at hsub2
      have htb := EvalTo.binOp (op := .natTestBit)
        (EvalTo.var (X := X) (ans := ans) (env := env0) (idx := uIdx + 2)) hsub2
      simp only [env0, List.getD_cons_succ, huEnv, BinOp.apply, valToNat_natToVal, Nat.add_zero] at htb
      have hpr := EvalTo.binOp (op := .pair) htb
        (EvalTo.var (X := X) (ans := ans) (env := env0) (idx := 1))
      simp only [env0, List.getD_cons_succ, List.getD_cons_zero, BinOp.apply, Nat.add_zero] at hpr
      have hwordEq : Val.pair (.bit (u.testBit (m - 1 - k))) (wordToVal (dynTailBits m u k)) =
          wordToVal (dynTailBits m u (k + 1)) := by
        rw [← dynTailBits_succ (by omega : k < m)]; rfl
      rw [hwordEq] at hpr
      have hkSz : (natToVal k).size ≤ 2 * m + 1 := le_trans (size_natToVal_le_linear k) (by omega)
      have hm1Sz : (natToVal (m - 1)).size ≤ 2 * m + 1 :=
        le_trans (size_natToVal_le_linear (m - 1)) (by omega)
      have hmkSz : (natToVal (m - 1 - k)).size ≤ 2 * m + 1 :=
        le_trans (size_natToVal_le_linear (m - 1 - k)) (by omega)
      have hw1Sz : (wordToVal (dynTailBits m u k)).size ≤ 2 * m + 1 := by
        simp [dynTailBits]; omega
      have hw2Sz : (wordToVal (dynTailBits m u (k + 1))).size ≤ 2 * m + 1 := by
        simp [dynTailBits]; omega
      have hdist : (c + 1) * (14 * m + 50) = c * (14 * m + 50) + (14 * m + 50) := by ring
      refine ⟨_, ?_, FoldNatTo.succ hpr hcev⟩
      simp only [Val.size] at hdist ⊢; omega
  obtain ⟨sl, hsl, hlev⟩ := hloop m 0 (by omega)
  have hvarM := EvalTo.var (X := X) (ans := ans) (env := env) (idx := mIdx)
  rw [hm] at hvarM
  have htail : dynTailBits m u m = bitsOfNat m u := by simp [dynTailBits, bitsOfNat]
  rw [htail] at hlev
  have hfold := EvalTo.foldNat hvarM EvalTo.nil
    (by simpa [valToNat_natToVal, dynTailBits, wordToVal] using hlev)
  simp only [Nat.add_zero] at hfold
  have h1 : m * (14 * m + 50) ≤ m * (16 * m + 60) := Nat.mul_le_mul_left m (by omega)
  have h2 : (m + 1) * (16 * m + 60) = m * (16 * m + 60) + (16 * m + 60) := by ring
  exact ⟨_, by omega, hfold⟩

/-- Oracle-free program constructing `tupleToVal n (fun i => bitsOfNat m i.val)` where
`var nIdx` holds `natToVal n` and `var mIdx` holds `natToVal m`. -/
def buildTupleProg (nIdx mIdx : Nat) : OracleProg :=
  .foldNat (.var nIdx) .nil
    (.letIn (.natSub (.natSub (.var (nIdx + 2)) (OracleProg.constNat 1)) (.var 0))
      (.pair (buildDynBitsProg (mIdx + 3) 0) (.var 2)))

/-- `buildTupleProg` is syntactically oracle-free. -/
theorem buildTupleProg_oracleFree (nIdx mIdx : Nat) :
    (buildTupleProg nIdx mIdx).OracleFree := by
  simp [buildTupleProg, OracleProg.OracleFree, OracleProg.constNat_oracleFree,
    buildDynBitsProg_oracleFree]

private def tailTuple (n m t : Nat) : List Val :=
  (List.range t).map (fun i => wordToVal (bitsOfNat m (n - t + i)))

private theorem tailTuple_succ {n m t : Nat} (ht : t < n) :
    wordToVal (bitsOfNat m (n - 1 - t)) :: tailTuple n m t = tailTuple n m (t + 1) := by
  apply List.ext_getElem; · simp [tailTuple]
  · intro i h1 h2; cases i with
    | zero =>
      simp only [List.getElem_cons_zero, tailTuple, List.getElem_map, List.getElem_range]
      congr 2; omega
    | succ j =>
      simp only [List.getElem_cons_succ, tailTuple, List.getElem_map, List.getElem_range]
      congr 2; omega

private theorem sum_replicate_nat (k c : Nat) : (List.replicate k c).sum = k * c := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]; ring

private theorem size_listToVal_tailTuple (n m t : Nat) :
    (listToVal (tailTuple n m t)).size ≤ t * (2 * m + 2) + 1 := by
  rw [size_listToVal]
  have hlen : (tailTuple n m t).length = t := by simp [tailTuple]
  have hsum : ((tailTuple n m t).map Val.size).sum = t * (2 * m + 1) := by
    simp only [tailTuple, List.map_map, Function.comp_def, size_wordToVal, length_bitsOfNat,
      List.map_const', List.length_range, sum_replicate_nat]
  rw [hlen, hsum]; nlinarith

/-- Exact evaluation and step bound for `buildTupleProg`. -/
theorem evalTo_buildTupleProg {X ans env} (nIdx mIdx n m : Nat)
    (hnm : n ≤ m)
    (hn : env.getD nIdx .nil = natToVal n) (hm : env.getD mIdx .nil = natToVal m) :
    ∃ s : Nat, s ≤ (m + 1) ^ 3 * 40 + 400 ∧
      EvalTo X ans env (buildTupleProg nIdx mIdx)
        (tupleToVal n (fun i => bitsOfNat m i.val)) s 0 ans := by
  let step : OracleProg :=
    .letIn (.natSub (.natSub (.var (nIdx + 2)) (OracleProg.constNat 1)) (.var 0))
      (.pair (buildDynBitsProg (mIdx + 3) 0) (.var 2))
  have hnSz : (natToVal n).size ≤ 2 * m + 1 := le_trans (size_natToVal_le_linear n) (by omega)
  have h1Sz : (natToVal 1).size ≤ 3 := size_natToVal_le_linear 1
  have hc1 : constValSteps (natToVal 1) ≤ 9 := by
    have := constValSteps_le (natToVal 1); nlinarith
  have hloop : ∀ c k, k + c = n →
      ∃ s : Nat, s ≤ c * ((m + 1) * (24 * m + 80) + 100) ∧
        FoldNatTo X ans env step k c
          (listToVal (tailTuple n m k)) (listToVal (tailTuple n m n)) s 0 ans := by
    intro c; induction c with
    | zero =>
      intro k hk; have hkn : k = n := by omega
      subst hkn; exact ⟨0, by simp, FoldNatTo.zero⟩
    | succ c ih =>
      intro k hk
      obtain ⟨sc, hsc, hcev⟩ := ih (k + 1) (by omega)
      let j := n - 1 - k
      let env0 := natToVal k :: listToVal (tailTuple n m k) :: env
      have hsub1 := EvalTo.binOp (op := .natSub)
        (EvalTo.var (X := X) (ans := ans) (env := env0) (idx := nIdx + 2))
        (EvalTo.constNat 1)
      simp only [env0, List.getD_cons_succ, hn, BinOp.apply, valToNat_natToVal, Nat.add_zero] at hsub1
      have hsub2 := EvalTo.binOp (op := .natSub) hsub1
        (EvalTo.var (X := X) (ans := ans) (env := env0) (idx := 0))
      simp only [env0, List.getD_cons_zero, BinOp.apply, valToNat_natToVal, Nat.add_zero] at hsub2
      let env1 := natToVal j :: env0
      obtain ⟨sb, hsb, hbev⟩ := evalTo_buildDynBitsProg (X := X) (ans := ans) (env := env1)
        (mIdx := mIdx + 3) (uIdx := 0) m j (by dsimp only [j]; omega)
        (by simp only [env1, env0, List.getD_cons_succ]; exact hm) (by simp [env1])
      have hpr := EvalTo.binOp (op := .pair) hbev
        (EvalTo.var (X := X) (ans := ans) (env := env1) (idx := 2))
      simp only [env1, env0, List.getD_cons_succ, List.getD_cons_zero, BinOp.apply, Nat.add_zero] at hpr
      have hlistEq : Val.pair (wordToVal (bitsOfNat m j)) (listToVal (tailTuple n m k)) =
          listToVal (tailTuple n m (k + 1)) := by
        dsimp only [j]; rw [← tailTuple_succ (by omega : k < n)]; rfl
      rw [hlistEq] at hpr
      have hlet := EvalTo.letIn hsub2 hpr; simp only [Nat.add_zero] at hlet
      have hkSz : (natToVal k).size ≤ 2 * m + 1 := le_trans (size_natToVal_le_linear k) (by omega)
      have hn1Sz : (natToVal (n - 1)).size ≤ 2 * m + 1 :=
        le_trans (size_natToVal_le_linear (n - 1)) (by omega)
      have hjSz : (natToVal j).size ≤ 2 * m + 1 :=
        le_trans (size_natToVal_le_linear j) (by dsimp only [j]; omega)
      have ht1Sz : (listToVal (tailTuple n m k)).size ≤ m * (2 * m + 2) + 1 :=
        le_trans (size_listToVal_tailTuple n m k) (by nlinarith)
      have ht2Sz : (listToVal (tailTuple n m (k + 1))).size ≤ m * (2 * m + 2) + 1 :=
        le_trans (size_listToVal_tailTuple n m (k + 1)) (by nlinarith)
      have hdist : (c + 1) * ((m + 1) * (24 * m + 80) + 100) =
          c * ((m + 1) * (24 * m + 80) + 100) + ((m + 1) * (24 * m + 80) + 100) := by ring
      have hpoly : (m + 1) * (16 * m + 60) + 2 * (m * (2 * m + 2) + 1) + 14 * m + 40 ≤
          (m + 1) * (24 * m + 80) + 100 := by nlinarith
      refine ⟨_, ?_, FoldNatTo.succ hlet hcev⟩
      dsimp only [j] at hjSz; omega
  obtain ⟨sl, hsl, hlev⟩ := hloop n 0 (by omega)
  have hvarN := EvalTo.var (X := X) (ans := ans) (env := env) (idx := nIdx)
  rw [hn] at hvarN
  have htEnd : listToVal (tailTuple n m n) = tupleToVal n (fun i => bitsOfNat m i.val) := by
    unfold tupleToVal; congr 1
    apply List.ext_getElem; · simp [tailTuple]
    · intro i h1 h2; simp [tailTuple]
  rw [htEnd] at hlev
  have hfold := EvalTo.foldNat hvarN EvalTo.nil
    (by simpa [valToNat_natToVal, tailTuple, listToVal] using hlev)
  simp only [Nat.add_zero] at hfold
  have hbound : n * ((m + 1) * (24 * m + 80) + 100) + (2 * m + 10) ≤ (m + 1) ^ 3 * 40 + 400 := by
    have h1 : n * ((m + 1) * (24 * m + 80) + 100) ≤ m * ((m + 1) * (24 * m + 80) + 100) :=
      Nat.mul_le_mul_right _ hnm
    nlinarith
  exact ⟨_, by omega, hfold⟩

/-- Explicit stage-diagonalizing language `superterseE` constructed to defeat every polynomial-time
`(n, 2 ^ n - 1)`-enumerator while remaining decidable in linear-exponential time `InE`. -/
def superterseE (w : Word) : Bool :=
  let m := w.length
  let s := (Nat.unpair m).1
  let up := Nat.unpair s
  let n := up.1 + 1
  let code := up.2
  if 2 * n + 1 < m then
    if natOfBits w < n then
      let tup := tupleToVal n (fun i => bitsOfNat m i.val)
      let rVal :=
        match decodeProg code with
        | none => Val.nil
        | some pInner =>
          match evalCore none [] [tup] pInner (2 ^ m) with
          | none => Val.nil
          | some rIn => rIn.val
      let uStar := firstMissing (2 ^ n) (mapVecCodes n rVal)
      uStar.testBit (natOfBits w)
    else false
  else false

/-- Concrete oracle-free `OracleProg` deciding `superterseE` in `2 ^ (20 * (m + 1))` steps. -/
def superterseEProg : OracleProg :=
  .letIn (.natDiv2 (.valSize (.var 0)))
    (.letIn (.fst (.natUnpair (.var 0)))
      (.letIn (.natUnpair (.var 0))
        (.letIn (.natAdd (.fst (.var 0)) (OracleProg.constNat 1))
          (.letIn (.snd (.var 1))
            (.cond (.natLt (.natAdd (.natAdd (.var 1) (.var 1)) (OracleProg.constNat 1)) (.var 4))
              (.cond (.natLt (.var 5) (.var 1))
                (.letIn (buildTupleProg 1 4)
                  (.letIn (pow2Prog 5)
                    (.letIn (.snd (.sim (.var 2) (.var 1) .nil (.var 0)))
                      (.letIn (mapVecToNatProg 4 0)
                        (.letIn (pow2Prog 5)
                          (.letIn (firstMissingProg 0 1)
                            (.natTestBit (.var 0) (.var 11))))))))
                (.bit false))
              (.bit false))))))

/-- `superterseEProg` is syntactically oracle-free. -/
theorem superterseEProg_oracleFree : superterseEProg.OracleFree := by
  simp [superterseEProg, OracleProg.OracleFree, OracleProg.constNat_oracleFree,
    buildTupleProg_oracleFree, pow2Prog_oracleFree, mapVecToNatProg_oracleFree,
    firstMissingProg_oracleFree]

private theorem poly_m_le_two_pow_exp (m : Nat) :
    (m + 1) ^ 3 * 500 + 5000 ≤ 2 ^ (4 * m + 16) := by
  have h1 : m + 1 ≤ 2 ^ (m + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have h3 : (m + 1) ^ 3 ≤ (2 ^ (m + 1)) ^ 3 := Nat.pow_le_pow_left h1 3
  have hp3 : (2 ^ (m + 1)) ^ 3 = 2 ^ (3 * m + 3) := by
    rw [← Nat.pow_mul]; congr 1; ring
  have hmono : 2 ^ (3 * m + 3) ≤ 2 ^ (4 * m + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 1 ≤ 2 ^ (4 * m + 3) := Nat.one_le_pow _ _ (by omega)
  have hexp : 2 ^ (4 * m + 16) = 8192 * 2 ^ (4 * m + 3) := by
    rw [show 4 * m + 16 = 13 + (4 * m + 3) by omega, Nat.pow_add]
  omega

/-- Helper projecting the simulated output value of `.snd (.sim code arg .nil budget)`. -/
theorem evalTo_snd_sim {X ans env code arg budget c b s1 s2 s3} {a : Val}
    (h1 : EvalTo X ans env code (natToVal c) s1 0 ans)
    (h2 : EvalTo X ans env arg a s2 0 ans)
    (h3 : EvalTo X ans env budget (natToVal b) s3 0 ans) :
    let rVal := match decodeProg c with
      | none => Val.nil
      | some pInner => match evalCore none [] [a] pInner b with
        | none => Val.nil | some rIn => rIn.val
    EvalTo X ans env (.snd (.sim code arg .nil budget)) rVal
      (1 + (1 + (s1 + s2 + 1 + s3) + b + 2) + rVal.size) 0 ans := by
  intro rVal
  have hsim := EvalTo.sim h1 h2 (EvalTo.nil (X := X) (ans := ans) (env := env)) h3
  have hsnd := EvalTo.unOp (op := .snd) hsim
  simp only [valToNat_natToVal, Nat.add_zero] at hsnd
  dsimp only [rVal]
  cases hd : decodeProg c with
  | none => simpa [hd, UnOp.apply] using hsnd
  | some pInner =>
    simp only [hd, show valToWord .nil = [] from rfl] at hsnd ⊢
    cases hev : evalCore none [] [a] pInner b with
    | none => simpa [hev, UnOp.apply] using hsnd
    | some rIn => simpa [hev, UnOp.apply] using hsnd

private theorem superterseE_body_budget {m n stup sbud smap spn sfm rSz rLen csLen tupSz : Nat}
    (hnm : n ≤ m)
    (hstup : stup ≤ (m + 1) ^ 3 * 40 + 400)
    (hsbud : sbud ≤ (m + 1) * (10 * m + 30))
    (hrSz : rSz ≤ 2 ^ m + 1) (hrLen : rLen ≤ 2 ^ m + 1) (hcsLen : csLen ≤ 2 ^ m + 1)
    (htupSz : tupSz ≤ 2 * m * m + 2 * m + 1)
    (hsmap : smap ≤ (rLen + 1) * ((n + 1) * (30 * rSz + 70 * n + 160)))
    (hspn : spn ≤ (n + 1) * (10 * n + 30))
    (hsfm : sfm ≤ (2 ^ n + 1) * ((csLen + 1) * (12 * n + 40) + 40)) :
    stup + sbud + smap + spn + sfm + rSz + tupSz + 2 ^ m + 300 * m + 600 ≤ 2 ^ (20 * (m + 1)) := by
  have hpolyBig := poly_m_le_two_pow_exp m
  have h2nLe : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hnm
  have hm2m : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
  have hmp1 : m + 1 ≤ 2 ^ (m + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have hsmapB : smap ≤ 2 ^ (4 * m + 16) := by
    have h1 : rLen + 1 ≤ 2 ^ (m + 2) := by rw [show m + 2 = 2 + m by omega, Nat.pow_add]; omega
    have h2 : n + 1 ≤ 2 ^ (m + 1) := by omega
    have h3 : 30 * rSz + 70 * n + 160 ≤ 2 ^ (m + 9) := by
      rw [show m + 9 = 9 + m by omega, Nat.pow_add]; omega
    have h4 := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
    have h5 : 2 ^ (m + 2) * (2 ^ (m + 1) * 2 ^ (m + 9)) = 2 ^ (3 * m + 12) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have h6 : 2 ^ (3 * m + 12) ≤ 2 ^ (4 * m + 16) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hsfmB : sfm ≤ 2 ^ (4 * m + 16) := by
    have h1 : 2 ^ n + 1 ≤ 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    have h2 : csLen + 1 ≤ 2 ^ (m + 2) := by rw [show m + 2 = 2 + m by omega, Nat.pow_add]; omega
    have h3 : 12 * n + 40 ≤ 2 ^ (m + 7) := by
      rw [show m + 7 = 7 + m by omega, Nat.pow_add]; omega
    have h4 : (csLen + 1) * (12 * n + 40) + 40 ≤ 2 ^ (2 * m + 10) := by
      have ha := Nat.mul_le_mul h2 h3
      have hb : 2 ^ (m + 2) * 2 ^ (m + 7) = 2 ^ (2 * m + 9) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hc : 2 ^ (2 * m + 10) = 2 * 2 ^ (2 * m + 9) := by
        rw [show 2 * m + 10 = (2 * m + 9) + 1 by omega, Nat.pow_succ]; omega
      have hd : 40 ≤ 2 ^ (2 * m + 9) := by
        have : 2 ^ 9 ≤ 2 ^ (2 * m + 9) := Nat.pow_le_pow_right (by omega) (by omega); omega
      omega
    have h5 := Nat.mul_le_mul h1 h4
    have h6 : 2 ^ (m + 1) * 2 ^ (2 * m + 10) = 2 ^ (3 * m + 11) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h7 : 2 ^ (3 * m + 11) ≤ 2 ^ (4 * m + 16) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hspnB : spn ≤ (m + 1) * (10 * m + 30) :=
    le_trans hspn (Nat.mul_le_mul (by omega) (by omega))
  have hsq : m * m ≤ (m + 1) ^ 3 := by
    have : (m + 1) ^ 3 = m * m * m + 3 * (m * m) + 3 * m + 1 := by ring
    omega
  have hlinM : m ≤ m * m + 1 := by cases m <;> nlinarith
  have hq1 : (m + 1) * (10 * m + 30) = 10 * (m * m) + 40 * m + 30 := by ring
  have h2m2 : 2 * m * m = 2 * (m * m) := by ring
  have hquadB : stup + sbud + spn + tupSz + 300 * m + 600 ≤ 2 ^ (4 * m + 16) := by omega
  have h2mLe : 2 ^ m ≤ 2 ^ (4 * m + 16) := Nat.pow_le_pow_right (by omega) (by omega)
  have hbig : 8 * 2 ^ (4 * m + 16) ≤ 2 ^ (20 * (m + 1)) := by
    have h8eq : 8 * 2 ^ (4 * m + 16) = 2 ^ (4 * m + 19) := by
      have h3 : 2 ^ 3 * 2 ^ (4 * m + 16) = 2 ^ (3 + (4 * m + 16)) := (Nat.pow_add 2 3 _).symm
      rw [show 4 * m + 19 = 3 + (4 * m + 16) by omega]; exact h3
    have : 2 ^ (4 * m + 19) ≤ 2 ^ (20 * (m + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  omega

/-- `superterseE` is decidable in linear-exponential time `InE`. -/
theorem superterseE_inE : InE superterseE := by
  refine ⟨superterseEProg, 20, superterseEProg_oracleFree, fun w => ?_⟩
  let m := w.length
  let s := (Nat.unpair m).1
  let up := Nat.unpair s
  let n := up.1 + 1
  let code := up.2
  have hsLe : s ≤ m := Nat.unpair_left_le m
  have hn0Le : up.1 ≤ s := Nat.unpair_left_le s
  have hcodeLe : code ≤ s := Nat.unpair_right_le s
  have hwSz : (wordToVal w).size = 2 * m + 1 := size_wordToVal w
  have hmSz : (natToVal m).size ≤ 2 * m + 1 := size_natToVal_le_linear m
  have hsSz : (natToVal s).size ≤ 2 * m + 1 := le_trans (size_natToVal_le_linear s) (by omega)
  have hsrSz : (natToVal (Nat.unpair m).2).size ≤ 2 * m + 1 :=
    le_trans (size_natToVal_le_linear _) (by have := Nat.unpair_right_le m; omega)
  have hn0Sz : (natToVal up.1).size ≤ 2 * m + 1 := le_trans (size_natToVal_le_linear up.1) (by omega)
  have hcodeSz : (natToVal code).size ≤ 2 * m + 1 := le_trans (size_natToVal_le_linear code) (by omega)
  have hnSz : (natToVal n).size ≤ 2 * m + 3 := le_trans (size_natToVal_le_linear n) (by omega)
  have h1Sz : (natToVal 1).size ≤ 3 := size_natToVal_le_linear 1
  have hc1 : constValSteps (natToVal 1) ≤ 9 := by
    have := constValSteps_le (natToVal 1); nlinarith
  have h20 : 2 ^ (4 * m + 16) ≤ 2 ^ (20 * (m + 1)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpolyBig := poly_m_le_two_pow_exp m
  let env0 := [wordToVal w]
  have hmEv := EvalTo.unOp (op := .natDiv2) (EvalTo.unOp (op := .valSize)
    (EvalTo.var (X := none) (ans := []) (env := env0) (idx := 0)))
  simp only [env0, List.getD_cons_zero, UnOp.apply, valToNat_natToVal, hwSz] at hmEv
  have hdiv2 : (2 * m + 1) / 2 = m := by omega
  rw [hdiv2] at hmEv
  let env1 := natToVal m :: env0
  have hsEv := EvalTo.unOp (op := .fst) (EvalTo.unOp (op := .natUnpair)
    (EvalTo.var (X := none) (ans := []) (env := env1) (idx := 0)))
  simp only [env1, List.getD_cons_zero, UnOp.apply, valToNat_natToVal] at hsEv
  let env2 := natToVal s :: env1
  have hupEv := EvalTo.unOp (op := .natUnpair)
    (EvalTo.var (X := none) (ans := []) (env := env2) (idx := 0))
  simp only [env2, List.getD_cons_zero, UnOp.apply, valToNat_natToVal] at hupEv
  let env3 := Val.pair (natToVal up.1) (natToVal code) :: env2
  have hnEv := EvalTo.binOp (op := .natAdd)
    (EvalTo.unOp (op := .fst) (EvalTo.var (X := none) (ans := []) (env := env3) (idx := 0)))
    (EvalTo.constNat 1)
  simp only [env3, List.getD_cons_zero, UnOp.apply, BinOp.apply, valToNat_natToVal,
    Nat.add_zero] at hnEv
  let env4 := natToVal n :: env3
  have hcodeEv := EvalTo.unOp (op := .snd)
    (EvalTo.var (X := none) (ans := []) (env := env4) (idx := 1))
  simp only [env4, env3, List.getD_cons_succ, List.getD_cons_zero, UnOp.apply] at hcodeEv
  let env5 := natToVal code :: env4
  have h2nEv := EvalTo.binOp (op := .natAdd)
    (EvalTo.var (X := none) (ans := []) (env := env5) (idx := 1))
    (EvalTo.var (X := none) (ans := []) (env := env5) (idx := 1))
  simp only [env5, env4, List.getD_cons_succ, List.getD_cons_zero, BinOp.apply,
    valToNat_natToVal, Nat.add_zero] at h2nEv
  have h2n1Ev := EvalTo.binOp (op := .natAdd) h2nEv (EvalTo.constNat 1)
  simp only [BinOp.apply, valToNat_natToVal, Nat.add_zero] at h2n1Ev
  have hguard1 := EvalTo.binOp (op := .natLt) h2n1Ev
    (EvalTo.var (X := none) (ans := []) (env := env5) (idx := 4))
  simp only [env5, env4, env3, env2, env1, List.getD_cons_succ, List.getD_cons_zero, BinOp.apply,
    valToNat_natToVal, Nat.add_zero] at hguard1
  have h2nSz : (natToVal (n + n)).size ≤ 4 * m + 5 :=
    le_trans (size_natToVal_le_linear (n + n)) (by omega)
  have h2n1Sz : (natToVal (n + n + 1)).size ≤ 4 * m + 7 :=
    le_trans (size_natToVal_le_linear (n + n + 1)) (by omega)
  have h2m1Sz : (natToVal (2 * m + 1)).size ≤ 4 * m + 3 :=
    le_trans (size_natToVal_le_linear (2 * m + 1)) (by omega)
  have hlinBig : 500 * m + 5000 ≤ 2 ^ (20 * (m + 1)) := by
    have h3 : m + 1 ≤ (m + 1) ^ 3 := by
      have : (m + 1) ^ 3 = (m + 1) * ((m + 1) * (m + 1)) := by ring
      nlinarith
    omega
  have hprefLe : ∀ (sb : Nat) (b : Bool),
      EvalTo none [] env5
        (.cond (.natLt (.natAdd (.natAdd (.var 1) (.var 1)) (OracleProg.constNat 1)) (.var 4))
          (.cond (.natLt (.var 5) (.var 1))
            (.letIn (buildTupleProg 1 4)
              (.letIn (pow2Prog 5)
                (.letIn (.snd (.sim (.var 2) (.var 1) .nil (.var 0)))
                  (.letIn (mapVecToNatProg 4 0)
                    (.letIn (pow2Prog 5)
                      (.letIn (firstMissingProg 0 1)
                        (.natTestBit (.var 0) (.var 11))))))))
            (.bit false))
          (.bit false))
        (.bit b) sb 0 [] →
      b = superterseE w →
      sb + 100 * m + 200 ≤ 2 ^ (20 * (m + 1)) →
      ∃ res : EvalRes, evalCore none [] [wordToVal w] superterseEProg (2 ^ (20 * (m + 1))) = some res ∧
        res.val.isTrue = superterseE w := by
    intro sb b hbr hbEq hsb
    have hall := EvalTo.letIn hmEv (EvalTo.letIn hsEv (EvalTo.letIn hupEv
      (EvalTo.letIn hnEv (EvalTo.letIn hcodeEv hbr))))
    simp only [Nat.add_zero] at hall
    refine ⟨_, hall (2 ^ (20 * (m + 1))) ?_, by rw [← hbEq]; cases b <;> rfl⟩
    dsimp only [s, up, n, code] at hsSz hn0Sz hcodeSz hnSz ⊢
    simp only [Val.size]; omega
  by_cases hg1 : 2 * n + 1 < m
  · have hg1' : n + n + 1 < m := by omega
    have hnm : n ≤ m := by omega
    have hguard2 := EvalTo.binOp (op := .natLt)
      (EvalTo.var (X := none) (ans := []) (env := env5) (idx := 5))
      (EvalTo.var (X := none) (ans := []) (env := env5) (idx := 1))
    simp only [env5, env4, env3, env2, env1, env0, List.getD_cons_succ, List.getD_cons_zero,
      BinOp.apply, valToNat_natToVal, valToNat_wordToVal, Nat.add_zero] at hguard2
    by_cases hg2 : natOfBits w < n
    · obtain ⟨stup, hstup, htupev⟩ := evalTo_buildTupleProg (X := none) (ans := []) (env := env5)
        (nIdx := 1) (mIdx := 4) n m hnm
        (by simp [env5, env4]) (by simp [env5, env4, env3, env2, env1])
      let tup := tupleToVal n (fun i => bitsOfNat m i.val)
      let env6 := tup :: env5
      obtain ⟨sbud, hsbud, hbudev⟩ := evalTo_pow2Prog (X := none) (ans := []) (env := env6)
        (kIdx := 5) m (by simp [env6, env5, env4, env3, env2, env1])
      let env7 := natToVal (2 ^ m) :: env6
      let rVal :=
        match decodeProg code with
        | none => Val.nil
        | some pInner =>
          match evalCore none [] [tup] pInner (2 ^ m) with
          | none => Val.nil
          | some rIn => rIn.val
      have hsndSim : EvalTo none [] env7 (.snd (.sim (.var 2) (.var 1) .nil (.var 0))) rVal
          (1 + (1 + ((1 + (natToVal code).size) + (1 + tup.size) + 1 +
            (1 + (natToVal (2 ^ m)).size)) + 2 ^ m + 2) + rVal.size) 0 [] :=
        evalTo_snd_sim
          (by simpa [env7, env6, env5] using EvalTo.var (X := none) (ans := []) (env := env7) (idx := 2))
          (by simpa [env7, env6] using EvalTo.var (X := none) (ans := []) (env := env7) (idx := 1))
          (by simpa [env7] using EvalTo.var (X := none) (ans := []) (env := env7) (idx := 0))
      have hrValSz : rVal.size ≤ 2 ^ m + 1 := by
        dsimp only [rVal]; cases decodeProg code with
        | none => simp [Val.size]
        | some pInner =>
          dsimp only
          cases hev : evalCore none [] [tup] pInner (2 ^ m) with
          | none => simp [Val.size]
          | some rIn =>
            dsimp only
            have h1 := evalCore_size_le_steps hev
            have h2 := (evalCore_steps_bounds hev).2; omega
      let env8 := rVal :: env7
      obtain ⟨smap, hsmap, hmapev⟩ := evalTo_mapVecToNatProg (X := none) (ans := []) (env := env8)
        (nIdx := 4) (listIdx := 0) n rVal
        (by simp [env8, env7, env6, env5, env4]) (by simp [env8])
      let cs := mapVecCodes n rVal
      let env9 := listToVal (cs.map natToVal) :: env8
      obtain ⟨spn, hspn, hpnev⟩ := evalTo_pow2Prog (X := none) (ans := []) (env := env9)
        (kIdx := 5) n (by simp [env9, env8, env7, env6, env5, env4])
      let env10 := natToVal (2 ^ n) :: env9
      obtain ⟨sfm, hsfm, hfmev⟩ := evalTo_firstMissingProg (X := none) (ans := []) (env := env10)
        (powIdx := 0) (codesIdx := 1) n (2 ^ n) cs (le_refl _)
        (fun c hc => lt_two_pow_of_mem_mapVecCodes hc) (by simp [env10]) (by simp [env10, env9])
      let uStar := firstMissing (2 ^ n) cs
      let env11 := natToVal uStar :: env10
      have hbit := EvalTo.binOp (op := .natTestBit)
        (EvalTo.var (X := none) (ans := []) (env := env11) (idx := 0))
        (EvalTo.var (X := none) (ans := []) (env := env11) (idx := 11))
      simp only [env11, env10, env9, env8, env7, env6, env5, env4, env3, env2, env1, env0,
        List.getD_cons_succ, List.getD_cons_zero, BinOp.apply, valToNat_natToVal,
        valToNat_wordToVal, Nat.add_zero] at hbit
      have hbody := EvalTo.letIn htupev (EvalTo.letIn hbudev (EvalTo.letIn hsndSim
        (EvalTo.letIn hmapev (EvalTo.letIn hpnev (EvalTo.letIn hfmev hbit)))))
      simp only [Nat.add_zero] at hbody
      have hc2 := EvalTo.cond (fBr := .bit false) hguard2 (by simpa [hg2, Val.isTrue] using hbody)
      have hc1 := EvalTo.cond (fBr := .bit false) hguard1 (by simpa [hg1', Val.isTrue] using hc2)
      simp only [Nat.add_zero] at hc1
      apply hprefLe _ (uStar.testBit (natOfBits w)) hc1
      · simp only [superterseE, m, s, up, n, code, hg1, hg2, ↓reduceIte, tup, rVal, uStar, cs]
      · have htupSz : tup.size ≤ 2 * m * m + 2 * m + 1 := by
          dsimp only [tup]; rw [size_tupleToVal]
          have htl : tupleLen n (fun i => bitsOfNat m i.val) = n * m := by
            unfold tupleLen
            simp only [length_bitsOfNat, List.map_const', List.length_finRange, sum_replicate_nat]
          rw [htl]; nlinarith
        have hbudSz : (natToVal (2 ^ m)).size ≤ 2 * m + 3 := size_natToVal_two_pow m
        have huStarLt : uStar < 2 ^ n := by
          have hgen : ∀ (c k : Nat) (st : Bool × Nat), k + c ≤ 2 ^ n → st.2 < 2 ^ n →
              (firstMissingLoop cs k c st).2 < 2 ^ n := by
            intro c; induction c with
            | zero => intro k st _ h; exact h
            | succ c ih =>
              intro k st hkc h; apply ih (k + 1) _ (by omega)
              dsimp only [firstMissingStep]; split; · exact h
              · split; · exact h
                · omega
          exact hgen (2 ^ n) 0 (false, 0) (by omega) (Nat.pow_pos (by omega))
        have huStarSz : (natToVal uStar).size ≤ 2 * m + 1 :=
          le_trans (size_natToVal_le_of_lt_pow n uStar huStarLt) (by omega)
        have hlenR : (valToList rVal).length ≤ 2 ^ m + 1 :=
          le_trans (length_valToList_le rVal) hrValSz
        have hcsLen : cs.length ≤ 2 ^ m + 1 := by
          dsimp only [cs]; rw [length_mapVecCodes]; simp [valToVecList]; exact hlenR
        have htot := superterseE_body_budget hnm hstup hsbud hrValSz hlenR hcsLen htupSz
          hsmap hspn hsfm
        simp only [Val.size] at hbudSz huStarSz ⊢
        omega
    · have hc2 := EvalTo.cond
        (t := .letIn (buildTupleProg 1 4)
          (.letIn (pow2Prog 5)
            (.letIn (.snd (.sim (.var 2) (.var 1) .nil (.var 0)))
              (.letIn (mapVecToNatProg 4 0)
                (.letIn (pow2Prog 5)
                  (.letIn (firstMissingProg 0 1)
                    (.natTestBit (.var 0) (.var 11))))))))
        hguard2 (by simpa [hg2, Val.isTrue] using EvalTo.bit (X := none) (ans := []) (env := env5) (b := false))
      have hc1 := EvalTo.cond (fBr := .bit false) hguard1 (by simpa [hg1', Val.isTrue] using hc2)
      simp only [Nat.add_zero] at hc1
      apply hprefLe _ false hc1
      · simp only [superterseE, m, s, up, n, hg1, hg2, ↓reduceIte]
      · simp only [Val.size]; omega
  · have hg1' : ¬ (n + n + 1 < m) := by omega
    have hc1 := EvalTo.cond
      (t := .cond (.natLt (.var 5) (.var 1))
        (.letIn (buildTupleProg 1 4)
          (.letIn (pow2Prog 5)
            (.letIn (.snd (.sim (.var 2) (.var 1) .nil (.var 0)))
              (.letIn (mapVecToNatProg 4 0)
                (.letIn (pow2Prog 5)
                  (.letIn (firstMissingProg 0 1)
                    (.natTestBit (.var 0) (.var 11))))))))
        (.bit false))
      hguard1 (by simpa [hg1', Val.isTrue] using EvalTo.bit (X := none) (ans := []) (env := env5) (b := false))
    simp only [Nat.add_zero] at hc1
    apply hprefLe _ false hc1
    · simp only [superterseE, m, s, up, n, hg1, ↓reduceIte]
    · simp only [Val.size]; omega

/-- Diagonalization theorem: `superterseE` admits no polynomial-time `(n, 2 ^ n - 1)`-enumerator
for any arity `n ≥ 1`. -/
theorem superterseE_not_boundedEnum :
    ∀ n : Nat, 1 ≤ n → ¬ IsPBoundedEnum n (2 ^ n - 1) superterseE := by
  intro n hn ⟨E, B, _hof, hrun⟩
  obtain ⟨M₀, hM₀⟩ := polyBound_mul_le_two_pow B n
  let s := Nat.pair (n - 1) (encodeProg E)
  let pad := max M₀ (2 * n + 2)
  let m := Nat.pair s pad
  have hmPad : pad ≤ m := Nat.right_le_pair s pad
  have hmM0 : M₀ ≤ m := le_trans (le_max_left _ _) hmPad
  have hm2n : 2 * n + 1 < m := by
    have : 2 * n + 2 ≤ m := le_trans (le_max_right _ _) hmPad; omega
  have hBdom : B.eval (n * m) ≤ 2 ^ m := hM₀ m hmM0
  let xs : Fin n → Word := fun i => bitsOfNat m i.val
  have htl : tupleLen n xs = n * m := by
    unfold tupleLen xs
    simp only [length_bitsOfNat, List.map_const', List.length_finRange, sum_replicate_nat]
  obtain ⟨res, hev, hlen, hmem⟩ := hrun xs
  rw [htl] at hev
  have hevM : evalCore none [] [tupleToVal n xs] E (2 ^ m) = some res :=
    evalCore_mono_le hev hBdom
  let cs := mapVecCodes n res.val
  let uStar := firstMissing (2 ^ n) cs
  have hcsLen : cs.length < 2 ^ n := by
    dsimp only [cs]; rw [length_mapVecCodes]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    omega
  obtain ⟨huLt, huNot⟩ := firstMissing_spec hcsLen
  have hvecEq : (fun i : Fin n => superterseE (xs i)) = natToVec n uStar := by
    funext i
    have hlenI : (xs i).length = m := length_bitsOfNat m i.val
    have hiLtPow : i.val < 2 ^ m := lt_of_lt_of_le (lt_trans i.isLt (by omega))
      (Nat.le_of_lt Nat.lt_two_pow_self)
    have hnatI : natOfBits (xs i) = i.val := natOfBits_bitsOfNat hiLtPow
    have hunp1 : (Nat.unpair m).1 = s := by simp [m, Nat.unpair_pair]
    have hunp2 : Nat.unpair s = (n - 1, encodeProg E) := by simp [s, Nat.unpair_pair]
    have hnRec : (Nat.unpair s).1 + 1 = n := by rw [hunp2]; dsimp only; omega
    have hcodeRec : (Nat.unpair s).2 = encodeProg E := by rw [hunp2]
    unfold superterseE
    dsimp only
    rw [hlenI, hunp1, hnRec, hcodeRec, hnatI]
    simp only [hm2n, i.isLt, ↓reduceIte, decodeProg_encodeProg]
    change (firstMissing (2 ^ n)
      (mapVecCodes n (match evalCore none [] [tupleToVal n xs] E (2 ^ m) with
        | none => Val.nil | some rIn => rIn.val))).testBit i.val = uStar.testBit i.val
    rw [hevM]
  rw [hvecEq] at hmem
  have hin : vecToNat n (natToVec n uStar) ∈ cs :=
    (mem_mapVecCodes_iff n res.val _).mpr ⟨natToVec n uStar, hmem, rfl⟩
  rw [vecToNat_natToVec huLt] at hin
  exact huNot hin

/-- **Flagship Theorem 2 (`bggo93_exists_pSuperterse_in_E`):**
There unconditionally exists a language in `E = DTIME(2^{O(n)})` that is `p`-superterse
(cannot be decided on `n`-tuples using `n - 1` adaptive queries to ANY oracle `X`). -/
theorem bggo93_exists_pSuperterse_in_E :
    ∃ A : Language, InE A ∧ IsPSuperterse A := by
  refine ⟨superterseE, superterseE_inE, ?_⟩
  by_contra hNot
  obtain ⟨n, hn, henum⟩ := bggo93_not_superterse_implies_lt_two_pow_enum hNot
  exact superterseE_not_boundedEnum n hn henum

/-- Immediate corollaries of `superterseE`: unconditionally `p`-superterse, `p`-terse,
outside `P`, and not `p`-selective. -/
theorem superterseE_properties :
    InE superterseE ∧ IsPSuperterse superterseE ∧ IsPTerse superterseE ∧
      ¬ InP superterseE ∧ ¬ InPSelective superterseE := by
  have hSup : IsPSuperterse superterseE := by
    by_contra hNot
    obtain ⟨n, hn, henum⟩ := bggo93_not_superterse_implies_lt_two_pow_enum hNot
    exact superterseE_not_boundedEnum n hn henum
  have hTerse : IsPTerse superterseE := hSup.isPTerse
  exact ⟨superterseE_inE, hSup, hTerse,
    fun hP => bggo93_inP_implies_not_pTerse hP hTerse,
    fun hSel => bggo93_pSelective_implies_not_pTerse hSel hTerse⟩

/-! ## Section 3: Concrete `CNF-SAT`, Bit-Indexed OR-Compression, and `P = NP` Collapse -/

/-- A propositional literal `(var, pos)` where `pos = true` denotes `x_var` and `pos = false`
denotes `¬x_var`. -/
structure Lit where
  -- Variable index.
  var : Nat
  -- Polarity (`true` for positive, `false` for negated).
  pos : Bool
  deriving DecidableEq, Repr

/-- A disjunctive clause of literals. -/
abbrev Clause := List Lit

/-- A conjunctive normal form (CNF) formula represented as a list of clauses. -/
abbrev CNF := List Clause

/-- Evaluate a literal under truth assignment `σ : Nat → Bool`. -/
def Lit.eval (σ : Nat → Bool) (l : Lit) : Bool :=
  (σ l.var == l.pos)

/-- Evaluate a disjunctive clause under truth assignment `σ`. -/
def Clause.eval (σ : Nat → Bool) (c : Clause) : Bool :=
  c.any (Lit.eval σ)

/-- Evaluate a CNF formula under truth assignment `σ`. -/
def CNF.eval (σ : Nat → Bool) (φ : CNF) : Bool :=
  φ.all (Clause.eval σ)

/-- Satisfiability predicate for a concrete CNF formula. -/
def CNF.sat (φ : CNF) : Prop :=
  ∃ σ : Nat → Bool, φ.eval σ = true

/-- All variable indices occurring in `φ` are strictly below `k`. -/
def CNF.varsLt (k : Nat) (φ : CNF) : Prop :=
  ∀ c ∈ φ, ∀ l ∈ c, l.var < k

/-- Strict upper bound on all variable indices appearing in `φ`. -/
def CNF.maxVar (φ : CNF) : Nat :=
  φ.foldl (fun m c => c.foldl (fun m' l => max m' (l.var + 1)) m) 0

private theorem foldl_max_ge (c : Clause) (acc : Nat) :
    acc ≤ c.foldl (fun m' l => max m' (l.var + 1)) acc := by
  induction c generalizing acc with
  | nil => exact le_refl _
  | cons l ls ih => exact le_trans (le_max_left _ _) (ih _)

private theorem foldl_max_mem (c : Clause) (acc : Nat) {l : Lit} (hl : l ∈ c) :
    l.var + 1 ≤ c.foldl (fun m' l' => max m' (l'.var + 1)) acc := by
  induction c generalizing acc with
  | nil => cases hl
  | cons hd tl ih =>
    simp only [List.mem_cons] at hl
    rcases hl with rfl | htl
    · exact le_trans (le_max_right _ _) (foldl_max_ge tl _)
    · exact ih _ htl

/-- Every literal in `φ` has `l.var < φ.maxVar`. -/
theorem CNF.varsLt_maxVar (φ : CNF) : φ.varsLt φ.maxVar := by
  have hgen : ∀ (cs : CNF) (acc : Nat),
      (∀ c ∈ cs, ∀ l ∈ c, l.var < cs.foldl (fun m c => c.foldl (fun m' l => max m' (l.var + 1)) m) acc) ∧
      acc ≤ cs.foldl (fun m c => c.foldl (fun m' l => max m' (l.var + 1)) m) acc := by
    intro cs; induction cs with
    | nil => intro acc; exact ⟨fun _ hc => (by cases hc), le_refl _⟩
    | cons c rest ih =>
      intro acc
      let acc1 := c.foldl (fun m' l => max m' (l.var + 1)) acc
      have ⟨hrest, hacc1⟩ := ih acc1
      refine ⟨fun c' hc' l hl => ?_, le_trans (foldl_max_ge c acc) hacc1⟩
      simp only [List.mem_cons] at hc'
      rcases hc' with rfl | htl
      · have := foldl_max_mem c' acc hl
        dsimp only [List.foldl_cons, acc1] at hacc1 ⊢; omega
      · exact hrest c' htl l hl
  exact (hgen φ 0).1

/-- `CNF.eval` depends only on assignment values at variables `< k` when `φ.varsLt k`. -/
theorem CNF.eval_congr_varsLt {k : Nat} {φ : CNF} (h : φ.varsLt k) {σ₁ σ₂ : Nat → Bool}
    (heq : ∀ v < k, σ₁ v = σ₂ v) : φ.eval σ₁ = φ.eval σ₂ := by
  unfold CNF.eval
  induction φ with
  | nil => rfl
  | cons c rest ih =>
    have hc : Clause.eval σ₁ c = Clause.eval σ₂ c := by
      unfold Clause.eval
      have hlc : ∀ l ∈ c, l.var < k := h c (by simp)
      clear ih h
      induction c with
      | nil => rfl
      | cons l ls ihl =>
        simp only [List.any_cons, Lit.eval, heq l.var (hlc l (by simp)),
          ihl (fun l' hl' => hlc l' (by simp [hl']))]
    simp only [List.all_cons, hc, ih (fun c' hc' => h c' (by simp [hc']))]

/-- Computable brute-force satisfiability checker over the first `k` variables. -/
def CNF.satDecAux (k : Nat) (φ : CNF) : Bool :=
  (List.range (2 ^ k)).any (fun u => φ.eval (fun i => u.testBit i))

/-- Exact equivalence between `CNF.sat` and computable `CNF.satDecAux k` whenever `φ.varsLt k`. -/
theorem CNF.sat_iff_satDecAux {k : Nat} {φ : CNF} (h : φ.varsLt k) :
    φ.sat ↔ φ.satDecAux k = true := by
  unfold CNF.sat CNF.satDecAux
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨σ, hσ⟩
    let u := vecToNat k (fun i : Fin k => σ i.val)
    refine ⟨u, vecToNat_lt k _, ?_⟩
    rw [← hσ]
    apply CNF.eval_congr_varsLt h
    intro v hv
    have := congrFun (natToVec_vecToNat k (fun i : Fin k => σ i.val)) ⟨v, hv⟩
    simpa [natToVec, u] using this
  · rintro ⟨u, _, hu⟩; exact ⟨fun i => u.testBit i, hu⟩

/-- Computable `Decidable` instance for `CNF.sat` (enabling `decide` witnesses). -/
instance CNF.decidableSat (φ : CNF) : Decidable φ.sat :=
  decidable_of_iff (φ.satDecAux φ.maxVar = true) (CNF.sat_iff_satDecAux (CNF.varsLt_maxVar φ)).symm

/-- Exact bit-length weight of a literal under the 2-bit token stream encoding. -/
def Lit.weight (l : Lit) : Nat := 2 * l.var + 2

/-- Exact bit-length weight of a clause under the 2-bit token stream encoding. -/
def Clause.weight (c : Clause) : Nat := 2 + (c.map Lit.weight).sum

/-- Exact bit-length weight of a CNF formula under the 2-bit token stream encoding. -/
def CNF.weight (φ : CNF) : Nat := (φ.map Clause.weight).sum

/-- Substitute variable `v := b` into a single clause (fold-left order matching `OracleProg`):
returns `(true, _)` if satisfied, `(false, c')` with all `v`-literals removed otherwise. -/
def Clause.substStep (v : Nat) (b : Bool) (c : Clause) : Bool × Clause :=
  c.foldl (fun st l =>
    if st.1 then st
    else if l.var == v then
      if l.pos == b then (true, st.2) else st
    else (false, l :: st.2)) (false, [])

/-- Substitute variable `v := b` into a CNF formula (fold-left order matching `OracleProg`). -/
def CNF.substVar (v : Nat) (b : Bool) (φ : CNF) : CNF :=
  φ.foldl (fun acc c =>
    let r := Clause.substStep v b c
    if r.1 then acc else r.2 :: acc) []

/-- Correctness, variable preservation, and weight bound for `Clause.substStep`'s fold. -/
theorem clause_substStep_spec (v : Nat) (b : Bool) (σ : Nat → Bool) :
    ∀ (c : Clause) (sat0 : Bool) (acc : Clause),
      let r := c.foldl (fun st l =>
        if st.1 then st
        else if l.var == v then
          if l.pos == b then (true, st.2) else st
        else (false, l :: st.2)) (sat0, acc)
      (r.1 || Clause.eval σ r.2) =
        (sat0 || Clause.eval σ acc || Clause.eval (fun u => if u = v then b else σ u) c) ∧
      (∀ l ∈ r.2, (l ∈ acc ∨ (l ∈ c ∧ l.var ≠ v))) ∧
      (r.2.map Lit.weight).sum ≤ (acc.map Lit.weight).sum + (c.map Lit.weight).sum
  | [], sat0, acc => by simp [Clause.eval]
  | l :: ls, sat0, acc => by
      dsimp only [List.foldl_cons]
      cases sat0 with
      | true =>
        have h := clause_substStep_spec v b σ ls true acc
        simp only [↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · simpa [Clause.eval] using h.1
        · intro l' hl'; rcases h.2.1 l' hl' with h1 | ⟨h2, h3⟩
          · exact Or.inl h1
          · exact Or.inr ⟨List.mem_cons_of_mem _ h2, h3⟩
        · have := h.2.2; simp only [List.map_cons, List.sum_cons]; omega
      | false =>
        by_cases hvar : l.var = v
        · by_cases hpos : l.pos = b
          · have h := clause_substStep_spec v b σ ls true acc
            have hcond : (l.var == v) = true ∧ (l.pos == b) = true := ⟨by simp [hvar], by simp [hpos]⟩
            simp only [Bool.false_eq_true, ↓reduceIte, hcond.1, hcond.2]
            refine ⟨?_, ?_, ?_⟩
            · rw [h.1]; simp [Clause.eval, Lit.eval, hvar, hpos]
            · intro l' hl'; rcases h.2.1 l' hl' with h1 | ⟨h2, h3⟩
              · exact Or.inl h1
              · exact Or.inr ⟨List.mem_cons_of_mem _ h2, h3⟩
            · have := h.2.2; simp only [List.map_cons, List.sum_cons]; omega
          · have h := clause_substStep_spec v b σ ls false acc
            have hcond : (l.var == v) = true ∧ (l.pos == b) = false := ⟨by simp [hvar], by simp [hpos]⟩
            simp only [Bool.false_eq_true, ↓reduceIte, hcond.1, hcond.2]
            refine ⟨?_, ?_, ?_⟩
            · rw [h.1]
              have hlit : Lit.eval (fun u => if u = v then b else σ u) l = false := by
                simp only [Lit.eval, hvar, ↓reduceIte, beq_eq_false_iff_ne]; exact Ne.symm hpos
              simp [Clause.eval, hlit]
            · intro l' hl'; rcases h.2.1 l' hl' with h1 | ⟨h2, h3⟩
              · exact Or.inl h1
              · exact Or.inr ⟨List.mem_cons_of_mem _ h2, h3⟩
            · have := h.2.2; simp only [List.map_cons, List.sum_cons]; omega
        · have h := clause_substStep_spec v b σ ls false (l :: acc)
          have hcond : (l.var == v) = false := by simp [hvar]
          simp only [Bool.false_eq_true, ↓reduceIte, hcond]
          refine ⟨?_, ?_, ?_⟩
          · rw [h.1]
            have hlit : Lit.eval (fun u => if u = v then b else σ u) l = Lit.eval σ l := by
              simp [Lit.eval, hvar]
            simp only [Clause.eval, List.any_cons, Bool.false_or, hlit]
            cases Clause.eval σ acc <;> cases Lit.eval σ l <;> simp
          · intro l' hl'; rcases h.2.1 l' hl' with h1 | ⟨h2, h3⟩
            · simp only [List.mem_cons] at h1
              rcases h1 with rfl | h1'
              · exact Or.inr ⟨List.mem_cons_self, hvar⟩
              · exact Or.inl h1'
            · exact Or.inr ⟨List.mem_cons_of_mem _ h2, h3⟩
          · have := h.2.2; simp only [List.map_cons, List.sum_cons] at this ⊢; omega

/-- Semantic soundness of `CNF.substVar`. -/
theorem CNF.eval_substVar (v : Nat) (b : Bool) (σ : Nat → Bool) (φ : CNF) :
    (φ.substVar v b).eval σ = φ.eval (fun u => if u = v then b else σ u) := by
  have hgen : ∀ (cs acc : CNF),
      CNF.eval σ (cs.foldl (fun a c => let r := Clause.substStep v b c; if r.1 then a else r.2 :: a) acc) =
        (acc.eval σ && cs.eval (fun u => if u = v then b else σ u)) := by
    intro cs; induction cs with
    | nil => intro acc; simp [CNF.eval]
    | cons c rest ih =>
      intro acc; dsimp only [List.foldl_cons]
      have hc := (clause_substStep_spec v b σ c false []).1
      simp only [Clause.eval, List.any_nil, Bool.false_or] at hc
      cases hr : (Clause.substStep v b c).1 with
      | true =>
        simp only [↓reduceIte, ih]
        have hc' : Clause.eval (fun u => if u = v then b else σ u) c = true := by
          have : (Clause.substStep v b c).1 = true := hr
          dsimp only [Clause.substStep] at this
          rw [this, Bool.true_or] at hc; exact hc.symm
        simp [CNF.eval, hc']
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ih]
        have hc' : Clause.eval σ (Clause.substStep v b c).2 =
            Clause.eval (fun u => if u = v then b else σ u) c := by
          have : (Clause.substStep v b c).1 = false := hr
          dsimp only [Clause.substStep] at this
          rw [this, Bool.false_or] at hc; exact hc
        simp only [CNF.eval, List.all_cons]
        rw [hc']
        cases acc.all (Clause.eval σ) <;> cases Clause.eval (fun u => if u = v then b else σ u) c <;>
          simp
  simpa [CNF.substVar, CNF.eval] using hgen φ []

/-- Self-reduction equivalence: `φ` is satisfiable iff `φ[v := false]` or `φ[v := true]` is. -/
theorem CNF.sat_iff_substVar (v : Nat) (φ : CNF) :
    φ.sat ↔ (φ.substVar v false).sat ∨ (φ.substVar v true).sat := by
  constructor
  · rintro ⟨σ, hσ⟩
    cases hv : σ v with
    | false =>
      refine Or.inl ⟨σ, ?_⟩
      rw [CNF.eval_substVar]
      have hfn : (fun u => if u = v then false else σ u) = σ := by
        funext u; split; · subst_vars; exact hv.symm
        · rfl
      rw [hfn]; exact hσ
    | true =>
      refine Or.inr ⟨σ, ?_⟩
      rw [CNF.eval_substVar]
      have hfn : (fun u => if u = v then true else σ u) = σ := by
        funext u; split; · subst_vars; exact hv.symm
        · rfl
      rw [hfn]; exact hσ
  · rintro (⟨σ, hσ⟩ | ⟨σ, hσ⟩)
    · rw [CNF.eval_substVar] at hσ; exact ⟨_, hσ⟩
    · rw [CNF.eval_substVar] at hσ; exact ⟨_, hσ⟩

/-- `CNF.substVar v b` removes all occurrences of variable `v` and never increases `CNF.weight`. -/
theorem CNF.substVar_varsLt_and_weight (v : Nat) (b : Bool) (φ : CNF) :
    (φ.varsLt (v + 1) → (φ.substVar v b).varsLt v) ∧ (φ.substVar v b).weight ≤ φ.weight := by
  have hgen : ∀ (cs acc : CNF),
      (cs.varsLt (v + 1) → acc.varsLt v →
        CNF.varsLt v (cs.foldl (fun a c => let r := Clause.substStep v b c; if r.1 then a else r.2 :: a) acc)) ∧
      CNF.weight (cs.foldl (fun a c => let r := Clause.substStep v b c; if r.1 then a else r.2 :: a) acc) ≤
        acc.weight + cs.weight := by
    intro cs; induction cs with
    | nil => intro acc; exact ⟨fun _ ha => ha, by simp [CNF.weight]⟩
    | cons c rest ih =>
      intro acc; dsimp only [List.foldl_cons]
      have hspec := clause_substStep_spec v b (fun _ => false) c false []
      cases hr : (Clause.substStep v b c).1 with
      | true =>
        simp only [↓reduceIte]
        have ⟨hv1, hw1⟩ := ih acc
        refine ⟨fun hcs hacc => hv1 (fun c' hc' => hcs c' (by simp [hc'])) hacc, ?_⟩
        simp only [CNF.weight, List.map_cons, List.sum_cons] at hw1 ⊢; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨hv1, hw1⟩ := ih ((Clause.substStep v b c).2 :: acc)
        refine ⟨fun hcs hacc => hv1 (fun c' hc' => hcs c' (by simp [hc'])) (fun c' hc' l hl => ?_), ?_⟩
        · simp only [List.mem_cons] at hc'
          rcases hc' with rfl | haccM
          · rcases hspec.2.1 l hl with hnil | ⟨hlc, hne⟩
            · simp at hnil
            · have := hcs c (by simp) l hlc; omega
          · exact hacc c' haccM l hl
        · have hwC : (Clause.substStep v b c).2.weight ≤ c.weight := by
            simp only [Clause.weight]; have := hspec.2.2; dsimp only [Clause.substStep]
            simp only [List.map_nil, List.sum_nil, Nat.zero_add] at this; omega
          simp only [CNF.weight, List.map_cons, List.sum_cons] at hw1 ⊢; omega
  have ⟨hv, hw⟩ := hgen φ []
  exact ⟨fun h => hv h (fun _ hc => by cases hc), by simpa [CNF.substVar, CNF.weight] using hw⟩

/-- A variable-free CNF (`φ.varsLt 0`) is satisfiable if and only if it is empty (`φ = []`). -/
theorem CNF.sat_iff_nil_of_varsLt_zero {φ : CNF} (h : φ.varsLt 0) :
    φ.sat ↔ φ = [] := by
  constructor
  · rintro ⟨σ, hσ⟩
    cases φ with
    | nil => rfl
    | cons c rest =>
      cases c with
      | nil => simp [CNF.eval, Clause.eval] at hσ
      | cons l ls => have := h (l :: ls) (by simp) l (by simp); omega
  · rintro rfl; exact ⟨fun _ => false, rfl⟩

/-- Shift a single literal's variable index up by `1`. -/
def Lit.shift1 (l : Lit) : Lit := ⟨l.var + 1, l.pos⟩

/-- Shift every literal in a clause up by `1` (fold-left reverse order) and prepend selector literal
`⟨0, sel⟩`. -/
def Clause.tagShift (sel : Bool) (c : Clause) : Clause :=
  ⟨0, sel⟩ :: c.foldl (fun acc l => l.shift1 :: acc) []

/-- Exact weight bound for `Clause.tagShift`. -/
theorem Clause.weight_tagShift (sel : Bool) (c : Clause) :
    (Clause.tagShift sel c).weight ≤ 2 * c.weight := by
  have hgen : ∀ (ls acc : Clause),
      ((ls.foldl (fun a l => l.shift1 :: a) acc).map Lit.weight).sum ≤
        (acc.map Lit.weight).sum + 2 * (ls.map Lit.weight).sum := by
    intro ls; induction ls with
    | nil => intro acc; simp
    | cons l rest ih =>
      intro acc; dsimp only [List.foldl_cons]
      have h1 := ih (l.shift1 :: acc)
      simp only [List.map_cons, List.sum_cons, Lit.weight, Lit.shift1] at h1 ⊢; omega
  have h0 := hgen c []
  simp only [Clause.tagShift, Clause.weight, List.map_cons, List.sum_cons, Lit.weight,
    List.map_nil, List.sum_nil] at h0 ⊢
  omega

/-- Semantic evaluation of `Clause.tagShift`. -/
theorem Clause.eval_tagShift (sel : Bool) (σ : Nat → Bool) (c : Clause) :
    (Clause.tagShift sel c).eval σ = ((σ 0 == sel) || c.eval (fun v => σ (v + 1))) := by
  have hgen : ∀ (ls acc : Clause),
      Clause.eval σ (ls.foldl (fun a l => l.shift1 :: a) acc) =
        (Clause.eval σ acc || ls.eval (fun v => σ (v + 1))) := by
    intro ls; induction ls with
    | nil => intro acc; simp [Clause.eval]
    | cons l rest ih =>
      intro acc; dsimp only [List.foldl_cons]
      rw [ih]; simp only [Clause.eval, List.any_cons, Lit.eval, Lit.shift1]
      cases acc.any (Lit.eval σ) <;> cases (σ (l.var + 1) == l.pos) <;> simp
  have h0 := hgen c []
  simp only [Clause.tagShift, Clause.eval, List.any_cons, Lit.eval, List.any_nil,
    Bool.false_or] at h0 ⊢
  rw [h0]

/-- Polynomial-size Tseitin-style binary disjunction of two CNFs using fresh selector variable `0`. -/
def CNF.disj2 (φ ψ : CNF) : CNF :=
  let φ' := φ.foldl (fun acc c => Clause.tagShift false c :: acc) []
  ψ.foldl (fun acc c => Clause.tagShift true c :: acc) φ'

/-- Exact evaluation of `CNF.disj2`: `σ 0 = true` selects `φ`, `σ 0 = false` selects `ψ`. -/
theorem CNF.eval_disj2 (σ : Nat → Bool) (φ ψ : CNF) :
    (CNF.disj2 φ ψ).eval σ =
      if σ 0 then φ.eval (fun v => σ (v + 1)) else ψ.eval (fun v => σ (v + 1)) := by
  have hfold : ∀ (sel : Bool) (cs acc : CNF),
      CNF.eval σ (cs.foldl (fun a c => Clause.tagShift sel c :: a) acc) =
        (acc.eval σ && if (σ 0 == sel) then true else cs.eval (fun v => σ (v + 1))) := by
    intro sel cs; induction cs with
    | nil => intro acc; cases (σ 0 == sel) <;> simp [CNF.eval]
    | cons c rest ih =>
      intro acc; dsimp only [List.foldl_cons]
      rw [ih]; simp only [CNF.eval, List.all_cons, Clause.eval_tagShift]
      cases (σ 0 == sel) <;> simp [Bool.and_left_comm, Bool.and_assoc]
  unfold CNF.disj2
  rw [hfold, hfold]
  cases h0 : σ 0 <;> simp [CNF.eval]

/-- Equisatisfiability of `CNF.disj2`. -/
theorem CNF.sat_disj2 (φ ψ : CNF) : (CNF.disj2 φ ψ).sat ↔ φ.sat ∨ ψ.sat := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_disj2] at hσ
    cases h0 : σ 0 <;> simp [h0] at hσ
    · exact Or.inr ⟨fun v => σ (v + 1), hσ⟩
    · exact Or.inl ⟨fun v => σ (v + 1), hσ⟩
  · rintro (⟨σ, hσ⟩ | ⟨σ, hσ⟩)
    · refine ⟨fun v => match v with | 0 => true | k + 1 => σ k, ?_⟩
      rw [CNF.eval_disj2]; simpa using hσ
    · refine ⟨fun v => match v with | 0 => false | k + 1 => σ k, ?_⟩
      rw [CNF.eval_disj2]; simpa using hσ

/-- Exact linear weight bound for `CNF.disj2`. -/
theorem CNF.weight_disj2 (φ ψ : CNF) :
    (CNF.disj2 φ ψ).weight ≤ 2 * φ.weight + 2 * ψ.weight := by
  have hfold : ∀ (sel : Bool) (cs acc : CNF),
      CNF.weight (cs.foldl (fun a c => Clause.tagShift sel c :: a) acc) ≤
        acc.weight + 2 * cs.weight := by
    intro sel cs; induction cs with
    | nil => intro acc; simp [CNF.weight]
    | cons c rest ih =>
      intro acc; dsimp only [List.foldl_cons]
      have h1 := ih (Clause.tagShift sel c :: acc)
      have h2 := Clause.weight_tagShift sel c
      simp only [CNF.weight, List.map_cons, List.sum_cons] at h1 ⊢; omega
  unfold CNF.disj2; dsimp only
  have h1 := hfold true ψ (φ.foldl (fun acc c => Clause.tagShift false c :: acc) [])
  have h2 := hfold false φ []
  have h0 : CNF.weight [] = 0 := rfl
  exact le_trans h1 (by omega)

/-- Polynomial-size disjunction of a list of CNF formulas (`[[]]` when empty). -/
def CNF.orDisj (φs : List CNF) : CNF :=
  φs.foldl (fun acc φ => CNF.disj2 φ acc) [[]]

/-- Equisatisfiability of `CNF.orDisj`. -/
theorem CNF.sat_orDisj (φs : List CNF) :
    (CNF.orDisj φs).sat ↔ ∃ φ ∈ φs, φ.sat := by
  have hgen : ∀ (ls : List CNF) (acc : CNF),
      CNF.sat (ls.foldl (fun a φ => CNF.disj2 φ a) acc) ↔ acc.sat ∨ ∃ φ ∈ ls, φ.sat := by
    intro ls; induction ls with
    | nil => intro acc; simp
    | cons φ rest ih =>
      intro acc; dsimp only [List.foldl_cons]
      rw [ih, CNF.sat_disj2]
      constructor
      · rintro ((h1 | h2) | ⟨ψ, hψ, hs⟩)
        · exact Or.inr ⟨φ, by simp, h1⟩
        · exact Or.inl h2
        · exact Or.inr ⟨ψ, by simp [hψ], hs⟩
      · rintro (hacc | ⟨ψ, hψ, hs⟩)
        · exact Or.inl (Or.inr hacc)
        · simp only [List.mem_cons] at hψ
          rcases hψ with rfl | htl
          · exact Or.inl (Or.inl hs)
          · exact Or.inr ⟨ψ, htl, hs⟩
  have hunsat : ¬ CNF.sat [[]] := by
    rintro ⟨σ, hσ⟩; simp [CNF.eval, Clause.eval] at hσ
  simpa [CNF.orDisj, hunsat] using hgen φs [[]]

/-- Bit-indexed OR-compression formula `Ψ_b`: disjunction of all `F[u]` with `u.testBit b = true`. -/
def CNF.orDisjBit (b : Nat) (F : List CNF) : CNF :=
  (F.foldl (fun st φ =>
    (st.1 + 1, if st.1.testBit b then CNF.disj2 φ st.2 else st.2)) (0, [[]])).2

/-- Equisatisfiability and weight bound for `CNF.orDisjBit`. -/
theorem CNF.orDisjBit_spec (b : Nat) (F : List CNF) :
    ((CNF.orDisjBit b F).sat ↔ ∃ (u : Nat) (hu : u < F.length), u.testBit b = true ∧ F[u].sat) ∧
    (∀ W, (∀ φ ∈ F, φ.weight ≤ W) → (CNF.orDisjBit b F).weight ≤ 4 ^ F.length * (W + 2)) := by
  have hgen : ∀ (ls : List CNF) (idx : Nat) (acc : CNF),
      let r := ls.foldl (fun st φ =>
        (st.1 + 1, if st.1.testBit b then CNF.disj2 φ st.2 else st.2)) (idx, acc)
      r.1 = idx + ls.length ∧
      (CNF.sat r.2 ↔ acc.sat ∨ ∃ (j : Nat) (hj : j < ls.length), (idx + j).testBit b = true ∧ ls[j].sat) ∧
      (∀ W, (∀ φ ∈ ls, φ.weight ≤ W) → acc.weight ≤ W + 2 →
        CNF.weight r.2 ≤ 4 ^ ls.length * (W + 2)) := by
    intro ls; induction ls with
    | nil =>
      intro idx acc; refine ⟨by simp, by simp, fun W _ ha => by simpa using ha⟩
    | cons φ rest ih =>
      intro idx acc; dsimp only [List.foldl_cons]
      let acc' := if idx.testBit b then CNF.disj2 φ acc else acc
      have ⟨hidx, hsat, _⟩ := ih (idx + 1) acc'
      refine ⟨by dsimp only [acc'] at hidx; rw [hidx]; simp; omega, ?_, ?_⟩
      · rw [hsat]
        have hacc' : acc'.sat ↔ acc.sat ∨ (idx.testBit b = true ∧ φ.sat) := by
          dsimp only [acc']; cases hb : idx.testBit b <;> simp [CNF.sat_disj2, or_comm]
        rw [hacc']; constructor
        · rintro ((ha | ⟨hb, hφ⟩) | ⟨j, hj, hjb, hψ⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨0, by simp, by simpa using hb, hφ⟩
          · exact Or.inr ⟨j + 1, by simp; omega, by rwa [show idx + (j + 1) = idx + 1 + j by omega], hψ⟩
        · rintro (ha | ⟨j, hj, hjb, hψ⟩)
          · exact Or.inl (Or.inl ha)
          · cases j with
            | zero => exact Or.inl (Or.inr ⟨by simpa using hjb, hψ⟩)
            | succ j' =>
              exact Or.inr ⟨j', by simp at hj; omega,
                by rwa [show idx + 1 + j' = idx + (j' + 1) by omega], hψ⟩
      · intro W hW ha
        have hW' : ∀ ψ ∈ rest, ψ.weight ≤ W := fun ψ hψ => hW ψ (by simp [hψ])
        have hφW : φ.weight ≤ W := hW φ (by simp)
        have hacc'W : CNF.weight acc' ≤ 4 * (W + 2) := by
          dsimp only [acc']; split
          · have := CNF.weight_disj2 φ acc; omega
          · omega
        have hscale : ∀ (ms : List CNF) (i0 : Nat) (a0 : CNF) (A : Nat),
            (∀ ψ ∈ ms, ψ.weight ≤ W) → W ≤ A → a0.weight ≤ A →
            CNF.weight (ms.foldl (fun st ψ => (st.1 + 1, if st.1.testBit b then CNF.disj2 ψ st.2 else st.2))
              (i0, a0)).2 ≤ 4 ^ ms.length * A := by
          intro ms; induction ms with
          | nil => intro _ _ _ _ _ ha0; simpa using ha0
          | cons ψ tl ihm =>
            intro i0 a0 A hms hWA ha0; dsimp only [List.foldl_cons]
            let a1 := if i0.testBit b then CNF.disj2 ψ a0 else a0
            have ha1 : CNF.weight a1 ≤ 4 * A := by
              dsimp only [a1]; split
              · have := CNF.weight_disj2 ψ a0; have := hms ψ (by simp); omega
              · omega
            have htl := ihm (i0 + 1) a1 (4 * A) (fun x hx => hms x (by simp [hx])) (by omega) ha1
            simp only [List.length_cons, Nat.pow_succ]; nlinarith
        have hstep := hscale rest (idx + 1) acc' (4 * (W + 2)) hW' (by omega) hacc'W
        simp only [List.length_cons, Nat.pow_succ]; nlinarith
  have ⟨_, hsat, hwt⟩ := hgen F 0 [[]]
  have hunsat : ¬ CNF.sat [[]] := by rintro ⟨σ, hσ⟩; simp [CNF.eval, Clause.eval] at hσ
  have hw0 : CNF.weight [[]] = 2 := rfl
  refine ⟨by simpa [CNF.orDisjBit, hunsat] using hsat, fun W hW => ?_⟩
  exact hwt W hW (by rw [hw0]; omega)

private theorem getElem_mem_eraseIdx_of_ne {α : Type} {l : List α} {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) :
    l[i] ∈ l.eraseIdx j := by
  have hlen : (l.eraseIdx j).length = l.length - 1 := List.length_eraseIdx_of_lt hj
  rw [List.mem_iff_getElem]
  by_cases hlt : i < j
  · refine ⟨i, by omega, ?_⟩
    exact List.getElem_eraseIdx_of_lt (by omega) hlt
  · refine ⟨i - 1, by omega, ?_⟩
    rw [List.getElem_eraseIdx_of_ge (by omega) (by omega)]
    congr 1; omega

/-- **Key Bit-Indexed OR-Compression Pruning Lemma (`bggo93_frontier_erase_sat_iff`):**
If a `2 ^ n`-formula frontier `F` has an index `uStar < 2 ^ n` whose bitvector disagrees with the
satisfiability vector of `(orDisjBit 0 F, …, orDisjBit (n - 1) F)`, then dropping `F[uStar]`
preserves frontier satisfiability identically. -/
theorem bggo93_frontier_erase_sat_iff {n : Nat} {F : List CNF} (hlen : F.length = 2 ^ n)
    {uStar : Nat} (huLt : uStar < 2 ^ n)
    (hne : natToVec n uStar ≠ fun b : Fin n => decide (CNF.orDisjBit b.val F).sat) :
    (∃ φ ∈ F, φ.sat) ↔ (∃ φ ∈ F.eraseIdx uStar, φ.sat) := by
  constructor
  · rintro ⟨φ, hφMem, hφSat⟩
    obtain ⟨j, hjLt, rfl⟩ := List.mem_iff_getElem.mp hφMem
    by_cases hju : j = uStar
    · by_contra hno
      push Not at hno
      apply hne; funext b
      have hor := (CNF.orDisjBit_spec b.val F).1
      have hiff : (CNF.orDisjBit b.val F).sat ↔ uStar.testBit b.val = true := by
        rw [hor]; constructor
        · rintro ⟨k, hkLt, hkb, hkSat⟩
          by_cases hku : k = uStar
          · rwa [← hku]
          · exfalso
            exact hno F[k] (getElem_mem_eraseIdx_of_ne hkLt (by omega) hku) hkSat
        · intro hub; exact ⟨j, hjLt, by rwa [hju], hφSat⟩
      dsimp only [natToVec]
      cases hb : uStar.testBit b.val with
      | true => simp [hiff, hb]
      | false => simp [hiff, hb]
    · exact ⟨F[j], getElem_mem_eraseIdx_of_ne hjLt (by omega) hju, hφSat⟩
  · rintro ⟨φ, hφMem, hφSat⟩
    exact ⟨φ, List.mem_of_mem_eraseIdx hφMem, hφSat⟩

/-- Repeat `[true, true]` `k` times (unary variable-index prefix in the 2-bit CNF token stream). -/
def repeatTT : Nat → Word
  | 0 => []
  | k + 1 => true :: true :: repeatTT k

/-- Length of `repeatTT k` is `2 * k`. -/
@[simp] theorem length_repeatTT (k : Nat) : (repeatTT k).length = 2 * k := by
  induction k with | zero => rfl | succ k ih => simp [repeatTT, ih]; omega

/-- Encode a single clause onto accumulator `acc` (matches `encodeCnfProg` directly). -/
def CNF.encodeClauseOnto (c : Clause) (acc : Word) : Word :=
  c.foldl (fun a l => repeatTT l.var ++ l.pos :: (!l.pos) :: a) (false :: false :: acc)

/-- Canonical self-delimiting 2-bit token stream encoding `CNF → Word`. -/
def CNF.encode (φ : CNF) : Word :=
  φ.foldl (fun a c => CNF.encodeClauseOnto c a) []

/-- Exact bit length of `CNF.encode φ` equals `φ.weight`. -/
theorem CNF.length_encode (φ : CNF) : (CNF.encode φ).length = φ.weight := by
  have hc : ∀ (c : Clause) (acc : Word),
      (CNF.encodeClauseOnto c acc).length = c.weight + acc.length := by
    intro c acc; unfold CNF.encodeClauseOnto
    have hgen : ∀ (ls : Clause) (a : Word),
        (ls.foldl (fun w l => repeatTT l.var ++ l.pos :: (!l.pos) :: w) a).length =
          (ls.map Lit.weight).sum + a.length := by
      intro ls; induction ls with
      | nil => intro a; simp
      | cons l rest ih =>
        intro a; dsimp only [List.foldl_cons]
        rw [ih]; simp [Lit.weight]; omega
    rw [hgen]; simp [Clause.weight]; omega
  have hf : ∀ (cs : CNF) (acc : Word),
      (cs.foldl (fun a c => CNF.encodeClauseOnto c a) acc).length = cs.weight + acc.length := by
    intro cs; induction cs with
    | nil => intro acc; simp [CNF.weight]
    | cons c rest ih =>
      intro acc; dsimp only [List.foldl_cons]
      rw [ih, hc]; simp [CNF.weight]; omega
  simpa [CNF.encode] using hf φ []

/-- Decoder state for the 1-pass 2-bit CNF token stream parser. -/
structure CnfDecState where
  -- Whether we are waiting for the second bit of a 2-bit token.
  phase : Bool
  -- First bit of the current 2-bit token.
  prevBit : Bool
  -- Unary accumulator for the current literal's variable index.
  curVar : Nat
  -- Literals accumulated in the current clause.
  curClause : Clause
  -- Completed clauses accumulated so far.
  clauses : CNF
  -- Validity flag (`false` upon malformed token).
  ok : Bool
  deriving DecidableEq, Repr

/-- Single-bit transition of the 2-bit CNF token stream decoder. -/
def cnfDecStep (st : CnfDecState) (b : Bool) : CnfDecState :=
  if !st.ok then st
  else if !st.phase then { st with phase := true, prevBit := b }
  else
    match st.prevBit, b with
    | true, true => { st with phase := false, prevBit := false, curVar := st.curVar + 1 }
    | true, false =>
        { st with phase := false, prevBit := false, curVar := 0,
                  curClause := ⟨st.curVar, true⟩ :: st.curClause }
    | false, true =>
        { st with phase := false, prevBit := false, curVar := 0,
                  curClause := ⟨st.curVar, false⟩ :: st.curClause }
    | false, false =>
        if st.curVar == 0 then
          { st with phase := false, prevBit := false, curClause := [],
                    clauses := st.curClause :: st.clauses }
        else { st with phase := false, prevBit := false, ok := false }

/-- Initial decoder state. -/
def cnfDecInit : CnfDecState := ⟨false, false, 0, [], [], true⟩

/-- Run the 2-bit CNF token stream decoder on a binary word. -/
def cnfDecRun (w : Word) : CnfDecState :=
  w.foldl cnfDecStep cnfDecInit

/-- Total decoder `CNF.decode : Word → Option CNF`, exact left inverse to `CNF.encode`. -/
def CNF.decode (w : Word) : Option CNF :=
  let st := cnfDecRun w
  if st.ok && !st.phase && (st.curVar == 0) && st.curClause.isEmpty then some st.clauses
  else none

private theorem cnfDec_repeatTT (k : Nat) (v : Nat) (cl : Clause) (cs : CNF) :
    (repeatTT k).foldl cnfDecStep ⟨false, false, v, cl, cs, true⟩ =
      ⟨false, false, v + k, cl, cs, true⟩ := by
  induction k generalizing v with
  | zero => simp [repeatTT]
  | succ k ih =>
    simp only [repeatTT, List.foldl_cons, cnfDecStep, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
    rw [ih (v + 1)]; congr 1; omega

/-- Exact round-trip decoding: `CNF.decode (CNF.encode φ) = some φ` for every CNF formula `φ`. -/
theorem CNF.decode_encode (φ : CNF) : CNF.decode (CNF.encode φ) = some φ := by
  have hcl : ∀ (c : Clause) (acc : Word) (cl : Clause) (cs : CNF),
      (CNF.encodeClauseOnto c acc).foldl cnfDecStep ⟨false, false, 0, cl, cs, true⟩ =
        acc.foldl cnfDecStep ⟨false, false, 0, [], (c ++ cl) :: cs, true⟩ := by
    intro c acc; unfold CNF.encodeClauseOnto
    have hgen : ∀ (ls : Clause) (a : Word) (cl : Clause) (cs : CNF),
        (ls.foldl (fun w l => repeatTT l.var ++ l.pos :: (!l.pos) :: w) a).foldl cnfDecStep
          ⟨false, false, 0, cl, cs, true⟩ =
          a.foldl cnfDecStep ⟨false, false, 0, ls ++ cl, cs, true⟩ := by
      intro ls; induction ls with
      | nil => intro a cl cs; simp
      | cons l rest ih =>
        intro a cl cs; dsimp only [List.foldl_cons]
        rw [ih, List.foldl_append, cnfDec_repeatTT]
        simp only [Nat.zero_add, List.foldl_cons, cnfDecStep, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte]
        cases l with
        | mk lv lp =>
          cases lp <;> simp [List.cons_append]
    intro cl cs; rw [hgen]
    simp [List.foldl_cons, cnfDecStep]
  have hcnf : ∀ (fs : CNF) (acc : Word) (cs : CNF),
      (fs.foldl (fun a c => CNF.encodeClauseOnto c a) acc).foldl cnfDecStep
        ⟨false, false, 0, [], cs, true⟩ =
        acc.foldl cnfDecStep ⟨false, false, 0, [], fs ++ cs, true⟩ := by
    intro fs; induction fs with
    | nil => intro acc cs; simp
    | cons c rest ih =>
      intro acc cs; dsimp only [List.foldl_cons]
      rw [ih, hcl]; simp
  unfold CNF.decode cnfDecRun CNF.encode cnfDecInit
  dsimp only
  have h0 := hcnf φ [] []
  simp only [List.foldl_nil, List.append_nil] at h0
  rw [h0]; simp

/-- Every successfully decoded formula `φ` from word `w` has `φ.weight ≤ w.length` and
`φ.varsLt w.length`. -/
theorem CNF.decode_bounds {w : Word} {φ : CNF} (h : CNF.decode w = some φ) :
    φ.weight ≤ w.length ∧ φ.varsLt w.length := by
  let stateW (st : CnfDecState) : Nat :=
    st.clauses.weight + (st.curClause.map Lit.weight).sum + 2 * st.curVar + (if st.phase then 1 else 0)
  have hstep : ∀ (w' : Word) (st : CnfDecState),
      stateW (w'.foldl cnfDecStep st) ≤ stateW st + w'.length := by
    intro w'; induction w' with
    | nil => intro st; simp
    | cons b bs ih =>
      intro st; dsimp only [List.foldl_cons]
      have h1 := ih (cnfDecStep st b)
      have h2 : stateW (cnfDecStep st b) ≤ stateW st + 1 := by
        dsimp only [cnfDecStep, stateW]
        cases hok : st.ok <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        · omega
        · cases hph : st.phase <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          · omega
          · cases st.prevBit <;> cases b <;> dsimp only
            · by_cases h0 : st.curVar = 0
              · simp [h0, CNF.weight, Clause.weight]; omega
              · simp [h0]; omega
            · simp [Lit.weight]; omega
            · simp [Lit.weight]; omega
            · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      simp only [List.length_cons]; omega
  unfold CNF.decode at h
  dsimp only at h
  split at h
  · rename_i hok; simp only [Option.some.injEq] at h; subst h
    have hw := hstep w cnfDecInit
    have hinit : stateW cnfDecInit = 0 := by simp [stateW, cnfDecInit, CNF.weight]
    have hle : (cnfDecRun w).clauses.weight ≤ w.length := by
      dsimp only [cnfDecRun, stateW] at hw hinit ⊢; omega
    refine ⟨hle, fun c hc l hl => ?_⟩
    have hcW : c.weight ≤ (cnfDecRun w).clauses.weight :=
      mem_le_list_sum (List.mem_map.mpr ⟨c, hc, rfl⟩)
    have hlW : l.weight ≤ (c.map Lit.weight).sum :=
      mem_le_list_sum (List.mem_map.mpr ⟨l, hl, rfl⟩)
    simp only [Clause.weight, Lit.weight] at hcW hlW; omega
  · cases h

/-- Concrete binary-encoded `CNF-SAT` language: `true` iff `w` decodes to a satisfiable CNF. -/
def CNF_SAT (w : Word) : Bool :=
  match CNF.decode w with
  | some φ => decide φ.sat
  | none => false

/-- On encoded CNF formulas, `CNF_SAT (CNF.encode φ) = decide φ.sat`. -/
@[simp] theorem CNF_SAT_encode (φ : CNF) : CNF_SAT (CNF.encode φ) = decide φ.sat := by
  simp [CNF_SAT, CNF.decode_encode]

/-! ### Concrete `OracleProg` Representation and Primitives for `CNF` -/

/-- Encode a literal into `Val`. -/
def litToVal (l : Lit) : Val := Val.pair (natToVal l.var) (.bit l.pos)

/-- Encode a clause into `Val`. -/
def clauseToVal (c : Clause) : Val := listToVal (c.map litToVal)

/-- Encode a CNF formula into `Val`. -/
def cnfToVal (φ : CNF) : Val := listToVal (φ.map clauseToVal)

/-- Structural size bound for `litToVal l` in terms of `l.weight`. -/
theorem size_litToVal_le (l : Lit) : (litToVal l).size ≤ 2 * l.weight := by
  simp only [litToVal, Val.size, Lit.weight]; have := size_natToVal_le_linear l.var; omega

/-- Structural size bound for `clauseToVal c` in terms of `c.weight`. -/
theorem size_clauseToVal_le (c : Clause) : (clauseToVal c).size ≤ 3 * c.weight := by
  induction c with
  | nil => simp [clauseToVal, listToVal, Val.size, Clause.weight]
  | cons l ls ih =>
    simp only [clauseToVal, List.map_cons, listToVal, Val.size, Clause.weight, List.sum_cons] at ih ⊢
    have := size_litToVal_le l; simp only [Lit.weight] at this ⊢; omega

/-- Structural size bound for `cnfToVal φ` in terms of `φ.weight`. -/
theorem size_cnfToVal_le (φ : CNF) : (cnfToVal φ).size ≤ 4 * φ.weight + 1 := by
  induction φ with
  | nil => simp [cnfToVal, listToVal, Val.size, CNF.weight]
  | cons c cs ih =>
    simp only [cnfToVal, List.map_cons, listToVal, Val.size, CNF.weight, List.sum_cons] at ih ⊢
    have := size_clauseToVal_le c; simp only [Clause.weight] at this ⊢; omega

/-- Length of a CNF formula is bounded by its weight. -/
theorem CNF.length_le_weight (φ : CNF) : φ.length ≤ φ.weight := by
  induction φ with
  | nil => simp [CNF.weight]
  | cons c cs ih =>
    simp only [List.length_cons, CNF.weight, List.map_cons, List.sum_cons, Clause.weight] at ih ⊢
    omega

/-- Length of a clause is bounded by its weight. -/
theorem Clause.length_le_weight (c : Clause) : c.length ≤ c.weight := by
  induction c with
  | nil => simp [Clause.weight]
  | cons l ls ih =>
    simp only [List.length_cons, Clause.weight, List.map_cons, List.sum_cons, Lit.weight] at ih ⊢
    omega

/-- Encode a `CnfDecState` into `Val` as a right-nested tuple
`(ok, (phase, (prevBit, (curVar, (curClause, clauses)))))`. -/
def decStateToVal (st : CnfDecState) : Val :=
  Val.pair (.bit st.ok) (Val.pair (.bit st.phase) (Val.pair (.bit st.prevBit)
    (Val.pair (natToVal st.curVar) (Val.pair (clauseToVal st.curClause) (cnfToVal st.clauses)))))

/-- Single-bit step body for `decodeCnfProg` (`var 0` = bit `b`, `var 1` = state tuple). -/
def cnfDecStepProg : OracleProg :=
  .cond (.fst (.var 1))
    (.letIn (.fst (.snd (.var 1)))
      (.letIn (.fst (.snd (.snd (.var 2))))
        (.letIn (.fst (.snd (.snd (.snd (.var 3)))))
          (.letIn (.fst (.snd (.snd (.snd (.snd (.var 4))))))
            (.letIn (.snd (.snd (.snd (.snd (.snd (.var 5))))))
              (.cond (.var 4)
                (.cond (.var 3)
                  (.cond (.var 5)
                    (.pair (.bit true) (.pair (.bit false) (.pair (.bit false)
                      (.pair (.natAdd (.var 2) (OracleProg.constNat 1)) (.pair (.var 1) (.var 0))))))
                    (.pair (.bit true) (.pair (.bit false) (.pair (.bit false)
                      (.pair .nil (.pair (.pair (.pair (.var 2) (.bit true)) (.var 1)) (.var 0)))))))
                  (.cond (.var 5)
                    (.pair (.bit true) (.pair (.bit false) (.pair (.bit false)
                      (.pair .nil (.pair (.pair (.pair (.var 2) (.bit false)) (.var 1)) (.var 0))))))
                    (.cond (.eqVal (.var 2) .nil)
                      (.pair (.bit true) (.pair (.bit false) (.pair (.bit false)
                        (.pair .nil (.pair .nil (.pair (.var 1) (.var 0)))))))
                      (.pair (.bit false) (.pair (.bit false) (.pair (.bit false)
                        (.pair (.var 2) (.pair (.var 1) (.var 0)))))))))
                (.pair (.bit true) (.pair (.bit true) (.pair (.var 5)
                  (.pair (.var 2) (.pair (.var 1) (.var 0))))))))))))
    (.var 1)

/-- Oracle-free program decoding `wordToVal w` (`var wIdx`) into `Val.pair (.bit ok) (cnfToVal φ)`
matching `CNF.decode w`. -/
def decodeCnfProg (wIdx : Nat) : OracleProg :=
  .letIn
    (.foldList (.var wIdx)
      (.pair (.bit true) (.pair (.bit false) (.pair (.bit false) (.pair .nil (.pair .nil .nil)))))
      cnfDecStepProg)
    (.cond
      (.cond (.fst (.var 0))
        (.cond (.boolNot (.fst (.snd (.var 0))))
          (.cond (.eqVal (.fst (.snd (.snd (.snd (.var 0))))) .nil)
            (.boolNot (.isPair (.fst (.snd (.snd (.snd (.snd (.var 0))))))))
            (.bit false))
          (.bit false))
        (.bit false))
      (.pair (.bit true) (.snd (.snd (.snd (.snd (.snd (.var 0)))))))
      (.pair (.bit false) .nil))

/-- `decodeCnfProg` is syntactically oracle-free. -/
theorem decodeCnfProg_oracleFree (wIdx : Nat) : (decodeCnfProg wIdx).OracleFree := by
  simp [decodeCnfProg, cnfDecStepProg, OracleProg.OracleFree, OracleProg.constNat_oracleFree]


end PNP.BGGO93ExpDiagAndCnfCore
