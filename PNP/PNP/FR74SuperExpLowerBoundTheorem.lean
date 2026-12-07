/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FR74ShortMultiplicationCore
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor

/-!
# Fischer–Rabin (1974) Super-Exponential Lower Bound for Presburger Arithmetic

This module completes the unconditional proof of Theorem 1 of Michael J. Fischer and
Michael O. Rabin, *"Super-Exponential Complexity of Presburger Arithmetic"*, *Complexity of
Computation* (SIAM–AMS Proceedings, Vol. 7, ed. Richard M. Karp), pp. 27–41 (1974), reprinted
in *Quantifier Elimination and Cylindrical Algebraic Decomposition*, Texts and Monographs in
Symbolic Computation, Springer Vienna, pp. 122–135 (1998), `doi:10.1007/978-3-7091-9459-1_5`.

## Main Results

1. **Succinct Linear-Size Computation Reduction (`encodeAccept M x k`):**
   For every two-tape machine `M : FR74Machine`, binary input `x : List Bool`, and scale
   `k : ℕ`, we construct a closed Presburger sentence `encodeAccept M x k` of AST/bit-length
   size `O(machineSize M + x.length + k)` and prove unconditionally:
   `PresburgerTruth (encodeAccept M x k) ↔ AcceptsInTime M x (2 ^ (2 ^ k))`.
2. **Concrete Two-Tape Diagonalization Machine (`diagMachine D`):**
   Using a compositional two-tape Turing machine compiler over `EmitOp` plans, we build an
   explicit `FR74Machine` `diagMachine D` that on `encodeDiagInput M k` deterministically
   writes `encodeForm (.not (encodeAccept M (encodeDiagInput M k) k))` in linear time
   `O(machineSize M + k)` and then hands control to `D`.
3. **Fischer–Rabin (1974) Theorem 1 (`fischer_rabin_1974_infinitely_often`,
   `presburger_not_in_NTIME_superexp`, `presburger_not_in_DTIME_superexp`):**
   There exists an explicit rational constant `fr74Const > 0` (and explicit integer denominator
   `fr74Denom`) such that every nondeterministic (hence every deterministic) decider for
   `Th(ℕ, +)` takes strictly more than `2^{2^{c n}}` steps on infinitely many closed true
   Presburger sentences of bit-length `n`.
4. **Concrete Verified Witnesses & Quantifier-Free Decidability Contrast:**
   Explicit semantic and size witnesses for `multForm 0`, `multForm 1`, and `multForm 2`
   (including `3 * 5 = 15`), explicit numeric positivity of `fr74Const`, and a computable
   decision procedure for closed quantifier-free Presburger sentences (noting Oppen's
   `2^{2^{2^{O(n)}}}` and Berman's `2^{2^{O(n)}}` alternating-time upper bounds as companion
   work).
-/

namespace PNP.FR74Presburger

/-! ## Section 1: Succinct Linear-Size Computation Reduction `encodeAccept` -/

/-- Wrapper calling `pow22Form k` on variable `v` (`v ≥ 16`). -/
def callPow22 (k v : Nat) : PreForm :=
  .all 0 (.imp (.eq (.var 0) (.var v)) (pow22Form k))

/-- Exact semantics of `callPow22 k v` for `v ≥ 16`. -/
theorem evalForm_callPow22 (k v : Nat) (hv : 16 ≤ v) (ρ : Nat → Nat) :
    evalForm (callPow22 k v) ρ ↔ ρ v = pow22 k := by
  have hne : v ≠ 0 := by omega
  simp only [callPow22, evalForm, evalTerm, envUpdate_same, envUpdate_ne _ _ hne,
    evalForm_pow22Form]
  constructor
  · intro h; exact h (ρ v) rfl
  · intro h a ha; rw [ha, h]

/-- Multiplexed single-occurrence `modSmallForm kB` check over a list of `(vH, vp, vr)` triples
(all variable indices `≥ 16`). -/
def callMods (kB : Nat) (triples : List (Nat × Nat × Nat)) : PreForm :=
  reuseTuple [0, 1, 2]
    (triples.map (fun t =>
      bigAnd [.eq (.var 0) (.var t.1), .eq (.var 1) (.var t.2.1), .eq (.var 2) (.var t.2.2)]))
    (modSmallForm kB)

/-- Exact semantics of `callMods kB triples` when all referenced variables are `≥ 16`. -/
theorem evalForm_callMods (kB : Nat) (triples : List (Nat × Nat × Nat))
    (hge : ∀ t ∈ triples, 16 ≤ t.1 ∧ 16 ≤ t.2.1 ∧ 16 ≤ t.2.2) (ρ : Nat → Nat) :
    evalForm (callMods kB triples) ρ ↔
      ∀ t ∈ triples, 0 < ρ t.2.1 ∧ ρ t.2.1 < pow22 kB ∧ ρ t.2.2 = ρ t.1 % ρ t.2.1 := by
  simp only [callMods, reuseTuple, allList, evalForm]
  constructor
  · intro hall t ht
    rcases hge t ht with ⟨h1, h2, h3⟩
    have hinst := hall (ρ t.1) (ρ t.2.1) (ρ t.2.2)
    have hguard : evalForm (bigOr (triples.map (fun u =>
        bigAnd [.eq (.var 0) (.var u.1), .eq (.var 1) (.var u.2.1), .eq (.var 2) (.var u.2.2)])))
        (envUpdate (envUpdate (envUpdate ρ 0 (ρ t.1)) 1 (ρ t.2.1)) 2 (ρ t.2.2)) := by
      rw [evalForm_bigOr]
      refine ⟨bigAnd [.eq (.var 0) (.var t.1), .eq (.var 1) (.var t.2.1), .eq (.var 2) (.var t.2.2)],
        List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
      simp only [bigAnd, evalForm, evalTerm, envUpdate]
      have hn10 : t.1 ≠ 0 := by omega
      have hn11 : t.1 ≠ 1 := by omega
      have hn12 : t.1 ≠ 2 := by omega
      have hn20 : t.2.1 ≠ 0 := by omega
      have hn21 : t.2.1 ≠ 1 := by omega
      have hn22 : t.2.1 ≠ 2 := by omega
      have hn30 : t.2.2 ≠ 0 := by omega
      have hn31 : t.2.2 ≠ 1 := by omega
      have hn32 : t.2.2 ≠ 2 := by omega
      simp [hn10, hn11, hn12, hn20, hn21, hn22, hn30, hn31, hn32]
    have hmod := (evalForm_modSmallForm kB _).mp (hinst hguard)
    simp only [envUpdate] at hmod
    norm_num at hmod
    exact hmod
  · intro h a0 a1 a2 hguard
    rw [evalForm_bigOr] at hguard
    rcases hguard with ⟨φ, hφ, hsat⟩
    rcases List.mem_map.mp hφ with ⟨t, ht, rfl⟩
    rcases hge t ht with ⟨h1, h2, h3⟩
    have hn10 : t.1 ≠ 0 := by omega
    have hn11 : t.1 ≠ 1 := by omega
    have hn12 : t.1 ≠ 2 := by omega
    have hn20 : t.2.1 ≠ 0 := by omega
    have hn21 : t.2.1 ≠ 1 := by omega
    have hn22 : t.2.1 ≠ 2 := by omega
    have hn30 : t.2.2 ≠ 0 := by omega
    have hn31 : t.2.2 ≠ 1 := by omega
    have hn32 : t.2.2 ≠ 2 := by omega
    simp only [bigAnd, evalForm, evalTerm, envUpdate, hn10, hn11, hn12, hn20, hn21, hn22,
      hn30, hn31, hn32, ↓reduceIte] at hsat
    norm_num at hsat
    rcases hsat with ⟨rfl, rfl, rfl⟩
    rw [evalForm_modSmallForm]
    simp only [envUpdate]
    norm_num
    exact h t ht

/-- Multiplexed single-occurrence `isPrimeForm kB` check over a list of variable indices `≥ 16`. -/
def callPrimes (kB : Nat) (vs : List Nat) : PreForm :=
  reuseTuple [0] (vs.map (fun v => .eq (.var 0) (.var v))) (isPrimeForm kB)

/-- Exact semantics of `callPrimes kB vs` when all `v ∈ vs` satisfy `16 ≤ v`. -/
theorem evalForm_callPrimes (kB : Nat) (vs : List Nat) (hge : ∀ v ∈ vs, 16 ≤ v) (ρ : Nat → Nat) :
    evalForm (callPrimes kB vs) ρ ↔ ∀ v ∈ vs, ρ v < pow22 kB ∧ Nat.Prime (ρ v) := by
  simp only [callPrimes, reuseTuple, allList, evalForm]
  constructor
  · intro hall v hv
    have hv0 : v ≠ 0 := by have := hge v hv; omega
    have hinst := hall (ρ v)
    have hguard : evalForm (bigOr (vs.map (fun u => .eq (.var 0) (.var u)))) (envUpdate ρ 0 (ρ v)) := by
      rw [evalForm_bigOr]
      refine ⟨.eq (.var 0) (.var v), List.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
      simp [evalForm, evalTerm, envUpdate, hv0]
    have hp := (evalForm_isPrimeForm kB _).mp (hinst hguard)
    simpa [envUpdate] using hp
  · intro h a hguard
    rw [evalForm_bigOr] at hguard
    rcases hguard with ⟨φ, hφ, hsat⟩
    rcases List.mem_map.mp hφ with ⟨v, hv, rfl⟩
    have hv0 : v ≠ 0 := by have := hge v hv; omega
    simp only [evalForm, evalTerm, envUpdate, hv0, ↓reduceIte] at hsat
    subst hsat
    rw [evalForm_isPrimeForm]
    simpa [envUpdate] using h v hv

/-- Wrapper calling `nextPrimeForm kB` on variables `vp, vp' ≥ 16`. -/
def callNextPrime (kB vp vp' : Nat) : PreForm :=
  allList [0, 1] (.imp (.and (.eq (.var 0) (.var vp)) (.eq (.var 1) (.var vp')))
    (nextPrimeForm kB))

/-- Exact semantics of `callNextPrime kB vp vp'` for `vp, vp' ≥ 16`. -/
theorem evalForm_callNextPrime (kB vp vp' : Nat) (hp : 16 ≤ vp) (hp' : 16 ≤ vp') (ρ : Nat → Nat) :
    evalForm (callNextPrime kB vp vp') ρ ↔
      ρ vp < ρ vp' ∧ ρ vp' < pow22 kB ∧ Nat.Prime (ρ vp) ∧ Nat.Prime (ρ vp') ∧
      ∀ q, ρ vp < q → q < ρ vp' → ¬ Nat.Prime q := by
  have hn10 : vp ≠ 0 := by omega
  have hn11 : vp ≠ 1 := by omega
  have hn20 : vp' ≠ 0 := by omega
  have hn21 : vp' ≠ 1 := by omega
  simp only [callNextPrime, allList, evalForm, evalTerm, envUpdate, hn10, hn11, hn20, hn21,
    ↓reduceIte]
  norm_num
  rw [evalForm_nextPrimeForm]
  simp only [envUpdate]
  norm_num

/-- Wrapper calling `inputMatchForm x` on variables `vs, vv ≥ 16`. -/
def callInput (x : List Bool) (vs vv : Nat) : PreForm :=
  allList [0, 1] (.imp (.and (.eq (.var 0) (.var vs)) (.eq (.var 1) (.var vv)))
    (inputMatchForm x))

/-- Exact semantics of `callInput x vs vv` for `vs, vv ≥ 16`. -/
theorem evalForm_callInput (x : List Bool) (vs vv : Nat) (hs : 16 ≤ vs) (hv : 16 ≤ vv)
    (ρ : Nat → Nat) :
    evalForm (callInput x vs vv) ρ ↔ ρ vv = (inputTape x (ρ vs)).toNat := by
  have hn10 : vs ≠ 0 := by omega
  have hn11 : vs ≠ 1 := by omega
  have hn20 : vv ≠ 0 := by omega
  have hn21 : vv ≠ 1 := by omega
  simp only [callInput, allList, evalForm, evalTerm, envUpdate, hn10, hn11, hn20, hn21,
    ↓reduceIte]
  norm_num
  rw [evalForm_inputMatchForm]
  simp only [envUpdate]
  norm_num

/-- Remainder check list for `acceptClause1`. -/
def mods1 : List (Nat × Nat × Nat) :=
  [(34, 31, 41), (35, 31, 41), (34, 32, 42), (35, 32, 42),
   (36, 31, 43), (37, 31, 45), (38, 31, 46),
   (34, 47, 33), (35, 47, 41), (36, 47, 44)]

/-- Remainder check list for `acceptClause2`. -/
def mods2 : List (Nat × Nat × Nat) :=
  [(34, 41, 43), (35, 41, 44), (34, 42, 45), (35, 42, 46)]

/-- Remainder check list for `acceptClause3`. -/
def mods3 : List (Nat × Nat × Nat) :=
  [(34, 41, 42), (35, 41, 43), (39, 41, 44), (40, 41, 45)]

/-- Remainder check list for `acceptClause4`. -/
def mods4 : List (Nat × Nat × Nat) :=
  [(34, 44, 41), (35, 44, 43), (36, 44, 20), (37, 44, 25), (38, 44, 28),
   (34, 45, 42), (35, 45, 43), (36, 45, 21), (37, 45, 26), (38, 45, 29),
   (34, 46, 41), (35, 46, 25), (39, 46, 22),
   (34, 47, 42), (35, 47, 25), (39, 47, 24),
   (34, 48, 41), (35, 48, 28), (40, 48, 23),
   (34, 49, 42), (35, 49, 28), (40, 49, 27)]

/-- Remainder check list for `acceptClause5`. -/
def mods5 : List (Nat × Nat × Nat) :=
  [(34, 45, 41), (35, 45, 44), (37, 45, 48), (38, 45, 49),
   (34, 46, 41), (35, 46, 42), (39, 46, 50), (40, 46, 52),
   (34, 47, 43), (35, 47, 42), (39, 47, 51), (40, 47, 53)]

/-- Clause 1 of `encodeAccept`: `T = 2^{2^k}`, bounds `T < p₀ ≤ p_end`, `t_acc < T`,
primality of `p₀, p_end`, boundary remainders, initial state/heads, and accept state. -/
def acceptClause1 (M : FR74Machine) (k kB : Nat) : PreForm :=
  bigAnd [
    callPow22 k 30,
    .lt (.var 30) (.var 31),
    .or (.lt (.var 31) (.var 32)) (.eq (.var 31) (.var 32)),
    .lt (.var 33) (.var 30),
    callPrimes kB [31, 32],
    exList [41, 42, 43, 44, 45, 46, 47]
      (bigAnd [
        .eq (.var 41) .zero,
        .eq (.add (.var 42) .one) (.var 30),
        eqVarConst 43 M.startState,
        eqVarConst 44 M.acceptState,
        .eq (.var 45) .zero,
        .eq (.var 46) .zero,
        .or (.lt (.var 31) (.var 47)) (.eq (.var 31) (.var 47)),
        .or (.lt (.var 47) (.var 32)) (.eq (.var 47) (.var 32)),
        callPrimes kB [47],
        callMods kB mods1
      ])
  ]

/-- Clause 2 of `encodeAccept`: lexicographic `(t, s)` stepping across consecutive primes in
`[p₀, p_end]`. -/
def acceptClause2 (kB : Nat) : PreForm :=
  allList [41, 42]
    (.imp
      (bigAnd [
        .or (.lt (.var 31) (.var 41)) (.eq (.var 31) (.var 41)),
        .or (.lt (.var 42) (.var 32)) (.eq (.var 42) (.var 32)),
        callNextPrime kB 41 42
      ])
      (exList [43, 44, 45, 46]
        (bigAnd [
          callMods kB mods2,
          .lt (.var 43) (.var 30),
          .lt (.var 44) (.var 30),
          .imp (.lt (.add (.var 44) .one) (.var 30))
            (.and (.eq (.var 45) (.var 43)) (.eq (.var 46) (.add (.var 44) .one))),
          .imp (.eq (.add (.var 44) .one) (.var 30))
            (.and (.eq (.var 45) (.add (.var 43) .one)) (.eq (.var 46) .zero))
        ])))

/-- Clause 3 of `encodeAccept`: initial tape contents at row `t = 0`. -/
def acceptClause3 (x : List Bool) (kB : Nat) : PreForm :=
  .all 41
    (.imp
      (bigAnd [
        .or (.lt (.var 31) (.var 41)) (.eq (.var 31) (.var 41)),
        .or (.lt (.var 41) (.var 32)) (.eq (.var 41) (.var 32)),
        callPrimes kB [41]
      ])
      (exList [42, 43, 44, 45]
        (.and
          (callMods kB mods3)
          (.imp (.eq (.var 42) .zero)
            (.and (.eq (.var 45) .zero) (callInput x 43 44))))))

/-- Clause 4 of `encodeAccept`: valid transition step at every `t < t_acc`. -/
def acceptClause4 (M : FR74Machine) (kB : Nat) : PreForm :=
  .all 41
    (.imp (.lt (.var 41) (.var 33))
      (exList [42, 43, 44, 45, 46, 47, 48, 49, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
        (bigAnd [
          .eq (.var 42) (.add (.var 41) .one),
          .eq (.var 43) .zero,
          .or (.lt (.var 31) (.var 44)) (.eq (.var 31) (.var 44)),
          .or (.lt (.var 44) (.var 32)) (.eq (.var 44) (.var 32)),
          .or (.lt (.var 31) (.var 45)) (.eq (.var 31) (.var 45)),
          .or (.lt (.var 45) (.var 32)) (.eq (.var 45) (.var 32)),
          .or (.lt (.var 31) (.var 46)) (.eq (.var 31) (.var 46)),
          .or (.lt (.var 46) (.var 32)) (.eq (.var 46) (.var 32)),
          .or (.lt (.var 31) (.var 47)) (.eq (.var 31) (.var 47)),
          .or (.lt (.var 47) (.var 32)) (.eq (.var 47) (.var 32)),
          .or (.lt (.var 31) (.var 48)) (.eq (.var 31) (.var 48)),
          .or (.lt (.var 48) (.var 32)) (.eq (.var 48) (.var 32)),
          .or (.lt (.var 31) (.var 49)) (.eq (.var 31) (.var 49)),
          .or (.lt (.var 49) (.var 32)) (.eq (.var 49) (.var 32)),
          callPrimes kB [44, 45, 46, 47, 48, 49],
          callMods kB mods4,
          transListForm M.transitions
        ])))

/-- Clause 5 of `encodeAccept`: tape-0 and tape-1 frame conditions for all non-head cells
`s < T` at every step `t < t_acc`. -/
def acceptClause5 (kB : Nat) : PreForm :=
  allList [41, 42]
    (.imp (.and (.lt (.var 41) (.var 33)) (.lt (.var 42) (.var 30)))
      (exList [43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53]
        (bigAnd [
          .eq (.var 43) (.add (.var 41) .one),
          .eq (.var 44) .zero,
          .or (.lt (.var 31) (.var 45)) (.eq (.var 31) (.var 45)),
          .or (.lt (.var 45) (.var 32)) (.eq (.var 45) (.var 32)),
          .or (.lt (.var 31) (.var 46)) (.eq (.var 31) (.var 46)),
          .or (.lt (.var 46) (.var 32)) (.eq (.var 46) (.var 32)),
          .or (.lt (.var 31) (.var 47)) (.eq (.var 31) (.var 47)),
          .or (.lt (.var 47) (.var 32)) (.eq (.var 47) (.var 32)),
          callPrimes kB [45, 46, 47],
          callMods kB mods5,
          .imp (.not (.eq (.var 42) (.var 48))) (.eq (.var 51) (.var 50)),
          .imp (.not (.eq (.var 42) (.var 49))) (.eq (.var 53) (.var 52))
        ])))

/-- Succinct closed Presburger sentence `encodeAccept M x k` of size `O(machineSize M + |x| + k)`
that holds in `(ℕ, +)` iff `M` accepts `x` within `2^{2^k}` steps. -/
def encodeAccept (M : FR74Machine) (x : List Bool) (k : Nat) : PreForm :=
  let kB := k + machineTokens M + 3
  exList [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]
    (bigAnd [
      acceptClause1 M k kB,
      acceptClause2 kB,
      acceptClause3 x kB,
      acceptClause4 M kB,
      acceptClause5 kB
    ])

/-! ### Modular Semantic Lemmas for Clauses 1–5 -/

/-- Exact semantics of `acceptClause1 M k kB`. -/
private theorem evalForm_acceptClause1 (M : FR74Machine) (k kB : Nat) (ρ : Nat → Nat) :
    evalForm (acceptClause1 M k kB) ρ ↔
      ρ 30 = pow22 k ∧ ρ 30 < ρ 31 ∧ ρ 31 ≤ ρ 32 ∧ ρ 33 < ρ 30 ∧
      ρ 31 < pow22 kB ∧ Nat.Prime (ρ 31) ∧ ρ 32 < pow22 kB ∧ Nat.Prime (ρ 32) ∧
      ρ 34 % ρ 31 = 0 ∧ ρ 35 % ρ 31 = 0 ∧
      ρ 34 % ρ 32 = ρ 30 - 1 ∧ ρ 35 % ρ 32 = ρ 30 - 1 ∧
      ρ 36 % ρ 31 = M.startState ∧ ρ 37 % ρ 31 = 0 ∧ ρ 38 % ρ 31 = 0 ∧
      ∃ p_acc, ρ 31 ≤ p_acc ∧ p_acc ≤ ρ 32 ∧ p_acc < pow22 kB ∧ Nat.Prime p_acc ∧
        ρ 34 % p_acc = ρ 33 ∧ ρ 35 % p_acc = 0 ∧ ρ 36 % p_acc = M.acceptState := by
  simp only [acceptClause1, bigAnd, exList, evalForm, evalTerm,
    evalForm_callPow22 k 30 (by decide),
    evalForm_callPrimes kB [31, 32] (by decide),
    evalForm_callPrimes kB [47] (by decide),
    evalForm_eqVarConst,
    evalForm_callMods kB mods1 (by decide)]
  simp only [mods1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    envUpdate, Nat.reduceEqDiff, ↓reduceIte]
  constructor
  · rintro ⟨hT, h30, h31, h33, ⟨⟨hp0lt, hp0⟩, ⟨hpllt, hpl⟩⟩,
      v41, v42, v43, v44, v45, v46, p_acc,
      rfl, hv42, rfl, rfl, rfl, rfl, hp1, hp2, ⟨hpalt, hpa⟩,
      m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩
    exact ⟨hT, h30, by omega, h33, hp0lt, hp0, hpllt, hpl,
      m1.2.2.symm, m2.2.2.symm, by omega, by omega,
      m5.2.2.symm, m6.2.2.symm, m7.2.2.symm,
      p_acc, by omega, by omega, hpalt, hpa, m8.2.2.symm, m9.2.2.symm, m10.2.2.symm⟩
  · rintro ⟨hT, h30, h31, h33, hp0lt, hp0, hpllt, hpl,
      m1, m2, m3, m4, m5, m6, m7, p_acc, hp1, hp2, hpalt, hpa, m8, m9, m10⟩
    have hTpos : 0 < ρ 30 := hT ▸ pow22_pos k
    refine ⟨hT, h30, by omega, h33, ⟨⟨hp0lt, hp0⟩, ⟨hpllt, hpl⟩⟩,
      0, ρ 30 - 1, M.startState, M.acceptState, 0, 0, p_acc,
      rfl, by omega, rfl, rfl, rfl, rfl, by omega, by omega, ⟨hpalt, hpa⟩,
      ⟨hp0.pos, hp0lt, m1.symm⟩, ⟨hp0.pos, hp0lt, m2.symm⟩,
      ⟨hpl.pos, hpllt, m3.symm⟩, ⟨hpl.pos, hpllt, m4.symm⟩,
      ⟨hp0.pos, hp0lt, m5.symm⟩, ⟨hp0.pos, hp0lt, m6.symm⟩, ⟨hp0.pos, hp0lt, m7.symm⟩,
      ⟨hpa.pos, hpalt, m8.symm⟩, ⟨hpa.pos, hpalt, m9.symm⟩, ⟨hpa.pos, hpalt, m10.symm⟩⟩

/-- Exact semantics of `acceptClause2 kB`. -/
private theorem evalForm_acceptClause2 (kB : Nat) (ρ : Nat → Nat) :
    evalForm (acceptClause2 kB) ρ ↔
      ∀ p p', ρ 31 ≤ p → p < p' → p' ≤ ρ 32 → p' < pow22 kB →
        Nat.Prime p → Nat.Prime p' → (∀ q, p < q → q < p' → ¬ Nat.Prime q) →
        ρ 34 % p < ρ 30 ∧ ρ 35 % p < ρ 30 ∧
        (ρ 35 % p + 1 < ρ 30 → ρ 34 % p' = ρ 34 % p ∧ ρ 35 % p' = ρ 35 % p + 1) ∧
        (ρ 35 % p + 1 = ρ 30 → ρ 34 % p' = ρ 34 % p + 1 ∧ ρ 35 % p' = 0) := by
  simp only [acceptClause2, allList, bigAnd, exList, evalForm, evalTerm,
    evalForm_callNextPrime kB 41 42 (by decide) (by decide),
    evalForm_callMods kB mods2 (by decide)]
  simp only [mods2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    envUpdate, Nat.reduceEqDiff, ↓reduceIte]
  constructor
  · intro h p p' h1 hlt h2 hltB hp hp' hgap
    rcases h p p' ⟨by omega, by omega, hlt, hltB, hp, hp', hgap⟩ with
      ⟨tp, sp, tp', sp', ⟨m1, m2, m3, m4⟩, htp, hsp, hi1, hi2⟩
    refine ⟨by rw [← m1.2.2]; exact htp, by rw [← m2.2.2]; exact hsp, ?_, ?_⟩
    · intro hw
      have ⟨a, b⟩ := hi1 (by rw [m2.2.2]; exact hw)
      exact ⟨by rw [← m3.2.2, ← m1.2.2, a], by rw [← m4.2.2, ← m2.2.2, b]⟩
    · intro hw
      have ⟨a, b⟩ := hi2 (by rw [m2.2.2]; exact hw)
      exact ⟨by rw [← m3.2.2, ← m1.2.2, a], by rw [← m4.2.2, b]⟩
  · intro h p p' ⟨h1, h2, hlt, hltB, hp, hp', hgap⟩
    have ⟨htp, hsp, hi1, hi2⟩ := h p p' (by omega) hlt (by omega) hltB hp hp' hgap
    exact ⟨ρ 34 % p, ρ 35 % p, ρ 34 % p', ρ 35 % p',
      ⟨⟨hp.pos, lt_trans hlt hltB, rfl⟩, ⟨hp.pos, lt_trans hlt hltB, rfl⟩,
       ⟨hp'.pos, hltB, rfl⟩, ⟨hp'.pos, hltB, rfl⟩⟩,
      htp, hsp, hi1, hi2⟩

/-- Exact semantics of `acceptClause3 x kB`. -/
private theorem evalForm_acceptClause3 (x : List Bool) (kB : Nat) (ρ : Nat → Nat) :
    evalForm (acceptClause3 x kB) ρ ↔
      ∀ p, ρ 31 ≤ p → p ≤ ρ 32 → p < pow22 kB → Nat.Prime p →
        ρ 34 % p = 0 → ρ 40 % p = 0 ∧ ρ 39 % p = (inputTape x (ρ 35 % p)).toNat := by
  simp only [acceptClause3, bigAnd, exList, evalForm, evalTerm,
    evalForm_callPrimes kB [41] (by decide),
    evalForm_callMods kB mods3 (by decide),
    evalForm_callInput x 43 44 (by decide) (by decide)]
  simp only [mods3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    envUpdate, Nat.reduceEqDiff, ↓reduceIte]
  constructor
  · intro h p h1 h2 hlt hp ht0
    rcases h p ⟨by omega, by omega, hlt, hp⟩ with ⟨v42, v43, v44, v45, ⟨m1, m2, m3, m4⟩, himp⟩
    have ⟨h45, h44⟩ := himp (by rw [m1.2.2, ht0])
    exact ⟨by rw [← m4.2.2, h45], by rw [← m3.2.2, h44, m2.2.2]⟩
  · intro h p ⟨h1, h2, hlt, hp⟩
    refine ⟨ρ 34 % p, ρ 35 % p, ρ 39 % p, ρ 40 % p,
      ⟨⟨hp.pos, hlt, rfl⟩, ⟨hp.pos, hlt, rfl⟩, ⟨hp.pos, hlt, rfl⟩, ⟨hp.pos, hlt, rfl⟩⟩,
      fun ht0 => h p (by omega) (by omega) hlt hp ht0⟩

/-- Exact semantics of `acceptClause4 M kB`. -/
private theorem evalForm_acceptClause4 (M : FR74Machine) (kB : Nat) (ρ : Nat → Nat) :
    evalForm (acceptClause4 M kB) ρ ↔
      ∀ t, t < ρ 33 →
        ∃ pt0 pt10 pth0 pt1h0 pth1 pt1h1,
          ρ 31 ≤ pt0 ∧ pt0 ≤ ρ 32 ∧ pt0 < pow22 kB ∧ Nat.Prime pt0 ∧
          ρ 31 ≤ pt10 ∧ pt10 ≤ ρ 32 ∧ pt10 < pow22 kB ∧ Nat.Prime pt10 ∧
          ρ 31 ≤ pth0 ∧ pth0 ≤ ρ 32 ∧ pth0 < pow22 kB ∧ Nat.Prime pth0 ∧
          ρ 31 ≤ pt1h0 ∧ pt1h0 ≤ ρ 32 ∧ pt1h0 < pow22 kB ∧ Nat.Prime pt1h0 ∧
          ρ 31 ≤ pth1 ∧ pth1 ≤ ρ 32 ∧ pth1 < pow22 kB ∧ Nat.Prime pth1 ∧
          ρ 31 ≤ pt1h1 ∧ pt1h1 ≤ ρ 32 ∧ pt1h1 < pow22 kB ∧ Nat.Prime pt1h1 ∧
          ρ 34 % pt0 = t ∧ ρ 35 % pt0 = 0 ∧
          ρ 34 % pt10 = t + 1 ∧ ρ 35 % pt10 = 0 ∧
          ρ 34 % pth0 = t ∧ ρ 35 % pth0 = ρ 37 % pt0 ∧
          ρ 34 % pt1h0 = t + 1 ∧ ρ 35 % pt1h0 = ρ 37 % pt0 ∧
          ρ 34 % pth1 = t ∧ ρ 35 % pth1 = ρ 38 % pt0 ∧
          ρ 34 % pt1h1 = t + 1 ∧ ρ 35 % pt1h1 = ρ 38 % pt0 ∧
          ∃ tr ∈ M.transitions,
            ρ 36 % pt0 = tr.src ∧ ρ 36 % pt10 = tr.dst ∧
            ρ 39 % pth0 = tr.read0.toNat ∧ ρ 40 % pth1 = tr.read1.toNat ∧
            ρ 39 % pt1h0 = tr.write0.toNat ∧ ρ 37 % pt10 = moveHead (ρ 37 % pt0) tr.dir0 ∧
            ρ 40 % pt1h1 = tr.write1.toNat ∧ ρ 38 % pt10 = moveHead (ρ 38 % pt0) tr.dir1 := by
  simp only [acceptClause4, bigAnd, exList, evalForm, evalTerm,
    evalForm_callPrimes kB [44, 45, 46, 47, 48, 49] (by decide),
    evalForm_callMods kB mods4 (by decide),
    evalForm_transListForm]
  simp only [mods4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    envUpdate, Nat.reduceEqDiff, ↓reduceIte]
  constructor
  · intro h t ht
    rcases h t ht with ⟨t1, vz, pt0, pt10, pth0, pt1h0, pth1, pt1h1,
      vq, vq', vr0, vr1, vw0, vh0, vh0', vw1, vh1, vh1',
      rfl, rfl, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12,
      ⟨⟨p1lt, p1⟩, ⟨p2lt, p2⟩, ⟨p3lt, p3⟩, ⟨p4lt, p4⟩, ⟨p5lt, p5⟩, ⟨p6lt, p6⟩⟩,
      ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13,
       m14, m15, m16, m17, m18, m19, m20, m21, m22⟩,
      tr, htrm, h20, h21, h22, h23, h24, h26, h27, h29⟩
    refine ⟨pt0, pt10, pth0, pt1h0, pth1, pt1h1,
      by omega, by omega, p1lt, p1, by omega, by omega, p2lt, p2,
      by omega, by omega, p3lt, p3, by omega, by omega, p4lt, p4,
      by omega, by omega, p5lt, p5, by omega, by omega, p6lt, p6,
      m1.2.2.symm, m2.2.2.symm, m6.2.2.symm, m7.2.2.symm,
      m11.2.2.symm, by rw [← m12.2.2, m4.2.2],
      m14.2.2.symm, by rw [← m15.2.2, m4.2.2],
      m17.2.2.symm, by rw [← m18.2.2, m5.2.2],
      m20.2.2.symm, by rw [← m21.2.2, m5.2.2],
      tr, htrm,
      by rw [← m3.2.2, h20], by rw [← m8.2.2, h21],
      by rw [← m13.2.2, h22], by rw [← m19.2.2, h23],
      by rw [← m16.2.2, h24], by rw [← m9.2.2, h26, m4.2.2],
      by rw [← m22.2.2, h27], by rw [← m10.2.2, h29, m5.2.2]⟩
  · intro h t ht
    rcases h t ht with ⟨pt0, pt10, pth0, pt1h0, pth1, pt1h1,
      b1, b2, p1lt, p1, b3, b4, p2lt, p2, b5, b6, p3lt, p3,
      b7, b8, p4lt, p4, b9, b10, p5lt, p5, b11, b12, p6lt, p6,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
      tr, htrm, h20, h21, h22, h23, h24, h26, h27, h29⟩
    exact ⟨t + 1, 0, pt0, pt10, pth0, pt1h0, pth1, pt1h1,
      ρ 36 % pt0, ρ 36 % pt10, ρ 39 % pth0, ρ 40 % pth1,
      ρ 39 % pt1h0, ρ 37 % pt0, ρ 37 % pt10, ρ 40 % pt1h1, ρ 38 % pt0, ρ 38 % pt10,
      rfl, rfl, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega,
      ⟨⟨p1lt, p1⟩, ⟨p2lt, p2⟩, ⟨p3lt, p3⟩, ⟨p4lt, p4⟩, ⟨p5lt, p5⟩, ⟨p6lt, p6⟩⟩,
      ⟨⟨p1.pos, p1lt, c1.symm⟩, ⟨p1.pos, p1lt, c2.symm⟩,
       ⟨p1.pos, p1lt, rfl⟩, ⟨p1.pos, p1lt, rfl⟩, ⟨p1.pos, p1lt, rfl⟩,
       ⟨p2.pos, p2lt, c3.symm⟩, ⟨p2.pos, p2lt, c4.symm⟩,
       ⟨p2.pos, p2lt, rfl⟩, ⟨p2.pos, p2lt, rfl⟩, ⟨p2.pos, p2lt, rfl⟩,
       ⟨p3.pos, p3lt, c5.symm⟩, ⟨p3.pos, p3lt, c6.symm⟩, ⟨p3.pos, p3lt, rfl⟩,
       ⟨p4.pos, p4lt, c7.symm⟩, ⟨p4.pos, p4lt, c8.symm⟩, ⟨p4.pos, p4lt, rfl⟩,
       ⟨p5.pos, p5lt, c9.symm⟩, ⟨p5.pos, p5lt, c10.symm⟩, ⟨p5.pos, p5lt, rfl⟩,
       ⟨p6.pos, p6lt, c11.symm⟩, ⟨p6.pos, p6lt, c12.symm⟩, ⟨p6.pos, p6lt, rfl⟩⟩,
      tr, htrm, h20, h21, h22, h23, h24, h26, h27, h29⟩

/-- Exact semantics of `acceptClause5 kB`. -/
private theorem evalForm_acceptClause5 (kB : Nat) (ρ : Nat → Nat) :
    evalForm (acceptClause5 kB) ρ ↔
      ∀ t s, t < ρ 33 → s < ρ 30 →
        ∃ pt0 pts pt1s,
          ρ 31 ≤ pt0 ∧ pt0 ≤ ρ 32 ∧ pt0 < pow22 kB ∧ Nat.Prime pt0 ∧
          ρ 31 ≤ pts ∧ pts ≤ ρ 32 ∧ pts < pow22 kB ∧ Nat.Prime pts ∧
          ρ 31 ≤ pt1s ∧ pt1s ≤ ρ 32 ∧ pt1s < pow22 kB ∧ Nat.Prime pt1s ∧
          ρ 34 % pt0 = t ∧ ρ 35 % pt0 = 0 ∧
          ρ 34 % pts = t ∧ ρ 35 % pts = s ∧
          ρ 34 % pt1s = t + 1 ∧ ρ 35 % pt1s = s ∧
          (s ≠ ρ 37 % pt0 → ρ 39 % pt1s = ρ 39 % pts) ∧
          (s ≠ ρ 38 % pt0 → ρ 40 % pt1s = ρ 40 % pts) := by
  simp only [acceptClause5, allList, bigAnd, exList, evalForm, evalTerm,
    evalForm_callPrimes kB [45, 46, 47] (by decide),
    evalForm_callMods kB mods5 (by decide)]
  simp only [mods5, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    envUpdate, Nat.reduceEqDiff, ↓reduceIte]
  constructor
  · intro h t s ht hs
    rcases h t s ⟨ht, hs⟩ with ⟨t1, vz, pt0, pts, pt1s, h0, h1, a0, b0, a1, b1,
      rfl, rfl, c1, c2, c3, c4, c5, c6, ⟨⟨p1lt, p1⟩, ⟨p2lt, p2⟩, ⟨p3lt, p3⟩⟩,
      ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12⟩, hf0, hf1⟩
    exact ⟨pt0, pts, pt1s, by omega, by omega, p1lt, p1, by omega, by omega, p2lt, p2,
      by omega, by omega, p3lt, p3, m1.2.2.symm, m2.2.2.symm, m5.2.2.symm, m6.2.2.symm,
      m9.2.2.symm, m10.2.2.symm,
      fun hne => by rw [← m11.2.2, ← m7.2.2]; exact hf0 (by rw [m3.2.2]; exact hne),
      fun hne => by rw [← m12.2.2, ← m8.2.2]; exact hf1 (by rw [m4.2.2]; exact hne)⟩
  · intro h t s ⟨ht, hs⟩
    rcases h t s ht hs with ⟨pt0, pts, pt1s, c1, c2, p1lt, p1, c3, c4, p2lt, p2,
      c5, c6, p3lt, p3, d1, d2, d3, d4, d5, d6, hf0, hf1⟩
    exact ⟨t + 1, 0, pt0, pts, pt1s, ρ 37 % pt0, ρ 38 % pt0,
      ρ 39 % pts, ρ 39 % pt1s, ρ 40 % pts, ρ 40 % pt1s,
      rfl, rfl, by omega, by omega, by omega, by omega, by omega, by omega,
      ⟨⟨p1lt, p1⟩, ⟨p2lt, p2⟩, ⟨p3lt, p3⟩⟩,
      ⟨⟨p1.pos, p1lt, d1.symm⟩, ⟨p1.pos, p1lt, d2.symm⟩,
       ⟨p1.pos, p1lt, rfl⟩, ⟨p1.pos, p1lt, rfl⟩,
       ⟨p2.pos, p2lt, d3.symm⟩, ⟨p2.pos, p2lt, d4.symm⟩,
       ⟨p2.pos, p2lt, rfl⟩, ⟨p2.pos, p2lt, rfl⟩,
       ⟨p3.pos, p3lt, d5.symm⟩, ⟨p3.pos, p3lt, d6.symm⟩,
       ⟨p3.pos, p3lt, rfl⟩, ⟨p3.pos, p3lt, rfl⟩⟩, hf0, hf1⟩

private theorem freeVars_exList (vs : List Nat) (φ : PreForm) :
    ∀ v, v ∈ freeVars (exList vs φ) ↔ v ∈ freeVars φ ∧ v ∉ vs := by
  induction vs with
  | nil => simp [exList]
  | cons u us ih =>
    intro v
    simp only [exList, freeVars, Finset.mem_erase, List.mem_cons, not_or, ih]
    tauto

private theorem freeVars_allList (vs : List Nat) (φ : PreForm) :
    ∀ v, v ∈ freeVars (allList vs φ) ↔ v ∈ freeVars φ ∧ v ∉ vs := by
  induction vs with
  | nil => simp [allList]
  | cons u us ih =>
    intro v
    simp only [allList, freeVars, Finset.mem_erase, List.mem_cons, not_or, ih]
    tauto

private theorem freeVars_bigAnd (fs : List PreForm) :
    ∀ v, v ∈ freeVars (bigAnd fs) ↔ ∃ φ ∈ fs, v ∈ freeVars φ := by
  induction fs with
  | nil => simp [bigAnd, formTrue, freeVars, termVars]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [bigAnd]
    | cons ψ tail =>
      intro v
      simp only [bigAnd, freeVars, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨χ, hmem, hv⟩)
        · exact ⟨φ, Or.inl rfl, h⟩
        · exact ⟨χ, Or.inr hmem, hv⟩
      · rintro ⟨χ, rfl | hmem, hv⟩
        · exact Or.inl hv
        · exact Or.inr ⟨χ, hmem, hv⟩

private theorem freeVars_bigOr (fs : List PreForm) :
    ∀ v, v ∈ freeVars (bigOr fs) ↔ ∃ φ ∈ fs, v ∈ freeVars φ := by
  induction fs with
  | nil => simp [bigOr, formFalse, freeVars, termVars]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [bigOr]
    | cons ψ tail =>
      intro v
      simp only [bigOr, freeVars, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨χ, hmem, hv⟩)
        · exact ⟨φ, Or.inl rfl, h⟩
        · exact ⟨χ, Or.inr hmem, hv⟩
      · rintro ⟨χ, rfl | hmem, hv⟩
        · exact Or.inl hv
        · exact Or.inr ⟨χ, hmem, hv⟩

private theorem freeVars_powMultForm (k : Nat) :
    freeVars (powMultForm k) ⊆ {0, 1, 2, 3} := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hbody : freeVars powMultStepBody ⊆ {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} := by
      decide
    have hguards : freeVars (bigOr powMultStepGuards) ⊆
        {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} := by
      decide
    intro v hv
    rw [powMultForm, powMultStepWrap, freeVars_exList] at hv
    rcases hv with ⟨hv, hnot⟩
    simp only [freeVars, Finset.mem_union, reuseTuple, freeVars_allList] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    rcases hv with hb | ⟨hg | hr, hnot4⟩
    · have := hbody hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      omega
    · have := hguards hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      omega
    · have := ih hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot4
      omega

private theorem freeVars_pow22Form (k : Nat) :
    freeVars (pow22Form k) ⊆ {0} := by
  have hc : freeVars (bigAnd [.eq (.var 1) .zero, .eq (.var 2) .zero, .eq (.var 3) .zero]) ⊆
      {1, 2, 3} := by decide
  intro v hv
  rw [pow22Form, freeVars_exList] at hv
  rcases hv with ⟨hv, hnot⟩
  simp only [freeVars, Finset.mem_union] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
  rcases hv with h1 | h2
  · have := hc h1; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
  · have := freeVars_powMultForm k h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    omega

private theorem freeVars_modSmallForm (k : Nat) :
    freeVars (modSmallForm k) ⊆ {0, 1, 2} := by
  have hc1 : freeVars (bigAnd [.eq (.var 4) (.var 0), .eq (.var 5) (.var 1),
      .eq (.var 6) (.var 2), .lt .zero (.var 5), .lt (.var 6) (.var 5),
      .eq (.var 4) (.add (.var 9) (.var 6))]) ⊆ {0, 1, 2, 4, 5, 6, 9} := by decide
  have hc2 : freeVars (bigAnd [.eq (.var 0) (.var 8), .eq (.var 1) (.var 5),
      .eq (.var 2) (.var 7), .eq (.var 3) (.var 9)]) ⊆ {0, 1, 2, 3, 5, 7, 8, 9} := by decide
  intro v hv
  rw [modSmallForm, freeVars_exList] at hv
  rcases hv with ⟨hv, hnot⟩
  simp only [freeVars, Finset.mem_union, freeVars_allList] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
  rcases hv with h1 | ⟨h2 | h3, hnot4⟩
  · have := hc1 h1; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; omega
  · have := hc2 h2; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot4; omega
  · have := freeVars_powMultForm k h3; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot4; omega

private theorem freeVars_dividesSmallForm (k : Nat) :
    freeVars (dividesSmallForm k) ⊆ {0, 1} := by
  have hc1 : freeVars (bigAnd [.eq (.var 4) (.var 0), .eq (.var 5) (.var 1),
      .lt .zero (.var 4)]) ⊆ {0, 1, 4, 5} := by decide
  have hc2 : freeVars (bigAnd [.eq (.var 0) (.var 7), .eq (.var 1) (.var 4),
      .eq (.var 2) (.var 6), .eq (.var 3) (.var 5)]) ⊆ {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  intro v hv
  rw [dividesSmallForm, freeVars_exList] at hv
  rcases hv with ⟨hv, hnot⟩
  simp only [freeVars, Finset.mem_union, freeVars_allList] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
  rcases hv with h1 | ⟨h2 | h3, hnot4⟩
  · have := hc1 h1; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; omega
  · have := hc2 h2; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot4; omega
  · have := freeVars_powMultForm k h3; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot4; omega

private theorem freeVars_isPrimeForm (k : Nat) :
    freeVars (isPrimeForm k) ⊆ {0} := by
  have hc1 : freeVars (bigAnd [.eq (.var 0) (.var 5), .eq (.var 1) (.var 4),
      .eq (.var 2) .zero, .eq (.var 3) .zero]) ⊆ {0, 1, 2, 3, 4, 5} := by decide
  intro v hv
  simp only [isPrimeForm, freeVars, Finset.mem_union, Finset.mem_erase,
    freeVars_exList, freeVars_allList, termVars, Finset.mem_singleton,
    Finset.notMem_empty, or_false, false_or, List.mem_cons, List.not_mem_nil, not_or] at hv
  simp only [Finset.mem_singleton]
  rcases hv with (rfl | ⟨(rfl | rfl) | ⟨h1 | h2, hnot4⟩, hnot45⟩) |
    ⟨hv4, (rfl | rfl) | ⟨hv5, (rfl | rfl | rfl) | ⟨((rfl | rfl) | (rfl | rfl)) | h3, hnot01⟩⟩⟩
  all_goals try omega
  · have := hc1 h1; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
  · have := freeVars_powMultForm k h2; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    omega
  · have := freeVars_dividesSmallForm k h3
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega

private theorem freeVars_nextPrimeForm (k : Nat) :
    freeVars (nextPrimeForm k) ⊆ {0, 1} := by
  intro v hv
  simp only [nextPrimeForm, reuseVar2, freeVars, Finset.mem_union, Finset.mem_erase,
    freeVars_exList, termVars, Finset.mem_singleton, List.mem_cons, List.not_mem_nil,
    or_false, not_or] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hv with (rfl | rfl) |
    ⟨((rfl | rfl) | (rfl | rfl)) | ⟨hv0, ((rfl | rfl) | (rfl | rfl)) | hp⟩, hnot⟩ |
    ⟨((rfl | rfl) | (rfl | rfl)) | ⟨hv0, ((rfl | rfl) | (rfl | rfl)) | hp⟩, hnot⟩
  all_goals try omega
  · have := Finset.mem_singleton.mp (freeVars_isPrimeForm k hp); omega
  · have := Finset.mem_singleton.mp (freeVars_isPrimeForm k hp); omega

private theorem freeVars_inputMatchForm (x : List Bool) :
    freeVars (inputMatchForm x) ⊆ {0, 1} := by
  induction x with
  | nil => decide
  | cons b bs ih =>
    cases b <;>
    · intro v hv
      simp only [inputMatchForm, freeVars, termVars, termTwo, Finset.mem_union,
        Finset.mem_erase, Finset.mem_singleton, Finset.notMem_empty, or_false] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hv with (rfl | rfl) | ⟨hv2, (rfl | rfl) | ⟨hv0, (rfl | rfl) | hrec⟩⟩
      all_goals try omega
      have := ih hrec
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      omega

private theorem freeVars_eqVarConst (w n : Nat) :
    freeVars (eqVarConst w n) ⊆ {w} := by
  intro v hv
  simp only [Finset.mem_singleton]
  by_cases hw : w = 0
  · subst hw
    simp only [eqVarConst, ↓reduceIte, eqConst] at hv
    exact Finset.mem_singleton.mp (freeVars_eqConstBits (natToBits n) hv)
  · simp only [eqVarConst, hw, ↓reduceIte, freeVars, termVars, Finset.mem_erase,
      Finset.mem_union, Finset.mem_singleton, eqConst] at hv
    rcases hv with ⟨hv0, (rfl | rfl) | hrec⟩
    · exact absurd rfl hv0
    · rfl
    · exact absurd (Finset.mem_singleton.mp (freeVars_eqConstBits (natToBits n) hrec)) hv0

private theorem freeVars_transListForm (trs : List Trans) :
    ∀ v ∈ freeVars (transListForm trs), 20 ≤ v ∧ v ≤ 29 := by
  have hsym : ∀ u s v, v ∈ freeVars (symEqForm u s) → v = u := by
    intro u s v hv
    cases s <;> (simp only [symEqForm, freeVars, termVars, termTwo, Finset.mem_union,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at hv; exact hv)
  have hdir : ∀ u w d v, v ∈ freeVars (dirMoveForm u w d) → v = u ∨ v = w := by
    intro u w d v hv
    cases d <;> (simp only [dirMoveForm, freeVars, termVars, Finset.mem_union,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at hv; tauto)
  induction trs with
  | nil => simp [transListForm, formFalse, freeVars, termVars]
  | cons tr rest ih =>
    intro v hv
    simp only [transListForm, transRuleForm, freeVars, Finset.mem_union] at hv
    rcases hv with (h20 | h21 | h22 | h23 | h24 | h25 | h27 | h28) | hrest
    · have := Finset.mem_singleton.mp (freeVars_eqVarConst 20 tr.src h20); omega
    · have := Finset.mem_singleton.mp (freeVars_eqVarConst 21 tr.dst h21); omega
    · have := hsym 22 tr.read0 v h22; omega
    · have := hsym 23 tr.read1 v h23; omega
    · have := hsym 24 tr.write0 v h24; omega
    · have := hdir 25 26 tr.dir0 v h25; omega
    · have := hsym 27 tr.write1 v h27; omega
    · have := hdir 28 29 tr.dir1 v h28; omega
    · exact ih v hrest

private theorem freeVars_callMods (kB : Nat) (triples : List (Nat × Nat × Nat)) :
    ∀ v ∈ freeVars (callMods kB triples),
      ∃ t ∈ triples, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
  intro v hv
  simp only [callMods, reuseTuple, freeVars_allList, freeVars, Finset.mem_union,
    freeVars_bigOr, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
  rcases hv with ⟨⟨φ, hφ, hvφ⟩ | hmod, hnot⟩
  · rcases List.mem_map.mp hφ with ⟨t, ht, rfl⟩
    simp only [freeVars_bigAnd, List.mem_cons, List.not_mem_nil, or_false] at hvφ
    rcases hvφ with ⟨ψ, rfl | rfl | rfl, hvψ⟩ <;>
      (simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ;
       rcases hvψ with rfl | rfl; omega; exact ⟨t, ht, by tauto⟩)
  · have := freeVars_modSmallForm kB hmod
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega

private theorem freeVars_callPrimes (kB : Nat) (vs : List Nat) :
    ∀ v ∈ freeVars (callPrimes kB vs), v ∈ vs := by
  intro v hv
  simp only [callPrimes, reuseTuple, freeVars_allList, freeVars, Finset.mem_union,
    freeVars_bigOr, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with ⟨⟨φ, hφ, hvφ⟩ | hp, hnot⟩
  · rcases List.mem_map.mp hφ with ⟨u, hu, rfl⟩
    simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvφ
    rcases hvφ with rfl | rfl
    · exact absurd rfl hnot
    · exact hu
  · have := Finset.mem_singleton.mp (freeVars_isPrimeForm kB hp); omega

/-- Every sentence `encodeAccept M x k` is closed (has zero free variables). -/
theorem encodeAccept_closed (M : FR74Machine) (x : List Bool) (k : Nat) :
    IsClosed (encodeAccept M x k) := by
  unfold IsClosed
  ext v
  simp only [Finset.notMem_empty, iff_false]
  intro hv
  simp only [encodeAccept, freeVars_exList, freeVars_bigAnd, List.mem_cons,
    List.not_mem_nil, or_false] at hv
  rcases hv with ⟨⟨φ, hφ, hvφ⟩, hnot30⟩
  simp only [not_or] at hnot30
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · -- Clause 1
    simp only [acceptClause1, freeVars_bigAnd, List.mem_cons, List.not_mem_nil, or_false] at hvφ
    rcases hvφ with ⟨ψ, rfl | rfl | rfl | rfl | rfl | rfl, hvψ⟩
    · simp only [callPow22, freeVars, termVars, Finset.mem_erase, Finset.mem_union,
        Finset.mem_singleton] at hvψ
      rcases hvψ with ⟨hv0, (rfl | rfl) | hp⟩
      · omega
      · omega
      · have := Finset.mem_singleton.mp (freeVars_pow22Form k hp); omega
    · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
    · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
    · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
    · have := freeVars_callPrimes _ _ v hvψ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
    · rw [freeVars_exList] at hvψ
      rcases hvψ with ⟨hvψ, hnot41⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot41
      simp only [freeVars_bigAnd, List.mem_cons, List.not_mem_nil, or_false] at hvψ
      rcases hvψ with ⟨χ, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hvχ⟩
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton,
          Finset.notMem_empty, or_false] at hvχ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton,
          Finset.notMem_empty, or_false] at hvχ; omega
      · have := Finset.mem_singleton.mp (freeVars_eqVarConst 43 M.startState hvχ); omega
      · have := Finset.mem_singleton.mp (freeVars_eqVarConst 44 M.acceptState hvχ); omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton,
          Finset.notMem_empty, or_false] at hvχ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton,
          Finset.notMem_empty, or_false] at hvχ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvχ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvχ; omega
      · have := freeVars_callPrimes _ _ v hvχ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
      · rcases freeVars_callMods _ _ v hvχ with ⟨t, ht, hv'⟩
        have hlt : ∀ u ∈ mods1, (30 ≤ u.1 ∧ u.1 ≤ 47) ∧ (30 ≤ u.2.1 ∧ u.2.1 ≤ 47) ∧
            (30 ≤ u.2.2 ∧ u.2.2 ≤ 47) := by decide
        have := hlt t ht; omega
  · -- Clause 2
    simp only [acceptClause2, freeVars_allList, freeVars, Finset.mem_union] at hvφ
    rcases hvφ with ⟨hpre | hbody, hnot41⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot41
      simp only [freeVars_bigAnd, List.mem_cons, List.not_mem_nil, or_false] at hpre
      rcases hpre with ⟨ψ, rfl | rfl | rfl, hvψ⟩
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [callNextPrime, freeVars_allList, freeVars, termVars, Finset.mem_union,
          Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, not_or] at hvψ
        rcases hvψ with ⟨((rfl | rfl) | (rfl | rfl)) | hnp, hnot01⟩
        all_goals try omega
        have := freeVars_nextPrimeForm _ hnp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot41
      rw [freeVars_exList] at hbody
      rcases hbody with ⟨hbody, hnot43⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot43
      simp only [freeVars_bigAnd, List.mem_cons, List.not_mem_nil, or_false] at hbody
      rcases hbody with ⟨ψ, rfl | rfl | rfl | rfl | rfl, hvψ⟩
      · rcases freeVars_callMods _ _ v hvψ with ⟨t, ht, hv'⟩
        have hlt : ∀ u ∈ mods2, (30 ≤ u.1 ∧ u.1 ≤ 46) ∧ (30 ≤ u.2.1 ∧ u.2.1 ≤ 46) ∧
            (30 ≤ u.2.2 ∧ u.2.2 ≤ 46) := by decide
        have := hlt t ht; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton,
          Finset.notMem_empty, or_false] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton,
          Finset.notMem_empty, or_false] at hvψ; omega
  · -- Clause 3
    simp only [acceptClause3, freeVars, Finset.mem_erase, Finset.mem_union] at hvφ
    rcases hvφ with ⟨hv41, hpre | hbody⟩
    · simp only [freeVars_bigAnd, List.mem_cons, List.not_mem_nil, or_false] at hpre
      rcases hpre with ⟨ψ, rfl | rfl | rfl, hvψ⟩
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · have := freeVars_callPrimes _ _ v hvψ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
    · rw [freeVars_exList] at hbody
      rcases hbody with ⟨hbody, hnot42⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot42
      simp only [freeVars, Finset.mem_union] at hbody
      rcases hbody with hmods | hzero | h45 | hinp
      · rcases freeVars_callMods _ _ v hmods with ⟨t, ht, hv'⟩
        have hlt : ∀ u ∈ mods3, (30 ≤ u.1 ∧ u.1 ≤ 45) ∧ (30 ≤ u.2.1 ∧ u.2.1 ≤ 45) ∧
            (30 ≤ u.2.2 ∧ u.2.2 ≤ 45) := by decide
        have := hlt t ht; omega
      · simp only [termVars, Finset.mem_singleton, Finset.notMem_empty, or_false] at hzero; omega
      · simp only [termVars, Finset.mem_singleton, Finset.notMem_empty, or_false] at h45; omega
      · simp only [callInput, freeVars_allList, freeVars, termVars, Finset.mem_union,
          Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false, not_or] at hinp
        rcases hinp with ⟨((rfl | rfl) | (rfl | rfl)) | hi, hnot01⟩
        all_goals try omega
        have := freeVars_inputMatchForm x hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
  · -- Clause 4
    simp only [acceptClause4, freeVars, Finset.mem_erase, Finset.mem_union] at hvφ
    rcases hvφ with ⟨hv41, hpre | hbody⟩
    · simp only [termVars, Finset.mem_singleton] at hpre; omega
    · rw [freeVars_exList] at hbody
      rcases hbody with ⟨hbody, hnot42⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot42
      simp only [freeVars_bigAnd, List.mem_cons, List.not_mem_nil, or_false] at hbody
      rcases hbody with ⟨ψ, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl, hvψ⟩
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton,
          Finset.notMem_empty, or_false] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton,
          Finset.notMem_empty, or_false] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · have := freeVars_callPrimes _ _ v hvψ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
      · rcases freeVars_callMods _ _ v hvψ with ⟨t, ht, hv'⟩
        have hlt : ∀ u ∈ mods4, (20 ≤ u.1 ∧ u.1 ≤ 49) ∧ (20 ≤ u.2.1 ∧ u.2.1 ≤ 49) ∧
            (20 ≤ u.2.2 ∧ u.2.2 ≤ 49) := by decide
        have := hlt t ht; omega
      · have htr := freeVars_transListForm M.transitions v hvψ; omega
  · -- Clause 5
    simp only [acceptClause5, freeVars_allList, freeVars, Finset.mem_union] at hvφ
    rcases hvφ with ⟨hpre | hbody, hnot41⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot41
      simp only [termVars, Finset.mem_singleton] at hpre; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot41
      rw [freeVars_exList] at hbody
      rcases hbody with ⟨hbody, hnot43⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot43
      simp only [freeVars_bigAnd, List.mem_cons, List.not_mem_nil, or_false] at hbody
      rcases hbody with ⟨ψ, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hvψ⟩
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton,
          Finset.notMem_empty, or_false] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton,
          Finset.notMem_empty, or_false] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · have := freeVars_callPrimes _ _ v hvψ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
      · rcases freeVars_callMods _ _ v hvψ with ⟨t, ht, hv'⟩
        have hlt : ∀ u ∈ mods5, (30 ≤ u.1 ∧ u.1 ≤ 53) ∧ (30 ≤ u.2.1 ∧ u.2.1 ≤ 53) ∧
            (30 ≤ u.2.2 ∧ u.2.2 ≤ 53) := by decide
        have := hlt t ht; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega
      · simp only [freeVars, termVars, Finset.mem_union, Finset.mem_singleton] at hvψ; omega

/-- Decode a numeric code (`0 ↦ blank`, `1 ↦ bit0`, `2 ↦ bit1`) back to `Sym`. -/
def decodeSym : Nat → Sym
  | 1 => .bit0
  | 2 => .bit1
  | _ => .blank

/-- Left-inverse property `decodeSym s.toNat = s`. -/
theorem decodeSym_toNat (s : Sym) : decodeSym s.toNat = s := by
  cases s <;> rfl

/-- Extract the trace of configurations from a `Steps` derivation as a function `Nat → Cfg`. -/
private theorem steps_to_trace {M : FR74Machine} {t : Nat} {c₀ c_end : Cfg}
    (h : Steps M t c₀ c_end) :
    ∃ trace : Nat → Cfg, trace 0 = c₀ ∧ trace t = c_end ∧
      ∀ i < t, StepRel M (trace i) (trace (i + 1)) := by
  induction h with
  | zero c => exact ⟨fun _ => c, rfl, rfl, fun i hi => by omega⟩
  | @succ t' a b c hstep _ ih =>
    rcases ih with ⟨tr, h0, hend, hrel⟩
    refine ⟨fun i => match i with | 0 => a | j + 1 => tr j, rfl, hend, ?_⟩
    intro i hi
    cases i with
    | zero => simpa [h0] using hstep
    | succ j => exact hrel j (by omega)

/-- Build a `Steps` derivation from a step-by-step trace `Nat → Cfg`. -/
private theorem trace_to_steps {M : FR74Machine} (trace : Nat → Cfg) (t : Nat)
    (hrel : ∀ i < t, StepRel M (trace i) (trace (i + 1))) :
    Steps M t (trace 0) (trace t) := by
  induction t generalizing trace with
  | zero => exact Steps.zero _
  | succ t ih =>
    exact Steps.succ (hrel 0 (by omega))
      (ih (fun i => trace (i + 1)) (fun i hi => hrel (i + 1) (by omega)))

/-- Every reachable state in a trace starting from `initCfg M x` is at most `maxState M`. -/
private theorem trace_state_le_maxState {M : FR74Machine} {x : List Bool}
    {trace : Nat → Cfg} {t_acc : Nat}
    (h0 : trace 0 = initCfg M x)
    (hrel : ∀ i < t_acc, StepRel M (trace i) (trace (i + 1))) :
    ∀ i ≤ t_acc, (trace i).state ≤ maxState M := by
  intro i
  induction i with
  | zero => intro _; rw [h0]; exact startState_le_maxState M
  | succ i _ =>
    intro hi
    rcases hrel i (by omega) with ⟨tr, hmem, _, _, _, hdst, _, _, _, _⟩
    rw [hdst]
    exact (trans_states_le_maxState hmem).2

/-- Unconditional exact semantic correctness of the succinct linear-size reduction
`encodeAccept M x k`: holds in `(ℕ, +)` iff `M` accepts `x` in `< 2^{2^k}` steps. -/
theorem presburgerTruth_encodeAccept_iff (M : FR74Machine) (x : List Bool) (k : Nat) :
    PresburgerTruth (encodeAccept M x k) ↔ AcceptsInTime M x (pow22 k) := by
  let kB := k + machineTokens M + 3
  unfold PresburgerTruth encodeAccept
  simp only [exList, bigAnd, evalForm]
  constructor
  · rintro ⟨T, p₀, p_end, t_acc, H_t, H_s, H_q, H_h0, H_h1, H_t0, H_t1, h1, h2, h3, h4, h5⟩
    let ρ := envUpdate (envUpdate (envUpdate (envUpdate (envUpdate (envUpdate
      (envUpdate (envUpdate (envUpdate (envUpdate (envUpdate (fun _ => 0)
        30 T) 31 p₀) 32 p_end) 33 t_acc) 34 H_t) 35 H_s)
        36 H_q) 37 H_h0) 38 H_h1) 39 H_t0) 40 H_t1
    have hC1 := (evalForm_acceptClause1 M k kB ρ).mp h1
    have hC2 := (evalForm_acceptClause2 kB ρ).mp h2
    have hC3 := (evalForm_acceptClause3 x kB ρ).mp h3
    have hC4 := (evalForm_acceptClause4 M kB ρ).mp h4
    have hC5 := (evalForm_acceptClause5 kB ρ).mp h5
    simp only [ρ, envUpdate, Nat.reduceEqDiff, ↓reduceIte] at hC1 hC2 hC3 hC4 hC5
    rcases hC1 with ⟨hT_eq, _, hp0_le, htacc_lt, hp0ltB, hp0_pr, hpendltB, hpend_pr,
      hHt_p0, hHs_p0, hHt_pend, hHs_pend, hHq_p0, hHh0_p0, hHh1_p0,
      p_acc, hpacc_lo, hpacc_hi, _, hpacc_pr, hHt_pacc, hHs_pacc, hHq_pacc⟩
    have hTpos : 0 < T := hT_eq ▸ pow22_pos k
    have hgrid : ∀ t s, t < T → s < T →
        ∃! p, p₀ ≤ p ∧ p ≤ p_end ∧ Nat.Prime p ∧ H_t % p = t ∧ H_s % p = s :=
      prime_grid_counter_sound hTpos hp0_le hp0_pr hpend_pr ⟨hHt_p0, hHs_p0⟩ ⟨hHt_pend, hHs_pend⟩
        (fun p p' h1 hlt h2 hp hp' hgap =>
          hC2 p p' h1 hlt h2 (lt_of_le_of_lt h2 hpendltB) hp hp' hgap)
    let primeAt (t s : Nat) : Nat :=
      if h : t < T ∧ s < T then Classical.choose (hgrid t s h.1 h.2) else p₀
    have hprimeAt_spec : ∀ t s, t < T → s < T →
        p₀ ≤ primeAt t s ∧ primeAt t s ≤ p_end ∧ Nat.Prime (primeAt t s) ∧
        H_t % primeAt t s = t ∧ H_s % primeAt t s = s := by
      intro t s ht hs
      simp only [primeAt, ht, hs, and_self, ↓reduceDIte]
      exact (Classical.choose_spec (hgrid t s ht hs)).1
    have hprimeAt_uniq : ∀ t s p, t < T → s < T →
        p₀ ≤ p → p ≤ p_end → Nat.Prime p → H_t % p = t → H_s % p = s →
        p = primeAt t s := by
      intro t s p ht hs h1 h2 h3 h4 h5
      simp only [primeAt, ht, hs, and_self, ↓reduceDIte]
      exact (Classical.choose_spec (hgrid t s ht hs)).2 p ⟨h1, h2, h3, h4, h5⟩
    let cfg (t : Nat) : Cfg := {
      state := H_q % primeAt t 0
      head0 := H_h0 % primeAt t 0
      head1 := H_h1 % primeAt t 0
      tape0 := fun s => if s < T then decodeSym (H_t0 % primeAt t s) else inputTape x s
      tape1 := fun s => if s < T then decodeSym (H_t1 % primeAt t s) else .blank
    }
    have hp0_eq : p₀ = primeAt 0 0 :=
      hprimeAt_uniq 0 0 p₀ hTpos hTpos (le_refl _) hp0_le hp0_pr hHt_p0 hHs_p0
    have hcfg0 : cfg 0 = initCfg M x := by
      have hst : (cfg 0).state = M.startState := by simp [cfg, ← hp0_eq, hHq_p0]
      have hh0 : (cfg 0).head0 = 0 := by simp [cfg, ← hp0_eq, hHh0_p0]
      have hh1 : (cfg 0).head1 = 0 := by simp [cfg, ← hp0_eq, hHh1_p0]
      have ht0 : (cfg 0).tape0 = inputTape x := by
        funext s
        simp only [cfg]
        split_ifs with hs
        · have hps := hprimeAt_spec 0 s hTpos hs
          have hinit := hC3 (primeAt 0 s) hps.1 hps.2.1 (lt_of_le_of_lt hps.2.1 hpendltB)
            hps.2.2.1 hps.2.2.2.1
          rw [hinit.2, hps.2.2.2.2, decodeSym_toNat]
        · rfl
      have ht1 : (cfg 0).tape1 = fun _ => .blank := by
        funext s
        simp only [cfg]
        split_ifs with hs
        · have hps := hprimeAt_spec 0 s hTpos hs
          have hinit := hC3 (primeAt 0 s) hps.1 hps.2.1 (lt_of_le_of_lt hps.2.1 hpendltB)
            hps.2.2.1 hps.2.2.2.1
          rw [hinit.1]; rfl
        · rfl
      have hcfg0_eq : cfg 0 = Cfg.mk (cfg 0).state (cfg 0).head0 (cfg 0).head1
          (cfg 0).tape0 (cfg 0).tape1 := rfl
      rw [hcfg0_eq, hst, hh0, hh1, ht0, ht1]
      rfl
    -- Single clean step helper: whenever `t < t_acc` and heads are `< T`, `StepRel M (cfg t) (cfg (t+1))`
    have hstep_at : ∀ t, t < t_acc → (cfg t).head0 < T → (cfg t).head1 < T →
        StepRel M (cfg t) (cfg (t + 1)) := by
      intro t ht hh0lt hh1lt
      rcases hC4 t ht with ⟨pt0, pt10, pth0, pt1h0, pth1, pt1h1,
        b1, b2, _, p1, b3, b4, _, p2, b5, b6, _, p3, b7, b8, _, p4, b9, b10, _, p5, b11, b12, _, p6,
        c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12,
        tr, htrm, hsrc, hdst, hr0, hr1, hw0, hmh0, hw1, hmh1⟩
      have e1 : pt0 = primeAt t 0 := hprimeAt_uniq t 0 pt0 (by omega) hTpos b1 b2 p1 c1 c2
      have e2 : pt10 = primeAt (t + 1) 0 := hprimeAt_uniq (t + 1) 0 pt10 (by omega) hTpos b3 b4 p2 c3 c4
      have e3 : pth0 = primeAt t (cfg t).head0 :=
        hprimeAt_uniq t (cfg t).head0 pth0 (by omega) hh0lt b5 b6 p3 c5
          (by simp only [cfg]; rw [← e1]; exact c6)
      have e4 : pt1h0 = primeAt (t + 1) (cfg t).head0 :=
        hprimeAt_uniq (t + 1) (cfg t).head0 pt1h0 (by omega) hh0lt b7 b8 p4 c7
          (by simp only [cfg]; rw [← e1]; exact c8)
      have e5 : pth1 = primeAt t (cfg t).head1 :=
        hprimeAt_uniq t (cfg t).head1 pth1 (by omega) hh1lt b9 b10 p5 c9
          (by simp only [cfg]; rw [← e1]; exact c10)
      have e6 : pt1h1 = primeAt (t + 1) (cfg t).head1 :=
        hprimeAt_uniq (t + 1) (cfg t).head1 pt1h1 (by omega) hh1lt b11 b12 p6 c11
          (by simp only [cfg]; rw [← e1]; exact c12)
      refine ⟨tr, htrm, by simpa [cfg, e1] using hsrc,
        by simp [cfg, hh0lt, ← e3, hr0, decodeSym_toNat],
        by simp [cfg, hh1lt, ← e5, hr1, decodeSym_toNat],
        by simpa [cfg, e2] using hdst,
        by simpa [cfg, e1, e2] using hmh0,
        by simpa [cfg, e1, e2] using hmh1, ?_, ?_⟩
      · funext s
        simp only [cfg, tapeUpdate]
        by_cases hsh : s = H_h0 % primeAt t 0
        · subst hsh
          simp only [show H_h0 % primeAt t 0 < T from hh0lt, ↓reduceIte]
          change decodeSym (H_t0 % primeAt (t + 1) (cfg t).head0) = tr.write0
          rw [← e4, hw0, decodeSym_toNat]
        · simp only [hsh, ↓reduceIte]
          split_ifs with hs
          · rcases hC5 t s ht hs with ⟨q0, qs, q1s, d1, d2, _, q0p, d3, d4, _, qsp, d5, d6, _, q1sp,
              f1, f2, f3, f4, f5, f6, hf0, _⟩
            have g1 : q0 = primeAt t 0 := hprimeAt_uniq t 0 q0 (by omega) hTpos d1 d2 q0p f1 f2
            have g2 : qs = primeAt t s := hprimeAt_uniq t s qs (by omega) hs d3 d4 qsp f3 f4
            have g3 : q1s = primeAt (t + 1) s := hprimeAt_uniq (t + 1) s q1s (by omega) hs d5 d6 q1sp f5 f6
            rw [← g3, ← g2, hf0 (by rw [g1]; exact hsh)]
          · rfl
      · funext s
        simp only [cfg, tapeUpdate]
        by_cases hsh : s = H_h1 % primeAt t 0
        · subst hsh
          simp only [show H_h1 % primeAt t 0 < T from hh1lt, ↓reduceIte]
          change decodeSym (H_t1 % primeAt (t + 1) (cfg t).head1) = tr.write1
          rw [← e6, hw1, decodeSym_toNat]
        · simp only [hsh, ↓reduceIte]
          split_ifs with hs
          · rcases hC5 t s ht hs with ⟨q0, qs, q1s, d1, d2, _, q0p, d3, d4, _, qsp, d5, d6, _, q1sp,
              f1, f2, f3, f4, f5, f6, _, hf1⟩
            have g1 : q0 = primeAt t 0 := hprimeAt_uniq t 0 q0 (by omega) hTpos d1 d2 q0p f1 f2
            have g2 : qs = primeAt t s := hprimeAt_uniq t s qs (by omega) hs d3 d4 qsp f3 f4
            have g3 : q1s = primeAt (t + 1) s := hprimeAt_uniq (t + 1) s q1s (by omega) hs d5 d6 q1sp f5 f6
            rw [← g3, ← g2, hf1 (by rw [g1]; exact hsh)]
          · rfl
    have hheads : ∀ t ≤ t_acc, (cfg t).head0 ≤ t ∧ (cfg t).head1 ≤ t := by
      intro t
      induction t with
      | zero => intro _; rw [hcfg0]; simp [initCfg]
      | succ t ih =>
        intro htle
        have ⟨h0, h1⟩ := ih (by omega)
        have hrel := hstep_at t (by omega) (by omega) (by omega)
        rcases hrel with ⟨tr, _, _, _, _, _, hh0', hh1', _, _⟩
        exact ⟨by rw [hh0']; exact le_trans (moveHead_le_succ _ _) (by omega),
          by rw [hh1']; exact le_trans (moveHead_le_succ _ _) (by omega)⟩
    have hsteps : Steps M t_acc (initCfg M x) (cfg t_acc) := by
      rw [← hcfg0]
      exact trace_to_steps cfg t_acc (fun i hi =>
        hstep_at i hi (by have := (hheads i (by omega)).1; omega)
          (by have := (hheads i (by omega)).2; omega))
    have hpacc_eq : p_acc = primeAt t_acc 0 :=
      hprimeAt_uniq t_acc 0 p_acc htacc_lt hTpos hpacc_lo hpacc_hi hpacc_pr hHt_pacc hHs_pacc
    have hacc_st : (cfg t_acc).state = M.acceptState := by
      simp [cfg, ← hpacc_eq, hHq_pacc]
    exact ⟨t_acc, hT_eq ▸ htacc_lt, cfg t_acc, hsteps, hacc_st⟩
  · -- Completeness (←)
    rintro ⟨t_acc, htacc_lt, c_end, hsteps, hacc_st⟩
    rcases steps_to_trace hsteps with ⟨trace, htr0, htrend, hrel⟩
    let T := pow22 k
    let a := k + machineTokens M
    let M₀ := pow22 a
    let B := pow22 kB
    have hT_pos : 0 < T := pow22_pos k
    have hT_le_M0 : T ≤ M₀ := pow22_mono (by omega)
    have hmt_ge2 : 2 ≤ machineTokens M := by simp only [machineTokens]; omega
    have hM0_ge16 : 16 ≤ M₀ := by
      calc 16 = pow22 2 := by decide
        _ ≤ M₀ := pow22_mono (by omega)
    have hmaxSt_lt : maxState M < M₀ := by
      calc maxState M < 2 ^ machineTokens M := maxState_lt_two_pow_machineTokens M
        _ < pow22 (machineTokens M) := two_pow_lt_pow22 _
        _ ≤ M₀ := pow22_mono (by omega)
    have hsupply : T * T ≤ (primesBetween M₀ B).length := by
      rw [primesBetween_length]
      have h1 := prime_supply_between_pow22 a
      have hT2 : T * T ≤ M₀ ^ 2 := by rw [sq]; exact Nat.mul_le_mul hT_le_M0 hT_le_M0
      exact le_trans hT2 h1
    let ps := (primesBetween M₀ B).take (T * T)
    have hps_len : ps.length = T * T := by simp [ps, Nat.min_eq_left hsupply]
    have hps_sub : ∀ p ∈ ps, p ∈ primesBetween M₀ B := fun p hp => List.mem_of_mem_take hp
    have hps_cop : ps.Pairwise Nat.Coprime := (primesBetween_pairwise_coprime M₀ B).take
    have hps_pw_lt : ps.Pairwise (· < ·) := (primesBetween_pairwise_lt M₀ B).take
    have hps_gt : ∀ p ∈ ps, M₀ < p ∧ p < B ∧ Nat.Prime p :=
      fun p hp => mem_primesBetween.mp (hps_sub p hp)
    have hT2_pos : 0 < T * T := Nat.mul_pos hT_pos hT_pos
    let p₀ := ps[0]'(by omega)
    let p_end := ps[T * T - 1]'(by omega)
    let idxOf (p : Nat) : Nat := ps.idxOf p
    have hidxOf_get : ∀ j (hj : j < T * T), idxOf (ps[j]'(by omega)) = j := by
      intro j hj
      exact List.Nodup.idxOf_getElem (hps_pw_lt.imp (fun h => Nat.ne_of_lt h)) j (by omega)
    have hidxOf_lt : ∀ p ∈ ps, idxOf p < T * T := by
      intro p hp; rw [← hps_len]; exact List.idxOf_lt_length_of_mem hp
    have hstate_le : ∀ i ≤ t_acc, (trace i).state ≤ maxState M :=
      trace_state_le_maxState htr0 hrel
    have hhead_le : ∀ i ≤ t_acc, (trace i).head0 ≤ i ∧ (trace i).head1 ≤ i := by
      intro i hi
      have hst_i : Steps M i (initCfg M x) (trace i) := by
        rw [← htr0]; exact trace_to_steps trace i (fun j hj => hrel j (by omega))
      exact ⟨by simpa [initCfg] using hst_i.head0_le, by simpa [initCfg] using hst_i.head1_le⟩
    obtain ⟨H_t, hHt⟩ := crt_exists_of_pairwise_coprime ps hps_cop (fun p => idxOf p / T) (fun p hp => by
      have hq : idxOf p / T < T := Nat.div_lt_of_lt_mul (hidxOf_lt p hp)
      have hp' := (hps_gt p hp).1; omega)
    obtain ⟨H_s, hHs⟩ := crt_exists_of_pairwise_coprime ps hps_cop (fun p => idxOf p % T) (fun p hp => by
      have hr : idxOf p % T < T := Nat.mod_lt _ hT_pos
      have hp' := (hps_gt p hp).1; omega)
    obtain ⟨H_q, hHq⟩ := crt_exists_of_pairwise_coprime ps hps_cop
      (fun p => if idxOf p / T ≤ t_acc then (trace (idxOf p / T)).state else 0) (fun p hp => by
        have hp' := (hps_gt p hp).1; split_ifs with hle
        · have := hstate_le _ hle; omega
        · omega)
    obtain ⟨H_h0, hHh0⟩ := crt_exists_of_pairwise_coprime ps hps_cop
      (fun p => if idxOf p / T ≤ t_acc then (trace (idxOf p / T)).head0 else 0) (fun p hp => by
        have hp' := (hps_gt p hp).1; split_ifs with hle
        · have := (hhead_le _ hle).1; omega
        · omega)
    obtain ⟨H_h1, hHh1⟩ := crt_exists_of_pairwise_coprime ps hps_cop
      (fun p => if idxOf p / T ≤ t_acc then (trace (idxOf p / T)).head1 else 0) (fun p hp => by
        have hp' := (hps_gt p hp).1; split_ifs with hle
        · have := (hhead_le _ hle).2; omega
        · omega)
    obtain ⟨H_t0, hHt0⟩ := crt_exists_of_pairwise_coprime ps hps_cop
      (fun p => if idxOf p / T ≤ t_acc then ((trace (idxOf p / T)).tape0 (idxOf p % T)).toNat else 0)
      (fun p hp => by
        have hp' := (hps_gt p hp).1; split_ifs
        · have := Sym.toNat_lt_three ((trace (idxOf p / T)).tape0 (idxOf p % T)); omega
        · omega)
    obtain ⟨H_t1, hHt1⟩ := crt_exists_of_pairwise_coprime ps hps_cop
      (fun p => if idxOf p / T ≤ t_acc then ((trace (idxOf p / T)).tape1 (idxOf p % T)).toNat else 0)
      (fun p hp => by
        have hp' := (hps_gt p hp).1; split_ifs
        · have := Sym.toNat_lt_three ((trace (idxOf p / T)).tape1 (idxOf p % T)); omega
        · omega)
    have hprime_in_ps : ∀ p, p₀ ≤ p → p ≤ p_end → Nat.Prime p → p ∈ ps := by
      intro p h1 h2 hpr
      have hp0_gt : M₀ < p₀ := (hps_gt p₀ (List.getElem_mem _)).1
      have hpend_lt : p_end < B := (hps_gt p_end (List.getElem_mem _)).2.1
      have hmem_all : p ∈ primesBetween M₀ B :=
        mem_primesBetween.mpr ⟨lt_of_lt_of_le hp0_gt h1, lt_of_le_of_lt h2 hpend_lt, hpr⟩
      rcases List.mem_iff_getElem.mp hmem_all with ⟨j, hj, rfl⟩
      have hlt_all := primesBetween_pairwise_lt M₀ B
      have hj_lt : j < T * T := by
        by_contra hge
        have hlt := List.pairwise_iff_getElem.mp hlt_all (T * T - 1) j (by omega) hj (by omega)
        have hpend_eq : p_end = (primesBetween M₀ B)[T * T - 1]'(by omega) := by simp [p_end, ps]
        omega
      have heq : (primesBetween M₀ B)[j] = ps[j]'(by omega) := by simp [ps]
      rw [heq]; exact List.getElem_mem _
    have hcoord : ∀ t s, t < T → s < T →
        ∃ p, p₀ ≤ p ∧ p ≤ p_end ∧ p < B ∧ Nat.Prime p ∧
          H_t % p = t ∧ H_s % p = s ∧
          (t ≤ t_acc →
            H_q % p = (trace t).state ∧ H_h0 % p = (trace t).head0 ∧
            H_h1 % p = (trace t).head1 ∧
            H_t0 % p = ((trace t).tape0 s).toNat ∧ H_t1 % p = ((trace t).tape1 s).toNat) := by
      intro t s ht hs
      have hj : t * T + s < T * T := by
        have h1 : (t + 1) * T ≤ T * T := Nat.mul_le_mul_right T ht
        have h2 : (t + 1) * T = t * T + T := by ring
        omega
      let p := ps[t * T + s]'(by omega)
      have hmem : p ∈ ps := List.getElem_mem _
      have hgt := hps_gt p hmem
      have hi : idxOf p = t * T + s := hidxOf_get (t * T + s) hj
      have hdiv : idxOf p / T = t := by
        rw [hi, Nat.mul_comm t T, Nat.mul_add_div hT_pos, Nat.div_eq_of_lt hs, add_zero]
      have hmod : idxOf p % T = s := by
        rw [hi, Nat.mul_comm t T, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
      have hp0_le_p : p₀ ≤ p := by
        by_cases h0 : t * T + s = 0
        · simp [p, p₀, h0]
        · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp hps_pw_lt 0 (t * T + s)
            (by omega) (by omega) (by omega))
      have hp_le_pend : p ≤ p_end := by
        by_cases hl : t * T + s = T * T - 1
        · simp [p, p_end, hl]
        · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp hps_pw_lt (t * T + s) (T * T - 1)
            (by omega) (by omega) (by omega))
      refine ⟨p, hp0_le_p, hp_le_pend, hgt.2.1, hgt.2.2, by rw [hHt p hmem, hdiv],
        by rw [hHs p hmem, hmod], fun htle => ?_⟩
      exact ⟨by rw [hHq p hmem, hdiv]; simp [htle],
        by rw [hHh0 p hmem, hdiv]; simp [htle],
        by rw [hHh1 p hmem, hdiv]; simp [htle],
        by rw [hHt0 p hmem, hdiv, hmod]; simp [htle],
        by rw [hHt1 p hmem, hdiv, hmod]; simp [htle]⟩
    refine ⟨T, p₀, p_end, t_acc, H_t, H_s, H_q, H_h0, H_h1, H_t0, H_t1, ?_, ?_, ?_, ?_, ?_⟩
    · -- Clause 1
      rw [evalForm_acceptClause1]
      simp only [envUpdate, Nat.reduceEqDiff, ↓reduceIte]
      have hp0_mem : p₀ ∈ ps := List.getElem_mem _
      have hpend_mem : p_end ∈ ps := List.getElem_mem _
      have hp0_gt := hps_gt p₀ hp0_mem
      have hpend_gt := hps_gt p_end hpend_mem
      have hi0 : idxOf p₀ = 0 := hidxOf_get 0 hT2_pos
      have hil : idxOf p_end = T * T - 1 := hidxOf_get (T * T - 1) (by omega)
      have hdiv_l : (T * T - 1) / T = T - 1 := by
        have h1 : T * T - 1 = T * (T - 1) + (T - 1) := by
          have : T * (T - 1) + T = T * (T - 1 + 1) := by ring
          rw [Nat.sub_add_cancel hT_pos] at this; omega
        rw [h1, Nat.mul_add_div hT_pos, Nat.div_eq_of_lt (by omega : T - 1 < T), add_zero]
      have hmod_l : (T * T - 1) % T = T - 1 := by
        have h1 : T * T - 1 = T * (T - 1) + (T - 1) := by
          have : T * (T - 1) + T = T * (T - 1 + 1) := by ring
          rw [Nat.sub_add_cancel hT_pos] at this; omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : T - 1 < T)]
      have hp0_le_pend : p₀ ≤ p_end := by
        by_cases h1 : T * T - 1 = 0
        · simp [p₀, p_end, h1]
        · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp hps_pw_lt 0 (T * T - 1)
            (by omega) (by omega) (by omega))
      obtain ⟨p_acc, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := hcoord t_acc 0 htacc_lt hT_pos
      refine ⟨rfl, by omega, hp0_le_pend, htacc_lt, hp0_gt.2.1, hp0_gt.2.2,
        hpend_gt.2.1, hpend_gt.2.2,
        by rw [hHt _ hp0_mem, hi0]; simp,
        by rw [hHs _ hp0_mem, hi0]; simp,
        by rw [hHt _ hpend_mem, hil, hdiv_l],
        by rw [hHs _ hpend_mem, hil, hmod_l],
        by rw [hHq _ hp0_mem, hi0]; simp [htr0, initCfg],
        by rw [hHh0 _ hp0_mem, hi0]; simp [htr0, initCfg],
        by rw [hHh1 _ hp0_mem, hi0]; simp [htr0, initCfg],
        p_acc, ha1, ha2, ha3, ha4, ha5, ha6, ?_⟩
      have := (ha7 (le_refl _)).1
      rw [htrend, hacc_st] at this; exact this
    · -- Clause 2
      rw [evalForm_acceptClause2]
      simp only [envUpdate, Nat.reduceEqDiff, ↓reduceIte]
      intro p p' h1 hlt h2 hltB hp hp' hgap
      have hpmem : p ∈ ps := hprime_in_ps p h1 (le_trans (Nat.le_of_lt hlt) h2) hp
      have hp'mem : p' ∈ ps := hprime_in_ps p' (le_trans h1 (Nat.le_of_lt hlt)) h2 hp'
      rcases List.mem_iff_getElem.mp hpmem with ⟨j, hj, rfl⟩
      rcases List.mem_iff_getElem.mp hp'mem with ⟨j', hj', rfl⟩
      have hj_eq : j' = j + 1 := by
        have hlt_jj' : j < j' := by
          by_contra hle
          rcases eq_or_lt_of_le (by omega : j' ≤ j) with rfl | hlt'
          · omega
          · have := List.pairwise_iff_getElem.mp hps_pw_lt j' j hj' hj hlt'; omega
        by_contra hne
        have hj1_lt : j + 1 < ps.length := by omega
        have h1' : ps[j] < ps[j + 1] :=
          List.pairwise_iff_getElem.mp hps_pw_lt j (j + 1) hj hj1_lt (by omega)
        have h2' : ps[j + 1] < ps[j'] :=
          List.pairwise_iff_getElem.mp hps_pw_lt (j + 1) j' hj1_lt hj' (by omega)
        exact hgap ps[j + 1] h1' h2' (hps_gt _ (List.getElem_mem hj1_lt)).2.2
      subst hj_eq
      have hi1 : idxOf ps[j] = j := hidxOf_get j (by omega)
      have hi2 : idxOf ps[j + 1] = j + 1 := hidxOf_get (j + 1) (by omega)
      rw [hHt _ hpmem, hHs _ hpmem, hHt _ hp'mem, hHs _ hp'mem, hi1, hi2]
      refine ⟨Nat.div_lt_of_lt_mul (by omega), Nat.mod_lt _ hT_pos, fun hw => ?_, fun hw => ?_⟩
      · have hdm := Nat.div_add_mod j T
        have heq : j + 1 = T * (j / T) + (j % T + 1) := by omega
        exact ⟨by rw [heq, Nat.mul_add_div hT_pos, Nat.div_eq_of_lt hw, add_zero],
          by rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]⟩
      · have hdm := Nat.div_add_mod j T
        have heq : j + 1 = T * (j / T + 1) := by
          calc j + 1 = T * (j / T) + (j % T + 1) := by omega
            _ = T * (j / T) + T := by rw [hw]
            _ = T * (j / T + 1) := by ring
        exact ⟨by rw [heq, Nat.mul_div_right _ hT_pos], by rw [heq, Nat.mul_mod_right]⟩
    · -- Clause 3
      rw [evalForm_acceptClause3]
      simp only [envUpdate, Nat.reduceEqDiff, ↓reduceIte]
      intro p h1 h2 _ hp ht0
      have hpmem : p ∈ ps := hprime_in_ps p h1 h2 hp
      have hdiv0 : idxOf p / T = 0 := by rw [← hHt p hpmem, ht0]
      exact ⟨by rw [hHt1 p hpmem, hdiv0]; simp [htr0, initCfg, Sym.toNat],
        by rw [hHt0 p hpmem, hHs p hpmem, hdiv0]; simp [htr0, initCfg]⟩
    · -- Clause 4
      rw [evalForm_acceptClause4]
      simp only [envUpdate, Nat.reduceEqDiff, ↓reduceIte]
      intro t ht
      have ht_lt : t < T := lt_trans ht htacc_lt
      have ht1_lt : t + 1 < T := by omega
      have hh0_lt : (trace t).head0 < T := lt_of_le_of_lt (hhead_le t (by omega)).1 ht_lt
      have hh1_lt : (trace t).head1 < T := lt_of_le_of_lt (hhead_le t (by omega)).2 ht_lt
      obtain ⟨pt0, a1, a2, a3, a4, a5, a6, a7⟩ := hcoord t 0 ht_lt hT_pos
      obtain ⟨pt10, b1, b2, b3, b4, b5, b6, b7⟩ := hcoord (t + 1) 0 ht1_lt hT_pos
      obtain ⟨pth0, c1, c2, c3, c4, c5, c6, c7⟩ := hcoord t (trace t).head0 ht_lt hh0_lt
      obtain ⟨pt1h0, d1, d2, d3, d4, d5, d6, d7⟩ := hcoord (t + 1) (trace t).head0 ht1_lt hh0_lt
      obtain ⟨pth1, e1, e2, e3, e4, e5, e6, e7⟩ := hcoord t (trace t).head1 ht_lt hh1_lt
      obtain ⟨pt1h1, f1, f2, f3, f4, f5, f6, f7⟩ := hcoord (t + 1) (trace t).head1 ht1_lt hh1_lt
      have ha := a7 (by omega)
      have hb := b7 (by omega)
      have hc := c7 (by omega)
      have hd := d7 (by omega)
      have he := e7 (by omega)
      have hf := f7 (by omega)
      rcases hrel t ht with ⟨tr, htrm, hsrc, hr0, hr1, hdst, hmh0, hmh1, hup0, hup1⟩
      refine ⟨pt0, pt10, pth0, pt1h0, pth1, pt1h1,
        a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4,
        d1, d2, d3, d4, e1, e2, e3, e4, f1, f2, f3, f4,
        a5, a6, b5, b6, c5, by rw [c6, ha.2.1], d5, by rw [d6, ha.2.1],
        e5, by rw [e6, ha.2.2.1], f5, by rw [f6, ha.2.2.1],
        tr, htrm, by rw [ha.1, hsrc], by rw [hb.1, hdst],
        by rw [hc.2.2.2.1, hr0], by rw [he.2.2.2.2, hr1],
        by rw [hd.2.2.2.1, hup0]; simp [tapeUpdate],
        by rw [hb.2.1, ha.2.1, hmh0],
        by rw [hf.2.2.2.2, hup1]; simp [tapeUpdate],
        by rw [hb.2.2.1, ha.2.2.1, hmh1]⟩
    · -- Clause 5
      rw [evalForm_acceptClause5]
      simp only [envUpdate, Nat.reduceEqDiff, ↓reduceIte]
      intro t s ht hs
      have ht_lt : t < T := lt_trans ht htacc_lt
      have ht1_lt : t + 1 < T := by omega
      obtain ⟨pt0, a1, a2, a3, a4, a5, a6, a7⟩ := hcoord t 0 ht_lt hT_pos
      obtain ⟨pts, b1, b2, b3, b4, b5, b6, b7⟩ := hcoord t s ht_lt hs
      obtain ⟨pt1s, c1, c2, c3, c4, c5, c6, c7⟩ := hcoord (t + 1) s ht1_lt hs
      have ha := a7 (by omega)
      have hb := b7 (by omega)
      have hc := c7 (by omega)
      rcases hrel t ht with ⟨tr, _, _, _, _, _, _, _, hup0, hup1⟩
      refine ⟨pt0, pts, pt1s, a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4,
        a5, a6, b5, b6, c5, c6, ?_, ?_⟩
      · intro hne
        rw [ha.2.1] at hne
        rw [hc.2.2.2.1, hb.2.2.2.1, hup0]; simp [tapeUpdate, hne]
      · intro hne
        rw [ha.2.2.1] at hne
        rw [hc.2.2.2.2, hb.2.2.2.2, hup1]; simp [tapeUpdate, hne]

/-! ## Section 3: Linear Size Bound and Streaming `EmitOp` Plan for `encodeAccept` -/

private theorem formSize_exList' (vs : List Nat) (φ : PreForm) :
    formSize (exList vs φ) = (vs.map (fun v => 1 + natBitLen v)).sum + formSize φ := by
  induction vs with
  | nil => simp [exList]
  | cons v vs ih => simp only [exList, formSize, List.map_cons, List.sum_cons, ih]; omega

private theorem formSize_allList' (vs : List Nat) (φ : PreForm) :
    formSize (allList vs φ) = (vs.map (fun v => 1 + natBitLen v)).sum + formSize φ := by
  induction vs with
  | nil => simp [allList]
  | cons v vs ih => simp only [allList, formSize, List.map_cons, List.sum_cons, ih]; omega

private theorem formSizeUB_callMods_le (kB : Nat) (triples : List (Nat × Nat × Nat)) :
    formSizeUB (callMods kB triples) ≤ 1200 * kB + 50 * triples.length + 350 := by
  have hm := formSizeUB_modSmallForm_le kB
  have hbo := formSizeUB_bigOr_le 49 (triples.map (fun t =>
      bigAnd [.eq (.var 0) (.var t.1), .eq (.var 1) (.var t.2.1), .eq (.var 2) (.var t.2.2)]))
    (by intro φ hφ; rcases List.mem_map.mp hφ with ⟨t, _, rfl⟩; simp [bigAnd, formSizeUB, termSizeUB])
  rw [List.length_map] at hbo
  simp only [callMods, reuseTuple, allList, formSizeUB]
  omega

private theorem maxVarForm_callMods (kB : Nat) (triples : List (Nat × Nat × Nat))
    (hlt : ∀ t ∈ triples, t.1 < 64 ∧ t.2.1 < 64 ∧ t.2.2 < 64) :
    maxVarForm (callMods kB triples) < 64 := by
  have hm := maxVarForm_modSmallForm kB
  have hbo : maxVarForm (bigOr (triples.map (fun t =>
      bigAnd [.eq (.var 0) (.var t.1), .eq (.var 1) (.var t.2.1), .eq (.var 2) (.var t.2.2)]))) < 64 := by
    refine maxVarForm_bigOr_lt _ ?_
    intro φ hφ; rcases List.mem_map.mp hφ with ⟨t, ht, rfl⟩
    have h := hlt t ht
    simp only [bigAnd, maxVarForm, maxVarTerm, max_lt_iff]; omega
  simp only [callMods, reuseTuple, allList, maxVarForm, max_lt_iff]
  exact ⟨by decide, by decide, by decide, hbo, hm⟩

private theorem formSizeUB_callPrimes_le (kB : Nat) (vs : List Nat) :
    formSizeUB (callPrimes kB vs) ≤ 2400 * kB + 20 * vs.length + 620 := by
  have hp := formSizeUB_isPrimeForm_le kB
  have hbo := formSizeUB_bigOr_le 19 (vs.map (fun v => .eq (.var 0) (.var v)))
    (by intro φ hφ; rcases List.mem_map.mp hφ with ⟨v, _, rfl⟩; simp [formSizeUB, termSizeUB])
  rw [List.length_map] at hbo
  simp only [callPrimes, reuseTuple, allList, formSizeUB]
  omega

private theorem maxVarForm_callPrimes (kB : Nat) (vs : List Nat)
    (hlt : ∀ v ∈ vs, v < 64) :
    maxVarForm (callPrimes kB vs) < 64 := by
  have hp := maxVarForm_isPrimeForm kB
  have hbo : maxVarForm (bigOr (vs.map (fun v => .eq (.var 0) (.var v)))) < 64 := by
    refine maxVarForm_bigOr_lt _ ?_
    intro φ hφ; rcases List.mem_map.mp hφ with ⟨v, hv, rfl⟩
    have h := hlt v hv
    simp only [maxVarForm, maxVarTerm, max_lt_iff]; omega
  simp only [callPrimes, reuseTuple, allList, maxVarForm, max_lt_iff]
  exact ⟨by decide, hbo, hp⟩

private theorem maxVarForm_eqConstBits (bs : List Bool) : maxVarForm (eqConstBits bs) < 64 := by
  induction bs with
  | nil => decide
  | cons b rest ih =>
    cases b <;> simp only [eqConstBits, maxVarForm, maxVarTerm, max_lt_iff]
    · exact ⟨by decide, ⟨by decide, by decide, by decide⟩, by decide, ⟨by decide, by decide⟩, ih⟩
    · exact ⟨by decide, ⟨by decide, ⟨by decide, by decide⟩, by decide⟩, by decide,
        ⟨by decide, by decide⟩, ih⟩

private theorem formSizeUB_eqConstBits_le (bs : List Bool) :
    formSizeUB (eqConstBits bs) ≤ 80 * bs.length + 20 := by
  induction bs with
  | nil => decide
  | cons b rest ih =>
    cases b <;> simp only [eqConstBits, formSizeUB, termSizeUB, List.length_cons] <;> omega

private theorem maxVarForm_eqVarConst {v : Nat} (hv : v < 64) (n : Nat) :
    maxVarForm (eqVarConst v n) < 64 := by
  simp only [eqVarConst, eqConst]
  split_ifs
  · exact maxVarForm_eqConstBits _
  · simp only [maxVarForm, maxVarTerm, max_lt_iff]
    exact ⟨by decide, ⟨by decide, hv⟩, maxVarForm_eqConstBits _⟩

private theorem formSizeUB_eqVarConst_le (v n : Nat) :
    formSizeUB (eqVarConst v n) ≤ 80 * (natToBits n).length + 45 := by
  have h := formSizeUB_eqConstBits_le (natToBits n)
  simp only [eqVarConst, eqConst]
  split_ifs
  · omega
  · simp only [formSizeUB, termSizeUB]; omega

private theorem maxVarForm_inputMatchForm (x : List Bool) : maxVarForm (inputMatchForm x) < 64 := by
  induction x with
  | nil => decide
  | cons b rest ih =>
    cases b <;> simp only [inputMatchForm, termTwo, maxVarForm, maxVarTerm, max_lt_iff]
    · repeat first | exact ih | (constructor <;> try decide)
    · repeat first | exact ih | (constructor <;> try decide)

private theorem formSizeUB_inputMatchForm_le (x : List Bool) :
    formSizeUB (inputMatchForm x) ≤ 100 * x.length + 20 := by
  induction x with
  | nil => decide
  | cons b rest ih =>
    cases b <;> simp only [inputMatchForm, termTwo, formSizeUB, termSizeUB, List.length_cons] <;> omega

private theorem maxVarForm_transListForm (trs : List Trans) : maxVarForm (transListForm trs) < 64 := by
  induction trs with
  | nil => decide
  | cons tr rest ih =>
    have hs22 : maxVarForm (symEqForm 22 tr.read0) < 64 := by cases tr.read0 <;> decide
    have hs23 : maxVarForm (symEqForm 23 tr.read1) < 64 := by cases tr.read1 <;> decide
    have hs24 : maxVarForm (symEqForm 24 tr.write0) < 64 := by cases tr.write0 <;> decide
    have hd25 : maxVarForm (dirMoveForm 25 26 tr.dir0) < 64 := by cases tr.dir0 <;> decide
    have hs27 : maxVarForm (symEqForm 27 tr.write1) < 64 := by cases tr.write1 <;> decide
    have hd28 : maxVarForm (dirMoveForm 28 29 tr.dir1) < 64 := by cases tr.dir1 <;> decide
    simp only [transListForm, transRuleForm, maxVarForm, max_lt_iff]
    exact ⟨⟨maxVarForm_eqVarConst (by decide) tr.src, maxVarForm_eqVarConst (by decide) tr.dst,
      hs22, hs23, hs24, hd25, hs27, hd28⟩, ih⟩

private theorem formSizeUB_transListForm_le (M : FR74Machine) :
    formSizeUB (transListForm M.transitions) ≤ 300 * machineTokens M + 20 := by
  have hlist : ∀ trs : List Trans,
      formSizeUB (transListForm trs) ≤
        300 * (trs.map (fun tr =>
          1 + ((natToBits tr.src).length + 1) + ((natToBits tr.dst).length + 1) + 6)).sum + 20 := by
    intro trs
    induction trs with
    | nil => decide
    | cons tr rest ih =>
      have hsrc := formSizeUB_eqVarConst_le 20 tr.src
      have hdst := formSizeUB_eqVarConst_le 21 tr.dst
      have hs22 : formSizeUB (symEqForm 22 tr.read0) ≤ 25 := by cases tr.read0 <;> decide
      have hs23 : formSizeUB (symEqForm 23 tr.read1) ≤ 25 := by cases tr.read1 <;> decide
      have hs24 : formSizeUB (symEqForm 24 tr.write0) ≤ 25 := by cases tr.write0 <;> decide
      have hd25 : formSizeUB (dirMoveForm 25 26 tr.dir0) ≤ 80 := by cases tr.dir0 <;> decide
      have hs27 : formSizeUB (symEqForm 27 tr.write1) ≤ 25 := by cases tr.write1 <;> decide
      have hd28 : formSizeUB (dirMoveForm 28 29 tr.dir1) ≤ 80 := by cases tr.dir1 <;> decide
      simp only [transListForm, transRuleForm, formSizeUB, List.map_cons, List.sum_cons]
      omega
  have hl := hlist M.transitions
  simp only [machineTokens]
  omega

private theorem maxVarForm_encodeAccept (M : FR74Machine) (x : List Bool) (k : Nat) :
    maxVarForm (encodeAccept M x k) < 64 := by
  let kB := k + machineTokens M + 3
  have hp22 := maxVarForm_pow22Form k
  have hnp := maxVarForm_nextPrimeForm kB
  have hinp := maxVarForm_inputMatchForm x
  have htr := maxVarForm_transListForm M.transitions
  have hst := maxVarForm_eqVarConst (by decide : 43 < 64) M.startState
  have hac := maxVarForm_eqVarConst (by decide : 44 < 64) M.acceptState
  have hm1 := maxVarForm_callMods kB mods1 (by decide)
  have hm2 := maxVarForm_callMods kB mods2 (by decide)
  have hm3 := maxVarForm_callMods kB mods3 (by decide)
  have hm4 := maxVarForm_callMods kB mods4 (by decide)
  have hm5 := maxVarForm_callMods kB mods5 (by decide)
  have hp1 := maxVarForm_callPrimes kB [31, 32] (by decide)
  have hp2 := maxVarForm_callPrimes kB [47] (by decide)
  have hp3 := maxVarForm_callPrimes kB [41] (by decide)
  have hp4 := maxVarForm_callPrimes kB [44, 45, 46, 47, 48, 49] (by decide)
  have hp5 := maxVarForm_callPrimes kB [45, 46, 47] (by decide)
  have hC1 : maxVarForm (acceptClause1 M k kB) < 64 := by
    simp only [acceptClause1, bigAnd, callPow22, exList, maxVarForm, maxVarTerm, max_lt_iff]
    refine ⟨⟨by decide, ⟨by decide, by decide⟩, hp22⟩, ⟨by decide, by decide⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩, ⟨by decide, by decide⟩, hp1,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      ⟨by decide, by decide⟩, ⟨⟨by decide, by decide⟩, by decide⟩, hst, hac,
      ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩, hp2, hm1⟩
  have hC2 : maxVarForm (acceptClause2 kB) < 64 := by
    simp only [acceptClause2, bigAnd, callNextPrime, allList, exList, maxVarForm, maxVarTerm, max_lt_iff]
    refine ⟨by decide, by decide,
      ⟨⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
        ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
        by decide, by decide, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩, hnp⟩,
      by decide, by decide, by decide, by decide, hm2, ⟨by decide, by decide⟩,
      ⟨by decide, by decide⟩,
      ⟨⟨⟨by decide, by decide⟩, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, ⟨by decide, by decide⟩⟩⟩,
      ⟨⟨⟨by decide, by decide⟩, by decide⟩, ⟨by decide, ⟨by decide, by decide⟩⟩, ⟨by decide, by decide⟩⟩⟩
  have hC3 : maxVarForm (acceptClause3 x kB) < 64 := by
    simp only [acceptClause3, bigAnd, callInput, allList, exList, maxVarForm, maxVarTerm, max_lt_iff]
    refine ⟨by decide,
      ⟨⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
        ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩, hp3⟩,
      by decide, by decide, by decide, by decide, hm3, ⟨by decide, by decide⟩,
      ⟨by decide, by decide⟩, by decide, by decide,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩, hinp⟩
  have hC4 : maxVarForm (acceptClause4 M kB) < 64 := by
    simp only [acceptClause4, bigAnd, exList, maxVarForm, maxVarTerm, max_lt_iff]
    refine ⟨by decide, ⟨by decide, by decide⟩,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide,
      ⟨by decide, ⟨by decide, by decide⟩⟩, ⟨by decide, by decide⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩, hp4, hm4, htr⟩
  have hC5 : maxVarForm (acceptClause5 kB) < 64 := by
    simp only [acceptClause5, bigAnd, allList, exList, maxVarForm, maxVarTerm, max_lt_iff]
    refine ⟨by decide, by decide, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide,
      ⟨by decide, ⟨by decide, by decide⟩⟩, ⟨by decide, by decide⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩, hp5, hm5,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩,
      ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩⟩
  simp only [encodeAccept, bigAnd, exList, maxVarForm, max_lt_iff]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, hC1, hC2, hC3, hC4, hC5⟩

private theorem formSizeUB_clause1_aux (f1 f2 f3 f4 f5 f6 : PreForm) :
    formSizeUB (bigAnd [
      .all 0 (.imp (.eq (.var 0) (.var 30)) f1),
      .lt (.var 30) (.var 31),
      .or (.lt (.var 31) (.var 32)) (.eq (.var 31) (.var 32)),
      .lt (.var 33) (.var 30),
      f2,
      exList [41, 42, 43, 44, 45, 46, 47]
        (bigAnd [
          .eq (.var 41) .zero,
          .eq (.add (.var 42) .one) (.var 30),
          f5, f6,
          .eq (.var 45) .zero,
          .eq (.var 46) .zero,
          .or (.lt (.var 31) (.var 47)) (.eq (.var 31) (.var 47)),
          .or (.lt (.var 47) (.var 32)) (.eq (.var 47) (.var 32)),
          f3, f4
        ])
    ]) ≤ formSizeUB f1 + formSizeUB f2 + formSizeUB f3 + formSizeUB f4 +
        formSizeUB f5 + formSizeUB f6 + 400 := by
  simp only [bigAnd, exList, formSizeUB, termSizeUB]
  omega

private theorem formSizeUB_acceptClause1_le (M : FR74Machine) (k kB : Nat) :
    formSizeUB (acceptClause1 M k kB) ≤ 1200 * k + 6000 * kB + 80 * machineTokens M + 3500 := by
  have hp22 := formSizeUB_pow22Form_le k
  have hst := formSizeUB_eqVarConst_le 43 M.startState
  have hac := formSizeUB_eqVarConst_le 44 M.acceptState
  have hst_tok : (natToBits M.startState).length + (natToBits M.acceptState).length ≤ machineTokens M := by
    simp only [machineTokens]; omega
  have hm1 : formSizeUB (callMods kB mods1) ≤ 1200 * kB + 850 := by
    have h := formSizeUB_callMods_le kB mods1; have hl : mods1.length = 10 := rfl; omega
  have hp1 : formSizeUB (callPrimes kB [31, 32]) ≤ 2400 * kB + 660 := by
    simpa using formSizeUB_callPrimes_le kB [31, 32]
  have hp2 : formSizeUB (callPrimes kB [47]) ≤ 2400 * kB + 640 := by
    simpa using formSizeUB_callPrimes_le kB [47]
  rw [acceptClause1, callPow22]
  exact le_trans (formSizeUB_clause1_aux _ _ _ _ _ _) (by omega)

private theorem formSizeUB_acceptClause2_le (kB : Nat) :
    formSizeUB (acceptClause2 kB) ≤ 6000 * kB + 3000 := by
  have hnp := formSizeUB_nextPrimeForm_le kB
  have hm2 : formSizeUB (callMods kB mods2) ≤ 1200 * kB + 550 := by
    have h := formSizeUB_callMods_le kB mods2; have hl : mods2.length = 4 := rfl; omega
  have hbody : formSizeUB (acceptClause2 kB) ≤
      formSizeUB (nextPrimeForm kB) + formSizeUB (callMods kB mods2) + 400 := by
    simp only [acceptClause2, callNextPrime, bigAnd, allList, exList, formSizeUB, termSizeUB]
    omega
  omega

private theorem formSizeUB_acceptClause3_le (x : List Bool) (kB : Nat) :
    formSizeUB (acceptClause3 x kB) ≤ 3600 * kB + 100 * x.length + 1800 := by
  have hinp := formSizeUB_inputMatchForm_le x
  have hm3 : formSizeUB (callMods kB mods3) ≤ 1200 * kB + 550 := by
    have h := formSizeUB_callMods_le kB mods3; have hl : mods3.length = 4 := rfl; omega
  have hp3 : formSizeUB (callPrimes kB [41]) ≤ 2400 * kB + 640 := by
    simpa using formSizeUB_callPrimes_le kB [41]
  have hbody : formSizeUB (acceptClause3 x kB) ≤
      formSizeUB (callPrimes kB [41]) + formSizeUB (callMods kB mods3) +
      formSizeUB (inputMatchForm x) + 400 := by
    simp only [acceptClause3, callInput, bigAnd, allList, exList, formSizeUB, termSizeUB]
    omega
  omega

private theorem formSizeUB_clause4_aux (f1 f2 f3 : PreForm) :
    formSizeUB (.all 41
      (.imp (.lt (.var 41) (.var 33))
        (exList [42, 43, 44, 45, 46, 47, 48, 49, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
          (bigAnd [
            .eq (.var 42) (.add (.var 41) .one),
            .eq (.var 43) .zero,
            .or (.lt (.var 31) (.var 44)) (.eq (.var 31) (.var 44)),
            .or (.lt (.var 44) (.var 32)) (.eq (.var 44) (.var 32)),
            .or (.lt (.var 31) (.var 45)) (.eq (.var 31) (.var 45)),
            .or (.lt (.var 45) (.var 32)) (.eq (.var 45) (.var 32)),
            .or (.lt (.var 31) (.var 46)) (.eq (.var 31) (.var 46)),
            .or (.lt (.var 46) (.var 32)) (.eq (.var 46) (.var 32)),
            .or (.lt (.var 31) (.var 47)) (.eq (.var 31) (.var 47)),
            .or (.lt (.var 47) (.var 32)) (.eq (.var 47) (.var 32)),
            .or (.lt (.var 31) (.var 48)) (.eq (.var 31) (.var 48)),
            .or (.lt (.var 48) (.var 32)) (.eq (.var 48) (.var 32)),
            .or (.lt (.var 31) (.var 49)) (.eq (.var 31) (.var 49)),
            .or (.lt (.var 49) (.var 32)) (.eq (.var 49) (.var 32)),
            f1, f2, f3
          ])))) ≤ formSizeUB f1 + formSizeUB f2 + formSizeUB f3 + 600 := by
  simp only [bigAnd, exList, formSizeUB, termSizeUB]
  omega

private theorem formSizeUB_acceptClause4_le (M : FR74Machine) (kB : Nat) :
    formSizeUB (acceptClause4 M kB) ≤ 3600 * kB + 300 * machineTokens M + 3500 := by
  have htr := formSizeUB_transListForm_le M
  have hm4 : formSizeUB (callMods kB mods4) ≤ 1200 * kB + 1450 := by
    have h := formSizeUB_callMods_le kB mods4; have hl : mods4.length = 22 := rfl; omega
  have hp4 : formSizeUB (callPrimes kB [44, 45, 46, 47, 48, 49]) ≤ 2400 * kB + 740 := by
    simpa using formSizeUB_callPrimes_le kB [44, 45, 46, 47, 48, 49]
  rw [acceptClause4]
  exact le_trans (formSizeUB_clause4_aux _ _ _) (by omega)

private theorem formSizeUB_clause5_aux (f1 f2 : PreForm) :
    formSizeUB (allList [41, 42]
      (.imp (.and (.lt (.var 41) (.var 33)) (.lt (.var 42) (.var 30)))
        (exList [43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53]
          (bigAnd [
            .eq (.var 43) (.add (.var 41) .one),
            .eq (.var 44) .zero,
            .or (.lt (.var 31) (.var 45)) (.eq (.var 31) (.var 45)),
            .or (.lt (.var 45) (.var 32)) (.eq (.var 45) (.var 32)),
            .or (.lt (.var 31) (.var 46)) (.eq (.var 31) (.var 46)),
            .or (.lt (.var 46) (.var 32)) (.eq (.var 46) (.var 32)),
            .or (.lt (.var 31) (.var 47)) (.eq (.var 31) (.var 47)),
            .or (.lt (.var 47) (.var 32)) (.eq (.var 47) (.var 32)),
            f1, f2,
            .imp (.not (.eq (.var 42) (.var 48))) (.eq (.var 51) (.var 50)),
            .imp (.not (.eq (.var 42) (.var 49))) (.eq (.var 53) (.var 52))
          ])))) ≤ formSizeUB f1 + formSizeUB f2 + 600 := by
  simp only [bigAnd, allList, exList, formSizeUB, termSizeUB]
  omega

private theorem formSizeUB_acceptClause5_le (kB : Nat) :
    formSizeUB (acceptClause5 kB) ≤ 3600 * kB + 2500 := by
  have hm5 : formSizeUB (callMods kB mods5) ≤ 1200 * kB + 950 := by
    have h := formSizeUB_callMods_le kB mods5; have hl : mods5.length = 12 := rfl; omega
  have hp5 : formSizeUB (callPrimes kB [45, 46, 47]) ≤ 2400 * kB + 680 := by
    simpa using formSizeUB_callPrimes_le kB [45, 46, 47]
  rw [acceptClause5]
  exact le_trans (formSizeUB_clause5_aux _ _) (by omega)

/-- Explicit linear coefficient for `formSize (encodeAccept M x k)`. -/
def fr74SizeCoeff : Nat := 25000

/-- Unconditional linear AST/bit-length size bound on `encodeAccept M x k`:
`formSize (encodeAccept M x k) ≤ fr74SizeCoeff * (machineTokens M + x.length + k) + 120000`. -/
theorem formSize_encodeAccept_le (M : FR74Machine) (x : List Bool) (k : Nat) :
    formSize (encodeAccept M x k) ≤
      fr74SizeCoeff * (machineTokens M + x.length + k) + 120000 := by
  have h1 := formSizeUB_acceptClause1_le M k (k + machineTokens M + 3)
  have h2 := formSizeUB_acceptClause2_le (k + machineTokens M + 3)
  have h3 := formSizeUB_acceptClause3_le x (k + machineTokens M + 3)
  have h4 := formSizeUB_acceptClause4_le M (k + machineTokens M + 3)
  have h5 := formSizeUB_acceptClause5_le (k + machineTokens M + 3)
  have hub : formSizeUB (encodeAccept M x k) ≤
      fr74SizeCoeff * (machineTokens M + x.length + k) + 120000 := by
    have hbody : formSizeUB (encodeAccept M x k) ≤
        formSizeUB (acceptClause1 M k (k + machineTokens M + 3)) +
        formSizeUB (acceptClause2 (k + machineTokens M + 3)) +
        formSizeUB (acceptClause3 x (k + machineTokens M + 3)) +
        formSizeUB (acceptClause4 M (k + machineTokens M + 3)) +
        formSizeUB (acceptClause5 (k + machineTokens M + 3)) + 200 := by
      simp only [encodeAccept, bigAnd, exList, formSizeUB]
      omega
    simp only [fr74SizeCoeff]
    omega
  exact le_trans (formSize_le_formSizeUB (maxVarForm_encodeAccept M x k)) hub

/-- Elementary streaming emission operations for building `encodeForm (.not (encodeAccept M w k))`. -/
inductive EmitOp : Type
  | const (bs : List Bool) : EmitOp
  | powMultK : EmitOp
  | powMultKB : EmitOp
  | startConst : EmitOp
  | acceptConst : EmitOp
  | inputMatch : EmitOp
  | transList : EmitOp

/-- Semantic bit-string produced by each `EmitOp` for machine `M` and scale `k`. -/
def evalEmitOp (M : FR74Machine) (k : Nat) : EmitOp → List Bool
  | .const bs => bs
  | .powMultK => encodeForm (powMultForm k)
  | .powMultKB => encodeForm (powMultForm (k + machineTokens M + 3))
  | .startConst => encodeForm (eqConst M.startState)
  | .acceptConst => encodeForm (eqConst M.acceptState)
  | .inputMatch => encodeForm (inputMatchForm (encodeDiagInput M k))
  | .transList => encodeForm (transListForm M.transitions)

/-- Evaluate a streaming emission plan by concatenating its operations. -/
def evalEmitPlan (M : FR74Machine) (k : Nat) (plan : List EmitOp) : List Bool :=
  plan.flatMap (evalEmitOp M k)

private theorem encodeForm_exList' (vs : List Nat) (φ : PreForm) :
    encodeForm (exList vs φ) =
      (vs.flatMap (fun v => [true, true, false] ++ encodeNatBin v)) ++ encodeForm φ := by
  induction vs with
  | nil => simp [exList]
  | cons v vs ih => simp [exList, encodeForm, ih, List.append_assoc]

private theorem encodeForm_allList' (vs : List Nat) (φ : PreForm) :
    encodeForm (allList vs φ) =
      (vs.flatMap (fun v => [true, true, true] ++ encodeNatBin v)) ++ encodeForm φ := by
  induction vs with
  | nil => simp [allList]
  | cons v vs ih => simp [allList, encodeForm, ih, List.append_assoc]

/-- Constant prefix of `encodeForm (callMods kB triples)` before `encodeForm (powMultForm kB)`. -/
def callModsPrefix (triples : List (Nat × Nat × Nat)) : List Bool :=
  ([0, 1, 2].flatMap (fun v => [true, true, true] ++ encodeNatBin v)) ++
  [true, false, true] ++
  encodeForm (bigOr (triples.map (fun t =>
    bigAnd [.eq (.var 0) (.var t.1), .eq (.var 1) (.var t.2.1), .eq (.var 2) (.var t.2.2)]))) ++
  modSmallFormPrefix

private theorem encodeForm_callMods (kB : Nat) (triples : List (Nat × Nat × Nat)) :
    encodeForm (callMods kB triples) = callModsPrefix triples ++ encodeForm (powMultForm kB) := by
  simp [callMods, reuseTuple, callModsPrefix, encodeForm_allList', encodeForm_modSmallForm,
    encodeForm, List.append_assoc]

/-- Constant prefix of `encodeForm (callPrimes kB vs)` before the first `powMultForm kB`. -/
def callPrimesPre1 (vs : List Nat) : List Bool :=
  ([0].flatMap (fun v => [true, true, true] ++ encodeNatBin v)) ++
  [true, false, true] ++
  encodeForm (bigOr (vs.map (fun v => .eq (.var 0) (.var v)))) ++
  isPrimeFormPre1

private theorem encodeForm_callPrimes (kB : Nat) (vs : List Nat) :
    encodeForm (callPrimes kB vs) =
      callPrimesPre1 vs ++ encodeForm (powMultForm kB) ++
      isPrimeFormPre2 ++ encodeForm (powMultForm kB) := by
  simp [callPrimes, reuseTuple, callPrimesPre1, encodeForm_allList', encodeForm_isPrimeForm,
    encodeForm, List.append_assoc]

/-- Constant prefix of `encodeForm (eqVarConst v n)` (for `v ≠ 0`) before `encodeForm (eqConst n)`. -/
def eqVarConstPrefix (v : Nat) : List Bool :=
  [true, true, true] ++ encodeNatBin 0 ++
  [true, false, true] ++ encodeForm (.eq (.var 0) (.var v))

private theorem encodeForm_eqVarConst_ne {v : Nat} (hv : v ≠ 0) (n : Nat) :
    encodeForm (eqVarConst v n) = eqVarConstPrefix v ++ encodeForm (eqConst n) := by
  simp [eqVarConst, hv, eqVarConstPrefix, encodeForm, List.append_assoc]

/-- Explicit finite streaming plan emitting `encodeForm (.not (encodeAccept M (encodeDiagInput M k) k))`. -/
def diagEmitPlan : List EmitOp :=
  [ -- Outer `¬` + `∃ 30..40` + 4 `∧`s + Clause 1 prefix up to `powMultForm k`
    .const ([false, true, false] ++
      ([30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40].flatMap
        (fun v => [true, true, false] ++ encodeNatBin v)) ++
      [false, true, true] ++
      -- acceptClause1 start (5 conjuncts: bigAnd of 6 items)
      [false, true, true] ++
      [true, true, true] ++ encodeNatBin 0 ++ [true, false, true] ++
      encodeForm (.eq (.var 0) (.var 30)) ++ pow22FormPrefix),
    .powMultK,
    .const ([false, true, true] ++ encodeForm (.lt (.var 30) (.var 31)) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 31) (.var 32)) (.eq (.var 31) (.var 32))) ++
      [false, true, true] ++ encodeForm (.lt (.var 33) (.var 30)) ++
      [false, true, true] ++ callPrimesPre1 [31, 32]),
    .powMultKB,
    .const isPrimeFormPre2,
    .powMultKB,
    .const (([41, 42, 43, 44, 45, 46, 47].flatMap (fun v => [true, true, false] ++ encodeNatBin v)) ++
      [false, true, true] ++ encodeForm (.eq (.var 41) .zero) ++
      [false, true, true] ++ encodeForm (.eq (.add (.var 42) .one) (.var 30)) ++
      [false, true, true] ++ eqVarConstPrefix 43),
    .startConst,
    .const ([false, true, true] ++ eqVarConstPrefix 44),
    .acceptConst,
    .const ([false, true, true] ++ encodeForm (.eq (.var 45) .zero) ++
      [false, true, true] ++ encodeForm (.eq (.var 46) .zero) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 31) (.var 47)) (.eq (.var 31) (.var 47))) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 47) (.var 32)) (.eq (.var 47) (.var 32))) ++
      [false, true, true] ++ callPrimesPre1 [47]),
    .powMultKB,
    .const isPrimeFormPre2,
    .powMultKB,
    .const (callModsPrefix mods1),
    .powMultKB,
    -- Clause 2
    .const ([false, true, true] ++
      ([41, 42].flatMap (fun v => [true, true, true] ++ encodeNatBin v)) ++
      [true, false, true] ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 31) (.var 41)) (.eq (.var 31) (.var 41))) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 42) (.var 32)) (.eq (.var 42) (.var 32))) ++
      ([0, 1].flatMap (fun v => [true, true, true] ++ encodeNatBin v)) ++
      [true, false, true] ++ encodeForm (.and (.eq (.var 0) (.var 41)) (.eq (.var 1) (.var 42))) ++
      nextPrimeFormPre1 ++ isPrimeFormPre1),
    .powMultKB,
    .const isPrimeFormPre2,
    .powMultKB,
    .const (nextPrimeFormPre2 ++ isPrimeFormPre1),
    .powMultKB,
    .const isPrimeFormPre2,
    .powMultKB,
    .const (([43, 44, 45, 46].flatMap (fun v => [true, true, false] ++ encodeNatBin v)) ++
      [false, true, true] ++ callModsPrefix mods2),
    .powMultKB,
    .const ([false, true, true] ++ encodeForm (.lt (.var 43) (.var 30)) ++
      [false, true, true] ++ encodeForm (.lt (.var 44) (.var 30)) ++
      [false, true, true] ++
      encodeForm (.imp (.lt (.add (.var 44) .one) (.var 30))
        (.and (.eq (.var 45) (.var 43)) (.eq (.var 46) (.add (.var 44) .one)))) ++
      encodeForm (.imp (.eq (.add (.var 44) .one) (.var 30))
        (.and (.eq (.var 45) (.add (.var 43) .one)) (.eq (.var 46) .zero))) ++
      -- Clause 3
      [false, true, true] ++
      [true, true, true] ++ encodeNatBin 41 ++ [true, false, true] ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 31) (.var 41)) (.eq (.var 31) (.var 41))) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 41) (.var 32)) (.eq (.var 41) (.var 32))) ++
      callPrimesPre1 [41]),
    .powMultKB,
    .const isPrimeFormPre2,
    .powMultKB,
    .const (([42, 43, 44, 45].flatMap (fun v => [true, true, false] ++ encodeNatBin v)) ++
      [false, true, true] ++ callModsPrefix mods3),
    .powMultKB,
    .const ([true, false, true] ++ encodeForm (.eq (.var 42) .zero) ++
      [false, true, true] ++ encodeForm (.eq (.var 45) .zero) ++
      ([0, 1].flatMap (fun v => [true, true, true] ++ encodeNatBin v)) ++
      [true, false, true] ++ encodeForm (.and (.eq (.var 0) (.var 43)) (.eq (.var 1) (.var 44)))),
    .inputMatch,
    -- Clause 4
    .const ([false, true, true] ++
      [true, true, true] ++ encodeNatBin 41 ++ [true, false, true] ++
      encodeForm (.lt (.var 41) (.var 33)) ++
      ([42, 43, 44, 45, 46, 47, 48, 49, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29].flatMap
        (fun v => [true, true, false] ++ encodeNatBin v)) ++
      [false, true, true] ++ encodeForm (.eq (.var 42) (.add (.var 41) .one)) ++
      [false, true, true] ++ encodeForm (.eq (.var 43) .zero) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 31) (.var 44)) (.eq (.var 31) (.var 44))) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 44) (.var 32)) (.eq (.var 44) (.var 32))) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 31) (.var 45)) (.eq (.var 31) (.var 45))) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 45) (.var 32)) (.eq (.var 45) (.var 32))) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 31) (.var 46)) (.eq (.var 31) (.var 46))) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 46) (.var 32)) (.eq (.var 46) (.var 32))) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 31) (.var 47)) (.eq (.var 31) (.var 47))) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 47) (.var 32)) (.eq (.var 47) (.var 32))) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 31) (.var 48)) (.eq (.var 31) (.var 48))) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 48) (.var 32)) (.eq (.var 48) (.var 32))) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 31) (.var 49)) (.eq (.var 31) (.var 49))) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 49) (.var 32)) (.eq (.var 49) (.var 32))) ++
      [false, true, true] ++ callPrimesPre1 [44, 45, 46, 47, 48, 49]),
    .powMultKB,
    .const isPrimeFormPre2,
    .powMultKB,
    .const ([false, true, true] ++ callModsPrefix mods4),
    .powMultKB,
    .transList,
    -- Clause 5
    .const (([41, 42].flatMap (fun v => [true, true, true] ++ encodeNatBin v)) ++
      [true, false, true] ++ encodeForm (.and (.lt (.var 41) (.var 33)) (.lt (.var 42) (.var 30))) ++
      ([43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53].flatMap
        (fun v => [true, true, false] ++ encodeNatBin v)) ++
      [false, true, true] ++ encodeForm (.eq (.var 43) (.add (.var 41) .one)) ++
      [false, true, true] ++ encodeForm (.eq (.var 44) .zero) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 31) (.var 45)) (.eq (.var 31) (.var 45))) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 45) (.var 32)) (.eq (.var 45) (.var 32))) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 31) (.var 46)) (.eq (.var 31) (.var 46))) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 46) (.var 32)) (.eq (.var 46) (.var 32))) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 31) (.var 47)) (.eq (.var 31) (.var 47))) ++
      [false, true, true] ++ encodeForm (.or (.lt (.var 47) (.var 32)) (.eq (.var 47) (.var 32))) ++
      [false, true, true] ++ callPrimesPre1 [45, 46, 47]),
    .powMultKB,
    .const isPrimeFormPre2,
    .powMultKB,
    .const ([false, true, true] ++ callModsPrefix mods5),
    .powMultKB,
    .const ([false, true, true] ++
      encodeForm (.imp (.not (.eq (.var 42) (.var 48))) (.eq (.var 51) (.var 50))) ++
      encodeForm (.imp (.not (.eq (.var 42) (.var 49))) (.eq (.var 53) (.var 52))))
  ]

/-- Exact bit-for-bit identity: `diagEmitPlan` produces `encodeForm (.not (encodeAccept M w k))`. -/
theorem encodeForm_not_encodeAccept_eq_plan (M : FR74Machine) (k : Nat) :
    encodeForm (.not (encodeAccept M (encodeDiagInput M k) k)) =
      evalEmitPlan M k diagEmitPlan := by
  have hnot : ∀ φ, encodeForm (.not φ) = [false, true, false] ++ encodeForm φ := fun _ => rfl
  have hand : ∀ φ ψ, encodeForm (.and φ ψ) = [false, true, true] ++ encodeForm φ ++ encodeForm ψ :=
    fun _ _ => rfl
  have himp : ∀ φ ψ, encodeForm (.imp φ ψ) = [true, false, true] ++ encodeForm φ ++ encodeForm ψ :=
    fun _ _ => rfl
  have hall : ∀ v φ, encodeForm (.all v φ) = [true, true, true] ++ encodeNatBin v ++ encodeForm φ :=
    fun _ _ => rfl
  simp only [encodeAccept, acceptClause1, acceptClause2, acceptClause3, acceptClause4, acceptClause5,
    callPow22, callNextPrime, callInput, bigAnd,
    encodeForm_exList', encodeForm_allList',
    encodeForm_pow22Form, encodeForm_callPrimes, encodeForm_callMods,
    encodeForm_nextPrimeForm, encodeForm_isPrimeForm,
    encodeForm_eqVarConst_ne (show (43 : Nat) ≠ 0 by decide),
    encodeForm_eqVarConst_ne (show (44 : Nat) ≠ 0 by decide),
    hnot, hand, himp, hall,
    evalEmitPlan, diagEmitPlan, evalEmitOp,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-! ## Section 4: Concrete Two-Tape Diagonalization Transducer `diagMachine` -/

/-- Block skipping `encodeMachine M` up to and including its `[true, true]` terminator. -/
def skipMachineBlock : MachineBlock :=
  pairLoop11Block nopBlock nopBlock nopBlock

/-- Block skipping one `encodeNatTok` token stream up to and including its `[true, false]` end marker. -/
def skipNatTokBlock : MachineBlock :=
  pairLoop10Block nopBlock nopBlock nopBlock

/-- Block streaming `encodeForm (eqConst n)` while reading `encodeNatTok n` on tape 0. -/
def emitNatConstBlock : MachineBlock :=
  pairLoop10Block
    (emitBitsBlock eqConstBit0Prefix)
    (emitBitsBlock eqConstBit1Prefix)
    (emitBitsBlock (encodeForm (.eq (.var 0) .zero)))

/-- Block dispatching on a two-bit symbol token to emit `encodeForm (symEqForm v s)`. -/
def symDispatchBlock (v : Nat) : MachineBlock :=
  pairDispatchBlock
    (emitBitsBlock (encodeForm (symEqForm v .blank)))
    (emitBitsBlock (encodeForm (symEqForm v .bit0)))
    (emitBitsBlock (encodeForm (symEqForm v .bit1)))

/-- Block dispatching on a two-bit direction token to emit `encodeForm (dirMoveForm v1 v2 d)`. -/
def dirDispatchBlock (v1 v2 : Nat) : MachineBlock :=
  pairDispatchBlock
    (emitBitsBlock (encodeForm (dirMoveForm v1 v2 .left)))
    (emitBitsBlock (encodeForm (dirMoveForm v1 v2 .stay)))
    (emitBitsBlock (encodeForm (dirMoveForm v1 v2 .right)))

/-- Block streaming one transition disjunct `[true, false, false] ++ encodeForm (transRuleForm tr)`
after its leading `[false, false]` continuation marker has been consumed. -/
def oneTransRuleBlock : MachineBlock :=
  MachineBlock.seqList
    [ emitBitsBlock ([true, false, false, false, true, true] ++ eqVarConstPrefix 20),
      emitNatConstBlock,
      emitBitsBlock ([false, true, true] ++ eqVarConstPrefix 21),
      emitNatConstBlock,
      emitBitsBlock [false, true, true],
      symDispatchBlock 22,
      emitBitsBlock [false, true, true],
      symDispatchBlock 23,
      emitBitsBlock [false, true, true],
      symDispatchBlock 24,
      emitBitsBlock [false, true, true],
      dirDispatchBlock 25 26,
      emitBitsBlock [false, true, true],
      symDispatchBlock 27,
      dirDispatchBlock 28 29 ]

/-- Block emitting `encodeForm (powMultForm k)` by scanning the `k` trailing `1`s of `encodeDiagInput`. -/
def emitPowMultKBlock : MachineBlock :=
  skipMachineBlock.seq
    ((whileBit1Block (emitBitsBlock powMultStepPrefix)).seq
      ((emitBitsBlock (encodeForm powMultBase)).seq rewind0Block))

/-- Block emitting `encodeForm (powMultForm (k + machineTokens M + 3))` in one pass over tape 0. -/
def emitPowMultKBBlock : MachineBlock :=
  (pairLoop11Block (emitBitsBlock powMultStepPrefix)
    (emitBitsBlock powMultStepPrefix) (emitBitsBlock powMultStepPrefix)).seq
    ((whileBit1Block (emitBitsBlock powMultStepPrefix)).seq
      ((emitBitsBlock (powMultStepPrefix ++ powMultStepPrefix ++ powMultStepPrefix ++
        encodeForm powMultBase)).seq rewind0Block))

/-- Block emitting `encodeForm (eqConst M.startState)` from the first token of `encodeMachine M`. -/
def emitStartConstBlock : MachineBlock :=
  emitNatConstBlock.seq rewind0Block

/-- Block emitting `encodeForm (eqConst M.acceptState)` from the second token of `encodeMachine M`. -/
def emitAcceptConstBlock : MachineBlock :=
  skipNatTokBlock.seq (emitNatConstBlock.seq rewind0Block)

/-- Block emitting `encodeForm (inputMatchForm (encodeDiagInput M k))` by streaming tape 0. -/
def emitInputMatchBlock : MachineBlock :=
  (emitBitsBlock inputBit0Prefix).seq
    ((whileBit01Block (emitBitsBlock inputBit0Prefix) (emitBitsBlock inputBit1Prefix)).seq
      ((emitBitsBlock (encodeForm (.eq (.var 1) .zero))).seq rewind0Block))

/-- Block emitting `encodeForm (transListForm M.transitions)` by streaming transition tokens. -/
def emitTransListBlock : MachineBlock :=
  skipNatTokBlock.seq
    (skipNatTokBlock.seq
      ((pairLoop11Block oneTransRuleBlock nopBlock nopBlock).seq
        ((emitBitsBlock (encodeForm formFalse)).seq rewind0Block)))

/-- Compile one `EmitOp` into its deterministic two-tape `MachineBlock`. -/
def compileEmitOp : EmitOp → MachineBlock
  | .const bs => emitBitsBlock bs
  | .powMultK => emitPowMultKBlock
  | .powMultKB => emitPowMultKBBlock
  | .startConst => emitStartConstBlock
  | .acceptConst => emitAcceptConstBlock
  | .inputMatch => emitInputMatchBlock
  | .transList => emitTransListBlock

/-- Compile a streaming emission plan into one composite `MachineBlock`. -/
def compileEmitPlan (plan : List EmitOp) : MachineBlock :=
  MachineBlock.seqList (plan.map compileEmitOp)

/-- Complete fixed deterministic transducer block converting `encodeDiagInput M k` into
`encodeForm (.not (encodeAccept M (encodeDiagInput M k) k))` on tape 0 with blank tape 1 and
both heads at `0`. -/
def diagTransducerBlock : MachineBlock :=
  setupSentinelBlock.seq ((compileEmitPlan diagEmitPlan).seq erase0AndCopy1To0Block)

/-- Diagonalization machine for any candidate Presburger decider `D`: runs the fixed transducer
`diagTransducerBlock` on `encodeDiagInput M k` and hands the resulting formula to `D`. -/
def diagMachine (D : FR74Machine) : FR74Machine :=
  diagTransducerBlock.splice D

private theorem powMultStepPrefix_pos : 0 < powMultStepPrefix.length := by
  simp [powMultStepPrefix]
private theorem eqConstBit0Prefix_pos : 0 < eqConstBit0Prefix.length := by
  simp [eqConstBit0Prefix]
private theorem eqConstBit1Prefix_pos : 0 < eqConstBit1Prefix.length := by
  simp [eqConstBit1Prefix]
private theorem eqConstZero_pos : 0 < (encodeForm (.eq (.var 0) .zero)).length := by
  simp [encodeForm]
private theorem inputBit0Prefix_pos : 0 < inputBit0Prefix.length := by
  simp [inputBit0Prefix]
private theorem inputBit1Prefix_pos : 0 < inputBit1Prefix.length := by
  simp [inputBit1Prefix]

private theorem encodeForm_len_le_ub {φ : PreForm} (hmv : maxVarForm φ < 64) :
    (encodeForm φ).length ≤ 5 * formSizeUB φ := by
  have h1 := (encodeForm_length_bounds φ).2
  have h2 := formSize_le_formSizeUB hmv
  omega

private theorem powMultStepPrefix_len_le :
    powMultStepPrefix.length + (encodeForm powMultBase).length ≤ 6500 := by
  have h1 := encodeForm_powMultForm_succ 0
  have hlen : (encodeForm (powMultForm 1)).length =
      powMultStepPrefix.length + (encodeForm powMultBase).length := by
    simpa [powMultForm] using congrArg List.length h1
  have hub := encodeForm_len_le_ub (maxVarForm_powMultForm 1)
  have hsz := formSizeUB_powMultForm_le 1
  omega

private theorem eqConstBitPrefix_len_le :
    eqConstBit0Prefix.length ≤ 600 ∧
    eqConstBit1Prefix.length ≤ 600 ∧
    (encodeForm (.eq (.var 0) .zero)).length ≤ 100 := by
  have h0 : (encodeForm (eqConstBits [false])).length =
      eqConstBit0Prefix.length + (encodeForm (.eq (.var 0) .zero)).length := by
    simpa [eqConstBits] using congrArg List.length (encodeForm_eqConstBits_false [])
  have h1 : (encodeForm (eqConstBits [true])).length =
      eqConstBit1Prefix.length + (encodeForm (.eq (.var 0) .zero)).length := by
    simpa [eqConstBits] using congrArg List.length (encodeForm_eqConstBits_true [])
  have hu0 := encodeForm_len_le_ub (maxVarForm_eqConstBits [false])
  have hu1 := encodeForm_len_le_ub (maxVarForm_eqConstBits [true])
  have huz := encodeForm_len_le_ub (by decide : maxVarForm (.eq (.var 0) .zero) < 64)
  have hs0 := formSizeUB_eqConstBits_le [false]
  have hs1 := formSizeUB_eqConstBits_le [true]
  have hsz : formSizeUB (.eq (.var 0) .zero) ≤ 20 := by decide
  simp only [List.length_cons, List.length_nil] at hs0 hs1
  omega

private theorem inputBitPrefix_len_le :
    inputBit0Prefix.length ≤ 600 ∧
    inputBit1Prefix.length ≤ 600 ∧
    (encodeForm (.eq (.var 1) .zero)).length ≤ 100 := by
  have h0 : (encodeForm (inputMatchForm [false])).length =
      inputBit0Prefix.length + (encodeForm (.eq (.var 1) .zero)).length := by
    simpa [inputMatchForm] using congrArg List.length (encodeForm_inputMatchForm_false [])
  have h1 : (encodeForm (inputMatchForm [true])).length =
      inputBit1Prefix.length + (encodeForm (.eq (.var 1) .zero)).length := by
    simpa [inputMatchForm] using congrArg List.length (encodeForm_inputMatchForm_true [])
  have hu0 := encodeForm_len_le_ub (maxVarForm_inputMatchForm [false])
  have hu1 := encodeForm_len_le_ub (maxVarForm_inputMatchForm [true])
  have huz := encodeForm_len_le_ub (by decide : maxVarForm (.eq (.var 1) .zero) < 64)
  have hs0 := formSizeUB_inputMatchForm_le [false]
  have hs1 := formSizeUB_inputMatchForm_le [true]
  have hsz : formSizeUB (.eq (.var 1) .zero) ≤ 20 := by decide
  simp only [List.length_cons, List.length_nil] at hs0 hs1
  omega

private theorem encodeForm_pos (φ : PreForm) : 0 < (encodeForm φ).length := by
  cases φ <;> simp [encodeForm]

private theorem wellFormed_skipMachineBlock : skipMachineBlock.WellFormed :=
  wellFormed_pairLoop11Block wellFormed_nopBlock wellFormed_nopBlock wellFormed_nopBlock
    (by decide) (by decide) (by decide)

private theorem wellFormed_skipNatTokBlock : skipNatTokBlock.WellFormed :=
  wellFormed_pairLoop10Block wellFormed_nopBlock wellFormed_nopBlock wellFormed_nopBlock
    (by decide) (by decide) (by decide)

private theorem wellFormed_emitNatConstBlock : emitNatConstBlock.WellFormed :=
  wellFormed_pairLoop10Block (wellFormed_emitBitsBlock _) (wellFormed_emitBitsBlock _)
    (wellFormed_emitBitsBlock _)
    (by rw [emitBitsBlock_numStates]; exact eqConstBit0Prefix_pos)
    (by rw [emitBitsBlock_numStates]; exact eqConstBit1Prefix_pos)
    (by rw [emitBitsBlock_numStates]; exact eqConstZero_pos)

private theorem wellFormed_symDispatchBlock (v : Nat) : (symDispatchBlock v).WellFormed :=
  wellFormed_pairDispatchBlock (wellFormed_emitBitsBlock _) (wellFormed_emitBitsBlock _)
    (wellFormed_emitBitsBlock _)
    (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
    (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
    (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)

private theorem wellFormed_dirDispatchBlock (v1 v2 : Nat) : (dirDispatchBlock v1 v2).WellFormed :=
  wellFormed_pairDispatchBlock (wellFormed_emitBitsBlock _) (wellFormed_emitBitsBlock _)
    (wellFormed_emitBitsBlock _)
    (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
    (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
    (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)

private theorem wellFormed_oneTransRuleBlock : oneTransRuleBlock.WellFormed := by
  refine MachineBlock.wellFormed_seqList ?_
  intro B hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact wellFormed_emitBitsBlock _
  · exact wellFormed_emitNatConstBlock
  · exact wellFormed_emitBitsBlock _
  · exact wellFormed_emitNatConstBlock
  · exact wellFormed_emitBitsBlock _
  · exact wellFormed_symDispatchBlock 22
  · exact wellFormed_emitBitsBlock _
  · exact wellFormed_symDispatchBlock 23
  · exact wellFormed_emitBitsBlock _
  · exact wellFormed_symDispatchBlock 24
  · exact wellFormed_emitBitsBlock _
  · exact wellFormed_dirDispatchBlock 25 26
  · exact wellFormed_emitBitsBlock _
  · exact wellFormed_symDispatchBlock 27
  · exact wellFormed_dirDispatchBlock 28 29

private theorem oneTransRuleBlock_numStates_pos : 0 < oneTransRuleBlock.numStates := by
  simp only [oneTransRuleBlock, MachineBlock.seqList, MachineBlock.seq, emitBitsBlock_numStates,
    List.length_append, List.length_cons]
  omega

private theorem wellFormed_compileEmitOp (op : EmitOp) : (compileEmitOp op).WellFormed := by
  cases op with
  | const bs => exact wellFormed_emitBitsBlock bs
  | powMultK =>
    exact MachineBlock.wellFormed_seq wellFormed_skipMachineBlock
      (MachineBlock.wellFormed_seq
        (wellFormed_whileBit1Block (wellFormed_emitBitsBlock _)
          (by rw [emitBitsBlock_numStates]; exact powMultStepPrefix_pos))
        (MachineBlock.wellFormed_seq (wellFormed_emitBitsBlock _) wellFormed_rewind0Block))
  | powMultKB =>
    exact MachineBlock.wellFormed_seq
      (wellFormed_pairLoop11Block (wellFormed_emitBitsBlock _) (wellFormed_emitBitsBlock _)
        (wellFormed_emitBitsBlock _)
        (by rw [emitBitsBlock_numStates]; exact powMultStepPrefix_pos)
        (by rw [emitBitsBlock_numStates]; exact powMultStepPrefix_pos)
        (by rw [emitBitsBlock_numStates]; exact powMultStepPrefix_pos))
      (MachineBlock.wellFormed_seq
        (wellFormed_whileBit1Block (wellFormed_emitBitsBlock _)
          (by rw [emitBitsBlock_numStates]; exact powMultStepPrefix_pos))
        (MachineBlock.wellFormed_seq (wellFormed_emitBitsBlock _) wellFormed_rewind0Block))
  | startConst =>
    exact MachineBlock.wellFormed_seq wellFormed_emitNatConstBlock wellFormed_rewind0Block
  | acceptConst =>
    exact MachineBlock.wellFormed_seq wellFormed_skipNatTokBlock
      (MachineBlock.wellFormed_seq wellFormed_emitNatConstBlock wellFormed_rewind0Block)
  | inputMatch =>
    exact MachineBlock.wellFormed_seq (wellFormed_emitBitsBlock _)
      (MachineBlock.wellFormed_seq
        (wellFormed_whileBit01Block (wellFormed_emitBitsBlock _) (wellFormed_emitBitsBlock _)
          (by rw [emitBitsBlock_numStates]; exact inputBit0Prefix_pos)
          (by rw [emitBitsBlock_numStates]; exact inputBit1Prefix_pos))
        (MachineBlock.wellFormed_seq (wellFormed_emitBitsBlock _) wellFormed_rewind0Block))
  | transList =>
    exact MachineBlock.wellFormed_seq wellFormed_skipNatTokBlock
      (MachineBlock.wellFormed_seq wellFormed_skipNatTokBlock
        (MachineBlock.wellFormed_seq
          (wellFormed_pairLoop11Block wellFormed_oneTransRuleBlock wellFormed_nopBlock
            wellFormed_nopBlock oneTransRuleBlock_numStates_pos (by decide) (by decide))
          (MachineBlock.wellFormed_seq (wellFormed_emitBitsBlock _) wellFormed_rewind0Block)))

/-- `diagTransducerBlock` is deterministic and well-formed. -/
theorem wellFormed_diagTransducerBlock : diagTransducerBlock.WellFormed :=
  MachineBlock.wellFormed_seq wellFormed_setupSentinelBlock
    (MachineBlock.wellFormed_seq
      (MachineBlock.wellFormed_seqList (fun B hB => by
        rcases List.mem_map.mp hB with ⟨op, _, rfl⟩; exact wellFormed_compileEmitOp op))
      wellFormed_erase0AndCopy1To0Block)

private theorem encodeForm_powMultForm_eq (k : Nat) :
    encodeForm (powMultForm k) =
      (List.replicate k powMultStepPrefix).flatten ++ encodeForm powMultBase := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [encodeForm_powMultForm_succ, ih]
    simp [List.replicate_succ, List.append_assoc]

private theorem encodeForm_eqConstBits_eq (bs : List Bool) :
    encodeForm (eqConstBits bs) =
      bs.flatMap (fun b => if b then eqConstBit1Prefix else eqConstBit0Prefix) ++
        encodeForm (.eq (.var 0) .zero) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | false => rw [encodeForm_eqConstBits_false, ih]; simp [List.append_assoc]
    | true => rw [encodeForm_eqConstBits_true, ih]; simp [List.append_assoc]

private theorem encodeForm_inputMatchForm_eq (x : List Bool) :
    encodeForm (inputMatchForm x) =
      x.flatMap (fun b => if b then inputBit1Prefix else inputBit0Prefix) ++
        encodeForm (.eq (.var 1) .zero) := by
  induction x with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | false => rw [encodeForm_inputMatchForm_false, ih]; simp [List.append_assoc]
    | true => rw [encodeForm_inputMatchForm_true, ih]; simp [List.append_assoc]

private theorem steps_skipNatTokBlock (pref bits suf out : List Bool) :
    ∃ t ≤ 3 * (bits.length + 1),
      Steps skipNatTokBlock.toMachine t
        { state := 0, head0 := pref.length + 1, head1 := out.length + 1,
          tape0 := shiftedTape (pref ++ encodeBitsTok bits ++ suf), tape1 := shiftedTape out }
        { state := skipNatTokBlock.numStates,
          head0 := (pref ++ encodeBitsTok bits).length + 1,
          head1 := out.length + 1,
          tape0 := shiftedTape (pref ++ encodeBitsTok bits ++ suf), tape1 := shiftedTape out } := by
  have hnop : ∀ t0 h0 (o : List Bool), Steps nopBlock.toMachine 1
      { state := 0, head0 := h0, head1 := o.length + 1, tape0 := t0, tape1 := shiftedTape o }
      { state := nopBlock.numStates, head0 := h0, head1 := (o ++ []).length + 1,
        tape0 := t0, tape1 := shiftedTape (o ++ []) } := by
    intro t0 h0 o
    simpa [nopBlock] using steps_nopBlock t0 (shiftedTape o) h0 (o.length + 1) (shiftedTape_end o)
  rcases steps_pairLoop10_gen wellFormed_nopBlock wellFormed_nopBlock wellFormed_nopBlock
    (by decide) (by decide) (by decide) [] [] [] 1 1 1 hnop hnop hnop pref bits suf out with
    ⟨t, ht, hrun⟩
  have hflat : bits.flatMap (fun b => if b then ([] : List Bool) else []) = [] := by
    induction bits with
    | nil => rfl
    | cons b r ih => cases b <;> simp
  simp only [hflat, List.append_nil] at hrun
  have hmax : max 1 (max 1 1) = 1 := rfl
  rw [hmax] at ht
  exact ⟨t, by omega, hrun⟩

private theorem steps_emitNatConstBlock (pref bits suf out : List Bool) :
    ∃ t ≤ (bits.length + 1) * (max eqConstBit0Prefix.length
        (max eqConstBit1Prefix.length (encodeForm (.eq (.var 0) .zero)).length) + 2),
      Steps emitNatConstBlock.toMachine t
        { state := 0, head0 := pref.length + 1, head1 := out.length + 1,
          tape0 := shiftedTape (pref ++ encodeBitsTok bits ++ suf), tape1 := shiftedTape out }
        { state := emitNatConstBlock.numStates,
          head0 := (pref ++ encodeBitsTok bits).length + 1,
          head1 := (out ++ encodeForm (eqConstBits bits)).length + 1,
          tape0 := shiftedTape (pref ++ encodeBitsTok bits ++ suf),
          tape1 := shiftedTape (out ++ encodeForm (eqConstBits bits)) } := by
  rcases steps_pairLoop10_gen (wellFormed_emitBitsBlock _) (wellFormed_emitBitsBlock _)
    (wellFormed_emitBitsBlock _)
    (by rw [emitBitsBlock_numStates]; exact eqConstBit0Prefix_pos)
    (by rw [emitBitsBlock_numStates]; exact eqConstBit1Prefix_pos)
    (by rw [emitBitsBlock_numStates]; exact eqConstZero_pos)
    eqConstBit0Prefix eqConstBit1Prefix (encodeForm (.eq (.var 0) .zero))
    eqConstBit0Prefix.length eqConstBit1Prefix.length (encodeForm (.eq (.var 0) .zero)).length
    (fun t0 h0 o => steps_emitBitsBlock _ o t0 h0)
    (fun t0 h0 o => steps_emitBitsBlock _ o t0 h0)
    (fun t0 h0 o => steps_emitBitsBlock _ o t0 h0)
    pref bits suf out with ⟨t, ht, hrun⟩
  rw [encodeForm_eqConstBits_eq]
  refine ⟨t, ht, ?_⟩
  simpa [emitNatConstBlock, List.append_assoc] using hrun

private theorem steps_symDispatchBlock (v : Nat) (s : Sym) (pref suf out : List Bool) :
    ∃ t ≤ 2 + max (encodeForm (symEqForm v .blank)).length
        (max (encodeForm (symEqForm v .bit0)).length (encodeForm (symEqForm v .bit1)).length),
      Steps (symDispatchBlock v).toMachine t
        { state := 0, head0 := pref.length + 1, head1 := out.length + 1,
          tape0 := shiftedTape (pref ++ encodeSymTok s ++ suf), tape1 := shiftedTape out }
        { state := (symDispatchBlock v).numStates,
          head0 := (pref ++ encodeSymTok s).length + 1,
          head1 := (out ++ encodeForm (symEqForm v s)).length + 1,
          tape0 := shiftedTape (pref ++ encodeSymTok s ++ suf),
          tape1 := shiftedTape (out ++ encodeForm (symEqForm v s)) } := by
  let B0 := emitBitsBlock (encodeForm (symEqForm v .blank))
  let B1 := emitBitsBlock (encodeForm (symEqForm v .bit0))
  let B2 := emitBitsBlock (encodeForm (symEqForm v .bit1))
  cases s with
  | blank =>
    have h := steps_pairDispatchBlock (B00 := B0) (B01 := B1) (B10 := B2)
      (wellFormed_emitBitsBlock _) (wellFormed_emitBitsBlock _) (wellFormed_emitBitsBlock _)
      (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
      (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
      (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
      pref suf false false (by decide) out (out ++ encodeForm (symEqForm v .blank))
      (encodeForm (symEqForm v .blank)).length (steps_emitBitsBlock _ out _ _)
    refine ⟨_, Nat.add_le_add_left (le_max_left _ _) 2, ?_⟩
    simpa [symDispatchBlock, B0, B1, B2, encodeSymTok, List.append_assoc] using h
  | bit0 =>
    have h := steps_pairDispatchBlock (B00 := B0) (B01 := B1) (B10 := B2)
      (wellFormed_emitBitsBlock _) (wellFormed_emitBitsBlock _) (wellFormed_emitBitsBlock _)
      (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
      (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
      (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
      pref suf false true (by decide) out (out ++ encodeForm (symEqForm v .bit0))
      (encodeForm (symEqForm v .bit0)).length (steps_emitBitsBlock _ out _ _)
    refine ⟨_, Nat.add_le_add_left (le_trans (le_max_left _ _) (le_max_right _ _)) 2, ?_⟩
    simpa [symDispatchBlock, B0, B1, B2, encodeSymTok, List.append_assoc] using h
  | bit1 =>
    have h := steps_pairDispatchBlock (B00 := B0) (B01 := B1) (B10 := B2)
      (wellFormed_emitBitsBlock _) (wellFormed_emitBitsBlock _) (wellFormed_emitBitsBlock _)
      (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
      (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
      (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
      pref suf true false (by decide) out (out ++ encodeForm (symEqForm v .bit1))
      (encodeForm (symEqForm v .bit1)).length (steps_emitBitsBlock _ out _ _)
    refine ⟨_, Nat.add_le_add_left (le_trans (le_max_right _ _) (le_max_right _ _)) 2, ?_⟩
    simpa [symDispatchBlock, B0, B1, B2, encodeSymTok, List.append_assoc] using h

private theorem steps_dirDispatchBlock (v1 v2 : Nat) (d : Dir) (pref suf out : List Bool) :
    ∃ t ≤ 2 + max (encodeForm (dirMoveForm v1 v2 .left)).length
        (max (encodeForm (dirMoveForm v1 v2 .stay)).length (encodeForm (dirMoveForm v1 v2 .right)).length),
      Steps (dirDispatchBlock v1 v2).toMachine t
        { state := 0, head0 := pref.length + 1, head1 := out.length + 1,
          tape0 := shiftedTape (pref ++ encodeDirTok d ++ suf), tape1 := shiftedTape out }
        { state := (dirDispatchBlock v1 v2).numStates,
          head0 := (pref ++ encodeDirTok d).length + 1,
          head1 := (out ++ encodeForm (dirMoveForm v1 v2 d)).length + 1,
          tape0 := shiftedTape (pref ++ encodeDirTok d ++ suf),
          tape1 := shiftedTape (out ++ encodeForm (dirMoveForm v1 v2 d)) } := by
  let B0 := emitBitsBlock (encodeForm (dirMoveForm v1 v2 .left))
  let B1 := emitBitsBlock (encodeForm (dirMoveForm v1 v2 .stay))
  let B2 := emitBitsBlock (encodeForm (dirMoveForm v1 v2 .right))
  cases d with
  | left =>
    have h := steps_pairDispatchBlock (B00 := B0) (B01 := B1) (B10 := B2)
      (wellFormed_emitBitsBlock _) (wellFormed_emitBitsBlock _) (wellFormed_emitBitsBlock _)
      (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
      (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
      (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
      pref suf false false (by decide) out (out ++ encodeForm (dirMoveForm v1 v2 .left))
      (encodeForm (dirMoveForm v1 v2 .left)).length (steps_emitBitsBlock _ out _ _)
    refine ⟨_, Nat.add_le_add_left (le_max_left _ _) 2, ?_⟩
    simpa [dirDispatchBlock, B0, B1, B2, encodeDirTok, List.append_assoc] using h
  | stay =>
    have h := steps_pairDispatchBlock (B00 := B0) (B01 := B1) (B10 := B2)
      (wellFormed_emitBitsBlock _) (wellFormed_emitBitsBlock _) (wellFormed_emitBitsBlock _)
      (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
      (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
      (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
      pref suf false true (by decide) out (out ++ encodeForm (dirMoveForm v1 v2 .stay))
      (encodeForm (dirMoveForm v1 v2 .stay)).length (steps_emitBitsBlock _ out _ _)
    refine ⟨_, Nat.add_le_add_left (le_trans (le_max_left _ _) (le_max_right _ _)) 2, ?_⟩
    simpa [dirDispatchBlock, B0, B1, B2, encodeDirTok, List.append_assoc] using h
  | right =>
    have h := steps_pairDispatchBlock (B00 := B0) (B01 := B1) (B10 := B2)
      (wellFormed_emitBitsBlock _) (wellFormed_emitBitsBlock _) (wellFormed_emitBitsBlock _)
      (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
      (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
      (by rw [emitBitsBlock_numStates]; exact encodeForm_pos _)
      pref suf true false (by decide) out (out ++ encodeForm (dirMoveForm v1 v2 .right))
      (encodeForm (dirMoveForm v1 v2 .right)).length (steps_emitBitsBlock _ out _ _)
    refine ⟨_, Nat.add_le_add_left (le_trans (le_max_right _ _) (le_max_right _ _)) 2, ?_⟩
    simpa [dirDispatchBlock, B0, B1, B2, encodeDirTok, List.append_assoc] using h

private theorem max3_le_add {a b c m : Nat} (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) :
    2 + max a (max b c) ≤ m + 2 := by
  omega

private theorem oneTrans_step_arith {a1 t2 a3 t4 t6 t8 t10 t12 t14 t15 n1 n2 : Nat}
    (ha1 : a1 ≤ 306) (ht2 : t2 ≤ 700 * (n1 + 1)) (ha3 : a3 ≤ 303)
    (ht4 : t4 ≤ 700 * (n2 + 1)) (ht6 : t6 ≤ 152) (ht8 : t8 ≤ 152)
    (ht10 : t10 ≤ 152) (ht12 : t12 ≤ 402) (ht14 : t14 ≤ 152) (ht15 : t15 ≤ 402) :
    a1 + (t2 + (a3 + (t4 + (3 + (t6 + (3 + (t8 + (3 + (t10 +
      (3 + (t12 + (3 + (t14 + (t15 + 0)))))))))))))) ≤
      4000 * (n1 + 1 + (n2 + 1) + 6) := by
  omega

private theorem steps_oneTransRuleBlock (tr : Trans) (pref suf out : List Bool) :
    ∃ t ≤ 4000 * (((natToBits tr.src).length + 1) + ((natToBits tr.dst).length + 1) + 6),
      Steps oneTransRuleBlock.toMachine t
        { state := 0, head0 := pref.length + 1, head1 := out.length + 1,
          tape0 := shiftedTape (pref ++ encodeNatTok tr.src ++ encodeNatTok tr.dst ++
            encodeSymTok tr.read0 ++ encodeSymTok tr.read1 ++ encodeSymTok tr.write0 ++
            encodeDirTok tr.dir0 ++ encodeSymTok tr.write1 ++ encodeDirTok tr.dir1 ++ suf),
          tape1 := shiftedTape out }
        { state := oneTransRuleBlock.numStates,
          head0 := (pref ++ encodeNatTok tr.src ++ encodeNatTok tr.dst ++
            encodeSymTok tr.read0 ++ encodeSymTok tr.read1 ++ encodeSymTok tr.write0 ++
            encodeDirTok tr.dir0 ++ encodeSymTok tr.write1 ++ encodeDirTok tr.dir1).length + 1,
          head1 := (out ++ [true, false, false] ++ encodeForm (transRuleForm tr)).length + 1,
          tape0 := shiftedTape (pref ++ encodeNatTok tr.src ++ encodeNatTok tr.dst ++
            encodeSymTok tr.read0 ++ encodeSymTok tr.read1 ++ encodeSymTok tr.write0 ++
            encodeDirTok tr.dir0 ++ encodeSymTok tr.write1 ++ encodeDirTok tr.dir1 ++ suf),
          tape1 := shiftedTape (out ++ [true, false, false] ++ encodeForm (transRuleForm tr)) } := by
  let t0 := shiftedTape (pref ++ encodeNatTok tr.src ++ encodeNatTok tr.dst ++
    encodeSymTok tr.read0 ++ encodeSymTok tr.read1 ++ encodeSymTok tr.write0 ++
    encodeDirTok tr.dir0 ++ encodeSymTok tr.write1 ++ encodeDirTok tr.dir1 ++ suf)
  have h1 := steps_emitBitsBlock ([true, false, false, false, true, true] ++ eqVarConstPrefix 20)
    out t0 (pref.length + 1)
  have h2_raw := steps_emitNatConstBlock pref (natToBits tr.src)
    (encodeNatTok tr.dst ++ encodeSymTok tr.read0 ++ encodeSymTok tr.read1 ++
      encodeSymTok tr.write0 ++ encodeDirTok tr.dir0 ++ encodeSymTok tr.write1 ++
      encodeDirTok tr.dir1 ++ suf)
    (out ++ ([true, false, false, false, true, true] ++ eqVarConstPrefix 20))
  rcases h2_raw with ⟨t2, ht2, h2⟩
  let p1 := pref ++ encodeNatTok tr.src
  let o2 := out ++ ([true, false, false, false, true, true] ++ eqVarConstPrefix 20) ++
    encodeForm (eqConstBits (natToBits tr.src))
  have h3 := steps_emitBitsBlock ([false, true, true] ++ eqVarConstPrefix 21) o2 t0 (p1.length + 1)
  rcases steps_emitNatConstBlock p1 (natToBits tr.dst)
    (encodeSymTok tr.read0 ++ encodeSymTok tr.read1 ++ encodeSymTok tr.write0 ++
      encodeDirTok tr.dir0 ++ encodeSymTok tr.write1 ++ encodeDirTok tr.dir1 ++ suf)
    (o2 ++ ([false, true, true] ++ eqVarConstPrefix 21)) with ⟨t4, ht4, h4⟩
  let p2 := p1 ++ encodeNatTok tr.dst
  let o4 := o2 ++ ([false, true, true] ++ eqVarConstPrefix 21) ++
    encodeForm (eqConstBits (natToBits tr.dst))
  have h5 := steps_emitBitsBlock [false, true, true] o4 t0 (p2.length + 1)
  rcases steps_symDispatchBlock 22 tr.read0 p2
    (encodeSymTok tr.read1 ++ encodeSymTok tr.write0 ++ encodeDirTok tr.dir0 ++
      encodeSymTok tr.write1 ++ encodeDirTok tr.dir1 ++ suf)
    (o4 ++ [false, true, true]) with ⟨t6, ht6, h6⟩
  let p3 := p2 ++ encodeSymTok tr.read0
  let o6 := o4 ++ [false, true, true] ++ encodeForm (symEqForm 22 tr.read0)
  have h7 := steps_emitBitsBlock [false, true, true] o6 t0 (p3.length + 1)
  rcases steps_symDispatchBlock 23 tr.read1 p3
    (encodeSymTok tr.write0 ++ encodeDirTok tr.dir0 ++ encodeSymTok tr.write1 ++
      encodeDirTok tr.dir1 ++ suf)
    (o6 ++ [false, true, true]) with ⟨t8, ht8, h8⟩
  let p4 := p3 ++ encodeSymTok tr.read1
  let o8 := o6 ++ [false, true, true] ++ encodeForm (symEqForm 23 tr.read1)
  have h9 := steps_emitBitsBlock [false, true, true] o8 t0 (p4.length + 1)
  rcases steps_symDispatchBlock 24 tr.write0 p4
    (encodeDirTok tr.dir0 ++ encodeSymTok tr.write1 ++ encodeDirTok tr.dir1 ++ suf)
    (o8 ++ [false, true, true]) with ⟨t10, ht10, h10⟩
  let p5 := p4 ++ encodeSymTok tr.write0
  let o10 := o8 ++ [false, true, true] ++ encodeForm (symEqForm 24 tr.write0)
  have h11 := steps_emitBitsBlock [false, true, true] o10 t0 (p5.length + 1)
  rcases steps_dirDispatchBlock 25 26 tr.dir0 p5
    (encodeSymTok tr.write1 ++ encodeDirTok tr.dir1 ++ suf)
    (o10 ++ [false, true, true]) with ⟨t12, ht12, h12⟩
  let p6 := p5 ++ encodeDirTok tr.dir0
  let o12 := o10 ++ [false, true, true] ++ encodeForm (dirMoveForm 25 26 tr.dir0)
  have h13 := steps_emitBitsBlock [false, true, true] o12 t0 (p6.length + 1)
  rcases steps_symDispatchBlock 27 tr.write1 p6 (encodeDirTok tr.dir1 ++ suf)
    (o12 ++ [false, true, true]) with ⟨t14, ht14, h14⟩
  let p7 := p6 ++ encodeSymTok tr.write1
  let o14 := o12 ++ [false, true, true] ++ encodeForm (symEqForm 27 tr.write1)
  rcases steps_dirDispatchBlock 28 29 tr.dir1 p7 suf o14 with ⟨t15, ht15, h15⟩
  let cEnd : Cfg :=
    { state := 0, head0 := (p7 ++ encodeDirTok tr.dir1).length + 1,
      head1 := (o14 ++ encodeForm (dirMoveForm 28 29 tr.dir1)).length + 1,
      tape0 := shiftedTape (p7 ++ encodeDirTok tr.dir1 ++ suf),
      tape1 := shiftedTape (o14 ++ encodeForm (dirMoveForm 28 29 tr.dir1)) }
  have htail := steps_seq h15 (Steps.zero (M := MachineBlock.empty.toMachine) cEnd)
    (by simp [shiftCfg, cEnd])
  have h14' := steps_seq h14 htail (by simp [shiftCfg, p7, o14, List.append_assoc])
  have h13' := steps_seq h13 h14' (by simp [shiftCfg, t0, p6, p5, p4, p3, p2, p1, List.append_assoc])
  have h12' := steps_seq h12 h13' (by simp [shiftCfg, t0, p6, p5, p4, p3, p2, p1, o12, List.append_assoc])
  have h11' := steps_seq h11 h12' (by simp [shiftCfg, t0, p5, p4, p3, p2, p1, List.append_assoc])
  have h10' := steps_seq h10 h11' (by simp [shiftCfg, t0, p5, p4, p3, p2, p1, o10, List.append_assoc])
  have h9' := steps_seq h9 h10' (by simp [shiftCfg, t0, p4, p3, p2, p1, List.append_assoc])
  have h8' := steps_seq h8 h9' (by simp [shiftCfg, t0, p4, p3, p2, p1, o8, List.append_assoc])
  have h7' := steps_seq h7 h8' (by simp [shiftCfg, t0, p3, p2, p1, List.append_assoc])
  have h6' := steps_seq h6 h7' (by simp [shiftCfg, t0, p3, p2, p1, o6, List.append_assoc])
  have h5' := steps_seq h5 h6' (by simp [shiftCfg, t0, p2, p1, List.append_assoc])
  have h4' := steps_seq h4 h5' (by simp [shiftCfg, t0, p2, p1, o4, encodeNatTok, List.append_assoc])
  have h3' := steps_seq h3 h4' (by simp [shiftCfg, t0, p1, encodeNatTok, List.append_assoc])
  have h2' := steps_seq h2 h3' (by simp [shiftCfg, t0, p1, o2, encodeNatTok, List.append_assoc])
  have h1' := steps_seq h1 h2' (by simp [shiftCfg, t0, encodeNatTok, List.append_assoc])
  have hout_eq : o14 ++ encodeForm (dirMoveForm 28 29 tr.dir1) =
      out ++ [true, false, false] ++ encodeForm (transRuleForm tr) := by
    simp only [o14, o12, o10, o8, o6, o4, o2, transRuleForm,
      encodeForm_eqVarConst_ne (show (20 : Nat) ≠ 0 by decide),
      encodeForm_eqVarConst_ne (show (21 : Nat) ≠ 0 by decide),
      eqConst, encodeForm, List.append_assoc, List.cons_append, List.nil_append]
  have heq20 : (eqVarConstPrefix 20).length ≤ 300 := by
    have h := congrArg List.length (encodeForm_eqVarConst_ne (show (20 : Nat) ≠ 0 by decide) 0)
    have hu := encodeForm_len_le_ub (maxVarForm_eqVarConst (by decide : 20 < 64) 0)
    have hs := formSizeUB_eqVarConst_le 20 0
    have hz : (natToBits 0).length = 0 := by simp [natToBits]
    simp only [List.length_append] at h; omega
  have heq21 : (eqVarConstPrefix 21).length ≤ 300 := by
    have h := congrArg List.length (encodeForm_eqVarConst_ne (show (21 : Nat) ≠ 0 by decide) 0)
    have hu := encodeForm_len_le_ub (maxVarForm_eqVarConst (by decide : 21 < 64) 0)
    have hs := formSizeUB_eqVarConst_le 21 0
    have hz : (natToBits 0).length = 0 := by simp [natToBits]
    simp only [List.length_append] at h; omega
  have hsym_b : ∀ (v : Nat) (s : Sym), v < 64 → (encodeForm (symEqForm v s)).length ≤ 150 := by
    intro v s hv
    have hmv : maxVarForm (symEqForm v s) < 64 := by
      cases s <;> simp only [symEqForm, termTwo, maxVarForm, maxVarTerm, max_lt_iff] <;> omega
    have hu := encodeForm_len_le_ub hmv
    have hs : formSizeUB (symEqForm v s) ≤ 30 := by cases s <;> simp [symEqForm, termTwo, formSizeUB, termSizeUB]
    omega
  have hdir_b : ∀ (v1 v2 : Nat) (d : Dir), v1 < 64 → v2 < 64 →
      (encodeForm (dirMoveForm v1 v2 d)).length ≤ 400 := by
    intro v1 v2 d h1 h2
    have hmv : maxVarForm (dirMoveForm v1 v2 d) < 64 := by
      cases d <;> simp only [dirMoveForm, maxVarForm, maxVarTerm, max_lt_iff] <;> omega
    have hu := encodeForm_len_le_ub hmv
    have hs : formSizeUB (dirMoveForm v1 v2 d) ≤ 80 := by
      cases d <;> simp [dirMoveForm, formSizeUB, termSizeUB]
    omega
  have ⟨hb0, hb1, hbz⟩ := eqConstBitPrefix_len_le
  have hs22b := hsym_b 22 .blank (by decide)
  have hs220 := hsym_b 22 .bit0 (by decide)
  have hs221 := hsym_b 22 .bit1 (by decide)
  have hs23b := hsym_b 23 .blank (by decide)
  have hs230 := hsym_b 23 .bit0 (by decide)
  have hs231 := hsym_b 23 .bit1 (by decide)
  have hs24b := hsym_b 24 .blank (by decide)
  have hs240 := hsym_b 24 .bit0 (by decide)
  have hs241 := hsym_b 24 .bit1 (by decide)
  have hd25l := hdir_b 25 26 .left (by decide) (by decide)
  have hd25s := hdir_b 25 26 .stay (by decide) (by decide)
  have hd25r := hdir_b 25 26 .right (by decide) (by decide)
  have hs27b := hsym_b 27 .blank (by decide)
  have hs270 := hsym_b 27 .bit0 (by decide)
  have hs271 := hsym_b 27 .bit1 (by decide)
  have hd28l := hdir_b 28 29 .left (by decide) (by decide)
  have hd28s := hdir_b 28 29 .stay (by decide) (by decide)
  have hd28r := hdir_b 28 29 .right (by decide) (by decide)
  have hmaxEq : max eqConstBit0Prefix.length
      (max eqConstBit1Prefix.length (encodeForm (.eq (.var 0) .zero)).length) + 2 ≤ 700 := by
    omega
  refine ⟨([true, false, false, false, true, true] ++ eqVarConstPrefix 20).length +
      (t2 + (([false, true, true] ++ eqVarConstPrefix 21).length +
        (t4 + (3 + (t6 + (3 + (t8 + (3 + (t10 + (3 + (t12 + (3 + (t14 + (t15 + 0)))))))))))))),
      ?_, ?_⟩
  · have hm2 : ((natToBits tr.src).length + 1) *
        (max eqConstBit0Prefix.length
          (max eqConstBit1Prefix.length (encodeForm (.eq (.var 0) .zero)).length) + 2) ≤
        700 * ((natToBits tr.src).length + 1) :=
      le_trans (Nat.mul_le_mul_left _ hmaxEq) (by rw [Nat.mul_comm])
    have hm4 : ((natToBits tr.dst).length + 1) *
        (max eqConstBit0Prefix.length
          (max eqConstBit1Prefix.length (encodeForm (.eq (.var 0) .zero)).length) + 2) ≤
        700 * ((natToBits tr.dst).length + 1) :=
      le_trans (Nat.mul_le_mul_left _ hmaxEq) (by rw [Nat.mul_comm])
    have hl1 : ([true, false, false, false, true, true] ++ eqVarConstPrefix 20).length ≤ 306 := by
      rw [List.length_append]; exact Nat.add_le_add_left heq20 6
    have hl3 : ([false, true, true] ++ eqVarConstPrefix 21).length ≤ 303 := by
      rw [List.length_append]; exact Nat.add_le_add_left heq21 3
    exact oneTrans_step_arith hl1 (le_trans ht2 hm2) hl3 (le_trans ht4 hm4)
      (le_trans ht6 (max3_le_add hs22b hs220 hs221))
      (le_trans ht8 (max3_le_add hs23b hs230 hs231))
      (le_trans ht10 (max3_le_add hs24b hs240 hs241))
      (le_trans ht12 (max3_le_add hd25l hd25s hd25r))
      (le_trans ht14 (max3_le_add hs27b hs270 hs271))
      (le_trans ht15 (max3_le_add hd28l hd28s hd28r))
  · have hseq_ns : ∀ A B : MachineBlock, (A.seq B).numStates = A.numStates + B.numStates :=
      fun _ _ => rfl
    have hemp_ns : MachineBlock.empty.numStates = 0 := rfl
    have hlen3 : [false, true, true].length = 3 := rfl
    simpa only [oneTransRuleBlock, MachineBlock.seqList, hseq_ns, hemp_ns, hlen3,
      shiftCfg, cEnd, t0, p7, p6, p5, p4, p3, p2, p1, hout_eq, List.append_assoc, Nat.add_assoc,
      Nat.add_zero] using h1'

private theorem steps_compileEmitOp (op : EmitOp) (M : FR74Machine) (k : Nat) (out : List Bool) :
    ∃ t ≤ 10000 * (machineTokens M + k + 1) + (evalEmitOp M k op).length + 25000,
      Steps (compileEmitOp op).toMachine t
        { state := 0, head0 := 1, head1 := out.length + 1,
          tape0 := shiftedTape (encodeMachine M ++ List.replicate k true),
          tape1 := shiftedTape out }
        { state := (compileEmitOp op).numStates, head0 := 1,
          head1 := (out ++ evalEmitOp M k op).length + 1,
          tape0 := shiftedTape (encodeMachine M ++ List.replicate k true),
          tape1 := shiftedTape (out ++ evalEmitOp M k op) } := by
  let rest := encodeMachine M ++ List.replicate k true
  have hrest_len : rest.length = 2 * machineTokens M + 2 + k := by
    simp [rest, encodeMachine_length]
  cases op with
  | const bs =>
    refine ⟨bs.length, by simp [evalEmitOp]; omega, steps_emitBitsBlock bs out (shiftedTape rest) 1⟩
  | powMultK =>
    rcases encodeMachine_token_pairs M with ⟨pairs, hplen, hno11, hmeq⟩
    have hnop : ∀ t0 h0 (o : List Bool), Steps nopBlock.toMachine 1
        { state := 0, head0 := h0, head1 := o.length + 1, tape0 := t0, tape1 := shiftedTape o }
        { state := nopBlock.numStates, head0 := h0, head1 := (o ++ []).length + 1,
          tape0 := t0, tape1 := shiftedTape (o ++ []) } := by
      intro t0 h0 o
      simpa [nopBlock] using steps_nopBlock t0 (shiftedTape o) h0 (o.length + 1) (shiftedTape_end o)
    have hloop := steps_pairLoop11_uniform wellFormed_nopBlock (by decide) [] 1 hnop
      [] (pairs.flatMap (fun p => [p.1, p.2])) ([true, true] ++ List.replicate k true) out
      (machineTokens M) ⟨pairs, hplen, hno11, rfl⟩
    have hflat0 : (List.replicate (machineTokens M) ([] : List Bool)).flatten = [] := by
      induction (machineTokens M) with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ih]
    simp only [hflat0, List.append_nil, List.nil_append, List.length_nil] at hloop
    have hexit := steps_pairLoop11_11 nopBlock nopBlock nopBlock
      (pairs.flatMap (fun p => [p.1, p.2])) (List.replicate k true) out
    have hsk : Steps skipMachineBlock.toMachine (machineTokens M * 3 + 2)
        { state := 0, head0 := 1, head1 := out.length + 1,
          tape0 := shiftedTape rest, tape1 := shiftedTape out }
        { state := skipMachineBlock.numStates, head0 := (encodeMachine M).length + 1,
          head1 := out.length + 1,
          tape0 := shiftedTape rest, tape1 := shiftedTape out } := by
      have hcomb := Steps.trans hloop hexit
      simpa [skipMachineBlock, rest, hmeq, List.append_assoc] using hcomb
    have hw := steps_whileBit1_emitBits powMultStepPrefix_pos (encodeMachine M) out k
    have hb := steps_emitBitsBlock (encodeForm powMultBase)
      (out ++ (List.replicate k powMultStepPrefix).flatten) (shiftedTape rest) (rest.length + 1)
    have hr := steps_rewind0Block rest
      (shiftedTape (out ++ (List.replicate k powMultStepPrefix).flatten ++ encodeForm powMultBase))
      ((out ++ (List.replicate k powMultStepPrefix).flatten ++ encodeForm powMultBase).length + 1)
      (shiftedTape_end _) (by omega) (le_refl _)
    have hstep := steps_seq hsk (steps_seq hw (steps_seq hb hr rfl) rfl) rfl
    have heq_out : out ++ (List.replicate k powMultStepPrefix).flatten ++ encodeForm powMultBase =
        out ++ evalEmitOp M k .powMultK := by
      simp [evalEmitOp, encodeForm_powMultForm_eq, List.append_assoc]
    have hpb := powMultStepPrefix_len_le
    have hkmul : k * (powMultStepPrefix.length + 1) ≤ 6501 * k :=
      le_trans (Nat.mul_le_mul_left k (by omega : powMultStepPrefix.length + 1 ≤ 6501))
        (by rw [Nat.mul_comm])
    refine ⟨machineTokens M * 3 + 2 +
        (k * (powMultStepPrefix.length + 1) + 1 +
          ((encodeForm powMultBase).length + (rest.length + 2))), ?_, ?_⟩
    · simp only [hrest_len]; omega
    · have hrew : (2 : Nat) = rewind0Block.numStates := rfl
      simpa [compileEmitOp, emitPowMultKBlock, MachineBlock.seq, shiftCfg, heq_out,
        rest, hrew, Nat.add_assoc] using hstep
  | powMultKB =>
    rcases encodeMachine_token_pairs M with ⟨pairs, hplen, hno11, hmeq⟩
    have hloop := steps_pairLoop11_uniform (wellFormed_emitBitsBlock powMultStepPrefix)
      (by rw [emitBitsBlock_numStates]; exact powMultStepPrefix_pos)
      powMultStepPrefix powMultStepPrefix.length
      (fun t0 h0 o => steps_emitBitsBlock powMultStepPrefix o t0 h0)
      [] (pairs.flatMap (fun p => [p.1, p.2])) ([true, true] ++ List.replicate k true) out
      (machineTokens M) ⟨pairs, hplen, hno11, rfl⟩
    simp only [List.nil_append, List.length_nil] at hloop
    have hexit := steps_pairLoop11_11 (emitBitsBlock powMultStepPrefix)
      (emitBitsBlock powMultStepPrefix) (emitBitsBlock powMultStepPrefix)
      (pairs.flatMap (fun p => [p.1, p.2])) (List.replicate k true)
      (out ++ (List.replicate (machineTokens M) powMultStepPrefix).flatten)
    have hsk := Steps.trans hloop hexit
    have hw := steps_whileBit1_emitBits powMultStepPrefix_pos (encodeMachine M)
      (out ++ (List.replicate (machineTokens M) powMultStepPrefix).flatten) k
    let tailBits := powMultStepPrefix ++ powMultStepPrefix ++ powMultStepPrefix ++ encodeForm powMultBase
    have hb := steps_emitBitsBlock tailBits
      (out ++ (List.replicate (machineTokens M) powMultStepPrefix).flatten ++
        (List.replicate k powMultStepPrefix).flatten)
      (shiftedTape rest) (rest.length + 1)
    have hr := steps_rewind0Block rest
      (shiftedTape (out ++ (List.replicate (machineTokens M) powMultStepPrefix).flatten ++
        (List.replicate k powMultStepPrefix).flatten ++ tailBits))
      ((out ++ (List.replicate (machineTokens M) powMultStepPrefix).flatten ++
        (List.replicate k powMultStepPrefix).flatten ++ tailBits).length + 1)
      (shiftedTape_end _) (by omega) (le_refl _)
    have hsk' : Steps (pairLoop11Block (emitBitsBlock powMultStepPrefix)
          (emitBitsBlock powMultStepPrefix) (emitBitsBlock powMultStepPrefix)).toMachine
        (machineTokens M * (2 + powMultStepPrefix.length) + 2)
        { state := 0, head0 := 1, head1 := out.length + 1,
          tape0 := shiftedTape rest, tape1 := shiftedTape out }
        { state := (pairLoop11Block (emitBitsBlock powMultStepPrefix)
            (emitBitsBlock powMultStepPrefix) (emitBitsBlock powMultStepPrefix)).numStates,
          head0 := (encodeMachine M).length + 1,
          head1 := (out ++ (List.replicate (machineTokens M) powMultStepPrefix).flatten).length + 1,
          tape0 := shiftedTape rest,
          tape1 := shiftedTape (out ++ (List.replicate (machineTokens M) powMultStepPrefix).flatten) } := by
      simpa [rest, hmeq, List.append_assoc] using hsk
    have hstep := steps_seq hsk' (steps_seq hw (steps_seq hb hr rfl) rfl) rfl
    have heq_out : out ++ (List.replicate (machineTokens M) powMultStepPrefix).flatten ++
        (List.replicate k powMultStepPrefix).flatten ++ tailBits =
        out ++ evalEmitOp M k .powMultKB := by
      have hrep : (List.replicate (machineTokens M) powMultStepPrefix).flatten ++
          (List.replicate k powMultStepPrefix).flatten ++
          (powMultStepPrefix ++ powMultStepPrefix ++ powMultStepPrefix) =
          (List.replicate (k + machineTokens M + 3) powMultStepPrefix).flatten := by
        have h1 : (List.replicate (machineTokens M) powMultStepPrefix).flatten ++
            (List.replicate k powMultStepPrefix).flatten =
            (List.replicate (machineTokens M + k) powMultStepPrefix).flatten := by
          rw [← List.flatten_append, ← List.replicate_add]
        have h2 : machineTokens M + k = k + machineTokens M := Nat.add_comm _ _
        have h3 : powMultStepPrefix ++ powMultStepPrefix ++ powMultStepPrefix =
            (List.replicate 3 powMultStepPrefix).flatten := by simp [List.append_assoc]
        rw [h1, h2, h3, ← List.flatten_append, ← List.replicate_add]
      simp only [evalEmitOp, encodeForm_powMultForm_eq, tailBits, ← List.append_assoc]
      rw [← hrep]
      simp [List.append_assoc]
    have hpb := powMultStepPrefix_len_le
    have hm1 : machineTokens M * (2 + powMultStepPrefix.length) ≤ 6502 * machineTokens M :=
      le_trans (Nat.mul_le_mul_left _ (by omega : 2 + powMultStepPrefix.length ≤ 6502))
        (by rw [Nat.mul_comm])
    have hm2 : k * (powMultStepPrefix.length + 1) ≤ 6501 * k :=
      le_trans (Nat.mul_le_mul_left _ (by omega : powMultStepPrefix.length + 1 ≤ 6501))
        (by rw [Nat.mul_comm])
    have htl : tailBits.length ≤ 20000 := by
      simp only [tailBits, List.length_append]; omega
    refine ⟨machineTokens M * (2 + powMultStepPrefix.length) + 2 +
        (k * (powMultStepPrefix.length + 1) + 1 +
          (tailBits.length + (rest.length + 2))), ?_, ?_⟩
    · simp only [hrest_len]; omega
    · have hseq_ns : ∀ A B : MachineBlock, (A.seq B).numStates = A.numStates + B.numStates :=
        fun _ _ => rfl
      have hrew : rewind0Block.numStates = 2 := rfl
      rw [heq_out] at hstep
      simpa only [compileEmitOp, emitPowMultKBBlock, hseq_ns, hrew, shiftCfg,
        rest, tailBits, Nat.add_assoc] using hstep
  | startConst =>
    have hrest_eq : rest = [] ++ encodeBitsTok (natToBits M.startState) ++
        (encodeNatTok M.acceptState ++ M.transitions.flatMap encodeTrans ++ [true, true] ++
          List.replicate k true) := by
      simp [rest, encodeMachine, encodeNatTok, List.append_assoc]
    rcases steps_emitNatConstBlock [] (natToBits M.startState)
      (encodeNatTok M.acceptState ++ M.transitions.flatMap encodeTrans ++ [true, true] ++
        List.replicate k true) out with ⟨t1, ht1, h1⟩
    rw [← hrest_eq] at h1
    have hlen_le : ([] ++ encodeBitsTok (natToBits M.startState)).length + 1 ≤ rest.length + 1 := by
      rw [hrest_eq]; simp
    have hr := steps_rewind0Block rest (shiftedTape (out ++ encodeForm (eqConst M.startState)))
      ((out ++ encodeForm (eqConst M.startState)).length + 1) (shiftedTape_end _) (by omega) hlen_le
    have hstep := steps_seq h1 hr rfl
    have hst_le : (natToBits M.startState).length + 1 ≤ machineTokens M := by
      simp only [machineTokens]; omega
    have ⟨hb0, hb1, hbz⟩ := eqConstBitPrefix_len_le
    have hm1 : ((natToBits M.startState).length + 1) *
        (max eqConstBit0Prefix.length (max eqConstBit1Prefix.length (encodeForm (.eq (.var 0) .zero)).length) + 2) ≤
        700 * machineTokens M :=
      le_trans (Nat.mul_le_mul_left _ (by omega : _ ≤ 700))
        (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 700 hst_le)
    refine ⟨t1 + (([] ++ encodeBitsTok (natToBits M.startState)).length + 1 + 1), ?_, ?_⟩
    · simp only [List.length_append, List.length_nil, encodeBitsTok_length]; omega
    · have hseq_ns : ∀ A B : MachineBlock, (A.seq B).numStates = A.numStates + B.numStates :=
        fun _ _ => rfl
      have hrew : rewind0Block.numStates = 2 := rfl
      simpa only [compileEmitOp, emitStartConstBlock, hseq_ns, hrew, shiftCfg, evalEmitOp,
        eqConst, rest, List.length_nil, Nat.zero_add, Nat.add_assoc] using hstep
  | acceptConst =>
    have hrest_eq1 : rest = [] ++ encodeBitsTok (natToBits M.startState) ++
        (encodeNatTok M.acceptState ++ M.transitions.flatMap encodeTrans ++ [true, true] ++
          List.replicate k true) := by
      simp [rest, encodeMachine, encodeNatTok, List.append_assoc]
    have hrest_eq2 : rest = encodeNatTok M.startState ++ encodeBitsTok (natToBits M.acceptState) ++
        (M.transitions.flatMap encodeTrans ++ [true, true] ++ List.replicate k true) := by
      simp [rest, encodeMachine, encodeNatTok, List.append_assoc]
    rcases steps_skipNatTokBlock [] (natToBits M.startState)
      (encodeNatTok M.acceptState ++ M.transitions.flatMap encodeTrans ++ [true, true] ++
        List.replicate k true) out with ⟨t1, ht1, h1⟩
    rw [← hrest_eq1] at h1
    rcases steps_emitNatConstBlock (encodeNatTok M.startState) (natToBits M.acceptState)
      (M.transitions.flatMap encodeTrans ++ [true, true] ++ List.replicate k true) out with
      ⟨t2, ht2, h2⟩
    rw [← hrest_eq2] at h2
    have hlen_le : (encodeNatTok M.startState ++ encodeBitsTok (natToBits M.acceptState)).length + 1 ≤
        rest.length + 1 := by
      rw [hrest_eq2]; simp
    have hr := steps_rewind0Block rest (shiftedTape (out ++ encodeForm (eqConst M.acceptState)))
      ((out ++ encodeForm (eqConst M.acceptState)).length + 1) (shiftedTape_end _) (by omega) hlen_le
    have hstep := steps_seq h1 (steps_seq h2 hr rfl) (by simp [shiftCfg, encodeNatTok])
    have hst_le : (natToBits M.startState).length + 1 + ((natToBits M.acceptState).length + 1) ≤
        machineTokens M := by
      simp only [machineTokens]; omega
    have ⟨hb0, hb1, hbz⟩ := eqConstBitPrefix_len_le
    have hm2 : ((natToBits M.acceptState).length + 1) *
        (max eqConstBit0Prefix.length (max eqConstBit1Prefix.length (encodeForm (.eq (.var 0) .zero)).length) + 2) ≤
        700 * machineTokens M :=
      le_trans (Nat.mul_le_mul_left _ (by omega : _ ≤ 700))
        (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 700 (by omega))
    refine ⟨t1 + (t2 + ((encodeNatTok M.startState ++
        encodeBitsTok (natToBits M.acceptState)).length + 1 + 1)), ?_, ?_⟩
    · simp only [List.length_append, encodeNatTok, encodeBitsTok_length]; omega
    · have hseq_ns : ∀ A B : MachineBlock, (A.seq B).numStates = A.numStates + B.numStates :=
        fun _ _ => rfl
      have hrew : rewind0Block.numStates = 2 := rfl
      simpa only [compileEmitOp, emitAcceptConstBlock, hseq_ns, hrew, shiftCfg, evalEmitOp,
        eqConst, rest, List.length_nil, Nat.zero_add, Nat.add_assoc] using hstep
  | inputMatch =>
    have h1 := steps_emitBitsBlock inputBit0Prefix out (shiftedTape rest) 1
    rcases steps_whileBit01_emitBits inputBit0Prefix_pos inputBit1Prefix_pos [] rest
      (out ++ inputBit0Prefix) with ⟨t2, ht2, h2⟩
    simp only [List.nil_append, List.length_nil] at h2
    have h3 := steps_emitBitsBlock (encodeForm (.eq (.var 1) .zero))
      (out ++ inputBit0Prefix ++ rest.flatMap (fun b => if b then inputBit1Prefix else inputBit0Prefix))
      (shiftedTape rest) (rest.length + 1)
    have hr := steps_rewind0Block rest
      (shiftedTape (out ++ inputBit0Prefix ++
        rest.flatMap (fun b => if b then inputBit1Prefix else inputBit0Prefix) ++
        encodeForm (.eq (.var 1) .zero)))
      ((out ++ inputBit0Prefix ++
        rest.flatMap (fun b => if b then inputBit1Prefix else inputBit0Prefix) ++
        encodeForm (.eq (.var 1) .zero)).length + 1)
      (shiftedTape_end _) (by omega) (le_refl _)
    have hstep := steps_seq h1 (steps_seq h2 (steps_seq h3 hr rfl) rfl) rfl
    have heq_out : out ++ inputBit0Prefix ++
        rest.flatMap (fun b => if b then inputBit1Prefix else inputBit0Prefix) ++
        encodeForm (.eq (.var 1) .zero) =
        out ++ evalEmitOp M k .inputMatch := by
      simp [evalEmitOp, encodeDiagInput, rest, encodeForm_inputMatchForm_eq, List.append_assoc]
    have ⟨hi0, hi1, hiz⟩ := inputBitPrefix_len_le
    have hm2 : rest.length * (max inputBit0Prefix.length inputBit1Prefix.length + 1) ≤
        700 * rest.length :=
      le_trans (Nat.mul_le_mul_left _ (by omega : _ ≤ 700)) (by rw [Nat.mul_comm])
    refine ⟨inputBit0Prefix.length +
        (t2 + ((encodeForm (.eq (.var 1) .zero)).length + (rest.length + 1 + 1))), ?_, ?_⟩
    · simp only [hrest_len] at ht2 hm2 ⊢; omega
    · have hseq_ns : ∀ A B : MachineBlock, (A.seq B).numStates = A.numStates + B.numStates :=
        fun _ _ => rfl
      have hrew : rewind0Block.numStates = 2 := rfl
      rw [heq_out] at hstep
      simpa only [compileEmitOp, emitInputMatchBlock, hseq_ns, hrew, shiftCfg,
        rest, Nat.add_assoc] using hstep
  | transList =>
    have hrest_eq1 : rest = [] ++ encodeBitsTok (natToBits M.startState) ++
        (encodeNatTok M.acceptState ++ M.transitions.flatMap encodeTrans ++ [true, true] ++
          List.replicate k true) := by
      simp [rest, encodeMachine, encodeNatTok, List.append_assoc]
    have hrest_eq2 : rest = encodeNatTok M.startState ++ encodeBitsTok (natToBits M.acceptState) ++
        (M.transitions.flatMap encodeTrans ++ [true, true] ++ List.replicate k true) := by
      simp [rest, encodeMachine, encodeNatTok, List.append_assoc]
    rcases steps_skipNatTokBlock [] (natToBits M.startState)
      (encodeNatTok M.acceptState ++ M.transitions.flatMap encodeTrans ++ [true, true] ++
        List.replicate k true) out with ⟨t1, ht1, h1⟩
    rw [← hrest_eq1] at h1
    rcases steps_skipNatTokBlock (encodeNatTok M.startState) (natToBits M.acceptState)
      (M.transitions.flatMap encodeTrans ++ [true, true] ++ List.replicate k true) out with
      ⟨t2, ht2, h2⟩
    rw [← hrest_eq2] at h2
    have hloop_trs : ∀ (trs : List Trans) (pref suf o : List Bool),
        ∃ t ≤ 5000 * (trs.map (fun tr =>
            1 + ((natToBits tr.src).length + 1) + ((natToBits tr.dst).length + 1) + 6)).sum + 2,
          Steps (pairLoop11Block oneTransRuleBlock nopBlock nopBlock).toMachine t
            { state := 0, head0 := pref.length + 1, head1 := o.length + 1,
              tape0 := shiftedTape (pref ++ trs.flatMap encodeTrans ++ [true, true] ++ suf),
              tape1 := shiftedTape o }
            { state := (pairLoop11Block oneTransRuleBlock nopBlock nopBlock).numStates,
              head0 := (pref ++ trs.flatMap encodeTrans ++ [true, true]).length + 1,
              head1 := (o ++ trs.flatMap (fun tr =>
                [true, false, false] ++ encodeForm (transRuleForm tr))).length + 1,
              tape0 := shiftedTape (pref ++ trs.flatMap encodeTrans ++ [true, true] ++ suf),
              tape1 := shiftedTape (o ++ trs.flatMap (fun tr =>
                [true, false, false] ++ encodeForm (transRuleForm tr))) } := by
      intro trs
      induction trs with
      | nil =>
        intro pref suf o
        have h := steps_pairLoop11_11 oneTransRuleBlock nopBlock nopBlock pref suf o
        refine ⟨2, by omega, ?_⟩
        simpa [List.append_assoc] using h
      | cons tr trs' ih =>
        intro pref suf o
        let body := encodeNatTok tr.src ++ encodeNatTok tr.dst ++
          encodeSymTok tr.read0 ++ encodeSymTok tr.read1 ++ encodeSymTok tr.write0 ++
          encodeDirTok tr.dir0 ++ encodeSymTok tr.write1 ++ encodeDirTok tr.dir1
        have hlist : pref ++ (tr :: trs').flatMap encodeTrans ++ [true, true] ++ suf =
            pref ++ false :: false :: (body ++ trs'.flatMap encodeTrans ++ [true, true] ++ suf) := by
          simp [encodeTrans, body, List.append_assoc]
        have hlist2 : pref ++ (tr :: trs').flatMap encodeTrans ++ [true, true] ++ suf =
            (pref ++ [false, false]) ++ body ++ (trs'.flatMap encodeTrans ++ [true, true] ++ suf) := by
          simp [encodeTrans, body, List.append_assoc]
        rcases steps_oneTransRuleBlock tr (pref ++ [false, false])
          (trs'.flatMap encodeTrans ++ [true, true] ++ suf) o with ⟨tb, htb, hbody⟩
        let t0s := shiftedTape (pref ++ false :: false ::
          (body ++ trs'.flatMap encodeTrans ++ [true, true] ++ suf))
        have hbody' : Steps oneTransRuleBlock.toMachine tb
            { state := 0, head0 := pref.length + 3, head1 := o.length + 1,
              tape0 := t0s, tape1 := shiftedTape o }
            { state := oneTransRuleBlock.numStates,
              head0 := (pref ++ encodeTrans tr).length + 1,
              head1 := (o ++ [true, false, false] ++ encodeForm (transRuleForm tr)).length + 1,
              tape0 := t0s,
              tape1 := shiftedTape (o ++ [true, false, false] ++ encodeForm (transRuleForm tr)) } := by
          simpa [t0s, encodeTrans, body, List.append_assoc] using hbody
        have hs1 := steps_pairLoop11_00 (B01 := nopBlock) (B10 := nopBlock)
          wellFormed_oneTransRuleBlock oneTransRuleBlock_numStates_pos
          pref (body ++ trs'.flatMap encodeTrans ++ [true, true] ++ suf) o
          (o ++ [true, false, false] ++ encodeForm (transRuleForm tr))
          ((pref ++ encodeTrans tr).length + 1) tb hbody'
        rw [← hlist] at hs1
        rcases ih (pref ++ encodeTrans tr) suf
          (o ++ [true, false, false] ++ encodeForm (transRuleForm tr)) with ⟨t_rem, ht_rem, hrem⟩
        have hlist3 : pref ++ encodeTrans tr ++ trs'.flatMap encodeTrans ++ [true, true] ++ suf =
            pref ++ (tr :: trs').flatMap encodeTrans ++ [true, true] ++ suf := by
          simp [List.append_assoc]
        have hlen3 : (pref ++ encodeTrans tr ++ trs'.flatMap encodeTrans ++ [true, true]).length =
            (pref ++ (tr :: trs').flatMap encodeTrans ++ [true, true]).length := by
          simp [List.append_assoc]
        rw [hlist3, hlen3] at hrem
        refine ⟨2 + tb + t_rem, ?_, ?_⟩
        · simp only [List.map_cons, List.sum_cons]; omega
        · have hcomb := Steps.trans hs1 hrem
          simpa [List.append_assoc] using hcomb
    rcases hloop_trs M.transitions (encodeNatTok M.startState ++ encodeNatTok M.acceptState)
      (List.replicate k true) out with ⟨t3, ht3, h3⟩
    have hrest_eq3 : encodeNatTok M.startState ++ encodeNatTok M.acceptState ++
        M.transitions.flatMap encodeTrans ++ [true, true] ++ List.replicate k true = rest := by
      simp [rest, encodeMachine, List.append_assoc]
    have hlen_end : (encodeNatTok M.startState ++ encodeNatTok M.acceptState ++
        M.transitions.flatMap encodeTrans ++ [true, true]).length = (encodeMachine M).length := by
      simp [encodeMachine, List.append_assoc]
    rw [hrest_eq3, hlen_end] at h3
    have h4 := steps_emitBitsBlock (encodeForm formFalse)
      (out ++ M.transitions.flatMap (fun tr => [true, false, false] ++ encodeForm (transRuleForm tr)))
      (shiftedTape rest) ((encodeMachine M).length + 1)
    have hle_rew : (encodeMachine M).length + 1 ≤ rest.length + 1 := by simp [rest]
    have hr := steps_rewind0Block rest
      (shiftedTape (out ++ M.transitions.flatMap (fun tr => [true, false, false] ++ encodeForm (transRuleForm tr)) ++
        encodeForm formFalse))
      ((out ++ M.transitions.flatMap (fun tr => [true, false, false] ++ encodeForm (transRuleForm tr)) ++
        encodeForm formFalse).length + 1)
      (shiftedTape_end _) (by omega) hle_rew
    have hstep := steps_seq h1 (steps_seq h2 (steps_seq h3 (steps_seq h4 hr rfl) rfl)
      (by simp [shiftCfg, encodeNatTok])) (by simp [shiftCfg, encodeNatTok])
    have heq_trs : ∀ trs : List Trans,
        trs.flatMap (fun tr => [true, false, false] ++ encodeForm (transRuleForm tr)) ++ encodeForm formFalse =
          encodeForm (transListForm trs) := by
      intro trs; induction trs with
      | nil => rfl
      | cons tr r ih =>
        simp only [List.flatMap_cons, List.append_assoc, transListForm, encodeForm]
        rw [← ih]
    have heq_out : out ++ M.transitions.flatMap (fun tr => [true, false, false] ++ encodeForm (transRuleForm tr)) ++
        encodeForm formFalse = out ++ evalEmitOp M k .transList := by
      rw [List.append_assoc, heq_trs, evalEmitOp]
    have hff_le : (encodeForm formFalse).length ≤ 20 := by
      have hu := encodeForm_len_le_ub (by decide : maxVarForm formFalse < 64)
      have hs : formSizeUB formFalse ≤ 4 := by decide
      omega
    refine ⟨t1 + (t2 + (t3 + ((encodeForm formFalse).length +
        ((encodeMachine M).length + 1 + 1)))), ?_, ?_⟩
    · simp only [machineTokens, encodeMachine_length] at ht1 ht2 ht3 ⊢; omega
    · have hseq_ns : ∀ A B : MachineBlock, (A.seq B).numStates = A.numStates + B.numStates :=
        fun _ _ => rfl
      have hrew : rewind0Block.numStates = 2 := rfl
      rw [heq_out] at hstep
      simpa only [compileEmitOp, emitTransListBlock, hseq_ns, hrew, shiftCfg,
        rest, List.length_nil, Nat.zero_add, Nat.add_assoc] using hstep

private theorem steps_compileEmitPlan (plan : List EmitOp) (M : FR74Machine) (k : Nat) (out : List Bool) :
    ∃ t ≤ plan.length * (10000 * (machineTokens M + k + 1) + 25000) + (evalEmitPlan M k plan).length,
      Steps (compileEmitPlan plan).toMachine t
        { state := 0, head0 := 1, head1 := out.length + 1,
          tape0 := shiftedTape (encodeMachine M ++ List.replicate k true),
          tape1 := shiftedTape out }
        { state := (compileEmitPlan plan).numStates, head0 := 1,
          head1 := (out ++ evalEmitPlan M k plan).length + 1,
          tape0 := shiftedTape (encodeMachine M ++ List.replicate k true),
          tape1 := shiftedTape (out ++ evalEmitPlan M k plan) } := by
  induction plan generalizing out with
  | nil =>
    refine ⟨0, by simp [evalEmitPlan], ?_⟩
    simpa [compileEmitPlan, MachineBlock.seqList, MachineBlock.empty, evalEmitPlan] using
      Steps.zero (M := (compileEmitPlan []).toMachine)
        { state := 0, head0 := 1, head1 := out.length + 1,
          tape0 := shiftedTape (encodeMachine M ++ List.replicate k true),
          tape1 := shiftedTape out }
  | cons op rest ih =>
    rcases steps_compileEmitOp op M k out with ⟨t1, ht1, h1⟩
    rcases ih (out ++ evalEmitOp M k op) with ⟨t2, ht2, h2⟩
    have hstep := steps_seq h1 h2 rfl
    refine ⟨t1 + t2, ?_, ?_⟩
    · simp only [evalEmitPlan, List.flatMap_cons, List.length_append, List.length_cons] at ht2 ⊢
      have hmul : (rest.length + 1) * (10000 * (machineTokens M + k + 1) + 25000) =
          rest.length * (10000 * (machineTokens M + k + 1) + 25000) +
          (10000 * (machineTokens M + k + 1) + 25000) := by ring
      omega
    · simpa [compileEmitPlan, MachineBlock.seqList, MachineBlock.seq, shiftCfg, evalEmitPlan,
        List.append_assoc] using hstep

/-- Linear overhead bound for `diagTransducerBlock` on `encodeDiagInput M k`. -/
def diagOverheadBound (M : FR74Machine) (k : Nat) : Nat :=
  3000000 * (machineTokens M + k + 1) + 10000000

/-- Exact deterministic execution of `diagTransducerBlock` on `encodeDiagInput M k`, producing
`encodeForm (.not (encodeAccept M (encodeDiagInput M k) k))` on tape 0 in linear time. -/
theorem steps_diagTransducerBlock (M : FR74Machine) (k : Nat) :
    ∃ t ≤ diagOverheadBound M k,
      Steps diagTransducerBlock.toMachine t
        (initCfg diagTransducerBlock.toMachine (encodeDiagInput M k))
        { state := diagTransducerBlock.numStates, head0 := 0, head1 := 0,
          tape0 := inputTape (encodeForm (.not (encodeAccept M (encodeDiagInput M k) k))),
          tape1 := fun _ => .blank } := by
  let rest := encodeMachine M ++ List.replicate k true
  let φ := PreForm.not (encodeAccept M (encodeDiagInput M k) k)
  have h1 := steps_setupSentinelBlock rest
  rcases steps_compileEmitPlan diagEmitPlan M k [] with ⟨t2, ht2, h2⟩
  have hplan_eq : evalEmitPlan M k diagEmitPlan = encodeForm φ :=
    (encodeForm_not_encodeAccept_eq_plan M k).symm
  simp only [List.nil_append, List.length_nil, hplan_eq] at h2 ht2
  have hφ_pos : 0 < (encodeForm φ).length := encodeForm_pos φ
  have h3 := steps_erase0AndCopy1To0Block rest (encodeForm φ) hφ_pos
  have hstep := steps_seq h1 (steps_seq h2 h3 rfl) rfl
  have hinit : initCfg setupSentinelBlock.toMachine (false :: rest) =
      initCfg diagTransducerBlock.toMachine (encodeDiagInput M k) := rfl
  rw [hinit] at hstep
  have hlen_φ : (encodeForm φ).length ≤ 5 * (1 + formSize (encodeAccept M (encodeDiagInput M k) k)) := by
    have hb := (encodeForm_length_bounds φ).2
    simpa [φ, formSize] using hb
  have hsz := formSize_encodeAccept_le M (encodeDiagInput M k) k
  have hdl : (encodeDiagInput M k).length = 2 * machineTokens M + 2 + k + 1 := by
    rw [encodeDiagInput_length, machineSize, encodeMachine_length]
  rw [hdl] at hsz
  have hpl_len : diagEmitPlan.length ≤ 70 := by decide
  have hmul : diagEmitPlan.length * (10000 * (machineTokens M + k + 1) + 25000) ≤
      70 * (10000 * (machineTokens M + k + 1) + 25000) := Nat.mul_le_mul_right _ hpl_len
  refine ⟨1 + (t2 + (2 * rest.length + 3 * (encodeForm φ).length + 5)), ?_, ?_⟩
  · have hrl : rest.length = 2 * machineTokens M + 2 + k := by simp [rest, encodeMachine_length]
    simp only [diagOverheadBound, fr74SizeCoeff] at hsz ⊢
    omega
  · simpa [diagTransducerBlock, MachineBlock.seq, setupSentinelBlock, erase0AndCopy1To0Block,
      shiftCfg, φ, Nat.add_assoc] using hstep

/-- Forward time simulation of `diagMachine D`: if `D` accepts the negated acceptance sentence
within `T` steps, then `diagMachine D` accepts `encodeDiagInput M k` within
`diagOverheadBound M k + 1 + T` steps. -/
theorem diagMachine_acceptsInTime_of (D M : FR74Machine) (k T : Nat)
    (hD : AcceptsInTime D (encodeForm (.not (encodeAccept M (encodeDiagInput M k) k))) T) :
    AcceptsInTime (diagMachine D) (encodeDiagInput M k) (diagOverheadBound M k + 1 + T) := by
  rcases steps_diagTransducerBlock M k with ⟨t_ov, h_ov, hrun⟩
  exact (splice_acceptsInTime_of D hrun hD).mono (by omega)

/-- Backward soundness of `diagMachine D`: if `diagMachine D` accepts `encodeDiagInput M k`, then
`D` accepts `encodeForm (.not (encodeAccept M (encodeDiagInput M k) k))`. -/
theorem diagMachine_accepts_implies (D M : FR74Machine) (k : Nat)
    (hacc : Accepts (diagMachine D) (encodeDiagInput M k)) :
    Accepts D (encodeForm (.not (encodeAccept M (encodeDiagInput M k) k))) := by
  rcases steps_diagTransducerBlock M k with ⟨_, _, hrun⟩
  exact splice_accepts_implies wellFormed_diagTransducerBlock D hrun hacc

/-! ## Section 5: Fischer–Rabin (1974) Theorem 1 (Super-Exponential Lower Bound) -/

/-- Explicit integer denominator `fr74Denom = 400000` in the doubly-exponential exponent
`2 ^ (2 ^ (n / fr74Denom))`. -/
def fr74Denom : Nat := 400000

/-- Explicit positive rational constant `c = 1 / 400000 > 0` for Fischer–Rabin (1974) Theorem 1. -/
def fr74Const : ℚ := (1 : ℚ) / (fr74Denom : ℚ)

/-- Positivity of `fr74Const`. -/
theorem fr74Const_pos : (0 : ℚ) < fr74Const := by
  unfold fr74Const fr74Denom; norm_num

/-- Exact identity relating `Nat.floor (fr74Const * n)` to integer division `n / fr74Denom`. -/
theorem floor_fr74Const_mul (n : Nat) :
    Nat.floor (fr74Const * (n : ℚ)) = n / fr74Denom := by
  rw [Nat.floor_eq_iff]
  · have hpos : (0 : ℚ) < (fr74Denom : ℚ) := by unfold fr74Denom; norm_num
    have hdiv := Nat.div_add_mod n fr74Denom
    have hmod : n % fr74Denom < fr74Denom := Nat.mod_lt n (by decide)
    constructor
    · rw [fr74Const, div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos]
      exact_mod_cast Nat.div_mul_le_self n fr74Denom
    · rw [fr74Const, div_mul_eq_mul_div, one_mul, div_lt_iff₀ hpos]
      have hlt : n < (n / fr74Denom + 1) * fr74Denom := by
        have : (n / fr74Denom + 1) * fr74Denom = fr74Denom * (n / fr74Denom) + fr74Denom := by ring
        omega
      exact_mod_cast hlt
  · exact mul_nonneg (le_of_lt fr74Const_pos) (Nat.cast_nonneg n)

private theorem formSize_encodeAccept_ge (M : FR74Machine) (x : List Bool) (k : Nat) :
    k ≤ formSize (encodeAccept M x k) := by
  have hpm : k ≤ formSize (powMultForm k) := by
    rw [formSize_powMultForm]
    have hd : 1 ≤ powMultStepDelta := by decide
    have : 1 * k ≤ powMultStepDelta * k := Nat.mul_le_mul_right k hd
    omega
  have hp22 : formSize (powMultForm k) ≤ formSize (pow22Form k) := by
    simp only [pow22Form, exList, formSize]; omega
  have hc1 : formSize (pow22Form k) ≤ formSize (acceptClause1 M k (k + machineTokens M + 3)) := by
    simp only [acceptClause1, bigAnd, callPow22, formSize]; omega
  have hall : formSize (acceptClause1 M k (k + machineTokens M + 3)) ≤ formSize (encodeAccept M x k) := by
    simp only [encodeAccept, bigAnd, exList, formSize]; omega
  omega

private theorem linear_le_pow22_pred (A B : Nat) :
    ∃ K : Nat, ∀ k ≥ K, A * (k + 1) + B + 1 ≤ pow22 (k - 1) := by
  refine ⟨A + B + 10, fun k hk => ?_⟩
  have h1 : k - 1 ≥ 1 := by omega
  have h2 : A * (k + 1) + B + 1 ≤ 2 ^ (k - 1 + 1) * (k + 1) := by
    have hAB : A + B + 1 ≤ 2 ^ (k - 1 + 1) := by
      have hlt := Nat.lt_two_pow_self (n := k)
      have heq : k - 1 + 1 = k := by omega
      rw [heq]; omega
    have hmul : (A + B + 1) * (k + 1) ≤ 2 ^ (k - 1 + 1) * (k + 1) := Nat.mul_le_mul_right _ hAB
    have hexp : (A + B + 1) * (k + 1) = A * (k + 1) + (B + 1) * (k + 1) := by ring
    have hB : B + 1 ≤ (B + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h3 : 2 ^ (k - 1 + 1) * (k + 1) ≤ 2 ^ (2 * k) := by
    have hk1 : k + 1 ≤ 2 ^ k := by
      have := Nat.lt_two_pow_self (n := k); omega
    have heq : k - 1 + 1 = k := by omega
    rw [heq, two_mul, pow_add]
    exact Nat.mul_le_mul_left _ hk1
  have h4 : 2 * k ≤ 2 ^ (k - 1) := by
    have hbase : ∀ m : Nat, 4 ≤ m → 2 * (m + 1) ≤ 2 ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm4 : 4 ≤ m
        · have h := ih hm4; rw [pow_succ]; omega
        · have hm3 : m = 3 := by omega
          subst hm3; decide
    have hkm : 4 ≤ k - 1 := by omega
    have h := hbase (k - 1) hkm
    have heq : k - 1 + 1 = k := by omega
    rwa [heq] at h
  have h5 : 2 ^ (2 * k) ≤ pow22 (k - 1) :=
    Nat.pow_le_pow_right (by decide) h4
  omega

/-- **Fischer–Rabin (1974) Theorem 1 (Infinitely-Often Form):**
For every nondeterministic two-tape machine `D` deciding `PresburgerLang` and every size threshold
`N₀`, there exists a closed true Presburger sentence `φ` with `N₀ ≤ formSize φ` and
`N₀ ≤ (encodeForm φ).length` such that `D` does NOT accept `encodeForm φ` within
`2 ^ (2 ^ Nat.floor (fr74Const * (encodeForm φ).length))` steps. -/
theorem fischer_rabin_1974_infinitely_often (D : FR74Machine)
    (hdec : DecidesLang D PresburgerLang) (N₀ : Nat) :
    ∃ φ : PreForm,
      IsClosed φ ∧
      PresburgerTruth φ ∧
      N₀ ≤ formSize φ ∧
      N₀ ≤ (encodeForm φ).length ∧
      ¬ AcceptsInTime D (encodeForm φ)
          (2 ^ (2 ^ Nat.floor (fr74Const * ((encodeForm φ).length : ℚ)))) := by
  let M := diagMachine D
  rcases linear_le_pow22_pred 3000000 (3000000 * machineTokens M + 10000000) with ⟨K_ov, hK_ov⟩
  let K_sz := 10 * machineTokens M + 100
  let k := max N₀ (max K_ov (max K_sz 2))
  let w := encodeDiagInput M k
  let ψ := encodeAccept M w k
  let φ := PreForm.not ψ
  have hcl_φ : IsClosed φ := encodeAccept_closed M w k
  have htruth_iff : PresburgerTruth φ ↔ ¬ AcceptsInTime M w (pow22 k) := by
    simp only [φ, PresburgerTruth, evalForm]
    exact not_congr (presburgerTruth_encodeAccept_iff M w k)
  have htruth : PresburgerTruth φ := by
    by_contra hfalse
    have hacc_time : AcceptsInTime M w (pow22 k) := by
      by_contra hna; exact hfalse (htruth_iff.mpr hna)
    have hD_acc : Accepts D (encodeForm φ) := diagMachine_accepts_implies D M k hacc_time.toAccepts
    have hlang : PresburgerLang (encodeForm φ) := (hdec (encodeForm φ)).mp hD_acc
    exact hfalse ((mem_presburgerLang_iff hcl_φ).mp hlang)
  have hnot_time_M : ¬ AcceptsInTime M w (pow22 k) := htruth_iff.mp htruth
  have hsz_ge : N₀ ≤ formSize φ := by
    have h1 := formSize_encodeAccept_ge M w k
    have h2 : N₀ ≤ k := le_max_left _ _
    have hφsz : formSize φ = 1 + formSize (encodeAccept M w k) := rfl
    omega
  have hlen_ge : N₀ ≤ (encodeForm φ).length :=
    le_trans hsz_ge (encodeForm_length_bounds φ).1
  refine ⟨φ, hcl_φ, htruth, hsz_ge, hlen_ge, ?_⟩
  intro hD_fast
  rw [floor_fr74Const_mul] at hD_fast
  have hM_fast := diagMachine_acceptsInTime_of D M k _ hD_fast
  have hlen_ub : (encodeForm φ).length ≤ 5 * (1 + formSize ψ) := by
    have hb := (encodeForm_length_bounds φ).2
    simpa [φ, formSize] using hb
  have hψ_ub : formSize ψ ≤ fr74SizeCoeff * (machineTokens M + w.length + k) + 120000 :=
    formSize_encodeAccept_le M w k
  have hw_len : w.length = 2 * machineTokens M + 2 + k + 1 := by
    simp only [w, encodeDiagInput_length, machineSize, encodeMachine_length]
  rw [hw_len] at hψ_ub
  have hdiv_le : (encodeForm φ).length / fr74Denom ≤ k - 1 := by
    have hk_sz : K_sz ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hlt_mul : (encodeForm φ).length < k * fr74Denom := by
      simp only [fr74SizeCoeff, fr74Denom, K_sz] at hψ_ub hk_sz ⊢
      omega
    have hdiv_lt : (encodeForm φ).length / fr74Denom < k :=
      Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    omega
  have hpow_le : 2 ^ (2 ^ ((encodeForm φ).length / fr74Denom)) ≤ pow22 (k - 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hdiv_le)
  have hov_le : diagOverheadBound M k + 1 ≤ pow22 (k - 1) := by
    have hk_ov : K_ov ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
    have h := hK_ov k hk_ov
    have hexp : diagOverheadBound M k + 1 =
        3000000 * (k + 1) + (3000000 * machineTokens M + 10000000) + 1 := by
      simp only [diagOverheadBound]; ring
    rw [hexp]; exact h
  have htotal_le : diagOverheadBound M k + 1 + 2 ^ (2 ^ ((encodeForm φ).length / fr74Denom)) ≤
      pow22 k := by
    have hsq : pow22 k = pow22 (k - 1) * pow22 (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by
        have : 2 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        omega
      conv_lhs => rw [hk1, pow22_succ]
    have hge2 : 2 ≤ pow22 (k - 1) := pow22_ge_two (k - 1)
    have h2mul : 2 * pow22 (k - 1) ≤ pow22 (k - 1) * pow22 (k - 1) :=
      Nat.mul_le_mul_right _ hge2
    omega
  exact hnot_time_M (hM_fast.mono htotal_le)

/-- **Fischer–Rabin (1974) Theorem 1 (Nondeterministic Class Form):**
Presburger arithmetic does not belong to `NTIME(2 ^ (2 ^ (n / fr74Denom)))`. -/
theorem presburger_not_in_NTIME_superexp :
    ¬ InNTIME (fun n => 2 ^ (2 ^ (n / fr74Denom))) PresburgerLang := by
  rintro ⟨D, hdec, htime⟩
  rcases fischer_rabin_1974_infinitely_often D hdec 0 with ⟨φ, hcl, htruth, _, _, hnot⟩
  rw [floor_fr74Const_mul] at hnot
  exact hnot (htime (encodeForm φ) ((mem_presburgerLang_iff hcl).mpr htruth))

/-- **Fischer–Rabin (1974) Theorem 1 (Deterministic Class Form):**
Presburger arithmetic does not belong to `DTIME(2 ^ (2 ^ (n / fr74Denom)))`. -/
theorem presburger_not_in_DTIME_superexp :
    ¬ InDTIME (fun n => 2 ^ (2 ^ (n / fr74Denom))) PresburgerLang :=
  fun h => presburger_not_in_NTIME_superexp (inDTIME_implies_inNTIME h)

/-! ## Section 6: Concrete Verified Witnesses and Quantifier-Free Decidability Contrast -/

/-- Concrete verified semantics and size witness for `multForm 0` (`1 * 1 = 1` with bound `2^{2^0} = 2`). -/
theorem witness_multForm_0 :
    evalForm (multForm 0) (fun i => match i with | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0) ∧
    formSize (multForm 0) ≤ 250 := by
  constructor
  · rw [evalForm_multForm]; decide
  · rw [formSize_multForm]; decide

/-- Concrete verified semantics and size witness for `multForm 1` (`2 * 3 = 6` with bound `2^{2^1} = 4`). -/
theorem witness_multForm_1 :
    evalForm (multForm 1) (fun i => match i with | 0 => 2 | 1 => 3 | 2 => 6 | _ => 0) ∧
    formSize (multForm 1) ≤ 800 := by
  constructor
  · rw [evalForm_multForm]; decide
  · rw [formSize_multForm]; decide

/-- Concrete verified semantics and size witness for `multForm 2` (`3 * 5 = 15` with bound `2^{2^2} = 16`). -/
theorem witness_multForm_2 :
    evalForm (multForm 2) (fun i => match i with | 0 => 3 | 1 => 5 | 2 => 15 | _ => 0) ∧
    formSize (multForm 2) ≤ 1400 := by
  constructor
  · rw [evalForm_multForm]; decide
  · rw [formSize_multForm]; decide

/-- Direct computable Boolean evaluator for quantifier-free Presburger formulas. -/
def evalQFBool : PreForm → (Nat → Nat) → Bool
  | .eq t₁ t₂, ρ => decide (evalTerm ρ t₁ = evalTerm ρ t₂)
  | .lt t₁ t₂, ρ => decide (evalTerm ρ t₁ < evalTerm ρ t₂)
  | .not φ, ρ => !evalQFBool φ ρ
  | .and φ ψ, ρ => evalQFBool φ ρ && evalQFBool ψ ρ
  | .or φ ψ, ρ => evalQFBool φ ρ || evalQFBool ψ ρ
  | .imp φ ψ, ρ => !evalQFBool φ ρ || evalQFBool ψ ρ
  | .ex _ _, _ => false
  | .all _ _, _ => false

/-- Exact soundness and completeness of `evalQFBool` on all quantifier-free Presburger formulas. -/
theorem evalQFBool_iff_evalForm (φ : PreForm) (hqf : IsQuantifierFree φ) (ρ : Nat → Nat) :
    evalQFBool φ ρ = true ↔ evalForm φ ρ := by
  induction φ with
  | eq t₁ t₂ => simp [evalQFBool, evalForm]
  | lt t₁ t₂ => simp [evalQFBool, evalForm]
  | not ψ ih =>
    have hq : IsQuantifierFree ψ := hqf
    simp only [evalQFBool, evalForm, Bool.not_eq_true', ← Bool.not_eq_true, ih hq]
  | and ψ χ ih1 ih2 =>
    have hq : IsQuantifierFree ψ ∧ IsQuantifierFree χ := by
      simp only [IsQuantifierFree, quantDepth] at hqf ⊢; omega
    simp only [evalQFBool, evalForm, Bool.and_eq_true, ih1 hq.1, ih2 hq.2]
  | or ψ χ ih1 ih2 =>
    have hq : IsQuantifierFree ψ ∧ IsQuantifierFree χ := by
      simp only [IsQuantifierFree, quantDepth] at hqf ⊢; omega
    simp only [evalQFBool, evalForm, Bool.or_eq_true, ih1 hq.1, ih2 hq.2]
  | imp ψ χ ih1 ih2 =>
    have hq : IsQuantifierFree ψ ∧ IsQuantifierFree χ := by
      simp only [IsQuantifierFree, quantDepth] at hqf ⊢; omega
    simp only [evalQFBool, evalForm, Bool.or_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, ih1 hq.1, ih2 hq.2]
    exact imp_iff_not_or.symm
  | ex _ _ _ => simp only [IsQuantifierFree, quantDepth] at hqf; omega
  | all _ _ _ => simp only [IsQuantifierFree, quantDepth] at hqf; omega

/-- Closed quantifier-free Presburger sentences are directly decidable by linear-time AST evaluation
at any assignment `ρ`, in sharp contrast to full quantified `Th(ℕ, +)` which requires `> 2^{2^{c n}}`
nondeterministic time. (Upper bounds for full quantified `Th(ℕ, +)` — Oppen's `2^{2^{2^{O(n)}}}`
deterministic quantifier elimination and Berman's `2^{2^{O(n)}}` alternating-time bound — remain
natural companion results.) -/
theorem evalQFBool_decides_closed_qf (φ : PreForm) (hqf : IsQuantifierFree φ)
    (hcl : IsClosed φ) (ρ : Nat → Nat) :
    evalQFBool φ ρ = true ↔ PresburgerTruth φ :=
  (evalQFBool_iff_evalForm φ hqf ρ).trans (evalForm_closed_iff hcl ρ)

end PNP.FR74Presburger
