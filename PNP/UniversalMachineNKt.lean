import PNP.BinaryMachine
import PNP.SelectedListDecoder
import PNP.OptimalProofSystems
import PNP.ConstructiveKarpLipton

/-!
# Universal Clocked `BinaryMachine` Levin `Kt` and Nondeterministic `nKt` Meta-Complexity

This module formulates deterministic Levin complexity (`bmKt`) and nondeterministic Levin
complexity (`bmNKt`) directly over coded three-symbol `PNP.BinaryMachine` Turing machines
and universal clocked simulation. Every definition and search procedure is fully computable
(`symIdx`, `bmLookup`, `bmStep`, `bmBoundedRun`, `bmEvaluate`, `encodeBM`/`decodeBM`,
`univRun`/`univAccept`, `firstBMKtIncompressibleWord`, `firstBMNKtIncompressibleWord`,
`satAssignVerifierBM`, and `bmKtWitnessSearch`), with the vast majority of theorems proved
strictly within `[propext, Quot.sound]` (without `Classical.choice`); the concrete
`BinaryBlock` SAT assignment verifier in Section 6 bridges into the repository's existing
`PNP.OptimalProofSystems` / `PNP.BinaryMachine.evaluate` compilation layer.

## Overview of Contents

1. **Prefix-Free Binary Encoding of `BinaryMachine.Program` (`encodeBM`, `parseBM`, `decodeBM`):**
   Every finite state table `M : BinaryMachine.Program` is encoded as a canonical self-delimiting
   binary word using logarithmic length-prefixed natural numbers (`encodeNatPF`), with verified
   bidirectional parsing (`parseBM_eq_some_iff`), full-word decoding (`decodeBM_encodeBM`),
   injectivity (`encodeBM_injective`), and agreement with `PNP.SelectedListDecoder`.

2. **Step-Counted `BinaryMachine` Word Output and Acceptance (`runBMOutput`, `runBMAccept`):**
   `runBMOutput M input t` executes `BinaryMachine.boundedRun M t (initial input)` and, upon
   reaching an explicit halt opcode (`0`), reads the contiguous binary word starting at the tape
   head until the first blank. `runBMAccept M input t` checks `BinaryMachine.evaluate M input t = some true`.
   Both operations are monotone in the step budget `t` and certify actual Mathlib `Turing.TM0`
   transition derivations (`runBMOutput_actual_transitions`, `runBMAccept_actual_transitions`).

3. **Universal Clocked `bmKt` and `bmNKt` (`HasBMKtBound`, `HasCondBMKtBound`, `HasBMNKtBound`, `HasCondBMNKtBound`):**
   Universal programs (`UnivProg`) execute arbitrary coded `BinaryMachine.Program`s on binary data
   and compose sequential pair-generators, while universal verifiers (`UnivVerifier`) execute
   arbitrary coded `BinaryMachine.Program` acceptors or certify equality with a universal generator.
   Raw single-machine bounds (`RawBMKtBound`, `RawBMNKtBound`) embed directly with constant `+1`
   tag overhead, and deterministic `bmKt` embeds directly into nondeterministic `bmNKt` with `+1`
   tag overhead (`hasCondBMKtBound_imp_hasCondBMNKtBound`).

4. **Invariance, Logarithmic Generator Bound, and Deterministic Pair Subadditivity:**
   - Any fixed clocked `BinaryMachine.Program` transducer `G` mapping seed `s` to `G(s)` in
     `c * (|s| + 2)^k` steps witnesses `bmKt(G(s)) ≤ |s| + O(|encodeBM G| + k * log(|s| + 2))`
     (`bm_generator_logarithmic_kt_bound`, alongside the raw single-machine bound
     `rawBM_generator_logarithmic_kt_bound`).
   - Deterministic pair generation satisfies the chain-rule upper bound
     `bmKt(pair x y) ≤ bmKt(x) + bmCondKt(y | x) + Nat.log2 (B₁ + B₂ + 1) + 7`
     (`bmKt_pair_subadditive`).

5. **Choice-Free Counting Incompressibility:**
   For every `n ≥ 1`, the explicit lexicographically first `n`-bit word escaping all `< n`-bit
   universal descriptions is constructed without choice for both deterministic `bmKt`
   (`exists_bmKt_incompressible_word`) and conditional nondeterministic `bmNKt`
   (`exists_bmNKt_incompressible_word`).

6. **Concrete `BinaryMachine` SAT Assignment Verifier and Witness-Asymmetry Collapse:**
   A fixed polynomial-time `BinaryMachine.Program` (`satAssignVerifierBM`, compiled via
   `PNP.BinaryBlock` and `PNP.OptimalProofSystems`) checks whether a candidate word `y` is an
   exact-length satisfying assignment of an encoded propositional formula `F`. Consequently:
   - Every uniquely satisfiable SAT instance `(F, w*)` unconditionally has logarithmic conditional
     nondeterministic complexity `bmCondNKt(w* | F) ≤ O(log(|F| + 2))`
     (`unique_sat_witness_tiny_cond_nkt`).
   - Conversely, if deterministic conditional complexity `bmCondKt(w* | F)` is logarithmic (or
     polylogarithmic) across uniquely satisfiable instances—or if deterministic Symmetry of
     Information compresses `w*` given `F`—an explicit choice-free universal search
     (`bmKtWitnessSearch`) recovers `w*` in polynomial (or quasipolynomial) time
     (`nkt_symmetry_of_information_collapses_unique_witness_search`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.UniversalMachineNKt

open PNP.BinaryMachine PNP.BinaryBlock PNP.BinarySubroutineComposition
open PNP.ClockedSearch PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.OptimalProofSystems

/-- Binary words over `{false, true}`. -/
abbrev Word := List Bool

/-! ## Section 1: Logarithmic Bounds, Prefix-Free Pairing, and `BinaryMachine` Codec -/

/-- Minimum binary bit-width strictly containing `n` (`n < 2 ^ bitWidth n`). -/
def bitWidth (n : Nat) : Nat := Nat.log2 n + 1

/-- Every natural number `n` is strictly smaller than `2 ^ (Nat.log2 n + 1)`. -/
theorem lt_two_pow_log2_succ (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      match n with
      | 0 => exact Nat.zero_lt_succ 1
      | 1 => exact Nat.lt_succ_self 1
      | n + 2 =>
          rw [Nat.log2_def]
          have hge : 2 ≤ n + 2 := by omega
          simp only [hge, ↓reduceIte, Nat.pow_succ]
          have h1 := ih ((n + 2) / 2) (by omega)
          omega

/-- Every natural number `n` satisfies `n < 2 ^ bitWidth n`. -/
theorem lt_two_pow_bitWidth (n : Nat) : n < 2 ^ bitWidth n :=
  lt_two_pow_log2_succ n

/-- If `n < 2 ^ (k + 1)`, then `Nat.log2 n ≤ k`. -/
theorem log2_le_of_lt_two_pow (n : Nat) : ∀ k : Nat, n < 2 ^ (k + 1) → Nat.log2 n ≤ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro k hlt
      match n, k with
      | 0, _ => exact Nat.zero_le _
      | 1, _ =>
          rw [show Nat.log2 1 = 0 from rfl]
          exact Nat.zero_le _
      | n + 2, 0 => omega
      | n + 2, k + 1 =>
          rw [Nat.log2_def]
          have hge : 2 ≤ n + 2 := by omega
          simp only [hge, ↓reduceIte]
          have hhalf : (n + 2) / 2 < 2 ^ (k + 1) := by rw [Nat.pow_succ] at hlt; omega
          have h1 := ih ((n + 2) / 2) (by omega) k hhalf
          omega

/-- Monotonicity of `Nat.log2`. -/
theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b :=
  log2_le_of_lt_two_pow a (Nat.log2 b) (Nat.lt_of_le_of_lt h (lt_two_pow_log2_succ b))

/-- Monotonicity of `bitWidth`. -/
theorem bitWidth_mono {a b : Nat} (h : a ≤ b) : bitWidth a ≤ bitWidth b :=
  Nat.add_le_add_right (log2_mono h) 1

/-- Linear upper bound `bitWidth n ≤ n + 1`. -/
theorem bitWidth_le_succ : ∀ n : Nat, bitWidth n ≤ n + 1 := by
  intro n
  unfold bitWidth
  have hlt : n < 2 ^ (n + 1) := by
    induction n with
    | zero => decide
    | succ k ih =>
        rw [Nat.pow_succ]
        have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        omega
  have hlog := log2_le_of_lt_two_pow n n hlt
  omega

/-- Lower bound `2 ^ Nat.log2 n ≤ n` for positive `n`. -/
theorem two_pow_log2_le (n : Nat) : 1 ≤ n → 2 ^ Nat.log2 n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hpos
      match n with
      | 0 => omega
      | 1 => decide
      | n + 2 =>
          rw [Nat.log2_def]
          have hge : 2 ≤ n + 2 := by omega
          simp only [hge, ↓reduceIte, Nat.pow_succ]
          have h1 := ih ((n + 2) / 2) (by omega) (by omega)
          omega

/-- Exact value `Nat.log2 (2 ^ k) = k`. -/
theorem log2_two_pow (k : Nat) : Nat.log2 (2 ^ k) = k := by
  have hle : Nat.log2 (2 ^ k) ≤ k := by
    apply log2_le_of_lt_two_pow
    rw [Nat.pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hge : k ≤ Nat.log2 (2 ^ k) := by
    have hlt := lt_two_pow_log2_succ (2 ^ k)
    -- If Nat.log2 (2^k) < k, then 2^(Nat.log2(2^k)+1) ≤ 2^k, contradicting hlt.
    rcases Nat.lt_or_ge (Nat.log2 (2 ^ k)) k with h | h
    · have hp : 2 ^ (Nat.log2 (2 ^ k) + 1) ≤ 2 ^ k :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) h
      omega
    · exact h
  omega

/-- Subadditive bound on `Nat.log2 (a * b + 1)`. -/
theorem log2_mul_add_one_le (a b : Nat) :
    Nat.log2 (a * b + 1) ≤ Nat.log2 (a + 1) + Nat.log2 (b + 1) + 1 := by
  have ha := lt_two_pow_log2_succ (a + 1)
  have hb := lt_two_pow_log2_succ (b + 1)
  have h1 : a * b + 1 ≤ (a + 1) * (b + 1) := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  have hmul : (a + 1) * (b + 1) < 2 ^ (Nat.log2 (a + 1) + 1) * 2 ^ (Nat.log2 (b + 1) + 1) :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha (Nat.succ_pos b))
      (Nat.mul_le_mul_left _ (Nat.le_of_lt hb))
  have hpow : (a + 1) * (b + 1) < 2 ^ ((Nat.log2 (a + 1) + Nat.log2 (b + 1) + 1) + 1) := by
    rw [← Nat.pow_add] at hmul
    have hexp : Nat.log2 (a + 1) + 1 + (Nat.log2 (b + 1) + 1) =
        (Nat.log2 (a + 1) + Nat.log2 (b + 1) + 1) + 1 := by omega
    rw [← hexp]
    exact hmul
  exact log2_le_of_lt_two_pow _ _ (Nat.lt_of_le_of_lt h1 hpow)

/-- Logarithmic bound on `Nat.log2 (x ^ k + 1)`. -/
theorem log2_pow_add_one_le (x k : Nat) :
    Nat.log2 (x ^ k + 1) ≤ k * (Nat.log2 (x + 1) + 1) + 1 := by
  have hx := lt_two_pow_log2_succ (x + 1)
  have hxp : x ^ k ≤ (2 ^ (Nat.log2 (x + 1) + 1)) ^ k :=
    Nat.pow_le_pow_left (by omega) k
  rw [← Nat.pow_mul, Nat.mul_comm] at hxp
  have hlt : x ^ k + 1 < 2 ^ ((k * (Nat.log2 (x + 1) + 1) + 1) + 1) := by
    rw [Nat.pow_succ, Nat.pow_succ]
    have : 1 ≤ 2 ^ (k * (Nat.log2 (x + 1) + 1)) := Nat.one_le_two_pow
    omega
  exact log2_le_of_lt_two_pow _ _ hlt

/-- Logarithmic bound on `Nat.log2 (c * m ^ k + 1)` in terms of `Nat.log2 m`. -/
theorem log2_mul_pow_add_one_le (c m k : Nat) :
    Nat.log2 (c * m ^ k + 1) ≤ Nat.log2 (c + 1) + k * Nat.log2 m + k + 2 := by
  have hm := lt_two_pow_log2_succ m
  have hpow : m ^ k ≤ (2 ^ (Nat.log2 m + 1)) ^ k := Nat.pow_le_pow_left (Nat.le_of_lt hm) k
  rw [← Nat.pow_mul, Nat.mul_comm] at hpow
  have hc := lt_two_pow_log2_succ (c + 1)
  have hprod : c * m ^ k + 1 ≤ (c + 1) * (2 ^ (k * (Nat.log2 m + 1)) + 1) := by
    have h1 : c * m ^ k ≤ c * 2 ^ (k * (Nat.log2 m + 1)) := Nat.mul_le_mul_left c hpow
    have h2 : c * 2 ^ (k * (Nat.log2 m + 1)) + 1 ≤
        (c + 1) * (2 ^ (k * (Nat.log2 m + 1)) + 1) := by
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    omega
  have hlt2 : 2 ^ (k * (Nat.log2 m + 1)) + 1 ≤ 2 ^ (k * (Nat.log2 m + 1) + 1) := by
    rw [Nat.pow_succ]
    have : 1 ≤ 2 ^ (k * (Nat.log2 m + 1)) := Nat.one_le_two_pow
    omega
  have hlt_all : c * m ^ k + 1 <
      2 ^ ((Nat.log2 (c + 1) + k * Nat.log2 m + k + 2) + 1) := by
    have hmul : (c + 1) * (2 ^ (k * (Nat.log2 m + 1)) + 1) <
        2 ^ (Nat.log2 (c + 1) + 1) * 2 ^ (k * (Nat.log2 m + 1) + 1) :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (Nat.succ_pos _))
        (Nat.mul_le_mul_left _ hlt2)
    rw [← Nat.pow_add] at hmul
    have hexp : Nat.log2 (c + 1) + 1 + (k * (Nat.log2 m + 1) + 1) ≤
        (Nat.log2 (c + 1) + k * Nat.log2 m + k + 2) + 1 := by
      rw [Nat.mul_add_one]
      omega
    exact Nat.lt_of_le_of_lt hprod
      (Nat.lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp))
  exact log2_le_of_lt_two_pow _ _ hlt_all

/-- Power-of-two bound from a logarithmic exponent: `2 ^ (c * Nat.log2 m) ≤ m ^ c` for `1 ≤ m`. -/
theorem two_pow_mul_log2_le {m : Nat} (hm : 1 ≤ m) (c : Nat) :
    2 ^ (c * Nat.log2 m) ≤ m ^ c := by
  rw [Nat.mul_comm, Nat.pow_mul]
  exact Nat.pow_le_pow_left (two_pow_log2_le m hm) c

/-- LSB-first fixed-width `w`-bit encoding of a natural number `n`. -/
def encodeNatBits : Nat → Nat → Word
  | 0, _ => []
  | w + 1, n => decide (n % 2 = 1) :: encodeNatBits w (n / 2)

/-- Length of `encodeNatBits w n` is exactly `w`. -/
@[simp] theorem encodeNatBits_length (w n : Nat) :
    (encodeNatBits w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp only [encodeNatBits, List.length_cons, ih]

/-- LSB-first natural number decoder inverting `encodeNatBits`. -/
def decodeNatBits : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * decodeNatBits bs

/-- Decoding `encodeNatBits w n` recovers `n % 2 ^ w`. -/
theorem decodeNatBits_encodeNatBits (w n : Nat) :
    decodeNatBits (encodeNatBits w n) = n % 2 ^ w := by
  induction w generalizing n with
  | zero =>
      rw [encodeNatBits, decodeNatBits, Nat.pow_zero, Nat.mod_one]
  | succ w ih =>
      simp only [encodeNatBits, decodeNatBits, ih]
      have hbit : (if decide (n % 2 = 1) then 1 else 0) = n % 2 := by
        rcases Nat.mod_two_eq_zero_or_one n with h | h
        · rw [h]; rfl
        · rw [h]; rfl
      rw [hbit, Nat.pow_succ']
      have h1 : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
      have h2 : 2 ^ w * (n / 2 / 2 ^ w) + n / 2 % 2 ^ w = n / 2 := Nat.div_add_mod (n / 2) (2 ^ w)
      have hmul : n = (2 * 2 ^ w) * (n / 2 / 2 ^ w) + (n % 2 + 2 * (n / 2 % 2 ^ w)) := by
        rw [← h2] at h1
        rw [Nat.mul_add, ← Nat.mul_assoc] at h1
        omega
      have hlt : n % 2 + 2 * (n / 2 % 2 ^ w) < 2 * 2 ^ w := by
        have hm := Nat.mod_lt (n / 2) (Nat.pow_pos (by decide : 0 < 2) (n := w))
        omega
      conv_rhs => rw [hmul]
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Re-encoding `decodeNatBits bs` at width `bs.length` reproduces `bs` identically. -/
theorem encodeNatBits_decodeNatBits (bs : Word) :
    encodeNatBits bs.length (decodeNatBits bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.length_cons, decodeNatBits, encodeNatBits]
      cases b with
      | false =>
          have hmod : (0 + 2 * decodeNatBits bs) % 2 = 0 := by omega
          have hdiv : (0 + 2 * decodeNatBits bs) / 2 = decodeNatBits bs := by omega
          simp only [Bool.false_eq_true, ↓reduceIte, hmod, hdiv, ih]
          rfl
      | true =>
          have hmod : (1 + 2 * decodeNatBits bs) % 2 = 1 := by omega
          have hdiv : (1 + 2 * decodeNatBits bs) / 2 = decodeNatBits bs := by omega
          simp only [↓reduceIte, hmod, hdiv, ih]
          rfl

/-- Canonical prefix-free `O(log (n + 2))` binary encoding of a natural number `n`. -/
def encodeNatPF (n : Nat) : Word :=
  SATCertificate.unary (bitWidth n) ++ encodeNatBits (bitWidth n) n

/-- Exact bit-length of `encodeNatPF n`. -/
@[simp] theorem encodeNatPF_length (n : Nat) :
    (encodeNatPF n).length = 2 * bitWidth n + 1 := by
  simp only [encodeNatPF, List.length_append, SATCertificate.unary_length, encodeNatBits_length]
  omega

/-- Every `encodeNatPF n` has length at least `3`. -/
theorem encodeNatPF_length_ge_three (n : Nat) : 3 ≤ (encodeNatPF n).length := by
  rw [encodeNatPF_length]
  unfold bitWidth
  omega

/-- Canonical prefix-free parser for `encodeNatPF`, enforcing exact `bitWidth` canonicity. -/
def parseNatPF (xs : Word) : Option (Nat × Word) := do
  let (w, tail) ← SATCertificate.parseUnary xs
  if w ≤ tail.length then
    let v := decodeNatBits (tail.take w)
    if w = bitWidth v then
      some (v, tail.drop w)
    else
      none
  else
    none

/-- Parsing `encodeNatPF n ++ rest` always returns `some (n, rest)`. -/
@[simp] theorem parseNatPF_append (n : Nat) (rest : Word) :
    parseNatPF (encodeNatPF n ++ rest) = some (n, rest) := by
  unfold parseNatPF encodeNatPF
  rw [List.append_assoc, SATCertificate.parseUnary_append]
  dsimp only [bind, Option.bind]
  have hle : bitWidth n ≤ (encodeNatBits (bitWidth n) n ++ rest).length := by
    rw [List.length_append, encodeNatBits_length]
    exact Nat.le_add_right _ _
  have htake : (encodeNatBits (bitWidth n) n ++ rest).take (bitWidth n) =
      encodeNatBits (bitWidth n) n :=
    List.take_left' (encodeNatBits_length (bitWidth n) n)
  have hdrop : (encodeNatBits (bitWidth n) n ++ rest).drop (bitWidth n) = rest :=
    List.drop_left' (encodeNatBits_length (bitWidth n) n)
  have hmod : n % 2 ^ bitWidth n = n := Nat.mod_eq_of_lt (lt_two_pow_bitWidth n)
  simp only [hle, ↓reduceIte, htake, hdrop, decodeNatBits_encodeNatBits, hmod]

/-- Canonical soundness of `parseNatPF`: a successful parse reconstructs the exact input prefix. -/
theorem parseNatPF_sound {xs : Word} {n : Nat} {rest : Word}
    (h : parseNatPF xs = some (n, rest)) : xs = encodeNatPF n ++ rest := by
  unfold parseNatPF at h
  obtain ⟨⟨w, tail⟩, hu, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · next hle =>
      split at h
      · next hw =>
          rcases Option.some.inj h with ⟨rfl, rfl⟩
          have hxs := SATCertificate.parseUnary_sound hu
          have hlen_take : (tail.take w).length = w := List.length_take_of_le hle
          have hbits : encodeNatBits w (decodeNatBits (tail.take w)) = tail.take w := by
            have hb := encodeNatBits_decodeNatBits (tail.take w)
            rw [hlen_take] at hb
            exact hb
          rw [hxs, encodeNatPF, List.append_assoc, ← hw, hbits, List.take_append_drop]
      · cases h
  · cases h

/-- Exact bidirectional specification of `parseNatPF`. -/
theorem parseNatPF_eq_some_iff (xs : Word) (n : Nat) (rest : Word) :
    parseNatPF xs = some (n, rest) ↔ xs = encodeNatPF n ++ rest :=
  ⟨parseNatPF_sound, fun h => h ▸ parseNatPF_append n rest⟩

/-- Self-delimiting logarithmic-overhead binary pairing `⟨x, y⟩ = encodeNatPF |x| ++ x ++ y`. -/
def pairWord (x y : Word) : Word :=
  encodeNatPF x.length ++ x ++ y

/-- Exact bit-length of `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = x.length + y.length + 2 * bitWidth x.length + 1 := by
  simp only [pairWord, List.length_append, encodeNatPF_length]
  omega

/-- Parse a self-delimiting binary pair `pairWord x y`. -/
def parsePairWord (xs : Word) : Option (Word × Word) := do
  let (len, tail) ← parseNatPF xs
  if len ≤ tail.length then
    some (tail.take len, tail.drop len)
  else
    none

/-- Parsing `pairWord x y` always recovers `some (x, y)`. -/
@[simp] theorem parsePairWord_pairWord (x y : Word) :
    parsePairWord (pairWord x y) = some (x, y) := by
  unfold parsePairWord pairWord
  rw [List.append_assoc, parseNatPF_append]
  dsimp only [bind, Option.bind]
  have hle : x.length ≤ (x ++ y).length := by rw [List.length_append]; omega
  simp only [hle, ↓reduceIte, List.take_left' rfl, List.drop_left' rfl]

/-- Injectivity of `pairWord`. -/
theorem pairWord_inj {x₁ y₁ x₂ y₂ : Word} (h : pairWord x₁ y₁ = pairWord x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hp := congrArg parsePairWord h
  simp only [parsePairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at hp
  exact hp

/-! ### Prefix-Free Binary Encoding of `BinaryMachine.Program` (`encodeBM` / `decodeBM`) -/

/-- Prefix-free encoding of a single `BinaryMachine.Instruction = (nextState, opcode)`. -/
def encodeInstruction (ins : BinaryMachine.Instruction) : Word :=
  encodeNatPF ins.1 ++ encodeNatPF ins.2

/-- Prefix-free parser for a single `BinaryMachine.Instruction`. -/
def parseInstruction (xs : Word) : Option (BinaryMachine.Instruction × Word) := do
  let (q, tail) ← parseNatPF xs
  let (op, rest) ← parseNatPF tail
  pure ((q, op), rest)

/-- Round-trip parsing of `encodeInstruction ins ++ rest`. -/
@[simp] theorem parseInstruction_append (ins : BinaryMachine.Instruction) (rest : Word) :
    parseInstruction (encodeInstruction ins ++ rest) = some (ins, rest) := by
  rcases ins with ⟨q, op⟩
  unfold parseInstruction encodeInstruction
  rw [List.append_assoc, parseNatPF_append]
  dsimp only [bind, Option.bind]
  rw [parseNatPF_append]
  rfl

/-- Canonical soundness of `parseInstruction`. -/
theorem parseInstruction_sound {xs : Word} {ins : BinaryMachine.Instruction} {rest : Word}
    (h : parseInstruction xs = some (ins, rest)) : xs = encodeInstruction ins ++ rest := by
  unfold parseInstruction at h
  obtain ⟨⟨q, tail⟩, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨op, r⟩, hop, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only [pure] at h
  rcases Option.some.inj h with ⟨rfl, rfl⟩
  rw [parseNatPF_sound hq, parseNatPF_sound hop, encodeInstruction, List.append_assoc]

/-- Prefix-free encoding of a fixed-count list of instructions. -/
def encodeInstructionList (row : List BinaryMachine.Instruction) : Word :=
  row.flatMap encodeInstruction

/-- Prefix-free parser for `n` consecutive instructions. -/
def parseInstructionList : Nat → Word → Option (List BinaryMachine.Instruction × Word)
  | 0, xs => some ([], xs)
  | n + 1, xs => do
      let (ins, tail) ← parseInstruction xs
      let (inss, rest) ← parseInstructionList n tail
      pure (ins :: inss, rest)

/-- Round-trip parsing of `encodeInstructionList row ++ rest`. -/
@[simp] theorem parseInstructionList_append (row : List BinaryMachine.Instruction) (rest : Word) :
    parseInstructionList row.length (encodeInstructionList row ++ rest) = some (row, rest) := by
  induction row with
  | nil => rfl
  | cons ins row ih =>
      unfold encodeInstructionList
      simp only [List.flatMap_cons, List.append_assoc, List.length_cons,
        parseInstructionList, parseInstruction_append, bind, Option.bind]
      change (parseInstructionList row.length (encodeInstructionList row ++ rest)).bind
        (fun a => some (ins :: a.1, a.2)) = some (ins :: row, rest)
      rw [ih]
      rfl

/-- Canonical soundness of `parseInstructionList`. -/
theorem parseInstructionList_sound :
    ∀ (n : Nat) {xs rest : Word} {row : List BinaryMachine.Instruction},
      parseInstructionList n xs = some (row, rest) →
      row.length = n ∧ xs = encodeInstructionList row ++ rest
  | 0, xs, rest, row, h => by
      simp only [parseInstructionList, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | n + 1, xs, rest, row, h => by
      unfold parseInstructionList at h
      obtain ⟨⟨ins, tail⟩, hins, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨inss, r⟩, hinss, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only [pure] at h
      rcases Option.some.inj h with ⟨rfl, rfl⟩
      obtain ⟨hlen, htail⟩ := parseInstructionList_sound n hinss
      refine ⟨by simp only [List.length_cons, hlen], ?_⟩
      simp only [parseInstruction_sound hins, htail, encodeInstructionList, List.flatMap_cons,
        List.append_assoc]

/-- Prefix-free encoding of one state row `List BinaryMachine.Instruction`. -/
def encodeRow (row : List BinaryMachine.Instruction) : Word :=
  encodeNatPF row.length ++ encodeInstructionList row

/-- Prefix-free parser for one state row. -/
def parseRow (xs : Word) : Option (List BinaryMachine.Instruction × Word) := do
  let (len, tail) ← parseNatPF xs
  parseInstructionList len tail

/-- Round-trip parsing of `encodeRow row ++ rest`. -/
@[simp] theorem parseRow_append (row : List BinaryMachine.Instruction) (rest : Word) :
    parseRow (encodeRow row ++ rest) = some (row, rest) := by
  unfold parseRow encodeRow
  rw [List.append_assoc, parseNatPF_append]
  dsimp only [bind, Option.bind]
  exact parseInstructionList_append row rest

/-- Canonical soundness of `parseRow`. -/
theorem parseRow_sound {xs rest : Word} {row : List BinaryMachine.Instruction}
    (h : parseRow xs = some (row, rest)) : xs = encodeRow row ++ rest := by
  unfold parseRow at h
  obtain ⟨⟨len, tail⟩, hlen, hlist⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, htail⟩ := parseInstructionList_sound len hlist
  rw [parseNatPF_sound hlen, htail, encodeRow, List.append_assoc]

/-- Prefix-free encoding of a fixed-count list of state rows. -/
def encodeRowList (rows : BinaryMachine.Program) : Word :=
  rows.flatMap encodeRow

/-- Prefix-free parser for `n` consecutive state rows. -/
def parseRowList : Nat → Word → Option (BinaryMachine.Program × Word)
  | 0, xs => some ([], xs)
  | n + 1, xs => do
      let (row, tail) ← parseRow xs
      let (rows, rest) ← parseRowList n tail
      pure (row :: rows, rest)

/-- Round-trip parsing of `encodeRowList M ++ rest`. -/
@[simp] theorem parseRowList_append (M : BinaryMachine.Program) (rest : Word) :
    parseRowList M.length (encodeRowList M ++ rest) = some (M, rest) := by
  induction M with
  | nil => rfl
  | cons row rows ih =>
      unfold encodeRowList
      simp only [List.flatMap_cons, List.append_assoc, List.length_cons,
        parseRowList, parseRow_append, bind, Option.bind]
      change (parseRowList rows.length (encodeRowList rows ++ rest)).bind
        (fun a => some (row :: a.1, a.2)) = some (row :: rows, rest)
      rw [ih]
      rfl

/-- Canonical soundness of `parseRowList`. -/
theorem parseRowList_sound :
    ∀ (n : Nat) {xs rest : Word} {M : BinaryMachine.Program},
      parseRowList n xs = some (M, rest) →
      M.length = n ∧ xs = encodeRowList M ++ rest
  | 0, xs, rest, M, h => by
      simp only [parseRowList, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | n + 1, xs, rest, M, h => by
      unfold parseRowList at h
      obtain ⟨⟨row, tail⟩, hrow, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨rows, r⟩, hrows, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only [pure] at h
      rcases Option.some.inj h with ⟨rfl, rfl⟩
      obtain ⟨hlen, htail⟩ := parseRowList_sound n hrows
      refine ⟨by simp only [List.length_cons, hlen], ?_⟩
      simp only [parseRow_sound hrow, htail, encodeRowList, List.flatMap_cons, List.append_assoc]

/-- Canonical self-delimiting binary encoding of an arbitrary `BinaryMachine.Program`. -/
def encodeBM (M : BinaryMachine.Program) : Word :=
  encodeNatPF M.length ++ encodeRowList M

/-- Canonical prefix-free parser recovering a `BinaryMachine.Program` and trailing bits. -/
def parseBM (xs : Word) : Option (BinaryMachine.Program × Word) := do
  let (numRows, tail) ← parseNatPF xs
  parseRowList numRows tail

/-- Exact full-word decoder for `encodeBM`, rejecting trailing bits. -/
def decodeBM (xs : Word) : Option BinaryMachine.Program :=
  match parseBM xs with
  | some (M, []) => some M
  | _ => none

/-- Every encoded `BinaryMachine.Program` has bit-length at least `3`. -/
theorem encodeBM_length_ge_three (M : BinaryMachine.Program) : 3 ≤ (encodeBM M).length := by
  unfold encodeBM
  rw [List.length_append]
  have h := encodeNatPF_length_ge_three M.length
  omega

/-- Prefix-free round-trip: `parseBM (encodeBM M ++ rest) = some (M, rest)`. -/
@[simp] theorem parseBM_append (M : BinaryMachine.Program) (rest : Word) :
    parseBM (encodeBM M ++ rest) = some (M, rest) := by
  unfold parseBM encodeBM
  rw [List.append_assoc, parseNatPF_append]
  dsimp only [bind, Option.bind]
  exact parseRowList_append M rest

/-- Canonical soundness of `parseBM`: every successful parse comes from `encodeBM M ++ rest`. -/
theorem parseBM_sound {xs rest : Word} {M : BinaryMachine.Program}
    (h : parseBM xs = some (M, rest)) : xs = encodeBM M ++ rest := by
  unfold parseBM at h
  obtain ⟨⟨numRows, tail⟩, hnum, hrows⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, htail⟩ := parseRowList_sound numRows hrows
  rw [parseNatPF_sound hnum, htail, encodeBM, List.append_assoc]

/-- Exact bidirectional characterization of `parseBM`. -/
theorem parseBM_eq_some_iff (xs : Word) (M : BinaryMachine.Program) (rest : Word) :
    parseBM xs = some (M, rest) ↔ xs = encodeBM M ++ rest :=
  ⟨parseBM_sound, fun h => h ▸ parseBM_append M rest⟩

/-- Full-word round-trip verification: `decodeBM (encodeBM M) = some M`. -/
@[simp] theorem decodeBM_encodeBM (M : BinaryMachine.Program) :
    decodeBM (encodeBM M) = some M := by
  unfold decodeBM
  have h := parseBM_append M []
  rw [List.append_nil] at h
  rw [h]

/-- Exact bidirectional characterization of `decodeBM`. -/
theorem decodeBM_eq_some_iff (xs : Word) (M : BinaryMachine.Program) :
    decodeBM xs = some M ↔ xs = encodeBM M := by
  constructor
  · intro h
    unfold decodeBM at h
    cases hp : parseBM xs with
    | none => rw [hp] at h; cases h
    | some p =>
        rw [hp] at h
        rcases p with ⟨M', rest⟩
        cases rest with
        | cons _ _ => cases h
        | nil =>
            cases Option.some.inj h
            simpa using parseBM_sound hp
  · intro h
    subst h
    exact decodeBM_encodeBM M

/-- Injectivity of `encodeBM` on `BinaryMachine.Program`. -/
theorem encodeBM_injective {M₁ M₂ : BinaryMachine.Program}
    (h : encodeBM M₁ = encodeBM M₂) : M₁ = M₂ := by
  have hd := congrArg decodeBM h
  simp only [decodeBM_encodeBM, Option.some.injEq] at hd
  exact hd

/-- Compatibility bridge with `PNP.SelectedListDecoder` and the numeric `Encodable` enumeration:
every numeric code `e : Nat` encodes cleanly under `encodeBM` and agrees step-for-step with
`SelectedListDecoder.selectedStep`. -/
theorem decodeBM_encodeBM_selectedStep (e : Nat) (c : BinaryMachine.Config) :
    decodeBM (encodeBM (BinaryMachine.decodeProgram e)) = some (BinaryMachine.decodeProgram e) ∧
    PNP.SelectedListDecoder.selectedStep e c =
      BinaryMachine.step (BinaryMachine.decodeProgram e) c :=
  ⟨decodeBM_encodeBM _, PNP.SelectedListDecoder.selectedStep_eq e c⟩

/-! ## Section 2: Step-Counted `BinaryMachine` Word Output and Acceptance Semantics -/

/-- Read contiguous Boolean tape symbols rightward from a list until the first blank `none`. -/
def readTapeRight : List BinaryMachine.Symbol → Word
  | [] => []
  | none :: _ => []
  | some b :: rs => b :: readTapeRight rs

/-- Read the contiguous output word starting at the tape head until the first blank `none`. -/
def readTapeWord : BinaryMachine.Symbol → List BinaryMachine.Symbol → Word
  | none, _ => []
  | some b, r => b :: readTapeRight r

/-- Reading the tape word from an initial configuration recovers the exact input word. -/
@[simp] theorem readTapeWord_initial (input : Word) :
    readTapeWord (BinaryMachine.initial input).2.2.1 (BinaryMachine.initial input).2.2.2 = input := by
  cases input with
  | nil => rfl
  | cons b bs =>
      simp only [BinaryMachine.initial, List.map_cons, List.head?_cons, Option.getD_some,
        List.tail_cons, readTapeWord]
      congr 1
      induction bs with
      | nil => rfl
      | cons c cs ih => simp only [List.map_cons, readTapeRight, ih]

/-- Length of `readTapeRight r` is bounded by `r.length`. -/
theorem readTapeRight_length_le : ∀ r : List BinaryMachine.Symbol, (readTapeRight r).length ≤ r.length
  | [] => Nat.zero_le _
  | none :: _ => Nat.zero_le _
  | some _ :: rs => Nat.succ_le_succ (readTapeRight_length_le rs)

/-- Length of `readTapeWord hd r` is bounded by `r.length + (if hd.isSome then 1 else 0)`. -/
theorem readTapeWord_length_le (hd : BinaryMachine.Symbol) (r : List BinaryMachine.Symbol) :
    (readTapeWord hd r).length ≤ r.length + (if hd.isSome then 1 else 0) := by
  cases hd with
  | none =>
      simp only [readTapeWord, List.length_nil]
      exact Nat.zero_le _
  | some b =>
      simp only [readTapeWord, List.length_cons, Option.isSome_some, ↓reduceIte]
      exact Nat.succ_le_succ (readTapeRight_length_le r)

/-- Explicit choice-free tape-symbol index (`none ↦ 0`, `some false ↦ 1`, `some true ↦ 2`). -/
def symIdx : BinaryMachine.Symbol → Nat
  | none => 0
  | some false => 1
  | some true => 2

/-- Agreement between `symIdx` and Mathlib's `Encodable.encode` on `BinaryMachine.Symbol`. -/
theorem symIdx_eq_encode (a : BinaryMachine.Symbol) :
    symIdx a = Encodable.encode a := by
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

/-- Choice-free state-table lookup matching `BinaryMachine.lookup`. -/
def bmLookup (p : BinaryMachine.Program) (q : Nat) (a : BinaryMachine.Symbol) :
    Option BinaryMachine.Instruction :=
  (p[q]?).bind (fun row => row[symIdx a]?)

/-- `bmLookup` agrees identically with `BinaryMachine.lookup`. -/
theorem bmLookup_eq_lookup (p : BinaryMachine.Program) (q : Nat) (a : BinaryMachine.Symbol) :
    bmLookup p q a = BinaryMachine.lookup p q a := by
  simp only [bmLookup, BinaryMachine.lookup, symIdx_eq_encode]

/-- Choice-free single-step transition matching `BinaryMachine.step`. -/
def bmStep (p : BinaryMachine.Program) (c : BinaryMachine.Config) : Option BinaryMachine.Config :=
  (bmLookup p c.1 c.2.2.1).bind fun ins =>
    if ins.1 < p.length then (BinaryMachine.action ins.2 c.2).map (ins.1, ·) else none

/-- `bmStep` agrees identically with `BinaryMachine.step`. -/
theorem bmStep_eq_step (p : BinaryMachine.Program) (c : BinaryMachine.Config) :
    bmStep p c = BinaryMachine.step p c := by
  simp only [bmStep, BinaryMachine.step, bmLookup_eq_lookup]

/-- Choice-free Boolean halt observation matching `BinaryMachine.haltOutput`. -/
def bmHaltOutput (p : BinaryMachine.Program) (c : BinaryMachine.Config) : Option Bool :=
  (bmLookup p c.1 c.2.2.1).bind fun ins => if ins.2 = 0 then c.2.2.1 else none

/-- `bmHaltOutput` agrees identically with `BinaryMachine.haltOutput`. -/
theorem bmHaltOutput_eq_haltOutput (p : BinaryMachine.Program) (c : BinaryMachine.Config) :
    bmHaltOutput p c = BinaryMachine.haltOutput p c := by
  simp only [bmHaltOutput, BinaryMachine.haltOutput, bmLookup_eq_lookup]

/-- Any configuration with `bmHaltOutput p c = some b` is halted under `bmStep`. -/
theorem bmHaltOutput_halts (p : BinaryMachine.Program) (c : BinaryMachine.Config) {b : Bool}
    (h : bmHaltOutput p c = some b) : bmStep p c = none := by
  unfold bmHaltOutput at h
  cases hl : bmLookup p c.1 c.2.2.1 with
  | none => rw [hl] at h; cases h
  | some ins =>
      rw [hl] at h
      dsimp only [Option.bind] at h
      split at h
      · next ho =>
          simp only [bmStep, hl, Option.bind, ho, BinaryMachine.action]
          split <;> rfl
      · cases h

/-- Choice-free step-counted bounded execution matching `BinaryMachine.boundedRun`. -/
def bmBoundedRun (p : BinaryMachine.Program) (fuel : Nat) (c : BinaryMachine.Config) :
    BinaryMachine.Config × Nat :=
  run (bmStep p) fuel c

private theorem run_congr_step {α : Type} {f g : Step α} (hfg : ∀ x, f x = g x) :
    ∀ (fuel : Nat) (c : α), run f fuel c = run g fuel c
  | 0, _ => rfl
  | fuel + 1, c => by
      simp only [run, hfg c]
      cases g c with
      | none => rfl
      | some c' => simp only [run_congr_step hfg fuel c']

/-- `bmBoundedRun` agrees identically with `BinaryMachine.boundedRun`. -/
theorem bmBoundedRun_eq_boundedRun (p : BinaryMachine.Program)
    (fuel : Nat) (c : BinaryMachine.Config) :
    bmBoundedRun p fuel c = BinaryMachine.boundedRun p fuel c := by
  rw [bmBoundedRun, BinaryMachine.boundedRun_eq]
  exact run_congr_step (bmStep_eq_step p) fuel c

/-- Step count returned by `bmBoundedRun` never exceeds `fuel`. -/
theorem bmBoundedRun_count_le (p : BinaryMachine.Program) :
    ∀ (fuel : Nat) (c : BinaryMachine.Config), (bmBoundedRun p fuel c).2 ≤ fuel
  | 0, _ => Nat.le_refl 0
  | fuel + 1, c => by
      simp only [bmBoundedRun, run]
      cases bmStep p c with
      | none => exact Nat.zero_le _
      | some c' => exact Nat.succ_le_succ (bmBoundedRun_count_le p fuel c')

/-- `bmBoundedRun` certifies an `Executes (bmStep p)` derivation of its reported step count. -/
theorem bmBoundedRun_executes (p : BinaryMachine.Program) :
    ∀ (fuel : Nat) (c : BinaryMachine.Config),
      Executes (bmStep p) c (bmBoundedRun p fuel c).2 (bmBoundedRun p fuel c).1
  | 0, c => Executes.refl c
  | fuel + 1, c => by
      simp only [bmBoundedRun, run]
      cases hs : bmStep p c with
      | none => exact Executes.refl c
      | some c' => exact Executes.next hs (bmBoundedRun_executes p fuel c')

/-- Choice-free halting lemma: running a halted derivation for `fuel ≥ t` steps ends at `(d, t)`. -/
private theorem bmRun_of_executes_to_halt {α : Type} (stepFn : Step α)
    {c d : α} {t : Nat} (he : Executes stepFn c t d) (hh : stepFn d = none) :
    ∀ fuel, t ≤ fuel → run stepFn fuel c = (d, t) := by
  induction he with
  | refl c =>
      intro fuel _
      cases fuel with
      | zero => rfl
      | succ _ => simp only [run, hh]
  | next hs _ ih =>
      intro fuel hle
      cases fuel with
      | zero => cases hle
      | succ k =>
          simp only [run, hs, ih hh k (Nat.le_of_succ_le_succ hle)]

/-- Choice-free clocked Boolean evaluation matching `BinaryMachine.evaluate`. -/
def bmEvaluate (p : BinaryMachine.Program) (input : Word) (fuel : Nat) : Option Bool :=
  bmHaltOutput p (bmBoundedRun p fuel (BinaryMachine.initial input)).1

/-- `bmEvaluate` agrees identically with `BinaryMachine.evaluate`. -/
theorem bmEvaluate_eq_evaluate (p : BinaryMachine.Program) (input : Word) (fuel : Nat) :
    bmEvaluate p input fuel = BinaryMachine.evaluate p input fuel := by
  simp only [bmEvaluate, BinaryMachine.evaluate, bmHaltOutput_eq_haltOutput,
    bmBoundedRun_eq_boundedRun]

/-- Choice-free trace specification of `bmEvaluate`. -/
theorem bmEvaluate_spec (p : BinaryMachine.Program) (input : Word) (fuel : Nat) (b : Bool) :
    bmEvaluate p input fuel = some b ↔
      ∃ t ≤ fuel, ∃ final,
        Executes (bmStep p) (BinaryMachine.initial input) t final ∧
        bmHaltOutput p final = some b := by
  constructor
  · intro h
    exact ⟨_, bmBoundedRun_count_le p fuel _, _, bmBoundedRun_executes p fuel _, h⟩
  · rintro ⟨t, ht, final, he, ho⟩
    unfold bmEvaluate bmBoundedRun
    rw [bmRun_of_executes_to_halt _ he (bmHaltOutput_halts p final ho) fuel ht]
    exact ho

/-- Choice-free monotonicity of `bmEvaluate` in the step budget `fuel`. -/
theorem bmEvaluate_mono {p : BinaryMachine.Program} {input : Word} {b : Bool} {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (h : bmEvaluate p input t₁ = some b) :
    bmEvaluate p input t₂ = some b := by
  obtain ⟨t, ht, final, he, ho⟩ := (bmEvaluate_spec p input t₁ b).mp h
  exact (bmEvaluate_spec p input t₂ b).mpr ⟨t, Nat.le_trans ht hle, final, he, ho⟩

/-- Explicit word-output observation at a halted `BinaryMachine` configuration:
an explicit halt opcode (`0`) yields the contiguous binary word starting at the tape head. -/
def haltTapeOutput (M : BinaryMachine.Program) (c : BinaryMachine.Config) : Option Word :=
  (bmLookup M c.1 c.2.2.1).bind fun ins =>
    if ins.2 = 0 then some (readTapeWord c.2.2.1 c.2.2.2) else none

/-- Any configuration with `haltTapeOutput M c = some x` is halted (`bmStep M c = none`). -/
theorem haltTapeOutput_halts (M : BinaryMachine.Program) (c : BinaryMachine.Config) {x : Word}
    (h : haltTapeOutput M c = some x) : bmStep M c = none := by
  unfold haltTapeOutput at h
  cases hl : bmLookup M c.1 c.2.2.1 with
  | none => rw [hl] at h; cases h
  | some ins =>
      rw [hl] at h
      dsimp only [Option.bind] at h
      split at h
      · next ho =>
          simp only [bmStep, hl, Option.bind, ho, BinaryMachine.action]
          split <;> rfl
      · cases h

/-- Step-counted word output of a `BinaryMachine.Program` on `input` within `t` transitions. -/
def runBMOutput (M : BinaryMachine.Program) (input : Word) (t : Nat) : Option Word :=
  haltTapeOutput M (bmBoundedRun M t (BinaryMachine.initial input)).1

/-- Exact trace characterization of `runBMOutput`. -/
theorem runBMOutput_spec (M : BinaryMachine.Program) (input : Word) (fuel : Nat) (x : Word) :
    runBMOutput M input fuel = some x ↔
      ∃ t ≤ fuel, ∃ final,
        Executes (bmStep M) (BinaryMachine.initial input) t final ∧
        haltTapeOutput M final = some x := by
  constructor
  · intro h
    exact ⟨_, bmBoundedRun_count_le M fuel _, _, bmBoundedRun_executes M fuel _, h⟩
  · rintro ⟨t, ht, final, he, ho⟩
    unfold runBMOutput bmBoundedRun
    rw [bmRun_of_executes_to_halt _ he (haltTapeOutput_halts M final ho) fuel ht]
    exact ho

/-- Monotonicity of `runBMOutput` in the step budget `t`: once halted, the output is permanent. -/
theorem runBMOutput_mono {M : BinaryMachine.Program} {input x : Word} {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (h : runBMOutput M input t₁ = some x) :
    runBMOutput M input t₂ = some x := by
  obtain ⟨t, ht, final, he, ho⟩ := (runBMOutput_spec M input t₁ x).mp h
  exact (runBMOutput_spec M input t₂ x).mpr ⟨t, Nat.le_trans ht hle, final, he, ho⟩

/-- Determinism of `runBMOutput` across arbitrary step budgets. -/
theorem runBMOutput_det {M : BinaryMachine.Program} {input x₁ x₂ : Word} {t₁ t₂ : Nat}
    (h₁ : runBMOutput M input t₁ = some x₁) (h₂ : runBMOutput M input t₂ = some x₂) :
    x₁ = x₂ := by
  have m₁ := runBMOutput_mono (Nat.le_max_left t₁ t₂) h₁
  have m₂ := runBMOutput_mono (Nat.le_max_right t₁ t₂) h₂
  rw [m₁] at m₂
  exact Option.some.inj m₂

/-- Every `Executes (bmStep M)` derivation is identically an `Executes (BinaryMachine.step M)`
derivation. -/
private theorem executes_bmStep_to_step {M : BinaryMachine.Program}
    {c d : BinaryMachine.Config} {t : Nat} (he : Executes (bmStep M) c t d) :
    Executes (BinaryMachine.step M) c t d := by
  induction he with
  | refl c => exact Executes.refl c
  | next hs _ ih =>
      rw [bmStep_eq_step] at hs
      exact Executes.next hs ih

/-- Every `runBMOutput` result certifies an actual Mathlib `Turing.TM0` halting derivation
within `t` transitions. -/
theorem runBMOutput_actual_transitions (M : BinaryMachine.Program) (input : Word) (fuel : Nat)
    {x : Word} (h : runBMOutput M input fuel = some x) :
    ∃ t ≤ fuel, ∃ final : BinaryMachine.Config,
      Executes (Turing.TM0.step (BinaryMachine.machine M))
        (Turing.TM0.init (input.map some)) t (BinaryMachine.toConfig final) ∧
      Turing.TM0.step (BinaryMachine.machine M) (BinaryMachine.toConfig final) = none ∧
      readTapeWord final.2.2.1 final.2.2.2 = x := by
  obtain ⟨t, ht, final, he, ho⟩ := (runBMOutput_spec M input fuel x).mp h
  have hread : readTapeWord final.2.2.1 final.2.2.2 = x := by
    unfold haltTapeOutput at ho
    cases hl : bmLookup M final.1 final.2.2.1 with
    | none => simp [hl] at ho
    | some ins =>
        rw [hl] at ho; dsimp only [Option.bind] at ho
        split at ho
        · exact Option.some.inj ho
        · cases ho
  refine ⟨t, ht, final, ?_, ?_, hread⟩
  · simpa only [BinaryMachine.initial_corresponds] using
      BinaryMachine.executes_toTM0 M (executes_bmStep_to_step he)
  · rw [← BinaryMachine.step_corresponds, ← bmStep_eq_step, haltTapeOutput_halts M final ho]
    rfl

private theorem action_right_length_le (op : Nat) (t t' : BinaryMachine.TapeData)
    (h : BinaryMachine.action op t = some t') :
    t'.2.2.length ≤ t.2.2.length + 1 := by
  rcases t with ⟨l, hd, r⟩
  unfold BinaryMachine.action at h
  split at h
  · cases Option.some.inj h; simp only [BinaryMachine.left, List.length_cons]; exact Nat.le_refl _
  · split at h
    · cases Option.some.inj h; simp only [BinaryMachine.right, List.length_tail]; omega
    · split at h
      · cases Option.some.inj h; simp only [BinaryMachine.write]; omega
      · split at h
        · cases Option.some.inj h; simp only [BinaryMachine.write]; omega
        · split at h
          · cases Option.some.inj h; simp only [BinaryMachine.write]; omega
          · cases h

private theorem executes_right_length_le (M : BinaryMachine.Program)
    {c d : BinaryMachine.Config} {t : Nat} (he : Executes (bmStep M) c t d) :
    d.2.2.2.length ≤ c.2.2.2.length + t := by
  induction he with
  | refl _ => omega
  | next hs _ ih =>
      unfold bmStep at hs
      obtain ⟨ins, _, hs⟩ := Option.bind_eq_some_iff.mp hs
      split at hs
      · obtain ⟨td', ha, heq⟩ := Option.map_eq_some_iff.mp hs
        subst heq
        have hstep := action_right_length_le ins.2 _ td' ha
        dsimp only at ih hstep ⊢
        omega
      · cases hs

/-- Output-length bound: `runBMOutput M input t = some x` implies `x.length ≤ input.length + t + 1`. -/
theorem runBMOutput_length_le {M : BinaryMachine.Program} {input x : Word} {t : Nat}
    (h : runBMOutput M input t = some x) : x.length ≤ input.length + t + 1 := by
  obtain ⟨t₀, ht₀, final, he, ho⟩ := (runBMOutput_spec M input t x).mp h
  have hread : readTapeWord final.2.2.1 final.2.2.2 = x := by
    unfold haltTapeOutput at ho
    cases hl : bmLookup M final.1 final.2.2.1 with
    | none => rw [hl] at ho; cases ho
    | some ins =>
        rw [hl] at ho; dsimp only [Option.bind] at ho
        split at ho
        · exact Option.some.inj ho
        · cases ho
  have hr1 := readTapeWord_length_le final.2.2.1 final.2.2.2
  rw [hread] at hr1
  have hr2 := executes_right_length_le M he
  have hinit : (BinaryMachine.initial input).2.2.2.length ≤ input.length := by
    cases input with
    | nil => exact Nat.zero_le _
    | cons b bs =>
        simp only [BinaryMachine.initial, List.map_cons, List.tail_cons, List.length_map,
          List.length_cons]
        omega
  have his : (if final.2.2.1.isSome then 1 else 0) ≤ 1 := by
    cases final.2.2.1
    · exact Nat.zero_le 1
    · exact Nat.le_refl 1
  omega

/-- Step-counted Boolean acceptance of a `BinaryMachine.Program` on `input` within `t` steps. -/
def runBMAccept (M : BinaryMachine.Program) (input : Word) (t : Nat) : Bool :=
  bmEvaluate M input t == some true

/-- Choice-free equivalence between `runBMAccept` and `bmEvaluate = some true`. -/
theorem runBMAccept_eq_true_iff (M : BinaryMachine.Program) (input : Word) (t : Nat) :
    runBMAccept M input t = true ↔ bmEvaluate M input t = some true := by
  unfold runBMAccept
  exact beq_iff_eq

/-- Equivalence between `runBMAccept` and `BinaryMachine.evaluate = some true`. -/
theorem runBMAccept_eq_evaluate_iff (M : BinaryMachine.Program) (input : Word) (t : Nat) :
    runBMAccept M input t = true ↔ BinaryMachine.evaluate M input t = some true := by
  rw [runBMAccept_eq_true_iff, bmEvaluate_eq_evaluate]

/-- Monotonicity of `runBMAccept` in the step budget `t`. -/
theorem runBMAccept_mono {M : BinaryMachine.Program} {input : Word} {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (h : runBMAccept M input t₁ = true) :
    runBMAccept M input t₂ = true := by
  rw [runBMAccept_eq_true_iff] at h ⊢
  exact bmEvaluate_mono hle h

/-- Every `runBMAccept` acceptance certifies an actual Mathlib `Turing.TM0` accepting derivation. -/
theorem runBMAccept_actual_transitions (M : BinaryMachine.Program) (input : Word) (t : Nat)
    (h : runBMAccept M input t = true) :
    ∃ t₀ ≤ t, ∃ final,
      Executes (Turing.TM0.step (BinaryMachine.machine M))
        (Turing.TM0.init (input.map some)) t₀ final ∧
      Turing.TM0.step (BinaryMachine.machine M) final = none ∧
      final.Tape.head = some true :=
  BinaryMachine.evaluate_actual_transitions M input t
    ((runBMAccept_eq_evaluate_iff M input t).mp h)

/-- Single-state identity machine that immediately halts and outputs its input word verbatim. -/
def echoBM : BinaryMachine.Program :=
  [[(0, 0), (0, 0), (0, 0)]]

/-- `echoBM` halts in `0` steps and outputs any input word `x` verbatim. -/
@[simp] theorem runBMOutput_echoBM (x : Word) (t : Nat) :
    runBMOutput echoBM x t = some x := by
  refine (runBMOutput_spec echoBM x t x).mpr ⟨0, Nat.zero_le t, BinaryMachine.initial x,
    Executes.refl _, ?_⟩
  have hread := readTapeWord_initial x
  unfold haltTapeOutput
  cases x with
  | nil => rfl
  | cons b bs =>
      cases b <;>
        simpa only [echoBM, BinaryMachine.initial, bmLookup, symIdx, List.map_cons,
          List.head?_cons, Option.getD_some, List.tail_cons, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.bind_some, ↓reduceIte] using congrArg some hread

/-! ### Conditional Input Framing and Raw Single-Machine `Kt` / `nKt` Bounds -/

/-- Conditional input framing for a `BinaryMachine` generator: empty auxiliary context passes
the data tape `d` directly, while non-empty auxiliary context `aux` pairs `pairWord aux d`. -/
def condInput (aux d : Word) : Word :=
  if aux.isEmpty then d else pairWord aux d

/-- On empty auxiliary context `[]`, `condInput [] d = d`. -/
@[simp] theorem condInput_nil (d : Word) : condInput [] d = d := rfl

/-- Length bound on `condInput aux d`. -/
theorem condInput_length_le (aux d : Word) :
    (condInput aux d).length ≤ 3 * aux.length + d.length + 3 := by
  unfold condInput
  cases aux with
  | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, List.length_nil]
      omega
  | cons a as =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, pairWord_length]
      have hbw := bitWidth_le_succ (a :: as).length
      omega

/-- Verifier input framing using `OptimalProofSystems.pairProof` so `BinaryBlock` verifiers can
unpack `(aux, y, d, w)` in cubic `BinaryMachine` time. -/
def verifInput (aux d y w : Word) : Word :=
  pairProof aux (pairProof y (pairProof d w))

/-- Exact bit-length of `verifInput aux d y w`. -/
@[simp] theorem verifInput_length (aux d y w : Word) :
    (verifInput aux d y w).length =
      2 * aux.length + 2 * y.length + 2 * d.length + w.length + 3 := by
  simp only [verifInput, pairProof_length]
  omega

/-- Raw single-machine deterministic Levin bound (`RawBMKtBound`): a single `BinaryMachine.Program`
`M` with data `d` outputs `x` from `condInput aux d` within `t` steps and total budget `≤ B`. -/
def RawBMKtBound (aux x : Word) (B : Nat) : Prop :=
  ∃ (M : BinaryMachine.Program) (d : Word) (t : Nat),
    (encodeBM M).length + d.length + Nat.log2 (t + 1) ≤ B ∧
    runBMOutput M (condInput aux d) t = some x

/-- Raw single-machine nondeterministic Levin bound (`RawBMNKtBound`): a single
`BinaryMachine.Program` verifier `V` with data `d` uniquely specifies `x` via witnesses `|w| ≤ t`. -/
def RawBMNKtBound (aux x : Word) (B : Nat) : Prop :=
  ∃ (V : BinaryMachine.Program) (d : Word) (t : Nat),
    (encodeBM V).length + d.length + Nat.log2 (t + 1) ≤ B ∧
    ∀ y : Word, (∃ w : Word, w.length ≤ t ∧ runBMAccept V (verifInput aux d y w) t = true) ↔ y = x

/-- Monotonicity of `RawBMKtBound` in the budget `B`. -/
theorem rawBMKtBound_mono {aux x : Word} {B₁ B₂ : Nat} (hle : B₁ ≤ B₂)
    (h : RawBMKtBound aux x B₁) : RawBMKtBound aux x B₂ := by
  rcases h with ⟨M, d, t, hc, hr⟩
  exact ⟨M, d, t, Nat.le_trans hc hle, hr⟩

/-- Monotonicity of `RawBMNKtBound` in the budget `B`. -/
theorem rawBMNKtBound_mono {aux x : Word} {B₁ B₂ : Nat} (hle : B₁ ≤ B₂)
    (h : RawBMNKtBound aux x B₁) : RawBMNKtBound aux x B₂ := by
  rcases h with ⟨V, d, t, hc, hr⟩
  exact ⟨V, d, t, Nat.le_trans hc hle, hr⟩

/-- Direct raw single-machine logarithmic generator bound: any fixed clocked `BinaryMachine.Program`
transducer `G` mapping seed `s` to `y` in `c * (|s| + 2)^k` steps gives
`RawBMKtBound [] y (|s| + |encodeBM G| + k * log2(|s| + 2) + log2(c + 1) + k + 2)`. -/
theorem rawBM_generator_logarithmic_kt_bound (G : BinaryMachine.Program) (c k : Nat)
    (s y : Word) (hgen : runBMOutput G s (c * (s.length + 2) ^ k) = some y) :
    RawBMKtBound [] y
      (s.length + (encodeBM G).length + k * Nat.log2 (s.length + 2) +
        Nat.log2 (c + 1) + k + 2) := by
  refine ⟨G, s, c * (s.length + 2) ^ k, ?_, by simpa using hgen⟩
  have hlog := log2_mul_pow_add_one_le c (s.length + 2) k
  omega

/-! ## Section 3: Universal Clocked `bmKt` and `bmNKt` Complexity -/

/-- Universal clocked `BinaryMachine` program syntax:
- `raw M d` executes an arbitrary coded `BinaryMachine.Program` `M` on binary data `d`
  (with conditional auxiliary context `aux`), charging literal `BinaryMachine.step` transitions.
- `pairSeq p₁ p₂` executes `p₁` on `aux` to produce `x`, then `p₂` on `x` to produce `y`,
  and emits `pairWord x y` provided `x.length + y.length ≤ t`. -/
inductive UnivProg where
  | raw (M : BinaryMachine.Program) (d : Word)
  | pairSeq (p₁ p₂ : UnivProg)

/-- Canonical prefix-free binary encoding of a universal clocked `BinaryMachine` program. -/
def encodeUnivProg : UnivProg → Word
  | .raw M d => false :: (encodeBM M ++ encodeNatPF d.length ++ d)
  | .pairSeq p₁ p₂ => true :: (encodeUnivProg p₁ ++ encodeUnivProg p₂)

/-- Every encoded `UnivProg` has length at least `7` bits. -/
theorem encodeUnivProg_length_ge_seven : ∀ p : UnivProg, 7 ≤ (encodeUnivProg p).length
  | .raw M d => by
      simp only [encodeUnivProg, List.length_cons, List.length_append]
      have hbm := encodeBM_length_ge_three M
      have hlen := encodeNatPF_length_ge_three d.length
      omega
  | .pairSeq p₁ p₂ => by
      simp only [encodeUnivProg, List.length_cons, List.length_append]
      have h1 := encodeUnivProg_length_ge_seven p₁
      have h2 := encodeUnivProg_length_ge_seven p₂
      omega

/-- Fuel-bounded canonical prefix-free parser for `encodeUnivProg`. -/
def parseUnivProgAux : Nat → Word → Option (UnivProg × Word)
  | 0, _ => none
  | _ + 1, false :: tail => do
      let (M, tail₁) ← parseBM tail
      let (dlen, tail₂) ← parseNatPF tail₁
      if dlen ≤ tail₂.length then
        some (.raw M (tail₂.take dlen), tail₂.drop dlen)
      else
        none
  | fuel + 1, true :: tail => do
      let (p₁, tail₁) ← parseUnivProgAux fuel tail
      let (p₂, rest) ← parseUnivProgAux fuel tail₁
      some (.pairSeq p₁ p₂, rest)
  | _ + 1, [] => none

/-- Prefix-free round-trip for `parseUnivProgAux`. -/
theorem parseUnivProgAux_append (p : UnivProg) :
    ∀ (fuel : Nat) (rest : Word), (encodeUnivProg p ++ rest).length ≤ fuel →
      parseUnivProgAux fuel (encodeUnivProg p ++ rest) = some (p, rest) := by
  induction p with
  | raw M d =>
      intro fuel rest hfuel
      cases fuel with
      | zero =>
          have h7 := encodeUnivProg_length_ge_seven (.raw M d)
          rw [List.length_append] at hfuel
          omega
      | succ fuel =>
          simp only [encodeUnivProg, List.cons_append, List.append_assoc, parseUnivProgAux,
            bind, Option.bind, parseBM_append, parseNatPF_append]
          have hle : d.length ≤ (d ++ rest).length := by rw [List.length_append]; omega
          simp only [hle, ↓reduceIte, List.take_left' rfl, List.drop_left' rfl]
  | pairSeq p₁ p₂ ih₁ ih₂ =>
      intro fuel rest hfuel
      cases fuel with
      | zero =>
          have h7 := encodeUnivProg_length_ge_seven (.pairSeq p₁ p₂)
          rw [List.length_append] at hfuel
          omega
      | succ fuel =>
          simp only [encodeUnivProg, List.cons_append, List.append_assoc] at hfuel ⊢
          have h1 : (encodeUnivProg p₁ ++ (encodeUnivProg p₂ ++ rest)).length ≤ fuel := by
            simp only [List.length_cons] at hfuel; omega
          have h2 : (encodeUnivProg p₂ ++ rest).length ≤ fuel := by
            rw [List.length_append] at h1; omega
          unfold parseUnivProgAux
          dsimp only [bind, Option.bind]
          rw [ih₁ fuel (encodeUnivProg p₂ ++ rest) h1]
          dsimp only [Option.bind]
          rw [ih₂ fuel rest h2]

/-- Canonical soundness of `parseUnivProgAux`: every successful parse reconstructs its prefix. -/
theorem parseUnivProgAux_sound :
    ∀ (fuel : Nat) {xs rest : Word} {p : UnivProg},
      parseUnivProgAux fuel xs = some (p, rest) → xs = encodeUnivProg p ++ rest
  | 0, _, _, _, h => by cases h
  | fuel + 1, [], _, _, h => by cases h
  | fuel + 1, false :: tail, rest, p, h => by
      unfold parseUnivProgAux at h
      obtain ⟨⟨M, tail₁⟩, hbm, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨dlen, tail₂⟩, hlen, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · next hle =>
          rcases Option.some.inj h with ⟨rfl, rfl⟩
          have hdlen : (tail₂.take dlen).length = dlen := List.length_take_of_le hle
          rw [parseBM_sound hbm, parseNatPF_sound hlen, encodeUnivProg, List.cons_append,
            List.append_assoc, List.append_assoc, hdlen, List.take_append_drop]
      · cases h
  | fuel + 1, true :: tail, rest, p, h => by
      unfold parseUnivProgAux at h
      obtain ⟨⟨p₁, tail₁⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨p₂, r⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
      rcases Option.some.inj h with ⟨rfl, rfl⟩
      rw [parseUnivProgAux_sound fuel h1, parseUnivProgAux_sound fuel h2, encodeUnivProg,
        List.cons_append, List.append_assoc]

/-- Canonical full-word decoder for `UnivProg`. -/
def decodeUnivProg (xs : Word) : Option UnivProg :=
  match parseUnivProgAux xs.length xs with
  | some (p, []) => some p
  | _ => none

/-- Full-word round-trip: `decodeUnivProg (encodeUnivProg p) = some p`. -/
@[simp] theorem decodeUnivProg_encodeUnivProg (p : UnivProg) :
    decodeUnivProg (encodeUnivProg p) = some p := by
  unfold decodeUnivProg
  have h := parseUnivProgAux_append p (encodeUnivProg p).length [] (by rw [List.append_nil])
  rw [List.append_nil] at h
  rw [h]

/-- Exact bidirectional characterization of `decodeUnivProg`. -/
theorem decodeUnivProg_eq_some_iff (xs : Word) (p : UnivProg) :
    decodeUnivProg xs = some p ↔ xs = encodeUnivProg p := by
  constructor
  · intro h
    unfold decodeUnivProg at h
    cases hp : parseUnivProgAux xs.length xs with
    | none => rw [hp] at h; cases h
    | some pr =>
        rw [hp] at h
        rcases pr with ⟨p', rest⟩
        cases rest with
        | cons _ _ => cases h
        | nil =>
            cases Option.some.inj h
            simpa using parseUnivProgAux_sound xs.length hp
  · intro h; subst h; exact decodeUnivProg_encodeUnivProg p

/-- Step-counted universal execution of `UnivProg` on auxiliary input `aux` within step budget `t`. -/
def univRun : UnivProg → Word → Nat → Option Word
  | .raw M d, aux, t => runBMOutput M (condInput aux d) t
  | .pairSeq p₁ p₂, aux, t =>
      match univRun p₁ aux t with
      | none => none
      | some x =>
          match univRun p₂ x t with
          | none => none
          | some y => if x.length + y.length ≤ t then some (pairWord x y) else none

/-- Monotonicity of `univRun` in the step budget `t`. -/
theorem univRun_mono :
    ∀ {p : UnivProg} {aux x : Word} {t₁ t₂ : Nat},
      t₁ ≤ t₂ → univRun p aux t₁ = some x → univRun p aux t₂ = some x
  | .raw M d, aux, x, t₁, t₂, hle, h => runBMOutput_mono hle h
  | .pairSeq p₁ p₂, aux, out, t₁, t₂, hle, h => by
      unfold univRun at h ⊢
      cases h1 : univRun p₁ aux t₁ with
      | none => rw [h1] at h; cases h
      | some x =>
          rw [h1] at h; dsimp only at h
          cases h2 : univRun p₂ x t₁ with
          | none => rw [h2] at h; cases h
          | some y =>
              rw [h2] at h; dsimp only at h
              split at h
              · next hsum =>
                  rw [univRun_mono hle h1]; dsimp only
                  rw [univRun_mono hle h2]; dsimp only
                  have hsum' : x.length + y.length ≤ t₂ := Nat.le_trans hsum hle
                  simp only [hsum', ↓reduceIte]
                  exact h
              · cases h

/-- Output-length bound for `univRun`: every produced output satisfies
`out.length ≤ 3 * aux.length + (encodeUnivProg p).length + 3 * t + 4`. -/
theorem univRun_output_length_le :
    ∀ (p : UnivProg) (aux out : Word) (t : Nat),
      univRun p aux t = some out →
      out.length ≤ 3 * aux.length + (encodeUnivProg p).length + 3 * t + 4
  | .raw M d, aux, out, t, h => by
      have hl := runBMOutput_length_le h
      have hc := condInput_length_le aux d
      have hd : d.length ≤ (encodeUnivProg (.raw M d)).length := by
        simp only [encodeUnivProg, List.length_cons, List.length_append]; omega
      omega
  | .pairSeq p₁ p₂, aux, out, t, h => by
      unfold univRun at h
      cases h1 : univRun p₁ aux t with
      | none => rw [h1] at h; cases h
      | some x =>
          rw [h1] at h; dsimp only at h
          cases h2 : univRun p₂ x t with
          | none => rw [h2] at h; cases h
          | some y =>
              rw [h2] at h; dsimp only at h
              split at h
              · next hsum =>
                  cases Option.some.inj h
                  rw [pairWord_length]
                  have hbw := bitWidth_le_succ x.length
                  omega
              · cases h

/-- Universal nondeterministic verifier syntax:
- `rawAcc V d` executes an arbitrary coded `BinaryMachine.Program` acceptor `V` on
  `verifInput aux d y w`.
- `fromGen p` certifies equality with the deterministic output of universal program `p`. -/
inductive UnivVerifier where
  | rawAcc (V : BinaryMachine.Program) (d : Word)
  | fromGen (p : UnivProg)

/-- Canonical prefix-free binary encoding of `UnivVerifier`. -/
def encodeUnivVerifier : UnivVerifier → Word
  | .rawAcc V d => false :: (encodeBM V ++ encodeNatPF d.length ++ d)
  | .fromGen p => true :: encodeUnivProg p

/-- Every encoded `UnivVerifier` has length at least `7` bits. -/
theorem encodeUnivVerifier_length_ge_seven :
    ∀ V : UnivVerifier, 7 ≤ (encodeUnivVerifier V).length
  | .rawAcc V d => by
      simp only [encodeUnivVerifier, List.length_cons, List.length_append]
      have hbm := encodeBM_length_ge_three V
      have hlen := encodeNatPF_length_ge_three d.length
      omega
  | .fromGen p => by
      simp only [encodeUnivVerifier, List.length_cons]
      have hp := encodeUnivProg_length_ge_seven p
      omega

/-- Canonical full-word decoder for `UnivVerifier`. -/
def decodeUnivVerifier (xs : Word) : Option UnivVerifier :=
  match xs with
  | false :: tail => do
      let (V, tail₁) ← parseBM tail
      let (dlen, tail₂) ← parseNatPF tail₁
      if dlen = tail₂.length then some (.rawAcc V tail₂) else none
  | true :: tail =>
      (decodeUnivProg tail).map UnivVerifier.fromGen
  | [] => none

/-- Full-word round-trip: `decodeUnivVerifier (encodeUnivVerifier V) = some V`. -/
@[simp] theorem decodeUnivVerifier_encodeUnivVerifier (V : UnivVerifier) :
    decodeUnivVerifier (encodeUnivVerifier V) = some V := by
  cases V with
  | rawAcc M d =>
      simp only [decodeUnivVerifier, encodeUnivVerifier, List.append_assoc,
        bind, Option.bind, parseBM_append, parseNatPF_append, ↓reduceIte]
  | fromGen p =>
      simp only [decodeUnivVerifier, encodeUnivVerifier, decodeUnivProg_encodeUnivProg,
        Option.map_some]

/-- Exact bidirectional characterization of `decodeUnivVerifier`. -/
theorem decodeUnivVerifier_eq_some_iff (xs : Word) (V : UnivVerifier) :
    decodeUnivVerifier xs = some V ↔ xs = encodeUnivVerifier V := by
  constructor
  · intro h
    cases xs with
    | nil => cases h
    | cons b tail =>
        cases b with
        | false =>
            unfold decodeUnivVerifier at h
            obtain ⟨⟨M, tail₁⟩, hbm, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨⟨dlen, tail₂⟩, hlen, h⟩ := Option.bind_eq_some_iff.mp h
            dsimp only at h
            split at h
            · next heq =>
                cases Option.some.inj h
                rw [parseBM_sound hbm, parseNatPF_sound hlen, heq, encodeUnivVerifier,
                  List.append_assoc]
            · cases h
        | true =>
            unfold decodeUnivVerifier at h
            obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
            rw [(decodeUnivProg_eq_some_iff tail p).mp hp, encodeUnivVerifier]
  · intro h; subst h; exact decodeUnivVerifier_encodeUnivVerifier V

/-- Step-counted universal acceptance semantics for `UnivVerifier` on `(aux, y, w)` within `t` steps. -/
def univAccept (V : UnivVerifier) (aux y w : Word) (t : Nat) : Bool :=
  match V with
  | .rawAcc M d => runBMAccept M (verifInput aux d y w) t
  | .fromGen p => univRun p aux t == some y

/-- Monotonicity of `univAccept` in the step budget `t`. -/
theorem univAccept_mono {V : UnivVerifier} {aux y w : Word} {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (h : univAccept V aux y w t₁ = true) :
    univAccept V aux y w t₂ = true := by
  cases V with
  | rawAcc M d => exact runBMAccept_mono hle h
  | fromGen p =>
      simp only [univAccept, beq_iff_eq] at h ⊢
      exact univRun_mono hle h

/-! ### Universal-Machine `bmKt` and `bmNKt` Complexity Predicates -/

/-- Conditional universal-machine deterministic Levin complexity `bmCondKt(x | aux) ≤ B`. -/
def HasCondBMKtBound (aux x : Word) (B : Nat) : Prop :=
  ∃ (p : UnivProg) (t : Nat),
    (encodeUnivProg p).length + Nat.log2 (t + 1) ≤ B ∧
    univRun p aux t = some x

/-- Unconditional universal-machine deterministic Levin complexity `bmKt(x) ≤ B`. -/
def HasBMKtBound (x : Word) (B : Nat) : Prop :=
  HasCondBMKtBound [] x B

/-- Conditional universal-machine nondeterministic Levin complexity `bmCondNKt(x | aux) ≤ B`:
some universal verifier `V` of cost `|encodeUnivVerifier V| + log2(t + 1) ≤ B` uniquely specifies
`x` via witnesses `|w| ≤ t`. -/
def HasCondBMNKtBound (aux x : Word) (B : Nat) : Prop :=
  ∃ (V : UnivVerifier) (t : Nat),
    (encodeUnivVerifier V).length + Nat.log2 (t + 1) ≤ B ∧
    ∀ y : Word, (∃ w : Word, w.length ≤ t ∧ univAccept V aux y w t = true) ↔ y = x

/-- Unconditional universal-machine nondeterministic Levin complexity `bmNKt(x) ≤ B`. -/
def HasBMNKtBound (x : Word) (B : Nat) : Prop :=
  HasCondBMNKtBound [] x B

/-- Monotonicity of `HasCondBMKtBound` in the budget `B`. -/
theorem hasCondBMKtBound_mono {aux x : Word} {B₁ B₂ : Nat} (hle : B₁ ≤ B₂)
    (h : HasCondBMKtBound aux x B₁) : HasCondBMKtBound aux x B₂ := by
  rcases h with ⟨p, t, hc, hr⟩
  exact ⟨p, t, Nat.le_trans hc hle, hr⟩

/-- Monotonicity of `HasBMKtBound` in the budget `B`. -/
theorem hasBMKtBound_mono {x : Word} {B₁ B₂ : Nat} (hle : B₁ ≤ B₂)
    (h : HasBMKtBound x B₁) : HasBMKtBound x B₂ :=
  hasCondBMKtBound_mono hle h

/-- Monotonicity of `HasCondBMNKtBound` in the budget `B`. -/
theorem hasCondBMNKtBound_mono {aux x : Word} {B₁ B₂ : Nat} (hle : B₁ ≤ B₂)
    (h : HasCondBMNKtBound aux x B₁) : HasCondBMNKtBound aux x B₂ := by
  rcases h with ⟨V, t, hc, hu⟩
  exact ⟨V, t, Nat.le_trans hc hle, hu⟩

/-- Monotonicity of `HasBMNKtBound` in the budget `B`. -/
theorem hasBMNKtBound_mono {x : Word} {B₁ B₂ : Nat} (hle : B₁ ≤ B₂)
    (h : HasBMNKtBound x B₁) : HasBMNKtBound x B₂ :=
  hasCondBMNKtBound_mono hle h

/-- Direct embedding of an auxiliary-free `BinaryMachine.Program` into `HasBMKtBound`
with constant `+4` bit overhead (`1` tag bit + `3`-bit `encodeNatPF 0`). -/
theorem rawBM_nil_to_hasBMKt {M : BinaryMachine.Program} {x : Word} {t : Nat}
    (h : runBMOutput M [] t = some x) :
    HasBMKtBound x ((encodeBM M).length + Nat.log2 (t + 1) + 4) := by
  refine ⟨.raw M [], t, ?_, h⟩
  simp only [encodeUnivProg, List.length_cons, List.length_append, List.length_nil,
    encodeNatPF_length, bitWidth]
  have h0 : Nat.log2 0 = 0 := rfl
  rw [h0]
  omega

/-- Direct embedding of `RawBMKtBound` into `HasCondBMKtBound` with logarithmic delimiter cost. -/
theorem rawBMKt_to_hasCondBMKt {aux x : Word} {B : Nat}
    (h : RawBMKtBound aux x B) :
    HasCondBMKtBound aux x (B + 2 * bitWidth B + 2) := by
  rcases h with ⟨M, d, t, hc, hr⟩
  have hbw : bitWidth d.length ≤ bitWidth B := bitWidth_mono (by omega)
  refine ⟨.raw M d, t, ?_, hr⟩
  simp only [encodeUnivProg, List.length_cons, List.length_append, encodeNatPF_length]
  omega

/-- Direct embedding of an auxiliary-data-free raw `BinaryMachine` verifier into
`HasCondBMNKtBound` with constant `+4` bit overhead. -/
theorem rawBM_nil_verifier_to_hasCondBMNKt {V : BinaryMachine.Program} {aux x : Word} {t : Nat}
    (hu : ∀ y : Word, (∃ w : Word, w.length ≤ t ∧ runBMAccept V (verifInput aux [] y w) t = true) ↔
      y = x) :
    HasCondBMNKtBound aux x ((encodeBM V).length + Nat.log2 (t + 1) + 4) := by
  refine ⟨.rawAcc V [], t, ?_, hu⟩
  simp only [encodeUnivVerifier, List.length_cons, List.length_append, List.length_nil,
    encodeNatPF_length, bitWidth]
  have h0 : Nat.log2 0 = 0 := rfl
  rw [h0]
  omega

/-- Direct embedding of `RawBMNKtBound` into `HasCondBMNKtBound`. -/
theorem rawBMNKt_to_hasCondBMNKt {aux x : Word} {B : Nat}
    (h : RawBMNKtBound aux x B) :
    HasCondBMNKtBound aux x (B + 2 * bitWidth B + 2) := by
  rcases h with ⟨V, d, t, hc, hu⟩
  have hbw : bitWidth d.length ≤ bitWidth B := bitWidth_mono (by omega)
  refine ⟨.rawAcc V d, t, ?_, hu⟩
  simp only [encodeUnivVerifier, List.length_cons, List.length_append, encodeNatPF_length]
  omega

/-- **Deterministic-to-Nondeterministic Embedding (`bmCondNKt ≤ bmCondKt + 1`):**
every deterministic universal generator `p` embeds unconditionally into a unique universal
verifier `UnivVerifier.fromGen p` with `+1` bit overhead. -/
theorem hasCondBMKtBound_imp_hasCondBMNKtBound {aux x : Word} {B : Nat}
    (h : HasCondBMKtBound aux x B) : HasCondBMNKtBound aux x (B + 1) := by
  rcases h with ⟨p, t, hc, hr⟩
  refine ⟨.fromGen p, t, ?_, fun y => ?_⟩
  · simp only [encodeUnivVerifier, List.length_cons]; omega
  · constructor
    · rintro ⟨w, _, hacc⟩
      simp only [univAccept, hr, beq_iff_eq, Option.some.injEq] at hacc
      exact hacc.symm
    · rintro rfl
      exact ⟨[], Nat.zero_le t, by simp only [univAccept, hr]; exact beq_iff_eq.mpr rfl⟩

/-- Unconditional specialization: `HasBMKtBound x B → HasBMNKtBound x (B + 1)`. -/
theorem hasBMKtBound_imp_hasBMNKtBound {x : Word} {B : Nat}
    (h : HasBMKtBound x B) : HasBMNKtBound x (B + 1) :=
  hasCondBMKtBound_imp_hasCondBMNKtBound h

/-! ## Section 4: Invariance, Logarithmic Generator Bound, and Pair Subadditivity -/

/-- **Logarithmic Generator Bound (`bm_generator_logarithmic_kt_bound`):**
any fixed clocked `BinaryMachine.Program` transducer `G` mapping seed `s` to `y` in
`c * (|s| + 2)^k` transitions witnesses
`bmKt(y) ≤ |s| + |encodeBM G| + (k + 2) * Nat.log2 (|s| + 2) + Nat.log2 (c + 1) + k + 6`. -/
theorem bm_generator_logarithmic_kt_bound (G : BinaryMachine.Program) (c k : Nat)
    (s y : Word) (hgen : runBMOutput G s (c * (s.length + 2) ^ k) = some y) :
    HasBMKtBound y
      (s.length + (encodeBM G).length + (k + 2) * Nat.log2 (s.length + 2) +
        Nat.log2 (c + 1) + k + 6) := by
  refine ⟨.raw G s, c * (s.length + 2) ^ k, ?_, by simpa [univRun] using hgen⟩
  have hlogT := log2_mul_pow_add_one_le c (s.length + 2) k
  have hlogS : Nat.log2 s.length ≤ Nat.log2 (s.length + 2) := log2_mono (by omega)
  simp only [encodeUnivProg, List.length_cons, List.length_append, encodeNatPF_length, bitWidth]
  have hmul : (k + 2) * Nat.log2 (s.length + 2) =
      k * Nat.log2 (s.length + 2) + 2 * Nat.log2 (s.length + 2) := Nat.add_mul k 2 _
  omega

/-- **Universal-Machine Invariance (`bm_univ_invariance`):**
any fixed clocked `BinaryMachine.Program` interpreter `U` running on binary description `d`
in `t` steps bounds `bmKt(y)` by `|d| + Nat.log2 (t + 1) + |encodeBM U| + 2 * Nat.log2 |d| + 4`
(additive constant `O(|encodeBM U|)` plus logarithmic length framing). -/
theorem bm_univ_invariance (U : BinaryMachine.Program) (d y : Word) (t : Nat)
    (hrun : runBMOutput U d t = some y) :
    HasBMKtBound y
      (d.length + Nat.log2 (t + 1) + (encodeBM U).length + 2 * Nat.log2 d.length + 4) := by
  refine ⟨.raw U d, t, ?_, by simpa [univRun] using hrun⟩
  simp only [encodeUnivProg, List.length_cons, List.length_append, encodeNatPF_length, bitWidth]
  omega

/-- **Universal-Machine Deterministic Pair Subadditivity (`bmKt_pair_subadditive`):**
`bmKt(pairWord x y) ≤ bmKt(x) + bmCondKt(y | x) + Nat.log2 (B₁ + B₂ + 1) + 7`. -/
theorem bmKt_pair_subadditive {x y : Word} {B₁ B₂ : Nat}
    (hx : HasBMKtBound x B₁) (hy : HasCondBMKtBound x y B₂) :
    HasBMKtBound (pairWord x y) (B₁ + B₂ + Nat.log2 (B₁ + B₂ + 1) + 7) := by
  rcases hx with ⟨p₁, t₁, hc₁, hr₁⟩
  rcases hy with ⟨p₂, t₂, hc₂, hr₂⟩
  have hlen_x : x.length ≤ (encodeUnivProg p₁).length + 3 * t₁ + 4 := by
    have h := univRun_output_length_le p₁ [] x t₁ hr₁
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at h
    exact h
  have hlen_y : y.length ≤ 3 * x.length + (encodeUnivProg p₂).length + 3 * t₂ + 4 :=
    univRun_output_length_le p₂ x y t₂ hr₂
  let T := max t₁ t₂ + x.length + y.length
  have ht₁_T : t₁ ≤ T := by dsimp only [T]; omega
  have ht₂_T : t₂ ≤ T := by dsimp only [T]; omega
  have hxy_T : x.length + y.length ≤ T := by dsimp only [T]; omega
  -- Bound T + 1 in terms of M = max (t₁ + 1) (t₂ + 1) and L = |p₁| + |p₂| + 1.
  let M := max (t₁ + 1) (t₂ + 1)
  let L := (encodeUnivProg p₁).length + (encodeUnivProg p₂).length + 1
  have hT_le : T + 1 ≤ 32 * max M L := by
    dsimp only [T, M, L]
    omega
  have hlogT : Nat.log2 (T + 1) ≤ max (Nat.log2 M) (Nat.log2 L) + 5 := by
    have hlt_max := lt_two_pow_log2_succ (max M L)
    have hlt : T + 1 < 2 ^ ((Nat.log2 (max M L) + 5) + 1) := by
      have hpow : 2 ^ ((Nat.log2 (max M L) + 5) + 1) = 32 * 2 ^ (Nat.log2 (max M L) + 1) := by
        rw [show (Nat.log2 (max M L) + 5) + 1 = (Nat.log2 (max M L) + 1) + 5 by omega,
          Nat.pow_add, show (2 ^ 5 : Nat) = 32 by decide, Nat.mul_comm]
      rw [hpow]
      omega
    have hle := log2_le_of_lt_two_pow (T + 1) (Nat.log2 (max M L) + 5) hlt
    have hlog_max : Nat.log2 (max M L) ≤ max (Nat.log2 M) (Nat.log2 L) := by
      rcases Nat.le_total M L with hml | hlm
      · rw [Nat.max_eq_right hml]; exact Nat.le_max_right _ _
      · rw [Nat.max_eq_left hlm]; exact Nat.le_max_left _ _
    omega
  have hlogM : Nat.log2 M ≤ Nat.log2 (t₁ + 1) + Nat.log2 (t₂ + 1) := by
    dsimp only [M]
    rcases Nat.le_total (t₁ + 1) (t₂ + 1) with h12 | h21
    · rw [Nat.max_eq_right h12]; omega
    · rw [Nat.max_eq_left h21]; omega
  have hlogL : Nat.log2 L ≤ Nat.log2 (B₁ + B₂ + 1) :=
    log2_mono (by dsimp only [L]; omega)
  refine ⟨.pairSeq p₁ p₂, T, ?_, ?_⟩
  · simp only [encodeUnivProg, List.length_cons, List.length_append]
    omega
  · unfold univRun
    rw [univRun_mono ht₁_T hr₁]; dsimp only
    rw [univRun_mono ht₂_T hr₂]; dsimp only
    simp only [hxy_T, ↓reduceIte]

/-! ## Section 5: Choice-Free Counting Incompressibility (`bmKt` & `bmNKt`) -/

private theorem filter_ne_length_lt (t : Word) (cs : List Word) (ht : t ∈ cs) :
    (cs.filter (fun z => !(decide (z = t)))).length < cs.length := by
  induction cs with
  | nil => cases ht
  | cons c cs ih =>
      rcases List.mem_cons.mp ht with rfl | hc
      · simp only [List.filter_cons, List.length_cons, decide_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) (Nat.lt_succ_self _)
      · have ih' := ih hc
        simp only [List.filter_cons, List.length_cons]
        cases decide (c = t)
        · simp only [Bool.not_false, ↓reduceIte, List.length_cons]
          exact Nat.succ_lt_succ ih'
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact Nat.lt_trans ih' (Nat.lt_succ_self _)

/-- Choice-free finite pigeonhole principle on duplicate-free lists of binary words. -/
theorem list_exists_not_mem_of_nodup_lt
    (ts cs : List Word) (hnod : ts.Nodup) (hlt : cs.length < ts.length) :
    ∃ y ∈ ts, y ∉ cs := by
  induction ts generalizing cs with
  | nil => exact absurd hlt (Nat.not_lt_zero _)
  | cons t ts ih =>
      have hcons := List.nodup_cons.mp hnod
      cases hb : cs.any (fun z => decide (z = t)) with
      | true =>
          obtain ⟨z, hz_mem, hz_eq⟩ := List.any_eq_true.mp hb
          have ht : t ∈ cs := (of_decide_eq_true hz_eq) ▸ hz_mem
          have hlt' : (cs.filter (fun w => !(decide (w = t)))).length < ts.length := by
            have hf := filter_ne_length_lt t cs ht
            simp only [List.length_cons] at hlt
            omega
          obtain ⟨y, hy_mem, hy_not⟩ :=
            ih (cs.filter (fun w => !(decide (w = t)))) hcons.2 hlt'
          refine ⟨y, List.mem_cons_of_mem t hy_mem, ?_⟩
          intro hy_cs
          have hne : y ≠ t := fun heq => hcons.1 (heq ▸ hy_mem)
          apply hy_not
          refine List.mem_filter.mpr ⟨hy_cs, ?_⟩
          simp only [decide_eq_false hne, Bool.not_false]
      | false =>
          have hnt : t ∉ cs := fun ht => by
            have h1 : cs.any (fun z => decide (z = t)) = true :=
              List.any_eq_true.mpr ⟨t, ht, decide_eq_true rfl⟩
            rw [h1] at hb; cases hb
          exact ⟨t, List.mem_cons_self, hnt⟩

/-- Enumerate all binary words of length `≤ m`. -/
def allWordsUpTo : Nat → List Word
  | 0 => [[]]
  | m + 1 => allWordsUpTo m ++ PNP.ConstructiveKarpLipton.wordsOfLen (m + 1)

/-- Exact length of `allWordsUpTo m`: `2 ^ (m + 1) - 1`. -/
theorem allWordsUpTo_length (m : Nat) :
    (allWordsUpTo m).length = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [allWordsUpTo, List.length_append, ih,
        PNP.ConstructiveKarpLipton.wordsOfLen_length]
      have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      rw [Nat.pow_succ 2 (m + 1)]
      omega

/-- Exact membership characterization of `allWordsUpTo m`. -/
theorem mem_allWordsUpTo_iff (m : Nat) (w : Word) :
    w ∈ allWordsUpTo m ↔ w.length ≤ m := by
  induction m with
  | zero => simp only [allWordsUpTo, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
  | succ m ih =>
      simp only [allWordsUpTo, List.mem_append, ih,
        PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff]
      omega

/-- Maximum step budget `t` satisfying `pLen + Nat.log2 (t + 1) ≤ B`. -/
def maxTimeForBudget (B pLen : Nat) : Nat :=
  2 ^ (B - pLen + 1) - 1

/-- Any `t` with `pLen + Nat.log2 (t + 1) ≤ B` satisfies `t ≤ maxTimeForBudget B pLen`. -/
theorem le_maxTimeForBudget {B pLen t : Nat} (h : pLen + Nat.log2 (t + 1) ≤ B) :
    t ≤ maxTimeForBudget B pLen := by
  unfold maxTimeForBudget
  have hlt := lt_two_pow_log2_succ (t + 1)
  have hpow : 2 ^ (Nat.log2 (t + 1) + 1) ≤ 2 ^ (B - pLen + 1) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  omega

/-- Enumerate all words produced by valid `UnivProg` descriptions of budget `≤ B` given `aux`. -/
def bmKtCoveredWords (aux : Word) (B : Nat) : List Word :=
  (allWordsUpTo B).filterMap fun u =>
    if u.length < 7 then none
    else match decodeUnivProg u with
    | none => none
    | some p => univRun p aux (maxTimeForBudget B u.length)

private theorem filterMap_length_lt_of_exists_none (f : Word → Option Word) :
    ∀ (l : List Word), (∃ u0 ∈ l, f u0 = none) → (l.filterMap f).length < l.length
  | [], ⟨_, hmem, _⟩ => nomatch hmem
  | a :: as, ⟨u0, hu0_mem, hu0_none⟩ => by
      rcases List.mem_cons.mp hu0_mem with rfl | hmem
      · simp only [List.filterMap_cons, hu0_none, List.length_cons]
        exact Nat.lt_of_le_of_lt (List.length_filterMap_le f as) (Nat.lt_succ_self _)
      · have ih' := filterMap_length_lt_of_exists_none f as ⟨u0, hmem, hu0_none⟩
        simp only [List.filterMap_cons, List.length_cons]
        cases f a with
        | none => exact Nat.lt_trans ih' (Nat.lt_succ_self _)
        | some _ => simp only [List.length_cons]; exact Nat.succ_lt_succ ih'

private theorem filterMap_allWordsUpTo_length_lt (B n : Nat) (f : Word → Option Word)
    (hskip : ∀ u, u.length = 0 → f u = none) (hBn : B + 1 ≤ n) :
    ((allWordsUpTo B).filterMap f).length < 2 ^ n := by
  have hlt_all : ((allWordsUpTo B).filterMap f).length < (allWordsUpTo B).length :=
    filterMap_length_lt_of_exists_none f (allWordsUpTo B)
      ⟨[], (mem_allWordsUpTo_iff B []).mpr (Nat.zero_le B), hskip [] rfl⟩
  rw [allWordsUpTo_length] at hlt_all
  have hpow : 2 ^ (B + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hBn
  omega

/-- Every word with `HasCondBMKtBound aux x B` appears in `bmKtCoveredWords aux B`. -/
theorem mem_bmKtCoveredWords_of_bound {aux x : Word} {B : Nat}
    (h : HasCondBMKtBound aux x B) : x ∈ bmKtCoveredWords aux B := by
  rcases h with ⟨p, t, hc, hr⟩
  let u := encodeUnivProg p
  have hu_len : u.length ≤ B := by dsimp only [u]; omega
  have hu_ge7 : 7 ≤ u.length := encodeUnivProg_length_ge_seven p
  have hnot_lt7 : ¬ u.length < 7 := by omega
  have ht_le : t ≤ maxTimeForBudget B u.length := le_maxTimeForBudget hc
  refine List.mem_filterMap.mpr ⟨u, (mem_allWordsUpTo_iff B u).mpr hu_len, ?_⟩
  simp only [hnot_lt7, ↓reduceIte, u, decodeUnivProg_encodeUnivProg]
  exact univRun_mono ht_le hr

/-- Constructive search returning the lexicographically first `n`-bit word escaping all
`< n`-bit conditional `bmKt` descriptions given `aux`. -/
def findCondBMKtIncompressible (aux : Word) (n : Nat) : Option Word :=
  (PNP.ConstructiveKarpLipton.wordsOfLen n).find?
    (fun x => !(bmKtCoveredWords aux (n - 1)).contains x)

/-- Explicit choice-free lexicographically first `n`-bit word escaping all `< n`-bit `bmKt`
descriptions. -/
def firstBMKtIncompressibleWord (n : Nat) : Word :=
  (findCondBMKtIncompressible [] n).getD (List.replicate n false)

/-- **Choice-Free Conditional `bmKt` Counting Incompressibility:**
for every auxiliary word `aux` and every length `n ≥ 1`, `findCondBMKtIncompressible aux n`
returns the lexicographically first `n`-bit word `x` satisfying `¬ HasCondBMKtBound aux x (n - 1)`. -/
theorem exists_condBMKt_incompressible_word (aux : Word) {n : Nat} (hn : 1 ≤ n) :
    ∃ x : Word,
      findCondBMKtIncompressible aux n = some x ∧
      x.length = n ∧
      ¬ HasCondBMKtBound aux x (n - 1) := by
  have hlt : (bmKtCoveredWords aux (n - 1)).length <
      (PNP.ConstructiveKarpLipton.wordsOfLen n).length := by
    rw [PNP.ConstructiveKarpLipton.wordsOfLen_length]
    exact filterMap_allWordsUpTo_length_lt (n - 1) n _
      (fun u hu => by simp only [hu, show (0 : Nat) < 7 by decide, ↓reduceIte]) (by omega)
  obtain ⟨x0, hx0_mem, hx0_not⟩ := list_exists_not_mem_of_nodup_lt
    (PNP.ConstructiveKarpLipton.wordsOfLen n) (bmKtCoveredWords aux (n - 1))
    (PNP.ConstructiveKarpLipton.wordsOfLen_nodup n) hlt
  have hne : findCondBMKtIncompressible aux n ≠ none := by
    intro hnone
    have hfail := List.find?_eq_none.mp hnone x0 hx0_mem
    have hc : (bmKtCoveredWords aux (n - 1)).contains x0 = true := by
      cases h : (bmKtCoveredWords aux (n - 1)).contains x0
      · rw [h] at hfail; exact absurd rfl hfail
      · rfl
    exact absurd (List.elem_iff.mp hc) hx0_not
  cases hres : findCondBMKtIncompressible aux n with
  | none => exact absurd hres hne
  | some x =>
      have hspec := List.find?_some hres
      have hx_mem : x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n := List.mem_of_find?_eq_some hres
      have hx_len : x.length = n := (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp hx_mem
      have hx_not : x ∉ bmKtCoveredWords aux (n - 1) := by
        simp only [Bool.not_eq_true'] at hspec
        intro hmem
        have hc : (bmKtCoveredWords aux (n - 1)).contains x = true := List.elem_iff.mpr hmem
        rw [hc] at hspec; cases hspec
      refine ⟨x, rfl, hx_len, fun hbd => hx_not (mem_bmKtCoveredWords_of_bound hbd)⟩

/-- **Choice-Free `bmKt` Counting Incompressibility (`exists_bmKt_incompressible_word`):**
for every `n ≥ 1`, `firstBMKtIncompressibleWord n` is an explicit `n`-bit string escaping every
`< n`-bit universal `bmKt` description (`¬ HasBMKtBound (firstBMKtIncompressibleWord n) (n - 1)`). -/
theorem exists_bmKt_incompressible_word {n : Nat} (hn : 1 ≤ n) :
    (firstBMKtIncompressibleWord n).length = n ∧
    ¬ HasBMKtBound (firstBMKtIncompressibleWord n) (n - 1) := by
  obtain ⟨x, hfind, hlen, hincomp⟩ := exists_condBMKt_incompressible_word [] hn
  simp only [firstBMKtIncompressibleWord, hfind, Option.getD_some]
  exact ⟨hlen, hincomp⟩

/-! ### Choice-Free Counting Incompressibility for Nondeterministic `bmNKt` -/

/-- Search `wordsOfLen n` for the first `y` accepted by verifier `V` at step budget `t` via some
witness `w` of length `≤ t`. -/
def findAcceptedWordAt (V : UnivVerifier) (aux : Word) (n t : Nat) : Option Word :=
  (PNP.ConstructiveKarpLipton.wordsOfLen n).find? fun y =>
    (allWordsUpTo t).any fun w => univAccept V aux y w t

/-- Scan step budgets `0, 1, ..., Tmax` in ascending order and return the first accepted length-`n`
word found for verifier `V`. Because `univAccept` is monotone in `t`, any `V` that uniquely
specifies a length-`n` word `x` at some `t* ≤ Tmax` must return `some x` at its minimum accepting
budget `t₀ ≤ t*`. -/
def extractUniqueNKtWord (V : UnivVerifier) (aux : Word) (n Tmax : Nat) : Option Word :=
  (List.range (Tmax + 1)).findSome? (findAcceptedWordAt V aux n)

private theorem findAcceptedWordAt_sound {V : UnivVerifier} {aux y : Word} {n t : Nat}
    (h : findAcceptedWordAt V aux n t = some y) :
    y.length = n ∧ ∃ w : Word, w.length ≤ t ∧ univAccept V aux y w t = true := by
  have hy_mem := List.mem_of_find?_eq_some h
  have hy_pred := List.find?_some h
  obtain ⟨w, hw_mem, hw_acc⟩ := List.any_eq_true.mp hy_pred
  exact ⟨(PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n y).mp hy_mem,
    w, (mem_allWordsUpTo_iff t w).mp hw_mem, hw_acc⟩

private theorem findAcceptedWordAt_some_of_witness {V : UnivVerifier} {aux x w : Word} {n t : Nat}
    (hx : x.length = n) (hw : w.length ≤ t) (hacc : univAccept V aux x w t = true) :
    ∃ y : Word, findAcceptedWordAt V aux n t = some y := by
  have hne : findAcceptedWordAt V aux n t ≠ none := by
    intro hnone
    have hfail := List.find?_eq_none.mp hnone x
      ((PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mpr hx)
    have hany : (allWordsUpTo t).any (fun w' => univAccept V aux x w' t) = true :=
      List.any_eq_true.mpr ⟨w, (mem_allWordsUpTo_iff t w).mpr hw, hacc⟩
    rw [hany] at hfail
    exact absurd rfl hfail
  cases hr : findAcceptedWordAt V aux n t with
  | none => exact absurd hr hne
  | some y => exact ⟨y, rfl⟩

private theorem mem_of_findSome?_eq_some {α β : Type} {f : α → Option β} {b : β} :
    ∀ {l : List α}, l.findSome? f = some b → ∃ a ∈ l, f a = some b
  | [], h => by cases h
  | a :: as, h => by
      cases hfa : f a with
      | some b' =>
          simp only [List.findSome?_cons, hfa, Option.some.injEq] at h
          subst h
          exact ⟨a, List.mem_cons_self, hfa⟩
      | none =>
          simp only [List.findSome?_cons, hfa] at h
          obtain ⟨a', ha', hfa'⟩ := mem_of_findSome?_eq_some h
          exact ⟨a', List.mem_cons_of_mem a ha', hfa'⟩

private theorem findSome?_range_le (f : Nat → Option Word) :
    ∀ {k t : Nat} {y : Word}, t < k → f t = some y →
      ∃ t₁ ≤ t, ∃ y₁, f t₁ = some y₁ ∧ (List.range k).findSome? f = some y₁
  | 0, _, _, hlt, _ => by omega
  | k + 1, t, y, hlt, hf => by
      rw [List.range_succ, List.findSome?_append]
      by_cases htk : t < k
      · obtain ⟨t₁, ht₁, y₁, hft₁, hrange⟩ := findSome?_range_le f htk hf
        refine ⟨t₁, ht₁, y₁, hft₁, ?_⟩
        rw [hrange]; rfl
      · have hteq : t = k := by omega
        subst hteq
        cases hprev : (List.range t).findSome? f with
        | some y₁ =>
            obtain ⟨t₁, ht₁_mem, hft₁⟩ := mem_of_findSome?_eq_some hprev
            have ht₁_lt : t₁ < t := List.mem_range.mp ht₁_mem
            exact ⟨t₁, Nat.le_of_lt ht₁_lt, y₁, hft₁, rfl⟩
        | none =>
            refine ⟨t, Nat.le_refl t, y, hf, ?_⟩
            simp only [List.findSome?_cons, hf]; rfl

/-- Every verifier `V` uniquely specifying a length-`n` word `x` at some `t ≤ Tmax` is decoded to
`some x` by `extractUniqueNKtWord V aux n Tmax`. -/
theorem extractUniqueNKtWord_eq_some {V : UnivVerifier} {aux x : Word} {n t Tmax : Nat}
    (hx : x.length = n) (ht : t ≤ Tmax)
    (huniq : ∀ y : Word, (∃ w : Word, w.length ≤ t ∧ univAccept V aux y w t = true) ↔ y = x) :
    extractUniqueNKtWord V aux n Tmax = some x := by
  obtain ⟨w0, hw0_len, hw0_acc⟩ := (huniq x).mpr rfl
  obtain ⟨y0, hy0⟩ := findAcceptedWordAt_some_of_witness hx hw0_len hw0_acc
  obtain ⟨t₁, ht₁_le, y₁, hfind₁, hres⟩ :=
    findSome?_range_le (findAcceptedWordAt V aux n) (by omega : t < Tmax + 1) hy0
  obtain ⟨_, w₁, hw₁_len, hw₁_acc⟩ := findAcceptedWordAt_sound hfind₁
  have hy₁_eq : y₁ = x :=
    (huniq y₁).mp ⟨w₁, Nat.le_trans hw₁_len ht₁_le, univAccept_mono ht₁_le hw₁_acc⟩
  subst hy₁_eq
  exact hres

/-- Enumerate all length-`n` words uniquely specified by valid `UnivVerifier` descriptions of
budget `≤ B` given `aux`. -/
def bmNKtCoveredWords (aux : Word) (n B : Nat) : List Word :=
  (allWordsUpTo B).filterMap fun u =>
    if u.length < 7 then none
    else match decodeUnivVerifier u with
    | none => none
    | some V => extractUniqueNKtWord V aux n (maxTimeForBudget B u.length)

/-- Every length-`n` word with `HasCondBMNKtBound aux x B` appears in `bmNKtCoveredWords aux n B`. -/
theorem mem_bmNKtCoveredWords_of_bound {aux x : Word} {n B : Nat}
    (hx : x.length = n) (h : HasCondBMNKtBound aux x B) :
    x ∈ bmNKtCoveredWords aux n B := by
  rcases h with ⟨V, t, hc, huniq⟩
  let u := encodeUnivVerifier V
  have hu_len : u.length ≤ B := by dsimp only [u]; omega
  have hu_ge7 : 7 ≤ u.length := encodeUnivVerifier_length_ge_seven V
  have hnot_lt7 : ¬ u.length < 7 := by omega
  have ht_le : t ≤ maxTimeForBudget B u.length := le_maxTimeForBudget hc
  refine List.mem_filterMap.mpr ⟨u, (mem_allWordsUpTo_iff B u).mpr hu_len, ?_⟩
  simp only [hnot_lt7, ↓reduceIte, u, decodeUnivVerifier_encodeUnivVerifier]
  exact extractUniqueNKtWord_eq_some hx ht_le huniq

/-- Constructive search returning the lexicographically first `n`-bit word escaping all
`< n`-bit conditional `bmNKt` descriptions given `aux`. -/
def findCondBMNKtIncompressible (aux : Word) (n : Nat) : Option Word :=
  (PNP.ConstructiveKarpLipton.wordsOfLen n).find?
    (fun x => !(bmNKtCoveredWords aux n (n - 1)).contains x)

/-- Explicit choice-free lexicographically first `n`-bit word escaping all `< n`-bit conditional
`bmNKt` descriptions given `aux`. -/
def firstBMNKtIncompressibleWord (aux : Word) (n : Nat) : Word :=
  (findCondBMNKtIncompressible aux n).getD (List.replicate n false)

/-- **Choice-Free `bmNKt` Counting Incompressibility (`exists_bmNKt_incompressible_word`):**
for every auxiliary word `aux` and every `n ≥ 1`, `firstBMNKtIncompressibleWord aux n` is an
explicit `n`-bit string escaping every `< n`-bit conditional nondeterministic `bmNKt` description. -/
theorem exists_bmNKt_incompressible_word (aux : Word) {n : Nat} (hn : 1 ≤ n) :
    (firstBMNKtIncompressibleWord aux n).length = n ∧
    ¬ HasCondBMNKtBound aux (firstBMNKtIncompressibleWord aux n) (n - 1) := by
  have hlt : (bmNKtCoveredWords aux n (n - 1)).length <
      (PNP.ConstructiveKarpLipton.wordsOfLen n).length := by
    rw [PNP.ConstructiveKarpLipton.wordsOfLen_length]
    exact filterMap_allWordsUpTo_length_lt (n - 1) n _
      (fun u hu => by simp only [hu, show (0 : Nat) < 7 by decide, ↓reduceIte]) (by omega)
  obtain ⟨x0, hx0_mem, hx0_not⟩ := list_exists_not_mem_of_nodup_lt
    (PNP.ConstructiveKarpLipton.wordsOfLen n) (bmNKtCoveredWords aux n (n - 1))
    (PNP.ConstructiveKarpLipton.wordsOfLen_nodup n) hlt
  have hne : findCondBMNKtIncompressible aux n ≠ none := by
    intro hnone
    have hfail := List.find?_eq_none.mp hnone x0 hx0_mem
    have hc : (bmNKtCoveredWords aux n (n - 1)).contains x0 = true := by
      cases h : (bmNKtCoveredWords aux n (n - 1)).contains x0
      · rw [h] at hfail; exact absurd rfl hfail
      · rfl
    exact absurd (List.elem_iff.mp hc) hx0_not
  cases hres : findCondBMNKtIncompressible aux n with
  | none => exact absurd hres hne
  | some x =>
      have hspec := List.find?_some hres
      have hx_mem : x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n := List.mem_of_find?_eq_some hres
      have hx_len : x.length = n := (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp hx_mem
      have hx_not : x ∉ bmNKtCoveredWords aux n (n - 1) := by
        simp only [Bool.not_eq_true'] at hspec
        intro hmem
        have hc : (bmNKtCoveredWords aux n (n - 1)).contains x = true := List.elem_iff.mpr hmem
        rw [hc] at hspec; cases hspec
      simp only [firstBMNKtIncompressibleWord, hres, Option.getD_some]
      exact ⟨hx_len, fun hbd => hx_not (mem_bmNKtCoveredWords_of_bound hx_len hbd)⟩

/-! ## Section 6: Concrete `BinaryMachine` SAT Assignment Verifier, `InBM_NP`, and `unique_sat_witness_tiny_cond_nkt` -/

open PNP.SATUniversalSearch (encodeFields fieldsCost passJump passJump_len_pos passJump_exec
  pushFieldIrred pushFieldIrred_len_pos pushFieldIrred_exec
  mapScanIrred mapScanIrred_len_pos mapScanIrred_exec
  acrossFields1_irred acrossFields1_irred_len_pos acrossFields1_irred_exec
  acrossFields2_irred acrossFields2_irred_len_pos acrossFields2_irred_exec
  verifyFormulaBlock verifyFormulaBlock_len_pos verifyFormulaBlock_exec
  optBoolExit value_testBit_eq_getElem)
open PNP.FramedCallLayout (blanks)

/-- `InBM_NP L` holds iff a polynomial-time `BinaryMachine.Program` verifies `L` via `runBMAccept`
on polynomial-length witnesses. -/
def InBM_NP (L : Word → Bool) : Prop :=
  ∃ (V : BinaryMachine.Program) (cw kw ct kt : Nat),
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length = cw * (x.length + 1) ^ kw ∧
        runBMAccept V (x ++ w) (ct * (x.length + 1) ^ kt) = true

/-- Exact equivalence between `InBM_NP` and `PNP.SATCertificate.InNP`. -/
theorem inBM_NP_iff_satCertificate_inNP (L : Word → Bool) :
    InBM_NP L ↔ SATCertificate.InNP L := by
  constructor
  · rintro ⟨V, cw, kw, ct, kt, hV⟩
    exact ⟨V, cw, kw, ct, kt, fun x =>
      (hV x).trans (exists_congr fun w => and_congr_right fun _ =>
        runBMAccept_eq_evaluate_iff V _ _)⟩
  · rintro ⟨V, cw, kw, ct, kt, hV⟩
    exact ⟨V, cw, kw, ct, kt, fun x =>
      (hV x).trans (exists_congr fun w => and_congr_right fun _ =>
        (runBMAccept_eq_evaluate_iff V _ _).symm)⟩

/-- Unconditional `InBM_NP` membership of `SATCertificate.satWord` via `OptimalProofSystems.inNP_satWord`. -/
theorem inBM_NP_satWord : InBM_NP SATCertificate.satWord :=
  (inBM_NP_iff_satCertificate_inNP SATCertificate.satWord).mpr OptimalProofSystems.inNP_satWord

/-- Executable check that a binary word `y` is an exact-length satisfying assignment of `F`. -/
def isSatAssignment (F y : Word) : Bool :=
  match SATCertificate.decodeFormula F with
  | none => false
  | some ⟨n, f⟩ =>
      decide (y.length = n) && f.eval (fun i => y.getD i.val false)

/-- Propositional specification of `isSatAssignment F y = true`. -/
theorem isSatAssignment_eq_true_iff (F y : Word) :
    isSatAssignment F y = true ↔
      ∃ (n : Nat) (f : Formula n),
        F = SATCertificate.encodeFormula f ∧
        y.length = n ∧
        f.eval (fun i => y.getD i.val false) = true := by
  unfold isSatAssignment
  rcases hd : SATCertificate.decodeFormula F with _ | ⟨n, f⟩
  · simp only [Bool.false_eq_true, false_iff]
    rintro ⟨n, f, rfl, _, _⟩
    simp at hd
  · have hF := SATCertificate.decodeFormula_sound hd
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hlen, hev⟩
      exact ⟨n, f, hF, hlen, hev⟩
    · rintro ⟨n', f', hF', hlen, hev⟩
      have heq := SATCertificate.encodeFormula_injective (hF.symm.trans hF')
      cases heq
      exact ⟨hlen, hev⟩

/-- Any word `y` satisfying `isSatAssignment F y = true` witnesses `satWord F = true`. -/
theorem satWord_eq_true_of_isSatAssignment {F y : Word} (h : isSatAssignment F y = true) :
    SATCertificate.satWord F = true := by
  obtain ⟨n, f, rfl, _, hev⟩ := (isSatAssignment_eq_true_iff F y).mp h
  exact (SATCertificate.satWord_encodeFormula_iff f).mpr ⟨fun i => y.getD i.val false, hev⟩

/-- `w*` is the unique satisfying assignment word for an encoded propositional formula `F`. -/
def UniqueSATWordWitness (F wStar : Word) : Prop :=
  ∀ y : Word, isSatAssignment F y = true ↔ y = wStar

/-- Any uniquely satisfiable `(F, w*)` has `|w*| < |F|` and `satWord F = true`. -/
theorem uniqueSATWordWitness_props {F wStar : Word} (h : UniqueSATWordWitness F wStar) :
    isSatAssignment F wStar = true ∧
    SATCertificate.satWord F = true ∧
    wStar.length ≤ F.length := by
  have hsat := (h wStar).mpr rfl
  obtain ⟨n, f, hF, hlen, _⟩ := (isSatAssignment_eq_true_iff F wStar).mp hsat
  refine ⟨hsat, satWord_eq_true_of_isSatAssignment hsat, ?_⟩
  rw [hlen, hF, SATCertificate.encodeFormula, List.length_append, SATCertificate.unary_length]
  omega

/-- Agreement between `BinaryCounter.value y` bit lookup and `y.getD i false` when `y.length = n`. -/
private theorem eval_value_eq_eval_getD {n : Nat} (f : Formula n) {y : Word} (hy : y.length = n) :
    f.eval (fun i => (PNP.BinaryCounter.value y).testBit i.val) =
      f.eval (fun i => y.getD i.val false) := by
  congr 1
  funext i
  have hi : i.val < y.length := hy ▸ i.isLt
  rw [value_testBit_eq_getElem y i.val hi, List.getD_eq_getElem _ _ hi]

/-! ### Reusable Field-Copy Blocks and Cubic-Time `satAssignVerifierBM` -/

private theorem fieldsCost_append (a b : List Word) :
    fieldsCost (a ++ b) = fieldsCost a + fieldsCost b := by
  induction a with
  | nil => simp [fieldsCost]
  | cons x xs ih => simp only [List.cons_append, fieldsCost, ih]; omega

private theorem fieldsCost_le_mul {ws : List Word} {m : Nat}
    (h : ∀ w ∈ ws, w.length ≤ m) : fieldsCost ws ≤ ws.length * (m + 2) := by
  induction ws with
  | nil => simp [fieldsCost]
  | cons w ws ih =>
      have hw := h w List.mem_cons_self
      have hws := ih (fun u hu => h u (List.mem_cons_of_mem w hu))
      simp only [fieldsCost, List.length_cons, Nat.succ_mul]
      omega

private theorem flatMap_singleton_word (w : Word) : w.flatMap (fun b => [b]) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [ih]

private theorem flatMap_const_true_word (w : Word) :
    w.flatMap (fun _ => [true]) = List.replicate w.length true := by
  induction w with
  | nil => rfl
  | cons _ bs ih => simp [ih, List.replicate_succ]

private theorem encodeFields_append_sym (a b : List Word) :
    encodeFields (a ++ b) = encodeFields a ++ encodeFields b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, encodeFields, ih, List.append_assoc]

/-- Copy field `srcIdx` of a `totalLen`-field list to a newly appended field at index `totalLen`. -/
def copyFieldBlock (totalLen srcIdx : Nat) : Block 1 :=
  (pushFieldIrred totalLen).seq (mapScanIrred srcIdx (totalLen - srcIdx - 1) (fun b => [b]))

/-- Positive length of `copyFieldBlock`. -/
theorem copyFieldBlock_len_pos (totalLen srcIdx : Nat) :
    0 < (copyFieldBlock totalLen srcIdx).len := by
  simp [copyFieldBlock, pushFieldIrred_len_pos]

/-- Copy field `srcIdx` to the end of `ws = pre ++ (w :: mid)` in quadratic steps. -/
theorem copyFieldBlock_exec {p : Program} {totalLen srcIdx base : Nat} {exits : Fin 1 → Nat}
    (pre mid : List Word) (w : Word)
    (hpre : pre.length = srcIdx) (hmid : mid.length = totalLen - srcIdx - 1)
    (htot : (pre ++ (w :: mid)).length = totalLen)
    (h : Installed (copyFieldBlock totalLen srcIdx) p base exits)
    (L : List Symbol) (M : Nat) :
    let ws := pre ++ (w :: mid)
    let C := fieldsCost ws + 10
    ∃ t M', t ≤ 10 * C ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields ws ++ blanks M)
        t (exits 0, L, none, encodeFields (ws ++ [w]) ++ blanks M') := by
  dsimp only
  set ws := pre ++ (w :: mid)
  set C := fieldsCost ws + 10
  unfold copyFieldBlock at h
  have i1 := h.seq_left (Or.inl Nat.zero_lt_one)
  have i2 := h.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec ws htot i1 L M
  rw [exits1_app, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e1
  have hws_eq : ws ++ [[]] = pre ++ (w :: (mid ++ [[]])) := by
    simp only [ws, List.append_assoc, List.cons_append]
  rw [hws_eq] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec pre mid (fun b => [b]) w [] hpre hmid i2 L M1
  have hout : pre ++ (w :: (mid ++ [[] ++ w.flatMap (fun b => [b])])) = ws ++ [w] := by
    simp only [ws, List.nil_append, flatMap_singleton_word, List.append_assoc, List.cons_append]
  rw [hout] at e2
  have hfc : fieldsCost ws = fieldsCost pre + (w.length + 2) + fieldsCost mid := by
    simp only [ws, fieldsCost_append, fieldsCost]; omega
  have hC10 : 10 ≤ C := by dsimp only [C]; omega
  have hbound : t1 + t2 ≤ 10 * C ^ 2 := by
    have hmB : max ([false] : Word).length ([true] : Word).length + 1 = 2 := rfl
    simp only [hmB, List.length_nil, Nat.zero_add] at ht2
    have hmul1 : w.length + 1 ≤ C := by omega
    have hmul2 : 2 * w.length + 2 * fieldsCost mid + 2 * (w.length * 2) + 3 * 2 + 16 ≤ 8 * C := by
      omega
    have hprod : (w.length + 1) *
        (2 * w.length + 2 * fieldsCost mid + 2 * (w.length * 2) + 3 * 2 + 16) ≤ C * (8 * C) :=
      Nat.mul_le_mul hmul1 hmul2
    have hsq : C ^ 2 = C * C := Nat.pow_two C
    have hC8 : C * (8 * C) = 8 * C ^ 2 := by rw [hsq, Nat.mul_left_comm]
    have h1C : 10 * C ≤ C ^ 2 := by rw [hsq]; exact Nat.mul_le_mul_right C hC10
    omega
  exact ⟨t1 + t2, M2, hbound, execComp e1 e2⟩

/-- Append the unary length `1^|w|` of field `srcIdx` to a `totalLen`-field list. -/
def copyLenUnaryBlock (totalLen srcIdx : Nat) : Block 1 :=
  (pushFieldIrred totalLen).seq (mapScanIrred srcIdx (totalLen - srcIdx - 1) (fun _ => [true]))

/-- Positive length of `copyLenUnaryBlock`. -/
theorem copyLenUnaryBlock_len_pos (totalLen srcIdx : Nat) :
    0 < (copyLenUnaryBlock totalLen srcIdx).len := by
  simp [copyLenUnaryBlock, pushFieldIrred_len_pos]

/-- Append `1^|w|` for field `srcIdx` of `ws = pre ++ (w :: mid)` in quadratic steps. -/
theorem copyLenUnaryBlock_exec {p : Program} {totalLen srcIdx base : Nat} {exits : Fin 1 → Nat}
    (pre mid : List Word) (w : Word)
    (hpre : pre.length = srcIdx) (hmid : mid.length = totalLen - srcIdx - 1)
    (htot : (pre ++ (w :: mid)).length = totalLen)
    (h : Installed (copyLenUnaryBlock totalLen srcIdx) p base exits)
    (L : List Symbol) (M : Nat) :
    let ws := pre ++ (w :: mid)
    let C := fieldsCost ws + 10
    ∃ t M', t ≤ 10 * C ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields ws ++ blanks M)
        t (exits 0, L, none, encodeFields (ws ++ [List.replicate w.length true]) ++ blanks M') := by
  dsimp only
  set ws := pre ++ (w :: mid)
  set C := fieldsCost ws + 10
  unfold copyLenUnaryBlock at h
  have i1 := h.seq_left (Or.inl Nat.zero_lt_one)
  have i2 := h.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec ws htot i1 L M
  rw [exits1_app, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e1
  have hws_eq : ws ++ [[]] = pre ++ (w :: (mid ++ [[]])) := by
    simp only [ws, List.append_assoc, List.cons_append]
  rw [hws_eq] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec pre mid (fun _ => [true]) w [] hpre hmid i2 L M1
  have hout : pre ++ (w :: (mid ++ [[] ++ w.flatMap (fun _ => [true])])) =
      ws ++ [List.replicate w.length true] := by
    simp only [ws, List.nil_append, flatMap_const_true_word, List.append_assoc, List.cons_append]
  rw [hout] at e2
  have hfc : fieldsCost ws = fieldsCost pre + (w.length + 2) + fieldsCost mid := by
    simp only [ws, fieldsCost_append, fieldsCost]; omega
  have hC10 : 10 ≤ C := by dsimp only [C]; omega
  have hbound : t1 + t2 ≤ 10 * C ^ 2 := by
    have hmB : max ([true] : Word).length ([true] : Word).length + 1 = 2 := rfl
    simp only [hmB, List.length_nil, Nat.zero_add] at ht2
    have hmul1 : w.length + 1 ≤ C := by omega
    have hmul2 : 2 * w.length + 2 * fieldsCost mid + 2 * (w.length * 2) + 3 * 2 + 16 ≤ 8 * C := by
      omega
    have hprod : (w.length + 1) *
        (2 * w.length + 2 * fieldsCost mid + 2 * (w.length * 2) + 3 * 2 + 16) ≤ C * (8 * C) :=
      Nat.mul_le_mul hmul1 hmul2
    have hsq : C ^ 2 = C * C := Nat.pow_two C
    have hC8 : C * (8 * C) = 8 * C ^ 2 := by rw [hsq, Nat.mul_left_comm]
    have h1C : 10 * C ≤ C ^ 2 := by rw [hsq]; exact Nat.mul_le_mul_right C hC10
    omega
  exact ⟨t1 + t2, M2, hbound, execComp e1 e2⟩

attribute [irreducible] copyFieldBlock copyLenUnaryBlock

/-- Retarget a 3-exit comparison block to accept on `<` or `=` (exits `0, 1 ↦ 1`, exit `2 ↦ 0`). -/
def cmpLeMap : Fin 3 → Fin 2
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨_ + 2, _⟩ => 0

/-- Retarget a 3-exit comparison block to accept only on `=` (exit `1 ↦ 1`, exits `0, 2 ↦ 0`). -/
def cmpEqMap : Fin 3 → Fin 2
  | ⟨1, _⟩ => 1
  | _ => 0

/-- Retarget `verifyFormulaBlock` to accept only on `some true` (exit `2 ↦ 1`, exits `0, 1 ↦ 0`). -/
def verifyTrueMap : Fin 3 → Fin 2
  | ⟨2, _⟩ => 1
  | _ => 0

private theorem cmpLeMap_cmpExit_of_le {a b : Nat} (h : a ≤ b) :
    cmpLeMap (cmpExit a b) = 1 := by
  unfold cmpExit
  split
  · rfl
  · split
    · rfl
    · omega

private theorem cmpLeMap_cmpExit_of_gt {a b : Nat} (h : ¬ a ≤ b) :
    cmpLeMap (cmpExit a b) = 0 := by
  unfold cmpExit
  split
  · omega
  · split
    · omega
    · rfl

private theorem cmpEqMap_cmpExit_of_eq {a b : Nat} (h : a = b) :
    cmpEqMap (cmpExit a b) = 1 := by
  subst h; simp [cmpExit]; rfl

private theorem cmpEqMap_cmpExit_of_ne {a b : Nat} (h : a ≠ b) :
    cmpEqMap (cmpExit a b) = 0 := by
  unfold cmpExit
  by_cases hlt : a < b
  · simp only [hlt, ↓reduceIte]; rfl
  · simp only [hlt, h, ↓reduceIte]; rfl

/-- Concrete polynomial-time `Block 2` verifier for `isSatAssignment` on `z = verifInput F d y w`. -/
def satAssignOnInput (z : Word) : Bool :=
  match unpackPairProof z with
  | none => false
  | some (aux, rest₁) =>
      match unpackPairProof rest₁ with
      | none => false
      | some (y, _) => isSatAssignment aux y

/-- On `verifInput aux d y w`, `satAssignOnInput` reduces exactly to `isSatAssignment aux y`. -/
@[simp] theorem satAssignOnInput_verifInput (aux d y w : Word) :
    satAssignOnInput (verifInput aux d y w) = isSatAssignment aux y := by
  simp [satAssignOnInput, verifInput]

private theorem cube_bound_copy {S fc : Nat} (hS : 10 ≤ S) (hfc : fc ≤ 20 * S) :
    10 * (fc + 10) ^ 2 ≤ 5000 * S ^ 3 := by
  have h1 : fc + 10 ≤ 21 * S := by omega
  have h2 : (fc + 10) ^ 2 ≤ (21 * S) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : (21 * S) ^ 2 = 441 * S ^ 2 := by rw [Nat.mul_pow]
  have h4 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)
  omega

/-- Sub-block 1: on `[z, 1^|aux|, aux ++ rest₁, aux]`, append `[1^|aux|, rest₁]`. -/
def unpackRestBlock : Block 1 :=
  (copyFieldBlock 4 1).seq
    ((copyFieldBlock 5 2).seq (acrossFields1_irred 4 dropSelfAtUnary))

/-- Positive length of `unpackRestBlock`. -/
theorem unpackRestBlock_len_pos : 0 < unpackRestBlock.len := by
  simp [unpackRestBlock, copyFieldBlock_len_pos]

/-- Cubic-time execution of `unpackRestBlock`. -/
theorem unpackRestBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed unpackRestBlock p base exits)
    (z aux rest₁ : Word) (haux : aux.length ≤ z.length) (har : (aux ++ rest₁).length ≤ z.length)
    (M : Nat) :
    let S := z.length + 10
    ∃ t M', t ≤ 20000 * S ^ 3 ∧
      Executes (step p)
        (base, [], none, encodeFields [z, List.replicate aux.length true, aux ++ rest₁, aux] ++ blanks M)
        t (exits 0, [], none,
          encodeFields [z, List.replicate aux.length true, aux ++ rest₁, aux,
            List.replicate aux.length true, rest₁] ++ blanks M') := by
  dsimp only
  set S := z.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_cu : S ≤ S ^ 3 := by
    calc S = S ^ 1 := (Nat.pow_one S).symm
      _ ≤ S ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1S3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S (by omega)
  unfold unpackRestBlock at h
  have i1 := h.seq_left (Or.inl Nat.zero_lt_one)
  have i2 := h.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i3 := h.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := copyFieldBlock_exec [z] [aux ++ rest₁, aux]
    (List.replicate aux.length true) rfl rfl rfl i1 [] M
  have ht1_b : t1 ≤ 5000 * S ^ 3 := Nat.le_trans ht1 (cube_bound_copy hS10 (by
    simp only [fieldsCost, List.length_replicate, List.cons_append, List.nil_append]; omega))
  rw [exits1_app, entry_of_pos (by simp [Block.seq, copyFieldBlock_len_pos])] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := copyFieldBlock_exec [z, List.replicate aux.length true]
    [aux, List.replicate aux.length true] (aux ++ rest₁) rfl rfl rfl i2 [] M1
  have ht2_b : t2 ≤ 5000 * S ^ 3 := Nat.le_trans ht2 (cube_bound_copy hS10 (by
    simp only [fieldsCost, List.length_replicate, List.cons_append, List.nil_append]; omega))
  rw [exits1_app, entry_of_pos (acrossFields1_irred_len_pos _ _)] at e2
  let pre4 : List Word := [z, List.replicate aux.length true, aux ++ rest₁, aux]
  have hpre4_fc : fieldsCost pre4 ≤ 20 * S := by
    simp only [pre4, fieldsCost, List.length_replicate]; omega
  have he2_eq : encodeFields (([z, List.replicate aux.length true] ++
      ((aux ++ rest₁) :: [aux, List.replicate aux.length true])) ++ [aux ++ rest₁]) ++ blanks M2 =
      encodeFields pre4 ++ (encodeFields [List.replicate aux.length true, aux ++ rest₁] ++ blanks M2) := by
    simp only [pre4, encodeFields, List.cons_append, List.nil_append, List.append_assoc]
  rw [he2_eq] at e2
  obtain ⟨t3, R3, ht3, ⟨M3, rfl⟩, e3⟩ := acrossFields1_irred_exec pre4 i3
    (L := []) (R := encodeFields [List.replicate aux.length true, aux ++ rest₁] ++ blanks M2)
    (P := fun R' => ∃ M', R' = encodeFields [List.replicate aux.length true, rest₁] ++ blanks M')
    (Bnd := 60 * (aux.length + (aux ++ rest₁).length + 10) ^ 3)
    (fun hiD => by
      obtain ⟨td, Md, htd, hed⟩ := dropSelfAtUnary_exec hiD aux.length (aux ++ rest₁) _ M2
      rw [entry_of_pos dropSelfAtUnary_len_pos]
      rw [List.drop_left' rfl] at hed
      exact ⟨td, _, htd, ⟨Md, rfl⟩, hed⟩)
  have ht3_b : t3 ≤ 5000 * S ^ 3 := by
    have hcu := Nat.pow_le_pow_left (show aux.length + (aux ++ rest₁).length + 10 ≤ 3 * S by omega) 3
    rw [Nat.mul_pow] at hcu; omega
  have he3_eq : encodeFields pre4 ++ (encodeFields [List.replicate aux.length true, rest₁] ++ blanks M3) =
      encodeFields [z, List.replicate aux.length true, aux ++ rest₁, aux,
        List.replicate aux.length true, rest₁] ++ blanks M3 := by
    rw [← List.append_assoc, ← encodeFields_append_sym]; rfl
  rw [he3_eq] at e3
  exact ⟨t1 + t2 + t3, M3, by omega, execComp (execComp e1 e2) e3⟩

attribute [irreducible] unpackRestBlock

/-- Sub-block 2: on `[rest₁]` with arbitrary left stack `L`, unpack `unpackPairProof rest₁`.
Exits `0` on malformed input; exits `1` with 9 fields whose last field is `y` when
`unpackPairProof rest₁ = some (y, rest₂)`. -/
def unpackSecondPairBlock : Block 2 :=
  headerGenBlock.seq2
    (passJump 0)
    ((tailAfterZeroBlock 1).seq2
      (passJump 0)
      ((copyLenUnaryBlock 3 2).seq
        ((copyFieldBlock 4 1).seq
          ((copyFieldBlock 5 3).seq
            (((acrossFields3_irred 4 unaryCompareBlock).retarget cmpLeMap).seq2
              (passJump 0)
              ((copyFieldBlock 6 1).seq
                ((copyFieldBlock 7 2).seq
                  ((pushFieldIrred 8).seq
                    ((acrossFields1_irred 6 takeFromAtUnary).seq (passJump 1))))))))))

/-- Positive length of `unpackSecondPairBlock`. -/
theorem unpackSecondPairBlock_len_pos : 0 < unpackSecondPairBlock.len := by
  simp [unpackSecondPairBlock, headerGenBlock_len_pos]

/-- Cubic-time execution of `unpackSecondPairBlock` for arbitrary left tape `L`. -/
theorem unpackSecondPairBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed unpackSecondPairBlock p base exits)
    (rest₁ : Word) (L : List Symbol) (M : Nat) :
    let S := rest₁.length + 10
    match unpackPairProof rest₁ with
    | none =>
        ∃ t RF, t ≤ 50000 * S ^ 3 ∧
          Executes (step p) (base, L, none, encodeFields [rest₁] ++ blanks M)
            t (exits 0, L, none, RF)
    | some (y, _) =>
        ∃ t M' mid7, mid7.length = 8 ∧ (∀ w ∈ mid7, w.length ≤ rest₁.length) ∧
          y.length ≤ rest₁.length ∧
          t ≤ 50000 * S ^ 3 ∧
          Executes (step p) (base, L, none, encodeFields [rest₁] ++ blanks M)
            t (exits 1, L, none, encodeFields (mid7 ++ [y]) ++ blanks M') := by
  dsimp only
  set S := rest₁.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := by
    calc S = S ^ 1 := (Nat.pow_one S).symm
      _ ≤ S ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
  have hS_cu : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1S3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S (by omega)
  unfold unpackSecondPairBlock at h
  obtain ⟨iHdr, iRej0, iB1⟩ := h.seq2_parts (Or.inl Nat.zero_lt_two) (Or.inl Nat.zero_lt_two)
  have hhdr := headerGenBlock_exec iHdr rest₁ L M
  rcases hp : SATCertificate.parseUnary rest₁ with _ | ⟨m, tail₁⟩
  · simp only [hp] at hhdr
    obtain ⟨t1, M1, ht1, e1⟩ := hhdr
    change t1 ≤ 40 * S ^ 2 at ht1
    rw [exits2_zero, entry_of_pos (passJump_len_pos 0)] at e1
    have hup : unpackPairProof rest₁ = none := by simp [unpackPairProof, hp]
    rw [hup]; dsimp only
    exact ⟨t1 + 1, _, by omega, execComp e1 (passJump_exec iRej0 _)⟩
  · simp only [hp] at hhdr
    obtain ⟨hr_eq, t1, M1, ht1, e1⟩ := hhdr
    change t1 ≤ 40 * S ^ 2 at ht1
    have hm_le : m ≤ rest₁.length := by rw [hr_eq]; simp
    have htl_le : tail₁.length ≤ rest₁.length := by rw [hr_eq]; simp; omega
    rw [exits2_one, entry_of_pos (by simp [Block.seq2, tailAfterZeroBlock_len_pos])] at e1
    obtain ⟨iTail, iRej1, iB2⟩ := iB1.seq2_parts (Or.inl Nat.zero_lt_two) (Or.inl Nat.zero_lt_two)
    have htail := tailAfterZeroBlock_any_exec [List.replicate m true] rfl iTail rest₁ L M1
    simp only [hp] at htail
    obtain ⟨_, t2, M2, ht2, e2⟩ := htail
    have ht2_b : t2 ≤ 5000 * S ^ 3 := by
      have hfc : rest₁.length + fieldsCost [List.replicate m true] + 10 ≤ 3 * S := by
        simp only [fieldsCost, List.length_replicate]; omega
      have hsq := Nat.pow_le_pow_left hfc 2
      rw [Nat.mul_pow] at hsq; omega
    rw [exits2_one, entry_of_pos (by simp [Block.seq, copyLenUnaryBlock_len_pos])] at e2
    have iCL := iB2.seq_left (Or.inl Nat.zero_lt_two)
    have iB3 := iB2.seq_right
    have iC1 := iB3.seq_left (Or.inl Nat.zero_lt_two)
    have iB4 := iB3.seq_right
    have iC2 := iB4.seq_left (Or.inl Nat.zero_lt_two)
    have iB5 := iB4.seq_right
    rw [show rest₁ :: ([List.replicate m true] ++ [tail₁]) =
        [rest₁, List.replicate m true] ++ (tail₁ :: []) from rfl] at e2
    obtain ⟨t3, M3, ht3, e3⟩ := copyLenUnaryBlock_exec [rest₁, List.replicate m true] []
      tail₁ rfl rfl rfl iCL L M2
    have ht3_b : t3 ≤ 5000 * S ^ 3 := Nat.le_trans ht3 (cube_bound_copy hS10 (by
      simp only [fieldsCost, List.length_replicate, List.cons_append, List.nil_append]; omega))
    rw [exits1_app, entry_of_pos (by simp [Block.seq, copyFieldBlock_len_pos])] at e3
    rw [show ([rest₁, List.replicate m true] ++ [tail₁]) ++ [List.replicate tail₁.length true] =
        [rest₁] ++ (List.replicate m true :: [tail₁, List.replicate tail₁.length true]) from rfl] at e3
    obtain ⟨t4, M4, ht4, e4⟩ := copyFieldBlock_exec [rest₁]
      [tail₁, List.replicate tail₁.length true] (List.replicate m true) rfl rfl rfl iC1 L M3
    have ht4_b : t4 ≤ 5000 * S ^ 3 := Nat.le_trans ht4 (cube_bound_copy hS10 (by
      simp only [fieldsCost, List.length_replicate, List.cons_append, List.nil_append]; omega))
    rw [exits1_app, entry_of_pos (by simp [Block.seq, copyFieldBlock_len_pos])] at e4
    rw [show ([rest₁] ++ (List.replicate m true :: [tail₁, List.replicate tail₁.length true])) ++
        [List.replicate m true] =
        [rest₁, List.replicate m true, tail₁] ++
          (List.replicate tail₁.length true :: [List.replicate m true]) from rfl] at e4
    obtain ⟨t5, M5, ht5, e5⟩ := copyFieldBlock_exec [rest₁, List.replicate m true, tail₁]
      [List.replicate m true] (List.replicate tail₁.length true) rfl rfl rfl iC2 L M4
    have ht5_b : t5 ≤ 5000 * S ^ 3 := Nat.le_trans ht5 (cube_bound_copy hS10 (by
      simp only [fieldsCost, List.length_replicate, List.cons_append, List.nil_append]; omega))
    let w4 : List Word := [rest₁, List.replicate m true, tail₁, List.replicate tail₁.length true]
    have hw4_fc : fieldsCost w4 ≤ 20 * S := by
      simp only [w4, fieldsCost, List.length_replicate]; omega
    have he5_eq : encodeFields (([rest₁, List.replicate m true, tail₁] ++
        (List.replicate tail₁.length true :: [List.replicate m true])) ++
        [List.replicate tail₁.length true]) ++ blanks M5 =
        encodeFields w4 ++
          (encodeFields [List.replicate m true, List.replicate tail₁.length true] ++ blanks M5) := by
      rw [← List.append_assoc, ← encodeFields_append_sym]; rfl
    rw [he5_eq, exits1_app, entry_of_pos (by simp [Block.seq2, Block.retarget, acrossFields3_irred_len_pos])] at e5
    obtain ⟨iCmp, iRej2, iB6⟩ := iB5.seq2_parts (Or.inl Nat.zero_lt_two) (Or.inl Nat.zero_lt_two)
    obtain ⟨t6, ht6, e6⟩ := acrossFields3_irred_exec w4 iCmp.retarget
      (L := L)
      (R := encodeFields [List.replicate m true, List.replicate tail₁.length true] ++ blanks M5)
      (R' := encodeFields [List.replicate m true, List.replicate tail₁.length true] ++ blanks M5)
      (Bnd := 4 * (m + tail₁.length + 2) ^ 2 + 1) (ei := cmpExit m tail₁.length)
      (fun hiU => unaryCompareBlock_exec hiU m tail₁.length _ _)
    have ht6_b : t6 ≤ 5000 * S ^ 3 := by
      have hsq := Nat.pow_le_pow_left (show m + tail₁.length + 2 ≤ 2 * S by omega) 2
      rw [Nat.mul_pow] at hsq; omega
    by_cases hmt : m ≤ tail₁.length
    · rw [cmpLeMap_cmpExit_of_le hmt, exits2_one, entry_of_pos (by simp [Block.seq, copyFieldBlock_len_pos])] at e6
      have hup : unpackPairProof rest₁ = some (tail₁.take m, tail₁.drop m) := by
        simp [unpackPairProof, hp, hmt]
      rw [hup]; dsimp only
      have iC3 := iB6.seq_left (Or.inl Nat.zero_lt_two)
      have iB7 := iB6.seq_right
      have iC4 := iB7.seq_left (Or.inl Nat.zero_lt_two)
      have iB8 := iB7.seq_right
      have iP8 := iB8.seq_left (Or.inl Nat.zero_lt_two)
      have iB9 := iB8.seq_right
      have iTk := iB9.seq_left (Or.inl Nat.zero_lt_two)
      have iJ1 := iB9.seq_right
      have he6_eq : encodeFields w4 ++
          (encodeFields [List.replicate m true, List.replicate tail₁.length true] ++ blanks M5) =
          encodeFields ([rest₁] ++ (List.replicate m true ::
            [tail₁, List.replicate tail₁.length true, List.replicate m true,
              List.replicate tail₁.length true])) ++ blanks M5 := by
        rw [← List.append_assoc, ← encodeFields_append_sym]; rfl
      obtain ⟨t7, M7, ht7, e7⟩ := copyFieldBlock_exec [rest₁]
        [tail₁, List.replicate tail₁.length true, List.replicate m true, List.replicate tail₁.length true]
        (List.replicate m true) rfl rfl rfl iC3 L M5
      rw [← he6_eq] at e7
      have ht7_b : t7 ≤ 5000 * S ^ 3 := Nat.le_trans ht7 (cube_bound_copy hS10 (by
        simp only [fieldsCost, List.length_replicate, List.cons_append, List.nil_append]; omega))
      rw [exits1_app, entry_of_pos (by simp [Block.seq, copyFieldBlock_len_pos])] at e7
      rw [show ([rest₁] ++ (List.replicate m true ::
            [tail₁, List.replicate tail₁.length true, List.replicate m true,
              List.replicate tail₁.length true])) ++ [List.replicate m true] =
          [rest₁, List.replicate m true] ++ (tail₁ ::
            [List.replicate tail₁.length true, List.replicate m true,
              List.replicate tail₁.length true, List.replicate m true]) from rfl] at e7
      obtain ⟨t8, M8, ht8, e8⟩ := copyFieldBlock_exec [rest₁, List.replicate m true]
        [List.replicate tail₁.length true, List.replicate m true,
          List.replicate tail₁.length true, List.replicate m true]
        tail₁ rfl rfl rfl iC4 L M7
      have ht8_b : t8 ≤ 5000 * S ^ 3 := Nat.le_trans ht8 (cube_bound_copy hS10 (by
        simp only [fieldsCost, List.length_replicate, List.cons_append, List.nil_append]; omega))
      rw [exits1_app, entry_of_pos (by simp [Block.seq, pushFieldIrred_len_pos])] at e8
      let w6 : List Word := w4 ++ [List.replicate m true, List.replicate tail₁.length true]
      have hw6_fc : fieldsCost w6 ≤ 20 * S := by
        simp only [w6, w4, fieldsCost, List.length_replicate, List.cons_append, List.nil_append]; omega
      rw [show ([rest₁, List.replicate m true] ++ (tail₁ ::
            [List.replicate tail₁.length true, List.replicate m true,
              List.replicate tail₁.length true, List.replicate m true])) ++ [tail₁] =
          w6 ++ [List.replicate m true, tail₁] from rfl] at e8
      obtain ⟨t9, M9, ht9, e9⟩ := pushFieldIrred_exec (w6 ++ [List.replicate m true, tail₁])
        rfl iP8 L M8
      have ht9_b : t9 ≤ 5000 * S ^ 3 := by
        simp only [w6, w4, fieldsCost, List.length_replicate, List.cons_append, List.nil_append] at ht9; omega
      have he9_eq : encodeFields ((w6 ++ [List.replicate m true, tail₁]) ++ [[]]) ++ blanks M9 =
          encodeFields w6 ++ (encodeFields [List.replicate m true, tail₁, []] ++ blanks M9) := by
        rw [← List.append_assoc, ← encodeFields_append_sym]; rfl
      rw [he9_eq, exits1_app, entry_of_pos (by simp [Block.seq, acrossFields1_irred_len_pos])] at e9
      obtain ⟨t10, R10, ht10, ⟨M10, rfl⟩, e10⟩ := acrossFields1_irred_exec w6 iTk
        (L := L) (R := encodeFields [List.replicate m true, tail₁, []] ++ blanks M9)
        (P := fun R' => ∃ M', R' = encodeFields [List.replicate m true, tail₁, tail₁.take m] ++ blanks M')
        (Bnd := 80 * (m + tail₁.length + 10) ^ 3)
        (fun hiTk => by
          obtain ⟨td, Md, htd, hed⟩ := takeFromAtUnary_exec hiTk m tail₁ _ M9
          rw [entry_of_pos takeFromAtUnary_len_pos]
          exact ⟨td, _, htd, ⟨Md, rfl⟩, hed⟩)
      have ht10_b : t10 ≤ 5000 * S ^ 3 := by
        have hcu := Nat.pow_le_pow_left (show m + tail₁.length + 10 ≤ 3 * S by omega) 3
        rw [Nat.mul_pow] at hcu; omega
      rw [exits1_app, entry_of_pos (passJump_len_pos 1)] at e10
      let mid7 : List Word := w6 ++ [List.replicate m true, tail₁]
      have hmid7_all : ∀ w ∈ mid7, w.length ≤ rest₁.length := by
        intro w hw
        simp only [mid7, w6, w4, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp) <;> omega
      have he10_out : encodeFields w6 ++
          (encodeFields [List.replicate m true, tail₁, tail₁.take m] ++ blanks M10) =
          encodeFields (mid7 ++ [tail₁.take m]) ++ blanks M10 := by
        rw [← List.append_assoc, ← encodeFields_append_sym]; rfl
      rw [he10_out] at e10
      have hyt_le : (tail₁.take m).length ≤ rest₁.length := by rw [List.length_take]; omega
      refine ⟨_, M10, mid7, rfl, hmid7_all, hyt_le, ?_,
        execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5
          (execComp e6 (execComp e7 (execComp e8 (execComp e9
            (execComp e10 (passJump_exec iJ1 _))))))))))⟩
      omega
    · rw [cmpLeMap_cmpExit_of_gt hmt, exits2_zero, entry_of_pos (passJump_len_pos 0)] at e6
      have hup : unpackPairProof rest₁ = none := by simp [unpackPairProof, hp, hmt]
      rw [hup]; dsimp only
      refine ⟨_, _, ?_,
        execComp e1 (execComp e2 (execComp e3 (execComp e4
          (execComp e5 (execComp e6 (passJump_exec iRej2 _))))))⟩
      omega

attribute [irreducible] unpackSecondPairBlock

/-- Sub-block 3: on `[aux, y]` with arbitrary left stack `L`, verify `isSatAssignment aux y = true`. -/
def checkSatAssignBlock : Block 2 :=
  (copyFieldBlock 2 0).seq
    ((acrossFields2_irred 2 headerGenBlock).seq2
      (passJump 0)
      ((copyLenUnaryBlock 4 1).seq
        (((acrossFields3_irred 3 unaryCompareBlock).retarget cmpEqMap).seq2
          (passJump 0)
          ((copyFieldBlock 5 0).seq
            ((copyFieldBlock 6 1).seq
              ((acrossFields3_irred 5 (verifyFormulaBlock 0)).retarget verifyTrueMap))))))

/-- Positive length of `checkSatAssignBlock`. -/
theorem checkSatAssignBlock_len_pos : 0 < checkSatAssignBlock.len := by
  simp [checkSatAssignBlock, copyFieldBlock_len_pos]

/-- Cubic-time execution of `checkSatAssignBlock` on `[aux, y]` for arbitrary left tape `L`. -/
theorem checkSatAssignBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed checkSatAssignBlock p base exits)
    (aux y : Word) (L : List Symbol) (M : Nat) :
    let S := aux.length + y.length + 10
    ∃ t RF, t ≤ 50000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields [aux, y] ++ blanks M)
        t (exits (if isSatAssignment aux y then 1 else 0), L, none, RF) := by
  dsimp only
  set S := aux.length + y.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := by
    calc S = S ^ 1 := (Nat.pow_one S).symm
      _ ≤ S ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
  have hS_cu : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1S3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S (by omega)
  unfold checkSatAssignBlock at h
  have iC0 := h.seq_left (Or.inl Nat.zero_lt_two)
  obtain ⟨iHdr, iRej0, iB1⟩ := h.seq_right.seq2_parts (Or.inl Nat.zero_lt_two) (Or.inl Nat.zero_lt_two)
  obtain ⟨t1, M1, ht1, e1⟩ := copyFieldBlock_exec [] [y] aux rfl rfl rfl iC0 L M
  have ht1_b : t1 ≤ 5000 * S ^ 3 := Nat.le_trans ht1 (cube_bound_copy hS10 (by
    simp only [fieldsCost, List.nil_append]; omega))
  have he1_eq : encodeFields (([] ++ aux :: [y]) ++ [aux]) ++ blanks M1 =
      encodeFields [aux, y] ++ (encodeFields [aux] ++ blanks M1) := by
    rw [← List.append_assoc, ← encodeFields_append_sym]; rfl
  rw [he1_eq, exits1_app, entry_of_pos (by simp [Block.seq2, acrossFields2_irred_len_pos])] at e1
  have hfc2 : fieldsCost [aux, y] ≤ 20 * S := by simp only [fieldsCost]; omega
  rcases hp : SATCertificate.parseUnary aux with _ | ⟨n, body⟩
  · obtain ⟨t2, R2, ht2, _, e2⟩ := acrossFields2_irred_exec [aux, y] iHdr
      (L := L) (R := encodeFields [aux] ++ blanks M1)
      (P := fun _ => True) (Bnd := 40 * (aux.length + 10) ^ 2) (ei := 0)
      (fun hiH => by
        have hh := headerGenBlock_exec hiH aux (SATUniversalSearch.leftStack [aux, y] L) M1
        simp only [hp] at hh
        obtain ⟨tf, M', htf, hef⟩ := hh
        exact ⟨tf, _, htf, trivial, hef⟩)
    rw [exits2_zero, entry_of_pos (passJump_len_pos 0)] at e2
    have hdec : SATCertificate.decodeFormula aux = none := by
      simp [SATCertificate.decodeFormula, hp]
    have hsat : isSatAssignment aux y = false := by simp [isSatAssignment, hdec]
    rw [hsat]
    have ht2_b : t2 ≤ 5000 * S ^ 3 := by
      have hsq := Nat.pow_le_pow_left (show aux.length + 10 ≤ S by omega) 2; omega
    refine ⟨_, _, ?_, execComp e1 (execComp e2 (passJump_exec iRej0 _))⟩
    omega
  · have haux_eq := SATCertificate.parseUnary_sound hp
    have hn_le : n ≤ aux.length := by
      rw [haux_eq, List.length_append, SATCertificate.unary_length]; omega
    obtain ⟨t2, R2, ht2, ⟨M2, rfl⟩, e2⟩ := acrossFields2_irred_exec [aux, y] iHdr
      (L := L) (R := encodeFields [aux] ++ blanks M1)
      (P := fun R' => ∃ M', R' = encodeFields [aux, List.replicate n true] ++ blanks M')
      (Bnd := 40 * (aux.length + 10) ^ 2) (ei := 1)
      (fun hiH => by
        have hh := headerGenBlock_exec hiH aux (SATUniversalSearch.leftStack [aux, y] L) M1
        simp only [hp] at hh
        obtain ⟨_, tf, M', htf, hef⟩ := hh
        exact ⟨tf, _, htf, ⟨M', rfl⟩, hef⟩)
    have ht2_b : t2 ≤ 5000 * S ^ 3 := by
      have hsq := Nat.pow_le_pow_left (show aux.length + 10 ≤ S by omega) 2; omega
    have he2_eq : encodeFields [aux, y] ++ (encodeFields [aux, List.replicate n true] ++ blanks M2) =
        encodeFields ([aux] ++ (y :: [aux, List.replicate n true])) ++ blanks M2 := by
      rw [← List.append_assoc, ← encodeFields_append_sym]; rfl
    rw [he2_eq, exits2_one, entry_of_pos (by simp [Block.seq, copyLenUnaryBlock_len_pos])] at e2
    have iCL := iB1.seq_left (Or.inl Nat.zero_lt_two)
    obtain ⟨iCmp, iRej1, iB2⟩ := iB1.seq_right.seq2_parts (Or.inl Nat.zero_lt_two) (Or.inl Nat.zero_lt_two)
    obtain ⟨t3, M3, ht3, e3⟩ := copyLenUnaryBlock_exec [aux] [aux, List.replicate n true]
      y rfl rfl rfl iCL L M2
    have ht3_b : t3 ≤ 5000 * S ^ 3 := Nat.le_trans ht3 (cube_bound_copy hS10 (by
      simp only [fieldsCost, List.length_replicate, List.cons_append, List.nil_append]; omega))
    have he3_eq : encodeFields (([aux] ++ y :: [aux, List.replicate n true]) ++
        [List.replicate y.length true]) ++ blanks M3 =
        encodeFields [aux, y, aux] ++
          (encodeFields [List.replicate n true, List.replicate y.length true] ++ blanks M3) := by
      rw [← List.append_assoc, ← encodeFields_append_sym]; rfl
    rw [he3_eq, exits1_app, entry_of_pos (by simp [Block.seq2, Block.retarget, acrossFields3_irred_len_pos])] at e3
    have hfc3 : fieldsCost [aux, y, aux] ≤ 20 * S := by simp only [fieldsCost]; omega
    obtain ⟨t4, ht4, e4⟩ := acrossFields3_irred_exec [aux, y, aux] iCmp.retarget
      (L := L)
      (R := encodeFields [List.replicate n true, List.replicate y.length true] ++ blanks M3)
      (R' := encodeFields [List.replicate n true, List.replicate y.length true] ++ blanks M3)
      (Bnd := 4 * (n + y.length + 2) ^ 2 + 1) (ei := cmpExit n y.length)
      (fun hiU => unaryCompareBlock_exec hiU n y.length _ _)
    have ht4_b : t4 ≤ 5000 * S ^ 3 := by
      have hsq := Nat.pow_le_pow_left (show n + y.length + 2 ≤ S by omega) 2; omega
    by_cases hny : n = y.length
    · rw [cmpEqMap_cmpExit_of_eq hny, exits2_one, entry_of_pos (by simp [Block.seq, copyFieldBlock_len_pos])] at e4
      have iC1 := iB2.seq_left (Or.inl Nat.zero_lt_two)
      have iC2 := iB2.seq_right.seq_left (Or.inl Nat.zero_lt_two)
      have iVer := iB2.seq_right.seq_right
      have he4_eq : encodeFields [aux, y, aux] ++
          (encodeFields [List.replicate n true, List.replicate y.length true] ++ blanks M3) =
          encodeFields ([] ++ aux :: [y, aux, List.replicate n true, List.replicate y.length true]) ++
            blanks M3 := by
        rw [← List.append_assoc, ← encodeFields_append_sym]; rfl
      obtain ⟨t5, M5, ht5, e5⟩ := copyFieldBlock_exec []
        [y, aux, List.replicate n true, List.replicate y.length true] aux rfl rfl rfl iC1 L M3
      rw [← he4_eq] at e5
      have ht5_b : t5 ≤ 5000 * S ^ 3 := Nat.le_trans ht5 (cube_bound_copy hS10 (by
        simp only [fieldsCost, List.length_replicate, List.nil_append]; omega))
      rw [exits1_app, entry_of_pos (by simp [Block.seq, copyFieldBlock_len_pos])] at e5
      rw [show ([] ++ aux :: [y, aux, List.replicate n true, List.replicate y.length true]) ++ [aux] =
          [aux] ++ (y :: [aux, List.replicate n true, List.replicate y.length true, aux]) from rfl] at e5
      obtain ⟨t6, M6, ht6, e6⟩ := copyFieldBlock_exec [aux]
        [aux, List.replicate n true, List.replicate y.length true, aux] y rfl rfl rfl iC2 L M5
      have ht6_b : t6 ≤ 5000 * S ^ 3 := Nat.le_trans ht6 (cube_bound_copy hS10 (by
        simp only [fieldsCost, List.length_replicate, List.cons_append, List.nil_append]; omega))
      let w5 : List Word := [aux, y, aux, List.replicate n true, List.replicate y.length true]
      have hw5_fc : fieldsCost w5 ≤ 20 * S := by
        simp only [w5, fieldsCost, List.length_replicate]; omega
      have he6_eq : encodeFields (([aux] ++ y ::
          [aux, List.replicate n true, List.replicate y.length true, aux]) ++ [y]) ++ blanks M6 =
          encodeFields w5 ++ (encodeFields [aux, y] ++ blanks M6) := by
        rw [← List.append_assoc, ← encodeFields_append_sym]; rfl
      rw [he6_eq, exits1_app, entry_of_pos (by simp [Block.retarget, acrossFields3_irred_len_pos])] at e6
      have haux_y : aux = List.replicate y.length true ++ false :: body := by
        rw [← hny]; simpa [SATCertificate.unary] using haux_eq
      let outOpt : Option Bool :=
        match SATCertificate.decodeFormula aux with
        | none => none
        | some ⟨_, f⟩ => some (f.eval (fun i => (PNP.BinaryCounter.value y).testBit i.val))
      obtain ⟨t7, R7, ht7, _, e7⟩ := acrossFields3_irred_exec_P w5 iVer.retarget
        (L := L) (R := encodeFields [aux, y] ++ blanks M6)
        (fun _ => True)
        (Bnd := 500 * (aux.length + y.length + 10) ^ 3) (ei := optBoolExit outOpt)
        (fun hiV => by
          obtain ⟨tv, Mv, htv, hexv⟩ :=
            verifyFormulaBlock_exec [] hiV body y (SATUniversalSearch.leftStack w5 L) M6
          have hxs_eq : List.replicate y.length true ++ false :: body = aux := haux_y.symm
          simp only [hxs_eq, fieldsCost, List.nil_append, Nat.add_zero] at htv hexv
          exact ⟨tv, _, htv, trivial, hexv⟩)
      have hexit_eq : verifyTrueMap (optBoolExit outOpt) = (if isSatAssignment aux y then 1 else 0) := by
        dsimp only [outOpt]
        unfold isSatAssignment
        cases hdec : SATCertificate.decodeFormula aux with
        | none => rfl
        | some pf =>
            rcases pf with ⟨ar, f⟩
            have hs := SATCertificate.decodeFormula_sound hdec
            have hpu := congrArg SATCertificate.parseUnary hs
            rw [hp] at hpu
            have hpu2 : SATCertificate.parseUnary (SATCertificate.encodeFormula f) =
                some (ar, SATCertificate.encodeBody f) := by simp [SATCertificate.encodeFormula]
            rw [hpu2] at hpu
            have har : ar = n := (Prod.mk.inj (Option.some.inj hpu)).1.symm
            have hyl : y.length = ar := by omega
            dsimp only
            rw [eval_value_eq_eval_getD f hyl]
            simp only [hyl, decide_true, Bool.true_and]
            cases f.eval (fun i => y.getD i.val false) <;> rfl
      rw [hexit_eq] at e7
      refine ⟨_, _, ?_,
        execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 (execComp e6 e7)))))⟩
      change t7 ≤ 2 * fieldsCost w5 + 500 * S ^ 3 + 1 at ht7
      omega
    · rw [cmpEqMap_cmpExit_of_ne hny, exits2_zero, entry_of_pos (passJump_len_pos 0)] at e4
      have hsat : isSatAssignment aux y = false := by
        simp only [isSatAssignment]
        rcases hdec : SATCertificate.decodeFormula aux with _ | ⟨ar, f⟩
        · rfl
        · have har : ar = n := by
            have hs := SATCertificate.decodeFormula_sound hdec
            have hpu := congrArg SATCertificate.parseUnary hs
            rw [hp] at hpu
            have hpu2 : SATCertificate.parseUnary (SATCertificate.encodeFormula f) =
                some (ar, SATCertificate.encodeBody f) := by simp [SATCertificate.encodeFormula]
            rw [hpu2] at hpu
            exact (Prod.mk.inj (Option.some.inj hpu)).1.symm
          have hne : y.length ≠ ar := by omega
          simp [hne]
      rw [hsat]
      refine ⟨_, _, ?_,
        execComp e1 (execComp e2 (execComp e3 (execComp e4 (passJump_exec iRej1 _))))⟩
      omega

attribute [irreducible] checkSatAssignBlock

/-- Concrete polynomial-time `Block 2` verifier for `isSatAssignment` on `z = verifInput F d y w`,
assembled modularly from `unpackPairBlock`, `unpackRestBlock`, `unpackSecondPairBlock`, and
`checkSatAssignBlock`. -/
def satAssignVerifierBlock : Block 2 :=
  unpackPairBlock.seq2
    (passJump 0)
    (unpackRestBlock.seq
      ((acrossFields2_irred 5 unpackSecondPairBlock).seq2
        (passJump 0)
        ((copyFieldBlock 14 3).seq
          ((copyFieldBlock 15 13).seq
            (acrossFields2_irred 14 checkSatAssignBlock)))))

/-- Positive length of `satAssignVerifierBlock`. -/
theorem satAssignVerifierBlock_len_pos : 0 < satAssignVerifierBlock.len := by
  simp [satAssignVerifierBlock, unpackPairBlock_len_pos]

/-- Explicit cubic time constant for `satAssignVerifierBlock`. -/
def satAssignVerifierCost : Nat := 600000

private theorem installed_across2_congr {k₁ k₂ : Nat} (hk : k₁ = k₂) {B : Block 2}
    {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (acrossFields2_irred k₁ B) p base exits) :
    Installed (acrossFields2_irred k₂ B) p base exits := hk ▸ h

/-- Cubic-time execution specification of `satAssignVerifierBlock` on arbitrary input `z`. -/
theorem satAssignVerifierBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed satAssignVerifierBlock p base exits) (z : Word) (M : Nat) :
    let S := z.length + 10
    ∃ t RF, t ≤ satAssignVerifierCost * S ^ 3 ∧
      Executes (step p) (base, [], none, encodeFields [z] ++ blanks M)
        t (exits (if satAssignOnInput z then 1 else 0), [], none, RF) := by
  dsimp only
  set S := z.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_cu : S ≤ S ^ 3 := by
    calc S = S ^ 1 := (Nat.pow_one S).symm
      _ ≤ S ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1S3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S (by omega)
  unfold satAssignVerifierBlock at h
  obtain ⟨iUnp, iRej0, iB1⟩ := h.seq2_parts (Or.inl Nat.zero_lt_two) (Or.inl Nat.zero_lt_two)
  have hup1_eval := unpackPairBlock_exec iUnp z M
  rcases hup1 : unpackPairProof z with _ | ⟨aux, rest₁⟩
  · simp only [hup1] at hup1_eval
    obtain ⟨t1, RF1, ht1, e1⟩ := hup1_eval
    change t1 ≤ 950 * S ^ 3 at ht1
    rw [exits2_zero, entry_of_pos (passJump_len_pos 0)] at e1
    have hsat : satAssignOnInput z = false := by simp [satAssignOnInput, hup1]
    rw [hsat]
    exact ⟨t1 + 1, RF1, by unfold satAssignVerifierCost; omega,
      execComp e1 (passJump_exec iRej0 _)⟩
  · simp only [hup1] at hup1_eval
    obtain ⟨hz_eq, t1, M1, ht1, e1⟩ := hup1_eval
    change t1 ≤ 950 * S ^ 3 at ht1
    have haux_le : aux.length ≤ z.length := by rw [hz_eq, pairProof_length]; omega
    have hrest1_le : rest₁.length ≤ z.length := by rw [hz_eq, pairProof_length]; omega
    have har_le : (aux ++ rest₁).length ≤ z.length := by
      rw [List.length_append, hz_eq, pairProof_length]; omega
    rw [exits2_one, entry_of_pos (by simp [Block.seq, unpackRestBlock_len_pos])] at e1
    have iRest := iB1.seq_left (Or.inl Nat.zero_lt_two)
    obtain ⟨iUnp2, iRej1, iB2⟩ := iB1.seq_right.seq2_parts (Or.inl Nat.zero_lt_two) (Or.inl Nat.zero_lt_two)
    obtain ⟨t2, M2, ht2, e2⟩ := unpackRestBlock_exec iRest z aux rest₁ haux_le har_le M1
    change t2 ≤ 20000 * S ^ 3 at ht2
    let pre5 : List Word := [z, List.replicate aux.length true, aux ++ rest₁, aux,
      List.replicate aux.length true]
    have hpre5_fc : fieldsCost pre5 ≤ 20 * S := by
      simp only [pre5, fieldsCost, List.length_replicate]; omega
    have he2_eq : encodeFields [z, List.replicate aux.length true, aux ++ rest₁, aux,
        List.replicate aux.length true, rest₁] ++ blanks M2 =
        encodeFields pre5 ++ (encodeFields [rest₁] ++ blanks M2) := by
      rw [← List.append_assoc, ← encodeFields_append_sym]; rfl
    rw [he2_eq, exits1_app, entry_of_pos (by simp [Block.seq2, acrossFields2_irred_len_pos])] at e2
    rcases hup2 : unpackPairProof rest₁ with _ | ⟨y, rest₂⟩
    · obtain ⟨t3, R3, ht3, _, e3⟩ := acrossFields2_irred_exec pre5 iUnp2
        (L := []) (R := encodeFields [rest₁] ++ blanks M2)
        (P := fun _ => True) (Bnd := 50000 * (rest₁.length + 10) ^ 3) (ei := 0)
        (fun hiU => by
          have hh := unpackSecondPairBlock_exec hiU rest₁ (SATUniversalSearch.leftStack pre5 []) M2
          simp only [hup2] at hh
          obtain ⟨tf, RF, htf, hef⟩ := hh
          exact ⟨tf, RF, htf, trivial, hef⟩)
      rw [exits2_zero, entry_of_pos (passJump_len_pos 0)] at e3
      have hsat : satAssignOnInput z = false := by simp [satAssignOnInput, hup1, hup2]
      rw [hsat]
      have hcu3 : (rest₁.length + 10) ^ 3 ≤ S ^ 3 := Nat.pow_le_pow_left (by omega) 3
      refine ⟨_, _, ?_, execComp e1 (execComp e2 (execComp e3 (passJump_exec iRej1 _)))⟩
      unfold satAssignVerifierCost; omega
    · obtain ⟨t3, R3, ht3, ⟨M3, mid7, hmid7_len, hmid7_all, hy_le, rfl⟩, e3⟩ :=
        acrossFields2_irred_exec pre5 iUnp2
          (L := []) (R := encodeFields [rest₁] ++ blanks M2)
          (P := fun R' => ∃ M' mid7, mid7.length = 8 ∧ (∀ w ∈ mid7, w.length ≤ rest₁.length) ∧
            y.length ≤ rest₁.length ∧ R' = encodeFields (mid7 ++ [y]) ++ blanks M')
          (Bnd := 50000 * (rest₁.length + 10) ^ 3) (ei := 1)
          (fun hiU => by
            have hh := unpackSecondPairBlock_exec hiU rest₁ (SATUniversalSearch.leftStack pre5 []) M2
            simp only [hup2] at hh
            obtain ⟨tf, M', mid7, hlen, hall, hyl, htf, hef⟩ := hh
            exact ⟨tf, _, htf, ⟨M', mid7, hlen, hall, hyl, rfl⟩, hef⟩)
      have hcu3 : (rest₁.length + 10) ^ 3 ≤ S ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have ht3_b : t3 ≤ 55000 * S ^ 3 := by omega
      rw [exits2_one, entry_of_pos (by simp [Block.seq, copyFieldBlock_len_pos])] at e3
      have iC1 := iB2.seq_left (Or.inl Nat.zero_lt_two)
      have iC2 := iB2.seq_right.seq_left (Or.inl Nat.zero_lt_two)
      have iChk := iB2.seq_right.seq_right
      let ws14 : List Word := pre5 ++ (mid7 ++ [y])
      have hws14_len : ws14.length = 14 := by simp [ws14, pre5, hmid7_len]
      have hws14_fc : fieldsCost ws14 ≤ 15 * S := by
        have hfc := fieldsCost_le_mul (ws := ws14) (m := z.length) (by
          intro w hw
          simp only [ws14, pre5, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with (rfl | rfl | rfl | rfl | rfl) | hm | rfl
          · exact Nat.le_refl _
          · simp [haux_le]
          · exact har_le
          · exact haux_le
          · simp [haux_le]
          · exact Nat.le_trans (hmid7_all w hm) hrest1_le
          · exact Nat.le_trans hy_le hrest1_le)
        rw [hws14_len] at hfc; omega
      have he3_eq : encodeFields pre5 ++ (encodeFields (mid7 ++ [y]) ++ blanks M3) =
          encodeFields ([z, List.replicate aux.length true, aux ++ rest₁] ++
            (aux :: ([List.replicate aux.length true] ++ (mid7 ++ [y])))) ++ blanks M3 := by
        rw [← List.append_assoc, ← encodeFields_append_sym]; rfl
      rw [he3_eq] at e3
      obtain ⟨t4, M4, ht4, e4⟩ := copyFieldBlock_exec
        [z, List.replicate aux.length true, aux ++ rest₁]
        ([List.replicate aux.length true] ++ (mid7 ++ [y])) aux
        rfl (by simp [hmid7_len]) (by simp [hmid7_len]) iC1 [] M3
      have ht4_b : t4 ≤ 5000 * S ^ 3 := Nat.le_trans ht4 (cube_bound_copy hS10 (by
        have heq : [z, List.replicate aux.length true, aux ++ rest₁] ++
            (aux :: ([List.replicate aux.length true] ++ (mid7 ++ [y]))) = ws14 := by
          simp [ws14, pre5, List.append_assoc]
        rw [heq]; omega))
      rw [exits1_app, entry_of_pos (by simp [Block.seq, copyFieldBlock_len_pos])] at e4
      have he4_eq : ([z, List.replicate aux.length true, aux ++ rest₁] ++
            (aux :: ([List.replicate aux.length true] ++ (mid7 ++ [y])))) ++ [aux] =
          (pre5 ++ mid7) ++ (y :: [aux]) := by
        simp [pre5, List.append_assoc]
      rw [he4_eq] at e4
      obtain ⟨t5, M5, ht5, e5⟩ := copyFieldBlock_exec (pre5 ++ mid7) [aux] y
        (by simp [pre5, hmid7_len]) rfl (by simp [pre5, hmid7_len]) iC2 [] M4
      have ht5_b : t5 ≤ 5000 * S ^ 3 := Nat.le_trans ht5 (cube_bound_copy hS10 (by
        have heq : (pre5 ++ mid7) ++ (y :: [aux]) = ws14 ++ [aux] := by
          simp [ws14, List.append_assoc]
        rw [heq, fieldsCost_append]; simp only [fieldsCost]; omega))
      have he5_eq : encodeFields (((pre5 ++ mid7) ++ (y :: [aux])) ++ [y]) ++ blanks M5 =
          encodeFields ws14 ++ (encodeFields [aux, y] ++ blanks M5) := by
        rw [← List.append_assoc, ← encodeFields_append_sym]
        congr 1; congr 1
        simp [ws14, List.append_assoc]
      rw [he5_eq, exits1_app, entry_of_pos (acrossFields2_irred_len_pos _ _)] at e5
      have iChk' := installed_across2_congr hws14_len.symm iChk
      obtain ⟨t6, R6, ht6, _, e6⟩ := acrossFields2_irred_exec ws14 iChk'
        (L := []) (R := encodeFields [aux, y] ++ blanks M5)
        (P := fun _ => True) (Bnd := 50000 * (aux.length + y.length + 10) ^ 3)
        (ei := if isSatAssignment aux y then 1 else 0)
        (fun hiC => by
          obtain ⟨tf, RF, htf, hef⟩ :=
            checkSatAssignBlock_exec hiC aux y (SATUniversalSearch.leftStack ws14 []) M5
          exact ⟨tf, RF, htf, trivial, hef⟩)
      have ht6_b : t6 ≤ 450000 * S ^ 3 := by
        have h2S : aux.length + y.length + 10 ≤ 2 * S := by omega
        have hcu := Nat.pow_le_pow_left h2S 3
        rw [Nat.mul_pow] at hcu
        omega
      have hsat_eq : satAssignOnInput z = isSatAssignment aux y := by
        simp [satAssignOnInput, hup1, hup2]
      rw [hsat_eq]
      refine ⟨_, _, ?_,
        execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 e6))))⟩
      unfold satAssignVerifierCost; omega

attribute [irreducible] satAssignVerifierBlock

/-- Concrete fixed `BinaryMachine.Program` verifying SAT assignments on `verifInput F d y w`. -/
def satAssignVerifierBM : BinaryMachine.Program :=
  runBoolBlock satAssignVerifierBlock

/-- Exact total cubic-time evaluation theorem for `satAssignVerifierBM` on any input word `z`. -/
theorem satAssignVerifierBM_eval (z : Word) :
    BinaryMachine.evaluate satAssignVerifierBM z
      (1 + (satAssignVerifierCost * (z.length + 10) ^ 3 + 1)) =
      some (satAssignOnInput z) := by
  exact runBoolBlock_eval satAssignVerifierBlock_len_pos (fun hi => by
    obtain ⟨tf, RF, htf, hex⟩ := satAssignVerifierBlock_exec hi z 0
    exact ⟨tf, ([], none, RF), htf, hex⟩)

/-- Soundness of `satAssignVerifierBM` at ANY step budget `t`: accepting `verifInput F d y w`
forces `isSatAssignment F y = true`, independent of `t`, `d`, and `w`. -/
theorem satAssignVerifierBM_accept_sound {F d y w : Word} {t : Nat}
    (h : runBMAccept satAssignVerifierBM (verifInput F d y w) t = true) :
    isSatAssignment F y = true := by
  have hev := (runBMAccept_eq_evaluate_iff _ _ _).mp h
  have htot := satAssignVerifierBM_eval (verifInput F d y w)
  have heq := evaluate_eq_of_some hev htot
  rw [satAssignOnInput_verifInput] at heq
  exact heq.symm

private theorem log2_cubic_const_bound (C0 m t0 : Nat)
    (ht : t0 ≤ C0 * m ^ 3) (hC : C0 + 1 < 2 ^ 31) :
    Nat.log2 (t0 + 1) ≤ 3 * Nat.log2 m + 36 := by
  have hm := log2_mono (Nat.add_le_add_right ht 1)
  have hl := log2_mul_pow_add_one_le C0 m 3
  have hc : Nat.log2 (C0 + 1) ≤ 30 := log2_le_of_lt_two_pow (C0 + 1) 30 hC
  omega

/-- Constant additive overhead in `unique_sat_witness_tiny_cond_nkt` (independent of `F` and `w*`). -/
def satNKtConst : Nat :=
  (encodeBM satAssignVerifierBM).length + 40

/-- **Unconditional Logarithmic `bmCondNKt` for Uniquely Satisfiable SAT Instances
(`unique_sat_witness_tiny_cond_nkt`):**
for every uniquely satisfiable encoded SAT formula `(F, w*)`, BOTH the raw single-machine bound
`RawBMNKtBound F w* (satNKtConst + 3 * Nat.log2 (F.length + 2))` AND the universal-machine bound
`HasCondBMNKtBound F w* (satNKtConst + 4 + 3 * Nat.log2 (F.length + 2))` hold unconditionally,
witnessed by the fixed physical `BinaryMachine.Program` `satAssignVerifierBM`. -/
theorem unique_sat_witness_tiny_cond_nkt {F wStar : Word}
    (huniq : UniqueSATWordWitness F wStar) :
    RawBMNKtBound F wStar (satNKtConst + 3 * Nat.log2 (F.length + 2)) ∧
    HasCondBMNKtBound F wStar (satNKtConst + 4 + 3 * Nat.log2 (F.length + 2)) := by
  obtain ⟨hsat, _, hw_le⟩ := uniqueSATWordWitness_props huniq
  let z0 := verifInput F [] wStar []
  let t0 := 1 + (satAssignVerifierCost * (z0.length + 10) ^ 3 + 1)
  have hz0_len : z0.length + 10 ≤ 10 * (F.length + 2) := by
    simp only [z0, verifInput_length, List.length_nil]
    omega
  have ht0_le : t0 ≤ (satAssignVerifierCost * 1000 + 2) * (F.length + 2) ^ 3 := by
    have hcu : (z0.length + 10) ^ 3 ≤ (10 * (F.length + 2)) ^ 3 := Nat.pow_le_pow_left hz0_len 3
    rw [Nat.mul_pow, show (10 ^ 3 : Nat) = 1000 by decide] at hcu
    have h1 : 1 ≤ (F.length + 2) ^ 3 := Nat.one_le_pow 3 _ (by omega)
    have hmul := Nat.mul_le_mul_left satAssignVerifierCost hcu
    rw [← Nat.mul_assoc] at hmul
    dsimp only [t0]
    rw [Nat.add_mul]
    omega
  have hlog_t0 : Nat.log2 (t0 + 1) ≤ 3 * Nat.log2 (F.length + 2) + 36 :=
    log2_cubic_const_bound (satAssignVerifierCost * 1000 + 2) (F.length + 2) t0 ht0_le
      (by unfold satAssignVerifierCost; omega)
  have hspec : ∀ y : Word,
      (∃ w : Word, w.length ≤ t0 ∧ runBMAccept satAssignVerifierBM (verifInput F [] y w) t0 = true) ↔
        y = wStar := by
    intro y
    constructor
    · rintro ⟨w, _, hacc⟩
      exact (huniq y).mp (satAssignVerifierBM_accept_sound hacc)
    · rintro rfl
      refine ⟨[], Nat.zero_le t0, ?_⟩
      rw [runBMAccept_eq_evaluate_iff]
      simpa only [z0, t0, satAssignOnInput_verifInput, hsat] using satAssignVerifierBM_eval z0
  have hraw : RawBMNKtBound F wStar (satNKtConst + 3 * Nat.log2 (F.length + 2)) := by
    refine ⟨satAssignVerifierBM, [], t0, ?_, hspec⟩
    unfold satNKtConst
    simp only [List.length_nil, Nat.add_zero]
    omega
  have huniv : HasCondBMNKtBound F wStar (satNKtConst + 4 + 3 * Nat.log2 (F.length + 2)) :=
    hasCondBMNKtBound_mono (by unfold satNKtConst; omega)
      (rawBM_nil_verifier_to_hasCondBMNKt hspec)
  exact ⟨hraw, huniv⟩

/-! ## Section 7: Universal Witness Search and `bmKt` vs. `bmNKt` Symmetry-of-Information Collapse -/

/-- Candidate evaluation of a single binary program string `u` on formula `F` at budget `B`:
decodes `u` as a universal `BinaryMachine` program, runs it for `maxTimeForBudget B u.length`
steps, and returns the produced word iff it is a valid satisfying assignment of `F`. -/
def tryBMKtWitnessCandidate (B : Nat) (F u : Word) : Option Word :=
  if u.length < 7 then none
  else match decodeUnivProg u with
  | none => none
  | some p =>
      match univRun p F (maxTimeForBudget B u.length) with
      | none => none
      | some w => if isSatAssignment F w then some w else none

/-- Explicit constructive universal SAT witness finder searching all universal `BinaryMachine`
descriptions of budget `≤ B`. -/
def bmKtWitnessSearch (B : Nat) (F : Word) : Option Word :=
  (allWordsUpTo B).findSome? (tryBMKtWitnessCandidate B F)

/-- Choice-free assignment soundness of `bmKtWitnessSearch`: any returned word `w` satisfies
`isSatAssignment F w = true`. -/
theorem bmKtWitnessSearch_isSat {B : Nat} {F w : Word}
    (h : bmKtWitnessSearch B F = some w) :
    isSatAssignment F w = true := by
  obtain ⟨u, _, hu⟩ := mem_of_findSome?_eq_some h
  unfold tryBMKtWitnessCandidate at hu
  split at hu
  · cases hu
  · cases hd : decodeUnivProg u with
    | none => rw [hd] at hu; cases hu
    | some p =>
        rw [hd] at hu; dsimp only at hu
        cases hr : univRun p F (maxTimeForBudget B u.length) with
        | none => rw [hr] at hu; cases hu
        | some w' =>
            rw [hr] at hu; dsimp only at hu
            cases hsat : isSatAssignment F w' with
            | false =>
                simp only [hsat, Bool.false_eq_true, ↓reduceIte] at hu
                cases hu
            | true =>
                simp only [hsat, ↓reduceIte, Option.some.injEq] at hu
                subst hu
                exact hsat

/-- Soundness of `bmKtWitnessSearch`: any returned word `w` is a genuine satisfying assignment
of `F` (certifying `satWord F = true`). -/
theorem bmKtWitnessSearch_sound {B : Nat} {F w : Word}
    (h : bmKtWitnessSearch B F = some w) :
    isSatAssignment F w = true ∧ SATCertificate.satWord F = true :=
  have hsat := bmKtWitnessSearch_isSat h
  ⟨hsat, satWord_eq_true_of_isSatAssignment hsat⟩

/-- Completeness of `bmKtWitnessSearch`: whenever `F` admits a satisfying assignment `w*` with
`HasCondBMKtBound F w* B`, `bmKtWitnessSearch B F` succeeds and returns a satisfying assignment
(and returns `some w*` verbatim when `F` is uniquely satisfiable). -/
theorem bmKtWitnessSearch_complete {B : Nat} {F wStar : Word}
    (hsat : isSatAssignment F wStar = true)
    (hkt : HasCondBMKtBound F wStar B) :
    ∃ w : Word, bmKtWitnessSearch B F = some w ∧ isSatAssignment F w = true := by
  rcases hkt with ⟨p, t, hc, hr⟩
  let u := encodeUnivProg p
  have hu_mem : u ∈ allWordsUpTo B := (mem_allWordsUpTo_iff B u).mpr (by dsimp only [u]; omega)
  have hu_ge7 : 7 ≤ u.length := encodeUnivProg_length_ge_seven p
  have hnot_lt7 : ¬ u.length < 7 := by omega
  have htry : tryBMKtWitnessCandidate B F u = some wStar := by
    unfold tryBMKtWitnessCandidate
    simp only [hnot_lt7, ↓reduceIte, u, decodeUnivProg_encodeUnivProg,
      univRun_mono (le_maxTimeForBudget hc) hr, hsat]
  have hne : bmKtWitnessSearch B F ≠ none := by
    intro hnone
    have hfail := List.findSome?_eq_none_iff.mp hnone u hu_mem
    rw [htry] at hfail
    cases hfail
  cases hres : bmKtWitnessSearch B F with
  | none => exact absurd hres hne
  | some w => exact ⟨w, rfl, bmKtWitnessSearch_isSat hres⟩

/-- On a uniquely satisfiable formula `(F, w*)`, `bmKtWitnessSearch B F` recovers `w*` itself. -/
theorem bmKtWitnessSearch_unique_complete {B : Nat} {F wStar : Word}
    (huniq : UniqueSATWordWitness F wStar)
    (hkt : HasCondBMKtBound F wStar B) :
    bmKtWitnessSearch B F = some wStar := by
  obtain ⟨w, hfind, hsat⟩ := bmKtWitnessSearch_complete ((huniq wStar).mpr rfl) hkt
  rw [(huniq w).mp hsat] at hfind
  exact hfind

/-- Total step-budget work charged across all candidate descriptions of length `≤ B`:
for each `u` of length `L ≤ B`, simulation uses `maxTimeForBudget B L + 1 = 2 ^ (B - L + 1)`
steps plus `F.length + 1` verification overhead. -/
def bmKtSearchWork (B : Nat) (F : Word) : Nat :=
  ((allWordsUpTo B).map (fun u => maxTimeForBudget B u.length + F.length + 2)).sum

private theorem sum_map_const_wordsOfLen (k v : Nat) :
    ((PNP.ConstructiveKarpLipton.wordsOfLen k).map (fun _ => v)).sum = 2 ^ k * v := by
  have hlen : (PNP.ConstructiveKarpLipton.wordsOfLen k).length = 2 ^ k :=
    PNP.ConstructiveKarpLipton.wordsOfLen_length k
  have hconst : ∀ (l : List Word), (l.map (fun _ => v)).sum = l.length * v := by
    intro l
    induction l with
    | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_mul]
    | cons _ tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
        omega
  rw [hconst, hlen]

private theorem sum_map_allWordsUpTo_bound (B : Nat) (F : Word) :
    ∀ k ≤ B,
      ((allWordsUpTo k).map (fun u => maxTimeForBudget B u.length + F.length + 2)).sum ≤
        (k + 1) * 2 ^ (B + 1) + 2 ^ (k + 1) * (F.length + 2) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp only [allWordsUpTo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, List.length_nil, maxTimeForBudget, Nat.sub_zero, Nat.one_mul]
      have hpos : 1 ≤ 2 ^ (B + 1) := Nat.one_le_two_pow
      omega
  | succ k ih =>
      intro hk
      simp only [allWordsUpTo, List.map_append, List.sum_append]
      have hprev := ih (by omega)
      have hcur : ((PNP.ConstructiveKarpLipton.wordsOfLen (k + 1)).map
          (fun u => maxTimeForBudget B u.length + F.length + 2)).sum =
          2 ^ (k + 1) * (maxTimeForBudget B (k + 1) + F.length + 2) := by
        have hmap : (PNP.ConstructiveKarpLipton.wordsOfLen (k + 1)).map
            (fun u => maxTimeForBudget B u.length + F.length + 2) =
            (PNP.ConstructiveKarpLipton.wordsOfLen (k + 1)).map
              (fun _ => maxTimeForBudget B (k + 1) + F.length + 2) := by
          apply List.map_congr_left
          intro u hu
          rw [(PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff (k + 1) u).mp hu]
        rw [hmap, sum_map_const_wordsOfLen]
      rw [hcur]
      have hpow_mul : 2 ^ (k + 1) * maxTimeForBudget B (k + 1) ≤ 2 ^ (B + 1) := by
        unfold maxTimeForBudget
        have hsub : (k + 1) + (B - (k + 1) + 1) = B + 1 := by omega
        calc 2 ^ (k + 1) * (2 ^ (B - (k + 1) + 1) - 1)
            ≤ 2 ^ (k + 1) * 2 ^ (B - (k + 1) + 1) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ = 2 ^ ((k + 1) + (B - (k + 1) + 1)) := (Nat.pow_add 2 _ _).symm
          _ = 2 ^ (B + 1) := by rw [hsub]
      have hpow_succ : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
        rw [Nat.pow_succ]; omega
      have hdist1 : 2 ^ (k + 1) * (maxTimeForBudget B (k + 1) + F.length + 2) =
          2 ^ (k + 1) * maxTimeForBudget B (k + 1) + 2 ^ (k + 1) * (F.length + 2) := by
        rw [Nat.add_assoc, Nat.mul_add]
      have hdist2 : (k + 1 + 1) * 2 ^ (B + 1) = (k + 1) * 2 ^ (B + 1) + 2 ^ (B + 1) := by
        rw [Nat.succ_mul]
      have hdist3 : 2 ^ (k + 1 + 1) * (F.length + 2) =
          2 ^ (k + 1) * (F.length + 2) + 2 ^ (k + 1) * (F.length + 2) := by
        rw [hpow_succ, Nat.add_mul]
      omega

/-- Exact work bound on `bmKtWitnessSearch`: total search work across all descriptions of budget
`≤ B` is bounded by `2 ^ (B + 1) * (B + |F| + 3)`. -/
theorem bmKtSearchWork_le (B : Nat) (F : Word) :
    bmKtSearchWork B F ≤ 2 ^ (B + 1) * (B + F.length + 3) := by
  unfold bmKtSearchWork
  have h := sum_map_allWordsUpTo_bound B F B (Nat.le_refl B)
  have hdist : 2 ^ (B + 1) * (B + F.length + 3) =
      (B + 1) * 2 ^ (B + 1) + 2 ^ (B + 1) * (F.length + 2) := by
    rw [show B + F.length + 3 = (B + 1) + (F.length + 2) by omega, Nat.mul_add,
      Nat.mul_comm (2 ^ (B + 1)) (B + 1)]
  omega

/-- Polynomial-time work bound when `B = C * Nat.log2 (|F| + 2) + D`:
`bmKtSearchWork B F ≤ 2 ^ (D + 1) * (|F| + 2) ^ C * (C * Nat.log2 (|F| + 2) + D + |F| + 3)`. -/
theorem bmKtSearchWork_poly_of_log (C D : Nat) (F : Word) :
    let B := C * Nat.log2 (F.length + 2) + D
    bmKtSearchWork B F ≤
      2 ^ (D + 1) * (F.length + 2) ^ C * (B + F.length + 3) := by
  dsimp only
  let B := C * Nat.log2 (F.length + 2) + D
  have hw := bmKtSearchWork_le B F
  have hpow : 2 ^ (B + 1) ≤ 2 ^ (D + 1) * (F.length + 2) ^ C := by
    have hsplit : 2 ^ (B + 1) = 2 ^ (D + 1) * 2 ^ (C * Nat.log2 (F.length + 2)) := by
      rw [show B + 1 = (D + 1) + C * Nat.log2 (F.length + 2) by dsimp only [B]; omega, Nat.pow_add]
    rw [hsplit]
    exact Nat.mul_le_mul_left _ (two_pow_mul_log2_le (by omega) C)
  exact Nat.le_trans hw (Nat.mul_le_mul_right _ hpow)

/-- Deterministic universal-machine Symmetry-of-Information predicate at `(x, y)` with slack `Δ`. -/
def DetBMKtSoIAt (x y : Word) (Δ : Nat) : Prop :=
  ∀ B₀ : Nat, HasBMKtBound (pairWord x y) B₀ →
    ∃ B₁ B₂ : Nat, B₁ + B₂ ≤ B₀ + Δ ∧ HasBMKtBound x B₁ ∧ HasCondBMKtBound x y B₂

/-- Global `bmCondNKt → bmCondKt` compression hypothesis with slack `Δ : Nat → Nat` over uniquely
satisfiable SAT instances. -/
def UniqueSATNKtToKtCompression (Δ : Nat → Nat) : Prop :=
  ∀ (F wStar : Word) (B : Nat),
    UniqueSATWordWitness F wStar →
    HasCondBMNKtBound F wStar B →
    HasCondBMKtBound F wStar (B + Δ F.length)

/-- **Symmetry-of-Information Witness Compression (`det_bmKt_soi_compresses_cond_kt`):**
if `DetBMKtSoIAt x y Δ` holds on `(x, y)` with `HasBMKtBound (pairWord x y) B_joint` and
`¬ HasBMKtBound x B_x`, then `HasCondBMKtBound x y ((B_joint + Δ) - (B_x + 1))`. -/
theorem det_bmKt_soi_compresses_cond_kt {x y : Word} {B_joint B_x Δ : Nat}
    (hJoint : HasBMKtBound (pairWord x y) B_joint)
    (hx : ¬ HasBMKtBound x B_x)
    (hSoI : DetBMKtSoIAt x y Δ) :
    HasCondBMKtBound x y ((B_joint + Δ) - (B_x + 1)) := by
  obtain ⟨B₁, B₂, hsum, hBx, hBy⟩ := hSoI B_joint hJoint
  have hlt : B_x + 1 ≤ B₁ := by
    rcases Nat.lt_or_ge B_x B₁ with h | h
    · omega
    · exact False.elim (hx (hasBMKtBound_mono h hBx))
  exact hasCondBMKtBound_mono (by omega) hBy

/-- **Universal-Machine `bmKt` vs. `bmNKt` Symmetry-of-Information Collapse
(`nkt_symmetry_of_information_collapses_unique_witness_search`):**
establishes the grounded universal-`BinaryMachine` meta-complexity asymmetry on `SAT`:
1. **Polynomial-Time Collapse from Logarithmic `bmCondKt`:**
   If every uniquely satisfiable SAT instance `(F, w*)` has `HasCondBMKtBound F w* (C * log2(|F| + 2) + D)`,
   then `bmKtWitnessSearch` recovers `w*` on every such instance in explicit polynomial work
   `≤ 2 ^ (D + 1) * (|F| + 2) ^ C * (C * log2(|F| + 2) + D + |F| + 3)`.
2. **Quasipolynomial-Time Collapse from Polylogarithmic `bmCondKt`:**
   If every uniquely satisfiable SAT instance `(F, w*)` has `HasCondBMKtBound F w* (C * (log2(|F| + 2))^d + D)`,
   then `bmKtWitnessSearch` recovers `w*` in explicit quasipolynomial work
   `≤ 2 ^ (C * (log2(|F| + 2))^d + D + 1) * (C * (log2(|F| + 2))^d + D + |F| + 3)`.
3. **Collapse from `UniqueSATNKtToKtCompression` (`bmCondNKt → bmCondKt`):**
   Because `unique_sat_witness_tiny_cond_nkt` unconditionally puts `bmCondNKt(w* | F)` inside
   `satNKtConst + 4 + 3 * Nat.log2 (|F| + 2)`, any logarithmic slack compression
   `UniqueSATNKtToKtCompression (fun m => C * Nat.log2 (m + 2) + D)` collapses unique-SAT witness
   search into explicit polynomial time `O(|F|^(C + 4))`.
4. **Pointwise Pair-SoI Witness-Search Collapse:**
   For any uniquely satisfiable `(F, w*)` satisfying `HasBMKtBound (pairWord F w*) B_joint`,
   `¬ HasBMKtBound F B_F`, and `DetBMKtSoIAt F w* Δ`, `bmKtWitnessSearch` recovers `w*` within
   budget `B := (B_joint + Δ) - (B_F + 1)` and work `≤ 2 ^ (B + 1) * (B + |F| + 3)`. -/
theorem nkt_symmetry_of_information_collapses_unique_witness_search :
    (∀ (C D : Nat),
      (∀ F wStar : Word, UniqueSATWordWitness F wStar →
        HasCondBMKtBound F wStar (C * Nat.log2 (F.length + 2) + D)) →
      ∀ F wStar : Word, UniqueSATWordWitness F wStar →
        let B := C * Nat.log2 (F.length + 2) + D
        bmKtWitnessSearch B F = some wStar ∧
        bmKtSearchWork B F ≤ 2 ^ (D + 1) * (F.length + 2) ^ C * (B + F.length + 3)) ∧
    (∀ (C d D : Nat),
      (∀ F wStar : Word, UniqueSATWordWitness F wStar →
        HasCondBMKtBound F wStar (C * (Nat.log2 (F.length + 2)) ^ d + D)) →
      ∀ F wStar : Word, UniqueSATWordWitness F wStar →
        let B := C * (Nat.log2 (F.length + 2)) ^ d + D
        bmKtWitnessSearch B F = some wStar ∧
        bmKtSearchWork B F ≤ 2 ^ (B + 1) * (B + F.length + 3)) ∧
    (∀ (C D : Nat),
      UniqueSATNKtToKtCompression (fun m => C * Nat.log2 (m + 2) + D) →
      ∀ F wStar : Word, UniqueSATWordWitness F wStar →
        let B := (C + 3) * Nat.log2 (F.length + 2) + (satNKtConst + 4 + D)
        bmKtWitnessSearch B F = some wStar ∧
        bmKtSearchWork B F ≤
          2 ^ (satNKtConst + 4 + D + 1) * (F.length + 2) ^ (C + 3) * (B + F.length + 3)) ∧
    (∀ (F wStar : Word) (B_joint B_F Δ : Nat),
      UniqueSATWordWitness F wStar →
      HasBMKtBound (pairWord F wStar) B_joint →
      ¬ HasBMKtBound F B_F →
      DetBMKtSoIAt F wStar Δ →
      let B := (B_joint + Δ) - (B_F + 1)
      bmKtWitnessSearch B F = some wStar ∧
      bmKtSearchWork B F ≤ 2 ^ (B + 1) * (B + F.length + 3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C D hKt F wStar huniq
    exact ⟨bmKtWitnessSearch_unique_complete huniq (hKt F wStar huniq),
      bmKtSearchWork_poly_of_log C D F⟩
  · intro C d D hKt F wStar huniq
    exact ⟨bmKtWitnessSearch_unique_complete huniq (hKt F wStar huniq),
      bmKtSearchWork_le _ F⟩
  · intro C D hComp F wStar huniq
    have hnkt := (unique_sat_witness_tiny_cond_nkt huniq).2
    have hkt0 := hComp F wStar _ huniq hnkt
    have hkt : HasCondBMKtBound F wStar
        ((C + 3) * Nat.log2 (F.length + 2) + (satNKtConst + 4 + D)) := by
      refine hasCondBMKtBound_mono ?_ hkt0
      dsimp only
      rw [Nat.add_mul]
      omega
    exact ⟨bmKtWitnessSearch_unique_complete huniq hkt,
      bmKtSearchWork_poly_of_log (C + 3) (satNKtConst + 4 + D) F⟩
  · intro F wStar B_joint B_F Δ huniq hJoint hNotF hSoI
    have hkt := det_bmKt_soi_compresses_cond_kt hJoint hNotF hSoI
    exact ⟨bmKtWitnessSearch_unique_complete huniq hkt, bmKtSearchWork_le _ F⟩

/-- **Unified Universal-Machine `bmKt` / `bmNKt` Meta-Complexity Synthesis:**
packages all core machine-grounded theorems in one choice-free (`[propext, Quot.sound]`) bundle:
1. Canonical round-trip `BinaryMachine.Program` codec (`decodeBM (encodeBM M) = some M`),
2. Logarithmic generator bound (`bm_generator_logarithmic_kt_bound`),
3. Choice-free counting incompressibility for both `bmKt` and `bmNKt`,
4. Deterministic pair subadditivity (`bmKt_pair_subadditive`) and `bmKt → bmNKt` embedding,
5. Grounded `InBM_NP satWord` and unconditional `O(log |F|)` conditional `bmNKt` for uniquely
   satisfiable SAT witnesses (`unique_sat_witness_tiny_cond_nkt`),
6. Polynomial-time unique-SAT witness-search collapse from logarithmic `bmCondKt`. -/
theorem universal_machine_nkt_asymmetry_synthesis :
    (∀ M : BinaryMachine.Program, decodeBM (encodeBM M) = some M) ∧
    (∀ (G : BinaryMachine.Program) (c k : Nat) (s y : Word),
      runBMOutput G s (c * (s.length + 2) ^ k) = some y →
      HasBMKtBound y
        (s.length + (encodeBM G).length + (k + 2) * Nat.log2 (s.length + 2) +
          Nat.log2 (c + 1) + k + 6)) ∧
    (∀ n : Nat, 1 ≤ n →
      (firstBMKtIncompressibleWord n).length = n ∧
      ¬ HasBMKtBound (firstBMKtIncompressibleWord n) (n - 1)) ∧
    (∀ (aux : Word) (n : Nat), 1 ≤ n →
      (firstBMNKtIncompressibleWord aux n).length = n ∧
      ¬ HasCondBMNKtBound aux (firstBMNKtIncompressibleWord aux n) (n - 1)) ∧
    (∀ (x y : Word) (B₁ B₂ : Nat),
      HasBMKtBound x B₁ → HasCondBMKtBound x y B₂ →
      HasBMKtBound (pairWord x y) (B₁ + B₂ + Nat.log2 (B₁ + B₂ + 1) + 7)) ∧
    (∀ (aux x : Word) (B : Nat),
      HasCondBMKtBound aux x B → HasCondBMNKtBound aux x (B + 1)) ∧
    InBM_NP SATCertificate.satWord ∧
    (∀ (F wStar : Word), UniqueSATWordWitness F wStar →
      HasCondBMNKtBound F wStar (satNKtConst + 4 + 3 * Nat.log2 (F.length + 2))) ∧
    (∀ (C D : Nat),
      UniqueSATNKtToKtCompression (fun m => C * Nat.log2 (m + 2) + D) →
      ∀ F wStar : Word, UniqueSATWordWitness F wStar →
        let B := (C + 3) * Nat.log2 (F.length + 2) + (satNKtConst + 4 + D)
        bmKtWitnessSearch B F = some wStar ∧
        bmKtSearchWork B F ≤
          2 ^ (satNKtConst + 4 + D + 1) * (F.length + 2) ^ (C + 3) * (B + F.length + 3)) :=
  ⟨decodeBM_encodeBM,
    bm_generator_logarithmic_kt_bound,
    fun _ hn => exists_bmKt_incompressible_word hn,
    fun aux _ hn => exists_bmNKt_incompressible_word aux hn,
    fun _ _ _ _ hx hy => bmKt_pair_subadditive hx hy,
    fun _ _ _ h => hasCondBMKtBound_imp_hasCondBMNKtBound h,
    inBM_NP_satWord,
    fun _ _ h => (unique_sat_witness_tiny_cond_nkt h).2,
    nkt_symmetry_of_information_collapses_unique_witness_search.2.2.1⟩

end PNP.UniversalMachineNKt
