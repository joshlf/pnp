/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import PNP.Pratt75SuccinctPrimeTreeCore

/-!
# `PRIMES ∈ NP ∩ coNP`, Binary Certificate Codec, Pocklington Partial Certificates, and Sharpness (Pratt 1975, Core III)

This module establishes the flagship complexity theorems and concrete sharpness witnesses for
Vaughan R. Pratt, *"Every Prime Has a Succinct Certificate"*, *SIAM Journal on Computing*
4(3):214–220 (1975), `doi:10.1137/0204018`.

## Contents

1. **Prefix-Free Binary Bitstring Codec (`encodePrattCert` / `decodePrattCert`)**:
   - Self-delimiting binary serialization of any `PrattCert` into `List Bool` with exact
     left-inverse decoder `decodePrattCert (encodePrattCert c) = some c` and bit-length
     `(encodePrattCert c).length ≤ 3 * bitLen c ≤ 54 * (Nat.log 2 p + 1) ^ 2`.
2. **Flagship Complexity Theorems (`PRIMES ∈ NP` and `PRIMES ∈ NP ∩ coNP`)**:
   - `pratt75_primes_in_np`: `PRIMES` admits a polynomial-size succinct witness scheme
     (`bitLen ≤ 18 * (log₂ p + 1)²`, bitstring length `≤ 54 * (log₂ p + 1)²`, verification
     bit-ops `≤ 14 * (log₂ p + 2)⁴`).
   - `pratt75_composites_in_np`: `COMPOSITES` admits a linear-size factorization witness
     scheme (`≤ 6 * (log₂ n + 1)` bits, `(log₂ n + 2)²` verification bit-ops).
   - `pratt75_primes_in_np_inter_conp`: `PRIMES ∈ NP ∩ coNP`.
   - `pratt75_np_complete_primes_implies_np_eq_conp`: if `PRIMES` were `NP`-complete under
     polynomial-time many-one reductions, then `NP = coNP`.
3. **Pocklington Partial-Factorization Extension (`pratt75_pocklington_partial_cert`)**:
   - Computable verifier `verifyPocklingtonCert` requiring only a prime factorization of
     `F ∣ (p - 1)` with `p ≤ F²`, proved sound (`verifyPocklingtonCert_sound`) and exercised on
     `p = 211` with unfactored cofactor `R = 14`.
4. **Concrete Verified Trees & Carmichael-Number Sharpness Counterexample (`561`)**:
   - Kernel-verified `PrattCert` trees for `2, 3, 5, 7, 11, 13, 17, 29, 97, 257, 65537`
     (with Fermat prime `65537 = 2¹⁶ + 1` certified in just 2 tree nodes).
   - Carmichael number `561 = 3 · 11 · 17`: passes `a^560 ≡ 1 [MOD 561]` for every coprime
     `a`, yet fails the Lucas `q = 7` divisor check (`a^80 ≡ 1 [MOD 561]`) for every coprime
     `a`, and is rejected by `verifyPrattCert` for every candidate certificate.
-/

namespace PNP.Pratt75

/-! ## Section 1: Self-Delimiting Binary Bitstring Codec for `PrattCert` -/

/-- Least-significant-bit-first binary encoding of a natural number (`0 ↦ []`). -/
def natToBin (n : ℕ) : List Bool :=
  if n = 0 then
    []
  else
    decide (n % 2 = 1) :: natToBin (n / 2)

/-- Inverse of `natToBin`: evaluates an LSB-first bitstring as a natural number. -/
def binToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * binToNat bs

/-- `binToNat` is a left inverse to `natToBin`. -/
theorem binToNat_natToBin (n : ℕ) : binToNat (natToBin n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold natToBin
    split_ifs with hn0
    · subst hn0; rfl
    · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide)
      simp only [binToNat, ih (n / 2) hlt]
      by_cases hpar : n % 2 = 1 <;> simp [hpar] <;> omega

/-- The bit-length of `natToBin n` is at most `natBitLen n = Nat.log 2 n + 1`. -/
theorem natToBin_length_le (n : ℕ) : (natToBin n).length ≤ natBitLen n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold natToBin
    split_ifs with hn0
    · simp [natBitLen]
    · by_cases hn1 : n = 1
      · subst hn1; simp [natToBin, natBitLen]
      · have hge2 : 2 ≤ n := by omega
        have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        have hih := ih (n / 2) hlt
        have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 :=
          Nat.log_of_one_lt_of_le (by decide) hge2
        simp only [List.length_cons, natBitLen] at hih ⊢
        omega

/-- Prefix-free unary-length-delimited binary encoding of a natural number. -/
def encodeNat (n : ℕ) : List Bool :=
  let bits := natToBin n
  List.replicate bits.length true ++ [false] ++ bits

/-- Length bound for `encodeNat n`: at most `3 * natBitLen n` bits. -/
theorem encodeNat_length_le (n : ℕ) : (encodeNat n).length ≤ 3 * natBitLen n := by
  have h1 := natToBin_length_le n
  have h2 : 1 ≤ natBitLen n := by simp [natBitLen]
  simp only [encodeNat, List.length_append, List.length_replicate, List.length_singleton]
  omega

/-- Auxiliary prefix parser consuming leading `true` bits up to the delimiting `false`. -/
def parseUnaryPrefix : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
    match parseUnaryPrefix rest with
    | none => none
    | some (k, tail) => some (k + 1, tail)

/-- `parseUnaryPrefix` recovers `k` and `tail` from `replicate k true ++ false :: tail`. -/
theorem parseUnaryPrefix_spec (k : ℕ) (tail : List Bool) :
    parseUnaryPrefix (List.replicate k true ++ false :: tail) = some (k, tail) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, parseUnaryPrefix, ih]

/-- Prefix-free decoder for `encodeNat`. -/
def decodeNatPrefix (bs : List Bool) : Option (ℕ × List Bool) :=
  match parseUnaryPrefix bs with
  | none => none
  | some (k, rest) =>
    if k ≤ rest.length then
      some (binToNat (rest.take k), rest.drop k)
    else
      none

/-- Exact prefix round-trip for `encodeNat` and `decodeNatPrefix`. -/
theorem decodeNatPrefix_encodeNat (n : ℕ) (rest : List Bool) :
    decodeNatPrefix (encodeNat n ++ rest) = some (n, rest) := by
  unfold decodeNatPrefix encodeNat
  have hassoc :
      (List.replicate (natToBin n).length true ++ [false] ++ natToBin n) ++ rest =
      List.replicate (natToBin n).length true ++ false :: (natToBin n ++ rest) := by
    simp [List.append_assoc]
  rw [hassoc, parseUnaryPrefix_spec]
  simp [binToNat_natToBin]

mutual
  /-- Prefix-free binary serialization of a `PrattCert` tree into `List Bool`. -/
  def encodePrattCert : PrattCert → List Bool
    | .certTwo => [false]
    | .certNode p a factors =>
      [true] ++ encodeNat p ++ encodeNat a ++ encodePrattFactors factors

  /-- Prefix-free binary serialization of a factor list using 1-bit cons/nil tags. -/
  def encodePrattFactors : List (PrattCert × ℕ) → List Bool
    | [] => [false]
    | (c, e) :: rest => [true] ++ encodePrattCert c ++ encodeNat e ++ encodePrattFactors rest
end

-- Fuel-bounded prefix decoder for `encodePrattCert` and `encodePrattFactors`.
mutual
  /-- Decodes one `PrattCert` from the front of `bs`, bounded by `fuel`. -/
  def decodePrattCertFuel : ℕ → List Bool → Option (PrattCert × List Bool)
    | 0, _ => none
    | _ + 1, [] => none
    | _ + 1, false :: rest => some (.certTwo, rest)
    | f + 1, true :: rest =>
      match decodeNatPrefix rest with
      | none => none
      | some (p, rest1) =>
        match decodeNatPrefix rest1 with
        | none => none
        | some (a, rest2) =>
          match decodePrattFactorsFuel f rest2 with
          | none => none
          | some (factors, rest3) => some (.certNode p a factors, rest3)

  /-- Decodes a 1-bit-tagged list of `(PrattCert, ℕ)` pairs from the front of `bs`. -/
  def decodePrattFactorsFuel : ℕ → List Bool → Option (List (PrattCert × ℕ) × List Bool)
    | 0, _ => none
    | _ + 1, [] => none
    | _ + 1, false :: rest => some ([], rest)
    | f + 1, true :: rest =>
      match decodePrattCertFuel f rest with
      | none => none
      | some (c, rest1) =>
        match decodeNatPrefix rest1 with
        | none => none
        | some (e, rest2) =>
          match decodePrattFactorsFuel f rest2 with
          | none => none
          | some (tail, rest3) => some ((c, e) :: tail, rest3)
end

/-- Total binary decoder for `PrattCert`, accepting exact full-word encodings with no
trailing garbage bits. -/
def decodePrattCert (bs : List Bool) : Option PrattCert :=
  match decodePrattCertFuel (bs.length + 1) bs with
  | some (c, []) => some c
  | _ => none

/-- Exact fuel-monotone prefix round-trip for `encodePrattCert` and `decodePrattCertFuel`. -/
theorem decodePrattCertFuel_encodePrattCert (c : PrattCert) :
    ∀ (rest : List Bool) (fuel : ℕ), (encodePrattCert c).length ≤ fuel →
      decodePrattCertFuel fuel (encodePrattCert c ++ rest) = some (c, rest) := by
  induction c using PrattCert.induction with
  | hTwo =>
    intro rest fuel hfuel
    cases fuel with
    | zero => simp [encodePrattCert] at hfuel
    | succ f => rfl
  | hNode p a factors ih =>
    intro rest fuel hfuel
    have hfac : ∀ (fs : List (PrattCert × ℕ)),
        (∀ x ∈ fs, ∀ (r : List Bool) (fl : ℕ), (encodePrattCert x.1).length ≤ fl →
          decodePrattCertFuel fl (encodePrattCert x.1 ++ r) = some (x.1, r)) →
        ∀ (r : List Bool) (fl : ℕ), (encodePrattFactors fs).length ≤ fl →
          decodePrattFactorsFuel fl (encodePrattFactors fs ++ r) = some (fs, r) := by
      intro fs hfs
      induction fs with
      | nil =>
        intro r fl hfl
        cases fl with
        | zero => simp [encodePrattFactors] at hfl
        | succ fl' => rfl
      | cons hd tl ihtl =>
        rcases hd with ⟨c', e'⟩
        intro r fl hfl
        cases fl with
        | zero => simp [encodePrattFactors] at hfl
        | succ fl' =>
          simp only [encodePrattFactors, List.length_append, List.length_singleton] at hfl
          have hfl_c : (encodePrattCert c').length ≤ fl' := by omega
          have hfl_tl : (encodePrattFactors tl).length ≤ fl' := by omega
          have hassoc :
              ([true] ++ encodePrattCert c' ++ encodeNat e' ++ encodePrattFactors tl) ++ r =
              true :: (encodePrattCert c' ++ (encodeNat e' ++ (encodePrattFactors tl ++ r))) := by
            simp [List.append_assoc]
          rw [encodePrattFactors, hassoc]
          simp only [decodePrattFactorsFuel]
          have hsub : decodePrattCertFuel fl'
              (encodePrattCert c' ++ (encodeNat e' ++ (encodePrattFactors tl ++ r))) =
              some (c', encodeNat e' ++ (encodePrattFactors tl ++ r)) :=
            hfs (c', e') (by simp) _ fl' hfl_c
          rw [hsub]
          dsimp only
          rw [decodeNatPrefix_encodeNat]
          dsimp only
          rw [ihtl (fun x hx => hfs x (by simp [hx])) r fl' hfl_tl]
    cases fuel with
    | zero => simp [encodePrattCert] at hfuel
    | succ f =>
      simp only [encodePrattCert, List.length_append, List.length_singleton] at hfuel
      have hf_fac : (encodePrattFactors factors).length ≤ f := by omega
      have hassoc :
          ([true] ++ encodeNat p ++ encodeNat a ++ encodePrattFactors factors) ++ rest =
          true :: (encodeNat p ++ (encodeNat a ++ (encodePrattFactors factors ++ rest))) := by
        simp [List.append_assoc]
      rw [encodePrattCert, hassoc]
      simp only [decodePrattCertFuel]
      rw [decodeNatPrefix_encodeNat]
      dsimp only
      rw [decodeNatPrefix_encodeNat]
      dsimp only
      rw [hfac factors ih rest f hf_fac]

/-- `decodePrattCert` is an exact left inverse to `encodePrattCert`. -/
theorem decodePrattCert_encodePrattCert (c : PrattCert) :
    decodePrattCert (encodePrattCert c) = some c := by
  unfold decodePrattCert
  have h := decodePrattCertFuel_encodePrattCert c [] ((encodePrattCert c).length + 1) (by omega)
  simp only [List.append_nil] at h
  rw [h]

/-- Unconditional bit-length bound: the concrete bitstring `encodePrattCert c` uses at most
`3 * bitLen c` bits. -/
theorem encodePrattCert_length_le (c : PrattCert) :
    (encodePrattCert c).length ≤ 3 * bitLen c := by
  induction c using PrattCert.induction with
  | hTwo =>
    simp [encodePrattCert, bitLen]
  | hNode p a factors ih =>
    have hfac : ∀ fs : List (PrattCert × ℕ),
        (∀ x ∈ fs, (encodePrattCert x.1).length ≤ 3 * bitLen x.1) →
        (encodePrattFactors fs).length ≤ 3 * bitLenFactors fs + 1 := by
      intro fs hfs
      induction fs with
      | nil => simp [encodePrattFactors, bitLenFactors]
      | cons hd tl ihtl =>
        rcases hd with ⟨c', e'⟩
        simp only [encodePrattFactors, bitLenFactors, List.length_append, List.length_singleton]
        have hc' : (encodePrattCert c').length ≤ 3 * bitLen c' := hfs (c', e') (by simp)
        have he' := encodeNat_length_le e'
        have htl := ihtl fun x hx => hfs x (by simp [hx])
        omega
    have hp := encodeNat_length_le p
    have ha := encodeNat_length_le a
    have hfl := hfac factors ih
    simp only [encodePrattCert, bitLen, List.length_append, List.length_singleton]
    omega

/-- Computable binary-word verifier for `PRIMES`: decodes a bitstring `w : List Bool` as a
`PrattCert`, checks that its target equals `n`, and verifies the certificate. -/
def verifyPrattWord (n : ℕ) (w : List Bool) : Bool :=
  match decodePrattCert w with
  | none => false
  | some c => (c.target == n) && verifyPrattCert c

/-- Soundness of the binary-word verifier `verifyPrattWord`. -/
theorem verifyPrattWord_sound (n : ℕ) (w : List Bool) (h : verifyPrattWord n w = true) :
    Nat.Prime n := by
  unfold verifyPrattWord at h
  cases hdec : decodePrattCert w with
  | none => simp [hdec] at h
  | some c =>
    simp only [hdec, Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.1]
    exact verifyPrattCert_sound c h.2

/-- Completeness and quadratic bit-length bound for `verifyPrattWord`. -/
theorem verifyPrattWord_complete {p : ℕ} (hp : Nat.Prime p) :
    ∃ w : List Bool,
      verifyPrattWord p w = true ∧ w.length ≤ 54 * (Nat.log 2 p + 1) ^ 2 := by
  obtain ⟨c, ht, hv, _, _, _, hb, _, _⟩ := exists_succinct_prattCert_of_prime hp
  refine ⟨encodePrattCert c, ?_, ?_⟩
  · simp [verifyPrattWord, decodePrattCert_encodePrattCert, ht, hv]
  · have hlen := encodePrattCert_length_le c
    omega

/-! ## Section 2: Flagship Complexity Theorems (`PRIMES ∈ NP` and `PRIMES ∈ NP ∩ coNP`) -/

/-- A polynomial-size, polynomial-bit-operation succinct verifier for a numerical decision
problem `P : ℕ → Prop` parameterized by binary input length `natBitLen n = ⌊log₂ n⌋ + 1`. -/
structure SuccinctVerifier (P : ℕ → Prop) where
  -- Type of certificates accepted by the verifier.
  Cert : Type
  -- Computable deterministic certificate-checking predicate.
  verify : ℕ → Cert → Bool
  -- Serialized bit-length of a certificate.
  certBitLen : Cert → ℕ
  -- Deterministic bit-operation cost of checking `(n, c)`.
  verifBitOps : ℕ → Cert → ℕ
  -- Constant factor in the polynomial witness-size bound.
  sizeConst : ℕ
  -- Polynomial degree in the witness-size bound.
  sizeDeg : ℕ
  -- Constant factor in the polynomial verification-time bound.
  timeConst : ℕ
  -- Polynomial degree in the verification-time bound.
  timeDeg : ℕ
  -- Soundness: every accepted certificate proves `P n`.
  sound : ∀ n c, verify n c = true → P n
  -- Completeness with polynomial witness-size and verification bit-operation bounds.
  complete : ∀ n, P n →
    ∃ c, verify n c = true ∧
      certBitLen c ≤ sizeConst * (natBitLen n) ^ sizeDeg ∧
      verifBitOps n c ≤ timeConst * (natBitLen n + 1) ^ timeDeg

/-- Succinct polynomial-time nondeterministic membership (`NP` witness scheme on `ℕ`). -/
def InSuccinctNP (P : ℕ → Prop) : Prop :=
  Nonempty (SuccinctVerifier P)

/-- Succinct co-nondeterministic membership (`coNP` witness scheme on `ℕ`). -/
def InSuccinctCoNP (P : ℕ → Prop) : Prop :=
  InSuccinctNP (fun n => ¬ P n)

/-- Simultaneous `NP` and `coNP` membership (`NP ∩ coNP`). -/
def InSuccinctNPInterCoNP (P : ℕ → Prop) : Prop :=
  InSuccinctNP P ∧ InSuccinctCoNP P

/-- **Pratt (1975) Theorem 1 (`pratt75_primes_in_np`)**: `PRIMES` admits an explicit
polynomial-size, polynomial-time succinct certificate scheme (`bitLen ≤ 18 · (log₂ p + 1)²`,
`verifBitOps ≤ 14 · (log₂ p + 2)⁴`), placing `PRIMES ∈ NP`. -/
def pratt75PrimesVerifier : SuccinctVerifier Nat.Prime where
  Cert := PrattCert
  verify := fun n c => (c.target == n) && verifyPrattCert c
  certBitLen := bitLen
  verifBitOps := fun _ c => verifBitOps c
  sizeConst := 18
  sizeDeg := 2
  timeConst := 14
  timeDeg := 4
  sound := by
    intro n c h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.1]
    exact verifyPrattCert_sound c h.2
  complete := by
    intro n hn
    obtain ⟨c, ht, hv, _, _, _, hb, _, hbo⟩ := exists_succinct_prattCert_of_prime hn
    refine ⟨c, by simp [ht, hv], ?_, ?_⟩
    · simpa [natBitLen] using hb
    · simpa [natBitLen, Nat.add_assoc] using hbo

/-- **Pratt (1975) Theorem 1 (`PRIMES ∈ NP`)**. -/
theorem pratt75_primes_in_np : InSuccinctNP Nat.Prime :=
  ⟨pratt75PrimesVerifier⟩

/-- Non-primality certificate: either a small non-prime `n ≤ 1`, or a nontrivial factor pair
`a * b = n` with `1 < a` and `1 < b`. -/
inductive CompositeCert : Type where
  | small : CompositeCert
  | factors (a b : ℕ) : CompositeCert
  deriving Repr, DecidableEq

/-- Computable verifier for `¬ Nat.Prime n`. -/
def verifyCompositeCert (n : ℕ) : CompositeCert → Bool
  | .small => decide (n ≤ 1)
  | .factors a b => decide (1 < a) && decide (1 < b) && (a * b == n)

/-- Serialized bit-length of a `CompositeCert`. -/
def compositeCertBitLen : CompositeCert → ℕ
  | .small => 2
  | .factors a b => 2 + natBitLen a + natBitLen b

/-- Deterministic schoolbook multiplication bit-operation cost of `verifyCompositeCert`. -/
def compositeVerifBitOps (n : ℕ) : CompositeCert → ℕ
  | .small => 1
  | .factors _ _ => (natBitLen n + 1) ^ 2

/-- Explicit `SuccinctVerifier` for `COMPOSITES` (all non-primes `¬ Nat.Prime n`). -/
def compositesVerifier : SuccinctVerifier (fun n => ¬ Nat.Prime n) where
  Cert := CompositeCert
  verify := verifyCompositeCert
  certBitLen := compositeCertBitLen
  verifBitOps := compositeVerifBitOps
  sizeConst := 4
  sizeDeg := 1
  timeConst := 1
  timeDeg := 2
  sound := by
    intro n c h
    cases c with
    | small =>
      simp only [verifyCompositeCert, decide_eq_true_eq] at h
      intro hp
      have := hp.two_le
      omega
    | factors a b =>
      simp only [verifyCompositeCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨ha, hb⟩, hab⟩
      intro hp
      have hdvd : a ∣ n := ⟨b, hab.symm⟩
      rcases hp.eq_one_or_self_of_dvd a hdvd with h1 | hself
      · omega
      · rw [hself] at hab
        have hpos : 0 < n := hp.pos
        have hb1 : b = 1 := by nlinarith
        omega
  complete := by
    intro n hnp
    by_cases hle1 : n ≤ 1
    · refine ⟨.small, by simp [verifyCompositeCert, hle1], ?_, ?_⟩
      · have hL : 1 ≤ natBitLen n := by simp [natBitLen]
        simp only [compositeCertBitLen, pow_one]
        omega
      · simp only [compositeVerifBitOps]
        have hL : 1 ≤ natBitLen n := by simp [natBitLen]
        nlinarith
    · have hge2 : 2 ≤ n := by omega
      set a := n.minFac
      have ha_prime : Nat.Prime a := Nat.minFac_prime (by omega)
      have ha_dvd : a ∣ n := Nat.minFac_dvd n
      have ha_ne : a ≠ n := fun heq => hnp (heq ▸ ha_prime)
      set b := n / a
      have hab : a * b = n := Nat.mul_div_cancel' ha_dvd
      have ha_gt1 : 1 < a := ha_prime.one_lt
      have hb_gt1 : 1 < b := by
        by_contra hble1
        have hle1 : b ≤ 1 := Nat.le_of_not_lt hble1
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hb0 | hb1
        · rw [hb0, mul_zero] at hab; omega
        · rw [hb1, mul_one] at hab; exact ha_ne hab
      have ha_le : a ≤ n := by nlinarith
      have hb_le : b ≤ n := by nlinarith
      refine ⟨.factors a b, ?_, ?_, ?_⟩
      · simp [verifyCompositeCert, ha_gt1, hb_gt1, hab]
      · simp only [compositeCertBitLen, pow_one]
        have hla : natBitLen a ≤ natBitLen n := by
          simp only [natBitLen]
          have := Nat.log_mono_right (b := 2) ha_le
          omega
        have hlb : natBitLen b ≤ natBitLen n := by
          simp only [natBitLen]
          have := Nat.log_mono_right (b := 2) hb_le
          omega
        have hL : 1 ≤ natBitLen n := by simp [natBitLen]
        omega
      · simp [compositeVerifBitOps]

/-- `COMPOSITES` (non-primality) is in `InSuccinctNP` with linear witness size and quadratic
verification bit-ops. -/
theorem pratt75_composites_in_np : InSuccinctNP (fun n => ¬ Nat.Prime n) :=
  ⟨compositesVerifier⟩

/-- **Pratt (1975) Corollary (`pratt75_primes_in_np_inter_conp`)**: `PRIMES ∈ NP ∩ coNP`. -/
theorem pratt75_primes_in_np_inter_conp : InSuccinctNPInterCoNP Nat.Prime :=
  ⟨pratt75_primes_in_np, pratt75_composites_in_np⟩

/-- Polynomial-time many-one reduction `L ≤_p Q` between numerical decision problems with
explicit polynomial output bit-length and evaluation bit-operation bounds. -/
structure PolyManyOneReduction (L Q : ℕ → Prop) where
  -- Reduction map transforming instances of `L` to instances of `Q`.
  map : ℕ → ℕ
  -- Constant factor in output bit-length bound.
  lenConst : ℕ
  -- Degree in output bit-length bound (`natBitLen (map n) ≤ lenConst * (natBitLen n)^lenDeg`).
  lenDeg : ℕ
  -- Bit-operation cost of evaluating `map n`.
  evalBitOps : ℕ → ℕ
  -- Constant factor in evaluation bit-operation bound.
  evalConst : ℕ
  -- Degree in evaluation bit-operation bound.
  evalDeg : ℕ
  -- Positive constant guarantee `1 ≤ lenConst`.
  lenConst_pos : 1 ≤ lenConst
  -- Correctness: `L n ↔ Q (map n)`.
  correct : ∀ n, L n ↔ Q (map n)
  -- Output bit-length bound.
  len_bound : ∀ n, natBitLen (map n) ≤ lenConst * (natBitLen n) ^ lenDeg
  -- Evaluation bit-operation bound.
  eval_bound : ∀ n, evalBitOps n ≤ evalConst * (natBitLen n + 1) ^ evalDeg

/-- `InSuccinctNP` is closed downward under `PolyManyOneReduction`. -/
theorem inSuccinctNP_of_polyReduction {L Q : ℕ → Prop}
    (R : PolyManyOneReduction L Q) (hQ : InSuccinctNP Q) : InSuccinctNP L := by
  rcases hQ with ⟨V⟩
  refine ⟨{
    Cert := V.Cert
    verify := fun n c => V.verify (R.map n) c
    certBitLen := V.certBitLen
    verifBitOps := fun n c => R.evalBitOps n + V.verifBitOps (R.map n) c
    sizeConst := V.sizeConst * R.lenConst ^ V.sizeDeg
    sizeDeg := R.lenDeg * V.sizeDeg
    timeConst := R.evalConst + V.timeConst * (R.lenConst + 1) ^ V.timeDeg
    timeDeg := max R.evalDeg (R.lenDeg * V.timeDeg)
    sound := fun n c h => (R.correct n).mpr (V.sound (R.map n) c h)
    complete := by
      intro n hL
      obtain ⟨c, hv, hs, ht⟩ := V.complete (R.map n) ((R.correct n).mp hL)
      refine ⟨c, hv, ?_, ?_⟩
      · have hlen := R.len_bound n
        have hpow : (natBitLen (R.map n)) ^ V.sizeDeg ≤
            (R.lenConst * (natBitLen n) ^ R.lenDeg) ^ V.sizeDeg :=
          Nat.pow_le_pow_left hlen V.sizeDeg
        rw [mul_pow, ← pow_mul] at hpow
        calc
          V.certBitLen c ≤ V.sizeConst * (natBitLen (R.map n)) ^ V.sizeDeg := hs
          _ ≤ V.sizeConst * (R.lenConst ^ V.sizeDeg * (natBitLen n) ^ (R.lenDeg * V.sizeDeg)) :=
            Nat.mul_le_mul_left _ hpow
          _ = V.sizeConst * R.lenConst ^ V.sizeDeg * (natBitLen n) ^ (R.lenDeg * V.sizeDeg) := by
            ring
      · have hL1 : 1 ≤ natBitLen n := by simp [natBitLen]
        have hLp1 : 1 ≤ natBitLen n + 1 := by omega
        have hmap1 : natBitLen (R.map n) + 1 ≤
            (R.lenConst + 1) * (natBitLen n + 1) ^ R.lenDeg := by
          have h1 := R.len_bound n
          have h2 : (natBitLen n) ^ R.lenDeg ≤ (natBitLen n + 1) ^ R.lenDeg :=
            Nat.pow_le_pow_left (by omega) R.lenDeg
          have h3 : 1 ≤ (natBitLen n + 1) ^ R.lenDeg := Nat.one_le_pow _ _ (by omega)
          calc
            natBitLen (R.map n) + 1
                ≤ R.lenConst * (natBitLen n) ^ R.lenDeg + 1 := by omega
            _ ≤ R.lenConst * (natBitLen n + 1) ^ R.lenDeg + (natBitLen n + 1) ^ R.lenDeg := by
              nlinarith
            _ = (R.lenConst + 1) * (natBitLen n + 1) ^ R.lenDeg := by ring
        have hpow_t : (natBitLen (R.map n) + 1) ^ V.timeDeg ≤
            (R.lenConst + 1) ^ V.timeDeg * (natBitLen n + 1) ^ (R.lenDeg * V.timeDeg) := by
          calc
            (natBitLen (R.map n) + 1) ^ V.timeDeg
                ≤ ((R.lenConst + 1) * (natBitLen n + 1) ^ R.lenDeg) ^ V.timeDeg :=
              Nat.pow_le_pow_left hmap1 V.timeDeg
            _ = (R.lenConst + 1) ^ V.timeDeg * (natBitLen n + 1) ^ (R.lenDeg * V.timeDeg) := by
              rw [mul_pow, ← pow_mul]
        have hmono1 : (natBitLen n + 1) ^ R.evalDeg ≤
            (natBitLen n + 1) ^ max R.evalDeg (R.lenDeg * V.timeDeg) :=
          Nat.pow_le_pow_right hLp1 (le_max_left _ _)
        have hmono2 : (natBitLen n + 1) ^ (R.lenDeg * V.timeDeg) ≤
            (natBitLen n + 1) ^ max R.evalDeg (R.lenDeg * V.timeDeg) :=
          Nat.pow_le_pow_right hLp1 (le_max_right _ _)
        have heval := R.eval_bound n
        have hpart1 : R.evalBitOps n ≤
            R.evalConst * (natBitLen n + 1) ^ max R.evalDeg (R.lenDeg * V.timeDeg) :=
          le_trans heval (Nat.mul_le_mul_left _ hmono1)
        have hpart2 : V.verifBitOps (R.map n) c ≤
            V.timeConst * (R.lenConst + 1) ^ V.timeDeg *
              (natBitLen n + 1) ^ max R.evalDeg (R.lenDeg * V.timeDeg) := by
          calc
            V.verifBitOps (R.map n) c
                ≤ V.timeConst * (natBitLen (R.map n) + 1) ^ V.timeDeg := ht
            _ ≤ V.timeConst * ((R.lenConst + 1) ^ V.timeDeg *
                  (natBitLen n + 1) ^ (R.lenDeg * V.timeDeg)) :=
              Nat.mul_le_mul_left _ hpow_t
            _ = V.timeConst * (R.lenConst + 1) ^ V.timeDeg *
                  (natBitLen n + 1) ^ (R.lenDeg * V.timeDeg) := by ring
            _ ≤ V.timeConst * (R.lenConst + 1) ^ V.timeDeg *
                  (natBitLen n + 1) ^ max R.evalDeg (R.lenDeg * V.timeDeg) :=
              Nat.mul_le_mul_left _ hmono2
        calc
          R.evalBitOps n + V.verifBitOps (R.map n) c
              ≤ R.evalConst * (natBitLen n + 1) ^ max R.evalDeg (R.lenDeg * V.timeDeg) +
                V.timeConst * (R.lenConst + 1) ^ V.timeDeg *
                  (natBitLen n + 1) ^ max R.evalDeg (R.lenDeg * V.timeDeg) :=
            Nat.add_le_add hpart1 hpart2
          _ = (R.evalConst + V.timeConst * (R.lenConst + 1) ^ V.timeDeg) *
                (natBitLen n + 1) ^ max R.evalDeg (R.lenDeg * V.timeDeg) := by ring
  }⟩

/-- **Pratt (1975) Collapse Consequence (`pratt75_np_complete_primes_implies_np_eq_conp`)**:
Because `PRIMES ∈ NP ∩ coNP`, if every problem in `InSuccinctNP` poly-time many-one reduced
to `Nat.Prime`, then `InSuccinctNP = InSuccinctCoNP` (`NP = coNP`). -/
theorem pratt75_np_complete_primes_implies_np_eq_conp
    (hHard : ∀ L : ℕ → Prop, InSuccinctNP L → Nonempty (PolyManyOneReduction L Nat.Prime)) :
    ∀ L : ℕ → Prop, InSuccinctNP L ↔ InSuccinctCoNP L := by
  have hsub : ∀ L : ℕ → Prop, InSuccinctNP L → InSuccinctCoNP L := by
    intro L hL
    rcases hHard L hL with ⟨R⟩
    have Rcomp : PolyManyOneReduction (fun n => ¬ L n) (fun n => ¬ Nat.Prime n) := {
      map := R.map
      lenConst := R.lenConst
      lenDeg := R.lenDeg
      evalBitOps := R.evalBitOps
      evalConst := R.evalConst
      evalDeg := R.evalDeg
      lenConst_pos := R.lenConst_pos
      correct := fun n => not_congr (R.correct n)
      len_bound := R.len_bound
      eval_bound := R.eval_bound
    }
    exact inSuccinctNP_of_polyReduction Rcomp pratt75_primes_in_np_inter_conp.2
  intro L
  refine ⟨hsub L, fun hco => ?_⟩
  have hnn : InSuccinctNP (fun n => ¬ ¬ L n) := hsub (fun n => ¬ L n) hco
  have hEq : (fun n => ¬ ¬ L n) = L := by funext n; exact propext not_not
  rwa [hEq] at hnn

/-! ## Section 3: Pocklington Partial-Factorization Certificate Extension -/

/-- A Pocklington partial-factorization certificate for `p`: certifies `p - 1 = F · R` with
`F = ∏ (cᵢ, eᵢ) ∈ factoredPart, cᵢ.target^{eᵢ}` satisfying `p ≤ F²` while leaving `R`
completely unfactored. -/
structure PocklingtonCert where
  -- Candidate prime integer `p`.
  target : ℕ
  -- Base witness `1 ≤ a < p`.
  witness : ℕ
  -- Certified prime-power factorization of `F`.
  factoredPart : List (PrattCert × ℕ)
  -- Unfactored cofactor `R` such that `F * R = p - 1`.
  cofactor : ℕ
  deriving Repr

/-- Verifies the coprimality condition `gcd(a^((p - 1)/q) - 1, p) = 1` using modular
exponentiation `modPowMod`, plus recursive primality of each factor certificate. -/
def verifyPocklingtonFactors (p a : ℕ) : List (PrattCert × ℕ) → Bool
  | [] => true
  | (c, e) :: rest =>
    let r := modPowMod a ((p - 1) / c.target) p
    decide (1 ≤ e) &&
      ((r == 0) || (Nat.gcd (r - 1) p == 1)) &&
      verifyPrattCert c &&
      verifyPocklingtonFactors p a rest

/-- Computable verifier for `PocklingtonCert`. -/
def verifyPocklingtonCert (pc : PocklingtonCert) : Bool :=
  let p := pc.target
  let a := pc.witness
  let F := certFactorProd pc.factoredPart
  decide (2 < p) && decide (1 ≤ a) && decide (a < p) &&
    decide (1 ≤ F) && decide (p ≤ F ^ 2) &&
    (F * pc.cofactor == p - 1) &&
    (modPowMod a (p - 1) p == 1) &&
    verifyPocklingtonFactors p a pc.factoredPart

/-- Helper: modular reduction preserves coprimality of `x - 1` with `p` when `1 ≤ x`. -/
theorem coprime_sub_one_of_mod_check {x p : ℕ} (hx : 1 ≤ x)
    (hchk : x % p = 0 ∨ Nat.gcd (x % p - 1) p = 1) :
    Nat.Coprime (x - 1) p := by
  by_cases hr0 : x % p = 0
  · have hdvd : p ∣ x := Nat.dvd_of_mod_eq_zero hr0
    rcases hdvd with ⟨k, hk⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.dvd_one.mp
    set g := Nat.gcd (x - 1) p
    have hg1 : g ∣ x - 1 := Nat.gcd_dvd_left _ _
    have hgp : g ∣ p := Nat.gcd_dvd_right _ _
    have hgx : g ∣ x := dvd_trans hgp ⟨k, hk⟩
    have hsub : g ∣ x - (x - 1) := Nat.dvd_sub hgx hg1
    have hEq : x - (x - 1) = 1 := by omega
    rwa [hEq] at hsub
  · have h1 : Nat.gcd (x % p - 1) p = 1 := hchk.resolve_left hr0
    have hr_pos : 1 ≤ x % p := by omega
    have hdiv_mod : x = p * (x / p) + x % p := (Nat.div_add_mod x p).symm
    have hsub_eq : x - 1 = p * (x / p) + (x % p - 1) := by omega
    rw [Nat.coprime_iff_gcd_eq_one, hsub_eq, Nat.gcd_comm, Nat.gcd_mul_left_add_right,
      Nat.gcd_comm]
    exact h1

/-- **Pocklington Partial-Factorization Soundness (`pratt75_pocklington_partial_cert`)**:
Every `PocklingtonCert` accepted by `verifyPocklingtonCert` certifies a genuine prime, even
when the cofactor `R = (p - 1) / F` (with `F ≥ √p`) is left completely unfactored. -/
theorem pratt75_pocklington_partial_cert (pc : PocklingtonCert)
    (h : verifyPocklingtonCert pc = true) :
    Nat.Prime pc.target := by
  unfold verifyPocklingtonCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hp2, ha1⟩, _⟩, hF1⟩, hFsq⟩, hprod⟩, hfermat⟩, hfacs⟩
  have hfac_iff : ∀ fs : List (PrattCert × ℕ),
      verifyPocklingtonFactors pc.target pc.witness fs = true →
      ∀ x ∈ fs, 1 ≤ x.2 ∧
        (modPowMod pc.witness ((pc.target - 1) / x.1.target) pc.target = 0 ∨
          Nat.gcd (modPowMod pc.witness ((pc.target - 1) / x.1.target) pc.target - 1)
            pc.target = 1) ∧
        verifyPrattCert x.1 = true := by
    intro fs
    induction fs with
    | nil => intro _ x hx; simp at hx
    | cons hd tl ih =>
      rcases hd with ⟨c', e'⟩
      intro hfs x hx
      simp only [verifyPocklingtonFactors, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, beq_iff_eq] at hfs
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨hfs.1.1.1, hfs.1.1.2, hfs.1.2⟩
      · exact ih hfs.2 x hmem
  have hfac_all := hfac_iff pc.factoredPart hfacs
  have hfermat_mod : pc.witness ^ (pc.target - 1) ≡ 1 [MOD pc.target] :=
    (modPowMod_eq_one_iff (by omega)).mp hfermat
  apply pratt75_pocklington_core (by omega) hF1 ⟨pc.cofactor, hprod.symm⟩ hFsq hfermat_mod
  intro q hq hqdvd
  rw [certFactorProd_eq_factorProd] at hqdvd
  have hprimes : ∀ qe ∈ pc.factoredPart.map (fun x => (x.1.target, x.2)), Nat.Prime qe.1 := by
    intro qe hmem
    rcases List.mem_map.mp hmem with ⟨x, hx, rfl⟩
    exact verifyPrattCert_sound x.1 (hfac_all x hx).2.2
  obtain ⟨e, hmem⟩ := prime_mem_of_dvd_factorProd hprimes hq hqdvd
  rcases List.mem_map.mp hmem with ⟨x, hx, hEq⟩
  have hxt : x.1.target = q := congrArg Prod.fst hEq
  have hchk := (hfac_all x hx).2.1
  rw [hxt, modPowMod_eq] at hchk
  have hpow_pos : 1 ≤ pc.witness ^ ((pc.target - 1) / q) :=
    Nat.one_le_pow _ _ (by omega)
  exact coprime_sub_one_of_mod_check hpow_pos hchk

/-! ## Section 4: Concrete Non-Vacuity Certificates & Carmichael-561 Sharpness -/

/-- Concrete Pratt certificate for `p = 3` (`3 - 1 = 2`, witness `a = 2`, 2 nodes). -/
def cert3 : PrattCert := .certNode 3 2 [(.certTwo, 1)]

/-- Concrete Pratt certificate for `p = 5` (`5 - 1 = 2²`, witness `a = 2`, 2 nodes). -/
def cert5 : PrattCert := .certNode 5 2 [(.certTwo, 2)]

/-- Concrete Pratt certificate for `p = 7` (`7 - 1 = 2 · 3`, witness `a = 3`, 4 nodes). -/
def cert7 : PrattCert := .certNode 7 3 [(.certTwo, 1), (cert3, 1)]

/-- Concrete Pratt certificate for `p = 11` (`11 - 1 = 2 · 5`, witness `a = 2`, 4 nodes). -/
def cert11 : PrattCert := .certNode 11 2 [(.certTwo, 1), (cert5, 1)]

/-- Concrete Pratt certificate for `p = 13` (`13 - 1 = 2² · 3`, witness `a = 2`, 4 nodes). -/
def cert13 : PrattCert := .certNode 13 2 [(.certTwo, 2), (cert3, 1)]

/-- Concrete Pratt certificate for `p = 17` (`17 - 1 = 2⁴`, witness `a = 3`, 2 nodes). -/
def cert17 : PrattCert := .certNode 17 3 [(.certTwo, 4)]

/-- Concrete Pratt certificate for `p = 29` (`29 - 1 = 2² · 7`, witness `a = 2`, 6 nodes). -/
def cert29 : PrattCert := .certNode 29 2 [(.certTwo, 2), (cert7, 1)]

/-- Concrete Pratt certificate for `p = 97` (`97 - 1 = 2⁵ · 3`, witness `a = 5`, 4 nodes). -/
def cert97 : PrattCert := .certNode 97 5 [(.certTwo, 5), (cert3, 1)]

/-- Concrete Pratt certificate for `p = 257` (`257 - 1 = 2⁸`, witness `a = 3`, 2 nodes). -/
def cert257 : PrattCert := .certNode 257 3 [(.certTwo, 8)]

/-- Concrete Pratt certificate for Fermat prime `p = 65537 = 2¹⁶ + 1` (witness `a = 3`,
only 2 tree nodes!). -/
def cert65537 : PrattCert := .certNode 65537 3 [(.certTwo, 16)]

/-- Concrete Pocklington partial-factorization certificate for `p = 211`
(`210 = (3 · 5) · 14`, `15² = 225 ≥ 211`, cofactor `R = 14` left unfactored). -/
def pocklingtonCert211 : PocklingtonCert :=
  ⟨211, 2, [(cert3, 1), (cert5, 1)], 14⟩

/-- Structurally recursive fuel-bounded binary modular exponentiation, allowing fast pure
kernel evaluation (`decide` / `rfl`) for concrete exponents `e < 2 ^ fuel`. -/
def modPowFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, a, e, m =>
    if e = 0 then
      1 % m
    else
      let half := modPowFuel f a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * (a % m)) % m

/-- `modPowFuel` agrees identically with `modPowMod` whenever `e < 2 ^ fuel`. -/
theorem modPowFuel_eq_modPowMod (fuel a e m : ℕ) (hf : e < 2 ^ fuel) :
    modPowFuel fuel a e m = modPowMod a e m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [modPowFuel, modPowMod]
  | succ f ih =>
    unfold modPowFuel modPowMod
    split_ifs with he0 hpar
    · rfl
    · have hdiv : e / 2 < 2 ^ f := by rw [pow_succ'] at hf; omega
      rw [ih (e / 2) hdiv]
    · have hdiv : e / 2 < 2 ^ f := by rw [pow_succ'] at hf; omega
      rw [ih (e / 2) hdiv]

/-- Structurally recursive fuel-bounded evaluator for `verifyPrattCert` on trees whose targets
satisfy `p ≤ 2 ^ 17`, enabling instant pure kernel checking via `decide`. -/
def verifyPrattCertFuel : ℕ → PrattCert → Bool
  | 0, _ => false
  | _ + 1, .certTwo => true
  | f + 1, .certNode p a factors =>
    decide (2 < p) && decide (p ≤ 2 ^ 17) && decide (1 ≤ a) && decide (a < p) &&
      (certFactorProd factors == p - 1) &&
      (modPowFuel 17 a (p - 1) p == 1) &&
      factors.all fun x =>
        decide (1 ≤ x.2) &&
        (modPowFuel 17 a ((p - 1) / x.1.target) p != 1) &&
        verifyPrattCertFuel f x.1

/-- Soundness of the structurally recursive evaluator: `verifyPrattCertFuel f c = true` implies
`verifyPrattCert c = true`. -/
theorem verifyPrattCert_of_fuel (f : ℕ) (c : PrattCert)
    (h : verifyPrattCertFuel f c = true) : verifyPrattCert c = true := by
  induction f generalizing c with
  | zero => simp [verifyPrattCertFuel] at h
  | succ f ih =>
    cases c with
    | certTwo => rfl
    | certNode p a factors =>
      simp only [verifyPrattCertFuel, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        List.all_eq_true, bne_iff_ne, ne_eq] at h
      rcases h with ⟨⟨⟨⟨⟨⟨hp2, hp_le⟩, ha1⟩, hal⟩, hprod⟩, hfermat⟩, hfacs⟩
      have hpm1_lt : p - 1 < 2 ^ 17 := by omega
      rw [modPowFuel_eq_modPowMod 17 a (p - 1) p hpm1_lt] at hfermat
      simp only [verifyPrattCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨⟨⟨⟨hp2, ha1⟩, hal⟩, hprod⟩, hfermat⟩, ?_⟩
      rw [verifyPrattFactors_iff]
      intro x hx
      have hx' := hfacs x hx
      have hdiv_lt : (p - 1) / x.1.target < 2 ^ 17 :=
        lt_of_le_of_lt (Nat.div_le_self _ _) hpm1_lt
      rw [modPowFuel_eq_modPowMod 17 a ((p - 1) / x.1.target) p hdiv_lt] at hx'
      exact ⟨hx'.1.1, hx'.1.2, ih x.1 hx'.2⟩

/-- Structurally recursive evaluator for `verifyPocklingtonCert` on targets `p ≤ 2 ^ 17`. -/
def verifyPocklingtonCertFuel (f : ℕ) (pc : PocklingtonCert) : Bool :=
  let p := pc.target
  let a := pc.witness
  let F := certFactorProd pc.factoredPart
  decide (2 < p) && decide (p ≤ 2 ^ 17) && decide (1 ≤ a) && decide (a < p) &&
    decide (1 ≤ F) && decide (p ≤ F ^ 2) &&
    (F * pc.cofactor == p - 1) &&
    (modPowFuel 17 a (p - 1) p == 1) &&
    pc.factoredPart.all fun x =>
      let r := modPowFuel 17 a ((p - 1) / x.1.target) p
      decide (1 ≤ x.2) && ((r == 0) || (Nat.gcd (r - 1) p == 1)) &&
        verifyPrattCertFuel f x.1

/-- `verifyPocklingtonCertFuel f pc = true` implies `verifyPocklingtonCert pc = true`. -/
theorem verifyPocklingtonCert_of_fuel (f : ℕ) (pc : PocklingtonCert)
    (h : verifyPocklingtonCertFuel f pc = true) : verifyPocklingtonCert pc = true := by
  unfold verifyPocklingtonCertFuel at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hp2, hp_le⟩, ha1⟩, hal⟩, hF1⟩, hFsq⟩, hprod⟩, hfermat⟩, hfacs⟩
  have hpm1_lt : pc.target - 1 < 2 ^ 17 := by omega
  rw [modPowFuel_eq_modPowMod 17 pc.witness (pc.target - 1) pc.target hpm1_lt] at hfermat
  unfold verifyPocklingtonCert
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨hp2, ha1⟩, hal⟩, hF1⟩, hFsq⟩, hprod⟩, hfermat⟩, ?_⟩
  have haux : ∀ fs : List (PrattCert × ℕ),
      (∀ x ∈ fs, (1 ≤ x.2 ∧
        (modPowFuel 17 pc.witness ((pc.target - 1) / x.1.target) pc.target = 0 ∨
          Nat.gcd (modPowFuel 17 pc.witness ((pc.target - 1) / x.1.target) pc.target - 1)
            pc.target = 1)) ∧ verifyPrattCertFuel f x.1 = true) →
      verifyPocklingtonFactors pc.target pc.witness fs = true := by
    intro fs hfs
    induction fs with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨c', e'⟩
      have hhd := hfs (c', e') (by simp)
      have hdiv_lt : (pc.target - 1) / c'.target < 2 ^ 17 :=
        lt_of_le_of_lt (Nat.div_le_self _ _) hpm1_lt
      have hmod := modPowFuel_eq_modPowMod 17 pc.witness ((pc.target - 1) / c'.target)
        pc.target hdiv_lt
      simp only [verifyPocklingtonFactors, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨⟨hhd.1.1, ?_⟩, verifyPrattCert_of_fuel f c' hhd.2⟩,
        ih fun x hx => hfs x (by simp [hx])⟩
      rw [← hmod]
      exact hhd.1.2
  exact haux pc.factoredPart hfacs

/-- All 11 concrete Pratt certificates (`2, 3, 5, 7, 11, 13, 17, 29, 97, 257, 65537`) pass
`verifyPrattCert` by kernel computation and satisfy Pratt's `nodeCount ≤ 2 * log₂ p` bound. -/
theorem concrete_prattCerts_verified :
    (verifyPrattCert .certTwo = true ∧ nodeCount .certTwo = 1 ∧
      nodeCount .certTwo ≤ 2 * Nat.log 2 2) ∧
    (verifyPrattCert cert3 = true ∧ nodeCount cert3 = 2 ∧
      nodeCount cert3 ≤ 2 * Nat.log 2 3) ∧
    (verifyPrattCert cert5 = true ∧ nodeCount cert5 = 2 ∧
      nodeCount cert5 ≤ 2 * Nat.log 2 5) ∧
    (verifyPrattCert cert7 = true ∧ nodeCount cert7 = 4 ∧
      nodeCount cert7 ≤ 2 * Nat.log 2 7) ∧
    (verifyPrattCert cert11 = true ∧ nodeCount cert11 = 4 ∧
      nodeCount cert11 ≤ 2 * Nat.log 2 11) ∧
    (verifyPrattCert cert13 = true ∧ nodeCount cert13 = 4 ∧
      nodeCount cert13 ≤ 2 * Nat.log 2 13) ∧
    (verifyPrattCert cert17 = true ∧ nodeCount cert17 = 2 ∧
      nodeCount cert17 ≤ 2 * Nat.log 2 17) ∧
    (verifyPrattCert cert29 = true ∧ nodeCount cert29 = 6 ∧
      nodeCount cert29 ≤ 2 * Nat.log 2 29) ∧
    (verifyPrattCert cert97 = true ∧ nodeCount cert97 = 4 ∧
      nodeCount cert97 ≤ 2 * Nat.log 2 97) ∧
    (verifyPrattCert cert257 = true ∧ nodeCount cert257 = 2 ∧
      nodeCount cert257 ≤ 2 * Nat.log 2 257) ∧
    (verifyPrattCert cert65537 = true ∧ nodeCount cert65537 = 2 ∧
      nodeCount cert65537 ≤ 2 * Nat.log 2 65537) := by
  have hv : ∀ c : PrattCert, verifyPrattCertFuel 10 c = true → verifyPrattCert c = true :=
    verifyPrattCert_of_fuel 10
  have hlog : ∀ k p : ℕ, 2 ^ k ≤ p → k ≤ Nat.log 2 p := fun k p h =>
    Nat.le_log_of_pow_le (by decide) h
  refine ⟨⟨hv _ (by decide), by simp [nodeCount], by
      have := hlog 1 2 (by decide); simp [nodeCount]; omega⟩,
    ⟨hv _ (by decide), by simp [cert3, nodeCount, nodeCountFactors], by
      have := hlog 1 3 (by decide); simp [cert3, nodeCount, nodeCountFactors]; omega⟩,
    ⟨hv _ (by decide), by simp [cert5, nodeCount, nodeCountFactors], by
      have := hlog 2 5 (by decide); simp [cert5, nodeCount, nodeCountFactors]; omega⟩,
    ⟨hv _ (by decide), by simp [cert7, cert3, nodeCount, nodeCountFactors], by
      have := hlog 2 7 (by decide); simp [cert7, cert3, nodeCount, nodeCountFactors]; omega⟩,
    ⟨hv _ (by decide), by simp [cert11, cert5, nodeCount, nodeCountFactors], by
      have := hlog 3 11 (by decide); simp [cert11, cert5, nodeCount, nodeCountFactors]; omega⟩,
    ⟨hv _ (by decide), by simp [cert13, cert3, nodeCount, nodeCountFactors], by
      have := hlog 3 13 (by decide); simp [cert13, cert3, nodeCount, nodeCountFactors]; omega⟩,
    ⟨hv _ (by decide), by simp [cert17, nodeCount, nodeCountFactors], by
      have := hlog 4 17 (by decide); simp [cert17, nodeCount, nodeCountFactors]; omega⟩,
    ⟨hv _ (by decide), by simp [cert29, cert7, cert3, nodeCount, nodeCountFactors], by
      have := hlog 4 29 (by decide); simp [cert29, cert7, cert3, nodeCount, nodeCountFactors]; omega⟩,
    ⟨hv _ (by decide), by simp [cert97, cert3, nodeCount, nodeCountFactors], by
      have := hlog 6 97 (by decide); simp [cert97, cert3, nodeCount, nodeCountFactors]; omega⟩,
    ⟨hv _ (by decide), by simp [cert257, nodeCount, nodeCountFactors], by
      have := hlog 8 257 (by decide); simp [cert257, nodeCount, nodeCountFactors]; omega⟩,
    ⟨hv _ (by decide), by simp [cert65537, nodeCount, nodeCountFactors], by
      have := hlog 16 65537 (by decide); simp [cert65537, nodeCount, nodeCountFactors]; omega⟩⟩

/-- Primality of Fermat prime `65537` certified directly via `cert65537` (2 tree nodes) and
`verifyPrattCert_sound`. -/
theorem prime_65537_via_prattCert : Nat.Prime 65537 :=
  verifyPrattCert_sound cert65537 concrete_prattCerts_verified.2.2.2.2.2.2.2.2.2.2.1

/-- Primality of `211` certified via Pocklington partial factorization leaving `R = 14`
unfactored. -/
theorem prime_211_via_pocklingtonCert : Nat.Prime 211 :=
  pratt75_pocklington_partial_cert pocklingtonCert211
    (verifyPocklingtonCert_of_fuel 10 pocklingtonCert211 (by decide))

/-- The smallest Carmichael number `561 = 3 · 11 · 17` is composite. -/
theorem carmichael_561_composite : ¬ Nat.Prime 561 := by
  intro hp
  have hdvd : 3 ∣ 561 := ⟨187, by decide⟩
  rcases hp.eq_one_or_self_of_dvd 3 hdvd with h1 | h2 <;> omega

/-- Helper: Fermat's Little Theorem in `Nat.ModEq` form for any prime `q` and coprime `a`. -/
theorem fermat_little_modEq {q a : ℕ} (hq : Nat.Prime q) (hcop : Nat.Coprime a q) :
    a ^ (q - 1) ≡ 1 [MOD q] := by
  have : Fact q.Prime := ⟨hq⟩
  have hne : (a : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ a := (ZMod.natCast_eq_zero_iff a q).mp h0
    have hg := hcop.gcd_eq_one
    have hq1 : q ∣ 1 := by
      rw [← hg]
      exact Nat.dvd_gcd hdvd (dvd_refl q)
    exact hq.not_dvd_one hq1
  have hpow : ((a ^ (q - 1) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
    simpa using ZMod.pow_card_sub_one_eq_one hne
  exact (ZMod.natCast_eq_natCast_iff (a ^ (q - 1)) 1 q).mp hpow

/-- Carmichael's exponent bound for `561 = 3 · 11 · 17`: every integer `a` coprime to `561`
satisfies `a ^ 80 ≡ 1 [MOD 561]` (since `lcm(2, 10, 16) = 80 = 560 / 7`). -/
theorem carmichael_561_order_divides_80 (a : ℕ) (hcop : Nat.Coprime a 561) :
    a ^ 80 ≡ 1 [MOD 561] := by
  have hcop3 : Nat.Coprime a 3 := hcop.coprime_dvd_right ⟨187, by decide⟩
  have hcop11 : Nat.Coprime a 11 := hcop.coprime_dvd_right ⟨51, by decide⟩
  have hcop17 : Nat.Coprime a 17 := hcop.coprime_dvd_right ⟨33, by decide⟩
  have hmod3 : a ^ 80 ≡ 1 [MOD 3] := by
    have h := (fermat_little_modEq (by decide : Nat.Prime 3) hcop3).pow 40
    simpa [← pow_mul] using h
  have hmod11 : a ^ 80 ≡ 1 [MOD 11] := by
    have h := (fermat_little_modEq (by decide : Nat.Prime 11) hcop11).pow 8
    simpa [← pow_mul] using h
  have hmod17 : a ^ 80 ≡ 1 [MOD 17] := by
    have h := (fermat_little_modEq (by decide : Nat.Prime 17) hcop17).pow 5
    simpa [← pow_mul] using h
  have ha_pos : 1 ≤ a ^ 80 := by
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0] at hcop
      have := hcop.gcd_eq_one
      simp at this
    exact Nat.one_le_pow 80 a (Nat.pos_of_ne_zero ha0)
  have hdvd3 : 3 ∣ a ^ 80 - 1 := (Nat.modEq_iff_dvd' ha_pos).mp hmod3.symm
  have hdvd11 : 11 ∣ a ^ 80 - 1 := (Nat.modEq_iff_dvd' ha_pos).mp hmod11.symm
  have hdvd17 : 17 ∣ a ^ 80 - 1 := (Nat.modEq_iff_dvd' ha_pos).mp hmod17.symm
  have hdvd33 : 33 ∣ a ^ 80 - 1 :=
    (by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd hdvd3 hdvd11
  have hdvd561 : 561 ∣ a ^ 80 - 1 :=
    (by decide : Nat.Coprime 33 17).mul_dvd_of_dvd_of_dvd hdvd33 hdvd17
  exact ((Nat.modEq_iff_dvd' ha_pos).mpr hdvd561).symm

/-- **Carmichael-Number Fermat Unsoundness (`carmichael_561_passes_all_fermat_tests`)**:
The composite number `561` passes Fermat's test `a^560 ≡ 1 [MOD 561]` for EVERY base `a`
coprime to `561`, demonstrating that Fermat's congruence alone is unsound for primality. -/
theorem carmichael_561_passes_all_fermat_tests (a : ℕ) (hcop : Nat.Coprime a 561) :
    a ^ 560 ≡ 1 [MOD 561] := by
  have h := (carmichael_561_order_divides_80 a hcop).pow 7
  simpa [← pow_mul] using h

/-- Every coprime base `a` for `561` is caught specifically by the prime divisor `q = 7 ∣ 560`
check in Pratt's Lucas test (`(561 - 1) / 7 = 80`). -/
theorem carmichael_561_fails_lucas_q7 (a : ℕ) (hcop : Nat.Coprime a 561) :
    a ^ ((561 - 1) / 7) ≡ 1 [MOD 561] :=
  carmichael_561_order_divides_80 a hcop

/-- No integer `a` can serve as a Lucas primality witness for `561`. -/
theorem carmichael_561_no_lucas_witness (a : ℕ) : ¬ IsLucasWitness 561 a :=
  fun hw => carmichael_561_composite (pratt75_lucas_sound (by decide) hw)

/-- `verifyPrattCert` rejects EVERY candidate `PrattCert` targeting `561`, proving the
prime-divisor order checks in Pratt's certificate are strictly necessary for soundness. -/
theorem carmichael_561_no_prattCert (c : PrattCert) (ht : c.target = 561) :
    verifyPrattCert c = false := by
  cases h : verifyPrattCert c with
  | false => rfl
  | true =>
    have hp := verifyPrattCert_sound c h
    rw [ht] at hp
    exact absurd hp carmichael_561_composite

end PNP.Pratt75
