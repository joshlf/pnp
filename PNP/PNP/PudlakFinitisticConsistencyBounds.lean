/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WilkieParisExpIndependence
import PNP.S12FreeCutElimination
import PNP.BussS12Witnessing
import PNP.ComputablePeanoProof

/-!
# Pudlák (1986) `Ω(n)` Finitistic Consistency Lower Bounds & Gödel–Pudlák Exponential Speedup

This module formalizes Pavel Pudlák's (1986) linear-in-`n` (hence exponential-in-sentence-size)
proof-length lower bounds for finitistic consistency statements `Con_T(n)`, Gödel's (1936) and
Pudlák's (1986) exponential proof-length speedup between `T` and `T + Con_T`, and Gödel's Second
Incompleteness Theorem as a direct length-comparison corollary, unified with the Wilkie–Paris
independence and cut-elimination speedup theorems of `PNP.WilkieParisExpIndependence`.

## Architecture

1. **Section 1 — Abstract Length-Tracked Framework (`FinitisticProofSystem`) & Pudlák's Theorem:**
   - Defines `FinitisticProofSystem`, capturing any consistent proof system `T` equipped with
     formula length `formLen`, bounded provability `ProvLe φ m`, logarithmic-size finitistic
     consistency statements `Con_T(n) := ¬ Prf_T(⌈⊥⌉, binNum n)`, efficient diagonalization
     (`δ_k ↔ ¬ Prf_T(⌈δ_k⌉, binNum k)` in `O(log k)` length), and length-tracked
     Pudlák–Hilbert–Bernays–Löb derivability conditions.
   - Proves **Theorem 2 (`pudlak_con_n_length_lower_bound` & `pudlak_con_n_exponential_in_sentence_size`,
     `[propext, Quot.sound]`)**: there exist explicit constants `C_T ≥ 1`, `N_0` such that for every
     `n ≥ N_0` and every `T`-proof of `Con_T(n)` of length `m`, `n ≤ C_T * m` (hence `m ≥ n / C_T`,
     beating every polynomial in `|Con_T(n)| = O(log n)`).
   - Proves **Theorem 3 (`godel_pudlak_exponential_speedup`, `[propext, Quot.sound]`)**: any
     extension `T'` proving `Con_T(n)` in `O(log n)` length achieves an exponential proof-length
     speedup over `T` on the `O(log n)`-size family `{Con_T(n)}`.
   - Proves **Theorem 4 (`godel_second_incompleteness_from_pudlak`, `[propext, Quot.sound]`)**:
     unbounded consistency `∀x, Con_T(x)` is unprovable in `T` as a direct corollary of the
     `O(log n)` vs. `Ω(n)` length separation.
2. **Section 2 — Concrete Syntactic Binary-Numeral Reflection System (`ReflProof` & `ReflProofPlusCon`):**
   - Constructs efficient binary numerals `binNum n` of exact syntactic length `bitLen n + 1`
     (`evalBinTerm ρ (binNum n) = n`), first-order reflection formulas `ReflForm`, an injective
     computable Gödel numbering `encodeForm` (`encodeForm_injective`), and an explicit length-tracked
     Hilbert proof calculus `ReflProof φ m` whose axioms charge full syntactic formula length.
   - Proves choice-free standard-model soundness (`reflProof_sound`), unconditional consistency
     (`reflProof_consistent`), the concrete efficient diagonal lemma (`efficient_diagonal_lemma`),
     and verifies every length-tracked Pudlák–Hilbert–Bernays derivability condition to instantiate
     `reflProofSystem : FinitisticProofSystem`.
   - Defines the extended theory `ReflProofPlusCon` (`T + ∀x, Con_T(x)`), proves its soundness
     (`reflProofPlusCon_sound`) and `O(log n)` proof-length upper bound
     (`t_plus_con_proves_con_n_in_log_length`), and instantiates Pudlák's `Ω(n)` lower bound,
     Gödel–Pudlák exponential speedup, and Second Incompleteness unconditionally on `ReflProof`.
3. **Section 3 — Computable `Peano` Finitistic Consistency Bridge & Unified Grand Synthesis:**
   - Defines the primitive-recursive finitistic consistency checker `peanoConRec n` directly over
     `PNP.ComputablePeanoProof.checkProofPeanoNat`, proving `peanoConRec_primrec` and exact
     equivalence with absence of `Peano` refutations of code `≤ n` (`peanoConRec_iff_no_short_proof`).
   - Proves `s12_cannot_prove_unbounded_con` and bundles Wilkie–Paris (`S¹₂ ⊬ Exp`),
     `S¹₂ ⊊ S¹₂ + Exp`, `O(k)` vs. `≥ 2^k` cut-elimination speedup, Pudlák's `Ω(n)` finitistic
     consistency lower bound, Gödel–Pudlák exponential speedup, and Second Incompleteness into
     `wilkie_paris_pudlak_grand_synthesis` (`[propext, Quot.sound]`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PudlakFinitisticConsistencyBounds

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination
open PNP.WilkieParisExpIndependence

/-! ## Section 1: Abstract `FinitisticProofSystem`, Pudlák `Ω(n)` Bound, & Gödel–Pudlák Speedup -/

/-- Abstract sequential proof-length framework capturing any consistent formal theory `T` with
efficient binary numerals (`|Con_T(n)| = O(log n)`), efficient diagonalization
(`δ_k ↔ ¬ Prf_T(⌈δ_k⌉, binNum k)` in `O(log k)` proof length), and length-tracked
Pudlák–Hilbert–Bernays–Löb derivability conditions. -/
structure FinitisticProofSystem where
  -- Syntactic formula type of the theory.
  Form : Type
  -- Syntactic symbol length of a formula.
  formLen : Form → Nat
  -- Falsum sentence `⊥`.
  bot : Form
  -- Negation connective `¬ φ`.
  neg : Form → Form
  -- Implication connective `φ → ψ`.
  impl : Form → Form → Form
  -- Conjunction connective `φ ∧ ψ`.
  conj : Form → Form → Form
  -- Internalized bounded provability sentence `Prf_T(⌈φ⌉, binNum k)`.
  prfSent : Form → Nat → Form
  -- Universal consistency sentence `∀x, Con_T(x)`.
  allCon : Form
  -- Length-bounded provability relation `T ⊢_{≤ m} φ`.
  ProvLe : Form → Nat → Prop
  -- Monotonicity of length-bounded provability in the proof-length bound.
  provLe_mono : ∀ {φ m₁ m₂}, m₁ ≤ m₂ → ProvLe φ m₁ → ProvLe φ m₂
  -- Consistency of `T`: falsum has no proof of any length.
  consistent : ∀ m, ¬ ProvLe bot m
  -- Modus ponens adds proof lengths up to a constant overhead.
  mp_le : ∀ {φ ψ m₁ m₂}, ProvLe (impl φ ψ) m₁ → ProvLe φ m₂ → ProvLe ψ (m₁ + m₂ + 1)
  -- Negation elimination (`¬φ` and `φ` yield `⊥`).
  negElim_le : ∀ {φ m₁ m₂}, ProvLe (neg φ) m₁ → ProvLe φ m₂ → ProvLe bot (m₁ + m₂ + 1)
  -- Overhead constant for propositional combinators (`id`, `const`, `conjE`, `syl`, `contrapose`, `pairImp`).
  cProp : Nat
  -- Conjunction left projection with `O(|φ| + |ψ|)` overhead.
  conjE1_le : ∀ {φ ψ m}, ProvLe (conj φ ψ) m →
      ProvLe φ (m + cProp * (formLen φ + formLen ψ + 1))
  -- Conjunction right projection with `O(|φ| + |ψ|)` overhead.
  conjE2_le : ∀ {φ ψ m}, ProvLe (conj φ ψ) m →
      ProvLe ψ (m + cProp * (formLen φ + formLen ψ + 1))
  -- Identity implication `φ → φ` has length `O(|φ|)`.
  idImp_le : ∀ φ, ProvLe (impl φ φ) (cProp * (formLen φ + 1))
  -- Weakening an already-proved formula `ψ` to `φ → ψ`.
  constImp_le : ∀ {φ ψ m}, ProvLe ψ m →
      ProvLe (impl φ ψ) (m + cProp * (formLen φ + formLen ψ + 1))
  -- Implication transitivity (`φ → ψ` and `ψ → χ` yield `φ → χ`).
  syl_le : ∀ {φ ψ χ m₁ m₂}, ProvLe (impl φ ψ) m₁ → ProvLe (impl ψ χ) m₂ →
      ProvLe (impl φ χ) (m₁ + m₂ + cProp * (formLen φ + formLen ψ + formLen χ + 1))
  -- Contraposition (`φ → ψ` yields `¬ψ → ¬φ`).
  contrapose_le : ∀ {φ ψ m}, ProvLe (impl φ ψ) m →
      ProvLe (impl (neg ψ) (neg φ)) (m + cProp * (formLen φ + formLen ψ + 1))
  -- Conjunction pairing under a shared antecedent (`φ → ψ` and `φ → χ` yield `φ → ψ ∧ χ`).
  pairImp_le : ∀ {φ ψ χ m₁ m₂}, ProvLe (impl φ ψ) m₁ → ProvLe (impl φ χ) m₂ →
      ProvLe (impl φ (conj ψ χ)) (m₁ + m₂ + cProp * (formLen φ + formLen ψ + formLen χ + 1))
  -- Linear length multiplier for `neg φ`.
  cNegLen : Nat
  -- `neg φ` grows at most linearly in `formLen φ`.
  neg_len : ∀ φ, formLen (neg φ) ≤ cNegLen * (formLen φ + 1)
  -- Linear length multiplier for `impl φ ψ`.
  cImplLen : Nat
  -- `impl φ ψ` grows at most linearly in `formLen φ + formLen ψ`.
  impl_len : ∀ φ ψ, formLen (impl φ ψ) ≤ cImplLen * (formLen φ + formLen ψ + 1)
  -- Linear length multiplier for `conj φ ψ`.
  cConjLen : Nat
  -- `conj φ ψ` grows at most linearly in `formLen φ + formLen ψ`.
  conj_len : ∀ φ ψ, formLen (conj φ ψ) ≤ cConjLen * (formLen φ + formLen ψ + 1)
  -- Linear length multiplier for `prfSent φ k`.
  cPrfLen : Nat
  -- `prfSent φ k` has length `O(bitLen k + 1 + formLen φ)` (efficient binary numerals).
  prfSent_len : ∀ φ k, formLen (prfSent φ k) ≤ cPrfLen * (bitLen k + 1 + formLen φ)
  -- Proof-length constant for internalized bound monotonicity of `prfSent`.
  cMono : Nat
  -- Monotonicity of `Prf_T(⌈φ⌉, ·)` in `O(bitLen k₂ + 1 + formLen φ)` proof length.
  prf_mono : ∀ φ k₁ k₂, k₁ ≤ k₂ →
      ProvLe (impl (prfSent φ k₁) (prfSent φ k₂)) (cMono * (bitLen k₂ + 1 + formLen φ))
  -- Linear multiplier for length-tracked Σ₁-completeness (L-HBL1).
  cProvMul : Nat
  -- Additive constant for length-tracked Σ₁-completeness (L-HBL1).
  cProvAdd : Nat
  -- Positivity of `cProvMul`.
  cProvMul_pos : 1 ≤ cProvMul
  -- Length-Tracked HBL1 (External Σ₁-Completeness):
  -- if `T ⊢_{≤ k} φ`, then `T ⊢_{≤ cProvMul * k + cProvAdd} Prf_T(⌈φ⌉, binNum k)`.
  hbl1_ext : ∀ {φ k}, ProvLe φ k → ProvLe (prfSent φ k) (cProvMul * k + cProvAdd)
  -- Multiplier for internalized Modus Ponens output bound (L-HBL2).
  cMPMul : Nat
  -- Additive constant for internalized Modus Ponens output bound (L-HBL2).
  cMPAdd : Nat
  -- Proof-length constant for internalized Modus Ponens (L-HBL2).
  cMPProof : Nat
  -- Positivity of `cMPMul`.
  cMPMul_pos : 1 ≤ cMPMul
  -- Length-Tracked HBL2 (Internalized Modus Ponens):
  -- `T` proves `Prf_T(⌈φ → ψ⌉, k₁) ∧ Prf_T(⌈φ⌉, k₂) → Prf_T(⌈ψ⌉, cMPMul * (k₁ + k₂) + cMPAdd)`
  -- in length `O(bitLen (k₁ + k₂) + formLen φ + formLen ψ)`.
  hbl2_mp : ∀ φ ψ k₁ k₂,
      ProvLe (impl (conj (prfSent (impl φ ψ) k₁) (prfSent φ k₂))
        (prfSent ψ (cMPMul * (k₁ + k₂) + cMPAdd)))
        (cMPProof * (bitLen (k₁ + k₂) + 1 + formLen φ + formLen ψ))
  -- Multiplier for internalized contradiction composition.
  cContraMul : Nat
  -- Additive constant for internalized contradiction composition.
  cContraAdd : Nat
  -- Proof-length constant for internalized contradiction composition.
  cContraProof : Nat
  -- Positivity of `cContraMul`.
  cContraMul_pos : 1 ≤ cContraMul
  -- Length-Tracked HBL2-Contradiction:
  -- `T` proves `Prf_T(⌈φ⌉, k) ∧ Prf_T(⌈¬φ⌉, k) → Prf_T(⌈⊥⌉, cContraMul * k + cContraAdd)`
  -- in length `O(bitLen k + formLen φ)`.
  hbl2_contra : ∀ φ k,
      ProvLe (impl (conj (prfSent φ k) (prfSent (neg φ) k))
        (prfSent bot (cContraMul * k + cContraAdd)))
        (cContraProof * (bitLen k + 1 + formLen φ))
  -- Proof-length constant for internalized Σ₁-completeness (L-HBL3).
  cIntProof : Nat
  -- Length-Tracked HBL3 (Internalized Provable Provability):
  -- `T` proves `Prf_T(⌈φ⌉, k) → Prf_T(⌈Prf_T(⌈φ⌉, k)⌉, cProvMul * k + cProvAdd)`
  -- in length `O(bitLen k + formLen φ)`.
  hbl3_int : ∀ φ k,
      ProvLe (impl (prfSent φ k) (prfSent (prfSent φ k) (cProvMul * k + cProvAdd)))
        (cIntProof * (bitLen k + 1 + formLen φ))
  -- Efficient diagonal sentence family `δ_k ↔ ¬ Prf_T(⌈δ_k⌉, binNum k)`.
  diagSent : Nat → Form
  -- Size constant for `diagSent k`.
  dSize : Nat
  -- Proof-length constant for the diagonal fixed-point equivalence.
  dProof : Nat
  -- Syntactic length of `δ_k` is `O(bitLen k + 1)`.
  diag_size : ∀ k, formLen (diagSent k) ≤ dSize * (bitLen k + 1)
  -- `T` proves `δ_k ↔ ¬ Prf_T(⌈δ_k⌉, binNum k)` in length `O(bitLen k + 1)`.
  diag_equiv : ∀ k,
      ProvLe
        (conj (impl (diagSent k) (neg (prfSent (diagSent k) k)))
              (impl (neg (prfSent (diagSent k) k)) (diagSent k)))
        (dProof * (bitLen k + 1))
  -- Instantiation overhead constant for `allCon → Con_T(n)`.
  cInst : Nat
  -- Universal instantiation of `∀x, Con_T(x)` at `binNum n` takes `O(bitLen n + 1)` extra length.
  allCon_inst : ∀ m n, ProvLe allCon m → ProvLe (neg (prfSent bot n)) (m + cInst * (bitLen n + 1))

/-- Finitistic consistency sentence `Con_T(n) := ¬ Prf_T(⌈⊥⌉, binNum n)` of a
`FinitisticProofSystem`. -/
def FinitisticProofSystem.conSent (S : FinitisticProofSystem) (n : Nat) : S.Form :=
  S.neg (S.prfSent S.bot n)

private theorem nat_lt_two_pow_self : ∀ t : Nat, t < 2 ^ t
  | 0 => Nat.zero_lt_one
  | t + 1 => by
      have ih := nat_lt_two_pow_self t
      have hpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega

private theorem le_mul_succ (a m : Nat) : a ≤ a * (m + 1) :=
  Nat.le_trans (by rw [Nat.mul_one]) (Nat.mul_le_mul_left a (Nat.succ_pos m))

private theorem add_le_mul_succ (a m : Nat) : a + (m + 1) ≤ (a + 1) * (m + 1) := by
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_right (le_mul_succ a m) (m + 1)

private theorem bitLen_mul_add_le (a b k : Nat) :
    bitLen (a * k + b) ≤ (a + b + 1) * (bitLen k + 1) := by
  have hk : k < 2 ^ bitLen k := lt_two_pow_bitLen k
  have hpow : 1 ≤ 2 ^ bitLen k := Nat.one_le_two_pow
  have hbound : a * k + b < 2 ^ (a + b + bitLen k + 1) := by
    have hlt_ab : a + b < 2 ^ (a + b) := nat_lt_two_pow_self (a + b)
    have hmul1 : a * k + b ≤ (a + b) * 2 ^ bitLen k := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left a (Nat.le_of_lt hk))
        (Nat.le_trans (by rw [Nat.mul_one]) (Nat.mul_le_mul_left b hpow))
    have hmul2 : (a + b) * 2 ^ bitLen k < 2 ^ (a + b) * 2 ^ bitLen k :=
      Nat.mul_lt_mul_of_pos_right hlt_ab (Nat.two_pow_pos (bitLen k))
    rw [← Nat.pow_add] at hmul2
    exact Nat.lt_of_le_of_lt hmul1
      (Nat.lt_of_lt_of_le hmul2 (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_succ _)))
  have hbl : bitLen (a * k + b) ≤ a + b + bitLen k + 1 := bitLen_le_iff_lt_two_pow.mpr hbound
  have hmul3 : a + b + (bitLen k + 1) ≤ (a + b + 1) * (bitLen k + 1) :=
    add_le_mul_succ (a + b) (bitLen k)
  omega

/-- Every finitistic consistency sentence `Con_T(n)` has logarithmic syntactic length
`O(bitLen n + 1)`. -/
theorem FinitisticProofSystem.conSent_len (S : FinitisticProofSystem) :
    ∃ C : Nat, ∀ n : Nat, S.formLen (S.conSent n) ≤ C * (bitLen n + 1) := by
  refine ⟨S.cNegLen * (S.cPrfLen * (S.formLen S.bot + 1) + 1), fun n => ?_⟩
  have h1 : S.formLen (S.conSent n) ≤ S.cNegLen * (S.formLen (S.prfSent S.bot n) + 1) :=
    S.neg_len (S.prfSent S.bot n)
  have h2 : S.formLen (S.prfSent S.bot n) ≤ S.cPrfLen * (bitLen n + 1 + S.formLen S.bot) :=
    S.prfSent_len S.bot n
  have h3 : bitLen n + 1 + S.formLen S.bot ≤ (S.formLen S.bot + 1) * (bitLen n + 1) := by
    have := add_le_mul_succ (S.formLen S.bot) (bitLen n); omega
  have h4 : S.formLen (S.prfSent S.bot n) + 1 ≤
      (S.cPrfLen * (S.formLen S.bot + 1) + 1) * (bitLen n + 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    have h2' := Nat.le_trans h2 (Nat.mul_le_mul_left S.cPrfLen h3)
    omega
  exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left S.cNegLen h4)
    (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))

private theorem mul_le_mul_add_right (a b L : Nat) (h : 1 ≤ L) :
    a * L + b ≤ (a + b) * L := by
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_trans (by rw [Nat.mul_one]) (Nat.mul_le_mul_left b h)) (a * L)

/-- **Core Pudlák (1986) Linear-Bound Lemma (`pudlak_core_step`, `[propext, Quot.sound]`):**
From any `T`-proof of `Con_T(n)` of length `m` together with a linear threshold `A * k + B ≤ n`,
produces `T`-proofs of both the diagonal sentence `δ_k` and `¬ Prf_T(⌈δ_k⌉, k)` of length
`m + C_extra * (bitLen n + 1)`. -/
theorem pudlak_core_step (S : FinitisticProofSystem) :
    ∃ A B C_extra : Nat, 1 ≤ A ∧
      ∀ n k m : Nat, A * k + B ≤ n → S.ProvLe (S.conSent n) m →
        S.ProvLe (S.diagSent k) (m + C_extra * (bitLen n + 1)) ∧
        S.ProvLe (S.neg (S.prfSent (S.diagSent k) k)) (m + C_extra * (bitLen n + 1)) := by
  -- Step 0: Assemble explicit linear coefficients for formula lengths in `L = bitLen k + 1`.
  let cδ := S.dSize
  let cP := S.cPrfLen * (cδ + 1)
  let cNP := S.cNegLen * (cP + 1)
  let cImp := S.cImplLen * (cδ + cNP + 1)
  -- Proof length coefficient for `dFwd : δ_k → ¬P` and `dBwd : ¬P → δ_k`:
  let cFwd := S.dProof + S.cProp * (2 * cImp + 1)
  -- Linear bound for `K₁ = cMPMul * (cFwd * (bitLen k + 1) + k) + cMPAdd`:
  let A1 := Nat.max (S.cMPMul * (cFwd + 1)) S.cProvMul
  let B1 := Nat.max (S.cMPMul * cFwd + S.cMPAdd) S.cProvAdd
  let A := S.cContraMul * A1
  let B := S.cContraMul * B1 + S.cContraAdd
  have hA1_pos : 1 ≤ A1 := Nat.le_trans S.cProvMul_pos (Nat.le_max_right _ _)
  have hA_pos : 1 ≤ A := by
    have h1 := S.cContraMul_pos
    simpa only [Nat.one_mul] using Nat.mul_le_mul h1 hA1_pos
  -- Uniform linear-in-`L` (`L = bitLen n + 1 ≥ bitLen k + 1`) upper bounds on all intermediate
  -- formula sizes and proof lengths.
  let cK1bit := cFwd + 2
  let cKbit := A1 + B1 + 1
  let cPFwd := S.cPrfLen * (cK1bit + cImp + 1)
  let cConj1 := S.cConjLen * (cPFwd + cP + 1)
  let cPNP1 := S.cPrfLen * (S.cMPMul * (cFwd + 1) + S.cMPMul * cFwd + S.cMPAdd + 1 + cNP + 1)
  let cPP2 := S.cPrfLen * (S.cProvMul + S.cProvAdd + 1 + cP + 1)
  let cPNPK := S.cPrfLen * (cKbit + cNP + 1)
  let cPPK := S.cPrfLen * (cKbit + cP + 1)
  let cConj2 := S.cConjLen * (cPPK + cPNPK + 1)
  let cBot := S.formLen S.bot + 1
  let cPBotK := S.cPrfLen * (A + B + 1 + cBot)
  let cPBotN := S.cPrfLen * (1 + cBot)
  -- Proof-length budgets (multiplied by `L_n = bitLen n + 1`):
  let L_prfFwd := S.cProvMul * cFwd + S.cProvAdd
  let L_c1 := L_prfFwd + S.cProp * (cP + cPFwd + 1)
  let L_id := S.cProp * (cP + 1)
  let L_pair1 := L_c1 + L_id + S.cProp * (cP + cPFwd + cP + 1)
  let L_mp := S.cMPProof * (cK1bit + 1 + cδ + cNP)
  let L_toNP1 := L_pair1 + L_mp + S.cProp * (cP + cConj1 + cPNP1 + 1)
  let L_toNPK := L_toNP1 + S.cMono * (cKbit + 1 + cNP) + S.cProp * (cP + cPNP1 + cPNPK + 1)
  let L_toPP2 := S.cIntProof * (1 + cδ)
  let L_toPPK := L_toPP2 + S.cMono * (cKbit + 1 + cP) + S.cProp * (cP + cPP2 + cPPK + 1)
  let L_pair2 := L_toPPK + L_toNPK + S.cProp * (cP + cPPK + cPNPK + 1)
  let L_contra := S.cContraProof * (cKbit + 1 + cP)
  let L_toBotK := L_pair2 + L_contra + S.cProp * (cP + cConj2 + cPBotK + 1)
  let L_toBotN := L_toBotK + S.cMono * (1 + cBot) + S.cProp * (cP + cPBotK + cPBotN + 1)
  let L_cp := L_toBotN + S.cProp * (cP + cPBotN + 1)
  let C_extra := L_cp + cFwd + 2
  refine ⟨A, B, C_extra, hA_pos, fun n k m hAnB hCon => ?_⟩
  -- Key bit-length monotonicity: `k ≤ n`, so `L_k ≤ L_n`.
  have hk_le_n : k ≤ n := by
    have : 1 * k ≤ A * k := Nat.mul_le_mul_right k hA_pos
    omega
  set Lk := bitLen k + 1
  set Ln := bitLen n + 1
  have hLk_pos : 1 ≤ Lk := Nat.succ_pos _
  have hLn_pos : 1 ≤ Ln := Nat.succ_pos _
  have hLk_le_Ln : Lk ≤ Ln := Nat.add_le_add_right (bitLen_mono hk_le_n) 1
  -- Shorthand formulas for parameter `k`:
  set δ := S.diagSent k
  set P := S.prfSent δ k
  set nP := S.neg P
  -- Formula length bounds in terms of `Lk` (and hence `Ln`):
  have hlen_δ : S.formLen δ ≤ cδ * Lk := S.diag_size k
  have hlen_P : S.formLen P ≤ cP * Lk := by
    have h1 := S.prfSent_len δ k
    have h2 : bitLen k + 1 + S.formLen δ ≤ (cδ + 1) * Lk := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left S.cPrfLen h2)
      (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
  have hlen_nP : S.formLen nP ≤ cNP * Lk := by
    have h1 := S.neg_len P
    have h2 : S.formLen P + 1 ≤ (cP + 1) * Lk := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left S.cNegLen h2)
      (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
  have hlen_imp1 : S.formLen (S.impl δ nP) ≤ cImp * Lk := by
    have h1 := S.impl_len δ nP
    have h2 : S.formLen δ + S.formLen nP + 1 ≤ (cδ + cNP + 1) * Lk := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left S.cImplLen h2)
      (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
  have hlen_imp2 : S.formLen (S.impl nP δ) ≤ cImp * Lk := by
    have h1 := S.impl_len nP δ
    have h2 : S.formLen nP + S.formLen δ + 1 ≤ (cδ + cNP + 1) * Lk := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left S.cImplLen h2)
      (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
  -- Step 1: Extract `dFwd : δ → ¬P` and `dBwd : ¬P → δ` of length `≤ cFwd * Lk`.
  have hFwd_len : S.dProof * Lk + S.cProp * (S.formLen (S.impl δ nP) + S.formLen (S.impl nP δ) + 1) ≤
      cFwd * Lk := by
    have hsum : S.formLen (S.impl δ nP) + S.formLen (S.impl nP δ) + 1 ≤ (2 * cImp + 1) * Lk := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.two_mul]; omega
    have hmul : S.cProp * (S.formLen (S.impl δ nP) + S.formLen (S.impl nP δ) + 1) ≤
        (S.cProp * (2 * cImp + 1)) * Lk := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left S.cProp hsum
    dsimp only [cFwd]; rw [Nat.add_mul]; omega
  have dFwd : S.ProvLe (S.impl δ nP) (cFwd * Lk) :=
    S.provLe_mono hFwd_len (S.conjE1_le (S.diag_equiv k))
  have dBwd : S.ProvLe (S.impl nP δ) (cFwd * Lk) :=
    S.provLe_mono hFwd_len (S.conjE2_le (S.diag_equiv k))
  -- Step 2: Internalize `dFwd` via HBL1 + HBL2 to derive `P → Prf_T(⌈¬P⌉, K₁)`.
  set kFwd := cFwd * Lk
  set K1 := S.cMPMul * (kFwd + k) + S.cMPAdd
  set K2 := S.cProvMul * k + S.cProvAdd
  set K := Nat.max K1 K2
  have hkFwd_le : kFwd ≤ cFwd * k + cFwd := by
    have hbl : bitLen k ≤ k := bitLen_le_self k
    dsimp only [kFwd, Lk]
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left cFwd hbl) cFwd
  have hK1_le : K1 ≤ A1 * k + B1 := by
    have hsum : kFwd + k ≤ (cFwd + 1) * k + cFwd := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h1 : S.cMPMul * (kFwd + k) + S.cMPAdd ≤
        (S.cMPMul * (cFwd + 1)) * k + (S.cMPMul * cFwd + S.cMPAdd) := by
      have hm := Nat.mul_le_mul_left S.cMPMul hsum
      have heq : S.cMPMul * ((cFwd + 1) * k + cFwd) =
          (S.cMPMul * (cFwd + 1)) * k + S.cMPMul * cFwd := by
        rw [Nat.mul_add, ← Nat.mul_assoc]
      omega
    have hA1 : S.cMPMul * (cFwd + 1) ≤ A1 := Nat.le_max_left _ _
    have hB1 : S.cMPMul * cFwd + S.cMPAdd ≤ B1 := Nat.le_max_left _ _
    exact Nat.le_trans h1 (Nat.add_le_add (Nat.mul_le_mul_right k hA1) hB1)
  have hK2_le : K2 ≤ A1 * k + B1 :=
    Nat.add_le_add (Nat.mul_le_mul_right k (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
  have hK_le : K ≤ A1 * k + B1 := Nat.max_le.mpr ⟨hK1_le, hK2_le⟩
  have hK1_bit : bitLen (kFwd + k) ≤ cK1bit * Lk := by
    have h1 : kFwd + k ≤ (cFwd + 1) * k + cFwd := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : bitLen (kFwd + k) ≤ bitLen ((cFwd + 1) * k + cFwd) := bitLen_mono h1
    have h3 : bitLen (kFwd + k) ≤ bitLen ((cFwd + 1) * k + cFwd) := h2
    -- Note: `kFwd ≤ cFwd * Lk`, so `kFwd + k ≤ (cFwd + 1) * k + cFwd` has bitLen `≤ (2 * cFwd + 2) * Lk`.
    -- Actually `kFwd ≤ cFwd * Lk` gives `kFwd + k ≤ (cFwd + 1) * (2 ^ bitLen k)` directly!
    have hlt_k : k < 2 ^ bitLen k := lt_two_pow_bitLen k
    have hpow : 1 ≤ 2 ^ bitLen k := Nat.one_le_two_pow
    have hLk_lt : Lk ≤ 2 ^ bitLen k := by
      have : bitLen k < 2 ^ bitLen k := nat_lt_two_pow_self (bitLen k)
      omega
    have hsum_lt : kFwd + k < 2 ^ (cFwd + 1 + bitLen k + 1) := by
      have h1' : kFwd + k ≤ (cFwd + 1) * 2 ^ bitLen k := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left cFwd hLk_lt) (Nat.le_of_lt hlt_k)
      have h2' : (cFwd + 1) * 2 ^ bitLen k < 2 ^ (cFwd + 1) * 2 ^ bitLen k :=
        Nat.mul_lt_mul_of_pos_right (nat_lt_two_pow_self (cFwd + 1)) (Nat.two_pow_pos (bitLen k))
      rw [← Nat.pow_add] at h2'
      exact Nat.lt_of_le_of_lt h1'
        (Nat.lt_of_lt_of_le h2' (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_succ _)))
    have hbl := bitLen_le_iff_lt_two_pow.mpr hsum_lt
    have hmul := add_le_mul_succ (cFwd + 1) (bitLen k)
    have heq : cFwd + 1 + 1 = cFwd + 2 := by omega
    rw [heq] at hmul
    dsimp only [cK1bit, Lk]; omega
  have hK_bit : bitLen K ≤ cKbit * Lk :=
    Nat.le_trans (bitLen_mono hK_le) (bitLen_mul_add_le A1 B1 k)
  have hK1_len_bit : bitLen K1 ≤ (S.cMPMul * (cFwd + 1) + S.cMPMul * cFwd + S.cMPAdd + 1) * Lk := by
    have hK1_le' : K1 ≤ (S.cMPMul * (cFwd + 1)) * k + (S.cMPMul * cFwd + S.cMPAdd) := by
      have hsum : kFwd + k ≤ (cFwd + 1) * k + cFwd := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hm := Nat.mul_le_mul_left S.cMPMul hsum
      have heq : S.cMPMul * ((cFwd + 1) * k + cFwd) =
          (S.cMPMul * (cFwd + 1)) * k + S.cMPMul * cFwd := by
        rw [Nat.mul_add, ← Nat.mul_assoc]
      omega
    have h := Nat.le_trans (bitLen_mono hK1_le')
      (bitLen_mul_add_le (S.cMPMul * (cFwd + 1)) (S.cMPMul * cFwd + S.cMPAdd) k)
    simpa only [Nat.add_assoc] using h
  have hK2_len_bit : bitLen K2 ≤ (S.cProvMul + S.cProvAdd + 1) * Lk :=
    bitLen_mul_add_le S.cProvMul S.cProvAdd k
  -- Lengths of `Prf(δ → ¬P, kFwd)`, `Prf(¬P, K1)`, `Prf(P, K2)`, `Prf(¬P, K)`, `Prf(P, K)`:
  have hlen_PFwd : S.formLen (S.prfSent (S.impl δ nP) kFwd) ≤ cPFwd * Lk := by
    have h1 := S.prfSent_len (S.impl δ nP) kFwd
    have hbl : bitLen kFwd ≤ cK1bit * Lk := Nat.le_trans (bitLen_mono (Nat.le_add_right kFwd k)) hK1_bit
    have h2 : bitLen kFwd + 1 + S.formLen (S.impl δ nP) ≤ (cK1bit + cImp + 1) * Lk := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left S.cPrfLen h2)
      (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
  have hlen_Conj1 : S.formLen (S.conj (S.prfSent (S.impl δ nP) kFwd) P) ≤ cConj1 * Lk := by
    have h1 := S.conj_len (S.prfSent (S.impl δ nP) kFwd) P
    have h2 : S.formLen (S.prfSent (S.impl δ nP) kFwd) + S.formLen P + 1 ≤ (cPFwd + cP + 1) * Lk := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left S.cConjLen h2)
      (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
  have hlen_PNP1 : S.formLen (S.prfSent nP K1) ≤ cPNP1 * Lk := by
    have h1 := S.prfSent_len nP K1
    have h2 : bitLen K1 + 1 + S.formLen nP ≤
        (S.cMPMul * (cFwd + 1) + S.cMPMul * cFwd + S.cMPAdd + 1 + cNP + 1) * Lk := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left S.cPrfLen h2)
      (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
  have hlen_PP2 : S.formLen (S.prfSent P K2) ≤ cPP2 * Lk := by
    have h1 := S.prfSent_len P K2
    have h2 : bitLen K2 + 1 + S.formLen P ≤ (S.cProvMul + S.cProvAdd + 1 + cP + 1) * Lk := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left S.cPrfLen h2)
      (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
  have hlen_PNPK : S.formLen (S.prfSent nP K) ≤ cPNPK * Lk := by
    have h1 := S.prfSent_len nP K
    have h2 : bitLen K + 1 + S.formLen nP ≤ (cKbit + cNP + 1) * Lk := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left S.cPrfLen h2)
      (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
  have hlen_PPK : S.formLen (S.prfSent P K) ≤ cPPK * Lk := by
    have h1 := S.prfSent_len P K
    have h2 : bitLen K + 1 + S.formLen P ≤ (cKbit + cP + 1) * Lk := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left S.cPrfLen h2)
      (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
  have hlen_Conj2 : S.formLen (S.conj (S.prfSent P K) (S.prfSent nP K)) ≤ cConj2 * Lk := by
    have h1 := S.conj_len (S.prfSent P K) (S.prfSent nP K)
    have h2 : S.formLen (S.prfSent P K) + S.formLen (S.prfSent nP K) + 1 ≤ (cPPK + cPNPK + 1) * Lk := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left S.cConjLen h2)
      (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
  -- Build `d1 : P → Prf(¬P, K)` of length `≤ L_toNPK * Lk`.
  have dPrfFwd : S.ProvLe (S.prfSent (S.impl δ nP) kFwd) (L_prfFwd * Lk) :=
    S.provLe_mono (by
      conv_rhs => dsimp only [L_prfFwd]; rw [Nat.add_mul, Nat.mul_assoc]
      exact Nat.add_le_add_left (le_mul_succ S.cProvAdd (bitLen k)) _)
      (S.hbl1_ext dFwd)
  have dConst1 : S.ProvLe (S.impl P (S.prfSent (S.impl δ nP) kFwd)) (L_c1 * Lk) :=
    S.provLe_mono (by
      conv_rhs => dsimp only [L_c1]; rw [Nat.add_mul, Nat.mul_assoc]
      have hsum : S.formLen P + S.formLen (S.prfSent (S.impl δ nP) kFwd) + 1 ≤ (cP + cPFwd + 1) * Lk := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      exact Nat.add_le_add_left (Nat.mul_le_mul_left S.cProp hsum) _)
      (S.constImp_le dPrfFwd)
  have dId : S.ProvLe (S.impl P P) (L_id * Lk) :=
    S.provLe_mono (by
      conv_rhs => dsimp only [L_id]; rw [Nat.mul_assoc]
      have hsum : S.formLen P + 1 ≤ (cP + 1) * Lk := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.mul_le_mul_left S.cProp hsum)
      (S.idImp_le P)
  have dPair1 : S.ProvLe (S.impl P (S.conj (S.prfSent (S.impl δ nP) kFwd) P)) (L_pair1 * Lk) :=
    S.provLe_mono (by
      have hsum : S.formLen P + S.formLen (S.prfSent (S.impl δ nP) kFwd) + S.formLen P + 1 ≤
          (cP + cPFwd + cP + 1) * Lk := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      have hmul := Nat.mul_le_mul_left S.cProp hsum
      have heq : L_pair1 * Lk = L_c1 * Lk + L_id * Lk + S.cProp * ((cP + cPFwd + cP + 1) * Lk) := by
        dsimp only [L_pair1]; rw [Nat.add_mul, Nat.add_mul]; simp only [Nat.mul_assoc]
      omega)
      (S.pairImp_le dConst1 dId)
  have dMP : S.ProvLe (S.impl (S.conj (S.prfSent (S.impl δ nP) kFwd) P) (S.prfSent nP K1))
      (L_mp * Lk) :=
    S.provLe_mono (by
      conv_rhs => dsimp only [L_mp]; rw [Nat.mul_assoc]
      have hsum : bitLen (kFwd + k) + 1 + S.formLen δ + S.formLen nP ≤
          (cK1bit + 1 + cδ + cNP) * Lk := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      exact Nat.mul_le_mul_left S.cMPProof hsum)
      (S.hbl2_mp δ nP kFwd k)
  have dToNP1 : S.ProvLe (S.impl P (S.prfSent nP K1)) (L_toNP1 * Lk) :=
    S.provLe_mono (by
      have hsum : S.formLen P + S.formLen (S.conj (S.prfSent (S.impl δ nP) kFwd) P) +
          S.formLen (S.prfSent nP K1) + 1 ≤ (cP + cConj1 + cPNP1 + 1) * Lk := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      have hmul := Nat.mul_le_mul_left S.cProp hsum
      have heq : L_toNP1 * Lk = L_pair1 * Lk + L_mp * Lk + S.cProp * ((cP + cConj1 + cPNP1 + 1) * Lk) := by
        dsimp only [L_toNP1]; rw [Nat.add_mul, Nat.add_mul]; simp only [Nat.mul_assoc]
      omega)
      (S.syl_le dPair1 dMP)
  have dMonoNP : S.ProvLe (S.impl (S.prfSent nP K1) (S.prfSent nP K))
      ((S.cMono * (cKbit + 1 + cNP)) * Lk) :=
    S.provLe_mono (by
      conv_rhs => rw [Nat.mul_assoc]
      have hsum : bitLen K + 1 + S.formLen nP ≤ (cKbit + 1 + cNP) * Lk := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      exact Nat.mul_le_mul_left S.cMono hsum)
      (S.prf_mono nP K1 K (Nat.le_max_left K1 K2))
  have dToNPK : S.ProvLe (S.impl P (S.prfSent nP K)) (L_toNPK * Lk) :=
    S.provLe_mono (by
      have hsum : S.formLen P + S.formLen (S.prfSent nP K1) + S.formLen (S.prfSent nP K) + 1 ≤
          (cP + cPNP1 + cPNPK + 1) * Lk := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      have hmul := Nat.mul_le_mul_left S.cProp hsum
      have heq : L_toNPK * Lk = L_toNP1 * Lk + (S.cMono * (cKbit + 1 + cNP)) * Lk +
          S.cProp * ((cP + cPNP1 + cPNPK + 1) * Lk) := by
        dsimp only [L_toNPK]; rw [Nat.add_mul, Nat.add_mul]; simp only [Nat.mul_assoc]
      omega)
      (S.syl_le dToNP1 dMonoNP)
  -- Step 3: Internalize Σ₁-completeness via HBL3 to derive `P → Prf(P, K)`.
  have dToPP2 : S.ProvLe (S.impl P (S.prfSent P K2)) (L_toPP2 * Lk) :=
    S.provLe_mono (by
      conv_rhs => dsimp only [L_toPP2]; rw [Nat.mul_assoc]
      have hsum : bitLen k + 1 + S.formLen δ ≤ (1 + cδ) * Lk := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact Nat.mul_le_mul_left S.cIntProof hsum)
      (S.hbl3_int δ k)
  have dMonoP : S.ProvLe (S.impl (S.prfSent P K2) (S.prfSent P K))
      ((S.cMono * (cKbit + 1 + cP)) * Lk) :=
    S.provLe_mono (by
      conv_rhs => rw [Nat.mul_assoc]
      have hsum : bitLen K + 1 + S.formLen P ≤ (cKbit + 1 + cP) * Lk := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      exact Nat.mul_le_mul_left S.cMono hsum)
      (S.prf_mono P K2 K (Nat.le_max_right K1 K2))
  have dToPPK : S.ProvLe (S.impl P (S.prfSent P K)) (L_toPPK * Lk) :=
    S.provLe_mono (by
      have hsum : S.formLen P + S.formLen (S.prfSent P K2) + S.formLen (S.prfSent P K) + 1 ≤
          (cP + cPP2 + cPPK + 1) * Lk := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      have hmul := Nat.mul_le_mul_left S.cProp hsum
      have heq : L_toPPK * Lk = L_toPP2 * Lk + (S.cMono * (cKbit + 1 + cP)) * Lk +
          S.cProp * ((cP + cPP2 + cPPK + 1) * Lk) := by
        dsimp only [L_toPPK]; rw [Nat.add_mul, Nat.add_mul]; simp only [Nat.mul_assoc]
      omega)
      (S.syl_le dToPP2 dMonoP)
  -- Step 4: Combine via HBL2-Contradiction to derive `P → Prf(⊥, K_bot) → Prf(⊥, n)`.
  set Kbot := S.cContraMul * K + S.cContraAdd
  have hKbot_le_AB : Kbot ≤ A * k + B := by
    have hm := Nat.mul_le_mul_left S.cContraMul hK_le
    rw [Nat.mul_add, ← Nat.mul_assoc] at hm
    dsimp only [Kbot, A, B]; omega
  have hKbot_le_n : Kbot ≤ n := Nat.le_trans hKbot_le_AB hAnB
  have hlen_PBotK : S.formLen (S.prfSent S.bot Kbot) ≤ cPBotK * Lk := by
    have h1 := S.prfSent_len S.bot Kbot
    have hbl : bitLen Kbot ≤ (A + B + 1) * Lk :=
      Nat.le_trans (bitLen_mono hKbot_le_AB) (bitLen_mul_add_le A B k)
    have h2 : bitLen Kbot + 1 + S.formLen S.bot ≤ (A + B + 1 + cBot) * Lk := by
      have hc : 1 + S.formLen S.bot ≤ cBot * Lk := by
        have hlm := le_mul_succ (S.formLen S.bot + 1) (bitLen k)
        dsimp only [cBot, Lk]; omega
      rw [Nat.add_mul]; omega
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left S.cPrfLen h2)
      (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
  have hlen_PBotN : S.formLen (S.prfSent S.bot n) ≤ cPBotN * Ln := by
    have h1 := S.prfSent_len S.bot n
    have h2 : bitLen n + 1 + S.formLen S.bot ≤ (1 + cBot) * Ln := by
      have hc := le_mul_succ cBot (bitLen n)
      rw [Nat.add_mul, Nat.one_mul]; dsimp only [cBot, Ln] at hc ⊢; omega
    exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left S.cPrfLen h2)
      (Nat.le_of_eq (Nat.mul_assoc _ _ _).symm))
  have dPair2 : S.ProvLe (S.impl P (S.conj (S.prfSent P K) (S.prfSent nP K))) (L_pair2 * Lk) :=
    S.provLe_mono (by
      conv_rhs => dsimp only [L_pair2]; rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
      have hsum : S.formLen P + S.formLen (S.prfSent P K) + S.formLen (S.prfSent nP K) + 1 ≤
          (cP + cPPK + cPNPK + 1) * Lk := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      exact Nat.add_le_add_left (Nat.mul_le_mul_left S.cProp hsum) _)
      (S.pairImp_le dToPPK dToNPK)
  have dContra : S.ProvLe (S.impl (S.conj (S.prfSent P K) (S.prfSent nP K)) (S.prfSent S.bot Kbot))
      (L_contra * Lk) :=
    S.provLe_mono (by
      conv_rhs => dsimp only [L_contra]; rw [Nat.mul_assoc]
      have hsum : bitLen K + 1 + S.formLen P ≤ (cKbit + 1 + cP) * Lk := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      exact Nat.mul_le_mul_left S.cContraProof hsum)
      (S.hbl2_contra P K)
  have dToBotK : S.ProvLe (S.impl P (S.prfSent S.bot Kbot)) (L_toBotK * Lk) :=
    S.provLe_mono (by
      have hsum : S.formLen P + S.formLen (S.conj (S.prfSent P K) (S.prfSent nP K)) +
          S.formLen (S.prfSent S.bot Kbot) + 1 ≤ (cP + cConj2 + cPBotK + 1) * Lk := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      have hmul := Nat.mul_le_mul_left S.cProp hsum
      have heq : L_toBotK * Lk = L_pair2 * Lk + L_contra * Lk +
          S.cProp * ((cP + cConj2 + cPBotK + 1) * Lk) := by
        dsimp only [L_toBotK]; rw [Nat.add_mul, Nat.add_mul]; simp only [Nat.mul_assoc]
      omega)
      (S.syl_le dPair2 dContra)
  have dMonoBot : S.ProvLe (S.impl (S.prfSent S.bot Kbot) (S.prfSent S.bot n))
      ((S.cMono * (1 + cBot)) * Ln) :=
    S.provLe_mono (by
      conv_rhs => rw [Nat.mul_assoc]
      have hsum : bitLen n + 1 + S.formLen S.bot ≤ (1 + cBot) * Ln := by
        have hc := le_mul_succ cBot (bitLen n)
        rw [Nat.add_mul, Nat.one_mul]; dsimp only [cBot, Ln] at hc ⊢; omega
      exact Nat.mul_le_mul_left S.cMono hsum)
      (S.prf_mono S.bot Kbot n hKbot_le_n)
  have dToBotN : S.ProvLe (S.impl P (S.prfSent S.bot n)) (L_toBotN * Ln) :=
    S.provLe_mono (by
      have h1 := Nat.mul_le_mul_left L_toBotK hLk_le_Ln
      have hP_Ln := Nat.le_trans hlen_P (Nat.mul_le_mul_left cP hLk_le_Ln)
      have hBK_Ln := Nat.le_trans hlen_PBotK (Nat.mul_le_mul_left cPBotK hLk_le_Ln)
      have hsum : S.formLen P + S.formLen (S.prfSent S.bot Kbot) + S.formLen (S.prfSent S.bot n) + 1 ≤
          (cP + cPBotK + cPBotN + 1) * Ln := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      have hmul := Nat.mul_le_mul_left S.cProp hsum
      have heq : L_toBotN * Ln = L_toBotK * Ln + (S.cMono * (1 + cBot)) * Ln +
          S.cProp * ((cP + cPBotK + cPBotN + 1) * Ln) := by
        dsimp only [L_toBotN]; rw [Nat.add_mul, Nat.add_mul]; simp only [Nat.mul_assoc]
      omega)
      (S.syl_le dToBotK dMonoBot)
  -- Step 5: Contrapose with `Con_T(n)` to prove `¬P` and then `δ_k`.
  have dCP : S.ProvLe (S.impl (S.conSent n) nP) (L_cp * Ln) :=
    S.provLe_mono (by
      conv_rhs => dsimp only [L_cp]; rw [Nat.add_mul, Nat.mul_assoc]
      have hP_Ln := Nat.le_trans hlen_P (Nat.mul_le_mul_left cP hLk_le_Ln)
      have hsum : S.formLen P + S.formLen (S.prfSent S.bot n) + 1 ≤ (cP + cPBotN + 1) * Ln := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      exact Nat.add_le_add_left (Nat.mul_le_mul_left S.cProp hsum) _)
      (S.contrapose_le dToBotN)
  have dNP : S.ProvLe nP (L_cp * Ln + m + 1) := S.mp_le dCP hCon
  have dDelta : S.ProvLe δ (cFwd * Lk + (L_cp * Ln + m + 1) + 1) := S.mp_le dBwd dNP
  have hLn_pos : 1 ≤ Ln := by dsimp only [Ln]; omega
  have hbound_NP : L_cp * Ln + m + 1 ≤ m + C_extra * Ln := by
    conv_rhs => dsimp only [C_extra]; rw [Nat.add_mul, Nat.add_mul]
    omega
  have hbound_Delta : cFwd * Lk + (L_cp * Ln + m + 1) + 1 ≤ m + C_extra * Ln := by
    have hcFwd_Ln := Nat.mul_le_mul_left cFwd hLk_le_Ln
    conv_rhs => dsimp only [C_extra]; rw [Nat.add_mul, Nat.add_mul]
    omega
  exact ⟨S.provLe_mono hbound_Delta dDelta, S.provLe_mono hbound_NP dNP⟩

/-- **Theorem 2 — Pudlák (1986) `Ω(n)` Finitistic Consistency Proof-Length Lower Bound
(`pudlak_con_n_length_lower_bound`, `[propext, Quot.sound]`):**
For every consistent `FinitisticProofSystem` `S`, there exist explicit constants `C_T ≥ 1` and
`N_0` such that:
1. For EVERY `n ≥ N_0` and EVERY `S`-proof of `Con_T(n)` of length `m`, **`n ≤ C_T * m`**
   (equivalently `m ≥ n / C_T`, strictly `Ω(n)`).
2. Unconditionally for ALL `n : Nat` and EVERY `S`-proof of `Con_T(n)` of length `m`,
   **`n ≤ C_T * m + N_0`**. -/
theorem pudlak_con_n_length_lower_bound (S : FinitisticProofSystem) :
    ∃ C_T N_0 : Nat, 1 ≤ C_T ∧
      (∀ n m : Nat, N_0 ≤ n → S.ProvLe (S.conSent n) m → n ≤ C_T * m) ∧
      (∀ n m : Nat, S.ProvLe (S.conSent n) m → n ≤ C_T * m + N_0) := by
  obtain ⟨A, B, C_extra, hA_pos, hCore⟩ := pudlak_core_step S
  -- First show `n ≤ A * m + A * C_extra * (bitLen n + 1) + A + B` for all `n, m`.
  have hRaw : ∀ n m : Nat, S.ProvLe (S.conSent n) m →
      n ≤ A * m + A * C_extra * (bitLen n + 1) + A + B := by
    intro n m hCon
    rcases Nat.lt_or_ge n B with hlt | hge
    · omega
    · let k := (n - B) / A
      have hAkB : A * k + B ≤ n := by
        have hmul : A * ((n - B) / A) ≤ n - B := Nat.mul_div_le (n - B) A
        dsimp only [k]; omega
      have hn_le : n ≤ A * (k + 1) + B := by
        have hlt_div : n - B < A * ((n - B) / A + 1) := by
          have hmod := Nat.div_add_mod (n - B) A
          have hmlt := Nat.mod_lt (n - B) hA_pos
          rw [Nat.mul_add, Nat.mul_one]
          omega
        dsimp only [k]; omega
      obtain ⟨dDelta, dNP⟩ := hCore n k m hAkB hCon
      have hgt : k < m + C_extra * (bitLen n + 1) := by
        rcases Nat.lt_or_ge k (m + C_extra * (bitLen n + 1)) with hlt' | hle'
        · exact hlt'
        · exfalso
          have dDeltaK : S.ProvLe (S.diagSent k) k := S.provLe_mono hle' dDelta
          have dPK : S.ProvLe (S.prfSent (S.diagSent k) k) (S.cProvMul * k + S.cProvAdd) :=
            S.hbl1_ext dDeltaK
          exact S.consistent _ (S.negElim_le dNP dPK)
      have hstep : A * (k + 1) ≤ A * (m + C_extra * (bitLen n + 1)) :=
        Nat.mul_le_mul_left A hgt
      conv_rhs at hstep => rw [Nat.mul_add, ← Nat.mul_assoc]
      omega
  -- Absorb the logarithmic `O(bitLen n + 1)` term into `n / 2` for `n ≥ N_0`.
  let Klog := 2 * (A * C_extra + A + B + 1)
  obtain ⟨N_0, hN_0⟩ := smash_poly_lt_id_eventually Klog 1
  refine ⟨2 * A, N_0, by omega, ?_, ?_⟩
  · intro n m hn hCon
    have h1 := hRaw n m hCon
    have h2 : Klog * (bitLen n + 2) ^ 1 < n := hN_0 n hn
    rw [Nat.pow_one] at h2
    have h3 : 2 * (A * C_extra * (bitLen n + 1) + A + B) ≤ Klog * (bitLen n + 2) := by
      conv_rhs => dsimp only [Klog]; rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left 2
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have hpos : 1 ≤ bitLen n + 2 := by omega
      have hA_le := Nat.le_trans (by rw [Nat.mul_one]) (Nat.mul_le_mul_left A hpos)
      have hB_le := Nat.le_trans (by rw [Nat.mul_one]) (Nat.mul_le_mul_left B hpos)
      have hAC_le : A * C_extra * (bitLen n + 1) ≤ A * C_extra * (bitLen n + 2) :=
        Nat.mul_le_mul_left (A * C_extra) (Nat.le_succ _)
      omega
    have h4 : 2 * (A * C_extra * (bitLen n + 1) + A + B) < n := Nat.lt_of_le_of_lt h3 h2
    rw [Nat.mul_assoc]
    omega
  · intro n m hCon
    rcases Nat.lt_or_ge n N_0 with hlt | hge
    · omega
    · have h1 := hRaw n m hCon
      have h2 : Klog * (bitLen n + 2) ^ 1 < n := hN_0 n hge
      rw [Nat.pow_one] at h2
      have h3 : 2 * (A * C_extra * (bitLen n + 1) + A + B) ≤ Klog * (bitLen n + 2) := by
        conv_rhs => dsimp only [Klog]; rw [Nat.mul_assoc]
        apply Nat.mul_le_mul_left 2
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        have hpos : 1 ≤ bitLen n + 2 := by omega
        have hA_le := Nat.le_trans (by rw [Nat.mul_one]) (Nat.mul_le_mul_left A hpos)
        have hB_le := Nat.le_trans (by rw [Nat.mul_one]) (Nat.mul_le_mul_left B hpos)
        have hAC_le : A * C_extra * (bitLen n + 1) ≤ A * C_extra * (bitLen n + 2) :=
          Nat.mul_le_mul_left (A * C_extra) (Nat.le_succ _)
        omega
      have h4 : 2 * (A * C_extra * (bitLen n + 1) + A + B) < n := Nat.lt_of_le_of_lt h3 h2
      rw [Nat.mul_assoc]
      omega

private theorem nat_lt_of_mul_lt_mul_left {a b c : Nat} (h : a * b < a * c) : b < c := by
  rcases Nat.lt_or_ge b c with hlt | hge
  · exact hlt
  · exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left a hge)))

/-- **Exponential-in-Sentence-Size Corollary (`pudlak_con_n_exponential_in_sentence_size`,
`[propext, Quot.sound]`):**
Because `|Con_T(n)| = O(log n)` while every `T`-proof of `Con_T(n)` has length `≥ n / C_T`,
for every polynomial envelope `p : PolyBound`, there exists `n` such that EVERY `T`-proof of
`Con_T(n)` exceeds `p.eval (|Con_T(n)|)`. -/
theorem pudlak_con_n_exponential_in_sentence_size (S : FinitisticProofSystem) (p : PolyBound) :
    ∃ n : Nat, ∀ m : Nat, S.ProvLe (S.conSent n) m → p.eval (S.formLen (S.conSent n)) < m := by
  obtain ⟨C_T, N_0, hCT_pos, hLB, _⟩ := pudlak_con_n_length_lower_bound S
  obtain ⟨C_sz, hSz⟩ := S.conSent_len
  let c := C_T * p.coeff * (C_sz + 1) ^ p.deg
  obtain ⟨x₀, hx₀⟩ := smash_poly_lt_id_eventually c p.deg
  let n := Nat.max N_0 x₀
  refine ⟨n, fun m hCon => ?_⟩
  have h1 : n ≤ C_T * m := hLB n m (Nat.le_max_left _ _) hCon
  have h2 : c * (bitLen n + 2) ^ p.deg < n := hx₀ n (Nat.le_max_right _ _)
  have hbase : S.formLen (S.conSent n) + 1 ≤ (C_sz + 1) * (bitLen n + 2) := by
    have hs := hSz n
    rw [Nat.add_mul, Nat.one_mul]
    have hmul : C_sz * (bitLen n + 1) ≤ C_sz * (bitLen n + 2) := Nat.mul_le_mul_left C_sz (Nat.le_succ _)
    omega
  have hpow : (S.formLen (S.conSent n) + 1) ^ p.deg ≤
      (C_sz + 1) ^ p.deg * (bitLen n + 2) ^ p.deg := by
    calc
      (S.formLen (S.conSent n) + 1) ^ p.deg
          ≤ ((C_sz + 1) * (bitLen n + 2)) ^ p.deg := Nat.pow_le_pow_left hbase p.deg
      _ = (C_sz + 1) ^ p.deg * (bitLen n + 2) ^ p.deg := Nat.mul_pow _ _ _
  have h3 : C_T * p.eval (S.formLen (S.conSent n)) ≤ c * (bitLen n + 2) ^ p.deg := by
    unfold PolyBound.eval
    dsimp only [c]
    calc
      C_T * (p.coeff * (S.formLen (S.conSent n) + 1) ^ p.deg)
          = (C_T * p.coeff) * (S.formLen (S.conSent n) + 1) ^ p.deg := (Nat.mul_assoc _ _ _).symm
      _ ≤ (C_T * p.coeff) * ((C_sz + 1) ^ p.deg * (bitLen n + 2) ^ p.deg) :=
          Nat.mul_le_mul_left _ hpow
      _ = C_T * p.coeff * (C_sz + 1) ^ p.deg * (bitLen n + 2) ^ p.deg := (Nat.mul_assoc _ _ _).symm
  have hlt : C_T * p.eval (S.formLen (S.conSent n)) < C_T * m :=
    Nat.lt_of_le_of_lt h3 (Nat.lt_of_lt_of_le h2 h1)
  exact nat_lt_of_mul_lt_mul_left hlt

/-- **Theorem 3 — Gödel (1936) / Pudlák (1986) Exponential Proof-Length Speedup
(`godel_pudlak_exponential_speedup`, `[propext, Quot.sound]`):**
If an extension `ProvExt` of `S` (such as `T + ∀x, Con_T(x)`) proves `Con_T(n)` in logarithmic
length `≤ C' * (bitLen n + 1)`, then for EVERY polynomial envelope `p : PolyBound`, there exists
`n` such that `Con_T(n)` has a short `O(log n)`-length proof in `ProvExt` yet every proof of
`Con_T(n)` in `S` exceeds BOTH `p.eval (C' * (bitLen n + 1))` and `p.eval (|Con_T(n)|)`. -/
theorem godel_pudlak_exponential_speedup (S : FinitisticProofSystem)
    (ProvExt : S.Form → Nat → Prop) (C' : Nat)
    (hExt : ∀ n : Nat, ProvExt (S.conSent n) (C' * (bitLen n + 1)))
    (p : PolyBound) :
    ∃ n : Nat,
      ProvExt (S.conSent n) (C' * (bitLen n + 1)) ∧
      (∀ m : Nat, S.ProvLe (S.conSent n) m →
        p.eval (C' * (bitLen n + 1)) < m ∧ p.eval (S.formLen (S.conSent n)) < m) := by
  obtain ⟨C_T, N_0, hCT_pos, hLB, _⟩ := pudlak_con_n_length_lower_bound S
  obtain ⟨C_sz, hSz⟩ := S.conSent_len
  let M := Nat.max C' C_sz
  let c := C_T * p.coeff * (M + 1) ^ p.deg
  obtain ⟨x₀, hx₀⟩ := smash_poly_lt_id_eventually c p.deg
  let n := Nat.max N_0 x₀
  refine ⟨n, hExt n, fun m hCon => ?_⟩
  have h1 : n ≤ C_T * m := hLB n m (Nat.le_max_left _ _) hCon
  have h2 : c * (bitLen n + 2) ^ p.deg < n := hx₀ n (Nat.le_max_right _ _)
  have hBeat : ∀ v : Nat, v ≤ M * (bitLen n + 1) → p.eval v < m := by
    intro v hv
    have hbase : v + 1 ≤ (M + 1) * (bitLen n + 2) := by
      rw [Nat.add_mul, Nat.one_mul]
      have hmul : M * (bitLen n + 1) ≤ M * (bitLen n + 2) := Nat.mul_le_mul_left M (Nat.le_succ _)
      omega
    have hpow : (v + 1) ^ p.deg ≤ (M + 1) ^ p.deg * (bitLen n + 2) ^ p.deg := by
      calc
        (v + 1) ^ p.deg ≤ ((M + 1) * (bitLen n + 2)) ^ p.deg := Nat.pow_le_pow_left hbase p.deg
        _ = (M + 1) ^ p.deg * (bitLen n + 2) ^ p.deg := Nat.mul_pow _ _ _
    have h3 : C_T * p.eval v ≤ c * (bitLen n + 2) ^ p.deg := by
      unfold PolyBound.eval; dsimp only [c]
      calc
        C_T * (p.coeff * (v + 1) ^ p.deg)
            = (C_T * p.coeff) * (v + 1) ^ p.deg := (Nat.mul_assoc _ _ _).symm
        _ ≤ (C_T * p.coeff) * ((M + 1) ^ p.deg * (bitLen n + 2) ^ p.deg) :=
            Nat.mul_le_mul_left _ hpow
        _ = C_T * p.coeff * (M + 1) ^ p.deg * (bitLen n + 2) ^ p.deg := (Nat.mul_assoc _ _ _).symm
    exact nat_lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h3 (Nat.lt_of_lt_of_le h2 h1))
  exact ⟨hBeat _ (Nat.mul_le_mul_right _ (Nat.le_max_left C' C_sz)),
         hBeat _ (Nat.le_trans (hSz n) (Nat.mul_le_mul_right _ (Nat.le_max_right C' C_sz)))⟩

/-- **Theorem 4 — Gödel's Second Incompleteness Theorem as a 5-Line Corollary of Pudlák's Lower Bound
(`godel_second_incompleteness_from_pudlak`, `[propext, Quot.sound]`):**
No consistent `FinitisticProofSystem` `S` can prove its own universal consistency statement
`∀x, Con_T(x)` in any finite proof length `L`: otherwise instantiating at `binNum n` would yield
`O(log n)`-length proofs of `Con_T(n)`, contradicting `pudlak_con_n_length_lower_bound`. -/
theorem godel_second_incompleteness_from_pudlak (S : FinitisticProofSystem) (L : Nat) :
    ¬ S.ProvLe S.allCon L := by
  intro hAll
  obtain ⟨C_T, N_0, _, hLB, _⟩ := pudlak_con_n_length_lower_bound S
  obtain ⟨x₀, hx₀⟩ := smash_poly_lt_id_eventually (C_T * (L + S.cInst)) 1
  let n := Nat.max N_0 x₀
  have hCon : S.ProvLe (S.conSent n) (L + S.cInst * (bitLen n + 1)) := S.allCon_inst L n hAll
  have h1 : n ≤ C_T * (L + S.cInst * (bitLen n + 1)) := hLB n _ (Nat.le_max_left _ _) hCon
  have h2 : C_T * (L + S.cInst) * (bitLen n + 2) ^ 1 < n := hx₀ n (Nat.le_max_right _ _)
  rw [Nat.pow_one] at h2
  have h3 : C_T * (L + S.cInst * (bitLen n + 1)) ≤ C_T * (L + S.cInst) * (bitLen n + 2) := by
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left C_T
    rw [Nat.add_mul]
    exact Nat.add_le_add (le_mul_succ L (bitLen n + 1)) (Nat.mul_le_mul_left S.cInst (Nat.le_succ _))
  omega

/-! ## Section 2: Concrete Syntactic Binary-Numeral Reflection System (`ReflProof` & `ReflProofPlusCon`) -/

/-- Efficient binary-numeral first-order terms over `0`, `s0(t) = 2 * t`, `s1(t) = 2 * t + 1`,
and de Bruijn variables. -/
inductive BinTerm (ctx : Nat) : Type
  | var (i : Fin ctx) : BinTerm ctx
  | zero : BinTerm ctx
  | s0 (t : BinTerm ctx) : BinTerm ctx
  | s1 (t : BinTerm ctx) : BinTerm ctx
  deriving DecidableEq

/-- Syntactic symbol length of a `BinTerm`. -/
def BinTerm.len {ctx : Nat} : BinTerm ctx → Nat
  | .var _ | .zero => 1
  | .s0 t | .s1 t => t.len + 1

/-- Standard-model evaluation of a `BinTerm` in `Nat`. -/
def evalBinTerm {ctx : Nat} (ρ : Fin ctx → Nat) : BinTerm ctx → Nat
  | .var i => ρ i
  | .zero => 0
  | .s0 t => 2 * evalBinTerm ρ t
  | .s1 t => 2 * evalBinTerm ρ t + 1

/-- Rename free variables in a `BinTerm`. -/
def BinTerm.rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) : BinTerm c₁ → BinTerm c₂
  | .var i => .var (r i)
  | .zero => .zero
  | .s0 t => .s0 (t.rename r)
  | .s1 t => .s1 (t.rename r)

/-- Simultaneous substitution on a `BinTerm`. -/
def BinTerm.subst {c₁ c₂ : Nat} (σ : Fin c₁ → BinTerm c₂) : BinTerm c₁ → BinTerm c₂
  | .var i => σ i
  | .zero => .zero
  | .s0 t => .s0 (t.subst σ)
  | .s1 t => .s1 (t.subst σ)

/-- Lift a `BinTerm` substitution under one binder. -/
def liftBinSubst {c₁ c₂ : Nat} (σ : Fin c₁ → BinTerm c₂) : Fin (c₁ + 1) → BinTerm (c₂ + 1) :=
  Fin.cases (.var 0) (fun i => (σ i).rename Fin.succ)

/-- Single-variable `BinTerm` substitution replacing variable `0` by `u`. -/
def substOneBin {ctx : Nat} (u : BinTerm ctx) : Fin (ctx + 1) → BinTerm ctx :=
  Fin.cases u BinTerm.var

/-- Efficient binary numeral `binNum n` of exact syntactic length `bitLen n + 1` (`O(log n)`). -/
def binNum {ctx : Nat} (n : Nat) : BinTerm ctx :=
  if _h : n = 0 then .zero
  else if n % 2 = 0 then .s0 (binNum (n / 2))
  else .s1 (binNum (n / 2))
termination_by n
decreasing_by all_goals omega

/-- `binNum n` evaluates to `n` in every variable environment. -/
@[simp] theorem evalBinTerm_binNum {ctx : Nat} (ρ : Fin ctx → Nat) (n : Nat) :
    evalBinTerm ρ (binNum n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => unfold binNum; rfl
      | succ m =>
          unfold binNum
          simp only [Nat.succ_ne_zero, ↓reduceDIte]
          have hsub := ih ((m + 1) / 2) (by omega)
          rcases Decidable.em ((m + 1) % 2 = 0) with hm | hm
          · simp only [hm, ↓reduceIte, evalBinTerm, hsub]; omega
          · simp only [hm, ↓reduceIte, evalBinTerm, hsub]; omega

/-- Exact logarithmic syntactic length of binary numerals: `(binNum n).len = bitLen n + 1`. -/
@[simp] theorem binNum_len {ctx : Nat} (n : Nat) :
    (binNum (ctx := ctx) n).len = bitLen n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => unfold binNum; simp [BinTerm.len, bitLen_zero]
      | succ m =>
          unfold binNum
          simp only [Nat.succ_ne_zero, ↓reduceDIte]
          have hsub := ih ((m + 1) / 2) (by omega)
          rw [bitLen_pos (Nat.succ_ne_zero m)]
          rcases Decidable.em ((m + 1) % 2 = 0) with hm | hm
          · simp only [hm, ↓reduceIte, BinTerm.len, hsub]
          · simp only [hm, ↓reduceIte, BinTerm.len, hsub]

/-- Substitution leaves every closed binary numeral `binNum n` unchanged. -/
@[simp] theorem binNum_subst {c₁ c₂ : Nat} (σ : Fin c₁ → BinTerm c₂) (n : Nat) :
    (binNum n).subst σ = binNum n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => unfold binNum; rfl
      | succ m =>
          conv_lhs => unfold binNum
          conv_rhs => unfold binNum
          simp only [Nat.succ_ne_zero, ↓reduceDIte]
          have hsub := ih ((m + 1) / 2) (by omega)
          rcases Decidable.em ((m + 1) % 2 = 0) with hm | hm
          · simp only [hm, ↓reduceIte, BinTerm.subst, hsub]
          · simp only [hm, ↓reduceIte, BinTerm.subst, hsub]

/-- First-order reflection formulas over binary numerals (`bot`, `top`, `impl`, `conj`, `allU`,
bounded provability `prf cTerm bTerm`, and self-referential diagonal sentences `diag k`). -/
inductive ReflForm : Nat → Type
  | bot {ctx : Nat} : ReflForm ctx
  | top {ctx : Nat} : ReflForm ctx
  | impl {ctx : Nat} (φ ψ : ReflForm ctx) : ReflForm ctx
  | conj {ctx : Nat} (φ ψ : ReflForm ctx) : ReflForm ctx
  | allU {ctx : Nat} (φ : ReflForm (ctx + 1)) : ReflForm ctx
  | prf {ctx : Nat} (cTerm bTerm : BinTerm ctx) : ReflForm ctx
  | diag {ctx : Nat} (k : Nat) : ReflForm ctx
  deriving DecidableEq

/-- Negation abbreviation `¬ φ := φ → ⊥` in `ReflForm`. -/
abbrev negRefl {ctx : Nat} (φ : ReflForm ctx) : ReflForm ctx := .impl φ .bot

/-- Biconditional abbreviation `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)` in `ReflForm`. -/
abbrev iffRefl {ctx : Nat} (φ ψ : ReflForm ctx) : ReflForm ctx :=
  .conj (.impl φ ψ) (.impl ψ φ)

/-- Simultaneous `BinTerm` substitution on `ReflForm`. -/
def ReflForm.subst {c₁ c₂ : Nat} (σ : Fin c₁ → BinTerm c₂) : ReflForm c₁ → ReflForm c₂
  | .bot => .bot
  | .top => .top
  | .impl φ ψ => .impl (φ.subst σ) (ψ.subst σ)
  | .conj φ ψ => .conj (φ.subst σ) (ψ.subst σ)
  | .allU φ => .allU (φ.subst (liftBinSubst σ))
  | .prf c b => .prf (c.subst σ) (b.subst σ)
  | .diag k => .diag k

/-- Raw structural symbol length of a `ReflForm`. -/
def ReflForm.rawLen {ctx : Nat} : ReflForm ctx → Nat
  | .bot | .top => 1
  | .impl φ ψ | .conj φ ψ => φ.rawLen + ψ.rawLen + 1
  | .allU φ => φ.rawLen + 1
  | .prf c b => c.len + b.len + 1
  | .diag k => bitLen k + 1

/-- Injective computable Gödel code for `BinTerm ctx`. -/
def encodeBinTerm {ctx : Nat} : BinTerm ctx → Nat
  | .zero => 0
  | .var i => 4 * i.val + 1
  | .s0 t => 4 * encodeBinTerm t + 2
  | .s1 t => 4 * encodeBinTerm t + 3

/-- `encodeBinTerm` is injective. -/
theorem encodeBinTerm_injective {ctx : Nat} :
    ∀ {t₁ t₂ : BinTerm ctx}, encodeBinTerm t₁ = encodeBinTerm t₂ → t₁ = t₂
  | .zero, .zero, _ => rfl
  | .var i, .var j, h => by
      simp only [encodeBinTerm] at h
      exact congrArg BinTerm.var (Fin.ext (by omega))
  | .s0 a, .s0 b, h => by
      simp only [encodeBinTerm] at h
      exact congrArg BinTerm.s0 (encodeBinTerm_injective (by omega))
  | .s1 a, .s1 b, h => by
      simp only [encodeBinTerm] at h
      exact congrArg BinTerm.s1 (encodeBinTerm_injective (by omega))
  | .zero, .var _, h | .zero, .s0 _, h | .zero, .s1 _, h
  | .var _, .zero, h | .var _, .s0 _, h | .var _, .s1 _, h
  | .s0 _, .zero, h | .s0 _, .var _, h | .s0 _, .s1 _, h
  | .s1 _, .zero, h | .s1 _, .var _, h | .s1 _, .s0 _, h => by
      simp only [encodeBinTerm] at h; omega

/-- Elementary Cantor pairing `(a + b) * (a + b + 1) / 2 + b` (`#[]` zero-axiom). -/
def cantorPair (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + b

/-- Injective computable Gödel numbering `encodeForm : ReflForm ctx → Nat`. -/
def encodeForm {ctx : Nat} : ReflForm ctx → Nat
  | .bot => 0
  | .top => 1
  | .impl φ ψ => 8 * cantorPair (encodeForm φ) (encodeForm ψ) + 2
  | .conj φ ψ => 8 * cantorPair (encodeForm φ) (encodeForm ψ) + 3
  | .allU φ => 8 * encodeForm φ + 4
  | .prf c b => 8 * cantorPair (encodeBinTerm c) (encodeBinTerm b) + 5
  | .diag k => 8 * k + 6

private theorem two_mul_tri_div (s : Nat) : 2 * (s * (s + 1) / 2) = s * (s + 1) := by
  induction s with
  | zero => rfl
  | succ s ih =>
      have heq : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      rw [heq, Nat.add_mul_div_left _ _ (by omega), Nat.mul_add, ih]

private theorem two_mul_cantorPair (a b : Nat) :
    2 * cantorPair a b = (a + b) * (a + b + 1) + 2 * b := by
  unfold cantorPair
  rw [Nat.mul_add, two_mul_tri_div]

private theorem cantorPair_inj {a₁ b₁ a₂ b₂ : Nat} (h : cantorPair a₁ b₁ = cantorPair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h2 : 2 * cantorPair a₁ b₁ = 2 * cantorPair a₂ b₂ := congrArg (2 * ·) h
  rw [two_mul_cantorPair, two_mul_cantorPair] at h2
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    have hlt_absurd : ∀ s₁ s₂ x₁ x₂ : Nat, x₁ ≤ s₁ → s₁ < s₂ →
        s₁ * (s₁ + 1) + 2 * x₁ = s₂ * (s₂ + 1) + 2 * x₂ → False := by
      intro s₁ s₂ x₁ x₂ hx hlt heq
      have h1 : (s₁ + 1) * (s₁ + 2) ≤ s₂ * (s₂ + 1) :=
        Nat.mul_le_mul hlt (Nat.succ_le_succ hlt)
      have h2 : (s₁ + 1) * (s₁ + 2) = s₁ * (s₁ + 1) + 2 * s₁ + 2 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      omega
    rcases Nat.lt_or_ge (a₁ + b₁) (a₂ + b₂) with hlt | hge
    · exact False.elim (hlt_absurd (a₁ + b₁) (a₂ + b₂) b₁ b₂ (Nat.le_add_left _ _) hlt h2)
    · rcases Nat.lt_or_ge (a₂ + b₂) (a₁ + b₁) with hlt2 | hge2
      · exact False.elim (hlt_absurd (a₂ + b₂) (a₁ + b₁) b₂ b₁ (Nat.le_add_left _ _) hlt2 h2.symm)
      · omega
  rw [hsum] at h2
  exact ⟨by omega, by omega⟩

/-- `encodeForm` is injective on every context `ctx`. -/
theorem encodeForm_injective : ∀ {ctx : Nat} {φ ψ : ReflForm ctx},
    encodeForm φ = encodeForm ψ → φ = ψ
  | _, .bot, .bot, _ => rfl
  | _, .top, .top, _ => rfl
  | _, .impl a₁ b₁, .impl a₂ b₂, h => by
      simp only [encodeForm] at h
      obtain ⟨ha, hb⟩ := cantorPair_inj (by omega : cantorPair (encodeForm a₁) (encodeForm b₁) =
        cantorPair (encodeForm a₂) (encodeForm b₂))
      exact congrArg₂ ReflForm.impl (encodeForm_injective ha) (encodeForm_injective hb)
  | _, .conj a₁ b₁, .conj a₂ b₂, h => by
      simp only [encodeForm] at h
      obtain ⟨ha, hb⟩ := cantorPair_inj (by omega : cantorPair (encodeForm a₁) (encodeForm b₁) =
        cantorPair (encodeForm a₂) (encodeForm b₂))
      exact congrArg₂ ReflForm.conj (encodeForm_injective ha) (encodeForm_injective hb)
  | _, .allU φ₁, .allU φ₂, h => by
      simp only [encodeForm] at h
      exact congrArg ReflForm.allU (encodeForm_injective (by omega))
  | _, .prf c₁ b₁, .prf c₂ b₂, h => by
      simp only [encodeForm] at h
      obtain ⟨hc, hb⟩ := cantorPair_inj (by omega : cantorPair (encodeBinTerm c₁) (encodeBinTerm b₁) =
        cantorPair (encodeBinTerm c₂) (encodeBinTerm b₂))
      exact congrArg₂ ReflForm.prf (encodeBinTerm_injective hc) (encodeBinTerm_injective hb)
  | _, .diag k₁, .diag k₂, h => by
      simp only [encodeForm] at h
      exact congrArg ReflForm.diag (by omega)
  | _, .bot, .top, h | _, .bot, .impl _ _, h | _, .bot, .conj _ _, h
  | _, .bot, .allU _, h | _, .bot, .prf _ _, h | _, .bot, .diag _, h
  | _, .top, .bot, h | _, .top, .impl _ _, h | _, .top, .conj _ _, h
  | _, .top, .allU _, h | _, .top, .prf _ _, h | _, .top, .diag _, h
  | _, .impl _ _, .bot, h | _, .impl _ _, .top, h | _, .impl _ _, .conj _ _, h
  | _, .impl _ _, .allU _, h | _, .impl _ _, .prf _ _, h | _, .impl _ _, .diag _, h
  | _, .conj _ _, .bot, h | _, .conj _ _, .top, h | _, .conj _ _, .impl _ _, h
  | _, .conj _ _, .allU _, h | _, .conj _ _, .prf _ _, h | _, .conj _ _, .diag _, h
  | _, .allU _, .bot, h | _, .allU _, .top, h | _, .allU _, .impl _ _, h
  | _, .allU _, .conj _ _, h | _, .allU _, .prf _ _, h | _, .allU _, .diag _, h
  | _, .prf _ _, .bot, h | _, .prf _ _, .top, h | _, .prf _ _, .impl _ _, h
  | _, .prf _ _, .conj _ _, h | _, .prf _ _, .allU _, h | _, .prf _ _, .diag _, h
  | _, .diag _, .bot, h | _, .diag _, .top, h | _, .diag _, .impl _ _, h
  | _, .diag _, .conj _ _, h | _, .diag _, .allU _, h | _, .diag _, .prf _ _, h => by
      simp only [encodeForm] at h; omega

/-- Full syntactic length `reflFormLen φ` combining structural symbol count `rawLen φ` and
Gödel-code bit-length `bitLen (encodeForm φ)`. -/
def reflFormLen (φ : ReflForm 0) : Nat :=
  φ.rawLen + bitLen (encodeForm φ)

private theorem bitLen_cantorPair_le (a b : Nat) :
    bitLen (cantorPair a b) ≤ 2 * (bitLen a + bitLen b) + 4 := by
  have ha : a < 2 ^ bitLen a := lt_two_pow_bitLen a
  have hb : b < 2 ^ bitLen b := lt_two_pow_bitLen b
  have hp : cantorPair a b ≤ (a + b + 1) * (a + b + 1) := by
    have h2 := two_mul_cantorPair a b
    have hsq : (a + b + 1) * (a + b + 1) = (a + b) * (a + b + 1) + (a + b + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hsum : a + b + 1 < 2 ^ (bitLen a + bitLen b + 2) := by
    have h1 : 2 ^ bitLen a ≤ 2 ^ (bitLen a + bitLen b) :=
      Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_add_right _ _)
    have h2 : 2 ^ bitLen b ≤ 2 ^ (bitLen a + bitLen b) :=
      Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_add_left _ _)
    have hpos : 1 ≤ 2 ^ (bitLen a + bitLen b) := Nat.one_le_two_pow
    rw [Nat.pow_succ, Nat.pow_succ]
    omega
  have hsq : (a + b + 1) * (a + b + 1) < 2 ^ (2 * (bitLen a + bitLen b) + 4) := by
    have hmul : (a + b + 1) * (a + b + 1) <
        2 ^ (bitLen a + bitLen b + 2) * 2 ^ (bitLen a + bitLen b + 2) :=
      Nat.mul_lt_mul_of_lt_of_lt hsum hsum
    rw [← Nat.pow_add] at hmul
    have hexp : (bitLen a + bitLen b + 2) + (bitLen a + bitLen b + 2) =
        2 * (bitLen a + bitLen b) + 4 := by omega
    rwa [hexp] at hmul
  exact bitLen_le_iff_lt_two_pow.mpr (Nat.lt_of_le_of_lt hp hsq)

private theorem bitLen_eight_mul_add_le (x r : Nat) (hr : r < 8) :
    bitLen (8 * x + r) ≤ bitLen x + 3 := by
  have hx : x < 2 ^ bitLen x := lt_two_pow_bitLen x
  have hlt : 8 * x + r < 2 ^ (bitLen x + 3) := by
    rw [Nat.pow_add]; change 8 * x + r < 2 ^ bitLen x * 8; omega
  exact bitLen_le_iff_lt_two_pow.mpr hlt

private theorem bitLen_encodeBinTerm_binNum (n : Nat) :
    bitLen (encodeBinTerm (binNum (ctx := 0) n)) ≤ 2 * bitLen n := by
  have hlt : encodeBinTerm (binNum (ctx := 0) n) < 2 ^ (2 * bitLen n) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
        cases n with
        | zero =>
            unfold binNum
            change 0 < 2 ^ (2 * bitLen 0)
            exact Nat.two_pow_pos _
        | succ m =>
            unfold binNum
            simp only [Nat.succ_ne_zero, ↓reduceDIte]
            have hsub := ih ((m + 1) / 2) (by omega)
            rw [bitLen_pos (Nat.succ_ne_zero m), Nat.mul_add, Nat.mul_one, Nat.pow_add]
            change _ < 2 ^ (2 * bitLen ((m + 1) / 2)) * 4
            rcases Decidable.em ((m + 1) % 2 = 0) with hm | hm
            · simp only [hm, ↓reduceIte, encodeBinTerm]; omega
            · simp only [hm, ↓reduceIte, encodeBinTerm]; omega
  exact bitLen_le_iff_lt_two_pow.mpr hlt

private theorem reflForm_rawLen_pos {ctx : Nat} (φ : ReflForm ctx) : 1 ≤ φ.rawLen := by
  cases φ <;> simp only [ReflForm.rawLen] <;> omega

private theorem reflFormLen_bot : reflFormLen .bot = 1 := by
  simp [reflFormLen, ReflForm.rawLen, encodeForm, bitLen_zero]

private theorem reflFormLen_impl_le (φ ψ : ReflForm 0) :
    reflFormLen (.impl φ ψ) ≤ 4 * (reflFormLen φ + reflFormLen ψ + 1) := by
  simp only [reflFormLen, ReflForm.rawLen, encodeForm]
  have h1 := bitLen_eight_mul_add_le (cantorPair (encodeForm φ) (encodeForm ψ)) 2 (by omega)
  have h2 := bitLen_cantorPair_le (encodeForm φ) (encodeForm ψ)
  have hr1 := reflForm_rawLen_pos φ
  have hr2 := reflForm_rawLen_pos ψ
  omega

private theorem reflFormLen_conj_le (φ ψ : ReflForm 0) :
    reflFormLen (.conj φ ψ) ≤ 4 * (reflFormLen φ + reflFormLen ψ + 1) := by
  simp only [reflFormLen, ReflForm.rawLen, encodeForm]
  have h1 := bitLen_eight_mul_add_le (cantorPair (encodeForm φ) (encodeForm ψ)) 3 (by omega)
  have h2 := bitLen_cantorPair_le (encodeForm φ) (encodeForm ψ)
  have hr1 := reflForm_rawLen_pos φ
  have hr2 := reflForm_rawLen_pos ψ
  omega

private theorem reflFormLen_neg_le (φ : ReflForm 0) :
    reflFormLen (negRefl φ) ≤ 8 * (reflFormLen φ + 1) := by
  dsimp only [negRefl]
  have h := reflFormLen_impl_le φ .bot
  have hb := reflFormLen_bot
  omega

private theorem reflFormLen_le_impl_right (φ ψ : ReflForm 0) :
    reflFormLen ψ ≤ reflFormLen (.impl φ ψ) := by
  simp only [reflFormLen, ReflForm.rawLen, encodeForm]
  have hpair : encodeForm ψ ≤ cantorPair (encodeForm φ) (encodeForm ψ) := Nat.le_add_left _ _
  have hbl : bitLen (encodeForm ψ) ≤ bitLen (8 * cantorPair (encodeForm φ) (encodeForm ψ) + 2) :=
    bitLen_mono (by omega)
  omega

/-- Concrete provability sentence `Prf_T(⌈φ⌉, binNum k)` in `ReflForm 0`. -/
def reflPrfSent (φ : ReflForm 0) (k : Nat) : ReflForm 0 :=
  .prf (binNum (encodeForm φ)) (binNum k)

/-- Concrete finitistic consistency sentence `Con_T(n) := ¬ Prf_T(⌈⊥⌉, binNum n)`. -/
def reflConSent (n : Nat) : ReflForm 0 :=
  negRefl (reflPrfSent .bot n)

/-- Concrete universal consistency sentence `∀x, ¬ Prf_T(⌈⊥⌉, x)`. -/
def reflAllConSent : ReflForm 0 :=
  .allU (negRefl (.prf (binNum (encodeForm (ctx := 0) .bot)) (.var 0)))

private theorem reflFormLen_prfSent_le (φ : ReflForm 0) (k : Nat) :
    reflFormLen (reflPrfSent φ k) ≤ 12 * (bitLen k + 1 + reflFormLen φ) := by
  simp only [reflFormLen, reflPrfSent, ReflForm.rawLen, encodeForm]
  rw [binNum_len, binNum_len]
  have h1 := bitLen_eight_mul_add_le
    (cantorPair (encodeBinTerm (binNum (ctx := 0) (encodeForm φ))) (encodeBinTerm (binNum (ctx := 0) k))) 5 (by omega)
  have h2 := bitLen_cantorPair_le
    (encodeBinTerm (binNum (ctx := 0) (encodeForm φ))) (encodeBinTerm (binNum (ctx := 0) k))
  have h3 := bitLen_encodeBinTerm_binNum (encodeForm φ)
  have h4 := bitLen_encodeBinTerm_binNum k
  have hraw := reflForm_rawLen_pos φ
  omega

private theorem reflFormLen_diag_le (k : Nat) :
    reflFormLen (.diag k) ≤ 6 * (bitLen k + 1) := by
  simp only [reflFormLen, ReflForm.rawLen, encodeForm]
  have h1 := bitLen_eight_mul_add_le k 6 (by omega)
  omega

/-- Concrete syntactic length-tracked Hilbert proof system `ReflProof φ m` ("`φ` has a syntactic
proof of length `m`"), equipped with propositional Hilbert axioms (`K`, `S`, `conjI`, `conjE1`,
`conjE2`, `efq`), universal instantiation (`allInst`), Modus Ponens (`mp`), diagonal fixed-point
axioms (`diagAx`), and length-tracked Pudlák–Hilbert–Bernays derivability rules (`provAx`,
`prfMono`, `prfMP`, `prfProv`). Every axiom charges its full syntactic formula length `reflFormLen`. -/
inductive ReflProof : ReflForm 0 → Nat → Type
  | axK (φ ψ : ReflForm 0) :
      ReflProof (.impl φ (.impl ψ φ)) (reflFormLen (.impl φ (.impl ψ φ)) + 1)
  | axS (φ ψ χ : ReflForm 0) :
      ReflProof (.impl (.impl φ (.impl ψ χ)) (.impl (.impl φ ψ) (.impl φ χ)))
        (reflFormLen (.impl (.impl φ (.impl ψ χ)) (.impl (.impl φ ψ) (.impl φ χ))) + 1)
  | axConjI (φ ψ : ReflForm 0) :
      ReflProof (.impl φ (.impl ψ (.conj φ ψ)))
        (reflFormLen (.impl φ (.impl ψ (.conj φ ψ))) + 1)
  | axConjE1 (φ ψ : ReflForm 0) :
      ReflProof (.impl (.conj φ ψ) φ) (reflFormLen (.impl (.conj φ ψ) φ) + 1)
  | axConjE2 (φ ψ : ReflForm 0) :
      ReflProof (.impl (.conj φ ψ) ψ) (reflFormLen (.impl (.conj φ ψ) ψ) + 1)
  | axEFQ (φ : ReflForm 0) :
      ReflProof (.impl .bot φ) (reflFormLen (.impl .bot φ) + 1)
  | allInst (φ : ReflForm 1) (t : BinTerm 0) :
      ReflProof (.impl (.allU φ) (φ.subst (substOneBin t)))
        (reflFormLen (.impl (.allU φ) (φ.subst (substOneBin t))) + 1)
  | mp {φ ψ : ReflForm 0} {m₁ m₂ : Nat} :
      ReflProof (.impl φ ψ) m₁ → ReflProof φ m₂ → ReflProof ψ (m₁ + m₂ + 1)
  | diagAx (k : Nat) :
      ReflProof (iffRefl (.diag k) (negRefl (reflPrfSent (.diag k) k)))
        (reflFormLen (iffRefl (.diag k) (negRefl (reflPrfSent (.diag k) k))) + 1)
  | provAx {φ : ReflForm 0} {m k : Nat} (π : ReflProof φ m) (hm : m ≤ k) :
      ReflProof (reflPrfSent φ k) (24 * k + 13)
  | prfMono (φ : ReflForm 0) {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
      ReflProof (.impl (reflPrfSent φ k₁) (reflPrfSent φ k₂))
        (reflFormLen (.impl (reflPrfSent φ k₁) (reflPrfSent φ k₂)) + 1)
  | prfMP (φ ψ : ReflForm 0) (k₁ k₂ : Nat) :
      ReflProof (.impl (.conj (reflPrfSent (.impl φ ψ) k₁) (reflPrfSent φ k₂))
        (reflPrfSent ψ (k₁ + k₂ + 1)))
        (reflFormLen (.impl (.conj (reflPrfSent (.impl φ ψ) k₁) (reflPrfSent φ k₂))
          (reflPrfSent ψ (k₁ + k₂ + 1))) + 1)
  | prfProv (φ : ReflForm 0) (k : Nat) :
      ReflProof (.impl (reflPrfSent φ k) (reflPrfSent (reflPrfSent φ k) (24 * k + 13)))
        (reflFormLen (.impl (reflPrfSent φ k) (reflPrfSent (reflPrfSent φ k) (24 * k + 13))) + 1)

/-- Every `ReflProof φ m` charges at least the full syntactic length `reflFormLen φ` of its
conclusion (`reflFormLen φ ≤ m`). -/
theorem reflProof_len_ge_formLen {φ : ReflForm 0} {m : Nat} (π : ReflProof φ m) :
    reflFormLen φ ≤ m := by
  induction π with
  | axK _ _ | axS _ _ _ | axConjI _ _ | axConjE1 _ _ | axConjE2 _ _
  | axEFQ _ | allInst _ _ | diagAx _ | prfMono _ _ | prfMP _ _ _ _ | prfProv _ _ =>
      exact Nat.le_succ _
  | @mp φ' ψ' _ _ _ _ ih1 _ =>
      have hsub := reflFormLen_le_impl_right φ' ψ'
      omega
  | @provAx ψ m' k' _ hm ih =>
      have h1 := reflFormLen_prfSent_le ψ k'
      have h2 : bitLen k' ≤ k' := bitLen_le_self k'
      have h3 : reflFormLen ψ ≤ k' := Nat.le_trans ih hm
      omega

/-- Existential bounded-provability predicate reflected by `.prf c b` in the standard model:
"`c` is the Gödel code of a sentence `φ` with a `ReflProof` of length `≤ b`". -/
def ReflProvableLe (c b : Nat) : Prop :=
  ∃ (φ : ReflForm 0) (m : Nat), encodeForm φ = c ∧ m ≤ b ∧ Nonempty (ReflProof φ m)

/-- Standard-model truth semantics `ReflSat ρ φ` of `ReflForm` in `Nat`. -/
def ReflSat : ∀ {ctx : Nat}, (Fin ctx → Nat) → ReflForm ctx → Prop
  | _, _, .bot => False
  | _, _, .top => True
  | _, ρ, .impl φ ψ => ReflSat ρ φ → ReflSat ρ ψ
  | _, ρ, .conj φ ψ => ReflSat ρ φ ∧ ReflSat ρ ψ
  | _, ρ, .allU φ => ∀ n : Nat, ReflSat (consEnv n ρ) φ
  | _, ρ, .prf c b => ReflProvableLe (evalBinTerm ρ c) (evalBinTerm ρ b)
  | _, _, .diag k => ¬ ReflProvableLe (encodeForm (ctx := 0) (.diag k)) k

private theorem evalBinTerm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (ρ : Fin c₂ → Nat) :
    ∀ t : BinTerm c₁, evalBinTerm ρ (t.rename r) = evalBinTerm (fun i => ρ (r i)) t
  | .var _ | .zero => rfl
  | .s0 t => congrArg (2 * ·) (evalBinTerm_rename r ρ t)
  | .s1 t => congrArg (fun v => 2 * v + 1) (evalBinTerm_rename r ρ t)

private theorem evalBinTerm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → BinTerm c₂) (ρ : Fin c₂ → Nat) :
    ∀ t : BinTerm c₁, evalBinTerm ρ (t.subst σ) = evalBinTerm (fun i => evalBinTerm ρ (σ i)) t
  | .var _ | .zero => rfl
  | .s0 t => congrArg (2 * ·) (evalBinTerm_subst σ ρ t)
  | .s1 t => congrArg (fun v => 2 * v + 1) (evalBinTerm_subst σ ρ t)

private theorem consEnv_liftBinSubst {c₁ c₂ : Nat} (σ : Fin c₁ → BinTerm c₂) (ρ : Fin c₂ → Nat)
    (y : Nat) :
    (fun i => evalBinTerm (consEnv y ρ) (liftBinSubst σ i)) =
      consEnv y (fun i => evalBinTerm ρ (σ i)) := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => exact evalBinTerm_rename Fin.succ (consEnv y ρ) (σ j)

private theorem reflSat_subst {c₁ c₂ : Nat} (σ : Fin c₁ → BinTerm c₂) (ρ : Fin c₂ → Nat) :
    ∀ φ : ReflForm c₁, ReflSat ρ (φ.subst σ) ↔ ReflSat (fun i => evalBinTerm ρ (σ i)) φ
  | .bot | .top | .diag _ => Iff.rfl
  | .impl φ ψ => imp_congr (reflSat_subst σ ρ φ) (reflSat_subst σ ρ ψ)
  | .conj φ ψ => and_congr (reflSat_subst σ ρ φ) (reflSat_subst σ ρ ψ)
  | .allU φ => forall_congr' fun y => by rw [reflSat_subst, consEnv_liftBinSubst]
  | .prf c b => by simp only [ReflForm.subst, ReflSat, evalBinTerm_subst]

/-- **Choice-Free Standard-Model Soundness of `ReflProof` (`reflProof_sound`,
`[propext, Quot.sound]`):**
Every sentence derivable in `ReflProof` is true in the standard model `ReflSat`. -/
theorem reflProof_sound {φ : ReflForm 0} {m : Nat} (π : ReflProof φ m) :
    ReflSat Fin.elim0 φ := by
  induction π with
  | axK _ _ => exact fun hp _ => hp
  | axS _ _ _ => exact fun h1 h2 hp => h1 hp (h2 hp)
  | axConjI _ _ => exact fun hp hq => ⟨hp, hq⟩
  | axConjE1 _ _ => exact fun h => h.1
  | axConjE2 _ _ => exact fun h => h.2
  | axEFQ _ => exact False.elim
  | allInst φ t =>
      intro hall
      rw [reflSat_subst]
      have heq : (fun i => evalBinTerm Fin.elim0 (substOneBin t i)) =
          consEnv (evalBinTerm Fin.elim0 t) Fin.elim0 := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => exact Fin.elim0 j
      rw [heq]
      exact hall (evalBinTerm Fin.elim0 t)
  | mp _ _ ih1 ih2 => exact ih1 ih2
  | diagAx k =>
      change (¬ ReflProvableLe (encodeForm (ctx := 0) (.diag k)) k →
              ¬ ReflProvableLe (evalBinTerm Fin.elim0 (binNum (encodeForm (ctx := 0) (.diag k))))
                (evalBinTerm Fin.elim0 (binNum k))) ∧
             (¬ ReflProvableLe (evalBinTerm Fin.elim0 (binNum (encodeForm (ctx := 0) (.diag k))))
                (evalBinTerm Fin.elim0 (binNum k)) →
              ¬ ReflProvableLe (encodeForm (ctx := 0) (.diag k)) k)
      rw [evalBinTerm_binNum, evalBinTerm_binNum]
      exact ⟨id, id⟩
  | @provAx ψ m' k' π' hm _ =>
      change ReflProvableLe (evalBinTerm Fin.elim0 (binNum (encodeForm ψ)))
        (evalBinTerm Fin.elim0 (binNum k'))
      rw [evalBinTerm_binNum, evalBinTerm_binNum]
      exact ⟨ψ, m', rfl, hm, ⟨π'⟩⟩
  | @prfMono ψ k₁ k₂ hk =>
      change ReflProvableLe (evalBinTerm Fin.elim0 (binNum (encodeForm ψ)))
          (evalBinTerm Fin.elim0 (binNum k₁)) →
        ReflProvableLe (evalBinTerm Fin.elim0 (binNum (encodeForm ψ)))
          (evalBinTerm Fin.elim0 (binNum k₂))
      rw [evalBinTerm_binNum, evalBinTerm_binNum, evalBinTerm_binNum]
      rintro ⟨ψ', m', hc, hm, hπ⟩
      exact ⟨ψ', m', hc, Nat.le_trans hm hk, hπ⟩
  | prfMP φ ψ k₁ k₂ =>
      change (ReflProvableLe (evalBinTerm Fin.elim0 (binNum (encodeForm (.impl φ ψ))))
            (evalBinTerm Fin.elim0 (binNum k₁)) ∧
          ReflProvableLe (evalBinTerm Fin.elim0 (binNum (encodeForm φ)))
            (evalBinTerm Fin.elim0 (binNum k₂))) →
        ReflProvableLe (evalBinTerm Fin.elim0 (binNum (encodeForm ψ)))
          (evalBinTerm Fin.elim0 (binNum (k₁ + k₂ + 1)))
      rw [evalBinTerm_binNum, evalBinTerm_binNum, evalBinTerm_binNum, evalBinTerm_binNum,
        evalBinTerm_binNum, evalBinTerm_binNum]
      rintro ⟨⟨f₁, m₁, hc₁, hm₁, ⟨p1⟩⟩, ⟨f₂, m₂, hc₂, hm₂, ⟨p2⟩⟩⟩
      obtain rfl := encodeForm_injective hc₁
      obtain rfl := encodeForm_injective hc₂
      exact ⟨ψ, m₁ + m₂ + 1, rfl, by omega, ⟨.mp p1 p2⟩⟩
  | prfProv φ k =>
      change ReflProvableLe (evalBinTerm Fin.elim0 (binNum (encodeForm φ)))
          (evalBinTerm Fin.elim0 (binNum k)) →
        ReflProvableLe (evalBinTerm Fin.elim0 (binNum (encodeForm (reflPrfSent φ k))))
          (evalBinTerm Fin.elim0 (binNum (24 * k + 13)))
      rw [evalBinTerm_binNum, evalBinTerm_binNum, evalBinTerm_binNum, evalBinTerm_binNum]
      rintro ⟨f, m', hc, hm, ⟨π'⟩⟩
      have hf : f = φ := encodeForm_injective hc
      subst hf
      exact ⟨reflPrfSent f k, 24 * k + 13, rfl, Nat.le_refl _, ⟨.provAx π' hm⟩⟩

/-- **Unconditional Choice-Free Consistency of `ReflProof` (`reflProof_consistent`,
`[propext, Quot.sound]`):**
Falsum `.bot` has no `ReflProof` of any length `m`. -/
theorem reflProof_consistent (m : Nat) : IsEmpty (ReflProof .bot m) :=
  ⟨fun π => reflProof_sound π⟩

/-- Length-bounded provability predicate for `ReflProof`: there exists a syntactic `ReflProof` of
`φ` of length `≤ m`. -/
def ReflProvLe (φ : ReflForm 0) (m : Nat) : Prop :=
  ∃ m' : Nat, m' ≤ m ∧ Nonempty (ReflProof φ m')

/-- **Concrete Efficient Diagonalization Lemma (`efficient_diagonal_lemma`,
`[propext, Quot.sound]`):**
For every length bound `k`, the fixed-point sentence `δ_k := ReflForm.diag k` has syntactic length
`≤ 6 * (bitLen k + 1)` and satisfies `ReflProof (δ_k ↔ ¬ Prf_T(⌈δ_k⌉, binNum k))` in proof length
`≤ 200000 * (bitLen k + 1)`. -/
theorem efficient_diagonal_lemma (k : Nat) :
    reflFormLen (.diag k) ≤ 6 * (bitLen k + 1) ∧
    ReflProvLe (iffRefl (.diag k) (negRefl (reflPrfSent (.diag k) k))) (200000 * (bitLen k + 1)) := by
  refine ⟨reflFormLen_diag_le k, ?_⟩
  refine ⟨_, ?_, ⟨.diagAx k⟩⟩
  dsimp only [iffRefl]
  have h1 := reflFormLen_diag_le k
  have h2 := reflFormLen_prfSent_le (.diag k) k
  have h3 := reflFormLen_neg_le (reflPrfSent (.diag k) k)
  have h4 := reflFormLen_impl_le (.diag k) (negRefl (reflPrfSent (.diag k) k))
  have h5 := reflFormLen_impl_le (negRefl (reflPrfSent (.diag k) k)) (.diag k)
  have h6 := reflFormLen_conj_le (.impl (.diag k) (negRefl (reflPrfSent (.diag k) k)))
    (.impl (negRefl (reflPrfSent (.diag k) k)) (.diag k))
  omega

/-! ### Hilbert Propositional Combinators & Instantiation of `FinitisticProofSystem` on `ReflProof` -/

private theorem reflProvLe_mono {φ : ReflForm 0} {m₁ m₂ : Nat} (h : m₁ ≤ m₂)
    (hp : ReflProvLe φ m₁) : ReflProvLe φ m₂ := by
  obtain ⟨m', hm', hπ⟩ := hp
  exact ⟨m', Nat.le_trans hm' h, hπ⟩

private theorem reflProvLe_mp {φ ψ : ReflForm 0} {m₁ m₂ : Nat}
    (h1 : ReflProvLe (.impl φ ψ) m₁) (h2 : ReflProvLe φ m₂) :
    ReflProvLe ψ (m₁ + m₂ + 1) := by
  obtain ⟨a, ha, ⟨p1⟩⟩ := h1
  obtain ⟨b, hb, ⟨p2⟩⟩ := h2
  exact ⟨a + b + 1, by omega, ⟨.mp p1 p2⟩⟩

private theorem reflProvLe_conjE1 {φ ψ : ReflForm 0} {m : Nat}
    (h : ReflProvLe (.conj φ ψ) m) :
    ReflProvLe φ (m + 100 * (reflFormLen φ + reflFormLen ψ + 1)) := by
  obtain ⟨a, ha, ⟨π⟩⟩ := h
  refine ⟨_, ?_, ⟨.mp (.axConjE1 φ ψ) π⟩⟩
  have h1 := reflFormLen_conj_le φ ψ
  have h2 := reflFormLen_impl_le (.conj φ ψ) φ
  omega

private theorem reflProvLe_conjE2 {φ ψ : ReflForm 0} {m : Nat}
    (h : ReflProvLe (.conj φ ψ) m) :
    ReflProvLe ψ (m + 100 * (reflFormLen φ + reflFormLen ψ + 1)) := by
  obtain ⟨a, ha, ⟨π⟩⟩ := h
  refine ⟨_, ?_, ⟨.mp (.axConjE2 φ ψ) π⟩⟩
  have h1 := reflFormLen_conj_le φ ψ
  have h2 := reflFormLen_impl_le (.conj φ ψ) ψ
  omega

private theorem reflProvLe_const {φ ψ : ReflForm 0} {m : Nat} (h : ReflProvLe ψ m) :
    ReflProvLe (.impl φ ψ) (m + 100 * (reflFormLen φ + reflFormLen ψ + 1)) := by
  obtain ⟨a, ha, ⟨π⟩⟩ := h
  refine ⟨_, ?_, ⟨.mp (.axK ψ φ) π⟩⟩
  have h1 := reflFormLen_impl_le φ ψ
  have h2 := reflFormLen_impl_le ψ (.impl φ ψ)
  omega

private theorem reflProvLe_id (φ : ReflForm 0) :
    ReflProvLe (.impl φ φ) (20000 * (reflFormLen φ + 1)) := by
  let π := ReflProof.mp (.mp (.axS φ (.impl φ φ) φ) (.axK φ (.impl φ φ))) (.axK φ φ)
  refine ⟨_, ?_, ⟨π⟩⟩
  have h1 := reflFormLen_impl_le φ φ
  have h2 := reflFormLen_impl_le (.impl φ φ) φ
  have h3 := reflFormLen_impl_le φ (.impl (.impl φ φ) φ)
  have h4 := reflFormLen_impl_le φ (.impl φ φ)
  have h5 := reflFormLen_impl_le (.impl φ (.impl φ φ)) (.impl φ φ)
  have h6 := reflFormLen_impl_le (.impl φ (.impl (.impl φ φ) φ))
    (.impl (.impl φ (.impl φ φ)) (.impl φ φ))
  omega

private theorem reflProvLe_syl {φ ψ χ : ReflForm 0} {m₁ m₂ : Nat}
    (h1 : ReflProvLe (.impl φ ψ) m₁) (h2 : ReflProvLe (.impl ψ χ) m₂) :
    ReflProvLe (.impl φ χ) (m₁ + m₂ + 20000 * (reflFormLen φ + reflFormLen ψ + reflFormLen χ + 1)) := by
  obtain ⟨a, ha, ⟨p1⟩⟩ := h1
  obtain ⟨b, hb, ⟨p2⟩⟩ := h2
  let πConst := ReflProof.mp (.axK (.impl ψ χ) φ) p2
  let π := ReflProof.mp (.mp (.axS φ ψ χ) πConst) p1
  refine ⟨_, ?_, ⟨π⟩⟩
  have e1 := reflFormLen_impl_le ψ χ
  have e2 := reflFormLen_impl_le φ (.impl ψ χ)
  have e3 := reflFormLen_impl_le (.impl ψ χ) (.impl φ (.impl ψ χ))
  have e4 := reflFormLen_impl_le φ ψ
  have e5 := reflFormLen_impl_le φ χ
  have e6 := reflFormLen_impl_le (.impl φ ψ) (.impl φ χ)
  have e7 := reflFormLen_impl_le (.impl φ (.impl ψ χ)) (.impl (.impl φ ψ) (.impl φ χ))
  omega

private theorem reflProvLe_contrapose {φ ψ : ReflForm 0} {m : Nat}
    (h : ReflProvLe (.impl φ ψ) m) :
    ReflProvLe (.impl (negRefl ψ) (negRefl φ))
      (m + 5000000 * (reflFormLen φ + reflFormLen ψ + 1)) := by
  -- Intuitionistic Hilbert contraposition from `K`, `S`, `mp`:
  -- `h1 : ¬ψ → (φ → ψ)` via `K`; `hA : ¬ψ → ((φ → ψ) → (φ → ⊥))` via `syl (K ¬ψ φ) (S φ ψ ⊥)`.
  have h1 : ReflProvLe (.impl (negRefl ψ) (.impl φ ψ))
      (m + 100 * (reflFormLen (negRefl ψ) + reflFormLen (.impl φ ψ) + 1)) :=
    reflProvLe_const h
  have hK : ReflProvLe (.impl (negRefl ψ) (.impl φ (negRefl ψ)))
      (reflFormLen (.impl (negRefl ψ) (.impl φ (negRefl ψ))) + 1) :=
    ⟨_, Nat.le_refl _, ⟨.axK (negRefl ψ) φ⟩⟩
  have hS : ReflProvLe (.impl (.impl φ (negRefl ψ)) (.impl (.impl φ ψ) (negRefl φ)))
      (reflFormLen (.impl (.impl φ (negRefl ψ)) (.impl (.impl φ ψ) (negRefl φ))) + 1) :=
    ⟨_, Nat.le_refl _, ⟨.axS φ ψ .bot⟩⟩
  have hA := reflProvLe_syl hK hS
  obtain ⟨a, ha, ⟨πA⟩⟩ := hA
  obtain ⟨b, hb, ⟨π1⟩⟩ := h1
  let π := ReflProof.mp (.mp (.axS (negRefl ψ) (.impl φ ψ) (negRefl φ)) πA) π1
  refine ⟨_, ?_, ⟨π⟩⟩
  have nb := reflFormLen_neg_le ψ
  have na := reflFormLen_neg_le φ
  have i1 := reflFormLen_impl_le φ ψ
  have i2 := reflFormLen_impl_le φ (negRefl ψ)
  have i3 := reflFormLen_impl_le (negRefl ψ) (.impl φ (negRefl ψ))
  have i4 := reflFormLen_impl_le (.impl φ ψ) (negRefl φ)
  have i5 := reflFormLen_impl_le (.impl φ (negRefl ψ)) (.impl (.impl φ ψ) (negRefl φ))
  have i6 := reflFormLen_impl_le (negRefl ψ) (.impl (.impl φ ψ) (negRefl φ))
  have i7 := reflFormLen_impl_le (negRefl ψ) (.impl φ ψ)
  have i8 := reflFormLen_impl_le (negRefl ψ) (negRefl φ)
  have i9 := reflFormLen_impl_le (.impl (negRefl ψ) (.impl φ ψ)) (.impl (negRefl ψ) (negRefl φ))
  have i10 := reflFormLen_impl_le (.impl (negRefl ψ) (.impl (.impl φ ψ) (negRefl φ)))
    (.impl (.impl (negRefl ψ) (.impl φ ψ)) (.impl (negRefl ψ) (negRefl φ)))
  omega

private theorem reflProvLe_pairImp {φ ψ χ : ReflForm 0} {m₁ m₂ : Nat}
    (h1 : ReflProvLe (.impl φ ψ) m₁) (h2 : ReflProvLe (.impl φ χ) m₂) :
    ReflProvLe (.impl φ (.conj ψ χ))
      (m₁ + m₂ + 5000000 * (reflFormLen φ + reflFormLen ψ + reflFormLen χ + 1)) := by
  have hCI : ReflProvLe (.impl ψ (.impl χ (.conj ψ χ)))
      (reflFormLen (.impl ψ (.impl χ (.conj ψ χ))) + 1) :=
    ⟨_, Nat.le_refl _, ⟨.axConjI ψ χ⟩⟩
  have hStep := reflProvLe_syl h1 hCI
  obtain ⟨a, ha, ⟨πStep⟩⟩ := hStep
  obtain ⟨b, hb, ⟨π2⟩⟩ := h2
  let π := ReflProof.mp (.mp (.axS φ χ (.conj ψ χ)) πStep) π2
  refine ⟨_, ?_, ⟨π⟩⟩
  have c1 := reflFormLen_conj_le ψ χ
  have i1 := reflFormLen_impl_le χ (.conj ψ χ)
  have i2 := reflFormLen_impl_le ψ (.impl χ (.conj ψ χ))
  have i3 := reflFormLen_impl_le φ (.impl χ (.conj ψ χ))
  have i4 := reflFormLen_impl_le φ χ
  have i5 := reflFormLen_impl_le φ (.conj ψ χ)
  have i6 := reflFormLen_impl_le (.impl φ χ) (.impl φ (.conj ψ χ))
  have i7 := reflFormLen_impl_le (.impl φ (.impl χ (.conj ψ χ)))
    (.impl (.impl φ χ) (.impl φ (.conj ψ χ)))
  omega

private theorem reflFormLen_allCon_le : reflFormLen reflAllConSent ≤ 100 := by
  simp only [reflFormLen, reflAllConSent, negRefl, ReflForm.rawLen, BinTerm.len,
    encodeForm, encodeBinTerm, Fin.val_zero, Nat.mul_zero, Nat.zero_add]
  rw [binNum_len]
  have h0 : bitLen 0 = 0 := bitLen_zero
  have hb0 : binNum (ctx := 1) 0 = .zero := by unfold binNum; rfl
  rw [hb0]
  simp only [encodeBinTerm]
  have h1 := bitLen_eight_mul_add_le (8 * cantorPair (8 * cantorPair 0 1 + 5) 0 + 2) 4 (by omega)
  have h2 := bitLen_eight_mul_add_le (cantorPair (8 * cantorPair 0 1 + 5) 0) 2 (by omega)
  have h3 := bitLen_cantorPair_le (8 * cantorPair 0 1 + 5) 0
  have h4 := bitLen_eight_mul_add_le (cantorPair 0 1) 5 (by omega)
  have h5 := bitLen_cantorPair_le 0 1
  have h6 : bitLen 1 = 1 := by rw [bitLen_pos (by omega), bitLen_zero]
  omega

private theorem reflAllCon_subst_binNum (n : Nat) :
    (negRefl (.prf (binNum (encodeForm (ctx := 0) .bot)) (.var 0))).subst
      (substOneBin (binNum n)) = reflConSent n := by
  simp only [negRefl, reflConSent, reflPrfSent, ReflForm.subst, BinTerm.subst, binNum_subst,
    substOneBin, Fin.cases_zero]

/-- **Concrete `FinitisticProofSystem` Instance (`reflProofSystem`, `[propext, Quot.sound]`):**
Instantiates `FinitisticProofSystem` unconditionally on the concrete syntactic Hilbert reflection
calculus `ReflProof`, verifying consistency, binary-numeral length bounds, efficient
diagonalization, and all length-tracked Pudlák–Hilbert–Bernays derivability conditions with zero
unproved hypotheses. -/
def reflProofSystem : FinitisticProofSystem where
  Form := ReflForm 0
  formLen := reflFormLen
  bot := .bot
  neg := negRefl
  impl := ReflForm.impl
  conj := ReflForm.conj
  prfSent := reflPrfSent
  allCon := reflAllConSent
  ProvLe := ReflProvLe
  provLe_mono := reflProvLe_mono
  consistent := fun m h => by
    obtain ⟨m', _, ⟨π⟩⟩ := h
    exact (reflProof_consistent m').false π
  mp_le := reflProvLe_mp
  negElim_le := reflProvLe_mp
  cProp := 5000000
  conjE1_le := fun h => reflProvLe_mono (by omega) (reflProvLe_conjE1 h)
  conjE2_le := fun h => reflProvLe_mono (by omega) (reflProvLe_conjE2 h)
  idImp_le := fun φ => reflProvLe_mono (by omega) (reflProvLe_id φ)
  constImp_le := fun h => reflProvLe_mono (by omega) (reflProvLe_const h)
  syl_le := fun h1 h2 => reflProvLe_mono (by omega) (reflProvLe_syl h1 h2)
  contrapose_le := fun h => reflProvLe_contrapose h
  pairImp_le := fun h1 h2 => reflProvLe_pairImp h1 h2
  cNegLen := 8
  neg_len := reflFormLen_neg_le
  cImplLen := 4
  impl_len := reflFormLen_impl_le
  cConjLen := 4
  conj_len := reflFormLen_conj_le
  cPrfLen := 12
  prfSent_len := reflFormLen_prfSent_le
  cMono := 200
  prf_mono := fun φ k₁ k₂ hk => by
    refine ⟨_, ?_, ⟨.prfMono φ hk⟩⟩
    have h1 := reflFormLen_prfSent_le φ k₁
    have h2 := reflFormLen_prfSent_le φ k₂
    have hbl : bitLen k₁ ≤ bitLen k₂ := bitLen_mono hk
    have h3 := reflFormLen_impl_le (reflPrfSent φ k₁) (reflPrfSent φ k₂)
    omega
  cProvMul := 24
  cProvAdd := 13
  cProvMul_pos := by omega
  hbl1_ext := fun h => by
    obtain ⟨m', hm', ⟨π⟩⟩ := h
    exact ⟨_, Nat.le_refl _, ⟨.provAx π hm'⟩⟩
  cMPMul := 1
  cMPAdd := 1
  cMPProof := 25000
  cMPMul_pos := Nat.le_refl 1
  hbl2_mp := fun φ ψ k₁ k₂ => by
    rw [Nat.one_mul]
    refine ⟨_, ?_, ⟨.prfMP φ ψ k₁ k₂⟩⟩
    have hbl1 : bitLen k₁ ≤ bitLen (k₁ + k₂) := bitLen_mono (Nat.le_add_right k₁ k₂)
    have hbl2 : bitLen k₂ ≤ bitLen (k₁ + k₂) := bitLen_mono (Nat.le_add_left k₂ k₁)
    have hblS : bitLen (k₁ + k₂ + 1) ≤ bitLen (k₁ + k₂) + 1 := by
      have hlt : k₁ + k₂ + 1 < 2 ^ (bitLen (k₁ + k₂) + 1) := by
        have := lt_two_pow_bitLen (k₁ + k₂)
        have hpos : 1 ≤ 2 ^ bitLen (k₁ + k₂) := Nat.one_le_two_pow
        rw [Nat.pow_succ]; omega
      exact bitLen_le_iff_lt_two_pow.mpr hlt
    have hi := reflFormLen_impl_le φ ψ
    have hp1 := reflFormLen_prfSent_le (.impl φ ψ) k₁
    have hp2 := reflFormLen_prfSent_le φ k₂
    have hp3 := reflFormLen_prfSent_le ψ (k₁ + k₂ + 1)
    have hc := reflFormLen_conj_le (reflPrfSent (.impl φ ψ) k₁) (reflPrfSent φ k₂)
    have hfin := reflFormLen_impl_le
      (.conj (reflPrfSent (.impl φ ψ) k₁) (reflPrfSent φ k₂))
      (reflPrfSent ψ (k₁ + k₂ + 1))
    omega
  cContraMul := 2
  cContraAdd := 1
  cContraProof := 5000000000
  cContraMul_pos := by omega
  hbl2_contra := fun φ k => by
    -- Contradiction from `Prf(φ, k) ∧ Prf(¬φ, k)` follows by commuting the conjunction into `prfMP φ ⊥ k k`.
    have hSwap : ReflProvLe
        (.impl (.conj (reflPrfSent φ k) (reflPrfSent (negRefl φ) k))
          (.conj (reflPrfSent (negRefl φ) k) (reflPrfSent φ k)))
        (30000000 * (reflFormLen (reflPrfSent φ k) + reflFormLen (reflPrfSent (negRefl φ) k) + 1)) := by
      have hE1 : ReflProvLe (.impl (.conj (reflPrfSent φ k) (reflPrfSent (negRefl φ) k))
          (reflPrfSent φ k)) _ := ⟨_, Nat.le_refl _, ⟨.axConjE1 _ _⟩⟩
      have hE2 : ReflProvLe (.impl (.conj (reflPrfSent φ k) (reflPrfSent (negRefl φ) k))
          (reflPrfSent (negRefl φ) k)) _ := ⟨_, Nat.le_refl _, ⟨.axConjE2 _ _⟩⟩
      have hP := reflProvLe_pairImp hE2 hE1
      refine reflProvLe_mono ?_ hP
      have hc := reflFormLen_conj_le (reflPrfSent φ k) (reflPrfSent (negRefl φ) k)
      have hi1 := reflFormLen_impl_le (.conj (reflPrfSent φ k) (reflPrfSent (negRefl φ) k))
        (reflPrfSent (negRefl φ) k)
      have hi2 := reflFormLen_impl_le (.conj (reflPrfSent φ k) (reflPrfSent (negRefl φ) k))
        (reflPrfSent φ k)
      omega
    have hMP : ReflProvLe
        (.impl (.conj (reflPrfSent (negRefl φ) k) (reflPrfSent φ k))
          (reflPrfSent .bot (2 * k + 1)))
        (reflFormLen (.impl (.conj (reflPrfSent (negRefl φ) k) (reflPrfSent φ k))
          (reflPrfSent .bot (2 * k + 1))) + 1) := by
      have h2k : k + k + 1 = 2 * k + 1 := by omega
      rw [← h2k]
      exact ⟨_, Nat.le_refl _, ⟨.prfMP φ .bot k k⟩⟩
    have hSyl := reflProvLe_syl hSwap hMP
    exact reflProvLe_mono (by
      have hp1 := reflFormLen_prfSent_le φ k
      have hn := reflFormLen_neg_le φ
      have hp2 := reflFormLen_prfSent_le (negRefl φ) k
      have hbl2 : bitLen (2 * k + 1) = bitLen k + 1 := bitLen_s1 k
      have hp3 := reflFormLen_prfSent_le .bot (2 * k + 1)
      have hb := reflFormLen_bot
      have hc1 := reflFormLen_conj_le (reflPrfSent φ k) (reflPrfSent (negRefl φ) k)
      have hc2 := reflFormLen_conj_le (reflPrfSent (negRefl φ) k) (reflPrfSent φ k)
      have hmp := reflFormLen_impl_le (.conj (reflPrfSent (negRefl φ) k) (reflPrfSent φ k))
        (reflPrfSent .bot (2 * k + 1))
      omega) hSyl
  cIntProof := 50000
  hbl3_int := fun φ k => by
    refine ⟨_, ?_, ⟨.prfProv φ k⟩⟩
    have hbl := bitLen_mul_add_le 24 13 k
    have hp1 := reflFormLen_prfSent_le φ k
    have hp2 := reflFormLen_prfSent_le (reflPrfSent φ k) (24 * k + 13)
    have hi := reflFormLen_impl_le (reflPrfSent φ k) (reflPrfSent (reflPrfSent φ k) (24 * k + 13))
    omega
  diagSent := ReflForm.diag
  dSize := 6
  dProof := 200000
  diag_size := reflFormLen_diag_le
  diag_equiv := fun k => (efficient_diagonal_lemma k).2
  cInst := 1500
  allCon_inst := fun m n hAll => by
    obtain ⟨a, ha, ⟨πAll⟩⟩ := hAll
    have hInst := ReflProof.allInst
      (negRefl (.prf (binNum (encodeForm (ctx := 0) .bot)) (.var 0))) (binNum n)
    rw [reflAllCon_subst_binNum n] at hInst
    refine ⟨_, ?_, ⟨.mp hInst πAll⟩⟩
    have h1 := reflFormLen_prfSent_le .bot n
    have h2 := reflFormLen_neg_le (reflPrfSent .bot n)
    have h3 := reflFormLen_impl_le reflAllConSent (reflConSent n)
    have hb := reflFormLen_bot
    have hall := reflFormLen_allCon_le
    change (reflFormLen (reflAllConSent.impl (reflConSent n)) + 1) + a + 1 ≤ m + 1500 * (bitLen n + 1)
    dsimp only [reflConSent] at h3 ⊢
    omega

/-! ### Extended Theory `T + ∀x, Con_T(x)` (`ReflProofPlusCon`) & Concrete Theorems 2–4 -/

/-- Extended proof system `T' := T + ∀x, Con_T(x)` adding the single universal consistency axiom
`reflAllConSent` to `ReflProof` (with full syntactic length charging). -/
inductive ReflProofPlusCon : ReflForm 0 → Nat → Type
  | ofBase {φ : ReflForm 0} {m : Nat} (π : ReflProof φ m) : ReflProofPlusCon φ m
  | allConAx : ReflProofPlusCon reflAllConSent (reflFormLen reflAllConSent + 1)
  | mp {φ ψ : ReflForm 0} {m₁ m₂ : Nat} :
      ReflProofPlusCon (.impl φ ψ) m₁ → ReflProofPlusCon φ m₂ → ReflProofPlusCon ψ (m₁ + m₂ + 1)

/-- Length-bounded provability in `T + ∀x, Con_T(x)`. -/
def ReflPlusConProvLe (φ : ReflForm 0) (m : Nat) : Prop :=
  ∃ m' : Nat, m' ≤ m ∧ Nonempty (ReflProofPlusCon φ m')

/-- **Choice-Free Standard-Model Soundness of `T + ∀x, Con_T(x)` (`reflProofPlusCon_sound`,
`[propext, Quot.sound]`):**
Adding the true universal consistency axiom `∀x, Con_T(x)` preserves soundness and consistency. -/
theorem reflProofPlusCon_sound {φ : ReflForm 0} {m : Nat} (π : ReflProofPlusCon φ m) :
    ReflSat Fin.elim0 φ := by
  induction π with
  | ofBase π0 => exact reflProof_sound π0
  | allConAx =>
      intro n hProv
      change ReflProvableLe (evalBinTerm (consEnv n Fin.elim0) (binNum (encodeForm (ctx := 0) .bot)))
        (evalBinTerm (consEnv n Fin.elim0) (.var 0)) at hProv
      rw [evalBinTerm_binNum] at hProv
      obtain ⟨ψ, m', hc, _, ⟨π'⟩⟩ := hProv
      obtain rfl := encodeForm_injective hc
      exact (reflProof_consistent m').false π'
  | mp _ _ ih1 ih2 => exact ih1 ih2

/-- `T + ∀x, Con_T(x)` is consistent (`IsEmpty (ReflProofPlusCon .bot m)`). -/
theorem reflProofPlusCon_consistent (m : Nat) : IsEmpty (ReflProofPlusCon .bot m) :=
  ⟨fun π => reflProofPlusCon_sound π⟩

/-- **`O(log n)` Proof-Length Upper Bound in `T + ∀x, Con_T(x)` (`t_plus_con_proves_con_n_in_log_length`,
`[propext, Quot.sound]`):**
By universal instantiation of `allConAx` at `binNum n`, `T + ∀x, Con_T(x)` proves `Con_T(n)` in
explicit logarithmic proof length `≤ 2500 * (bitLen n + 1)`. -/
theorem t_plus_con_proves_con_n_in_log_length (n : Nat) :
    ReflPlusConProvLe (reflConSent n) (2500 * (bitLen n + 1)) := by
  have hInst := ReflProof.allInst
    (negRefl (.prf (binNum (encodeForm (ctx := 0) .bot)) (.var 0))) (binNum n)
  rw [reflAllCon_subst_binNum n] at hInst
  refine ⟨_, ?_, ⟨.mp (.ofBase hInst) .allConAx⟩⟩
  have h1 := reflFormLen_prfSent_le .bot n
  have h2 := reflFormLen_neg_le (reflPrfSent .bot n)
  have h3 := reflFormLen_impl_le reflAllConSent (reflConSent n)
  have hb := reflFormLen_bot
  have hall := reflFormLen_allCon_le
  change (reflFormLen (reflAllConSent.impl (reflConSent n)) + 1) + (reflFormLen reflAllConSent + 1) + 1 ≤
    2500 * (bitLen n + 1)
  dsimp only [reflConSent] at h3 ⊢
  omega

/-- **Concrete Pudlák (1986) `Ω(n)` Lower Bound on `ReflProof`
(`reflProof_pudlak_con_n_lower_bound`, `[propext, Quot.sound]`):**
Every `ReflProof` of `Con_T(n)` has length `≥ n / C_T` for all `n ≥ N_0` (and `n ≤ C_T * m + N_0`
for all `n`), even though `|Con_T(n)| ≤ 400 * (bitLen n + 1)`. -/
theorem reflProof_pudlak_con_n_lower_bound :
    (∀ n : Nat, reflFormLen (reflConSent n) ≤ 400 * (bitLen n + 1)) ∧
    ∃ C_T N_0 : Nat, 1 ≤ C_T ∧
      (∀ n m : Nat, N_0 ≤ n → ReflProof (reflConSent n) m → n ≤ C_T * m) ∧
      (∀ n m : Nat, ReflProof (reflConSent n) m → n ≤ C_T * m + N_0) := by
  obtain ⟨C_T, N_0, hpos, h1, h2⟩ := pudlak_con_n_length_lower_bound reflProofSystem
  refine ⟨fun n => ?_, C_T, N_0, hpos, ?_, ?_⟩
  · have ha := reflFormLen_prfSent_le .bot n
    have hb := reflFormLen_neg_le (reflPrfSent .bot n)
    have hbot := reflFormLen_bot
    dsimp only [reflConSent]
    omega
  · intro n m hn π
    exact h1 n m hn ⟨m, Nat.le_refl m, ⟨π⟩⟩
  · intro n m π
    exact h2 n m ⟨m, Nat.le_refl m, ⟨π⟩⟩

/-- **Concrete Gödel (1936) / Pudlák (1986) Exponential Proof-Length Speedup on `ReflProof` vs.
`ReflProofPlusCon` (`reflProof_godel_pudlak_exponential_speedup`, `[propext, Quot.sound]`):**
For every polynomial `p : PolyBound`, there exists `n` such that `Con_T(n)` has a
`≤ 2500 * (bitLen n + 1)`-length proof in `T + ∀x, Con_T(x)` while EVERY proof of `Con_T(n)` in
`T` exceeds BOTH `p.eval (2500 * (bitLen n + 1))` and `p.eval (|Con_T(n)|)`. -/
theorem reflProof_godel_pudlak_exponential_speedup (p : PolyBound) :
    ∃ n : Nat,
      ReflPlusConProvLe (reflConSent n) (2500 * (bitLen n + 1)) ∧
      (∀ m : Nat, ReflProof (reflConSent n) m →
        p.eval (2500 * (bitLen n + 1)) < m ∧ p.eval (reflFormLen (reflConSent n)) < m) := by
  obtain ⟨n, hExt, hLB⟩ :=
    godel_pudlak_exponential_speedup reflProofSystem ReflPlusConProvLe 2500
      t_plus_con_proves_con_n_in_log_length p
  exact ⟨n, hExt, fun m π => hLB m ⟨m, Nat.le_refl m, ⟨π⟩⟩⟩

/-- **Concrete Gödel Second Incompleteness for `ReflProof` (`reflProof_second_incompleteness`,
`[propext, Quot.sound]`):**
`ReflProof` cannot prove its own universal consistency sentence `∀x, Con_T(x)` in any length `m`. -/
theorem reflProof_second_incompleteness (m : Nat) : IsEmpty (ReflProof reflAllConSent m) :=
  ⟨fun π => godel_second_incompleteness_from_pudlak reflProofSystem m ⟨m, Nat.le_refl m, ⟨π⟩⟩⟩

/-! ## Section 3: Computable `Peano` Finitistic Consistency Bridge & Unified Grand Synthesis -/

/-- Primitive-recursive finitistic consistency checker for `Foundation`'s `Peano` arithmetic:
returns `true` iff no derivation code `d ≤ n` is a valid `Peano` proof of falsum (`⌜⊥⌝ = 13`). -/
def peanoConRec : Nat → Bool
  | 0 => !PNP.ComputablePeanoProof.checkProofPeanoNat 0 13
  | n + 1 => peanoConRec n && !PNP.ComputablePeanoProof.checkProofPeanoNat (n + 1) 13

/-- `peanoConRec` is primitive recursive (compiled directly from `checkProofPeanoNat_primrec`). -/
theorem peanoConRec_primrec : Primrec peanoConRec := by
  have hStep : Primrec (fun n : Nat => !PNP.ComputablePeanoProof.checkProofPeanoNat n 13) :=
    Primrec.not.comp
      (PNP.ComputablePeanoProof.checkProofPeanoNat_primrec.comp Primrec.id (Primrec.const 13))
  have hRec : Primrec (fun n : Nat =>
      Nat.rec (motive := fun _ => Bool) (!PNP.ComputablePeanoProof.checkProofPeanoNat 0 13)
        (fun k ih => ih && !PNP.ComputablePeanoProof.checkProofPeanoNat (k + 1) 13) n) :=
    Primrec.nat_rec' (f := fun n : Nat => n) (g := fun _ : Nat => !PNP.ComputablePeanoProof.checkProofPeanoNat 0 13)
      (h := fun _ (p : Nat × Bool) => p.2 && !PNP.ComputablePeanoProof.checkProofPeanoNat (p.1 + 1) 13)
      Primrec.id
      (Primrec.const (!PNP.ComputablePeanoProof.checkProofPeanoNat 0 13))
      (Primrec.and.comp (Primrec.snd.comp Primrec.snd)
        (hStep.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))))
  refine hRec.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ k ih => simp only [peanoConRec, ih]

/-- Exact specification of `peanoConRec`: returns `true` iff every `d ≤ n` fails to be a `Peano`
proof of falsum (`PNP.FiniteObstruction.badCode d` / `Proof Peano d 13`). -/
theorem peanoConRec_iff_no_short_proof (n : Nat) :
    peanoConRec n = true ↔
      ∀ d : Nat, d ≤ n → ¬ FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano d 13 := by
  induction n with
  | zero =>
      simp only [peanoConRec, Bool.not_eq_true']
      rw [PNP.ComputablePeanoProof.checkProofPeanoNat_eq_false_iff]
      constructor
      · intro h d hd
        have hd0 : d = 0 := Nat.le_zero.mp hd
        subst hd0; exact h
      · intro h; exact h 0 (Nat.le_refl 0)
  | succ k ih =>
      simp only [peanoConRec, Bool.and_eq_true, Bool.not_eq_true',
        PNP.ComputablePeanoProof.checkProofPeanoNat_eq_false_iff, ih]
      constructor
      · rintro ⟨h1, h2⟩ d hd
        rcases Nat.lt_or_eq_of_le hd with hlt | rfl
        · exact h1 d (Nat.lt_succ_iff.mp hlt)
        · exact h2
      · intro h
        exact ⟨fun d hd => h d (Nat.le_succ_of_le hd), h (k + 1) (Nat.le_refl _)⟩

/-- **Bounded Arithmetic Second Incompleteness (`s12_cannot_prove_unbounded_con`,
`[propext, Quot.sound]`):**
1. No consistent `FinitisticProofSystem` `S` (including any sound reflection system interpretable
   in bounded arithmetic or Peano arithmetic) can prove its own unbounded consistency statement
   `∀x, Con_S(x)`.
2. In particular, `ReflProof` cannot prove `reflAllConSent`, and `FOS12` / `S¹₂` cannot prove
   totality of exponentiation (`expTotalSentence`). -/
theorem s12_cannot_prove_unbounded_con (S : FinitisticProofSystem) :
    (∀ L : Nat, ¬ S.ProvLe S.allCon L) ∧
    (∀ m : Nat, IsEmpty (ReflProof reflAllConSent m)) ∧
    IsEmpty (FOS12Proof BussBasicAx [] [expTotalSentence]) :=
  ⟨godel_second_incompleteness_from_pudlak S,
   reflProof_second_incompleteness,
   (foS12_cannot_prove_exp_total expGraphSpec (fun x y hsat =>
     Nat.le_of_eq ((sat_expGraphSpec_iff x y).mp hsat).symm)).2.2.1⟩

/-- **Unified Landmark Synthesis (`wilkie_paris_pudlak_grand_synthesis`, `[propext, Quot.sound]`):**
Composes all six core theorems of the Wilkie–Paris / Pudlák / Gödel package into a single
choice-free theorem:
1. **Wilkie–Paris (1987) `S¹₂ ⊬ Exp`:** Neither `FOS12` (over `BussBasicAx` or `ParikhBasicAx`),
   `FullS12`, `S¹₂`, `IS¹₂`, `FullIS12`, nor any `PV₁` function can prove/witness `∀x ∃y, y = 2^x`.
2. **Strict Separation `S¹₂ ⊊ S¹₂ + Exp`:** `FOS12` embeds into consistent `S¹₂ + Exp`, which
   proves the pure `L_BA` sentence `expTotalSentence` unprovable in `FOS12`.
3. **Cut vs. Cut-Free Exponential Speedup:** Explicit `O(k)`-size sequents `chainAntecedent k ⊢ P(b)`
   admitting `O(k)`-size proofs with cut while requiring `≥ 2^k`-size cut-free proofs.
4. **Pudlák (1986) `Ω(n)` Finitistic Consistency Lower Bound:** For `ReflProof`, `|Con_T(n)| = O(log n)`
   while every proof of `Con_T(n)` has length `≥ n / C_T` (for `n ≥ N_0`).
5. **Gödel (1936) / Pudlák (1986) Exponential Speedup:** `T + ∀x, Con_T(x)` is sound and proves
   `Con_T(n)` in `O(log n)` length, achieving superpolynomial (exponential) speedup over `T`.
6. **Gödel's Second Incompleteness Theorem:** Neither `ReflProof` nor any consistent
   `FinitisticProofSystem` can prove its own unbounded consistency sentence `∀x, Con_T(x)`. -/
theorem wilkie_paris_pudlak_grand_synthesis :
    -- (1) Wilkie–Paris: `FOS12` / `S¹₂` / `IS¹₂` / `PV₁` cannot prove or witness `Exp`
    (IsEmpty (FOS12Proof BussBasicAx [] [expTotalSentence]) ∧
     (∀ t : PV1Term false 1, IsEmpty (FullS12Proof [] [.exB t expGraphSpec])) ∧
     (∀ f : PV1Func false 1, ¬ (∀ x : Nat, 2 ^ x ≤ evalPV1Pure f (fun _ => x)))) ∧
    -- (2) Strict separation `S¹₂ ⊊ S¹₂ + Exp`
    (IsEmpty (S12PlusExpProof ([] : List (ExpForm 0)) [.bot]) ∧
     S12PlusExpProof [] [ofFOForm expTotalSentence]) ∧
    -- (3) Explicit `O(k)` vs. `≥ 2^k` cut vs. cut-free exponential speedup
    (∀ k : Nat,
      (∃ d : ChainLKProof true (chainAntecedent k) [.predP 1], d.size ≤ 29 * k + 11) ∧
      (∀ d : ChainLKProof false (chainAntecedent k) [.predP 1], 2 ^ k ≤ d.size)) ∧
    -- (4) Pudlák (1986) `Ω(n)` finitistic consistency lower bound on `ReflProof`
    ((∀ n : Nat, reflFormLen (reflConSent n) ≤ 400 * (bitLen n + 1)) ∧
     ∃ C_T N_0 : Nat, 1 ≤ C_T ∧
       ∀ n m : Nat, N_0 ≤ n → ReflProof (reflConSent n) m → n ≤ C_T * m) ∧
    -- (5) Gödel–Pudlák exponential proof-length speedup (`T + Con_T` vs. `T`)
    (∀ p : PolyBound, ∃ n : Nat,
      ReflPlusConProvLe (reflConSent n) (2500 * (bitLen n + 1)) ∧
      ∀ m : Nat, ReflProof (reflConSent n) m →
        p.eval (2500 * (bitLen n + 1)) < m ∧ p.eval (reflFormLen (reflConSent n)) < m) ∧
    -- (6) Gödel's Second Incompleteness Theorem for every `FinitisticProofSystem` & `ReflProof`
    ((∀ S : FinitisticProofSystem, ∀ L : Nat, ¬ S.ProvLe S.allCon L) ∧
     (∀ m : Nat, IsEmpty (ReflProof reflAllConSent m))) := by
  have hWP := foS12_cannot_prove_exp_total expGraphSpec
    (fun x y hsat => Nat.le_of_eq ((sat_expGraphSpec_iff x y).mp hsat).symm)
  obtain ⟨hSz, C_T, N_0, hpos, hLB, _⟩ := reflProof_pudlak_con_n_lower_bound
  refine ⟨⟨hWP.2.2.1, hWP.2.2.2.1, hWP.2.2.2.2.2.2.2⟩,
          ⟨s12PlusExp_consistent, s12PlusExp_proves_exp_total⟩,
          fun k => ⟨(cut_vs_cutfree_exponential_speedup k).2.1,
                    (cut_vs_cutfree_exponential_speedup k).2.2⟩,
          ⟨hSz, C_T, N_0, hpos, hLB⟩,
          reflProof_godel_pudlak_exponential_speedup,
          ⟨godel_second_incompleteness_from_pudlak, reflProof_second_incompleteness⟩⟩

end PNP.PudlakFinitisticConsistencyBounds

