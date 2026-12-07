/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuadraticResiduesAndCipollaCore
import PNP.JerabekModSqrtToFactoringReduction
import PNP.APC1ApproxCountingCore
import PNP.APC1RandomizedComplexity
import PNP.APC1WitnessingCore
import PNP.BDGMPDiffieHellmanAC0FregeProofs
import PNP.CookThapenPVReplacementBarrier

/-!
# Jeřábek's `APC₁` Witnessing of Factoring & Modular Square Roots and Cryptographic Barriers

This module connects the constructive modular square-root and Rabin–Jeřábek reduction machinery of
`PNP.QuadraticResiduesAndCipollaCore` and `PNP.JerabekModSqrtToFactoringReduction` directly to
Jeřábek's `APC₁` / `dWPHP` counting and witnessing infrastructure (`PNP.APC1ApproxCountingCore`,
`PNP.APC1RandomizedComplexity`, `PNP.APC1WitnessingCore`) and to our cryptographic proof-complexity
and bounded-arithmetic barrier interfaces (`PNP.BDGMPDiffieHellmanAC0FregeProofs`,
`PNP.CookThapenPVReplacementBarrier`), following Jeřábek (*Integer Factoring and Modular Square
Roots*, *J. Comput. Syst. Sci.* 82(2):380–394, 2016) and Jeřábek (*Approximate Counting in
Bounded Arithmetic*, *J. Symbolic Logic* 72(3):959–993, 2007):

1. **`APC₁` `dWPHP` Witnessing of `≥ 1/2`-Dense Predicates (`Section 1`):**
   - Bridges `ZeroErrorAlg` / `ProbGe` (`PNP.APC1RandomizedComplexity`) to `DWPHPWitness`
     (`PNP.APC1ApproxCountingCore`) and `dwphp_avoided_dense_half` /
     `dwphp_amplified_bad_tuples_bound` (`PNP.APC1WitnessingCore`): every `≥ 1/2`-dense Boolean
     predicate `P : Fin N → Bool` admits an explicit bad-seed enumeration `badSeedMap P` of size
     `a ≤ N / 2` such that every `DWPHPWitness (badSeedMap P) a N y` satisfies `P ⟨y, hy.1⟩ = true`
     (`apc1_dwphp_witnesses_half_dense`).
2. **`APC₁` Witnessing of Cipolla Non-Residues and Rabin Splits (`Section 2`):**
   - Proves `apc1_witnesses_cipolla_nonresidue`: for every odd prime `p` and nonzero quadratic
     residue `c ∈ ZMod p`, the 2-seed Cipolla predicate on `Fin (p * p)` satisfies `ProbGe _ 1 2`
     and the exact `APC₁` `dWPHP` witnessing criterion (every `dWPHP` witness yields a non-residue
     seed `t` with `(cipollaSqrt p c t)² = c`), with `t`-fold `dWPHP` error `≤ 2⁻ᵗ`.
   - Proves `apc1_witnesses_rabin_factor_split`: for every odd composite non-prime-power
     `n = a · b` (`gcd(a, b) = 1`, `1 < a, b`) and every modular square-root oracle `f`, the Rabin
     splitting predicate over `(ZMod n)ˣ` satisfies `ProbGe _ 1 2` and the exact `APC₁` `dWPHP`
     witnessing criterion (every `dWPHP` witness yields a nontrivial factor `1 < d < n ∧ d ∣ n`),
     with `t`-fold `dWPHP` error `≤ 2⁻ᵗ`.
3. **Jeřábek's `APC₁` Equivalence `MODSQRT ↔ FACT` (`Section 3`):**
   - Defines `DWPHPSelector` (a witnessing selector for `≥ 1/2`-dense `dWPHP` instances, capturing
     Jeřábek's `S¹₂ + dWPHP(PV)` witnessing semantics), `TotalModSqrtWitness`,
     `TotalOddDivisorWitness`, and `TotalOddFactorWitness`.
   - Proves `oddFactorWitness_iff_oddDivisorWitness` (constructive prime-power merging by strong
     induction) and `apc1_modSqrt_iff_factoring_witness`: relative to any `DWPHPSelector`,
     totality of `MODSQRT` for odd moduli is equivalent to nontrivial-divisor extraction and full
     prime-power factorization of odd integers.
4. **Blum-Integer `BDGMP` & Cook–Thapen `HardFactoringInterface` Bridge (`Section 4`):**
   - Connects `IsBlumInteger N p q` (`PNP.BDGMPDiffieHellmanAC0FregeProofs`) to our Rabin
     splitting theorem, proving that squaring `x ↦ x² mod N` is a random-self-reducible bijection
     on the quadratic-residue subgroup `QR(N) ⊆ (ZMod N)ˣ` with unique QR square roots
     (`blum_qr_unique_qr_sqrt`).
   - Instantiates `CookThapenPVReplacementBarrier.HardFactoringInterface` directly for any
     `BlumRabinParamFamily` (`BlumRabinParamFamily.toHardFactoringInterface`), using
     `BDGMPDiffieHellmanAC0FregeProofs.blum_distinct_sqrt_factors_N` inside `extractFactor`, and
     derives the `PV₁` replacement-barrier corollary `blum_rabin_bb_kpt_factors_modulus`.

## Scope Note

All finite counting bounds, `dWPHP` bad-seed reductions, `ProbGe` / `InAPC1_RP` certificates,
`DWPHPSelector` witnessing reductions, Blum-integer bijections, and `HardFactoringInterface`
instantiations are proved unconditionally in Lean 4. Object-level syntactic derivations of Euler's
criterion and quadratic-extension Frobenius inside `APC1Proof` are outside the scope of this
module and are modeled via the `APC1RandomizedComplexity` / `DWPHPSelector` witnessing interface.
-/

namespace PNP.JerabekAPC1FactoringAndSqrtWitness

open PNP.QuadraticResiduesAndCipollaCore
open PNP.JerabekModSqrtToFactoringReduction
open PNP.APC1ApproxCounting
open PNP.APC1RandomizedComplexity
open PNP.APC1WitnessingCore
open PNP.BDGMPDiffieHellmanAC0FregeProofs
open PNP.CookThapenPVReplacementBarrier
open PNP.KPTStudentTeacherAndT12PLS (natToBits natToBits_two_mul natToBits_two_mul_succ)

/-! ## Section 1: `APC₁` `dWPHP` Witnessing of `≥ 1/2`-Dense Predicates -/

section HalfDenseDWPHP

/-- Converts a zero-error randomized search algorithm `alg : R → Option α` into its Boolean
success-indicator predicate. -/
def zeroErrorBool {R α : Type} (alg : R → Option α) (r : R) : Bool :=
  (alg r).isSome

/-- The `acceptSet` of `zeroErrorBool alg` coincides with `successSeeds alg`. -/
theorem acceptSet_zeroErrorBool {R α : Type} [Fintype R] [DecidableEq R] (alg : R → Option α) :
    acceptSet (zeroErrorBool alg) = successSeeds alg := by
  ext r
  rw [mem_acceptSet, mem_successSeeds]
  rfl

/-- Any zero-error algorithm succeeding on at least `num / den` of `R` satisfies
`APC1RandomizedComplexity.ProbGe`. -/
theorem probGe_zeroErrorBool_of_card {R α : Type} [Fintype R] [DecidableEq R]
    (alg : R → Option α) {num den : Nat}
    (hcard : num * Fintype.card R ≤ den * (successSeeds alg).card) :
    ProbGe (zeroErrorBool alg) num den := by
  rw [probGe_iff, acceptSet_zeroErrorBool]
  exact hcard

/-- Canonical bad-seed list of a Boolean predicate `P : Fin N → Bool`: all indices `i : Fin N`
with `P i = false`. -/
def badFinList {N : Nat} (P : Fin N → Bool) : List (Fin N) :=
  (List.finRange N).filter fun i => !P i

/-- Every element of `badFinList P` satisfies `P i = false`. -/
theorem mem_badFinList {N : Nat} (P : Fin N → Bool) (i : Fin N) :
    i ∈ badFinList P ↔ P i = false := by
  simp [badFinList, List.mem_finRange]

/-- `badFinList P` has no duplicate elements. -/
theorem badFinList_nodup {N : Nat} (P : Fin N → Bool) : (badFinList P).Nodup :=
  (List.nodup_finRange N).filter _

/-- Length of `badFinList P` equals the cardinality of `(acceptSet P)ᶜ`. -/
theorem badFinList_length {N : Nat} (P : Fin N → Bool) :
    (badFinList P).length = (acceptSet P)ᶜ.card := by
  have htoFin : (badFinList P).toFinset = (acceptSet P)ᶜ := by
    ext i
    rw [List.mem_toFinset, mem_badFinList, mem_compl_acceptSet]
  rw [← htoFin, List.toFinset_card_of_nodup (badFinList_nodup P)]

/-- Explicit bad-seed surjection `badSeedMap P : Nat → Nat` enumerating every failing index
`i < N` (`P i = false`) on `[0, (badFinList P).length)`. -/
def badSeedMap {N : Nat} (P : Fin N → Bool) (k : Nat) : Nat :=
  let bs := badFinList P
  if hk : k < bs.length then (bs[k]).val else 0

/-- Every `dWPHP` witness avoiding `badSeedMap P` on `[0, (badFinList P).length)` satisfies
`P ⟨y, hy.1⟩ = true`. -/
theorem pred_true_of_dwphpWitness_badSeedMap {N : Nat} (P : Fin N → Bool) {y : Nat}
    (hy : DWPHPWitness (badSeedMap P) (badFinList P).length N y) :
    P ⟨y, hy.1⟩ = true := by
  by_contra hfalse
  have hPf : P ⟨y, hy.1⟩ = false := Bool.eq_false_iff.mpr hfalse
  have hmem : (⟨y, hy.1⟩ : Fin N) ∈ badFinList P := (mem_badFinList P _).mpr hPf
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  have hmap : badSeedMap P k = y := by
    unfold badSeedMap
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hk), hget]
  exact hy.2 k hk hmap

/-- **General `APC₁` `dWPHP` Witnessing Criterion (`apc1_dwphp_witnesses_half_dense`):**
for ANY Boolean predicate `P : Fin N → Bool` satisfying `ProbGe P 1 2` (`N ≤ 2 * |acceptSet P|`),
letting `a = (badFinList P).length`:
1. `2 * a ≤ N` (exact `dWPHP(a, N)` stretch condition),
2. every `DWPHPWitness (badSeedMap P) a N y` satisfies `P ⟨y, hy.1⟩ = true`,
3. for `0 < N`, a `dWPHP` witness exists (`dwphp_witness_exists`),
4. the avoided witness set in `Fin N` has density `≥ 1/2` (`dwphp_avoided_dense_half`), and
5. `t`-fold amplification has failing tuple count `≤ N^t / 2^t`
   (`dwphp_amplified_bad_tuples_bound`). -/
theorem apc1_dwphp_witnesses_half_dense {N : Nat} (hN : 0 < N) (P : Fin N → Bool)
    (hProb : ProbGe P 1 2) :
    let a := (badFinList P).length
    2 * a ≤ N ∧
    (∀ y (hy : DWPHPWitness (badSeedMap P) a N y), P ⟨y, hy.1⟩ = true) ∧
    (∃ y, DWPHPWitness (badSeedMap P) a N y ∧ ∃ hlt : y < N, P ⟨y, hlt⟩ = true) ∧
    N ≤ 2 * (avoidedFinset a N (badSeedMap P)).card ∧
    ∀ t : Nat,
      2 ^ t * (Finset.univ.filter fun rs : Fin t → Fin N =>
        ∀ i : Fin t, isHitBool a N (badSeedMap P) (rs i) = true).card ≤
      Fintype.card (Fin t → Fin N) := by
  have hcard : N ≤ 2 * (acceptSet P).card := by
    have h := (probGe_iff P 1 2).mp hProb
    simpa [Fintype.card_fin] using h
  have hpart := acceptSet_card_add_compl P
  rw [Fintype.card_fin] at hpart
  have h2a : 2 * (badFinList P).length ≤ N := by
    rw [badFinList_length]; omega
  refine ⟨h2a, fun y hy => pred_true_of_dwphpWitness_badSeedMap P hy, ?_,
    dwphp_avoided_dense_half (badFinList P).length N hN h2a (badSeedMap P),
    fun t => dwphp_amplified_bad_tuples_bound (badFinList P).length N t hN h2a (badSeedMap P)⟩
  obtain ⟨y, hy⟩ := dwphp_witness_exists (badFinList P).length (badSeedMap P) N (by omega)
  exact ⟨y, hy, hy.1, pred_true_of_dwphpWitness_badSeedMap P hy⟩

/-- Helper transporting `ProbGe` across a finite equivalence `e : R ≃ Fin N`. -/
theorem probGe_of_equiv {R : Type} [Fintype R] [DecidableEq R] {N : Nat} (e : R ≃ Fin N)
    (D : R → Bool) {num den : Nat} (h : ProbGe D num den) :
    ProbGe (fun k : Fin N => D (e.symm k)) num den := by
  rw [probGe_iff] at h ⊢
  have hcardR : Fintype.card R = N := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hcardAcc : (acceptSet (fun k : Fin N => D (e.symm k))).card = (acceptSet D).card := by
    refine Finset.card_bij (fun k _ => e.symm k) ?_ ?_ ?_
    · intro k hk; rw [mem_acceptSet] at hk ⊢; exact hk
    · intro k₁ _ k₂ _ heq; exact e.symm.injective heq
    · intro r hr
      refine ⟨e r, ?_, e.symm_apply_apply r⟩
      rw [mem_acceptSet] at hr ⊢
      simpa using hr
  rw [Fintype.card_fin, hcardAcc]
  rwa [hcardR] at h

end HalfDenseDWPHP

/-! ## Section 2: `APC₁` Witnessing of Cipolla Non-Residues and Rabin Splits -/

/-- Decodes `k : Fin (p * p)` into a pair of Cipolla seeds `(t₁, t₂) : ZMod p × ZMod p`. -/
def decodeSeedPair (p : Nat) [NeZero p] (k : Fin (p * p)) : ZMod p × ZMod p :=
  (((k.val / p : Nat) : ZMod p), ((k.val % p : Nat) : ZMod p))

/-- Bijection between `ZMod p × ZMod p` and `Fin (p * p)` via Euclidean division. -/
def seedPairEquiv (p : Nat) [NeZero p] : ZMod p × ZMod p ≃ Fin (p * p) where
  toFun pair := ⟨pair.1.val * p + pair.2.val, by
    have h1 : pair.1.val < p := ZMod.val_lt pair.1
    have h2 : pair.2.val < p := ZMod.val_lt pair.2
    have hle : pair.1.val + 1 ≤ p := h1
    have hmul : (pair.1.val + 1) * p ≤ p * p := Nat.mul_le_mul_right p hle
    nlinarith⟩
  invFun := decodeSeedPair p
  left_inv pair := by
    have hp : 0 < p := NeZero.pos p
    have h2 : pair.2.val < p := ZMod.val_lt pair.2
    have hdiv : (pair.1.val * p + pair.2.val) / p = pair.1.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt h2, Nat.add_zero]
    have hmod : (pair.1.val * p + pair.2.val) % p = pair.2.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    ext
    · change (((pair.1.val * p + pair.2.val) / p : Nat) : ZMod p) = pair.1
      rw [hdiv, ZMod.natCast_zmod_val]
    · change (((pair.1.val * p + pair.2.val) % p : Nat) : ZMod p) = pair.2
      rw [hmod, ZMod.natCast_zmod_val]
  right_inv k := by
    have hp : 0 < p := NeZero.pos p
    have hq_lt : k.val / p < p := Nat.div_lt_of_lt_mul k.isLt
    have hr_lt : k.val % p < p := Nat.mod_lt k.val hp
    ext
    change (((k.val / p : Nat) : ZMod p).val * p + ((k.val % p : Nat) : ZMod p).val) = k.val
    rw [ZMod.val_natCast_of_lt hq_lt, ZMod.val_natCast_of_lt hr_lt, Nat.mul_comm]
    exact Nat.div_add_mod k.val p

/-- Boolean 2-seed Cipolla non-residue predicate on `Fin (p * p)`. -/
def cipollaPairPred (p : Nat) [NeZero p] (c : ZMod p) (k : Fin (p * p)) : Bool :=
  let pair := decodeSeedPair p k
  decide (pair.1 ∈ cipollaGoodSeeds p c ∨ pair.2 ∈ cipollaGoodSeeds p c)

/-- Extracts the good Cipolla non-residue seed from a 2-seed index `k : Fin (p * p)`. -/
def cipollaPairExtractSeed (p : Nat) [NeZero p] (c : ZMod p) (k : Fin (p * p)) : ZMod p :=
  let pair := decodeSeedPair p k
  if pair.1 ∈ cipollaGoodSeeds p c then pair.1 else pair.2

/-- **Jeřábek `APC₁` Witnessing of Cipolla Non-Residues (`apc1_witnesses_cipolla_nonresidue`):**
for every odd prime `p` and nonzero quadratic residue `c : ZMod p`:
1. The 2-seed Cipolla predicate `cipollaPairPred p c` on `Fin (p * p)` satisfies
   `ProbGe (cipollaPairPred p c) 1 2`;
2. Letting `a = (badFinList (cipollaPairPred p c)).length`, we have `2 * a ≤ p * p`, and EVERY
   `DWPHPWitness (badSeedMap (cipollaPairPred p c)) a (p * p) y` extracts a non-residue seed
   `t = cipollaPairExtractSeed p c ⟨y, hy.1⟩` satisfying `t² - c ∈ quadNonResidues p` and
   `(cipollaSqrt p c t)² = c`;
3. `t`-fold `dWPHP` amplification bounds bad-tuple density by `2⁻ᵗ`. -/
theorem apc1_witnesses_cipolla_nonresidue {p : Nat} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {c : ZMod p} (hc : c ≠ 0) (hsq : IsSquare c) :
    let P := cipollaPairPred p c
    let a := (badFinList P).length
    ProbGe P 1 2 ∧
    2 * a ≤ p * p ∧
    (∀ y (hy : DWPHPWitness (badSeedMap P) a (p * p) y),
      let t := cipollaPairExtractSeed p c ⟨y, hy.1⟩
      t ^ 2 - c ∈ quadNonResidues p ∧ (cipollaSqrt p c t) ^ 2 = c) ∧
    (∃ y, DWPHPWitness (badSeedMap P) a (p * p) y) ∧
    ∀ t : Nat,
      2 ^ t * (Finset.univ.filter fun rs : Fin t → Fin (p * p) =>
        ∀ i : Fin t, isHitBool a (p * p) (badSeedMap P) (rs i) = true).card ≤
      Fintype.card (Fin t → Fin (p * p)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hpp : 0 < p * p := Nat.mul_pos hp.out.pos hp.out.pos
  let D : ZMod p × ZMod p → Bool := fun pair =>
    decide (pair.1 ∈ cipollaGoodSeeds p c ∨ pair.2 ∈ cipollaGoodSeeds p c)
  have hProbD : ProbGe D 1 2 := by
    rw [probGe_iff, Fintype.card_prod, ZMod.card, Nat.one_mul]
    have hacc : acceptSet D = cipollaGoodSeedPairs p c := by
      ext pair
      simp [acceptSet, D, cipollaGoodSeedPairs]
    rw [hacc]
    exact cipolla_two_seed_density_ge_half hp2 hc hsq
  have hProbP : ProbGe (cipollaPairPred p c) 1 2 :=
    probGe_of_equiv (seedPairEquiv p) D hProbD
  obtain ⟨h2a, hpred, hex, _, hamp⟩ :=
    apc1_dwphp_witnesses_half_dense hpp (cipollaPairPred p c) hProbP
  refine ⟨hProbP, h2a, ?_, ?_, hamp⟩
  · intro y hy
    have htrue := hpred y hy
    simp only [cipollaPairPred, decide_eq_true_eq] at htrue
    dsimp only [cipollaPairExtractSeed]
    split_ifs with h1
    · have hnr : (decodeSeedPair p ⟨y, hy.1⟩).1 ^ 2 - c ∈ quadNonResidues p := by
        simpa [cipollaGoodSeeds] using h1
      exact ⟨hnr, (cipolla_sqrt_correct hp2 hsq hnr).2⟩
    · have h2 : (decodeSeedPair p ⟨y, hy.1⟩).2 ∈ cipollaGoodSeeds p c :=
        htrue.resolve_left h1
      have hnr : (decodeSeedPair p ⟨y, hy.1⟩).2 ^ 2 - c ∈ quadNonResidues p := by
        simpa [cipollaGoodSeeds] using h2
      exact ⟨hnr, (cipolla_sqrt_correct hp2 hsq hnr).2⟩
  · obtain ⟨y, hy, _⟩ := hex
    exact ⟨y, hy⟩

/-- **Jeřábek `APC₁` Witnessing of Rabin Factor Splitting (`apc1_witnesses_rabin_factor_split`):**
for every odd composite non-prime-power `n = a · b` (`Nat.Coprime a b`, `1 < a, b`) and EVERY
deterministic square-root oracle `f : ZMod n → ZMod n`, letting `M = Fintype.card (ZMod n)ˣ`
and `e : (ZMod n)ˣ ≃ Fin M`:
1. The indexed Rabin splitting predicate `P k := (rabinSplitStep n f (e.symm k)).isSome` satisfies
   `ProbGe P 1 2`;
2. Letting `aBad = (badFinList P).length`, we have `2 * aBad ≤ M`, and EVERY
   `DWPHPWitness (badSeedMap P) aBad M y` yields a nontrivial divisor `d` of `n`
   (`rabinSplitStep n f (e.symm ⟨y, hy.1⟩) = some d ∧ 1 < d ∧ d < n ∧ d ∣ n`);
3. `t`-fold `dWPHP` amplification bounds bad-tuple density by `2⁻ᵗ`. -/
theorem apc1_witnesses_rabin_factor_split {n a b : Nat} [NeZero n] (hodd : Odd n)
    (hab : n = a * b) (hcop : Nat.Coprime a b) (ha : 1 < a) (hb : 1 < b)
    (f : ZMod n → ZMod n)
    (hf : ∀ x : (ZMod n)ˣ, (f ((x : ZMod n) ^ 2)) ^ 2 = (x : ZMod n) ^ 2)
    (e : (ZMod n)ˣ ≃ Fin (Fintype.card (ZMod n)ˣ)) :
    let M := Fintype.card (ZMod n)ˣ
    let P : Fin M → Bool := fun k => zeroErrorBool (rabinSplitStep n f) (e.symm k)
    let aBad := (badFinList P).length
    ProbGe P 1 2 ∧
    2 * aBad ≤ M ∧
    (∀ y (hy : DWPHPWitness (badSeedMap P) aBad M y),
      ∃ d, rabinSplitStep n f (e.symm ⟨y, hy.1⟩) = some d ∧ 1 < d ∧ d < n ∧ d ∣ n) ∧
    (∃ y, DWPHPWitness (badSeedMap P) aBad M y) ∧
    ∀ t : Nat,
      2 ^ t * (Finset.univ.filter fun rs : Fin t → Fin M =>
        ∀ i : Fin t, isHitBool aBad M (badSeedMap P) (rs i) = true).card ≤
      Fintype.card (Fin t → Fin M) := by
  have hMpos : 0 < Fintype.card (ZMod n)ˣ := Fintype.card_pos_iff.mpr ⟨1⟩
  have hhalf := rabin_split_density_ge_half hodd hab hcop ha hb f hf
  have hProbD : ProbGe (zeroErrorBool (rabinSplitStep n f)) 1 2 :=
    probGe_zeroErrorBool_of_card (rabinSplitStep n f) (by simpa using hhalf)
  have hProbP : ProbGe (fun k => zeroErrorBool (rabinSplitStep n f) (e.symm k)) 1 2 :=
    probGe_of_equiv e _ hProbD
  obtain ⟨h2a, hpred, hex, _, hamp⟩ :=
    apc1_dwphp_witnesses_half_dense hMpos _ hProbP
  refine ⟨hProbP, h2a, ?_, ?_, hamp⟩
  · intro y hy
    have htrue := hpred y hy
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp htrue
    exact ⟨d, hd, rabinSplitStep_sound n f _ d hd⟩
  · obtain ⟨y, hy, _⟩ := hex
    exact ⟨y, hy⟩

/-! ## Section 3: Jeřábek's `APC₁` Equivalence `MODSQRT ↔ FACT` -/

/-- An `APC₁` `dWPHP` witness selector: given any map `f : Nat → Nat` and positive stretch
`2 * a ≤ b` (`0 < b`), selects a point `y < b` outside `f([0, a))`. In the standard model this
is realized unconditionally by `dwphp_witness_exists`; structurally it captures the `dWPHP(PV)`
oracle of Jeřábek's `APC₁` witnessing theorem. -/
structure DWPHPSelector where
  -- Selects a dual-WPHP witness `y < b` missed by `f` on `[0, a)`.
  select : (f : Nat → Nat) → (a b : Nat) → 0 < b → 2 * a ≤ b → { y : Nat // DWPHPWitness f a b y }

/-- Standard-model constructive realization of `DWPHPSelector` via `dwphp_witness_exists`. -/
noncomputable def standardDWPHPSelector : DWPHPSelector where
  select f a b hb hab :=
    let h := dwphp_witness_exists a f b (by omega)
    ⟨Classical.choose h, Classical.choose_spec h⟩

/-- Total modular square-root witness for odd moduli: returns `r < n` with `r² ≡ c [MOD n]`
for every odd `n`, `Nat.Coprime c n`, and quadratic residue `c` modulo `n`. -/
structure TotalModSqrtWitness where
  -- Returns a certified modular square root `r` of `c` modulo odd `n`.
  sqrtOf : ∀ (n c : Nat), Odd n → Nat.Coprime c n → (∃ s : Nat, s ^ 2 ≡ c [MOD n]) →
    { r : Nat // r ^ 2 ≡ c [MOD n] ∧ r < n }

/-- Total nontrivial-divisor witness for odd composite integers. -/
structure TotalOddDivisorWitness where
  -- Returns a nontrivial divisor `1 < d < n`, `d ∣ n` of every odd composite `n`.
  divOf : ∀ (n : Nat), 2 ≤ n → Odd n → ¬ n.Prime → { d : Nat // 1 < d ∧ d < n ∧ d ∣ n }

/-- Total prime-power factorization witness for all positive odd integers. -/
structure TotalOddFactorWitness where
  -- Returns a verified `OddFactorization n` for every positive odd integer `n`.
  facOf : ∀ (n : Nat), 1 ≤ n → Odd n → OddFactorization n

/-- Inserts a prime power `(p, e)` into a canonical list of distinct prime powers, adding
exponents if `p` already occurs. -/
def insertPrimePow (p e : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(p, e)]
  | (q, f) :: rest =>
      if p = q then (q, f + e) :: rest
      else (q, f) :: insertPrimePow p e rest

/-- Merges two lists of distinct prime powers by combining exponents on shared primes. -/
def mergePrimePows : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], ys => ys
  | (p, e) :: xs, ys => mergePrimePows xs (insertPrimePow p e ys)

/-- Product of `p ^ e` over a `(Nat × Nat)` prime-power list. -/
def primePowListProd (xs : List (Nat × Nat)) : Nat :=
  (xs.map fun pe => pe.1 ^ pe.2).prod

/-- `insertPrimePow` multiplies `primePowListProd` by `p ^ e`. -/
theorem primePowListProd_insert (p e : Nat) :
    ∀ xs : List (Nat × Nat),
      primePowListProd (insertPrimePow p e xs) = p ^ e * primePowListProd xs
  | [] => by simp [insertPrimePow, primePowListProd]
  | (q, f) :: rest => by
      unfold insertPrimePow
      split_ifs with hpq
      · subst hpq
        simp only [primePowListProd, List.map_cons, List.prod_cons, pow_add]
        ring
      · simp only [primePowListProd, List.map_cons, List.prod_cons]
        have ih := primePowListProd_insert p e rest
        unfold primePowListProd at ih
        rw [ih]
        ring

/-- `insertPrimePow` preserves odd primality and positivity of exponents. -/
theorem insertPrimePow_spec {p e : Nat} (hp : p.Prime ∧ p ≠ 2) (he : 1 ≤ e) :
    ∀ xs : List (Nat × Nat),
      (∀ x ∈ xs, (x.1.Prime ∧ x.1 ≠ 2) ∧ 1 ≤ x.2) →
      (xs.map Prod.fst).Nodup →
      (∀ x ∈ insertPrimePow p e xs, (x.1.Prime ∧ x.1 ≠ 2) ∧ 1 ≤ x.2) ∧
      ((insertPrimePow p e xs).map Prod.fst).Nodup
  | [], _, _ => by
      simp [insertPrimePow, hp, he]
  | (q, f) :: rest, hall, hnod => by
      have hnod' := List.nodup_cons.mp hnod
      have hqf := hall (q, f) List.mem_cons_self
      have hrest : ∀ x ∈ rest, (x.1.Prime ∧ x.1 ≠ 2) ∧ 1 ≤ x.2 :=
        fun x hx => hall x (List.mem_cons_of_mem _ hx)
      unfold insertPrimePow
      split_ifs with hpq
      · refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact ⟨hqf.1, by omega⟩
          · exact hrest x hmem
        · simpa using hnod
      · have ih := insertPrimePow_spec hp he rest hrest hnod'.2
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact hqf
          · exact ih.1 x hmem
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih.2⟩
          intro hq_in
          have hmem_insert : ∀ ys : List (Nat × Nat),
              q ∈ (insertPrimePow p e ys).map Prod.fst → q = p ∨ q ∈ ys.map Prod.fst := by
            intro ys
            induction ys with
            | nil =>
                simp [insertPrimePow]
            | cons hd tl ihtl =>
                intro hmem
                unfold insertPrimePow at hmem
                split_ifs at hmem with heq
                · simp only [List.map_cons, List.mem_cons] at hmem ⊢
                  rcases hmem with rfl | htl
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr htl)
                · simp only [List.map_cons, List.mem_cons] at hmem ⊢
                  rcases hmem with rfl | htl
                  · exact Or.inr (Or.inl rfl)
                  · rcases ihtl htl with hqp | hqtl
                    · exact Or.inl hqp
                    · exact Or.inr (Or.inr hqtl)
          rcases hmem_insert rest hq_in with hqp | hqr
          · exact hpq hqp.symm
          · exact hnod'.1 hqr

/-- `mergePrimePows` multiplies products and preserves distinctness and odd primality. -/
theorem mergePrimePows_spec :
    ∀ xs ys : List (Nat × Nat),
      (∀ x ∈ xs, (x.1.Prime ∧ x.1 ≠ 2) ∧ 1 ≤ x.2) →
      (∀ y ∈ ys, (y.1.Prime ∧ y.1 ≠ 2) ∧ 1 ≤ y.2) →
      (ys.map Prod.fst).Nodup →
      primePowListProd (mergePrimePows xs ys) = primePowListProd xs * primePowListProd ys ∧
      (∀ z ∈ mergePrimePows xs ys, (z.1.Prime ∧ z.1 ≠ 2) ∧ 1 ≤ z.2) ∧
      ((mergePrimePows xs ys).map Prod.fst).Nodup
  | [], ys, _, hys, hnod => by
      exact ⟨by simp [mergePrimePows, primePowListProd], hys, hnod⟩
  | (p, e) :: xs, ys, hxs, hys, hnod => by
      have hpe := hxs (p, e) List.mem_cons_self
      have hxs' : ∀ x ∈ xs, (x.1.Prime ∧ x.1 ≠ 2) ∧ 1 ≤ x.2 :=
        fun x hx => hxs x (List.mem_cons_of_mem _ hx)
      have hins := insertPrimePow_spec hpe.1 hpe.2 ys hys hnod
      have ih := mergePrimePows_spec xs (insertPrimePow p e ys) hxs' hins.1 hins.2
      refine ⟨?_, ih.2.1, ih.2.2⟩
      rw [mergePrimePows, ih.1, primePowListProd_insert]
      simp only [primePowListProd, List.map_cons, List.prod_cons]
      ring

/-- Builds an `OddFactorization n` from a verified distinct odd prime-power list. -/
def oddFactorizationOfList {n : Nat} (xs : List (Nat × Nat))
    (hspec : ∀ x ∈ xs, (x.1.Prime ∧ x.1 ≠ 2) ∧ 1 ≤ x.2)
    (hnod : (xs.map Prod.fst).Nodup)
    (hprod : primePowListProd xs = n) : OddFactorization n :=
  OddFactorization.mk
    xs.length
    (fun i => (xs.get i).1)
    (fun i => (xs.get i).2)
    (fun i => (hspec (xs.get i) (List.get_mem xs i)).1)
    (fun i => (hspec (xs.get i) (List.get_mem xs i)).2)
    (fun i j hij => by
      let ps := xs.map Prod.fst
      have hnod_get := List.nodup_iff_injective_get.mp hnod
      have hi : i.val < ps.length := by simp [ps]
      have hj : j.val < ps.length := by simp [ps]
      have heq : ps.get ⟨i.val, hi⟩ = ps.get ⟨j.val, hj⟩ := by
        simpa [ps] using hij
      have hval := hnod_get heq
      have hval' : i.val = j.val := congrArg (fun x : Fin ps.length => x.val) hval
      exact Fin.ext hval')
    (by
      have hmap : ((List.finRange xs.length).map fun i => (xs.get i).1 ^ (xs.get i).2) =
          xs.map fun pe => pe.1 ^ pe.2 := by
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          simp
      rw [hmap]
      exact hprod)

/-- Converts an `OddFactorization n` to its underlying list of `(prime, exp)` pairs. -/
def oddFactorizationToList {n : Nat} (F : OddFactorization n) : List (Nat × Nat) :=
  (List.finRange F.len).map fun i => (F.prime i, F.exp i)

/-- Well-founded recursive builder of `OddFactorization m` from a `TotalOddDivisorWitness`. -/
def buildOddFactorization (D : TotalOddDivisorWitness) (m : Nat) (hm1 : 1 ≤ m) (hmodd : Odd m) :
    OddFactorization m :=
  if hm_eq1 : m = 1 then
    hm_eq1 ▸ oddFactorizationOfList [] (by simp) (by simp) (by simp [primePowListProd])
  else if hm_prime : m.Prime then
    have hm2 : m ≠ 2 := by
      intro h2; subst h2; obtain ⟨k, hk⟩ := hmodd; omega
    oddFactorizationOfList [(m, 1)]
      (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨⟨hm_prime, hm2⟩, le_rfl⟩)
      (by simp)
      (by simp [primePowListProd])
  else
    let d := (D.divOf m (by omega) hmodd hm_prime).1
    have hd_spec := (D.divOf m (by omega) hmodd hm_prime).2
    have hq_mul : d * (m / d) = m := Nat.mul_div_cancel' hd_spec.2.2
    have hd_odd : Odd d := by
      have h := hmodd; rw [← hq_mul] at h; exact (Nat.odd_mul.mp h).1
    have hq_odd : Odd (m / d) := by
      have h := hmodd; rw [← hq_mul] at h; exact (Nat.odd_mul.mp h).2
    have hq_pos : 1 ≤ m / d := by
      rcases Nat.eq_zero_or_pos (m / d) with h0 | hpos
      · rw [h0, mul_zero] at hq_mul; omega
      · exact hpos
    have hd_lt : d < m := hd_spec.2.1
    have hq_lt : m / d < m := Nat.div_lt_self (by omega) hd_spec.1
    let Fd := buildOddFactorization D d (by omega) hd_odd
    let Fq := buildOddFactorization D (m / d) hq_pos hq_odd
    have hFd_spec : ∀ x ∈ oddFactorizationToList Fd, (x.1.Prime ∧ x.1 ≠ 2) ∧ 1 ≤ x.2 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact ⟨Fd.prime_spec i, Fd.exp_pos i⟩
    have hFq_spec : ∀ x ∈ oddFactorizationToList Fq, (x.1.Prime ∧ x.1 ≠ 2) ∧ 1 ≤ x.2 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact ⟨Fq.prime_spec i, Fq.exp_pos i⟩
    have hFq_nod : ((oddFactorizationToList Fq).map Prod.fst).Nodup := by
      have : (oddFactorizationToList Fq).map Prod.fst = (List.finRange Fq.len).map Fq.prime := by
        simp [oddFactorizationToList, List.map_map, Function.comp_def]
      rw [this]
      exact (List.nodup_finRange Fq.len).map Fq.prime_inj
    have hmrg := mergePrimePows_spec (oddFactorizationToList Fd) (oddFactorizationToList Fq)
      hFd_spec hFq_spec hFq_nod
    have hprod_m : primePowListProd
        (mergePrimePows (oddFactorizationToList Fd) (oddFactorizationToList Fq)) = m := by
      rw [hmrg.1]
      have hpd : primePowListProd (oddFactorizationToList Fd) = d := by
        simpa [primePowListProd, oddFactorizationToList, List.map_map, Function.comp_def]
          using Fd.prod_eq
      have hpq : primePowListProd (oddFactorizationToList Fq) = m / d := by
        simpa [primePowListProd, oddFactorizationToList, List.map_map, Function.comp_def]
          using Fq.prod_eq
      rw [hpd, hpq, hq_mul]
    oddFactorizationOfList
      (mergePrimePows (oddFactorizationToList Fd) (oddFactorizationToList Fq))
      hmrg.2.1 hmrg.2.2 hprod_m
termination_by m

/-- Constructively builds a `TotalOddFactorWitness` from any `TotalOddDivisorWitness` by strong
recursion and `mergePrimePows`. -/
def oddFactorWitnessOfDivisor (D : TotalOddDivisorWitness) : TotalOddFactorWitness where
  facOf := buildOddFactorization D

/-- Constructively builds a `TotalOddDivisorWitness` from any `TotalOddFactorWitness`. -/
def oddDivisorWitnessOfFactor (F : TotalOddFactorWitness) : TotalOddDivisorWitness where
  divOf n hn hodd hcomp :=
    let Fn := F.facOf n (by omega) hodd
    have hlen_pos : 0 < Fn.len := by
      by_contra h0
      have hlen0 : Fn.len = 0 := by omega
      have hprod1 : n = 1 := by
        have hp := Fn.prod_eq
        have hfr : List.finRange Fn.len = [] := List.eq_nil_of_length_eq_zero (by simp [hlen0])
        rw [hfr] at hp
        simp at hp
        exact hp.symm
      omega
    let i0 : Fin Fn.len := ⟨0, hlen_pos⟩
    let p := Fn.prime i0
    have hp : p.Prime := (Fn.prime_spec i0).1
    have hpn : p ∣ n := Fn.prime_dvd i0
    have hlt : p < n := by
      have hle : p ≤ n := Nat.le_of_dvd (by omega) hpn
      have hne : p ≠ n := fun heq => hcomp (heq ▸ hp)
      omega
    ⟨p, hp.one_lt, hlt, hpn⟩

/-- **Constructive Equivalence Between Divisor Extraction and Full Prime-Power Factorization
(`oddFactorWitness_iff_oddDivisorWitness`):**
nontrivial-divisor witnessing for odd composites is equivalent to full prime-power factorization
witnessing for all positive odd integers. -/
theorem oddFactorWitness_iff_oddDivisorWitness :
    Nonempty TotalOddDivisorWitness ↔ Nonempty TotalOddFactorWitness :=
  ⟨fun ⟨D⟩ => ⟨oddFactorWitnessOfDivisor D⟩, fun ⟨F⟩ => ⟨oddDivisorWitnessOfFactor F⟩⟩

/-- Constructively transforms a `TotalOddFactorWitness` into a `TotalModSqrtWitness` using an
`APC₁` `DWPHPSelector` on the `≥ 1/2`-dense Cipolla + Hensel + CRT seed space. -/
noncomputable def modSqrtWitnessOfFactor (S : DWPHPSelector) (F : TotalOddFactorWitness) :
    TotalModSqrtWitness where
  sqrtOf n c hodd hcop hqr :=
    have hn1 : 1 ≤ n := by obtain ⟨k, hk⟩ := hodd; omega
    let Fn := F.facOf n hn1 hodd
    have hMpos : 0 < Fintype.card (FactorSeedSpace Fn) :=
      Fintype.card_pos_iff.mpr ⟨fun _ _ => 0⟩
    let e := Fintype.equivFin (FactorSeedSpace Fn)
    let P : Fin (Fintype.card (FactorSeedSpace Fn)) → Bool :=
      fun k => zeroErrorBool (modSqrtFromFactorizationAlg Fn c) (e.symm k)
    have hmod := modSqrt_zpp_of_factoring Fn hcop hqr
    have hProbD : ProbGe (zeroErrorBool (modSqrtFromFactorizationAlg Fn c)) 1 2 :=
      probGe_zeroErrorBool_of_card _ (by simpa using hmod.2.1)
    have hProbP : ProbGe P 1 2 := probGe_of_equiv e _ hProbD
    have h2a := (apc1_dwphp_witnesses_half_dense hMpos P hProbP).1
    let wit := S.select (badSeedMap P) (badFinList P).length
      (Fintype.card (FactorSeedSpace Fn)) hMpos h2a
    have htrue : P ⟨wit.1, wit.2.1⟩ = true :=
      pred_true_of_dwphpWitness_badSeedMap P wit.2
    have hsome : (modSqrtFromFactorizationAlg Fn c (e.symm ⟨wit.1, wit.2.1⟩)).isSome = true :=
      htrue
    let r := (modSqrtFromFactorizationAlg Fn c (e.symm ⟨wit.1, wit.2.1⟩)).get hsome
    have hspec : r ^ 2 ≡ c [MOD n] ∧ r < n :=
      hmod.1 _ r (Option.some_get hsome).symm
    ⟨r, hspec⟩

/-- Constructively transforms a `TotalModSqrtWitness` into a `TotalOddDivisorWitness` using
deterministic perfect-power detection and an `APC₁` `DWPHPSelector` on Rabin splitting. -/
noncomputable def oddDivisorWitnessOfModSqrt (S : DWPHPSelector) (M : TotalModSqrtWitness) :
    TotalOddDivisorWitness where
  divOf n hn hodd hcomp :=
    match hdet : detectPerfectPower n with
    | some pe =>
        have hspec := perfectPower_detect_poly.1 n pe.1 pe.2 hdet
        ⟨pe.1, hspec.1, hspec.2.1, hspec.2.2.1⟩
    | none =>
        have hsplit : ∃ a b : Nat, n = a * b ∧ Nat.Coprime a b ∧ 1 < a ∧ 1 < b := by
          rcases oddComposite_primePow_or_coprime_split hn hodd hcomp with
            ⟨p, e, hp, _, he2, hnp⟩ | hsp
          · exfalso
            have hpp := perfectPower_detect_poly.2.1 p e hp he2
            rw [← hnp, hdet] at hpp
            cases hpp
          · exact hsp
        have : NeZero n := ⟨by omega⟩
        -- Build a total `ZMod n → ZMod n` square-root oracle from `M.sqrtOf`.
        let f : ZMod n → ZMod n := fun y =>
          if hcop : Nat.Coprime y.val n then
            if hqr : ∃ s : ZMod n, s ^ 2 = y then
              have hqr_nat : ∃ s : Nat, s ^ 2 ≡ y.val [MOD n] := by
                obtain ⟨s, hs⟩ := hqr
                refine ⟨s.val, ?_⟩
                rw [← ZMod.natCast_eq_natCast_iff]
                push_cast
                rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
                exact hs
              ((M.sqrtOf n y.val hodd hcop hqr_nat).1 : ZMod n)
            else 0
          else 0
        have hf : ∀ x : (ZMod n)ˣ, (f ((x : ZMod n) ^ 2)) ^ 2 = (x : ZMod n) ^ 2 := by
          intro x
          have hx_cop : Nat.Coprime ((x : ZMod n) ^ 2).val n := by
            have hu : IsUnit ((x : ZMod n) ^ 2) := (x ^ 2).isUnit
            exact (ZMod.isUnit_iff_coprime _ n).mp (by rwa [ZMod.natCast_zmod_val])
          have hx_qr_z : ∃ s : ZMod n, s ^ 2 = (x : ZMod n) ^ 2 := ⟨(x : ZMod n), rfl⟩
          have hx_qr : ∃ s : Nat, s ^ 2 ≡ ((x : ZMod n) ^ 2).val [MOD n] := by
            refine ⟨(x : ZMod n).val, ?_⟩
            rw [← ZMod.natCast_eq_natCast_iff]
            push_cast
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          have hf_eq : f ((x : ZMod n) ^ 2) =
              ((M.sqrtOf n ((x : ZMod n) ^ 2).val hodd hx_cop hx_qr).1 : ZMod n) := by
            dsimp only [f]
            rw [dite_eq_left_of_eq_true (eq_true hx_cop),
              dite_eq_left_of_eq_true (eq_true hx_qr_z)]
          rw [hf_eq]
          have hmod := (M.sqrtOf n ((x : ZMod n) ^ 2).val hodd hx_cop hx_qr).2.1
          have hcast := (ZMod.natCast_eq_natCast_iff _ _ n).mpr hmod
          simpa [Nat.cast_pow, ZMod.natCast_zmod_val] using hcast
        let e := Fintype.equivFin (ZMod n)ˣ
        let P : Fin (Fintype.card (ZMod n)ˣ) → Bool :=
          fun k => zeroErrorBool (rabinSplitStep n f) (e.symm k)
        have hMpos : 0 < Fintype.card (ZMod n)ˣ := Fintype.card_pos_iff.mpr ⟨1⟩
        have h2a : 2 * (badFinList P).length ≤ Fintype.card (ZMod n)ˣ := by
          obtain ⟨a, b, hab, hcop, ha, hb⟩ := hsplit
          exact (apc1_witnesses_rabin_factor_split hodd hab hcop ha hb f hf e).2.1
        let wit := S.select (badSeedMap P) (badFinList P).length
          (Fintype.card (ZMod n)ˣ) hMpos h2a
        have htrue : P ⟨wit.1, wit.2.1⟩ = true :=
          pred_true_of_dwphpWitness_badSeedMap P wit.2
        let d := (rabinSplitStep n f (e.symm ⟨wit.1, wit.2.1⟩)).get htrue
        have hspec := rabinSplitStep_sound n f _ d (Option.some_get htrue).symm
        ⟨d, hspec⟩

/-- **Jeřábek's `APC₁` Equivalence Between Totality of `MODSQRT` and Factoring Witnessing
(`apc1_modSqrt_iff_factoring_witness`):**
relative to any `APC₁` `dWPHP` witness selector `S : DWPHPSelector`:
totality of `MODSQRT` for odd moduli, nontrivial divisor extraction for odd composites, and full
prime-power factorization of odd integers are mutually equivalent. -/
theorem apc1_modSqrt_iff_factoring_witness (S : DWPHPSelector) :
    (Nonempty TotalModSqrtWitness ↔ Nonempty TotalOddDivisorWitness) ∧
    (Nonempty TotalModSqrtWitness ↔ Nonempty TotalOddFactorWitness) ∧
    (Nonempty TotalOddDivisorWitness ↔ Nonempty TotalOddFactorWitness) :=
  ⟨⟨fun ⟨M⟩ => ⟨oddDivisorWitnessOfModSqrt S M⟩,
    fun ⟨D⟩ => ⟨modSqrtWitnessOfFactor S (oddFactorWitnessOfDivisor D)⟩⟩,
   ⟨fun ⟨M⟩ => ⟨oddFactorWitnessOfDivisor (oddDivisorWitnessOfModSqrt S M)⟩,
    fun ⟨F⟩ => ⟨modSqrtWitnessOfFactor S F⟩⟩,
   oddFactorWitness_iff_oddDivisorWitness⟩

/-! ## Section 4: Blum-Integer `BDGMP` & Cook–Thapen `HardFactoringInterface` Bridge -/

/-- Equivalence between `BDGMPDiffieHellmanAC0FregeProofs.IsPrimeNat` and `Nat.Prime`. -/
theorem natPrime_of_isPrimeNat {p : Nat} (hp : IsPrimeNat p) : p.Prime :=
  Nat.prime_def.mpr ⟨hp.1, fun m hm => hp.2 m hm⟩

/-- Every Blum integer `N = p * q` (`IsBlumInteger N p q`) is an odd composite with coprime
odd prime factors `p ≠ q` (`1 < p`, `1 < q`). -/
theorem blum_integer_properties {N p q : Nat} (hBlum : IsBlumInteger N p q) :
    p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ Nat.Coprime p q ∧ Odd N ∧ 2 ≤ N ∧ 1 < p ∧
      1 < q := by
  obtain ⟨hp, hq, hne, hp4, hq4, hN⟩ := hBlum
  have hp' := natPrime_of_isPrimeNat hp
  have hq' := natPrime_of_isPrimeNat hq
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp' hq').mpr hne
  have hp_odd : Odd p := ⟨p / 2, by omega⟩
  have hq_odd : Odd q := ⟨q / 2, by omega⟩
  have hN_odd : Odd N := by rw [hN]; exact hp_odd.mul hq_odd
  have hp1 : 1 < p := hp'.one_lt
  have hq1 : 1 < q := hq'.one_lt
  have hN2 : 2 ≤ N := by rw [hN]; nlinarith
  exact ⟨hp', hq', hp2, hq2, hne, hcop, hN_odd, hN2, hp1, hq1⟩

/-- For every Blum prime `p` (`p % 4 = 3`), `-1` is a quadratic non-residue in `ZMod p`. -/
theorem blum_prime_neg_one_not_square {p : Nat} [hp : Fact p.Prime] (hp4 : p % 4 = 3) :
    ¬ IsSquare (-1 : ZMod p) := by
  have hp2 : p ≠ 2 := by omega
  have hm1_ne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [← (euler_criterion_zmod_prime hp2 hm1_ne).2]
  have hodd_half : Odd ((p - 1) / 2) := ⟨(p - 3) / 4, by omega⟩
  exact hodd_half.neg_one_pow

/-- For a Blum prime `p` (`p % 4 = 3`) and any quadratic residue `y : ZMod p`,
`r = y ^ ((p + 1) / 4)` is the UNIQUE quadratic-residue square root of `y` in `ZMod p`. -/
theorem blum_prime_unique_qr_sqrt {p : Nat} [hp : Fact p.Prime] (hp4 : p % 4 = 3)
    {y : ZMod p} (hy : IsSquare y) :
    (y ^ ((p + 1) / 4)) ^ 2 = y ∧ IsSquare (y ^ ((p + 1) / 4)) ∧
    ∀ r : ZMod p, r ^ 2 = y → IsSquare r → r = y ^ ((p + 1) / 4) := by
  have hp2 : p ≠ 2 := by omega
  by_cases hy0 : y = 0
  · subst hy0
    have hpos : 0 < (p + 1) / 4 := by omega
    have h0 : (0 : ZMod p) ^ ((p + 1) / 4) = 0 := zero_pow hpos.ne'
    rw [h0]
    refine ⟨by simp, ⟨0, by simp⟩, fun r hr _ => ?_⟩
    exact (pow_eq_zero_iff (by decide)).mp hr
  · have hsq_r : (y ^ ((p + 1) / 4)) ^ 2 = y := by
      have hexp : ((p + 1) / 4) * 2 = (p - 1) / 2 + 1 := by omega
      rw [← pow_mul, hexp, pow_succ, (euler_criterion_zmod_prime hp2 hy0).1.mpr hy, one_mul]
    have hqr_r : IsSquare (y ^ ((p + 1) / 4)) := by
      obtain ⟨s, rfl⟩ := hy
      refine ⟨s ^ ((p + 1) / 4), ?_⟩
      rw [← mul_pow]
    refine ⟨hsq_r, hqr_r, fun r hr hqr_r' => ?_⟩
    rcases eq_or_eq_neg_of_sq_eq_sq (hr.trans hsq_r.symm) with hpos | hneg
    · exact hpos
    · exfalso
      have hr0 : r ≠ 0 := by intro h0; rw [h0, zero_pow (by decide)] at hr; exact hy0 hr.symm
      obtain ⟨u, hu⟩ := hqr_r'
      obtain ⟨v, hv⟩ := hqr_r
      have hv0 : v ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hv; rw [hv, neg_zero] at hneg; exact hr0 hneg
      have hm1_sq : IsSquare (-1 : ZMod p) := by
        refine ⟨u * v⁻¹, ?_⟩
        have heq : u * u = -(v * v) := by rw [← hu, ← hv]; exact hneg
        calc (-1 : ZMod p) = -(v * v) * (v⁻¹ * v⁻¹) := by
                calc (-1 : ZMod p) = -((v * v⁻¹) * (v * v⁻¹)) := by
                        rw [mul_inv_cancel₀ hv0, mul_one]
                  _ = -(v * v) * (v⁻¹ * v⁻¹) := by ring
          _ = (u * u) * (v⁻¹ * v⁻¹) := by rw [← heq]
          _ = (u * v⁻¹) * (u * v⁻¹) := by ring
      exact blum_prime_neg_one_not_square hp4 hm1_sq

/-- Helper: in `ZMod (p * q)` with `Nat.Coprime p q`, an element is a square iff both CRT
projections are squares. -/
theorem isSquare_zmod_mul_iff {N p q : Nat} (hN : N = p * q) (hcop : Nat.Coprime p q)
    (y : ZMod N) :
    IsSquare y ↔ IsSquare (crtRingEquiv hN hcop y).1 ∧ IsSquare (crtRingEquiv hN hcop y).2 := by
  set e := crtRingEquiv hN hcop
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨⟨(e s).1, by rw [map_mul]; rfl⟩, ⟨(e s).2, by rw [map_mul]; rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨e.symm (a, b), ?_⟩
    apply e.injective
    rw [map_mul, e.apply_symm_apply]
    ext
    · exact ha
    · exact hb

/-- Unique quadratic-residue square root modulo a Blum integer `N = p * q`, constructed explicitly
from `y^((p+1)/4) mod p` and `y^((q+1)/4) mod q` via CRT. -/
def blumQRSqrt {N p q : Nat} (hN : N = p * q) (hcop : Nat.Coprime p q) (y : ZMod N) : ZMod N :=
  let pair := crtRingEquiv hN hcop y
  (crtRingEquiv hN hcop).symm (pair.1 ^ ((p + 1) / 4), pair.2 ^ ((q + 1) / 4))

/-- **Blum-Integer Unique QR Square Root (`blum_qr_unique_qr_sqrt`):**
for any Blum integer `N = p * q` (`IsBlumInteger N p q`) and any quadratic residue `y : ZMod N`,
`r = blumQRSqrt hN hcop y` is the UNIQUE quadratic residue in `ZMod N` satisfying `r² = y`. -/
theorem blum_qr_unique_qr_sqrt {N p q : Nat} (hBlum : IsBlumInteger N p q)
    (hcop : Nat.Coprime p q) (y : ZMod N) (hy : IsSquare y) :
    (blumQRSqrt hBlum.2.2.2.2.2 hcop y) ^ 2 = y ∧
    IsSquare (blumQRSqrt hBlum.2.2.2.2.2 hcop y) ∧
    ∀ r : ZMod N, r ^ 2 = y → IsSquare r → r = blumQRSqrt hBlum.2.2.2.2.2 hcop y := by
  have hprops := blum_integer_properties hBlum
  have : Fact p.Prime := ⟨hprops.1⟩
  have : Fact q.Prime := ⟨hprops.2.1⟩
  have hN : N = p * q := hBlum.2.2.2.2.2
  have hp4 : p % 4 = 3 := hBlum.2.2.2.1
  have hq4 : q % 4 = 3 := hBlum.2.2.2.2.1
  set e := crtRingEquiv hN hcop
  have hy_pq := (isSquare_zmod_mul_iff hN hcop y).mp hy
  have hp_u := blum_prime_unique_qr_sqrt hp4 hy_pq.1
  have hq_u := blum_prime_unique_qr_sqrt hq4 hy_pq.2
  have he_sqrt : e (blumQRSqrt hN hcop y) =
      ((e y).1 ^ ((p + 1) / 4), (e y).2 ^ ((q + 1) / 4)) := by
    unfold blumQRSqrt
    exact e.apply_symm_apply _
  refine ⟨?_, ?_, ?_⟩
  · apply e.injective
    rw [map_pow, he_sqrt]
    ext
    · exact hp_u.1
    · exact hq_u.1
  · rw [isSquare_zmod_mul_iff hN hcop, he_sqrt]
    exact ⟨hp_u.2.1, hq_u.2.1⟩
  · intro r hr hqr_r
    have hr_pq := (isSquare_zmod_mul_iff hN hcop r).mp hqr_r
    have hsq_pq : (e r).1 ^ 2 = (e y).1 ∧ (e r).2 ^ 2 = (e y).2 := by
      have h1 := congrArg e hr
      rw [map_pow] at h1
      exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
    apply e.injective
    rw [he_sqrt]
    ext
    · exact hp_u.2.2 (e r).1 hsq_pq.1 hr_pq.1
    · exact hq_u.2.2 (e r).2 hsq_pq.2 hr_pq.2

/-- Local little-endian bit decoding matching `natToBits`. -/
def bitsToNatBlum : List Bool → Nat
  | [] => 0
  | false :: tl => 2 * bitsToNatBlum tl
  | true :: tl => 2 * bitsToNatBlum tl + 1

/-- Left inverse `bitsToNatBlum (natToBits k) = k`. -/
theorem bitsToNatBlum_natToBits (k : Nat) : bitsToNatBlum (natToBits k) = k := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
        have h0 := natToBits_two_mul 0
        cases hnb : natToBits 0 with
        | nil => rfl
        | cons b tl =>
            rw [Nat.mul_zero, hnb] at h0
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h0
            have hlen := congrArg List.length h0
            simp only [List.length_cons] at hlen
            omega
    | succ n' =>
        have hpos : 0 < n' + 1 := Nat.succ_pos n'
        set m := (n' + 1) / 2
        rcases Nat.even_or_odd (n' + 1) with ⟨half, h2⟩ | ⟨half, h2⟩
        · have hm : m = half := by omega
          have h2m : n' + 1 = 2 * m := by omega
          have hih := ih m (by omega)
          rw [h2m, natToBits_two_mul m]
          cases hnb : natToBits m with
          | nil => rw [hnb] at hih; simp [bitsToNatBlum] at hih; omega
          | cons b tl =>
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, bitsToNatBlum]
              rw [← hnb, hih]
        · have hm : m = half := by omega
          have h2m : n' + 1 = 2 * m + 1 := by omega
          rw [h2m, natToBits_two_mul_succ m, bitsToNatBlum, ih m (by omega)]

/-- Family of Blum integers `N_n = p_n * q_n` with polynomial-time modular squaring on the
quadratic-residue subgroup `QR(N_n) ⊆ (ℤ/N_nℤ)ˣ`, matching `RSAParamFamily` in
`PNP.CookThapenPVReplacementBarrier`. -/
structure BlumRabinParamFamily where
  -- Blum modulus `N_n = p_n * q_n`.
  modN : Nat → Nat
  -- First Blum prime factor `p_n ≡ 3 (mod 4)`.
  primeP : Nat → Nat
  -- Second Blum prime factor `q_n ≡ 3 (mod 4)`.
  primeQ : Nat → Nat
  -- Blum-integer certificate at every security parameter `n`.
  isBlum : ∀ n, IsBlumInteger (modN n) (primeP n) (primeQ n)
  -- Polynomial-time computability of squaring `x ↦ x² mod N_n` in binary.
  evalPolyTime : ∃ evalW : List Bool → List Bool, HeytingFPBinaryBridge.BMPolyTimeFn evalW ∧
    ∀ n x, x < modN n → Nat.Coprime x (modN n) →
      evalW (natToBits x) = natToBits ((x ^ 2) % modN n)

/-- Domain of the Rabin squaring bijection on a Blum integer `N`: canonical representatives
`x < N` coprime to `N` that are quadratic residues modulo `N`. -/
abbrev BlumQRDom (N : Nat) : Type :=
  { x : Nat // x < N ∧ Nat.Coprime x N ∧ IsSquare (x : ZMod N) }

/-- Explicit duplicate-free list of all elements of `BlumQRDom N`. -/
def blumQRElems (N : Nat) [NeZero N] : List (BlumQRDom N) :=
  (List.range N).filterMap fun x =>
    if h : x < N ∧ Nat.Coprime x N ∧ IsSquare (x : ZMod N) then some ⟨x, h⟩ else none

/-- Every element of `BlumQRDom N` occurs in `blumQRElems N`. -/
theorem blumQRElems_complete {N : Nat} [NeZero N] (u : BlumQRDom N) : u ∈ blumQRElems N := by
  simp only [blumQRElems, List.mem_filterMap, List.mem_range]
  exact ⟨u.1, u.2.1, by simp [u.2]⟩

/-- `blumQRElems N` is duplicate-free. -/
theorem blumQRElems_nodup (N : Nat) [NeZero N] : (blumQRElems N).Nodup := by
  unfold blumQRElems
  have hgen : ∀ l : List Nat, l.Nodup →
      (l.filterMap fun x =>
        if h : x < N ∧ Nat.Coprime x N ∧ IsSquare (x : ZMod N) then
          some (⟨x, h⟩ : BlumQRDom N)
        else none).Nodup := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a tl ih =>
        intro hnd
        have hnd' := List.nodup_cons.mp hnd
        simp only [List.filterMap_cons]
        split_ifs with ha
        · refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hnd'.2⟩
          rcases List.mem_filterMap.mp hm with ⟨b, hb, hbeq⟩
          split_ifs at hbeq with hbc
          · have : b = a := congrArg Subtype.val (Option.some.inj hbeq)
            exact hnd'.1 (this ▸ hb)
        · exact ih hnd'.2
  exact hgen (List.range N) List.nodup_range

/-- `blumQRElems N` is nonempty whenever `2 ≤ N` (since `1 ∈ BlumQRDom N`). -/
theorem blumQRElems_nonempty {N : Nat} [NeZero N] (hN : 2 ≤ N) : blumQRElems N ≠ [] := by
  have h1 : (⟨1, by omega, Nat.coprime_one_left N, ⟨1, by simp⟩⟩ : BlumQRDom N) ∈
      blumQRElems N := blumQRElems_complete _
  exact List.ne_nil_of_mem h1

/-- Helper: coprimality is preserved by modular reduction. -/
theorem coprime_mod_of_coprime' {a N : Nat} (h : Nat.Coprime a N) :
    Nat.Coprime (a % N) N := by
  rw [Nat.Coprime, ← Nat.gcd_rec N a, Nat.gcd_comm]
  exact h

/-- Helper: multiplicative inverse in `BlumQRDom N` via `ZMod.unitOfCoprime`. -/
def blumQRInv {N : Nat} [NeZero N] (u : BlumQRDom N) : BlumQRDom N :=
  let uz : (ZMod N)ˣ := ZMod.unitOfCoprime u.1 u.2.2.1
  let v : ZMod N := ((uz⁻¹ : (ZMod N)ˣ) : ZMod N)
  ⟨v.val, ZMod.val_lt v,
    (ZMod.isUnit_iff_coprime v.val N).mp (by rw [ZMod.natCast_zmod_val]; exact uz⁻¹.isUnit),
    by
      rw [ZMod.natCast_zmod_val]
      obtain ⟨s, hs⟩ := u.2.2.2
      have hsu : IsUnit s := by
        have hsq_u : IsUnit (s * s) := by rw [← hs]; exact uz.isUnit
        exact isUnit_of_mul_isUnit_left hsq_u
      refine ⟨((hsu.unit⁻¹ : (ZMod N)ˣ) : ZMod N), ?_⟩
      -- Work directly in `ZMod N`: `u * (s⁻¹ * s⁻¹) = 1`, hence `v = s⁻¹ * s⁻¹`.
      have hs_mul : ((uz : (ZMod N)ˣ) : ZMod N) *
          (((hsu.unit⁻¹ : (ZMod N)ˣ) : ZMod N) * ((hsu.unit⁻¹ : (ZMod N)ˣ) : ZMod N)) = 1 := by
        have huz : ((uz : (ZMod N)ˣ) : ZMod N) = s * s := by
          change (u.1 : ZMod N) = s * s; exact hs
        rw [huz]
        calc (s * s) * (((hsu.unit⁻¹ : (ZMod N)ˣ) : ZMod N) * ((hsu.unit⁻¹ : (ZMod N)ˣ) : ZMod N))
            = (s * ((hsu.unit⁻¹ : (ZMod N)ˣ) : ZMod N)) *
                (s * ((hsu.unit⁻¹ : (ZMod N)ˣ) : ZMod N)) := by ring
          _ = 1 * 1 := by
                have h1 : s * ((hsu.unit⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
                  simp
                rw [h1]
          _ = 1 := by ring
      have h := congrArg (fun z => v * z) hs_mul
      have hcomm : v * ((uz : (ZMod N)ˣ) : ZMod N) = 1 := uz.inv_mul
      rw [mul_one, ← mul_assoc, hcomm, one_mul] at h
      exact h.symm⟩

/-- Multiplicative-inverse identity in `ZMod N`: `(u.1 : ZMod N) * ((blumQRInv u).1 : ZMod N) = 1`. -/
theorem blumQRInv_mul_zmod {N : Nat} [NeZero N] (u : BlumQRDom N) :
    (u.1 : ZMod N) * ((blumQRInv u).1 : ZMod N) = 1 := by
  dsimp only [blumQRInv]
  rw [ZMod.natCast_zmod_val]
  exact (ZMod.unitOfCoprime u.1 u.2.2.1).mul_inv

/-- Multiplicative-inverse identity `(u.1 * (blumQRInv u).1) % N = 1`. -/
theorem blumQRInv_mul_mod {N : Nat} [NeZero N] (hN : 2 ≤ N) (u : BlumQRDom N) :
    (u.1 * (blumQRInv u).1) % N = 1 := by
  have hz : ((u.1 * (blumQRInv u).1 : Nat) : ZMod N) = (1 : ZMod N) := by
    push_cast
    exact blumQRInv_mul_zmod u
  have hmod : u.1 * (blumQRInv u).1 ≡ 1 [MOD N] :=
    (ZMod.natCast_eq_natCast_iff _ _ N).mp (by simpa using hz)
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < N)] at hmod
  exact hmod

/-- **Blum–Rabin Random-Self-Reducible Bijection (`BlumRabinParamFamily.toRSRBijection`):**
instantiates `CookThapenPVReplacementBarrier.RandomSelfReducibleBijection` on `BlumQRDom (P.modN n)`
with `eval(x) = x² mod N_n`, `inv(y)` = unique QR square root of `y`, `rerand(y, r) = y · r² mod N_n`,
and `unrand(r, x') = x' · r⁻¹ mod N_n`. -/
def BlumRabinParamFamily.toRSRBijection (P : BlumRabinParamFamily) :
    RandomSelfReducibleBijection where
  Dom n := BlumQRDom (P.modN n)
  decEq _ := inferInstance
  elems n :=
    have : NeZero (P.modN n) := ⟨by have := (blum_integer_properties (P.isBlum n)).2.2.2.2.2.2.2.1; omega⟩
    blumQRElems (P.modN n)
  elems_nodup n := by
    have : NeZero (P.modN n) := ⟨by have := (blum_integer_properties (P.isBlum n)).2.2.2.2.2.2.2.1; omega⟩
    exact blumQRElems_nodup (P.modN n)
  elems_complete n u := by
    have : NeZero (P.modN n) := ⟨by have := (blum_integer_properties (P.isBlum n)).2.2.2.2.2.2.2.1; omega⟩
    exact blumQRElems_complete u
  elems_nonempty n := by
    have hN2 := (blum_integer_properties (P.isBlum n)).2.2.2.2.2.2.2.1
    have : NeZero (P.modN n) := ⟨by omega⟩
    exact blumQRElems_nonempty hN2
  eval n x :=
    have hN2 := (blum_integer_properties (P.isBlum n)).2.2.2.2.2.2.2.1
    ⟨(x.1 ^ 2) % P.modN n, Nat.mod_lt _ (by omega),
      coprime_mod_of_coprime' (x.2.2.1.pow_left 2),
      ⟨(x.1 : ZMod (P.modN n)), by
        have hcast : (((x.1 ^ 2) % P.modN n : Nat) : ZMod (P.modN n)) =
            ((x.1 ^ 2 : Nat) : ZMod (P.modN n)) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _)
        rw [hcast, Nat.cast_pow, pow_two]⟩⟩
  inv n y :=
    have hprops := blum_integer_properties (P.isBlum n)
    have hN2 := hprops.2.2.2.2.2.2.2.1
    have hcop := hprops.2.2.2.2.2.1
    have : NeZero (P.modN n) := ⟨by omega⟩
    let r : ZMod (P.modN n) := blumQRSqrt (P.isBlum n).2.2.2.2.2 hcop (y.1 : ZMod (P.modN n))
    have hspec := blum_qr_unique_qr_sqrt (P.isBlum n) hcop (y.1 : ZMod (P.modN n)) y.2.2.2
    ⟨r.val, ZMod.val_lt r,
      (ZMod.isUnit_iff_coprime r.val (P.modN n)).mp (by
        rw [ZMod.natCast_zmod_val]
        have hyu : IsUnit (y.1 : ZMod (P.modN n)) :=
          (ZMod.isUnit_iff_coprime y.1 (P.modN n)).mpr y.2.2.1
        rw [← hspec.1, pow_two] at hyu
        exact isUnit_of_mul_isUnit_left hyu),
      by rw [ZMod.natCast_zmod_val]; exact hspec.2.1⟩
  left_inv n x := by
    apply Subtype.ext
    have hprops := blum_integer_properties (P.isBlum n)
    have hN2 := hprops.2.2.2.2.2.2.2.1
    have hcop := hprops.2.2.2.2.2.1
    have : NeZero (P.modN n) := ⟨by omega⟩
    dsimp only
    have hcast_sq : (((x.1 ^ 2 % P.modN n : Nat) : ZMod (P.modN n))) =
        ((x.1 : ZMod (P.modN n)) ^ 2) := by
      have h1 := (ZMod.natCast_eq_natCast_iff _ _ (P.modN n)).mpr (Nat.mod_modEq (x.1 ^ 2) (P.modN n))
      rw [h1, Nat.cast_pow]
    have huniq := blum_qr_unique_qr_sqrt (P.isBlum n) hcop
      (((x.1 ^ 2 % P.modN n : Nat) : ZMod (P.modN n)))
      ⟨(x.1 : ZMod (P.modN n)), by rw [hcast_sq, pow_two]⟩
    have hx_eq : (x.1 : ZMod (P.modN n)) =
        blumQRSqrt (P.isBlum n).2.2.2.2.2 hcop (((x.1 ^ 2 % P.modN n : Nat) : ZMod (P.modN n))) :=
      huniq.2.2 (x.1 : ZMod (P.modN n)) hcast_sq.symm x.2.2.2
    rw [← hx_eq, ZMod.val_natCast_of_lt x.2.1]
  right_inv n y := by
    apply Subtype.ext
    have hprops := blum_integer_properties (P.isBlum n)
    have hN2 := hprops.2.2.2.2.2.2.2.1
    have hcop := hprops.2.2.2.2.2.1
    have : NeZero (P.modN n) := ⟨by omega⟩
    dsimp only
    have hspec := blum_qr_unique_qr_sqrt (P.isBlum n) hcop (y.1 : ZMod (P.modN n)) y.2.2.2
    have hmod : (blumQRSqrt (P.isBlum n).2.2.2.2.2 hcop (y.1 : ZMod (P.modN n))).val ^ 2 ≡
        y.1 [MOD P.modN n] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact hspec.1
    rw [Nat.ModEq, Nat.mod_eq_of_lt y.2.1] at hmod
    exact hmod
  encode _ x := natToBits x.1
  decode n w :=
    have : NeZero (P.modN n) :=
      ⟨by have := (blum_integer_properties (P.isBlum n)).2.2.2.2.2.2.2.1; omega⟩
    let v := bitsToNatBlum w
    if h : v < P.modN n ∧ Nat.Coprime v (P.modN n) ∧ IsSquare (v : ZMod (P.modN n)) then
      ⟨v, h⟩
    else
      ⟨1, by have := (blum_integer_properties (P.isBlum n)).2.2.2.2.2.2.2.1; omega,
        Nat.coprime_one_left _, ⟨1, by simp⟩⟩
  decode_encode n x := by
    dsimp only
    rw [bitsToNatBlum_natToBits]
    split_ifs with h
    · rfl
    · exact absurd x.2 h
  evalPolyTime := by
    obtain ⟨evalW, hBM, hSpec⟩ := P.evalPolyTime
    exact ⟨evalW, hBM, fun n x => hSpec n x.1 x.2.1 x.2.2.1⟩
  rerand n y r :=
    have hN2 := (blum_integer_properties (P.isBlum n)).2.2.2.2.2.2.2.1
    ⟨(y.1 * (r.1 ^ 2 % P.modN n)) % P.modN n,
      Nat.mod_lt _ (by omega),
      coprime_mod_of_coprime' (y.2.2.1.mul_left (coprime_mod_of_coprime' (r.2.2.1.pow_left 2))),
      by
        obtain ⟨sy, hsy⟩ := y.2.2.2
        refine ⟨sy * (r.1 : ZMod (P.modN n)), ?_⟩
        have hcast : (((y.1 * (r.1 ^ 2 % P.modN n)) % P.modN n : Nat) : ZMod (P.modN n)) =
            (y.1 : ZMod (P.modN n)) * (r.1 : ZMod (P.modN n)) ^ 2 := by
          have h1 := (ZMod.natCast_eq_natCast_iff _ _ (P.modN n)).mpr
            (Nat.mod_modEq (y.1 * (r.1 ^ 2 % P.modN n)) (P.modN n))
          have h2 := (ZMod.natCast_eq_natCast_iff _ _ (P.modN n)).mpr
            (Nat.mod_modEq (r.1 ^ 2) (P.modN n))
          rw [h1, Nat.cast_mul, h2, Nat.cast_pow]
        rw [hcast, hsy]; ring⟩
  rerandInv n y u :=
    have hprops := blum_integer_properties (P.isBlum n)
    have hN2 := hprops.2.2.2.2.2.2.2.1
    have hcop := hprops.2.2.2.2.2.1
    have : NeZero (P.modN n) := ⟨by omega⟩
    let yInv := blumQRInv y
    let re : ZMod (P.modN n) := ((u.1 * yInv.1 : Nat) : ZMod (P.modN n))
    let r : ZMod (P.modN n) := blumQRSqrt (P.isBlum n).2.2.2.2.2 hcop re
    have hre_sq : IsSquare re := by
      obtain ⟨su, hsu⟩ := u.2.2.2
      obtain ⟨syi, hsyi⟩ := yInv.2.2.2
      refine ⟨su * syi, ?_⟩
      dsimp only [re]
      rw [Nat.cast_mul, hsu, hsyi]; ring
    have hspec := blum_qr_unique_qr_sqrt (P.isBlum n) hcop re hre_sq
    ⟨r.val, ZMod.val_lt r,
      (ZMod.isUnit_iff_coprime r.val (P.modN n)).mp (by
        rw [ZMod.natCast_zmod_val]
        have hreu : IsUnit re :=
          (ZMod.isUnit_iff_coprime _ (P.modN n)).mpr (u.2.2.1.mul_left yInv.2.2.1)
        rw [← hspec.1, pow_two] at hreu
        exact isUnit_of_mul_isUnit_left hreu),
      by rw [ZMod.natCast_zmod_val]; exact hspec.2.1⟩
  rerand_left_inv n y r := by
    apply Subtype.ext
    have hprops := blum_integer_properties (P.isBlum n)
    have hN2 := hprops.2.2.2.2.2.2.2.1
    have hcop := hprops.2.2.2.2.2.1
    have : NeZero (P.modN n) := ⟨by omega⟩
    dsimp only
    let yInv := blumQRInv y
    have hyInv_z : (y.1 : ZMod (P.modN n)) * (yInv.1 : ZMod (P.modN n)) = 1 :=
      blumQRInv_mul_zmod y
    have hre_eq : ((((y.1 * (r.1 ^ 2 % P.modN n)) % P.modN n) * yInv.1 : Nat) : ZMod (P.modN n)) =
        (r.1 : ZMod (P.modN n)) ^ 2 := by
      have h1 := (ZMod.natCast_eq_natCast_iff _ _ (P.modN n)).mpr
        (Nat.mod_modEq (y.1 * (r.1 ^ 2 % P.modN n)) (P.modN n))
      have h2 := (ZMod.natCast_eq_natCast_iff _ _ (P.modN n)).mpr
        (Nat.mod_modEq (r.1 ^ 2) (P.modN n))
      push_cast
      rw [h1, Nat.cast_mul, h2, Nat.cast_pow]
      calc (y.1 : ZMod (P.modN n)) * (r.1 : ZMod (P.modN n)) ^ 2 * (yInv.1 : ZMod (P.modN n))
          = ((y.1 : ZMod (P.modN n)) * (yInv.1 : ZMod (P.modN n))) * (r.1 : ZMod (P.modN n)) ^ 2 := by
              ring
        _ = (r.1 : ZMod (P.modN n)) ^ 2 := by rw [hyInv_z, one_mul]
    have huniq := blum_qr_unique_qr_sqrt (P.isBlum n) hcop
      ((((y.1 * (r.1 ^ 2 % P.modN n)) % P.modN n) * yInv.1 : Nat) : ZMod (P.modN n))
      ⟨(r.1 : ZMod (P.modN n)), by rw [hre_eq, pow_two]⟩
    have hr_eq : (r.1 : ZMod (P.modN n)) =
        blumQRSqrt (P.isBlum n).2.2.2.2.2 hcop
          ((((y.1 * (r.1 ^ 2 % P.modN n)) % P.modN n) * yInv.1 : Nat) : ZMod (P.modN n)) :=
      huniq.2.2 (r.1 : ZMod (P.modN n)) hre_eq.symm r.2.2.2
    rw [← hr_eq, ZMod.val_natCast_of_lt r.2.1]
  rerand_right_inv n y u := by
    apply Subtype.ext
    have hprops := blum_integer_properties (P.isBlum n)
    have hN2 := hprops.2.2.2.2.2.2.2.1
    have hcop := hprops.2.2.2.2.2.1
    have : NeZero (P.modN n) := ⟨by omega⟩
    dsimp only
    let yInv := blumQRInv y
    let re : ZMod (P.modN n) := ((u.1 * yInv.1 : Nat) : ZMod (P.modN n))
    have hre_sq : IsSquare re := by
      obtain ⟨su, hsu⟩ := u.2.2.2
      obtain ⟨syi, hsyi⟩ := yInv.2.2.2
      refine ⟨su * syi, ?_⟩
      dsimp only [re]
      rw [Nat.cast_mul, hsu, hsyi]; ring
    have hspec := blum_qr_unique_qr_sqrt (P.isBlum n) hcop re hre_sq
    have hyInv_z : (y.1 : ZMod (P.modN n)) * (yInv.1 : ZMod (P.modN n)) = 1 :=
      blumQRInv_mul_zmod y
    have hz : (((y.1 * ((blumQRSqrt (P.isBlum n).2.2.2.2.2 hcop re).val ^ 2 % P.modN n)) %
        P.modN n : Nat) : ZMod (P.modN n)) = (u.1 : ZMod (P.modN n)) := by
      have h1 := (ZMod.natCast_eq_natCast_iff _ _ (P.modN n)).mpr
        (Nat.mod_modEq (y.1 * ((blumQRSqrt (P.isBlum n).2.2.2.2.2 hcop re).val ^ 2 % P.modN n))
          (P.modN n))
      have h2 := (ZMod.natCast_eq_natCast_iff _ _ (P.modN n)).mpr
        (Nat.mod_modEq ((blumQRSqrt (P.isBlum n).2.2.2.2.2 hcop re).val ^ 2) (P.modN n))
      rw [h1, Nat.cast_mul, h2, Nat.cast_pow, ZMod.natCast_zmod_val, hspec.1]
      dsimp only [re]
      push_cast
      calc (y.1 : ZMod (P.modN n)) * ((u.1 : ZMod (P.modN n)) * (yInv.1 : ZMod (P.modN n)))
          = ((y.1 : ZMod (P.modN n)) * (yInv.1 : ZMod (P.modN n))) * (u.1 : ZMod (P.modN n)) := by
              ring
        _ = (u.1 : ZMod (P.modN n)) := by rw [hyInv_z, one_mul]
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ (P.modN n)).mp hz
    rw [Nat.ModEq, Nat.mod_mod, Nat.mod_eq_of_lt u.2.1] at hmod
    exact hmod
  unrand n r x' :=
    have hprops := blum_integer_properties (P.isBlum n)
    have hN2 := hprops.2.2.2.2.2.2.2.1
    have : NeZero (P.modN n) := ⟨by omega⟩
    let rInv := blumQRInv r
    ⟨(x'.1 * rInv.1) % P.modN n,
      Nat.mod_lt _ (by omega),
      coprime_mod_of_coprime' (x'.2.2.1.mul_left rInv.2.2.1),
      by
        obtain ⟨sx, hsx⟩ := x'.2.2.2
        obtain ⟨sri, hsri⟩ := rInv.2.2.2
        refine ⟨sx * sri, ?_⟩
        have h1 := (ZMod.natCast_eq_natCast_iff _ _ (P.modN n)).mpr
          (Nat.mod_modEq (x'.1 * rInv.1) (P.modN n))
        rw [h1, Nat.cast_mul, hsx, hsri]; ring⟩
  unrand_spec n y r x' hx' := by
    apply Subtype.ext
    have hprops := blum_integer_properties (P.isBlum n)
    have hN2 := hprops.2.2.2.2.2.2.2.1
    have : NeZero (P.modN n) := ⟨by omega⟩
    have hx'_val : x'.1 ^ 2 % P.modN n = (y.1 * (r.1 ^ 2 % P.modN n)) % P.modN n :=
      congrArg Subtype.val hx'
    let rInv := blumQRInv r
    have hrInv_z : (r.1 : ZMod (P.modN n)) * (rInv.1 : ZMod (P.modN n)) = 1 :=
      blumQRInv_mul_zmod r
    have hx'_z : (x'.1 : ZMod (P.modN n)) ^ 2 =
        (y.1 : ZMod (P.modN n)) * (r.1 : ZMod (P.modN n)) ^ 2 := by
      have h1 : ((x'.1 ^ 2 % P.modN n : Nat) : ZMod (P.modN n)) =
          (((y.1 * (r.1 ^ 2 % P.modN n)) % P.modN n : Nat) : ZMod (P.modN n)) :=
        congrArg Nat.cast hx'_val
      have h2 := (ZMod.natCast_eq_natCast_iff _ _ (P.modN n)).mpr
        (Nat.mod_modEq (x'.1 ^ 2) (P.modN n))
      have h3 := (ZMod.natCast_eq_natCast_iff _ _ (P.modN n)).mpr
        (Nat.mod_modEq (y.1 * (r.1 ^ 2 % P.modN n)) (P.modN n))
      have h4 := (ZMod.natCast_eq_natCast_iff _ _ (P.modN n)).mpr
        (Nat.mod_modEq (r.1 ^ 2) (P.modN n))
      calc (x'.1 : ZMod (P.modN n)) ^ 2
          = ((x'.1 ^ 2 : Nat) : ZMod (P.modN n)) := by rw [Nat.cast_pow]
        _ = ((x'.1 ^ 2 % P.modN n : Nat) : ZMod (P.modN n)) := h2.symm
        _ = (((y.1 * (r.1 ^ 2 % P.modN n)) % P.modN n : Nat) : ZMod (P.modN n)) := h1
        _ = ((y.1 * (r.1 ^ 2 % P.modN n) : Nat) : ZMod (P.modN n)) := h3
        _ = (y.1 : ZMod (P.modN n)) * ((r.1 ^ 2 % P.modN n : Nat) : ZMod (P.modN n)) := by
              rw [Nat.cast_mul]
        _ = (y.1 : ZMod (P.modN n)) * ((r.1 ^ 2 : Nat) : ZMod (P.modN n)) := by rw [h4]
        _ = (y.1 : ZMod (P.modN n)) * (r.1 : ZMod (P.modN n)) ^ 2 := by rw [Nat.cast_pow]
    have hz : ((((x'.1 * rInv.1) % P.modN n) ^ 2 % P.modN n : Nat) : ZMod (P.modN n)) =
        (y.1 : ZMod (P.modN n)) := by
      have h1 := (ZMod.natCast_eq_natCast_iff _ _ (P.modN n)).mpr
        (Nat.mod_modEq (((x'.1 * rInv.1) % P.modN n) ^ 2) (P.modN n))
      have h2 := (ZMod.natCast_eq_natCast_iff _ _ (P.modN n)).mpr
        (Nat.mod_modEq (x'.1 * rInv.1) (P.modN n))
      rw [h1, Nat.cast_pow, h2, Nat.cast_mul, mul_pow, hx'_z]
      calc (y.1 : ZMod (P.modN n)) * (r.1 : ZMod (P.modN n)) ^ 2 *
            (rInv.1 : ZMod (P.modN n)) ^ 2
          = (y.1 : ZMod (P.modN n)) *
              ((r.1 : ZMod (P.modN n)) * (rInv.1 : ZMod (P.modN n))) ^ 2 := by ring
        _ = (y.1 : ZMod (P.modN n)) := by rw [hrInv_z, one_pow, mul_one]
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ (P.modN n)).mp hz
    rw [Nat.ModEq, Nat.mod_mod, Nat.mod_eq_of_lt y.2.1] at hmod
    exact hmod

/-- Factor extraction from any exact inverter `invFn` of Rabin squaring on `BlumQRDom N`:
scans `u ∈ [0, N)` coprime to `N`, queries `r = invFn (u² mod N)`, and returns the first
nontrivial divisor `d = Nat.gcd (u + r.1) N` (`1 < d < N`). Completely oblivious to `(p, q)`. -/
def blumExtractFactor (N : Nat) (invFn : BlumQRDom N → BlumQRDom N) : Nat :=
  let cand := (List.range N).findSome? fun u =>
    if h : Nat.Coprime u N ∧ 0 < N then
      let y : BlumQRDom N := ⟨(u ^ 2) % N, Nat.mod_lt _ h.2,
        coprime_mod_of_coprime' (h.1.pow_left 2),
        ⟨(u : ZMod N), by
          have h1 := (ZMod.natCast_eq_natCast_iff _ _ N).mpr (Nat.mod_modEq (u ^ 2) N)
          rw [h1, Nat.cast_pow, pow_two]⟩⟩
      let d := Nat.gcd (u + (invFn y).1) N
      if 1 < d ∧ d < N then some d else none
    else none
  cand.getD 0

/-- **Direct Instantiation of `CookThapenPVReplacementBarrier.HardFactoringInterface`
(`BlumRabinParamFamily.toHardFactoringInterface`):**
combines `BlumRabinParamFamily.toRSRBijection` with `blumExtractFactor` and proves
`extractFactor_spec` via `BDGMPDiffieHellmanAC0FregeProofs.blum_distinct_sqrt_factors_N`. -/
def BlumRabinParamFamily.toHardFactoringInterface (P : BlumRabinParamFamily) :
    HardFactoringInterface where
  modN := P.modN
  bijection := P.toRSRBijection
  extractFactor n invFn := blumExtractFactor (P.modN n) invFn
  extractFactor_spec n invFn hExact := by
    set N := P.modN n
    set p := P.primeP n
    set q := P.primeQ n
    have hBlum : IsBlumInteger N p q := P.isBlum n
    have hprops := blum_integer_properties hBlum
    have hp : p.Prime := hprops.1
    have hq : q.Prime := hprops.2.1
    have hcop : Nat.Coprime p q := hprops.2.2.2.2.2.1
    have hN2 : 2 ≤ N := hprops.2.2.2.2.2.2.2.1
    have hNpos : 0 < N := by omega
    have hN : N = p * q := hBlum.2.2.2.2.2
    have : NeZero N := ⟨hNpos.ne'⟩
    have : Fact p.Prime := ⟨hp⟩
    have : Fact q.Prime := ⟨hq⟩
    -- Exhibit the canonical CRT witness `x₀ ≡ 1 (mod p), x₀ ≡ -1 (mod q)` whose square root
    -- `invFn (x₀² mod N)` lies in `QR(N)` and therefore differs from both `x₀` and `-x₀`.
    let e := crtRingEquiv hN hcop
    let xZ : ZMod N := e.symm (1, -1)
    let x0 : Nat := xZ.val
    have hx0_lt : x0 < N := ZMod.val_lt xZ
    have hx0_cop : Nat.Coprime x0 N := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      have hu : IsUnit ((1 : ZMod p), (-1 : ZMod q)) :=
        ⟨⟨(1, -1), (1, -1), by ext <;> simp, by ext <;> simp⟩, rfl⟩
      exact hu.map e.symm.toRingHom
    let y0 : BlumQRDom N := ⟨(x0 ^ 2) % N, Nat.mod_lt _ hNpos,
      coprime_mod_of_coprime' (hx0_cop.pow_left 2),
      ⟨(x0 : ZMod N), by
        have h1 := (ZMod.natCast_eq_natCast_iff _ _ N).mpr (Nat.mod_modEq (x0 ^ 2) N)
        rw [h1, Nat.cast_pow, pow_two]⟩⟩
    let r0 : BlumQRDom N := invFn y0
    have hr0_eq : r0 = P.toRSRBijection.inv n y0 := hExact y0
    have hr0_sq : r0.1 ^ 2 % N = x0 ^ 2 % N := by
      have hright := congrArg Subtype.val (P.toRSRBijection.right_inv n y0)
      dsimp only [BlumRabinParamFamily.toRSRBijection] at hright
      rw [hr0_eq]
      exact hright
    have hx0_ne_r0 : x0 % N ≠ r0.1 % N := by
      intro heq
      have hz : xZ = (r0.1 : ZMod N) := by
        rw [← ZMod.natCast_zmod_val xZ]
        exact (ZMod.natCast_eq_natCast_iff _ _ N).mpr heq
      have hsq_xZ : IsSquare xZ := by rw [hz]; exact r0.2.2.2
      have hsq_q : IsSquare (e xZ).2 := ((isSquare_zmod_mul_iff hN hcop xZ).mp hsq_xZ).2
      have he_xZ : (e xZ).2 = (-1 : ZMod q) := congrArg Prod.snd (e.apply_symm_apply (1, -1))
      rw [he_xZ] at hsq_q
      exact blum_prime_neg_one_not_square hBlum.2.2.2.2.1 hsq_q
    have hx0_add_ne : (x0 + r0.1) % N ≠ 0 := by
      intro h0
      have hz : ((x0 + r0.1 : Nat) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ N).mpr
        (Nat.dvd_of_mod_eq_zero h0)
      push_cast at hz
      rw [ZMod.natCast_zmod_val] at hz
      have hr_neg : (r0.1 : ZMod N) = -xZ := eq_neg_of_add_eq_zero_right hz
      have hsq_nxZ : IsSquare (-xZ) := by rw [← hr_neg]; exact r0.2.2.2
      have hsq_p : IsSquare (e (-xZ)).1 := ((isSquare_zmod_mul_iff hN hcop (-xZ)).mp hsq_nxZ).1
      have he_nxZ : (e (-xZ)).1 = (-1 : ZMod p) := by
        have h1 : (e xZ).1 = (1 : ZMod p) := congrArg Prod.fst (e.apply_symm_apply (1, -1))
        rw [map_neg, Prod.fst_neg, h1]
      rw [he_nxZ] at hsq_p
      exact blum_prime_neg_one_not_square hBlum.2.2.2.1 hsq_p
    have hbdgmp := blum_distinct_sqrt_factors_N hBlum hr0_sq.symm hx0_ne_r0 hx0_add_ne
    -- Therefore `findSome?` in `blumExtractFactor` MUST return `some d`, and any returned `d`
    -- satisfies `1 < d < N ∧ d ∣ N`!
    unfold blumExtractFactor
    set fscan : Nat → Option Nat := fun u =>
      if h : Nat.Coprime u N ∧ 0 < N then
        let y : BlumQRDom N := ⟨(u ^ 2) % N, Nat.mod_lt _ h.2,
          coprime_mod_of_coprime' (h.1.pow_left 2),
          ⟨(u : ZMod N), by
            have h1 := (ZMod.natCast_eq_natCast_iff _ _ N).mpr (Nat.mod_modEq (u ^ 2) N)
            rw [h1, Nat.cast_pow, pow_two]⟩⟩
        let d := Nat.gcd (u + (invFn y).1) N
        if 1 < d ∧ d < N then some d else none
      else none
    cases hfind : (List.range N).findSome? fscan with
    | some d =>
        simp only [Option.getD_some]
        rw [List.findSome?_eq_some_iff] at hfind
        obtain ⟨_, _, u, _, hu, _⟩ := hfind
        dsimp only [fscan] at hu
        split_ifs at hu with hc hok
        · cases hu
          exact ⟨hok.1, hok.2, Nat.gcd_dvd_right _ N⟩
    | none =>
        exfalso
        have hnone := (List.findSome?_eq_none_iff.mp hfind) x0 (List.mem_range.mpr hx0_lt)
        dsimp only [fscan] at hnone
        have hcond : Nat.Coprime x0 N ∧ 0 < N := ⟨hx0_cop, hNpos⟩
        rw [dite_eq_left_of_eq_true (eq_true hcond)] at hnone
        have hd_good : 1 < Nat.gcd (x0 + (invFn y0).1) N ∧ Nat.gcd (x0 + (invFn y0).1) N < N :=
          ⟨hbdgmp.1, hbdgmp.2.1⟩
        have hres : (if 1 < Nat.gcd (x0 + (invFn y0).1) N ∧ Nat.gcd (x0 + (invFn y0).1) N < N then
            some (Nat.gcd (x0 + (invFn y0).1) N) else none) = none := hnone
        rw [ite_eq_left_iff.mpr fun hng => absurd hd_good hng] at hres
        cases hres

/-- **Cook–Thapen `PV₁` Replacement Barrier Corollary for Blum–Rabin Modular Square Roots
(`blum_rabin_bb_kpt_factors_modulus`):**
if a `K`-round KPT Student solves `(K + 1)`-fold `BB(Σ^b_0)` inversion for Rabin squaring on a
`BlumRabinParamFamily` `P`, then `hardFactoring_bb_kpt_factors_modulus` deterministically produces
a nontrivial factor `1 < d < P.modN n ∧ d ∣ P.modN n`. -/
theorem blum_rabin_bb_kpt_factors_modulus (P : BlumRabinParamFamily) {n K : Nat}
    (S : BijectionBBKPTStudent P.toRSRBijection.toOneWayBijection n K) :
    ∃ d : Nat, 1 < d ∧ d < P.modN n ∧ d ∣ P.modN n :=
  hardFactoring_bb_kpt_factors_modulus P.toHardFactoringInterface S

end PNP.JerabekAPC1FactoringAndSqrtWitness
