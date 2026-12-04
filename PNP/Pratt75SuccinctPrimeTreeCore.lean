/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import PNP.Pratt75LucasPrimalityCore

/-!
# Succinct Primality Certificate Trees and Polynomial-Time Verification (Pratt 1975, Core II)

This module formalizes Pratt's recursive primality certificate trees (`PrattCert`), the
computable polynomial-time certificate verifier (`verifyPrattCert`), soundness, completeness,
and Pratt's exact logarithmic tree-size and polynomial bit-complexity bounds from Vaughan R.
Pratt, *"Every Prime Has a Succinct Certificate"*, *SIAM Journal on Computing* 4(3):214–220
(1975), `doi:10.1137/0204018`.

## Contents

1. **Pratt Primality Certificate Trees (`PrattCert`)**:
   - Base leaf `certTwo` certifying `2`.
   - Inductive node `certNode p a factors` certifying an odd prime `p > 2` via Lucas witness
     `a` and recursive sub-certificates `[(cᵢ, eᵢ)]` for `p - 1 = ∏ cᵢ.target^{eᵢ}`.
2. **Computable Certificate Verifier (`verifyPrattCert`)**:
   - Uses binary repeated squaring (`modPowMod`) to check `a^(p - 1) ≡ 1 [MOD p]` and
     `a^((p - 1) / qᵢ) ≢ 1 [MOD p]`, verifies `∏ qᵢ^{eᵢ} = p - 1`, and recurses on children.
3. **Exact Soundness (`verifyPrattCert_sound`)**:
   - Every accepted certificate certifies a genuinely prime target (`Nat.Prime c.target`).
4. **Completeness with Pratt's Sharp Succinctness Bounds (`exists_succinct_prattCert_of_prime`)**:
   - Every prime `p ≥ 2` admits a verified certificate `c` with:
     * `nodeCount c ≤ 2 * Nat.log 2 p` (hence `≤ 2 * Nat.log 2 p + 1`),
     * `expSum c ≤ 2 * Nat.log 2 p`,
     * `multCount c ≤ 4 * Nat.log 2 p` (Pratt 1975 Lemma 2),
     * serialized bit-length `bitLen c ≤ 18 * (Nat.log 2 p + 1) ^ 2`,
     * verification modular multiplications `verifMults c ≤ 14 * (Nat.log 2 p + 1) ^ 2`,
     * total verification bit-operations `verifBitOps c ≤ 14 * (Nat.log 2 p + 2) ^ 4`.
-/

namespace PNP.Pratt75

/-! ## Section 1: Certificate Trees, Metrics, and Computable Verifier -/

/-- A Pratt primality certificate tree: either the base certificate `certTwo` for `p = 2`,
or an inductive node `certNode p a factors` storing target `p`, Lucas witness `a`, and
a list of `(sub-certificate, exponent)` pairs factoring `p - 1`. -/
inductive PrattCert : Type where
  | certTwo : PrattCert
  | certNode (p a : ℕ) (factors : List (PrattCert × ℕ)) : PrattCert
  deriving Repr

/-- The integer whose primality a `PrattCert` claims to certify. -/
def PrattCert.target : PrattCert → ℕ
  | .certTwo => 2
  | .certNode p _ _ => p

/-- Product `∏ (c, e) ∈ factors, c.target ^ e` of a certificate's factor list. -/
def certFactorProd : List (PrattCert × ℕ) → ℕ
  | [] => 1
  | (c, e) :: rest => c.target ^ e * certFactorProd rest

mutual
  /-- Computable Pratt primality certificate verifier. -/
  def verifyPrattCert : PrattCert → Bool
    | .certTwo => true
    | .certNode p a factors =>
      decide (2 < p) && decide (1 ≤ a) && decide (a < p) &&
        (certFactorProd factors == p - 1) &&
        (modPowMod a (p - 1) p == 1) &&
        verifyPrattFactors p a factors

  /-- Verifies each factor-certificate pair `(c, e)` against target `p` and witness `a`. -/
  def verifyPrattFactors (p a : ℕ) : List (PrattCert × ℕ) → Bool
    | [] => true
    | (c, e) :: rest =>
      decide (1 ≤ e) &&
        (modPowMod a ((p - 1) / c.target) p != 1) &&
        verifyPrattCert c &&
        verifyPrattFactors p a rest
end

/-- Number of bit positions needed to write a natural number `n` in binary (`⌊log₂ n⌋ + 1`). -/
def natBitLen (n : ℕ) : ℕ :=
  Nat.log 2 n + 1

mutual
  /-- Total number of nodes in a `PrattCert` tree. -/
  def nodeCount : PrattCert → ℕ
    | .certTwo => 1
    | .certNode _ _ factors => 1 + nodeCountFactors factors

  /-- Sum of `nodeCount` over a list of `(PrattCert, exponent)` pairs. -/
  def nodeCountFactors : List (PrattCert × ℕ) → ℕ
    | [] => 0
    | (c, _) :: rest => nodeCount c + nodeCountFactors rest
end

mutual
  /-- Total number of parent-to-child factor edges in a `PrattCert` tree. -/
  def factorCount : PrattCert → ℕ
    | .certTwo => 0
    | .certNode _ _ factors => factors.length + factorCountFactors factors

  /-- Sum of `factorCount` over a list of `(PrattCert, exponent)` pairs. -/
  def factorCountFactors : List (PrattCert × ℕ) → ℕ
    | [] => 0
    | (c, _) :: rest => factorCount c + factorCountFactors rest
end

mutual
  /-- Sum of all exponents `e` appearing across the tree. -/
  def expSum : PrattCert → ℕ
    | .certTwo => 0
    | .certNode _ _ factors => expSumFactors factors

  /-- Sum of `e + expSum c` over a list of `(PrattCert, exponent)` pairs. -/
  def expSumFactors : List (PrattCert × ℕ) → ℕ
    | [] => 0
    | (c, e) :: rest => e + expSum c + expSumFactors rest
end

/-- Pratt's combined line/multiplication measure: total nodes plus total factor exponents. -/
def multCount (c : PrattCert) : ℕ :=
  nodeCount c + expSum c

mutual
  /-- Total serialized bit-length of a `PrattCert` tree (4 framing bits per node, 2 per
  factor edge, plus binary representations of `p`, `a`, and every exponent `e`). -/
  def bitLen : PrattCert → ℕ
    | .certTwo => 4
    | .certNode p a factors => 4 + natBitLen p + natBitLen a + bitLenFactors factors

  /-- Sum of serialized bit-lengths over a list of `(PrattCert, exponent)` pairs. -/
  def bitLenFactors : List (PrattCert × ℕ) → ℕ
    | [] => 0
    | (c, e) :: rest => 2 + natBitLen e + bitLen c + bitLenFactors rest
end

mutual
  /-- Exact modular/integer multiplication count of `verifyPrattCert`. -/
  def verifMults : PrattCert → ℕ
    | .certTwo => 0
    | .certNode p _ factors => modPowMults (p - 1) + verifMultsFactors p factors

  /-- Exact multiplication count for checking a factor list against `p`. -/
  def verifMultsFactors (p : ℕ) : List (PrattCert × ℕ) → ℕ
    | [] => 0
    | (c, e) :: rest =>
      modPowMults e + 1 + modPowMults ((p - 1) / c.target) +
        verifMults c + verifMultsFactors p rest
end

mutual
  /-- Exact schoolbook bit-operation count of `verifyPrattCert`, charging `(⌊log₂ q⌋ + 2)²`
  bit operations for each multiplication performed at local node target `q`. -/
  def verifBitOps : PrattCert → ℕ
    | .certTwo => 0
    | .certNode p _ factors =>
      modPowBitOps (p - 1) p + verifBitOpsFactors p factors

  /-- Exact schoolbook bit-operation count for verifying a factor list at modulus `p`. -/
  def verifBitOpsFactors (p : ℕ) : List (PrattCert × ℕ) → ℕ
    | [] => 0
    | (c, e) :: rest =>
      (modPowMults e + 1) * (Nat.log 2 p + 2) ^ 2 +
        modPowBitOps ((p - 1) / c.target) p +
        verifBitOps c + verifBitOpsFactors p rest
end

/-! ## Section 2: Structural Identities and Soundness of `verifyPrattCert` -/

/-- `certFactorProd factors` equals `factorProd` on the projected `(target, exponent)` list. -/
theorem certFactorProd_eq_factorProd (factors : List (PrattCert × ℕ)) :
    certFactorProd factors = factorProd (factors.map fun x => (x.1.target, x.2)) := by
  induction factors with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, e⟩
    simp [certFactorProd, factorProd, ih]

/-- Unpacking `verifyPrattFactors p a factors = true` into elementwise properties. -/
theorem verifyPrattFactors_iff (p a : ℕ) (factors : List (PrattCert × ℕ)) :
    verifyPrattFactors p a factors = true ↔
      ∀ x ∈ factors,
        1 ≤ x.2 ∧ modPowMod a ((p - 1) / x.1.target) p ≠ 1 ∧ verifyPrattCert x.1 = true := by
  induction factors with
  | nil => simp [verifyPrattFactors]
  | cons hd tl ih =>
    rcases hd with ⟨c, e⟩
    simp only [verifyPrattFactors, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
      List.mem_cons, forall_eq_or_imp, ih]
    tauto

/-- Every sub-certificate in `factors` has strictly smaller `sizeOf` than its enclosing
`certNode p a factors`. -/
theorem sizeOf_lt_of_mem_factors {p a : ℕ} {factors : List (PrattCert × ℕ)} {x : PrattCert × ℕ}
    (hx : x ∈ factors) : sizeOf x.1 < sizeOf (PrattCert.certNode p a factors) := by
  have h1 : sizeOf x < sizeOf factors := List.sizeOf_lt_of_mem hx
  have h2 : sizeOf x.1 < sizeOf x := by
    rcases x with ⟨c', e'⟩
    simp only [Prod.mk.sizeOf_spec]
    omega
  simp only [PrattCert.certNode.sizeOf_spec]
  omega

/-- Structural induction principle for `PrattCert` trees. -/
theorem PrattCert.induction {P : PrattCert → Prop}
    (hTwo : P .certTwo)
    (hNode : ∀ p a factors, (∀ x ∈ factors, P x.1) → P (.certNode p a factors)) :
    ∀ c : PrattCert, P c := by
  intro c
  have haux : ∀ n : ℕ, ∀ c : PrattCert, sizeOf c = n → P c := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro c hc
      cases c with
      | certTwo => exact hTwo
      | certNode p a factors =>
        apply hNode
        intro x hx
        have hlt : sizeOf x.1 < n := hc ▸ sizeOf_lt_of_mem_factors hx
        exact ih (sizeOf x.1) hlt x.1 rfl
  exact haux (sizeOf c) c rfl

/-- **Exact Soundness (`verifyPrattCert_sound`)**: Every certificate accepted by
`verifyPrattCert` certifies a genuine prime number. -/
theorem verifyPrattCert_sound (c : PrattCert) :
    verifyPrattCert c = true → Nat.Prime c.target := by
  induction c using PrattCert.induction with
  | hTwo =>
    intro _
    exact Nat.prime_two
  | hNode p a factors ih =>
    intro h
    simp only [verifyPrattCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hp2, ha1⟩, hal⟩, hprod⟩, hfermat⟩, hfacs⟩
    have hp_ge2 : 2 ≤ p := by omega
    have hfac_all := (verifyPrattFactors_iff p a factors).mp hfacs
    have hfermat_mod : a ^ (p - 1) ≡ 1 [MOD p] :=
      (modPowMod_eq_one_iff (by omega)).mp hfermat
    apply pratt75_lucas_sound_of_factorList hp_ge2 ha1 hal
      (by rw [← certFactorProd_eq_factorProd, hprod])
    · intro qe hmem
      rcases List.mem_map.mp hmem with ⟨⟨c', e'⟩, hmem', hEq⟩
      cases hEq
      exact ih (c', e') hmem' (hfac_all (c', e') hmem').2.2
    · exact hfermat_mod
    · intro qe hmem hcontra
      rcases List.mem_map.mp hmem with ⟨⟨c', e'⟩, hmem', hEq⟩
      cases hEq
      have hne := (hfac_all (c', e') hmem').2.1
      exact hne ((modPowMod_eq_one_iff (by omega)).mpr hcontra)

/-- Every certificate tree satisfies the tree edge-vertex identity
`factorCount c + 1 = nodeCount c`. -/
theorem factorCount_add_one_eq_nodeCount (c : PrattCert) :
    factorCount c + 1 = nodeCount c := by
  induction c using PrattCert.induction with
  | hTwo => rfl
  | hNode _ _ factors ih =>
    simp only [factorCount, nodeCount]
    have haux : ∀ fs : List (PrattCert × ℕ),
        (∀ x ∈ fs, factorCount x.1 + 1 = nodeCount x.1) →
        fs.length + factorCountFactors fs = nodeCountFactors fs := by
      intro fs hfs
      induction fs with
      | nil => simp [factorCountFactors, nodeCountFactors]
      | cons hd tl ihtl =>
        rcases hd with ⟨c', e'⟩
        simp only [List.length_cons, factorCountFactors, nodeCountFactors]
        have hsub : factorCount c' + 1 = nodeCount c' := hfs (c', e') (by simp)
        have htl := ihtl fun x hx => hfs x (by simp [hx])
        omega
    have h := haux factors ih
    omega

/-- In any verified `certNode p a factors`, every factor `(c', e') ∈ factors` satisfies
`2 ≤ c'.target`, `c'.target ≤ p - 1`, and `e' ≤ p - 1`. -/
theorem factor_bounds_of_verify {p a : ℕ} {factors : List (PrattCert × ℕ)}
    (h : verifyPrattCert (.certNode p a factors) = true) :
    ∀ x ∈ factors, 2 ≤ x.1.target ∧ x.1.target ≤ p - 1 ∧ x.2 ≤ p - 1 := by
  simp only [verifyPrattCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hp2, _⟩, _⟩, hprod⟩, _⟩, hfacs⟩
  have hfac_all := (verifyPrattFactors_iff p a factors).mp hfacs
  have hprod_pos : ∀ fs : List (PrattCert × ℕ),
      (∀ y ∈ fs, 2 ≤ y.1.target) → 1 ≤ certFactorProd fs := by
    intro fs hge2
    induction fs with
    | nil => simp [certFactorProd]
    | cons hd tl ih =>
      rcases hd with ⟨c', e'⟩
      simp only [certFactorProd]
      have hc2 : 2 ≤ c'.target := hge2 (c', e') (by simp)
      have hpow : 1 ≤ c'.target ^ e' := Nat.one_le_pow e' c'.target (by omega)
      have htl : 1 ≤ certFactorProd tl := ih fun y hy => hge2 y (by simp [hy])
      exact Nat.mul_le_mul hpow htl
  have hle_prod : ∀ fs : List (PrattCert × ℕ),
      (∀ y ∈ fs, 2 ≤ y.1.target ∧ 1 ≤ y.2) →
      ∀ x ∈ fs, x.1.target ^ x.2 ≤ certFactorProd fs := by
    intro fs hall x hx
    induction fs with
    | nil => simp at hx
    | cons hd tl ih =>
      rcases hd with ⟨c', e'⟩
      simp only [certFactorProd]
      have hge2 : ∀ y ∈ tl, 2 ≤ y.1.target := fun y hy => (hall y (by simp [hy])).1
      rcases List.mem_cons.mp hx with rfl | hmem
      · have htl := hprod_pos tl hge2
        calc
          c'.target ^ e' = c'.target ^ e' * 1 := (Nat.mul_one _).symm
          _ ≤ c'.target ^ e' * certFactorProd tl := Nat.mul_le_mul_left _ htl
      · have hc2 : 2 ≤ c'.target := (hall (c', e') (by simp)).1
        have hc1 : 1 ≤ c'.target ^ e' := Nat.one_le_pow e' c'.target (by omega)
        have htl := ih (fun y hy => hall y (by simp [hy])) hmem
        calc
          x.1.target ^ x.2 = 1 * x.1.target ^ x.2 := (Nat.one_mul _).symm
          _ ≤ c'.target ^ e' * certFactorProd tl := Nat.mul_le_mul hc1 htl
  have hall : ∀ y ∈ factors, 2 ≤ y.1.target ∧ 1 ≤ y.2 := by
    intro y hy
    have hy' := hfac_all y hy
    exact ⟨(verifyPrattCert_sound y.1 hy'.2.2).two_le, hy'.1⟩
  intro x hx
  have hx_ge := hall x hx
  have hpow_le : x.1.target ^ x.2 ≤ p - 1 := by
    rw [← hprod]
    exact hle_prod factors hall x hx
  have ht_le : x.1.target ≤ p - 1 := by
    have h1 : x.1.target ≤ x.1.target ^ x.2 := Nat.le_self_pow (by omega) x.1.target
    omega
  have he_le : x.2 ≤ p - 1 := by
    have h1 : x.2 < 2 ^ x.2 := Nat.lt_two_pow_self
    have h2 : 2 ^ x.2 ≤ x.1.target ^ x.2 := Nat.pow_le_pow_left hx_ge.1 x.2
    omega
  exact ⟨hx_ge.1, ht_le, he_le⟩

/-! ## Section 3: Universal Bit-Length and Verification-Complexity Bounds -/

/-- Exact node-and-edge serialized bit-length bound for any verified `PrattCert` with
`c.target ≤ B`: `bitLen c ≤ (6 * nodeCount c + 3 * factorCount c) * natBitLen B`. -/
theorem bitLen_le_node_factor_of_verify (c : PrattCert) (B : ℕ) :
    verifyPrattCert c = true → c.target ≤ B →
    bitLen c ≤ (6 * nodeCount c + 3 * factorCount c) * natBitLen B := by
  have hL1 : 1 ≤ natBitLen B := by simp [natBitLen]
  induction c using PrattCert.induction with
  | hTwo =>
    intro _ _
    simp only [bitLen, nodeCount, factorCount]
    nlinarith
  | hNode p a factors ih =>
    intro h hB
    have hfb := factor_bounds_of_verify h
    simp only [verifyPrattCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hp2, _⟩, hal⟩, _⟩, _⟩, hfacs⟩
    have hfac_all := (verifyPrattFactors_iff p a factors).mp hfacs
    have haux : ∀ fs : List (PrattCert × ℕ),
        (∀ x ∈ fs, (verifyPrattCert x.1 = true → x.1.target ≤ B →
          bitLen x.1 ≤ (6 * nodeCount x.1 + 3 * factorCount x.1) * natBitLen B) ∧
          verifyPrattCert x.1 = true ∧ x.1.target ≤ B ∧ x.2 ≤ B) →
        bitLenFactors fs ≤
          (6 * nodeCountFactors fs + 3 * (fs.length + factorCountFactors fs)) * natBitLen B := by
      intro fs hfs
      induction fs with
      | nil => simp [bitLenFactors, nodeCountFactors, factorCountFactors]
      | cons hd tl ihtl =>
        rcases hd with ⟨c', e'⟩
        simp only [bitLenFactors, nodeCountFactors, factorCountFactors, List.length_cons]
        have hhd := hfs (c', e') (by simp)
        have hc' := hhd.1 hhd.2.1 hhd.2.2.1
        have htl := ihtl fun x hx => hfs x (by simp [hx])
        have he_bl : natBitLen e' ≤ natBitLen B := by
          simp only [natBitLen]
          have hle : e' ≤ B := hhd.2.2.2
          have := Nat.log_mono_right (b := 2) hle
          omega
        nlinarith
    have hfs_ok : ∀ x ∈ factors,
        (verifyPrattCert x.1 = true → x.1.target ≤ B →
          bitLen x.1 ≤ (6 * nodeCount x.1 + 3 * factorCount x.1) * natBitLen B) ∧
        verifyPrattCert x.1 = true ∧ x.1.target ≤ B ∧ x.2 ≤ B := by
      intro x hx
      have h1 := hfac_all x hx
      have h2 := hfb x hx
      change p ≤ B at hB
      exact ⟨ih x hx, h1.2.2, by omega, by omega⟩
    have hfac_bound := haux factors hfs_ok
    have hp_bl : natBitLen p ≤ natBitLen B := by
      simp only [natBitLen]
      change p ≤ B at hB
      have := Nat.log_mono_right (b := 2) hB
      omega
    have ha_bl : natBitLen a ≤ natBitLen B := by
      simp only [natBitLen]
      change p ≤ B at hB
      have := Nat.log_mono_right (b := 2) (by omega : a ≤ B)
      omega
    simp only [bitLen, nodeCount, factorCount]
    nlinarith

/-- Simplified bit-length bound for any verified `PrattCert`:
`bitLen c ≤ 9 * nodeCount c * natBitLen c.target`. -/
theorem bitLen_le_of_verify (c : PrattCert) (h : verifyPrattCert c = true) :
    bitLen c ≤ 9 * nodeCount c * natBitLen c.target := by
  have h1 := bitLen_le_node_factor_of_verify c c.target h (le_refl _)
  have h2 := factorCount_add_one_eq_nodeCount c
  nlinarith

/-- Exact node-and-edge verification multiplication bound for any verified `PrattCert` with
`c.target ≤ B`: `verifMults c ≤ (2 * nodeCount c + 5 * factorCount c) * natBitLen B`. -/
theorem verifMults_le_node_factor_of_verify (c : PrattCert) (B : ℕ) :
    verifyPrattCert c = true → c.target ≤ B →
    verifMults c ≤ (2 * nodeCount c + 5 * factorCount c) * natBitLen B := by
  have hL1 : 1 ≤ natBitLen B := by simp [natBitLen]
  induction c using PrattCert.induction with
  | hTwo =>
    intro _ _
    simp only [verifMults, nodeCount, factorCount]
    omega
  | hNode p a factors ih =>
    intro h hB
    have hfb := factor_bounds_of_verify h
    simp only [verifyPrattCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hp2, _⟩, _⟩, _⟩, _⟩, hfacs⟩
    have hfac_all := (verifyPrattFactors_iff p a factors).mp hfacs
    change p ≤ B at hB
    have haux : ∀ fs : List (PrattCert × ℕ),
        (∀ x ∈ fs, (verifyPrattCert x.1 = true → x.1.target ≤ B →
          verifMults x.1 ≤ (2 * nodeCount x.1 + 5 * factorCount x.1) * natBitLen B) ∧
          verifyPrattCert x.1 = true ∧ x.1.target ≤ B ∧ x.2 ≤ B) →
        verifMultsFactors p fs ≤
          (2 * nodeCountFactors fs + 5 * (fs.length + factorCountFactors fs)) * natBitLen B := by
      intro fs hfs
      induction fs with
      | nil => simp [verifMultsFactors, nodeCountFactors, factorCountFactors]
      | cons hd tl ihtl =>
        rcases hd with ⟨c', e'⟩
        simp only [verifMultsFactors, nodeCountFactors, factorCountFactors, List.length_cons]
        have hhd := hfs (c', e') (by simp)
        have hc' := hhd.1 hhd.2.1 hhd.2.2.1
        have htl := ihtl fun x hx => hfs x (by simp [hx])
        have hm_e : modPowMults e' ≤ 2 * natBitLen B := modPowMults_le_of_le hhd.2.2.2
        have hdiv_le : (p - 1) / c'.target ≤ B := le_trans (Nat.div_le_self _ _) (by omega)
        have hm_div : modPowMults ((p - 1) / c'.target) ≤ 2 * natBitLen B :=
          modPowMults_le_of_le hdiv_le
        nlinarith
    have hfs_ok : ∀ x ∈ factors,
        (verifyPrattCert x.1 = true → x.1.target ≤ B →
          verifMults x.1 ≤ (2 * nodeCount x.1 + 5 * factorCount x.1) * natBitLen B) ∧
        verifyPrattCert x.1 = true ∧ x.1.target ≤ B ∧ x.2 ≤ B := by
      intro x hx
      have h1 := hfac_all x hx
      have h2 := hfb x hx
      exact ⟨ih x hx, h1.2.2, by omega, by omega⟩
    have hfac_bound := haux factors hfs_ok
    have hm_pm1 : modPowMults (p - 1) ≤ 2 * natBitLen B := modPowMults_le_of_le (by omega)
    simp only [verifMults, nodeCount, factorCount]
    nlinarith

/-- Simplified verification multiplication bound:
`verifMults c ≤ 7 * nodeCount c * natBitLen c.target`. -/
theorem verifMults_le_of_verify (c : PrattCert) (h : verifyPrattCert c = true) :
    verifMults c ≤ 7 * nodeCount c * natBitLen c.target := by
  have h1 := verifMults_le_node_factor_of_verify c c.target h (le_refl _)
  have h2 := factorCount_add_one_eq_nodeCount c
  nlinarith

/-- Monotone lifting from modular multiplication count to schoolbook bit-operation count:
`verifBitOps c ≤ verifMults c * (Nat.log 2 B + 2) ^ 2` whenever `c` is verified and
`c.target ≤ B`. -/
theorem verifBitOps_le_verifMults_mul (c : PrattCert) (B : ℕ) :
    verifyPrattCert c = true → c.target ≤ B →
    verifBitOps c ≤ verifMults c * (Nat.log 2 B + 2) ^ 2 := by
  induction c using PrattCert.induction with
  | hTwo =>
    intro _ _
    simp [verifBitOps, verifMults]
  | hNode p a factors ih =>
    intro h hB
    have hfb := factor_bounds_of_verify h
    simp only [verifyPrattCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hfacs⟩
    have hfac_all := (verifyPrattFactors_iff p a factors).mp hfacs
    change p ≤ B at hB
    have hsq_le : (Nat.log 2 p + 2) ^ 2 ≤ (Nat.log 2 B + 2) ^ 2 := by
      have hlog : Nat.log 2 p ≤ Nat.log 2 B := Nat.log_mono_right (b := 2) hB
      exact Nat.pow_le_pow_left (by omega) 2
    have haux : ∀ fs : List (PrattCert × ℕ),
        (∀ x ∈ fs, (verifyPrattCert x.1 = true → x.1.target ≤ B →
          verifBitOps x.1 ≤ verifMults x.1 * (Nat.log 2 B + 2) ^ 2) ∧
          verifyPrattCert x.1 = true ∧ x.1.target ≤ B) →
        verifBitOpsFactors p fs ≤ verifMultsFactors p fs * (Nat.log 2 B + 2) ^ 2 := by
      intro fs hfs
      induction fs with
      | nil => simp [verifBitOpsFactors, verifMultsFactors]
      | cons hd tl ihtl =>
        rcases hd with ⟨c', e'⟩
        simp only [verifBitOpsFactors, verifMultsFactors, modPowBitOps]
        have hhd := hfs (c', e') (by simp)
        have hc' := hhd.1 hhd.2.1 hhd.2.2
        have htl := ihtl fun x hx => hfs x (by simp [hx])
        have h1 : (modPowMults e' + 1) * (Nat.log 2 p + 2) ^ 2 ≤
            (modPowMults e' + 1) * (Nat.log 2 B + 2) ^ 2 := Nat.mul_le_mul_left _ hsq_le
        have h2 : modPowMults ((p - 1) / c'.target) * (Nat.log 2 p + 2) ^ 2 ≤
            modPowMults ((p - 1) / c'.target) * (Nat.log 2 B + 2) ^ 2 :=
          Nat.mul_le_mul_left _ hsq_le
        linarith
    have hfs_ok : ∀ x ∈ factors,
        (verifyPrattCert x.1 = true → x.1.target ≤ B →
          verifBitOps x.1 ≤ verifMults x.1 * (Nat.log 2 B + 2) ^ 2) ∧
        verifyPrattCert x.1 = true ∧ x.1.target ≤ B := by
      intro x hx
      exact ⟨ih x hx, (hfac_all x hx).2.2, by have := (hfb x hx).2.1; omega⟩
    have hfac_bound := haux factors hfs_ok
    have htop : modPowBitOps (p - 1) p ≤ modPowMults (p - 1) * (Nat.log 2 B + 2) ^ 2 :=
      Nat.mul_le_mul_left _ hsq_le
    simp only [verifBitOps, verifMults]
    linarith

/-! ## Section 4: Completeness and Pratt's Exact `O(log p)` Succinctness Bounds -/

/-- Every odd positive integer `m` factors canonically into a list of odd prime-power pairs
`(q, e)` with `Nat.Prime q`, `3 ≤ q ≤ m`, `1 ≤ e`, and `factorProd l = m`. -/
theorem odd_prime_power_list (m : ℕ) (hm_pos : 1 ≤ m) (hm_odd : m % 2 = 1) :
    ∃ l : List (ℕ × ℕ),
      (∀ x ∈ l, Nat.Prime x.1 ∧ 3 ≤ x.1 ∧ x.1 ≤ m ∧ 1 ≤ x.2) ∧ factorProd l = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      exact ⟨[], by simp, rfl⟩
    · set q := m.minFac
      have hq_prime : Nat.Prime q := Nat.minFac_prime hm1
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      have hq_ne2 : q ≠ 2 := by
        intro h2
        rw [h2] at hq_dvd
        omega
      have hq_ge3 : 3 ≤ q := by have := hq_prime.two_le; omega
      have hq_le : q ≤ m := Nat.le_of_dvd (by omega) hq_dvd
      set e := m.factorization q
      have he_pos : 1 ≤ e :=
        Nat.Prime.factorization_pos_of_dvd hq_prime (by omega) hq_dvd
      have hqe_dvd : q ^ e ∣ m := Nat.ordProj_dvd m q
      have hqe_ge3 : 3 ≤ q ^ e := by
        have := Nat.le_self_pow (by omega : e ≠ 0) q
        omega
      set m' := m / q ^ e
      have hmul : q ^ e * m' = m := Nat.mul_div_cancel' hqe_dvd
      have hm'_pos : 1 ≤ m' :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hqe_dvd) (by omega)
      have hm'_lt : m' < m := by nlinarith
      have hm'_odd : m' % 2 = 1 := by
        by_contra hnot
        have h2dvd : 2 ∣ m' := Nat.dvd_of_mod_eq_zero (by omega)
        have h2m : 2 ∣ m := by
          rw [← hmul]
          exact dvd_mul_of_dvd_right h2dvd _
        omega
      obtain ⟨l', hl'_prop, hl'_prod⟩ := ih m' hm'_lt hm'_pos hm'_odd
      refine ⟨(q, e) :: l', ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨hq_prime, hq_ge3, hq_le, he_pos⟩
        · have hx' := hl'_prop x hmem
          exact ⟨hx'.1, hx'.2.1, le_trans hx'.2.2.1 (le_of_lt hm'_lt), hx'.2.2.2⟩
      · simp only [factorProd, hl'_prod, hmul]

/-- Every even positive integer `n ≥ 2` splits as `2 ^ e₂ * m` with `1 ≤ e₂`, `1 ≤ m`,
`m % 2 = 1`, and `m ≤ n / 2`. -/
theorem even_split_two_pow (n : ℕ) (hn_pos : 2 ≤ n) (hn_even : n % 2 = 0) :
    ∃ e₂ m : ℕ, 1 ≤ e₂ ∧ 1 ≤ m ∧ m % 2 = 1 ∧ 2 ^ e₂ * m = n ∧ m ≤ n / 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    set half := n / 2
    have hhalf_pos : 1 ≤ half := by omega
    by_cases hodd : half % 2 = 1
    · exact ⟨1, half, le_refl 1, hhalf_pos, hodd, by omega, le_refl _⟩
    · have hhalf_even : half % 2 = 0 := by omega
      have hhalf_ge2 : 2 ≤ half := by omega
      have hhalf_lt : half < n := by omega
      obtain ⟨e', m, he', hm1, hmodd, hmul, hmle⟩ := ih half hhalf_lt hhalf_ge2 hhalf_even
      refine ⟨e' + 1, m, by omega, hm1, hmodd, ?_, by omega⟩
      calc
        2 ^ (e' + 1) * m = 2 * (2 ^ e' * m) := by rw [pow_succ']; ring
        _ = 2 * half := by rw [hmul]
        _ = n := by omega

/-- Strong-induction engine: every prime `p` admits a verified `PrattCert` satisfying exact
exponential tree-size invariants:
- For `p = 2`: `certTwo` (`nodeCount = 1`, `expSum = 0`);
- For odd prime `p ≥ 3`: `∃ k, nodeCount c = 2 * k ∧ 2 ^ k ≤ p - 1` and
  `2 * 2 ^ expSum c ≤ (p - 1) ^ 2`. -/
theorem exists_prattCert_strong (p : ℕ) (hp : Nat.Prime p) :
    ∃ c : PrattCert,
      c.target = p ∧
      verifyPrattCert c = true ∧
      (p = 2 → nodeCount c = 1 ∧ expSum c = 0) ∧
      (3 ≤ p → (∃ k : ℕ, nodeCount c = 2 * k ∧ 2 ^ k ≤ p - 1) ∧
        2 * 2 ^ expSum c ≤ (p - 1) ^ 2) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hp2 : p = 2
    · subst hp2
      exact ⟨.certTwo, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
    · have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
      have hp_odd : p % 2 = 1 := by
        have hnot2 : ¬ 2 ∣ p := by
          intro h2
          exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2).symm
        omega
      have hpm1_even : (p - 1) % 2 = 0 := by omega
      obtain ⟨e₂, m, he₂, hm1, hmodd, hsplit, hm_le⟩ :=
        even_split_two_pow (p - 1) (by omega) hpm1_even
      obtain ⟨l, hl_prop, hl_prod⟩ := odd_prime_power_list m hm1 hmodd
      obtain ⟨a, ha1, hal, hfermat, hno_sub⟩ := pratt75_lucas_complete hp
      -- Build sub-certificates for every odd prime-power `(q, e) ∈ l`.
      have hbuild : ∀ fs : List (ℕ × ℕ),
          (∀ x ∈ fs, Nat.Prime x.1 ∧ 3 ≤ x.1 ∧ x.1 < p ∧ 1 ≤ x.2) →
          ∃ cs : List (PrattCert × ℕ),
            certFactorProd cs = factorProd fs ∧
            (∀ y ∈ cs, 1 ≤ y.2 ∧ verifyPrattCert y.1 = true ∧
              (y.1.target, y.2) ∈ fs) ∧
            (∃ K : ℕ, nodeCountFactors cs = 2 * K ∧ 2 ^ K ≤ factorProd fs) ∧
            2 ^ expSumFactors cs ≤ (factorProd fs) ^ 2 := by
        intro fs hfs
        induction fs with
        | nil =>
          exact ⟨[], rfl, by simp, ⟨0, rfl, by simp [factorProd]⟩, by simp [expSumFactors, factorProd]⟩
        | cons hd tl ihtl =>
          rcases hd with ⟨q, e⟩
          have hhd := hfs (q, e) (by simp)
          obtain ⟨cq, hcq_t, hcq_v, _, hcq_odd⟩ := ih q hhd.2.2.1 hhd.1
          obtain ⟨⟨kq, hkq_eq, hkq_le⟩, hexp_q⟩ := hcq_odd hhd.2.1
          obtain ⟨cs_tl, hprod_tl, hmem_tl, ⟨Ktl, hKtl_eq, hKtl_le⟩, hexp_tl⟩ :=
            ihtl fun x hx => hfs x (by simp [hx])
          refine ⟨(cq, e) :: cs_tl, ?_, ?_, ?_, ?_⟩
          · simp only [certFactorProd, factorProd, hcq_t, hprod_tl]
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hmem
            · exact ⟨hhd.2.2.2, hcq_v, by simp [hcq_t]⟩
            · have hy' := hmem_tl y hmem
              exact ⟨hy'.1, hy'.2.1, List.mem_cons_of_mem _ hy'.2.2⟩
          · refine ⟨kq + Ktl, ?_, ?_⟩
            · simp only [nodeCountFactors, hkq_eq, hKtl_eq]; ring
            · have hq_le_qe : q ≤ q ^ e := Nat.le_self_pow (by omega : e ≠ 0) q
              have hkq_le_qe : 2 ^ kq ≤ q ^ e := by omega
              simp only [factorProd]
              calc
                2 ^ (kq + Ktl) = 2 ^ kq * 2 ^ Ktl := pow_add 2 kq Ktl
                _ ≤ q ^ e * factorProd tl := Nat.mul_le_mul hkq_le_qe hKtl_le
          · -- Show `2 ^ (e + expSum cq) ≤ (q ^ e) ^ 2`.
            have hq_exp_bound : 2 ^ (e + expSum cq) ≤ (q ^ e) ^ 2 := by
              have hq_sq_ge2 : 2 ≤ q ^ 2 := by nlinarith [hhd.2.1]
              have h1 : 2 * 2 ^ expSum cq ≤ q ^ 2 := by
                have hqm : (q - 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
                omega
              have he_split : 2 ^ (e + expSum cq) = 2 ^ (e - 1) * (2 * 2 ^ expSum cq) := by
                have heq : e + expSum cq = (e - 1) + (expSum cq + 1) := by omega
                rw [heq, pow_add, pow_succ']
              have h2 : 2 ^ (e - 1) ≤ (q ^ 2) ^ (e - 1) := Nat.pow_le_pow_left hq_sq_ge2 (e - 1)
              have h3 : (q ^ 2) ^ (e - 1) * q ^ 2 = (q ^ e) ^ 2 := by
                calc
                  (q ^ 2) ^ (e - 1) * q ^ 2 = (q ^ 2) ^ (e - 1 + 1) := (pow_succ _ _).symm
                  _ = (q ^ 2) ^ e := by congr 1; omega
                  _ = q ^ (2 * e) := (pow_mul q 2 e).symm
                  _ = q ^ (e * 2) := by rw [mul_comm]
                  _ = (q ^ e) ^ 2 := pow_mul q e 2
              calc
                2 ^ (e + expSum cq) = 2 ^ (e - 1) * (2 * 2 ^ expSum cq) := he_split
                _ ≤ (q ^ 2) ^ (e - 1) * q ^ 2 := Nat.mul_le_mul h2 h1
                _ = (q ^ e) ^ 2 := h3
            simp only [expSumFactors, factorProd]
            calc
              2 ^ (e + expSum cq + expSumFactors cs_tl)
                  = 2 ^ (e + expSum cq) * 2 ^ expSumFactors cs_tl := pow_add 2 _ _
              _ ≤ (q ^ e) ^ 2 * (factorProd tl) ^ 2 := Nat.mul_le_mul hq_exp_bound hexp_tl
              _ = (q ^ e * factorProd tl) ^ 2 := (mul_pow _ _ 2).symm
      have hl_ok : ∀ x ∈ l, Nat.Prime x.1 ∧ 3 ≤ x.1 ∧ x.1 < p ∧ 1 ≤ x.2 := by
        intro x hx
        have hx' := hl_prop x hx
        exact ⟨hx'.1, hx'.2.1, by omega, hx'.2.2.2⟩
      obtain ⟨cs, hcs_prod, hcs_mem, ⟨K, hK_eq, hK_le⟩, hcs_exp⟩ := hbuild l hl_ok
      set factors : List (PrattCert × ℕ) := (.certTwo, e₂) :: cs
      set cert : PrattCert := .certNode p a factors
      have hprod_eq : certFactorProd factors = p - 1 := by
        simp only [factors, certFactorProd, PrattCert.target, hcs_prod, hl_prod, hsplit]
      have hverif : verifyPrattCert cert = true := by
        simp only [cert, verifyPrattCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        refine ⟨⟨⟨⟨⟨by omega, ha1⟩, hal⟩, hprod_eq⟩,
          (modPowMod_eq_one_iff (by omega)).mpr hfermat⟩, ?_⟩
        rw [verifyPrattFactors_iff]
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hmem
        · refine ⟨he₂, ?_, rfl⟩
          intro h1
          have hmod := (modPowMod_eq_one_iff (by omega)).mp h1
          exact hno_sub 2 Nat.prime_two (Nat.dvd_of_mod_eq_zero hpm1_even) hmod
        · have hy' := hcs_mem y hmem
          have hq_prop := hl_ok (y.1.target, y.2) hy'.2.2
          refine ⟨hy'.1, ?_, hy'.2.1⟩
          intro h1
          have hmod := (modPowMod_eq_one_iff (by omega)).mp h1
          have hq_dvd_pm1 : y.1.target ∣ p - 1 := by
            rw [← hprod_eq, certFactorProd_eq_factorProd]
            have hmem_map : (y.1.target, y.2) ∈ factors.map (fun z => (z.1.target, z.2)) :=
              List.mem_map.mpr ⟨y, List.mem_cons_of_mem _ hmem, rfl⟩
            have hdvd_f : ∀ gs : List (ℕ × ℕ), ∀ z ∈ gs, 1 ≤ z.2 → z.1 ∣ factorProd gs := by
              intro gs z hz hz1
              induction gs with
              | nil => simp at hz
              | cons g gs' ihg =>
                simp only [factorProd]
                rcases List.mem_cons.mp hz with rfl | htl
                · exact dvd_mul_of_dvd_left (dvd_pow_self z.1 (by omega)) _
                · exact dvd_mul_of_dvd_right (ihg htl) _
            exact hdvd_f _ (y.1.target, y.2) hmem_map hy'.1
          exact hno_sub y.1.target hq_prop.1 hq_dvd_pm1 hmod
      refine ⟨cert, rfl, hverif, fun h => by omega, fun _ => ?_⟩
      constructor
      · refine ⟨1 + K, ?_, ?_⟩
        · simp only [cert, factors, nodeCount, nodeCountFactors, hK_eq]; ring
        · have h2_le : 2 ≤ 2 ^ e₂ := Nat.le_self_pow (by omega : e₂ ≠ 0) 2
          calc
            2 ^ (1 + K) = 2 * 2 ^ K := by rw [pow_add, pow_one]
            _ ≤ 2 ^ e₂ * factorProd l := Nat.mul_le_mul h2_le hK_le
            _ = p - 1 := by rw [hl_prod, hsplit]
      · have he2_sq : 2 * 2 ^ e₂ ≤ (2 ^ e₂) ^ 2 := by
          have : 2 * 2 ^ e₂ = 2 ^ (e₂ + 1) := by rw [pow_succ']
          have hpow : (2 ^ e₂) ^ 2 = 2 ^ (2 * e₂) := by rw [← pow_mul, mul_comm]
          rw [this, hpow]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        simp only [cert, factors, expSum, expSumFactors]
        calc
          2 * 2 ^ (e₂ + 0 + expSumFactors cs)
              = (2 * 2 ^ e₂) * 2 ^ expSumFactors cs := by rw [add_zero, pow_add]; ring
          _ ≤ (2 ^ e₂) ^ 2 * (factorProd l) ^ 2 := Nat.mul_le_mul he2_sq hcs_exp
          _ = (2 ^ e₂ * factorProd l) ^ 2 := (mul_pow _ _ 2).symm
          _ = (p - 1) ^ 2 := by rw [hl_prod, hsplit]

/-- **Completeness (`exists_prattCert_of_prime`)**: Every prime `p` has a verified `PrattCert`. -/
theorem exists_prattCert_of_prime {p : ℕ} (hp : Nat.Prime p) :
    ∃ c : PrattCert, c.target = p ∧ verifyPrattCert c = true := by
  obtain ⟨c, ht, hv, _, _⟩ := exists_prattCert_strong p hp
  exact ⟨c, ht, hv⟩

/-- **Pratt (1975) Exact Succinctness Theorem (`exists_succinct_prattCert_of_prime`)**:
Every prime `p` has a verified `PrattCert` simultaneously satisfying:
1. `nodeCount c ≤ 2 * Nat.log 2 p` (and hence `≤ 2 * Nat.log 2 p + 1`),
2. `expSum c ≤ 2 * Nat.log 2 p`,
3. `multCount c ≤ 4 * Nat.log 2 p` (Pratt 1975 Lemma 2),
4. `bitLen c ≤ 18 * (Nat.log 2 p + 1) ^ 2`,
5. `verifMults c ≤ 14 * (Nat.log 2 p + 1) ^ 2`,
6. `verifBitOps c ≤ 14 * (Nat.log 2 p + 2) ^ 4`. -/
theorem exists_succinct_prattCert_of_prime {p : ℕ} (hp : Nat.Prime p) :
    ∃ c : PrattCert,
      c.target = p ∧
      verifyPrattCert c = true ∧
      nodeCount c ≤ 2 * Nat.log 2 p ∧
      expSum c ≤ 2 * Nat.log 2 p ∧
      multCount c ≤ 4 * Nat.log 2 p ∧
      bitLen c ≤ 18 * (Nat.log 2 p + 1) ^ 2 ∧
      verifMults c ≤ 14 * (Nat.log 2 p + 1) ^ 2 ∧
      verifBitOps c ≤ 14 * (Nat.log 2 p + 2) ^ 4 := by
  obtain ⟨c, ht, hv, h2, hodd⟩ := exists_prattCert_strong p hp
  have hnodes : nodeCount c ≤ 2 * Nat.log 2 p := by
    by_cases hp2 : p = 2
    · obtain ⟨hn, _⟩ := h2 hp2
      subst hp2
      rw [hn]
      decide
    · have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
      obtain ⟨⟨k, hkeq, hkle⟩, _⟩ := hodd hp_ge3
      have hk_log : k ≤ Nat.log 2 p := by
        have hlt : 2 ^ k < 2 ^ (Nat.log 2 p + 1) :=
          lt_of_le_of_lt (le_trans hkle (by omega)) (Nat.lt_pow_succ_log_self (by decide) p)
        have hkl := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
        omega
      omega
  have hexp : expSum c ≤ 2 * Nat.log 2 p := by
    by_cases hp2 : p = 2
    · obtain ⟨_, he⟩ := h2 hp2
      subst hp2
      simp [he]
    · have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
      obtain ⟨_, he_sq⟩ := hodd hp_ge3
      have hlt_p : p - 1 < 2 ^ (Nat.log 2 p + 1) :=
        lt_of_lt_of_le (by omega) (le_of_lt (Nat.lt_pow_succ_log_self (by decide) p))
      have hsq_lt : (p - 1) ^ 2 < 2 ^ (2 * Nat.log 2 p + 2) := by
        have h1 : (p - 1) ^ 2 < (2 ^ (Nat.log 2 p + 1)) ^ 2 :=
          Nat.pow_lt_pow_left hlt_p (by decide)
        have h2' : (2 ^ (Nat.log 2 p + 1)) ^ 2 = 2 ^ (2 * Nat.log 2 p + 2) := by
          rw [← pow_mul]; congr 1; ring
        rwa [h2'] at h1
      have hpow_lt : 2 ^ (expSum c + 1) < 2 ^ (2 * Nat.log 2 p + 2) := by
        rw [pow_succ']
        exact lt_of_le_of_lt he_sq hsq_lt
      have hle := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
      omega
  have hmult : multCount c ≤ 4 * Nat.log 2 p := by
    unfold multCount
    omega
  have hbit : bitLen c ≤ 18 * (Nat.log 2 p + 1) ^ 2 := by
    have h1 := bitLen_le_of_verify c hv
    rw [ht] at h1
    simp only [natBitLen] at h1
    nlinarith
  have hvm : verifMults c ≤ 14 * (Nat.log 2 p + 1) ^ 2 := by
    have h1 := verifMults_le_of_verify c hv
    rw [ht] at h1
    simp only [natBitLen] at h1
    nlinarith
  have hvb : verifBitOps c ≤ 14 * (Nat.log 2 p + 2) ^ 4 := by
    have h1 := verifBitOps_le_verifMults_mul c p hv (le_of_eq ht)
    have h2' : verifMults c * (Nat.log 2 p + 2) ^ 2 ≤
        14 * (Nat.log 2 p + 1) ^ 2 * (Nat.log 2 p + 2) ^ 2 :=
      Nat.mul_le_mul_right _ hvm
    have h3 : (Nat.log 2 p + 1) ^ 2 ≤ (Nat.log 2 p + 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h4 : 14 * (Nat.log 2 p + 1) ^ 2 * (Nat.log 2 p + 2) ^ 2 ≤
        14 * (Nat.log 2 p + 2) ^ 4 := by
      have : (Nat.log 2 p + 2) ^ 4 = (Nat.log 2 p + 2) ^ 2 * (Nat.log 2 p + 2) ^ 2 := by ring
      rw [this]
      nlinarith
    exact le_trans h1 (le_trans h2' h4)
  exact ⟨c, ht, hv, hnodes, hexp, hmult, hbit, hvm, hvb⟩

/-- Corollary: `nodeCount c ≤ 2 * Nat.log 2 p + 1` (weakened form matching `2 log₂ p + 1`). -/
theorem prattCert_nodeCount_le {p : ℕ} (hp : Nat.Prime p) :
    ∃ c : PrattCert, c.target = p ∧ verifyPrattCert c = true ∧
      nodeCount c ≤ 2 * Nat.log 2 p + 1 := by
  obtain ⟨c, ht, hv, hn, _⟩ := exists_succinct_prattCert_of_prime hp
  exact ⟨c, ht, hv, by omega⟩

/-- Corollary: `bitLen c ≤ 18 * (Nat.log 2 p + 1) ^ 2`. -/
theorem prattCert_bitLen_le {p : ℕ} (hp : Nat.Prime p) :
    ∃ c : PrattCert, c.target = p ∧ verifyPrattCert c = true ∧
      bitLen c ≤ 18 * (Nat.log 2 p + 1) ^ 2 := by
  obtain ⟨c, ht, hv, _, _, _, hb, _⟩ := exists_succinct_prattCert_of_prime hp
  exact ⟨c, ht, hv, hb⟩

end PNP.Pratt75
