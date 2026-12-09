/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.KR87PrimeFalsePositiveCore
import PNP.CommunicationComplexityClassesCore

/-!
# Point–Line Incidence, Integer Inner Product, Private/Public-Coin CRT Protocols, & `D^{eq}` (`CHHS '23`)

This module formalizes the communication-problem definitions, embeddings, CRT randomized
protocols, and Equality-oracle protocol bounds from Sections 1, 2.2, and 4 of Tsun-Ming Cheung,
Hamed Hatami, Kaave Hosseini, and Morgan Shirley (*Separation of the Factorization Norm and
Randomized Communication Complexity*, *38th CCC*, LIPIcs Vol. 264, pp. 1:1–1:16, 2023,
`https://doi.org/10.4230/LIPIcs.CCC.2023.1`):

1. **Point–Line Incidence & Integer Inner Product (`plPred`, `plZpPred`, `iipPred`):**
   - `PL q p` and `PLZp q p` on `[q] × {0, ..., p - 1}` (`[q] := {1, ..., q}`), together with
     `IIP_t m` on `{-m, ..., m}^t`.
   - Embeds `PL q p` into `IIP_3 m` (`pl_embed_iip3`) and `IIP_3 m` into `IIP_t m` for all
     `t ≥ 3` (`iip3_embed_iip_ge3`).
2. **Private-Coin & Public-Coin Protocols (`PrivCommTree`, `PrivRandProtocol`, `HasPrivCoRPCost`):**
   - Compiles private-coin protocols cleanly to `CommunicationComplexityClassesCore.PubRandProtocol`
     (`hasPrivCoRPCost_to_hasCoRPCost`), giving both private-coin `R^{10, priv}` and public-coin
     `R^{10}` (`HasCoRPCost`) and `R` (`HasBPPCost`).
3. **CRT Randomized Protocols (`Proposition 12`, `Remark 13`) & Boundary Fixes:**
   - Uses `KR87PrimeFalsePositiveCore.{chebyshev_primeCounting_lower, omegaPrimeCount_lt_of_lt_pow}`
     to construct explicit `O(log log p)`-bit CRT prime-pool protocols for `PL q p` (all
     `1 ≤ q ≤ p`, using the enlarged `6 * (⌊log₂(p² + p)⌋ + 1)` pool avoiding the `2p` modulus
     undercount at `p = q = 11`), for `PLZp q p` (all `1 ≤ q, q² ≤ p`, reusing a single shared
     prime across both equations via union bound `≤ 1/6 + 1/6 = 1/3`), and for `IIP_t m` (`O(log n)`
     at `m = 2^n` for fixed `t`), plus padded `2^n × 2^n` Boolean matrices.
   - Verifies explicit boundary counterexamples (`pl_2p_modulus_counterexample` at `p = q = 11` and
     `plZp_sqrt_sharp_counterexample` at `p = 5, q = 3`).
4. **Equality-Oracle Trees (`DetEqProtocol`, `HasDeqCost`, `HasUPeqCost`, `Remark 11`):**
   - Defines `DetEqProtocol X Y`, `HasDeqCost`, and `HasUPeqCost` (unambiguous nondeterministic
     equality-oracle protocols), and proves `D^{eq}(IIP_2 m) ≤ 3` (`iip2_deq_le_three`).

## References

- Tsun-Ming Cheung, Hamed Hatami, Kaave Hosseini, and Morgan Shirley (2023), *Separation of the
  Factorization Norm and Randomized Communication Complexity*, *38th CCC*, LIPIcs 264:1:1–1:16,
  `https://doi.org/10.4230/LIPIcs.CCC.2023.1`.
- Arkadev Chattopadhyay, Shachar Lovett, and Marc Vinyals (2019), *Equality alone does not simulate
  randomness*, *34th CCC*.
- Toniann Pitassi, Morgan Shirley, and Adi Shraibman (2023), *The strength of equality oracles in
  communication*, *14th ITCS*, LIPIcs 251:89:1–89:19.
- Suhail Sherif (2021), *Communication Complexity and Quantum Optimization Lower Bounds via Query
  Complexity*, PhD thesis, TIFR Mumbai.
-/

set_option autoImplicit false

namespace PNP.CHHS23PointLineCRTProtocolCore

open scoped BigOperators
open PNP.KR87PrimeFalsePositiveCore (absDiff absDiff_comm absDiff_pos_iff absDiff_lt_of_lt
  primeDivisors mem_primeDivisors omegaPrimeCount omegaPrimeCount_lt_of_lt_pow primesUpTo
  primeCounting mem_primesUpTo pos_of_mem_primesUpTo chebyshev_primeCounting_lower)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open PNP.CommunicationComplexityClassesCore (PubRandProtocol countFin HasCoRPCost HasBPPCost
  hasCoRP_to_hasBPP)

/-! ## Section 1: Point–Line Incidence (`PL`, `PLZp`) and Integer Inner Product (`IIP_t`) -/

/-- Index type `[q] × {0, ..., p - 1}` for point–line incidence matrices `PL` and `PLZp`. -/
abbrev PLIdx (q p : ℕ) : Type := Fin q × Fin p

/-- 1-indexed coordinate `x ∈ {1, ..., q}` corresponding to `i : Fin q`. -/
def plCoord {q : ℕ} (i : Fin q) : ℕ := i.val + 1

/-- `1 ≤ plCoord i` for every `i : Fin q`. -/
theorem one_le_plCoord {q : ℕ} (i : Fin q) : 1 ≤ plCoord i := by
  dsimp only [plCoord]; omega

/-- `plCoord i ≤ q` for every `i : Fin q`. -/
theorem plCoord_le {q : ℕ} (i : Fin q) : plCoord i ≤ q := by
  dsimp only [plCoord]; exact i.isLt

/-- `plCoord` is injective on `Fin q`. -/
theorem plCoord_injective (q : ℕ) : Function.Injective (@plCoord q) := by
  intro i j hij
  dsimp only [plCoord] at hij
  exact Fin.ext (by omega)

/-- Point–line incidence predicate over the integers: `PL[(x, x'), (y, y')] = true` iff
`x * y + x' = y'`, where `x, y ∈ {1, ..., q}` and `x', y' ∈ {0, ..., p - 1}`. -/
def plPred (q p : ℕ) (a b : PLIdx q p) : Bool :=
  decide (plCoord a.1 * plCoord b.1 + a.2.val = b.2.val)

/-- Modular point–line incidence predicate: `PLZp[(x, x'), (y, y')] = true` iff
`x * y + x' ≡ y' [MOD p]`, where `x, y ∈ {1, ..., q}` and `x', y' ∈ {0, ..., p - 1}`. -/
def plZpPred (q p : ℕ) (a b : PLIdx q p) : Bool :=
  decide ((plCoord a.1 * plCoord b.1 + a.2.val) % p = b.2.val % p)

/-- Real `{0, 1}` matrix associated with a Boolean two-party function `f : X → Y → Bool`. -/
def boolMat {X Y : Type*} (f : X → Y → Bool) : Matrix X Y ℝ :=
  fun x y => if f x y then 1 else 0

/-- Exact characterization of `plPred` as integer point–line incidence. -/
theorem plPred_eq_true_iff (q p : ℕ) (a b : PLIdx q p) :
    plPred q p a b = true ↔ plCoord a.1 * plCoord b.1 + a.2.val = b.2.val := by
  simp [plPred]

/-- Exact characterization of `plZpPred` when `b.2.val < p`. -/
theorem plZpPred_eq_true_iff (q p : ℕ) (a b : PLIdx q p) :
    plZpPred q p a b = true ↔ (plCoord a.1 * plCoord b.1 + a.2.val) % p = b.2.val := by
  simp [plZpPred, Nat.mod_eq_of_lt b.2.isLt]

/-- Equivalence `x * y + x' ≡ y' [MOD p] ↔ (x * y + x' = y') ∨ (x * y + x' = y' + p)` when
`q ^ 2 ≤ p`. -/
theorem plZpPred_iff_or_add_p {q p : ℕ} (hq2 : q ^ 2 ≤ p) (a b : PLIdx q p) :
    plZpPred q p a b = true ↔
      plCoord a.1 * plCoord b.1 + a.2.val = b.2.val ∨
        plCoord a.1 * plCoord b.1 + a.2.val = b.2.val + p := by
  rw [plZpPred_eq_true_iff]
  have hx : plCoord a.1 ≤ q := plCoord_le a.1
  have hy : plCoord b.1 ≤ q := plCoord_le b.1
  have hxy : plCoord a.1 * plCoord b.1 ≤ p := by
    calc plCoord a.1 * plCoord b.1 ≤ q * q := Nat.mul_le_mul hx hy
      _ = q ^ 2 := by ring
      _ ≤ p := hq2
  have ha' : a.2.val < p := a.2.isLt
  have hb' : b.2.val < p := b.2.isLt
  have hsum : plCoord a.1 * plCoord b.1 + a.2.val < 2 * p := by omega
  constructor
  · intro hmod
    have hdiv := Nat.div_add_mod (plCoord a.1 * plCoord b.1 + a.2.val) p
    rw [hmod] at hdiv
    have hq_lt : (plCoord a.1 * plCoord b.1 + a.2.val) / p < 2 := by
      by_contra hge
      have hge2 : 2 ≤ (plCoord a.1 * plCoord b.1 + a.2.val) / p := by omega
      have hmul : p * 2 ≤ p * ((plCoord a.1 * plCoord b.1 + a.2.val) / p) :=
        Nat.mul_le_mul_left p hge2
      linarith
    obtain h0 | h1 : (plCoord a.1 * plCoord b.1 + a.2.val) / p = 0 ∨
        (plCoord a.1 * plCoord b.1 + a.2.val) / p = 1 := by
      generalize (plCoord a.1 * plCoord b.1 + a.2.val) / p = quot at hq_lt ⊢
      omega
    · left; rw [h0, mul_zero, zero_add] at hdiv; exact hdiv.symm
    · right; rw [h1, mul_one] at hdiv; omega
  · rintro (h0 | h1)
    · rw [h0]; exact Nat.mod_eq_of_lt hb'
    · rw [h1, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hb'

/-- Counterexample showing `q ^ 2 ≤ p` is sharp for `plZpPred_iff_or_add_p`: at `p = 5, q = 3`,
`3 * 3 + 4 = 13 ≡ 3 [MOD 5]` while `13 ≠ 3` and `13 ≠ 3 + 5 = 8`. -/
theorem plZp_sqrt_sharp_counterexample :
    plZpPred 3 5 (⟨2, by decide⟩, ⟨4, by decide⟩) (⟨2, by decide⟩, ⟨3, by decide⟩) = true ∧
    (3 * 3 + 4 ≠ 3 ∧ 3 * 3 + 4 ≠ 3 + 5) := by
  decide

/-- Signed integer coordinate `{-m, ..., m}` represented by `Fin (2 * m + 1)` via `i ↦ i - m`. -/
def signedCoord (m : ℕ) (i : Fin (2 * m + 1)) : ℤ :=
  (i.val : ℤ) - (m : ℤ)

/-- Every `signedCoord m i` satisfies `-(m : ℤ) ≤ signedCoord m i ∧ signedCoord m i ≤ m`. -/
theorem signedCoord_bounds (m : ℕ) (i : Fin (2 * m + 1)) :
    -(m : ℤ) ≤ signedCoord m i ∧ signedCoord m i ≤ (m : ℤ) := by
  dsimp only [signedCoord]
  have hi := i.isLt
  omega

/-- `signedCoord m` is injective on `Fin (2 * m + 1)`. -/
theorem signedCoord_injective (m : ℕ) : Function.Injective (signedCoord m) := by
  intro i j hij
  dsimp only [signedCoord] at hij
  exact Fin.ext (by omega)

/-- Encode an integer `z` with `-m ≤ z ≤ m` into `Fin (2 * m + 1)`. -/
def finOfSigned (m : ℕ) (z : ℤ) (hlo : -(m : ℤ) ≤ z) (hhi : z ≤ (m : ℤ)) : Fin (2 * m + 1) :=
  ⟨(z + (m : ℤ)).toNat, by omega⟩

/-- Decoding `finOfSigned` via `signedCoord` recovers `z` identically. -/
@[simp]
theorem signedCoord_finOfSigned (m : ℕ) (z : ℤ) (hlo : -(m : ℤ) ≤ z) (hhi : z ≤ (m : ℤ)) :
    signedCoord m (finOfSigned m z hlo hhi) = z := by
  dsimp only [signedCoord, finOfSigned]
  omega

/-- Domain `{-m, ..., m}^t` of one party in the Integer Inner Product function `IIP_t`. -/
abbrev IIPDom (t m : ℕ) : Type := Fin t → Fin (2 * m + 1)

/-- Integer Inner Product `IIP_t`: returns `true` iff `∑ i, x_i * y_i = 0` over `{-m, ..., m}^t`. -/
def iipPred (t m : ℕ) (x y : IIPDom t m) : Bool :=
  decide ((∑ i : Fin t, signedCoord m (x i) * signedCoord m (y i)) = 0)

/-- Embedding of `PLIdx q p` into Alice's `IIP_3 m` domain via `(x, x') ↦ (x, x', -1)`. -/
def plToIIP3Alice {q p m : ℕ} (hq : q ≤ m) (hp : p ≤ m) (a : PLIdx q p) : IIPDom 3 m :=
  let hx : -(m : ℤ) ≤ (plCoord a.1 : ℤ) ∧ (plCoord a.1 : ℤ) ≤ m :=
    ⟨by omega, by have := plCoord_le a.1; omega⟩
  let hx' : -(m : ℤ) ≤ (a.2.val : ℤ) ∧ (a.2.val : ℤ) ≤ m :=
    ⟨by omega, by have := a.2.isLt; omega⟩
  let hm1 : -(m : ℤ) ≤ (-1 : ℤ) ∧ (-1 : ℤ) ≤ m :=
    ⟨by have := one_le_plCoord a.1; omega, by omega⟩
  fun
  | ⟨0, _⟩ => finOfSigned m (plCoord a.1) hx.1 hx.2
  | ⟨1, _⟩ => finOfSigned m a.2.val hx'.1 hx'.2
  | ⟨2, _⟩ => finOfSigned m (-1) hm1.1 hm1.2

/-- Embedding of `PLIdx q p` into Bob's `IIP_3 m` domain via `(y, y') ↦ (y, 1, y')`. -/
def plToIIP3Bob {q p m : ℕ} (hq : q ≤ m) (hp : p ≤ m) (b : PLIdx q p) : IIPDom 3 m :=
  let hy : -(m : ℤ) ≤ (plCoord b.1 : ℤ) ∧ (plCoord b.1 : ℤ) ≤ m :=
    ⟨by omega, by have := plCoord_le b.1; omega⟩
  let h1 : -(m : ℤ) ≤ (1 : ℤ) ∧ (1 : ℤ) ≤ m :=
    ⟨by omega, by have := one_le_plCoord b.1; omega⟩
  let hy' : -(m : ℤ) ≤ (b.2.val : ℤ) ∧ (b.2.val : ℤ) ≤ m :=
    ⟨by omega, by have := b.2.isLt; omega⟩
  fun
  | ⟨0, _⟩ => finOfSigned m (plCoord b.1) hy.1 hy.2
  | ⟨1, _⟩ => finOfSigned m 1 h1.1 h1.2
  | ⟨2, _⟩ => finOfSigned m b.2.val hy'.1 hy'.2

/-- `plToIIP3Alice` is injective. -/
theorem plToIIP3Alice_injective {q p m : ℕ} (hq : q ≤ m) (hp : p ≤ m) :
    Function.Injective (plToIIP3Alice hq hp) := by
  intro a₁ a₂ h
  have h0 := congrArg (fun f => signedCoord m (f ⟨0, by decide⟩)) h
  have h1 := congrArg (fun f => signedCoord m (f ⟨1, by decide⟩)) h
  simp only [plToIIP3Alice, signedCoord_finOfSigned] at h0 h1
  have hfst : a₁.1 = a₂.1 := plCoord_injective q (by omega)
  have hsnd : a₁.2 = a₂.2 := Fin.ext (by omega)
  exact Prod.ext hfst hsnd

/-- `plToIIP3Bob` is injective. -/
theorem plToIIP3Bob_injective {q p m : ℕ} (hq : q ≤ m) (hp : p ≤ m) :
    Function.Injective (plToIIP3Bob hq hp) := by
  intro b₁ b₂ h
  have h0 := congrArg (fun f => signedCoord m (f ⟨0, by decide⟩)) h
  have h2 := congrArg (fun f => signedCoord m (f ⟨2, by decide⟩)) h
  simp only [plToIIP3Bob, signedCoord_finOfSigned] at h0 h2
  have hfst : b₁.1 = b₂.1 := plCoord_injective q (by omega)
  have hsnd : b₁.2 = b₂.2 := Fin.ext (by omega)
  exact Prod.ext hfst hsnd

/-- `PL q p` is an exact submatrix of `IIP_3 m` whenever `q ≤ m` and `p ≤ m`. -/
theorem pl_embed_iip3 {q p m : ℕ} (hq : q ≤ m) (hp : p ≤ m) (a b : PLIdx q p) :
    iipPred 3 m (plToIIP3Alice hq hp a) (plToIIP3Bob hq hp b) = plPred q p a b := by
  dsimp only [iipPred, plPred]
  rw [Fin.sum_univ_three]
  simp only [plToIIP3Alice, plToIIP3Bob, signedCoord_finOfSigned]
  have heq : ((plCoord a.1 : ℤ) * (plCoord b.1 : ℤ) + (a.2.val : ℤ) * 1 +
      (-1) * (b.2.val : ℤ) = 0) ↔
      plCoord a.1 * plCoord b.1 + a.2.val = b.2.val := by
    have hmul : (plCoord a.1 : ℤ) * (plCoord b.1 : ℤ) = ((plCoord a.1 * plCoord b.1 : ℕ) : ℤ) := by
      push_cast; ring
    omega
  exact decide_eq_decide.mpr heq

/-- Zero-padding embedding from `IIP_3 m` into `IIP_t m` for all `t ≥ 3`. -/
def iip3ToIIP {t m : ℕ} (_ht : 3 ≤ t) (x : IIPDom 3 m) : IIPDom t m :=
  fun i => if hi : i.val < 3 then x ⟨i.val, hi⟩ else finOfSigned m 0 (by omega) (by omega)

/-- `iip3ToIIP` is injective for all `t ≥ 3`. -/
theorem iip3ToIIP_injective {t m : ℕ} (ht : 3 ≤ t) :
    Function.Injective (iip3ToIIP (m := m) ht) := by
  intro x₁ x₂ h
  ext ⟨i, hi⟩
  have h' := congrFun h ⟨i, Nat.lt_of_lt_of_le hi ht⟩
  simp only [iip3ToIIP, hi, ↓reduceDIte] at h'
  exact Fin.val_eq_of_eq h'

/-- `IIP_3 m` embeds as an exact submatrix of `IIP_t m` for every `t ≥ 3`. -/
theorem iip3_embed_iip_ge3 {t m : ℕ} (ht : 3 ≤ t) (x y : IIPDom 3 m) :
    iipPred t m (iip3ToIIP ht x) (iip3ToIIP ht y) = iipPred 3 m x y := by
  dsimp only [iipPred]
  have hsum : (∑ i : Fin t, signedCoord m (iip3ToIIP ht x i) * signedCoord m (iip3ToIIP ht y i)) =
      ∑ i : Fin 3, signedCoord m (x i) * signedCoord m (y i) := by
    have hsplit : (∑ i : Fin t, signedCoord m (iip3ToIIP ht x i) *
          signedCoord m (iip3ToIIP ht y i)) =
        ∑ i : Fin t, if i.val < 3 then
          signedCoord m (iip3ToIIP ht x i) * signedCoord m (iip3ToIIP ht y i) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val < 3
      · simp [hi]
      · simp [iip3ToIIP, hi]
    rw [hsplit, ← Finset.sum_filter]
    refine Finset.sum_bij (fun (i : Fin t) hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ heq => Fin.ext (congrArg (@Fin.val 3) heq))
      (fun j _ => ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt ht⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun i hi => by
        have hi3 : i.val < 3 := (Finset.mem_filter.mp hi).2
        simp [iip3ToIIP, hi3])
  rw [hsum]

/-! ## Section 2: Private-Coin & Public-Coin Communication Protocols -/

/-- Private-coin two-party communication protocol tree where Alice holds private random seed
`rA : Fin RA` and Bob holds private random seed `rB : Fin RB`. -/
inductive PrivCommTree (RA RB : ℕ) (X Y α : Type) : Type
  | leaf (out : α) : PrivCommTree RA RB X Y α
  | alice (f : Fin RA → X → Bool) (onFalse onTrue : PrivCommTree RA RB X Y α) :
      PrivCommTree RA RB X Y α
  | bob (g : Fin RB → Y → Bool) (onFalse onTrue : PrivCommTree RA RB X Y α) :
      PrivCommTree RA RB X Y α

/-- Evaluate a private-coin protocol tree on seeds `(rA, rB)` and inputs `(x, y)`. -/
def PrivCommTree.eval {RA RB : ℕ} {X Y α : Type} :
    PrivCommTree RA RB X Y α → Fin RA → Fin RB → X → Y → α
  | .leaf out, _, _, _, _ => out
  | .alice f l r, rA, rB, x, y =>
      if f rA x then r.eval rA rB x y else l.eval rA rB x y
  | .bob g l r, rA, rB, x, y =>
      if g rB y then r.eval rA rB x y else l.eval rA rB x y

/-- Worst-case number of communicated bits in a `PrivCommTree`. -/
def PrivCommTree.ccCost {RA RB : ℕ} {X Y α : Type} : PrivCommTree RA RB X Y α → ℕ
  | .leaf _ => 0
  | .alice _ l r => max l.ccCost r.ccCost + 1
  | .bob _ l r => max l.ccCost r.ccCost + 1

/-- Specialize a private-coin protocol tree to a deterministic protocol at fixed seeds `(rA, rB)`. -/
def PrivCommTree.toDetComm {RA RB : ℕ} {X Y α : Type}
    (rA : Fin RA) (rB : Fin RB) : PrivCommTree RA RB X Y α → DetCommProtocol X Y α
  | .leaf out => .leaf out
  | .alice f l r => .alice (f rA) (l.toDetComm rA rB) (r.toDetComm rA rB)
  | .bob g l r => .bob (g rB) (l.toDetComm rA rB) (r.toDetComm rA rB)

/-- `toDetComm` agrees pointwise with `PrivCommTree.eval`. -/
theorem PrivCommTree.toDetComm_eval {RA RB : ℕ} {X Y α : Type}
    (rA : Fin RA) (rB : Fin RB) :
    ∀ (t : PrivCommTree RA RB X Y α) (x : X) (y : Y),
      (t.toDetComm rA rB).eval x y = t.eval rA rB x y
  | .leaf _, _, _ => rfl
  | .alice f l r, x, y => by
      dsimp only [PrivCommTree.toDetComm, DetCommProtocol.eval, PrivCommTree.eval]
      cases f rA x <;> simp [PrivCommTree.toDetComm_eval]
  | .bob g l r, x, y => by
      dsimp only [PrivCommTree.toDetComm, DetCommProtocol.eval, PrivCommTree.eval]
      cases g rB y <;> simp [PrivCommTree.toDetComm_eval]

/-- `toDetComm` has cost at most `t.ccCost`. -/
theorem PrivCommTree.toDetComm_ccCost_le {RA RB : ℕ} {X Y α : Type}
    (rA : Fin RA) (rB : Fin RB) :
    ∀ (t : PrivCommTree RA RB X Y α), (t.toDetComm rA rB).ccCost ≤ t.ccCost
  | .leaf _ => Nat.le_refl 0
  | .alice _ l r => by
      dsimp only [PrivCommTree.toDetComm, DetCommProtocol.ccCost, PrivCommTree.ccCost]
      exact Nat.succ_le_succ (max_le
        (Nat.le_trans (toDetComm_ccCost_le rA rB l) (le_max_left _ _))
        (Nat.le_trans (toDetComm_ccCost_le rA rB r) (le_max_right _ _)))
  | .bob _ l r => by
      dsimp only [PrivCommTree.toDetComm, DetCommProtocol.ccCost, PrivCommTree.ccCost]
      exact Nat.succ_le_succ (max_le
        (Nat.le_trans (toDetComm_ccCost_le rA rB l) (le_max_left _ _))
        (Nat.le_trans (toDetComm_ccCost_le rA rB r) (le_max_right _ _)))

/-- Private-coin two-party randomized protocol with uniform independent seeds `Fin RA` and `Fin RB`. -/
structure PrivRandProtocol (X Y α : Type) where
  -- Size of Alice's private random space (`0 < RA`).
  RA : ℕ
  -- Size of Bob's private random space (`0 < RB`).
  RB : ℕ
  -- Witness that Alice's random space is nonempty.
  hRA : 0 < RA
  -- Witness that Bob's random space is nonempty.
  hRB : 0 < RB
  -- Protocol tree executed on `(rA, rB)`.
  tree : PrivCommTree RA RB X Y α

/-- Compile a `PrivRandProtocol` into an equivalent `PubRandProtocol` over `Fin (RA * RB)`. -/
def PrivRandProtocol.toPubRandProtocol {X Y α : Type} (π : PrivRandProtocol X Y α) :
    PubRandProtocol X Y α where
  R := π.RA * π.RB
  hR := Nat.mul_pos π.hRA π.hRB
  prot r :=
    let p := finProdFinEquiv.symm r
    π.tree.toDetComm p.1 p.2
  cost := π.tree.ccCost
  cost_le _ := π.tree.toDetComm_ccCost_le _ _

/-- Private-coin `R^{10}` complexity bound: zero error on `1`-inputs, false-positive error `≤ 1/3`
on `0`-inputs, using worst-case communication at most `c`. -/
def HasPrivCoRPCost {X Y : Type} (f : X → Y → Bool) (c : ℕ) : Prop :=
  ∃ π : PrivRandProtocol X Y Bool,
    π.tree.ccCost ≤ c ∧
    (∀ x y, f x y = true → ∀ rA rB, π.tree.eval rA rB x y = true) ∧
    (∀ x y, f x y = false →
      3 * countFin (fun r : Fin (π.RA * π.RB) =>
        let p := finProdFinEquiv.symm r
        π.tree.eval p.1 p.2 x y) ≤ π.RA * π.RB)

/-- Any private-coin `R^{10}` bound yields the same public-coin `R^{10}` (`HasCoRPCost`) bound. -/
theorem hasPrivCoRPCost_to_hasCoRPCost {X Y : Type} {f : X → Y → Bool} {c : ℕ}
    (h : HasPrivCoRPCost f c) : HasCoRPCost f c := by
  obtain ⟨π, hcost, htrue, hfalse⟩ := h
  refine ⟨π.toPubRandProtocol, hcost, ?_, ?_⟩
  · intro x y hf r
    dsimp only [PrivRandProtocol.toPubRandProtocol]
    rw [PrivCommTree.toDetComm_eval]
    exact htrue x y hf _ _
  · intro x y hf
    dsimp only [PrivRandProtocol.toPubRandProtocol]
    have heq : (fun r => (π.tree.toDetComm (finProdFinEquiv.symm r).1
        (finProdFinEquiv.symm r).2).eval x y) =
        fun r => π.tree.eval (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 x y := by
      funext r
      exact PrivCommTree.toDetComm_eval _ _ π.tree x y
    rw [heq]
    exact hfalse x y hf

/-- Private-coin `R^{10}` implies public-coin two-sided error `R` (`HasBPPCost`) at the same cost. -/
theorem hasPrivCoRPCost_to_hasBPPCost {X Y : Type} {f : X → Y → Bool} {c : ℕ}
    (h : HasPrivCoRPCost f c) : HasBPPCost f c :=
  hasCoRP_to_hasBPP (hasPrivCoRPCost_to_hasCoRPCost h)

/-- Alice transmits a `b`-bit integer `idxOf rA x : Fin (2 ^ b)` in a private-coin protocol tree. -/
def privSendFinAlice {RA RB : ℕ} {X Y α : Type} :
    (b : ℕ) → (Fin RA → X → Fin (2 ^ b)) →
      (Fin (2 ^ b) → PrivCommTree RA RB X Y α) → PrivCommTree RA RB X Y α
  | 0, _, cont => cont ⟨0, by decide⟩
  | b + 1, idxOf, cont =>
      .alice (fun rA x => decide (2 ^ b ≤ (idxOf rA x).val))
        (privSendFinAlice b
          (fun rA x => ⟨if (idxOf rA x).val < 2 ^ b then (idxOf rA x).val else 0, by
            split_ifs with h
            · exact h
            · exact Nat.one_le_two_pow⟩)
          (fun lo => cont ⟨lo.val, Nat.lt_of_lt_of_le lo.isLt
            (Nat.pow_le_pow_right (by decide) (Nat.le_succ b))⟩))
        (privSendFinAlice b
          (fun rA x => ⟨if 2 ^ b ≤ (idxOf rA x).val then (idxOf rA x).val - 2 ^ b else 0, by
            split_ifs with h
            · have hlt := (idxOf rA x).isLt
              have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
              omega
            · exact Nat.one_le_two_pow⟩)
          (fun lo => cont ⟨2 ^ b + lo.val, by
            have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
            have := lo.isLt; omega⟩))

/-- Exact evaluation semantics of `privSendFinAlice`. -/
theorem privSendFinAlice_eval {RA RB : ℕ} {X Y α : Type} :
    ∀ (b : ℕ) (idxOf : Fin RA → X → Fin (2 ^ b))
      (cont : Fin (2 ^ b) → PrivCommTree RA RB X Y α)
      (rA : Fin RA) (rB : Fin RB) (x : X) (y : Y),
      (privSendFinAlice b idxOf cont).eval rA rB x y = (cont (idxOf rA x)).eval rA rB x y
  | 0, idxOf, cont, rA, rB, x, y => by
      have h0 : idxOf rA x = ⟨0, by decide⟩ := Fin.ext (by have := (idxOf rA x).isLt; omega)
      rw [h0]; rfl
  | b + 1, idxOf, cont, rA, rB, x, y => by
      dsimp only [privSendFinAlice, PrivCommTree.eval]
      by_cases hge : 2 ^ b ≤ (idxOf rA x).val
      · simp only [hge, decide_true, ↓reduceIte]
        rw [privSendFinAlice_eval b]
        have heq : (⟨2 ^ b + (if 2 ^ b ≤ (idxOf rA x).val then (idxOf rA x).val - 2 ^ b else 0),
            by have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
               have := (idxOf rA x).isLt
               split_ifs
               omega⟩ : Fin (2 ^ (b + 1))) = idxOf rA x := by
          apply Fin.ext; simp only [hge, ↓reduceIte]; omega
        rw [heq]
      · have hlt : (idxOf rA x).val < 2 ^ b := by omega
        simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [privSendFinAlice_eval b]
        have heq : (⟨if (idxOf rA x).val < 2 ^ b then (idxOf rA x).val else 0,
            by have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
               have hp : 0 < 2 ^ b := Nat.one_le_two_pow
               split_ifs
               omega⟩ : Fin (2 ^ (b + 1))) = idxOf rA x := by
          apply Fin.ext; simp [hlt]
        rw [heq]

/-- Communication cost upper bound for `privSendFinAlice`. -/
theorem privSendFinAlice_ccCost_le {RA RB : ℕ} {X Y α : Type} (k : ℕ) :
    ∀ (b : ℕ) (idxOf : Fin RA → X → Fin (2 ^ b))
      (cont : Fin (2 ^ b) → PrivCommTree RA RB X Y α),
      (∀ v, (cont v).ccCost ≤ k) → (privSendFinAlice b idxOf cont).ccCost ≤ b + k
  | 0, _, cont, hk => by simpa [privSendFinAlice] using hk ⟨0, by decide⟩
  | b + 1, idxOf, cont, hk => by
      dsimp only [privSendFinAlice, PrivCommTree.ccCost]
      have hle : max
          (privSendFinAlice b (fun rA x =>
              ⟨if (idxOf rA x).val < 2 ^ b then (idxOf rA x).val else 0, by
                split_ifs with h; exact h; exact Nat.one_le_two_pow⟩)
            (fun lo => cont ⟨lo.val, Nat.lt_of_lt_of_le lo.isLt
              (Nat.pow_le_pow_right (by decide) (Nat.le_succ b))⟩)).ccCost
          (privSendFinAlice b (fun rA x =>
              ⟨if 2 ^ b ≤ (idxOf rA x).val then (idxOf rA x).val - 2 ^ b else 0, by
                split_ifs with h
                · have hlt := (idxOf rA x).isLt
                  have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
                  omega
                · exact Nat.one_le_two_pow⟩)
            (fun lo => cont ⟨2 ^ b + lo.val, by
              have h2 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ, Nat.mul_two]
              have := lo.isLt; omega⟩)).ccCost ≤ b + k :=
        max_le
          (privSendFinAlice_ccCost_le k b _ _ (fun lo => hk _))
          (privSendFinAlice_ccCost_le k b _ _ (fun lo => hk _))
      omega

/-! ## Section 3: Explicit CRT Prime Pool & `O(log log p)` Protocols (`Proposition 12`, `Remark 13`) -/

/-- Upper cutoff `M = 8 * (6 * L)^2` guaranteeing at least `6 * L` primes in `primesUpTo M`
via Chebyshev's lower bound (`chebyshev_primeCounting_lower`). -/
def crtPrimeCutoff (L : ℕ) : ℕ :=
  8 * (6 * L) ^ 2

/-- For every `L ≥ 1`, `primesUpTo (crtPrimeCutoff L)` contains at least `6 * L` primes. -/
theorem six_mul_le_primeCounting_crtPrimeCutoff {L : ℕ} (hL : 1 ≤ L) :
    6 * L ≤ primeCounting (crtPrimeCutoff L) := by
  let K := 6 * L
  have hK : 6 ≤ K := by dsimp only [K]; omega
  let M := crtPrimeCutoff L
  have hM_eq : M = 8 * K ^ 2 := rfl
  have hM2 : 2 ≤ M := by
    rw [hM_eq]
    have : 36 ≤ K ^ 2 := by nlinarith
    omega
  have hcheb := chebyshev_primeCounting_lower (M := M) hM2
  have hlogK : Nat.log 2 K < K := Nat.log_lt_self 2 (by omega)
  have hpowK : K < 2 ^ (Nat.log 2 K + 1) := Nat.lt_pow_succ_log_self (by decide) K
  have hM_lt : M < 2 ^ (2 * Nat.log 2 K + 5) := by
    rw [hM_eq]
    calc 8 * K ^ 2
        < 8 * (2 ^ (Nat.log 2 K + 1)) ^ 2 := by
          have hsq : K ^ 2 < (2 ^ (Nat.log 2 K + 1)) ^ 2 := by nlinarith
          omega
      _ = 2 ^ 3 * 2 ^ (2 * (Nat.log 2 K + 1)) := by rw [← pow_mul, mul_comm 2]; norm_num
      _ = 2 ^ (2 * Nat.log 2 K + 5) := by rw [← pow_add]; congr 1; omega
  have hlogM_lt : Nat.log 2 M < 2 * Nat.log 2 K + 5 := by
    by_contra hge
    have hge' : 2 * Nat.log 2 K + 5 ≤ Nat.log 2 M := by omega
    have hpow := Nat.le_trans (Nat.pow_le_pow_right (by decide) hge')
      (Nat.pow_log_le_self 2 (by omega : M ≠ 0))
    omega
  have hlogM_le : Nat.log 2 M + 1 ≤ 4 * K := by omega
  have hM_div : M / 2 = 4 * K ^ 2 := by
    rw [hM_eq, show 8 * K ^ 2 = 2 * (4 * K ^ 2) by ring, Nat.mul_div_right _ (by decide)]
  have hmul : K * (4 * K) ≤ primeCounting M * (4 * K) := by
    calc K * (4 * K) = 4 * K ^ 2 := by ring
      _ = M / 2 := hM_div.symm
      _ ≤ primeCounting M * (Nat.log 2 M + 1) := hcheb
      _ ≤ primeCounting M * (4 * K) := Nat.mul_le_mul_left _ hlogM_le
  have h4K : 0 < 4 * K := by omega
  exact Nat.le_of_mul_le_mul_right hmul h4K

/-- Bit-width `Nat.log 2 (crtPrimeCutoff L) + 1`, strictly bounding every prime `r ≤ crtPrimeCutoff L`. -/
def crtPrimeBits (L : ℕ) : ℕ :=
  Nat.log 2 (crtPrimeCutoff L) + 1

/-- Every `r ∈ primesUpTo (crtPrimeCutoff L)` satisfies `2 ≤ r < 2 ^ crtPrimeBits L`. -/
theorem lt_two_pow_crtPrimeBits {L r : ℕ} (hr : r ∈ primesUpTo (crtPrimeCutoff L)) :
    2 ≤ r ∧ r < 2 ^ crtPrimeBits L := by
  have hr' := mem_primesUpTo.mp hr
  refine ⟨hr'.2.two_le, ?_⟩
  exact Nat.lt_of_le_of_lt hr'.1 (Nat.lt_pow_succ_log_self (by decide) _)

/-- Upper bound `crtPrimeBits L ≤ 2 * Nat.log 2 L + 11` for all `L ≥ 1`. -/
theorem crtPrimeBits_le {L : ℕ} (hL : 1 ≤ L) :
    crtPrimeBits L ≤ 2 * Nat.log 2 L + 11 := by
  dsimp only [crtPrimeBits, crtPrimeCutoff]
  have hL_lt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hcut_lt : 8 * (6 * L) ^ 2 < 2 ^ (2 * Nat.log 2 L + 11) := by
    calc 8 * (6 * L) ^ 2 = 288 * L ^ 2 := by ring
      _ < 512 * (2 ^ (Nat.log 2 L + 1)) ^ 2 := by nlinarith
      _ = 2 ^ 9 * 2 ^ (2 * (Nat.log 2 L + 1)) := by rw [← pow_mul, mul_comm 2]; norm_num
      _ = 2 ^ (2 * Nat.log 2 L + 11) := by rw [← pow_add]; congr 1; omega
  by_contra hgt
  have hge : 2 * Nat.log 2 L + 11 ≤ Nat.log 2 (8 * (6 * L) ^ 2) := by omega
  have hpow := Nat.le_trans (Nat.pow_le_pow_right (by decide) hge)
    (Nat.pow_log_le_self 2 (by nlinarith : 8 * (6 * L) ^ 2 ≠ 0))
  omega

/-- Auxiliary CRT protocol for any integer-bounded equality test `fnA x y == fnB x y` where
`0 ≤ lhsVal` and `0 ≤ rhsVal` are both `< 2 ^ L` and `lhsVal` decomposes as
`∑_i a_i(x) * b_i(y)` or `x * y + x'` mod `r`. Here we package the general CRT equality checker
over two residue vectors sent by Alice (`PL` and `PLZp` instantiate it directly). -/
private theorem countFin_bad_crt_le {R K : ℕ} (_hR : 0 < R)
    (primes : Fin R → ℕ) (hinj : Function.Injective primes)
    (_hmem : ∀ i, (primes i).Prime)
    (bad : Fin R → Bool)
    (badSet : Finset ℕ) (hbad_sub : ∀ i, bad i = true → primes i ∈ badSet)
    (hcard : badSet.card ≤ K) :
    countFin bad ≤ K := by
  dsimp only [countFin]
  have himg : ((Finset.univ.filter fun i : Fin R => bad i = true).image primes).card =
      (Finset.univ.filter fun i : Fin R => bad i = true).card :=
    Finset.card_image_of_injective _ hinj
  rw [← himg]
  refine le_trans (Finset.card_le_card ?_) hcard
  intro p hp
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
  exact hbad_sub i (Finset.mem_filter.mp hi).2

/-- Alice sends a `k`-tuple of `b`-bit residues in sequence before invoking continuation `cont`. -/
private def privSendPrefix {RA RB : ℕ} {X Y α : Type} (b : ℕ) :
    (k : ℕ) → (Fin RA → X → Fin k → Fin (2 ^ b)) →
      ((Fin k → Fin (2 ^ b)) → PrivCommTree RA RB X Y α) →
      PrivCommTree RA RB X Y α
  | 0, _, cont => cont Fin.elim0
  | k + 1, coords, cont =>
      privSendFinAlice b (fun rA x => coords rA x ⟨k, Nat.lt_succ_self k⟩) fun vk =>
        privSendPrefix b k (fun rA x i => coords rA x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          fun vhead => cont (Fin.snoc vhead vk)

private theorem privSendPrefix_eval {RA RB : ℕ} {X Y α : Type} (b : ℕ) :
    ∀ (k : ℕ) (coords : Fin RA → X → Fin k → Fin (2 ^ b))
      (cont : (Fin k → Fin (2 ^ b)) → PrivCommTree RA RB X Y α)
      (rA : Fin RA) (rB : Fin RB) (x : X) (y : Y),
      (privSendPrefix b k coords cont).eval rA rB x y = (cont (coords rA x)).eval rA rB x y
  | 0, coords, cont, rA, rB, x, y => by
      have heq : (Fin.elim0 : Fin 0 → Fin (2 ^ b)) = coords rA x := by
        funext i; exact Fin.elim0 i
      simp [privSendPrefix, heq]
  | k + 1, coords, cont, rA, rB, x, y => by
      dsimp only [privSendPrefix]
      rw [privSendFinAlice_eval, privSendPrefix_eval b k]
      congr 2
      ext i
      by_cases hi : i.val < k
      · have hcast : i = Fin.castSucc ⟨i.val, hi⟩ := Fin.ext rfl
        rw [hcast, Fin.snoc_castSucc]
        exact congrArg (fun j => (coords rA x j).val) (Fin.ext rfl)
      · have hik : i = Fin.last k := Fin.ext (by
          rw [Fin.val_last]
          have := i.isLt
          omega)
        rw [hik, Fin.snoc_last]
        exact congrArg (fun j => (coords rA x j).val) (Fin.ext rfl)

private theorem privSendPrefix_ccCost_le {RA RB : ℕ} {X Y α : Type} (b : ℕ) :
    ∀ (k c0 : ℕ) (coords : Fin RA → X → Fin k → Fin (2 ^ b))
      (cont : (Fin k → Fin (2 ^ b)) → PrivCommTree RA RB X Y α),
      (∀ v, (cont v).ccCost ≤ c0) → (privSendPrefix b k coords cont).ccCost ≤ k * b + c0
  | 0, c0, _, cont, hc => by simpa [privSendPrefix] using hc _
  | k + 1, c0, coords, cont, hc => by
      dsimp only [privSendPrefix]
      have hstep := privSendFinAlice_ccCost_le (k * b + c0) b
        (fun rA x => coords rA x ⟨k, Nat.lt_succ_self k⟩)
        (fun vk => privSendPrefix b k (fun rA x i => coords rA x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          fun vhead => cont (Fin.snoc vhead vk))
        (fun vk => privSendPrefix_ccCost_le b k c0
          (fun rA x i => coords rA x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun vhead => cont (Fin.snoc vhead vk))
          (fun vhead => hc (Fin.snoc vhead vk)))
      have hmul : b + (k * b + c0) = (k + 1) * b + c0 := by ring
      omega

/-- Generic CRT private-coin protocol tree: Alice samples `rA : Fin R`, transmits prime
`primeAt rA` and `k` `b`-bit residues `aliceMods rA x`, and Bob runs `bobCheck`. -/
private def crtModTree {R b k : ℕ} {X Y : Type}
    (primeAt : Fin R → ℕ) (hprime_lt : ∀ i, primeAt i < 2 ^ b)
    (aliceMods : Fin R → X → Fin k → Fin (2 ^ b))
    (bobCheck : ℕ → (Fin k → ℕ) → Y → Bool) :
    PrivCommTree R 1 X Y Bool :=
  privSendFinAlice b (fun rA _ => ⟨primeAt rA, hprime_lt rA⟩) fun r =>
    privSendPrefix b k aliceMods fun mods =>
      .bob (fun _ y => bobCheck r.val (fun i => (mods i).val) y) (.leaf false) (.leaf true)

private theorem crtModTree_eval {R b k : ℕ} {X Y : Type}
    (primeAt : Fin R → ℕ) (hprime_lt : ∀ i, primeAt i < 2 ^ b)
    (aliceMods : Fin R → X → Fin k → Fin (2 ^ b))
    (bobCheck : ℕ → (Fin k → ℕ) → Y → Bool)
    (rA : Fin R) (rB : Fin 1) (x : X) (y : Y) :
    (crtModTree primeAt hprime_lt aliceMods bobCheck).eval rA rB x y =
      bobCheck (primeAt rA) (fun i => (aliceMods rA x i).val) y := by
  dsimp only [crtModTree]
  rw [privSendFinAlice_eval, privSendPrefix_eval]
  dsimp only [PrivCommTree.eval]
  by_cases h : bobCheck (primeAt rA) (fun i => (aliceMods rA x i).val) y = true <;> simp [h]

private theorem crtModTree_ccCost_le {R b k : ℕ} {X Y : Type}
    (primeAt : Fin R → ℕ) (hprime_lt : ∀ i, primeAt i < 2 ^ b)
    (aliceMods : Fin R → X → Fin k → Fin (2 ^ b))
    (bobCheck : ℕ → (Fin k → ℕ) → Y → Bool) :
    (crtModTree primeAt hprime_lt aliceMods bobCheck).ccCost ≤ (k + 1) * b + 1 := by
  dsimp only [crtModTree]
  refine Nat.le_trans (privSendFinAlice_ccCost_le (k * b + 1) b _ _ fun _ =>
    privSendPrefix_ccCost_le b k 1 _ _ fun _ => by simp [PrivCommTree.ccCost]) ?_
  have : b + (k * b + 1) = (k + 1) * b + 1 := by ring
  omega

/-- **Proposition 12 (Part 1, `PL` over all `1 ≤ q ≤ p`) + Fix `[CHHS23-E1]`:**
Using the enlarged prime pool of `6 * (⌊log₂(p² + p)⌋ + 1)` primes (`L = Nat.log 2 (p^2 + p) + 1`),
`PL q p` has a private-coin (hence also public-coin) `R^{10}` protocol of cost at most
`3 * crtPrimeBits (Nat.log 2 (p ^ 2 + p) + 1) + 1 ≤ 6 * Nat.log 2 (Nat.log 2 (p ^ 2 + p) + 1) + 34`
bits (`O(log log p)`). -/
theorem pl_hasPrivCoRPCost {q p : ℕ} (hq1 : 1 ≤ q) (hqp : q ≤ p) :
    let L := Nat.log 2 (p ^ 2 + p) + 1
    HasPrivCoRPCost (plPred q p) (3 * crtPrimeBits L + 1) := by
  classical
  intro L
  let P := primesUpTo (crtPrimeCutoff L)
  have hP_card : 6 * L ≤ P.card := six_mul_le_primeCounting_crtPrimeCutoff (by omega : 1 ≤ L)
  have hP_pos : 0 < P.card := by omega
  let e : Fin P.card ≃ { r : ℕ // r ∈ P } := (P.equivFinOfCardEq rfl).symm
  let primeAt : Fin P.card → ℕ := fun i => (e i).1
  have hprime_inj : Function.Injective primeAt := fun i j h =>
    e.injective (Subtype.ext h)
  have hprime_mem : ∀ i, primeAt i ∈ P := fun i => (e i).2
  have hprime_prime : ∀ i, (primeAt i).Prime := fun i => (mem_primesUpTo.mp (hprime_mem i)).2
  let b := crtPrimeBits L
  have hprime_lt : ∀ i, primeAt i < 2 ^ b := fun i =>
    (lt_two_pow_crtPrimeBits (hprime_mem i)).2
  have hmod_lt : ∀ (v : ℕ) (i : Fin P.card), v % primeAt i < 2 ^ b := fun v i =>
    lt_trans (Nat.mod_lt v (hprime_prime i).pos) (hprime_lt i)
  let aliceMods : Fin P.card → PLIdx q p → Fin 2 → Fin (2 ^ b) := fun rA a i =>
    match i with
    | ⟨0, _⟩ => ⟨plCoord a.1 % primeAt rA, hmod_lt _ rA⟩
    | ⟨1, _⟩ => ⟨a.2.val % primeAt rA, hmod_lt _ rA⟩
  let bobCheck : ℕ → (Fin 2 → ℕ) → PLIdx q p → Bool := fun r mods y =>
    decide ((mods ⟨0, by decide⟩ * (plCoord y.1 % r) + mods ⟨1, by decide⟩) % r = y.2.val % r)
  let tree : PrivCommTree P.card 1 (PLIdx q p) (PLIdx q p) Bool :=
    crtModTree primeAt hprime_lt aliceMods bobCheck
  refine ⟨⟨P.card, 1, hP_pos, by decide, tree⟩, ?_, ?_, ?_⟩
  · simpa [show (2 + 1) * b + 1 = 3 * b + 1 by ring] using
      crtModTree_ccCost_le primeAt hprime_lt aliceMods bobCheck
  · intro a y hy rA rB
    rw [plPred_eq_true_iff] at hy
    change (crtModTree primeAt hprime_lt aliceMods bobCheck).eval rA rB a y = true
    rw [crtModTree_eval]
    dsimp only [bobCheck, aliceMods]
    have h1 : (plCoord a.1 % primeAt rA) * (plCoord y.1 % primeAt rA) ≡
        plCoord a.1 * plCoord y.1 [MOD primeAt rA] :=
      (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
    have h2 := h1.add (Nat.mod_modEq a.2.val (primeAt rA))
    rw [Nat.ModEq] at h2
    simp [h2, hy]
  · intro a y hf
    have hne : plCoord a.1 * plCoord y.1 + a.2.val ≠ y.2.val := by
      intro heq
      have ht : plPred q p a y = true := (plPred_eq_true_iff q p a y).mpr heq
      rw [ht] at hf; cases hf
    let D := absDiff (plCoord a.1 * plCoord y.1 + a.2.val) y.2.val
    have hD_pos : 0 < D := (absDiff_pos_iff _ _).mpr hne
    have hD_lt : D < 2 ^ L := by
      have hx : plCoord a.1 ≤ p := le_trans (plCoord_le a.1) hqp
      have hy : plCoord y.1 ≤ p := le_trans (plCoord_le y.1) hqp
      have ha' : a.2.val < p := a.2.isLt
      have hy' : y.2.val < p := y.2.isLt
      have hxy : plCoord a.1 * plCoord y.1 ≤ p ^ 2 := by
        calc plCoord a.1 * plCoord y.1 ≤ p * p := Nat.mul_le_mul hx hy
          _ = p ^ 2 := by ring
      have h1 : plCoord a.1 * plCoord y.1 + a.2.val < p ^ 2 + p := by omega
      have hp_pos : 1 ≤ p := le_trans hq1 hqp
      have h2 : y.2.val < p ^ 2 + p := by nlinarith
      exact lt_trans (absDiff_lt_of_lt h1 h2) (Nat.lt_pow_succ_log_self (by decide) _)
    have homega : omegaPrimeCount D < L := by
      have hclog : L * Nat.clog 2 2 = L := by
        rw [show Nat.clog 2 2 = 1 by decide, mul_one]
      rw [← hclog]
      exact omegaPrimeCount_lt_of_lt_pow (B := 2) (m := L) hD_pos hD_lt
    let pred : Fin (P.card * 1) → Bool := fun r =>
      let pair := finProdFinEquiv.symm r
      tree.eval pair.1 pair.2 a y
    have hbad_eq : ∀ r : Fin (P.card * 1),
        pred r = true →
        (plCoord a.1 * plCoord y.1 + a.2.val) % primeAt (finProdFinEquiv.symm r).1 =
          y.2.val % primeAt (finProdFinEquiv.symm r).1 := by
      intro r hr
      dsimp only [pred, tree] at hr
      rw [crtModTree_eval] at hr
      dsimp only [bobCheck, aliceMods] at hr
      have hdec := decide_eq_true_eq.mp hr
      have h1 : (plCoord a.1 % primeAt (finProdFinEquiv.symm r).1) *
            (plCoord y.1 % primeAt (finProdFinEquiv.symm r).1) ≡
          plCoord a.1 * plCoord y.1 [MOD primeAt (finProdFinEquiv.symm r).1] :=
        (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
      have h2 := h1.add (Nat.mod_modEq a.2.val (primeAt (finProdFinEquiv.symm r).1))
      rw [Nat.ModEq] at h2
      rw [← h2]
      exact hdec
    let primes1 : Fin (P.card * 1) → ℕ := fun r => primeAt (finProdFinEquiv.symm r).1
    have hprimes1_inj : Function.Injective primes1 := by
      intro r₁ r₂ heq
      have hf1 : (finProdFinEquiv.symm r₁).1 = (finProdFinEquiv.symm r₂).1 := hprime_inj heq
      have hs1 : (finProdFinEquiv.symm r₁).2 = (finProdFinEquiv.symm r₂).2 :=
        Fin.ext (by omega)
      exact finProdFinEquiv.symm.injective (Prod.ext hf1 hs1)
    have hsub : ∀ r, pred r = true → primes1 r ∈ primeDivisors D := by
      intro r hr
      rw [mem_primeDivisors hD_pos]
      refine ⟨hprime_prime _, ?_⟩
      have hmod := hbad_eq r hr
      dsimp only [D, absDiff, primes1]
      by_cases hle : plCoord a.1 * plCoord y.1 + a.2.val ≤ y.2.val
      · simp only [hle, ↓reduceIte]
        exact (Nat.modEq_iff_dvd' hle).mp hmod
      · simp only [hle, ↓reduceIte]
        exact (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
    have hcnt : countFin pred ≤ L :=
      countFin_bad_crt_le (Nat.mul_pos hP_pos (by decide)) primes1 hprimes1_inj
        (fun r => hprime_prime _) pred (primeDivisors D) hsub (le_of_lt homega)
    change 3 * countFin pred ≤ P.card * 1
    omega

/-- Counterexample showing why `Proposition 12`'s unamended `2p` modulus bound fails for `PL`
when `q > √p`: at `p = q = 11`, `(x, x') = (10, 10)` and `(y, y') = (11, 0)` satisfy
`xy + x' = 120 ≠ 0 = y'`, yet `2 * 3 * 5 = 30 > 22 = 2 * p` and `30 ∣ 120` (`[CHHS23-E1]`). -/
theorem pl_2p_modulus_counterexample :
    plPred 11 11 (⟨9, by decide⟩, ⟨10, by decide⟩) (⟨10, by decide⟩, ⟨0, by decide⟩) = false ∧
    2 * 11 < 2 * 3 * 5 ∧
    (10 * 11 + 10) % (2 * 3 * 5) = 0 := by
  decide

/-- **Proposition 12 (Part 2, `PLZp` for `q^2 ≤ p`) + Fix `[CHHS23-E1]`:**
Reusing a single shared prime `r` across both `xy + x' = y'` and `xy + x' = y' + p` yields a
private-coin (hence also public-coin) `R^{10}` protocol for `PLZp q p` with error `≤ 2 * (1/6) = 1/3`
and cost `≤ 3 * crtPrimeBits (Nat.log 2 (2 * p) + 1) + 1 = O(log log p)` bits. -/
theorem plZp_hasPrivCoRPCost {q p : ℕ} (hq1 : 1 ≤ q) (hq2 : q ^ 2 ≤ p) :
    let L := Nat.log 2 (2 * p) + 1
    HasPrivCoRPCost (plZpPred q p) (3 * crtPrimeBits L + 1) := by
  classical
  intro L
  let P := primesUpTo (crtPrimeCutoff L)
  have hP_card : 6 * L ≤ P.card := six_mul_le_primeCounting_crtPrimeCutoff (by omega : 1 ≤ L)
  have hP_pos : 0 < P.card := by omega
  let e : Fin P.card ≃ { r : ℕ // r ∈ P } := (P.equivFinOfCardEq rfl).symm
  let primeAt : Fin P.card → ℕ := fun i => (e i).1
  have hprime_inj : Function.Injective primeAt := fun i j h => e.injective (Subtype.ext h)
  have hprime_mem : ∀ i, primeAt i ∈ P := fun i => (e i).2
  have hprime_prime : ∀ i, (primeAt i).Prime := fun i => (mem_primesUpTo.mp (hprime_mem i)).2
  let b := crtPrimeBits L
  have hprime_lt : ∀ i, primeAt i < 2 ^ b := fun i =>
    (lt_two_pow_crtPrimeBits (hprime_mem i)).2
  have hmod_lt : ∀ (v : ℕ) (i : Fin P.card), v % primeAt i < 2 ^ b := fun v i =>
    lt_trans (Nat.mod_lt v (hprime_prime i).pos) (hprime_lt i)
  let aliceMods : Fin P.card → PLIdx q p → Fin 2 → Fin (2 ^ b) := fun rA a i =>
    match i with
    | ⟨0, _⟩ => ⟨plCoord a.1 % primeAt rA, hmod_lt _ rA⟩
    | ⟨1, _⟩ => ⟨a.2.val % primeAt rA, hmod_lt _ rA⟩
  let bobCheck : ℕ → (Fin 2 → ℕ) → PLIdx q p → Bool := fun r mods y =>
    let lhs := (mods ⟨0, by decide⟩ * (plCoord y.1 % r) + mods ⟨1, by decide⟩) % r
    decide (lhs = y.2.val % r ∨ lhs = (y.2.val + p) % r)
  let tree : PrivCommTree P.card 1 (PLIdx q p) (PLIdx q p) Bool :=
    crtModTree primeAt hprime_lt aliceMods bobCheck
  refine ⟨⟨P.card, 1, hP_pos, by decide, tree⟩, ?_, ?_, ?_⟩
  · simpa [show (2 + 1) * b + 1 = 3 * b + 1 by ring] using
      crtModTree_ccCost_le primeAt hprime_lt aliceMods bobCheck
  · intro a y hy rA rB
    have hdisj := (plZpPred_iff_or_add_p hq2 a y).mp hy
    change (crtModTree primeAt hprime_lt aliceMods bobCheck).eval rA rB a y = true
    rw [crtModTree_eval]
    dsimp only [bobCheck, aliceMods]
    have h1 : (plCoord a.1 % primeAt rA) * (plCoord y.1 % primeAt rA) ≡
        plCoord a.1 * plCoord y.1 [MOD primeAt rA] :=
      (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
    have h2 := h1.add (Nat.mod_modEq a.2.val (primeAt rA))
    rw [Nat.ModEq] at h2
    rcases hdisj with heq | heq
    · have hc : (plCoord a.1 % primeAt rA * (plCoord y.1 % primeAt rA) +
          a.2.val % primeAt rA) % primeAt rA = y.2.val % primeAt rA := by
        rw [h2, heq]
      simp [hc]
    · have hc : (plCoord a.1 % primeAt rA * (plCoord y.1 % primeAt rA) +
          a.2.val % primeAt rA) % primeAt rA = (y.2.val + p) % primeAt rA := by
        rw [h2, heq]
      simp [hc]
  · intro a y hf
    have hnot : ¬ (plCoord a.1 * plCoord y.1 + a.2.val = y.2.val ∨
        plCoord a.1 * plCoord y.1 + a.2.val = y.2.val + p) := by
      intro hor
      have ht := (plZpPred_iff_or_add_p hq2 a y).mpr hor
      rw [ht] at hf; cases hf
    have hne1 : plCoord a.1 * plCoord y.1 + a.2.val ≠ y.2.val := fun h => hnot (Or.inl h)
    have hne2 : plCoord a.1 * plCoord y.1 + a.2.val ≠ y.2.val + p := fun h => hnot (Or.inr h)
    let D₁ := absDiff (plCoord a.1 * plCoord y.1 + a.2.val) y.2.val
    let D₂ := absDiff (plCoord a.1 * plCoord y.1 + a.2.val) (y.2.val + p)
    have hD1_pos : 0 < D₁ := (absDiff_pos_iff _ _).mpr hne1
    have hD2_pos : 0 < D₂ := (absDiff_pos_iff _ _).mpr hne2
    have hp_pos : 0 < p := lt_of_lt_of_le (by nlinarith : 0 < q ^ 2) hq2
    have hsum_lt : plCoord a.1 * plCoord y.1 + a.2.val < 2 * p := by
      have hx : plCoord a.1 ≤ q := plCoord_le a.1
      have hy : plCoord y.1 ≤ q := plCoord_le y.1
      have hxy : plCoord a.1 * plCoord y.1 ≤ q ^ 2 := by
        calc plCoord a.1 * plCoord y.1 ≤ q * q := Nat.mul_le_mul hx hy
          _ = q ^ 2 := by ring
      have ha' := a.2.isLt
      omega
    have hy_lt : y.2.val < 2 * p := lt_trans y.2.isLt (by omega)
    have hyp_lt : y.2.val + p < 2 * p := by have := y.2.isLt; omega
    have h2p_lt : 2 * p < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) _
    have hD1_lt : D₁ < 2 ^ L := lt_trans (absDiff_lt_of_lt hsum_lt hy_lt) h2p_lt
    have hD2_lt : D₂ < 2 ^ L := lt_trans (absDiff_lt_of_lt hsum_lt hyp_lt) h2p_lt
    have hω1 : omegaPrimeCount D₁ < L := by
      have hclog : L * Nat.clog 2 2 = L := by
        rw [show Nat.clog 2 2 = 1 by decide, mul_one]
      rw [← hclog]
      exact omegaPrimeCount_lt_of_lt_pow (B := 2) (m := L) hD1_pos hD1_lt
    have hω2 : omegaPrimeCount D₂ < L := by
      have hclog : L * Nat.clog 2 2 = L := by
        rw [show Nat.clog 2 2 = 1 by decide, mul_one]
      rw [← hclog]
      exact omegaPrimeCount_lt_of_lt_pow (B := 2) (m := L) hD2_pos hD2_lt
    let pred : Fin (P.card * 1) → Bool := fun r =>
      let pair := finProdFinEquiv.symm r
      tree.eval pair.1 pair.2 a y
    let primes1 : Fin (P.card * 1) → ℕ := fun r => primeAt (finProdFinEquiv.symm r).1
    have hprimes1_inj : Function.Injective primes1 := by
      intro r₁ r₂ heq
      have hf1 : (finProdFinEquiv.symm r₁).1 = (finProdFinEquiv.symm r₂).1 := hprime_inj heq
      have hs1 : (finProdFinEquiv.symm r₁).2 = (finProdFinEquiv.symm r₂).2 :=
        Fin.ext (by omega)
      exact finProdFinEquiv.symm.injective (Prod.ext hf1 hs1)
    have hsub : ∀ r, pred r = true → primes1 r ∈ primeDivisors D₁ ∪ primeDivisors D₂ := by
      intro r hr
      dsimp only [pred, tree] at hr
      rw [crtModTree_eval] at hr
      dsimp only [bobCheck, aliceMods] at hr
      set pr := primeAt (finProdFinEquiv.symm r).1
      have h1 : (plCoord a.1 % pr) * (plCoord y.1 % pr) ≡ plCoord a.1 * plCoord y.1 [MOD pr] :=
        (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
      have h2 := h1.add (Nat.mod_modEq a.2.val pr)
      rw [Nat.ModEq] at h2
      have hdec := decide_eq_true_eq.mp hr
      rw [h2] at hdec
      rcases hdec with hm1 | hm2
      · refine Finset.mem_union_left _ ((mem_primeDivisors hD1_pos).mpr ⟨hprime_prime _, ?_⟩)
        dsimp only [D₁, absDiff, primes1]
        by_cases hle : plCoord a.1 * plCoord y.1 + a.2.val ≤ y.2.val
        · simp only [hle, ↓reduceIte]; exact (Nat.modEq_iff_dvd' hle).mp hm1
        · simp only [hle, ↓reduceIte]; exact (Nat.modEq_iff_dvd' (by omega)).mp hm1.symm
      · refine Finset.mem_union_right _ ((mem_primeDivisors hD2_pos).mpr ⟨hprime_prime _, ?_⟩)
        dsimp only [D₂, absDiff, primes1]
        by_cases hle : plCoord a.1 * plCoord y.1 + a.2.val ≤ y.2.val + p
        · simp only [hle, ↓reduceIte]; exact (Nat.modEq_iff_dvd' hle).mp hm2
        · simp only [hle, ↓reduceIte]; exact (Nat.modEq_iff_dvd' (by omega)).mp hm2.symm
    have hcard : (primeDivisors D₁ ∪ primeDivisors D₂).card ≤ 2 * L := by
      have hu := Finset.card_union_le (primeDivisors D₁) (primeDivisors D₂)
      dsimp only [omegaPrimeCount] at hω1 hω2
      omega
    have hcnt := countFin_bad_crt_le (Nat.mul_pos hP_pos (by decide)) primes1 hprimes1_inj
      (fun r => hprime_prime _) pred (primeDivisors D₁ ∪ primeDivisors D₂) hsub hcard
    change 3 * countFin pred ≤ P.card * 1
    omega

/-- Standard little-endian binary decoding of a bitvector `u : Fin n → Bool` into `ℕ`. -/
def finBoolToNat : ∀ {n : ℕ}, (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, u =>
      finBoolToNat (fun i : Fin n => u i.castSucc) + (if u (Fin.last n) then 2 ^ n else 0)

/-- `finBoolToNat u` is strictly less than `2 ^ n`. -/
theorem finBoolToNat_lt : ∀ {n : ℕ} (u : Fin n → Bool), finBoolToNat u < 2 ^ n
  | 0, _ => by simp [finBoolToNat]
  | n + 1, u => by
      have hih := finBoolToNat_lt (fun i : Fin n => u i.castSucc)
      dsimp only [finBoolToNat]
      have hbit : (if u (Fin.last n) then 2 ^ n else 0) ≤ 2 ^ n := by
        split_ifs <;> omega
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      omega

/-- `finBoolToNat` is injective on `Fin n → Bool`. -/
theorem finBoolToNat_injective : ∀ {n : ℕ}, Function.Injective (@finBoolToNat n)
  | 0, u, v, _ => by funext i; exact Fin.elim0 i
  | n + 1, u, v, huv => by
      have hu := finBoolToNat_lt (fun i : Fin n => u i.castSucc)
      have hv := finBoolToNat_lt (fun i : Fin n => v i.castSucc)
      dsimp only [finBoolToNat] at huv
      have hlast : u (Fin.last n) = v (Fin.last n) := by
        by_cases hu_l : u (Fin.last n) = true <;> by_cases hv_l : v (Fin.last n) = true
        · rw [hu_l, hv_l]
        · simp [hu_l, hv_l] at huv; omega
        · simp [hu_l, hv_l] at huv; omega
        · cases h1 : u (Fin.last n) <;> cases h2 : v (Fin.last n) <;> simp_all
      have hhead : finBoolToNat (fun i : Fin n => u i.castSucc) =
          finBoolToNat (fun i : Fin n => v i.castSucc) := by
        rw [hlast] at huv
        omega
      have hprefix := finBoolToNat_injective hhead
      funext i
      by_cases hi : i.val < n
      · have hc : i = (⟨i.val, hi⟩ : Fin n).castSucc := Fin.ext rfl
        rw [hc]
        exact congrFun hprefix ⟨i.val, hi⟩
      · have hl : i = Fin.last n := Fin.ext (by
          rw [Fin.val_last]
          have := i.isLt
          omega)
        rw [hl, hlast]

/-- Padded Boolean matrix on `Fin n → Bool` embedding a predicate `f : X × X → Bool` via
`finBoolToNat`. Inputs with `finBoolToNat u ≥ K` return `false`. -/
def padBoolFn {n K : ℕ} {X : Type} (e : Fin K ≃ X) (f : X → X → Bool)
    (u v : Fin n → Bool) : Bool :=
  let iu := finBoolToNat u
  let iv := finBoolToNat v
  if hu : iu < K then
    if hv : iv < K then f (e ⟨iu, hu⟩) (e ⟨iv, hv⟩)
    else false
  else false

/-- Lift a private-coin protocol tree on `X × X` to bitvectors `Fin n → Bool`. -/
private def liftPrivTree {RA RB n K : ℕ} {X : Type} (e : Fin K ≃ X)
    (decode : (Fin n → Bool) → ℕ) :
    PrivCommTree RA RB X X Bool → PrivCommTree RA RB (Fin n → Bool) (Fin n → Bool) Bool
  | .leaf out => .leaf out
  | .alice pred l r =>
      .alice (fun rA u => if hu : decode u < K then pred rA (e ⟨decode u, hu⟩) else false)
        (liftPrivTree e decode l) (liftPrivTree e decode r)
  | .bob pred l r =>
      .bob (fun rB v => if hv : decode v < K then pred rB (e ⟨decode v, hv⟩) else false)
        (liftPrivTree e decode l) (liftPrivTree e decode r)

private theorem liftPrivTree_eval {RA RB n K : ℕ} {X : Type} (e : Fin K ≃ X)
    (decode : (Fin n → Bool) → ℕ) :
    ∀ (t : PrivCommTree RA RB X X Bool) (rA rB) (u v : Fin n → Bool)
      (hu : decode u < K) (hv : decode v < K),
      (liftPrivTree e decode t).eval rA rB u v = t.eval rA rB (e ⟨decode u, hu⟩) (e ⟨decode v, hv⟩)
  | .leaf _, _, _, _, _, _, _ => rfl
  | .alice pred l r, rA, rB, u, v, hu, hv => by
      dsimp only [liftPrivTree, PrivCommTree.eval]
      simp only [hu, ↓reduceDIte]
      cases pred rA (e ⟨decode u, hu⟩)
      · simp [liftPrivTree_eval e decode l rA rB u v hu hv]
      · simp [liftPrivTree_eval e decode r rA rB u v hu hv]
  | .bob pred l r, rA, rB, u, v, hu, hv => by
      dsimp only [liftPrivTree, PrivCommTree.eval]
      simp only [hv, ↓reduceDIte]
      cases pred rB (e ⟨decode v, hv⟩)
      · simp [liftPrivTree_eval e decode l rA rB u v hu hv]
      · simp [liftPrivTree_eval e decode r rA rB u v hu hv]

private theorem liftPrivTree_ccCost {RA RB n K : ℕ} {X : Type} (e : Fin K ≃ X)
    (decode : (Fin n → Bool) → ℕ) :
    ∀ (t : PrivCommTree RA RB X X Bool), (liftPrivTree e decode t).ccCost = t.ccCost
  | .leaf _ => rfl
  | .alice _ l r => by
      simp [liftPrivTree, PrivCommTree.ccCost, liftPrivTree_ccCost e decode l,
        liftPrivTree_ccCost e decode r]
  | .bob _ l r => by
      simp [liftPrivTree, PrivCommTree.ccCost, liftPrivTree_ccCost e decode l,
        liftPrivTree_ccCost e decode r]

/-- If `f` has a private-coin `R^{10}` protocol of cost `c`, then `padBoolFn e f` has a
private-coin `R^{10}` protocol of cost `c + 2`. -/
theorem padBoolFn_hasPrivCoRPCost {n K c : ℕ} {X : Type} (e : Fin K ≃ X)
    {f : X → X → Bool} (hf : HasPrivCoRPCost f c) :
    HasPrivCoRPCost (padBoolFn (n := n) e f) (c + 2) := by
  classical
  obtain ⟨π, hcost, htrue, hfalse⟩ := hf
  let decode : (Fin n → Bool) → ℕ := fun u => finBoolToNat u
  let wrapped : PrivCommTree π.RA π.RB (Fin n → Bool) (Fin n → Bool) Bool :=
    .alice (fun _ u => decide (decode u < K)) (.leaf false)
      (.bob (fun _ v => decide (decode v < K)) (.leaf false) (liftPrivTree e decode π.tree))
  refine ⟨⟨π.RA, π.RB, π.hRA, π.hRB, wrapped⟩, ?_, ?_, ?_⟩
  · dsimp only [wrapped, PrivCommTree.ccCost]
    rw [liftPrivTree_ccCost]
    omega
  · intro u v hf1 rA rB
    dsimp only [padBoolFn] at hf1
    change (if hu : decode u < K then if hv : decode v < K then f (e ⟨decode u, hu⟩) (e ⟨decode v, hv⟩)
        else false else false) = true at hf1
    by_cases hu : decode u < K
    · by_cases hv : decode v < K
      · simp only [hu, hv, ↓reduceDIte] at hf1
        dsimp only [wrapped, PrivCommTree.eval]
        simp only [hu, hv, decide_true, ↓reduceIte]
        rw [liftPrivTree_eval e decode π.tree rA rB u v hu hv]
        exact htrue _ _ hf1 rA rB
      · simp [hu, hv] at hf1
    · simp [hu] at hf1
  · intro u v hf0
    by_cases hu : decode u < K
    · by_cases hv : decode v < K
      · dsimp only [padBoolFn] at hf0
        change (if hu' : decode u < K then if hv' : decode v < K then
            f (e ⟨decode u, hu'⟩) (e ⟨decode v, hv'⟩) else false else false) = false at hf0
        simp only [hu, hv, ↓reduceDIte] at hf0
        have heq : (fun r : Fin (π.RA * π.RB) =>
            wrapped.eval (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 u v) =
            fun r => π.tree.eval (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
              (e ⟨decode u, hu⟩) (e ⟨decode v, hv⟩) := by
          funext r
          dsimp only [wrapped, PrivCommTree.eval]
          simp only [hu, hv, decide_true, ↓reduceIte]
          exact liftPrivTree_eval e decode π.tree _ _ u v hu hv
        rw [heq]
        exact hfalse _ _ hf0
      · have hzero : (fun r : Fin (π.RA * π.RB) =>
            wrapped.eval (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 u v) =
            fun _ => false := by
          funext r
          dsimp only [wrapped, PrivCommTree.eval]
          simp [hu, hv]
        rw [hzero]
        have hc0 : countFin (fun _ : Fin (π.RA * π.RB) => false) = 0 := by
          dsimp only [countFin]; simp
        rw [hc0]; omega
    · have hzero : (fun r : Fin (π.RA * π.RB) =>
          wrapped.eval (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 u v) =
          fun _ => false := by
        funext r
        dsimp only [wrapped, PrivCommTree.eval]
        simp [hu]
      rw [hzero]
      have hc0 : countFin (fun _ : Fin (π.RA * π.RB) => false) = 0 := by
        dsimp only [countFin]; simp
      rw [hc0]; omega

/-- CRT private-coin `R^{10}` protocol for `IIP_t m` (`1 ≤ t`, `1 ≤ m`) with cost
`(t + 1) * crtPrimeBits (Nat.log 2 (t * m ^ 2 + 1) + 1) + 1 = O(t * log(t * log m + 2))`. -/
theorem iip_hasPrivCoRPCost (t m : ℕ) (_ht : 1 ≤ t) (_hm : 1 ≤ m) :
    let L := Nat.log 2 (t * m ^ 2 + 1) + 1
    HasPrivCoRPCost (iipPred t m) ((t + 1) * crtPrimeBits L + 1) := by
  classical
  intro L
  let P := primesUpTo (crtPrimeCutoff L)
  have hP_card : 6 * L ≤ P.card := six_mul_le_primeCounting_crtPrimeCutoff (by omega : 1 ≤ L)
  have hP_pos : 0 < P.card := by omega
  let e : Fin P.card ≃ { r : ℕ // r ∈ P } := (P.equivFinOfCardEq rfl).symm
  let primeAt : Fin P.card → ℕ := fun i => (e i).1
  have hprime_inj : Function.Injective primeAt := fun i j h => e.injective (Subtype.ext h)
  have hprime_mem : ∀ i, primeAt i ∈ P := fun i => (e i).2
  have hprime_prime : ∀ i, (primeAt i).Prime := fun i => (mem_primesUpTo.mp (hprime_mem i)).2
  let b := crtPrimeBits L
  have hprime_lt : ∀ i, primeAt i < 2 ^ b := fun i =>
    (lt_two_pow_crtPrimeBits (hprime_mem i)).2
  let zmodNat : ℕ → ℤ → ℕ := fun r z => (z % (r : ℤ)).toNat
  have hzmodNat_lt : ∀ (i : Fin P.card) (z : ℤ), zmodNat (primeAt i) z < 2 ^ b := by
    intro i z
    have hr_pos : (0 : ℤ) < (primeAt i : ℤ) := Int.natCast_pos.mpr (hprime_prime i).pos
    have hlt : zmodNat (primeAt i) z < primeAt i := by
      dsimp only [zmodNat]
      have h1 := Int.emod_nonneg z hr_pos.ne'
      have h2 := Int.emod_lt_of_pos z hr_pos
      omega
    exact lt_trans hlt (hprime_lt i)
  let aliceMods : Fin P.card → IIPDom t m → Fin t → Fin (2 ^ b) := fun rA x i =>
    ⟨zmodNat (primeAt rA) (signedCoord m (x i)), hzmodNat_lt rA _⟩
  let bobCheck : ℕ → (Fin t → ℕ) → IIPDom t m → Bool := fun r mods y =>
    decide ((∑ i : Fin t, (mods i : ℤ) * signedCoord m (y i)) % (r : ℤ) = 0)
  let tree : PrivCommTree P.card 1 (IIPDom t m) (IIPDom t m) Bool :=
    crtModTree primeAt hprime_lt aliceMods bobCheck
  have hmod_equiv : ∀ (r : ℕ) (hr : 0 < r) (x y : IIPDom t m),
      ((∑ i : Fin t, ((zmodNat r (signedCoord m (x i)) : ℕ) : ℤ) * signedCoord m (y i)) %
          (r : ℤ) = 0) ↔
      ((∑ i : Fin t, signedCoord m (x i) * signedCoord m (y i)) % (r : ℤ) = 0) := by
    intro r hr x y
    have hterm : ∀ i : Fin t, ((zmodNat r (signedCoord m (x i)) : ℕ) : ℤ) * signedCoord m (y i) ≡
        signedCoord m (x i) * signedCoord m (y i) [ZMOD (r : ℤ)] := by
      intro i
      dsimp only [zmodNat]
      have h0 : 0 ≤ signedCoord m (x i) % (r : ℤ) :=
        Int.emod_nonneg _ (Int.natCast_pos.mpr hr).ne'
      rw [Int.toNat_of_nonneg h0]
      exact (Int.mod_modEq (signedCoord m (x i)) (r : ℤ)).mul_right _
    have hsum_mod : ∀ (s : Finset (Fin t)),
        (∑ i ∈ s, ((zmodNat r (signedCoord m (x i)) : ℕ) : ℤ) * signedCoord m (y i)) ≡
          (∑ i ∈ s, signedCoord m (x i) * signedCoord m (y i)) [ZMOD (r : ℤ)] := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [Int.ModEq]
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (hterm a).add ih
    have hsum := hsum_mod Finset.univ
    simp only [Int.ModEq] at hsum
    rw [hsum]
  refine ⟨⟨P.card, 1, hP_pos, by decide, tree⟩, ?_, ?_, ?_⟩
  · exact crtModTree_ccCost_le primeAt hprime_lt aliceMods bobCheck
  · intro x y hy rA rB
    have hzero : (∑ i : Fin t, signedCoord m (x i) * signedCoord m (y i)) = 0 := by
      simpa [iipPred] using hy
    change (crtModTree primeAt hprime_lt aliceMods bobCheck).eval rA rB x y = true
    rw [crtModTree_eval]
    dsimp only [bobCheck, aliceMods]
    have hm : (∑ i : Fin t, ((zmodNat (primeAt rA) (signedCoord m (x i)) : ℕ) : ℤ) *
        signedCoord m (y i)) % (primeAt rA : ℤ) = 0 := by
      rw [hmod_equiv (primeAt rA) (hprime_prime rA).pos x y, hzero]
      simp
    simp [hm]
  · intro x y hf
    have hnz : (∑ i : Fin t, signedCoord m (x i) * signedCoord m (y i)) ≠ 0 := by
      simpa [iipPred] using hf
    let D : ℕ := (∑ i : Fin t, signedCoord m (x i) * signedCoord m (y i)).natAbs
    have hD_pos : 0 < D := Int.natAbs_pos.mpr hnz
    have hD_bound : D ≤ t * m ^ 2 := by
      have hterm : ∀ i : Fin t,
          |signedCoord m (x i) * signedCoord m (y i)| ≤ (m : ℤ) ^ 2 := fun i => by
        have hx := signedCoord_bounds m (x i)
        have hy := signedCoord_bounds m (y i)
        have hax : |signedCoord m (x i)| ≤ (m : ℤ) := abs_le.mpr hx
        have hay : |signedCoord m (y i)| ≤ (m : ℤ) := abs_le.mpr hy
        rw [abs_mul]
        calc |signedCoord m (x i)| * |signedCoord m (y i)|
            ≤ (m : ℤ) * (m : ℤ) := mul_le_mul hax hay (abs_nonneg _) (by positivity)
          _ = (m : ℤ) ^ 2 := by ring
      have hsum_abs : |∑ i : Fin t, signedCoord m (x i) * signedCoord m (y i)| ≤
          (t : ℤ) * (m : ℤ) ^ 2 := by
        calc |∑ i : Fin t, signedCoord m (x i) * signedCoord m (y i)|
            ≤ ∑ i : Fin t, |signedCoord m (x i) * signedCoord m (y i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin t, (m : ℤ) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
          _ = (t : ℤ) * (m : ℤ) ^ 2 := by simp
      have hcast : (D : ℤ) = |∑ i : Fin t, signedCoord m (x i) * signedCoord m (y i)| :=
        Int.natCast_natAbs _
      zify at hD_pos ⊢
      exact hcast ▸ hsum_abs
    have hD_lt : D < 2 ^ L :=
      lt_of_le_of_lt (Nat.le_trans hD_bound (Nat.le_succ _))
        (Nat.lt_pow_succ_log_self (by decide) _)
    have hω : omegaPrimeCount D < L := by
      have hclog : L * Nat.clog 2 2 = L := by
        rw [show Nat.clog 2 2 = 1 by decide, mul_one]
      rw [← hclog]
      exact omegaPrimeCount_lt_of_lt_pow (B := 2) (m := L) hD_pos hD_lt
    let pred : Fin (P.card * 1) → Bool := fun r =>
      let pair := finProdFinEquiv.symm r
      tree.eval pair.1 pair.2 x y
    let primes1 : Fin (P.card * 1) → ℕ := fun r => primeAt (finProdFinEquiv.symm r).1
    have hprimes1_inj : Function.Injective primes1 := by
      intro r₁ r₂ heq
      have hf1 : (finProdFinEquiv.symm r₁).1 = (finProdFinEquiv.symm r₂).1 := hprime_inj heq
      have hs1 : (finProdFinEquiv.symm r₁).2 = (finProdFinEquiv.symm r₂).2 :=
        Fin.ext (by omega)
      exact finProdFinEquiv.symm.injective (Prod.ext hf1 hs1)
    have hsub : ∀ r, pred r = true → primes1 r ∈ primeDivisors D := by
      intro r hr
      rw [mem_primeDivisors hD_pos]
      refine ⟨hprime_prime _, ?_⟩
      dsimp only [pred, tree] at hr
      rw [crtModTree_eval] at hr
      dsimp only [bobCheck, aliceMods] at hr
      set pr := primeAt (finProdFinEquiv.symm r).1
      have hdiv0 := decide_eq_true_eq.mp hr
      have hdiv1 := (hmod_equiv pr (hprime_prime _).pos x y).mp hdiv0
      have hdvdZ : (pr : ℤ) ∣ ∑ i : Fin t, signedCoord m (x i) * signedCoord m (y i) :=
        Int.dvd_of_emod_eq_zero hdiv1
      exact Int.natCast_dvd.mp hdvdZ
    have hcnt := countFin_bad_crt_le (Nat.mul_pos hP_pos (by decide)) primes1 hprimes1_inj
      (fun r => hprime_prime _) pred (primeDivisors D) hsub (le_of_lt hω)
    change 3 * countFin pred ≤ P.card * 1
    omega

/-! ## Section 4: Equality-Oracle Protocols (`DetEqProtocol`, `D^{eq}`, `UP^{eq}`) & `D^{eq}(IIP_2) ≤ 3` -/

/-- Deterministic two-party communication protocol tree equipped with an Equality oracle
(`eq(a(x), b(y))` at each internal node). -/
inductive DetEqProtocol (X Y : Type) : Type 1
  | leaf (out : Bool) : DetEqProtocol X Y
  | eqNode {Z : Type} (a : X → Z) (b : Y → Z)
      (onNe onEq : DetEqProtocol X Y) : DetEqProtocol X Y

/-- Evaluate a `DetEqProtocol` on input pair `(x, y)`. -/
noncomputable def DetEqProtocol.eval {X Y : Type} : DetEqProtocol X Y → X → Y → Bool
  | .leaf out, _, _ => out
  | .eqNode a b onNe onEq, x, y => by
      classical
      exact if a x = b y then onEq.eval x y else onNe.eval x y

/-- Query depth of a `DetEqProtocol`. -/
def DetEqProtocol.depth {X Y : Type} : DetEqProtocol X Y → ℕ
  | .leaf _ => 0
  | .eqNode _ _ onNe onEq => max onNe.depth onEq.depth + 1

/-- Deterministic Equality-oracle complexity bound `D^{eq}(f) ≤ d`. -/
def HasDeqCost {X Y : Type} (f : X → Y → Bool) (d : ℕ) : Prop :=
  ∃ π : DetEqProtocol X Y, π.depth ≤ d ∧ ∀ x y, π.eval x y = f x y

/-- Unambiguous nondeterministic Equality-oracle complexity bound `UP^{eq}(f) ≤ m + d`:
there exist `2 ^ m` deterministic equality-oracle protocols of depth `≤ d` such that on every
input `(x, y)`, at most one accepts, and at least one accepts iff `f x y = true`. -/
def HasUPeqCost {X Y : Type} (f : X → Y → Bool) (m d : ℕ) : Prop :=
  ∃ prots : Fin (2 ^ m) → DetEqProtocol X Y,
    (∀ i, (prots i).depth ≤ d) ∧
    (∀ x y (i j : Fin (2 ^ m)), i ≠ j →
      (prots i).eval x y = true → (prots j).eval x y = false) ∧
    (∀ x y, f x y = true ↔ ∃ i : Fin (2 ^ m), (prots i).eval x y = true)

/-- Every `D^{eq}(f) ≤ d` protocol yields a `UP^{eq}(f)` protocol with `m = 0` and depth `≤ d`. -/
theorem hasDeqCost_to_hasUPeqCost {X Y : Type} {f : X → Y → Bool} {d : ℕ}
    (h : HasDeqCost f d) : HasUPeqCost f 0 d := by
  obtain ⟨π, hdep, heval⟩ := h
  refine ⟨fun _ => π, fun _ => hdep, ?_, ?_⟩
  · intro x y i j hij
    exfalso
    exact hij (Fin.ext (by omega))
  · intro x y
    constructor
    · intro hf
      exact ⟨⟨0, by decide⟩, by rw [heval, hf]⟩
    · rintro ⟨i, hi⟩
      rwa [heval] at hi

/-- **Remark 11 (`IIP_2` has `D^{eq}(IIP_2) ≤ 3`):**
For every `m : ℕ`, `IIP_2` (`x₁ y₁ + x₂ y₂ = 0`) is solved by a depth-`3` Equality-oracle tree:
test `x₂ = 0`, `x₁ = 0`, `y₁ = 0`, `y₂ = 0`, and on `x₂ ≠ 0 ∧ y₁ ≠ 0` query
`eq((x₁ : ℚ) / x₂, -(y₂ : ℚ) / y₁)` (`[CHHS23-E6]`). -/
theorem iip2_deq_le_three (m : ℕ) : HasDeqCost (iipPred 2 m) 3 := by
  let x1 : IIPDom 2 m → ℤ := fun x => signedCoord m (x ⟨0, by decide⟩)
  let x2 : IIPDom 2 m → ℤ := fun x => signedCoord m (x ⟨1, by decide⟩)
  let y1 : IIPDom 2 m → ℤ := fun y => signedCoord m (y ⟨0, by decide⟩)
  let y2 : IIPDom 2 m → ℤ := fun y => signedCoord m (y ⟨1, by decide⟩)
  let branchZeroX2 : DetEqProtocol (IIPDom 2 m) (IIPDom 2 m) :=
    .eqNode (fun x => decide (x1 x = 0)) (fun _ => true)
      (.eqNode (fun _ => true) (fun y => decide (y1 y = 0)) (.leaf false) (.leaf true))
      (.leaf true)
  let branchNonzeroX2 : DetEqProtocol (IIPDom 2 m) (IIPDom 2 m) :=
    .eqNode (fun _ => true) (fun y => decide (y1 y = 0))
      (.eqNode (fun x => (x1 x : ℚ) / (x2 x : ℚ)) (fun y => -(y2 y : ℚ) / (y1 y : ℚ))
        (.leaf false) (.leaf true))
      (.eqNode (fun _ => true) (fun y => decide (y2 y = 0)) (.leaf false) (.leaf true))
  let prot : DetEqProtocol (IIPDom 2 m) (IIPDom 2 m) :=
    .eqNode (fun x => decide (x2 x = 0)) (fun _ => true) branchNonzeroX2 branchZeroX2
  refine ⟨prot, ?_, fun x y => ?_⟩
  · dsimp only [prot, branchZeroX2, branchNonzeroX2, DetEqProtocol.depth]
    decide
  · have hiip : iipPred 2 m x y = decide (x1 x * y1 y + x2 x * y2 y = 0) := by
      dsimp only [iipPred, x1, x2, y1, y2]
      rw [Fin.sum_univ_two]
      rfl
    rw [hiip]
    dsimp only [prot, branchZeroX2, branchNonzeroX2, DetEqProtocol.eval]
    by_cases hx2 : x2 x = 0
    · simp only [hx2, zero_mul, add_zero, decide_true, ↓reduceIte]
      by_cases hx1 : x1 x = 0
      · simp [hx1]
      · simp only [hx1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hy1 : y1 y = 0
        · simp [hy1]
        · simp [hy1, hx1]
    · simp only [hx2, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hy1 : y1 y = 0
      · simp only [hy1, mul_zero, zero_add, decide_true, ↓reduceIte]
        by_cases hy2 : y2 y = 0
        · simp [hy2]
        · simp [hy2, hx2]
      · simp [hy1]
        have hx2q : (x2 x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hx2
        have hy1q : (y1 y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy1
        have hrat : ((x1 x : ℚ) / (x2 x : ℚ) = -(y2 y : ℚ) / (y1 y : ℚ)) ↔
            x1 x * y1 y + x2 x * y2 y = 0 := by
          constructor
          · intro hr
            have hq : (x1 x : ℚ) * (y1 y : ℚ) + (x2 x : ℚ) * (y2 y : ℚ) = 0 := by
              field_simp [hx2q, hy1q] at hr
              linarith
            exact_mod_cast hq
          · intro hz
            have hq : (x1 x : ℚ) * (y1 y : ℚ) + (x2 x : ℚ) * (y2 y : ℚ) = 0 := by
              exact_mod_cast hz
            field_simp [hx2q, hy1q]
            linarith
        by_cases hr : (x1 x : ℚ) / (x2 x : ℚ) = -(y2 y : ℚ) / (y1 y : ℚ)
        · have hz := hrat.mp hr
          simp [hr, hz]
        · have hnz : ¬ (x1 x * y1 y + x2 x * y2 y = 0) := fun hz => hr (hrat.mpr hz)
          simp [hr, hnz]

end PNP.CHHS23PointLineCRTProtocolCore
