/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BHZ87ArthurMerlinAmplifyCore

/-!
# Boppana–Håstad–Zachos (1987) Core: `PH` Collapse and `GNI ∈ AM` via Orbit Counting & Universal Hashing

This module establishes the two core structural theorems of Ravi B. Boppana, Johan Håstad, and
Stathis Zachos, *Does co-NP have short interactive proofs?* (*Information Processing Letters*
25(2):127–132, 1987, `doi:10.1016/0020-0190(87)90232-8`):

## Contents

1. **Polynomial-Time Hierarchy and BHZ Theorem 2.3 (`UniformVerifierClass`, `InSigmaK`, `InPiK`,
   `InPH`, `InAM`, `InCoAM`, `InMA`, `bhz87_conp_in_am_collapses_ph_core`):**
   Uniform length-indexed language families over an explicit polynomial-time verifier closure class
   (with an inhabited witness instance confirming consistency), exact complement duality
   `InPiK 𝒱 k L ↔ InSigmaK 𝒱 k (familyCompl L)`, closure under polynomial-time many-one reductions,
   uniform quantifier swapping (`∃ · AM ⊆ AM`), reverse Lautemann (`AM ⊆ Π₂ᵖ`), and the complete
   collapse `coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ = AM = coAM`.
2. **Finite Simple Graphs and Exact Automorphism-Orbit Counting (`FinGraph`, `GraphIso`,
   `AutFinset`, `OrbitFinset`, `gniSet`):**
   Decidable finite simple graphs on `Fin n` (with an explicit isomorphism-preserving equivalence to
   Mathlib's `SimpleGraph (Fin n)`), left `Equiv.Perm (Fin n)` group action, exact orbit-stabilizer
   identity `|Orbit(G)| · |Aut(G)| = n!`, and exact cardinality dichotomy for the pair-set
   `S(G₀, G₁) = {(H, π) | (H ≅ G₀ ∨ H ≅ G₁) ∧ π ∈ Aut(H)}`:
   `|S(G₀, G₁)| = 2 · n!` when `G₀ ≇ G₁` and `|S(G₀, G₁)| = n!` when `G₀ ≅ G₁`.
3. **Pairwise-Independent Affine Hashing over `𝔽₂` and Goldwasser–Sipser Set Lower Bound:**
   Exact 1-wise uniformity (`1 / 2^b`) and 2-wise pairwise independence (`1 / (2^b)^2`) for
   `h_{A, c}(z) = A z ⊕ c`, exact finite Cauchy–Schwarz bound over `ℚ`, and the Goldwasser–Sipser
   set-lower-bound inequalities `|S| / (2^b + |S|) ≤ Pr[∃ z ∈ S, h(z) = 0] ≤ |S| / 2^b`.
4. **Explicit `AM` Protocol for Graph Non-Isomorphism (`gniAMProtocol`):**
   Injective polynomial-length permutation-matrix bitstring encoding of `S(G₀, G₁)^5`, hash
   dimension `b = ⌊log₂(4 (n!)^5 - 1)⌋ + 1 ≤ 5 n² + 3`, proving completeness `≥ 4/5 ≥ 2/3` and
   soundness `≤ 1/4 ≤ 1/3` for `GNI` for every `n : Nat`.
-/

namespace PNP.BHZ87PHCollapseAndGraphIsoCore

open PNP.BHZ87ArthurMerlinAmplifyCore

/-! ## Section 1: Uniform Complexity Classes and BHZ Theorem 2.3 (`coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ = AM`) -/

/-- A family of Boolean languages indexed by input bit-length `inLen n`. -/
abbrev Family (inLen : Nat → Nat) : Type :=
  (n : Nat) → (Fin (inLen n) → Bool) → Prop

/-- Pointwise complement of a length-indexed language family. -/
def familyCompl {inLen : Nat → Nat} (L : Family inLen) : Family inLen :=
  fun n x => ¬ L n x

/-- Double complement of a language family equals the original family. -/
theorem familyCompl_involutive {inLen : Nat → Nat} (L : Family inLen) :
    familyCompl (familyCompl L) = L := by
  funext n x
  exact propext not_not

/-- Reassociate `(a + (b + c))`-bit vectors into `((a + b) + c)`-bit vectors. -/
def assocToLeft {a b c : Nat} (z : Fin (a + (b + c)) → Bool) : Fin ((a + b) + c) → Bool :=
  joinVec (joinVec (splitLeft z) (splitLeft (splitRight z))) (splitRight (splitRight z))

/-- Reassociating `joinVec x (joinVec u v)` produces `joinVec (joinVec x u) v`. -/
@[simp]
theorem assocToLeft_joinVec {a b c : Nat} (x : Fin a → Bool) (u : Fin b → Bool)
    (v : Fin c → Bool) :
    assocToLeft (joinVec x (joinVec u v)) = joinVec (joinVec x u) v := by
  simp [assocToLeft]

/-- Uniform polynomial-time verifier closure class over length-indexed Boolean predicates,
recording the elementary polynomial-time operations used in BHZ87 reductions and amplification. -/
structure UniformVerifierClass where
  -- Predicate selecting uniformly polynomial-time decidable verifier families.
  Pred : (inLen : Nat → Nat) → ((n : Nat) → (Fin (inLen n) → Bool) → Bool) → Prop
  -- Predicate selecting uniformly polynomial-time computable length-indexed functions.
  PolyFn : (inLen outLen : Nat → Nat) →
    ((n : Nat) → (Fin (inLen n) → Bool) → (Fin (outLen n) → Bool)) → Prop
  -- Closure of `Pred` under Boolean negation.
  closed_compl : ∀ {inLen : Nat → Nat} {V : (n : Nat) → (Fin (inLen n) → Bool) → Bool},
    Pred inLen V → Pred inLen (fun n x => !(V n x))
  -- Closure of `Pred` under precomposition with a `PolyFn`.
  closed_precomp : ∀ {inLen outLen : Nat → Nat}
    {f : (n : Nat) → (Fin (inLen n) → Bool) → (Fin (outLen n) → Bool)}
    {V : (n : Nat) → (Fin (outLen n) → Bool) → Bool},
    PolyFn inLen outLen f → Pred outLen V → Pred inLen (fun n x => V n (f n x))
  -- Projection `splitLeft` is a `PolyFn` for polynomially bounded padding `w`.
  polyFn_splitLeft : ∀ {inLen w : Nat → Nat}, PolyBound w →
    PolyFn (fun n => inLen n + w n) inLen (fun _ z => splitLeft z)
  -- Reassociation `assocToLeft` is a `PolyFn`.
  polyFn_assocToLeft : ∀ {a b c : Nat → Nat},
    PolyFn (fun n => a n + (b n + c n)) (fun n => (a n + b n) + c n) (fun _ z => assocToLeft z)
  -- Extending a `PolyFn` by the identity on a suffix block preserves `PolyFn`.
  polyFn_extendRight : ∀ {inLen outLen aux : Nat → Nat}
    {f : (n : Nat) → (Fin (inLen n) → Bool) → (Fin (outLen n) → Bool)},
    PolyFn inLen outLen f →
    PolyFn (fun n => inLen n + aux n) (fun n => outLen n + aux n)
      (fun n z => joinVec (f n (splitLeft z)) (splitRight z))
  -- Closure of `Pred` under quantifier-swapping amplification (`AMProtocol.existsSwap`).
  closed_existsSwap : ∀ {inLen w m k : Nat → Nat}
    (P : ∀ n, AMProtocol ((Fin (inLen n) → Bool) × (Fin (w n) → Bool)) (m n) (k n)),
    PolyBound w → PolyBound m → PolyBound k →
    Pred (fun n => (inLen n + w n) + (m n + k n))
      (fun n z =>
        (P n).V (splitLeft (splitLeft z), splitRight (splitLeft z))
          (splitLeft (splitRight z)) (splitRight (splitRight z))) →
    Pred (fun n => inLen n + (2 * (6 * (w n + 2)) * m n + (w n + 2 * (6 * (w n + 2)) * k n)))
      (fun n z =>
        (P n).existsSwap.V (splitLeft z) (splitLeft (splitRight z)) (splitRight (splitRight z)))
  -- Closure of `Pred` under the reverse-Lautemann translation (`AMProtocol.toPi2`).
  closed_toPi2 : ∀ {inLen m k : Nat → Nat}
    (P : ∀ n, AMProtocol (Fin (inLen n) → Bool) (m n) (k n)),
    PolyBound m → PolyBound k →
    Pred (fun n => inLen n + (m n + k n))
      (fun n z => (P n).V (splitLeft z) (splitLeft (splitRight z)) (splitRight (splitRight z))) →
    Pred (fun n =>
        (inLen n + revLautShifts (m n) * revLautCoins (m n)) +
          (revLautCoins (m n) + revLautShifts (m n) * revLautWit (m n) (k n)))
      (fun n z =>
        (P n).toPi2.V (splitLeft (splitLeft z)) (splitRight (splitLeft z)) (splitRight z))

/-- Concrete inhabited instance of `UniformVerifierClass`, establishing non-vacuity of the
uniform complexity-class interface. -/
def allDecidableVerifierClass : UniformVerifierClass where
  Pred _ _ := True
  PolyFn _ _ _ := True
  closed_compl _ := trivial
  closed_precomp _ _ := trivial
  polyFn_splitLeft _ := trivial
  polyFn_assocToLeft := trivial
  polyFn_extendRight _ := trivial
  closed_existsSwap _ _ _ _ _ := trivial
  closed_toPi2 _ _ _ _ := trivial

/-- Polynomial-time decidable families `P` relative to `𝒱`. -/
def InP (𝒱 : UniformVerifierClass) {inLen : Nat → Nat} (L : Family inLen) : Prop :=
  ∃ V : (n : Nat) → (Fin (inLen n) → Bool) → Bool,
    𝒱.Pred inLen V ∧ ∀ n x, L n x ↔ V n x = true

mutual
/-- `k`-th existential level `Σ_k^P` of the polynomial hierarchy relative to `𝒱`. -/
def InSigmaK (𝒱 : UniformVerifierClass) : (k : Nat) → {inLen : Nat → Nat} → Family inLen → Prop
  | 0, _, L => InP 𝒱 L
  | k + 1, inLen, L =>
      ∃ (w : Nat → Nat) (R : Family (fun n => inLen n + w n)),
        PolyBound w ∧ InPiK 𝒱 k R ∧
        ∀ n x, L n x ↔ ∃ y : Fin (w n) → Bool, R n (joinVec x y)

/-- `k`-th universal level `Π_k^P` of the polynomial hierarchy relative to `𝒱`. -/
def InPiK (𝒱 : UniformVerifierClass) : (k : Nat) → {inLen : Nat → Nat} → Family inLen → Prop
  | 0, _, L => InP 𝒱 L
  | k + 1, inLen, L =>
      ∃ (w : Nat → Nat) (R : Family (fun n => inLen n + w n)),
        PolyBound w ∧ InSigmaK 𝒱 k R ∧
        ∀ n x, L n x ↔ ∀ y : Fin (w n) → Bool, R n (joinVec x y)
end

/-- Nondeterministic polynomial time `NP = Σ₁^P`. -/
abbrev InNP (𝒱 : UniformVerifierClass) {inLen : Nat → Nat} (L : Family inLen) : Prop :=
  InSigmaK 𝒱 1 L

/-- Co-nondeterministic polynomial time `coNP = Π₁^P`. -/
abbrev InCoNP (𝒱 : UniformVerifierClass) {inLen : Nat → Nat} (L : Family inLen) : Prop :=
  InPiK 𝒱 1 L

/-- The polynomial-time hierarchy `PH = ⋃_k Σ_k^P`. -/
def InPH (𝒱 : UniformVerifierClass) {inLen : Nat → Nat} (L : Family inLen) : Prop :=
  ∃ k : Nat, InSigmaK 𝒱 k L

/-- Uniform two-message Arthur–Merlin class `AM` relative to `𝒱`. -/
def InAM (𝒱 : UniformVerifierClass) {inLen : Nat → Nat} (L : Family inLen) : Prop :=
  ∃ (m k : Nat → Nat) (P : ∀ n, AMProtocol (Fin (inLen n) → Bool) (m n) (k n)),
    PolyBound m ∧ PolyBound k ∧
    𝒱.Pred (fun n => inLen n + (m n + k n))
      (fun n z => (P n).V (splitLeft z) (splitLeft (splitRight z)) (splitRight (splitRight z))) ∧
    ∀ n, (P n).Decides (L n)

/-- Uniform `coAM`: families whose complement lies in `AM`. -/
def InCoAM (𝒱 : UniformVerifierClass) {inLen : Nat → Nat} (L : Family inLen) : Prop :=
  InAM 𝒱 (familyCompl L)

/-- Uniform Merlin–Arthur class `MA` relative to `𝒱`. -/
def InMA (𝒱 : UniformVerifierClass) {inLen : Nat → Nat} (L : Family inLen) : Prop :=
  ∃ (k m : Nat → Nat) (P : ∀ n, MAProtocol (Fin (inLen n) → Bool) (k n) (m n)),
    PolyBound k ∧ PolyBound m ∧
    𝒱.Pred (fun n => (inLen n + k n) + (m n + 0))
      (fun n z =>
        (P n).V (splitLeft (splitLeft z)) (splitRight (splitLeft z)) (splitLeft (splitRight z))) ∧
    ∀ n, (P n).Decides (L n)

/-- Polynomial-time many-one reducibility `L₁ ≤_m^P L₂` relative to `𝒱`. -/
def PolyManyOneReduces (𝒱 : UniformVerifierClass) {inLen₁ inLen₂ : Nat → Nat}
    (L₁ : Family inLen₁) (L₂ : Family inLen₂) : Prop :=
  ∃ f : (n : Nat) → (Fin (inLen₁ n) → Bool) → (Fin (inLen₂ n) → Bool),
    𝒱.PolyFn inLen₁ inLen₂ f ∧ ∀ n x, L₁ n x ↔ L₂ n (f n x)

/-- `L` is `NP`-complete relative to `𝒱` if `L ∈ NP` and every polynomially length-indexed `NP`
family many-one reduces to `L`. -/
def IsNPComplete (𝒱 : UniformVerifierClass) {inLen : Nat → Nat} (L : Family inLen) : Prop :=
  InNP 𝒱 L ∧ ∀ {inLen' : Nat → Nat} (_ : PolyBound inLen') (A : Family inLen'),
    InNP 𝒱 A → PolyManyOneReduces 𝒱 A L

/-- `InP` is closed under complementation. -/
theorem inP_compl {𝒱 : UniformVerifierClass} {inLen : Nat → Nat} {L : Family inLen}
    (h : InP 𝒱 L) : InP 𝒱 (familyCompl L) := by
  rcases h with ⟨V, hV, hspec⟩
  refine ⟨fun n x => !(V n x), 𝒱.closed_compl hV, fun n x => ?_⟩
  simp only [familyCompl, hspec n x, Bool.not_eq_true', Bool.not_eq_true]

/-- Mutual complement duality between `Σ_k^P` and `Π_k^P`. -/
theorem inSigmaK_compl_and_inPiK_compl (𝒱 : UniformVerifierClass) :
    ∀ (k : Nat) {inLen : Nat → Nat} (L : Family inLen),
      (InSigmaK 𝒱 k L → InPiK 𝒱 k (familyCompl L)) ∧
      (InPiK 𝒱 k L → InSigmaK 𝒱 k (familyCompl L))
  | 0, _, _ => ⟨inP_compl, inP_compl⟩
  | k + 1, _, L => by
      refine ⟨?_, ?_⟩
      · rintro ⟨w, R, hw, hR, hspec⟩
        refine ⟨w, familyCompl R, hw, (inSigmaK_compl_and_inPiK_compl 𝒱 k R).2 hR, fun n x => ?_⟩
        simp only [familyCompl, hspec n x, not_exists]
      · rintro ⟨w, R, hw, hR, hspec⟩
        refine ⟨w, familyCompl R, hw, (inSigmaK_compl_and_inPiK_compl 𝒱 k R).1 hR, fun n x => ?_⟩
        simp only [familyCompl, hspec n x, not_forall]

/-- Exact complement duality `L ∈ Π_k^P ↔ ¬L ∈ Σ_k^P`. -/
theorem inPiK_iff_inSigmaK_compl (𝒱 : UniformVerifierClass) (k : Nat)
    {inLen : Nat → Nat} (L : Family inLen) :
    InPiK 𝒱 k L ↔ InSigmaK 𝒱 k (familyCompl L) := by
  refine ⟨(inSigmaK_compl_and_inPiK_compl 𝒱 k L).2, fun h => ?_⟩
  have h1 := (inSigmaK_compl_and_inPiK_compl 𝒱 k (familyCompl L)).1 h
  rwa [familyCompl_involutive] at h1

/-- Exact complement duality `L ∈ Σ_k^P ↔ ¬L ∈ Π_k^P`. -/
theorem inSigmaK_iff_inPiK_compl (𝒱 : UniformVerifierClass) (k : Nat)
    {inLen : Nat → Nat} (L : Family inLen) :
    InSigmaK 𝒱 k L ↔ InPiK 𝒱 k (familyCompl L) := by
  refine ⟨(inSigmaK_compl_and_inPiK_compl 𝒱 k L).1, fun h => ?_⟩
  have h1 := (inSigmaK_compl_and_inPiK_compl 𝒱 k (familyCompl L)).2 h
  rwa [familyCompl_involutive] at h1

/-- Closure of `Σ_k^P` and `Π_k^P` under precomposition with any `PolyFn`. -/
theorem inSigmaK_precomp_and_inPiK_precomp (𝒱 : UniformVerifierClass) :
    ∀ (k : Nat) {inLen outLen : Nat → Nat}
      {f : (n : Nat) → (Fin (inLen n) → Bool) → (Fin (outLen n) → Bool)}
      (_ : 𝒱.PolyFn inLen outLen f) (L : Family outLen),
      (InSigmaK 𝒱 k L → InSigmaK 𝒱 k (fun n x => L n (f n x))) ∧
      (InPiK 𝒱 k L → InPiK 𝒱 k (fun n x => L n (f n x)))
  | 0, _, _, f, hf, _ =>
      ⟨fun ⟨V, hV, hspec⟩ => ⟨fun n x => V n (f n x), 𝒱.closed_precomp hf hV, fun n x => hspec n _⟩,
       fun ⟨V, hV, hspec⟩ => ⟨fun n x => V n (f n x), 𝒱.closed_precomp hf hV, fun n x => hspec n _⟩⟩
  | k + 1, _, _, f, hf, L => by
      refine ⟨?_, ?_⟩
      · rintro ⟨w, R, hw, hR, hspec⟩
        have hf' := 𝒱.polyFn_extendRight (aux := w) hf
        refine ⟨w, fun n z => R n (joinVec (f n (splitLeft z)) (splitRight z)), hw,
          (inSigmaK_precomp_and_inPiK_precomp 𝒱 k hf' R).2 hR, fun n x => ?_⟩
        simp only [splitLeft_joinVec, splitRight_joinVec, hspec n (f n x)]
      · rintro ⟨w, R, hw, hR, hspec⟩
        have hf' := 𝒱.polyFn_extendRight (aux := w) hf
        refine ⟨w, fun n z => R n (joinVec (f n (splitLeft z)) (splitRight z)), hw,
          (inSigmaK_precomp_and_inPiK_precomp 𝒱 k hf' R).1 hR, fun n x => ?_⟩
        simp only [splitLeft_joinVec, splitRight_joinVec, hspec n (f n x)]

/-- Closure of `InAM` under polynomial-time many-one reductions. -/
theorem inAM_of_polyManyOneReduces {𝒱 : UniformVerifierClass} {inLen₁ inLen₂ : Nat → Nat}
    {L₁ : Family inLen₁} {L₂ : Family inLen₂}
    (hRed : PolyManyOneReduces 𝒱 L₁ L₂) (hAM : InAM 𝒱 L₂) : InAM 𝒱 L₁ := by
  rcases hRed with ⟨f, hf, hred_spec⟩
  rcases hAM with ⟨m, k, P, hm, hk, hV, hDec⟩
  refine ⟨m, k, fun n => { V := fun x r y => (P n).V (f n x) r y }, hm, hk, ?_, fun n x => ?_⟩
  · have hf' := 𝒱.polyFn_extendRight (aux := fun n => m n + k n) hf
    have hpre := 𝒱.closed_precomp hf' hV
    convert hpre using 1
    funext n z
    simp only [splitLeft_joinVec, splitRight_joinVec]
  · rw [hred_spec n x]
    exact hDec n (f n x)

/-- Level inclusion `Σ_k^P ⊆ Π_{k+1}^P` via a dummy 0-bit universal quantifier. -/
theorem inSigmaK_subset_inPiK_succ {𝒱 : UniformVerifierClass} (k : Nat)
    {inLen : Nat → Nat} {L : Family inLen} (h : InSigmaK 𝒱 k L) :
    InPiK 𝒱 (k + 1) L := by
  refine ⟨fun _ => 0, fun n z => L n (splitLeft z), polyBound_const 0,
    (inSigmaK_precomp_and_inPiK_precomp 𝒱 k (𝒱.polyFn_splitLeft (polyBound_const 0)) L).1 h,
    fun n x => ?_⟩
  simp only [splitLeft_joinVec]
  exact ⟨fun hx _ => hx, fun hall => hall Fin.elim0⟩

/-- Level inclusion `Π_k^P ⊆ Σ_{k+1}^P` via a dummy 0-bit existential quantifier. -/
theorem inPiK_subset_inSigmaK_succ {𝒱 : UniformVerifierClass} (k : Nat)
    {inLen : Nat → Nat} {L : Family inLen} (h : InPiK 𝒱 k L) :
    InSigmaK 𝒱 (k + 1) L := by
  refine ⟨fun _ => 0, fun n z => L n (splitLeft z), polyBound_const 0,
    (inSigmaK_precomp_and_inPiK_precomp 𝒱 k (𝒱.polyFn_splitLeft (polyBound_const 0)) L).2 h,
    fun n x => ?_⟩
  simp only [splitLeft_joinVec]
  exact ⟨fun hx => ⟨Fin.elim0, hx⟩, fun ⟨_, hx⟩ => hx⟩

/-- Uniform BHZ quantifier-swapping lemma (`∃ · AM ⊆ AM`). -/
theorem bhz87_uniform_exists_am {𝒱 : UniformVerifierClass} {inLen w : Nat → Nat}
    {L : Family inLen} {R : Family (fun n => inLen n + w n)}
    (hw : PolyBound w) (hR : InAM 𝒱 R)
    (hspec : ∀ n x, L n x ↔ ∃ y : Fin (w n) → Bool, R n (joinVec x y)) :
    InAM 𝒱 L := by
  rcases hR with ⟨m, k, P, hm, hk, hV, hDec⟩
  let Ppair : ∀ n, AMProtocol ((Fin (inLen n) → Bool) × (Fin (w n) → Bool)) (m n) (k n) :=
    fun n => { V := fun xw r y => (P n).V (joinVec xw.1 xw.2) r y }
  have hVpair : 𝒱.Pred (fun n => (inLen n + w n) + (m n + k n))
      (fun n z =>
        (Ppair n).V (splitLeft (splitLeft z), splitRight (splitLeft z))
          (splitLeft (splitRight z)) (splitRight (splitRight z))) := by
    convert hV using 1
    funext n z
    simp only [Ppair, joinVec_split]
  have hVswap := 𝒱.closed_existsSwap Ppair hw hm hk hVpair
  have h6w : PolyBound (fun n => 2 * (6 * (w n + 2))) :=
    polyBound_mul (polyBound_const 2) (polyBound_mul (polyBound_const 6)
      (polyBound_add hw (polyBound_const 2)))
  refine ⟨fun n => 2 * (6 * (w n + 2)) * m n,
    fun n => w n + 2 * (6 * (w n + 2)) * k n,
    fun n => (Ppair n).existsSwap,
    polyBound_mul h6w hm, polyBound_add hw (polyBound_mul h6w hk), hVswap, fun n => ?_⟩
  have hDecPair : (Ppair n).Decides (fun xw => R n (joinVec xw.1 xw.2)) := by
    intro xw
    exact hDec n (joinVec xw.1 xw.2)
  have hSwapDec := bhz87_exists_am_decides (Ppair n) hDecPair
  intro x
  rw [hspec n x]
  exact hSwapDec x

/-- Uniform inclusion `MA ⊆ AM`. -/
theorem bhz87_uniform_ma_subseteq_am {𝒱 : UniformVerifierClass} {inLen : Nat → Nat}
    {L : Family inLen} (hMA : InMA 𝒱 L) : InAM 𝒱 L := by
  rcases hMA with ⟨k, m, P, hk, hm, hV, hDec⟩
  let Pidx : ∀ n, AMProtocol ((Fin (inLen n) → Bool) × (Fin (k n) → Bool)) (m n) 0 :=
    fun n => (P n).toIndexedAM
  have hVswap := 𝒱.closed_existsSwap Pidx hk hm (polyBound_const 0) hV
  have h6k : PolyBound (fun n => 2 * (6 * (k n + 2))) :=
    polyBound_mul (polyBound_const 2) (polyBound_mul (polyBound_const 6)
      (polyBound_add hk (polyBound_const 2)))
  refine ⟨fun n => 2 * (6 * (k n + 2)) * m n,
    fun n => k n + 2 * (6 * (k n + 2)) * 0,
    fun n => (Pidx n).existsSwap,
    polyBound_mul h6k hm, polyBound_add hk (polyBound_mul h6k (polyBound_const 0)),
    hVswap, fun n => bhz87_ma_subseteq_am (P n) (hDec n)⟩

/-- Uniform reverse Lautemann–Sipser inclusion (`AM ⊆ Π₂^P`). -/
theorem bhz87_uniform_am_subseteq_pi2 {𝒱 : UniformVerifierClass} {inLen : Nat → Nat}
    {L : Family inLen} (hAM : InAM 𝒱 L) : InPiK 𝒱 2 L := by
  rcases hAM with ⟨m, k, P, hm, hk, hV, hDec⟩
  have hVpi2 := 𝒱.closed_toPi2 P hm hk hV
  have hM : PolyBound (fun n => revLautCoins (m n)) :=
    polyBound_mul (polyBound_mul (polyBound_const 2)
      (polyBound_mul (polyBound_const 6) (polyBound_add hm (polyBound_const 12)))) hm
  have hK : PolyBound (fun n => revLautWit (m n) (k n)) :=
    polyBound_mul (polyBound_mul (polyBound_const 2)
      (polyBound_mul (polyBound_const 6) (polyBound_add hm (polyBound_const 12)))) hk
  have hS : PolyBound (fun n => revLautShifts (m n)) := polyBound_add hM (polyBound_const 1)
  refine ⟨fun n => revLautShifts (m n) * revLautCoins (m n),
    fun n xu => ∃ v : Fin (revLautCoins (m n) + revLautShifts (m n) * revLautWit (m n) (k n)) → Bool,
      (P n).toPi2.V (splitLeft xu) (splitRight xu) v = true,
    polyBound_mul hS hM, ?_, fun n x => ?_⟩
  · refine ⟨fun n => revLautCoins (m n) + revLautShifts (m n) * revLautWit (m n) (k n),
      fun n z => (P n).toPi2.V (splitLeft (splitLeft z)) (splitRight (splitLeft z)) (splitRight z) = true,
      polyBound_add hM (polyBound_mul hS hK), ⟨_, hVpi2, fun _ _ => Iff.rfl⟩, fun n xu => ?_⟩
    simp only [splitLeft_joinVec, splitRight_joinVec]
  · simp only [splitLeft_joinVec, splitRight_joinVec]
    exact bhz87_am_subseteq_pi2 (P n) (hDec n) x

/-- Merging two adjacent existential quantifiers preserves `Σ_k^P` for `k ≥ 1`. -/
theorem inSigmaK_merge_exists {𝒱 : UniformVerifierClass} {k : Nat}
    {inLen w : Nat → Nat} {L : Family inLen} {R : Family (fun n => inLen n + w n)}
    (hw : PolyBound w) (hR : InSigmaK 𝒱 (k + 1) R)
    (hspec : ∀ n x, L n x ↔ ∃ y : Fin (w n) → Bool, R n (joinVec x y)) :
    InSigmaK 𝒱 (k + 1) L := by
  rcases hR with ⟨w₂, Q, hw₂, hQ, hQspec⟩
  refine ⟨fun n => w n + w₂ n, fun n z => Q n (assocToLeft z),
    polyBound_add hw hw₂,
    (inSigmaK_precomp_and_inPiK_precomp 𝒱 k 𝒱.polyFn_assocToLeft Q).2 hQ, fun n x => ?_⟩
  rw [hspec n x]
  constructor
  · rintro ⟨y₁, hy₁⟩
    rcases (hQspec n (joinVec x y₁)).mp hy₁ with ⟨y₂, hy₂⟩
    refine ⟨joinVec y₁ y₂, ?_⟩
    simpa only [assocToLeft_joinVec] using hy₂
  · rintro ⟨y, hy⟩
    refine ⟨splitLeft y, (hQspec n (joinVec x (splitLeft y))).mpr ⟨splitRight y, ?_⟩⟩
    have hsplit : joinVec x y = joinVec x (joinVec (splitLeft y) (splitRight y)) := by
      rw [joinVec_split]
    rw [hsplit, assocToLeft_joinVec] at hy
    exact hy

/-- **Boppana–Håstad–Zachos Theorem 2.3 (Core Collapse Theorem):**
If every polynomially length-indexed `coNP` family belongs to `AM`, then the entire polynomial
hierarchy collapses to `Σ₂^P = Π₂^P = AM = coAM`. -/
theorem bhz87_conp_in_am_collapses_ph_core (𝒱 : UniformVerifierClass)
    (hCoNP : ∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InCoNP 𝒱 L → InAM 𝒱 L) :
    (∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InSigmaK 𝒱 2 L ↔ InAM 𝒱 L) ∧
    (∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InPiK 𝒱 2 L ↔ InSigmaK 𝒱 2 L) ∧
    (∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InCoAM 𝒱 L ↔ InAM 𝒱 L) ∧
    (∀ (k : Nat) {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      (InSigmaK 𝒱 k L → InSigmaK 𝒱 2 L) ∧ (InPiK 𝒱 k L → InPiK 𝒱 2 L)) ∧
    (∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InPH 𝒱 L ↔ InSigmaK 𝒱 2 L) := by
  have hS2_to_AM : ∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InSigmaK 𝒱 2 L → InAM 𝒱 L := by
    intro inLen hLen L hS2
    rcases hS2 with ⟨w, R, hw, hR, hspec⟩
    exact bhz87_uniform_exists_am hw (hCoNP (polyBound_add hLen hw) R hR) hspec
  have hS2_to_P2 : ∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InSigmaK 𝒱 2 L → InPiK 𝒱 2 L :=
    fun hLen L hS2 => bhz87_uniform_am_subseteq_pi2 (hS2_to_AM hLen L hS2)
  have hP2_to_S2 : ∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InPiK 𝒱 2 L → InSigmaK 𝒱 2 L := by
    intro inLen hLen L hP2
    have hcompS2 : InSigmaK 𝒱 2 (familyCompl L) := (inPiK_iff_inSigmaK_compl 𝒱 2 L).mp hP2
    have hcompP2 : InPiK 𝒱 2 (familyCompl L) := hS2_to_P2 hLen (familyCompl L) hcompS2
    exact (inSigmaK_iff_inPiK_compl 𝒱 2 L).mpr hcompP2
  have hS2_iff_AM : ∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InSigmaK 𝒱 2 L ↔ InAM 𝒱 L :=
    fun hLen L => ⟨hS2_to_AM hLen L, fun hAM => hP2_to_S2 hLen L (bhz87_uniform_am_subseteq_pi2 hAM)⟩
  have hP2_iff_S2 : ∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InPiK 𝒱 2 L ↔ InSigmaK 𝒱 2 L :=
    fun hLen L => ⟨hP2_to_S2 hLen L, hS2_to_P2 hLen L⟩
  have hCoAM_iff_AM : ∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InCoAM 𝒱 L ↔ InAM 𝒱 L := by
    intro inLen hLen L
    unfold InCoAM
    rw [← hS2_iff_AM hLen (familyCompl L), ← inPiK_iff_inSigmaK_compl 𝒱 2 L,
      hP2_iff_S2 hLen L, hS2_iff_AM hLen L]
  have hAll : ∀ (k : Nat) {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      (InSigmaK 𝒱 k L → InSigmaK 𝒱 2 L) ∧ (InPiK 𝒱 k L → InPiK 𝒱 2 L) := by
    intro k
    induction k with
    | zero =>
        intro inLen hLen L
        refine ⟨fun h => inPiK_subset_inSigmaK_succ 1 (inSigmaK_subset_inPiK_succ 0 h),
          fun h => inSigmaK_subset_inPiK_succ 1 (inPiK_subset_inSigmaK_succ 0 h)⟩
    | succ k ih =>
        intro inLen hLen L
        cases k with
        | zero =>
            refine ⟨fun h => hP2_to_S2 hLen L (inSigmaK_subset_inPiK_succ 1 h),
              fun h => hS2_to_P2 hLen L (inPiK_subset_inSigmaK_succ 1 h)⟩
        | succ k' =>
            have hS : ∀ {inLen' : Nat → Nat} (_ : PolyBound inLen') (L' : Family inLen'),
                InSigmaK 𝒱 (k' + 2) L' → InSigmaK 𝒱 2 L' := by
              rintro inLen' hLen' L' ⟨w, R, hw, hR, hspec⟩
              have hR_P2 : InPiK 𝒱 2 R := (ih (polyBound_add hLen' hw) R).2 hR
              have hR_S2 : InSigmaK 𝒱 2 R := hP2_to_S2 (polyBound_add hLen' hw) R hR_P2
              exact inSigmaK_merge_exists hw hR_S2 hspec
            have hP : InPiK 𝒱 (k' + 2) L → InPiK 𝒱 2 L := by
              intro h
              have hc : InSigmaK 𝒱 (k' + 2) (familyCompl L) :=
                (inPiK_iff_inSigmaK_compl 𝒱 (k' + 2) L).mp h
              have hc2 : InSigmaK 𝒱 2 (familyCompl L) := hS hLen (familyCompl L) hc
              exact (inPiK_iff_inSigmaK_compl 𝒱 2 L).mpr hc2
            exact ⟨hS hLen L, hP⟩
  have hPH : ∀ {inLen : Nat → Nat} (_ : PolyBound inLen) (L : Family inLen),
      InPH 𝒱 L ↔ InSigmaK 𝒱 2 L := by
    intro inLen hLen L
    exact ⟨fun ⟨k, hk⟩ => (hAll k hLen L).1 hk, fun h => ⟨2, h⟩⟩
  exact ⟨hS2_iff_AM, hP2_iff_S2, hCoAM_iff_AM, hAll, hPH⟩

/-! ## Section 2: Finite Simple Graphs and Exact Automorphism-Orbit Counting -/

/-- A decidable finite simple graph on vertex set `Fin n`, represented by a symmetric irreflexive
Boolean adjacency matrix. -/
@[ext]
structure FinGraph (n : Nat) where
  -- Boolean adjacency predicate.
  adj : Fin n → Fin n → Bool
  -- Symmetry of adjacency.
  symm : ∀ u v : Fin n, adj u v = adj v u
  -- Irreflexivity (no self-loops).
  loopless : ∀ u : Fin n, adj u u = false
  deriving DecidableEq

/-- `FinGraph n` is finite (embeds injectively into `Fin n → Fin n → Bool`). -/
instance instFintypeFinGraph (n : Nat) : Fintype (FinGraph n) :=
  Fintype.ofEquiv
    { adj : Fin n → Fin n → Bool // (∀ u v, adj u v = adj v u) ∧ (∀ u, adj u u = false) }
    { toFun := fun s => ⟨s.1, s.2.1, s.2.2⟩
      invFun := fun G => ⟨G.adj, G.symm, G.loopless⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Convert a `FinGraph n` to Mathlib's `SimpleGraph (Fin n)`. -/
def FinGraph.toSimpleGraph {n : Nat} (G : FinGraph n) : SimpleGraph (Fin n) where
  Adj u v := G.adj u v = true
  symm := ⟨fun u v h => by rw [G.symm]; exact h⟩
  loopless := ⟨fun u h => by rw [G.loopless] at h; exact Bool.false_ne_true h⟩

/-- `FinGraph.toSimpleGraph` is injective. -/
theorem FinGraph.toSimpleGraph_injective (n : Nat) :
    Function.Injective (FinGraph.toSimpleGraph (n := n)) := by
  intro G H hGH
  ext u v
  have hadj : G.adj u v = true ↔ H.adj u v = true := by
    have := congrArg (fun (K : SimpleGraph (Fin n)) => K.Adj u v) hGH
    exact eq_iff_iff.mp this
  cases h1 : G.adj u v <;> cases h2 : H.adj u v <;> simp_all

/-- Left action of vertex permutations `π : Equiv.Perm (Fin n)` on `FinGraph n`:
`(π • G).adj u v = G.adj (π⁻¹ u) (π⁻¹ v)`. -/
def permActGraph {n : Nat} (π : Equiv.Perm (Fin n)) (G : FinGraph n) : FinGraph n where
  adj u v := G.adj (π.symm u) (π.symm v)
  symm u v := G.symm (π.symm u) (π.symm v)
  loopless u := G.loopless (π.symm u)

/-- `MulAction (Equiv.Perm (Fin n)) (FinGraph n)` instance via `permActGraph`. -/
instance instMulActionPermFinGraph (n : Nat) : MulAction (Equiv.Perm (Fin n)) (FinGraph n) where
  smul := permActGraph
  one_smul G := by
    ext u v
    rfl
  mul_smul π₁ π₂ G := by
    ext u v
    rfl

/-- Graph isomorphism relation on `FinGraph n`: `G₀ ≅ G₁` iff some permutation carries `G₀` to `G₁`. -/
def GraphIso {n : Nat} (G₀ G₁ : FinGraph n) : Prop :=
  ∃ π : Equiv.Perm (Fin n), π • G₀ = G₁

/-- Decidability of `GraphIso` on finite graphs. -/
instance instDecidableGraphIso {n : Nat} (G₀ G₁ : FinGraph n) : Decidable (GraphIso G₀ G₁) := by
  unfold GraphIso
  infer_instance

/-- Reflexivity of `GraphIso`. -/
theorem graphIso_refl {n : Nat} (G : FinGraph n) : GraphIso G G :=
  ⟨1, one_smul _ G⟩

/-- Symmetry of `GraphIso`. -/
theorem graphIso_symm {n : Nat} {G₀ G₁ : FinGraph n} (h : GraphIso G₀ G₁) : GraphIso G₁ G₀ := by
  rcases h with ⟨π, rfl⟩
  exact ⟨π⁻¹, by rw [inv_smul_smul]⟩

/-- Transitivity of `GraphIso`. -/
theorem graphIso_trans {n : Nat} {G₀ G₁ G₂ : FinGraph n}
    (h₁ : GraphIso G₀ G₁) (h₂ : GraphIso G₁ G₂) : GraphIso G₀ G₂ := by
  rcases h₁ with ⟨π₁, rfl⟩
  rcases h₂ with ⟨π₂, rfl⟩
  exact ⟨π₂ * π₁, by rw [mul_smul]⟩

/-- Compatibility of `GraphIso` with adjacency-preserving vertex bijections on `SimpleGraph (Fin n)`. -/
theorem graphIso_iff_simpleGraph_iso {n : Nat} (G₀ G₁ : FinGraph n) :
    GraphIso G₀ G₁ ↔
      ∃ π : Equiv.Perm (Fin n), ∀ u v : Fin n,
        G₀.toSimpleGraph.Adj u v ↔ G₁.toSimpleGraph.Adj (π u) (π v) := by
  constructor
  · rintro ⟨π, rfl⟩
    refine ⟨π, fun u v => ?_⟩
    change G₀.adj u v = true ↔ G₀.adj (π.symm (π u)) (π.symm (π v)) = true
    simp
  · rintro ⟨π, hπ⟩
    refine ⟨π, ?_⟩
    ext u v
    have h := hπ (π.symm u) (π.symm v)
    simp only [Equiv.apply_symm_apply] at h
    change G₀.adj (π.symm u) (π.symm v) = G₁.adj u v
    cases h1 : G₀.adj (π.symm u) (π.symm v) <;> cases h2 : G₁.adj u v <;>
      simp_all [FinGraph.toSimpleGraph]

/-- Automorphism finset `Aut(G) = {π ∈ S_n | π • G = G}`. -/
def AutFinset {n : Nat} (G : FinGraph n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π • G = G)

/-- Isomorphism orbit finset `Orbit(G) = {H | G ≅ H}`. -/
def OrbitFinset {n : Nat} (G : FinGraph n) : Finset (FinGraph n) :=
  Finset.univ.filter (fun H : FinGraph n => GraphIso G H)

/-- Every fiber `{π | π • G = H}` for `H ∈ Orbit(G)` has exact cardinality `|Aut(G)|`. -/
theorem card_fiber_eq_card_aut {n : Nat} (G H : FinGraph n) (hIso : GraphIso G H) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π • G = H)).card = (AutFinset G).card := by
  rcases hIso with ⟨τ, rfl⟩
  refine Finset.card_bij (fun π _ => τ⁻¹ * π) ?_ ?_ ?_
  · intro π hπ
    have hπ' : π • G = τ • G := (Finset.mem_filter.mp hπ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [mul_smul, hπ', inv_smul_smul]
  · intro a _ b _ hab
    exact mul_left_cancel hab
  · intro σ hσ
    have hσ' : σ • G = G := (Finset.mem_filter.mp hσ).2
    refine ⟨τ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_mul_cancel_left τ σ⟩
    rw [mul_smul, hσ']

/-- Isomorphic graphs have automorphism groups of identical cardinality (via conjugation). -/
theorem card_aut_eq_of_iso {n : Nat} {G H : FinGraph n} (hIso : GraphIso G H) :
    (AutFinset H).card = (AutFinset G).card := by
  rcases hIso with ⟨τ, rfl⟩
  refine Finset.card_bij (fun σ _ => τ⁻¹ * σ * τ) ?_ ?_ ?_
  · intro σ hσ
    have hσ' : σ • (τ • G) = τ • G := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [mul_smul, mul_smul, hσ', inv_smul_smul]
  · intro a _ b _ hab
    exact mul_left_cancel (mul_right_cancel hab)
  · intro σ hσ
    have hσ' : σ • G = G := (Finset.mem_filter.mp hσ).2
    refine ⟨τ * σ * τ⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [mul_smul, mul_smul, inv_smul_smul, hσ']
    · rw [← mul_assoc, inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one]

/-- **Exact Orbit–Stabilizer Identity for Finite Simple Graphs:**
`|Orbit(G)| · |Aut(G)| = n!`. -/
theorem card_orbit_mul_card_aut_eq_factorial {n : Nat} (G : FinGraph n) :
    (OrbitFinset G).card * (AutFinset G).card = n.factorial := by
  have hsum :
      ∑ H ∈ OrbitFinset G, (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π • G = H)).card =
        Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← Finset.card_sigma]
    symm
    refine Finset.card_bij (fun π _ => ⟨π • G, π⟩) ?_ ?_ ?_
    · intro π _
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨π, rfl⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    · intro a _ b _ hab
      exact eq_of_heq (Sigma.mk.inj_iff.mp hab).2
    · rintro ⟨H, π⟩ hHπ
      have hact : π • G = H := (Finset.mem_filter.mp (Finset.mem_sigma.mp hHπ).2).2
      refine ⟨π, Finset.mem_univ _, ?_⟩
      cases hact
      rfl
  rw [Fintype.card_perm, Fintype.card_fin] at hsum
  calc
    (OrbitFinset G).card * (AutFinset G).card
        = ∑ _H ∈ OrbitFinset G, (AutFinset G).card := by
            rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ H ∈ OrbitFinset G,
          (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π • G = H)).card := by
            apply Finset.sum_congr rfl
            intro H hH
            exact (card_fiber_eq_card_aut G H (Finset.mem_filter.mp hH).2).symm
    _ = n.factorial := hsum

/-- Single-orbit automorphism-pair set `{(H, π) | H ≅ G ∧ π ∈ Aut(H)}`. -/
def orbitAutSet {n : Nat} (G : FinGraph n) : Finset (FinGraph n × Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun p : FinGraph n × Equiv.Perm (Fin n) => GraphIso G p.1 ∧ p.2 • p.1 = p.1)

/-- Exact cardinality of `orbitAutSet G` is always `n!`, independent of `|Aut(G)|`. -/
theorem card_orbitAutSet {n : Nat} (G : FinGraph n) :
    (orbitAutSet G).card = n.factorial := by
  have hbij :
      (orbitAutSet G).card =
        ((OrbitFinset G).sigma (fun H : FinGraph n => AutFinset H)).card := by
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hIso, hAut⟩
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIso⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAut⟩⟩
    · intro a _ b _ hab
      have h1 : a.1 = b.1 := congrArg Sigma.fst hab
      have h2 : a.2 = b.2 := eq_of_heq (Sigma.mk.inj_iff.mp hab).2
      exact Prod.ext h1 h2
    · rintro ⟨H, π⟩ hHπ
      have hIso : GraphIso G H := (Finset.mem_filter.mp (Finset.mem_sigma.mp hHπ).1).2
      have hAut : π • H = H := (Finset.mem_filter.mp (Finset.mem_sigma.mp hHπ).2).2
      exact ⟨(H, π), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIso, hAut⟩, rfl⟩
  rw [hbij, Finset.card_sigma]
  calc
    ∑ H ∈ OrbitFinset G, (AutFinset H).card
        = ∑ _H ∈ OrbitFinset G, (AutFinset G).card := by
            apply Finset.sum_congr rfl
            intro H hH
            exact card_aut_eq_of_iso (Finset.mem_filter.mp hH).2
    _ = (OrbitFinset G).card * (AutFinset G).card := by rw [Finset.sum_const, smul_eq_mul]
    _ = n.factorial := card_orbit_mul_card_aut_eq_factorial G

/-- The BHZ / Goldwasser–Sipser pair-set `S(G₀, G₁) = {(H, π) | (H ≅ G₀ ∨ H ≅ G₁) ∧ π ∈ Aut(H)}`. -/
def gniSet {n : Nat} (G₀ G₁ : FinGraph n) : Finset (FinGraph n × Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun p : FinGraph n × Equiv.Perm (Fin n) =>
    (GraphIso G₀ p.1 ∨ GraphIso G₁ p.1) ∧ p.2 • p.1 = p.1)

/-- Decomposition `gniSet G₀ G₁ = orbitAutSet G₀ ∪ orbitAutSet G₁`. -/
theorem gniSet_eq_union {n : Nat} (G₀ G₁ : FinGraph n) :
    gniSet G₀ G₁ = orbitAutSet G₀ ∪ orbitAutSet G₁ := by
  ext p
  simp only [gniSet, orbitAutSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- **Exact Non-Isomorphic Pair-Set Size:** when `G₀ ≇ G₁`, `|S(G₀, G₁)| = 2 · n!`. -/
theorem gniSet_card_of_not_iso {n : Nat} {G₀ G₁ : FinGraph n} (h : ¬ GraphIso G₀ G₁) :
    (gniSet G₀ G₁).card = 2 * n.factorial := by
  rw [gniSet_eq_union]
  have hdisj : Disjoint (orbitAutSet G₀) (orbitAutSet G₁) := by
    rw [Finset.disjoint_left]
    intro p hp₀ hp₁
    have h0 : GraphIso G₀ p.1 := (Finset.mem_filter.mp hp₀).2.1
    have h1 : GraphIso G₁ p.1 := (Finset.mem_filter.mp hp₁).2.1
    exact h (graphIso_trans h0 (graphIso_symm h1))
  rw [Finset.card_union_of_disjoint hdisj, card_orbitAutSet, card_orbitAutSet]
  ring

/-- **Exact Isomorphic Pair-Set Size:** when `G₀ ≅ G₁`, `|S(G₀, G₁)| = n!`. -/
theorem gniSet_card_of_iso {n : Nat} {G₀ G₁ : FinGraph n} (h : GraphIso G₀ G₁) :
    (gniSet G₀ G₁).card = n.factorial := by
  have heq : orbitAutSet G₁ = orbitAutSet G₀ := by
    ext p
    simp only [orbitAutSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, ha⟩ => ⟨graphIso_trans h h1, ha⟩,
           fun ⟨h0, ha⟩ => ⟨graphIso_trans (graphIso_symm h) h0, ha⟩⟩
  rw [gniSet_eq_union, heq, Finset.union_idempotent, card_orbitAutSet]

/-- `k`-fold Cartesian power `S(G₀, G₁)^k` used to amplify the factor-2 size gap to `2^k`. -/
def gniTupleSet {n : Nat} (k : Nat) (G₀ G₁ : FinGraph n) :
    Finset (Fin k → FinGraph n × Equiv.Perm (Fin n)) :=
  Fintype.piFinset (fun _ : Fin k => gniSet G₀ G₁)

/-- Exact size of `S(G₀, G₁)^k` for non-isomorphic graphs: `2^k · (n!)^k`. -/
theorem gniTupleSet_card_of_not_iso {n : Nat} (k : Nat) {G₀ G₁ : FinGraph n}
    (h : ¬ GraphIso G₀ G₁) :
    (gniTupleSet k G₀ G₁).card = 2 ^ k * (n.factorial) ^ k := by
  unfold gniTupleSet
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    gniSet_card_of_not_iso h, mul_pow]

/-- Exact size of `S(G₀, G₁)^k` for isomorphic graphs: `(n!)^k`. -/
theorem gniTupleSet_card_of_iso {n : Nat} (k : Nat) {G₀ G₁ : FinGraph n}
    (h : GraphIso G₀ G₁) :
    (gniTupleSet k G₀ G₁).card = (n.factorial) ^ k := by
  unfold gniTupleSet
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    gniSet_card_of_iso h]

/-! ## Section 3: Pairwise-Independent Affine Hashing over `𝔽₂` and Goldwasser–Sipser Set Lower Bound -/

/-- Recursive `𝔽₂` inner product `∑ⱼ (aⱼ ∧ zⱼ) mod 2` on `Fin d → Bool`. -/
def boolDot : {d : Nat} → (Fin d → Bool) → (Fin d → Bool) → Bool
  | 0, _, _ => false
  | _ + 1, a, z => xor (a 0 && z 0) (boolDot (Fin.tail a) (Fin.tail z))

/-- `boolDot` is linear in its second argument with respect to `xorVec`. -/
theorem boolDot_xorVec_right :
    ∀ {d : Nat} (a z₁ z₂ : Fin d → Bool),
      boolDot a (xorVec z₁ z₂) = xor (boolDot a z₁) (boolDot a z₂)
  | 0, _, _, _ => rfl
  | _ + 1, a, z₁, z₂ => by
      simp only [boolDot, xorVec]
      have htail : Fin.tail (xorVec z₁ z₂) = xorVec (Fin.tail z₁) (Fin.tail z₂) := rfl
      rw [htail, boolDot_xorVec_right (Fin.tail a) (Fin.tail z₁) (Fin.tail z₂)]
      cases a 0 <;> cases z₁ 0 <;> cases z₂ 0 <;>
        cases boolDot (Fin.tail a) (Fin.tail z₁) <;>
        cases boolDot (Fin.tail a) (Fin.tail z₂) <;> rfl

/-- Updating a single coordinate `j₀` of `a` to `!a j₀` flips `boolDot a z` whenever `z j₀ = true`. -/
theorem boolDot_update_flip :
    ∀ {d : Nat} (j₀ : Fin d) (a z : Fin d → Bool),
      z j₀ = true →
      boolDot (Function.update a j₀ (!(a j₀))) z = !(boolDot a z)
  | 0, j₀, _, _, _ => Fin.elim0 j₀
  | _ + 1, j₀, a, z, hz => by
      revert hz
      refine Fin.cases ?_ ?_ j₀
      · intro hz0
        simp only [boolDot, Function.update_self, hz0, Bool.and_true]
        have htail : Fin.tail (Function.update a 0 (!(a 0))) = Fin.tail a := by
          funext i
          simp [Fin.tail]
        rw [htail]
        cases a 0 <;> cases boolDot (Fin.tail a) (Fin.tail z) <;> rfl
      · intro j' hzj'
        simp only [boolDot, Function.update_of_ne (Fin.succ_ne_zero j').symm]
        have htail : Fin.tail (Function.update a j'.succ (!(a j'.succ))) =
            Function.update (Fin.tail a) j' (!(Fin.tail a j')) := by
          funext i
          by_cases hi : i = j'
          · rw [hi]; simp [Fin.tail]
          · simp [Fin.tail, Function.update_of_ne hi,
              Function.update_of_ne (fun h => hi (Fin.succ_inj.mp h))]
        rw [htail, boolDot_update_flip j' (Fin.tail a) (Fin.tail z) hzj']
        cases a 0 && z 0 <;> cases boolDot (Fin.tail a) (Fin.tail z) <;> rfl

/-- For any nonzero vector `z : Fin d → Bool`, exactly half (`2^(d-1)`) of all rows `a : Fin d → Bool`
satisfy `boolDot a z = false`. -/
theorem card_boolDot_eq_false {d : Nat} (z : Fin d → Bool) (j₀ : Fin d) (hz : z j₀ = true) :
    2 * (Finset.univ.filter (fun a : Fin d → Bool => boolDot a z = false)).card = 2 ^ d := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun a : Fin d → Bool => boolDot a z = false))
      (Finset.univ.filter (fun a : Fin d → Bool => boolDot a z = true)) := by
    rw [Finset.disjoint_filter]
    intro a _ h1 h2
    simp [h1] at h2
  have hunion :
      Finset.univ.filter (fun a : Fin d → Bool => boolDot a z = false) ∪
      Finset.univ.filter (fun a : Fin d → Bool => boolDot a z = true) = Finset.univ := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases boolDot a z <;> simp
  have heq_card :
      (Finset.univ.filter (fun a : Fin d → Bool => boolDot a z = false)).card =
      (Finset.univ.filter (fun a : Fin d → Bool => boolDot a z = true)).card := by
    refine Finset.card_bij (fun a _ => Function.update a j₀ (!(a j₀))) ?_ ?_ ?_
    · intro a ha
      have ha' : boolDot a z = false := (Finset.mem_filter.mp ha).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [boolDot_update_flip j₀ a z hz, ha']
      rfl
    · intro a _ b _ hab
      funext i
      by_cases hi : i = j₀
      · rw [hi]
        have h0 := congrFun hab j₀
        simp only [Function.update_self] at h0
        cases h1 : a j₀ <;> cases h2 : b j₀ <;> simp_all
      · have h1 := congrFun hab i
        simpa only [Function.update_of_ne hi] using h1
    · intro b hb
      have hb' : boolDot b z = true := (Finset.mem_filter.mp hb).2
      refine ⟨Function.update b j₀ (!(b j₀)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [boolDot_update_flip j₀ b z hz, hb']; rfl
      · funext i
        by_cases hi : i = j₀
        · rw [hi]; simp
        · simp [Function.update_of_ne hi]
  have htot :
      (Finset.univ.filter (fun a : Fin d → Bool => boolDot a z = false)).card +
      (Finset.univ.filter (fun a : Fin d → Bool => boolDot a z = true)).card = 2 ^ d := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_fin_bool]
  omega

/-- Affine hash function `h_{A, c}(z) = A z ⊕ c` mapping `Fin d → Bool` to `Fin b → Bool`. -/
def affineHash {b d : Nat} (A : Fin b → (Fin d → Bool)) (c : Fin b → Bool)
    (z : Fin d → Bool) : Fin b → Bool :=
  fun i => xor (boolDot (A i) z) (c i)

/-- **1-Wise Uniformity of `affineHash`:** for any fixed `z`, exactly `2^(b * d)` pairs `(A, c)`
satisfy `affineHash A c z = 0` (probability `1 / 2^b`). -/
theorem affineHash_uniform_zero {b d : Nat} (z : Fin d → Bool) :
    (Finset.univ.filter (fun Ac : (Fin b → Fin d → Bool) × (Fin b → Bool) =>
      affineHash Ac.1 Ac.2 z = fun _ => false)).card = (2 ^ d) ^ b := by
  have hbij :
      (Finset.univ.filter (fun Ac : (Fin b → Fin d → Bool) × (Fin b → Bool) =>
        affineHash Ac.1 Ac.2 z = fun _ => false)).card =
      (Finset.univ : Finset (Fin b → Fin d → Bool)).card := by
    refine Finset.card_bij (fun Ac _ => Ac.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro Ac₁ h₁ Ac₂ h₂ hEq
      have hz₁ := (Finset.mem_filter.mp h₁).2
      have hz₂ := (Finset.mem_filter.mp h₂).2
      refine Prod.ext hEq ?_
      funext i
      have hi₁ := congrFun hz₁ i
      have hi₂ := congrFun hz₂ i
      simp only [affineHash, hEq] at hi₁ hi₂
      cases h0 : boolDot (Ac₂.1 i) z <;> cases h1 : Ac₁.2 i <;> cases h2 : Ac₂.2 i <;> simp_all
    · intro A _
      refine ⟨(A, fun i => boolDot (A i) z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      funext i
      simp [affineHash]
  rw [hbij, Finset.card_univ, Fintype.card_fun, card_fin_bool, Fintype.card_fin]

/-- **2-Wise Pairwise Independence of `affineHash`:** for any `z₁ ≠ z₂`, the number of pairs `(A, c)`
mapping both `z₁` and `z₂` to `0` satisfies `(2^b)^2 * count = (2^(d+1))^b` (probability `1 / (2^b)^2`). -/
theorem affineHash_pairwise_zero {b d : Nat} {z₁ z₂ : Fin d → Bool} (hne : z₁ ≠ z₂) :
    2 ^ b * (Finset.univ.filter (fun Ac : (Fin b → Fin d → Bool) × (Fin b → Bool) =>
      affineHash Ac.1 Ac.2 z₁ = (fun _ => false) ∧
      affineHash Ac.1 Ac.2 z₂ = (fun _ => false))).card = (2 ^ d) ^ b := by
  have hex : ∃ j₀ : Fin d, xorVec z₁ z₂ j₀ = true := by
    by_contra hall
    push Not at hall
    apply hne
    funext j
    have hj := hall j
    simp only [xorVec] at hj
    cases h1 : z₁ j <;> cases h2 : z₂ j <;> simp_all
  rcases hex with ⟨j₀, hj₀⟩
  let RowZero := Finset.univ.filter (fun a : Fin d → Bool => boolDot a (xorVec z₁ z₂) = false)
  have hrow : 2 * RowZero.card = 2 ^ d := card_boolDot_eq_false (xorVec z₁ z₂) j₀ hj₀
  have hbij :
      (Finset.univ.filter (fun Ac : (Fin b → Fin d → Bool) × (Fin b → Bool) =>
        affineHash Ac.1 Ac.2 z₁ = (fun _ => false) ∧
        affineHash Ac.1 Ac.2 z₂ = (fun _ => false))).card =
      (Fintype.piFinset (fun _ : Fin b => RowZero)).card := by
    refine Finset.card_bij (fun Ac _ => Ac.1) ?_ ?_ ?_
    · intro Ac hAc
      rcases (Finset.mem_filter.mp hAc).2 with ⟨h1, h2⟩
      rw [Fintype.mem_piFinset]
      intro i
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [boolDot_xorVec_right]
      have hi1 := congrFun h1 i
      have hi2 := congrFun h2 i
      simp only [affineHash] at hi1 hi2
      cases hd1 : boolDot (Ac.1 i) z₁ <;> cases hd2 : boolDot (Ac.1 i) z₂ <;>
        cases hc : Ac.2 i <;> simp_all
    · intro Ac₁ h₁ Ac₂ h₂ hEq
      have hz₁ := (Finset.mem_filter.mp h₁).2.1
      have hz₂ := (Finset.mem_filter.mp h₂).2.1
      refine Prod.ext hEq ?_
      funext i
      have hi₁ := congrFun hz₁ i
      have hi₂ := congrFun hz₂ i
      simp only [affineHash, hEq] at hi₁ hi₂
      cases h0 : boolDot (Ac₂.1 i) z₁ <;> cases h1 : Ac₁.2 i <;> cases h2 : Ac₂.2 i <;> simp_all
    · intro A hA
      rw [Fintype.mem_piFinset] at hA
      refine ⟨(A, fun i => boolDot (A i) z₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
      · funext i
        simp [affineHash]
      · funext i
        have hAi : boolDot (A i) (xorVec z₁ z₂) = false := (Finset.mem_filter.mp (hA i)).2
        rw [boolDot_xorVec_right] at hAi
        simp only [affineHash]
        cases h1 : boolDot (A i) z₁ <;> cases h2 : boolDot (A i) z₂ <;> simp_all
  rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← mul_pow, hrow]

/-- Probability over uniform `(A, c)` that at least one element of `S` hashes to `0`. -/
def affineHitProb {b d : Nat} (S : Finset (Fin d → Bool)) : ℚ :=
  ((Finset.univ.filter (fun Ac : (Fin b → Fin d → Bool) × (Fin b → Bool) =>
      ∃ z ∈ S, affineHash Ac.1 Ac.2 z = fun _ => false)).card : ℚ) /
    (((2 : ℚ) ^ d) ^ b * (2 : ℚ) ^ b)

/-- **Goldwasser–Sipser Soundness (Union Bound):** `Pr[∃ z ∈ S, h(z) = 0] ≤ |S| / 2^b`. -/
theorem gs_affineHash_sound {b d : Nat} (S : Finset (Fin d → Bool)) :
    affineHitProb (b := b) S ≤ (S.card : ℚ) / (2 : ℚ) ^ b := by
  unfold affineHitProb
  have hsub :
      Finset.univ.filter (fun Ac : (Fin b → Fin d → Bool) × (Fin b → Bool) =>
        ∃ z ∈ S, affineHash Ac.1 Ac.2 z = fun _ => false) ⊆
      S.biUnion (fun z =>
        Finset.univ.filter (fun Ac : (Fin b → Fin d → Bool) × (Fin b → Bool) =>
          affineHash Ac.1 Ac.2 z = fun _ => false)) := by
    intro Ac hAc
    rcases (Finset.mem_filter.mp hAc).2 with ⟨z, hzS, hzero⟩
    exact Finset.mem_biUnion.mpr ⟨z, hzS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩⟩
  have hcard :
      (Finset.univ.filter (fun Ac : (Fin b → Fin d → Bool) × (Fin b → Bool) =>
        ∃ z ∈ S, affineHash Ac.1 Ac.2 z = fun _ => false)).card ≤
      S.card * (2 ^ d) ^ b := by
    calc
      (Finset.univ.filter (fun Ac : (Fin b → Fin d → Bool) × (Fin b → Bool) =>
          ∃ z ∈ S, affineHash Ac.1 Ac.2 z = fun _ => false)).card
          ≤ ∑ z ∈ S, (Finset.univ.filter (fun Ac : (Fin b → Fin d → Bool) × (Fin b → Bool) =>
              affineHash Ac.1 Ac.2 z = fun _ => false)).card :=
            le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      _ = ∑ _z ∈ S, (2 ^ d) ^ b := by
            apply Finset.sum_congr rfl
            intro z _
            exact affineHash_uniform_zero z
      _ = S.card * (2 ^ d) ^ b := by rw [Finset.sum_const, smul_eq_mul]
  have hden : (0 : ℚ) < ((2 : ℚ) ^ d) ^ b := by positivity
  have h2b : (0 : ℚ) < (2 : ℚ) ^ b := by positivity
  have hq :
      ((Finset.univ.filter (fun Ac : (Fin b → Fin d → Bool) × (Fin b → Bool) =>
        ∃ z ∈ S, affineHash Ac.1 Ac.2 z = fun _ => false)).card : ℚ) ≤
      (S.card : ℚ) * ((2 : ℚ) ^ d) ^ b := by
    exact_mod_cast hcard
  rw [div_le_div_iff₀ (mul_pos hden h2b) h2b]
  have hmul := mul_le_mul_of_nonneg_right hq (le_of_lt h2b)
  linarith

/-- Elementary finite Cauchy–Schwarz inequality over `ℚ`:
`(∑ x ∈ E, f x)^2 ≤ |E| * ∑ x ∈ E, (f x)^2`. -/
theorem finset_sq_sum_le_card_mul_sum_sq {α : Type} (E : Finset α) (f : α → ℚ) :
    (∑ x ∈ E, f x) ^ 2 ≤ (E.card : ℚ) * ∑ x ∈ E, (f x) ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ E, ∑ y ∈ E, (f x - f y) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp :
      ∑ x ∈ E, ∑ y ∈ E, (f x - f y) ^ 2 =
        2 * ((E.card : ℚ) * ∑ x ∈ E, (f x) ^ 2 - (∑ x ∈ E, f x) ^ 2) := by
    have hterm : ∀ x y : α, (f x - f y) ^ 2 = (f x) ^ 2 + (f y) ^ 2 - 2 * (f x * f y) := by
      intro x y; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- **Goldwasser–Sipser Completeness (Pairwise-Independent Second-Moment Bound):**
`|S| / (2^b + |S|) ≤ Pr[∃ z ∈ S, h(z) = 0]`. -/
theorem gs_affineHash_complete {b d : Nat} (S : Finset (Fin d → Bool)) :
    (S.card : ℚ) / ((2 : ℚ) ^ b + (S.card : ℚ)) ≤ affineHitProb (b := b) S := by
  let H := (Fin b → Fin d → Bool) × (Fin b → Bool)
  let Z : H → ℚ := fun Ac =>
    ((S.filter (fun z => affineHash Ac.1 Ac.2 z = fun _ => false)).card : ℚ)
  let E : Finset H := Finset.univ.filter (fun Ac : H =>
    ∃ z ∈ S, affineHash Ac.1 Ac.2 z = fun _ => false)
  let N : ℚ := ((2 : ℚ) ^ d) ^ b
  let M : ℚ := (2 : ℚ) ^ b
  have hNpos : 0 < N := by positivity
  have hMpos : 0 < M := by positivity
  have hsumZ : ∑ Ac : H, Z Ac = (S.card : ℚ) * N := by
    have hZ_sum : ∀ Ac : H,
        Z Ac = ∑ z ∈ S, (if affineHash Ac.1 Ac.2 z = fun _ => false then (1 : ℚ) else 0) := by
      intro Ac
      dsimp only [Z]
      rw [Finset.sum_boole]
    simp_rw [hZ_sum]
    rw [Finset.sum_comm]
    calc
      ∑ z ∈ S, ∑ Ac : H, (if affineHash Ac.1 Ac.2 z = fun _ => false then (1 : ℚ) else 0)
          = ∑ z ∈ S, ((Finset.univ.filter (fun Ac : H =>
              affineHash Ac.1 Ac.2 z = fun _ => false)).card : ℚ) := by
            apply Finset.sum_congr rfl
            intro z _
            rw [Finset.sum_boole]
      _ = ∑ _z ∈ S, N := by
            apply Finset.sum_congr rfl
            intro z _
            have hu := affineHash_uniform_zero (b := b) z
            dsimp only [N]
            exact_mod_cast hu
      _ = (S.card : ℚ) * N := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsumZ_E : ∑ Ac ∈ E, Z Ac = ∑ Ac : H, Z Ac := by
    apply Finset.sum_subset (Finset.subset_univ E)
    intro Ac _ hnotE
    have hnone : ∀ z ∈ S, affineHash Ac.1 Ac.2 z ≠ fun _ => false := by
      intro z hzS hz0
      exact hnotE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzS, hz0⟩)
    dsimp only [Z]
    have hemp : S.filter (fun z => affineHash Ac.1 Ac.2 z = fun _ => false) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact hnone
    rw [hemp, Finset.card_empty, Nat.cast_zero]
  have hsumZsq : ∑ Ac : H, (Z Ac) ^ 2 ≤ (S.card : ℚ) * N + (S.card : ℚ) ^ 2 * (N / M) := by
    have hsq_expand : ∀ Ac : H,
        (Z Ac) ^ 2 =
          ∑ z₁ ∈ S, ∑ z₂ ∈ S,
            (if affineHash Ac.1 Ac.2 z₁ = (fun _ => false) ∧
                affineHash Ac.1 Ac.2 z₂ = (fun _ => false) then (1 : ℚ) else 0) := by
      intro Ac
      have hZ_sum : Z Ac = ∑ z ∈ S,
          (if affineHash Ac.1 Ac.2 z = fun _ => false then (1 : ℚ) else 0) := by
        dsimp only [Z]
        rw [Finset.sum_boole]
      rw [sq, hZ_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z₂ _
      split_ifs <;> simp_all
    simp_rw [hsq_expand]
    rw [Finset.sum_comm]
    have hswap2 :
        ∑ z₁ ∈ S, ∑ Ac : H, ∑ z₂ ∈ S,
          (if affineHash Ac.1 Ac.2 z₁ = (fun _ => false) ∧
              affineHash Ac.1 Ac.2 z₂ = (fun _ => false) then (1 : ℚ) else 0) =
        ∑ z₁ ∈ S, ∑ z₂ ∈ S, ∑ Ac : H,
          (if affineHash Ac.1 Ac.2 z₁ = (fun _ => false) ∧
              affineHash Ac.1 Ac.2 z₂ = (fun _ => false) then (1 : ℚ) else 0) := by
      apply Finset.sum_congr rfl
      intro z₁ _
      rw [Finset.sum_comm]
    rw [hswap2]
    have hinner : ∀ z₁ ∈ S, ∀ z₂ ∈ S,
        ∑ Ac : H, (if affineHash Ac.1 Ac.2 z₁ = (fun _ => false) ∧
            affineHash Ac.1 Ac.2 z₂ = (fun _ => false) then (1 : ℚ) else 0) ≤
          (if z₁ = z₂ then N else N / M) := by
      intro z₁ _ z₂ _
      rw [Finset.sum_boole]
      split_ifs with heq
      · subst heq
        have hEqF :
            Finset.univ.filter (fun Ac : H =>
              affineHash Ac.1 Ac.2 z₁ = (fun _ => false) ∧
              affineHash Ac.1 Ac.2 z₁ = (fun _ => false)) =
            Finset.univ.filter (fun Ac : H =>
              affineHash Ac.1 Ac.2 z₁ = fun _ => false) := by
          ext Ac; simp
        rw [hEqF]
        have hu := affineHash_uniform_zero (b := b) z₁
        apply le_of_eq
        dsimp only [N]
        exact_mod_cast hu
      · have hp := affineHash_pairwise_zero (b := b) heq
        have hp_q : M * ((Finset.univ.filter (fun Ac : H =>
            affineHash Ac.1 Ac.2 z₁ = (fun _ => false) ∧
            affineHash Ac.1 Ac.2 z₂ = (fun _ => false))).card : ℚ) = N := by
          dsimp only [M, N]
          exact_mod_cast hp
        rw [le_div_iff₀ hMpos, mul_comm]
        exact le_of_eq hp_q
    calc
      ∑ z₁ ∈ S, ∑ z₂ ∈ S, ∑ Ac : H,
          (if affineHash Ac.1 Ac.2 z₁ = (fun _ => false) ∧
              affineHash Ac.1 Ac.2 z₂ = (fun _ => false) then (1 : ℚ) else 0)
          ≤ ∑ z₁ ∈ S, ∑ z₂ ∈ S, (if z₁ = z₂ then N else N / M) :=
            Finset.sum_le_sum (fun z₁ hz₁ => Finset.sum_le_sum (fun z₂ hz₂ => hinner z₁ hz₁ z₂ hz₂))
      _ ≤ ∑ z₁ ∈ S, ∑ z₂ ∈ S, ((if z₁ = z₂ then N else 0) + N / M) := by
            apply Finset.sum_le_sum
            intro z₁ _
            apply Finset.sum_le_sum
            intro z₂ _
            split_ifs
            · linarith [div_nonneg (le_of_lt hNpos) (le_of_lt hMpos)]
            · simp
      _ = (S.card : ℚ) * N + (S.card : ℚ) ^ 2 * (N / M) := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            have hdiag : ∑ z₁ ∈ S, ∑ z₂ ∈ S, (if z₁ = z₂ then N else 0) = (S.card : ℚ) * N := by
              have h1 : ∀ z₁ ∈ S, ∑ z₂ ∈ S, (if z₁ = z₂ then N else 0) = N := by
                intro z₁ hz₁
                rw [Finset.sum_ite_eq S z₁ (fun _ => N)]
                simp [hz₁]
              rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
            rw [hdiag]
            ring
  have hCS := finset_sq_sum_le_card_mul_sum_sq E Z
  have hEsq_le : ∑ Ac ∈ E, (Z Ac) ^ 2 ≤ ∑ Ac : H, (Z Ac) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  have hmain : ((S.card : ℚ) * N) ^ 2 ≤
      (E.card : ℚ) * ((S.card : ℚ) * N + (S.card : ℚ) ^ 2 * (N / M)) := by
    rw [hsumZ_E, hsumZ] at hCS
    exact le_trans hCS (mul_le_mul_of_nonneg_left (le_trans hEsq_le hsumZsq) (by positivity))
  unfold affineHitProb
  change (S.card : ℚ) / (M + (S.card : ℚ)) ≤ (E.card : ℚ) / (N * M)
  rw [div_le_div_iff₀ (by positivity) (mul_pos hNpos hMpos)]
  by_cases hS0 : S.card = 0
  · simp only [hS0, Nat.cast_zero, zero_mul, add_zero]
    positivity
  · have hSpos : (0 : ℚ) < (S.card : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
    have hfac : (S.card : ℚ) * N + (S.card : ℚ) ^ 2 * (N / M) =
        ((S.card : ℚ) * N / M) * (M + (S.card : ℚ)) := by
      field_simp [ne_of_gt hMpos]
    rw [hfac] at hmain
    have hmul : (S.card : ℚ) * N * ((S.card : ℚ) * (N * M)) ≤
        (S.card : ℚ) * N * ((E.card : ℚ) * (M + (S.card : ℚ))) := by
      have h1 : (S.card : ℚ) * N * ((S.card : ℚ) * (N * M)) = ((S.card : ℚ) * N) ^ 2 * M := by ring
      have h2 : (S.card : ℚ) * N * ((E.card : ℚ) * (M + (S.card : ℚ))) =
          ((E.card : ℚ) * (((S.card : ℚ) * N / M) * (M + (S.card : ℚ)))) * M := by
        field_simp [ne_of_gt hMpos]
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right hmain (le_of_lt hMpos)
    exact le_of_mul_le_mul_left hmul (mul_pos hSpos hNpos)

/-! ## Section 4: Permutation-Matrix Codec and Explicit `AM` Protocol for `GNI` -/

/-- Bit-vector encoding of a `FinGraph n` into `Fin (n * n) → Bool`. -/
def encodeFinGraph {n : Nat} (G : FinGraph n) : Fin (n * n) → Bool :=
  fun idx => G.adj (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- `encodeFinGraph` is injective. -/
theorem encodeFinGraph_injective (n : Nat) : Function.Injective (encodeFinGraph (n := n)) := by
  intro G₁ G₂ h
  ext u v
  have huv := congrFun h (finProdFinEquiv (u, v))
  simpa only [encodeFinGraph, Equiv.symm_apply_apply] using huv

/-- Bit-vector encoding of a permutation `π : Equiv.Perm (Fin n)` via its `n × n` permutation matrix. -/
def encodePerm {n : Nat} (π : Equiv.Perm (Fin n)) : Fin (n * n) → Bool :=
  fun idx => decide (π (finProdFinEquiv.symm idx).1 = (finProdFinEquiv.symm idx).2)

/-- `encodePerm` is injective. -/
theorem encodePerm_injective (n : Nat) : Function.Injective (encodePerm (n := n)) := by
  intro π₁ π₂ h
  apply Equiv.ext
  intro u
  have hu := congrFun h (finProdFinEquiv (u, π₁ u))
  simp only [encodePerm, Equiv.symm_apply_apply, decide_true] at hu
  exact (decide_eq_true_eq.mp hu.symm).symm

/-- Injective bit-vector encoding of `(H, π) : FinGraph n × Equiv.Perm (Fin n)` into `2 * (n * n)` bits. -/
def encodeGNIElement {n : Nat} (p : FinGraph n × Equiv.Perm (Fin n)) :
    Fin (n * n + n * n) → Bool :=
  joinVec (encodeFinGraph p.1) (encodePerm p.2)

/-- `encodeGNIElement` is injective. -/
theorem encodeGNIElement_injective (n : Nat) :
    Function.Injective (encodeGNIElement (n := n)) := by
  intro p₁ p₂ h
  have h1 : encodeFinGraph p₁.1 = encodeFinGraph p₂.1 := by
    have := congrArg splitLeft h
    simpa only [encodeGNIElement, splitLeft_joinVec] using this
  have h2 : encodePerm p₁.2 = encodePerm p₂.2 := by
    have := congrArg splitRight h
    simpa only [encodeGNIElement, splitRight_joinVec] using this
  exact Prod.ext (encodeFinGraph_injective n h1) (encodePerm_injective n h2)

/-- Bit-length `5 * (n² + n²)` of a 5-tuple in `S(G₀, G₁)^5`. -/
abbrev gniElemBits (n : Nat) : Nat := n * n + n * n

/-- Bit-length of an encoded 5-tuple in `S(G₀, G₁)^5`. -/
abbrev gniTupleBits (n : Nat) : Nat := 5 * gniElemBits n

/-- Injective encoding of a 5-tuple in `(FinGraph n × Equiv.Perm (Fin n))^5` into `gniTupleBits n` bits. -/
def encodeGNITuple {n : Nat} (zs : Fin 5 → FinGraph n × Equiv.Perm (Fin n)) :
    Fin (gniTupleBits n) → Bool :=
  flattenVec (fun i => encodeGNIElement (zs i))

/-- `encodeGNITuple` is injective. -/
theorem encodeGNITuple_injective (n : Nat) : Function.Injective (encodeGNITuple (n := n)) := by
  intro zs₁ zs₂ h
  have h' := congrArg (unflattenVec (t := 5) (m := gniElemBits n)) h
  simp only [encodeGNITuple, unflattenVec_flattenVec] at h'
  funext i
  exact encodeGNIElement_injective n (congrFun h' i)

/-- Hash output dimension `b = ⌊log₂(4 · (n!)^5 - 1)⌋ + 1` satisfying `4 (n!)^5 ≤ 2^b < 8 (n!)^5`. -/
def gniHashBits (n : Nat) : Nat :=
  Nat.log 2 (4 * (n.factorial) ^ 5 - 1) + 1

/-- Factorial upper bound `n! ≤ 2^(n²)` for every `n : Nat`. -/
theorem factorial_le_two_pow_sq : ∀ n : Nat, n.factorial ≤ 2 ^ (n * n)
  | 0 => by decide
  | n + 1 => by
      have ih := factorial_le_two_pow_sq n
      have hlin : n + 1 ≤ 2 ^ (2 * n + 1) := by
        have hlt : n < 2 ^ n := Nat.lt_two_pow_self
        have hpow : 2 ^ n ≤ 2 ^ (2 * n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      calc
        (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
        _ ≤ 2 ^ (2 * n + 1) * 2 ^ (n * n) := Nat.mul_le_mul hlin ih
        _ = 2 ^ (2 * n + 1 + n * n) := (pow_add 2 _ _).symm
        _ = 2 ^ ((n + 1) * (n + 1)) := by congr 1; ring

/-- Lower bound `4 · (n!)^5 ≤ 2^(gniHashBits n)` for every `n : Nat`. -/
theorem gniHashBits_lower (n : Nat) :
    4 * (n.factorial) ^ 5 ≤ 2 ^ gniHashBits n := by
  unfold gniHashBits
  have hpos : 0 < (n.factorial) ^ 5 := pow_pos (Nat.factorial_pos n) 5
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (4 * (n.factorial) ^ 5 - 1)
  omega

/-- Strict upper bound `2^(gniHashBits n) < 8 · (n!)^5` for every `n : Nat`. -/
theorem gniHashBits_upper (n : Nat) :
    2 ^ gniHashBits n < 8 * (n.factorial) ^ 5 := by
  unfold gniHashBits
  have hpos : 0 < (n.factorial) ^ 5 := pow_pos (Nat.factorial_pos n) 5
  have hne : 4 * (n.factorial) ^ 5 - 1 ≠ 0 := by omega
  have hle := Nat.pow_log_le_self 2 hne
  rw [pow_succ]
  omega

/-- Explicit quadratic upper bound `gniHashBits n ≤ 5 n² + 3` (`PolyBound gniHashBits`). -/
theorem gniHashBits_le (n : Nat) : gniHashBits n ≤ 5 * (n * n) + 3 := by
  unfold gniHashBits
  have hfac : (n.factorial) ^ 5 ≤ 2 ^ (5 * (n * n)) := by
    calc
      (n.factorial) ^ 5 ≤ (2 ^ (n * n)) ^ 5 := Nat.pow_le_pow_left (factorial_le_two_pow_sq n) 5
      _ = 2 ^ (5 * (n * n)) := by rw [← pow_mul, Nat.mul_comm]
  have h4 : 4 * (n.factorial) ^ 5 - 1 < 2 ^ (5 * (n * n) + 2) := by
    have hpos : 0 < (n.factorial) ^ 5 := pow_pos (Nat.factorial_pos n) 5
    have hpow : 2 ^ (5 * (n * n) + 2) = 4 * 2 ^ (5 * (n * n)) := by rw [pow_add]; ring
    omega
  have hlog : Nat.log 2 (4 * (n.factorial) ^ 5 - 1) ≤ 5 * (n * n) + 2 := by
    exact Nat.le_of_lt (Nat.log_lt_of_lt_pow (by
      have hpos : 0 < (n.factorial) ^ 5 := pow_pos (Nat.factorial_pos n) 5
      omega) h4)
  omega

/-- `gniHashBits` is polynomially bounded. -/
theorem polyBound_gniHashBits : PolyBound gniHashBits := by
  refine ⟨8, 2, fun n => ?_⟩
  have h := gniHashBits_le n
  nlinarith

/-- Decidable check that an `(n * n)`-bit vector encodes a valid `FinGraph n` adjacency matrix. -/
def isValidGraphBits {n : Nat} (g : Fin (n * n) → Bool) : Bool :=
  decide ((∀ u v : Fin n, g (finProdFinEquiv (u, v)) = g (finProdFinEquiv (v, u))) ∧
    (∀ u : Fin n, g (finProdFinEquiv (u, u)) = false))

/-- Decidable check that an `(n * n)`-bit vector encodes a valid permutation matrix on `Fin n`. -/
def isValidPermBits {n : Nat} (p : Fin (n * n) → Bool) : Bool :=
  decide ((∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => p (finProdFinEquiv (u, v)) = true)).card = 1) ∧
    (∀ v : Fin n, (Finset.univ.filter (fun u : Fin n => p (finProdFinEquiv (u, v)) = true)).card = 1))

/-- Decidable matrix-action check: permutation matrix `p` maps graph matrix `g₁` to graph matrix `g₂`. -/
def permBitsMapsGraph {n : Nat} (p g₁ g₂ : Fin (n * n) → Bool) : Bool :=
  decide (∀ u v u' v' : Fin n,
    p (finProdFinEquiv (u, u')) = true →
    p (finProdFinEquiv (v, v')) = true →
    g₁ (finProdFinEquiv (u, v)) = g₂ (finProdFinEquiv (u', v')))

/-- A valid graph bit-vector decodes uniquely to a `FinGraph n`. -/
theorem exists_finGraph_of_isValidGraphBits {n : Nat} {g : Fin (n * n) → Bool}
    (hg : isValidGraphBits g = true) :
    ∃ G : FinGraph n, encodeFinGraph G = g := by
  simp only [isValidGraphBits, decide_eq_true_eq] at hg
  refine ⟨{ adj := fun u v => g (finProdFinEquiv (u, v)), symm := hg.1, loopless := hg.2 }, ?_⟩
  funext idx
  dsimp only [encodeFinGraph]
  rw [Prod.mk.eta, Equiv.apply_symm_apply]

/-- Every `FinGraph n` satisfies `isValidGraphBits (encodeFinGraph G) = true`. -/
theorem isValidGraphBits_encodeFinGraph {n : Nat} (G : FinGraph n) :
    isValidGraphBits (encodeFinGraph G) = true := by
  simp only [isValidGraphBits, encodeFinGraph, Equiv.symm_apply_apply, decide_eq_true_eq]
  exact ⟨G.symm, G.loopless⟩

/-- Every `Equiv.Perm (Fin n)` satisfies `isValidPermBits (encodePerm π) = true`. -/
theorem isValidPermBits_encodePerm {n : Nat} (π : Equiv.Perm (Fin n)) :
    isValidPermBits (encodePerm π) = true := by
  simp only [isValidPermBits, encodePerm, Equiv.symm_apply_apply, decide_eq_true_eq]
  refine ⟨fun u => ?_, fun v => ?_⟩
  · have hEq : Finset.univ.filter (fun v : Fin n => π u = v) = {π u} := by
      ext v; simp [eq_comm]
    rw [hEq, Finset.card_singleton]
  · have hEq : Finset.univ.filter (fun u : Fin n => π u = v) = {π.symm v} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
    rw [hEq, Finset.card_singleton]

/-- A valid permutation-matrix bit-vector decodes to an `Equiv.Perm (Fin n)`. -/
theorem exists_perm_of_isValidPermBits {n : Nat} {p : Fin (n * n) → Bool}
    (hp : isValidPermBits p = true) :
    ∃ π : Equiv.Perm (Fin n), encodePerm π = p := by
  classical
  simp only [isValidPermBits, decide_eq_true_eq] at hp
  have hrow : ∀ u : Fin n, ∃! v : Fin n, p (finProdFinEquiv (u, v)) = true := by
    intro u
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (hp.1 u)
    refine ⟨v, ?_, ?_⟩
    · have hmem : v ∈ Finset.univ.filter (fun v' : Fin n => p (finProdFinEquiv (u, v')) = true) := by
        rw [hv]; exact Finset.mem_singleton_self v
      exact (Finset.mem_filter.mp hmem).2
    · intro w hw
      have hmem : w ∈ Finset.univ.filter (fun v' : Fin n => p (finProdFinEquiv (u, v')) = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      rw [hv, Finset.mem_singleton] at hmem
      exact hmem
  have hcol : ∀ v : Fin n, ∃! u : Fin n, p (finProdFinEquiv (u, v)) = true := by
    intro v
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hp.2 v)
    refine ⟨u, ?_, ?_⟩
    · have hmem : u ∈ Finset.univ.filter (fun u' : Fin n => p (finProdFinEquiv (u', v)) = true) := by
        rw [hu]; exact Finset.mem_singleton_self u
      exact (Finset.mem_filter.mp hmem).2
    · intro w hw
      have hmem : w ∈ Finset.univ.filter (fun u' : Fin n => p (finProdFinEquiv (u', v)) = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      rw [hu, Finset.mem_singleton] at hmem
      exact hmem
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun u => (hrow u).choose
      invFun := fun v => (hcol v).choose
      left_inv := fun u => (hcol ((hrow u).choose)).choose_spec.2 u (hrow u).choose_spec.1 |>.symm
      right_inv := fun v => (hrow ((hcol v).choose)).choose_spec.2 v (hcol v).choose_spec.1 |>.symm }
  refine ⟨π, ?_⟩
  funext idx
  rcases Equiv.surjective finProdFinEquiv idx with ⟨⟨u, v⟩, rfl⟩
  simp only [encodePerm, Equiv.symm_apply_apply]
  cases hval : p (finProdFinEquiv (u, v))
  · simp only [decide_eq_false_iff_not]
    intro hEq
    have htrue : p (finProdFinEquiv (u, π u)) = true := (hrow u).choose_spec.1
    rw [hEq, hval] at htrue
    exact Bool.false_ne_true htrue
  · simp only [decide_eq_true_eq]
    exact ((hrow u).choose_spec.2 v hval).symm

/-- `permBitsMapsGraph` on encoded permutations and graphs agrees exactly with `π • G₁ = G₂`. -/
theorem permBitsMapsGraph_encode_iff {n : Nat} (π : Equiv.Perm (Fin n)) (G₁ G₂ : FinGraph n) :
    permBitsMapsGraph (encodePerm π) (encodeFinGraph G₁) (encodeFinGraph G₂) = true ↔
      π • G₁ = G₂ := by
  simp only [permBitsMapsGraph, encodePerm, encodeFinGraph, Equiv.symm_apply_apply,
    decide_eq_true_eq]
  constructor
  · intro h
    ext u' v'
    have := h (π.symm u') (π.symm v') u' v' (by simp) (by simp)
    exact this
  · rintro rfl u v u' v' hu hv
    subst hu hv
    change G₁.adj u v = G₁.adj (π.symm (π u)) (π.symm (π v))
    simp

/-- Arthur coin bit-length `b * d + b` for the Goldwasser–Sipser `GNI` protocol on `n`-vertex graphs. -/
abbrev gniCoinBits (n : Nat) : Nat := gniHashBits n * gniTupleBits n + gniHashBits n

/-- Merlin witness-block bit-length per tuple coordinate: `(H, π, τ, bit)`. -/
abbrev gniCoordWitBits (n : Nat) : Nat := gniElemBits n + (n * n + 1)

/-- Merlin total witness bit-length `5 * (3 n² + 1)` for `gniAMProtocol n`. -/
abbrev gniWitBits (n : Nat) : Nat := 5 * gniCoordWitBits n

/-- Polynomial upper bound on Arthur's coin length `gniCoinBits`. -/
theorem polyBound_gniCoinBits : PolyBound gniCoinBits :=
  polyBound_add
    (polyBound_mul polyBound_gniHashBits
      (polyBound_mul (polyBound_const 5)
        (polyBound_add (polyBound_mul polyBound_id polyBound_id)
          (polyBound_mul polyBound_id polyBound_id))))
    polyBound_gniHashBits

/-- Polynomial upper bound on Merlin's witness length `gniWitBits`. -/
theorem polyBound_gniWitBits : PolyBound gniWitBits :=
  polyBound_mul (polyBound_const 5)
    (polyBound_add
      (polyBound_add (polyBound_mul polyBound_id polyBound_id)
        (polyBound_mul polyBound_id polyBound_id))
      (polyBound_add (polyBound_mul polyBound_id polyBound_id) (polyBound_const 1)))

/-- **Explicit Goldwasser–Sipser / BHZ `AMProtocol` for Graph Non-Isomorphism (`gniAMProtocol`):**
Arthur sends an affine hash `(A, c) : {0,1}^{10 n²} → {0,1}^{b(n)}` and Merlin responds with a
5-tuple of `(Hᵢ, πᵢ) ∈ S(G₀, G₁)` plus explicit isomorphism witnesses `(τᵢ, bᵢ)` satisfying
`A · encode(H, π) ⊕ c = 0`. -/
def gniAMProtocol (n : Nat) :
    AMProtocol (FinGraph n × FinGraph n) (gniCoinBits n) (gniWitBits n) where
  V Gpair r y :=
    let A := unflattenVec (t := gniHashBits n) (m := gniTupleBits n) (splitLeft r)
    let c := splitRight (a := gniHashBits n * gniTupleBits n) (b := gniHashBits n) r
    let coords := unflattenVec (t := 5) (m := gniCoordWitBits n) y
    let elemBits : Fin 5 → Fin (gniElemBits n) → Bool := fun i => splitLeft (coords i)
    let hashOk : Bool :=
      decide (affineHash A c (flattenVec elemBits) = fun _ => false)
    let coordsOk : Bool :=
      decide (∀ i : Fin 5,
        let Hbits := splitLeft (a := n * n) (b := n * n) (elemBits i)
        let πbits := splitRight (a := n * n) (b := n * n) (elemBits i)
        let aux := splitRight (a := gniElemBits n) (b := n * n + 1) (coords i)
        let τbits := splitLeft (a := n * n) (b := 1) aux
        let bit := (splitRight (a := n * n) (b := 1) aux) 0
        let srcBits := if bit then encodeFinGraph Gpair.2 else encodeFinGraph Gpair.1
        isValidGraphBits Hbits = true ∧
        isValidPermBits πbits = true ∧
        isValidPermBits τbits = true ∧
        permBitsMapsGraph τbits srcBits Hbits = true ∧
        permBitsMapsGraph πbits Hbits Hbits = true)
    hashOk && coordsOk

/-- Acceptance of `gniAMProtocol n` on coins `r = (A, c)` is equivalent to `affineHash A c` mapping
some encoded element of `gniTupleSet 5 G₀ G₁` to `0`. -/
theorem gniAMProtocol_accepts_iff (n : Nat) (G₀ G₁ : FinGraph n) (r : Fin (gniCoinBits n) → Bool) :
    (gniAMProtocol n).accepts (G₀, G₁) r = true ↔
      ∃ z ∈ (gniTupleSet 5 G₀ G₁).image (encodeGNITuple (n := n)),
        affineHash (unflattenVec (t := gniHashBits n) (m := gniTupleBits n) (splitLeft r))
          (splitRight (a := gniHashBits n * gniTupleBits n) (b := gniHashBits n) r) z =
          fun _ => false := by
  unfold AMProtocol.accepts gniAMProtocol
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨y, hhash, hcoords⟩
    let coords := unflattenVec (t := 5) (m := gniCoordWitBits n) y
    let elemBits : Fin 5 → Fin (gniElemBits n) → Bool := fun i => splitLeft (coords i)
    have hdec : ∀ i : Fin 5,
        ∃ p : FinGraph n × Equiv.Perm (Fin n),
          encodeGNIElement p = elemBits i ∧ p ∈ gniSet G₀ G₁ := by
      intro i
      rcases hcoords i with ⟨hH, hπ, hτ, hmapτ, hmapπ⟩
      obtain ⟨H, hHeq⟩ := exists_finGraph_of_isValidGraphBits hH
      obtain ⟨π, hπeq⟩ := exists_perm_of_isValidPermBits hπ
      obtain ⟨τ, hτeq⟩ := exists_perm_of_isValidPermBits hτ
      rw [← hHeq, ← hπeq] at hmapπ
      rw [← hHeq, ← hτeq] at hmapτ
      have hAut : π • H = H := (permBitsMapsGraph_encode_iff π H H).mp hmapπ
      have hIso : GraphIso G₀ H ∨ GraphIso G₁ H := by
        cases hb : (splitRight (a := n * n) (b := 1)
            (splitRight (a := gniElemBits n) (b := n * n + 1) (coords i))) 0
        · change permBitsMapsGraph (encodePerm τ)
              (if (splitRight (a := n * n) (b := 1)
                (splitRight (a := gniElemBits n) (b := n * n + 1) (coords i))) 0 = true
               then encodeFinGraph G₁ else encodeFinGraph G₀)
              (encodeFinGraph H) = true at hmapτ
          rw [hb] at hmapτ
          exact Or.inl ⟨τ, (permBitsMapsGraph_encode_iff τ G₀ H).mp hmapτ⟩
        · change permBitsMapsGraph (encodePerm τ)
              (if (splitRight (a := n * n) (b := 1)
                (splitRight (a := gniElemBits n) (b := n * n + 1) (coords i))) 0 = true
               then encodeFinGraph G₁ else encodeFinGraph G₀)
              (encodeFinGraph H) = true at hmapτ
          rw [hb] at hmapτ
          exact Or.inr ⟨τ, (permBitsMapsGraph_encode_iff τ G₁ H).mp hmapτ⟩
      refine ⟨(H, π), ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIso, hAut⟩⟩
      unfold encodeGNIElement
      rw [hHeq, hπeq, joinVec_split]
    let zs : Fin 5 → FinGraph n × Equiv.Perm (Fin n) := fun i => (hdec i).choose
    refine ⟨encodeGNITuple zs, Finset.mem_image.mpr ⟨zs, ?_, rfl⟩, ?_⟩
    · rw [gniTupleSet, Fintype.mem_piFinset]
      exact fun i => (hdec i).choose_spec.2
    · have hflat : encodeGNITuple zs = flattenVec elemBits := by
        unfold encodeGNITuple
        congr 1
        funext i
        exact (hdec i).choose_spec.1
      rw [hflat]
      exact hhash
  · rintro ⟨z, hzImg, hzero⟩
    rcases Finset.mem_image.mp hzImg with ⟨zs, hzs, rfl⟩
    rw [gniTupleSet, Fintype.mem_piFinset] at hzs
    have hcoordWit : ∀ i : Fin 5,
        ∃ (τ : Equiv.Perm (Fin n)) (bit : Bool),
          τ • (if bit then G₁ else G₀) = (zs i).1 := by
      intro i
      rcases (Finset.mem_filter.mp (hzs i)).2.1 with ⟨τ, hτ⟩ | ⟨τ, hτ⟩
      · exact ⟨τ, false, hτ⟩
      · exact ⟨τ, true, hτ⟩
    let coords : Fin 5 → Fin (gniCoordWitBits n) → Bool := fun i =>
      joinVec (encodeGNIElement (zs i))
        (joinVec (encodePerm (hcoordWit i).choose) (fun _ => (hcoordWit i).choose_spec.choose))
    refine ⟨flattenVec coords, ?_, ?_⟩
    · have heq : (fun i => splitLeft (unflattenVec (t := 5) (m := gniCoordWitBits n)
          (flattenVec coords) i)) = (fun i => encodeGNIElement (zs i)) := by
        funext i
        simp [coords]
      rw [heq]
      exact hzero
    · intro i
      simp only [unflattenVec_flattenVec, coords, splitLeft_joinVec, splitRight_joinVec,
        encodeGNIElement]
      refine ⟨isValidGraphBits_encodeFinGraph (zs i).1,
        isValidPermBits_encodePerm (zs i).2,
        isValidPermBits_encodePerm (hcoordWit i).choose, ?_, ?_⟩
      · have hact := (hcoordWit i).choose_spec.choose_spec
        cases hb : (hcoordWit i).choose_spec.choose
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hact ⊢
          exact (permBitsMapsGraph_encode_iff _ G₀ (zs i).1).mpr hact
        · simp only [hb, ↓reduceIte] at hact ⊢
          exact (permBitsMapsGraph_encode_iff _ G₁ (zs i).1).mpr hact
      · exact (permBitsMapsGraph_encode_iff (zs i).2 (zs i).1 (zs i).1).mpr
          (Finset.mem_filter.mp (hzs i)).2.2

/-- Exact equality between `(gniAMProtocol n).acceptProb (G₀, G₁)` and
`affineHitProb ((gniTupleSet 5 G₀ G₁).image encodeGNITuple)`. -/
theorem gniAMProtocol_acceptProb_eq (n : Nat) (G₀ G₁ : FinGraph n) :
    (gniAMProtocol n).acceptProb (G₀, G₁) =
      affineHitProb (b := gniHashBits n)
        ((gniTupleSet 5 G₀ G₁).image (encodeGNITuple (n := n))) := by
  unfold AMProtocol.acceptProb AMProtocol.acceptCount affineHitProb
  have hden : (2 : ℚ) ^ gniCoinBits n =
      ((2 : ℚ) ^ gniTupleBits n) ^ gniHashBits n * (2 : ℚ) ^ gniHashBits n := by
    unfold gniCoinBits
    rw [pow_add, ← pow_mul, Nat.mul_comm]
  rw [hden]
  congr 1
  norm_cast
  refine Finset.card_bij
    (fun r _ =>
      (unflattenVec (t := gniHashBits n) (m := gniTupleBits n) (splitLeft r),
       splitRight (a := gniHashBits n * gniTupleBits n) (b := gniHashBits n) r)) ?_ ?_ ?_
  · intro r hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (gniAMProtocol_accepts_iff n G₀ G₁ r).mp (Finset.mem_filter.mp hr).2
  · intro r₁ _ r₂ _ hab
    have h1 : unflattenVec (t := gniHashBits n) (m := gniTupleBits n) (splitLeft r₁) =
        unflattenVec (t := gniHashBits n) (m := gniTupleBits n) (splitLeft r₂) :=
      congrArg Prod.fst hab
    have h2 : splitRight (a := gniHashBits n * gniTupleBits n) (b := gniHashBits n) r₁ =
        splitRight (a := gniHashBits n * gniTupleBits n) (b := gniHashBits n) r₂ :=
      congrArg Prod.snd hab
    have h1' : splitLeft (a := gniHashBits n * gniTupleBits n) (b := gniHashBits n) r₁ =
        splitLeft (a := gniHashBits n * gniTupleBits n) (b := gniHashBits n) r₂ := by
      have := congrArg flattenVec h1
      simpa only [flattenVec_unflattenVec] using this
    rw [← joinVec_split r₁, ← joinVec_split r₂, h1', h2]
  · rintro ⟨A, c⟩ hAc
    refine ⟨joinVec (flattenVec A) c, ?_, by simp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [gniAMProtocol_accepts_iff]
    simpa only [splitLeft_joinVec, splitRight_joinVec, unflattenVec_flattenVec] using
      (Finset.mem_filter.mp hAc).2

/-- **Unconditional `GNI ∈ AM` Completeness (`≥ 4/5`):**
For every `n : Nat` and non-isomorphic graphs `G₀ ≇ G₁`, `(gniAMProtocol n).acceptProb (G₀, G₁) ≥ 4/5`. -/
theorem gniAMProtocol_complete (n : Nat) {G₀ G₁ : FinGraph n} (h : ¬ GraphIso G₀ G₁) :
    (4 : ℚ) / 5 ≤ (gniAMProtocol n).acceptProb (G₀, G₁) := by
  rw [gniAMProtocol_acceptProb_eq]
  set S := (gniTupleSet 5 G₀ G₁).image (encodeGNITuple (n := n))
  have hcard : S.card = 32 * (n.factorial) ^ 5 := by
    rw [Finset.card_image_of_injective _ (encodeGNITuple_injective n),
      gniTupleSet_card_of_not_iso 5 h]
    norm_num
  have hlb := gs_affineHash_complete (b := gniHashBits n) S
  refine le_trans ?_ hlb
  have hM : (2 : ℚ) ^ gniHashBits n < 8 * ((n.factorial : ℚ) ^ 5) := by
    exact_mod_cast gniHashBits_upper n
  have hS : (S.card : ℚ) = 32 * ((n.factorial : ℚ) ^ 5) := by exact_mod_cast hcard
  have hfac_pos : (0 : ℚ) < (n.factorial : ℚ) ^ 5 := by
    exact_mod_cast pow_pos (Nat.factorial_pos n) 5
  rw [hS, div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

/-- **Unconditional `GNI ∈ AM` Soundness (`≤ 1/4`):**
For every `n : Nat` and isomorphic graphs `G₀ ≅ G₁`, `(gniAMProtocol n).acceptProb (G₀, G₁) ≤ 1/4`. -/
theorem gniAMProtocol_sound (n : Nat) {G₀ G₁ : FinGraph n} (h : GraphIso G₀ G₁) :
    (gniAMProtocol n).acceptProb (G₀, G₁) ≤ (1 : ℚ) / 4 := by
  rw [gniAMProtocol_acceptProb_eq]
  set S := (gniTupleSet 5 G₀ G₁).image (encodeGNITuple (n := n))
  have hcard : S.card = (n.factorial) ^ 5 := by
    rw [Finset.card_image_of_injective _ (encodeGNITuple_injective n),
      gniTupleSet_card_of_iso 5 h]
  have hub := gs_affineHash_sound (b := gniHashBits n) S
  refine le_trans hub ?_
  have hM : 4 * ((n.factorial : ℚ) ^ 5) ≤ (2 : ℚ) ^ gniHashBits n := by
    exact_mod_cast gniHashBits_lower n
  have hS : (S.card : ℚ) = (n.factorial : ℚ) ^ 5 := by exact_mod_cast hcard
  rw [hS, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- **Unconditional `GNI ∈ AM` Decision Theorem (`gniAMProtocol_decides`):**
For every `n : Nat`, `gniAMProtocol n` decides Graph Non-Isomorphism with completeness `≥ 4/5 ≥ 2/3`
and soundness `≤ 1/4 ≤ 1/3`. -/
theorem gniAMProtocol_decides (n : Nat) :
    (gniAMProtocol n).Decides (fun p : FinGraph n × FinGraph n => ¬ GraphIso p.1 p.2) := by
  have hgap : (gniAMProtocol n).HasGap (fun p => ¬ GraphIso p.1 p.2) (4 / 5) (1 / 4) := by
    rintro ⟨G₀, G₁⟩
    refine ⟨fun h => gniAMProtocol_complete n h, fun h => ?_⟩
    exact gniAMProtocol_sound n (not_not.mp h)
  exact hgap.mono (by norm_num) (by norm_num)

end PNP.BHZ87PHCollapseAndGraphIsoCore
