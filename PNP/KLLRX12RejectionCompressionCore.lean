/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.IK10MomentMethodChernoffCore
import PNP.Dinur23HellingerAndMissingElementCore
import PNP.LRT22EntropyAndInfoTheoryCore
import PNP.QuantumPinskerSDPEntropyCore
import PNP.KLLRX12ZeroCommRelaxedPartCore

/-!
# Rejection-Sampling Compression & Zero-Communication Simulation (`KLLRX12` §§2.2, 4)

This module is the second of four modules formalizing the zero-black-box core of Iordanis
Kerenidis, Sophie Laplante, Virginie Lerays, Jérémie Roland, and David Xiao, *"Lower Bounds on
Information Complexity via Zero-Communication Protocols and Applications"*, *53rd IEEE Symposium
on Foundations of Computer Science (FOCS 2012)*, pp. 500–509
(`https://doi.org/10.1109/FOCS.2012.68`), *SIAM Journal on Computing* **44**(5):1550–1572, 2015
(`https://doi.org/10.1137/130928273`), and `arXiv:1204.1505v2`
(`https://doi.org/10.48550/arXiv.1204.1505`).

## Architecture & Formal Repairs (`[KLLRX12-E2..E5]`)

1. **`TwoPartyProtocol`, Product Factorization, & `[KLLRX12-E4]` (`Section 1`):** Transcript product
   `Π_{x,y}(u) = p_A(x, u) · p_B(y, u)`, zero-marginal guarded `q_A, q_B`, and `internalInfoCost`.
2. **Inline `Lemma 4.3` & `[KLLRX12-E5]` (`Section 2`):** `e · ln 2 > 448 / 243 > 1`, `p ln p ≥ -1 / e`,
   and `τ(B_Δ(τ, ν)) ≤ (D_2(τ ‖ ν) + 1) / Δ` via `log_sum_ineq`.
3. **Finite-Discrete `Protocol 4.1` & `Claim 4.2(1–3)` (`[KLLRX12-E3]`, `Section 3`):** Global-union
   thresholds `T_α, T_β` over ALL `(x, y, u) ∈ X × Y × U` yielding input-independent `ProbDist`s.
4. **Ceiling-Safe `Protocol 4.4`, `Claim 4.6(1–2)`, `Claim 4.7`, & `[KLLRX12-E2]` (`Section 4`):**
   `64 → 128` slack preserving `C = 64` (plus unpadded-`64` refutation), Markov/TV/hash bounds.
-/

set_option autoImplicit false

namespace PNP.KLLRX12RejectionCompressionCore

open scoped BigOperators Classical
open PNP.IK10MomentMethodChernoffCore (ProbDist unifProbDist)
open PNP.Dinur23HellingerAndMissingElementCore (piProbDist)
open PNP.LRT22EntropyAndInfoTheoryCore (log2 log_two_pos log_two_ne_zero log2_one log2_two
  log2_mul log2_div log2_pow log2_le_log2 kl_div_nonneg)
open PNP.QuantumPinskerSDPEntropyCore (log_sum_ineq)
open PNP.KLLRX12ZeroCommRelaxedPartCore (PartialFn DetZeroCommProtocol ZeroCommProtocol)

/-! ## Section 1: Interactive Two-Party Protocols, Product Factorization, & `[KLLRX12-E4]` -/

section TwoPartyProtocols

/-- Event probability `Pr_{ω ∼ D}[P ω] = ∑ ω, if P ω then D.p ω else 0` on a finite `ProbDist`. -/
noncomputable def probOf {Ω : Type} [Fintype Ω] (D : ProbDist Ω) (P : Ω → Prop) : ℝ :=
  ∑ ω : Ω, if P ω then D.p ω else 0

/-- `0 ≤ probOf D P` for every finite probability distribution `D` and predicate `P`. -/
theorem probOf_nonneg {Ω : Type} [Fintype Ω] (D : ProbDist Ω) (P : Ω → Prop) : 0 ≤ probOf D P :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact D.nonneg ω; exact le_rfl]

/-- `probOf D P ≤ 1` for every finite probability distribution `D` and predicate `P`. -/
theorem probOf_le_one {Ω : Type} [Fintype Ω] (D : ProbDist Ω) (P : Ω → Prop) : probOf D P ≤ 1 :=
  (Finset.sum_le_sum fun ω _ => by split_ifs <;> [exact le_rfl; exact D.nonneg ω]).trans_eq D.sum_one

/-- Monotonicity of `probOf` under pointwise implication `∀ ω, P ω → Q ω`. -/
theorem probOf_mono {Ω : Type} [Fintype Ω] (D : ProbDist Ω) {P Q : Ω → Prop}
    (h : ∀ ω, P ω → Q ω) : probOf D P ≤ probOf D Q :=
  Finset.sum_le_sum fun ω _ => by
    by_cases hP : P ω <;> [simp only [hP, h ω hP, ↓reduceIte]; simp only [hP, ↓reduceIte]]
    · exact le_rfl
    · split_ifs <;> [exact D.nonneg ω; exact le_rfl]

/-- Extensionality of `probOf` under pointwise equivalence `∀ ω, P ω ↔ Q ω`. -/
theorem probOf_congr {Ω : Type} [Fintype Ω] (D : ProbDist Ω) {P Q : Ω → Prop}
    (h : ∀ ω, P ω ↔ Q ω) : probOf D P = probOf D Q :=
  Finset.sum_congr rfl fun ω _ => by simp only [h ω]

/-- `probOf D P = 1` whenever `∀ ω, P ω`. -/
theorem probOf_true {Ω : Type} [Fintype Ω] (D : ProbDist Ω) {P : Ω → Prop} (h : ∀ ω, P ω) :
    probOf D P = 1 := (Finset.sum_congr rfl fun ω _ => by simp [h ω]).trans D.sum_one

/-- Singleton event probability `probOf D (· = ω₀) = D.p ω₀`. -/
theorem probOf_eq_single {Ω : Type} [Fintype Ω] (D : ProbDist Ω) (ω₀ : Ω) :
    probOf D (fun ω => ω = ω₀) = D.p ω₀ := by
  unfold probOf; dsimp only; rw [Finset.sum_ite_eq' Finset.univ ω₀ D.p]; simp

/-- Complement probability identity `Pr[¬ P] = 1 - Pr[P]`. -/
theorem probOf_not {Ω : Type} [Fintype Ω] (D : ProbDist Ω) (P : Ω → Prop) :
    probOf D (fun ω => ¬ P ω) = 1 - probOf D P := by
  have h : probOf D (fun ω => ¬ P ω) + probOf D P = 1 := by
    unfold probOf; rw [← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun ω _ => by by_cases hP : P ω <;> simp [hP]).trans D.sum_one
  linarith

/-- Binary union bound `Pr[P ∨ Q] ≤ Pr[P] + Pr[Q]`. -/
theorem probOf_or_le {Ω : Type} [Fintype Ω] (D : ProbDist Ω) (P Q : Ω → Prop) :
    probOf D (fun ω => P ω ∨ Q ω) ≤ probOf D P + probOf D Q := by
  unfold probOf; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ω _ => by by_cases hP : P ω <;> by_cases hQ : Q ω <;> simp [hP, hQ, D.nonneg ω]

/-- Difference lower bound `Pr[P] - Pr[Q] ≤ Pr[P ∧ ¬ Q]`. -/
theorem probOf_sub_le_and_not {Ω : Type} [Fintype Ω] (D : ProbDist Ω) (P Q : Ω → Prop) :
    probOf D P - probOf D Q ≤ probOf D (fun ω => P ω ∧ ¬ Q ω) := by
  unfold probOf; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun ω _ => by by_cases hP : P ω <;> by_cases hQ : Q ω <;> simp [hP, hQ, D.nonneg ω]

/-- Finite union bound `Pr[∃ i, P i] ≤ ∑ i, Pr[P i]`. -/
theorem probOf_exists_le {ι Ω : Type} [Fintype ι] [Fintype Ω] (D : ProbDist Ω)
    (P : ι → Ω → Prop) : probOf D (fun ω => ∃ i : ι, P i ω) ≤ ∑ i : ι, probOf D (P i) := by
  unfold probOf; rw [Finset.sum_comm]; refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hex : ∃ i : ι, P i ω
  · simp only [hex, ↓reduceIte]; obtain ⟨i₀, hi₀⟩ := hex
    refine le_trans (by simp [hi₀]) (Finset.single_le_sum (fun i _ => by
      split_ifs <;> [exact D.nonneg ω; exact le_rfl]) (Finset.mem_univ i₀))
  · simp only [hex, ↓reduceIte]; exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact D.nonneg ω; exact le_rfl]

/-- Disjoint union identity `Pr[∃ i, P i] = ∑ i, Pr[P i]` when `P i ω ∧ P j ω → i = j`. -/
theorem probOf_exists_unique {ι Ω : Type} [Fintype ι] [Fintype Ω] (D : ProbDist Ω)
    (P : ι → Ω → Prop) (hdisj : ∀ ω i j, P i ω → P j ω → i = j) :
    probOf D (fun ω => ∃ i : ι, P i ω) = ∑ i : ι, probOf D (P i) := by
  unfold probOf; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hex : ∃ i : ι, P i ω
  · simp only [hex, ↓reduceIte]; obtain ⟨i₀, hi₀⟩ := hex; rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro j _ hne; have hnj : ¬ P j ω := fun hj => hne (hdisj ω j i₀ hj hi₀); simp [hnj]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp only [hex, ↓reduceIte]; symm; exact Finset.sum_eq_zero fun i _ => by
      have hni : ¬ P i ω := fun hi => hex ⟨i, hi⟩; simp [hni]

/-- Finite-set union subadditivity for nonnegative weights. -/
theorem sum_union_le_add {α : Type} [DecidableEq α] (S₁ S₂ : Finset α) (f : α → ℝ)
    (hnn : ∀ a, 0 ≤ f a) : ∑ a ∈ S₁ ∪ S₂, f a ≤ (∑ a ∈ S₁, f a) + (∑ a ∈ S₂, f a) := by
  rw [← Finset.sum_union_inter]; linarith [Finset.sum_nonneg fun a (_ : a ∈ S₁ ∩ S₂) => hnn a]

/-- **Two-Party Interactive Communication Protocol (`KLLRX12` Section 2.2):**
Fixed transcript depth `C`, finite public coins `Pub`, independent finite private coins
`PrivA, PrivB`, adaptive speaker schedule `owner` (`false` = Alice, `true` = Bob), next-bit
functions `aliceStep`/`bobStep`, and transcript-determined output `out : Pub → (Fin C → Bool) → Z`. -/
structure TwoPartyProtocol (X Y Z : Type) where
  C : Nat
  Pub : Type
  PrivA : Type
  PrivB : Type
  [pubFintype : Fintype Pub]
  [pubNonempty : Nonempty Pub]
  [privAFintype : Fintype PrivA]
  [privANonempty : Nonempty PrivA]
  [privBFintype : Fintype PrivB]
  [privBNonempty : Nonempty PrivB]
  [pubDecEq : DecidableEq Pub]
  pubDist : ProbDist Pub
  privADist : ProbDist PrivA
  privBDist : ProbDist PrivB
  owner : (t : Fin C) → Pub → (Fin t → Bool) → Bool
  aliceStep : (t : Fin C) → Pub → (Fin t → Bool) → X → PrivA → Bool
  bobStep : (t : Fin C) → Pub → (Fin t → Bool) → Y → PrivB → Bool
  out : Pub → (Fin C → Bool) → Z

attribute [instance] TwoPartyProtocol.pubFintype TwoPartyProtocol.pubNonempty
  TwoPartyProtocol.privAFintype TwoPartyProtocol.privANonempty
  TwoPartyProtocol.privBFintype TwoPartyProtocol.privBNonempty
  TwoPartyProtocol.pubDecEq

/-- Full transcript space `U = Pub × (Fin C → Bool)` (public coins plus all exchanged bits). -/
abbrev Transcript {X Y Z : Type} (π : TwoPartyProtocol X Y Z) : Type :=
  π.Pub × (Fin π.C → Bool)

/-- Extract the length-`m` prefix of a `C`-bit transcript `τ` (`m ≤ C`). -/
def transcriptPrefix {C : Nat} (τ : Fin C → Bool) (m : Nat) (hm : m ≤ C) : Fin m → Bool :=
  fun i => τ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩

/-- Prefix transcript generated during rounds `0, ..., m - 1` (`m ≤ π.C`). -/
def TwoPartyProtocol.evalPrefix {X Y Z : Type} (π : TwoPartyProtocol X Y Z)
    (x : X) (y : Y) (rPub : π.Pub) (rA : π.PrivA) (rB : π.PrivB) :
    (m : Nat) → m ≤ π.C → (Fin m → Bool)
  | 0, _ => Fin.elim0
  | m + 1, hm =>
      let prev := π.evalPrefix x y rPub rA rB m (Nat.le_of_succ_le hm)
      let t : Fin π.C := ⟨m, hm⟩
      Fin.snoc prev (if π.owner t rPub prev = false then π.aliceStep t rPub prev x rA
                     else π.bobStep t rPub prev y rB)

/-- Full `C`-bit message transcript generated by `π` on `(x, y)` and coins `(rPub, rA, rB)`. -/
def TwoPartyProtocol.evalBits {X Y Z : Type} (π : TwoPartyProtocol X Y Z)
    (x : X) (y : Y) (rPub : π.Pub) (rA : π.PrivA) (rB : π.PrivB) : Fin π.C → Bool :=
  π.evalPrefix x y rPub rA rB π.C le_rfl

/-- Output value `π.out rPub (π.evalBits ...)` on `(x, y)` and coins `(rPub, rA, rB)`. -/
def TwoPartyProtocol.evalOut {X Y Z : Type} (π : TwoPartyProtocol X Y Z)
    (x : X) (y : Y) (rPub : π.Pub) (rA : π.PrivA) (rB : π.PrivB) : Z :=
  π.out rPub (π.evalBits x y rPub rA rB)

/-- Alice's round-consistency predicate for transcript `(rPub, τ)` given input `x` and coin `rA`. -/
def TwoPartyProtocol.aliceConsistent {X Y Z : Type} (π : TwoPartyProtocol X Y Z)
    (x : X) (rPub : π.Pub) (τ : Fin π.C → Bool) (rA : π.PrivA) : Prop :=
  ∀ t : Fin π.C, π.owner t rPub (transcriptPrefix τ t.val t.isLt.le) = false →
    π.aliceStep t rPub (transcriptPrefix τ t.val t.isLt.le) x rA = τ t

/-- Bob's round-consistency predicate for transcript `(rPub, τ)` given input `y` and coin `rB`. -/
def TwoPartyProtocol.bobConsistent {X Y Z : Type} (π : TwoPartyProtocol X Y Z)
    (y : Y) (rPub : π.Pub) (τ : Fin π.C → Bool) (rB : π.PrivB) : Prop :=
  ∀ t : Fin π.C, π.owner t rPub (transcriptPrefix τ t.val t.isLt.le) = true →
    π.bobStep t rPub (transcriptPrefix τ t.val t.isLt.le) y rB = τ t

/-- Exact characterization of `evalPrefix`: matches `transcriptPrefix τ m hm` iff Alice and Bob
are consistent on all rounds `< m`. -/
theorem TwoPartyProtocol.evalPrefix_eq_iff {X Y Z : Type} (π : TwoPartyProtocol X Y Z)
    (x : X) (y : Y) (rPub : π.Pub) (rA : π.PrivA) (rB : π.PrivB)
    (τ : Fin π.C → Bool) (m : Nat) (hm : m ≤ π.C) :
    π.evalPrefix x y rPub rA rB m hm = transcriptPrefix τ m hm ↔
      (∀ t : Fin π.C, t.val < m →
        (π.owner t rPub (transcriptPrefix τ t.val t.isLt.le) = false →
          π.aliceStep t rPub (transcriptPrefix τ t.val t.isLt.le) x rA = τ t) ∧
        (π.owner t rPub (transcriptPrefix τ t.val t.isLt.le) = true →
          π.bobStep t rPub (transcriptPrefix τ t.val t.isLt.le) y rB = τ t)) := by
  induction m with
  | zero =>
      exact ⟨fun _ t ht => absurd ht (Nat.not_lt_zero _), fun _ => funext fun i => Fin.elim0 i⟩
  | succ k ih =>
      have hk : k ≤ π.C := Nat.le_of_succ_le hm
      let t₀ : Fin π.C := ⟨k, hm⟩
      have hsnoc_eq :
          Fin.snoc (π.evalPrefix x y rPub rA rB k hk)
            (if π.owner t₀ rPub (π.evalPrefix x y rPub rA rB k hk) = false
             then π.aliceStep t₀ rPub (π.evalPrefix x y rPub rA rB k hk) x rA
             else π.bobStep t₀ rPub (π.evalPrefix x y rPub rA rB k hk) y rB) =
            transcriptPrefix τ (k + 1) hm ↔
          π.evalPrefix x y rPub rA rB k hk = transcriptPrefix τ k hk ∧
            (if π.owner t₀ rPub (π.evalPrefix x y rPub rA rB k hk) = false
             then π.aliceStep t₀ rPub (π.evalPrefix x y rPub rA rB k hk) x rA
             else π.bobStep t₀ rPub (π.evalPrefix x y rPub rA rB k hk) y rB) = τ t₀ :=
        ⟨fun heq => ⟨funext fun i => by
            simpa [Fin.snoc_castSucc, transcriptPrefix] using congrFun heq i.castSucc,
          by simpa [Fin.snoc_last, transcriptPrefix, t₀] using congrFun heq (Fin.last k)⟩,
         fun ⟨hp, hb⟩ => funext fun i => Fin.lastCases
          (by simpa [Fin.snoc_last, transcriptPrefix, t₀] using hb)
          (fun j => by simpa [Fin.snoc_castSucc, transcriptPrefix] using congrFun hp j) i⟩
      change Fin.snoc (π.evalPrefix x y rPub rA rB k hk) _ = transcriptPrefix τ (k + 1) hm ↔ _
      rw [hsnoc_eq, ih hk]
      refine ⟨fun ⟨hprev, hlast⟩ t ht => ?_, fun hall => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq_t
        · exact hprev t hlt
        · have ht_eq : t = t₀ := Fin.ext heq_t; subst ht_eq
          rw [(ih hk).mpr hprev] at hlast
          change (π.owner t₀ rPub (transcriptPrefix τ k hk) = false → _) ∧
            (π.owner t₀ rPub (transcriptPrefix τ k hk) = true → _)
          exact ⟨fun ho => by simp only [ho, ↓reduceIte] at hlast; exact hlast,
            fun ho => by simp only [ho, Bool.true_eq_false, ↓reduceIte] at hlast; exact hlast⟩
      · have hprev := fun t (ht : t.val < k) => hall t (Nat.lt_succ_of_lt ht)
        refine ⟨hprev, ?_⟩; rw [(ih hk).mpr hprev]
        have hlast : (π.owner t₀ rPub (transcriptPrefix τ k hk) = false → _) ∧
            (π.owner t₀ rPub (transcriptPrefix τ k hk) = true → _) := hall t₀ (Nat.lt_succ_self k)
        cases ho : π.owner t₀ rPub (transcriptPrefix τ k hk)
        · simp only [↓reduceIte]; exact hlast.1 ho
        · simp only [Bool.true_eq_false, ↓reduceIte]; exact hlast.2 ho

/-- Full transcript equality `evalBits = τ ↔ aliceConsistent ∧ bobConsistent`. -/
theorem TwoPartyProtocol.evalBits_eq_iff {X Y Z : Type} (π : TwoPartyProtocol X Y Z)
    (x : X) (y : Y) (rPub : π.Pub) (rA : π.PrivA) (rB : π.PrivB) (τ : Fin π.C → Bool) :
    π.evalBits x y rPub rA rB = τ ↔
      π.aliceConsistent x rPub τ rA ∧ π.bobConsistent y rPub τ rB := by
  have htr : transcriptPrefix τ π.C le_rfl = τ := funext fun _ => rfl
  unfold evalBits aliceConsistent bobConsistent
  rw [← htr, π.evalPrefix_eq_iff x y rPub rA rB τ π.C le_rfl]
  exact ⟨fun h => ⟨fun t => (h t t.isLt).1, fun t => (h t t.isLt).2⟩,
    fun ⟨ha, hb⟩ t _ => ⟨ha t, hb t⟩⟩

/-- Alice's product factor `p_A(x, (rPub, τ)) = Pr[rPub] · Pr_{rA}[aliceConsistent]`. -/
noncomputable def TwoPartyProtocol.aliceFactor {X Y Z : Type} (π : TwoPartyProtocol X Y Z)
    (x : X) (u : Transcript π) : ℝ :=
  π.pubDist.p u.1 * probOf π.privADist (π.aliceConsistent x u.1 u.2)

/-- Bob's product factor `p_B(y, (rPub, τ)) = Pr_{rB}[bobConsistent]`. -/
noncomputable def TwoPartyProtocol.bobFactor {X Y Z : Type} (π : TwoPartyProtocol X Y Z)
    (y : Y) (u : Transcript π) : ℝ :=
  probOf π.privBDist (π.bobConsistent y u.1 u.2)

/-- `0 ≤ aliceFactor π x u ≤ 1` for all `x, u`. -/
theorem TwoPartyProtocol.aliceFactor_bounds {X Y Z : Type} (π : TwoPartyProtocol X Y Z)
    (x : X) (u : Transcript π) : 0 ≤ π.aliceFactor x u ∧ π.aliceFactor x u ≤ 1 :=
  ⟨mul_nonneg (π.pubDist.nonneg u.1) (probOf_nonneg _ _),
   (mul_le_mul (π.pubDist.le_one u.1) (probOf_le_one _ _) (probOf_nonneg _ _) zero_le_one).trans_eq
     (one_mul 1)⟩

/-- `0 ≤ bobFactor π y u ≤ 1` for all `y, u`. -/
theorem TwoPartyProtocol.bobFactor_bounds {X Y Z : Type} (π : TwoPartyProtocol X Y Z)
    (y : Y) (u : Transcript π) : 0 ≤ π.bobFactor y u ∧ π.bobFactor y u ≤ 1 :=
  ⟨probOf_nonneg _ _, probOf_le_one _ _⟩

/-- Transcript distribution `Π_{x,y} : ProbDist (Transcript π)` induced by `(x, y)`. -/
noncomputable def TwoPartyProtocol.transcriptDist {X Y Z : Type} (π : TwoPartyProtocol X Y Z)
    (x : X) (y : Y) : ProbDist (Transcript π) where
  p u := π.pubDist.p u.1 * ∑ rA : π.PrivA, ∑ rB : π.PrivB,
    if π.evalBits x y u.1 rA rB = u.2 then π.privADist.p rA * π.privBDist.p rB else 0
  nonneg u := mul_nonneg (π.pubDist.nonneg u.1)
    (Finset.sum_nonneg fun rA _ => Finset.sum_nonneg fun rB _ => by
      split_ifs <;> [exact mul_nonneg (π.privADist.nonneg rA) (π.privBDist.nonneg rB); exact le_rfl])
  sum_one := by
    rw [Fintype.sum_prod_type]; dsimp only
    have hinner : ∀ rPub : π.Pub,
        (∑ τ : Fin π.C → Bool, π.pubDist.p rPub * ∑ rA : π.PrivA, ∑ rB : π.PrivB,
          if π.evalBits x y rPub rA rB = τ then π.privADist.p rA * π.privBDist.p rB else 0) =
        π.pubDist.p rPub := fun rPub => by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h2 : ∀ rA : π.PrivA, (∑ τ : Fin π.C → Bool, ∑ rB : π.PrivB,
          if π.evalBits x y rPub rA rB = τ then π.privADist.p rA * π.privBDist.p rB else 0) =
          π.privADist.p rA := fun rA => by
        rw [Finset.sum_comm]
        have h3 : ∀ rB : π.PrivB, (∑ τ : Fin π.C → Bool,
            if π.evalBits x y rPub rA rB = τ then π.privADist.p rA * π.privBDist.p rB else 0) =
            π.privADist.p rA * π.privBDist.p rB := fun rB => by
          rw [Finset.sum_ite_eq Finset.univ (π.evalBits x y rPub rA rB)
            (fun _ => π.privADist.p rA * π.privBDist.p rB)]; simp
        simp_rw [h3, ← Finset.mul_sum, π.privBDist.sum_one, mul_one]
      simp_rw [h2]; rw [π.privADist.sum_one, mul_one]
    simp_rw [hinner]; exact π.pubDist.sum_one

/-- **Transcript Product Factorization (`twoParty_transcript_product`):**
For every input `(x, y)` and transcript `u`, `Π_{x,y}(u) = p_A(x, u) · p_B(y, u)`. -/
theorem twoParty_transcript_product {X Y Z : Type} (π : TwoPartyProtocol X Y Z)
    (x : X) (y : Y) (u : Transcript π) :
    (π.transcriptDist x y).p u = π.aliceFactor x u * π.bobFactor y u := by
  unfold TwoPartyProtocol.transcriptDist TwoPartyProtocol.aliceFactor TwoPartyProtocol.bobFactor probOf
  dsimp only; rw [mul_assoc, Finset.sum_mul]; congr 1
  refine Finset.sum_congr rfl fun rA _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun rB _ => ?_
  simp only [π.evalBits_eq_iff x y u.1 rA rB u.2]
  by_cases ha : π.aliceConsistent x u.1 u.2 rA <;> by_cases hb : π.bobConsistent y u.1 u.2 rB <;>
    simp [ha, hb]

/-- Marginal probability `μ_X(x) = ∑_y μ(x, y)` of Alice's input under `μ`. -/
def margX {X Y : Type} [Fintype X] [Fintype Y] (μ : ProbDist (X × Y)) (x : X) : ℝ :=
  ∑ y : Y, μ.p (x, y)

/-- Marginal probability `μ_Y(y) = ∑_x μ(x, y)` of Bob's input under `μ`. -/
def margY {X Y : Type} [Fintype X] [Fintype Y] (μ : ProbDist (X × Y)) (y : Y) : ℝ :=
  ∑ x : X, μ.p (x, y)

/-- **`[KLLRX12-E4]` Zero-Marginal-Guarded `q_A(x, u)`:**
Equals `(∑_y μ(x, y) p_B(y, u)) / μ_X(x)` when `μ_X(x) > 0`, and falls back to `p_B(y₀, u)`
when `μ_X(x) = 0` so `ν_A(x) = p_A(x) · q_A(x)` is a valid probability distribution on ALL of `X`. -/
noncomputable def guardedQA {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) (x : X) (u : Transcript π) : ℝ :=
  if 0 < margX μ x then (∑ y : Y, μ.p (x, y) * π.bobFactor y u) / margX μ x
  else π.bobFactor (Classical.arbitrary Y) u

/-- **`[KLLRX12-E4]` Zero-Marginal-Guarded `q_B(y, u)`:**
Equals `(∑_x μ(x, y) p_A(x, u)) / μ_Y(y)` when `μ_Y(y) > 0`, and falls back to `p_A(x₀, u)`
when `μ_Y(y) = 0` so `ν_B(y) = p_B(y) · q_B(y)` is a valid probability distribution on ALL of `Y`. -/
noncomputable def guardedQB {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X]
    (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) (y : Y) (u : Transcript π) : ℝ :=
  if 0 < margY μ y then (∑ x : X, μ.p (x, y) * π.aliceFactor x u) / margY μ y
  else π.aliceFactor (Classical.arbitrary X) u

/-- `0 ≤ guardedQA π μ x u ≤ 1` for all `x, u`. -/
theorem guardedQA_bounds {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) (x : X) (u : Transcript π) :
    0 ≤ guardedQA π μ x u ∧ guardedQA π μ x u ≤ 1 := by
  unfold guardedQA; split_ifs with hx
  · exact ⟨div_nonneg (Finset.sum_nonneg fun y _ =>
        mul_nonneg (μ.nonneg (x, y)) (π.bobFactor_bounds y u).1) hx.le,
      (div_le_one hx).mpr ((Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (π.bobFactor_bounds y u).2 (μ.nonneg (x, y))).trans_eq
        (by simp [margX]))⟩
  · exact π.bobFactor_bounds (Classical.arbitrary Y) u

/-- `0 ≤ guardedQB π μ y u ≤ 1` for all `y, u`. -/
theorem guardedQB_bounds {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X]
    (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) (y : Y) (u : Transcript π) :
    0 ≤ guardedQB π μ y u ∧ guardedQB π μ y u ≤ 1 := by
  unfold guardedQB; split_ifs with hy
  · exact ⟨div_nonneg (Finset.sum_nonneg fun x _ =>
        mul_nonneg (μ.nonneg (x, y)) (π.aliceFactor_bounds x u).1) hy.le,
      (div_le_one hy).mpr ((Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (π.aliceFactor_bounds x u).2 (μ.nonneg (x, y))).trans_eq
        (by simp [margY]))⟩
  · exact π.aliceFactor_bounds (Classical.arbitrary X) u

/-- Alice's guarded marginal transcript distribution `ν_A(x) = p_A(x) · q_A(x)` (`[KLLRX12-E4]`). -/
noncomputable def aliceMargDist {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) (x : X) : ProbDist (Transcript π) where
  p u := π.aliceFactor x u * guardedQA π μ x u
  nonneg u := mul_nonneg (π.aliceFactor_bounds x u).1 (guardedQA_bounds π μ x u).1
  sum_one := by
    unfold guardedQA; split_ifs with hx
    · have hpt : ∀ u : Transcript π,
          π.aliceFactor x u * ((∑ y : Y, μ.p (x, y) * π.bobFactor y u) / margX μ x) =
          (∑ y : Y, μ.p (x, y) * (π.transcriptDist x y).p u) / margX μ x := fun u => by
        rw [← mul_div_assoc, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun y _ => by rw [twoParty_transcript_product π x y u]; ring
      simp_rw [hpt, ← Finset.sum_div]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, (π.transcriptDist x _).sum_one, mul_one]
      exact div_self hx.ne'
    · simp_rw [← twoParty_transcript_product π x (Classical.arbitrary Y)]
      exact (π.transcriptDist x (Classical.arbitrary Y)).sum_one

/-- Bob's guarded marginal transcript distribution `ν_B(y) = p_B(y) · q_B(y)` (`[KLLRX12-E4]`). -/
noncomputable def bobMargDist {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X]
    (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) (y : Y) : ProbDist (Transcript π) where
  p u := π.bobFactor y u * guardedQB π μ y u
  nonneg u := mul_nonneg (π.bobFactor_bounds y u).1 (guardedQB_bounds π μ y u).1
  sum_one := by
    unfold guardedQB; split_ifs with hy
    · have hpt : ∀ u : Transcript π,
          π.bobFactor y u * ((∑ x : X, μ.p (x, y) * π.aliceFactor x u) / margY μ y) =
          (∑ x : X, μ.p (x, y) * (π.transcriptDist x y).p u) / margY μ y := fun u => by
        rw [← mul_div_assoc, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun x _ => by rw [twoParty_transcript_product π x y u]; ring
      simp_rw [hpt, ← Finset.sum_div]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, (π.transcriptDist _ y).sum_one, mul_one]
      exact div_self hy.ne'
    · have hrew : ∀ u, π.bobFactor y u * π.aliceFactor (Classical.arbitrary X) u =
          (π.transcriptDist (Classical.arbitrary X) y).p u := fun u => by
        rw [twoParty_transcript_product, mul_comm]
      simp_rw [hrew]; exact (π.transcriptDist (Classical.arbitrary X) y).sum_one

/-- Whenever `0 < μ.p (x, y)` and `0 < Π_{x,y}(u)`, both `ν_A(x)(u) > 0` and `ν_B(y)(u) > 0`. -/
theorem margDist_pos_of_pos {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) {x : X} {y : Y} {u : Transcript π}
    (hμ : 0 < μ.p (x, y)) (hu : 0 < (π.transcriptDist x y).p u) :
    0 < (aliceMargDist π μ x).p u ∧ 0 < (bobMargDist π μ y).p u := by
  have hx : 0 < margX μ x :=
    lt_of_lt_of_le hμ (Finset.single_le_sum (fun y' _ => μ.nonneg (x, y')) (Finset.mem_univ y))
  have hy : 0 < margY μ y :=
    lt_of_lt_of_le hμ (Finset.single_le_sum (fun x' _ => μ.nonneg (x', y)) (Finset.mem_univ x))
  have hprod := twoParty_transcript_product π x y u
  constructor
  · dsimp only [aliceMargDist, guardedQA]; simp only [hx, ↓reduceIte]; rw [← mul_div_assoc, Finset.mul_sum]
    refine div_pos (lt_of_lt_of_le ?_ (Finset.single_le_sum (fun y' _ => mul_nonneg (π.aliceFactor_bounds x u).1
      (mul_nonneg (μ.nonneg (x, y')) (π.bobFactor_bounds y' u).1)) (Finset.mem_univ y))) hx
    rw [show π.aliceFactor x u * (μ.p (x, y) * π.bobFactor y u) =
      μ.p (x, y) * (π.transcriptDist x y).p u by rw [hprod]; ring]; exact mul_pos hμ hu
  · dsimp only [bobMargDist, guardedQB]; simp only [hy, ↓reduceIte]; rw [← mul_div_assoc, Finset.mul_sum]
    refine div_pos (lt_of_lt_of_le ?_ (Finset.single_le_sum (fun x' _ => mul_nonneg (π.bobFactor_bounds y u).1
      (mul_nonneg (μ.nonneg (x', y)) (π.aliceFactor_bounds x' u).1)) (Finset.mem_univ x))) hy
    rw [show π.bobFactor y u * (μ.p (x, y) * π.aliceFactor x u) =
      μ.p (x, y) * (π.transcriptDist x y).p u by rw [hprod]; ring]; exact mul_pos hμ hu

/-- Base-2 Kullback–Leibler divergence `D_2(τ ‖ ν) = ∑_u τ(u) log₂(τ(u) / ν(u))`. -/
noncomputable def klDiv2 {U : Type} [Fintype U] (τ ν : ProbDist U) : ℝ :=
  ∑ u : U, if τ.p u ≤ 0 then 0 else τ.p u * log2 (τ.p u / ν.p u)

/-- Gibbs' inequality: `0 ≤ klDiv2 τ ν` whenever `∀ u, 0 < τ.p u → 0 < ν.p u`. -/
theorem klDiv2_nonneg {U : Type} [Fintype U] (τ ν : ProbDist U)
    (hac : ∀ u, 0 < τ.p u → 0 < ν.p u) : 0 ≤ klDiv2 τ ν :=
  kl_div_nonneg τ.p ν.p τ.nonneg τ.sum_one ν.nonneg hac ν.sum_one.le

/-- **Internal Information Cost `IC_μ(π)` (`KLLRX12` Definition 2.1 & Claim 4.6(1)):**
`IC_μ(π) = I(X; Π | Y) + I(Y; Π | X) = E_{(x,y) ∼ μ}[D_2(Π_{x,y} ‖ ν_B(y)) + D_2(Π_{x,y} ‖ ν_A(x))]`. -/
noncomputable def internalInfoCost {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) : ℝ :=
  ∑ xy : X × Y, μ.p xy *
    (klDiv2 (π.transcriptDist xy.1 xy.2) (bobMargDist π μ xy.2) +
     klDiv2 (π.transcriptDist xy.1 xy.2) (aliceMargDist π μ xy.1))

/-- `internalInfoCost π μ` is always nonnegative. -/
theorem internalInfoCost_nonneg {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) :
    0 ≤ internalInfoCost π μ := by
  refine Finset.sum_nonneg fun xy _ => ?_
  rcases (μ.nonneg xy).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
  · exact mul_nonneg hpos.le (add_nonneg
      (klDiv2_nonneg _ _ fun u hu => (margDist_pos_of_pos π μ hpos hu).2)
      (klDiv2_nonneg _ _ fun u hu => (margDist_pos_of_pos π μ hpos hu).1))

/-- Distributional error `err_f(π; μ) = Pr_{(X,Y)∼μ, r_π}[(X,Y) ∈ I ∧ π(X,Y) ≠ f(X,Y)]`. -/
noncomputable def TwoPartyProtocol.errDist {X Y Z : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (π : TwoPartyProtocol X Y Z) (f : PartialFn X Y Z) (μ : ProbDist (X × Y)) : ℝ :=
  ∑ xy ∈ f.promise, μ.p xy * probOf (π.transcriptDist xy.1 xy.2) (fun u => π.out u.1 u.2 ≠ f.val xy.1 xy.2)

/-- Acceptance probability `Pr_{(X,Y)∼μ, r_π}[(X,Y,π(X,Y)) ∈ R_f]` equals `1 - errDist π f μ`. -/
theorem TwoPartyProtocol.acceptProb_eq_one_sub_errDist {X Y Z : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (π : TwoPartyProtocol X Y Z) (f : PartialFn X Y Z) (μ : ProbDist (X × Y)) :
    (∑ xy : X × Y, μ.p xy * ∑ u : Transcript π,
      if f.accepts xy.1 xy.2 (π.out u.1 u.2) then (π.transcriptDist xy.1 xy.2).p u else 0) =
      1 - π.errDist f μ := by
  have hpart := (Finset.sum_sdiff (Finset.subset_univ f.promise)
    (f := fun xy : X × Y => μ.p xy * ∑ u : Transcript π,
      if f.accepts xy.1 xy.2 (π.out u.1 u.2) then (π.transcriptDist xy.1 xy.2).p u else 0)).symm
  rw [hpart, add_comm]
  have hoff : (∑ xy ∈ Finset.univ \ f.promise, μ.p xy * ∑ u : Transcript π,
      if f.accepts xy.1 xy.2 (π.out u.1 u.2) then (π.transcriptDist xy.1 xy.2).p u else 0) =
      ∑ xy ∈ Finset.univ \ f.promise, μ.p xy :=
    Finset.sum_congr rfl fun xy hxy => by
      have hall : ∀ u : Transcript π, f.accepts xy.1 xy.2 (π.out u.1 u.2) :=
        fun _ hI => absurd hI (Finset.mem_sdiff.mp hxy).2
      simp only [hall, ↓reduceIte, (π.transcriptDist xy.1 xy.2).sum_one, mul_one]
  have hon : (∑ xy ∈ f.promise, μ.p xy * ∑ u : Transcript π,
      if f.accepts xy.1 xy.2 (π.out u.1 u.2) then (π.transcriptDist xy.1 xy.2).p u else 0) +
      π.errDist f μ = ∑ xy ∈ f.promise, μ.p xy := by
    unfold TwoPartyProtocol.errDist probOf; dsimp only
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun xy hxy => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    nth_rw 2 [← mul_one (μ.p xy)]; congr 1
    rw [← (π.transcriptDist xy.1 xy.2).sum_one]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases heq : π.out u.1 u.2 = f.val xy.1 xy.2 <;> simp [PartialFn.accepts, hxy, heq]
  have htot : (∑ xy ∈ f.promise, μ.p xy) + (∑ xy ∈ Finset.univ \ f.promise, μ.p xy) = 1 := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ f.promise), μ.sum_one]
  linarith

end TwoPartyProtocols

/-! ## Section 2: Inline `Lemma 4.3` & `[KLLRX12-E5]` (`e · ln 2 > 448 / 243 > 1`) -/

section Lemma43

/-- **`[KLLRX12-E5]` Exact Numerical Witness:** `e · ln 2 > (8/3)(56/81) = 448/243 > 1`. -/
theorem exp_one_mul_log_two_gt_448_div_243 :
    (448 / 243 : ℝ) < Real.exp 1 * Real.log 2 ∧ (1 : ℝ) < Real.exp 1 * Real.log 2 := by
  have he : (8 / 3 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hl : (56 / 81 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hprod : (8 / 3 : ℝ) * (56 / 81 : ℝ) < Real.exp 1 * Real.log 2 :=
    mul_lt_mul he hl.le (by norm_num) (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Corollary of `[KLLRX12-E5]`: `1 / (e · ln 2) < 1`. -/
theorem inv_exp_one_mul_log_two_lt_one : 1 / (Real.exp 1 * Real.log 2) < 1 :=
  (div_lt_one (by linarith [exp_one_mul_log_two_gt_448_div_243.2])).mpr
    exp_one_mul_log_two_gt_448_div_243.2

/-- Elementary entropy floor: `p · ln p ≥ -1 / e` for every `p ≥ 0`. -/
theorem mul_log_ge_neg_inv_exp_one {p : ℝ} (hp : 0 ≤ p) :
    -(1 / Real.exp 1) ≤ p * Real.log p := by
  rcases hp.eq_or_lt with rfl | hpos
  · simp; positivity
  · have he : 0 < Real.exp 1 := Real.exp_pos 1
    have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hpos he))
    rw [Real.log_div one_ne_zero (mul_pos hpos he).ne', Real.log_one, zero_sub,
      Real.log_mul hpos.ne' he.ne', Real.log_exp] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
    have hrhs : p * (1 / (p * Real.exp 1) - 1) = 1 / Real.exp 1 - p := by field_simp [hpos.ne', he.ne']
    rw [hrhs] at hmul; linarith

/-- Set `B_Δ(τ, ν) = {u ∈ U | 2^Δ ν(u) < τ(u)}` of `Δ`-bad elements (`KLLRX12` Section 4.1). -/
noncomputable def badSet {U : Type} [Fintype U] (τ ν : ProbDist U) (Δ : ℕ) : Finset U :=
  Finset.univ.filter fun u => (2 : ℝ) ^ Δ * ν.p u < τ.p u

/-- **Inline `Lemma 4.3` (`[KLLRX12-E5]`, zero external black-boxes):**
For any finite distributions `τ, ν` on `U` with `τ ≪ ν` and any integer `Δ ≥ 1`,
`τ(B_Δ(τ, ν)) ≤ (D_2(τ ‖ ν) + 1) / Δ`. -/
theorem lemma4_3_bad_set_prob_le {U : Type} [Fintype U]
    (τ ν : ProbDist U) {Δ : ℕ} (hΔ : 0 < Δ) (hac : ∀ u, 0 < τ.p u → 0 < ν.p u) :
    (∑ u ∈ badSet τ ν Δ, τ.p u) ≤ (klDiv2 τ ν + 1) / (Δ : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hΔ)]
  set B := badSet τ ν Δ
  set Bc := Finset.univ \ B
  have hsplit : klDiv2 τ ν =
      (∑ u ∈ B, if τ.p u ≤ 0 then 0 else τ.p u * log2 (τ.p u / ν.p u)) +
      (∑ u ∈ Bc, if τ.p u ≤ 0 then 0 else τ.p u * log2 (τ.p u / ν.p u)) := by
    unfold klDiv2; rw [add_comm, Finset.sum_sdiff (Finset.subset_univ B)]
  have hB_ge : (∑ u ∈ B, τ.p u) * (Δ : ℝ) ≤
      ∑ u ∈ B, if τ.p u ≤ 0 then 0 else τ.p u * log2 (τ.p u / ν.p u) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun u hu => ?_
    rcases (τ.nonneg u).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hrat : (2 : ℝ) ^ Δ ≤ τ.p u / ν.p u :=
        (le_div_iff₀ (hac u hpos)).mpr (Finset.mem_filter.mp hu).2.le
      have hlog : (Δ : ℝ) ≤ log2 (τ.p u / ν.p u) := by
        have h1 := log2_le_log2 (by positivity : (0 : ℝ) < (2 : ℝ) ^ Δ) hrat
        rwa [log2_pow, log2_two, mul_one] at h1
      simp only [not_le.mpr hpos, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left hlog hpos.le
  have hBc_ge : -1 ≤ ∑ u ∈ Bc, if τ.p u ≤ 0 then 0 else τ.p u * log2 (τ.p u / ν.p u) := by
    have hlogsum := log_sum_ineq Bc τ.p ν.p (fun u _ => τ.nonneg u) (fun u _ => ν.nonneg u)
      (fun u _ hν0 => by by_contra hne; linarith [hac u (lt_of_le_of_ne (τ.nonneg u) (Ne.symm hne))])
    have hrew : (∑ u ∈ Bc, if τ.p u ≤ 0 then 0 else τ.p u * log2 (τ.p u / ν.p u)) =
        (∑ u ∈ Bc, τ.p u * Real.log (τ.p u / ν.p u)) / Real.log 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => ?_
      rcases (τ.nonneg u).eq_or_lt with h0 | hpos
      · simp [← h0]
      · simp [not_le.mpr hpos, log2, mul_div_assoc]
    rw [hrew]
    set pBc := ∑ u ∈ Bc, τ.p u
    set qBc := ∑ u ∈ Bc, ν.p u
    have hqBc_le : qBc ≤ 1 := (Finset.sum_le_univ_sum_of_nonneg ν.nonneg).trans_eq ν.sum_one
    have hpBc_nn : 0 ≤ pBc := Finset.sum_nonneg fun u _ => τ.nonneg u
    have hlow_ln : -(1 / Real.exp 1) ≤ pBc * Real.log (pBc / qBc) := by
      rcases hpBc_nn.eq_or_lt with hp0 | hppos
      · rw [← hp0, zero_mul]; exact neg_nonpos.mpr (div_nonneg zero_le_one (Real.exp_pos 1).le)
      · obtain ⟨u, hu, hupos⟩ : ∃ u ∈ Bc, 0 < τ.p u := by
          by_contra hall; push Not at hall
          linarith [Finset.sum_eq_zero fun u hu => le_antisymm (hall u hu) (τ.nonneg u)]
        have hqpos : 0 < qBc :=
          lt_of_lt_of_le (hac u hupos) (Finset.single_le_sum (fun u' _ => ν.nonneg u') hu)
        exact (mul_log_ge_neg_inv_exp_one hppos.le).trans
          (mul_le_mul_of_nonneg_left (Real.log_le_log hppos ((le_div_iff₀ hqpos).mpr (by nlinarith)))
            hppos.le)
    have h1 := div_le_div_of_nonneg_right (hlow_ln.trans hlogsum) log_two_pos.le
    have h2 : -(1 / Real.exp 1) / Real.log 2 = -(1 / (Real.exp 1 * Real.log 2)) := by
      field_simp [log_two_ne_zero, (Real.exp_pos 1).ne']
    linarith [inv_exp_one_mul_log_two_lt_one]
  linarith

end Lemma43

/-! ## Section 3: Finite-Discrete `Protocol 4.1` & `Claim 4.2(1–3)` (`[KLLRX12-E3]`) -/

section Protocol41

/-- **Exact Finite Threshold Distribution (`ThresholdGrid`):**
Given any finite set `S : Finset ℝ` containing `0` and `1` with `S ⊆ [0, 1]`, sorting `S` into
`0 = t_0 < t_1 < ... < t_m = 1` produces a finite `ProbDist (Fin m)` whose right-endpoint
representative `rep i = t_{i+1}` satisfies `Pr[rep ≤ θ] = θ` **exactly** for every `θ ∈ S`. -/
structure ThresholdGrid (S : Finset ℝ) where
  m : Nat
  hm : 0 < m
  rep : Fin m → ℝ
  dist : ProbDist (Fin m)
  cdf_eq : ∀ θ ∈ S, (∑ i : Fin m, if rep i ≤ θ then dist.p i else 0) = θ

/-- Construct a `ThresholdGrid S` for any `S : Finset ℝ` with `0 ∈ S`, `1 ∈ S`, and `S ⊆ [0, 1]`
(purely finite distribution with zero approximation error). -/
noncomputable def mkThresholdGrid (S : Finset ℝ) (h0 : (0 : ℝ) ∈ S) (h1 : (1 : ℝ) ∈ S)
    (hsub : ∀ t ∈ S, 0 ≤ t ∧ t ≤ 1) : ThresholdGrid S := by
  let L : List ℝ := S.sort (· ≤ ·)
  have hlen_eq : L.length = S.card := S.length_sort (· ≤ ·)
  have hmem_L : ∀ x, x ∈ L ↔ x ∈ S := fun x => S.mem_sort (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnodup : L.Nodup := S.sort_nodup (· ≤ ·)
  have hstrict : L.Pairwise (· < ·) := List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp hsorted i j hi hj hij) fun heq =>
      Nat.ne_of_lt hij (Fin.val_eq_of_eq ((List.nodup_iff_injective_get.mp hnodup)
        (show L.get ⟨i, hi⟩ = L.get ⟨j, hj⟩ from heq)))
  have hcard_ge2 : 2 ≤ S.card := by
    have hsub2 : ({(0 : ℝ), 1} : Finset ℝ) ⊆ S := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    exact (Finset.card_pair (by norm_num : (0 : ℝ) ≠ 1)) ▸ Finset.card_le_card hsub2
  have hlen_ge2 : 2 ≤ L.length := hlen_eq ▸ hcard_ge2
  let m : Nat := L.length - 1
  have hm : 0 < m := by omega
  have hL0 : L[0]'(by omega) = 0 := by
    obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem ((hmem_L 0).mpr h0)
    have h0S : L[0]'(by omega) ∈ S := (hmem_L _).mp (List.getElem_mem (by omega))
    have hge : (0 : ℝ) ≤ L[0]'(by omega) := (hsub (L[0]'(by omega)) h0S).1
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact hLk
    · linarith [List.pairwise_iff_getElem.mp hstrict 0 k (by omega) hk hkpos]
  have hLm : L[m]'(by omega) = 1 := by
    obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem ((hmem_L 1).mpr h1)
    have hmS : L[m]'(by omega) ∈ S := (hmem_L _).mp (List.getElem_mem (by omega))
    have hle1 : L[m]'(by omega) ≤ 1 := (hsub (L[m]'(by omega)) hmS).2
    rcases (Nat.le_of_lt_succ (by omega : k < m + 1)).eq_or_lt with rfl | hklt
    · exact hLk
    · linarith [List.pairwise_iff_getElem.mp hstrict k m hk (by omega) hklt]
  have htelescope : ∀ (k : Nat) (hk : k ≤ m),
      (∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < k),
        (L[i.val + 1]'(by omega) - L[i.val]'(by omega))) = L[k]'(by omega) - L[0]'(by omega) := by
    intro k hk; induction k with
    | zero => simp
    | succ r ih =>
        let rFin : Fin m := ⟨r, by omega⟩
        have hfilt : (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < r + 1) =
            insert rFin ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < r)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, rFin]; omega
        rw [hfilt, Finset.sum_insert (by simp [rFin]), ih (Nat.le_of_succ_le hk)]; ring
  refine {
    m := m, hm := hm, rep := fun i => L[i.val + 1]'(by omega)
    dist := {
      p := fun i => L[i.val + 1]'(by omega) - L[i.val]'(by omega)
      nonneg := fun i => sub_nonneg.mpr (List.pairwise_iff_getElem.mp hsorted i.val (i.val + 1)
        (by omega) (by omega) (Nat.lt_succ_self i.val))
      sum_one := by
        have hall : (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < m) =
            Finset.univ := by ext i; simp
        have h := htelescope m le_rfl; rw [hall, hLm, hL0, sub_zero] at h; exact h }
    cdf_eq := fun θ hθ => by
      obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem ((hmem_L θ).mpr hθ)
      have hcond : ∀ i : Fin m, (L[i.val + 1]'(by omega) ≤ θ) ↔ i.val < k := fun i => by
        rw [← hLk]
        refine ⟨fun hle => by
            by_contra hnot
            linarith [List.pairwise_iff_getElem.mp hstrict k (i.val + 1) hk (by omega) (by omega)],
          fun hlt => ?_⟩
        rcases (Nat.succ_le_of_lt hlt).eq_or_lt with heq | hlt'
        · subst heq; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hstrict (i.val + 1) k (by omega) hk hlt').le
      have hrew : (∑ i : Fin m, if L[i.val + 1]'(by omega) ≤ θ then
            L[i.val + 1]'(by omega) - L[i.val]'(by omega) else 0) =
          ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < k),
            (L[i.val + 1]'(by omega) - L[i.val]'(by omega)) := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ => by simp only [hcond i]
      rw [hrew, htelescope k (by omega), hLk, hL0, sub_zero] }

/-- Joint conjunction CDF on `ThresholdGrid S`: `Pr[rep ≤ θ₁ ∧ rep ≤ θ₂] = min θ₁ θ₂` for `θ₁, θ₂ ∈ S`. -/
theorem ThresholdGrid.cdf_and_eq {S : Finset ℝ} (G : ThresholdGrid S) {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ S) (h₂ : θ₂ ∈ S) :
    (∑ i : Fin G.m, if G.rep i ≤ θ₁ ∧ G.rep i ≤ θ₂ then G.dist.p i else 0) = min θ₁ θ₂ := by
  have hmin : min θ₁ θ₂ ∈ S := by
    rcases le_total θ₁ θ₂ with h | h <;> [rwa [min_eq_left h]; rwa [min_eq_right h]]
  simp_rw [← le_min_iff]; exact G.cdf_eq (min θ₁ θ₂) hmin

/-- **`[KLLRX12-E3]` Global Threshold Set `T_α` (strictly independent of private inputs `(x, y)`):**
Union of `{0, 1}` with all `{p_A(x, u) / 2^Δ}` and `{q_B(y, u)}` across ALL `(x, y, u) ∈ X × Y × U`. -/
noncomputable def globalAlphaThresholds {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) (Δ : ℕ) : Finset ℝ :=
  ({0, 1} : Finset ℝ) ∪
    (Finset.univ.image fun xu : X × Transcript π => π.aliceFactor xu.1 xu.2 / (2 : ℝ) ^ Δ) ∪
    (Finset.univ.image fun yu : Y × Transcript π => guardedQB π μ yu.1 yu.2)

/-- **`[KLLRX12-E3]` Global Threshold Set `T_β` (strictly independent of private inputs `(x, y)`):**
Union of `{0, 1}` with all `{q_A(x, u)}` and `{p_B(y, u) / 2^Δ}` across ALL `(x, y, u) ∈ X × Y × U`. -/
noncomputable def globalBetaThresholds {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty Y] (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) (Δ : ℕ) : Finset ℝ :=
  ({0, 1} : Finset ℝ) ∪
    (Finset.univ.image fun xu : X × Transcript π => guardedQA π μ xu.1 xu.2) ∪
    (Finset.univ.image fun yu : Y × Transcript π => π.bobFactor yu.1 yu.2 / (2 : ℝ) ^ Δ)

/-- Every element of `globalAlphaThresholds` lies in `[0, 1]`. -/
theorem globalAlphaThresholds_subset {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X]
    (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) (Δ : ℕ) :
    (0 : ℝ) ∈ globalAlphaThresholds π μ Δ ∧ (1 : ℝ) ∈ globalAlphaThresholds π μ Δ ∧
      ∀ t ∈ globalAlphaThresholds π μ Δ, 0 ≤ t ∧ t ≤ 1 := by
  unfold globalAlphaThresholds; refine ⟨by simp, by simp, fun t ht => ?_⟩
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and] at ht
  rcases ht with ((rfl | rfl) | ⟨xu, rfl⟩) | ⟨yu, rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨div_nonneg (π.aliceFactor_bounds xu.1 xu.2).1 (by positivity),
      (div_le_one (by positivity)).mpr ((π.aliceFactor_bounds xu.1 xu.2).2.trans (one_le_pow₀ (by norm_num)))⟩
  · exact guardedQB_bounds π μ yu.1 yu.2

/-- Every element of `globalBetaThresholds` lies in `[0, 1]`. -/
theorem globalBetaThresholds_subset {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) (Δ : ℕ) :
    (0 : ℝ) ∈ globalBetaThresholds π μ Δ ∧ (1 : ℝ) ∈ globalBetaThresholds π μ Δ ∧
      ∀ t ∈ globalBetaThresholds π μ Δ, 0 ≤ t ∧ t ≤ 1 := by
  unfold globalBetaThresholds; refine ⟨by simp, by simp, fun t ht => ?_⟩
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and] at ht
  rcases ht with ((rfl | rfl) | ⟨xu, rfl⟩) | ⟨yu, rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact guardedQA_bounds π μ xu.1 xu.2
  · exact ⟨div_nonneg (π.bobFactor_bounds yu.1 yu.2).1 (by positivity),
      (div_le_one (by positivity)).mpr ((π.bobFactor_bounds yu.1 yu.2).2.trans (one_le_pow₀ (by norm_num)))⟩

/-- Finite-discrete `Protocol 4.1` single-experiment configuration built over global
input-independent `ThresholdGrid`s `G_α, G_β` (`[KLLRX12-E3]`). -/
structure SingleExpConfig {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) (Δ : ℕ) where
  gridA : ThresholdGrid (globalAlphaThresholds π μ Δ)
  gridB : ThresholdGrid (globalBetaThresholds π μ Δ)

/-- Canonical `SingleExpConfig` via `mkThresholdGrid`. -/
noncomputable def mkSingleExpConfig {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) (Δ : ℕ) : SingleExpConfig π μ Δ :=
  let hA := globalAlphaThresholds_subset π μ Δ
  let hB := globalBetaThresholds_subset π μ Δ
  { gridA := mkThresholdGrid _ hA.1 hA.2.1 hA.2.2
    gridB := mkThresholdGrid _ hB.1 hB.2.1 hB.2.2 }

/-- Single-experiment coin space `U × Fin m_α × Fin m_β` (input-independent). -/
abbrev SingleCoin {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {π : TwoPartyProtocol X Y Z} {μ : ProbDist (X × Y)} {Δ : ℕ}
    (cfg : SingleExpConfig π μ Δ) : Type :=
  Transcript π × Fin cfg.gridA.m × Fin cfg.gridB.m

/-- Nonempty witness for `SingleCoin cfg`. -/
instance instNonemptySingleCoin {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {π : TwoPartyProtocol X Y Z} {μ : ProbDist (X × Y)} {Δ : ℕ}
    (cfg : SingleExpConfig π μ Δ) : Nonempty (SingleCoin cfg) :=
  ⟨(Classical.arbitrary _, ⟨0, cfg.gridA.hm⟩, ⟨0, cfg.gridB.hm⟩)⟩

/-- Exact input-independent finite product distribution `Unif(U) ⊗ D_α ⊗ D_β` for `Protocol 4.1`. -/
noncomputable def singleCoinDist {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {π : TwoPartyProtocol X Y Z} {μ : ProbDist (X × Y)} {Δ : ℕ}
    (cfg : SingleExpConfig π μ Δ) : ProbDist (SingleCoin cfg) where
  p c := (Fintype.card (Transcript π) : ℝ)⁻¹ * cfg.gridA.dist.p c.2.1 * cfg.gridB.dist.p c.2.2
  nonneg c := mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (cfg.gridA.dist.nonneg c.2.1)) (cfg.gridB.dist.nonneg c.2.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ u : Transcript π,
        (∑ ab : Fin cfg.gridA.m × Fin cfg.gridB.m,
          (Fintype.card (Transcript π) : ℝ)⁻¹ * cfg.gridA.dist.p (u, ab).2.1 *
            cfg.gridB.dist.p (u, ab).2.2) =
        (Fintype.card (Transcript π) : ℝ)⁻¹ := fun _ => by
      rw [Fintype.sum_prod_type]; dsimp only
      simp_rw [← Finset.mul_sum, cfg.gridB.dist.sum_one, mul_one, ← Finset.mul_sum,
        cfg.gridA.dist.sum_one, mul_one]
    rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Alice's acceptance test in `Protocol 4.1`: `a ≤ p_A(x, u) / 2^Δ ∧ b ≤ q_A(x, u)`. -/
def aliceAccept41 {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {π : TwoPartyProtocol X Y Z} {μ : ProbDist (X × Y)} {Δ : ℕ}
    (cfg : SingleExpConfig π μ Δ) (x : X) (c : SingleCoin cfg) : Prop :=
  cfg.gridA.rep c.2.1 ≤ π.aliceFactor x c.1 / (2 : ℝ) ^ Δ ∧
  cfg.gridB.rep c.2.2 ≤ guardedQA π μ x c.1

/-- Bob's acceptance test in `Protocol 4.1`: `a ≤ q_B(y, u) ∧ b ≤ p_B(y, u) / 2^Δ`. -/
def bobAccept41 {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {π : TwoPartyProtocol X Y Z} {μ : ProbDist (X × Y)} {Δ : ℕ}
    (cfg : SingleExpConfig π μ Δ) (y : Y) (c : SingleCoin cfg) : Prop :=
  cfg.gridA.rep c.2.1 ≤ guardedQB π μ y c.1 ∧
  cfg.gridB.rep c.2.2 ≤ π.bobFactor y c.1 / (2 : ℝ) ^ Δ

private theorem singleCoin_fiber_prob {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] {π : TwoPartyProtocol X Y Z} {μ : ProbDist (X × Y)} {Δ : ℕ}
    (cfg : SingleExpConfig π μ Δ) (u : Transcript π) {θA θB : ℝ}
    (hA : θA ∈ globalAlphaThresholds π μ Δ) (hB : θB ∈ globalBetaThresholds π μ Δ) :
    (∑ ab : Fin cfg.gridA.m × Fin cfg.gridB.m,
      if cfg.gridA.rep ab.1 ≤ θA ∧ cfg.gridB.rep ab.2 ≤ θB then
        (singleCoinDist cfg).p (u, ab) else 0) =
      (Fintype.card (Transcript π) : ℝ)⁻¹ * θA * θB := by
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ a : Fin cfg.gridA.m,
      (∑ b : Fin cfg.gridB.m,
        if cfg.gridA.rep a ≤ θA ∧ cfg.gridB.rep b ≤ θB then
          (singleCoinDist cfg).p (u, a, b) else 0) =
      (if cfg.gridA.rep a ≤ θA then (Fintype.card (Transcript π) : ℝ)⁻¹ * cfg.gridA.dist.p a
        else 0) *
      (∑ b : Fin cfg.gridB.m, if cfg.gridB.rep b ≤ θB then cfg.gridB.dist.p b else 0) := fun a => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [singleCoinDist]
    by_cases ha : cfg.gridA.rep a ≤ θA <;> by_cases hb : cfg.gridB.rep b ≤ θB <;> simp [ha, hb]
  dsimp only; simp_rw [hsplit, ← Finset.sum_mul, cfg.gridB.cdf_eq _ hB]
  congr 1
  have hfact : (∑ a : Fin cfg.gridA.m,
      if cfg.gridA.rep a ≤ θA then (Fintype.card (Transcript π) : ℝ)⁻¹ * cfg.gridA.dist.p a
      else 0) =
      (Fintype.card (Transcript π) : ℝ)⁻¹ *
        ∑ a : Fin cfg.gridA.m, if cfg.gridA.rep a ≤ θA then cfg.gridA.dist.p a else 0 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  rw [hfact, cfg.gridA.cdf_eq _ hA]

/-- **`Claim 4.2(1a)` (Alice's Exact Acceptance Probability):**
`Pr[aliceAccept41 x] = 1 / (|U| · 2^Δ)` for EVERY `x : X` (including `μ_X(x) = 0` via `[KLLRX12-E4]`). -/
theorem claim4_2_alice_accept {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {π : TwoPartyProtocol X Y Z} {μ : ProbDist (X × Y)} {Δ : ℕ}
    (cfg : SingleExpConfig π μ Δ) (x : X) :
    probOf (singleCoinDist cfg) (aliceAccept41 cfg x) =
      1 / ((Fintype.card (Transcript π) : ℝ) * (2 : ℝ) ^ Δ) := by
  unfold probOf; rw [Fintype.sum_prod_type]
  have hinner : ∀ u : Transcript π, (∑ ab : Fin cfg.gridA.m × Fin cfg.gridB.m,
      if aliceAccept41 cfg x (u, ab) then (singleCoinDist cfg).p (u, ab) else 0) =
      (1 / ((Fintype.card (Transcript π) : ℝ) * (2 : ℝ) ^ Δ)) * (aliceMargDist π μ x).p u := fun u => by
    have hmA : π.aliceFactor x u / (2 : ℝ) ^ Δ ∈ globalAlphaThresholds π μ Δ :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, u), Finset.mem_univ _, rfl⟩))
    have hmB : guardedQA π μ x u ∈ globalBetaThresholds π μ Δ :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, u), Finset.mem_univ _, rfl⟩))
    rw [show (1 / ((Fintype.card (Transcript π) : ℝ) * (2 : ℝ) ^ Δ)) *
      (aliceMargDist π μ x).p u = (Fintype.card (Transcript π) : ℝ)⁻¹ *
      (π.aliceFactor x u / (2 : ℝ) ^ Δ) * guardedQA π μ x u by dsimp only [aliceMargDist]; ring,
      ← singleCoin_fiber_prob cfg u hmA hmB]
    exact Finset.sum_congr rfl fun ab _ => by unfold aliceAccept41; split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun u _ => hinner u, ← Finset.mul_sum, (aliceMargDist π μ x).sum_one, mul_one]

/-- **`Claim 4.2(1b)` (Bob's Exact Acceptance Probability):**
`Pr[bobAccept41 y] = 1 / (|U| · 2^Δ)` for EVERY `y : Y`. -/
theorem claim4_2_bob_accept {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {π : TwoPartyProtocol X Y Z} {μ : ProbDist (X × Y)} {Δ : ℕ}
    (cfg : SingleExpConfig π μ Δ) (y : Y) :
    probOf (singleCoinDist cfg) (bobAccept41 cfg y) =
      1 / ((Fintype.card (Transcript π) : ℝ) * (2 : ℝ) ^ Δ) := by
  unfold probOf; rw [Fintype.sum_prod_type]
  have hinner : ∀ u : Transcript π, (∑ ab : Fin cfg.gridA.m × Fin cfg.gridB.m,
      if bobAccept41 cfg y (u, ab) then (singleCoinDist cfg).p (u, ab) else 0) =
      (1 / ((Fintype.card (Transcript π) : ℝ) * (2 : ℝ) ^ Δ)) * (bobMargDist π μ y).p u := fun u => by
    have hmA : guardedQB π μ y u ∈ globalAlphaThresholds π μ Δ :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y, u), Finset.mem_univ _, rfl⟩)
    have hmB : π.bobFactor y u / (2 : ℝ) ^ Δ ∈ globalBetaThresholds π μ Δ :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y, u), Finset.mem_univ _, rfl⟩)
    rw [show (1 / ((Fintype.card (Transcript π) : ℝ) * (2 : ℝ) ^ Δ)) *
      (bobMargDist π μ y).p u = (Fintype.card (Transcript π) : ℝ)⁻¹ *
      guardedQB π μ y u * (π.bobFactor y u / (2 : ℝ) ^ Δ) by dsimp only [bobMargDist]; ring,
      ← singleCoin_fiber_prob cfg u hmA hmB]
    exact Finset.sum_congr rfl fun ab _ => by unfold bobAccept41; split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun u _ => hinner u, ← Finset.mul_sum, (bobMargDist π μ y).sum_one, mul_one]

/-- Exact probability that `Protocol 4.1` outputs a specific transcript `u`:
`Pr[both accept ∧ output = u] = (1 / |U|) · min(p_A/2^Δ, q_B) · min(q_A, p_B/2^Δ)`. -/
theorem claim4_2_both_output_u {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {π : TwoPartyProtocol X Y Z} {μ : ProbDist (X × Y)} {Δ : ℕ}
    (cfg : SingleExpConfig π μ Δ) (x : X) (y : Y) (u : Transcript π) :
    probOf (singleCoinDist cfg) (fun c => aliceAccept41 cfg x c ∧ bobAccept41 cfg y c ∧ c.1 = u) =
      (Fintype.card (Transcript π) : ℝ)⁻¹ *
        min (π.aliceFactor x u / (2 : ℝ) ^ Δ) (guardedQB π μ y u) *
        min (guardedQA π μ x u) (π.bobFactor y u / (2 : ℝ) ^ Δ) := by
  unfold probOf; dsimp only; rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
  · have hm1 : π.aliceFactor x u / (2 : ℝ) ^ Δ ∈ globalAlphaThresholds π μ Δ :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, u), Finset.mem_univ _, rfl⟩))
    have hm2 : guardedQB π μ y u ∈ globalAlphaThresholds π μ Δ :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y, u), Finset.mem_univ _, rfl⟩)
    have hm3 : guardedQA π μ x u ∈ globalBetaThresholds π μ Δ :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, u), Finset.mem_univ _, rfl⟩))
    have hm4 : π.bobFactor y u / (2 : ℝ) ^ Δ ∈ globalBetaThresholds π μ Δ :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y, u), Finset.mem_univ _, rfl⟩)
    have hmA : min (π.aliceFactor x u / (2 : ℝ) ^ Δ) (guardedQB π μ y u) ∈ globalAlphaThresholds π μ Δ := by
      rcases le_total (π.aliceFactor x u / (2 : ℝ) ^ Δ) (guardedQB π μ y u) with h | h <;>
        [rwa [min_eq_left h]; rwa [min_eq_right h]]
    have hmB : min (guardedQA π μ x u) (π.bobFactor y u / (2 : ℝ) ^ Δ) ∈ globalBetaThresholds π μ Δ := by
      rcases le_total (guardedQA π μ x u) (π.bobFactor y u / (2 : ℝ) ^ Δ) with h | h <;>
        [rwa [min_eq_left h]; rwa [min_eq_right h]]
    rw [← singleCoin_fiber_prob cfg u hmA hmB]
    refine Finset.sum_congr rfl fun ab _ => ?_
    unfold aliceAccept41 bobAccept41; dsimp only
    split_ifs with hL hR hR'
    · rfl
    · exfalso; apply hR; simp only [le_min_iff]; exact ⟨⟨hL.1.1, hL.2.1.1⟩, ⟨hL.1.2, hL.2.1.2⟩⟩
    · exfalso; apply hL; simp only [le_min_iff] at hR'; exact ⟨⟨hR'.1.1, hR'.2.1⟩, ⟨hR'.1.2, hR'.2.2⟩, rfl⟩
    · rfl
  · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by dsimp only; split_ifs with h; exact absurd h.2.2 hne; rfl
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- **`Claim 4.2(2–3)` (`KLLRX12` Eq. 7, Acceptance Bounds, & Exact TV Closeness):**
Let `B = B_Δ(Π_{x,y}, ν_A(x)) ∪ B_Δ(Π_{x,y}, ν_B(y))` and `γ = Π_{x,y}(B)`. Then:
1. `(1 - γ) / (|U| · 2^{2Δ}) ≤ Pr[both accept] ≤ 1 / (|U| · 2^{2Δ})`;
2. Whenever `η := Pr[both accept] > 0`, for every `S : Finset (Transcript π)`,
   `|Π_{x,y}(S) - Pr[output ∈ S | both accept]| ≤ γ`. -/
theorem claim4_2_both_accept_and_tv {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] {π : TwoPartyProtocol X Y Z} {μ : ProbDist (X × Y)} {Δ : ℕ}
    (cfg : SingleExpConfig π μ Δ) (x : X) (y : Y) :
    let τ := π.transcriptDist x y
    let B := badSet τ (aliceMargDist π μ x) Δ ∪ badSet τ (bobMargDist π μ y) Δ
    let γ := ∑ u ∈ B, τ.p u
    let η := probOf (singleCoinDist cfg) (fun c => aliceAccept41 cfg x c ∧ bobAccept41 cfg y c)
    (1 - γ) / ((Fintype.card (Transcript π) : ℝ) * (2 : ℝ) ^ (2 * Δ)) ≤ η ∧
    η ≤ 1 / ((Fintype.card (Transcript π) : ℝ) * (2 : ℝ) ^ (2 * Δ)) ∧
    (0 < η → ∀ S : Finset (Transcript π),
      |(∑ u ∈ S, τ.p u) -
        probOf (singleCoinDist cfg)
          (fun c => aliceAccept41 cfg x c ∧ bobAccept41 cfg y c ∧ c.1 ∈ S) / η| ≤ γ) := by
  dsimp only
  set τ := π.transcriptDist x y
  set B := badSet τ (aliceMargDist π μ x) Δ ∪ badSet τ (bobMargDist π μ y) Δ
  set γ := ∑ u ∈ B, τ.p u
  set η := probOf (singleCoinDist cfg) (fun c => aliceAccept41 cfg x c ∧ bobAccept41 cfg y c)
  let pOut (u : Transcript π) : ℝ :=
    probOf (singleCoinDist cfg) (fun c => aliceAccept41 cfg x c ∧ bobAccept41 cfg y c ∧ c.1 = u)
  have hpOut_nn : ∀ u, 0 ≤ pOut u := fun _ => probOf_nonneg _ _
  have hpOut_le : ∀ u, pOut u ≤ τ.p u / ((Fintype.card (Transcript π) : ℝ) * (2 : ℝ) ^ (2 * Δ)) := by
    intro u; dsimp only [pOut]; rw [claim4_2_both_output_u cfg x y u]
    have hm2_nn : 0 ≤ min (guardedQA π μ x u) (π.bobFactor y u / (2 : ℝ) ^ Δ) :=
      le_min (guardedQA_bounds π μ x u).1 (div_nonneg (π.bobFactor_bounds y u).1 (by positivity))
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (inv_nonneg.mpr (Nat.cast_nonneg _))) (min_le_right _ _) hm2_nn
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (div_nonneg (π.aliceFactor_bounds x u).1 (by positivity)))).trans_eq ?_
    have hτ : τ.p u = π.aliceFactor x u * π.bobFactor y u := twoParty_transcript_product π x y u
    rw [hτ, show (2 : ℝ) ^ (2 * Δ) = (2 : ℝ) ^ Δ * (2 : ℝ) ^ Δ by rw [two_mul, pow_add]]; ring
  have hpOut_eq : ∀ u, u ∉ B →
      pOut u = τ.p u / ((Fintype.card (Transcript π) : ℝ) * (2 : ℝ) ^ (2 * Δ)) := fun u hu => by
    have hnotA : τ.p u ≤ (2 : ℝ) ^ Δ * (aliceMargDist π μ x).p u := not_lt.mp fun hlt =>
      hu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    have hnotB : τ.p u ≤ (2 : ℝ) ^ Δ * (bobMargDist π μ y).p u := not_lt.mp fun hlt =>
      hu (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    have hτ : τ.p u = π.aliceFactor x u * π.bobFactor y u := twoParty_transcript_product π x y u
    dsimp only [pOut]; rw [claim4_2_both_output_u cfg x y u]
    rcases (π.aliceFactor_bounds x u).1.eq_or_lt with ha0 | hapos
    · rw [← ha0, zero_div, min_eq_left (guardedQB_bounds π μ y u).1, mul_zero, zero_mul,
        hτ, ← ha0, zero_mul, zero_div]
    · rcases (π.bobFactor_bounds y u).1.eq_or_lt with hb0 | hbpos
      · rw [← hb0, zero_div, min_eq_right (guardedQA_bounds π μ x u).1, mul_zero,
          hτ, ← hb0, mul_zero, zero_div]
      · have hleA : π.bobFactor y u / (2 : ℝ) ^ Δ ≤ guardedQA π μ x u := by
          dsimp only [aliceMargDist] at hnotA; rw [hτ] at hnotA
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ Δ)]
          exact le_of_mul_le_mul_left (by linarith) hapos
        have hleB : π.aliceFactor x u / (2 : ℝ) ^ Δ ≤ guardedQB π μ y u := by
          dsimp only [bobMargDist] at hnotB; rw [hτ] at hnotB
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ Δ)]
          exact le_of_mul_le_mul_left (by linarith) hbpos
        rw [min_eq_left hleB, min_eq_right hleA, hτ,
          show (2 : ℝ) ^ (2 * Δ) = (2 : ℝ) ^ Δ * (2 : ℝ) ^ Δ by rw [two_mul, pow_add]]; ring
  have hsum_S : ∀ S : Finset (Transcript π),
      probOf (singleCoinDist cfg) (fun c => aliceAccept41 cfg x c ∧ bobAccept41 cfg y c ∧ c.1 ∈ S) =
      ∑ u ∈ S, pOut u := fun S => by
    dsimp only [pOut, probOf]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h1 : aliceAccept41 cfg x c ∧ bobAccept41 cfg y c
    · by_cases hS : c.1 ∈ S
      · simp only [h1.1, h1.2, hS, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single c.1]; · simp only [and_self, ↓reduceIte]
        · intro u _ hne; simp [hne.symm]
        · intro hn; exact absurd hS hn
      · simp only [h1.1, h1.2, hS, and_false, ↓reduceIte]; symm
        exact Finset.sum_eq_zero fun u hu => by have : c.1 ≠ u := fun heq => hS (heq ▸ hu); simp [this]
    · have hnot : ¬ (aliceAccept41 cfg x c ∧ bobAccept41 cfg y c ∧ c.1 ∈ S) := fun ⟨ha, hb, _⟩ => h1 ⟨ha, hb⟩
      simp only [hnot, ↓reduceIte]; symm; exact Finset.sum_eq_zero fun u _ => by
        have : ¬ (aliceAccept41 cfg x c ∧ bobAccept41 cfg y c ∧ c.1 = u) := fun ⟨ha, hb, _⟩ => h1 ⟨ha, hb⟩
        simp [this]
  have hη_eq : η = ∑ u : Transcript π, pOut u :=
    (probOf_congr _ fun _ => by simp).symm.trans (hsum_S Finset.univ)
  have hη_ub : η ≤ 1 / ((Fintype.card (Transcript π) : ℝ) * (2 : ℝ) ^ (2 * Δ)) := by
    rw [hη_eq]; exact (Finset.sum_le_sum fun u _ => hpOut_le u).trans_eq (by rw [← Finset.sum_div, τ.sum_one])
  have hη_lb : (1 - γ) / ((Fintype.card (Transcript π) : ℝ) * (2 : ℝ) ^ (2 * Δ)) ≤ η := by
    rw [hη_eq]
    have h1 := Finset.sum_le_univ_sum_of_nonneg hpOut_nn (s := Finset.univ \ B)
    have h2 : (∑ u ∈ Finset.univ \ B, pOut u) =
        (∑ u ∈ Finset.univ \ B, τ.p u) / ((Fintype.card (Transcript π) : ℝ) * (2 : ℝ) ^ (2 * Δ)) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun u hu => hpOut_eq u (Finset.mem_sdiff.mp hu).2
    have hs := Finset.sum_sdiff (Finset.subset_univ B) (f := τ.p); rw [τ.sum_one] at hs
    rw [show ∑ u ∈ Finset.univ \ B, τ.p u = 1 - γ by linarith] at h2; linarith
  refine ⟨hη_lb, hη_ub, fun hη_pos S => ?_⟩
  have h1sided : ∀ T : Finset (Transcript π), (∑ u ∈ T, τ.p u) - (∑ u ∈ T, pOut u) / η ≤ γ := by
    intro T
    have hsdiff_eq : T \ (T ∩ B) = T \ B := by ext u; simp
    have hsplit_τ : (∑ u ∈ T, τ.p u) = (∑ u ∈ T ∩ B, τ.p u) + (∑ u ∈ T \ B, τ.p u) := by
      have h := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := T) (s₂ := B)) (f := τ.p)
      rw [hsdiff_eq] at h; linarith
    have hsplit_p : (∑ u ∈ T, pOut u) = (∑ u ∈ T ∩ B, pOut u) + (∑ u ∈ T \ B, pOut u) := by
      have h := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := T) (s₂ := B)) (f := pOut)
      rw [hsdiff_eq] at h; linarith
    have hTB_le : ∑ u ∈ T ∩ B, τ.p u ≤ γ :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun u _ _ => τ.nonneg u
    have hTB_p_nn : 0 ≤ (∑ u ∈ T ∩ B, pOut u) / η :=
      div_nonneg (Finset.sum_nonneg fun u _ => hpOut_nn u) hη_pos.le
    have hGood : (∑ u ∈ T \ B, τ.p u) ≤ (∑ u ∈ T \ B, pOut u) / η := by
      have heq : (∑ u ∈ T \ B, pOut u) =
          (∑ u ∈ T \ B, τ.p u) / ((Fintype.card (Transcript π) : ℝ) * (2 : ℝ) ^ (2 * Δ)) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun u hu => hpOut_eq u (Finset.mem_sdiff.mp hu).2
      rw [heq]
      have hden_pos : (0 : ℝ) < (Fintype.card (Transcript π) : ℝ) * (2 : ℝ) ^ (2 * Δ) :=
        mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)
      have hprod_le : (Fintype.card (Transcript π) : ℝ) * (2 : ℝ) ^ (2 * Δ) * η ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hη_ub hden_pos.le
        rwa [mul_one_div_cancel hden_pos.ne'] at this
      rw [le_div_iff₀ hη_pos, le_div_iff₀ hden_pos]
      have hmul := mul_le_mul_of_nonneg_left hprod_le (Finset.sum_nonneg (s := T \ B) fun u _ => τ.nonneg u)
      linarith
    rw [hsplit_τ, hsplit_p, add_div]; linarith
  rw [hsum_S S, abs_le]; refine ⟨?_, h1sided S⟩
  have hcomp := h1sided (Finset.univ \ S)
  have hτc : (∑ u ∈ Finset.univ \ S, τ.p u) = 1 - ∑ u ∈ S, τ.p u := by
    have hs := Finset.sum_sdiff (Finset.subset_univ S) (f := τ.p); rw [τ.sum_one] at hs; linarith
  have hpc : (∑ u ∈ Finset.univ \ S, pOut u) / η = 1 - (∑ u ∈ S, pOut u) / η := by
    have hs := Finset.sum_sdiff (Finset.subset_univ S) (f := pOut); rw [← hη_eq] at hs
    have hdiv : (∑ u ∈ Finset.univ \ S, pOut u) / η + (∑ u ∈ S, pOut u) / η = 1 := by
      rw [← add_div, hs, div_self hη_pos.ne']
    linarith
  linarith

end Protocol41

/-! ## Section 4: Ceiling-Safe `Protocol 4.4`, `Claim 4.6(1–2)`, `Claim 4.7`, & `[KLLRX12-E2]` -/

section Protocol44AndCompression

/-- Integer `Δ_nat = ⌈(4 / δ) (8 I / δ + 1)⌉` (`[KLLRX12-E2]`, pure natural-number powers). -/
noncomputable def paramDelta (I δ : ℝ) : ℕ :=
  Nat.ceil ((4 / δ) * (8 * I / δ + 1))

/-- Integer `T_nat = ⌈|U| · 2^{Δ_nat} · ln(8 / δ)⌉` (`[KLLRX12-E2]`). -/
noncomputable def paramT (cardU Δ : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil ((cardU : ℝ) * (2 : ℝ) ^ Δ * Real.log (8 / δ))

/-- Integer `k_nat = Δ_nat + ⌈log₂((128 / δ) · ln(8 / δ)²)⌉` with `[KLLRX12-E2]` `64 → 128` slack. -/
noncomputable def paramK (Δ : ℕ) (δ : ℝ) : ℕ :=
  Δ + Nat.ceil (log2 ((128 / δ) * (Real.log (8 / δ)) ^ 2))

/-- **`[KLLRX12-E2]` Refutation of Unpadded `64` Slack:**
When `T = ⌈X⌉ > X` (non-integer ceiling) and `2^k = 2^Δ · (64 / δ) · ln(8 / δ)²`, the collision
upper bound `4 T² / ((|U| 2^Δ)² · 2^{2k})` strictly exceeds `(δ / 16) · 2^{-(k + Δ)}`. -/
theorem e2_unpadded_64_ceiling_violation {Xval Tval δ pow2Delta pow2K cardU : ℝ}
    (hXpos : 0 < Xval) (hTgt : Xval < Tval) (hδ : 0 < δ) (h2D : 0 < pow2Delta)
    (hcard : 0 < cardU) (hXeq : Xval = cardU * pow2Delta * Real.log (8 / δ))
    (hKeq : pow2K = pow2Delta * (64 / δ) * (Real.log (8 / δ)) ^ 2) :
    (δ / 16) / (pow2K * pow2Delta) < 4 * Tval ^ 2 / ((cardU * pow2Delta) ^ 2 * pow2K ^ 2) := by
  have hlog_pos : 0 < Real.log (8 / δ) := by
    by_contra hle; push Not at hle
    have : Xval ≤ 0 := by rw [hXeq]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  have hKpos : 0 < pow2K := by rw [hKeq]; positivity
  have hsq : Xval ^ 2 < Tval ^ 2 := by nlinarith
  have hbase : 4 * Xval ^ 2 / ((cardU * pow2Delta) ^ 2 * pow2K ^ 2) =
      (δ / 16) / (pow2K * pow2Delta) := by
    rw [hXeq, hKeq]; field_simp [hδ.ne', h2D.ne', hcard.ne', hlog_pos.ne']; ring
  rw [← hbase]; exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- **`[KLLRX12-E2]` Parameter Lower & Upper Bounds (`C = 64` Preserved with `64 → 128` Slack):**
For all `I ≥ 0`, `0 < δ ≤ 1`, and `1 ≤ cardU`:
1. `4 ≤ Δ_nat`, `1 ≤ T_nat`, and `(T_nat : ℝ) ≥ cardU * 2^{Δ_nat} * ln(8 / δ)`;
2. `4 * T_nat² / ((cardU * 2^{Δ_nat})² * 2^{2 k_nat}) ≤ (δ / 16) / 2^{k_nat + Δ_nat}`;
3. `(k_nat + Δ_nat : ℝ) ≤ 64 * (I / δ² + 1 / δ)` (preserves exact `C = 64`). -/
theorem e2_protocol44_param_bounds {I δ : ℝ} {cardU : ℕ}
    (hI : 0 ≤ I) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hU : 1 ≤ cardU) :
    let Δ := paramDelta I δ
    let T := paramT cardU Δ δ
    let k := paramK Δ δ
    4 ≤ Δ ∧ 1 ≤ T ∧
    (cardU : ℝ) * (2 : ℝ) ^ Δ * Real.log (8 / δ) ≤ (T : ℝ) ∧
    4 * (T : ℝ) ^ 2 / (((cardU : ℝ) * (2 : ℝ) ^ Δ) ^ 2 * ((2 : ℝ) ^ k) ^ 2) ≤
      (δ / 16) / (2 : ℝ) ^ (k + Δ) ∧
    ((k + Δ : ℕ) : ℝ) ≤ 64 * (I / δ ^ 2 + 1 / δ) := by
  dsimp only
  set Δ := paramDelta I δ
  set T := paramT cardU Δ δ
  set k := paramK Δ δ
  have h4δ : 4 ≤ 4 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hΔ_real : (4 / δ) * (8 * I / δ + 1) ≤ (Δ : ℝ) := Nat.le_ceil _
  have hΔ_ge4 : 4 ≤ Δ := by
    have hnn : 0 ≤ 8 * I / δ := by positivity
    have h4le : (4 : ℝ) ≤ (Δ : ℝ) := by nlinarith
    exact_mod_cast h4le
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog8_ge : (2 : ℝ) < Real.log 8 := by
    have h8 : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]; norm_num; linarith [Real.log_two_gt_d9]
  have hlog8δ_gt2 : 2 < Real.log (8 / δ) :=
    lt_of_lt_of_le hlog8_ge (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith))
  have hcard_ge1 : (1 : ℝ) ≤ (cardU : ℝ) := by exact_mod_cast hU
  have h2Δ_ge16 : (16 : ℝ) ≤ (2 : ℝ) ^ Δ := by
    calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ Δ := pow_le_pow_right₀ (by norm_num) hΔ_ge4
  have hprod16 : (16 : ℝ) ≤ (cardU : ℝ) * (2 : ℝ) ^ Δ := by nlinarith
  have hX_ge32 : 32 ≤ (cardU : ℝ) * (2 : ℝ) ^ Δ * Real.log (8 / δ) := by nlinarith
  have hT_ge : (cardU : ℝ) * (2 : ℝ) ^ Δ * Real.log (8 / δ) ≤ (T : ℝ) := Nat.le_ceil _
  have hT_ge1 : 1 ≤ T := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (T : ℝ))
  have hT_lt : (T : ℝ) < (cardU : ℝ) * (2 : ℝ) ^ Δ * Real.log (8 / δ) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hTsq_le : (T : ℝ) ^ 2 ≤ 2 * ((cardU : ℝ) * (2 : ℝ) ^ Δ * Real.log (8 / δ)) ^ 2 := by
    set X := (cardU : ℝ) * (2 : ℝ) ^ Δ * Real.log (8 / δ)
    have h2 : (T : ℝ) ^ 2 ≤ ((33 / 32 : ℝ) * X) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg T) (by linarith) 2
    nlinarith
  have harg_pos : 0 < (128 / δ) * (Real.log (8 / δ)) ^ 2 := by positivity
  have h2k_ge : (2 : ℝ) ^ Δ * ((128 / δ) * (Real.log (8 / δ)) ^ 2) ≤ (2 : ℝ) ^ k := by
    change (2 : ℝ) ^ Δ * ((128 / δ) * (Real.log (8 / δ)) ^ 2) ≤
      (2 : ℝ) ^ (Δ + Nat.ceil (log2 ((128 / δ) * (Real.log (8 / δ)) ^ 2)))
    rw [pow_add]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set c := Nat.ceil (log2 ((128 / δ) * (Real.log (8 / δ)) ^ 2))
    have hc : log2 ((128 / δ) * (Real.log (8 / δ)) ^ 2) ≤ (c : ℝ) := Nat.le_ceil _
    have hexp := Real.exp_le_exp.mpr ((div_le_iff₀ log_two_pos).mp hc)
    rw [Real.exp_log harg_pos, show Real.exp ((c : ℝ) * Real.log 2) = (2 : ℝ) ^ c by
      rw [← Real.log_pow, Real.exp_log (by positivity)]] at hexp
    exact hexp
  have hcoll : 4 * (T : ℝ) ^ 2 / (((cardU : ℝ) * (2 : ℝ) ^ Δ) ^ 2 * ((2 : ℝ) ^ k) ^ 2) ≤
      (δ / 16) / (2 : ℝ) ^ (k + Δ) := by
    have h1 : 4 * (T : ℝ) ^ 2 / (((cardU : ℝ) * (2 : ℝ) ^ Δ) ^ 2 * ((2 : ℝ) ^ k) ^ 2) ≤
        8 * (Real.log (8 / δ)) ^ 2 / ((2 : ℝ) ^ k) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hTsq_le (by positivity : (0 : ℝ) ≤ 4 * ((2 : ℝ) ^ k) ^ 2)
      linarith [show 4 * (2 * ((cardU : ℝ) * (2 : ℝ) ^ Δ * Real.log (8 / δ)) ^ 2) * ((2 : ℝ) ^ k) ^ 2 =
        8 * (Real.log (8 / δ)) ^ 2 * (((cardU : ℝ) * (2 : ℝ) ^ Δ) ^ 2 * ((2 : ℝ) ^ k) ^ 2) by ring]
    refine h1.trans ?_
    rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left h2k_ge (by positivity : (0 : ℝ) ≤ (δ / 16) * (2 : ℝ) ^ k)
    have hrhs : (δ / 16) * (2 : ℝ) ^ k * ((2 : ℝ) ^ Δ * ((128 / δ) * (Real.log (8 / δ)) ^ 2)) =
        8 * (Real.log (8 / δ)) ^ 2 * ((2 : ℝ) ^ k * (2 : ℝ) ^ Δ) := by field_simp [hδ0.ne']; ring
    linarith [show (δ / 16) * (2 : ℝ) ^ k * (2 : ℝ) ^ k = (δ / 16) * ((2 : ℝ) ^ k) ^ 2 by ring]
  have hΔ_lt : (Δ : ℝ) < (4 / δ) * (8 * I / δ + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
  have harg_ge1 : 1 ≤ (128 / δ) * (Real.log (8 / δ)) ^ 2 := by
    have : 128 ≤ 128 / δ := by rw [le_div_iff₀ hδ0]; linarith
    nlinarith
  have hk_lt : (k : ℝ) < (Δ : ℝ) + log2 ((128 / δ) * (Real.log (8 / δ)) ^ 2) + 1 := by
    have hceil_lt : ((Nat.ceil (log2 ((128 / δ) * (Real.log (8 / δ)) ^ 2)) : ℕ) : ℝ) <
        log2 ((128 / δ) * (Real.log (8 / δ)) ^ 2) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg harg_ge1) log_two_pos.le)
    have hk_cast : (k : ℝ) = (Δ : ℝ) +
        ((Nat.ceil (log2 ((128 / δ) * (Real.log (8 / δ)) ^ 2)) : ℕ) : ℝ) := by
      change ((Δ + Nat.ceil (log2 ((128 / δ) * (Real.log (8 / δ)) ^ 2)) : ℕ) : ℝ) = _
      exact Nat.cast_add _ _
    linarith
  have hlog2_le : log2 ((128 / δ) * (Real.log (8 / δ)) ^ 2) ≤ 18 + 6 * (1 / δ) := by
    rw [log2_mul (by positivity) (by positivity), log2_div (by norm_num) hδ0.ne', log2_pow]
    have h128 : log2 128 = 7 := by
      rw [show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, log2_pow, log2_two]; norm_num
    have hlogδ : -log2 δ ≤ 2 * (1 / δ) := by
      have hinv : -log2 δ = log2 (1 / δ) := by rw [log2_div one_ne_zero hδ0.ne', log2_one, zero_sub]
      rw [hinv]; unfold log2; rw [div_le_iff₀ log_two_pos]
      have hln := Real.log_le_sub_one_of_pos (div_pos one_pos hδ0)
      have hmul := mul_le_mul_of_nonneg_left hlog2_gt.le (by positivity : 0 ≤ 2 * (1 / δ))
      have hid : 2 * (1 / δ) * (1 / 2) = 1 / δ := by ring
      linarith
    have hlog8 : Real.log 8 ≤ 3 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog8δ_le : Real.log (8 / δ) ≤ 2 + 1 / δ := by
      rw [Real.log_div (by norm_num) hδ0.ne']
      have hinv : -Real.log δ = Real.log (1 / δ) := by
        rw [Real.log_div one_ne_zero hδ0.ne', Real.log_one, zero_sub]
      linarith [hlog8, Real.log_le_sub_one_of_pos (div_pos one_pos hδ0)]
    have hlog2_ln : log2 (Real.log (8 / δ)) ≤ 4 + 2 * (1 / δ) := by
      unfold log2; rw [div_le_iff₀ log_two_pos]
      have hln := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (8 / δ))
      have hmul := mul_le_mul_of_nonneg_left hlog2_gt.le (by positivity : 0 ≤ 4 + 2 * (1 / δ))
      have hid : (4 + 2 * (1 / δ)) * (1 / 2) = 2 + 1 / δ := by ring
      linarith
    rw [h128]; push_cast; linarith
  have hsum_le : ((k + Δ : ℕ) : ℝ) ≤ 64 * (I / δ ^ 2 + 1 / δ) := by
    push_cast
    have hexp : 2 * ((4 / δ) * (8 * I / δ + 1)) = 64 * (I / δ ^ 2) + 8 * (1 / δ) := by
      field_simp [hδ0.ne']; ring
    have h1δ : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have h64 : 64 * (I / δ ^ 2 + 1 / δ) = 64 * (I / δ ^ 2) + 64 * (1 / δ) := by ring
    linarith
  exact ⟨hΔ_ge4, hT_ge1, hT_ge, hcoll, hsum_le⟩

/-- **Finite Product-Space Helpers for `Protocol 4.4` (`Fin T` Independence):**
Product of independent per-coordinate event probabilities equals probability of the joint event. -/
theorem prob_pi_all {T : ℕ} {α : Type} [Fintype α] (D : ProbDist α) (E : Fin T → α → Prop) :
    probOf (piProbDist (fun _ : Fin T => α) (fun _ => D)) (fun f => ∀ i : Fin T, E i (f i)) =
      ∏ i : Fin T, probOf D (E i) := by
  unfold probOf piProbDist; dsimp only; rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs with h
  · symm; exact Finset.prod_congr rfl fun i _ => by simp [h i]
  · push Not at h; obtain ⟨i₀, hi₀⟩ := h
    symm; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Split a `Fin T` product sum at coordinate `i₀ : Fin T` when `W` does not depend on `i₀`. -/
theorem prob_pi_split_at {T : ℕ} {α : Type} [Fintype α] [Nonempty α] (D : ProbDist α) (i₀ : Fin T)
    (W : (Fin T → α) → Prop) (V : α → Prop)
    (hW : ∀ f g : Fin T → α, (∀ j ≠ i₀, f j = g j) → (W f ↔ W g)) :
    probOf (piProbDist (fun _ : Fin T => α) (fun _ => D)) (fun f => W f ∧ V (f i₀)) =
      probOf (piProbDist (fun _ : Fin T => α) (fun _ => D)) W * probOf D V := by
  let a₀ : α := Classical.arbitrary α
  let e : (Fin T → α) ≃ α × ({j : Fin T // j ≠ i₀} → α) :=
    { toFun := fun f => (f i₀, fun j => f j.1)
      invFun := fun ag i => if h : i = i₀ then ag.1 else ag.2 ⟨i, h⟩
      left_inv := fun f => funext fun i => by
        by_cases h : i = i₀
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨a, g⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
  have hfact : ∀ Q : α → Prop,
      probOf (piProbDist (fun _ : Fin T => α) (fun _ => D)) (fun f => W f ∧ Q (f i₀)) =
        (∑ g : {j : Fin T // j ≠ i₀} → α,
          if W (e.symm (a₀, g)) then ∏ j : {j : Fin T // j ≠ i₀}, D.p (g j) else 0) *
        probOf D Q := fun Q => by
    unfold probOf piProbDist; dsimp only
    trans (∑ ag : α × ({j : Fin T // j ≠ i₀} → α),
      if W (e.symm (a₀, ag.2)) ∧ Q ag.1 then
        D.p ag.1 * ∏ j : {j : Fin T // j ≠ i₀}, D.p (ag.2 j) else 0)
    · refine Fintype.sum_equiv e _ _ fun f => ?_
      have hWf : W f ↔ W (e.symm (a₀, (e f).2)) :=
        hW f (e.symm (a₀, (e f).2)) fun j hj => by simp [e, hj]
      have hprod : (∏ i : Fin T, D.p (f i)) =
          D.p (f i₀) * ∏ j : {j : Fin T // j ≠ i₀}, D.p (f j.1) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i => D.p (f i)) (Finset.mem_univ i₀)]
        exact congrArg (D.p (f i₀) * ·)
          (Finset.prod_subtype (Finset.univ.erase i₀) (fun j => by simp) (fun i => D.p (f i)))
      rw [hprod]; dsimp only [e]; split_ifs with h1 h2 h3
      · rfl
      · exact absurd ⟨hWf.mp h1.1, h1.2⟩ h2
      · exact absurd ⟨hWf.mpr h3.1, h3.2⟩ h1
      · rfl
    · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h1 : W (e.symm (a₀, g)) <;> by_cases h2 : Q a <;> simp [h1, h2, mul_comm]
  have h1 := hfact V
  have h2 := hfact (fun _ => True)
  rw [probOf_congr _ (Q := W) (fun _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩),
    probOf_true D (fun _ => trivial), mul_one] at h2
  rw [h1, ← h2]

/-- **`Protocol 4.4` Public-Coin Space:**
`T` independent copies of `SingleCoin cfg`, a uniform hash function `h : Fin T → Fin (2^k)`,
and a uniform target `r : Fin (2^k)`. -/
abbrev Protocol44Coin {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {π : TwoPartyProtocol X Y Z} {μ : ProbDist (X × Y)} {Δ : ℕ}
    (cfg : SingleExpConfig π μ Δ) (T k : ℕ) : Type :=
  (Fin T → SingleCoin cfg) × (Fin T → Fin (2 ^ k)) × Fin (2 ^ k)

/-- Nonempty instance for `Protocol44Coin`. -/
instance instNonemptyProtocol44Coin {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {π : TwoPartyProtocol X Y Z} {μ : ProbDist (X × Y)} {Δ : ℕ}
    (cfg : SingleExpConfig π μ Δ) (T k : ℕ) : Nonempty (Protocol44Coin cfg T k) :=
  ⟨(fun _ => Classical.arbitrary _, fun _ => ⟨0, Nat.two_pow_pos k⟩, ⟨0, Nat.two_pow_pos k⟩)⟩

/-- Independent finite product distribution on `Protocol44Coin cfg T k`. -/
noncomputable def protocol44Dist {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {π : TwoPartyProtocol X Y Z} {μ : ProbDist (X × Y)} {Δ : ℕ}
    (cfg : SingleExpConfig π μ Δ) (T k : ℕ) : ProbDist (Protocol44Coin cfg T k) where
  p w := (∏ i : Fin T, (singleCoinDist cfg).p (w.1 i)) * (((2 : ℝ) ^ k)⁻¹ ^ T * ((2 : ℝ) ^ k)⁻¹)
  nonneg w := mul_nonneg (Finset.prod_nonneg fun i _ => (singleCoinDist cfg).nonneg (w.1 i))
    (by positivity)
  sum_one := by
    rw [Fintype.sum_prod_type]; dsimp only
    have hhr : (∑ _hr : (Fin T → Fin (2 ^ k)) × Fin (2 ^ k),
        (((2 : ℝ) ^ k)⁻¹ ^ T * ((2 : ℝ) ^ k)⁻¹)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have hpos : ((2 : ℝ) ^ k) ≠ 0 := by positivity
      rw [mul_mul_mul_comm, ← mul_pow, mul_inv_cancel₀ hpos, one_pow, one_mul]
    have hpull : ∀ e : Fin T → SingleCoin cfg,
        (∑ _hr : (Fin T → Fin (2 ^ k)) × Fin (2 ^ k),
          (∏ i : Fin T, (singleCoinDist cfg).p (e i)) * (((2 : ℝ) ^ k)⁻¹ ^ T * ((2 : ℝ) ^ k)⁻¹)) =
        ∏ i : Fin T, (singleCoinDist cfg).p (e i) := fun e => by
      rw [← Finset.mul_sum, hhr, mul_one]
    simp_rw [hpull]
    exact (piProbDist (fun _ : Fin T => SingleCoin cfg) (fun _ => singleCoinDist cfg)).sum_one

/-- Smallest element of a `Finset (Fin T)`, if nonempty (`Option (Fin T)`). -/
def finMinOption {T : ℕ} (S : Finset (Fin T)) : Option (Fin T) :=
  if h : S.Nonempty then some (S.min' h) else none

/-- **`Protocol 4.4` Deterministic Realization on Public Coin `w = (e, h, r)`.** -/
noncomputable def protocol44Det {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {π : TwoPartyProtocol X Y Z} {μ : ProbDist (X × Y)} {Δ : ℕ}
    (cfg : SingleExpConfig π μ Δ) (T k : ℕ) (w : Protocol44Coin cfg T k) :
    DetZeroCommProtocol X Y Z where
  alice x :=
    match finMinOption (Finset.univ.filter fun i : Fin T => aliceAccept41 cfg x (w.1 i)) with
    | some i => if w.2.1 i = w.2.2 then some (π.out (w.1 i).1.1 (w.1 i).1.2) else none
    | none => none
  bob y :=
    match finMinOption (Finset.univ.filter fun j : Fin T =>
        bobAccept41 cfg y (w.1 j) ∧ w.2.1 j = w.2.2) with
    | some j => some (π.out (w.1 j).1.1 (w.1 j).1.2)
    | none => none

/-- **`Protocol 4.4` Zero-Communication Protocol `π'` (`ZeroCommProtocol X Y Z`).** -/
noncomputable def protocol44 {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {π : TwoPartyProtocol X Y Z} {μ : ProbDist (X × Y)} {Δ : ℕ}
    (cfg : SingleExpConfig π μ Δ) (T k : ℕ) : ZeroCommProtocol X Y Z where
  Coin := Protocol44Coin cfg T k
  coinDist := protocol44Dist cfg T k
  run := protocol44Det cfg T k

/-- Bad-divergence event `B_D(π, μ, δ)` (`Definition 4.5(1)`). -/
noncomputable def badDivSet {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y)) (δ : ℝ) : Finset (X × Y) :=
  Finset.univ.filter fun xy =>
    8 * internalInfoCost π μ / δ < klDiv2 (π.transcriptDist xy.1 xy.2) (aliceMargDist π μ xy.1) ∨
    8 * internalInfoCost π μ / δ < klDiv2 (π.transcriptDist xy.1 xy.2) (bobMargDist π μ xy.2)

private theorem markov_ratio_le {α : Type} [Fintype α] (μ : ProbDist α) (g : α → ℝ)
    {M c : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hnn : ∀ a, 0 < μ.p a → 0 ≤ g a)
    (hsum : ∑ a : α, μ.p a * g a ≤ M) :
    (∑ a ∈ Finset.univ.filter (fun a => M / c < g a), μ.p a) ≤ c := by
  set S := Finset.univ.filter fun a : α => M / c < g a
  have hterm_nn : ∀ a : α, 0 ≤ μ.p a * g a := fun a => by
    rcases (μ.nonneg a).eq_or_lt with h0 | hp <;> [rw [← h0, zero_mul]; exact mul_nonneg hp.le (hnn a hp)]
  rcases hM.eq_or_lt with rfl | hMpos
  · have hzero : ∀ a ∈ S, μ.p a = 0 := fun a ha => by
      rcases (μ.nonneg a).eq_or_lt with h0 | hp
      · exact h0.symm
      · have hgt : 0 < g a := by simpa using (Finset.mem_filter.mp ha).2
        linarith [(Finset.single_le_sum (fun b _ => hterm_nn b) (Finset.mem_univ a)).trans hsum,
          mul_pos hp hgt]
    rw [Finset.sum_eq_zero hzero]; exact hc.le
  · have hmul : (M / c) * (∑ a ∈ S, μ.p a) ≤ M := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun a ha => ?_).trans
        ((Finset.sum_le_univ_sum_of_nonneg hterm_nn).trans hsum)
      nlinarith [(Finset.mem_filter.mp ha).2, μ.nonneg a]
    have hdiv := (le_div_iff₀' (div_pos hMpos hc)).mpr hmul
    rwa [show M / (M / c) = c by field_simp [hMpos.ne', hc.ne']] at hdiv

/-- **`Claim 4.6(1)` (`claim4_6_1_badDiv_prob_le`):**
By Markov's inequality on `IC_μ(π)`, `Pr_{(X,Y) ∼ μ}[B_D] ≤ δ / 4` for every `δ > 0`. -/
theorem claim4_6_1_badDiv_prob_le {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (π : TwoPartyProtocol X Y Z) (μ : ProbDist (X × Y))
    {δ : ℝ} (hδ : 0 < δ) : (∑ xy ∈ badDivSet π μ δ, μ.p xy) ≤ δ / 4 := by
  set I := internalInfoCost π μ
  have hI : 0 ≤ I := internalInfoCost_nonneg π μ
  have hc : 0 < δ / 8 := by positivity
  have hrew : I / (δ / 8) = 8 * I / δ := by field_simp [hδ.ne']
  let gA (xy : X × Y) := klDiv2 (π.transcriptDist xy.1 xy.2) (aliceMargDist π μ xy.1)
  let gB (xy : X × Y) := klDiv2 (π.transcriptDist xy.1 xy.2) (bobMargDist π μ xy.2)
  have hnnA : ∀ xy, 0 < μ.p xy → 0 ≤ gA xy := fun xy hp =>
    klDiv2_nonneg _ _ fun u hu => (margDist_pos_of_pos π μ hp hu).1
  have hnnB : ∀ xy, 0 < μ.p xy → 0 ≤ gB xy := fun xy hp =>
    klDiv2_nonneg _ _ fun u hu => (margDist_pos_of_pos π μ hp hu).2
  have hmA := markov_ratio_le μ gA hc hI hnnA (Finset.sum_le_sum fun xy _ => by
    rcases (μ.nonneg xy).eq_or_lt with h0 | hp <;>
      [simp [← h0]; exact mul_le_mul_of_nonneg_left (by linarith [hnnB xy hp]) hp.le])
  have hmB := markov_ratio_le μ gB hc hI hnnB (Finset.sum_le_sum fun xy _ => by
    rcases (μ.nonneg xy).eq_or_lt with h0 | hp <;>
      [simp [← h0]; exact mul_le_mul_of_nonneg_left (by linarith [hnnA xy hp]) hp.le])
  rw [hrew] at hmA hmB
  have hpt : (∑ xy ∈ badDivSet π μ δ, μ.p xy) ≤
      (∑ xy ∈ Finset.univ.filter (fun xy => 8 * I / δ < gA xy), μ.p xy) +
      (∑ xy ∈ Finset.univ.filter (fun xy => 8 * I / δ < gB xy), μ.p xy) := by
    simp only [badDivSet, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun xy _ => ?_
    change (if 8 * I / δ < gA xy ∨ 8 * I / δ < gB xy then μ.p xy else 0) ≤ _
    split_ifs <;> first | linarith [μ.nonneg xy] | (exfalso; tauto)
  exact hpt.trans ((add_le_add hmA hmB).trans_eq (by ring))

/-- **`Claim 4.7` (Conditioned TV Stability Under Rare Failure Event `F`):**
For any finite probability space `D : ProbDist Ω`, events `H, F : Ω → Prop`, observable `out : Ω → U`,
and target `τ : ProbDist U`, if `E := H ∧ ¬F` has `Pr[E] > 0` and `∀ S, |τ(S) - Pr[out ∈ S | E]| ≤ c`,
then `∀ S, |τ(S) - Pr[out ∈ S | H]| ≤ c + Pr[F] / Pr[H]`. -/
theorem claim4_7_cond_tv_bound {Ω U : Type} [Fintype Ω] [Fintype U] [DecidableEq U]
    (D : ProbDist Ω) (H F : Ω → Prop) (out : Ω → U) (τ : ProbDist U) {c : ℝ}
    (hE_pos : 0 < probOf D (fun ω => H ω ∧ ¬F ω))
    (hTV : ∀ S : Finset U,
      |(∑ u ∈ S, τ.p u) -
        probOf D (fun ω => H ω ∧ ¬F ω ∧ out ω ∈ S) / probOf D (fun ω => H ω ∧ ¬F ω)| ≤ c) :
    0 < probOf D H ∧ ∀ S : Finset U,
      |(∑ u ∈ S, τ.p u) - probOf D (fun ω => H ω ∧ out ω ∈ S) / probOf D H| ≤
        c + probOf D F / probOf D H := by
  set pH := probOf D H; set pF := probOf D F; set pE := probOf D (fun ω => H ω ∧ ¬F ω)
  have hpE_le_pH : pE ≤ pH := probOf_mono D fun _ h => h.1
  have hpH_pos : 0 < pH := lt_of_lt_of_le hE_pos hpE_le_pH
  have h1sided : ∀ S : Finset U, probOf D (fun ω => H ω ∧ out ω ∈ S) / pH - (∑ u ∈ S, τ.p u) ≤
      c + pF / pH := fun S => by
    have hnum : probOf D (fun ω => H ω ∧ out ω ∈ S) ≤
        probOf D (fun ω => H ω ∧ ¬F ω ∧ out ω ∈ S) + pF :=
      (probOf_mono D (Q := fun ω => (H ω ∧ ¬F ω ∧ out ω ∈ S) ∨ F ω) fun ω h => by
        by_cases hF : F ω <;> [exact Or.inr hF; exact Or.inl ⟨h.1, hF, h.2⟩]).trans (probOf_or_le D _ F)
    have hE_S : probOf D (fun ω => H ω ∧ ¬F ω ∧ out ω ∈ S) ≤ pE * (c + ∑ u ∈ S, τ.p u) := by
      linarith [(div_le_iff₀ hE_pos).mp (by linarith [(abs_le.mp (hTV S)).1] :
        probOf D (fun ω => H ω ∧ ¬F ω ∧ out ω ∈ S) / pE ≤ c + ∑ u ∈ S, τ.p u)]
    have hmul := mul_le_mul_of_nonneg_right hpE_le_pH
      (add_nonneg ((abs_nonneg _).trans (hTV ∅)) (Finset.sum_nonneg (s := S) fun u _ => τ.nonneg u))
    have hdiv := div_le_div_of_nonneg_right (by linarith :
      probOf D (fun ω => H ω ∧ out ω ∈ S) ≤ pH * (c + ∑ u ∈ S, τ.p u) + pF) hpH_pos.le
    rw [add_div, mul_div_cancel_left₀ _ hpH_pos.ne'] at hdiv; linarith
  refine ⟨hpH_pos, fun S => abs_le.mpr ⟨by linarith [h1sided S], ?_⟩⟩
  have hcomp := h1sided (Finset.univ \ S)
  have hτc : (∑ u ∈ Finset.univ \ S, τ.p u) = 1 - ∑ u ∈ S, τ.p u := by
    have hs := Finset.sum_sdiff (Finset.subset_univ S) (f := τ.p); rw [τ.sum_one] at hs; linarith
  have hHc : probOf D (fun ω => H ω ∧ out ω ∈ Finset.univ \ S) / pH =
      1 - probOf D (fun ω => H ω ∧ out ω ∈ S) / pH := by
    have hsum : probOf D (fun ω => H ω ∧ out ω ∈ Finset.univ \ S) +
        probOf D (fun ω => H ω ∧ out ω ∈ S) = pH := by
      dsimp only [pH, probOf]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => by by_cases hH : H ω <;> by_cases hS : out ω ∈ S <;> simp [hH, hS]
    linarith [show probOf D (fun ω => H ω ∧ out ω ∈ Finset.univ \ S) / pH +
      probOf D (fun ω => H ω ∧ out ω ∈ S) / pH = 1 by rw [← add_div, hsum, div_self hpH_pos.ne']]
  linarith

/-- Hash collision event `B_C` for `Protocol 4.4` (`Definition 4.5(2)`). -/
def collEvent44 {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {π : TwoPartyProtocol X Y Z} {μ : ProbDist (X × Y)} {Δ T k : ℕ}
    (cfg : SingleExpConfig π μ Δ) (x : X) (y : Y) (w : Protocol44Coin cfg T k) : Prop :=
  ∃ i j : Fin T, i ≠ j ∧
    (aliceAccept41 cfg x (w.1 i) ∨ bobAccept41 cfg y (w.1 i)) ∧
    (aliceAccept41 cfg x (w.1 j) ∨ bobAccept41 cfg y (w.1 j)) ∧
    w.2.1 i = w.2.2 ∧ w.2.1 j = w.2.2

/-- Canonical first-Alice-hit good event `G` for `Protocol 4.4`. -/
def goodEvent44 {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {π : TwoPartyProtocol X Y Z} {μ : ProbDist (X × Y)} {Δ T k : ℕ}
    (cfg : SingleExpConfig π μ Δ) (x : X) (y : Y) (w : Protocol44Coin cfg T k) : Prop :=
  ∃ i : Fin T, (∀ l : Fin T, l < i → ¬ aliceAccept41 cfg x (w.1 l)) ∧
    aliceAccept41 cfg x (w.1 i) ∧ bobAccept41 cfg y (w.1 i) ∧ w.2.1 i = w.2.2

/-- **`Claim 4.6(2)` & Exact First-Hit Non-Abort Probability (`protocol44_coll_and_good_probs`):**
For any `SingleExpConfig π μ Δ`, trial count `T`, hash bit-length `k`, and input `(x, y)`:
1. `Pr[collEvent44] ≤ 4 T² / ((|U| · 2^Δ)² · 2^{2k})` (`Claim 4.6(2)`);
2. `Pr[goodEvent44] = (1 - (1 - pA1)^T) · (pAB / pA1) · 2^{-k}`. -/
theorem protocol44_coll_and_good_probs {X Y Z : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    {π : TwoPartyProtocol X Y Z} {μ : ProbDist (X × Y)} {Δ : ℕ}
    (cfg : SingleExpConfig π μ Δ) (T k : ℕ) (x : X) (y : Y) :
    let D := protocol44Dist cfg T k
    let pA1 := 1 / ((Fintype.card (Transcript π) : ℝ) * (2 : ℝ) ^ Δ)
    let pAB := probOf (singleCoinDist cfg) (fun c => aliceAccept41 cfg x c ∧ bobAccept41 cfg y c)
    probOf D (collEvent44 cfg x y) ≤
      4 * (T : ℝ) ^ 2 / (((Fintype.card (Transcript π) : ℝ) * (2 : ℝ) ^ Δ) ^ 2 *
        ((2 : ℝ) ^ k) ^ 2) ∧
    probOf D (goodEvent44 cfg x y) = (1 - (1 - pA1) ^ T) * (pAB / pA1) * ((2 : ℝ) ^ k)⁻¹ := by
  dsimp only
  set D := protocol44Dist cfg T k
  set Ucard : ℝ := (Fintype.card (Transcript π) : ℝ)
  set pA1 := 1 / (Ucard * (2 : ℝ) ^ Δ)
  set pAB := probOf (singleCoinDist cfg) (fun c => aliceAccept41 cfg x c ∧ bobAccept41 cfg y c)
  have hUpos : 0 < Ucard := Nat.cast_pos.mpr Fintype.card_pos
  have h2Δpos : (0 : ℝ) < (2 : ℝ) ^ Δ := by positivity
  have h2kpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hpA1_pos : 0 < pA1 := by dsimp only [pA1]; positivity
  have hpA1_eq : probOf (singleCoinDist cfg) (aliceAccept41 cfg x) = pA1 := claim4_2_alice_accept cfg x
  have hpB1_eq : probOf (singleCoinDist cfg) (bobAccept41 cfg y) = pA1 := claim4_2_bob_accept cfg y
  let Dhr : ProbDist ((Fin T → Fin (2 ^ k)) × Fin (2 ^ k)) :=
    { p := fun _ => ((2 : ℝ) ^ k)⁻¹ ^ T * ((2 : ℝ) ^ k)⁻¹
      nonneg := fun _ => by positivity
      sum_one := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast; rw [mul_mul_mul_comm, ← mul_pow, mul_inv_cancel₀ h2kpos.ne', one_pow, one_mul] }
  have hhash_set : ∀ J : Finset (Fin T),
      probOf Dhr (fun hr => ∀ j ∈ J, hr.1 j = hr.2) = ((2 : ℝ) ^ k)⁻¹ ^ J.card := fun J => by
    unfold probOf; rw [Fintype.sum_prod_type]; dsimp only [Dhr]; rw [Finset.sum_comm]
    have hinner : ∀ r : Fin (2 ^ k),
        (∑ h : Fin T → Fin (2 ^ k),
          if ∀ j ∈ J, h j = r then ((2 : ℝ) ^ k)⁻¹ ^ T * ((2 : ℝ) ^ k)⁻¹ else 0) =
        ((2 : ℝ) ^ k)⁻¹ ^ J.card * ((2 : ℝ) ^ k)⁻¹ := fun r => by
      let E (j : Fin T) (a : Fin (2 ^ k)) : Prop := j ∈ J → a = r
      have hfactor : (∑ h : Fin T → Fin (2 ^ k),
          if ∀ j ∈ J, h j = r then ((2 : ℝ) ^ k)⁻¹ ^ T * ((2 : ℝ) ^ k)⁻¹ else 0) =
          probOf (piProbDist (fun _ : Fin T => Fin (2 ^ k)) (fun _ => unifProbDist (Fin (2 ^ k))))
            (fun h => ∀ j : Fin T, E j (h j)) * ((2 : ℝ) ^ k)⁻¹ := by
        unfold probOf piProbDist; dsimp only; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => ?_
        have hprod : (∏ _l : Fin T, (unifProbDist (Fin (2 ^ k))).p (h _l)) = ((2 : ℝ) ^ k)⁻¹ ^ T := by
          simp [unifProbDist, Finset.prod_const, Fintype.card_fin]
        rw [hprod]; dsimp only [E]; split_ifs <;> ring
      rw [hfactor, prob_pi_all (unifProbDist (Fin (2 ^ k))) E]
      congr 1; rw [← Finset.prod_subset (Finset.subset_univ J)]
      · have hconst : ∀ j ∈ J, probOf (unifProbDist (Fin (2 ^ k))) (E j) = ((2 : ℝ) ^ k)⁻¹ :=
          fun j hj => by
            rw [probOf_congr _ (Q := fun a => a = r) fun a => by dsimp only [E]; simp [hj],
              probOf_eq_single]
            simp [unifProbDist]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      · intro j _ hnot; exact probOf_true _ fun _ hJ => absurd hJ hnot
    trans (∑ _r : Fin (2 ^ k), (((2 : ℝ) ^ k)⁻¹ ^ J.card * ((2 : ℝ) ^ k)⁻¹))
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [← hinner r]; exact Finset.sum_congr rfl fun h _ => by split_ifs <;> rfl
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp [h2kpos.ne']
  have hfact_D : ∀ (PE : (Fin T → SingleCoin cfg) → Prop)
      (PH : ((Fin T → Fin (2 ^ k)) × Fin (2 ^ k)) → Prop),
      probOf D (fun w => PE w.1 ∧ PH w.2) =
        probOf (piProbDist (fun _ : Fin T => SingleCoin cfg) (fun _ => singleCoinDist cfg)) PE *
        probOf Dhr PH := fun PE PH => by
    unfold probOf piProbDist; rw [Fintype.sum_prod_type, Finset.sum_mul]; dsimp only
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun hr _ => ?_
    dsimp only [D, protocol44Dist, Dhr]
    by_cases h1 : PE e <;> by_cases h2 : PH hr <;> simp [h1, h2]
  refine ⟨?_, ?_⟩
  · let pairEv (ij : Fin T × Fin T) (w : Protocol44Coin cfg T k) : Prop :=
      ij.1 ≠ ij.2 ∧ (aliceAccept41 cfg x (w.1 ij.1) ∨ bobAccept41 cfg y (w.1 ij.1)) ∧
      (aliceAccept41 cfg x (w.1 ij.2) ∨ bobAccept41 cfg y (w.1 ij.2)) ∧
      w.2.1 ij.1 = w.2.2 ∧ w.2.1 ij.2 = w.2.2
    have hunion : probOf D (collEvent44 cfg x y) ≤ ∑ ij : Fin T × Fin T, probOf D (pairEv ij) := by
      rw [probOf_congr D (Q := fun w => ∃ ij : Fin T × Fin T, pairEv ij w) fun w => by
        unfold collEvent44; exact ⟨fun ⟨i, j, h⟩ => ⟨(i, j), h⟩, fun ⟨⟨i, j⟩, h⟩ => ⟨i, j, h⟩⟩]
      exact probOf_exists_le D pairEv
    have hpAB_union : probOf (singleCoinDist cfg)
        (fun c => aliceAccept41 cfg x c ∨ bobAccept41 cfg y c) ≤ 2 * pA1 := by
      linarith [probOf_or_le (singleCoinDist cfg) (aliceAccept41 cfg x) (bobAccept41 cfg y),
        hpA1_eq, hpB1_eq]
    have hpair : ∀ ij : Fin T × Fin T, probOf D (pairEv ij) ≤ (2 * pA1) ^ 2 * ((2 : ℝ) ^ k)⁻¹ ^ 2 := by
      rintro ⟨i, j⟩
      by_cases hij : i = j
      · have h0 : probOf D (pairEv (i, j)) = 0 := Finset.sum_eq_zero fun w _ => by simp [pairEv, hij]
        rw [h0]; positivity
      · let E (l : Fin T) (c : SingleCoin cfg) : Prop :=
          l ∈ ({i, j} : Finset (Fin T)) → (aliceAccept41 cfg x c ∨ bobAccept41 cfg y c)
        have hcong : probOf D (pairEv (i, j)) =
            probOf D (fun w => (∀ l, E l (w.1 l)) ∧ (∀ l ∈ ({i, j} : Finset (Fin T)), w.2.1 l = w.2.2)) :=
          probOf_congr D fun w => by
            dsimp only [pairEv, E]
            simp only [hij, Ne, not_false_eq_true, true_and, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hi, hj, hhi, hhj⟩ =>
              ⟨fun l hl => by rcases hl with rfl | rfl <;> assumption,
               fun l hl => by rcases hl with rfl | rfl <;> assumption⟩,
              fun ⟨he, hhr⟩ => ⟨he i (Or.inl rfl), he j (Or.inr rfl),
                hhr i (Or.inl rfl), hhr j (Or.inr rfl)⟩⟩
        rw [hcong, hfact_D (fun e => ∀ l, E l (e l)) (fun hr => ∀ l ∈ ({i, j} : Finset (Fin T)), hr.1 l = hr.2),
          hhash_set {i, j}, Finset.card_pair hij, prob_pi_all (singleCoinDist cfg) E]
        rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset (Fin T)))]
        · have hconst : ∀ l ∈ ({i, j} : Finset (Fin T)), probOf (singleCoinDist cfg) (E l) =
              probOf (singleCoinDist cfg) (fun c => aliceAccept41 cfg x c ∨ bobAccept41 cfg y c) :=
            fun l hl => probOf_congr _ fun c => by dsimp only [E]; simp [hl]
          rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_pair hij]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (probOf_nonneg _ _) hpAB_union 2) (by positivity)
        · intro l _ hnot; exact probOf_true _ fun _ hl => absurd hl hnot
    calc probOf D (collEvent44 cfg x y)
        ≤ ∑ _ij : Fin T × Fin T, ((2 * pA1) ^ 2 * ((2 : ℝ) ^ k)⁻¹ ^ 2) :=
          hunion.trans (Finset.sum_le_sum fun ij _ => hpair ij)
      _ = (T : ℝ) ^ 2 * ((2 * pA1) ^ 2 * ((2 : ℝ) ^ k)⁻¹ ^ 2) := by
          simp [Finset.sum_const, Fintype.card_prod, nsmul_eq_mul, sq, mul_assoc]
      _ = 4 * (T : ℝ) ^ 2 / ((Ucard * (2 : ℝ) ^ Δ) ^ 2 * ((2 : ℝ) ^ k) ^ 2) := by
          dsimp only [pA1]; field_simp [hUpos.ne', h2Δpos.ne', h2kpos.ne']; ring
  · let Gi (i : Fin T) (w : Protocol44Coin cfg T k) : Prop :=
      (∀ l : Fin T, l < i → ¬ aliceAccept41 cfg x (w.1 l)) ∧
      aliceAccept41 cfg x (w.1 i) ∧ bobAccept41 cfg y (w.1 i) ∧ w.2.1 i = w.2.2
    have hsplitG : probOf D (goodEvent44 cfg x y) = ∑ i : Fin T, probOf D (Gi i) :=
      probOf_exists_unique D Gi fun w i j hi hj => by
        rcases lt_trichotomy i j with hlt | heq | hgt
        · exact absurd hi.2.1 (hj.1 i hlt)
        · exact heq
        · exact absurd hj.2.1 (hi.1 j hgt)
    have hterm_i : ∀ i : Fin T, probOf D (Gi i) = (1 - pA1) ^ i.val * pAB * ((2 : ℝ) ^ k)⁻¹ := by
      intro i
      let E (l : Fin T) (c : SingleCoin cfg) : Prop :=
        (l < i → ¬ aliceAccept41 cfg x c) ∧ (l = i → aliceAccept41 cfg x c ∧ bobAccept41 cfg y c)
      have hcong : probOf D (Gi i) =
          probOf D (fun w => (∀ l, E l (w.1 l)) ∧ (∀ j ∈ ({i} : Finset (Fin T)), w.2.1 j = w.2.2)) :=
        probOf_congr D fun w => by
          dsimp only [Gi, E]; simp only [Finset.mem_singleton, forall_eq]
          exact ⟨fun ⟨hlt, ha, hb, hhr⟩ =>
            ⟨fun l => ⟨hlt l, fun heq => heq ▸ ⟨ha, hb⟩⟩, hhr⟩,
            fun ⟨he, hhr⟩ => ⟨fun l hl => (he l).1 hl, ((he i).2 rfl).1, ((he i).2 rfl).2, hhr⟩⟩
      rw [hcong, hfact_D (fun e => ∀ l, E l (e l)) (fun hr => ∀ j ∈ ({i} : Finset (Fin T)), hr.1 j = hr.2),
        hhash_set {i}, Finset.card_singleton, pow_one, prob_pi_all (singleCoinDist cfg) E]
      congr 1; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hi_val : probOf (singleCoinDist cfg) (E i) = pAB :=
        probOf_congr _ fun c => by dsimp only [E]; simp
      have hlt_prod : ∏ l ∈ Finset.univ.erase i, probOf (singleCoinDist cfg) (E l) =
          (1 - pA1) ^ i.val := by
        have hlt_filt : (Finset.univ.filter fun l : Fin T => l < i) ⊆ Finset.univ.erase i :=
          fun l hl => Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hl).2, Finset.mem_univ l⟩
        rw [← Finset.prod_subset hlt_filt]
        · have hconst : ∀ l ∈ Finset.univ.filter (fun l : Fin T => l < i),
              probOf (singleCoinDist cfg) (E l) = 1 - pA1 := fun l hl => by
            have hli : l < i := (Finset.mem_filter.mp hl).2
            rw [probOf_congr _ (Q := fun c => ¬ aliceAccept41 cfg x c) fun c => by
              dsimp only [E]; simp [hli, ne_of_lt hli]]
            rw [probOf_not, hpA1_eq]
          rw [Finset.prod_congr rfl hconst, Finset.prod_const]
          have hcard : (Finset.univ.filter fun l : Fin T => l < i).card = i.val := by
            have hbij : (Finset.univ.filter fun l : Fin T => l < i) =
                (Finset.range i.val).attach.image
                  fun r => ⟨r.1, lt_trans (Finset.mem_range.mp r.2) i.isLt⟩ := by
              ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.lt_def, Fin.ext_iff]
              exact ⟨fun h => ⟨l.val, h, rfl⟩, fun ⟨r, hr, h⟩ => h ▸ hr⟩
            rw [hbij, Finset.card_image_of_injective _ fun a b h => Subtype.ext (congrArg Fin.val h)]
            simp
          rw [hcard]
        · intro l hl hnot
          have hne : l ≠ i := (Finset.mem_erase.mp hl).1
          have hnlt : ¬ l < i := fun hlt => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          exact probOf_true _ fun _ => ⟨fun h => absurd h hnlt, fun h => absurd h hne⟩
      rw [hi_val, hlt_prod, mul_comm]
    rw [hsplitG]; simp_rw [hterm_i, ← Finset.sum_mul]
    have hgeom : (∑ i : Fin T, (1 - pA1) ^ i.val) = (1 - (1 - pA1) ^ T) / pA1 := by
      rw [eq_div_iff hpA1_pos.ne', Fin.sum_univ_eq_sum_range]
      linarith [geom_sum_mul (1 - pA1) T]
    rw [hgeom]; field_simp [hpA1_pos.ne']

end Protocol44AndCompression

end PNP.KLLRX12RejectionCompressionCore
