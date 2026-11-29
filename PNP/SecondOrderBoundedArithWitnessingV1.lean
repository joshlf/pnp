/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 / MIT license as described in the file LICENSE.
-/
import PNP.SecondOrderBoundedArithWitnessing

/-!
# Cook–Nguyen `VNC¹ → NC¹` and `V¹ → FP` Witnessing Theorems

This module establishes the upper-hierarchy `Σ^B_1` witnessing theorems of Cook and Nguyen's
*Logical Foundations of Proof Complexity* (2010, Chapters V–IX) atop
`PNP.SecondOrderBoundedArithWitnessing`:

1. **`VNC¹` `Σ^B_1` Witnessing in `NC¹` (`Section 1`):**
   Compiles every `SOWit .vnc1` witness DAG into `O(log n)`-depth, polynomial-size fan-in-2
   `NC1Formula` families (`vnc1_sigmaB1_witnessing_in_nc1`), balancing bounded quantifiers via
   binary reduction trees and unfolding `BFVSpec` across `H = Nat.log2 a + 1 = O(log n)` levels.
2. **`V¹` `Σ^B_1` Witnessing in `BinaryMachine` `FP` (`Section 2`):**
   Compiles every `SOWit .v1` witness DAG into `CorePolyTimeFn` over unary-encoded environments,
   transfers to physical clocked `BinaryMachine` transducers via `corePolyTimeFn_iff_bmPolyTimeFn`
   (`v1_sigmaB1_witnessing_in_bm_fp`), and derives `v1_provablyDefinesLang_to_inBM_P`.
-/

namespace PNP.SecondOrderBoundedArith

open PNP.ParisWilkieAC0FregeIndependence
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice hiding Word

/-! ## Section 1: `VNC¹` `Σ^B_1` Witnessing in `NC¹` (`O(log n)`-Depth Polynomial Formulas) -/

private theorem log2_le_of_lt_pow : ∀ (k m : Nat), m < 2 ^ k → Nat.log2 m ≤ k
  | 0, m, hm => by
      have hm0 : m = 0 := by simp at hm; omega
      subst hm0; rfl
  | k + 1, m, hm => by
      by_cases h2 : m < 2
      · cases m with
        | zero => exact Nat.zero_le _
        | succ m' =>
            have h0 : m' = 0 := by omega
            subst h0; exact Nat.zero_le _
      · rw [Nat.log2_def]; simp only [show 2 ≤ m by omega, ↓reduceIte]
        have hdiv : m / 2 < 2 ^ k := by rw [Nat.pow_succ] at hm; omega
        have ih := log2_le_of_lt_pow k (m / 2) hdiv
        omega

private theorem pow_log2_le_succ (a : Nat) : 2 ^ Nat.log2 a ≤ a + 1 := by
  by_cases ha : a = 0
  · subst ha; decide
  · exact Nat.le_trans (Nat.log2_self_le ha) (Nat.le_succ a)

private theorem lt_pow_succ_log2 (a : Nat) : a < 2 ^ (Nat.log2 a + 1) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
      by_cases h2 : a < 2
      · cases a with
        | zero => decide
        | succ a' =>
            have : a' = 0 := by omega
            subst this; decide
      · rw [Nat.log2_def]; simp only [show 2 ≤ a by omega, ↓reduceIte]
        have hlt := ih (a / 2) (by omega)
        rw [Nat.pow_succ]
        omega

private theorem log2_mul_le (a b : Nat) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 2 := by
  apply log2_le_of_lt_pow
  have ha := lt_pow_succ_log2 a
  have hb := lt_pow_succ_log2 b
  calc a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) :=
        Nat.mul_lt_mul_of_lt_of_lt ha hb
    _ = 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
        rw [← Nat.pow_add]; congr 1; omega

private theorem log2_pow_le (a : Nat) : ∀ k : Nat, Nat.log2 (a ^ k) ≤ k * (Nat.log2 a + 2)
  | 0 => by simp only [Nat.pow_zero, Nat.zero_mul]; decide
  | k + 1 => by
      rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul]
      have h1 := log2_mul_le (a ^ k) a
      have ih := log2_pow_le a k
      omega

private theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · by_cases hb : b = 0
    · omega
    · by_contra hgt
      have hlt : Nat.log2 b + 1 ≤ Nat.log2 a := by omega
      have h1 := Nat.log2_self_le ha
      have h2 := lt_pow_succ_log2 b
      have h3 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a := Nat.pow_le_pow_right (by decide) hlt
      omega

private theorem log2_le_of_le_pow {m B e : Nat} (h : m ≤ B ^ e) :
    Nat.log2 m ≤ e * (Nat.log2 B + 2) :=
  Nat.le_trans (log2_mono h) (log2_pow_le B e)

private theorem numTerm_evalLen_le_pow (t : NumTerm) (B : Nat) (hB : 2 ≤ B)
    (ρ : Nat → Nat) (L : Nat → Nat) (hρ : ∀ y, ρ y ≤ B) (hL : ∀ U, L U ≤ B) :
    t.evalLen ρ L ≤ B ^ t.polyExp := by
  induction t with
  | zero => exact Nat.zero_le _
  | one => exact Nat.pow_pos (by omega)
  | var y => simp only [NumTerm.evalLen, NumTerm.polyExp, Nat.pow_one]; exact hρ y
  | len U => simp only [NumTerm.evalLen, NumTerm.polyExp, Nat.pow_one]; exact hL U
  | add t₁ t₂ ih₁ ih₂ =>
      simp only [NumTerm.evalLen, NumTerm.polyExp]
      let m := max t₁.polyExp t₂.polyExp
      have h1 : B ^ t₁.polyExp ≤ B ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have h2 : B ^ t₂.polyExp ≤ B ^ m := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      calc t₁.evalLen ρ L + t₂.evalLen ρ L ≤ 2 * B ^ m := by omega
        _ ≤ B * B ^ m := Nat.mul_le_mul_right _ hB
        _ = B ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  | mul t₁ t₂ ih₁ ih₂ =>
      simp only [NumTerm.evalLen, NumTerm.polyExp, Nat.pow_add]
      exact Nat.mul_le_mul ih₁ ih₂

/-! ### 1.1: Balanced Binary Reduction Trees (`nc1BigAnd`, `nc1BigOr`) & `NC¹` Gate Gadget -/

private def nc1SumSize : List NC1Formula → Nat
  | [] => 0
  | f :: fs => f.size + nc1SumSize fs

private def nc1MergeAnd : List NC1Formula → List NC1Formula
  | [] => []
  | [f] => [f]
  | f₁ :: f₂ :: rest => .and f₁ f₂ :: nc1MergeAnd rest

private def nc1MergeOr : List NC1Formula → List NC1Formula
  | [] => []
  | [f] => [f]
  | f₁ :: f₂ :: rest => .or f₁ f₂ :: nc1MergeOr rest

private def nc1ReduceAnd : Nat → List NC1Formula → NC1Formula
  | 0, [f] => f
  | 0, _ => .const true
  | _ + 1, [] => .const true
  | _ + 1, [f] => f
  | k + 1, f :: g :: rest => nc1ReduceAnd k (nc1MergeAnd (f :: g :: rest))

private def nc1ReduceOr : Nat → List NC1Formula → NC1Formula
  | 0, [f] => f
  | 0, _ => .const false
  | _ + 1, [] => .const false
  | _ + 1, [f] => f
  | k + 1, f :: g :: rest => nc1ReduceOr k (nc1MergeOr (f :: g :: rest))

/-- Balanced binary conjunction tree over `fs` of depth `≤ maxDepth fs + Nat.log2 fs.length + 1`
and size `≤ nc1SumSize fs + fs.length`. -/
def nc1BigAnd (fs : List NC1Formula) : NC1Formula :=
  nc1ReduceAnd (Nat.log2 fs.length + 1) fs

/-- Balanced binary disjunction tree over `fs` of depth `≤ maxDepth fs + Nat.log2 fs.length + 1`
and size `≤ nc1SumSize fs + fs.length`. -/
def nc1BigOr (fs : List NC1Formula) : NC1Formula :=
  nc1ReduceOr (Nat.log2 fs.length + 1) fs

private theorem nc1MergeAnd_props (n D : Nat) : ∀ fs : List NC1Formula,
    (nc1MergeAnd fs).length = (fs.length + 1) / 2 ∧
    nc1SumSize (nc1MergeAnd fs) + (nc1MergeAnd fs).length = nc1SumSize fs + fs.length ∧
    ((∀ f ∈ fs, f.WellFormed n) → ∀ f ∈ nc1MergeAnd fs, f.WellFormed n) ∧
    ((∀ f ∈ fs, f.depth ≤ D) → ∀ f ∈ nc1MergeAnd fs, f.depth ≤ D + 1) ∧
    (∀ x : Word, (nc1MergeAnd fs).all (·.eval x) = fs.all (·.eval x))
  | [] => ⟨rfl, rfl, (fun _ _ h => by cases h), (fun _ _ h => by cases h), fun _ => rfl⟩
  | [f] => ⟨by simp [nc1MergeAnd], rfl, fun h g hg => h g hg,
      fun h g hg => Nat.le_trans (h g hg) (Nat.le_succ D), fun _ => rfl⟩
  | f₁ :: f₂ :: rest => by
      obtain ⟨hl, hs, hwf, hd, hev⟩ := nc1MergeAnd_props n D rest
      refine ⟨by simp [nc1MergeAnd, hl]; omega,
        by simp only [nc1MergeAnd, nc1SumSize, NC1Formula.size, List.length_cons]; omega,
        fun h g hg => ?_, fun h g hg => ?_, fun x => ?_⟩
      · rcases List.mem_cons.mp hg with rfl | hrest
        · simp only [NC1Formula.WellFormed, NC1Formula.valid, Bool.and_eq_true]
          exact ⟨h f₁ List.mem_cons_self, h f₂ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
        · exact hwf (fun u hu => h u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))) g hrest
      · rcases List.mem_cons.mp hg with rfl | hrest
        · have h1 := h f₁ List.mem_cons_self
          have h2 := h f₂ (List.mem_cons_of_mem _ List.mem_cons_self)
          dsimp only [NC1Formula.depth]; omega
        · exact hd (fun u hu => h u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))) g hrest
      · simp only [nc1MergeAnd, List.all_cons, NC1Formula.eval, hev x, Bool.and_assoc]

private theorem nc1MergeOr_props (n D : Nat) : ∀ fs : List NC1Formula,
    (nc1MergeOr fs).length = (fs.length + 1) / 2 ∧
    nc1SumSize (nc1MergeOr fs) + (nc1MergeOr fs).length = nc1SumSize fs + fs.length ∧
    ((∀ f ∈ fs, f.WellFormed n) → ∀ f ∈ nc1MergeOr fs, f.WellFormed n) ∧
    ((∀ f ∈ fs, f.depth ≤ D) → ∀ f ∈ nc1MergeOr fs, f.depth ≤ D + 1) ∧
    (∀ x : Word, (nc1MergeOr fs).any (·.eval x) = fs.any (·.eval x))
  | [] => ⟨rfl, rfl, (fun _ _ h => by cases h), (fun _ _ h => by cases h), fun _ => rfl⟩
  | [f] => ⟨by simp [nc1MergeOr], rfl, fun h g hg => h g hg,
      fun h g hg => Nat.le_trans (h g hg) (Nat.le_succ D), fun _ => rfl⟩
  | f₁ :: f₂ :: rest => by
      obtain ⟨hl, hs, hwf, hd, hev⟩ := nc1MergeOr_props n D rest
      refine ⟨by simp [nc1MergeOr, hl]; omega,
        by simp only [nc1MergeOr, nc1SumSize, NC1Formula.size, List.length_cons]; omega,
        fun h g hg => ?_, fun h g hg => ?_, fun x => ?_⟩
      · rcases List.mem_cons.mp hg with rfl | hrest
        · simp only [NC1Formula.WellFormed, NC1Formula.valid, Bool.and_eq_true]
          exact ⟨h f₁ List.mem_cons_self, h f₂ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
        · exact hwf (fun u hu => h u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))) g hrest
      · rcases List.mem_cons.mp hg with rfl | hrest
        · have h1 := h f₁ List.mem_cons_self
          have h2 := h f₂ (List.mem_cons_of_mem _ List.mem_cons_self)
          dsimp only [NC1Formula.depth]; omega
        · exact hd (fun u hu => h u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))) g hrest
      · simp only [nc1MergeOr, List.any_cons, NC1Formula.eval, hev x, Bool.or_assoc]

private theorem nc1ReduceAnd_props (n : Nat) : ∀ (k D : Nat) (fs : List NC1Formula),
    fs.length ≤ 2 ^ k →
    (∀ f ∈ fs, f.WellFormed n) →
    (∀ f ∈ fs, f.depth ≤ D) →
    (nc1ReduceAnd k fs).WellFormed n ∧
    (nc1ReduceAnd k fs).depth ≤ D + k ∧
    (nc1ReduceAnd k fs).size ≤ nc1SumSize fs + fs.length + 1 ∧
    ∀ x : Word, (nc1ReduceAnd k fs).eval x = fs.all (·.eval x)
  | 0, D, [], _, _, _ =>
      ⟨rfl, Nat.zero_le _, by simp [nc1ReduceAnd, NC1Formula.size, nc1SumSize], fun _ => rfl⟩
  | 0, D, [f], _, hwf, hd =>
      ⟨hwf f List.mem_cons_self, by have := hd f List.mem_cons_self; change f.depth ≤ D + 0; omega,
        by simp only [nc1ReduceAnd, nc1SumSize, List.length_singleton]; omega,
        fun x => by simp [nc1ReduceAnd]⟩
  | 0, _, _ :: _ :: _, hlen, _, _ => by simp at hlen
  | k + 1, D, [], _, _, _ =>
      ⟨rfl, Nat.zero_le _, by simp [nc1ReduceAnd, NC1Formula.size, nc1SumSize], fun _ => rfl⟩
  | k + 1, D, [f], _, hwf, hd =>
      ⟨hwf f List.mem_cons_self,
        by have := hd f List.mem_cons_self; change f.depth ≤ D + (k + 1); omega,
        by simp only [nc1ReduceAnd, nc1SumSize, List.length_singleton]; omega,
        fun x => by simp [nc1ReduceAnd]⟩
  | k + 1, D, f₁ :: f₂ :: rest, hlen, hwf, hd => by
      let fs := f₁ :: f₂ :: rest
      obtain ⟨hml, hms, hmwf, hmd, hmev⟩ := nc1MergeAnd_props n D fs
      have hlen' : (nc1MergeAnd fs).length ≤ 2 ^ k := by
        rw [hml]; rw [Nat.pow_succ] at hlen; dsimp only [fs]; omega
      obtain ⟨rwf, rdep, rsz, rev⟩ :=
        nc1ReduceAnd_props n k (D + 1) (nc1MergeAnd fs) hlen' (hmwf hwf) (hmd hd)
      refine ⟨rwf, by change (nc1ReduceAnd k (nc1MergeAnd fs)).depth ≤ D + (k + 1); omega,
        by rw [hms] at rsz; exact rsz,
        fun x => by change (nc1ReduceAnd k (nc1MergeAnd fs)).eval x = _; rw [rev x, hmev x]⟩

private theorem nc1ReduceOr_props (n : Nat) : ∀ (k D : Nat) (fs : List NC1Formula),
    fs.length ≤ 2 ^ k →
    (∀ f ∈ fs, f.WellFormed n) →
    (∀ f ∈ fs, f.depth ≤ D) →
    (nc1ReduceOr k fs).WellFormed n ∧
    (nc1ReduceOr k fs).depth ≤ D + k ∧
    (nc1ReduceOr k fs).size ≤ nc1SumSize fs + fs.length + 1 ∧
    ∀ x : Word, (nc1ReduceOr k fs).eval x = fs.any (·.eval x)
  | 0, D, [], _, _, _ =>
      ⟨rfl, Nat.zero_le _, by simp [nc1ReduceOr, NC1Formula.size, nc1SumSize], fun _ => rfl⟩
  | 0, D, [f], _, hwf, hd =>
      ⟨hwf f List.mem_cons_self, by have := hd f List.mem_cons_self; change f.depth ≤ D + 0; omega,
        by simp only [nc1ReduceOr, nc1SumSize, List.length_singleton]; omega,
        fun x => by simp [nc1ReduceOr]⟩
  | 0, _, _ :: _ :: _, hlen, _, _ => by simp at hlen
  | k + 1, D, [], _, _, _ =>
      ⟨rfl, Nat.zero_le _, by simp [nc1ReduceOr, NC1Formula.size, nc1SumSize], fun _ => rfl⟩
  | k + 1, D, [f], _, hwf, hd =>
      ⟨hwf f List.mem_cons_self,
        by have := hd f List.mem_cons_self; change f.depth ≤ D + (k + 1); omega,
        by simp only [nc1ReduceOr, nc1SumSize, List.length_singleton]; omega,
        fun x => by simp [nc1ReduceOr]⟩
  | k + 1, D, f₁ :: f₂ :: rest, hlen, hwf, hd => by
      let fs := f₁ :: f₂ :: rest
      obtain ⟨hml, hms, hmwf, hmd, hmev⟩ := nc1MergeOr_props n D fs
      have hlen' : (nc1MergeOr fs).length ≤ 2 ^ k := by
        rw [hml]; rw [Nat.pow_succ] at hlen; dsimp only [fs]; omega
      obtain ⟨rwf, rdep, rsz, rev⟩ :=
        nc1ReduceOr_props n k (D + 1) (nc1MergeOr fs) hlen' (hmwf hwf) (hmd hd)
      refine ⟨rwf, by change (nc1ReduceOr k (nc1MergeOr fs)).depth ≤ D + (k + 1); omega,
        by rw [hms] at rsz; exact rsz,
        fun x => by change (nc1ReduceOr k (nc1MergeOr fs)).eval x = _; rw [rev x, hmev x]⟩

private theorem nc1SumSize_le (S : Nat) : ∀ fs : List NC1Formula,
    (∀ f ∈ fs, f.size ≤ S) → nc1SumSize fs ≤ fs.length * S
  | [], _ => Nat.zero_le _
  | f :: fs, h => by
      have h1 := h f List.mem_cons_self
      have h2 := nc1SumSize_le S fs fun g hg => h g (List.mem_cons_of_mem _ hg)
      dsimp only [nc1SumSize, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]; omega

private theorem nc1BigAnd_spec (n D S : Nat) (fs : List NC1Formula)
    (hwf : ∀ f ∈ fs, f.WellFormed n) (hd : ∀ f ∈ fs, f.depth ≤ D) (hs : ∀ f ∈ fs, f.size ≤ S) :
    (nc1BigAnd fs).WellFormed n ∧
    (nc1BigAnd fs).depth ≤ D + Nat.log2 fs.length + 1 ∧
    (nc1BigAnd fs).size ≤ fs.length * (S + 1) + 1 ∧
    ∀ x : Word, (nc1BigAnd fs).eval x = fs.all (·.eval x) := by
  obtain ⟨r1, r2, r3, r4⟩ :=
    nc1ReduceAnd_props n (Nat.log2 fs.length + 1) D fs (Nat.le_of_lt (lt_pow_succ_log2 _)) hwf hd
  have hsum := nc1SumSize_le S fs hs
  refine ⟨r1, by dsimp only [nc1BigAnd]; omega, ?_, r4⟩
  dsimp only [nc1BigAnd]
  rw [Nat.mul_add, Nat.mul_one]; omega

private theorem nc1BigOr_spec (n D S : Nat) (fs : List NC1Formula)
    (hwf : ∀ f ∈ fs, f.WellFormed n) (hd : ∀ f ∈ fs, f.depth ≤ D) (hs : ∀ f ∈ fs, f.size ≤ S) :
    (nc1BigOr fs).WellFormed n ∧
    (nc1BigOr fs).depth ≤ D + Nat.log2 fs.length + 1 ∧
    (nc1BigOr fs).size ≤ fs.length * (S + 1) + 1 ∧
    ∀ x : Word, (nc1BigOr fs).eval x = fs.any (·.eval x) := by
  obtain ⟨r1, r2, r3, r4⟩ :=
    nc1ReduceOr_props n (Nat.log2 fs.length + 1) D fs (Nat.le_of_lt (lt_pow_succ_log2 _)) hwf hd
  have hsum := nc1SumSize_le S fs hs
  refine ⟨r1, by dsimp only [nc1BigOr]; omega, ?_, r4⟩
  dsimp only [nc1BigOr]
  rw [Nat.mul_add, Nat.mul_one]; omega

private def nc1Ite (b t f : NC1Formula) : NC1Formula :=
  .or (.and b t) (.and (.neg b) f)

private def nc1Xor (a b : NC1Formula) : NC1Formula :=
  .or (.and a (.neg b)) (.and (.neg a) b)

private def nc1Maj (a b c : NC1Formula) : NC1Formula :=
  .or (.and a b) (.and (nc1Xor a b) c)

/-- Fan-in-2 `NC1Formula` realization of the 3-bit universal `bfvGateEval` gate. -/
def nc1BfvGate (g0 g1 g2 c0 c1 c2 c3 c4 c5 c6 : NC1Formula) : NC1Formula :=
  let lo0 := nc1Ite g0 (.or c0 c1) (.and c0 c1)
  let lo1 := nc1Ite g0 (nc1Xor c0 c1) (.neg c0)
  let lo := nc1Ite g1 lo1 lo0
  let s1 := nc1Xor (nc1Xor c0 c1) c2
  let m1 := nc1Maj c4 c5 c6
  let hi0 := nc1Ite g0 (nc1Maj s1 m1 c3) (nc1Xor (nc1Xor s1 m1) c3)
  let hi1 := nc1Ite g0 (.const false) c0
  let hi := nc1Ite g1 hi1 hi0
  nc1Ite g2 hi lo

private theorem nc1Ite_spec_gen (n Db Dt Df Sb St Sf : Nat) {b t f : NC1Formula}
    (hb : b.WellFormed n ∧ b.depth ≤ Db ∧ b.size ≤ Sb)
    (ht : t.WellFormed n ∧ t.depth ≤ Dt ∧ t.size ≤ St)
    (hf : f.WellFormed n ∧ f.depth ≤ Df ∧ f.size ≤ Sf) :
    (nc1Ite b t f).WellFormed n ∧
    (nc1Ite b t f).depth ≤ max (max Db Dt) Df + 2 ∧
    (nc1Ite b t f).size ≤ 2 * Sb + St + Sf + 4 ∧
    ∀ x : Word, (nc1Ite b t f).eval x = if b.eval x then t.eval x else f.eval x := by
  refine ⟨by
      simp only [nc1Ite, NC1Formula.WellFormed, NC1Formula.valid, Bool.and_eq_true]
      exact ⟨⟨hb.1, ht.1⟩, ⟨hb.1, hf.1⟩⟩,
    by dsimp only [nc1Ite, NC1Formula.depth]; omega,
    by dsimp only [nc1Ite, NC1Formula.size]; omega,
    fun x => by dsimp only [nc1Ite, NC1Formula.eval]; cases b.eval x <;> simp⟩

private theorem nc1Ite_spec (n D S : Nat) {b t f : NC1Formula}
    (hb : b.WellFormed n ∧ b.depth ≤ D ∧ b.size ≤ S)
    (ht : t.WellFormed n ∧ t.depth ≤ D ∧ t.size ≤ S)
    (hf : f.WellFormed n ∧ f.depth ≤ D ∧ f.size ≤ S) :
    (nc1Ite b t f).WellFormed n ∧
    (nc1Ite b t f).depth ≤ D + 2 ∧
    (nc1Ite b t f).size ≤ 4 * S + 4 ∧
    ∀ x : Word, (nc1Ite b t f).eval x = if b.eval x then t.eval x else f.eval x := by
  have h := nc1Ite_spec_gen n D D D S S S hb ht hf
  exact ⟨h.1, by have := h.2.1; omega, by have := h.2.2.1; omega, h.2.2.2⟩

private theorem nc1Xor_spec (n D₁ D₂ S₁ S₂ : Nat) {a b : NC1Formula}
    (ha : a.WellFormed n ∧ a.depth ≤ D₁ ∧ a.size ≤ S₁)
    (hb : b.WellFormed n ∧ b.depth ≤ D₂ ∧ b.size ≤ S₂) :
    (nc1Xor a b).WellFormed n ∧
    (nc1Xor a b).depth ≤ max D₁ D₂ + 2 ∧
    (nc1Xor a b).size ≤ 2 * S₁ + 2 * S₂ + 5 ∧
    ∀ x : Word, (nc1Xor a b).eval x = xor (a.eval x) (b.eval x) := by
  refine ⟨by
      simp only [nc1Xor, NC1Formula.WellFormed, NC1Formula.valid, Bool.and_eq_true]
      exact ⟨⟨ha.1, hb.1⟩, ⟨ha.1, hb.1⟩⟩,
    by dsimp only [nc1Xor, NC1Formula.depth]; omega,
    by dsimp only [nc1Xor, NC1Formula.size]; omega,
    fun x => by dsimp only [nc1Xor, NC1Formula.eval]; cases a.eval x <;> cases b.eval x <;> rfl⟩

private theorem nc1Maj_spec (n D₁ D₂ D₃ S₁ S₂ S₃ : Nat) {a b c : NC1Formula}
    (ha : a.WellFormed n ∧ a.depth ≤ D₁ ∧ a.size ≤ S₁)
    (hb : b.WellFormed n ∧ b.depth ≤ D₂ ∧ b.size ≤ S₂)
    (hc : c.WellFormed n ∧ c.depth ≤ D₃ ∧ c.size ≤ S₃) :
    (nc1Maj a b c).WellFormed n ∧
    (nc1Maj a b c).depth ≤ max (max D₁ D₂ + 2) D₃ + 2 ∧
    (nc1Maj a b c).size ≤ 3 * S₁ + 3 * S₂ + S₃ + 8 ∧
    ∀ x : Word, (nc1Maj a b c).eval x =
      ((a.eval x && b.eval x) || (xor (a.eval x) (b.eval x) && c.eval x)) := by
  have hx := nc1Xor_spec n D₁ D₂ S₁ S₂ ha hb
  refine ⟨by
      simp only [nc1Maj, NC1Formula.WellFormed, NC1Formula.valid, Bool.and_eq_true]
      exact ⟨⟨ha.1, hb.1⟩, ⟨hx.1, hc.1⟩⟩,
    by dsimp only [nc1Maj, NC1Formula.depth]; have := hx.2.1; omega,
    by dsimp only [nc1Maj, NC1Formula.size]; have := hx.2.2.1; omega,
    fun x => by
      dsimp only [nc1Maj, NC1Formula.eval]
      rw [hx.2.2.2 x]⟩

private theorem nc1BfvGate_spec (n D S : Nat) (hS : 1 ≤ S)
    (g0 g1 g2 c0 c1 c2 c3 c4 c5 c6 : NC1Formula)
    (hAll : ∀ f ∈ [g0, g1, g2, c0, c1, c2, c3, c4, c5, c6],
      f.WellFormed n ∧ f.depth ≤ D ∧ f.size ≤ S) :
    let r := nc1BfvGate g0 g1 g2 c0 c1 c2 c3 c4 c5 c6
    r.WellFormed n ∧ r.depth ≤ D + 14 ∧ r.size ≤ 512 * S ∧
    ∀ x : Word, r.eval x =
      bfvGateEval (g0.eval x) (g1.eval x) (g2.eval x)
        (c0.eval x) (c1.eval x) (c2.eval x) (c3.eval x) (c4.eval x) (c5.eval x) (c6.eval x) := by
  have hg0 := hAll g0 (by simp); have hg1 := hAll g1 (by simp); have hg2 := hAll g2 (by simp)
  have hc0 := hAll c0 (by simp); have hc1 := hAll c1 (by simp); have hc2 := hAll c2 (by simp)
  have hc3 := hAll c3 (by simp); have hc4 := hAll c4 (by simp); have hc5 := hAll c5 (by simp)
  have hc6 := hAll c6 (by simp)
  have hOr : (NC1Formula.or c0 c1).WellFormed n ∧ (NC1Formula.or c0 c1).depth ≤ D + 1 ∧
      (NC1Formula.or c0 c1).size ≤ 2 * S + 1 :=
    ⟨by simp only [NC1Formula.WellFormed, NC1Formula.valid, Bool.and_eq_true]; exact ⟨hc0.1, hc1.1⟩,
      by dsimp only [NC1Formula.depth]; omega, by dsimp only [NC1Formula.size]; omega⟩
  have hAnd : (NC1Formula.and c0 c1).WellFormed n ∧ (NC1Formula.and c0 c1).depth ≤ D + 1 ∧
      (NC1Formula.and c0 c1).size ≤ 2 * S + 1 :=
    ⟨by simp only [NC1Formula.WellFormed, NC1Formula.valid, Bool.and_eq_true]; exact ⟨hc0.1, hc1.1⟩,
      by dsimp only [NC1Formula.depth]; omega, by dsimp only [NC1Formula.size]; omega⟩
  have hNeg : (NC1Formula.neg c0).WellFormed n ∧ (NC1Formula.neg c0).depth ≤ D ∧
      (NC1Formula.neg c0).size ≤ S + 1 :=
    ⟨hc0.1, hc0.2.1, by dsimp only [NC1Formula.size]; omega⟩
  have hx01 := nc1Xor_spec n D D S S hc0 hc1
  have hs1 := nc1Xor_spec n (D + 2) D (4 * S + 5) S
    ⟨hx01.1, by have := hx01.2.1; omega, by have := hx01.2.2.1; omega⟩ hc2
  have hm1 := nc1Maj_spec n D D D S S S hc4 hc5 hc6
  have hs1m1 := nc1Xor_spec n (D + 4) (D + 4) (10 * S + 15) (7 * S + 8)
    ⟨hs1.1, by have := hs1.2.1; omega, by have := hs1.2.2.1; omega⟩
    ⟨hm1.1, by have := hm1.2.1; omega, by have := hm1.2.2.1; omega⟩
  have hSum := nc1Xor_spec n (D + 6) D (34 * S + 51) S
    ⟨hs1m1.1, by have := hs1m1.2.1; omega, by have := hs1m1.2.2.1; omega⟩ hc3
  have hCar := nc1Maj_spec n (D + 4) (D + 4) D (10 * S + 15) (7 * S + 8) S
    ⟨hs1.1, by have := hs1.2.1; omega, by have := hs1.2.2.1; omega⟩
    ⟨hm1.1, by have := hm1.2.1; omega, by have := hm1.2.2.1; omega⟩ hc3
  have hlo0 := nc1Ite_spec_gen n D (D + 1) (D + 1) S (2 * S + 1) (2 * S + 1) hg0 hOr hAnd
  have hlo1 := nc1Ite_spec_gen n D (D + 2) D S (4 * S + 5) (S + 1) hg0
    ⟨hx01.1, by have := hx01.2.1; omega, by have := hx01.2.2.1; omega⟩ hNeg
  have hlo := nc1Ite_spec_gen n D (D + 4) (D + 3) S (7 * S + 10) (6 * S + 6) hg1
    ⟨hlo1.1, by have := hlo1.2.1; omega, by have := hlo1.2.2.1; omega⟩
    ⟨hlo0.1, by have := hlo0.2.1; omega, by have := hlo0.2.2.1; omega⟩
  have hhi0 := nc1Ite_spec_gen n D (D + 8) (D + 8) S (52 * S + 77) (70 * S + 107) hg0
    ⟨hCar.1, by have := hCar.2.1; omega, by have := hCar.2.2.1; omega⟩
    ⟨hSum.1, by have := hSum.2.1; omega, by have := hSum.2.2.1; omega⟩
  have hhi1 := nc1Ite_spec_gen n D 0 D S 1 S (t := .const false) hg0
    ⟨rfl, Nat.zero_le _, by simp [NC1Formula.size]⟩ hc0
  have hhi := nc1Ite_spec_gen n D (D + 2) (D + 10) S (3 * S + 5) (124 * S + 188) hg1
    ⟨hhi1.1, by have := hhi1.2.1; omega, by have := hhi1.2.2.1; omega⟩
    ⟨hhi0.1, by have := hhi0.2.1; omega, by have := hhi0.2.2.1; omega⟩
  have hfin := nc1Ite_spec_gen n D (D + 12) (D + 6) S (129 * S + 197) (15 * S + 20) hg2
    ⟨hhi.1, by have := hhi.2.1; omega, by have := hhi.2.2.1; omega⟩
    ⟨hlo.1, by have := hlo.2.1; omega, by have := hlo.2.2.1; omega⟩
  refine ⟨hfin.1, by dsimp only [nc1BfvGate]; have := hfin.2.1; omega,
    by dsimp only [nc1BfvGate]; have := hfin.2.2.1; omega, fun x => ?_⟩
  dsimp only [nc1BfvGate, bfvGateEval]
  rw [hfin.2.2.2 x, hhi.2.2.2 x, hhi1.2.2.2 x, hhi0.2.2.2 x, hCar.2.2.2 x, hSum.2.2.2 x,
    hs1m1.2.2.2 x, hs1.2.2.2 x, hm1.2.2.2 x, hlo.2.2.2 x, hlo1.2.2.2 x, hlo0.2.2.2 x,
    hx01.2.2.2 x]
  rfl

/-! ### 1.2: `NC¹` Compilation of `SigmaB0Form`, `BFVSpec`, and `SOWit .vnc1` -/

private def NC1EnvOk (n D S : Nat) (fenv : Nat → List NC1Formula) (σFn : Word → Nat → Word) : Prop :=
  (∀ U, ∀ f ∈ fenv U, f.WellFormed n ∧ f.depth ≤ D ∧ f.size ≤ S) ∧
  (∀ x : Word, x.length = n → ∀ U, (fenv U).map (·.eval x) = σFn x U)

private theorem NC1EnvOk.len_eq {n D S : Nat} {fenv : Nat → List NC1Formula}
    {σFn : Word → Nat → Word} (h : NC1EnvOk n D S fenv σFn) {x : Word} (hx : x.length = n) (U : Nat) :
    (σFn x U).length = (fenv U).length := by
  rw [← h.2 x hx U, List.length_map]

private theorem NC1EnvOk.evalTerm_eq {n D S : Nat} {fenv : Nat → List NC1Formula}
    {σFn : Word → Nat → Word} (h : NC1EnvOk n D S fenv σFn) {x : Word} (hx : x.length = n)
    (ρ : Nat → Nat) (t : NumTerm) :
    t.eval ρ (σFn x) = t.evalLen ρ (fun U => (fenv U).length) := by
  dsimp only [NumTerm.eval]
  have hfun : (fun U => (σFn x U).length) = (fun U => (fenv U).length) :=
    funext fun U => h.len_eq hx U
  rw [hfun]

/-- Compiles a `SigmaB0Form` into an `O(log n)`-depth polynomial-size `NC1Formula`. -/
def nc1CompileForm (ρ : Nat → Nat) (fenv : Nat → List NC1Formula) : SigmaB0Form → NC1Formula
  | .eq t₁ t₂ =>
      .const (decide (t₁.evalLen ρ (fun U => (fenv U).length) =
        t₂.evalLen ρ (fun U => (fenv U).length)))
  | .le t₁ t₂ =>
      .const (decide (t₁.evalLen ρ (fun U => (fenv U).length) ≤
        t₂.evalLen ρ (fun U => (fenv U).length)))
  | .lt t₁ t₂ =>
      .const (decide (t₁.evalLen ρ (fun U => (fenv U).length) <
        t₂.evalLen ρ (fun U => (fenv U).length)))
  | .const b => .const b
  | .mem t U =>
      let idx := t.evalLen ρ (fun V => (fenv V).length)
      (fenv U).getD idx (.const false)
  | .neg φ => .neg (nc1CompileForm ρ fenv φ)
  | .and φ ψ => .and (nc1CompileForm ρ fenv φ) (nc1CompileForm ρ fenv ψ)
  | .or φ ψ => .or (nc1CompileForm ρ fenv φ) (nc1CompileForm ρ fenv ψ)
  | .bAll x b φ =>
      let bound := b.evalLen ρ (fun U => (fenv U).length)
      nc1BigAnd ((List.range bound).map fun k => nc1CompileForm (updateEnv ρ x k) fenv φ)
  | .bEx x b φ =>
      let bound := b.evalLen ρ (fun U => (fenv U).length)
      nc1BigOr ((List.range bound).map fun k => nc1CompileForm (updateEnv ρ x k) fenv φ)

private theorem nc1CompileForm_spec (φ : SigmaB0Form) :
    ∃ (cF dF kF : Nat), ∀ (n eB D S : Nat) (_he : 1 ≤ eB) (_hS : 1 ≤ S)
      (ρ : Nat → Nat) (fenv : Nat → List NC1Formula) (σFn : Word → Nat → Word),
      (∀ y, ρ y ≤ (n + 2) ^ eB) → (∀ U, (fenv U).length ≤ (n + 2) ^ eB) →
      NC1EnvOk n D S fenv σFn →
      let r := nc1CompileForm ρ fenv φ
      r.WellFormed n ∧
      r.depth ≤ D + cF * eB * (Nat.log2 (n + 2) + 2) + dF ∧
      r.size ≤ (n + 2) ^ (eB * kF) * S ∧
      ∀ x : Word, x.length = n → r.eval x = satSigmaB0 ρ (σFn x) φ := by
  induction φ with
  | eq t₁ t₂ | le t₁ t₂ | lt t₁ t₂ | const b =>
      refine ⟨0, 0, 0, fun n eB D S _ hS ρ fenv σFn _ _ hEnv => ?_⟩
      dsimp only [nc1CompileForm]
      refine ⟨rfl, Nat.zero_le _, by simp [NC1Formula.size]; exact hS, fun x hx => ?_⟩
      dsimp only [NC1Formula.eval, satSigmaB0]
      try rw [hEnv.evalTerm_eq hx ρ t₁, hEnv.evalTerm_eq hx ρ t₂]
  | mem t U =>
      refine ⟨0, 0, 0, fun n eB D S _ hS ρ fenv σFn _ _ hEnv => ?_⟩
      dsimp only [nc1CompileForm]
      let idx := t.evalLen ρ (fun V => (fenv V).length)
      by_cases hlt : idx < (fenv U).length
      · have hgd : (fenv U).getD idx (.const false) ∈ fenv U := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem _
        have ⟨h1, h2, h3⟩ := hEnv.1 U _ hgd
        refine ⟨h1, by simp; exact h2, by simp; exact h3, fun x hx => ?_⟩
        dsimp only [satSigmaB0]
        rw [hEnv.evalTerm_eq hx ρ t, ← hEnv.2 x hx U]
        dsimp only [OracleCircuit.lookup]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
          List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
      · have hgd : (fenv U).getD idx (.const false) = .const false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        rw [hgd]
        refine ⟨rfl, Nat.zero_le _, by simp [NC1Formula.size]; exact hS, fun x hx => ?_⟩
        dsimp only [NC1Formula.eval, satSigmaB0]
        rw [hEnv.evalTerm_eq hx ρ t, ← hEnv.2 x hx U]
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_eq_none (by simp; omega)]; rfl
  | neg φ ih =>
      obtain ⟨c₁, d₁, k₁, h₁⟩ := ih
      refine ⟨c₁, d₁, k₁ + 1, fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      obtain ⟨hwf, hd, hsz, hev⟩ := h₁ n eB D S he hS ρ fenv σFn hρ hL hEnv
      dsimp only [nc1CompileForm]
      have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      have hp : 1 ≤ (n + 2) ^ (eB * k₁) * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      refine ⟨hwf, hd, ?_, fun x hx => by dsimp only [NC1Formula.eval, satSigmaB0]; rw [hev x hx]⟩
      dsimp only [NC1Formula.size]
      calc 1 + (nc1CompileForm ρ fenv φ).size ≤ 2 * ((n + 2) ^ (eB * k₁) * S) := by omega
        _ ≤ (n + 2) ^ eB * ((n + 2) ^ (eB * k₁) * S) := Nat.mul_le_mul_right _ hB2
        _ = (n + 2) ^ (eB * (k₁ + 1)) * S := by
            rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  | and φ ψ ih₁ ih₂ =>
      obtain ⟨c₁, d₁, k₁, h₁⟩ := ih₁
      obtain ⟨c₂, d₂, k₂, h₂⟩ := ih₂
      refine ⟨max c₁ c₂, max d₁ d₂ + 1, max k₁ k₂ + 2,
        fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      obtain ⟨hwf₁, hd₁, hsz₁, hev₁⟩ := h₁ n eB D S he hS ρ fenv σFn hρ hL hEnv
      obtain ⟨hwf₂, hd₂, hsz₂, hev₂⟩ := h₂ n eB D S he hS ρ fenv σFn hρ hL hEnv
      dsimp only [nc1CompileForm]
      have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      let m := max k₁ k₂
      have hm1 : (n + 2) ^ (eB * k₁) ≤ (n + 2) ^ (eB * m) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB (Nat.le_max_left _ _))
      have hm2 : (n + 2) ^ (eB * k₂) ≤ (n + 2) ^ (eB * m) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB (Nat.le_max_right _ _))
      have h1S := Nat.le_trans hsz₁ (Nat.mul_le_mul_right S hm1)
      have h2S := Nat.le_trans hsz₂ (Nat.mul_le_mul_right S hm2)
      have hp : 1 ≤ (n + 2) ^ (eB * m) * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have h4 : 4 ≤ (n + 2) ^ (eB * 2) := by
        rw [Nat.pow_mul, Nat.pow_two]; exact Nat.mul_le_mul hB2 hB2
      refine ⟨by simp only [NC1Formula.WellFormed, NC1Formula.valid, Bool.and_eq_true]; exact ⟨hwf₁, hwf₂⟩, ?_, ?_,
        fun x hx => by dsimp only [NC1Formula.eval, satSigmaB0]; rw [hev₁ x hx, hev₂ x hx]⟩
      · dsimp only [NC1Formula.depth]
        have hc1 : c₁ * eB * (Nat.log2 (n + 2) + 2) ≤ max c₁ c₂ * eB * (Nat.log2 (n + 2) + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
        have hc2 : c₂ * eB * (Nat.log2 (n + 2) + 2) ≤ max c₁ c₂ * eB * (Nat.log2 (n + 2) + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
        omega
      · dsimp only [NC1Formula.size]
        calc 1 + (nc1CompileForm ρ fenv φ).size + (nc1CompileForm ρ fenv ψ).size
              ≤ 4 * ((n + 2) ^ (eB * m) * S) := by omega
          _ ≤ (n + 2) ^ (eB * 2) * ((n + 2) ^ (eB * m) * S) := Nat.mul_le_mul_right _ h4
          _ = (n + 2) ^ (eB * (m + 2)) * S := by
              rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; rw [Nat.mul_add, Nat.add_comm]
  | or φ ψ ih₁ ih₂ =>
      obtain ⟨c₁, d₁, k₁, h₁⟩ := ih₁
      obtain ⟨c₂, d₂, k₂, h₂⟩ := ih₂
      refine ⟨max c₁ c₂, max d₁ d₂ + 1, max k₁ k₂ + 2,
        fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      obtain ⟨hwf₁, hd₁, hsz₁, hev₁⟩ := h₁ n eB D S he hS ρ fenv σFn hρ hL hEnv
      obtain ⟨hwf₂, hd₂, hsz₂, hev₂⟩ := h₂ n eB D S he hS ρ fenv σFn hρ hL hEnv
      dsimp only [nc1CompileForm]
      have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      let m := max k₁ k₂
      have hm1 : (n + 2) ^ (eB * k₁) ≤ (n + 2) ^ (eB * m) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB (Nat.le_max_left _ _))
      have hm2 : (n + 2) ^ (eB * k₂) ≤ (n + 2) ^ (eB * m) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB (Nat.le_max_right _ _))
      have h1S := Nat.le_trans hsz₁ (Nat.mul_le_mul_right S hm1)
      have h2S := Nat.le_trans hsz₂ (Nat.mul_le_mul_right S hm2)
      have hp : 1 ≤ (n + 2) ^ (eB * m) * S := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have h4 : 4 ≤ (n + 2) ^ (eB * 2) := by
        rw [Nat.pow_mul, Nat.pow_two]; exact Nat.mul_le_mul hB2 hB2
      refine ⟨by simp only [NC1Formula.WellFormed, NC1Formula.valid, Bool.and_eq_true]; exact ⟨hwf₁, hwf₂⟩, ?_, ?_,
        fun x hx => by dsimp only [NC1Formula.eval, satSigmaB0]; rw [hev₁ x hx, hev₂ x hx]⟩
      · dsimp only [NC1Formula.depth]
        have hc1 : c₁ * eB * (Nat.log2 (n + 2) + 2) ≤ max c₁ c₂ * eB * (Nat.log2 (n + 2) + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
        have hc2 : c₂ * eB * (Nat.log2 (n + 2) + 2) ≤ max c₁ c₂ * eB * (Nat.log2 (n + 2) + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
        omega
      · dsimp only [NC1Formula.size]
        calc 1 + (nc1CompileForm ρ fenv φ).size + (nc1CompileForm ρ fenv ψ).size
              ≤ 4 * ((n + 2) ^ (eB * m) * S) := by omega
          _ ≤ (n + 2) ^ (eB * 2) * ((n + 2) ^ (eB * m) * S) := Nat.mul_le_mul_right _ h4
          _ = (n + 2) ^ (eB * (m + 2)) * S := by
              rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; rw [Nat.mul_add, Nat.add_comm]
  | bAll x b φ ih =>
      obtain ⟨c₁, d₁, k₁, h₁⟩ := ih
      let eb := b.polyExp
      refine ⟨c₁ * eb + eb, d₁ + 1, eb * k₁ + eb + 2,
        fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      let B := (n + 2) ^ eB
      have hB2 : 2 ≤ B := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      let bound := b.evalLen ρ (fun U => (fenv U).length)
      have hbound : bound ≤ (n + 2) ^ (eB * eb) := by
        rw [Nat.pow_mul]; exact numTerm_evalLen_le_pow b B hB2 ρ _ hρ hL
      have heB' : 1 ≤ eB * eb := Nat.mul_pos he b.polyExp_pos
      have hBB' : (n + 2) ^ eB ≤ (n + 2) ^ (eB * eb) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right eB b.polyExp_pos)
      let fs := (List.range bound).map fun k => nc1CompileForm (updateEnv ρ x k) fenv φ
      let D₁ := D + c₁ * (eB * eb) * (Nat.log2 (n + 2) + 2) + d₁
      let S₁ := (n + 2) ^ (eB * eb * k₁) * S
      have hmem : ∀ f ∈ fs, f.WellFormed n ∧ f.depth ≤ D₁ ∧ f.size ≤ S₁ := by
        intro f hf
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
        have hklt : k < bound := List.mem_range.mp hk
        have hρ' : ∀ y, updateEnv ρ x k y ≤ (n + 2) ^ (eB * eb) := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        have ⟨r1, r2, r3, _⟩ := h₁ n (eB * eb) D S heB' hS (updateEnv ρ x k) fenv σFn hρ'
          (fun U => Nat.le_trans (hL U) hBB') hEnv
        exact ⟨r1, r2, r3⟩
      obtain ⟨rwf, rdep, rsz, rev⟩ :=
        nc1BigAnd_spec n D₁ S₁ fs (fun f hf => (hmem f hf).1) (fun f hf => (hmem f hf).2.1)
          (fun f hf => (hmem f hf).2.2)
      dsimp only [nc1CompileForm]
      have hfs_len : fs.length = bound := by simp [fs]
      have hlog : Nat.log2 fs.length ≤ eB * eb * (Nat.log2 (n + 2) + 2) := by
        rw [hfs_len]; exact log2_le_of_le_pow hbound
      refine ⟨rwf, ?_, ?_, fun xw hxw => ?_⟩
      · have hdist : (c₁ * eb + eb) * eB * (Nat.log2 (n + 2) + 2) =
            c₁ * (eB * eb) * (Nat.log2 (n + 2) + 2) + eB * eb * (Nat.log2 (n + 2) + 2) := by
          rw [Nat.add_mul, Nat.add_mul]; congr 1
          · congr 1; rw [Nat.mul_assoc, Nat.mul_comm eb eB]
          · congr 1; rw [Nat.mul_comm eb eB]
        rw [hdist]; dsimp only [fs, bound, D₁] at rdep hlog; omega
      · rw [hfs_len] at rsz
        have hS1_pos : 1 ≤ S₁ := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
        have h4 : 4 ≤ (n + 2) ^ (eB * 2) := by
          rw [Nat.pow_mul, Nat.pow_two]; exact Nat.mul_le_mul hB2 hB2
        have hp_pos : 1 ≤ (n + 2) ^ (eB * eb) * S₁ :=
          Nat.mul_pos (Nat.pow_pos (by omega)) hS1_pos
        calc (nc1BigAnd fs).size ≤ bound * (S₁ + 1) + 1 := rsz
          _ ≤ (n + 2) ^ (eB * eb) * (2 * S₁) + 1 := by
              have := Nat.mul_le_mul hbound (show S₁ + 1 ≤ 2 * S₁ by omega); omega
          _ ≤ 4 * ((n + 2) ^ (eB * eb) * S₁) := by
              rw [← Nat.mul_assoc, Nat.mul_comm ((n + 2) ^ (eB * eb)) 2, Nat.mul_assoc]; omega
          _ ≤ (n + 2) ^ (eB * 2) * ((n + 2) ^ (eB * eb) * S₁) := Nat.mul_le_mul_right _ h4
          _ = (n + 2) ^ (eB * (eb * k₁ + eb + 2)) * S := by
              dsimp only [S₁]
              rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
              congr 2; rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc]; omega
      · rw [rev xw, List.all_map]
        dsimp only [satSigmaB0]
        rw [hEnv.evalTerm_eq hxw ρ b]
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, List.mem_range, Function.comp_apply]
        constructor <;> intro h k hk
        · have hρ' : ∀ y, updateEnv ρ x k y ≤ (n + 2) ^ (eB * eb) := fun y => by
            by_cases hy : y = x
            · subst hy; rw [updateEnv_same]; omega
            · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
          rw [← (h₁ n (eB * eb) D S heB' hS (updateEnv ρ x k) fenv σFn hρ'
            (fun U => Nat.le_trans (hL U) hBB') hEnv).2.2.2 xw hxw]
          exact h k hk
        · have hρ' : ∀ y, updateEnv ρ x k y ≤ (n + 2) ^ (eB * eb) := fun y => by
            by_cases hy : y = x
            · subst hy; rw [updateEnv_same]; omega
            · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
          rw [(h₁ n (eB * eb) D S heB' hS (updateEnv ρ x k) fenv σFn hρ'
            (fun U => Nat.le_trans (hL U) hBB') hEnv).2.2.2 xw hxw]
          exact h k hk
  | bEx x b φ ih =>
      obtain ⟨c₁, d₁, k₁, h₁⟩ := ih
      let eb := b.polyExp
      refine ⟨c₁ * eb + eb, d₁ + 1, eb * k₁ + eb + 2,
        fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      let B := (n + 2) ^ eB
      have hB2 : 2 ≤ B := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      let bound := b.evalLen ρ (fun U => (fenv U).length)
      have hbound : bound ≤ (n + 2) ^ (eB * eb) := by
        rw [Nat.pow_mul]; exact numTerm_evalLen_le_pow b B hB2 ρ _ hρ hL
      have heB' : 1 ≤ eB * eb := Nat.mul_pos he b.polyExp_pos
      have hBB' : (n + 2) ^ eB ≤ (n + 2) ^ (eB * eb) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right eB b.polyExp_pos)
      let fs := (List.range bound).map fun k => nc1CompileForm (updateEnv ρ x k) fenv φ
      let D₁ := D + c₁ * (eB * eb) * (Nat.log2 (n + 2) + 2) + d₁
      let S₁ := (n + 2) ^ (eB * eb * k₁) * S
      have hmem : ∀ f ∈ fs, f.WellFormed n ∧ f.depth ≤ D₁ ∧ f.size ≤ S₁ := by
        intro f hf
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
        have hklt : k < bound := List.mem_range.mp hk
        have hρ' : ∀ y, updateEnv ρ x k y ≤ (n + 2) ^ (eB * eb) := fun y => by
          by_cases hy : y = x
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
        have ⟨r1, r2, r3, _⟩ := h₁ n (eB * eb) D S heB' hS (updateEnv ρ x k) fenv σFn hρ'
          (fun U => Nat.le_trans (hL U) hBB') hEnv
        exact ⟨r1, r2, r3⟩
      obtain ⟨rwf, rdep, rsz, rev⟩ :=
        nc1BigOr_spec n D₁ S₁ fs (fun f hf => (hmem f hf).1) (fun f hf => (hmem f hf).2.1)
          (fun f hf => (hmem f hf).2.2)
      dsimp only [nc1CompileForm]
      have hfs_len : fs.length = bound := by simp [fs]
      have hlog : Nat.log2 fs.length ≤ eB * eb * (Nat.log2 (n + 2) + 2) := by
        rw [hfs_len]; exact log2_le_of_le_pow hbound
      refine ⟨rwf, ?_, ?_, fun xw hxw => ?_⟩
      · have hdist : (c₁ * eb + eb) * eB * (Nat.log2 (n + 2) + 2) =
            c₁ * (eB * eb) * (Nat.log2 (n + 2) + 2) + eB * eb * (Nat.log2 (n + 2) + 2) := by
          rw [Nat.add_mul, Nat.add_mul]; congr 1
          · congr 1; rw [Nat.mul_assoc, Nat.mul_comm eb eB]
          · congr 1; rw [Nat.mul_comm eb eB]
        rw [hdist]; dsimp only [fs, bound, D₁] at rdep hlog; omega
      · rw [hfs_len] at rsz
        have hS1_pos : 1 ≤ S₁ := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
        have h4 : 4 ≤ (n + 2) ^ (eB * 2) := by
          rw [Nat.pow_mul, Nat.pow_two]; exact Nat.mul_le_mul hB2 hB2
        have hp_pos : 1 ≤ (n + 2) ^ (eB * eb) * S₁ :=
          Nat.mul_pos (Nat.pow_pos (by omega)) hS1_pos
        calc (nc1BigOr fs).size ≤ bound * (S₁ + 1) + 1 := rsz
          _ ≤ (n + 2) ^ (eB * eb) * (2 * S₁) + 1 := by
              have := Nat.mul_le_mul hbound (show S₁ + 1 ≤ 2 * S₁ by omega); omega
          _ ≤ 4 * ((n + 2) ^ (eB * eb) * S₁) := by
              rw [← Nat.mul_assoc, Nat.mul_comm ((n + 2) ^ (eB * eb)) 2, Nat.mul_assoc]; omega
          _ ≤ (n + 2) ^ (eB * 2) * ((n + 2) ^ (eB * eb) * S₁) := Nat.mul_le_mul_right _ h4
          _ = (n + 2) ^ (eB * (eb * k₁ + eb + 2)) * S := by
              dsimp only [S₁]
              rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
              congr 2; rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc]; omega
      · rw [rev xw, List.any_map]
        dsimp only [satSigmaB0]
        rw [hEnv.evalTerm_eq hxw ρ b]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_range, Function.comp_apply]
        constructor <;> rintro ⟨k, hk, hkt⟩
        · have hρ' : ∀ y, updateEnv ρ x k y ≤ (n + 2) ^ (eB * eb) := fun y => by
            by_cases hy : y = x
            · subst hy; rw [updateEnv_same]; omega
            · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
          refine ⟨k, hk, ?_⟩
          rwa [(h₁ n (eB * eb) D S heB' hS (updateEnv ρ x k) fenv σFn hρ'
            (fun U => Nat.le_trans (hL U) hBB') hEnv).2.2.2 xw hxw] at hkt
        · have hρ' : ∀ y, updateEnv ρ x k y ≤ (n + 2) ^ (eB * eb) := fun y => by
            by_cases hy : y = x
            · subst hy; rw [updateEnv_same]; omega
            · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB'
          refine ⟨k, hk, ?_⟩
          rw [(h₁ n (eB * eb) D S heB' hS (updateEnv ρ x k) fenv σFn hρ'
            (fun U => Nat.le_trans (hL U) hBB') hEnv).2.2.2 xw hxw]
          exact hkt

/-- Unfolds a `BFVSpec` tree node `m` down to leaves over `rem` binary-tree levels into `W`
`NC1Formula` trees. -/
def nc1BFVNode (spec : BFVSpec) (ρ : Nat → Nat) (fenv : Nat → List NC1Formula) (a W : Nat) :
    Nat → Nat → List NC1Formula
  | 0, m =>
      if a ≤ m then
        (List.range W).map fun j =>
          nc1CompileForm (updateEnv (updateEnv ρ spec.mVar m) spec.jVar j) fenv spec.leaf
      else List.replicate W (.const false)
  | rem + 1, m =>
      if a ≤ m then
        (List.range W).map fun j =>
          nc1CompileForm (updateEnv (updateEnv ρ spec.mVar m) spec.jVar j) fenv spec.leaf
      else if 0 < m then
        let left := nc1BFVNode spec ρ fenv a W rem (2 * m)
        let right := nc1BFVNode spec ρ fenv a W rem (2 * m + 1)
        let child := left ++ right
        (List.range W).map fun j =>
          let ρ' := updateEnv (updateEnv ρ spec.mVar m) spec.jVar j
          let tapF (r : Fin 7) : NC1Formula :=
            match (List.range (2 * W)).find? (fun d =>
              satArithOnly (updateEnv ρ' spec.dVar d) (fun U => (fenv U).length) (spec.sel r)) with
            | none => .const false
            | some d => child.getD d (.const false)
          nc1BfvGate
            (nc1CompileForm ρ' fenv spec.g0) (nc1CompileForm ρ' fenv spec.g1)
            (nc1CompileForm ρ' fenv spec.g2)
            (tapF 0) (tapF 1) (tapF 2) (tapF 3) (tapF 4) (tapF 5) (tapF 6)
      else List.replicate W (.const false)

/-- Compiles a `BFVSpec` into `2 * a * W` `NC1Formula` trees of depth `O(log n)` and polynomial
size by unfolding each node over `H = Nat.log2 a + 1` levels. -/
def nc1CompileBFV (spec : BFVSpec) (ρ : Nat → Nat) (fenv : Nat → List NC1Formula) :
    List NC1Formula :=
  let a := spec.aTerm.evalLen ρ (fun U => (fenv U).length)
  let W := spec.wTerm.evalLen ρ (fun U => (fenv U).length)
  let H := Nat.log2 a + 1
  ((List.range (2 * a)).map fun m => nc1BFVNode spec ρ fenv a W H m).flatten

private theorem nc1BFVNode_length (spec : BFVSpec) (ρ : Nat → Nat) (fenv : Nat → List NC1Formula)
    (a W : Nat) : ∀ rem m : Nat, (nc1BFVNode spec ρ fenv a W rem m).length = W
  | 0, m => by dsimp only [nc1BFVNode]; split_ifs <;> simp
  | _ + 1, m => by dsimp only [nc1BFVNode]; split_ifs <;> simp

private theorem nc1CompileBFV_spec (spec : BFVSpec) :
    ∃ (cB dB lB kB : Nat), ∀ (n eB D S : Nat) (_he : 1 ≤ eB) (_hS : 1 ≤ S)
      (ρ : Nat → Nat) (fenv : Nat → List NC1Formula) (σFn : Word → Nat → Word),
      (∀ y, ρ y ≤ (n + 2) ^ eB) → (∀ U, (fenv U).length ≤ (n + 2) ^ eB) →
      NC1EnvOk n D S fenv σFn →
      let outs := nc1CompileBFV spec ρ fenv
      outs.length = spec.lenTerm.evalLen ρ (fun U => (fenv U).length) ∧
      outs.length ≤ (n + 2) ^ (eB * lB) ∧
      (∀ f ∈ outs, f.WellFormed n ∧
        f.depth ≤ D + cB * eB * (Nat.log2 (n + 2) + 2) + dB ∧
        f.size ≤ (n + 2) ^ (eB * kB) * S) ∧
      ∀ x : Word, x.length = n → outs.map (·.eval x) = evalBFV spec ρ (σFn x) := by
  obtain ⟨cL, dL, kL, hL_f⟩ := nc1CompileForm_spec spec.leaf
  obtain ⟨c0, d0, k0, h0_f⟩ := nc1CompileForm_spec spec.g0
  obtain ⟨c1, d1, k1, h1_f⟩ := nc1CompileForm_spec spec.g1
  obtain ⟨c2, d2, k2, h2_f⟩ := nc1CompileForm_spec spec.g2
  let eA := spec.aTerm.polyExp
  let eW := spec.wTerm.polyExp
  let eM := max (eA + 1) eW
  let cG := max cL (max c0 (max c1 c2))
  let dG := max dL (max d0 (max d1 d2))
  let kG := max kL (max k0 (max k1 k2))
  refine ⟨cG * eM + 14 * eA, dG + 14, eA + eW + 1, eM * kG + 9 * eA + 18,
    fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
  let B := (n + 2) ^ eB
  have hB2 : 2 ≤ B := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
  let a := spec.aTerm.evalLen ρ (fun U => (fenv U).length)
  let W := spec.wTerm.evalLen ρ (fun U => (fenv U).length)
  let H := Nat.log2 a + 1
  have ha_le : a ≤ (n + 2) ^ (eB * eA) := by
    rw [Nat.pow_mul]; exact numTerm_evalLen_le_pow spec.aTerm B hB2 ρ _ hρ hL
  have hW_le : W ≤ (n + 2) ^ (eB * eW) := by
    rw [Nat.pow_mul]; exact numTerm_evalLen_le_pow spec.wTerm B hB2 ρ _ hρ hL
  have h2a_le : 2 * a ≤ (n + 2) ^ (eB * (eA + 1)) := by
    calc 2 * a ≤ (n + 2) ^ eB * (n + 2) ^ (eB * eA) := Nat.mul_le_mul hB2 ha_le
      _ = (n + 2) ^ (eB * (eA + 1)) := by rw [← Nat.pow_add]; congr 1; rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  have heM_pos : 1 ≤ eM := by dsimp only [eM]; omega
  have heBM : 1 ≤ eB * eM := Nat.mul_pos he heM_pos
  have hBBM : (n + 2) ^ eB ≤ (n + 2) ^ (eB * eM) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right eB heM_pos)
  have h2aM : 2 * a ≤ (n + 2) ^ (eB * eM) :=
    Nat.le_trans h2a_le (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB (Nat.le_max_left _ _)))
  have hWM : W ≤ (n + 2) ^ (eB * eM) :=
    Nat.le_trans hW_le (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB (Nat.le_max_right _ _)))
  let Dg := D + cG * (eB * eM) * (Nat.log2 (n + 2) + 2) + dG
  let Sg := (n + 2) ^ (eB * eM * kG) * S
  have hSg_pos : 1 ≤ Sg := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hρmj : ∀ m j, m < 2 * a → j < W →
      ∀ y, updateEnv (updateEnv ρ spec.mVar m) spec.jVar j y ≤ (n + 2) ^ (eB * eM) := by
    intro m j hm hj y
    by_cases hyj : y = spec.jVar
    · subst hyj; rw [updateEnv_same]; omega
    · rw [updateEnv_ne _ _ hyj]
      by_cases hym : y = spec.mVar
      · subst hym; rw [updateEnv_same]; omega
      · rw [updateEnv_ne _ _ hym]; exact Nat.le_trans (hρ y) hBBM
  have hL_M : ∀ U, (fenv U).length ≤ (n + 2) ^ (eB * eM) := fun U => Nat.le_trans (hL U) hBBM
  have hleaf_ok : ∀ m j, m < 2 * a → j < W →
      let ρ' := updateEnv (updateEnv ρ spec.mVar m) spec.jVar j
      let r := nc1CompileForm ρ' fenv spec.leaf
      r.WellFormed n ∧ r.depth ≤ Dg ∧ r.size ≤ Sg ∧
      ∀ x : Word, x.length = n → r.eval x = satSigmaB0 ρ' (σFn x) spec.leaf := fun m j hm hj => by
    obtain ⟨r1, r2, r3, r4⟩ :=
      hL_f n (eB * eM) D S heBM hS _ fenv σFn (hρmj m j hm hj) hL_M hEnv
    have hc : cL * (eB * eM) * (Nat.log2 (n + 2) + 2) ≤ cG * (eB * eM) * (Nat.log2 (n + 2) + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
    have hk : (n + 2) ^ (eB * eM * kL) ≤ (n + 2) ^ (eB * eM * kG) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
    exact ⟨r1, by dsimp only [Dg, dG]; omega, Nat.le_trans r3 (Nat.mul_le_mul_right S hk), r4⟩
  have hg_ok : ∀ m j, m < 2 * a → j < W →
      let ρ' := updateEnv (updateEnv ρ spec.mVar m) spec.jVar j
      (let r := nc1CompileForm ρ' fenv spec.g0
       r.WellFormed n ∧ r.depth ≤ Dg ∧ r.size ≤ Sg ∧
       ∀ x : Word, x.length = n → r.eval x = satSigmaB0 ρ' (σFn x) spec.g0) ∧
      (let r := nc1CompileForm ρ' fenv spec.g1
       r.WellFormed n ∧ r.depth ≤ Dg ∧ r.size ≤ Sg ∧
       ∀ x : Word, x.length = n → r.eval x = satSigmaB0 ρ' (σFn x) spec.g1) ∧
      (let r := nc1CompileForm ρ' fenv spec.g2
       r.WellFormed n ∧ r.depth ≤ Dg ∧ r.size ≤ Sg ∧
       ∀ x : Word, x.length = n → r.eval x = satSigmaB0 ρ' (σFn x) spec.g2) := fun m j hm hj => by
    obtain ⟨a1, a2, a3, a4⟩ := h0_f n (eB * eM) D S heBM hS _ fenv σFn (hρmj m j hm hj) hL_M hEnv
    obtain ⟨b1, b2, b3, b4⟩ := h1_f n (eB * eM) D S heBM hS _ fenv σFn (hρmj m j hm hj) hL_M hEnv
    obtain ⟨e1, e2, e3, e4⟩ := h2_f n (eB * eM) D S heBM hS _ fenv σFn (hρmj m j hm hj) hL_M hEnv
    refine ⟨⟨a1, ?_, ?_, a4⟩, ⟨b1, ?_, ?_, b4⟩, ⟨e1, ?_, ?_, e4⟩⟩
    · have := Nat.mul_le_mul_right (Nat.log2 (n + 2) + 2)
        (Nat.mul_le_mul_right (eB * eM) (show c0 ≤ cG by dsimp only [cG]; omega))
      dsimp only [Dg, dG]; omega
    · exact Nat.le_trans a3 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ (show k0 ≤ kG by dsimp only [kG]; omega))))
    · have := Nat.mul_le_mul_right (Nat.log2 (n + 2) + 2)
        (Nat.mul_le_mul_right (eB * eM) (show c1 ≤ cG by dsimp only [cG]; omega))
      dsimp only [Dg, dG]; omega
    · exact Nat.le_trans b3 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ (show k1 ≤ kG by dsimp only [kG]; omega))))
    · have := Nat.mul_le_mul_right (Nat.log2 (n + 2) + 2)
        (Nat.mul_le_mul_right (eB * eM) (show c2 ≤ cG by dsimp only [cG]; omega))
      dsimp only [Dg, dG]; omega
    · exact Nat.le_trans e3 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ (show k2 ≤ kG by dsimp only [kG]; omega))))
  have hnode : ∀ (rem m : Nat), m < 2 * a → (m = 0 ∨ a ≤ 2 ^ rem * m) →
      let out := nc1BFVNode spec ρ fenv a W rem m
      (∀ f ∈ out, f.WellFormed n ∧ f.depth ≤ Dg + 14 * rem ∧ f.size ≤ 512 ^ rem * Sg) ∧
      ∀ x : Word, x.length = n →
        out.map (·.eval x) = evalBFVNode spec ρ (σFn x) a W (2 * a - m) m := by
    intro rem
    induction rem with
    | zero =>
        intro m hm hcond
        dsimp only [nc1BFVNode]
        by_cases ham : a ≤ m
        · simp only [ham, ↓reduceIte]
          refine ⟨fun f hf => ?_, fun x hx => ?_⟩
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
            have ⟨r1, r2, r3, _⟩ := hleaf_ok m j hm (List.mem_range.mp hj)
            exact ⟨r1, by omega, by simpa using r3⟩
          · have hpos : 2 * a - m = (2 * a - m - 1) + 1 := by omega
            rw [hpos]; dsimp only [evalBFVNode]; simp only [ham, ↓reduceIte, List.map_map]
            apply List.map_congr_left; intro j hj
            exact (hleaf_ok m j hm (List.mem_range.mp hj)).2.2.2 x hx
        · have hm0 : m = 0 := by rcases hcond with rfl | hge; rfl; simp at hge; omega
          subst hm0
          simp only [ham, ↓reduceIte]
          refine ⟨fun f hf => ?_, fun x _ => ?_⟩
          · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hf
            exact ⟨rfl, Nat.zero_le _, by simp [NC1Formula.size]; exact hSg_pos⟩
          · have hpos : 2 * a - 0 = (2 * a - 1) + 1 := by omega
            rw [hpos]; dsimp only [evalBFVNode]; simp only [ham, ↓reduceIte, Nat.lt_irrefl,
              List.map_replicate]; rfl
    | succ rem ih =>
        intro m hm hcond
        dsimp only [nc1BFVNode]
        by_cases ham : a ≤ m
        · simp only [ham, ↓reduceIte]
          refine ⟨fun f hf => ?_, fun x hx => ?_⟩
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
            have ⟨r1, r2, r3, _⟩ := hleaf_ok m j hm (List.mem_range.mp hj)
            have hpow : 1 ≤ 512 ^ (rem + 1) := Nat.pow_pos (by decide)
            exact ⟨r1, by omega, Nat.le_trans r3 (Nat.le_mul_of_pos_left Sg hpow)⟩
          · have hpos : 2 * a - m = (2 * a - m - 1) + 1 := by omega
            rw [hpos]; dsimp only [evalBFVNode]; simp only [ham, ↓reduceIte, List.map_map]
            apply List.map_congr_left; intro j hj
            exact (hleaf_ok m j hm (List.mem_range.mp hj)).2.2.2 x hx
        · by_cases hmpos : 0 < m
          · simp only [ham, hmpos, ↓reduceIte]
            have hge : a ≤ 2 ^ (rem + 1) * m := by rcases hcond with rfl | hge; omega; exact hge
            have h2m : a ≤ 2 ^ rem * (2 * m) := by
              rw [Nat.pow_succ] at hge
              calc a ≤ 2 ^ rem * 2 * m := hge
                _ = 2 ^ rem * (2 * m) := Nat.mul_assoc _ _ _
            have h2m1 : a ≤ 2 ^ rem * (2 * m + 1) := by
              have := Nat.mul_le_mul_left (2 ^ rem) (show 2 * m ≤ 2 * m + 1 by omega); omega
            obtain ⟨hL_ok, hL_ev⟩ := ih (2 * m) (by omega) (Or.inr h2m)
            obtain ⟨hR_ok, hR_ev⟩ := ih (2 * m + 1) (by omega) (Or.inr h2m1)
            let left := nc1BFVNode spec ρ fenv a W rem (2 * m)
            let right := nc1BFVNode spec ρ fenv a W rem (2 * m + 1)
            let child := left ++ right
            have hchild_ok : ∀ f ∈ child, f.WellFormed n ∧ f.depth ≤ Dg + 14 * rem ∧
                f.size ≤ 512 ^ rem * Sg := fun f hf => by
              rcases List.mem_append.mp hf with h1 | h2; exact hL_ok f h1; exact hR_ok f h2
            have h512_pos : 1 ≤ 512 ^ rem * Sg := Nat.mul_pos (Nat.pow_pos (by decide)) hSg_pos
            have htap_ok : ∀ (m' j : Nat) (r : Fin 7),
                let ρ' := updateEnv (updateEnv ρ spec.mVar m') spec.jVar j
                let tf := match (List.range (2 * W)).find? (fun d =>
                    satArithOnly (updateEnv ρ' spec.dVar d) (fun U => (fenv U).length) (spec.sel r)) with
                  | none => NC1Formula.const false
                  | some d => child.getD d (.const false)
                tf.WellFormed n ∧ tf.depth ≤ Dg + 14 * rem ∧ tf.size ≤ 512 ^ rem * Sg := by
              intro m' j r; dsimp only
              cases hfind : (List.range (2 * W)).find? _ with
              | none => exact ⟨rfl, Nat.zero_le _, h512_pos⟩
              | some d =>
                  dsimp only
                  by_cases hdlt : d < child.length
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdlt, Option.getD_some]
                    exact hchild_ok _ (List.getElem_mem hdlt)
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
                    exact ⟨rfl, Nat.zero_le _, h512_pos⟩
            refine ⟨fun f hf => ?_, fun x hx => ?_⟩
            · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
              have hjlt : j < W := List.mem_range.mp hj
              have ⟨g0k, g1k, g2k⟩ := hg_ok m j hm hjlt
              have hS_le : Sg ≤ 512 ^ rem * Sg := Nat.le_mul_of_pos_left Sg (Nat.pow_pos (by decide))
              have hspec := nc1BfvGate_spec n (Dg + 14 * rem) (512 ^ rem * Sg) h512_pos
                _ _ _ _ _ _ _ _ _ _ fun u hu => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨g0k.1, by omega, Nat.le_trans g0k.2.2.1 hS_le⟩
                  · exact ⟨g1k.1, by omega, Nat.le_trans g1k.2.2.1 hS_le⟩
                  · exact ⟨g2k.1, by omega, Nat.le_trans g2k.2.2.1 hS_le⟩
                  · exact htap_ok m j 0
                  · exact htap_ok m j 1
                  · exact htap_ok m j 2
                  · exact htap_ok m j 3
                  · exact htap_ok m j 4
                  · exact htap_ok m j 5
                  · exact htap_ok m j 6
              refine ⟨hspec.1, by have hsd := hspec.2.1; omega, ?_⟩
              calc _ ≤ 512 * (512 ^ rem * Sg) := hspec.2.2.1
                _ = 512 ^ (rem + 1) * Sg := by rw [← Nat.mul_assoc, ← Nat.pow_succ']
            · have hpos : 2 * a - m = (2 * a - m - 1) + 1 := by omega
              rw [hpos]; dsimp only [evalBFVNode]; simp only [ham, hmpos, ↓reduceIte, List.map_map]
              have hL_f : left.map (·.eval x) = evalBFVNode spec ρ (σFn x) a W (2 * a - m - 1) (2 * m) := by
                rw [hL_ev x hx]
                exact evalBFVNode_fuel_irrel spec ρ (σFn x) a W _ _ (2 * m) (Nat.le_refl _) (by omega) (by omega)
              have hR_f : right.map (·.eval x) = evalBFVNode spec ρ (σFn x) a W (2 * a - m - 1) (2 * m + 1) := by
                rw [hR_ev x hx]
                exact evalBFVNode_fuel_irrel spec ρ (σFn x) a W _ _ (2 * m + 1) (Nat.le_refl _) (by omega) (by omega)
              have hC_f : child.map (·.eval x) =
                  evalBFVNode spec ρ (σFn x) a W (2 * a - m - 1) (2 * m) ++
                  evalBFVNode spec ρ (σFn x) a W (2 * a - m - 1) (2 * m + 1) := by
                dsimp only [child]; rw [List.map_append, hL_f, hR_f]
              have hL_eq : (fun U => (σFn x U).length) = (fun U => (fenv U).length) :=
                funext fun U => hEnv.len_eq hx U
              apply List.map_congr_left; intro j hj
              have hjlt : j < W := List.mem_range.mp hj
              have ⟨g0k, g1k, g2k⟩ := hg_ok m j hm hjlt
              have hS_le : Sg ≤ 512 ^ rem * Sg := Nat.le_mul_of_pos_left Sg (Nat.pow_pos (by decide))
              have hspec := nc1BfvGate_spec n (Dg + 14 * rem) (512 ^ rem * Sg) h512_pos
                _ _ _ _ _ _ _ _ _ _ fun u hu => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨g0k.1, by omega, Nat.le_trans g0k.2.2.1 hS_le⟩
                  · exact ⟨g1k.1, by omega, Nat.le_trans g1k.2.2.1 hS_le⟩
                  · exact ⟨g2k.1, by omega, Nat.le_trans g2k.2.2.1 hS_le⟩
                  · exact htap_ok m j 0
                  · exact htap_ok m j 1
                  · exact htap_ok m j 2
                  · exact htap_ok m j 3
                  · exact htap_ok m j 4
                  · exact htap_ok m j 5
                  · exact htap_ok m j 6
              dsimp only [Function.comp_apply]
              rw [hspec.2.2.2 x, g0k.2.2.2 x hx, g1k.2.2.2 x hx, g2k.2.2.2 x hx, hL_eq]
              have htap_ev : ∀ r : Fin 7,
                  (match (List.range (2 * W)).find? (fun d =>
                    satArithOnly (updateEnv (updateEnv (updateEnv ρ spec.mVar m) spec.jVar j) spec.dVar d)
                      (fun U => (fenv U).length) (spec.sel r)) with
                  | none => NC1Formula.const false
                  | some d => child.getD d (.const false)).eval x =
                  match (List.range (2 * W)).find? (fun d =>
                    satArithOnly (updateEnv (updateEnv (updateEnv ρ spec.mVar m) spec.jVar j) spec.dVar d)
                      (fun U => (fenv U).length) (spec.sel r)) with
                  | none => false
                  | some d => OracleCircuit.lookup (child.map (·.eval x)) d := fun r => by
                cases (List.range (2 * W)).find? _ with
                | none => rfl
                | some d =>
                    dsimp only [OracleCircuit.lookup]
                    by_cases hdlt : d < child.length
                    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdlt, Option.getD_some,
                        List.getElem?_map, List.getElem?_eq_getElem hdlt, Option.map_some, Option.getD_some]
                    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
                        List.getElem?_eq_none (by simp; omega)]; rfl
              rw [← hC_f, htap_ev 0, htap_ev 1, htap_ev 2, htap_ev 3, htap_ev 4, htap_ev 5, htap_ev 6]; rfl
          · simp only [ham, hmpos, ↓reduceIte]
            refine ⟨fun f hf => ?_, fun x _ => ?_⟩
            · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hf
              exact ⟨rfl, Nat.zero_le _, Nat.le_trans hSg_pos (Nat.le_mul_of_pos_left Sg (Nat.pow_pos (by decide)))⟩
            · have hpos : 2 * a - m = (2 * a - m - 1) + 1 := by omega
              rw [hpos]; dsimp only [evalBFVNode]; simp only [ham, hmpos, ↓reduceIte,
                List.map_replicate]; rfl
  have hflat_len : ∀ (l : List Nat),
      (l.map fun m => nc1BFVNode spec ρ fenv a W H m).flatten.length = l.length * W := by
    intro l; induction l with
    | nil => simp
    | cons m ls ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
          nc1BFVNode_length, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  dsimp only [nc1CompileBFV]
  refine ⟨?_, ?_, fun f hf => ?_, fun x hx => ?_⟩
  · rw [hflat_len, List.length_range]
    dsimp only [BFVSpec.lenTerm, NumTerm.evalLen, a, W]
    have h2 : spec.aTerm.evalLen ρ (fun U => (fenv U).length) +
        spec.aTerm.evalLen ρ (fun U => (fenv U).length) =
        2 * spec.aTerm.evalLen ρ (fun U => (fenv U).length) := by omega
    rw [h2]
  · rw [hflat_len, List.length_range]
    calc 2 * a * W ≤ (n + 2) ^ (eB * (eA + 1)) * (n + 2) ^ (eB * eW) := Nat.mul_le_mul h2a_le hW_le
      _ = (n + 2) ^ (eB * (eA + eW + 1)) := by
          rw [← Nat.pow_add]; congr 1; rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
  · obtain ⟨row, hrow, hfrow⟩ := List.mem_flatten.mp hf
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hrow
    have hmlt : m < 2 * a := List.mem_range.mp hm
    have hcond : m = 0 ∨ a ≤ 2 ^ H * m := by
      by_cases hm0 : m = 0
      · exact Or.inl hm0
      · right
        have hlt := lt_pow_succ_log2 a
        exact Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_mul_of_pos_right _ (by omega))
    obtain ⟨h1, h2, h3⟩ := (hnode H m hmlt hcond).1 f hfrow
    have hlogA : Nat.log2 a ≤ eB * eA * (Nat.log2 (n + 2) + 2) := log2_le_of_le_pow ha_le
    refine ⟨h1, ?_, ?_⟩
    · have hdist : (cG * eM + 14 * eA) * eB * (Nat.log2 (n + 2) + 2) =
          cG * (eB * eM) * (Nat.log2 (n + 2) + 2) + 14 * (eB * eA * (Nat.log2 (n + 2) + 2)) := by
        rw [Nat.add_mul, Nat.add_mul]; congr 1
        · congr 1; rw [Nat.mul_assoc, Nat.mul_comm eM eB]
        · rw [Nat.mul_assoc 14 eA eB, Nat.mul_comm eA eB, Nat.mul_assoc]
      have h14 : 14 * H ≤ 14 * (eB * eA * (Nat.log2 (n + 2) + 2)) + 14 := by
        dsimp only [H]; omega
      dsimp only [Dg] at h2; omega
    · have h512H : 512 ^ H ≤ (n + 2) ^ (eB * (9 * eA + 18)) := by
        have h2p := pow_log2_le_succ a
        have ha1 : a + 1 ≤ (n + 2) ^ (eB * eA + 1) := by
          have hp : 1 ≤ (n + 2) ^ (eB * eA) := Nat.pow_pos (by omega)
          calc a + 1 ≤ 2 * (n + 2) ^ (eB * eA) := by omega
            _ ≤ (n + 2) * (n + 2) ^ (eB * eA) := Nat.mul_le_mul_right _ (by omega)
            _ = (n + 2) ^ (eB * eA + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have h512 : 512 ≤ (n + 2) ^ 9 := Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 9
        have hpow9 : 512 ^ Nat.log2 a ≤ (n + 2) ^ (9 * (eB * eA + 1)) := by
          calc 512 ^ Nat.log2 a = (2 ^ 9) ^ Nat.log2 a := rfl
            _ = (2 ^ Nat.log2 a) ^ 9 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
            _ ≤ (a + 1) ^ 9 := Nat.pow_le_pow_left h2p 9
            _ ≤ ((n + 2) ^ (eB * eA + 1)) ^ 9 := Nat.pow_le_pow_left ha1 9
            _ = (n + 2) ^ (9 * (eB * eA + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
        have hexp : 9 * (eB * eA + 1) + 9 ≤ eB * (9 * eA + 18) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm 9 eB eA]; omega
        calc 512 ^ H = 512 ^ Nat.log2 a * 512 := Nat.pow_succ _ _
          _ ≤ (n + 2) ^ (9 * (eB * eA + 1)) * (n + 2) ^ 9 := Nat.mul_le_mul hpow9 h512
          _ = (n + 2) ^ (9 * (eB * eA + 1) + 9) := (Nat.pow_add _ _ _).symm
          _ ≤ (n + 2) ^ (eB * (9 * eA + 18)) := Nat.pow_le_pow_right (by omega) hexp
      calc f.size ≤ 512 ^ H * Sg := h3
        _ ≤ (n + 2) ^ (eB * (9 * eA + 18)) * Sg := Nat.mul_le_mul_right Sg h512H
        _ = (n + 2) ^ (eB * (eM * kG + 9 * eA + 18)) * S := by
            dsimp only [Sg]
            rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2
            simp only [Nat.mul_add, Nat.mul_assoc]; omega
  · dsimp only [evalBFV]
    rw [hEnv.evalTerm_eq hx ρ spec.aTerm, hEnv.evalTerm_eq hx ρ spec.wTerm,
      List.map_flatten, List.map_map]
    congr 1
    apply List.map_congr_left; intro m hm
    have hmlt : m < 2 * a := List.mem_range.mp hm
    have hcond : m = 0 ∨ a ≤ 2 ^ H * m := by
      by_cases hm0 : m = 0
      · exact Or.inl hm0
      · right; exact Nat.le_trans (Nat.le_of_lt (lt_pow_succ_log2 a)) (Nat.le_mul_of_pos_right _ (by omega))
    exact (hnode H m hmlt hcond).2 x hx

/-- Compiles any `SOWit .vnc1` witness DAG into a list of `O(log n)`-depth polynomial-size
`NC1Formula` trees matching `w.eval ρ σ`. -/
def nc1CompileSOWit (ρ : Nat → Nat) (fenv : Nat → List NC1Formula) :
    SOWit .vnc1 → List NC1Formula
  | .constFalse t =>
      List.replicate (t.evalLen ρ (fun U => (fenv U).length)) (.const false)
  | .strVarClamp Z t =>
      let L := t.evalLen ρ (fun U => (fenv U).length)
      (fenv Z).take L ++ List.replicate (L - (fenv Z).length) (.const false)
  | .strDef F =>
      let L := F.lenTerm.evalLen ρ (fun U => (fenv U).length)
      (List.range L).map fun i => nc1CompileForm (updateEnv ρ F.bitVar i) fenv F.bitForm
  | .ite cond t w₁ w₂ =>
      let L := t.evalLen ρ (fun U => (fenv U).length)
      let fc := nc1CompileForm ρ fenv cond
      let o₁ := nc1CompileSOWit ρ fenv w₁
      let o₂ := nc1CompileSOWit ρ fenv w₂
      (List.range L).map fun i => nc1Ite fc (o₁.getD i (.const false)) (o₂.getD i (.const false))
  | .iteSat Y cand φ t w₁ w₂ =>
      let L := t.evalLen ρ (fun U => (fenv U).length)
      let oC := nc1CompileSOWit ρ fenv cand
      let fc := nc1CompileForm ρ (updateEnv fenv Y oC) φ
      let o₁ := nc1CompileSOWit ρ fenv w₁
      let o₂ := nc1CompileSOWit ρ fenv w₂
      (List.range L).map fun i => nc1Ite fc (o₁.getD i (.const false)) (o₂.getD i (.const false))
  | .letStr Z t _ g body =>
      let L := t.evalLen ρ (fun U => (fenv U).length)
      let og := nc1CompileSOWit ρ fenv g
      let ob := nc1CompileSOWit ρ (updateEnv fenv Z og) body
      ob.take L ++ List.replicate (L - ob.length) (.const false)
  | .bfv _ spec => nc1CompileBFV spec ρ fenv
  | .numOnes hT _ _ _ => by cases hT
  | .iterHead hT _ _ _ _ _ _ _ _ => by cases hT
  | .iterTail hT _ _ _ _ _ _ _ _ _ _ _ => by cases hT

private theorem nc1CompileSOWit_spec (w : SOWit .vnc1) :
    ∃ (cW dW lW kW : Nat), ∀ (n eB D S : Nat) (_he : 1 ≤ eB) (_hS : 1 ≤ S)
      (ρ : Nat → Nat) (fenv : Nat → List NC1Formula) (σFn : Word → Nat → Word),
      (∀ y, ρ y ≤ (n + 2) ^ eB) → (∀ U, (fenv U).length ≤ (n + 2) ^ eB) →
      NC1EnvOk n D S fenv σFn →
      let outs := nc1CompileSOWit ρ fenv w
      outs.length = w.lenTerm.evalLen ρ (fun U => (fenv U).length) ∧
      outs.length ≤ (n + 2) ^ (eB * lW) ∧
      (∀ f ∈ outs, f.WellFormed n ∧
        f.depth ≤ D + cW * eB * (Nat.log2 (n + 2) + 2) + dW ∧
        f.size ≤ (n + 2) ^ (eB * kW) * S) ∧
      ∀ x : Word, x.length = n → outs.map (·.eval x) = w.eval ρ (σFn x) := by
  induction w with
  | constFalse t =>
      refine ⟨0, 0, t.polyExp, 0, fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      dsimp only [nc1CompileSOWit, SOWit.lenTerm]
      refine ⟨List.length_replicate,
        by rw [List.length_replicate, Nat.pow_mul]; exact numTerm_evalLen_le_pow t _ hB2 ρ _ hρ hL,
        fun f hf => by
          obtain ⟨_, rfl⟩ := List.mem_replicate.mp hf
          exact ⟨rfl, Nat.zero_le _, by simp [NC1Formula.size]; exact hS⟩,
        fun x hx => by dsimp only [SOWit.eval]; rw [hEnv.evalTerm_eq hx ρ t, List.map_replicate]; rfl⟩
  | strVarClamp Z t =>
      refine ⟨0, 0, t.polyExp, 0, fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      dsimp only [nc1CompileSOWit, SOWit.lenTerm]
      have hlen : ((fenv Z).take (t.evalLen ρ fun U => (fenv U).length) ++
          List.replicate ((t.evalLen ρ fun U => (fenv U).length) - (fenv Z).length) (NC1Formula.const false)).length =
          t.evalLen ρ (fun U => (fenv U).length) := by
        rw [List.length_append, List.length_take, List.length_replicate]; omega
      refine ⟨hlen,
        by rw [hlen, Nat.pow_mul]; exact numTerm_evalLen_le_pow t _ hB2 ρ _ hρ hL,
        fun f hf => ?_, fun x hx => ?_⟩
      · rcases List.mem_append.mp hf with h1 | h2
        · have ⟨r1, r2, r3⟩ := hEnv.1 Z f (List.mem_of_mem_take h1)
          exact ⟨r1, by omega, by simp; exact r3⟩
        · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h2
          exact ⟨rfl, Nat.zero_le _, by simp [NC1Formula.size]; exact hS⟩
      · dsimp only [SOWit.eval, padToLen]
        rw [hEnv.evalTerm_eq hx ρ t, List.map_append, List.map_take, List.map_replicate,
          hEnv.2 x hx Z, hEnv.len_eq hx Z]; rfl
  | strDef F =>
      obtain ⟨cF, dF, kF, hF⟩ := nc1CompileForm_spec F.bitForm
      let eL := F.lenTerm.polyExp
      refine ⟨cF * eL, dF, eL, eL * kF, fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      let L := F.lenTerm.evalLen ρ (fun U => (fenv U).length)
      have hL_le : L ≤ (n + 2) ^ (eB * eL) := by
        rw [Nat.pow_mul]; exact numTerm_evalLen_le_pow F.lenTerm _ hB2 ρ _ hρ hL
      have heBL : 1 ≤ eB * eL := Nat.mul_pos he F.lenTerm.polyExp_pos
      have hBBL : (n + 2) ^ eB ≤ (n + 2) ^ (eB * eL) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right eB F.lenTerm.polyExp_pos)
      dsimp only [nc1CompileSOWit, SOWit.lenTerm]
      refine ⟨by simp, by simp; exact hL_le, fun f hf => ?_, fun x hx => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
        have hilt : i < L := List.mem_range.mp hi
        have hρ' : ∀ y, updateEnv ρ F.bitVar i y ≤ (n + 2) ^ (eB * eL) := fun y => by
          by_cases hy : y = F.bitVar
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBBL
        obtain ⟨r1, r2, r3, _⟩ := hF n (eB * eL) D S heBL hS _ fenv σFn hρ'
          (fun U => Nat.le_trans (hL U) hBBL) hEnv
        have hc : cF * (eB * eL) = cF * eL * eB := by rw [Nat.mul_assoc, Nat.mul_comm eB eL, ← Nat.mul_assoc]
        have hk : eB * eL * kF = eB * (eL * kF) := Nat.mul_assoc _ _ _
        exact ⟨r1, by rw [hc] at r2; exact r2, by rw [hk] at r3; exact r3⟩
      · dsimp only [SOWit.eval, SigmaB0StrDef.eval]
        rw [hEnv.evalTerm_eq hx ρ F.lenTerm, List.map_map]
        apply List.map_congr_left; intro i hi
        have hilt : i < L := List.mem_range.mp hi
        have hρ' : ∀ y, updateEnv ρ F.bitVar i y ≤ (n + 2) ^ (eB * eL) := fun y => by
          by_cases hy : y = F.bitVar
          · subst hy; rw [updateEnv_same]; omega
          · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBBL
        exact (hF n (eB * eL) D S heBL hS _ fenv σFn hρ'
          (fun U => Nat.le_trans (hL U) hBBL) hEnv).2.2.2 x hx
  | ite cond t w₁ w₂ ih₁ ih₂ =>
      obtain ⟨cc, dc, kc, hc⟩ := nc1CompileForm_spec cond
      obtain ⟨c₁, d₁, _, k₁, h₁⟩ := ih₁
      obtain ⟨c₂, d₂, _, k₂, h₂⟩ := ih₂
      let cM := max cc (max c₁ c₂)
      let dM := max dc (max d₁ d₂)
      let kM := max kc (max k₁ k₂)
      refine ⟨cM, dM + 2, t.polyExp, kM + 3, fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      obtain ⟨hwfc, hdc, hszc, hevc⟩ := hc n eB D S he hS ρ fenv σFn hρ hL hEnv
      obtain ⟨_, _, ho₁, hev₁⟩ := h₁ n eB D S he hS ρ fenv σFn hρ hL hEnv
      obtain ⟨_, _, ho₂, hev₂⟩ := h₂ n eB D S he hS ρ fenv σFn hρ hL hEnv
      let L := t.evalLen ρ (fun U => (fenv U).length)
      let DM := D + cM * eB * (Nat.log2 (n + 2) + 2) + dM
      let SM := (n + 2) ^ (eB * kM) * S
      have hSM_pos : 1 ≤ SM := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have hfc_ok : (nc1CompileForm ρ fenv cond).WellFormed n ∧
          (nc1CompileForm ρ fenv cond).depth ≤ DM ∧ (nc1CompileForm ρ fenv cond).size ≤ SM :=
        ⟨hwfc,
         by have := Nat.mul_le_mul_right (Nat.log2 (n + 2) + 2)
              (Nat.mul_le_mul_right eB (show cc ≤ cM by dsimp only [cM]; omega))
            dsimp only [DM, dM]; omega,
         Nat.le_trans hszc (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
           (Nat.mul_le_mul_left eB (show kc ≤ kM by dsimp only [kM]; omega))))⟩
      have hget_ok : ∀ (o : List NC1Formula) (c' d' k' : Nat), c' ≤ cM → d' ≤ dM → k' ≤ kM →
          (∀ f ∈ o, f.WellFormed n ∧ f.depth ≤ D + c' * eB * (Nat.log2 (n + 2) + 2) + d' ∧
            f.size ≤ (n + 2) ^ (eB * k') * S) →
          ∀ i, (o.getD i (.const false)).WellFormed n ∧ (o.getD i (.const false)).depth ≤ DM ∧
            (o.getD i (.const false)).size ≤ SM := fun o c' d' k' hcm hdm hkm ho i => by
        by_cases hlt : i < o.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          have ⟨r1, r2, r3⟩ := ho _ (List.getElem_mem hlt)
          have hcm' := Nat.mul_le_mul_right (Nat.log2 (n + 2) + 2) (Nat.mul_le_mul_right eB hcm)
          exact ⟨r1, by dsimp only [DM]; omega,
            Nat.le_trans r3 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB hkm)))⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          exact ⟨rfl, Nat.zero_le _, hSM_pos⟩
      dsimp only [nc1CompileSOWit, SOWit.lenTerm]
      refine ⟨by simp,
        by simp; rw [Nat.pow_mul]; exact numTerm_evalLen_le_pow t _ hB2 ρ _ hρ hL,
        fun f hf => ?_, fun x hx => ?_⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
        have hi := nc1Ite_spec n DM SM hfc_ok
          (hget_ok _ c₁ d₁ k₁ (by dsimp only [cM]; omega) (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₁ i)
          (hget_ok _ c₂ d₂ k₂ (by dsimp only [cM]; omega) (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₂ i)
        have h8 : 8 ≤ (n + 2) ^ (eB * 3) := by
          rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hB2 3
        refine ⟨hi.1, by have hhi := hi.2.1; dsimp only [DM] at hhi; omega, ?_⟩
        calc _ ≤ 4 * SM + 4 := hi.2.2.1
          _ ≤ 8 * SM := by omega
          _ ≤ (n + 2) ^ (eB * 3) * SM := Nat.mul_le_mul_right SM h8
          _ = (n + 2) ^ (eB * (kM + 3)) * S := by
              dsimp only [SM]; rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; rw [Nat.mul_add, Nat.add_comm]
      · dsimp only [SOWit.eval]
        rw [hEnv.evalTerm_eq hx ρ t]
        apply List.ext_getElem (by simp)
        intro i h1 h2
        have hilt : i < L := by simp at h1; exact h1
        let l2 := padToLen (if satSigmaB0 ρ (σFn x) cond then w₁.eval ρ (σFn x) else w₂.eval ρ (σFn x)) L
        have hR : l2[i]'h2 = OracleCircuit.lookup l2 i := by
          dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem h2, Option.getD_some]
        change _ = l2[i]'h2
        rw [hR, padToLen_lookup _ hilt]
        simp only [List.getElem_map, List.getElem_range]
        have hget_ev : ∀ o : List NC1Formula, (o.getD i (.const false)).eval x =
            OracleCircuit.lookup (o.map (·.eval x)) i := fun o => by
          by_cases hlt : i < o.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            dsimp only [OracleCircuit.lookup]
            rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
            dsimp only [NC1Formula.eval, OracleCircuit.lookup]
            rw [List.getElem?_eq_none (by simp; omega)]; rfl
        have hite := (nc1Ite_spec n DM SM hfc_ok
          (hget_ok _ c₁ d₁ k₁ (by dsimp only [cM]; omega)
            (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₁ i)
          (hget_ok _ c₂ d₂ k₂ (by dsimp only [cM]; omega)
            (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₂ i)).2.2.2 x
        rw [hite, hevc x hx, hget_ev, hget_ev, hev₁ x hx, hev₂ x hx]
        cases satSigmaB0 ρ (σFn x) cond <;> rfl
  | iteSat Y cand φ t w₁ w₂ ihC ih₁ ih₂ =>
      obtain ⟨cC, dC, lC, kC, hC⟩ := ihC
      obtain ⟨cφ, dφ, kφ, hφ⟩ := nc1CompileForm_spec φ
      obtain ⟨c₁, d₁, _, k₁, h₁⟩ := ih₁
      obtain ⟨c₂, d₂, _, k₂, h₂⟩ := ih₂
      let eC := max 1 lC
      let cM := max (cC + cφ * eC) (max c₁ c₂)
      let dM := max (dC + dφ) (max d₁ d₂)
      let kM := max (eC * kφ + kC) (max k₁ k₂)
      refine ⟨cM, dM + 2, t.polyExp, kM + 3, fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      obtain ⟨_, hlC_le, hoC, hevC⟩ := hC n eB D S he hS ρ fenv σFn hρ hL hEnv
      set oC := nc1CompileSOWit ρ fenv cand
      have heC_pos : 1 ≤ eC := Nat.le_max_left 1 lC
      have heBC : 1 ≤ eB * eC := Nat.mul_pos he heC_pos
      have hBBC : (n + 2) ^ eB ≤ (n + 2) ^ (eB * eC) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right eB heC_pos)
      let DC := D + cC * eB * (Nat.log2 (n + 2) + 2) + dC
      let SC := (n + 2) ^ (eB * kC) * S
      have hSC_pos : 1 ≤ SC := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have hEnvC : NC1EnvOk n DC SC (updateEnv fenv Y oC)
          (fun x => updateEnv (σFn x) Y (cand.eval ρ (σFn x))) := by
        refine ⟨fun U f hf => ?_, fun x hx U => ?_⟩
        · by_cases hUY : U = Y
          · subst hUY; rw [updateEnv_same] at hf; exact hoC f hf
          · rw [updateEnv_ne _ _ hUY] at hf
            have ⟨r1, r2, r3⟩ := hEnv.1 U f hf
            exact ⟨r1, by dsimp only [DC]; omega,
              Nat.le_trans r3 (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))⟩
        · by_cases hUY : U = Y
          · subst hUY; dsimp only; rw [updateEnv_same, updateEnv_same]; exact hevC x hx
          · dsimp only; rw [updateEnv_ne _ _ hUY, updateEnv_ne _ _ hUY]; exact hEnv.2 x hx U
      have hLC : ∀ U, (updateEnv fenv Y oC U).length ≤ (n + 2) ^ (eB * eC) := fun U => by
        by_cases hUY : U = Y
        · subst hUY; rw [updateEnv_same]
          exact Nat.le_trans hlC_le (Nat.pow_le_pow_right (by omega)
            (Nat.mul_le_mul_left eB (Nat.le_max_right 1 lC)))
        · rw [updateEnv_ne _ _ hUY]; exact Nat.le_trans (hL U) hBBC
      obtain ⟨hwfc, hdc, hszc, hevc⟩ := hφ n (eB * eC) DC SC heBC hSC_pos ρ
        (updateEnv fenv Y oC) _ (fun y => Nat.le_trans (hρ y) hBBC) hLC hEnvC
      obtain ⟨_, _, ho₁, hev₁⟩ := h₁ n eB D S he hS ρ fenv σFn hρ hL hEnv
      obtain ⟨_, _, ho₂, hev₂⟩ := h₂ n eB D S he hS ρ fenv σFn hρ hL hEnv
      let L := t.evalLen ρ (fun U => (fenv U).length)
      let DM := D + cM * eB * (Nat.log2 (n + 2) + 2) + dM
      let SM := (n + 2) ^ (eB * kM) * S
      have hSM_pos : 1 ≤ SM := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have hfc_ok : (nc1CompileForm ρ (updateEnv fenv Y oC) φ).WellFormed n ∧
          (nc1CompileForm ρ (updateEnv fenv Y oC) φ).depth ≤ DM ∧
          (nc1CompileForm ρ (updateEnv fenv Y oC) φ).size ≤ SM := by
        refine ⟨hwfc, ?_, ?_⟩
        · have hdist : (cC + cφ * eC) * eB * (Nat.log2 (n + 2) + 2) =
              cC * eB * (Nat.log2 (n + 2) + 2) + cφ * (eB * eC) * (Nat.log2 (n + 2) + 2) := by
            rw [Nat.add_mul, Nat.add_mul]; congr 1; congr 1; rw [Nat.mul_assoc, Nat.mul_comm eC eB]
          have hcm := Nat.mul_le_mul_right (Nat.log2 (n + 2) + 2)
            (Nat.mul_le_mul_right eB (show cC + cφ * eC ≤ cM by dsimp only [cM]; omega))
          dsimp only [DC, DM, dM] at hdc ⊢; omega
        · calc _ ≤ (n + 2) ^ (eB * eC * kφ) * SC := hszc
            _ = (n + 2) ^ (eB * (eC * kφ + kC)) * S := by
                dsimp only [SC]; rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2
                rw [Nat.mul_add, Nat.mul_assoc]
            _ ≤ SM := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
                (Nat.mul_le_mul_left eB (show eC * kφ + kC ≤ kM by dsimp only [kM]; omega)))
      have hget_ok : ∀ (o : List NC1Formula) (c' d' k' : Nat), c' ≤ cM → d' ≤ dM → k' ≤ kM →
          (∀ f ∈ o, f.WellFormed n ∧ f.depth ≤ D + c' * eB * (Nat.log2 (n + 2) + 2) + d' ∧
            f.size ≤ (n + 2) ^ (eB * k') * S) →
          ∀ i, (o.getD i (.const false)).WellFormed n ∧ (o.getD i (.const false)).depth ≤ DM ∧
            (o.getD i (.const false)).size ≤ SM := fun o c' d' k' hcm hdm hkm ho i => by
        by_cases hlt : i < o.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          have ⟨r1, r2, r3⟩ := ho _ (List.getElem_mem hlt)
          have hcm' := Nat.mul_le_mul_right (Nat.log2 (n + 2) + 2) (Nat.mul_le_mul_right eB hcm)
          exact ⟨r1, by dsimp only [DM]; omega,
            Nat.le_trans r3 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left eB hkm)))⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
          exact ⟨rfl, Nat.zero_le _, hSM_pos⟩
      dsimp only [nc1CompileSOWit, SOWit.lenTerm]
      refine ⟨by simp,
        by simp; rw [Nat.pow_mul]; exact numTerm_evalLen_le_pow t _ hB2 ρ _ hρ hL,
        fun f hf => ?_, fun x hx => ?_⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
        have hi := nc1Ite_spec n DM SM hfc_ok
          (hget_ok _ c₁ d₁ k₁ (by dsimp only [cM]; omega) (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₁ i)
          (hget_ok _ c₂ d₂ k₂ (by dsimp only [cM]; omega) (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₂ i)
        have h8 : 8 ≤ (n + 2) ^ (eB * 3) := by
          rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hB2 3
        refine ⟨hi.1, by have hhi := hi.2.1; dsimp only [DM] at hhi; omega, ?_⟩
        calc _ ≤ 4 * SM + 4 := hi.2.2.1
          _ ≤ 8 * SM := by omega
          _ ≤ (n + 2) ^ (eB * 3) * SM := Nat.mul_le_mul_right SM h8
          _ = (n + 2) ^ (eB * (kM + 3)) * S := by
              dsimp only [SM]; rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; rw [Nat.mul_add, Nat.add_comm]
      · dsimp only [SOWit.eval]
        rw [hEnv.evalTerm_eq hx ρ t]
        apply List.ext_getElem (by simp)
        intro i h1 h2
        have hilt : i < L := by simp at h1; exact h1
        let l2 := padToLen
          (if satSigmaB0 ρ (updateEnv (σFn x) Y (cand.eval ρ (σFn x))) φ
           then w₁.eval ρ (σFn x) else w₂.eval ρ (σFn x)) L
        have hR : l2[i]'h2 = OracleCircuit.lookup l2 i := by
          dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem h2, Option.getD_some]
        change _ = l2[i]'h2
        rw [hR, padToLen_lookup _ hilt]
        simp only [List.getElem_map, List.getElem_range]
        have hget_ev : ∀ o : List NC1Formula, (o.getD i (.const false)).eval x =
            OracleCircuit.lookup (o.map (·.eval x)) i := fun o => by
          by_cases hlt : i < o.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            dsimp only [OracleCircuit.lookup]
            rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
            dsimp only [NC1Formula.eval, OracleCircuit.lookup]
            rw [List.getElem?_eq_none (by simp; omega)]; rfl
        have hite := (nc1Ite_spec n DM SM hfc_ok
          (hget_ok _ c₁ d₁ k₁ (by dsimp only [cM]; omega)
            (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₁ i)
          (hget_ok _ c₂ d₂ k₂ (by dsimp only [cM]; omega)
            (by dsimp only [dM]; omega) (by dsimp only [kM]; omega) ho₂ i)).2.2.2 x
        rw [hite, hevc x hx, hget_ev, hget_ev, hev₁ x hx, hev₂ x hx]
        cases satSigmaB0 ρ (updateEnv (σFn x) Y (cand.eval ρ (σFn x))) φ <;> rfl
  | letStr Z t _ g body ihg ihb =>
      obtain ⟨cg, dg, lg, kg, hg⟩ := ihg
      obtain ⟨cb, db, _, kb, hb⟩ := ihb
      let eg := max 1 lg
      refine ⟨cg + cb * eg, dg + db, t.polyExp, eg * kb + kg,
        fun n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      have hB2 : 2 ≤ (n + 2) ^ eB := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
      obtain ⟨_, hlg_le, hog, hevg⟩ := hg n eB D S he hS ρ fenv σFn hρ hL hEnv
      set og := nc1CompileSOWit ρ fenv g
      have heg_pos : 1 ≤ eg := Nat.le_max_left 1 lg
      have heBg : 1 ≤ eB * eg := Nat.mul_pos he heg_pos
      have hBBg : (n + 2) ^ eB ≤ (n + 2) ^ (eB * eg) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right eB heg_pos)
      let Dg := D + cg * eB * (Nat.log2 (n + 2) + 2) + dg
      let Sg := (n + 2) ^ (eB * kg) * S
      have hSg_pos : 1 ≤ Sg := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have hEnvg : NC1EnvOk n Dg Sg (updateEnv fenv Z og)
          (fun x => updateEnv (σFn x) Z (g.eval ρ (σFn x))) := by
        refine ⟨fun U f hf => ?_, fun x hx U => ?_⟩
        · by_cases hUZ : U = Z
          · subst hUZ; rw [updateEnv_same] at hf; exact hog f hf
          · rw [updateEnv_ne _ _ hUZ] at hf
            have ⟨r1, r2, r3⟩ := hEnv.1 U f hf
            exact ⟨r1, by dsimp only [Dg]; omega,
              Nat.le_trans r3 (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))⟩
        · by_cases hUZ : U = Z
          · subst hUZ; dsimp only; rw [updateEnv_same, updateEnv_same]; exact hevg x hx
          · dsimp only; rw [updateEnv_ne _ _ hUZ, updateEnv_ne _ _ hUZ]; exact hEnv.2 x hx U
      have hLg : ∀ U, (updateEnv fenv Z og U).length ≤ (n + 2) ^ (eB * eg) := fun U => by
        by_cases hUZ : U = Z
        · subst hUZ; rw [updateEnv_same]
          exact Nat.le_trans hlg_le (Nat.pow_le_pow_right (by omega)
            (Nat.mul_le_mul_left eB (Nat.le_max_right 1 lg)))
        · rw [updateEnv_ne _ _ hUZ]; exact Nat.le_trans (hL U) hBBg
      obtain ⟨_, _, hob, hevb⟩ := hb n (eB * eg) Dg Sg heBg hSg_pos ρ
        (updateEnv fenv Z og) _ (fun y => Nat.le_trans (hρ y) hBBg) hLg hEnvg
      set ob := nc1CompileSOWit ρ (updateEnv fenv Z og) body
      dsimp only [nc1CompileSOWit, SOWit.lenTerm]
      have hlen : (ob.take (t.evalLen ρ fun U => (fenv U).length) ++
          List.replicate ((t.evalLen ρ fun U => (fenv U).length) - ob.length) (NC1Formula.const false)).length =
          t.evalLen ρ (fun U => (fenv U).length) := by
        rw [List.length_append, List.length_take, List.length_replicate]; omega
      refine ⟨hlen,
        by rw [hlen, Nat.pow_mul]; exact numTerm_evalLen_le_pow t _ hB2 ρ _ hρ hL,
        fun f hf => ?_, fun x hx => ?_⟩
      · rcases List.mem_append.mp hf with h1 | h2
        · have ⟨r1, r2, r3⟩ := hob f (List.mem_of_mem_take h1)
          have hdist : (cg + cb * eg) * eB * (Nat.log2 (n + 2) + 2) =
              cg * eB * (Nat.log2 (n + 2) + 2) + cb * (eB * eg) * (Nat.log2 (n + 2) + 2) := by
            rw [Nat.add_mul, Nat.add_mul]; congr 1; congr 1; rw [Nat.mul_assoc, Nat.mul_comm eg eB]
          refine ⟨r1, by dsimp only [Dg] at r2; omega, ?_⟩
          calc f.size ≤ (n + 2) ^ (eB * eg * kb) * Sg := r3
            _ = (n + 2) ^ (eB * (eg * kb + kg)) * S := by
                dsimp only [Sg]; rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2
                rw [Nat.mul_add, Nat.mul_assoc]
        · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h2
          exact ⟨rfl, Nat.zero_le _, Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)⟩
      · dsimp only [SOWit.eval, padToLen]
        rw [hEnv.evalTerm_eq hx ρ t, List.map_append, List.map_take, List.map_replicate,
          hevb x hx, show (body.eval ρ (updateEnv (σFn x) Z (g.eval ρ (σFn x)))).length = ob.length by
            rw [← hevb x hx, List.length_map]]; rfl
  | bfv _ spec => exact nc1CompileBFV_spec spec
  | numOnes hT _ _ _ => cases hT
  | iterHead hT _ _ _ _ _ _ _ _ => cases hT
  | iterTail hT _ _ _ _ _ _ _ _ _ _ _ => cases hT

/-- **Cook–Nguyen (`2010`) `VNC¹` `Σ^B_1` Witnessing in `NC¹` (`[propext, Quot.sound]`):**
Every `VNC¹`-provable `∃Y` of closed length `lenTerm(|X₀|)` satisfying `φ(X₀, Y)` is witnessed
by an `O(log n)`-depth, polynomial-size `NC1Formula` family (`NC1Witnessable`). -/
theorem vnc1_sigmaB1_witnessing_in_nc1 (lenTerm : NumTerm) (φ : SigmaB0Form)
    (π : VNC1Proof [] [] [.bExStr 1 lenTerm φ]) :
    ∃ G : Word → Word,
      NC1Witnessable G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
      ∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true := by
  let r := extractSOWitness π
  let w := r.1.1
  obtain ⟨cW, dW, _, kW, hW⟩ := nc1CompileSOWit_spec w.1
  refine ⟨fun x => w.1.eval (fun _ => 0) (singleStr x), ⟨fun x => ?_, cW, 2 * cW + dW, 1, kW,
    fun n i =>
      let fenv0 : Nat → List NC1Formula := fun U => if U = 0 then (List.range n).map .input else []
      (nc1CompileSOWit (fun _ => 0) fenv0 w.1).getD i (.const false),
    fun n i hi => ?_⟩, fun x => ?_⟩
  · rw [SOWit.eval_length, w.2]; dsimp only [NumTerm.eval]; rw [singleStr_len]
  · let fenv0 : Nat → List NC1Formula := fun U => if U = 0 then (List.range n).map .input else []
    have hEnv0 : NC1EnvOk n 0 1 fenv0 singleStr := by
      refine ⟨fun U f hf => ?_, fun x hx U => ?_⟩
      · dsimp only [fenv0] at hf
        split_ifs at hf with hU
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
          exact ⟨decide_eq_true (List.mem_range.mp hj), Nat.le_refl 0, Nat.le_refl 1⟩
        · cases hf
      · dsimp only [fenv0, singleStr]
        split_ifs with hU
        · rw [List.map_map]
          apply List.ext_getElem (by simp [hx])
          intro j hj1 hj2
          simp only [List.getElem_map, List.getElem_range, Function.comp_apply, NC1Formula.eval,
            OracleCircuit.lookup, List.getElem?_eq_getElem hj2, Option.getD_some]
        · rfl
    have hL0 : ∀ U, (fenv0 U).length ≤ (n + 2) ^ 1 := fun U => by
      dsimp only [fenv0]; split_ifs <;> simp
    obtain ⟨hlenR, _, hoR, hevR⟩ :=
      hW n 1 0 1 (Nat.le_refl 1) (Nat.le_refl 1) (fun _ => 0) fenv0 singleStr
        (fun _ => Nat.zero_le _) hL0 hEnv0
    set outs := nc1CompileSOWit (fun _ => 0) fenv0 w.1
    have hlen_eq : outs.length = lenTerm.evalLen (fun _ => 0) (singleLen n) := by
      rw [hlenR, w.2]
      have hfun : (fun U => (fenv0 U).length) = singleLen n := by
        funext U; dsimp only [fenv0, singleLen]; split_ifs <;> simp
      rw [hfun]
    have hi_o : i < outs.length := by dsimp only at hi; omega
    have hmem : outs.getD i (.const false) ∈ outs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_o, Option.getD_some]
      exact List.getElem_mem _
    obtain ⟨r1, r2, r3⟩ := hoR _ hmem
    refine ⟨r1, ?_, ?_, fun x hx => ?_⟩
    · dsimp only [outs, fenv0] at r2 ⊢
      simp only [Nat.zero_add, Nat.mul_one, Nat.mul_add] at r2
      rw [Nat.mul_comm cW 2] at r2; omega
    · simp only [Nat.one_mul, Nat.mul_one] at r3 ⊢; exact r3
    · dsimp only; rw [← hevR x hx]
      dsimp only [OracleCircuit.lookup]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_o, Option.getD_some,
        List.getElem?_map, List.getElem?_eq_getElem hi_o, Option.map_some, Option.getD_some]
  · rcases r.2 (fun _ => 0) (singleStr x) (fun _ h => by cases h) (fun _ h => by cases h) with h1 | h2
    · exact h1
    · exact False.elim h2

/-! ## Section 2: `V¹` `Σ^B_1` Witnessing in Clocked `BinaryMachine` `FP` (`V¹ → FP`) -/

private theorem core_toUnary {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => List.replicate (f u).length true) :=
  (core_unaryLenMul hf (core_const [true])).of_eq fun u => by simp

private theorem core_headBool {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [(f u).headD false]) :=
  (core_ite (core_comp core_headBit hf) (core_const [true]) (core_const [false])).of_eq fun u => by
    cases f u with
    | nil => rfl
    | cons b _ => cases b <;> rfl

private theorem core_notBool {p : Word → Bool} (hp : CorePolyTimeFn (fun u => [p u])) :
    CorePolyTimeFn (fun u => [!p u]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun u => by cases p u <;> rfl

private theorem core_andBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun u => [p u])) (hq : CorePolyTimeFn (fun u => [q u])) :
    CorePolyTimeFn (fun u => [p u && q u]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun u => by cases p u <;> rfl

private theorem core_orBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun u => [p u])) (hq : CorePolyTimeFn (fun u => [q u])) :
    CorePolyTimeFn (fun u => [p u || q u]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun u => by cases p u <;> rfl

private theorem core_drop {wFn kFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hk : CorePolyTimeFn kFn) :
    CorePolyTimeFn (fun u => (wFn u).drop (kFn u).length) := by
  rcases hw with ⟨ww⟩
  let step : Bool → Word → Word → Word := fun _ acc _ => acc.tail
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_tailW_of (core_fst_of core_snd)
  have hloop := core_loopBits_bounded hk ⟨ww⟩ hstep
    (fun u acc => acc.length ≤ (wFn u).length) ww.coeff ww.deg
    (fun _ => Nat.le_refl _)
    (fun u _ acc hle => by
      refine ⟨Nat.le_trans hle (ww.len_le u), ?_⟩
      dsimp only [step]
      cases acc with
      | nil => exact Nat.zero_le _
      | cons _ tl => simp only [List.tail_cons]; simp only [List.length_cons] at hle; omega)
  have hfold : ∀ (ks w u : Word), ks.foldl (fun a b => step b a u) w = w.drop ks.length := by
    intro ks
    induction ks with
    | nil => intros; rfl
    | cons _ ks ih =>
        intro w u
        rw [List.foldl_cons, ih _ u, List.length_cons]
        cases w with
        | nil => simp [step]
        | cons _ tl => simp [step]
  exact hloop.of_eq fun u => hfold (kFn u) (wFn u) u

private theorem core_padToLen {wFn kFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hk : CorePolyTimeFn kFn) :
    CorePolyTimeFn (fun u => padToLen (wFn u) (kFn u).length) := by
  rcases hw with ⟨ww⟩
  rcases hk with ⟨wk⟩
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let remK := fstWord (fstWord acc)
    let remW := sndWord (fstWord acc)
    let out := sndWord acc
    if remK.isEmpty then acc
    else pairWord (pairWord remK.tail remW.tail) (remW.headD false :: out)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hremK := core_fst_of (core_fst_of hacc)
  have hremW := core_snd_of (core_fst_of hacc)
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hremK) hacc
      (core_pair (core_pair (core_tailW_of hremK) (core_tailW_of hremW))
        (core_iteBool (core_headBool hremW) (core_consBit_of hout true)
          (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (fstWord (sndWord p))) with
      | nil => rfl
      | cons _ _ =>
          cases sndWord (fstWord (fstWord (sndWord p))) with
          | nil => rfl
          | cons b _ => cases b <;> rfl
  let D := max ww.deg wk.deg
  let C := 2 * ww.coeff + 5 * wk.coeff + 8
  have hloop := core_loopBits_bounded ⟨wk⟩
    (core_pair (core_pair ⟨wk⟩ ⟨ww⟩) (core_const [])) hstep
    (fun u acc => ∃ remK remW out, acc = pairWord (pairWord remK remW) out ∧
      remK.length + out.length = (kFn u).length ∧ remW.length ≤ (wFn u).length)
    C D
    (fun u => ⟨kFn u, wFn u, [], rfl, Nat.add_zero _, Nat.le_refl _⟩)
    (fun u _ acc ⟨remK, remW, out, heq, hsum, hwl⟩ => by
      subst heq
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have hw_le : (wFn u).length ≤ ww.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (ww.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.le_max_left _ _)))
      have hk_le : (kFn u).length ≤ wk.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (wk.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.le_max_right _ _)))
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hn
      refine ⟨by
        rw [pairWord_length, pairWord_length]
        dsimp only [C]
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
        omega, ?_⟩
      cases remK with
      | nil => exact ⟨[], remW, out, by simp [step], hsum, hwl⟩
      | cons _ rks =>
          exact ⟨rks, remW.tail, remW.headD false :: out, by simp [step],
            by simp only [List.length_cons] at hsum ⊢; omega,
            by cases remW with
               | nil => exact Nat.zero_le _
               | cons _ rws => simp only [List.tail_cons]; simp only [List.length_cons] at hwl; omega⟩)
  have hfold : ∀ (ks remK remW out u : Word), remK.length = ks.length →
      sndWord (ks.foldl (fun a b => step b a u) (pairWord (pairWord remK remW) out)) =
        (padToLen remW ks.length).reverse ++ out := by
    intro ks
    induction ks with
    | nil =>
        intro remK remW out _ _
        simp [padToLen]
    | cons b₀ ks ih =>
        intro remK remW out u hlen
        cases remK with
        | nil => simp at hlen
        | cons c rks =>
            rw [List.foldl_cons]
            have hst : step b₀ (pairWord (pairWord (c :: rks) remW) out) u =
                pairWord (pairWord rks remW.tail) (remW.headD false :: out) := by simp [step]
            rw [hst, ih rks remW.tail (remW.headD false :: out) u (Nat.succ.inj hlen)]
            cases remW with
            | nil =>
                simp only [List.tail_nil, List.headD_nil, padToLen, List.take_nil, List.nil_append,
                  List.length_nil, Nat.sub_zero, List.length_cons, List.replicate_succ,
                  List.reverse_cons, List.append_assoc, List.singleton_append]
            | cons b rws =>
                simp only [List.tail_cons, List.headD_cons, padToLen, List.length_cons,
                  List.take_succ_cons, Nat.succ_sub_succ_eq_sub, List.cons_append,
                  List.reverse_cons, List.append_assoc, List.nil_append]
  exact (core_comp core_rev (core_snd_of hloop)).of_eq fun u => by
    have hf := hfold (kFn u) (kFn u) (wFn u) [] u rfl
    rw [hf, List.append_nil, List.reverse_reverse]

private theorem list_drop_replicate_true : ∀ (a b : Nat),
    (List.replicate a true).drop b = List.replicate (a - b) true
  | a, 0 => by simp
  | 0, b + 1 => by simp
  | a + 1, b + 1 => by simp

private theorem lookup_eq_headD_drop (w : Word) : ∀ i : Nat,
    OracleCircuit.lookup w i = (w.drop i).headD false
  | 0 => by cases w <;> rfl
  | i + 1 => by
      cases w with
      | nil => rfl
      | cons _ tl =>
          simp only [List.drop_succ_cons, OracleCircuit.lookup, List.getElem?_cons_succ]
          exact lookup_eq_headD_drop tl i

private theorem core_numTerm_eval (t : NumTerm) :
    ∀ {ρFn : Word → Nat → Nat} {σFn : Word → Nat → Word},
      (∀ y, CorePolyTimeFn (fun u => List.replicate (ρFn u y) true)) →
      (∀ U, CorePolyTimeFn (fun u => σFn u U)) →
      CorePolyTimeFn (fun u => List.replicate (t.eval (ρFn u) (σFn u)) true) := by
  induction t with
  | zero => intro _ _ _ _; exact core_const []
  | one => intro _ _ _ _; exact core_const [true]
  | var y => intro _ _ hρ _; exact hρ y
  | len U => intro _ _ _ hσ; exact core_toUnary (hσ U)
  | add t₁ t₂ ih₁ ih₂ =>
      intro ρFn σFn hρ hσ
      exact (core_append (ih₁ hρ hσ) (ih₂ hρ hσ)).of_eq fun u => by
        dsimp only [NumTerm.eval, NumTerm.evalLen]
        exact (List.replicate_add (t₁.eval (ρFn u) (σFn u)) (t₂.eval (ρFn u) (σFn u)) true).symm
  | mul t₁ t₂ ih₁ ih₂ =>
      intro ρFn σFn hρ hσ
      exact (core_unaryLenMul (ih₁ hρ hσ) (ih₂ hρ hσ)).of_eq fun u => by
        simp only [List.length_replicate]; rfl

private theorem core_sigmaB0_eval (φ : SigmaB0Form) :
    ∀ {ρFn : Word → Nat → Nat} {σFn : Word → Nat → Word},
      (∀ y, CorePolyTimeFn (fun u => List.replicate (ρFn u y) true)) →
      (∀ U, CorePolyTimeFn (fun u => σFn u U)) →
      CorePolyTimeFn (fun u => [satSigmaB0 (ρFn u) (σFn u) φ]) := by
  induction φ with
  | const b => intro _ _ _ _; exact core_const [b]
  | eq t₁ t₂ =>
      intro ρFn σFn hρ hσ
      exact (core_eq (core_numTerm_eval t₁ hρ hσ) (core_numTerm_eval t₂ hρ hσ)).of_eq fun u => by
        dsimp only [satSigmaB0]
        congr 1
        apply Bool.eq_iff_iff.mpr
        rw [beq_iff_eq, decide_eq_true_iff]
        constructor
        · intro h; simpa using congrArg List.length h
        · intro h; rw [h]
  | le t₁ t₂ =>
      intro ρFn σFn hρ hσ
      exact (core_isNil_of (core_drop (core_numTerm_eval t₁ hρ hσ)
        (core_numTerm_eval t₂ hρ hσ))).of_eq fun u => by
        dsimp only [satSigmaB0]
        rw [List.length_replicate, list_drop_replicate_true]
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [List.isEmpty_iff, List.replicate_eq_nil_iff, decide_eq_true_iff]
        omega
  | lt t₁ t₂ =>
      intro ρFn σFn hρ hσ
      exact (core_isNil_of (core_drop (core_consBit_of (core_numTerm_eval t₁ hρ hσ) true)
        (core_numTerm_eval t₂ hρ hσ))).of_eq fun u => by
        dsimp only [satSigmaB0]
        rw [← List.replicate_succ, List.length_replicate, list_drop_replicate_true]
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [List.isEmpty_iff, List.replicate_eq_nil_iff, decide_eq_true_iff]
        omega
  | mem t U =>
      intro ρFn σFn hρ hσ
      exact (core_headBool (core_drop (hσ U) (core_numTerm_eval t hρ hσ))).of_eq fun u => by
        dsimp only [satSigmaB0]
        rw [List.length_replicate, lookup_eq_headD_drop]
  | neg ψ ih => intro ρFn σFn hρ hσ; exact core_notBool (ih hρ hσ)
  | and ψ₁ ψ₂ ih₁ ih₂ => intro ρFn σFn hρ hσ; exact core_andBool (ih₁ hρ hσ) (ih₂ hρ hσ)
  | or ψ₁ ψ₂ ih₁ ih₂ => intro ρFn σFn hρ hσ; exact core_orBool (ih₁ hρ hσ) (ih₂ hρ hσ)
  | bAll x b ψ ih =>
      intro ρFn σFn hρ hσ
      have hB := core_numTerm_eval b hρ hσ
      rcases hB with ⟨wb⟩
      have hψ : CorePolyTimeFn (fun p =>
          [satSigmaB0 (updateEnv (ρFn (fstWord p)) x (sndWord p).length) (σFn (fstWord p)) ψ]) := by
        apply ih
        · intro y
          by_cases hy : y = x
          · subst hy
            exact (core_toUnary core_snd).of_eq fun p => by simp [updateEnv_same]
          · exact (core_comp (hρ y) core_fst).of_eq fun p => by simp [updateEnv_ne _ _ hy]
        · intro U; exact core_comp (hσ U) core_fst
      let step : Bool → Word → Word → Word := fun _ acc u =>
        let rem := fstWord (fstWord acc)
        let idx := sndWord (fstWord acc)
        let ok := (sndWord acc).headD false
        if rem.isEmpty then acc
        else
          let bit := satSigmaB0 (updateEnv (ρFn u) x idx.length) (σFn u) ψ
          pairWord (pairWord rem.tail (true :: idx)) [ok && bit]
      have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
      have hu : CorePolyTimeFn (fun p : Word => sndWord (sndWord p)) := core_snd_of core_snd
      have hrem := core_fst_of (core_fst_of hacc)
      have hidx := core_snd_of (core_fst_of hacc)
      have hok := core_headBool (core_snd_of hacc)
      have hbit : CorePolyTimeFn (fun p =>
          [satSigmaB0 (updateEnv (ρFn (sndWord (sndWord p))) x
            (sndWord (fstWord (fstWord (sndWord p)))).length)
            (σFn (sndWord (sndWord p))) ψ]) :=
        (core_comp hψ (core_pair hu hidx)).of_eq fun p => by simp
      have hstep : CorePolyTimeFn
          (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
        (core_ite (core_isNil_of hrem) hacc
          (core_pair (core_pair (core_tailW_of hrem) (core_consBit_of hidx true))
            (core_andBool hok hbit))).of_eq fun p => by
          dsimp only [step]
          cases fstWord (fstWord (fstWord (sndWord p))) <;> rfl
      have hloop := core_loopBits_bounded ⟨wb⟩
        (core_pair (core_pair ⟨wb⟩ (core_const [])) (core_const [true])) hstep
        (fun u acc => ∃ rem idx ok, acc = pairWord (pairWord rem idx) [ok] ∧
          rem.length + idx.length = b.eval (ρFn u) (σFn u))
        (4 * wb.coeff + 9) wb.deg
        (fun u => ⟨List.replicate (b.eval (ρFn u) (σFn u)) true, [], true, rfl, by simp⟩)
        (fun u _ acc ⟨rem, idx, ok, heq, hsum⟩ => by
          subst heq
          have hb_le : b.eval (ρFn u) (σFn u) ≤ wb.coeff * (u.length + 1) ^ wb.deg := by
            have := wb.len_le u; rwa [List.length_replicate] at this
          have h1 : 1 ≤ (u.length + 1) ^ wb.deg := Nat.pow_pos (Nat.succ_pos _)
          refine ⟨by
            rw [pairWord_length, pairWord_length, List.length_singleton, Nat.add_mul, Nat.mul_assoc]
            omega, ?_⟩
          cases rem with
          | nil => exact ⟨[], idx, ok, by simp [step], hsum⟩
          | cons _ rs =>
              exact ⟨rs, true :: idx, ok && satSigmaB0 (updateEnv (ρFn u) x idx.length) (σFn u) ψ,
                by simp [step], by simp only [List.length_cons] at hsum ⊢; omega⟩)
      have hfold : ∀ (xs rem idx u : Word) (ok : Bool), rem.length = xs.length →
          sndWord (xs.foldl (fun a c => step c a u) (pairWord (pairWord rem idx) [ok])) =
            [ok && (List.range xs.length).all fun k =>
              satSigmaB0 (updateEnv (ρFn u) x (idx.length + k)) (σFn u) ψ] := by
        intro xs
        induction xs with
        | nil =>
            intro rem idx u ok _
            simp [List.range_zero]
        | cons b₀ xs ih =>
            intro rem idx u ok hlen
            cases rem with
            | nil => simp at hlen
            | cons c rs =>
                rw [List.foldl_cons]
                have hst : step b₀ (pairWord (pairWord (c :: rs) idx) [ok]) u =
                    pairWord (pairWord rs (true :: idx))
                      [ok && satSigmaB0 (updateEnv (ρFn u) x idx.length) (σFn u) ψ] := by
                  simp [step]
                rw [hst, ih rs (true :: idx) u _ (Nat.succ.inj hlen)]
                congr 1
                rw [List.length_cons (a := b₀), List.range_succ_eq_map, List.all_cons, List.all_map,
                  Bool.and_assoc]
                simp only [Nat.add_zero, List.length_cons, Function.comp_def, Nat.add_assoc,
                  Nat.add_comm 1]
      exact (core_snd_of hloop).of_eq fun u => by
        have hf := hfold (List.replicate (b.eval (ρFn u) (σFn u)) true)
          (List.replicate (b.eval (ρFn u) (σFn u)) true) [] u true rfl
        rw [hf, List.length_replicate, Bool.true_and]
        dsimp only [satSigmaB0]
        simp only [List.length_nil, Nat.zero_add]
  | bEx x b ψ ih =>
      intro ρFn σFn hρ hσ
      have hB := core_numTerm_eval b hρ hσ
      rcases hB with ⟨wb⟩
      have hψ : CorePolyTimeFn (fun p =>
          [satSigmaB0 (updateEnv (ρFn (fstWord p)) x (sndWord p).length) (σFn (fstWord p)) ψ]) := by
        apply ih
        · intro y
          by_cases hy : y = x
          · subst hy
            exact (core_toUnary core_snd).of_eq fun p => by simp [updateEnv_same]
          · exact (core_comp (hρ y) core_fst).of_eq fun p => by simp [updateEnv_ne _ _ hy]
        · intro U; exact core_comp (hσ U) core_fst
      let step : Bool → Word → Word → Word := fun _ acc u =>
        let rem := fstWord (fstWord acc)
        let idx := sndWord (fstWord acc)
        let ok := (sndWord acc).headD false
        if rem.isEmpty then acc
        else
          let bit := satSigmaB0 (updateEnv (ρFn u) x idx.length) (σFn u) ψ
          pairWord (pairWord rem.tail (true :: idx)) [ok || bit]
      have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
      have hu : CorePolyTimeFn (fun p : Word => sndWord (sndWord p)) := core_snd_of core_snd
      have hrem := core_fst_of (core_fst_of hacc)
      have hidx := core_snd_of (core_fst_of hacc)
      have hok := core_headBool (core_snd_of hacc)
      have hbit : CorePolyTimeFn (fun p =>
          [satSigmaB0 (updateEnv (ρFn (sndWord (sndWord p))) x
            (sndWord (fstWord (fstWord (sndWord p)))).length)
            (σFn (sndWord (sndWord p))) ψ]) :=
        (core_comp hψ (core_pair hu hidx)).of_eq fun p => by simp
      have hstep : CorePolyTimeFn
          (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
        (core_ite (core_isNil_of hrem) hacc
          (core_pair (core_pair (core_tailW_of hrem) (core_consBit_of hidx true))
            (core_orBool hok hbit))).of_eq fun p => by
          dsimp only [step]
          cases fstWord (fstWord (fstWord (sndWord p))) <;> rfl
      have hloop := core_loopBits_bounded ⟨wb⟩
        (core_pair (core_pair ⟨wb⟩ (core_const [])) (core_const [false])) hstep
        (fun u acc => ∃ rem idx ok, acc = pairWord (pairWord rem idx) [ok] ∧
          rem.length + idx.length = b.eval (ρFn u) (σFn u))
        (4 * wb.coeff + 9) wb.deg
        (fun u => ⟨List.replicate (b.eval (ρFn u) (σFn u)) true, [], false, rfl, by simp⟩)
        (fun u _ acc ⟨rem, idx, ok, heq, hsum⟩ => by
          subst heq
          have hb_le : b.eval (ρFn u) (σFn u) ≤ wb.coeff * (u.length + 1) ^ wb.deg := by
            have := wb.len_le u; rwa [List.length_replicate] at this
          have h1 : 1 ≤ (u.length + 1) ^ wb.deg := Nat.pow_pos (Nat.succ_pos _)
          refine ⟨by
            rw [pairWord_length, pairWord_length, List.length_singleton, Nat.add_mul, Nat.mul_assoc]
            omega, ?_⟩
          cases rem with
          | nil => exact ⟨[], idx, ok, by simp [step], hsum⟩
          | cons _ rs =>
              exact ⟨rs, true :: idx, ok || satSigmaB0 (updateEnv (ρFn u) x idx.length) (σFn u) ψ,
                by simp [step], by simp only [List.length_cons] at hsum ⊢; omega⟩)
      have hfold : ∀ (xs rem idx u : Word) (ok : Bool), rem.length = xs.length →
          sndWord (xs.foldl (fun a c => step c a u) (pairWord (pairWord rem idx) [ok])) =
            [ok || (List.range xs.length).any fun k =>
              satSigmaB0 (updateEnv (ρFn u) x (idx.length + k)) (σFn u) ψ] := by
        intro xs
        induction xs with
        | nil =>
            intro rem idx u ok _
            simp [List.range_zero]
        | cons b₀ xs ih =>
            intro rem idx u ok hlen
            cases rem with
            | nil => simp at hlen
            | cons c rs =>
                rw [List.foldl_cons]
                have hst : step b₀ (pairWord (pairWord (c :: rs) idx) [ok]) u =
                    pairWord (pairWord rs (true :: idx))
                      [ok || satSigmaB0 (updateEnv (ρFn u) x idx.length) (σFn u) ψ] := by
                  simp [step]
                rw [hst, ih rs (true :: idx) u _ (Nat.succ.inj hlen)]
                congr 1
                rw [List.length_cons (a := b₀), List.range_succ_eq_map, List.any_cons, List.any_map,
                  Bool.or_assoc]
                simp only [Nat.add_zero, List.length_cons, Function.comp_def, Nat.add_assoc,
                  Nat.add_comm 1]
      exact (core_snd_of hloop).of_eq fun u => by
        have hf := hfold (List.replicate (b.eval (ρFn u) (σFn u)) true)
          (List.replicate (b.eval (ρFn u) (σFn u)) true) [] u false rfl
        rw [hf, List.length_replicate, Bool.false_or]
        dsimp only [satSigmaB0]
        simp only [List.length_nil, Nat.zero_add]

private theorem core_soWit_v1_eval (w : SOWit .v1) :
    ∀ {ρFn : Word → Nat → Nat} {σFn : Word → Nat → Word},
      (∀ y, CorePolyTimeFn (fun u => List.replicate (ρFn u y) true)) →
      (∀ U, CorePolyTimeFn (fun u => σFn u U)) →
      CorePolyTimeFn (fun u => w.eval (ρFn u) (σFn u)) := by
  induction w with
  | constFalse t =>
      intro ρFn σFn hρ hσ
      exact (core_padToLen (core_const []) (core_numTerm_eval t hρ hσ)).of_eq fun u => by
        simp [SOWit.eval, padToLen]
  | strVarClamp Z t =>
      intro ρFn σFn hρ hσ
      exact (core_padToLen (hσ Z) (core_numTerm_eval t hρ hσ)).of_eq fun u => by
        simp [SOWit.eval]
  | strDef F =>
      intro ρFn σFn hρ hσ
      have hL := core_numTerm_eval F.lenTerm hρ hσ
      rcases hL with ⟨wL⟩
      have hbitF : CorePolyTimeFn (fun p =>
          [satSigmaB0 (updateEnv (ρFn (fstWord p)) F.bitVar (sndWord p).length)
            (σFn (fstWord p)) F.bitForm]) := by
        apply core_sigmaB0_eval
        · intro y
          by_cases hy : y = F.bitVar
          · subst hy; exact (core_toUnary core_snd).of_eq fun p => by simp [updateEnv_same]
          · exact (core_comp (hρ y) core_fst).of_eq fun p => by simp [updateEnv_ne _ _ hy]
        · intro U; exact core_comp (hσ U) core_fst
      let step : Bool → Word → Word → Word := fun _ acc u =>
        let rem := fstWord (fstWord acc)
        let idx := sndWord (fstWord acc)
        let out := sndWord acc
        if rem.isEmpty then acc
        else
          let bit := satSigmaB0 (updateEnv (ρFn u) F.bitVar idx.length) (σFn u) F.bitForm
          pairWord (pairWord rem.tail (true :: idx)) (bit :: out)
      have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
      have hu : CorePolyTimeFn (fun p : Word => sndWord (sndWord p)) := core_snd_of core_snd
      have hrem := core_fst_of (core_fst_of hacc)
      have hidx := core_snd_of (core_fst_of hacc)
      have hout := core_snd_of hacc
      have hbit : CorePolyTimeFn (fun p =>
          [satSigmaB0 (updateEnv (ρFn (sndWord (sndWord p))) F.bitVar
            (sndWord (fstWord (fstWord (sndWord p)))).length)
            (σFn (sndWord (sndWord p))) F.bitForm]) :=
        (core_comp hbitF (core_pair hu hidx)).of_eq fun p => by simp
      have hstep : CorePolyTimeFn
          (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
        (core_ite (core_isNil_of hrem) hacc
          (core_pair (core_pair (core_tailW_of hrem) (core_consBit_of hidx true))
            (core_iteBool hbit (core_consBit_of hout true)
              (core_consBit_of hout false)))).of_eq fun p => by
          dsimp only [step]
          cases fstWord (fstWord (fstWord (sndWord p))) with
          | nil => rfl
          | cons _ _ =>
              cases satSigmaB0 (updateEnv (ρFn (sndWord (sndWord p))) F.bitVar
                (sndWord (fstWord (fstWord (sndWord p)))).length)
                (σFn (sndWord (sndWord p))) F.bitForm <;> rfl
      have hloop := core_loopBits_bounded ⟨wL⟩
        (core_pair (core_pair ⟨wL⟩ (core_const [])) (core_const [])) hstep
        (fun u acc => ∃ rem idx out, acc = pairWord (pairWord rem idx) out ∧
          rem.length + idx.length = F.lenTerm.eval (ρFn u) (σFn u) ∧ out.length = idx.length)
        (5 * wL.coeff + 8) wL.deg
        (fun u => ⟨List.replicate (F.lenTerm.eval (ρFn u) (σFn u)) true, [], [], rfl, by simp, rfl⟩)
        (fun u _ acc ⟨rem, idx, out, heq, hsum, hol⟩ => by
          subst heq
          have hl_le : F.lenTerm.eval (ρFn u) (σFn u) ≤ wL.coeff * (u.length + 1) ^ wL.deg := by
            have := wL.len_le u; rwa [List.length_replicate] at this
          have h1 : 1 ≤ (u.length + 1) ^ wL.deg := Nat.pow_pos (Nat.succ_pos _)
          refine ⟨by
            rw [pairWord_length, pairWord_length, Nat.add_mul, Nat.mul_assoc]
            omega, ?_⟩
          cases rem with
          | nil => exact ⟨[], idx, out, by simp [step], hsum, hol⟩
          | cons _ rs =>
              exact ⟨rs, true :: idx,
                satSigmaB0 (updateEnv (ρFn u) F.bitVar idx.length) (σFn u) F.bitForm :: out,
                by simp [step], by simp only [List.length_cons] at hsum ⊢; omega,
                by simp only [List.length_cons, hol]⟩)
      have hfold : ∀ (xs rem idx out u : Word), rem.length = xs.length →
          sndWord (xs.foldl (fun a c => step c a u) (pairWord (pairWord rem idx) out)) =
            ((List.range xs.length).map fun k =>
              satSigmaB0 (updateEnv (ρFn u) F.bitVar (idx.length + k)) (σFn u) F.bitForm).reverse ++
              out := by
        intro xs
        induction xs with
        | nil => intro rem idx out _ _; simp [List.range_zero]
        | cons b₀ xs ih =>
            intro rem idx out u hlen
            cases rem with
            | nil => simp at hlen
            | cons c rs =>
                rw [List.foldl_cons]
                have hst : step b₀ (pairWord (pairWord (c :: rs) idx) out) u =
                    pairWord (pairWord rs (true :: idx))
                      (satSigmaB0 (updateEnv (ρFn u) F.bitVar idx.length) (σFn u) F.bitForm :: out) := by
                  simp [step]
                rw [hst, ih rs (true :: idx) _ u (Nat.succ.inj hlen)]
                rw [List.length_cons (a := b₀), List.range_succ_eq_map, List.map_cons, List.map_map,
                  List.reverse_cons, List.append_assoc, List.singleton_append]
                simp only [Nat.add_zero, List.length_cons, Function.comp_def, Nat.add_assoc,
                  Nat.add_comm 1]
      exact (core_comp core_rev (core_snd_of hloop)).of_eq fun u => by
        have hf := hfold (List.replicate (F.lenTerm.eval (ρFn u) (σFn u)) true)
          (List.replicate (F.lenTerm.eval (ρFn u) (σFn u)) true) [] [] u rfl
        rw [hf, List.append_nil, List.reverse_reverse, List.length_replicate]
        dsimp only [SOWit.eval, SigmaB0StrDef.eval]
        simp only [List.length_nil, Nat.zero_add]
  | ite cond t w₁ w₂ ih₁ ih₂ =>
      intro ρFn σFn hρ hσ
      exact (core_padToLen
        (core_iteBool (core_sigmaB0_eval cond hρ hσ) (ih₁ hρ hσ) (ih₂ hρ hσ))
        (core_numTerm_eval t hρ hσ)).of_eq fun u => by simp [SOWit.eval]
  | iteSat Y cand φ t w₁ w₂ ihC ih₁ ih₂ =>
      intro ρFn σFn hρ hσ
      have hC := ihC hρ hσ
      have hφ : CorePolyTimeFn (fun u =>
          [satSigmaB0 (ρFn u) (updateEnv (σFn u) Y (cand.eval (ρFn u) (σFn u))) φ]) := by
        apply core_sigmaB0_eval φ hρ
        intro U
        by_cases hUY : U = Y
        · subst hUY; exact hC.of_eq fun u => by simp [updateEnv_same]
        · exact (hσ U).of_eq fun u => by simp [updateEnv_ne _ _ hUY]
      exact (core_padToLen (core_iteBool hφ (ih₁ hρ hσ) (ih₂ hρ hσ))
        (core_numTerm_eval t hρ hσ)).of_eq fun u => by simp [SOWit.eval]
  | letStr Z t _ g body ihG ihB =>
      intro ρFn σFn hρ hσ
      have hG := ihG hρ hσ
      have hB : CorePolyTimeFn (fun u =>
          body.eval (ρFn u) (updateEnv (σFn u) Z (g.eval (ρFn u) (σFn u)))) := by
        apply ihB hρ
        intro U
        by_cases hUZ : U = Z
        · subst hUZ; exact hG.of_eq fun u => by simp [updateEnv_same]
        · exact (hσ U).of_eq fun u => by simp [updateEnv_ne _ _ hUZ]
      exact (core_padToLen hB (core_numTerm_eval t hρ hσ)).of_eq fun u => by simp [SOWit.eval]
  | numOnes hT _ _ _ => cases hT
  | bfv hT _ => cases hT
  | iterHead _ x Y Z boundTerm lenTerm φ wBase wStep ihBase ihStep =>
      intro ρFn σFn hρ hσ
      have hBound := core_numTerm_eval boundTerm hρ hσ
      have hLen := core_numTerm_eval lenTerm hρ hσ
      have hBase := ihBase hρ hσ
      rcases hBound with ⟨wB⟩
      rcases hLen with ⟨wL⟩
      -- Parameterize `φ` and `wStep` over `q = pairWord u (pairWord idx cur)`.
      have hφ_q : CorePolyTimeFn (fun q =>
          [satSigmaB0 (updateEnv (ρFn (fstWord q)) x (fstWord (sndWord q)).length)
            (updateEnv (σFn (fstWord q)) Y (sndWord (sndWord q))) φ]) := by
        apply core_sigmaB0_eval φ
        · intro y
          by_cases hy : y = x
          · subst hy
            exact (core_toUnary (core_fst_of core_snd)).of_eq fun q => by simp [updateEnv_same]
          · exact (core_comp (hρ y) core_fst).of_eq fun q => by simp [updateEnv_ne _ _ hy]
        · intro U
          by_cases hUY : U = Y
          · subst hUY; exact (core_snd_of core_snd).of_eq fun q => by simp [updateEnv_same]
          · exact (core_comp (hσ U) core_fst).of_eq fun q => by simp [updateEnv_ne _ _ hUY]
      have hStep_q : CorePolyTimeFn (fun q =>
          wStep.eval (updateEnv (ρFn (fstWord q)) x (fstWord (sndWord q)).length)
            (updateEnv (σFn (fstWord q)) Z (sndWord (sndWord q)))) := by
        apply ihStep
        · intro y
          by_cases hy : y = x
          · subst hy
            exact (core_toUnary (core_fst_of core_snd)).of_eq fun q => by simp [updateEnv_same]
          · exact (core_comp (hρ y) core_fst).of_eq fun q => by simp [updateEnv_ne _ _ hy]
        · intro U
          by_cases hUZ : U = Z
          · subst hUZ; exact (core_snd_of core_snd).of_eq fun q => by simp [updateEnv_same]
          · exact (core_comp (hσ U) core_fst).of_eq fun q => by simp [updateEnv_ne _ _ hUZ]
      let step : Bool → Word → Word → Word := fun _ acc u =>
        let rem := fstWord (fstWord acc)
        let idx := sndWord (fstWord acc)
        let cur := fstWord (sndWord acc)
        let alive := (sndWord (sndWord acc)).headD false
        if rem.isEmpty then acc
        else
          let ok := alive && satSigmaB0 (updateEnv (ρFn u) x idx.length) (updateEnv (σFn u) Y cur) φ
          let nxt :=
            if ok then
              padToLen (wStep.eval (updateEnv (ρFn u) x idx.length) (updateEnv (σFn u) Z cur))
                (lenTerm.eval (ρFn u) (σFn u))
            else cur
          pairWord (pairWord rem.tail (true :: idx)) (pairWord nxt [ok])
      have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
      have hu : CorePolyTimeFn (fun p : Word => sndWord (sndWord p)) := core_snd_of core_snd
      have hrem := core_fst_of (core_fst_of hacc)
      have hidx := core_snd_of (core_fst_of hacc)
      have hcur := core_fst_of (core_snd_of hacc)
      have halive := core_headBool (core_snd_of (core_snd_of hacc))
      have hq : CorePolyTimeFn (fun p => pairWord (sndWord (sndWord p))
          (pairWord (sndWord (fstWord (fstWord (sndWord p))))
            (fstWord (sndWord (fstWord (sndWord p)))))) :=
        core_pair hu (core_pair hidx hcur)
      have hok : CorePolyTimeFn (fun p =>
          [(sndWord (sndWord (fstWord (sndWord p)))).headD false &&
            satSigmaB0 (updateEnv (ρFn (sndWord (sndWord p))) x
              (sndWord (fstWord (fstWord (sndWord p)))).length)
              (updateEnv (σFn (sndWord (sndWord p))) Y (fstWord (sndWord (fstWord (sndWord p)))))
              φ]) :=
        core_andBool halive ((core_comp hφ_q hq).of_eq fun p => by simp)
      have hLen_u : CorePolyTimeFn (fun p =>
          List.replicate (lenTerm.eval (ρFn (sndWord (sndWord p))) (σFn (sndWord (sndWord p))))
            true) :=
        core_comp ⟨wL⟩ hu
      have hstepW_p : CorePolyTimeFn (fun p =>
          padToLen (wStep.eval (updateEnv (ρFn (sndWord (sndWord p))) x
            (sndWord (fstWord (fstWord (sndWord p)))).length)
            (updateEnv (σFn (sndWord (sndWord p))) Z (fstWord (sndWord (fstWord (sndWord p))))))
            (lenTerm.eval (ρFn (sndWord (sndWord p))) (σFn (sndWord (sndWord p))))) :=
        (core_padToLen (core_comp hStep_q hq) hLen_u).of_eq fun p => by simp
      have hstep : CorePolyTimeFn
          (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
        (core_ite (core_isNil_of hrem) hacc
          (core_pair (core_pair (core_tailW_of hrem) (core_consBit_of hidx true))
            (core_pair (core_iteBool hok hstepW_p hcur) hok))).of_eq fun p => by
          dsimp only [step]
          cases fstWord (fstWord (fstWord (sndWord p))) <;> rfl
      let D := max wB.deg wL.deg
      let C := 4 * wB.coeff + 2 * wL.coeff + 14
      have hinit : CorePolyTimeFn (fun u =>
          pairWord (pairWord (List.replicate (boundTerm.eval (ρFn u) (σFn u)) true) [])
            (pairWord (padToLen (wBase.eval (ρFn u) (σFn u)) (lenTerm.eval (ρFn u) (σFn u)))
              [true])) :=
        core_pair (core_pair ⟨wB⟩ (core_const []))
          (core_pair ((core_padToLen hBase ⟨wL⟩).of_eq fun u => by simp) (core_const [true]))
      have hloop := core_loopBits_bounded ⟨wB⟩ hinit hstep
        (fun u acc => ∃ rem idx cur alive,
          acc = pairWord (pairWord rem idx) (pairWord cur [alive]) ∧
          rem.length + idx.length = boundTerm.eval (ρFn u) (σFn u) ∧
          cur.length = lenTerm.eval (ρFn u) (σFn u))
        C D
        (fun u => ⟨List.replicate (boundTerm.eval (ρFn u) (σFn u)) true, [],
          padToLen (wBase.eval (ρFn u) (σFn u)) (lenTerm.eval (ρFn u) (σFn u)), true,
          rfl, by simp, padToLen_length _ _⟩)
        (fun u _ acc ⟨rem, idx, cur, alive, heq, hsum, hcurL⟩ => by
          subst heq
          have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
          have hb_le : boundTerm.eval (ρFn u) (σFn u) ≤ wB.coeff * (u.length + 1) ^ D := by
            have h1 := wB.len_le u; rw [List.length_replicate] at h1
            exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.le_max_left _ _)))
          have hl_le : lenTerm.eval (ρFn u) (σFn u) ≤ wL.coeff * (u.length + 1) ^ D := by
            have h1 := wL.len_le u; rw [List.length_replicate] at h1
            exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.le_max_right _ _)))
          have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hn
          refine ⟨by
            rw [pairWord_length, pairWord_length, pairWord_length, List.length_singleton]
            dsimp only [C]
            rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
            omega, ?_⟩
          cases rem with
          | nil => exact ⟨[], idx, cur, alive, by simp [step], hsum, hcurL⟩
          | cons _ rs =>
              let ok := alive && satSigmaB0 (updateEnv (ρFn u) x idx.length) (updateEnv (σFn u) Y cur) φ
              let nxt := if ok then
                  padToLen (wStep.eval (updateEnv (ρFn u) x idx.length) (updateEnv (σFn u) Z cur))
                    (lenTerm.eval (ρFn u) (σFn u))
                else cur
              refine ⟨rs, true :: idx, nxt, ok, by
                simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                  Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]; rfl,
                by simp only [List.length_cons] at hsum ⊢; omega, ?_⟩
              dsimp only [nxt]; split_ifs
              · exact padToLen_length _ _
              · exact hcurL)
      have hfold : ∀ (m : Nat) (rem u : Word), rem.length = m →
          ∀ k : Nat,
            let st := evalIterState x Y Z (lenTerm.eval (ρFn u) (σFn u)) φ wStep.eval
              (ρFn u) (σFn u) (wBase.eval (ρFn u) (σFn u)) k
            sndWord ((List.replicate m true).foldl (fun a c => step c a u)
              (pairWord (pairWord rem (List.replicate k true)) (pairWord st.1 [st.2]))) =
            let stFin := evalIterState x Y Z (lenTerm.eval (ρFn u) (σFn u)) φ wStep.eval
              (ρFn u) (σFn u) (wBase.eval (ρFn u) (σFn u)) (k + m)
            pairWord stFin.1 [stFin.2] := by
        intro m
        induction m with
        | zero =>
            intro rem u _ k
            simp
        | succ m ihm =>
            intro rem u hrem k
            cases rem with
            | nil => simp at hrem
            | cons c rs =>
                dsimp only
                rw [List.replicate_succ, List.foldl_cons]
                set st := evalIterState x Y Z (lenTerm.eval (ρFn u) (σFn u)) φ wStep.eval
                  (ρFn u) (σFn u) (wBase.eval (ρFn u) (σFn u)) k
                have hst : step true
                    (pairWord (pairWord (c :: rs) (List.replicate k true)) (pairWord st.1 [st.2])) u =
                    pairWord (pairWord rs (List.replicate (k + 1) true))
                      (pairWord (evalIterState x Y Z (lenTerm.eval (ρFn u) (σFn u)) φ wStep.eval
                        (ρFn u) (σFn u) (wBase.eval (ρFn u) (σFn u)) (k + 1)).1
                        [(evalIterState x Y Z (lenTerm.eval (ρFn u) (σFn u)) φ wStep.eval
                          (ρFn u) (σFn u) (wBase.eval (ρFn u) (σFn u)) (k + 1)).2]) := by
                  simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                    Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons,
                    List.length_replicate, List.replicate_succ, evalIterState]
                  split_ifs with hok <;> simp [hok, st]
                rw [hst, ihm rs u (Nat.succ.inj hrem) (k + 1)]
                have hadd : k + 1 + m = k + (m + 1) := by omega
                rw [hadd]
      exact (core_fst_of (core_snd_of hloop)).of_eq fun u => by
        have hf := hfold (boundTerm.eval (ρFn u) (σFn u))
          (List.replicate (boundTerm.eval (ρFn u) (σFn u)) true) u List.length_replicate 0
        have hst0 : evalIterState x Y Z (lenTerm.eval (ρFn u) (σFn u)) φ wStep.eval
            (ρFn u) (σFn u) (wBase.eval (ρFn u) (σFn u)) 0 =
            (padToLen (wBase.eval (ρFn u) (σFn u)) (lenTerm.eval (ρFn u) (σFn u)), true) := rfl
        simp only [List.replicate_zero, hst0, Nat.zero_add] at hf
        dsimp only [SOWit.eval]
        rw [hf, fstWord_pairWord]
  | iterTail _ x Y Z boundTerm lenTerm outLen φ wBase wStep tBase tStep ihBase ihStep ihTBase ihTStep =>
      intro ρFn σFn hρ hσ
      have hBound := core_numTerm_eval boundTerm hρ hσ
      have hLen := core_numTerm_eval lenTerm hρ hσ
      have hOut := core_numTerm_eval outLen hρ hσ
      have hBase := ihBase hρ hσ
      have hTBase := ihTBase hρ hσ
      rcases hBound with ⟨wB⟩
      rcases hLen with ⟨wL⟩
      rcases hOut with ⟨wO⟩
      have hφ_q : CorePolyTimeFn (fun q =>
          [satSigmaB0 (updateEnv (ρFn (fstWord q)) x (fstWord (sndWord q)).length)
            (updateEnv (σFn (fstWord q)) Y (sndWord (sndWord q))) φ]) := by
        apply core_sigmaB0_eval φ
        · intro y
          by_cases hy : y = x
          · subst hy
            exact (core_toUnary (core_fst_of core_snd)).of_eq fun q => by simp [updateEnv_same]
          · exact (core_comp (hρ y) core_fst).of_eq fun q => by simp [updateEnv_ne _ _ hy]
        · intro U
          by_cases hUY : U = Y
          · subst hUY; exact (core_snd_of core_snd).of_eq fun q => by simp [updateEnv_same]
          · exact (core_comp (hσ U) core_fst).of_eq fun q => by simp [updateEnv_ne _ _ hUY]
      have hStep_q : CorePolyTimeFn (fun q =>
          wStep.eval (updateEnv (ρFn (fstWord q)) x (fstWord (sndWord q)).length)
            (updateEnv (σFn (fstWord q)) Z (sndWord (sndWord q)))) := by
        apply ihStep
        · intro y
          by_cases hy : y = x
          · subst hy
            exact (core_toUnary (core_fst_of core_snd)).of_eq fun q => by simp [updateEnv_same]
          · exact (core_comp (hρ y) core_fst).of_eq fun q => by simp [updateEnv_ne _ _ hy]
        · intro U
          by_cases hUZ : U = Z
          · subst hUZ; exact (core_snd_of core_snd).of_eq fun q => by simp [updateEnv_same]
          · exact (core_comp (hσ U) core_fst).of_eq fun q => by simp [updateEnv_ne _ _ hUZ]
      have hTStep_q : CorePolyTimeFn (fun q =>
          tStep.eval (updateEnv (ρFn (fstWord q)) x (fstWord (sndWord q)).length)
            (updateEnv (σFn (fstWord q)) Z (sndWord (sndWord q)))) := by
        apply ihTStep
        · intro y
          by_cases hy : y = x
          · subst hy
            exact (core_toUnary (core_fst_of core_snd)).of_eq fun q => by simp [updateEnv_same]
          · exact (core_comp (hρ y) core_fst).of_eq fun q => by simp [updateEnv_ne _ _ hy]
        · intro U
          by_cases hUZ : U = Z
          · subst hUZ; exact (core_snd_of core_snd).of_eq fun q => by simp [updateEnv_same]
          · exact (core_comp (hσ U) core_fst).of_eq fun q => by simp [updateEnv_ne _ _ hUZ]
      let step : Bool → Word → Word → Word := fun _ acc u =>
        let rem := fstWord (fstWord acc)
        let idx := sndWord (fstWord acc)
        let cur := fstWord (fstWord (sndWord acc))
        let alive := (sndWord (fstWord (sndWord acc))).headD false
        let curT := sndWord (sndWord acc)
        if rem.isEmpty then acc
        else
          let ok := alive && satSigmaB0 (updateEnv (ρFn u) x idx.length) (updateEnv (σFn u) Y cur) φ
          let nxt :=
            if ok then
              padToLen (wStep.eval (updateEnv (ρFn u) x idx.length) (updateEnv (σFn u) Z cur))
                (lenTerm.eval (ρFn u) (σFn u))
            else cur
          let nxtT :=
            if ok then
              padToLen (tStep.eval (updateEnv (ρFn u) x idx.length) (updateEnv (σFn u) Z cur))
                (outLen.eval (ρFn u) (σFn u))
            else curT
          pairWord (pairWord rem.tail (true :: idx)) (pairWord (pairWord nxt [ok]) nxtT)
      have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
      have hu : CorePolyTimeFn (fun p : Word => sndWord (sndWord p)) := core_snd_of core_snd
      have hrem := core_fst_of (core_fst_of hacc)
      have hidx := core_snd_of (core_fst_of hacc)
      have hcur := core_fst_of (core_fst_of (core_snd_of hacc))
      have halive := core_headBool (core_snd_of (core_fst_of (core_snd_of hacc)))
      have hcurT := core_snd_of (core_snd_of hacc)
      have hq : CorePolyTimeFn (fun p => pairWord (sndWord (sndWord p))
          (pairWord (sndWord (fstWord (fstWord (sndWord p))))
            (fstWord (fstWord (sndWord (fstWord (sndWord p))))))) :=
        core_pair hu (core_pair hidx hcur)
      have hok : CorePolyTimeFn (fun p =>
          [(sndWord (fstWord (sndWord (fstWord (sndWord p))))).headD false &&
            satSigmaB0 (updateEnv (ρFn (sndWord (sndWord p))) x
              (sndWord (fstWord (fstWord (sndWord p)))).length)
              (updateEnv (σFn (sndWord (sndWord p))) Y
                (fstWord (fstWord (sndWord (fstWord (sndWord p)))))) φ]) :=
        core_andBool halive ((core_comp hφ_q hq).of_eq fun p => by simp)
      have hstepW_p : CorePolyTimeFn (fun p =>
          padToLen (wStep.eval (updateEnv (ρFn (sndWord (sndWord p))) x
            (sndWord (fstWord (fstWord (sndWord p)))).length)
            (updateEnv (σFn (sndWord (sndWord p))) Z
              (fstWord (fstWord (sndWord (fstWord (sndWord p)))))))
            (lenTerm.eval (ρFn (sndWord (sndWord p))) (σFn (sndWord (sndWord p))))) :=
        (core_padToLen (core_comp hStep_q hq) (core_comp ⟨wL⟩ hu)).of_eq fun p => by simp
      have hstepT_p : CorePolyTimeFn (fun p =>
          padToLen (tStep.eval (updateEnv (ρFn (sndWord (sndWord p))) x
            (sndWord (fstWord (fstWord (sndWord p)))).length)
            (updateEnv (σFn (sndWord (sndWord p))) Z
              (fstWord (fstWord (sndWord (fstWord (sndWord p)))))))
            (outLen.eval (ρFn (sndWord (sndWord p))) (σFn (sndWord (sndWord p))))) :=
        (core_padToLen (core_comp hTStep_q hq) (core_comp ⟨wO⟩ hu)).of_eq fun p => by simp
      have hstep : CorePolyTimeFn
          (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
        (core_ite (core_isNil_of hrem) hacc
          (core_pair (core_pair (core_tailW_of hrem) (core_consBit_of hidx true))
            (core_pair (core_pair (core_iteBool hok hstepW_p hcur) hok)
              (core_iteBool hok hstepT_p hcurT)))).of_eq fun p => by
          dsimp only [step]
          cases fstWord (fstWord (fstWord (sndWord p))) <;> rfl
      let D := max wB.deg (max wL.deg wO.deg)
      let C := 4 * wB.coeff + 4 * wL.coeff + wO.coeff + 20
      have hinit : CorePolyTimeFn (fun u =>
          pairWord (pairWord (List.replicate (boundTerm.eval (ρFn u) (σFn u)) true) [])
            (pairWord
              (pairWord (padToLen (wBase.eval (ρFn u) (σFn u)) (lenTerm.eval (ρFn u) (σFn u)))
                [true])
              (padToLen (tBase.eval (ρFn u) (σFn u)) (outLen.eval (ρFn u) (σFn u))))) :=
        core_pair (core_pair ⟨wB⟩ (core_const []))
          (core_pair
            (core_pair ((core_padToLen hBase ⟨wL⟩).of_eq fun u => by simp) (core_const [true]))
            ((core_padToLen hTBase ⟨wO⟩).of_eq fun u => by simp))
      have hloop := core_loopBits_bounded ⟨wB⟩ hinit hstep
        (fun u acc => ∃ rem idx cur alive curT,
          acc = pairWord (pairWord rem idx) (pairWord (pairWord cur [alive]) curT) ∧
          rem.length + idx.length = boundTerm.eval (ρFn u) (σFn u) ∧
          cur.length = lenTerm.eval (ρFn u) (σFn u) ∧
          curT.length = outLen.eval (ρFn u) (σFn u))
        C D
        (fun u => ⟨List.replicate (boundTerm.eval (ρFn u) (σFn u)) true, [],
          padToLen (wBase.eval (ρFn u) (σFn u)) (lenTerm.eval (ρFn u) (σFn u)), true,
          padToLen (tBase.eval (ρFn u) (σFn u)) (outLen.eval (ρFn u) (σFn u)),
          rfl, by simp, padToLen_length _ _, padToLen_length _ _⟩)
        (fun u _ acc ⟨rem, idx, cur, alive, curT, heq, hsum, hcurL, hcurTL⟩ => by
          subst heq
          have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
          have hb_le : boundTerm.eval (ρFn u) (σFn u) ≤ wB.coeff * (u.length + 1) ^ D := by
            have h1 := wB.len_le u; rw [List.length_replicate] at h1
            exact Nat.le_trans h1
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.le_max_left _ _)))
          have hl_le : lenTerm.eval (ρFn u) (σFn u) ≤ wL.coeff * (u.length + 1) ^ D := by
            have h1 := wL.len_le u; rw [List.length_replicate] at h1
            exact Nat.le_trans h1
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn
                (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
          have ho_le : outLen.eval (ρFn u) (σFn u) ≤ wO.coeff * (u.length + 1) ^ D := by
            have h1 := wO.len_le u; rw [List.length_replicate] at h1
            exact Nat.le_trans h1
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hn
          refine ⟨by
            rw [pairWord_length, pairWord_length, pairWord_length, pairWord_length,
              List.length_singleton]
            dsimp only [C]
            rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
            omega, ?_⟩
          cases rem with
          | nil => exact ⟨[], idx, cur, alive, curT, by simp [step], hsum, hcurL, hcurTL⟩
          | cons _ rs =>
              let ok := alive && satSigmaB0 (updateEnv (ρFn u) x idx.length) (updateEnv (σFn u) Y cur) φ
              let nxt := if ok then
                  padToLen (wStep.eval (updateEnv (ρFn u) x idx.length) (updateEnv (σFn u) Z cur))
                    (lenTerm.eval (ρFn u) (σFn u))
                else cur
              let nxtT := if ok then
                  padToLen (tStep.eval (updateEnv (ρFn u) x idx.length) (updateEnv (σFn u) Z cur))
                    (outLen.eval (ρFn u) (σFn u))
                else curT
              refine ⟨rs, true :: idx, nxt, ok, nxtT, by
                simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                  Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]; rfl,
                by simp only [List.length_cons] at hsum ⊢; omega, ?_, ?_⟩
              · dsimp only [nxt]; split_ifs
                · exact padToLen_length _ _
                · exact hcurL
              · dsimp only [nxtT]; split_ifs
                · exact padToLen_length _ _
                · exact hcurTL)
      have hfold : ∀ (m : Nat) (rem u : Word), rem.length = m →
          ∀ k : Nat,
            let st := evalIterState x Y Z (lenTerm.eval (ρFn u) (σFn u)) φ wStep.eval
              (ρFn u) (σFn u) (wBase.eval (ρFn u) (σFn u)) k
            let stT := evalIterTailAux x Y Z (lenTerm.eval (ρFn u) (σFn u))
              (outLen.eval (ρFn u) (σFn u)) φ wStep.eval tStep.eval
              (ρFn u) (σFn u) (wBase.eval (ρFn u) (σFn u)) (tBase.eval (ρFn u) (σFn u)) k
            sndWord ((List.replicate m true).foldl (fun a c => step c a u)
              (pairWord (pairWord rem (List.replicate k true))
                (pairWord (pairWord st.1 [st.2]) stT))) =
            let stFin := evalIterState x Y Z (lenTerm.eval (ρFn u) (σFn u)) φ wStep.eval
              (ρFn u) (σFn u) (wBase.eval (ρFn u) (σFn u)) (k + m)
            let stTFin := evalIterTailAux x Y Z (lenTerm.eval (ρFn u) (σFn u))
              (outLen.eval (ρFn u) (σFn u)) φ wStep.eval tStep.eval
              (ρFn u) (σFn u) (wBase.eval (ρFn u) (σFn u)) (tBase.eval (ρFn u) (σFn u)) (k + m)
            pairWord (pairWord stFin.1 [stFin.2]) stTFin := by
        intro m
        induction m with
        | zero => intro rem u _ k; simp
        | succ m ihm =>
            intro rem u hrem k
            cases rem with
            | nil => simp at hrem
            | cons c rs =>
                dsimp only
                rw [List.replicate_succ, List.foldl_cons]
                set st := evalIterState x Y Z (lenTerm.eval (ρFn u) (σFn u)) φ wStep.eval
                  (ρFn u) (σFn u) (wBase.eval (ρFn u) (σFn u)) k
                set stT := evalIterTailAux x Y Z (lenTerm.eval (ρFn u) (σFn u))
                  (outLen.eval (ρFn u) (σFn u)) φ wStep.eval tStep.eval
                  (ρFn u) (σFn u) (wBase.eval (ρFn u) (σFn u)) (tBase.eval (ρFn u) (σFn u)) k
                have hst : step true
                    (pairWord (pairWord (c :: rs) (List.replicate k true))
                      (pairWord (pairWord st.1 [st.2]) stT)) u =
                    pairWord (pairWord rs (List.replicate (k + 1) true))
                      (pairWord
                        (pairWord
                          (evalIterState x Y Z (lenTerm.eval (ρFn u) (σFn u)) φ wStep.eval
                            (ρFn u) (σFn u) (wBase.eval (ρFn u) (σFn u)) (k + 1)).1
                          [(evalIterState x Y Z (lenTerm.eval (ρFn u) (σFn u)) φ wStep.eval
                            (ρFn u) (σFn u) (wBase.eval (ρFn u) (σFn u)) (k + 1)).2])
                        (evalIterTailAux x Y Z (lenTerm.eval (ρFn u) (σFn u))
                          (outLen.eval (ρFn u) (σFn u)) φ wStep.eval tStep.eval
                          (ρFn u) (σFn u) (wBase.eval (ρFn u) (σFn u))
                          (tBase.eval (ρFn u) (σFn u)) (k + 1))) := by
                  simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                    Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons,
                    List.length_replicate, List.replicate_succ, evalIterState, evalIterTailAux]
                  split_ifs with hok <;> simp [hok, st, stT]
                rw [hst, ihm rs u (Nat.succ.inj hrem) (k + 1)]
                have hadd : k + 1 + m = k + (m + 1) := by omega
                rw [hadd]
      exact (core_snd_of (core_snd_of hloop)).of_eq fun u => by
        have hf := hfold (boundTerm.eval (ρFn u) (σFn u))
          (List.replicate (boundTerm.eval (ρFn u) (σFn u)) true) u List.length_replicate 0
        have hst0 : evalIterState x Y Z (lenTerm.eval (ρFn u) (σFn u)) φ wStep.eval
            (ρFn u) (σFn u) (wBase.eval (ρFn u) (σFn u)) 0 =
            (padToLen (wBase.eval (ρFn u) (σFn u)) (lenTerm.eval (ρFn u) (σFn u)), true) := rfl
        have hstT0 : evalIterTailAux x Y Z (lenTerm.eval (ρFn u) (σFn u))
            (outLen.eval (ρFn u) (σFn u)) φ wStep.eval tStep.eval
            (ρFn u) (σFn u) (wBase.eval (ρFn u) (σFn u)) (tBase.eval (ρFn u) (σFn u)) 0 =
            padToLen (tBase.eval (ρFn u) (σFn u)) (outLen.eval (ρFn u) (σFn u)) := rfl
        simp only [List.replicate_zero, hst0, hstT0, Nat.zero_add] at hf
        dsimp only [SOWit.eval]
        rw [hf, sndWord_pairWord]

/-- **Cook–Nguyen `V¹` `Σ^B_1` Witnessing in `BinaryMachine` `FP` (`V¹ → FP`):**
Every `V¹`-provable bounded string-existence theorem `∃Y ≤ t, φ(X₀, Y)` is witnessed by a
polynomial-time clocked `BinaryMachine` transducer `G : Word → Word` (`InBM_FP G`). -/
theorem v1_sigmaB1_witnessing_in_bm_fp (lenTerm : NumTerm) (φ : SigmaB0Form)
    (π : V1Proof [] [] [.bExStr 1 lenTerm φ]) :
    ∃ G : Word → Word,
      InBM_FP G ∧
      (∀ x : Word, (G x).length = lenTerm.eval (fun _ => 0) (singleStr x)) ∧
      (∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) := by
  let r := extractSOWitness π
  let w := r.1.1
  have hCore : CorePolyTimeFn (fun x : Word => w.1.eval (fun _ => 0) (singleStr x)) := by
    apply core_soWit_v1_eval w.1
    · intro _; exact core_const []
    · intro U
      dsimp only [singleStr]
      by_cases hU : U = 0
      · subst hU; exact core_id.of_eq fun _ => by simp
      · exact (core_const []).of_eq fun _ => by simp [hU]
  refine ⟨fun x => w.1.eval (fun _ => 0) (singleStr x),
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp hCore,
    fun x => by rw [SOWit.eval_length, w.2], fun x => ?_⟩
  rcases r.2 (fun _ => 0) (singleStr x) (fun _ h => by cases h) (fun _ h => by cases h) with h1 | h2
  · exact h1
  · exact False.elim h2

/-- Every language `L` that is `V¹`-provably defined (`ProvablyDefinesLang .v1 L`) is
decidable in polynomial time by a clocked `BinaryMachine` (`InBM_P L`). -/
theorem v1_provablyDefinesLang_to_inBM_P {L : Word → Bool}
    (hL : ProvablyDefinesLang .v1 L) : InBM_P L := by
  rcases hL with ⟨lenTerm, outTerm, φ, _, _, _, _, ⟨π⟩, hcorr⟩
  obtain ⟨G, hG_bm, hG_len, hG_sat⟩ := v1_sigmaB1_witnessing_in_bm_fp lenTerm φ π
  have hG_core : CorePolyTimeFn G := (corePolyTimeFn_iff_bmPolyTimeFn G).mpr hG_bm
  have hOut : CorePolyTimeFn (fun x : Word =>
      List.replicate (outTerm.eval (fun _ => 0) (singleStr x)) true) := by
    apply core_numTerm_eval outTerm
    · intro _; exact core_const []
    · intro U
      dsimp only [singleStr]
      by_cases hU : U = 0
      · subst hU; exact core_id.of_eq fun _ => by simp
      · exact (core_const []).of_eq fun _ => by simp [hU]
  have hBit : CorePolyTimeFn (fun x : Word => [L x]) :=
    (core_headBool (core_drop hG_core hOut)).of_eq fun x => by
      rw [List.length_replicate, ← lookup_eq_headD_drop, hcorr x (G x) (hG_len x) (hG_sat x)]
  exact (bmPolyTimeFn_singleton_iff_inBM_P L).mp ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hBit)

end PNP.SecondOrderBoundedArith
