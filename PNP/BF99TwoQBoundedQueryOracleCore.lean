/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HeytingFPBinaryBridge
import PNP.OptimalProofSystems
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Query-Bounded Oracle Machines, Finite-Alternation `PH`, and `DP` Structural Equivalences

This module establishes the concrete computational core for Harry Buhrman and Lance Fortnow,
*"Two Queries"*, *Journal of Computer and System Sciences* **59**(2):182–194 (October 1999),
`doi:10.1006/jcss.1999.1647`, built directly over physical clocked `BinaryMachine` polynomial-time
transducers (`PNP.HeytingFPBinaryBridge.CorePolyTimeFn ↔ BMPolyTimeFn`) and the concrete formula
satisfiability language `PNP.SATCertificate.satWord`.

## Main Components

1. **Concrete Polynomial-Time Computability and Padding (`Section 1`):**
   Defines `InP L := CorePolyTimeFn (fun x => [L x])` (proved equivalent to physical clocked
   `BinaryMachine` transducers via `inP_iff_bmPolyTimeFn` and subsuming `SATCertificate.InP`),
   Boolean combinators, unary length comparison (`leLen`, `eqLen`), and the left-padded
   1-delimiter codec (`pad1` / `unpad1` / `hasDelim`) in `CorePolyTimeFn`.
2. **Concrete Finite-Alternation Polynomial Hierarchy (`Section 2`):**
   Defines `InSigmaP k`, `InPiP k`, `InNP := InSigmaP 1`, `InCoNP := InPiP 1`, and `InPH`
   recursively with explicit polynomial witness-length bounds over self-delimiting `pairWord`,
   proves exact complement duality, downward closure under `CorePolyTimeFn` many-one reductions,
   closure under `∧`, `∨`, tagged disjoint union, and polynomial quantifier absorption, the
   upward collapse theorem (`ph_upward_collapse`), and concrete membership of `satWord ∈ InNP`
   and `unsatWord ∈ InCoNP` directly from `OptimalProofSystems.inNP_satWord`.
3. **Query-Bounded Adaptive and Parallel Oracle Machines (`Section 3`):**
   Defines explicit depth-`k` adaptive query trees (`AdaptiveOracleMachine k`, `InPQuery`,
   `InPQueryClass`) and `k`-query non-adaptive parallel machines (`ParallelOracleMachine k`,
   `InPParallelQuery`, `InPParallelQueryClass`), together with `InDP_over`, `InCoDP_over`,
   `InDP`, `InCoDP`, the Boolean hierarchy `InBH`, and concrete canonical languages `sat2Word`,
   `coSat2Word`, and `sat3Word`.
4. **Finite-Query Structural Equivalences (`Section 4`):**
   Proves `P^{A[1]} = P^{A_{||}[1]}` (`inPQuery1_iff_parallel1`),
   `P^{A_{||}[k]} ⊆ P^{A[k]}` (`inPParallelQuery_subset_adaptive`),
   `P^{Σ_k^P[1]} ⊆ DP(Σ_k^P) ∩ co-DP(Σ_k^P) ⊆ DP(Σ_k^P) ∪ co-DP(Σ_k^P) ⊆ P^{Σ_k^P_{||}[2]} ⊆ P^{Σ_k^P[2]}`,
   the 16-truth-table characterization `DP(Σ_k^P) = co-DP(Σ_k^P) ↔ P^{Σ_k^P_{||}[2]} = DP(Σ_k^P)`,
   `P^{Σ_k^P[1]} = P^{Σ_k^P_{||}[2]} ↔ P^{Σ_k^P[1]} = DP(Σ_k^P)`, and
   `P^{NP[1]} = P^{NP[2]} → P^{NP[1]} = P^{NP_{||}[2]} → DP = co-DP`.
-/

set_option autoImplicit false

namespace PNP.BF99

open PNP.HeytingRefutationLattice (Word pairWord unpairWord fstWord sndWord
  pairWord_length fstWord_pairWord sndWord_pairWord fstWord_length_le sndWord_length_le)
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Concrete Polynomial-Time Computability, Length Comparisons, and Delimiter Padding -/

/-- Concrete polynomial-time decidability: `L : Word → Bool` belongs to `InP` iff its 1-bit
indicator `fun x => [L x]` is computable in `CorePolyTimeFn` (equivalently by a clocked
`BinaryMachine.Program` transducer via `corePolyTimeFn_iff_bmPolyTimeFn`). -/
def InP (L : Word → Bool) : Prop :=
  CorePolyTimeFn (fun x => [L x])

/-- Exact equivalence between `InP L` and physical clocked `BinaryMachine` transducer
computability `BMPolyTimeFn (fun x => [L x])`. -/
theorem inP_iff_bmPolyTimeFn (L : Word → Bool) :
    InP L ↔ BMPolyTimeFn (fun x => [L x]) :=
  corePolyTimeFn_iff_bmPolyTimeFn (fun x => [L x])

/-- Every language decided by a clocked `BinaryMachine` Boolean decider (`SATCertificate.InP`)
belongs to `InP`. -/
theorem inP_of_satCertificate_inP {L : Word → Bool} (hL : PNP.SATCertificate.InP L) : InP L := by
  rcases hL with ⟨p, c, k, hp⟩
  exact bmDecider_to_coreWordExpr_polyTimeFn ⟨⟨p, c, k, hp⟩⟩

/-- Every `CorePolyTimeFn` has an explicit polynomial output-length upper bound. -/
theorem corePolyTimeFn_length_bound {f : Word → Word} (hf : CorePolyTimeFn f) :
    ∃ C D : Nat, ∀ x : Word, (f x).length ≤ C * (x.length + 1) ^ D := by
  rcases hf with ⟨w⟩
  exact ⟨w.coeff, w.deg, w.len_le⟩

/-- Extensionality for `InP`. -/
theorem inP_of_eq {L₁ L₂ : Word → Bool} (h₁ : InP L₁) (heq : ∀ x, L₁ x = L₂ x) : InP L₂ :=
  h₁.of_eq fun x => congrArg (fun b => [b]) (heq x)

/-- Constant Boolean languages belong to `InP`. -/
theorem inP_const (b : Bool) : InP (fun _ => b) :=
  core_const [b]

/-- `InP` is closed under precomposition with any `CorePolyTimeFn`. -/
theorem inP_comp {L : Word → Bool} {f : Word → Word} (hL : InP L) (hf : CorePolyTimeFn f) :
    InP (fun x => L (f x)) :=
  core_comp hL hf

/-- `InP` is closed under Boolean negation. -/
theorem inP_not {L : Word → Bool} (hL : InP L) : InP (fun x => !L x) := by
  refine (core_iteBool hL (core_const [false]) (core_const [true])).of_eq fun x => ?_
  cases h : L x <;> simp [h]

/-- `InP` is closed under Boolean conjunction. -/
theorem inP_and {L₁ L₂ : Word → Bool} (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => L₁ x && L₂ x) := by
  refine (core_iteBool h₁ h₂ (core_const [false])).of_eq fun x => ?_
  cases h : L₁ x <;> simp [h]

/-- `InP` is closed under Boolean disjunction. -/
theorem inP_or {L₁ L₂ : Word → Bool} (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => L₁ x || L₂ x) := by
  refine (core_iteBool h₁ (core_const [true]) h₂).of_eq fun x => ?_
  cases h : L₁ x <;> simp [h]

/-- `InP` is closed under Boolean exclusive-or. -/
theorem inP_xor {L₁ L₂ : Word → Bool} (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => xor (L₁ x) (L₂ x)) := by
  refine (core_iteBool h₁ (inP_not h₂) h₂).of_eq fun x => ?_
  cases h1 : L₁ x <;> cases h2 : L₂ x <;> simp [h1, h2]

/-- `InP` is closed under conditional branching on an `InP` guard. -/
theorem inP_ite {P L₁ L₂ : Word → Bool} (hP : InP P) (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => if P x then L₁ x else L₂ x) := by
  refine (core_iteBool hP h₁ h₂).of_eq fun x => ?_
  cases h : P x <;> simp [h]

/-- Word equality test `f x == g x` belongs to `InP` whenever `f` and `g` lie in `CorePolyTimeFn`. -/
theorem inP_eq_word {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    InP (fun x => f x == g x) :=
  core_eq hf hg

/-- Checking emptiness of `f x` belongs to `InP`. -/
theorem inP_isEmpty {f : Word → Word} (hf : CorePolyTimeFn f) :
    InP (fun x => (f x).isEmpty) :=
  core_isNil_of hf

/-- Reading the leading bit of `f x` (defaulting to `false`) belongs to `InP`. -/
theorem inP_headD_false {f : Word → Word} (hf : CorePolyTimeFn f) :
    InP (fun x => (f x).headD false) := by
  refine (core_ite (core_isNil_of hf) (core_const [false]) (core_comp core_headBit hf)).of_eq
    fun x => ?_
  cases h : f x <;> simp [h]

/-- Single step of dropping one element from `acc` per bit scanned in `xs`. -/
private def dropStep (_ : Bool) (acc _ : Word) : Word :=
  acc.tail

private theorem dropStep_core :
    CorePolyTimeFn (fun p =>
      dropStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
  core_tailW_of (core_fst_of core_snd)

private theorem foldl_dropStep (xs acc u : Word) :
    xs.foldl (fun a b => dropStep b a u) acc = acc.drop xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons b bs ih =>
      simp only [List.foldl_cons, List.length_cons]
      rw [ih]
      cases acc <;> simp [dropStep]

/-- Dropping `(f x).length` bits from `g x` is computable in `CorePolyTimeFn`. -/
theorem core_dropLen {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => (g x).drop (f x).length) := by
  obtain ⟨Cg, Dg, hglen⟩ := corePolyTimeFn_length_bound hg
  have hloop := core_loopBits_bounded hf hg dropStep_core
    (fun u acc => acc.length ≤ (g u).length) Cg Dg
    (fun _ => Nat.le_refl _)
    (fun u _ acc hle => ⟨le_trans hle (hglen u), by
      dsimp only [dropStep]; exact le_trans (by simp) hle⟩)
  exact hloop.of_eq fun x => foldl_dropStep (f x) (g x) x

/-- Length comparison `(f x).length ≤ (g x).length` is decidable in `InP`. -/
theorem inP_leLen {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    InP (fun x => decide ((f x).length ≤ (g x).length)) := by
  refine (inP_isEmpty (core_dropLen hg hf)).of_eq fun x => ?_
  have h : ((f x).drop (g x).length).isEmpty = decide ((f x).length ≤ (g x).length) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.isEmpty_iff_length_eq_zero, List.length_drop, decide_eq_true_eq]
    omega
  exact congrArg (fun b => [b]) h

/-- Length equality `(f x).length = (g x).length` is decidable in `InP`. -/
theorem inP_eqLen {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    InP (fun x => decide ((f x).length = (g x).length)) := by
  refine (inP_and (inP_leLen hf hg) (inP_leLen hg hf)).of_eq fun x => ?_
  by_cases h : (f x).length = (g x).length
  · simp [h]
  · simp only [h, decide_false]
    by_cases h1 : (f x).length ≤ (g x).length
    · have h2 : ¬ (g x).length ≤ (f x).length := by omega
      simp [h1, h2]
    · simp [h1]

/-- Polynomial length guard `(f x).length ≤ c * ((g x).length + 1) ^ d` is decidable in `InP`. -/
theorem inP_len_le_poly {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g)
    (c d : Nat) :
    InP (fun x => decide ((f x).length ≤ c * ((g x).length + 1) ^ d)) := by
  have hbud : CorePolyTimeFn (fun x => List.replicate (c * ((g x).length + 1) ^ d) true) :=
    core_comp (core_polyBudget c d) hg
  refine (inP_leLen hf hbud).of_eq fun x => ?_
  simp only [List.length_replicate]

/-- Left-padded 1-delimiter encoding of `w` to exact length `m + 1` (when `w.length ≤ m`):
`List.replicate (m - w.length) false ++ true :: w`. -/
def pad1 (m : Nat) (w : Word) : Word :=
  List.replicate (m - w.length) false ++ true :: w

/-- Strips leading `false` bits and the first `true` delimiter bit; returns `[]` if no `true`
delimiter appears. -/
def unpad1 : Word → Word
  | [] => []
  | false :: rest => unpad1 rest
  | true :: rest => rest

/-- Checks whether a word contains at least one `true` delimiter bit. -/
def hasDelim : Word → Bool
  | [] => false
  | false :: rest => hasDelim rest
  | true :: _ => true

/-- Exact bit-length of `pad1 m w` when `w.length ≤ m`. -/
theorem pad1_length {m : Nat} {w : Word} (hw : w.length ≤ m) :
    (pad1 m w).length = m + 1 := by
  simp only [pad1, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- `unpad1` is a left inverse to `pad1 m`. -/
@[simp] theorem unpad1_pad1 (m : Nat) (w : Word) : unpad1 (pad1 m w) = w := by
  unfold pad1
  generalize m - w.length = k
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, unpad1] using ih

/-- `hasDelim` always accepts `pad1 m w`. -/
@[simp] theorem hasDelim_pad1 (m : Nat) (w : Word) : hasDelim (pad1 m w) = true := by
  unfold pad1
  generalize m - w.length = k
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, hasDelim] using ih

/-- Whenever `hasDelim u = true`, `unpad1 u` is strictly shorter than `u`. -/
theorem unpad1_length_lt_of_hasDelim {u : Word} (hu : hasDelim u = true) :
    (unpad1 u).length < u.length := by
  induction u with
  | nil => simp [hasDelim] at hu
  | cons b rest ih =>
      cases b with
      | false =>
          have h := ih hu
          simp only [unpad1, List.length_cons]
          omega
      | true =>
          simp only [unpad1, List.length_cons]
          omega

/-- Single step of computing `(hasDelim, unpad1)` via bounded bit-folding. -/
private def unpadStep (_ : Bool) (acc _ : Word) : Word :=
  let seen := (fstWord acc).headD false
  let rem := sndWord acc
  if seen then acc
  else if rem.isEmpty then acc
  else if rem.headD false then pairWord [true] rem.tail
  else pairWord [false] rem.tail

private theorem unpadStep_core :
    CorePolyTimeFn (fun p =>
      unpadStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hseen : InP (fun p => (fstWord (fstWord (sndWord p))).headD false) :=
    inP_headD_false (core_fst_of hacc)
  have hrem : CorePolyTimeFn (fun p => sndWord (fstWord (sndWord p))) := core_snd_of hacc
  have hempty : InP (fun p => (sndWord (fstWord (sndWord p))).isEmpty) := inP_isEmpty hrem
  have hhd : InP (fun p => (sndWord (fstWord (sndWord p))).headD false) := inP_headD_false hrem
  refine (core_iteBool hseen hacc
    (core_iteBool hempty hacc
      (core_iteBool hhd
        (core_pair (core_const [true]) (core_tailW_of hrem))
        (core_pair (core_const [false]) (core_tailW_of hrem))))).of_eq fun p => ?_
  unfold unpadStep
  rfl

private theorem foldl_unpadStep_seen (xs rem u : Word) :
    xs.foldl (fun a b => unpadStep b a u) (pairWord [true] rem) = pairWord [true] rem := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.foldl_cons, unpadStep, fstWord_pairWord, List.headD_cons, ↓reduceIte]
      exact ih

private theorem foldl_unpadStep (xs rem u : Word) (h : rem.length ≤ xs.length) :
    xs.foldl (fun a b => unpadStep b a u) (pairWord [false] rem) =
      pairWord [hasDelim rem] (unpad1 rem) := by
  induction xs generalizing rem with
  | nil =>
      cases rem with
      | nil => rfl
      | cons _ _ => simp at h
  | cons b bs ih =>
      cases rem with
      | nil =>
          simp only [List.foldl_cons, unpadStep, fstWord_pairWord, sndWord_pairWord,
            List.headD_cons, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
          exact ih [] (Nat.zero_le _)
      | cons r rs =>
          cases r with
          | true =>
              simp only [List.foldl_cons, unpadStep, fstWord_pairWord, sndWord_pairWord,
                List.headD_cons, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
                List.tail_cons, hasDelim, unpad1]
              exact foldl_unpadStep_seen bs rs u
          | false =>
              simp only [List.foldl_cons, unpadStep, fstWord_pairWord, sndWord_pairWord,
                List.headD_cons, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
                List.tail_cons, hasDelim, unpad1]
              exact ih rs (by simp only [List.length_cons] at h; omega)

private theorem core_unpadPair :
    CorePolyTimeFn (fun x : Word => pairWord [hasDelim x] (unpad1 x)) := by
  have hloop := core_loopBits_bounded core_id
    (core_pair (core_const [false]) core_id) unpadStep_core
    (fun u acc => ∃ b rem, acc = pairWord [b] rem ∧ rem.length ≤ u.length) 4 1
    (fun u => ⟨false, u, rfl, Nat.le_refl _⟩)
    (fun u _ acc ⟨b, rem, hacc, hle⟩ => by
      subst hacc
      refine ⟨?_, ?_⟩
      · simp only [pairWord_length, List.length_singleton, Nat.pow_one]; omega
      · unfold unpadStep
        simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons]
        cases b with
        | true => exact ⟨true, rem, by simp, hle⟩
        | false =>
            cases rem with
            | nil => exact ⟨false, [], by simp, hle⟩
            | cons r rs =>
                cases r with
                | true =>
                    exact ⟨true, rs, by simp, by simp only [List.length_cons] at hle; omega⟩
                | false =>
                    exact ⟨false, rs, by simp, by simp only [List.length_cons] at hle; omega⟩)
  exact hloop.of_eq fun x => foldl_unpadStep x x x (Nat.le_refl _)

/-- `unpad1` is computable in `CorePolyTimeFn`. -/
theorem core_unpad1 : CorePolyTimeFn unpad1 :=
  (core_snd_of core_unpadPair).of_eq fun _ => sndWord_pairWord _ _

/-- `hasDelim` is decidable in `InP`. -/
theorem inP_hasDelim : InP hasDelim :=
  (core_fst_of core_unpadPair).of_eq fun _ => fstWord_pairWord _ _

/-! ## Section 2: Concrete Finite-Alternation Polynomial Hierarchy (`InSigmaP`, `InPiP`, `InPH`) -/

mutual
  /-- Concrete `k`-th existential level `Σ_k^P` of the Polynomial Hierarchy, grounded at `k = 0`
  in physical clocked `BinaryMachine` polynomial time `InP`. -/
  def InSigmaP : Nat → (Word → Bool) → Prop
    | 0, L => InP L
    | k + 1, L =>
        ∃ (R : Word → Bool) (c d : Nat), InPiP k R ∧
          ∀ x : Word, L x = true ↔
            ∃ w : Word, w.length ≤ c * (x.length + 1) ^ d ∧ R (pairWord x w) = true

  /-- Concrete `k`-th universal level `Π_k^P` of the Polynomial Hierarchy, grounded at `k = 0`
  in physical clocked `BinaryMachine` polynomial time `InP`. -/
  def InPiP : Nat → (Word → Bool) → Prop
    | 0, L => InP L
    | k + 1, L =>
        ∃ (R : Word → Bool) (c d : Nat), InSigmaP k R ∧
          ∀ x : Word, L x = true ↔
            ∀ w : Word, w.length ≤ c * (x.length + 1) ^ d → R (pairWord x w) = true
end

/-- Concrete `NP` (`Σ_1^P`). -/
abbrev InNP (L : Word → Bool) : Prop := InSigmaP 1 L

/-- Concrete `co-NP` (`Π_1^P`). -/
abbrev InCoNP (L : Word → Bool) : Prop := InPiP 1 L

/-- Concrete Polynomial Hierarchy `PH = ⋃ k, Σ_k^P`. -/
def InPH (L : Word → Bool) : Prop :=
  ∃ k : Nat, InSigmaP k L

/-- Extensionality for `InSigmaP` and `InPiP`. -/
theorem inSigmaP_of_eq {k : Nat} {L₁ L₂ : Word → Bool}
    (h₁ : InSigmaP k L₁) (heq : ∀ x, L₁ x = L₂ x) : InSigmaP k L₂ := by
  have hf : L₁ = L₂ := funext heq
  subst hf
  exact h₁

/-- Extensionality for `InPiP`. -/
theorem inPiP_of_eq {k : Nat} {L₁ L₂ : Word → Bool}
    (h₁ : InPiP k L₁) (heq : ∀ x, L₁ x = L₂ x) : InPiP k L₂ := by
  have hf : L₁ = L₂ := funext heq
  subst hf
  exact h₁

/-- Exact complement duality between `InSigmaP k` and `InPiP k`. -/
theorem inSigmaP_piP_compl_iff (k : Nat) :
    (∀ L : Word → Bool, InSigmaP k (fun x => !L x) ↔ InPiP k L) ∧
    (∀ L : Word → Bool, InPiP k (fun x => !L x) ↔ InSigmaP k L) := by
  induction k with
  | zero =>
      refine ⟨fun L => ⟨fun h => ?_, fun h => inP_not h⟩,
        fun L => ⟨fun h => ?_, fun h => inP_not h⟩⟩
      · exact (inP_not h).of_eq fun x => by simp
      · exact (inP_not h).of_eq fun x => by simp
  | succ k ih =>
      constructor
      · intro L
        constructor
        · rintro ⟨R, c, d, hR, hspec⟩
          refine ⟨fun z => !R z, c, d, (ih.1 R).mpr hR, fun x => ?_⟩
          have hs := hspec x
          constructor
          · intro hL w hw
            have hnot : ¬ (∃ w, w.length ≤ c * (x.length + 1) ^ d ∧ R (pairWord x w) = true) := by
              intro hex
              have hbang := hs.mpr hex
              simp [hL] at hbang
            cases hRw : R (pairWord x w) with
            | false => simp [hRw]
            | true => exact absurd ⟨w, hw, hRw⟩ hnot
          · intro hall
            cases hLx : L x with
            | true => rfl
            | false =>
                have hex : ∃ w, w.length ≤ c * (x.length + 1) ^ d ∧ R (pairWord x w) = true :=
                  hs.mp (by simp [hLx])
                rcases hex with ⟨w, hw, hRw⟩
                have hno := hall w hw
                simp [hRw] at hno
        · rintro ⟨R, c, d, hR, hspec⟩
          refine ⟨fun z => !R z, c, d, (ih.2 R).mpr hR, fun x => ?_⟩
          have hs := hspec x
          constructor
          · intro hbang
            have hLf : L x = false := by cases hLx : L x <;> simp_all
            have hnot : ¬ (∀ w, w.length ≤ c * (x.length + 1) ^ d → R (pairWord x w) = true) := by
              intro hall
              have hLt := hs.mpr hall
              simp [hLf] at hLt
            push Not at hnot
            rcases hnot with ⟨w, hw, hne⟩
            refine ⟨w, hw, ?_⟩
            cases hRw : R (pairWord x w) <;> simp_all
          · rintro ⟨w, hw, hRw⟩
            cases hLx : L x with
            | false => simp [hLx]
            | true =>
                have hRt := hs.mp hLx w hw
                simp [hRt] at hRw
      · intro L
        constructor
        · rintro ⟨R, c, d, hR, hspec⟩
          refine ⟨fun z => !R z, c, d, (ih.2 R).mpr hR, fun x => ?_⟩
          have hs := hspec x
          constructor
          · intro hL
            have hnot : ¬ (∀ w, w.length ≤ c * (x.length + 1) ^ d → R (pairWord x w) = true) := by
              intro hall
              have hbang := hs.mpr hall
              simp [hL] at hbang
            push Not at hnot
            rcases hnot with ⟨w, hw, hne⟩
            refine ⟨w, hw, ?_⟩
            cases hRw : R (pairWord x w) <;> simp_all
          · rintro ⟨w, hw, hRw⟩
            cases hLx : L x with
            | true => rfl
            | false =>
                have hRt := hs.mp (by simp [hLx]) w hw
                simp [hRt] at hRw
        · rintro ⟨R, c, d, hR, hspec⟩
          refine ⟨fun z => !R z, c, d, (ih.1 R).mpr hR, fun x => ?_⟩
          have hs := hspec x
          constructor
          · intro hbang w hw
            have hLf : L x = false := by cases hLx : L x <;> simp_all
            have hnot : ¬ (∃ w, w.length ≤ c * (x.length + 1) ^ d ∧ R (pairWord x w) = true) := by
              intro hex
              have hLt := hs.mpr hex
              simp [hLf] at hLt
            cases hRw : R (pairWord x w) with
            | false => simp [hRw]
            | true => exact absurd ⟨w, hw, hRw⟩ hnot
          · intro hall
            cases hLx : L x with
            | false => simp [hLx]
            | true =>
                rcases hs.mp hLx with ⟨w, hw, hRw⟩
                have hno := hall w hw
                simp [hRw] at hno

/-- Complement of a `Σ_k^P` language is in `Π_k^P`, and conversely. -/
theorem inSigmaP_compl_iff (k : Nat) (L : Word → Bool) :
    InSigmaP k (fun x => !L x) ↔ InPiP k L :=
  (inSigmaP_piP_compl_iff k).1 L

/-- Complement of a `Π_k^P` language is in `Σ_k^P`, and conversely. -/
theorem inPiP_compl_iff (k : Nat) (L : Word → Bool) :
    InPiP k (fun x => !L x) ↔ InSigmaP k L :=
  (inSigmaP_piP_compl_iff k).2 L

/-- Polynomial domination helper: `c * (C * (n + 1)^D + 1)^d ≤ c * (C + 1)^d * (n + 1)^(D * d)`. -/
theorem poly_comp_bound (c d C D n : Nat) :
    c * (C * (n + 1) ^ D + 1) ^ d ≤ (c * (C + 1) ^ d) * (n + 1) ^ (D * d) := by
  have h1 : 1 ≤ (n + 1) ^ D := Nat.one_le_pow D (n + 1) (Nat.succ_pos n)
  have hbase : C * (n + 1) ^ D + 1 ≤ (C + 1) * (n + 1) ^ D := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hpow : (C * (n + 1) ^ D + 1) ^ d ≤ ((C + 1) * (n + 1) ^ D) ^ d :=
    Nat.pow_le_pow_left hbase d
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  calc c * (C * (n + 1) ^ D + 1) ^ d
      ≤ c * ((C + 1) ^ d * (n + 1) ^ (D * d)) := Nat.mul_le_mul_left c hpow
    _ = (c * (C + 1) ^ d) * (n + 1) ^ (D * d) := (Nat.mul_assoc _ _ _).symm

/-- `InSigmaP k` and `InPiP k` are closed under `∧`, `∨`, and `CorePolyTimeFn` precomposition. -/
theorem inSigmaP_piP_closures (k : Nat) :
    (∀ {L₁ L₂ : Word → Bool}, InSigmaP k L₁ → InSigmaP k L₂ → InSigmaP k (fun x => L₁ x && L₂ x)) ∧
    (∀ {L₁ L₂ : Word → Bool}, InSigmaP k L₁ → InSigmaP k L₂ → InSigmaP k (fun x => L₁ x || L₂ x)) ∧
    (∀ {L : Word → Bool} {f : Word → Word}, InSigmaP k L → CorePolyTimeFn f →
      InSigmaP k (fun x => L (f x))) ∧
    (∀ {L₁ L₂ : Word → Bool}, InPiP k L₁ → InPiP k L₂ → InPiP k (fun x => L₁ x && L₂ x)) ∧
    (∀ {L₁ L₂ : Word → Bool}, InPiP k L₁ → InPiP k L₂ → InPiP k (fun x => L₁ x || L₂ x)) ∧
    (∀ {L : Word → Bool} {f : Word → Word}, InPiP k L → CorePolyTimeFn f →
      InPiP k (fun x => L (f x))) := by
  induction k with
  | zero =>
      refine ⟨fun h₁ h₂ => inP_and h₁ h₂, fun h₁ h₂ => inP_or h₁ h₂,
        fun hL hf => inP_comp hL hf, fun h₁ h₂ => inP_and h₁ h₂,
        fun h₁ h₂ => inP_or h₁ h₂, fun hL hf => inP_comp hL hf⟩
  | succ k ih =>
      rcases ih with ⟨hSand, hSor, hScomp, hPand, hPor, hPcomp⟩
      have hLiftP : ∀ {P : Word → Bool}, InP P → InPiP k P := by
        intro P hP
        clear hSand hSor hScomp hPand hPor hPcomp
        induction k generalizing P with
        | zero => exact hP
        | succ j ihj =>
            refine ⟨fun z => P (fstWord z), 0, 0, ?_, fun x => ?_⟩
            · rw [← inPiP_compl_iff]
              exact ihj (inP_not (inP_comp hP core_fst))
            · simp [fstWord_pairWord]
      have hAndS : ∀ {L₁ L₂ : Word → Bool},
          InSigmaP (k + 1) L₁ → InSigmaP (k + 1) L₂ →
            InSigmaP (k + 1) (fun x => L₁ x && L₂ x) := by
        rintro L₁ L₂ ⟨R₁, c₁, d₁, hR₁, hs₁⟩ ⟨R₂, c₂, d₂, hR₂, hs₂⟩
        let c := 2 * c₁ + c₂ + 1
        let d := max d₁ d₂
        let R (z : Word) : Bool :=
          decide ((fstWord (sndWord z)).length ≤ c₁ * ((fstWord z).length + 1) ^ d₁) &&
          decide ((sndWord (sndWord z)).length ≤ c₂ * ((fstWord z).length + 1) ^ d₂) &&
          R₁ (pairWord (fstWord z) (fstWord (sndWord z))) &&
          R₂ (pairWord (fstWord z) (sndWord (sndWord z)))
        have hR : InPiP k R := by
          have hg₁ : InP (fun z => decide ((fstWord (sndWord z)).length ≤
              c₁ * ((fstWord z).length + 1) ^ d₁)) :=
            inP_len_le_poly (core_fst_of core_snd) core_fst c₁ d₁
          have hg₂ : InP (fun z => decide ((sndWord (sndWord z)).length ≤
              c₂ * ((fstWord z).length + 1) ^ d₂)) :=
            inP_len_le_poly (core_snd_of core_snd) core_fst c₂ d₂
          have h1 := hPcomp hR₁ (core_pair core_fst (core_fst_of core_snd))
          have h2 := hPcomp hR₂ (core_pair core_fst (core_snd_of core_snd))
          exact hPand (hPand (hPand (hLiftP hg₁) (hLiftP hg₂)) h1) h2
        refine ⟨R, c, d, hR, fun x => ?_⟩
        constructor
        · intro hboth
          simp only [Bool.and_eq_true] at hboth
          rcases (hs₁ x).mp hboth.1 with ⟨w₁, hw₁, hr₁⟩
          rcases (hs₂ x).mp hboth.2 with ⟨w₂, hw₂, hr₂⟩
          have hnx : 1 ≤ x.length + 1 := Nat.succ_pos _
          have hd1 : (x.length + 1) ^ d₁ ≤ (x.length + 1) ^ d :=
            Nat.pow_le_pow_right hnx (le_max_left _ _)
          have hd2 : (x.length + 1) ^ d₂ ≤ (x.length + 1) ^ d :=
            Nat.pow_le_pow_right hnx (le_max_right _ _)
          have h1d : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow d _ hnx
          refine ⟨pairWord w₁ w₂, ?_, ?_⟩
          · rw [pairWord_length]
            have h1 : w₁.length ≤ c₁ * (x.length + 1) ^ d :=
              le_trans hw₁ (Nat.mul_le_mul_left c₁ hd1)
            have h2 : w₂.length ≤ c₂ * (x.length + 1) ^ d :=
              le_trans hw₂ (Nat.mul_le_mul_left c₂ hd2)
            dsimp only [c]
            simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
            omega
          · simp only [R, fstWord_pairWord, sndWord_pairWord, hw₁, hw₂, hr₁, hr₂,
              decide_true, Bool.and_self]
        · rintro ⟨w, _, hr⟩
          simp only [R, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
            decide_eq_true_eq] at hr
          rcases hr with ⟨⟨⟨hw₁, hw₂⟩, hr₁⟩, hr₂⟩
          simp only [Bool.and_eq_true]
          exact ⟨(hs₁ x).mpr ⟨fstWord w, hw₁, hr₁⟩, (hs₂ x).mpr ⟨sndWord w, hw₂, hr₂⟩⟩
      have hOrS : ∀ {L₁ L₂ : Word → Bool},
          InSigmaP (k + 1) L₁ → InSigmaP (k + 1) L₂ →
            InSigmaP (k + 1) (fun x => L₁ x || L₂ x) := by
        rintro L₁ L₂ ⟨R₁, c₁, d₁, hR₁, hs₁⟩ ⟨R₂, c₂, d₂, hR₂, hs₂⟩
        let c := max c₁ c₂ + 1
        let d := max d₁ d₂
        let g1 (z : Word) : Bool :=
          !(sndWord z).isEmpty && !((sndWord z).headD false) &&
          decide ((sndWord z).tail.length ≤ c₁ * ((fstWord z).length + 1) ^ d₁)
        let g2 (z : Word) : Bool :=
          !(sndWord z).isEmpty && (sndWord z).headD false &&
          decide ((sndWord z).tail.length ≤ c₂ * ((fstWord z).length + 1) ^ d₂)
        let R (z : Word) : Bool :=
          (g1 z && R₁ (pairWord (fstWord z) (sndWord z).tail)) ||
          (g2 z && R₂ (pairWord (fstWord z) (sndWord z).tail))
        have hR : InPiP k R := by
          have hg1 : InP g1 :=
            inP_and (inP_and (inP_not (inP_isEmpty core_snd)) (inP_not (inP_headD_false core_snd)))
              (inP_len_le_poly (core_tailW_of core_snd) core_fst c₁ d₁)
          have hg2 : InP g2 :=
            inP_and (inP_and (inP_not (inP_isEmpty core_snd)) (inP_headD_false core_snd))
              (inP_len_le_poly (core_tailW_of core_snd) core_fst c₂ d₂)
          have h1 := hPcomp hR₁ (core_pair core_fst (core_tailW_of core_snd))
          have h2 := hPcomp hR₂ (core_pair core_fst (core_tailW_of core_snd))
          exact hPor (hPand (hLiftP hg1) h1) (hPand (hLiftP hg2) h2)
        refine ⟨R, c, d, hR, fun x => ?_⟩
        have hnx : 1 ≤ x.length + 1 := Nat.succ_pos _
        have h1d : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow d _ hnx
        constructor
        · intro hor
          simp only [Bool.or_eq_true] at hor
          rcases hor with h1 | h2
          · rcases (hs₁ x).mp h1 with ⟨w, hw, hr⟩
            refine ⟨false :: w, ?_, ?_⟩
            · simp only [List.length_cons]
              have hd1 : (x.length + 1) ^ d₁ ≤ (x.length + 1) ^ d :=
                Nat.pow_le_pow_right hnx (le_max_left _ _)
              have hle : w.length ≤ max c₁ c₂ * (x.length + 1) ^ d :=
                le_trans hw (Nat.mul_le_mul (le_max_left _ _) hd1)
              dsimp only [c]; rw [Nat.add_mul, Nat.one_mul]; omega
            · simp [R, g1, fstWord_pairWord, sndWord_pairWord, hw, hr]
          · rcases (hs₂ x).mp h2 with ⟨w, hw, hr⟩
            refine ⟨true :: w, ?_, ?_⟩
            · simp only [List.length_cons]
              have hd2 : (x.length + 1) ^ d₂ ≤ (x.length + 1) ^ d :=
                Nat.pow_le_pow_right hnx (le_max_right _ _)
              have hle : w.length ≤ max c₁ c₂ * (x.length + 1) ^ d :=
                le_trans hw (Nat.mul_le_mul (le_max_right _ _) hd2)
              dsimp only [c]; rw [Nat.add_mul, Nat.one_mul]; omega
            · simp [R, g2, fstWord_pairWord, sndWord_pairWord, hw, hr]
        · rintro ⟨w, _, hr⟩
          simp only [R, g1, g2, fstWord_pairWord, sndWord_pairWord, Bool.or_eq_true,
            Bool.and_eq_true, decide_eq_true_eq] at hr
          rcases hr with ⟨⟨⟨_, _⟩, hw⟩, hr₁⟩ | ⟨⟨⟨_, _⟩, hw⟩, hr₂⟩
          · exact Bool.or_eq_true_iff.mpr (Or.inl ((hs₁ x).mpr ⟨w.tail, hw, hr₁⟩))
          · exact Bool.or_eq_true_iff.mpr (Or.inr ((hs₂ x).mpr ⟨w.tail, hw, hr₂⟩))
      have hCompS : ∀ {L : Word → Bool} {f : Word → Word},
          InSigmaP (k + 1) L → CorePolyTimeFn f → InSigmaP (k + 1) (fun x => L (f x)) := by
        rintro L f ⟨R, c, d, hR, hs⟩ hf
        obtain ⟨Cf, Df, hflen⟩ := corePolyTimeFn_length_bound hf
        let R' (z : Word) : Bool :=
          decide ((sndWord z).length ≤ c * ((f (fstWord z)).length + 1) ^ d) &&
          R (pairWord (f (fstWord z)) (sndWord z))
        have hR' : InPiP k R' := by
          have hg : InP (fun z => decide ((sndWord z).length ≤
              c * ((f (fstWord z)).length + 1) ^ d)) :=
            inP_len_le_poly core_snd (core_comp hf core_fst) c d
          have hrc := hPcomp hR (core_pair (core_comp hf core_fst) core_snd)
          exact hPand (hLiftP hg) hrc
        refine ⟨R', c * (Cf + 1) ^ d, Df * d, hR', fun x => ?_⟩
        constructor
        · intro hLx
          rcases (hs (f x)).mp hLx with ⟨w, hw, hr⟩
          refine ⟨w, le_trans hw (le_trans (Nat.mul_le_mul_left c
            (Nat.pow_le_pow_left (Nat.add_le_add_right (hflen x) 1) d))
            (poly_comp_bound c d Cf Df x.length)), ?_⟩
          simp [R', fstWord_pairWord, sndWord_pairWord, hw, hr]
        · rintro ⟨w, _, hr⟩
          simp only [R', fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
            decide_eq_true_eq] at hr
          exact (hs (f x)).mpr ⟨w, hr.1, hr.2⟩
      refine ⟨hAndS, hOrS, hCompS, ?_, ?_, ?_⟩
      · intro L₁ L₂ h₁ h₂
        rw [← inSigmaP_compl_iff] at h₁ h₂ ⊢
        exact inSigmaP_of_eq (hOrS h₁ h₂) fun x => by simp
      · intro L₁ L₂ h₁ h₂
        rw [← inSigmaP_compl_iff] at h₁ h₂ ⊢
        exact inSigmaP_of_eq (hAndS h₁ h₂) fun x => by simp
      · intro L f hL hf
        rw [← inSigmaP_compl_iff] at hL ⊢
        exact hCompS hL hf

/-- `InSigmaP k` is closed under conjunction. -/
theorem inSigmaP_and {k : Nat} {L₁ L₂ : Word → Bool}
    (h₁ : InSigmaP k L₁) (h₂ : InSigmaP k L₂) : InSigmaP k (fun x => L₁ x && L₂ x) :=
  (inSigmaP_piP_closures k).1 h₁ h₂

/-- `InSigmaP k` is closed under disjunction. -/
theorem inSigmaP_or {k : Nat} {L₁ L₂ : Word → Bool}
    (h₁ : InSigmaP k L₁) (h₂ : InSigmaP k L₂) : InSigmaP k (fun x => L₁ x || L₂ x) :=
  (inSigmaP_piP_closures k).2.1 h₁ h₂

/-- `InSigmaP k` is closed under `CorePolyTimeFn` many-one reductions. -/
theorem inSigmaP_comp {k : Nat} {L : Word → Bool} {f : Word → Word}
    (hL : InSigmaP k L) (hf : CorePolyTimeFn f) : InSigmaP k (fun x => L (f x)) :=
  (inSigmaP_piP_closures k).2.2.1 hL hf

/-- `InPiP k` is closed under conjunction. -/
theorem inPiP_and {k : Nat} {L₁ L₂ : Word → Bool}
    (h₁ : InPiP k L₁) (h₂ : InPiP k L₂) : InPiP k (fun x => L₁ x && L₂ x) :=
  (inSigmaP_piP_closures k).2.2.2.1 h₁ h₂

/-- `InPiP k` is closed under disjunction. -/
theorem inPiP_or {k : Nat} {L₁ L₂ : Word → Bool}
    (h₁ : InPiP k L₁) (h₂ : InPiP k L₂) : InPiP k (fun x => L₁ x || L₂ x) :=
  (inSigmaP_piP_closures k).2.2.2.2.1 h₁ h₂

/-- `InPiP k` is closed under `CorePolyTimeFn` many-one reductions. -/
theorem inPiP_comp {k : Nat} {L : Word → Bool} {f : Word → Word}
    (hL : InPiP k L) (hf : CorePolyTimeFn f) : InPiP k (fun x => L (f x)) :=
  (inSigmaP_piP_closures k).2.2.2.2.2 hL hf

/-- Every `Π_k^P` language lies in `Σ_{k+1}^P` (by adding a dummy length-`0` existential block). -/
theorem inPiP_subset_sigma_succ {k : Nat} {L : Word → Bool} (hL : InPiP k L) :
    InSigmaP (k + 1) L := by
  refine ⟨fun z => L (fstWord z), 0, 0, inPiP_comp hL core_fst, fun x => ?_⟩
  constructor
  · intro hx; exact ⟨[], by simp, by simp [fstWord_pairWord, hx]⟩
  · rintro ⟨_, _, h⟩; simpa [fstWord_pairWord] using h

/-- Every `Σ_k^P` language lies in `Π_{k+1}^P` (by adding a dummy length-`0` universal block). -/
theorem inSigmaP_subset_pi_succ {k : Nat} {L : Word → Bool} (hL : InSigmaP k L) :
    InPiP (k + 1) L := by
  rw [← inSigmaP_compl_iff]
  exact inPiP_subset_sigma_succ ((inPiP_compl_iff k L).mpr hL)

/-- Every `Σ_k^P` language lies in `Σ_{k+1}^P`. -/
theorem inSigmaP_mono_succ {k : Nat} {L : Word → Bool} (hL : InSigmaP k L) :
    InSigmaP (k + 1) L := by
  induction k generalizing L with
  | zero => exact inPiP_subset_sigma_succ hL
  | succ k ih =>
      rcases hL with ⟨R, c, d, hR, hspec⟩
      refine ⟨R, c, d, ?_, hspec⟩
      rw [← inSigmaP_compl_iff] at hR ⊢
      exact ih hR

/-- Every `Π_k^P` language lies in `Π_{k+1}^P`. -/
theorem inPiP_mono_succ {k : Nat} {L : Word → Bool} (hL : InPiP k L) :
    InPiP (k + 1) L := by
  rw [← inSigmaP_compl_iff] at hL ⊢
  exact inSigmaP_mono_succ hL

/-- Monotonicity of `Σ_k^P` across levels `j ≤ k`. -/
theorem inSigmaP_of_le {j k : Nat} (hjk : j ≤ k) {L : Word → Bool} (hL : InSigmaP j L) :
    InSigmaP k L := by
  induction hjk with
  | refl => exact hL
  | step _ ih => exact inSigmaP_mono_succ ih

/-- Monotonicity of `Π_k^P` across levels `j ≤ k`. -/
theorem inPiP_of_le {j k : Nat} (hjk : j ≤ k) {L : Word → Bool} (hL : InPiP j L) :
    InPiP k L := by
  induction hjk with
  | refl => exact hL
  | step _ ih => exact inPiP_mono_succ ih

/-- Every `Π_j^P` language lies in `Σ_k^P` whenever `j < k`. -/
theorem inPiP_subset_sigma_of_lt {j k : Nat} (hjk : j < k) {L : Word → Bool} (hL : InPiP j L) :
    InSigmaP k L :=
  inSigmaP_of_le hjk (inPiP_subset_sigma_succ hL)

/-- Every `Σ_j^P` language lies in `Π_k^P` whenever `j < k`. -/
theorem inSigmaP_subset_pi_of_lt {j k : Nat} (hjk : j < k) {L : Word → Bool} (hL : InSigmaP j L) :
    InPiP k L :=
  inPiP_of_le hjk (inSigmaP_subset_pi_succ hL)

/-- Constant Boolean languages belong to `InSigmaP k` and `InPiP k` for all `k`. -/
theorem inSigmaP_const (k : Nat) (b : Bool) : InSigmaP k (fun _ => b) :=
  inSigmaP_of_le (Nat.zero_le k) (inP_const b)

/-- Constant Boolean languages belong to `InPiP k` for all `k`. -/
theorem inPiP_const (k : Nat) (b : Bool) : InPiP k (fun _ => b) :=
  inPiP_of_le (Nat.zero_le k) (inP_const b)

/-- Every `InP` language lies in `InSigmaP k` for every `k`. -/
theorem inP_subset_sigmaP (k : Nat) {L : Word → Bool} (hL : InP L) : InSigmaP k L :=
  inSigmaP_of_le (Nat.zero_le k) hL

/-- Every `InP` language lies in `InPiP k` for every `k`. -/
theorem inP_subset_piP (k : Nat) {L : Word → Bool} (hL : InP L) : InPiP k L :=
  inPiP_of_le (Nat.zero_le k) hL

/-- Absorbing a polynomial-length existential quantifier block into `Σ_{k+1}^P`. -/
theorem inSigmaP_exists_poly {k : Nat} {R L : Word → Bool} {c d : Nat}
    (hR : InSigmaP (k + 1) R)
    (hspec : ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ c * (x.length + 1) ^ d ∧ R (pairWord x w) = true) :
    InSigmaP (k + 1) L := by
  rcases hR with ⟨Q, cQ, dQ, hQ, hQspec⟩
  let cB := 2 * c + 2 * cQ * (2 * c + 4) ^ dQ + 1
  let dB := max d (max 1 d * dQ)
  let Q' (z : Word) : Bool :=
    decide ((fstWord (sndWord z)).length ≤ c * ((fstWord z).length + 1) ^ d) &&
    decide ((sndWord (sndWord z)).length ≤
      cQ * ((pairWord (fstWord z) (fstWord (sndWord z))).length + 1) ^ dQ) &&
    Q (pairWord (pairWord (fstWord z) (fstWord (sndWord z))) (sndWord (sndWord z)))
  have hQ' : InPiP k Q' := by
    have hg1 : InP (fun z => decide ((fstWord (sndWord z)).length ≤
        c * ((fstWord z).length + 1) ^ d)) :=
      inP_len_le_poly (core_fst_of core_snd) core_fst c d
    have hg2 : InP (fun z => decide ((sndWord (sndWord z)).length ≤
        cQ * ((pairWord (fstWord z) (fstWord (sndWord z))).length + 1) ^ dQ)) :=
      inP_len_le_poly (core_snd_of core_snd) (core_pair core_fst (core_fst_of core_snd)) cQ dQ
    have hqc := inPiP_comp hQ
      (core_pair (core_pair core_fst (core_fst_of core_snd)) (core_snd_of core_snd))
    exact inPiP_and (inPiP_and (inP_subset_piP k hg1) (inP_subset_piP k hg2)) hqc
  refine ⟨Q', cB, dB, hQ', fun x => ?_⟩
  constructor
  · intro hLx
    rcases (hspec x).mp hLx with ⟨w, hw, hRw⟩
    rcases (hQspec (pairWord x w)).mp hRw with ⟨u, hu, hQu⟩
    have hnx : 1 ≤ x.length + 1 := Nat.succ_pos _
    have h1dB : 1 ≤ (x.length + 1) ^ dB := Nat.one_le_pow dB _ hnx
    have hm1 : 1 ≤ max 1 d := le_max_left _ _
    have hpw_le : (pairWord x w).length + 1 ≤ (2 * c + 4) * (x.length + 1) ^ max 1 d := by
      rw [pairWord_length]
      have hx1 : x.length + 1 ≤ (x.length + 1) ^ max 1 d := Nat.le_self_pow (by omega) _
      have hw1 : w.length ≤ c * (x.length + 1) ^ max 1 d :=
        le_trans hw (Nat.mul_le_mul_left c (Nat.pow_le_pow_right hnx (le_max_right _ _)))
      have h1m : 1 ≤ (x.length + 1) ^ max 1 d := Nat.one_le_pow _ _ hnx
      simp only [Nat.add_mul, Nat.mul_assoc]
      omega
    have hu_le : u.length ≤ cQ * (2 * c + 4) ^ dQ * (x.length + 1) ^ dB := by
      have h1 := Nat.pow_le_pow_left hpw_le dQ
      rw [Nat.mul_pow, ← Nat.pow_mul] at h1
      have h2 := Nat.mul_le_mul_left cQ h1
      rw [← Nat.mul_assoc] at h2
      exact le_trans hu (le_trans h2 (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hnx (le_max_right _ _))))
    have hw_le : w.length ≤ c * (x.length + 1) ^ dB :=
      le_trans hw (Nat.mul_le_mul_left c (Nat.pow_le_pow_right hnx (le_max_left _ _)))
    refine ⟨pairWord w u, ?_, ?_⟩
    · rw [pairWord_length]
      dsimp only [cB]
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hu_le ⊢
      omega
    · simp only [Q', fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hw, hu⟩, hQu⟩
  · rintro ⟨wu, _, hQ'wu⟩
    simp only [Q', fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
      decide_eq_true_eq] at hQ'wu
    rcases hQ'wu with ⟨⟨hw, hu⟩, hQu⟩
    exact (hspec x).mpr ⟨fstWord wu, hw, (hQspec (pairWord x (fstWord wu))).mpr ⟨sndWord wu, hu, hQu⟩⟩

/-- Absorbing a polynomial-length universal quantifier block into `Π_{k+1}^P`. -/
theorem inPiP_forall_poly {k : Nat} {R L : Word → Bool} {c d : Nat}
    (hR : InPiP (k + 1) R)
    (hspec : ∀ x : Word, L x = true ↔
      ∀ w : Word, w.length ≤ c * (x.length + 1) ^ d → R (pairWord x w) = true) :
    InPiP (k + 1) L := by
  rw [← inSigmaP_compl_iff] at hR ⊢
  refine inSigmaP_exists_poly (c := c) (d := d) hR fun x => ?_
  constructor
  · intro hbang
    have hLf : L x = false := by cases hLx : L x <;> simp_all
    have hnot : ¬ (∀ w, w.length ≤ c * (x.length + 1) ^ d → R (pairWord x w) = true) := by
      intro hall
      have hLt := (hspec x).mpr hall
      simp [hLf] at hLt
    push Not at hnot
    rcases hnot with ⟨w, hw, hne⟩
    refine ⟨w, hw, ?_⟩
    cases hRw : R (pairWord x w) <;> simp_all
  · rintro ⟨w, hw, hRw⟩
    cases hLx : L x with
    | false => simp
    | true =>
        have hRt := (hspec x).mp hLx w hw
        simp [hRt] at hRw

/-- Tagged disjoint union of two languages: `false :: w ↦ A w`, `true :: w ↦ B w`, `[] ↦ false`. -/
def taggedUnion (A B : Word → Bool) : Word → Bool
  | [] => false
  | false :: w => A w
  | true :: w => B w

/-- `InSigmaP k` is closed under tagged disjoint union `taggedUnion`. -/
theorem inSigmaP_taggedUnion {k : Nat} {A B : Word → Bool}
    (hA : InSigmaP k A) (hB : InSigmaP k B) : InSigmaP k (taggedUnion A B) := by
  let gA (z : Word) : Bool := !z.isEmpty && !(z.headD false)
  let gB (z : Word) : Bool := !z.isEmpty && z.headD false
  have hgA : InP gA := inP_and (inP_not (inP_isEmpty core_id)) (inP_not (inP_headD_false core_id))
  have hgB : InP gB := inP_and (inP_not (inP_isEmpty core_id)) (inP_headD_false core_id)
  have h1 := inSigmaP_and (inP_subset_sigmaP k hgA) (inSigmaP_comp hA core_tailW)
  have h2 := inSigmaP_and (inP_subset_sigmaP k hgB) (inSigmaP_comp hB core_tailW)
  refine inSigmaP_of_eq (inSigmaP_or h1 h2) fun z => ?_
  cases z with
  | nil => rfl
  | cons b w => cases b <;> simp [taggedUnion, gA, gB]

/-- **Polynomial Hierarchy Upward Collapse (`ph_upward_collapse`):**
For any `k ≥ 1`, if `Π_k^P ⊆ Σ_k^P` (equivalently `Σ_k^P = Π_k^P`), then every level `m ≥ k`
collapses to `Σ_k^P` and the entire Polynomial Hierarchy collapses to `Σ_k^P`. -/
theorem ph_upward_collapse {k : Nat} (hk : 1 ≤ k)
    (hcol : ∀ L : Word → Bool, InPiP k L → InSigmaP k L) :
    (∀ m : Nat, k ≤ m → ∀ L : Word → Bool,
      (InSigmaP m L ↔ InSigmaP k L) ∧ (InPiP m L ↔ InSigmaP k L)) ∧
    (∀ L : Word → Bool, InPH L ↔ InSigmaP k L) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hS_to_P : ∀ L : Word → Bool, InSigmaP (k' + 1) L → InPiP (k' + 1) L := by
    intro L hL
    have hnot : InPiP (k' + 1) (fun x => !L x) := (inPiP_compl_iff (k' + 1) L).mpr hL
    exact (inSigmaP_compl_iff (k' + 1) L).mp (hcol _ hnot)
  have hstep : ∀ d : Nat, ∀ L : Word → Bool,
      (InSigmaP (k' + 1 + d) L ↔ InSigmaP (k' + 1) L) ∧
      (InPiP (k' + 1 + d) L ↔ InSigmaP (k' + 1) L) := by
    intro d
    induction d with
    | zero =>
        intro L
        exact ⟨Iff.rfl, ⟨hcol L, hS_to_P L⟩⟩
    | succ d ih =>
        have hSsucc : ∀ L : Word → Bool, InSigmaP (k' + 1 + (d + 1)) L → InSigmaP (k' + 1) L := by
          intro L hL
          rcases hL with ⟨R, c, deg, hR, hspec⟩
          exact inSigmaP_exists_poly ((ih R).2.mp hR) hspec
        intro L
        refine ⟨⟨hSsucc L, fun hL => inSigmaP_of_le (by omega) hL⟩, ⟨fun hL => ?_, fun hL => ?_⟩⟩
        · have hnot : InSigmaP (k' + 1 + (d + 1)) (fun x => !L x) :=
            (inSigmaP_compl_iff _ L).mpr hL
          have hSk : InSigmaP (k' + 1) (fun x => !L x) := hSsucc _ hnot
          exact hcol L ((inSigmaP_compl_iff _ L).mp hSk)
        · exact inPiP_of_le (by omega) (hS_to_P L hL)
  refine ⟨fun m hm L => ?_, fun L => ⟨?_, fun hL => ⟨k' + 1, hL⟩⟩⟩
  · obtain ⟨d, rfl⟩ : ∃ d, m = k' + 1 + d := ⟨m - (k' + 1), by omega⟩
    exact hstep d L
  · rintro ⟨m, hm⟩
    by_cases hle : k' + 1 ≤ m
    · obtain ⟨d, rfl⟩ : ∃ d, m = k' + 1 + d := ⟨m - (k' + 1), by omega⟩
      exact (hstep d L).1.mp hm
    · exact inSigmaP_of_le (by omega) hm

/-- Membership of `f x` in a fixed finite list of constant words is decidable in `InP`. -/
private theorem inP_mem_const_words {f : Word → Word} (hf : CorePolyTimeFn f) (ws : List Word) :
    InP (fun x => ws.any (fun w => f x == w)) := by
  induction ws with
  | nil => exact inP_const false
  | cons w ws ih =>
      refine inP_of_eq (inP_or (inP_eq_word hf (core_const w)) ih) fun x => by
        simp [List.any_cons]

/-- Whether state `q` of `p` is a halting state when scanning `some true`. -/
private def isHaltingTrueState (p : BinaryMachine.Program) (q : Nat) : Bool :=
  match BinaryMachine.lookup p q (some true) with
  | some ins => ins.2 == 0
  | none => false

/-- Deciding whether a fixed `BinaryMachine.Program` halts with `some true` within
`c * (|x| + 1) ^ k` transitions lies in `InP`. -/
theorem inP_bm_evaluate_eq_some_true (p : BinaryMachine.Program) (c k : Nat) :
    InP (fun x : Word =>
      decide (BinaryMachine.evaluate p x (c * (x.length + 1) ^ k) = some true)) := by
  let accStates : List Word :=
    ((List.range p.length).filter (isHaltingTrueState p)).map (fun q => List.replicate q true)
  have hcfg := corePolyTimeFn_runBMConfig p c k
  have hst := inP_mem_const_words (core_fst_of hcfg) accStates
  have hhd := inP_eq_word (core_fst_of (core_snd_of (core_snd_of hcfg))) (core_const [true, true])
  refine inP_of_eq (inP_and hst hhd) fun x => ?_
  set cfg := (BinaryMachine.boundedRun p (c * (x.length + 1) ^ k) (BinaryMachine.initial x)).1
  have hfst : fstWord (encCfg cfg) = List.replicate cfg.1 true := by
    simp [encCfg]
  have hsnd : fstWord (sndWord (sndWord (encCfg cfg))) = encSym cfg.2.2.1 := by
    simp [encCfg]
  have heq_iff : (accStates.any (fun w => fstWord (encCfg cfg) == w) &&
      (fstWord (sndWord (sndWord (encCfg cfg))) == [true, true])) = true ↔
      BinaryMachine.evaluate p x (c * (x.length + 1) ^ k) = some true := by
    rw [hfst, hsnd, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
    have hsym_iff : encSym cfg.2.2.1 = [true, true] ↔ cfg.2.2.1 = some true := by
      cases cfg.2.2.1 with
      | none => simp [encSym]
      | some b => cases b <;> simp [encSym]
    rw [hsym_iff]
    constructor
    · rintro ⟨⟨w, hw, heqw⟩, hhead⟩
      simp only [accStates, List.mem_map, List.mem_filter, List.mem_range] at hw
      rcases hw with ⟨q, ⟨hqlt, hhalt⟩, rfl⟩
      have hqeq : cfg.1 = q := by
        have hlen := congrArg List.length (beq_iff_eq.mp heqw)
        simpa using hlen
      rw [BinaryMachine.evaluate, BinaryMachine.haltOutput, hqeq, hhead]
      unfold isHaltingTrueState at hhalt
      cases hlkp : BinaryMachine.lookup p q (some true) with
      | none => simp [hlkp] at hhalt
      | some ins =>
          simp only [hlkp, beq_iff_eq] at hhalt
          simp [hhalt]
    · intro hev
      unfold BinaryMachine.evaluate BinaryMachine.haltOutput at hev
      cases hlkp : BinaryMachine.lookup p cfg.1 cfg.2.2.1 with
      | none =>
          rw [hlkp] at hev
          simp at hev
      | some ins =>
          rw [hlkp, Option.bind_some] at hev
          split_ifs at hev with h0
          · refine ⟨⟨List.replicate cfg.1 true, ?_, beq_self_eq_true _⟩, hev⟩
            simp only [accStates, List.mem_map, List.mem_filter, List.mem_range]
            have hlt : cfg.1 < p.length := by
              unfold BinaryMachine.lookup at hlkp
              cases hrow : p[cfg.1]? with
              | none => simp [hrow] at hlkp
              | some _ => exact (List.getElem?_eq_some_iff.mp hrow).1
            refine ⟨cfg.1, ⟨hlt, ?_⟩, rfl⟩
            unfold isHaltingTrueState
            rw [← hev, hlkp]
            simp [h0]
  by_cases h : BinaryMachine.evaluate p x (c * (x.length + 1) ^ k) = some true
  · simp [h, heq_iff.mpr h]
  · simp only [h, decide_false]
    cases hb : (accStates.any (fun w => fstWord (encCfg cfg) == w) &&
        (fstWord (sndWord (sndWord (encCfg cfg))) == [true, true])) with
    | false => rfl
    | true => exact absurd (heq_iff.mp hb) h

/-- Canonical concrete Boolean formula satisfiability language `SAT`, backed directly by
`PNP.SATCertificate.satWord`. -/
abbrev satWord : Word → Bool := PNP.SATCertificate.satWord

/-- Canonical concrete Boolean formula unsatisfiability language `UNSAT`. -/
def unsatWord (x : Word) : Bool := !satWord x

/-- Helper packaging a fixed `BinaryMachine.Program` verifier into `InNP` without unfolding
large concrete program terms during `CorePolyTimeFn` synthesis. -/
private theorem inNP_of_bm_exact_len_succ (p : BinaryMachine.Program) (ct kt : Nat)
    (L : Word → Bool)
    (hspec : ∀ xs : Word, L xs = true ↔
      ∃ w : Word, w.length = xs.length + 1 ∧
        BinaryMachine.evaluate p (xs ++ w) (ct * ((xs ++ w).length + 1) ^ kt) = some true) :
    InNP L := by
  let R (z : Word) : Bool :=
    decide ((sndWord z).length = (fstWord z).length + 1) &&
    decide (BinaryMachine.evaluate p (fstWord z ++ sndWord z)
      (ct * ((fstWord z ++ sndWord z).length + 1) ^ kt) = some true)
  have hR : InP R := by
    have hlen : InP (fun z => decide ((sndWord z).length = (fstWord z).length + 1)) := by
      refine inP_of_eq (inP_eqLen core_snd (core_consBit_of core_fst true)) fun z => by
        simp [List.length_cons]
    have hev : InP (fun z => decide (BinaryMachine.evaluate p (fstWord z ++ sndWord z)
        (ct * ((fstWord z ++ sndWord z).length + 1) ^ kt) = some true)) :=
      inP_comp (inP_bm_evaluate_eq_some_true p ct kt) (core_append core_fst core_snd)
    exact inP_and hlen hev
  refine ⟨R, 1, 1, hR, fun xs => ?_⟩
  constructor
  · intro hL
    rcases (hspec xs).mp hL with ⟨w, hw, hev⟩
    refine ⟨w, by simpa using le_of_eq hw, ?_⟩
    simp only [R, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hw, hev⟩
  · rintro ⟨w, _, hRw⟩
    simp only [R, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at hRw
    exact (hspec xs).mpr ⟨w, hRw.1, hRw.2⟩

/-- `satWord` belongs to concrete `InNP` (`InSigmaP 1`), proved directly from the clocked
`BinaryMachine` SAT verifier `OptimalProofSystems.satNPBlock` and `corePolyTimeFn_runBMConfig`. -/
theorem satWord_inNP : InNP satWord := by
  refine inNP_of_bm_exact_len_succ
    (PNP.OptimalProofSystems.runBoolBlock PNP.OptimalProofSystems.satNPBlock)
    (PNP.OptimalProofSystems.satNPBlockCost * 3 ^ 7 + 10) 7 satWord fun xs => ?_
  set p := PNP.OptimalProofSystems.runBoolBlock PNP.OptimalProofSystems.satNPBlock
  set ct := PNP.OptimalProofSystems.satNPBlockCost * 3 ^ 7 + 10
  have hev : ∀ w : Word, w.length = xs.length + 1 →
      BinaryMachine.evaluate p (xs ++ w) (ct * ((xs ++ w).length + 1) ^ 7) =
        some (match PNP.SATCertificate.decodeFormula xs with
          | none => false
          | some ⟨n, f⟩ => f.eval (fun i => (PNP.BinaryCounter.value (w.take n)).testBit i.val)) := by
    intro w hw
    have hw' : w.length = 1 * (xs.length + 1) ^ 1 := by simpa using hw
    set ans := match PNP.SATCertificate.decodeFormula xs with
      | none => false
      | some ⟨n, f⟩ => f.eval (fun i => (PNP.BinaryCounter.value (w.take n)).testBit i.val)
    have hrun := PNP.OptimalProofSystems.runBoolBlock_eval
      PNP.OptimalProofSystems.satNPBlock_len_pos (x := xs ++ w)
      (fuel := PNP.OptimalProofSystems.satNPBlockCost * ((xs ++ w).length + 1) ^ 7) (ans := ans)
      (fun hi => by
        obtain ⟨tf, RF, htf, hex⟩ := PNP.OptimalProofSystems.satNPBlock_exec hi xs w hw'
        exact ⟨tf, ([], none, RF), by omega, hex⟩)
    have h1 : 1 ≤ ((xs ++ w).length + 1) ^ 7 := Nat.one_le_pow 7 _ (Nat.succ_pos _)
    have hct_ge : PNP.OptimalProofSystems.satNPBlockCost + 2 ≤ ct := by
      dsimp only [ct]
      have h37 : 1 ≤ 3 ^ 7 := by decide
      have hmul : PNP.OptimalProofSystems.satNPBlockCost ≤
          PNP.OptimalProofSystems.satNPBlockCost * 3 ^ 7 := Nat.le_mul_of_pos_right _ h37
      omega
    have hm : 1 + (PNP.OptimalProofSystems.satNPBlockCost * ((xs ++ w).length + 1) ^ 7 + 1) ≤
        ct * ((xs ++ w).length + 1) ^ 7 := by
      have hle := Nat.mul_le_mul_right (((xs ++ w).length + 1) ^ 7) hct_ge
      rw [Nat.add_mul] at hle
      omega
    exact PNP.OptimalProofSystems.evaluate_mono_fuel hm hrun
  constructor
  · intro hsat
    unfold satWord PNP.SATCertificate.satWord at hsat
    cases hd : PNP.SATCertificate.decodeFormula xs with
    | none => simp [hd] at hsat
    | some nf =>
        rcases nf with ⟨n, f⟩
        simp only [hd] at hsat
        obtain ⟨a, ha⟩ := (PNP.FiniteSearch.sat_iff_satisfiable f).mp hsat
        have hn_le : n ≤ xs.length := by
          have hxs := PNP.SATCertificate.decodeFormula_sound hd
          rw [hxs, PNP.SATCertificate.encodeFormula, List.length_append,
            PNP.SATCertificate.unary_length]
          omega
        let wBits : Word := List.ofFn a
        let w : Word := wBits ++ List.replicate (xs.length + 1 - n) false
        have hwlen : w.length = xs.length + 1 := by
          simp only [w, wBits, List.length_append, List.length_ofFn, List.length_replicate]
          omega
        refine ⟨w, hwlen, ?_⟩
        rw [hev w hwlen, hd]
        have htake : w.take n = wBits := by
          dsimp only [w, wBits]
          rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
        have hval : ∀ i : Fin n,
            (PNP.BinaryCounter.value (w.take n)).testBit i.val = a i := by
          intro i
          rw [htake, PNP.SATUniversalSearch.value_testBit_eq_getElem wBits i.val (by simp [wBits])]
          simp [wBits]
        have heval : f.eval (fun i => (PNP.BinaryCounter.value (w.take n)).testBit i.val) =
            f.eval a := congrArg f.eval (funext hval)
        dsimp only
        rw [heval, ha]
  · rintro ⟨w, hw, hevw⟩
    rw [hev w hw] at hevw
    cases hd : PNP.SATCertificate.decodeFormula xs with
    | none => simp [hd] at hevw
    | some nf =>
        rcases nf with ⟨n, f⟩
        simp only [hd, Option.some.injEq] at hevw
        unfold satWord PNP.SATCertificate.satWord
        rw [hd]
        exact (PNP.FiniteSearch.sat_iff_satisfiable f).mpr ⟨_, hevw⟩

/-- `unsatWord` belongs to concrete `InCoNP` (`InPiP 1`). -/
theorem unsatWord_inCoNP : InCoNP unsatWord :=
  (inPiP_compl_iff 1 satWord).mpr satWord_inNP

/-! ## Section 3: Concrete Query-Bounded Adaptive and Parallel Oracle Machines & `DP` / `BH` -/

/-- Explicit depth-`k` adaptive polynomial-time oracle machine making at most `k` adaptive
queries to a Boolean oracle, with every query map in `CorePolyTimeFn` (`↔ BMPolyTimeFn`)
and every leaf decision in `InP`. -/
inductive AdaptiveOracleMachine : Nat → Type
  | leaf (out : Word → Bool) (hout : InP out) : AdaptiveOracleMachine 0
  | query {k : Nat} (q : Word → Word) (hq : CorePolyTimeFn q)
      (onFalse onTrue : AdaptiveOracleMachine k) : AdaptiveOracleMachine (k + 1)

/-- Evaluates an `AdaptiveOracleMachine k` against oracle `A` on input `x`. -/
def AdaptiveOracleMachine.eval (A : Word → Bool) :
    {k : Nat} → AdaptiveOracleMachine k → Word → Bool
  | _, .leaf out _, x => out x
  | _, .query q _ onFalse onTrue, x =>
      if A (q x) then onTrue.eval A x else onFalse.eval A x

/-- Complements the final output of an `AdaptiveOracleMachine k` without adding queries. -/
def AdaptiveOracleMachine.negate : {k : Nat} → AdaptiveOracleMachine k → AdaptiveOracleMachine k
  | _, .leaf out hout => .leaf (fun x => !out x) (inP_not hout)
  | _, .query q hq onFalse onTrue => .query q hq onFalse.negate onTrue.negate

/-- `AdaptiveOracleMachine.negate` complements evaluation pointwise. -/
theorem AdaptiveOracleMachine.eval_negate (A : Word → Bool) {k : Nat}
    (M : AdaptiveOracleMachine k) (x : Word) :
    M.negate.eval A x = !M.eval A x := by
  induction M with
  | leaf out hout => rfl
  | query q hq onFalse onTrue ihF ihT =>
      simp only [negate, eval]
      cases A (q x) <;> simp [ihF, ihT]

/-- Lifts an `AdaptiveOracleMachine k` to `AdaptiveOracleMachine (k + 1)` by inserting a
dummy query whose branches are identical. -/
def AdaptiveOracleMachine.liftSucc {k : Nat} (M : AdaptiveOracleMachine k) :
    AdaptiveOracleMachine (k + 1) :=
  .query (fun _ => []) (core_const []) M M

/-- `AdaptiveOracleMachine.liftSucc` preserves evaluation pointwise. -/
theorem AdaptiveOracleMachine.eval_liftSucc (A : Word → Bool) {k : Nat}
    (M : AdaptiveOracleMachine k) (x : Word) :
    M.liftSucc.eval A x = M.eval A x := by
  simp only [liftSucc, eval]
  cases A [] <;> rfl

/-- Class `P^{A[k]}`: languages decided by an `AdaptiveOracleMachine k` with oracle `A`. -/
def InPQuery (k : Nat) (A L : Word → Bool) : Prop :=
  ∃ M : AdaptiveOracleMachine k, ∀ x : Word, M.eval A x = L x

/-- Class `P^{𝒞[k]}`: languages in `P^{A[k]}` for some oracle `A ∈ 𝒞`. -/
def InPQueryClass (k : Nat) (C : (Word → Bool) → Prop) (L : Word → Bool) : Prop :=
  ∃ A : Word → Bool, C A ∧ InPQuery k A L

/-- Explicit `k`-query non-adaptive (parallel / truth-table) polynomial-time oracle machine:
computes `k` queries `queries i x` in `CorePolyTimeFn` up front and evaluates a polynomial-time
post-processor `post v x` on the Boolean answer vector `v : Fin k → Bool`. -/
structure ParallelOracleMachine (k : Nat) where
  -- Polynomial-time query generator for each of the `k` parallel oracle slots.
  queries : Fin k → Word → Word
  -- Proof that every query map lies in `CorePolyTimeFn`.
  hqueries : ∀ i : Fin k, CorePolyTimeFn (queries i)
  -- Polynomial-time Boolean post-processor indexed by the `k`-bit oracle response vector.
  post : (Fin k → Bool) → Word → Bool
  -- Proof that every branch of the post-processor lies in `InP`.
  hpost : ∀ v : Fin k → Bool, InP (post v)

/-- Evaluates a `ParallelOracleMachine k` against oracle `A` on input `x`. -/
def ParallelOracleMachine.eval (A : Word → Bool) {k : Nat}
    (M : ParallelOracleMachine k) (x : Word) : Bool :=
  M.post (fun i => A (M.queries i x)) x

/-- Complements the output of a `ParallelOracleMachine k` without adding queries. -/
def ParallelOracleMachine.negate {k : Nat} (M : ParallelOracleMachine k) :
    ParallelOracleMachine k where
  queries := M.queries
  hqueries := M.hqueries
  post := fun v x => !M.post v x
  hpost := fun v => inP_not (M.hpost v)

/-- `ParallelOracleMachine.negate` complements evaluation pointwise. -/
theorem ParallelOracleMachine.eval_negate (A : Word → Bool) {k : Nat}
    (M : ParallelOracleMachine k) (x : Word) :
    M.negate.eval A x = !M.eval A x := rfl

/-- Class `P^{A_{||}[k]}`: languages decided by a `ParallelOracleMachine k` with oracle `A`. -/
def InPParallelQuery (k : Nat) (A L : Word → Bool) : Prop :=
  ∃ M : ParallelOracleMachine k, ∀ x : Word, M.eval A x = L x

/-- Class `P^{𝒞_{||}[k]}`: languages in `P^{A_{||}[k]}` for some oracle `A ∈ 𝒞`. -/
def InPParallelQueryClass (k : Nat) (C : (Word → Bool) → Prop) (L : Word → Bool) : Prop :=
  ∃ A : Word → Bool, C A ∧ InPParallelQuery k A L

/-- `P^{A[0]} = P` for every oracle `A`. -/
theorem inPQuery_zero_iff_inP (A L : Word → Bool) : InPQuery 0 A L ↔ InP L := by
  constructor
  · rintro ⟨M, hM⟩
    cases M with
    | leaf out hout => exact inP_of_eq hout hM
  · intro hL
    exact ⟨.leaf L hL, fun _ => rfl⟩

/-- `P^{A_{||}[0]} = P` for every oracle `A`. -/
theorem inPParallelQuery_zero_iff_inP (A L : Word → Bool) :
    InPParallelQuery 0 A L ↔ InP L := by
  constructor
  · rintro ⟨M, hM⟩
    refine inP_of_eq (M.hpost Fin.elim0) fun x => ?_
    have hvec : (fun i : Fin 0 => A (M.queries i x)) = Fin.elim0 := funext fun i => Fin.elim0 i
    have h := hM x
    unfold ParallelOracleMachine.eval at h
    rwa [hvec] at h
  · intro hL
    refine ⟨⟨Fin.elim0, fun i => Fin.elim0 i, fun _ => L, fun _ => hL⟩, fun _ => rfl⟩

/-- `P^{A[k]}` is closed under complement. -/
theorem inPQuery_compl {k : Nat} {A L : Word → Bool} (h : InPQuery k A L) :
    InPQuery k A (fun x => !L x) := by
  rcases h with ⟨M, hM⟩
  exact ⟨M.negate, fun x => by rw [M.eval_negate, hM x]⟩

/-- `P^{A_{||}[k]}` is closed under complement. -/
theorem inPParallelQuery_compl {k : Nat} {A L : Word → Bool} (h : InPParallelQuery k A L) :
    InPParallelQuery k A (fun x => !L x) := by
  rcases h with ⟨M, hM⟩
  exact ⟨M.negate, fun x => by rw [M.eval_negate, hM x]⟩

/-- `P^{𝒞[k]}` is closed under complement. -/
theorem inPQueryClass_compl {k : Nat} {C : (Word → Bool) → Prop} {L : Word → Bool}
    (h : InPQueryClass k C L) : InPQueryClass k C (fun x => !L x) := by
  rcases h with ⟨A, hA, hM⟩
  exact ⟨A, hA, inPQuery_compl hM⟩

/-- `P^{𝒞_{||}[k]}` is closed under complement. -/
theorem inPParallelQueryClass_compl {k : Nat} {C : (Word → Bool) → Prop} {L : Word → Bool}
    (h : InPParallelQueryClass k C L) : InPParallelQueryClass k C (fun x => !L x) := by
  rcases h with ⟨A, hA, hM⟩
  exact ⟨A, hA, inPParallelQuery_compl hM⟩

/-- Monotonicity of `InPQuery k A` in `k`. -/
theorem inPQuery_mono {j k : Nat} (hjk : j ≤ k) {A L : Word → Bool} (h : InPQuery j A L) :
    InPQuery k A L := by
  induction hjk with
  | refl => exact h
  | step _ ih =>
      rcases ih with ⟨M, hM⟩
      exact ⟨M.liftSucc, fun x => by rw [M.eval_liftSucc, hM x]⟩

/-- Compiles any `ParallelOracleMachine k` into an equivalent `AdaptiveOracleMachine k`. -/
def ParallelOracleMachine.toAdaptive :
    {k : Nat} → ParallelOracleMachine k → AdaptiveOracleMachine k
  | 0, M => .leaf (M.post Fin.elim0) (M.hpost Fin.elim0)
  | _ + 1, M =>
      let sub (b : Bool) : ParallelOracleMachine _ :=
        { queries := fun i => M.queries i.succ
          hqueries := fun i => M.hqueries i.succ
          post := fun v => M.post (Fin.cons b v)
          hpost := fun v => M.hpost (Fin.cons b v) }
      .query (M.queries 0) (M.hqueries 0) (sub false).toAdaptive (sub true).toAdaptive

/-- Compilation `ParallelOracleMachine.toAdaptive` preserves oracle evaluation exactly. -/
theorem ParallelOracleMachine.eval_toAdaptive (A : Word → Bool) :
    ∀ {k : Nat} (M : ParallelOracleMachine k) (x : Word),
      M.toAdaptive.eval A x = M.eval A x
  | 0, M, x => by
      simp only [toAdaptive, AdaptiveOracleMachine.eval, ParallelOracleMachine.eval]
      have hvec : (fun i : Fin 0 => A (M.queries i x)) = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [hvec]
  | k + 1, M, x => by
      simp only [toAdaptive, AdaptiveOracleMachine.eval]
      cases h0 : A (M.queries 0 x) with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [eval_toAdaptive A _ x]
          simp only [ParallelOracleMachine.eval]
          congr 1
          funext i
          refine Fin.cases ?_ (fun j => rfl) i
          exact h0.symm
      | true =>
          simp only [↓reduceIte]
          rw [eval_toAdaptive A _ x]
          simp only [ParallelOracleMachine.eval]
          congr 1
          funext i
          refine Fin.cases ?_ (fun j => rfl) i
          exact h0.symm

/-- Every `k`-query non-adaptive machine is simulated by a `k`-query adaptive machine:
`P^{A_{||}[k]} ⊆ P^{A[k]}`. -/
theorem inPParallelQuery_subset_adaptive {k : Nat} {A L : Word → Bool}
    (h : InPParallelQuery k A L) : InPQuery k A L := by
  rcases h with ⟨M, hM⟩
  exact ⟨M.toAdaptive, fun x => by rw [M.eval_toAdaptive, hM x]⟩

/-- Class-level inclusion `P^{𝒞_{||}[k]} ⊆ P^{𝒞[k]}`. -/
theorem inPParallelQueryClass_subset_adaptive {k : Nat} {C : (Word → Bool) → Prop}
    {L : Word → Bool} (h : InPParallelQueryClass k C L) : InPQueryClass k C L := by
  rcases h with ⟨A, hA, hM⟩
  exact ⟨A, hA, inPParallelQuery_subset_adaptive hM⟩

/-- Specifically, `P^{A_{||}[2]} ⊆ P^{A[2]}` and `P^{𝒞_{||}[2]} ⊆ P^{𝒞[2]}`. -/
theorem parallel2_subset_adaptive2 {C : (Word → Bool) → Prop} {L : Word → Bool}
    (h : InPParallelQueryClass 2 C L) : InPQueryClass 2 C L :=
  inPParallelQueryClass_subset_adaptive h

/-- **1-Query Equivalence (`P^{A[1]} = P^{A_{||}[1]}`):**
Making 1 adaptive query is identical to making 1 non-adaptive query. -/
theorem inPQuery1_iff_parallel1 (A L : Word → Bool) :
    InPQuery 1 A L ↔ InPParallelQuery 1 A L := by
  constructor
  · rintro ⟨M, hM⟩
    cases M with
    | query q hq onFalse onTrue =>
        cases onFalse with
        | leaf outF houtF =>
            cases onTrue with
            | leaf outT houtT =>
                refine ⟨⟨fun _ => q, fun _ => hq,
                  fun v => if v 0 then outT else outF,
                  fun v => by cases v 0 <;> assumption⟩, fun x => ?_⟩
                have h := hM x
                simp only [ParallelOracleMachine.eval]
                simp only [AdaptiveOracleMachine.eval] at h
                rw [← h]
                split_ifs <;> rfl
  · exact inPParallelQuery_subset_adaptive

/-- Class-level 1-query equivalence `P^{𝒞[1]} = P^{𝒞_{||}[1]}`. -/
theorem inPQueryClass1_iff_parallel1 (C : (Word → Bool) → Prop) (L : Word → Bool) :
    InPQueryClass 1 C L ↔ InPParallelQueryClass 1 C L := by
  constructor
  · rintro ⟨A, hA, hM⟩; exact ⟨A, hA, (inPQuery1_iff_parallel1 A L).mp hM⟩
  · rintro ⟨A, hA, hM⟩; exact ⟨A, hA, (inPQuery1_iff_parallel1 A L).mpr hM⟩

/-- Every `AdaptiveOracleMachine k` with a `Σ_j^P` oracle lies in `Σ_{j+1}^P` (and hence `Π_{j+1}^P`). -/
theorem adaptiveOracleMachine_eval_inSigmaP_succ {j : Nat} {A : Word → Bool} (hA : InSigmaP j A) :
    ∀ {k : Nat} (M : AdaptiveOracleMachine k), InSigmaP (j + 1) (M.eval A)
  | 0, .leaf out hout => inP_subset_sigmaP (j + 1) hout
  | _ + 1, .query q hq onFalse onTrue => by
      have hqS : InSigmaP (j + 1) (fun x => A (q x)) :=
        inSigmaP_mono_succ (inSigmaP_comp hA hq)
      have hqN : InSigmaP (j + 1) (fun x => !A (q x)) :=
        inPiP_subset_sigma_succ ((inPiP_compl_iff j _).mpr (inSigmaP_comp hA hq))
      have hT := adaptiveOracleMachine_eval_inSigmaP_succ hA onTrue
      have hF := adaptiveOracleMachine_eval_inSigmaP_succ hA onFalse
      refine inSigmaP_of_eq (inSigmaP_or (inSigmaP_and hqS hT) (inSigmaP_and hqN hF)) fun x => ?_
      simp only [AdaptiveOracleMachine.eval]
      cases A (q x) <;> simp

/-- Every `P^{Σ_j^P[k]}` language belongs to `Σ_{j+1}^P ∩ Π_{j+1}^P`. -/
theorem inPQueryClass_sigma_subset_sigma_pi_succ {j k : Nat} {L : Word → Bool}
    (h : InPQueryClass k (InSigmaP j) L) :
    InSigmaP (j + 1) L ∧ InPiP (j + 1) L := by
  rcases h with ⟨A, hA, M, hM⟩
  refine ⟨inSigmaP_of_eq (adaptiveOracleMachine_eval_inSigmaP_succ hA M) hM, ?_⟩
  rw [← inSigmaP_compl_iff]
  refine inSigmaP_of_eq (adaptiveOracleMachine_eval_inSigmaP_succ hA M.negate) fun x => ?_
  rw [M.eval_negate, hM x]

/-- Difference class `DP(𝒞) = { A ∧ ¬B | A, B ∈ 𝒞 }`. -/
def InDP_over (C : (Word → Bool) → Prop) (L : Word → Bool) : Prop :=
  ∃ A B : Word → Bool, C A ∧ C B ∧ ∀ x : Word, L x = (A x && !B x)

/-- Co-difference class `co-DP(𝒞) = { ¬A ∨ B | A, B ∈ 𝒞 }`. -/
def InCoDP_over (C : (Word → Bool) → Prop) (L : Word → Bool) : Prop :=
  ∃ A B : Word → Bool, C A ∧ C B ∧ ∀ x : Word, L x = (!A x || B x)

/-- Exact complement duality between `InDP_over C` and `InCoDP_over C`. -/
theorem inDP_over_compl_iff (C : (Word → Bool) → Prop) (L : Word → Bool) :
    InDP_over C (fun x => !L x) ↔ InCoDP_over C L := by
  constructor
  · rintro ⟨A, B, hA, hB, hspec⟩
    refine ⟨A, B, hA, hB, fun x => ?_⟩
    have hx := congrArg (fun b => !b) (hspec x)
    simpa [Bool.not_and, Bool.not_not] using hx
  · rintro ⟨A, B, hA, hB, hspec⟩
    refine ⟨A, B, hA, hB, fun x => ?_⟩
    dsimp only
    rw [hspec x]
    simp [Bool.not_or, Bool.not_not]

/-- Complement of a `co-DP(𝒞)` language is in `DP(𝒞)`, and conversely. -/
theorem inCoDP_over_compl_iff (C : (Word → Bool) → Prop) (L : Word → Bool) :
    InCoDP_over C (fun x => !L x) ↔ InDP_over C L := by
  have h := inDP_over_compl_iff C (fun x => !L x)
  simpa [Bool.not_not] using h.symm

/-- Concrete `DP = BH_2(NP)`. -/
abbrev InDP (L : Word → Bool) : Prop := InDP_over InNP L

/-- Concrete `co-DP = co-BH_2(NP)`. -/
abbrev InCoDP (L : Word → Bool) : Prop := InCoDP_over InNP L

/-- Boolean Hierarchy `BH_k(NP)` over concrete `InNP`:
`BH_0 = {∅}`, `BH_1 = NP`, `BH_{2m} = BH_{2m-1} \ NP`, `BH_{2m+1} = BH_{2m} ∪ NP`. -/
def InBH : Nat → (Word → Bool) → Prop
  | 0, L => ∀ x, L x = false
  | k + 1, L =>
      if k % 2 = 0 then
        ∃ B A : Word → Bool, InBH k B ∧ InNP A ∧ ∀ x, L x = (B x || A x)
      else
        ∃ B A : Word → Bool, InBH k B ∧ InNP A ∧ ∀ x, L x = (B x && !A x)

/-- Union of the Boolean Hierarchy `BH = ⋃ k, BH_k(NP)`. -/
def InBHUnion (L : Word → Bool) : Prop :=
  ∃ k : Nat, InBH k L

/-- `BH_1(NP) = NP`. -/
theorem inBH_one_iff (L : Word → Bool) : InBH 1 L ↔ InNP L := by
  constructor
  · rintro ⟨B, A, hB, hA, hspec⟩
    exact inSigmaP_of_eq hA fun x => by rw [hspec x, hB x, Bool.false_or]
  · intro hL
    exact ⟨fun _ => false, L, fun _ => rfl, hL, fun x => by simp⟩

/-- `BH_2(NP) = DP`. -/
theorem inBH_two_iff (L : Word → Bool) : InBH 2 L ↔ InDP L := by
  constructor
  · rintro ⟨B, A, hB, hA, hspec⟩
    exact ⟨B, A, (inBH_one_iff B).mp hB, hA, hspec⟩
  · rintro ⟨B, A, hB, hA, hspec⟩
    exact ⟨B, A, (inBH_one_iff B).mpr hB, hA, hspec⟩

/-- Concrete `SAT_2` (`x ∈ SAT ∧ y ∈ UNSAT`, canonical `DP = BH_2` language). -/
def sat2Word (z : Word) : Bool :=
  satWord (fstWord z) && unsatWord (sndWord z)

/-- Concrete `co-SAT_2` (`x ∈ UNSAT ∨ y ∈ SAT`, canonical `co-DP` language). -/
def coSat2Word (z : Word) : Bool :=
  unsatWord (fstWord z) || satWord (sndWord z)

/-- Concrete `SAT_3` (`(x ∈ SAT ∧ y ∈ UNSAT) ∨ z ∈ SAT`, canonical `BH_3` language). -/
def sat3Word (p : Word) : Bool :=
  (satWord (fstWord p) && unsatWord (fstWord (sndWord p))) || satWord (sndWord (sndWord p))

/-- `sat2Word` belongs to concrete `InDP`. -/
theorem sat2Word_inDP : InDP sat2Word :=
  ⟨fun z => satWord (fstWord z), fun z => satWord (sndWord z),
    inSigmaP_comp satWord_inNP core_fst, inSigmaP_comp satWord_inNP core_snd,
    fun _ => rfl⟩

/-- `coSat2Word` belongs to concrete `InCoDP`. -/
theorem coSat2Word_inCoDP : InCoDP coSat2Word :=
  ⟨fun z => satWord (fstWord z), fun z => satWord (sndWord z),
    inSigmaP_comp satWord_inNP core_fst, inSigmaP_comp satWord_inNP core_snd,
    fun _ => rfl⟩

/-- `sat3Word` belongs to `BH_3(NP)`. -/
theorem sat3Word_inBH3 : InBH 3 sat3Word := by
  refine ⟨fun p => satWord (fstWord p) && unsatWord (fstWord (sndWord p)),
    fun p => satWord (sndWord (sndWord p)), ?_,
    inSigmaP_comp satWord_inNP (core_snd_of core_snd), fun _ => rfl⟩
  rw [inBH_two_iff]
  exact ⟨fun p => satWord (fstWord p), fun p => satWord (fstWord (sndWord p)),
    inSigmaP_comp satWord_inNP core_fst, inSigmaP_comp satWord_inNP (core_fst_of core_snd),
    fun _ => rfl⟩

/-- `sat2Word` is decided by 2 parallel queries to `satWord`. -/
theorem sat2Word_inParallel2 : InPParallelQuery 2 satWord sat2Word := by
  let qs : Fin 2 → Word → Word := fun i => Fin.cases fstWord (fun _ => sndWord) i
  have hqs : ∀ i : Fin 2, CorePolyTimeFn (qs i) := fun i =>
    Fin.cases core_fst (fun _ => core_snd) i
  refine ⟨⟨qs, hqs, fun v _ => v 0 && !v 1, fun v => inP_const _⟩, fun z => rfl⟩

/-- `coSat2Word` is decided by 2 parallel queries to `satWord`. -/
theorem coSat2Word_inParallel2 : InPParallelQuery 2 satWord coSat2Word := by
  let qs : Fin 2 → Word → Word := fun i => Fin.cases fstWord (fun _ => sndWord) i
  have hqs : ∀ i : Fin 2, CorePolyTimeFn (qs i) := fun i =>
    Fin.cases core_fst (fun _ => core_snd) i
  refine ⟨⟨qs, hqs, fun v _ => !v 0 || v 1, fun v => inP_const _⟩, fun z => rfl⟩

/-- `sat3Word` is decided in `P^{NP[2]}` using 2 adaptive queries to an `NP` oracle
(Query 1 asks `y ∈ SAT`; if `true` Query 2 asks `z ∈ SAT`; if `false` Query 2 asks
`x ∈ SAT ∨ z ∈ SAT`). -/
theorem sat3Word_inAdaptive2 : InPQueryClass 2 InNP sat3Word := by
  let satOr (p : Word) : Bool := satWord (fstWord p) || satWord (sndWord p)
  have hsatOr : InNP satOr :=
    inSigmaP_or (inSigmaP_comp satWord_inNP core_fst) (inSigmaP_comp satWord_inNP core_snd)
  let O : Word → Bool := taggedUnion satWord satOr
  have hO : InNP O := inSigmaP_taggedUnion satWord_inNP hsatOr
  let q1 : Word → Word := fun p => false :: fstWord (sndWord p)
  let q2T : Word → Word := fun p => false :: sndWord (sndWord p)
  let q2F : Word → Word := fun p => true :: pairWord (fstWord p) (sndWord (sndWord p))
  have hq1 : CorePolyTimeFn q1 := core_consBit_of (core_fst_of core_snd) false
  have hq2T : CorePolyTimeFn q2T := core_consBit_of (core_snd_of core_snd) false
  have hq2F : CorePolyTimeFn q2F :=
    core_consBit_of (core_pair core_fst (core_snd_of core_snd)) true
  let M : AdaptiveOracleMachine 2 :=
    .query q1 hq1
      (.query q2F hq2F (.leaf (fun _ => false) (inP_const false))
        (.leaf (fun _ => true) (inP_const true)))
      (.query q2T hq2T (.leaf (fun _ => false) (inP_const false))
        (.leaf (fun _ => true) (inP_const true)))
  refine ⟨O, hO, M, fun p => ?_⟩
  simp only [M, AdaptiveOracleMachine.eval, O, q1, q2T, q2F, taggedUnion, satOr,
    fstWord_pairWord, sndWord_pairWord, sat3Word, unsatWord]
  cases satWord (fstWord p) <;> cases satWord (fstWord (sndWord p)) <;>
    cases satWord (sndWord (sndWord p)) <;> rfl

/-! ## Section 4: Finite-Query Structural Equivalences Between `P^{Σ_k^P[1]}`, `DP(Σ_k^P)`, and `P^{Σ_k^P_{||}[2]}` -/

/-- `InDP_over (InSigmaP k)` is closed under `InP`-guarded disjoint union (`if P x then L₁ x else L₂ x`). -/
theorem inDP_over_ite {k : Nat} {P L₁ L₂ : Word → Bool}
    (hP : InP P) (h₁ : InDP_over (InSigmaP k) L₁) (h₂ : InDP_over (InSigmaP k) L₂) :
    InDP_over (InSigmaP k) (fun x => if P x then L₁ x else L₂ x) := by
  rcases h₁ with ⟨A₁, B₁, hA₁, hB₁, hs₁⟩
  rcases h₂ with ⟨A₂, B₂, hA₂, hB₂, hs₂⟩
  have hPS := inP_subset_sigmaP k hP
  have hnPS := inP_subset_sigmaP k (inP_not hP)
  refine ⟨fun x => (P x && A₁ x) || (!P x && A₂ x),
    fun x => (P x && B₁ x) || (!P x && B₂ x),
    inSigmaP_or (inSigmaP_and hPS hA₁) (inSigmaP_and hnPS hA₂),
    inSigmaP_or (inSigmaP_and hPS hB₁) (inSigmaP_and hnPS hB₂),
    fun x => ?_⟩
  cases hPx : P x <;> simp [hPx, hs₁ x, hs₂ x]

/-- Every language in `P^{Σ_k^P[1]}` lies in `DP(Σ_k^P)` (by partitioning inputs in `P`
according to the 4 possible 1-bit post-processors `constFalse`, `constTrue`, `id`, `not`). -/
theorem query1_subset_dp_over {k : Nat} {L : Word → Bool}
    (h : InPQueryClass 1 (InSigmaP k) L) : InDP_over (InSigmaP k) L := by
  rcases h with ⟨A, hA, M, hM⟩
  cases M with
  | query q hq onFalse onTrue =>
      cases onFalse with
      | leaf outF houtF =>
          cases onTrue with
          | leaf outT houtT =>
              let A' (x : Word) : Bool :=
                (outF x && outT x) || (!outF x && outT x && A (q x)) || (outF x && !outT x)
              let B' (x : Word) : Bool :=
                outF x && !outT x && A (q x)
              have hqA := inSigmaP_comp hA hq
              have hA' : InSigmaP k A' :=
                inSigmaP_or
                  (inSigmaP_or (inP_subset_sigmaP k (inP_and houtF houtT))
                    (inSigmaP_and (inP_subset_sigmaP k (inP_and (inP_not houtF) houtT)) hqA))
                  (inP_subset_sigmaP k (inP_and houtF (inP_not houtT)))
              have hB' : InSigmaP k B' :=
                inSigmaP_and (inP_subset_sigmaP k (inP_and houtF (inP_not houtT))) hqA
              refine ⟨A', B', hA', hB', fun x => ?_⟩
              have hx := (hM x).symm
              simp only [AdaptiveOracleMachine.eval] at hx
              rw [hx]
              dsimp only [A', B']
              cases outF x <;> cases outT x <;> cases A (q x) <;> rfl

/-- Every language in `P^{Σ_k^P[1]}` lies in `DP(Σ_k^P) ∩ co-DP(Σ_k^P)`. -/
theorem query1_subset_dp_inter_codp_over {k : Nat} {L : Word → Bool}
    (h : InPQueryClass 1 (InSigmaP k) L) :
    InDP_over (InSigmaP k) L ∧ InCoDP_over (InSigmaP k) L :=
  ⟨query1_subset_dp_over h,
    (inDP_over_compl_iff (InSigmaP k) L).mp (query1_subset_dp_over (inPQueryClass_compl h))⟩

/-- Every language in `DP(Σ_k^P)` is decided by 2 parallel queries to `Σ_k^P`:
`DP(Σ_k^P) ⊆ P^{Σ_k^P_{||}[2]}`. -/
theorem dp_subset_parallel2_over {k : Nat} {L : Word → Bool}
    (h : InDP_over (InSigmaP k) L) : InPParallelQueryClass 2 (InSigmaP k) L := by
  rcases h with ⟨A, B, hA, hB, hspec⟩
  let O := taggedUnion A B
  have hO : InSigmaP k O := inSigmaP_taggedUnion hA hB
  let qs : Fin 2 → Word → Word :=
    fun i => Fin.cases (fun x => false :: x) (fun _ x => true :: x) i
  have hqs : ∀ i : Fin 2, CorePolyTimeFn (qs i) := fun i =>
    Fin.cases (core_consBit false) (fun _ => core_consBit true) i
  refine ⟨O, hO, ⟨qs, hqs, fun v _ => v 0 && !v 1, fun _ => inP_const _⟩, fun x => ?_⟩
  simp only [ParallelOracleMachine.eval, qs, O, taggedUnion, hspec x]
  rfl

/-- Every language in `co-DP(Σ_k^P)` is decided by 2 parallel queries to `Σ_k^P`:
`co-DP(Σ_k^P) ⊆ P^{Σ_k^P_{||}[2]}`. -/
theorem codp_subset_parallel2_over {k : Nat} {L : Word → Bool}
    (h : InCoDP_over (InSigmaP k) L) : InPParallelQueryClass 2 (InSigmaP k) L := by
  have hcompl : InDP_over (InSigmaP k) (fun x => !L x) := (inDP_over_compl_iff _ L).mpr h
  have hp := inPParallelQueryClass_compl (dp_subset_parallel2_over hcompl)
  rcases hp with ⟨A, hA, M, hM⟩
  exact ⟨A, hA, M, fun x => by simpa using hM x⟩

/-- Concrete `NP` instantiation: `DP ∪ co-DP ⊆ P^{NP_{||}[2]}`. -/
theorem dp_subset_parallel2 {L : Word → Bool} (h : InDP L) : InPParallelQueryClass 2 InNP L :=
  dp_subset_parallel2_over h

/-- Concrete `NP` instantiation: `co-DP ⊆ P^{NP_{||}[2]}`. -/
theorem codp_subset_parallel2 {L : Word → Bool} (h : InCoDP L) : InPParallelQueryClass 2 InNP L :=
  codp_subset_parallel2_over h

/-- Helper evaluating a 2-bit Boolean truth table specified by its 4 outputs. -/
private def tt2 (b00 b01 b10 b11 a b : Bool) : Bool :=
  match a, b with
  | false, false => b00
  | false, true => b01
  | true, false => b10
  | true, true => b11

/-- Every fixed 2-bit Boolean truth table evaluated on two `Σ_k^P` predicates lies in
`DP(Σ_k^P) ∪ co-DP(Σ_k^P)` (all 16 truth tables covered explicitly: `XOR(a, b) = (a ∨ b) ∧ ¬(a ∧ b)`
lies in `DP(Σ_k^P)`, and `XNOR(a, b) = ¬(a ∨ b) ∨ (a ∧ b)` lies in `co-DP(Σ_k^P)`). -/
theorem two_bit_tt_in_dp_or_codp {k : Nat} {A B : Word → Bool}
    (hA : InSigmaP k A) (hB : InSigmaP k B) (f : Bool → Bool → Bool) :
    InDP_over (InSigmaP k) (fun x => f (A x) (B x)) ∨
    InCoDP_over (InSigmaP k) (fun x => f (A x) (B x)) := by
  have hclose : ∀ {b00 b01 b10 b11 : Bool},
      f false false = b00 → f false true = b01 → f true false = b10 → f true true = b11 →
      ∀ (g : Bool → Bool → Bool),
        (∀ a b, tt2 b00 b01 b10 b11 a b = g a b) →
        ∀ x, f (A x) (B x) = g (A x) (B x) := by
    intro b00 b01 b10 b11 h00 h01 h10 h11 g hg x
    rw [← hg (A x) (B x)]
    cases A x <;> cases B x <;> simp only [tt2, h00, h01, h10, h11]
  cases h00 : f false false <;> cases h01 : f false true <;>
    cases h10 : f true false <;> cases h11 : f true true
  · exact Or.inl ⟨fun _ => false, fun _ => false, inSigmaP_const k false, inSigmaP_const k false,
      hclose h00 h01 h10 h11 (fun _ _ => false && !false) (by decide)⟩
  · exact Or.inl ⟨fun x => A x && B x, fun _ => false, inSigmaP_and hA hB, inSigmaP_const k false,
      hclose h00 h01 h10 h11 (fun a b => (a && b) && !false) (by decide)⟩
  · exact Or.inl ⟨A, B, hA, hB,
      hclose h00 h01 h10 h11 (fun a b => a && !b) (by decide)⟩
  · exact Or.inl ⟨A, fun _ => false, hA, inSigmaP_const k false,
      hclose h00 h01 h10 h11 (fun a _ => a && !false) (by decide)⟩
  · exact Or.inl ⟨B, A, hB, hA,
      hclose h00 h01 h10 h11 (fun a b => b && !a) (by decide)⟩
  · exact Or.inl ⟨B, fun _ => false, hB, inSigmaP_const k false,
      hclose h00 h01 h10 h11 (fun _ b => b && !false) (by decide)⟩
  · exact Or.inl ⟨fun x => A x || B x, fun x => A x && B x, inSigmaP_or hA hB, inSigmaP_and hA hB,
      hclose h00 h01 h10 h11 (fun a b => (a || b) && !(a && b)) (by decide)⟩
  · exact Or.inl ⟨fun x => A x || B x, fun _ => false, inSigmaP_or hA hB, inSigmaP_const k false,
      hclose h00 h01 h10 h11 (fun a b => (a || b) && !false) (by decide)⟩
  · exact Or.inr ⟨fun x => A x || B x, fun _ => false, inSigmaP_or hA hB, inSigmaP_const k false,
      hclose h00 h01 h10 h11 (fun a b => !(a || b) || false) (by decide)⟩
  · exact Or.inr ⟨fun x => A x || B x, fun x => A x && B x, inSigmaP_or hA hB, inSigmaP_and hA hB,
      hclose h00 h01 h10 h11 (fun a b => !(a || b) || (a && b)) (by decide)⟩
  · exact Or.inr ⟨B, fun _ => false, hB, inSigmaP_const k false,
      hclose h00 h01 h10 h11 (fun _ b => !b || false) (by decide)⟩
  · exact Or.inr ⟨B, A, hB, hA,
      hclose h00 h01 h10 h11 (fun a b => !b || a) (by decide)⟩
  · exact Or.inr ⟨A, fun _ => false, hA, inSigmaP_const k false,
      hclose h00 h01 h10 h11 (fun a _ => !a || false) (by decide)⟩
  · exact Or.inr ⟨A, B, hA, hB,
      hclose h00 h01 h10 h11 (fun a b => !a || b) (by decide)⟩
  · exact Or.inr ⟨fun x => A x && B x, fun _ => false, inSigmaP_and hA hB, inSigmaP_const k false,
      hclose h00 h01 h10 h11 (fun a b => !(a && b) || false) (by decide)⟩
  · exact Or.inr ⟨fun _ => false, fun _ => true, inSigmaP_const k false, inSigmaP_const k true,
      hclose h00 h01 h10 h11 (fun _ _ => !false || true) (by decide)⟩

/-- Helper encoding a 2-bit Boolean vector `Fin 2 → Bool`. -/
private def vec2 (b₀ b₁ : Bool) : Fin 2 → Bool :=
  Fin.cases b₀ (fun _ => b₁)

/-- **Exact `DP = co-DP` Parallel-Query Equivalence:**
`DP(Σ_k^P) = co-DP(Σ_k^P)` holds iff `P^{Σ_k^P_{||}[2]} = DP(Σ_k^P)`. -/
theorem dp_eq_codp_iff_parallel2_eq_dp_over (k : Nat) :
    (∀ L : Word → Bool, InDP_over (InSigmaP k) L ↔ InCoDP_over (InSigmaP k) L) ↔
    (∀ L : Word → Bool, InPParallelQueryClass 2 (InSigmaP k) L ↔ InDP_over (InSigmaP k) L) := by
  constructor
  · intro hsym L
    refine ⟨fun hpar => ?_, dp_subset_parallel2_over⟩
    rcases hpar with ⟨O, hO, M, hM⟩
    let Q₀ : Word → Bool := fun x => O (M.queries 0 x)
    let Q₁ : Word → Bool := fun x => O (M.queries 1 x)
    have hQ₀ : InSigmaP k Q₀ := inSigmaP_comp hO (M.hqueries 0)
    have hQ₁ : InSigmaP k Q₁ := inSigmaP_comp hO (M.hqueries 1)
    have htab (b00 b01 b10 b11 : Bool) :
        InDP_over (InSigmaP k) (fun x => tt2 b00 b01 b10 b11 (Q₀ x) (Q₁ x)) := by
      rcases two_bit_tt_in_dp_or_codp hQ₀ hQ₁ (tt2 b00 b01 b10 b11) with hd | hc
      · exact hd
      · exact (hsym _).mpr hc
    let p00 := M.post (vec2 false false)
    let p01 := M.post (vec2 false true)
    let p10 := M.post (vec2 true false)
    let p11 := M.post (vec2 true true)
    have hp00 : InP p00 := M.hpost _
    have hp01 : InP p01 := M.hpost _
    have hp10 : InP p10 := M.hpost _
    have hp11 : InP p11 := M.hpost _
    have hdp_tt : InDP_over (InSigmaP k)
        (fun x => tt2 (p00 x) (p01 x) (p10 x) (p11 x) (Q₀ x) (Q₁ x)) := by
      have step1 (b00 b01 b10 : Bool) :
          InDP_over (InSigmaP k) (fun x => tt2 b00 b01 b10 (p11 x) (Q₀ x) (Q₁ x)) := by
        rcases inDP_over_ite hp11 (htab b00 b01 b10 true) (htab b00 b01 b10 false) with
          ⟨A', B', hA', hB', hs'⟩
        exact ⟨A', B', hA', hB', fun x => by cases hp : p11 x <;> simpa [hp] using hs' x⟩
      have step2 (b00 b01 : Bool) :
          InDP_over (InSigmaP k) (fun x => tt2 b00 b01 (p10 x) (p11 x) (Q₀ x) (Q₁ x)) := by
        rcases inDP_over_ite hp10 (step1 b00 b01 true) (step1 b00 b01 false) with
          ⟨A', B', hA', hB', hs'⟩
        exact ⟨A', B', hA', hB', fun x => by cases hp : p10 x <;> simpa [hp] using hs' x⟩
      have step3 (b00 : Bool) :
          InDP_over (InSigmaP k) (fun x => tt2 b00 (p01 x) (p10 x) (p11 x) (Q₀ x) (Q₁ x)) := by
        rcases inDP_over_ite hp01 (step2 b00 true) (step2 b00 false) with
          ⟨A', B', hA', hB', hs'⟩
        exact ⟨A', B', hA', hB', fun x => by cases hp : p01 x <;> simpa [hp] using hs' x⟩
      rcases inDP_over_ite hp00 (step3 true) (step3 false) with ⟨A', B', hA', hB', hs'⟩
      exact ⟨A', B', hA', hB', fun x => by cases hp : p00 x <;> simpa [hp] using hs' x⟩
    rcases hdp_tt with ⟨A', B', hA', hB', hs'⟩
    refine ⟨A', B', hA', hB', fun x => ?_⟩
    rw [← hM x]
    have hvec : (fun i : Fin 2 => O (M.queries i x)) = vec2 (Q₀ x) (Q₁ x) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      fin_cases j
      rfl
    have heval : M.eval O x = tt2 (p00 x) (p01 x) (p10 x) (p11 x) (Q₀ x) (Q₁ x) := by
      unfold ParallelOracleMachine.eval
      rw [hvec]
      cases hq0 : Q₀ x <;> cases hq1 : Q₁ x <;> rfl
    rw [heval]
    exact hs' x
  · intro hpar L
    constructor
    · intro hdp
      have hcompl : InCoDP_over (InSigmaP k) (fun x => !L x) := (inCoDP_over_compl_iff _ L).mpr hdp
      have hdp_compl : InDP_over (InSigmaP k) (fun x => !L x) :=
        (hpar _).mp (codp_subset_parallel2_over hcompl)
      exact (inDP_over_compl_iff _ L).mp hdp_compl
    · intro hcodp
      exact (hpar L).mp (codp_subset_parallel2_over hcodp)

/-- **Exact `1`-vs-`2`-Parallel Collapse Characterization:**
`P^{Σ_k^P[1]} = P^{Σ_k^P_{||}[2]}` holds iff `P^{Σ_k^P[1]} = DP(Σ_k^P)`. -/
theorem query1_eq_parallel2_iff_query1_eq_dp_over (k : Nat) :
    (∀ L : Word → Bool, InPQueryClass 1 (InSigmaP k) L ↔ InPParallelQueryClass 2 (InSigmaP k) L) ↔
    (∀ L : Word → Bool, InPQueryClass 1 (InSigmaP k) L ↔ InDP_over (InSigmaP k) L) := by
  constructor
  · intro heq L
    exact ⟨query1_subset_dp_over, fun hdp => (heq L).mpr (dp_subset_parallel2_over hdp)⟩
  · intro hqdp
    have hsym : ∀ L : Word → Bool, InDP_over (InSigmaP k) L ↔ InCoDP_over (InSigmaP k) L := by
      intro L
      constructor
      · intro hdp
        exact (query1_subset_dp_inter_codp_over ((hqdp L).mpr hdp)).2
      · intro hcodp
        have hdp_c : InDP_over (InSigmaP k) (fun x => !L x) := (inDP_over_compl_iff _ L).mpr hcodp
        have hq_c : InPQueryClass 1 (InSigmaP k) (fun x => !L x) := (hqdp _).mpr hdp_c
        have hq : InPQueryClass 1 (InSigmaP k) L := by
          rcases inPQueryClass_compl hq_c with ⟨A, hA, M, hM⟩
          exact ⟨A, hA, M, fun x => by simpa using hM x⟩
        exact query1_subset_dp_over hq
    intro L
    exact (hqdp L).trans ((dp_eq_codp_iff_parallel2_eq_dp_over k).mp hsym L).symm

/-- `P^{Σ_k^P[1]} = P^{Σ_k^P_{||}[2]}` implies `DP(Σ_k^P) = co-DP(Σ_k^P)`. -/
theorem query1_eq_parallel2_imp_dp_eq_codp_over {k : Nat}
    (h : ∀ L : Word → Bool, InPQueryClass 1 (InSigmaP k) L ↔ InPParallelQueryClass 2 (InSigmaP k) L) :
    ∀ L : Word → Bool, InDP_over (InSigmaP k) L ↔ InCoDP_over (InSigmaP k) L := by
  have hdp := (query1_eq_parallel2_iff_query1_eq_dp_over k).mp h
  intro L
  exact ⟨fun hL => (query1_subset_dp_inter_codp_over ((hdp L).mpr hL)).2,
    fun hL => query1_subset_dp_over ((h L).mpr (codp_subset_parallel2_over hL))⟩

/-- `P^{Σ_k^P[1]} = P^{Σ_k^P[2]}` implies `P^{Σ_k^P[1]} = P^{Σ_k^P_{||}[2]}` and
`DP(Σ_k^P) = co-DP(Σ_k^P)`. -/
theorem adaptive1_eq_adaptive2_imp_parallel2_and_dp_over {k : Nat}
    (h : ∀ L : Word → Bool, InPQueryClass 1 (InSigmaP k) L ↔ InPQueryClass 2 (InSigmaP k) L) :
    (∀ L : Word → Bool, InPQueryClass 1 (InSigmaP k) L ↔ InPParallelQueryClass 2 (InSigmaP k) L) ∧
    (∀ L : Word → Bool, InDP_over (InSigmaP k) L ↔ InCoDP_over (InSigmaP k) L) := by
  have hpar : ∀ L : Word → Bool,
      InPQueryClass 1 (InSigmaP k) L ↔ InPParallelQueryClass 2 (InSigmaP k) L := by
    intro L
    exact ⟨fun h1 => dp_subset_parallel2_over (query1_subset_dp_over h1),
      fun h2 => (h L).mpr (inPParallelQueryClass_subset_adaptive h2)⟩
  exact ⟨hpar, query1_eq_parallel2_imp_dp_eq_codp_over hpar⟩

/-- Concrete `NP` instantiation: `P^{NP[1]} = P^{NP[2]} → P^{NP[1]} = P^{NP_{||}[2]} ∧ DP = co-DP`. -/
theorem adaptive1_eq_adaptive2_imp_dp_eq_codp
    (h : ∀ L : Word → Bool, InPQueryClass 1 InNP L ↔ InPQueryClass 2 InNP L) :
    (∀ L : Word → Bool, InPQueryClass 1 InNP L ↔ InPParallelQueryClass 2 InNP L) ∧
    (∀ L : Word → Bool, InDP L ↔ InCoDP L) :=
  adaptive1_eq_adaptive2_imp_parallel2_and_dp_over h

end PNP.BF99

