/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ParisWilkieAC0FregeIndependence

/-!
# Cook–Nguyen Second-Order Bounded Arithmetic Core (`V⁰ ⊆ VTC⁰ ⊆ VNC¹ ⊆ V¹`)

This module mechanizes the two-sorted bounded-arithmetic hierarchy of Cook and Nguyen (2010,
Chapters V–IX) over the shared two-sorted syntax (`NumTerm`, `SigmaB0Form`, `SigmaB1Form`,
`V0Proof`, `V0SigmaB1Proof`) of `PNP.ParisWilkieAC0FregeCore` and
`PNP.ParisWilkieAC0FregeIndependence`. All definitions and proofs are constructive and
choice-free (`[propext, Quot.sound]`).

## Main Components

1. **Gentzen Two-Sorted `V⁰` Core (`V0ExtProof`) & Verified Propositional Reflection:**
   - Extends `V0Proof` with standard Gentzen fresh-eigenvariable rules for bounded quantifiers
     (`bAllR`, `bExL`) and `Σ^B_0`-induction (`ind`), proves soundness (`v0ExtProof_sound`),
     and provides a constructive verified propositional tableau compiler (`buildV0ExtPropTab`)
     producing explicit `V0ExtProof` derivations for arbitrary propositional schemas.
2. **Pure `Σ^B_0` Modular Binary Arithmetic (`binSuccForm`, `carryForm`, `binSumBit`, `binLeForm`):**
   - Formalizes fixed-width `w`-bit carry-lookahead binary addition (`AC⁰`-definable via
     `carryForm`), modular successor, binary ordering, and power-of-2 predicates in `SigmaB0Form`,
     with both standard-model semantics and explicit syntactic `V0ExtProof` proofs of the group
     laws, cancellation, half-adder and 3-to-2 carry-save adder (CSA) identities, and order laws.
3. **Unified Two-Sorted Sequent Calculi for `VTC⁰`, `VNC¹`, and `V¹`:**
   - `VTC0Proof`: `V⁰` + `Σ^B_0`-Comprehension + **`NUMONES`** (`numOnesForm`: table of `w`-bit
     binary prefix counts `cnt(i) = #{j < i | j ∈ X}` for `0 ≤ i ≤ n`).
   - `VNC1Proof`: `V⁰` + `Σ^B_0`-Comprehension + **`BFV`** (`bfvForm`: layered balanced binary
     circuit / formula evaluation of depth `O(log a)` with static arithmetic fan-in-2 wiring).
   - `V1Proof`: `V⁰` + `Σ^B_0`-Comprehension + **`MCV`** (`mcvForm`: Boolean DAG circuit value)
     and **`Σ^B_1-IND`** (`indSigmaB1`), including a syntactic derivation of `MCV` from
     `Σ^B_1-IND`.
4. **Classic Syntactic Theorems of `VTC⁰` (`Parity`, `Majority`, and `PHP`):**
   - Explicit syntactic `VTC0Proof` derivations of running-parity prefix comprehension
     (`vtc0_proves_parity_comprehension`, targeting the exact `isParityPrefixForm` proved
     independent of `V⁰` in `PNP.ParisWilkieAC0FregeIndependence`), majority
     (`vtc0_proves_majority`), and the relational Pigeonhole Principle `PHP_n^{n+1}`
     (`vtc0_proves_php`) via `NUMONES` double-counting.
5. **Soundness & Syntactic Theory Inclusions (`V⁰ ⊆ VTC⁰ ⊆ VNC¹ ⊆ V¹`):**
   - Proves standard-model soundness (`vtc0_sound`, `vnc1_sound`, `v1_sound`) and syntactic
     embeddings `v0_to_vtc0`, `vtc0_to_vnc1` (deriving `NUMONES` inside `VNC¹` via a 6-phase
     4-to-2 carry-save binary merge tree evaluated by `BFV`), and `vnc1_to_v1` (compiling
     balanced `BFV` circuits into reverse-topological `MCV` DAG circuits).
-/

namespace PNP.SecondOrderBoundedArith

open PNP.ParisWilkieAC0FregeIndependence

/-! ## Section 1: `NumTerm` / `SigmaB0Form` Builders, `V0ExtProof`, & Propositional Reflection -/

/-- Encode a concrete natural number literal `k : Nat` as a `NumTerm`. -/
def numConst : Nat → NumTerm
  | 0 => .zero
  | 1 => .one
  | k + 2 => .add (numConst (k + 1)) .one

/-- Semantic evaluation of `numConst k` is always `k`. -/
@[simp] theorem numConst_evalLen (ρ L : Nat → Nat) : ∀ k : Nat, (numConst k).evalLen ρ L = k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      dsimp only [numConst, NumTerm.evalLen]
      rw [numConst_evalLen ρ L (k + 1)]

/-- Semantic evaluation of `numConst k` in a two-sorted assignment `(ρ, σ)` is `k`. -/
@[simp] theorem numConst_eval (ρ : Nat → Nat) (σ : Nat → Word) (k : Nat) :
    (numConst k).eval ρ σ = k :=
  numConst_evalLen ρ _ k

/-- `numConst k` contains no number variables (`maxVar = 0`). -/
@[simp] theorem numConst_maxVar : ∀ k : Nat, (numConst k).maxVar = 0
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      dsimp only [numConst, NumTerm.maxVar]
      rw [numConst_maxVar (k + 1)]; rfl

/-- `numConst k` contains no string variables (`hasStrVar Y = false`). -/
@[simp] theorem numConst_hasStrVar (Y : Nat) : ∀ k : Nat, (numConst k).hasStrVar Y = false
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      dsimp only [numConst, NumTerm.hasStrVar]
      rw [numConst_hasStrVar Y (k + 1)]; rfl

/-- Doubling term `2 * t` represented as `t + t`. -/
def numDouble (t : NumTerm) : NumTerm := .add t t

/-- Successor term `t + 1`. -/
def numSucc (t : NumTerm) : NumTerm := .add t .one

/-- Sixth power `t^6` as a pure `NumTerm`. -/
def numPow6 (t : NumTerm) : NumTerm :=
  let t2 := .mul t t
  let t3 := .mul t2 t
  .mul t3 t3

/-- Semantic evaluation of `numPow6 t` equals `(t.eval ρ σ) ^ 6`. -/
theorem numPow6_eval (ρ : Nat → Nat) (σ : Nat → Word) (t : NumTerm) :
    (numPow6 t).eval ρ σ = (t.eval ρ σ) ^ 6 := by
  dsimp only [numPow6, NumTerm.eval, NumTerm.evalLen]
  set v := t.evalLen ρ (fun X => (σ X).length)
  rw [show v ^ 6 = (v * v * v) * (v * v * v) by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]]

/-- `numPow6 t` has the same `maxVar` as `t`. -/
@[simp] theorem numPow6_maxVar (t : NumTerm) : (numPow6 t).maxVar = t.maxVar := by
  simp [numPow6, NumTerm.maxVar]

/-- `numPow6 t` references string variable `Y` iff `t` does. -/
@[simp] theorem numPow6_hasStrVar (Y : Nat) (t : NumTerm) :
    (numPow6 t).hasStrVar Y = t.hasStrVar Y := by
  simp [numPow6, NumTerm.hasStrVar]

/-- Ternary Boolean majority `(a ∧ b) ∨ ((a ⊕ b) ∧ c)` in `SigmaB0Form`. -/
def majForm (a b c : SigmaB0Form) : SigmaB0Form :=
  .or (.and a b) (.and (a.xorForm b) c)

/-- Semantic evaluation of `majForm`. -/
@[simp] theorem satSigmaB0_majForm (ρ : Nat → Nat) (σ : Nat → Word) (a b c : SigmaB0Form) :
    satSigmaB0 ρ σ (majForm a b c) =
      ((satSigmaB0 ρ σ a && satSigmaB0 ρ σ b) ||
        (xor (satSigmaB0 ρ σ a) (satSigmaB0 ρ σ b) && satSigmaB0 ρ σ c)) := by
  simp [majForm, satSigmaB0]

/-- Conjunction of a list of `SigmaB0Form`s. -/
def andListForm : List SigmaB0Form → SigmaB0Form
  | [] => .const true
  | [φ] => φ
  | φ :: fs => .and φ (andListForm fs)

/-- Disjunction of a list of `SigmaB0Form`s. -/
def orListForm : List SigmaB0Form → SigmaB0Form
  | [] => .const false
  | [φ] => φ
  | φ :: fs => .or φ (orListForm fs)

/-- Decidable check for whether a `SigmaB0Form` contains no `.mem` string-bit atoms (pure first-sort
arithmetic + Boolean connectives + bounded number quantifiers). -/
def isArithOnly : SigmaB0Form → Bool
  | .eq _ _ | .le _ _ | .lt _ _ | .const _ => true
  | .mem _ _ => false
  | .neg φ => isArithOnly φ
  | .and φ ψ | .or φ ψ => isArithOnly φ && isArithOnly ψ
  | .bAll _ _ φ | .bEx _ _ φ => isArithOnly φ

/-- Evaluate a `SigmaB0Form` with `isArithOnly = true` using only number and string-length
environments `(ρ, L)`, independent of string bit contents. -/
def satArithOnly (ρ L : Nat → Nat) : SigmaB0Form → Bool
  | .eq t₁ t₂ => decide (t₁.evalLen ρ L = t₂.evalLen ρ L)
  | .le t₁ t₂ => decide (t₁.evalLen ρ L ≤ t₂.evalLen ρ L)
  | .lt t₁ t₂ => decide (t₁.evalLen ρ L < t₂.evalLen ρ L)
  | .mem _ _ => false
  | .const b => b
  | .neg φ => !satArithOnly ρ L φ
  | .and φ ψ => satArithOnly ρ L φ && satArithOnly ρ L ψ
  | .or φ ψ => satArithOnly ρ L φ || satArithOnly ρ L ψ
  | .bAll x b φ => (List.range (b.evalLen ρ L)).all fun i => satArithOnly (updateEnv ρ x i) L φ
  | .bEx x b φ => (List.range (b.evalLen ρ L)).any fun i => satArithOnly (updateEnv ρ x i) L φ

/-- Exact semantic agreement between `satSigmaB0` and `satArithOnly` on `isArithOnly` formulas. -/
theorem satSigmaB0_eq_satArithOnly (σ : Nat → Word) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat), isArithOnly φ = true →
      satSigmaB0 ρ σ φ = satArithOnly ρ (fun X => (σ X).length) φ
  | .eq _ _, _, _ | .le _ _, _, _ | .lt _ _, _, _ | .const _, _, _ => rfl
  | .mem _ _, _, h => by simp [isArithOnly] at h
  | .neg φ, ρ, h => by
      dsimp only [satSigmaB0, satArithOnly]
      rw [satSigmaB0_eq_satArithOnly σ φ ρ h]
  | .and φ ψ, ρ, h => by
      simp only [isArithOnly, Bool.and_eq_true] at h
      dsimp only [satSigmaB0, satArithOnly]
      rw [satSigmaB0_eq_satArithOnly σ φ ρ h.1, satSigmaB0_eq_satArithOnly σ ψ ρ h.2]
  | .or φ ψ, ρ, h => by
      simp only [isArithOnly, Bool.and_eq_true] at h
      dsimp only [satSigmaB0, satArithOnly]
      rw [satSigmaB0_eq_satArithOnly σ φ ρ h.1, satSigmaB0_eq_satArithOnly σ ψ ρ h.2]
  | .bAll x b φ, ρ, h => by
      dsimp only [satSigmaB0, satArithOnly, NumTerm.eval]
      congr 1; funext i
      exact satSigmaB0_eq_satArithOnly σ φ (updateEnv ρ x i) h
  | .bEx x b φ, ρ, h => by
      dsimp only [satSigmaB0, satArithOnly, NumTerm.eval]
      congr 1; funext i
      exact satSigmaB0_eq_satArithOnly σ φ (updateEnv ρ x i) h

/-- Maximum number variable occurring in a `SigmaB1Form`. -/
def sigmaB1MaxVar : SigmaB1Form → Nat
  | .s0 φ => φ.maxVar
  | .bExStr _ t φ => max t.maxVar φ.maxVar

/-- Maximum number variable across a list of `SigmaB0Form`s. -/
def listMaxVar : List SigmaB0Form → Nat
  | [] => 0
  | φ :: fs => max φ.maxVar (listMaxVar fs)

/-- Every member of `fs` has `maxVar ≤ listMaxVar fs`. -/
theorem mem_maxVar_le_listMaxVar : ∀ {fs : List SigmaB0Form} {φ : SigmaB0Form},
    φ ∈ fs → φ.maxVar ≤ listMaxVar fs
  | [], _, h => by cases h
  | _ :: fs, φ, h => by
      rcases List.mem_cons.mp h with rfl | hr
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (mem_maxVar_le_listMaxVar hr) (Nat.le_max_right _ _)

/-- Maximum number variable across a list of `SigmaB1Form`s. -/
def listS1MaxVar : List SigmaB1Form → Nat
  | [] => 0
  | δ :: ds => max (sigmaB1MaxVar δ) (listS1MaxVar ds)

/-- Every member of `ds` has `sigmaB1MaxVar ≤ listS1MaxVar ds`. -/
theorem mem_maxVar_le_listS1MaxVar : ∀ {ds : List SigmaB1Form} {δ : SigmaB1Form},
    δ ∈ ds → sigmaB1MaxVar δ ≤ listS1MaxVar ds
  | [], _, h => by cases h
  | _ :: ds, δ, h => by
      rcases List.mem_cons.mp h with rfl | hr
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (mem_maxVar_le_listS1MaxVar hr) (Nat.le_max_right _ _)

/-- Maximum number variable across a length-declaration context `L : List (Nat × NumTerm)`. -/
def lenCtxMaxVar : List (Nat × NumTerm) → Nat
  | [] => 0
  | p :: ps => max p.2.maxVar (lenCtxMaxVar ps)

/-- Every entry `p ∈ L` has `p.2.maxVar ≤ lenCtxMaxVar L`. -/
theorem mem_maxVar_le_lenCtxMaxVar : ∀ {L : List (Nat × NumTerm)} {p : Nat × NumTerm},
    p ∈ L → p.2.maxVar ≤ lenCtxMaxVar L
  | [], _, h => by cases h
  | _ :: ps, p, h => by
      rcases List.mem_cons.mp h with rfl | hr
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (mem_maxVar_le_lenCtxMaxVar hr) (Nat.le_max_right _ _)

/-- `NumTerm.substNum` preserves absence of string variable `Y` when neither `t` nor `s`
references `Y`. -/
theorem numTerm_hasStrVar_substNum (Y x : Nat) (s : NumTerm) (hs : s.hasStrVar Y = false) :
    ∀ t : NumTerm, t.hasStrVar Y = false → (t.substNum x s).hasStrVar Y = false
  | .var y, _ => by dsimp only [NumTerm.substNum]; split_ifs <;> [exact hs; rfl]
  | .zero, _ | .one, _ => rfl
  | .len _, h => h
  | .add t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [NumTerm.substNum, NumTerm.hasStrVar,
        numTerm_hasStrVar_substNum Y x s hs t₁ h.1, numTerm_hasStrVar_substNum Y x s hs t₂ h.2,
        Bool.or_self]
  | .mul t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [NumTerm.substNum, NumTerm.hasStrVar,
        numTerm_hasStrVar_substNum Y x s hs t₁ h.1, numTerm_hasStrVar_substNum Y x s hs t₂ h.2,
        Bool.or_self]

/-- `NumTerm.mapVar` preserves `hasStrVar Y`. -/
theorem numTerm_hasStrVar_mapVar (Y : Nat) (ren : Nat → Nat) :
    ∀ t : NumTerm, (t.mapVar ren).hasStrVar Y = t.hasStrVar Y
  | .var _ | .zero | .one | .len _ => rfl
  | .add t₁ t₂ => by
      dsimp only [NumTerm.mapVar, NumTerm.hasStrVar]
      rw [numTerm_hasStrVar_mapVar Y ren t₁, numTerm_hasStrVar_mapVar Y ren t₂]
  | .mul t₁ t₂ => by
      dsimp only [NumTerm.mapVar, NumTerm.hasStrVar]
      rw [numTerm_hasStrVar_mapVar Y ren t₁, numTerm_hasStrVar_mapVar Y ren t₂]

/-- `SigmaB0Form.freshen` preserves `hasStrVar Y`. -/
theorem sigmaB0_hasStrVar_freshen (Y : Nat) :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat),
      (φ.freshen ren next).1.hasStrVar Y = φ.hasStrVar Y
  | .eq t₁ t₂, ren, _ | .le t₁ t₂, ren, _ | .lt t₁ t₂, ren, _ => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar]
      rw [numTerm_hasStrVar_mapVar, numTerm_hasStrVar_mapVar]
  | .mem t _, ren, _ => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar]
      rw [numTerm_hasStrVar_mapVar]
  | .const _, _, _ => rfl
  | .neg φ, ren, next => sigmaB0_hasStrVar_freshen Y φ ren next
  | .and φ ψ, ren, next => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar]
      rw [sigmaB0_hasStrVar_freshen Y φ ren next, sigmaB0_hasStrVar_freshen Y ψ ren _]
  | .or φ ψ, ren, next => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar]
      rw [sigmaB0_hasStrVar_freshen Y φ ren next, sigmaB0_hasStrVar_freshen Y ψ ren _]
  | .bAll x b φ, ren, next | .bEx x b φ, ren, next => by
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.hasStrVar]
      rw [numTerm_hasStrVar_mapVar,
        sigmaB0_hasStrVar_freshen Y φ (updateEnv ren x next) (next + 1)]

/-- `SigmaB0Form.substNum` preserves absence of string variable `Y`. -/
theorem sigmaB0_hasStrVar_substNum (Y x : Nat) (s : NumTerm) (hs : s.hasStrVar Y = false)
    (φ : SigmaB0Form) (hφ : φ.hasStrVar Y = false) :
    (φ.substNum x s).hasStrVar Y = false := by
  have hraw : ∀ ψ : SigmaB0Form, ψ.hasStrVar Y = false →
      (ψ.substNumRaw x s).hasStrVar Y = false := by
    intro ψ
    induction ψ with
    | eq t₁ t₂ | le t₁ t₂ | lt t₁ t₂ =>
        intro h
        simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
        simp only [SigmaB0Form.substNumRaw, SigmaB0Form.hasStrVar,
          numTerm_hasStrVar_substNum Y x s hs t₁ h.1, numTerm_hasStrVar_substNum Y x s hs t₂ h.2,
          Bool.or_self]
    | mem t Z =>
        intro h
        simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
        simp only [SigmaB0Form.substNumRaw, SigmaB0Form.hasStrVar,
          numTerm_hasStrVar_substNum Y x s hs t h.1, h.2, Bool.or_self]
    | const _ => intro _; rfl
    | neg ψ ih => intro h; exact ih h
    | and ψ₁ ψ₂ ih1 ih2 | or ψ₁ ψ₂ ih1 ih2 =>
        intro h
        simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
        simp only [SigmaB0Form.substNumRaw, SigmaB0Form.hasStrVar, ih1 h.1, ih2 h.2, Bool.or_self]
    | bAll y b ψ ih | bEx y b ψ ih =>
        intro h
        simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
        dsimp only [SigmaB0Form.substNumRaw, SigmaB0Form.hasStrVar]
        rw [numTerm_hasStrVar_substNum Y x s hs b h.1]
        split_ifs <;> simp [h.2, ih h.2]
  dsimp only [SigmaB0Form.substNum]
  exact hraw _ (by rw [sigmaB0_hasStrVar_freshen]; exact hφ)

/-- Standard Gentzen two-sorted `V⁰` sequent calculus (`V0ExtProof Γ Δ`), extending `V0Proof`
with textbook fresh-eigenvariable bounded quantifier introduction/elimination (`bAllR`, `bExL`)
and fresh-eigenvariable `Σ^B_0`-induction (`ind`). -/
inductive V0ExtProof : List SigmaB0Form → List SigmaB0Form → Type where
  | ofV0 {Γ Δ : List SigmaB0Form} : V0Proof Γ Δ → V0ExtProof Γ Δ
  | ax (φ : SigmaB0Form) : V0ExtProof [φ] [φ]
  | struct {Γ Γ' Δ Δ' : List SigmaB0Form}
      (hL : ∀ φ ∈ Γ, φ ∈ Γ') (hR : ∀ ψ ∈ Δ, ψ ∈ Δ') :
      V0ExtProof Γ Δ → V0ExtProof Γ' Δ'
  | cut {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) :
      V0ExtProof Γ (φ :: Δ) → V0ExtProof (φ :: Γ) Δ → V0ExtProof Γ Δ
  | constFalseL : V0ExtProof [.const false] []
  | constTrueR : V0ExtProof [] [.const true]
  | negL {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) :
      V0ExtProof Γ (φ :: Δ) → V0ExtProof (.neg φ :: Γ) Δ
  | negR {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) :
      V0ExtProof (φ :: Γ) Δ → V0ExtProof Γ (.neg φ :: Δ)
  | andL₁ {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0ExtProof (φ :: Γ) Δ → V0ExtProof (.and φ ψ :: Γ) Δ
  | andL₂ {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0ExtProof (ψ :: Γ) Δ → V0ExtProof (.and φ ψ :: Γ) Δ
  | andR {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0ExtProof Γ (φ :: Δ) → V0ExtProof Γ (ψ :: Δ) → V0ExtProof Γ (.and φ ψ :: Δ)
  | orL {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0ExtProof (φ :: Γ) Δ → V0ExtProof (ψ :: Γ) Δ → V0ExtProof (.or φ ψ :: Γ) Δ
  | orR₁ {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0ExtProof Γ (φ :: Δ) → V0ExtProof Γ (.or φ ψ :: Δ)
  | orR₂ {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) :
      V0ExtProof Γ (ψ :: Δ) → V0ExtProof Γ (.or φ ψ :: Δ)
  | bAllL {Γ Δ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ : SigmaB0Form) :
      V0ExtProof (φ.substNum x s :: Γ) Δ → V0ExtProof (.lt s b :: .bAll x b φ :: Γ) Δ
  | bAllR {Γ Δ : List SigmaB0Form} (x z : Nat) (b : NumTerm) (φ : SigmaB0Form)
      (hfresh : b.maxVar < z ∧ φ.maxVar < z ∧
        (∀ γ ∈ Γ, γ.maxVar < z) ∧ (∀ δ ∈ Δ, δ.maxVar < z)) :
      V0ExtProof (.lt (.var z) b :: Γ) (φ.substNum x (.var z) :: Δ) →
      V0ExtProof Γ (.bAll x b φ :: Δ)
  | bExL {Γ Δ : List SigmaB0Form} (x z : Nat) (b : NumTerm) (φ : SigmaB0Form)
      (hfresh : b.maxVar < z ∧ φ.maxVar < z ∧
        (∀ γ ∈ Γ, γ.maxVar < z) ∧ (∀ δ ∈ Δ, δ.maxVar < z)) :
      V0ExtProof (.lt (.var z) b :: φ.substNum x (.var z) :: Γ) Δ →
      V0ExtProof (.bEx x b φ :: Γ) Δ
  | bExR {Γ Δ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ : SigmaB0Form) :
      V0ExtProof Γ (φ.substNum x s :: Δ) → V0ExtProof (.lt s b :: Γ) (.bEx x b φ :: Δ)
  | basicMemLtLen (t : NumTerm) (X : Nat) : V0ExtProof [.mem t X] [.lt t (.len X)]
  | basicMemCong (t₁ t₂ : NumTerm) (X : Nat) : V0ExtProof [.eq t₁ t₂, .mem t₁ X] [.mem t₂ X]
  | basicArith {Γ Δ : List SigmaB0Form}
      (hatoms : ∀ φ ∈ Γ ++ Δ, φ.isArithAtom = true)
      (hvalid : ∀ ρ L : Nat → Nat,
        (∀ γ ∈ Γ, satArithAtom ρ L γ = true) → ∃ δ ∈ Δ, satArithAtom ρ L δ = true) :
      V0ExtProof Γ Δ
  | ind {Γ Δ : List SigmaB0Form} (x z : Nat) (t : NumTerm) (φ : SigmaB0Form)
      (hfresh : φ.maxVar < z ∧ (∀ γ ∈ Γ, γ.maxVar < z) ∧ (∀ δ ∈ Δ, δ.maxVar < z)) :
      V0ExtProof Γ (φ.substNum x .zero :: Δ) →
      V0ExtProof (φ.substNum x (.var z) :: Γ) (φ.substNum x (.add (.var z) .one) :: Δ) →
      V0ExtProof Γ (φ.substNum x t :: Δ)

private theorem satSigmaB0_update_fresh_subst (x z i : Nat) (φ : SigmaB0Form) (ρ : Nat → Nat)
    (σ : Nat → Word) (hz : φ.maxVar < z) :
    satSigmaB0 (updateEnv ρ z i) σ (φ.substNum x (.var z)) =
      satSigmaB0 (updateEnv ρ x i) σ φ := by
  rw [satSigmaB0_substNum]
  simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
  refine satSigmaB0_congr_env σ φ _ _ fun y hy => ?_
  by_cases hyx : y = x
  · subst hyx; simp
  · have hyz : y ≠ z := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hz)
    simp [updateEnv, hyx, hyz]

private theorem satSigmaB0_update_fresh_succ (x z i : Nat) (φ : SigmaB0Form) (ρ : Nat → Nat)
    (σ : Nat → Word) (hz : φ.maxVar < z) :
    satSigmaB0 (updateEnv ρ z i) σ (φ.substNum x (.add (.var z) .one)) =
      satSigmaB0 (updateEnv ρ x (i + 1)) σ φ := by
  rw [satSigmaB0_substNum]
  simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
  refine satSigmaB0_congr_env σ φ _ _ fun y hy => ?_
  by_cases hyx : y = x
  · subst hyx; simp
  · have hyz : y ≠ z := Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hz)
    simp [updateEnv, hyx, hyz]

/-- **Soundness of `V0ExtProof` (`[propext, Quot.sound]`):**
Every derivation in `V0ExtProof Γ Δ` holds in the standard two-sorted model under all `(ρ, σ)`. -/
theorem v0ExtProof_sound {Γ Δ : List SigmaB0Form} (π : V0ExtProof Γ Δ) :
    ∀ (ρ : Nat → Nat) (σ : Nat → Word), satV0Sequent ρ σ Γ Δ := by
  induction π with
  | ofV0 π₀ => exact v0Proof_sound π₀
  | ax φ => intro ρ σ h; exact ⟨φ, List.mem_cons_self, h φ List.mem_cons_self⟩
  | struct hL hR _ ih =>
      intro ρ σ h
      obtain ⟨δ, hδ, hδt⟩ := ih ρ σ fun γ hγ => h γ (hL γ hγ)
      exact ⟨δ, hR δ hδ, hδt⟩
  | cut _ _ _ ih1 ih2 =>
      intro ρ σ h
      obtain ⟨δ, hδ, hδt⟩ := ih1 ρ σ h
      rcases List.mem_cons.mp hδ with rfl | hrest
      · exact ih2 ρ σ fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | hγ'
          · exact hδt
          · exact h γ hγ'
      · exact ⟨δ, hrest, hδt⟩
  | constFalseL => intro ρ σ h; cases h (.const false) List.mem_cons_self
  | constTrueR => intro ρ σ _; exact ⟨.const true, List.mem_cons_self, rfl⟩
  | negL _ _ ih =>
      intro ρ σ h
      have hneg := h (.neg _) List.mem_cons_self
      obtain ⟨δ, hδ, hδt⟩ := ih ρ σ fun γ hγ => h γ (List.mem_cons_of_mem _ hγ)
      rcases List.mem_cons.mp hδ with rfl | hrest
      · dsimp only [satSigmaB0] at hneg; rw [hδt] at hneg; cases hneg
      · exact ⟨δ, hrest, hδt⟩
  | negR φ _ ih =>
      intro ρ σ h
      cases hφ : satSigmaB0 ρ σ φ with
      | false => exact ⟨.neg φ, List.mem_cons_self, by simp [satSigmaB0, hφ]⟩
      | true =>
          obtain ⟨δ, hδ, hδt⟩ := ih ρ σ fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | hγ'
            · exact hφ
            · exact h γ hγ'
          exact ⟨δ, List.mem_cons_of_mem _ hδ, hδt⟩
  | andL₁ _ _ _ ih | andL₂ _ _ _ ih =>
      intro ρ σ h
      have hand := Bool.and_eq_true_iff.mp (h (.and _ _) List.mem_cons_self)
      exact ih ρ σ fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hγ'
        · first | exact hand.1 | exact hand.2
        · exact h γ (List.mem_cons_of_mem _ hγ')
  | andR _ _ _ _ ih1 ih2 =>
      intro ρ σ h
      obtain ⟨δ₁, hδ₁, h1⟩ := ih1 ρ σ h
      rcases List.mem_cons.mp hδ₁ with rfl | hrest1
      · obtain ⟨δ₂, hδ₂, h2⟩ := ih2 ρ σ h
        rcases List.mem_cons.mp hδ₂ with rfl | hrest2
        · exact ⟨.and δ₁ δ₂, List.mem_cons_self, by simp [satSigmaB0, h1, h2]⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hrest2, h2⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hrest1, h1⟩
  | orL _ _ _ _ ih1 ih2 =>
      intro ρ σ h
      rcases Bool.or_eq_true_iff.mp (h (.or _ _) List.mem_cons_self) with h1 | h2
      · exact ih1 ρ σ fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | hγ'; exact h1; exact h γ (List.mem_cons_of_mem _ hγ')
      · exact ih2 ρ σ fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | hγ'; exact h2; exact h γ (List.mem_cons_of_mem _ hγ')
  | orR₁ _ ψ _ ih =>
      intro ρ σ h; obtain ⟨δ, hδ, hδt⟩ := ih ρ σ h
      rcases List.mem_cons.mp hδ with rfl | hrest
      · exact ⟨.or δ ψ, List.mem_cons_self, by simp [satSigmaB0, hδt]⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hδt⟩
  | orR₂ φ _ _ ih =>
      intro ρ σ h; obtain ⟨δ, hδ, hδt⟩ := ih ρ σ h
      rcases List.mem_cons.mp hδ with rfl | hrest
      · exact ⟨.or φ δ, List.mem_cons_self, by simp [satSigmaB0, hδt]⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hδt⟩
  | bAllL x b s φ _ ih =>
      intro ρ σ h
      have hlt : s.eval ρ σ < b.eval ρ σ := of_decide_eq_true (h (.lt s b) List.mem_cons_self)
      have hall := List.all_eq_true.mp (h (.bAll x b φ) (List.mem_cons_of_mem _ List.mem_cons_self))
      have hinst : satSigmaB0 ρ σ (φ.substNum x s) = true := by
        rw [satSigmaB0_substNum]; exact hall (s.eval ρ σ) (List.mem_range.mpr hlt)
      exact ih ρ σ fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | hγ'
        · exact hinst
        · exact h γ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hγ'))
  | bAllR x z b φ hfresh _ ih =>
      intro ρ σ h
      cases hall : (List.range (b.eval ρ σ)).all (fun i => satSigmaB0 (updateEnv ρ x i) σ φ) with
      | true => exact ⟨.bAll x b φ, List.mem_cons_self, hall⟩
      | false =>
          have hex : ∃ i ∈ List.range (b.eval ρ σ), satSigmaB0 (updateEnv ρ x i) σ φ = false := by
            have := List.all_eq_false.mp hall
            rcases this with ⟨i, hi, hne⟩
            exact ⟨i, hi, Bool.eq_false_iff.mpr hne⟩
          obtain ⟨i, hi, hif⟩ := hex
          have hi_lt : i < b.eval ρ σ := List.mem_range.mp hi
          have hb_eq : b.eval (updateEnv ρ z i) σ = b.eval ρ σ :=
            evalLen_update_above b ρ _ z i hfresh.1
          obtain ⟨δ, hδ, hδt⟩ := ih (updateEnv ρ z i) σ fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | hγ'
            · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
              exact decide_eq_true (by dsimp only [NumTerm.eval] at hb_eq hi_lt; rw [hb_eq]; exact hi_lt)
            · rw [satSigmaB0_congr_env σ γ (updateEnv ρ z i) ρ fun y hy =>
                updateEnv_ne ρ i (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy (hfresh.2.2.1 γ hγ')))]
              exact h γ hγ'
          rcases List.mem_cons.mp hδ with rfl | hrest
          · rw [satSigmaB0_update_fresh_subst x z i φ ρ σ hfresh.2.1] at hδt
            rw [hif] at hδt; cases hδt
          · rw [satSigmaB0_congr_env σ δ (updateEnv ρ z i) ρ fun y hy =>
              updateEnv_ne ρ i (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy (hfresh.2.2.2 δ hrest)))] at hδt
            exact ⟨δ, List.mem_cons_of_mem _ hrest, hδt⟩
  | bExL x z b φ hfresh _ ih =>
      intro ρ σ h
      have hex := List.any_eq_true.mp (h (.bEx x b φ) List.mem_cons_self)
      obtain ⟨i, hi, hit⟩ := hex
      have hi_lt : i < b.eval ρ σ := List.mem_range.mp hi
      have hb_eq : b.eval (updateEnv ρ z i) σ = b.eval ρ σ :=
        evalLen_update_above b ρ _ z i hfresh.1
      obtain ⟨δ, hδ, hδt⟩ := ih (updateEnv ρ z i) σ fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | h1
        · simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
          exact decide_eq_true (by dsimp only [NumTerm.eval] at hb_eq hi_lt; rw [hb_eq]; exact hi_lt)
        · rcases List.mem_cons.mp h1 with rfl | hγ'
          · rw [satSigmaB0_update_fresh_subst x z i φ ρ σ hfresh.2.1]; exact hit
          · rw [satSigmaB0_congr_env σ γ (updateEnv ρ z i) ρ fun y hy =>
              updateEnv_ne ρ i (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy (hfresh.2.2.1 γ hγ')))]
            exact h γ (List.mem_cons_of_mem _ hγ')
      rw [satSigmaB0_congr_env σ δ (updateEnv ρ z i) ρ fun y hy =>
        updateEnv_ne ρ i (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy (hfresh.2.2.2 δ hδ)))] at hδt
      exact ⟨δ, hδ, hδt⟩
  | bExR x b s φ _ ih =>
      intro ρ σ h
      have hlt : s.eval ρ σ < b.eval ρ σ := of_decide_eq_true (h (.lt s b) List.mem_cons_self)
      obtain ⟨δ, hδ, hδt⟩ := ih ρ σ fun γ hγ => h γ (List.mem_cons_of_mem _ hγ)
      rcases List.mem_cons.mp hδ with rfl | hrest
      · rw [satSigmaB0_substNum] at hδt
        exact ⟨.bEx x b φ, List.mem_cons_self,
          List.any_eq_true.mpr ⟨s.eval ρ σ, List.mem_range.mpr hlt, hδt⟩⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hδt⟩
  | basicMemLtLen t X =>
      exact v0Proof_sound (V0Proof.basicMemLtLen t X)
  | basicMemCong t₁ t₂ X =>
      exact v0Proof_sound (V0Proof.basicMemCong t₁ t₂ X)
  | basicArith hatoms hvalid =>
      exact v0Proof_sound (V0Proof.basicArith hatoms hvalid)
  | @ind Γ₀ Δ₀ x z t φ hfresh _ _ ih0 ihs =>
      intro ρ σ h
      have hgo : ∀ m : Nat, ∃ δ ∈ φ :: Δ₀,
          (δ = φ ∧ satSigmaB0 (updateEnv ρ x m) σ φ = true) ∨
          (δ ∈ Δ₀ ∧ satSigmaB0 ρ σ δ = true) := by
        intro m
        induction m with
        | zero =>
            obtain ⟨δ, hδ, hδt⟩ := ih0 ρ σ h
            rcases List.mem_cons.mp hδ with rfl | hrest
            · rw [satSigmaB0_substNum] at hδt
              exact ⟨φ, List.mem_cons_self, Or.inl ⟨rfl, hδt⟩⟩
            · exact ⟨δ, List.mem_cons_of_mem _ hrest, Or.inr ⟨hrest, hδt⟩⟩
        | succ m ihm =>
            obtain ⟨δ, _, hcase⟩ := ihm
            rcases hcase with ⟨_, hm⟩ | ⟨hrest, hδt⟩
            · obtain ⟨δ', hδ', hδ't⟩ := ihs (updateEnv ρ z m) σ fun γ hγ => by
                rcases List.mem_cons.mp hγ with rfl | hγ'
                · rw [satSigmaB0_update_fresh_subst x z m φ ρ σ hfresh.1]; exact hm
                · rw [satSigmaB0_congr_env σ γ (updateEnv ρ z m) ρ fun y hy =>
                    updateEnv_ne ρ m (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy (hfresh.2.1 γ hγ')))]
                  exact h γ hγ'
              rcases List.mem_cons.mp hδ' with rfl | hrest'
              · rw [satSigmaB0_update_fresh_succ x z m φ ρ σ hfresh.1] at hδ't
                exact ⟨φ, List.mem_cons_self, Or.inl ⟨rfl, hδ't⟩⟩
              · rw [satSigmaB0_congr_env σ δ' (updateEnv ρ z m) ρ fun y hy =>
                  updateEnv_ne ρ m (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy (hfresh.2.2 δ' hrest')))] at hδ't
                exact ⟨δ', List.mem_cons_of_mem _ hrest', Or.inr ⟨hrest', hδ't⟩⟩
            · exact ⟨δ, List.mem_cons_of_mem _ hrest, Or.inr ⟨hrest, hδt⟩⟩
      obtain ⟨δ, _, hcase⟩ := hgo (t.eval ρ σ)
      rcases hcase with ⟨_, hmt⟩ | ⟨hrest, hδt⟩
      · exact ⟨φ.substNum x t, List.mem_cons_self, by rw [satSigmaB0_substNum]; exact hmt⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hδt⟩

/-! ### Structural Combinators & Constructive Propositional Reflection for `V0ExtProof` -/

/-- Structural weakening, contraction, and permutation on both sides of a `V0ExtProof`. -/
def v0Weaken {Γ Γ' Δ Δ' : List SigmaB0Form}
    (hL : ∀ φ ∈ Γ, φ ∈ Γ') (hR : ∀ φ ∈ Δ, φ ∈ Δ') (π : V0ExtProof Γ Δ) :
    V0ExtProof Γ' Δ' :=
  .struct hL hR π

/-- Prepend a single formula to the antecedent of a `V0ExtProof`. -/
def v0WeakL {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) (π : V0ExtProof Γ Δ) :
    V0ExtProof (φ :: Γ) Δ :=
  .struct (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h) π

/-- Prepend a single formula to the succedent of a `V0ExtProof`. -/
def v0WeakR {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) (π : V0ExtProof Γ Δ) :
    V0ExtProof Γ (φ :: Δ) :=
  .struct (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h) π

/-- Swap the first two formulas in the succedent of a `V0ExtProof`. -/
def v0SwapR {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) (π : V0ExtProof Γ (φ :: ψ :: Δ)) :
    V0ExtProof Γ (ψ :: φ :: Δ) :=
  .struct (fun _ h => h) (fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hr
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp hr with rfl | hr2
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr2)) π

/-- Swap the first two formulas in the antecedent of a `V0ExtProof`. -/
def v0SwapL {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form) (π : V0ExtProof (φ :: ψ :: Γ) Δ) :
    V0ExtProof (ψ :: φ :: Γ) Δ :=
  .struct (fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hr
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp hr with rfl | hr2
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr2)) (fun _ h => h) π

/-- Single bounded step for `v0mem` disjunction matching (never loops on metavariables). -/
macro "v0or1" : tactic =>
  `(tactic| first | rfl | exact Or.inl rfl | assumption | exact Or.inl (by assumption) |
    (exfalso; assumption) | apply Or.inr)

/-- Convenience tactic discharging `List` membership and arithmetic-atom goals for `V0ExtProof`. -/
macro "v0mem" : tactic => `(tactic| (
  intro _ h
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.mem_append, List.mem_singleton,
    List.not_mem_nil, or_false, false_or] at h ⊢
  repeat (any_goals refine Or.elim h (fun h => ?_) (fun h => ?_))
  all_goals (try subst h)
  all_goals v0or1
  all_goals v0or1
  all_goals v0or1
  all_goals v0or1
  all_goals v0or1
  all_goals v0or1
  all_goals v0or1
  all_goals v0or1
  all_goals v0or1
  all_goals v0or1))

/-- Proof-first structural weakening/reordering so `Γ` and `Δ` are known before running `v0mem`. -/
def v0W {Γ Γ' Δ Δ' : List SigmaB0Form} (π : V0ExtProof Γ Δ)
    (hL : ∀ φ ∈ Γ, φ ∈ Γ') (hR : ∀ ψ ∈ Δ, ψ ∈ Δ') : V0ExtProof Γ' Δ' :=
  .struct hL hR π

/-- Single-formula cut on a 1-element succedent (`Γ ⇒ [φ]` and `φ :: Γ ⇒ Δ` imply `Γ ⇒ Δ`). -/
def v0Cut1 {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form)
    (h1 : V0ExtProof Γ [φ]) (h2 : V0ExtProof (φ :: Γ) Δ) : V0ExtProof Γ Δ :=
  .cut φ (v0W h1 (fun _ h => h) (by v0mem)) h2

/-- Cut a closed theorem `[] ⇒ [φ]` into any antecedent `Γ`. -/
def v0Cut0 {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form)
    (h1 : V0ExtProof [] [φ]) (h2 : V0ExtProof (φ :: Γ) Δ) : V0ExtProof Γ Δ :=
  v0Cut1 φ (v0W h1 (by v0mem) (fun _ h => h)) h2

/-- Cut a refutation `[φ] ⇒ []` against a succedent `Γ ⇒ φ :: Δ` to drop `φ`. -/
def v0CutR {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form)
    (hRef : V0ExtProof [φ] []) (hMain : V0ExtProof Γ (φ :: Δ)) : V0ExtProof Γ Δ :=
  .cut φ hMain (v0W hRef (by v0mem) (by v0mem))

/-- Derived case split on an arbitrary `SigmaB0Form` `ψ`. -/
def v0CaseSplit {Γ Δ : List SigmaB0Form} (ψ : SigmaB0Form)
    (hpos : V0ExtProof (ψ :: Γ) Δ) (hneg : V0ExtProof (.neg ψ :: Γ) Δ) :
    V0ExtProof Γ Δ :=
  .cut (.neg ψ) (.negR ψ hpos) hneg

/-- Helper turning a small list of `SigmaB0Form` atoms into an indexed atom environment. -/
def v0EnvOf : List SigmaB0Form → Nat → SigmaB0Form
  | [], _ => .const false
  | φ :: _, 0 => φ
  | _ :: rest, k + 1 => v0EnvOf rest k

/-- Propositional schema AST with abstract atom indices `Nat` and native `imp`/`iff`/`xorS`/`majS`
connectives for fast reflected `V0ExtProof` generation without AST duplication. -/
inductive PropSchema where
  | atom (i : Nat)
  | const (b : Bool)
  | neg (p : PropSchema)
  | and (p q : PropSchema)
  | or (p q : PropSchema)
  | imp (p q : PropSchema)
  | iff (p q : PropSchema)
  | xorS (p q : PropSchema)
  | majS (a b c : PropSchema)
  deriving DecidableEq, Repr

/-- Instantiate a `PropSchema` into a concrete `SigmaB0Form` via atom environment `env`. -/
def PropSchema.toSigmaB0 (env : Nat → SigmaB0Form) : PropSchema → SigmaB0Form
  | .atom i => env i
  | .const b => .const b
  | .neg p => .neg (p.toSigmaB0 env)
  | .and p q => .and (p.toSigmaB0 env) (q.toSigmaB0 env)
  | .or p q => .or (p.toSigmaB0 env) (q.toSigmaB0 env)
  | .imp p q => (p.toSigmaB0 env).imp (q.toSigmaB0 env)
  | .iff p q => (p.toSigmaB0 env).iff (q.toSigmaB0 env)
  | .xorS p q => (p.toSigmaB0 env).xorForm (q.toSigmaB0 env)
  | .majS a b c => majForm (a.toSigmaB0 env) (b.toSigmaB0 env) (c.toSigmaB0 env)

/-- Boolean truth-table evaluator for `PropSchema` under assignment `val` (zero child duplication). -/
def PropSchema.evalBool (val : Nat → Bool) : PropSchema → Bool
  | .atom i => val i
  | .const b => b
  | .neg p => !(p.evalBool val)
  | .and p q => p.evalBool val && q.evalBool val
  | .or p q => p.evalBool val || q.evalBool val
  | .imp p q => !(p.evalBool val) || q.evalBool val
  | .iff p q => p.evalBool val == q.evalBool val
  | .xorS p q => xor (p.evalBool val) (q.evalBool val)
  | .majS a b c =>
      let x := a.evalBool val; let y := b.evalBool val; let z := c.evalBool val
      (x && y) || (xor x y && z)

/-- Check that every atom index occurring in `p` is strictly below `n`. -/
def PropSchema.atomsBelow (n : Nat) : PropSchema → Bool
  | .atom i => decide (i < n)
  | .const _ => true
  | .neg p => p.atomsBelow n
  | .and p q | .or p q | .imp p q | .iff p q | .xorS p q => p.atomsBelow n && q.atomsBelow n
  | .majS a b c => a.atomsBelow n && b.atomsBelow n && c.atomsBelow n

/-- Recursive truth-table validity check over atoms `0 .. k - 1`. -/
def ttValidAux : Nat → (Nat → Bool) → List PropSchema → List PropSchema → Bool
  | 0, val, Γ, Δ => Γ.any (fun p => !(p.evalBool val)) || Δ.any (fun p => p.evalBool val)
  | k + 1, val, Γ, Δ =>
      ttValidAux k (fun i => if i = k then true else val i) Γ Δ &&
      ttValidAux k (fun i => if i = k then false else val i) Γ Δ

/-- Decidable truth-table validity checker for `PropSchema` sequents over `n` atoms. -/
def ttValid (n : Nat) (Γ Δ : List PropSchema) : Bool :=
  Γ.all (·.atomsBelow n) && Δ.all (·.atomsBelow n) && ttValidAux n (fun _ => false) Γ Δ

private def v0EvalSchema (env : Nat → SigmaB0Form) (n : Nat) (val : Nat → Bool)
    (Γ_t Δ_f : List SigmaB0Form)
    (hT : ∀ i < n, val i = true → env i ∈ Γ_t)
    (hF : ∀ i < n, val i = false → env i ∈ Δ_f) :
    (p : PropSchema) → p.atomsBelow n = true →
    (p.evalBool val = true → V0ExtProof Γ_t (p.toSigmaB0 env :: Δ_f)) ×
    (p.evalBool val = false → V0ExtProof (p.toSigmaB0 env :: Γ_t) Δ_f)
  | .atom i, hp =>
      ⟨fun ht => v0W (.ax (env i))
          (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact hT i (of_decide_eq_true hp) ht)
          (by v0mem),
       fun hf => v0W (.ax (env i)) (by v0mem)
          (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact hF i (of_decide_eq_true hp) hf)⟩
  | .const true, _ =>
      ⟨fun _ => v0W .constTrueR (by v0mem) (by v0mem), fun hf => Bool.noConfusion hf⟩
  | .const false, _ =>
      ⟨fun ht => Bool.noConfusion ht, fun _ => v0W .constFalseL (by v0mem) (by v0mem)⟩
  | .neg a, hp =>
      let r := v0EvalSchema env n val Γ_t Δ_f hT hF a hp
      ⟨fun ht => .negR _ (r.2 (by
          dsimp only [PropSchema.evalBool] at ht; cases ha : a.evalBool val <;> simp [ha] at ht ⊢)),
       fun hf => .negL _ (r.1 (by
          dsimp only [PropSchema.evalBool] at hf; cases ha : a.evalBool val <;> simp [ha] at hf ⊢))⟩
  | .and a b, hp =>
      have hab := Bool.and_eq_true_iff.mp hp
      let r1 := v0EvalSchema env n val Γ_t Δ_f hT hF a hab.1
      let r2 := v0EvalSchema env n val Γ_t Δ_f hT hF b hab.2
      ⟨fun ht => have h12 := Bool.and_eq_true_iff.mp ht; .andR _ _ (r1.1 h12.1) (r2.1 h12.2),
       fun hf => match ha : a.evalBool val with
         | false => .andL₁ _ _ (r1.2 ha)
         | true => .andL₂ _ _ (r2.2 (by dsimp only [PropSchema.evalBool] at hf; rw [ha] at hf; exact hf))⟩
  | .or a b, hp =>
      have hab := Bool.and_eq_true_iff.mp hp
      let r1 := v0EvalSchema env n val Γ_t Δ_f hT hF a hab.1
      let r2 := v0EvalSchema env n val Γ_t Δ_f hT hF b hab.2
      ⟨fun ht => match ha : a.evalBool val with
         | true => .orR₁ _ _ (r1.1 ha)
         | false => .orR₂ _ _ (r2.1 (by dsimp only [PropSchema.evalBool] at ht; rw [ha] at ht; exact ht)),
       fun hf => match ha : a.evalBool val, hb : b.evalBool val with
         | false, false => .orL _ _ (r1.2 ha) (r2.2 hb)
         | true, _ => by dsimp only [PropSchema.evalBool] at hf; rw [ha] at hf; cases hf
         | false, true => by dsimp only [PropSchema.evalBool] at hf; rw [ha, hb] at hf; cases hf⟩
  | .imp a b, hp =>
      have hab := Bool.and_eq_true_iff.mp hp
      let r1 := v0EvalSchema env n val Γ_t Δ_f hT hF a hab.1
      let r2 := v0EvalSchema env n val Γ_t Δ_f hT hF b hab.2
      ⟨fun ht => match ha : a.evalBool val with
         | false => .orR₁ _ _ (.negR _ (r1.2 ha))
         | true => .orR₂ _ _ (r2.1 (by dsimp only [PropSchema.evalBool] at ht; rw [ha] at ht; exact ht)),
       fun hf => match ha : a.evalBool val, hb : b.evalBool val with
         | true, false => .orL _ _ (.negL _ (r1.1 ha)) (r2.2 hb)
         | false, _ => by dsimp only [PropSchema.evalBool] at hf; rw [ha] at hf; cases hf
         | true, true => by dsimp only [PropSchema.evalBool] at hf; rw [ha, hb] at hf; cases hf⟩
  | .iff a b, hp =>
      have hab := Bool.and_eq_true_iff.mp hp
      let r1 := v0EvalSchema env n val Γ_t Δ_f hT hF a hab.1
      let r2 := v0EvalSchema env n val Γ_t Δ_f hT hF b hab.2
      ⟨(fun ht => match ha : a.evalBool val, hb : b.evalBool val with
         | true, true => .andR _ _ (.orR₂ _ _ (r2.1 hb)) (.orR₂ _ _ (r1.1 ha))
         | false, false => .andR _ _ (.orR₁ _ _ (.negR _ (r1.2 ha))) (.orR₁ _ _ (.negR _ (r2.2 hb)))
         | true, false => by dsimp only [PropSchema.evalBool] at ht; rw [ha, hb] at ht; cases ht
         | false, true => by dsimp only [PropSchema.evalBool] at ht; rw [ha, hb] at ht; cases ht),
       (fun hf => match ha : a.evalBool val, hb : b.evalBool val with
         | true, false => .andL₁ _ _ (.orL _ _ (.negL _ (r1.1 ha)) (r2.2 hb))
         | false, true => .andL₂ _ _ (.orL _ _ (.negL _ (r2.1 hb)) (r1.2 ha))
         | true, true => by dsimp only [PropSchema.evalBool] at hf; rw [ha, hb] at hf; cases hf
         | false, false => by dsimp only [PropSchema.evalBool] at hf; rw [ha, hb] at hf; cases hf)⟩
  | .xorS a b, hp =>
      have hab := Bool.and_eq_true_iff.mp hp
      let r1 := v0EvalSchema env n val Γ_t Δ_f hT hF a hab.1
      let r2 := v0EvalSchema env n val Γ_t Δ_f hT hF b hab.2
      ⟨(fun ht => match ha : a.evalBool val, hb : b.evalBool val with
         | true, false => .orR₁ _ _ (.andR _ _ (r1.1 ha) (.negR _ (r2.2 hb)))
         | false, true => .orR₂ _ _ (.andR _ _ (.negR _ (r1.2 ha)) (r2.1 hb))
         | true, true => by dsimp only [PropSchema.evalBool] at ht; rw [ha, hb] at ht; cases ht
         | false, false => by dsimp only [PropSchema.evalBool] at ht; rw [ha, hb] at ht; cases ht),
       (fun hf => match ha : a.evalBool val, hb : b.evalBool val with
         | true, true => .orL _ _ (.andL₂ _ _ (.negL _ (r2.1 hb))) (.andL₁ _ _ (.negL _ (r1.1 ha)))
         | false, false => .orL _ _ (.andL₁ _ _ (r1.2 ha)) (.andL₂ _ _ (r2.2 hb))
         | true, false => by dsimp only [PropSchema.evalBool] at hf; rw [ha, hb] at hf; cases hf
         | false, true => by dsimp only [PropSchema.evalBool] at hf; rw [ha, hb] at hf; cases hf)⟩
  | .majS a b c, hp =>
      have h12 := Bool.and_eq_true_iff.mp hp
      have hab := Bool.and_eq_true_iff.mp h12.1
      let r1 := v0EvalSchema env n val Γ_t Δ_f hT hF a hab.1
      let r2 := v0EvalSchema env n val Γ_t Δ_f hT hF b hab.2
      let r3 := v0EvalSchema env n val Γ_t Δ_f hT hF c h12.2
      ⟨(fun ht => match ha : a.evalBool val, hb : b.evalBool val, hc : c.evalBool val with
         | true, true, _ => .orR₁ _ _ (.andR _ _ (r1.1 ha) (r2.1 hb))
         | true, false, true =>
             .orR₂ _ _ (.andR _ _ (.orR₁ _ _ (.andR _ _ (r1.1 ha) (.negR _ (r2.2 hb)))) (r3.1 hc))
         | false, true, true =>
             .orR₂ _ _ (.andR _ _ (.orR₂ _ _ (.andR _ _ (.negR _ (r1.2 ha)) (r2.1 hb))) (r3.1 hc))
         | false, false, _ => by dsimp only [PropSchema.evalBool] at ht; rw [ha, hb] at ht; cases ht
         | true, false, false => by dsimp only [PropSchema.evalBool] at ht; rw [ha, hb, hc] at ht; cases ht
         | false, true, false => by dsimp only [PropSchema.evalBool] at ht; rw [ha, hb, hc] at ht; cases ht),
       (fun hf => match ha : a.evalBool val, hb : b.evalBool val, hc : c.evalBool val with
         | false, false, _ =>
             .orL _ _ (.andL₁ _ _ (r1.2 ha))
               (.andL₁ _ _ (.orL _ _ (.andL₁ _ _ (r1.2 ha)) (.andL₂ _ _ (r2.2 hb))))
         | true, false, false => .orL _ _ (.andL₂ _ _ (r2.2 hb)) (.andL₂ _ _ (r3.2 hc))
         | false, true, false => .orL _ _ (.andL₁ _ _ (r1.2 ha)) (.andL₂ _ _ (r3.2 hc))
         | true, true, _ => by dsimp only [PropSchema.evalBool] at hf; rw [ha, hb] at hf; cases hf
         | true, false, true => by dsimp only [PropSchema.evalBool] at hf; rw [ha, hb, hc] at hf; cases hf
         | false, true, true => by dsimp only [PropSchema.evalBool] at hf; rw [ha, hb, hc] at hf; cases hf)⟩

private def v0FindFalse (val : Nat → Bool) :
    ∀ (l : List PropSchema), l.any (fun p => !(p.evalBool val)) = true →
      { p : PropSchema // p ∈ l ∧ p.evalBool val = false }
  | [], h => Bool.noConfusion h
  | p :: rest, h =>
      match hp : p.evalBool val with
      | false => ⟨p, List.mem_cons_self, hp⟩
      | true =>
          let r := v0FindFalse val rest (by
            simp only [List.any_cons, hp, Bool.not_true, Bool.false_or] at h; exact h)
          ⟨r.1, List.mem_cons_of_mem _ r.2.1, r.2.2⟩

private def v0FindTrue (val : Nat → Bool) :
    ∀ (l : List PropSchema), l.any (fun p => p.evalBool val) = true →
      { p : PropSchema // p ∈ l ∧ p.evalBool val = true }
  | [], h => Bool.noConfusion h
  | p :: rest, h =>
      match hp : p.evalBool val with
      | true => ⟨p, List.mem_cons_self, hp⟩
      | false =>
          let r := v0FindTrue val rest (by
            simp only [List.any_cons, hp, Bool.false_or] at h; exact h)
          ⟨r.1, List.mem_cons_of_mem _ r.2.1, r.2.2⟩

private def buildV0ExtTTAux (env : Nat → SigmaB0Form) (n : Nat) (Γ Δ : List PropSchema)
    (hΓ : ∀ p ∈ Γ, p.atomsBelow n = true) (hΔ : ∀ q ∈ Δ, q.atomsBelow n = true) :
    ∀ (k : Nat) (val : Nat → Bool) (Γ_t Δ_f : List SigmaB0Form),
      (∀ i, k ≤ i → i < n → val i = true → env i ∈ Γ_t) →
      (∀ i, k ≤ i → i < n → val i = false → env i ∈ Δ_f) →
      ttValidAux k val Γ Δ = true →
      V0ExtProof (Γ_t ++ Γ.map (·.toSigmaB0 env)) (Δ_f ++ Δ.map (·.toSigmaB0 env))
  | 0, val, Γ_t, Δ_f, hT, hF, hvalid => by
      dsimp only [ttValidAux] at hvalid
      cases hL : Γ.any (fun p => !(p.evalBool val)) with
      | true =>
          let r := v0FindFalse val Γ hL
          have π := (v0EvalSchema env n val Γ_t Δ_f (fun i hi => hT i (Nat.zero_le i) hi)
            (fun i hi => hF i (Nat.zero_le i) hi) r.1 (hΓ r.1 r.2.1)).2 r.2.2
          exact v0W π
            (fun φ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hr
              · exact List.mem_append_right _ (List.mem_map.mpr ⟨r.1, r.2.1, rfl⟩)
              · exact List.mem_append_left _ hr)
            (fun ψ hψ => List.mem_append_left _ hψ)
      | false =>
          rw [hL, Bool.false_or] at hvalid
          let r := v0FindTrue val Δ hvalid
          have π := (v0EvalSchema env n val Γ_t Δ_f (fun i hi => hT i (Nat.zero_le i) hi)
            (fun i hi => hF i (Nat.zero_le i) hi) r.1 (hΔ r.1 r.2.1)).1 r.2.2
          exact v0W π
            (fun φ hφ => List.mem_append_left _ hφ)
            (fun ψ hψ => by
              rcases List.mem_cons.mp hψ with rfl | hr
              · exact List.mem_append_right _ (List.mem_map.mpr ⟨r.1, r.2.1, rfl⟩)
              · exact List.mem_append_left _ hr)
  | k + 1, val, Γ_t, Δ_f, hT, hF, hvalid => by
      dsimp only [ttValidAux] at hvalid
      have hv := Bool.and_eq_true_iff.mp hvalid
      have πT := buildV0ExtTTAux env n Γ Δ hΓ hΔ k (fun i => if i = k then true else val i)
        (env k :: Γ_t) Δ_f
        (fun i hik hin hval => by
          by_cases he : i = k
          · subst he; exact List.mem_cons_self
          · simp only [he, ↓reduceIte] at hval; exact List.mem_cons_of_mem _ (hT i (by omega) hin hval))
        (fun i hik hin hval => by
          by_cases he : i = k
          · simp only [he, ↓reduceIte] at hval; cases hval
          · simp only [he, ↓reduceIte] at hval; exact hF i (by omega) hin hval)
        hv.1
      have πF := buildV0ExtTTAux env n Γ Δ hΓ hΔ k (fun i => if i = k then false else val i)
        Γ_t (env k :: Δ_f)
        (fun i hik hin hval => by
          by_cases he : i = k
          · simp only [he, ↓reduceIte] at hval; cases hval
          · simp only [he, ↓reduceIte] at hval; exact hT i (by omega) hin hval)
        (fun i hik hin hval => by
          by_cases he : i = k
          · subst he; exact List.mem_cons_self
          · simp only [he, ↓reduceIte] at hval; exact List.mem_cons_of_mem _ (hF i (by omega) hin hval))
        hv.2
      exact v0CaseSplit (env k)
        (v0W πT (fun φ hφ => by
          rcases List.mem_append.mp hφ with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | h1'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1')
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ h2))
          (fun _ h => h))
        (.negL (env k) (v0W πF (fun _ h => h) (fun ψ hψ => by
          rcases List.mem_append.mp hψ with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | h1'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1')
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ h2))))

/-- **Verified Truth-Table Propositional Compiler (`[propext, Quot.sound]`):**
Compiles any `ttValid n Γ Δ = true` propositional tautology over `n` atoms directly into an
explicit `V0ExtProof` with zero child duplication on `imp`/`iff`/`xorS`/`majS`. -/
def buildV0ExtTT (env : Nat → SigmaB0Form) (n : Nat) (Γ Δ : List PropSchema)
    (h : ttValid n Γ Δ = true) :
    V0ExtProof (Γ.map (·.toSigmaB0 env)) (Δ.map (·.toSigmaB0 env)) := by
  dsimp only [ttValid] at h
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  exact buildV0ExtTTAux env n Γ Δ
    (fun p hp => List.all_eq_true.mp h2.1 p hp)
    (fun q hq => List.all_eq_true.mp h2.2 q hq)
    n (fun _ => false) [] []
    (fun _ h1 h2 _ => by omega) (fun _ h1 h2 _ => by omega) h1.2

private def v0PropIffCongBin (op : PropSchema → PropSchema → PropSchema)
    (hop : ttValid 4 [.iff (.atom 0) (.atom 1), .iff (.atom 2) (.atom 3)]
      [.iff (op (.atom 0) (.atom 2)) (op (.atom 1) (.atom 3))] = true)
    {Γ : List SigmaB0Form} (a₁ a₂ b₁ b₂ : SigmaB0Form)
    (ha : V0ExtProof Γ [a₁.iff a₂]) (hb : V0ExtProof Γ [b₁.iff b₂]) :
    V0ExtProof Γ [((op (.atom 0) (.atom 2)).toSigmaB0 (v0EnvOf [a₁, a₂, b₁, b₂])).iff
      ((op (.atom 1) (.atom 3)).toSigmaB0 (v0EnvOf [a₁, a₂, b₁, b₂]))] :=
  v0Cut1 _ ha (v0Cut1 _ (v0WeakL _ hb)
    (v0W (buildV0ExtTT (v0EnvOf [a₁, a₂, b₁, b₂]) 4
      [.iff (.atom 0) (.atom 1), .iff (.atom 2) (.atom 3)]
      [.iff (op (.atom 0) (.atom 2)) (op (.atom 1) (.atom 3))] hop) (by v0mem) (by v0mem)))

/-- **Linear-Size Biconditional Congruence for `PropSchema`:** given `Γ ⇒ [env₁ i ↔ env₂ i]` for
every atom `i`, derives `Γ ⇒ [p.toSigmaB0 env₁ ↔ p.toSigmaB0 env₂]` in `O(|p|)` without truth
table blowup. -/
def v0PropIffCong (env₁ env₂ : Nat → SigmaB0Form) (Γ : List SigmaB0Form)
    (hatom : ∀ i, V0ExtProof Γ [(env₁ i).iff (env₂ i)]) :
    (p : PropSchema) → V0ExtProof Γ [(p.toSigmaB0 env₁).iff (p.toSigmaB0 env₂)]
  | .atom i => hatom i
  | .const b =>
      v0W (buildV0ExtTT (v0EnvOf []) 0 [] [.iff (.const b) (.const b)] (by cases b <;> rfl))
        (by v0mem) (by v0mem)
  | .neg a =>
      v0Cut1 _ (v0PropIffCong env₁ env₂ Γ hatom a)
        (v0W (buildV0ExtTT (v0EnvOf [a.toSigmaB0 env₁, a.toSigmaB0 env₂]) 2
          [.iff (.atom 0) (.atom 1)] [.iff (.neg (.atom 0)) (.neg (.atom 1))] rfl)
          (by v0mem) (by v0mem))
  | .and a b => v0PropIffCongBin .and rfl _ _ _ _
      (v0PropIffCong env₁ env₂ Γ hatom a) (v0PropIffCong env₁ env₂ Γ hatom b)
  | .or a b => v0PropIffCongBin .or rfl _ _ _ _
      (v0PropIffCong env₁ env₂ Γ hatom a) (v0PropIffCong env₁ env₂ Γ hatom b)
  | .imp a b => v0PropIffCongBin .imp rfl _ _ _ _
      (v0PropIffCong env₁ env₂ Γ hatom a) (v0PropIffCong env₁ env₂ Γ hatom b)
  | .iff a b => v0PropIffCongBin .iff rfl _ _ _ _
      (v0PropIffCong env₁ env₂ Γ hatom a) (v0PropIffCong env₁ env₂ Γ hatom b)
  | .xorS a b => v0PropIffCongBin .xorS rfl _ _ _ _
      (v0PropIffCong env₁ env₂ Γ hatom a) (v0PropIffCong env₁ env₂ Γ hatom b)
  | .majS a b c =>
      v0Cut1 _ (v0PropIffCong env₁ env₂ Γ hatom a)
        (v0Cut1 _ (v0WeakL _ (v0PropIffCong env₁ env₂ Γ hatom b))
          (v0Cut1 _ (v0WeakL _ (v0WeakL _ (v0PropIffCong env₁ env₂ Γ hatom c)))
            (v0W (buildV0ExtTT
              (v0EnvOf [a.toSigmaB0 env₁, a.toSigmaB0 env₂, b.toSigmaB0 env₁, b.toSigmaB0 env₂,
                c.toSigmaB0 env₁, c.toSigmaB0 env₂]) 6
              [.iff (.atom 0) (.atom 1), .iff (.atom 2) (.atom 3), .iff (.atom 4) (.atom 5)]
              [.iff (.majS (.atom 0) (.atom 2) (.atom 4)) (.majS (.atom 1) (.atom 3) (.atom 5))] rfl)
              (by v0mem) (by v0mem))))

/-- Derived `V0ExtProof` modus ponens (`Γ ⇒ φ → ψ, Δ` and `Γ ⇒ φ, Δ` imply `Γ ⇒ ψ, Δ`). -/
def v0ImpElim {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form)
    (h1 : V0ExtProof Γ (φ.imp ψ :: Δ)) (h2 : V0ExtProof Γ (φ :: Δ)) :
    V0ExtProof Γ (ψ :: Δ) := by
  have htab : V0ExtProof [φ.imp ψ, φ] [ψ] :=
    buildV0ExtTT (v0EnvOf [φ, ψ]) 2 [.imp (.atom 0) (.atom 1), .atom 0] [.atom 1] rfl
  have h3 : V0ExtProof (φ.imp ψ :: φ :: Γ) (ψ :: Δ) := v0W htab (by v0mem) (by v0mem)
  have h1' : V0ExtProof (φ :: Γ) (φ.imp ψ :: ψ :: Δ) :=
    v0W h1 (fun _ h => List.mem_cons_of_mem _ h) (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  have h4 : V0ExtProof (φ :: Γ) (ψ :: Δ) := .cut (φ.imp ψ) h1' h3
  have h2' : V0ExtProof Γ (φ :: ψ :: Δ) :=
    v0W h2 (fun _ h => h) (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  exact .cut φ h2' h4

/-- Derived `V0ExtProof` right implication introduction (`φ :: Γ ⇒ ψ :: Δ` implies `Γ ⇒ (φ → ψ) :: Δ`). -/
def v0ImpR {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form)
    (h : V0ExtProof (φ :: Γ) (ψ :: Δ)) : V0ExtProof Γ (φ.imp ψ :: Δ) :=
  v0Weaken (fun _ h => h)
    (fun x hx => by rcases List.mem_cons.mp hx with rfl | hr; exact List.mem_cons_self; exact hr)
    (.orR₁ (.neg φ) ψ (v0SwapR _ _ (.orR₂ (.neg φ) ψ (v0SwapR _ _ (.negR φ h)))))

/-- Derived `V0ExtProof` biconditional introduction. -/
def v0IffR {Γ Δ : List SigmaB0Form} (φ ψ : SigmaB0Form)
    (h1 : V0ExtProof (φ :: Γ) (ψ :: Δ)) (h2 : V0ExtProof (ψ :: Γ) (φ :: Δ)) :
    V0ExtProof Γ (φ.iff ψ :: Δ) :=
  .andR (φ.imp ψ) (ψ.imp φ) (v0ImpR φ ψ h1) (v0ImpR ψ φ h2)

/-- Derived `V0ExtProof` biconditional symmetry (`φ ↔ ψ ⊢ ψ ↔ φ`). -/
def v0IffSymm (φ ψ : SigmaB0Form) : V0ExtProof [φ.iff ψ] [ψ.iff φ] :=
  buildV0ExtTT (v0EnvOf [φ, ψ]) 2 [.iff (.atom 0) (.atom 1)] [.iff (.atom 1) (.atom 0)] rfl

/-- Derived `V0ExtProof` biconditional transitivity (`φ ↔ ψ, ψ ↔ χ ⊢ φ ↔ χ`). -/
def v0IffTrans (φ ψ χ : SigmaB0Form) : V0ExtProof [φ.iff ψ, ψ.iff χ] [φ.iff χ] :=
  buildV0ExtTT (v0EnvOf [φ, ψ, χ]) 3
    [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)] [.iff (.atom 0) (.atom 2)] rfl

/-- Derived `V0ExtProof` biconditional congruence for `.mem` (`t₁ = t₂ ⊢ t₁ ∈ X ↔ t₂ ∈ X`). -/
def v0MemIffEq (t₁ t₂ : NumTerm) (X : Nat) :
    V0ExtProof [.eq t₁ t₂] [(SigmaB0Form.mem t₁ X).iff (.mem t₂ X)] :=
  v0IffR (.mem t₁ X) (.mem t₂ X)
    (v0W (.basicMemCong t₁ t₂ X) (by v0mem) (by v0mem))
    (v0Cut1 (.eq t₂ t₁) (v0W (.ofV0 (.basicEqSymm t₁ t₂)) (by v0mem) (by v0mem))
      (v0W (.basicMemCong t₂ t₁ X) (by v0mem) (by v0mem)))

/-- Derived `V0ExtProof` pure-arithmetic theorem `[] ⇒ [φ]` when `φ` is a valid arithmetic atom. -/
def v0ArithTrue (φ : SigmaB0Form) (ha : φ.isArithAtom = true)
    (hv : ∀ ρ L : Nat → Nat, satArithAtom ρ L φ = true) :
    V0ExtProof [] [φ] :=
  .basicArith (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact ha)
    (fun ρ L _ => ⟨φ, List.mem_cons_self, hv ρ L⟩)

/-- Derived `V0ExtProof` pure-arithmetic contradiction `[φ] ⇒ []` when `φ` is unsatisfiable. -/
def v0ArithFalse (φ : SigmaB0Form) (ha : φ.isArithAtom = true)
    (hv : ∀ ρ L : Nat → Nat, satArithAtom ρ L φ = false) :
    V0ExtProof [φ] [] :=
  .basicArith (fun ψ hψ => by rcases List.mem_singleton.mp hψ with rfl; exact ha)
    (fun ρ L h => by have h1 := h φ List.mem_cons_self; rw [hv ρ L] at h1; cases h1)

/-- Derived `V0ExtProof` rule for discharging an antecedent `s < b` on `bAllL`. -/
def v0BAllInst {Γ Δ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ : SigmaB0Form)
    (hlt : V0ExtProof Γ (.lt s b :: Δ))
    (hbody : V0ExtProof (φ.substNum x s :: Γ) Δ) :
    V0ExtProof (.bAll x b φ :: Γ) Δ :=
  .cut (.lt s b) (v0WeakL (.bAll x b φ) hlt) (.bAllL x b s φ hbody)

/-- Derived `V0ExtProof` rule for `bExR` when `s < b` is already provable from `Γ`. -/
def v0BExIntro {Γ Δ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ : SigmaB0Form)
    (hlt : V0ExtProof Γ (.lt s b :: Δ))
    (hbody : V0ExtProof Γ (φ.substNum x s :: Δ)) :
    V0ExtProof Γ (.bEx x b φ :: Δ) :=
  .cut (.lt s b)
    (v0Weaken (fun _ h => h)
      (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
      hlt)
    (.bExR x b s φ hbody)

/-- Derived `V0ExtProof` bounded-universal implication lifting (`∀x < b, φ ⇒ ∀x < b, ψ` from
pointwise `z < b, φ[z/x] ⇒ ψ[z/x]`). -/
def v0BAllMono {Γ Δ : List SigmaB0Form} (x z : Nat) (b : NumTerm) (φ ψ : SigmaB0Form)
    (hfresh : x < z ∧ b.maxVar < z ∧ φ.maxVar < z ∧ ψ.maxVar < z ∧
      (∀ γ ∈ Γ, γ.maxVar < z) ∧ (∀ δ ∈ Δ, δ.maxVar < z))
    (hstep : V0ExtProof (.lt (.var z) b :: φ.substNum x (.var z) :: Γ)
      (ψ.substNum x (.var z) :: Δ)) :
    V0ExtProof (.bAll x b φ :: Γ) (.bAll x b ψ :: Δ) :=
  .bAllR x z b ψ
    ⟨hfresh.2.1, hfresh.2.2.2.1, fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | hr
      · dsimp only [SigmaB0Form.maxVar]
        exact Nat.max_lt.mpr ⟨hfresh.1, Nat.max_lt.mpr ⟨hfresh.2.1, hfresh.2.2.1⟩⟩
      · exact hfresh.2.2.2.2.1 γ hr,
      hfresh.2.2.2.2.2⟩
    (v0W (.bAllL x b (.var z) φ (v0SwapL _ _ hstep)) (by v0mem) (fun _ h => h))

/-- Structural connective/quantifier size of a `SigmaB0Form` (invariant under `freshen` and
`substNum`). -/
def formSize : SigmaB0Form → Nat
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => 1
  | .neg φ => formSize φ + 1
  | .and φ ψ | .or φ ψ => formSize φ + formSize ψ + 1
  | .bAll _ _ φ | .bEx _ _ φ => formSize φ + 1

private theorem formSize_freshen (ren : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (next : Nat), formSize (φ.freshen ren next).1 = formSize φ
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => rfl
  | .neg φ, next => by
      dsimp only [SigmaB0Form.freshen, formSize]; rw [formSize_freshen ren φ next]
  | .and φ ψ, next | .or φ ψ, next => by
      dsimp only [SigmaB0Form.freshen, formSize]
      rw [formSize_freshen ren φ next, formSize_freshen ren ψ _]
  | .bAll x _ φ, next | .bEx x _ φ, next => by
      dsimp only [SigmaB0Form.freshen, formSize]
      rw [formSize_freshen (updateEnv ren x next) φ (next + 1)]

private theorem formSize_substNumRaw (x : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0Form, formSize (φ.substNumRaw x s) = formSize φ
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => rfl
  | .neg φ => by
      dsimp only [SigmaB0Form.substNumRaw, formSize]; rw [formSize_substNumRaw x s φ]
  | .and φ ψ | .or φ ψ => by
      dsimp only [SigmaB0Form.substNumRaw, formSize]
      rw [formSize_substNumRaw x s φ, formSize_substNumRaw x s ψ]
  | .bAll y _ φ | .bEx y _ φ => by
      dsimp only [SigmaB0Form.substNumRaw, formSize]
      by_cases hy : y = x <;> simp [hy, formSize_substNumRaw x s φ]

/-- `SigmaB0Form.substNum` preserves `formSize`. -/
@[simp] theorem formSize_substNum (x : Nat) (s : NumTerm) (φ : SigmaB0Form) :
    formSize (φ.substNum x s) = formSize φ := by
  dsimp only [SigmaB0Form.substNum]
  rw [formSize_substNumRaw, formSize_freshen]

/-- Semantic satisfaction of a list of arithmetic-atom side-conditions. -/
def satArithList (A : List SigmaB0Form) (ρ L : Nat → Nat) : Prop :=
  ∀ γ ∈ A, satArithAtom ρ L γ = true

private theorem le_listMaxVar {γ : SigmaB0Form} :
    ∀ {Γ : List SigmaB0Form}, γ ∈ Γ → γ.maxVar ≤ listMaxVar Γ
  | [], h => by cases h
  | δ :: rest, h => by
      rcases List.mem_cons.mp h with rfl | hr
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_listMaxVar hr) (Nat.le_max_right _ _)

/-- Evaluate a `NumTerm` under a symbolic variable substitution `sub : Nat → NumTerm`, followed by
semantic evaluation under `(ρ, L)`. -/
def evalSub (sub : Nat → NumTerm) (ρ L : Nat → Nat) (t : NumTerm) : Nat :=
  t.evalLen (fun x => (sub x).evalLen ρ L) L

/-- Semantic evaluation of `evalSub .var ρ L t` is identical to `t.evalLen ρ L`. -/
@[simp] theorem evalSub_var (ρ L : Nat → Nat) (t : NumTerm) :
    evalSub NumTerm.var ρ L t = t.evalLen ρ L := rfl

/-- Symbolic shape equivalence between two `SigmaB0Form`s under arithmetic-atom side-conditions `A`
and symbolic substitutions `sub₁, sub₂`, avoiding manual `freshen` / `substNumRaw` unfolding. -/
def SameArithShapeEnv (A : List SigmaB0Form) (sub₁ sub₂ : Nat → NumTerm) :
    SigmaB0Form → SigmaB0Form → Prop
  | .eq a₁ b₁, .eq a₂ b₂ =>
      ∀ ρ L, satArithList A ρ L →
        ((evalSub sub₁ ρ L a₁ = evalSub sub₁ ρ L b₁) ↔
          (evalSub sub₂ ρ L a₂ = evalSub sub₂ ρ L b₂))
  | .le a₁ b₁, .le a₂ b₂ =>
      ∀ ρ L, satArithList A ρ L →
        ((evalSub sub₁ ρ L a₁ ≤ evalSub sub₁ ρ L b₁) ↔
          (evalSub sub₂ ρ L a₂ ≤ evalSub sub₂ ρ L b₂))
  | .lt a₁ b₁, .lt a₂ b₂ =>
      ∀ ρ L, satArithList A ρ L →
        ((evalSub sub₁ ρ L a₁ < evalSub sub₁ ρ L b₁) ↔
          (evalSub sub₂ ρ L a₂ < evalSub sub₂ ρ L b₂))
  | .mem t₁ X₁, .mem t₂ X₂ =>
      X₁ = X₂ ∧ ∀ ρ L, satArithList A ρ L → evalSub sub₁ ρ L t₁ = evalSub sub₂ ρ L t₂
  | .const b₁, .const b₂ => b₁ = b₂
  | .neg φ₁, .neg φ₂ => SameArithShapeEnv A sub₁ sub₂ φ₁ φ₂
  | .and φ₁ ψ₁, .and φ₂ ψ₂ =>
      SameArithShapeEnv A sub₁ sub₂ φ₁ φ₂ ∧ SameArithShapeEnv A sub₁ sub₂ ψ₁ ψ₂
  | .or φ₁ ψ₁, .or φ₂ ψ₂ =>
      SameArithShapeEnv A sub₁ sub₂ φ₁ φ₂ ∧ SameArithShapeEnv A sub₁ sub₂ ψ₁ ψ₂
  | .bAll x₁ b₁ φ₁, .bAll x₂ b₂ φ₂ =>
      (∀ ρ L, satArithList A ρ L → evalSub sub₁ ρ L b₁ = evalSub sub₂ ρ L b₂) ∧
      ∀ t : NumTerm, SameArithShapeEnv A (updateEnv sub₁ x₁ t) (updateEnv sub₂ x₂ t) φ₁ φ₂
  | .bEx x₁ b₁ φ₁, .bEx x₂ b₂ φ₂ =>
      (∀ ρ L, satArithList A ρ L → evalSub sub₁ ρ L b₁ = evalSub sub₂ ρ L b₂) ∧
      ∀ t : NumTerm, SameArithShapeEnv A (updateEnv sub₁ x₁ t) (updateEnv sub₂ x₂ t) φ₁ φ₂
  | _, _ => False

private theorem evalLen_congr_maxVar (ρ₁ ρ₂ L : Nat → Nat) :
    ∀ t : NumTerm, (∀ x ≤ t.maxVar, ρ₁ x = ρ₂ x) → t.evalLen ρ₁ L = t.evalLen ρ₂ L
  | .var x, h => h x (Nat.le_refl x)
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add t₁ t₂, h => by
      dsimp only [NumTerm.evalLen]
      rw [evalLen_congr_maxVar ρ₁ ρ₂ L t₁ (fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _))),
        evalLen_congr_maxVar ρ₁ ρ₂ L t₂ (fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _)))]
  | .mul t₁ t₂, h => by
      dsimp only [NumTerm.evalLen]
      rw [evalLen_congr_maxVar ρ₁ ρ₂ L t₁ (fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _))),
        evalLen_congr_maxVar ρ₁ ρ₂ L t₂ (fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _)))]

private theorem sameArithShapeEnv_congr {A : List SigmaB0Form} :
    ∀ {φ₁ φ₂ : SigmaB0Form} {s₁ s₁' s₂ s₂' : Nat → NumTerm},
      (∀ x ≤ φ₁.maxVar, ∀ ρ L, satArithList A ρ L → (s₁ x).evalLen ρ L = (s₁' x).evalLen ρ L) →
      (∀ x ≤ φ₂.maxVar, ∀ ρ L, satArithList A ρ L → (s₂ x).evalLen ρ L = (s₂' x).evalLen ρ L) →
      SameArithShapeEnv A s₁ s₂ φ₁ φ₂ → SameArithShapeEnv A s₁' s₂' φ₁ φ₂ := by
  intro φ₁
  induction φ₁ with
  | eq a₁ b₁ | le a₁ b₁ | lt a₁ b₁ =>
      intro φ₂ s₁ s₁' s₂ s₂' h1 h2 h
      cases φ₂ <;> try exact False.elim h
      rename_i a₂ b₂
      intro ρ L hA
      have ha1 := evalLen_congr_maxVar _ _ L a₁ fun x hx => h1 x (Nat.le_trans hx (Nat.le_max_left _ _)) ρ L hA
      have hb1 := evalLen_congr_maxVar _ _ L b₁ fun x hx => h1 x (Nat.le_trans hx (Nat.le_max_right _ _)) ρ L hA
      have ha2 := evalLen_congr_maxVar _ _ L a₂ fun x hx => h2 x (Nat.le_trans hx (Nat.le_max_left _ _)) ρ L hA
      have hb2 := evalLen_congr_maxVar _ _ L b₂ fun x hx => h2 x (Nat.le_trans hx (Nat.le_max_right _ _)) ρ L hA
      dsimp only [evalSub] at ha1 hb1 ha2 hb2 ⊢
      rw [← ha1, ← hb1, ← ha2, ← hb2]; exact h ρ L hA
  | mem t₁ X₁ =>
      intro φ₂ s₁ s₁' s₂ s₂' h1 h2 h
      cases φ₂ <;> try exact False.elim h
      rename_i t₂ X₂
      refine ⟨h.1, fun ρ L hA => ?_⟩
      dsimp only [evalSub]
      rw [← evalLen_congr_maxVar _ _ L t₁ (fun x hx => h1 x hx ρ L hA),
        ← evalLen_congr_maxVar _ _ L t₂ (fun x hx => h2 x hx ρ L hA)]
      exact h.2 ρ L hA
  | const b₁ =>
      intro φ₂ _ _ _ _ _ _ h; cases φ₂ <;> try exact False.elim h
      exact h
  | neg φ₁ ih =>
      intro φ₂ s₁ s₁' s₂ s₂' h1 h2 h; cases φ₂ <;> try exact False.elim h
      exact ih h1 h2 h
  | and φ₁ ψ₁ ih1 ih2 | or φ₁ ψ₁ ih1 ih2 =>
      intro φ₂ s₁ s₁' s₂ s₂' h1 h2 h
      cases φ₂ <;> try exact False.elim h
      exact ⟨ih1 (fun x hx => h1 x (Nat.le_trans hx (Nat.le_max_left _ _)))
        (fun x hx => h2 x (Nat.le_trans hx (Nat.le_max_left _ _))) h.1,
        ih2 (fun x hx => h1 x (Nat.le_trans hx (Nat.le_max_right _ _)))
        (fun x hx => h2 x (Nat.le_trans hx (Nat.le_max_right _ _))) h.2⟩
  | bAll x₁ b₁ φ₁ ih | bEx x₁ b₁ φ₁ ih =>
      intro φ₂ s₁ s₁' s₂ s₂' h1 h2 h
      cases φ₂ <;> try exact False.elim h
      rename_i x₂ b₂ φ₂
      refine ⟨fun ρ L hA => ?_, fun t => ih ?_ ?_ (h.2 t)⟩
      · dsimp only [evalSub]
        rw [← evalLen_congr_maxVar _ _ L b₁ (fun x hx =>
              h1 x (Nat.le_trans hx (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))) ρ L hA),
          ← evalLen_congr_maxVar _ _ L b₂ (fun x hx =>
              h2 x (Nat.le_trans hx (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))) ρ L hA)]
        exact h.1 ρ L hA
      · intro x hx ρ L hA
        by_cases hxx : x = x₁
        · subst hxx; simp
        · rw [updateEnv_ne _ _ hxx, updateEnv_ne _ _ hxx]
          exact h1 x (Nat.le_trans hx (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) ρ L hA
      · intro x hx ρ L hA
        by_cases hxx : x = x₂
        · subst hxx; simp
        · rw [updateEnv_ne _ _ hxx, updateEnv_ne _ _ hxx]
          exact h2 x (Nat.le_trans hx (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) ρ L hA

private theorem sameArithShapeEnv_symm {A : List SigmaB0Form} :
    ∀ {φ₁ φ₂ : SigmaB0Form} {s₁ s₂ : Nat → NumTerm},
      SameArithShapeEnv A s₁ s₂ φ₁ φ₂ → SameArithShapeEnv A s₂ s₁ φ₂ φ₁ := by
  intro φ₁
  induction φ₁ with
  | eq _ _ | le _ _ | lt _ _ =>
      intro φ₂ _ _ h; cases φ₂ <;> try exact False.elim h
      exact fun ρ L hA => (h ρ L hA).symm
  | mem _ _ =>
      intro φ₂ _ _ h; cases φ₂ <;> try exact False.elim h
      exact ⟨h.1.symm, fun ρ L hA => (h.2 ρ L hA).symm⟩
  | const _ =>
      intro φ₂ _ _ h; cases φ₂ <;> try exact False.elim h
      exact h.symm
  | neg _ ih =>
      intro φ₂ _ _ h; cases φ₂ <;> try exact False.elim h
      exact ih h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      intro φ₂ _ _ h; cases φ₂ <;> try exact False.elim h
      exact ⟨ih1 h.1, ih2 h.2⟩
  | bAll _ _ _ ih | bEx _ _ _ ih =>
      intro φ₂ _ _ h; cases φ₂ <;> try exact False.elim h
      exact ⟨fun ρ L hA => (h.1 ρ L hA).symm, fun t => ih (h.2 t)⟩

/-- Reflexivity of `SameArithShapeEnv` whenever the two symbolic environments agree under `A`. -/
theorem sameArithShapeEnv_self (A : List SigmaB0Form) :
    ∀ (φ : SigmaB0Form) (s₁ s₂ : Nat → NumTerm),
      (∀ x ≤ φ.maxVar, ∀ ρ L, satArithList A ρ L → (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L) →
      SameArithShapeEnv A s₁ s₂ φ φ
  | .eq a b, s₁, s₂, h | .le a b, s₁, s₂, h | .lt a b, s₁, s₂, h => fun ρ L hA => by
      have ha := evalLen_congr_maxVar _ _ L a fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _)) ρ L hA
      have hb := evalLen_congr_maxVar _ _ L b fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _)) ρ L hA
      dsimp only [evalSub]; rw [ha, hb]
  | .mem t _, s₁, s₂, h =>
      ⟨rfl, fun ρ L hA => evalLen_congr_maxVar _ _ L t fun x hx => h x hx ρ L hA⟩
  | .const _, _, _, _ => rfl
  | .neg φ, s₁, s₂, h => sameArithShapeEnv_self A φ s₁ s₂ h
  | .and φ ψ, s₁, s₂, h | .or φ ψ, s₁, s₂, h =>
      ⟨sameArithShapeEnv_self A φ s₁ s₂ (fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _))),
       sameArithShapeEnv_self A ψ s₁ s₂ (fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _)))⟩
  | .bAll x b φ, s₁, s₂, h | .bEx x b φ, s₁, s₂, h =>
      ⟨fun ρ L hA => evalLen_congr_maxVar _ _ L b fun y hy =>
        h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))) ρ L hA,
       fun t => sameArithShapeEnv_self A φ (updateEnv s₁ x t) (updateEnv s₂ x t) fun y hy ρ L hA => by
        by_cases hyx : y = x
        · subst hyx; simp
        · rw [updateEnv_ne _ _ hyx, updateEnv_ne _ _ hyx]
          exact h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) ρ L hA⟩

private theorem sameArithShapeEnv_freshen_left {A : List SigmaB0Form} :
    ∀ (φ₁ φ₂ : SigmaB0Form) (ren : Nat → Nat) (next : Nat) (s₁ s₂ : Nat → NumTerm),
      (∀ x ≤ φ₁.maxVar, ren x < next) →
      SameArithShapeEnv A (fun x => s₁ (ren x)) s₂ φ₁ φ₂ →
      SameArithShapeEnv A s₁ s₂ (φ₁.freshen ren next).1 φ₂ := by
  intro φ₁
  induction φ₁ with
  | eq a₁ b₁ | le a₁ b₁ | lt a₁ b₁ =>
      intro φ₂ ren _ s₁ s₂ _ h; cases φ₂ <;> try exact False.elim h
      intro ρ L hA; dsimp only [SigmaB0Form.freshen, evalSub]
      rw [NumTerm.evalLen_mapVar ren _ _ L a₁ (fun _ _ => rfl),
        NumTerm.evalLen_mapVar ren _ _ L b₁ (fun _ _ => rfl)]
      exact h ρ L hA
  | mem t₁ X₁ =>
      intro φ₂ ren _ s₁ s₂ _ h; cases φ₂ <;> try exact False.elim h
      refine ⟨h.1, fun ρ L hA => ?_⟩
      dsimp only [SigmaB0Form.freshen, evalSub]
      rw [NumTerm.evalLen_mapVar ren _ _ L t₁ (fun _ _ => rfl)]; exact h.2 ρ L hA
  | const _ =>
      intro φ₂ _ _ _ _ _ h; cases φ₂ <;> try exact False.elim h
      exact h
  | neg _ ih =>
      intro φ₂ ren next s₁ s₂ hlt h; cases φ₂ <;> try exact False.elim h
      exact ih _ ren next s₁ s₂ hlt h
  | and φ₁ ψ₁ ih1 ih2 | or φ₁ ψ₁ ih1 ih2 =>
      intro φ₂ ren next s₁ s₂ hlt h; cases φ₂ <;> try exact False.elim h
      exact ⟨ih1 _ ren next s₁ s₂ (fun x hx => hlt x (Nat.le_trans hx (Nat.le_max_left _ _))) h.1,
        ih2 _ ren (φ₁.freshen ren next).2 s₁ s₂
          (fun x hx => Nat.lt_of_lt_of_le (hlt x (Nat.le_trans hx (Nat.le_max_right _ _)))
            (φ₁.freshen_le_snd ren next)) h.2⟩
  | bAll x₁ b₁ φ₁ ih | bEx x₁ b₁ φ₁ ih =>
      intro φ₂ ren next s₁ s₂ hlt h; cases φ₂ <;> try exact False.elim h
      rename_i x₂ b₂ φ₂
      refine ⟨fun ρ L hA => ?_, fun t => ih φ₂ (updateEnv ren x₁ next) (next + 1)
        (updateEnv s₁ next t) (updateEnv s₂ x₂ t) ?_ (sameArithShapeEnv_congr ?_ (fun _ _ _ _ _ => rfl) (h.2 t))⟩
      · dsimp only [evalSub]; rw [NumTerm.evalLen_mapVar ren _ _ L b₁ (fun _ _ => rfl)]; exact h.1 ρ L hA
      · intro y hy
        by_cases hyx : y = x₁
        · subst hyx; rw [updateEnv_same]; exact Nat.lt_succ_self next
        · rw [updateEnv_ne _ _ hyx]
          exact Nat.lt_succ_of_lt (hlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
      · intro y hy ρ L _
        by_cases hyx : y = x₁
        · subst hyx; simp
        · have hne : ren y ≠ next := Nat.ne_of_lt (hlt y
            (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          simp [updateEnv, hyx, hne]

private theorem evalSub_substNum (x : Nat) (s : NumTerm) (s₁ : Nat → NumTerm) (ρ L : Nat → Nat)
    (t : NumTerm) :
    evalSub s₁ ρ L (t.substNum x s) =
      t.evalLen (updateEnv (fun y => (s₁ y).evalLen ρ L) x (evalSub s₁ ρ L s)) L :=
  NumTerm.evalLen_substNum x s _ L t

private theorem sameArithShapeEnv_substNumRaw_left {A : List SigmaB0Form} (x : Nat) (s : NumTerm) :
    ∀ (φ₁ φ₂ : SigmaB0Form) (s₁ s₂ : Nat → NumTerm),
      φ₁.boundVarsGe (s.maxVar + 1) →
      (∀ y ≤ s.maxVar, s₁ y = .var y) →
      SameArithShapeEnv A (updateEnv s₁ x s) s₂ φ₁ φ₂ →
      SameArithShapeEnv A s₁ s₂ (φ₁.substNumRaw x s) φ₂ := by
  intro φ₁
  induction φ₁ with
  | eq a₁ b₁ | le a₁ b₁ | lt a₁ b₁ =>
      intro φ₂ s₁ s₂ _ hs₁ h; cases φ₂ <;> try exact False.elim h
      intro ρ L hA
      have hs : evalSub s₁ ρ L s = s.evalLen ρ L :=
        evalLen_congr_maxVar _ _ L s fun y hy => by rw [hs₁ y hy]; rfl
      have hupd : updateEnv (fun y => (s₁ y).evalLen ρ L) x (evalSub s₁ ρ L s) =
          fun y => (updateEnv s₁ x s y).evalLen ρ L := by
        funext y; by_cases hy : y = x <;> simp [updateEnv, hy, hs]
      rw [evalSub_substNum, evalSub_substNum, hupd]; exact h ρ L hA
  | mem t₁ X₁ =>
      intro φ₂ s₁ s₂ _ hs₁ h; cases φ₂ <;> try exact False.elim h
      refine ⟨h.1, fun ρ L hA => ?_⟩
      have hs : evalSub s₁ ρ L s = s.evalLen ρ L :=
        evalLen_congr_maxVar _ _ L s fun y hy => by rw [hs₁ y hy]; rfl
      have hupd : updateEnv (fun y => (s₁ y).evalLen ρ L) x (evalSub s₁ ρ L s) =
          fun y => (updateEnv s₁ x s y).evalLen ρ L := by
        funext y; by_cases hy : y = x <;> simp [updateEnv, hy, hs]
      rw [evalSub_substNum, hupd]; exact h.2 ρ L hA
  | const _ =>
      intro φ₂ _ _ _ _ h; cases φ₂ <;> try exact False.elim h
      exact h
  | neg _ ih =>
      intro φ₂ s₁ s₂ hbv hs₁ h; cases φ₂ <;> try exact False.elim h
      exact ih _ s₁ s₂ hbv hs₁ h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      intro φ₂ s₁ s₂ hbv hs₁ h; cases φ₂ <;> try exact False.elim h
      exact ⟨ih1 _ s₁ s₂ hbv.1 hs₁ h.1, ih2 _ s₁ s₂ hbv.2 hs₁ h.2⟩
  | bAll y₁ b₁ φ₁ ih | bEx y₁ b₁ φ₁ ih =>
      intro φ₂ s₁ s₂ hbv hs₁ h; cases φ₂ <;> try exact False.elim h
      rename_i y₂ b₂ φ₂
      dsimp only [SigmaB0Form.substNumRaw, SameArithShapeEnv]
      have hs : ∀ ρ L, evalSub s₁ ρ L s = s.evalLen ρ L := fun ρ L =>
        evalLen_congr_maxVar _ _ L s fun y hy => by rw [hs₁ y hy]; rfl
      refine ⟨fun ρ L hA => ?_, fun t => ?_⟩
      · have hupd : updateEnv (fun y => (s₁ y).evalLen ρ L) x (evalSub s₁ ρ L s) =
            fun y => (updateEnv s₁ x s y).evalLen ρ L := by
          funext y; by_cases hy : y = x <;> simp [updateEnv, hy, hs ρ L]
        rw [evalSub_substNum, hupd]; exact h.1 ρ L hA
      · by_cases hyx : y₁ = x
        · subst hyx; simp only [↓reduceIte]
          exact sameArithShapeEnv_congr
            (fun z _ ρ L _ => by by_cases hz : z = y₁ <;> simp [updateEnv, hz])
            (fun _ _ _ _ _ => rfl) (h.2 t)
        · simp only [hyx, ↓reduceIte]
          have hy₁_gt : s.maxVar < y₁ := by have := hbv.1; omega
          exact ih φ₂ (updateEnv s₁ y₁ t) (updateEnv s₂ y₂ t) hbv.2
            (fun z hz => by
              have hne : z ≠ y₁ := Nat.ne_of_lt (Nat.lt_of_le_of_lt hz hy₁_gt)
              rw [updateEnv_ne _ _ hne, hs₁ z hz])
            (sameArithShapeEnv_congr
              (fun z _ ρ L _ => by
                by_cases hzy : z = y₁
                · subst hzy; simp [updateEnv, hyx]
                · by_cases hzx : z = x <;> simp [updateEnv, hzy, hzx, Ne.symm hyx])
              (fun _ _ _ _ _ => rfl) (h.2 t))

/-- `SameArithShapeEnv` lifts `substNum` on the left cleanly to `updateEnv`. -/
theorem sameArithShapeEnv_substNum_left {A : List SigmaB0Form} (x : Nat) (s : NumTerm)
    (φ₁ φ₂ : SigmaB0Form) (s₂ : Nat → NumTerm)
    (h : SameArithShapeEnv A (updateEnv NumTerm.var x s) s₂ φ₁ φ₂) :
    SameArithShapeEnv A NumTerm.var s₂ (φ₁.substNum x s) φ₂ := by
  dsimp only [SigmaB0Form.substNum]
  let next := max φ₁.maxVar s.maxVar + 1
  have hbv : (φ₁.freshen id next).1.boundVarsGe (s.maxVar + 1) :=
    boundVarsGe_mono (by dsimp only [next]; omega) _ (φ₁.freshen_boundVarsGe id next)
  exact sameArithShapeEnv_substNumRaw_left x s (φ₁.freshen id next).1 φ₂ NumTerm.var s₂ hbv
    (fun _ _ => rfl)
    (sameArithShapeEnv_freshen_left φ₁ φ₂ id next (updateEnv NumTerm.var x s) s₂
      (fun y hy => by dsimp only [id, next]; omega) h)

private def v0OfSameArithShapeFwd (A : List SigmaB0Form)
    (hA : ∀ γ ∈ A, γ.isArithAtom = true) :
    ∀ (fuel : Nat) (φ₁ φ₂ : SigmaB0Form), formSize φ₁ ≤ fuel →
      SameArithShapeEnv A NumTerm.var NumTerm.var φ₁ φ₂ →
      V0ExtProof (A ++ [φ₁]) [φ₂]
  | 0, φ₁, _, hsz, _ => by
      have : 1 ≤ formSize φ₁ := by cases φ₁ <;> simp [formSize]
      omega
  | fuel + 1, φ₁, φ₂, hsz, h => by
      have hAatom : ∀ (a b : SigmaB0Form), a.isArithAtom = true → b.isArithAtom = true →
          ∀ ψ ∈ (A ++ [a]) ++ [b], ψ.isArithAtom = true := fun a b ha hb ψ hψ => by
        rcases List.mem_append.mp hψ with hL | hR
        · rcases List.mem_append.mp hL with h1 | h2
          · exact hA ψ h1
          · rcases List.mem_singleton.mp h2 with rfl; exact ha
        · rcases List.mem_singleton.mp hR with rfl; exact hb
      have hSwapApp : ∀ {B : List SigmaB0Form} {p : SigmaB0Form} {Δ},
          V0ExtProof (B ++ [p]) Δ → V0ExtProof (p :: B) Δ :=
        fun π => v0W π (by v0mem) (fun _ h => h)
      have hAppSwap : ∀ {B : List SigmaB0Form} {p : SigmaB0Form} {Δ},
          V0ExtProof (p :: B) Δ → V0ExtProof (B ++ [p]) Δ :=
        fun π => v0W π (by v0mem) (fun _ h => h)
      cases φ₁ with
      | eq a₁ b₁ | le a₁ b₁ | lt a₁ b₁ =>
          cases φ₂ <;> try exact False.elim h
          exact V0ExtProof.basicArith (hAatom _ _ rfl rfl) (fun ρ L ha =>
            ⟨_, List.mem_cons_self, decide_eq_true ((h ρ L (fun γ hγ =>
              ha γ (List.mem_append_left _ hγ))).mp
              (of_decide_eq_true (ha _ (List.mem_append_right _ List.mem_cons_self))))⟩)
      | mem t₁ X₁ =>
          cases φ₂ <;> try exact False.elim h
          rename_i t₂ X₂
          rcases h with ⟨rfl, heq⟩
          have he12 : V0ExtProof A [.eq t₁ t₂] :=
            V0ExtProof.basicArith
              (fun ψ hψ => by
                rcases List.mem_append.mp hψ with h1 | h2
                · exact hA ψ h1
                · rcases List.mem_singleton.mp h2 with rfl; rfl)
              (fun ρ L ha => ⟨.eq t₁ t₂, List.mem_cons_self, decide_eq_true (heq ρ L ha)⟩)
          exact v0Cut1 (.eq t₁ t₂) (v0W he12 (fun γ hγ => List.mem_append_left _ hγ) (fun _ h => h))
            (v0W (.basicMemCong t₁ t₂ X₁) (by v0mem) (by v0mem))
      | const b₁ =>
          cases φ₂ <;> try exact False.elim h
          rename_i b₂; have hb : b₁ = b₂ := h; subst hb
          exact v0W (.ax (.const b₁)) (by v0mem) (by v0mem)
      | neg ψ₁ =>
          cases φ₂ <;> try exact False.elim h
          rename_i ψ₂
          have hsz2 : formSize ψ₂ ≤ fuel := by
            have hEq : ∀ {a b : SigmaB0Form} {s₁ s₂ : Nat → NumTerm},
                SameArithShapeEnv A s₁ s₂ a b → formSize a = formSize b := by
              intro a; induction a with
              | eq _ _ | le _ _ | lt _ _ | mem _ _ | const _ =>
                  intro b _ _ hs; cases b <;> first | exact False.elim hs | rfl
              | neg _ ih =>
                  intro b _ _ hs; cases b <;> try exact False.elim hs
                  simp [formSize, ih hs]
              | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
                  intro b _ _ hs; cases b <;> try exact False.elim hs
                  simp [formSize, ih1 hs.1, ih2 hs.2]
              | bAll _ _ _ ih | bEx _ _ _ ih =>
                  intro b _ _ hs; cases b <;> try exact False.elim hs
                  simp [formSize, ih (hs.2 .zero)]
            rw [← hEq (a := ψ₁) (b := ψ₂) h]; simp [formSize] at hsz; omega
          let ih := v0OfSameArithShapeFwd A hA fuel ψ₂ ψ₁ hsz2 (sameArithShapeEnv_symm h)
          exact hAppSwap (.negL ψ₁ (v0SwapR ψ₂.neg ψ₁ (.negR ψ₂ (hSwapApp ih))))
      | and ψ₁ χ₁ =>
          cases φ₂ <;> try exact False.elim h
          rename_i ψ₂ χ₂
          let ih1 := v0OfSameArithShapeFwd A hA fuel ψ₁ ψ₂ (by simp [formSize] at hsz; omega) h.1
          let ih2 := v0OfSameArithShapeFwd A hA fuel χ₁ χ₂ (by simp [formSize] at hsz; omega) h.2
          exact .andR ψ₂ χ₂ (hAppSwap (.andL₁ ψ₁ χ₁ (hSwapApp ih1))) (hAppSwap (.andL₂ ψ₁ χ₁ (hSwapApp ih2)))
      | or ψ₁ χ₁ =>
          cases φ₂ <;> try exact False.elim h
          rename_i ψ₂ χ₂
          let ih1 := v0OfSameArithShapeFwd A hA fuel ψ₁ ψ₂ (by simp [formSize] at hsz; omega) h.1
          let ih2 := v0OfSameArithShapeFwd A hA fuel χ₁ χ₂ (by simp [formSize] at hsz; omega) h.2
          exact hAppSwap (.orL ψ₁ χ₁ (.orR₁ ψ₂ χ₂ (hSwapApp ih1)) (.orR₂ ψ₂ χ₂ (hSwapApp ih2)))
      | bAll x₁ b₁ ψ₁ =>
          cases φ₂ <;> try exact False.elim h
          rename_i x₂ b₂ ψ₂
          let z := max (listMaxVar A)
            (max (SigmaB0Form.bAll x₁ b₁ ψ₁).maxVar (SigmaB0Form.bAll x₂ b₂ ψ₂).maxVar) + 1
          have hA_lt : ∀ γ ∈ A, γ.maxVar < z := fun γ hγ =>
            Nat.lt_of_le_of_lt (Nat.le_trans (le_listMaxVar hγ) (Nat.le_max_left _ _)) (Nat.lt_succ_self _)
          have hsub : SameArithShapeEnv A NumTerm.var NumTerm.var
              (ψ₁.substNum x₁ (.var z)) (ψ₂.substNum x₂ (.var z)) :=
            sameArithShapeEnv_substNum_left x₁ (.var z) ψ₁ _ _
              (sameArithShapeEnv_symm (sameArithShapeEnv_substNum_left x₂ (.var z) ψ₂ ψ₁ _
                (sameArithShapeEnv_symm (h.2 (.var z)))))
          let ih := v0OfSameArithShapeFwd A hA fuel (ψ₁.substNum x₁ (.var z)) (ψ₂.substNum x₂ (.var z))
            (by rw [formSize_substNum]; simp [formSize] at hsz; omega) hsub
          have hlt12 : V0ExtProof (A ++ [.lt (.var z) b₂]) [.lt (.var z) b₁] :=
            V0ExtProof.basicArith (hAatom _ _ rfl rfl) (fun ρ L ha =>
              ⟨.lt (.var z) b₁, List.mem_cons_self, by
                have hAl : satArithList A ρ L := fun γ hγ => ha γ (List.mem_append_left _ hγ)
                have ht := of_decide_eq_true (ha _ (List.mem_append_right _ List.mem_cons_self))
                dsimp only [satArithAtom, NumTerm.evalLen] at ht ⊢
                rw [show b₁.evalLen ρ L = b₂.evalLen ρ L from h.1 ρ L hAl]; exact decide_eq_true ht⟩)
          exact .bAllR x₂ z b₂ ψ₂
            ⟨by dsimp only [z, SigmaB0Form.maxVar]; omega, by dsimp only [z, SigmaB0Form.maxVar]; omega,
             fun γ hγ => by
               rcases List.mem_append.mp hγ with h1 | h2
               · exact hA_lt γ h1
               · rcases List.mem_singleton.mp h2 with rfl; dsimp only [z]; omega,
             fun _ hδ => (List.not_mem_nil hδ).elim⟩
            (v0Cut1 (.lt (.var z) b₁) (v0W hlt12 (by v0mem) (by v0mem))
              (v0W (.bAllL x₁ b₁ (.var z) ψ₁ (hSwapApp ih)) (by v0mem) (by v0mem)))
      | bEx x₁ b₁ ψ₁ =>
          cases φ₂ <;> try exact False.elim h
          rename_i x₂ b₂ ψ₂
          let z := max (listMaxVar A)
            (max (SigmaB0Form.bEx x₁ b₁ ψ₁).maxVar (SigmaB0Form.bEx x₂ b₂ ψ₂).maxVar) + 1
          have hA_lt : ∀ γ ∈ A, γ.maxVar < z := fun γ hγ =>
            Nat.lt_of_le_of_lt (Nat.le_trans (le_listMaxVar hγ) (Nat.le_max_left _ _)) (Nat.lt_succ_self _)
          have hsub : SameArithShapeEnv A NumTerm.var NumTerm.var
              (ψ₁.substNum x₁ (.var z)) (ψ₂.substNum x₂ (.var z)) :=
            sameArithShapeEnv_substNum_left x₁ (.var z) ψ₁ _ _
              (sameArithShapeEnv_symm (sameArithShapeEnv_substNum_left x₂ (.var z) ψ₂ ψ₁ _
                (sameArithShapeEnv_symm (h.2 (.var z)))))
          let ih := v0OfSameArithShapeFwd A hA fuel (ψ₁.substNum x₁ (.var z)) (ψ₂.substNum x₂ (.var z))
            (by rw [formSize_substNum]; simp [formSize] at hsz; omega) hsub
          have hlt12 : V0ExtProof (A ++ [.lt (.var z) b₁]) [.lt (.var z) b₂] :=
            V0ExtProof.basicArith (hAatom _ _ rfl rfl) (fun ρ L ha =>
              ⟨.lt (.var z) b₂, List.mem_cons_self, by
                have hAl : satArithList A ρ L := fun γ hγ => ha γ (List.mem_append_left _ hγ)
                have ht := of_decide_eq_true (ha _ (List.mem_append_right _ List.mem_cons_self))
                dsimp only [satArithAtom, NumTerm.evalLen] at ht ⊢
                rw [← show b₁.evalLen ρ L = b₂.evalLen ρ L from h.1 ρ L hAl]; exact decide_eq_true ht⟩)
          exact hAppSwap (.bExL x₁ z b₁ ψ₁
            ⟨by dsimp only [z, SigmaB0Form.maxVar]; omega, by dsimp only [z, SigmaB0Form.maxVar]; omega,
             hA_lt, fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; dsimp only [z]; omega⟩
            (v0Cut1 (.lt (.var z) b₂) (v0W hlt12 (by v0mem) (by v0mem))
              (v0W (.bExR x₂ b₂ (.var z) ψ₂ (hSwapApp ih)) (by v0mem) (by v0mem))))

/-- **Constructive Conditional Alpha-Renaming & Arithmetic Rewriting Compiler into `V0ExtProof`:**
Under arithmetic-atom side-conditions `A`, any two `SigmaB0Form`s with
`SameArithShapeEnv A .var .var φ₁ φ₂` are syntactically inter-derivable in `V0ExtProof`. -/
def v0ShapeEqCond (A : List SigmaB0Form) (hA : ∀ γ ∈ A, γ.isArithAtom = true)
    (φ₁ φ₂ : SigmaB0Form) (h : SameArithShapeEnv A NumTerm.var NumTerm.var φ₁ φ₂) :
    V0ExtProof (A ++ [φ₁]) [φ₂] × V0ExtProof (A ++ [φ₂]) [φ₁] :=
  (v0OfSameArithShapeFwd A hA (formSize φ₁) φ₁ φ₂ (Nat.le_refl _) h,
   v0OfSameArithShapeFwd A hA (formSize φ₂) φ₂ φ₁ (Nat.le_refl _) (sameArithShapeEnv_symm h))

/-- Unconditional shape equivalence compiler `[φ₁] ⇒ [φ₂]` and `[φ₂] ⇒ [φ₁]`. -/
def v0ShapeEq (φ₁ φ₂ : SigmaB0Form)
    (h : SameArithShapeEnv [] NumTerm.var NumTerm.var φ₁ φ₂) :
    V0ExtProof [φ₁] [φ₂] × V0ExtProof [φ₂] [φ₁] :=
  v0ShapeEqCond [] (fun _ h => by cases h) φ₁ φ₂ h

/-- Conditional substitution-shape compiler: under arithmetic-atom side-conditions `A`,
`A ++ [φ.substNum x s] ⇒ [ψ]` and `A ++ [ψ] ⇒ [φ.substNum x s]`. -/
def v0SubstShapeCond (A : List SigmaB0Form) (hA : ∀ γ ∈ A, γ.isArithAtom = true)
    (x : Nat) (s : NumTerm) (φ ψ : SigmaB0Form)
    (h : SameArithShapeEnv A (updateEnv NumTerm.var x s) NumTerm.var φ ψ) :
    V0ExtProof (A ++ [φ.substNum x s]) [ψ] × V0ExtProof (A ++ [ψ]) [φ.substNum x s] :=
  v0ShapeEqCond A hA (φ.substNum x s) ψ (sameArithShapeEnv_substNum_left x s φ ψ NumTerm.var h)

/-- Unconditional substitution-shape compiler `[φ.substNum x s] ⇒ [ψ]` and `[ψ] ⇒ [φ.substNum x s]`. -/
def v0SubstShape (x : Nat) (s : NumTerm) (φ ψ : SigmaB0Form)
    (h : SameArithShapeEnv [] (updateEnv NumTerm.var x s) NumTerm.var φ ψ) :
    V0ExtProof [φ.substNum x s] [ψ] × V0ExtProof [ψ] [φ.substNum x s] :=
  v0SubstShapeCond [] (fun _ h => by cases h) x s φ ψ h

/-- **Syntactic Leibniz Equality Substitution in `V0ExtProof`:**
For any `SigmaB0Form` `φ`, `[.eq s₁ s₂, φ.substNum x s₁] ⇒ [φ.substNum x s₂]`. -/
def v0SubstEq (x : Nat) (s₁ s₂ : NumTerm) (φ : SigmaB0Form) :
    V0ExtProof [.eq s₁ s₂, φ.substNum x s₁] [φ.substNum x s₂] :=
  (v0ShapeEqCond [.eq s₁ s₂] (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
    (φ.substNum x s₁) (φ.substNum x s₂)
    (sameArithShapeEnv_substNum_left x s₁ φ (φ.substNum x s₂) NumTerm.var
      (sameArithShapeEnv_symm (sameArithShapeEnv_substNum_left x s₂ φ φ (updateEnv NumTerm.var x s₁)
        (sameArithShapeEnv_self [.eq s₁ s₂] φ (updateEnv NumTerm.var x s₂)
          (updateEnv NumTerm.var x s₁) (fun y _ ρ L hA => by
            by_cases hy : y = x
            · subst hy
              have heq := of_decide_eq_true (hA (.eq s₁ s₂) List.mem_cons_self)
              simp [updateEnv, heq]
            · simp [updateEnv, hy])))))).1

/-- Derived bounded universal elimination: from `Γ ⇒ [∀x < b, φ]` and `Γ ⇒ [t < b]`, derive
`Γ ⇒ [φ[x := t]]`. -/
def v0BAllElim {Γ : List SigmaB0Form} (x : Nat) (b t : NumTerm) (φ : SigmaB0Form)
    (hall : V0ExtProof Γ [.bAll x b φ]) (hlt : V0ExtProof Γ [.lt t b]) :
    V0ExtProof Γ [φ.substNum x t] :=
  v0Cut1 (.bAll x b φ) hall
    (v0Cut1 (.lt t b) (v0WeakL _ hlt)
      (v0W (.bAllL x b t φ (.ax (φ.substNum x t))) (by v0mem) (by v0mem)))

/-- Derived bounded induction up to `bound`: from base `Γ ⇒ [φ[x := 0]]` and step
`Γ, z < bound, φ[x := z] ⇒ [φ[x := z + 1]]` for fresh `z`, derive `Γ, t ≤ bound ⇒ [φ[x := t]]`. -/
def v0IndBounded {Γ : List SigmaB0Form} (x z : Nat) (bound t : NumTerm) (φ : SigmaB0Form)
    (hbx : ∀ ρ L v, bound.evalLen (updateEnv ρ x v) L = bound.evalLen ρ L)
    (hxz : x < z) (hzB : bound.maxVar < z) (hφz : φ.maxVar < z)
    (hΓz : ∀ γ ∈ Γ, γ.maxVar < z)
    (hbase : V0ExtProof Γ [φ.substNum x .zero])
    (hstep : V0ExtProof (.lt (.var z) bound :: φ.substNum x (.var z) :: Γ)
      [φ.substNum x (.add (.var z) .one)]) :
    V0ExtProof (.le t bound :: Γ) [φ.substNum x t] := by
  let ψ : SigmaB0Form := SigmaB0Form.imp (.le (.var x) bound) φ
  have hψz : ψ.maxVar < z := by dsimp only [ψ, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  have hshape : ∀ s : NumTerm,
      V0ExtProof [ψ.substNum x s] [SigmaB0Form.imp (.le s bound) (φ.substNum x s)] ×
      V0ExtProof [SigmaB0Form.imp (.le s bound) (φ.substNum x s)] [ψ.substNum x s] := fun s =>
    v0SubstShape x s ψ (SigmaB0Form.imp (.le s bound) (φ.substNum x s))
      ⟨fun ρ L _ => by
        dsimp only [evalSub, NumTerm.evalLen]
        have hb : bound.evalLen (fun y => (updateEnv NumTerm.var x s y).evalLen ρ L) L =
            bound.evalLen ρ L := by
          have : (fun y => (updateEnv NumTerm.var x s y).evalLen ρ L) = updateEnv ρ x (s.evalLen ρ L) := by
            funext y; by_cases hy : y = x <;> simp [updateEnv, hy, NumTerm.evalLen]
          rw [this, hbx]
        rw [hb, updateEnv_same],
       sameArithShapeEnv_symm (sameArithShapeEnv_substNum_left x s φ φ (updateEnv NumTerm.var x s)
         (sameArithShapeEnv_self [] φ _ _ (fun _ _ _ _ _ => rfl)))⟩
  have hbase_ψ : V0ExtProof Γ [ψ.substNum x .zero] :=
    v0Cut1 _ (v0ImpR (.le .zero bound) (φ.substNum x .zero) (v0WeakL _ hbase))
      (v0W (hshape .zero).2 (by v0mem) (by v0mem))
  have hlt_le : V0ExtProof [.le (.add (.var z) .one) bound] [.lt (.var z) bound] :=
    .basicArith (by v0mem) fun ρ L ha => ⟨.lt (.var z) bound, List.mem_cons_self, by
      have h1 := of_decide_eq_true (ha _ List.mem_cons_self)
      dsimp only [satArithAtom, NumTerm.evalLen] at h1 ⊢; exact decide_eq_true (by omega)⟩
  have hle_le : V0ExtProof [.le (.add (.var z) .one) bound] [.le (.var z) bound] :=
    .basicArith (by v0mem) fun ρ L ha => ⟨.le (.var z) bound, List.mem_cons_self, by
      have h1 := of_decide_eq_true (ha _ List.mem_cons_self)
      dsimp only [satArithAtom, NumTerm.evalLen] at h1 ⊢; exact decide_eq_true (by omega)⟩
  have hstep_ψ : V0ExtProof (ψ.substNum x (.var z) :: Γ) [ψ.substNum x (.add (.var z) .one)] :=
    v0Cut1 (SigmaB0Form.imp (.le (.var z) bound) (φ.substNum x (.var z)))
      (v0W (hshape (.var z)).1 (by v0mem) (by v0mem))
      (v0Cut1 (SigmaB0Form.imp (.le (.add (.var z) .one) bound) (φ.substNum x (.add (.var z) .one)))
        (v0ImpR (.le (.add (.var z) .one) bound) (φ.substNum x (.add (.var z) .one))
          (v0Cut1 (.lt (.var z) bound) (v0W hlt_le (by v0mem) (by v0mem))
            (v0Cut1 (φ.substNum x (.var z))
              (v0ImpElim (.le (.var z) bound) (φ.substNum x (.var z))
                (v0W (.ax (SigmaB0Form.imp (.le (.var z) bound) (φ.substNum x (.var z))))
                  (by v0mem) (by v0mem))
                (v0W hle_le (by v0mem) (by v0mem)))
              (v0W hstep (by v0mem) (by v0mem)))))
        (v0W (hshape (.add (.var z) .one)).2 (by v0mem) (by v0mem)))
  have hind : V0ExtProof Γ [ψ.substNum x t] :=
    .ind x z t ψ ⟨hψz, hΓz, fun _ h => (List.not_mem_nil h).elim⟩ hbase_ψ hstep_ψ
  have himp_t : V0ExtProof Γ [SigmaB0Form.imp (.le t bound) (φ.substNum x t)] :=
    v0Cut1 _ hind (v0W (hshape t).1 (by v0mem) (by v0mem))
  exact v0ImpElim (.le t bound) (φ.substNum x t) (v0WeakL (.le t bound) himp_t)
    (v0W (.ax (.le t bound)) (by v0mem) (by v0mem))

/-! ## Section 2: Constructive `w`-Bit Modular Binary Arithmetic & Powers of Two in `V⁰` -/

/-- Bundled `Σ^B_0`-definable bit-vector carrying its direct bit accessor `bitAt : NumTerm → SigmaB0Form`,
variable-bound certificate `boundVar`, structural arithmetic-rewriting invariance `bitAt_shape`, and
semantic bit evaluator `evalBit`. -/
structure BitVecForm where
  -- Upper bound on all numeric variables free in `bitAt`.
  boundVar : Nat
  -- Direct `Σ^B_0` formula expressing that bit `t` is `1`.
  bitAt : NumTerm → SigmaB0Form
  -- Every numeric variable in `bitAt t` is bounded by `boundVar + t.maxVar`.
  bitAt_maxVar : ∀ t : NumTerm, (bitAt t).maxVar ≤ boundVar + t.maxVar
  -- Structural shape invariance of `bitAt` under arithmetic side-conditions `A`.
  bitAt_shape : ∀ (A : List SigmaB0Form) (s₁ s₂ : Nat → NumTerm) (t₁ t₂ : NumTerm),
    (∀ y ≤ boundVar, ∀ ρ L, satArithList A ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L) →
    (∀ ρ L, satArithList A ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂) →
    SameArithShapeEnv A s₁ s₂ (bitAt t₁) (bitAt t₂)
  -- Semantic bit value at index `k`.
  evalBit : (Nat → Nat) → (Nat → Word) → Nat → Bool
  -- `evalBit` depends only on numeric variables `≤ boundVar`.
  evalBit_congr : ∀ ρ₁ ρ₂ σ k, (∀ y ≤ boundVar, ρ₁ y = ρ₂ y) → evalBit ρ₁ σ k = evalBit ρ₂ σ k
  -- Semantic soundness of `bitAt t` relative to `evalBit`.
  sat_bitAt : ∀ ρ σ t, satSigmaB0 ρ σ (bitAt t) = evalBit ρ σ (t.eval ρ σ)

/-- Semantic evaluation of the low `w` bits of a `BitVecForm` as a natural number `< 2^w`. -/
def BitVecForm.evalNat (A : BitVecForm) (ρ : Nat → Nat) (σ : Nat → Word) : Nat → Nat
  | 0 => 0
  | w + 1 => A.evalNat ρ σ w + (if A.evalBit ρ σ w then 2 ^ w else 0)

/-- The low `w` bits of any `BitVecForm` evaluate to a natural number `< 2^w`. -/
theorem BitVecForm.evalNat_lt (A : BitVecForm) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ w : Nat, A.evalNat ρ σ w < 2 ^ w
  | 0 => by simp [BitVecForm.evalNat]
  | w + 1 => by
      have ih := A.evalNat_lt ρ σ w
      dsimp only [BitVecForm.evalNat]; rw [Nat.pow_succ, Nat.mul_two]
      split_ifs <;> omega

/-- Syntactic bit equality congruence for any `BitVecForm`: `[t₁ = t₂, V.bitAt t₁] ⇒ [V.bitAt t₂]`. -/
def v0BitAtEq (V : BitVecForm) (t₁ t₂ : NumTerm) :
    V0ExtProof [.eq t₁ t₂, V.bitAt t₁] [V.bitAt t₂] :=
  (v0ShapeEqCond [.eq t₁ t₂] (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
    (V.bitAt t₁) (V.bitAt t₂)
    (V.bitAt_shape [.eq t₁ t₂] NumTerm.var NumTerm.var t₁ t₂ (fun _ _ _ _ _ => rfl)
      fun ρ L hA => of_decide_eq_true (hA _ List.mem_cons_self))).1

/-- Bit-vector extracted from row `row` (stride `wTerm`) of string variable `Y`. -/
def rowBV (Y : Nat) (row wTerm : NumTerm) : BitVecForm where
  boundVar := max row.maxVar wTerm.maxVar
  bitAt t := .mem (.add (.mul row wTerm) t) Y
  bitAt_maxVar t := by dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  bitAt_shape A s₁ s₂ t₁ t₂ hfree ht := ⟨rfl, fun ρ L hA => by
    dsimp only [evalSub, NumTerm.evalLen] at ht ⊢
    rw [evalLen_congr_maxVar _ _ L row (fun y hy => hfree y (Nat.le_trans hy (Nat.le_max_left _ _)) ρ L hA),
      evalLen_congr_maxVar _ _ L wTerm (fun y hy => hfree y (Nat.le_trans hy (Nat.le_max_right _ _)) ρ L hA),
      ht ρ L hA]⟩
  evalBit ρ σ k := OracleCircuit.lookup (σ Y) (row.eval ρ σ * wTerm.eval ρ σ + k)
  evalBit_congr ρ₁ ρ₂ σ k h := by
    dsimp only [NumTerm.eval]
    rw [evalLen_congr_maxVar ρ₁ ρ₂ _ row (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
      evalLen_congr_maxVar ρ₁ ρ₂ _ wTerm (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  sat_bitAt _ _ _ := rfl

/-- Constant all-zero bit-vector. -/
def zeroBV : BitVecForm where
  boundVar := 0
  bitAt _ := .const false
  bitAt_maxVar _ := Nat.zero_le _
  bitAt_shape _ _ _ _ _ _ _ := rfl
  evalBit _ _ _ := false
  evalBit_congr _ _ _ _ _ := rfl
  sat_bitAt _ _ _ := rfl

/-- Constant bit-vector representing `1` (`bit k ↔ k = 0`). -/
def oneBV : BitVecForm where
  boundVar := 0
  bitAt t := .eq t .zero
  bitAt_maxVar t := by dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  bitAt_shape _ _ _ _ _ _ ht := fun ρ L hA => by
    dsimp only [evalSub, NumTerm.evalLen] at ht ⊢; rw [ht ρ L hA]
  evalBit _ _ k := decide (k = 0)
  evalBit_congr _ _ _ _ _ := rfl
  sat_bitAt _ _ _ := rfl

/-- Bitwise complement `~A` (`(~A)(k) ↔ ¬A(k)`). -/
def negBV (A : BitVecForm) : BitVecForm where
  boundVar := A.boundVar
  bitAt t := .neg (A.bitAt t)
  bitAt_maxVar t := A.bitAt_maxVar t
  bitAt_shape C s₁ s₂ t₁ t₂ hf ht := A.bitAt_shape C s₁ s₂ t₁ t₂ hf ht
  evalBit ρ σ k := !(A.evalBit ρ σ k)
  evalBit_congr ρ₁ ρ₂ σ k h := congrArg (!·) (A.evalBit_congr ρ₁ ρ₂ σ k h)
  sat_bitAt ρ σ t := by dsimp only [satSigmaB0]; rw [A.sat_bitAt]

/-- Bitwise XOR `A ⊕ B` of two bit-vectors. -/
def xorBV (A B : BitVecForm) : BitVecForm where
  boundVar := max A.boundVar B.boundVar
  bitAt t := (A.bitAt t).xorForm (B.bitAt t)
  bitAt_maxVar t := by
    have hA := A.bitAt_maxVar t; have hB := B.bitAt_maxVar t
    dsimp only [SigmaB0Form.xorForm, SigmaB0Form.maxVar]; omega
  bitAt_shape C s₁ s₂ t₁ t₂ hf ht := by
    have hA := A.bitAt_shape C s₁ s₂ t₁ t₂ (fun y hy => hf y (Nat.le_trans hy (Nat.le_max_left _ _))) ht
    have hB := B.bitAt_shape C s₁ s₂ t₁ t₂ (fun y hy => hf y (Nat.le_trans hy (Nat.le_max_right _ _))) ht
    exact ⟨⟨hA, hB⟩, ⟨hA, hB⟩⟩
  evalBit ρ σ k := xor (A.evalBit ρ σ k) (B.evalBit ρ σ k)
  evalBit_congr ρ₁ ρ₂ σ k h := by
    rw [A.evalBit_congr ρ₁ ρ₂ σ k (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
      B.evalBit_congr ρ₁ ρ₂ σ k (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  sat_bitAt ρ σ t := by rw [satSigmaB0_xorForm, A.sat_bitAt, B.sat_bitAt]

/-- Bitwise ternary majority `maj(A, B, C)` of three bit-vectors. -/
def majBV (A B C : BitVecForm) : BitVecForm where
  boundVar := max A.boundVar (max B.boundVar C.boundVar)
  bitAt t := majForm (A.bitAt t) (B.bitAt t) (C.bitAt t)
  bitAt_maxVar t := by
    have hA := A.bitAt_maxVar t; have hB := B.bitAt_maxVar t; have hC := C.bitAt_maxVar t
    dsimp only [majForm, SigmaB0Form.xorForm, SigmaB0Form.maxVar]; omega
  bitAt_shape D s₁ s₂ t₁ t₂ hf ht := by
    have hA := A.bitAt_shape D s₁ s₂ t₁ t₂ (fun y hy => hf y (Nat.le_trans hy (Nat.le_max_left _ _))) ht
    have hB := B.bitAt_shape D s₁ s₂ t₁ t₂
      (fun y hy => hf y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))) ht
    have hC := C.bitAt_shape D s₁ s₂ t₁ t₂
      (fun y hy => hf y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))) ht
    exact ⟨⟨hA, hB⟩, ⟨⟨⟨hA, hB⟩, ⟨hA, hB⟩⟩, hC⟩⟩
  evalBit ρ σ k := (A.evalBit ρ σ k && B.evalBit ρ σ k) ||
    (xor (A.evalBit ρ σ k) (B.evalBit ρ σ k) && C.evalBit ρ σ k)
  evalBit_congr ρ₁ ρ₂ σ k h := by
    rw [A.evalBit_congr ρ₁ ρ₂ σ k (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
      B.evalBit_congr ρ₁ ρ₂ σ k (fun y hy => h y
        (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))),
      C.evalBit_congr ρ₁ ρ₂ σ k (fun y hy => h y
        (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))]
  sat_bitAt ρ σ t := by
    dsimp only [majForm, satSigmaB0]; rw [satSigmaB0_xorForm, A.sat_bitAt, B.sat_bitAt, C.sat_bitAt]

/-- Logical left shift by 1 bit (`(A << 1)(k) ↔ ∃j < k, j + 1 = k ∧ A(j)`). -/
def shift1BV (A : BitVecForm) : BitVecForm where
  boundVar := 2 * A.boundVar + 1
  bitAt t :=
    let j := max A.boundVar t.maxVar + 1
    .bEx j t (.and (.eq (.add (.var j) .one) t) (A.bitAt (.var j)))
  bitAt_maxVar t := by
    have hA := A.bitAt_maxVar (.var (max A.boundVar t.maxVar + 1))
    dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar] at hA ⊢; omega
  bitAt_shape C s₁ s₂ t₁ t₂ hf ht := by
    refine ⟨ht, fun u => ⟨fun ρ L hA => ?_, ?_⟩⟩
    · dsimp only [evalSub, NumTerm.evalLen] at ht ⊢
      rw [evalLen_congr_maxVar _ (fun x => (s₁ x).evalLen ρ L) L t₁ (fun y hy => by
            have hne : y ≠ max A.boundVar t₁.maxVar + 1 := by omega
            simp [updateEnv, hne]),
        evalLen_congr_maxVar _ (fun x => (s₂ x).evalLen ρ L) L t₂ (fun y hy => by
            have hne : y ≠ max A.boundVar t₂.maxVar + 1 := by omega
            simp [updateEnv, hne]),
        updateEnv_same, updateEnv_same, ht ρ L hA]
    · exact A.bitAt_shape C _ _ _ _
        (fun y hy ρ L hA => by
          have h1 : y ≠ max A.boundVar t₁.maxVar + 1 := by omega
          have h2 : y ≠ max A.boundVar t₂.maxVar + 1 := by omega
          rw [updateEnv_ne _ _ h1, updateEnv_ne _ _ h2]
          exact hf y (by omega) ρ L hA)
        (fun ρ L _ => by simp [evalSub, NumTerm.evalLen])
  evalBit ρ σ k := match k with | 0 => false | k' + 1 => A.evalBit ρ σ k'
  evalBit_congr ρ₁ ρ₂ σ k h := by
    cases k with | zero => rfl | succ k' => exact A.evalBit_congr ρ₁ ρ₂ σ k' (fun y hy => h y (by omega))
  sat_bitAt ρ σ t := by
    let j := max A.boundVar t.maxVar + 1
    have hEq : ∀ m, t.eval (updateEnv ρ j m) σ = t.eval ρ σ := fun m =>
      evalLen_update_above t ρ _ j m (by dsimp only [j]; omega)
    have hA_eq : ∀ m, satSigmaB0 (updateEnv ρ j m) σ (A.bitAt (.var j)) = A.evalBit ρ σ m := fun m => by
      rw [A.sat_bitAt]; simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
      exact A.evalBit_congr _ ρ σ m fun y hy => updateEnv_ne ρ m (by dsimp only [j]; omega)
    dsimp only [satSigmaB0]
    cases ht : t.eval ρ σ with
    | zero => rfl
    | succ k' =>
        dsimp only
        cases hAv : A.evalBit ρ σ k' with
        | true =>
            refine List.any_eq_true.mpr ⟨k', List.mem_range.mpr (Nat.lt_succ_self k'), ?_⟩
            simp only [Bool.and_eq_true, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
            exact ⟨decide_eq_true (by dsimp only [NumTerm.eval] at hEq ht; rw [hEq k', ht]),
              by rw [hA_eq k', hAv]⟩
        | false =>
            cases hAny : (List.range (k' + 1)).any _ with
            | false => rfl
            | true =>
                obtain ⟨m, _, hmt⟩ := List.any_eq_true.mp hAny
                simp only [Bool.and_eq_true, NumTerm.eval, NumTerm.evalLen, updateEnv_same] at hmt
                have hmeq : m + 1 = k' + 1 := by
                  have h1 := of_decide_eq_true hmt.1
                  dsimp only [NumTerm.eval] at hEq ht; rw [hEq m, ht] at h1; exact h1
                have rfl_m : m = k' := by omega
                subst rfl_m; rw [hA_eq m, hAv] at hmt; cases hmt.2

/-- Pure `Σ^B_0` carry-lookahead predicate `carryForm A B kTerm`: holds iff adding the low `kTerm`
bits of `A` and `B` generates a carry out of position `kTerm - 1`. -/
def carryForm (A B : BitVecForm) (kTerm : NumTerm) : SigmaB0Form :=
  let j := max (max A.boundVar B.boundVar) kTerm.maxVar + 1
  let r := j + 1
  .bEx j kTerm
    (.and (.and (A.bitAt (.var j)) (B.bitAt (.var j)))
      (.bAll r kTerm (.imp (.lt (.var j) (.var r)) (.or (A.bitAt (.var r)) (B.bitAt (.var r))))))

/-- Variable bound for `carryForm A B kTerm`. -/
theorem carryForm_maxVar (A B : BitVecForm) (kTerm : NumTerm) :
    (carryForm A B kTerm).maxVar ≤ 2 * max A.boundVar B.boundVar + kTerm.maxVar + 2 := by
  dsimp only [carryForm]
  have h1 := A.bitAt_maxVar (.var (max (max A.boundVar B.boundVar) kTerm.maxVar + 1))
  have h2 := B.bitAt_maxVar (.var (max (max A.boundVar B.boundVar) kTerm.maxVar + 1))
  have h3 := A.bitAt_maxVar (.var (max (max A.boundVar B.boundVar) kTerm.maxVar + 1 + 1))
  have h4 := B.bitAt_maxVar (.var (max (max A.boundVar B.boundVar) kTerm.maxVar + 1 + 1))
  dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar] at h1 h2 h3 h4 ⊢
  omega

/-- Structural arithmetic-rewriting invariance for `carryForm A B`. -/
theorem sameArithShapeEnv_carry (C : List SigmaB0Form) (A B : BitVecForm)
    (s₁ s₂ : Nat → NumTerm) (k₁ k₂ : NumTerm)
    (hf : ∀ y ≤ max A.boundVar B.boundVar, ∀ ρ L, satArithList C ρ L →
      (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L k₁ = evalSub s₂ ρ L k₂) :
    SameArithShapeEnv C s₁ s₂ (carryForm A B k₁) (carryForm A B k₂) := by
  dsimp only [carryForm]
  refine ⟨hk, fun u => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact A.bitAt_shape C _ _ _ _
      (fun y hy ρ L hC => by
        have h1 : y ≠ max (max A.boundVar B.boundVar) k₁.maxVar + 1 := by omega
        have h2 : y ≠ max (max A.boundVar B.boundVar) k₂.maxVar + 1 := by omega
        rw [updateEnv_ne _ _ h1, updateEnv_ne _ _ h2]
        exact hf y (Nat.le_trans hy (Nat.le_max_left _ _)) ρ L hC)
      (fun ρ L _ => by simp [evalSub, NumTerm.evalLen])
  · exact B.bitAt_shape C _ _ _ _
      (fun y hy ρ L hC => by
        have h1 : y ≠ max (max A.boundVar B.boundVar) k₁.maxVar + 1 := by omega
        have h2 : y ≠ max (max A.boundVar B.boundVar) k₂.maxVar + 1 := by omega
        rw [updateEnv_ne _ _ h1, updateEnv_ne _ _ h2]
        exact hf y (Nat.le_trans hy (Nat.le_max_right _ _)) ρ L hC)
      (fun ρ L _ => by simp [evalSub, NumTerm.evalLen])
  · refine ⟨fun ρ L hC => by
      dsimp only [evalSub] at hk ⊢
      rw [evalLen_congr_maxVar _ (fun x => (s₁ x).evalLen ρ L) L k₁ (fun y hy => by
            have hne : y ≠ max (max A.boundVar B.boundVar) k₁.maxVar + 1 := by omega
            rw [updateEnv_ne _ _ hne]),
        evalLen_congr_maxVar _ (fun x => (s₂ x).evalLen ρ L) L k₂ (fun y hy => by
            have hne : y ≠ max (max A.boundVar B.boundVar) k₂.maxVar + 1 := by omega
            rw [updateEnv_ne _ _ hne])]
      exact hk ρ L hC, fun v => ⟨fun ρ L _ => by
        have hne1 : max (max A.boundVar B.boundVar) k₁.maxVar + 1 ≠
            max (max A.boundVar B.boundVar) k₁.maxVar + 1 + 1 := by omega
        have hne2 : max (max A.boundVar B.boundVar) k₂.maxVar + 1 ≠
            max (max A.boundVar B.boundVar) k₂.maxVar + 1 + 1 := by omega
        dsimp only [evalSub, NumTerm.evalLen]
        rw [updateEnv_ne _ _ hne1, updateEnv_ne _ _ hne2, updateEnv_same, updateEnv_same,
          updateEnv_same, updateEnv_same],
      A.bitAt_shape C _ _ _ _
        (fun y hy ρ L hC => by
          have h1 : y ≠ max (max A.boundVar B.boundVar) k₁.maxVar + 1 := by omega
          have h2 : y ≠ max (max A.boundVar B.boundVar) k₁.maxVar + 1 + 1 := by omega
          have h3 : y ≠ max (max A.boundVar B.boundVar) k₂.maxVar + 1 := by omega
          have h4 : y ≠ max (max A.boundVar B.boundVar) k₂.maxVar + 1 + 1 := by omega
          rw [updateEnv_ne _ _ h2, updateEnv_ne _ _ h1, updateEnv_ne _ _ h4, updateEnv_ne _ _ h3]
          exact hf y (Nat.le_trans hy (Nat.le_max_left _ _)) ρ L hC)
        (fun ρ L _ => by simp [evalSub, NumTerm.evalLen]),
      B.bitAt_shape C _ _ _ _
        (fun y hy ρ L hC => by
          have h1 : y ≠ max (max A.boundVar B.boundVar) k₁.maxVar + 1 := by omega
          have h2 : y ≠ max (max A.boundVar B.boundVar) k₁.maxVar + 1 + 1 := by omega
          have h3 : y ≠ max (max A.boundVar B.boundVar) k₂.maxVar + 1 := by omega
          have h4 : y ≠ max (max A.boundVar B.boundVar) k₂.maxVar + 1 + 1 := by omega
          rw [updateEnv_ne _ _ h2, updateEnv_ne _ _ h1, updateEnv_ne _ _ h4, updateEnv_ne _ _ h3]
          exact hf y (Nat.le_trans hy (Nat.le_max_right _ _)) ρ L hC)
        (fun ρ L _ => by simp [evalSub, NumTerm.evalLen])⟩⟩

/-- Semantic characterization of `carryForm A B kTerm`: holds iff `A[0..k) + B[0..k) ≥ 2^k`. -/
theorem sat_carryForm_iff (A B : BitVecForm) (kTerm : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (carryForm A B kTerm) = true ↔
      2 ^ (kTerm.eval ρ σ) ≤
        A.evalNat ρ σ (kTerm.eval ρ σ) + B.evalNat ρ σ (kTerm.eval ρ σ) := by
  let j := max (max A.boundVar B.boundVar) kTerm.maxVar + 1
  let r := j + 1
  have hAt1 : ∀ (V : BitVecForm) (i : Nat), V.boundVar < j →
      satSigmaB0 (updateEnv ρ j i) σ (V.bitAt (.var j)) = V.evalBit ρ σ i := fun V i hV => by
    rw [V.sat_bitAt]; simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
    exact V.evalBit_congr _ ρ σ i fun y hy => updateEnv_ne ρ i (by omega)
  have hAt2 : ∀ (V : BitVecForm) (i m : Nat), V.boundVar < j →
      satSigmaB0 (updateEnv (updateEnv ρ j i) r m) σ (V.bitAt (.var r)) = V.evalBit ρ σ m := fun V i m hV => by
    rw [V.sat_bitAt]; simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
    exact V.evalBit_congr _ ρ σ m fun y hy => by
      have h1 : y ≠ j := by omega
      have h2 : y ≠ r := by dsimp only [r]; omega
      rw [updateEnv_ne _ _ h2, updateEnv_ne _ _ h1]
  have hAj : A.boundVar < j := by dsimp only [j]; omega
  have hBj : B.boundVar < j := by dsimp only [j]; omega
  have hkj : kTerm.maxVar < j := by dsimp only [j]; omega
  have hsat : satSigmaB0 ρ σ (carryForm A B kTerm) = true ↔
      ∃ i < kTerm.eval ρ σ, (A.evalBit ρ σ i = true ∧ B.evalBit ρ σ i = true) ∧
        ∀ m < kTerm.eval ρ σ, i < m → (A.evalBit ρ σ m = true ∨ B.evalBit ρ σ m = true) := by
    dsimp only [carryForm]
    change satSigmaB0 ρ σ (.bEx j kTerm (.and (.and (A.bitAt (.var j)) (B.bitAt (.var j)))
      (.bAll r kTerm (.imp (.lt (.var j) (.var r)) (.or (A.bitAt (.var r)) (B.bitAt (.var r))))))) = true ↔ _
    simp only [satSigmaB0, List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
      satSigmaB0_imp, Bool.or_eq_true]
    constructor
    · rintro ⟨i, hi, ⟨h1, h2⟩, hall⟩
      rw [hAt1 A i hAj] at h1; rw [hAt1 B i hBj] at h2
      refine ⟨i, hi, ⟨h1, h2⟩, fun m hm him => ?_⟩
      have hm' := hall m (by dsimp only [NumTerm.eval]; rw [evalLen_update_above kTerm ρ _ j i hkj]; exact hm)
      have hne : j ≠ r := by dsimp only [r]; omega
      simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same, updateEnv_ne _ _ hne,
        decide_eq_true him, Bool.not_true] at hm'
      rw [hAt2 A i m hAj, hAt2 B i m hBj] at hm'
      rcases hm' with hf | hor
      · cases hf
      · exact hor
    · rintro ⟨i, hi, ⟨h1, h2⟩, hall⟩
      refine ⟨i, hi, ⟨by rwa [hAt1 A i hAj], by rwa [hAt1 B i hBj]⟩, fun m hm => ?_⟩
      dsimp only [NumTerm.eval] at hm
      rw [evalLen_update_above kTerm ρ _ j i hkj] at hm
      have hne : j ≠ r := by dsimp only [r]; omega
      simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same, updateEnv_ne _ _ hne]
      by_cases him : i < m
      · exact Or.inr (by rw [hAt2 A i m hAj, hAt2 B i m hBj]; exact hall m hm him)
      · exact Or.inl (by simp [him])
  rw [hsat]
  have hmain : ∀ k : Nat,
      (∃ i < k, (A.evalBit ρ σ i = true ∧ B.evalBit ρ σ i = true) ∧
        ∀ m < k, i < m → (A.evalBit ρ σ m = true ∨ B.evalBit ρ σ m = true)) ↔
      2 ^ k ≤ A.evalNat ρ σ k + B.evalNat ρ σ k := by
    intro k; induction k with
    | zero =>
        simp only [Nat.pow_zero, BitVecForm.evalNat, Nat.add_zero]
        exact ⟨fun ⟨_, hi, _⟩ => by omega, fun h => by omega⟩
    | succ k ih =>
        have hAlt := A.evalNat_lt ρ σ k; have hBlt := B.evalNat_lt ρ σ k
        dsimp only [BitVecForm.evalNat]; rw [Nat.pow_succ, Nat.mul_two]
        cases ha : A.evalBit ρ σ k <;> cases hb : B.evalBit ρ σ k <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        · constructor
          · rintro ⟨i, hi, h1, hall⟩
            by_cases hik : i = k
            · subst hik; rw [ha] at h1; cases h1.1
            · rcases hall k (Nat.lt_succ_self k) (by omega) with h | h <;> simp [ha, hb] at h
          · intro h; omega
        · constructor
          · rintro ⟨i, hi, h1, hall⟩
            have hik : i < k := by by_cases he : i = k; subst he; rw [ha] at h1; cases h1.1; omega
            have := ih.mp ⟨i, hik, h1, fun m hm him => hall m (Nat.lt_succ_of_lt hm) him⟩; omega
          · intro h
            obtain ⟨i, hik, h1, hall⟩ := ih.mpr (by omega)
            refine ⟨i, Nat.lt_succ_of_lt hik, h1, fun m hm him => ?_⟩
            by_cases hmk : m = k; subst hmk; exact Or.inr hb; exact hall m (by omega) him
        · constructor
          · rintro ⟨i, hi, h1, hall⟩
            have hik : i < k := by by_cases he : i = k; subst he; rw [hb] at h1; cases h1.2; omega
            have := ih.mp ⟨i, hik, h1, fun m hm him => hall m (Nat.lt_succ_of_lt hm) him⟩; omega
          · intro h
            obtain ⟨i, hik, h1, hall⟩ := ih.mpr (by omega)
            refine ⟨i, Nat.lt_succ_of_lt hik, h1, fun m hm him => ?_⟩
            by_cases hmk : m = k; subst hmk; exact Or.inl ha; exact hall m (by omega) him
        · exact ⟨fun _ => by omega, fun _ => ⟨k, Nat.lt_succ_self k, ⟨ha, hb⟩, fun _ _ _ => by omega⟩⟩
  exact hmain (kTerm.eval ρ σ)

/-- Pure `Σ^B_0` `w`-bit modular addition `A + B (mod 2^w)` using carry-lookahead. -/
def binSumBV (A B : BitVecForm) : BitVecForm where
  boundVar := 2 * max A.boundVar B.boundVar + 2
  bitAt t := ((A.bitAt t).xorForm (B.bitAt t)).xorForm (carryForm A B t)
  bitAt_maxVar t := by
    have hA := A.bitAt_maxVar t; have hB := B.bitAt_maxVar t; have hC := carryForm_maxVar A B t
    dsimp only [SigmaB0Form.xorForm, SigmaB0Form.maxVar]; omega
  bitAt_shape C s₁ s₂ t₁ t₂ hf ht := by
    have hA := A.bitAt_shape C s₁ s₂ t₁ t₂ (fun y hy => hf y (by omega)) ht
    have hB := B.bitAt_shape C s₁ s₂ t₁ t₂ (fun y hy => hf y (by omega)) ht
    have hC := sameArithShapeEnv_carry C A B s₁ s₂ t₁ t₂ (fun y hy => hf y (by omega)) ht
    exact ⟨⟨⟨⟨hA, hB⟩, ⟨hA, hB⟩⟩, hC⟩, ⟨⟨⟨hA, hB⟩, ⟨hA, hB⟩⟩, hC⟩⟩
  evalBit ρ σ k := xor (xor (A.evalBit ρ σ k) (B.evalBit ρ σ k))
    (decide (2 ^ k ≤ A.evalNat ρ σ k + B.evalNat ρ σ k))
  evalBit_congr ρ₁ ρ₂ σ k h := by
    have hNat : ∀ (V : BitVecForm) (m : Nat), V.boundVar ≤ max A.boundVar B.boundVar →
        V.evalNat ρ₁ σ m = V.evalNat ρ₂ σ m := by
      intro V m hV; induction m with
      | zero => rfl
      | succ m ih =>
          dsimp only [BitVecForm.evalNat]
          rw [ih, V.evalBit_congr ρ₁ ρ₂ σ m (fun y hy => h y (by omega))]
    rw [A.evalBit_congr ρ₁ ρ₂ σ k (fun y hy => h y (by omega)),
      B.evalBit_congr ρ₁ ρ₂ σ k (fun y hy => h y (by omega)),
      hNat A k (Nat.le_max_left _ _), hNat B k (Nat.le_max_right _ _)]
  sat_bitAt ρ σ t := by
    rw [satSigmaB0_xorForm, satSigmaB0_xorForm, A.sat_bitAt, B.sat_bitAt]
    congr 1
    cases hc : satSigmaB0 ρ σ (carryForm A B t) with
    | true => exact (decide_eq_true ((sat_carryForm_iff A B t ρ σ).mp hc)).symm
    | false =>
        symm; exact decide_eq_false fun hle => by
          have := (sat_carryForm_iff A B t ρ σ).mpr hle; rw [hc] at this; cases this

/-- Pure `Σ^B_0` modular binary successor relation `B ≡ A + 1 (mod 2^w)`. -/
def binSuccForm (A B : BitVecForm) (wTerm : NumTerm) : SigmaB0Form :=
  let k := max (max A.boundVar B.boundVar) wTerm.maxVar + 1
  let j := k + 1
  .bAll k wTerm (.iff (B.bitAt (.var k)) ((A.bitAt (.var k)).xorForm (.bAll j (.var k) (A.bitAt (.var j)))))

/-- Pure `Σ^B_0` bit-for-bit `w`-bit equality `A[0..w) = B[0..w)`. -/
def binEqForm (A B : BitVecForm) (wTerm : NumTerm) : SigmaB0Form :=
  let k := max (max A.boundVar B.boundVar) wTerm.maxVar + 1
  .bAll k wTerm (.iff (A.bitAt (.var k)) (B.bitAt (.var k)))

/-- Pure `Σ^B_0` unsigned `w`-bit order `A[0..w) ≤ B[0..w)`, encoded as `¬carryForm A (~B) wTerm`. -/
def binLeForm (A B : BitVecForm) (wTerm : NumTerm) : SigmaB0Form :=
  .neg (carryForm A (negBV B) wTerm)

/-- Pure `Σ^B_0` characterization of powers of two: `0 < q` and every divisor `d ∣ q` is `1` or
even (`2 ∣ d`). -/
def pow2PropForm (qTerm : NumTerm) : SigmaB0Form :=
  let d := qTerm.maxVar + 1
  let c := d + 1
  let h := c + 1
  .and (.lt .zero qTerm)
    (.bAll d (.add qTerm .one)
      (.imp (.bEx c (.add qTerm .one) (.eq (.mul (.var d) (.var c)) qTerm))
        (.or (.eq (.var d) .one)
          (.bEx h (.add qTerm .one) (.eq (.add (.var h) (.var h)) (.var d))))))

/-- Semantic characterization of `binLeForm A B wTerm`: holds iff `A[0..w) ≤ B[0..w)`. -/
theorem sat_binLeForm_iff (A B : BitVecForm) (wTerm : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (binLeForm A B wTerm) = true ↔
      A.evalNat ρ σ (wTerm.eval ρ σ) ≤ B.evalNat ρ σ (wTerm.eval ρ σ) := by
  have hneg : ∀ k : Nat, (negBV B).evalNat ρ σ k + B.evalNat ρ σ k + 1 = 2 ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
        dsimp only [BitVecForm.evalNat]; rw [Nat.pow_succ, Nat.mul_two]
        have hnb : (negBV B).evalBit ρ σ k = !(B.evalBit ρ σ k) := rfl
        rw [hnb]
        cases B.evalBit ρ σ k <;> simp <;> omega
  dsimp only [binLeForm, satSigmaB0]; rw [Bool.not_eq_true']
  have hc := sat_carryForm_iff A (negBV B) wTerm ρ σ; have hn := hneg (wTerm.eval ρ σ)
  constructor
  · intro hf
    by_cases hle : A.evalNat ρ σ (wTerm.eval ρ σ) ≤ B.evalNat ρ σ (wTerm.eval ρ σ)
    · exact hle
    · have ht := hc.mpr (by omega); rw [hf] at ht; cases ht
  · intro hle
    cases hcv : satSigmaB0 ρ σ (carryForm A (negBV B) wTerm) with
    | false => rfl
    | true => have := hc.mp hcv; omega

/-- Semantic characterization of `binSuccForm A B wTerm`: holds iff `B[0..w) = (A[0..w) + 1) % 2^w`. -/
theorem sat_binSuccForm_iff (A B : BitVecForm) (wTerm : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (binSuccForm A B wTerm) = true ↔
      B.evalNat ρ σ (wTerm.eval ρ σ) = (A.evalNat ρ σ (wTerm.eval ρ σ) + 1) % 2 ^ (wTerm.eval ρ σ) := by
  let k := max (max A.boundVar B.boundVar) wTerm.maxVar + 1
  let j := k + 1
  have hAtK : ∀ (V : BitVecForm) (i : Nat), V.boundVar < k →
      satSigmaB0 (updateEnv ρ k i) σ (V.bitAt (.var k)) = V.evalBit ρ σ i := fun V i hV => by
    rw [V.sat_bitAt]; simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
    exact V.evalBit_congr _ ρ σ i fun y hy => updateEnv_ne ρ i (by omega)
  have hAtJ : ∀ i m, satSigmaB0 (updateEnv (updateEnv ρ k i) j m) σ (A.bitAt (.var j)) =
      A.evalBit ρ σ m := fun i m => by
    rw [A.sat_bitAt]; simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
    exact A.evalBit_congr _ ρ σ m fun y hy => by
      have h1 : y ≠ k := by dsimp only [k]; omega
      have h2 : y ≠ j := by dsimp only [j, k]; omega
      rw [updateEnv_ne _ _ h2, updateEnv_ne _ _ h1]
  have hsat : satSigmaB0 ρ σ (binSuccForm A B wTerm) = true ↔
      ∀ i < wTerm.eval ρ σ, B.evalBit ρ σ i = xor (A.evalBit ρ σ i) ((List.range i).all (A.evalBit ρ σ)) := by
    dsimp only [binSuccForm]
    change satSigmaB0 ρ σ (.bAll k wTerm (.iff (B.bitAt (.var k))
      ((A.bitAt (.var k)).xorForm (.bAll j (.var k) (A.bitAt (.var j)))))) = true ↔ _
    simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, satSigmaB0_xorForm, beq_iff_eq]
    constructor
    · intro h i hi
      have h1 := h i hi; rw [hAtK B i (by dsimp only [k]; omega), hAtK A i (by dsimp only [k]; omega)] at h1
      simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] at h1
      rw [h1]; congr 1; congr 1; funext m; exact hAtJ i m
    · intro h i hi
      rw [hAtK B i (by dsimp only [k]; omega), hAtK A i (by dsimp only [k]; omega)]
      simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
      rw [h i hi]; congr 1; congr 1; funext m; exact (hAtJ i m).symm
  rw [hsat]
  have hAll : ∀ w, (List.range w).all (A.evalBit ρ σ) = true ↔ A.evalNat ρ σ w + 1 = 2 ^ w := by
    intro w; induction w with
    | zero => simp [BitVecForm.evalNat]
    | succ w ih =>
        have hlt := A.evalNat_lt ρ σ w
        rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true, ih]
        dsimp only [BitVecForm.evalNat]; rw [Nat.pow_succ, Nat.mul_two]
        cases A.evalBit ρ σ w <;> simp <;> omega
  have hmain : ∀ w,
      (∀ i < w, B.evalBit ρ σ i = xor (A.evalBit ρ σ i) ((List.range i).all (A.evalBit ρ σ))) ↔
      B.evalNat ρ σ w = (A.evalNat ρ σ w + 1) % 2 ^ w := by
    intro w; induction w with
    | zero =>
        simp only [BitVecForm.evalNat, Nat.pow_zero, Nat.mod_one]
        exact ⟨fun _ => trivial, fun _ _ hi => by omega⟩
    | succ w ih =>
        have hAlt := A.evalNat_lt ρ σ w; have hBlt := B.evalNat_lt ρ σ w
        constructor
        · intro h
          have hprev := ih.mp fun i hi => h i (Nat.lt_succ_of_lt hi)
          dsimp only [BitVecForm.evalNat]; rw [hprev, h w (Nat.lt_succ_self w), Nat.pow_succ, Nat.mul_two]
          cases hc : (List.range w).all (A.evalBit ρ σ)
          · have hne : A.evalNat ρ σ w + 1 < 2 ^ w := by
              by_cases he : A.evalNat ρ σ w + 1 = 2 ^ w
              · have := (hAll w).mpr he; rw [hc] at this; cases this
              · omega
            rw [Nat.mod_eq_of_lt hne]
            cases A.evalBit ρ σ w <;> simp
            · rw [Nat.mod_eq_of_lt (by omega)]
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · have heq := (hAll w).mp hc
            rw [heq, Nat.mod_self, Nat.zero_add]
            cases A.evalBit ρ σ w <;> simp
            · rw [show A.evalNat ρ σ w + 1 = 2 ^ w from heq, Nat.mod_eq_of_lt (by omega)]
            · rw [show A.evalNat ρ σ w + 2 ^ w + 1 = 2 ^ w + 2 ^ w by omega, Nat.mod_self]
        · intro h
          dsimp only [BitVecForm.evalNat] at h; rw [Nat.pow_succ, Nat.mul_two] at h
          have hprev : B.evalNat ρ σ w = (A.evalNat ρ σ w + 1) % 2 ^ w := by
            have hmod := congrArg (· % 2 ^ w) h
            rw [show 2 ^ w + 2 ^ w = 2 ^ w * 2 by omega, Nat.mod_mul_right_mod] at hmod
            cases hb : B.evalBit ρ σ w <;> cases ha : A.evalBit ρ σ w <;>
              simp only [hb, ha, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hmod
            · rwa [Nat.mod_eq_of_lt hBlt] at hmod
            · rw [Nat.mod_eq_of_lt hBlt, show A.evalNat ρ σ w + 2 ^ w + 1 = (A.evalNat ρ σ w + 1) + 2 ^ w by omega,
                Nat.add_mod_right] at hmod; exact hmod
            · rwa [Nat.add_mod_right, Nat.mod_eq_of_lt hBlt] at hmod
            · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hBlt,
                show A.evalNat ρ σ w + 2 ^ w + 1 = (A.evalNat ρ σ w + 1) + 2 ^ w by omega,
                Nat.add_mod_right] at hmod; exact hmod
          intro i hi
          by_cases hiw : i < w
          · exact ih.mpr hprev i hiw
          · have rfl_i : i = w := by omega
            subst i
            cases hc : (List.range w).all (A.evalBit ρ σ)
            · have hne : A.evalNat ρ σ w + 1 < 2 ^ w := by
                by_cases he : A.evalNat ρ σ w + 1 = 2 ^ w
                · have := (hAll w).mpr he; rw [hc] at this; cases this
                · omega
              rw [hprev, Nat.mod_eq_of_lt hne] at h
              cases hb : B.evalBit ρ σ w <;> cases ha : A.evalBit ρ σ w <;>
                simp only [hb, ha, ↓reduceIte, Bool.false_eq_true, Nat.add_zero, Bool.xor_false] at h ⊢ <;>
                try rfl
              · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
            · have heq := (hAll w).mp hc
              rw [hprev, heq, Nat.mod_self, Nat.zero_add] at h
              cases hb : B.evalBit ρ σ w <;> cases ha : A.evalBit ρ σ w <;>
                simp only [hb, ha, ↓reduceIte, Bool.false_eq_true, Nat.add_zero, Bool.xor_true] at h ⊢ <;>
                try rfl
              · rw [show A.evalNat ρ σ w + 1 = 2 ^ w from heq, Nat.mod_eq_of_lt (by omega)] at h; omega
              · rw [show A.evalNat ρ σ w + 2 ^ w + 1 = 2 ^ w + 2 ^ w by omega, Nat.mod_self] at h; omega
  exact hmain (wTerm.eval ρ σ)

/-! ### Syntactic `V0ExtProof` Derivations of Carry Recurrence, Group Laws, Order Laws & Powers of Two -/

/-- **Syntactic Base Case for Carry-Lookahead (`V0ExtProof`):** `carryForm A B 0 ⇒ ⊥`. -/
def v0_carry_zero (A B : BitVecForm) : V0ExtProof [carryForm A B .zero] [] := by
  dsimp only [carryForm]
  let j := max (max A.boundVar B.boundVar) NumTerm.zero.maxVar + 1
  let r := j + 1
  let body := SigmaB0Form.and (.and (A.bitAt (.var j)) (B.bitAt (.var j)))
    (.bAll r .zero (.imp (.lt (.var j) (.var r)) (.or (A.bitAt (.var r)) (B.bitAt (.var r)))))
  let z := body.maxVar + 1
  exact .bExL j z .zero body
    ⟨by dsimp only [NumTerm.maxVar, z]; omega, Nat.lt_succ_self _,
     fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
    (v0W (v0ArithFalse (.lt (.var z) .zero) rfl fun ρ L => by simp [satArithAtom, NumTerm.evalLen])
      (by v0mem) (by v0mem))

/-- **Syntactic Base Case for Left-Shift (`V0ExtProof`):** `(shift1BV M).bitAt 0 ⇒ ⊥`. -/
def v0_shift1_zero (M : BitVecForm) : V0ExtProof [(shift1BV M).bitAt .zero] [] := by
  dsimp only [shift1BV]
  let j := max M.boundVar NumTerm.zero.maxVar + 1
  let body := SigmaB0Form.and (.eq (.add (.var j) .one) .zero) (M.bitAt (.var j))
  let z := body.maxVar + 1
  exact .bExL j z .zero body
    ⟨by dsimp only [NumTerm.maxVar, z]; omega, Nat.lt_succ_self _,
     fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
    (v0W (v0ArithFalse (.lt (.var z) .zero) rfl fun ρ L => by simp [satArithAtom, NumTerm.evalLen])
      (by v0mem) (by v0mem))

/-- **Syntactic Successor Law for Left-Shift (`V0ExtProof`):** `(shift1BV M).bitAt (k + 1) ↔ M.bitAt k`. -/
def v0_shift1_succ (M : BitVecForm) (kTerm : NumTerm) :
    V0ExtProof [] [((shift1BV M).bitAt (.add kTerm .one)).iff (M.bitAt kTerm)] := by
  dsimp only [shift1BV]
  let j := max M.boundVar (NumTerm.add kTerm .one).maxVar + 1
  let body := SigmaB0Form.and (.eq (.add (.var j) .one) (.add kTerm .one)) (M.bitAt (.var j))
  let z := max body.maxVar (max (M.bitAt kTerm).maxVar kTerm.maxVar) + 1
  have hsh : ∀ t : NumTerm, V0ExtProof [body.substNum j t]
      [.and (.eq (.add t .one) (.add kTerm .one)) (M.bitAt t)] ×
      V0ExtProof [.and (.eq (.add t .one) (.add kTerm .one)) (M.bitAt t)]
        [body.substNum j t] := fun t =>
    v0SubstShape j t body (.and (.eq (.add t .one) (.add kTerm .one)) (M.bitAt t))
      ⟨fun ρ L _ => by
        dsimp only [evalSub, NumTerm.evalLen]
        rw [updateEnv_same, evalLen_congr_maxVar _ ρ L kTerm fun y hy => by
          have : y ≠ j := by dsimp only [j, NumTerm.maxVar]; omega
          simp [updateEnv, this, NumTerm.evalLen]],
       M.bitAt_shape [] (updateEnv NumTerm.var j t) NumTerm.var (.var j) t
         (fun y hy _ _ _ => by
           have hyj : y ≠ j := by dsimp only [j]; omega
           simp [updateEnv, hyj])
         (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])⟩
  refine v0IffR _ _ ?_ ?_
  · refine .bExL j z (.add kTerm .one) body
      ⟨by dsimp only [z, NumTerm.maxVar]; omega, by dsimp only [z]; omega,
       fun _ h => (List.not_mem_nil h).elim,
       fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; dsimp only [z]; omega⟩ ?_
    have heq : V0ExtProof [.eq (.add (.var z) .one) (.add kTerm .one)] [.eq (.var z) kTerm] :=
      .basicArith (by v0mem) fun ρ L ha => ⟨.eq (.var z) kTerm, List.mem_cons_self, by
        have h1 := of_decide_eq_true (ha _ List.mem_cons_self)
        dsimp only [satArithAtom, NumTerm.evalLen] at h1 ⊢; exact decide_eq_true (by omega)⟩
    exact v0Cut1 (.and (.eq (.add (.var z) .one) (.add kTerm .one)) (M.bitAt (.var z)))
      (v0W (hsh (.var z)).1 (by v0mem) (by v0mem))
      (v0Cut1 (.eq (.var z) kTerm)
        (v0W (.andL₁ _ _ heq) (by v0mem) (by v0mem))
        (v0W (v0SwapL _ _ (.andL₂ _ _ (v0SwapL _ _ (v0BitAtEq M (.var z) kTerm)))) (by v0mem) (by v0mem)))
  · exact v0BExIntro j (.add kTerm .one) kTerm body
      (v0W (v0ArithTrue (.lt kTerm (.add kTerm .one)) rfl fun _ _ => by
        simp [satArithAtom, NumTerm.evalLen]) (by v0mem) (by v0mem))
      (v0Cut1 (.and (.eq (.add kTerm .one) (.add kTerm .one)) (M.bitAt kTerm))
        (.andR _ _
          (v0W (v0ArithTrue (.eq (.add kTerm .one) (.add kTerm .one)) rfl
            fun _ _ => by simp [satArithAtom]) (by v0mem) (by v0mem))
          (.ax _))
        (v0W (hsh kTerm).2 (by v0mem) (by v0mem)))

private def v0ArithLtStep (v : Nat) (kTerm : NumTerm) :
    V0ExtProof [.lt (.var v) kTerm] [.lt (.var v) (.add kTerm .one)] :=
  .basicArith (by v0mem) fun ρ L ha => ⟨.lt (.var v) (.add kTerm .one), List.mem_cons_self, by
    have h1 := of_decide_eq_true (ha _ List.mem_cons_self)
    dsimp only [satArithAtom, NumTerm.evalLen] at h1 ⊢; exact decide_eq_true (by omega)⟩

private def v0ArithLtSuccSplit (v : Nat) (kTerm : NumTerm) :
    V0ExtProof [.lt (.var v) (.add kTerm .one)] [.or (.eq (.var v) kTerm) (.lt (.var v) kTerm)] :=
  v0W (.orR₁ (.eq (.var v) kTerm) (.lt (.var v) kTerm)
    (v0SwapR _ _ (.orR₂ (.eq (.var v) kTerm) (.lt (.var v) kTerm) (v0SwapR _ _
      (V0ExtProof.basicArith (Γ := [.lt (.var v) (.add kTerm .one)])
        (Δ := [.eq (.var v) kTerm, .lt (.var v) kTerm]) (by v0mem) fun ρ L ha => by
          have h1 := of_decide_eq_true (ha _ List.mem_cons_self)
          dsimp only [satArithAtom, NumTerm.evalLen] at h1
          by_cases he : ρ v = kTerm.evalLen ρ L
          · exact ⟨.eq (.var v) kTerm, List.mem_cons_self, by
              dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true he⟩
          · exact ⟨.lt (.var v) kTerm, List.mem_cons_of_mem _ List.mem_cons_self, by
              dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩)))))
    (by v0mem) (by v0mem)

/-- **Syntactic Carry Recurrence (`V0ExtProof`):**
`carryForm A B (k + 1) ↔ maj(A[k], B[k], carryForm A B k)`. -/
def v0_carry_succ (A B : BitVecForm) (kTerm : NumTerm) :
    V0ExtProof [] [(carryForm A B (.add kTerm .one)).iff
      (majForm (A.bitAt kTerm) (B.bitAt kTerm) (carryForm A B kTerm))] := by
  let mkBody (j r : Nat) (b : NumTerm) : SigmaB0Form :=
    SigmaB0Form.and (.and (A.bitAt (.var j)) (B.bitAt (.var j)))
      (.bAll r b (.imp (.lt (.var j) (.var r)) (.or (A.bitAt (.var r)) (B.bitAt (.var r)))))
  let j1 := max (max A.boundVar B.boundVar) (NumTerm.add kTerm .one).maxVar + 1
  let r1 := j1 + 1
  let body1 := mkBody j1 r1 (.add kTerm .one)
  let j0 := max (max A.boundVar B.boundVar) kTerm.maxVar + 1
  let r0 := j0 + 1
  let body0 := mkBody j0 r0 kTerm
  let z := max (carryForm A B (.add kTerm .one)).maxVar
    (max (carryForm A B kTerm).maxVar (max A.boundVar B.boundVar + kTerm.maxVar)) + 1
  let u := z + 1
  have hBody1Le : body1.maxVar ≤ (carryForm A B (.add kTerm .one)).maxVar :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hBody0Le : body0.maxVar ≤ (carryForm A B kTerm).maxVar :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hzM : max (max A.boundVar B.boundVar) kTerm.maxVar < z := by
    have : j1 ≤ (carryForm A B (.add kTerm .one)).maxVar := by
      dsimp only [carryForm, SigmaB0Form.maxVar]; omega
    dsimp only [z, j1, NumTerm.maxVar] at this ⊢; omega
  let impU := SigmaB0Form.imp (.lt (.var z) (.var u)) (.or (A.bitAt (.var u)) (B.bitAt (.var u)))
  let all1z : SigmaB0Form := .bAll u (.add kTerm .one) impU
  let all0z : SigmaB0Form := .bAll u kTerm impU
  let b1z : SigmaB0Form := .and (.and (A.bitAt (.var z)) (B.bitAt (.var z))) all1z
  let b0z : SigmaB0Form := .and (.and (A.bitAt (.var z)) (B.bitAt (.var z))) all0z
  have hbodySh : ∀ (j r : Nat) (b : NumTerm) (hb : b.maxVar < j) (hAB : max A.boundVar B.boundVar < j)
      (hjr : j < r) (t : NumTerm) (ht : t.maxVar < u),
      let tgt := SigmaB0Form.and (.and (A.bitAt t) (B.bitAt t))
        (.bAll u b (.imp (.lt t (.var u)) (.or (A.bitAt (.var u)) (B.bitAt (.var u)))))
      V0ExtProof [(mkBody j r b).substNum j t] [tgt] × V0ExtProof [tgt] [(mkBody j r b).substNum j t] := by
    intro j r b hb hAB hjr t ht
    refine v0SubstShape j t _ _ ⟨⟨A.bitAt_shape [] _ _ _ _ (fun y hy _ _ _ => by
        have : y ≠ j := by omega
        simp [updateEnv, this]) (fun _ _ _ => by simp [evalSub, NumTerm.evalLen]),
      B.bitAt_shape [] _ _ _ _ (fun y hy _ _ _ => by
        have : y ≠ j := by omega
        simp [updateEnv, this]) (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])⟩,
      ⟨fun ρ L _ => by
        dsimp only [evalSub]; rw [evalLen_congr_maxVar _ ρ L b fun y hy => by
          have : y ≠ j := by omega
          simp [updateEnv, this, NumTerm.evalLen]]
        rfl,
       fun v => ⟨fun ρ L _ => by
         simp only [evalSub, NumTerm.evalLen, updateEnv_ne _ _ (Nat.ne_of_lt hjr), updateEnv_same]
         rw [evalLen_congr_maxVar (fun x => (updateEnv NumTerm.var u v x).evalLen ρ L) ρ L t
           fun y hy => by
             have : y ≠ u := by omega
             simp [updateEnv, this, NumTerm.evalLen]],
         A.bitAt_shape [] _ _ _ _ (fun y hy _ _ _ => by
           have h1 : y ≠ j := by omega
           have h2 : y ≠ r := by omega
           have h3 : y ≠ u := by dsimp only [u]; omega
           simp [updateEnv, h1, h2, h3]) (fun _ _ _ => by simp [evalSub, NumTerm.evalLen]),
         B.bitAt_shape [] _ _ _ _ (fun y hy _ _ _ => by
           have h1 : y ≠ j := by omega
           have h2 : y ≠ r := by omega
           have h3 : y ≠ u := by dsimp only [u]; omega
           simp [updateEnv, h1, h2, h3]) (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])⟩⟩⟩
  have hb1z := hbodySh j1 r1 (.add kTerm .one) (by dsimp only [j1]; omega) (by dsimp only [j1]; omega)
    (by dsimp only [r1]; omega) (.var z) (by dsimp only [u, NumTerm.maxVar]; omega)
  have hb0z := hbodySh j0 r0 kTerm (by dsimp only [j0]; omega) (by dsimp only [j0]; omega)
    (by dsimp only [r0]; omega) (.var z) (by dsimp only [u, NumTerm.maxVar]; omega)
  have himpSh : ∀ t : NumTerm, V0ExtProof [impU.substNum u t]
      [.imp (.lt (.var z) t) (.or (A.bitAt t) (B.bitAt t))] ×
      V0ExtProof [.imp (.lt (.var z) t) (.or (A.bitAt t) (B.bitAt t))] [impU.substNum u t] := fun t =>
    v0SubstShape u t impU (.imp (.lt (.var z) t) (.or (A.bitAt t) (B.bitAt t)))
      ⟨fun ρ L _ => by
        have hzu : z ≠ u := by dsimp only [u]; omega
        simp [evalSub, NumTerm.evalLen, updateEnv, hzu],
       A.bitAt_shape [] _ _ _ _ (fun y hy _ _ _ => by
          have hyu : y ≠ u := by dsimp only [u]; omega
          simp [updateEnv, hyu])
         (fun _ _ _ => by simp [evalSub, NumTerm.evalLen]),
       B.bitAt_shape [] _ _ _ _ (fun y hy _ _ _ => by
          have hyu : y ≠ u := by dsimp only [u]; omega
          simp [updateEnv, hyu])
         (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])⟩
  have hall1_at_k : V0ExtProof [all1z, .lt (.var z) kTerm] [.or (A.bitAt kTerm) (B.bitAt kTerm)] :=
    v0ImpElim (.lt (.var z) kTerm) _
      (v0Cut1 (impU.substNum u kTerm)
        (v0BAllElim u (.add kTerm .one) kTerm impU (v0W (.ax all1z) (by v0mem) (by v0mem))
          (v0W (v0ArithTrue (.lt kTerm (.add kTerm .one)) rfl fun _ _ => by
            simp [satArithAtom, NumTerm.evalLen]) (by v0mem) (by v0mem)))
        (v0W (himpSh kTerm).1 (by v0mem) (by v0mem)))
      (v0W (.ax (.lt (.var z) kTerm)) (by v0mem) (by v0mem))
  have hall1_to_0 : V0ExtProof [all1z] [all0z] := by
    let w := max all1z.maxVar all0z.maxVar + 1
    exact .bAllR u w kTerm impU
      ⟨by dsimp only [w, all0z, SigmaB0Form.maxVar]; omega,
       by dsimp only [w, all0z, SigmaB0Form.maxVar]; omega,
       fun γ hγ => by rcases List.mem_singleton.mp hγ with rfl; dsimp only [w]; omega,
       fun _ h => (List.not_mem_nil h).elim⟩
      (v0Cut1 (.lt (.var w) (.add kTerm .one)) (v0W (v0ArithLtStep w kTerm) (by v0mem) (by v0mem))
        (v0W (.bAllL u (.add kTerm .one) (.var w) impU (.ax (impU.substNum u (.var w))))
          (by v0mem) (by v0mem)))
  have hall0_to_1 : V0ExtProof [all0z, .or (A.bitAt kTerm) (B.bitAt kTerm)] [all1z] := by
    let w := max (max all1z.maxVar all0z.maxVar) (SigmaB0Form.or (A.bitAt kTerm) (B.bitAt kTerm)).maxVar + 1
    have horW : V0ExtProof [.eq (.var w) kTerm, .or (A.bitAt kTerm) (B.bitAt kTerm)]
        [.or (A.bitAt (.var w)) (B.bitAt (.var w))] :=
      v0SwapL _ _ (.orL _ _
        (.orR₁ _ _ (v0SwapL _ _ (v0Cut1 (.eq kTerm (.var w))
          (v0W (.ofV0 (.basicEqSymm (.var w) kTerm)) (by v0mem) (by v0mem))
          (v0W (v0BitAtEq A kTerm (.var w)) (by v0mem) (by v0mem)))))
        (.orR₂ _ _ (v0SwapL _ _ (v0Cut1 (.eq kTerm (.var w))
          (v0W (.ofV0 (.basicEqSymm (.var w) kTerm)) (by v0mem) (by v0mem))
          (v0W (v0BitAtEq B kTerm (.var w)) (by v0mem) (by v0mem))))))
    exact .bAllR u w (.add kTerm .one) impU
      ⟨by dsimp only [w, all1z, SigmaB0Form.maxVar]; omega,
       by dsimp only [w, all1z, SigmaB0Form.maxVar]; omega,
       fun γ hγ => by
         rcases List.mem_cons.mp hγ with rfl | hr
         · dsimp only [w]; omega
         · rcases List.mem_singleton.mp hr with rfl; dsimp only [w]; omega,
       fun _ h => (List.not_mem_nil h).elim⟩
      (v0Cut1 (.or (.eq (.var w) kTerm) (.lt (.var w) kTerm)) (v0W (v0ArithLtSuccSplit w kTerm) (by v0mem) (by v0mem))
        (.orL _ _
          (v0Cut1 (.imp (.lt (.var z) (.var w)) (.or (A.bitAt (.var w)) (B.bitAt (.var w))))
            (v0ImpR _ _ (v0W horW (by v0mem) (by v0mem)))
            (v0W (himpSh (.var w)).2 (by v0mem) (by v0mem)))
          (v0W (.bAllL u kTerm (.var w) impU (.ax (impU.substNum u (.var w)))) (by v0mem) (by v0mem))))
  have hAtK_lt : (A.bitAt kTerm).maxVar < z ∧ (B.bitAt kTerm).maxVar < z :=
    ⟨Nat.lt_of_le_of_lt (A.bitAt_maxVar kTerm) (by dsimp only [z]; omega),
     Nat.lt_of_le_of_lt (B.bitAt_maxVar kTerm) (by dsimp only [z]; omega)⟩
  refine v0IffR _ _ ?_ ?_
  · refine .bExL j1 z (.add kTerm .one) body1
      ⟨by dsimp only [z, carryForm, SigmaB0Form.maxVar]; omega,
       by dsimp only [z]; omega,
       fun _ h => (List.not_mem_nil h).elim,
       (fun δ hδ => by
         rcases List.mem_singleton.mp hδ with rfl
         dsimp only [majForm, SigmaB0Form.xorForm, SigmaB0Form.maxVar]
         have : (carryForm A B kTerm).maxVar < z := by dsimp only [z]; omega
         omega)⟩ ?_
    refine v0Cut1 b1z (v0W hb1z.1 (by v0mem) (by v0mem))
      (v0Cut1 (.or (.eq (.var z) kTerm) (.lt (.var z) kTerm)) (v0W (v0ArithLtSuccSplit z kTerm) (by v0mem) (by v0mem))
        (.orL _ _ ?_ ?_))
    · have htab : V0ExtProof [A.bitAt kTerm, B.bitAt kTerm]
          [majForm (A.bitAt kTerm) (B.bitAt kTerm) (carryForm A B kTerm)] :=
        buildV0ExtTT (v0EnvOf [A.bitAt kTerm, B.bitAt kTerm, carryForm A B kTerm]) 3
          [.atom 0, .atom 1] [.majS (.atom 0) (.atom 1) (.atom 2)] rfl
      have hAk : V0ExtProof [.eq (.var z) kTerm, b1z] [A.bitAt kTerm] :=
        v0SwapL _ _ (.andL₁ (.and (A.bitAt (.var z)) (B.bitAt (.var z))) all1z
          (.andL₁ (A.bitAt (.var z)) (B.bitAt (.var z))
            (v0SwapL _ _ (v0BitAtEq A (.var z) kTerm))))
      have hBk : V0ExtProof [.eq (.var z) kTerm, b1z] [B.bitAt kTerm] :=
        v0SwapL _ _ (.andL₁ (.and (A.bitAt (.var z)) (B.bitAt (.var z))) all1z
          (.andL₂ (A.bitAt (.var z)) (B.bitAt (.var z))
            (v0SwapL _ _ (v0BitAtEq B (.var z) kTerm))))
      exact v0Cut1 (A.bitAt kTerm) (v0W hAk (by v0mem) (by v0mem))
        (v0Cut1 (B.bitAt kTerm) (v0W hBk (by v0mem) (by v0mem))
          (v0W htab (by v0mem) (by v0mem)))
    · have hc0 : V0ExtProof [.lt (.var z) kTerm, b1z] [carryForm A B kTerm] :=
        .bExR j0 kTerm (.var z) body0
          (v0Cut1 b0z (.andR _ _ (.andL₁ _ _ (.ax (.and (A.bitAt (.var z)) (B.bitAt (.var z)))))
              (.andL₂ _ _ hall1_to_0))
            (v0W hb0z.2 (by v0mem) (by v0mem)))
      have htab : V0ExtProof [.or (A.bitAt kTerm) (B.bitAt kTerm), carryForm A B kTerm]
          [majForm (A.bitAt kTerm) (B.bitAt kTerm) (carryForm A B kTerm)] :=
        buildV0ExtTT (v0EnvOf [A.bitAt kTerm, B.bitAt kTerm, carryForm A B kTerm]) 3
          [.or (.atom 0) (.atom 1), .atom 2] [.majS (.atom 0) (.atom 1) (.atom 2)] rfl
      exact v0Cut1 (carryForm A B kTerm) (v0W hc0 (by v0mem) (by v0mem))
        (v0Cut1 (.or (A.bitAt kTerm) (B.bitAt kTerm))
          (v0W (.andL₂ (.and (A.bitAt (.var z)) (B.bitAt (.var z))) all1z hall1_at_k) (by v0mem) (by v0mem))
          (v0W htab (by v0mem) (by v0mem)))
  · have hcases : V0ExtProof [majForm (A.bitAt kTerm) (B.bitAt kTerm) (carryForm A B kTerm)]
        [.or (.and (A.bitAt kTerm) (B.bitAt kTerm))
          (.and (.or (A.bitAt kTerm) (B.bitAt kTerm)) (carryForm A B kTerm))] :=
      buildV0ExtTT (v0EnvOf [A.bitAt kTerm, B.bitAt kTerm, carryForm A B kTerm]) 3
        [.majS (.atom 0) (.atom 1) (.atom 2)]
        [.or (.and (.atom 0) (.atom 1)) (.and (.or (.atom 0) (.atom 1)) (.atom 2))] rfl
    refine v0Cut1 _ hcases (.orL _ _ ?_ ?_)
    · have hb1k := hbodySh j1 r1 (.add kTerm .one) (by dsimp only [j1]; omega) (by dsimp only [j1]; omega)
        (by dsimp only [r1]; omega) kTerm (by dsimp only [u]; omega)
      let impK := SigmaB0Form.imp (.lt kTerm (.var u)) (.or (A.bitAt (.var u)) (B.bitAt (.var u)))
      let all1k : SigmaB0Form := .bAll u (.add kTerm .one) impK
      let w := max impK.maxVar (NumTerm.add kTerm .one).maxVar + 1
      have hallK : V0ExtProof [] [all1k] :=
        .bAllR u w (.add kTerm .one) impK
          ⟨by dsimp only [w]; omega, by dsimp only [w]; omega,
           fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
          (v0Cut1 (.imp (.lt kTerm (.var w)) (.or (A.bitAt (.var w)) (B.bitAt (.var w))))
            (v0ImpR _ _ (v0W
              (V0ExtProof.basicArith (Γ := [.lt kTerm (.var w), .lt (.var w) (.add kTerm .one)]) (Δ := [])
                (by v0mem) fun ρ L ha => by
              have h1 := of_decide_eq_true (ha _ List.mem_cons_self)
              have h2 := of_decide_eq_true (ha _ (List.mem_cons_of_mem _ List.mem_cons_self))
              dsimp only [satArithAtom, NumTerm.evalLen] at h1 h2; omega) (by v0mem) (by v0mem)))
            (v0W (v0SubstShape u (.var w) impK
              (.imp (.lt kTerm (.var w)) (.or (A.bitAt (.var w)) (B.bitAt (.var w))))
              ⟨fun ρ L _ => by
                dsimp only [evalSub, NumTerm.evalLen]
                rw [updateEnv_same, evalLen_congr_maxVar _ ρ L kTerm fun y hy => by
                  have hyu : y ≠ u := by dsimp only [u]; omega
                  simp [updateEnv, hyu, NumTerm.evalLen]]
                rfl,
               A.bitAt_shape [] _ _ _ _ (fun y hy _ _ _ => by
                  have hyu : y ≠ u := by dsimp only [u]; omega
                  simp [updateEnv, hyu])
                 (fun _ _ _ => by simp [evalSub, NumTerm.evalLen]),
               B.bitAt_shape [] _ _ _ _ (fun y hy _ _ _ => by
                  have hyu : y ≠ u := by dsimp only [u]; omega
                  simp [updateEnv, hyu])
                 (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])⟩).2 (by v0mem) (by v0mem)))
      exact v0BExIntro j1 (.add kTerm .one) kTerm body1
        (v0W (v0ArithTrue (.lt kTerm (.add kTerm .one)) rfl fun _ _ => by
          simp [satArithAtom, NumTerm.evalLen]) (by v0mem) (by v0mem))
        (v0Cut1 (.and (.and (A.bitAt kTerm) (B.bitAt kTerm)) all1k)
          (.andR _ _ (v0W (.ax (.and (A.bitAt kTerm) (B.bitAt kTerm))) (by v0mem) (by v0mem))
            (v0W hallK (by v0mem) (by v0mem)))
          (v0W hb1k.2 (by v0mem) (by v0mem)))
    · have hex_step : V0ExtProof [carryForm A B kTerm, .or (A.bitAt kTerm) (B.bitAt kTerm)]
          [carryForm A B (.add kTerm .one)] :=
        .bExL j0 z kTerm body0
          ⟨by dsimp only [z, carryForm, SigmaB0Form.maxVar]; omega,
           by dsimp only [z]; omega,
           fun γ hγ => by
             rcases List.mem_singleton.mp hγ with rfl
             have h1 := hAtK_lt.1; have h2 := hAtK_lt.2
             dsimp only [SigmaB0Form.maxVar]; omega,
           fun δ hδ => by rcases List.mem_singleton.mp hδ with rfl; dsimp only [z]; omega⟩
          (v0Cut1 b0z (v0W hb0z.1 (by v0mem) (by v0mem))
            (v0BExIntro j1 (.add kTerm .one) (.var z) body1 (v0W (v0ArithLtStep z kTerm) (by v0mem) (by v0mem))
              (v0Cut1 b1z
                (.andR _ _ (.andL₁ _ _ (v0W (.ax (.and (A.bitAt (.var z)) (B.bitAt (.var z))))
                    (by v0mem) (by v0mem)))
                  (.andL₂ _ _ (v0W hall0_to_1 (by v0mem) (by v0mem))))
                (v0W hb1z.2 (by v0mem) (by v0mem)))))
      exact v0W (.andL₂ _ _ (v0SwapL _ _ (.andL₁ _ _ (v0SwapL _ _ hex_step)))) (by v0mem) (by v0mem)

private def v0PropIffCong4 (S : PropSchema)
    (a0 a1 a2 a3 b0 b1 b2 b3 : SigmaB0Form) (Γ : List SigmaB0Form)
    (h0 : V0ExtProof Γ [a0.iff b0]) (h1 : V0ExtProof Γ [a1.iff b1])
    (h2 : V0ExtProof Γ [a2.iff b2]) (h3 : V0ExtProof Γ [a3.iff b3])
    (hB : V0ExtProof Γ [S.toSigmaB0 (v0EnvOf [b0, b1, b2, b3])]) :
    V0ExtProof Γ [S.toSigmaB0 (v0EnvOf [a0, a1, a2, a3])] := by
  have hiff := v0PropIffCong (v0EnvOf [a0, a1, a2, a3]) (v0EnvOf [b0, b1, b2, b3]) Γ
    (fun i => match i with
      | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3
      | _ + 4 => v0W (buildV0ExtTT (v0EnvOf []) 0 [] [.iff (.const false) (.const false)] rfl)
          (by v0mem) (by v0mem)) S
  exact v0Cut1 _ hiff (v0Cut1 _ (v0WeakL _ hB)
    (v0W (buildV0ExtTT (v0EnvOf [S.toSigmaB0 (v0EnvOf [a0, a1, a2, a3]),
      S.toSigmaB0 (v0EnvOf [b0, b1, b2, b3])]) 2 [.iff (.atom 0) (.atom 1), .atom 1] [.atom 0] rfl)
      (by v0mem) (by v0mem)))

private def v0ArithLeSuccLt (z : Nat) (wTerm : NumTerm) :
    V0ExtProof [.le (.add (.var z) .one) wTerm] [.lt (.var z) wTerm] :=
  .basicArith (by v0mem) fun ρ L ha => ⟨.lt (.var z) wTerm, List.mem_cons_self, by
    have h1 := of_decide_eq_true (ha _ List.mem_cons_self)
    dsimp only [satArithAtom, NumTerm.evalLen] at h1 ⊢; exact decide_eq_true (by omega)⟩

private def v0ArithLeSuccLe (z : Nat) (wTerm : NumTerm) :
    V0ExtProof [.le (.add (.var z) .one) wTerm] [.le (.var z) wTerm] :=
  .basicArith (by v0mem) fun ρ L ha => ⟨.le (.var z) wTerm, List.mem_cons_self, by
    have h1 := of_decide_eq_true (ha _ List.mem_cons_self)
    dsimp only [satArithAtom, NumTerm.evalLen] at h1 ⊢; exact decide_eq_true (by omega)⟩

private def v0ArithLtToLe (z : Nat) (wTerm : NumTerm) :
    V0ExtProof [.lt (.var z) wTerm] [.le (.var z) wTerm] :=
  .basicArith (by v0mem) fun ρ L ha => ⟨.le (.var z) wTerm, List.mem_cons_self, by
    have h1 := of_decide_eq_true (ha _ List.mem_cons_self)
    dsimp only [satArithAtom, NumTerm.evalLen] at h1 ⊢; exact decide_eq_true (by omega)⟩

/-- A `NumTerm`-indexed `Σ^B_0` predicate bundled with variable-bound and structural
shape-invariance certificates for clean `Σ^B_0`-induction via `v0IndPred`. -/
structure TermPredForm where
  -- Upper bound on all numeric variables free in `pred`.
  boundVar : Nat
  -- Parameterized `Σ^B_0` formula at index term `t`.
  pred : NumTerm → SigmaB0Form
  -- Every numeric variable in `pred t` is bounded by `boundVar + t.maxVar`.
  pred_maxVar : ∀ t : NumTerm, (pred t).maxVar ≤ boundVar + t.maxVar
  -- Structural shape invariance of `pred` under arithmetic side-conditions `C`.
  pred_shape : ∀ (C : List SigmaB0Form) (s₁ s₂ : Nat → NumTerm) (t₁ t₂ : NumTerm),
    (∀ y ≤ boundVar, ∀ ρ L, satArithList C ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L) →
    (∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂) →
    SameArithShapeEnv C s₁ s₂ (pred t₁) (pred t₂)

/-- Lift a `BitVecForm`'s bit predicate into a `TermPredForm`. -/
def TermPredForm.ofBit (A : BitVecForm) : TermPredForm where
  boundVar := A.boundVar
  pred := A.bitAt
  pred_maxVar := A.bitAt_maxVar
  pred_shape := A.bitAt_shape

/-- Lift `carryForm A B` into a `TermPredForm`. -/
def TermPredForm.ofCarry (A B : BitVecForm) : TermPredForm where
  boundVar := 2 * max A.boundVar B.boundVar + 2
  pred := carryForm A B
  pred_maxVar t := by have := carryForm_maxVar A B t; omega
  pred_shape C s₁ s₂ t₁ t₂ hf ht :=
    sameArithShapeEnv_carry C A B s₁ s₂ t₁ t₂ (fun y hy => hf y (by omega)) ht

/-- Lift the arithmetic bound `k ≤ w` into a `TermPredForm`. -/
def TermPredForm.leConst (w : NumTerm) : TermPredForm where
  boundVar := w.maxVar
  pred t := .le t w
  pred_maxVar t := by dsimp only [SigmaB0Form.maxVar]; omega
  pred_shape C s₁ s₂ t₁ t₂ hf ht := fun ρ L hC => by
    dsimp only [evalSub] at ht ⊢
    rw [ht ρ L hC, evalLen_congr_maxVar _ _ L w fun y hy => hf y hy ρ L hC]

/-- Lift the arithmetic condition `0 < k` into a `TermPredForm`. -/
def TermPredForm.ltZero : TermPredForm where
  boundVar := 0
  pred t := .lt .zero t
  pred_maxVar t := by dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  pred_shape C s₁ s₂ t₁ t₂ _ ht := fun ρ L hC => by
    dsimp only [evalSub, NumTerm.evalLen] at ht ⊢; rw [ht ρ L hC]

/-- Lift `∀j < k, A[j]` (all bits below `k` are `1`) into a `TermPredForm`. -/
def TermPredForm.allOnes (A : BitVecForm) : TermPredForm where
  boundVar := 2 * A.boundVar + 1
  pred t := .bAll (max A.boundVar t.maxVar + 1) t (A.bitAt (.var (max A.boundVar t.maxVar + 1)))
  pred_maxVar t := by
    have hA := A.bitAt_maxVar (.var (max A.boundVar t.maxVar + 1))
    dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar] at hA ⊢; omega
  pred_shape C s₁ s₂ t₁ t₂ hf ht :=
    ⟨ht, fun u => A.bitAt_shape C _ _ _ _
      (fun y hy ρ L hC => by
        have h1 : y ≠ max A.boundVar t₁.maxVar + 1 := by omega
        have h2 : y ≠ max A.boundVar t₂.maxVar + 1 := by omega
        rw [updateEnv_ne _ _ h1, updateEnv_ne _ _ h2]; exact hf y (by omega) ρ L hC)
      (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])⟩

/-- Negation combinator on `TermPredForm`. -/
def TermPredForm.neg (P : TermPredForm) : TermPredForm where
  boundVar := P.boundVar
  pred t := .neg (P.pred t)
  pred_maxVar t := P.pred_maxVar t
  pred_shape := P.pred_shape

/-- Conjunction combinator on `TermPredForm`. -/
def TermPredForm.and (P Q : TermPredForm) : TermPredForm where
  boundVar := max P.boundVar Q.boundVar
  pred t := .and (P.pred t) (Q.pred t)
  pred_maxVar t := by have hP := P.pred_maxVar t; have hQ := Q.pred_maxVar t; dsimp only [SigmaB0Form.maxVar]; omega
  pred_shape C s₁ s₂ t₁ t₂ hf ht :=
    ⟨P.pred_shape C s₁ s₂ t₁ t₂ (fun y hy => hf y (Nat.le_trans hy (Nat.le_max_left _ _))) ht,
     Q.pred_shape C s₁ s₂ t₁ t₂ (fun y hy => hf y (Nat.le_trans hy (Nat.le_max_right _ _))) ht⟩

/-- Disjunction combinator on `TermPredForm`. -/
def TermPredForm.or (P Q : TermPredForm) : TermPredForm where
  boundVar := max P.boundVar Q.boundVar
  pred t := .or (P.pred t) (Q.pred t)
  pred_maxVar t := by have hP := P.pred_maxVar t; have hQ := Q.pred_maxVar t; dsimp only [SigmaB0Form.maxVar]; omega
  pred_shape C s₁ s₂ t₁ t₂ hf ht :=
    ⟨P.pred_shape C s₁ s₂ t₁ t₂ (fun y hy => hf y (Nat.le_trans hy (Nat.le_max_left _ _))) ht,
     Q.pred_shape C s₁ s₂ t₁ t₂ (fun y hy => hf y (Nat.le_trans hy (Nat.le_max_right _ _))) ht⟩

/-- Implication combinator on `TermPredForm`. -/
def TermPredForm.imp (P Q : TermPredForm) : TermPredForm := (P.neg).or Q

/-- Biconditional combinator on `TermPredForm`. -/
def TermPredForm.iff (P Q : TermPredForm) : TermPredForm := (P.imp Q).and (Q.imp P)

/-- Exclusive-OR combinator on `TermPredForm`. -/
def TermPredForm.xor (P Q : TermPredForm) : TermPredForm := (P.and Q.neg).or (P.neg.and Q)

/-- **Generic `Σ^B_0`-Induction Harness over `TermPredForm`:** eliminates variable-freshness and
substitution boilerplate across all `V0ExtProof` binary-arithmetic and order inductions. -/
def v0IndPred (P : TermPredForm) (Γ Δ : List SigmaB0Form) (kTerm : NumTerm)
    (hBase : V0ExtProof Γ (P.pred .zero :: Δ))
    (hStep : ∀ z : Nat, max P.boundVar (max (listMaxVar Γ) (listMaxVar Δ)) < z →
      V0ExtProof (P.pred (.var z) :: Γ) (P.pred (.add (.var z) .one) :: Δ)) :
    V0ExtProof Γ (P.pred kTerm :: Δ) := by
  let x := max P.boundVar (max (listMaxVar Γ) (listMaxVar Δ)) + 1
  let z := max (P.pred (.var x)).maxVar (max P.boundVar (max (listMaxVar Γ) (listMaxVar Δ))) + 1
  have hsh : ∀ t : NumTerm, V0ExtProof [(P.pred (.var x)).substNum x t] [P.pred t] ×
      V0ExtProof [P.pred t] [(P.pred (.var x)).substNum x t] := fun t =>
    v0SubstShape x t (P.pred (.var x)) (P.pred t)
      (P.pred_shape [] (updateEnv NumTerm.var x t) NumTerm.var (.var x) t
        (fun y hy _ _ _ => by
          have hne : y ≠ x := by dsimp only [x]; omega
          simp [updateEnv, hne])
        (fun _ _ _ => by simp [evalSub, NumTerm.evalLen]))
  have hBase' : V0ExtProof Γ ((P.pred (.var x)).substNum x .zero :: Δ) :=
    .cut (P.pred .zero) (v0W hBase (fun _ h => h) (by v0mem))
      (v0W (hsh .zero).2 (by v0mem) (by v0mem))
  have hStep' : V0ExtProof ((P.pred (.var x)).substNum x (.var z) :: Γ)
      ((P.pred (.var x)).substNum x (.add (.var z) .one) :: Δ) :=
    v0Cut1 (P.pred (.var z)) (v0W (hsh (.var z)).1 (by v0mem) (by v0mem))
      (.cut (P.pred (.add (.var z) .one))
        (v0W (hStep z (by dsimp only [z]; omega)) (by v0mem) (by v0mem))
        (v0W (hsh (.add (.var z) .one)).2 (by v0mem) (by v0mem)))
  have hind := V0ExtProof.ind x z kTerm (P.pred (.var x))
    ⟨by dsimp only [z]; omega,
     fun γ hγ => Nat.lt_of_le_of_lt (le_listMaxVar hγ) (by dsimp only [z]; omega),
     fun δ hδ => Nat.lt_of_le_of_lt (le_listMaxVar hδ) (by dsimp only [z]; omega)⟩
    hBase' hStep'
  exact .cut ((P.pred (.var x)).substNum x kTerm)
    (v0W hind (fun _ h => h) (by v0mem))
    (v0W (hsh kTerm).1 (by v0mem) (by v0mem))

/-- Extract bit-equality at position `kTerm < wTerm` from `binEqForm A B wTerm`. -/
def v0_binEq_at (A B : BitVecForm) (wTerm kTerm : NumTerm) :
    V0ExtProof [binEqForm A B wTerm, .lt kTerm wTerm] [(A.bitAt kTerm).iff (B.bitAt kTerm)] := by
  dsimp only [binEqForm]
  let k := max (max A.boundVar B.boundVar) wTerm.maxVar + 1
  let body := (A.bitAt (.var k)).iff (B.bitAt (.var k))
  let P := (TermPredForm.ofBit A).iff (TermPredForm.ofBit B)
  have hsh := v0SubstShape k kTerm body ((A.bitAt kTerm).iff (B.bitAt kTerm))
    (P.pred_shape [] (updateEnv NumTerm.var k kTerm) NumTerm.var (.var k) kTerm
      (fun y hy _ _ _ => by
        have hne : y ≠ k := by
          dsimp only [P, TermPredForm.iff, TermPredForm.imp, TermPredForm.and, TermPredForm.or,
            TermPredForm.neg, TermPredForm.ofBit, k] at hy ⊢; omega
        simp [updateEnv, hne])
      (fun _ _ _ => by simp [evalSub, NumTerm.evalLen]))
  exact v0Cut1 (body.substNum k kTerm)
    (v0BAllElim k wTerm kTerm body (v0W (.ax (.bAll k wTerm body)) (by v0mem) (by v0mem))
      (v0W (.ax (.lt kTerm wTerm)) (by v0mem) (by v0mem)))
    (v0W hsh.1 (by v0mem) (by v0mem))

/-- Introduce `binEqForm A B wTerm` from a generic proof for fresh `z < wTerm`. -/
def v0_binEq_intro (A B : BitVecForm) (wTerm : NumTerm) (Γ Δ : List SigmaB0Form)
    (hbit : ∀ z : Nat,
      max (max A.boundVar B.boundVar) (max wTerm.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < z →
      V0ExtProof (.lt (.var z) wTerm :: Γ) (((A.bitAt (.var z)).iff (B.bitAt (.var z))) :: Δ)) :
    V0ExtProof Γ (binEqForm A B wTerm :: Δ) := by
  dsimp only [binEqForm]
  let k := max (max A.boundVar B.boundVar) wTerm.maxVar + 1
  let body := (A.bitAt (.var k)).iff (B.bitAt (.var k))
  let z := max body.maxVar (max (max A.boundVar B.boundVar)
    (max wTerm.maxVar (max (listMaxVar Γ) (listMaxVar Δ)))) + 1
  let P := (TermPredForm.ofBit A).iff (TermPredForm.ofBit B)
  have hsh := v0SubstShape k (.var z) body ((A.bitAt (.var z)).iff (B.bitAt (.var z)))
    (P.pred_shape [] (updateEnv NumTerm.var k (.var z)) NumTerm.var (.var k) (.var z)
      (fun y hy _ _ _ => by
        have hne : y ≠ k := by
          dsimp only [P, TermPredForm.iff, TermPredForm.imp, TermPredForm.and, TermPredForm.or,
            TermPredForm.neg, TermPredForm.ofBit, k] at hy ⊢; omega
        simp [updateEnv, hne])
      (fun _ _ _ => by simp [evalSub, NumTerm.evalLen]))
  exact .bAllR k z wTerm body
    ⟨by dsimp only [z]; omega, by dsimp only [z]; omega,
     fun γ hγ => Nat.lt_of_le_of_lt (le_listMaxVar hγ) (by dsimp only [z]; omega),
     fun δ hδ => Nat.lt_of_le_of_lt (le_listMaxVar hδ) (by dsimp only [z]; omega)⟩
    (.cut ((A.bitAt (.var z)).iff (B.bitAt (.var z)))
      (v0W (hbit z (by dsimp only [z]; omega)) (fun _ h => h) (by v0mem))
      (v0W hsh.2 (by v0mem) (by v0mem)))

/-- Reflexivity of `w`-bit equality in `V⁰`. -/
def v0_binEq_refl (A : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [] [binEqForm A A wTerm] :=
  v0_binEq_intro A A wTerm [] [] fun z _ =>
    v0W (buildV0ExtTT (v0EnvOf [A.bitAt (.var z)]) 1 [] [.iff (.atom 0) (.atom 0)] rfl)
      (by v0mem) (by v0mem)

/-- Symmetry of `w`-bit equality in `V⁰`. -/
def v0_binEq_symm (A B : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm A B wTerm] [binEqForm B A wTerm] :=
  v0_binEq_intro B A wTerm [binEqForm A B wTerm] [] fun z _ =>
    v0Cut1 ((A.bitAt (.var z)).iff (B.bitAt (.var z)))
      (v0W (v0_binEq_at A B wTerm (.var z)) (by v0mem) (by v0mem))
      (v0W (buildV0ExtTT (v0EnvOf [A.bitAt (.var z), B.bitAt (.var z)]) 2
        [.iff (.atom 0) (.atom 1)] [.iff (.atom 1) (.atom 0)] rfl) (by v0mem) (by v0mem))

/-- Transitivity of `w`-bit equality in `V⁰`. -/
def v0_binEq_trans (A B C : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm A B wTerm, binEqForm B C wTerm] [binEqForm A C wTerm] :=
  v0_binEq_intro A C wTerm [binEqForm A B wTerm, binEqForm B C wTerm] [] fun z _ =>
    v0Cut1 ((A.bitAt (.var z)).iff (B.bitAt (.var z)))
      (v0W (v0_binEq_at A B wTerm (.var z)) (by v0mem) (by v0mem))
      (v0Cut1 ((B.bitAt (.var z)).iff (C.bitAt (.var z)))
        (v0W (v0_binEq_at B C wTerm (.var z)) (by v0mem) (by v0mem))
        (v0W (buildV0ExtTT (v0EnvOf [A.bitAt (.var z), B.bitAt (.var z), C.bitAt (.var z)]) 3
          [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)] [.iff (.atom 0) (.atom 2)] rfl)
          (by v0mem) (by v0mem)))

/-- Congruence of `carryForm` under `w`-bit equality (`A₁ = A₂ ∧ B₁ = B₂ ∧ k ≤ w ⇒ c₁(k) ↔ c₂(k)`). -/
def v0_binEq_carry_congr (A₁ A₂ B₁ B₂ : BitVecForm) (wTerm kTerm : NumTerm) :
    V0ExtProof [binEqForm A₁ A₂ wTerm, binEqForm B₁ B₂ wTerm, .le kTerm wTerm]
      [(carryForm A₁ B₁ kTerm).iff (carryForm A₂ B₂ kTerm)] := by
  let P := (TermPredForm.leConst wTerm).imp
    ((TermPredForm.ofCarry A₁ B₁).iff (TermPredForm.ofCarry A₂ B₂))
  have hind : V0ExtProof [binEqForm A₁ A₂ wTerm, binEqForm B₁ B₂ wTerm] [P.pred kTerm] :=
    v0IndPred P [binEqForm A₁ A₂ wTerm, binEqForm B₁ B₂ wTerm] [] kTerm
      (v0ImpR _ _ (v0CutR (carryForm A₁ B₁ .zero) (v0_carry_zero A₁ B₁)
        (v0CutR (carryForm A₂ B₂ .zero) (v0_carry_zero A₂ B₂)
          (v0W (buildV0ExtTT (v0EnvOf [carryForm A₁ B₁ .zero, carryForm A₂ B₂ .zero]) 2
            [] [.atom 0, .atom 1, .iff (.atom 0) (.atom 1)] rfl) (by v0mem) (by v0mem)))))
      (fun z _ =>
        v0ImpR _ _
          (v0Cut1 (.lt (.var z) wTerm) (v0W (v0ArithLeSuccLt z wTerm) (by v0mem) (by v0mem))
            (v0Cut1 (.le (.var z) wTerm) (v0W (v0ArithLeSuccLe z wTerm) (by v0mem) (by v0mem))
              (v0Cut1 ((carryForm A₁ B₁ (.var z)).iff (carryForm A₂ B₂ (.var z)))
                (v0ImpElim (.le (.var z) wTerm) _ (v0W (.ax (P.pred (.var z))) (by v0mem) (by v0mem))
                  (v0W (.ax (.le (.var z) wTerm)) (by v0mem) (by v0mem)))
                (v0Cut1 ((A₁.bitAt (.var z)).iff (A₂.bitAt (.var z)))
                  (v0W (v0_binEq_at A₁ A₂ wTerm (.var z)) (by v0mem) (by v0mem))
                  (v0Cut1 ((B₁.bitAt (.var z)).iff (B₂.bitAt (.var z)))
                    (v0W (v0_binEq_at B₁ B₂ wTerm (.var z)) (by v0mem) (by v0mem))
                    (v0Cut1 _ (v0W (v0_carry_succ A₁ B₁ (.var z)) (by v0mem) (by v0mem))
                      (v0Cut1 _ (v0W (v0_carry_succ A₂ B₂ (.var z)) (by v0mem) (by v0mem))
                        (v0Cut1 _ (v0W (buildV0ExtTT
                            (v0EnvOf [A₁.bitAt (.var z), A₂.bitAt (.var z), B₁.bitAt (.var z),
                              B₂.bitAt (.var z), carryForm A₁ B₁ (.var z), carryForm A₂ B₂ (.var z)]) 6
                            [.iff (.atom 0) (.atom 1), .iff (.atom 2) (.atom 3), .iff (.atom 4) (.atom 5)]
                            [.iff (.majS (.atom 0) (.atom 2) (.atom 4))
                              (.majS (.atom 1) (.atom 3) (.atom 5))] rfl) (by v0mem) (by v0mem))
                          (v0W (buildV0ExtTT
                            (v0EnvOf [carryForm A₁ B₁ (.add (.var z) .one),
                              carryForm A₂ B₂ (.add (.var z) .one),
                              majForm (A₁.bitAt (.var z)) (B₁.bitAt (.var z)) (carryForm A₁ B₁ (.var z)),
                              majForm (A₂.bitAt (.var z)) (B₂.bitAt (.var z)) (carryForm A₂ B₂ (.var z))]) 4
                            [.iff (.atom 0) (.atom 2), .iff (.atom 1) (.atom 3), .iff (.atom 2) (.atom 3)]
                            [.iff (.atom 0) (.atom 1)] rfl) (by v0mem) (by v0mem)))))))))))
  exact v0ImpElim (.le kTerm wTerm) _ (v0W hind (by v0mem) (by v0mem))
    (v0W (.ax (.le kTerm wTerm)) (by v0mem) (by v0mem))

/-- Congruence of `binSumBV` under `w`-bit equality in `V⁰`. -/
def v0_binEq_binSum_congr (A₁ A₂ B₁ B₂ : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm A₁ A₂ wTerm, binEqForm B₁ B₂ wTerm]
      [binEqForm (binSumBV A₁ B₁) (binSumBV A₂ B₂) wTerm] :=
  v0_binEq_intro (binSumBV A₁ B₁) (binSumBV A₂ B₂) wTerm
    [binEqForm A₁ A₂ wTerm, binEqForm B₁ B₂ wTerm] [] fun z _ =>
      v0Cut1 (.le (.var z) wTerm) (v0W (v0ArithLtToLe z wTerm) (by v0mem) (by v0mem))
        (v0Cut1 ((A₁.bitAt (.var z)).iff (A₂.bitAt (.var z)))
          (v0W (v0_binEq_at A₁ A₂ wTerm (.var z)) (by v0mem) (by v0mem))
          (v0Cut1 ((B₁.bitAt (.var z)).iff (B₂.bitAt (.var z)))
            (v0W (v0_binEq_at B₁ B₂ wTerm (.var z)) (by v0mem) (by v0mem))
            (v0Cut1 ((carryForm A₁ B₁ (.var z)).iff (carryForm A₂ B₂ (.var z)))
              (v0W (v0_binEq_carry_congr A₁ A₂ B₁ B₂ wTerm (.var z)) (by v0mem) (by v0mem))
              (v0W (buildV0ExtTT
                (v0EnvOf [A₁.bitAt (.var z), A₂.bitAt (.var z), B₁.bitAt (.var z), B₂.bitAt (.var z),
                  carryForm A₁ B₁ (.var z), carryForm A₂ B₂ (.var z)]) 6
                [.iff (.atom 0) (.atom 1), .iff (.atom 2) (.atom 3), .iff (.atom 4) (.atom 5)]
                [.iff (.xorS (.xorS (.atom 0) (.atom 2)) (.atom 4))
                  (.xorS (.xorS (.atom 1) (.atom 3)) (.atom 5))] rfl) (by v0mem) (by v0mem)))))

/-- Adding zero never generates a carry: `carryForm A zeroBV kTerm ⇒ ⊥`. -/
def v0_carry_zero_right (A : BitVecForm) (kTerm : NumTerm) :
    V0ExtProof [carryForm A zeroBV kTerm] [] := by
  have hind : V0ExtProof [] [(TermPredForm.ofCarry A zeroBV).neg.pred kTerm] :=
    v0IndPred (TermPredForm.ofCarry A zeroBV).neg [] [] kTerm
      (.negR _ (v0_carry_zero A zeroBV))
      (fun z _ =>
        v0Cut1 _ (v0W (v0_carry_succ A zeroBV (.var z)) (by v0mem) (by v0mem))
          (v0W (buildV0ExtTT
            (v0EnvOf [A.bitAt (.var z), carryForm A zeroBV (.var z),
              carryForm A zeroBV (.add (.var z) .one)]) 3
            [.neg (.atom 1), .iff (.atom 2) (.majS (.atom 0) (.const false) (.atom 1))]
            [.neg (.atom 2)] rfl) (by v0mem) (by v0mem)))
  exact v0Cut1 (.neg (carryForm A zeroBV kTerm)) (v0W hind (by v0mem) (by v0mem))
    (.negL _ (.ax _))

/-- Additive right identity in `V⁰`: `A + 0 = A (mod 2^w)`. -/
def v0_binSum_zero (A : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [] [binEqForm (binSumBV A zeroBV) A wTerm] :=
  v0_binEq_intro (binSumBV A zeroBV) A wTerm [] [] fun z _ =>
    v0CutR (carryForm A zeroBV (.var z)) (v0_carry_zero_right A (.var z))
      (v0W (buildV0ExtTT (v0EnvOf [A.bitAt (.var z), carryForm A zeroBV (.var z)]) 2
        [] [.atom 1, .iff (.xorS (.xorS (.atom 0) (.const false)) (.atom 1)) (.atom 0)] rfl)
        (by v0mem) (by v0mem))

/-- Commutativity of carry-lookahead in `V⁰`: `carryForm A B k ↔ carryForm B A k`. -/
def v0_carry_comm (A B : BitVecForm) (kTerm : NumTerm) :
    V0ExtProof [] [(carryForm A B kTerm).iff (carryForm B A kTerm)] :=
  v0IndPred ((TermPredForm.ofCarry A B).iff (TermPredForm.ofCarry B A)) [] [] kTerm
    (v0CutR (carryForm A B .zero) (v0_carry_zero A B)
      (v0CutR (carryForm B A .zero) (v0_carry_zero B A)
        (v0W (buildV0ExtTT (v0EnvOf [carryForm A B .zero, carryForm B A .zero]) 2
          [] [.atom 0, .atom 1, .iff (.atom 0) (.atom 1)] rfl) (by v0mem) (by v0mem))))
    (fun z _ =>
      v0Cut1 _ (v0W (v0_carry_succ A B (.var z)) (by v0mem) (by v0mem))
        (v0Cut1 _ (v0W (v0_carry_succ B A (.var z)) (by v0mem) (by v0mem))
          (v0W (buildV0ExtTT
            (v0EnvOf [A.bitAt (.var z), B.bitAt (.var z), carryForm A B (.var z),
              carryForm B A (.var z), carryForm A B (.add (.var z) .one),
              carryForm B A (.add (.var z) .one)]) 6
            [.iff (.atom 2) (.atom 3),
             .iff (.atom 4) (.majS (.atom 0) (.atom 1) (.atom 2)),
             .iff (.atom 5) (.majS (.atom 1) (.atom 0) (.atom 3))]
            [.iff (.atom 4) (.atom 5)] rfl) (by v0mem) (by v0mem))))

/-- Commutativity of modular binary addition in `V⁰`: `A + B = B + A (mod 2^w)`. -/
def v0_binSum_comm (A B : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [] [binEqForm (binSumBV A B) (binSumBV B A) wTerm] :=
  v0_binEq_intro (binSumBV A B) (binSumBV B A) wTerm [] [] fun z _ =>
    v0Cut1 ((carryForm A B (.var z)).iff (carryForm B A (.var z)))
      (v0W (v0_carry_comm A B (.var z)) (by v0mem) (by v0mem))
      (v0W (buildV0ExtTT
        (v0EnvOf [A.bitAt (.var z), B.bitAt (.var z), carryForm A B (.var z),
          carryForm B A (.var z)]) 4
        [.iff (.atom 2) (.atom 3)]
        [.iff (.xorS (.xorS (.atom 0) (.atom 1)) (.atom 2))
          (.xorS (.xorS (.atom 1) (.atom 0)) (.atom 3))] rfl) (by v0mem) (by v0mem))

/-- Inductive carry-chain invariant for `A + 1`: `¬(one[k] ∧ c(A,1,k))` and
`(one[k] ⊕ c(A,1,k)) ↔ ∀j < k, A[j]`. -/
def v0_carry_one_allOnes (A : BitVecForm) (kTerm : NumTerm) :
    V0ExtProof [] [.and (.neg (.and (oneBV.bitAt kTerm) (carryForm A oneBV kTerm)))
      (((oneBV.bitAt kTerm).xorForm (carryForm A oneBV kTerm)).iff
        ((TermPredForm.allOnes A).pred kTerm))] := by
  let P := (((TermPredForm.ofBit oneBV).and (TermPredForm.ofCarry A oneBV)).neg).and
    (((TermPredForm.ofBit oneBV).xor (TermPredForm.ofCarry A oneBV)).iff (TermPredForm.allOnes A))
  refine v0IndPred P [] [] kTerm ?_ ?_
  · have hAll0 : V0ExtProof [] [(TermPredForm.allOnes A).pred .zero] := by
      dsimp only [TermPredForm.allOnes]
      let j := max A.boundVar NumTerm.zero.maxVar + 1
      let w := (A.bitAt (.var j)).maxVar + 1
      exact .bAllR j w .zero (A.bitAt (.var j))
        ⟨by dsimp only [NumTerm.maxVar, w]; omega, by dsimp only [w]; omega,
         fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
        (v0W (v0ArithFalse (.lt (.var w) .zero) rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
          (by v0mem) (by v0mem))
    exact v0Cut1 ((TermPredForm.allOnes A).pred .zero) hAll0
      (v0Cut1 (oneBV.bitAt .zero)
        (v0W (v0ArithTrue (.eq .zero .zero) rfl fun _ _ => by simp [satArithAtom]) (by v0mem) (by v0mem))
        (v0CutR (carryForm A oneBV .zero) (v0_carry_zero A oneBV)
          (v0W (buildV0ExtTT
            (v0EnvOf [oneBV.bitAt .zero, carryForm A oneBV .zero, (TermPredForm.allOnes A).pred .zero]) 3
            [.atom 0, .atom 2]
            [.atom 1, .and (.neg (.and (.atom 0) (.atom 1))) (.iff (.xorS (.atom 0) (.atom 1)) (.atom 2))]
            rfl) (by v0mem) (by v0mem))))
  · intro z _
    have hOneS : V0ExtProof [oneBV.bitAt (.add (.var z) .one)] [] :=
      v0ArithFalse (.eq (.add (.var z) .one) .zero) rfl fun _ _ => by
        simp [satArithAtom, NumTerm.evalLen]
    have hAllStep : V0ExtProof []
        [((TermPredForm.allOnes A).pred (.add (.var z) .one)).iff
          (.and ((TermPredForm.allOnes A).pred (.var z)) (A.bitAt (.var z)))] := by
      dsimp only [TermPredForm.allOnes]
      let j1 := max A.boundVar (NumTerm.add (.var z) .one).maxVar + 1
      let j0 := max A.boundVar (NumTerm.var z).maxVar + 1
      let w := max (A.bitAt (.var j1)).maxVar (max (A.bitAt (.var j0)).maxVar
        (max (A.bitAt (.var z)).maxVar (max A.boundVar z))) + 2
      have hshBV : ∀ (j : Nat) (hj : A.boundVar < j) (t : NumTerm),
          V0ExtProof [(A.bitAt (.var j)).substNum j t] [A.bitAt t] ×
          V0ExtProof [A.bitAt t] [(A.bitAt (.var j)).substNum j t] := fun j hj t =>
        v0SubstShape j t (A.bitAt (.var j)) (A.bitAt t)
          (A.bitAt_shape [] _ _ _ _ (fun y hy _ _ _ => by
            have hne : y ≠ j := by omega
            simp [updateEnv, hne]) (fun _ _ _ => by simp [evalSub, NumTerm.evalLen]))
      have hsh1 := hshBV j1 (by dsimp only [j1]; omega)
      have hsh0 := hshBV j0 (by dsimp only [j0]; omega)
      refine v0IffR _ _ ?_ ?_
      · refine .andR _ _ ?_ ?_
        · refine .bAllR j0 w (.var z) (A.bitAt (.var j0))
            ⟨by dsimp only [w, NumTerm.maxVar]; omega, by dsimp only [w]; omega,
             fun γ hγ => by
               rcases List.mem_singleton.mp hγ with rfl
               have h1 := A.bitAt_maxVar (.var j1)
               dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar, w, j1] at h1 ⊢; omega,
             fun _ h => (List.not_mem_nil h).elim⟩ ?_
          exact v0Cut1 (.lt (.var w) (.add (.var z) .one)) (v0W (v0ArithLtStep w (.var z)) (by v0mem) (by v0mem))
            (v0Cut1 ((A.bitAt (.var j1)).substNum j1 (.var w))
              (v0BAllElim j1 (.add (.var z) .one) (.var w) (A.bitAt (.var j1))
                (v0W (.ax (.bAll j1 (.add (.var z) .one) (A.bitAt (.var j1)))) (by v0mem) (by v0mem))
                (v0W (.ax (.lt (.var w) (.add (.var z) .one))) (by v0mem) (by v0mem)))
              (v0Cut1 (A.bitAt (.var w)) (v0W (hsh1 (.var w)).1 (by v0mem) (by v0mem))
                (v0W (hsh0 (.var w)).2 (by v0mem) (by v0mem))))
        · exact v0Cut1 ((A.bitAt (.var j1)).substNum j1 (.var z))
            (v0BAllElim j1 (.add (.var z) .one) (.var z) (A.bitAt (.var j1))
              (v0W (.ax (.bAll j1 (.add (.var z) .one) (A.bitAt (.var j1)))) (by v0mem) (by v0mem))
              (v0W (v0ArithTrue (.lt (.var z) (.add (.var z) .one)) rfl fun _ _ => by
                simp [satArithAtom, NumTerm.evalLen]) (by v0mem) (by v0mem)))
            (v0W (hsh1 (.var z)).1 (by v0mem) (by v0mem))
      · refine .bAllR j1 w (.add (.var z) .one) (A.bitAt (.var j1))
          ⟨by dsimp only [w, NumTerm.maxVar]; omega, by dsimp only [w]; omega,
           fun γ hγ => by
             rcases List.mem_singleton.mp hγ with rfl
             have h1 := A.bitAt_maxVar (.var j0)
             dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar, w, j0] at h1 ⊢; omega,
           fun _ h => (List.not_mem_nil h).elim⟩ ?_
        exact v0Cut1 (.or (.eq (.var w) (.var z)) (.lt (.var w) (.var z)))
          (v0W (v0ArithLtSuccSplit w (.var z)) (by v0mem) (by v0mem))
          (.orL _ _
            (v0Cut1 (A.bitAt (.var w))
              (v0Cut1 (.eq (.var z) (.var w))
                (v0W (.ofV0 (.basicEqSymm (.var w) (.var z))) (by v0mem) (by v0mem))
                (v0W (v0SwapL _ _ (.andL₂ _ _ (v0SwapL _ _ (v0BitAtEq A (.var z) (.var w)))))
                  (by v0mem) (by v0mem)))
              (v0W (hsh1 (.var w)).2 (by v0mem) (by v0mem)))
            (v0Cut1 ((A.bitAt (.var j0)).substNum j0 (.var w))
              (v0BAllElim j0 (.var z) (.var w) (A.bitAt (.var j0))
                (v0W (.andL₁ (.bAll j0 (.var z) (A.bitAt (.var j0))) (A.bitAt (.var z))
                  (.ax (.bAll j0 (.var z) (A.bitAt (.var j0))))) (by v0mem) (by v0mem))
                (v0W (.ax (.lt (.var w) (.var z))) (by v0mem) (by v0mem)))
              (v0Cut1 (A.bitAt (.var w)) (v0W (hsh0 (.var w)).1 (by v0mem) (by v0mem))
                (v0W (hsh1 (.var w)).2 (by v0mem) (by v0mem)))))
    exact v0Cut1 _ (v0W hAllStep (by v0mem) (by v0mem))
      (v0Cut1 _ (v0W (v0_carry_succ A oneBV (.var z)) (by v0mem) (by v0mem))
        (v0CutR (oneBV.bitAt (.add (.var z) .one)) hOneS
          (v0W (buildV0ExtTT
            (v0EnvOf [A.bitAt (.var z), oneBV.bitAt (.var z), carryForm A oneBV (.var z),
              (TermPredForm.allOnes A).pred (.var z), oneBV.bitAt (.add (.var z) .one),
              carryForm A oneBV (.add (.var z) .one),
              (TermPredForm.allOnes A).pred (.add (.var z) .one)]) 7
            [.and (.neg (.and (.atom 1) (.atom 2))) (.iff (.xorS (.atom 1) (.atom 2)) (.atom 3)),
             .iff (.atom 6) (.and (.atom 3) (.atom 0)),
             .iff (.atom 5) (.majS (.atom 0) (.atom 1) (.atom 2))]
            [.atom 4,
             .and (.neg (.and (.atom 4) (.atom 5))) (.iff (.xorS (.atom 4) (.atom 5)) (.atom 6))]
            rfl) (by v0mem) (by v0mem))))

/-- Equivalence between `binSuccForm A B wTerm` and `binEqForm B (binSumBV A oneBV) wTerm` in `V⁰`. -/
def v0_binSum_one_iff_succ (A B : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [] [(binSuccForm A B wTerm).iff (binEqForm B (binSumBV A oneBV) wTerm)] := by
  let kS := max (max A.boundVar B.boundVar) wTerm.maxVar + 1
  let jS := kS + 1
  let bodyS := (B.bitAt (.var kS)).iff
    ((A.bitAt (.var kS)).xorForm (.bAll jS (.var kS) (A.bitAt (.var jS))))
  have hshS : ∀ t : NumTerm,
      V0ExtProof [bodyS.substNum kS t]
        [(B.bitAt t).iff ((A.bitAt t).xorForm ((TermPredForm.allOnes A).pred t))] ×
      V0ExtProof [(B.bitAt t).iff ((A.bitAt t).xorForm ((TermPredForm.allOnes A).pred t))]
        [bodyS.substNum kS t] := fun t =>
    v0SubstShape kS t bodyS
      ((B.bitAt t).iff ((A.bitAt t).xorForm ((TermPredForm.allOnes A).pred t)))
      (by
        have hB := B.bitAt_shape [] (updateEnv NumTerm.var kS t) NumTerm.var (.var kS) t
          (fun y hy _ _ _ => by
            have hne : y ≠ kS := by dsimp only [kS]; omega
            simp [updateEnv, hne])
          (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])
        have hA := A.bitAt_shape [] (updateEnv NumTerm.var kS t) NumTerm.var (.var kS) t
          (fun y hy _ _ _ => by
            have hne : y ≠ kS := by dsimp only [kS]; omega
            simp [updateEnv, hne])
          (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])
        have hAll : SameArithShapeEnv [] (updateEnv NumTerm.var kS t) NumTerm.var
            (.bAll jS (.var kS) (A.bitAt (.var jS))) ((TermPredForm.allOnes A).pred t) :=
          ⟨fun _ _ _ => by simp [evalSub, NumTerm.evalLen], fun u =>
            A.bitAt_shape [] _ _ _ _
              (fun y hy _ _ _ => by
                have h1 : y ≠ kS := by dsimp only [kS]; omega
                have h2 : y ≠ jS := by dsimp only [jS, kS]; omega
                have h3 : y ≠ max A.boundVar t.maxVar + 1 := by omega
                simp [updateEnv, h1, h2, h3])
              (fun _ _ _ => by simp [evalSub, NumTerm.evalLen])⟩
        exact ⟨⟨hB, ⟨⟨hA, hAll⟩, ⟨hA, hAll⟩⟩⟩, ⟨⟨⟨hA, hAll⟩, ⟨hA, hAll⟩⟩, hB⟩⟩)
  refine v0IffR _ _ ?_ ?_
  · exact v0_binEq_intro B (binSumBV A oneBV) wTerm [binSuccForm A B wTerm] [] fun z _ =>
      v0Cut1 (bodyS.substNum kS (.var z))
        (v0BAllElim kS wTerm (.var z) bodyS
          (v0W (.ax (binSuccForm A B wTerm)) (by v0mem) (by v0mem))
          (v0W (.ax (.lt (.var z) wTerm)) (by v0mem) (by v0mem)))
        (v0Cut1 ((B.bitAt (.var z)).iff ((A.bitAt (.var z)).xorForm ((TermPredForm.allOnes A).pred (.var z))))
          (v0W (hshS (.var z)).1 (by v0mem) (by v0mem))
          (v0Cut1 _ (v0W (v0_carry_one_allOnes A (.var z)) (by v0mem) (by v0mem))
            (v0W (buildV0ExtTT
              (v0EnvOf [A.bitAt (.var z), B.bitAt (.var z), oneBV.bitAt (.var z),
                carryForm A oneBV (.var z), (TermPredForm.allOnes A).pred (.var z)]) 5
              [.iff (.atom 1) (.xorS (.atom 0) (.atom 4)),
               .and (.neg (.and (.atom 2) (.atom 3))) (.iff (.xorS (.atom 2) (.atom 3)) (.atom 4))]
              [.iff (.atom 1) (.xorS (.xorS (.atom 0) (.atom 2)) (.atom 3))] rfl)
              (by v0mem) (by v0mem))))
  · let z := max bodyS.maxVar (max (binEqForm B (binSumBV A oneBV) wTerm).maxVar wTerm.maxVar) + 1
    exact .bAllR kS z wTerm bodyS
      ⟨by dsimp only [z]; omega, by dsimp only [z]; omega,
       fun γ hγ => by rcases List.mem_singleton.mp hγ with rfl; dsimp only [z]; omega,
       fun _ h => (List.not_mem_nil h).elim⟩
      (v0Cut1 ((B.bitAt (.var z)).iff ((binSumBV A oneBV).bitAt (.var z)))
        (v0W (v0_binEq_at B (binSumBV A oneBV) wTerm (.var z)) (by v0mem) (by v0mem))
        (v0Cut1 _ (v0W (v0_carry_one_allOnes A (.var z)) (by v0mem) (by v0mem))
          (v0Cut1 ((B.bitAt (.var z)).iff ((A.bitAt (.var z)).xorForm ((TermPredForm.allOnes A).pred (.var z))))
            (v0W (buildV0ExtTT
              (v0EnvOf [A.bitAt (.var z), B.bitAt (.var z), oneBV.bitAt (.var z),
                carryForm A oneBV (.var z), (TermPredForm.allOnes A).pred (.var z)]) 5
              [.iff (.atom 1) (.xorS (.xorS (.atom 0) (.atom 2)) (.atom 3)),
               .and (.neg (.and (.atom 2) (.atom 3))) (.iff (.xorS (.atom 2) (.atom 3)) (.atom 4))]
              [.iff (.atom 1) (.xorS (.atom 0) (.atom 4))] rfl) (by v0mem) (by v0mem))
            (v0W (hshS (.var z)).2 (by v0mem) (by v0mem)))))

/-- Two-bit carry invariant schema `(a ⊕ b ↔ c ⊕ d) ∧ ((a ∧ b) ↔ (c ∧ d))`. -/
private def carrySum2EqS (a b c d : PropSchema) : PropSchema :=
  .and (.iff (.xorS a b) (.xorS c d)) (.iff (.and a b) (.and c d))

/-- **Carry Associativity Invariant (`V0ExtProof`):** for all `k`, the 2-bit carry sums
`carry(A, B, k) + carry(A + B, C, k)` and `carry(B, C, k) + carry(A, B + C, k)` coincide. -/
def v0_carry_assoc (A B C : BitVecForm) (kTerm : NumTerm) :
    V0ExtProof []
      [.and (((carryForm A B kTerm).xorForm (carryForm (binSumBV A B) C kTerm)).iff
          ((carryForm B C kTerm).xorForm (carryForm A (binSumBV B C) kTerm)))
        ((SigmaB0Form.and (carryForm A B kTerm) (carryForm (binSumBV A B) C kTerm)).iff
          (.and (carryForm B C kTerm) (carryForm A (binSumBV B C) kTerm)))] := by
  let c1 := TermPredForm.ofCarry A B
  let c2 := TermPredForm.ofCarry (binSumBV A B) C
  let c3 := TermPredForm.ofCarry B C
  let c4 := TermPredForm.ofCarry A (binSumBV B C)
  let P := ((c1.xor c2).iff (c3.xor c4)).and ((c1.and c2).iff (c3.and c4))
  refine v0IndPred P [] [] kTerm ?_ ?_
  · exact v0CutR (c1.pred .zero) (v0_carry_zero A B)
      (v0CutR (c2.pred .zero) (v0_carry_zero (binSumBV A B) C)
        (v0CutR (c3.pred .zero) (v0_carry_zero B C)
          (v0CutR (c4.pred .zero) (v0_carry_zero A (binSumBV B C))
            (v0W (buildV0ExtTT (v0EnvOf [c1.pred .zero, c2.pred .zero, c3.pred .zero, c4.pred .zero]) 4
              [] [.atom 0, .atom 1, .atom 2, .atom 3,
                  carrySum2EqS (.atom 0) (.atom 1) (.atom 2) (.atom 3)] rfl)
              (by v0mem) (by v0mem)))))
  · intro z _
    let m1 := PropSchema.majS (.atom 0) (.atom 1) (.atom 3)
    let m2 := PropSchema.majS (.xorS (.xorS (.atom 0) (.atom 1)) (.atom 3)) (.atom 2) (.atom 4)
    let m3 := PropSchema.majS (.atom 1) (.atom 2) (.atom 5)
    let m4 := PropSchema.majS (.atom 0) (.xorS (.xorS (.atom 1) (.atom 2)) (.atom 5)) (.atom 6)
    let env1 := v0EnvOf [A.bitAt (.var z), B.bitAt (.var z), C.bitAt (.var z),
      c1.pred (.var z), c2.pred (.var z), c3.pred (.var z), c4.pred (.var z)]
    have hstep := buildV0ExtTT env1 7
      [carrySum2EqS (.atom 3) (.atom 4) (.atom 5) (.atom 6)] [carrySum2EqS m1 m2 m3 m4] rfl
    exact v0PropIffCong4 (carrySum2EqS (.atom 0) (.atom 1) (.atom 2) (.atom 3))
      (c1.pred (.add (.var z) .one)) (c2.pred (.add (.var z) .one))
      (c3.pred (.add (.var z) .one)) (c4.pred (.add (.var z) .one))
      (m1.toSigmaB0 env1) (m2.toSigmaB0 env1) (m3.toSigmaB0 env1) (m4.toSigmaB0 env1)
      [P.pred (.var z)]
      (v0W (v0_carry_succ A B (.var z)) (by v0mem) (by v0mem))
      (v0W (v0_carry_succ (binSumBV A B) C (.var z)) (by v0mem) (by v0mem))
      (v0W (v0_carry_succ B C (.var z)) (by v0mem) (by v0mem))
      (v0W (v0_carry_succ A (binSumBV B C) (.var z)) (by v0mem) (by v0mem))
      (v0W hstep (by v0mem) (by v0mem))

/-- Associativity of modular binary addition in `V⁰`: `(A + B) + C = A + (B + C) (mod 2^w)`. -/
def v0_binSum_assoc (A B C : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [] [binEqForm (binSumBV (binSumBV A B) C) (binSumBV A (binSumBV B C)) wTerm] :=
  v0_binEq_intro _ _ wTerm [] [] fun z _ =>
    v0Cut1 _ (v0W (v0_carry_assoc A B C (.var z)) (by v0mem) (by v0mem))
      (v0W (buildV0ExtTT
        (v0EnvOf [A.bitAt (.var z), B.bitAt (.var z), C.bitAt (.var z),
          carryForm A B (.var z), carryForm (binSumBV A B) C (.var z),
          carryForm B C (.var z), carryForm A (binSumBV B C) (.var z)]) 7
        [carrySum2EqS (.atom 3) (.atom 4) (.atom 5) (.atom 6)]
        [.iff (.xorS (.xorS (.xorS (.xorS (.atom 0) (.atom 1)) (.atom 3)) (.atom 2)) (.atom 4))
          (.xorS (.xorS (.atom 0) (.xorS (.xorS (.atom 1) (.atom 2)) (.atom 5))) (.atom 6))] rfl)
        (by v0mem) (by v0mem))

/-- Additive cancellation in `V⁰`: `A + C = B + C (mod 2^w) ⇒ A = B (mod 2^w)`. -/
def v0_binSum_cancel (A B C : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm (binSumBV A C) (binSumBV B C) wTerm] [binEqForm A B wTerm] := by
  let P := (TermPredForm.leConst wTerm).imp
    ((TermPredForm.ofCarry A C).iff (TermPredForm.ofCarry B C))
  have hcEq : ∀ kTerm : NumTerm, V0ExtProof [binEqForm (binSumBV A C) (binSumBV B C) wTerm]
      [P.pred kTerm] := fun kTerm =>
    v0IndPred P [binEqForm (binSumBV A C) (binSumBV B C) wTerm] [] kTerm
      (v0ImpR _ _ (v0CutR (carryForm A C .zero) (v0_carry_zero A C)
        (v0CutR (carryForm B C .zero) (v0_carry_zero B C)
          (v0W (buildV0ExtTT (v0EnvOf [carryForm A C .zero, carryForm B C .zero]) 2
            [] [.atom 0, .atom 1, .iff (.atom 0) (.atom 1)] rfl) (by v0mem) (by v0mem)))))
      (fun z _ =>
        v0ImpR _ _
          (v0Cut1 (.lt (.var z) wTerm) (v0W (v0ArithLeSuccLt z wTerm) (by v0mem) (by v0mem))
            (v0Cut1 (.le (.var z) wTerm) (v0W (v0ArithLeSuccLe z wTerm) (by v0mem) (by v0mem))
              (v0Cut1 ((carryForm A C (.var z)).iff (carryForm B C (.var z)))
                (v0ImpElim (.le (.var z) wTerm) _ (v0W (.ax (P.pred (.var z))) (by v0mem) (by v0mem))
                  (v0W (.ax (.le (.var z) wTerm)) (by v0mem) (by v0mem)))
                (v0Cut1 (((binSumBV A C).bitAt (.var z)).iff ((binSumBV B C).bitAt (.var z)))
                  (v0W (v0_binEq_at (binSumBV A C) (binSumBV B C) wTerm (.var z)) (by v0mem) (by v0mem))
                  (v0Cut1 _ (v0W (v0_carry_succ A C (.var z)) (by v0mem) (by v0mem))
                    (v0Cut1 _ (v0W (v0_carry_succ B C (.var z)) (by v0mem) (by v0mem))
                      (v0W (buildV0ExtTT
                        (v0EnvOf [A.bitAt (.var z), B.bitAt (.var z), C.bitAt (.var z),
                          carryForm A C (.var z), carryForm B C (.var z),
                          carryForm A C (.add (.var z) .one), carryForm B C (.add (.var z) .one)]) 7
                        [.iff (.atom 3) (.atom 4),
                         .iff (.xorS (.xorS (.atom 0) (.atom 2)) (.atom 3))
                           (.xorS (.xorS (.atom 1) (.atom 2)) (.atom 4)),
                         .iff (.atom 5) (.majS (.atom 0) (.atom 2) (.atom 3)),
                         .iff (.atom 6) (.majS (.atom 1) (.atom 2) (.atom 4))]
                        [.iff (.atom 5) (.atom 6)] rfl) (by v0mem) (by v0mem)))))))))
  exact v0_binEq_intro A B wTerm [binEqForm (binSumBV A C) (binSumBV B C) wTerm] [] fun z _ =>
    v0Cut1 (.le (.var z) wTerm) (v0W (v0ArithLtToLe z wTerm) (by v0mem) (by v0mem))
      (v0Cut1 ((carryForm A C (.var z)).iff (carryForm B C (.var z)))
        (v0ImpElim (.le (.var z) wTerm) _ (v0W (hcEq (.var z)) (by v0mem) (by v0mem))
          (v0W (.ax (.le (.var z) wTerm)) (by v0mem) (by v0mem)))
        (v0Cut1 (((binSumBV A C).bitAt (.var z)).iff ((binSumBV B C).bitAt (.var z)))
          (v0W (v0_binEq_at (binSumBV A C) (binSumBV B C) wTerm (.var z)) (by v0mem) (by v0mem))
          (v0W (buildV0ExtTT
            (v0EnvOf [A.bitAt (.var z), B.bitAt (.var z), C.bitAt (.var z),
              carryForm A C (.var z), carryForm B C (.var z)]) 5
            [.iff (.atom 3) (.atom 4),
             .iff (.xorS (.xorS (.atom 0) (.atom 2)) (.atom 3))
               (.xorS (.xorS (.atom 1) (.atom 2)) (.atom 4))]
            [.iff (.atom 0) (.atom 1)] rfl) (by v0mem) (by v0mem))))

/-- **3-to-2 Carry-Save Adder Carry Invariant (`V0ExtProof`):** for `S = X ⊕ Y ⊕ Z` and
`shM = shift1BV (majBV X Y Z)`, the 2-bit carry sums `shM[k] + carry(S, shM, k)` and
`carry(X, Y, k) + carry(X + Y, Z, k)` coincide for every `k`. -/
def v0_carry_csa3to2 (X Y Z : BitVecForm) (kTerm : NumTerm) :
    let S := xorBV (xorBV X Y) Z
    let shM := shift1BV (majBV X Y Z)
    V0ExtProof []
      [.and (((shM.bitAt kTerm).xorForm (carryForm S shM kTerm)).iff
          ((carryForm X Y kTerm).xorForm (carryForm (binSumBV X Y) Z kTerm)))
        ((SigmaB0Form.and (shM.bitAt kTerm) (carryForm S shM kTerm)).iff
          (.and (carryForm X Y kTerm) (carryForm (binSumBV X Y) Z kTerm)))] := by
  let S := xorBV (xorBV X Y) Z
  let M := majBV X Y Z
  let shM := shift1BV M
  let d1 := TermPredForm.ofBit shM
  let d2 := TermPredForm.ofCarry S shM
  let d3 := TermPredForm.ofCarry X Y
  let d4 := TermPredForm.ofCarry (binSumBV X Y) Z
  let P := ((d1.xor d2).iff (d3.xor d4)).and ((d1.and d2).iff (d3.and d4))
  refine v0IndPred P [] [] kTerm ?_ ?_
  · exact v0CutR (d1.pred .zero) (v0_shift1_zero M)
      (v0CutR (d2.pred .zero) (v0_carry_zero S shM)
        (v0CutR (d3.pred .zero) (v0_carry_zero X Y)
          (v0CutR (d4.pred .zero) (v0_carry_zero (binSumBV X Y) Z)
            (v0W (buildV0ExtTT (v0EnvOf [d1.pred .zero, d2.pred .zero, d3.pred .zero, d4.pred .zero]) 4
              [] [.atom 0, .atom 1, .atom 2, .atom 3,
                  carrySum2EqS (.atom 0) (.atom 1) (.atom 2) (.atom 3)] rfl)
              (by v0mem) (by v0mem)))))
  · intro z _
    let m1 := PropSchema.majS (.atom 0) (.atom 1) (.atom 2)
    let m2 := PropSchema.majS (.xorS (.xorS (.atom 0) (.atom 1)) (.atom 2)) (.atom 3) (.atom 4)
    let m3 := PropSchema.majS (.atom 0) (.atom 1) (.atom 5)
    let m4 := PropSchema.majS (.xorS (.xorS (.atom 0) (.atom 1)) (.atom 5)) (.atom 2) (.atom 6)
    let env1 := v0EnvOf [X.bitAt (.var z), Y.bitAt (.var z), Z.bitAt (.var z),
      d1.pred (.var z), d2.pred (.var z), d3.pred (.var z), d4.pred (.var z)]
    have hstep := buildV0ExtTT env1 7
      [carrySum2EqS (.atom 3) (.atom 4) (.atom 5) (.atom 6)] [carrySum2EqS m1 m2 m3 m4] rfl
    exact v0PropIffCong4 (carrySum2EqS (.atom 0) (.atom 1) (.atom 2) (.atom 3))
      (d1.pred (.add (.var z) .one)) (d2.pred (.add (.var z) .one))
      (d3.pred (.add (.var z) .one)) (d4.pred (.add (.var z) .one))
      (m1.toSigmaB0 env1) (m2.toSigmaB0 env1) (m3.toSigmaB0 env1) (m4.toSigmaB0 env1)
      [P.pred (.var z)]
      (v0W (v0_shift1_succ M (.var z)) (by v0mem) (by v0mem))
      (v0W (v0_carry_succ S shM (.var z)) (by v0mem) (by v0mem))
      (v0W (v0_carry_succ X Y (.var z)) (by v0mem) (by v0mem))
      (v0W (v0_carry_succ (binSumBV X Y) Z (.var z)) (by v0mem) (by v0mem))
      (v0W hstep (by v0mem) (by v0mem))

/-- **3-to-2 Carry-Save Adder Law in `V⁰`:**
`(X ⊕ Y ⊕ Z) + ((maj(X, Y, Z)) << 1) = (X + Y) + Z (mod 2^w)`. -/
def v0_binSum_csa3to2 (X Y Z : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof []
      [binEqForm (binSumBV (xorBV (xorBV X Y) Z) (shift1BV (majBV X Y Z)))
        (binSumBV (binSumBV X Y) Z) wTerm] :=
  v0_binEq_intro _ _ wTerm [] [] fun z _ =>
    v0Cut1 _ (v0W (v0_carry_csa3to2 X Y Z (.var z)) (by v0mem) (by v0mem))
      (v0W (buildV0ExtTT
        (v0EnvOf [X.bitAt (.var z), Y.bitAt (.var z), Z.bitAt (.var z),
          (shift1BV (majBV X Y Z)).bitAt (.var z),
          carryForm (xorBV (xorBV X Y) Z) (shift1BV (majBV X Y Z)) (.var z),
          carryForm X Y (.var z), carryForm (binSumBV X Y) Z (.var z)]) 7
        [carrySum2EqS (.atom 3) (.atom 4) (.atom 5) (.atom 6)]
        [.iff (.xorS (.xorS (.xorS (.xorS (.atom 0) (.atom 1)) (.atom 2)) (.atom 3)) (.atom 4))
          (.xorS (.xorS (.xorS (.xorS (.atom 0) (.atom 1)) (.atom 5)) (.atom 2)) (.atom 6))]
        rfl) (by v0mem) (by v0mem))

/-- Reflexivity of `w`-bit unsigned order in `V⁰`: `A ≤ A`. -/
def v0_binLe_refl (A : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [] [binLeForm A A wTerm] :=
  v0IndPred (TermPredForm.ofCarry A (negBV A)).neg [] [] wTerm
    (.negR _ (v0_carry_zero A (negBV A)))
    (fun z _ =>
      v0Cut1 _ (v0W (v0_carry_succ A (negBV A) (.var z)) (by v0mem) (by v0mem))
        (v0W (buildV0ExtTT
          (v0EnvOf [A.bitAt (.var z), carryForm A (negBV A) (.var z),
            carryForm A (negBV A) (.add (.var z) .one)]) 3
          [.neg (.atom 1), .iff (.atom 2) (.majS (.atom 0) (.neg (.atom 0)) (.atom 1))]
          [.neg (.atom 2)] rfl) (by v0mem) (by v0mem)))

/-- Transitivity of `w`-bit unsigned order in `V⁰`: `A ≤ B ∧ B ≤ C ⇒ A ≤ C`. -/
def v0_binLe_trans (A B C : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binLeForm A B wTerm, binLeForm B C wTerm] [binLeForm A C wTerm] := by
  let gAB := TermPredForm.ofCarry A (negBV B)
  let gBC := TermPredForm.ofCarry B (negBV C)
  let gAC := TermPredForm.ofCarry A (negBV C)
  have hind : V0ExtProof [] [(gAC.imp (gAB.or gBC)).pred wTerm] :=
    v0IndPred (gAC.imp (gAB.or gBC)) [] [] wTerm
      (v0CutR (gAC.pred .zero) (v0_carry_zero A (negBV C))
        (v0W (buildV0ExtTT (v0EnvOf [gAC.pred .zero, gAB.pred .zero, gBC.pred .zero]) 3
          [] [.atom 0, .imp (.atom 0) (.or (.atom 1) (.atom 2))] rfl) (by v0mem) (by v0mem)))
      (fun z _ =>
        let env1 := v0EnvOf [A.bitAt (.var z), B.bitAt (.var z), C.bitAt (.var z),
          gAB.pred (.var z), gBC.pred (.var z), gAC.pred (.var z)]
        let mAB := PropSchema.majS (.atom 0) (.neg (.atom 1)) (.atom 3)
        let mBC := PropSchema.majS (.atom 1) (.neg (.atom 2)) (.atom 4)
        let mAC := PropSchema.majS (.atom 0) (.neg (.atom 2)) (.atom 5)
        have hstep := buildV0ExtTT env1 6
          [.imp (.atom 5) (.or (.atom 3) (.atom 4))] [.imp mAC (.or mAB mBC)] rfl
        v0PropIffCong4 (.imp (.atom 2) (.or (.atom 0) (.atom 1)))
          (gAB.pred (.add (.var z) .one)) (gBC.pred (.add (.var z) .one))
          (gAC.pred (.add (.var z) .one)) (.const false)
          (mAB.toSigmaB0 env1) (mBC.toSigmaB0 env1) (mAC.toSigmaB0 env1) (.const false)
          [(gAC.imp (gAB.or gBC)).pred (.var z)]
          (v0W (v0_carry_succ A (negBV B) (.var z)) (by v0mem) (by v0mem))
          (v0W (v0_carry_succ B (negBV C) (.var z)) (by v0mem) (by v0mem))
          (v0W (v0_carry_succ A (negBV C) (.var z)) (by v0mem) (by v0mem))
          (v0W (buildV0ExtTT (v0EnvOf []) 0 [] [.iff (.const false) (.const false)] rfl)
            (by v0mem) (by v0mem))
          (v0W hstep (by v0mem) (by v0mem)))
  exact v0Cut1 _ (v0W hind (by v0mem) (by v0mem))
    (v0W (buildV0ExtTT (v0EnvOf [gAB.pred wTerm, gBC.pred wTerm, gAC.pred wTerm]) 3
      [.neg (.atom 0), .neg (.atom 1), .imp (.atom 2) (.or (.atom 0) (.atom 1))]
      [.neg (.atom 2)] rfl) (by v0mem) (by v0mem))

/-- Three-clause order-carry coupling schema for `A, B, C` and `A + C, B + C`. -/
private def orderAddInvS (cAC cBC gtAB gtSum : PropSchema) : PropSchema :=
  .and (.and (.imp (.and cAC (.neg cBC)) (.and gtAB (.neg gtSum)))
             (.imp (.and (.neg cAC) cBC) (.and (.neg gtAB) gtSum)))
       (.imp (.iff cAC cBC) (.iff gtAB gtSum))

/-- Inductive order-carry invariant coupling `carry(A, C)`, `carry(B, C)`, `A > B`, and
`A + C > B + C` at every bit width `k`. -/
def v0_order_add_invariant (A B C : BitVecForm) (kTerm : NumTerm) :
    let cAC := carryForm A C kTerm
    let cBC := carryForm B C kTerm
    let gAB := carryForm A (negBV B) kTerm
    let gSum := carryForm (binSumBV A C) (negBV (binSumBV B C)) kTerm
    V0ExtProof []
      [.and (.and ((SigmaB0Form.and cAC (.neg cBC)).imp (.and gAB (.neg gSum)))
                  ((SigmaB0Form.and (.neg cAC) cBC).imp (.and (.neg gAB) gSum)))
            ((cAC.iff cBC).imp (gAB.iff gSum))] := by
  let cAC := TermPredForm.ofCarry A C
  let cBC := TermPredForm.ofCarry B C
  let gAB := TermPredForm.ofCarry A (negBV B)
  let gSum := TermPredForm.ofCarry (binSumBV A C) (negBV (binSumBV B C))
  let P := (((cAC.and cBC.neg).imp (gAB.and gSum.neg)).and
            ((cAC.neg.and cBC).imp (gAB.neg.and gSum))).and
           ((cAC.iff cBC).imp (gAB.iff gSum))
  refine v0IndPred P [] [] kTerm ?_ ?_
  · exact v0CutR (cAC.pred .zero) (v0_carry_zero A C)
      (v0CutR (cBC.pred .zero) (v0_carry_zero B C)
        (v0CutR (gAB.pred .zero) (v0_carry_zero A (negBV B))
          (v0CutR (gSum.pred .zero) (v0_carry_zero (binSumBV A C) (negBV (binSumBV B C)))
            (v0W (buildV0ExtTT (v0EnvOf [cAC.pred .zero, cBC.pred .zero, gAB.pred .zero, gSum.pred .zero]) 4
              [] [.atom 0, .atom 1, .atom 2, .atom 3,
                  orderAddInvS (.atom 0) (.atom 1) (.atom 2) (.atom 3)] rfl)
              (by v0mem) (by v0mem)))))
  · intro z _
    let m1 := PropSchema.majS (.atom 0) (.atom 2) (.atom 3)
    let m2 := PropSchema.majS (.atom 1) (.atom 2) (.atom 4)
    let m3 := PropSchema.majS (.atom 0) (.neg (.atom 1)) (.atom 5)
    let m4 := PropSchema.majS (.xorS (.xorS (.atom 0) (.atom 2)) (.atom 3))
      (.neg (.xorS (.xorS (.atom 1) (.atom 2)) (.atom 4))) (.atom 6)
    let env1 := v0EnvOf [A.bitAt (.var z), B.bitAt (.var z), C.bitAt (.var z),
      cAC.pred (.var z), cBC.pred (.var z), gAB.pred (.var z), gSum.pred (.var z)]
    have hstep := buildV0ExtTT env1 7
      [orderAddInvS (.atom 3) (.atom 4) (.atom 5) (.atom 6)] [orderAddInvS m1 m2 m3 m4] rfl
    exact v0PropIffCong4 (orderAddInvS (.atom 0) (.atom 1) (.atom 2) (.atom 3))
      (cAC.pred (.add (.var z) .one)) (cBC.pred (.add (.var z) .one))
      (gAB.pred (.add (.var z) .one)) (gSum.pred (.add (.var z) .one))
      (m1.toSigmaB0 env1) (m2.toSigmaB0 env1) (m3.toSigmaB0 env1) (m4.toSigmaB0 env1)
      [P.pred (.var z)]
      (v0W (v0_carry_succ A C (.var z)) (by v0mem) (by v0mem))
      (v0W (v0_carry_succ B C (.var z)) (by v0mem) (by v0mem))
      (v0W (v0_carry_succ A (negBV B) (.var z)) (by v0mem) (by v0mem))
      (v0W (v0_carry_succ (binSumBV A C) (negBV (binSumBV B C)) (.var z)) (by v0mem) (by v0mem))
      (v0W hstep (by v0mem) (by v0mem))

/-- Order monotonicity under non-overflowing addition in `V⁰`:
`A ≤ B ∧ ¬carry(B, C, w) ⇒ ¬carry(A, C, w) ∧ A + C ≤ B + C`. -/
def v0_binLe_add_mono (A B C : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binLeForm A B wTerm, .neg (carryForm B C wTerm)]
      [.and (.neg (carryForm A C wTerm)) (binLeForm (binSumBV A C) (binSumBV B C) wTerm)] :=
  v0Cut1 _ (v0W (v0_order_add_invariant A B C wTerm) (by v0mem) (by v0mem))
    (v0W (buildV0ExtTT
      (v0EnvOf [carryForm A C wTerm, carryForm B C wTerm,
        carryForm A (negBV B) wTerm, carryForm (binSumBV A C) (negBV (binSumBV B C)) wTerm]) 4
      [.neg (.atom 2), .neg (.atom 1),
       orderAddInvS (.atom 0) (.atom 1) (.atom 2) (.atom 3)]
      [.and (.neg (.atom 0)) (.neg (.atom 3))] rfl) (by v0mem) (by v0mem))

/-- Order cancellation under non-overflowing addition in `V⁰`:
`A + C ≤ B + C ∧ ¬carry(A, C, w) ∧ ¬carry(B, C, w) ⇒ A ≤ B`. -/
def v0_binLe_add_cancel (A B C : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binLeForm (binSumBV A C) (binSumBV B C) wTerm,
      .neg (carryForm A C wTerm), .neg (carryForm B C wTerm)]
      [binLeForm A B wTerm] :=
  v0Cut1 _ (v0W (v0_order_add_invariant A B C wTerm) (by v0mem) (by v0mem))
    (v0W (buildV0ExtTT
      (v0EnvOf [carryForm A C wTerm, carryForm B C wTerm,
        carryForm A (negBV B) wTerm, carryForm (binSumBV A C) (negBV (binSumBV B C)) wTerm]) 4
      [.neg (.atom 3), .neg (.atom 0), .neg (.atom 1),
       orderAddInvS (.atom 0) (.atom 1) (.atom 2) (.atom 3)]
      [.neg (.atom 2)] rfl) (by v0mem) (by v0mem))

/-- **No-Overflow Successor Strictness (`V0ExtProof`):** if `0 < w` and `A + 1` does not overflow
`w` bits (`¬carryForm A oneBV w`), then `A + 1 ≤ A` is refutable. -/
def v0_binLe_succ_self_contra (A : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binLeForm (binSumBV A oneBV) A wTerm,
      .neg (carryForm A oneBV wTerm), .lt .zero wTerm] [] := by
  let c1 := TermPredForm.ofCarry A oneBV
  let gt := TermPredForm.ofCarry (binSumBV A oneBV) (negBV A)
  let P := TermPredForm.ltZero.imp (gt.iff c1.neg)
  have hind : V0ExtProof [] [P.pred wTerm] :=
    v0IndPred P [] [] wTerm
      (v0ImpR _ _ (v0W (v0ArithFalse (.lt .zero .zero) rfl fun _ _ => by
        simp [satArithAtom, NumTerm.evalLen]) (by v0mem) (by v0mem)))
      (fun z _ => by
        have hsp : V0ExtProof [] [.or (.eq (.var z) .zero) (.lt .zero (.var z))] :=
          v0W (.orR₁ (.eq (.var z) .zero) (.lt .zero (.var z))
            (v0SwapR _ _ (.orR₂ (.eq (.var z) .zero) (.lt .zero (.var z)) (v0SwapR _ _
              (V0ExtProof.basicArith (Γ := []) (Δ := [.eq (.var z) .zero, .lt .zero (.var z)])
                (by v0mem) fun ρ L _ => by
                  by_cases hz : ρ z = 0
                  · exact ⟨.eq (.var z) .zero, List.mem_cons_self, by
                      dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true hz⟩
                  · exact ⟨.lt .zero (.var z), List.mem_cons_of_mem _ List.mem_cons_self, by
                      dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩)))))
            (by v0mem) (by v0mem)
        refine v0ImpR _ _ (v0Cut1 _ (v0W hsp (by v0mem) (by v0mem)) (.orL _ _ ?_ ?_))
        · have hc0 : V0ExtProof [.eq (.var z) .zero, c1.pred (.var z)] [] :=
            v0Cut1 (c1.pred .zero) (v0ShapeEqCond [.eq (.var z) .zero] (by v0mem)
              (c1.pred (.var z)) (c1.pred .zero) (c1.pred_shape _ _ _ _ _ (fun _ _ _ _ _ => rfl)
                (fun ρ L hC => by
                  have h1 := of_decide_eq_true (hC _ List.mem_cons_self)
                  dsimp only [satArithAtom, evalSub, NumTerm.evalLen] at h1 ⊢; exact h1))).1
              (v0W (v0_carry_zero A oneBV) (by v0mem) (by v0mem))
          have hgt0 : V0ExtProof [.eq (.var z) .zero, gt.pred (.var z)] [] :=
            v0Cut1 (gt.pred .zero) (v0ShapeEqCond [.eq (.var z) .zero] (by v0mem)
              (gt.pred (.var z)) (gt.pred .zero) (gt.pred_shape _ _ _ _ _ (fun _ _ _ _ _ => rfl)
                (fun ρ L hC => by
                  have h1 := of_decide_eq_true (hC _ List.mem_cons_self)
                  dsimp only [satArithAtom, evalSub, NumTerm.evalLen] at h1 ⊢; exact h1))).1
              (v0W (v0_carry_zero (binSumBV A oneBV) (negBV A)) (by v0mem) (by v0mem))
          exact .cut (c1.pred (.var z))
            (.cut (gt.pred (.var z))
              (v0Cut1 _ (v0W (v0_carry_succ A oneBV (.var z)) (by v0mem) (by v0mem))
                (v0Cut1 _ (v0W (v0_carry_succ (binSumBV A oneBV) (negBV A) (.var z)) (by v0mem) (by v0mem))
                  (v0W (buildV0ExtTT
                    (v0EnvOf [A.bitAt (.var z), oneBV.bitAt (.var z), c1.pred (.var z),
                      gt.pred (.var z), c1.pred (.add (.var z) .one), gt.pred (.add (.var z) .one)]) 6
                    [.atom 1,
                     .iff (.atom 4) (.majS (.atom 0) (.atom 1) (.atom 2)),
                     .iff (.atom 5) (.majS (.xorS (.xorS (.atom 0) (.atom 1)) (.atom 2))
                       (.neg (.atom 0)) (.atom 3))]
                    [.atom 2, .atom 3, .iff (.atom 5) (.neg (.atom 4))] rfl) (by v0mem) (by v0mem))))
              (v0W hgt0 (by v0mem) (by v0mem)))
            (v0W hc0 (by v0mem) (by v0mem))
        · have hOne0 : V0ExtProof [.lt .zero (.var z), oneBV.bitAt (.var z)] [] :=
            .basicArith (by v0mem) fun ρ L ha => by
              have h1 := of_decide_eq_true (ha _ List.mem_cons_self)
              have h2 := of_decide_eq_true (ha _ (List.mem_cons_of_mem _ List.mem_cons_self))
              dsimp only [satArithAtom, NumTerm.evalLen] at h1 h2; omega
          exact v0Cut1 ((gt.pred (.var z)).iff (.neg (c1.pred (.var z))))
            (v0ImpElim (.lt .zero (.var z)) _ (v0W (.ax (P.pred (.var z))) (by v0mem) (by v0mem))
              (v0W (.ax (.lt .zero (.var z))) (by v0mem) (by v0mem)))
            (.cut (oneBV.bitAt (.var z))
              (v0Cut1 _ (v0W (v0_carry_succ A oneBV (.var z)) (by v0mem) (by v0mem))
                (v0Cut1 _ (v0W (v0_carry_succ (binSumBV A oneBV) (negBV A) (.var z)) (by v0mem) (by v0mem))
                  (v0W (buildV0ExtTT
                    (v0EnvOf [A.bitAt (.var z), oneBV.bitAt (.var z), c1.pred (.var z),
                      gt.pred (.var z), c1.pred (.add (.var z) .one), gt.pred (.add (.var z) .one)]) 6
                    [.iff (.atom 3) (.neg (.atom 2)),
                     .iff (.atom 4) (.majS (.atom 0) (.atom 1) (.atom 2)),
                     .iff (.atom 5) (.majS (.xorS (.xorS (.atom 0) (.atom 1)) (.atom 2))
                       (.neg (.atom 0)) (.atom 3))]
                    [.atom 1, .iff (.atom 5) (.neg (.atom 4))] rfl) (by v0mem) (by v0mem))))
              (v0W hOne0 (by v0mem) (by v0mem))))
  exact v0Cut1 ((gt.pred wTerm).iff (.neg (c1.pred wTerm)))
    (v0ImpElim (.lt .zero wTerm) _ (v0W hind (by v0mem) (by v0mem))
      (v0W (.ax (.lt .zero wTerm)) (by v0mem) (by v0mem)))
    (v0W (buildV0ExtTT (v0EnvOf [c1.pred wTerm, gt.pred wTerm]) 2
      [.neg (.atom 1), .neg (.atom 0), .iff (.atom 1) (.neg (.atom 0))] [] rfl)
      (by v0mem) (by v0mem))

end PNP.SecondOrderBoundedArith
