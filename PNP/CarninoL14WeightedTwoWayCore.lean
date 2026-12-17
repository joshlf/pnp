/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import PNP.RS59FiniteAutomataCore

/-!
# Weighted Two-Way Automata Core (Carnino & Lombardy 2014)

Foundational definitions and structural theorems from Sections 1–2 of Vincent Carnino and
Sylvain Lombardy, *"On Determinism and Unambiguity of Weighted Two-way Automata"*, *AFL 2014* /
*EPTCS* 151, pp. 188–200 (`doi:10.4204/EPTCS.151.13`, `arXiv:1405.5602v1`; *IJFCS*
26(8):1127–1146, 2015, `doi:10.1142/S0129054115400158`).

## Main Components

1. **Tape Indexing & Weighted Automata (`WeightedTwoWayAuto`, `WeightedOneWayAuto`):**
   - Models partial weight functions `init`, `final`, and `trans` as `Option K`-valued maps over
     an arbitrary `[Semiring K]`, cleanly decoupling combinatorial supports (`Ī`, `T̄`, `Ē`) from
     zero-weight entries (`DeadZero` `0_K = 1_K`, zero-divisor rings, tropical semirings, and
     non-commutative matrix rings).
   - Reuses `PNP.RS59FiniteAutomataCore.TapeSym` and `Dir` with Carnino–Lombardy's `1`-based
     input addressing (`0` = `⊢`, `1..|w|` = `w₁..w_|w|`, `|w|+1` = `⊣`).
   - Enforces the endmarker safety invariants (`trans _ .leftEnd .L _ = none` and
     `trans _ .rightEnd .R _ = none`) while faithfully supporting the empty word `w = []`
     (`0`-step runs at cell `1 = |[]| + 1` and `⊣ → ⊢ → ⊣` bounces).
2. **Runs, Unmoving Circuits, & `Lemma 1`:**
   - Formalizes `TwoWayRun` and `OneWayRun` with exact left-to-right ordered weight products
     `I(p₀) * (∏ E(t_j)) * T(p_k)`.
   - Repairs the `1 ≤ m < n ≤ k` off-by-one in Definition 2 to `0 ≤ m < n ≤ k` (`IsReduced`),
     proving `Lemma 1` (`exists_reduced_run`) by shortcutting shortest runs and deducing that
     unambiguous two-way automata admit only reduced runs (`IsUnambiguousTwoWay.all_reduced`).
3. **Determinism, Coverings, In-Coverings, & `Proposition 1`:**
   - Formalizes `IsDeterministic` (Definition 9) and proves `IsDeterministic.isUnambiguous`.
   - Formalizes `IsCovering` and `IsInCovering` (Definitions 3–4), proving **Proposition 1**
     (`covering_run_equiv`, `inCovering_run_equiv`): label- and weight-preserving bijections
     between computations.
4. **`δ`-Locality & `Proposition 2`:**
   - Formalizes `IsDeltaLocal` with states having zero outgoing transitions strictly assigned to
     the rightward partition `R_+`, and constructs the canonical `δ`-local in-covering
     (`localInCovering`), proving **Proposition 2** and repairing the `F(φ̃(p))` → `F(φ̃(t))`
     weight-morphism typo.
-/

set_option autoImplicit false

namespace PNP.CarninoL14

open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Tape Symbols, Head Directions, and Reference Semirings -/

/-- Reads the symbol at tape cell `i` on the endmarked tape `⊢ w ⊣` in Carnino–Lombardy's
`1`-based convention: cell `0` holds `⊢`, cells `1 .. w.length` hold `w[0] .. w[w.length - 1]`,
and cells `≥ w.length + 1` hold `⊣`. -/
def tapeAt {α : Type} (w : List α) : ℕ → TapeSym α
  | 0 => .leftEnd
  | i + 1 =>
      match w[i]? with
      | some a => .sym a
      | none => .rightEnd

/-- Cell `0` of any word always holds the left endmarker `⊢`. -/
@[simp] theorem tapeAt_zero {α : Type} (w : List α) :
    tapeAt w 0 = .leftEnd := rfl

/-- Interior cell `i + 1` (`i < w.length`) holds `.sym w[i]`. -/
theorem tapeAt_succ_lt {α : Type} (w : List α) {i : ℕ} (hi : i < w.length) :
    tapeAt w (i + 1) = .sym (w[i]'hi) := by
  simp [tapeAt, List.getElem?_eq_getElem hi]

/-- Cell `w.length + 1` always holds the right endmarker `⊣` (including cell `1` for `w = []`). -/
@[simp] theorem tapeAt_last {α : Type} (w : List α) :
    tapeAt w (w.length + 1) = .rightEnd := by
  simp [tapeAt]

/-- For every valid tape cell `i ≤ w.length + 1`, `tapeAt w i` agrees identically with
`(TwoWayDFA.fullTape w)[i]`. -/
theorem tapeAt_eq_fullTape {α : Type} (w : List α) {i : ℕ} (hi : i ≤ w.length + 1) :
    tapeAt w i =
      (TwoWayDFA.fullTape w)[i]'(by
        rw [TwoWayDFA.fullTape_length]
        exact Nat.lt_succ_of_le hi) := by
  cases i with
  | zero =>
      simp [tapeAt, TwoWayDFA.fullTape, TwoWayDFA.prefixTape]
  | succ j =>
      have hj : j ≤ w.length := Nat.le_of_succ_le_succ hi
      rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · rw [tapeAt_succ_lt w hlt]
        simp [TwoWayDFA.fullTape, TwoWayDFA.prefixTape, hlt]
      · subst heq
        rw [tapeAt_last]
        simp [TwoWayDFA.fullTape, TwoWayDFA.prefixTape]

/-- Head-position step relation `Dir.stepRel i d i'`: moving `.R` increments `i` to `i + 1`, while
moving `.L` requires `0 < i` and decrements `i` to `i' = i - 1`. -/
def stepRel (i : ℕ) (d : Dir) (i' : ℕ) : Prop :=
  match d with
  | .R => i' = i + 1
  | .L => 0 < i ∧ i' + 1 = i

/-- `stepRel` is decidable for all `i, d, i'`. -/
instance instDecidableStepRel (i : ℕ) (d : Dir) (i' : ℕ) : Decidable (stepRel i d i') :=
  match d with
  | .R => inferInstanceAs (Decidable (i' = i + 1))
  | .L => inferInstanceAs (Decidable (0 < i ∧ i' + 1 = i))

/-- Direction `d` is uniquely determined by `(i, i')` whenever `stepRel i d i'` holds. -/
theorem stepRel_dir_unique {i i' : ℕ} {d₁ d₂ : Dir}
    (h1 : stepRel i d₁ i') (h2 : stepRel i d₂ i') : d₁ = d₂ := by
  cases d₁ <;> cases d₂ <;> simp [stepRel] at h1 h2
  · rfl
  · omega
  · omega
  · rfl

/-- Target position `i'` is uniquely determined by `(i, d)` whenever `stepRel i d i'` holds. -/
theorem stepRel_pos_unique {i i₁ i₂ : ℕ} {d : Dir}
    (h1 : stepRel i d i₁) (h2 : stepRel i d i₂) : i₁ = i₂ := by
  cases d <;> simp [stepRel] at h1 h2 <;> omega

/-- Every valid step changes the head position (`i' ≠ i`). -/
theorem stepRel_ne {i i' : ℕ} {d : Dir} (h : stepRel i d i') : i' ≠ i := by
  cases d <;> simp [stepRel] at h <;> omega

/-- The Boolean semiring `𝔹 = ({false, true}, ∨, ∧)` used for unweighted automata and transition
monoids. -/
@[ext]
structure BoolWeight where
  -- Underlying Boolean truth value (`false = 0`, `true = 1`).
  val : Bool
  deriving DecidableEq, Repr

instance : Fintype BoolWeight where
  elems := {⟨false⟩, ⟨true⟩}
  complete x := by cases x with | mk b => cases b <;> simp

instance : Zero BoolWeight := ⟨⟨false⟩⟩
instance : One BoolWeight := ⟨⟨true⟩⟩
instance : Add BoolWeight := ⟨fun a b => ⟨a.val || b.val⟩⟩
instance : Mul BoolWeight := ⟨fun a b => ⟨a.val && b.val⟩⟩

instance : CommSemiring BoolWeight where
  zero := ⟨false⟩
  one := ⟨true⟩
  add a b := ⟨a.val || b.val⟩
  mul a b := ⟨a.val && b.val⟩
  nsmul := nsmulRec
  npow := npowRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  add_assoc a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
      cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a with | mk a => cases a <;> rfl
  add_zero a := by cases a with | mk a => cases a <;> rfl
  add_comm a b := by
    cases a with | mk a => cases b with | mk b =>
      cases a <;> cases b <;> rfl
  mul_assoc a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
      cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a with | mk a => cases a <;> rfl
  mul_zero a := by cases a with | mk a => cases a <;> rfl
  one_mul a := by cases a with | mk a => cases a <;> rfl
  mul_one a := by cases a with | mk a => cases a <;> rfl
  left_distrib a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
      cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
      cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by
    cases a with | mk a => cases b with | mk b =>
      cases a <;> cases b <;> rfl

/-- The natural tropical min-plus semiring `ℕ ∪ {∞}` (`0_K = ∞`, `1_K = 0`, `⊕ = min`, `⊗ = +`). -/
inductive TropicalNat where
  -- Additive identity / multiplicative annihilator `∞`.
  | inf
  -- Finite weight `n : ℕ`.
  | fin (n : ℕ)
  deriving DecidableEq, Repr

namespace TropicalNat

/-- Tropical addition `min`. -/
def tadd : TropicalNat → TropicalNat → TropicalNat
  | inf, y => y
  | x, inf => x
  | fin a, fin b => fin (min a b)

/-- Tropical multiplication `+`. -/
def tmul : TropicalNat → TropicalNat → TropicalNat
  | inf, _ => inf
  | _, inf => inf
  | fin a, fin b => fin (a + b)

end TropicalNat

instance : Zero TropicalNat := ⟨.inf⟩
instance : One TropicalNat := ⟨.fin 0⟩
instance : Add TropicalNat := ⟨TropicalNat.tadd⟩
instance : Mul TropicalNat := ⟨TropicalNat.tmul⟩

private theorem tropicalNat_add_eq (a b : TropicalNat) : a + b = TropicalNat.tadd a b := rfl
private theorem tropicalNat_mul_eq (a b : TropicalNat) : a * b = TropicalNat.tmul a b := rfl
private theorem tropicalNat_one_eq : (1 : TropicalNat) = .fin 0 := rfl

instance : CommSemiring TropicalNat where
  zero := .inf
  one := .fin 0
  add := TropicalNat.tadd
  mul := TropicalNat.tmul
  nsmul := nsmulRec
  npow := npowRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  add_assoc a b c := by
    simp only [tropicalNat_add_eq]
    cases a <;> cases b <;> cases c <;>
      first | rfl | (simp only [TropicalNat.tadd]; congr 1; omega)
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by
    simp only [tropicalNat_add_eq]
    cases a <;> cases b <;>
      first | rfl | (simp only [TropicalNat.tadd]; congr 1; omega)
  mul_assoc a b c := by
    simp only [tropicalNat_mul_eq]
    cases a <;> cases b <;> cases c <;>
      first | rfl | (simp only [TropicalNat.tmul]; congr 1; omega)
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  one_mul a := by
    rw [tropicalNat_mul_eq, tropicalNat_one_eq]
    cases a <;> simp [TropicalNat.tmul]
  mul_one a := by
    rw [tropicalNat_mul_eq, tropicalNat_one_eq]
    cases a <;> simp [TropicalNat.tmul]
  left_distrib a b c := by
    simp only [tropicalNat_add_eq, tropicalNat_mul_eq]
    cases a with
    | inf => cases b <;> cases c <;> rfl
    | fin x =>
        cases b with
        | inf => cases c <;> rfl
        | fin y =>
            cases c with
            | inf => rfl
            | fin z => simp only [TropicalNat.tadd, TropicalNat.tmul]; congr 1; omega
  right_distrib a b c := by
    simp only [tropicalNat_add_eq, tropicalNat_mul_eq]
    cases c with
    | inf => cases a <;> cases b <;> rfl
    | fin z =>
        cases a with
        | inf => cases b <;> rfl
        | fin x =>
            cases b with
            | inf => rfl
            | fin y => simp only [TropicalNat.tadd, TropicalNat.tmul]; congr 1; omega
  mul_comm a b := by
    simp only [tropicalNat_mul_eq]
    cases a <;> cases b <;>
      first | rfl | (simp only [TropicalNat.tmul]; congr 1; omega)

/-- The trivial one-element semiring where `0_K = 1_K`, testing support-vs-value separation. -/
@[ext]
structure DeadZero where
  -- Unique unit carrier.
  unit : Unit
  deriving DecidableEq, Repr

instance : Zero DeadZero := ⟨⟨()⟩⟩
instance : One DeadZero := ⟨⟨()⟩⟩
instance : Add DeadZero := ⟨fun _ _ => ⟨()⟩⟩
instance : Mul DeadZero := ⟨fun _ _ => ⟨()⟩⟩

instance : CommSemiring DeadZero where
  zero := ⟨()⟩
  one := ⟨()⟩
  add _ _ := ⟨()⟩
  mul _ _ := ⟨()⟩
  nsmul := nsmulRec
  npow := npowRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_comm _ _ := rfl
  mul_assoc _ _ _ := rfl
  zero_mul _ := rfl
  mul_zero _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  left_distrib _ _ _ := rfl
  right_distrib _ _ _ := rfl
  mul_comm _ _ := rfl

/-- Non-commutative `2 × 2` integer matrices `Mat₂(ℤ)` used to stress-test `Theorem 1` order
preservation and semiring non-commutativity without importing `Mathlib.Data.Matrix`. -/
@[ext]
structure Mat2Z where
  -- Row-0 col-0 entry.
  a00 : ℤ
  -- Row-0 col-1 entry.
  a01 : ℤ
  -- Row-1 col-0 entry.
  a10 : ℤ
  -- Row-1 col-1 entry.
  a11 : ℤ
  deriving DecidableEq, Repr

instance : Zero Mat2Z := ⟨⟨0, 0, 0, 0⟩⟩
instance : One Mat2Z := ⟨⟨1, 0, 0, 1⟩⟩
instance : Add Mat2Z := ⟨fun x y => ⟨x.a00 + y.a00, x.a01 + y.a01, x.a10 + y.a10, x.a11 + y.a11⟩⟩
instance : Mul Mat2Z := ⟨fun x y =>
  ⟨x.a00 * y.a00 + x.a01 * y.a10, x.a00 * y.a01 + x.a01 * y.a11,
   x.a10 * y.a00 + x.a11 * y.a10, x.a10 * y.a01 + x.a11 * y.a11⟩⟩

private theorem int_add4 (a b c d : ℤ) : (a + b) + (c + d) = (a + c) + (b + d) := by
  omega

private theorem mat2Z_zero_eq : (0 : Mat2Z) = ⟨0, 0, 0, 0⟩ := rfl
private theorem mat2Z_one_eq : (1 : Mat2Z) = ⟨1, 0, 0, 1⟩ := rfl
private theorem mat2Z_add_eq (x y : Mat2Z) :
    x + y = ⟨x.a00 + y.a00, x.a01 + y.a01, x.a10 + y.a10, x.a11 + y.a11⟩ := rfl
private theorem mat2Z_mul_eq (x y : Mat2Z) :
    x * y = ⟨x.a00 * y.a00 + x.a01 * y.a10, x.a00 * y.a01 + x.a01 * y.a11,
      x.a10 * y.a00 + x.a11 * y.a10, x.a10 * y.a01 + x.a11 * y.a11⟩ := rfl

instance : Semiring Mat2Z where
  zero := ⟨0, 0, 0, 0⟩
  one := ⟨1, 0, 0, 1⟩
  add x y := ⟨x.a00 + y.a00, x.a01 + y.a01, x.a10 + y.a10, x.a11 + y.a11⟩
  mul x y :=
    ⟨x.a00 * y.a00 + x.a01 * y.a10, x.a00 * y.a01 + x.a01 * y.a11,
     x.a10 * y.a00 + x.a11 * y.a10, x.a10 * y.a01 + x.a11 * y.a11⟩
  nsmul := nsmulRec
  npow := npowRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  add_assoc a b c := by
    cases a; cases b; cases c
    ext <;> exact Int.add_assoc _ _ _
  zero_add a := by
    cases a
    ext <;> exact Int.zero_add _
  add_zero a := by
    cases a
    ext <;> exact Int.add_zero _
  add_comm a b := by
    cases a; cases b
    ext <;> exact Int.add_comm _ _
  mul_assoc a b c := by
    cases a; cases b; cases c
    simp only [mat2Z_mul_eq]
    ext <;> (simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; apply int_add4)
  zero_mul a := by
    cases a
    rw [mat2Z_mul_eq, mat2Z_zero_eq]
    ext <;> simp
  mul_zero a := by
    cases a
    rw [mat2Z_mul_eq, mat2Z_zero_eq]
    ext <;> simp
  one_mul a := by
    cases a
    rw [mat2Z_mul_eq, mat2Z_one_eq]
    ext <;> simp
  mul_one a := by
    cases a
    rw [mat2Z_mul_eq, mat2Z_one_eq]
    ext <;> simp
  left_distrib a b c := by
    cases a; cases b; cases c
    simp only [mat2Z_mul_eq, mat2Z_add_eq]
    ext <;> (simp only [Int.mul_add, Int.add_assoc]; omega)
  right_distrib a b c := by
    cases a; cases b; cases c
    simp only [mat2Z_mul_eq, mat2Z_add_eq]
    ext <;> (simp only [Int.add_mul, Int.add_assoc]; omega)

/-- Modular arithmetic semiring `ℤ / (m + 1)ℤ` for small zero-divisor witnesses (`ZMod 4`,
`ZMod 6`). -/
@[ext]
structure ModSemiring (m : ℕ) where
  -- Residue representative in `Fin (m + 1)`.
  val : Fin (m + 1)
  deriving DecidableEq, Repr

instance (m : ℕ) : Fintype (ModSemiring m) where
  elems := Finset.univ.map ⟨ModSemiring.mk, fun _ _ h => by cases h; rfl⟩
  complete x := by cases x; exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩

instance (m : ℕ) : Zero (ModSemiring m) := ⟨⟨0⟩⟩
instance (m : ℕ) : One (ModSemiring m) := ⟨⟨⟨1 % (m + 1), Nat.mod_lt 1 (Nat.succ_pos m)⟩⟩⟩
instance (m : ℕ) : Add (ModSemiring m) :=
  ⟨fun a b => ⟨⟨(a.val.val + b.val.val) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩⟩⟩
instance (m : ℕ) : Mul (ModSemiring m) :=
  ⟨fun a b => ⟨⟨(a.val.val * b.val.val) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩⟩⟩

private theorem modSemiring_add_eq (m : ℕ) (a b : ModSemiring m) :
    a + b = ⟨⟨(a.val.val + b.val.val) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩⟩ := rfl
private theorem modSemiring_mul_eq (m : ℕ) (a b : ModSemiring m) :
    a * b = ⟨⟨(a.val.val * b.val.val) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩⟩ := rfl
private theorem modSemiring_zero_eq (m : ℕ) : (0 : ModSemiring m) = ⟨0⟩ := rfl
private theorem modSemiring_one_eq (m : ℕ) :
    (1 : ModSemiring m) = ⟨⟨1 % (m + 1), Nat.mod_lt 1 (Nat.succ_pos m)⟩⟩ := rfl

instance (m : ℕ) : CommSemiring (ModSemiring m) where
  zero := ⟨0⟩
  one := ⟨⟨1 % (m + 1), Nat.mod_lt 1 (Nat.succ_pos m)⟩⟩
  add a b := ⟨⟨(a.val.val + b.val.val) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩⟩
  mul a b := ⟨⟨(a.val.val * b.val.val) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩⟩
  nsmul := nsmulRec
  npow := npowRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  add_assoc a b c := by
    simp only [modSemiring_add_eq]
    ext; dsimp
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add a := by
    rw [modSemiring_add_eq, modSemiring_zero_eq]
    ext; simp [Nat.mod_eq_of_lt a.val.isLt]
  add_zero a := by
    rw [modSemiring_add_eq, modSemiring_zero_eq]
    ext; simp [Nat.mod_eq_of_lt a.val.isLt]
  add_comm a b := by
    simp only [modSemiring_add_eq]
    ext; dsimp; rw [Nat.add_comm]
  mul_assoc a b c := by
    simp only [modSemiring_mul_eq]
    ext; dsimp
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  zero_mul a := by
    rw [modSemiring_mul_eq, modSemiring_zero_eq]
    ext; simp
  mul_zero a := by
    rw [modSemiring_mul_eq, modSemiring_zero_eq]
    ext; simp
  one_mul a := by
    rw [modSemiring_mul_eq, modSemiring_one_eq]
    ext; dsimp
    rw [Nat.mod_mul_mod, Nat.one_mul]; exact Nat.mod_eq_of_lt a.val.isLt
  mul_one a := by
    rw [modSemiring_mul_eq, modSemiring_one_eq]
    ext; dsimp
    rw [Nat.mul_mod_mod, Nat.mul_one]; exact Nat.mod_eq_of_lt a.val.isLt
  left_distrib a b c := by
    simp only [modSemiring_mul_eq, modSemiring_add_eq]
    ext; dsimp
    calc a.val.val * ((b.val.val + c.val.val) % (m + 1)) % (m + 1)
      _ = (a.val.val * (b.val.val + c.val.val)) % (m + 1) := Nat.mul_mod_mod _ _ _
      _ = (a.val.val * b.val.val + a.val.val * c.val.val) % (m + 1) := by rw [Nat.mul_add]
      _ = (a.val.val * b.val.val % (m + 1) + a.val.val * c.val.val % (m + 1)) % (m + 1) :=
          Nat.add_mod _ _ _
  right_distrib a b c := by
    simp only [modSemiring_mul_eq, modSemiring_add_eq]
    ext; dsimp
    calc (a.val.val + b.val.val) % (m + 1) * c.val.val % (m + 1)
      _ = ((a.val.val + b.val.val) * c.val.val) % (m + 1) := Nat.mod_mul_mod _ _ _
      _ = (a.val.val * c.val.val + b.val.val * c.val.val) % (m + 1) := by rw [Nat.add_mul]
      _ = (a.val.val * c.val.val % (m + 1) + b.val.val * c.val.val % (m + 1)) % (m + 1) :=
          Nat.add_mod _ _ _
  mul_comm a b := by
    simp only [modSemiring_mul_eq]
    ext; dsimp; rw [Nat.mul_comm]

/-! ## Section 2: Weighted Two-Way and One-Way Automata -/

/-- A weighted two-way `K`-automaton `A = (Q, α, E, I, T)` over an arbitrary semiring `K`
(Section 2.1). Partial functions `init`, `final`, and `trans` return `Option K` so combinatorial
supports (`some _`) remain independent of zero weights in `K`. Endmarker rules forbid moving left
from `⊢` or right from `⊣`. -/
structure WeightedTwoWayAuto (K Q α : Type) where
  -- Partial initial-weight function `I : Q → Option K`.
  init : Q → Option K
  -- Partial final-weight function `T : Q → Option K`.
  final : Q → Option K
  -- Partial transition-weight function `E : Q → TapeSym α → Dir → Q → Option K`.
  trans : Q → TapeSym α → Dir → Q → Option K
  -- No transition moves left off the left endmarker `⊢`.
  endmark_left_wf : ∀ p q, trans p .leftEnd .L q = none
  -- No transition moves right off the right endmarker `⊣`.
  endmark_right_wf : ∀ p q, trans p .rightEnd .R q = none

namespace WeightedTwoWayAuto

variable {K Q α : Type}

/-- Membership in the initial-state support `Ī`. -/
def IsInit (A : WeightedTwoWayAuto K Q α) (p : Q) : Prop :=
  (A.init p).isSome = true

/-- Membership in the final-state support `T̄`. -/
def IsFinal (A : WeightedTwoWayAuto K Q α) (p : Q) : Prop :=
  (A.final p).isSome = true

/-- Membership in the transition support `Ē`. -/
def HasTrans (A : WeightedTwoWayAuto K Q α) (p : Q) (s : TapeSym α) (d : Dir) (q : Q) : Prop :=
  (A.trans p s d q).isSome = true

/-- Decidability of `IsInit`. -/
instance instDecidableIsInit (A : WeightedTwoWayAuto K Q α) (p : Q) : Decidable (A.IsInit p) :=
  inferInstanceAs (Decidable ((A.init p).isSome = true))

/-- Decidability of `IsFinal`. -/
instance instDecidableIsFinal (A : WeightedTwoWayAuto K Q α) (p : Q) : Decidable (A.IsFinal p) :=
  inferInstanceAs (Decidable ((A.final p).isSome = true))

/-- Decidability of `HasTrans`. -/
instance instDecidableHasTrans (A : WeightedTwoWayAuto K Q α)
    (p : Q) (s : TapeSym α) (d : Dir) (q : Q) : Decidable (A.HasTrans p s d q) :=
  inferInstanceAs (Decidable ((A.trans p s d q).isSome = true))

/-- No transition in `Ē` moves left on `⊢`. -/
theorem not_hasTrans_leftEnd_L (A : WeightedTwoWayAuto K Q α) (p q : Q) :
    ¬ A.HasTrans p .leftEnd .L q := by
  simp [HasTrans, A.endmark_left_wf]

/-- No transition in `Ē` moves right on `⊣`. -/
theorem not_hasTrans_rightEnd_R (A : WeightedTwoWayAuto K Q α) (p q : Q) :
    ¬ A.HasTrans p .rightEnd .R q := by
  simp [HasTrans, A.endmark_right_wf]

end WeightedTwoWayAuto

/-- A weighted one-way `K`-automaton `B = (Q, α, E, I, T)` over an arbitrary semiring `K`. -/
structure WeightedOneWayAuto (K Q α : Type) where
  -- Partial initial-weight function `I : Q → Option K`.
  init : Q → Option K
  -- Partial final-weight function `T : Q → Option K`.
  final : Q → Option K
  -- Partial transition-weight function `E : Q → α → Q → Option K`.
  trans : Q → α → Q → Option K

namespace WeightedOneWayAuto

variable {K Q α : Type}

/-- Membership in the initial-state support `Ī`. -/
def IsInit (B : WeightedOneWayAuto K Q α) (p : Q) : Prop :=
  (B.init p).isSome = true

/-- Membership in the final-state support `T̄`. -/
def IsFinal (B : WeightedOneWayAuto K Q α) (p : Q) : Prop :=
  (B.final p).isSome = true

/-- Membership in the transition support `Ē`. -/
def HasTrans (B : WeightedOneWayAuto K Q α) (p : Q) (a : α) (q : Q) : Prop :=
  (B.trans p a q).isSome = true

/-- Decidability of `IsInit`. -/
instance instDecidableIsInit (B : WeightedOneWayAuto K Q α) (p : Q) : Decidable (B.IsInit p) :=
  inferInstanceAs (Decidable ((B.init p).isSome = true))

/-- Decidability of `IsFinal`. -/
instance instDecidableIsFinal (B : WeightedOneWayAuto K Q α) (p : Q) : Decidable (B.IsFinal p) :=
  inferInstanceAs (Decidable ((B.final p).isSome = true))

/-- Decidability of `HasTrans`. -/
instance instDecidableHasTrans (B : WeightedOneWayAuto K Q α) (p : Q) (a : α) (q : Q) :
    Decidable (B.HasTrans p a q) :=
  inferInstanceAs (Decidable ((B.trans p a q).isSome = true))

end WeightedOneWayAuto

/-! ## Section 3: Two-Way Runs, Weights, Unmoving Circuits, and Lemma 1 -/

/-- A valid computation (run) of `A` on word `w` (Definition 1): a nonempty sequence of
configurations `((p₀, i₀), ..., (p_k, i_k))` with `i₀ = 1`, `p₀ ∈ Ī`, `i_k = |w| + 1`,
`p_k ∈ T̄`, and valid `±1` transitions at every step. -/
@[ext]
structure TwoWayRun {K Q α : Type} (A : WeightedTwoWayAuto K Q α) (w : List α) where
  -- Sequence of configurations `(state, tapePos)`.
  configs : List (Q × ℕ)
  -- Nonemptiness of the configuration list (`k ≥ 0`).
  nonempty : configs ≠ []
  -- Initial head position is `1` (`w₁`, or `⊣` when `w = []`).
  head_pos : (configs.head nonempty).2 = 1
  -- Final head position is `w.length + 1` (`⊣`).
  last_pos : (configs.getLast nonempty).2 = w.length + 1
  -- Initial state lies in `Ī`.
  head_init : A.IsInit (configs.head nonempty).1
  -- Final state lies in `T̄`.
  last_final : A.IsFinal (configs.getLast nonempty).1
  -- Every adjacent pair `(configs[j], configs[j + 1])` corresponds to a valid step in `Ē`.
  valid_steps : ∀ j (hj : j + 1 < configs.length),
    ∃ d : Dir, stepRel (configs[j]'(Nat.lt_of_succ_lt hj)).2 d configs[j + 1].2 ∧
      A.HasTrans (configs[j]'(Nat.lt_of_succ_lt hj)).1
        (tapeAt w (configs[j]'(Nat.lt_of_succ_lt hj)).2) d configs[j + 1].1

namespace TwoWayRun

variable {K Q α : Type} {A : WeightedTwoWayAuto K Q α} {w : List α}

/-- Every configuration in a valid `TwoWayRun` satisfies `pos ≤ w.length + 1`. -/
theorem pos_le_at (ρ : TwoWayRun A w) :
    ∀ j (hj : j < ρ.configs.length), (ρ.configs[j]'hj).2 ≤ w.length + 1 := by
  intro j hj
  induction j with
  | zero =>
      have h0 := ρ.head_pos
      rw [List.head_eq_getElem] at h0
      rw [h0]
      exact Nat.le_add_left 1 w.length
  | succ m ih =>
      have hm : m < ρ.configs.length := Nat.lt_of_succ_lt hj
      have hle := ih hm
      obtain ⟨d, hrel, htr⟩ := ρ.valid_steps m hj
      cases d with
      | L =>
          simp [stepRel] at hrel
          omega
      | R =>
          simp [stepRel] at hrel
          rcases Nat.lt_or_eq_of_le hle with hlt | heq
          · omega
          · exfalso
            rw [heq, tapeAt_last] at htr
            exact A.not_hasTrans_rightEnd_R _ _ htr

/-- Every configuration `(p, i)` appearing in `ρ.configs` satisfies `i ≤ w.length + 1`. -/
theorem mem_pos_le (ρ : TwoWayRun A w) {p : Q} {i : ℕ} (hmem : (p, i) ∈ ρ.configs) :
    i ≤ w.length + 1 := by
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
  have := ρ.pos_le_at j hj
  rw [hget] at this
  exact this

/-- Single-step weight between two adjacent configurations `(p, i)` and `(q, i')` on `w`. -/
def stepWeight [Semiring K] (A : WeightedTwoWayAuto K Q α) (w : List α) (c₁ c₂ : Q × ℕ) : K :=
  if c₂.2 = c₁.2 + 1 then
    (A.trans c₁.1 (tapeAt w c₁.2) .R c₂.1).getD 0
  else
    (A.trans c₁.1 (tapeAt w c₁.2) .L c₂.1).getD 0

/-- Product of transition weights along a list of configurations in left-to-right order. -/
def chainProd [Semiring K] (A : WeightedTwoWayAuto K Q α) (w : List α) : List (Q × ℕ) → K
  | [] => 1
  | [_] => 1
  | c₁ :: c₂ :: cs => stepWeight A w c₁ c₂ * chainProd A w (c₂ :: cs)

/-- `chainProd` decomposes multiplicatively across a split `xs ++ [m] ++ ys`. -/
theorem chainProd_append_mid [Semiring K] (A : WeightedTwoWayAuto K Q α) (w : List α)
    (xs : List (Q × ℕ)) (m : Q × ℕ) (ys : List (Q × ℕ)) :
    chainProd A w (xs ++ m :: ys) = chainProd A w (xs ++ [m]) * chainProd A w (m :: ys) := by
  induction xs with
  | nil =>
      simp [chainProd]
  | cons x xs ih =>
      cases xs with
      | nil =>
          simp [chainProd]
      | cons x₂ xs' =>
          have ih' := ih
          simp only [List.cons_append] at ih' ⊢
          change stepWeight A w x x₂ * chainProd A w (x₂ :: (xs' ++ m :: ys)) =
            (stepWeight A w x x₂ * chainProd A w (x₂ :: (xs' ++ [m]))) * chainProd A w (m :: ys)
          rw [ih', mul_assoc]

/-- Exact weight `|ρ| = I(p₀) ⊗ (∏ E(t_j)) ⊗ T(p_k)` of a two-way run (Definition 1). -/
def weight [Semiring K] (ρ : TwoWayRun A w) : K :=
  (A.init (ρ.configs.head ρ.nonempty).1).getD 0 *
    chainProd A w ρ.configs *
    (A.final (ρ.configs.getLast ρ.nonempty).1).getD 0

/-- A run `ρ` is reduced (repaired Definition 2, covering `0 ≤ m < n ≤ k`) iff its
configuration sequence has no repeated configuration `(p_m, i_m) = (p_n, i_n)`. -/
def IsReduced (ρ : TwoWayRun A w) : Prop :=
  ρ.configs.Nodup

/-- `IsReduced ρ` is equivalent to the repaired index inequality `∀ 0 ≤ m < n ≤ k,
configs[m] ≠ configs[n]` (fixing the paper's `1 ≤ m < n ≤ k` off-by-one). -/
theorem isReduced_iff_no_circuit (ρ : TwoWayRun A w) :
    ρ.IsReduced ↔
      ∀ (m n : ℕ) (hm : m < n) (hn : n < ρ.configs.length),
        ρ.configs[m]'(Nat.lt_trans hm hn) ≠ ρ.configs[n]'hn := by
  unfold IsReduced
  rw [List.nodup_iff_getElem?_ne_getElem?]
  constructor
  · intro h m n hm hn heq
    have h1 := h m n hm hn
    simp only [List.getElem?_eq_getElem (Nat.lt_trans hm hn),
      List.getElem?_eq_getElem hn, ne_eq, Option.some.injEq] at h1
    exact h1 heq
  · intro h m n hm hn
    simp only [List.getElem?_eq_getElem (Nat.lt_trans hm hn),
      List.getElem?_eq_getElem hn, ne_eq, Option.some.injEq]
    exact h m n hm hn

/-- Shortcuts an unmoving circuit `ρ.configs[m] = ρ.configs[n]` (`0 ≤ m < n < ρ.configs.length`),
yielding a strictly shorter valid run on the same word `w`. -/
def shortcut (ρ : TwoWayRun A w) {m n : ℕ} (hm : m < n) (hn : n < ρ.configs.length)
    (heq : ρ.configs[m]'(Nat.lt_trans hm hn) = ρ.configs[n]'hn) : TwoWayRun A w where
  configs := ρ.configs.take m ++ ρ.configs.drop n
  nonempty := by
    intro h
    have he : (ρ.configs.take m ++ ρ.configs.drop n).length = 0 := by rw [h]; rfl
    rw [List.length_append, List.length_drop] at he
    omega
  head_pos := by
    cases m with
    | zero =>
        simp only [List.take_zero, List.nil_append]
        have hd_ne : ρ.configs.drop n ≠ [] := by
          rw [ne_eq, List.drop_eq_nil_iff]
          omega
        have hhd : (ρ.configs.drop n).head hd_ne = ρ.configs[n]'hn := by
          simp [List.head_eq_getElem, List.getElem_drop]
        rw [hhd, ← heq]
        simpa [List.head_eq_getElem] using ρ.head_pos
    | succ m' =>
        have htm : ρ.configs.take (m' + 1) ≠ [] := by
          intro h0
          have := congrArg List.length h0
          simp only [List.length_take, List.length_nil] at this
          omega
        rw [List.head_append_of_ne_nil htm, List.head_take]
        exact ρ.head_pos
  last_pos := by
    have hd_ne : ρ.configs.drop n ≠ [] := by
      rw [ne_eq, List.drop_eq_nil_iff]
      omega
    have hgl : (ρ.configs.drop n).getLast hd_ne = ρ.configs.getLast ρ.nonempty := by
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_drop]
      congr 1
      simp only [List.length_drop]
      omega
    rw [List.getLast_append_of_ne_nil _ hd_ne, hgl]
    exact ρ.last_pos
  head_init := by
    cases m with
    | zero =>
        simp only [List.take_zero, List.nil_append]
        have hd_ne : ρ.configs.drop n ≠ [] := by
          rw [ne_eq, List.drop_eq_nil_iff]
          omega
        have hhd : (ρ.configs.drop n).head hd_ne = ρ.configs[n]'hn := by
          simp [List.head_eq_getElem, List.getElem_drop]
        rw [hhd, ← heq]
        simpa [List.head_eq_getElem] using ρ.head_init
    | succ m' =>
        have htm : ρ.configs.take (m' + 1) ≠ [] := by
          intro h0
          have := congrArg List.length h0
          simp only [List.length_take, List.length_nil] at this
          omega
        rw [List.head_append_of_ne_nil htm, List.head_take]
        exact ρ.head_init
  last_final := by
    have hd_ne : ρ.configs.drop n ≠ [] := by
      rw [ne_eq, List.drop_eq_nil_iff]
      omega
    have hgl : (ρ.configs.drop n).getLast hd_ne = ρ.configs.getLast ρ.nonempty := by
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_drop]
      congr 1
      simp only [List.length_drop]
      omega
    rw [List.getLast_append_of_ne_nil _ hd_ne, hgl]
    exact ρ.last_final
  valid_steps := by
    intro j hj
    have hlt_take : (ρ.configs.take m).length = m :=
      List.length_take_of_le (Nat.le_of_lt (Nat.lt_trans hm hn))
    rw [List.length_append, hlt_take, List.length_drop] at hj
    by_cases hj1 : j + 1 < m
    · have hj0 : j < m := Nat.lt_trans (Nat.lt_succ_self j) hj1
      have hL1 : (ρ.configs.take m ++ ρ.configs.drop n)[j] = ρ.configs[j] := by
        rw [List.getElem_append_left (by rw [hlt_take]; exact hj0), List.getElem_take]
      have hL2 : (ρ.configs.take m ++ ρ.configs.drop n)[j + 1] = ρ.configs[j + 1] := by
        rw [List.getElem_append_left (by rw [hlt_take]; exact hj1), List.getElem_take]
      rw [hL1, hL2]
      exact ρ.valid_steps j (Nat.lt_trans hj1 (Nat.lt_trans hm hn))
    · by_cases hj_eq : j + 1 = m
      · have hj_lt_m : j < m := by omega
        have hL1 : (ρ.configs.take m ++ ρ.configs.drop n)[j] = ρ.configs[j] := by
          rw [List.getElem_append_left (by rw [hlt_take]; exact hj_lt_m), List.getElem_take]
        have hL2 : (ρ.configs.take m ++ ρ.configs.drop n)[j + 1] = ρ.configs[n]'hn := by
          rw [List.getElem_append_right (by rw [hlt_take]; omega)]
          simp only [hlt_take, hj_eq, Nat.sub_self, List.getElem_drop, Nat.add_zero]
        have hm_eq : ρ.configs[m]'(Nat.lt_trans hm hn) = ρ.configs[j + 1]'(by omega) := by
          congr 1; exact hj_eq.symm
        rw [hL1, hL2, ← heq, hm_eq]
        exact ρ.valid_steps j (by omega)
      · have hj_ge : m ≤ j := by omega
        have hL1 : (ρ.configs.take m ++ ρ.configs.drop n)[j] = ρ.configs[n + (j - m)] := by
          rw [List.getElem_append_right (by rw [hlt_take]; exact hj_ge)]
          simp only [hlt_take, List.getElem_drop]
        have hL2 : (ρ.configs.take m ++ ρ.configs.drop n)[j + 1] =
            ρ.configs[n + (j - m) + 1] := by
          rw [List.getElem_append_right (by rw [hlt_take]; omega)]
          simp only [hlt_take, List.getElem_drop]
          congr 1; omega
        rw [hL1, hL2]
        exact ρ.valid_steps (n + (j - m)) (by omega)

/-- Shortcutting strictly decreases the configuration list length. -/
theorem shortcut_length_lt (ρ : TwoWayRun A w) {m n : ℕ} (hm : m < n) (hn : n < ρ.configs.length)
    (heq : ρ.configs[m]'(Nat.lt_trans hm hn) = ρ.configs[n]'hn) :
    (ρ.shortcut hm hn heq).configs.length < ρ.configs.length := by
  simp only [shortcut, List.length_append, List.length_take, List.length_drop]
  have hle : m ≤ ρ.configs.length := Nat.le_of_lt (Nat.lt_trans hm hn)
  rw [Nat.min_eq_left hle]
  omega

/-- Auxiliary strong-induction step for **Lemma 1** on length bound `len`. -/
private theorem lemma1_aux (len : ℕ) :
    ∀ (ρ : TwoWayRun A w), ρ.configs.length ≤ len →
      ∃ ρ' : TwoWayRun A w, ρ'.IsReduced ∧ ρ'.configs.length ≤ ρ.configs.length := by
  induction len with
  | zero =>
      intro ρ hlen
      exfalso
      have hne := ρ.nonempty
      cases hcs : ρ.configs with
      | nil => exact hne hcs
      | cons _ _ => rw [hcs] at hlen; simp at hlen
  | succ len ih =>
      intro ρ hlen
      by_cases hred : ρ.IsReduced
      · exact ⟨ρ, hred, Nat.le_refl _⟩
      · have hnot : ¬ ∀ (m n : ℕ) (hm : m < n) (hn : n < ρ.configs.length),
            ρ.configs[m]'(Nat.lt_trans hm hn) ≠ ρ.configs[n]'hn := by
          intro h
          exact hred ((ρ.isReduced_iff_no_circuit).mpr h)
        classical
        have hex : ∃ m n : ℕ, ∃ hm : m < n, ∃ hn : n < ρ.configs.length,
            ρ.configs[m]'(Nat.lt_trans hm hn) = ρ.configs[n]'hn := by
          by_contra hnone
          apply hnot
          intro m n hm hn heq
          exact hnone ⟨m, n, hm, hn, heq⟩
        obtain ⟨m, n, hm, hn, heq⟩ := hex
        let ρ₁ := ρ.shortcut hm hn heq
        have hlt : ρ₁.configs.length < ρ.configs.length := ρ.shortcut_length_lt hm hn heq
        obtain ⟨ρ', hred', hle'⟩ := ih ρ₁ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hlen))
        exact ⟨ρ', hred', Nat.le_trans hle' (Nat.le_of_lt hlt)⟩

/-- **Lemma 1:** If a two-way automaton `A` admits any run `ρ` on `w`, it admits a reduced run `ρ'`
on `w` (with `ρ'.configs.length ≤ ρ.configs.length`). -/
theorem exists_reduced_run (ρ : TwoWayRun A w) :
    ∃ ρ' : TwoWayRun A w, ρ'.IsReduced ∧ ρ'.configs.length ≤ ρ.configs.length :=
  lemma1_aux ρ.configs.length ρ (Nat.le_refl _)

/-- Every reduced run on `w` has length at most `|Q| * (|w| + 2)` since all configurations
`(p, i)` are distinct elements of `Q × Fin (w.length + 2)`. -/
theorem IsReduced.length_le [Fintype Q] [DecidableEq Q] {ρ : TwoWayRun A w}
    (hred : ρ.IsReduced) :
    ρ.configs.length ≤ Fintype.card Q * (w.length + 2) := by
  let f : Fin ρ.configs.length → Q × Fin (w.length + 2) := fun j =>
    let c := ρ.configs[j.val]'j.isLt
    (c.1, ⟨c.2, Nat.lt_succ_of_le (ρ.pos_le_at j.val j.isLt)⟩)
  have hinj : Function.Injective f := by
    intro j₁ j₂ heq
    have hfst := congrArg Prod.fst heq
    have hsnd := congrArg (fun x => x.2.val) heq
    have hc : ρ.configs[j₁.val]'j₁.isLt = ρ.configs[j₂.val]'j₂.isLt :=
      Prod.ext hfst hsnd
    rcases lt_trichotomy j₁.val j₂.val with hlt | heq' | hgt
    · exact False.elim ((ρ.isReduced_iff_no_circuit.mp hred) j₁.val j₂.val hlt j₂.isLt hc)
    · exact Fin.ext heq'
    · exact False.elim ((ρ.isReduced_iff_no_circuit.mp hred) j₂.val j₁.val hgt j₁.isLt hc.symm)
  have hcard := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_fin, Fintype.card_prod] using hcard

end TwoWayRun

/-- A two-way automaton `A` is unambiguous (Definition 3 / 8) if every word `w` labels at most
one run (`Subsingleton (TwoWayRun A w)`). -/
def IsUnambiguousTwoWay {K Q α : Type} (A : WeightedTwoWayAuto K Q α) : Prop :=
  ∀ w : List α, Subsingleton (TwoWayRun A w)

/-- Every run of an unambiguous two-way automaton is reduced: any unmoving circuit can be
shortcut to produce a strictly shorter distinct run on the same word. -/
theorem IsUnambiguousTwoWay.all_reduced {K Q α : Type} {A : WeightedTwoWayAuto K Q α}
    (hU : IsUnambiguousTwoWay A) {w : List α} (ρ : TwoWayRun A w) : ρ.IsReduced := by
  by_contra hnot
  have hnot2 : ¬ ∀ (m n : ℕ) (hm : m < n) (hn : n < ρ.configs.length),
      ρ.configs[m]'(Nat.lt_trans hm hn) ≠ ρ.configs[n]'hn := by
    intro h
    exact hnot ((ρ.isReduced_iff_no_circuit).mpr h)
  classical
  have hex : ∃ m n : ℕ, ∃ hm : m < n, ∃ hn : n < ρ.configs.length,
      ρ.configs[m]'(Nat.lt_trans hm hn) = ρ.configs[n]'hn := by
    by_contra hnone
    apply hnot2
    intro m n hm hn heq
    exact hnone ⟨m, n, hm, hn, heq⟩
  obtain ⟨m, n, hm, hn, heq⟩ := hex
  have hlen := ρ.shortcut_length_lt hm hn heq
  have heq_run : ρ.shortcut hm hn heq = ρ := (hU w).elim _ _
  rw [heq_run] at hlen
  exact Nat.lt_irrefl _ hlen

open Classical in
/-- Behavior `⟨|A|, w⟩` of an unambiguous two-way automaton `A` on word `w`: returns the unique
run's weight if a run exists, and `0` otherwise. -/
noncomputable def WeightedTwoWayAuto.behaviorOfUnambig {K Q α : Type} [Semiring K]
    (A : WeightedTwoWayAuto K Q α) (w : List α) : K :=
  if h : Nonempty (TwoWayRun A w) then (Classical.choice h).weight else 0

/-- When `ρ : TwoWayRun A w` exists and `A` is unambiguous, `behaviorOfUnambig A w = ρ.weight`. -/
theorem WeightedTwoWayAuto.behaviorOfUnambig_eq_of_run {K Q α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} (hU : IsUnambiguousTwoWay A) {w : List α}
    (ρ : TwoWayRun A w) : A.behaviorOfUnambig w = ρ.weight := by
  have hne : Nonempty (TwoWayRun A w) := ⟨ρ⟩
  unfold WeightedTwoWayAuto.behaviorOfUnambig
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  congr 1
  exact (hU w).elim _ _

/-- When `A` has no run on `w`, `behaviorOfUnambig A w = 0`. -/
theorem WeightedTwoWayAuto.behaviorOfUnambig_eq_zero {K Q α : Type} [Semiring K]
    (A : WeightedTwoWayAuto K Q α) {w : List α} (hnone : IsEmpty (TwoWayRun A w)) :
    A.behaviorOfUnambig w = 0 := by
  have hnot : ¬ Nonempty (TwoWayRun A w) := not_nonempty_iff.mpr hnone
  unfold WeightedTwoWayAuto.behaviorOfUnambig
  rw [dite_eq_right_of_eq_false (eq_false hnot)]

/-! ## Section 4: One-Way Runs, Weights, Behavior, and Unambiguity -/

/-- A valid computation (run) of a one-way automaton `B` on word `w` (`|w| + 1` states). -/
@[ext]
structure OneWayRun {K Q α : Type} (B : WeightedOneWayAuto K Q α) (w : List α) where
  -- State sequence `(q₀, ..., q_{|w|})` visited along `w`.
  states : Fin (w.length + 1) → Q
  -- Initial state lies in `Ī`.
  init_mem : B.IsInit (states 0)
  -- Each symbol `w[i]` labels a valid transition in `Ē`.
  step_mem : ∀ i : Fin w.length, B.HasTrans (states i.castSucc) (w[i.val]'i.isLt) (states i.succ)
  -- Final state lies in `T̄`.
  final_mem : B.IsFinal (states (Fin.last w.length))

namespace OneWayRun

variable {K Q α : Type} {B : WeightedOneWayAuto K Q α} {w : List α}

/-- Product of transition weights along `w` for state sequence `f : Fin (w.length + 1) → Q`
in left-to-right order. -/
def edgeProd [Semiring K] (B : WeightedOneWayAuto K Q α) (w : List α)
    (f : Fin (w.length + 1) → Q) : K :=
  ((List.finRange w.length).map (fun i =>
    (B.trans (f i.castSucc) (w[i.val]'i.isLt) (f i.succ)).getD 0)).prod

/-- Exact weight `|ρ| = I(q₀) ⊗ (∏_{i=0}^{|w|-1} E(q_i, w_i, q_{i+1})) ⊗ T(q_|w|)` of a
one-way run. -/
def weight [Semiring K] (ρ : OneWayRun B w) : K :=
  (B.init (ρ.states 0)).getD 0 * edgeProd B w ρ.states *
    (B.final (ρ.states (Fin.last w.length))).getD 0

/-- On the empty word `[]`, `edgeProd` equals `1`. -/
@[simp] theorem edgeProd_nil [Semiring K] (B : WeightedOneWayAuto K Q α)
    (f : Fin 1 → Q) :
    edgeProd B [] f = 1 := by
  simp [edgeProd]

/-- On `a :: v`, `edgeProd` peels off the first transition `f 0 --a--> f 1` on the left. -/
theorem edgeProd_cons [Semiring K] (B : WeightedOneWayAuto K Q α) (a : α) (v : List α)
    (f : Fin ((a :: v).length + 1) → Q) :
    edgeProd B (a :: v) f =
      (B.trans (f 0) a (f ⟨1, by simp⟩)).getD 0 *
        edgeProd B v (fun j => f j.succ) := by
  simp only [edgeProd, List.length_cons, List.finRange_succ, List.map_cons, List.prod_cons,
    List.map_map]
  congr 2

end OneWayRun

/-- `Fintype` instance for `OneWayRun B w` when `Q` is finite with decidable equality. -/
instance instFintypeOneWayRun {K Q α : Type} [Fintype Q] [DecidableEq Q]
    (B : WeightedOneWayAuto K Q α) (w : List α) : Fintype (OneWayRun B w) :=
  Fintype.ofEquiv
    { f : Fin (w.length + 1) → Q //
        B.IsInit (f 0) ∧
        (∀ i : Fin w.length, B.HasTrans (f i.castSucc) (w[i.val]'i.isLt) (f i.succ)) ∧
        B.IsFinal (f (Fin.last w.length)) }
    { toFun := fun ⟨f, h0, hs, hf⟩ => ⟨f, h0, hs, hf⟩
      invFun := fun ρ => ⟨ρ.states, ρ.init_mem, ρ.step_mem, ρ.final_mem⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- Behavior `⟨|B|, w⟩ = ∑_{ρ ∈ OneWayRun B w} |ρ|` of a finite-state one-way automaton `B`. -/
def WeightedOneWayAuto.behavior {K Q α : Type} [Semiring K] [Fintype Q] [DecidableEq Q]
    (B : WeightedOneWayAuto K Q α) (w : List α) : K :=
  ∑ ρ : OneWayRun B w, ρ.weight

/-- A one-way automaton `B` is unambiguous if every word `w` labels at most one run. -/
def IsUnambiguousOneWay {K Q α : Type} (B : WeightedOneWayAuto K Q α) : Prop :=
  ∀ w : List α, Subsingleton (OneWayRun B w)

/-- For an unambiguous one-way automaton, `behavior B w = ρ.weight` for any valid run `ρ`. -/
theorem WeightedOneWayAuto.behavior_eq_of_unambig_run {K Q α : Type} [Semiring K]
    [Fintype Q] [DecidableEq Q] {B : WeightedOneWayAuto K Q α} (hU : IsUnambiguousOneWay B)
    {w : List α} (ρ : OneWayRun B w) :
    B.behavior w = ρ.weight := by
  classical
  have huniq : Finset.univ = ({ρ} : Finset (OneWayRun B w)) := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact (hU w).elim r ρ
  simp [WeightedOneWayAuto.behavior, huniq]

/-- When a one-way automaton has no valid run on `w`, its behavior on `w` is `0`. -/
theorem WeightedOneWayAuto.behavior_eq_zero {K Q α : Type} [Semiring K]
    [Fintype Q] [DecidableEq Q] (B : WeightedOneWayAuto K Q α)
    {w : List α} (hnone : IsEmpty (OneWayRun B w)) :
    B.behavior w = 0 := by
  simp [WeightedOneWayAuto.behavior]

/-! ## Section 5: Determinism (Definition 9) and Unambiguity -/

/-- A two-way automaton is deterministic (Definition 9) if:
(i) it has at most one initial state,
(ii) every `(state, symbol)` pair has at most one outgoing `(dir, target)` transition, and
(iii) no final state has an outgoing transition on `⊣`. -/
structure IsDeterministic {K Q α : Type} (A : WeightedTwoWayAuto K Q α) : Prop where
  -- Condition (i): at most one initial state in `Ī`.
  init_unique : ∀ {p q : Q}, A.IsInit p → A.IsInit q → p = q
  -- Condition (ii): at most one outgoing `(dir, target)` per `(state, symbol)`.
  trans_det : ∀ {p : Q} {s : TapeSym α} {d₁ d₂ : Dir} {q₁ q₂ : Q},
    A.HasTrans p s d₁ q₁ → A.HasTrans p s d₂ q₂ → d₁ = d₂ ∧ q₁ = q₂
  -- Condition (iii): no transition exits a final state on `⊣`.
  final_no_rightEnd : ∀ {p : Q}, A.IsFinal p → ∀ (d : Dir) (q : Q), ¬ A.HasTrans p .rightEnd d q

/-- Prefix-equality lemma for deterministic runs: if `ρ₁` and `ρ₂` are valid runs on `w`, they
agree at every index `j < min ρ₁.configs.length ρ₂.configs.length`. -/
private theorem det_runs_agree_prefix {K Q α : Type} {A : WeightedTwoWayAuto K Q α}
    (hD : IsDeterministic A) {w : List α} (ρ₁ ρ₂ : TwoWayRun A w) :
    ∀ j (hj1 : j < ρ₁.configs.length) (hj2 : j < ρ₂.configs.length),
      ρ₁.configs[j]'hj1 = ρ₂.configs[j]'hj2 := by
  intro j
  induction j with
  | zero =>
      intro hj1 hj2
      have hp1 : ρ₁.configs[0] = ρ₁.configs.head ρ₁.nonempty := by rw [List.head_eq_getElem]
      have hp2 : ρ₂.configs[0] = ρ₂.configs.head ρ₂.nonempty := by rw [List.head_eq_getElem]
      rw [hp1, hp2]
      exact Prod.ext (hD.init_unique ρ₁.head_init ρ₂.head_init)
        (ρ₁.head_pos.trans ρ₂.head_pos.symm)
  | succ m ih =>
      intro hj1 hj2
      have hm1 : m < ρ₁.configs.length := Nat.lt_of_succ_lt hj1
      have hm2 : m < ρ₂.configs.length := Nat.lt_of_succ_lt hj2
      have hprev := ih hm1 hm2
      obtain ⟨d₁, hrel₁, htr₁⟩ := ρ₁.valid_steps m hj1
      obtain ⟨d₂, hrel₂, htr₂⟩ := ρ₂.valid_steps m hj2
      rw [hprev] at hrel₁ htr₁
      obtain ⟨hd, hq⟩ := hD.trans_det htr₁ htr₂
      subst hd
      have hpos : (ρ₁.configs[m + 1]'hj1).2 = (ρ₂.configs[m + 1]'hj2).2 :=
        stepRel_pos_unique hrel₁ hrel₂
      exact Prod.ext hq hpos

/-- Any deterministic two-way automaton is unambiguous: two runs on the same word must agree on
all prefixes and neither can extend past the other's final configuration at `⊣`. -/
theorem IsDeterministic.isUnambiguous {K Q α : Type} {A : WeightedTwoWayAuto K Q α}
    (hD : IsDeterministic A) : IsUnambiguousTwoWay A := by
  intro w
  refine ⟨fun ρ₁ ρ₂ => ?_⟩
  ext1
  refine List.ext_getElem ?_ (fun j hj1 hj2 => det_runs_agree_prefix hD ρ₁ ρ₂ j hj1 hj2)
  rcases lt_trichotomy ρ₁.configs.length ρ₂.configs.length with hlt | heq | hgt
  · exfalso
    let lastIdx := ρ₁.configs.length - 1
    have hlast1 : lastIdx < ρ₁.configs.length :=
      Nat.sub_lt (List.length_pos_of_ne_nil ρ₁.nonempty) Nat.one_pos
    have hlast2 : lastIdx + 1 < ρ₂.configs.length := by omega
    have hagree := det_runs_agree_prefix hD ρ₁ ρ₂ lastIdx hlast1 (Nat.lt_of_succ_lt hlast2)
    have hgl : ρ₁.configs[lastIdx]'hlast1 = ρ₁.configs.getLast ρ₁.nonempty := by
      rw [List.getLast_eq_getElem]
    rw [hgl] at hagree
    obtain ⟨d, _, htr⟩ := ρ₂.valid_steps lastIdx hlast2
    rw [← hagree, ρ₁.last_pos, tapeAt_last] at htr
    exact hD.final_no_rightEnd ρ₁.last_final d _ htr
  · exact heq
  · exfalso
    let lastIdx := ρ₂.configs.length - 1
    have hlast2 : lastIdx < ρ₂.configs.length :=
      Nat.sub_lt (List.length_pos_of_ne_nil ρ₂.nonempty) Nat.one_pos
    have hlast1 : lastIdx + 1 < ρ₁.configs.length := by omega
    have hagree := det_runs_agree_prefix hD ρ₁ ρ₂ lastIdx (Nat.lt_of_succ_lt hlast1) hlast2
    have hgl : ρ₂.configs[lastIdx]'hlast2 = ρ₂.configs.getLast ρ₂.nonempty := by
      rw [List.getLast_eq_getElem]
    rw [hgl] at hagree
    obtain ⟨d, _, htr⟩ := ρ₁.valid_steps lastIdx hlast1
    rw [hagree, ρ₂.last_pos, tapeAt_last] at htr
    exact hD.final_no_rightEnd ρ₂.last_final d _ htr

/-! ## Section 6: Morphisms, Coverings, In-Coverings, and Proposition 1 -/

/-- A morphism `φ : Q → R` between weighted two-way automata `A` and `B` (Definition 3). -/
structure TwoWayMorphism {K Q R α : Type}
    (A : WeightedTwoWayAuto K Q α) (B : WeightedTwoWayAuto K R α) (φ : Q → R) : Prop where
  -- Initial weights are preserved on `Ī_A`.
  init_eq : ∀ p, A.IsInit p → B.init (φ p) = A.init p
  -- Final weights are preserved on `T̄_A`.
  final_eq : ∀ p, A.IsFinal p → B.final (φ p) = A.final p
  -- Transition weights are preserved on `Ē_A`.
  trans_eq : ∀ p s d q, A.HasTrans p s d q → B.trans (φ p) s d (φ q) = A.trans p s d q

/-- Surjectivity of a morphism on states, initial/final supports, and transitions (Definition 3). -/
structure SurjectiveMorphism {K Q R α : Type}
    (A : WeightedTwoWayAuto K Q α) (B : WeightedTwoWayAuto K R α) (φ : Q → R) : Prop
    extends TwoWayMorphism A B φ where
  -- Surjective on states.
  surj_state : Function.Surjective φ
  -- Surjective on initial support.
  surj_init : ∀ r, B.IsInit r → ∃ p, A.IsInit p ∧ φ p = r
  -- Surjective on final support.
  surj_final : ∀ r, B.IsFinal r → ∃ p, A.IsFinal p ∧ φ p = r
  -- Surjective on transitions.
  surj_trans : ∀ r₁ s d r₂, B.HasTrans r₁ s d r₂ →
    ∃ p q, A.HasTrans p s d q ∧ φ p = r₁ ∧ φ q = r₂

/-- Covering of two-way automata (Definition 4): a surjective morphism lifting initial states
uniquely and outgoing transitions uniquely from any preimage of their source. -/
structure IsCovering {K Q R α : Type}
    (A : WeightedTwoWayAuto K Q α) (B : WeightedTwoWayAuto K R α) (φ : Q → R) : Prop
    extends SurjectiveMorphism A B φ where
  -- (i) Preimages of final states of `B` are final in `A`.
  final_preimage : ∀ p, B.IsFinal (φ p) → A.IsFinal p
  -- (ii) Each initial state `r ∈ J̄` has a unique initial preimage in `φ⁻¹(r)`.
  init_lift_unique : ∀ r, B.IsInit r → ∃! p, φ p = r ∧ A.IsInit p
  -- (iii) Every transition of `B` lifts uniquely from each preimage `p` of its source.
  trans_lift_unique : ∀ r₁ s d r₂, B.HasTrans r₁ s d r₂ → ∀ p, φ p = r₁ →
    ∃! q, φ q = r₂ ∧ A.HasTrans p s d q

/-- In-covering of two-way automata (Definition 4): dual to coverings, lifting final states
uniquely and incoming transitions uniquely to any preimage of their target. -/
structure IsInCovering {K Q R α : Type}
    (A : WeightedTwoWayAuto K Q α) (B : WeightedTwoWayAuto K R α) (φ : Q → R) : Prop
    extends SurjectiveMorphism A B φ where
  -- (i) Preimages of initial states of `B` are initial in `A`.
  init_preimage : ∀ p, B.IsInit (φ p) → A.IsInit p
  -- (ii) Each final state `r ∈ Ū` has a unique final preimage in `φ⁻¹(r)`.
  final_lift_unique : ∀ r, B.IsFinal r → ∃! p, φ p = r ∧ A.IsFinal p
  -- (iii) Every transition of `B` lifts uniquely to each preimage `q` of its target.
  trans_lift_unique : ∀ r₁ s d r₂, B.HasTrans r₁ s d r₂ → ∀ q, φ q = r₂ →
    ∃! p, φ p = r₁ ∧ A.HasTrans p s d q

/-- Projects a run of `A` along a morphism `φ : Q → R` to a run of `B` on the same word. -/
def TwoWayMorphism.mapRun {K Q R α : Type}
    {A : WeightedTwoWayAuto K Q α} {B : WeightedTwoWayAuto K R α} {φ : Q → R}
    (hM : TwoWayMorphism A B φ) {w : List α} (ρ : TwoWayRun A w) : TwoWayRun B w where
  configs := ρ.configs.map (fun c => (φ c.1, c.2))
  nonempty := by simp [ρ.nonempty]
  head_pos := by
    rw [List.head_map]
    exact ρ.head_pos
  last_pos := by
    rw [List.getLast_map]
    exact ρ.last_pos
  head_init := by
    rw [List.head_map]
    have h1 := hM.init_eq (ρ.configs.head ρ.nonempty).1 ρ.head_init
    unfold WeightedTwoWayAuto.IsInit at h1 ⊢
    rw [h1]
    exact ρ.head_init
  last_final := by
    rw [List.getLast_map]
    have h1 := hM.final_eq (ρ.configs.getLast ρ.nonempty).1 ρ.last_final
    unfold WeightedTwoWayAuto.IsFinal at h1 ⊢
    rw [h1]
    exact ρ.last_final
  valid_steps := by
    intro j hj
    simp only [List.length_map] at hj
    simp only [List.getElem_map]
    obtain ⟨d, hrel, htr⟩ := ρ.valid_steps j hj
    refine ⟨d, hrel, ?_⟩
    have h1 := hM.trans_eq _ _ _ _ htr
    unfold WeightedTwoWayAuto.HasTrans
    rw [h1]
    exact htr

/-- A morphism preserves run weights (`(hM.mapRun ρ).weight = ρ.weight`). -/
theorem TwoWayMorphism.mapRun_weight {K Q R α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} {B : WeightedTwoWayAuto K R α} {φ : Q → R}
    (hM : TwoWayMorphism A B φ) {w : List α} (ρ : TwoWayRun A w) :
    (hM.mapRun ρ).weight = ρ.weight := by
  have hchain : ∀ (cs : List (Q × ℕ)),
      (∀ j (hj : j + 1 < cs.length), ∃ d : Dir,
        stepRel (cs[j]'(Nat.lt_of_succ_lt hj)).2 d cs[j + 1].2 ∧
        A.HasTrans (cs[j]'(Nat.lt_of_succ_lt hj)).1
          (tapeAt w (cs[j]'(Nat.lt_of_succ_lt hj)).2) d cs[j + 1].1) →
      TwoWayRun.chainProd B w (cs.map (fun c => (φ c.1, c.2))) = TwoWayRun.chainProd A w cs := by
    intro cs hvalid
    induction cs with
    | nil => rfl
    | cons c₁ cs ih =>
        cases cs with
        | nil => rfl
        | cons c₂ rest =>
            obtain ⟨d, hrel, htr⟩ := hvalid 0 (by simp)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hrel htr
            have hstep : TwoWayRun.stepWeight B w (φ c₁.1, c₁.2) (φ c₂.1, c₂.2) =
                TwoWayRun.stepWeight A w c₁ c₂ := by
              unfold TwoWayRun.stepWeight
              cases d with
              | R =>
                  have heq : c₂.2 = c₁.2 + 1 := hrel
                  simp only [heq, ↓reduceIte]
                  rw [hM.trans_eq c₁.1 (tapeAt w c₁.2) .R c₂.1 htr]
              | L =>
                  have hne : ¬ (c₂.2 = c₁.2 + 1) := by
                    simp [stepRel] at hrel
                    omega
                  simp only [hne, ↓reduceIte]
                  rw [hM.trans_eq c₁.1 (tapeAt w c₁.2) .L c₂.1 htr]
            simp only [List.map_cons, TwoWayRun.chainProd]
            rw [hstep]
            congr 1
            exact ih (fun j hj => hvalid (j + 1) (Nat.succ_lt_succ hj))
  unfold TwoWayRun.weight
  simp only [TwoWayMorphism.mapRun, List.head_map, List.getLast_map]
  rw [hM.init_eq _ ρ.head_init, hM.final_eq _ ρ.last_final, hchain ρ.configs ρ.valid_steps]

/-- Forward lift of an arbitrary path `(p, i)` followed by valid transitions in `B` under a
covering `φ`. -/
private theorem liftForward_exists {K Q R α : Type}
    {A : WeightedTwoWayAuto K Q α} {B : WeightedTwoWayAuto K R α} {φ : Q → R}
    (hC : IsCovering A B φ) (w : List α) :
    ∀ (cs : List (R × ℕ)) (hne : cs ≠ []) (p₀ : Q),
      φ p₀ = (cs.head hne).1 →
      (∀ j (hj : j + 1 < cs.length), ∃ d : Dir,
        stepRel (cs[j]'(Nat.lt_of_succ_lt hj)).2 d cs[j + 1].2 ∧
        B.HasTrans (cs[j]'(Nat.lt_of_succ_lt hj)).1
          (tapeAt w (cs[j]'(Nat.lt_of_succ_lt hj)).2) d cs[j + 1].1) →
      ∃ ds : List (Q × ℕ), ds.length = cs.length ∧
        ds.head? = some (p₀, (cs.head hne).2) ∧
        ds.map (fun c => (φ c.1, c.2)) = cs ∧
        ∀ j (hj : j + 1 < ds.length), ∃ d : Dir,
          stepRel (ds[j]'(Nat.lt_of_succ_lt hj)).2 d ds[j + 1].2 ∧
          A.HasTrans (ds[j]'(Nat.lt_of_succ_lt hj)).1
            (tapeAt w (ds[j]'(Nat.lt_of_succ_lt hj)).2) d ds[j + 1].1 := by
  intro cs
  induction cs with
  | nil => intro hne; exact absurd rfl hne
  | cons c₁ rest ih =>
      intro _ p₀ hp₀ hvalid
      cases rest with
      | nil =>
          refine ⟨[(p₀, c₁.2)], rfl, rfl, ?_, fun j hj => by simp at hj⟩
          simp [hp₀]
      | cons c₂ rest' =>
          obtain ⟨d, hrel, htr⟩ := hvalid 0 (by simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hrel htr
          obtain ⟨p₁, ⟨hp₁, htrA⟩, _⟩ := hC.trans_lift_unique c₁.1 (tapeAt w c₁.2) d c₂.1 htr p₀ hp₀
          have hvalid' : ∀ j (hj : j + 1 < (c₂ :: rest').length), ∃ d : Dir,
              stepRel ((c₂ :: rest')[j]'(Nat.lt_of_succ_lt hj)).2 d (c₂ :: rest')[j + 1].2 ∧
              B.HasTrans ((c₂ :: rest')[j]'(Nat.lt_of_succ_lt hj)).1
                (tapeAt w ((c₂ :: rest')[j]'(Nat.lt_of_succ_lt hj)).2) d
                (c₂ :: rest')[j + 1].1 :=
            fun j hj => hvalid (j + 1) (Nat.succ_lt_succ hj)
          obtain ⟨ds', hlen', hhd', hmap', hv'⟩ := ih (by simp) p₁ hp₁ hvalid'
          refine ⟨(p₀, c₁.2) :: ds', ?_, rfl, ?_, ?_⟩
          · simp [hlen']
          · simp [hp₀, hmap']
          · intro j hj
            cases j with
            | zero =>
                cases ds' with
                | nil => simp at hhd'
                | cons d₁ ds'' =>
                    simp only [List.head?_cons, Option.some.injEq] at hhd'
                    simp only [List.getElem_cons_zero, List.getElem_cons_succ, hhd']
                    exact ⟨d, hrel, htrA⟩
            | succ k =>
                exact hv' k (Nat.lt_of_succ_lt_succ hj)

/-- **Proposition 1 (Covering):** If `A` is a covering of `B` via `φ`, then `mapRun` induces a
weight-preserving bijection `TwoWayRun A w ≃ TwoWayRun B w` for every word `w`. -/
noncomputable def IsCovering.runEquiv {K Q R α : Type}
    {A : WeightedTwoWayAuto K Q α} {B : WeightedTwoWayAuto K R α} {φ : Q → R}
    (hC : IsCovering A B φ) (w : List α) : TwoWayRun A w ≃ TwoWayRun B w := by
  classical
  have hsurj : Function.Surjective (hC.toTwoWayMorphism.mapRun (w := w)) := by
    intro ρB
    obtain ⟨p₀, ⟨hp₀, hinit₀⟩, _⟩ := hC.init_lift_unique _ ρB.head_init
    obtain ⟨ds, hlen, hhd, hmap, hv⟩ :=
      liftForward_exists hC w ρB.configs ρB.nonempty p₀ hp₀ ρB.valid_steps
    have hne : ds ≠ [] := by
      intro h0
      rw [h0] at hlen
      exact ρB.nonempty (List.eq_nil_of_length_eq_zero hlen.symm)
    have hhd_eq : ds.head hne = (p₀, (ρB.configs.head ρB.nonempty).2) := by
      have := List.head?_eq_some_head hne
      rw [hhd] at this
      exact Option.some.inj this.symm
    have hlast_map : (φ (ds.getLast hne).1, (ds.getLast hne).2) =
        ρB.configs.getLast ρB.nonempty := by
      have h1 := congrArg (fun l => l.getLast?) hmap
      rw [List.getLast?_map, List.getLast?_eq_some_getLast hne,
        List.getLast?_eq_some_getLast ρB.nonempty] at h1
      simpa using h1
    refine ⟨⟨ds, hne, ?_, ?_, ?_, ?_, hv⟩, ?_⟩
    · rw [hhd_eq]; exact ρB.head_pos
    · exact congrArg Prod.snd hlast_map |>.trans ρB.last_pos
    · rw [hhd_eq]; exact hinit₀
    · apply hC.final_preimage
      have hfst := congrArg (fun x : R × ℕ => x.1) hlast_map
      dsimp only at hfst
      rw [hfst]
      exact ρB.last_final
    · ext1; exact hmap
  have hinj : Function.Injective (hC.toTwoWayMorphism.mapRun (w := w)) := by
    intro ρ₁ ρ₂ hmap_eq
    have hcmap : ρ₁.configs.map (fun c => (φ c.1, c.2)) =
        ρ₂.configs.map (fun c => (φ c.1, c.2)) := congrArg TwoWayRun.configs hmap_eq
    have hlen : ρ₁.configs.length = ρ₂.configs.length := by
      have := congrArg List.length hcmap
      simpa using this
    have hagree : ∀ j (hj1 : j < ρ₁.configs.length) (hj2 : j < ρ₂.configs.length),
        ρ₁.configs[j]'hj1 = ρ₂.configs[j]'hj2 := by
      intro j
      induction j with
      | zero =>
          intro hj1 hj2
          have hpos : (ρ₁.configs[0]'hj1).2 = (ρ₂.configs[0]'hj2).2 := by
            have := ρ₁.head_pos.trans ρ₂.head_pos.symm
            simpa [List.head_eq_getElem] using this
          have hφ : φ (ρ₁.configs[0]'hj1).1 = φ (ρ₂.configs[0]'hj2).1 := by
            have h0 := congrArg (fun l => l[0]?) hcmap
            simp only [List.getElem?_map, List.getElem?_eq_getElem hj1,
              List.getElem?_eq_getElem hj2, Option.map_some, Option.some.injEq] at h0
            exact congrArg Prod.fst h0
          have hBinit : B.IsInit (φ (ρ₁.configs[0]'hj1).1) := by
            have h1 := hC.init_eq (ρ₁.configs[0]'hj1).1 (by
              simpa [List.head_eq_getElem] using ρ₁.head_init)
            unfold WeightedTwoWayAuto.IsInit at h1 ⊢
            rw [h1]
            simpa [WeightedTwoWayAuto.IsInit, List.head_eq_getElem] using ρ₁.head_init
          obtain ⟨p, _, huniq⟩ := hC.init_lift_unique _ hBinit
          have hp1 : (ρ₁.configs[0]'hj1).1 = p :=
            huniq _ ⟨rfl, by simpa [List.head_eq_getElem] using ρ₁.head_init⟩
          have hp2 : (ρ₂.configs[0]'hj2).1 = p :=
            huniq _ ⟨hφ.symm, by simpa [List.head_eq_getElem] using ρ₂.head_init⟩
          exact Prod.ext (hp1.trans hp2.symm) hpos
      | succ m ih =>
          intro hj1 hj2
          have hm1 : m < ρ₁.configs.length := Nat.lt_of_succ_lt hj1
          have hm2 : m < ρ₂.configs.length := Nat.lt_of_succ_lt hj2
          have hprev := ih hm1 hm2
          have hpos : (ρ₁.configs[m + 1]'hj1).2 = (ρ₂.configs[m + 1]'hj2).2 := by
            have hm0 := congrArg (fun l => l[m + 1]?) hcmap
            simp only [List.getElem?_map, List.getElem?_eq_getElem hj1,
              List.getElem?_eq_getElem hj2, Option.map_some, Option.some.injEq] at hm0
            exact congrArg (fun x : R × ℕ => x.2) hm0
          have hφ : φ (ρ₁.configs[m + 1]'hj1).1 = φ (ρ₂.configs[m + 1]'hj2).1 := by
            have hm0 := congrArg (fun l => l[m + 1]?) hcmap
            simp only [List.getElem?_map, List.getElem?_eq_getElem hj1,
              List.getElem?_eq_getElem hj2, Option.map_some, Option.some.injEq] at hm0
            exact congrArg (fun x : R × ℕ => x.1) hm0
          obtain ⟨d₁, hrel₁, htr₁⟩ := ρ₁.valid_steps m hj1
          obtain ⟨d₂, hrel₂, htr₂⟩ := ρ₂.valid_steps m hj2
          have hrel₁' : stepRel (ρ₁.configs[m]'hm1).2 d₁ (ρ₂.configs[m + 1]'hj2).2 := by
            rwa [← hpos]
          have hrel₂' : stepRel (ρ₁.configs[m]'hm1).2 d₂ (ρ₂.configs[m + 1]'hj2).2 := by
            rwa [hprev]
          have hd : d₁ = d₂ := stepRel_dir_unique hrel₁' hrel₂'
          subst hd
          have hBtr : B.HasTrans (φ (ρ₁.configs[m]'hm1).1) (tapeAt w (ρ₁.configs[m]'hm1).2)
              d₁ (φ (ρ₁.configs[m + 1]'hj1).1) := by
            have he := hC.trans_eq _ _ _ _ htr₁
            unfold WeightedTwoWayAuto.HasTrans
            rw [he]
            exact htr₁
          obtain ⟨q, _, huniq⟩ := hC.trans_lift_unique _ _ _ _ hBtr (ρ₁.configs[m]'hm1).1 rfl
          have hq1 : (ρ₁.configs[m + 1]'hj1).1 = q := huniq _ ⟨rfl, htr₁⟩
          have hq2 : (ρ₂.configs[m + 1]'hj2).1 = q := by
            apply huniq
            refine ⟨hφ.symm, ?_⟩
            rwa [hprev]
          exact Prod.ext (hq1.trans hq2.symm) hpos
    ext1
    exact List.ext_getElem hlen hagree
  exact Equiv.ofBijective hC.toTwoWayMorphism.mapRun ⟨hinj, hsurj⟩

/-- Weight preservation for `IsCovering.runEquiv`. -/
theorem IsCovering.runEquiv_weight {K Q R α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} {B : WeightedTwoWayAuto K R α} {φ : Q → R}
    (hC : IsCovering A B φ) (w : List α) (ρ : TwoWayRun A w) :
    (hC.runEquiv w ρ).weight = ρ.weight :=
  hC.toTwoWayMorphism.mapRun_weight ρ

/-- Backward lift of a valid path in `B` ending at `c_last` to `A` under an in-covering `φ`. -/
private theorem liftBackward_exists {K Q R α : Type}
    {A : WeightedTwoWayAuto K Q α} {B : WeightedTwoWayAuto K R α} {φ : Q → R}
    (hIC : IsInCovering A B φ) (w : List α) :
    ∀ (cs : List (R × ℕ)) (hne : cs ≠ []) (p_last : Q),
      φ p_last = (cs.getLast hne).1 →
      (∀ j (hj : j + 1 < cs.length), ∃ d : Dir,
        stepRel (cs[j]'(Nat.lt_of_succ_lt hj)).2 d cs[j + 1].2 ∧
        B.HasTrans (cs[j]'(Nat.lt_of_succ_lt hj)).1
          (tapeAt w (cs[j]'(Nat.lt_of_succ_lt hj)).2) d cs[j + 1].1) →
      ∃ ds : List (Q × ℕ), ds.length = cs.length ∧
        ds.getLast? = some (p_last, (cs.getLast hne).2) ∧
        ds.map (fun c => (φ c.1, c.2)) = cs ∧
        ∀ j (hj : j + 1 < ds.length), ∃ d : Dir,
          stepRel (ds[j]'(Nat.lt_of_succ_lt hj)).2 d ds[j + 1].2 ∧
          A.HasTrans (ds[j]'(Nat.lt_of_succ_lt hj)).1
            (tapeAt w (ds[j]'(Nat.lt_of_succ_lt hj)).2) d ds[j + 1].1 := by
  intro cs
  induction cs using List.reverseRecOn with
  | nil => intro hne; exact absurd rfl hne
  | append_singleton prefixCs cLast ih =>
      intro _ p_last hp_last hvalid
      cases prefixCs with
      | nil =>
          refine ⟨[(p_last, cLast.2)], rfl, rfl, ?_, fun j hj => by simp at hj⟩
          simp [hp_last]
      | cons c₀ prefixTail =>
          have hne_pref : c₀ :: prefixTail ≠ [] := by simp
          have hpos_pref : 0 < (c₀ :: prefixTail).length := by simp
          have hstep_last := hvalid ((c₀ :: prefixTail).length - 1) (by simp)
          have hpref_last : (c₀ :: prefixTail)[(c₀ :: prefixTail).length - 1]'(Nat.sub_lt
              hpos_pref Nat.one_pos) = (c₀ :: prefixTail).getLast hne_pref := by
            rw [List.getLast_eq_getElem]
          have hl1 : ((c₀ :: prefixTail) ++ [cLast])[(c₀ :: prefixTail).length - 1]'(by
              simp only [List.length_append, List.length_singleton]; omega) =
              (c₀ :: prefixTail).getLast hne_pref := by
            rw [List.getElem_append_left (Nat.sub_lt hpos_pref Nat.one_pos)]
            exact hpref_last
          have hl2 : ((c₀ :: prefixTail) ++ [cLast])[(c₀ :: prefixTail).length - 1 + 1]'(by
              simp only [List.length_append, List.length_cons]
              omega) = cLast := by
            simp
          rw [hl1, hl2] at hstep_last
          obtain ⟨d, hrel, htr⟩ := hstep_last
          have hlast_eq : ((c₀ :: prefixTail) ++ [cLast]).getLast (by simp) = cLast := by simp
          rw [hlast_eq] at hp_last
          obtain ⟨p_prev, ⟨hp_prev, htrA⟩, _⟩ :=
            hIC.trans_lift_unique _ _ d _ htr p_last hp_last
          have hvalid_pref : ∀ j (hj : j + 1 < (c₀ :: prefixTail).length), ∃ d : Dir,
              stepRel ((c₀ :: prefixTail)[j]'(Nat.lt_of_succ_lt hj)).2 d
                (c₀ :: prefixTail)[j + 1].2 ∧
              B.HasTrans ((c₀ :: prefixTail)[j]'(Nat.lt_of_succ_lt hj)).1
                (tapeAt w ((c₀ :: prefixTail)[j]'(Nat.lt_of_succ_lt hj)).2) d
                (c₀ :: prefixTail)[j + 1].1 := by
            intro j hj
            have hv := hvalid j (by simp only [List.length_append, List.length_singleton]; omega)
            rwa [List.getElem_append_left (Nat.lt_of_succ_lt hj),
              List.getElem_append_left hj] at hv
          obtain ⟨ds_pref, hlen_pref, hlast_pref, hmap_pref, hv_pref⟩ :=
            ih hne_pref p_prev hp_prev hvalid_pref
          have hne_ds : ds_pref ≠ [] := by
            intro h0
            rw [h0] at hlen_pref
            exact hne_pref (List.eq_nil_of_length_eq_zero hlen_pref.symm)
          have hds_last : ds_pref.getLast hne_ds =
              (p_prev, ((c₀ :: prefixTail).getLast hne_pref).2) := by
            have := List.getLast?_eq_some_getLast hne_ds
            rw [hlast_pref] at this
            exact Option.some.inj this.symm
          refine ⟨ds_pref ++ [(p_last, cLast.2)], ?_, ?_, ?_, ?_⟩
          · simp [hlen_pref]
          · simp [List.getLast?_append]
          · simp [List.map_append, hmap_pref, hp_last]
          · intro j hj
            simp only [List.length_append, List.length_singleton] at hj
            by_cases hj1 : j + 1 < ds_pref.length
            · rw [List.getElem_append_left (Nat.lt_of_succ_lt hj1),
                List.getElem_append_left hj1]
              exact hv_pref j hj1
            · have hjeq : j + 1 = ds_pref.length := by omega
              have hjlt : j < ds_pref.length := by omega
              have hA1 : (ds_pref ++ [(p_last, cLast.2)])[j] = ds_pref.getLast hne_ds := by
                rw [List.getElem_append_left hjlt, List.getLast_eq_getElem]
                congr 1; omega
              have hA2 : (ds_pref ++ [(p_last, cLast.2)])[j + 1] = (p_last, cLast.2) := by
                rw [List.getElem_append_right (by omega)]
                simp [hjeq]
              rw [hA1, hA2, hds_last]
              exact ⟨d, hrel, htrA⟩

/-- **Proposition 1 (In-Covering):** If `A` is an in-covering of `B` via `φ`, then `mapRun`
induces a weight-preserving bijection `TwoWayRun A w ≃ TwoWayRun B w` for every word `w`. -/
noncomputable def IsInCovering.runEquiv {K Q R α : Type}
    {A : WeightedTwoWayAuto K Q α} {B : WeightedTwoWayAuto K R α} {φ : Q → R}
    (hIC : IsInCovering A B φ) (w : List α) : TwoWayRun A w ≃ TwoWayRun B w := by
  classical
  have hsurj : Function.Surjective (hIC.toTwoWayMorphism.mapRun (w := w)) := by
    intro ρB
    obtain ⟨p_last, ⟨hp_last, hfin_last⟩, _⟩ := hIC.final_lift_unique _ ρB.last_final
    obtain ⟨ds, hlen, hlast, hmap, hv⟩ :=
      liftBackward_exists hIC w ρB.configs ρB.nonempty p_last hp_last ρB.valid_steps
    have hne : ds ≠ [] := by
      intro h0
      rw [h0] at hlen
      exact ρB.nonempty (List.eq_nil_of_length_eq_zero hlen.symm)
    have hlast_eq : ds.getLast hne = (p_last, (ρB.configs.getLast ρB.nonempty).2) := by
      have := List.getLast?_eq_some_getLast hne
      rw [hlast] at this
      exact Option.some.inj this.symm
    have hhd_map : (φ (ds.head hne).1, (ds.head hne).2) = ρB.configs.head ρB.nonempty := by
      have h1 := congrArg (fun l => l.head?) hmap
      rw [List.head?_map, List.head?_eq_some_head hne,
        List.head?_eq_some_head ρB.nonempty] at h1
      simpa using h1
    refine ⟨⟨ds, hne, ?_, ?_, ?_, ?_, hv⟩, ?_⟩
    · exact congrArg (fun x : R × ℕ => x.2) hhd_map |>.trans ρB.head_pos
    · rw [hlast_eq]; exact ρB.last_pos
    · apply hIC.init_preimage
      have hfst := congrArg (fun x : R × ℕ => x.1) hhd_map
      dsimp only at hfst
      rw [hfst]
      exact ρB.head_init
    · rw [hlast_eq]; exact hfin_last
    · ext1; exact hmap
  have hinj : Function.Injective (hIC.toTwoWayMorphism.mapRun (w := w)) := by
    intro ρ₁ ρ₂ hmap_eq
    have hcmap : ρ₁.configs.map (fun c => (φ c.1, c.2)) =
        ρ₂.configs.map (fun c => (φ c.1, c.2)) := congrArg TwoWayRun.configs hmap_eq
    have hlen : ρ₁.configs.length = ρ₂.configs.length := by
      have := congrArg List.length hcmap
      simpa using this
    have hback : ∀ d : ℕ, d < ρ₁.configs.length →
        ∀ (hj1 : ρ₁.configs.length - 1 - d < ρ₁.configs.length)
          (hj2 : ρ₁.configs.length - 1 - d < ρ₂.configs.length),
          ρ₁.configs[ρ₁.configs.length - 1 - d]'hj1 =
            ρ₂.configs[ρ₁.configs.length - 1 - d]'hj2 := by
      intro d
      induction d with
      | zero =>
          intro _ hj1 hj2
          have hj1_last : ρ₁.configs.length - 1 - 0 = ρ₁.configs.length - 1 := Nat.sub_zero _
          have hpos : (ρ₁.configs[ρ₁.configs.length - 1 - 0]'hj1).2 =
              (ρ₂.configs[ρ₁.configs.length - 1 - 0]'hj2).2 := by
            have hm := congrArg (fun l => l[ρ₁.configs.length - 1 - 0]?) hcmap
            simp only [List.getElem?_map, List.getElem?_eq_getElem hj1,
              List.getElem?_eq_getElem hj2, Option.map_some, Option.some.injEq] at hm
            exact congrArg (fun x : R × ℕ => x.2) hm
          have hφ : φ (ρ₁.configs[ρ₁.configs.length - 1 - 0]'hj1).1 =
              φ (ρ₂.configs[ρ₁.configs.length - 1 - 0]'hj2).1 := by
            have hm := congrArg (fun l => l[ρ₁.configs.length - 1 - 0]?) hcmap
            simp only [List.getElem?_map, List.getElem?_eq_getElem hj1,
              List.getElem?_eq_getElem hj2, Option.map_some, Option.some.injEq] at hm
            exact congrArg (fun x : R × ℕ => x.1) hm
          have hfin1 : A.IsFinal (ρ₁.configs[ρ₁.configs.length - 1 - 0]'hj1).1 := by
            simpa [hj1_last, List.getLast_eq_getElem] using ρ₁.last_final
          have hfin2 : A.IsFinal (ρ₂.configs[ρ₁.configs.length - 1 - 0]'hj2).1 := by
            have hgl : ρ₂.configs[ρ₁.configs.length - 1 - 0]'hj2 =
                ρ₂.configs.getLast ρ₂.nonempty := by
              rw [List.getLast_eq_getElem]
              congr 1; omega
            rw [hgl]
            exact ρ₂.last_final
          have hBfin : B.IsFinal (φ (ρ₁.configs[ρ₁.configs.length - 1 - 0]'hj1).1) := by
            have he := hIC.final_eq _ hfin1
            unfold WeightedTwoWayAuto.IsFinal at he ⊢
            rw [he]; exact hfin1
          obtain ⟨p, _, huniq⟩ := hIC.final_lift_unique _ hBfin
          exact Prod.ext
            ((huniq _ ⟨rfl, hfin1⟩).trans (huniq _ ⟨hφ.symm, hfin2⟩).symm) hpos
      | succ d' ih =>
          intro hd hj1 hj2
          let j := ρ₁.configs.length - 1 - (d' + 1)
          have hsucc_eq : j + 1 = ρ₁.configs.length - 1 - d' := by omega
          have hj1s : j + 1 < ρ₁.configs.length := by omega
          have hj2s : j + 1 < ρ₂.configs.length := by omega
          have hnext : ρ₁.configs[j + 1]'hj1s = ρ₂.configs[j + 1]'hj2s := by
            have := ih (by omega) (by rw [← hsucc_eq]; exact hj1s) (by rw [← hsucc_eq]; exact hj2s)
            simpa [j, hsucc_eq] using this
          have hm := congrArg (fun l => l[j]?) hcmap
          have hj1' : j < ρ₁.configs.length := hj1
          have hj2' : j < ρ₂.configs.length := hj2
          have hpair_eq : (φ (ρ₁.configs[j]'hj1').1, (ρ₁.configs[j]'hj1').2) =
              (φ (ρ₂.configs[j]'hj2').1, (ρ₂.configs[j]'hj2').2) := by
            have h1 : (ρ₁.configs.map (fun c => (φ c.1, c.2)))[j]? =
                some (φ (ρ₁.configs[j]'hj1').1, (ρ₁.configs[j]'hj1').2) := by
              rw [List.getElem?_eq_getElem (by simp [hj1']), List.getElem_map]
            have h2 : (ρ₂.configs.map (fun c => (φ c.1, c.2)))[j]? =
                some (φ (ρ₂.configs[j]'hj2').1, (ρ₂.configs[j]'hj2').2) := by
              rw [List.getElem?_eq_getElem (by simp [hj2']), List.getElem_map]
            rw [h1, h2] at hm
            exact Option.some.inj hm
          have hφ : φ (ρ₁.configs[j]'hj1).1 = φ (ρ₂.configs[j]'hj2).1 :=
            congrArg (fun x : R × ℕ => x.1) hpair_eq
          have hpos : (ρ₁.configs[j]'hj1).2 = (ρ₂.configs[j]'hj2).2 :=
            congrArg (fun x : R × ℕ => x.2) hpair_eq
          obtain ⟨d₁, hrel₁, htr₁⟩ := ρ₁.valid_steps j hj1s
          obtain ⟨d₂, hrel₂, htr₂⟩ := ρ₂.valid_steps j hj2s
          have hrel₁' : stepRel (ρ₁.configs[j]'hj1).2 d₁ (ρ₁.configs[j + 1]'hj1s).2 := hrel₁
          have hrel₂' : stepRel (ρ₁.configs[j]'hj1).2 d₂ (ρ₁.configs[j + 1]'hj1s).2 := by
            rw [hpos, hnext]; exact hrel₂
          have hd_eq : d₁ = d₂ := stepRel_dir_unique hrel₁' hrel₂'
          subst hd_eq
          have hBtr : B.HasTrans (φ (ρ₁.configs[j]'hj1).1) (tapeAt w (ρ₁.configs[j]'hj1).2)
              d₁ (φ (ρ₁.configs[j + 1]'hj1s).1) := by
            have he := hIC.trans_eq _ _ _ _ htr₁
            unfold WeightedTwoWayAuto.HasTrans
            rw [he]; exact htr₁
          obtain ⟨p, _, huniq⟩ := hIC.trans_lift_unique _ _ _ _ hBtr (ρ₁.configs[j + 1]'hj1s).1 rfl
          have hp1 : (ρ₁.configs[j]'hj1).1 = p := huniq _ ⟨rfl, htr₁⟩
          have hp2 : (ρ₂.configs[j]'hj2).1 = p := by
            apply huniq
            refine ⟨hφ.symm, ?_⟩
            rw [hpos, hnext]
            exact htr₂
          exact Prod.ext (hp1.trans hp2.symm) hpos
    ext1
    refine List.ext_getElem hlen (fun j hj1 hj2 => ?_)
    have hback_j := hback (ρ₁.configs.length - 1 - j) (by omega)
    have hidx : ρ₁.configs.length - 1 - (ρ₁.configs.length - 1 - j) = j := by omega
    simpa [hidx] using hback_j (by rw [hidx]; exact hj1) (by rw [hidx]; exact hj2)
  exact Equiv.ofBijective hIC.toTwoWayMorphism.mapRun ⟨hinj, hsurj⟩

/-- Weight preservation for `IsInCovering.runEquiv`. -/
theorem IsInCovering.runEquiv_weight {K Q R α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} {B : WeightedTwoWayAuto K R α} {φ : Q → R}
    (hIC : IsInCovering A B φ) (w : List α) (ρ : TwoWayRun A w) :
    (hIC.runEquiv w ρ).weight = ρ.weight :=
  hIC.toTwoWayMorphism.mapRun_weight ρ

/-- Coverings preserve unambiguity (`IsUnambiguousTwoWay B → IsUnambiguousTwoWay A`). -/
theorem IsCovering.unambiguous {K Q R α : Type}
    {A : WeightedTwoWayAuto K Q α} {B : WeightedTwoWayAuto K R α} {φ : Q → R}
    (hC : IsCovering A B φ) (hB : IsUnambiguousTwoWay B) : IsUnambiguousTwoWay A := by
  intro w
  refine ⟨fun ρ₁ ρ₂ => ?_⟩
  apply (hC.runEquiv w).injective
  exact (hB w).elim _ _

/-- In-coverings preserve unambiguity (`IsUnambiguousTwoWay B → IsUnambiguousTwoWay A`). -/
theorem IsInCovering.unambiguous {K Q R α : Type}
    {A : WeightedTwoWayAuto K Q α} {B : WeightedTwoWayAuto K R α} {φ : Q → R}
    (hIC : IsInCovering A B φ) (hB : IsUnambiguousTwoWay B) : IsUnambiguousTwoWay A := by
  intro w
  refine ⟨fun ρ₁ ρ₂ => ?_⟩
  apply (hIC.runEquiv w).injective
  exact (hB w).elim _ _

/-- In-coverings preserve behavior on unambiguous automata (`behaviorOfUnambig A w =
behaviorOfUnambig B w`). -/
theorem IsInCovering.behaviorOfUnambig_eq {K Q R α : Type} [Semiring K]
    {A : WeightedTwoWayAuto K Q α} {B : WeightedTwoWayAuto K R α} {φ : Q → R}
    (hIC : IsInCovering A B φ) (hB : IsUnambiguousTwoWay B) (w : List α) :
    A.behaviorOfUnambig w = B.behaviorOfUnambig w := by
  by_cases hne : Nonempty (TwoWayRun A w)
  · obtain ⟨ρ⟩ := hne
    rw [A.behaviorOfUnambig_eq_of_run (hIC.unambiguous hB) ρ,
      B.behaviorOfUnambig_eq_of_run hB (hIC.runEquiv w ρ), hIC.runEquiv_weight]
  · have hBempty : IsEmpty (TwoWayRun B w) := ⟨fun ρB => hne ⟨(hIC.runEquiv w).symm ρB⟩⟩
    have hAempty : IsEmpty (TwoWayRun A w) := not_nonempty_iff.mp hne
    rw [A.behaviorOfUnambig_eq_zero hAempty, B.behaviorOfUnambig_eq_zero hBempty]

/-! ## Section 7: δ-Locality and Proposition 2 -/

/-- A two-way automaton is `δ`-local (Definition 6) if every state `p` has all its outgoing
transitions in a single direction (`Dir.L` or `Dir.R`). -/
def IsDeltaLocal {K Q α : Type} (A : WeightedTwoWayAuto K Q α) : Prop :=
  ∀ p s₁ d₁ q₁ s₂ d₂ q₂, A.HasTrans p s₁ d₁ q₁ → A.HasTrans p s₂ d₂ q₂ → d₁ = d₂

/-- Canonical direction `δ(p)` for a state `p`: returns `.L` if `p` has any leftward outgoing
transition, and `.R` otherwise. In particular, every state with zero outgoing transitions lies in
`Q_+` (`Dir.R`). -/
noncomputable def stateDir {K Q α : Type} (A : WeightedTwoWayAuto K Q α) (p : Q) : Dir :=
  by
    classical
    exact if ∃ s q, A.HasTrans p s .L q then .L else .R

/-- For a `δ`-local automaton `A`, every outgoing transition from `p` has direction `stateDir A p`. -/
theorem IsDeltaLocal.hasTrans_dir_eq {K Q α : Type} {A : WeightedTwoWayAuto K Q α}
    (hL : IsDeltaLocal A) {p : Q} {s : TapeSym α} {d : Dir} {q : Q}
    (htr : A.HasTrans p s d q) : d = stateDir A p := by
  classical
  unfold stateDir
  split_ifs with h
  · obtain ⟨s', q', htr'⟩ := h
    exact hL p s d q s' .L q' htr htr'
  · cases d with
    | L => exfalso; exact h ⟨s, q, htr⟩
    | R => rfl

/-- If state `p` has zero outgoing transitions, then `stateDir A p = .R` (`p ∈ Q_+`). -/
theorem stateDir_no_outgoing {K Q α : Type} (A : WeightedTwoWayAuto K Q α) {p : Q}
    (hzero : ∀ s d q, ¬ A.HasTrans p s d q) : stateDir A p = .R := by
  classical
  unfold stateDir
  split_ifs with h
  · obtain ⟨s, q, htr⟩ := h
    exact absurd htr (hzero s .L q)
  · rfl

/-- Predicate selecting valid `(r, d)` copies in the `δ`-local split of `R`:
- states in `R_+` (`¬ hasLeftOut r`) get only `(r, .R)`,
- states in `R_-` (`hasLeftOut r ∧ ¬ hasRightOut r`) get only `(r, .L)`,
- mixed states in `P` (`hasLeftOut r ∧ hasRightOut r`) get both `(r, .R)` (`P_+`) and
  `(r, .L)` (`P_-`). -/
def isLocalStatePair {K R α : Type} (B : WeightedTwoWayAuto K R α) (x : R × Dir) : Prop :=
  match x.2 with
  | .R => (∃ s q, B.HasTrans x.1 s .R q) ∨ ¬ (∃ s q, B.HasTrans x.1 s .L q)
  | .L => ∃ s q, B.HasTrans x.1 s .L q

/-- State type `Q = R_+ ∪ R_- ∪ P_+ ∪ P_-` for the `δ`-local in-covering of `B`. -/
abbrev LocalState {K R α : Type} (B : WeightedTwoWayAuto K R α) :=
  { x : R × Dir // isLocalStatePair B x }

/-- Canonical projection `φ : LocalState B → R`. -/
def localProj {K R α : Type} {B : WeightedTwoWayAuto K R α} (x : LocalState B) : R :=
  x.1.1

section LocalInCovering

open Classical

/-- Constructs the `δ`-local two-way automaton `B'` over `LocalState B` (Proposition 2),
repairing the printed weight-morphism typo `F(φ̃(p))` to `F(φ̃(t))`. -/
noncomputable def localInCovering {K R α : Type} (B : WeightedTwoWayAuto K R α) :
    WeightedTwoWayAuto K (LocalState B) α where
  init := fun x => B.init x.1.1
  final := fun x =>
    if x.1.2 = .L ∧ (∃ s q, B.HasTrans x.1.1 s .R q) then none else B.final x.1.1
  trans := fun x s d y =>
    if d = x.1.2 then B.trans x.1.1 s d y.1.1 else none
  endmark_left_wf := fun x y => by
    split_ifs
    · exact B.endmark_left_wf x.1.1 y.1.1
    · rfl
  endmark_right_wf := fun x y => by
    split_ifs
    · exact B.endmark_right_wf x.1.1 y.1.1
    · rfl

/-- Helper showing `(r, .R)` belongs to `LocalState B` whenever `r` has a `.R` transition. -/
private theorem localState_R_of_hasTrans {K R α : Type} (B : WeightedTwoWayAuto K R α)
    {r s q : _} (htr : B.HasTrans r s .R q) : isLocalStatePair B (r, .R) :=
  Or.inl ⟨s, q, htr⟩

/-- Helper showing `(r, .L)` belongs to `LocalState B` whenever `r` has a `.L` transition. -/
private theorem localState_L_of_hasTrans {K R α : Type} (B : WeightedTwoWayAuto K R α)
    {r s q : _} (htr : B.HasTrans r s .L q) : isLocalStatePair B (r, .L) :=
  ⟨s, q, htr⟩

/-- Helper showing every `r : R` has at least one `LocalState B` preimage (putting dead states
with 0 outgoing transitions in `R_+`). -/
private theorem localProj_surjective {K R α : Type} (B : WeightedTwoWayAuto K R α) :
    Function.Surjective (localProj (B := B)) := by
  intro r
  by_cases hL : ∃ s q, B.HasTrans r s .L q
  · exact ⟨⟨(r, .L), hL⟩, rfl⟩
  · exact ⟨⟨(r, .R), Or.inr hL⟩, rfl⟩

/-- **Proposition 2:** Every two-way `K`-automaton `B` admits a `δ`-local in-covering
(`localInCovering B` over `LocalState B`), and states with zero outgoing transitions lie
strictly in `Q_+` (`Dir.R`). -/
theorem prop2_localInCovering {K R α : Type} (B : WeightedTwoWayAuto K R α) :
    IsDeltaLocal (localInCovering B) ∧
    IsInCovering (localInCovering B) B (localProj (B := B)) ∧
    (∀ x : LocalState B, (∀ s d y, ¬ (localInCovering B).HasTrans x s d y) →
      stateDir (localInCovering B) x = .R) := by
  have hdelta : IsDeltaLocal (localInCovering B) := by
    intro x s₁ d₁ y₁ s₂ d₂ y₂ h1 h2
    simp only [localInCovering, WeightedTwoWayAuto.HasTrans] at h1 h2
    split_ifs at h1 with hd1 <;> split_ifs at h2 with hd2
    · exact hd1.trans hd2.symm
    · simp at h2
    · simp at h1
    · simp at h1
  have hzero : ∀ x : LocalState B, (∀ s d y, ¬ (localInCovering B).HasTrans x s d y) →
      stateDir (localInCovering B) x = .R :=
    fun x hx => stateDir_no_outgoing (localInCovering B) hx
  refine ⟨hdelta, ?_, hzero⟩
  refine
    { init_eq := fun x _ => rfl
      final_eq := fun x hx => by
        simp only [localInCovering, WeightedTwoWayAuto.IsFinal] at hx
        split_ifs at hx with hP
        · simp at hx
        · simp [localInCovering, localProj, hP]
      trans_eq := fun x s d y htr => by
        simp only [localInCovering, WeightedTwoWayAuto.HasTrans] at htr
        split_ifs at htr with hd
        · simp [localInCovering, localProj, hd]
        · simp at htr
      surj_state := localProj_surjective B
      surj_init := fun r hr => by
        obtain ⟨x, hx⟩ := localProj_surjective B r
        dsimp [localProj] at hx
        exact ⟨x, by simpa [localInCovering, WeightedTwoWayAuto.IsInit, hx] using hr, hx⟩
      surj_final := fun r hr => by
        by_cases hR : ∃ s q, B.HasTrans r s .R q
        · refine ⟨⟨(r, .R), Or.inl hR⟩, ?_, rfl⟩
          simpa [localInCovering, WeightedTwoWayAuto.IsFinal] using hr
        · by_cases hL : ∃ s q, B.HasTrans r s .L q
          · refine ⟨⟨(r, .L), hL⟩, ?_, rfl⟩
            simpa [localInCovering, WeightedTwoWayAuto.IsFinal, hR] using hr
          · refine ⟨⟨(r, .R), Or.inr hL⟩, ?_, rfl⟩
            simpa [localInCovering, WeightedTwoWayAuto.IsFinal] using hr
      surj_trans := fun r₁ s d r₂ htr => by
        obtain ⟨y, hy⟩ := localProj_surjective B r₂
        dsimp [localProj] at hy
        cases d with
        | R =>
            refine ⟨⟨(r₁, .R), Or.inl ⟨s, r₂, htr⟩⟩, y, ?_, rfl, hy⟩
            simpa [localInCovering, WeightedTwoWayAuto.HasTrans, hy] using htr
        | L =>
            refine ⟨⟨(r₁, .L), ⟨s, r₂, htr⟩⟩, y, ?_, rfl, hy⟩
            simpa [localInCovering, WeightedTwoWayAuto.HasTrans, hy] using htr
      init_preimage := fun x hx => by
        simpa [localInCovering, WeightedTwoWayAuto.IsInit, localProj] using hx
      final_lift_unique := fun r hr => by
        by_cases hR : ∃ s q, B.HasTrans r s .R q
        · refine ⟨⟨(r, .R), Or.inl hR⟩, ⟨rfl, ?_⟩, ?_⟩
          · simpa [localInCovering, WeightedTwoWayAuto.IsFinal] using hr
          · rintro ⟨⟨r', d'⟩, hpair⟩ ⟨hr', hfin⟩
            dsimp [localProj] at hr'
            subst hr'
            cases d' with
            | R => rfl
            | L =>
                exfalso
                simp only [localInCovering, WeightedTwoWayAuto.IsFinal, true_and, hR,
                  ↓reduceIte] at hfin
                simp at hfin
        · by_cases hL : ∃ s q, B.HasTrans r s .L q
          · refine ⟨⟨(r, .L), hL⟩, ⟨rfl, ?_⟩, ?_⟩
            · simpa [localInCovering, WeightedTwoWayAuto.IsFinal, hR] using hr
            · rintro ⟨⟨r', d'⟩, hpair⟩ ⟨hr', hfin⟩
              dsimp [localProj] at hr'
              subst hr'
              cases d' with
              | L => rfl
              | R =>
                  exfalso
                  rcases hpair with hR' | hnL
                  · exact hR hR'
                  · exact hnL hL
          · refine ⟨⟨(r, .R), Or.inr hL⟩, ⟨rfl, ?_⟩, ?_⟩
            · simpa [localInCovering, WeightedTwoWayAuto.IsFinal] using hr
            · rintro ⟨⟨r', d'⟩, hpair⟩ ⟨hr', hfin⟩
              dsimp [localProj] at hr'
              subst hr'
              cases d' with
              | R => rfl
              | L => exact False.elim (hL hpair)
      trans_lift_unique := fun r₁ s d r₂ htr y hy => by
        dsimp [localProj] at hy
        subst hy
        cases d with
        | R =>
            refine ⟨⟨(r₁, .R), Or.inl ⟨s, y.1.1, htr⟩⟩, ⟨rfl, ?_⟩, ?_⟩
            · simpa [localInCovering, WeightedTwoWayAuto.HasTrans] using htr
            · rintro ⟨⟨r', d'⟩, hpair⟩ ⟨hr', htr'⟩
              dsimp [localProj] at hr'
              subst hr'
              cases d' with
              | R => rfl
              | L =>
                  simp only [localInCovering, WeightedTwoWayAuto.HasTrans] at htr'
                  simp at htr'
        | L =>
            refine ⟨⟨(r₁, .L), ⟨s, y.1.1, htr⟩⟩, ⟨rfl, ?_⟩, ?_⟩
            · simpa [localInCovering, WeightedTwoWayAuto.HasTrans] using htr
            · rintro ⟨⟨r', d'⟩, hpair⟩ ⟨hr', htr'⟩
              dsimp [localProj] at hr'
              subst hr'
              cases d' with
              | L => rfl
              | R =>
                  simp only [localInCovering, WeightedTwoWayAuto.HasTrans] at htr'
                  simp at htr' }

end LocalInCovering

/-! ## Section 8: Example 1 (`A₁`), Empty-Word Bounce Witness, and `NC3` Verification -/

/-- States `{p, q, r, s}` of Carnino–Lombardy's running tropical distance automaton `A₁`
(Figure 1, Example 1). -/
inductive Ex1State where
  -- State `p` (initial and final).
  | p
  -- State `q`.
  | q
  -- State `r`.
  | r
  -- State `s`.
  | s
  deriving DecidableEq, Repr

instance : Fintype Ex1State where
  elems := {.p, .q, .r, .s}
  complete x := by cases x <;> simp

/-- Example 1 (`A₁`) over alphabet `Bool` (`true = a`, `false = b`) and `TropicalNat`:
measures the lengths of odd-length blocks of `a` (`true`)! -/
def ex1Auto : WeightedTwoWayAuto TropicalNat Ex1State Bool where
  init
    | .p => some (.fin 0)
    | _ => none
  final
    | .p => some (.fin 0)
    | _ => none
  trans
    | .p, .sym false, .R, .p => some (.fin 0)
    | .p, .sym true,  .R, .q => some (.fin 0)
    | .q, .sym true,  .R, .p => some (.fin 0)
    | .q, .sym false, .L, .r => some (.fin 0)
    | .q, .rightEnd,  .L, .r => some (.fin 0)
    | .r, .sym true,  .L, .s => some (.fin 1)
    | .s, .sym true,  .L, .r => some (.fin 1)
    | .s, .sym false, .R, .q => some (.fin 0)
    | .s, .leftEnd,   .R, .q => some (.fin 0)
    | _, _, _, _ => none
  endmark_left_wf x y := by cases x <;> cases y <;> rfl
  endmark_right_wf x y := by cases x <;> cases y <;> rfl

/-- Example 2 run of `A₁` on `abaaba` (`[true, false, true, true, false, true]`): valid run of
tropical weight `2` (`fin 2`). -/
def ex2RunAbaaba : TwoWayRun ex1Auto [true, false, true, true, false, true] where
  configs :=
    [(.p, 1), (.q, 2), (.r, 1), (.s, 0), (.q, 1), (.p, 2), (.p, 3), (.q, 4),
     (.p, 5), (.p, 6), (.q, 7), (.r, 6), (.s, 5), (.q, 6), (.p, 7)]
  nonempty := by simp
  head_pos := rfl
  last_pos := rfl
  head_init := rfl
  last_final := rfl
  valid_steps j hj := by
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    · exact ⟨.R, rfl, rfl⟩
    · exact ⟨.L, ⟨by simp, rfl⟩, rfl⟩
    · exact ⟨.L, ⟨by simp, rfl⟩, rfl⟩
    · exact ⟨.R, rfl, rfl⟩
    · exact ⟨.R, rfl, rfl⟩
    · exact ⟨.R, rfl, rfl⟩
    · exact ⟨.R, rfl, rfl⟩
    · exact ⟨.R, rfl, rfl⟩
    · exact ⟨.R, rfl, rfl⟩
    · exact ⟨.R, rfl, rfl⟩
    · exact ⟨.L, ⟨by simp, rfl⟩, rfl⟩
    · exact ⟨.L, ⟨by simp, rfl⟩, rfl⟩
    · exact ⟨.R, rfl, rfl⟩
    · exact ⟨.R, rfl, rfl⟩
    · simp only [List.length_cons, List.length_nil] at hj
      omega

/-- Verification of Example 2: `ex2RunAbaaba.weight = TropicalNat.fin 2`. -/
theorem ex2RunAbaaba_weight : ex2RunAbaaba.weight = .fin 2 := by
  decide

/-- Empty-word bounce automaton (`[E2]`): accepts `w = []` both by `0`-step acceptance and via
`⊣ → ⊢ → ⊣` bounce (`30 + 300 = 330` in `ℕ` if distinct paths, or weight `2 * 3 * 5 * 11 = 330`). -/
def epsBounceAuto : WeightedTwoWayAuto ℕ (Fin 3) Bool where
  init
    | 0 => some 2
    | _ => none
  final
    | 2 => some 11
    | _ => none
  trans
    | 0, .rightEnd, .L, 1 => some 3
    | 1, .leftEnd,  .R, 2 => some 5
    | _, _, _, _ => none
  endmark_left_wf p q := by revert p q; decide
  endmark_right_wf p q := by revert p q; decide

/-- Valid `⊣ → ⊢ → ⊣` bounce run on the empty word `[]` (`[E2]`) with weight `2 * 3 * 5 * 11 = 330`. -/
def epsBounceRun : TwoWayRun epsBounceAuto [] where
  configs := [(0, 1), (1, 0), (2, 1)]
  nonempty := by simp
  head_pos := rfl
  last_pos := rfl
  head_init := by simp [epsBounceAuto, WeightedTwoWayAuto.IsInit]
  last_final := by simp [epsBounceAuto, WeightedTwoWayAuto.IsFinal]
  valid_steps j hj := by
    rcases j with _ | _ | j
    · exact ⟨.L, ⟨by simp, rfl⟩, by simp [epsBounceAuto, WeightedTwoWayAuto.HasTrans, tapeAt]⟩
    · exact ⟨.R, rfl, by simp [epsBounceAuto, WeightedTwoWayAuto.HasTrans, tapeAt]⟩
    · simp only [List.length_cons, List.length_nil] at hj
      omega

/-- Weight of `epsBounceRun` on `[]` equals `330`. -/
theorem epsBounceRun_weight : epsBounceRun.weight = 330 := by
  decide

/-- Negative Control `NC3` (`[E1]`): `((0, 1), (1, 2), (0, 1), (2, 2))` repeats `(0, 1)` at
indices `m = 0, n = 2`, so it is NOT reduced under `0 ≤ m < n ≤ k`, even though no pair with
`1 ≤ m < n ≤ k` repeats (falsifying the paper's `m ∈ [1, k]` typo). -/
def nc3OffByOneAuto : WeightedTwoWayAuto ℕ (Fin 3) Unit where
  init
    | 0 => some 1
    | _ => none
  final
    | 2 => some 1
    | _ => none
  trans
    | 0, .sym (), .R, 1 => some 1
    | 1, .rightEnd, .L, 0 => some 1
    | 0, .sym (), .R, 2 => some 1
    | _, _, _, _ => none
  endmark_left_wf p q := by revert p q; decide
  endmark_right_wf p q := by revert p q; decide

/-- Non-reduced run witnessing `NC3`: `(0, 1)` repeats at `m = 0` and `n = 2`. -/
def nc3WitnessRun : TwoWayRun nc3OffByOneAuto [()] where
  configs := [(0, 1), (1, 2), (0, 1), (2, 2)]
  nonempty := by simp
  head_pos := rfl
  last_pos := rfl
  head_init := by simp [nc3OffByOneAuto, WeightedTwoWayAuto.IsInit]
  last_final := by simp [nc3OffByOneAuto, WeightedTwoWayAuto.IsFinal]
  valid_steps j hj := by
    rcases j with _ | _ | _ | j
    · exact ⟨.R, rfl, by simp [nc3OffByOneAuto, WeightedTwoWayAuto.HasTrans, tapeAt]⟩
    · exact ⟨.L, ⟨by simp, rfl⟩, by simp [nc3OffByOneAuto, WeightedTwoWayAuto.HasTrans, tapeAt]⟩
    · exact ⟨.R, rfl, by simp [nc3OffByOneAuto, WeightedTwoWayAuto.HasTrans, tapeAt]⟩
    · simp only [List.length_cons, List.length_nil] at hj
      omega

/-- `nc3WitnessRun` fails repaired `IsReduced` (because `m = 0, n = 2` repeats `(0, 1)`), while
no repeat exists with `1 ≤ m < n ≤ 3`. -/
theorem nc3_falsifies_one_based_circuit :
    ¬ nc3WitnessRun.IsReduced ∧
    (∀ m n : ℕ, 1 ≤ m → ∀ (hmn : m < n) (hn : n < nc3WitnessRun.configs.length),
      nc3WitnessRun.configs[m]'(Nat.lt_trans hmn hn) ≠ nc3WitnessRun.configs[n]'hn) := by
  constructor
  · intro hred
    have := (nc3WitnessRun.isReduced_iff_no_circuit.mp hred) 0 2 (by omega) (by decide)
    exact this rfl
  · intro m n hm1 hmn hn
    have hlen : nc3WitnessRun.configs.length = 4 := rfl
    have hm_cases : m = 1 ∨ m = 2 := by omega
    rcases hm_cases with rfl | rfl
    · have hn_cases : n = 2 ∨ n = 3 := by omega
      rcases hn_cases with rfl | rfl <;> simp [nc3WitnessRun]
    · have hn3 : n = 3 := by omega
      subst hn3
      simp [nc3WitnessRun]

end PNP.CarninoL14
