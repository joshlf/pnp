/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.FM71BoolMatrixAndClosureCore
import PNP.FM71CircuitAndComplexityTheorem
import PNP.HK71TwoByTwoRankSevenTheorem

/-!
# Tropical `(min, +)` Semiring, Subtraction-Free Circuits, and Exact `Ω(n³)` Lower Bound

This module formalizes the tropical `(min, +)` semiring, subtraction-free tropical circuits,
and the exact `n³` addition / `n³ - n²` minimum lower bound of Kerr (1970), Pratt (1975),
Paterson (*TCS* 1975, `doi:10.1016/0304-3975(75)90009-2`), Schnorr (*TCS* 1976,
`doi:10.1016/0304-3975(76)90083-9`), and Jukna (*TOCS* 2015, `doi:10.1007/s00224-014-9574-4`):

1. **Tropical `(min, +)` Semiring (`TropInt`) & Matrix Multiplication (`tropMatMul`):**
   - `TropInt` models `ℤ ∪ {+∞}` with `tropAdd = min` (identity `+∞`), `tropMul = +`
     (identity `0`, annihilator `+∞`), and entrywise order `tropLe`.
   - Proves associativity, commutativity, idempotence (`min a a = a`), distributivity,
     monotonicity, non-cancellativity / lack of additive inverses, and exact walk-power
     stabilization (`tropWalkWeight`, `tropMatPow`, `tropAPSP`).
   - Bridges Boolean matrix multiplication (`FM71.bmmMul`) to `tropMatMul` via `boolToTrop`.
2. **Subtraction-Free Tropical Circuits & Exact `Ω(n³)` Lower Bounds:**
   - **Extended `(min, +)` Circuits (`TropCirc` over `ℤ ∪ {+∞}`):** Every acyclic circuit
     computing `tropMatMul r p q` projects via the semiring homomorphism
     `isFinite : TropInt → Bool` to a monotone Boolean circuit `FM71.MonoCirc r p q` with the
     exact same gate counts, yielding `r * p * q ≤ C.plusCount` and (for `p ≥ 1`)
     `r * q * (p - 1) ≤ C.minCount`, attaining equality at `schoolbookTropCirc`.
   - **Finite-Only `(min, +)` Circuits (`FinTropCirc` over pure `ℤ`):** Even when circuits
     only evaluate on finite integer inputs and use arbitrary positive or negative constants,
     choosing scale `M = P_max + N_max + 1` yields a sound monotone Boolean projection
     (`finTrop_scale_hom`), proving `r * p * q ≤ C.plusCount` and `r * q * (p - 1) ≤ C.minCount`.
3. **Explicit Contrast with Ring-Subtraction / Strassen (`FM71`, `HK71`):**
   - Contrasts the `n³` tropical non-subtraction barrier against `FM71.bmm_via_int_matmul`
     (ring subtraction over `ℤ`), `FM71.fm71_monotone_bmm_requires_n_cubed_and`,
     `FM71.fm71_monotone_vs_nonmonotone_separation`, and
     `HK71TwoByTwoRankSevenTheorem.hk71_strassen69_two_by_two_exact_rank` (`R(⟨2, 2, 2⟩) = 7 < 8`),
     with kernel-checked `decide` witnesses.
-/

namespace PNP.TropicalSemiring

open PNP.FM71

/-! ## Section 1: The Tropical `(min, +)` Semiring Over `ℤ ∪ {+∞}` -/

/-- Elements of the integer tropical `(min, +)` semiring `ℤ ∪ {+∞}`. -/
inductive TropInt where
  -- A finite integer weight `val : ℤ`.
  | finite (val : ℤ)
  -- Tropical additive identity `+∞` (absence of an edge).
  | top
  deriving DecidableEq, Repr

/-- Tropical additive identity `0_trop = +∞`. -/
def tropZero : TropInt := .top

/-- Tropical multiplicative identity `1_trop = 0`. -/
def tropOne : TropInt := .finite 0

/-- Boolean decidable order `a ≤ b` on `TropInt` (`finite x ≤ finite y ↔ x ≤ y`, `_ ≤ top`). -/
def tropLeBool : TropInt → TropInt → Bool
  | _, .top => true
  | .top, .finite _ => false
  | .finite x, .finite y => decide (x ≤ y)

/-- Propositional order `a ≤ b` on `TropInt`. -/
def tropLe (a b : TropInt) : Prop := tropLeBool a b = true

instance : DecidableRel tropLe := fun a b => inferInstanceAs (Decidable (tropLeBool a b = true))

/-- Tropical addition `a ⊕ b = min a b`. -/
def tropAdd : TropInt → TropInt → TropInt
  | .top, b => b
  | a, .top => a
  | .finite x, .finite y => .finite (min x y)

/-- Tropical multiplication `a ⊙ b = a + b` (`+∞` absorbs). -/
def tropMul : TropInt → TropInt → TropInt
  | .top, _ => .top
  | _, .top => .top
  | .finite x, .finite y => .finite (x + y)

/-- Support homomorphism `isFinite : TropInt → Bool`, mapping `finite _` to `true` and `top` to `false`. -/
def isFinite : TropInt → Bool
  | .finite _ => true
  | .top => false

/-- Characterization of `tropLe` on finite elements. -/
@[simp] theorem tropLe_finite_iff (x y : ℤ) : tropLe (.finite x) (.finite y) ↔ x ≤ y := by
  simp [tropLe, tropLeBool]

/-- Every `TropInt` element is `≤ top`. -/
@[simp] theorem tropLe_top (a : TropInt) : tropLe a .top := by
  cases a <;> rfl

/-- `top ≤ a` holds iff `a = top`. -/
@[simp] theorem top_tropLe_iff (a : TropInt) : tropLe .top a ↔ a = .top := by
  cases a <;> simp [tropLe, tropLeBool]

/-- Reflexivity of `tropLe`. -/
theorem tropLe_refl (a : TropInt) : tropLe a a := by
  cases a <;> simp [tropLe, tropLeBool]

/-- Transitivity of `tropLe`. -/
theorem tropLe_trans {a b c : TropInt} (hab : tropLe a b) (hbc : tropLe b c) : tropLe a c := by
  cases a <;> cases b <;> cases c <;> simp_all [tropLe, tropLeBool]
  omega

/-- Antisymmetry of `tropLe`. -/
theorem tropLe_antisymm {a b : TropInt} (hab : tropLe a b) (hba : tropLe b a) : a = b := by
  cases a <;> cases b <;> simp_all [tropLe, tropLeBool]
  omega

/-- Totality of `tropLe`. -/
theorem tropLe_total (a b : TropInt) : tropLe a b ∨ tropLe b a := by
  cases a with
  | top => right; exact tropLe_top _
  | finite x =>
    cases b with
    | top => left; exact tropLe_top _
    | finite y => simp only [tropLe_finite_iff]; omega

/-- Commutativity of `tropAdd`. -/
theorem tropAdd_comm (a b : TropInt) : tropAdd a b = tropAdd b a := by
  cases a <;> cases b <;> simp [tropAdd, min_comm]

/-- Associativity of `tropAdd`. -/
theorem tropAdd_assoc (a b c : TropInt) : tropAdd (tropAdd a b) c = tropAdd a (tropAdd b c) := by
  cases a <;> cases b <;> cases c <;> simp [tropAdd, min_assoc]

/-- Right identity `a ⊕ +∞ = a`. -/
@[simp] theorem tropAdd_top (a : TropInt) : tropAdd a .top = a := by
  cases a <;> rfl

/-- Left identity `+∞ ⊕ a = a`. -/
@[simp] theorem top_tropAdd (a : TropInt) : tropAdd .top a = a := by
  cases a <;> rfl

/-- Additive idempotence `min a a = a`. -/
@[simp] theorem tropAdd_idem (a : TropInt) : tropAdd a a = a := by
  cases a <;> simp [tropAdd]

/-- `tropAdd a b ≤ a`. -/
theorem tropAdd_le_left (a b : TropInt) : tropLe (tropAdd a b) a := by
  cases a <;> cases b <;> simp [tropAdd, tropLe, tropLeBool]

/-- `tropAdd a b ≤ b`. -/
theorem tropAdd_le_right (a b : TropInt) : tropLe (tropAdd a b) b := by
  cases a <;> cases b <;> simp [tropAdd, tropLe, tropLeBool]

/-- Greatest lower bound property of `tropAdd`: `c ≤ min a b ↔ c ≤ a ∧ c ≤ b`. -/
theorem tropLe_tropAdd_iff (c a b : TropInt) :
    tropLe c (tropAdd a b) ↔ tropLe c a ∧ tropLe c b := by
  cases a <;> cases b <;> cases c <;> simp [tropAdd, tropLe, tropLeBool]

/-- Universal upper characterization of `tropAdd`: `min a b ≤ c ↔ a ≤ c ∨ b ≤ c`. -/
theorem tropAdd_le_iff (a b c : TropInt) :
    tropLe (tropAdd a b) c ↔ tropLe a c ∨ tropLe b c := by
  cases a <;> cases b <;> cases c <;> simp [tropAdd, tropLe, tropLeBool]

/-- Monotonicity of `tropAdd`. -/
theorem tropAdd_mono {a₁ a₂ b₁ b₂ : TropInt} (ha : tropLe a₁ a₂) (hb : tropLe b₁ b₂) :
    tropLe (tropAdd a₁ b₁) (tropAdd a₂ b₂) :=
  (tropLe_tropAdd_iff _ _ _).mpr
    ⟨tropLe_trans (tropAdd_le_left a₁ b₁) ha, tropLe_trans (tropAdd_le_right a₁ b₁) hb⟩

/-- Commutativity of `tropMul`. -/
theorem tropMul_comm (a b : TropInt) : tropMul a b = tropMul b a := by
  cases a <;> cases b <;> simp [tropMul, add_comm]

/-- Associativity of `tropMul`. -/
theorem tropMul_assoc (a b c : TropInt) : tropMul (tropMul a b) c = tropMul a (tropMul b c) := by
  cases a <;> cases b <;> cases c <;> simp [tropMul, add_assoc]

/-- Right multiplicative identity `a ⊙ 0 = a`. -/
@[simp] theorem tropMul_one (a : TropInt) : tropMul a tropOne = a := by
  cases a <;> simp [tropMul, tropOne]

/-- Left multiplicative identity `0 ⊙ a = a`. -/
@[simp] theorem one_tropMul (a : TropInt) : tropMul tropOne a = a := by
  cases a <;> simp [tropMul, tropOne]

/-- Right absorbing element `a ⊙ +∞ = +∞`. -/
@[simp] theorem tropMul_top (a : TropInt) : tropMul a .top = .top := by
  cases a <;> rfl

/-- Left absorbing element `+∞ ⊙ a = +∞`. -/
@[simp] theorem top_tropMul (a : TropInt) : tropMul .top a = .top := by
  cases a <;> rfl

/-- Left distributivity `a ⊙ (b ⊕ c) = (a ⊙ b) ⊕ (a ⊙ c)`. -/
theorem tropMul_tropAdd (a b c : TropInt) :
    tropMul a (tropAdd b c) = tropAdd (tropMul a b) (tropMul a c) := by
  cases a with
  | top => simp
  | finite x =>
    cases b <;> cases c <;> simp [tropAdd, tropMul]

/-- Right distributivity `(a ⊕ b) ⊙ c = (a ⊙ c) ⊕ (b ⊙ c)`. -/
theorem tropAdd_tropMul (a b c : TropInt) :
    tropMul (tropAdd a b) c = tropAdd (tropMul a c) (tropMul b c) := by
  rw [tropMul_comm, tropMul_tropAdd, tropMul_comm a c, tropMul_comm b c]

/-- Monotonicity of `tropMul`. -/
theorem tropMul_mono {a₁ a₂ b₁ b₂ : TropInt} (ha : tropLe a₁ a₂) (hb : tropLe b₁ b₂) :
    tropLe (tropMul a₁ b₁) (tropMul a₂ b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all [tropMul, tropLe, tropLeBool]
  omega

/-- `isFinite` is a semiring homomorphism from `(TropInt, tropAdd, tropMul)` to `(Bool, ||, &&)`. -/
theorem isFinite_tropAdd (a b : TropInt) : isFinite (tropAdd a b) = (isFinite a || isFinite b) := by
  cases a <;> cases b <;> rfl

/-- `isFinite` maps tropical multiplication (`+`) to Boolean conjunction (`&&`). -/
theorem isFinite_tropMul (a b : TropInt) : isFinite (tropMul a b) = (isFinite a && isFinite b) := by
  cases a <;> cases b <;> rfl

/-- Non-existence of tropical additive inverses: no finite element has an additive inverse for `min`. -/
theorem trop_no_additive_inverse (x : ℤ) : ¬∃ y : TropInt, tropAdd (.finite x) y = tropZero := by
  rintro ⟨y, hy⟩
  cases y <;> simp [tropAdd, tropZero] at hy

/-- Non-cancellativity of tropical addition: `min 0 1 = min 0 2` even though `1 ≠ 2`. -/
theorem trop_add_not_cancellative :
    tropAdd (.finite 0) (.finite 1) = tropAdd (.finite 0) (.finite 2) ∧
      (TropInt.finite 1) ≠ (TropInt.finite 2) := by
  decide

/-! ## Section 2: Tropical Matrix Multiplication and Boolean Bridge -/

/-- Rectangular `m × n` matrix over `TropInt`. -/
abbrev TropRect (m n : ℕ) := Fin m → Fin n → TropInt

/-- Square `n × n` matrix over `TropInt`. -/
abbrev TropMat (n : ℕ) := TropRect n n

/-- Tropical `n × n` identity matrix (`0` on the diagonal, `+∞` off-diagonal). -/
def tropId (n : ℕ) : TropMat n := fun i j => if i = j then tropOne else tropZero

/-- Computable tropical `(min, +)` matrix product `(A ⊙ B)_{i,j} = min_k (A_{i,k} + B_{k,j})`. -/
def tropMatMul {r p q : ℕ} (A : TropRect r p) (B : TropRect p q) : TropRect r q :=
  fun i j => (List.finRange p).foldl (fun acc k => tropAdd acc (tropMul (A i k) (B k j))) .top

/-- Entrywise tropical matrix order `A ≤ B`. -/
def tropMatLe {m n : ℕ} (A B : TropRect m n) : Prop :=
  ∀ i j, tropLe (A i j) (B i j)

private theorem foldl_tropAdd_init {α : Type*} (f : α → TropInt) :
    ∀ (xs : List α) (init : TropInt),
      xs.foldl (fun acc k => tropAdd acc (f k)) init =
        tropAdd init (xs.foldl (fun acc k => tropAdd acc (f k)) .top)
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, top_tropAdd]
    rw [foldl_tropAdd_init f xs (tropAdd init (f x)),
      foldl_tropAdd_init f xs (f x), tropAdd_assoc]

private theorem foldl_tropAdd_le_iff {α : Type*} (f : α → TropInt) (c : TropInt) :
    ∀ (xs : List α) (init : TropInt),
      tropLe (xs.foldl (fun acc k => tropAdd acc (f k)) init) c ↔
        tropLe init c ∨ ∃ x ∈ xs, tropLe (f x) c
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, List.mem_cons]
    rw [foldl_tropAdd_le_iff f c xs (tropAdd init (f x)), tropAdd_le_iff]
    constructor
    · rintro ((hinit | hx) | ⟨y, hy, hfy⟩)
      · exact Or.inl hinit
      · exact Or.inr ⟨x, Or.inl rfl, hx⟩
      · exact Or.inr ⟨y, Or.inr hy, hfy⟩
    · rintro (hinit | ⟨y, rfl | hy, hfy⟩)
      · exact Or.inl (Or.inl hinit)
      · exact Or.inl (Or.inr hfy)
      · exact Or.inr ⟨y, hy, hfy⟩

private theorem le_foldl_tropAdd_iff {α : Type*} (f : α → TropInt) (c : TropInt) :
    ∀ (xs : List α) (init : TropInt),
      tropLe c (xs.foldl (fun acc k => tropAdd acc (f k)) init) ↔
        tropLe c init ∧ ∀ x ∈ xs, tropLe c (f x)
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, List.mem_cons]
    rw [le_foldl_tropAdd_iff f c xs (tropAdd init (f x)), tropLe_tropAdd_iff]
    constructor
    · rintro ⟨⟨hinit, hx⟩, hrest⟩
      refine ⟨hinit, fun y hy => ?_⟩
      rcases hy with rfl | hy
      · exact hx
      · exact hrest y hy
    · rintro ⟨hinit, hall⟩
      exact ⟨⟨hinit, hall x (Or.inl rfl)⟩, fun y hy => hall y (Or.inr hy)⟩

/-- Upper-bound characterization: `(A ⊙ B)_{i,j} ≤ c ↔ ∃ k, A_{i,k} + B_{k,j} ≤ c`
when `c` is finite (or `c = +∞`, where `top_tropLe_iff` applies). -/
theorem tropMatMul_le_iff {r p q : ℕ} (A : TropRect r p) (B : TropRect p q)
    (i : Fin r) (j : Fin q) {z : ℤ} :
    tropLe (tropMatMul A B i j) (.finite z) ↔
      ∃ k : Fin p, tropLe (tropMul (A i k) (B k j)) (.finite z) := by
  unfold tropMatMul
  rw [foldl_tropAdd_le_iff]
  simp [List.mem_finRange, tropLe, tropLeBool]

/-- Lower-bound characterization: `c ≤ (A ⊙ B)_{i,j} ↔ ∀ k, c ≤ A_{i,k} + B_{k,j}`. -/
theorem tropLe_tropMatMul_iff {r p q : ℕ} (A : TropRect r p) (B : TropRect p q)
    (i : Fin r) (j : Fin q) (c : TropInt) :
    tropLe c (tropMatMul A B i j) ↔ ∀ k : Fin p, tropLe c (tropMul (A i k) (B k j)) := by
  unfold tropMatMul
  rw [le_foldl_tropAdd_iff]
  simp [List.mem_finRange]

/-- Every index `k : Fin p` upper-bounds `(A ⊙ B)_{i,j} ≤ A_{i,k} + B_{k,j}`. -/
theorem tropMatMul_le_entry {r p q : ℕ} (A : TropRect r p) (B : TropRect p q)
    (i : Fin r) (j : Fin q) (k : Fin p) :
    tropLe (tropMatMul A B i j) (tropMul (A i k) (B k j)) :=
  (tropLe_tropMatMul_iff A B i j (tropMatMul A B i j)).mp (tropLe_refl _) k

/-- Exact attainability: if `(A ⊙ B)_{i,j}` is finite, some witness `k` attains it. -/
theorem tropMatMul_exists_witness {r p q : ℕ} (A : TropRect r p) (B : TropRect p q)
    (i : Fin r) (j : Fin q) {z : ℤ} (hz : tropMatMul A B i j = .finite z) :
    ∃ k : Fin p, tropMul (A i k) (B k j) = .finite z := by
  have hle : tropLe (tropMatMul A B i j) (.finite z) := by rw [hz]; exact tropLe_refl _
  obtain ⟨k, hk⟩ := (tropMatMul_le_iff A B i j).mp hle
  have hge := tropMatMul_le_entry A B i j k
  rw [hz] at hge
  exact ⟨k, tropLe_antisymm hk hge⟩

/-- Monotonicity of `tropMatMul`. -/
theorem tropMatMul_mono {r p q : ℕ} {A₁ A₂ : TropRect r p} {B₁ B₂ : TropRect p q}
    (hA : tropMatLe A₁ A₂) (hB : tropMatLe B₁ B₂) :
    tropMatLe (tropMatMul A₁ B₁) (tropMatMul A₂ B₂) := by
  intro i j
  rw [tropLe_tropMatMul_iff]
  intro k
  exact tropLe_trans (tropMatMul_le_entry A₁ B₁ i j k) (tropMul_mono (hA i k) (hB k j))

/-- Embedding of Boolean values into `TropInt`: `true ↦ 0` (`tropOne`), `false ↦ +∞` (`tropZero`). -/
def boolToTrop (b : Bool) : TropInt := if b then .finite 0 else .top

/-- Entrywise embedding of a Boolean matrix into `TropInt`. -/
def matToTrop {m n : ℕ} (A : BoolRect m n) : TropRect m n := fun i j => boolToTrop (A i j)

/-- `isFinite` recovers `b` from `boolToTrop b`. -/
@[simp] theorem isFinite_boolToTrop (b : Bool) : isFinite (boolToTrop b) = b := by
  cases b <;> rfl

/-- Exact Boolean-to-Tropical reduction: `isFinite ((matToTrop A ⊙ matToTrop B)_{i,j}) = (A ⊗ B)_{i,j}`. -/
theorem isFinite_tropMatMul_boolToTrop {r p q : ℕ} (A : BoolRect r p) (B : BoolRect p q)
    (i : Fin r) (j : Fin q) :
    isFinite (tropMatMul (matToTrop A) (matToTrop B) i j) = bmmMul A B i j := by
  cases h : bmmMul A B i j with
  | true =>
    obtain ⟨k, hA, hB⟩ := (bmmMul_iff A B i j).mp h
    have hle : tropLe (tropMatMul (matToTrop A) (matToTrop B) i j) (.finite 0) :=
      (tropMatMul_le_iff _ _ i j).mpr ⟨k, by simp [matToTrop, boolToTrop, hA, hB, tropMul]⟩
    have hge : tropLe (.finite 0) (tropMatMul (matToTrop A) (matToTrop B) i j) := by
      rw [tropLe_tropMatMul_iff]
      intro k'
      cases ha : A i k' <;> cases hb : B k' j <;>
        simp [matToTrop, boolToTrop, tropMul, tropLe, tropLeBool, ha, hb]
    rw [tropLe_antisymm hle hge]; rfl
  | false =>
    have htop : tropLe .top (tropMatMul (matToTrop A) (matToTrop B) i j) := by
      rw [tropLe_tropMatMul_iff]
      intro k
      have hk : ¬(A i k = true ∧ B k j = true) := fun ⟨ha, hb⟩ => by
        have hm := (bmmMul_iff A B i j).mpr ⟨k, ha, hb⟩; rw [h] at hm; cases hm
      cases ha : A i k <;> cases hb : B k j
      · simp [matToTrop, boolToTrop, tropMul, ha, hb]
      · simp [matToTrop, boolToTrop, tropMul, ha, hb]
      · simp [matToTrop, boolToTrop, tropMul, ha, hb]
      · exact absurd ⟨ha, hb⟩ hk
    rw [(top_tropLe_iff _).mp htop]; rfl

/-- Walk weight in a weighted graph `W : TropMat n` starting at `i` along vertex list `vs`. -/
def tropWalkWeight {n : ℕ} (W : TropMat n) : Fin n → List (Fin n) → TropInt
  | _, [] => tropOne
  | i, v :: vs => tropMul (W i v) (tropWalkWeight W v vs)

/-- Iterated tropical matrix power `W^k`. -/
def tropMatPow {n : ℕ} (W : TropMat n) : ℕ → TropMat n
  | 0 => tropId n
  | k + 1 => tropMatMul W (tropMatPow W k)

/-- All-pairs shortest-path closure `APSP(W) = (I ⊕ W)^{n - 1}` (entrywise min over `0..n`). -/
def tropAPSP {n : ℕ} (W : TropMat n) : TropMat n :=
  tropMatPow (fun i j => tropAdd (tropId n i j) (W i j)) n

/-! ## Section 3: Subtraction-Free Tropical Circuits (`TropCirc`) Over `ℤ ∪ {+∞}` -/

/-- Acyclic gate in a subtraction-free `(min, +)` circuit over `TropInt`. -/
inductive TropGate (r p q : ℕ) where
  -- Input entry `A[i, k]`.
  | inputA (i : Fin r) (k : Fin p)
  -- Input entry `B[k, j]`.
  | inputB (k : Fin p) (j : Fin q)
  -- Constant tropical scalar `c : TropInt`.
  | const (c : TropInt)
  -- Tropical addition `min(u, v)` (`u, v < t`).
  | add (u v : ℕ)
  -- Tropical multiplication `u + v` (`u, v < t`; no subtraction).
  | mul (u v : ℕ)
  deriving DecidableEq, Repr

/-- Acyclic gate-by-gate evaluation of a `TropGate` list on matrices `A, B`. -/
def evalTropGate {r p q : ℕ} (gates : List (TropGate r p q))
    (A : TropRect r p) (B : TropRect p q) : ℕ → TropInt
  | t =>
    match gates[t]? with
    | none => .top
    | some (.inputA i k) => A i k
    | some (.inputB k j) => B k j
    | some (.const c) => c
    | some (.add u v) =>
      if _hu : u < t then
        if _hv : v < t then
          tropAdd (evalTropGate gates A B u) (evalTropGate gates A B v)
        else .top
      else .top
    | some (.mul u v) =>
      if _hu : u < t then
        if _hv : v < t then
          tropMul (evalTropGate gates A B u) (evalTropGate gates A B v)
        else .top
      else .top
termination_by t => t

/-- Complete subtraction-free tropical circuit computing an `r × q` matrix from `r × p` and `p × q`. -/
structure TropCirc (r p q : ℕ) where
  -- Topologically ordered list of tropical gates.
  gates : List (TropGate r p q)
  -- Output wire index for each `(i, j) : Fin r × Fin q`.
  out : Fin r → Fin q → ℕ
  -- Every output wire index lies inside `gates`.
  out_lt : ∀ i j, out i j < gates.length

/-- Number of tropical `min` (`add`) gates in a `TropCirc`. -/
def TropCirc.minCount {r p q : ℕ} (C : TropCirc r p q) : ℕ :=
  C.gates.countP fun | .add _ _ => true | _ => false

/-- Number of tropical `+` (`mul`) gates in a `TropCirc`. -/
def TropCirc.plusCount {r p q : ℕ} (C : TropCirc r p q) : ℕ :=
  C.gates.countP fun | .mul _ _ => true | _ => false

/-- Specification that `C : TropCirc r p q` computes `tropMatMul A B` for all `A, B`. -/
def TropCirc.ComputesTropMatMul {r p q : ℕ} (C : TropCirc r p q) : Prop :=
  ∀ (A : TropRect r p) (B : TropRect p q) (i : Fin r) (j : Fin q),
    evalTropGate C.gates A B (C.out i j) = tropMatMul A B i j

/-- Support homomorphism projecting `TropGate` to `FM71.MonoGate`. -/
def tropGateToMono {r p q : ℕ} : TropGate r p q → MonoGate r p q
  | .inputA i k => .inputA i k
  | .inputB k j => .inputB k j
  | .const c => .const (isFinite c)
  | .add u v => .or u v
  | .mul u v => .and u v

/-- Support projection of a `TropCirc` to a `FM71.MonoCirc`. -/
def tropToMonoCirc {r p q : ℕ} (C : TropCirc r p q) : MonoCirc r p q where
  gates := C.gates.map tropGateToMono
  out := C.out
  out_lt := fun i j => by rw [List.length_map]; exact C.out_lt i j

/-- `tropToMonoCirc` preserves `plusCount = andCount`. -/
theorem tropToMonoCirc_andCount {r p q : ℕ} (C : TropCirc r p q) :
    (tropToMonoCirc C).andCount = C.plusCount := by
  unfold MonoCirc.andCount TropCirc.plusCount tropToMonoCirc
  dsimp only
  induction C.gates with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.countP_cons]
    cases g <;> simp [tropGateToMono, ih]

/-- `tropToMonoCirc` preserves `minCount = orCount`. -/
theorem tropToMonoCirc_orCount {r p q : ℕ} (C : TropCirc r p q) :
    (tropToMonoCirc C).orCount = C.minCount := by
  unfold MonoCirc.orCount TropCirc.minCount tropToMonoCirc
  dsimp only
  induction C.gates with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.countP_cons]
    cases g <;> simp [tropGateToMono, ih]

/-- Homomorphism invariant: `isFinite` commutes with gate evaluation. -/
theorem isFinite_evalTropGate {r p q : ℕ} (gates : List (TropGate r p q))
    (A : BoolRect r p) (B : BoolRect p q) :
    ∀ t : ℕ, isFinite (evalTropGate gates (matToTrop A) (matToTrop B) t) =
      evalMonoGate (gates.map tropGateToMono) A B t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [evalTropGate, evalMonoGate, List.getElem?_map]
    cases hg : gates[t]? with
    | none => rfl
    | some g =>
      cases g with
      | inputA i k => simp [tropGateToMono, matToTrop]
      | inputB k j => simp [tropGateToMono, matToTrop]
      | const c => simp [tropGateToMono]
      | add u v =>
        simp only [Option.map_some, tropGateToMono]
        split_ifs with hu hv
        · rw [isFinite_tropAdd, ih u hu, ih v hv]
        · simp [isFinite]
        · simp [isFinite]
      | mul u v =>
        simp only [Option.map_some, tropGateToMono]
        split_ifs with hu hv
        · rw [isFinite_tropMul, ih u hu, ih v hv]
        · simp [isFinite]
        · simp [isFinite]

/-- Any `TropCirc` computing `tropMatMul` projects to a `MonoCirc` computing `bmmMul`. -/
theorem tropToMonoCirc_computesBmm {r p q : ℕ} (C : TropCirc r p q)
    (h : C.ComputesTropMatMul) : (tropToMonoCirc C).ComputesBmm := by
  intro A B i j
  change evalMonoGate (C.gates.map tropGateToMono) A B (C.out i j) = bmmMul A B i j
  rw [← isFinite_evalTropGate C.gates A B (C.out i j), h (matToTrop A) (matToTrop B) i j]
  exact isFinite_tropMatMul_boolToTrop A B i j

/-- **Kerr '70 / Paterson '75 / Schnorr '76 / Jukna '15 Rectangular Tropical `+` Lower Bound:**
Every subtraction-free `(min, +)` circuit computing `r × p` times `p × q` tropical matrix
multiplication requires at least `r * p * q` tropical `+` gates. -/
theorem trop_rect_plus_lb (r p q : ℕ) (C : TropCirc r p q) (h : C.ComputesTropMatMul) :
    r * p * q ≤ C.plusCount := by
  rw [← tropToMonoCirc_andCount C]
  exact fm71_monotone_bmm_rect_and_lb r p q (tropToMonoCirc C) (tropToMonoCirc_computesBmm C h)

/-- **Paterson '75 / Schnorr '76 / Jukna '15 Rectangular Tropical `min` Lower Bound:**
For `p ≥ 1`, every subtraction-free `(min, +)` circuit computing `r × p × q` tropical matrix
multiplication requires at least `r * q * (p - 1)` `min` gates. -/
theorem trop_rect_min_lb (r p q : ℕ) (hp : 1 ≤ p) (C : TropCirc r p q) (h : C.ComputesTropMatMul) :
    r * q * (p - 1) ≤ C.minCount := by
  rw [← tropToMonoCirc_orCount C]
  exact fm71_monotone_bmm_rect_or_lb r p q hp (tropToMonoCirc C) (tropToMonoCirc_computesBmm C h)

/-- **Square Tropical `(min, +)` Exact Lower Bound (`n³` `+` and `n³ - n²` `min`):**
Every subtraction-free `(min, +)` circuit computing `n × n` tropical matrix multiplication
requires at least `n ^ 3` tropical `+` gates and (for `n ≥ 1`) at least `n ^ 2 * (n - 1)`
`min` gates (`2 * n ^ 3 - n ^ 2` binary gates in total). -/
theorem trop_square_cubic_lb (n : ℕ) (C : TropCirc n n n) (h : C.ComputesTropMatMul) :
    n ^ 3 ≤ C.plusCount ∧ (1 ≤ n → n ^ 2 * (n - 1) ≤ C.minCount) := by
  refine ⟨?_, fun hn => ?_⟩
  · have h1 := trop_rect_plus_lb n n n C h
    have hpow : n ^ 3 = n * n * n := by ring
    omega
  · have h1 := trop_rect_min_lb n n n hn C h
    have hpow : n ^ 2 = n * n := by ring
    rw [hpow]; exact h1

/-! ### Explicit Schoolbook Tropical Upper Bound Matching the Lower Bound Exactly -/

private def schoolbookEntryGates (r p q : ℕ) (base : ℕ) (i : Fin r) (j : Fin q) :
    ℕ → List (TropGate r p q)
  | 0 => []
  | 1 =>
    if hp : 0 < p then [.inputA i ⟨0, hp⟩, .inputB ⟨0, hp⟩ j, .mul base (base + 1)] else []
  | t + 2 =>
    let prev := schoolbookEntryGates r p q base i j (t + 1)
    let acc := base + prev.length - 1
    let aIdx := base + prev.length
    let bIdx := aIdx + 1
    let mIdx := bIdx + 1
    if h : t + 1 < p then
      prev ++ [.inputA i ⟨t + 1, h⟩, .inputB ⟨t + 1, h⟩ j, .mul aIdx bIdx, .add acc mIdx]
    else prev

private theorem evalTropGate_append_left {r p q : ℕ} (g₁ g₂ : List (TropGate r p q))
    (A : TropRect r p) (B : TropRect p q) :
    ∀ t : ℕ, t < g₁.length → evalTropGate (g₁ ++ g₂) A B t = evalTropGate g₁ A B t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    have hget : (g₁ ++ g₂)[t]? = g₁[t]? := List.getElem?_append_left ht
    rw [evalTropGate, evalTropGate, hget]
    cases hg : g₁[t]? with
    | none => rfl
    | some gate =>
      cases gate with
      | inputA i k => rfl
      | inputB k j => rfl
      | const c => rfl
      | add u v =>
        by_cases huv : u < t ∧ v < t
        · obtain ⟨hu, hv⟩ := huv
          simp only [hu, hv, ih u hu (by omega), ih v hv (by omega)]
        · by_cases hu : u < t
          · have hv : ¬ v < t := fun hv => huv ⟨hu, hv⟩
            simp [hu, hv]
          · simp [hu]
      | mul u v =>
        by_cases huv : u < t ∧ v < t
        · obtain ⟨hu, hv⟩ := huv
          simp only [hu, hv, ih u hu (by omega), ih v hv (by omega)]
        · by_cases hu : u < t
          · have hv : ¬ v < t := fun hv => huv ⟨hu, hv⟩
            simp [hu, hv]
          · simp [hu]

private theorem schoolbookEntryGates_spec {r p q : ℕ} (i : Fin r) (j : Fin q) :
    ∀ (t : ℕ), t ≤ p → ∀ (prefix_g : List (TropGate r p q)),
      let seg := schoolbookEntryGates r p q prefix_g.length i j t
      let plusCnt := seg.countP fun | .mul _ _ => true | _ => false
      let minCnt := seg.countP fun | .add _ _ => true | _ => false
      plusCnt = t ∧ (1 ≤ t → minCnt = t - 1) ∧
      (t = 0 → seg.length = 0) ∧ (1 ≤ t → 3 ≤ seg.length) ∧
      (∀ (A : TropRect r p) (B : TropRect p q),
        (1 ≤ t → evalTropGate (prefix_g ++ seg) A B (prefix_g.length + seg.length - 1) =
          ((List.finRange p).take t).foldl
            (fun acc k => tropAdd acc (tropMul (A i k) (B k j))) .top) ∧
        (t = 0 → True))
  | 0, _, prefix_g => by
    dsimp only
    refine ⟨rfl, fun h => absurd h (by omega), fun _ => rfl, fun h => absurd h (by omega),
      fun _ _ => ⟨fun h => absurd h (by omega), fun _ => trivial⟩⟩
  | 1, ht, prefix_g => by
    have h0 : 0 < p := by omega
    dsimp only
    have hseg1 : schoolbookEntryGates r p q prefix_g.length i j 1 =
        [.inputA i ⟨0, h0⟩, .inputB ⟨0, h0⟩ j, .mul prefix_g.length (prefix_g.length + 1)] := by
      simp [schoolbookEntryGates, h0]
    refine ⟨by rw [hseg1]; simp, fun _ => by rw [hseg1]; simp, fun h => by omega,
      fun _ => by rw [hseg1]; simp, fun A B => ⟨fun _ => ?_, fun h => by omega⟩⟩
    set base := prefix_g.length
    rw [hseg1]
    have hlen : ([TropGate.inputA i ⟨0, h0⟩, TropGate.inputB ⟨0, h0⟩ j,
        TropGate.mul base (base + 1)] : List (TropGate r p q)).length = 3 := rfl
    have hidx : base + 3 - 1 = base + 2 := by omega
    rw [hlen, hidx]
    let seg1 : List (TropGate r p q) :=
      [.inputA i ⟨0, h0⟩, .inputB ⟨0, h0⟩ j, .mul base (base + 1)]
    have hg0 : (prefix_g ++ seg1)[base]? = some (.inputA i ⟨0, h0⟩) := by
      rw [List.getElem?_append_right (by omega), Nat.sub_self]; rfl
    have hg1 : (prefix_g ++ seg1)[base + 1]? = some (.inputB ⟨0, h0⟩ j) := by
      rw [List.getElem?_append_right (by omega), show base + 1 - base = 1 by omega]; rfl
    have hg2 : (prefix_g ++ seg1)[base + 2]? = some (.mul base (base + 1)) := by
      rw [List.getElem?_append_right (by omega), show base + 2 - base = 2 by omega]; rfl
    have ev0 : evalTropGate (prefix_g ++ seg1) A B base = A i ⟨0, h0⟩ := by
      rw [evalTropGate, hg0]
    have ev1 : evalTropGate (prefix_g ++ seg1) A B (base + 1) = B ⟨0, h0⟩ j := by
      rw [evalTropGate, hg1]
    have ev2 : evalTropGate (prefix_g ++ seg1) A B (base + 2) =
        tropMul (A i ⟨0, h0⟩) (B ⟨0, h0⟩ j) := by
      rw [evalTropGate, hg2]
      simp only [show base < base + 2 by omega, show base + 1 < base + 2 by omega, ↓reduceDIte,
        ev0, ev1]
    change evalTropGate (prefix_g ++ seg1) A B (base + 2) = _
    rw [ev2]
    have htake : (List.finRange p).take 1 = [⟨0, h0⟩] := by
      obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      rw [List.finRange_succ]; simp
    simp [htake]
  | t + 2, ht, prefix_g => by
    have ih := schoolbookEntryGates_spec i j (t + 1) (by omega) prefix_g
    obtain ⟨hplus, hmin, _, hlen3, hev⟩ := ih
    dsimp only
    set base := prefix_g.length
    set prev := schoolbookEntryGates r p q base i j (t + 1)
    have ht1 : t + 1 < p := by omega
    have hseg : schoolbookEntryGates r p q base i j (t + 2) =
        prev ++ [.inputA i ⟨t + 1, ht1⟩, .inputB ⟨t + 1, ht1⟩ j,
          .mul (base + prev.length) (base + prev.length + 1),
          .add (base + prev.length - 1) (base + prev.length + 2)] := by
      simp [schoolbookEntryGates, prev, ht1]
    refine ⟨?_, fun _ => ?_, fun h => by omega, fun _ => ?_, fun A B => ⟨fun _ => ?_, fun h => by omega⟩⟩
    · rw [hseg, List.countP_append, hplus]; simp
    · rw [hseg, List.countP_append, hmin (by omega)]; simp
    · rw [hseg, List.length_append]; have := hlen3 (by omega); omega
    · have hlen_prev : 3 ≤ prev.length := hlen3 (by omega)
      set ext : List (TropGate r p q) := [.inputA i ⟨t + 1, ht1⟩, .inputB ⟨t + 1, ht1⟩ j,
        .mul (base + prev.length) (base + prev.length + 1),
        .add (base + prev.length - 1) (base + prev.length + 2)]
      have hidx : base + (prev ++ ext).length - 1 = base + prev.length + 3 := by
        simp [ext]; omega
      rw [hseg, hidx]
      have hfull : prefix_g ++ (prev ++ ext) = (prefix_g ++ prev) ++ ext := by
        rw [List.append_assoc]
      have hlen_pp : (prefix_g ++ prev).length = base + prev.length := by simp [base]
      have hg_a : ((prefix_g ++ prev) ++ ext)[base + prev.length]? =
          some (.inputA i ⟨t + 1, ht1⟩) := by
        rw [List.getElem?_append_right (by omega), hlen_pp, Nat.sub_self]; rfl
      have hg_b : ((prefix_g ++ prev) ++ ext)[base + prev.length + 1]? =
          some (.inputB ⟨t + 1, ht1⟩ j) := by
        rw [List.getElem?_append_right (by omega), hlen_pp,
          show base + prev.length + 1 - (base + prev.length) = 1 by omega]; rfl
      have hg_m : ((prefix_g ++ prev) ++ ext)[base + prev.length + 2]? =
          some (.mul (base + prev.length) (base + prev.length + 1)) := by
        rw [List.getElem?_append_right (by omega), hlen_pp,
          show base + prev.length + 2 - (base + prev.length) = 2 by omega]; rfl
      have hg_add : ((prefix_g ++ prev) ++ ext)[base + prev.length + 3]? =
          some (.add (base + prev.length - 1) (base + prev.length + 2)) := by
        rw [List.getElem?_append_right (by omega), hlen_pp,
          show base + prev.length + 3 - (base + prev.length) = 3 by omega]; rfl
      have ev_a : evalTropGate ((prefix_g ++ prev) ++ ext) A B (base + prev.length) =
          A i ⟨t + 1, ht1⟩ := by rw [evalTropGate, hg_a]
      have ev_b : evalTropGate ((prefix_g ++ prev) ++ ext) A B (base + prev.length + 1) =
          B ⟨t + 1, ht1⟩ j := by rw [evalTropGate, hg_b]
      have ev_m : evalTropGate ((prefix_g ++ prev) ++ ext) A B (base + prev.length + 2) =
          tropMul (A i ⟨t + 1, ht1⟩) (B ⟨t + 1, ht1⟩ j) := by
        rw [evalTropGate, hg_m]
        simp only [show base + prev.length < base + prev.length + 2 by omega,
          show base + prev.length + 1 < base + prev.length + 2 by omega, ↓reduceDIte, ev_a, ev_b]
      have ev_prev : evalTropGate ((prefix_g ++ prev) ++ ext) A B (base + prev.length - 1) =
          ((List.finRange p).take (t + 1)).foldl
            (fun acc k => tropAdd acc (tropMul (A i k) (B k j))) .top := by
        rw [evalTropGate_append_left (prefix_g ++ prev) ext A B _ (by rw [hlen_pp]; omega)]
        exact (hev A B).1 (by omega)
      rw [hfull, evalTropGate, hg_add]
      simp only [show base + prev.length - 1 < base + prev.length + 3 by omega,
        show base + prev.length + 2 < base + prev.length + 3 by omega, ↓reduceDIte, ev_prev, ev_m]
      have htake : (List.finRange p).take (t + 2) =
          (List.finRange p).take (t + 1) ++ [⟨t + 1, ht1⟩] := by
        rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact ht1)]
        simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]

private def buildSchoolbookLoop (r p q : ℕ) :
    List (Fin r × Fin q) → List (TropGate r p q) → (Fin r → Fin q → ℕ) →
      List (TropGate r p q) × (Fin r → Fin q → ℕ)
  | [], gates, out => (gates, out)
  | (i, j) :: rest, gates, out =>
    if _hp : p = 0 then
      let idx := gates.length
      let gates' := gates ++ [.const .top]
      let out' := fun i' j' => if i' = i ∧ j' = j then idx else out i' j'
      buildSchoolbookLoop r p q rest gates' out'
    else
      let seg := schoolbookEntryGates r p q gates.length i j p
      let gates' := gates ++ seg
      let idx := gates.length + seg.length - 1
      let out' := fun i' j' => if i' = i ∧ j' = j then idx else out i' j'
      buildSchoolbookLoop r p q rest gates' out'

private theorem buildSchoolbookLoop_spec (r p q : ℕ) :
    ∀ (pairs : List (Fin r × Fin q)), pairs.Nodup →
      ∀ (gates : List (TropGate r p q)) (out : Fin r → Fin q → ℕ),
      (∀ i j, (i, j) ∉ pairs → out i j < gates.length) →
      (∀ i j, (i, j) ∉ pairs →
        ∀ A B, evalTropGate gates A B (out i j) = tropMatMul A B i j) →
      let res := buildSchoolbookLoop r p q pairs gates out
      (∀ i j, res.2 i j < res.1.length) ∧
      (∀ i j A B, evalTropGate res.1 A B (res.2 i j) = tropMatMul A B i j) ∧
      (res.1.countP (fun | .mul _ _ => true | _ => false) =
        gates.countP (fun | .mul _ _ => true | _ => false) + pairs.length * p) ∧
      (1 ≤ p → res.1.countP (fun | .add _ _ => true | _ => false) =
        gates.countP (fun | .add _ _ => true | _ => false) + pairs.length * (p - 1))
  | [], _, gates, out, hout_lt, hout_ev => by
    refine ⟨fun i j => hout_lt i j (by simp), fun i j A B => hout_ev i j (by simp) A B,
      by simp [buildSchoolbookLoop], fun _ => by simp [buildSchoolbookLoop]⟩
  | (i, j) :: rest, hnodup, gates, out, hout_lt, hout_ev => by
    have hnotmem : (i, j) ∉ rest := (List.nodup_cons.mp hnodup).1
    have hnodup' : rest.Nodup := (List.nodup_cons.mp hnodup).2
    by_cases hp0 : p = 0
    · let idx := gates.length
      let gates' := gates ++ [.const .top]
      let out' := fun i' j' => if i' = i ∧ j' = j then idx else out i' j'
      have hout_lt' : ∀ i' j', (i', j') ∉ rest → out' i' j' < gates'.length := by
        intro i' j' hnr
        by_cases heq : i' = i ∧ j' = j
        · simp [out', heq, gates', idx]
        · simp [out', heq, gates']
          exact Nat.le_of_lt (hout_lt i' j' (by simp [hnr, heq]))
      have hout_ev' : ∀ i' j', (i', j') ∉ rest →
          ∀ A B, evalTropGate gates' A B (out' i' j') = tropMatMul A B i' j' := by
        intro i' j' hnr A B
        by_cases heq : i' = i ∧ j' = j
        · obtain ⟨rfl, rfl⟩ := heq
          have hout_eq : out' i' j' = idx := by simp [out']
          rw [hout_eq]
          have hg : gates'[gates.length]? = some (.const .top) := by
            simp [gates']
          rw [evalTropGate, hg]
          symm
          unfold tropMatMul
          have hfr : List.finRange p = [] := by
            rw [← List.length_eq_zero_iff, List.length_finRange]; exact hp0
          rw [hfr]
          rfl
        · simp only [out', heq, ↓reduceIte]
          have hlt := hout_lt i' j' (by simp [hnr, heq])
          rw [evalTropGate_append_left gates [.const .top] A B (out i' j') hlt]
          exact hout_ev i' j' (by simp [hnr, heq]) A B
      have ih := buildSchoolbookLoop_spec r p q rest hnodup' gates' out' hout_lt' hout_ev'
      obtain ⟨h1, h2, h3, _⟩ := ih
      simp only [buildSchoolbookLoop, hp0, ↓reduceDIte]
      refine ⟨h1, h2, ?_, fun hle => absurd hp0 (by omega)⟩
      rw [h3]
      simp [gates', List.countP_append, hp0]
    · have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero hp0
      have hseg := schoolbookEntryGates_spec i j p (le_refl p) gates
      obtain ⟨hplus, hmin, _, hlen3, hev⟩ := hseg
      let seg := schoolbookEntryGates r p q gates.length i j p
      let gates' := gates ++ seg
      let idx := gates.length + seg.length - 1
      let out' := fun i' j' => if i' = i ∧ j' = j then idx else out i' j'
      have hlen_seg : 3 ≤ seg.length := hlen3 hp_pos
      have hout_lt' : ∀ i' j', (i', j') ∉ rest → out' i' j' < gates'.length := by
        intro i' j' hnr
        by_cases heq : i' = i ∧ j' = j
        · simp [out', heq, gates', idx]; omega
        · simp [out', heq, gates']
          have := hout_lt i' j' (by simp [hnr, heq]); omega
      have hout_ev' : ∀ i' j', (i', j') ∉ rest →
          ∀ A B, evalTropGate gates' A B (out' i' j') = tropMatMul A B i' j' := by
        intro i' j' hnr A B
        by_cases heq : i' = i ∧ j' = j
        · obtain ⟨rfl, rfl⟩ := heq
          have hout_eq : out' i' j' = idx := by simp [out']
          rw [hout_eq]
          have hev_p := (hev A B).1 hp_pos
          have htake : (List.finRange p).take p = List.finRange p :=
            List.take_of_length_le (le_of_eq List.length_finRange)
          rw [htake] at hev_p
          exact hev_p
        · simp only [out', heq, ↓reduceIte]
          have hlt := hout_lt i' j' (by simp [hnr, heq])
          rw [evalTropGate_append_left gates seg A B (out i' j') hlt]
          exact hout_ev i' j' (by simp [hnr, heq]) A B
      have ih := buildSchoolbookLoop_spec r p q rest hnodup' gates' out' hout_lt' hout_ev'
      obtain ⟨h1, h2, h3, h4⟩ := ih
      simp only [buildSchoolbookLoop, hp0, ↓reduceDIte]
      refine ⟨h1, h2, ?_, fun _ => ?_⟩
      · rw [h3, List.countP_append, hplus]; simp [Nat.succ_mul]; omega
      · rw [h4 hp_pos, List.countP_append, hmin hp_pos]; simp [Nat.succ_mul]; omega

/-- Explicit schoolbook subtraction-free tropical matrix multiplication circuit. -/
def schoolbookTropCirc (r p q : ℕ) : TropCirc r p q :=
  let pairs := (List.finRange r).product (List.finRange q)
  let res := buildSchoolbookLoop r p q pairs [] (fun _ _ => 0)
  { gates := res.1
    out := res.2
    out_lt := (buildSchoolbookLoop_spec r p q pairs
      ((List.nodup_finRange r).product (List.nodup_finRange q)) [] (fun _ _ => 0)
      (fun i j h => absurd (List.mem_product.mpr ⟨List.mem_finRange i, List.mem_finRange j⟩) h)
      (fun i j h => absurd (List.mem_product.mpr ⟨List.mem_finRange i, List.mem_finRange j⟩) h)).1 }

/-- Exact specification of `schoolbookTropCirc`: correctness plus exact `r * p * q` `+` gates
and `r * q * (p - 1)` `min` gates. -/
theorem schoolbookTropCirc_spec (r p q : ℕ) :
    (schoolbookTropCirc r p q).ComputesTropMatMul ∧
    (schoolbookTropCirc r p q).plusCount = r * p * q ∧
    (1 ≤ p → (schoolbookTropCirc r p q).minCount = r * q * (p - 1)) := by
  let pairs := (List.finRange r).product (List.finRange q)
  have hspec := buildSchoolbookLoop_spec r p q pairs
    ((List.nodup_finRange r).product (List.nodup_finRange q)) [] (fun _ _ => 0)
    (fun i j h => absurd (List.mem_product.mpr ⟨List.mem_finRange i, List.mem_finRange j⟩) h)
    (fun i j h => absurd (List.mem_product.mpr ⟨List.mem_finRange i, List.mem_finRange j⟩) h)
  obtain ⟨_, hev, hplus, hmin⟩ := hspec
  have hlen : pairs.length = r * q := by
    dsimp [pairs]
    have hprod : ∀ (xs : List (Fin r)) (ys : List (Fin q)),
        (xs.product ys).length = xs.length * ys.length := by
      intro xs ys
      induction xs with
      | nil => simp [List.product]
      | cons x xs ih =>
        change (ys.map (x, ·) ++ xs.product ys).length = (xs.length + 1) * ys.length
        rw [List.length_append, List.length_map, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hprod, List.length_finRange, List.length_finRange]
  refine ⟨fun A B i j => hev i j A B, ?_, fun hp => ?_⟩
  · change (buildSchoolbookLoop r p q pairs [] (fun _ _ => 0)).1.countP _ = r * p * q
    rw [hplus, hlen]; simp; ring
  · change (buildSchoolbookLoop r p q pairs [] (fun _ _ => 0)).1.countP _ = r * q * (p - 1)
    rw [hmin hp, hlen]; simp

/-! ## Section 4: Finite-Only `(min, +)` Circuits (`FinTropCirc` Over Pure `ℤ`) -/

/-- Acyclic gate in a finite-only `(min, +)` circuit over `ℤ` (no `+∞`, arbitrary constants). -/
inductive FinTropGate (r p q : ℕ) where
  -- Input entry `A[i, k] : ℤ`.
  | inputA (i : Fin r) (k : Fin p)
  -- Input entry `B[k, j] : ℤ`.
  | inputB (k : Fin p) (j : Fin q)
  -- Arbitrary integer scalar constant `c : ℤ`.
  | const (c : ℤ)
  -- Integer minimum `min(u, v)` (`u, v < t`).
  | add (u v : ℕ)
  -- Integer addition `u + v` (`u, v < t`; no subtraction).
  | mul (u v : ℕ)
  deriving DecidableEq, Repr

/-- Exact `(min, +)` matrix multiplication over pure `ℤ` (for `p ≥ 1`). -/
def finTropMatMul {r p q : ℕ} (hp : 1 ≤ p)
    (A : Fin r → Fin p → ℤ) (B : Fin p → Fin q → ℤ) : Fin r → Fin q → ℤ :=
  fun i j =>
    let k0 : Fin p := ⟨0, hp⟩
    (List.finRange p).foldl (fun acc k => min acc (A i k + B k j)) (A i k0 + B k0 j)

/-- Acyclic evaluation of `FinTropGate` on integer matrices `A, B`. -/
def evalFinTropGate {r p q : ℕ} (gates : List (FinTropGate r p q))
    (A : Fin r → Fin p → ℤ) (B : Fin p → Fin q → ℤ) : ℕ → ℤ
  | t =>
    match gates[t]? with
    | none => 0
    | some (.inputA i k) => A i k
    | some (.inputB k j) => B k j
    | some (.const c) => c
    | some (.add u v) =>
      if _hu : u < t then
        if _hv : v < t then
          min (evalFinTropGate gates A B u) (evalFinTropGate gates A B v)
        else 0
      else 0
    | some (.mul u v) =>
      if _hu : u < t then
        if _hv : v < t then
          evalFinTropGate gates A B u + evalFinTropGate gates A B v
        else 0
      else 0
termination_by t => t

/-- Finite-only subtraction-free `(min, +)` circuit over `ℤ`. -/
structure FinTropCirc (r p q : ℕ) where
  -- Topologically ordered gate list.
  gates : List (FinTropGate r p q)
  -- Output wire index for each `(i, j)`.
  out : Fin r → Fin q → ℕ
  -- Output wires lie inside `gates`.
  out_lt : ∀ i j, out i j < gates.length

/-- Number of `min` gates in a `FinTropCirc`. -/
def FinTropCirc.minCount {r p q : ℕ} (C : FinTropCirc r p q) : ℕ :=
  C.gates.countP fun | .add _ _ => true | _ => false

/-- Number of `+` gates in a `FinTropCirc`. -/
def FinTropCirc.plusCount {r p q : ℕ} (C : FinTropCirc r p q) : ℕ :=
  C.gates.countP fun | .mul _ _ => true | _ => false

/-- Specification that `C : FinTropCirc r p q` computes `finTropMatMul hp A B` for all `A, B`. -/
def FinTropCirc.ComputesFinTropMatMul {r p q : ℕ} (hp : 1 ≤ p) (C : FinTropCirc r p q) : Prop :=
  ∀ (A : Fin r → Fin p → ℤ) (B : Fin p → Fin q → ℤ) (i : Fin r) (j : Fin q),
    evalFinTropGate C.gates A B (C.out i j) = finTropMatMul hp A B i j

private def posBias {r p q : ℕ} (gates : List (FinTropGate r p q)) : ℕ → ℤ
  | t =>
    match gates[t]? with
    | none => 0
    | some (.inputA _ _) => 0
    | some (.inputB _ _) => 0
    | some (.const c) => max 0 c
    | some (.add u v) =>
      if _hu : u < t then
        if _hv : v < t then max (posBias gates u) (posBias gates v) else 0
      else 0
    | some (.mul u v) =>
      if _hu : u < t then
        if _hv : v < t then posBias gates u + posBias gates v else 0
      else 0
termination_by t => t

private def negBias {r p q : ℕ} (gates : List (FinTropGate r p q)) : ℕ → ℤ
  | t =>
    match gates[t]? with
    | none => 0
    | some (.inputA _ _) => 0
    | some (.inputB _ _) => 0
    | some (.const c) => max 0 (-c)
    | some (.add u v) =>
      if _hu : u < t then
        if _hv : v < t then max (negBias gates u) (negBias gates v) else 0
      else 0
    | some (.mul u v) =>
      if _hu : u < t then
        if _hv : v < t then negBias gates u + negBias gates v else 0
      else 0
termination_by t => t

private theorem posBias_nonneg {r p q : ℕ} (gates : List (FinTropGate r p q)) :
    ∀ t : ℕ, 0 ≤ posBias gates t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [posBias]
    cases gates[t]? with
    | none => exact le_refl 0
    | some g =>
      cases g with
      | inputA _ _ => exact le_refl 0
      | inputB _ _ => exact le_refl 0
      | const c => exact le_max_left 0 c
      | add u v =>
        by_cases huv : u < t ∧ v < t
        · simp only [huv.1, huv.2]; exact le_trans (ih u huv.1) (le_max_left _ _)
        · by_cases hu : u < t
          · have hv : ¬ v < t := fun hv => huv ⟨hu, hv⟩; simp [hu, hv]
          · simp [hu]
      | mul u v =>
        by_cases huv : u < t ∧ v < t
        · simp only [huv.1, huv.2]; exact add_nonneg (ih u huv.1) (ih v huv.2)
        · by_cases hu : u < t
          · have hv : ¬ v < t := fun hv => huv ⟨hu, hv⟩; simp [hu, hv]
          · simp [hu]

private theorem negBias_nonneg {r p q : ℕ} (gates : List (FinTropGate r p q)) :
    ∀ t : ℕ, 0 ≤ negBias gates t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [negBias]
    cases gates[t]? with
    | none => exact le_refl 0
    | some g =>
      cases g with
      | inputA _ _ => exact le_refl 0
      | inputB _ _ => exact le_refl 0
      | const c => exact le_max_left 0 (-c)
      | add u v =>
        by_cases huv : u < t ∧ v < t
        · simp only [huv.1, huv.2]; exact le_trans (ih u huv.1) (le_max_left _ _)
        · by_cases hu : u < t
          · have hv : ¬ v < t := fun hv => huv ⟨hu, hv⟩; simp [hu, hv]
          · simp [hu]
      | mul u v =>
        by_cases huv : u < t ∧ v < t
        · simp only [huv.1, huv.2]; exact add_nonneg (ih u huv.1) (ih v huv.2)
        · by_cases hu : u < t
          · have hv : ¬ v < t := fun hv => huv ⟨hu, hv⟩; simp [hu, hv]
          · simp [hu]

private def finTropGateToMono {r p q : ℕ} (t : ℕ) : FinTropGate r p q → MonoGate r p q
  | .inputA i k => .inputA i k
  | .inputB k j => .inputB k j
  | .const _ => .const true
  | .add u v => if u < t ∧ v < t then .or u v else .const true
  | .mul u v => if u < t ∧ v < t then .and u v else .const true

/-- Projection of a `FinTropCirc` to a `FM71.MonoCirc` (`const c ↦ const true`). -/
def finTropToMonoCirc {r p q : ℕ} (C : FinTropCirc r p q) : MonoCirc r p q where
  gates := C.gates.mapIdx finTropGateToMono
  out := C.out
  out_lt := fun i j => by rw [List.length_mapIdx]; exact C.out_lt i j

private theorem evalFinTropGate_dichotomy {r p q : ℕ} (gates : List (FinTropGate r p q))
    (M : ℤ) (A : BoolRect r p) (B : BoolRect p q)
    (hM_ge : ∀ t < gates.length, posBias gates t + negBias gates t < M) :
    let AM : Fin r → Fin p → ℤ := fun i k => if A i k then 0 else M
    let BM : Fin p → Fin q → ℤ := fun k j => if B k j then 0 else M
    ∀ t : ℕ, t < gates.length →
      (-negBias gates t ≤ evalFinTropGate gates AM BM t) ∧
      (if evalMonoGate (gates.mapIdx finTropGateToMono) A B t then
        evalFinTropGate gates AM BM t ≤ posBias gates t
      else
        M - negBias gates t ≤ evalFinTropGate gates AM BM t) := by
  intro AM BM t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    have hM_pos : 0 < M := by
      have hp := posBias_nonneg gates t
      have hn := negBias_nonneg gates t
      have hm := hM_ge t ht
      omega
    have hg : gates[t]? = some (gates[t]) := List.getElem?_eq_getElem ht
    have hget_map : (gates.mapIdx finTropGateToMono)[t]? = some (finTropGateToMono t (gates[t])) := by
      rw [List.getElem?_eq_getElem (by rw [List.length_mapIdx]; exact ht), List.getElem_mapIdx]
    rw [evalFinTropGate, evalMonoGate, posBias, negBias, hg, hget_map]
    cases gates[t] with
    | inputA i k =>
      simp only [finTropGateToMono, AM]
      by_cases hA : A i k = true
      · simp [hA]
      · simp [hA]; omega
    | inputB k j =>
      simp only [finTropGateToMono, BM]
      by_cases hB : B k j = true
      · simp [hB]
      · simp [hB]; omega
    | const c =>
      simp only [finTropGateToMono, ↓reduceIte]
      omega
    | add u v =>
      by_cases huv : u < t ∧ v < t
      · obtain ⟨hu, hv⟩ := huv
        obtain ⟨hnl_u, hm_u⟩ := ih u hu (by omega)
        obtain ⟨hnl_v, hm_v⟩ := ih v hv (by omega)
        simp only [finTropGateToMono, hu, hv, and_self, ↓reduceIte, ↓reduceDIte]
        constructor
        · simp only [le_min_iff]; constructor <;> [exact le_trans (by omega) hnl_u; exact le_trans (by omega) hnl_v]
        · cases eu : evalMonoGate (gates.mapIdx finTropGateToMono) A B u <;>
            cases ev : evalMonoGate (gates.mapIdx finTropGateToMono) A B v
          · simp only [eu, ev, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hm_u hm_v ⊢
            omega
          · simp only [ev, Bool.false_or, ↓reduceIte] at hm_v ⊢
            exact le_trans (min_le_right _ _) (le_trans hm_v (le_max_right _ _))
          · simp only [eu, Bool.true_or, ↓reduceIte] at hm_u ⊢
            exact le_trans (min_le_left _ _) (le_trans hm_u (le_max_left _ _))
          · simp only [eu, Bool.true_or, ↓reduceIte] at hm_u ⊢
            exact le_trans (min_le_left _ _) (le_trans hm_u (le_max_left _ _))
      · simp only [finTropGateToMono, huv, ↓reduceIte]
        by_cases hu : u < t
        · have hv : ¬ v < t := fun hv => huv ⟨hu, hv⟩
          simp [hu, hv]
        · simp [hu]
    | mul u v =>
      by_cases huv : u < t ∧ v < t
      · obtain ⟨hu, hv⟩ := huv
        obtain ⟨hnl_u, hm_u⟩ := ih u hu (by omega)
        obtain ⟨hnl_v, hm_v⟩ := ih v hv (by omega)
        simp only [finTropGateToMono, hu, hv, and_self, ↓reduceIte, ↓reduceDIte]
        constructor
        · omega
        · cases eu : evalMonoGate (gates.mapIdx finTropGateToMono) A B u <;>
            cases ev : evalMonoGate (gates.mapIdx finTropGateToMono) A B v
          · simp only [eu, ev, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hm_u hm_v ⊢; omega
          · simp only [eu, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hm_u ⊢; omega
          · simp only [ev, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hm_v ⊢; omega
          · simp only [eu, ev, Bool.true_and, ↓reduceIte] at hm_u hm_v ⊢; omega
      · simp only [finTropGateToMono, huv, ↓reduceIte]
        by_cases hu : u < t
        · have hv : ¬ v < t := fun hv => huv ⟨hu, hv⟩
          simp [hu, hv]
        · simp [hu]

private theorem foldl_min_le_iff {α : Type*} (f : α → ℤ) (c : ℤ) :
    ∀ (xs : List α) (init : ℤ),
      xs.foldl (fun acc k => min acc (f k)) init ≤ c ↔ init ≤ c ∨ ∃ k ∈ xs, f k ≤ c
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, List.mem_cons]
    rw [foldl_min_le_iff f c xs (min init (f x)), min_le_iff]
    constructor
    · rintro ((hinit | hx) | ⟨y, hy, hfy⟩)
      · exact Or.inl hinit
      · exact Or.inr ⟨x, Or.inl rfl, hx⟩
      · exact Or.inr ⟨y, Or.inr hy, hfy⟩
    · rintro (hinit | ⟨y, rfl | hy, hfy⟩)
      · exact Or.inl (Or.inl hinit)
      · exact Or.inl (Or.inr hfy)
      · exact Or.inr ⟨y, hy, hfy⟩

private theorem le_foldl_min_iff {α : Type*} (f : α → ℤ) (c : ℤ) :
    ∀ (xs : List α) (init : ℤ),
      c ≤ xs.foldl (fun acc k => min acc (f k)) init ↔ c ≤ init ∧ ∀ k ∈ xs, c ≤ f k
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, List.mem_cons]
    rw [le_foldl_min_iff f c xs (min init (f x)), le_min_iff]
    constructor
    · rintro ⟨⟨hinit, hx⟩, hrest⟩
      refine ⟨hinit, fun y hy => ?_⟩
      rcases hy with rfl | hy
      · exact hx
      · exact hrest y hy
    · rintro ⟨hinit, hall⟩
      exact ⟨⟨hinit, hall x (Or.inl rfl)⟩, fun y hy => hall y (Or.inr hy)⟩

/-- Soundness of the `M`-scaled projection from `FinTropCirc` to `MonoCirc`:
even with arbitrary integer constants, `finTropToMonoCirc C` computes `bmmMul`. -/
theorem finTropToMonoCirc_computesBmm {r p q : ℕ} (hp : 1 ≤ p) (C : FinTropCirc r p q)
    (h : C.ComputesFinTropMatMul hp) : (finTropToMonoCirc C).ComputesBmm := by
  let M : ℤ := 1 + ∑ t ∈ Finset.range C.gates.length, (posBias C.gates t + negBias C.gates t)
  have hM_ge : ∀ t < C.gates.length, posBias C.gates t + negBias C.gates t < M := by
    intro t ht
    have hmem : t ∈ Finset.range C.gates.length := Finset.mem_range.mpr ht
    have hle := Finset.single_le_sum
      (fun u _ => add_nonneg (posBias_nonneg C.gates u) (negBias_nonneg C.gates u)) hmem
    omega
  intro A B i j
  let AM : Fin r → Fin p → ℤ := fun i' k => if A i' k then 0 else M
  let BM : Fin p → Fin q → ℤ := fun k j' => if B k j' then 0 else M
  have hdich := (evalFinTropGate_dichotomy C.gates M A B hM_ge (C.out i j) (C.out_lt i j)).2
  rw [h AM BM i j] at hdich
  have hM_out := hM_ge (C.out i j) (C.out_lt i j)
  have hp_out := posBias_nonneg C.gates (C.out i j)
  have hn_out := negBias_nonneg C.gates (C.out i j)
  have hM_pos : 0 < M := by omega
  change evalMonoGate (C.gates.mapIdx finTropGateToMono) A B (C.out i j) = bmmMul A B i j
  cases hev : evalMonoGate (C.gates.mapIdx finTropGateToMono) A B (C.out i j) with
  | true =>
    simp only [hev, ↓reduceIte] at hdich
    have hlt_M : finTropMatMul hp AM BM i j ≤ M - 1 := by omega
    change (List.finRange p).foldl (fun acc k => min acc (AM i k + BM k j))
        (AM i ⟨0, hp⟩ + BM ⟨0, hp⟩ j) ≤ M - 1 at hlt_M
    rw [foldl_min_le_iff] at hlt_M
    symm; rw [bmmMul_iff]
    have hpair : ∀ k : Fin p, AM i k + BM k j ≤ M - 1 → A i k = true ∧ B k j = true := by
      intro k hk
      cases ha : A i k <;> cases hb : B k j <;> simp_all [AM, BM]; omega
    rcases hlt_M with h0 | ⟨k, _, hk⟩
    · exact ⟨⟨0, hp⟩, hpair ⟨0, hp⟩ (by omega)⟩
    · exact ⟨k, hpair k hk⟩
  | false =>
    simp only [hev, Bool.false_eq_true, ↓reduceIte] at hdich
    have hpos_out : 1 ≤ finTropMatMul hp AM BM i j := by omega
    change 1 ≤ (List.finRange p).foldl (fun acc k => min acc (AM i k + BM k j))
        (AM i ⟨0, hp⟩ + BM ⟨0, hp⟩ j) at hpos_out
    rw [le_foldl_min_iff] at hpos_out
    symm
    cases hm : bmmMul A B i j with
    | false => rfl
    | true =>
      obtain ⟨k, hA, hB⟩ := (bmmMul_iff A B i j).mp hm
      have hk_le := hpos_out.2 k (List.mem_finRange k)
      simp only [AM, BM, hA, hB, ↓reduceIte, add_zero] at hk_le
      omega

/-- **Kerr '70 / Paterson '75 / Schnorr '76 / Jukna '15 Finite-Integer Tropical Lower Bound:**
Even for finite-only `(min, +)` circuits over `ℤ` (without `+∞`, and with arbitrary integer
constants), computing `r × p` times `p × q` `(min, +)` matrix multiplication requires at least
`r * p * q` `+` gates and `r * q * (p - 1)` `min` gates. -/
theorem finTrop_rect_exact_lb (r p q : ℕ) (hp : 1 ≤ p) (C : FinTropCirc r p q)
    (h : C.ComputesFinTropMatMul hp) :
    r * p * q ≤ C.plusCount ∧ r * q * (p - 1) ≤ C.minCount := by
  have hcomp := finTropToMonoCirc_computesBmm hp C h
  have hcount_le : ∀ (P : MonoGate r p q → Bool) (Q : FinTropGate r p q → Bool),
      (∀ t g, P (finTropGateToMono t g) = true → Q g = true) →
      ∀ (gs : List (FinTropGate r p q)) (idx : ℕ),
        (gs.mapIdx (fun k g => finTropGateToMono (idx + k) g)).countP P ≤ gs.countP Q := by
    intro P Q hPQ gs
    induction gs with
    | nil => intro idx; simp
    | cons g gs ih =>
      intro idx
      simp only [List.mapIdx_cons, Nat.add_zero, List.countP_cons]
      have htail : gs.mapIdx (fun k g => finTropGateToMono (idx + (k + 1)) g) =
          gs.mapIdx (fun k g => finTropGateToMono ((idx + 1) + k) g) := by
        congr 1; ext k g'; rw [show idx + (k + 1) = idx + 1 + k by omega]
      rw [htail]
      have hih := ih (idx + 1)
      cases hP : P (finTropGateToMono idx g) with
      | false => simp; omega
      | true => simp [hPQ idx g hP]; omega
  have hand_le : (finTropToMonoCirc C).andCount ≤ C.plusCount := by
    have h1 := hcount_le (fun | .and _ _ => true | _ => false)
      (fun | .mul _ _ => true | _ => false) (fun t g hg => by
        cases g <;> simp [finTropGateToMono] at hg <;> (split_ifs at hg <;> rfl)) C.gates 0
    have hmap : C.gates.mapIdx (fun k g => finTropGateToMono (0 + k) g) =
        C.gates.mapIdx finTropGateToMono := by
      congr 1; ext k g; simp
    rw [hmap] at h1
    exact h1
  have hor_le : (finTropToMonoCirc C).orCount ≤ C.minCount := by
    have h1 := hcount_le (fun | .or _ _ => true | _ => false)
      (fun | .add _ _ => true | _ => false) (fun t g hg => by
        cases g <;> simp [finTropGateToMono] at hg <;> (split_ifs at hg <;> rfl)) C.gates 0
    have hmap : C.gates.mapIdx (fun k g => finTropGateToMono (0 + k) g) =
        C.gates.mapIdx finTropGateToMono := by
      congr 1; ext k g; simp
    rw [hmap] at h1
    exact h1
  exact ⟨le_trans (fm71_monotone_bmm_rect_and_lb r p q (finTropToMonoCirc C) hcomp) hand_le,
    le_trans (fm71_monotone_bmm_rect_or_lb r p q hp (finTropToMonoCirc C) hcomp) hor_le⟩

/-! ## Section 5: Contrast Against Ring-Subtraction / Strassen (`FM71`, `HK71`) & Witnesses -/

/-- Concrete `2 × 2` tropical matrix `T_A = [[1, 3], [∞, 0]]`. -/
def witnessTropA : TropMat 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => .finite 1
    | 0, 1 => .finite 3
    | 1, 0 => .top
    | _, _ => .finite 0

/-- Concrete `2 × 2` tropical matrix `T_B = [[2, ∞], [1, 4]]`. -/
def witnessTropB : TropMat 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => .finite 2
    | 0, 1 => .top
    | 1, 0 => .finite 1
    | _, _ => .finite 4

/-- Kernel-checked `decide` witness: `tropMatMul witnessTropA witnessTropB = [[3, 7], [1, 4]]`. -/
theorem tropMatMul_2x2_witness :
    tropMatMul witnessTropA witnessTropB 0 0 = .finite 3 ∧
    tropMatMul witnessTropA witnessTropB 0 1 = .finite 7 ∧
    tropMatMul witnessTropA witnessTropB 1 0 = .finite 1 ∧
    tropMatMul witnessTropA witnessTropB 1 1 = .finite 4 := by
  decide

/-- Kernel-checked `decide` witness for the `2 × 2` Boolean-to-tropical embedding on `witnessA2, witnessB2`. -/
theorem bool_to_trop_2x2_witness :
    ∀ i j : Fin 2,
      isFinite (tropMatMul (matToTrop witnessA2) (matToTrop witnessB2) i j) =
        bmmMul witnessA2 witnessB2 i j := by
  decide

/-- **Subtraction-Free Tropical vs. Ring-Subtraction Separation (`tropical_vs_ring_subtraction_contrast`):**
1. Every subtraction-free `(min, +)` circuit for `2 × 2` tropical matrix multiplication requires
   at least `8` `+` gates and `4` `min` gates (`12` binary gates total), strictly exceeding
   Strassen's exact `2 × 2` bilinear tensor rank `7` (`hk71_strassen69_two_by_two_exact_rank`),
   which computes `BMM` via integer ring subtraction (`FM71.bmm_via_int_matmul`).
2. Asymptotically, any subcubic non-monotone `BMM` circuit family of size `≤ K * n^{p/q}`
   (`p < 3q`, such as Strassen via `FM71.bmm_via_int_matmul`) strictly beats BOTH every
   monotone `BMM` circuit (`FM71.fm71_monotone_vs_nonmonotone_separation`) and every
   subtraction-free `(min, +)` circuit for all sufficiently large `n`. -/
theorem tropical_vs_ring_subtraction_contrast :
    (∀ C : TropCirc 2 2 2, C.ComputesTropMatMul → 8 ≤ C.plusCount ∧ 4 ≤ C.minCount) ∧
    (∀ F : Type*, [Field F] →
      PNP.HK71BilinearTensorRankCore.bilinearRank
        (PNP.HK71BilinearTensorRankCore.matMulTensor F 2 2 2) = 7) ∧
    (∀ {m p n : ℕ} (A : BoolRect m p) (B : BoolRect p n) (i : Fin m) (j : Fin n),
      bmmMul A B i j = true ↔ 0 < intMatMul (matToInt A) (matToInt B) i j) ∧
    (∀ {p q K : ℕ}, 1 ≤ q → p < 3 * q →
      ∀ (bmmC : ∀ n : ℕ, BmmCirc n),
        (∀ n : ℕ, 1 ≤ n → (bmmC n).gates.length ^ q ≤ K * n ^ p) →
        ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (T : TropCirc n n n), T.ComputesTropMatMul →
          (bmmC n).gates.length < T.plusCount) := by
  refine ⟨fun C hC => ?_, fun F _ =>
    PNP.HK71TwoByTwoRankSevenTheorem.hk71_strassen69_two_by_two_exact_rank F,
    fun A B i j => bmm_via_int_matmul A B i j, ?_⟩
  · have h2 := trop_square_cubic_lb 2 C hC
    exact ⟨by simpa using h2.1, by simpa using h2.2 (by decide)⟩
  · intro p q K hq hsub bmmC hsize
    obtain ⟨N₀, hN₀⟩ := fm71_monotone_vs_nonmonotone_separation hq hsub bmmC hsize
    refine ⟨N₀, fun n hn T hT => ?_⟩
    rw [← tropToMonoCirc_andCount T]
    exact hN₀ n hn (tropToMonoCirc T) (tropToMonoCirc_computesBmm T hT)

end PNP.TropicalSemiring
