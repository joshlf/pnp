/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import PNP.CarninoL14SliceAutomatonTheorem

/-!
# Unambiguous One-Way to Deterministic Two-Way Automata (Carnino & Lombardy 2014, Section 4)

Formalizes Section 4 of Vincent Carnino and Sylvain Lombardy, *"On Determinism and Unambiguity
of Weighted Two-way Automata"*, *AFL 2014* / *EPTCS* 151, pp. 188–200
(`doi:10.4204/EPTCS.151.13`, `arXiv:1405.5602v1`; *IJFCS* 26(8):1127–1146, 2015,
`doi:10.1142/S0129054115400158`).

## Main Components

1. **Boolean transition monoid (`BoolMat`, `mu`, `muWord`):** Boolean `Q × Q` matrices with
   their product, the morphism `μ : α* → BoolMat Q` of a one-way automaton, and the row and
   column actions `X ↦ X μ(v)` and `Y ↦ μ(v) Y` on subsets of `Q`.
2. **Green's left preorder (`LLe`, `LLt`, `LEquiv`):** `x ≤_L y` iff `x = z y` for some `z` in the
   transition monoid `M = μ(α*)`.
3. **The deterministic two-way automaton (`detTwoWayOfUnambig`):** the five state families
   `Q₀ ⊔ Q₁ ⊔ Q₂ ⊔ Q₃ ⊔ Q₄` of the proof of Theorem 1, with these repairs:
   - the `⊣`-move out of `Q₃` targets `(μ(a) x, 1_M, X, x T̄)` rather than the printed
     `(μ(a) x, 1, X, T)` (the printed move rejects `ab` on a three-state chain, `nc7_*`);
   - the multiplier `y` with `y μ(a) x μ(b) = x μ(b)` is a canonical choice in `M`, and the
     initial `Q₃` monoid component is the monoid identity `1_M`;
   - global uniqueness guards (`∃! p ∈ Ī ∩ Y`, `∃! (p, q) ∈ X × Y` with `(p, a, q) ∈ Ē`,
     `∃! p ∈ X ∩ T̄`) make the automaton deterministic in the sense of Definition 9 without any
     trimness hypothesis.
4. **Theorem 1 (`theorem1_u1wa_to_d2wa`):** over an arbitrary semiring `K`, every unambiguous
   finite one-way `K`-automaton is equivalent to a deterministic finite two-way `K`-automaton.
   Determinism (`detTwoWay_isDeterministic`) holds unconditionally.
5. **Corollary 1 (`corollary1_u2wa_eq_d2wa`):** over a commutative semiring, unambiguous and
   deterministic finite two-way automata realize the same series.
6. **Remark 1, Example 8, and witnesses:** exact state-family counts (including the repaired
   bound `|Q₁| ≤ 2ⁿ`, attained with `∅`), the transition monoid of Example 8, the printed
   `⊣`-move counterexample, and order-preserving evaluations over six semirings, one of them
   non-commutative.
-/

set_option autoImplicit false

namespace PNP.CarninoL14

open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Boolean Matrices -/

/-- Boolean `Q × Q` matrices; elements of a transition monoid. -/
abbrev BoolMat (Q : Type) : Type := Q → Q → Bool

section BoolMatAlgebra

variable {Q : Type} [Fintype Q]

/-- Boolean matrix product `(m n)_{p,q} = ⋁_r m_{p,r} ∧ n_{r,q}`. -/
def bmul (m n : BoolMat Q) : BoolMat Q := fun p q => decide (∃ r, m p r = true ∧ n r q = true)

/-- Identity Boolean matrix `1_M`. -/
def bone [DecidableEq Q] : BoolMat Q := fun p q => decide (p = q)

/-- Entry characterization of `bmul`. -/
theorem bmul_apply (m n : BoolMat Q) (p q : Q) :
    bmul m n p q = true ↔ ∃ r, m p r = true ∧ n r q = true := by
  simp [bmul]

omit [Fintype Q] in
/-- Entry characterization of `bone`. -/
theorem bone_apply [DecidableEq Q] (p q : Q) : (bone : BoolMat Q) p q = true ↔ p = q := by
  simp [bone]

/-- Associativity of the Boolean matrix product. -/
theorem bmul_assoc (m n o : BoolMat Q) : bmul (bmul m n) o = bmul m (bmul n o) := by
  funext p q
  refine Bool.eq_iff_iff.mpr ?_
  simp only [bmul_apply]
  constructor
  · rintro ⟨s, ⟨r, h1, h2⟩, h3⟩
    exact ⟨r, h1, s, h2, h3⟩
  · rintro ⟨r, h1, s, h2, h3⟩
    exact ⟨s, ⟨r, h1, h2⟩, h3⟩

/-- `1_M` is a left identity. -/
theorem bone_bmul [DecidableEq Q] (m : BoolMat Q) : bmul bone m = m := by
  funext p q
  refine Bool.eq_iff_iff.mpr ?_
  simp only [bmul_apply, bone_apply]
  constructor
  · rintro ⟨r, rfl, h⟩
    exact h
  · intro h
    exact ⟨p, rfl, h⟩

/-- `1_M` is a right identity. -/
theorem bmul_bone [DecidableEq Q] (m : BoolMat Q) : bmul m bone = m := by
  funext p q
  refine Bool.eq_iff_iff.mpr ?_
  simp only [bmul_apply, bone_apply]
  constructor
  · rintro ⟨r, h, rfl⟩
    exact h
  · intro h
    exact ⟨q, h, rfl⟩

/-- Row action `X ↦ X m` of a Boolean matrix on a subset of `Q` (a row vector). -/
def rowAct (X : Finset Q) (m : BoolMat Q) : Finset Q :=
  Finset.univ.filter (fun q => ∃ p ∈ X, m p q = true)

/-- Column action `Y ↦ m Y` of a Boolean matrix on a subset of `Q` (a column vector). -/
def colAct (m : BoolMat Q) (Y : Finset Q) : Finset Q :=
  Finset.univ.filter (fun p => ∃ q ∈ Y, m p q = true)

/-- Membership in `X m`. -/
theorem mem_rowAct {X : Finset Q} {m : BoolMat Q} {q : Q} :
    q ∈ rowAct X m ↔ ∃ p ∈ X, m p q = true := by
  simp [rowAct]

/-- Membership in `m Y`. -/
theorem mem_colAct {m : BoolMat Q} {Y : Finset Q} {p : Q} :
    p ∈ colAct m Y ↔ ∃ q ∈ Y, m p q = true := by
  simp [colAct]

/-- `X (m n) = (X m) n`. -/
theorem rowAct_bmul (X : Finset Q) (m n : BoolMat Q) :
    rowAct X (bmul m n) = rowAct (rowAct X m) n := by
  ext q
  simp only [mem_rowAct, bmul_apply]
  constructor
  · rintro ⟨p, hp, r, h1, h2⟩
    exact ⟨r, ⟨p, hp, h1⟩, h2⟩
  · rintro ⟨r, ⟨p, hp, h1⟩, h2⟩
    exact ⟨p, hp, r, h1, h2⟩

/-- `(m n) Y = m (n Y)`. -/
theorem colAct_bmul (m n : BoolMat Q) (Y : Finset Q) :
    colAct (bmul m n) Y = colAct m (colAct n Y) := by
  ext p
  simp only [mem_colAct, bmul_apply]
  constructor
  · rintro ⟨q, hq, r, h1, h2⟩
    exact ⟨r, ⟨q, hq, h2⟩, h1⟩
  · rintro ⟨r, ⟨q, hq, h2⟩, h1⟩
    exact ⟨q, hq, r, h1, h2⟩

/-- `X 1_M = X`. -/
theorem rowAct_bone [DecidableEq Q] (X : Finset Q) : rowAct X bone = X := by
  ext q
  simp [mem_rowAct, bone_apply]

/-- `1_M Y = Y`. -/
theorem colAct_bone [DecidableEq Q] (Y : Finset Q) : colAct bone Y = Y := by
  ext p
  simp [mem_colAct, bone_apply]

end BoolMatAlgebra

/-! ## Section 2: The Transition Monoid of a One-Way Automaton -/

section TransitionMonoid

variable {K Q α : Type}

/-- `μ(a)_{p,q} = 1` iff `(p, a, q) ∈ Ē`. -/
def mu (B : WeightedOneWayAuto K Q α) (a : α) : BoolMat Q := fun p q => (B.trans p a q).isSome

/-- Extension of `μ` to a monoid morphism `α* → BoolMat Q`. -/
def muWord [Fintype Q] [DecidableEq Q] (B : WeightedOneWayAuto K Q α) : List α → BoolMat Q
  | [] => bone
  | a :: v => bmul (mu B a) (muWord B v)

/-- `μ(uv) = μ(u) μ(v)`. -/
theorem muWord_append [Fintype Q] [DecidableEq Q] (B : WeightedOneWayAuto K Q α) (u v : List α) :
    muWord B (u ++ v) = bmul (muWord B u) (muWord B v) := by
  induction u with
  | nil => simp [muWord, bone_bmul]
  | cons a u ih => simp [muWord, ih, bmul_assoc]

/-- `μ([a]) = μ(a)`. -/
theorem muWord_singleton [Fintype Q] [DecidableEq Q] (B : WeightedOneWayAuto K Q α) (a : α) :
    muWord B [a] = mu B a := by
  simp [muWord, bmul_bone]

/-- The initial support `Ī` as a finite set. -/
def initSet [Fintype Q] (B : WeightedOneWayAuto K Q α) : Finset Q := Finset.univ.filter B.IsInit

/-- The final support `T̄` as a finite set. -/
def finalSet [Fintype Q] (B : WeightedOneWayAuto K Q α) : Finset Q := Finset.univ.filter B.IsFinal

/-- `f` labels a path in the support of `B` along `v`: `(f n, v[n], f (n + 1)) ∈ Ē`. -/
def WalkOK (B : WeightedOneWayAuto K Q α) (v : List α) (f : ℕ → Q) : Prop :=
  ∀ n (hn : n < v.length), B.HasTrans (f n) (v[n]'hn) (f (n + 1))

/-- `μ(v)_{p,q} = 1` iff some path labeled `v` leads from `p` to `q`. -/
theorem muWord_iff [Fintype Q] [DecidableEq Q] (B : WeightedOneWayAuto K Q α) (v : List α)
    (p q : Q) :
    muWord B v p q = true ↔ ∃ f : ℕ → Q, f 0 = p ∧ f v.length = q ∧ WalkOK B v f := by
  induction v generalizing p with
  | nil =>
      simp only [muWord, bone_apply, List.length_nil]
      constructor
      · rintro rfl
        exact ⟨fun _ => p, rfl, rfl, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
      · rintro ⟨f, h0, h1, _⟩
        rw [← h0, h1]
  | cons a v ih =>
      simp only [muWord, bmul_apply, List.length_cons]
      constructor
      · rintro ⟨r, hr, hv⟩
        obtain ⟨g, hg0, hg1, hg⟩ := (ih r).mp hv
        refine ⟨fun n => if n = 0 then p else g (n - 1), by simp, by simpa using hg1, ?_⟩
        intro n hn
        cases n with
        | zero =>
            simp only [↓reduceIte, Nat.zero_add, one_ne_zero, Nat.sub_self, hg0]
            exact hr
        | succ n =>
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            exact hg n (by simpa using hn)
      · rintro ⟨f, h0, h1, hf⟩
        refine ⟨f 1, ?_, (ih (f 1)).mpr ⟨fun n => f (n + 1), rfl, h1, fun n hn => ?_⟩⟩
        · have := hf 0 (by simp)
          rw [h0] at this
          exact this
        · exact hf (n + 1) (by simpa using hn)

/-- Gluing two walks along a shared state. -/
theorem WalkOK.append {B : WeightedOneWayAuto K Q α} {u v : List α} {f g : ℕ → Q}
    (hf : WalkOK B u f) (hg : WalkOK B v g) (hfg : f u.length = g 0) :
    WalkOK B (u ++ v) (fun n => if n ≤ u.length then f n else g (n - u.length)) := by
  intro n hn
  rw [List.length_append] at hn
  rcases Nat.lt_trichotomy n u.length with hlt | heq | hgt
  · have h1 : n ≤ u.length := Nat.le_of_lt hlt
    have h2 : n + 1 ≤ u.length := hlt
    simp only [h1, h2, ↓reduceIte, List.getElem_append_left hlt]
    exact hf n hlt
  · subst heq
    have h2 : ¬ (u.length + 1 ≤ u.length) := by omega
    simp only [le_refl, h2, ↓reduceIte, List.getElem_append_right (le_refl _), Nat.sub_self,
      Nat.add_sub_cancel_left, hfg]
    exact hg 0 (by omega)
  · have h1 : ¬ (n ≤ u.length) := by omega
    have h2 : ¬ (n + 1 ≤ u.length) := by omega
    simp only [h1, h2, ↓reduceIte, List.getElem_append_right (Nat.le_of_lt hgt)]
    have hidx : n + 1 - u.length = n - u.length + 1 := by omega
    rw [hidx]
    exact hg (n - u.length) (by omega)

/-- Restricting a walk on `w` to the prefix `take i w`. -/
theorem WalkOK.take {B : WeightedOneWayAuto K Q α} {w : List α} {f : ℕ → Q}
    (hf : WalkOK B w f) (i : ℕ) : WalkOK B (w.take i) f := by
  intro n hn
  rw [List.getElem_take]
  exact hf n (by simp at hn; omega)

/-- Restricting a walk on `w` to the suffix `drop i w` (reindexed from `0`). -/
theorem WalkOK.drop {B : WeightedOneWayAuto K Q α} {w : List α} {f : ℕ → Q}
    (hf : WalkOK B w f) (i : ℕ) : WalkOK B (w.drop i) (fun n => f (n + i)) := by
  intro n hn
  rw [List.getElem_drop]
  have h := hf (n + i) (by simp at hn; omega)
  simp only [show n + 1 + i = n + i + 1 by omega, show i + n = n + i by omega]
  exact h

/-- A walk labeled `w` from an initial to a final state is a run of `B` on `w`. -/
def runOfWalk {B : WeightedOneWayAuto K Q α} {w : List α} (f : ℕ → Q) (hw : WalkOK B w f)
    (h0 : B.IsInit (f 0)) (hk : B.IsFinal (f w.length)) : OneWayRun B w where
  states j := f j.val
  init_mem := h0
  step_mem i := hw i.val i.isLt
  final_mem := hk

/-- The state sequence of a run, extended to `ℕ` by repeating the last state. -/
def OneWayRun.toFun {B : WeightedOneWayAuto K Q α} {w : List α} (π : OneWayRun B w) : ℕ → Q :=
  fun n => π.states ⟨min n w.length, by omega⟩

/-- `π.toFun n = π.states n` for `n ≤ |w|`. -/
theorem OneWayRun.toFun_eq {B : WeightedOneWayAuto K Q α} {w : List α} (π : OneWayRun B w)
    {n : ℕ} (hn : n < w.length + 1) : π.toFun n = π.states ⟨n, hn⟩ := by
  unfold OneWayRun.toFun
  congr 2
  omega

/-- The state sequence of a run is a walk labeled `w`. -/
theorem OneWayRun.toFun_walk {B : WeightedOneWayAuto K Q α} {w : List α} (π : OneWayRun B w) :
    WalkOK B w π.toFun := by
  intro n hn
  rw [π.toFun_eq (by omega), π.toFun_eq (by omega)]
  exact π.step_mem ⟨n, hn⟩

/-- In an unambiguous automaton, every accepting walk agrees with the unique run. -/
theorem walk_eq_run {B : WeightedOneWayAuto K Q α} (hU : IsUnambiguousOneWay B) {w : List α}
    (π : OneWayRun B w) (f : ℕ → Q) (hw : WalkOK B w f) (h0 : B.IsInit (f 0))
    (hk : B.IsFinal (f w.length)) (n : ℕ) (hn : n < w.length + 1) :
    f n = π.states ⟨n, hn⟩ := by
  have h : runOfWalk f hw h0 hk = π := (hU w).elim _ _
  have := congrFun (congrArg OneWayRun.states h) ⟨n, hn⟩
  exact this

/-- `X_i(w) = Ī μ(w₁ ⋯ wᵢ)`: states reachable from `Ī` along the first `i` letters. -/
def Xs [Fintype Q] [DecidableEq Q] (B : WeightedOneWayAuto K Q α) (w : List α) (i : ℕ) : Finset Q :=
  rowAct (initSet B) (muWord B (w.take i))

/-- `Y_i(w) = μ(w_{i+1} ⋯ w_k) T̄`: states co-reachable from `T̄` along the last letters. -/
def Ys [Fintype Q] [DecidableEq Q] (B : WeightedOneWayAuto K Q α) (w : List α) (i : ℕ) : Finset Q :=
  colAct (muWord B (w.drop i)) (finalSet B)

/-- Membership in `X_i(w)` via walks. -/
theorem mem_Xs [Fintype Q] [DecidableEq Q] {B : WeightedOneWayAuto K Q α} {w : List α} {i : ℕ}
    {q : Q} :
    q ∈ Xs B w i ↔ ∃ f : ℕ → Q, B.IsInit (f 0) ∧ f (w.take i).length = q ∧
      WalkOK B (w.take i) f := by
  unfold Xs
  rw [mem_rowAct]
  constructor
  · rintro ⟨p, hp, hm⟩
    obtain ⟨f, h0, h1, hf⟩ := (muWord_iff B _ p q).mp hm
    refine ⟨f, ?_, h1, hf⟩
    rw [h0]
    simpa [initSet] using hp
  · rintro ⟨f, h0, h1, hf⟩
    exact ⟨f 0, by simpa [initSet] using h0, (muWord_iff B _ _ q).mpr ⟨f, rfl, h1, hf⟩⟩

/-- Membership in `Y_i(w)` via walks. -/
theorem mem_Ys [Fintype Q] [DecidableEq Q] {B : WeightedOneWayAuto K Q α} {w : List α} {i : ℕ}
    {p : Q} :
    p ∈ Ys B w i ↔ ∃ f : ℕ → Q, f 0 = p ∧ B.IsFinal (f (w.drop i).length) ∧
      WalkOK B (w.drop i) f := by
  unfold Ys
  rw [mem_colAct]
  constructor
  · rintro ⟨q, hq, hm⟩
    obtain ⟨f, h0, h1, hf⟩ := (muWord_iff B _ p q).mp hm
    refine ⟨f, h0, ?_, hf⟩
    rw [h1]
    simpa [finalSet] using hq
  · rintro ⟨f, h0, h1, hf⟩
    exact ⟨f (w.drop i).length, by simpa [finalSet] using h1,
      (muWord_iff B _ p _).mpr ⟨f, h0, rfl, hf⟩⟩

end TransitionMonoid

/-! ## Section 3: Green's Left Preorder on the Transition Monoid -/

section Green

variable {K Q α : Type} [Fintype Q] [DecidableEq Q]

/-- Membership in the transition monoid `M = μ(α*)`. -/
def InMon (B : WeightedOneWayAuto K Q α) (z : BoolMat Q) : Prop := ∃ v : List α, muWord B v = z

/-- Green's left preorder: `x ≤_L y` iff `x = z y` for some `z ∈ M`. -/
def LLe (B : WeightedOneWayAuto K Q α) (x y : BoolMat Q) : Prop :=
  ∃ z, InMon B z ∧ x = bmul z y

/-- Strict left order `x <_L y`: `x ≤_L y` but not `y ≤_L x`. -/
def LLt (B : WeightedOneWayAuto K Q α) (x y : BoolMat Q) : Prop := LLe B x y ∧ ¬ LLe B y x

/-- Green's `L`-equivalence `x ≡_L y`. -/
def LEquiv (B : WeightedOneWayAuto K Q α) (x y : BoolMat Q) : Prop := LLe B x y ∧ LLe B y x

/-- `1_M ∈ M`. -/
theorem inMon_bone (B : WeightedOneWayAuto K Q α) : InMon B bone := ⟨[], rfl⟩

/-- `M` is closed under products. -/
theorem InMon.mul {B : WeightedOneWayAuto K Q α} {x y : BoolMat Q} (hx : InMon B x)
    (hy : InMon B y) : InMon B (bmul x y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u ++ v, muWord_append B u v⟩

/-- Every `μ(v)` lies in `M`. -/
theorem inMon_muWord (B : WeightedOneWayAuto K Q α) (v : List α) : InMon B (muWord B v) :=
  ⟨v, rfl⟩

/-- `≤_L` is reflexive. -/
theorem LLe.refl (B : WeightedOneWayAuto K Q α) (x : BoolMat Q) : LLe B x x :=
  ⟨bone, inMon_bone B, (bone_bmul x).symm⟩

/-- `≤_L` is transitive. -/
theorem LLe.trans {B : WeightedOneWayAuto K Q α} {x y z : BoolMat Q} (h₁ : LLe B x y)
    (h₂ : LLe B y z) : LLe B x z := by
  obtain ⟨a, ha, rfl⟩ := h₁
  obtain ⟨b, hb, rfl⟩ := h₂
  exact ⟨bmul a b, ha.mul hb, (bmul_assoc a b z).symm⟩

/-- `u v ≤_L v` whenever `u ∈ M`. -/
theorem LLe.mul_left {B : WeightedOneWayAuto K Q α} {u : BoolMat Q} (hu : InMon B u)
    (v : BoolMat Q) : LLe B (bmul u v) v := ⟨u, hu, rfl⟩

/-- `x <_L y ≤_L z` implies `x <_L z`. -/
theorem LLt.trans_le {B : WeightedOneWayAuto K Q α} {x y z : BoolMat Q} (h₁ : LLt B x y)
    (h₂ : LLe B y z) : LLt B x z :=
  ⟨h₁.1.trans h₂, fun h => h₁.2 (h₂.trans h)⟩

/-- `x <_L y` implies `x ≠ y`. -/
theorem LLt.ne {B : WeightedOneWayAuto K Q α} {x y : BoolMat Q} (h : LLt B x y) : x ≠ y := by
  rintro rfl
  exact h.2 (LLe.refl B x)

end Green

/-! ## Section 4: Factors of the Input Word -/

section Factors

variable {α : Type}

/-- The factor `w[s .. e)` (0-based, half-open). -/
def wslice (w : List α) (s e : ℕ) : List α := (w.drop s).take (e - s)

/-- The empty factor. -/
@[simp] theorem wslice_self (w : List α) (s : ℕ) : wslice w s s = [] := by
  simp [wslice]

/-- Factors concatenate: `w[s .. e) = w[s .. m) ++ w[m .. e)` for `s ≤ m ≤ e`. -/
theorem wslice_append (w : List α) {s m e : ℕ} (hsm : s ≤ m) (hme : m ≤ e) :
    wslice w s e = wslice w s m ++ wslice w m e := by
  unfold wslice
  rw [show e - s = (m - s) + (e - m) by omega, List.take_add, List.drop_drop,
    show s + (m - s) = m by omega]

/-- A one-letter factor. -/
theorem wslice_succ (w : List α) {s : ℕ} (hs : s < w.length) : wslice w s (s + 1) = [w[s]] := by
  unfold wslice
  rw [List.drop_eq_getElem_cons hs, Nat.add_sub_cancel_left, List.take_succ_cons, List.take_zero]

/-- `drop s w = w[s .. e) ++ drop e w` for `s ≤ e`. -/
theorem drop_eq_wslice_append (w : List α) {s e : ℕ} (hse : s ≤ e) :
    w.drop s = wslice w s e ++ w.drop e := by
  unfold wslice
  conv_lhs => rw [← List.take_append_drop (e - s) (w.drop s)]
  rw [List.drop_drop, show s + (e - s) = e by omega]

/-- The factor reaching the end of the word is a suffix. -/
theorem wslice_length (w : List α) (s : ℕ) : wslice w s w.length = w.drop s := by
  unfold wslice
  exact List.take_of_length_le (by simp)

end Factors

section SliceMonoid

variable {K Q α : Type} [Fintype Q] [DecidableEq Q]

/-- `μ(w[s .. e))`. -/
def ms (B : WeightedOneWayAuto K Q α) (w : List α) (s e : ℕ) : BoolMat Q :=
  muWord B (wslice w s e)

/-- `μ` of the empty factor is `1_M`. -/
@[simp] theorem ms_self (B : WeightedOneWayAuto K Q α) (w : List α) (s : ℕ) :
    ms B w s s = bone := by
  simp [ms, muWord]

/-- `μ(w[s .. e)) = μ(w[s .. m)) μ(w[m .. e))`. -/
theorem ms_split (B : WeightedOneWayAuto K Q α) (w : List α) {s m e : ℕ} (hsm : s ≤ m)
    (hme : m ≤ e) : ms B w s e = bmul (ms B w s m) (ms B w m e) := by
  unfold ms
  rw [wslice_append w hsm hme, muWord_append]

/-- Peeling the first letter: `μ(w[s .. e)) = μ(w[s]) μ(w[s + 1 .. e))`. -/
theorem ms_cons (B : WeightedOneWayAuto K Q α) (w : List α) {s e : ℕ} (hse : s < e)
    (hs : s < w.length) : ms B w s e = bmul (mu B w[s]) (ms B w (s + 1) e) := by
  rw [ms_split B w (Nat.le_succ s) hse]
  unfold ms
  rw [wslice_succ w hs, muWord_singleton]

/-- Appending the last letter: `μ(w[s .. e + 1)) = μ(w[s .. e)) μ(w[e])`. -/
theorem ms_snoc (B : WeightedOneWayAuto K Q α) (w : List α) {s e : ℕ} (hse : s ≤ e)
    (he : e < w.length) : ms B w s (e + 1) = bmul (ms B w s e) (mu B w[e]) := by
  rw [ms_split B w hse (Nat.le_succ e)]
  unfold ms
  rw [wslice_succ w he, muWord_singleton]

/-- `X_0 = Ī`. -/
theorem Xs_zero (B : WeightedOneWayAuto K Q α) (w : List α) : Xs B w 0 = initSet B := by
  simp [Xs, muWord, rowAct_bone]

/-- `X_{i+1} = X_i μ(w[i])`. -/
theorem Xs_succ (B : WeightedOneWayAuto K Q α) (w : List α) {i : ℕ} (hi : i < w.length) :
    Xs B w (i + 1) = rowAct (Xs B w i) (mu B w[i]) := by
  have h : w.take (i + 1) = w.take i ++ [w[i]] := by
    have h1 := wslice_append w (Nat.zero_le i) (Nat.le_succ i)
    simp only [wslice, List.drop_zero, Nat.sub_zero] at h1
    rw [h1, ← wslice, wslice_succ w hi]
  unfold Xs
  rw [h, muWord_append, muWord_singleton, rowAct_bmul]

/-- `Y_i = μ(w[i]) Y_{i+1}`. -/
theorem Ys_pred (B : WeightedOneWayAuto K Q α) (w : List α) {i : ℕ} (hi : i < w.length) :
    Ys B w i = colAct (mu B w[i]) (Ys B w (i + 1)) := by
  unfold Ys
  rw [List.drop_eq_getElem_cons hi, muWord, colAct_bmul]

/-- `Y_{|w|} = T̄`. -/
theorem Ys_length (B : WeightedOneWayAuto K Q α) (w : List α) : Ys B w w.length = finalSet B := by
  simp [Ys, muWord, colAct_bone]

/-- `Y_s = μ(w[s .. e)) Y_e` for `s ≤ e`. -/
theorem Ys_eq_ms (B : WeightedOneWayAuto K Q α) (w : List α) {s e : ℕ} (hse : s ≤ e) :
    Ys B w s = colAct (ms B w s e) (Ys B w e) := by
  unfold Ys ms
  rw [drop_eq_wslice_append w hse, muWord_append, colAct_bmul]

end SliceMonoid

/-! ## Section 5: The Deterministic Two-Way Automaton of Theorem 1 -/

/-- States of the deterministic two-way automaton `𝒟`, one constructor per family
`Q₀, …, Q₄` of the proof of Theorem 1. -/
inductive DetState (Q α : Type) where
  -- `Q₀`: the initial left-to-right sweep.
  | scan : DetState Q α
  -- `Q₁ ⊆ 𝒫(Q)`: the right-to-left sweep computing `μ(v) T̄` for the suffix `v` read so far.
  | back (Y : Finset Q) : DetState Q α
  -- `Q₂ ⊆ 𝒫(Q)²`: the pair `(X_i, Y_i)`.
  | pair (X Y : Finset Q) : DetState Q α
  -- `Q₃ ⊆ α × M × 𝒫(Q)²`: forward search, storing the letter `a` and `μ(u)` for the factor `u`.
  | fwd (a : α) (x : BoolMat Q) (X Y : Finset Q) : DetState Q α
  -- `Q₄ ⊆ M² × 𝒫(Q)²`: backward return, storing `μ(a u)` and `μ(v)` for the suffix `v` of `u`.
  | ret (x y : BoolMat Q) (X Y : Finset Q) : DetState Q α

/-- `DetState Q α` is a sum of five finite families. -/
def detStateEquiv (Q α : Type) :
    DetState Q α ≃ Unit ⊕ Finset Q ⊕ (Finset Q × Finset Q) ⊕
      (α × BoolMat Q × Finset Q × Finset Q) ⊕ (BoolMat Q × BoolMat Q × Finset Q × Finset Q) where
  toFun
    | .scan => .inl ()
    | .back Y => .inr (.inl Y)
    | .pair X Y => .inr (.inr (.inl (X, Y)))
    | .fwd a x X Y => .inr (.inr (.inr (.inl (a, x, X, Y))))
    | .ret x y X Y => .inr (.inr (.inr (.inr (x, y, X, Y))))
  invFun
    | .inl _ => .scan
    | .inr (.inl Y) => .back Y
    | .inr (.inr (.inl (X, Y))) => .pair X Y
    | .inr (.inr (.inr (.inl (a, x, X, Y)))) => .fwd a x X Y
    | .inr (.inr (.inr (.inr (x, y, X, Y)))) => .ret x y X Y
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with _ | _ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> rfl

/-- The state set of `𝒟` is finite whenever `Q` and the alphabet are. -/
instance instFintypeDetState {Q α : Type} [Fintype Q] [DecidableEq Q] [Fintype α] :
    Fintype (DetState Q α) :=
  Fintype.ofEquiv _ (detStateEquiv Q α).symm

section Construction

variable {K Q α : Type} [Fintype Q] [DecidableEq Q]

open Classical in
/-- The unique move `(direction, target, weight)` of `𝒟` from a state on a tape symbol.
The flag `pub` selects the printed `⊣`-move of `Q₃` (target `T̄`) instead of the repaired one
(target `x T̄`); every other move is shared. -/
noncomputable def detMove [Semiring K] (B : WeightedOneWayAuto K Q α) (pub : Bool) :
    DetState Q α → TapeSym α → Option (Dir × DetState Q α × K)
  | .scan, .sym _ => some (.R, .scan, 1)
  | .scan, .rightEnd => some (.L, .back (finalSet B), 1)
  | .back Y, .sym a => some (.L, .back (colAct (mu B a) Y), 1)
  | .back Y, .leftEnd =>
      if h : ∃! p, B.IsInit p ∧ p ∈ Y then
        some (.R, .pair (initSet B) Y, (B.init (Classical.choose h.exists)).getD 0)
      else none
  | .pair X Y, .sym a => some (.R, .fwd a bone X Y, 1)
  | .fwd a x X Y, .sym b =>
      if h : LLe B (bmul x (mu B b)) (bmul (mu B a) (bmul x (mu B b))) then
        some (.L, .ret (bmul (mu B a) x) bone X (colAct (Classical.choose h) Y), 1)
      else some (.R, .fwd a (bmul x (mu B b)) X Y, 1)
  | .fwd a x X _, .rightEnd =>
      some (.L, .ret (bmul (mu B a) x) bone X
        (if pub then finalSet B else colAct x (finalSet B)), 1)
  | .ret x y X Y, .sym c =>
      if x = bmul (mu B c) y then
        if h : ∃! pq : Q × Q, pq.1 ∈ X ∧ pq.2 ∈ Y ∧ B.HasTrans pq.1 c pq.2 then
          some (.R, .pair (rowAct X (mu B c)) Y,
            (B.trans (Classical.choose h.exists).1 c (Classical.choose h.exists).2).getD 0)
        else none
      else if LLt B x (bmul (mu B c) y) then some (.L, .ret x (bmul (mu B c) y) X Y, 1)
      else none
  | _, _ => none

/-- No move of `𝒟` goes left from `⊢`. -/
theorem detMove_leftEnd [Semiring K] (B : WeightedOneWayAuto K Q α) (pub : Bool)
    (s : DetState Q α) {r : Dir × DetState Q α × K}
    (h : detMove B pub s .leftEnd = some r) : r.1 = .R := by
  cases s <;> simp only [detMove, reduceCtorEq] at h
  split at h
  · cases h
    rfl
  · cases h

/-- No move of `𝒟` goes right from `⊣`. -/
theorem detMove_rightEnd [Semiring K] (B : WeightedOneWayAuto K Q α) (pub : Bool)
    (s : DetState Q α) {r : Dir × DetState Q α × K}
    (h : detMove B pub s .rightEnd = some r) : r.1 = .L := by
  cases s <;> simp only [detMove, reduceCtorEq, Option.some.injEq] at h <;> rw [← h]

open Classical in
/-- Equation for the move on `⊢` out of `Q₁`. -/
theorem detMove_back_leftEnd [Semiring K] (B : WeightedOneWayAuto K Q α) (pub : Bool)
    (Y : Finset Q) :
    detMove B pub (.back Y) .leftEnd =
      if h : ∃! p, B.IsInit p ∧ p ∈ Y then
        some (.R, .pair (initSet B) Y, (B.init (Classical.choose h.exists)).getD 0)
      else none := rfl

open Classical in
/-- Equation for the moves on a letter out of `Q₃`. -/
theorem detMove_fwd_sym [Semiring K] (B : WeightedOneWayAuto K Q α) (pub : Bool) (a : α)
    (x : BoolMat Q) (X Y : Finset Q) (b : α) :
    detMove B pub (.fwd a x X Y) (.sym b) =
      if h : LLe B (bmul x (mu B b)) (bmul (mu B a) (bmul x (mu B b))) then
        some (.L, .ret (bmul (mu B a) x) bone X (colAct (Classical.choose h) Y), 1)
      else some (.R, .fwd a (bmul x (mu B b)) X Y, 1) := rfl

open Classical in
/-- Equation for the moves on a letter out of `Q₄`. -/
theorem detMove_ret_sym [Semiring K] (B : WeightedOneWayAuto K Q α) (pub : Bool)
    (x y : BoolMat Q) (X Y : Finset Q) (c : α) :
    detMove B pub (.ret x y X Y) (.sym c) =
      if x = bmul (mu B c) y then
        if h : ∃! pq : Q × Q, pq.1 ∈ X ∧ pq.2 ∈ Y ∧ B.HasTrans pq.1 c pq.2 then
          some (.R, .pair (rowAct X (mu B c)) Y,
            (B.trans (Classical.choose h.exists).1 c (Classical.choose h.exists).2).getD 0)
        else none
      else if LLt B x (bmul (mu B c) y) then some (.L, .ret x (bmul (mu B c) y) X Y, 1)
      else none := rfl

open Classical in
/-- Transition weights of `𝒟`, read off from the unique move `detMove`. -/
noncomputable def detTrans [Semiring K] (B : WeightedOneWayAuto K Q α) (pub : Bool)
    (p : DetState Q α) (s : TapeSym α) (d : Dir) (q : DetState Q α) : Option K :=
  match detMove B pub p s with
  | some (d', q', k) => if d' = d ∧ q' = q then some k else none
  | none => none

/-- A transition of `𝒟` exists exactly when it is the unique move. -/
theorem detTrans_isSome_iff [Semiring K] (B : WeightedOneWayAuto K Q α) (pub : Bool)
    (p : DetState Q α) (s : TapeSym α) (d : Dir) (q : DetState Q α) :
    (detTrans B pub p s d q).isSome = true ↔ ∃ k, detMove B pub p s = some (d, q, k) := by
  unfold detTrans
  split
  · rename_i d' q' k hm
    rw [hm]
    by_cases hc : d' = d ∧ q' = q
    · obtain ⟨rfl, rfl⟩ := hc
      simp
    · simp only [hc, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff, not_exists,
        Option.some.injEq, Prod.mk.injEq, not_and]
      intro k' h1 h2 _
      exact hc ⟨h1, h2⟩
  · rename_i hm
    simp [hm]

/-- The weight of the transition given by a move. -/
theorem detTrans_eq_of_move [Semiring K] {B : WeightedOneWayAuto K Q α} {pub : Bool}
    {p q : DetState Q α} {s : TapeSym α} {d : Dir} {k : K}
    (h : detMove B pub p s = some (d, q, k)) : detTrans B pub p s d q = some k := by
  unfold detTrans
  rw [h]
  simp

open Classical in
/-- Final weights of `𝒟`: a state `(X, T̄) ∈ Q₂` with a unique `p ∈ X ∩ T̄` is final with
weight `T(p)`. -/
noncomputable def detFinal [Semiring K] (B : WeightedOneWayAuto K Q α) :
    DetState Q α → Option K
  | .pair X Y =>
      if h : Y = finalSet B ∧ ∃! p, p ∈ X ∧ B.IsFinal p then
        some ((B.final (Classical.choose h.2.exists)).getD 0)
      else none
  | _ => none

/-- The two-way automaton `𝒟` of Theorem 1 (general form, with the `⊣`-move flag `pub`). -/
noncomputable def detTwoWayGen [Semiring K] (B : WeightedOneWayAuto K Q α) (pub : Bool) :
    WeightedTwoWayAuto K (DetState Q α) α where
  init s := match s with
    | .scan => some 1
    | _ => none
  final := detFinal B
  trans := detTrans B pub
  endmark_left_wf p q := by
    cases h : detTrans B pub p .leftEnd .L q with
    | none => rfl
    | some k =>
        obtain ⟨k', hm⟩ := (detTrans_isSome_iff B pub p .leftEnd .L q).mp (by simp [h])
        cases detMove_leftEnd B pub p hm
  endmark_right_wf p q := by
    cases h : detTrans B pub p .rightEnd .R q with
    | none => rfl
    | some k =>
        obtain ⟨k', hm⟩ := (detTrans_isSome_iff B pub p .rightEnd .R q).mp (by simp [h])
        cases detMove_rightEnd B pub p hm

/-- The transition weights of `detTwoWayGen B pub` are `detTrans B pub`. -/
theorem detTwoWayGen_trans [Semiring K] (B : WeightedOneWayAuto K Q α) (pub : Bool) :
    (detTwoWayGen B pub).trans = detTrans B pub := rfl

/-- **Theorem 1 construction (repaired):** the deterministic two-way automaton equivalent to an
unambiguous one-way automaton `B`. -/
noncomputable def detTwoWayOfUnambig [Semiring K] (B : WeightedOneWayAuto K Q α) :
    WeightedTwoWayAuto K (DetState Q α) α :=
  detTwoWayGen B false

/-- The printed variant of the construction, whose `⊣`-move of `Q₃` targets `T̄`. -/
noncomputable def detTwoWayPrintedEndMove [Semiring K] (B : WeightedOneWayAuto K Q α) :
    WeightedTwoWayAuto K (DetState Q α) α :=
  detTwoWayGen B true

/-- `𝒟` is deterministic (Definition 9) for every one-way automaton `B`, unambiguous or not,
and for both variants of the `⊣`-move. -/
theorem detTwoWayGen_isDeterministic [Semiring K] (B : WeightedOneWayAuto K Q α) (pub : Bool) :
    IsDeterministic (detTwoWayGen B pub) where
  init_unique {p q} hp hq := by
    cases p <;> cases q <;> first | rfl | simp [WeightedTwoWayAuto.IsInit, detTwoWayGen] at hp hq
  trans_det {p s d₁ d₂ q₁ q₂} h₁ h₂ := by
    obtain ⟨k₁, hm₁⟩ := (detTrans_isSome_iff B pub p s d₁ q₁).mp h₁
    obtain ⟨k₂, hm₂⟩ := (detTrans_isSome_iff B pub p s d₂ q₂).mp h₂
    rw [hm₁] at hm₂
    simp only [Option.some.injEq, Prod.mk.injEq] at hm₂
    exact ⟨hm₂.1, hm₂.2.1⟩
  final_no_rightEnd {p} hp d q h := by
    obtain ⟨k, hm⟩ := (detTrans_isSome_iff B pub p .rightEnd d q).mp h
    cases p <;> simp [WeightedTwoWayAuto.IsFinal, detTwoWayGen, detFinal, detMove] at hp hm

/-- `detTwoWayOfUnambig B` is deterministic, unconditionally. -/
theorem detTwoWay_isDeterministic [Semiring K] (B : WeightedOneWayAuto K Q α) :
    IsDeterministic (detTwoWayOfUnambig B) :=
  detTwoWayGen_isDeterministic B false

end Construction

/-! ## Section 6: Weighted Reachability in Two-Way Automata -/

section ReachSection

variable {K S α : Type} [Semiring K]

/-- `Reach A w P c c' k`: a valid chain of steps of `A` on `w` leads from configuration `c` to
`c'` with ordered weight product `k`, and every configuration on the way satisfies `P`. -/
inductive Reach (A : WeightedTwoWayAuto K S α) (w : List α) (P : S × ℕ → Prop) (c : S × ℕ) :
    S × ℕ → K → Prop where
  -- The empty chain.
  | refl : P c → Reach A w P c c 1
  -- Extend a chain by one transition.
  | step {c' c'' : S × ℕ} {k t : K} (d : Dir) : Reach A w P c c' k → stepRel c'.2 d c''.2 →
      A.trans c'.1 (tapeAt w c'.2) d c''.1 = some t → P c'' → Reach A w P c c'' (k * t)

namespace Reach

variable {A : WeightedTwoWayAuto K S α} {w : List α} {P : S × ℕ → Prop}

/-- One step with an explicit weight equation. -/
theorem step' {c c' c'' : S × ℕ} {k t k' : K} (d : Dir) (h : Reach A w P c c' k)
    (hs : stepRel c'.2 d c''.2) (ht : A.trans c'.1 (tapeAt w c'.2) d c''.1 = some t)
    (hp : P c'') (hk : k * t = k') : Reach A w P c c'' k' :=
  hk ▸ Reach.step d h hs ht hp

/-- A single transition. -/
theorem single {c c'' : S × ℕ} {t : K} (d : Dir) (hc : P c) (hs : stepRel c.2 d c''.2)
    (ht : A.trans c.1 (tapeAt w c.2) d c''.1 = some t) (hp : P c'') : Reach A w P c c'' t :=
  step' d (Reach.refl hc) hs ht hp (one_mul t)

/-- Concatenation of chains multiplies weights in order. -/
theorem trans {c c' c'' : S × ℕ} {k₁ k₂ : K} (h₁ : Reach A w P c c' k₁)
    (h₂ : Reach A w P c' c'' k₂) : Reach A w P c c'' (k₁ * k₂) := by
  induction h₂ with
  | refl _ => rw [mul_one]; exact h₁
  | step d _ hs ht hp ih =>
      rw [← mul_assoc]
      exact Reach.step d ih hs ht hp

/-- Concatenation with an explicit weight equation. -/
theorem trans' {c c' c'' : S × ℕ} {k₁ k₂ k : K} (h₁ : Reach A w P c c' k₁)
    (h₂ : Reach A w P c' c'' k₂) (hk : k₁ * k₂ = k) : Reach A w P c c'' k :=
  hk ▸ h₁.trans h₂

/-- Weakening the invariant. -/
theorem mono {P' : S × ℕ → Prop} (hPP : ∀ x, P x → P' x) {c c' : S × ℕ} {k : K}
    (h : Reach A w P c c' k) : Reach A w P' c c' k := by
  induction h with
  | refl hc => exact Reach.refl (hPP _ hc)
  | step d _ hs ht hp ih => exact Reach.step d ih hs ht (hPP _ hp)

/-- A chain is a walk segment whose `chainProd` is the recorded weight. -/
theorem toWalkSeg {c c' : S × ℕ} {k : K} (h : Reach A w P c c' k) :
    ∃ s : WalkSeg A w, s.head = c ∧ s.last = c' ∧ TwoWayRun.chainProd A w s.configs = k ∧
      ∀ x ∈ s.configs, P x := by
  induction h with
  | refl hc =>
      exact ⟨WalkSeg.singleton c, rfl, rfl, rfl, fun x hx => by
        simp only [WalkSeg.singleton, List.mem_singleton] at hx
        exact hx ▸ hc⟩
  | @step c' c'' k t d _ hs ht hp ih =>
      obtain ⟨s, hh, hl, hc, hP⟩ := ih
      have hbr : ∃ d' : Dir, stepRel s.last.2 d' (WalkSeg.singleton (A := A) (w := w) c'').head.2 ∧
          A.HasTrans s.last.1 (tapeAt w s.last.2) d'
            (WalkSeg.singleton (A := A) (w := w) c'').head.1 := by
        refine ⟨d, ?_, ?_⟩
        · rw [hl]
          exact hs
        · rw [hl]
          simp [WalkSeg.singleton, WalkSeg.head, WeightedTwoWayAuto.HasTrans, ht]
      refine ⟨s.append (WalkSeg.singleton c'') hbr, ?_, ?_, ?_, ?_⟩
      · rw [WalkSeg.append_head]
        exact hh
      · rw [WalkSeg.append_last]
        rfl
      · have hl' : s.configs.getLast s.nonempty = c' := hl
        show TwoWayRun.chainProd A w (s.configs ++ [c'']) = k * t
        rw [WalkSeg.chainProd_append_nonempty A w s.configs s.nonempty [c'']
          (List.cons_ne_nil _ _), hl', hc]
        have hw : TwoWayRun.stepWeight A w (c'.1, c'.2) (c''.1, c''.2) = t :=
          WalkSeg.stepWeight_eq_of_trans hs ht
        simp only [List.head_cons]
        rw [show c' = (c'.1, c'.2) from rfl, show c'' = (c''.1, c''.2) from rfl, hw]
        simp [TwoWayRun.chainProd]
      · intro x hx
        simp only [WalkSeg.append, List.mem_append, List.mem_singleton,
          WalkSeg.singleton] at hx
        rcases hx with hx | rfl
        · exact hP x hx
        · exact hp

/-- A chain from an initial configuration `(p₀, 1)` to a final configuration at `⊣` is a run,
whose weight is `I(p₀) ⊗ k ⊗ T(p_f)`. -/
theorem toRun {p₀ pf : S} {k i f : K} (h : Reach A w P (p₀, 1) (pf, w.length + 1) k)
    (hi : A.init p₀ = some i) (hf : A.final pf = some f) :
    ∃ ρ : TwoWayRun A w, ρ.weight = i * k * f := by
  obtain ⟨s, hh, hl, hc, _⟩ := h.toWalkSeg
  have hh' : s.configs.head s.nonempty = (p₀, 1) := hh
  have hl' : s.configs.getLast s.nonempty = (pf, w.length + 1) := hl
  refine ⟨⟨s.configs, s.nonempty, by rw [hh'], by rw [hl'],
    by simp [hh', WeightedTwoWayAuto.IsInit, hi], by simp [hl', WeightedTwoWayAuto.IsFinal, hf],
    s.valid_steps⟩, ?_⟩
  unfold TwoWayRun.weight
  simp only [hh', hl', hi, hf, hc, Option.getD_some]

end Reach

omit [Semiring K] in
/-- Two runs, or a run and a chain, of a deterministic automaton agree on common indices. -/
private theorem det_agree {A : WeightedTwoWayAuto K S α} (hD : IsDeterministic A) {w : List α}
    (ρ : TwoWayRun A w) (s : WalkSeg A w) {p₀ : S} (hs : s.head = (p₀, 1)) (hp₀ : A.IsInit p₀) :
    ∀ j (h₁ : j < ρ.configs.length) (h₂ : j < s.configs.length),
      ρ.configs[j]'h₁ = s.configs[j]'h₂ := by
  intro j
  induction j with
  | zero =>
      intro h₁ h₂
      have e₁ : ρ.configs[0] = ρ.configs.head ρ.nonempty := by rw [List.head_eq_getElem]
      have e₂ : s.configs[0] = s.configs.head s.nonempty := by rw [List.head_eq_getElem]
      have hs' : s.configs.head s.nonempty = (p₀, 1) := hs
      rw [e₁, e₂, hs']
      exact Prod.ext (hD.init_unique ρ.head_init hp₀) ρ.head_pos
  | succ m ih =>
      intro h₁ h₂
      have hm := ih (Nat.lt_of_succ_lt h₁) (Nat.lt_of_succ_lt h₂)
      obtain ⟨d₁, hr₁, ht₁⟩ := ρ.valid_steps m h₁
      obtain ⟨d₂, hr₂, ht₂⟩ := s.valid_steps m h₂
      rw [hm] at hr₁ ht₁
      obtain ⟨hd, hq⟩ := hD.trans_det ht₁ ht₂
      subst hd
      exact Prod.ext hq (stepRel_pos_unique hr₁ hr₂)

/-- A deterministic automaton has no run on `w` when its unique computation from the initial
configuration gets stuck before ever visiting a final configuration at `⊣`. -/
theorem isEmpty_of_stuck {A : WeightedTwoWayAuto K S α} (hD : IsDeterministic A) {w : List α}
    {P : S × ℕ → Prop} {p₀ : S} {cs : S × ℕ} {k : K} (h : Reach A w P (p₀, 1) cs k)
    (hp₀ : A.IsInit p₀) (hP : ∀ x, P x → ¬ (A.IsFinal x.1 ∧ x.2 = w.length + 1))
    (hstuck : ∀ d q, ¬ A.HasTrans cs.1 (tapeAt w cs.2) d q) : IsEmpty (TwoWayRun A w) := by
  obtain ⟨s, hh, hl, _, hPs⟩ := h.toWalkSeg
  refine ⟨fun ρ => ?_⟩
  have hag := det_agree hD ρ s hh hp₀
  have hρ := List.length_pos_of_ne_nil ρ.nonempty
  have hsl := List.length_pos_of_ne_nil s.nonempty
  by_cases hle : ρ.configs.length ≤ s.configs.length
  · have hj₁ : ρ.configs.length - 1 < ρ.configs.length := by omega
    have hj₂ : ρ.configs.length - 1 < s.configs.length := by omega
    have e := hag _ hj₁ hj₂
    rw [← List.getLast_eq_getElem ρ.nonempty] at e
    apply hP _ (hPs _ (e ▸ List.getElem_mem hj₂))
    exact ⟨ρ.last_final, ρ.last_pos⟩
  · have hj₁ : s.configs.length - 1 + 1 < ρ.configs.length := by omega
    have hj₂ : s.configs.length - 1 < s.configs.length := by omega
    have e := hag _ (Nat.lt_of_succ_lt hj₁) hj₂
    have hl' : s.configs[s.configs.length - 1] = cs := by
      rw [← List.getLast_eq_getElem s.nonempty]
      exact hl
    rw [hl'] at e
    obtain ⟨d, _, ht⟩ := ρ.valid_steps _ hj₁
    rw [e] at ht
    exact hstuck d _ ht

end ReachSection

/-! ## Section 7: Unambiguity Makes the Guards of `𝒟` Exact -/

section Guards

variable {K Q α : Type} [Fintype Q] [DecidableEq Q] {B : WeightedOneWayAuto K Q α} {w : List α}

/-- Initial guard: in an unambiguous automaton with a run `π` on `w`, `Ī ∩ Y_0 = {π₀}`. -/
theorem init_guard_iff (hU : IsUnambiguousOneWay B) (π : OneWayRun B w) (p : Q) :
    (B.IsInit p ∧ p ∈ Ys B w 0) ↔ p = π.states ⟨0, by omega⟩ := by
  constructor
  · rintro ⟨hp, hY⟩
    obtain ⟨f, h0, hfin, hf⟩ := mem_Ys.mp hY
    simp only [List.drop_zero] at hfin hf
    rw [← h0]
    exact walk_eq_run hU π f hf (h0 ▸ hp) hfin 0 (by omega)
  · rintro rfl
    refine ⟨π.init_mem, mem_Ys.mpr ⟨π.toFun, π.toFun_eq _, ?_, ?_⟩⟩
    · simp only [List.drop_zero]
      rw [π.toFun_eq (by omega)]
      exact π.final_mem
    · simpa using π.toFun_walk

/-- Final guard: in an unambiguous automaton with a run `π` on `w`, `X_k ∩ T̄ = {π_k}`. -/
theorem final_guard_iff (hU : IsUnambiguousOneWay B) (π : OneWayRun B w) (p : Q) :
    (p ∈ Xs B w w.length ∧ B.IsFinal p) ↔ p = π.states (Fin.last w.length) := by
  constructor
  · rintro ⟨hX, hp⟩
    obtain ⟨f, h0, h1, hf⟩ := mem_Xs.mp hX
    simp only [List.take_length] at h1 hf
    rw [← h1]
    exact walk_eq_run hU π f hf h0 (h1 ▸ hp) w.length (by omega)
  · rintro rfl
    refine ⟨mem_Xs.mpr ⟨π.toFun, ?_, ?_, ?_⟩, π.final_mem⟩
    · rw [π.toFun_eq (by omega)]
      exact π.init_mem
    · simp only [List.take_length]
      exact π.toFun_eq (by omega)
    · simpa using π.toFun_walk

/-- Transition guard: in an unambiguous automaton with a run `π` on `w`, the only transition
`(p, w[i], q)` with `p ∈ X_i` and `q ∈ Y_{i+1}` is `(π_i, w[i], π_{i+1})`. -/
theorem trans_guard_iff (hU : IsUnambiguousOneWay B) (π : OneWayRun B w) {i : ℕ}
    (hi : i < w.length) (pq : Q × Q) :
    (pq.1 ∈ Xs B w i ∧ pq.2 ∈ Ys B w (i + 1) ∧ B.HasTrans pq.1 w[i] pq.2) ↔
      pq = (π.states ⟨i, by omega⟩, π.states ⟨i + 1, by omega⟩) := by
  obtain ⟨p, q⟩ := pq
  constructor
  · rintro ⟨hX, hY, ht⟩
    simp only at hX hY ht
    obtain ⟨f, hf0, hf1, hf⟩ := mem_Xs.mp hX
    obtain ⟨g, hg0, hg1, hg⟩ := mem_Ys.mp hY
    have hlt : (w.take i).length = i := by simp; omega
    have hm : WalkOK B [w[i]] (fun n => if n = 0 then p else q) := by
      intro n hn
      simp only [List.length_singleton, Nat.lt_one_iff] at hn
      subst hn
      simpa using ht
    have h1 := hf.append hm (by simpa using hf1)
    have h2 := h1.append hg (by
      simp only [List.length_append, List.length_singleton, hlt]
      simp only [show ¬ (i + 1 ≤ i) by omega, ↓reduceIte, Nat.add_sub_cancel_left, one_ne_zero,
        hg0])
    have hw : w.take i ++ [w[i]] ++ w.drop (i + 1) = w := by
      rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hi,
        List.take_append_drop]
    rw [hw] at h2
    simp only [List.length_append, List.length_singleton, hlt] at h2
    have hdl : (w.drop (i + 1)).length = w.length - (i + 1) := by simp
    have e0 := walk_eq_run hU π _ h2 (by simpa using hf0)
      (by
        by_cases hk : w.length ≤ i + 1
        · have hk' : w.length = i + 1 := by omega
          simp only [hk, ↓reduceIte]
          rw [hk']
          simp only [show ¬ (i + 1 ≤ i) by omega, ↓reduceIte, Nat.add_sub_cancel_left,
            one_ne_zero]
          rw [← hg0]
          rw [hdl, hk', Nat.sub_self] at hg1
          exact hg1
        · simp only [hk, ↓reduceIte]
          rw [hdl] at hg1
          exact hg1)
    have ei := e0 i (by omega)
    have ei1 := e0 (i + 1) (by omega)
    simp only [show i ≤ i + 1 by omega, le_refl, ↓reduceIte] at ei
    simp only [le_refl, show ¬ (i + 1 ≤ i) by omega, ↓reduceIte, Nat.add_sub_cancel_left,
      one_ne_zero] at ei1
    have hfi : f i = p := by
      have h := hf1
      rwa [hlt] at h
    rw [hfi] at ei
    rw [← ei, ← ei1]
  · rintro ⟨⟩
    refine ⟨mem_Xs.mpr ⟨π.toFun, ?_, ?_, π.toFun_walk.take i⟩,
      mem_Ys.mpr ⟨fun n => π.toFun (n + (i + 1)), ?_, ?_, π.toFun_walk.drop (i + 1)⟩, ?_⟩
    · rw [π.toFun_eq (by omega)]
      exact π.init_mem
    · simp only [List.length_take, show min i w.length = i by omega]
      exact π.toFun_eq _
    · simp only [Nat.zero_add]
      exact π.toFun_eq _
    · simp only [List.length_drop, show w.length - (i + 1) + (i + 1) = w.length by omega]
      rw [π.toFun_eq (by omega)]
      exact π.final_mem
    · exact π.step_mem ⟨i, hi⟩

/-- Without a run of `B` on `w`, the initial guard of `𝒟` has no witness. -/
theorem no_init_guard (hne : IsEmpty (OneWayRun B w)) : ¬ ∃ p, B.IsInit p ∧ p ∈ Ys B w 0 := by
  rintro ⟨p, hp, hY⟩
  obtain ⟨f, h0, hfin, hf⟩ := mem_Ys.mp hY
  simp only [List.drop_zero] at hfin hf
  exact hne.false (runOfWalk f hf (h0 ▸ hp) hfin)

end Guards

/-! ## Section 8: The Computation of `𝒟` Phase by Phase -/

section Phases

variable {K Q α : Type} [Semiring K] [Fintype Q] [DecidableEq Q]
variable (B : WeightedOneWayAuto K Q α) (pub : Bool) (w : List α)

/-- The forward search from `w[i]` continues past cell `c + 1`: `μ(w[i .. c)) <_L μ(w[i+1 .. c))`
fails to be an `L`-equivalence, i.e. `μ(w[i+1 .. c)) ≰_L μ(w[i .. c))`. -/
def Strict (i c : ℕ) : Prop := ¬ LLe B (ms B w (i + 1) c) (ms B w i c)

/-- `Q₀` sweeps right across the input with weight `1`. -/
theorem reach_scan (P : DetState Q α × ℕ → Prop) (hP : ∀ j, P (.scan, j)) :
    ∀ j ≤ w.length, Reach (detTwoWayGen B pub) w P (.scan, 1) (.scan, j + 1) 1 := by
  intro j
  induction j with
  | zero => exact fun _ => Reach.refl (hP 1)
  | succ j ih =>
      intro hj
      refine Reach.step' .R (ih (by omega)) rfl ?_ (hP _) (mul_one 1)
      show detTrans B pub _ (tapeAt w (j + 1)) _ _ = _
      rw [tapeAt_succ_lt w (by omega)]
      exact detTrans_eq_of_move rfl

/-- `Q₁` sweeps left computing `Y_j = μ(w[j ..]) T̄` with weight `1`. -/
theorem reach_back (P : DetState Q α × ℕ → Prop) (hP : ∀ Y j, P (.back Y, j)) :
    ∀ m ≤ w.length, Reach (detTwoWayGen B pub) w P (.back (Ys B w w.length), w.length)
      (.back (Ys B w (w.length - m)), w.length - m) 1 := by
  intro m
  induction m with
  | zero => exact fun _ => Reach.refl (hP _ _)
  | succ m ih =>
      intro hm
      have hj : w.length - m = (w.length - (m + 1)) + 1 := by omega
      have ih' := ih (by omega)
      rw [hj] at ih'
      have hlt : w.length - (m + 1) < w.length := by omega
      refine Reach.step' .L ih' ⟨Nat.succ_pos _, rfl⟩ ?_ (hP _ _) (mul_one 1)
      show detTrans B pub _ (tapeAt w (w.length - (m + 1) + 1)) _ _ = _
      rw [tapeAt_succ_lt w hlt]
      exact detTrans_eq_of_move (by rw [Ys_pred B w hlt]; rfl)

/-- The prefix `Q₀ → Q₁` of every computation of `𝒟`, ending on `⊢` in state `Y_0`. -/
theorem reach_prefix (P : DetState Q α × ℕ → Prop) (hP₀ : ∀ j, P (.scan, j))
    (hP₁ : ∀ Y j, P (.back Y, j)) :
    Reach (detTwoWayGen B pub) w P (.scan, 1) (.back (Ys B w 0), 0) 1 := by
  have h1 := reach_scan B pub w P hP₀ w.length le_rfl
  have h2 : Reach (detTwoWayGen B pub) w P (.scan, w.length + 1)
      (.back (Ys B w w.length), w.length) 1 := by
    refine Reach.single .L (hP₀ _) ⟨Nat.succ_pos _, rfl⟩ ?_ (hP₁ _ _)
    show detTrans B pub _ (tapeAt w (w.length + 1)) _ _ = _
    rw [tapeAt_last, Ys_length]
    exact detTrans_eq_of_move rfl
  have h3 := reach_back B pub w P hP₁ w.length le_rfl
  rw [Nat.sub_self] at h3
  exact (h1.trans h2).trans' h3 (by simp)

/-- The move on `⊢` out of `Q₁` when the initial guard holds. -/
theorem detMove_start {Y : Finset Q} (h : ∃! p, B.IsInit p ∧ p ∈ Y) :
    detMove B pub (.back Y) .leftEnd =
      some (.R, .pair (initSet B) Y, (B.init (Classical.choose h.exists)).getD 0) := by
  unfold detMove
  exact dite_eq_left h

/-- No move on `⊢` out of `Q₁` when the initial guard has no witness. -/
theorem detMove_start_none {Y : Finset Q} (h : ¬ ∃ p, B.IsInit p ∧ p ∈ Y) :
    detMove B pub (.back Y) .leftEnd = none := by
  rw [detMove_back_leftEnd]
  exact dite_eq_right (fun h' => h h'.exists)

/-- A state with no move has no transition. -/
theorem detTwoWayGen_stuck {s : DetState Q α} {t : TapeSym α} (h : detMove B pub s t = none) :
    ∀ d q, ¬ (detTwoWayGen B pub).HasTrans s t d q := by
  intro d q ht
  obtain ⟨k, hm⟩ := (detTrans_isSome_iff B pub s t d q).mp ht
  rw [h] at hm
  cases hm

/-- The forward search of `Q₃` for the letter `w[i]`, while every examined factor is strict. -/
theorem reach_fwd (P : DetState Q α × ℕ → Prop) {i : ℕ} (hi : i < w.length) (X Y : Finset Q)
    (hP : ∀ x c, P (.fwd w[i] x X Y, c)) :
    ∀ m, i + 2 + m ≤ w.length + 1 → (∀ c, i + 2 ≤ c → c < i + 2 + m → Strict B w i c) →
      Reach (detTwoWayGen B pub) w P (.fwd w[i] bone X Y, i + 2)
        (.fwd w[i] (ms B w (i + 1) (i + 1 + m)) X Y, i + 2 + m) 1 := by
  intro m
  induction m with
  | zero =>
      intro _ _
      simp only [Nat.add_zero, ms_self]
      exact Reach.refl (hP _ _)
  | succ m ih =>
      intro hm hS
      have hlt : i + 1 + m < w.length := by omega
      refine Reach.step' .R (ih (by omega) (fun c h1 h2 => hS c h1 (by omega))) rfl ?_ (hP _ _)
        (mul_one 1)
      have hS' := hS (i + 2 + m) (by omega) (by omega)
      have e1 : bmul (ms B w (i + 1) (i + 1 + m)) (mu B w[i + 1 + m]) =
          ms B w (i + 1) (i + 1 + (m + 1)) := (ms_snoc B w (by omega) hlt).symm
      have e2 : bmul (mu B w[i]) (ms B w (i + 1) (i + 1 + (m + 1))) =
          ms B w i (i + 1 + (m + 1)) := (ms_cons B w (by omega) hi).symm
      have hnot : ¬ LLe B (bmul (ms B w (i + 1) (i + 1 + m)) (mu B w[i + 1 + m]))
          (bmul (mu B w[i]) (bmul (ms B w (i + 1) (i + 1 + m)) (mu B w[i + 1 + m]))) := by
        rw [e1, e2]
        unfold Strict at hS'
        rwa [show i + 2 + m = i + 1 + (m + 1) by omega] at hS'
      show detTrans B pub _ (tapeAt w (i + 2 + m)) _ _ = _
      rw [show i + 2 + m = i + 1 + m + 1 by omega, tapeAt_succ_lt w hlt]
      refine detTrans_eq_of_move ?_
      rw [detMove_fwd_sym, dite_eq_right hnot, e1]

/-- `Q₃` stops on a letter `w[j]` whose factor is not strict, computing `Y_{i+1} = y Y_i`. -/
theorem detMove_fwd_letter {i j : ℕ} (hij : i + 1 ≤ j) (hj : j < w.length) (X : Finset Q)
    (hns : ¬ Strict B w i (j + 1)) :
    detMove B pub (.fwd w[i] (ms B w (i + 1) j) X (Ys B w i)) (.sym w[j]) =
      some (.L, .ret (ms B w i j) bone X (Ys B w (i + 1)), 1) := by
  have hi : i < w.length := by omega
  have e1 : bmul (ms B w (i + 1) j) (mu B w[j]) = ms B w (i + 1) (j + 1) :=
    (ms_snoc B w hij hj).symm
  have e2 : bmul (mu B w[i]) (ms B w (i + 1) (j + 1)) = ms B w i (j + 1) :=
    (ms_cons B w (by omega) hi).symm
  have e3 : bmul (mu B w[i]) (ms B w (i + 1) j) = ms B w i j := (ms_cons B w (by omega) hi).symm
  have h : LLe B (bmul (ms B w (i + 1) j) (mu B w[j]))
      (bmul (mu B w[i]) (bmul (ms B w (i + 1) j) (mu B w[j]))) := by
    rw [e1, e2]
    unfold Strict at hns
    exact not_not.mp hns
  rw [detMove_fwd_sym, dite_eq_left h, e3]
  have hspec := (Classical.choose_spec h).2
  generalize Classical.choose h = y at hspec ⊢
  rw [e1, e2] at hspec
  have hY : colAct y (Ys B w i) = Ys B w (i + 1) := by
    rw [Ys_eq_ms B w (show i ≤ j + 1 by omega), ← colAct_bmul, ← hspec,
      ← Ys_eq_ms B w (show i + 1 ≤ j + 1 by omega)]
  rw [hY]

/-- The `⊣`-move out of `Q₃` (both variants). -/
theorem detMove_fwd_end (a : α) (x : BoolMat Q) (X Y : Finset Q) :
    detMove B pub (.fwd a x X Y) .rightEnd =
      some (.L, .ret (bmul (mu B a) x) bone X
        (if pub then finalSet B else colAct x (finalSet B)), 1) := rfl

/-- The repaired `⊣`-move out of `Q₃` computes `Y_{i+1} = μ(w[i+1 ..]) T̄`. -/
theorem detMove_fwd_end_repaired {i : ℕ} (hi : i + 1 ≤ w.length) (X Y : Finset Q) :
    detMove B false (.fwd w[i] (ms B w (i + 1) w.length) X Y) .rightEnd =
      some (.L, .ret (ms B w i w.length) bone X (Ys B w (i + 1)), 1) := by
  rw [detMove_fwd_end, ms_cons B w (s := i) (e := w.length) (by omega) (by omega),
    Ys_eq_ms B w hi, Ys_length]
  rfl

/-- The backward return of `Q₄` from cell `e` towards cell `i + 1`. -/
theorem reach_ret (P : DetState Q α × ℕ → Prop) {i e : ℕ} (hie : i + 1 ≤ e) (he : e ≤ w.length)
    (hS : e = i + 1 ∨ Strict B w i e) (X Y : Finset Q)
    (hP : ∀ y c, P (.ret (ms B w i e) y X Y, c)) :
    ∀ m, i + 1 + m ≤ e → Reach (detTwoWayGen B pub) w P (.ret (ms B w i e) bone X Y, e)
      (.ret (ms B w i e) (ms B w (e - m) e) X Y, e - m) 1 := by
  intro m
  induction m with
  | zero =>
      intro _
      simp only [Nat.sub_zero, ms_self]
      exact Reach.refl (hP _ _)
  | succ m ih =>
      intro hm
      have hj : e - m = (e - (m + 1)) + 1 := by omega
      have ih' := ih (by omega)
      rw [hj] at ih'
      set j := e - (m + 1) with hjdef
      have hjk : j < w.length := by omega
      have hS' : Strict B w i e := by
        rcases hS with h | h
        · omega
        · exact h
      have e1 : bmul (mu B w[j]) (ms B w (j + 1) e) = ms B w j e :=
        (ms_cons B w (by omega) hjk).symm
      have hlt : LLt B (ms B w i e) (ms B w j e) := by
        refine LLt.trans_le (y := ms B w (i + 1) e) ⟨?_, hS'⟩ ?_
        · rw [ms_cons B w (by omega) (by omega)]
          exact LLe.mul_left ⟨[w[i]], muWord_singleton B _⟩ _
        · rw [ms_split B w (show i + 1 ≤ j by omega) (show j ≤ e by omega)]
          exact LLe.mul_left (inMon_muWord B _) _
      refine Reach.step' .L ih' ⟨Nat.succ_pos _, rfl⟩ ?_ (hP _ _) (mul_one 1)
      show detTrans B pub _ (tapeAt w (j + 1)) _ _ = _
      rw [tapeAt_succ_lt w hjk]
      refine detTrans_eq_of_move ?_
      rw [detMove_ret_sym, e1, ite_eq_right hlt.ne, ite_eq_left hlt]

/-- The last move of `Q₄` back on `w[i]`, when the transition guard holds. -/
theorem detMove_ret_final {i e : ℕ} (hie : i + 1 ≤ e) (hi : i < w.length) (X Y : Finset Q)
    (h : ∃! pq : Q × Q, pq.1 ∈ X ∧ pq.2 ∈ Y ∧ B.HasTrans pq.1 w[i] pq.2) :
    detMove B pub (.ret (ms B w i e) (ms B w (i + 1) e) X Y) (.sym w[i]) =
      some (.R, .pair (rowAct X (mu B w[i])) Y,
        (B.trans (Classical.choose h.exists).1 w[i] (Classical.choose h.exists).2).getD 0) := by
  have e1 : ms B w i e = bmul (mu B w[i]) (ms B w (i + 1) e) := ms_cons B w (by omega) hi
  rw [detMove_ret_sym, ite_eq_left e1, dite_eq_left h]

/-- No last move of `Q₄` when the transition guard has no witness. -/
theorem detMove_ret_none {i e : ℕ} (hie : i + 1 ≤ e) (hi : i < w.length) (X Y : Finset Q)
    (h : ¬ ∃ pq : Q × Q, pq.1 ∈ X ∧ pq.2 ∈ Y ∧ B.HasTrans pq.1 w[i] pq.2) :
    detMove B pub (.ret (ms B w i e) (ms B w (i + 1) e) X Y) (.sym w[i]) = none := by
  have e1 : ms B w i e = bmul (mu B w[i]) (ms B w (i + 1) e) := ms_cons B w (by omega) hi
  rw [detMove_ret_sym, ite_eq_left e1, dite_eq_right (fun h' => h h'.exists)]

end Phases

/-! ## Section 9: Theorem 1 -/

section Theorem1

variable {K Q α : Type} [Semiring K] [Fintype Q] [DecidableEq Q]
variable (B : WeightedOneWayAuto K Q α) (w : List α)

/-- One `Q₂ → Q₃ → Q₄ → Q₂` segment of the computation of `𝒟`: from `(X_i, Y_i)` on cell `i + 1`
to `(X_{i+1}, Y_{i+1})` on cell `i + 2`, outputting the weight of the unique transition of `B`
compatible with `X_i`, `w[i]`, and `Y_{i+1}`. -/
theorem reach_segment {i : ℕ} (hi : i < w.length)
    (h : ∃! pq : Q × Q, pq.1 ∈ Xs B w i ∧ pq.2 ∈ Ys B w (i + 1) ∧ B.HasTrans pq.1 w[i] pq.2) :
    Reach (detTwoWayGen B false) w (fun _ => True) (.pair (Xs B w i) (Ys B w i), i + 1)
      (.pair (Xs B w (i + 1)) (Ys B w (i + 1)), i + 1 + 1)
      ((B.trans (Classical.choose h.exists).1 w[i] (Classical.choose h.exists).2).getD 0) := by
  classical
  have r1 : Reach (detTwoWayGen B false) w (fun _ => True) (.pair (Xs B w i) (Ys B w i), i + 1)
      (.fwd w[i] bone (Xs B w i) (Ys B w i), i + 2) 1 := by
    refine Reach.single .R trivial rfl ?_ trivial
    show detTrans B false _ (tapeAt w (i + 1)) _ _ = _
    rw [tapeAt_succ_lt w hi]
    exact detTrans_eq_of_move rfl
  have hE : ∃ e, i + 1 ≤ e ∧ e ≤ w.length ∧ (e = i + 1 ∨ Strict B w i e) ∧
      Reach (detTwoWayGen B false) w (fun _ => True) (.pair (Xs B w i) (Ys B w i), i + 1)
        (.ret (ms B w i e) bone (Xs B w i) (Ys B w (i + 1)), e) 1 := by
    by_cases hall : ∀ c, i + 2 ≤ c → c ≤ w.length → Strict B w i c
    · have r2 := reach_fwd B false w (fun _ => True) hi (Xs B w i) (Ys B w i)
        (fun _ _ => trivial) (w.length - (i + 1)) (by omega)
        (fun c h1 h2 => hall c h1 (by omega))
      rw [show i + 1 + (w.length - (i + 1)) = w.length by omega,
        show i + 2 + (w.length - (i + 1)) = w.length + 1 by omega] at r2
      refine ⟨w.length, by omega, le_rfl, ?_, ?_⟩
      · by_cases hk : w.length = i + 1
        · exact Or.inl hk
        · exact Or.inr (hall _ (by omega) le_rfl)
      · refine (r1.trans r2).step' (t := 1) .L ⟨Nat.succ_pos _, rfl⟩ ?_ trivial (by simp)
        show detTrans B false _ (tapeAt w (w.length + 1)) _ _ = _
        rw [tapeAt_last]
        exact detTrans_eq_of_move (detMove_fwd_end_repaired B w (by omega) _ _)
    · have hex : ∃ c, i + 2 ≤ c ∧ c ≤ w.length ∧ ¬ Strict B w i c := by
        by_contra hne
        exact hall (fun c h1 h2 => by_contra (fun hs => hne ⟨c, h1, h2, hs⟩))
      obtain ⟨c₀, ⟨h1, h2, h3⟩, hmin'⟩ : ∃ c₀, (i + 2 ≤ c₀ ∧ c₀ ≤ w.length ∧ ¬ Strict B w i c₀) ∧
          ∀ c < c₀, ¬ (i + 2 ≤ c ∧ c ≤ w.length ∧ ¬ Strict B w i c) :=
        ⟨Nat.find hex, Nat.find_spec hex, fun c hc => Nat.find_min hex hc⟩
      have hmin : ∀ c, i + 2 ≤ c → c < c₀ → Strict B w i c := fun c hc hlt =>
        by_contra (fun hs => hmin' c hlt ⟨hc, by omega, hs⟩)
      have r2 := reach_fwd B false w (fun _ => True) hi (Xs B w i) (Ys B w i)
        (fun _ _ => trivial) (c₀ - (i + 2)) (by omega)
        (fun c h1' h2' => hmin c h1' (by omega))
      rw [show i + 1 + (c₀ - (i + 2)) = c₀ - 1 by omega,
        show i + 2 + (c₀ - (i + 2)) = c₀ - 1 + 1 by omega] at r2
      refine ⟨c₀ - 1, by omega, by omega, ?_, ?_⟩
      · by_cases hk : c₀ - 1 = i + 1
        · exact Or.inl hk
        · exact Or.inr (hmin _ (by omega) (by omega))
      · refine (r1.trans r2).step' (t := 1) .L ⟨Nat.succ_pos _, rfl⟩ ?_ trivial (by simp)
        show detTrans B false _ (tapeAt w (c₀ - 1 + 1)) _ _ = _
        rw [tapeAt_succ_lt w (by omega)]
        refine detTrans_eq_of_move (detMove_fwd_letter B false w (by omega) (by omega) _ ?_)
        rwa [show c₀ - 1 + 1 = c₀ by omega]
  obtain ⟨e, he1, he2, hS, r3⟩ := hE
  have r4 := reach_ret B false w (fun _ => True) he1 he2 hS (Xs B w i) (Ys B w (i + 1))
    (fun _ _ => trivial) (e - (i + 1)) (by omega)
  rw [show e - (e - (i + 1)) = i + 1 by omega] at r4
  refine (r3.trans r4).step'
    (t := (B.trans (Classical.choose h.exists).1 w[i] (Classical.choose h.exists).2).getD 0)
    .R rfl ?_ trivial (by simp)
  show detTrans B false _ (tapeAt w (i + 1)) _ _ = _
  rw [tapeAt_succ_lt w hi, Xs_succ B w hi]
  exact detTrans_eq_of_move (detMove_ret_final B false w he1 hi _ _ h)

/-- Weights of the successive transitions of a one-way run, in order. -/
def runEdgeWeights {B : WeightedOneWayAuto K Q α} {w : List α} (π : OneWayRun B w) : List K :=
  (List.finRange w.length).map (fun j =>
    (B.trans (π.states j.castSucc) (w[j.val]'j.isLt) (π.states j.succ)).getD 0)

/-- Composing the segments: `𝒟` walks through `(X_0, Y_0), …, (X_n, Y_n)` and outputs the first
`n` transition weights of the unique run `π` of `B`. -/
theorem reach_pairs (hU : IsUnambiguousOneWay B) (π : OneWayRun B w) :
    ∀ n ≤ w.length, Reach (detTwoWayGen B false) w (fun _ => True)
      (.pair (Xs B w 0) (Ys B w 0), 1) (.pair (Xs B w n) (Ys B w n), n + 1)
      ((runEdgeWeights π).take n).prod := by
  intro n
  induction n with
  | zero => exact fun _ => Reach.refl trivial
  | succ n ih =>
      intro hn
      have hi : n < w.length := by omega
      have hG : ∃! pq : Q × Q, pq.1 ∈ Xs B w n ∧ pq.2 ∈ Ys B w (n + 1) ∧
          B.HasTrans pq.1 w[n] pq.2 :=
        ⟨_, (trans_guard_iff hU π hi _).mpr rfl, fun y hy => (trans_guard_iff hU π hi y).mp hy⟩
      have hc := (trans_guard_iff hU π hi _).mp (Classical.choose_spec hG.exists)
      have hL : n < (runEdgeWeights π).length := by simp [runEdgeWeights]; omega
      refine (ih (by omega)).trans' (reach_segment B w hi hG) ?_
      rw [List.prod_take_succ _ _ hL, hc]
      simp [runEdgeWeights, List.getElem_finRange]

open Classical in
/-- Equation for the final weights of `Q₂`. -/
theorem detFinal_pair (X Y : Finset Q) :
    detFinal B (.pair X Y) =
      if h : Y = finalSet B ∧ ∃! p, p ∈ X ∧ B.IsFinal p then
        some ((B.final (Classical.choose h.2.exists)).getD 0)
      else none := rfl

/-- If `B` is unambiguous, every run `π` of `B` on `w` is matched by a run of `𝒟` on `w` with
the same weight, the product of the weights along `π` in their original order. -/
theorem detTwoWay_run_of_run (hU : IsUnambiguousOneWay B) (π : OneWayRun B w) :
    ∃ ρ : TwoWayRun (detTwoWayOfUnambig B) w, ρ.weight = π.weight := by
  show ∃ ρ : TwoWayRun (detTwoWayGen B false) w, ρ.weight = π.weight
  have hG1 : ∃! p, B.IsInit p ∧ p ∈ Ys B w 0 :=
    ⟨_, (init_guard_iff hU π _).mpr rfl, fun y hy => (init_guard_iff hU π y).mp hy⟩
  have hc1 := (init_guard_iff hU π _).mp (Classical.choose_spec hG1.exists)
  have hG3 : ∃! p, p ∈ Xs B w w.length ∧ B.IsFinal p :=
    ⟨_, (final_guard_iff hU π _).mpr rfl, fun y hy => (final_guard_iff hU π y).mp hy⟩
  have hc3 := (final_guard_iff hU π _).mp (Classical.choose_spec hG3.exists)
  have r0 := reach_prefix B false w (fun _ => True) (fun _ => trivial) (fun _ _ => trivial)
  have r1 : Reach (detTwoWayGen B false) w (fun _ => True) (.scan, 1)
      (.pair (Xs B w 0) (Ys B w 0), 1) ((B.init (Classical.choose hG1.exists)).getD 0) := by
    refine r0.step' .R rfl ?_ trivial (one_mul _)
    show detTrans B false _ (tapeAt w 0) _ _ = _
    rw [tapeAt_zero, Xs_zero]
    exact detTrans_eq_of_move (detMove_start B false hG1)
  have r2 := r1.trans (reach_pairs B w hU π w.length le_rfl)
  have hfin : (detTwoWayGen B false).final (.pair (Xs B w w.length) (Ys B w w.length)) =
      some ((B.final (Classical.choose hG3.exists)).getD 0) := by
    change detFinal B (.pair _ _) = _
    rw [detFinal_pair, dite_eq_left ⟨Ys_length B w, hG3⟩]
  obtain ⟨ρ, hρ⟩ := r2.toRun rfl hfin
  refine ⟨ρ, ?_⟩
  rw [hρ, hc1, hc3, List.take_of_length_le (by simp [runEdgeWeights])]
  simp only [OneWayRun.weight, one_mul, mul_assoc]
  rfl

/-- If `B` has no run on `w`, then neither has `𝒟`: its computation is stuck on `⊢` at the end of
the `Q₁` sweep. -/
theorem detTwoWay_isEmpty (hne : IsEmpty (OneWayRun B w)) :
    IsEmpty (TwoWayRun (detTwoWayOfUnambig B) w) := by
  have hpre := reach_prefix B false w
    (fun x => ¬ ((detTwoWayGen B false).IsFinal x.1 ∧ x.2 = w.length + 1))
    (fun j => by simp [WeightedTwoWayAuto.IsFinal, detTwoWayGen, detFinal])
    (fun Y j => by simp [WeightedTwoWayAuto.IsFinal, detTwoWayGen, detFinal])
  exact isEmpty_of_stuck (detTwoWay_isDeterministic B) hpre rfl (fun _ h => h)
    (detTwoWayGen_stuck B false (detMove_start_none B false (no_init_guard hne)))

/-- **Theorem 1 (behavior):** for every unambiguous one-way `K`-automaton `B` over an arbitrary
semiring `K`, the deterministic two-way automaton `detTwoWayOfUnambig B` realizes the same
series. -/
theorem theorem1_behavior (hU : IsUnambiguousOneWay B) :
    (detTwoWayOfUnambig B).behaviorOfUnambig w = B.behavior w := by
  by_cases hne : Nonempty (OneWayRun B w)
  · obtain ⟨π⟩ := hne
    obtain ⟨ρ, hρ⟩ := detTwoWay_run_of_run B w hU π
    rw [WeightedTwoWayAuto.behaviorOfUnambig_eq_of_run
      (detTwoWay_isDeterministic B).isUnambiguous ρ, hρ,
      WeightedOneWayAuto.behavior_eq_of_unambig_run hU π]
  · have he : IsEmpty (OneWayRun B w) := not_nonempty_iff.mp hne
    rw [WeightedTwoWayAuto.behaviorOfUnambig_eq_zero _ (detTwoWay_isEmpty B w he),
      WeightedOneWayAuto.behavior_eq_zero B he]

end Theorem1

/-- **Theorem 1:** over an arbitrary semiring `K`, every unambiguous finite one-way
`K`-automaton is equivalent to a deterministic finite two-way `K`-automaton. -/
theorem theorem1_u1wa_to_d2wa {K Q α : Type} [Semiring K] [Fintype Q] [DecidableEq Q]
    [Fintype α] (B : WeightedOneWayAuto K Q α) (hU : IsUnambiguousOneWay B) :
    ∃ (S : Type) (_ : Fintype S) (D : WeightedTwoWayAuto K S α),
      IsDeterministic D ∧ ∀ w, D.behaviorOfUnambig w = B.behavior w :=
  ⟨DetState Q α, inferInstance, detTwoWayOfUnambig B, detTwoWay_isDeterministic B,
    fun w => theorem1_behavior B w hU⟩

/-! ## Section 10: Corollary 1 -/

/-- **Corollary 1:** over a commutative semiring `K`, every unambiguous finite two-way
`K`-automaton is equivalent to a deterministic finite two-way `K`-automaton
(`prop5_u2wa_to_u1wa` followed by Theorem 1). -/
theorem corollary1_u2wa_to_d2wa {K Q α : Type} [CommSemiring K] [Fintype Q] [DecidableEq Q]
    [Fintype α] (A : WeightedTwoWayAuto K Q α) (hU : IsUnambiguousTwoWay A) :
    ∃ (S : Type) (_ : Fintype S) (D : WeightedTwoWayAuto K S α),
      IsDeterministic D ∧ ∀ w, D.behaviorOfUnambig w = A.behaviorOfUnambig w := by
  obtain ⟨R, _, _, B, hUB, hB⟩ := prop5_u2wa_to_u1wa A hU
  obtain ⟨S, hS, D, hD, hDB⟩ := theorem1_u1wa_to_d2wa B hUB
  exact ⟨S, hS, D, hD, fun w => (hDB w).trans (hB w)⟩

/-- `f` is realized by an unambiguous finite two-way `K`-automaton. -/
def RealizedByU2WA (K α : Type) [Semiring K] (f : List α → K) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : WeightedTwoWayAuto K Q α),
    IsUnambiguousTwoWay A ∧ ∀ w, A.behaviorOfUnambig w = f w

/-- `f` is realized by a deterministic finite two-way `K`-automaton. -/
def RealizedByD2WA (K α : Type) [Semiring K] (f : List α → K) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : WeightedTwoWayAuto K Q α),
    IsDeterministic A ∧ ∀ w, A.behaviorOfUnambig w = f w

/-- `f` is realized by an unambiguous finite one-way `K`-automaton. -/
def RealizedByU1WA (K α : Type) [Semiring K] (f : List α → K) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (B : WeightedOneWayAuto K Q α),
    IsUnambiguousOneWay B ∧ ∀ w, B.behavior w = f w

/-- **Theorem 1 (class form):** over any semiring, `U1WA ⊆ D2WA`. -/
theorem u1wa_subset_d2wa {K α : Type} [Semiring K] [Fintype α] (f : List α → K)
    (h : RealizedByU1WA K α f) : RealizedByD2WA K α f := by
  obtain ⟨Q, _, _, B, hU, hB⟩ := h
  obtain ⟨S, hS, D, hD, hDB⟩ := theorem1_u1wa_to_d2wa B hU
  exact ⟨S, hS, D, hD, fun w => (hDB w).trans (hB w)⟩

/-- **Corollary 1 (class form):** over a commutative semiring, `U2WA = D2WA = U1WA`. -/
theorem corollary1_u2wa_eq_d2wa {K α : Type} [CommSemiring K] [Fintype α] (f : List α → K) :
    (RealizedByU2WA K α f ↔ RealizedByD2WA K α f) ∧
      (RealizedByD2WA K α f ↔ RealizedByU1WA K α f) := by
  classical
  have hUD : RealizedByU2WA K α f → RealizedByD2WA K α f := by
    rintro ⟨Q, _, A, hU, hA⟩
    obtain ⟨S, hS, D, hD, hDA⟩ := corollary1_u2wa_to_d2wa A hU
    exact ⟨S, hS, D, hD, fun w => (hDA w).trans (hA w)⟩
  have hDU : RealizedByD2WA K α f → RealizedByU2WA K α f := by
    rintro ⟨Q, hQ, A, hD, hA⟩
    exact ⟨Q, hQ, A, hD.isUnambiguous, hA⟩
  refine ⟨⟨hUD, hDU⟩, ⟨fun h => ?_, u1wa_subset_d2wa f⟩⟩
  obtain ⟨Q, _, A, hU, hA⟩ := hDU h
  obtain ⟨R, hR, hRd, B, hUB, hB⟩ := prop5_u2wa_to_u1wa A hU
  exact ⟨R, hR, hRd, B, hUB, fun w => (hB w).trans (hA w)⟩

/-! ## Section 11: Remark 1 (State-Family Counts) -/

section Remark1

variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
/-- `Q₁ ⊆ 𝒫(Q)` has at most `2ⁿ` states (the printed bound `2ⁿ - 1` is repaired below by
`remark1_Q1_all_subsets_reached`, where `∅` is reached). -/
theorem remark1_card_Q1 : Fintype.card (Finset Q) = 2 ^ Fintype.card Q :=
  Fintype.card_finset

/-- For a fixed `p`, pairs `(X, Y)` with `X ∩ Y = {p}` correspond to maps
`Q ∖ {p} → {only X, only Y, neither}`. -/
def pairsMeetingAt (p : Q) :
    {XY : Finset Q × Finset Q // XY.1 ∩ XY.2 = {p}} ≃ ({q : Q // q ≠ p} → Fin 3) where
  toFun XY q := if q.1 ∈ XY.1.1 then 0 else if q.1 ∈ XY.1.2 then 1 else 2
  invFun f := ⟨(insert p (Finset.univ.filter (fun q => ∃ h : q ≠ p, f ⟨q, h⟩ = 0)),
      insert p (Finset.univ.filter (fun q => ∃ h : q ≠ p, f ⟨q, h⟩ = 1))), by
    ext q
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | ⟨h1, e1⟩, h2 | ⟨h2, e2⟩⟩
      · exact h1
      · exact h1
      · exact h2
      · rw [e1] at e2
        exact absurd e2 (by decide)
    · rintro rfl
      exact ⟨Or.inl rfl, Or.inl rfl⟩⟩
  left_inv := by
    rintro ⟨⟨X, Y⟩, h⟩
    have hp : p ∈ X ∩ Y := by rw [h]; exact Finset.mem_singleton_self p
    rw [Finset.mem_inter] at hp
    have hXY : ∀ q, q ∈ X → q ∈ Y → q = p := fun q h1 h2 => by
      have : q ∈ X ∩ Y := Finset.mem_inter.mpr ⟨h1, h2⟩
      rw [h] at this
      exact Finset.mem_singleton.mp this
    apply Subtype.ext
    apply Prod.ext
    · ext q
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hq : q = p
      · subst hq
        simp [hp.1]
      · by_cases hX : q ∈ X
        · simp [hq, hX]
        · by_cases hY : q ∈ Y <;> simp [hq, hX, hY]
    · ext q
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hq : q = p
      · subst hq
        simp [hp.2]
      · by_cases hX : q ∈ X
        · have hY : q ∉ Y := fun hY => hq (hXY q hX hY)
          simp [hq, hX, hY]
        · by_cases hY : q ∈ Y <;> simp [hq, hX, hY]
  right_inv := by
    intro f
    funext q
    obtain ⟨q, hq⟩ := q
    rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) (f ⟨q, hq⟩) with e | e | e <;>
      simp [hq, e]

/-- Pairs `(X, Y)` with `|X ∩ Y| = 1` split according to the common element. -/
noncomputable def pairsMeetingOnce :
    {XY : Finset Q × Finset Q // (XY.1 ∩ XY.2).card = 1} ≃
      Σ p : Q, {XY : Finset Q × Finset Q // XY.1 ∩ XY.2 = {p}} where
  toFun XY := ⟨Classical.choose (Finset.card_eq_one.mp XY.2),
    ⟨XY.1, Classical.choose_spec (Finset.card_eq_one.mp XY.2)⟩⟩
  invFun pXY := ⟨pXY.2.1, by rw [pXY.2.2]; rfl⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨p, ⟨XY, h⟩⟩
    have hcard : (XY.1 ∩ XY.2).card = 1 := by rw [h]; rfl
    exact Sigma.subtype_ext
      (Finset.singleton_inj.mp ((Classical.choose_spec (Finset.card_eq_one.mp hcard)).symm.trans h))
      rfl

/-- `Q₂` (pairs of subsets sharing exactly one element) has exactly `n · 3^{n-1}` elements. -/
theorem remark1_card_Q2 :
    Fintype.card {XY : Finset Q × Finset Q // (XY.1 ∩ XY.2).card = 1} =
      Fintype.card Q * 3 ^ (Fintype.card Q - 1) := by
  rw [Fintype.card_congr pairsMeetingOnce, Fintype.card_sigma]
  have h : ∀ p : Q, Fintype.card {XY : Finset Q × Finset Q // XY.1 ∩ XY.2 = {p}} =
      3 ^ (Fintype.card Q - 1) := by
    intro p
    rw [Fintype.card_congr (pairsMeetingAt p), Fintype.card_fun]
    simp [Fintype.card_subtype_compl]
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- The ambient family of `Q₄`-states, `M² × 𝒫(Q)²` with `M ⊆ BoolMat Q`, has exactly
`2^{2n + 2n²}` elements, matching the bound printed in Remark 1. -/
theorem remark1_card_Q4 :
    Fintype.card (BoolMat Q × BoolMat Q × Finset Q × Finset Q) =
      2 ^ (2 * Fintype.card Q + 2 * (Fintype.card Q * Fintype.card Q)) := by
  have hM : Fintype.card (BoolMat Q) = 2 ^ (Fintype.card Q * Fintype.card Q) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, ← pow_mul]
  simp only [Fintype.card_prod, hM, Fintype.card_finset, ← pow_add]
  congr 1
  omega

end Remark1

/-! ## Section 12: Witnesses -/

/-- A one-way automaton whose support is deterministic (at most one initial state, at most one
target per state and letter) is unambiguous. -/
theorem isUnambiguousOneWay_of_det {K Q α : Type} {B : WeightedOneWayAuto K Q α}
    (hI : ∀ {p q}, B.IsInit p → B.IsInit q → p = q)
    (hT : ∀ {p a q q'}, B.HasTrans p a q → B.HasTrans p a q' → q = q') :
    IsUnambiguousOneWay B := by
  intro w
  refine ⟨fun π₁ π₂ => OneWayRun.ext (funext fun j => ?_)⟩
  induction j using Fin.induction with
  | zero => exact hI π₁.init_mem π₂.init_mem
  | succ i ih =>
      have h₂ := π₂.step_mem i
      rw [← ih] at h₂
      exact hT (π₁.step_mem i) h₂

section Chain

variable {K : Type} [Semiring K]

/-- The three-state chain `q₀ --a|s--> q₁ --b|t--> q₂` (`a = false`, `b = true`), with `q₀`
initial and `q₂` final (unit weights). -/
def chainAuto (s t : K) : WeightedOneWayAuto K (Fin 3) Bool where
  init p := if p = 0 then some 1 else none
  final p := if p = 2 then some 1 else none
  trans p a q :=
    if p = 0 ∧ a = false ∧ q = 1 then some s else if p = 1 ∧ a = true ∧ q = 2 then some t
    else none

/-- The support of the chain: `(q₀, a, q₁)` and `(q₁, b, q₂)`. -/
theorem chainAuto_hasTrans (s t : K) (p : Fin 3) (a : Bool) (q : Fin 3) :
    (chainAuto s t).HasTrans p a q ↔ (p = 0 ∧ a = false ∧ q = 1) ∨ (p = 1 ∧ a = true ∧ q = 2) := by
  unfold WeightedOneWayAuto.HasTrans chainAuto
  by_cases h1 : p = 0 ∧ a = false ∧ q = 1
  · simp [h1]
  · by_cases h2 : p = 1 ∧ a = true ∧ q = 2
    · simp [h2]
    · simp only [h1, h2, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_or]

/-- The initial support of the chain is `{q₀}`. -/
theorem chainAuto_isInit (s t : K) (p : Fin 3) : (chainAuto s t).IsInit p ↔ p = 0 := by
  unfold WeightedOneWayAuto.IsInit chainAuto
  by_cases h : p = 0 <;> simp [h]

/-- The final support of the chain is `{q₂}`. -/
theorem chainAuto_isFinal (s t : K) (p : Fin 3) : (chainAuto s t).IsFinal p ↔ p = 2 := by
  unfold WeightedOneWayAuto.IsFinal chainAuto
  by_cases h : p = 2 <;> simp [h]

/-- `chainAuto s t` is unambiguous (its support is deterministic). -/
theorem chainAuto_unambiguous (s t : K) : IsUnambiguousOneWay (chainAuto s t) := by
  refine isUnambiguousOneWay_of_det ?_ ?_
  · intro p q hp hq
    simp only [WeightedOneWayAuto.IsInit, chainAuto] at hp hq
    split at hp <;> split at hq <;> simp_all
  · intro p a q q' h h'
    rw [chainAuto_hasTrans] at h h'
    rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases h' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp_all

/-- The state sequence `q₀ q₁ q₂` read along `ab`. -/
def chainStates : ℕ → Fin 3 := fun n => if n = 0 then 0 else if n = 1 then 1 else 2

/-- The accepting run of `chainAuto s t` on `ab`. -/
def chainRun (s t : K) : OneWayRun (chainAuto s t) [false, true] :=
  runOfWalk chainStates
    (by
      intro n hn
      simp only [List.length_cons, List.length_nil] at hn
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;>
        simp [chainStates, WeightedOneWayAuto.HasTrans, chainAuto])
    (by simp [chainStates, WeightedOneWayAuto.IsInit, chainAuto])
    (by simp [chainStates, WeightedOneWayAuto.IsFinal, chainAuto])

/-- `⟨|chainAuto s t|, ab⟩ = s ⊗ t`. -/
theorem chainAuto_behavior (s t : K) : (chainAuto s t).behavior [false, true] = s * t := by
  rw [WeightedOneWayAuto.behavior_eq_of_unambig_run (chainAuto_unambiguous s t) (chainRun s t)]
  simp [OneWayRun.weight, OneWayRun.edgeProd, chainRun, runOfWalk, chainStates, chainAuto,
    List.finRange_succ]

/-- `𝒟` computes `s ⊗ t` on `ab` from the chain, in this order, over every semiring. -/
theorem detTwoWay_chain (s t : K) :
    (detTwoWayOfUnambig (chainAuto s t)).behaviorOfUnambig [false, true] = s * t :=
  (theorem1_behavior _ _ (chainAuto_unambiguous s t)).trans (chainAuto_behavior s t)

/-- No path of the chain enters `q₀`. -/
theorem chain_muWord_into_zero (s t : K) :
    ∀ (v : List Bool) (p : Fin 3), muWord (chainAuto s t) v p 0 = true → p = 0 := by
  intro v
  induction v with
  | nil => intro p h; exact (bone_apply p 0).mp h
  | cons a v ih =>
      intro p h
      obtain ⟨r, h1, h2⟩ := (bmul_apply _ _ p 0).mp h
      have hr := ih r h2
      subst hr
      simp [mu, chainAuto] at h1

/-- In the chain's transition monoid, `μ(b) ≰_L μ(ab)`: the forward search started on `a` passes
the letter `b`. -/
theorem chain_strict (s t : K) : Strict (chainAuto s t) [false, true] 0 2 := by
  rintro ⟨z, ⟨v, rfl⟩, h⟩
  have e1 : ms (chainAuto s t) [false, true] 1 2 = mu (chainAuto s t) true := by
    simp [ms, wslice, muWord, bmul_bone]
  have e2 : ms (chainAuto s t) [false, true] 0 2 =
      bmul (mu (chainAuto s t) false) (mu (chainAuto s t) true) := by
    simp [ms, wslice, muWord, bmul_bone]
  have h12 : ms (chainAuto s t) [false, true] 1 2 1 2 = true := by
    rw [e1]
    exact (chainAuto_hasTrans s t 1 true 2).mpr (Or.inr ⟨rfl, rfl, rfl⟩)
  rw [h, e2] at h12
  obtain ⟨r, h1, h2⟩ := (bmul_apply _ _ 1 2).mp h12
  obtain ⟨r', ha, _⟩ := (bmul_apply _ _ r 2).mp h2
  have hr : r = 0 := by
    have := (chainAuto_hasTrans s t r false r').mp ha
    simp only [true_and, Bool.false_eq_true, false_and, and_false, or_false] at this
    exact this.1
  subst hr
  exact absurd (chain_muWord_into_zero s t v 1 h1) (by decide)

/-- **NC7 (printed `⊣`-move of `Q₃`):** with the printed target `T̄` instead of `x T̄`, the
two-way automaton built from the unambiguous chain has no run on `ab`, although the chain
accepts `ab`; the repaired construction outputs `s ⊗ t` (`detTwoWay_chain`). -/
theorem nc7_printed_end_move_rejects (s t : K) :
    IsEmpty (TwoWayRun (detTwoWayPrintedEndMove (chainAuto s t)) [false, true]) ∧
      (detTwoWayPrintedEndMove (chainAuto s t)).behaviorOfUnambig [false, true] = 0 := by
  have hnf : ∀ c : DetState (Fin 3) Bool, (∀ X Y, c ≠ .pair X Y) → ∀ j,
      ¬ ((detTwoWayGen (chainAuto s t) true).IsFinal c ∧ j = 3) := by
    intro c hc j h
    cases c with
    | pair X Y => exact hc X Y rfl
    | _ => simp [WeightedTwoWayAuto.IsFinal, detTwoWayGen, detFinal] at h
  have hU := chainAuto_unambiguous s t
  have π := chainRun s t
  have hG1 : ∃! p, (chainAuto s t).IsInit p ∧ p ∈ Ys (chainAuto s t) [false, true] 0 :=
    ⟨_, (init_guard_iff hU π _).mpr rfl, fun y hy => (init_guard_iff hU π y).mp hy⟩
  have r0 := reach_prefix (chainAuto s t) true [false, true]
    (fun x => ¬ ((detTwoWayGen (chainAuto s t) true).IsFinal x.1 ∧ x.2 = 3))
    (fun j => hnf _ (by simp) j) (fun Y j => hnf _ (by simp) j)
  have r1 := r0.step' (c'' := (DetState.pair (Xs (chainAuto s t) [false, true] 0)
      (Ys (chainAuto s t) [false, true] 0), 1))
    (t := ((chainAuto s t).init (Classical.choose hG1.exists)).getD 0) .R rfl
    (by
      show detTrans (chainAuto s t) true _ (tapeAt [false, true] 0) _ _ = _
      rw [tapeAt_zero, Xs_zero]
      exact detTrans_eq_of_move (detMove_start _ true hG1))
    (fun h => by simp at h) (one_mul _)
  have r2 := r1.step' (c'' := (DetState.fwd false bone (Xs (chainAuto s t) [false, true] 0)
      (Ys (chainAuto s t) [false, true] 0), 2)) (t := 1) .R rfl
    (by
      rw [detTwoWayGen_trans]
      exact detTrans_eq_of_move rfl)
    (hnf _ (by simp) _) rfl
  have r3 := reach_fwd (chainAuto s t) true [false, true]
    (fun x => ¬ ((detTwoWayGen (chainAuto s t) true).IsFinal x.1 ∧ x.2 = 3)) (i := 0)
    (by simp) (Xs (chainAuto s t) [false, true] 0) (Ys (chainAuto s t) [false, true] 0)
    (fun _ _ => hnf _ (by simp) _) 1 (by simp)
    (fun c h1 h2 => by rw [show c = 2 by omega]; exact chain_strict s t)
  have hm : bmul (mu (chainAuto s t) false) (ms (chainAuto s t) [false, true] 1 2) =
      ms (chainAuto s t) [false, true] 0 2 :=
    (ms_cons (chainAuto s t) [false, true] (s := 0) (e := 2) (by omega) (by simp)).symm
  have r4 := (r2.trans r3).step' (c'' := (DetState.ret (ms (chainAuto s t) [false, true] 0 2) bone
      (Xs (chainAuto s t) [false, true] 0) (finalSet (chainAuto s t)), 2)) (t := 1) .L
    ⟨by omega, rfl⟩
    (by
      rw [detTwoWayGen_trans]
      refine detTrans_eq_of_move ?_
      show detMove _ true _ (tapeAt [false, true] ([false, true].length + 1)) = _
      rw [tapeAt_last, detMove_fwd_end]
      simp only [List.getElem_cons_zero, Nat.reduceAdd, hm]
      rfl)
    (hnf _ (by simp) _) rfl
  have r5 := reach_ret (chainAuto s t) true [false, true]
    (fun x => ¬ ((detTwoWayGen (chainAuto s t) true).IsFinal x.1 ∧ x.2 = 3)) (i := 0) (e := 2)
    (by omega) (by simp) (Or.inr (chain_strict s t)) (Xs (chainAuto s t) [false, true] 0)
    (finalSet (chainAuto s t)) (fun _ _ => hnf _ (by simp) _) 1 (by omega)
  have hnone : ¬ ∃ pq : Fin 3 × Fin 3, pq.1 ∈ Xs (chainAuto s t) [false, true] 0 ∧
      pq.2 ∈ finalSet (chainAuto s t) ∧ (chainAuto s t).HasTrans pq.1 [false, true][0] pq.2 := by
    rintro ⟨⟨p, q⟩, hp, hq, ht⟩
    simp only [Xs_zero, initSet, finalSet, Finset.mem_filter, Finset.mem_univ, true_and,
      chainAuto_isInit, chainAuto_isFinal, chainAuto_hasTrans] at hp hq ht
    revert hp hq ht
    revert p q
    decide
  have hE : IsEmpty (TwoWayRun (detTwoWayGen (chainAuto s t) true) [false, true]) :=
    isEmpty_of_stuck (detTwoWayGen_isDeterministic _ true) (r4.trans r5) rfl (fun _ h => h)
      (detTwoWayGen_stuck _ true (detMove_ret_none _ true [false, true] (i := 0) (e := 2)
        (by omega) (by simp) _ _ hnone))
  exact ⟨hE, WeightedTwoWayAuto.behaviorOfUnambig_eq_zero _ hE⟩

end Chain

/-- Upper unitriangular `[[1, 1], [0, 1]]`. -/
def mat2S : Mat2Z := ⟨1, 1, 0, 1⟩

/-- Lower unitriangular `[[1, 0], [1, 1]]`. -/
def mat2T : Mat2Z := ⟨1, 0, 1, 1⟩

/-- **Theorem 1 over six semirings.** The deterministic two-way automaton built from the chain
`q₀ --a|s--> q₁ --b|t--> q₂` outputs `s ⊗ t` on `ab` over `ℕ`, `ℤ`, `ℤ/6ℤ` (zero divisors),
the tropical semiring, the one-element semiring (`0 = 1`), and the non-commutative `Mat₂(ℤ)`,
where it keeps the left-to-right order (`S T ≠ T S`). -/
theorem theorem1_six_semirings :
    (detTwoWayOfUnambig (chainAuto (3 : ℕ) 5)).behaviorOfUnambig [false, true] = 15 ∧
    (detTwoWayOfUnambig (chainAuto (-3 : ℤ) 5)).behaviorOfUnambig [false, true] = -15 ∧
    (detTwoWayOfUnambig (chainAuto (⟨3⟩ : ModSemiring 5) ⟨5⟩)).behaviorOfUnambig [false, true] =
      ⟨3⟩ ∧
    (detTwoWayOfUnambig (chainAuto (TropicalNat.fin 3) (.fin 5))).behaviorOfUnambig
      [false, true] = .fin 8 ∧
    (detTwoWayOfUnambig (chainAuto (⟨()⟩ : DeadZero) ⟨()⟩)).behaviorOfUnambig [false, true] = 0 ∧
    (detTwoWayOfUnambig (chainAuto mat2S mat2T)).behaviorOfUnambig [false, true] =
      mat2S * mat2T ∧ mat2S * mat2T ≠ mat2T * mat2S := by
  refine ⟨?_, ?_, ?_, ?_, ?_, detTwoWay_chain _ _, by decide⟩ <;> rw [detTwoWay_chain] <;> rfl

/-! ### Example 8: the transition monoid of `B₁` -/

/-- `α = μ(a)` for `B₁` (states `[p], [q], [psq], [qrp]` numbered `0 .. 3`). -/
def ex8Alpha : BoolMat (Fin 4) := fun p q =>
  decide ((p.val, q.val) ∈ [(0, 1), (1, 0), (2, 3), (3, 2)])

/-- `β = μ(b)` for `B₁`, as printed in Example 8 (it includes `[qrp] --b--> [psq]`, which the
drawing of `B₁` omits). -/
def ex8Beta : BoolMat (Fin 4) := fun p q =>
  decide ((p.val, q.val) ∈ [(0, 0), (0, 2), (3, 0), (3, 2)])

/-- The unambiguous one-way distance automaton `B₁` of Example 8 (`a = false`, `b = true`). -/
def ex8Auto : WeightedOneWayAuto TropicalNat (Fin 4) Bool where
  init p := if p.val = 0 ∨ p.val = 2 then some (.fin 0) else none
  final p := if p.val = 0 ∨ p.val = 3 then some (.fin 0) else none
  trans p a q :=
    if (if a then ex8Beta else ex8Alpha) p q = true then
      some (if a = false ∧ 2 ≤ p.val then .fin 1 else .fin 0)
    else none

/-- `μ(a) = α`. -/
theorem ex8_mu_a : mu ex8Auto false = ex8Alpha := by
  funext p q
  unfold mu ex8Auto
  by_cases h : ex8Alpha p q = true <;> simp [h]

/-- `μ(b) = β`. -/
theorem ex8_mu_b : mu ex8Auto true = ex8Beta := by
  funext p q
  unfold mu ex8Auto
  by_cases h : ex8Beta p q = true <;> simp [h]

/-- Example 8 identities: `α² = 1`, `β² = β`, `β α β = β`. -/
theorem ex8_identities :
    bmul ex8Alpha ex8Alpha = bone ∧ bmul ex8Beta ex8Beta = ex8Beta ∧
      bmul ex8Beta (bmul ex8Alpha ex8Beta) = ex8Beta := by
  decide

/-- The six elements `1, α, β, αβ, βα, αβα` of the transition monoid of `B₁`. -/
def ex8Monoid : List (BoolMat (Fin 4)) :=
  [bone, ex8Alpha, ex8Beta, bmul ex8Alpha ex8Beta, bmul ex8Beta ex8Alpha,
    bmul ex8Alpha (bmul ex8Beta ex8Alpha)]

/-- The transition monoid of `B₁` is `{1, α, β, αβ, βα, αβα}`. -/
theorem ex8_closed (v : List Bool) : muWord ex8Auto v ∈ ex8Monoid := by
  obtain ⟨haa, hbb, hbab⟩ := ex8_identities
  have haa' : ∀ z, bmul ex8Alpha (bmul ex8Alpha z) = z := fun z => by
    rw [← bmul_assoc, haa, bone_bmul]
  have hbb' : ∀ z, bmul ex8Beta (bmul ex8Beta z) = bmul ex8Beta z := fun z => by
    rw [← bmul_assoc, hbb]
  have hbab' : ∀ z, bmul ex8Beta (bmul ex8Alpha (bmul ex8Beta z)) = bmul ex8Beta z := fun z => by
    rw [← bmul_assoc ex8Alpha, ← bmul_assoc, hbab]
  induction v with
  | nil => exact List.mem_cons_self
  | cons a v ih =>
      simp only [muWord]
      simp only [ex8Monoid, List.mem_cons, List.not_mem_nil, or_false] at ih
      rcases ih with h | h | h | h | h | h <;> rw [h] <;> cases a <;>
        simp only [ex8_mu_a, ex8_mu_b, ex8Monoid, List.mem_cons, List.not_mem_nil, or_false,
          bmul_bone, haa, hbb, hbab, haa', hbb', hbab', true_or, or_true]

/-- A witness word for `x ≤_L y` in `B₁`. -/
theorem ex8_lle (v : List Bool) {z x y : BoolMat (Fin 4)} (hv : muWord ex8Auto v = z)
    (h : x = bmul z y) : LLe ex8Auto x y :=
  ⟨z, ⟨v, hv⟩, h⟩

/-- Refuting `x ≤_L y` through a column: if column `c` of `y` vanishes but column `c` of `x` does
not, then `x ≠ z y` for every Boolean matrix `z`. -/
theorem not_lle_of_col {K Q α : Type} [Fintype Q] [DecidableEq Q] {B : WeightedOneWayAuto K Q α}
    {x y : BoolMat Q} (p c : Q) (hy : ∀ r, y r c = false) (hx : x p c = true) : ¬ LLe B x y := by
  rintro ⟨z, _, h⟩
  rw [h] at hx
  obtain ⟨r, _, hr⟩ := (bmul_apply z y p c).mp hx
  rw [hy r] at hr
  exact Bool.false_ne_true hr

/-- **Example 8 (Green's relations):** `1 ≡_L α`, `αβ ≡_L β`, `αβα ≡_L βα`, `β <_L 1`,
`βα <_L 1`, and `β`, `βα` are `≤_L`-incomparable. -/
theorem ex8_green :
    LEquiv ex8Auto bone ex8Alpha ∧
    LEquiv ex8Auto (bmul ex8Alpha ex8Beta) ex8Beta ∧
    LEquiv ex8Auto (bmul ex8Alpha (bmul ex8Beta ex8Alpha)) (bmul ex8Beta ex8Alpha) ∧
    LLt ex8Auto ex8Beta bone ∧ LLt ex8Auto (bmul ex8Beta ex8Alpha) bone ∧
    ¬ LLe ex8Auto ex8Beta (bmul ex8Beta ex8Alpha) ∧
    ¬ LLe ex8Auto (bmul ex8Beta ex8Alpha) ex8Beta := by
  obtain ⟨haa, -, -⟩ := ex8_identities
  have haa' : ∀ z, bmul ex8Alpha (bmul ex8Alpha z) = z := fun z => by
    rw [← bmul_assoc, haa, bone_bmul]
  have ha : muWord ex8Auto [false] = ex8Alpha := by rw [muWord_singleton, ex8_mu_a]
  have hb : muWord ex8Auto [true] = ex8Beta := by rw [muWord_singleton, ex8_mu_b]
  have hba : muWord ex8Auto [true, false] = bmul ex8Beta ex8Alpha := by
    simp only [muWord, ex8_mu_a, ex8_mu_b, bmul_bone]
  have hcolB : ∀ r, ex8Beta r 1 = false := by decide
  have hcolBA : ∀ r, bmul ex8Beta ex8Alpha r 0 = false := by decide
  refine ⟨⟨ex8_lle [false] ha haa.symm, ex8_lle [false] ha (bmul_bone _).symm⟩,
    ⟨ex8_lle [false] ha rfl, ex8_lle [false] ha (haa' _).symm⟩,
    ⟨ex8_lle [false] ha rfl, ex8_lle [false] ha (haa' _).symm⟩,
    ⟨ex8_lle [true] hb (bmul_bone _).symm, not_lle_of_col 1 1 hcolB (by decide)⟩,
    ⟨ex8_lle [true, false] hba (bmul_bone _).symm, not_lle_of_col 0 0 hcolBA (by decide)⟩,
    not_lle_of_col 0 0 hcolBA (by decide), not_lle_of_col 0 1 hcolB (by decide)⟩

/-! ### Remark 1: `∅` and every other subset are reached in `Q₁` -/

/-- A two-state unambiguous automaton over `{0, 1, 2}`: `0 --0--> 0`, `1 --1--> 1`, `Ī = {0}`,
`T̄ = {0, 1}`. -/
def remark1Auto : WeightedOneWayAuto ℕ (Fin 2) (Fin 3) where
  init p := if p = 0 then some 1 else none
  final _ := some 1
  trans p a q := if (a = 0 ∧ p = 0 ∧ q = 0) ∨ (a = 1 ∧ p = 1 ∧ q = 1) then some 1 else none

/-- `remark1Auto` is unambiguous. -/
theorem remark1Auto_unambiguous : IsUnambiguousOneWay remark1Auto := by
  refine isUnambiguousOneWay_of_det ?_ ?_
  · intro p q hp hq
    simp only [WeightedOneWayAuto.IsInit, remark1Auto] at hp hq
    revert p q
    decide
  · intro p a q q' h h'
    simp only [WeightedOneWayAuto.HasTrans, remark1Auto] at h h'
    revert p a q q'
    decide

/-- **Remark 1 repaired (`|Q₁| ≤ 2ⁿ`, not `2ⁿ - 1`):** for the unambiguous two-state automaton
`remark1Auto`, all `2² = 4` subsets of states, `∅` included, occur as `Q₁`-states reached by
`𝒟` on `⊢`. -/
theorem remark1_Q1_all_subsets_reached :
    ∀ Y : Finset (Fin 2), ∃ v : List (Fin 3),
      Reach (detTwoWayOfUnambig remark1Auto) v (fun _ => True) (.scan, 1) (.back Y, 0) 1 := by
  have hY : ∀ Y : Finset (Fin 2), Y = Ys remark1Auto [] 0 ∨ Y = Ys remark1Auto [0] 0 ∨
      Y = Ys remark1Auto [1] 0 ∨ Y = Ys remark1Auto [2] 0 := by
    decide
  intro Y
  have hr : ∀ v : List (Fin 3), Reach (detTwoWayOfUnambig remark1Auto) v (fun _ => True)
      (.scan, 1) (.back (Ys remark1Auto v 0), 0) 1 := fun v =>
    reach_prefix remark1Auto false v (fun _ => True) (fun _ => trivial) (fun _ _ => trivial)
  rcases hY Y with rfl | rfl | rfl | rfl
  · exact ⟨_, hr []⟩
  · exact ⟨_, hr [0]⟩
  · exact ⟨_, hr [1]⟩
  · exact ⟨_, hr [2]⟩

/-- In `remark1_Q1_all_subsets_reached`, the word `2` reaches the empty `Q₁`-state. -/
theorem remark1_empty_Q1 : Ys remark1Auto [2] 0 = ∅ := by
  decide
