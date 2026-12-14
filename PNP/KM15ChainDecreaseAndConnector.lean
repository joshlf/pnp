/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import PNP.KM15MultiValuedCircuitCore

/-!
# Chain Decrease, Inversion Power, Lower Bound (`Theorem 1`), and `s`-Connector (`Lemma 2`)

This module formalizes the chain-combinatorial invariants, the general non-monotone lower bound,
the `k = 2` sharpness counterexample, and the constructive `s`-connector synthesis lemma from
V. V. Kochergin and A. V. Mikhailovich, *Inversion Complexity of Functions of Multi-Valued Logic*
(*Discrete Mathematics and Applications* 27(3):163–168, 2017, `doi:10.1515/dma-2017-0030`;
*Diskretnaya Matematika* 28(4):69–76, 2016, `doi:10.4213/dm1394`; `arXiv:1510.05942`).

## Main Components

1. **Strict Chains, Jumps, and System Decrease (`d_C(F)` and `d(F)`):**
   - `IsStrictChain` (strictly increasing tuple chains in `E_k^n`), coordinate sum `tupleSum`
     bounding chain length by `n * (k - 1) + 1`, consecutive-duplicate contraction `dedupAdj`
     for weakly increasing chains, jumps `IsJump`, `decreaseOnChain`, and `decrease F`.
   - Basis decrease `basisDecrease B := max_{ω ∈ B} d(ω)` with `1 ≤ basisDecrease B`.
2. **Inversion Power (`u_C(f)`, `u(f)`, and `u(B)`):**
   - Strictly decreasing chains `IsStrictDecChain`, chain inversion power `inversionPowerOnChain`,
     function inversion power `inversionPower f`, and basis inversion power `basisInvPower B`.
   - Fundamental bounds `1 ≤ u(f) ≤ d(f) + 1`, `u(f) ≤ k`, and `2 ≤ u(B) ≤ d(B) + 1`, together
     with the exact equivalence between the chain-subsequence and direct strict-chain definitions.
3. **General Non-Monotone Lower Bound (`Lemma 1` and `Theorem 1`):**
   - `km15_lemma1_circuit`: `decrease F + 1 ≤ (basisDecrease B + 1) ^ C.nmCost` for every circuit
     `C` computing `F`, via topologically first non-monotone gate extraction and consecutive
     duplicate contraction of monotone gate inputs.
   - `km15_theorem1_circuit` and `km15_theorem1_of_realizable`:
     `Nat.clog (basisDecrease B + 1) (decrease F + 1) ≤ invComplexity B F`.
4. **Sharp `k = 2` Remark (`{¬x, ¬y}`):**
   - Proves `decrease notXYPair = 2` and `2 ≤ C.nmCost` over EVERY Boolean basis `B : NMBasis 2`,
     plus a concrete 3-variable basis witness `basisNotParity3` where `Theorem 1` yields `1 < 2`.
5. **Constructive `s`-Connector Synthesis (`Lemma 2`):**
   - `IsSConnector` and `km15_lemma2_sConnector` constructing a multiplexed `s`-connector over any
     single-gate basis `B = M_k ∪ {ω}` with `nmCost ≤ max_i I_B(F_i)`, handling both `I_B(F_i) = 0`
     (monotone branches via dummy constant inputs) and `I_B(F_i) > 0` branches seamlessly.
-/

namespace PNP.KM15ChainDecreaseAndConnector

open scoped BigOperators
open PNP.KM15MultiValuedCircuitCore

/-! ## Section 1: Strict Chains, Coordinate Sum, and Consecutive Deduplication -/

/-- A list of tuples in `E_k^n` is a strictly increasing chain (`α̃_1 < α̃_2 < ... < α̃_r`). -/
def IsStrictChain {k n : Nat} : List (KValTuple k n) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ IsStrictChain (b :: rest)

/-- A list of tuples in `E_k^n` is weakly increasing (`α̃_1 ≤ α̃_2 ≤ ... ≤ α̃_r`). -/
def IsWeakChain {k n : Nat} : List (KValTuple k n) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≤ b ∧ IsWeakChain (b :: rest)

/-- Strict coordinatewise order `<` on `KValTuple k n` is decidable. -/
instance instDecidableLtKValTuple {k n : Nat} (a b : KValTuple k n) : Decidable (a < b) :=
  decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm

/-- `IsStrictChain` is decidable on finite tuples. -/
instance instDecidableIsStrictChain {k n : Nat} :
    ∀ c : List (KValTuple k n), Decidable (IsStrictChain c)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | _ :: b :: rest =>
      letI := instDecidableIsStrictChain (b :: rest)
      instDecidableAnd

/-- Tail of a strict chain is a strict chain. -/
theorem IsStrictChain.tail {k n : Nat} :
    ∀ {a : KValTuple k n} {rest : List (KValTuple k n)},
      IsStrictChain (a :: rest) → IsStrictChain rest
  | _, [], _ => trivial
  | _, _ :: _, h => h.2

/-- Every strict chain is weakly increasing. -/
theorem IsStrictChain.toWeak {k n : Nat} :
    ∀ {c : List (KValTuple k n)}, IsStrictChain c → IsWeakChain c
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => ⟨le_of_lt h.1, IsStrictChain.toWeak h.2⟩

/-- In a strict chain `a :: rest`, `a` is strictly below every element of `rest`. -/
theorem IsStrictChain.head_lt_mem {k n : Nat} :
    ∀ {a : KValTuple k n} {rest : List (KValTuple k n)},
      IsStrictChain (a :: rest) → ∀ x ∈ rest, a < x
  | _, [], _, _, hx => by simp at hx
  | a, b :: rest, h, x, hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact h.1
      · exact lt_trans h.1 (IsStrictChain.head_lt_mem h.2 x hx')

/-- Every sublist of a strict chain is a strict chain. -/
theorem IsStrictChain.sublist {k n : Nat} :
    ∀ {c₁ c₂ : List (KValTuple k n)}, List.Sublist c₁ c₂ → IsStrictChain c₂ → IsStrictChain c₁
  | _, _, .slnil, _ => trivial
  | _, _, .cons _ hsub, hc₂ => IsStrictChain.sublist hsub (IsStrictChain.tail hc₂)
  | _, _, .cons_cons (l₁ := l₁) a hsub, hc₂ => by
      have hrec := IsStrictChain.sublist hsub (IsStrictChain.tail hc₂)
      cases l₁ with
      | nil => trivial
      | cons b tl =>
          have hb : b ∈ _ := hsub.subset (by simp)
          exact ⟨IsStrictChain.head_lt_mem hc₂ b hb, hrec⟩

/-- Gluing two strict chains `c₁` (ending at `a`) and `a :: c₂` (starting at `a`) yields a
strict chain `c₁ ++ c₂`. -/
theorem IsStrictChain.glue {k n : Nat} :
    ∀ {c₁ c₂ : List (KValTuple k n)} {a : KValTuple k n},
      IsStrictChain c₁ → c₁.getLast? = some a → IsStrictChain (a :: c₂) →
      IsStrictChain (c₁ ++ c₂)
  | [], _, _, _, hlast, _ => by simp at hlast
  | [x], c₂, a, _, hlast, hc₂ => by
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact hc₂
  | x :: y :: rest, c₂, a, hc₁, hlast, hc₂ => by
      simp only [List.cons_append]
      refine ⟨hc₁.1, IsStrictChain.glue hc₁.2 ?_ hc₂⟩
      simpa using hlast

/-- Appending a single strictly larger element to a strict chain preserves `IsStrictChain`. -/
theorem IsStrictChain.append_singleton {k n : Nat} {c : List (KValTuple k n)}
    {a b : KValTuple k n} (hc : IsStrictChain c) (hlast : c.getLast? = some a) (hab : a < b) :
    IsStrictChain (c ++ [b]) :=
  IsStrictChain.glue hc hlast ⟨hab, trivial⟩

/-- Coordinate sum `∑_j x_j` of a tuple `x : E_k^n`. -/
def tupleSum {k n : Nat} (x : KValTuple k n) : Nat :=
  ∑ j : Fin n, (x j).val

/-- `tupleSum` is bounded above by `n * (k - 1)`. -/
theorem tupleSum_le {k n : Nat} (x : KValTuple k n) :
    tupleSum x ≤ n * (k - 1) := by
  unfold tupleSum
  calc
    ∑ j : Fin n, (x j).val ≤ ∑ _j : Fin n, (k - 1) := by
      apply Finset.sum_le_sum
      intro j _
      have := (x j).isLt
      omega
    _ = n * (k - 1) := by simp

/-- Strictly increasing tuples have strictly increasing coordinate sums. -/
theorem tupleSum_lt_of_lt {k n : Nat} {a b : KValTuple k n} (hab : a < b) :
    tupleSum a < tupleSum b := by
  have hle : ∀ j : Fin n, (a j).val ≤ (b j).val := fun j => (le_of_lt hab) j
  have hex : ∃ j : Fin n, (a j).val < (b j).val := by
    by_contra hall
    push Not at hall
    apply ne_of_lt hab
    funext j
    exact Fin.ext (le_antisymm (hle j) (hall j))
  rcases hex with ⟨j₀, hj₀⟩
  exact Finset.sum_lt_sum (fun j _ => hle j) ⟨j₀, Finset.mem_univ j₀, hj₀⟩

/-- Along a strict chain `a :: rest`, `tupleSum a + rest.length ≤ n * (k - 1)`. -/
theorem isStrictChain_sum_add_len_le {k n : Nat} :
    ∀ {a : KValTuple k n} {rest : List (KValTuple k n)},
      IsStrictChain (a :: rest) → tupleSum a + rest.length ≤ n * (k - 1)
  | a, [], _ => by simpa using tupleSum_le a
  | a, b :: rest, h => by
      have hlt := tupleSum_lt_of_lt h.1
      have ih := isStrictChain_sum_add_len_le h.2
      simp only [List.length_cons]
      omega

/-- Every strict chain in `E_k^n` has length at most `n * (k - 1) + 1`. -/
theorem isStrictChain_length_le {k n : Nat} (c : List (KValTuple k n)) (hc : IsStrictChain c) :
    c.length ≤ n * (k - 1) + 1 := by
  cases c with
  | nil => simp
  | cons a rest =>
      have h := isStrictChain_sum_add_len_le hc
      simp only [List.length_cons]
      omega

/-- Remove consecutive duplicate elements from a list. -/
def dedupAdj {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: rest => if a = b then dedupAdj (b :: rest) else a :: dedupAdj (b :: rest)

/-- `dedupAdj` of a nonempty list starts with its first element. -/
theorem dedupAdj_head_eq {α : Type*} [DecidableEq α] :
    ∀ (a : α) (rest : List α), ∃ tl, dedupAdj (a :: rest) = a :: tl
  | a, [] => ⟨[], rfl⟩
  | a, b :: rest => by
      unfold dedupAdj
      split_ifs with h
      · subst h; exact dedupAdj_head_eq a rest
      · exact ⟨dedupAdj (b :: rest), rfl⟩

/-- Applying `dedupAdj` to a weakly increasing chain produces a strictly increasing chain. -/
theorem isStrictChain_dedupAdj {k n : Nat} :
    ∀ (c : List (KValTuple k n)), IsWeakChain c → IsStrictChain (dedupAdj c)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, hc => by
      unfold dedupAdj
      split_ifs with hab
      · exact isStrictChain_dedupAdj (b :: rest) hc.2
      · rcases dedupAdj_head_eq b rest with ⟨tl, htl⟩
        rw [htl]
        have hrec := isStrictChain_dedupAdj (b :: rest) hc.2
        rw [htl] at hrec
        exact ⟨lt_of_le_of_ne hc.1 hab, hrec⟩

/-- Mapping a monotone tuple map `h` along a weakly increasing chain preserves weak increase. -/
theorem isWeakChain_map_mono {k n q : Nat} {h : KValTuple k n → KValTuple k q}
    (hh : Monotone h) :
    ∀ {c : List (KValTuple k n)}, IsWeakChain c → IsWeakChain (c.map h)
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, hc => ⟨hh hc.1, isWeakChain_map_mono hh hc.2⟩

/-! ## Section 2: Jumps, Chain Decrease, System Decrease, and Basis Decrease -/

/-- A pair `(a, b)` is a jump for system `F` if `a ≤ b` and some component strictly decreases. -/
def IsJump {k n m : Nat} (F : KValSys k n m) (a b : KValTuple k n) : Prop :=
  a ≤ b ∧ ∃ j : Fin m, F j b < F j a

/-- `IsJump` is decidable. -/
instance instDecidableIsJump {k n m : Nat} (F : KValSys k n m) (a b : KValTuple k n) :
    Decidable (IsJump F a b) :=
  instDecidableAnd

/-- Number of adjacent jumps of system `F` along a list `c` of tuples. -/
def decreaseOnChain {k n m : Nat} (F : KValSys k n m) : List (KValTuple k n) → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if IsJump F a b then 1 else 0) + decreaseOnChain F (b :: rest)

/-- `decreaseOnChain` is bounded by `c.length - 1`. -/
theorem decreaseOnChain_le_length_sub_one {k n m : Nat} (F : KValSys k n m) :
    ∀ c : List (KValTuple k n), decreaseOnChain F c ≤ c.length - 1
  | [] => by simp [decreaseOnChain]
  | [_] => by simp [decreaseOnChain]
  | _ :: b :: rest => by
      have ih := decreaseOnChain_le_length_sub_one F (b :: rest)
      simp only [decreaseOnChain, List.length_cons] at ih ⊢
      split_ifs <;> omega

/-- On any strict chain in `E_k^n`, `decreaseOnChain F c ≤ n * (k - 1)`. -/
theorem decreaseOnChain_le_mul_pred {k n m : Nat} (F : KValSys k n m)
    {c : List (KValTuple k n)} (hc : IsStrictChain c) :
    decreaseOnChain F c ≤ n * (k - 1) := by
  have h1 := decreaseOnChain_le_length_sub_one F c
  have h2 := isStrictChain_length_le c hc
  omega

/-- Gluing two chains at their shared endpoint `a` adds their jump counts. -/
theorem decreaseOnChain_glue {k n m : Nat} (F : KValSys k n m) :
    ∀ {c₁ c₂ : List (KValTuple k n)} {a : KValTuple k n},
      c₁.getLast? = some a →
      decreaseOnChain F (c₁ ++ c₂) = decreaseOnChain F c₁ + decreaseOnChain F (a :: c₂)
  | [], _, _, hlast => by simp at hlast
  | [x], c₂, a, hlast => by
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [decreaseOnChain]
  | x :: y :: rest, c₂, a, hlast => by
      simp only [List.cons_append, decreaseOnChain]
      have hsub : decreaseOnChain F ((y :: rest) ++ c₂) =
          decreaseOnChain F (y :: rest) + decreaseOnChain F (a :: c₂) :=
        decreaseOnChain_glue F (by simpa using hlast)
      simp only [List.cons_append] at hsub
      rw [hsub, Nat.add_assoc]

/-- Appending one element to a chain never decreases `decreaseOnChain`. -/
theorem decreaseOnChain_le_append_singleton {k n m : Nat} (F : KValSys k n m)
    {c : List (KValTuple k n)} {a b : KValTuple k n} (hlast : c.getLast? = some a) :
    decreaseOnChain F c ≤ decreaseOnChain F (c ++ [b]) := by
  rw [decreaseOnChain_glue F hlast]
  exact Nat.le_add_right _ _

/-- `dedupAdj` preserves the number of adjacent jumps of a function along a weakly increasing list. -/
theorem decreaseOnChain_dedupAdj {k n m : Nat} (F : KValSys k n m) :
    ∀ (c : List (KValTuple k n)),
      decreaseOnChain F (dedupAdj c) = decreaseOnChain F c
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
      unfold dedupAdj
      split_ifs with hab
      · subst hab
        have hno : ¬ IsJump F a a := by
          rintro ⟨_, j, hj⟩
          exact lt_irrefl _ hj
        simp only [decreaseOnChain, hno, ↓reduceIte, Nat.zero_add]
        exact decreaseOnChain_dedupAdj F (a :: rest)
      · rcases dedupAdj_head_eq b rest with ⟨tl, htl⟩
        rw [htl]
        simp only [decreaseOnChain]
        have ih := decreaseOnChain_dedupAdj F (b :: rest)
        rw [htl] at ih
        rw [ih]

/-- System decrease `d(F)`: maximum of `decreaseOnChain F c` over all strict chains `c`. -/
noncomputable def decrease {k n m : Nat} (F : KValSys k n m) : Nat :=
  sSup { d : Nat | ∃ c : List (KValTuple k n), IsStrictChain c ∧ decreaseOnChain F c = d }

private theorem decrease_set_bddAbove {k n m : Nat} (F : KValSys k n m) :
    BddAbove { d : Nat | ∃ c : List (KValTuple k n), IsStrictChain c ∧ decreaseOnChain F c = d } :=
  ⟨n * (k - 1), fun _ ⟨_, hc, hd⟩ => hd ▸ decreaseOnChain_le_mul_pred F hc⟩

private theorem decrease_set_nonempty {k n m : Nat} (F : KValSys k n m) :
    { d : Nat | ∃ c : List (KValTuple k n), IsStrictChain c ∧ decreaseOnChain F c = d }.Nonempty :=
  ⟨0, [], trivial, rfl⟩

/-- `decreaseOnChain F c ≤ decrease F` for every strict chain `c`. -/
theorem decreaseOnChain_le_decrease {k n m : Nat} (F : KValSys k n m)
    {c : List (KValTuple k n)} (hc : IsStrictChain c) :
    decreaseOnChain F c ≤ decrease F :=
  le_csSup (decrease_set_bddAbove F) ⟨c, hc, rfl⟩

/-- Every system `F` has an optimal strict chain attaining `decrease F`. -/
theorem exists_chain_decrease {k n m : Nat} (F : KValSys k n m) :
    ∃ c : List (KValTuple k n), IsStrictChain c ∧ decreaseOnChain F c = decrease F :=
  Nat.sSup_mem (decrease_set_nonempty F) (decrease_set_bddAbove F)

/-- Universal upper-bound characterization of `decrease F`. -/
theorem decrease_le_iff {k n m : Nat} (F : KValSys k n m) (B : Nat) :
    decrease F ≤ B ↔ ∀ c : List (KValTuple k n), IsStrictChain c → decreaseOnChain F c ≤ B := by
  constructor
  · intro h c hc
    exact le_trans (decreaseOnChain_le_decrease F hc) h
  · intro h
    exact csSup_le (decrease_set_nonempty F) (fun _ ⟨c, hc, hd⟩ => hd ▸ h c hc)

/-- Universal bound `decrease F ≤ n * (k - 1)`. -/
theorem decrease_le_mul_pred {k n m : Nat} (F : KValSys k n m) :
    decrease F ≤ n * (k - 1) :=
  (decrease_le_iff F _).mpr (fun _ hc => decreaseOnChain_le_mul_pred F hc)

/-- A system has decrease `0` if and only if every component function is monotone. -/
theorem decrease_eq_zero_iff_monotone {k n m : Nat} (F : KValSys k n m) :
    decrease F = 0 ↔ IsMonotoneSys F := by
  constructor
  · intro h0 j a b hab
    by_contra hlt
    have hlt' : F j b < F j a := lt_of_not_ge hlt
    have hne : a ≠ b := fun heq => by subst heq; exact lt_irrefl _ hlt'
    have hchain : IsStrictChain [a, b] := ⟨lt_of_le_of_ne hab hne, trivial⟩
    have hj : IsJump F a b := ⟨hab, j, hlt'⟩
    have hle := decreaseOnChain_le_decrease F hchain
    simp only [decreaseOnChain, hj, ↓reduceIte, h0] at hle
    omega
  · intro hm
    apply Nat.eq_zero_of_le_zero
    rw [decrease_le_iff]
    intro c hc
    induction c with
    | nil => rfl
    | cons a rest ih =>
        cases rest with
        | nil => rfl
        | cons b tl =>
            have hno : ¬ IsJump F a b := by
              rintro ⟨hab, j, hj⟩
              exact not_lt_of_ge (hm j hab) hj
            simp only [decreaseOnChain, hno, ↓reduceIte, Nat.zero_add]
            exact ih hc.2

/-- Basis decrease `d(B) = max { d(ω) | ω ∈ B }`. -/
noncomputable def basisDecrease {k : Nat} (B : NMBasis k) : Nat :=
  (B.gates.map (fun g => decrease (singleSys g.fn))).foldl max 0

private theorem foldl_max_ge_init : ∀ (l : List Nat) (acc : Nat), acc ≤ l.foldl max acc
  | [], _ => le_rfl
  | a :: l, acc => le_trans (le_max_left acc a) (foldl_max_ge_init l (max acc a))

private theorem le_foldl_max_of_mem :
    ∀ {l : List Nat} {x : Nat}, x ∈ l → ∀ acc, x ≤ l.foldl max acc
  | [], _, hx, _ => by simp at hx
  | a :: l, x, hx, acc => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact le_trans (le_max_right acc x) (foldl_max_ge_init l (max acc x))
      · exact le_foldl_max_of_mem hx' (max acc a)

private theorem foldl_max_mem_or_init :
    ∀ (l : List Nat) (acc : Nat), l.foldl max acc = acc ∨ l.foldl max acc ∈ l
  | [], _ => Or.inl rfl
  | a :: l, acc => by
      rcases foldl_max_mem_or_init l (max acc a) with h | h
      · rw [List.foldl_cons, h]
        rcases le_total acc a with hle | hle
        · exact Or.inr (by rw [max_eq_right hle]; simp)
        · exact Or.inl (max_eq_left hle)
      · exact Or.inr (List.mem_cons_of_mem a h)

/-- Every gate `g ∈ B.gates` satisfies `decrease (singleSys g.fn) ≤ basisDecrease B`. -/
theorem decrease_le_basisDecrease {k : Nat} (B : NMBasis k) {g : NMGateSpec k} (hg : g ∈ B.gates) :
    decrease (singleSys g.fn) ≤ basisDecrease B :=
  le_foldl_max_of_mem (List.mem_map_of_mem (f := fun g : NMGateSpec k => decrease (singleSys g.fn)) hg) 0

/-- Every non-monotone basis has `1 ≤ basisDecrease B`. -/
theorem one_le_basisDecrease {k : Nat} (B : NMBasis k) : 1 ≤ basisDecrease B := by
  cases h : B.gates with
  | nil => exact absurd h B.nonempty
  | cons g gs =>
      have hg : g ∈ B.gates := by simp [h]
      have hnm : ¬ IsMonotoneSys (singleSys g.fn) := by
        intro hm
        exact B.all_nonmonotone g hg (hm 0)
      have hpos : decrease (singleSys g.fn) ≠ 0 := by
        intro h0
        exact hnm ((decrease_eq_zero_iff_monotone _).mp h0)
      have hle := decrease_le_basisDecrease B hg
      omega

/-- Every non-monotone basis satisfies `1 < basisDecrease B + 1`. -/
theorem one_lt_basisDecrease_succ {k : Nat} (B : NMBasis k) : 1 < basisDecrease B + 1 := by
  have := one_le_basisDecrease B
  omega

/-! ## Section 3: Inversion Power `u_C(f)`, `u(f)`, and `u(B)` -/

/-- A list of tuples is a strictly increasing chain along which `f` is strictly decreasing. -/
def IsStrictDecChain {k n : Nat} (f : KValFn k n) : List (KValTuple k n) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ f b < f a ∧ IsStrictDecChain f (b :: rest)

/-- Every `IsStrictDecChain f c` is a strict chain. -/
theorem IsStrictDecChain.toStrictChain {k n : Nat} {f : KValFn k n} :
    ∀ {c : List (KValTuple k n)}, IsStrictDecChain f c → IsStrictChain c
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => ⟨h.1, IsStrictDecChain.toStrictChain h.2.2⟩

/-- Along `IsStrictDecChain f (a :: rest)`, every step is a jump of `singleSys f`, so
`decreaseOnChain (singleSys f) (a :: rest) = rest.length`. -/
theorem IsStrictDecChain.decreaseOnChain_eq {k n : Nat} {f : KValFn k n} :
    ∀ {a : KValTuple k n} {rest : List (KValTuple k n)},
      IsStrictDecChain f (a :: rest) →
      decreaseOnChain (singleSys f) (a :: rest) = rest.length
  | _, [], _ => rfl
  | a, b :: rest, h => by
      have hj : IsJump (singleSys f) a b := ⟨le_of_lt h.1, ⟨0, by decide⟩, h.2.1⟩
      simp only [decreaseOnChain, hj, ↓reduceIte, List.length_cons]
      rw [IsStrictDecChain.decreaseOnChain_eq h.2.2]
      omega

/-- Along `IsStrictDecChain f (a :: rest)`, `rest.length ≤ (f a).val`, hence `c.length ≤ k`. -/
theorem IsStrictDecChain.length_le_val_add_one {k n : Nat} {f : KValFn k n} :
    ∀ {a : KValTuple k n} {rest : List (KValTuple k n)},
      IsStrictDecChain f (a :: rest) → rest.length ≤ (f a).val
  | _, [], _ => Nat.zero_le _
  | a, b :: rest, h => by
      have hlt : (f b).val < (f a).val := h.2.1
      have ih := IsStrictDecChain.length_le_val_add_one h.2.2
      simp only [List.length_cons]
      omega

/-- Any strictly decreasing chain of `f` has length at most `k`. -/
theorem IsStrictDecChain.length_le_k {k n : Nat} {f : KValFn k n}
    {c : List (KValTuple k n)} (hc : IsStrictDecChain f c) :
    c.length ≤ k := by
  cases c with
  | nil => exact Nat.zero_le _
  | cons a rest =>
      have h1 := IsStrictDecChain.length_le_val_add_one hc
      have h2 := (f a).isLt
      simp only [List.length_cons]
      omega

/-- Chain inversion power `u_C(f)`: maximum length of a subsequence of `c` on which `f` is
strictly decreasing. -/
noncomputable def inversionPowerOnChain {k n : Nat} (f : KValFn k n)
    (c : List (KValTuple k n)) : Nat :=
  sSup { t : Nat | ∃ sub : List (KValTuple k n),
    List.Sublist sub c ∧ IsStrictDecChain f sub ∧ sub.length = t }

/-- Inversion power `u(f)`: maximum length of a strictly increasing chain along which `f`
strictly decreases. -/
noncomputable def inversionPower {k n : Nat} (f : KValFn k n) : Nat :=
  sSup { t : Nat | ∃ c : List (KValTuple k n), IsStrictDecChain f c ∧ c.length = t }

private theorem invPower_set_bddAbove {k n : Nat} (f : KValFn k n) :
    BddAbove { t : Nat | ∃ c : List (KValTuple k n), IsStrictDecChain f c ∧ c.length = t } :=
  ⟨k, fun _ ⟨_, hc, hl⟩ => hl ▸ IsStrictDecChain.length_le_k hc⟩

private theorem invPower_set_nonempty {k n : Nat} (f : KValFn k n) :
    { t : Nat | ∃ c : List (KValTuple k n), IsStrictDecChain f c ∧ c.length = t }.Nonempty :=
  ⟨0, [], trivial, rfl⟩

/-- Any strictly decreasing chain `c` for `f` satisfies `c.length ≤ inversionPower f`. -/
theorem length_le_inversionPower {k n : Nat} (f : KValFn k n)
    {c : List (KValTuple k n)} (hc : IsStrictDecChain f c) :
    c.length ≤ inversionPower f :=
  le_csSup (invPower_set_bddAbove f) ⟨c, hc, rfl⟩

/-- Every `f` admits a strictly decreasing chain of length `inversionPower f`. -/
theorem exists_strictDecChain_inversionPower {k n : Nat} (f : KValFn k n) :
    ∃ c : List (KValTuple k n), IsStrictDecChain f c ∧ c.length = inversionPower f :=
  Nat.sSup_mem (invPower_set_nonempty f) (invPower_set_bddAbove f)

/-- Equivalence with the paper's subsequence definition: `u(f) = sup_C u_C(f)`. -/
theorem inversionPower_eq_sSup_onChain {k n : Nat} (f : KValFn k n) :
    inversionPower f =
      sSup { u : Nat | ∃ c : List (KValTuple k n), IsStrictChain c ∧ inversionPowerOnChain f c = u } := by
  have hsubBdd : ∀ c : List (KValTuple k n),
      BddAbove { t : Nat | ∃ sub : List (KValTuple k n),
        List.Sublist sub c ∧ IsStrictDecChain f sub ∧ sub.length = t } :=
    fun _ => ⟨k, fun _ ⟨_, _, hdec, hl⟩ => hl ▸ IsStrictDecChain.length_le_k hdec⟩
  have hsubNe : ∀ c : List (KValTuple k n),
      { t : Nat | ∃ sub : List (KValTuple k n),
        List.Sublist sub c ∧ IsStrictDecChain f sub ∧ sub.length = t }.Nonempty :=
    fun c => ⟨0, [], List.nil_sublist c, trivial, rfl⟩
  have hbdd : BddAbove { u : Nat | ∃ c : List (KValTuple k n),
      IsStrictChain c ∧ inversionPowerOnChain f c = u } := by
    refine ⟨k, fun _ ⟨c, _, hu⟩ => ?_⟩
    rw [← hu]
    exact csSup_le (hsubNe c) (fun _ ⟨_, _, hdec, hl⟩ => hl ▸ IsStrictDecChain.length_le_k hdec)
  apply le_antisymm
  · rcases exists_strictDecChain_inversionPower f with ⟨c, hc, hlen⟩
    have hmem : inversionPowerOnChain f c ∈ { u : Nat | ∃ c' : List (KValTuple k n),
        IsStrictChain c' ∧ inversionPowerOnChain f c' = u } :=
      ⟨c, IsStrictDecChain.toStrictChain hc, rfl⟩
    have hle1 : c.length ≤ inversionPowerOnChain f c :=
      le_csSup (hsubBdd c) ⟨c, List.Sublist.refl c, hc, rfl⟩
    exact le_trans (hlen ▸ hle1) (le_csSup hbdd hmem)
  · have hne : { u : Nat | ∃ c : List (KValTuple k n),
        IsStrictChain c ∧ inversionPowerOnChain f c = u }.Nonempty :=
      ⟨inversionPowerOnChain f [], [], trivial, rfl⟩
    apply csSup_le hne
    rintro _ ⟨c, _, rfl⟩
    apply csSup_le (hsubNe c)
    rintro _ ⟨sub, _, hdec, rfl⟩
    exact length_le_inversionPower f hdec

/-- `inversionPower f ≤ k`. -/
theorem inversionPower_le_k {k n : Nat} (f : KValFn k n) : inversionPower f ≤ k :=
  csSup_le (invPower_set_nonempty f) (fun _ ⟨_, hc, hl⟩ => hl ▸ IsStrictDecChain.length_le_k hc)

/-- For every `f` and `k ≥ 1`, `1 ≤ inversionPower f`. -/
theorem one_le_inversionPower {k n : Nat} (hk : 1 ≤ k) (f : KValFn k n) :
    1 ≤ inversionPower f := by
  let x₀ : KValTuple k n := fun _ => ⟨0, by omega⟩
  exact length_le_inversionPower f (c := [x₀]) trivial

/-- Every non-monotone function `f` has `2 ≤ inversionPower f`. -/
theorem two_le_inversionPower_of_not_monotone {k n : Nat} {f : KValFn k n}
    (hf : ¬ IsMonotoneKVal f) : 2 ≤ inversionPower f := by
  have hex : ∃ a b : KValTuple k n, a ≤ b ∧ f b < f a := by
    by_contra h
    push Not at h
    exact hf (fun a b hab => h a b hab)
  rcases hex with ⟨a, b, hab, hlt⟩
  have hne : a ≠ b := fun heq => by subst heq; exact lt_irrefl _ hlt
  exact length_le_inversionPower f (c := [a, b]) ⟨lt_of_le_of_ne hab hne, hlt, trivial⟩

/-- Fundamental relation `u(f) ≤ d(f) + 1`. -/
theorem inversionPower_le_decrease_add_one {k n : Nat} (f : KValFn k n) :
    inversionPower f ≤ decrease (singleSys f) + 1 := by
  rcases exists_strictDecChain_inversionPower f with ⟨c, hc, hlen⟩
  rw [← hlen]
  cases c with
  | nil => simp
  | cons a rest =>
      have hd := decreaseOnChain_le_decrease (singleSys f) (IsStrictDecChain.toStrictChain hc)
      rw [IsStrictDecChain.decreaseOnChain_eq hc] at hd
      simp only [List.length_cons]
      omega

/-- Extract a strictly increasing, `f`-strictly-decreasing family `β : Fin s → KValTuple k n`
from `s = inversionPower f`. -/
theorem exists_strictDecFamily {k n : Nat} (f : KValFn k n) :
    ∃ β : Fin (inversionPower f) → KValTuple k n,
      StrictMono β ∧ StrictAnti (fun i => f (β i)) := by
  rcases exists_strictDecChain_inversionPower f with ⟨c, hc, hlen⟩
  have hget : ∀ {l : List (KValTuple k n)}, IsStrictDecChain f l →
      ∀ (i j : Fin l.length), i < j → l[i] < l[j] ∧ f l[j] < f l[i] := by
    intro l
    induction l with
    | nil => intro _ i; exact Fin.elim0 i
    | cons a rest ih =>
        intro hl i j hij
        cases rest with
        | nil =>
            have hi := i.isLt
            have hj := j.isLt
            have hij' : i.val < j.val := hij
            simp only [List.length_singleton] at hi hj
            omega
        | cons b tl =>
            cases i using Fin.cases with
            | zero =>
                cases j using Fin.cases with
                | zero => exact absurd hij (lt_irrefl _)
                | succ j' =>
                    cases j' using Fin.cases with
                    | zero => exact ⟨hl.1, hl.2.1⟩
                    | succ j'' =>
                        have hrec := ih hl.2.2 ⟨0, by simp⟩
                          ⟨j''.val + 1, by simp⟩
                          (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ _))
                        exact ⟨lt_trans hl.1 hrec.1, lt_trans hrec.2 hl.2.1⟩
            | succ i' =>
                cases j using Fin.cases with
                | zero => exact absurd hij (Nat.not_lt_zero _)
                | succ j' =>
                    have hij' : i' < j' := Fin.succ_lt_succ_iff.mp hij
                    exact ih hl.2.2 i' j' hij'
  let β : Fin (inversionPower f) → KValTuple k n := fun i => c[i.val]'(by omega)
  refine ⟨β, ?_, ?_⟩
  · intro i j hij
    exact (hget hc ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij).1
  · intro i j hij
    exact (hget hc ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij).2

/-- Basis inversion power `u(B) = max { u(ω) | ω ∈ B }`. -/
noncomputable def basisInvPower {k : Nat} (B : NMBasis k) : Nat :=
  (B.gates.map (fun g => inversionPower g.fn)).foldl max 0

/-- Every gate `g ∈ B.gates` satisfies `inversionPower g.fn ≤ basisInvPower B`. -/
theorem inversionPower_le_basisInvPower {k : Nat} (B : NMBasis k)
    {g : NMGateSpec k} (hg : g ∈ B.gates) :
    inversionPower g.fn ≤ basisInvPower B :=
  le_foldl_max_of_mem (List.mem_map_of_mem (f := fun g : NMGateSpec k => inversionPower g.fn) hg) 0

/-- Every basis `B` contains a gate attaining `basisInvPower B`. -/
theorem exists_gate_basisInvPower {k : Nat} (B : NMBasis k) :
    ∃ g ∈ B.gates, inversionPower g.fn = basisInvPower B := by
  have hne : B.gates ≠ [] := B.nonempty
  rcases foldl_max_mem_or_init (B.gates.map (fun g => inversionPower g.fn)) 0 with h0 | hmem
  · cases hg : B.gates with
    | nil => exact absurd hg hne
    | cons g gs =>
        have hmem_g : g ∈ B.gates := by simp [hg]
        have h2 := two_le_inversionPower_of_not_monotone (B.all_nonmonotone g hmem_g)
        have hle := inversionPower_le_basisInvPower B hmem_g
        rw [basisInvPower, h0] at hle
        omega
  · rw [List.mem_map] at hmem
    rcases hmem with ⟨g, hg, heq⟩
    exact ⟨g, hg, heq⟩

/-- Every non-monotone basis satisfies `2 ≤ basisInvPower B`. -/
theorem two_le_basisInvPower {k : Nat} (B : NMBasis k) : 2 ≤ basisInvPower B := by
  rcases exists_gate_basisInvPower B with ⟨g, hg, heq⟩
  rw [← heq]
  exact two_le_inversionPower_of_not_monotone (B.all_nonmonotone g hg)

/-- Every non-monotone basis satisfies `basisInvPower B ≤ basisDecrease B + 1`. -/
theorem basisInvPower_le_basisDecrease_add_one {k : Nat} (B : NMBasis k) :
    basisInvPower B ≤ basisDecrease B + 1 := by
  rcases exists_gate_basisInvPower B with ⟨g, hg, heq⟩
  rw [← heq]
  exact le_trans (inversionPower_le_decrease_add_one g.fn)
    (Nat.add_le_add_right (decrease_le_basisDecrease B hg) 1)

/-! ## Section 4: `Lemma 1` and `Theorem 1` (General Lower Bound) -/

-- Count of adjacent descents `w b < w a` along a list `c`.
private def descentCount {α : Type*} {k : Nat} (w : α → Fin k) : List α → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if w b < w a then 1 else 0) + descentCount w (b :: rest)

private theorem descentCount_le_decrease_of_monotone_inputs {k n q : Nat}
    (ω : KValFn k q) (h : Fin q → KValFn k n) (hh : ∀ a, IsMonotoneKVal (h a))
    {c : List (KValTuple k n)} (hc : IsStrictChain c) :
    descentCount (fun x => ω (fun a => h a x)) c ≤ decrease (singleSys ω) := by
  let hTuple : KValTuple k n → KValTuple k q := fun x a => h a x
  have hmono : Monotone hTuple := fun _ _ hxy a => hh a hxy
  have hweak : IsWeakChain (c.map hTuple) := isWeakChain_map_mono hmono (IsStrictChain.toWeak hc)
  have hstrict : IsStrictChain (dedupAdj (c.map hTuple)) :=
    isStrictChain_dedupAdj (c.map hTuple) hweak
  have heq : ∀ c : List (KValTuple k n), IsStrictChain c →
      descentCount (fun x => ω (fun a => h a x)) c =
        decreaseOnChain (singleSys ω) (c.map hTuple) := by
    intro c
    induction c with
    | nil => intro _; rfl
    | cons a rest ih =>
        intro hcr
        cases rest with
        | nil => rfl
        | cons b tl =>
            have hab : hTuple a ≤ hTuple b := hmono (le_of_lt hcr.1)
            have hj : IsJump (singleSys ω) (hTuple a) (hTuple b) ↔
                ω (hTuple b) < ω (hTuple a) := by
              constructor
              · rintro ⟨_, _, hlt⟩; exact hlt
              · intro hlt; exact ⟨hab, ⟨0, by decide⟩, hlt⟩
            simp only [descentCount, List.map_cons, decreaseOnChain]
            rw [ih hcr.2]
            by_cases hlt : ω (hTuple b) < ω (hTuple a)
            · have hjt : IsJump (singleSys ω) (hTuple a) (hTuple b) := hj.mpr hlt
              simp [hlt, hjt, hTuple]
            · have hjf : ¬ IsJump (singleSys ω) (hTuple a) (hTuple b) := fun h' => hlt (hj.mp h')
              simp [hlt, hjf, hTuple]
  rw [heq c hc, ← decreaseOnChain_dedupAdj (singleSys ω) (c.map hTuple)]
  exact decreaseOnChain_le_decrease (singleSys ω) hstrict

-- Clean head-preserving split at the first descent of `w` in a strict chain `c`.
private theorem split_at_first_descent {k n m : Nat}
    (F : KValSys k n m) (w : KValTuple k n → Fin k) :
    ∀ {d : Nat} (a : KValTuple k n) (rest : List (KValTuple k n)),
      IsStrictChain (a :: rest) → descentCount w (a :: rest) = d + 1 →
      ∃ (c₁ c₂ : List (KValTuple k n)),
        c₁.head? = some a ∧
        IsStrictChain c₁ ∧ IsStrictChain c₂ ∧
        descentCount w c₁ = 0 ∧ descentCount w c₂ = d ∧
        decreaseOnChain F (a :: rest) ≤ decreaseOnChain F c₁ + 1 + decreaseOnChain F c₂
  | _, a, [], _, hd => by simp [descentCount] at hd
  | d, a, b :: tl, hc, hd => by
      by_cases hlt : w b < w a
      · have hdtl : descentCount w (b :: tl) = d := by
          simp only [descentCount, hlt, ↓reduceIte] at hd
          omega
        refine ⟨[a], b :: tl, rfl, trivial, hc.2, rfl, hdtl, ?_⟩
        simp only [decreaseOnChain]
        split_ifs <;> omega
      · have hdtl : descentCount w (b :: tl) = d + 1 := by
          simp only [descentCount, hlt, ↓reduceIte, Nat.zero_add] at hd
          exact hd
        rcases split_at_first_descent F w b tl hc.2 hdtl with
          ⟨c₁, c₂, hhead, hc₁, hc₂, hd₁, hd₂, hdec⟩
        cases c₁ with
        | nil => simp at hhead
        | cons y ys =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            subst y
            refine ⟨a :: b :: ys, c₂, rfl, ⟨hc.1, hc₁⟩, hc₂, ?_, hd₂, ?_⟩
            · simp only [descentCount, hlt, ↓reduceIte, Nat.zero_add, hd₁]
            · simp only [decreaseOnChain] at hdec ⊢
              split_ifs <;> omega

-- Segment splitting inequality for `Lemma 1`.
private theorem decreaseOnChain_factor_bound {k n m : Nat}
    (F : KValSys k n m) (G : KValSys k (n + 1) m) (w : KValTuple k n → Fin k)
    (hFG : ∀ j x, F j x = G j (snocTuple x (w x))) :
    ∀ {c : List (KValTuple k n)}, IsStrictChain c →
      decreaseOnChain F c + 1 ≤ (descentCount w c + 1) * (decrease G + 1) := by
  have hzero : ∀ (c : List (KValTuple k n)), IsStrictChain c → descentCount w c = 0 →
      decreaseOnChain F c ≤ decrease G := by
    intro c hc hd0
    have hlift : ∀ c : List (KValTuple k n), IsStrictChain c → descentCount w c = 0 →
        IsStrictChain (c.map (fun x => snocTuple x (w x))) := by
      intro c
      induction c with
      | nil => intro _ _; trivial
      | cons a rest ih =>
          intro hcr hdl
          cases rest with
          | nil => trivial
          | cons b tl =>
              simp only [descentCount] at hdl
              have hnotlt : ¬ w b < w a := fun hlt => by simp [hlt] at hdl
              have hdl' : descentCount w (b :: tl) = 0 := by simp [hnotlt] at hdl; exact hdl
              exact ⟨snoc_lt_of_lt_of_le hcr.1 (not_lt.mp hnotlt), ih hcr.2 hdl'⟩
    have hdeq : ∀ c : List (KValTuple k n), IsStrictChain c → descentCount w c = 0 →
        decreaseOnChain F c =
          decreaseOnChain G (c.map (fun x => snocTuple x (w x))) := by
      intro c
      induction c with
      | nil => intro _ _; rfl
      | cons a rest ih =>
          intro hcr hdl
          cases rest with
          | nil => rfl
          | cons b tl =>
              simp only [descentCount] at hdl
              have hnotlt : ¬ w b < w a := fun hlt => by simp [hlt] at hdl
              have hdl' : descentCount w (b :: tl) = 0 := by simp [hnotlt] at hdl; exact hdl
              have hj : IsJump F a b ↔ IsJump G (snocTuple a (w a)) (snocTuple b (w b)) := by
                constructor
                · rintro ⟨hab, j, hlt⟩
                  exact ⟨snoc_mono hab (not_lt.mp hnotlt), j, by rwa [← hFG j a, ← hFG j b]⟩
                · rintro ⟨_, j, hlt⟩
                  exact ⟨le_of_lt hcr.1, j, by rwa [hFG j a, hFG j b]⟩
              simp only [decreaseOnChain, List.map_cons]
              rw [ih hcr.2 hdl']
              by_cases hja : IsJump F a b
              · simp [hja, hj.mp hja]
              · simp [hja, mt hj.mpr hja]
    rw [hdeq c hc hd0]
    exact decreaseOnChain_le_decrease G (hlift c hc hd0)
  suffices haux : ∀ (d : Nat) (c : List (KValTuple k n)),
      IsStrictChain c → descentCount w c = d →
      decreaseOnChain F c + 1 ≤ (d + 1) * (decrease G + 1) by
    intro c hc; exact haux (descentCount w c) c hc rfl
  intro d
  induction d with
  | zero =>
      intro c hc hd0
      rw [Nat.one_mul]
      exact Nat.add_le_add_right (hzero c hc hd0) 1
  | succ d ih =>
      intro c hc hd
      cases c with
      | nil => simp [descentCount] at hd
      | cons a rest =>
          rcases split_at_first_descent F w a rest hc hd with
            ⟨c₁, c₂, _, hc₁, hc₂, hd₁, hd₂, hdec⟩
          have h1 : decreaseOnChain F c₁ ≤ decrease G := hzero c₁ hc₁ hd₁
          have h2 : decreaseOnChain F c₂ + 1 ≤ (d + 1) * (decrease G + 1) := ih c₂ hc₂ hd₂
          have hmul : (d + 1 + 1) * (decrease G + 1) =
              (decrease G + 1) + (d + 1) * (decrease G + 1) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          omega

/-- **Lemma 1 (Kochergin–Mikhailovich, 2016/2017):** Every circuit `C` over `B` realizing `F`
satisfies `d(F) + 1 ≤ (d(B) + 1) ^ I_B(C)`. -/
theorem km15_lemma1_circuit {k n m : Nat} {B : NMBasis k} {F : KValSys k n m}
    (C : KValCircuit k n m B) (hC : C.Computes F) :
    decrease F + 1 ≤ (basisDecrease B + 1) ^ C.nmCost := by
  suffices hgen : ∀ (r : Nat) {n : Nat} (F : KValSys k n m) (C : KValCircuit k n m B),
      C.Computes F → C.nmCost = r → decrease F + 1 ≤ (basisDecrease B + 1) ^ r by
    exact hgen C.nmCost F C hC rfl
  intro r
  induction r with
  | zero =>
      intro n F C hC h0
      have hmon := isMonotoneSys_of_nmCost_zero C hC h0
      rw [(decrease_eq_zero_iff_monotone F).mpr hmon]
      simp
  | succ r ih =>
      intro n F C hC hcost
      rcases first_nm_decomp C hcost with ⟨idx, h, hh, C', hcost', heval⟩
      let G : KValSys k (n + 1) m := fun j v => C'.eval v j
      have hG : C'.Computes G := fun _ _ => rfl
      have hIH : decrease G + 1 ≤ (basisDecrease B + 1) ^ r := ih G C' hG hcost'
      let ω := (B.gates[idx]).fn
      let w : KValTuple k n → Fin k := fun x => ω (fun a => h a x)
      have hFG : ∀ j x, F j x = G j (snocTuple x (w x)) := by
        intro j x
        rw [← hC j x, heval x j]
      rcases exists_chain_decrease F with ⟨c, hc, hdc⟩
      rw [← hdc]
      have hfac := decreaseOnChain_factor_bound F G w hFG hc
      have hdesc : descentCount w c ≤ basisDecrease B :=
        le_trans (descentCount_le_decrease_of_monotone_inputs ω h hh hc)
          (decrease_le_basisDecrease B (List.getElem_mem idx.isLt))
      calc
        decreaseOnChain F c + 1 ≤ (descentCount w c + 1) * (decrease G + 1) := hfac
        _ ≤ (basisDecrease B + 1) * (decrease G + 1) :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_right hdesc 1)
        _ ≤ (basisDecrease B + 1) * (basisDecrease B + 1) ^ r :=
          Nat.mul_le_mul_left _ hIH
        _ = (basisDecrease B + 1) ^ (r + 1) := by rw [Nat.pow_succ']

/-- **Theorem 1 (Circuit Form):** Every circuit `C` over `B` realizing `F` uses at least
`Nat.clog (d(B) + 1) (d(F) + 1)` non-monotone gates. -/
theorem km15_theorem1_circuit {k n m : Nat} {B : NMBasis k} {F : KValSys k n m}
    (C : KValCircuit k n m B) (hC : C.Computes F) :
    Nat.clog (basisDecrease B + 1) (decrease F + 1) ≤ C.nmCost :=
  (Nat.clog_le_iff_le_pow (one_lt_basisDecrease_succ B)).mpr (km15_lemma1_circuit C hC)

/-- **Theorem 1 (Inversion Complexity Form):** For every realizable system `F` over `B`,
`Nat.clog (d(B) + 1) (d(F) + 1) ≤ I_B(F)`. -/
theorem km15_theorem1_of_realizable {k n m : Nat} {B : NMBasis k} {F : KValSys k n m}
    (hR : Realizable B F) :
    Nat.clog (basisDecrease B + 1) (decrease F + 1) ≤ invComplexity B F := by
  rcases exists_optimal_circuit hR with ⟨C, hC, hcost⟩
  rw [← hcost]
  exact km15_theorem1_circuit C hC

/-! ## Section 5: Sharp `k = 2` Remark (`F = {¬x, ¬y}`) -/

/-- The 2-variable, 2-output Boolean system `F = {¬x, ¬y}` over `E_2`. -/
def notXYPair : KValSys 2 2 2 :=
  fun j x => if j.val = 0 then ⟨1 - (x 0).val, by omega⟩ else ⟨1 - (x 1).val, by omega⟩

/-- The system `{¬x, ¬y}` has exact decrease `d({¬x, ¬y}) = 2`. -/
theorem decrease_notXYPair : decrease notXYPair = 2 := by
  apply le_antisymm
  · exact decrease_le_mul_pred notXYPair
  · let t0 : KValTuple 2 2 := fun _ => ⟨0, by decide⟩
    let t1 : KValTuple 2 2 := fun i => if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    let t2 : KValTuple 2 2 := fun _ => ⟨1, by decide⟩
    have hc : IsStrictChain [t0, t1, t2] := by decide
    have hd : decreaseOnChain notXYPair [t0, t1, t2] = 2 := by decide
    have hle := decreaseOnChain_le_decrease notXYPair hc
    omega

/-- **Remark (Kochergin–Mikhailovich, 2016/2017):** Even at `k = 2`, NO circuit over ANY
Boolean basis `B : NMBasis 2` can realize `{¬x, ¬y}` with fewer than `2` non-monotone gates. -/
theorem km15_remark_notXYPair_lb (B : NMBasis 2) (C : KValCircuit 2 2 2 B)
    (hC : C.Computes notXYPair) : 2 ≤ C.nmCost := by
  by_contra hlt
  have hcases : C.nmCost = 0 ∨ C.nmCost = 1 := by omega
  rcases hcases with h0 | h1
  · have hmon := isMonotoneSys_of_nmCost_zero C hC h0
    have hd0 := (decrease_eq_zero_iff_monotone notXYPair).mpr hmon
    rw [decrease_notXYPair] at hd0
    omega
  · rcases first_nm_decomp C h1 with ⟨idx, h, _, C', hcost', heval⟩
    have hmonC' : IsMonotoneSys (fun j v => C'.eval v j) :=
      isMonotoneSys_of_nmCost_zero C' (fun _ _ => rfl) hcost'
    let w : KValTuple 2 2 → Fin 2 := fun x => (B.gates[idx]).fn (fun a => h a x)
    let t0 : KValTuple 2 2 := fun _ => ⟨0, by decide⟩
    let t1 : KValTuple 2 2 := fun i => if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    let t2 : KValTuple 2 2 := fun _ => ⟨1, by decide⟩
    have h01 : t0 ≤ t1 := by decide
    have h12 : t1 ≤ t2 := by decide
    have hw01 : w t1 < w t0 := by
      by_contra hge
      have hle : w t0 ≤ w t1 := not_lt.mp hge
      have hm := hmonC' ⟨0, by decide⟩ (snoc_mono h01 hle)
      dsimp only [w] at hm
      rw [← heval t0 ⟨0, by decide⟩, ← heval t1 ⟨0, by decide⟩,
        hC ⟨0, by decide⟩ t0, hC ⟨0, by decide⟩ t1] at hm
      exact absurd hm (by decide)
    have hw12 : w t2 < w t1 := by
      by_contra hge
      have hle : w t1 ≤ w t2 := not_lt.mp hge
      have hm := hmonC' ⟨1, by decide⟩ (snoc_mono h12 hle)
      dsimp only [w] at hm
      rw [← heval t1 ⟨1, by decide⟩, ← heval t2 ⟨1, by decide⟩,
        hC ⟨1, by decide⟩ t1, hC ⟨1, by decide⟩ t2] at hm
      exact absurd hm (by decide)
    have hlt0 := (w t0).isLt
    have hlt1 : (w t1).val < (w t0).val := hw01
    have hlt2 : (w t2).val < (w t1).val := hw12
    omega

/-- Negated 3-variable parity `¬(x_0 ⊕ x_1 ⊕ x_2)` on `E_2^3`. -/
def notParity3 : KValFn 2 3 :=
  fun x => ⟨1 - ((x 0).val + (x 1).val + (x 2).val) % 2, by omega⟩

/-- `notParity3` is non-monotone. -/
theorem not_monotone_notParity3 : ¬ IsMonotoneKVal notParity3 := by
  intro hm
  let t0 : KValTuple 2 3 := fun _ => ⟨0, by decide⟩
  let t1 : KValTuple 2 3 := fun i => if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  have hle : t0 ≤ t1 := by decide
  exact absurd (hm hle) (by decide)

/-- The 3-variable Boolean basis `M_2 ∪ {¬(x_0 ⊕ x_1 ⊕ x_2)}` having `d(B) = 2`. -/
def basisNotParity3 : NMBasis 2 :=
  singleGateBasis notParity3 not_monotone_notParity3

/-- `decrease (singleSys notParity3) ≥ 2` (witnessed by `000 < 100 < 110 < 111`). -/
theorem two_le_decrease_notParity3 : 2 ≤ decrease (singleSys notParity3) := by
  let t0 : KValTuple 2 3 := fun _ => ⟨0, by decide⟩
  let t1 : KValTuple 2 3 := fun i => if i.val < 1 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  let t2 : KValTuple 2 3 := fun i => if i.val < 2 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  let t3 : KValTuple 2 3 := fun _ => ⟨1, by decide⟩
  have hc : IsStrictChain [t0, t1, t2, t3] := by decide
  have hd : decreaseOnChain (singleSys notParity3) [t0, t1, t2, t3] = 2 := by decide
  have hle := decreaseOnChain_le_decrease (singleSys notParity3) hc
  omega

/-- Sharpness gap witnessing the `Remark`: for `B = M_2 ∪ {¬parity_3}` and `F = {¬x, ¬y}`,
`Theorem 1` yields lower bound `1`, whereas every circuit realizing `F` requires `≥ 2` gates. -/
theorem km15_remark_strict_gap (C : KValCircuit 2 2 2 basisNotParity3)
    (hC : C.Computes notXYPair) :
    Nat.clog (basisDecrease basisNotParity3 + 1) (decrease notXYPair + 1) < C.nmCost := by
  have hdB : 2 ≤ basisDecrease basisNotParity3 := by
    have hle := decrease_le_basisDecrease basisNotParity3 (g := ⟨3, notParity3⟩) (by
      simp [basisNotParity3, singleGateBasis])
    exact le_trans two_le_decrease_notParity3 hle
  have hclog : Nat.clog (basisDecrease basisNotParity3 + 1) (decrease notXYPair + 1) ≤ 1 := by
    rw [decrease_notXYPair, Nat.clog_le_iff_le_pow (by omega), Nat.pow_one]
    omega
  have hlb := km15_remark_notXYPair_lb basisNotParity3 C hC
  omega

/-! ## Section 6: Constructive `s`-Connector Synthesis (`Lemma 2`) -/

/-- A system `G : KValSys k (s + n) m` is an `s`-connector for systems `Fs : Fin s → KValSys k n m`
if setting the `s` selector inputs to unit vector `e_i` yields `Fs i`. -/
def IsSConnector {k n m s : Nat} (hk : 2 ≤ k)
    (Fs : Fin s → KValSys k n m) (G : KValSys k (s + n) m) : Prop :=
  ∀ (i : Fin s) (j : Fin m) (x : KValTuple k n),
    G j (appendTuple (unitTuple k hk i) x) = Fs i j x

private theorem snoc_appendTuple_eq {k d w : Nat} (u : KValTuple k d) (v : KValTuple k w)
    (a : Fin k) :
    snocTuple (appendTuple u v) a = appendTuple u (snocTuple v a) := by
  funext p
  refine Fin.lastCases ?_ (fun j => ?_) p
  · have hlast : Fin.last (d + w) = Fin.natAdd d (Fin.last w) := by ext; simp
    change snocTuple (appendTuple u v) a (Fin.last (d + w)) =
      appendTuple u (snocTuple v a) (Fin.last (d + w))
    rw [snocTuple, Fin.snoc_last, hlast, appendTuple_right, snocTuple, Fin.snoc_last]
  · refine Fin.addCases (fun i => ?_) (fun l => ?_) j
    · have hcast : (Fin.castAdd w i).castSucc = Fin.castAdd (w + 1) i := by ext; simp
      change snocTuple (appendTuple u v) a (Fin.castAdd w i).castSucc =
        appendTuple u (snocTuple v a) (Fin.castAdd w i).castSucc
      rw [snocTuple, Fin.snoc_castSucc, hcast, appendTuple_left, appendTuple_left]
    · have hnat : (Fin.natAdd d l).castSucc = Fin.natAdd d l.castSucc := by ext; simp
      change snocTuple (appendTuple u v) a (Fin.natAdd d l).castSucc =
        appendTuple u (snocTuple v a) (Fin.natAdd d l).castSucc
      rw [snocTuple, Fin.snoc_castSucc, hnat, appendTuple_right, appendTuple_right,
        snocTuple, Fin.snoc_castSucc]

-- Monotone multiplexer `max_{i : Fin s} min(φ(z_i), h_i(x))` on `s + n` variables (`s ≥ 1`).
private def muxMon {k n s : Nat} (hk : 2 ≤ k) (hs : 0 < s)
    (hs_fn : Fin s → KValFn k n) : KValFn k (s + n) :=
  fun v =>
    Finset.univ.sup' ⟨⟨0, hs⟩, Finset.mem_univ _⟩
      (fun i : Fin s =>
        min (phiBoost k (by omega) (v (Fin.castAdd n i)))
          (hs_fn i (fun l => v (Fin.natAdd s l))))

private theorem muxMon_mono {k n s : Nat} (hk : 2 ≤ k) (hs : 0 < s)
    (hs_fn : Fin s → KValFn k n) (hmono : ∀ i, IsMonotoneKVal (hs_fn i)) :
    IsMonotoneKVal (muxMon hk hs hs_fn) := by
  intro v₁ v₂ hv
  unfold muxMon
  refine Finset.sup'_le _ _ (fun i _ => ?_)
  refine le_trans ?_ (Finset.le_sup' (f := fun i : Fin s =>
    min (phiBoost k (by omega) (v₂ (Fin.castAdd n i)))
      (hs_fn i (fun l => v₂ (Fin.natAdd s l)))) (Finset.mem_univ i))
  exact min_le_min (monotone_phiBoost k (by omega) (hv _)) (hmono i (fun l => hv _))

private theorem muxMon_unitTuple {k n s : Nat} (hk : 2 ≤ k) (hs : 0 < s)
    (hs_fn : Fin s → KValFn k n) (i : Fin s) (x : KValTuple k n) :
    muxMon hk hs hs_fn (appendTuple (unitTuple k hk i) x) = hs_fn i x := by
  unfold muxMon
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun i' _ => ?_)
    have hright : (fun l => appendTuple (unitTuple k hk i) x (Fin.natAdd s l)) = x := by
      funext l; exact appendTuple_right _ _ l
    rw [appendTuple_left, hright]
    by_cases heq : i' = i
    · subst heq
      rw [unitTuple_self, phiBoost_one k hk, min_eq_right (fin_le_maxVal (by omega) _)]
    · rw [unitTuple_ne k hk heq, phiBoost_zero]
      exact le_trans (min_le_left _ _) (Fin.mk_le_mk.mpr (Nat.zero_le _))
  · have hle : min (phiBoost k (by omega)
        (appendTuple (unitTuple k hk i) x (Fin.castAdd n i)))
        (hs_fn i (fun l => appendTuple (unitTuple k hk i) x (Fin.natAdd s l))) ≤
        Finset.univ.sup' ⟨⟨0, hs⟩, Finset.mem_univ _⟩
          (fun i' : Fin s =>
            min (phiBoost k (by omega) (appendTuple (unitTuple k hk i) x (Fin.castAdd n i')))
              (hs_fn i' (fun l => appendTuple (unitTuple k hk i) x (Fin.natAdd s l)))) :=
      Finset.le_sup' (f := fun i' : Fin s =>
        min (phiBoost k (by omega) (appendTuple (unitTuple k hk i) x (Fin.castAdd n i')))
          (hs_fn i' (fun l => appendTuple (unitTuple k hk i) x (Fin.natAdd s l))))
        (Finset.mem_univ i)
    refine le_trans ?_ hle
    have hright : (fun l => appendTuple (unitTuple k hk i) x (Fin.natAdd s l)) = x := by
      funext l; exact appendTuple_right _ _ l
    rw [appendTuple_left, hright, unitTuple_self, phiBoost_one k hk,
      min_eq_right (fin_le_maxVal (by omega) _)]

/-- **Lemma 2 (Constructive `s`-Connector, Kochergin–Mikhailovich 2016/2017):** Over any
single-gate basis `B = M_k ∪ {ω}`, if each system `Fs i` (`i : Fin s`) is realized with at most
`r` non-monotone gates, then there exists an `s`-connector `G` realized with at most `r`
non-monotone gates (handling both monotone `I_B(F_i) = 0` and non-monotone `I_B(F_i) > 0`
branches). -/
theorem km15_lemma2_sConnector {k n m s r : Nat} {B : NMBasis k}
    (hsingle : B.gates.length = 1) (hk : 2 ≤ k)
    (Fs : Fin s → KValSys k n m)
    (hFs : ∀ i : Fin s, ∃ C : KValCircuit k n m B, C.Computes (Fs i) ∧ C.nmCost ≤ r) :
    ∃ (G : KValSys k (s + n) m) (C : KValCircuit k (s + n) m B),
      IsSConnector hk Fs G ∧ C.Computes G ∧ C.nmCost ≤ r := by
  by_cases hs : s = 0
  · subst hs
    let G : KValSys k (0 + n) m := fun _ _ => ⟨0, by omega⟩
    have hG : IsMonotoneSys G := fun _ => isMonotoneKVal_const _
    refine ⟨G, KValCircuit.ofMonotoneSys B G hG, fun i => Fin.elim0 i,
      KValCircuit.computes_ofMonotoneSys B G hG, by simp⟩
  · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs
    suffices hgen : ∀ (r : Nat) {n : Nat} (Fs : Fin s → KValSys k n m),
        (∀ i : Fin s, ∃ C : KValCircuit k n m B, C.Computes (Fs i) ∧ C.nmCost ≤ r) →
        ∃ (G : KValSys k (s + n) m) (C : KValCircuit k (s + n) m B),
          IsSConnector hk Fs G ∧ C.Computes G ∧ C.nmCost ≤ r by
      exact hgen r Fs hFs
    intro r
    induction r with
    | zero =>
        intro n Fs hFs0
        have hmon : ∀ i : Fin s, IsMonotoneSys (Fs i) := by
          intro i
          rcases hFs0 i with ⟨C, hC, hcost⟩
          exact isMonotoneSys_of_nmCost_zero C hC (Nat.eq_zero_of_le_zero hcost)
        let G : KValSys k (s + n) m := fun j => muxMon hk hs_pos (fun i => Fs i j)
        have hGm : IsMonotoneSys G := fun j => muxMon_mono hk hs_pos _ (fun i => hmon i j)
        refine ⟨G, KValCircuit.ofMonotoneSys B G hGm, ?_,
          KValCircuit.computes_ofMonotoneSys B G hGm, by simp⟩
        intro i j x
        exact muxMon_unitTuple hk hs_pos (fun i' => Fs i' j) i x
    | succ r ih =>
        intro n Fs hFs1
        let idx0 : Fin B.gates.length := ⟨0, by omega⟩
        let q := (B.gates[idx0]).arity
        let ω := (B.gates[idx0]).fn
        -- Factor every branch `i : Fin s`, handling both `C.nmCost = 0` and `C.nmCost > 0`.
        have hbranch : ∀ i : Fin s,
            ∃ (hi : Fin q → KValFn k n) (_ : ∀ a, IsMonotoneKVal (hi a))
              (Fi' : KValSys k (n + 1) m) (Ci' : KValCircuit k (n + 1) m B),
              Ci'.Computes Fi' ∧ Ci'.nmCost ≤ r ∧
              ∀ j x, Fi' j (snocTuple x (ω (fun a => hi a x))) = Fs i j x := by
          intro i
          rcases hFs1 i with ⟨C, hC, hcost⟩
          cases hc : C.nmCost with
          | zero =>
              have hmon := isMonotoneSys_of_nmCost_zero C hC hc
              let hi : Fin q → KValFn k n := fun _ _ => ⟨0, by omega⟩
              let Fi' : KValSys k (n + 1) m := fun j v => Fs i j (Fin.init v)
              have hFi' : IsMonotoneSys Fi' := fun j _ _ hv => hmon j (init_mono hv)
              refine ⟨hi, fun _ => isMonotoneKVal_const _, Fi',
                KValCircuit.ofMonotoneSys B Fi' hFi',
                KValCircuit.computes_ofMonotoneSys B Fi' hFi', by simp, ?_⟩
              intro j x
              simp [Fi', snocTuple]
          | succ c =>
              rcases first_nm_decomp C hc with ⟨idx, hi', hhi', Ci', hci', heval⟩
              have hidx : idx = idx0 := by ext; have := idx.isLt; omega
              subst hidx
              refine ⟨hi', hhi', fun j v => Ci'.eval v j, Ci', fun _ _ => rfl, by omega, ?_⟩
              intro j x
              dsimp only
              rw [← heval x j, hC j x]
        choose h_in hh_in Fs' Cs' hCs' hCs'_cost hfactor using hbranch
        rcases ih Fs' (fun i => ⟨Cs' i, hCs' i, hCs'_cost i⟩) with
          ⟨G', CG', hconn', hCG', hCG'_cost⟩
        -- Build 1-gate front-end computing `(z, x) ↦ snocTuple (z, x) (ω (M(z, x)))`.
        let M : Fin q → KValFn k (s + n) :=
          fun a => muxMon hk hs_pos (fun i => h_in i a)
        have hM : ∀ a, IsMonotoneKVal (M a) :=
          fun a => muxMon_mono hk hs_pos _ (fun i => hh_in i a)
        let idSys : KValSys k (s + n + 1) (s + n + 1) := fun j => kValProj j
        have hid : IsMonotoneSys idSys := fun j => isMonotoneKVal_proj j
        let Cprep : KValCircuit k (s + n) (s + n + 1) B :=
          KValCircuit.ofSingleNMGate B idx0 M hM idSys hid
        let Cfull : KValCircuit k (s + n) m B := CG'.comp Cprep
        let G : KValSys k (s + n) m := fun j v => Cfull.eval v j
        refine ⟨G, Cfull, ?_, fun _ _ => rfl, ?_⟩
        · intro i j x
          simp only [G, Cfull, KValCircuit.eval_comp, Cprep, KValCircuit.eval_ofSingleNMGate,
            idSys, kValProj]
          rw [hCG' j]
          have hMunit : (fun a => M a (appendTuple (unitTuple k hk i) x)) =
              (fun a => h_in i a x) := by
            funext a
            exact muxMon_unitTuple hk hs_pos (fun i' => h_in i' a) i x
          rw [hMunit, snoc_appendTuple_eq, hconn' i j (snocTuple x (ω (fun a => h_in i a x)))]
          exact hfactor i j x
        · simp only [Cfull, KValCircuit.nmCost_comp, Cprep, KValCircuit.nmCost_ofSingleNMGate]
          omega

/-- Inversion-complexity form of `Lemma 2`: if each `Fs i` is realizable over a single-gate
basis `B = M_k ∪ {ω}`, then there exists an `s`-connector `G` with
`I_B(G) ≤ max_{i : Fin s} I_B(Fs i)`. -/
theorem km15_lemma2_invComplexity {k n m s : Nat} {B : NMBasis k}
    (hsingle : B.gates.length = 1) (hk : 2 ≤ k)
    (Fs : Fin s → KValSys k n m)
    (hR : ∀ i : Fin s, Realizable B (Fs i)) :
    ∃ G : KValSys k (s + n) m,
      IsSConnector hk Fs G ∧ Realizable B G ∧
      invComplexity B G ≤ Finset.univ.sup (fun i : Fin s => invComplexity B (Fs i)) := by
  let r := Finset.univ.sup (fun i : Fin s => invComplexity B (Fs i))
  have hFs : ∀ i : Fin s, ∃ C : KValCircuit k n m B, C.Computes (Fs i) ∧ C.nmCost ≤ r := by
    intro i
    rcases exists_optimal_circuit (hR i) with ⟨C, hC, hcost⟩
    refine ⟨C, hC, ?_⟩
    rw [hcost]
    exact Finset.le_sup (f := fun i : Fin s => invComplexity B (Fs i)) (Finset.mem_univ i)
  rcases km15_lemma2_sConnector hsingle hk Fs hFs with ⟨G, C, hconn, hC, hcost⟩
  exact ⟨G, hconn, ⟨C, hC⟩, le_trans (invComplexity_le_of_circuit C hC) hcost⟩

end PNP.KM15ChainDecreaseAndConnector
