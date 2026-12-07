/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.SipserDepthTautologiesCore

/-!
# Depth-`(2 * K + 1)` Subexponential `PHP` Refutations & Scaled `depthSepCNF` Upper Bounds

Constructs depth-calibrated `AC⁰`-Frege refutations of the propositional pigeonhole principle
`phpCNF n` via the `B`-ary constant-depth exact-counting framework of
`PNP.SipserDepthTautologiesCore` (Krajíček 1994; Impagliazzo–Krajíček 2002;
Pitassi–Rossman–Servedio–Tan *STOC* 2016 / *SIAM J. Comput.*; Håstad *JACM* 2020), and defines the
genuine unsatisfiable CNF family `depthSepCNF d N` together with its linear-size depth-`sepTargetDepth d`
upper bound. All definitions and theorems are constructive within `[propext, Quot.sound]`.

Prior-art attribution:
- `cslib-frontier` (`Boolean/Hastad.lean` for circuit switching, `Logics/Propositional/Frege.lean`).

## Main Results

1. **`AC⁰` Pigeonhole Formulas & Leaf Combinators (`Section 1`):**
   - `pvAC`, `qfAC`, `hybAC`: depth-`≤ 1`, size-`≤ n + 1` `AC02Formula` encodings of `p_{i, j}`,
     `⋁_{j < ℓ} p_{i, j}`, and the column-by-column hybrid leaf vectors.
   - Constructive `AC0Derives` combinators for zero-hole falsification, monotonicity
     (`qfAC n i ℓ ⇒ qfAC n i (ℓ + 1)`), single-hole increment
     (`qfAC n i (ℓ + 1) ⇒ qfAC n i ℓ, p_{i, ℓ}`), pigeon totality (`⇒ qfAC n i n`), and hole
     injectivity (`p_{t₁, ℓ}, p_{t₂, ℓ} ⇒`).
2. **Depth-`(2 * K + 1)` Subexponential `PHP` Refutations (`Section 2`):**
   - `ac0Frege_php_depth_subexp_ub`: for every `K ≥ 1`, `B ≥ 2`, and `n + 1 ≤ B ^ K`, `phpCNF n`
     has an explicit `AC0FregeRefutation (phpCNF n) (2 * K + 1)` of symbol size at most
     `(4 * B ^ K) ^ (3 * K * B + 16)`.
3. **Depth-Calibrated Scaled CNF Family `depthSepCNF d N` (`Section 3`):**
   - `sepExp d := 5 ^ (d + 2)`, `sepTargetDepth d := 4 * sepExp d + 1`, `phpScaleB d N`,
     `phpScaleM d N`, `depthSepCNF d N`: a genuine unsatisfiable CNF family of linear size
     (`cnfSize (depthSepCNF d N) ≤ 2 * N + 25`, `depthSepVarCount d N ≤ 2 * N + 2`) with explicit
     linear-size depth-`sepTargetDepth d` refutations (`π.symbolSize ≤ N + 8 ^ 22`, hence
     `≤ 2 ^ 66 * (N + 2)`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SipserDepthPHPUpperBound

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP
open PNP.AC0FregeTseitinCore
open PNP.SipserDepthTautologies

/-! ## Section 1: `AC⁰` Pigeonhole Formulas, Hybrid Vectors, and Leaf Combinators -/

/-- The pigeonhole variable `p_{i, j}` ("pigeon `i` sits in hole `j`") as an `AC02Formula`,
defaulting to `.const false` outside `i < n + 1` and `j < n`. -/
def pvAC (n i j : Nat) : AC02Formula ((n + 1) * n) :=
  if h : i < n + 1 ∧ j < n then .var (phpVar n ⟨i, h.1⟩ ⟨j, h.2⟩) else .const false

/-- `pvAC` is XOR-free. -/
theorem pvAC_hasNoXor (n i j : Nat) : (pvAC n i j).hasNoXor = true := by
  dsimp only [pvAC]; split <;> rfl

/-- `pvAC` has alternation depth `0`. -/
theorem pvAC_depth (n i j : Nat) : (pvAC n i j).depth = 0 := by
  dsimp only [pvAC]; split <;> rfl

/-- `pvAC` has AST symbol size `1`. -/
theorem pvAC_size (n i j : Nat) : (pvAC n i j).size = 1 := by
  dsimp only [pvAC]; split <;> rfl

/-- In-range evaluation of `pvAC n i j`. -/
theorem pvAC_eq {n i j : Nat} (hi : i < n + 1) (hj : j < n) :
    pvAC n i j = .var (phpVar n ⟨i, hi⟩ ⟨j, hj⟩) := by
  dsimp only [pvAC]
  simp only [hi, hj, and_self, ↓reduceDIte]

/-- Disjunction `⋁_{j < ℓ} p_{i, j}` as a depth-`1` flat `AC02Formula.orList`. -/
def qfAC (n i ℓ : Nat) : AC02Formula ((n + 1) * n) :=
  .orList ((List.range ℓ).map (pvAC n i ·))

/-- `qfAC` is XOR-free. -/
theorem qfAC_hasNoXor (n i ℓ : Nat) : (qfAC n i ℓ).hasNoXor = true := by
  dsimp only [qfAC, AC02Formula.hasNoXor]
  have h : ∀ xs : List (AC02Formula ((n + 1) * n)),
      (∀ x ∈ xs, x.hasNoXor = true) → AC02Formula.hasNoXor.allNoXor xs = true := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        dsimp only [AC02Formula.hasNoXor.allNoXor]
        rw [Bool.and_eq_true]
        exact ⟨hxs x List.mem_cons_self, ih fun g hg => hxs g (List.mem_cons_of_mem _ hg)⟩
  exact h _ fun f hf => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
    exact pvAC_hasNoXor n i j

/-- `qfAC` has alternation depth `1`. -/
theorem qfAC_depth (n i ℓ : Nat) : (qfAC n i ℓ).depth = 1 := by
  dsimp only [qfAC, AC02Formula.depth]
  have hm : ∀ xs : List (AC02Formula ((n + 1) * n)),
      (∀ x ∈ xs, x.depth = 0) → AC02Formula.depth.maxDepth xs = 0 := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        dsimp only [AC02Formula.depth.maxDepth]
        rw [hxs x List.mem_cons_self, ih fun g hg => hxs g (List.mem_cons_of_mem _ hg)]
        rfl
  rw [hm _ fun f hf => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf; exact pvAC_depth n i j]

/-- `qfAC n i ℓ` has AST symbol size `ℓ + 1`. -/
theorem qfAC_size (n i ℓ : Nat) : (qfAC n i ℓ).size = ℓ + 1 := by
  dsimp only [qfAC, AC02Formula.size]
  have hs : ∀ js : List Nat,
      AC02Formula.size.sumSize (js.map (pvAC n i ·)) = js.length := by
    intro js
    induction js with
    | nil => rfl
    | cons j js ih =>
        simp only [List.map_cons, AC02Formula.size.sumSize, List.length_cons, pvAC_size, ih]
        omega
  rw [hs, List.length_range]
  omega

/-- Hybrid leaf vector between holes `ℓ` and `ℓ + 1` in `AC02Formula`. -/
def hybAC (n ℓ t i : Nat) : AC02Formula ((n + 1) * n) :=
  if i < n + 1 then (if i < t then qfAC n i (ℓ + 1) else qfAC n i ℓ) else .const false

/-- Every hybrid leaf is XOR-free. -/
theorem hybAC_hasNoXor (n ℓ t i : Nat) : (hybAC n ℓ t i).hasNoXor = true := by
  dsimp only [hybAC]
  split_ifs
  · exact qfAC_hasNoXor n i (ℓ + 1)
  · exact qfAC_hasNoXor n i ℓ
  · rfl

/-- Every hybrid leaf has alternation depth `≤ 1`. -/
theorem hybAC_depth_le (n ℓ t i : Nat) : (hybAC n ℓ t i).depth ≤ 1 := by
  dsimp only [hybAC]
  split_ifs
  · rw [qfAC_depth]
  · rw [qfAC_depth]
  · exact Nat.zero_le 1

/-- For `ℓ ≤ n`, every hybrid leaf has AST size `≤ n + 2`. -/
theorem hybAC_size_le {n ℓ : Nat} (hℓ : ℓ ≤ n) (t i : Nat) : (hybAC n ℓ t i).size ≤ n + 2 := by
  dsimp only [hybAC]
  split_ifs
  · rw [qfAC_size]; omega
  · rw [qfAC_size]; omega
  · dsimp only [AC02Formula.size]; omega

private theorem hybAC_colEnd_size_le (n i : Nat) : (hybAC n n 0 i).size ≤ n + 1 := by
  dsimp only [hybAC]
  split_ifs
  · omega
  · rw [qfAC_size]
  · dsimp only [AC02Formula.size]; omega

/-- Consecutive hybrids `t` and `t + 1` agree away from `t`. -/
theorem hybAC_succ_agree (n ℓ t i : Nat) (hi : i ≠ t) : hybAC n ℓ t i = hybAC n ℓ (t + 1) i := by
  dsimp only [hybAC]
  split_ifs <;> first | rfl | omega

/-- The `t`-th leaf of hybrid `(ℓ, t)` (`t < n + 1`) is `qfAC n t ℓ`. -/
theorem hybAC_at {n t : Nat} (ℓ : Nat) (ht : t < n + 1) : hybAC n ℓ t t = qfAC n t ℓ := by
  dsimp only [hybAC]
  split_ifs <;> first | rfl | omega

/-- The `t`-th leaf of hybrid `(ℓ, t + 1)` (`t < n + 1`) is `qfAC n t (ℓ + 1)`. -/
theorem hybAC_succ_at {n t : Nat} (ℓ : Nat) (ht : t < n + 1) :
    hybAC n ℓ (t + 1) t = qfAC n t (ℓ + 1) := by
  dsimp only [hybAC]
  split_ifs <;> first | rfl | omega

/-- The final hybrid of phase `ℓ` equals the initial hybrid of phase `ℓ + 1`. -/
theorem hybAC_full (n ℓ i : Nat) : hybAC n ℓ (n + 1) i = hybAC n (ℓ + 1) 0 i := by
  dsimp only [hybAC]
  split_ifs <;> first | rfl | omega

private theorem sumSize_pvRange_le (n ℓ t : Nat) :
    AC02Formula.size.sumSize ((List.range t).map (pvAC n · ℓ)) ≤ t := by
  have h := sumSize_le_length_mul_loc ((List.range t).map (pvAC n · ℓ)) 1
    (fun f hf => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf; rw [pvAC_size])
  rw [List.length_map, List.length_range, Nat.mul_one] at h
  exact h

/-- Falsify any leaf of the initial hybrid `hybAC n 0 0 i` in `1` step (`orL []` or `constFalseL`). -/
theorem hybAC_zero_falsify {n d W : Nat} {cnf : CNF ((n + 1) * n)}
    {avail : List (AC0Sequent ((n + 1) * n))} (hd : 1 ≤ d) (hW : 2 ≤ W) (i : Nat) :
    AC0Derives cnf d avail W ⟨[hybAC n 0 0 i], []⟩ 1 := by
  dsimp only [hybAC]
  split_ifs with hi hlt
  · exfalso; omega
  · dsimp only [qfAC]
    rw [List.range_zero, List.map_nil]
    exact AC0Derives.orL_of_avail [] [] [] (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h)
      (by simp [AC0Sequent.depth, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega)
      (by simp [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  · exact AC0Derives.constFalseL
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)

/-- Derive monotonicity `qfAC n i ℓ ⇒ qfAC n i (ℓ + 1)` in depth `1`, width `2 * ℓ + 6`, and
`≤ 2 * ℓ + 1` steps. -/
theorem qfAC_mono_derives {n d W : Nat} (cnf : CNF ((n + 1) * n))
    (avail : List (AC0Sequent ((n + 1) * n))) (i ℓ : Nat)
    (hd : 1 ≤ d) (hW : 2 * ℓ + 6 ≤ W) :
    AC0Derives cnf d avail W ⟨[qfAC n i ℓ], [qfAC n i (ℓ + 1)]⟩ (2 * ℓ + 1) := by
  let ls := (List.range ℓ).map (pvAC n i ·)
  let ls' := (List.range (ℓ + 1)).map (pvAC n i ·)
  have hnx' : ∀ g ∈ ls', g.hasNoXor = true := fun g hg => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg; exact pvAC_hasNoXor n i j
  have hprems : AC0DerivesL cnf d avail W
      (ls.map fun f => (⟨[f], [qfAC n i (ℓ + 1)]⟩ : AC0Sequent ((n + 1) * n))) (2 * ℓ) := by
    have hm := AC0DerivesL.map (List.range ℓ)
      (fun k => (⟨[pvAC n i k], [qfAC n i (ℓ + 1)]⟩ : AC0Sequent ((n + 1) * n))) 2
      fun k hk => by
        have hklt : k < ℓ := List.mem_range.mp hk
        have hk' : k < ls'.length := by simp [ls']; omega
        have hget : ls'.getD k (.const false) = pvAC n i k := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
          simp [ls']
        have hax : AC0Derives cnf d avail W ⟨[pvAC n i k], [pvAC n i k]⟩ 1 :=
          AC0Derives.ax (pvAC n i k) (pvAC_hasNoXor n i k)
            (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, pvAC_depth])
            (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
                rw [pvAC_size]; omega)
        have hor : AC0Derives cnf d (⟨[pvAC n i k], [pvAC n i k]⟩ :: avail) W
            ⟨[pvAC n i k], [qfAC n i (ℓ + 1)]⟩ 1 :=
          AC0Derives.orR_of_avail k ls' [pvAC n i k] [] hk' hnx'
            (by rw [hget]; exact List.mem_cons_self)
            (by change (⟨[pvAC n i k], [qfAC n i (ℓ + 1)]⟩ : AC0Sequent ((n + 1) * n)).depth ≤ d
                simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, pvAC_depth, qfAC_depth]; omega)
            (by change (⟨[pvAC n i k], [qfAC n i (ℓ + 1)]⟩ : AC0Sequent ((n + 1) * n)).size ≤ W
                dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
                rw [pvAC_size, qfAC_size]; omega)
        exact AC0DerivesL.chain hax hor
    simpa only [ls, List.map_map, Function.comp_def, List.length_range, Nat.mul_comm] using hm
  have horL : AC0Derives cnf d
      ((ls.map fun f => ⟨[f], [qfAC n i (ℓ + 1)]⟩) ++ avail) W
      ⟨[qfAC n i ℓ], [qfAC n i (ℓ + 1)]⟩ 1 :=
    AC0Derives.orL_of_avail ls [] [qfAC n i (ℓ + 1)] (fun _ h => by cases h)
      (fun ψ hψ => by obtain rfl := List.mem_singleton.mp hψ; exact qfAC_hasNoXor n i (ℓ + 1))
      (fun f hf => List.mem_append_left _ (List.mem_map_of_mem hf))
      (by change (⟨[qfAC n i ℓ], [qfAC n i (ℓ + 1)]⟩ : AC0Sequent ((n + 1) * n)).depth ≤ d
          simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, qfAC_depth]; omega)
      (by change (⟨[qfAC n i ℓ], [qfAC n i (ℓ + 1)]⟩ : AC0Sequent ((n + 1) * n)).size ≤ W
          dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          rw [qfAC_size, qfAC_size]; omega)
  exact AC0DerivesL.chain hprems horL

/-- Derive single-hole increment `qfAC n i (ℓ + 1) ⇒ qfAC n i ℓ, pvAC n i ℓ` in depth `1`,
width `2 * ℓ + 6`, and `≤ 3 * ℓ + 4` steps. -/
theorem qfAC_inc_derives {n d W : Nat} (cnf : CNF ((n + 1) * n))
    (avail : List (AC0Sequent ((n + 1) * n))) (i ℓ : Nat)
    (hd : 1 ≤ d) (hW : 2 * ℓ + 6 ≤ W) :
    AC0Derives cnf d avail W ⟨[qfAC n i (ℓ + 1)], [qfAC n i ℓ, pvAC n i ℓ]⟩ (3 * ℓ + 4) := by
  let ls := (List.range ℓ).map (pvAC n i ·)
  let ls' := (List.range (ℓ + 1)).map (pvAC n i ·)
  have hnx : ∀ g ∈ ls, g.hasNoXor = true := fun g hg => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg; exact pvAC_hasNoXor n i j
  have hprems : AC0DerivesL cnf d avail W
      (ls'.map fun f => (⟨[f], [qfAC n i ℓ, pvAC n i ℓ]⟩ : AC0Sequent ((n + 1) * n)))
      (3 * (ℓ + 1)) := by
    have hm := AC0DerivesL.map (List.range (ℓ + 1))
      (fun k => (⟨[pvAC n i k], [qfAC n i ℓ, pvAC n i ℓ]⟩ : AC0Sequent ((n + 1) * n))) 3
      fun k hk => by
        have hklt : k < ℓ + 1 := List.mem_range.mp hk
        have hax : AC0Derives cnf d avail W ⟨[pvAC n i k], [pvAC n i k]⟩ 1 :=
          AC0Derives.ax (pvAC n i k) (pvAC_hasNoXor n i k)
            (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, pvAC_depth])
            (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; rw [pvAC_size]; omega)
        by_cases hkl : k < ℓ
        · have hk' : k < ls.length := by simp [ls]; exact hkl
          have hget : ls.getD k (.const false) = pvAC n i k := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
            simp [ls]
          have hor : AC0Derives cnf d (⟨[pvAC n i k], [pvAC n i k]⟩ :: avail) W
              ⟨[pvAC n i k], [qfAC n i ℓ]⟩ 1 :=
            AC0Derives.orR_of_avail k ls [pvAC n i k] [] hk' hnx
              (by rw [hget]; exact List.mem_cons_self)
              (by change (⟨[pvAC n i k], [qfAC n i ℓ]⟩ : AC0Sequent ((n + 1) * n)).depth ≤ d
                  simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, pvAC_depth, qfAC_depth]; omega)
              (by change (⟨[pvAC n i k], [qfAC n i ℓ]⟩ : AC0Sequent ((n + 1) * n)).size ≤ W
                  dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
                  rw [pvAC_size, qfAC_size]; omega)
          have hst : AC0Derives cnf d (⟨[pvAC n i k], [qfAC n i ℓ]⟩ :: avail) W
              ⟨[pvAC n i k], [qfAC n i ℓ, pvAC n i ℓ]⟩ 1 :=
            AC0Derives.struct_of_avail _ List.mem_cons_self [pvAC n i k] [qfAC n i ℓ, pvAC n i ℓ]
              (fun x hx => hx) (fun y hy => by
                obtain rfl := List.mem_singleton.mp hy; exact List.mem_cons_self)
              (fun φ hφ => by obtain rfl := List.mem_singleton.mp hφ; exact pvAC_hasNoXor n i k)
              (fun ψ hψ => by
                rcases List.mem_cons.mp hψ with rfl | hr
                · exact qfAC_hasNoXor n i ℓ
                · obtain rfl := List.mem_singleton.mp hr; exact pvAC_hasNoXor n i ℓ)
              (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, pvAC_depth, qfAC_depth]; omega)
              (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
                  rw [pvAC_size, pvAC_size, qfAC_size]; omega)
          exact AC0DerivesL.chain (AC0DerivesL.chain hax hor) hst
        · have hkeq : k = ℓ := by omega
          subst hkeq
          have hst : AC0Derives cnf d (⟨[pvAC n i k], [pvAC n i k]⟩ :: avail) W
              ⟨[pvAC n i k], [qfAC n i k, pvAC n i k]⟩ 1 :=
            AC0Derives.struct_of_avail _ List.mem_cons_self [pvAC n i k] [qfAC n i k, pvAC n i k]
              (fun x hx => hx) (fun y hy => by
                obtain rfl := List.mem_singleton.mp hy
                exact List.mem_cons_of_mem _ List.mem_cons_self)
              (fun φ hφ => by obtain rfl := List.mem_singleton.mp hφ; exact pvAC_hasNoXor n i k)
              (fun ψ hψ => by
                rcases List.mem_cons.mp hψ with rfl | hr
                · exact qfAC_hasNoXor n i k
                · obtain rfl := List.mem_singleton.mp hr; exact pvAC_hasNoXor n i k)
              (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, pvAC_depth, qfAC_depth]; omega)
              (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
                  rw [pvAC_size, qfAC_size]; omega)
          exact (AC0DerivesL.chain hax hst).steps_le (by omega)
    have hsim : AC0DerivesL cnf d avail W
        (ls'.map fun f => (⟨[f], [qfAC n i ℓ, pvAC n i ℓ]⟩ : AC0Sequent ((n + 1) * n)))
        (3 * (ℓ + 1)) := by
      simpa only [ls', List.map_map, Function.comp_def, List.length_range, Nat.mul_comm] using hm
    exact hsim
  have horL : AC0Derives cnf d
      ((ls'.map fun f => ⟨[f], [qfAC n i ℓ, pvAC n i ℓ]⟩) ++ avail) W
      ⟨[qfAC n i (ℓ + 1)], [qfAC n i ℓ, pvAC n i ℓ]⟩ 1 :=
    AC0Derives.orL_of_avail ls' [] [qfAC n i ℓ, pvAC n i ℓ] (fun _ h => by cases h)
      (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hr
        · exact qfAC_hasNoXor n i ℓ
        · obtain rfl := List.mem_singleton.mp hr; exact pvAC_hasNoXor n i ℓ)
      (fun f hf => List.mem_append_left _ (List.mem_map_of_mem hf))
      (by change (⟨[qfAC n i (ℓ + 1)], [qfAC n i ℓ, pvAC n i ℓ]⟩ :
            AC0Sequent ((n + 1) * n)).depth ≤ d
          simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, pvAC_depth, qfAC_depth]; omega)
      (by change (⟨[qfAC n i (ℓ + 1)], [qfAC n i ℓ, pvAC n i ℓ]⟩ :
            AC0Sequent ((n + 1) * n)).size ≤ W
          dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          rw [qfAC_size, qfAC_size, pvAC_size]; omega)
  exact (AC0DerivesL.chain hprems horL).steps_le (by omega)

/-- Exact syntactic identity `clauseToAC02 (phpTotalityClause n ⟨i, hi⟩) = qfAC n i n`. -/
theorem clauseToAC02_phpTotality_eq {n i : Nat} (hi : i < n + 1) :
    clauseToAC02 (phpTotalityClause n ⟨i, hi⟩) = qfAC n i n := by
  dsimp only [clauseToAC02, phpTotalityClause, qfAC]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    have hkn : k < n := by simpa using hk2
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    dsimp only [litToAC02]
    rw [pvAC_eq hi hkn]
    rfl

/-- Derive `⇒ qfAC n i n` from the pigeon totality clause of `phpCNF n` in `1` step. -/
theorem qfAC_totality_derives {n d W : Nat} (avail : List (AC0Sequent ((n + 1) * n)))
    {i : Nat} (hi : i < n + 1) (hd : 1 ≤ d) (hW : n + 2 ≤ W) :
    AC0Derives (phpCNF n) d avail W ⟨[], [qfAC n i n]⟩ 1 := by
  rw [← clauseToAC02_phpTotality_eq hi]
  exact AC0Derives.hyp (phpTotalityClause n ⟨i, hi⟩) (phpTotalityClause_mem_phpCNF n ⟨i, hi⟩)
    (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
        rw [clauseToAC02_depth]; omega)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
        rw [clauseToAC02_phpTotality_eq hi, qfAC_size]; omega)

/-- Derive the hole injectivity conflict `pvAC n t₁ ℓ, pvAC n t₂ ℓ ⇒` (`t₁ < t₂ < n + 1`, `ℓ < n`)
from `phpCNF n` in `10` steps (and width `12`). -/
theorem php_inj_pair_derives {n d W : Nat} (avail : List (AC0Sequent ((n + 1) * n)))
    {t₁ t₂ ℓ : Nat} (hlt : t₁ < t₂) (ht2 : t₂ < n + 1) (hℓ : ℓ < n)
    (hd : 1 ≤ d) (hW : 12 ≤ W) :
    AC0Derives (phpCNF n) d avail W ⟨[pvAC n t₁ ℓ, pvAC n t₂ ℓ], []⟩ 10 := by
  have ht1 : t₁ < n + 1 := by omega
  let v₁ := pvAC n t₁ ℓ
  let v₂ := pvAC n t₂ ℓ
  let c := phpInjectivityClause n ⟨t₁, ht1⟩ ⟨t₂, ht2⟩ ⟨ℓ, hℓ⟩
  have hceq : clauseToAC02 c = .orList [.neg v₁, .neg v₂] := by
    dsimp only [c, phpInjectivityClause, clauseToAC02, litToAC02, v₁, v₂]
    rw [pvAC_eq ht1 hℓ, pvAC_eq ht2 hℓ]
    rfl
  have hnv1 : v₁.hasNoXor = true := pvAC_hasNoXor n t₁ ℓ
  have hnv2 : v₂.hasNoXor = true := pvAC_hasNoXor n t₂ ℓ
  have hdv1 : v₁.depth = 0 := pvAC_depth n t₁ ℓ
  have hdv2 : v₂.depth = 0 := pvAC_depth n t₂ ℓ
  have hsv1 : v₁.size = 1 := pvAC_size n t₁ ℓ
  have hsv2 : v₂.size = 1 := pvAC_size n t₂ ℓ
  have hhyp : AC0Derives (phpCNF n) d avail W ⟨[], [.orList [.neg v₁, .neg v₂]]⟩ 1 := by
    rw [← hceq]
    exact AC0Derives.hyp c (phpInjectivityClause_mem_phpCNF hlt ⟨ℓ, hℓ⟩)
      (by rw [hceq]; simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth,
        hdv1, hdv2]; omega)
      (by rw [hceq]; dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
          omega)
  have hwk : AC0Derives (phpCNF n) d (⟨[], [.orList [.neg v₁, .neg v₂]]⟩ :: avail) W
      ⟨[v₁, v₂], [.orList [.neg v₁, .neg v₂]]⟩ 1 :=
    AC0Derives.struct_of_avail _ List.mem_cons_self [v₁, v₂] [.orList [.neg v₁, .neg v₂]]
      (fun _ h => by cases h) (fun ψ hψ => hψ)
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · exact hnv1
        · obtain rfl := List.mem_singleton.mp hr; exact hnv2)
      (fun ψ hψ => by
        obtain rfl := List.mem_singleton.mp hψ
        dsimp only [AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor]
        rw [hnv1, hnv2]; rfl)
      (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth,
        hdv1, hdv2]; omega)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  let av0 := ⟨[v₁, v₂], [.orList [.neg v₁, .neg v₂]]⟩ :: avail
  have hax1 : AC0Derives (phpCNF n) d av0 W ⟨[v₁], [v₁]⟩ 1 :=
    AC0Derives.ax v₁ hnv1 (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, hdv1])
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have hnl1 : AC0Derives (phpCNF n) d (⟨[v₁], [v₁]⟩ :: av0) W ⟨[.neg v₁, v₁], []⟩ 1 :=
    AC0Derives.negL_of_avail v₁ [v₁] [] List.mem_cons_self
      (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth, hdv1])
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  have hst1 : AC0Derives (phpCNF n) d (⟨[.neg v₁, v₁], []⟩ :: av0) W ⟨[.neg v₁, v₁, v₂], []⟩ 1 :=
    AC0Derives.struct_of_avail _ List.mem_cons_self [.neg v₁, v₁, v₂] []
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact List.mem_cons_self
        · obtain rfl := List.mem_singleton.mp hx1; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ h => by cases h)
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · exact hnv1
        · rcases List.mem_cons.mp hr with rfl | hr2
          · exact hnv1
          · obtain rfl := List.mem_singleton.mp hr2; exact hnv2)
      (fun _ h => by cases h)
      (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth, hdv1, hdv2])
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  have hb1 : AC0Derives (phpCNF n) d av0 W ⟨[.neg v₁, v₁, v₂], []⟩ 3 :=
    AC0DerivesL.chain (AC0DerivesL.chain hax1 hnl1) hst1
  let av1 := ⟨[.neg v₁, v₁, v₂], []⟩ :: av0
  have hax2 : AC0Derives (phpCNF n) d av1 W ⟨[v₂], [v₂]⟩ 1 :=
    AC0Derives.ax v₂ hnv2 (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, hdv2])
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have hnl2 : AC0Derives (phpCNF n) d (⟨[v₂], [v₂]⟩ :: av1) W ⟨[.neg v₂, v₂], []⟩ 1 :=
    AC0Derives.negL_of_avail v₂ [v₂] [] List.mem_cons_self
      (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth, hdv2])
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  have hst2 : AC0Derives (phpCNF n) d (⟨[.neg v₂, v₂], []⟩ :: av1) W ⟨[.neg v₂, v₁, v₂], []⟩ 1 :=
    AC0Derives.struct_of_avail _ List.mem_cons_self [.neg v₂, v₁, v₂] []
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact List.mem_cons_self
        · obtain rfl := List.mem_singleton.mp hx1
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun _ h => by cases h)
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · exact hnv2
        · rcases List.mem_cons.mp hr with rfl | hr2
          · exact hnv1
          · obtain rfl := List.mem_singleton.mp hr2; exact hnv2)
      (fun _ h => by cases h)
      (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth, hdv1, hdv2])
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  have hb2 : AC0Derives (phpCNF n) d av1 W ⟨[.neg v₂, v₁, v₂], []⟩ 3 :=
    AC0DerivesL.chain (AC0DerivesL.chain hax2 hnl2) hst2
  let av2 := ⟨[.neg v₂, v₁, v₂], []⟩ :: av1
  have horL : AC0Derives (phpCNF n) d av2 W ⟨[.orList [.neg v₁, .neg v₂], v₁, v₂], []⟩ 1 :=
    AC0Derives.orL_of_avail [.neg v₁, .neg v₂] [v₁, v₂] []
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | hr
        · exact hnv1
        · obtain rfl := List.mem_singleton.mp hr; exact hnv2)
      (fun _ h => by cases h)
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hr
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain rfl := List.mem_singleton.mp hr; exact List.mem_cons_self)
      (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth, hdv1, hdv2]; omega)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  have hcut : AC0Derives (phpCNF n) d (⟨[.orList [.neg v₁, .neg v₂], v₁, v₂], []⟩ :: av2) W
      ⟨[v₁, v₂], []⟩ 1 :=
    AC0Derives.cut_of_avail (.orList [.neg v₁, .neg v₂]) [v₁, v₂] []
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
      List.mem_cons_self
      (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, hdv1, hdv2])
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  exact (AC0DerivesL.chain (AC0DerivesL.chain hhyp hwk)
    (AC0DerivesL.chain_keep hb1 (AC0DerivesL.chain_keep hb2
      (AC0DerivesL.chain horL hcut)))).subset (fun _ h => by
        obtain rfl := List.mem_singleton.mp h
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-! ## Section 2: Hybrid Counting Sweep & Subexponential Depth-`(2 * K + 1)` `PHP` Refutation -/

/-- Hybrid phase invariant sequent: `baryCount B (hybAC n ℓ t) K 0 c ⇒` (or with active-column
pigeons `p_{0, ℓ}, …, p_{t - 1, ℓ}` on the right when `c = ℓ + 1`). -/
def hybInvSeq (B n K ℓ t c : Nat) : AC0Sequent ((n + 1) * n) :=
  ⟨[baryCount B (hybAC n ℓ t) K 0 c], if c = ℓ + 1 then (List.range t).map (pvAC n · ℓ) else []⟩

/-- Complete phase list of `hybInvSeq` sequents for `ℓ + 1 ≤ c ≤ B ^ K`. -/
def hybPhaseList (B n K ℓ t : Nat) : List (AC0Sequent ((n + 1) * n)) :=
  ((List.range (B ^ K + 1)).filter fun c => decide (ℓ + 1 ≤ c)).map (hybInvSeq B n K ℓ t)

/-- Step-count budget for advancing one pigeon `t → t + 1` in `hybPhaseList`. -/
def phpTransSteps (B K : Nat) : Nat :=
  totSteps B K + incSteps B K + 17 * B ^ K + (B ^ K + 1) * (8 * (B ^ K + 1) ^ 2)

private theorem seqDepth_le_parts_loc {n d : Nat} {Γ Δ : List (AC02Formula n)}
    (hL : ∀ φ ∈ Γ, φ.depth ≤ d) (hR : ∀ ψ ∈ Δ, ψ.depth ≤ d) :
    (⟨Γ, Δ⟩ : AC0Sequent n).depth ≤ d := by
  dsimp only [AC0Sequent.depth]
  exact Nat.max_le.mpr ⟨(maxDepth_le_iff_loc Γ d).mpr hL, (maxDepth_le_iff_loc Δ d).mpr hR⟩

private theorem hybAC_size_le_succ {n ℓ : Nat} (hℓ : ℓ < n) (t i : Nat) :
    (hybAC n ℓ t i).size ≤ n + 1 := by
  dsimp only [hybAC]
  split_ifs
  · rw [qfAC_size]; omega
  · rw [qfAC_size]; omega
  · dsimp only [AC02Formula.size]; omega

private theorem mem_baryIncSeqs_loc {n : Nat} {B h off c₁ c₂ : Nat}
    {leaves₁ leaves₂ : Nat → AC02Formula n} {P : AC02Formula n}
    (h1 : c₁ ≤ B ^ h) (h2 : c₂ ≤ B ^ h) (hne : c₁ ≠ c₂) :
    (⟨[baryCount B leaves₁ h off c₁, baryCount B leaves₂ h off c₂],
      if c₂ = c₁ + 1 then [P] else []⟩ : AC0Sequent n) ∈
      baryIncSeqs B leaves₁ leaves₂ P h off := by
  dsimp only [baryIncSeqs]
  refine List.mem_flatMap.mpr ⟨c₁, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨c₂, ?_, rfl⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hne⟩

private theorem hybPhase_step {B n K ℓ t : Nat}
    (hB : 2 ≤ B) (hK : 1 ≤ K) (hBK : n + 1 ≤ B ^ K) (hℓ : ℓ < n) (ht : t < n + 1)
    (avail : List (AC0Sequent ((n + 1) * n)))
    (hprev : ∀ S ∈ hybPhaseList B n K ℓ t, S ∈ avail) :
    AC0DerivesL (phpCNF n) (2 * K + 1) avail (baryW B (n + 1) K)
      (hybPhaseList B n K ℓ (t + 1)) (phpTransSteps B K) := by
  let d := 2 * K + 1
  let s₀ := n + 1
  let S := barySizeBound B s₀ K
  let W := baryW B s₀ K
  have hWexp : W = 2 * (B ^ K * S) + B * S + 8 * S + 2 * B ^ K + 16 := by
    dsimp only [W, S, baryW]; rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  have hS_ge : n + 2 ≤ S := by
    have := barySizeBound_mono B s₀ (by omega) (Nat.zero_le K)
    dsimp only [barySizeBound, s₀] at this ⊢; omega
  have hS_pos : 1 ≤ S := by omega
  have hl1_nx : ∀ i, (hybAC n ℓ t i).hasNoXor = true := hybAC_hasNoXor n ℓ t
  have hl2_nx : ∀ i, (hybAC n ℓ (t + 1) i).hasNoXor = true := hybAC_hasNoXor n ℓ (t + 1)
  have hl1_d : ∀ i, (hybAC n ℓ t i).depth ≤ 1 := hybAC_depth_le n ℓ t
  have hl2_d : ∀ i, (hybAC n ℓ (t + 1) i).depth ≤ 1 := hybAC_depth_le n ℓ (t + 1)
  have hl1_s : ∀ i, (hybAC n ℓ t i).size ≤ s₀ := fun i => hybAC_size_le_succ hℓ t i
  have hl2_s : ∀ i, (hybAC n ℓ (t + 1) i).size ≤ s₀ := fun i => hybAC_size_le_succ hℓ (t + 1) i
  have hTot : AC0Derives (phpCNF n) d avail W (baryTotSeq B (hybAC n ℓ t) K 0) (totSteps B K) :=
    baryCount_totality (phpCNF n) B s₀ K hB (by omega) (hybAC n ℓ t) hl1_nx hl1_d hl1_s
      K 0 (Nat.le_refl K) avail
  have hMono : AC0Derives (phpCNF n) d (baryTotSeq B (hybAC n ℓ t) K 0 :: avail) W
      ⟨[hybAC n ℓ t t], [hybAC n ℓ (t + 1) t]⟩ (2 * B ^ K) := by
    rw [hybAC_at ℓ ht, hybAC_succ_at ℓ ht]
    exact (qfAC_mono_derives (phpCNF n) _ t ℓ (by omega) (by omega)).steps_le (by omega)
  have hIncAx : AC0Derives (phpCNF n) d
      (⟨[hybAC n ℓ t t], [hybAC n ℓ (t + 1) t]⟩ :: baryTotSeq B (hybAC n ℓ t) K 0 :: avail) W
      ⟨[hybAC n ℓ (t + 1) t], [hybAC n ℓ t t, pvAC n t ℓ]⟩ (3 * B ^ K + 4) := by
    rw [hybAC_at ℓ ht, hybAC_succ_at ℓ ht]
    exact (qfAC_inc_derives (phpCNF n) _ t ℓ (by omega) (by omega)).steps_le (by omega)
  let avInc :=
    [baryTotSeq B (hybAC n ℓ t) K 0,
     ⟨[hybAC n ℓ t t], [hybAC n ℓ (t + 1) t]⟩,
     ⟨[hybAC n ℓ (t + 1) t], [hybAC n ℓ t t, pvAC n t ℓ]⟩] ++ avail
  have hInc : AC0DerivesL (phpCNF n) d avInc W
      (baryIncSeqs B (hybAC n ℓ t) (hybAC n ℓ (t + 1)) (pvAC n t ℓ) K 0) (incSteps B K) :=
    baryCount_inc_single_leaf (phpCNF n) B s₀ K hB (by omega) (hybAC n ℓ t) (hybAC n ℓ (t + 1))
      (pvAC n t ℓ) t hl1_nx hl2_nx hl1_d hl2_d hl1_s hl2_s (pvAC_hasNoXor n t ℓ)
      (by rw [pvAC_depth]; exact Nat.zero_le 1) (by rw [pvAC_size]; exact Nat.le_succ 1)
      (fun i hi => hybAC_succ_agree n ℓ t i hi) K 0 (Nat.le_refl K) (Nat.zero_le t)
      (by rw [Nat.zero_add]; omega) avInc (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let injList : List (AC0Sequent ((n + 1) * n)) :=
    (List.range t).map fun t' => ⟨[pvAC n t' ℓ, pvAC n t ℓ], []⟩
  have hInj : AC0DerivesL (phpCNF n) d
      (baryIncSeqs B (hybAC n ℓ t) (hybAC n ℓ (t + 1)) (pvAC n t ℓ) K 0 ++ avInc) W
      injList (10 * B ^ K) := by
    let injAv := baryIncSeqs B (hybAC n ℓ t) (hybAC n ℓ (t + 1)) (pvAC n t ℓ) K 0 ++ avInc
    have hm : AC0DerivesL (phpCNF n) d injAv W
        ((List.range t).map fun t' => ⟨[pvAC n t' ℓ, pvAC n t ℓ], []⟩)
        ((List.range t).length * 10) :=
      AC0DerivesL.map (List.range t)
        (fun t' => (⟨[pvAC n t' ℓ, pvAC n t ℓ], []⟩ : AC0Sequent ((n + 1) * n))) 10
        fun t' ht' => by
          have ht'lt : t' < t := List.mem_range.mp ht'
          exact php_inj_pair_derives (d := d) (W := W) injAv ht'lt ht hℓ (by omega) (by omega)
    rw [List.length_range] at hm
    exact hm.steps_le (by have := Nat.mul_le_mul_left 10 (by omega : t ≤ B ^ K); omega)
  let prepSeqs : List (AC0Sequent ((n + 1) * n)) :=
    [baryTotSeq B (hybAC n ℓ t) K 0,
     ⟨[hybAC n ℓ t t], [hybAC n ℓ (t + 1) t]⟩,
     ⟨[hybAC n ℓ (t + 1) t], [hybAC n ℓ t t, pvAC n t ℓ]⟩] ++
      (baryIncSeqs B (hybAC n ℓ t) (hybAC n ℓ (t + 1)) (pvAC n t ℓ) K 0 ++ injList)
  have hPrep : AC0DerivesL (phpCNF n) d avail W prepSeqs
      (totSteps B K + incSteps B K + 17 * B ^ K) := by
    have hc1 := AC0DerivesL.chain_keep hTot (AC0DerivesL.chain_keep hMono hIncAx)
    have hc2 := AC0DerivesL.chain_keep hc1 (AC0DerivesL.chain_keep hInc hInj)
    have h2 : 2 ≤ B ^ K := by
      have hBle : B ≤ B ^ K := by
        have := Nat.pow_le_pow_right (show 0 < B by omega) hK
        simpa only [Nat.pow_one] using this
      omega
    exact hc2.steps_le (by omega)
  let childAv := prepSeqs ++ avail
  have hbody : AC0DerivesL (phpCNF n) d childAv W (hybPhaseList B n K ℓ (t + 1))
      ((B ^ K + 1) * (8 * (B ^ K + 1) ^ 2)) := by
    dsimp only [hybPhaseList]
    have hm : AC0DerivesL (phpCNF n) d childAv W
        (((List.range (B ^ K + 1)).filter fun c => decide (ℓ + 1 ≤ c)).map
          (hybInvSeq B n K ℓ (t + 1)))
        (((List.range (B ^ K + 1)).filter fun c => decide (ℓ + 1 ≤ c)).length *
          (8 * (B ^ K + 1) ^ 2)) :=
      AC0DerivesL.map ((List.range (B ^ K + 1)).filter fun c => decide (ℓ + 1 ≤ c))
        (hybInvSeq B n K ℓ (t + 1)) (8 * (B ^ K + 1) ^ 2) fun c' hc' => by
        obtain ⟨hc'r, hc'ge⟩ := List.mem_filter.mp hc'
        have hc'lt : c' < B ^ K + 1 := List.mem_range.mp hc'r
        have hc'ge' : ℓ + 1 ≤ c' := of_decide_eq_true hc'ge
        let Δ : List (AC02Formula ((n + 1) * n)) :=
          if c' = ℓ + 1 then (List.range (t + 1)).map (pvAC n · ℓ) else []
        have hΔ_nx : ∀ ψ ∈ Δ, ψ.hasNoXor = true := fun ψ hψ => by
          dsimp only [Δ] at hψ; split_ifs at hψ
          · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hψ; exact pvAC_hasNoXor n x ℓ
          · cases hψ
        have hΔ_d : ∀ ψ ∈ Δ, ψ.depth ≤ d := fun ψ hψ => by
          dsimp only [Δ] at hψ; split_ifs at hψ
          · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hψ; rw [pvAC_depth]; exact Nat.zero_le d
          · cases hψ
        have hΔ_s : AC02Formula.size.sumSize Δ ≤ s₀ := by
          dsimp only [Δ]; split_ifs
          · exact Nat.le_trans (sumSize_pvRange_le n ℓ (t + 1)) (by dsimp only [s₀]; omega)
          · exact Nat.zero_le s₀
        let c2 := baryCount B (hybAC n ℓ (t + 1)) K 0 c'
        have hc2_nx : c2.hasNoXor = true := baryCount_hasNoXor B _ hl2_nx K 0 c'
        have hc2_d : c2.depth ≤ d := by
          have := baryCount_depth_le B _ hl2_d K 0 c'; dsimp only [c2, d]; omega
        have hc2_s : c2.size ≤ S := baryCount_size_le B s₀ _ hl2_s K 0 c'
        let totFs := baryTotList B (hybAC n ℓ t) K 0
        have htot_mem : (⟨[], totFs⟩ : AC0Sequent ((n + 1) * n)) ∈ childAv :=
          List.mem_append_left _ List.mem_cons_self
        have htot_nx : ∀ f ∈ totFs, f.hasNoXor = true := fun f hf => by
          obtain ⟨c₁, _, rfl⟩ := List.mem_map.mp hf; exact baryCount_hasNoXor B _ hl1_nx K 0 c₁
        have htot_d : ∀ f ∈ totFs, f.depth ≤ d := fun f hf => by
          obtain ⟨c₁, _, rfl⟩ := List.mem_map.mp hf
          have := baryCount_depth_le B _ hl1_d K 0 c₁; dsimp only [d]; omega
        have htot_s : ∀ f ∈ totFs, f.size ≤ S := fun f hf => by
          obtain ⟨c₁, _, rfl⟩ := List.mem_map.mp hf
          exact baryCount_size_le B s₀ _ hl1_s K 0 c₁
        have htot_wk : AC0Derives (phpCNF n) d childAv W ⟨[c2], totFs ++ Δ⟩ 1 :=
          AC0Derives.struct_of_avail _ htot_mem [c2] (totFs ++ Δ)
            (fun _ h => by cases h) (fun ψ hψ => List.mem_append_left _ hψ)
            (fun φ hφ => by obtain rfl := List.mem_singleton.mp hφ; exact hc2_nx)
            (fun ψ hψ => (List.mem_append.mp hψ).elim (htot_nx ψ) (hΔ_nx ψ))
            (seqDepth_le_parts_loc (fun φ hφ => by obtain rfl := List.mem_singleton.mp hφ; exact hc2_d)
              (fun ψ hψ => (List.mem_append.mp hψ).elim (htot_d ψ) (hΔ_d ψ)))
            (by
              have hts := sumSize_le_length_mul_loc totFs S htot_s
              have htl : totFs.length = B ^ K + 1 := by simp [totFs, baryTotList]
              rw [htl, Nat.add_mul (B ^ K) 1, Nat.one_mul] at hts
              dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
              rw [sumSize_append_loc]
              omega)
        have hbrs : AC0DerivesL (phpCNF n) d childAv W
            (totFs.map fun f => (⟨[f, c2], Δ⟩ : AC0Sequent ((n + 1) * n)))
            ((B ^ K + 1) * (5 * B ^ K + 4)) := by
          have hm2 : AC0DerivesL (phpCNF n) d childAv W
              ((List.range (B ^ K + 1)).map
                fun c₁ => (⟨[baryCount B (hybAC n ℓ t) K 0 c₁, c2], Δ⟩ : AC0Sequent ((n + 1) * n)))
              ((List.range (B ^ K + 1)).length * (5 * B ^ K + 4)) :=
            AC0DerivesL.map (List.range (B ^ K + 1))
              (fun c₁ => (⟨[baryCount B (hybAC n ℓ t) K 0 c₁, c2], Δ⟩ : AC0Sequent ((n + 1) * n)))
              (5 * B ^ K + 4) fun c₁ hc₁ => by
              have hc1lt : c₁ < B ^ K + 1 := List.mem_range.mp hc₁
              let c1 := baryCount B (hybAC n ℓ t) K 0 c₁
              have hc1_nx : c1.hasNoXor = true := baryCount_hasNoXor B _ hl1_nx K 0 c₁
              have hc1_d : c1.depth ≤ d := by
                have := baryCount_depth_le B _ hl1_d K 0 c₁; dsimp only [c1, d]; omega
              have hc1_s : c1.size ≤ S := baryCount_size_le B s₀ _ hl1_s K 0 c₁
              have hc_mem_prev : ∀ c (hc : ℓ + 1 ≤ c) (hclt : c ≤ B ^ K),
                  hybInvSeq B n K ℓ t c ∈ childAv := fun c hc hclt => by
                refine List.mem_append_right _ (hprev _ ?_)
                dsimp only [hybPhaseList]
                exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
                  decide_eq_true hc⟩, rfl⟩
              have hc_mem_inc : c₁ ≠ c' →
                  (⟨[c1, c2], if c' = c₁ + 1 then [pvAC n t ℓ] else []⟩ : AC0Sequent _) ∈
                    childAv := fun hne =>
                List.mem_append_left avail
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_append_left injList
                      (mem_baryIncSeqs_loc (B := B) (h := K) (off := 0)
                        (leaves₁ := hybAC n ℓ t) (leaves₂ := hybAC n ℓ (t + 1)) (P := pvAC n t ℓ)
                        (Nat.lt_succ_iff.mp hc1lt) (Nat.lt_succ_iff.mp hc'lt) hne)))))
              by_cases h12 : ℓ + 2 ≤ c₁
              · have hav := hc_mem_prev c₁ (by omega) (by omega)
                dsimp only [hybInvSeq] at hav
                rw [ite_eq_right_iff.mpr (fun heq => by omega)] at hav
                refine (AC0Derives.struct_of_avail _ hav [c1, c2] Δ
                  (fun φ hφ => by obtain rfl := List.mem_singleton.mp hφ; exact List.mem_cons_self)
                  (fun _ h => by cases h)
                  (fun φ hφ => by
                    rcases List.mem_cons.mp hφ with rfl | hr
                    · exact hc1_nx
                    · obtain rfl := List.mem_singleton.mp hr; exact hc2_nx)
                  hΔ_nx
                  (seqDepth_le_parts_loc (fun φ hφ => by
                    rcases List.mem_cons.mp hφ with rfl | hr
                    · exact hc1_d
                    · obtain rfl := List.mem_singleton.mp hr; exact hc2_d) hΔ_d)
                  (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)).steps_le
                  (by omega)
              · by_cases h1eq : c₁ = ℓ + 1
                · by_cases hce : c' = ℓ + 1
                  · have hav := hc_mem_prev c₁ (by omega) (by omega)
                    dsimp only [hybInvSeq] at hav
                    rw [ite_eq_left_iff.mpr (fun _ => by omega)] at hav
                    have hΔeq : Δ = (List.range (t + 1)).map (pvAC n · ℓ) := by
                      dsimp only [Δ]; exact ite_eq_left_iff.mpr (fun hn => absurd hce hn)
                    refine (AC0Derives.struct_of_avail _ hav [c1, c2] Δ
                      (fun φ hφ => by obtain rfl := List.mem_singleton.mp hφ; exact List.mem_cons_self)
                      (fun ψ hψ => by
                        rw [hΔeq]
                        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hψ
                        have hxlt := List.mem_range.mp hx
                        exact List.mem_map.mpr ⟨x, List.mem_range.mpr (by omega), rfl⟩)
                      (fun φ hφ => by
                        rcases List.mem_cons.mp hφ with rfl | hr
                        · exact hc1_nx
                        · obtain rfl := List.mem_singleton.mp hr; exact hc2_nx)
                      hΔ_nx
                      (seqDepth_le_parts_loc (fun φ hφ => by
                        rcases List.mem_cons.mp hφ with rfl | hr
                        · exact hc1_d
                        · obtain rfl := List.mem_singleton.mp hr; exact hc2_d) hΔ_d)
                      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)).steps_le
                      (by omega)
                  · by_cases hce2 : c' = ℓ + 2
                    · have hΔnil : Δ = [] := by
                        dsimp only [Δ]; exact ite_eq_right_iff.mpr (fun hc => absurd hc hce)
                      have havInv := hc_mem_prev (ℓ + 1) (Nat.le_refl _) (by omega)
                      dsimp only [hybInvSeq] at havInv
                      rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn)] at havInv
                      have havInc := hc_mem_inc (by omega)
                      rw [ite_eq_left_iff.mpr (fun hn => by omega)] at havInc
                      let P := pvAC n t ℓ
                      let ts := (List.range t).map (pvAC n · ℓ)
                      have hts_nx : ∀ f ∈ ts, f.hasNoXor = true := fun f hf => by
                        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf; exact pvAC_hasNoXor n x ℓ
                      have hts_d : ∀ f ∈ ts, f.depth ≤ d := fun f hf => by
                        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf; rw [pvAC_depth]; exact Nat.zero_le d
                      have hP_nx : P.hasNoXor = true := pvAC_hasNoXor n t ℓ
                      have hP_d : P.depth ≤ d := by dsimp only [P]; rw [pvAC_depth]; exact Nat.zero_le d
                      have hP_s : P.size = 1 := pvAC_size n t ℓ
                      have hwInv : AC0Derives (phpCNF n) d childAv W ⟨[P, c1, c2], ts⟩ 1 :=
                        AC0Derives.struct_of_avail _ havInv [P, c1, c2] ts
                          (fun φ hφ => by
                            obtain rfl := List.mem_singleton.mp hφ
                            have h1c : baryCount B (hybAC n ℓ t) K 0 (ℓ + 1) = c1 := by
                              dsimp only [c1]; rw [h1eq]
                            rw [h1c]
                            exact List.mem_cons_of_mem _ List.mem_cons_self)
                          (fun ψ hψ => hψ)
                          (fun φ hφ => by
                            rcases List.mem_cons.mp hφ with rfl | hr
                            · exact hP_nx
                            · rcases List.mem_cons.mp hr with rfl | hr2
                              · exact hc1_nx
                              · obtain rfl := List.mem_singleton.mp hr2; exact hc2_nx)
                          hts_nx
                          (seqDepth_le_parts_loc (fun φ hφ => by
                            rcases List.mem_cons.mp hφ with rfl | hr
                            · exact hP_d
                            · rcases List.mem_cons.mp hr with rfl | hr2
                              · exact hc1_d
                              · obtain rfl := List.mem_singleton.mp hr2; exact hc2_d) hts_d)
                          (by
                            have := sumSize_pvRange_le n ℓ t
                            dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, ts]; omega)
                      have hinjs : AC0DerivesL (phpCNF n) d childAv W
                          (ts.map fun f => (⟨[f, P, c1, c2], []⟩ : AC0Sequent _)) t := by
                        have hm3 : AC0DerivesL (phpCNF n) d childAv W
                            ((List.range t).map fun t' => (⟨[pvAC n t' ℓ, P, c1, c2], []⟩ : AC0Sequent _))
                            ((List.range t).length * 1) :=
                          AC0DerivesL.map (List.range t)
                            (fun t' => (⟨[pvAC n t' ℓ, P, c1, c2], []⟩ : AC0Sequent _)) 1
                            fun t' ht' => by
                              have him : (⟨[pvAC n t' ℓ, P], []⟩ : AC0Sequent _) ∈ childAv :=
                                List.mem_append_left avail
                                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                    (List.mem_append_right
                                      (baryIncSeqs B (hybAC n ℓ t) (hybAC n ℓ (t + 1)) (pvAC n t ℓ) K 0)
                                      (List.mem_map.mpr ⟨t', ht', rfl⟩)))))
                              exact AC0Derives.struct_of_avail _ him [pvAC n t' ℓ, P, c1, c2] []
                                (fun φ hφ => by
                                  rcases List.mem_cons.mp hφ with rfl | hr
                                  · exact List.mem_cons_self
                                  · obtain rfl := List.mem_singleton.mp hr
                                    exact List.mem_cons_of_mem _ List.mem_cons_self)
                                (fun _ h => by cases h)
                                (fun φ hφ => by
                                  rcases List.mem_cons.mp hφ with rfl | hr
                                  · exact pvAC_hasNoXor n t' ℓ
                                  · rcases List.mem_cons.mp hr with rfl | hr2
                                    · exact hP_nx
                                    · rcases List.mem_cons.mp hr2 with rfl | hr3
                                      · exact hc1_nx
                                      · obtain rfl := List.mem_singleton.mp hr3; exact hc2_nx)
                                (fun _ h => by cases h)
                                (seqDepth_le_parts_loc (fun φ hφ => by
                                  rcases List.mem_cons.mp hφ with rfl | hr
                                  · rw [pvAC_depth]; exact Nat.zero_le d
                                  · rcases List.mem_cons.mp hr with rfl | hr2
                                    · exact hP_d
                                    · rcases List.mem_cons.mp hr2 with rfl | hr3
                                      · exact hc1_d
                                      · obtain rfl := List.mem_singleton.mp hr3; exact hc2_d)
                                  (fun _ h => by cases h))
                                (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
                                    rw [pvAC_size n t' ℓ]; omega)
                        dsimp only [ts]
                        rw [List.map_map]
                        exact hm3.steps_le (by rw [List.length_range, Nat.mul_one])
                      have hprep3 := AC0DerivesL.chain_keep hwInv
                        (hinjs.mono (fun S hS => List.mem_cons_of_mem _ hS)
                          (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
                      have hcut3 : AC0Derives (phpCNF n) d
                          ((⟨[P, c1, c2], ts⟩ :: ts.map fun f => ⟨[f, P, c1, c2], []⟩) ++ childAv) W
                          ⟨[P, c1, c2], []⟩ (2 * ts.length) :=
                        AC0Derives.cutList_of_avail [P, c1, c2] []
                          (fun φ hφ => by
                            rcases List.mem_cons.mp hφ with rfl | hr
                            · exact hP_nx
                            · rcases List.mem_cons.mp hr with rfl | hr2
                              · exact hc1_nx
                              · obtain rfl := List.mem_singleton.mp hr2; exact hc2_nx)
                          (fun _ h => by cases h)
                          (fun φ hφ => by
                            rcases List.mem_cons.mp hφ with rfl | hr
                            · exact hP_d
                            · rcases List.mem_cons.mp hr with rfl | hr2
                              · exact hc1_d
                              · obtain rfl := List.mem_singleton.mp hr2; exact hc2_d)
                          (fun _ h => by cases h) ts _ hts_nx hts_d
                          (by rw [List.append_nil]; exact List.mem_append_left _ List.mem_cons_self)
                          (fun f hf => List.mem_append_left _ (List.mem_cons_of_mem _
                            (List.mem_map_of_mem hf)))
                          (fun f hf => by
                            have hfs : f.size = 1 := by
                              obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf; exact pvAC_size n x ℓ
                            have := sumSize_pvRange_le n ℓ t
                            dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, ts] at this ⊢
                            rw [List.append_nil]; omega)
                      have hPcut : AC0Derives (phpCNF n) d
                          ([⟨[P, c1, c2], []⟩] ++ childAv)
                          W ⟨[c1, c2], []⟩ 1 :=
                        AC0Derives.cut_of_avail P [c1, c2] []
                          (List.mem_cons_of_mem _ havInc)
                          List.mem_cons_self
                          (seqDepth_le_parts_loc (fun φ hφ => by
                            rcases List.mem_cons.mp hφ with rfl | hr
                            · exact hc1_d
                            · obtain rfl := List.mem_singleton.mp hr; exact hc2_d)
                            (fun _ h => by cases h))
                          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
                      have hfin := AC0DerivesL.chain (AC0DerivesL.chain hprep3 hcut3) hPcut
                      have hts_len : ts.length = t := by simp [ts]
                      rw [hΔnil]
                      exact hfin.steps_le (by rw [hts_len]; omega)
                    · have havInc := hc_mem_inc (by omega)
                      rw [ite_eq_right_iff.mpr (fun heq => by omega)] at havInc
                      refine (AC0Derives.struct_of_avail _ havInc [c1, c2] Δ
                        (fun φ hφ => hφ) (fun _ h => by cases h)
                        (fun φ hφ => by
                          rcases List.mem_cons.mp hφ with rfl | hr
                          · exact hc1_nx
                          · obtain rfl := List.mem_singleton.mp hr; exact hc2_nx)
                        hΔ_nx
                        (seqDepth_le_parts_loc (fun φ hφ => by
                          rcases List.mem_cons.mp hφ with rfl | hr
                          · exact hc1_d
                          · obtain rfl := List.mem_singleton.mp hr; exact hc2_d) hΔ_d)
                        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)).steps_le
                        (by omega)
                · have hc1le : c₁ ≤ ℓ := by omega
                  have havInc := hc_mem_inc (by omega)
                  refine (AC0Derives.struct_of_avail _ havInc [c1, c2] Δ
                    (fun φ hφ => hφ)
                    (fun ψ hψ => by
                      split_ifs at hψ with heqc
                      · obtain rfl := List.mem_singleton.mp hψ
                        have hceq1 : c' = ℓ + 1 := by omega
                        dsimp only [Δ]; rw [ite_eq_left_iff.mpr (fun hn => absurd hceq1 hn)]
                        exact List.mem_map.mpr ⟨t, List.mem_range.mpr (Nat.lt_succ_self t), rfl⟩
                      · cases hψ)
                    (fun φ hφ => by
                      rcases List.mem_cons.mp hφ with rfl | hr
                      · exact hc1_nx
                      · obtain rfl := List.mem_singleton.mp hr; exact hc2_nx)
                    hΔ_nx
                    (seqDepth_le_parts_loc (fun φ hφ => by
                      rcases List.mem_cons.mp hφ with rfl | hr
                      · exact hc1_d
                      · obtain rfl := List.mem_singleton.mp hr; exact hc2_d) hΔ_d)
                    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)).steps_le
                    (by omega)
          exact hm2.subset (fun S hS => by
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hS
            obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hf
            exact List.mem_map.mpr ⟨c₁, hc₁, rfl⟩) |>.steps_le (by rw [List.length_range])
        have hstep1 := AC0DerivesL.chain_keep htot_wk (hbrs.mono (fun S hS => List.mem_cons_of_mem _ hS)
          (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
        have hcut : AC0Derives (phpCNF n) d
            ((⟨[c2], totFs ++ Δ⟩ :: totFs.map fun f => ⟨[f, c2], Δ⟩) ++ childAv) W
            ⟨[c2], Δ⟩ (2 * totFs.length) :=
          AC0Derives.cutList_of_avail [c2] Δ
            (fun φ hφ => by obtain rfl := List.mem_singleton.mp hφ; exact hc2_nx)
            hΔ_nx
            (fun φ hφ => by obtain rfl := List.mem_singleton.mp hφ; exact hc2_d)
            hΔ_d totFs _ htot_nx htot_d
            (List.mem_append_left _ List.mem_cons_self)
            (fun f hf => List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hf)))
            (fun f hf => by
              have hfs := htot_s f hf
              have hts := sumSize_le_length_mul_loc totFs S htot_s
              have htl : totFs.length = B ^ K + 1 := by simp [totFs, baryTotList]
              rw [htl, Nat.add_mul (B ^ K) 1, Nat.one_mul] at hts
              dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
              rw [sumSize_append_loc]
              omega)
        have htl : totFs.length = B ^ K + 1 := by simp [totFs, baryTotList]
        have htotfin : AC0Derives (phpCNF n) d childAv W (hybInvSeq B n K ℓ (t + 1) c')
            (8 * (B ^ K + 1) ^ 2) :=
          (AC0DerivesL.chain hstep1 hcut).steps_le (k' := 8 * (B ^ K + 1) ^ 2) (by
            rw [htl]
            have h1 : 1 ≤ B ^ K + 1 := Nat.succ_pos _
            have h5 : (B ^ K + 1) * (5 * B ^ K + 4) ≤ 5 * (B ^ K + 1) ^ 2 := by
              have heq5 : 5 * B ^ K + 4 ≤ 5 * (B ^ K + 1) := by omega
              have hmul := Nat.mul_le_mul_left (B ^ K + 1) heq5
              rw [Nat.mul_left_comm] at hmul
              rwa [Nat.pow_two]
            have h1sq : B ^ K + 1 ≤ (B ^ K + 1) ^ 2 := by
              rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ h1
            omega)
        exact htotfin
    have hflen : ((List.range (B ^ K + 1)).filter fun c => decide (ℓ + 1 ≤ c)).length ≤
        B ^ K + 1 :=
      Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range])
    exact hm.steps_le (Nat.mul_le_mul_right _ hflen)
  exact (AC0DerivesL.chain hPrep hbody).steps_le (by dsimp only [phpTransSteps]; omega)

private theorem hybPhase_col {B n K ℓ : Nat}
    (hB : 2 ≤ B) (hK : 1 ≤ K) (hBK : n + 1 ≤ B ^ K) (hℓ : ℓ < n) :
    ∀ (t : Nat), t ≤ n + 1 → ∀ (avail : List (AC0Sequent ((n + 1) * n))),
      (∀ S ∈ hybPhaseList B n K ℓ 0, S ∈ avail) →
      AC0DerivesL (phpCNF n) (2 * K + 1) avail (baryW B (n + 1) K)
        (hybPhaseList B n K ℓ t) (t * phpTransSteps B K)
  | 0, _, avail, hav => by
      rw [Nat.zero_mul]; exact AC0DerivesL.of_avail hav
  | t + 1, ht, avail, hav => by
      have ih := hybPhase_col hB hK hBK hℓ t (by omega) avail hav
      have hst := hybPhase_step hB hK hBK hℓ (by omega) (hybPhaseList B n K ℓ t ++ avail)
        (fun S hS => List.mem_append_left _ hS)
      exact (AC0DerivesL.chain ih hst).steps_le (by rw [Nat.add_mul, Nat.one_mul])

private theorem hybPhase_next_subset {B n K ℓ : Nat} :
    ∀ S ∈ hybPhaseList B n K (ℓ + 1) 0, S ∈ hybPhaseList B n K ℓ (n + 1) := by
  intro S hS
  dsimp only [hybPhaseList] at hS ⊢
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hS
  obtain ⟨hcr, hcge⟩ := List.mem_filter.mp hc
  have hcge' : ℓ + 2 ≤ c := of_decide_eq_true hcge
  refine List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hcr, decide_eq_true (by omega)⟩, ?_⟩
  dsimp only [hybInvSeq]
  have hbeq : baryCount B (hybAC n (ℓ + 1) 0) K 0 c = baryCount B (hybAC n ℓ (n + 1)) K 0 c :=
    baryCount_congr B (hybAC n (ℓ + 1) 0) (hybAC n ℓ (n + 1)) K 0 c
      fun i _ _ => (hybAC_full n ℓ i).symm
  have h0nil : (if c = ℓ + 1 + 1 then (List.range 0).map (pvAC n · (ℓ + 1)) else []) = [] := by
    simp
  have h1nil : (if c = ℓ + 1 then (List.range (n + 1)).map (pvAC n · ℓ) else []) = [] :=
    ite_eq_right_iff.mpr (fun h => by omega)
  rw [hbeq, h0nil, h1nil]

private theorem hybPhase_all_cols {B n K : Nat}
    (hB : 2 ≤ B) (hK : 1 ≤ K) (hBK : n + 1 ≤ B ^ K) :
    ∀ (ℓ : Nat), ℓ ≤ n → ∀ (avail : List (AC0Sequent ((n + 1) * n))),
      AC0DerivesL (phpCNF n) (2 * K + 1) avail (baryW B (n + 1) K)
        (hybPhaseList B n K ℓ 0) (B ^ K + allFalseSteps B K + ℓ * ((n + 1) * phpTransSteps B K))
  | 0, _, avail => by
      let d := 2 * K + 1
      let s₀ := n + 1
      let W := baryW B s₀ K
      have hS_ge : n + 2 ≤ barySizeBound B s₀ K := by
        have := barySizeBound_mono B s₀ (by omega) (Nat.zero_le K)
        dsimp only [barySizeBound, s₀] at this ⊢; omega
      have hWexp : W = 2 * (B ^ K * barySizeBound B s₀ K) + B * barySizeBound B s₀ K +
          8 * barySizeBound B s₀ K + 2 * B ^ K + 16 := by
        dsimp only [W, baryW]; rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
      have hS_pos : 1 ≤ barySizeBound B s₀ K := by omega
      have hzero : AC0DerivesL (phpCNF n) d avail W
          ((List.range (B ^ K)).map fun i => ⟨[hybAC n 0 0 i], []⟩) (B ^ K) := by
        have hm : AC0DerivesL (phpCNF n) d avail W
            ((List.range (B ^ K)).map fun i => (⟨[hybAC n 0 0 i], []⟩ : AC0Sequent _))
            ((List.range (B ^ K)).length * 1) :=
          AC0DerivesL.map (List.range (B ^ K))
            (fun i => (⟨[hybAC n 0 0 i], []⟩ : AC0Sequent _)) 1
            (fun i _ => hybAC_zero_falsify (by omega) (by omega) i)
        simpa only [List.length_range, Nat.mul_one] using hm
      let childAv := ((List.range (B ^ K)).map fun i => (⟨[hybAC n 0 0 i], []⟩ : AC0Sequent _)) ++ avail
      have haf : AC0DerivesL (phpCNF n) d childAv W (baryAllFalseSeqs B (hybAC n 0 0) K 0)
          (allFalseSteps B K) :=
        baryCount_all_false (phpCNF n) B s₀ K hB (by omega) (hybAC n 0 0)
          (hybAC_hasNoXor n 0 0) (hybAC_depth_le n 0 0)
          (fun i => by
            dsimp only [hybAC, s₀]
            split_ifs
            · simp [qfAC_size]; omega
            · simp [qfAC_size]
            · dsimp only [AC02Formula.size]; omega)
          K 0 (Nat.le_refl K) childAv fun i hi1 hi2 => by
            refine List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr ?_, rfl⟩)
            omega
      have hsub : AC0DerivesL (phpCNF n) d childAv W (hybPhaseList B n K 0 0) (allFalseSteps B K) :=
        haf.subset fun S hS => by
          dsimp only [hybPhaseList] at hS
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hS
          obtain ⟨hcr, hcge⟩ := List.mem_filter.mp hc
          have hclt : c < B ^ K + 1 := List.mem_range.mp hcr
          have hcpos : 1 ≤ c := of_decide_eq_true hcge
          dsimp only [hybInvSeq, baryAllFalseSeqs]
          rw [ite_eq_right_iff.mpr (fun _ => by simp)]
          refine List.mem_map.mpr ⟨c - 1, List.mem_range.mpr (by omega), ?_⟩
          rw [show c - 1 + 1 = c by omega]
      exact (AC0DerivesL.chain hzero hsub).steps_le (by omega)
  | ℓ + 1, hℓ, avail => by
      have ih := hybPhase_all_cols hB hK hBK ℓ (by omega) avail
      have hcol := hybPhase_col hB hK hBK (by omega) (n + 1) (Nat.le_refl _)
        (hybPhaseList B n K ℓ 0 ++ avail) (fun S hS => List.mem_append_left _ hS)
      have hsub := hcol.subset hybPhase_next_subset
      exact (AC0DerivesL.chain ih hsub).steps_le (by
        rw [Nat.add_mul ℓ 1 ((n + 1) * phpTransSteps B K), Nat.one_mul]; omega)

/-- **Subexponential Depth-`(2 * K + 1)` `AC⁰`-Frege Refutation of `PHP(n + 1, n)`
(`ac0Frege_php_depth_subexp_ub`):**
For every `K ≥ 1`, `B ≥ 2`, and `n + 1 ≤ B ^ K`, `phpCNF n` admits an explicit pure `AC⁰`-Frege
refutation of depth `2 * K + 1` and symbol size at most `(4 * B ^ K) ^ (3 * K * B + 16)`. -/
theorem ac0Frege_php_depth_subexp_ub (K B n : Nat)
    (hK : 1 ≤ K) (hB : 2 ≤ B) (hBK : n + 1 ≤ B ^ K) :
    ∃ π : AC0FregeRefutation (phpCNF n) (2 * K + 1),
      π.symbolSize ≤ (4 * B ^ K) ^ (3 * K * B + 16) := by
  let d := 2 * K + 1
  let s₀ := n + 1
  let S := barySizeBound B s₀ K
  let W := baryW B s₀ K
  have hWexp : W = 2 * (B ^ K * S) + B * S + 8 * S + 2 * B ^ K + 16 := by
    dsimp only [W, S, baryW]; rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  have hS_ge : n + 2 ≤ S := by
    have := barySizeBound_mono B s₀ (by omega) (Nat.zero_le K)
    dsimp only [barySizeBound, s₀] at this ⊢; omega
  have hS_pos : 1 ≤ S := by omega
  let kCols := B ^ K + allFalseSteps B K + n * ((n + 1) * phpTransSteps B K)
  have hCols : AC0DerivesL (phpCNF n) d [] W (hybPhaseList B n K n 0) kCols :=
    hybPhase_all_cols hB hK hBK n (Nat.le_refl n) []
  have hTots : AC0DerivesL (phpCNF n) d (hybPhaseList B n K n 0) W
      ((List.range (n + 1)).map fun i => ⟨[], [hybAC n n 0 i]⟩) (n + 1) := by
    have hm : AC0DerivesL (phpCNF n) d (hybPhaseList B n K n 0) W
        ((List.range (n + 1)).map fun i => ⟨[], [hybAC n n 0 i]⟩)
        ((List.range (n + 1)).length * 1) :=
      AC0DerivesL.map (List.range (n + 1))
        (fun i => (⟨[], [hybAC n n 0 i]⟩ : AC0Sequent ((n + 1) * n))) 1
        fun i hi => by
          have hilt : i < n + 1 := List.mem_range.mp hi
          dsimp only [hybAC]
          rw [ite_eq_left_iff.mpr (fun hn => absurd hilt hn),
            ite_eq_right_iff.mpr (fun _ => by omega)]
          exact qfAC_totality_derives _ hilt (by omega) (by omega)
    exact hm.steps_le (by rw [List.length_range, Nat.mul_one])
  let avAT := ((List.range (n + 1)).map fun i => (⟨[], [hybAC n n 0 i]⟩ : AC0Sequent _)) ++
    hybPhaseList B n K n 0
  have hAct : AC0DerivesL (phpCNF n) d avAT W
      (baryActiveTrueSeqs B (n + 1) (hybAC n n 0) K 0) (activeTrueSteps B K) :=
    baryCount_active_true (phpCNF n) B s₀ K (n + 1) hB (by omega) (hybAC n n 0)
      (hybAC_hasNoXor n n 0) (hybAC_depth_le n n 0)
      (hybAC_colEnd_size_le n)
      K 0 (Nat.le_refl K) avAT fun i _ _ him => by
        refine List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr him, rfl⟩)
  let avTot := baryActiveTrueSeqs B (n + 1) (hybAC n n 0) K 0 ++ avAT
  have hTotFin : AC0Derives (phpCNF n) d avTot W (baryTotSeq B (hybAC n n 0) K 0) (totSteps B K) :=
    baryCount_totality (phpCNF n) B s₀ K hB (by omega) (hybAC n n 0)
      (hybAC_hasNoXor n n 0) (hybAC_depth_le n n 0)
      (hybAC_colEnd_size_le n)
      K 0 (Nat.le_refl K) avTot
  let totFs := baryTotList B (hybAC n n 0) K 0
  have hCutFin : AC0Derives (phpCNF n) d (baryTotSeq B (hybAC n n 0) K 0 :: avTot) W
      ⟨[], []⟩ (2 * totFs.length) :=
    AC0Derives.cutList_of_avail [] [] (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h) totFs _
      (fun f hf => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hf; exact baryCount_hasNoXor B _ (hybAC_hasNoXor n n 0) K 0 c)
      (fun f hf => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hf
        have := baryCount_depth_le B _ (hybAC_depth_le n n 0) K 0 c; dsimp only [d]; omega)
      (by
        rw [List.append_nil]
        exact List.mem_cons_self)
      (fun f hf => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
        have hclt : c < B ^ K + 1 := List.mem_range.mp hc
        refine List.mem_cons_of_mem _ ?_
        by_cases hcn : c < n + 1
        · refine List.mem_append_left _ ?_
          dsimp only [baryActiveTrueSeqs]
          refine List.mem_map.mpr ⟨c, List.mem_range.mpr ?_, rfl⟩
          dsimp only [activeCnt]; omega
        · refine List.mem_append_right _ (List.mem_append_right _ ?_)
          dsimp only [hybPhaseList]
          refine List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_range.mpr hclt,
            decide_eq_true (by omega)⟩, ?_⟩
          dsimp only [hybInvSeq]
          rw [ite_eq_right_iff.mpr (fun _ => by simp)])
      (fun f hf => by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hf
        have hfs := baryCount_size_le B s₀ _ (hybAC_colEnd_size_le n) K 0 c
        have hts := sumSize_le_length_mul_loc totFs S (fun g hg => by
          obtain ⟨x, _, rfl⟩ := List.mem_map.mp hg
          exact baryCount_size_le B s₀ _ (hybAC_colEnd_size_le n) K 0 x)
        have htl : totFs.length = B ^ K + 1 := by simp [totFs, baryTotList]
        rw [htl, Nat.add_mul (B ^ K) 1, Nat.one_mul] at hts
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
        rw [List.append_nil]
        omega)
  have hDeriv : AC0Derives (phpCNF n) d [] W ⟨[], []⟩
      (kCols + (n + 1) + activeTrueSteps B K + totSteps B K + 2 * (B ^ K + 1)) := by
    have hc1 := AC0DerivesL.chain_keep hCols
      (hTots.mono (fun S hS => by simp only [List.mem_append]; exact Or.inl hS)
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
    have hc2 := AC0DerivesL.chain_keep hc1
      (hAct.mono (fun S hS => by
        simp only [avAT, List.mem_append, List.not_mem_nil, or_false] at hS ⊢
        tauto)
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
    have hc3 := AC0DerivesL.chain_keep hc2
      (hTotFin.mono (fun S hS => by
        simp only [avTot, avAT, List.mem_append, List.not_mem_nil, or_false] at hS ⊢
        tauto)
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
    have hc4 := AC0DerivesL.chain hc3
      (hCutFin.mono (fun S hS => by
        simp only [avTot, avAT, List.mem_cons, List.mem_append, List.mem_singleton,
          List.not_mem_nil, or_false] at hS ⊢
        tauto)
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
    have htl : totFs.length = B ^ K + 1 := by simp [totFs, baryTotList]
    rw [htl] at hc4
    exact hc4.steps_le (by omega)
  obtain ⟨π, hπ⟩ := hDeriv.toRefutation (by omega)
  refine ⟨π, Nat.le_trans hπ ?_⟩
  -- Closed-form arithmetic bound: `(steps + 1) * W + 2 ≤ (4 * B ^ K) ^ (3 * K * B + 16)`.
  have hBle : B ≤ B ^ K := by
    have := Nat.pow_le_pow_right (show 0 < B by omega) hK
    simpa only [Nat.pow_one] using this
  have hBK_ge2 : 2 ≤ B ^ K := Nat.le_trans hB hBle
  have hBK_pos : 1 ≤ B ^ K := by omega
  have hTotB := totSteps_le_pow B hB K
  have hIncB := incSteps_le_pow B hB K
  have hAllFB := allFalseSteps_le_pow B hB K
  have hActB := activeTrueSteps_le_pow B hB K
  have hPolyM : (B ^ K + 1) * (8 * (B ^ K + 1) ^ 2) + 17 * B ^ K ≤ (4 * B ^ K) ^ (2 * B + 4) := by
    have h1 : B ^ K + 1 ≤ 2 * B ^ K := by omega
    have h2 : (B ^ K + 1) ^ 2 ≤ 4 * (B ^ K) ^ 2 := by
      have : 4 * (B ^ K) ^ 2 = (2 * B ^ K) ^ 2 := by rw [Nat.mul_pow]
      rw [this]; exact Nat.pow_le_pow_left h1 2
    have h3 : (B ^ K + 1) * (8 * (B ^ K + 1) ^ 2) ≤ 64 * (B ^ K) ^ 3 := by
      have hmul := Nat.mul_le_mul h1 (Nat.mul_le_mul_left 8 h2)
      have heq : 2 * B ^ K * (8 * (4 * (B ^ K) ^ 2)) = 64 * (B ^ K) ^ 3 := by
        rw [Nat.pow_succ (B ^ K) 2, ← Nat.mul_assoc 8 4, show (8 * 4 : Nat) = 32 from rfl]
        have h32 : 2 * B ^ K * (32 * (B ^ K) ^ 2) = 2 * 32 * ((B ^ K) ^ 2 * B ^ K) := by ac_rfl
        rw [h32]
      omega
    have h17 : 17 * B ^ K ≤ 17 * (B ^ K) ^ 3 := by
      refine Nat.mul_le_mul_left 17 ?_
      calc B ^ K = (B ^ K) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (B ^ K) ^ 3 := Nat.pow_le_pow_right hBK_pos (by omega)
    have h4 : 81 ≤ 4 ^ (2 * B + 4) := by
      have := Nat.pow_le_pow_right (show 0 < 4 by omega) (show 4 ≤ 2 * B + 4 by omega)
      omega
    have hbp : (B ^ K) ^ 3 ≤ (B ^ K) ^ (2 * B + 4) := Nat.pow_le_pow_right hBK_pos (by omega)
    rw [Nat.mul_pow]
    exact Nat.le_trans (by omega) (Nat.mul_le_mul h4 hbp)
  have hTransB : phpTransSteps B K ≤ 3 * (4 * B ^ K) ^ (2 * B + 4) := by
    dsimp only [phpTransSteps]; omega
  have hStepB : kCols + (n + 1) + activeTrueSteps B K + totSteps B K + 2 * (B ^ K + 1) + 1 ≤
      (4 * B ^ K) ^ (2 * B + 7) := by
    have hMpos : 1 ≤ (4 * B ^ K) ^ (2 * B + 4) := Nat.one_le_pow _ _ (by omega)
    have h4B : 16 * B ^ K ≤ (4 * B ^ K) ^ (2 * B + 4) := by
      have hge4 : 16 * B ^ K ≤ (4 * B ^ K) ^ 2 := by
        have hsq : (4 * B ^ K) ^ 2 = 16 * (B ^ K * B ^ K) := by
          rw [Nat.mul_pow, Nat.pow_two (B ^ K), show (4 ^ 2 : Nat) = 16 from rfl]
        have hbm : B ^ K ≤ B ^ K * B ^ K := Nat.le_mul_of_pos_right _ hBK_pos
        omega
      exact Nat.le_trans hge4 (Nat.pow_le_pow_right (by omega) (by omega))
    have hcols : kCols + (n + 1) + activeTrueSteps B K + totSteps B K + 2 * (B ^ K + 1) + 1 ≤
        (n * (n + 1) * 3 + 6) * (4 * B ^ K) ^ (2 * B + 4) := by
      dsimp only [kCols]
      have hn1 : n * ((n + 1) * phpTransSteps B K) ≤
          n * (n + 1) * (3 * (4 * B ^ K) ^ (2 * B + 4)) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hTransB)
      have heq : n * (n + 1) * (3 * (4 * B ^ K) ^ (2 * B + 4)) =
          (n * (n + 1) * 3) * (4 * B ^ K) ^ (2 * B + 4) := by ac_rfl
      rw [Nat.add_mul (n * (n + 1) * 3) 6 ((4 * B ^ K) ^ (2 * B + 4))]
      omega
    have hcoeff : n * (n + 1) * 3 + 6 ≤ (4 * B ^ K) ^ 3 := by
      have hnle : n ≤ B ^ K := by omega
      have hnsq : n * (n + 1) ≤ (B ^ K) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul hnle hBK
      have hcube : (4 * B ^ K) ^ 3 = 64 * (B ^ K) ^ 3 := by rw [Nat.mul_pow]
      have h23 : (B ^ K) ^ 2 ≤ (B ^ K) ^ 3 := Nat.pow_le_pow_right hBK_pos (by omega)
      have h13 : 1 ≤ (B ^ K) ^ 3 := Nat.one_le_pow 3 _ hBK_pos
      omega
    have hpow := Nat.mul_le_mul_right ((4 * B ^ K) ^ (2 * B + 4)) hcoeff
    rw [← Nat.pow_add, Nat.add_comm 3 (2 * B + 4)] at hpow
    exact Nat.le_trans hcols hpow
  have hWB : W ≤ 2 * B ^ K * (4 * B ^ K) ^ (K * B + 2) := by
    have h1 := baryW_le_pow B s₀ K hB hK (by omega)
    have h2 : s₀ + 1 ≤ 2 * B ^ K := by dsimp only [s₀]; omega
    exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)
  have hWB' : W ≤ (4 * B ^ K) ^ (K * B + 3) := by
    refine Nat.le_trans hWB ?_
    have h1 : 2 * B ^ K ≤ (4 * B ^ K) ^ 1 := by rw [Nat.pow_one]; omega
    have h2 := Nat.mul_le_mul_right ((4 * B ^ K) ^ (K * B + 2)) h1
    rwa [← Nat.pow_add, Nat.add_comm 1 (K * B + 2)] at h2
  have hprod : (kCols + (n + 1) + activeTrueSteps B K + totSteps B K + 2 * (B ^ K + 1) + 1) * W ≤
      (4 * B ^ K) ^ (K * B + 2 * B + 10) := by
    have h1 := Nat.mul_le_mul hStepB hWB'
    rw [← Nat.pow_add] at h1
    refine Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))
  have hexp : K * B + 2 * B + 11 ≤ 3 * K * B + 16 := by
    have h1 : 2 * B ≤ 2 * (K * B) := by
      have := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right B hK)
      rwa [Nat.one_mul] at this
    have h2 : K * B + 2 * B ≤ 3 * (K * B) := by
      have hsum := Nat.add_le_add_left h1 (K * B)
      omega
    rw [Nat.mul_assoc 3 K B]
    omega
  have hpos3 : 1 ≤ (4 * B ^ K) ^ (K * B + 2 * B + 10) := Nat.one_le_pow _ _ (by omega)
  have hfinal1 : (kCols + (n + 1) + activeTrueSteps B K + totSteps B K + 2 * (B ^ K + 1) + 1) * W + 2 ≤
      4 * B ^ K * (4 * B ^ K) ^ (K * B + 2 * B + 10) := by
    have hmul := Nat.mul_le_mul_right ((4 * B ^ K) ^ (K * B + 2 * B + 10)) (by omega : 3 ≤ 4 * B ^ K)
    exact Nat.le_trans (Nat.add_le_add_right hprod 2) (Nat.le_trans (by omega) hmul)
  rw [← Nat.pow_succ'] at hfinal1
  exact Nat.le_trans hfinal1 (Nat.pow_le_pow_right (by omega) hexp)

/-! ## Section 3: Variable Lifting, Scaled `depthSepCNF d N`, and Linear Upper Bounds -/

/-- Lift a propositional literal along an embedding `f : Fin n → Fin m`. -/
def liftLit {n m : Nat} (f : Fin n → Fin m) (l : Lit n) : Lit m :=
  ⟨f l.var, l.sign⟩

/-- Lift a clause along an embedding `f : Fin n → Fin m`. -/
def liftClause {n m : Nat} (f : Fin n → Fin m) (c : Clause n) : Clause m :=
  c.map (liftLit f)

/-- Lift a CNF formula along an embedding `f : Fin n → Fin m`. -/
def liftCNF {n m : Nat} (f : Fin n → Fin m) (cnf : CNF n) : CNF m :=
  cnf.map (liftClause f)

/-- Evaluation pullback for `liftCNF`: evaluating `liftCNF f cnf` under `a` equals evaluating
`cnf` under `a ∘ f`. -/
theorem liftCNF_eval {n m : Nat} (f : Fin n → Fin m) (cnf : CNF n) (a : Assignment m) :
    (liftCNF f cnf).eval a = cnf.eval (fun v => a (f v)) := by
  dsimp only [liftCNF, CNF.eval]
  rw [List.all_map]
  congr 1; funext c
  dsimp only [Function.comp_def, liftClause, Clause.eval]
  rw [List.any_map]
  rfl

/-- `cnfSize` is invariant under variable lifting `liftCNF`. -/
theorem cnfSize_liftCNF {n m : Nat} (f : Fin n → Fin m) (cnf : CNF n) :
    cnfSize (liftCNF f cnf) = cnfSize cnf := by
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
      simp only [liftCNF, List.map_cons, cnfSize, liftClause, List.length_map]
      have : cnfSize (cs.map (liftClause f)) = cnfSize cs := ih
      omega

private theorem renameAC02_size_eq {n m : Nat} (f : Fin n → Fin m) :
    ∀ φ : AC02Formula n, (renameAC02 f φ).size = φ.size
  | .var _ => rfl
  | .const _ => rfl
  | .neg ψ => by
      have hψ := renameAC02_size_eq f ψ
      dsimp only [renameAC02] at hψ
      dsimp only [renameAC02, substAC02, AC02Formula.size]
      omega
  | .andList fs => by dsimp only [renameAC02, substAC02, AC02Formula.size]; rw [sumSize_ren f fs]
  | .orList fs => by dsimp only [renameAC02, substAC02, AC02Formula.size]; rw [sumSize_ren f fs]
  | .xorList fs => by dsimp only [renameAC02, substAC02, AC02Formula.size]; rw [sumSize_ren f fs]
where
  -- Sum-size preservation helper for `renameAC02_size_eq`.
  sumSize_ren (f : Fin n → Fin m) :
      ∀ fs : List (AC02Formula n),
        AC02Formula.size.sumSize (substAC02.substList (fun v => .var (f v)) fs) =
          AC02Formula.size.sumSize fs
    | [] => rfl
    | φ :: rest => by
        dsimp only [substAC02.substList, AC02Formula.size.sumSize]
        have hφ := renameAC02_size_eq f φ
        dsimp only [renameAC02] at hφ
        rw [hφ, sumSize_ren f rest]

private theorem renameAC02_clauseToAC02 {n m : Nat} (f : Fin n → Fin m) (c : Clause n) :
    renameAC02 f (clauseToAC02 c) = clauseToAC02 (liftClause f c) := by
  dsimp only [renameAC02, clauseToAC02, liftClause, substAC02]
  rw [show substAC02.substList (fun v => AC02Formula.var (f v)) (c.map litToAC02) =
    (c.map litToAC02).map (renameAC02 f) by
      have h : ∀ xs : List (AC02Formula n),
          substAC02.substList (fun v => AC02Formula.var (f v)) xs = xs.map (renameAC02 f) := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih => exact congrArg (renameAC02 f x :: ·) ih
      exact h _]
  congr 1; rw [List.map_map, List.map_map]
  congr 1; funext l
  dsimp only [Function.comp_def, litToAC02, liftLit]
  cases l.sign <;> rfl

/-- Rename variables inside an `AC0FregeStep n` via `f : Fin n → Fin m`. -/
def liftAC0FregeStep {n m : Nat} (f : Fin n → Fin m) : AC0FregeStep n → AC0FregeStep m
  | .ax φ => .ax (renameAC02 f φ)
  | .hyp c => .hyp (liftClause f c)
  | .constFalseL => .constFalseL
  | .constTrueR => .constTrueR
  | .struct i Γ Δ => .struct i (Γ.map (renameAC02 f)) (Δ.map (renameAC02 f))
  | .cut i j φ Γ Δ =>
      .cut i j (renameAC02 f φ) (Γ.map (renameAC02 f)) (Δ.map (renameAC02 f))
  | .negL i φ Γ Δ => .negL i (renameAC02 f φ) (Γ.map (renameAC02 f)) (Δ.map (renameAC02 f))
  | .negR i φ Γ Δ => .negR i (renameAC02 f φ) (Γ.map (renameAC02 f)) (Δ.map (renameAC02 f))
  | .andL i k fs Γ Δ =>
      .andL i k (fs.map (renameAC02 f)) (Γ.map (renameAC02 f)) (Δ.map (renameAC02 f))
  | .andR idxs fs Γ Δ =>
      .andR idxs (fs.map (renameAC02 f)) (Γ.map (renameAC02 f)) (Δ.map (renameAC02 f))
  | .orL idxs fs Γ Δ =>
      .orL idxs (fs.map (renameAC02 f)) (Γ.map (renameAC02 f)) (Δ.map (renameAC02 f))
  | .orR i k fs Γ Δ =>
      .orR i k (fs.map (renameAC02 f)) (Γ.map (renameAC02 f)) (Δ.map (renameAC02 f))

private def renameSeq {n m : Nat} (f : Fin n → Fin m) (S : AC0Sequent n) : AC0Sequent m :=
  ⟨S.lhs.map (renameAC02 f), S.rhs.map (renameAC02 f)⟩

private theorem renameSeq_depth {n m : Nat} (f : Fin n → Fin m) (S : AC0Sequent n) :
    (renameSeq f S).depth = S.depth := by
  have hm : ∀ fs : List (AC02Formula n),
      AC02Formula.depth.maxDepth (fs.map (renameAC02 f)) = AC02Formula.depth.maxDepth fs := by
    intro fs; induction fs with
    | nil => rfl
    | cons x xs ih =>
        rw [List.map_cons]
        dsimp only [AC02Formula.depth.maxDepth]
        rw [renameAC02_depth_eq f x, ih]
  dsimp only [renameSeq, AC0Sequent.depth]; rw [hm, hm]

private theorem renameSeq_size {n m : Nat} (f : Fin n → Fin m) (S : AC0Sequent n) :
    (renameSeq f S).size = S.size := by
  have hm : ∀ fs : List (AC02Formula n),
      AC02Formula.size.sumSize (fs.map (renameAC02 f)) = AC02Formula.size.sumSize fs := by
    intro fs; induction fs with
    | nil => rfl
    | cons x xs ih =>
        rw [List.map_cons]
        dsimp only [AC02Formula.size.sumSize]
        rw [renameAC02_size_eq f x, ih]
  dsimp only [renameSeq, AC0Sequent.size]; rw [hm, hm]

private theorem liftAC0FregeStep_sequent {n m : Nat} (f : Fin n → Fin m) (s : AC0FregeStep n) :
    (liftAC0FregeStep f s).sequent = renameSeq f s.sequent := by
  cases s with
  | ax _ | constFalseL | constTrueR | struct _ _ _ | cut _ _ _ _ _ | negL _ _ _ _ => rfl
  | negR _ _ _ _ => rfl
  | hyp c =>
      simp only [liftAC0FregeStep, AC0FregeStep.sequent, renameSeq, List.map_nil, List.map_cons,
        renameAC02_clauseToAC02]
  | andL _ _ fs _ _ | andR _ fs _ _ | orL _ fs _ _ | orR _ _ fs _ _ =>
      dsimp only [liftAC0FregeStep, AC0FregeStep.sequent, renameSeq]
      have hl : ∀ xs : List (AC02Formula n),
          substAC02.substList (fun v => AC02Formula.var (f v)) xs = xs.map (renameAC02 f) := by
        intro xs; induction xs with
        | nil => rfl
        | cons x xs ih => exact congrArg (renameAC02 f x :: ·) ih
      simp [renameAC02, substAC02, hl]

private theorem liftAC0FregeStep_isValid {n m : Nat} {cnf : CNF n} {cnf' : CNF m}
    (f : Fin n → Fin m) (hcnf : ∀ c ∈ cnf, liftClause f c ∈ cnf')
    (prev : List (AC0Sequent n)) {s : AC0FregeStep n} (hv : s.isValid cnf prev = true) :
    (liftAC0FregeStep f s).isValid cnf' (prev.map (renameSeq f)) = true := by
  have hget : ∀ (i : Nat) S, prev[i]? = some S →
      getElem? (prev.map (renameSeq f)) i = some (renameSeq f S) := by
    intro i S hi; rw [List.getElem?_map, hi]; rfl
  have hall_nx : ∀ xs : List (AC02Formula n), xs.all AC02Formula.hasNoXor = true →
      (xs.map (renameAC02 f)).all AC02Formula.hasNoXor = true := by
    intro xs hx; rw [List.all_eq_true] at hx ⊢
    intro y hy; obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hy
    exact renameAC02_hasNoXor f (hx x hx')
  cases s with
  | ax φ => exact renameAC02_hasNoXor f hv
  | hyp c =>
      dsimp only [liftAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
      exact decide_eq_true (hcnf c (of_decide_eq_true hv))
  | constFalseL | constTrueR => rfl
  | struct i Γ Δ =>
      dsimp only [liftAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
      cases hi : prev[i]? with
      | none => rw [hi] at hv; cases hv
      | some S =>
          rw [hi] at hv; simp only [Bool.and_eq_true] at hv
          rw [hget i S hi]
          dsimp only
          simp only [Bool.and_eq_true]
          have hsub : ∀ xs ys : List (AC02Formula n),
              @listSubsetBool (AC02Formula n) instDecEqAC02FormulaCF xs ys = true →
              @listSubsetBool (AC02Formula m) instDecEqAC02FormulaCF
                (xs.map (renameAC02 f)) (ys.map (renameAC02 f)) = true := by
            intro xs ys hxy
            rw [listSubsetBool_ac0_eq_true_iff] at hxy ⊢
            intro a ha; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
            exact List.mem_map_of_mem (hxy b hb)
          exact ⟨⟨⟨hsub _ _ hv.1.1.1, hsub _ _ hv.1.1.2⟩, hall_nx _ hv.1.2⟩, hall_nx _ hv.2⟩
  | cut i j φ Γ Δ =>
      dsimp only [liftAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hv ⊢
      exact ⟨hget i _ hv.1, hget j _ hv.2⟩
  | negL i φ Γ Δ | negR i φ Γ Δ =>
      dsimp only [liftAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
      rw [decide_eq_true_eq] at hv ⊢
      exact hget i _ hv
  | andL i k fs Γ Δ | orR i k fs Γ Δ =>
      dsimp only [liftAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hv ⊢
      have hk : k < fs.length := hv.1.1
      refine ⟨⟨by rw [List.length_map]; exact hk, hall_nx _ hv.1.2⟩, ?_⟩
      have hm := hv.2
      simp only [List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
        Option.map_some, Option.getD_some] at hm ⊢
      rw [hm]
      rfl
  | andR idxs fs Γ Δ =>
      dsimp only [liftAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      refine ⟨⟨⟨by rw [List.length_map]; exact hv.1.1.1, hall_nx _ hv.1.1.2⟩,
        hall_nx _ hv.1.2⟩, ?_⟩
      have hzip : ∀ (is : List Nat) (xs : List (AC02Formula n)),
          ((is.zip xs).all fun p => decide (prev[p.1]? = some ⟨Γ, p.2 :: Δ⟩)) = true →
          ((is.zip (xs.map (renameAC02 f))).all fun p =>
            let prev' := prev.map (renameSeq f)
            decide (prev'[p.1]? =
              some ⟨Γ.map (renameAC02 f), p.2 :: Δ.map (renameAC02 f)⟩)) = true := by
        intro is xs
        induction is generalizing xs with
        | nil => intro _; rfl
        | cons i is ih =>
            cases xs with
            | nil => intro _; rfl
            | cons x xs =>
                intro h
                simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
                  decide_eq_true_eq] at h ⊢
                exact ⟨hget i _ h.1, ih xs h.2⟩
      exact hzip idxs fs hv.2
  | orL idxs fs Γ Δ =>
      dsimp only [liftAC0FregeStep, AC0FregeStep.isValid] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      refine ⟨⟨⟨by rw [List.length_map]; exact hv.1.1.1, hall_nx _ hv.1.1.2⟩,
        hall_nx _ hv.1.2⟩, ?_⟩
      have hzip : ∀ (is : List Nat) (xs : List (AC02Formula n)),
          ((is.zip xs).all fun p => decide (prev[p.1]? = some ⟨p.2 :: Γ, Δ⟩)) = true →
          ((is.zip (xs.map (renameAC02 f))).all fun p =>
            let prev' := prev.map (renameSeq f)
            decide (prev'[p.1]? =
              some ⟨p.2 :: Γ.map (renameAC02 f), Δ.map (renameAC02 f)⟩)) = true := by
        intro is xs
        induction is generalizing xs with
        | nil => intro _; rfl
        | cons i is ih =>
            cases xs with
            | nil => intro _; rfl
            | cons x xs =>
                intro h
                simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
                  decide_eq_true_eq] at h ⊢
                exact ⟨hget i _ h.1, ih xs h.2⟩
      exact hzip idxs fs hv.2

/-- Exact size- and depth-preserving lift of an `AC0FregeRefutation cnf d` along any variable
embedding `f : Fin n → Fin m` whenever `liftCNF f cnf ⊆ cnf'`. -/
def ac0Frege_lift_refutation {n m d : Nat} {cnf : CNF n} {cnf' : CNF m}
    (f : Fin n → Fin m) (hcnf : ∀ c ∈ cnf, liftClause f c ∈ cnf')
    (π : AC0FregeRefutation cnf d) :
    { π' : AC0FregeRefutation cnf' d // π'.symbolSize = π.symbolSize } := by
  have hrun_eq : ∀ (steps : List (AC0FregeStep n)) (prev : List (AC0Sequent n)),
      ac0FregeRun (prev.map (renameSeq f)) (steps.map (liftAC0FregeStep f)) =
        (ac0FregeRun prev steps).map (renameSeq f) := by
    intro steps
    induction steps with
    | nil => intro _; rfl
    | cons s ss ih =>
        intro prev
        simp only [List.map_cons, ac0FregeRun]
        rw [liftAC0FregeStep_sequent]
        have hrec := ih (prev ++ [s.sequent])
        rwa [List.map_append, List.map_singleton] at hrec
  have hval : ac0FregeStepsValid cnf' [] (π.steps.map (liftAC0FregeStep f)) = true := by
    have haux : ∀ (steps : List (AC0FregeStep n)) (prev : List (AC0Sequent n)),
        ac0FregeStepsValid cnf prev steps = true →
        ac0FregeStepsValid cnf' (prev.map (renameSeq f)) (steps.map (liftAC0FregeStep f)) = true := by
      intro steps
      induction steps with
      | nil => intro _ _; rfl
      | cons s ss ih =>
          intro prev hv
          simp only [ac0FregeStepsValid, List.map_cons, Bool.and_eq_true] at hv ⊢
          refine ⟨liftAC0FregeStep_isValid f hcnf prev hv.1, ?_⟩
          rw [liftAC0FregeStep_sequent]
          have hrec := ih (prev ++ [s.sequent]) hv.2
          rwa [List.map_append, List.map_singleton] at hrec
    exact haux π.steps [] π.valid
  have hrun0 : ac0FregeRun ([] : List (AC0Sequent m)) (π.steps.map (liftAC0FregeStep f)) =
      (ac0FregeRun [] π.steps).map (renameSeq f) := hrun_eq π.steps []
  have hne : π.steps.map (liftAC0FregeStep f) ≠ [] :=
    fun h => π.nonempty (List.map_eq_nil_iff.mp h)
  have hlast : (ac0FregeRun [] (π.steps.map (liftAC0FregeStep f))).getD
      ((π.steps.map (liftAC0FregeStep f)).length - 1) ⟨[], []⟩ = ⟨[], []⟩ := by
    rw [hrun0, List.length_map]
    have hlen : π.steps.length - 1 < (ac0FregeRun [] π.steps).length := by
      rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
      exact Nat.sub_lt (List.length_pos_of_ne_nil π.nonempty) Nat.one_pos
    have hl0 := π.last_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some] at hl0
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen,
      hl0, Option.map_some, Option.getD_some]
    rfl
  have hdepth : (ac0FregeRun [] (π.steps.map (liftAC0FregeStep f))).foldl
      (fun a S => max a S.depth) 0 ≤ d := by
    have hfold : ∀ (l : List (AC0Sequent n)) (acc : Nat),
        (l.map (renameSeq f)).foldl (fun a S => max a S.depth) acc =
          l.foldl (fun a S => max a S.depth) acc := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons S ss ih =>
          intro acc; simp only [List.map_cons, List.foldl_cons, renameSeq_depth, ih]
    rw [hrun0, hfold]
    exact π.depth_le
  have hnx : (ac0FregeRun [] (π.steps.map (liftAC0FregeStep f))).all AC0Sequent.hasNoXor = true := by
    rw [hrun0, List.all_eq_true]
    intro S hS
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hS
    have hTnx := List.all_eq_true.mp π.no_xor T hT
    dsimp only [AC0Sequent.hasNoXor, renameSeq] at hTnx ⊢
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hTnx ⊢
    exact ⟨fun φ hφ => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hφ; exact renameAC02_hasNoXor f (hTnx.1 a ha),
      fun ψ hψ => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hψ; exact renameAC02_hasNoXor f (hTnx.2 a ha)⟩
  refine ⟨{
    steps := π.steps.map (liftAC0FregeStep f)
    valid := hval
    nonempty := hne
    last_eq := hlast
    depth_le := hdepth
    no_xor := hnx
  }, ?_⟩
  dsimp only [AC0FregeDerivation.symbolSize]
  have hfold_s : ∀ (l : List (AC0Sequent n)) (acc : Nat),
      (l.map (renameSeq f)).foldl (fun a S => a + S.size) acc =
        l.foldl (fun a S => a + S.size) acc := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons S ss ih =>
        intro acc; simp only [List.map_cons, List.foldl_cons, renameSeq_size, ih]
  rw [hrun0, hfold_s]

/-- Exponential parameter `E := 5 ^ (d + 2)` matching the depth-`d` switching lower bound. -/
def sepExp (d : Nat) : Nat :=
  5 ^ (d + 2)

/-- Target depth `d' := 4 * 5 ^ (d + 2) + 1 > d` for the strict separation witness family
`depthSepCNF d N`. -/
def sepTargetDepth (d : Nat) : Nat :=
  4 * sepExp d + 1

/-- Strictly positive gap `d < sepTargetDepth d` and `101 ≤ sepTargetDepth d`. -/
theorem lt_sepTargetDepth (d : Nat) : d < sepTargetDepth d ∧ 101 ≤ sepTargetDepth d := by
  have h25 : 25 ≤ sepExp d := by
    have hpow : 5 ^ 2 ≤ 5 ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp only [sepExp]; omega
  have hgt : d < sepExp d := by
    have hd : d + 2 ≤ 5 ^ (d + 2) := by
      clear h25; induction d with
      | zero => decide
      | succ d ih => rw [show d + 1 + 2 = (d + 2) + 1 by omega, Nat.pow_succ]; omega
    dsimp only [sepExp]; omega
  dsimp only [sepTargetDepth]; omega

/-- Upper-bound resource budget `(4 * B ^ (2 * sepExp d)) ^ (6 * sepExp d * B + 16)` at scale
parameter `B`. -/
def phpScaleBudget (d B : Nat) : Nat :=
  (4 * B ^ (2 * sepExp d)) ^ (6 * sepExp d * B + 16)

private def phpScaleBAux (d N : Nat) : Nat → Nat
  | 0 => 0
  | B + 1 =>
      if 4 ≤ B + 1 ∧ phpScaleBudget d (B + 1) ≤ N then B + 1 else phpScaleBAux d N B

private theorem phpScaleBAux_spec (d N : Nat) :
    ∀ k : Nat,
      (phpScaleBAux d N k = 0 ∨
        (4 ≤ phpScaleBAux d N k ∧ phpScaleBAux d N k ≤ k ∧ phpScaleBudget d (phpScaleBAux d N k) ≤ N)) ∧
      (∀ B ≤ k, 4 ≤ B → phpScaleBudget d B ≤ N → B ≤ phpScaleBAux d N k)
  | 0 => ⟨Or.inl rfl, fun _ hB4 h4 => by omega⟩
  | B + 1 => by
      dsimp only [phpScaleBAux]
      split_ifs with h
      · exact ⟨Or.inr ⟨h.1, Nat.le_refl _, h.2⟩, fun B' hB' _ _ => hB'⟩
      · obtain ⟨h1, h2⟩ := phpScaleBAux_spec d N B
        refine ⟨?_, fun B' hB' h4 hN => ?_⟩
        · rcases h1 with hz | ⟨ha, hb, hc⟩
          · exact Or.inl hz
          · exact Or.inr ⟨ha, Nat.le_trans hb (Nat.le_succ B), hc⟩
        · by_cases heq : B' = B + 1
          · subst heq; exact absurd ⟨h4, hN⟩ h
          · exact h2 B' (by omega) h4 hN

/-- Largest scale parameter `B ∈ {4, …, N}` with `phpScaleBudget d B ≤ N` (or `0` when
`N < phpScaleBudget d 4`). -/
def phpScaleB (d N : Nat) : Nat :=
  phpScaleBAux d N N

/-- Maximality and admissibility of `phpScaleB d N`. -/
theorem phpScaleB_spec (d N : Nat) :
    (phpScaleB d N = 0 ∨
      (4 ≤ phpScaleB d N ∧ phpScaleBudget d (phpScaleB d N) ≤ N)) ∧
    (∀ B : Nat, 4 ≤ B → phpScaleBudget d B ≤ N → B ≤ phpScaleB d N) := by
  obtain ⟨h1, h2⟩ := phpScaleBAux_spec d N N
  refine ⟨?_, fun B h4 hN => ?_⟩
  · rcases h1 with hz | ⟨ha, _, hc⟩
    · exact Or.inl hz
    · exact Or.inr ⟨ha, hc⟩
  · have hBN : B ≤ N := by
      have hB1 : B ≤ 4 * B ^ (2 * sepExp d) := by
        have h1e : 1 ≤ 2 * sepExp d := by
          dsimp only [sepExp]
          have := Nat.one_le_pow (d + 2) 5 (by omega)
          omega
        have hb : B ≤ B ^ (2 * sepExp d) := by
          calc B = B ^ 1 := (Nat.pow_one B).symm
            _ ≤ B ^ (2 * sepExp d) := Nat.pow_le_pow_right (by omega) h1e
        omega
      have hB2 : 4 * B ^ (2 * sepExp d) ≤ phpScaleBudget d B := by
        dsimp only [phpScaleBudget]
        calc 4 * B ^ (2 * sepExp d) = (4 * B ^ (2 * sepExp d)) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (4 * B ^ (2 * sepExp d)) ^ (6 * sepExp d * B + 16) :=
              Nat.pow_le_pow_right (by omega) (by omega)
      have hBbud : B ≤ phpScaleBudget d B := Nat.le_trans hB1 hB2
      omega
    exact h2 B hBN h4 hN

/-- Unpadded pigeonhole scale `m := (phpScaleB d N) ^ (2 * sepExp d) - 1` (defaulting to `1` below
the `B = 4` threshold). -/
def phpScaleM (d N : Nat) : Nat :=
  if 4 ≤ phpScaleB d N then (phpScaleB d N) ^ (2 * sepExp d) - 1 else 1

/-- Total number of Boolean variables `(phpScaleM d N + 1) * phpScaleM d N + N` in
`depthSepCNF d N`. -/
def depthSepVarCount (d N : Nat) : Nat :=
  (phpScaleM d N + 1) * phpScaleM d N + N

/-- `N` positive unit padding clauses in `depthSepCNF d N`. -/
def depthSepPadClauses (m N : Nat) : CNF ((m + 1) * m + N) :=
  (List.finRange N).map fun i => [⟨⟨(m + 1) * m + i.val, by omega⟩, true⟩]

/-- **Genuine Depth-Separating Unsatisfiable CNF Family `depthSepCNF d N`:**
embeds `phpCNF (phpScaleM d N)` into `(phpScaleM d N + 1) * phpScaleM d N + N` variables and
appends `N` independent positive unit clauses. -/
def depthSepCNF (d N : Nat) : CNF (depthSepVarCount d N) :=
  liftCNF (Fin.castAdd N) (phpCNF (phpScaleM d N)) ++ depthSepPadClauses (phpScaleM d N) N

/-- `depthSepCNF d N` is genuinely unsatisfiable for every `d, N : Nat`. -/
theorem depthSepCNF_unsat (d N : Nat) : (depthSepCNF d N).Unsatisfiable := by
  intro a
  change ((liftCNF (Fin.castAdd N) (phpCNF (phpScaleM d N)) ++
    depthSepPadClauses (phpScaleM d N) N).eval a) = false
  dsimp only [CNF.eval]
  rw [List.all_append, Bool.and_eq_false_iff]
  left
  dsimp only [Assignment, depthSepVarCount] at a
  change (liftCNF (Fin.castAdd N) (phpCNF (phpScaleM d N))).eval a = false
  rw [liftCNF_eval]
  exact phpCNF_unsat (phpScaleM d N) _

/-- Exact `cnfSize` of `depthSepPadClauses m N`: equals `2 * N`. -/
theorem cnfSize_depthSepPadClauses (m N : Nat) : cnfSize (depthSepPadClauses m N) = 2 * N := by
  have h : ∀ xs : List (Fin N),
      cnfSize (xs.map fun i => ([⟨⟨(m + 1) * m + i.val, by omega⟩, true⟩] : Clause ((m + 1) * m + N))) =
        2 * xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        rw [List.map_cons]
        dsimp only [cnfSize]
        rw [List.length_singleton, ih, List.length_cons]
        omega
  dsimp only [depthSepPadClauses]
  rw [h, List.length_finRange]

/-- **Linear CNF Size & Variable Count of `depthSepCNF d N`:**
for every `d, N : Nat`, `cnfSize (depthSepCNF d N) ≤ 3 * N + 25` and
`depthSepVarCount d N ≤ 2 * N + 2`. -/
theorem depthSepCNF_size_poly (d N : Nat) :
    cnfSize (depthSepCNF d N) ≤ 3 * N + 25 ∧ depthSepVarCount d N ≤ 2 * N + 2 := by
  have hm_bounds : (phpScaleM d N + 1) * phpScaleM d N ≤ N + 2 ∧
      cnfSize (phpCNF (phpScaleM d N)) ≤ N + 25 := by
    obtain ⟨hsp, _⟩ := phpScaleB_spec d N
    by_cases h4 : 4 ≤ phpScaleB d N
    · have hm_eq : phpScaleM d N = (phpScaleB d N) ^ (2 * sepExp d) - 1 := by
        dsimp only [phpScaleM]; exact ite_eq_left_iff.mpr fun hn => absurd h4 hn
      rw [hm_eq]
      rcases hsp with hz | ⟨_, hbud⟩
      · omega
      · let B := phpScaleB d N
        let E := sepExp d
        have hE1 : 1 ≤ E := Nat.pow_pos (show 0 < 5 by omega)
        have hpow_pos : 1 ≤ B ^ (2 * E) := Nat.one_le_pow _ _ (by omega)
        have hm1 : B ^ (2 * E) - 1 + 1 = B ^ (2 * E) := by omega
        have hmle : B ^ (2 * E) - 1 ≤ B ^ (2 * E) := Nat.sub_le _ _
        have hvar : (B ^ (2 * E) - 1 + 1) * (B ^ (2 * E) - 1) ≤ (B ^ (2 * E)) ^ 2 := by
          rw [hm1, Nat.pow_two]; exact Nat.mul_le_mul_left _ hmle
        have hcsz : cnfSize (phpCNF (B ^ (2 * E) - 1)) ≤ 32 * (B ^ (2 * E)) ^ 3 := by
          have h0 := cnfSize_phpCNF_le (B ^ (2 * E) - 1)
          have h1 : B ^ (2 * E) - 1 + 2 ≤ 2 * B ^ (2 * E) := by omega
          have h2 : 4 * (B ^ (2 * E) - 1 + 2) ^ 3 ≤ 4 * (2 * B ^ (2 * E)) ^ 3 :=
            Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 3)
          rw [Nat.mul_pow] at h2
          omega
        have h32_le : 32 * (B ^ (2 * E)) ^ 3 ≤ phpScaleBudget d B := by
          dsimp only [phpScaleBudget, B, E]
          have h4_le : 32 ≤ 4 ^ (6 * E * B + 16) := by
            have := Nat.pow_le_pow_right (show 0 < 4 by omega) (show 3 ≤ 6 * E * B + 16 by omega)
            omega
          have hp_le : (B ^ (2 * E)) ^ 3 ≤ (B ^ (2 * E)) ^ (6 * E * B + 16) :=
            Nat.pow_le_pow_right hpow_pos (by omega)
          rw [Nat.mul_pow]
          exact Nat.mul_le_mul h4_le hp_le
        have h2_le : (B ^ (2 * E)) ^ 2 ≤ 32 * (B ^ (2 * E)) ^ 3 := by
          have := Nat.pow_le_pow_right hpow_pos (show 2 ≤ 3 by omega)
          omega
        have hbud' : phpScaleBudget d B ≤ N := hbud
        exact ⟨Nat.le_trans hvar (Nat.le_trans h2_le (Nat.le_trans h32_le (Nat.le_trans hbud'
            (Nat.le_add_right _ _)))),
          Nat.le_trans hcsz (Nat.le_trans h32_le (Nat.le_trans hbud' (Nat.le_add_right _ _)))⟩
    · have hm_eq : phpScaleM d N = 1 := by
        dsimp only [phpScaleM]; exact ite_eq_right_iff.mpr fun hc => absurd hc h4
      rw [hm_eq]
      have hphp1 : cnfSize (phpCNF 1) ≤ 25 := by decide
      omega
  dsimp only [depthSepCNF, depthSepVarCount]
  rw [cnfSize_append, cnfSize_liftCNF, cnfSize_depthSepPadClauses]
  omega

/-- **Linear-Size Depth-`sepTargetDepth d` Upper Bound on `depthSepCNF d N`
(`ac0Frege_depthSepCNF_poly_ub`):**
for every `d, N : Nat`, `depthSepCNF d N` has an explicit `AC⁰`-Frege refutation of depth
`sepTargetDepth d` and symbol size at most `N + 8 ^ 22` (hence `≤ 2 ^ 66 * (N + 2)`). -/
theorem ac0Frege_depthSepCNF_poly_ub (d N : Nat) :
    ∃ π : AC0FregeRefutation (depthSepCNF d N) (sepTargetDepth d),
      π.symbolSize ≤ N + 8 ^ 22 := by
  have hBase : ∃ π₀ : AC0FregeRefutation (phpCNF (phpScaleM d N)) (sepTargetDepth d),
      π₀.symbolSize ≤ N + 8 ^ 22 := by
    obtain ⟨hsp, _⟩ := phpScaleB_spec d N
    by_cases h4 : 4 ≤ phpScaleB d N
    · have hm_eq : phpScaleM d N = (phpScaleB d N) ^ (2 * sepExp d) - 1 := by
        dsimp only [phpScaleM]; exact ite_eq_left_iff.mpr fun hn => absurd h4 hn
      rw [hm_eq]
      rcases hsp with hz | ⟨_, hbud⟩
      · omega
      · have hE1 : 1 ≤ sepExp d := Nat.pow_pos (show 0 < 5 by omega)
        have hpow_pos : 1 ≤ (phpScaleB d N) ^ (2 * sepExp d) := Nat.one_le_pow _ _ (by omega)
        obtain ⟨π, hπ⟩ := ac0Frege_php_depth_subexp_ub (2 * sepExp d) (phpScaleB d N)
          ((phpScaleB d N) ^ (2 * sepExp d) - 1) (by omega) (by omega) (by omega)
        have hdep_eq : 2 * (2 * sepExp d) + 1 = sepTargetDepth d := by
          dsimp only [sepTargetDepth]; omega
        let π' : AC0FregeRefutation (phpCNF ((phpScaleB d N) ^ (2 * sepExp d) - 1))
            (sepTargetDepth d) :=
          { steps := π.steps
            valid := π.valid
            nonempty := π.nonempty
            last_eq := π.last_eq
            depth_le := by rw [← hdep_eq]; exact π.depth_le
            no_xor := π.no_xor }
        have hπ_bd : π'.symbolSize ≤ phpScaleBudget d (phpScaleB d N) := by
          dsimp only [phpScaleBudget]
          rw [show 6 * sepExp d = 3 * (2 * sepExp d) by omega]
          exact hπ
        refine ⟨π', Nat.le_trans hπ_bd (Nat.le_trans hbud (Nat.le_add_right _ _))⟩
    · have hm_eq : phpScaleM d N = 1 := by
        dsimp only [phpScaleM]; exact ite_eq_right_iff.mpr fun hc => absurd hc h4
      rw [hm_eq]
      obtain ⟨π, hπ⟩ := ac0Frege_php_depth_subexp_ub 1 2 1 (by omega) (by omega) (by decide)
      have hdep_le : 2 * 1 + 1 ≤ sepTargetDepth d := by
        have := (lt_sepTargetDepth d).2; omega
      let π' : AC0FregeRefutation (phpCNF 1) (sepTargetDepth d) :=
        { steps := π.steps
          valid := π.valid
          nonempty := π.nonempty
          last_eq := π.last_eq
          depth_le := Nat.le_trans π.depth_le hdep_le
          no_xor := π.no_xor }
      have h8eq : (4 * 2 ^ 1) ^ (3 * 1 * 2 + 16) = 8 ^ 22 := rfl
      refine ⟨π', Nat.le_trans hπ ?_⟩
      rw [h8eq]; omega
  obtain ⟨π₀, hπ₀⟩ := hBase
  obtain ⟨π', hπ'⟩ := ac0Frege_lift_refutation (cnf' := depthSepCNF d N) (Fin.castAdd N)
    (fun c hc => List.mem_append_left _ (List.mem_map_of_mem hc)) π₀
  exact ⟨π', hπ'.symm ▸ hπ₀⟩

/-- `PSimulates`-style polynomial upper bound on `depthSepCNF d N` inside
`ac0PKFregeSystem (sepTargetDepth d)`. -/
theorem ac0Frege_depthSepCNF_pk_ub (d N : Nat) :
    ∃ π : (ac0PKFregeSystem (sepTargetDepth d)).Proof (depthSepCNF d N),
      (ac0PKFregeSystem (sepTargetDepth d)).size π ≤ 2 ^ 66 * (N + 2) := by
  obtain ⟨π, hπ⟩ := ac0Frege_depthSepCNF_poly_ub d N
  refine ⟨π, Nat.le_trans hπ ?_⟩
  have h8 : 8 ^ 22 ≤ 2 ^ 66 := by decide
  omega

end PNP.SipserDepthPHPUpperBound
