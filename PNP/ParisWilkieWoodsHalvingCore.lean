/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE for details.
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import PNP.WeakPigeonholeCompositionCore

/-!
# Paris–Wilkie–Woods / Maciel–Pitassi–Woods Halving Compiler Core

This core module implements Stage A (`AC⁰` domain doubling over depth-`2` positive DNFs) and
the `Res(k)` cut/pairing primitives supporting `PNP.ParisWilkieWoodsHalvingCompiler`:

## External Prior-Art Attribution

- External open-source formalizations such as `cslib-community/cslib-frontier`
  (`CslibFrontier/Logics/Propositional/Pigeonhole/Variants.lean`,
  `CslibFrontier/Logics/Propositional/Algebraic/FunctionalPigeonhole.lean`) and
  `open-goat/pequalnp-proofs` (`ProofComplexity/Helpers/WeakPhpBase.lean`,
  `ProofComplexity/Helpers/SmallPhpLin.lean`) formalize PHP variants, basic weak-PHP base clauses,
  and small linear/semantic PHP bounds in Lean 4 / Mathlib.
- All proof-complexity compilers in this module—specifically the depth-`≤ 4` positive-DNF
  `iterDoubleRel` domain-doubling pipeline, the `Res(⌈log₂ n⌉ + 2)` recursive domain-preserving
  halving refutation `pww_wphpSq_resLog` on `wphpSurplusCNF (n * n) n`, the general index-aligned
  `AC0FregeDerivation` substitution compiler `substAC0Derivation`, and the resulting depth-`4`
  quasi-polynomial `2^{O((log n)²)}` refutations of `wphpSurplusCNF (2 * n) n`—are new formalizations
  developed in this file on top of `PNP.WeakPigeonholeCompositionCore`, `PNP.ResKCoreAndHierarchy`,
  `PNP.ParisWilkieAC0FregeIndependence`, and `PNP.SipserDepthTautologies`.

## Main Components

1. **Depth-`≤ 4` `AC⁰` Positive-DNF Composition & `r`-Round Domain Doubling (Stage A):**
   - `composePosDNFRel_totality_ac0`, `stepDoublePosDNFRel_totality_ac0`, and
     `stepDoublePosDNFRel_injectivity_ac0` preserve flattened depth-`2` positive-DNF totality and
     injectivity at fixed alternation depth.
   - `iterDoubleRel n r : PosDNFRel (2 * n * n) (2 ^ r * (2 * n)) n` composes `basePosDNFRel (2 * n) n`
     over `r` rounds (`r = ceilLog2 n`), reaching domain `≥ n * n` with conjunction width
     `≤ r + 1` and `≤ n ^ r` terms per entry, and `ac0_iterDouble_subst_hyps` derives all
     substituted `wphpSurplusCNF (n * n) n` clauses from `wphpSurplusCNF (2 * n) n` at depth `≤ 4`
     and size `2^{O((log n)²)}`.

2. **Paris–Wilkie–Woods `Res(⌈log₂ n⌉ + 2)` Halving Refutation on `WPHP_{n², n}` (Stage B):**
   - `pww_wphpSq_resLog` recursively halves the codomain `[m]` at every level while keeping the
     domain `[n]` fixed, deriving a `ResKProof (ceilLog2 n + 2) (wphpSurplusCNF (n * n) n)` of
     symbol size `2^{O((log n)²)}`, then compiles via `resK_to_ac0Frege` to a depth-`1`
     `AC0FregeRefutation (wphpSurplusCNF (n * n) n) 1` (`pww_wphpSq_depth1`).

3. **Constant-Depth Formula-Substitution Compiler (Stage C):**
   - `substAC0Derivation` substitutes variables in any `AC0FregeDerivation cnf₁ d₁ target` with
     depth-`≤ d₂` formulas given a pre-derivation of the substituted clauses of `cnf₁`, lifting
     `pww_wphpSq_depth1` via `ac0_iterDouble_subst_hyps` to a depth-`4` quasi-polynomial
     `AC0FregeRefutation (wphpSurplusCNF (2 * n) n) 4`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ParisWilkieWoodsHalvingCore

open PNP.PigeonholeTreeResolution
open PNP.FiniteSearch
open PNP.AC02FregeWRPBarrier
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SipserDepthTautologies
open PNP.ResKCoreAndHierarchy
open PNP.AC0FregeDepthHierarchyAtlas
open PNP.WeakPigeonholeComposition
open PNP.BussPudlakLiarGame (ceilLog2 le_two_pow_ceilLog2 two_pow_ceilLog2_le ceilLog2_mono)

/-! ## Section 1: `AC⁰` Positive-DNF Composition & `r`-Round Doubling (Stage A) -/

/-- Equivalence between `AC02Formula.depth.maxDepth fs ≤ d` and bounded depth of all elements. -/
theorem pww_ac0MaxDepth_le_iff {N : Nat} :
    ∀ (fs : List (AC02Formula N)) (d : Nat),
      AC02Formula.depth.maxDepth fs ≤ d ↔ ∀ f ∈ fs, f.depth ≤ d
  | [], _ => ⟨(fun _ _ h => by cases h), (fun _ => Nat.zero_le _)⟩
  | f :: fs, d => by
      dsimp only [AC02Formula.depth.maxDepth]
      rw [Nat.max_le, pww_ac0MaxDepth_le_iff fs d]
      constructor
      · intro ⟨hf, hfs⟩ x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hf
        · exact hfs x hx'
      · intro h
        exact ⟨h f List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem f hx)⟩

/-- Equivalence between `AC0Sequent.depth ≤ d` and bounded depth of all LHS/RHS formulas. -/
theorem pww_ac0Seq_depth_le_iff {N : Nat} (S : AC0Sequent N) (d : Nat) :
    S.depth ≤ d ↔ (∀ φ ∈ S.lhs, φ.depth ≤ d) ∧ (∀ ψ ∈ S.rhs, ψ.depth ≤ d) := by
  dsimp only [AC0Sequent.depth]
  rw [Nat.max_le, pww_ac0MaxDepth_le_iff, pww_ac0MaxDepth_le_iff]

/-- Uniform sum-size bound for lists of `AC02Formula`. -/
theorem pww_ac0SumSize_le_of {N : Nat} :
    ∀ (fs : List (AC02Formula N)) (M : Nat),
      (∀ f ∈ fs, f.size ≤ M) → AC02Formula.size.sumSize fs ≤ fs.length * M
  | [], _, _ => by simp [AC02Formula.size.sumSize]
  | f :: fs, M, hall => by
      have hf := hall f List.mem_cons_self
      have hfs := pww_ac0SumSize_le_of fs M (fun g hg => hall g (List.mem_cons_of_mem f hg))
      dsimp only [AC02Formula.size.sumSize, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem posConj_mem_getD {N : Nat} (t : PosConj N) (k : Nat) (hk : k < t.length) :
    (t.map AC02Formula.var).getD k (.const false) = .var t[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  simp

private theorem posDNFToAC02_getD {N : Nat} (ts : PosDNF N) (k : Nat) (hk : k < ts.length) :
    (ts.map posConjToAC02).getD k (.const false) = posConjToAC02 ts[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]
  simp

private theorem mem_idx_of_mem {N : Nat} (xs : List (Fin N)) (v : Fin N) (hv : v ∈ xs) :
    ∃ k : Nat, ∃ hk : k < xs.length, xs[k] = v := by
  induction xs with
  | nil => cases hv
  | cons x xs ih =>
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact ⟨0, Nat.succ_pos _, rfl⟩
      · obtain ⟨k, hk, heq⟩ := ih hv'
        exact ⟨k + 1, Nat.succ_lt_succ hk, heq⟩

private theorem mem_idx_of_mem_posConj {N : Nat} (xs : PosDNF N) (t : PosConj N) (ht : t ∈ xs) :
    ∃ k : Nat, ∃ hk : k < xs.length, xs[k] = t := by
  induction xs with
  | nil => cases ht
  | cons x xs ih =>
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨0, Nat.succ_pos _, rfl⟩
      · obtain ⟨k, hk, heq⟩ := ih ht'
        exact ⟨k + 1, Nat.succ_lt_succ hk, heq⟩

private theorem ac0_var_in_posConj {N d w : Nat} {cnf : CNF N} {avail : List (AC0Sequent N)}
    (hd : 1 ≤ d) (t₀ : PosConj N) (k : Nat) (hk : k < t₀.length) (extra : AC02Formula N)
    (hex_nx : extra.hasNoXor = true) (hex_d : extra.depth ≤ d)
    (hw : (posConjToAC02 t₀).size + extra.size + 4 ≤ w) :
    AC0Derives cnf d avail w ⟨[posConjToAC02 t₀, extra], [.var t₀[k]]⟩ 3 := by
  let x := t₀[k]
  have hw4 : 4 ≤ w := by
    have h1 : 1 ≤ (posConjToAC02 t₀).size := by rw [posConjToAC02_size]; omega
    omega
  have hax : AC0Derives cnf d avail w ⟨[.var x], [.var x]⟩ 1 :=
    AC0Derives.ax (.var x) rfl
      (by rw [pww_ac0Seq_depth_le_iff]; exact ⟨fun _ h => by obtain rfl := List.mem_singleton.mp h; exact Nat.zero_le _,
          fun _ h => by obtain rfl := List.mem_singleton.mp h; exact Nat.zero_le _⟩)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          have hv : (AC02Formula.var x).size = 1 := rfl
          omega)
  have hsw : AC0Derives cnf d (⟨[.var x], [.var x]⟩ :: avail) w ⟨[.var x, extra], [.var x]⟩ 1 :=
    AC0Derives.struct_of_avail ⟨[.var x], [.var x]⟩ List.mem_cons_self [.var x, extra] [.var x]
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact List.mem_cons_self)
      (fun _ hf => hf)
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h
        · rfl
        · obtain rfl := List.mem_singleton.mp h; exact hex_nx)
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rfl)
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => by
            obtain rfl := List.mem_singleton.mp h; exact Nat.zero_le _⟩
          rcases List.mem_cons.mp hf with rfl | h
          · exact Nat.zero_le _
          · obtain rfl := List.mem_singleton.mp h; exact hex_d)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          have hv : (AC02Formula.var x).size = 1 := rfl
          have h1 : 1 ≤ (posConjToAC02 t₀).size := by rw [posConjToAC02_size]; omega
          omega)
  have handL : AC0Derives cnf d (⟨[.var x, extra], [.var x]⟩ :: avail) w
      ⟨[posConjToAC02 t₀, extra], [.var x]⟩ 1 :=
    AC0Derives.andL_of_avail k (t₀.map .var) [extra] [.var x]
      (by rw [List.length_map]; exact hk)
      (fun f hf => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf; rfl)
      (by rw [posConj_mem_getD t₀ k hk]; exact List.mem_cons_self)
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => by
            obtain rfl := List.mem_singleton.mp h; exact Nat.zero_le _⟩
          rcases List.mem_cons.mp hf with rfl | h
          · exact Nat.le_trans (posConjToAC02_depth_le t₀) hd
          · obtain rfl := List.mem_singleton.mp h; exact hex_d)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          have hv : (AC02Formula.var x).size = 1 := rfl
          have ht : (AC02Formula.andList (t₀.map AC02Formula.var)).size = (posConjToAC02 t₀).size := rfl
          omega)
  exact (AC0DerivesL.chain (AC0DerivesL.chain hax hsw) handL).steps_le (by omega)

/-- Derive `⟨[posConjToAC02 t₁, posConjToAC02 t₂], [posConjToAC02 (t₁ ++ t₂)]⟩` at depth `≤ d`
(`1 ≤ d`) in `≤ 4 * (t₁.length + t₂.length) + 1` steps. -/
theorem ac0_posConj_append_intro {N d w : Nat} {cnf : CNF N} {avail : List (AC0Sequent N)}
    (hd : 1 ≤ d) (t₁ t₂ : PosConj N)
    (hw : 2 * ((posConjToAC02 t₁).size + (posConjToAC02 t₂).size) + 4 ≤ w) :
    AC0Derives cnf d avail w
      ⟨[posConjToAC02 t₁, posConjToAC02 t₂], [posConjToAC02 (t₁ ++ t₂)]⟩
      (4 * (t₁.length + t₂.length) + 1) := by
  have hmem : ∀ v ∈ t₁ ++ t₂,
      AC0Derives cnf d avail w ⟨[posConjToAC02 t₁, posConjToAC02 t₂], [.var v]⟩ 4 := by
    intro v hv
    rcases List.mem_append.mp hv with hv1 | hv2
    · obtain ⟨k, hk, rfl⟩ := mem_idx_of_mem t₁ v hv1
      exact (ac0_var_in_posConj (w := w) hd t₁ k hk (posConjToAC02 t₂)
        (posConjToAC02_hasNoXor t₂) (Nat.le_trans (posConjToAC02_depth_le t₂) hd)
        (by omega)).steps_le (by omega)
    · obtain ⟨k, hk, rfl⟩ := mem_idx_of_mem t₂ v hv2
      have h1 : AC0Derives cnf d avail w
          ⟨[posConjToAC02 t₂, posConjToAC02 t₁], [.var t₂[k]]⟩ 3 :=
        ac0_var_in_posConj hd t₂ k hk (posConjToAC02 t₁)
          (posConjToAC02_hasNoXor t₁) (Nat.le_trans (posConjToAC02_depth_le t₁) hd)
          (by omega)
      have hsw : AC0Derives cnf d
          (⟨[posConjToAC02 t₂, posConjToAC02 t₁], [.var t₂[k]]⟩ :: avail) w
          ⟨[posConjToAC02 t₁, posConjToAC02 t₂], [.var t₂[k]]⟩ 1 :=
        AC0Derives.struct_of_avail ⟨[posConjToAC02 t₂, posConjToAC02 t₁], [.var t₂[k]]⟩
          List.mem_cons_self [posConjToAC02 t₁, posConjToAC02 t₂] [.var t₂[k]]
          (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self)
          (fun _ hf => hf)
          (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h
            · exact posConjToAC02_hasNoXor t₁
            · obtain rfl := List.mem_singleton.mp h; exact posConjToAC02_hasNoXor t₂)
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rfl)
          (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => by
                obtain rfl := List.mem_singleton.mp h; exact Nat.zero_le _⟩
              rcases List.mem_cons.mp hf with rfl | h
              · exact Nat.le_trans (posConjToAC02_depth_le t₁) hd
              · obtain rfl := List.mem_singleton.mp h; exact Nat.le_trans (posConjToAC02_depth_le t₂) hd)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
              have hv : (AC02Formula.var t₂[k]).size = 1 := rfl
              omega)
      exact (AC0DerivesL.chain h1 hsw).steps_le (by omega)
  let seqs := (t₁ ++ t₂).map fun v =>
    (⟨[posConjToAC02 t₁, posConjToAC02 t₂], [.var v]⟩ : AC0Sequent N)
  have hall : AC0DerivesL cnf d avail w seqs ((t₁ ++ t₂).length * 4) :=
    AC0DerivesL.map (t₁ ++ t₂) _ 4 (fun v hv => hmem v hv)
  have handR : AC0Derives cnf d (seqs ++ avail) w
      ⟨[posConjToAC02 t₁, posConjToAC02 t₂], [posConjToAC02 (t₁ ++ t₂)]⟩ 1 :=
    AC0Derives.andR_of_avail ((t₁ ++ t₂).map .var) [posConjToAC02 t₁, posConjToAC02 t₂] []
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h
        · exact posConjToAC02_hasNoXor t₁
        · obtain rfl := List.mem_singleton.mp h; exact posConjToAC02_hasNoXor t₂)
      (fun _ h => by cases h)
      (fun f hf => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hf
        exact List.mem_append_left _ (List.mem_map_of_mem hv))
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
          · rcases List.mem_cons.mp hf with rfl | h
            · exact Nat.le_trans (posConjToAC02_depth_le t₁) hd
            · obtain rfl := List.mem_singleton.mp h; exact Nat.le_trans (posConjToAC02_depth_le t₂) hd
          · obtain rfl := List.mem_singleton.mp hf; exact Nat.le_trans (posConjToAC02_depth_le _) hd)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          have hs1 := posConjToAC02_size t₁
          have hs2 := posConjToAC02_size t₂
          have hs12 : (AC02Formula.andList ((t₁ ++ t₂).map AC02Formula.var)).size =
              (t₁ ++ t₂).length + 1 := posConjToAC02_size (t₁ ++ t₂)
          rw [List.length_append] at hs12
          omega)
  refine (AC0DerivesL.chain hall handR).steps_le ?_
  rw [List.length_append, Nat.mul_comm]

/-- Project a sub-conjunction `t` from a larger conjunction `t₀` (`∀ v ∈ t, v ∈ t₀`) at depth `≤ d`
(`1 ≤ d`) in `≤ 2 * t.length + 1` steps. -/
theorem ac0_posConj_sub_proj {N d w : Nat} {cnf : CNF N} {avail : List (AC0Sequent N)}
    (hd : 1 ≤ d) (t₀ t : PosConj N) (hsub : ∀ v ∈ t, v ∈ t₀)
    (hw : (posConjToAC02 t₀).size + (posConjToAC02 t).size + 4 ≤ w) :
    AC0Derives cnf d avail w ⟨[posConjToAC02 t₀], [posConjToAC02 t]⟩ (2 * t.length + 1) := by
  have hmem : ∀ v ∈ t, AC0Derives cnf d avail w ⟨[posConjToAC02 t₀], [.var v]⟩ 2 := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := mem_idx_of_mem t₀ v (hsub v hv)
    have hax : AC0Derives cnf d avail w ⟨[.var t₀[k]], [.var t₀[k]]⟩ 1 :=
      AC0Derives.ax (.var t₀[k]) rfl
        (by rw [pww_ac0Seq_depth_le_iff]
            exact ⟨fun _ h => by obtain rfl := List.mem_singleton.mp h; exact Nat.zero_le _,
            fun _ h => by obtain rfl := List.mem_singleton.mp h; exact Nat.zero_le _⟩)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            have hv : (AC02Formula.var t₀[k]).size = 1 := rfl
            have h1 : 1 ≤ (posConjToAC02 t₀).size := by rw [posConjToAC02_size]; omega
            have h2 : 1 ≤ (posConjToAC02 t).size := by rw [posConjToAC02_size]; omega
            omega)
    have handL : AC0Derives cnf d (⟨[.var t₀[k]], [.var t₀[k]]⟩ :: avail) w
        ⟨[posConjToAC02 t₀], [.var t₀[k]]⟩ 1 :=
      AC0Derives.andL_of_avail k (t₀.map .var) [] [.var t₀[k]]
        (by rw [List.length_map]; exact hk)
        (fun f hf => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf; rfl)
        (by rw [posConj_mem_getD t₀ k hk]; exact List.mem_cons_self)
        (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => by
              obtain rfl := List.mem_singleton.mp h; exact Nat.zero_le _⟩
            obtain rfl := List.mem_singleton.mp hf
            exact Nat.le_trans (posConjToAC02_depth_le t₀) hd)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            have hv : (AC02Formula.var t₀[k]).size = 1 := rfl
            have ht : (AC02Formula.andList (t₀.map AC02Formula.var)).size = (posConjToAC02 t₀).size := rfl
            omega)
    exact (AC0DerivesL.chain hax handL).steps_le (by omega)
  let seqs := t.map fun v => (⟨[posConjToAC02 t₀], [.var v]⟩ : AC0Sequent N)
  have hall : AC0DerivesL cnf d avail w seqs (t.length * 2) :=
    AC0DerivesL.map t _ 2 (fun v hv => hmem v hv)
  have handR : AC0Derives cnf d (seqs ++ avail) w ⟨[posConjToAC02 t₀], [posConjToAC02 t]⟩ 1 :=
    AC0Derives.andR_of_avail (t.map .var) [posConjToAC02 t₀] []
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact posConjToAC02_hasNoXor t₀)
      (fun _ h => by cases h)
      (fun f hf => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hf
        exact List.mem_append_left _ (List.mem_map_of_mem hv))
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
          · obtain rfl := List.mem_singleton.mp hf; exact Nat.le_trans (posConjToAC02_depth_le t₀) hd
          · obtain rfl := List.mem_singleton.mp hf; exact Nat.le_trans (posConjToAC02_depth_le t) hd)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          have ht : (AC02Formula.andList (t.map AC02Formula.var)).size = (posConjToAC02 t).size := rfl
          omega)
  refine (AC0DerivesL.chain hall handR).steps_le ?_
  rw [Nat.mul_comm]

/-- Uniform size ceiling covering `R₁`, `R₂`, and `composePosDNFRel R₁ R₂` totality sequents. -/
def composeAC0SizeCap (B C L₁ L₂ W₁ W₂ : Nat) : Nat :=
  ((C + 1) * (B * (L₁ + 1) * (L₂ + 1) + 1) + B * (L₁ + 1) + C * (L₂ + 1) + 4) * (W₁ + W₂ + 2) + 8

private theorem composeAC0SizeCap_le_helpers (B C L₁ L₂ W₁ W₂ : Nat) :
    let U := W₁ + W₂ + 2
    let M := composeAC0SizeCap B C L₁ L₂ W₁ W₂
    (2 ≤ U) ∧ (U ≤ M) ∧
    (C * (B * L₁ * L₂ * U + 1) + 1 ≤ M) ∧
    (B * (L₁ * U + 1) + 1 ≤ M) ∧
    (C * (L₂ * U + 1) + 1 ≤ M) ∧
    (B * L₁ * L₂ * U + 1 ≤ M) := by
  intro U M
  have hU2 : 2 ≤ U := by dsimp only [U]; omega
  have hU_M : U ≤ M := by
    dsimp only [M, composeAC0SizeCap, U]
    have h1 : 1 ≤ (C + 1) * (B * (L₁ + 1) * (L₂ + 1) + 1) + B * (L₁ + 1) + C * (L₂ + 1) + 4 := by
      omega
    have h2 := Nat.mul_le_mul_right U h1
    rw [Nat.one_mul] at h2
    dsimp only [U] at h2
    omega
  have hM_eq : M = (C + 1) * (B * (L₁ + 1) * (L₂ + 1) + 1) * U +
      B * (L₁ + 1) * U + C * (L₂ + 1) * U + 4 * U + 8 := by
    dsimp only [M, composeAC0SizeCap, U]
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have hQ_M : C * (B * L₁ * L₂ * U + 1) + 1 ≤ M := by
    have hCU : C ≤ C * U := Nat.le_mul_of_pos_right C (by omega)
    have hadd : B * L₁ * L₂ ≤ B * (L₁ + 1) * (L₂ + 1) := by
      have h1 : B * L₁ ≤ B * (L₁ + 1) := Nat.mul_le_mul_left B (Nat.le_succ _)
      exact Nat.mul_le_mul h1 (Nat.le_succ _)
    have hmul : C * (B * L₁ * L₂) * U + C * U = C * (B * L₁ * L₂ + 1) * U := by
      calc C * (B * L₁ * L₂) * U + C * U
          = (C * (B * L₁ * L₂) + C) * U := (Nat.add_mul _ _ _).symm
        _ = (C * (B * L₁ * L₂) + C * 1) * U := by rw [Nat.mul_one]
        _ = C * (B * L₁ * L₂ + 1) * U := by rw [← Nat.mul_add]
    have hC_step : C * (B * L₁ * L₂ + 1) * U ≤ (C + 1) * (B * (L₁ + 1) * (L₂ + 1) + 1) * U :=
      Nat.mul_le_mul_right U (Nat.mul_le_mul (Nat.le_succ C) (Nat.add_le_add_right hadd 1))
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
    omega
  have hT1_M : B * (L₁ * U + 1) + 1 ≤ M := by
    have hBU : B ≤ B * U := Nat.le_mul_of_pos_right B (by omega)
    have heq : B * L₁ * U + B * U = B * (L₁ + 1) * U := by
      calc B * L₁ * U + B * U = (B * L₁ + B * 1) * U := by rw [Nat.mul_one, Nat.add_mul]
        _ = B * (L₁ + 1) * U := by rw [← Nat.mul_add]
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
    omega
  have hT2_M : C * (L₂ * U + 1) + 1 ≤ M := by
    have hCU : C ≤ C * U := Nat.le_mul_of_pos_right C (by omega)
    have heq : C * L₂ * U + C * U = C * (L₂ + 1) * U := by
      calc C * L₂ * U + C * U = (C * L₂ + C * 1) * U := by rw [Nat.mul_one, Nat.add_mul]
        _ = C * (L₂ + 1) * U := by rw [← Nat.mul_add]
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
    omega
  have hQj_M : B * L₁ * L₂ * U + 1 ≤ M := by
    have hadd : B * L₁ * L₂ ≤ B * (L₁ + 1) * (L₂ + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left B (Nat.le_succ _)) (Nat.le_succ _)
    have h1 : B * L₁ * L₂ * U ≤ (C + 1) * (B * (L₁ + 1) * (L₂ + 1) + 1) * U := by
      refine Nat.mul_le_mul_right U ?_
      calc B * L₁ * L₂ ≤ 1 * (B * (L₁ + 1) * (L₂ + 1) + 1) := by rw [Nat.one_mul]; omega
        _ ≤ (C + 1) * (B * (L₁ + 1) * (L₂ + 1) + 1) := Nat.mul_le_mul_right _ (Nat.succ_pos C)
    omega
  exact ⟨hU2, hU_M, hQ_M, hT1_M, hT2_M, hQj_M⟩

private theorem compose_width_at_u {N A B C W₁ W₂ : Nat}
    {R₁ : PosDNFRel N A B} {R₂ : PosDNFRel N B C} {u : Fin A}
    (h1 : ∀ v, ∀ t ∈ R₁ u v, t.length ≤ W₁)
    (h2 : ∀ v j, ∀ s ∈ R₂ v j, s.length ≤ W₂)
    (j : Fin C) {t : PosConj N} (ht : t ∈ composePosDNFRel R₁ R₂ u j) :
    t.length ≤ W₁ + W₂ := by
  obtain ⟨v, _, htv⟩ := List.mem_flatMap.mp ht
  obtain ⟨t₁, ht₁, hts⟩ := List.mem_flatMap.mp htv
  obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hts
  rw [List.length_append]
  exact Nat.add_le_add (h1 v t₁ ht₁) (h2 v j t₂ ht₂)

private theorem compose_length_at_u {N A B C L₁ L₂ : Nat}
    {R₁ : PosDNFRel N A B} {R₂ : PosDNFRel N B C} {u : Fin A}
    (h1 : ∀ v, (R₁ u v).length ≤ L₁) (h2 : ∀ v j, (R₂ v j).length ≤ L₂)
    (j : Fin C) :
    (composePosDNFRel R₁ R₂ u j).length ≤ B * L₁ * L₂ := by
  dsimp only [composePosDNFRel]
  refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange B) _ (L₁ * L₂) fun v _ => ?_) ?_
  · refine Nat.le_trans (wphp_flatMap_length_le_of (R₁ u v) _ L₂ fun t₁ _ => ?_) ?_
    · rw [List.length_map]; exact h2 v j
    · exact Nat.mul_le_mul_right L₂ (h1 v)
  · rw [List.length_finRange, Nat.mul_assoc]

/-- Depth-`≤ 3` `AC⁰`-Frege totality preservation for flattened positive-DNF composition
`composePosDNFRel R₁ R₂`: preserves depth `≤ d` (`3 ≤ d`). -/
theorem composePosDNFRel_totality_ac0 {N A B C d w W₁ W₂ L₁ L₂ : Nat} {cnf : CNF N}
    {avail : List (AC0Sequent N)}
    (R₁ : PosDNFRel N A B) (R₂ : PosDNFRel N B C) (u : Fin A)
    (hd : 3 ≤ d)
    (hR1_w : ∀ v, ∀ t ∈ R₁ u v, t.length ≤ W₁)
    (hR1_len : ∀ v, (R₁ u v).length ≤ L₁)
    (hR2_w : ∀ v j, ∀ s ∈ R₂ v j, s.length ≤ W₂)
    (hR2_len : ∀ v j, (R₂ v j).length ≤ L₂)
    (hw : 4 * composeAC0SizeCap B C L₁ L₂ W₁ W₂ ≤ w)
    (htot₁ : ac0RelTotality R₁.toAC0Rel u ∈ avail)
    (htot₂ : ∀ v : Fin B, ac0RelTotality R₂.toAC0Rel v ∈ avail) :
    AC0Derives cnf d avail w (ac0RelTotality (composePosDNFRel R₁ R₂).toAC0Rel u)
      (B * (L₁ * (C * (L₂ * (4 * (W₁ + W₂) + 4) + 1) + 3) + 1) + 3) := by
  let Q := composePosDNFRel R₁ R₂
  let totQ : AC02Formula N := .orList ((List.finRange C).map (Q.toAC0Rel u))
  let M := composeAC0SizeCap B C L₁ L₂ W₁ W₂
  obtain ⟨hU2, hU_M, hQM, hT1M, hT2M, hQjM⟩ := composeAC0SizeCap_le_helpers B C L₁ L₂ W₁ W₂
  have hM1 : 1 ≤ M := by omega
  have h4M : 4 * M ≤ w := hw
  have hR1c_sz : ∀ v, ∀ t ∈ R₁ u v, (posConjToAC02 t).size ≤ M := fun v t ht => by
    rw [posConjToAC02_size]; have := hR1_w v t ht; omega
  have hR2c_sz : ∀ v j, ∀ s ∈ R₂ v j, (posConjToAC02 s).size ≤ M := fun v j s hs => by
    rw [posConjToAC02_size]; have := hR2_w v j s hs; omega
  have hQ_sz : ∀ j : Fin C, (Q.toAC0Rel u j).size ≤ M := fun j => by
    dsimp only [Q, PosDNFRel.toAC0Rel]
    have h1 := posDNFToAC02_size_le (W := W₁ + W₂) (composePosDNFRel R₁ R₂ u j) fun t ht =>
      compose_width_at_u hR1_w hR2_w j ht
    have h2 := compose_length_at_u hR1_len hR2_len j
    have h3 : (composePosDNFRel R₁ R₂ u j).length * (W₁ + W₂ + 1) ≤ (B * L₁ * L₂) * (W₁ + W₂ + 2) :=
      Nat.mul_le_mul h2 (by omega)
    omega
  have htotQ_sz : totQ.size ≤ M := by
    dsimp only [totQ, AC02Formula.size]
    have hsum := pww_ac0SumSize_le_of ((List.finRange C).map (Q.toAC0Rel u))
      ((B * L₁ * L₂) * (W₁ + W₂ + 2) + 1) fun f hf => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
        dsimp only [Q, PosDNFRel.toAC0Rel]
        have h1 := posDNFToAC02_size_le (W := W₁ + W₂) (composePosDNFRel R₁ R₂ u j) fun t ht =>
          compose_width_at_u hR1_w hR2_w j ht
        have h2 := compose_length_at_u hR1_len hR2_len j
        have h3 : (composePosDNFRel R₁ R₂ u j).length * (W₁ + W₂ + 1) ≤
            (B * L₁ * L₂) * (W₁ + W₂ + 2) := Nat.mul_le_mul h2 (by omega)
        omega
    rw [List.length_map, List.length_finRange] at hsum
    omega
  have hR1j_sz : ∀ v : Fin B, (R₁.toAC0Rel u v).size ≤ M := fun v => by
    dsimp only [PosDNFRel.toAC0Rel]
    have h1 := posDNFToAC02_size_le (W := W₁) (R₁ u v) (hR1_w v)
    have h2 := hR1_len v
    have h3 : (R₁ u v).length * (W₁ + 1) ≤ L₁ * (W₁ + W₂ + 2) := Nat.mul_le_mul h2 (by omega)
    have h4 : L₁ * (W₁ + W₂ + 2) + 1 ≤ B * (L₁ * (W₁ + W₂ + 2) + 1) + 1 := by
      have hB1 : 1 ≤ B := Nat.zero_lt_of_lt v.isLt
      have := Nat.mul_le_mul_right (L₁ * (W₁ + W₂ + 2) + 1) hB1
      rw [Nat.one_mul] at this
      omega
    omega
  have hR2j_sz : ∀ v : Fin B, ∀ j : Fin C, (R₂.toAC0Rel v j).size ≤ M := fun v j => by
    dsimp only [PosDNFRel.toAC0Rel]
    have h1 := posDNFToAC02_size_le (W := W₂) (R₂ v j) (hR2_w v j)
    have h2 := hR2_len v j
    have h3 : (R₂ v j).length * (W₂ + 1) ≤ L₂ * (W₁ + W₂ + 2) := Nat.mul_le_mul h2 (by omega)
    have h4 : L₂ * (W₁ + W₂ + 2) + 1 ≤ C * (L₂ * (W₁ + W₂ + 2) + 1) + 1 := by
      have hC1 : 1 ≤ C := Nat.zero_lt_of_lt j.isLt
      have := Nat.mul_le_mul_right (L₂ * (W₁ + W₂ + 2) + 1) hC1
      rw [Nat.one_mul] at this
      omega
    omega
  have htot1_sz : ((.orList ((List.finRange B).map (R₁.toAC0Rel u)) : AC02Formula N)).size ≤ M := by
    dsimp only [AC02Formula.size]
    have hsum := pww_ac0SumSize_le_of ((List.finRange B).map (R₁.toAC0Rel u))
      (L₁ * (W₁ + W₂ + 2) + 1) fun f hf => by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
        dsimp only [PosDNFRel.toAC0Rel]
        have h1 := posDNFToAC02_size_le (W := W₁) (R₁ u v) (hR1_w v)
        have h2 := hR1_len v
        have h3 : (R₁ u v).length * (W₁ + 1) ≤ L₁ * (W₁ + W₂ + 2) := Nat.mul_le_mul h2 (by omega)
        omega
    rw [List.length_map, List.length_finRange] at hsum
    omega
  have htot2_sz : ∀ v : Fin B,
      ((.orList ((List.finRange C).map (R₂.toAC0Rel v)) : AC02Formula N)).size ≤ M := fun v => by
    dsimp only [AC02Formula.size]
    have hsum := pww_ac0SumSize_le_of ((List.finRange C).map (R₂.toAC0Rel v))
      (L₂ * (W₁ + W₂ + 2) + 1) fun f hf => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
        dsimp only [PosDNFRel.toAC0Rel]
        have h1 := posDNFToAC02_size_le (W := W₂) (R₂ v j) (hR2_w v j)
        have h2 := hR2_len v j
        have h3 : (R₂ v j).length * (W₂ + 1) ≤ L₂ * (W₁ + W₂ + 2) := Nat.mul_le_mul h2 (by omega)
        omega
    rw [List.length_map, List.length_finRange] at hsum
    omega
  have htotQ_nx : totQ.hasNoXor = true := by
    dsimp only [totQ, AC02Formula.hasNoXor]
    have haux : ∀ xs : List (Fin C),
        AC02Formula.hasNoXor.allNoXor (xs.map (Q.toAC0Rel u)) = true := by
      intro xs; induction xs with
      | nil => rfl
      | cons j js ih =>
          rw [List.map_cons]
          dsimp only [AC02Formula.hasNoXor.allNoXor, PosDNFRel.toAC0Rel]
          rw [posDNFToAC02_hasNoXor, ih]; rfl
    exact haux (List.finRange C)
  have htotQ_d : totQ.depth ≤ d := by
    dsimp only [totQ, AC02Formula.depth]
    suffices hm : AC02Formula.depth.maxDepth ((List.finRange C).map (Q.toAC0Rel u)) ≤ 2 by omega
    rw [pww_ac0MaxDepth_le_iff]
    intro f hf; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
    exact posDNFToAC02_depth_le _
  have hleaf : ∀ (v : Fin B) (t₁ : PosConj N) (ht₁ : t₁ ∈ R₁ u v)
      (j : Fin C) (t₂ : PosConj N) (ht₂ : t₂ ∈ R₂ v j),
      AC0Derives cnf d avail w ⟨[posConjToAC02 t₂, posConjToAC02 t₁], [totQ]⟩
        (4 * (W₁ + W₂) + 4) := by
    intro v t₁ ht₁ j t₂ ht₂
    have hs1 : AC0Derives cnf d avail w
        ⟨[posConjToAC02 t₁, posConjToAC02 t₂], [posConjToAC02 (t₁ ++ t₂)]⟩
        (4 * (W₁ + W₂) + 1) := by
      have hw12 : 2 * ((posConjToAC02 t₁).size + (posConjToAC02 t₂).size) + 4 ≤ w := by
        have ha : (posConjToAC02 t₁).size ≤ W₁ + 1 := by
          rw [posConjToAC02_size]; have := hR1_w v t₁ ht₁; omega
        have hb : (posConjToAC02 t₂).size ≤ W₂ + 1 := by
          rw [posConjToAC02_size]; have := hR2_w v j t₂ ht₂; omega
        omega
      refine (ac0_posConj_append_intro (by omega) t₁ t₂ hw12).steps_le ?_
      have := hR1_w v t₁ ht₁; have := hR2_w v j t₂ ht₂; omega
    have hmemQ : t₁ ++ t₂ ∈ Q u j := by
      refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩
      refine List.mem_flatMap.mpr ⟨t₁, ht₁, ?_⟩
      exact List.mem_map.mpr ⟨t₂, ht₂, rfl⟩
    obtain ⟨k₁₂, hk₁₂, hget₁₂⟩ := mem_idx_of_mem_posConj (Q u j) (t₁ ++ t₂) hmemQ
    have horQ : AC0Derives cnf d
        (⟨[posConjToAC02 t₁, posConjToAC02 t₂], [posConjToAC02 (t₁ ++ t₂)]⟩ :: avail) w
        ⟨[posConjToAC02 t₁, posConjToAC02 t₂], [Q.toAC0Rel u j]⟩ 1 :=
      AC0Derives.orR_of_avail k₁₂ ((Q u j).map posConjToAC02)
        [posConjToAC02 t₁, posConjToAC02 t₂] []
        (by rw [List.length_map]; exact hk₁₂)
        (fun f hf => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf; exact posConjToAC02_hasNoXor x)
        (by rw [posDNFToAC02_getD (Q u j) k₁₂ hk₁₂, hget₁₂]; exact List.mem_cons_self)
        (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
            · rcases List.mem_cons.mp hf with rfl | h
              · exact Nat.le_trans (posConjToAC02_depth_le t₁) (by omega)
              · obtain rfl := List.mem_singleton.mp h
                exact Nat.le_trans (posConjToAC02_depth_le t₂) (by omega)
            · obtain rfl := List.mem_singleton.mp hf
              exact Nat.le_trans (posDNFToAC02_depth_le _) (by omega))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            have h1 := hR1c_sz v t₁ ht₁; have h2 := hR2c_sz v j t₂ ht₂
            have h3 : (AC02Formula.orList ((Q u j).map posConjToAC02)).size ≤ M := hQ_sz j
            omega)
    have hgetC : ((List.finRange C).map (Q.toAC0Rel u)).getD j.val (.const false) = Q.toAC0Rel u j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [List.length_finRange]; exact j.isLt)]
      simp
    have horTot : AC0Derives cnf d
        (⟨[posConjToAC02 t₁, posConjToAC02 t₂], [Q.toAC0Rel u j]⟩ :: avail) w
        ⟨[posConjToAC02 t₁, posConjToAC02 t₂], [totQ]⟩ 1 :=
      AC0Derives.orR_of_avail j.val ((List.finRange C).map (Q.toAC0Rel u))
        [posConjToAC02 t₁, posConjToAC02 t₂] []
        (by rw [List.length_map, List.length_finRange]; exact j.isLt)
        (fun f hf => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf; exact posDNFToAC02_hasNoXor _)
        (by rw [hgetC]; exact List.mem_cons_self)
        (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
            · rcases List.mem_cons.mp hf with rfl | h
              · exact Nat.le_trans (posConjToAC02_depth_le t₁) (by omega)
              · obtain rfl := List.mem_singleton.mp h
                exact Nat.le_trans (posConjToAC02_depth_le t₂) (by omega)
            · obtain rfl := List.mem_singleton.mp hf; exact htotQ_d)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            have h1 := hR1c_sz v t₁ ht₁; have h2 := hR2c_sz v j t₂ ht₂
            have h3 : (AC02Formula.orList ((List.finRange C).map (Q.toAC0Rel u))).size ≤ M := htotQ_sz
            omega)
    have hsw : AC0Derives cnf d
        (⟨[posConjToAC02 t₁, posConjToAC02 t₂], [totQ]⟩ :: avail) w
        ⟨[posConjToAC02 t₂, posConjToAC02 t₁], [totQ]⟩ 1 :=
      AC0Derives.struct_of_avail ⟨[posConjToAC02 t₁, posConjToAC02 t₂], [totQ]⟩
        List.mem_cons_self [posConjToAC02 t₂, posConjToAC02 t₁] [totQ]
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self)
        (fun _ hf => hf)
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h
          · exact posConjToAC02_hasNoXor t₂
          · obtain rfl := List.mem_singleton.mp h; exact posConjToAC02_hasNoXor t₁)
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact htotQ_nx)
        (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
            · rcases List.mem_cons.mp hf with rfl | h
              · exact Nat.le_trans (posConjToAC02_depth_le t₂) (by omega)
              · obtain rfl := List.mem_singleton.mp h
                exact Nat.le_trans (posConjToAC02_depth_le t₁) (by omega)
            · obtain rfl := List.mem_singleton.mp hf; exact htotQ_d)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            have h1 := hR1c_sz v t₁ ht₁; have h2 := hR2c_sz v j t₂ ht₂; have h3 := htotQ_sz
            omega)
    exact (AC0DerivesL.chain (AC0DerivesL.chain (AC0DerivesL.chain hs1 horQ) horTot) hsw).steps_le
      (by omega)
  have hmid_t1 : ∀ (v : Fin B) (t₁ : PosConj N) (ht₁ : t₁ ∈ R₁ u v),
      AC0Derives cnf d avail w ⟨[posConjToAC02 t₁], [totQ]⟩
        (C * (L₂ * (4 * (W₁ + W₂) + 4) + 1) + 3) := by
    intro v t₁ ht₁
    have hj_br : ∀ j : Fin C,
        AC0Derives cnf d avail w ⟨[R₂.toAC0Rel v j, posConjToAC02 t₁], [totQ]⟩
          (L₂ * (4 * (W₁ + W₂) + 4) + 1) := by
      intro j
      have hall2 : AC0DerivesL cnf d avail w
          ((R₂ v j).map fun t₂ => ⟨[posConjToAC02 t₂, posConjToAC02 t₁], [totQ]⟩)
          ((R₂ v j).length * (4 * (W₁ + W₂) + 4)) :=
        AC0DerivesL.map (R₂ v j) (fun t₂ => ⟨[posConjToAC02 t₂, posConjToAC02 t₁], [totQ]⟩)
          (4 * (W₁ + W₂) + 4) (fun t₂ ht₂ => hleaf v t₁ ht₁ j t₂ ht₂)
      have horL2 : AC0Derives cnf d
          (((R₂ v j).map fun t₂ => ⟨[posConjToAC02 t₂, posConjToAC02 t₁], [totQ]⟩) ++ avail) w
          ⟨[R₂.toAC0Rel v j, posConjToAC02 t₁], [totQ]⟩ 1 :=
        AC0Derives.orL_of_avail ((R₂ v j).map posConjToAC02) [posConjToAC02 t₁] [totQ]
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact posConjToAC02_hasNoXor t₁)
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact htotQ_nx)
          (fun f hf => by
            obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hf
            exact List.mem_append_left _ (List.mem_map_of_mem ht₂))
          (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
              · rcases List.mem_cons.mp hf with rfl | h
                · exact Nat.le_trans (posDNFToAC02_depth_le _) (by omega)
                · obtain rfl := List.mem_singleton.mp h
                  exact Nat.le_trans (posConjToAC02_depth_le t₁) (by omega)
              · obtain rfl := List.mem_singleton.mp hf; exact htotQ_d)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
              have h1 := hR1c_sz v t₁ ht₁
              have h2 : (AC02Formula.orList ((R₂ v j).map posConjToAC02)).size ≤ M := hR2j_sz v j
              have h3 := htotQ_sz
              omega)
      refine (AC0DerivesL.chain hall2 horL2).steps_le ?_
      have := Nat.mul_le_mul_right (4 * (W₁ + W₂) + 4) (hR2_len v j)
      omega
    have hallC : AC0DerivesL cnf d avail w
        ((List.finRange C).map fun j => ⟨[R₂.toAC0Rel v j, posConjToAC02 t₁], [totQ]⟩)
        (C * (L₂ * (4 * (W₁ + W₂) + 4) + 1)) :=
      AC0DerivesL.map (List.finRange C) (fun j => ⟨[R₂.toAC0Rel v j, posConjToAC02 t₁], [totQ]⟩)
        (L₂ * (4 * (W₁ + W₂) + 4) + 1) (fun j _ => hj_br j) |>.steps_le
        (by rw [List.length_finRange])
    have horC : AC0Derives cnf d
        (((List.finRange C).map fun j => ⟨[R₂.toAC0Rel v j, posConjToAC02 t₁], [totQ]⟩) ++ avail) w
        ⟨[.orList ((List.finRange C).map (R₂.toAC0Rel v)), posConjToAC02 t₁], [totQ]⟩ 1 :=
      AC0Derives.orL_of_avail ((List.finRange C).map (R₂.toAC0Rel v)) [posConjToAC02 t₁] [totQ]
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact posConjToAC02_hasNoXor t₁)
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact htotQ_nx)
        (fun f hf => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
          exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange j)))
        (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
            · rcases List.mem_cons.mp hf with rfl | h
              · dsimp only [AC02Formula.depth]
                suffices hm : AC02Formula.depth.maxDepth ((List.finRange C).map (R₂.toAC0Rel v)) ≤ 2 by
                  omega
                rw [pww_ac0MaxDepth_le_iff]
                intro g hg; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
                exact posDNFToAC02_depth_le _
              · obtain rfl := List.mem_singleton.mp h
                exact Nat.le_trans (posConjToAC02_depth_le t₁) (by omega)
            · obtain rfl := List.mem_singleton.mp hf; exact htotQ_d)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            have h1 := hR1c_sz v t₁ ht₁; have h2 := htot2_sz v; have h3 := htotQ_sz
            omega)
    have hw2 : AC0Derives cnf d
        (((List.finRange C).map fun j => ⟨[R₂.toAC0Rel v j, posConjToAC02 t₁], [totQ]⟩) ++ avail) w
        ⟨[posConjToAC02 t₁], [.orList ((List.finRange C).map (R₂.toAC0Rel v)), totQ]⟩ 1 :=
      AC0Derives.struct_of_avail (ac0RelTotality R₂.toAC0Rel v) (List.mem_append_right _ (htot₂ v))
        [posConjToAC02 t₁] [.orList ((List.finRange C).map (R₂.toAC0Rel v)), totQ]
        (fun _ h => by cases h)
        (fun _ hx => by obtain rfl := List.mem_singleton.mp hx; exact List.mem_cons_self)
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact posConjToAC02_hasNoXor t₁)
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h
          · dsimp only [AC02Formula.hasNoXor]
            have haux : ∀ xs : List (Fin C),
                AC02Formula.hasNoXor.allNoXor (xs.map (R₂.toAC0Rel v)) = true := by
              intro xs; induction xs with
              | nil => rfl
              | cons j js ih =>
                  rw [List.map_cons]; dsimp only [AC02Formula.hasNoXor.allNoXor, PosDNFRel.toAC0Rel]
                  rw [posDNFToAC02_hasNoXor, ih]; rfl
            exact haux (List.finRange C)
          · obtain rfl := List.mem_singleton.mp h; exact htotQ_nx)
        (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
            · obtain rfl := List.mem_singleton.mp hf
              exact Nat.le_trans (posConjToAC02_depth_le t₁) (by omega)
            · rcases List.mem_cons.mp hf with rfl | h
              · dsimp only [AC02Formula.depth]
                suffices hm : AC02Formula.depth.maxDepth ((List.finRange C).map (R₂.toAC0Rel v)) ≤ 2 by
                  omega
                rw [pww_ac0MaxDepth_le_iff]
                intro g hg; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
                exact posDNFToAC02_depth_le _
              · obtain rfl := List.mem_singleton.mp h; exact htotQ_d)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            have h1 := hR1c_sz v t₁ ht₁; have h2 := htot2_sz v; have h3 := htotQ_sz
            omega)
    have hboth := AC0DerivesL.chain hallC (AC0DerivesL.append horC hw2)
    refine (AC0DerivesL.chain hboth (AC0Derives.cut_of_avail
        (.orList ((List.finRange C).map (R₂.toAC0Rel v))) [posConjToAC02 t₁] [totQ]
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
        (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
            · obtain rfl := List.mem_singleton.mp hf
              exact Nat.le_trans (posConjToAC02_depth_le t₁) (by omega)
            · obtain rfl := List.mem_singleton.mp hf; exact htotQ_d)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            have h1 := hR1c_sz v t₁ ht₁; have h3 := htotQ_sz
            omega))).steps_le (by omega)
  have hv_br : ∀ v : Fin B,
      AC0Derives cnf d avail w ⟨[R₁.toAC0Rel u v], [totQ]⟩
        (L₁ * (C * (L₂ * (4 * (W₁ + W₂) + 4) + 1) + 3) + 1) := by
    intro v
    have hall1 : AC0DerivesL cnf d avail w
        ((R₁ u v).map fun t₁ => ⟨[posConjToAC02 t₁], [totQ]⟩)
        ((R₁ u v).length * (C * (L₂ * (4 * (W₁ + W₂) + 4) + 1) + 3)) :=
      AC0DerivesL.map (R₁ u v) (fun t₁ => ⟨[posConjToAC02 t₁], [totQ]⟩)
        (C * (L₂ * (4 * (W₁ + W₂) + 4) + 1) + 3) (fun t₁ ht₁ => hmid_t1 v t₁ ht₁)
    have horL1 : AC0Derives cnf d
        (((R₁ u v).map fun t₁ => ⟨[posConjToAC02 t₁], [totQ]⟩) ++ avail) w
        ⟨[R₁.toAC0Rel u v], [totQ]⟩ 1 :=
      AC0Derives.orL_of_avail ((R₁ u v).map posConjToAC02) [] [totQ]
        (fun _ h => by cases h)
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact htotQ_nx)
        (fun f hf => by
          obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hf
          exact List.mem_append_left _ (List.mem_map_of_mem ht₁))
        (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
            · obtain rfl := List.mem_singleton.mp hf
              exact Nat.le_trans (posDNFToAC02_depth_le _) (by omega)
            · obtain rfl := List.mem_singleton.mp hf; exact htotQ_d)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            have h1 : (AC02Formula.orList ((R₁ u v).map posConjToAC02)).size ≤ M := hR1j_sz v
            have h3 := htotQ_sz
            omega)
    refine (AC0DerivesL.chain hall1 horL1).steps_le ?_
    have := Nat.mul_le_mul_right (C * (L₂ * (4 * (W₁ + W₂) + 4) + 1) + 3) (hR1_len v)
    omega
  have hallB : AC0DerivesL cnf d avail w
      ((List.finRange B).map fun v => ⟨[R₁.toAC0Rel u v], [totQ]⟩)
      (B * (L₁ * (C * (L₂ * (4 * (W₁ + W₂) + 4) + 1) + 3) + 1)) :=
    AC0DerivesL.map (List.finRange B) (fun v => ⟨[R₁.toAC0Rel u v], [totQ]⟩)
      (L₁ * (C * (L₂ * (4 * (W₁ + W₂) + 4) + 1) + 3) + 1) (fun v _ => hv_br v) |>.steps_le
      (by rw [List.length_finRange])
  have horB : AC0Derives cnf d
      (((List.finRange B).map fun v => ⟨[R₁.toAC0Rel u v], [totQ]⟩) ++ avail) w
      ⟨[.orList ((List.finRange B).map (R₁.toAC0Rel u))], [totQ]⟩ 1 :=
    AC0Derives.orL_of_avail ((List.finRange B).map (R₁.toAC0Rel u)) [] [totQ]
      (fun _ h => by cases h)
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact htotQ_nx)
      (fun f hf => by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
        exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange v)))
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
          · obtain rfl := List.mem_singleton.mp hf
            dsimp only [AC02Formula.depth]
            suffices hm : AC02Formula.depth.maxDepth ((List.finRange B).map (R₁.toAC0Rel u)) ≤ 2 by
              omega
            rw [pww_ac0MaxDepth_le_iff]
            intro g hg; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hg
            exact posDNFToAC02_depth_le _
          · obtain rfl := List.mem_singleton.mp hf; exact htotQ_d)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          have h1 := htot1_sz; have h3 := htotQ_sz
          omega)
  have hw1 : AC0Derives cnf d
      (((List.finRange B).map fun v => ⟨[R₁.toAC0Rel u v], [totQ]⟩) ++ avail) w
      ⟨[], [.orList ((List.finRange B).map (R₁.toAC0Rel u)), totQ]⟩ 1 :=
    AC0Derives.struct_of_avail (ac0RelTotality R₁.toAC0Rel u) (List.mem_append_right _ htot₁)
      [] [.orList ((List.finRange B).map (R₁.toAC0Rel u)), totQ]
      (fun _ h => by cases h)
      (fun _ hx => by obtain rfl := List.mem_singleton.mp hx; exact List.mem_cons_self)
      (fun _ h => by cases h)
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h
        · dsimp only [AC02Formula.hasNoXor]
          have haux : ∀ xs : List (Fin B),
              AC02Formula.hasNoXor.allNoXor (xs.map (R₁.toAC0Rel u)) = true := by
            intro xs; induction xs with
            | nil => rfl
            | cons v vs ih =>
                rw [List.map_cons]; dsimp only [AC02Formula.hasNoXor.allNoXor, PosDNFRel.toAC0Rel]
                rw [posDNFToAC02_hasNoXor, ih]; rfl
          exact haux (List.finRange B)
        · obtain rfl := List.mem_singleton.mp h; exact htotQ_nx)
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun _ h => (by cases h), fun f hf => ?_⟩
          rcases List.mem_cons.mp hf with rfl | h
          · dsimp only [AC02Formula.depth]
            suffices hm : AC02Formula.depth.maxDepth ((List.finRange B).map (R₁.toAC0Rel u)) ≤ 2 by
              omega
            rw [pww_ac0MaxDepth_le_iff]
            intro g hg; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hg
            exact posDNFToAC02_depth_le _
          · obtain rfl := List.mem_singleton.mp h; exact htotQ_d)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          have h1 := htot1_sz; have h3 := htotQ_sz
          omega)
  have htop := AC0DerivesL.chain hallB (AC0DerivesL.append horB hw1)
  exact (AC0DerivesL.chain htop (AC0Derives.cut_of_avail
      (.orList ((List.finRange B).map (R₁.toAC0Rel u))) [] [totQ]
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      (by rw [pww_ac0Seq_depth_le_iff]
          refine ⟨fun _ h => (by cases h), fun f hf => ?_⟩
          obtain rfl := List.mem_singleton.mp hf; exact htotQ_d)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          have h3 : (AC02Formula.orList ((List.finRange C).map (Q.toAC0Rel u))).size ≤ M := htotQ_sz
          omega))).steps_le (by omega)

/-- Depth-`≤ 3` `AC⁰`-Frege totality preservation for `stepDoublePosDNFRel base R`:
from totality of `base` and `R`, derives totality of `stepDoublePosDNFRel base R`
in `n * (Lr * (n * (Lb * (4 * (Wr + Wb) + 4) + 1) + 3) + 1) + 3` steps at depth `≤ d`. -/
theorem stepDoublePosDNFRel_totality_ac0 {N M n d w Wr Wb Lr Lb : Nat} {cnf : CNF N}
    {avail : List (AC0Sequent N)}
    (base : PosDNFRel N (2 * n) n) (R : PosDNFRel N M n) (u : Fin (2 * M))
    (hd : 3 ≤ d)
    (hR_w : ∀ y z, ∀ t ∈ R y z, t.length ≤ Wr)
    (hR_len : ∀ y z, (R y z).length ≤ Lr)
    (hb_w : ∀ v j, ∀ s ∈ base v j, s.length ≤ Wb)
    (hb_len : ∀ v j, (base v j).length ≤ Lb)
    (hw : 4 * composeAC0SizeCap n n Lr Lb Wr Wb ≤ w)
    (htotR : ∀ y : Fin M, ac0RelTotality R.toAC0Rel y ∈ avail)
    (htotBase : ∀ v : Fin (2 * n), ac0RelTotality base.toAC0Rel v ∈ avail) :
    AC0Derives cnf d avail w (ac0RelTotality (stepDoublePosDNFRel base R).toAC0Rel u)
      (n * (Lr * (n * (Lb * (4 * (Wr + Wb) + 4) + 1) + 3) + 1) + 3) := by
  let p := splitDouble M u
  let base_b : PosDNFRel N n n := fun z j => base (pairTwoN n p.1 z) j
  have hgoal : ac0RelTotality (stepDoublePosDNFRel base R).toAC0Rel u =
      ac0RelTotality (composePosDNFRel R base_b).toAC0Rel p.2 := rfl
  rw [hgoal]
  exact composePosDNFRel_totality_ac0 R base_b p.2 hd
    (fun z t ht => hR_w p.2 z t ht) (fun z => hR_len p.2 z)
    (fun z j s hs => hb_w (pairTwoN n p.1 z) j s hs)
    (fun z j => hb_len (pairTwoN n p.1 z) j)
    hw (htotR p.2) (fun z => htotBase (pairTwoN n p.1 z))

/-- Cut pair helper for `AC⁰`-Frege injectivity: from `⟨[ψ₁], [φ₁]⟩`, `⟨[ψ₂], [φ₂]⟩`,
and `⟨[φ₁, φ₂], []⟩` in `avail`, derives `⟨[ψ₂, ψ₁], []⟩` in `6` steps. -/
theorem ac0_inj_cut_pair {N d w : Nat} {cnf : CNF N} {avail : List (AC0Sequent N)}
    (ψ₁ ψ₂ φ₁ φ₂ : AC02Formula N)
    (hψ₁x : ψ₁.hasNoXor = true) (hψ₂x : ψ₂.hasNoXor = true)
    (hφ₁x : φ₁.hasNoXor = true) (hφ₂x : φ₂.hasNoXor = true)
    (hψ₁d : ψ₁.depth ≤ d) (hψ₂d : ψ₂.depth ≤ d)
    (hφ₁d : φ₁.depth ≤ d) (hφ₂d : φ₂.depth ≤ d)
    (cap : Nat) (hφ₁s : φ₁.size ≤ cap) (hφ₂s : φ₂.size ≤ cap)
    (hψ₁s : ψ₁.size ≤ cap) (hψ₂s : ψ₂.size ≤ cap)
    (hcap : 1 ≤ cap) (hw : 4 * cap ≤ w)
    (h1 : (⟨[ψ₁], [φ₁]⟩ : AC0Sequent N) ∈ avail)
    (h2 : (⟨[ψ₂], [φ₂]⟩ : AC0Sequent N) ∈ avail)
    (h12 : (⟨[φ₁, φ₂], []⟩ : AC0Sequent N) ∈ avail) :
    AC0Derives cnf d avail w ⟨[ψ₂, ψ₁], []⟩ 6 := by
  have hs1 : AC0Derives cnf d avail w ⟨[φ₂, ψ₁], [φ₁]⟩ 1 :=
    AC0Derives.struct_of_avail ⟨[ψ₁], [φ₁]⟩ h1 [φ₂, ψ₁] [φ₁]
      (fun _ hx => by obtain rfl := List.mem_singleton.mp hx; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ hx => hx)
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h
        · exact hφ₂x
        · obtain rfl := List.mem_singleton.mp h; exact hψ₁x)
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact hφ₁x)
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
          · rcases List.mem_cons.mp hf with rfl | h
            · exact hφ₂d
            · obtain rfl := List.mem_singleton.mp h; exact hψ₁d
          · obtain rfl := List.mem_singleton.mp hf; exact hφ₁d)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have hs2 : AC0Derives cnf d avail w ⟨[φ₁, φ₂, ψ₁], []⟩ 1 :=
    AC0Derives.struct_of_avail ⟨[φ₁, φ₂], []⟩ h12 [φ₁, φ₂, ψ₁] []
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h
        · exact List.mem_cons_self
        · obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ hx => by cases hx)
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1'
        · exact hφ₁x
        · rcases List.mem_cons.mp h1' with rfl | h2'
          · exact hφ₂x
          · obtain rfl := List.mem_singleton.mp h2'; exact hψ₁x)
      (fun _ hx => by cases hx)
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => (by cases h)⟩
          rcases List.mem_cons.mp hf with rfl | h1'
          · exact hφ₁d
          · rcases List.mem_cons.mp h1' with rfl | h2'
            · exact hφ₂d
            · obtain rfl := List.mem_singleton.mp h2'; exact hψ₁d)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have hboth1 := AC0DerivesL.append hs1 hs2
  have hcut1 := AC0DerivesL.chain hboth1 (AC0Derives.cut_of_avail φ₁ [φ₂, ψ₁] []
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => (by cases h)⟩
          rcases List.mem_cons.mp hf with rfl | h
          · exact hφ₂d
          · obtain rfl := List.mem_singleton.mp h; exact hψ₁d)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega))
  have hs4 : AC0Derives cnf d ([⟨[φ₂, ψ₁], []⟩] ++ avail) w ⟨[ψ₂, ψ₁], [φ₂]⟩ 1 :=
    AC0Derives.struct_of_avail ⟨[ψ₂], [φ₂]⟩ (List.mem_cons_of_mem _ h2) [ψ₂, ψ₁] [φ₂]
      (fun _ hx => by obtain rfl := List.mem_singleton.mp hx; exact List.mem_cons_self)
      (fun _ hx => hx)
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h
        · exact hψ₂x
        · obtain rfl := List.mem_singleton.mp h; exact hψ₁x)
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact hφ₂x)
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
          · rcases List.mem_cons.mp hf with rfl | h
            · exact hψ₂d
            · obtain rfl := List.mem_singleton.mp h; exact hψ₁d
          · obtain rfl := List.mem_singleton.mp hf; exact hφ₂d)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have hs5 : AC0Derives cnf d ([⟨[φ₂, ψ₁], []⟩] ++ avail) w ⟨[φ₂, ψ₂, ψ₁], []⟩ 1 :=
    AC0Derives.struct_of_avail ⟨[φ₂, ψ₁], []⟩ List.mem_cons_self [φ₂, ψ₂, ψ₁] []
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h
        · exact List.mem_cons_self
        · obtain rfl := List.mem_singleton.mp h
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun _ hx => by cases hx)
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h1'
        · exact hφ₂x
        · rcases List.mem_cons.mp h1' with rfl | h2'
          · exact hψ₂x
          · obtain rfl := List.mem_singleton.mp h2'; exact hψ₁x)
      (fun _ hx => by cases hx)
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => (by cases h)⟩
          rcases List.mem_cons.mp hf with rfl | h1'
          · exact hφ₂d
          · rcases List.mem_cons.mp h1' with rfl | h2'
            · exact hψ₂d
            · obtain rfl := List.mem_singleton.mp h2'; exact hψ₁d)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have hboth2 := AC0DerivesL.append hs4 hs5
  have hcut2 := AC0DerivesL.chain hboth2 (AC0Derives.cut_of_avail φ₂ [ψ₂, ψ₁] []
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => (by cases h)⟩
          rcases List.mem_cons.mp hf with rfl | h
          · exact hψ₂d
          · obtain rfl := List.mem_singleton.mp h; exact hψ₁d)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega))
  exact (AC0DerivesL.chain hcut1 hcut2).steps_le (by omega)

/-- Depth-`≤ 2` `AC⁰`-Frege injectivity preservation for `stepDoublePosDNFRel base R`:
from injectivity of `R` and `base`, derives `ac0RelInjectivity (stepDoublePosDNFRel base R).toAC0Rel u₁ u₂ j`
for `u₁ ≠ u₂` in `(n * Lr * Lb) * ((n * Lr * Lb) * (4 * (Wr + Wb) + 10) + 2) + 1` steps at depth `≤ d` (`2 ≤ d`). -/
theorem stepDoublePosDNFRel_injectivity_ac0 {N M n d w Wr Wb Lr Lb : Nat} {cnf : CNF N}
    {avail : List (AC0Sequent N)}
    (base : PosDNFRel N (2 * n) n) (R : PosDNFRel N M n)
    {u₁ u₂ : Fin (2 * M)} (hne : u₁ ≠ u₂) (j : Fin n)
    (hd : 2 ≤ d)
    (hR_w : ∀ y z, ∀ t ∈ R y z, t.length ≤ Wr)
    (hR_len : ∀ y z, (R y z).length ≤ Lr)
    (hb_w : ∀ v j', ∀ s ∈ base v j', s.length ≤ Wb)
    (hb_len : ∀ v j', (base v j').length ≤ Lb)
    (hw : 4 * composeAC0SizeCap n n Lr Lb Wr Wb ≤ w)
    (hinjR : ∀ {y₁ y₂ : Fin M}, y₁ ≠ y₂ → ∀ z : Fin n,
      ac0RelInjectivity R.toAC0Rel y₁ y₂ z ∈ avail)
    (hinjBase : ∀ {v₁ v₂ : Fin (2 * n)}, v₁ ≠ v₂ →
      ac0RelInjectivity base.toAC0Rel v₁ v₂ j ∈ avail) :
    AC0Derives cnf d avail w (ac0RelInjectivity (stepDoublePosDNFRel base R).toAC0Rel u₁ u₂ j)
      ((n * Lr * Lb) * ((n * Lr * Lb) * (4 * (Wr + Wb) + 10) + 2) + 1) := by
  let Q := stepDoublePosDNFRel base R
  let p₁ := splitDouble M u₁
  let p₂ := splitDouble M u₂
  let base₁ : PosDNFRel N n n := fun z y => base (pairTwoN n p₁.1 z) y
  let base₂ : PosDNFRel N n n := fun z y => base (pairTwoN n p₂.1 z) y
  let cap := composeAC0SizeCap n n Lr Lb Wr Wb
  obtain ⟨hU2, hU_M, hQM, hT1M, hT2M, hQjM⟩ := composeAC0SizeCap_le_helpers n n Lr Lb Wr Wb
  have hM1 : 1 ≤ cap := by omega
  have h4M : 4 * cap ≤ w := hw
  have hn1 : 1 ≤ n := Nat.zero_lt_of_lt j.isLt
  have hQ_len : ∀ u : Fin (2 * M), (Q u j).length ≤ n * Lr * Lb := fun u => by
    have := stepDoublePosDNFRel_length_le (R := R) (base := base)
      (fun y z => hR_len y z) (fun v j' => hb_len v j') u j
    exact Nat.le_trans this (Nat.le_of_eq (by ac_rfl))
  have hQ_w : ∀ u : Fin (2 * M), ∀ c ∈ Q u j, c.length ≤ Wr + Wb := fun u c hc =>
    stepDoublePosDNFRel_width_le hb_w hR_w u j hc
  have hQc_sz : ∀ u : Fin (2 * M), ∀ c ∈ Q u j, (posConjToAC02 c).size ≤ cap := fun u c hc => by
    rw [posConjToAC02_size]
    have hlen := hQ_w u c hc
    omega
  have hQj_sz : ∀ u : Fin (2 * M), (Q.toAC0Rel u j).size ≤ cap := fun u => by
    dsimp only [PosDNFRel.toAC0Rel]
    have h1 := posDNFToAC02_size_le (W := Wr + Wb) (Q u j) (hQ_w u)
    have h2 := hQ_len u
    have h3 : (Q u j).length * (Wr + Wb + 1) ≤ n * Lr * Lb * (Wr + Wb + 2) :=
      Nat.mul_le_mul h2 (by omega)
    omega
  have hR_sz : ∀ y z, (R.toAC0Rel y z).size ≤ cap := fun y z => by
    dsimp only [PosDNFRel.toAC0Rel]
    have h1 := posDNFToAC02_size_le (W := Wr) (R y z) (hR_w y z)
    have h2 := hR_len y z
    have h3 : (R y z).length * (Wr + 1) ≤ Lr * (Wr + Wb + 2) := Nat.mul_le_mul h2 (by omega)
    have h4 : Lr * (Wr + Wb + 2) + 1 ≤ n * (Lr * (Wr + Wb + 2) + 1) + 1 := by
      have hm := Nat.mul_le_mul_right (Lr * (Wr + Wb + 2) + 1) hn1
      rw [Nat.one_mul] at hm; omega
    omega
  have hb_sz : ∀ v, (base.toAC0Rel v j).size ≤ cap := fun v => by
    dsimp only [PosDNFRel.toAC0Rel]
    have h1 := posDNFToAC02_size_le (W := Wb) (base v j) (hb_w v j)
    have h2 := hb_len v j
    have h3 : (base v j).length * (Wb + 1) ≤ Lb * (Wr + Wb + 2) := Nat.mul_le_mul h2 (by omega)
    have h4 : Lb * (Wr + Wb + 2) + 1 ≤ n * (Lb * (Wr + Wb + 2) + 1) + 1 := by
      have hm := Nat.mul_le_mul_right (Lb * (Wr + Wb + 2) + 1) hn1
      rw [Nat.one_mul] at hm; omega
    omega
  have hleaf : ∀ c₁ ∈ Q u₁ j, ∀ c₂ ∈ Q u₂ j,
      AC0Derives cnf d avail w ⟨[posConjToAC02 c₂, posConjToAC02 c₁], []⟩
        (4 * (Wr + Wb) + 10) := by
    intro c₁ hc₁ c₂ hc₂
    obtain ⟨v₁, _, htv₁⟩ := List.mem_flatMap.mp hc₁
    obtain ⟨t₁, ht₁, hts₁⟩ := List.mem_flatMap.mp htv₁
    obtain ⟨s₁, hs₁, hc1_eq⟩ := List.mem_map.mp hts₁
    obtain ⟨v₂, _, htv₂⟩ := List.mem_flatMap.mp hc₂
    obtain ⟨t₂, ht₂, hts₂⟩ := List.mem_flatMap.mp htv₂
    obtain ⟨s₂, hs₂, hc2_eq⟩ := List.mem_map.mp hts₂
    by_cases hpair : p₁.1 = p₂.1 ∧ v₁ = v₂
    · have hyne : p₁.2 ≠ p₂.2 := fun hy => hne (splitDouble_inj (Prod.ext hpair.1 hy))
      have hmem2 : t₂ ∈ R p₂.2 v₁ := by rw [hpair.2]; exact ht₂
      have hsub1 : ∀ x ∈ t₁, x ∈ c₁ := by
        rw [← hc1_eq]; exact fun x hx => List.mem_append_left _ hx
      have hsub2 : ∀ x ∈ t₂, x ∈ c₂ := by
        rw [← hc2_eq]; exact fun x hx => List.mem_append_left _ hx
      have hpr1 : AC0Derives cnf d avail w ⟨[posConjToAC02 c₁], [posConjToAC02 t₁]⟩
          (2 * Wr + 1) := by
        have hs : (posConjToAC02 t₁).size ≤ Wr + 1 := by
          rw [posConjToAC02_size]; have := hR_w p₁.2 v₁ t₁ ht₁; omega
        have hsc1 := hQc_sz u₁ c₁ hc₁
        refine (ac0_posConj_sub_proj (by omega) c₁ t₁ hsub1 (by omega)).steps_le ?_
        have := hR_w p₁.2 v₁ t₁ ht₁; omega
      have hpr2 : AC0Derives cnf d avail w ⟨[posConjToAC02 c₂], [posConjToAC02 t₂]⟩
          (2 * Wr + 1) := by
        have hs : (posConjToAC02 t₂).size ≤ Wr + 1 := by
          rw [posConjToAC02_size]; have := hR_w p₂.2 v₁ t₂ hmem2; omega
        have hsc2 := hQc_sz u₂ c₂ hc₂
        refine (ac0_posConj_sub_proj (by omega) c₂ t₂ hsub2 (by omega)).steps_le ?_
        have := hR_w p₂.2 v₁ t₂ hmem2; omega
      obtain ⟨k₁, hk₁, hget₁⟩ := mem_idx_of_mem_posConj (R p₁.2 v₁) t₁ ht₁
      obtain ⟨k₂, hk₂, hget₂⟩ := mem_idx_of_mem_posConj (R p₂.2 v₁) t₂ hmem2
      have hor1 : AC0Derives cnf d
          (⟨[posConjToAC02 c₁], [posConjToAC02 t₁]⟩ :: avail) w
          ⟨[posConjToAC02 c₁], [R.toAC0Rel p₁.2 v₁]⟩ 1 :=
        AC0Derives.orR_of_avail k₁ ((R p₁.2 v₁).map posConjToAC02) [posConjToAC02 c₁] []
          (by rw [List.length_map]; exact hk₁)
          (fun f hf => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf; exact posConjToAC02_hasNoXor x)
          (by rw [posDNFToAC02_getD (R p₁.2 v₁) k₁ hk₁, hget₁]; exact List.mem_cons_self)
          (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
              · obtain rfl := List.mem_singleton.mp hf
                exact Nat.le_trans (posConjToAC02_depth_le _) (by omega)
              · obtain rfl := List.mem_singleton.mp hf
                exact Nat.le_trans (posDNFToAC02_depth_le _) hd)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
              have h1 := hQc_sz u₁ c₁ hc₁
              have h2 : (AC02Formula.orList ((R p₁.2 v₁).map posConjToAC02)).size ≤ cap :=
                hR_sz p₁.2 v₁
              omega)
      have hor2 : AC0Derives cnf d
          (⟨[posConjToAC02 c₂], [posConjToAC02 t₂]⟩ :: avail) w
          ⟨[posConjToAC02 c₂], [R.toAC0Rel p₂.2 v₁]⟩ 1 :=
        AC0Derives.orR_of_avail k₂ ((R p₂.2 v₁).map posConjToAC02) [posConjToAC02 c₂] []
          (by rw [List.length_map]; exact hk₂)
          (fun f hf => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf; exact posConjToAC02_hasNoXor x)
          (by rw [posDNFToAC02_getD (R p₂.2 v₁) k₂ hk₂, hget₂]; exact List.mem_cons_self)
          (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
              · obtain rfl := List.mem_singleton.mp hf
                exact Nat.le_trans (posConjToAC02_depth_le _) (by omega)
              · obtain rfl := List.mem_singleton.mp hf
                exact Nat.le_trans (posDNFToAC02_depth_le _) hd)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
              have h1 := hQc_sz u₂ c₂ hc₂
              have h2 : (AC02Formula.orList ((R p₂.2 v₁).map posConjToAC02)).size ≤ cap :=
                hR_sz p₂.2 v₁
              omega)
      have hb1 := AC0DerivesL.chain hpr1 hor1
      have hb2 := AC0DerivesL.chain hpr2 hor2
      have hboth := AC0DerivesL.append hb1 hb2
      exact (AC0DerivesL.chain hboth (ac0_inj_cut_pair (posConjToAC02 c₁) (posConjToAC02 c₂)
        (R.toAC0Rel p₁.2 v₁) (R.toAC0Rel p₂.2 v₁)
        (posConjToAC02_hasNoXor c₁) (posConjToAC02_hasNoXor c₂)
        (posDNFToAC02_hasNoXor _) (posDNFToAC02_hasNoXor _)
        (Nat.le_trans (posConjToAC02_depth_le _) (by omega))
        (Nat.le_trans (posConjToAC02_depth_le _) (by omega))
        (Nat.le_trans (posDNFToAC02_depth_le _) hd)
        (Nat.le_trans (posDNFToAC02_depth_le _) hd)
        cap (hR_sz p₁.2 v₁) (hR_sz p₂.2 v₁) (hQc_sz u₁ c₁ hc₁) (hQc_sz u₂ c₂ hc₂) hM1 h4M
        List.mem_cons_self
        (List.mem_cons_of_mem _ List.mem_cons_self)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hinjR hyne v₁))))).steps_le
        (by omega)
    · have hwne : pairTwoN n p₁.1 v₁ ≠ pairTwoN n p₂.1 v₂ := fun heq =>
        hpair (pairTwoN_inj heq)
      let b₁ := pairTwoN n p₁.1 v₁
      let b₂ := pairTwoN n p₂.1 v₂
      have hsub1 : ∀ x ∈ s₁, x ∈ c₁ := by
        rw [← hc1_eq]; exact fun x hx => List.mem_append_right _ hx
      have hsub2 : ∀ x ∈ s₂, x ∈ c₂ := by
        rw [← hc2_eq]; exact fun x hx => List.mem_append_right _ hx
      have hpr1 : AC0Derives cnf d avail w ⟨[posConjToAC02 c₁], [posConjToAC02 s₁]⟩
          (2 * Wb + 1) := by
        have hs : (posConjToAC02 s₁).size ≤ Wb + 1 := by
          rw [posConjToAC02_size]; have := hb_w b₁ j s₁ hs₁; omega
        have hsc1 := hQc_sz u₁ c₁ hc₁
        refine (ac0_posConj_sub_proj (by omega) c₁ s₁ hsub1 (by omega)).steps_le ?_
        have := hb_w b₁ j s₁ hs₁; omega
      have hpr2 : AC0Derives cnf d avail w ⟨[posConjToAC02 c₂], [posConjToAC02 s₂]⟩
          (2 * Wb + 1) := by
        have hs : (posConjToAC02 s₂).size ≤ Wb + 1 := by
          rw [posConjToAC02_size]; have := hb_w b₂ j s₂ hs₂; omega
        have hsc2 := hQc_sz u₂ c₂ hc₂
        refine (ac0_posConj_sub_proj (by omega) c₂ s₂ hsub2 (by omega)).steps_le ?_
        have := hb_w b₂ j s₂ hs₂; omega
      obtain ⟨k₁, hk₁, hget₁⟩ := mem_idx_of_mem_posConj (base b₁ j) s₁ hs₁
      obtain ⟨k₂, hk₂, hget₂⟩ := mem_idx_of_mem_posConj (base b₂ j) s₂ hs₂
      have hor1 : AC0Derives cnf d
          (⟨[posConjToAC02 c₁], [posConjToAC02 s₁]⟩ :: avail) w
          ⟨[posConjToAC02 c₁], [base.toAC0Rel b₁ j]⟩ 1 :=
        AC0Derives.orR_of_avail k₁ ((base b₁ j).map posConjToAC02) [posConjToAC02 c₁] []
          (by rw [List.length_map]; exact hk₁)
          (fun f hf => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf; exact posConjToAC02_hasNoXor x)
          (by rw [posDNFToAC02_getD (base b₁ j) k₁ hk₁, hget₁]; exact List.mem_cons_self)
          (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
              · obtain rfl := List.mem_singleton.mp hf
                exact Nat.le_trans (posConjToAC02_depth_le _) (by omega)
              · obtain rfl := List.mem_singleton.mp hf
                exact Nat.le_trans (posDNFToAC02_depth_le _) hd)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
              have h1 := hQc_sz u₁ c₁ hc₁
              have h2 : (AC02Formula.orList ((base b₁ j).map posConjToAC02)).size ≤ cap := hb_sz b₁
              omega)
      have hor2 : AC0Derives cnf d
          (⟨[posConjToAC02 c₂], [posConjToAC02 s₂]⟩ :: avail) w
          ⟨[posConjToAC02 c₂], [base.toAC0Rel b₂ j]⟩ 1 :=
        AC0Derives.orR_of_avail k₂ ((base b₂ j).map posConjToAC02) [posConjToAC02 c₂] []
          (by rw [List.length_map]; exact hk₂)
          (fun f hf => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf; exact posConjToAC02_hasNoXor x)
          (by rw [posDNFToAC02_getD (base b₂ j) k₂ hk₂, hget₂]; exact List.mem_cons_self)
          (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
              · obtain rfl := List.mem_singleton.mp hf
                exact Nat.le_trans (posConjToAC02_depth_le _) (by omega)
              · obtain rfl := List.mem_singleton.mp hf
                exact Nat.le_trans (posDNFToAC02_depth_le _) hd)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
              have h1 := hQc_sz u₂ c₂ hc₂
              have h2 : (AC02Formula.orList ((base b₂ j).map posConjToAC02)).size ≤ cap := hb_sz b₂
              omega)
      have hb1 := AC0DerivesL.chain hpr1 hor1
      have hb2 := AC0DerivesL.chain hpr2 hor2
      have hboth := AC0DerivesL.append hb1 hb2
      exact (AC0DerivesL.chain hboth (ac0_inj_cut_pair (posConjToAC02 c₁) (posConjToAC02 c₂)
        (base.toAC0Rel b₁ j) (base.toAC0Rel b₂ j)
        (posConjToAC02_hasNoXor c₁) (posConjToAC02_hasNoXor c₂)
        (posDNFToAC02_hasNoXor _) (posDNFToAC02_hasNoXor _)
        (Nat.le_trans (posConjToAC02_depth_le _) (by omega))
        (Nat.le_trans (posConjToAC02_depth_le _) (by omega))
        (Nat.le_trans (posDNFToAC02_depth_le _) hd)
        (Nat.le_trans (posDNFToAC02_depth_le _) hd)
        cap (hb_sz b₁) (hb_sz b₂) (hQc_sz u₁ c₁ hc₁) (hQc_sz u₂ c₂ hc₂) hM1 h4M
        List.mem_cons_self
        (List.mem_cons_of_mem _ List.mem_cons_self)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hinjBase hwne))))).steps_le
        (by omega)
  have hmid : ∀ c₁ ∈ Q u₁ j,
      AC0Derives cnf d avail w ⟨[posConjToAC02 c₁, Q.toAC0Rel u₂ j], []⟩
        ((n * Lr * Lb) * (4 * (Wr + Wb) + 10) + 2) := by
    intro c₁ hc₁
    have hall2 : AC0DerivesL cnf d avail w
        ((Q u₂ j).map fun c₂ => ⟨[posConjToAC02 c₂, posConjToAC02 c₁], []⟩)
        ((Q u₂ j).length * (4 * (Wr + Wb) + 10)) :=
      AC0DerivesL.map (Q u₂ j) (fun c₂ => ⟨[posConjToAC02 c₂, posConjToAC02 c₁], []⟩)
        (4 * (Wr + Wb) + 10) (fun c₂ hc₂ => hleaf c₁ hc₁ c₂ hc₂)
    have hor2 : AC0Derives cnf d
        (((Q u₂ j).map fun c₂ => ⟨[posConjToAC02 c₂, posConjToAC02 c₁], []⟩) ++ avail) w
        ⟨[Q.toAC0Rel u₂ j, posConjToAC02 c₁], []⟩ 1 :=
      AC0Derives.orL_of_avail ((Q u₂ j).map posConjToAC02) [posConjToAC02 c₁] []
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact posConjToAC02_hasNoXor c₁)
        (fun _ h => by cases h)
        (fun f hf => by
          obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.mp hf
          exact List.mem_append_left _ (List.mem_map_of_mem hc₂))
        (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => (by cases h)⟩
            rcases List.mem_cons.mp hf with rfl | h
            · exact Nat.le_trans (posDNFToAC02_depth_le _) hd
            · obtain rfl := List.mem_singleton.mp h
              exact Nat.le_trans (posConjToAC02_depth_le _) (by omega))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            have h1 : (AC02Formula.orList ((Q u₂ j).map posConjToAC02)).size ≤ cap := hQj_sz u₂
            have h2 := hQc_sz u₁ c₁ hc₁
            omega)
    have hsw : AC0Derives cnf d
        (⟨[Q.toAC0Rel u₂ j, posConjToAC02 c₁], []⟩ :: avail) w
        ⟨[posConjToAC02 c₁, Q.toAC0Rel u₂ j], []⟩ 1 :=
      AC0Derives.struct_of_avail ⟨[Q.toAC0Rel u₂ j, posConjToAC02 c₁], []⟩
        List.mem_cons_self [posConjToAC02 c₁, Q.toAC0Rel u₂ j] []
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self)
        (fun _ h => by cases h)
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h
          · exact posConjToAC02_hasNoXor c₁
          · obtain rfl := List.mem_singleton.mp h; exact posDNFToAC02_hasNoXor _)
        (fun _ h => by cases h)
        (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => (by cases h)⟩
            rcases List.mem_cons.mp hf with rfl | h
            · exact Nat.le_trans (posConjToAC02_depth_le _) (by omega)
            · obtain rfl := List.mem_singleton.mp h
              exact Nat.le_trans (posDNFToAC02_depth_le _) hd)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            have h1 := hQj_sz u₂; have h2 := hQc_sz u₁ c₁ hc₁; omega)
    refine (AC0DerivesL.chain (AC0DerivesL.chain hall2 hor2) hsw).steps_le ?_
    have hm := Nat.mul_le_mul_right (4 * (Wr + Wb) + 10) (hQ_len u₂)
    omega
  have hall1 : AC0DerivesL cnf d avail w
      ((Q u₁ j).map fun c₁ => ⟨[posConjToAC02 c₁, Q.toAC0Rel u₂ j], []⟩)
      ((Q u₁ j).length * ((n * Lr * Lb) * (4 * (Wr + Wb) + 10) + 2)) :=
    AC0DerivesL.map (Q u₁ j) (fun c₁ => ⟨[posConjToAC02 c₁, Q.toAC0Rel u₂ j], []⟩)
      ((n * Lr * Lb) * (4 * (Wr + Wb) + 10) + 2) hmid
  have hor1 : AC0Derives cnf d
      (((Q u₁ j).map fun c₁ => ⟨[posConjToAC02 c₁, Q.toAC0Rel u₂ j], []⟩) ++ avail) w
      ⟨[Q.toAC0Rel u₁ j, Q.toAC0Rel u₂ j], []⟩ 1 :=
    AC0Derives.orL_of_avail ((Q u₁ j).map posConjToAC02) [Q.toAC0Rel u₂ j] []
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact posDNFToAC02_hasNoXor _)
      (fun _ h => by cases h)
      (fun f hf => by
        obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hf
        exact List.mem_append_left _ (List.mem_map_of_mem hc₁))
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => (by cases h)⟩
          rcases List.mem_cons.mp hf with rfl | h
          · exact Nat.le_trans (posDNFToAC02_depth_le _) hd
          · obtain rfl := List.mem_singleton.mp h
            exact Nat.le_trans (posDNFToAC02_depth_le _) hd)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          have h1 : (AC02Formula.orList ((Q u₁ j).map posConjToAC02)).size ≤ cap := hQj_sz u₁
          have h2 := hQj_sz u₂
          omega)
  refine (AC0DerivesL.chain hall1 hor1).steps_le ?_
  have hm := Nat.mul_le_mul_right ((n * Lr * Lb) * (4 * (Wr + Wb) + 10) + 2) (hQ_len u₁)
  omega

/-- Base `AC⁰`-Frege totality derivation for `basePosDNFRel m n` from `wphpSurplusCNF m n`
in `4 * n + 4` steps at depth `≤ d` (`3 ≤ d`). -/
theorem ac0_basePosDNFRel_totality {m n d w : Nat} {avail : List (AC0Sequent (m * n))}
    (u : Fin m) (hd : 3 ≤ d) (hw : 4 * (n + 1) + 4 ≤ w) :
    AC0Derives (wphpSurplusCNF m n) d avail w
      (ac0RelTotality (basePosDNFRel m n).toAC0Rel u) (4 * n + 4) := by
  let B := basePosDNFRel m n
  let totB : AC02Formula (m * n) := .orList ((List.finRange n).map (B.toAC0Rel u))
  have hB_sz : ∀ j : Fin n, (B.toAC0Rel u j).size = 3 := fun _ => rfl
  have htotB_sz : totB.size = 3 * n + 1 := by
    dsimp only [totB, AC02Formula.size]
    have hsum : ∀ xs : List (Fin n),
        AC02Formula.size.sumSize (xs.map (B.toAC0Rel u)) = 3 * xs.length := by
      intro xs; induction xs with
      | nil => rfl
      | cons j js ih =>
          rw [List.map_cons]
          dsimp only [AC02Formula.size.sumSize]
          rw [hB_sz j, ih, List.length_cons]; omega
    rw [hsum, List.length_finRange]; omega
  have htotB_nx : totB.hasNoXor = true := by
    dsimp only [totB, AC02Formula.hasNoXor]
    have haux : ∀ xs : List (Fin n),
        AC02Formula.hasNoXor.allNoXor (xs.map (B.toAC0Rel u)) = true := by
      intro xs; induction xs with
      | nil => rfl
      | cons j js ih =>
          rw [List.map_cons]
          dsimp only [AC02Formula.hasNoXor.allNoXor, PosDNFRel.toAC0Rel]
          rw [posDNFToAC02_hasNoXor, ih]; rfl
    exact haux (List.finRange n)
  have htotB_d : totB.depth ≤ d := by
    dsimp only [totB, AC02Formula.depth]
    suffices hm : AC02Formula.depth.maxDepth ((List.finRange n).map (B.toAC0Rel u)) ≤ 2 by omega
    rw [pww_ac0MaxDepth_le_iff]
    intro f hf; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
    exact posDNFToAC02_depth_le _
  have hbr : ∀ j : Fin n,
      AC0Derives (wphpSurplusCNF m n) d avail w ⟨[.var (wphpVar m n u j)], [totB]⟩ 4 := by
    intro j
    let v := wphpVar m n u j
    have hax : AC0Derives (wphpSurplusCNF m n) d avail w ⟨[.var v], [.var v]⟩ 1 :=
      AC0Derives.ax (.var v) rfl
        (by rw [pww_ac0Seq_depth_le_iff]; exact ⟨fun _ h => by
              obtain rfl := List.mem_singleton.mp h; exact Nat.zero_le _,
            fun _ h => by obtain rfl := List.mem_singleton.mp h; exact Nat.zero_le _⟩)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
    have handR : AC0Derives (wphpSurplusCNF m n) d (⟨[.var v], [.var v]⟩ :: avail) w
        ⟨[.var v], [posConjToAC02 [v]]⟩ 1 :=
      AC0Derives.andR_of_avail [.var v] [.var v] []
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rfl)
        (fun _ h => by cases h)
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact List.mem_cons_self)
        (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
            · obtain rfl := List.mem_singleton.mp hf; exact Nat.zero_le _
            · obtain rfl := List.mem_singleton.mp hf
              exact Nat.le_trans (posConjToAC02_depth_le [v]) (by omega))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, posConjToAC02,
              AC02Formula.size]; omega)
    have hor1 : AC0Derives (wphpSurplusCNF m n) d
        (⟨[.var v], [posConjToAC02 [v]]⟩ :: avail) w
        ⟨[.var v], [B.toAC0Rel u j]⟩ 1 :=
      AC0Derives.orR_of_avail 0 [posConjToAC02 [v]] [.var v] [] (Nat.zero_lt_succ 0)
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact posConjToAC02_hasNoXor _)
        List.mem_cons_self
        (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
            · obtain rfl := List.mem_singleton.mp hf; exact Nat.zero_le _
            · obtain rfl := List.mem_singleton.mp hf
              exact Nat.le_trans (posDNFToAC02_depth_le [[v]]) (by omega))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            have h3 : (AC02Formula.orList [posConjToAC02 [v]]).size = 3 := rfl
            have h1 : (AC02Formula.var v).size = 1 := rfl
            omega)
    have hgetC : ((List.finRange n).map (B.toAC0Rel u)).getD j.val (.const false) =
        B.toAC0Rel u j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [List.length_finRange]; exact j.isLt)]
      simp
    have hor2 : AC0Derives (wphpSurplusCNF m n) d
        (⟨[.var v], [B.toAC0Rel u j]⟩ :: avail) w ⟨[.var v], [totB]⟩ 1 :=
      AC0Derives.orR_of_avail j.val ((List.finRange n).map (B.toAC0Rel u)) [.var v] []
        (by rw [List.length_map, List.length_finRange]; exact j.isLt)
        (fun f hf => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf; exact posDNFToAC02_hasNoXor _)
        (by rw [hgetC]; exact List.mem_cons_self)
        (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
            · obtain rfl := List.mem_singleton.mp hf; exact Nat.zero_le _
            · obtain rfl := List.mem_singleton.mp hf; exact htotB_d)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            have hv : (AC02Formula.var v).size = 1 := rfl
            have ht : (AC02Formula.orList ((List.finRange n).map (B.toAC0Rel u))).size =
                totB.size := rfl
            omega)
    exact (AC0DerivesL.chain (AC0DerivesL.chain (AC0DerivesL.chain hax handR) hor1) hor2).steps_le
      (by omega)
  have hall : AC0DerivesL (wphpSurplusCNF m n) d avail w
      ((List.finRange n).map fun j => ⟨[.var (wphpVar m n u j)], [totB]⟩) (n * 4) :=
    AC0DerivesL.map (List.finRange n) (fun j => ⟨[.var (wphpVar m n u j)], [totB]⟩) 4
      (fun j _ => hbr j) |>.steps_le (by rw [List.length_finRange])
  have hcl_eq : clauseToAC02 (wphpTotalityClause m n u) =
      .orList ((List.finRange n).map fun j => .var (wphpVar m n u j)) := by
    dsimp only [clauseToAC02, wphpTotalityClause, ParallelKtAndWeakProofBarrier.weakPhpTotalityClause]
    rw [List.map_map]; rfl
  have hcl_sz : (clauseToAC02 (wphpTotalityClause m n u)).size = n + 1 := by
    rw [hcl_eq]; dsimp only [AC02Formula.size]
    have hsum : ∀ xs : List (Fin n),
        AC02Formula.size.sumSize (xs.map fun j => AC02Formula.var (wphpVar m n u j)) = xs.length := by
      intro xs; induction xs with
      | nil => rfl
      | cons j js ih =>
          rw [List.map_cons]
          dsimp only [AC02Formula.size.sumSize, AC02Formula.size]
          rw [ih, List.length_cons]; omega
    rw [hsum, List.length_finRange]; omega
  have hcl_d : (clauseToAC02 (wphpTotalityClause m n u)).depth ≤ d := by
    have heq := clauseToAC02_depth (wphpTotalityClause m n u); omega
  have horL : AC0Derives (wphpSurplusCNF m n) d
      (((List.finRange n).map fun j => ⟨[.var (wphpVar m n u j)], [totB]⟩) ++ avail) w
      ⟨[clauseToAC02 (wphpTotalityClause m n u)], [totB]⟩ 1 := by
    rw [hcl_eq]
    exact AC0Derives.orL_of_avail ((List.finRange n).map fun j => .var (wphpVar m n u j))
      [] [totB] (fun _ h => by cases h)
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact htotB_nx)
      (fun f hf => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
        exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange j)))
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
          · obtain rfl := List.mem_singleton.mp hf; rw [← hcl_eq]; exact hcl_d
          · obtain rfl := List.mem_singleton.mp hf; exact htotB_d)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          rw [← hcl_eq, hcl_sz]; omega)
  have hhyp : AC0Derives (wphpSurplusCNF m n) d
      (((List.finRange n).map fun j => ⟨[.var (wphpVar m n u j)], [totB]⟩) ++ avail) w
      ⟨[], [clauseToAC02 (wphpTotalityClause m n u)]⟩ 1 :=
    AC0Derives.hyp (wphpTotalityClause m n u) (wphpTotalityClause_mem u)
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun _ h => (by cases h), fun f hf => ?_⟩
          obtain rfl := List.mem_singleton.mp hf; exact hcl_d)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; rw [hcl_sz]; omega)
  have hw2 : AC0Derives (wphpSurplusCNF m n) d
      ([⟨[], [clauseToAC02 (wphpTotalityClause m n u)]⟩] ++
        (((List.finRange n).map fun j => ⟨[.var (wphpVar m n u j)], [totB]⟩) ++ avail)) w
      ⟨[], [clauseToAC02 (wphpTotalityClause m n u), totB]⟩ 1 :=
    AC0Derives.struct_of_avail ⟨[], [clauseToAC02 (wphpTotalityClause m n u)]⟩
      List.mem_cons_self [] [clauseToAC02 (wphpTotalityClause m n u), totB]
      (fun _ h => by cases h)
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact List.mem_cons_self)
      (fun _ h => by cases h)
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h
        · rw [hcl_eq]; exact (by
            dsimp only [AC02Formula.hasNoXor]
            have haux : ∀ xs : List (Fin n), AC02Formula.hasNoXor.allNoXor
                (xs.map fun j => AC02Formula.var (wphpVar m n u j)) = true := by
              intro xs; induction xs with | nil => rfl | cons _ _ ih =>
                rw [List.map_cons]; dsimp only [AC02Formula.hasNoXor.allNoXor, AC02Formula.hasNoXor]
                exact ih
            exact haux (List.finRange n))
        · obtain rfl := List.mem_singleton.mp h; exact htotB_nx)
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun _ h => (by cases h), fun f hf => ?_⟩
          rcases List.mem_cons.mp hf with rfl | h
          · exact hcl_d
          · obtain rfl := List.mem_singleton.mp h; exact htotB_d)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          have h1 := hcl_sz; have h2 := htotB_sz; omega)
  have hmid := AC0DerivesL.chain hall (AC0DerivesL.append horL (AC0DerivesL.chain hhyp hw2))
  exact (AC0DerivesL.chain hmid (AC0Derives.cut_of_avail
      (clauseToAC02 (wphpTotalityClause m n u)) [] [totB]
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun _ h => (by cases h), fun f hf => ?_⟩
          obtain rfl := List.mem_singleton.mp hf; exact htotB_d)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          have h2 := htotB_sz; omega))).steps_le
    (by omega)

/-- Base `AC⁰`-Frege injectivity derivation for `basePosDNFRel m n` from `wphpSurplusCNF m n`
for any `u₁ ≠ u₂` and `j : Fin n` in `17` steps at depth `≤ d` (`2 ≤ d`). -/
theorem ac0_basePosDNFRel_injectivity {m n d w : Nat} {avail : List (AC0Sequent (m * n))}
    {u₁ u₂ : Fin m} (hne : u₁ ≠ u₂) (j : Fin n) (hd : 2 ≤ d) (hw : 16 ≤ w) :
    AC0Derives (wphpSurplusCNF m n) d avail w
      (ac0RelInjectivity (basePosDNFRel m n).toAC0Rel u₁ u₂ j) 17 := by
  let B := basePosDNFRel m n
  have hcl_ord : ∀ (a b : Fin m), a.val < b.val →
      AC0Derives (wphpSurplusCNF m n) d avail w
        ⟨[.var (wphpVar m n a j), .var (wphpVar m n b j)], []⟩ 10 := by
    intro a b hlt
    let va := wphpVar m n a j
    let vb := wphpVar m n b j
    have hneg : ∀ v : Fin (m * n),
        AC0Derives (wphpSurplusCNF m n) d avail w ⟨[.neg (.var v), .var v], []⟩ 2 := by
      intro v
      have hax : AC0Derives (wphpSurplusCNF m n) d avail w ⟨[.var v], [.var v]⟩ 1 :=
        AC0Derives.ax (.var v) rfl
          (by rw [pww_ac0Seq_depth_le_iff]; exact ⟨fun _ h => by
                obtain rfl := List.mem_singleton.mp h; exact Nat.zero_le _,
              fun _ h => by obtain rfl := List.mem_singleton.mp h; exact Nat.zero_le _⟩)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      have hnL : AC0Derives (wphpSurplusCNF m n) d (⟨[.var v], [.var v]⟩ :: avail) w
          ⟨[.neg (.var v), .var v], []⟩ 1 :=
        AC0Derives.negL_of_avail (.var v) [.var v] [] List.mem_cons_self
          (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => (by cases h)⟩
              rcases List.mem_cons.mp hf with rfl | h
              · exact Nat.zero_le _
              · obtain rfl := List.mem_singleton.mp h; exact Nat.zero_le _)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      exact (AC0DerivesL.chain hax hnL).steps_le (by omega)
    have hs1 : AC0Derives (wphpSurplusCNF m n) d (⟨[.neg (.var va), .var va], []⟩ :: avail) w
        ⟨[.neg (.var va), .var va, .var vb], []⟩ 1 :=
      AC0Derives.struct_of_avail ⟨[.neg (.var va), .var va], []⟩ List.mem_cons_self
        [.neg (.var va), .var va, .var vb] []
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h
          · exact List.mem_cons_self
          · obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun _ h => by cases h)
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h
          · rfl
          · rcases List.mem_cons.mp h with rfl | h2
            · rfl
            · obtain rfl := List.mem_singleton.mp h2; rfl)
        (fun _ h => by cases h)
        (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => (by cases h)⟩
            rcases List.mem_cons.mp hf with rfl | h
            · exact Nat.zero_le _
            · rcases List.mem_cons.mp h with rfl | h2
              · exact Nat.zero_le _
              · obtain rfl := List.mem_singleton.mp h2; exact Nat.zero_le _)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
    have hs2 : AC0Derives (wphpSurplusCNF m n) d (⟨[.neg (.var vb), .var vb], []⟩ :: avail) w
        ⟨[.neg (.var vb), .var va, .var vb], []⟩ 1 :=
      AC0Derives.struct_of_avail ⟨[.neg (.var vb), .var vb], []⟩ List.mem_cons_self
        [.neg (.var vb), .var va, .var vb] []
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h
          · exact List.mem_cons_self
          · obtain rfl := List.mem_singleton.mp h
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun _ h => by cases h)
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h
          · rfl
          · rcases List.mem_cons.mp h with rfl | h2
            · rfl
            · obtain rfl := List.mem_singleton.mp h2; rfl)
        (fun _ h => by cases h)
        (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => (by cases h)⟩
            rcases List.mem_cons.mp hf with rfl | h
            · exact Nat.zero_le _
            · rcases List.mem_cons.mp h with rfl | h2
              · exact Nat.zero_le _
              · obtain rfl := List.mem_singleton.mp h2; exact Nat.zero_le _)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
    have hboth := AC0DerivesL.append (AC0DerivesL.chain (hneg va) hs1)
      (AC0DerivesL.chain (hneg vb) hs2)
    have hcl_eq : clauseToAC02 (wphpInjectivityClause m n a b j) =
        .orList [.neg (.var va), .neg (.var vb)] := rfl
    have horL : AC0Derives (wphpSurplusCNF m n) d
        ([⟨[.neg (.var va), .var va, .var vb], []⟩,
          ⟨[.neg (.var vb), .var va, .var vb], []⟩] ++ avail) w
        ⟨[clauseToAC02 (wphpInjectivityClause m n a b j), .var va, .var vb], []⟩ 1 := by
      rw [hcl_eq]
      exact AC0Derives.orL_of_avail [.neg (.var va), .neg (.var vb)] [.var va, .var vb] []
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h
          · rfl
          · obtain rfl := List.mem_singleton.mp h; rfl)
        (fun _ h => by cases h)
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h
          · exact List.mem_cons_self
          · obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => (by cases h)⟩
            rcases List.mem_cons.mp hf with rfl | h
            · rw [← hcl_eq]; exact Nat.le_trans (le_of_eq (clauseToAC02_depth _)) (by omega)
            · rcases List.mem_cons.mp h with rfl | h2
              · exact Nat.zero_le _
              · obtain rfl := List.mem_singleton.mp h2; exact Nat.zero_le _)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
    have hcl_sz : (clauseToAC02 (wphpInjectivityClause m n a b j)).size = 5 := rfl
    have hva_sz : (AC02Formula.var va).size = 1 := rfl
    have hvb_sz : (AC02Formula.var vb).size = 1 := rfl
    have hhyp : AC0Derives (wphpSurplusCNF m n) d
        ([⟨[.neg (.var va), .var va, .var vb], []⟩,
          ⟨[.neg (.var vb), .var va, .var vb], []⟩] ++ avail) w
        ⟨[], [clauseToAC02 (wphpInjectivityClause m n a b j)]⟩ 1 :=
      AC0Derives.hyp (wphpInjectivityClause m n a b j) (wphpInjectivityClause_mem hlt j)
        (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun _ h => (by cases h), fun f hf => ?_⟩
            obtain rfl := List.mem_singleton.mp hf
            exact Nat.le_trans (le_of_eq (clauseToAC02_depth _)) (by omega))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; rw [hcl_sz]; omega)
    have hw_hyp : AC0Derives (wphpSurplusCNF m n) d
        ([⟨[], [clauseToAC02 (wphpInjectivityClause m n a b j)]⟩] ++
          ([⟨[.neg (.var va), .var va, .var vb], []⟩,
            ⟨[.neg (.var vb), .var va, .var vb], []⟩] ++ avail)) w
        ⟨[.var va, .var vb], [clauseToAC02 (wphpInjectivityClause m n a b j)]⟩ 1 :=
      AC0Derives.struct_of_avail ⟨[], [clauseToAC02 (wphpInjectivityClause m n a b j)]⟩
        List.mem_cons_self [.var va, .var vb] [clauseToAC02 (wphpInjectivityClause m n a b j)]
        (fun _ h => by cases h) (fun _ h => h)
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | h
          · rfl
          · obtain rfl := List.mem_singleton.mp h; rfl)
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rw [hcl_eq]; rfl)
        (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
            · rcases List.mem_cons.mp hf with rfl | h
              · exact Nat.zero_le _
              · obtain rfl := List.mem_singleton.mp h; exact Nat.zero_le _
            · obtain rfl := List.mem_singleton.mp hf
              exact Nat.le_trans (le_of_eq (clauseToAC02_depth _)) (by omega))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            rw [hva_sz, hvb_sz, hcl_sz]; omega)
    have hmid := AC0DerivesL.chain hboth (AC0DerivesL.append horL (AC0DerivesL.chain hhyp hw_hyp))
    exact (AC0DerivesL.chain hmid (AC0Derives.cut_of_avail
        (clauseToAC02 (wphpInjectivityClause m n a b j)) [.var va, .var vb] []
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
        (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => (by cases h)⟩
            rcases List.mem_cons.mp hf with rfl | h
            · exact Nat.zero_le _
            · obtain rfl := List.mem_singleton.mp h; exact Nat.zero_le _)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega))).steps_le
      (by omega)
  have hcl_pair : AC0Derives (wphpSurplusCNF m n) d avail w
      ⟨[.var (wphpVar m n u₁ j), .var (wphpVar m n u₂ j)], []⟩ 11 := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact (hcl_ord u₁ u₂ hlt).steps_le (by omega)
    · have hrev := hcl_ord u₂ u₁ hgt
      have hsw : AC0Derives (wphpSurplusCNF m n) d
          (⟨[.var (wphpVar m n u₂ j), .var (wphpVar m n u₁ j)], []⟩ :: avail) w
          ⟨[.var (wphpVar m n u₁ j), .var (wphpVar m n u₂ j)], []⟩ 1 :=
        AC0Derives.struct_of_avail _ List.mem_cons_self
          [.var (wphpVar m n u₁ j), .var (wphpVar m n u₂ j)] []
          (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self)
          (fun _ h => by cases h)
          (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h
            · rfl
            · obtain rfl := List.mem_singleton.mp h; rfl)
          (fun _ h => by cases h)
          (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => (by cases h)⟩
              rcases List.mem_cons.mp hf with rfl | h
              · exact Nat.zero_le _
              · obtain rfl := List.mem_singleton.mp h; exact Nat.zero_le _)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
      exact (AC0DerivesL.chain hrev hsw).steps_le (by omega)
  let v₁ := wphpVar m n u₁ j
  let v₂ := wphpVar m n u₂ j
  have hv1_sz : (AC02Formula.var v₁).size = 1 := rfl
  have hv2_sz : (AC02Formula.var v₂).size = 1 := rfl
  have ha1_sz : (posConjToAC02 [v₁]).size = 2 := rfl
  have ha2_sz : (posConjToAC02 [v₂]).size = 2 := rfl
  have hb1_sz : (B.toAC0Rel u₁ j).size = 3 := rfl
  have hb2_sz : (B.toAC0Rel u₂ j).size = 3 := rfl
  have ha1 : AC0Derives (wphpSurplusCNF m n) d
      (⟨[.var v₁, .var v₂], []⟩ :: avail) w ⟨[posConjToAC02 [v₁], .var v₂], []⟩ 1 :=
    AC0Derives.andL_of_avail 0 [.var v₁] [.var v₂] [] (Nat.zero_lt_succ 0)
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rfl) List.mem_cons_self
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => (by cases h)⟩
          rcases List.mem_cons.mp hf with rfl | h
          · exact Nat.le_trans (posConjToAC02_depth_le [v₁]) (by omega)
          · obtain rfl := List.mem_singleton.mp h; exact Nat.zero_le _)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          change (posConjToAC02 [v₁]).size + ((AC02Formula.var v₂).size + 0) + 0 + 1 ≤ w
          omega)
  have ho1 : AC0Derives (wphpSurplusCNF m n) d
      (⟨[posConjToAC02 [v₁], .var v₂], []⟩ :: avail) w ⟨[B.toAC0Rel u₁ j, .var v₂], []⟩ 1 :=
    AC0Derives.orL_of_avail [posConjToAC02 [v₁]] [.var v₂] []
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rfl) (fun _ h => by cases h)
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact List.mem_cons_self)
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => (by cases h)⟩
          rcases List.mem_cons.mp hf with rfl | h
          · exact Nat.le_trans (posDNFToAC02_depth_le [[v₁]]) hd
          · obtain rfl := List.mem_singleton.mp h; exact Nat.zero_le _)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          change (B.toAC0Rel u₁ j).size + ((AC02Formula.var v₂).size + 0) + 0 + 1 ≤ w
          omega)
  have hsw1 : AC0Derives (wphpSurplusCNF m n) d
      (⟨[B.toAC0Rel u₁ j, .var v₂], []⟩ :: avail) w ⟨[.var v₂, B.toAC0Rel u₁ j], []⟩ 1 :=
    AC0Derives.struct_of_avail _ List.mem_cons_self [.var v₂, B.toAC0Rel u₁ j] []
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self)
      (fun _ h => by cases h)
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h
        · rfl
        · obtain rfl := List.mem_singleton.mp h; exact posDNFToAC02_hasNoXor _)
      (fun _ h => by cases h)
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => (by cases h)⟩
          rcases List.mem_cons.mp hf with rfl | h
          · exact Nat.zero_le _
          · obtain rfl := List.mem_singleton.mp h; exact Nat.le_trans (posDNFToAC02_depth_le _) hd)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have ha2 : AC0Derives (wphpSurplusCNF m n) d
      (⟨[.var v₂, B.toAC0Rel u₁ j], []⟩ :: avail) w
      ⟨[posConjToAC02 [v₂], B.toAC0Rel u₁ j], []⟩ 1 :=
    AC0Derives.andL_of_avail 0 [.var v₂] [B.toAC0Rel u₁ j] [] (Nat.zero_lt_succ 0)
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rfl) List.mem_cons_self
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => (by cases h)⟩
          rcases List.mem_cons.mp hf with rfl | h
          · exact Nat.le_trans (posConjToAC02_depth_le [v₂]) (by omega)
          · obtain rfl := List.mem_singleton.mp h; exact Nat.le_trans (posDNFToAC02_depth_le _) hd)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          change (posConjToAC02 [v₂]).size + ((B.toAC0Rel u₁ j).size + 0) + 0 + 1 ≤ w
          omega)
  have ho2 : AC0Derives (wphpSurplusCNF m n) d
      (⟨[posConjToAC02 [v₂], B.toAC0Rel u₁ j], []⟩ :: avail) w
      ⟨[B.toAC0Rel u₂ j, B.toAC0Rel u₁ j], []⟩ 1 :=
    AC0Derives.orL_of_avail [posConjToAC02 [v₂]] [B.toAC0Rel u₁ j] []
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact posDNFToAC02_hasNoXor _)
      (fun _ h => by cases h)
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact List.mem_cons_self)
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => (by cases h)⟩
          rcases List.mem_cons.mp hf with rfl | h
          · exact Nat.le_trans (posDNFToAC02_depth_le [[v₂]]) hd
          · obtain rfl := List.mem_singleton.mp h; exact Nat.le_trans (posDNFToAC02_depth_le _) hd)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          change (B.toAC0Rel u₂ j).size + ((B.toAC0Rel u₁ j).size + 0) + 0 + 1 ≤ w
          omega)
  have hsw2 : AC0Derives (wphpSurplusCNF m n) d
      (⟨[B.toAC0Rel u₂ j, B.toAC0Rel u₁ j], []⟩ :: avail) w
      (ac0RelInjectivity B.toAC0Rel u₁ u₂ j) 1 :=
    AC0Derives.struct_of_avail _ List.mem_cons_self [B.toAC0Rel u₁ j, B.toAC0Rel u₂ j] []
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self)
      (fun _ h => by cases h)
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h
        · exact posDNFToAC02_hasNoXor _
        · obtain rfl := List.mem_singleton.mp h; exact posDNFToAC02_hasNoXor _)
      (fun _ h => by cases h)
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun _ h => (by cases h)⟩
          rcases List.mem_cons.mp hf with rfl | h
          · exact Nat.le_trans (posDNFToAC02_depth_le _) hd
          · obtain rfl := List.mem_singleton.mp h; exact Nat.le_trans (posDNFToAC02_depth_le _) hd)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  have hc1 := AC0DerivesL.chain hcl_pair ha1
  have hc2 := AC0DerivesL.chain (AC0DerivesL.chain hc1 ho1) hsw1
  have hc3 := AC0DerivesL.chain (AC0DerivesL.chain hc2 ha2) ho2
  exact (AC0DerivesL.chain hc3 hsw2).steps_le (by omega)

/-- Off-diagonal index triples `(u₁, u₂, j)` with `u₁ ≠ u₂ : Fin M` and `j : Fin n`. -/
def iterInjTriples (M n : Nat) : List (Fin M × Fin M × Fin n) :=
  (List.finRange M).flatMap fun u₁ =>
    ((List.finRange M).filter fun u₂ => decide (u₁ ≠ u₂)).flatMap fun u₂ =>
      (List.finRange n).map fun j => (u₁, u₂, j)

/-- Every `(u₁, u₂, j) ∈ iterInjTriples M n` satisfies `u₁ ≠ u₂`. -/
theorem mem_iterInjTriples_ne {M n : Nat} {p : Fin M × Fin M × Fin n}
    (hp : p ∈ iterInjTriples M n) : p.1 ≠ p.2.1 := by
  dsimp only [iterInjTriples] at hp
  obtain ⟨u₁, _, h1⟩ := List.mem_flatMap.mp hp
  obtain ⟨u₂, hu₂, h2⟩ := List.mem_flatMap.mp h1
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
  exact of_decide_eq_true (List.mem_filter.mp hu₂).2

/-- Completeness of `iterInjTriples M n` for any `u₁ ≠ u₂` and `j : Fin n`. -/
theorem mem_iterInjTriples_of_ne {M n : Nat} {u₁ u₂ : Fin M} (hne : u₁ ≠ u₂) (j : Fin n) :
    (u₁, u₂, j) ∈ iterInjTriples M n := by
  dsimp only [iterInjTriples]
  refine List.mem_flatMap.mpr ⟨u₁, List.mem_finRange u₁, ?_⟩
  refine List.mem_flatMap.mpr ⟨u₂, List.mem_filter.mpr ⟨List.mem_finRange u₂, decide_eq_true hne⟩, ?_⟩
  exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩

/-- Length upper bound `(iterInjTriples M n).length ≤ M * M * n`. -/
theorem iterInjTriples_length_le (M n : Nat) : (iterInjTriples M n).length ≤ M * M * n := by
  dsimp only [iterInjTriples]
  refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange M) _ (M * n) fun u₁ _ => ?_) ?_
  · refine Nat.le_trans (wphp_flatMap_length_le_of
      ((List.finRange M).filter fun u₂ => decide (u₁ ≠ u₂)) _ n fun u₂ _ => ?_) ?_
    · rw [List.length_map, List.length_finRange]
    · exact Nat.mul_le_mul_right n (Nat.le_trans (List.length_filter_le _ _)
        (by rw [List.length_finRange]))
  · rw [List.length_finRange, ← Nat.mul_assoc]

/-- Iteratively doubled domain size `2^r * (2 * n)` defined recursively to keep types
definitionally aligned without `Fin.cast`. -/
def iterDoubleDomain (n : Nat) : Nat → Nat
  | 0 => 2 * n
  | r + 1 => 2 * iterDoubleDomain n r

/-- Closed form `iterDoubleDomain n r = 2 ^ r * (2 * n)`. -/
theorem iterDoubleDomain_eq (n : Nat) : ∀ r : Nat, iterDoubleDomain n r = 2 ^ r * (2 * n)
  | 0 => by simp [iterDoubleDomain]
  | r + 1 => by
      dsimp only [iterDoubleDomain]
      rw [iterDoubleDomain_eq n r, Nat.pow_succ', Nat.mul_assoc]

/-- Iterated PWW halving relation: composes `r` times starting from `basePosDNFRel (2 * n) n`,
giving a positive-DNF relation from `[2^r * (2 * n)]` into `[n]` over `2 * n * n` variables. -/
def iterDoubleRel (n : Nat) : (r : Nat) → PosDNFRel (2 * n * n) (iterDoubleDomain n r) n
  | 0 => basePosDNFRel (2 * n) n
  | r + 1 => stepDoublePosDNFRel (basePosDNFRel (2 * n) n) (iterDoubleRel n r)

/-- Width bound `≤ r + 1` for every conjunction in `iterDoubleRel n r`. -/
theorem iterDoubleRel_width_le (n : Nat) :
    ∀ (r : Nat) (u : Fin (iterDoubleDomain n r)) (j : Fin n) (t : PosConj (2 * n * n)),
      t ∈ iterDoubleRel n r u j → t.length ≤ r + 1
  | 0, u, j, _t, ht => basePosDNFRel_width_le u j ht
  | r + 1, u, j, _t, ht =>
      stepDoublePosDNFRel_width_le
        (fun v j' _s hs => basePosDNFRel_width_le v j' hs)
        (iterDoubleRel_width_le n r) u j ht

/-- Length bound `≤ n ^ r` for every `PosDNF` entry of `iterDoubleRel n r`. -/
theorem iterDoubleRel_length_le (n : Nat) :
    ∀ (r : Nat) (u : Fin (iterDoubleDomain n r)) (j : Fin n),
      (iterDoubleRel n r u j).length ≤ n ^ r
  | 0, u, j => by
      dsimp only [iterDoubleRel]
      rw [Nat.pow_zero]
      exact (@basePosDNFRel_length_eq (2 * n) n u j).le
  | r + 1, u, j => by
      dsimp only [iterDoubleRel]
      have h := stepDoublePosDNFRel_length_le (R := iterDoubleRel n r)
        (base := basePosDNFRel (2 * n) n)
        (iterDoubleRel_length_le n r)
        (fun v j' => (@basePosDNFRel_length_eq (2 * n) n v j').le) u j
      rw [Nat.mul_one] at h
      calc (stepDoublePosDNFRel (basePosDNFRel (2 * n) n) (iterDoubleRel n r) u j).length
          ≤ n * n ^ r := h
        _ = n ^ r * n := Nat.mul_comm _ _
        _ = n ^ (r + 1) := (Nat.pow_succ _ _).symm

/-- Monotonicity of `composeAC0SizeCap` in `L₁`, `L₂`, `W₁`, `W₂`. -/
theorem composeAC0SizeCap_mono {B C L₁ L₁' L₂ L₂' W₁ W₁' W₂ W₂' : Nat}
    (hL1 : L₁ ≤ L₁') (hL2 : L₂ ≤ L₂') (hW1 : W₁ ≤ W₁') (hW2 : W₂ ≤ W₂') :
    composeAC0SizeCap B C L₁ L₂ W₁ W₂ ≤ composeAC0SizeCap B C L₁' L₂' W₁' W₂' := by
  dsimp only [composeAC0SizeCap]
  have hU : W₁ + W₂ + 2 ≤ W₁' + W₂' + 2 := by omega
  have h1 : B * (L₁ + 1) ≤ B * (L₁' + 1) := Nat.mul_le_mul_left B (by omega)
  have h2 : C * (L₂ + 1) ≤ C * (L₂' + 1) := Nat.mul_le_mul_left C (by omega)
  have h12 : B * (L₁ + 1) * (L₂ + 1) ≤ B * (L₁' + 1) * (L₂' + 1) := Nat.mul_le_mul h1 (by omega)
  have hcoef : (C + 1) * (B * (L₁ + 1) * (L₂ + 1) + 1) + B * (L₁ + 1) + C * (L₂ + 1) + 4 ≤
      (C + 1) * (B * (L₁' + 1) * (L₂' + 1) + 1) + B * (L₁' + 1) + C * (L₂' + 1) + 4 := by
    have ha := Nat.mul_le_mul_left (C + 1) (Nat.add_le_add_right h12 1)
    omega
  exact Nat.add_le_add_right (Nat.mul_le_mul hcoef hU) 8

/-- List of all totality sequents for `iterDoubleRel n r`. -/
def iterTotSeqs (n r : Nat) : List (AC0Sequent (2 * n * n)) :=
  (List.finRange (iterDoubleDomain n r)).map fun u =>
    ac0RelTotality (iterDoubleRel n r).toAC0Rel u

/-- List of all off-diagonal injectivity sequents for `iterDoubleRel n r`. -/
def iterInjSeqs (n r : Nat) : List (AC0Sequent (2 * n * n)) :=
  (iterInjTriples (iterDoubleDomain n r) n).map fun p =>
    ac0RelInjectivity (iterDoubleRel n r).toAC0Rel p.1 p.2.1 p.2.2

/-- Cumulative list of totality and injectivity sequents from stage `0` through `r`. -/
def iterDoubleAvailSeqs (n : Nat) : Nat → List (AC0Sequent (2 * n * n))
  | 0 => iterTotSeqs n 0 ++ iterInjSeqs n 0
  | r + 1 => iterDoubleAvailSeqs n r ++ (iterTotSeqs n (r + 1) ++ iterInjSeqs n (r + 1))

private theorem mem_totMap_of {N M n : Nat} (R : PosDNFRel N M n) (u : Fin M) :
    ac0RelTotality R.toAC0Rel u ∈ (List.finRange M).map (fun x => ac0RelTotality R.toAC0Rel x) :=
  List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩

private theorem mem_injMap_of_ne {N M n : Nat} (R : PosDNFRel N M n)
    {u₁ u₂ : Fin M} (hne : u₁ ≠ u₂) (j : Fin n) :
    ac0RelInjectivity R.toAC0Rel u₁ u₂ j ∈
      (iterInjTriples M n).map (fun p => ac0RelInjectivity R.toAC0Rel p.1 p.2.1 p.2.2) :=
  List.mem_map.mpr ⟨(u₁, u₂, j), mem_iterInjTriples_of_ne hne j, rfl⟩

/-- Stage-`0` totality sequent membership in `iterDoubleAvailSeqs n r`. -/
theorem mem_baseTot_iterDoubleAvail (n : Nat) (u : Fin (2 * n)) :
    ∀ r : Nat, ac0RelTotality (basePosDNFRel (2 * n) n).toAC0Rel u ∈ iterDoubleAvailSeqs n r
  | 0 => List.mem_append_left _ (mem_totMap_of (basePosDNFRel (2 * n) n) u)
  | r + 1 => List.mem_append_left _ (mem_baseTot_iterDoubleAvail n u r)

/-- Stage-`0` injectivity sequent membership in `iterDoubleAvailSeqs n r`. -/
theorem mem_baseInj_iterDoubleAvail (n : Nat) {v₁ v₂ : Fin (2 * n)} (hne : v₁ ≠ v₂)
    (j : Fin n) : ∀ r : Nat,
    ac0RelInjectivity (basePosDNFRel (2 * n) n).toAC0Rel v₁ v₂ j ∈ iterDoubleAvailSeqs n r
  | 0 => List.mem_append_right _ (mem_injMap_of_ne (basePosDNFRel (2 * n) n) hne j)
  | r + 1 => List.mem_append_left _ (mem_baseInj_iterDoubleAvail n hne j r)

/-- Stage-`r` totality sequent membership in `iterDoubleAvailSeqs n r`. -/
theorem mem_tot_iterDoubleAvail (n : Nat) : ∀ (r : Nat) (u : Fin (iterDoubleDomain n r)),
    ac0RelTotality (iterDoubleRel n r).toAC0Rel u ∈ iterDoubleAvailSeqs n r
  | 0, u => mem_baseTot_iterDoubleAvail n u 0
  | r + 1, u => List.mem_append_right _ (List.mem_append_left _
      (mem_totMap_of (iterDoubleRel n (r + 1)) u))

/-- Stage-`r` injectivity sequent membership in `iterDoubleAvailSeqs n r`. -/
theorem mem_inj_iterDoubleAvail (n : Nat) :
    ∀ (r : Nat) {u₁ u₂ : Fin (iterDoubleDomain n r)}, u₁ ≠ u₂ → ∀ j : Fin n,
      ac0RelInjectivity (iterDoubleRel n r).toAC0Rel u₁ u₂ j ∈ iterDoubleAvailSeqs n r
  | 0, _, _, hne, j => mem_baseInj_iterDoubleAvail n hne j 0
  | r + 1, _, _, hne, j => List.mem_append_right _ (List.mem_append_right _
      (mem_injMap_of_ne (iterDoubleRel n (r + 1)) hne j))

/-- Step budget per stage `r + 1` in `ac0_iterDouble_all`. -/
def iterLevelAC0Steps (n r : Nat) : Nat :=
  iterDoubleDomain n (r + 1) * (n * (n ^ r * (n * (1 * (4 * ((r + 1) + 1) + 4) + 1) + 3) + 1) + 3) +
  (iterDoubleDomain n (r + 1) * iterDoubleDomain n (r + 1) * n) *
    ((n * n ^ r * 1) * ((n * n ^ r * 1) * (4 * ((r + 1) + 1) + 10) + 2) + 1)

/-- Cumulative step budget across stages `0 .. r` in `ac0_iterDouble_all`. -/
def iterChainAC0Steps (n : Nat) : Nat → Nat
  | 0 => (2 * n) * (4 * n + 4) + ((2 * n) * (2 * n) * n) * 17
  | r + 1 => iterChainAC0Steps n r + iterLevelAC0Steps n r

/-- Depth-`≤ 3` `AC⁰`-Frege derivation of all totality and injectivity sequents of
`iterDoubleRel n r` for `0 ≤ r ≤ R` from `wphpSurplusCNF (2 * n) n`. -/
theorem ac0_iterDouble_all (n R d w : Nat) (hn : 1 ≤ n) (hd : 3 ≤ d)
    (hw : 4 * composeAC0SizeCap n n (n ^ R) 1 (R + 1) 1 ≤ w) :
    ∀ (r : Nat), r ≤ R →
      AC0DerivesL (wphpSurplusCNF (2 * n) n) d [] w (iterDoubleAvailSeqs n r)
        (iterChainAC0Steps n r)
  | 0, _ => by
      have hw0 : 4 * (n + 1) + 4 ≤ w := by
        have hcap : n + 2 ≤ composeAC0SizeCap n n (n ^ R) 1 (R + 1) 1 := by
          dsimp only [composeAC0SizeCap]
          have hm := Nat.mul_le_mul_left ((n + 1) * (n * (n ^ R + 1) * (1 + 1) + 1) +
            n * (n ^ R + 1) + n * (1 + 1) + 4) (show 1 ≤ R + 1 + 1 + 2 by omega)
          rw [Nat.mul_one] at hm
          have h3 : n ≤ n * (1 + 1) := by omega
          omega
        omega
      have hw16 : 16 ≤ w := by
        dsimp only [composeAC0SizeCap] at hw; omega
      have htot : AC0DerivesL (wphpSurplusCNF (2 * n) n) d [] w (iterTotSeqs n 0)
          ((2 * n) * (4 * n + 4)) := by
        dsimp only [iterTotSeqs, iterDoubleDomain, iterDoubleRel]
        exact AC0DerivesL.map (List.finRange (2 * n)) _ (4 * n + 4)
          (fun u _ => ac0_basePosDNFRel_totality u hd hw0) |>.steps_le
          (by rw [List.length_finRange])
      have hinj : AC0DerivesL (wphpSurplusCNF (2 * n) n) d [] w (iterInjSeqs n 0)
          (((2 * n) * (2 * n) * n) * 17) := by
        dsimp only [iterInjSeqs, iterDoubleDomain, iterDoubleRel]
        exact AC0DerivesL.map (iterInjTriples (2 * n) n) _ 17
          (fun p hp => ac0_basePosDNFRel_injectivity (mem_iterInjTriples_ne hp) p.2.2
            (by omega) hw16) |>.steps_le
          (Nat.mul_le_mul_right 17 (iterInjTriples_length_le (2 * n) n))
      exact AC0DerivesL.append htot hinj
  | r + 1, hrR => by
      have ih := ac0_iterDouble_all n R d w hn hd hw r (by omega)
      have hpow : n ^ r ≤ n ^ R := Nat.pow_le_pow_right hn (by omega)
      have hw_r : 4 * composeAC0SizeCap n n (n ^ r) 1 (r + 1) 1 ≤ w :=
        Nat.le_trans (Nat.mul_le_mul_left 4
          (composeAC0SizeCap_mono hpow (Nat.le_refl 1) (by omega) (Nat.le_refl 1))) hw
      have htot : AC0DerivesL (wphpSurplusCNF (2 * n) n) d (iterDoubleAvailSeqs n r) w
          (iterTotSeqs n (r + 1))
          (iterDoubleDomain n (r + 1) *
            (n * (n ^ r * (n * (1 * (4 * ((r + 1) + 1) + 4) + 1) + 3) + 1) + 3)) := by
        dsimp only [iterTotSeqs, iterDoubleRel]
        exact AC0DerivesL.map (List.finRange (iterDoubleDomain n (r + 1))) _ _
          (fun u _ => stepDoublePosDNFRel_totality_ac0 (basePosDNFRel (2 * n) n)
            (iterDoubleRel n r) u hd
            (iterDoubleRel_width_le n r) (iterDoubleRel_length_le n r)
            (fun v j _s hs => basePosDNFRel_width_le v j hs)
            (fun v j => (@basePosDNFRel_length_eq (2 * n) n v j).le)
            hw_r
            (fun y => mem_tot_iterDoubleAvail n r y)
            (fun v => mem_baseTot_iterDoubleAvail n v r)) |>.steps_le
          (by rw [List.length_finRange])
      have hinj : AC0DerivesL (wphpSurplusCNF (2 * n) n) d (iterDoubleAvailSeqs n r) w
          (iterInjSeqs n (r + 1))
          ((iterDoubleDomain n (r + 1) * iterDoubleDomain n (r + 1) * n) *
            ((n * n ^ r * 1) * ((n * n ^ r * 1) * (4 * ((r + 1) + 1) + 10) + 2) + 1)) := by
        dsimp only [iterInjSeqs, iterDoubleRel]
        exact AC0DerivesL.map (iterInjTriples (iterDoubleDomain n (r + 1)) n) _ _
          (fun p hp => stepDoublePosDNFRel_injectivity_ac0 (basePosDNFRel (2 * n) n)
            (iterDoubleRel n r) (mem_iterInjTriples_ne hp) p.2.2 (by omega)
            (iterDoubleRel_width_le n r) (iterDoubleRel_length_le n r)
            (fun v j' _s hs => basePosDNFRel_width_le v j' hs)
            (fun v j' => (@basePosDNFRel_length_eq (2 * n) n v j').le)
            hw_r
            (fun {y₁ y₂} hy z => mem_inj_iterDoubleAvail n r hy z)
            (fun {v₁ v₂} hv => mem_baseInj_iterDoubleAvail n hv p.2.2 r)) |>.steps_le
          (Nat.mul_le_mul_right _ (iterInjTriples_length_le (iterDoubleDomain n (r + 1)) n))
      exact AC0DerivesL.chain_keep ih (by rw [List.append_nil]; exact AC0DerivesL.append htot hinj)

private theorem pww_substAC02List_eq_map {A B : Nat} (σ : Fin A → AC02Formula B)
    (fs : List (AC02Formula A)) :
    substAC02List σ fs = fs.map (substAC02Formula σ) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      dsimp only [substAC02List]
      rw [List.map_cons, ih]

/-- Helper lemma: `substAC02Formula (R.toSubst hn) (clauseToAC02 (wphpTotalityClause M n i))`
equals the `orList` totality formula of `R.toAC0Rel i`. -/
theorem substAC02_wphpTotality {N M n : Nat} (hn : 0 < n) (R : PosDNFRel N M n) (i : Fin M) :
    substAC02Formula (R.toSubst hn) (clauseToAC02 (wphpTotalityClause M n i)) =
      .orList ((List.finRange n).map (R.toAC0Rel i)) := by
  dsimp only [substAC02Formula, clauseToAC02, wphpTotalityClause,
    ParallelKtAndWeakProofBarrier.weakPhpTotalityClause]
  rw [pww_substAC02List_eq_map, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  dsimp only [Function.comp_def, litToAC02]
  simp only [↓reduceIte, substAC02Formula]
  exact posDNFRel_toSubst_wphpVar hn R i j

/-- Helper lemma: `substAC02Formula (R.toSubst hn) (clauseToAC02 (wphpInjectivityClause M n i₁ i₂ j))`
equals `.orList [.neg (R.toAC0Rel i₁ j), .neg (R.toAC0Rel i₂ j)]`. -/
theorem substAC02_wphpInjectivity {N M n : Nat} (hn : 0 < n) (R : PosDNFRel N M n)
    (i₁ i₂ : Fin M) (j : Fin n) :
    substAC02Formula (R.toSubst hn) (clauseToAC02 (wphpInjectivityClause M n i₁ i₂ j)) =
      .orList [.neg (R.toAC0Rel i₁ j), .neg (R.toAC0Rel i₂ j)] := by
  dsimp only [wphpInjectivityClause, ParallelKtAndWeakProofBarrier.weakPhpInjectivityClause,
    clauseToAC02, List.map, litToAC02, substAC02Formula, substAC02List]
  simp only [Bool.false_eq_true, ↓reduceIte, substAC02Formula]
  congr 1
  have h1 : (R.toSubst hn) (ParallelKtAndWeakProofBarrier.weakPhpVar M n i₁ j) = R.toAC0Rel i₁ j :=
    posDNFRel_toSubst_wphpVar hn R i₁ j
  have h2 : (R.toSubst hn) (ParallelKtAndWeakProofBarrier.weakPhpVar M n i₂ j) = R.toAC0Rel i₂ j :=
    posDNFRel_toSubst_wphpVar hn R i₂ j
  rw [h1, h2]

/-- Derive the substituted totality clause `⇒ σ(C_tot(i))` in `1` `struct` step
from `ac0RelTotality R.toAC0Rel i ∈ avail`. -/
theorem ac0_posDNFRel_subst_totality_clause {N M n d w : Nat} {cnf : CNF N}
    {avail : List (AC0Sequent N)} (hn : 0 < n) (R : PosDNFRel N M n) (i : Fin M)
    (hd : 3 ≤ d) (htot : ac0RelTotality R.toAC0Rel i ∈ avail)
    (hw : (AC02Formula.orList ((List.finRange n).map (R.toAC0Rel i))).size + 1 ≤ w) :
    AC0Derives cnf d avail w
      ⟨[], [substAC02Formula (R.toSubst hn) (clauseToAC02 (wphpTotalityClause M n i))]⟩ 1 := by
  rw [substAC02_wphpTotality hn R i]
  exact AC0Derives.struct_of_avail (ac0RelTotality R.toAC0Rel i) htot [] _
    (fun _ h => by cases h) (fun _ h => h) (fun _ h => by cases h)
    (fun f hf => by
      obtain rfl := List.mem_singleton.mp hf
      dsimp only [AC02Formula.hasNoXor]
      have haux : ∀ xs : List (Fin n),
          AC02Formula.hasNoXor.allNoXor (xs.map (R.toAC0Rel i)) = true := by
        intro xs; induction xs with | nil => rfl | cons _ _ ih =>
          rw [List.map_cons]; dsimp only [AC02Formula.hasNoXor.allNoXor, PosDNFRel.toAC0Rel]
          rw [posDNFToAC02_hasNoXor, ih]; rfl
      exact haux (List.finRange n))
    (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun _ h => (by cases h), fun f hf => ?_⟩
        obtain rfl := List.mem_singleton.mp hf
        dsimp only [AC02Formula.depth]
        suffices hm : AC02Formula.depth.maxDepth ((List.finRange n).map (R.toAC0Rel i)) ≤ 2 by omega
        rw [pww_ac0MaxDepth_le_iff]
        intro g hg; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
        exact posDNFToAC02_depth_le _)
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)

/-- Derive the substituted injectivity clause `⇒ σ(C_inj(i₁, i₂, j))` in `5` steps at depth `≤ d`
(`4 ≤ d`) from `ac0RelInjectivity R.toAC0Rel i₁ i₂ j ∈ avail`. -/
theorem ac0_posDNFRel_subst_injectivity_clause {N M n d w : Nat} {cnf : CNF N}
    {avail : List (AC0Sequent N)} (hn : 0 < n) (R : PosDNFRel N M n)
    (i₁ i₂ : Fin M) (j : Fin n) (hd : 4 ≤ d)
    (hinj : ac0RelInjectivity R.toAC0Rel i₁ i₂ j ∈ avail)
    (hw : 4 * ((R.toAC0Rel i₁ j).size + (R.toAC0Rel i₂ j).size) + 8 ≤ w) :
    AC0Derives cnf d avail w
      ⟨[], [substAC02Formula (R.toSubst hn) (clauseToAC02 (wphpInjectivityClause M n i₁ i₂ j))]⟩
      5 := by
  rw [substAC02_wphpInjectivity hn R i₁ i₂ j]
  let φ₁ := R.toAC0Rel i₁ j
  let φ₂ := R.toAC0Rel i₂ j
  let cl : AC02Formula N := .orList [.neg φ₁, .neg φ₂]
  have hnx1 : φ₁.hasNoXor = true := posDNFToAC02_hasNoXor _
  have hnx2 : φ₂.hasNoXor = true := posDNFToAC02_hasNoXor _
  have hnx_cl : cl.hasNoXor = true := by
    dsimp only [cl, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor]
    rw [hnx1, hnx2]; rfl
  have hd1 : φ₁.depth ≤ 2 := posDNFToAC02_depth_le _
  have hd2 : φ₂.depth ≤ 2 := posDNFToAC02_depth_le _
  have hd_cl : cl.depth ≤ 4 := by
    dsimp only [cl, AC02Formula.depth, AC02Formula.depth.maxDepth]
    have hm : max (φ₁.depth + 1) (max (φ₂.depth + 1) 0) ≤ 3 := by omega
    omega
  have hφ₁s : φ₁.size = (R.toAC0Rel i₁ j).size := rfl
  have hφ₂s : φ₂.size = (R.toAC0Rel i₂ j).size := rfl
  have hsz_cl : cl.size = φ₁.size + φ₂.size + 3 := by
    dsimp only [cl, AC02Formula.size, AC02Formula.size.sumSize]
    omega
  have hfs_nx : ∀ f ∈ [AC02Formula.neg φ₁, AC02Formula.neg φ₂], f.hasNoXor = true := fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h
    · exact hnx1
    · obtain rfl := List.mem_singleton.mp h; exact hnx2
  have hs1 : AC0Derives cnf d avail w ⟨[φ₂], [.neg φ₁]⟩ 1 :=
    AC0Derives.negR_of_avail φ₁ [φ₂] [] hinj
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
          · obtain rfl := List.mem_singleton.mp hf; omega
          · obtain rfl := List.mem_singleton.mp hf; dsimp only [AC02Formula.depth]; omega)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
          rw [← hφ₁s, ← hφ₂s]; omega)
  have hs2 : AC0Derives cnf d (⟨[φ₂], [.neg φ₁]⟩ :: avail) w ⟨[φ₂], [cl]⟩ 1 :=
    AC0Derives.orR_of_avail 0 [.neg φ₁, .neg φ₂] [φ₂] [] (Nat.zero_lt_succ _) hfs_nx
      List.mem_cons_self
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun f hf => ?_, fun f hf => ?_⟩
          · obtain rfl := List.mem_singleton.mp hf; omega
          · obtain rfl := List.mem_singleton.mp hf; exact Nat.le_trans hd_cl hd)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          change φ₂.size + 0 + (cl.size + 0) + 1 ≤ w
          rw [← hφ₁s, ← hφ₂s] at hw; omega)
  have hs3 : AC0Derives cnf d (⟨[φ₂], [cl]⟩ :: avail) w ⟨[], [.neg φ₂, cl]⟩ 1 :=
    AC0Derives.negR_of_avail φ₂ [] [cl] List.mem_cons_self
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun _ h => (by cases h), fun f hf => ?_⟩
          rcases List.mem_cons.mp hf with rfl | h
          · dsimp only [AC02Formula.depth]; omega
          · obtain rfl := List.mem_singleton.mp h; exact Nat.le_trans hd_cl hd)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
          rw [← hφ₁s, ← hφ₂s] at hw; omega)
  have hs4 : AC0Derives cnf d (⟨[], [.neg φ₂, cl]⟩ :: avail) w ⟨[], [cl, cl]⟩ 1 :=
    AC0Derives.orR_of_avail 1 [.neg φ₁, .neg φ₂] [] [cl] (Nat.lt_succ_self 1) hfs_nx
      List.mem_cons_self
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun _ h => (by cases h), fun f hf => ?_⟩
          rcases List.mem_cons.mp hf with rfl | h
          · exact Nat.le_trans hd_cl hd
          · obtain rfl := List.mem_singleton.mp h; exact Nat.le_trans hd_cl hd)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          change 0 + (cl.size + (cl.size + 0)) + 1 ≤ w
          rw [← hφ₁s, ← hφ₂s] at hw; omega)
  have hs5 : AC0Derives cnf d (⟨[], [cl, cl]⟩ :: avail) w ⟨[], [cl]⟩ 1 :=
    AC0Derives.struct_of_avail _ List.mem_cons_self [] [cl]
      (fun _ h => by cases h)
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h
        · exact List.mem_cons_self
        · obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self)
      (fun _ h => by cases h)
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; exact hnx_cl)
      (by rw [pww_ac0Seq_depth_le_iff]; refine ⟨fun _ h => (by cases h), fun f hf => ?_⟩
          obtain rfl := List.mem_singleton.mp hf; exact Nat.le_trans hd_cl hd)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          rw [← hφ₁s, ← hφ₂s] at hw; omega)
  exact (AC0DerivesL.chain (AC0DerivesL.chain (AC0DerivesL.chain
    (AC0DerivesL.chain hs1 hs2) hs3) hs4) hs5).steps_le (by omega)

/-- For `1 ≤ n`, `n * n ≤ iterDoubleDomain n (ceilLog2 n)`. -/
theorem sq_le_iterDoubleDomain (n : Nat) (hn : 1 ≤ n) :
    n * n ≤ iterDoubleDomain n (BussPudlakLiarGame.ceilLog2 n) := by
  rw [iterDoubleDomain_eq]
  have hle : n ≤ 2 ^ BussPudlakLiarGame.ceilLog2 n :=
    BussPudlakLiarGame.le_two_pow_ceilLog2 n hn
  calc n * n ≤ 2 ^ BussPudlakLiarGame.ceilLog2 n * n := Nat.mul_le_mul_right n hle
    _ ≤ 2 ^ BussPudlakLiarGame.ceilLog2 n * (2 * n) :=
        Nat.mul_le_mul_left _ (by omega)

/-- Injective domain embedding `[n * n] → [iterDoubleDomain n (ceilLog2 n)]`. -/
def sqEmbedFin (n : Nat) (hn : 1 ≤ n) (i : Fin (n * n)) :
    Fin (iterDoubleDomain n (BussPudlakLiarGame.ceilLog2 n)) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (sq_le_iterDoubleDomain n hn)⟩

/-- Injectivity of `sqEmbedFin`. -/
theorem sqEmbedFin_inj {n : Nat} (hn : 1 ≤ n) {i₁ i₂ : Fin (n * n)}
    (heq : sqEmbedFin n hn i₁ = sqEmbedFin n hn i₂) : i₁ = i₂ := by
  have hval : (sqEmbedFin n hn i₁).val = (sqEmbedFin n hn i₂).val := congrArg Fin.val heq
  exact Fin.ext hval

/-- Iteratively doubled relation restricted to domain `[n * n] → [n]` for `WPHP_{n², n}`. -/
def iterDoubleSqRel (n : Nat) (hn : 1 ≤ n) : PosDNFRel (2 * n * n) (n * n) n :=
  fun i j => iterDoubleRel n (BussPudlakLiarGame.ceilLog2 n) (sqEmbedFin n hn i) j

/-- Variable substitution `Fin (n * n * n) → AC02Formula (2 * n * n)` induced by
`iterDoubleSqRel n hn`. -/
def pwwSubst (n : Nat) (hn : 1 ≤ n) : Fin (n * n * n) → AC02Formula (2 * n * n) :=
  (iterDoubleSqRel n hn).toSubst (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)

/-- Width cap for `pwwSubst n hn`. -/
theorem pwwSubst_hasNoXor (n : Nat) (hn : 1 ≤ n) (v : Fin (n * n * n)) :
    (pwwSubst n hn v).hasNoXor = true :=
  posDNFToAC02_hasNoXor _

/-- Alternation depth bound `≤ 2` for every formula substituted by `pwwSubst n hn`. -/
theorem pwwSubst_depth_le (n : Nat) (hn : 1 ≤ n) (v : Fin (n * n * n)) :
    (pwwSubst n hn v).depth ≤ 2 :=
  posDNFToAC02_depth_le _

/-- AST size bound for every formula substituted by `pwwSubst n hn`. -/
theorem pwwSubst_size_le (n : Nat) (hn : 1 ≤ n) (v : Fin (n * n * n)) :
    (pwwSubst n hn v).size ≤ n ^ BussPudlakLiarGame.ceilLog2 n * (BussPudlakLiarGame.ceilLog2 n + 2) + 1 := by
  dsimp only [pwwSubst, PosDNFRel.toSubst, PosDNFRel.toAC0Rel, iterDoubleSqRel]
  let R := BussPudlakLiarGame.ceilLog2 n
  have h1 := posDNFToAC02_size_le (W := R + 1)
    (iterDoubleRel n R (sqEmbedFin n hn (decodeWphpPigeon (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) v))
      (decodeWphpHole (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) v))
    (fun t ht => iterDoubleRel_width_le n R _ _ t ht)
  rw [show R + 1 + 1 = R + 2 from rfl] at h1
  have h2 := iterDoubleRel_length_le n R
    (sqEmbedFin n hn (decodeWphpPigeon (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) v))
    (decodeWphpHole (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) v)
  have h3 := Nat.mul_le_mul_right (R + 2) h2
  dsimp only [R] at h1 h3
  omega

/-- Uniform sequent-size bound `pwwSubstAC0Width n := 10 * composeAC0SizeCap n n (n^R) 1 (R+1) 1`
(`R = ceilLog2 n`), covering both the `iterDouble` chain and substituted `WPHP_{n²,n}` clauses. -/
def pwwSubstAC0Width (n : Nat) : Nat :=
  let R := BussPudlakLiarGame.ceilLog2 n
  10 * composeAC0SizeCap n n (n ^ R) 1 (R + 1) 1

/-- Depth-`≤ 4` `AC⁰`-Frege derivation in `wphpSurplusCNF (2 * n) n` of every substituted
clause `⇒ σ(C)` of `wphpSurplusCNF (n * n) n`. -/
theorem ac0_iterDouble_subst_hyps (n : Nat) (hn : 1 ≤ n) :
    let R := BussPudlakLiarGame.ceilLog2 n
    let w := pwwSubstAC0Width n
    let targets := (wphpSurplusCNF (n * n) n).map fun c =>
      (⟨[], [substAC02Formula (pwwSubst n hn) (clauseToAC02 c)]⟩ : AC0Sequent (2 * n * n))
    AC0DerivesL (wphpSurplusCNF (2 * n) n) 4 [] w targets
      (iterChainAC0Steps n R + (wphpSurplusCNF (n * n) n).length * 5) := by
  intro R w targets
  have hcap_le := composeAC0SizeCap_le_helpers n n (n ^ R) 1 (R + 1) 1
  let M := composeAC0SizeCap n n (n ^ R) 1 (R + 1) 1
  have hw4 : 4 * M ≤ w := by dsimp only [w, pwwSubstAC0Width, M, R]; omega
  have hchain := ac0_iterDouble_all n R 4 w hn (by decide) hw4 R (Nat.le_refl R)
  have hnpos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hsingle_sz : ∀ (u : Fin (iterDoubleDomain n R)) (j : Fin n),
      ((iterDoubleRel n R).toAC0Rel u j).size ≤ n ^ R * (R + 4) + 1 := by
    intro u j
    dsimp only [PosDNFRel.toAC0Rel]
    have h1 := posDNFToAC02_size_le (W := R + 1) (iterDoubleRel n R u j)
      (fun t ht => iterDoubleRel_width_le n R u j t ht)
    rw [show R + 1 + 1 = R + 2 from rfl] at h1
    have h2 := Nat.mul_le_mul_right (R + 2) (iterDoubleRel_length_le n R u j)
    have h3 : n ^ R * (R + 2) ≤ n ^ R * (R + 4) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hsingle_M : ∀ (u : Fin (iterDoubleDomain n R)) (j : Fin n),
      ((iterDoubleRel n R).toAC0Rel u j).size ≤ M := fun u j => by
    have hs := hsingle_sz u j
    have h1 : n ^ R * (R + 4) + 1 ≤ n * (n ^ R * (R + 4) + 1) + 1 := by
      have hm2 : 1 * (n ^ R * (R + 4) + 1) ≤ n * (n ^ R * (R + 4) + 1) :=
        Nat.mul_le_mul_right _ hn
      rw [Nat.one_mul] at hm2
      omega
    have hT := hcap_le.2.2.2.1
    rw [show R + 1 + 1 + 2 = R + 4 from rfl] at hT
    change n * (n ^ R * (R + 4) + 1) + 1 ≤ M at hT
    omega
  have hclauses : AC0DerivesL (wphpSurplusCNF (2 * n) n) 4 (iterDoubleAvailSeqs n R) w targets
      ((wphpSurplusCNF (n * n) n).length * 5) := by
    dsimp only [targets]
    refine AC0DerivesL.map (wphpSurplusCNF (n * n) n) _ 5 fun c hc => ?_
    dsimp only [wphpSurplusCNF, ParallelKtAndWeakProofBarrier.weakPhpCNF] at hc
    rcases List.mem_append.mp hc with ht | hi
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
      have htot_mem : ac0RelTotality (iterDoubleSqRel n hn).toAC0Rel i ∈
          iterDoubleAvailSeqs n R := by
        change ac0RelTotality (iterDoubleRel n R).toAC0Rel (sqEmbedFin n hn i) ∈
          iterDoubleAvailSeqs n R
        exact mem_tot_iterDoubleAvail n R (sqEmbedFin n hn i)
      have htot_sz : (AC02Formula.orList ((List.finRange n).map
          ((iterDoubleSqRel n hn).toAC0Rel i))).size + 1 ≤ w := by
        dsimp only [AC02Formula.size]
        have hsum := pww_ac0SumSize_le_of ((List.finRange n).map
            ((iterDoubleSqRel n hn).toAC0Rel i))
          (n ^ R * (R + 4) + 1) fun f hf => by
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
            exact hsingle_sz (sqEmbedFin n hn i) j
        rw [List.length_map, List.length_finRange] at hsum
        have hT := hcap_le.2.2.2.1
        rw [show R + 1 + 1 + 2 = R + 4 from rfl] at hT
        change n * (n ^ R * (R + 4) + 1) + 1 ≤ M at hT
        have hw10 : w = 10 * M := rfl
        have hM8 : 8 ≤ M := by dsimp only [M, composeAC0SizeCap]; omega
        omega
      exact (ac0_posDNFRel_subst_totality_clause hnpos (iterDoubleSqRel n hn) i
        (by decide) htot_mem htot_sz).steps_le (by omega)
    · obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hi
      obtain ⟨i₂, hi₂, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
      have hlt : i₁.val < i₂.val := of_decide_eq_true (List.mem_filter.mp hi₂).2
      have hne : sqEmbedFin n hn i₁ ≠ sqEmbedFin n hn i₂ := fun heq => by
        have hval := congrArg Fin.val heq
        dsimp only [sqEmbedFin] at hval
        omega
      have hinj_mem : ac0RelInjectivity (iterDoubleSqRel n hn).toAC0Rel i₁ i₂ j ∈
          iterDoubleAvailSeqs n R := by
        change ac0RelInjectivity (iterDoubleRel n R).toAC0Rel
            (sqEmbedFin n hn i₁) (sqEmbedFin n hn i₂) j ∈
          iterDoubleAvailSeqs n R
        exact mem_inj_iterDoubleAvail n R hne j
      have hsz : 4 * (((iterDoubleSqRel n hn).toAC0Rel i₁ j).size +
            ((iterDoubleSqRel n hn).toAC0Rel i₂ j).size) + 8 ≤ w := by
        have h1s : ((iterDoubleSqRel n hn).toAC0Rel i₁ j).size ≤ M :=
          hsingle_M (sqEmbedFin n hn i₁) j
        have h2s : ((iterDoubleSqRel n hn).toAC0Rel i₂ j).size ≤ M :=
          hsingle_M (sqEmbedFin n hn i₂) j
        have hM8 : 8 ≤ M := by dsimp only [M, composeAC0SizeCap]; omega
        have hw10 : w = 10 * M := rfl
        omega
      exact ac0_posDNFRel_subst_injectivity_clause hnpos (iterDoubleSqRel n hn) i₁ i₂ j
        (by decide) hinj_mem hsz
  exact AC0DerivesL.chain hchain (by rw [List.append_nil]; exact hclauses)

/-!
## Section 2: Paris–Wilkie–Woods Recursive Halving in `Res(⌈log₂ n⌉ + 2)` on `WPHP_{n², n}`
-/

/-- Canonical bijection pairing `(x, y) : Fin n × Fin n` into `Fin (n * n)`. -/
def pairSq (n : Nat) (x y : Fin n) : Fin (n * n) :=
  ⟨x.val * n + y.val, by
    have hx : x.val + 1 ≤ n := x.isLt
    have hy : y.val < n := y.isLt
    calc x.val * n + y.val < x.val * n + n := Nat.add_lt_add_left hy _
      _ = (x.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ n * n := Nat.mul_le_mul_right n hx⟩

/-- Injectivity of `pairSq n`. -/
theorem pairSq_inj {n : Nat} {x₁ y₁ x₂ y₂ : Fin n}
    (heq : pairSq n x₁ y₁ = pairSq n x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hv : x₁.val * n + y₁.val = x₂.val * n + y₂.val := congrArg Fin.val heq
  have hx : x₁ = x₂ := by
    apply Fin.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : x₁.val * n + y₁.val < (x₁.val + 1) * n := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left y₁.isLt _
      have h2 : (x₁.val + 1) * n ≤ x₂.val * n := Nat.mul_le_mul_right n hlt
      omega
    · have h1 : x₂.val * n + y₂.val < (x₂.val + 1) * n := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left y₂.isLt _
      have h2 : (x₂.val + 1) * n ≤ x₁.val * n := Nat.mul_le_mul_right n hgt
      omega
  subst hx
  exact ⟨rfl, Fin.ext (by omega)⟩

/-- Conflict-witness invariant for a `PosDNFRel`-like family `h : Fin n → Fin m → PosDNF (n * n * n)`:
any two terms from distinct pigeons mapped to the same hole contain contradicting base `WPHP_{n²,n}`
variables (`wphpVar (n * n) n p₁ q ∈ t₁` and `wphpVar (n * n) n p₂ q ∈ t₂` with `p₁ ≠ p₂`). -/
def HasConflictWitness {n m : Nat} (h : Fin n → Fin m → PosDNF (n * n * n)) : Prop :=
  ∀ {u₁ u₂ : Fin n}, u₁ ≠ u₂ → ∀ (j : Fin m),
    ∀ t₁ ∈ h u₁ j, ∀ t₂ ∈ h u₂ j,
      ∃ (p₁ p₂ : Fin (n * n)) (q : Fin n),
        p₁ ≠ p₂ ∧ wphpVar (n * n) n p₁ q ∈ t₁ ∧ wphpVar (n * n) n p₂ q ∈ t₂

private theorem pww_findSome?_ne_none {α β : Type _} (f : α → Option β) :
    ∀ (xs : List α) {x : α}, x ∈ xs → (f x).isSome = true → xs.findSome? f ≠ none
  | [], _, hx, _ => nomatch hx
  | y :: ys, x, hx, hfx => by
      dsimp only [List.findSome?]
      cases hfy : f y with
      | some b => intro hc; cases hc
      | none =>
          rcases List.mem_cons.mp hx with rfl | hx'
          · rw [hfy] at hfx; cases hfx
          · exact pww_findSome?_ne_none f ys hx' hfx

private theorem pww_mem_of_findSome? {α β : Type _} (f : α → Option β) :
    ∀ (xs : List α) {b : β}, xs.findSome? f = some b → ∃ x ∈ xs, f x = some b
  | [], _, h => by cases h
  | y :: ys, b, h => by
      dsimp only [List.findSome?] at h
      cases hfy : f y with
      | some b' => rw [hfy] at h; cases h; exact ⟨y, List.mem_cons_self, hfy⟩
      | none =>
          rw [hfy] at h
          obtain ⟨x, hx, hfx⟩ := pww_mem_of_findSome? f ys h
          exact ⟨x, List.mem_cons_of_mem y hx, hfx⟩

private theorem pww_termSubBool_self {N : Nat} (t : ResKTerm N) :
    termSubBool t t = true :=
  (termSubBool_eq_true_iff (s := t) (t := t)).mpr fun _ h => h

private theorem pww_isKDNF_append {N k : Nat} {F G : ResKDNF N}
    (hF : isKDNF k F = true) (hG : isKDNF k G = true) :
    isKDNF k (F ++ G) = true := by
  refine isKDNF_eq_true_iff.mpr fun t ht => ?_
  rcases List.mem_append.mp ht with h | h
  · exact isKDNF_eq_true_iff.mp hF t h
  · exact isKDNF_eq_true_iff.mp hG t h

private def findConflictElem {n : Nat} (hn : 0 < n) (v u : Fin (n * n * n)) :
    Option (Fin (n * n) × Fin (n * n) × Fin n) :=
  let p := decodeWphpPigeon hn v
  let q := decodeWphpHole hn v
  let p' := decodeWphpPigeon hn u
  let q' := decodeWphpHole hn u
  if q = q' ∧ p ≠ p' then some (p, p', q) else none

private def findConflictAux {n : Nat} (hn : 0 < n) (t₁ t₂ : PosConj (n * n * n)) :
    List (Fin (n * n) × Fin (n * n) × Fin n) :=
  t₁.filterMap fun v => t₂.findSome? (findConflictElem hn v)

/-- Decidable search for a conflicting base-variable pair `(p₁, p₂, q)` witnessing `HasConflictWitness`
computably for `ResK` step construction. -/
def findConflictPair {n : Nat} (hn : 0 < n) (t₁ t₂ : PosConj (n * n * n)) :
    Option (Fin (n * n) × Fin (n * n) × Fin n) :=
  (findConflictAux hn t₁ t₂).head?

/-- Soundness of `findConflictPair`: returns `some` whenever a conflicting base pair exists. -/
theorem findConflictPair_some {n : Nat} (hn : 0 < n) (t₁ t₂ : PosConj (n * n * n))
    (hex : ∃ (p₁ p₂ : Fin (n * n)) (q : Fin n),
      p₁ ≠ p₂ ∧ wphpVar (n * n) n p₁ q ∈ t₁ ∧ wphpVar (n * n) n p₂ q ∈ t₂) :
    ∃ res, findConflictPair hn t₁ t₂ = some res := by
  dsimp only [findConflictPair]
  have hne : findConflictAux hn t₁ t₂ ≠ [] := by
    intro hnil
    obtain ⟨p₁, p₂, q, hpne, hp1, hp2⟩ := hex
    have hfx : (findConflictElem hn (wphpVar (n * n) n p₁ q) (wphpVar (n * n) n p₂ q)).isSome = true := by
      dsimp only [findConflictElem]
      rw [decodeWphpHole_wphpVar hn p₁ q, decodeWphpHole_wphpVar hn p₂ q,
        decodeWphpPigeon_wphpVar hn p₁ q, decodeWphpPigeon_wphpVar hn p₂ q]
      split
      · rfl
      · rename_i hneg; exact absurd ⟨rfl, hpne⟩ hneg
    have h2 : t₂.findSome? (findConflictElem hn (wphpVar (n * n) n p₁ q)) ≠ none :=
      pww_findSome?_ne_none (findConflictElem hn (wphpVar (n * n) n p₁ q)) t₂ hp2 hfx
    cases hfs : t₂.findSome? (findConflictElem hn (wphpVar (n * n) n p₁ q)) with
    | none => exact absurd hfs h2
    | some r =>
        have hr : r ∈ findConflictAux hn t₁ t₂ :=
          List.mem_filterMap.mpr ⟨wphpVar (n * n) n p₁ q, hp1, hfs⟩
        rw [hnil] at hr; cases hr
  cases hxs : findConflictAux hn t₁ t₂ with
  | nil => exact absurd hxs hne
  | cons res _ => exact ⟨res, rfl⟩

/-- Specification of `findConflictPair` returning a `some` triple. -/
theorem findConflictPair_spec {n : Nat} (hn : 0 < n) (t₁ t₂ : PosConj (n * n * n))
    (p₁ p₂ : Fin (n * n)) (q : Fin n)
    (heq : findConflictPair hn t₁ t₂ = some (p₁, p₂, q)) :
    p₁ ≠ p₂ ∧ wphpVar (n * n) n p₁ q ∈ t₁ ∧ wphpVar (n * n) n p₂ q ∈ t₂ := by
  dsimp only [findConflictPair] at heq
  cases hxs : findConflictAux hn t₁ t₂ with
  | nil => rw [hxs] at heq; cases heq
  | cons res rest =>
      rw [hxs] at heq
      injection heq with hres
      have hrm : (p₁, p₂, q) ∈ findConflictAux hn t₁ t₂ := by
        rw [hxs, ← hres]; exact List.mem_cons_self
      obtain ⟨v, hv1, hfs⟩ := List.mem_filterMap.mp hrm
      obtain ⟨u, hu2, hu_eq⟩ := pww_mem_of_findSome? (findConflictElem hn v) t₂ hfs
      dsimp only [findConflictElem] at hu_eq
      split at hu_eq
      · rename_i hcond
        injection hu_eq with htuple
        have hp1e : decodeWphpPigeon hn v = p₁ := congrArg Prod.fst htuple
        have hp2e : decodeWphpPigeon hn u = p₂ := congrArg (fun x => x.2.1) htuple
        have hqe : decodeWphpHole hn v = q := congrArg (fun x => x.2.2) htuple
        refine ⟨hp1e ▸ hp2e ▸ hcond.2, ?_, ?_⟩
        · rw [← hp1e, ← hqe, wphpVar_decode hn v]; exact hv1
        · rw [← hp2e, ← hqe, hcond.1, wphpVar_decode hn u]; exact hu2
      · cases hu_eq

/-- Subadditivity of `dnfSize` under list append. -/
theorem pww_dnfSize_append_le {N : Nat} (F₁ F₂ : ResKDNF N) :
    dnfSize (F₁ ++ F₂) ≤ dnfSize F₁ + dnfSize F₂ := by
  induction F₁ with
  | nil => dsimp only [List.nil_append, dnfSize]; omega
  | cons t ts ih =>
      dsimp only [List.cons_append, dnfSize]
      omega

/-- Helper bound on `isKDNF` of `(t₁.map fun v => [⟨v, false⟩])`. -/
theorem isKDNF_negLitMap {N k : Nat} (hk : 1 ≤ k) (t₁ : PosConj N) :
    isKDNF k (t₁.map fun v => [⟨v, false⟩]) = true := by
  apply isKDNF_eq_true_iff.mpr
  intro s hs
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hs
  exact hk

/-- Helper bound on `dnfSize (t₁.map fun v => [⟨v, false⟩])`. -/
theorem dnfSize_negLitMap_le {N : Nat} (t₁ : PosConj N) :
    dnfSize (t₁.map fun v => [⟨v, false⟩]) ≤ 2 * t₁.length + 1 := by
  induction t₁ with
  | nil => simp [dnfSize]
  | cons v vs ih =>
      simp only [List.map_cons, dnfSize, termSize, List.length_cons, List.length_nil] at ih ⊢
      omega

/-- Derive `[[⟨wphpVar (n*n) n p₁ q, false⟩], [⟨wphpVar (n*n) n p₂ q, false⟩]]` in `wphpSurplusCNF (n*n) n`
in `≤ 2` steps for any `p₁ ≠ p₂`. -/
def resK_baseInjLitPair {n k : Nat} (hk : 1 ≤ k)
    (b : ResKBuilder k (wphpSurplusCNF (n * n) n))
    {p₁ p₂ : Fin (n * n)} (hne : p₁ ≠ p₂) (q : Fin n) :
    ResKExt b [[⟨wphpVar (n * n) n p₁ q, false⟩], [⟨wphpVar (n * n) n p₂ q, false⟩]] 2 10 := by
  let target : ResKDNF (n * n * n) :=
    [[⟨wphpVar (n * n) n p₁ q, false⟩], [⟨wphpVar (n * n) n p₂ q, false⟩]]
  have htk : isKDNF k target = true := by
    apply isKDNF_eq_true_iff.mpr
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht2
    · exact hk
    · obtain rfl := List.mem_singleton.mp ht2; exact hk
  have hsym : dnfSize target ≤ 5 := by
    simp only [target, dnfSize, termSize, List.length_cons, List.length_nil]; omega
  by_cases hlt : p₁.val < p₂.val
  · let st : ResKStep (n * n * n) := .axiomClause (wphpInjectivityClause (n * n) n p₁ p₂ q)
    have hsv : st.isValid k (wphpSurplusCNF (n * n) n) b.derived = true := by
      simp only [st, ResKStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hk, wphpInjectivityClause_mem hlt q⟩
    have heq : st.dnf = target := rfl
    let r0 := ResKExt.ofPush b st hsv
    have hder : r0.builder.derived[r0.idx]? =
        some [[{ var := wphpVar (n * n) n p₁ q, sign := false }],
          [{ var := wphpVar (n * n) n p₂ q, sign := false }]] := r0.derived_eq
    have hsz0 : resKStepsSymbolSize r0.ext ≤ 10 := by
      have h1 : dnfSize st.dnf ≤ 5 := by
        change dnfSize target ≤ 5
        exact hsym
      exact Nat.le_trans r0.ext_sym (by omega)
    exact {
      builder := r0.builder
      idx := r0.idx
      ext := r0.ext
      steps_eq := r0.steps_eq
      derived_eq := hder
      ext_len := (by have := r0.ext_len; omega)
      ext_sym := hsz0
    }
  · have hgt : p₂.val < p₁.val := by
      have hne_val : p₁.val ≠ p₂.val := fun h => hne (Fin.ext h)
      omega
    let st1 : ResKStep (n * n * n) := .axiomClause (wphpInjectivityClause (n * n) n p₂ p₁ q)
    have hsv1 : st1.isValid k (wphpSurplusCNF (n * n) n) b.derived = true := by
      simp only [st1, ResKStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hk, wphpInjectivityClause_mem hgt q⟩
    let r1 := ResKExt.ofPush b st1 hsv1
    have hst1 : st1.dnf =
        [[⟨wphpVar (n * n) n p₂ q, false⟩], [⟨wphpVar (n * n) n p₁ q, false⟩]] := rfl
    let st2 : ResKStep (n * n * n) := .weaken r1.idx target
    have hsv2 : st2.isValid k (wphpSurplusCNF (n * n) n) r1.builder.derived = true := by
      dsimp only [st2, ResKStep.isValid]
      rw [r1.derived_eq, hst1]
      simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
      refine ⟨htk, fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht2
      · exact ⟨[⟨wphpVar (n * n) n p₂ q, false⟩], List.mem_cons_of_mem _ List.mem_cons_self,
          pww_termSubBool_self _⟩
      · obtain rfl := List.mem_singleton.mp ht2
        exact ⟨[⟨wphpVar (n * n) n p₁ q, false⟩], List.mem_cons_self, pww_termSubBool_self _⟩
    have hsym2 : dnfSize st1.dnf + dnfSize st2.dnf ≤ 10 := by
      have h1 : dnfSize st1.dnf ≤ 5 := by
        rw [hst1]
        simp only [dnfSize, termSize, List.length_cons, List.length_nil]
        omega
      have h2 : dnfSize st2.dnf ≤ 5 := hsym
      omega
    exact (r1.chain (ResKExt.ofPush r1.builder st2 hsv2)).relax (by omega) hsym2

/-- Cut `rest₂` against `t₁` starting from `posDNFToResK rest₂ ++ (t₁.map neg) ++ side`,
yielding `(t₁.map neg) ++ side` in `≤ 3 * rest₂.length` steps. -/
def resK_cut_t1_loop {n k W S : Nat}
    (hk : 1 ≤ k) (hn : 0 < n) (hW : W ≤ k)
    (t₁ : PosConj (n * n * n)) (ht1w : t₁.length ≤ W) (side : ResKDNF (n * n * n))
    (hside : isKDNF k side = true) (hS : dnfSize side ≤ S) :
    ∀ (rest₂ : PosDNF (n * n * n)),
      (∀ t₂ ∈ rest₂, t₂.length ≤ W) →
      (∀ t₂ ∈ rest₂, ∃ p₁ p₂ q, p₁ ≠ p₂ ∧ wphpVar (n * n) n p₁ q ∈ t₁ ∧ wphpVar (n * n) n p₂ q ∈ t₂) →
      ∀ (b : ResKBuilder k (wphpSurplusCNF (n * n) n)) (curIdx : Nat),
        b.derived[curIdx]? = some (posDNFToResK rest₂ ++ ((t₁.map fun v => [⟨v, false⟩]) ++ side)) →
        ResKExt b ((t₁.map fun v => [⟨v, false⟩]) ++ side) (3 * rest₂.length)
          (rest₂.length * (rest₂.length * (W + 1) + 2 * W + S + 18))
  | [], _, _, b, curIdx, hcur =>
      have hcur' : b.derived[curIdx]? = some ((t₁.map fun v => [⟨v, false⟩]) ++ side) := by
        simpa [posDNFToResK] using hcur
      { builder := b
        idx := curIdx
        ext := []
        steps_eq := (List.append_nil _).symm
        derived_eq := hcur'
        ext_len := by simp
        ext_sym := Nat.zero_le _ }
  | t₂ :: rest₂, hw2, hcw2, b, curIdx, hcur =>
      match hfc : findConflictPair hn t₁ t₂ with
      | none =>
          False.elim (by
            obtain ⟨res, hsome⟩ := findConflictPair_some hn t₁ t₂ (hcw2 t₂ List.mem_cons_self)
            rw [hfc] at hsome; cases hsome)
      | some (p₁, p₂, q) =>
          have hspec := findConflictPair_spec hn t₁ t₂ p₁ p₂ q hfc
          let r_inj := resK_baseInjLitPair hk b hspec.1 q
          let nextTarget := posDNFToResK rest₂ ++ ((t₁.map fun v => [⟨v, false⟩]) ++ side)
          let st : ResKStep (n * n * n) :=
            .cut curIdx r_inj.idx (posConjToTerm t₂) nextTarget
          have hrest_k : isKDNF k (posDNFToResK rest₂) = true :=
            isKDNF_posDNFToResK rest₂ fun x hx =>
              Nat.le_trans (hw2 x (List.mem_cons_of_mem t₂ hx)) hW
          have hneg_k : isKDNF k (t₁.map fun v => [⟨v, false⟩]) = true := isKDNF_negLitMap hk t₁
          have hnext_k : isKDNF k nextTarget = true :=
            pww_isKDNF_append hrest_k (pww_isKDNF_append hneg_k hside)
          have ht2w : (posConjToTerm t₂).length ≤ k := by
            rw [posConjToTerm_length]
            exact Nat.le_trans (hw2 t₂ List.mem_cons_self) hW
          have hsv : st.isValid k (wphpSurplusCNF (n * n) n) r_inj.builder.derived = true := by
            dsimp only [st, ResKStep.isValid]
            rw [r_inj.liftIdx hcur, r_inj.derived_eq]
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
              List.any_eq_true]
            refine ⟨⟨⟨hnext_k, ht2w⟩, fun s₁ hs₁ => ?_⟩, fun s₂ hs₂ => ?_⟩
            · dsimp only [posDNFToResK, List.map_cons, List.cons_append] at hs₁
              rcases List.mem_cons.mp hs₁ with rfl | hrest
              · exact Or.inl rfl
              · exact Or.inr hrest
            · rcases List.mem_cons.mp hs₂ with rfl | hs2'
              · exact Or.inr (List.mem_append_right _ (List.mem_append_left _
                  (List.mem_map.mpr ⟨wphpVar (n * n) n p₁ q, hspec.2.1, rfl⟩)))
              · obtain rfl := List.mem_singleton.mp hs2'
                exact Or.inl ⟨⟨wphpVar (n * n) n p₂ q, true⟩,
                  List.mem_map_of_mem hspec.2.2, rfl⟩
          have hsym_st : dnfSize st.dnf ≤ rest₂.length * (W + 1) + 2 * W + S + 8 := by
            dsimp only [st, ResKStep.dnf, nextTarget]
            have h1 := pww_dnfSize_append_le (posDNFToResK rest₂)
              ((t₁.map fun v => [⟨v, false⟩]) ++ side)
            have h2 := dnfSize_posDNFToResK_le rest₂ fun x hx =>
              hw2 x (List.mem_cons_of_mem t₂ hx)
            have h3 := pww_dnfSize_append_le (t₁.map fun v => [⟨v, false⟩]) side
            have h4 := dnfSize_negLitMap_le t₁
            omega
          let r_cut : ResKExt r_inj.builder nextTarget 1 (rest₂.length * (W + 1) + 2 * W + S + 8) :=
            (ResKExt.ofPush r_inj.builder st hsv).relax (Nat.le_refl 1) hsym_st
          let r_step := r_inj.chain r_cut
          let r_rest := resK_cut_t1_loop hk hn hW t₁ ht1w side hside hS rest₂
            (fun x hx => hw2 x (List.mem_cons_of_mem t₂ hx))
            (fun x hx => hcw2 x (List.mem_cons_of_mem t₂ hx))
            r_step.builder r_step.idx r_step.derived_eq
          have h10 : 10 + (rest₂.length * (W + 1) + 2 * W + S + 8) ≤
              (rest₂.length + 1) * (W + 1) + 2 * W + S + 18 := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have h11 : rest₂.length * (rest₂.length * (W + 1) + 2 * W + S + 18) ≤
              rest₂.length * ((rest₂.length + 1) * (W + 1) + 2 * W + S + 18) :=
            Nat.mul_le_mul_left rest₂.length (by rw [Nat.add_mul, Nat.one_mul]; omega)
          (r_step.chain r_rest).relax (by dsimp only [List.length_cons]; omega) (by
            dsimp only [List.length_cons]
            rw [Nat.add_mul (rest₂.length) 1 ((rest₂.length + 1) * (W + 1) + 2 * W + S + 18),
              Nat.one_mul]
            exact Nat.le_trans (Nat.add_le_add h10 h11) (Nat.le_of_eq (Nat.add_comm _ _)))

/-- Base `m = 1` resolution elimination: given `posDNFToResK ts₁ ++ side` (`idx0`) and
`posDNFToResK ts₂ ++ side` (`idx1`) with pairwise conflicts `(t₁ ∈ ts₁, t₂ ∈ ts₂)`,
derives `side` in `≤ ts₁.length * (3 * L₂ + 2)` steps. -/
def resK_cut_m1_loop {n k W L₂ S : Nat}
    (hk : 1 ≤ k) (hn : 0 < n) (hW : W ≤ k)
    (ts₂ : PosDNF (n * n * n)) (hw2 : ∀ t₂ ∈ ts₂, t₂.length ≤ W) (hL2 : ts₂.length ≤ L₂)
    (side : ResKDNF (n * n * n)) (hside : isKDNF k side = true) (hS : dnfSize side ≤ S) :
    ∀ (rest₁ : PosDNF (n * n * n)),
      (∀ t₁ ∈ rest₁, t₁.length ≤ W) →
      (∀ t₁ ∈ rest₁, ∀ t₂ ∈ ts₂,
        ∃ p₁ p₂ q, p₁ ≠ p₂ ∧ wphpVar (n * n) n p₁ q ∈ t₁ ∧ wphpVar (n * n) n p₂ q ∈ t₂) →
      ∀ (b : ResKBuilder k (wphpSurplusCNF (n * n) n)) (curIdx idx1 : Nat),
        b.derived[curIdx]? = some (posDNFToResK rest₁ ++ side) →
        b.derived[idx1]? = some (posDNFToResK ts₂ ++ side) →
        ResKExt b side (rest₁.length * (3 * L₂ + 2))
          (rest₁.length * ((L₂ + 2) * ((rest₁.length + L₂) * (W + 1) + 2 * W + S + 20)))
  | [], _, _, b, curIdx, _, hcur, _ =>
      have hcur' : b.derived[curIdx]? = some side := by simpa [posDNFToResK] using hcur
      { builder := b
        idx := curIdx
        ext := []
        steps_eq := (List.append_nil _).symm
        derived_eq := hcur'
        ext_len := by simp
        ext_sym := Nat.zero_le _ }
  | t₁ :: rest₁, hw1, hcw1, b, curIdx, idx1, hcur, hidx1 =>
      have ht1w : t₁.length ≤ W := hw1 t₁ List.mem_cons_self
      let negT := t₁.map fun v => [⟨v, false⟩]
      let prepTarget := posDNFToResK ts₂ ++ (negT ++ side)
      let stPrep : ResKStep (n * n * n) := .weaken idx1 prepTarget
      have hts2_k : isKDNF k (posDNFToResK ts₂) = true :=
        isKDNF_posDNFToResK ts₂ fun x hx => Nat.le_trans (hw2 x hx) hW
      have hneg_k : isKDNF k negT = true := isKDNF_negLitMap hk t₁
      have hprep_k : isKDNF k prepTarget = true :=
        pww_isKDNF_append hts2_k (pww_isKDNF_append hneg_k hside)
      have hsvPrep : stPrep.isValid k (wphpSurplusCNF (n * n) n) b.derived = true := by
        dsimp only [stPrep, ResKStep.isValid]
        rw [hidx1]
        simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
        refine ⟨hprep_k, fun s hs => ⟨s, ?_, pww_termSubBool_self s⟩⟩
        rcases List.mem_append.mp hs with hs2 | hsd
        · exact List.mem_append_left _ hs2
        · exact List.mem_append_right _ (List.mem_append_right _ hsd)
      let rowM : Nat := (rest₁.length + 1 + L₂) * (W + 1) + 2 * W + S + 20
      have hsymPrep : dnfSize stPrep.dnf ≤ rowM := by
        dsimp only [stPrep, ResKStep.dnf, prepTarget, rowM]
        have h1 := pww_dnfSize_append_le (posDNFToResK ts₂) (negT ++ side)
        have h2 := dnfSize_posDNFToResK_le ts₂ hw2
        have h3 := pww_dnfSize_append_le negT side
        have h4 := dnfSize_negLitMap_le t₁
        change dnfSize negT ≤ 2 * t₁.length + 1 at h4
        have hm := Nat.mul_le_mul_right (W + 1) (by omega : ts₂.length ≤ rest₁.length + 1 + L₂)
        omega
      let rPrep : ResKExt b prepTarget 1 rowM :=
        (ResKExt.ofPush b stPrep hsvPrep).relax (Nat.le_refl 1) hsymPrep
      let rNeg := resK_cut_t1_loop hk hn hW t₁ ht1w side hside hS ts₂ hw2
        (hcw1 t₁ List.mem_cons_self) rPrep.builder rPrep.idx rPrep.derived_eq
      let rAllNeg := rPrep.chain rNeg
      let nextTarget := posDNFToResK rest₁ ++ side
      let stCut : ResKStep (n * n * n) :=
        .cut curIdx rAllNeg.idx (posConjToTerm t₁) nextTarget
      have hrest1_k : isKDNF k (posDNFToResK rest₁) = true :=
        isKDNF_posDNFToResK rest₁ fun x hx =>
          Nat.le_trans (hw1 x (List.mem_cons_of_mem t₁ hx)) hW
      have hnext_k : isKDNF k nextTarget = true := pww_isKDNF_append hrest1_k hside
      have ht1_k : (posConjToTerm t₁).length ≤ k := by
        rw [posConjToTerm_length]; exact Nat.le_trans ht1w hW
      have hsvCut : stCut.isValid k (wphpSurplusCNF (n * n) n) rAllNeg.builder.derived = true := by
        dsimp only [stCut, ResKStep.isValid]
        rw [rAllNeg.liftIdx hcur, rAllNeg.derived_eq]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
          List.any_eq_true]
        refine ⟨⟨⟨hnext_k, ht1_k⟩, fun s₁ hs₁ => ?_⟩, fun s₂ hs₂ => ?_⟩
        · dsimp only [posDNFToResK, List.map_cons, List.cons_append] at hs₁
          rcases List.mem_cons.mp hs₁ with rfl | hr
          · exact Or.inl rfl
          · exact Or.inr hr
        · rcases List.mem_append.mp hs₂ with hn2 | hsd
          · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn2
            exact Or.inl ⟨⟨v, true⟩, List.mem_map_of_mem hv, rfl⟩
          · exact Or.inr (List.mem_append_right _ hsd)
      have hsymCut : dnfSize stCut.dnf ≤ rowM := by
        dsimp only [stCut, ResKStep.dnf, nextTarget, rowM]
        have h1 := pww_dnfSize_append_le (posDNFToResK rest₁) side
        have h2 := dnfSize_posDNFToResK_le rest₁ fun x hx =>
          hw1 x (List.mem_cons_of_mem t₁ hx)
        have hm := Nat.mul_le_mul_right (W + 1) (by omega : rest₁.length ≤ rest₁.length + 1 + L₂)
        omega
      let rCut : ResKExt rAllNeg.builder nextTarget 1 rowM :=
        (ResKExt.ofPush rAllNeg.builder stCut hsvCut).relax (Nat.le_refl 1) hsymCut
      let rPair := rAllNeg.chain rCut
      let rTail := resK_cut_m1_loop hk hn hW ts₂ hw2 hL2 side hside hS rest₁
        (fun x hx => hw1 x (List.mem_cons_of_mem t₁ hx))
        (fun x hx => hcw1 x (List.mem_cons_of_mem t₁ hx))
        rPair.builder rPair.idx idx1 rPair.derived_eq (rPair.liftIdx hidx1)
      have hlen_bound : 1 + 3 * ts₂.length + 1 + rest₁.length * (3 * L₂ + 2) ≤
          (rest₁.length + 1) * (3 * L₂ + 2) := by
        have hm := Nat.mul_le_mul_left 3 hL2
        rw [Nat.add_mul, Nat.one_mul]
        omega
      (rPair.chain rTail).relax hlen_bound (by
        dsimp only [List.length_cons]
        have hm1 : ts₂.length * (ts₂.length * (W + 1) + 2 * W + S + 18) ≤ L₂ * rowM := by
          have := Nat.mul_le_mul_right (W + 1) (by omega : ts₂.length ≤ rest₁.length + 1 + L₂)
          exact Nat.mul_le_mul hL2 (by dsimp only [rowM]; omega)
        have h1' : rowM + ts₂.length * (ts₂.length * (W + 1) + 2 * W + S + 18) + rowM ≤
            (L₂ + 2) * rowM := by
          rw [Nat.add_mul L₂ 2 rowM]; omega
        have hm2 : rest₁.length * ((L₂ + 2) * ((rest₁.length + L₂) * (W + 1) + 2 * W + S + 20)) ≤
            rest₁.length * ((L₂ + 2) * rowM) := by
          refine Nat.mul_le_mul_left rest₁.length (Nat.mul_le_mul_left (L₂ + 2) ?_)
          have := Nat.mul_le_mul_right (W + 1) (by omega : rest₁.length + L₂ ≤ rest₁.length + 1 + L₂)
          dsimp only [rowM]; omega
        exact Nat.le_trans (Nat.add_le_add h1' hm2) (by
          rw [Nat.add_mul rest₁.length 1 ((L₂ + 2) * rowM), Nat.one_mul, Nat.add_comm]))

/-- Per-round symbol-size envelope for composing `basePosDNFRel` with a sub-relation plus `side`. -/
def composeSideSym (n m W L S : Nat) : Nat :=
  2 * ((m * L + 1) * ((m * L + n * m * L + n) * (W + 2) + 2 * S + 16))

/-- Compose `basePosDNFRel (n * n) n` (at pigeon `u`, no `side`) with `h : Fin n → Fin m → PosDNF (n * n * n)`
(with `side` tail), deriving `posDNFToResK ((finRange m).flatMap (F_u)) ++ side`. -/
def composeBaseWithSideLoop {n m k W L S : Nat}
    (hk : 1 ≤ k) (hWk : W + 1 ≤ k) (u : Fin (n * n))
    (h : Fin n → Fin m → PosDNF (n * n * n))
    (hw_h : ∀ v j, ∀ s ∈ h v j, s.length ≤ W)
    (hL_h : ∀ v j, (h v j).length ≤ L)
    (side : ResKDNF (n * n * n)) (hside : isKDNF k side = true) (hS : dnfSize side ≤ S) :
    ∀ (todo : List (Fin n)) (done : PosDNF (n * n * n)),
      todo.length ≤ n →
      (∀ s ∈ done, s ∈ (List.finRange m).flatMap fun j =>
        (List.finRange n).flatMap fun v => (h v j).map (wphpVar (n * n) n u v :: ·)) →
      (∀ s ∈ done, s.length ≤ W + 1) →
      done.length + todo.length * (m * L) ≤ n * m * L →
      ∀ (b : ResKBuilder k (wphpSurplusCNF (n * n) n)) (curIdx : Nat) (idx_h : Fin n → Nat),
        (∀ v, b.derived[idx_h v]? = some (posDNFToResK ((List.finRange m).flatMap (h v)) ++ side)) →
        b.derived[curIdx]? = some (posDNFToResK (todo.map fun v => [wphpVar (n * n) n u v]) ++
          posDNFToResK done ++ side) →
        ResKExt b (posDNFToResK ((List.finRange m).flatMap fun j =>
            (List.finRange n).flatMap fun v => (h v j).map (wphpVar (n * n) n u v :: ·)) ++ side)
          (todo.length * (m * L + 2) + 1)
          ((todo.length + 1) * composeSideSym n m W L S)
  | [], done, _, hsub, _, _, b, curIdx, _, _, hcur =>
      let target := posDNFToResK ((List.finRange m).flatMap fun j =>
        (List.finRange n).flatMap fun v => (h v j).map (wphpVar (n * n) n u v :: ·)) ++ side
      let st : ResKStep (n * n * n) := .weaken curIdx target
      have htgt_k : isKDNF k target = true := by
        refine pww_isKDNF_append (isKDNF_posDNFToResK _ fun s hs => ?_) hside
        obtain ⟨j, _, hs1⟩ := List.mem_flatMap.mp hs
        obtain ⟨v, _, hs2⟩ := List.mem_flatMap.mp hs1
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs2
        have htv := hw_h v j t ht
        dsimp only [List.length_cons]
        omega
      have hsv : st.isValid k (wphpSurplusCNF (n * n) n) b.derived = true := by
        dsimp only [st, ResKStep.isValid]
        rw [hcur]
        simp only [List.map_nil, posDNFToResK, List.nil_append, Bool.and_eq_true,
          List.all_eq_true, List.any_eq_true]
        refine ⟨htgt_k, fun s hs => ⟨s, ?_, pww_termSubBool_self s⟩⟩
        rcases List.mem_append.mp hs with hd | hsd
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hd
          exact List.mem_append_left _ (List.mem_map_of_mem (hsub t ht))
        · exact List.mem_append_right _ hsd
      have hsym : dnfSize st.dnf ≤ (0 + 1) * composeSideSym n m W L S := by
        dsimp only [st, ResKStep.dnf, target]
        have h1 := pww_dnfSize_append_le (posDNFToResK ((List.finRange m).flatMap fun j =>
          (List.finRange n).flatMap fun v => (h v j).map (wphpVar (n * n) n u v :: ·))) side
        have h2 := dnfSize_posDNFToResK_le (W := W + 1)
          ((List.finRange m).flatMap fun j =>
            (List.finRange n).flatMap fun v => (h v j).map (wphpVar (n * n) n u v :: ·))
          fun s hs => by
            obtain ⟨j, _, hs1⟩ := List.mem_flatMap.mp hs
            obtain ⟨v, _, hs2⟩ := List.mem_flatMap.mp hs1
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs2
            have := hw_h v j t ht
            dsimp only [List.length_cons]; omega
        have hlen : ((List.finRange m).flatMap fun j =>
            (List.finRange n).flatMap fun v =>
              (h v j).map (wphpVar (n * n) n u v :: ·)).length ≤ m * (n * L) := by
          refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange m) _ (n * L) fun j _ => ?_) ?_
          · refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange n) _ L fun v _ => ?_) ?_
            · rw [List.length_map]; exact hL_h v j
            · rw [List.length_finRange]
          · rw [List.length_finRange]
        have hlen' : m * (n * L) = n * m * L := by ac_rfl
        rw [hlen'] at hlen
        have hWeq : W + 1 + 1 = W + 2 := by omega
        rw [hWeq] at h2
        have hmul := Nat.mul_le_mul_right (W + 2) hlen
        have hsz_in : dnfSize ((posDNFToResK ((List.finRange m).flatMap fun j =>
            (List.finRange n).flatMap fun v =>
              (h v j).map (wphpVar (n * n) n u v :: ·))) ++ side) ≤
            (m * L + n * m * L + n) * (W + 2) + 2 * S + 16 := by
          have hnm : (n * m * L) * (W + 2) ≤ (m * L + n * m * L + n) * (W + 2) :=
            Nat.mul_le_mul_right (W + 2) (by omega)
          omega
        have hmul_out : (m * L + n * m * L + n) * (W + 2) + 2 * S + 16 ≤
            (m * L + 1) * ((m * L + n * m * L + n) * (W + 2) + 2 * S + 16) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        dsimp only [composeSideSym]
        omega
      (ResKExt.ofPush b st hsv).relax (by simp) hsym
  | v :: rest, done, htodo_n, hsub, hdw, hcap, b, curIdx, idx_h, hih, hcur =>
      let B2 := (List.finRange m).flatMap (h v)
      let Γ := posDNFToResK (rest.map fun v' => [wphpVar (n * n) n u v']) ++
        posDNFToResK done ++ side
      have hrest_n : rest.length ≤ n := by rw [List.length_cons] at htodo_n; omega
      have hB2_len : B2.length ≤ m * L := by
        dsimp only [B2]
        refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange m) _ L fun j _ => hL_h v j) ?_
        rw [List.length_finRange]
      have hB2_w : ∀ s ∈ B2, ([wphpVar (n * n) n u v] : PosConj _).length + s.length ≤ W + 1 :=
        fun s hs => by
          obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
          have := hw_h v j s hsj
          dsimp only [List.length_singleton]; omega
      have hrest_k : isKDNF k (posDNFToResK (rest.map fun v' => [wphpVar (n * n) n u v'])) = true :=
        isKDNF_posDNFToResK _ fun s hs => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; exact Nat.le_trans (by omega : 1 ≤ W + 1) hWk
      have hdone_k : isKDNF k (posDNFToResK done) = true :=
        isKDNF_posDNFToResK done fun s hs => Nat.le_trans (hdw s hs) hWk
      have hΓ_k : isKDNF k Γ = true :=
        pww_isKDNF_append (pww_isKDNF_append hrest_k hdone_k) hside
      have hcur' : b.derived[curIdx]? =
          some (posConjToTerm [wphpVar (n * n) n u v] :: Γ) := by
        simpa [Γ, posDNFToResK, List.cons_append] using hcur
      let r1 := resK_pair_term_dnf b curIdx (idx_h v) [wphpVar (n * n) n u v] Γ B2 side (W + 1)
        hΓ_k hside hB2_w hWk hcur' (hih v)
      let newBatch := B2.map (fun s => wphpVar (n * n) n u v :: s)
      let done' := done ++ newBatch
      let nextLine := posDNFToResK (rest.map fun v' => [wphpVar (n * n) n u v']) ++
        posDNFToResK done' ++ side
      have hdone'_sub : ∀ s ∈ done', s ∈ (List.finRange m).flatMap fun j =>
          (List.finRange n).flatMap fun v' => (h v' j).map (wphpVar (n * n) n u v' :: ·) :=
        fun s hs => by
          rcases List.mem_append.mp hs with hd1 | hd2
          · exact hsub s hd1
          · obtain ⟨t, htB2, rfl⟩ := List.mem_map.mp hd2
            obtain ⟨j, _, htj⟩ := List.mem_flatMap.mp htB2
            exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
              List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_map.mpr ⟨t, htj, rfl⟩⟩⟩
      have hdone'_w : ∀ s ∈ done', s.length ≤ W + 1 := fun s hs => by
        rcases List.mem_append.mp hs with hd1 | hd2
        · exact hdw s hd1
        · obtain ⟨t, htB2, rfl⟩ := List.mem_map.mp hd2
          have := hB2_w t htB2
          dsimp only [List.length_cons, List.length_singleton] at this ⊢; omega
      have hdone'_cap : done'.length + rest.length * (m * L) ≤ n * m * L := by
        dsimp only [done', newBatch]
        rw [List.length_append, List.length_map]
        rw [List.length_cons, Nat.add_mul, Nat.one_mul] at hcap
        omega
      have hdone'_k : isKDNF k (posDNFToResK done') = true :=
        isKDNF_posDNFToResK done' fun s hs => Nat.le_trans (hdone'_w s hs) hWk
      have hnext_k : isKDNF k nextLine = true :=
        pww_isKDNF_append (pww_isKDNF_append hrest_k hdone'_k) hside
      let st : ResKStep (n * n * n) := .weaken r1.idx nextLine
      have hsv : st.isValid k (wphpSurplusCNF (n * n) n) r1.builder.derived = true := by
        dsimp only [st, ResKStep.isValid]
        rw [r1.derived_eq]
        simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
        refine ⟨hnext_k, fun term hterm => ⟨term, ?_, pww_termSubBool_self term⟩⟩
        rcases List.mem_append.mp hterm with hnewΓ | hsd
        · rcases List.mem_append.mp hnewΓ with hnew | hΓ
          · refine List.mem_append_left side (List.mem_append_right _ ?_)
            change term ∈ posDNFToResK (done ++ B2.map (fun s => [wphpVar (n * n) n u v] ++ s))
            dsimp only [posDNFToResK]
            rw [List.map_append]
            exact List.mem_append_right _ hnew
          · rcases List.mem_append.mp hΓ with hrd | hsd'
            · rcases List.mem_append.mp hrd with hrr | hdn
              · exact List.mem_append_left side (List.mem_append_left _ hrr)
              · refine List.mem_append_left side (List.mem_append_right _ ?_)
                dsimp only [posDNFToResK, done']
                rw [List.map_append]
                exact List.mem_append_left _ hdn
            · exact List.mem_append_right _ hsd'
        · exact List.mem_append_right _ hsd
      let rowBase := (m * L + n * m * L + n) * (W + 2) + 2 * S + 16
      have hsym_r1 : (1 + B2.length) * (B2.length * (W + 1 + 1) + dnfSize Γ + dnfSize side) ≤
          (m * L + 1) * rowBase := by
        have hΓ_sz : dnfSize Γ ≤ rest.length * 2 + 1 + (done.length * (W + 2) + 1) + S := by
          dsimp only [Γ]
          have ha := pww_dnfSize_append_le
            (posDNFToResK (rest.map fun v' => [wphpVar (n * n) n u v']) ++ posDNFToResK done) side
          have hb := pww_dnfSize_append_le
            (posDNFToResK (rest.map fun v' => [wphpVar (n * n) n u v'])) (posDNFToResK done)
          have hrc := dnfSize_posDNFToResK_le (W := 1)
            (rest.map fun v' => [wphpVar (n * n) n u v']) fun s hs => by
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; exact Nat.le_refl 1
          rw [List.length_map] at hrc
          have hdc := dnfSize_posDNFToResK_le done hdw
          have hWeq : W + 1 + 1 = W + 2 := by omega
          rw [hWeq] at hdc
          omega
        have hm1 : rest.length * 2 ≤ n * (W + 2) := Nat.mul_le_mul hrest_n (by omega : 2 ≤ W + 2)
        have hm2 : done.length * (W + 2) ≤ (n * m * L) * (W + 2) :=
          Nat.mul_le_mul_right (W + 2) (by omega)
        have hm3 : B2.length * (W + 2) ≤ (m * L) * (W + 2) :=
          Nat.mul_le_mul_right (W + 2) hB2_len
        have hWeq2 : W + 1 + 1 = W + 2 := by omega
        have hinner : B2.length * (W + 1 + 1) + dnfSize Γ + dnfSize side ≤ rowBase := by
          rw [hWeq2]
          dsimp only [rowBase]
          have hadd : (m * L) * (W + 2) + (n * m * L) * (W + 2) + n * (W + 2) =
              (m * L + n * m * L + n) * (W + 2) := by
            rw [Nat.add_mul, Nat.add_mul]
          omega
        exact Nat.mul_le_mul (by omega : 1 + B2.length ≤ m * L + 1) hinner
      let r1Ext : ResKExt b
          (posDNFToResK (B2.map fun x => [wphpVar (n * n) n u v] ++ x) ++ Γ ++ side)
          (1 + B2.length) ((m * L + 1) * rowBase) :=
        r1.relax (Nat.le_refl _) hsym_r1
      have hsym_st : dnfSize st.dnf ≤ (m * L + 1) * rowBase := by
        have hsz : dnfSize st.dnf ≤ rest.length * 2 + 1 + (done'.length * (W + 2) + 1) + S := by
          dsimp only [st, ResKStep.dnf, nextLine]
          have ha := pww_dnfSize_append_le
            (posDNFToResK (rest.map fun v' => [wphpVar (n * n) n u v']) ++ posDNFToResK done') side
          have hb := pww_dnfSize_append_le
            (posDNFToResK (rest.map fun v' => [wphpVar (n * n) n u v'])) (posDNFToResK done')
          have hrc := dnfSize_posDNFToResK_le (W := 1)
            (rest.map fun v' => [wphpVar (n * n) n u v']) fun s hs => by
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; exact Nat.le_refl 1
          rw [List.length_map] at hrc
          have hdc := dnfSize_posDNFToResK_le done' hdone'_w
          have hWeq : W + 1 + 1 = W + 2 := by omega
          rw [hWeq] at hdc
          omega
        have hm1 : rest.length * 2 ≤ n * (W + 2) := Nat.mul_le_mul hrest_n (by omega : 2 ≤ W + 2)
        have hm2 : done'.length * (W + 2) ≤ (n * m * L) * (W + 2) :=
          Nat.mul_le_mul_right (W + 2) (by omega)
        have hinner : dnfSize st.dnf ≤ rowBase := by
          dsimp only [rowBase]
          have hadd : (n * m * L) * (W + 2) + n * (W + 2) ≤
              (m * L + n * m * L + n) * (W + 2) := by
            rw [Nat.add_mul, Nat.add_mul]; omega
          omega
        exact Nat.le_trans hinner (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      have hsv' : st.isValid k (wphpSurplusCNF (n * n) n) r1Ext.builder.derived = true := hsv
      let rSt : ResKExt r1Ext.builder nextLine 1 ((m * L + 1) * rowBase) :=
        (ResKExt.ofPush r1Ext.builder st hsv').relax (Nat.le_refl 1) hsym_st
      let r1' := r1Ext.chain rSt
      let rTail := composeBaseWithSideLoop hk hWk u h hw_h hL_h side hside hS rest done' hrest_n
        hdone'_sub hdone'_w hdone'_cap r1'.builder r1'.idx idx_h
        (fun v' => r1'.liftIdx (hih v')) r1'.derived_eq
      have hlen_bound : (1 + B2.length) + 1 + (rest.length * (m * L + 2) + 1) ≤
          (v :: rest).length * (m * L + 2) + 1 := by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      (r1'.chain rTail).relax hlen_bound (by
        dsimp only [List.length_cons, composeSideSym, rowBase]
        rw [Nat.add_mul (rest.length + 1) 1, Nat.one_mul]
        omega)

/-- Derive the composed totality line `posDNFToResK ((finRange m).flatMap (F_u)) ++ side` at `u : Fin (n * n)`
using `basePosDNFRel (n * n) n` and `composeBaseWithSideLoop`. -/
def composeBaseWithSide {n m k W L S : Nat}
    (hk : 1 ≤ k) (hWk : W + 1 ≤ k) (u : Fin (n * n))
    (h : Fin n → Fin m → PosDNF (n * n * n))
    (hw_h : ∀ v j, ∀ s ∈ h v j, s.length ≤ W)
    (hL_h : ∀ v j, (h v j).length ≤ L)
    (side : ResKDNF (n * n * n)) (hside : isKDNF k side = true) (hS : dnfSize side ≤ S)
    (b : ResKBuilder k (wphpSurplusCNF (n * n) n)) (idx_h : Fin n → Nat)
    (hih : ∀ v, b.derived[idx_h v]? = some (posDNFToResK ((List.finRange m).flatMap (h v)) ++ side)) :
    ResKExt b (posDNFToResK ((List.finRange m).flatMap fun j =>
        (List.finRange n).flatMap fun v => (h v j).map (wphpVar (n * n) n u v :: ·)) ++ side)
      (n * (m * L + 2) + 3)
      ((n + 1) * composeSideSym n m W L S + 2 * n + 1 + (2 * n + S + 4)) := by
  let r0 := resK_basePosDNFRel_totality (m := n * n) (n := n) hk b u
  let initLine := posDNFToResK ((List.finRange n).map fun v => [wphpVar (n * n) n u v]) ++
    posDNFToResK ([] : PosDNF (n * n * n)) ++ side
  have hbase_eq : ((List.finRange n).flatMap fun j => posDNFToResK (basePosDNFRel (n * n) n u j)) =
      posDNFToResK ((List.finRange n).map fun v => [wphpVar (n * n) n u v]) := by
    induction (List.finRange n) with
    | nil => rfl
    | cons v vs ih =>
        rw [List.flatMap_cons, List.map_cons]
        have h1 : posDNFToResK (basePosDNFRel (n * n) n u v) = [[⟨wphpVar (n * n) n u v, true⟩]] := rfl
        rw [h1, List.singleton_append, ih]
        rfl
  have hinit_k : isKDNF k initLine = true := by
    refine pww_isKDNF_append (pww_isKDNF_append (isKDNF_posDNFToResK _ fun s hs => ?_)
      (isKDNF_posDNFToResK [] fun _ h => nomatch h)) hside
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
    exact Nat.le_trans (by omega : 1 ≤ W + 1) hWk
  let stInit : ResKStep (n * n * n) := .weaken r0.idx initLine
  have hsvInit : stInit.isValid k (wphpSurplusCNF (n * n) n) r0.builder.derived = true := by
    dsimp only [stInit, ResKStep.isValid]
    rw [r0.derived_eq, hbase_eq]
    rw [Bool.and_eq_true, List.all_eq_true]
    refine ⟨hinit_k, fun s hs => ?_⟩
    rw [List.any_eq_true]
    exact ⟨s, List.mem_append_left side (List.mem_append_left _ hs), pww_termSubBool_self s⟩
  have hsymInit : dnfSize stInit.dnf ≤ 2 * n + S + 4 := by
    dsimp only [stInit, ResKStep.dnf, initLine]
    have ha := pww_dnfSize_append_le
      (posDNFToResK ((List.finRange n).map fun v => [wphpVar (n * n) n u v]) ++
        posDNFToResK ([] : PosDNF (n * n * n))) side
    have hb := dnfSize_posDNFToResK_le (W := 1)
      ((List.finRange n).map fun v => [wphpVar (n * n) n u v]) fun s hs => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs; exact Nat.le_refl 1
    have hc : posDNFToResK ([] : PosDNF (n * n * n)) = [] := rfl
    rw [hc, List.append_nil] at ha ⊢
    rw [List.length_map, List.length_finRange] at hb
    omega
  let rInitStep : ResKExt r0.builder initLine 1 (2 * n + S + 4) :=
    (ResKExt.ofPush r0.builder stInit hsvInit).relax (Nat.le_refl 1) hsymInit
  let rInit := r0.chain rInitStep
  let rLoop := composeBaseWithSideLoop hk hWk u h hw_h hL_h side hside hS (List.finRange n) []
    (by rw [List.length_finRange]) (fun _ hmem => nomatch hmem) (fun _ hmem => nomatch hmem)
    (by rw [List.length_nil, Nat.zero_add, List.length_finRange, Nat.mul_assoc])
    rInit.builder rInit.idx idx_h (fun v => rInit.liftIdx (hih v)) rInit.derived_eq
  refine (rInit.chain rLoop).relax (by rw [List.length_finRange]; omega) (by
    rw [List.length_finRange]
    omega)

end PNP.ParisWilkieWoodsHalvingCore