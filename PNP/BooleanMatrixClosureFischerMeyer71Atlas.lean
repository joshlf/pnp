/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FM71CircuitAndComplexityTheorem
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Boolean Matrix Multiplication and Transitive Closure Atlas (Fischer–Meyer 1971)

This Atlas module unifies the four-module Lean 4 formalization of Michael J. Fischer and
Albert R. Meyer, *"Boolean matrix multiplication and transitive closure"*, *12th Annual
Symposium on Switching and Automata Theory (SWAT / FOCS 1971)*, pp. 129–131
(`doi:10.1109/swat.1971.4`), together with exact monotone lower bounds and five cross-module
bridges to the live complexity-theory modules in `PNP/`.

## Architecture of the Formalization

1. **`PNP.FM71BoolMatrixAndClosureCore`:**
   - Boolean matrices (`BoolRect`, `BoolMat`) over the Boolean semiring `(Bool, ||, &&, false, true)`
     with exact algebraic and graph-theoretic characterizations of reflexive-transitive closure
     `bmmStar` and strict transitive closure `bmmPlus`, Kleene fixpoint and induction laws, and
     iterative squaring `bmmPow (bmmOr (bmmId n) A) (2 ^ Nat.clog 2 n) = bmmStar A`.
   - Unconditional `2 × 2` block-matrix partitioning and the Fischer–Meyer / Kleene block star
     identity (`fm71_block_star_identity`) over arbitrary block dimensions `m, k : ℕ`.
   - Exact Boolean-to-integer ring reduction (`bmm_via_int_matmul`, `bmm_via_nat_matmul`):
     `(bmmMul A B) i j = true ↔ 0 < intMatMul (matToInt A) (matToInt B) i j`, connecting
     Boolean matrix multiplication directly to any fast ring matrix multiplication algorithm.
2. **`PNP.FM71BidirectionalEquivalenceCore`:**
   - **Direction 1 (`BMM ≤ TC`, `fm71_bmm_reduces_to_tc`):** Fischer–Meyer's `3n × 3n` strictly
     upper-triangular block matrix `[[0, A, 0], [0, 0, B], [0, 0, 0]]`, whose closure recovers
     `A ⊗ B` in its top-right `n × n` block, together with `2n × 2n` squaring
     (`fm71_bmm_reduces_to_square`), `3n × 3n` symmetric squaring
     (`fm71_bmm_reduces_to_sym_square`), and triangle-detection equivalences.
   - **Direction 2 (`TC ≤ BMM`, `fm71StarRec_eq_bmmStar`, `fm71_tc_reduces_to_bmm`):** The
     constructive recursive divide-and-conquer algorithm `fm71StarRec` using `2` half-size
     closures and `6` half-size `BMM` calls per level, general-`n` power-of-two padding, and
     exact master-theorem recurrence bounds (`fm71_tc_cost_bound_rat`, `fm71_tc_cost_bound_c2`,
     `fm71_tc_cost_poly_exp`).
3. **`PNP.FM71CircuitAndComplexityTheorem`:**
   - **Flagship Theorem 1 (`fm71_bmm_equiv_tc_complexity`, `fm71_subcubic_bmm_iff_subcubic_tc`):**
     Exact bidirectional Boolean circuit equivalence `BMM ∈ O(n^(p/q)) ↔ TC ∈ O(n^(p/q))` for
     every rational exponent `p / q ≥ 2`, plus the `O((log n)²)`-depth iterative-squaring `NC²`
     circuit for directed reachability (`fm71_tc_nc2_depth`).
   - **Flagship Theorem 2 (`fm71_monotone_bmm_cubic_lb`, `fm71_monotone_vs_nonmonotone_separation`):**
     Unconditional exact monotone circuit lower bounds proving every negation-free circuit for
     `n × n` `BMM` requires at least `n³` `AND` gates and (for `n ≥ 1`) at least `n²(n - 1)` `OR`
     gates — both matched with equality by `schoolbookMonoCirc n n n` — separating monotone
     circuits from any subcubic non-monotone `BMM` circuit family.
   - **Flagship Theorem 3 (`fm71_sharpness_and_concrete_witnesses`):** Exact squaring and
     symmetric-squaring sharpness alongside kernel-verified (`decide`) concrete witnesses on `C₄`,
     `P₄`, and `2 × 2` Boolean matrices.
4. **`PNP.BooleanMatrixClosureFischerMeyer71Atlas` (this module):**
   - Five live cross-module bridges connecting `BMM`/`TC` to `PNP.FiniteAutomata`,
     `PNP.CKSAPTimeEqPSPACETheorem`, `PNP.SelfReduciblePSPACE`, `PNP.SATTimeSpaceTradeoff`, and
     `PNP.GrandBarrierSynthesis`, capped by `fm71_fischer_meyer_1971_grand_atlas`.

## Historical Context and Prior Art

- **Fischer & Meyer (1971)** established the bidirectional time-complexity equivalence
  `T_TC(n) = Θ(T_BMM(n))` (`doi:10.1109/swat.1971.4`); the recursive block-closure method was
  independently discovered by Furman (1970) and Munro (1971).
- **Strassen (1969)** (*"Gaussian elimination is not optimal"*, *Numerische Mathematik* 13:354–356)
  introduced subcubic ring matrix multiplication (`O(n^(log₂ 7))`), which via the integer-ring
  reduction `bmm_via_int_matmul` yields subcubic non-monotone `BMM` and hence subcubic `TC`.
- **Paterson (1975)** (*"Complexity of monotone networks for Boolean matrix product"*, *Theoretical
  Computer Science* 1(1):13–20) and **Mehlhorn & Galil (1976)** (*"Monotone switching circuits and
  Boolean matrix product"*, *Computing* 16(1–2):99–111) established the exact `n³` `AND`-gate and
  `n²(n - 1)` `OR`-gate monotone lower bounds formalized in `FM71CircuitAndComplexityTheorem`.
- **Valiant (1975)** (*"General context-free recognition in less than cubic time"*, *JCSS*
  10(2):308–315) and **Lee (2002)** (*"Fast context-free grammar parsing requires fast Boolean
  matrix multiplication"*, *JACM* 49(1):1–15) extended the `BMM`-equivalence paradigm to
  context-free parsing. Related matrix-multiplication developments also exist in external
  formalization libraries such as `cslib-frontier`.

## Honest Scope Notes

- **External Fast Ring Multiplication:** The integer-ring reduction `bmm_via_int_matmul` connects
  `BMM` to *any* ring matrix multiplication algorithm; Strassen's `O(n^(log₂ 7))` arithmetic
  circuit itself is contextual rather than constructed inline in this four-module chain.
- **Circuit vs. Multi-Tape Turing Machine Model:** Complexity bounds are proved on explicit
  fan-in-2 Boolean circuits (`BmmCirc`, `TcCirc`, `MonoCirc`) and exact algebraic cost recurrences
  rather than compiled into literal multi-tape Turing machine transition tables.
- **Open Problems Untouched:** Determining the matrix multiplication exponent `ω` (including
  whether `ω = 2`), proving super-linear non-monotone Boolean circuit lower bounds, and separating
  `P` from `NP` or `PSPACE` remain open problems and are not claimed here.
-/

namespace PNP.FM71.Atlas

open PNP.FM71
open PNP.CKSAlternatingTMCore
open PNP.CKSAPTimeEqPSPACETheorem

/-! ## Bridge 1: Finite Automata State Reachability & Non-Emptiness (`PNP.FiniteAutomata`) -/

/-- Boolean adjacency matrix of a finite-state `DFA α S` indexed by `Fintype.equivFin S`:
entry `(i, j)` is `true` iff some input symbol `a : α` transitions from state `i` to state `j`. -/
noncomputable def dfaAdjMat {α S : Type} [Fintype α] [Fintype S] (M : DFA α S) :
    BoolMat (Fintype.card S) :=
  letI := Classical.decEq S
  let e := Fintype.equivFin S
  fun i j => decide (∃ a : α, M.step (e.symm i) a = e.symm j)

/-- Exact correspondence between Boolean matrix powers of `dfaAdjMat M` and fixed-length word
evaluation in `M`: `bmmPow (dfaAdjMat M) k (e s) (e t) = true` iff there exists a word `w` of
length `k` with `M.evalFrom s w = t`. -/
theorem dfaAdjMat_pow_iff {α S : Type} [Fintype α] [Fintype S] (M : DFA α S) :
    ∀ (k : ℕ) (s t : S),
      bmmPow (dfaAdjMat M) k (Fintype.equivFin S s) (Fintype.equivFin S t) = true ↔
        ∃ w : List α, w.length = k ∧ M.evalFrom s w = t := by
  classical
  let e := Fintype.equivFin S
  intro k
  induction k with
  | zero =>
    intro s t
    simp only [bmmPow, bmmId, decide_eq_true_eq]
    rw [(Fintype.equivFin S).injective.eq_iff]
    constructor
    · rintro rfl; exact ⟨[], rfl, rfl⟩
    · rintro ⟨w, hlen, hev⟩
      cases w with
      | nil => exact hev
      | cons _ _ => simp at hlen
  | succ k ih =>
    intro s t
    rw [bmmPow, bmmMul_iff]
    constructor
    · rintro ⟨u, hstep, hpow⟩
      let s' : S := e.symm u
      have hu : e s' = u := e.apply_symm_apply u
      have hstep' : ∃ a : α, M.step s a = s' := by
        simpa [dfaAdjMat, e, s', e.symm_apply_apply] using hstep
      obtain ⟨a, ha⟩ := hstep'
      rw [← hu] at hpow
      obtain ⟨w, hlen, hev⟩ := (ih s' t).mp hpow
      refine ⟨a :: w, by simp [hlen], ?_⟩
      change M.evalFrom (M.step s a) w = t
      rw [ha]; exact hev
    · rintro ⟨w, hlen, hev⟩
      cases w with
      | nil => simp at hlen
      | cons a tl =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        let s' := M.step s a
        refine ⟨e s', ?_, (ih s' t).mpr ⟨tl, hlen, hev⟩⟩
        simp only [dfaAdjMat, e, decide_eq_true_eq, e.symm_apply_apply]
        exact ⟨a, rfl⟩

/-- Exact correspondence between reflexive-transitive closure `bmmStar (dfaAdjMat M)` and
reachability in `M`: state `t` is reachable from `s` by some input word `w : List α` iff
`bmmStar (dfaAdjMat M) (e s) (e t) = true`. -/
theorem dfa_evalFrom_iff_bmmStar {α S : Type} [Fintype α] [Fintype S] (M : DFA α S) (s t : S) :
    bmmStar (dfaAdjMat M) (Fintype.equivFin S s) (Fintype.equivFin S t) = true ↔
      ∃ w : List α, M.evalFrom s w = t := by
  rw [bmmStar_iff_exists_pow]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨w, _, hev⟩ := (dfaAdjMat_pow_iff M k s t).mp hk
    exact ⟨w, hev⟩
  · rintro ⟨w, hev⟩
    exact ⟨w.length, (dfaAdjMat_pow_iff M w.length s t).mpr ⟨w, rfl, hev⟩⟩

/-- **DFA Non-Emptiness via Boolean Transitive Closure (`dfa_nonempty_iff_bmmStar`):**
A finite automaton `M : DFA α S` accepts a non-empty language iff `bmmStar (dfaAdjMat M)` has a
`true` entry from `M.start` to some accepting state `t ∈ M.accept`. -/
theorem dfa_nonempty_iff_bmmStar {α S : Type} [Fintype α] [Fintype S] (M : DFA α S) :
    (∃ w : List α, w ∈ M.accepts) ↔
      ∃ t ∈ M.accept,
        bmmStar (dfaAdjMat M) (Fintype.equivFin S M.start) (Fintype.equivFin S t) = true := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨M.eval w, hw, (dfa_evalFrom_iff_bmmStar M M.start (M.eval w)).mpr ⟨w, rfl⟩⟩
  · rintro ⟨t, ht, hstar⟩
    obtain ⟨w, hw⟩ := (dfa_evalFrom_iff_bmmStar M M.start t).mp hstar
    exact ⟨w, by change M.evalFrom M.start w ∈ M.accept; rw [hw]; exact ht⟩

/-- **Bridge 1 (`fm71_finite_automata_bridge`):**
Connects `bmmStar` directly to the compiled finite-word DFA `PNP.FiniteAutomata.compile words`:
1. For any finite alphabet `α` and word list `words : List (List α)`, `words ≠ []` iff
   `bmmStar (dfaAdjMat (FiniteAutomata.compile words))` reaches an accepting state from the start
   state.
2. Executable membership `FiniteAutomata.decideWord words input = true` agrees with `input ∈ words`,
   and the same adjacency matrix can be evaluated via Fischer–Meyer's recursive closure algorithm
   `fm71StarGeneral`. -/
theorem fm71_finite_automata_bridge {α : Type} [Fintype α] [DecidableEq α]
    (words : List (List α)) :
    (words ≠ [] ↔
      ∃ t ∈ (PNP.FiniteAutomata.compile words).accept,
        fm71StarGeneral (Fintype.card (PNP.FiniteAutomata.ListState words))
          (dfaAdjMat (PNP.FiniteAutomata.compile words))
          (Fintype.equivFin (PNP.FiniteAutomata.ListState words)
            (PNP.FiniteAutomata.compile words).start)
          (Fintype.equivFin (PNP.FiniteAutomata.ListState words) t) = true) ∧
    (∀ input : List α, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) := by
  refine ⟨?_, PNP.FiniteAutomata.decideWord_iff words⟩
  rw [fm71_tc_reduces_to_bmm]
  rw [← dfa_nonempty_iff_bmmStar (PNP.FiniteAutomata.compile words)]
  constructor
  · intro hne
    cases words with
    | nil => exact absurd rfl hne
    | cons w ws =>
      exact ⟨w, (PNP.FiniteAutomata.compile_accepts (w :: ws) w).mpr (by simp)⟩
  · rintro ⟨w, hw⟩
    have hmem : w ∈ words := (PNP.FiniteAutomata.compile_accepts words w).mp hw
    intro hnil; subst hnil; cases hmem

/-! ## Bridge 2: Savitch Midpoint-Splitting vs. `NC²` Iterative Squaring (`PNP.CKSAPTimeEqPSPACETheorem`) -/

/-- Boolean adjacency matrix of an alternating/nondeterministic machine `M : ATM C` restricted to
a finite configuration universe `U : Finset C` (indexed by `Fin U.card` via `U.toList`). -/
noncomputable def atmAdjMat {C : Type} [DecidableEq C] (M : ATM C) (U : Finset C) :
    BoolMat U.card :=
  fun i j =>
    let hi : i.val < U.toList.length := by rw [Finset.length_toList]; exact i.isLt
    let hj : j.val < U.toList.length := by rw [Finset.length_toList]; exact j.isLt
    let c := U.toList[i.val]'hi
    let d := U.toList[j.val]'hj
    decide ((M.mode c).IsActive) && decide (d ∈ M.next c)

-- Index of a configuration `c ∈ U` inside `Fin U.card`.
private noncomputable def finIdxOf {C : Type} [DecidableEq C] (U : Finset C) {c : C} (hc : c ∈ U) :
    Fin U.card :=
  ⟨idx U c, by
    rw [← Finset.length_toList]
    exact List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr hc)⟩

-- `U.toList` at `finIdxOf U hc` recovers `c`.
private theorem toList_finIdxOf {C : Type} [DecidableEq C] (U : Finset C) {c : C} (hc : c ∈ U) :
    U.toList[(finIdxOf U hc).val]'(by rw [Finset.length_toList]; exact (finIdxOf U hc).isLt) = c :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr hc))

/-- Exact equivalence between `k`-step `M.Reach` inside a closed universe `U` and `bmmPow` of
`atmAdjMat M U`. -/
theorem atmAdjMat_pow_iff_reach {C : Type} [DecidableEq C] (M : ATM C) (U : Finset C) :
    ∀ (k : ℕ) (c d : C) (hc : c ∈ U) (hd : d ∈ U),
      (∀ m e, M.Reach m c e → e ∈ U) →
      (bmmPow (atmAdjMat M U) k (finIdxOf U hc) (finIdxOf U hd) = true ↔ M.Reach k c d) := by
  intro k
  induction k with
  | zero =>
    intro c d hc hd _
    simp only [bmmPow, bmmId, decide_eq_true_eq]
    constructor
    · intro h
      have hval : (finIdxOf U hc).val = (finIdxOf U hd).val := congrArg Fin.val h
      have hcd : c = d := by
        have h1 := toList_finIdxOf U hc
        have h2 := toList_finIdxOf U hd
        rw [← h1, ← h2]
        congr 1
      subst hcd; exact .refl c
    · intro h
      cases h; rfl
  | succ k ih =>
    intro c d hc hd hU
    rw [bmmPow, bmmMul_iff]
    constructor
    · rintro ⟨u, hstep, hpow⟩
      let hu : u.val < U.toList.length := by rw [Finset.length_toList]; exact u.isLt
      let mid : C := U.toList[u.val]'hu
      have hmid_mem : mid ∈ U := Finset.mem_toList.mp (List.getElem_mem hu)
      have hu_eq : finIdxOf U hmid_mem = u := by
        apply Fin.ext
        have hnd : U.toList.Nodup := Finset.nodup_toList U
        exact List.Nodup.idxOf_getElem hnd u.val hu
      simp only [atmAdjMat, Bool.and_eq_true, decide_eq_true_eq, toList_finIdxOf] at hstep
      obtain ⟨hact, hnext⟩ := hstep
      have hU_mid : ∀ m e, M.Reach m mid e → e ∈ U :=
        fun m e hm => hU (m + 1) e (.step hact hnext hm)
      rw [← hu_eq] at hpow
      exact .step hact hnext ((ih mid d hmid_mem hd hU_mid).mp hpow)
    · intro hr
      cases hr with
      | @step _ mid _ _ hact hnext hr' =>
        have hmid_mem : mid ∈ U := hU 1 mid (.step hact hnext (.refl mid))
        have hU_mid : ∀ m e, M.Reach m mid e → e ∈ U :=
          fun m e hm => hU (m + 1) e (.step hact hnext hm)
        refine ⟨finIdxOf U hmid_mem, ?_, (ih mid d hmid_mem hd hU_mid).mpr hr'⟩
        simp only [atmAdjMat, Bool.and_eq_true, decide_eq_true_eq, toList_finIdxOf]
        exact ⟨hact, hnext⟩

/-- Nondeterministic `ATM` acceptance on a finite closed universe `U` equals reachability of an
accepting configuration in `bmmStar (atmAdjMat M U)`. -/
theorem atm_accepts_iff_bmmStar {C : Type} [DecidableEq C] (M : ATM C) (hN : M.IsNondet)
    (U : Finset C) (root : C) (hU : ∀ n d, M.Reach n root d → d ∈ U) :
    M.Accepts root ↔
      ∃ j : Fin U.card,
        M.mode (U.toList[j.val]'(by rw [Finset.length_toList]; exact j.isLt)) = .acc ∧
        bmmStar (atmAdjMat M U) (finIdxOf U (hU 0 root (.refl root))) j = true := by
  rw [M.accepts_iff_exists_eval]
  have hroot : root ∈ U := hU 0 root (.refl root)
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨n, -, d, hr, hacc⟩ := (M.eval_iff_path_of_nondet hN).mp ht
    have hd : d ∈ U := hU n d hr
    refine ⟨finIdxOf U hd, ?_, ?_⟩
    · rw [toList_finIdxOf]; exact hacc
    · rw [bmmStar_iff_exists_pow]
      exact ⟨n, (atmAdjMat_pow_iff_reach M U n root d hroot hd hU).mpr hr⟩
  · rintro ⟨j, hacc, hstar⟩
    let hj : j.val < U.toList.length := by rw [Finset.length_toList]; exact j.isLt
    let d : C := U.toList[j.val]'hj
    have hd : d ∈ U := Finset.mem_toList.mp (List.getElem_mem hj)
    have hj_eq : finIdxOf U hd = j :=
      Fin.ext (List.Nodup.idxOf_getElem (Finset.nodup_toList U) j.val hj)
    rw [← hj_eq, bmmStar_iff_exists_pow] at hstar
    obtain ⟨n, hn⟩ := hstar
    have hr := (atmAdjMat_pow_iff_reach M U n root d hroot hd hU).mp hn
    exact ⟨n, (M.eval_iff_path_of_nondet hN).mpr ⟨n, le_refl _, d, hr, hacc⟩⟩

/-- **Bridge 2 (`fm71_savitch_nc2_bridge`):**
Unites three characterizations of reachability on any nondeterministic configuration graph
`(M, U, root)` with `|U| ≤ 2 ^ W`:
1. `M.Accepts root` iff the iterative-squaring matrix power
   `bmmPow (bmmOr (bmmId U.card) (atmAdjMat M U)) (2 ^ Nat.clog 2 U.card)` connects `root` to an
   accepting state.
2. `M.Accepts root` iff the `O(W²)`-depth Savitch midpoint-splitting alternating machine
   (`CKSAPTimeEqPSPACETheorem.accepts_iff_savitch`) accepts `encode U W root`.
3. The explicit `NC²` iterative-squaring circuit `iterSquareTcCirc U.card` computes
   `bmmStar (atmAdjMat M U)` with depth `≤ Nat.clog 2 U.card * (Nat.clog 2 U.card + 1)`. -/
theorem fm71_savitch_nc2_bridge {C : Type} [DecidableEq C] (M : ATM C) (hN : M.IsNondet)
    (U : Finset C) (root : C) (hU : ∀ n d, M.Reach n root d → d ∈ U) (W : ℕ)
    (hW : U.card ≤ 2 ^ W) :
    (M.Accepts root ↔
      ∃ j : Fin U.card,
        M.mode (U.toList[j.val]'(by rw [Finset.length_toList]; exact j.isLt)) = .acc ∧
        bmmPow (bmmOr (bmmId U.card) (atmAdjMat M U)) (2 ^ Nat.clog 2 U.card)
          (finIdxOf U (hU 0 root (.refl root))) j = true) ∧
    (M.Accepts root ↔
      (PNP.CKSAlternatingTimeVsSpaceCore.savitchATM (encEdge M U) (encGoal M U) W).eval
        (W * (W + 2) + W + 1) (.target (encode U W root) W []) = true) ∧
    ((iterSquareTcCirc U.card).Computes ∧
      ∀ i j : Fin U.card,
        gateDepth (iterSquareTcCirc U.card).gates ((iterSquareTcCirc U.card).out i j) ≤
          Nat.clog 2 U.card * (Nat.clog 2 U.card + 1)) := by
  refine ⟨?_, accepts_iff_savitch M hN U root hU W hW, fm71_tc_nc2_depth U.card⟩
  rw [atm_accepts_iff_bmmStar M hN U root hU]
  have hpow : bmmPow (bmmOr (bmmId U.card) (atmAdjMat M U)) (2 ^ Nat.clog 2 U.card) =
      bmmStar (atmAdjMat M U) := by
    by_cases hcard : U.card = 0
    · funext i; exact absurd i.isLt (by omega)
    · have hge : U.card ≤ 2 ^ Nat.clog 2 U.card := Nat.le_pow_clog (by decide) U.card
      exact bmmPow_id_or_eq_bmmStar (A := atmAdjMat M U) (by omega)
  rw [hpow]

/-! ## Bridge 3: Polynomial-Size `TC` vs. `PSPACE` Oracle QBF Non-Uniformity (`PNP.SelfReduciblePSPACE`) -/

/-- **Bridge 3 (`fm71_self_reducible_pspace_bridge`):**
Contrasts the uniform algebraic equivalence and `NC²` parallelizability of directed reachability
(`TC`) against `PSPACE`-level non-uniformity (`PNP.SelfReduciblePSPACE`):
1. `BMM` and `TC` share the exact same polynomial circuit exponent `α = p / q ≥ 2`
   (`fm71_bmm_equiv_tc_complexity`), and `TC` admits an explicit `O((log n)²)`-depth `NC²` circuit
   (`fm71_tc_nc2_depth`).
2. In contrast, while `SelfReduciblePSPACE.bstarQBF` is a `QBF`-collapsing oracle, no single
   uniform oracle machine decides `OracleQBF.Sat A` in polynomial time across all `QBF`-collapsing
   oracles (`no_uniform_qbf_collapsing_solver`). -/
theorem fm71_self_reducible_pspace_bridge :
    (∀ p q : ℕ, 0 < q → 2 * q ≤ p → (HasBmmCircExp p q ↔ HasTcCircExp p q)) ∧
    (∀ n : ℕ, (iterSquareTcCirc n).Computes ∧
      (∀ i j : Fin n,
        gateDepth (iterSquareTcCirc n).gates ((iterSquareTcCirc n).out i j) ≤
          Nat.clog 2 n * (Nat.clog 2 n + 1))) ∧
    (PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      ¬ ∃ e : Nat, ∀ A : List Bool → Bool,
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  refine ⟨fun _ _ hq hp => fm71_bmm_equiv_tc_complexity hq hp,
    fun n => fm71_tc_nc2_depth n,
    PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Bridge 4: Unconditional Monotone `n³` Separation vs. `SAT` Time-Space Ceilings (`PNP.SATTimeSpaceTradeoff`) -/

/-- **Bridge 4 (`fm71_sat_time_space_bridge`):**
Contrasts unconditional monotone circuit lower bounds for `BMM` against the indirect-diagonalization
time-space barriers for `SAT` (`PNP.SATTimeSpaceTradeoff`):
1. Every monotone `BMM_n` circuit requires `≥ n³` `AND` gates and (for `n ≥ 1`) `≥ n²(n - 1)` `OR`
   gates, attained with equality by `schoolbookMonoCirc n n n`, while subcubic non-monotone `BMM`
   and subcubic `TC` are equivalent (`fm71_subcubic_bmm_iff_subcubic_tc`) and strictly beat every
   monotone circuit (`fm71_monotone_vs_nonmonotone_separation`).
2. For `SAT` in `TimeSpaceSystem`, 1-round and 2-round indirect diagonalization refute `c² < 2` and
   `c³ < 2` (`one_round_c_squared_lt_two`, `two_round_c_cubed_lt_two`), yet the explicit
   `barrierModel` satisfies `SATInDTIMESpace barrierModel 2 0` (`indirect_diag_barrier_model`),
   demonstrating a hard `c = 2` ceiling for the abstract time-space axioms alone. -/
theorem fm71_sat_time_space_bridge :
    (∀ n : ℕ,
      (∀ C : MonoCirc n n n, C.ComputesBmm →
        n ^ 3 ≤ C.andCount ∧ (1 ≤ n → n ^ 2 * (n - 1) ≤ C.orCount)) ∧
      ((schoolbookMonoCirc n n n).ComputesBmm ∧
        (schoolbookMonoCirc n n n).andCount = n ^ 3)) ∧
    (HasSubcubicBmmCirc ↔ HasSubcubicTcCirc) ∧
    (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang),
      sys.D = 1 → ∀ {c : ℚ}, 0 ≤ c →
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c 0 → c ^ 2 < 2 → False) ∧
    (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang),
      sys.D = 1 → ∀ {c : ℚ}, 0 ≤ c →
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c 0 → c ^ 3 < 2 → False) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 := by
  refine ⟨fun n => ⟨(fm71_monotone_bmm_cubic_lb n).1,
      ⟨(fm71_monotone_bmm_cubic_lb n).2.1, (fm71_monotone_bmm_cubic_lb n).2.2.1⟩⟩,
    fm71_subcubic_bmm_iff_subcubic_tc,
    fun {_} sys hD {_} hc hsat hc2 =>
      PNP.SATTimeSpaceTradeoff.one_round_c_squared_lt_two sys hD hc hsat hc2,
    fun {_} sys hD {_} hc hsat hc3 =>
      PNP.SATTimeSpaceTradeoff.two_round_c_cubed_lt_two sys hD hc hsat hc3,
    PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩

/-! ## Bridge 5: Unconditional Separations & Four-Barrier Panorama (`PNP.GrandBarrierSynthesis`) -/

/-- **Bridge 5 (`fm71_grand_barrier_bridge`):**
Integrates the Fischer–Meyer algebraic-vs.-monotone landscape (`BMM ≡ TC`, `bmm_via_int_matmul`,
exact `n³` monotone lower bound, and kernel-verified concrete witnesses) with the repository's
choice-free unconditional separations (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`)
and seven-way `¬InP satWord` equivalence (`GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`). -/
theorem fm71_grand_barrier_bridge :
    (∀ {m p n : ℕ} (A : BoolRect m p) (B : BoolRect p n) (i : Fin m) (j : Fin n),
      bmmMul A B i j = true ↔ 0 < intMatMul (matToInt A) (matToInt B) i j) ∧
    (∀ {n : ℕ} (A B : BoolMat n),
      block3x3_13 (bmmStar (fm71BmmToTcMat A B)) = bmmMul A B) ∧
    (∀ (n : ℕ) (M : BoolMat n), fm71StarGeneral n M = bmmStar M) ∧
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) := by
  refine ⟨fun A B i j => bmm_via_int_matmul A B i j,
    fun A B => fm71_bmm_reduces_to_tc A B,
    fun n M => fm71_tc_reduces_to_bmm n M,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩

/-! ## Grand Capstone Synthesis Theorem -/

/-- **Grand Atlas Capstone (`fm71_fischer_meyer_1971_grand_atlas`):**
Cohesive single-entry theorem bundling all landmark results of the Fischer–Meyer (1971)
formalization chain:
1. **Algebraic Core:** `2 × 2` block star identity (`fm71_block_star_identity`) and exact
   Boolean-to-integer matrix multiplication reduction (`bmm_via_int_matmul`).
2. **Bidirectional Equivalence (`Flagship Theorem 1`):** Exact circuit equivalence
   `HasBmmCircExp p q ↔ HasTcCircExp p q` for all `p / q ≥ 2`, subcubic equivalence
   `HasSubcubicBmmCirc ↔ HasSubcubicTcCirc`, and `O((log n)²)`-depth `NC²` iterative squaring.
3. **Exact Monotone Lower Bound (`Flagship Theorem 2`):** Unconditional `n³` `AND`-gate and
   `n²(n - 1)` `OR`-gate lower bounds attained with equality by `schoolbookMonoCirc n n n`.
4. **Sharpness & Concrete Witnesses (`Flagship Theorem 3`):** `2n × 2n` squaring, `3n × 3n`
   symmetric squaring, and kernel-verified `decide` witnesses on `C₄`, `P₄`, and `2 × 2` `BMM`.
5. **Cross-Module Integration:** Live connections to `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`,
   `SelfReduciblePSPACE`, `SATTimeSpaceTradeoff`, and `GrandBarrierSynthesis`. -/
theorem fm71_fischer_meyer_1971_grand_atlas :
    -- (1) Algebraic core: block star identity & integer-ring reduction
    (∀ {m k : ℕ} (A : BoolMat m) (B : BoolRect m k) (C : BoolRect k m) (D : BoolMat k),
      let As := bmmStar A
      let E := bmmStar (bmmOr D (bmmMul (bmmMul C As) B))
      bmmStar (block2x2 A B C D) =
        block2x2
          (bmmOr As (bmmMul (bmmMul (bmmMul (bmmMul As B) E) C) As))
          (bmmMul (bmmMul As B) E)
          (bmmMul (bmmMul E C) As)
          E) ∧
    (∀ {m p n : ℕ} (A : BoolRect m p) (B : BoolRect p n) (i : Fin m) (j : Fin n),
      bmmMul A B i j = true ↔ 0 < intMatMul (matToInt A) (matToInt B) i j) ∧
    -- (2) Flagship Theorem 1: BMM ≡ TC circuit complexity & NC² iterative squaring
    (∀ p q : ℕ, 0 < q → 2 * q ≤ p → (HasBmmCircExp p q ↔ HasTcCircExp p q)) ∧
    (HasSubcubicBmmCirc ↔ HasSubcubicTcCirc) ∧
    (∀ n : ℕ, (iterSquareTcCirc n).Computes ∧
      (∀ i j : Fin n,
        gateDepth (iterSquareTcCirc n).gates ((iterSquareTcCirc n).out i j) ≤
          Nat.clog 2 n * (Nat.clog 2 n + 1))) ∧
    -- (3) Flagship Theorem 2: exact n³ AND & n²(n - 1) OR monotone lower bound + tightness
    (∀ n : ℕ,
      (∀ C : MonoCirc n n n, C.ComputesBmm →
        n ^ 3 ≤ C.andCount ∧ (1 ≤ n → n ^ 2 * (n - 1) ≤ C.orCount)) ∧
      ((schoolbookMonoCirc n n n).ComputesBmm ∧
        (schoolbookMonoCirc n n n).andCount = n ^ 3 ∧
        (1 ≤ n → (schoolbookMonoCirc n n n).orCount = n ^ 2 * (n - 1)))) ∧
    -- (4) Flagship Theorem 3: squaring sharpness & kernel-verified concrete witnesses
    ((fm71StarRec 2 cycle4Mat = fun _ _ => true) ∧
      (fm71StarRec 2 path4Mat = fun i j => decide (i.val ≤ j.val)) ∧
      (block3x3_13 (bmmStar (fm71BmmToTcMat witnessA2 witnessB2)) =
        fun i j => decide (i.val = 1 ∨ j.val = 1))) ∧
    -- (5) Cross-module bridge witnesses
    (PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  refine ⟨fun A B C D => fm71_block_star_identity A B C D,
    fun A B i j => bmm_via_int_matmul A B i j,
    fun _ _ hq hp => fm71_bmm_equiv_tc_complexity hq hp,
    fm71_subcubic_bmm_iff_subcubic_tc,
    fun n => fm71_tc_nc2_depth n,
    fun n => fm71_monotone_bmm_cubic_lb n,
    ⟨fm71StarRec_cycle4_witness, fm71StarRec_path4_witness,
      fm71_sharpness_and_concrete_witnesses.2.2.2.2⟩,
    ⟨fm71_self_reducible_pspace_bridge.2.2.1,
      fm71_sat_time_space_bridge.2.2.2.2,
      fm71_grand_barrier_bridge.2.2.2.1⟩⟩

end PNP.FM71.Atlas
