/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.SipserDepthPHPUpperBound
import PNP.AC0FregePHPLowerBound
import PNP.AC0FregeTseitinSeparations

/-!
# Depth-Calibrated Multi-Switching Core & Exact-Depth Padding Pullback

Bridges the `depthSepCNF d N` upper-bound engine (`PNP.SipserDepthPHPUpperBound`) with the
iterated multi-switching / `k`-evaluation lower-bound engine (`PNP.AC0FregePHPKEval` and
`PNP.AC0FregePHPLowerBound`, following Krajíček 1994, Impagliazzo–Krajíček 2002,
Pitassi–Rossman–Servedio–Tan *STOC* 2016 / *SIAM J. Comput.*, and Håstad *JACM* 2020), and
establishes the exact-depth padding pullback from `depthSepCNF d N` back to `phpCNF (phpScaleM d N)`.

Prior-art attribution:
- `cslib-frontier` (`Boolean/Hastad.lean` for circuit switching, `Logics/Propositional/Frege.lean`).
- `open-goat/pequalnp-proofs` (`Defs/ProofComplexityLin.lean`).

## Main Results

1. **Depth-`0` Vacuity & Depth-Monotone `PSimulates` Infrastructure (`Section 1`):**
   - `ac0Frege_depth_zero_empty`: no depth-`0` pure `AC⁰`-Frege refutation exists for any CNF
     (every `.hyp` axiom introduces a depth-`1` `orList`, and pure `[]` derivations are sound).
   - `ac0Frege_widen_depth` and `ac0PKFregeSystem_p_simulates_of_le`: whenever `d₁ ≤ d₂`,
     `PSimulates (ac0PKFregeSystem d₂) (ac0PKFregeSystem d₁)`.
   - `strict_p_separation_of_depth_tradeoff`: packages depth monotonicity + non-simulation into
     `StrictPSimulates (ac0PKFregeSystem d₂) (ac0PKFregeSystem d₁)`.
2. **Exact-Depth Padding Pullback `depthSepCNF d N → phpCNF (phpScaleM d N)` (`Section 2`):**
   - `ac0Frege_pad_pullback`: for `1 ≤ d`, substituting `.const true` on all `N` padding
     variables pulls any `AC0FregeRefutation (depthSepCNF d N) d` back to an
     `AC0FregeRefutation (phpCNF (phpScaleM d N)) d` at the **exact same depth `d`** with
     symbol-size blowup factor at most `2 * phpScaleM d N + 8`.
3. **Iterated Switching Collapse & `k`-Evaluation Wrapper (`Section 3`):**
   - `ac0Frege_php_keval_contradiction` and `ac0Frege_depthSepCNF_pullback_lb`: directly connect
     `iterated_php_switching_collapse`, `keval_sound_for_ac0Frege`, and
     `ac0_frege_php_exp_lower_bound_of_pow` to `depthSepCNF d N`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AC0FregeMultiSwitchingCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP
open PNP.AC0FregePHPSwitching
open PNP.AC0FregePHPKEval
open PNP.AC0FregePHPLowerBound
open PNP.AC0FregeTseitinCore
open PNP.AC0FregeTseitinSeparations
open PNP.SipserDepthTautologies
open PNP.SipserDepthPHPUpperBound

/-! ## Section 1: Depth-`0` Vacuity, Depth Monotonicity, and `StrictPSimulates` Packaging -/

private theorem foldl_max_depth_mem_le {n : Nat} :
    ∀ (l : List (AC0Sequent n)) (acc d : Nat),
      l.foldl (fun a S => max a S.depth) acc ≤ d →
      ∀ S ∈ l, S.depth ≤ d
  | [], _, _, _, _, hS => by cases hS
  | S :: ss, acc, d, hfold, T, hT => by
      dsimp only [List.foldl_cons] at hfold
      have hacc_le : max acc S.depth ≤ d := by
        have hm : ∀ (xs : List (AC0Sequent n)) (a : Nat),
            a ≤ xs.foldl (fun x Y => max x Y.depth) a := by
          intro xs
          induction xs with
          | nil => intro a; exact Nat.le_refl a
          | cons X xs ih =>
              intro a
              dsimp only [List.foldl_cons]
              exact Nat.le_trans (Nat.le_max_left _ _) (ih (max a X.depth))
        exact Nat.le_trans (hm ss (max acc S.depth)) hfold
      rcases List.mem_cons.mp hT with rfl | hrest
      · exact Nat.le_trans (Nat.le_max_right _ _) hacc_le
      · exact foldl_max_depth_mem_le ss (max acc S.depth) d hfold T hrest

private theorem pure_steps_valid_of_no_hyp {n : Nat} (cnf : CNF n) :
    ∀ (steps : List (AC0FregeStep n)) (prev : List (AC0Sequent n)),
      ac0FregeStepsValid cnf prev steps = true →
      (∀ s ∈ steps, ∀ c, s ≠ .hyp c) →
      ac0FregeStepsValid ([] : CNF n) prev steps = true
  | [], _, _, _ => rfl
  | s :: ss, prev, hv, hnh => by
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv ⊢
      have hs_pure : s.isValid ([] : CNF n) prev = true := by
        cases hs : s with
        | hyp c => exact False.elim (hnh s List.mem_cons_self c hs)
        | ax φ | constFalseL | constTrueR | struct _ _ _ | cut _ _ _ _ _ | negL _ _ _ _ =>
            rw [hs] at hv; exact hv.1
        | negR _ _ _ _ | andL _ _ _ _ _ | andR _ _ _ _ | orL _ _ _ _ | orR _ _ _ _ =>
            rw [hs] at hv; exact hv.1
      exact ⟨hs_pure, pure_steps_valid_of_no_hyp cnf ss (prev ++ [s.sequent]) hv.2
        (fun t ht => hnh t (List.mem_cons_of_mem _ ht))⟩

/-- No depth-`0` pure `AC⁰`-Frege refutation exists for any CNF `cnf`: every CNF clause axiom `.hyp c`
produces a depth-`1` disjunction `clauseToAC02 c`, while pure derivations without `.hyp` are sound
on the empty CNF `[]`. -/
theorem ac0Frege_depth_zero_empty {n : Nat} (cnf : CNF n) :
    AC0FregeRefutation cnf 0 → False := by
  intro π
  have hnohyp : ∀ s ∈ π.steps, ∀ c, s ≠ .hyp c := by
    intro s hs c hsc
    have hmem : s.sequent ∈ ac0FregeRun [] π.steps := by
      have run_sub : ∀ (rs : List (AC0FregeStep n)) (pr : List (AC0Sequent n)) (T : AC0Sequent n),
          T ∈ pr → T ∈ ac0FregeRun pr rs := by
        intro rs
        induction rs with
        | nil => intro _ _ h; exact h
        | cons x xs ixh =>
            intro pr T h; exact ixh (pr ++ [x.sequent]) T (List.mem_append_left _ h)
      have aux : ∀ (ss : List (AC0FregeStep n)) (prev : List (AC0Sequent n)),
          s ∈ ss → s.sequent ∈ ac0FregeRun prev ss := by
        intro ss
        induction ss with
        | nil => intro _ hm; cases hm
        | cons t rest ih =>
            intro prev hm
            rcases List.mem_cons.mp hm with rfl | hrest
            · exact run_sub rest (prev ++ [s.sequent]) s.sequent
                (List.mem_append_right _ List.mem_cons_self)
            · exact ih (prev ++ [t.sequent]) hrest
      exact aux π.steps [] hs
    have hdep : s.sequent.depth ≤ 0 := foldl_max_depth_mem_le (ac0FregeRun [] π.steps) 0 0 π.depth_le
      s.sequent hmem
    rw [hsc] at hdep
    dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth] at hdep
    rw [clauseToAC02_depth c] at hdep
    omega
  let π0 : AC0FregeRefutation ([] : CNF n) 0 :=
    { steps := π.steps
      valid := pure_steps_valid_of_no_hyp cnf π.steps [] π.valid hnohyp
      nonempty := π.nonempty
      last_eq := π.last_eq
      depth_le := π.depth_le
      no_xor := π.no_xor }
  have hunsat : CNF.Unsatisfiable ([] : CNF n) := ac0Frege_refutation_sound π0
  have hev := hunsat (fun _ => false)
  cases hev

/-- Monotonicity of concrete `AC0FregeRefutation` in the alternation depth bound `d ≤ d'`. -/
def ac0Frege_widen_depth {n d d' : Nat} {cnf : CNF n} (hd : d ≤ d')
    (π : AC0FregeRefutation cnf d) : AC0FregeRefutation cnf d' where
  steps := π.steps
  valid := π.valid
  nonempty := π.nonempty
  last_eq := π.last_eq
  depth_le := Nat.le_trans π.depth_le hd
  no_xor := π.no_xor

/-- `symbolSize` is invariant under `ac0Frege_widen_depth`. -/
theorem ac0Frege_widen_depth_size {n d d' : Nat} {cnf : CNF n} (hd : d ≤ d')
    (π : AC0FregeRefutation cnf d) :
    (ac0Frege_widen_depth hd π).symbolSize = π.symbolSize := rfl

/-- Depth-`d₂` `AC⁰`-Frege `p`-simulates depth-`d₁` `AC⁰`-Frege whenever `d₁ ≤ d₂`. -/
theorem ac0PKFregeSystem_p_simulates_of_le {d₁ d₂ : Nat} (hd : d₁ ≤ d₂) :
    PSimulates (ac0PKFregeSystem d₂) (ac0PKFregeSystem d₁) := by
  refine ⟨1, 1, fun {n cnf} π => ⟨ac0Frege_widen_depth hd π, ?_⟩⟩
  change π.symbolSize ≤ 1 * (π.symbolSize + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one, Nat.one_mul]
  omega

/-- Every `ac0PKFregeSystem d` trivially `p`-simulates `ac0PKFregeSystem 0`. -/
theorem ac0PKFregeSystem_p_simulates_zero (d : Nat) :
    PSimulates (ac0PKFregeSystem d) (ac0PKFregeSystem 0) :=
  ac0PKFregeSystem_p_simulates_of_le (Nat.zero_le d)

/-- Any depth tradeoff `d₁ ≤ d₂` with `¬ PSimulates (ac0PKFregeSystem d₁) (ac0PKFregeSystem d₂)`
yields `StrictPSimulates (ac0PKFregeSystem d₂) (ac0PKFregeSystem d₁)`. -/
theorem strict_p_separation_of_depth_tradeoff (d₁ d₂ : Nat) (hd : d₁ ≤ d₂)
    (hnot : ¬ PSimulates (ac0PKFregeSystem d₁) (ac0PKFregeSystem d₂)) :
    StrictPSimulates (ac0PKFregeSystem d₂) (ac0PKFregeSystem d₁) :=
  ⟨ac0PKFregeSystem_p_simulates_of_le hd, hnot⟩

/-! ## Section 2: Exact-Depth Padding Pullback (`depthSepCNF d N → phpCNF (phpScaleM d N)`) -/

private theorem sumSize_litMap_le {n : Nat} (c : Clause n) :
    AC02Formula.size.sumSize (c.map litToAC02) ≤ 2 * c.length := by
  induction c with
  | nil => exact Nat.zero_le 0
  | cons l ls ih =>
      simp only [List.map_cons, AC02Formula.size.sumSize, List.length_cons]
      have hl : (litToAC02 l).size ≤ 2 := by
        dsimp only [litToAC02]
        cases l.sign <;> simp [AC02Formula.size]
      omega

private theorem clauseToAC02_size_le {n : Nat} (c : Clause n) :
    (clauseToAC02 c).size ≤ 2 * c.length + 1 := by
  dsimp only [clauseToAC02, AC02Formula.size]
  have := sumSize_litMap_le c
  omega

private theorem phpCNF_clause_length_le (m : Nat) :
    ∀ c ∈ phpCNF m, c.length ≤ m + 2 := by
  intro c hc
  dsimp only [phpCNF] at hc
  rcases List.mem_append.mp hc with h1 | h2
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
    simp [phpTotalityClause]
  · obtain ⟨i₁, _, h2'⟩ := List.mem_flatMap.mp h2
    obtain ⟨i₂, _, h2''⟩ := List.mem_flatMap.mp h2'
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2''
    simp [phpInjectivityClause]

private theorem clauseToAC02_hasNoXor_loc {n : Nat} (c : Clause n) :
    (clauseToAC02 c).hasNoXor = true := by
  dsimp only [clauseToAC02]
  dsimp only [AC02Formula.hasNoXor]
  induction c with
  | nil => rfl
  | cons l ls ih =>
      rw [List.map_cons]
      dsimp only [AC02Formula.hasNoXor.allNoXor]
      rw [Bool.and_eq_true]
      refine ⟨?_, ih⟩
      dsimp only [litToAC02]; cases l.sign <;> rfl

private def deriveHypClause {n : Nat} {cnf : CNF n} (c : Clause n) (hc : c ∈ cnf) :
    AC0FregeDerivation cnf 1 ⟨[], [clauseToAC02 c]⟩ where
  steps := [.hyp c]
  valid := by simp [ac0FregeStepsValid, AC0FregeStep.isValid, hc]
  nonempty := List.cons_ne_nil _ _
  last_eq := rfl
  depth_le := by
    simp [ac0FregeRun, AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
      clauseToAC02_depth]
  no_xor := by
    simp [ac0FregeRun, AC0FregeStep.sequent, AC0Sequent.hasNoXor, clauseToAC02_hasNoXor_loc]

private def deriveConstTrueDisj {n : Nat} (cnf : CNF n) :
    AC0FregeDerivation cnf 1 ⟨[], [.orList [.const true]]⟩ where
  steps := [.constTrueR, .orR 0 0 [.const true] [] []]
  valid := by simp [ac0FregeStepsValid, ac0FregeRun, AC0FregeStep.isValid, AC0FregeStep.sequent,
    AC02Formula.hasNoXor]
  nonempty := List.cons_ne_nil _ _
  last_eq := rfl
  depth_le := by
    simp [ac0FregeRun, AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
      AC02Formula.depth]
  no_xor := by
    simp [ac0FregeRun, AC0FregeStep.sequent, AC0Sequent.hasNoXor, AC02Formula.hasNoXor,
      AC02Formula.hasNoXor.allNoXor]

private theorem subst_liftClause_eq {n k : Nat} (c : Clause n) :
    let m := n + k
    let σ : Fin m → AC02Formula n := fun v => if h : v.val < n then .var ⟨v.val, h⟩ else .const true
    substAC02 σ (clauseToAC02 (liftClause (Fin.castAdd k) c)) = clauseToAC02 c := by
  intro m σ
  dsimp only [clauseToAC02, liftClause, substAC02]
  congr 1
  have hm : ∀ (xs : List (Lit n)),
      substAC02.substList σ ((xs.map (liftLit (Fin.castAdd k))).map litToAC02) =
        xs.map litToAC02 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons l ls ih =>
        rw [List.map_cons, List.map_cons, List.map_cons]
        change substAC02 σ (litToAC02 (liftLit (Fin.castAdd k) l)) ::
          substAC02.substList σ ((ls.map (liftLit (Fin.castAdd k))).map litToAC02) =
          litToAC02 l :: ls.map litToAC02
        rw [ih]
        congr 1
        dsimp only [liftLit, litToAC02]
        have hlt : (Fin.castAdd k l.var).val < n := l.var.isLt
        have hσv : σ (Fin.castAdd k l.var) = .var l.var := by
          dsimp only [σ]
          split_ifs with hc
          · rfl
          · exact absurd hlt hc
        cases l.sign <;> simp [substAC02, hσv]
  exact hm c

private theorem subst_padClause_eq {n k : Nat} (i : Fin k) :
    let m := n + k
    let σ : Fin m → AC02Formula n := fun v => if h : v.val < n then .var ⟨v.val, h⟩ else .const true
    substAC02 σ (clauseToAC02 ([⟨⟨n + i.val, by omega⟩, true⟩] : Clause m)) =
      .orList [.const true] := by
  intro m σ
  have hge : ¬ n + i.val < n := by omega
  have hσv : σ ⟨n + i.val, by omega⟩ = .const true := by
    dsimp only [σ]
    exact dite_eq_right_iff.mpr fun hc => absurd hc hge
  simp only [clauseToAC02, litToAC02, ite_true, List.map_cons, List.map_nil, substAC02,
    substAC02.substList, hσv]

private def findPhpPreimage {m N : Nat} (c : Clause ((m + 1) * m + N)) :
    Option (Clause ((m + 1) * m)) :=
  (phpCNF m).find? fun c₀ => decide (liftClause (Fin.castAdd N) c₀ = c)

private theorem findPhpPreimage_some {m N : Nat} {c : Clause ((m + 1) * m + N)} {c₀ : Clause ((m + 1) * m)}
    (h : findPhpPreimage c = some c₀) :
    c₀ ∈ phpCNF m ∧ liftClause (Fin.castAdd N) c₀ = c := by
  obtain ⟨hp, as, bs, heq, _⟩ := List.find?_eq_some_iff_append.mp h
  exact ⟨heq ▸ List.mem_append_right as List.mem_cons_self, of_decide_eq_true hp⟩

private theorem findPhpPreimage_none {m N : Nat} {c : Clause ((m + 1) * m + N)}
    (h : findPhpPreimage (m := m) c = none) :
    c ∉ liftCNF (Fin.castAdd N) (phpCNF m) := by
  intro hmem
  obtain ⟨c₀, hc₀, heq⟩ := List.mem_map.mp hmem
  have hfn := List.find?_eq_none.mp h c₀ hc₀
  simp [heq] at hfn

private def findPadIdx {m N : Nat} (c : Clause ((m + 1) * m + N)) : Option (Fin N) :=
  (List.finRange N).find? fun i =>
    decide (([⟨⟨(m + 1) * m + i.val, by omega⟩, true⟩] : Clause ((m + 1) * m + N)) = c)

private theorem findPadIdx_of_mem {m N : Nat} {c : Clause ((m + 1) * m + N)}
    (h : c ∈ depthSepPadClauses m N) :
    ∃ i : Fin N, findPadIdx c = some i := by
  dsimp only [findPadIdx]
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  have hne : ((List.finRange N).find? fun j =>
      decide (([⟨⟨(m + 1) * m + j.val, by omega⟩, true⟩] : Clause ((m + 1) * m + N)) =
        [⟨⟨(m + 1) * m + i.val, by omega⟩, true⟩])).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨i, hi, by simp⟩
  exact Option.isSome_iff_exists.mp hne

private theorem findPadIdx_spec {m N : Nat} {c : Clause ((m + 1) * m + N)} {i : Fin N}
    (h : findPadIdx c = some i) :
    ([⟨⟨(m + 1) * m + i.val, by omega⟩, true⟩] : Clause ((m + 1) * m + N)) = c :=
  of_decide_eq_true (List.find?_eq_some_iff_append.mp h).1

/-- **Exact-Depth Padding Pullback (`ac0Frege_pad_pullback`):**
For every `d ≥ 1` and `N : Nat`, substituting `.const true` for the `N` padding variables maps any
depth-`d` `AC⁰`-Frege refutation `π` of `depthSepCNF d N` to a depth-`d` `AC⁰`-Frege refutation `π'`
of the unpadded `phpCNF (phpScaleM d N)` at the **exact same depth `d`**, with symbol-size overhead
bounded by `2 * phpScaleM d N + 8`. -/
def ac0Frege_pad_pullback {d N : Nat} (hd : 1 ≤ d)
    (π : AC0FregeRefutation (depthSepCNF d N) d) :
    { π' : AC0FregeRefutation (phpCNF (phpScaleM d N)) d //
      π'.symbolSize ≤ π.symbolSize * (2 * phpScaleM d N + 8) } := by
  let m := phpScaleM d N
  let n₀ := (m + 1) * m
  let B := 2 * m + 8
  let σ : Fin (depthSepVarCount d N) → AC02Formula n₀ :=
    fun v => if h : v.val < n₀ then .var ⟨v.val, h⟩ else .const true
  have hσ_nx : ∀ v, (σ v).hasNoXor = true := fun v => by
    dsimp only [σ]; split <;> rfl
  have hd₀ : ∀ v, (σ v).depth ≤ 0 := fun v => by
    dsimp only [σ]; split <;> exact Nat.le_refl 0
  have hs₀ : ∀ v, (σ v).size ≤ 1 := fun v => by
    dsimp only [σ]; split <;> exact Nat.le_refl 1
  have hhyps : ∀ (c : Clause (depthSepVarCount d N)), c ∈ depthSepCNF d N →
      { πc : AC0FregeDerivation (phpCNF m) 1 ⟨[], [substAC02 σ (clauseToAC02 c)]⟩ //
        πc.symbolSize ≤ B } := fun c hc => by
    cases hpre : findPhpPreimage (m := m) c with
    | some c₀ =>
        have hc₀ := findPhpPreimage_some hpre
        have hsub_eq : substAC02 σ (clauseToAC02 c) = clauseToAC02 c₀ := by
          rw [← hc₀.2]
          exact subst_liftClause_eq c₀
        let πc0 := deriveHypClause c₀ hc₀.1
        refine ⟨{
          steps := πc0.steps
          valid := πc0.valid
          nonempty := πc0.nonempty
          last_eq := by dsimp only [πc0]; rw [hsub_eq]; exact πc0.last_eq
          depth_le := πc0.depth_le
          no_xor := πc0.no_xor
        }, ?_⟩
        change πc0.symbolSize ≤ B
        simp only [AC0FregeDerivation.symbolSize, πc0, deriveHypClause, ac0FregeRun, List.nil_append,
          List.foldl_cons, List.foldl_nil, AC0FregeStep.sequent, AC0Sequent.size,
          AC02Formula.size.sumSize]
        have hcl := clauseToAC02_size_le c₀
        have hlen := phpCNF_clause_length_le m c₀ hc₀.1
        dsimp only [B]
        omega
    | none =>
        have hnotin := findPhpPreimage_none hpre
        have hpad : c ∈ depthSepPadClauses m N := by
          dsimp only [depthSepCNF] at hc
          exact (List.mem_append.mp hc).resolve_left hnotin
        cases hi : findPadIdx (m := m) c with
        | none =>
            exfalso
            obtain ⟨j, hj⟩ := findPadIdx_of_mem hpad
            rw [hi] at hj
            cases hj
        | some i =>
            have hi_eq := findPadIdx_spec hi
            have hsub_eq : substAC02 σ (clauseToAC02 c) = .orList [.const true] := by
              rw [← hi_eq]
              exact subst_padClause_eq i
            let πct := deriveConstTrueDisj (phpCNF m)
            refine ⟨{
              steps := πct.steps
              valid := πct.valid
              nonempty := πct.nonempty
              last_eq := by dsimp only [πct]; rw [hsub_eq]; exact πct.last_eq
              depth_le := πct.depth_le
              no_xor := πct.no_xor
            }, ?_⟩
            change πct.symbolSize ≤ B
            have hsz : πct.symbolSize = 6 := by
              simp [πct, deriveConstTrueDisj, AC0FregeDerivation.symbolSize, ac0FregeRun,
                AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size, AC02Formula.size.sumSize]
            dsimp only [B]
            omega
  obtain ⟨π', hπ'⟩ := ac0Frege_cnf_pullback (d₀ := 0) (s₀ := 1) (d_hyp := 1) (B := B)
    σ hσ_nx hd₀ (Nat.le_refl 1) hs₀ (by dsimp only [B]; omega) hhyps π
  have hM_eq : max 1 B = B := by dsimp only [B]; omega
  rw [hM_eq] at hπ'
  let πOut : AC0FregeRefutation (phpCNF (phpScaleM d N)) d :=
    { steps := π'.steps
      valid := π'.valid
      nonempty := π'.nonempty
      last_eq := π'.last_eq
      depth_le := Nat.le_trans π'.depth_le (by omega)
      no_xor := π'.no_xor }
  exact ⟨πOut, hπ'⟩

/-! ## Section 3: Multi-Switching Collapse & Scaled `depthSepCNF` Lower-Bound Wrappers -/

/-- **Iterated Multi-Switching Contradiction on `PHP(n + 1, n)`
(`ac0Frege_php_keval_contradiction`):**
Direct bridge to `iterated_php_switching_collapse` and `keval_sound_for_ac0Frege`: any depth-`d`
`AC⁰`-Frege refutation `π` of `phpCNF n` of symbol size `< 2 ^ (s - 1)` when
`(64 * s) ^ (5 ^ (d + 1)) ≤ n` produces a height-`≤ 2 * s` `k`-evaluation `ρ` verifying
`kevalTree ρ (seqFormula ⟨[], []⟩)` is `allTrue`, yielding a contradiction. -/
theorem ac0Frege_php_keval_contradiction {d n s : Nat} (hs : 2 ≤ s)
    (hn : (64 * s) ^ (5 ^ (d + 1)) ≤ n)
    (π : AC0FregeRefutation (phpCNF n) d) (hsmall : π.symbolSize < 2 ^ (s - 1)) : False := by
  have hlb := ac0Frege_php_size_lower_bound_of_param d n s hs hn π
  omega

/-- Direct `iterated_php_switching_collapse` + `keval_sound_for_ac0Frege` witness extraction on
`depthSepCNF d N` (`1 ≤ d`) whenever a small depth-`d` refutation exists: composes
`ac0Frege_pad_pullback` with `ac0_frege_php_exp_lower_bound_of_pow`. -/
theorem ac0Frege_depthSepCNF_pullback_lb {d N m₀ : Nat} (hd : 1 ≤ d) (hm : 4 ≤ m₀)
    (hpow : m₀ ^ (5 ^ (d + 2)) ≤ phpScaleM d N)
    (π : AC0FregeRefutation (depthSepCNF d N) d) :
    2 ^ m₀ ≤ π.symbolSize * (2 * phpScaleM d N + 8) := by
  obtain ⟨π', hπ'⟩ := ac0Frege_pad_pullback hd π
  have hlb := ac0_frege_php_exp_lower_bound_of_pow d (phpScaleM d N) m₀ hm hpow π'
  exact Nat.le_trans hlb hπ'

end PNP.AC0FregeMultiSwitchingCore
