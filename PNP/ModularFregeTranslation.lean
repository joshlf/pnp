/-
Copyright (c) 2026 Josh Lehner and Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Lehner
-/
import PNP.ModularFregeCore
import PNP.ModularBoundedArithCore
import PNP.AC0FregeTseitinCore

/-!
# General `AC⁰[p]`-Frege Refutations & Paris–Wilkie Translation `V⁰[p] → AC⁰[p]`-Frege

This module builds the algebraic `MOD_p` proof combinators, polynomial-size `AC⁰[p]`-Frege
refutations of modular `Tseitin` and `Mod_p` Partition contradictions (including an `O(N^2)`
depth-`1` refutation of `benSassonTseitin n` in `ac0ModPFregeSystem 2 d`), and the complete
Paris–Wilkie propositional translation `V⁰[p] → AC⁰[p]`-Frege (`v0ModP_translates_to_ac0ModPFrege`).

All propositional formulas, Tseitin graph encodings, and bounded-depth Frege formalizations build
directly on our proof-complexity hierarchy, crediting `cslib-community/cslib-frontier`
(`Logics/Propositional/ParitySystem/Tseitin.lean`, `Logics/Propositional/Frege.lean`) and
`open-goat/pequalnp-proofs` (`Defs/ProofComplexityLin.lean`) for standard Frege and Tseitin parity
conventions.
-/

namespace PNP.ModularFregeTranslation

open PNP.ModularFregeCore
open PNP.ModularBoundedArith
open PNP.AC0FregeTseitinCore
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.PigeonholeTreeResolution

/-! ## Section 1: Algebraic `MOD_p` Combinators & Polynomial Equivalence Traces -/

/-- Append one `AC0ModPTraceState` (`st₂`) onto another (`st₁`) in a single linear shift,
shifting every prior reference inside `st₂.steps` by `st₁.steps.length`. -/
def AC0ModPTraceState.appendState {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    (st₁ st₂ : AC0ModPTraceState p n hp cnf d) :
    { out : AC0ModPTraceState p n hp cnf d × Nat //
      out.2 = st₁.steps.length ∧
      out.1.sumSize = st₁.sumSize + st₂.sumSize ∧
      (∀ i S, ac0ModPGet (ac0ModPRun hp [] st₁.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S) ∧
      (∀ j S, ac0ModPGet (ac0ModPRun hp [] st₂.steps) j = some S →
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) (out.2 + j) = some S) } :=
  let off := st₁.steps.length
  have hrun_len : (ac0ModPRun hp [] st₁.steps).length = off := by
    rw [ac0ModPRun_length, List.length_nil, Nat.zero_add]
  have hsh := ac0ModPRun_shift_append hp cnf (ac0ModPRun hp [] st₁.steps) [] st₂.steps st₂.valid
  let st' : AC0ModPTraceState p n hp cnf d :=
    { steps := st₁.steps ++ st₂.steps.map (AC0ModPFregeStep.shift off)
      valid := by
        apply ac0ModPStepsValid_append_list hp cnf [] st₁.steps _ st₁.valid
        rw [← hrun_len]
        simpa only [List.append_nil] using hsh.2
      depth_le := by
        rw [ac0ModPRun_append, ← hrun_len]
        have h1 : ac0ModPRun hp (ac0ModPRun hp [] st₁.steps)
            (st₂.steps.map (AC0ModPFregeStep.shift (ac0ModPRun hp [] st₁.steps).length)) =
            ac0ModPRun hp [] st₁.steps ++ ac0ModPRun hp [] st₂.steps := by
          simpa only [List.append_nil] using hsh.1
        rw [h1, foldl_max_append,
          foldl_max_eq_max_zero (fun T => T.depth) (ac0ModPRun hp [] st₂.steps)]
        exact Nat.max_le.mpr ⟨st₁.depth_le, st₂.depth_le⟩ }
  ⟨(st', off), rfl,
    by
      have htr : ac0ModPRun hp [] st'.steps =
          ac0ModPRun hp [] st₁.steps ++ ac0ModPRun hp [] st₂.steps := by
        dsimp only [st']
        rw [ac0ModPRun_append, ← hrun_len]
        simpa only [List.append_nil] using hsh.1
      dsimp only [AC0ModPTraceState.sumSize]
      rw [htr, List.foldl_append, foldl_sum_add_init (fun T => T.size) (ac0ModPRun hp [] st₂.steps)],
    fun i S hi => by
      have htr : ac0ModPRun hp [] st'.steps =
          ac0ModPRun hp [] st₁.steps ++ ac0ModPRun hp [] st₂.steps := by
        dsimp only [st']
        rw [ac0ModPRun_append, ← hrun_len]
        simpa only [List.append_nil] using hsh.1
      have hlen : i < (ac0ModPRun hp [] st₁.steps).length := by
        by_contra hge
        have hnone := List.getElem?_eq_none (Nat.le_of_not_lt hge)
        dsimp only [ac0ModPGet] at hi
        rw [hi] at hnone
        cases hnone
      dsimp only [ac0ModPGet]
      rw [htr, List.getElem?_append_left hlen]
      exact hi,
    fun j S hj => by
      have htr : ac0ModPRun hp [] st'.steps =
          ac0ModPRun hp [] st₁.steps ++ ac0ModPRun hp [] st₂.steps := by
        dsimp only [st']
        rw [ac0ModPRun_append, ← hrun_len]
        simpa only [List.append_nil] using hsh.1
      dsimp only [ac0ModPGet]
      rw [htr]
      rw [List.getElem?_append_right (by
        rw [hrun_len]
        omega)]
      rw [hrun_len, Nat.add_sub_cancel_left]
      exact hj⟩

private def buildFinListLoop {ι : Type} [DecidableEq ι]
    {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    (allKeys : List ι) {lhs rhs : ι → List (AC0ModPFormula p n)} (B : Nat)
    (st₀ : AC0ModPTraceState p n hp cnf d)
    (stepFn : ∀ (k : ι) (st : AC0ModPTraceState p n hp cnf d),
      (∀ i S, ac0ModPGet (ac0ModPRun hp [] st₀.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S) →
      { out : AC0ModPTraceState p n hp cnf d × Nat //
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 = some ⟨lhs k, rhs k⟩ ∧
        out.1.sumSize ≤ st.sumSize + B ∧
        ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
          ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S }) :
    ∀ (rem : List ι) (st : AC0ModPTraceState p n hp cnf d) (idxs : ι → Nat),
      (∀ k ∈ allKeys, k ∉ rem →
        ac0ModPGet (ac0ModPRun hp [] st.steps) (idxs k) = some ⟨lhs k, rhs k⟩) →
      (∀ i S, ac0ModPGet (ac0ModPRun hp [] st₀.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S) →
      { res : AC0ModPTraceState p n hp cnf d × (ι → Nat) //
        res.1.sumSize ≤ st.sumSize + rem.length * B ∧
        (∀ k ∈ allKeys,
          ac0ModPGet (ac0ModPRun hp [] res.1.steps) (res.2 k) = some ⟨lhs k, rhs k⟩) ∧
        ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
          ac0ModPGet (ac0ModPRun hp [] res.1.steps) i = some S }
  | [], st, idxs, hprev, _ =>
      ⟨(st, idxs), by simp, fun k hk => hprev k hk (fun h => by cases h), fun _ _ h => h⟩
  | k₀ :: rest, st, idxs, hprev, hmono =>
      let ⟨res₁, hget₀, hsz₁, hmono₁⟩ := stepFn k₀ st hmono
      let idxs₁ : ι → Nat := fun k => if k = k₀ then res₁.2 else idxs k
      have hprev₁ : ∀ k ∈ allKeys, k ∉ rest →
          ac0ModPGet (ac0ModPRun hp [] res₁.1.steps) (idxs₁ k) = some ⟨lhs k, rhs k⟩ := by
        intro k hk hnot_rest
        dsimp only [idxs₁]
        by_cases heq : k = k₀
        · subst heq
          simp only [↓reduceIte]
          exact hget₀
        · simp only [heq, ↓reduceIte]
          have hnot : k ∉ k₀ :: rest := by
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hm
            · exact heq rfl
            · exact hnot_rest hm
          exact hmono₁ _ _ (hprev k hk hnot)
      have hmono0₁ : ∀ i S, ac0ModPGet (ac0ModPRun hp [] st₀.steps) i = some S →
          ac0ModPGet (ac0ModPRun hp [] res₁.1.steps) i = some S :=
        fun i S hi => hmono₁ i S (hmono i S hi)
      let ⟨res₂, hsz₂, hget₂, hmono₂⟩ :=
        buildFinListLoop allKeys B st₀ stepFn rest res₁.1 idxs₁ hprev₁ hmono0₁
      ⟨res₂,
        by
          dsimp only [List.length_cons] at *
          have hmul : (rest.length + 1) * B = B + rest.length * B := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          omega,
        hget₂,
        fun i S hi => hmono₂ i S (hmono₁ i S hi)⟩

/-- Sequentially build an indexed family of derivations over `allKeys : List ι` inside one shared
`AC0ModPTraceState`. -/
def buildFinListTrace {ι : Type} [DecidableEq ι]
    {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat) (allKeys : List ι)
    {lhs rhs : ι → List (AC0ModPFormula p n)} (B : Nat)
    (st₀ : AC0ModPTraceState p n hp cnf d)
    (stepFn : ∀ (k : ι) (st : AC0ModPTraceState p n hp cnf d),
      (∀ i S, ac0ModPGet (ac0ModPRun hp [] st₀.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S) →
      { out : AC0ModPTraceState p n hp cnf d × Nat //
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 = some ⟨lhs k, rhs k⟩ ∧
        out.1.sumSize ≤ st.sumSize + B ∧
        ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
          ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S }) :
    { res : AC0ModPTraceState p n hp cnf d × (ι → Nat) //
      res.1.sumSize ≤ st₀.sumSize + allKeys.length * B ∧
      (∀ k ∈ allKeys, ac0ModPGet (ac0ModPRun hp [] res.1.steps) (res.2 k) = some ⟨lhs k, rhs k⟩) ∧
      ∀ i S, ac0ModPGet (ac0ModPRun hp [] st₀.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] res.1.steps) i = some S } :=
  let ⟨resF, hszF, hgetF, hmonoF⟩ :=
    buildFinListLoop allKeys B st₀ stepFn allKeys st₀ (fun _ => 0)
      (fun _ hmem hnot => False.elim (hnot hmem)) (fun _ _ h => h)
  ⟨resF, hszF, hgetF, hmonoF⟩

private theorem seq_depth_11 {p n d : Nat} {a b : AC0ModPFormula p n}
    (ha : a.depth ≤ d) (hb : b.depth ≤ d) :
    (AC0ModPSequent.mk [a] [b]).depth ≤ d :=
  seq_depth_le_of_all
    (fun _ hx => by
      rw [List.mem_singleton.mp hx]
      exact ha)
    (fun _ hy => by
      rw [List.mem_singleton.mp hy]
      exact hb)

private theorem seq_depth_21 {p n d : Nat} {a b c : AC0ModPFormula p n}
    (ha : a.depth ≤ d) (hb : b.depth ≤ d) (hc : c.depth ≤ d) :
    (AC0ModPSequent.mk [a, b] [c]).depth ≤ d :=
  seq_depth_le_of_all
    (fun _ hx => by
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact ha
      · rw [List.mem_singleton.mp hx1]
        exact hb)
    (fun _ hy => by
      rw [List.mem_singleton.mp hy]
      exact hc)

private theorem seq_depth_12 {p n d : Nat} {a b c : AC0ModPFormula p n}
    (ha : a.depth ≤ d) (hb : b.depth ≤ d) (hc : c.depth ≤ d) :
    (AC0ModPSequent.mk [a] [b, c]).depth ≤ d :=
  seq_depth_le_of_all
    (fun _ hx => by
      rw [List.mem_singleton.mp hx]
      exact ha)
    (fun _ hy => by
      rcases List.mem_cons.mp hy with rfl | hy1
      · exact hb
      · rw [List.mem_singleton.mp hy1]
        exact hc)

private theorem seq_depth_22 {p n d : Nat} {a b c e : AC0ModPFormula p n}
    (ha : a.depth ≤ d) (hb : b.depth ≤ d) (hc : c.depth ≤ d) (he : e.depth ≤ d) :
    (AC0ModPSequent.mk [a, b] [c, e]).depth ≤ d :=
  seq_depth_le_of_all
    (fun _ hx => by
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact ha
      · rw [List.mem_singleton.mp hx1]
        exact hb)
    (fun _ hy => by
      rcases List.mem_cons.mp hy with rfl | hy1
      · exact hc
      · rw [List.mem_singleton.mp hy1]
        exact he)

private theorem seq_depth_31 {p n d : Nat} {a b c e : AC0ModPFormula p n}
    (ha : a.depth ≤ d) (hb : b.depth ≤ d) (hc : c.depth ≤ d) (he : e.depth ≤ d) :
    (AC0ModPSequent.mk [a, b, c] [e]).depth ≤ d :=
  seq_depth_le_of_all
    (fun _ hx => by
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact ha
      · rcases List.mem_cons.mp hx1 with rfl | hx2
        · exact hb
        · rw [List.mem_singleton.mp hx2]
          exact hc)
    (fun _ hy => by
      rw [List.mem_singleton.mp hy]
      exact he)

private theorem seq_depth_13 {p n d : Nat} {a b c e : AC0ModPFormula p n}
    (ha : a.depth ≤ d) (hb : b.depth ≤ d) (hc : c.depth ≤ d) (he : e.depth ≤ d) :
    (AC0ModPSequent.mk [a] [b, c, e]).depth ≤ d :=
  seq_depth_le_of_all
    (fun _ hx => by
      rw [List.mem_singleton.mp hx]
      exact ha)
    (fun _ hy => by
      rcases List.mem_cons.mp hy with rfl | hy1
      · exact hb
      · rcases List.mem_cons.mp hy1 with rfl | hy2
        · exact hc
        · rw [List.mem_singleton.mp hy2]
          exact he)

private theorem seq_depth_23 {p n d : Nat} {a b c e f : AC0ModPFormula p n}
    (ha : a.depth ≤ d) (hb : b.depth ≤ d) (hc : c.depth ≤ d) (he : e.depth ≤ d)
    (hf : f.depth ≤ d) : (AC0ModPSequent.mk [a, b] [c, e, f]).depth ≤ d :=
  seq_depth_le_of_all
    (fun _ hx => by
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact ha
      · rw [List.mem_singleton.mp hx1]
        exact hb)
    (fun _ hy => by
      rcases List.mem_cons.mp hy with rfl | hy1
      · exact hc
      · rcases List.mem_cons.mp hy1 with rfl | hy2
        · exact he
        · rw [List.mem_singleton.mp hy2]
          exact hf)

/-- Compose two `ModPAllResiduesTrace` families across all `p` residues by shifting `T₂` ONCE
onto `T₁` and adding `p` `pushCutWithCtx` steps (`O(T₁ + T₂ + p · M)` additive size). -/
def ModPAllResiduesTrace.compose {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    {lhs rhs : Fin p → List (AC0ModPFormula p n)} {mid : Fin p → AC0ModPFormula p n}
    (T₁ : ModPAllResiduesTrace p n hp cnf d lhs (fun r => [mid r]))
    (T₂ : ModPAllResiduesTrace p n hp cnf d (fun r => [mid r]) rhs)
    (hd1 : ∀ r, (AC0ModPSequent.mk (lhs r) (mid r :: rhs r)).depth ≤ d)
    (hd2 : ∀ r, (AC0ModPSequent.mk (mid r :: lhs r) (rhs r)).depth ≤ d)
    (hd3 : ∀ r, (AC0ModPSequent.mk (lhs r) (rhs r)).depth ≤ d)
    (M : Nat) (hM : ∀ r, (mid r).size + (AC0ModPSequent.mk (lhs r) (rhs r)).size + 4 ≤ M) :
    { T : ModPAllResiduesTrace p n hp cnf d lhs rhs //
      T.toTraceState.sumSize ≤ T₁.toTraceState.sumSize + T₂.toTraceState.sumSize + 3 * p * M } :=
  let ⟨⟨st₁₂, off⟩, _, hsz₁₂, hm₁, hm₂⟩ :=
    AC0ModPTraceState.appendState T₁.toTraceState T₂.toTraceState
  let stepFn (r : Fin p) (st : AC0ModPTraceState p n hp cnf d)
      (hmono : ∀ i S, ac0ModPGet (ac0ModPRun hp [] st₁₂.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S) :
      { out : AC0ModPTraceState p n hp cnf d × Nat //
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 = some ⟨lhs r, rhs r⟩ ∧
        out.1.sumSize ≤ st.sumSize + 3 * M ∧
        ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
          ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } :=
    have h1 : ac0ModPGet (ac0ModPRun hp [] st.steps) (T₁.idxs r) = some ⟨lhs r, [mid r]⟩ :=
      hmono _ _ (hm₁ _ _ (T₁.get_eq r))
    have h2 : ac0ModPGet (ac0ModPRun hp [] st.steps) (off + T₂.idxs r) = some ⟨[mid r], rhs r⟩ :=
      hmono _ _ (hm₂ _ _ (T₂.get_eq r))
    let ⟨out, hout⟩ := st.pushCutWithCtx (T₁.idxs r) (off + T₂.idxs r)
      (lhs r) [mid r] [mid r] (rhs r) (mid r) (lhs r) (rhs r) h1 h2
      (fun _ hx => hx)
      (fun _ hy => by
        rw [List.mem_singleton.mp hy]
        exact List.mem_cons_self ..)
      (fun _ hx => by
        rw [List.mem_singleton.mp hx]
        exact List.mem_cons_self ..)
      (fun _ hy => hy)
      (hd1 r) (hd2 r) (hd3 r)
    ⟨out, hout.1, by
      have hMr := hM r
      have hs := hout.2.1
      omega,
      hout.2.2⟩
  let ⟨T, hsz, _⟩ := buildFinPTrace hp cnf d (3 * M) st₁₂ stepFn
  ⟨T, by
    have hmul : p * (3 * M) = 3 * p * M := by
      rw [← Nat.mul_assoc, Nat.mul_comm p 3]
    rw [hmul, hsz₁₂] at hsz
    exact hsz⟩

/-- Pull-element trace across all `p` residues: `pfx ++ a :: sfx ⇒ a :: pfx ++ sfx`. -/
def modPPullHeadAllTrace {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat)
    (a : AC0ModPFormula p n) :
    ∀ (pfx sfx : List (AC0ModPFormula p n)),
      1 + max a.depth (max (AC0ModPCircuit.depth.listMaxDepth pfx)
        (AC0ModPCircuit.depth.listMaxDepth sfx)) ≤ d →
      { T : ModPAllResiduesTrace p n hp cnf d
          (fun r => [.modPGate r (pfx ++ a :: sfx)])
          (fun r => [.modPGate r (a :: pfx ++ sfx)]) //
        T.toTraceState.sumSize ≤
          600 * p * (pfx.length + 1) * (a.size + AC0ModPCircuit.size.listSumSize pfx +
            AC0ModPCircuit.size.listSumSize sfx + 8) }
  | [], sfx, hd => by
      let B := a.size + AC0ModPCircuit.size.listSumSize sfx + 8
      let stepFn (r : Fin p) (st : AC0ModPTraceState p n hp cnf d)
          (_ : ∀ i S, ac0ModPGet (ac0ModPRun hp []
              (AC0ModPTraceState.empty hp cnf d).steps) i = some S →
            ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S) :
          { out : AC0ModPTraceState p n hp cnf d × Nat //
            ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 =
              some ⟨[.modPGate r ([] ++ a :: sfx)], [.modPGate r (a :: [] ++ sfx)]⟩ ∧
            out.1.sumSize ≤ st.sumSize + 600 * B ∧
            ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
              ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } :=
        let g := AC0ModPCircuit.modPGate r (a :: sfx)
        have hgd : g.depth ≤ d := by
          dsimp only [g, AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth] at hd ⊢
          omega
        let ⟨out, hout⟩ :=
          st.appendDeriv ((AC0ModPFregeDerivation.axDeriv hp cnf g).weakenDepth hgd)
        ⟨out, hout.1, by
          have hax := AC0ModPFregeDerivation.axDeriv_symbolSize hp cnf g
          have hw := AC0ModPFregeDerivation.weakenDepth_symbolSize
            (AC0ModPFregeDerivation.axDeriv hp cnf g) hgd
          have hgs : g.size ≤ B := by
            dsimp only [g, B, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]
            omega
          have hs := hout.2.1
          omega,
          hout.2.2⟩
      let ⟨T, hsz, _⟩ :=
        buildFinPTrace hp cnf d (600 * B) (AC0ModPTraceState.empty hp cnf d) stepFn
      exact ⟨T, by
        have he : (AC0ModPTraceState.empty hp cnf d).sumSize = 0 := rfl
        have hsum0 : AC0ModPCircuit.size.listSumSize ([] : List (AC0ModPFormula p n)) = 0 := rfl
        simp only [List.length_nil, Nat.zero_add, Nat.add_zero, Nat.mul_one, hsum0, he]
          at hsz ⊢
        have hmul : p * (600 * B) = 600 * p * B := by
          rw [← Nat.mul_assoc, Nat.mul_comm p 600]
        rw [← hmul]
        exact hsz⟩
  | b :: rest, sfx, hd => by
      have hd_sub : 1 + max a.depth (max (AC0ModPCircuit.depth.listMaxDepth rest)
          (AC0ModPCircuit.depth.listMaxDepth sfx)) ≤ d := by
        dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd
        omega
      let ⟨T_rest, hT_rest⟩ := modPPullHeadAllTrace hp cnf d a rest sfx hd_sub
      have hd_lift : 1 + max b.depth (max (AC0ModPCircuit.depth.listMaxDepth (rest ++ a :: sfx))
          (AC0ModPCircuit.depth.listMaxDepth (a :: rest ++ sfx))) ≤ d := by
        rw [listMaxDepth_append, listMaxDepth_append]
        dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd ⊢
        omega
      let ⟨T_lift, hT_lift⟩ := modPLiftTrace T_rest b hd_lift
      let B := a.size + AC0ModPCircuit.size.listSumSize (b :: rest) +
        AC0ModPCircuit.size.listSumSize sfx + 8
      have hd_sw : 1 + max (max b.depth a.depth)
          (AC0ModPCircuit.depth.listMaxDepth (rest ++ sfx)) ≤ d := by
        rw [listMaxDepth_append]
        dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd
        omega
      have hga_d : ∀ r : Fin p, (AC0ModPCircuit.modPGate r ((b :: rest) ++ a :: sfx)).depth ≤ d :=
        fun _ => by
          dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth]
          rw [listMaxDepth_append]
          dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd ⊢
          omega
      have hgm_d : ∀ r : Fin p, (AC0ModPCircuit.modPGate r (b :: a :: rest ++ sfx)).depth ≤ d :=
        fun _ => by
          dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth]
          rw [listMaxDepth_append]
          dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd ⊢
          omega
      have hgb_d : ∀ r : Fin p, (AC0ModPCircuit.modPGate r (a :: (b :: rest) ++ sfx)).depth ≤ d :=
        fun _ => by
          dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth]
          rw [listMaxDepth_append]
          dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd ⊢
          omega
      let stepFn (r : Fin p) (st : AC0ModPTraceState p n hp cnf d)
          (hmono : ∀ i S, ac0ModPGet (ac0ModPRun hp [] T_lift.toTraceState.steps) i = some S →
            ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S) :
          { out : AC0ModPTraceState p n hp cnf d × Nat //
            ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 =
              some ⟨[.modPGate r ((b :: rest) ++ a :: sfx)],
                    [.modPGate r (a :: (b :: rest) ++ sfx)]⟩ ∧
            out.1.sumSize ≤ st.sumSize + 330 * B ∧
            ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
              ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } := by
        let ⟨D_sw, hD_sw⟩ := modPSwapDeriv hp cnf r b a (rest ++ sfx)
        let s_sw := st.appendDeriv (D_sw.weakenDepth hd_sw)
        have hlift_get : ac0ModPGet (ac0ModPRun hp [] s_sw.1.1.steps) (T_lift.idxs r) =
            some ⟨[.modPGate r ((b :: rest) ++ a :: sfx)],
                  [.modPGate r (b :: a :: rest ++ sfx)]⟩ :=
          s_sw.2.2.2 _ _ (hmono _ _ (T_lift.get_eq r))
        let ga := AC0ModPCircuit.modPGate r ((b :: rest) ++ a :: sfx)
        let gm := AC0ModPCircuit.modPGate r (b :: a :: rest ++ sfx)
        let gb := AC0ModPCircuit.modPGate r (a :: (b :: rest) ++ sfx)
        let cFin := s_sw.1.1.pushCutWithCtx (T_lift.idxs r) s_sw.1.2 [ga] [gm] [gm] [gb] gm
          [ga] [gb] hlift_get s_sw.2.1
          (fun _ hx => hx)
          (fun _ hy => by
            rw [List.mem_singleton.mp hy]
            exact List.mem_cons_self ..)
          (fun _ hx => by
            rw [List.mem_singleton.mp hx]
            exact List.mem_cons_self ..)
          (fun _ hy => hy)
          (seq_depth_12 (hga_d r) (hgm_d r) (hgb_d r))
          (seq_depth_21 (hgm_d r) (hga_d r) (hgb_d r))
          (seq_depth_11 (hga_d r) (hgb_d r))
        have hsum_step : cFin.1.1.sumSize ≤ st.sumSize + 330 * B := by
          have hs_e := s_sw.2.2.1
          have hc_e := cFin.2.2.1
          have hw := AC0ModPFregeDerivation.weakenDepth_symbolSize D_sw hd_sw
          have hD_sw_B : D_sw.symbolSize ≤ 300 * B := by
            rw [listSumSize_append] at hD_sw
            dsimp only [B, AC0ModPCircuit.size.listSumSize]
            omega
          have hga_s : ga.size ≤ B := by
            dsimp only [ga, B, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]
            rw [listSumSize_append]
            dsimp only [AC0ModPCircuit.size.listSumSize]
            omega
          have hgm_s : gm.size ≤ B := by
            dsimp only [gm, B, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]
            rw [listSumSize_append]
            dsimp only [AC0ModPCircuit.size.listSumSize]
            omega
          have hgb_s : gb.size ≤ B := by
            dsimp only [gb, B, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]
            rw [listSumSize_append]
            dsimp only [AC0ModPCircuit.size.listSumSize]
            omega
          dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize] at hc_e
          omega
        exact ⟨cFin.1, cFin.2.1, hsum_step, fun i S hi => cFin.2.2.2 _ _ (s_sw.2.2.2 _ _ hi)⟩
      let ⟨T_fin, hT_fin, _⟩ := buildFinPTrace hp cnf d (330 * B) T_lift.toTraceState stepFn
      exact ⟨T_fin, by
        have hB1 : a.size + AC0ModPCircuit.size.listSumSize rest +
            AC0ModPCircuit.size.listSumSize sfx + 8 ≤ B := by
          dsimp only [B, AC0ModPCircuit.size.listSumSize]
          omega
        have hB2 : b.size + AC0ModPCircuit.size.listSumSize (rest ++ a :: sfx) +
            AC0ModPCircuit.size.listSumSize (a :: rest ++ sfx) + 8 ≤ 2 * B := by
          dsimp only [B, AC0ModPCircuit.size.listSumSize]
          rw [listSumSize_append, listSumSize_append]
          dsimp only [AC0ModPCircuit.size.listSumSize]
          omega
        have hm_lift : 120 * p * (b.size + AC0ModPCircuit.size.listSumSize (rest ++ a :: sfx) +
            AC0ModPCircuit.size.listSumSize (a :: rest ++ sfx) + 8) ≤ 240 * p * B := by
          have h1 := Nat.mul_le_mul_left (120 * p) hB2
          have h240 : 120 * 2 = 240 := rfl
          have h2 : 120 * p * (2 * B) = 240 * p * B := by
            calc 120 * p * (2 * B) = (120 * 2) * p * B := by ac_rfl
              _ = 240 * p * B := by rw [h240]
          omega
        have hm_rest := Nat.mul_le_mul_left (600 * p * (rest.length + 1)) hB1
        have hp_sw : p * (330 * B) = 330 * p * B := by
          rw [← Nat.mul_assoc, Nat.mul_comm p 330]
        have ha1 : 600 * p * (rest.length + 1) * B = 600 * (rest.length + 1) * (p * B) := by
          ac_rfl
        have ha2 : 240 * p * B = 240 * (p * B) := by ac_rfl
        have ha3 : 330 * p * B = 330 * (p * B) := by ac_rfl
        have ha4 : 600 * p * ((b :: rest).length + 1) * B =
            600 * (rest.length + 2) * (p * B) := by
          dsimp only [List.length_cons]
          ac_rfl
        have hcoeff : 600 * (rest.length + 1) + (240 + 330) ≤ 600 * (rest.length + 2) := by
          omega
        have h_mul := Nat.mul_le_mul_right (p * B) hcoeff
        rw [Nat.add_mul, Nat.add_mul, ← ha1, ← ha2, ← ha3, ← ha4] at h_mul
        change T_fin.toTraceState.sumSize ≤ 600 * p * ((b :: rest).length + 1) * B
        omega⟩

/-- Split `xs` at the first occurrence of `a` (`xs = pfx ++ a :: sfx`). -/
def splitAtElem {α : Type} [DecidableEq α] (a : α) :
    (xs : List α) → a ∈ xs → { ps : List α × List α // xs = ps.1 ++ a :: ps.2 }
  | x :: xs, hx =>
      if heq : x = a then
        ⟨([], xs), by
          subst heq
          rfl⟩
      else
        let hmem : a ∈ xs := by
          rcases List.mem_cons.mp hx with rfl | hrest
          · exact False.elim (heq rfl)
          · exact hrest
        let ⟨⟨p, s⟩, hps⟩ := splitAtElem a xs hmem
        ⟨(x :: p, s), by
          rw [hps]
          rfl⟩

/-- Permutations preserve `listSumSize`. -/
theorem listSumSize_perm {p n : Nat} {xs ys : List (AC0ModPFormula p n)}
    (h : List.Perm xs ys) :
    AC0ModPCircuit.size.listSumSize xs = AC0ModPCircuit.size.listSumSize ys := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
      dsimp only [AC0ModPCircuit.size.listSumSize]
      omega
  | swap x y zs =>
      dsimp only [AC0ModPCircuit.size.listSumSize]
      omega
  | trans _ _ ih₁ ih₂ => omega

/-- Permutations preserve `listMaxDepth`. -/
theorem listMaxDepth_perm {p n : Nat} {xs ys : List (AC0ModPFormula p n)}
    (h : List.Perm xs ys) :
    AC0ModPCircuit.depth.listMaxDepth xs = AC0ModPCircuit.depth.listMaxDepth ys := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
      dsimp only [AC0ModPCircuit.depth.listMaxDepth]
      omega
  | swap x y zs =>
      dsimp only [AC0ModPCircuit.depth.listMaxDepth]
      omega
  | trans _ _ ih₁ ih₂ => omega

/-- Polynomial permutation trace for `MOD_{p,r}` gates across all `p` residues simultaneously:
any `List.Perm xs ys` yields `T` deriving `[.modPGate r xs] ⇒ [.modPGate r ys]` in
`O(p · m^2 · listSumSize ys)` symbols. -/
def modPPermTrace {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat) :
    ∀ (xs ys : List (AC0ModPFormula p n)), List.Perm xs ys →
      1 + AC0ModPCircuit.depth.listMaxDepth ys ≤ d →
      { T : ModPAllResiduesTrace p n hp cnf d
          (fun r => [.modPGate r xs]) (fun r => [.modPGate r ys]) //
        T.toTraceState.sumSize ≤
          900 * p * (ys.length + 1) * (ys.length + 1) *
            (AC0ModPCircuit.size.listSumSize ys + 8) }
  | xs, [], hperm, hd => by
      have hnil : xs = [] := hperm.eq_nil
      subst hnil
      let B := AC0ModPCircuit.size.listSumSize ([] : List (AC0ModPFormula p n)) + 8
      let stepFn (r : Fin p) (st : AC0ModPTraceState p n hp cnf d)
          (_ : ∀ i S, ac0ModPGet (ac0ModPRun hp []
              (AC0ModPTraceState.empty hp cnf d).steps) i = some S →
            ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S) :
          { out : AC0ModPTraceState p n hp cnf d × Nat //
            ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 =
              some ⟨[.modPGate r []], [.modPGate r []]⟩ ∧
            out.1.sumSize ≤ st.sumSize + 900 * B ∧
            ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
              ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } :=
        let g := AC0ModPCircuit.modPGate r ([] : List (AC0ModPFormula p n))
        have hgd : g.depth ≤ d := by
          dsimp only [g, AC0ModPCircuit.depth] at hd ⊢
          exact hd
        let ⟨out, hout⟩ :=
          st.appendDeriv ((AC0ModPFregeDerivation.axDeriv hp cnf g).weakenDepth hgd)
        ⟨out, hout.1, by
          have hax := AC0ModPFregeDerivation.axDeriv_symbolSize hp cnf g
          have hw := AC0ModPFregeDerivation.weakenDepth_symbolSize
            (AC0ModPFregeDerivation.axDeriv hp cnf g) hgd
          have hgs : g.size ≤ B := by
            dsimp only [g, B, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]
            omega
          have hs := hout.2.1
          omega,
          hout.2.2⟩
      let ⟨T, hsz, _⟩ :=
        buildFinPTrace hp cnf d (900 * B) (AC0ModPTraceState.empty hp cnf d) stepFn
      exact ⟨T, by
        have he : (AC0ModPTraceState.empty hp cnf d).sumSize = 0 := rfl
        have hmul : p * (900 * B) = 900 * p * 1 * 1 * B := by
          rw [Nat.mul_one, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm p 900]
        change T.toTraceState.sumSize ≤
          900 * p * (([] : List (AC0ModPFormula p n)).length + 1) *
            (([] : List (AC0ModPFormula p n)).length + 1) * B
        rw [List.length_nil, Nat.zero_add, ← hmul]
        rw [he, Nat.zero_add] at hsz
        exact hsz⟩
  | xs, y :: ys', hperm, hd => by
      have hy_mem : y ∈ xs := hperm.symm.subset List.mem_cons_self
      let ⟨⟨pfx, sfx⟩, hxs⟩ := splitAtElem y xs hy_mem
      have hperm_sub : List.Perm (pfx ++ sfx) ys' := by
        have hp1 : List.Perm (y :: (pfx ++ sfx)) (pfx ++ y :: sfx) := List.perm_middle.symm
        have hp2 : List.Perm (y :: (pfx ++ sfx)) (y :: ys') := by
          rw [← hxs] at hp1
          exact hp1.trans hperm
        exact hp2.cons_inv
      have hdep_eq : AC0ModPCircuit.depth.listMaxDepth (pfx ++ sfx) =
          AC0ModPCircuit.depth.listMaxDepth ys' := listMaxDepth_perm hperm_sub
      have hsum_eq : AC0ModPCircuit.size.listSumSize (pfx ++ sfx) =
          AC0ModPCircuit.size.listSumSize ys' := listSumSize_perm hperm_sub
      have hlen_eq : (pfx ++ sfx).length = ys'.length := hperm_sub.length_eq
      have hd_pull : 1 + max y.depth (max (AC0ModPCircuit.depth.listMaxDepth pfx)
          (AC0ModPCircuit.depth.listMaxDepth sfx)) ≤ d := by
        have hmd := hdep_eq
        rw [listMaxDepth_append] at hmd
        dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd
        omega
      let ⟨T_pull, hT_pull⟩ := modPPullHeadAllTrace hp cnf d y pfx sfx hd_pull
      have hd_rec : 1 + AC0ModPCircuit.depth.listMaxDepth ys' ≤ d := by
        dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd
        omega
      let ⟨T_rec, hT_rec⟩ := modPPermTrace hp cnf d (pfx ++ sfx) ys' hperm_sub hd_rec
      have hd_lift : 1 + max y.depth (max (AC0ModPCircuit.depth.listMaxDepth (pfx ++ sfx))
          (AC0ModPCircuit.depth.listMaxDepth ys')) ≤ d := by
        dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd
        omega
      let ⟨T_lift, hT_lift⟩ := modPLiftTrace T_rec y hd_lift
      have hga_d : ∀ r : Fin p, (AC0ModPCircuit.modPGate r (pfx ++ y :: sfx)).depth ≤ d :=
        fun _ => by
          dsimp only [AC0ModPCircuit.depth]
          rw [listMaxDepth_append]
          dsimp only [AC0ModPCircuit.depth.listMaxDepth]
          have hmd := hdep_eq
          rw [listMaxDepth_append] at hmd
          dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd
          omega
      have hgm_d : ∀ r : Fin p, (AC0ModPCircuit.modPGate r (y :: (pfx ++ sfx))).depth ≤ d :=
        fun _ => by
          dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth] at hd ⊢
          omega
      have hgb_d : ∀ r : Fin p, (AC0ModPCircuit.modPGate r (y :: ys')).depth ≤ d := fun _ => by
        dsimp only [AC0ModPCircuit.depth]
        exact hd
      let B := AC0ModPCircuit.size.listSumSize (y :: ys') + 8
      let ⟨T_cmp, hT_cmp⟩ := ModPAllResiduesTrace.compose T_pull T_lift
        (fun r => seq_depth_12 (hga_d r) (hgm_d r) (hgb_d r))
        (fun r => seq_depth_21 (hgm_d r) (hga_d r) (hgb_d r))
        (fun r => seq_depth_11 (hga_d r) (hgb_d r))
        (4 * B) (fun r => by
          have h1 : (AC0ModPCircuit.modPGate r (y :: pfx ++ sfx)).size ≤ B := by
            dsimp only [B, AC0ModPCircuit.size]
            rw [listSumSize_append]
            dsimp only [AC0ModPCircuit.size.listSumSize]
            rw [listSumSize_append] at hsum_eq
            omega
          have h2 : (AC0ModPCircuit.modPGate r (pfx ++ y :: sfx)).size ≤ B := by
            dsimp only [B, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]
            rw [listSumSize_append]
            dsimp only [AC0ModPCircuit.size.listSumSize]
            rw [listSumSize_append] at hsum_eq
            omega
          have h3 : (AC0ModPCircuit.modPGate r (y :: ys')).size ≤ B := by
            dsimp only [B, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]
            omega
          dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
          omega)
      let T_out : ModPAllResiduesTrace p n hp cnf d
          (fun r => [.modPGate r xs]) (fun r => [.modPGate r (y :: ys')]) :=
        { steps := T_cmp.steps
          idxs := T_cmp.idxs
          valid := T_cmp.valid
          depth_le := T_cmp.depth_le
          get_eq := fun r => by
            rw [hxs]
            exact T_cmp.get_eq r }
      exact ⟨T_out, by
        have hlen_pfx : pfx.length ≤ ys'.length := by
          rw [List.length_append] at hlen_eq
          omega
        have hB_pull : y.size + AC0ModPCircuit.size.listSumSize pfx +
            AC0ModPCircuit.size.listSumSize sfx + 8 ≤ B := by
          dsimp only [B, AC0ModPCircuit.size.listSumSize]
          rw [listSumSize_append] at hsum_eq
          omega
        have hB_rec : AC0ModPCircuit.size.listSumSize ys' + 8 ≤ B := by
          dsimp only [B, AC0ModPCircuit.size.listSumSize]
          omega
        have hB_lift : y.size + AC0ModPCircuit.size.listSumSize (pfx ++ sfx) +
            AC0ModPCircuit.size.listSumSize ys' + 8 ≤ 2 * B := by
          dsimp only [B, AC0ModPCircuit.size.listSumSize]
          omega
        have hp_pull : 600 * p * (pfx.length + 1) * (y.size + AC0ModPCircuit.size.listSumSize pfx +
            AC0ModPCircuit.size.listSumSize sfx + 8) ≤ 600 * p * (ys'.length + 1) * B := by
          have h1 := Nat.mul_le_mul_left (600 * p * (pfx.length + 1)) hB_pull
          have h2 : 600 * p * (pfx.length + 1) * B ≤ 600 * p * (ys'.length + 1) * B :=
            Nat.mul_le_mul_right B (Nat.mul_le_mul_left (600 * p) (by omega))
          exact Nat.le_trans h1 h2
        have hp_lift : 120 * p * (y.size + AC0ModPCircuit.size.listSumSize (pfx ++ sfx) +
            AC0ModPCircuit.size.listSumSize ys' + 8) ≤ 240 * p * B := by
          have h1 := Nat.mul_le_mul_left (120 * p) hB_lift
          have h240 : 120 * 2 = 240 := rfl
          have h2 : 120 * p * (2 * B) = 240 * p * B := by
            calc 120 * p * (2 * B) = (120 * 2) * p * B := by ac_rfl
              _ = 240 * p * B := by rw [h240]
          omega
        have hp_rec : 900 * p * (ys'.length + 1) * (ys'.length + 1) *
            (AC0ModPCircuit.size.listSumSize ys' + 8) ≤
            900 * p * (ys'.length + 1) * (ys'.length + 1) * B :=
          Nat.mul_le_mul_left _ hB_rec
        have h12 : 3 * p * (4 * B) = 12 * p * B := by
          have h34 : 3 * 4 = 12 := rfl
          calc 3 * p * (4 * B) = (3 * 4) * p * B := by ac_rfl
            _ = 12 * p * B := by rw [h34]
        have hsum_all : T_out.toTraceState.sumSize ≤
            (900 * (ys'.length + 1) * (ys'.length + 1) + 600 * (ys'.length + 1) + 252) *
              (p * B) := by
          have h_tr : T_out.toTraceState.sumSize = T_cmp.toTraceState.sumSize := rfl
          have hcomb : T_cmp.toTraceState.sumSize ≤
              900 * p * (ys'.length + 1) * (ys'.length + 1) * B +
                600 * p * (ys'.length + 1) * B + 240 * p * B + 12 * p * B := by
            omega
          have ha1 : 900 * p * (ys'.length + 1) * (ys'.length + 1) * B =
              900 * (ys'.length + 1) * (ys'.length + 1) * (p * B) := by ac_rfl
          have ha2 : 600 * p * (ys'.length + 1) * B = 600 * (ys'.length + 1) * (p * B) := by
            ac_rfl
          have ha3 : 240 * p * B = 240 * (p * B) := by ac_rfl
          have ha4 : 12 * p * B = 12 * (p * B) := by ac_rfl
          rw [h_tr]
          rw [ha1, ha2, ha3, ha4] at hcomb
          rw [Nat.add_mul, Nat.add_mul]
          omega
        have hcoeff : 900 * (ys'.length + 1) * (ys'.length + 1) + 600 * (ys'.length + 1) + 252 ≤
            900 * ((ys'.length + 1) + 1) * ((ys'.length + 1) + 1) := by
          have hexp1 : ∀ m : Nat, 900 * (m + 1) * (m + 1) = 900 * (m * m) + 1800 * m + 900 := by
            intro m
            have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
              simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
              omega
            rw [Nat.mul_assoc, hsq, Nat.mul_add, Nat.mul_add, Nat.mul_one]
            have hm : 900 * (2 * m) = 1800 * m := by ac_rfl
            rw [hm]
          have hexp2 : ∀ m : Nat, 900 * (m + 2) * (m + 2) = 900 * (m * m) + 3600 * m + 3600 := by
            intro m
            have hsq : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
              simp only [Nat.mul_add, Nat.add_mul]
              omega
            rw [Nat.mul_assoc, hsq, Nat.mul_add, Nat.mul_add]
            have hm : 900 * (4 * m) = 3600 * m := by ac_rfl
            rw [hm]
          rw [hexp1 ys'.length, show (ys'.length + 1) + 1 = ys'.length + 2 from rfl,
            hexp2 ys'.length]
          omega
        have hfin := Nat.mul_le_mul_right (p * B) hcoeff
        have htarget : 900 * ((ys'.length + 1) + 1) * ((ys'.length + 1) + 1) * (p * B) =
            900 * p * ((y :: ys').length + 1) * ((y :: ys').length + 1) * B := by
          dsimp only [List.length_cons]
          ac_rfl
        rw [htarget] at hfin
        exact Nat.le_trans hsum_all hfin⟩

/-- Extract a single derivation `[.modPGate r xs] ⇒ [.modPGate r ys]` from `modPPermTrace`. -/
def modPPermDeriv {p n : Nat} (hp : 0 < p) (cnf : CNF n) (r : Fin p)
    {xs ys : List (AC0ModPFormula p n)} (hperm : List.Perm xs ys) :
    { D : AC0ModPFregeDerivation p hp cnf (1 + AC0ModPCircuit.depth.listMaxDepth ys)
        ⟨[.modPGate r xs], [.modPGate r ys]⟩ //
      D.symbolSize ≤
        900 * p * (ys.length + 1) * (ys.length + 1) *
          (AC0ModPCircuit.size.listSumSize ys + 8) +
        (AC0ModPCircuit.size.listSumSize ys * 2 + 12) } := by
  let ⟨T, hT⟩ := modPPermTrace hp cnf (1 + AC0ModPCircuit.depth.listMaxDepth ys) xs ys hperm
    (Nat.le_refl _)
  have hd_seq : (AC0ModPSequent.mk [.modPGate r xs] [.modPGate r ys]).depth ≤
      1 + AC0ModPCircuit.depth.listMaxDepth ys := by
    have hm := listMaxDepth_perm hperm
    dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]
    omega
  let ⟨D, hD⟩ := T.toTraceState.toDerivation (T.idxs r) (T.get_eq r) hd_seq
  exact ⟨D, by
    have hsum := listSumSize_perm hperm
    have hts : T.toTraceState.sumSize = T.toTraceState.sumSize := rfl
    dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size] at hD
    omega⟩

/-- Indexed trace state deriving `[.modPGate r₁ xs, .modPGate r₂ ys] ⇒ [.modPGate (r₁ + r₂) (xs ++ ys)]`
simultaneously for all `(r₁, r₂) : Fin p × Fin p`. -/
structure ModPPairTrace (p n : Nat) (hp : 0 < p) (cnf : CNF n) (d : Nat)
    (xs ys : List (AC0ModPFormula p n)) where
  steps : List (AC0ModPFregeStep p n)
  idxs : Fin p × Fin p → Nat
  valid : ac0ModPStepsValid hp cnf [] steps = true
  depth_le : (ac0ModPRun hp [] steps).foldl (fun m S => max m S.depth) 0 ≤ d
  get_eq : ∀ rp : Fin p × Fin p,
    ac0ModPGet (ac0ModPRun hp [] steps) (idxs rp) =
      some ⟨[.modPGate rp.1 xs, .modPGate rp.2 ys],
            [.modPGate (rp.1 + rp.2) (xs ++ ys)]⟩

/-- View a `ModPPairTrace` as an `AC0ModPTraceState`. -/
def ModPPairTrace.toTraceState {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    {xs ys : List (AC0ModPFormula p n)} (T : ModPPairTrace p n hp cnf d xs ys) :
    AC0ModPTraceState p n hp cnf d where
  steps := T.steps
  valid := T.valid
  depth_le := T.depth_le

private theorem push3_sum_le {s₀ s₁ a b c B : Nat} (h8 : 8 ≤ B)
    (heq : s₁ = s₀ + (a + b + c + 1)) (ha : a ≤ B) (hb : b ≤ B) (hc : c ≤ B) :
    s₁ ≤ s₀ + 4 * B := by
  omega

private theorem cut5_sum_le {s₀ s₁ a b c d e B : Nat} (h8 : 8 ≤ B)
    (hle : s₁ ≤ s₀ + 3 * (a + (b + c + d + e + 1) + 4))
    (ha : a ≤ B) (hb : b ≤ B) (hc : c ≤ B) (hd : d ≤ B) (he : e ≤ B) :
    s₁ ≤ s₀ + 17 * B := by
  omega

private theorem chain9_101_le_160 {s₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ B : Nat}
    (h1 : s₁ ≤ s₀ + 4 * B) (h2 : s₂ ≤ s₁ + 17 * B) (h3 : s₃ ≤ s₂ + 4 * B)
    (h4 : s₄ ≤ s₃ + 17 * B) (h5 : s₅ ≤ s₄ + 4 * B) (h6 : s₆ ≤ s₅ + 17 * B)
    (h7 : s₇ ≤ s₆ + 4 * B) (h8 : s₈ ≤ s₇ + 17 * B) (h9 : s₉ ≤ s₈ + 17 * B) :
    s₉ ≤ s₀ + 160 * B := by
  omega

private theorem cut_bound_4B_le_17B {s₀ s₁ pSz lSz rSz B : Nat} (h8 : 8 ≤ B)
    (hle : s₁ ≤ s₀ + 3 * (pSz + (lSz + rSz + 1) + 4))
    (hp : pSz ≤ B) (hsum : lSz + rSz ≤ 4 * B) :
    s₁ ≤ s₀ + 17 * B := by
  omega

/-- Chain two trace pushes and two trace cuts into a `42 * B` trace-size growth bound. -/
theorem merge_chain_42 {s₀ s₁ s₂ s₃ s₄ B : Nat}
    (h1 : s₁ ≤ s₀ + 4 * B) (h2 : s₂ ≤ s₁ + 17 * B)
    (h3 : s₃ ≤ s₂ + 4 * B) (h4 : s₄ ≤ s₃ + 17 * B) :
    s₄ ≤ s₀ + 42 * B := by
  omega

/-- Chain two `42 * B` merge sub-chains and a final cut into a `160 * B` trace-size growth bound. -/
theorem merge_chain_160 {s₀ s₁ s₂ s₃ B : Nat}
    (h1 : s₁ ≤ s₀ + 42 * B) (h2 : s₂ ≤ s₁ + 42 * B) (h3 : s₃ ≤ s₂ + 17 * B) :
    s₃ ≤ s₀ + 160 * B := by
  omega

/-- Push a valid proof step onto a trace state and account its sequent size under `4 * B`. -/
def tracePushBound {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    (st : AC0ModPTraceState p n hp cnf d) (step : AC0ModPFregeStep p n)
    (hval : step.isValid hp cnf (ac0ModPRun hp [] st.steps) = true)
    (B : Nat)
    (hd : (step.sequent hp).depth ≤ d)
    (hsz : (step.sequent hp).size ≤ 4 * B) :
    { out : AC0ModPTraceState p n hp cnf d × Nat //
      ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 = some (step.sequent hp) ∧
      out.1.sumSize ≤ st.sumSize + 4 * B ∧
      ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } :=
  let s := st.push step hval hd
  ⟨s.1, s.2.2.1,
    Nat.le_trans (Nat.le_of_eq s.2.2.2.1) (Nat.add_le_add_left hsz st.sumSize),
    s.2.2.2.2⟩

/-- Cut two derived trace lines on pivot `φ` and bound the resulting trace growth by `17 * B`. -/
def traceCutBound {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    (st : AC0ModPTraceState p n hp cnf d) (i₁ i₂ : Nat)
    (l₁ r₁ l₂ r₂ : List (AC0ModPFormula p n))
    (φ : AC0ModPFormula p n) (resL resR : List (AC0ModPFormula p n))
    (h₁ : ac0ModPGet (ac0ModPRun hp [] st.steps) i₁ = some ⟨l₁, r₁⟩)
    (h₂ : ac0ModPGet (ac0ModPRun hp [] st.steps) i₂ = some ⟨l₂, r₂⟩)
    (hSubL₁ : ∀ x ∈ l₁, x ∈ resL) (hSubR₁ : ∀ y ∈ r₁, y ∈ φ :: resR)
    (hSubL₂ : ∀ x ∈ l₂, x ∈ φ :: resL) (hSubR₂ : ∀ y ∈ r₂, y ∈ resR)
    (hd₁ : (AC0ModPSequent.mk resL (φ :: resR)).depth ≤ d)
    (hd₂ : (AC0ModPSequent.mk (φ :: resL) resR).depth ≤ d)
    (hdRes : (AC0ModPSequent.mk resL resR).depth ≤ d)
    (B : Nat) (h8 : 8 ≤ B)
    (hpiv : φ.size ≤ B)
    (hres : AC0ModPCircuit.size.listSumSize resL + AC0ModPCircuit.size.listSumSize resR ≤ 4 * B) :
    { out : AC0ModPTraceState p n hp cnf d × Nat //
      ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 = some ⟨resL, resR⟩ ∧
      out.1.sumSize ≤ st.sumSize + 17 * B ∧
      ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } :=
  let c := st.pushCutWithCtx i₁ i₂ l₁ r₁ l₂ r₂ φ resL resR h₁ h₂
    hSubL₁ hSubR₁ hSubL₂ hSubR₂ hd₁ hd₂ hdRes
  ⟨c.1, c.2.1,
    cut_bound_4B_le_17B h8 (by
      have hs := c.2.2.1
      dsimp only [AC0ModPSequent.size] at hs
      exact hs) hpiv hres,
    c.2.2.2⟩

private def modPAppendMergeTrueBranch {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    (st : AC0ModPTraceState p n hp cnf d) (r₁ r₂ : Fin p)
    (x : AC0ModPFormula p n) (xs' ys : List (AC0ModPFormula p n))
    (idx1 : Nat)
    (h1 : ac0ModPGet (ac0ModPRun hp [] st.steps) idx1 =
      some ⟨[.modPGate (prevMod hp r₁) xs', .modPGate r₂ ys],
            [.modPGate (prevMod hp r₁ + r₂) (xs' ++ ys)]⟩)
    (B : Nat) (h8 : 8 ≤ B)
    (hbx : x.size ≤ B)
    (hbgx : (AC0ModPCircuit.modPGate r₁ (x :: xs')).size ≤ B)
    (hbg1x : (AC0ModPCircuit.modPGate (prevMod hp r₁) xs').size ≤ B)
    (hbgy : (AC0ModPCircuit.modPGate r₂ ys).size ≤ B)
    (hbgm1 : (AC0ModPCircuit.modPGate (prevMod hp r₁ + r₂) (xs' ++ ys)).size ≤ B)
    (hbgtot : (AC0ModPCircuit.modPGate (r₁ + r₂) (x :: (xs' ++ ys))).size ≤ B)
    (hx_d : x.depth ≤ d)
    (hxs_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' xs').depth ≤ d)
    (hxxs_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' (x :: xs')).depth ≤ d)
    (hys_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' ys).depth ≤ d)
    (hxys_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' (xs' ++ ys)).depth ≤ d)
    (hxxys_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' ((x :: xs') ++ ys)).depth ≤ d) :
    { out : AC0ModPTraceState p n hp cnf d × Nat //
      ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 =
        some ⟨[x, AC0ModPCircuit.modPGate r₁ (x :: xs'), AC0ModPCircuit.modPGate r₂ ys],
              [AC0ModPCircuit.modPGate (r₁ + r₂) (x :: (xs' ++ ys))]⟩ ∧
      out.1.sumSize ≤ st.sumSize + 42 * B ∧
      ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } :=
  let p1 := prevMod hp r₁
  let rs := r₁ + r₂
  let ps := prevMod hp rs
  let hps_eq : ps = p1 + r₂ := prevMod_add_left hp r₁ r₂
  let gx := AC0ModPCircuit.modPGate r₁ (x :: xs')
  let g1x := AC0ModPCircuit.modPGate p1 xs'
  let gy := AC0ModPCircuit.modPGate r₂ ys
  let gm1 := AC0ModPCircuit.modPGate (p1 + r₂) (xs' ++ ys)
  let gtot := AC0ModPCircuit.modPGate rs (x :: (xs' ++ ys))
  let ⟨⟨st1, idx_s1⟩, hs1_get, hs1_sz, hs1_mono⟩ :=
    tracePushBound st (.modPStepTrueOut r₁ x xs') rfl B
      (by
        dsimp only [AC0ModPFregeStep.sequent]
        exact seq_depth_21 hx_d (hxxs_d r₁) (hxs_d p1))
      (by
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize, gx, g1x]
        omega)
  let ⟨⟨st2, idx_c1⟩, hc1_get, hc1_sz, hc1_mono⟩ :=
    traceCutBound st1 idx_s1 idx1
      [x, gx] [g1x] [g1x, gy] [gm1] g1x [x, gx, gy] [gm1]
      hs1_get (hs1_mono _ _ h1)
      (fun _ hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact List.mem_cons_self ..
        · rw [List.mem_singleton.mp hx1]
          exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (fun _ hy => by
        rw [List.mem_singleton.mp hy]
        exact List.mem_cons_self ..)
      (fun _ hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact List.mem_cons_self ..
        · rw [List.mem_singleton.mp hx1]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      (fun _ hy => hy)
      (seq_depth_le_of_all
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz1
          · exact hx_d
          · rcases List.mem_cons.mp hz1 with rfl | hz2
            · exact hxxs_d r₁
            · rw [List.mem_singleton.mp hz2]
              exact hys_d r₂)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz1
          · exact hxs_d p1
          · rw [List.mem_singleton.mp hz1]
            exact hxys_d (p1 + r₂)))
      (seq_depth_le_of_all
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz1
          · exact hxs_d p1
          · rcases List.mem_cons.mp hz1 with rfl | hz2
            · exact hx_d
            · rcases List.mem_cons.mp hz2 with rfl | hz3
              · exact hxxs_d r₁
              · rw [List.mem_singleton.mp hz3]
                exact hys_d r₂)
        (fun z hz => by
          rw [List.mem_singleton.mp hz]
          exact hxys_d (p1 + r₂)))
      (seq_depth_31 hx_d (hxxs_d r₁) (hys_d r₂) (hxys_d (p1 + r₂)))
      B h8 hbg1x (by
        dsimp only [AC0ModPCircuit.size.listSumSize, gx, gy, gm1, p1]
        omega)
  let ⟨⟨st3, idx_s2⟩, hs2_get, hs2_sz, hs2_mono⟩ :=
    tracePushBound st2 (.modPStepTrueIn rs x (xs' ++ ys)) rfl B
      (by
        dsimp only [AC0ModPFregeStep.sequent]
        exact seq_depth_21 hx_d (hxys_d ps) (hxxys_d rs))
      (by
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize, gtot, rs]
        have hgm1_e : (AC0ModPCircuit.modPGate (prevMod hp (r₁ + r₂)) (xs' ++ ys)).size = gm1.size := by
          dsimp only [gm1]
          rw [show prevMod hp (r₁ + r₂) = p1 + r₂ from hps_eq]
        rw [hgm1_e]
        dsimp only [gm1, p1]
        omega)
  let hs2_eq : ac0ModPGet (ac0ModPRun hp [] st3.steps) idx_s2 = some ⟨[x, gm1], [gtot]⟩ :=
    Eq.trans hs2_get (congrArg some (by
      dsimp only [AC0ModPFregeStep.sequent, gm1, gtot]
      rw [show prevMod hp rs = p1 + r₂ from hps_eq]))
  let ⟨⟨st4, idx_cT⟩, hcT_get, hcT_sz, hcT_mono⟩ :=
    traceCutBound st3 idx_c1 idx_s2
      [x, gx, gy] [gm1] [x, gm1] [gtot] gm1 [x, gx, gy] [gtot]
      (hs2_mono _ _ hc1_get) hs2_eq
      (fun _ hx => hx)
      (fun _ hy => by
        rw [List.mem_singleton.mp hy]
        exact List.mem_cons_self ..)
      (fun _ hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · rw [List.mem_singleton.mp hx1]
          exact List.mem_cons_self ..)
      (fun _ hy => hy)
      (seq_depth_le_of_all
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz1
          · exact hx_d
          · rcases List.mem_cons.mp hz1 with rfl | hz2
            · exact hxxs_d r₁
            · rw [List.mem_singleton.mp hz2]
              exact hys_d r₂)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz1
          · exact hxys_d (p1 + r₂)
          · rw [List.mem_singleton.mp hz1]
            exact hxxys_d rs))
      (seq_depth_le_of_all
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz1
          · exact hxys_d (p1 + r₂)
          · rcases List.mem_cons.mp hz1 with rfl | hz2
            · exact hx_d
            · rcases List.mem_cons.mp hz2 with rfl | hz3
              · exact hxxs_d r₁
              · rw [List.mem_singleton.mp hz3]
                exact hys_d r₂)
        (fun z hz => by
          rw [List.mem_singleton.mp hz]
          exact hxxys_d rs))
      (seq_depth_31 hx_d (hxxs_d r₁) (hys_d r₂) (hxxys_d rs))
      B h8 hbgm1 (by
        dsimp only [AC0ModPCircuit.size.listSumSize, gx, gy, gtot, rs]
        omega)
  ⟨(st4, idx_cT), hcT_get, merge_chain_42 hs1_sz hc1_sz hs2_sz hcT_sz,
    fun i S hi => hcT_mono _ _ (hs2_mono _ _ (hc1_mono _ _ (hs1_mono _ _ hi)))⟩

private def modPAppendMergeFalseBranch {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    (st : AC0ModPTraceState p n hp cnf d) (r₁ r₂ : Fin p)
    (x : AC0ModPFormula p n) (xs' ys : List (AC0ModPFormula p n))
    (idx0 : Nat)
    (h0 : ac0ModPGet (ac0ModPRun hp [] st.steps) idx0 =
      some ⟨[.modPGate r₁ xs', .modPGate r₂ ys],
            [.modPGate (r₁ + r₂) (xs' ++ ys)]⟩)
    (B : Nat) (h8 : 8 ≤ B)
    (hbx : x.size ≤ B)
    (hbgx : (AC0ModPCircuit.modPGate r₁ (x :: xs')).size ≤ B)
    (hbgx0 : (AC0ModPCircuit.modPGate r₁ xs').size ≤ B)
    (hbgy : (AC0ModPCircuit.modPGate r₂ ys).size ≤ B)
    (hbgm0 : (AC0ModPCircuit.modPGate (r₁ + r₂) (xs' ++ ys)).size ≤ B)
    (hbgtot : (AC0ModPCircuit.modPGate (r₁ + r₂) (x :: (xs' ++ ys))).size ≤ B)
    (hx_d : x.depth ≤ d)
    (hxs_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' xs').depth ≤ d)
    (hxxs_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' (x :: xs')).depth ≤ d)
    (hys_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' ys).depth ≤ d)
    (hxys_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' (xs' ++ ys)).depth ≤ d)
    (hxxys_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' ((x :: xs') ++ ys)).depth ≤ d) :
    { out : AC0ModPTraceState p n hp cnf d × Nat //
      ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 =
        some ⟨[AC0ModPCircuit.modPGate r₁ (x :: xs'), AC0ModPCircuit.modPGate r₂ ys],
              [x, AC0ModPCircuit.modPGate (r₁ + r₂) (x :: (xs' ++ ys))]⟩ ∧
      out.1.sumSize ≤ st.sumSize + 42 * B ∧
      ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } :=
  let rs := r₁ + r₂
  let gx := AC0ModPCircuit.modPGate r₁ (x :: xs')
  let gx0 := AC0ModPCircuit.modPGate r₁ xs'
  let gy := AC0ModPCircuit.modPGate r₂ ys
  let gm0 := AC0ModPCircuit.modPGate rs (xs' ++ ys)
  let gtot := AC0ModPCircuit.modPGate rs (x :: (xs' ++ ys))
  let ⟨⟨st1, idx_s3⟩, hs3_get, hs3_sz, hs3_mono⟩ :=
    tracePushBound st (.modPStepFalseOut r₁ x xs') rfl B
      (by
        dsimp only [AC0ModPFregeStep.sequent]
        exact seq_depth_12 (hxxs_d r₁) hx_d (hxs_d r₁))
      (by
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize, gx, gx0]
        omega)
  let ⟨⟨st2, idx_c2⟩, hc2_get, hc2_sz, hc2_mono⟩ :=
    traceCutBound st1 idx_s3 idx0
      [gx] [x, gx0] [gx0, gy] [gm0] gx0 [gx, gy] [x, gm0]
      hs3_get (hs3_mono _ _ h0)
      (fun _ hx => by
        rw [List.mem_singleton.mp hx]
        exact List.mem_cons_self ..)
      (fun _ hy => by
        rcases List.mem_cons.mp hy with rfl | hy1
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · rw [List.mem_singleton.mp hy1]
          exact List.mem_cons_self ..)
      (fun _ hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact List.mem_cons_self ..
        · rw [List.mem_singleton.mp hx1]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (fun _ hy => by
        rw [List.mem_singleton.mp hy]
        exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (seq_depth_23 (hxxs_d r₁) (hys_d r₂) (hxs_d r₁) hx_d (hxys_d rs))
      (seq_depth_le_of_all
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz1
          · exact hxs_d r₁
          · rcases List.mem_cons.mp hz1 with rfl | hz2
            · exact hxxs_d r₁
            · rw [List.mem_singleton.mp hz2]
              exact hys_d r₂)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz1
          · exact hx_d
          · rw [List.mem_singleton.mp hz1]
            exact hxys_d rs))
      (seq_depth_22 (hxxs_d r₁) (hys_d r₂) hx_d (hxys_d rs))
      B h8 hbgx0 (by
        dsimp only [AC0ModPCircuit.size.listSumSize, gx, gy, gm0, rs]
        omega)
  let ⟨⟨st3, idx_s4⟩, hs4_get, hs4_sz, hs4_mono⟩ :=
    tracePushBound st2 (.modPStepFalseIn rs x (xs' ++ ys)) rfl B
      (by
        dsimp only [AC0ModPFregeStep.sequent]
        exact seq_depth_12 (hxys_d rs) hx_d (hxxys_d rs))
      (by
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize, gm0, gtot, rs]
        omega)
  let ⟨⟨st4, idx_cF⟩, hcF_get, hcF_sz, hcF_mono⟩ :=
    traceCutBound st3 idx_c2 idx_s4
      [gx, gy] [x, gm0] [gm0] [x, gtot] gm0 [gx, gy] [x, gtot]
      (hs4_mono _ _ hc2_get) hs4_get
      (fun _ hx => hx)
      (fun _ hy => by
        rcases List.mem_cons.mp hy with rfl | hy1
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · rw [List.mem_singleton.mp hy1]
          exact List.mem_cons_self ..)
      (fun _ hx => by
        rw [List.mem_singleton.mp hx]
        exact List.mem_cons_self ..)
      (fun _ hy => hy)
      (seq_depth_23 (hxxs_d r₁) (hys_d r₂) (hxys_d rs) hx_d (hxxys_d rs))
      (seq_depth_le_of_all
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz1
          · exact hxys_d rs
          · rcases List.mem_cons.mp hz1 with rfl | hz2
            · exact hxxs_d r₁
            · rw [List.mem_singleton.mp hz2]
              exact hys_d r₂)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz1
          · exact hx_d
          · rw [List.mem_singleton.mp hz1]
            exact hxxys_d rs))
      (seq_depth_22 (hxxs_d r₁) (hys_d r₂) hx_d (hxxys_d rs))
      B h8 hbgm0 (by
        dsimp only [AC0ModPCircuit.size.listSumSize, gx, gy, gtot, rs]
        omega)
  ⟨(st4, idx_cF), hcF_get, merge_chain_42 hs3_sz hc2_sz hs4_sz hcF_sz,
    fun i S hi => hcF_mono _ _ (hs4_mono _ _ (hc2_mono _ _ (hs3_mono _ _ hi)))⟩

private def modPAppendMergeStep {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    (st : AC0ModPTraceState p n hp cnf d) (r₁ r₂ : Fin p)
    (x : AC0ModPFormula p n) (xs' ys : List (AC0ModPFormula p n))
    (idx1 idx0 : Nat)
    (h1 : ac0ModPGet (ac0ModPRun hp [] st.steps) idx1 =
      some ⟨[.modPGate (prevMod hp r₁) xs', .modPGate r₂ ys],
            [.modPGate (prevMod hp r₁ + r₂) (xs' ++ ys)]⟩)
    (h0 : ac0ModPGet (ac0ModPRun hp [] st.steps) idx0 =
      some ⟨[.modPGate r₁ xs', .modPGate r₂ ys],
            [.modPGate (r₁ + r₂) (xs' ++ ys)]⟩)
    (hd : 1 + max (max x.depth (AC0ModPCircuit.depth.listMaxDepth xs'))
      (AC0ModPCircuit.depth.listMaxDepth ys) ≤ d) :
    { out : AC0ModPTraceState p n hp cnf d × Nat //
      ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 =
        some ⟨[.modPGate r₁ (x :: xs'), .modPGate r₂ ys],
              [.modPGate (r₁ + r₂) ((x :: xs') ++ ys)]⟩ ∧
      out.1.sumSize ≤ st.sumSize +
        160 * (AC0ModPCircuit.size.listSumSize (x :: xs') +
          AC0ModPCircuit.size.listSumSize ys + 8) ∧
      ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } :=
  let B := AC0ModPCircuit.size.listSumSize (x :: xs') + AC0ModPCircuit.size.listSumSize ys + 8
  have h8 : 8 ≤ B := by
    dsimp only [B]
    omega
  have hx_d : x.depth ≤ d := by omega
  have hxs_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' xs').depth ≤ d := fun _ => by
    dsimp only [AC0ModPCircuit.depth]
    omega
  have hxxs_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' (x :: xs')).depth ≤ d := fun _ => by
    dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth]
    omega
  have hys_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' ys).depth ≤ d := fun _ => by
    dsimp only [AC0ModPCircuit.depth]
    omega
  have hxys_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' (xs' ++ ys)).depth ≤ d := fun _ => by
    dsimp only [AC0ModPCircuit.depth]
    rw [listMaxDepth_append]
    omega
  have hxxys_d : ∀ r' : Fin p,
      (AC0ModPCircuit.modPGate r' ((x :: xs') ++ ys)).depth ≤ d := fun _ => by
    dsimp only [AC0ModPCircuit.depth, List.cons_append, AC0ModPCircuit.depth.listMaxDepth]
    rw [listMaxDepth_append]
    omega
  let gx := AC0ModPCircuit.modPGate r₁ (x :: xs')
  let gy := AC0ModPCircuit.modPGate r₂ ys
  let gtot := AC0ModPCircuit.modPGate (r₁ + r₂) (x :: (xs' ++ ys))
  have hbx : x.size ≤ B := by
    dsimp only [B, AC0ModPCircuit.size.listSumSize]
    omega
  have hbgx : gx.size ≤ B := by
    dsimp only [gx, B, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]
    omega
  have hbg1x : (AC0ModPCircuit.modPGate (prevMod hp r₁) xs').size ≤ B := by
    dsimp only [B, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]
    omega
  have hbgx0 : (AC0ModPCircuit.modPGate r₁ xs').size ≤ B := by
    dsimp only [B, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]
    omega
  have hbgy : gy.size ≤ B := by
    dsimp only [gy, B, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]
    omega
  have hbgm1 : (AC0ModPCircuit.modPGate (prevMod hp r₁ + r₂) (xs' ++ ys)).size ≤ B := by
    dsimp only [B, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]
    rw [listSumSize_append]
    omega
  have hbgm0 : (AC0ModPCircuit.modPGate (r₁ + r₂) (xs' ++ ys)).size ≤ B := by
    dsimp only [B, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]
    rw [listSumSize_append]
    omega
  have hbgtot : gtot.size ≤ B := by
    dsimp only [gtot, B, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]
    rw [listSumSize_append]
    omega
  let ⟨⟨stT, idx_cT⟩, hcT_get, hcT_sz, hcT_mono⟩ :=
    modPAppendMergeTrueBranch st r₁ r₂ x xs' ys idx1 h1 B h8
      hbx hbgx hbg1x hbgy hbgm1 hbgtot
      hx_d hxs_d hxxs_d hys_d hxys_d hxxys_d
  let ⟨⟨stF, idx_cF⟩, hcF_get, hcF_sz, hcF_mono⟩ :=
    modPAppendMergeFalseBranch stT r₁ r₂ x xs' ys idx0 (hcT_mono _ _ h0) B h8
      hbx hbgx hbgx0 hbgy hbgm0 hbgtot
      hx_d hxs_d hxxs_d hys_d hxys_d hxxys_d
  let ⟨⟨stFin, idx_fin⟩, hfin_get, hfin_sz, hfin_mono⟩ :=
    traceCutBound stF idx_cF idx_cT
      [gx, gy] [x, gtot] [x, gx, gy] [gtot] x [gx, gy] [gtot]
      hcF_get (hcF_mono _ _ hcT_get)
      (fun _ hx => hx) (fun _ hy => hy) (fun _ hx => hx) (fun _ hy => hy)
      (seq_depth_22 (hxxs_d r₁) (hys_d r₂) hx_d (hxxys_d (r₁ + r₂)))
      (seq_depth_31 hx_d (hxxs_d r₁) (hys_d r₂) (hxxys_d (r₁ + r₂)))
      (seq_depth_21 (hxxs_d r₁) (hys_d r₂) (hxxys_d (r₁ + r₂)))
      B h8 hbx (by
        dsimp only [AC0ModPCircuit.size.listSumSize]
        omega)
  ⟨(stFin, idx_fin), hfin_get, merge_chain_160 hcT_sz hcF_sz hfin_sz,
    fun i S hi => hfin_mono _ _ (hcF_mono _ _ (hcT_mono _ _ hi))⟩

/-- Build a `ModPPairTrace` merging `xs` and `ys` across all `p^2` residue pairs in
`O(p^2 · |xs| · (listSumSize xs + listSumSize ys))` symbols. -/
def modPAppendMergeTrace {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat) :
    ∀ (xs ys : List (AC0ModPFormula p n)),
      1 + max (AC0ModPCircuit.depth.listMaxDepth xs)
        (AC0ModPCircuit.depth.listMaxDepth ys) ≤ d →
      { T : ModPPairTrace p n hp cnf d xs ys //
        T.toTraceState.sumSize ≤
          160 * p * p * (xs.length + 1) *
            (AC0ModPCircuit.size.listSumSize xs + AC0ModPCircuit.size.listSumSize ys + 8) }
  | [], ys, hd => by
      let B := AC0ModPCircuit.size.listSumSize ys + 8
      let allPairs := (List.finRange p).flatMap fun r₁ =>
        (List.finRange p).map fun r₂ => (r₁, r₂)
      let stepFn (rp : Fin p × Fin p) (st : AC0ModPTraceState p n hp cnf d)
          (_ : ∀ i S, ac0ModPGet (ac0ModPRun hp []
              (AC0ModPTraceState.empty hp cnf d).steps) i = some S →
            ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S) :
          { out : AC0ModPTraceState p n hp cnf d × Nat //
            ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 =
              some ⟨[.modPGate rp.1 [], .modPGate rp.2 ys],
                    [.modPGate (rp.1 + rp.2) ([] ++ ys)]⟩ ∧
            out.1.sumSize ≤ st.sumSize + 160 * B ∧
            ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
              ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } :=
        if h0 : rp.1.val = 0 then
          let hzero : rp.1 = ⟨0, hp⟩ := Fin.ext h0
          let hsum_eq : rp.1 + rp.2 = rp.2 := by
            rw [hzero, zero_add_fin hp rp.2]
          let g := AC0ModPCircuit.modPGate rp.2 ys
          have hgd : g.depth ≤ d := by
            dsimp only [g, AC0ModPCircuit.depth]
            omega
          let d_ax := AC0ModPFregeDerivation.axDeriv hp cnf g
          let hL_ax : ∀ φ ∈ [g], φ ∈ [.modPGate rp.1 [], .modPGate rp.2 ys] := by
            intro _ hx
            rw [List.mem_singleton.mp hx]
            exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          let hR_ax : ∀ ψ ∈ [g], ψ ∈ [.modPGate (rp.1 + rp.2) ([] ++ ys)] := by
            intro _ hy
            rw [List.mem_singleton.mp hy, hsum_eq]
            exact List.mem_cons_self ..
          let d_st := d_ax.structDeriv [.modPGate rp.1 [], .modPGate rp.2 ys]
            [.modPGate (rp.1 + rp.2) ([] ++ ys)] hL_ax hR_ax
          have hd_st : max g.depth (AC0ModPSequent.mk [.modPGate rp.1 [], .modPGate rp.2 ys]
              [.modPGate (rp.1 + rp.2) ([] ++ ys)]).depth ≤ d := by
            dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth,
              AC0ModPCircuit.depth, g]
            rw [listMaxDepth_append]
            dsimp only [AC0ModPCircuit.depth.listMaxDepth]
            omega
          let ⟨out, hout⟩ := st.appendDeriv (d_st.weakenDepth hd_st)
          ⟨out, hout.1, by
            have hw := AC0ModPFregeDerivation.weakenDepth_symbolSize d_st hd_st
            have hst_sz := d_ax.structDeriv_symbolSize
              [.modPGate rp.1 [], .modPGate rp.2 ys]
              [.modPGate (rp.1 + rp.2) ([] ++ ys)] hL_ax hR_ax
            have hax := AC0ModPFregeDerivation.axDeriv_symbolSize hp cnf g
            have eg : (AC0ModPCircuit.modPGate rp.2 ys).size = g.size := rfl
            have hg_s : g.size ≤ B := by
              dsimp only [g, B, AC0ModPCircuit.size]
              omega
            have hsum_s : (AC0ModPCircuit.modPGate (rp.1 + rp.2) ys).size ≤ B := by
              dsimp only [B, AC0ModPCircuit.size]
              omega
            have h0_s : (AC0ModPCircuit.modPGate rp.1 ([] : List (AC0ModPFormula p n))).size = 1 :=
              rfl
            have hs := hout.2.1
            dsimp only [d_st, d_ax, AC0ModPSequent.size,
              AC0ModPCircuit.size.listSumSize] at hw hst_sz hs
            rw [hw, hst_sz, hax, eg, h0_s, List.nil_append] at hs
            dsimp only [B] at hg_s hsum_s
            dsimp only [B]
            omega,
            hout.2.2⟩
        else
          let s_emp : AC0ModPFregeStep p n := .modPEmptyFalse rp.1
          have hval : s_emp.isValid hp cnf [] = true := decide_eq_true h0
          let d_emp := AC0ModPFregeDerivation.ofStep hp cnf s_emp hval
          let hL_emp : ∀ φ ∈ (s_emp.sequent hp).lhs,
              φ ∈ [.modPGate rp.1 [], .modPGate rp.2 ys] := by
            intro _ hx
            rw [List.mem_singleton.mp hx]
            exact List.mem_cons_self ..
          let hR_emp : ∀ ψ ∈ (s_emp.sequent hp).rhs,
              ψ ∈ [.modPGate (rp.1 + rp.2) ([] ++ ys)] := by
            intro _ hy
            cases hy
          let d_st := d_emp.structDeriv [.modPGate rp.1 [], .modPGate rp.2 ys]
            [.modPGate (rp.1 + rp.2) ([] ++ ys)] hL_emp hR_emp
          have hd_st : max (s_emp.sequent hp).depth
              (AC0ModPSequent.mk [.modPGate rp.1 [], .modPGate rp.2 ys]
                [.modPGate (rp.1 + rp.2) ([] ++ ys)]).depth ≤ d := by
            dsimp only [s_emp, AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
              AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]
            rw [listMaxDepth_append]
            dsimp only [AC0ModPCircuit.depth.listMaxDepth]
            omega
          let ⟨out, hout⟩ := st.appendDeriv (d_st.weakenDepth hd_st)
          ⟨out, hout.1, by
            have hw := AC0ModPFregeDerivation.weakenDepth_symbolSize d_st hd_st
            have hst_sz := d_emp.structDeriv_symbolSize
              [.modPGate rp.1 [], .modPGate rp.2 ys]
              [.modPGate (rp.1 + rp.2) ([] ++ ys)] hL_emp hR_emp
            have h0_sz := AC0ModPFregeDerivation.ofStep_symbolSize hp cnf s_emp hval
            have hg_s : (AC0ModPCircuit.modPGate rp.2 ys).size ≤ B := by
              dsimp only [B, AC0ModPCircuit.size]
              omega
            have hsum_s : (AC0ModPCircuit.modPGate (rp.1 + rp.2) ys).size ≤ B := by
              dsimp only [B, AC0ModPCircuit.size]
              omega
            have hd_emp : d_emp.symbolSize ≤ 4 := by
              dsimp only [d_emp]
              rw [h0_sz]
              dsimp only [s_emp, AC0ModPFregeStep.sequent, AC0ModPSequent.size,
                AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
              omega
            have h0_s : (AC0ModPCircuit.modPGate rp.1 ([] : List (AC0ModPFormula p n))).size = 1 :=
              rfl
            have h8 : 8 ≤ B := by
              dsimp only [B]
              omega
            have hd_st_sz : (d_st.weakenDepth hd_st).symbolSize ≤ 160 * B := by
              rw [hw]
              dsimp only [d_st]
              rw [hst_sz]
              dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
              rw [h0_s, List.nil_append]
              have hsum_rhs : 1 + ((AC0ModPCircuit.modPGate rp.2 ys).size + 0) +
                  ((AC0ModPCircuit.modPGate (rp.1 + rp.2) ys).size + 0) + 1 ≤ 2 * B + 2 := by
                omega
              exact Nat.le_trans (Nat.add_le_add hd_emp hsum_rhs) (by omega)
            exact Nat.le_trans hout.2.1 (Nat.add_le_add_left hd_st_sz st.sumSize),
            hout.2.2⟩
      let ⟨⟨stF, idxsF⟩, hszF, hgetF, _⟩ :=
        buildFinListTrace hp cnf d allPairs (160 * B) (AC0ModPTraceState.empty hp cnf d) stepFn
      let T : ModPPairTrace p n hp cnf d [] ys :=
        { steps := stF.steps
          idxs := idxsF
          valid := stF.valid
          depth_le := stF.depth_le
          get_eq := fun rp => hgetF rp (by
            dsimp only [allPairs]
            rw [List.mem_flatMap]
            refine ⟨rp.1, List.mem_finRange _, ?_⟩
            rw [List.mem_map]
            exact ⟨rp.2, List.mem_finRange _, rfl⟩) }
      exact ⟨T, by
        have hlen_ap : allPairs.length = p * p := by
          have hgen : ∀ l : List (Fin p),
              (l.flatMap fun r₁ => (List.finRange p).map fun r₂ => (r₁, r₂)).length =
                l.length * p := by
            intro l
            induction l with
            | nil => simp
            | cons a as ih =>
                rw [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
                  ih, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
          dsimp only [allPairs]
          rw [hgen (List.finRange p), List.length_finRange]
        have he : (AC0ModPTraceState.empty hp cnf d).sumSize = 0 := rfl
        have hsum0 : AC0ModPCircuit.size.listSumSize ([] : List (AC0ModPFormula p n)) = 0 := rfl
        change stF.sumSize ≤ 160 * p * p * (0 + 1) * (0 + AC0ModPCircuit.size.listSumSize ys + 8)
        have hB_eq : (0 + AC0ModPCircuit.size.listSumSize ys + 8) = B := by
          dsimp only [B]
          omega
        rw [hlen_ap, he, Nat.zero_add] at hszF
        rw [hB_eq, Nat.mul_one]
        have hmul : p * p * (160 * B) = 160 * p * p * B := by ac_rfl
        rw [← hmul]
        exact hszF⟩
  | x :: xs', ys, hd => by
      have hd_sub : 1 + max (AC0ModPCircuit.depth.listMaxDepth xs')
          (AC0ModPCircuit.depth.listMaxDepth ys) ≤ d := by
        dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd
        omega
      let ⟨T', hT'⟩ := modPAppendMergeTrace hp cnf d xs' ys hd_sub
      let B := AC0ModPCircuit.size.listSumSize (x :: xs') +
        AC0ModPCircuit.size.listSumSize ys + 8
      let allPairs := (List.finRange p).flatMap fun r₁ =>
        (List.finRange p).map fun r₂ => (r₁, r₂)
      let stepFn (rp : Fin p × Fin p) (st : AC0ModPTraceState p n hp cnf d)
          (hmono : ∀ i S, ac0ModPGet (ac0ModPRun hp [] T'.toTraceState.steps) i = some S →
            ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S) :
          { out : AC0ModPTraceState p n hp cnf d × Nat //
            ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 =
              some ⟨[.modPGate rp.1 (x :: xs'), .modPGate rp.2 ys],
                    [.modPGate (rp.1 + rp.2) ((x :: xs') ++ ys)]⟩ ∧
            out.1.sumSize ≤ st.sumSize + 160 * B ∧
            ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
              ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } :=
        modPAppendMergeStep st rp.1 rp.2 x xs' ys (T'.idxs (prevMod hp rp.1, rp.2))
          (T'.idxs (rp.1, rp.2)) (hmono _ _ (T'.get_eq (prevMod hp rp.1, rp.2)))
          (hmono _ _ (T'.get_eq (rp.1, rp.2))) (by
            dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd
            exact hd)
      let ⟨⟨stF, idxsF⟩, hszF, hgetF, _⟩ :=
        buildFinListTrace hp cnf d allPairs (160 * B) T'.toTraceState stepFn
      let T : ModPPairTrace p n hp cnf d (x :: xs') ys :=
        { steps := stF.steps
          idxs := idxsF
          valid := stF.valid
          depth_le := stF.depth_le
          get_eq := fun rp => hgetF rp (by
            dsimp only [allPairs]
            rw [List.mem_flatMap]
            refine ⟨rp.1, List.mem_finRange _, ?_⟩
            rw [List.mem_map]
            exact ⟨rp.2, List.mem_finRange _, rfl⟩) }
      exact ⟨T, by
        have hlen_ap : allPairs.length = p * p := by
          have hgen : ∀ l : List (Fin p),
              (l.flatMap fun r₁ => (List.finRange p).map fun r₂ => (r₁, r₂)).length =
                l.length * p := by
            intro l
            induction l with
            | nil => simp
            | cons a as ih =>
                rw [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
                  ih, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
          dsimp only [allPairs]
          rw [hgen (List.finRange p), List.length_finRange]
        have hB_sub : AC0ModPCircuit.size.listSumSize xs' +
            AC0ModPCircuit.size.listSumSize ys + 8 ≤ B := by
          dsimp only [B, AC0ModPCircuit.size.listSumSize]
          omega
        have hsub_mul := Nat.mul_le_mul_left (160 * p * p * (xs'.length + 1)) hB_sub
        have hsum_ts : T'.toTraceState.sumSize ≤ 160 * p * p * (xs'.length + 1) * B :=
          Nat.le_trans hT' hsub_mul
        have hstep_mul : allPairs.length * (160 * B) = 160 * p * p * B := by
          rw [hlen_ap]
          ac_rfl
        dsimp only [] at hszF
        have hcomb : stF.sumSize ≤
            160 * p * p * (xs'.length + 1) * B + 160 * p * p * B := by
          omega
        have hfac : 160 * p * p * (xs'.length + 1) * B + 160 * p * p * B =
            160 * p * p * ((x :: xs').length + 1) * B := by
          dsimp only [List.length_cons]
          have ha1 : 160 * p * p * (xs'.length + 1) * B =
              (xs'.length + 1) * (160 * p * p * B) := by ac_rfl
          have ha2 : 160 * p * p * ((xs'.length + 1) + 1) * B =
              ((xs'.length + 1) + 1) * (160 * p * p * B) := by ac_rfl
          rw [ha1, ha2]
          exact (Nat.succ_mul (xs'.length + 1) (160 * p * p * B)).symm
        change stF.sumSize ≤ 160 * p * p * ((x :: xs').length + 1) * B
        rw [← hfac]
        exact hcomb⟩

/-- Extract a single derivation `[.modPGate r₁ xs, .modPGate r₂ ys] ⇒ [.modPGate (r₁ + r₂) (xs ++ ys)]`
from `modPAppendMergeTrace`. -/
def modPAppendMergeDeriv {p n : Nat} (hp : 0 < p) (cnf : CNF n) (r₁ r₂ : Fin p)
    (xs ys : List (AC0ModPFormula p n)) :
    { D : AC0ModPFregeDerivation p hp cnf
        (1 + max (AC0ModPCircuit.depth.listMaxDepth xs)
          (AC0ModPCircuit.depth.listMaxDepth ys))
        ⟨[.modPGate r₁ xs, .modPGate r₂ ys], [.modPGate (r₁ + r₂) (xs ++ ys)]⟩ //
      D.symbolSize ≤
        160 * p * p * (xs.length + 1) *
          (AC0ModPCircuit.size.listSumSize xs + AC0ModPCircuit.size.listSumSize ys + 8) +
        (2 * (AC0ModPCircuit.size.listSumSize xs + AC0ModPCircuit.size.listSumSize ys) + 16) } := by
  let d := 1 + max (AC0ModPCircuit.depth.listMaxDepth xs)
    (AC0ModPCircuit.depth.listMaxDepth ys)
  let ⟨T, hT⟩ := modPAppendMergeTrace hp cnf d xs ys (Nat.le_refl _)
  have hd_seq : (AC0ModPSequent.mk [.modPGate r₁ xs, .modPGate r₂ ys]
      [.modPGate (r₁ + r₂) (xs ++ ys)]).depth ≤ d := by
    dsimp only [d, AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]
    rw [listMaxDepth_append]
    omega
  let ⟨D, hD⟩ := T.toTraceState.toDerivation (T.idxs (r₁, r₂)) (T.get_eq (r₁, r₂)) hd_seq
  exact ⟨D, by
    dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size] at hD
    rw [listSumSize_append] at hD
    omega⟩

/-! ## Section 1B: Multi-Gate Summation, Tail Cancellation, Duplicate-$p$ Elimination, and Congruence -/

/-- Sum a list of `Fin p` residues via `Fin` addition. -/
def finSumList {p : Nat} (hp : 0 < p) : List (Fin p) → Fin p
  | [] => ⟨0, hp⟩
  | r :: rs => r + finSumList hp rs

/-- Addition in `Fin p` is associative. -/
theorem add_fin_assoc {p : Nat} (a b c : Fin p) : (a + b) + c = a + (b + c) := by
  apply Fin.ext
  change ((a.val + b.val) % p + c.val) % p = (a.val + (b.val + c.val) % p) % p
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

/-- Adding `⟨0, hp⟩` on the right preserves `Fin p` elements. -/
theorem add_zero_fin {p : Nat} (hp : 0 < p) (r : Fin p) : r + ⟨0, hp⟩ = r := by
  apply Fin.ext
  change (r.val + 0) % p = r.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt r.isLt]

/-- `finSumList` distributes over list append. -/
theorem finSumList_append {p : Nat} (hp : 0 < p) :
    ∀ rs₁ rs₂ : List (Fin p),
      finSumList hp (rs₁ ++ rs₂) = finSumList hp rs₁ + finSumList hp rs₂
  | [], rs₂ => by
      dsimp only [List.nil_append, finSumList]
      exact (zero_add_fin hp _).symm
  | r :: rs₁, rs₂ => by
      dsimp only [List.cons_append, finSumList]
      rw [finSumList_append hp rs₁ rs₂, add_fin_assoc]

/-- Exact sum of sizes of a list of `modPGate`s built from `pairs`. -/
theorem listSumSize_modPGate_pairs {p n : Nat} :
    ∀ pairs : List (Fin p × List (AC0ModPFormula p n)),
      AC0ModPCircuit.size.listSumSize (pairs.map fun q => AC0ModPCircuit.modPGate q.1 q.2) =
        pairs.length + AC0ModPCircuit.size.listSumSize (pairs.map Prod.snd).flatten
  | [] => rfl
  | q :: rest => by
      rw [List.map_cons, List.map_cons, List.flatten_cons, List.length_cons,
        AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size, listSumSize_append,
        listSumSize_modPGate_pairs rest]
      omega

/-- Depth of `List.replicate m x` is bounded by `x.depth`. -/
theorem listMaxDepth_replicate {p n : Nat} (m : Nat) (x : AC0ModPFormula p n) :
    AC0ModPCircuit.depth.listMaxDepth (List.replicate m x) ≤ x.depth := by
  induction m with
  | zero =>
      rw [List.replicate_zero]
      exact Nat.zero_le _
  | succ k ih =>
      rw [List.replicate_succ]
      dsimp only [AC0ModPCircuit.depth.listMaxDepth]
      omega

/-- Size sum of `List.replicate m x` equals `m * x.size`. -/
theorem listSumSize_replicate {p n : Nat} (m : Nat) (x : AC0ModPFormula p n) :
    AC0ModPCircuit.size.listSumSize (List.replicate m x) = m * x.size := by
  induction m with
  | zero =>
      rw [List.replicate_zero, Nat.zero_mul]
      rfl
  | succ k ih =>
      rw [List.replicate_succ]
      dsimp only [AC0ModPCircuit.size.listSumSize]
      rw [ih, Nat.succ_mul k x.size, Nat.add_comm]

/-- Every formula in `xs` has depth `≤ listMaxDepth (xs)` and flattening preserves bounds. -/
theorem listMaxDepth_flatten_cons {p n : Nat} (xs : List (AC0ModPFormula p n))
    (xss : List (List (AC0ModPFormula p n))) :
    AC0ModPCircuit.depth.listMaxDepth (xs ++ xss.flatten) =
      max (AC0ModPCircuit.depth.listMaxDepth xs)
          (AC0ModPCircuit.depth.listMaxDepth xss.flatten) :=
  listMaxDepth_append xs xss.flatten

private theorem sumList_step_arith {drec dmrg S_tot w_xs w_rest p : Nat}
    (hp : 1 ≤ p) (hw : 1 ≤ w_xs)
    (hrec : drec ≤ 200 * p * p * w_rest * S_tot)
    (hmrg : dmrg ≤ 160 * p * p * w_xs * S_tot + 2 * S_tot) :
    drec + dmrg + 12 * S_tot ≤ 200 * p * p * (w_xs + w_rest) * S_tot := by
  have hp2 : 1 ≤ p * p := Nat.mul_pos hp hp
  have h14 : 14 * S_tot ≤ 40 * p * p * w_xs * S_tot := by
    have hmul : 14 ≤ 40 * (p * p * w_xs) := by
      have hpw : 1 ≤ p * p * w_xs := Nat.mul_pos hp2 hw
      omega
    have hres := Nat.mul_le_mul_right S_tot hmul
    calc 14 * S_tot ≤ 40 * (p * p * w_xs) * S_tot := hres
      _ = 40 * p * p * w_xs * S_tot := by ac_rfl
  have hstep : dmrg + 12 * S_tot ≤ 200 * p * p * w_xs * S_tot := by
    have ha : 160 * p * p * w_xs * S_tot + 40 * p * p * w_xs * S_tot =
        200 * p * p * w_xs * S_tot := by
      have h1 : 160 * p * p * w_xs * S_tot = 160 * (p * p * w_xs * S_tot) := by ac_rfl
      have h2 : 40 * p * p * w_xs * S_tot = 40 * (p * p * w_xs * S_tot) := by ac_rfl
      have h3 : 200 * p * p * w_xs * S_tot = 200 * (p * p * w_xs * S_tot) := by ac_rfl
      rw [h1, h2, h3, ← Nat.add_mul]
    omega
  have hcomb : 200 * p * p * w_xs * S_tot + 200 * p * p * w_rest * S_tot =
      200 * p * p * (w_xs + w_rest) * S_tot := by
    have h1 : 200 * p * p * w_xs * S_tot = w_xs * (200 * p * p * S_tot) := by ac_rfl
    have h2 : 200 * p * p * w_rest * S_tot = w_rest * (200 * p * p * S_tot) := by ac_rfl
    have h3 : 200 * p * p * (w_xs + w_rest) * S_tot = (w_xs + w_rest) * (200 * p * p * S_tot) := by
      ac_rfl
    rw [h1, h2, h3, ← Nat.add_mul]
  omega

/-- Iteratively sum a list of `modPGate`s `(r_i, xs_i)` into a single `modPGate` over the
flattened inputs in `O(p^2 · (|flatten| + |pairs|) · (listSumSize + |pairs|))` symbols. -/
def modPSumListDeriv {p n : Nat} (hp : 0 < p) (cnf : CNF n) :
    ∀ pairs : List (Fin p × List (AC0ModPFormula p n)),
      { D : AC0ModPFregeDerivation p hp cnf
          (1 + AC0ModPCircuit.depth.listMaxDepth (pairs.map Prod.snd).flatten)
          ⟨pairs.map (fun q => AC0ModPCircuit.modPGate q.1 q.2),
           [AC0ModPCircuit.modPGate (finSumList hp (pairs.map Prod.fst))
             (pairs.map Prod.snd).flatten]⟩ //
        D.symbolSize ≤
          200 * p * p *
            ((pairs.map Prod.snd).flatten.length + pairs.length + 1) *
            (AC0ModPCircuit.size.listSumSize (pairs.map Prod.snd).flatten + pairs.length + 8) }
  | [] => by
      let d_emp := AC0ModPFregeDerivation.ofStep hp cnf (.modPEmptyTrue (p := p) (n := n)) rfl
      have h_d : (AC0ModPFregeStep.sequent hp (.modPEmptyTrue (p := p) (n := n))).depth =
          1 + AC0ModPCircuit.depth.listMaxDepth
            ((([] : List (Fin p × List (AC0ModPFormula p n))).map Prod.snd).flatten) := rfl
      let D0 := d_emp.weakenDepth (Nat.le_of_eq h_d)
      refine ⟨D0, ?_⟩
      have hw : D0.symbolSize = d_emp.symbolSize :=
        AC0ModPFregeDerivation.weakenDepth_symbolSize d_emp (Nat.le_of_eq h_d)
      have h0 : d_emp.symbolSize =
          (AC0ModPFregeStep.sequent hp (.modPEmptyTrue (p := p) (n := n))).size + 1 :=
        AC0ModPFregeDerivation.ofStep_symbolSize hp cnf (.modPEmptyTrue (p := p) (n := n)) rfl
      have h3 : D0.symbolSize = 3 := by
        rw [hw, h0]
        rfl
      have hp1 : 1 ≤ p * p := Nat.mul_pos hp hp
      have hmul : 1600 ≤ 200 * p * p * 1 * 8 := by
        have h := Nat.mul_le_mul_left 200 hp1
        have h2 : 200 * p * p * 1 * 8 = (200 * (p * p)) * 8 := by ac_rfl
        rw [h2]
        omega
      change D0.symbolSize ≤ 200 * p * p * 1 * 8
      exact Nat.le_trans (by omega : D0.symbolSize ≤ 1600) hmul
  | (r, xs) :: rest => by
      let restSum := finSumList hp (rest.map Prod.fst)
      let ys := (rest.map Prod.snd).flatten
      let d_tot := 1 + AC0ModPCircuit.depth.listMaxDepth (xs ++ ys)
      let ⟨D_rec, hD_rec⟩ := modPSumListDeriv hp cnf rest
      let ⟨D_merge, hD_merge⟩ := modPAppendMergeDeriv hp cnf r restSum xs ys
      let Γ_tot := AC0ModPCircuit.modPGate r xs ::
        rest.map (fun q => AC0ModPCircuit.modPGate q.1 q.2)
      let g_rest := AC0ModPCircuit.modPGate restSum ys
      let g_tot := AC0ModPCircuit.modPGate (r + restSum) (xs ++ ys)
      have hd_rec_le : 1 + AC0ModPCircuit.depth.listMaxDepth ys ≤ d_tot := by
        dsimp only [d_tot]
        rw [listMaxDepth_append]
        omega
      have hd_mrg_eq : 1 + max (AC0ModPCircuit.depth.listMaxDepth xs)
          (AC0ModPCircuit.depth.listMaxDepth ys) = d_tot := by
        dsimp only [d_tot]
        rw [listMaxDepth_append]
      have hd_Γ : ∀ z ∈ Γ_tot, z.depth ≤ d_tot := by
        intro z hz
        dsimp only [Γ_tot] at hz
        rcases List.mem_cons.mp hz with rfl | hz1
        · dsimp only [AC0ModPCircuit.depth, d_tot]
          rw [listMaxDepth_append]
          omega
        · rw [List.mem_map] at hz1
          rcases hz1 with ⟨q, hq_mem, rfl⟩
          dsimp only [AC0ModPCircuit.depth, d_tot]
          rw [listMaxDepth_append]
          have hsub : ∀ z' ∈ q.2, z' ∈ ys := fun z' hz' => by
            dsimp only [ys]
            rw [List.mem_flatten]
            exact ⟨q.2, List.mem_map.mpr ⟨q, hq_mem, rfl⟩, hz'⟩
          have hle := AC0ModPCircuit.listMaxDepth_le (AC0ModPCircuit.depth.listMaxDepth ys) q.2
            fun z' hz' => AC0ModPCircuit.depth_le_listMaxDepth (hsub z' hz')
          omega
      have hd_grest : g_rest.depth ≤ d_tot := by
        dsimp only [g_rest, AC0ModPCircuit.depth]
        exact hd_rec_le
      have hd_gtot : g_tot.depth ≤ d_tot := Nat.le_refl _
      have hseq1_d : max (1 + AC0ModPCircuit.depth.listMaxDepth ys)
          (AC0ModPSequent.mk Γ_tot [g_rest, g_tot]).depth ≤ d_tot := by
        refine Nat.max_le.mpr ⟨hd_rec_le, seq_depth_le_of_all hd_Γ (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz1
          · exact hd_grest
          · rw [List.mem_singleton.mp hz1]
            exact hd_gtot)⟩
      have hseq2_d : max (1 + max (AC0ModPCircuit.depth.listMaxDepth xs)
            (AC0ModPCircuit.depth.listMaxDepth ys))
          (AC0ModPSequent.mk (g_rest :: Γ_tot) [g_tot]).depth ≤ d_tot := by
        refine Nat.max_le.mpr ⟨Nat.le_of_eq hd_mrg_eq, seq_depth_le_of_all (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz1
          · exact hd_grest
          · exact hd_Γ z hz1) (fun z hz => by
          rw [List.mem_singleton.mp hz]
          exact hd_gtot)⟩
      let hL1 : ∀ φ ∈ rest.map (fun q => AC0ModPCircuit.modPGate q.1 q.2), φ ∈ Γ_tot :=
        fun _ hx => List.mem_cons_of_mem _ hx
      let hR1 : ∀ ψ ∈ [g_rest], ψ ∈ [g_rest, g_tot] := fun _ hy => by
        rw [List.mem_singleton.mp hy]
        exact List.mem_cons_self ..
      let hL2 : ∀ φ ∈ [AC0ModPCircuit.modPGate r xs, g_rest], φ ∈ g_rest :: Γ_tot :=
        fun _ hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · rw [List.mem_singleton.mp hx1]
            exact List.mem_cons_self ..
      let hR2 : ∀ ψ ∈ [g_tot], ψ ∈ [g_tot] := fun _ hy => hy
      let D₁ := (D_rec.structDeriv Γ_tot [g_rest, g_tot] hL1 hR1).weakenDepth hseq1_d
      let D₂ := (D_merge.structDeriv (g_rest :: Γ_tot) [g_tot] hL2 hR2).weakenDepth hseq2_d
      have hcut_d : max (max d_tot d_tot) (AC0ModPSequent.mk Γ_tot [g_tot]).depth ≤ d_tot :=
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl _, Nat.le_refl _⟩,
          seq_depth_le_of_all hd_Γ (fun z hz => by
            rw [List.mem_singleton.mp hz]
            exact hd_gtot)⟩
      let D_cut := (D₁.cutDeriv D₂).weakenDepth hcut_d
      refine ⟨D_cut, ?_⟩
      let S_tot := AC0ModPCircuit.size.listSumSize (xs ++ ys) + ((r, xs) :: rest).length + 8
      have hw_Γ : AC0ModPCircuit.size.listSumSize Γ_tot ≤ S_tot := by
        have heq := listSumSize_modPGate_pairs ((r, xs) :: rest)
        rw [List.map_cons, List.map_cons, List.flatten_cons, List.length_cons] at heq
        change AC0ModPCircuit.size.listSumSize Γ_tot =
          rest.length + 1 + AC0ModPCircuit.size.listSumSize (xs ++ ys) at heq
        dsimp only [S_tot, List.length_cons]
        omega
      have hw_grest : g_rest.size ≤ S_tot := by
        dsimp only [g_rest, AC0ModPCircuit.size, S_tot]
        rw [listSumSize_append]
        omega
      have hw_gtot : g_tot.size ≤ S_tot := by
        dsimp only [g_tot, AC0ModPCircuit.size, S_tot]
        omega
      have hS_rest : AC0ModPCircuit.size.listSumSize ys + rest.length + 8 ≤ S_tot := by
        dsimp only [S_tot, List.length_cons]
        rw [listSumSize_append]
        omega
      have hD_rec' : D_rec.symbolSize ≤
          200 * p * p * (ys.length + rest.length + 1) * S_tot :=
        Nat.le_trans hD_rec (Nat.mul_le_mul_left _ hS_rest)
      have hD_merge' : D_merge.symbolSize ≤
          160 * p * p * (xs.length + 1) * S_tot + 2 * S_tot := by
        have hsub : AC0ModPCircuit.size.listSumSize xs +
            AC0ModPCircuit.size.listSumSize ys + 8 ≤ S_tot := by
          dsimp only [S_tot]
          rw [listSumSize_append]
          omega
        have hmul := Nat.mul_le_mul_left (160 * p * p * (xs.length + 1)) hsub
        have hS2 : 2 * (AC0ModPCircuit.size.listSumSize xs +
            AC0ModPCircuit.size.listSumSize ys) + 16 ≤ 2 * S_tot := by
          dsimp only [S_tot]
          rw [listSumSize_append]
          omega
        exact Nat.le_trans hD_merge (Nat.add_le_add hmul hS2)
      have hw_cut := AC0ModPFregeDerivation.weakenDepth_symbolSize (D₁.cutDeriv D₂) hcut_d
      have hcut_sz := D₁.cutDeriv_symbolSize D₂
      have hw1 := AC0ModPFregeDerivation.weakenDepth_symbolSize
        (D_rec.structDeriv Γ_tot [g_rest, g_tot] hL1 hR1) hseq1_d
      have hst1 := D_rec.structDeriv_symbolSize Γ_tot [g_rest, g_tot] hL1 hR1
      have hw2 := AC0ModPFregeDerivation.weakenDepth_symbolSize
        (D_merge.structDeriv (g_rest :: Γ_tot) [g_tot] hL2 hR2) hseq2_d
      have hst2 := D_merge.structDeriv_symbolSize (g_rest :: Γ_tot) [g_tot] hL2 hR2
      have htot_bd : D_cut.symbolSize ≤ D_rec.symbolSize + D_merge.symbolSize + 12 * S_tot := by
        dsimp only [D_cut, D₁, D₂] at hw_cut hcut_sz hw1 hw2 ⊢
        dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
          at hcut_sz hst1 hst2
        omega
      have hw_eq : (xs.length + 1) + (ys.length + rest.length + 1) =
          (xs ++ ys).length + ((r, xs) :: rest).length + 1 := by
        rw [List.length_append, List.length_cons]
        omega
      have h_main := sumList_step_arith hp (Nat.succ_pos xs.length) hD_rec' hD_merge'
      rw [hw_eq] at h_main
      exact Nat.le_trans htot_bd h_main

private def modPElimResiduesLoop {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat)
    (H xs ys : List (AC0ModPFormula p n))
    (hd_H : ∀ h ∈ H, h.depth ≤ d)
    (hd_xs : 1 + AC0ModPCircuit.depth.listMaxDepth xs ≤ d)
    (hd_ys : 1 + AC0ModPCircuit.depth.listMaxDepth ys ≤ d)
    (r : Fin p)
    (T : ModPAllResiduesTrace p n hp cnf d
      (fun r' => AC0ModPCircuit.modPGate r' xs :: H)
      (fun r' => [AC0ModPCircuit.modPGate r' ys])) :
    ∀ (rem : List (Fin p))
      (D_acc : AC0ModPFregeDerivation p hp cnf d
        ⟨AC0ModPCircuit.modPGate r ys :: H,
         rem.map (fun r' => AC0ModPCircuit.modPGate r' xs) ++
           [AC0ModPCircuit.modPGate r xs]⟩),
      rem.length ≤ p →
      { D : AC0ModPFregeDerivation p hp cnf d
          ⟨AC0ModPCircuit.modPGate r ys :: H, [AC0ModPCircuit.modPGate r xs]⟩ //
        D.symbolSize ≤ D_acc.symbolSize + rem.length *
          (T.toTraceState.sumSize +
            30 * (p + 1) *
              (AC0ModPCircuit.size.listSumSize xs +
                AC0ModPCircuit.size.listSumSize ys +
                AC0ModPCircuit.size.listSumSize H + 12)) }
  | [], D_acc, _ =>
      ⟨D_acc, by
        rw [List.length_nil, Nat.zero_mul, Nat.add_zero]⟩
  | r' :: rs, D_acc, hrem => by
      let grxs := AC0ModPCircuit.modPGate r xs
      let gr'xs := AC0ModPCircuit.modPGate r' xs
      let grys := AC0ModPCircuit.modPGate r ys
      let gr'ys := AC0ModPCircuit.modPGate r' ys
      let rhsRest := rs.map (fun q => AC0ModPCircuit.modPGate q xs) ++ [grxs]
      let Q := AC0ModPCircuit.size.listSumSize xs +
        AC0ModPCircuit.size.listSumSize ys +
        AC0ModPCircuit.size.listSumSize H + 12
      have hd_grxs : grxs.depth ≤ d := hd_xs
      have hd_gr'xs : gr'xs.depth ≤ d := hd_xs
      have hd_grys : grys.depth ≤ d := hd_ys
      have hd_gr'ys : gr'ys.depth ≤ d := hd_ys
      have hd_rhsRest : ∀ z ∈ rhsRest, z.depth ≤ d := by
        intro z hz
        dsimp only [rhsRest] at hz
        rcases List.mem_append.mp hz with h1 | h2
        · rw [List.mem_map] at h1
          rcases h1 with ⟨q, _, rfl⟩
          exact hd_xs
        · rw [List.mem_singleton.mp h2]
          exact hd_grxs
      have hrs_sz : AC0ModPCircuit.size.listSumSize rhsRest ≤ (p + 1) * Q := by
        dsimp only [rhsRest]
        rw [listSumSize_append]
        have hlen_rs : rs.length ≤ p := by
          dsimp only [List.length_cons] at hrem
          omega
        have hmap := AC0ModPCircuit.listSumSize_le (1 + AC0ModPCircuit.size.listSumSize xs)
          (rs.map fun q => AC0ModPCircuit.modPGate q xs) (fun z hz => by
            rw [List.mem_map] at hz
            rcases hz with ⟨q, _, rfl⟩
            exact Nat.le_refl _)
        rw [List.length_map] at hmap
        have h1 : rs.length * (1 + AC0ModPCircuit.size.listSumSize xs) ≤ p * Q :=
          Nat.mul_le_mul hlen_rs (by
            dsimp only [Q]
            omega)
        have h2 : AC0ModPCircuit.size.listSumSize [grxs] ≤ Q := by
          dsimp only [AC0ModPCircuit.size.listSumSize, grxs, AC0ModPCircuit.size, Q]
          omega
        rw [Nat.succ_mul]
        omega
      have hQ12 : 12 ≤ Q := by
        dsimp only [Q]
        omega
      have hLHS_sz : AC0ModPCircuit.size.listSumSize (grys :: H) ≤ Q := by
        dsimp only [AC0ModPCircuit.size.listSumSize, grys, AC0ModPCircuit.size, Q]
        omega
      by_cases heq : r' = r
      · have hd_st : max d (AC0ModPSequent.mk (grys :: H) rhsRest).depth ≤ d :=
          Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_all
            (fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz1
              · exact hd_grys
              · exact hd_H z hz1)
            hd_rhsRest⟩
        have hL_eq : ∀ φ ∈ grys :: H, φ ∈ grys :: H := fun _ hx => hx
        have hR_eq0 : ∀ ψ ∈ (r' :: rs).map (fun q => AC0ModPCircuit.modPGate q xs) ++ [grxs],
            ψ ∈ rhsRest := fun _ hy => by
          rw [List.map_cons, List.cons_append] at hy
          rcases List.mem_cons.mp hy with rfl | hy1
          · rw [heq]
            exact List.mem_append_right _ List.mem_cons_self
          · exact hy1
        let D_next := (D_acc.structDeriv (grys :: H) rhsRest hL_eq hR_eq0).weakenDepth hd_st
        obtain ⟨D_fin, hD_fin⟩ := modPElimResiduesLoop hp cnf d H xs ys hd_H hd_xs hd_ys r T rs
          D_next (by
            dsimp only [List.length_cons] at hrem
            omega)
        refine ⟨D_fin, ?_⟩
        have hw := AC0ModPFregeDerivation.weakenDepth_symbolSize
          (D_acc.structDeriv (grys :: H) rhsRest hL_eq hR_eq0) hd_st
        have hst := D_acc.structDeriv_symbolSize (grys :: H) rhsRest hL_eq hR_eq0
        have hD_next_bd : D_next.symbolSize ≤
            D_acc.symbolSize + (T.toTraceState.sumSize + 30 * (p + 1) * Q) := by
          have hnext : D_next.symbolSize =
              D_acc.symbolSize + (AC0ModPSequent.mk (grys :: H) rhsRest).size := hw.trans hst
          dsimp only [AC0ModPSequent.size] at hnext
          have hQ_le : Q ≤ (p + 1) * Q := Nat.le_mul_of_pos_left Q (Nat.succ_pos p)
          have hQ_pos : 1 ≤ (p + 1) * Q := by
            have hQ1 : 1 ≤ Q := by
              dsimp only [Q]
              omega
            exact Nat.le_trans hQ1 hQ_le
          have h30 : 2 * ((p + 1) * Q) + 1 ≤ 30 * (p + 1) * Q := by
            have ha : 30 * (p + 1) * Q = 30 * ((p + 1) * Q) := by ac_rfl
            omega
          omega
        change D_fin.symbolSize ≤
          D_next.symbolSize + rs.length * (T.toTraceState.sumSize + 30 * (p + 1) * Q) at hD_fin
        change D_fin.symbolSize ≤
          D_acc.symbolSize + (r' :: rs).length * (T.toTraceState.sumSize + 30 * (p + 1) * Q)
        rw [List.length_cons, Nat.succ_mul rs.length]
        omega
      · let ⟨D_T, hD_T⟩ := T.toDeriv r'
        let D_u : AC0ModPFregeDerivation p hp cnf
            (AC0ModPFregeStep.sequent hp (.modPUnique r' r ys)).depth ⟨[gr'ys, grys], []⟩ :=
          AC0ModPFregeDerivation.ofStep hp cnf (.modPUnique r' r ys) (decide_eq_true heq)
        have hDu_dep : (AC0ModPFregeStep.sequent hp (.modPUnique r' r ys)).depth ≤ d := by
          dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
            AC0ModPCircuit.depth.listMaxDepth]
          have hd1 : (AC0ModPCircuit.modPGate r' ys).depth ≤ d := hd_ys
          have hd2 : (AC0ModPCircuit.modPGate r ys).depth ≤ d := hd_ys
          omega
        have hd_DT_src : (AC0ModPSequent.mk [gr'xs] [gr'ys]).depth ≤ d :=
          seq_depth_11 hd_gr'xs hd_gr'ys
        have hd_DT_src2 : (AC0ModPSequent.mk (gr'xs :: H) [gr'ys]).depth ≤ d :=
          seq_depth_le_of_all
            (fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz1
              · exact hd_gr'xs
              · exact hd_H z hz1)
            (fun z hz => by
              rw [List.mem_singleton.mp hz]
              exact hd_gr'ys)
        have hd_bot_l : max (max d (AC0ModPSequent.mk (gr'xs :: H) [gr'ys]).depth)
            (AC0ModPSequent.mk (gr'xs :: grys :: H) (gr'ys :: rhsRest)).depth ≤ d :=
          Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl d, hd_DT_src2⟩,
            seq_depth_le_of_all
              (fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hz1
                · exact hd_gr'xs
                · rcases List.mem_cons.mp hz1 with rfl | hz2
                  · exact hd_grys
                  · exact hd_H z hz2)
              (fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hz1
                · exact hd_gr'ys
                · exact hd_rhsRest z hz1)⟩
        have hd_bot_r : max (AC0ModPFregeStep.sequent hp (.modPUnique r' r ys)).depth
            (AC0ModPSequent.mk (gr'ys :: gr'xs :: grys :: H) rhsRest).depth ≤ d :=
          Nat.max_le.mpr ⟨hDu_dep, seq_depth_le_of_all
            (fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz1
              · exact hd_gr'ys
              · rcases List.mem_cons.mp hz1 with rfl | hz2
                · exact hd_gr'xs
                · rcases List.mem_cons.mp hz2 with rfl | hz3
                  · exact hd_grys
                  · exact hd_H z hz3)
            hd_rhsRest⟩
        let hL_T : ∀ φ ∈ gr'xs :: H, φ ∈ gr'xs :: grys :: H := fun _ hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx1)
        let hR_T : ∀ ψ ∈ [gr'ys], ψ ∈ gr'ys :: rhsRest := fun _ hy => by
          rw [List.mem_singleton.mp hy]
          exact List.mem_cons_self ..
        let hL_u : ∀ φ ∈ (AC0ModPFregeStep.sequent hp (.modPUnique r' r ys)).lhs,
            φ ∈ gr'ys :: gr'xs :: grys :: H := fun _ hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_self ..
          · rw [List.mem_singleton.mp hx1]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        let hR_u : ∀ ψ ∈ (AC0ModPFregeStep.sequent hp (.modPUnique r' r ys)).rhs,
            ψ ∈ rhsRest := fun _ hy => by cases hy
        let D_T' := (D_T.structDeriv (gr'xs :: grys :: H) (gr'ys :: rhsRest) hL_T hR_T).weakenDepth
          hd_bot_l
        let D_u' := (D_u.structDeriv (gr'ys :: gr'xs :: grys :: H) rhsRest hL_u hR_u).weakenDepth
          hd_bot_r
        have hd_bot_w : max (max d d) (AC0ModPSequent.mk (gr'xs :: grys :: H) rhsRest).depth ≤ d :=
          Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl d, Nat.le_refl d⟩,
            seq_depth_le_of_all
              (fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hz1
                · exact hd_gr'xs
                · rcases List.mem_cons.mp hz1 with rfl | hz2
                  · exact hd_grys
                  · exact hd_H z hz2)
              hd_rhsRest⟩
        let D_bot := (D_T'.cutDeriv D_u').weakenDepth hd_bot_w
        have hd_fin_w : max (max d d) (AC0ModPSequent.mk (grys :: H) rhsRest).depth ≤ d :=
          Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl d, Nat.le_refl d⟩,
            seq_depth_le_of_all
              (fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hz1
                · exact hd_grys
                · exact hd_H z hz1)
              hd_rhsRest⟩
        let D_next := (D_acc.cutDeriv D_bot).weakenDepth hd_fin_w
        let ⟨D_fin, hD_fin⟩ := modPElimResiduesLoop hp cnf d H xs ys hd_H hd_xs hd_ys r T rs
          D_next (by
            dsimp only [List.length_cons] at hrem
            omega)
        refine ⟨D_fin, ?_⟩
        have _ := hd_DT_src
        have hw_fin := AC0ModPFregeDerivation.weakenDepth_symbolSize (D_acc.cutDeriv D_bot) hd_fin_w
        have hcut_fin := D_acc.cutDeriv_symbolSize D_bot
        have hw_bot := AC0ModPFregeDerivation.weakenDepth_symbolSize (D_T'.cutDeriv D_u') hd_bot_w
        have hcut_bot := D_T'.cutDeriv_symbolSize D_u'
        have hw1 := AC0ModPFregeDerivation.weakenDepth_symbolSize
          (D_T.structDeriv (gr'xs :: grys :: H) (gr'ys :: rhsRest) hL_T hR_T) hd_bot_l
        have hst1 := D_T.structDeriv_symbolSize (gr'xs :: grys :: H) (gr'ys :: rhsRest) hL_T hR_T
        have hw2 := AC0ModPFregeDerivation.weakenDepth_symbolSize
          (D_u.structDeriv (gr'ys :: gr'xs :: grys :: H) rhsRest hL_u hR_u) hd_bot_r
        have hst2 := D_u.structDeriv_symbolSize (gr'ys :: gr'xs :: grys :: H) rhsRest hL_u hR_u
        have hstep_u : D_u.symbolSize =
            (AC0ModPSequent.mk [gr'ys, grys] []).size + 1 := by
          calc D_u.symbolSize
              = (AC0ModPFregeStep.sequent hp (.modPUnique r' r ys)).size + 1 :=
                AC0ModPFregeDerivation.ofStep_symbolSize hp cnf (.modPUnique r' r ys)
                  (decide_eq_true heq)
            _ = (AC0ModPSequent.mk [gr'ys, grys] []).size + 1 := rfl
        have hgr'xs_sz : gr'xs.size ≤ Q := by
          dsimp only [gr'xs, AC0ModPCircuit.size, Q]
          omega
        have hgr'ys_sz : gr'ys.size ≤ Q := by
          dsimp only [gr'ys, AC0ModPCircuit.size, Q]
          omega
        have hgrys_sz : grys.size ≤ Q := by
          dsimp only [grys, AC0ModPCircuit.size, Q]
          omega
        have hDT_bd : D_T.symbolSize ≤ T.toTraceState.sumSize + 2 * Q := by
          change D_T.symbolSize ≤ T.toTraceState.sumSize +
            (AC0ModPSequent.mk (gr'xs :: H) [gr'ys]).size + 1 at hD_T
          dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize,
            gr'xs, gr'ys, AC0ModPCircuit.size, Q] at hD_T ⊢
          omega
        have hDu_bd : D_u.symbolSize ≤ 2 * Q := by
          dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize,
            gr'ys, grys, AC0ModPCircuit.size, Q] at hstep_u ⊢
          omega
        have hD_next_bd : D_next.symbolSize ≤
            D_acc.symbolSize + (T.toTraceState.sumSize + 30 * (p + 1) * Q) := by
          have hA : D_next.symbolSize ≤ D_acc.symbolSize + D_bot.symbolSize +
              (AC0ModPSequent.mk (grys :: H) rhsRest).size :=
            Nat.le_trans (Nat.le_of_eq hw_fin) hcut_fin
          have hB : D_bot.symbolSize ≤ D_T'.symbolSize + D_u'.symbolSize +
              (AC0ModPSequent.mk (gr'xs :: grys :: H) rhsRest).size :=
            Nat.le_trans (Nat.le_of_eq hw_bot) hcut_bot
          rw [hw1, hst1, hw2, hst2] at hB
          dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize] at hA hB
          have h20Q : 20 * Q ≤ 20 * (p + 1) * Q := by
            have h1p : 1 ≤ p + 1 := Nat.succ_pos p
            have hm := Nat.mul_le_mul_right Q (Nat.mul_le_mul_left 20 h1p)
            calc 20 * Q = 20 * 1 * Q := by ac_rfl
              _ ≤ 20 * (p + 1) * Q := hm
          have h30eq : 30 * (p + 1) * Q = 20 * (p + 1) * Q + 10 * ((p + 1) * Q) := by
            have ha : 30 * (p + 1) * Q = 30 * ((p + 1) * Q) := by ac_rfl
            have hb : 20 * (p + 1) * Q = 20 * ((p + 1) * Q) := by ac_rfl
            rw [ha, hb, show (30 : Nat) = 20 + 10 from rfl, Nat.add_mul 20 10 ((p + 1) * Q)]
          have hQ1 : 1 ≤ Q := by
            dsimp only [Q]
            omega
          have hPQ1 : 1 ≤ (p + 1) * Q :=
            Nat.le_trans hQ1 (Nat.le_mul_of_pos_left Q (Nat.succ_pos p))
          have h10j : 4 * ((p + 1) * Q) + 4 ≤ 10 * ((p + 1) * Q) := by omega
          omega
        change D_fin.symbolSize ≤
          D_next.symbolSize + rs.length * (T.toTraceState.sumSize + 30 * (p + 1) * Q) at hD_fin
        change D_fin.symbolSize ≤
          D_acc.symbolSize + (r' :: rs).length * (T.toTraceState.sumSize + 30 * (p + 1) * Q)
        rw [List.length_cons, Nat.succ_mul rs.length]
        omega

/-- Invert an all-residue `ModPAllResiduesTrace` `H ∪ {.modPGate r' xs} ⊢ [.modPGate r' ys]`
into a single derivation `[.modPGate r ys] ++ H ⊢ [.modPGate r xs]` via `modPExhaust` and
`modPUnique`. -/
def modPInvertFromAllResidues {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat)
    (H xs ys : List (AC0ModPFormula p n))
    (hd_H : ∀ h ∈ H, h.depth ≤ d)
    (hd_xs : 1 + AC0ModPCircuit.depth.listMaxDepth xs ≤ d)
    (hd_ys : 1 + AC0ModPCircuit.depth.listMaxDepth ys ≤ d)
    (r : Fin p)
    (T : ModPAllResiduesTrace p n hp cnf d
      (fun r' => AC0ModPCircuit.modPGate r' xs :: H)
      (fun r' => [AC0ModPCircuit.modPGate r' ys])) :
    { D : AC0ModPFregeDerivation p hp cnf d
        ⟨AC0ModPCircuit.modPGate r ys :: H, [AC0ModPCircuit.modPGate r xs]⟩ //
      D.symbolSize ≤
        p * T.toTraceState.sumSize +
          40 * p * (p + 1) *
            (AC0ModPCircuit.size.listSumSize xs +
              AC0ModPCircuit.size.listSumSize ys +
              AC0ModPCircuit.size.listSumSize H + 12) } := by
  let Q := AC0ModPCircuit.size.listSumSize xs +
    AC0ModPCircuit.size.listSumSize ys +
    AC0ModPCircuit.size.listSumSize H + 12
  let d_ex : AC0ModPFregeDerivation p hp cnf
      (AC0ModPFregeStep.sequent hp (.modPExhaust (p := p) xs)).depth
      ⟨[], (List.finRange p).map (fun r' => AC0ModPCircuit.modPGate r' xs)⟩ :=
    AC0ModPFregeDerivation.ofStep hp cnf (.modPExhaust (p := p) xs) rfl
  let rhs0 := (List.finRange p).map (fun r' => AC0ModPCircuit.modPGate r' xs) ++
    [AC0ModPCircuit.modPGate r xs]
  have hd_init : max (AC0ModPFregeStep.sequent hp (.modPExhaust (p := p) xs)).depth
      (AC0ModPSequent.mk (AC0ModPCircuit.modPGate r ys :: H) rhs0).depth ≤ d := by
    refine Nat.max_le.mpr ⟨?_, seq_depth_le_of_all (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz1
      · exact hd_ys
      · exact hd_H z hz1) (fun z hz => by
      dsimp only [rhs0] at hz
      rcases List.mem_append.mp hz with h1 | h2
      · rw [List.mem_map] at h1
        rcases h1 with ⟨_, _, rfl⟩
        exact hd_xs
      · rw [List.mem_singleton.mp h2]
        exact hd_xs)⟩
    dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
      AC0ModPCircuit.depth.listMaxDepth]
    have hle := AC0ModPCircuit.listMaxDepth_le d
      ((List.finRange p).map fun r' => AC0ModPCircuit.modPGate r' xs) (fun z hz => by
        rw [List.mem_map] at hz
        rcases hz with ⟨_, _, rfl⟩
        exact hd_xs)
    omega
  let hL_init : ∀ φ ∈ (AC0ModPFregeStep.sequent hp (.modPExhaust (p := p) xs)).lhs,
      φ ∈ AC0ModPCircuit.modPGate r ys :: H := fun _ hx => by cases hx
  let hR_init : ∀ ψ ∈ (AC0ModPFregeStep.sequent hp (.modPExhaust (p := p) xs)).rhs,
      ψ ∈ rhs0 := fun _ hy => List.mem_append_left _ hy
  let D_init := (d_ex.structDeriv (AC0ModPCircuit.modPGate r ys :: H) rhs0
    hL_init hR_init).weakenDepth hd_init
  let ⟨D_fin, hD_fin⟩ := modPElimResiduesLoop hp cnf d H xs ys hd_H hd_xs hd_ys r T
    (List.finRange p) D_init (Nat.le_of_eq (List.length_finRange))
  refine ⟨D_fin, ?_⟩
  have hw := AC0ModPFregeDerivation.weakenDepth_symbolSize
    (d_ex.structDeriv (AC0ModPCircuit.modPGate r ys :: H) rhs0 hL_init hR_init) hd_init
  have hst := d_ex.structDeriv_symbolSize (AC0ModPCircuit.modPGate r ys :: H) rhs0
    hL_init hR_init
  have h0 : d_ex.symbolSize =
      AC0ModPCircuit.size.listSumSize
        ((List.finRange p).map fun r' => AC0ModPCircuit.modPGate r' xs) + 2 := by
    calc d_ex.symbolSize
        = (AC0ModPFregeStep.sequent hp (.modPExhaust (p := p) xs)).size + 1 :=
          AC0ModPFregeDerivation.ofStep_symbolSize hp cnf (.modPExhaust (p := p) xs) rfl
      _ = AC0ModPCircuit.size.listSumSize
            ((List.finRange p).map fun r' => AC0ModPCircuit.modPGate r' xs) + 2 := by
          simp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
            AC0ModPCircuit.size.listSumSize]
          omega
  have hQ12 : 12 ≤ Q := by
    dsimp only [Q]
    omega
  have hmap_ex : AC0ModPCircuit.size.listSumSize
      ((List.finRange p).map fun r' => AC0ModPCircuit.modPGate r' xs) ≤ p * Q := by
    have h1 := AC0ModPCircuit.listSumSize_le (1 + AC0ModPCircuit.size.listSumSize xs)
      ((List.finRange p).map fun r' => AC0ModPCircuit.modPGate r' xs) (fun z hz => by
        rw [List.mem_map] at hz
        rcases hz with ⟨_, _, rfl⟩
        exact Nat.le_refl _)
    rw [List.length_map, List.length_finRange] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left p (by
      dsimp only [Q]
      omega))
  have hD_init_bd : D_init.symbolSize ≤ 5 * p * Q + 5 * Q := by
    have hsz_init : D_init.symbolSize =
        AC0ModPCircuit.size.listSumSize
          ((List.finRange p).map fun r' => AC0ModPCircuit.modPGate r' xs) + 2 +
          (AC0ModPSequent.mk (AC0ModPCircuit.modPGate r ys :: H) rhs0).size := by
      dsimp only [D_init]
      omega
    have hRHS_rhs0 : (AC0ModPSequent.mk (AC0ModPCircuit.modPGate r ys :: H) rhs0).size =
        (1 + AC0ModPCircuit.size.listSumSize ys) + AC0ModPCircuit.size.listSumSize H +
          (AC0ModPCircuit.size.listSumSize
            ((List.finRange p).map fun r' => AC0ModPCircuit.modPGate r' xs) +
            (1 + AC0ModPCircuit.size.listSumSize xs)) + 1 := by
      dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize,
        AC0ModPCircuit.size, rhs0]
      rw [listSumSize_append]
      dsimp only [AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
      omega
    have h2p : 2 * (p * Q) ≤ 5 * p * Q := by
      have ha : 5 * p * Q = 5 * (p * Q) := by ac_rfl
      omega
    have hLHS : (1 + AC0ModPCircuit.size.listSumSize ys) + AC0ModPCircuit.size.listSumSize H ≤ Q := by
      dsimp only [Q]
      omega
    have hgr : 1 + AC0ModPCircuit.size.listSumSize xs ≤ Q := by
      dsimp only [Q]
      omega
    omega
  rw [List.length_finRange] at hD_fin
  change D_fin.symbolSize ≤ D_init.symbolSize + p * (T.toTraceState.sumSize + 30 * (p + 1) * Q)
    at hD_fin
  rw [Nat.mul_add p] at hD_fin
  have hmul30 : p * (30 * (p + 1) * Q) = 30 * p * (p + 1) * Q := by ac_rfl
  have hmul5 : 5 * p * Q + 5 * Q = 5 * (p + 1) * Q := by
    have h1 : 5 * (p + 1) * Q = 5 * p * Q + 5 * Q := by
      rw [Nat.mul_add 5 p 1, Nat.mul_one, Nat.add_mul]
    exact h1.symm
  have h10 : 5 * (p + 1) * Q ≤ 10 * p * (p + 1) * Q := by
    have h5 : 5 ≤ 10 * p := by omega
    have hmul := Nat.mul_le_mul_right ((p + 1) * Q) h5
    calc 5 * (p + 1) * Q = 5 * ((p + 1) * Q) := by ac_rfl
      _ ≤ 10 * p * ((p + 1) * Q) := hmul
      _ = 10 * p * (p + 1) * Q := by ac_rfl
  have h40 : 10 * p * (p + 1) * Q + 30 * p * (p + 1) * Q = 40 * p * (p + 1) * Q := by
    have ha : 10 * p * (p + 1) * Q = 10 * (p * (p + 1) * Q) := by ac_rfl
    have hb : 30 * p * (p + 1) * Q = 30 * (p * (p + 1) * Q) := by ac_rfl
    have hc : 40 * p * (p + 1) * Q = 40 * (p * (p + 1) * Q) := by ac_rfl
    rw [ha, hb, hc, ← Nat.add_mul]
  change D_fin.symbolSize ≤ p * T.toTraceState.sumSize + 40 * p * (p + 1) * Q
  omega

private theorem cancelZeroTail_arith {dinv tsum big Q p xlen : Nat} (hp : 1 ≤ p)
    (hx : 1 ≤ xlen + 1) (hd : dinv ≤ p * tsum + 40 * p * (p + 1) * big)
    (hts : tsum ≤ 160 * p * p * (xlen + 1) * Q) (hbig : big ≤ 2 * Q) :
    dinv ≤ 320 * p * p * p * (xlen + 1) * Q := by
  have h160 : p * (160 * p * p * (xlen + 1) * Q) =
      160 * p * p * p * (xlen + 1) * Q := by ac_rfl
  have hpt : p * tsum ≤ 160 * p * p * p * (xlen + 1) * Q := by
    rw [← h160]
    exact Nat.mul_le_mul_left p hts
  have h40 : 40 * p * (p + 1) * big ≤ 160 * p * p * p * (xlen + 1) * Q := by
    have hp2 : p + 1 ≤ 2 * p := by omega
    have hm1 : 40 * p * (p + 1) * big ≤ 40 * p * (2 * p) * (2 * Q) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left (40 * p) hp2) hbig
    have hpx : 1 ≤ p * (xlen + 1) := Nat.mul_pos hp hx
    have heq1 : 40 * p * (2 * p) * (2 * Q) = 160 * p * p * 1 * Q := by ac_rfl
    have hm2 := Nat.mul_le_mul_right Q (Nat.mul_le_mul_left (160 * p * p) hpx)
    have heq2 : 160 * p * p * (p * (xlen + 1)) * Q =
        160 * p * p * p * (xlen + 1) * Q := by ac_rfl
    omega
  have h320 : 160 * p * p * p * (xlen + 1) * Q + 160 * p * p * p * (xlen + 1) * Q =
      320 * p * p * p * (xlen + 1) * Q := by
    have ha : 160 * p * p * p * (xlen + 1) * Q =
        160 * (p * p * p * (xlen + 1) * Q) := by ac_rfl
    have hc : 320 * p * p * p * (xlen + 1) * Q =
        320 * (p * p * p * (xlen + 1) * Q) := by ac_rfl
    rw [ha, hc, ← Nat.add_mul]
  omega

/-- Cancel a `MOD_{p,0}` tail `ys` from `xs ++ ys`:
`[.modPGate r (xs ++ ys), .modPGate ⟨0, hp⟩ ys] ⇒ [.modPGate r xs]`. -/
def modPCancelZeroTailDeriv {p n : Nat} (hp : 0 < p) (cnf : CNF n) (r : Fin p)
    (xs ys : List (AC0ModPFormula p n)) :
    { D : AC0ModPFregeDerivation p hp cnf
        (1 + max (AC0ModPCircuit.depth.listMaxDepth xs)
          (AC0ModPCircuit.depth.listMaxDepth ys))
        ⟨[AC0ModPCircuit.modPGate r (xs ++ ys), AC0ModPCircuit.modPGate ⟨0, hp⟩ ys],
         [AC0ModPCircuit.modPGate r xs]⟩ //
      D.symbolSize ≤
        320 * p * p * p * (xs.length + 1) *
          (AC0ModPCircuit.size.listSumSize xs + AC0ModPCircuit.size.listSumSize ys + 12) } := by
  let d := 1 + max (AC0ModPCircuit.depth.listMaxDepth xs)
    (AC0ModPCircuit.depth.listMaxDepth ys)
  let ⟨T_pair, hT_pair⟩ := modPAppendMergeTrace hp cnf d xs ys (Nat.le_refl _)
  let g0ys := AC0ModPCircuit.modPGate ⟨0, hp⟩ ys
  let T_all : ModPAllResiduesTrace p n hp cnf d
      (fun r' => [AC0ModPCircuit.modPGate r' xs, g0ys])
      (fun r' => [AC0ModPCircuit.modPGate r' (xs ++ ys)]) :=
    { steps := T_pair.steps
      idxs := fun r' => T_pair.idxs (r', ⟨0, hp⟩)
      valid := T_pair.valid
      depth_le := T_pair.depth_le
      get_eq := fun r' => by
        rw [T_pair.get_eq (r', ⟨0, hp⟩), add_zero_fin hp r'] }
  have hd_H : ∀ h ∈ [g0ys], h.depth ≤ d := fun h hh => by
    rw [List.mem_singleton.mp hh]
    dsimp only [g0ys, AC0ModPCircuit.depth, d]
    omega
  have hd_xs : 1 + AC0ModPCircuit.depth.listMaxDepth xs ≤ d := by
    dsimp only [d]
    omega
  have hd_ys : 1 + AC0ModPCircuit.depth.listMaxDepth (xs ++ ys) ≤ d := by
    dsimp only [d]
    rw [listMaxDepth_append]
  let ⟨D_inv, hD_inv⟩ := modPInvertFromAllResidues hp cnf d [g0ys] xs (xs ++ ys)
    hd_H hd_xs hd_ys r T_all
  refine ⟨D_inv, ?_⟩
  let Q := AC0ModPCircuit.size.listSumSize xs + AC0ModPCircuit.size.listSumSize ys + 12
  have hT_sub : T_all.toTraceState.sumSize ≤ 160 * p * p * (xs.length + 1) * Q := by
    have heq : T_all.toTraceState.sumSize = T_pair.toTraceState.sumSize := rfl
    rw [heq]
    have hsub : AC0ModPCircuit.size.listSumSize xs + AC0ModPCircuit.size.listSumSize ys + 8 ≤ Q := by
      dsimp only [Q]
      omega
    exact Nat.le_trans hT_pair (Nat.mul_le_mul_left _ hsub)
  have hbig : AC0ModPCircuit.size.listSumSize xs +
      AC0ModPCircuit.size.listSumSize (xs ++ ys) +
      AC0ModPCircuit.size.listSumSize [g0ys] + 12 ≤ 2 * Q := by
    rw [listSumSize_append]
    dsimp only [AC0ModPCircuit.size.listSumSize, g0ys, AC0ModPCircuit.size, Q]
    omega
  exact cancelZeroTail_arith hp (Nat.succ_pos xs.length) hD_inv hT_sub hbig

private def modPReplicateTrueDeriv {p n : Nat} (hp : 0 < p) (cnf : CNF n)
    (x : AC0ModPFormula p n) :
    ∀ k : Nat,
      { D : AC0ModPFregeDerivation p hp cnf (x.depth + 1)
          ⟨[x], [AC0ModPCircuit.modPGate ⟨k % p, Nat.mod_lt k hp⟩ (List.replicate k x)]⟩ //
        D.symbolSize ≤ (k + 1) * (20 * k + 10) * (x.size + 4) }
  | 0 => by
      let d0 : AC0ModPFregeDerivation p hp cnf
          (AC0ModPFregeStep.sequent hp (.modPEmptyTrue (p := p) (n := n))).depth
          ⟨[], [AC0ModPCircuit.modPGate ⟨0, hp⟩ []]⟩ :=
        AC0ModPFregeDerivation.ofStep hp cnf (.modPEmptyTrue (p := p) (n := n)) rfl
      have h0_eq : (⟨0 % p, Nat.mod_lt 0 hp⟩ : Fin p) = ⟨0, hp⟩ := by
        apply Fin.ext
        exact Nat.zero_mod p
      have hd0 : max (AC0ModPFregeStep.sequent hp (.modPEmptyTrue (p := p) (n := n))).depth
          (AC0ModPSequent.mk [x]
            [AC0ModPCircuit.modPGate ⟨0 % p, Nat.mod_lt 0 hp⟩ (List.replicate 0 x)]).depth ≤
          x.depth + 1 := by
        rw [List.replicate_zero]
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
          AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]
        omega
      let hL0 : ∀ φ ∈ (AC0ModPFregeStep.sequent hp (.modPEmptyTrue (p := p) (n := n))).lhs,
          φ ∈ [x] := fun _ hx => by cases hx
      let hR0 : ∀ ψ ∈ (AC0ModPFregeStep.sequent hp (.modPEmptyTrue (p := p) (n := n))).rhs,
          ψ ∈ [AC0ModPCircuit.modPGate ⟨0 % p, Nat.mod_lt 0 hp⟩ (List.replicate 0 x)] :=
        fun _ hy => by
          rw [List.mem_singleton.mp hy, h0_eq]
          exact List.mem_cons_self ..
      let D0 := (d0.structDeriv [x]
        [AC0ModPCircuit.modPGate ⟨0 % p, Nat.mod_lt 0 hp⟩ (List.replicate 0 x)]
        hL0 hR0).weakenDepth hd0
      refine ⟨D0, ?_⟩
      have hw := AC0ModPFregeDerivation.weakenDepth_symbolSize
        (d0.structDeriv [x] [AC0ModPCircuit.modPGate ⟨0 % p, Nat.mod_lt 0 hp⟩ (List.replicate 0 x)]
          hL0 hR0) hd0
      have hst := d0.structDeriv_symbolSize [x]
        [AC0ModPCircuit.modPGate ⟨0 % p, Nat.mod_lt 0 hp⟩ (List.replicate 0 x)] hL0 hR0
      have hstep : d0.symbolSize = 3 := by
        calc d0.symbolSize
            = (AC0ModPFregeStep.sequent hp (.modPEmptyTrue (p := p) (n := n))).size + 1 :=
              AC0ModPFregeDerivation.ofStep_symbolSize hp cnf (.modPEmptyTrue (p := p) (n := n)) rfl
          _ = 3 := by
              simp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
                AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
      have hSeq0 : (AC0ModPSequent.mk [x]
          [AC0ModPCircuit.modPGate ⟨0 % p, Nat.mod_lt 0 hp⟩ (List.replicate 0 x)]).size ≤
          x.size + 4 := by
        dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
        rw [List.replicate_zero]
        dsimp only [AC0ModPCircuit.size.listSumSize]
        omega
      dsimp only [D0]
      omega
  | k + 1 => by
      let ⟨D_rec, hD_rec⟩ := modPReplicateTrueDeriv hp cnf x k
      let r_next : Fin p := ⟨(k + 1) % p, Nat.mod_lt (k + 1) hp⟩
      let r_prev : Fin p := ⟨k % p, Nat.mod_lt k hp⟩
      have hprev_eq : prevMod hp r_next = r_prev := by
        apply Fin.ext
        exact ((mod_succ_eq_iff_mod_eq_prevMod hp r_next k).mp rfl).symm
      let d_st := AC0ModPFregeDerivation.ofStep hp cnf
        (.modPStepTrueIn r_next x (List.replicate k x)) rfl
      let D_st := substDerivSeq (congrArg (fun q =>
        AC0ModPSequent.mk [x, AC0ModPCircuit.modPGate q (List.replicate k x)]
          [AC0ModPCircuit.modPGate r_next (List.replicate (k + 1) x)]) hprev_eq) d_st
      have hrep_d := listMaxDepth_replicate k x
      have hd_cut_l : max (x.depth + 1)
          (AC0ModPSequent.mk [x] [AC0ModPCircuit.modPGate r_prev (List.replicate k x),
            AC0ModPCircuit.modPGate r_next (List.replicate (k + 1) x)]).depth ≤
          x.depth + 1 := by
        refine Nat.max_le.mpr ⟨Nat.le_refl _, seq_depth_le_of_all
          (fun z hz => by
            rw [List.mem_singleton.mp hz]
            omega)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · dsimp only [AC0ModPCircuit.depth]
              omega
            · rw [List.mem_singleton.mp hz1, List.replicate_succ]
              dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth]
              omega)⟩
      have hd_cut_r : max (AC0ModPSequent.mk [x, AC0ModPCircuit.modPGate r_prev (List.replicate k x)]
            [AC0ModPCircuit.modPGate r_next (List.replicate (k + 1) x)]).depth
          (AC0ModPSequent.mk [AC0ModPCircuit.modPGate r_prev (List.replicate k x), x]
            [AC0ModPCircuit.modPGate r_next (List.replicate (k + 1) x)]).depth ≤
          x.depth + 1 := by
        refine Nat.max_le.mpr ⟨seq_depth_le_of_all (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · omega
            · rw [List.mem_singleton.mp hz1]
              dsimp only [AC0ModPCircuit.depth]
              omega) (fun z hz => by
            rw [List.mem_singleton.mp hz, List.replicate_succ]
            dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth]
            omega),
          seq_depth_le_of_all (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · dsimp only [AC0ModPCircuit.depth]
              omega
            · rw [List.mem_singleton.mp hz1]
              omega) (fun z hz => by
            rw [List.mem_singleton.mp hz, List.replicate_succ]
            dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth]
            omega)⟩
      let hL1 : ∀ φ ∈ [x], φ ∈ [x] := fun _ hx => hx
      let hR1 : ∀ ψ ∈ [AC0ModPCircuit.modPGate r_prev (List.replicate k x)],
          ψ ∈ [AC0ModPCircuit.modPGate r_prev (List.replicate k x),
            AC0ModPCircuit.modPGate r_next (List.replicate (k + 1) x)] := fun _ hy => by
        rw [List.mem_singleton.mp hy]
        exact List.mem_cons_self ..
      let hL2 : ∀ φ ∈ [x, AC0ModPCircuit.modPGate r_prev (List.replicate k x)],
          φ ∈ [AC0ModPCircuit.modPGate r_prev (List.replicate k x), x] := fun _ hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp hx1]
          exact List.mem_cons_self ..
      let hR2 : ∀ ψ ∈ [AC0ModPCircuit.modPGate r_next (List.replicate (k + 1) x)],
          ψ ∈ [AC0ModPCircuit.modPGate r_next (List.replicate (k + 1) x)] := fun _ hy => hy
      let D₁ := (D_rec.structDeriv [x]
        [AC0ModPCircuit.modPGate r_prev (List.replicate k x),
         AC0ModPCircuit.modPGate r_next (List.replicate (k + 1) x)] hL1 hR1).weakenDepth hd_cut_l
      let D₂ := (D_st.structDeriv [AC0ModPCircuit.modPGate r_prev (List.replicate k x), x]
        [AC0ModPCircuit.modPGate r_next (List.replicate (k + 1) x)] hL2 hR2).weakenDepth hd_cut_r
      have hd_fin_w : max (max (x.depth + 1) (x.depth + 1))
          (AC0ModPSequent.mk [x] [AC0ModPCircuit.modPGate r_next (List.replicate (k + 1) x)]).depth ≤
          x.depth + 1 :=
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl _, Nat.le_refl _⟩,
          seq_depth_le_of_all
            (fun z hz => by
              rw [List.mem_singleton.mp hz]
              omega)
            (fun z hz => by
              rw [List.mem_singleton.mp hz, List.replicate_succ]
              dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth]
              omega)⟩
      let D_fin := (D₁.cutDeriv D₂).weakenDepth hd_fin_w
      refine ⟨D_fin, ?_⟩
      have hw_fin := AC0ModPFregeDerivation.weakenDepth_symbolSize (D₁.cutDeriv D₂) hd_fin_w
      have hcut := D₁.cutDeriv_symbolSize D₂
      have hw1 := AC0ModPFregeDerivation.weakenDepth_symbolSize
        (D_rec.structDeriv [x] [AC0ModPCircuit.modPGate r_prev (List.replicate k x),
          AC0ModPCircuit.modPGate r_next (List.replicate (k + 1) x)] hL1 hR1) hd_cut_l
      have hst1 := D_rec.structDeriv_symbolSize [x]
        [AC0ModPCircuit.modPGate r_prev (List.replicate k x),
         AC0ModPCircuit.modPGate r_next (List.replicate (k + 1) x)] hL1 hR1
      have hw2 := AC0ModPFregeDerivation.weakenDepth_symbolSize
        (D_st.structDeriv [AC0ModPCircuit.modPGate r_prev (List.replicate k x), x]
          [AC0ModPCircuit.modPGate r_next (List.replicate (k + 1) x)] hL2 hR2) hd_cut_r
      have hst2 := D_st.structDeriv_symbolSize [AC0ModPCircuit.modPGate r_prev (List.replicate k x), x]
        [AC0ModPCircuit.modPGate r_next (List.replicate (k + 1) x)] hL2 hR2
      have hsubst : D_st.symbolSize = d_st.symbolSize := substDerivSeq_symbolSize
        (congrArg (fun q =>
          AC0ModPSequent.mk [x, AC0ModPCircuit.modPGate q (List.replicate k x)]
            [AC0ModPCircuit.modPGate r_next (List.replicate (k + 1) x)]) hprev_eq) d_st
      have hstep : d_st.symbolSize =
          (AC0ModPFregeStep.sequent hp (.modPStepTrueIn r_next x (List.replicate k x))).size + 1 :=
        AC0ModPFregeDerivation.ofStep_symbolSize hp cnf
          (.modPStepTrueIn r_next x (List.replicate k x)) rfl
      have hrk := listSumSize_replicate k x
      have hrk1 := listSumSize_replicate (k + 1) x
      have hk_x : k * x.size ≤ (k + 1) * (x.size + 4) := by
        have h1 : k * x.size ≤ (k + 1) * x.size := Nat.mul_le_mul_right x.size (Nat.le_succ k)
        have h2 : (k + 1) * x.size ≤ (k + 1) * (x.size + 4) :=
          Nat.mul_le_mul_left (k + 1) (by omega)
        omega
      have hk1_x : (k + 1) * x.size ≤ (k + 1) * (x.size + 4) :=
        Nat.mul_le_mul_left (k + 1) (by omega)
      have hx_pos : 1 ≤ x.size := AC0ModPCircuit.size_pos x
      have hconst_prod : 15 * ((k + 1) * (x.size + 4)) + 20 ≤ 20 * (k + 1) * (x.size + 4) := by
        have h5 : 5 ≤ (k + 1) * (x.size + 4) := by
          have h1 : 1 * 5 ≤ (k + 1) * (x.size + 4) :=
            Nat.mul_le_mul (Nat.succ_pos k) (by omega)
          omega
        have ha : 20 * (k + 1) * (x.size + 4) =
            15 * ((k + 1) * (x.size + 4)) + 5 * ((k + 1) * (x.size + 4)) := by
          have hb : 20 * (k + 1) * (x.size + 4) = 20 * ((k + 1) * (x.size + 4)) := by ac_rfl
          rw [hb, show (20 : Nat) = 15 + 5 from rfl, Nat.add_mul]
        omega
      have hD_fin_bd : D_fin.symbolSize ≤
          D_rec.symbolSize + 15 * ((k + 1) * (x.size + 4)) + 20 := by
        have hcut_bd : D_fin.symbolSize ≤ D₁.symbolSize + D₂.symbolSize +
            (AC0ModPSequent.mk [x] [AC0ModPCircuit.modPGate r_next (List.replicate (k + 1) x)]).size :=
          Nat.le_trans (Nat.le_of_eq hw_fin) hcut
        dsimp only [D₁, D₂] at hcut_bd
        rw [hw1, hst1, hw2, hst2, hsubst, hstep] at hcut_bd
        dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize,
          AC0ModPCircuit.size, AC0ModPFregeStep.sequent] at hcut_bd
        rw [hrk, hrk1] at hcut_bd
        have hx_bound : x.size ≤ (k + 1) * (x.size + 4) := by
          have h1 : x.size ≤ (k + 1) * x.size := Nat.le_mul_of_pos_left x.size (Nat.succ_pos k)
          omega
        omega
      have hrec_le : (k + 1) * (20 * k + 10) * (x.size + 4) + 20 * (k + 1) * (x.size + 4) ≤
          (k + 1 + 1) * (20 * (k + 1) + 10) * (x.size + 4) := by
        have ha : (k + 1 + 1) * (20 * (k + 1) + 10) =
            (k + 1) * (20 * k + 10) + (40 * k + 50) := by
          simp only [Nat.mul_add, Nat.add_mul]
          omega
        have hstep_m : 20 * (k + 1) * (x.size + 4) ≤ (40 * k + 50) * (x.size + 4) :=
          Nat.mul_le_mul_right (x.size + 4) (by omega)
        calc (k + 1) * (20 * k + 10) * (x.size + 4) + 20 * (k + 1) * (x.size + 4)
            ≤ (k + 1) * (20 * k + 10) * (x.size + 4) + (40 * k + 50) * (x.size + 4) :=
              Nat.add_le_add_left hstep_m _
          _ = ((k + 1) * (20 * k + 10) + (40 * k + 50)) * (x.size + 4) := (Nat.add_mul _ _ _).symm
          _ = (k + 1 + 1) * (20 * (k + 1) + 10) * (x.size + 4) := congrArg (· * (x.size + 4)) ha.symm
      omega

private def modPReplicateFalseDeriv {p n : Nat} (hp : 0 < p) (cnf : CNF n)
    (x : AC0ModPFormula p n) :
    ∀ k : Nat,
      { D : AC0ModPFregeDerivation p hp cnf (x.depth + 1)
          ⟨[], [x, AC0ModPCircuit.modPGate ⟨0, hp⟩ (List.replicate k x)]⟩ //
        D.symbolSize ≤ (k + 1) * (20 * k + 10) * (x.size + 4) }
  | 0 => by
      let d0 : AC0ModPFregeDerivation p hp cnf
          (AC0ModPFregeStep.sequent hp (.modPEmptyTrue (p := p) (n := n))).depth
          ⟨[], [AC0ModPCircuit.modPGate ⟨0, hp⟩ []]⟩ :=
        AC0ModPFregeDerivation.ofStep hp cnf (.modPEmptyTrue (p := p) (n := n)) rfl
      have hd0 : max (AC0ModPFregeStep.sequent hp (.modPEmptyTrue (p := p) (n := n))).depth
          (AC0ModPSequent.mk []
            [x, AC0ModPCircuit.modPGate ⟨0, hp⟩ (List.replicate 0 x)]).depth ≤
          x.depth + 1 := by
        rw [List.replicate_zero]
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
          AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]
        omega
      let hL0 : ∀ φ ∈ (AC0ModPFregeStep.sequent hp (.modPEmptyTrue (p := p) (n := n))).lhs,
          φ ∈ ([] : List (AC0ModPFormula p n)) := fun _ hx => by cases hx
      let hR0 : ∀ ψ ∈ (AC0ModPFregeStep.sequent hp (.modPEmptyTrue (p := p) (n := n))).rhs,
          ψ ∈ [x, AC0ModPCircuit.modPGate ⟨0, hp⟩ (List.replicate 0 x)] := fun _ hy => by
        rw [List.mem_singleton.mp hy]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      let D0 := (d0.structDeriv []
        [x, AC0ModPCircuit.modPGate ⟨0, hp⟩ (List.replicate 0 x)] hL0 hR0).weakenDepth hd0
      refine ⟨D0, ?_⟩
      have hw := AC0ModPFregeDerivation.weakenDepth_symbolSize
        (d0.structDeriv [] [x, AC0ModPCircuit.modPGate ⟨0, hp⟩ (List.replicate 0 x)] hL0 hR0) hd0
      have hst := d0.structDeriv_symbolSize []
        [x, AC0ModPCircuit.modPGate ⟨0, hp⟩ (List.replicate 0 x)] hL0 hR0
      have hstep : d0.symbolSize = 3 := by
        calc d0.symbolSize
            = (AC0ModPFregeStep.sequent hp (.modPEmptyTrue (p := p) (n := n))).size + 1 :=
              AC0ModPFregeDerivation.ofStep_symbolSize hp cnf (.modPEmptyTrue (p := p) (n := n)) rfl
          _ = 3 := by
              simp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
                AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
      have hSeq0 : (AC0ModPSequent.mk []
          [x, AC0ModPCircuit.modPGate ⟨0, hp⟩ (List.replicate 0 x)]).size ≤ x.size + 4 := by
        dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
        rw [List.replicate_zero]
        dsimp only [AC0ModPCircuit.size.listSumSize]
        omega
      dsimp only [D0]
      omega
  | k + 1 => by
      let ⟨D_rec, hD_rec⟩ := modPReplicateFalseDeriv hp cnf x k
      let d_st := AC0ModPFregeDerivation.ofStep hp cnf
        (.modPStepFalseIn ⟨0, hp⟩ x (List.replicate k x)) rfl
      have hrep_d := listMaxDepth_replicate k x
      let g0 := AC0ModPCircuit.modPGate ⟨0, hp⟩ (List.replicate k x)
      let g1 := AC0ModPCircuit.modPGate ⟨0, hp⟩ (List.replicate (k + 1) x)
      have hd_cut_l : max (x.depth + 1) (AC0ModPSequent.mk [] [g0, x, g1]).depth ≤
          x.depth + 1 := by
        refine Nat.max_le.mpr ⟨Nat.le_refl _, seq_depth_le_of_all (fun _ hx => by cases hx)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · dsimp only [g0, AC0ModPCircuit.depth]
              omega
            · rcases List.mem_cons.mp hz1 with rfl | hz2
              · omega
              · rw [List.mem_singleton.mp hz2]
                dsimp only [g1, AC0ModPCircuit.depth]
                rw [List.replicate_succ]
                dsimp only [AC0ModPCircuit.depth.listMaxDepth]
                omega)⟩
      have hd_cut_r : (AC0ModPFregeStep.sequent hp
            (.modPStepFalseIn ⟨0, hp⟩ x (List.replicate k x))).depth ≤ x.depth + 1 := by
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
          AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]
        omega
      let hL1 : ∀ φ ∈ ([] : List (AC0ModPFormula p n)), φ ∈ [] := fun _ hx => hx
      let hR1 : ∀ ψ ∈ [x, g0], ψ ∈ [g0, x, g1] := fun _ hy => by
        rcases List.mem_cons.mp hy with rfl | hy1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp hy1]
          exact List.mem_cons_self ..
      let D₁ := (D_rec.structDeriv [] [g0, x, g1] hL1 hR1).weakenDepth hd_cut_l
      let D₂ := d_st.weakenDepth hd_cut_r
      have hd_fin_w : max (max (x.depth + 1) (x.depth + 1))
          (AC0ModPSequent.mk [] [x, g1]).depth ≤ x.depth + 1 :=
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl _, Nat.le_refl _⟩,
          seq_depth_le_of_all (fun _ hx => by cases hx) (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · omega
            · rw [List.mem_singleton.mp hz1]
              dsimp only [g1, AC0ModPCircuit.depth]
              rw [List.replicate_succ]
              dsimp only [AC0ModPCircuit.depth.listMaxDepth]
              omega)⟩
      let D_fin := (D₁.cutDeriv D₂).weakenDepth hd_fin_w
      refine ⟨D_fin, ?_⟩
      have hw_fin := AC0ModPFregeDerivation.weakenDepth_symbolSize (D₁.cutDeriv D₂) hd_fin_w
      have hcut := D₁.cutDeriv_symbolSize D₂
      have hw1 := AC0ModPFregeDerivation.weakenDepth_symbolSize
        (D_rec.structDeriv [] [g0, x, g1] hL1 hR1) hd_cut_l
      have hst1 := D_rec.structDeriv_symbolSize [] [g0, x, g1] hL1 hR1
      have hw2 := AC0ModPFregeDerivation.weakenDepth_symbolSize d_st hd_cut_r
      have hstep : d_st.symbolSize =
          (AC0ModPFregeStep.sequent hp (.modPStepFalseIn ⟨0, hp⟩ x (List.replicate k x))).size + 1 :=
        AC0ModPFregeDerivation.ofStep_symbolSize hp cnf
          (.modPStepFalseIn ⟨0, hp⟩ x (List.replicate k x)) rfl
      have hrk := listSumSize_replicate k x
      have hrk1 := listSumSize_replicate (k + 1) x
      have hk_x : k * x.size ≤ (k + 1) * (x.size + 4) := by
        have h1 : k * x.size ≤ (k + 1) * x.size := Nat.mul_le_mul_right x.size (Nat.le_succ k)
        have h2 : (k + 1) * x.size ≤ (k + 1) * (x.size + 4) :=
          Nat.mul_le_mul_left (k + 1) (by omega)
        omega
      have hk1_x : (k + 1) * x.size ≤ (k + 1) * (x.size + 4) :=
        Nat.mul_le_mul_left (k + 1) (by omega)
      have hx_pos : 1 ≤ x.size := AC0ModPCircuit.size_pos x
      have hconst_prod : 15 * ((k + 1) * (x.size + 4)) + 20 ≤ 20 * (k + 1) * (x.size + 4) := by
        have h5 : 5 ≤ (k + 1) * (x.size + 4) := by
          have h1 : 1 * 5 ≤ (k + 1) * (x.size + 4) :=
            Nat.mul_le_mul (Nat.succ_pos k) (by omega)
          omega
        have ha : 20 * (k + 1) * (x.size + 4) =
            15 * ((k + 1) * (x.size + 4)) + 5 * ((k + 1) * (x.size + 4)) := by
          have hb : 20 * (k + 1) * (x.size + 4) = 20 * ((k + 1) * (x.size + 4)) := by ac_rfl
          rw [hb, show (20 : Nat) = 15 + 5 from rfl, Nat.add_mul]
        omega
      have hD_fin_bd : D_fin.symbolSize ≤
          D_rec.symbolSize + 15 * ((k + 1) * (x.size + 4)) + 20 := by
        have hcut_bd : D_fin.symbolSize ≤ D₁.symbolSize + D₂.symbolSize +
            (AC0ModPSequent.mk [] [x, g1]).size :=
          Nat.le_trans (Nat.le_of_eq hw_fin) hcut
        dsimp only [D₁, D₂] at hcut_bd
        rw [hw1, hst1, hw2, hstep] at hcut_bd
        dsimp only [g0, g1, AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize,
          AC0ModPCircuit.size, AC0ModPFregeStep.sequent] at hcut_bd
        rw [hrk, hrk1] at hcut_bd
        have hx_bound : x.size ≤ (k + 1) * (x.size + 4) := by
          have h1 : x.size ≤ (k + 1) * x.size := Nat.le_mul_of_pos_left x.size (Nat.succ_pos k)
          omega
        omega
      have hrec_le : (k + 1) * (20 * k + 10) * (x.size + 4) + 20 * (k + 1) * (x.size + 4) ≤
          (k + 1 + 1) * (20 * (k + 1) + 10) * (x.size + 4) := by
        have ha : (k + 1 + 1) * (20 * (k + 1) + 10) =
            (k + 1) * (20 * k + 10) + (40 * k + 50) := by
          simp only [Nat.mul_add, Nat.add_mul]
          omega
        have hstep_m : 20 * (k + 1) * (x.size + 4) ≤ (40 * k + 50) * (x.size + 4) :=
          Nat.mul_le_mul_right (x.size + 4) (by omega)
        calc (k + 1) * (20 * k + 10) * (x.size + 4) + 20 * (k + 1) * (x.size + 4)
            ≤ (k + 1) * (20 * k + 10) * (x.size + 4) + (40 * k + 50) * (x.size + 4) :=
              Nat.add_le_add_left hstep_m _
          _ = ((k + 1) * (20 * k + 10) + (40 * k + 50)) * (x.size + 4) := (Nat.add_mul _ _ _).symm
          _ = (k + 1 + 1) * (20 * (k + 1) + 10) * (x.size + 4) := congrArg (· * (x.size + 4)) ha.symm
      omega

/-- Every `p`-fold repetition `List.replicate p x` automatically has `MOD_{p,0}` residue `0`
(`[] ⇒ [.modPGate ⟨0, hp⟩ (List.replicate p x)]`). -/
def modPReplicatePZeroDeriv {p n : Nat} (hp : 0 < p) (cnf : CNF n)
    (x : AC0ModPFormula p n) :
    { D : AC0ModPFregeDerivation p hp cnf (x.depth + 1)
        ⟨[], [AC0ModPCircuit.modPGate ⟨0, hp⟩ (List.replicate p x)]⟩ //
      D.symbolSize ≤ 60 * (p + 1) * (p + 1) * (x.size + 4) } := by
  let ⟨D_f, hD_f⟩ := modPReplicateFalseDeriv hp cnf x p
  let ⟨D_t0, hD_t0⟩ := modPReplicateTrueDeriv hp cnf x p
  have hpp : (⟨p % p, Nat.mod_lt p hp⟩ : Fin p) = ⟨0, hp⟩ := by
    apply Fin.ext
    exact Nat.mod_self p
  let D_t := substDerivSeq (congrArg (fun q =>
    AC0ModPSequent.mk [x] [AC0ModPCircuit.modPGate q (List.replicate p x)]) hpp) D_t0
  have hd_fin : max (max (x.depth + 1) (x.depth + 1))
      (AC0ModPSequent.mk [] [AC0ModPCircuit.modPGate ⟨0, hp⟩ (List.replicate p x)]).depth ≤
      x.depth + 1 := by
    refine Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl _, Nat.le_refl _⟩,
      seq_depth_le_of_all (fun _ hx => by cases hx) (fun z hz => by
        rw [List.mem_singleton.mp hz]
        dsimp only [AC0ModPCircuit.depth]
        have hrep_d := listMaxDepth_replicate p x
        omega)⟩
  let D_cut := (D_f.cutDeriv D_t).weakenDepth hd_fin
  refine ⟨D_cut, ?_⟩
  have hw := AC0ModPFregeDerivation.weakenDepth_symbolSize (D_f.cutDeriv D_t) hd_fin
  have hcut := D_f.cutDeriv_symbolSize D_t
  have hsub := substDerivSeq_symbolSize
    (congrArg (fun q =>
      AC0ModPSequent.mk [x] [AC0ModPCircuit.modPGate q (List.replicate p x)]) hpp) D_t0
  have hrep_sz := listSumSize_replicate p x
  have hsq : (p + 1) * (20 * p + 10) ≤ 20 * (p + 1) * (p + 1) := by
    have h1 : 20 * p + 10 ≤ 20 * (p + 1) := by omega
    have hm := Nat.mul_le_mul_left (p + 1) h1
    have ha : (p + 1) * (20 * (p + 1)) = 20 * (p + 1) * (p + 1) := by ac_rfl
    omega
  have hmul_b : (p + 1) * (20 * p + 10) * (x.size + 4) ≤ 20 * (p + 1) * (p + 1) * (x.size + 4) :=
    Nat.mul_le_mul_right (x.size + 4) hsq
  have hseq_b : (AC0ModPSequent.mk []
      [AC0ModPCircuit.modPGate ⟨0, hp⟩ (List.replicate p x)]).size ≤
      2 * (p + 1) * (x.size + 4) := by
    dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
    rw [hrep_sz]
    have hpx : p * x.size ≤ (p + 1) * (x.size + 4) :=
      Nat.mul_le_mul (Nat.le_succ p) (by omega)
    have hm2 : 2 ≤ (p + 1) * (x.size + 4) := by
      have h2p : 2 ≤ p + 1 := Nat.succ_le_succ hp
      have h1x : 1 ≤ x.size + 4 := by omega
      have hmul := Nat.mul_le_mul h2p h1x
      omega
    have h2a : 2 * (p + 1) * (x.size + 4) = 2 * ((p + 1) * (x.size + 4)) := by ac_rfl
    omega
  have h2_b : 2 * (p + 1) * (x.size + 4) ≤ 20 * (p + 1) * (p + 1) * (x.size + 4) := by
    have h2 : 2 ≤ 20 * (p + 1) := by omega
    have hm := Nat.mul_le_mul_right ((p + 1) * (x.size + 4)) h2
    calc 2 * (p + 1) * (x.size + 4) = 2 * ((p + 1) * (x.size + 4)) := by ac_rfl
      _ ≤ 20 * (p + 1) * ((p + 1) * (x.size + 4)) := hm
      _ = 20 * (p + 1) * (p + 1) * (x.size + 4) := by ac_rfl
  have hcut_bd : D_cut.symbolSize ≤ D_f.symbolSize + D_t0.symbolSize +
      (AC0ModPSequent.mk [] [AC0ModPCircuit.modPGate ⟨0, hp⟩ (List.replicate p x)]).size := by
    have hc := Nat.le_trans (Nat.le_of_eq hw) hcut
    dsimp only [D_t] at hc
    rw [hsub] at hc
    exact hc
  have h60 : 20 * (p + 1) * (p + 1) * (x.size + 4) +
      20 * (p + 1) * (p + 1) * (x.size + 4) +
      20 * (p + 1) * (p + 1) * (x.size + 4) =
      60 * (p + 1) * (p + 1) * (x.size + 4) := by
    let U := (p + 1) * (p + 1) * (x.size + 4)
    have ha : 20 * (p + 1) * (p + 1) * (x.size + 4) = 20 * U := by
      dsimp only [U]
      ac_rfl
    have hb : 60 * (p + 1) * (p + 1) * (x.size + 4) = 60 * U := by
      dsimp only [U]
      ac_rfl
    rw [ha, hb]
    omega
  omega

/-- Insert `List.replicate p x` at the head of a `modPGate`:
`[.modPGate r xs] ⇒ [.modPGate r (List.replicate p x ++ xs)]`. -/
def modP_dup_p_head {p n : Nat} (hp : 0 < p) (cnf : CNF n) (r : Fin p)
    (x : AC0ModPFormula p n) (xs : List (AC0ModPFormula p n)) :
    { D : AC0ModPFregeDerivation p hp cnf
        (1 + max x.depth (AC0ModPCircuit.depth.listMaxDepth xs))
        ⟨[AC0ModPCircuit.modPGate r xs],
         [AC0ModPCircuit.modPGate r (List.replicate p x ++ xs)]⟩ //
      D.symbolSize ≤
        200 * p * p * (p + 1) * (p + 1) *
          (p * x.size + AC0ModPCircuit.size.listSumSize xs + x.size + 12) } := by
  let rep := List.replicate p x
  let d := 1 + max x.depth (AC0ModPCircuit.depth.listMaxDepth xs)
  let ⟨D_rep, hD_rep⟩ := modPReplicatePZeroDeriv hp cnf x
  let ⟨D_mrg0, hD_mrg0⟩ := modPAppendMergeDeriv hp cnf ⟨0, hp⟩ r rep xs
  let D_mrg := substDerivSeq (congrArg (fun q =>
    AC0ModPSequent.mk [AC0ModPCircuit.modPGate ⟨0, hp⟩ rep, AC0ModPCircuit.modPGate r xs]
      [AC0ModPCircuit.modPGate q (rep ++ xs)]) (zero_add_fin hp r)) D_mrg0
  have hrep_d : AC0ModPCircuit.depth.listMaxDepth rep ≤ x.depth := listMaxDepth_replicate p x
  have hd_l : max (x.depth + 1)
      (AC0ModPSequent.mk [AC0ModPCircuit.modPGate r xs]
        [AC0ModPCircuit.modPGate ⟨0, hp⟩ rep,
         AC0ModPCircuit.modPGate r (rep ++ xs)]).depth ≤ d := by
    refine Nat.max_le.mpr ⟨by
      dsimp only [d]
      omega, seq_depth_le_of_all
      (fun z hz => by
        rw [List.mem_singleton.mp hz]
        dsimp only [AC0ModPCircuit.depth, d]
        omega)
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz1
        · dsimp only [AC0ModPCircuit.depth, d]
          omega
        · rw [List.mem_singleton.mp hz1]
          dsimp only [AC0ModPCircuit.depth, d]
          rw [listMaxDepth_append]
          omega)⟩
  have hd_r : 1 + max (AC0ModPCircuit.depth.listMaxDepth rep)
      (AC0ModPCircuit.depth.listMaxDepth xs) ≤ d := by
    dsimp only [d]
    omega
  let hL1 : ∀ φ ∈ ([] : List (AC0ModPFormula p n)), φ ∈ [AC0ModPCircuit.modPGate r xs] :=
    fun _ hx => by cases hx
  let hR1 : ∀ ψ ∈ [AC0ModPCircuit.modPGate ⟨0, hp⟩ rep],
      ψ ∈ [AC0ModPCircuit.modPGate ⟨0, hp⟩ rep, AC0ModPCircuit.modPGate r (rep ++ xs)] :=
    fun _ hy => by
      rw [List.mem_singleton.mp hy]
      exact List.mem_cons_self ..
  let D₁ := (D_rep.structDeriv [AC0ModPCircuit.modPGate r xs]
    [AC0ModPCircuit.modPGate ⟨0, hp⟩ rep, AC0ModPCircuit.modPGate r (rep ++ xs)]
    hL1 hR1).weakenDepth hd_l
  let D₂ := D_mrg.weakenDepth hd_r
  have hd_fin : max (max d d)
      (AC0ModPSequent.mk [AC0ModPCircuit.modPGate r xs]
        [AC0ModPCircuit.modPGate r (rep ++ xs)]).depth ≤ d :=
    Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl _, Nat.le_refl _⟩,
      seq_depth_le_of_all
        (fun z hz => by
          rw [List.mem_singleton.mp hz]
          dsimp only [AC0ModPCircuit.depth, d]
          omega)
        (fun z hz => by
          rw [List.mem_singleton.mp hz]
          dsimp only [AC0ModPCircuit.depth, d]
          rw [listMaxDepth_append]
          omega)⟩
  let D_cut := (D₁.cutDeriv D₂).weakenDepth hd_fin
  refine ⟨D_cut, ?_⟩
  have hw_fin := AC0ModPFregeDerivation.weakenDepth_symbolSize (D₁.cutDeriv D₂) hd_fin
  have hcut := D₁.cutDeriv_symbolSize D₂
  have hw1 := AC0ModPFregeDerivation.weakenDepth_symbolSize
    (D_rep.structDeriv [AC0ModPCircuit.modPGate r xs]
      [AC0ModPCircuit.modPGate ⟨0, hp⟩ rep, AC0ModPCircuit.modPGate r (rep ++ xs)] hL1 hR1) hd_l
  have hst1 := D_rep.structDeriv_symbolSize [AC0ModPCircuit.modPGate r xs]
    [AC0ModPCircuit.modPGate ⟨0, hp⟩ rep, AC0ModPCircuit.modPGate r (rep ++ xs)] hL1 hR1
  have hw2 := AC0ModPFregeDerivation.weakenDepth_symbolSize D_mrg hd_r
  have hsub := substDerivSeq_symbolSize
    (congrArg (fun q =>
      AC0ModPSequent.mk [AC0ModPCircuit.modPGate ⟨0, hp⟩ rep, AC0ModPCircuit.modPGate r xs]
        [AC0ModPCircuit.modPGate q (rep ++ xs)]) (zero_add_fin hp r)) D_mrg0
  have hrep_sz : AC0ModPCircuit.size.listSumSize rep = p * x.size := listSumSize_replicate p x
  let B := p * x.size + AC0ModPCircuit.size.listSumSize xs + x.size + 12
  have hx_B : x.size + 4 ≤ B := by
    dsimp only [B]
    omega
  have hD_rep' : D_rep.symbolSize ≤ 60 * (p + 1) * (p + 1) * B :=
    Nat.le_trans hD_rep (Nat.mul_le_mul_left _ hx_B)
  have hB8 : AC0ModPCircuit.size.listSumSize rep + AC0ModPCircuit.size.listSumSize xs + 8 ≤ B := by
    dsimp only [B]
    omega
  have hrep_len : rep.length + 1 = p + 1 := by
    dsimp only [rep]
    rw [List.length_replicate]
  have hD_mrg' : D_mrg0.symbolSize ≤ 160 * p * p * (p + 1) * B + 2 * B + 16 := by
    rw [hrep_len] at hD_mrg0
    have hm1 := Nat.mul_le_mul_left (160 * p * p * (p + 1)) hB8
    have hm2 := Nat.mul_le_mul_left 2 hB8
    omega
  have hsq1 : (AC0ModPSequent.mk [AC0ModPCircuit.modPGate r xs]
      [AC0ModPCircuit.modPGate ⟨0, hp⟩ rep, AC0ModPCircuit.modPGate r (rep ++ xs)]).size ≤
      4 * B := by
    dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size, B]
    rw [listSumSize_append]
    omega
  have hsq2 : (AC0ModPSequent.mk [AC0ModPCircuit.modPGate r xs]
      [AC0ModPCircuit.modPGate r (rep ++ xs)]).size ≤ 3 * B := by
    dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size, B]
    rw [listSumSize_append]
    omega
  have h12B : 16 + 4 * B + 3 * B ≤ 9 * B := by
    have h12 : 12 ≤ B := by
      dsimp only [B]
      omega
    omega
  have hfin_raw : D_cut.symbolSize ≤
      60 * (p + 1) * (p + 1) * B + 160 * p * p * (p + 1) * B + 11 * B := by
    have hcut_bd : D_cut.symbolSize ≤ D₁.symbolSize + D₂.symbolSize +
        (AC0ModPSequent.mk [AC0ModPCircuit.modPGate r xs]
          [AC0ModPCircuit.modPGate r (rep ++ xs)]).size :=
      Nat.le_trans (Nat.le_of_eq hw_fin) hcut
    dsimp only [D₁, D₂, D_mrg] at hcut_bd
    rw [hw1, hst1, hw2, hsub] at hcut_bd
    omega
  have hp1 : 1 ≤ p := hp
  have h2_p1 : 2 ≤ p + 1 := by omega
  have hm1 : 60 * (p + 1) * (p + 1) ≤ 60 * p * p * (p + 1) * (p + 1) := by
    have hp2 : 1 ≤ p * p := Nat.mul_pos hp1 hp1
    have hmul := Nat.mul_le_mul_right ((p + 1) * (p + 1)) (Nat.mul_le_mul_left 60 hp2)
    calc 60 * (p + 1) * (p + 1) = 60 * 1 * ((p + 1) * (p + 1)) := by ac_rfl
      _ ≤ 60 * (p * p) * ((p + 1) * (p + 1)) := hmul
      _ = 60 * p * p * (p + 1) * (p + 1) := by ac_rfl
  have hm2 : 160 * p * p * (p + 1) ≤ 80 * p * p * (p + 1) * (p + 1) := by
    have hmul := Nat.mul_le_mul_left (80 * p * p * (p + 1)) h2_p1
    calc 160 * p * p * (p + 1) = (80 * 2) * p * p * (p + 1) := rfl
      _ = 80 * p * p * (p + 1) * 2 := by ac_rfl
      _ ≤ 80 * p * p * (p + 1) * (p + 1) := hmul
  have hm3 : 11 ≤ 60 * p * p * (p + 1) * (p + 1) := by
    have hp2_ge : 1 ≤ p * p * (p + 1) * (p + 1) := by
      have hp2 : 1 ≤ p * p := Nat.mul_pos hp1 hp1
      have hp1_sq : 1 ≤ (p + 1) * (p + 1) := Nat.mul_pos (Nat.succ_pos p) (Nat.succ_pos p)
      have hassoc : p * p * (p + 1) * (p + 1) = (p * p) * ((p + 1) * (p + 1)) := by ac_rfl
      rw [hassoc]
      exact Nat.mul_pos hp2 hp1_sq
    have hm := Nat.mul_le_mul_left 60 hp2_ge
    calc 11 ≤ 60 * 1 := by omega
      _ ≤ 60 * (p * p * (p + 1) * (p + 1)) := hm
      _ = 60 * p * p * (p + 1) * (p + 1) := by ac_rfl
  have hm1_b := Nat.mul_le_mul_right B hm1
  have hm2_b := Nat.mul_le_mul_right B hm2
  have hm3_b := Nat.mul_le_mul_right B hm3
  have h200 : 60 * p * p * (p + 1) * (p + 1) * B +
      80 * p * p * (p + 1) * (p + 1) * B +
      60 * p * p * (p + 1) * (p + 1) * B =
      200 * p * p * (p + 1) * (p + 1) * B := by
    let U := p * p * (p + 1) * (p + 1) * B
    have ha : 60 * p * p * (p + 1) * (p + 1) * B = 60 * U := by
      dsimp only [U]
      ac_rfl
    have hb : 80 * p * p * (p + 1) * (p + 1) * B = 80 * U := by
      dsimp only [U]
      ac_rfl
    have hc : 200 * p * p * (p + 1) * (p + 1) * B = 200 * U := by
      dsimp only [U]
      ac_rfl
    rw [ha, hb, hc]
    omega
  change D_cut.symbolSize ≤ 200 * p * p * (p + 1) * (p + 1) * B
  omega

/-- Cancel `List.replicate p x` from the head of a `modPGate`:
`[.modPGate r (List.replicate p x ++ xs)] ⇒ [.modPGate r xs]`. -/
def modPCancelReplicatePDeriv {p n : Nat} (hp : 0 < p) (cnf : CNF n) (r : Fin p)
    (x : AC0ModPFormula p n) (xs : List (AC0ModPFormula p n)) :
    { D : AC0ModPFregeDerivation p hp cnf
        (1 + max x.depth (AC0ModPCircuit.depth.listMaxDepth xs))
        ⟨[AC0ModPCircuit.modPGate r (List.replicate p x ++ xs)],
         [AC0ModPCircuit.modPGate r xs]⟩ //
      D.symbolSize ≤
        1200 * p * p * p * (p + xs.length + 1) * (p + xs.length + 1) *
          (p * x.size + AC0ModPCircuit.size.listSumSize xs + x.size + 12) } := by
  let rep := List.replicate p x
  let d := 1 + max x.depth (AC0ModPCircuit.depth.listMaxDepth xs)
  have hrep_d : AC0ModPCircuit.depth.listMaxDepth rep ≤ x.depth := listMaxDepth_replicate p x
  let ⟨D_perm, hD_perm⟩ := modPPermDeriv hp cnf r
    (hperm := (List.perm_append_comm : List.Perm (rep ++ xs) (xs ++ rep)))
  let ⟨D_rep, hD_rep⟩ := modPReplicatePZeroDeriv hp cnf x
  let ⟨D_canc, hD_canc⟩ := modPCancelZeroTailDeriv hp cnf r xs rep
  have hd_perm : 1 + AC0ModPCircuit.depth.listMaxDepth (xs ++ rep) ≤ d := by
    dsimp only [d]
    rw [listMaxDepth_append]
    omega
  have hd_rep : x.depth + 1 ≤ d := by
    dsimp only [d]
    omega
  have hd_canc : 1 + max (AC0ModPCircuit.depth.listMaxDepth xs)
      (AC0ModPCircuit.depth.listMaxDepth rep) ≤ d := by
    dsimp only [d]
    omega
  let g_in := AC0ModPCircuit.modPGate r (rep ++ xs)
  let g_mid := AC0ModPCircuit.modPGate r (xs ++ rep)
  let g0rep := AC0ModPCircuit.modPGate ⟨0, hp⟩ rep
  let g_out := AC0ModPCircuit.modPGate r xs
  have hd_g_in : g_in.depth ≤ d := by
    dsimp only [g_in, AC0ModPCircuit.depth, d]
    rw [listMaxDepth_append]
    omega
  have hd_g_mid : g_mid.depth ≤ d := by
    dsimp only [g_mid, AC0ModPCircuit.depth, d]
    rw [listMaxDepth_append]
    omega
  have hd_g0rep : g0rep.depth ≤ d := by
    dsimp only [g0rep, AC0ModPCircuit.depth, d]
    omega
  have hd_g_out : g_out.depth ≤ d := by
    dsimp only [g_out, AC0ModPCircuit.depth, d]
    omega
  have hd_c1_l : max (x.depth + 1) (AC0ModPSequent.mk [g_mid] [g0rep, g_out]).depth ≤ d :=
    Nat.max_le.mpr ⟨hd_rep, seq_depth_le_of_all
      (fun z hz => by
        rw [List.mem_singleton.mp hz]
        exact hd_g_mid)
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz1
        · exact hd_g0rep
        · rw [List.mem_singleton.mp hz1]
          exact hd_g_out)⟩
  have hd_c1_r : max (1 + max (AC0ModPCircuit.depth.listMaxDepth xs)
        (AC0ModPCircuit.depth.listMaxDepth rep))
      (AC0ModPSequent.mk [g0rep, g_mid] [g_out]).depth ≤ d :=
    Nat.max_le.mpr ⟨hd_canc, seq_depth_le_of_all
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz1
        · exact hd_g0rep
        · rw [List.mem_singleton.mp hz1]
          exact hd_g_mid)
      (fun z hz => by
        rw [List.mem_singleton.mp hz]
        exact hd_g_out)⟩
  let hL_r1 : ∀ φ ∈ ([] : List (AC0ModPFormula p n)), φ ∈ [g_mid] := fun _ hx => by cases hx
  let hR_r1 : ∀ ψ ∈ [g0rep], ψ ∈ [g0rep, g_out] := fun _ hy => by
    rw [List.mem_singleton.mp hy]
    exact List.mem_cons_self ..
  let hL_r2 : ∀ φ ∈ [g_mid, g0rep], φ ∈ [g0rep, g_mid] := fun _ hx => by
    rcases List.mem_cons.mp hx with rfl | hx1
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rw [List.mem_singleton.mp hx1]
      exact List.mem_cons_self ..
  let hR_r2 : ∀ ψ ∈ [g_out], ψ ∈ [g_out] := fun _ hy => hy
  let D_r1 := (D_rep.structDeriv [g_mid] [g0rep, g_out] hL_r1 hR_r1).weakenDepth hd_c1_l
  let D_r2 := (D_canc.structDeriv [g0rep, g_mid] [g_out] hL_r2 hR_r2).weakenDepth hd_c1_r
  have hd_step1 : max (max d d) (AC0ModPSequent.mk [g_mid] [g_out]).depth ≤ d :=
    Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl d, Nat.le_refl d⟩,
      seq_depth_le_of_all
        (fun z hz => by
          rw [List.mem_singleton.mp hz]
          exact hd_g_mid)
        (fun z hz => by
          rw [List.mem_singleton.mp hz]
          exact hd_g_out)⟩
  let D_step1 := (D_r1.cutDeriv D_r2).weakenDepth hd_step1
  have hd_c2_l : max (1 + AC0ModPCircuit.depth.listMaxDepth (xs ++ rep))
      (AC0ModPSequent.mk [g_in] [g_mid, g_out]).depth ≤ d :=
    Nat.max_le.mpr ⟨hd_perm, seq_depth_le_of_all
      (fun z hz => by
        rw [List.mem_singleton.mp hz]
        exact hd_g_in)
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz1
        · exact hd_g_mid
        · rw [List.mem_singleton.mp hz1]
          exact hd_g_out)⟩
  have hd_c2_r : max d (AC0ModPSequent.mk [g_mid, g_in] [g_out]).depth ≤ d :=
    Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_all
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz1
        · exact hd_g_mid
        · rw [List.mem_singleton.mp hz1]
          exact hd_g_in)
      (fun z hz => by
        rw [List.mem_singleton.mp hz]
        exact hd_g_out)⟩
  let hL_p1 : ∀ φ ∈ [g_in], φ ∈ [g_in] := fun _ hx => hx
  let hR_p1 : ∀ ψ ∈ [g_mid], ψ ∈ [g_mid, g_out] := fun _ hy => by
    rw [List.mem_singleton.mp hy]
    exact List.mem_cons_self ..
  let hL_p2 : ∀ φ ∈ [g_mid], φ ∈ [g_mid, g_in] := fun _ hx => by
    rw [List.mem_singleton.mp hx]
    exact List.mem_cons_self ..
  let hR_p2 : ∀ ψ ∈ [g_out], ψ ∈ [g_out] := fun _ hy => hy
  let D_p1 := (D_perm.structDeriv [g_in] [g_mid, g_out] hL_p1 hR_p1).weakenDepth hd_c2_l
  let D_p2 := (D_step1.structDeriv [g_mid, g_in] [g_out] hL_p2 hR_p2).weakenDepth hd_c2_r
  have hd_fin : max (max d d) (AC0ModPSequent.mk [g_in] [g_out]).depth ≤ d :=
    Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl d, Nat.le_refl d⟩,
      seq_depth_le_of_all
        (fun z hz => by
          rw [List.mem_singleton.mp hz]
          exact hd_g_in)
        (fun z hz => by
          rw [List.mem_singleton.mp hz]
          exact hd_g_out)⟩
  let D_fin := (D_p1.cutDeriv D_p2).weakenDepth hd_fin
  refine ⟨D_fin, ?_⟩
  have hrep_sz : AC0ModPCircuit.size.listSumSize rep = p * x.size := listSumSize_replicate p x
  let L := p + xs.length + 1
  let B := p * x.size + AC0ModPCircuit.size.listSumSize xs + x.size + 12
  have hlen_eq : (xs ++ rep).length + 1 = L := by
    rw [List.length_append]
    dsimp only [rep, L]
    rw [List.length_replicate]
    omega
  have hxs_rep_sz : AC0ModPCircuit.size.listSumSize (xs ++ rep) + 12 ≤ B := by
    rw [listSumSize_append]
    dsimp only [B]
    omega
  have hperm_bd : D_perm.symbolSize ≤ 900 * p * L * L * B + 2 * B := by
    rw [hlen_eq] at hD_perm
    have h8 : AC0ModPCircuit.size.listSumSize (xs ++ rep) + 8 ≤ B := by omega
    have h12 : AC0ModPCircuit.size.listSumSize (xs ++ rep) * 2 + 12 ≤ 2 * B := by omega
    have hmul := Nat.mul_le_mul_left (900 * p * L * L) h8
    omega
  have hcanc_bd : D_canc.symbolSize ≤ 320 * p * p * p * L * B := by
    have h1 : xs.length + 1 ≤ L := by
      dsimp only [L]
      omega
    have h2 : AC0ModPCircuit.size.listSumSize xs +
        AC0ModPCircuit.size.listSumSize rep + 12 ≤ B := by
      dsimp only [B]
      omega
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left (320 * p * p * p) h1) h2
    exact Nat.le_trans hD_canc hm
  have hrep_bd : D_rep.symbolSize ≤ 60 * (p + 1) * (p + 1) * B := by
    have hxB : x.size + 4 ≤ B := by
      dsimp only [B]
      omega
    exact Nat.le_trans hD_rep (Nat.mul_le_mul_left _ hxB)
  have hw_fin := AC0ModPFregeDerivation.weakenDepth_symbolSize (D_p1.cutDeriv D_p2) hd_fin
  have hw_step1 := AC0ModPFregeDerivation.weakenDepth_symbolSize (D_r1.cutDeriv D_r2) hd_step1
  have hcut2 := D_p1.cutDeriv_symbolSize D_p2
  have hcut1 := D_r1.cutDeriv_symbolSize D_r2
  have hw_p1 := AC0ModPFregeDerivation.weakenDepth_symbolSize
    (D_perm.structDeriv [g_in] [g_mid, g_out] hL_p1 hR_p1) hd_c2_l
  have hw_p2 := AC0ModPFregeDerivation.weakenDepth_symbolSize
    (D_step1.structDeriv [g_mid, g_in] [g_out] hL_p2 hR_p2) hd_c2_r
  have hw_r1 := AC0ModPFregeDerivation.weakenDepth_symbolSize
    (D_rep.structDeriv [g_mid] [g0rep, g_out] hL_r1 hR_r1) hd_c1_l
  have hw_r2 := AC0ModPFregeDerivation.weakenDepth_symbolSize
    (D_canc.structDeriv [g0rep, g_mid] [g_out] hL_r2 hR_r2) hd_c1_r
  have hst_p1 := D_perm.structDeriv_symbolSize [g_in] [g_mid, g_out] hL_p1 hR_p1
  have hst_p2 := D_step1.structDeriv_symbolSize [g_mid, g_in] [g_out] hL_p2 hR_p2
  have hst_r1 := D_rep.structDeriv_symbolSize [g_mid] [g0rep, g_out] hL_r1 hR_r1
  have hst_r2 := D_canc.structDeriv_symbolSize [g0rep, g_mid] [g_out] hL_r2 hR_r2
  have hg_in_b : g_in.size ≤ B := by
    dsimp only [g_in, AC0ModPCircuit.size, B]
    rw [listSumSize_append]
    omega
  have hg_mid_b : g_mid.size ≤ B := by
    dsimp only [g_mid, AC0ModPCircuit.size, B]
    rw [listSumSize_append]
    omega
  have hg0rep_b : g0rep.size ≤ B := by
    dsimp only [g0rep, AC0ModPCircuit.size, B]
    omega
  have hg_out_b : g_out.size ≤ B := by
    dsimp only [g_out, AC0ModPCircuit.size, B]
    omega
  have h12_B : 12 ≤ B := by
    dsimp only [B]
    omega
  have hraw : D_fin.symbolSize ≤ D_perm.symbolSize + D_rep.symbolSize + D_canc.symbolSize + 20 * B := by
    have hraw1 : D_fin.symbolSize ≤ D_p1.symbolSize + D_p2.symbolSize +
        (AC0ModPSequent.mk [g_in] [g_out]).size :=
      Nat.le_trans (Nat.le_of_eq hw_fin) hcut2
    have hraw2 : D_step1.symbolSize ≤ D_r1.symbolSize + D_r2.symbolSize +
        (AC0ModPSequent.mk [g_mid] [g_out]).size :=
      Nat.le_trans (Nat.le_of_eq hw_step1) hcut1
    dsimp only [D_p1, D_p2] at hraw1
    dsimp only [D_r1, D_r2] at hraw2
    rw [hw_p1, hst_p1, hw_p2, hst_p2] at hraw1
    rw [hw_r1, hst_r1, hw_r2, hst_r2] at hraw2
    dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize] at hraw1 hraw2
    omega
  have hpow : 1 ≤ p ∧ 2 ≤ L ∧ p + 1 ≤ L := by
    dsimp only [L]
    omega
  have hp2 : 1 ≤ p * p := Nat.mul_pos hpow.1 hpow.1
  have hm_perm : 900 * p * L * L * B ≤ 900 * p * p * p * L * L * B := by
    have hm := Nat.mul_le_mul_left (900 * p) hp2
    have hm2 := Nat.mul_le_mul_right (L * L * B) hm
    calc 900 * p * L * L * B = (900 * p * 1) * (L * L * B) := by ac_rfl
      _ ≤ 900 * p * (p * p) * (L * L * B) := hm2
      _ = 900 * p * p * p * L * L * B := by ac_rfl
  have hm_rep : 60 * (p + 1) * (p + 1) * B ≤ 60 * p * p * p * L * L * B := by
    have hL1 : p + 1 ≤ L := hpow.2.2
    have hsq : (p + 1) * (p + 1) ≤ L * L := Nat.mul_le_mul hL1 hL1
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 60 (Nat.mul_pos hp2 hpow.1)) hsq
    have hm2 := Nat.mul_le_mul_right B hmul
    calc 60 * (p + 1) * (p + 1) * B = (60 * 1 * ((p + 1) * (p + 1))) * B := by ac_rfl
      _ ≤ (60 * (p * p * p) * (L * L)) * B := hm2
      _ = 60 * p * p * p * L * L * B := by ac_rfl
  have hm_canc : 320 * p * p * p * L * B ≤ 160 * p * p * p * L * L * B := by
    have hm := Nat.mul_le_mul_left (160 * p * p * p * L) hpow.2.1
    have hm2 := Nat.mul_le_mul_right B hm
    calc 320 * p * p * p * L * B = (160 * p * p * p * L * 2) * B := by ac_rfl
      _ ≤ (160 * p * p * p * L * L) * B := hm2
      _ = 160 * p * p * p * L * L * B := by ac_rfl
  have hm_22 : 22 * B ≤ 80 * p * p * p * L * L * B := by
    have hge : 1 ≤ p * p * p * L * L :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp2 hpow.1) (by omega)) (by omega)
    have hm := Nat.mul_le_mul_right B (show 22 ≤ 80 * (p * p * p * L * L) by omega)
    calc 22 * B ≤ 80 * (p * p * p * L * L) * B := hm
      _ = 80 * p * p * p * L * L * B := by ac_rfl
  have h1200 : 900 * p * p * p * L * L * B + 60 * p * p * p * L * L * B +
      160 * p * p * p * L * L * B + 80 * p * p * p * L * L * B =
      1200 * p * p * p * L * L * B := by
    have h1 : 900 * p * p * p * L * L * B = 900 * (p * p * p * L * L * B) := by ac_rfl
    have h2 : 60 * p * p * p * L * L * B = 60 * (p * p * p * L * L * B) := by ac_rfl
    have h3 : 160 * p * p * p * L * L * B = 160 * (p * p * p * L * L * B) := by ac_rfl
    have h4 : 80 * p * p * p * L * L * B = 80 * (p * p * p * L * L * B) := by ac_rfl
    have h5 : 1200 * p * p * p * L * L * B = 1200 * (p * p * p * L * L * B) := by ac_rfl
    rw [h1, h2, h3, h4, h5, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  change D_fin.symbolSize ≤ 1200 * p * p * p * L * L * B
  omega

/-- Cancel all `p`-fold blocks `(reps.flatMap (List.replicate p))` from a `modPGate`:
`[.modPGate r (reps.flatMap (List.replicate p) ++ tail)] ⇒ [.modPGate r tail]`. -/
def modPCancelGroupListDeriv {p n : Nat} (hp : 0 < p) (cnf : CNF n) (r : Fin p)
    (tail : List (AC0ModPFormula p n)) :
    ∀ reps : List (AC0ModPFormula p n),
      { D : AC0ModPFregeDerivation p hp cnf
          (1 + max (AC0ModPCircuit.depth.listMaxDepth reps)
            (AC0ModPCircuit.depth.listMaxDepth tail))
          ⟨[AC0ModPCircuit.modPGate r (reps.flatMap (List.replicate p) ++ tail)],
           [AC0ModPCircuit.modPGate r tail]⟩ //
        D.symbolSize ≤
          2600 * p * p * p * (reps.length + 1) *
            (p * reps.length + tail.length + p + 1) *
            (p * reps.length + tail.length + p + 1) *
            (p * AC0ModPCircuit.size.listSumSize reps +
              AC0ModPCircuit.size.listSumSize tail + 12) }
  | [] => by
      let g := AC0ModPCircuit.modPGate r tail
      let d_ax := AC0ModPFregeDerivation.axDeriv hp cnf g
      have hgd : g.depth ≤ 1 + max (AC0ModPCircuit.depth.listMaxDepth
          ([] : List (AC0ModPFormula p n))) (AC0ModPCircuit.depth.listMaxDepth tail) := by
        dsimp only [g, AC0ModPCircuit.depth]
        omega
      let D0 := d_ax.weakenDepth hgd
      refine ⟨D0, ?_⟩
      have hw := AC0ModPFregeDerivation.weakenDepth_symbolSize d_ax hgd
      have hax := AC0ModPFregeDerivation.axDeriv_symbolSize hp cnf g
      have hbd0 : D0.symbolSize ≤ 2600 * (AC0ModPCircuit.size.listSumSize tail + 12) := by
        rw [hw, hax]
        dsimp only [g, AC0ModPCircuit.size]
        omega
      have hP : 1 ≤ p * p * p := Nat.mul_pos (Nat.mul_pos hp hp) hp
      have hL1 : 1 ≤ p * 0 + tail.length + p + 1 := by omega
      have hPL : 1 ≤ p * p * p * (0 + 1) * (p * 0 + tail.length + p + 1) *
          (p * 0 + tail.length + p + 1) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hP (Nat.succ_pos 0)) hL1) hL1
      have hm := Nat.mul_le_mul_right (2600 * (AC0ModPCircuit.size.listSumSize tail + 12)) hPL
      rw [Nat.one_mul] at hm
      have h_rhs : (p * p * p * (0 + 1) * (p * 0 + tail.length + p + 1) *
            (p * 0 + tail.length + p + 1)) *
            (2600 * (AC0ModPCircuit.size.listSumSize tail + 12)) =
          2600 * p * p * p * (([] : List (AC0ModPFormula p n)).length + 1) *
            (p * ([] : List (AC0ModPFormula p n)).length + tail.length + p + 1) *
            (p * ([] : List (AC0ModPFormula p n)).length + tail.length + p + 1) *
            (p * AC0ModPCircuit.size.listSumSize ([] : List (AC0ModPFormula p n)) +
              AC0ModPCircuit.size.listSumSize tail + 12) := by
        simp only [List.length_nil, AC0ModPCircuit.size.listSumSize, Nat.mul_zero, Nat.zero_add]
        ac_rfl
      rw [h_rhs] at hm
      exact Nat.le_trans hbd0 hm
  | x :: rest => by
      let mid := rest.flatMap (List.replicate p) ++ tail
      let ⟨D_rec, hD_rec⟩ := modPCancelGroupListDeriv hp cnf r tail rest
      let ⟨D_hd, hD_hd⟩ := modPCancelReplicatePDeriv hp cnf r x mid
      let d_tot := 1 + max (AC0ModPCircuit.depth.listMaxDepth (x :: rest))
        (AC0ModPCircuit.depth.listMaxDepth tail)
      have hrep_d : ∀ l : List (AC0ModPFormula p n),
          AC0ModPCircuit.depth.listMaxDepth (l.flatMap (List.replicate p)) ≤
            AC0ModPCircuit.depth.listMaxDepth l := by
        intro l
        induction l with
        | nil => exact Nat.le_refl 0
        | cons z zs ih =>
            rw [List.flatMap_cons, listMaxDepth_append]
            dsimp only [AC0ModPCircuit.depth.listMaxDepth]
            have hz_d := listMaxDepth_replicate p z
            omega
      have hd_hd : 1 + max x.depth (AC0ModPCircuit.depth.listMaxDepth mid) ≤ d_tot := by
        dsimp only [mid, d_tot, AC0ModPCircuit.depth.listMaxDepth]
        rw [listMaxDepth_append]
        have := hrep_d rest
        omega
      have hd_rec : 1 + max (AC0ModPCircuit.depth.listMaxDepth rest)
          (AC0ModPCircuit.depth.listMaxDepth tail) ≤ d_tot := by
        dsimp only [d_tot, AC0ModPCircuit.depth.listMaxDepth]
        omega
      let g_in := AC0ModPCircuit.modPGate r ((x :: rest).flatMap (List.replicate p) ++ tail)
      let g_mid := AC0ModPCircuit.modPGate r mid
      let g_out := AC0ModPCircuit.modPGate r tail
      have hd_gin : g_in.depth ≤ d_tot := by
        dsimp only [g_in, AC0ModPCircuit.depth, d_tot]
        rw [listMaxDepth_append]
        have := hrep_d (x :: rest)
        omega
      have hd_gmid : g_mid.depth ≤ d_tot := by
        dsimp only [g_mid, AC0ModPCircuit.depth, mid, d_tot]
        rw [listMaxDepth_append]
        have := hrep_d rest
        dsimp only [AC0ModPCircuit.depth.listMaxDepth]
        omega
      have hd_gout : g_out.depth ≤ d_tot := by
        dsimp only [g_out, AC0ModPCircuit.depth, d_tot]
        omega
      have hdl : max (1 + max x.depth (AC0ModPCircuit.depth.listMaxDepth mid))
          (AC0ModPSequent.mk [g_in] [g_mid, g_out]).depth ≤ d_tot :=
        Nat.max_le.mpr ⟨hd_hd, seq_depth_le_of_all
          (fun z hz => by
            rw [List.mem_singleton.mp hz]
            exact hd_gin)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · exact hd_gmid
            · rw [List.mem_singleton.mp hz1]
              exact hd_gout)⟩
      have hdr : max (1 + max (AC0ModPCircuit.depth.listMaxDepth rest)
            (AC0ModPCircuit.depth.listMaxDepth tail))
          (AC0ModPSequent.mk [g_mid, g_in] [g_out]).depth ≤ d_tot :=
        Nat.max_le.mpr ⟨hd_rec, seq_depth_le_of_all
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · exact hd_gmid
            · rw [List.mem_singleton.mp hz1]
              exact hd_gin)
          (fun z hz => by
            rw [List.mem_singleton.mp hz]
            exact hd_gout)⟩
      let hL1 : ∀ φ ∈ [AC0ModPCircuit.modPGate r (List.replicate p x ++ mid)], φ ∈ [g_in] :=
        fun _ hx => by
          dsimp only [g_in, mid]
          rw [List.flatMap_cons, List.append_assoc]
          exact hx
      let hR1 : ∀ ψ ∈ [g_mid], ψ ∈ [g_mid, g_out] := fun _ hy => by
        rw [List.mem_singleton.mp hy]
        exact List.mem_cons_self ..
      let hL2 : ∀ φ ∈ [g_mid], φ ∈ [g_mid, g_in] := fun _ hx => by
        rw [List.mem_singleton.mp hx]
        exact List.mem_cons_self ..
      let hR2 : ∀ ψ ∈ [g_out], ψ ∈ [g_out] := fun _ hy => hy
      let D₁ := (D_hd.structDeriv [g_in] [g_mid, g_out] hL1 hR1).weakenDepth hdl
      let D₂ := (D_rec.structDeriv [g_mid, g_in] [g_out] hL2 hR2).weakenDepth hdr
      have hd_fin : max (max d_tot d_tot) (AC0ModPSequent.mk [g_in] [g_out]).depth ≤ d_tot :=
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl _, Nat.le_refl _⟩,
          seq_depth_le_of_all
            (fun z hz => by
              rw [List.mem_singleton.mp hz]
              exact hd_gin)
            (fun z hz => by
              rw [List.mem_singleton.mp hz]
              exact hd_gout)⟩
      let D_fin := (D₁.cutDeriv D₂).weakenDepth hd_fin
      refine ⟨D_fin, ?_⟩
      have hw_fin := AC0ModPFregeDerivation.weakenDepth_symbolSize (D₁.cutDeriv D₂) hd_fin
      have hcut := D₁.cutDeriv_symbolSize D₂
      have hw1 := AC0ModPFregeDerivation.weakenDepth_symbolSize
        (D_hd.structDeriv [g_in] [g_mid, g_out] hL1 hR1) hdl
      have hst1 := D_hd.structDeriv_symbolSize [g_in] [g_mid, g_out] hL1 hR1
      have hw2 := AC0ModPFregeDerivation.weakenDepth_symbolSize
        (D_rec.structDeriv [g_mid, g_in] [g_out] hL2 hR2) hdr
      have hst2 := D_rec.structDeriv_symbolSize [g_mid, g_in] [g_out] hL2 hR2
      have hrep_len : ∀ l : List (AC0ModPFormula p n),
          (l.flatMap (List.replicate p)).length = p * l.length := by
        intro l
        induction l with
        | nil => simp
        | cons z zs ih =>
            rw [List.flatMap_cons, List.length_append, List.length_replicate, ih,
              List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      have hrep_sz : ∀ l : List (AC0ModPFormula p n),
          AC0ModPCircuit.size.listSumSize (l.flatMap (List.replicate p)) =
            p * AC0ModPCircuit.size.listSumSize l := by
        intro l
        induction l with
        | nil =>
            rw [List.flatMap_nil]
            dsimp only [AC0ModPCircuit.size.listSumSize]
            rw [Nat.mul_zero]
        | cons z zs ih =>
            rw [List.flatMap_cons, listSumSize_append, listSumSize_replicate p z, ih]
            dsimp only [AC0ModPCircuit.size.listSumSize]
            rw [Nat.mul_add]
      let L := p * (x :: rest).length + tail.length + p + 1
      let B := p * AC0ModPCircuit.size.listSumSize (x :: rest) +
        AC0ModPCircuit.size.listSumSize tail + 12
      have hL_mid : p + mid.length + 1 ≤ L := by
        dsimp only [mid, L]
        rw [List.length_append, hrep_len rest, List.length_cons, Nat.mul_add, Nat.mul_one]
        omega
      have hL_rest : p * rest.length + tail.length + p + 1 ≤ L := by
        dsimp only [L, List.length_cons]
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hB_hd : p * x.size + AC0ModPCircuit.size.listSumSize mid + x.size + 12 ≤ 2 * B := by
        dsimp only [mid, B, AC0ModPCircuit.size.listSumSize]
        rw [listSumSize_append, hrep_sz rest, Nat.mul_add p x.size]
        have hx1 : x.size ≤ p * x.size := Nat.le_mul_of_pos_left x.size hp
        omega
      have hB_rest : p * AC0ModPCircuit.size.listSumSize rest +
          AC0ModPCircuit.size.listSumSize tail + 12 ≤ B := by
        dsimp only [B, AC0ModPCircuit.size.listSumSize]
        rw [Nat.mul_add]
        omega
      have hD_hd' : D_hd.symbolSize ≤ 2400 * p * p * p * L * L * B := by
        have hm := Nat.mul_le_mul (Nat.mul_le_mul_left (1200 * p * p * p)
          (Nat.mul_le_mul hL_mid hL_mid)) hB_hd
        exact Nat.le_trans hD_hd (by
          calc 1200 * p * p * p * (p + mid.length + 1) * (p + mid.length + 1) *
                (p * x.size + AC0ModPCircuit.size.listSumSize mid + x.size + 12)
              = 1200 * p * p * p * ((p + mid.length + 1) * (p + mid.length + 1)) *
                (p * x.size + AC0ModPCircuit.size.listSumSize mid + x.size + 12) := by ac_rfl
            _ ≤ 1200 * p * p * p * (L * L) * (2 * B) := hm
            _ = (1200 * 2) * p * p * p * L * L * B := by ac_rfl
            _ = 2400 * p * p * p * L * L * B := rfl)
      have hD_rec' : D_rec.symbolSize ≤
          2600 * p * p * p * (rest.length + 1) * L * L * B := by
        have hm := Nat.mul_le_mul (Nat.mul_le_mul_left (2600 * p * p * p * (rest.length + 1))
          (Nat.mul_le_mul hL_rest hL_rest)) hB_rest
        exact Nat.le_trans hD_rec (by
          calc 2600 * p * p * p * (rest.length + 1) * (p * rest.length + tail.length + p + 1) *
                (p * rest.length + tail.length + p + 1) *
                (p * AC0ModPCircuit.size.listSumSize rest + AC0ModPCircuit.size.listSumSize tail + 12)
              = 2600 * p * p * p * (rest.length + 1) *
                ((p * rest.length + tail.length + p + 1) * (p * rest.length + tail.length + p + 1)) *
                (p * AC0ModPCircuit.size.listSumSize rest + AC0ModPCircuit.size.listSumSize tail + 12) := by
                  ac_rfl
            _ ≤ 2600 * p * p * p * (rest.length + 1) * (L * L) * B := hm
            _ = 2600 * p * p * p * (rest.length + 1) * L * L * B := by ac_rfl)
      have hgin_b : g_in.size ≤ B := by
        dsimp only [g_in, AC0ModPCircuit.size, B]
        rw [listSumSize_append, hrep_sz (x :: rest)]
        omega
      have hgmid_b : g_mid.size ≤ B := by
        dsimp only [g_mid, AC0ModPCircuit.size, mid, B]
        rw [listSumSize_append, hrep_sz rest]
        dsimp only [AC0ModPCircuit.size.listSumSize]
        rw [Nat.mul_add]
        omega
      have hgout_b : g_out.size ≤ B := by
        dsimp only [g_out, AC0ModPCircuit.size, B]
        omega
      have h12_B : 12 ≤ B := by
        dsimp only [B]
        omega
      have hover : 12 * B ≤ 200 * p * p * p * L * L * B := by
        have h1L : 1 ≤ L := by
          dsimp only [L]
          omega
        have h1P : 1 ≤ p * p * p := Nat.mul_pos (Nat.mul_pos hp hp) hp
        have hge : 1 ≤ p * p * p * L * L :=
          Nat.mul_pos (Nat.mul_pos h1P h1L) h1L
        have hm := Nat.mul_le_mul_right B (show 12 ≤ 200 * (p * p * p * L * L) by omega)
        calc 12 * B ≤ 200 * (p * p * p * L * L) * B := hm
          _ = 200 * p * p * p * L * L * B := by ac_rfl
      have hstep : D_fin.symbolSize ≤ D_hd.symbolSize + D_rec.symbolSize + 12 * B := by
        have hcut_bd : D_fin.symbolSize ≤ D₁.symbolSize + D₂.symbolSize +
            (AC0ModPSequent.mk [g_in] [g_out]).size :=
          Nat.le_trans (Nat.le_of_eq hw_fin) hcut
        dsimp only [D₁, D₂] at hcut_bd
        rw [hw1, hst1, hw2, hst2] at hcut_bd
        dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize] at hcut_bd
        omega
      have hadd : 2400 * p * p * p * L * L * B +
          2600 * p * p * p * (rest.length + 1) * L * L * B +
          200 * p * p * p * L * L * B =
          2600 * p * p * p * ((x :: rest).length + 1) * L * L * B := by
        let U := p * p * p * L * L * B
        have ha : 2400 * p * p * p * L * L * B + 200 * p * p * p * L * L * B = 2600 * U := by
          have h1 : 2400 * p * p * p * L * L * B = 2400 * U := by
            dsimp only [U]
            ac_rfl
          have h2 : 200 * p * p * p * L * L * B = 200 * U := by
            dsimp only [U]
            ac_rfl
          rw [h1, h2]
          omega
        have hb : 2600 * p * p * p * (rest.length + 1) * L * L * B =
            (rest.length + 1) * (2600 * U) := by
          dsimp only [U]
          ac_rfl
        have hc : 2600 * p * p * p * ((x :: rest).length + 1) * L * L * B =
            ((rest.length + 1) + 1) * (2600 * U) := by
          dsimp only [List.length_cons, U]
          ac_rfl
        rw [Nat.add_right_comm (2400 * p * p * p * L * L * B)]
        rw [ha, hb, hc, Nat.succ_mul (rest.length + 1), Nat.add_comm ((rest.length + 1) * _)]
      exact Nat.le_trans hstep (by
        rw [← hadd]
        exact Nat.add_le_add (Nat.add_le_add hD_hd' hD_rec') hover)

end PNP.ModularFregeTranslation
